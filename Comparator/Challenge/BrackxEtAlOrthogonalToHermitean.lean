/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.ComplexStructureCover
public import CliffordAnalysis.Hermitian.GeneralizedGradient
public import CliffordAnalysis.Hermitian.HolomorphicSpinor
public import CliffordAnalysis.Hermitian.UnitaryAction
public import ClassicalAnalysis.DiracWeyl.HermitianGradient

/-!
# The comparator challenge: [BBDeSESS07c]

Generated from `CliffordAnalysis/Literature/BrackxEtAlOrthogonalToHermitean.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis ClassicalAnalysis.CliffordGens ClassicalAnalysis.DiracWeylSystem Matrix

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BBDeSESS07c

variable {n : ℕ}

/-! §1 -/

/-- **[BBDeSESS07c, §1], p. 2**: the Witt basis is isotropic, `𝔣ⱼ² = 0 = (𝔣ⱼ†)²`, with the
Grassmann relations `𝔣ⱼ𝔣ₖ + 𝔣ₖ𝔣ⱼ = 0 = 𝔣ⱼ†𝔣ₖ† + 𝔣ₖ†𝔣ⱼ†` and the duality relations
`𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_1_witt (j k : Fin n) :
    (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).witt j = 0 ∧
      (complexEucGens (n + n)).wittDagger j * (complexEucGens (n + n)).wittDagger j = 0 ∧
      (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).witt k +
        (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).witt j = 0 ∧
      (complexEucGens (n + n)).wittDagger j * (complexEucGens (n + n)).wittDagger k +
        (complexEucGens (n + n)).wittDagger k * (complexEucGens (n + n)).wittDagger j = 0 ∧
      (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k +
        (complexEucGens (n + n)).wittDagger k * (complexEucGens (n + n)).witt j =
          if j = k then 1 else 0 := sorry

/-- **[BBDeSESS07c, §1], p. 2**: the orthogonal Dirac operator decomposes as
`∂_X = 2(∂_z† − ∂_z)` into the Hermitean Dirac operators `∂_z = ∑ 𝔣ⱼ† ∂_{zⱼ}`,
`∂_z† = ∑ 𝔣ⱼ ∂_{z̄ⱼ}`, mutually adjoint through `(𝔣ⱼ)† = 𝔣ⱼ†`. -/
theorem section_1_dirac :
    (smoothDiracWeylC (n + n)).dirac =
        (2 : ℂ) • ((smoothDiracWeylC (n + n)).hDiracDagger - (smoothDiracWeylC (n + n)).hDirac) ∧
      ∀ j : Fin n, complexCliffordConj (n + n) (hermWitt j) = hermWittDagger j := sorry

/-- **[BBDeSESS07c, §1], p. 2**: `I = 𝔣₁𝔣₁† ⋯ 𝔣ₙ𝔣ₙ†` is a self-adjoint idempotent, and the spinor
space is `ℂ_{2n} I = ℂ_n I`. -/
theorem section_1_idempotent :
    (complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).hermIdem =
        (complexEucGens (n + n)).hermIdem ∧
      complexCliffordConj (n + n) (complexEucGens (n + n)).hermIdem =
        (complexEucGens (n + n)).hermIdem ∧
      ∀ a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n),
        ∃ x ∈ cliffordN n, a * (complexEucGens (n + n)).hermIdem = x * (complexEucGens (n + n)).hermIdem := sorry

/-- **[BBDeSESS07c, §1], p. 2**: for `F : ℂⁿ → ℂ` holomorphic in each `zⱼ`, `∂_{z̄ⱼ} F = 0`, the
function `F 𝔣₁†𝔣₁ ⋯ 𝔣ₙ†𝔣ₙ` is Hermitean monogenic. -/
theorem section_1_holomorphic {F : cliffordSmoothFun (n + n)}
    (hF : ∀ ξ, ∃ c : ℂ, (coordEquiv (n + n)).symm (F ξ) =
      algebraMap ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) c)
    (hhol : ∀ j, (smoothDiracWeylC (n + n)).dzc j F = 0) :
    (smoothDiracWeylC (n + n)).hDirac (smoothMulRightCC (complexEucGens (n + n)).dualIdem F) = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger
        (smoothMulRightCC (complexEucGens (n + n)).dualIdem F) = 0 := sorry

/-- **[BBDeSESS07c, §1], p. 2**: for `G : ℂⁿ → ℂ` anti-holomorphic, `∂_{zⱼ} G = 0`, the function
`G I = G 𝔣₁𝔣₁† ⋯ 𝔣ₙ𝔣ₙ†` is Hermitean monogenic. -/
theorem section_1_antiholomorphic {G : cliffordSmoothFun (n + n)}
    (hG : ∀ ξ, ∃ c : ℂ, (coordEquiv (n + n)).symm (G ξ) =
      algebraMap ℂ (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) c)
    (hanti : ∀ j, (smoothDiracWeylC (n + n)).dz j G = 0) :
    (smoothDiracWeylC (n + n)).hDirac (smoothMulRightCC (complexEucGens (n + n)).hermIdem G) = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger
        (smoothMulRightCC (complexEucGens (n + n)).hermIdem G) = 0 := sorry

/-- **[BBDeSESS07c, §1], p. 2, as printed, is false**: "the corresponding projection operators
`½(1 ± J)`" are not projections, `(½(1 ± J))² = ±½J`; the projections are the `½(1 ± iJ)` of §2
(`section_2_projections`). -/
theorem section_1_projection_printed {J : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ}
    (hJ : J * J = -1) (hn : n ≠ 0) :
    ((1 / 2 : ℝ) • (1 + J)) * ((1 / 2 : ℝ) • (1 + J)) ≠ (1 / 2 : ℝ) • (1 + J) ∧
      ((1 / 2 : ℝ) • (1 + -J)) * ((1 / 2 : ℝ) • (1 + -J)) ≠ (1 / 2 : ℝ) • (1 + -J) := sorry

/-! §2 -/

/-- **[BBDeSESS07c, §2], p. 3**: if `J² = −1` on `ℝ^{0,m}`, then `(det J)² = (−1)^m`, whence `m` is
even. -/
theorem section_2_even {m : ℕ} {J : Matrix (Fin m) (Fin m) ℝ} (hJ : J * J = -1) :
    J.det ^ 2 = (-1) ^ m ∧ Even m := sorry

/-- **[BBDeSESS07c, §2], p. 3**: `½(1 ± iJ)` are projections; their images
`W^± = ½(1 ± iJ)[ℝ^{0,2n}]` are the eigenspaces `ker (J_ℂ ± i)`, and `ℂ^{2n} = W⁺ ⊕ W⁻`. -/
theorem section_2_projections {J : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ} (hJ : J * J = -1) :
    ((1 / 2 : ℂ) • (1 + Complex.I • complexify J)) * ((1 / 2 : ℂ) • (1 + Complex.I • complexify J)) =
        (1 / 2 : ℂ) • (1 + Complex.I • complexify J) ∧
      ((1 / 2 : ℂ) • (1 + (-Complex.I) • complexify J)) *
          ((1 / 2 : ℂ) • (1 + (-Complex.I) • complexify J)) =
        (1 / 2 : ℂ) • (1 + (-Complex.I) • complexify J) ∧
      (∀ v, ((1 / 2 : ℂ) • (1 + Complex.I • complexify J)) *ᵥ v ∈ complexStructureSpace J (-Complex.I) ∧
        (v ∈ complexStructureSpace J (-Complex.I) →
          ((1 / 2 : ℂ) • (1 + Complex.I • complexify J)) *ᵥ v = v)) ∧
      (∀ v, ((1 / 2 : ℂ) • (1 + (-Complex.I) • complexify J)) *ᵥ v ∈ complexStructureSpace J (- -Complex.I) ∧
        (v ∈ complexStructureSpace J (- -Complex.I) →
          ((1 / 2 : ℂ) • (1 + (-Complex.I) • complexify J)) *ᵥ v = v)) ∧
      complexStructureSpace J Complex.I ⊔ complexStructureSpace J (-Complex.I) = ⊤ ∧
      complexStructureSpace J Complex.I ⊓ complexStructureSpace J (-Complex.I) = ⊥ := sorry

/-- **[BBDeSESS07c, §2], p. 3**: an `SO(2n)`-element `A` leaves `W^±` invariant iff `AJ = JA`. -/
theorem section_2_invariant {J : Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ} (hJ : J * J = -1)
    (A : specialOrthogonalGroup (Fin 2 × Fin n) ℝ) :
    ((∀ v ∈ complexStructureSpace J (-Complex.I),
        complexify A.1 *ᵥ v ∈ complexStructureSpace J (-Complex.I)) ∧
      ∀ v ∈ complexStructureSpace J Complex.I, complexify A.1 *ᵥ v ∈ complexStructureSpace J Complex.I) ↔
      A.1 * J = J * A.1 := sorry

/-- **[BBDeSESS07c, §2], p. 3**: `A ∈ SO_J(2n)` has the form `[[B, C], [−C, B]]` with
`BBᵀ + CCᵀ = E` and `BCᵀ − CBᵀ = 0`, and `B ± iC ∈ U(n)`. -/
theorem section_2_blocks {A : specialOrthogonalGroup (Fin 2 × Fin n) ℝ}
    (hA : A ∈ specialOrthogonalJ (standardComplexStructure n)) :
    (∀ j k, A.1 (1, j) (1, k) = A.1 (0, j) (0, k) ∧ A.1 (1, j) (0, k) = -A.1 (0, j) (1, k)) ∧
      (∀ j l, ∑ k, (A.1 (0, j) (0, k) * A.1 (0, l) (0, k) + A.1 (0, j) (1, k) * A.1 (0, l) (1, k)) =
        if j = l then 1 else 0) ∧
      (∀ j l, ∑ k, (A.1 (0, j) (0, k) * A.1 (0, l) (1, k) - A.1 (0, j) (1, k) * A.1 (0, l) (0, k)) =
        0) ∧
      realBlockToComplex A.1 ∈ unitaryGroup (Fin n) ℂ ∧
      (realBlockToComplex A.1).map (starRingEnd ℂ) ∈ unitaryGroup (Fin n) ℂ := sorry

/-- **[BBDeSESS07c, §2], p. 3**: `SO_J(2n) = {A ∈ SO(2n) : AJ = JA}` is isomorphic with
`U(n, ℂ)`, `A ↦ B + iC`. -/
theorem section_2_unitary :
    ∃ φ : specialOrthogonalJ (standardComplexStructure n) ≃* unitaryGroup (Fin n) ℂ,
      ∀ A j k, (φ A : Matrix (Fin n) (Fin n) ℂ) j k =
        (A.1.1 (0, j) (0, k) : ℂ) + Complex.I * A.1.1 (0, j) (1, k) := sorry

/-- **[BBDeSESS07c, §2], p. 3**: `s_J = s₁ ⋯ sₙ`, `sⱼ = (1 − eⱼe_{n+j})/√2`, is the
`Spin(2n)`-element corresponding to `J`, and `Spin_J(2n) = {s ∈ Spin(2n) : s s_J = s_J s}`. -/
theorem section_2_sJ :
    (∀ j : Fin n, sPara j = (Real.sqrt 2 / 2) • 1 + (-(Real.sqrt 2 / 2)) •
        (euclideanCliffordGenerator (Fin.castAdd n j) * euclideanCliffordGenerator (Fin.natAdd n j))) ∧
      sJ n = ((List.finRange n).map sPara).prod ∧
      hermRotation (⟨sJ n, sJ_mem_spinGroup⟩ : spinGroup (euclideanQuadraticForm (n + n))) =
        standardComplexStructure n ∧
      ∀ s, s ∈ spinJ n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ s * sJ n = sJ n * s := sorry

/-- **[BBDeSESS07c, §2], p. 3**: as `SO(2n)` is doubly covered by `Spin(2n)`, `SO_J(2n)` is doubly
covered by `Spin_J(2n)`: under `s ↦ (X ↦ s X s̄)`, `Spin_J(2n)` is the preimage of `SO_J(2n)`, it
is mapped onto `SO_J(2n)`, and the kernel is `{±1}`. -/
theorem section_2_cover :
    (∀ s : spinGroup (euclideanQuadraticForm (n + n)),
      hermRotation s ∈ specialOrthogonalGroup (Fin 2 × Fin n) ℝ ∧
        ((s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n ↔
          hermRotation s * standardComplexStructure n = standardComplexStructure n * hermRotation s)) ∧
      (∀ A ∈ specialOrthogonalJ (standardComplexStructure n),
        ∃ s : spinGroup (euclideanQuadraticForm (n + n)),
          (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n ∧ hermRotation s = A.1) ∧
      ∀ s : spinGroup (euclideanQuadraticForm (n + n)), hermRotation s = 1 ↔
        (s : EuclideanCliffordAlgebra (n + n)) = 1 ∨ (s : EuclideanCliffordAlgebra (n + n)) = -1 := sorry

/-- **[BBDeSESS07c, §2], p. 3**: `Spin_J(2n)` is the group of the `s ∈ Spin(2n)` for which there
exists `θ > 0` with `s⁻¹ I = exp(−iθ) I`. -/
theorem section_2_unitarySpin (s : EuclideanCliffordAlgebra (n + n)) :
    s ∈ spinJ n ↔ s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 < θ ∧
      oneTmul (star s) * (complexEucGens (n + n)).hermIdem =
        Complex.exp (-(θ * Complex.I)) • (complexEucGens (n + n)).hermIdem := sorry

/-! §3.1 -/

/-- **[BBDeSESS07c, §3.1], p. 4**: `ℂ^{2n} ⊗ ℂ_{2n} = V₁ ⊕ V₂`, `π₁[v] = −(1/2n) ∑_γ e_γ ⊗ e_γ
(∑ₐ eₐ σₐ)` is the projection onto `V₁` along `V₂`, and `φ(∑ₐ eₐ ⊗ eₐ σ) = σ` is well defined. -/
theorem section_3_1_split (hn : n ≠ 0) (σ : Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (∃! p : (Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) ×
        (Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)),
        p.1 ∈ (complexEucGens (n + n)).gradV1 ∧ p.2 ∈ (complexEucGens (n + n)).gradV2 ∧
          σ = p.1 + p.2) ∧
      (complexEucGens (n + n)).gradProj σ ∈ (complexEucGens (n + n)).gradV1 ∧
      (σ ∈ (complexEucGens (n + n)).gradV1 → (complexEucGens (n + n)).gradProj σ = σ) ∧
      ((complexEucGens (n + n)).gradProj σ = 0 ↔ σ ∈ (complexEucGens (n + n)).gradV2) ∧
      ∀ τ τ', (∀ a, (complexEucGens (n + n)).G a * τ = (complexEucGens (n + n)).G a * τ') → τ = τ' := sorry

/-- **[BBDeSESS07c, §3.1], p. 4**: `V₁` and `V₂` are invariant under `Spin(2n)`, and
`φ(s · v) = s φ(v)` on `V₁`. -/
theorem section_3_1_invariant (s : spinGroup (euclideanQuadraticForm (n + n)))
    (σ : Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) (τ : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (σ ∈ (complexEucGens (n + n)).gradV1 → spinTensorAct s σ ∈ (complexEucGens (n + n)).gradV1) ∧
      (σ ∈ (complexEucGens (n + n)).gradV2 → spinTensorAct s σ ∈ (complexEucGens (n + n)).gradV2) ∧
      spinTensorAct s (fun a => (complexEucGens (n + n)).G a * τ) =
        fun a => (complexEucGens (n + n)).G a * (oneTmul (s : EuclideanCliffordAlgebra (n + n)) * τ) := sorry

/-- **[BBDeSESS07c, §3.1], p. 4**: `π₁[∇F] = −(1/2n) ∑_γ e_γ ⊗ e_γ (∑ₐ eₐ ∂ₐ F)`, isomorphic under
`φ` with `∂_X F`; and `∂_X` is invariant under `Spin(2n)`, `[∂_X, L(s)] = 0`. -/
theorem section_3_1_gradient (s : spinGroup (euclideanQuadraticForm (n + n))) :
    (smoothDiracWeylC (n + n)).gens.gradProj (smoothDiracWeylC (n + n)).D =
        (fun γ => (smoothDiracWeylC (n + n)).G γ *
          ((-(1 / ((n + n : ℕ) : ℂ))) • (smoothDiracWeylC (n + n)).dirac)) ∧
      (smoothDiracWeylC (n + n)).dirac * smoothSpinL s = smoothSpinL s * (smoothDiracWeylC (n + n)).dirac := sorry

/-! §3.2 -/

/-- **[BBDeSESS07c, §3.2], p. 4**: `π^± = ½(1 ± iJ)` on the first factor are complementary
projections, `∑ₐ eₐ ⊗ σₐ ↦ ∑ⱼ 𝔣ⱼ ⊗ (σⱼ + iσ_{n+j})`, resp. `∑ⱼ 𝔣ⱼᶜ ⊗ (σⱼ − iσ_{n+j})`. -/
theorem section_3_2_projections (σ : Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    plusProj σ = wittTuple (fun j => σ (Fin.castAdd n j) + Complex.I • σ (Fin.natAdd n j)) ∧
      minusProj σ = wittConjTuple (fun j => σ (Fin.castAdd n j) - Complex.I • σ (Fin.natAdd n j)) ∧
      plusProj σ + minusProj σ = σ ∧ plusProj (plusProj σ) = plusProj σ ∧
      minusProj (minusProj σ) = minusProj σ ∧ plusProj (minusProj σ) = 0 := sorry

/-- **[BBDeSESS07c, §3.2], p. 4**: `φ ∘ π₁` sends `π⁺[σ]` to `∑ⱼ 𝔣ⱼ(σⱼ + iσ_{n+j})` and `π⁻[σ]` to
`∑ⱼ 𝔣ⱼᶜ(σⱼ − iσ_{n+j})`, `𝔣ⱼᶜ = −𝔣ⱼ†` (up to the factor `−1/2n` of `π₁`), through `V₁^±`. -/
theorem section_3_2_phi (σ : Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (complexEucGens (n + n)).gradProj (plusProj σ) =
        (fun γ => (complexEucGens (n + n)).G γ * ((-(1 / ((n + n : ℕ) : ℂ))) •
          ∑ j, (complexEucGens (n + n)).witt j *
            (σ (Fin.castAdd n j) + Complex.I • σ (Fin.natAdd n j)))) ∧
      (complexEucGens (n + n)).gradProj (minusProj σ) =
        (fun γ => (complexEucGens (n + n)).G γ * ((-(1 / ((n + n : ℕ) : ℂ))) •
          ∑ j, (-(complexEucGens (n + n)).wittDagger j) *
            (σ (Fin.castAdd n j) - Complex.I • σ (Fin.natAdd n j)))) ∧
      (complexEucGens (n + n)).gradProj (plusProj σ) ∈ (complexEucGens (n + n)).gradV1Plus ∧
      (complexEucGens (n + n)).gradProj (minusProj σ) ∈ (complexEucGens (n + n)).gradV1Minus := sorry

/-- **[BBDeSESS07c, §3.2], p. 4**: the subspaces `V₁^±` are invariant under `Spin_J(2n)`. -/
theorem section_3_2_invariant (s : spinGroup (euclideanQuadraticForm (n + n)))
    (hs : (s : EuclideanCliffordAlgebra (n + n)) ∈ spinJ n)
    (σ : Fin (n + n) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    (σ ∈ (complexEucGens (n + n)).gradV1Plus →
        spinTensorAct s σ ∈ (complexEucGens (n + n)).gradV1Plus) ∧
      (σ ∈ (complexEucGens (n + n)).gradV1Minus →
        spinTensorAct s σ ∈ (complexEucGens (n + n)).gradV1Minus) := sorry

/-- **[BBDeSESS07c, §3.2], p. 4**: `π⁺[∇F] = 2 ∑ⱼ 𝔣ⱼ ⊗ ∂_{z̄ⱼ} F ↦ 2 ∂_z† F` and
`π⁻[∇F] = 2 ∑ⱼ 𝔣ⱼᶜ ⊗ ∂_{zⱼ} F ↦ −2 ∂_z F` under `φ ∘ π₁` (up to its factor `−1/2n`): `∂_z` and
`∂_z†` are generalized gradients. -/
theorem section_3_2_gradient :
    plusProj (smoothDiracWeylC (n + n)).D =
        wittTuple (fun j => (2 : ℂ) • (smoothDiracWeylC (n + n)).dzc j) ∧
      minusProj (smoothDiracWeylC (n + n)).D =
        wittConjTuple (fun j => (2 : ℂ) • (smoothDiracWeylC (n + n)).dz j) ∧
      (smoothDiracWeylC (n + n)).gens.gradProj (plusProj (smoothDiracWeylC (n + n)).D) =
        (fun γ => (smoothDiracWeylC (n + n)).G γ * ((-(1 / ((n + n : ℕ) : ℂ))) •
          ((2 : ℂ) • (smoothDiracWeylC (n + n)).hDiracDagger))) ∧
      (smoothDiracWeylC (n + n)).gens.gradProj (minusProj (smoothDiracWeylC (n + n)).D) =
        (fun γ => (smoothDiracWeylC (n + n)).G γ * ((-(1 / ((n + n : ℕ) : ℂ))) •
          ((-2 : ℂ) • (smoothDiracWeylC (n + n)).hDirac))) := sorry

/-- **[BBDeSESS07c, §3.2], p. 5**: for `s ∈ Spin_J(2n)` and `L(s)[G](X) = s G(s̄ X s)`,
`[∂_z, L(s)] = 0` and `[∂_z†, L(s)] = 0`. -/
theorem section_3_2_commute {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ spinJ n) :
    (smoothDiracWeylC (n + n)).hDirac * smoothSpinL ⟨s, hs.1⟩ =
        smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDirac ∧
      (smoothDiracWeylC (n + n)).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ =
        smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDiracDagger := sorry

end CliffordAnalysis.Comparator.BBDeSESS07c
