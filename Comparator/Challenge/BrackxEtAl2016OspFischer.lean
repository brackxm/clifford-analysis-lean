/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Quaternionic.SymplecticSpinorModules
public import CliffordAnalysis.Quaternionic.QuaternionicSpin
public import CliffordAnalysis.Quaternionic.QuaternionicDiracInvariance
public import CliffordAnalysis.Spherical.SpinorMonogenicInequivalence
public import ClassicalAnalysis.Algebra.QuaternionicLinear
public import ClassicalAnalysis.DiracWeyl.DiracWeylCasimir
public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorDecomposition
public import CliffordAnalysis.Quaternionic.SymplecticFischerCounterexample

/-!
# The comparator challenge: [BDeSELS16]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2016OspFischer.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Finset Module Matrix

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BDeSELS16

/-! ## §2: Clifford algebra -/

/-- **[BDeSELS16, (1)], p. 2**: `e_α e_β + e_β e_α = −2δ_{αβ}` in `ℝ_{0,m}`. -/
theorem display_1 {m : ℕ} (α β : Fin m) :
    euclideanCliffordGenerator α * euclideanCliffordGenerator β +
        euclideanCliffordGenerator β * euclideanCliffordGenerator α =
      if α = β then -2 else 0 := sorry

/-! ## §3: Euclidean and Hermitean Clifford analysis -/

/-- **[BDeSELS16, Proposition 1 and (2)], p. 3**: `P_d(ℝ^m; 𝕊) = ⨁ₛ X^s M_{d−s}(ℝ^m; 𝕊)`,
`𝕊 = ℂ_m I`, in each degree, independent and spanning. -/
theorem proposition_1 {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I)
    (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d := sorry

/-- **[BDeSELS16, Proposition 1], p. 3**: for a primitive idempotent `I`, each `X^p M_k(ℝ^m; 𝕊)` is
irreducible under the `L`-action of the (pin) group: an invariant subspace is `0` or everything. -/
theorem proposition_1_irreducible {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m}
    (hI : I * I = I) (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m, ∃ z : ℂ, I * c * I = z • I)
    {k p : ℕ} {V : Submodule ℂ (ComplexCliffordPolynomial m)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm m), ∀ f ∈ V,
      (pinHatActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower m p) := sorry

/-- **[BDeSELS16, Theorem 1], pp. 4–5**: `X`, `∂`, `r²`, `Δ`, `E + m/2` satisfy the relations of
`𝔬𝔰𝔭(1|2)`: `{X, X} = −2r²`, `{∂, ∂} = −2Δ`, `{∂, X} = −2(E + m/2)`, `[r², Δ] = −4(E + m/2)`,
`[E + m/2, r²] = 2r²`, `[E + m/2, Δ] = −2Δ`, `[X, r²] = 0`, `[X, Δ] = −2∂`, `[X, E + m/2] = −X`,
`Δ = −∂²`; with Proposition 1 the Fischer decomposition is the `𝔬𝔰𝔭(1|2)`-decomposition. -/
theorem theorem_1 {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m) :
    S.pos * S.pos + S.pos * S.pos = -2 * S.normSq ∧
      S.dirac * S.dirac + S.dirac * S.dirac = -2 * S.laplacian ∧
      S.dirac * S.pos + S.pos * S.dirac = -((2 : ℝ) • S.ospH) ∧
      S.normSq * S.laplacian - S.laplacian * S.normSq = -((4 : ℝ) • S.ospH) ∧
      S.ospH * S.normSq - S.normSq * S.ospH = 2 * S.normSq ∧
      S.ospH * S.laplacian - S.laplacian * S.ospH = -2 * S.laplacian ∧
      S.pos * S.normSq = S.normSq * S.pos ∧
      S.pos * S.laplacian - S.laplacian * S.pos = -2 * S.dirac ∧
      S.pos * S.ospH - S.ospH * S.pos = -S.pos ∧ S.laplacian = -(S.dirac * S.dirac) := sorry

/-- **[BDeSELS16, (3) ⇔ (4)], pp. 5–6**: `∂F = 0 = ∂_𝕀 F` iff `∂_z F = 0 = ∂_z† F`. -/
theorem display_3_4 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (F : V) :
    S.dirac • F = 0 ∧ S.twistDirac (twistI n) • F = 0 ↔ S.IsHermitianMonogenic F := sorry

/-- **[BDeSELS16, p. 5]**: the Witt basis (the negative of the paper's), its Grassmann and duality
identities. -/
theorem display_p5_witt {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
    (j k : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) ∧
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) ∧
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 := sorry

/-- **[BDeSELS16, pp. 5–6]**: `z = ∑ zₖ𝔣ₖ`, `z† = ∑ z̄ₖ𝔣ₖ†`, `∂_z = ∑ ∂_{zₖ}𝔣ₖ†`,
`∂_z† = ∑ ∂_{z̄ₖ}𝔣ₖ`, `X = z − z†`, `∂ = 2(∂_z† − ∂_z)` (the library's signs), and the Euler
operators `E_z`, `E_z†` and `β = ∑ 𝔣ⱼ†𝔣ⱼ`. -/
theorem display_p5_hermitean {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.hz = ∑ j, S.witt j * S.zCoord j ∧ S.hzDagger = ∑ j, S.wittDagger j * S.zcCoord j ∧
      S.hDirac = ∑ j, S.wittDagger j * S.dz j ∧ S.hDiracDagger = ∑ j, S.witt j * S.dzc j ∧
      S.pos = S.hz - S.hzDagger ∧ S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.hEuler = ∑ j, S.zCoord j * S.dz j ∧ S.hEulerDagger = ∑ j, S.zcCoord j * S.dzc j ∧
      S.spinEuler = ∑ j, S.wittDagger j * S.witt j := sorry

/-- **[BDeSELS16, (5)], p. 7**: `s_I ∈ Spin(2n)` corresponds to `𝕀_{2n}`: `s_I X s̄_I = 𝕀[X]`. -/
theorem display_5 {n : ℕ} (v : Fin (n + n) → ℝ) :
    sI n ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧
      sI n * CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) v * star (sI n) =
        CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) (complexI n v) := sorry

/-- **[BDeSELS16, Proposition 2 and (6)], p. 7**: the polynomials of degree `(k, l)` are the direct
sum of the `M_{·,·,j}` and the `w_s^{(i)} M_{·,·,j}`, `M_{·,·,j}` the Hermitean monogenics with
values
in `𝕊^j`, indexed by `(s, i, j)`. -/
theorem proposition_2 {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A) (𝔊 : CliffordGens A (n + n))
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 = hPolyHom A n k l ∧
      iSupIndep fun x : ℕ × Bool × ℕ => hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 := sorry

section Hermitean

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n)) {M₀ : M} {a b : ℕ} {k : ℂ}

/-- **[BDeSELS16, Theorem 2], pp. 7–8**: the operators `z`, `z†`, `∂_z`, `∂_z†`, `|z|²`, `Δ`,
`E_z + E_z† + n`, `E_z† − E_z + n − 2β` satisfy the relations of `𝔰𝔩(1|2)` in the Cartan–Weyl basis
`H`, `E^±`, `Z`, `F^±`, `F̄^±`; for `M₀` Hermitean monogenic of degree `(a, b)` and spinor degree
`k`
the module `Ĩ_{a,b,k} = span{w M₀}` is `𝔰𝔩(1|2)`-irreducible (`a + k ≠ 0`, `n + b − k ≠ 0`). -/
theorem theorem_2 (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0)
    (hE : S.hEuler M₀ = (a : ℂ) • M₀) (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀)
    (hβ : S.spinEuler M₀ = k • M₀) (hn : 0 < n) (hc₁ : (a : ℂ) + k ≠ 0)
    (hc₂ : (n : ℂ) + b - k ≠ 0) :
    (S.howeH * S.howeEp - S.howeEp * S.howeH = S.howeEp ∧
      S.howeH * S.howeEm - S.howeEm * S.howeH = -S.howeEm ∧
      S.howeEp * S.howeEm - S.howeEm * S.howeEp = (2 : ℂ) • S.howeH ∧
      S.howeZ * S.howeEp - S.howeEp * S.howeZ = 0 ∧
      S.howeZ * S.howeEm - S.howeEm * S.howeZ = 0 ∧
      S.howeZ * S.howeH - S.howeH * S.howeZ = 0) ∧
    ∀ U : Submodule ℂ M, U ≤ S.howeModule M₀ → (∀ u ∈ U, S.hz u ∈ U) →
      (∀ u ∈ U, S.hzDagger u ∈ U) → (∀ u ∈ U, S.hDirac u ∈ U) →
      (∀ u ∈ U, S.hDiracDagger u ∈ U) → U ≠ ⊥ → U = S.howeModule M₀ := sorry

/-- **[BDeSELS16, Remark 3], p. 8**: `Ĩ_{a,b,k} = U₁ ⊕ U₂ ⊕ W₁ ⊕ W₂`, the spans of `|z|^{2l} v` for
the four singular vectors `M₀`, `(c₁ z z† − c₂ z† z) M₀`, `z M₀`, `z† M₀`. -/
theorem remark_3 (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0)
    (hE : S.hEuler M₀ = (a : ℂ) • M₀) (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀)
    (hβ : S.spinEuler M₀ = k • M₀) (hn : 0 < n) :
    S.howeModule M₀ = lowestSpan S.howeEp M₀ ⊔ lowestSpan S.howeEp (S.howeQ M₀ a b k) ⊔
      lowestSpan S.howeEp (S.hz M₀) ⊔ lowestSpan S.howeEp (S.hzDagger M₀) ∧
    ∀ {x₁ x₄ x₂ x₃ : M}, x₁ ∈ lowestSpan S.howeEp M₀ →
      x₄ ∈ lowestSpan S.howeEp (S.howeQ M₀ a b k) → x₂ ∈ lowestSpan S.howeEp (S.hz M₀) →
      x₃ ∈ lowestSpan S.howeEp (S.hzDagger M₀) → x₁ + x₄ + x₂ + x₃ = 0 →
      x₁ = 0 ∧ x₄ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := sorry

end Hermitean

/-! ## §4: quaternionic Clifford analysis -/

section Quaternionic

variable {p : ℕ}

/-- **[BDeSELS16, p. 9]**: `𝕁_{4p} ∈ SO(4p)`, `𝕁² = −1`, `𝕁` anticommutes with `𝕀`;
`𝕂 = 𝕀𝕁 = −𝕁𝕀`, `𝕂² = −1`. -/
theorem display_p9_J_K :
    ClassicalAnalysis.quaternionicJ p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ ∧
      ClassicalAnalysis.quaternionicJ p * ClassicalAnalysis.quaternionicJ p = -1 ∧
      standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p)) ∧
      (ClassicalAnalysis.quaternionicK p =
          standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p ∧
        ClassicalAnalysis.quaternionicK p =
          -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p))) ∧
      ClassicalAnalysis.quaternionicK p * ClassicalAnalysis.quaternionicK p = -1 := sorry

/-- **[BDeSELS16, (7)], p. 9**: `s_J = s̃₁ ⋯ s̃ₚ ∈ Spin(4p)` corresponds to `𝕁_{4p}`. -/
theorem display_7 (v : Fin ((p + p) + (p + p)) → ℝ) :
    sQJ p ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) ∧
      sQJ p * CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p))) v * star (sQJ p) =
        CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p)))
          (quaternionicJMap p v) := sorry

/-- **[BDeSELS16, Definition 1 and (8)], p. 9**: `F` is quaternionic monogenic iff `∂F = 0`,
`∂_𝕀 F = 0`, `∂_𝕁 F = 0`, `∂_𝕂 F = 0`. -/
theorem definition_1 {R : Type*} [Ring R] [Algebra ℝ R] (S : DiracWeylSystem R (p + p + (p + p)))
    {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧
      S.twistDirac (twistJ p) • F = 0 ∧ S.twistDirac (twistK p) • F = 0 := sorry

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] (S : DiracWeylSystem R (p + p + (p + p)))

/-- **[BDeSELS16, p. 10]**: the Hermitean Dirac operators over the pairs `(2j − 1, 2j)`, their
`𝕁`-images `∂_z^J`, `∂_z^{†J}` and the variables `z^J`, `z^{†J}`. -/
theorem display_p10 :
    (S.hDirac = ∑ j : Fin p, (S.wittDagger (Fin.castAdd p j) * S.dz (Fin.castAdd p j) +
        S.wittDagger (Fin.natAdd p j) * S.dz (Fin.natAdd p j)) ∧
      S.hDiracDagger = ∑ j : Fin p, (S.witt (Fin.castAdd p j) * S.dzc (Fin.castAdd p j) +
        S.witt (Fin.natAdd p j) * S.dzc (Fin.natAdd p j))) ∧
    (S.twistHDirac (twistJ p) = ∑ j, (S.witt (Fin.castAdd p j) * S.dz (Fin.natAdd p j) -
        S.witt (Fin.natAdd p j) * S.dz (Fin.castAdd p j)) ∧
      S.twistHDiracDagger (twistJ p) = ∑ j, (S.wittDagger (Fin.castAdd p j) *
        S.dzc (Fin.natAdd p j) - S.wittDagger (Fin.natAdd p j) * S.dzc (Fin.castAdd p j))) ∧
    (S.twistHz (twistJ p) = ∑ k, (S.wittDagger (Fin.castAdd p k) * S.zCoord (Fin.natAdd p k) -
        S.wittDagger (Fin.natAdd p k) * S.zCoord (Fin.castAdd p k)) ∧
      S.twistHzDagger (twistJ p) = ∑ k, (S.witt (Fin.castAdd p k) * S.zcCoord (Fin.natAdd p k) -
        S.witt (Fin.natAdd p k) * S.zcCoord (Fin.castAdd p k))) := sorry

/-- **[BDeSELS16, p. 10]**: `∂`, `∂_𝕀`, `∂_𝕁`, `∂_𝕂` through `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}`
and conversely (the library's signs). -/
theorem display_p10_expressed :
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

/-- **[BDeSELS16, Proposition 3], p. 10**: `F` is quaternionic monogenic iff
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0`. -/
theorem proposition_3 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧
      S.twistHDirac (twistJ p) • F = 0 ∧ S.twistHDiracDagger (twistJ p) • F = 0 := sorry

end Quaternionic

/-- **[BDeSELS16, Proposition 4], p. 11**: `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}` commute with the
`L`-action of the spin elements whose rotations commute with `𝕀_{4p}` and `𝕁_{4p}` (`Sp(p)`). -/
theorem proposition_4 {p : ℕ} (s : spinGroup (euclideanQuadraticForm (p + p + (p + p))))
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

/-! ## §5: the symplectic cells -/

section Cells

variable {p : ℕ}

local notation "𝔚" => fockWitt (p + p)
local notation "𝕊" => symplecticSpinor p

/-- **[BDeSELS16, p. 11 and Lemma 1]**: `P = ∑ⱼ 𝔣_{2j}𝔣_{2j−1}`, `Q = ∑ⱼ 𝔣†_{2j−1}𝔣†_{2j} = P†`;
`[P, Q] = p − β`, `[p − β, P] = 2P`, `[p − β, Q] = −2Q`. -/
theorem lemma_1 :
    fockAdjoint (𝔚).sympP = (𝔚).sympQ ∧
      (𝔚).sympP * (𝔚).sympQ - (𝔚).sympQ * (𝔚).sympP = (p : ℂ) • 1 - (𝔚).spinEuler ∧
      (𝔚).sympP * (𝔚).spinEuler - (𝔚).spinEuler * (𝔚).sympP = (2 : ℂ) • (𝔚).sympP ∧
      (𝔚).sympQ * (𝔚).spinEuler - (𝔚).spinEuler * (𝔚).sympQ = (-2 : ℂ) • (𝔚).sympQ := sorry

/-- **[BDeSELS16, Lemma 2], p. 11**: `ker P|_{𝕊^r} = 0` for `r > p`, `ker Q|_{𝕊^r} = 0` for
`r < p`, `ker P|_{𝕊^p} = ker Q|_{𝕊^p}`. -/
theorem lemma_2 {r : ℕ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).S r) :
    (p < r → (𝕊).P x = 0 → x = 0) ∧ (r < p → (𝕊).Q x = 0 → x = 0) ∧
      LinearMap.ker (𝕊).P ⊓ (𝕊).S p = LinearMap.ker (𝕊).Q ⊓ (𝕊).S p := sorry

/-- **[BDeSELS16, p. 11]**: the cells `𝕊^r_r = ker P|_{𝕊^r}`, `𝕊^{2p−r}_r = ker Q|_{𝕊^{2p−r}}`,
`𝕊^{r+2k}_r = Qᵏ𝕊^r_r`, `𝕊^{2p−r−2k}_r = Pᵏ𝕊^{2p−r}_r`, the two families agreeing. -/
theorem display_p11_cells {r k : ℕ} (hr : r ≤ p) (hk : k ≤ p - r) :
    (𝕊).cell r 0 = LinearMap.ker (𝕊).P ⊓ (𝕊).S r ∧
      (𝕊).swap.cell r 0 = LinearMap.ker (𝕊).Q ⊓ (𝕊).S (2 * p - r) ∧
      (𝕊).cell r k = ((𝕊).cell r 0).map ((𝕊).Q ^ k) ∧
      (𝕊).swap.cell r k = ((𝕊).swap.cell r 0).map ((𝕊).P ^ k) ∧
      (𝕊).swap.cell r k = (𝕊).cell r (p - r - k) := sorry

/-- **[BDeSELS16, Lemma 3], pp. 11–12**: `ker P = ⊕_r 𝕊^r_r`, `ker Q = ⊕_r 𝕊^{2p−r}_r`; for
`r + k < p`, `Q : 𝕊^{r+2k}_r → 𝕊^{r+2k+2}_r` is an isomorphism with inverse `P/α_r^k`,
`α_r^k = (k + 1)(p − r − k) = α_r^{p−r−k−1}`; `PQ = α_r^k` on `𝕊^{r+2k}_r`, `QP = α_r^k` on
`𝕊^{r+2k+2}_r`. -/
theorem lemma_3 {r k : ℕ} (h : r + k < p) :
    (LinearMap.ker (𝕊).P = ⨆ s : Fin (p + 1), (𝕊).cell s 0 ∧
      LinearMap.ker (𝕊).Q = ⨆ s : Fin (p + 1), (𝕊).cell s (p - s)) ∧
    (((𝕊).cell r k).map (𝕊).Q = (𝕊).cell r (k + 1) ∧
      (∀ x ∈ (𝕊).cell r k, ((𝕊).alpha r k)⁻¹ • (𝕊).P ((𝕊).Q x) = x) ∧
      (∀ x ∈ (𝕊).cell r (k + 1), (𝕊).Q (((𝕊).alpha r k)⁻¹ • (𝕊).P x) = x)) ∧
    (𝕊).alpha r k = ((k : ℂ) + 1) * ((p : ℂ) - r - k) ∧
    (𝕊).alpha r k = (𝕊).alpha r (p - r - k - 1) ∧
    (∀ x ∈ (𝕊).cell r k, (𝕊).P ((𝕊).Q x) = (𝕊).alpha r k • x) ∧
    ∀ x ∈ (𝕊).cell r (k + 1), (𝕊).Q ((𝕊).P x) = (𝕊).alpha r k • x := sorry

/-- **[BDeSELS16, Proposition 5], p. 12**, given the theorem of the highest weight and Weyl's
dimension formula for `𝔰𝔭_{2p}(ℂ)` ([BDeSELS14]'s hypothesis): for `r ≤ p`,
`𝕊^r = ⨁_{j ≤ r/2} 𝕊^r_{r−2j}` and `𝕊^{2p−r} = ⨁_{j ≤ r/2} 𝕊^{2p−r}_{r−2j}`, each cell
`Sp(p)`-irreducible. -/
theorem proposition_5 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    ((𝕊).S r = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) j ∧
      iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) j) ∧
    ((𝕊).S ((2 * p - r : ℕ)) = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) (p - r + j) ∧
      iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) (p - r + j)) ∧
    ∀ {s k : ℕ}, s + k ≤ p → IsSpIrreducible p ((𝕊).cell s k) := sorry

end Cells

/-! ## §6: `osp(4|2)`-monogenic functions -/

section Osp

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

/-- **[BDeSELS16, p. 13]**:
`Q^{r,s}_{a,b} = P_{a,b}(ℝ^{4p}; 𝕊^r_s) ∩ ker(∂_z, ∂_z†, ∂_z^J, ∂_z^{†J})`,
`r = s + 2k`, in a module of the system. -/
theorem display_p13_Q {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (a b : ℂ) (s k : ℕ) (F : V) :
    S.IsQuatCellMonogenic a b s k F ↔ S.hEuler • F = a • F ∧ S.hEulerDagger • F = b • F ∧
      (∃ G : V, S.wittPair.sympP • G = 0 ∧ S.spinEuler • G = (s : ℂ) • G ∧
        F = (S.wittPair.sympQ ^ k) • G) ∧
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 := sorry

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 13]**: `𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}` and
`𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}` (the printed `𝓔†` is its negative, the
erratum of [BDeSELS15, p. 4], `sympEDagger_printed_eq`). -/
theorem display_p13_E :
    S.sympE = ∑ k, (S.zCoord (Fin.castAdd p k) * S.dzc (Fin.natAdd p k) -
        S.zCoord (Fin.natAdd p k) * S.dzc (Fin.castAdd p k)) ∧
      S.sympEDagger = ∑ k, (S.zcCoord (Fin.natAdd p k) * S.dz (Fin.castAdd p k) -
        S.zcCoord (Fin.castAdd p k) * S.dz (Fin.natAdd p k)) := sorry

/-- **[BDeSELS16, Lemma 5], p. 13**: `(E_z − E_z†, 𝓔, 𝓔†)` is an `𝔰𝔩(2)`-triple:
`[E_z − E_z†, 𝓔] = 2𝓔`, `[E_z − E_z†, 𝓔†] = −2𝓔†`, `[𝓔, 𝓔†] = E_z − E_z†`. -/
theorem lemma_5 :
    (S.hEuler - S.hEulerDagger) * S.sympE - S.sympE * (S.hEuler - S.hEulerDagger) =
        (2 : ℂ) • S.sympE ∧
      (S.hEuler - S.hEulerDagger) * S.sympEDagger - S.sympEDagger * (S.hEuler - S.hEulerDagger) =
        (-2 : ℂ) • S.sympEDagger ∧
      S.sympE * S.sympEDagger - S.sympEDagger * S.sympE = S.hEuler - S.hEulerDagger := sorry

/-- **[BDeSELS16, p. 14]**: within `𝒢₀`: `[H₁, 𝓔] = [H₁, 𝓔†] = 0`, `[H₂, 𝓔] = 2𝓔`,
`[H₂, 𝓔†] = −2𝓔†`, `[p − β, P] = 2P`, `[p − β, Q] = −2Q`, `[𝓔, 𝓔†] = E_z − E_z†`, `[P, Q] = p − β`,
`H₁ = E_z + E_z† + 2p`, `H₂ = E_z − E_z†`. -/
theorem table_G0 :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.sympE -
        S.sympE * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = 0 ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.sympEDagger -
        S.sympEDagger * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = 0 ∧
      (S.hEuler - S.hEulerDagger) * S.sympE - S.sympE * (S.hEuler - S.hEulerDagger) =
        (2 : ℂ) • S.sympE ∧
      (S.hEuler - S.hEulerDagger) * S.sympEDagger - S.sympEDagger * (S.hEuler - S.hEulerDagger) =
        (-2 : ℂ) • S.sympEDagger ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.wittPair.sympP -
        S.wittPair.sympP * ((p : ℂ) • (1 : R) - S.spinEuler) = (2 : ℂ) • S.wittPair.sympP ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.wittPair.sympQ -
        S.wittPair.sympQ * ((p : ℂ) • (1 : R) - S.spinEuler) = (-2 : ℂ) • S.wittPair.sympQ ∧
      S.sympE * S.sympEDagger - S.sympEDagger * S.sympE = S.hEuler - S.hEulerDagger ∧
      S.wittPair.sympP * S.wittPair.sympQ - S.wittPair.sympQ * S.wittPair.sympP =
        (p : ℂ) • (1 : R) - S.spinEuler := sorry

/-- **[BDeSELS16, p. 14]**: between `𝒢₀` and `𝒢₁`, the brackets of `H₁, H₂, p − β, 𝓔, 𝓔†, P, Q`
with `∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}`. -/
theorem table_G0_G1 :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hDirac - S.hDirac *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = -S.hDirac ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hDiracDagger - S.hDiracDagger *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = -S.hDiracDagger ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHDirac (twistJ p) -
        S.twistHDirac (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        -S.twistHDirac (twistJ p) ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        -S.twistHDiracDagger (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.hDirac - S.hDirac * (S.hEuler - S.hEulerDagger) = -S.hDirac ∧
      (S.hEuler - S.hEulerDagger) * S.hDiracDagger - S.hDiracDagger * (S.hEuler - S.hEulerDagger) =
        S.hDiracDagger ∧
      (S.hEuler - S.hEulerDagger) * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) *
        (S.hEuler - S.hEulerDagger) = -S.twistHDirac (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * (S.hEuler - S.hEulerDagger) =
        S.twistHDiracDagger (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hDirac - S.hDirac * ((p : ℂ) • (1 : R) - S.spinEuler) =
        -S.hDirac ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hDiracDagger - S.hDiracDagger *
        ((p : ℂ) • (1 : R) - S.spinEuler) = S.hDiracDagger ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) *
        ((p : ℂ) • (1 : R) - S.spinEuler) = S.twistHDirac (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * ((p : ℂ) • (1 : R) - S.spinEuler) =
        -S.twistHDiracDagger (twistJ p) ∧
      S.sympE * S.hDirac - S.hDirac * S.sympE = -S.twistHDiracDagger (twistJ p) ∧
      S.sympE * S.hDiracDagger - S.hDiracDagger * S.sympE = 0 ∧
      S.sympE * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.sympE = S.hDiracDagger ∧
      S.sympE * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) * S.sympE = 0 ∧
      S.sympEDagger * S.hDirac - S.hDirac * S.sympEDagger = 0 ∧
      S.sympEDagger * S.hDiracDagger - S.hDiracDagger * S.sympEDagger = S.twistHDirac (twistJ p) ∧
      S.sympEDagger * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.sympEDagger = 0 ∧
      S.sympEDagger * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
        S.sympEDagger = -S.hDirac ∧
      S.wittPair.sympP * S.hDirac - S.hDirac * S.wittPair.sympP = -S.twistHDirac (twistJ p) ∧
      S.wittPair.sympP * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympP = 0 ∧
      S.wittPair.sympP * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympP =
        0 ∧
      S.wittPair.sympP * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
        S.wittPair.sympP = S.hDiracDagger ∧
      S.wittPair.sympQ * S.hDirac - S.hDirac * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympQ =
        S.twistHDiracDagger (twistJ p) ∧
      S.wittPair.sympQ * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympQ =
        -S.hDirac ∧
      S.wittPair.sympQ * S.twistHDiracDagger (twistJ p) - S.twistHDiracDagger (twistJ p) *
        S.wittPair.sympQ = 0 := sorry

/-- **[BDeSELS16, p. 15]**: between `𝒢₀` and `𝒢₋₁`, the brackets of `H₁, H₂, p − β, 𝓔, 𝓔†, P, Q`
with `z, z†, z^J, z^{†J}`. -/
theorem table_G0_Gm1 :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hz - S.hz *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = S.hz ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hzDagger - S.hzDagger *
        (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = S.hzDagger ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHz (twistJ p) -
        S.twistHz (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        S.twistHz (twistJ p) ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.twistHzDagger (twistJ p) -
        S.twistHzDagger (twistJ p) * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
        S.twistHzDagger (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.hz - S.hz * (S.hEuler - S.hEulerDagger) = S.hz ∧
      (S.hEuler - S.hEulerDagger) * S.hzDagger - S.hzDagger * (S.hEuler - S.hEulerDagger) =
        -S.hzDagger ∧
      (S.hEuler - S.hEulerDagger) * S.twistHz (twistJ p) - S.twistHz (twistJ p) *
        (S.hEuler - S.hEulerDagger) = S.twistHz (twistJ p) ∧
      (S.hEuler - S.hEulerDagger) * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        (S.hEuler - S.hEulerDagger) = -S.twistHzDagger (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hz - S.hz * ((p : ℂ) • (1 : R) - S.spinEuler) = S.hz ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.hzDagger - S.hzDagger *
        ((p : ℂ) • (1 : R) - S.spinEuler) = -S.hzDagger ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHz (twistJ p) - S.twistHz (twistJ p) *
        ((p : ℂ) • (1 : R) - S.spinEuler) = -S.twistHz (twistJ p) ∧
      ((p : ℂ) • (1 : R) - S.spinEuler) * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        ((p : ℂ) • (1 : R) - S.spinEuler) = S.twistHzDagger (twistJ p) ∧
      S.sympE * S.hz - S.hz * S.sympE = 0 ∧
      S.sympE * S.hzDagger - S.hzDagger * S.sympE = -S.twistHz (twistJ p) ∧
      S.sympE * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.sympE = 0 ∧
      S.sympE * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.sympE = S.hz ∧
      S.sympEDagger * S.hz - S.hz * S.sympEDagger = S.twistHzDagger (twistJ p) ∧
      S.sympEDagger * S.hzDagger - S.hzDagger * S.sympEDagger = 0 ∧
      S.sympEDagger * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.sympEDagger = -S.hzDagger ∧
      S.sympEDagger * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) * S.sympEDagger = 0 ∧
      S.wittPair.sympP * S.hz - S.hz * S.wittPair.sympP = 0 ∧
      S.wittPair.sympP * S.hzDagger - S.hzDagger * S.wittPair.sympP = -S.twistHzDagger (twistJ p) ∧
      S.wittPair.sympP * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.wittPair.sympP = S.hz ∧
      S.wittPair.sympP * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        S.wittPair.sympP = 0 ∧
      S.wittPair.sympQ * S.hz - S.hz * S.wittPair.sympQ = S.twistHz (twistJ p) ∧
      S.wittPair.sympQ * S.hzDagger - S.hzDagger * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.twistHz (twistJ p) - S.twistHz (twistJ p) * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.twistHzDagger (twistJ p) - S.twistHzDagger (twistJ p) *
        S.wittPair.sympQ = -S.hzDagger := sorry

/-- **[BDeSELS16, p. 15]**: between `𝒢₀` and `𝒢_{±2}`. -/
theorem table_G0_G2 :
    (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.laplacian -
        S.laplacian * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) =
          (-2 : ℂ) • S.laplacian ∧
      (S.hEuler - S.hEulerDagger) * S.laplacian - S.laplacian * (S.hEuler - S.hEulerDagger) = 0 ∧
      S.sympE * S.laplacian - S.laplacian * S.sympE = 0 ∧
      S.sympEDagger * S.laplacian - S.laplacian * S.sympEDagger = 0 ∧
      (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) * S.hNormSq -
        S.hNormSq * (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) = (2 : ℂ) • S.hNormSq ∧
      (S.hEuler - S.hEulerDagger) * S.hNormSq - S.hNormSq * (S.hEuler - S.hEulerDagger) = 0 ∧
      S.sympE * S.hNormSq - S.hNormSq * S.sympE = 0 ∧
      S.sympEDagger * S.hNormSq - S.hNormSq * S.sympEDagger = 0 := sorry

/-- **[BDeSELS16, p. 15]**: the odd operators against `Δ` and `|z|²`: `𝒢₁` and `𝒢₂` commute,
`[∂_z, |z|²] = z†`, …, `[z, Δ] = −4∂_z†`, …, `𝒢₋₁` and `𝒢₋₂` commute. -/
theorem table_G1_G2 :
    S.hDirac * S.laplacian - S.laplacian * S.hDirac = 0 ∧
      S.hDiracDagger * S.laplacian - S.laplacian * S.hDiracDagger = 0 ∧
      S.twistHDirac (twistJ p) * S.laplacian - S.laplacian * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.laplacian -
        S.laplacian * S.twistHDiracDagger (twistJ p) = 0 ∧
      S.hDirac * S.hNormSq - S.hNormSq * S.hDirac = S.hzDagger ∧
      S.hDiracDagger * S.hNormSq - S.hNormSq * S.hDiracDagger = S.hz ∧
      S.twistHDirac (twistJ p) * S.hNormSq - S.hNormSq * S.twistHDirac (twistJ p) =
        S.twistHzDagger (twistJ p) ∧
      S.twistHDiracDagger (twistJ p) * S.hNormSq - S.hNormSq * S.twistHDiracDagger (twistJ p) =
        S.twistHz (twistJ p) ∧
      S.hz * S.laplacian - S.laplacian * S.hz = (-4 : ℂ) • S.hDiracDagger ∧
      S.hzDagger * S.laplacian - S.laplacian * S.hzDagger = (-4 : ℂ) • S.hDirac ∧
      S.twistHz (twistJ p) * S.laplacian - S.laplacian * S.twistHz (twistJ p) =
        (-4 : ℂ) • S.twistHDiracDagger (twistJ p) ∧
      S.twistHzDagger (twistJ p) * S.laplacian - S.laplacian * S.twistHzDagger (twistJ p) =
        (-4 : ℂ) • S.twistHDirac (twistJ p) ∧
      S.hz * S.hNormSq - S.hNormSq * S.hz = 0 ∧
      S.hzDagger * S.hNormSq - S.hNormSq * S.hzDagger = 0 ∧
      S.twistHz (twistJ p) * S.hNormSq - S.hNormSq * S.twistHz (twistJ p) = 0 ∧
      S.twistHzDagger (twistJ p) * S.hNormSq - S.hNormSq * S.twistHzDagger (twistJ p) = 0 := sorry

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]**: `[Δ, |z|²] = 4(E_z + E_z† + 2p)`. -/
theorem table_G2_Gm2 :
    S.laplacian * S.hNormSq - S.hNormSq * S.laplacian =
      (4 : ℂ) • (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) := sorry

/-- **[BDeSELS16, Lemma 6], p. 13**: the three `𝔰𝔩(2)`-triples `(E_z + E_z† + 2p, ½|z|², −½Δ)`,
`(E_z − E_z†, 𝓔, 𝓔†)`, `(p − β, P, Q)` commute mutually. -/
theorem lemma_6 :
    Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) (S.hEuler - S.hEulerDagger) ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.sympE ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.sympEDagger ∧
      Commute S.hNormSq (S.hEuler - S.hEulerDagger) ∧ Commute S.hNormSq S.sympE ∧
      Commute S.hNormSq S.sympEDagger ∧
      Commute S.laplacian (S.hEuler - S.hEulerDagger) ∧ Commute S.laplacian S.sympE ∧
      Commute S.laplacian S.sympEDagger ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R))
        ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.wittPair.sympP ∧
      Commute (S.hEuler + S.hEulerDagger + (2 * p : ℂ) • (1 : R)) S.wittPair.sympQ ∧
      Commute S.hNormSq ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute S.hNormSq S.wittPair.sympP ∧ Commute S.hNormSq S.wittPair.sympQ ∧
      Commute S.laplacian ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute S.laplacian S.wittPair.sympP ∧ Commute S.laplacian S.wittPair.sympQ ∧
      Commute (S.hEuler - S.hEulerDagger) ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute (S.hEuler - S.hEulerDagger) S.wittPair.sympP ∧
      Commute (S.hEuler - S.hEulerDagger) S.wittPair.sympQ ∧
      Commute S.sympE ((p : ℂ) • (1 : R) - S.spinEuler) ∧ Commute S.sympE S.wittPair.sympP ∧
      Commute S.sympE S.wittPair.sympQ ∧
      Commute S.sympEDagger ((p : ℂ) • (1 : R) - S.spinEuler) ∧
      Commute S.sympEDagger S.wittPair.sympP ∧ Commute S.sympEDagger S.wittPair.sympQ := sorry

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 15]: the Hermitean odd–odd anticommutators**: `{z, z†} = |z|²`,
`Δ = 4{∂_z, ∂_z†}`, `{∂_z, z} = E_z + β`, `{∂_z†, z†} = E_z† + 2p − β`,
`{∂_z, z†} = 0 = {∂_z†, z}`. -/
theorem table_odd_hermitean :
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
      S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler ∧
      S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
        (((p + p : ℕ) : R) - S.spinEuler) + S.hEulerDagger ∧
      S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 ∧
      S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 := sorry

/-- **[BDeSELS16, p. 15]: the twisted odd–odd anticommutators**: `{z^J, z^{†J}} = |z|²`,
`{∂_z^J, ∂_z^{†J}} = ¼Δ`, `{∂_z^J, z^J} = E_z + 2p − β`, `{∂_z^{†J}, z^{†J}} = E_z† + β`,
`{∂_z^J, z^{†J}} = 0 = {∂_z^{†J}, z^J}`; `{∂_z^{†J}, z} = 𝓔`, `{∂_z^J, z†} = −𝓔†`,
`{∂_z†, z^J} = −𝓔`, `{∂_z, z^{†J}} = 𝓔†`. -/
theorem table_odd_twisted :
    (S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHz (twistJ p) = S.hNormSq ∧
      S.twistHDirac (twistJ p) * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.twistHDirac (twistJ p) = (1 / 4 : ℂ) • S.laplacian ∧
      S.twistHDirac (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDirac (twistJ p) =
          S.hEuler + ((p + p : ℕ) : R) - S.spinEuler ∧
      S.twistHDiracDagger (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHDiracDagger (twistJ p) =
          S.hEulerDagger + S.spinEuler ∧
      S.twistHDirac (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDiracDagger (twistJ p) = 0) ∧
    (S.twistHDiracDagger (twistJ p) * S.hz + S.hz * S.twistHDiracDagger (twistJ p) = S.sympE ∧
      -(S.twistHDirac (twistJ p) * S.hzDagger + S.hzDagger * S.twistHDirac (twistJ p)) =
        S.sympEDagger ∧
      S.hDiracDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDiracDagger =
        -S.sympE ∧
      S.hDirac * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDirac =
        S.sympEDagger) := sorry

/-- **[BDeSELS16, p. 15]: the remaining odd–odd anticommutators**: `{z, ∂_z^J} = −2P`,
`{z†, ∂_z^{†J}} = 2Q`, `{∂_z, z^J} = −2Q`, `{∂_z†, z^{†J}} = 2P`, the eight mixed ones vanish and
the twisted odd operators square to `0`. -/
theorem table_odd_mixed :
    (S.hz * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hz =
        (-2 : ℂ) • S.wittPair.sympP ∧
      S.hzDagger * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hzDagger =
        (2 : ℂ) • S.wittPair.sympQ ∧
      S.hDirac * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDirac =
        (-2 : ℂ) • S.wittPair.sympQ ∧
      S.hDiracDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDiracDagger =
        (2 : ℂ) • S.wittPair.sympP) ∧
    (S.hz * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hzDagger = 0 ∧
      S.hz * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hz = 0 ∧
      S.hzDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hzDagger = 0 ∧
      S.hDirac * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDirac = 0 ∧
      S.hDiracDagger * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.hDiracDagger = 0 ∧
      S.hDirac * S.twistHDiracDagger (twistJ p) + S.twistHDiracDagger (twistJ p) * S.hDirac = 0 ∧
      S.hDiracDagger * S.twistHDirac (twistJ p) + S.twistHDirac (twistJ p) * S.hDiracDagger = 0) ∧
    (S.twistHz (twistJ p) * S.twistHz (twistJ p) = 0 ∧
      S.twistHzDagger (twistJ p) * S.twistHzDagger (twistJ p) = 0 ∧
      S.twistHDirac (twistJ p) * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.twistHDiracDagger (twistJ p) = 0) := sorry

/-- **[BDeSELS16, Proposition 6], p. 16**: if `F` is quaternionic monogenic, so are `𝓔F`, `𝓔†F`,
`PF`, `QF`. -/
theorem proposition_6 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] {F : V} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.sympE • F) ∧ S.IsQuaternionicMonogenic (S.sympEDagger • F) ∧
      S.IsQuaternionicMonogenic (S.wittPair.sympP • F) ∧
      S.IsQuaternionicMonogenic (S.wittPair.sympQ • F) := sorry

/-- **[BDeSELS16, Definition 2], p. 16**: `F` is `osp(4|2)`-monogenic iff it is quaternionic
monogenic and `𝓔F = 0 = PF`. -/
theorem definition_2 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    (F : V) :
    S.IsOspMonogenic F ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧ S.twistHDirac (twistJ p) • F = 0 ∧
        S.twistHDiracDagger (twistJ p) • F = 0 ∧ S.sympE • F = 0 ∧ S.wittPair.sympP • F = 0 := sorry

end Osp

/-- **[BDeSELS16, Lemma 4], p. 13**: `𝓔` and `𝓔†` are `Sp(p)`-invariant: they commute with the
basis of `𝔰𝔭_{2p}(ℂ)` acting on `ℂ[z, z̄]`. -/
theorem lemma_4 {p : ℕ} {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    sympE p * g = g * sympE p ∧ sympEDagger p * g = g * sympEDagger p := sorry

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {p : ℕ}
  (𝔊 : CliffordGens A (p + p + (p + p)))

omit [FiniteDimensional ℂ A] in
/-- **[BDeSELS16, Definition 3], p. 16**, in the polynomial model: `S^r_{a,b} = Q^{r,r}_{a,b} ∩
ker 𝓔`, `S^{r†}_{a,b} = Q^{r,r}_{a,b} ∩ ker 𝓔†` (`ker P` is built into the values), `T^r_{a,b}`,
`T^{r†}_{a,b}` the same with values in `ker Q ∩ 𝕊^r`. -/
theorem definition_3 (r : ℕ) (a b : ℤ) :
    ospCellS 𝔊 r a b = quatMonIn 𝔊 (cellPoly 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympE p)) ∧
      ospCellSDagger 𝔊 r a b =
        quatMonIn 𝔊 (cellPoly 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympEDagger p)) ∧
      ospCellT 𝔊 r a b = quatMonIn 𝔊 (cellPolyTop 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympE p)) ∧
      ospCellTDagger 𝔊 r a b =
        quatMonIn 𝔊 (cellPolyTop 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympEDagger p)) ∧
      cellPoly 𝔊 r = LinearMap.ker (hPolyDW 𝔊).wittPair.sympP ⊓
        Module.End.eigenspace (hPolyDW 𝔊).spinEuler r := sorry

/-- **[BDeSELS16, Remark 5], p. 16**: `Q^{r,r}_{a,b} ∩ ker 𝓔† = 0` for `a > b`,
`Q^{r,r}_{a,b} ∩ ker 𝓔 = 0` for `a < b`, `S^r_{a,a} = S^{r†}_{a,a}`, `T^r_{a,a} = T^{r†}_{a,a}`. -/
theorem remark_5 (r : ℕ) :
    (∀ a b : ℤ, b < a → ospCellSDagger 𝔊 r a b = ⊥) ∧ (∀ a b : ℤ, a < b → ospCellS 𝔊 r a b = ⊥) ∧
      (∀ a : ℤ, ospCellS 𝔊 r a a = ospCellSDagger 𝔊 r a a) ∧
      ∀ a : ℤ, ospCellT 𝔊 r a a = ospCellTDagger 𝔊 r a a := sorry

/-- **[BDeSELS16, Proposition 8], p. 18**: `Q^{r,r}_{a,b} = ⨁_{t=0}^{a} 𝓔†^{b−a+t} S^r_{b+t,a−t}`,
the terms with a negative power omitted, the sum direct. -/
theorem proposition_8 (r a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)), (ospCellS 𝔊 r ((b + t : ℕ) : ℤ)
      ((a - t : ℕ) : ℤ)).map (hzPolyOp A (sympEDagger p) ^ (b + t - a)) =
        quatMonIn 𝔊 (cellPoly 𝔊 r) a b ∧
      iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
        (ospCellS 𝔊 r ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map
          (hzPolyOp A (sympEDagger p) ^ (b + t.1 - a)) := sorry

/-- **[BDeSELS16, Corollary 1], p. 18**: for `r + k ≤ p`,
`Q^{r+2k,r}_{a,b} = ⨁_{t=0}^{a} 𝓔†^{b−a+t} Qᵏ S^r_{b+t,a−t}`, the sum direct. -/
theorem corollary_1 {r k : ℕ} (hrk : r + k ≤ p) (a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)), ((ospCellS 𝔊 r ((b + t : ℕ) : ℤ)
      ((a - t : ℕ) : ℤ)).map ((hPolyDW 𝔊).wittPair.sympQ ^ k)).map
        (hzPolyOp A (sympEDagger p) ^ (b + t - a)) = quatMonIn 𝔊 (cellPolyShift 𝔊 r k) a b ∧
      iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
        ((ospCellS 𝔊 r ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map
          ((hPolyDW 𝔊).wittPair.sympQ ^ k)).map (hzPolyOp A (sympEDagger p) ^ (b + t.1 - a)) := sorry

end Model

/-! ## §7: Fischer decomposition into `Sp(p)`-irreducibles -/

section Scalar

variable {p : ℕ}

/-- **[BDeSELS16, Definition 4], p. 16**: `H^S_{a,b} = H_{a,b}(ℝ^{4p}; ℂ) ∩ ker 𝓔`,
`H^{†S}_{a,b} = H_{a,b}(ℝ^{4p}; ℂ) ∩ ker 𝓔†`. -/
theorem definition_4 (a b : ℤ) :
    sympHarmS p a b = sympHarm p a b ⊓ LinearMap.ker (sympE p) ∧
      sympHarmSDagger p a b = sympHarm p a b ⊓ LinearMap.ker (sympEDagger p) := sorry

/-- **[BDeSELS16, Theorem 3], p. 17** ([BDeSELS14b]): `H_{a,b} = ⨁_{j ≤ b} 𝓔†^j H^S_{a+j,b−j}` and
`H_{a,b} = ⨁_{j ≤ a} 𝓔^j H^{†S}_{a−j,b+j}`, both direct. -/
theorem theorem_3 (a b : ℕ) :
    (⨆ j : Fin (b + 1), (sympHarmS p ((a : ℤ) + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map
        (sympEDagger p ^ (j : ℕ)) = sympHarm p a b ∧
      iSupIndep fun j : Fin (b + 1) =>
        (sympHarmS p ((a : ℤ) + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map (sympEDagger p ^ (j : ℕ))) ∧
    ⨆ j : Fin (a + 1),
        (sympHarmSDagger p ((a : ℤ) - (j : ℕ)) ((b : ℤ) + (j : ℕ))).map (sympE p ^ (j : ℕ)) =
      sympHarm p a b ∧
    iSupIndep fun j : Fin (a + 1) =>
        (sympHarmSDagger p ((a : ℤ) - (j : ℕ)) ((b : ℤ) + (j : ℕ))).map (sympE p ^ (j : ℕ)) := sorry

/-- **[BDeSELS16, Theorem 3], p. 17**, given the cited highest weight theory of `𝔰𝔭_{2p}(ℂ)`
([BDeSELS14b]'s hypothesis), `p ≥ 2`, `a ≥ b`: `H^S_{a,b}` and `H^{†S}_{b,a}` are irreducible. -/
theorem theorem_3_irreducible (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) {a b : ℕ}
    (hab : b ≤ a) :
    IsPolySpIrreducible (q + 2) (sympHarmS (q + 2) a b) ∧
      IsPolySpIrreducible (q + 2) (sympHarmSDagger (q + 2) b a) := sorry

/-- **[BDeSELS16, Lemma 7], p. 17**: for `a ≥ b`, `𝓔†^t` is injective on `H^S_{a,b}` for
`t ≤ a − b` and `𝓔†^{a−b+1} H^S_{a,b} = 0`, so `V_{a−b} = ⨁_{t ≤ a−b} 𝓔†^t H^S_{a,b}` (direct) has
`a − b + 1` weight spaces, and the string of each `h ∈ H^S_{a,b}` is an irreducible `𝔰𝔩(2)`-module.
-/
theorem lemma_7 {a b : ℕ} (hab : b ≤ a) :
    ((∀ t : ℕ, (b : ℤ) + t ≤ a → ∀ h ∈ sympHarmS p a b, (sympEDagger p ^ t) h = 0 → h = 0) ∧
      (∀ h ∈ sympHarmS p a b, (sympEDagger p ^ (((a : ℤ) - b).toNat + 1)) h = 0) ∧
      iSupIndep fun t : Fin (((a : ℤ) - b).toNat + 1) =>
        (sympHarmS p a b).map (sympEDagger p ^ (t : ℕ))) ∧
    ∀ {h : HZPoly (p + p)}, h ∈ sympHarmS p a b → ∀ U ≤ lowestSpan (sympEDagger p) h,
      (∀ u ∈ U, sympEDagger p u ∈ U) → (∀ u ∈ U, sympE p u ∈ U) → U ≠ ⊥ →
        U = lowestSpan (sympEDagger p) h := sorry

/-- **[BDeSELS16, Lemma 8], p. 17**: for `t ≤ c = a − b`, `𝓔†^t H^S_{a,b} = 𝓔^{a−b−t} H^{†S}_{b,a}`
(equal, not only isomorphic). -/
theorem lemma_8 (b : ℤ) {c t : ℕ} (ht : t ≤ c) :
    (sympHarmS p (b + c) b).map (sympEDagger p ^ t) =
      (sympHarmSDagger p b (b + c)).map (sympE p ^ (c - t)) := sorry

/-- **[BDeSELS16, Proposition 7], p. 18**:
`H_{a,b}(ℝ^{4p}; ℂ) = ⨁_{t=0}^{a} 𝓔†^{b−a+t} H^S_{b+t,a−t}`,
the terms with a negative power omitted, the sum direct. -/
theorem proposition_7 (a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)),
      (sympHarmS p ((b + t : ℕ) : ℤ) ((a - t : ℕ) : ℤ)).map (sympEDagger p ^ (b + t - a)) =
        sympHarm p a b ∧
    iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
      (sympHarmS p ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map (sympEDagger p ^ (b + t.1 - a)) := sorry

end Scalar

section Chain

variable {p : ℕ}

local notation "𝕊" => symplecticSpinor p

/-- **[BDeSELS16, p. 18]**, the decomposition of `P(ℝ^{4p}; 𝕊) = P(ℝ^{4p}; ℂ) ⊗ 𝕊`: for `p ≥ 1`,
`P(ℝ^{4p}; 𝕊) = ⨁ |z|^{2ℓ} 𝓔†^t H^S_{a,b} ⊗ Qʲ 𝕊^r_r`, the sum over `(ℓ, t, a, b)` and the cells
`(r, j)` (the summands off `t ≤ a − b`, `r + j ≤ p` are `0`), direct. -/
theorem display_p18 (hp : 0 < p) :
    ⨆ x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ),
        tensorSub (sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) ((𝕊).cell x.2.1 x.2.2) = ⊤ ∧
      iSupIndep fun x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
        tensorSub (sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) ((𝕊).cell x.2.1 x.2.2) := sorry

end Chain

section Projection

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module R V] [IsScalarTower ℂ R V]

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 19]: `π_{ker P}`**: for `βT = rT`, `P²T = 0`:
`P (T − QPT/(p − r + 2)) = 0`; for `P³T = 0`:
`P (T − QPT/(p − r + 2) + Q²P²T/(2(p − r + 3)(p − r + 2))) = 0`. -/
theorem display_p19_projP {T : V} {r : ℕ} (hT : S.spinEuler • T = (r : ℂ) • T)
    (hr2 : (p : ℂ) - r + 2 ≠ 0) (hr3 : (p : ℂ) - r + 3 ≠ 0) :
    (S.wittPair.sympP • S.wittPair.sympP • T = 0 → S.wittPair.sympP • (T -
      (1 / ((p : ℂ) - r + 2)) • (S.wittPair.sympQ * S.wittPair.sympP) • T) = 0) ∧
    (S.wittPair.sympP • S.wittPair.sympP • S.wittPair.sympP • T = 0 →
      S.wittPair.sympP • (T - (1 / ((p : ℂ) - r + 2)) • (S.wittPair.sympQ * S.wittPair.sympP) • T +
        (1 / (2 * ((p : ℂ) - r + 3) * ((p : ℂ) - r + 2))) •
          (S.wittPair.sympQ * S.wittPair.sympQ * S.wittPair.sympP * S.wittPair.sympP) • T) = 0) := sorry

/-- **[BDeSELS16, pp. 19–20]: `π_{ker 𝓔}`**: for `T` of bidegree `(a, b)`, `𝓔²T = 0`:
`𝓔 (T − 𝓔†𝓔T/(a − b + 2)) = 0`; for `𝓔³T = 0`:
`𝓔 (T − 𝓔†𝓔T/(a − b + 2) + 𝓔†²𝓔²T/(2(a − b + 3)(a − b + 2))) = 0`. -/
theorem display_p19_projE {T : V} {a b : ℕ} (ha : S.hEuler • T = (a : ℂ) • T)
    (hb : S.hEulerDagger • T = (b : ℂ) • T) (h2 : (a : ℂ) - b + 2 ≠ 0)
    (h3 : (a : ℂ) - b + 3 ≠ 0) :
    (S.sympE • S.sympE • T = 0 →
      S.sympE • (T - (1 / ((a : ℂ) - b + 2)) • (S.sympEDagger * S.sympE) • T) = 0) ∧
    (S.sympE • S.sympE • S.sympE • T = 0 →
      S.sympE • (T - (1 / ((a : ℂ) - b + 2)) • (S.sympEDagger * S.sympE) • T +
        (1 / (2 * ((a : ℂ) - b + 3) * ((a : ℂ) - b + 2))) •
          (S.sympEDagger * S.sympEDagger * S.sympE * S.sympE) • T) = 0) := sorry

omit [Algebra ℝ R] in
/-- **[BDeSELS16, p. 20]: `π_{ker Δ}`**: for `T` of bidegree `(a, b)` with `Δ³T = 0`,
`Δ (T − r²ΔT/(4(2p + a + b − 2)) + r⁴Δ²T/(32(2p + a + b − 2)(2p + a + b − 3))) = 0`. -/
theorem display_p20_projLaplacian {T : V} {a b : ℕ} (ha : S.hEuler • T = (a : ℂ) • T)
    (hb : S.hEulerDagger • T = (b : ℂ) • T)
    (hΔ : S.laplacian • S.laplacian • S.laplacian • T = 0)
    (h2 : 2 * (p : ℂ) + a + b - 2 ≠ 0) (h3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.laplacian • (T - (1 / (4 * (2 * (p : ℂ) + a + b - 2))) • (S.hNormSq * S.laplacian) • T +
      (1 / (32 * (2 * (p : ℂ) + a + b - 2) * (2 * (p : ℂ) + a + b - 3))) •
        (S.hNormSq * S.hNormSq * S.laplacian * S.laplacian) • T) = 0 := sorry

end Projection

/-! ## §7: the components `S^{r,α}_{a,b}` of pp. 19–21 -/

section Words

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module R V] [IsScalarTower ℂ R V]

/-- **[BDeSELS16, p. 20]: `S^{r,1}_{a,b} := π[zS^{r+1}_{a−1,b}]`**:
for `F ∈ S^{r+1}_{a−1,b}`, `π[zF] = (ospWordExpr 1) F`. -/
theorem component_1 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.ospPi a b r • (S.hz • F) = S.ospWordExpr 1 a b r • F := sorry

/-- `S^{r,1}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_1_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.laplacian • (S.ospWordExpr 1 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 1 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 1 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,2}_{a,b} := π[z^{†J}S^{r+1}_{a,b−1}]`**:
for `F ∈ S^{r+1}_{a,b−1}`, `π[z^{†J}F] = (ospWordExpr 2) F`. -/
theorem component_2 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.ospPi a b r • (S.twistHzDagger (twistJ p) • F) = S.ospWordExpr 2 a b r • F := sorry

/-- `S^{r,2}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_2_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) a (b - 1) F)
    (hA : a - b + 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 2 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 2 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 2 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,3}_{a,b} := π[z†S^{r−1}_{a,b−1}]`**:
for `F ∈ S^{r−1}_{a,b−1}`, `π[z†F] = (ospWordExpr 3) F`. -/
theorem component_3 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) :
    S.ospPi a b r • (S.hzDagger • F) = S.ospWordExpr 3 a b r • F := sorry

/-- `S^{r,3}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_3_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) a (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 3 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 3 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 3 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,4}_{a,b} := π[z^JS^{r−1}_{a−1,b}]`**:
for `F ∈ S^{r−1}_{a−1,b}`, `π[z^JF] = (ospWordExpr 4) F`. -/
theorem component_4 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.ospPi a b r • (S.twistHz (twistJ p) • F) = S.ospWordExpr 4 a b r • F := sorry

/-- `S^{r,4}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_4_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 1) b F)
    (hP : (p : ℂ) - r + 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 4 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 4 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 4 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,5}_{a,b} := π[zz†S^{r}_{a−1,b−1}]`**:
for `F ∈ S^{r}_{a−1,b−1}`, `π[zz†F] = (ospWordExpr 5) F`. -/
theorem component_5 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger) • F) = S.ospWordExpr 5 a b r • F := sorry

/-- `S^{r,5}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_5_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 5 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 5 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 5 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,6}_{a,b} := π[z^Jz^{†J}S^{r}_{a−1,b−1}]`**:
for `F ∈ S^{r}_{a−1,b−1}`, `π[z^Jz^{†J}F] = (ospWordExpr 6) F`. -/
theorem component_6 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 6 a b r • F := sorry

/-- `S^{r,6}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_6_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 1) (b - 1) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 6 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 6 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 6 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,7}_{a,b} := π[zz^{†J}S^{r+2}_{a−1,b−1}]`**:
for `F ∈ S^{r+2}_{a−1,b−1}`, `π[zz^{†J}F] = (ospWordExpr 7) F`. -/
theorem component_7 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 2) (a - 1) (b - 1) F) :
    S.ospPi a b r • ((S.hz * S.twistHzDagger (twistJ p)) • F) = S.ospWordExpr 7 a b r • F := sorry

/-- `S^{r,7}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_7_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 2) (a - 1) (b - 1) F) :
    S.laplacian • (S.ospWordExpr 7 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 7 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 7 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,8}_{a,b} := π[z^Jz†S^{r−2}_{a−1,b−1}]`**:
for `F ∈ S^{r−2}_{a−1,b−1}`, `π[z^Jz†F] = (ospWordExpr 8) F`. -/
theorem component_8 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hP3 : (p : ℂ) - r + 3 ≠ 0) :
    S.ospPi a b r • ((S.twistHz (twistJ p) * S.hzDagger) • F) = S.ospWordExpr 8 a b r • F := sorry

/-- `S^{r,8}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_8_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hP3 : (p : ℂ) - r + 3 ≠ 0) :
    S.laplacian • (S.ospWordExpr 8 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 8 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 8 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,9}_{a,b} := π[zz^JS^{r}_{a−2,b}]`**:
for `F ∈ S^{r}_{a−2,b}`, `π[zz^JF] = (ospWordExpr 9) F`. -/
theorem component_9 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 2) b F) :
    S.ospPi a b r • ((S.hz * S.twistHz (twistJ p)) • F) = S.ospWordExpr 9 a b r • F := sorry

/-- `S^{r,9}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_9_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) b F) :
    S.laplacian • (S.ospWordExpr 9 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 9 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 9 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,10}_{a,b} := π[z†z^{†J}S^{r}_{a,b−2}]`**:
for `F ∈ S^{r}_{a,b−2}`, `π[z†z^{†J}F] = (ospWordExpr 10) F`. -/
theorem component_10 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r a (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hA3 : a - b + 3 ≠ 0) :
    S.ospPi a b r • ((S.hzDagger * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 10 a b r • F := sorry

/-- `S^{r,10}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_10_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r a (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hA3 : a - b + 3 ≠ 0) :
    S.laplacian • (S.ospWordExpr 10 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 10 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 10 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,11}_{a,b} := π[zz†z^JS^{r−1}_{a−2,b−1}]`**:
for `F ∈ S^{r−1}_{a−2,b−1}`, `π[zz†z^JF] = (ospWordExpr 11) F`. -/
theorem component_11 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 2) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHz (twistJ p)) • F) =
      S.ospWordExpr 11 a b r • F := sorry

/-- `S^{r,11}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_11_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 2) (b - 1) F)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 11 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 11 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 11 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,12}_{a,b} := π[zz†z^{†J}S^{r+1}_{a−1,b−2}]`**:
for `F ∈ S^{r+1}_{a−1,b−2}`, `π[zz†z^{†J}F] = (ospWordExpr 12) F`. -/
theorem component_12 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 12 a b r • F := sorry

/-- `S^{r,12}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_12_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 12 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 12 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 12 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,13}_{a,b} := π[zz^Jz^{†J}S^{r+1}_{a−2,b−1}]`**:
for `F ∈ S^{r+1}_{a−2,b−1}`, `π[zz^Jz^{†J}F] = (ospWordExpr 13) F`. -/
theorem component_13 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 2) (b - 1) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 13 a b r • F := sorry

/-- `S^{r,13}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_13_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) (a - 2) (b - 1) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 13 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 13 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 13 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,14}_{a,b} := π[z†z^Jz^{†J}S^{r−1}_{a−1,b−2}]`**:
for `F ∈ S^{r−1}_{a−1,b−2}`, `π[z†z^Jz^{†J}F] = (ospWordExpr 14) F`. -/
theorem component_14 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.ospPi a b r • ((S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 14 a b r • F := sorry

/-- `S^{r,14}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_14_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 1) (a - 1) (b - 2) F)
    (hA : a - b + 2 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) :
    S.laplacian • (S.ospWordExpr 14 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 14 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 14 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 21]: `S^{r,15}_{a,b} := π[zz†z^Jz^{†J}S^{r}_{a−2,b−2}]`**:
for `F ∈ S^{r}_{a−2,b−2}`, `π[zz†z^Jz^{†J}F] = (ospWordExpr 15) F`. -/
theorem component_15 {a b r : ℂ} {F : V} (hF : S.IsOspCellVec r (a - 2) (b - 2) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
      S.ospWordExpr 15 a b r • F := sorry

/-- `S^{r,15}_{a,b}` lies in `ker Δ ∩ ker P ∩ ker 𝓔`. -/
theorem component_15_mem_ker {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) (b - 2) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.laplacian • (S.ospWordExpr 15 a b r • F) = 0 ∧
      S.wittPair.sympP • (S.ospWordExpr 15 a b r • F) = 0 ∧
      S.sympE • (S.ospWordExpr 15 a b r • F) = 0 := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,1}_{a,b} = π_{ker 𝓔}π_{ker P}[z S^{r+1}_{a−1,b}]`** with the
first-order projections. -/
theorem component_1_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.hz • F) = S.ospWordExpr 1 a b r • F := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,2}_{a,b} = π_{ker 𝓔}π_{ker P}[z^{†J} S^{r+1}_{a,b−1}]`** with the
first-order projections. -/
theorem component_2_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.twistHzDagger (twistJ p) • F) =
      S.ospWordExpr 2 a b r • F := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,3}_{a,b} = π_{ker 𝓔}π_{ker P}[z† S^{r−1}_{a,b−1}]`** with the
first-order projections. -/
theorem component_3_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.hzDagger • F) = S.ospWordExpr 3 a b r • F := sorry

/-- **[BDeSELS16, p. 20]: `S^{r,4}_{a,b} = π_{ker 𝓔}π_{ker P}[z^J S^{r−1}_{a−1,b}]`** with the
first-order projections. -/
theorem component_4_first {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    (S.ospPiEFirst a b * S.ospPiPFirst r) • (S.twistHz (twistJ p) • F) =
      S.ospWordExpr 4 a b r • F := sorry

/-- **[BDeSELS16, p. 19]**: `π_{ker P}[z S^{r+1}_{a−1,b}] = z S^{r+1}_{a−1,b}`. -/
theorem display_p19_projP_hz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.ospPiPFirst r • (S.hz • F) = S.hz • F := sorry

/-- **[BDeSELS16, p. 20]**: `π_{ker 𝓔}[z S^{r+1}_{a−1,b}] = z S^{r+1}_{a−1,b}`. -/
theorem display_p19_projE_hz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r + 1) (a - 1) b F) :
    S.ospPiEFirst a b • (S.hz • F) = S.hz • F := sorry

/-- **[BDeSELS16, p. 19]**: `π_{ker P}[z^{†J} S^{r+1}_{a,b−1}] = z^{†J} S^{r+1}_{a,b−1}`. -/
theorem display_p19_projP_twistHzDagger {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.ospPiPFirst r • (S.twistHzDagger (twistJ p) • F) = S.twistHzDagger (twistJ p) • F := sorry

/-- **[BDeSELS16, p. 20]**:
`π_{ker 𝓔}[z^{†J} S^{r+1}_{a,b−1}] = (z^{†J} − 𝓔†z/(a−b+2)) S^{r+1}_{a,b−1}`. -/
theorem display_p19_projE_twistHzDagger {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r + 1) a (b - 1) F) :
    S.ospPiEFirst a b • (S.twistHzDagger (twistJ p) • F) =
      (S.twistHzDagger (twistJ p) - (a - b + 2)⁻¹ • (S.sympEDagger * S.hz)) • F := sorry

/-- **[BDeSELS16, p. 19]**:
`π_{ker P}[z† S^{r−1}_{a,b−1}] = (z† + Qz^{†J}/(p−r+2)) S^{r−1}_{a,b−1}`. -/
theorem display_p19_projP_hzDagger {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    S.ospPiPFirst r • (S.hzDagger • F) =
      (S.hzDagger + (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.twistHzDagger (twistJ p))) • F := sorry

/-- **[BDeSELS16, p. 20]**:
`π_{ker 𝓔}[z† S^{r−1}_{a,b−1}] = (z† + 𝓔†z^J/(a−b+2)) S^{r−1}_{a,b−1}`. -/
theorem display_p19_projE_hzDagger {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) a (b - 1) F) :
    S.ospPiEFirst a b • (S.hzDagger • F) =
      (S.hzDagger + (a - b + 2)⁻¹ • (S.sympEDagger * S.twistHz (twistJ p))) • F := sorry

/-- **[BDeSELS16, p. 19]**:
`π_{ker P}[z^J S^{r−1}_{a−1,b}] = (z^J − Qz/(p−r+2)) S^{r−1}_{a−1,b}`. -/
theorem display_p19_projP_twistHz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.ospPiPFirst r • (S.twistHz (twistJ p) • F) =
      (S.twistHz (twistJ p) - (p - r + 2 : ℂ)⁻¹ • (S.wittPair.sympQ * S.hz)) • F := sorry

/-- **[BDeSELS16, p. 20]**: `π_{ker 𝓔}[z^J S^{r−1}_{a−1,b}] = z^J S^{r−1}_{a−1,b}`. -/
theorem display_p19_projE_twistHz {a b r : ℂ} {F : V} (hF : S.IsOspCellVec (r - 1) (a - 1) b F) :
    S.ospPiEFirst a b • (S.twistHz (twistJ p) • F) = S.twistHz (twistJ p) • F := sorry

/-- **[BDeSELS16, p. 21] as printed**: the printed `S^{r,8}_{a,b}`, with the last term
`𝓔†Q²z^Jz/((p−r+3)(p−r+2)(a−b+2))`, equals `π[z^Jz†S^{r−2}_{a−1,b−1}]` iff `𝓔†Q²z^Jz F = 0`:
`𝓔` already kills `π_{ker P}[z^Jz†F]`, so `π_{ker 𝓔}` adds nothing. -/
theorem component_8_printed {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec (r - 2) (a - 1) (b - 1) F) (hA : a - b + 2 ≠ 0)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hP3 : (p : ℂ) - r + 3 ≠ 0) :
    S.ospPi a b r • ((S.twistHz (twistJ p) * S.hzDagger) • F) =
        S.ospWordExprEightPrinted a b r • F ↔
      (S.sympEDagger * S.wittPair.sympQ ^ 2 * S.twistHz (twistJ p) * S.hz) • F = 0 := sorry

/-- **[BDeSELS16, p. 21] as printed**: the printed `S^{r,15}_{a,b}`, with the printed `ω`, equals
`π[zz†z^Jz^{†J}S^r_{a−2,b−2}]` iff `r = 0` or `|z|⁴F = 0`: the printed `ω` is short by
`4r/((2p+a+b−2)(2p+a+b−3))`. -/
theorem component_15_printed {a b r : ℂ} {F : V}
    (hF : S.IsOspCellVec r (a - 2) (b - 2) F)
    (hL : 2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.ospPi a b r • ((S.hz * S.hzDagger * S.twistHz (twistJ p) * S.twistHzDagger (twistJ p)) • F) =
        S.ospWordExprFifteenPrinted a b r • F ↔
      r = 0 ∨ (S.hNormSq ^ 2) • F = 0 := sorry

end Words

/-! ## §7: the example (9)–(10), `p = 2` -/

section Example

variable {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {V : Type*} [AddCommGroup V]
  [Module ℂ V] [Module R V] [IsScalarTower ℂ R V] (T : DiracWeylSystem R (2 + 2 + (2 + 2)))

local notation "ι₁" => Fin.castAdd 2 (0 : Fin 2)
local notation "ι₂" => Fin.natAdd 2 (0 : Fin 2)
local notation "ι₃" => Fin.castAdd 2 (1 : Fin 2)
local notation "ι₄" => Fin.natAdd 2 (1 : Fin 2)

/-- **[BDeSELS16, p. 19, (10)]**: for `p = 2` and a vacuum `I` (`𝔣ⱼI = 0`),
`z₂𝔣₁†I = ½(z₁𝔣₂† + z₂𝔣₁†)I + z·¼(−𝔣₁†𝔣₂† + 𝔣₃†𝔣₄†)I + (z^J − ½zQ)(⅙I)`. Every term is odd in the
Witt basis, so the identity reads the same in the library's basis (the negative of the paper's). The
printed `(10)` drops the `I` after `½(z₁𝔣₂† + z₂𝔣₁†)`. -/
theorem display_10 {I : V} (hI : ∀ j, T.witt j • I = 0) :
    (T.zCoord ι₂ * T.wittDagger ι₁) • I =
      (1 / 2 : ℂ) • ((T.zCoord ι₁ * T.wittDagger ι₂ + T.zCoord ι₂ * T.wittDagger ι₁) • I) +
        T.hz • ((1 / 4 : ℂ) •
          ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I)) +
        (T.twistHz (twistJ 2) - (1 / 2 : ℂ) • (T.hz * T.wittPair.sympQ)) • ((1 / 6 : ℂ) • I) := sorry

/-- **[BDeSELS16, p. 19]**: `S¹_{1,0} = ½(z₁𝔣₂† + z₂𝔣₁†)I` is `osp(4|2)`-monogenic, of bidegree
`(1, 0)` and spinor degree `1`, for a constant vacuum `I`. -/
theorem display_10_cell_one {I : V} (hI : ∀ j, T.witt j • I = 0)
    (hD : ∀ i, T.D i • I = 0) :
    T.IsOspCellVec 1 1 0
      ((1 / 2 : ℂ) • ((T.zCoord ι₁ * T.wittDagger ι₂ + T.zCoord ι₂ * T.wittDagger ι₁) • I)) := sorry

/-- **[BDeSELS16, p. 19]**: `S²_{0,0} ∋ (−𝔣₁†𝔣₂† + 𝔣₃†𝔣₄†)I`: it is `osp(4|2)`-monogenic (in
particular in `ker P`), of bidegree `(0, 0)` and spinor degree `2`. -/
theorem display_10_cell_two {I : V} (hI : ∀ j, T.witt j • I = 0)
    (hD : ∀ i, T.D i • I = 0) :
    T.IsOspCellVec 2 0 0
      ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) := sorry

/-- **[BDeSELS16, p. 19]**: the constant vacuum spans `S⁰_{0,0}`. -/
theorem display_10_cell_zero {I : V} (hI : ∀ j, T.witt j • I = 0)
    (hD : ∀ i, T.D i • I = 0) :
    T.IsOspCellVec 0 0 0 I := sorry

/-- **[BDeSELS16, p. 19], the claim "`P_{1,0} ∈ ker P` determines `A = −½`"**: in the model
`P((z^J + AzQ)I) = 0` for every `A`, since `zI = 0`. -/
theorem display_9_sympP {I : V} (hI : ∀ j, T.witt j • I = 0) (A : ℂ) :
    T.wittPair.sympP • ((T.twistHz (twistJ 2) + A • (T.hz * T.wittPair.sympQ)) • I) = 0 := sorry

/-- **[BDeSELS16, p. 19, (9)]: what determines `A = −½`**: for every `A`,
`z₂𝔣₁†I = S¹_{1,0} + zS²_A + (z^J + AzQ)(⅙I)` with `S²_A = ¼(−𝔣₁†𝔣₂† + 𝔣₃†𝔣₄†)I − (2A+1)/12·QI`,
and `S²_A ∈ ker P` iff `A = −½` (for `I ≠ 0`). -/
theorem display_9 {I : V} (hI : ∀ j, T.witt j • I = 0) (hI0 : I ≠ 0) (A : ℂ) :
    (T.zCoord ι₂ * T.wittDagger ι₁) • I =
        (1 / 2 : ℂ) • ((T.zCoord ι₁ * T.wittDagger ι₂ + T.zCoord ι₂ * T.wittDagger ι₁) • I) +
          T.hz • ((1 / 4 : ℂ) •
              ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) -
            ((2 * A + 1) / 12) • (T.wittPair.sympQ • I)) +
          (T.twistHz (twistJ 2) + A • (T.hz * T.wittPair.sympQ)) • ((1 / 6 : ℂ) • I) ∧
      (T.wittPair.sympP • ((1 / 4 : ℂ) •
          ((-(T.wittDagger ι₁ * T.wittDagger ι₂) + T.wittDagger ι₃ * T.wittDagger ι₄) • I) -
        ((2 * A + 1) / 12) • (T.wittPair.sympQ • I)) = 0 ↔ A = -1 / 2) := sorry

end Example

/-! ## §7: Proposition 9 -/

/-- **[BDeSELS16, Proposition 9], p. 22, corrected**: for `0 < p`, `r ≤ p`, `b ≤ a`, the harmonic
polynomials of bidegree `(a, b)` in `ker 𝓔` with values in `𝕊^r_r = ker P ∩ 𝕊^r`
(`ospHarmCell`) are the direct sum of `S^{r,0}_{a,b} = S^r_{a,b}` and the fifteen components
`S^{r,α}_{a,b}`, `S^{r,6}_{a,b}` dropped for `r = p`, `a = b`, `r = b = 1` (`ospSummandCorr`). -/
theorem proposition_9 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {p : ℕ}
    {𝔊 : CliffordGens A (p + p + (p + p))} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (hp : 0 < p)
    {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a) :
    ⨆ α, ospSummandCorr 𝔊 r a c α = ospHarmCell 𝔊 r a c ∧ iSupIndep (ospSummandCorr 𝔊 r a c) := sorry

/-! ## §7: Theorem 4 -/

/-- **[BDeSELS16, Theorem 4], p. 22, corrected**: for a basis of `A` with skew generators (as for
the spinor space), the polynomials are the direct sum of the `|z|^{2ℓ} Qʲ 𝓔†^t S^{r,α}_{a,b}`,
indexed by `(r, a, b, α, t, j, ℓ)` with `b ≤ a`, `t ≤ a − b`, `r + j ≤ p` (the other members `0`),
`S^{r,α}_{a,b}` the image of `S^{r+δr}_{a+δa,b+δb}` under Proposition 9's embedding factor,
`S^{r,6}_{a,b}` dropped for `r = p`, `a = b`, `r = b = 1`; through [BDeSELS18, (7), Theorem 4]. -/
theorem theorem_4 {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {p : ℕ}
    {𝔊 : CliffordGens A (p + p + (p + p))} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (hp : 0 < p)
    (shift : Fin 16 → ℤ × ℤ × ℤ)
    (hshift : shift = ![(0, 0, 0), (1, -1, 0), (1, 0, -1), (-1, 0, -1), (-1, -1, 0),
      (0, -1, -1), (0, -1, -1), (2, -1, -1), (-2, -1, -1), (0, -2, 0), (0, 0, -2), (-1, -2, -1),
      (1, -1, -2), (1, -2, -1), (-1, -1, -2), (0, -2, -2)])
    (piece : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ → Submodule ℂ (HPoly A (p + p)))
    (hpiece : ∀ r a b α t j ℓ, piece (r, a, b, α, t, j, ℓ) =
      if b ≤ a ∧ t ≤ a - b ∧ r + j ≤ p ∧ 0 ≤ (r : ℤ) + (shift α).1 ∧
          ¬(α = 6 ∧ OspDegenerate p r a b) then
        ((((ospCellS 𝔊 ((r : ℤ) + (shift α).1).toNat ((a : ℤ) + (shift α).2.1)
          ((b : ℤ) + (shift α).2.2)).map
          (if α = 0 then 1 else (hPolyDW 𝔊).ospWordExpr (α : ℕ) (a : ℂ) (b : ℂ) (r : ℂ))).map
            (hzPolyOp A (sympEDagger p) ^ t)).map ((hPolyDW 𝔊).wittPair.sympQ ^ j)).map
              ((hPolyDW 𝔊).hNormSq ^ ℓ)
      else ⊥) :
    ⨆ x, piece x = ⊤ ∧ iSupIndep piece := sorry

/-- **[BDeSELS16, Theorem 4], p. 22, as printed** (all sixteen components, `S^{r,6}_{a,b}` kept at
the degenerate parameters), refuted: for `p ≥ 2` the summands are not independent in the spinor
model, already at `r = b = 1`, `a = 2`, `t = j = ℓ = 0` ([BDeSELS18, Theorem 3, (8)] as printed). -/
theorem theorem_4_printed {p : ℕ} (hp : 1 < p) (shift : Fin 16 → ℤ × ℤ × ℤ)
    (hshift : shift = ![(0, 0, 0), (1, -1, 0), (1, 0, -1), (-1, 0, -1), (-1, -1, 0),
      (0, -1, -1), (0, -1, -1), (2, -1, -1), (-2, -1, -1), (0, -2, 0), (0, 0, -2), (-1, -2, -1),
      (1, -1, -2), (1, -2, -1), (-1, -1, -2), (0, -2, -2)])
    (piece : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ →
      Submodule ℂ (HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (p + p + (p + p))) (p + p)))
    (hpiece : ∀ r a b α t j ℓ, piece (r, a, b, α, t, j, ℓ) =
      if b ≤ a ∧ t ≤ a - b ∧ r + j ≤ p ∧ 0 ≤ (r : ℤ) + (shift α).1 then
        ((((ospCellS (complexEucGens (p + p + (p + p))) ((r : ℤ) + (shift α).1).toNat
          ((a : ℤ) + (shift α).2.1) ((b : ℤ) + (shift α).2.2)).map
          (if α = 0 then 1 else (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr (α : ℕ)
            (a : ℂ) (b : ℂ) (r : ℂ))).map
            (hzPolyOp _ (sympEDagger p) ^ t)).map
              ((hPolyDW (complexEucGens (p + p + (p + p)))).wittPair.sympQ ^ j)).map
                ((hPolyDW (complexEucGens (p + p + (p + p)))).hNormSq ^ ℓ)
      else ⊥) :
    ¬ iSupIndep piece := sorry

end CliffordAnalysis.Comparator.BDeSELS16
