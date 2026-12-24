/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.SmoothBihomogeneous
public import CliffordAnalysis.Hermitian.GeneralLinearSpin
public import CliffordAnalysis.Hermitian.UnitaryInvariance
public import CliffordAnalysis.Hermitian.PolynomialFischer
public import CliffordAnalysis.Hermitian.SpinorValued
public import CliffordAnalysis.Hermitian.UnitaryAction

/-!
# The comparator challenge: [BDeSS08b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2008HermiteanToolbox.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis ClassicalAnalysis.CliffordGens ClassicalAnalysis.DiracWeylSystem

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BDeSS08b

variable {n : ℕ}

/-! §2.2: the Witt basis -/

/-- **[BDeSS08b, Lemma 1 (i)], p. 7**: `𝔣ⱼ · 𝔣ₖ = 0`. -/
theorem lemma_1_i (j k : Fin n) : dotProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).witt k) = 0 := sorry

/-- **[BDeSS08b, Lemma 1 (ii)], p. 7**: `𝔣ⱼ† · 𝔣ₖ† = 0`. -/
theorem lemma_1_ii (j k : Fin n) :
    dotProd ((complexEucGens (n + n)).wittDagger j) ((complexEucGens (n + n)).wittDagger k) = 0 := sorry

/-- **[BDeSS08b, Lemma 1 (iii)], p. 7**: `𝔣ⱼ · 𝔣ₖ† = ½ δⱼₖ`. -/
theorem lemma_1_iii (j k : Fin n) :
    dotProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger k) = (if j = k then (1 / 2 : ℂ) else 0) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) := sorry

/-- **[BDeSS08b, Lemma 1 (iii)], p. 7**: `𝔣ₖ† · 𝔣ⱼ = ½ δⱼₖ`. -/
theorem lemma_1_iii' (j k : Fin n) :
    dotProd ((complexEucGens (n + n)).wittDagger k) ((complexEucGens (n + n)).witt j) = (if j = k then (1 / 2 : ℂ) else 0) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) := sorry

/-- **[BDeSS08b, Lemma 2 (i)], p. 8**: for `j ≠ k`, `𝔣ⱼ ∧ 𝔣ₖ = ¼(eⱼeₖ − i eⱼe_{n+k} + i eₖe_{n+j} − e_{n+j}e_{n+k})`. -/
theorem lemma_2_i {j k : Fin n} (_h : j ≠ k) :
    wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).witt k) = (1 / 4 : ℂ) • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.castAdd n k) -
      Complex.I • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n k)) + Complex.I • ((complexEucGens (n + n)).G (Fin.castAdd n k) * (complexEucGens (n + n)).G (Fin.natAdd n j)) - (complexEucGens (n + n)).G (Fin.natAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n k)) := sorry

/-- **[BDeSS08b, Lemma 2 (ii)], p. 8**: for `j ≠ k`, `𝔣ⱼ† ∧ 𝔣ₖ† = ¼(eⱼeₖ + i eⱼe_{n+k} − i eₖe_{n+j} − e_{n+j}e_{n+k})`. -/
theorem lemma_2_ii {j k : Fin n} (_h : j ≠ k) :
    wedgeProd ((complexEucGens (n + n)).wittDagger j) ((complexEucGens (n + n)).wittDagger k) = (1 / 4 : ℂ) • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.castAdd n k) +
      Complex.I • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n k)) - Complex.I • ((complexEucGens (n + n)).G (Fin.castAdd n k) * (complexEucGens (n + n)).G (Fin.natAdd n j)) - (complexEucGens (n + n)).G (Fin.natAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n k)) := sorry

/-- **[BDeSS08b, Lemma 2 (iii)], p. 8**: for `j ≠ k`, `𝔣ⱼ ∧ 𝔣ₖ† = −¼(eⱼeₖ + i eⱼe_{n+k} + i eₖe_{n+j} + e_{n+j}e_{n+k})`. -/
theorem lemma_2_iii {j k : Fin n} (h : j ≠ k) :
    wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger k) = -((1 / 4 : ℂ) • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.castAdd n k) +
      Complex.I • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n k)) + Complex.I • ((complexEucGens (n + n)).G (Fin.castAdd n k) * (complexEucGens (n + n)).G (Fin.natAdd n j)) + (complexEucGens (n + n)).G (Fin.natAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n k))) := sorry

/-- **[BDeSS08b, Lemma 2, furthermore (i)–(ii)], p. 8**: `𝔣ⱼ ∧ 𝔣ⱼ = 0 = 𝔣ⱼ† ∧ 𝔣ⱼ†`. -/
theorem lemma_2_diag_i_ii (j : Fin n) :
    wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).witt j) = 0 ∧ wedgeProd ((complexEucGens (n + n)).wittDagger j) ((complexEucGens (n + n)).wittDagger j) = 0 := sorry

/-- **[BDeSS08b, Lemma 2, furthermore (iii)], p. 8**: `𝔣ⱼ ∧ 𝔣ⱼ† = −𝔣ⱼ† ∧ 𝔣ⱼ = −(i/2) eⱼe_{n+j}`. -/
theorem lemma_2_diag_iii (j : Fin n) :
    wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger j) = -wedgeProd ((complexEucGens (n + n)).wittDagger j) ((complexEucGens (n + n)).witt j) ∧
      wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger j) = (-(Complex.I / 2)) • ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).G (Fin.natAdd n j)) := sorry

/-- **[BDeSS08b, Lemma 3], p. 8**: `(𝔣ⱼ, 𝔣ₖ) = ½δⱼₖ = (𝔣ⱼ†, 𝔣ₖ†)` and `(𝔣ⱼ†, 𝔣ₖ) = 0 = (𝔣ⱼ, 𝔣ₖ†)`. -/
theorem lemma_3 (j k : Fin n) :
    hermInner (hermWitt j) (hermWitt k) = (if j = k then 1 / 2 else 0) ∧
    hermInner (hermWittDagger j) (hermWittDagger k) = (if j = k then 1 / 2 else 0) ∧
    hermInner (hermWittDagger j) (hermWitt k) = 0 ∧ hermInner (hermWitt j) (hermWittDagger k) = 0 := sorry

/-! §2.3: the spinor space -/

/-- **[BDeSS08b, §2.3], p. 9**, the conversion relations: `eⱼ I = i e_{n+j} I = −𝔣ⱼ† I`, `𝔣ⱼ I = 0`, and `I eⱼ = −i I e_{n+j} = I 𝔣ⱼ`, `I 𝔣ⱼ† = 0`. -/
theorem conversion_relations (j : Fin n) :
    ((complexEucGens (n + n)).G (Fin.castAdd n j) * (complexEucGens (n + n)).hermIdem = Complex.I • ((complexEucGens (n + n)).G (Fin.natAdd n j) * (complexEucGens (n + n)).hermIdem) ∧
      Complex.I • ((complexEucGens (n + n)).G (Fin.natAdd n j) * (complexEucGens (n + n)).hermIdem) = -((complexEucGens (n + n)).wittDagger j * (complexEucGens (n + n)).hermIdem) ∧
      (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).hermIdem = 0) ∧
    ((complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).G (Fin.castAdd n j) = (-Complex.I) • ((complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).G (Fin.natAdd n j)) ∧
      (-Complex.I) • ((complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).G (Fin.natAdd n j)) = (complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).witt j ∧
      (complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).wittDagger j = 0) := sorry

/-- **[BDeSS08b, Proposition 1], p. 9**: a vector `v = ∑ (cⱼeⱼ + dⱼεⱼ)` of `ℝ¹_{n,n}`, `εⱼ = i e_{n+j}`, belongs to `ℝΛ¹ₙ` iff `vI = 0`, and to `ℝΛ'¹ₙ` iff `Iv = 0`. -/
theorem proposition_1 (cc dd : Fin n → ℝ) :
    ((∃ a : Fin n → ℝ, ∑ j, ((cc j : ℂ) • (complexEucGens (n + n)).G (Fin.castAdd n j) + (dd j : ℂ) • (complexEucGens (n + n)).eps j) =
        ∑ j, (a j : ℂ) • ((1 / 2 : ℂ) • ((complexEucGens (n + n)).G (Fin.castAdd n j) - (complexEucGens (n + n)).eps j))) ↔
      (∑ j, ((cc j : ℂ) • (complexEucGens (n + n)).G (Fin.castAdd n j) + (dd j : ℂ) • (complexEucGens (n + n)).eps j)) * (complexEucGens (n + n)).hermIdem = 0) ∧
    ((∃ a : Fin n → ℝ, ∑ j, ((cc j : ℂ) • (complexEucGens (n + n)).G (Fin.castAdd n j) + (dd j : ℂ) • (complexEucGens (n + n)).eps j) =
        ∑ j, (a j : ℂ) • ((1 / 2 : ℂ) • ((complexEucGens (n + n)).G (Fin.castAdd n j) + (complexEucGens (n + n)).eps j))) ↔
      (complexEucGens (n + n)).hermIdem * (∑ j, ((cc j : ℂ) • (complexEucGens (n + n)).G (Fin.castAdd n j) + (dd j : ℂ) • (complexEucGens (n + n)).eps j)) = 0) := sorry

/-- **[BDeSS08b, Proposition 2], p. 10**: a vector `α ∈ ℂ¹_{2n}` belongs to `ℂΛ¹ₙ` iff `αI = 0`, and to `ℂΛ†¹ₙ` iff `Iα = 0`. -/
theorem proposition_2 (u : Fin (n + n) → ℂ) :
    ((∃ a : Fin n → ℂ, (complexEucGens (n + n)).vecG u = ∑ j, a j • (complexEucGens (n + n)).witt j) ↔ (complexEucGens (n + n)).vecG u * (complexEucGens (n + n)).hermIdem = 0) ∧
    ((∃ b : Fin n → ℂ, (complexEucGens (n + n)).vecG u = ∑ j, b j • (complexEucGens (n + n)).wittDagger j) ↔ (complexEucGens (n + n)).hermIdem * (complexEucGens (n + n)).vecG u = 0) := sorry

/-! §2.4: the spin group -/

/-- **[BDeSS08b, Lemma 4], p. 11**: the `h`-representation `a ↦ s a s̄` of `GL~(n)` leaves the Grassmann `k`-blades `ℝΛₙᵏ` invariant. -/
theorem lemma_4_i {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) (k : ℕ) {a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (ha : a ∈ realBlade realWitt k) :
    hRep (s : SigCliffordAlgebra n n) a ∈ realBlade realWitt k := sorry

/-- **[BDeSS08b, Lemma 4], p. 11**: the `h`-representation of `GL~(n)` leaves the Grassmann `k`-blades `ℝΛₙ'ᵏ` invariant. -/
theorem lemma_4_ii {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) (k : ℕ) {a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (ha : a ∈ realBlade realWittDagger k) :
    hRep (s : SigCliffordAlgebra n n) a ∈ realBlade realWittDagger k := sorry

/-- **[BDeSS08b, Lemma 5], p. 12**: the `l`-representation `a ↦ s a` of `GL~(n)` leaves the homogeneous parts `ℝSₙᵏ = ℝΛₙ'ᵏ I` of the spinor space invariant. -/
theorem lemma_5 {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) (k : ℕ) {x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hx : x ∈ realSpinorPart k) :
    sigToComplex (s : SigCliffordAlgebra n n) * x ∈ realSpinorPart k := sorry

/-- **[BDeSS08b, Lemma 6], p. 12**: the Lie algebra `ũ(n)` is generated by the real bivectors `i𝔣ⱼ ∧ 𝔣ⱼ†` (2.3), `𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†` (2.4) and `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)` (2.5), `j ≠ k`: `ũ(n)`, the real bivectors `σ` with `σI ∈ iℝ I`, is their real span. -/
theorem lemma_6 :
    (complexEucGens (n + n)).unitaryLie = Submodule.span ℝ
      (Set.range (fun j : Fin n => Complex.I • wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger j)) ∪
        {x | ∃ j k : Fin n, j ≠ k ∧ x = (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k - (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).wittDagger j} ∪
        {x | ∃ j k : Fin n, j ≠ k ∧
          x = Complex.I • ((complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k + (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).wittDagger j)}) := sorry

/-- **[BDeSS08b, Corollary 1], p. 13**: the Lie algebra `s̃u(n)` is generated by the real bivectors `i𝔣ⱼ ∧ 𝔣ⱼ† − i𝔣ₙ ∧ 𝔣ₙ†` (`j = 1, …, n − 1`), `𝔣ⱼ𝔣ₖ† − 𝔣ₖ𝔣ⱼ†` and `i(𝔣ⱼ𝔣ₖ† + 𝔣ₖ𝔣ⱼ†)`, `j ≠ k`: `s̃u(n)`, the real bivectors `σ` with `σI = 0`, is their real span. -/
theorem corollary_1 (hn : n ≠ 0) :
    (complexEucGens (n + n)).specialUnitaryLie = Submodule.span ℝ
      ({x | ∃ j : Fin n, j ≠ ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩ ∧
          x = Complex.I • wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger j) -
            Complex.I • wedgeProd ((complexEucGens (n + n)).witt ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩) ((complexEucGens (n + n)).wittDagger ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) Nat.one_pos⟩)} ∪
        {x | ∃ j k : Fin n, j ≠ k ∧ x = (complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k - (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).wittDagger j} ∪
        {x | ∃ j k : Fin n, j ≠ k ∧
          x = Complex.I • ((complexEucGens (n + n)).witt j * (complexEucGens (n + n)).wittDagger k + (complexEucGens (n + n)).witt k * (complexEucGens (n + n)).wittDagger j)}) := sorry

/-! §3.1: Hermitean vector variables -/

/-- **[BDeSS08b, Lemma 7], p. 15**: for `h`-vectors, `z₁ · z₂ = 0 = z₁† · z₂†` and `z₁ · z₂† = z₂† · z₁ = ½ ∑ z₁ⱼ z̄₂ⱼ`. -/
theorem lemma_7 (z₁ z₂ : Fin n → ℂ) :
    dotProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvec z₂) = 0 ∧
    dotProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvecDagger z₂) = 0 ∧
    dotProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) = ((1 / 2 : ℂ) * ∑ j, z₁ j * starRingEnd ℂ (z₂ j)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) ∧
    dotProd ((complexEucGens (n + n)).hvecDagger z₂) ((complexEucGens (n + n)).hvec z₁) = ((1 / 2 : ℂ) * ∑ j, z₁ j * starRingEnd ℂ (z₂ j)) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) ∧
    dotProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvec z₂) = ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (z₁ j) * z₂ j) • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) ∧
    dotProd ((complexEucGens (n + n)).hvec z₂) ((complexEucGens (n + n)).hvecDagger z₁) = ((1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (z₁ j) * z₂ j) • 1 := sorry

/-- **[BDeSS08b, Lemma 8], p. 15**: the wedge products of `h`-vectors, read with the double sum over `j, k`. -/
theorem lemma_8 (z z₁ z₂ : Fin n → ℂ) :
    (wedgeProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvec z₂) = -wedgeProd ((complexEucGens (n + n)).hvec z₂) ((complexEucGens (n + n)).hvec z₁) ∧
      wedgeProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvec z₂) =
        ∑ j, ∑ k, (z₁ j * z₂ k) • wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).witt k) ∧
      wedgeProd ((complexEucGens (n + n)).hvec z) ((complexEucGens (n + n)).hvec z) = 0) ∧
    (wedgeProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvecDagger z₂) = -wedgeProd ((complexEucGens (n + n)).hvecDagger z₂) ((complexEucGens (n + n)).hvecDagger z₁) ∧
      wedgeProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvecDagger z₂) = ∑ j, ∑ k,
        (starRingEnd ℂ (z₁ j) * starRingEnd ℂ (z₂ k)) • wedgeProd ((complexEucGens (n + n)).wittDagger j) ((complexEucGens (n + n)).wittDagger k) ∧
      wedgeProd ((complexEucGens (n + n)).hvecDagger z) ((complexEucGens (n + n)).hvecDagger z) = 0) ∧
    (wedgeProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) = -wedgeProd ((complexEucGens (n + n)).hvecDagger z₂) ((complexEucGens (n + n)).hvec z₁) ∧
      wedgeProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) =
        ∑ j, ∑ k, (z₁ j * starRingEnd ℂ (z₂ k)) • wedgeProd ((complexEucGens (n + n)).witt j) ((complexEucGens (n + n)).wittDagger k) ∧
      wedgeProd ((complexEucGens (n + n)).hvec z) ((complexEucGens (n + n)).hvecDagger z) + wedgeProd ((complexEucGens (n + n)).hvecDagger z) ((complexEucGens (n + n)).hvec z) = 0) := sorry

/-- **[BDeSS08b, Lemma 9], p. 15**: the products of `h`-vectors: `z₁z₂ = −z₂z₁ = z₁ ∧ z₂`, `z₁z₂† = z₁ · z₂† + z₁ ∧ z₂†`, `zz† + z†z = |z|²`. -/
theorem lemma_9 (z z₁ z₂ : Fin n → ℂ) :
    ((complexEucGens (n + n)).hvec z₁ * (complexEucGens (n + n)).hvec z₂ = -((complexEucGens (n + n)).hvec z₂ * (complexEucGens (n + n)).hvec z₁) ∧
      (complexEucGens (n + n)).hvec z₁ * (complexEucGens (n + n)).hvec z₂ = wedgeProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvec z₂) ∧ (complexEucGens (n + n)).hvec z * (complexEucGens (n + n)).hvec z = 0) ∧
    ((complexEucGens (n + n)).hvecDagger z₁ * (complexEucGens (n + n)).hvecDagger z₂ = -((complexEucGens (n + n)).hvecDagger z₂ * (complexEucGens (n + n)).hvecDagger z₁) ∧
      (complexEucGens (n + n)).hvecDagger z₁ * (complexEucGens (n + n)).hvecDagger z₂ = wedgeProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvecDagger z₂) ∧
      (complexEucGens (n + n)).hvecDagger z * (complexEucGens (n + n)).hvecDagger z = 0) ∧
    ((complexEucGens (n + n)).hvec z₁ * (complexEucGens (n + n)).hvecDagger z₂ =
        dotProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) + wedgeProd ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) ∧
      (complexEucGens (n + n)).hvecDagger z₁ * (complexEucGens (n + n)).hvec z₂ =
        dotProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvec z₂) + wedgeProd ((complexEucGens (n + n)).hvecDagger z₁) ((complexEucGens (n + n)).hvec z₂) ∧
      (complexEucGens (n + n)).hvec z * (complexEucGens (n + n)).hvecDagger z + (complexEucGens (n + n)).hvecDagger z * (complexEucGens (n + n)).hvec z =
        (∑ j, z j * starRingEnd ℂ (z j)) • 1) := sorry

/-- **[BDeSS08b, Lemma 10], p. 15**: `(z₁, z₂) = ½ ∑ z̄₁ⱼz₂ⱼ`, `(z₁†, z₂†) = ½ ∑ z₁ⱼz̄₂ⱼ`, `(z₁, z₂†) = 0 = (z₂†, z₁)`. -/
theorem lemma_10 (z₁ z₂ : Fin n → ℂ) :
    hermInner ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvec z₂) =
        (1 / 2 : ℂ) * ∑ j, starRingEnd ℂ (z₁ j) * z₂ j ∧
      hermInner ((complexEucGens (n + n)).hvecDagger z₁)
          ((complexEucGens (n + n)).hvecDagger z₂) =
        (1 / 2 : ℂ) * ∑ j, z₁ j * starRingEnd ℂ (z₂ j) ∧
      hermInner ((complexEucGens (n + n)).hvec z₁) ((complexEucGens (n + n)).hvecDagger z₂) = 0 ∧
      hermInner ((complexEucGens (n + n)).hvecDagger z₂) ((complexEucGens (n + n)).hvec z₁) = 0 := sorry

/-- **[BDeSS08b, Definition 1], p. 17**: `g` is `h`-monogenic, `∂_X g = 0 = ∂_{X|} g`, iff `∂_z g = 0 = ∂_z† g`. -/
theorem definition_1 (g : cliffordSmoothFun (n + n)) :
    (smoothDiracWeylC (n + n)).dirac • g = 0 ∧ (smoothDiracWeylC (n + n)).twistedDirac • g = 0 ↔ (smoothDiracWeylC (n + n)).hDirac • g = 0 ∧ (smoothDiracWeylC (n + n)).hDiracDagger • g = 0 := sorry

/-- **[BDeSS08b, Example 1], p. 17**: `gⱼ = 𝔣ⱼ† Fⱼ(zⱼ)` is `h`-monogenic, here for an entire `Fⱼ` on all of `ℝ^{2n}`. -/
theorem example_1_i (F : ℂ → ℂ) (hF : Differentiable ℂ F) (j : Fin n) :
    (smoothDiracWeylC (n + n)).hDirac (holoFun F hF false j (coordOf ((complexEucGens (n + n)).wittDagger j))) = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger (holoFun F hF false j (coordOf ((complexEucGens (n + n)).wittDagger j))) =
        0 := sorry

/-- **[BDeSS08b, Example 1], p. 17**: `g̃ⱼ = 𝔣ⱼ F̃ⱼ(zⱼᶜ)` is `h`-monogenic, `F̃ⱼ` anti-holomorphic, here `F̃ⱼ(zⱼᶜ) = F(zⱼᶜ)` for an entire `F`. -/
theorem example_1_ii (F : ℂ → ℂ) (hF : Differentiable ℂ F) (j : Fin n) :
    (smoothDiracWeylC (n + n)).hDirac (holoFun F hF true j (coordOf ((complexEucGens (n + n)).witt j))) = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger (holoFun F hF true j (coordOf ((complexEucGens (n + n)).witt j))) = 0 := sorry

/-- **[BDeSS08b, Proposition 3], p. 18**: a function `g` with values in `ℂ_n` (`cliffordN`, the subalgebra of `ℂ_{2n}` generated by `e₁, …, eₙ`) is `h`-monogenic, read as: `gI` is `h`-monogenic, `∂_X(gI) = 0 = ∂_{X|}(gI)`, iff `∂_x g − i g̃ ∂_y = 0 = g ∂_x − i ∂_y g̃`, with `∂_x = ∑ eⱼ ∂_{xⱼ}`, `∂_y = ∑ eⱼ ∂_{yⱼ}` acting on the left or on the right (`smoothMulRightCC`) and `g̃` the main involution (`smoothInvoluteCC`). -/
theorem proposition_3 {g : cliffordSmoothFun (n + n)} (hg : ∀ ξ, ∃ a ∈ cliffordN n, g ξ = coordOf a) :
    ((smoothDiracWeylC (n + n)).dirac (smoothMulRightCC (complexEucGens (n + n)).hermIdem g) = 0 ∧
        (smoothDiracWeylC (n + n)).twistedDirac (smoothMulRightCC (complexEucGens (n + n)).hermIdem g) = 0) ↔
      (∑ j, (smoothDiracWeylC (n + n)).G (Fin.castAdd n j) ((smoothDiracWeylC (n + n)).D (Fin.castAdd n j) g) -
        Complex.I • ∑ j, smoothMulRightCC ((complexEucGens (n + n)).G (Fin.castAdd n j))
          ((smoothDiracWeylC (n + n)).D (Fin.natAdd n j) (smoothInvoluteCC (n + n) g)) = 0 ∧
      ∑ j, smoothMulRightCC ((complexEucGens (n + n)).G (Fin.castAdd n j)) ((smoothDiracWeylC (n + n)).D (Fin.castAdd n j) g) -
        Complex.I • ∑ j, (smoothDiracWeylC (n + n)).G (Fin.castAdd n j)
          ((smoothDiracWeylC (n + n)).D (Fin.natAdd n j) (smoothInvoluteCC (n + n) g)) = 0) := sorry

/-- **[BDeSS08b, Proposition 4], p. 18**: a function `g` with values in `ℂ_n` is `h`-monogenic (`gI` is, as in Proposition 3) iff `∂_X([g]_k I) = 0` for `k = 0, …, n`, `[g]_k` the projection onto the `k`-vectors (`smoothGradeProjCC`). -/
theorem proposition_4 {g : cliffordSmoothFun (n + n)} (hg : ∀ ξ, ∃ a ∈ cliffordN n, g ξ = coordOf a) :
    ((smoothDiracWeylC (n + n)).dirac (smoothMulRightCC (complexEucGens (n + n)).hermIdem g) = 0 ∧
        (smoothDiracWeylC (n + n)).twistedDirac (smoothMulRightCC (complexEucGens (n + n)).hermIdem g) = 0) ↔
      ∀ k ≤ n, (smoothDiracWeylC (n + n)).dirac (smoothMulRightCC (complexEucGens (n + n)).hermIdem (smoothGradeProjCC (n + n) k g)) = 0 := sorry

/-! §3.2: action of the unitary group -/

/-- **[BDeSS08b, Lemma 11], p. 19**: for `s ∈ Ũ(n)`, `h(s)[z] = s z s† ∈ ℂΛₙ¹`. -/
theorem lemma_11_z {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (w : Fin n → ℂ) :
    ∃ a : Fin n → ℂ, oneTmul s * (complexEucGens (n + n)).hvec w * oneTmul (star s) = ∑ j, a j • (complexEucGens (n + n)).witt j := sorry

/-- **[BDeSS08b, Lemma 11], p. 19**: for `s ∈ Ũ(n)`, `h(s)[z†] = s z† s† ∈ ℂΛₙ†¹`. -/
theorem lemma_11_zDagger {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ unitarySpin n) (w : Fin n → ℂ) :
    ∃ b : Fin n → ℂ, oneTmul s * (complexEucGens (n + n)).hvecDagger w * oneTmul (star s) =
      ∑ j, b j • (complexEucGens (n + n)).wittDagger j := sorry

/-- **[BDeSS08b, Theorem 1], p. 19**: for `s ∈ Ũ(n)`, `[∂_z, L(s)] = 0 = [∂_z†, L(s)]`, with `L(s)[g](X) = s g(s̄ X s)` (`smoothSpinL`; the point `s̄ X s` is `A_s ξ` for the conjugation matrix `A_s` of `s`, `ι_matPt_spinMatrix`). -/
theorem theorem_1 {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    (smoothDiracWeylC (n + n)).hDirac * smoothSpinL ⟨s, hs.1⟩ - smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDirac = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger * smoothSpinL ⟨s, hs.1⟩ - smoothSpinL ⟨s, hs.1⟩ * (smoothDiracWeylC (n + n)).hDiracDagger = 0 := sorry

/-- **[BDeSS08b, Lemma 12], p. 20**, in the Wirtinger reading: for `b ∈ s̃u(n)`, `−[b, z] = ∑ₚ 𝔣ₚ(−Lₚ)` with `Lₚ = ∑_q c_{pq} z_q`, and `{−[b, z], ∂̇_z} = ∑ₚ (−Lₚ) ∂_{zₚ}`, the derivative of `g` in the direction `−[b, z]` that the limit `lim_{ε→0} (g(z − ε[b, z], z†) − g(z, z†))/ε` stands for; likewise `−[b, z†] = ∑_q 𝔣_q†(−L'_q)` and `{−[b, z†], ∂̇_z†} = ∑_q (−L'_q) ∂_{z̄_q}`. -/
theorem lemma_12 {b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hb : b ∈ (complexEucGens (n + n)).specialUnitaryLie) :
    ∃ c d : Fin n → Fin n → ℂ,
      -(smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hz - (smoothDiracWeylC (n + n)).hz * smoothCliffordOpCC b) = ∑ p, (smoothDiracWeylC (n + n)).witt p * ∑ q, -c p q • (smoothDiracWeylC (n + n)).zCoord q ∧
      (smoothDiracWeylC (n + n)).anticommDot (-(smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hz - (smoothDiracWeylC (n + n)).hz * smoothCliffordOpCC b)) =
        ∑ p, (∑ q, -c p q • (smoothDiracWeylC (n + n)).zCoord q) * (smoothDiracWeylC (n + n)).dz p ∧
      -(smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b) =
        ∑ q, (smoothDiracWeylC (n + n)).wittDagger q * ∑ p, -d q p • (smoothDiracWeylC (n + n)).zcCoord p ∧
      (smoothDiracWeylC (n + n)).anticommDotDagger (-(smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) =
        ∑ q, (∑ p, -d q p • (smoothDiracWeylC (n + n)).zcCoord p) * (smoothDiracWeylC (n + n)).dzc q := sorry

/-- **[BDeSS08b, Lemma 13], p. 22**: for `b ∈ s̃u(n)`, `[∂_z, {[b, z†], ∂̇_z†}] = 0` (3.6) and `[∂_z, {[b, z], ∂̇_z}] = [∂_z, b]` (3.7); `b` acts by left multiplication, `{A, ∂̇_z} = A∂_z + ∑ⱼ 𝔣ⱼ† A ∂_{zⱼ}` (`anticommDot`). -/
theorem lemma_13 {b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hb : b ∈ (complexEucGens (n + n)).specialUnitaryLie) :
    (smoothDiracWeylC (n + n)).hDirac * ((smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDirac = 0 ∧
      (smoothDiracWeylC (n + n)).hDirac * ((smoothDiracWeylC (n + n)).anticommDot (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hz - (smoothDiracWeylC (n + n)).hz * smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).anticommDot (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hz - (smoothDiracWeylC (n + n)).hz * smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDirac = (smoothDiracWeylC (n + n)).hDirac * (smoothCliffordOpCC b) - (smoothCliffordOpCC b) * (smoothDiracWeylC (n + n)).hDirac := sorry

/-- **[BDeSS08b, Lemma 14], p. 22**, corrected: for `b ∈ s̃u(n)`, `[∂_z†, {[b, z], ∂̇_z}] = 0` and `[∂_z†, {[b, z†], ∂̇_z†}] = [∂_z†, b]`; the printed lemma interchanges `z` and `z†` (*Errata*). -/
theorem lemma_14 {b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hb : b ∈ (complexEucGens (n + n)).specialUnitaryLie) :
    (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).anticommDot (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hz - (smoothDiracWeylC (n + n)).hz * smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).anticommDot (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hz - (smoothDiracWeylC (n + n)).hz * smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDiracDagger = 0 ∧
      (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDiracDagger = (smoothDiracWeylC (n + n)).hDiracDagger * (smoothCliffordOpCC b) - (smoothCliffordOpCC b) * (smoothDiracWeylC (n + n)).hDiracDagger := sorry

/-- **[BDeSS08b, Theorem 2], p. 23**: for `b ∈ s̃u(n)`, `[∂_z, dL(b)] = 0 = [∂_z†, dL(b)]`, with `dL(b) = {−[b, z], ∂̇_z} + {−[b, z†], ∂̇_z†} + b` as in (3.5) (`dL`). -/
theorem theorem_2 {b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (hb : b ∈ (complexEucGens (n + n)).specialUnitaryLie) :
    (smoothDiracWeylC (n + n)).hDirac * ((smoothDiracWeylC (n + n)).dL (smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).dL (smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDirac = 0 ∧ (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).dL (smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).dL (smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDiracDagger = 0 := sorry

/-! §4.1: h-spherical monogenics -/

/-- **[BDeSS08b, Definition 2], p. 23**: `g` is homogeneous of degree `(k, l)` iff `g(ηz, η̄z†) = ηᵏ η̄ˡ g(z, z†)` for every `η ≠ 0`, `η · (x, y) = (Re η x − Im η y, Im η x + Re η y)`. -/
theorem definition_2 {g : cliffordSmoothFun (n + n)} {k l : ℕ} :
    IsBihomogeneous g k l ↔ ∀ η : ℂ, η ≠ 0 → ∀ ξ, g (η.re • ξ + η.im • jPt ξ) = (η ^ k * starRingEnd ℂ η ^ l) • g ξ := sorry

/-- **[BDeSS08b, Lemma 15], p. 23**: a homogeneous function of degree `(k, l)` has `E_z R = k R` and `E_{z†} R = l R`. -/
theorem lemma_15 {R : cliffordSmoothFun (n + n)} {k l : ℕ} (h : IsBihomogeneous R k l) :
    (smoothDiracWeylC (n + n)).hEuler R = (k : ℂ) • R ∧ (smoothDiracWeylC (n + n)).hEulerDagger R = (l : ℂ) • R := sorry

/-- **[BDeSS08b, Definition 3], p. 24**: a homogeneous function of degree `(k, l)` with `∂_z P = 0 = ∂_z† P` is an `h`-spherical monogenic of degree `(k, l)` (`IsHSphericalMonogenic`, the eigenvalue form, by Lemma 15). -/
theorem definition_3 {P : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : IsBihomogeneous P k l) (h₁ : (smoothDiracWeylC (n + n)).hDirac P = 0) (h₂ : (smoothDiracWeylC (n + n)).hDiracDagger P = 0) :
    (smoothDiracWeylC (n + n)).IsHSphericalMonogenic P k l := sorry

/-- **[BDeSS08b, Example 2], p. 24**: `zⱼᵏ 𝔣ⱼ†` is an `h`-spherical monogenic of degree `(k, 0)`. -/
theorem example_2_i (j : Fin n) (k : ℕ) :
    (smoothDiracWeylC (n + n)).IsHSphericalMonogenic (((smoothDiracWeylC (n + n)).zCoord j ^ k) (smoothConst (coordOf ((complexEucGens (n + n)).wittDagger j)))) k 0 := sorry

/-- **[BDeSS08b, Example 2], p. 24**: `(zⱼᶜ)ˡ 𝔣ⱼ` is an `h`-spherical monogenic of degree `(0, l)`. -/
theorem example_2_ii (j : Fin n) (l : ℕ) :
    (smoothDiracWeylC (n + n)).IsHSphericalMonogenic (((smoothDiracWeylC (n + n)).zcCoord j ^ l) (smoothConst (coordOf ((complexEucGens (n + n)).witt j)))) 0 l := sorry

/-- **[BDeSS08b, Example 2], p. 24**: for `j₁ ≠ j₂`, `z_{j₁}ᵏ (z_{j₂}ᶜ)ˡ 𝔣_{j₁}† 𝔣_{j₂}` is an `h`-spherical monogenic of degree `(k, l)`. -/
theorem example_2_iii {j₁ j₂ : Fin n} (h : j₁ ≠ j₂) (k l : ℕ) :
    (smoothDiracWeylC (n + n)).IsHSphericalMonogenic (((smoothDiracWeylC (n + n)).zCoord j₁ ^ k) (((smoothDiracWeylC (n + n)).zcCoord j₂ ^ l)
      (smoothConst (coordOf ((complexEucGens (n + n)).wittDagger j₁ * (complexEucGens (n + n)).witt j₂))))) k l := sorry

/-- **[BDeSS08b, Lemma 16], p. 26**: `(Γ_z + Γ_{z†}) P_{k,l} = −(k + l) P_{k,l}`. -/
theorem lemma_16 {ψ : cliffordSmoothFun (n + n)} {k l : ℕ} (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ψ k l) :
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • ψ = (-((k : ℂ) + l)) • ψ := sorry

/-- **[BDeSS08b, Lemma 16], p. 26**: `Γ_z P_{k,l} = −k P_{k,l}`. -/
theorem lemma_16_z {ψ : cliffordSmoothFun (n + n)} {k l : ℕ} (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ψ k l) :
    (smoothDiracWeylC (n + n)).hGamma • ψ = (-(k : ℂ)) • ψ := sorry

/-- **[BDeSS08b, Lemma 16], p. 26**: `Γ_{z†} P_{k,l} = −l P_{k,l}`. -/
theorem lemma_16_zDagger {ψ : cliffordSmoothFun (n + n)} {k l : ℕ} (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ψ k l) :
    (smoothDiracWeylC (n + n)).hGammaDagger • ψ = (-(l : ℂ)) • ψ := sorry

/-- **[BDeSS08b, Lemma 17], p. 26**: `E_z`, `E_{z†}` commute with `Γ_z`, `Γ_{z†}`. -/
theorem lemma_17 :
    (smoothDiracWeylC (n + n)).hEuler * (smoothDiracWeylC (n + n)).hGamma = (smoothDiracWeylC (n + n)).hGamma * (smoothDiracWeylC (n + n)).hEuler ∧
    (smoothDiracWeylC (n + n)).hEuler * (smoothDiracWeylC (n + n)).hGammaDagger = (smoothDiracWeylC (n + n)).hGammaDagger * (smoothDiracWeylC (n + n)).hEuler ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hGamma = (smoothDiracWeylC (n + n)).hGamma * (smoothDiracWeylC (n + n)).hEulerDagger ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hGammaDagger = (smoothDiracWeylC (n + n)).hGammaDagger * (smoothDiracWeylC (n + n)).hEulerDagger := sorry

/-- **[BDeSS08b, Lemma 18], p. 26**: `Γ_z[|z|²] = 2 z ∧ z†`, `Γ_{z†}[|z|²] = 2 z† ∧ z`, `(Γ_z + Γ_{z†})[|z|²] = 0`, `E_z[|z|²] = |z|² = E_{z†}[|z|²]`; stated on `|z|²ω` for an `ω` with `E_zω = E_{z†}ω = ∂_zω = ∂_z†ω = 0`. -/
theorem lemma_18 {ω : cliffordSmoothFun (n + n)} (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ω 0 0) :
    (smoothDiracWeylC (n + n)).hGamma • ((smoothDiracWeylC (n + n)).hNormSq • ω) = (2 : ℂ) • ((smoothDiracWeylC (n + n)).hWedge • ω) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger • ((smoothDiracWeylC (n + n)).hNormSq • ω) = (-2 : ℂ) • ((smoothDiracWeylC (n + n)).hWedge • ω) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • ((smoothDiracWeylC (n + n)).hNormSq • ω) = 0 ∧
    (smoothDiracWeylC (n + n)).hEuler • ((smoothDiracWeylC (n + n)).hNormSq • ω) = (smoothDiracWeylC (n + n)).hNormSq • ω ∧
    (smoothDiracWeylC (n + n)).hEulerDagger • ((smoothDiracWeylC (n + n)).hNormSq • ω) = (smoothDiracWeylC (n + n)).hNormSq • ω ∧
    ((smoothDiracWeylC (n + n)).hEuler - (smoothDiracWeylC (n + n)).hEulerDagger) • ((smoothDiracWeylC (n + n)).hNormSq • ω) = 0 := sorry

/-- **[BDeSS08b, Lemma 19], p. 28**: on `P_{k,l}`, `Γ P = Γ| P = −(k + l) P`, `½(Γ + Γ|) = Γ_z + Γ_{z†}`, `E P = (k + l) P`. -/
theorem lemma_19 {ψ : cliffordSmoothFun (n + n)} {k l : ℕ} (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ψ k l) :
    (smoothDiracWeylC (n + n)).gamma • ψ = (-((k : ℂ) + l)) • ψ ∧
    (smoothDiracWeylC (n + n)).twistedGamma • ψ = (-((k : ℂ) + l)) • ψ ∧
    ((1 / 2 : ℂ) • ((smoothDiracWeylC (n + n)).gamma + (smoothDiracWeylC (n + n)).twistedGamma)) • ψ = ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • ψ ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • ψ = (-((k : ℂ) + l)) • ψ ∧
    (smoothDiracWeylC (n + n)).euler • ψ = ((k : ℂ) + l) • ψ := sorry

/-- **[BDeSS08b, Lemma 20], p. 29**: `(X| · ∂_X) P = i(k − l) P`, `(X| ∧ ∂_X) P = −i(k − l) P`. -/
theorem lemma_20 {ψ : cliffordSmoothFun (n + n)} {k l : ℕ} (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ψ k l) :
    (smoothDiracWeylC (n + n)).angularEuler • ψ = (Complex.I * ((k : ℂ) - l)) • ψ ∧
    (smoothDiracWeylC (n + n)).vecWedge (smoothDiracWeylC (n + n)).twPosC (smoothDiracWeylC (n + n)).D • ψ = (-(Complex.I * ((k : ℂ) - l))) • ψ := sorry

/-- **[BDeSS08b, Lemma 21], p. 29**: `(X · ∂_{X|}) P = −i(k − l) P`, `(X ∧ ∂_{X|}) P = i(k − l) P`. -/
theorem lemma_21 {ψ : cliffordSmoothFun (n + n)} {k l : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsHSphericalMonogenic ψ k l) :
    (smoothDiracWeylC (n + n)).angularEulerTw • ψ = (-(Complex.I * ((k : ℂ) - l))) • ψ ∧
    (smoothDiracWeylC (n + n)).vecWedge (smoothDiracWeylC (n + n)).X (smoothDiracWeylC (n + n)).twDirC • ψ = (Complex.I * ((k : ℂ) - l)) • ψ := sorry

/-! §4.2: the Fischer decomposition -/

/-- **[BDeSS08b, Definition 4], p. 30**: the Fischer inner product `(R; S) = [R†(2∂_z†, 2∂_z) S]₀` of `ℂ_{2n}`-valued polynomials (`hermPolyFischer`), the Fischer dual `R†(2∂_z†, 2∂_z)` (`fischerDual`) being obtained by `zⱼ ↦ 2∂_{zⱼ}`, `zⱼᶜ ↦ 2∂_{zⱼᶜ}`, `i ↦ −i`, `a ↦ a†`, and `[·]₀` the scalar part of the constant term; it holds for any two polynomials, of equal degree or not. -/
theorem definition_4 (R S : HermPoly n) :
    hermPolyFischer R S = complexCliffordCoord (n + n) ∅ (constTerm (fischerDual R S)) := sorry

/-- **[BDeSS08b, Lemma 22], p. 30**: the Fischer inner product is a positive definite Hermitean inner product on `P_{k,l}`: linear in `S`, `(R; S)ᶜ = (S; R)`, `(R; R) ≥ 0` with equality only for `R = 0`. -/
theorem lemma_22 (k l : ℕ) :
    (∀ (c : ℂ) (R S S' : HermPoly n), hermPolyFischer R (c • S + S') = c * hermPolyFischer R S + hermPolyFischer R S') ∧
    (∀ R ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l, ∀ S ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l, starRingEnd ℂ (hermPolyFischer R S) = hermPolyFischer S R) ∧
    ∀ R ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l, (∃ r : ℝ, 0 ≤ r ∧ hermPolyFischer R R = r) ∧ (hermPolyFischer R R = 0 → R = 0) := sorry

/-- **[BDeSS08b, Theorem 3], p. 30**, the little Fischer decomposition: `P_{k,l} = M⁺_{k,l} ⊕ (z P_{k−1,l} + z† P_{k,l−1})`, orthogonal for the Fischer inner product; `M⁺_{k,l}` the `h`-monogenic polynomials of degree `(k, l)` (`hMonPoly`). -/
theorem theorem_3 (k l : ℕ) :
    hMonPoly (complexEucGens (n + n)) k l ⊔ hzRange (complexEucGens (n + n)) k l = hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l ∧
      Disjoint (hMonPoly (complexEucGens (n + n)) k l) (hzRange (complexEucGens (n + n)) k l) ∧
      ∀ u ∈ hMonPoly (complexEucGens (n + n)) k l, ∀ w ∈ hzRange (complexEucGens (n + n)) k l, hermPolyFischer u w = 0 := sorry

/-- **[BDeSS08b, Theorem 3, (4.7)], p. 30**: every `R_{k,l}` is `P_{k,l} + (z R⁽¹⁾_{k−1,l} + z† R⁽²⁾_{k,l−1})` with a unique `h`-spherical monogenic `P_{k,l}`. -/
theorem theorem_3_decomposition (k l : ℕ) {R : HermPoly n} (hR : R ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l) :
    ∃! P, P ∈ hMonPoly (complexEucGens (n + n)) k l ∧ ∃ R₁ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) l, ∃ R₂ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k ((l : ℤ) - 1),
      R = P + (hermPolyDW n).hz R₁ + (hermPolyDW n).hzDagger R₂ := sorry

/-- **[BDeSS08b, Proposition 5], p. 31**: `z P_{k−1,l} + z† P_{k,l−1} = (z M⁺_{k−1,l} + z† M⁺_{k,l−1}) ⊕⊥ (z z† P_{k−1,l−1} + z† z P_{k−1,l−1})`. -/
theorem proposition_5 (k l : ℕ) :
    hzMonRange (complexEucGens (n + n)) k l ⊔ hzzRange (complexEucGens (n + n)) k l =
        hzRange (complexEucGens (n + n)) k l ∧
      Disjoint (hzMonRange (complexEucGens (n + n)) k l) (hzzRange (complexEucGens (n + n)) k l) ∧
      ∀ u ∈ hzMonRange (complexEucGens (n + n)) k l, ∀ w ∈ hzzRange (complexEucGens (n + n)) k l,
        hermPolyFischer u w = 0 := sorry

/-- **[BDeSS08b, Proposition 5], p. 31**: in `F = z P_{k−1,l} + z† P_{k,l−1} + z z† R_{k−1,l−1} + z† z R̃_{k−1,l−1}` the polynomials `z P_{k−1,l}` and `z† P_{k,l−1}` are unique. -/
theorem proposition_5_unique (k l : ℕ) {P₁ P₁' P₂ P₂' R₁ R₁' R₂ R₂' : HermPoly n}
    (hP₁ : P₁ ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l) (hP₁' : P₁' ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l)
    (hP₂ : P₂ ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1)) (hP₂' : P₂' ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1))
    (hR₁ : R₁ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1)) (hR₁' : R₁' ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1))
    (hR₂ : R₂ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1)) (hR₂' : R₂' ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1))
    (h : (hermPolyDW n).hz P₁ + (hermPolyDW n).hzDagger P₂ + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁ + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂ = (hermPolyDW n).hz P₁' + (hermPolyDW n).hzDagger P₂' + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁' + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂') :
    (hermPolyDW n).hz P₁ = (hermPolyDW n).hz P₁' ∧ (hermPolyDW n).hzDagger P₂ = (hermPolyDW n).hzDagger P₂' := sorry

/-- **[BDeSS08b, Lemma 23], p. 33**, for `τ ≠ 0`: if `τλ = 0` then `λ = τμ` for some `μ`. -/
theorem lemma_23 {u : Fin (n + n) → ℂ} (hu : u ≠ 0) {lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)} (h : (complexEucGens (n + n)).vecG u * lam = 0) :
    ∃ μ, lam = (complexEucGens (n + n)).vecG u * μ := sorry

/-- **[BDeSS08b, Corollary 2], p. 33**: `R_{k,l} = P_{k,l} + z P_{k−1,l} + z† P_{k,l−1} + z z† R_{k−1,l−1} + z† z R̃_{k−1,l−1}` with `P_{k,l}`, `P_{k−1,l}`, `P_{k,l−1}` `h`-spherical monogenics; existence. -/
theorem corollary_2 (k l : ℕ) {R : HermPoly n} (hR : R ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l) :
    ∃ P ∈ hMonPoly (complexEucGens (n + n)) k l, ∃ P₁ ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l, ∃ P₂ ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1),
      ∃ R₁ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1), ∃ R₂ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1),
        R = P + (hermPolyDW n).hz P₁ + (hermPolyDW n).hzDagger P₂ + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁ + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂ := sorry

/-- **[BDeSS08b, Corollary 2], p. 33**: in that decomposition `P_{k,l}`, `z P_{k−1,l}` and `z† P_{k,l−1}` are unique. -/
theorem corollary_2_unique (k l : ℕ) {P P' P₁ P₁' P₂ P₂' R₁ R₁' R₂ R₂' : HermPoly n}
    (hP : P ∈ hMonPoly (complexEucGens (n + n)) k l) (hP' : P' ∈ hMonPoly (complexEucGens (n + n)) k l)
    (hP₁ : P₁ ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l) (hP₁' : P₁' ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l)
    (hP₂ : P₂ ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1)) (hP₂' : P₂' ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1))
    (hR₁ : R₁ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1)) (hR₁' : R₁' ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1))
    (hR₂ : R₂ ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1)) (hR₂' : R₂' ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n ((k : ℤ) - 1) ((l : ℤ) - 1))
    (h : P + (hermPolyDW n).hz P₁ + (hermPolyDW n).hzDagger P₂ + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁ + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂ = P' + (hermPolyDW n).hz P₁' + (hermPolyDW n).hzDagger P₂' + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger) R₁' + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) R₂') :
    P = P' ∧ (hermPolyDW n).hz P₁ = (hermPolyDW n).hz P₁' ∧ (hermPolyDW n).hzDagger P₂ = (hermPolyDW n).hzDagger P₂' := sorry

/-- **[BDeSS08b, Lemma 24], p. 33**: for `p ≥ 1`, `(zz†)ᵖ P + (z†z)ᵖ P̃ = 0` gives `z† P = 0` and `z P̃ = 0`; it holds for all smooth `P`, `P̃`, spherical monogenic or not. -/
theorem lemma_24 {P Q : cliffordSmoothFun (n + n)} (p : ℕ)
    (h : ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) ^ (p + 1) • P + ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) ^ (p + 1) • Q = 0) :
    (smoothDiracWeylC (n + n)).hzDagger • P = 0 ∧ (smoothDiracWeylC (n + n)).hz • Q = 0 := sorry

/-- **[BDeSS08b, Lemma 25], p. 34**: `z†(zz†)ᵖ P + z(z†z)ᵖ P̃ = 0` gives `z† P = 0` and `z P̃ = 0`, for all smooth `P`, `P̃`. -/
theorem lemma_25 {P Q : cliffordSmoothFun (n + n)} (p : ℕ)
    (h : ((smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) ^ p) • P +
      ((smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) ^ p) • Q = 0) :
    (smoothDiracWeylC (n + n)).hzDagger • P = 0 ∧ (smoothDiracWeylC (n + n)).hz • Q = 0 := sorry

/-- **[BDeSS08b, Theorem 4 (i)], p. 34**, existence: `R_{k,l} = P_{k,l} + z P̃_{k−1,l} + z† P̃_{k,l−1} + ∑ₚ |z|^{2p−2}(z z† P_{k−p,l−p} + z† z P̃_{k−p,l−p}) + ∑ₚ |z|^{2p−2}(z† z z† P_{k−p,l−p−1} + z z† z P̃_{k−p−1,l−p})`, all `h`-spherical monogenics of the indicated degrees, `p = 1, …, k + l` (the terms with `p > min(k, l)` vanish). -/
theorem theorem_4_i (k l : ℕ) {R : HermPoly n} (hR : R ∈ hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l) :
    ∃ (P₀ A₁ B₁ : HermPoly n) (P Q U V : ℕ → HermPoly n),
      P₀ ∈ hMonPoly (complexEucGens (n + n)) k l ∧ A₁ ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l ∧ B₁ ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1) ∧
      (∀ p : ℕ, P p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧ Q p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧
        U p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p - 1) ∧ V p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p - 1) ((l : ℤ) - p)) ∧
      R = P₀ + (hermPolyDW n).hz A₁ + (hermPolyDW n).hzDagger B₁ +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hz * (hermPolyDW n).hzDagger) (P p) + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) (Q p)) +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hzDagger * (hermPolyDW n).hz * (hermPolyDW n).hzDagger) (U p) + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger * (hermPolyDW n).hz) (V p)) := sorry

/-- **[BDeSS08b, Theorem 4 (i)], p. 34**, uniqueness: `P_{k,l}`, `z P̃_{k−1,l}`, `z† P̃_{k,l−1}` and, for `p ≥ 1`, `z† P_{k−p,l−p}`, `z P̃_{k−p,l−p}`, `z† P_{k−p,l−p−1}`, `z P̃_{k−p−1,l−p}` are determined by `R_{k,l}`. -/
theorem theorem_4_i_unique (k l : ℕ)
    {P₀ A₁ B₁ P₀' A₁' B₁' : HermPoly n} {P Q U V P' Q' U' V' : ℕ → HermPoly n}
    (h₀ : P₀ ∈ hMonPoly (complexEucGens (n + n)) k l) (h₁ : A₁ ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l) (h₂ : B₁ ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1))
    (hp : ∀ p : ℕ, P p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧ Q p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧
      U p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p - 1) ∧ V p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p - 1) ((l : ℤ) - p))
    (h₀' : P₀' ∈ hMonPoly (complexEucGens (n + n)) k l) (h₁' : A₁' ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - 1) l) (h₂' : B₁' ∈ hMonPoly (complexEucGens (n + n)) k ((l : ℤ) - 1))
    (hp' : ∀ p : ℕ, P' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧ Q' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p) ∧
      U' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p) ((l : ℤ) - p - 1) ∧ V' p ∈ hMonPoly (complexEucGens (n + n)) ((k : ℤ) - p - 1) ((l : ℤ) - p))
    (h : P₀ + (hermPolyDW n).hz A₁ + (hermPolyDW n).hzDagger B₁ +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hz * (hermPolyDW n).hzDagger) (P p) + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) (Q p)) +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hzDagger * (hermPolyDW n).hz * (hermPolyDW n).hzDagger) (U p) + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger * (hermPolyDW n).hz) (V p)) =
      P₀' + (hermPolyDW n).hz A₁' + (hermPolyDW n).hzDagger B₁' +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hz * (hermPolyDW n).hzDagger) (P' p) + ((hermPolyDW n).hzDagger * (hermPolyDW n).hz) (Q' p)) +
        ∑ p ∈ Finset.Icc 1 (k + l), ((hermPolyDW n).hNormSq ^ (p - 1)) (((hermPolyDW n).hzDagger * (hermPolyDW n).hz * (hermPolyDW n).hzDagger) (U' p) + ((hermPolyDW n).hz * (hermPolyDW n).hzDagger * (hermPolyDW n).hz) (V' p))) :
    P₀ = P₀' ∧ (hermPolyDW n).hz A₁ = (hermPolyDW n).hz A₁' ∧ (hermPolyDW n).hzDagger B₁ = (hermPolyDW n).hzDagger B₁' ∧
      ∀ p ∈ Finset.Icc 1 (k + l), (hermPolyDW n).hzDagger (P p) = (hermPolyDW n).hzDagger (P' p) ∧ (hermPolyDW n).hz (Q p) = (hermPolyDW n).hz (Q' p) ∧
        (hermPolyDW n).hzDagger (U p) = (hermPolyDW n).hzDagger (U' p) ∧ (hermPolyDW n).hz (V p) = (hermPolyDW n).hz (V' p) := sorry

/-- **[BDeSS08b, Theorem 4 (ii)], p. 34**: the orthogonal decomposition `P_{k,l} = M⁺_{k,l} ⊕ (z M⁺_{k−1,l} + z† M⁺_{k,l−1}) ⊕ (z z† M⁺_{k−1,l−1} + z† z M⁺_{k−1,l−1}) ⊕ ⋯`, the `s`-th summand `wₛ M⁺ + w'ₛ M⁺` with `wₛ = z z† z ⋯`, `w'ₛ = z† z z† ⋯` of length `s` (`hPolyPiece`). -/
theorem theorem_4_ii (k l : ℕ) :
    ⨆ s, hPolyPiece (complexEucGens (n + n)) k l s = hPolyHom (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n k l ∧
      ∀ s t, s ≠ t → ∀ u ∈ hPolyPiece (complexEucGens (n + n)) k l s,
        ∀ w ∈ hPolyPiece (complexEucGens (n + n)) k l t, hermPolyFischer u w = 0 := sorry

/-! §4.3: refined h-spherical monogenics -/

/-- **[BDeSS08b, Lemma 26], p. 35**: `β[λI] = k λI` for `λ ∈ ℂΛ†ᵏₙ`. -/
theorem lemma_26 {k : ℕ} {lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)}
    (hlam : lam ∈ Submodule.span ℂ {x | ∃ l : List (Fin n), l.length = k ∧
      x = (l.map (complexEucGens (n + n)).wittDagger).prod}) :
    (complexEucGens (n + n)).spinElt * (lam * (complexEucGens (n + n)).hermIdem) = (k : ℂ) • (lam * (complexEucGens (n + n)).hermIdem) := sorry

/-! §5: intertwining relations -/

/-- **[BDeSS08b, Proposition 6], p. 36**: intertwining with `z`, items (i)–(ix). -/
theorem proposition_6 :
    (smoothDiracWeylC (n + n)).hEuler * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hEuler + (smoothDiracWeylC (n + n)).hz ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hEulerDagger ∧
    (smoothDiracWeylC (n + n)).spinEuler * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).spinEuler - 1) ∧
    (smoothDiracWeylC (n + n)).hGamma * (smoothDiracWeylC (n + n)).hz = -((smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hGamma - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + 1)) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hDiracDagger) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) * (smoothDiracWeylC (n + n)).hz = -((smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hGamma - (smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + 1)) - (2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hDiracDagger) ∧
    (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * (smoothDiracWeylC (n + n)).hz = 0 ∧
    (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).spinEuler + (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hEuler - (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hGamma) ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).spinEuler + (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hEuler - (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hGamma) := sorry

/-- **[BDeSS08b, Corollary 3], p. 37**: `E_z + β` commutes with `z`. -/
theorem corollary_3 :
    ((smoothDiracWeylC (n + n)).hEuler + (smoothDiracWeylC (n + n)).spinEuler) * (smoothDiracWeylC (n + n)).hz = (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hEuler + (smoothDiracWeylC (n + n)).spinEuler) := sorry

/-- **[BDeSS08b, Proposition 7], p. 37**: intertwining with `z†`, items (i)–(ix). -/
theorem proposition_7 :
    (smoothDiracWeylC (n + n)).hEuler * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hEuler ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hEulerDagger + (smoothDiracWeylC (n + n)).hzDagger ∧
    (smoothDiracWeylC (n + n)).spinEuler * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).spinEuler + 1) ∧
    (smoothDiracWeylC (n + n)).hGamma * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hGamma - (2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hDirac) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger * (smoothDiracWeylC (n + n)).hzDagger = -((smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))) + (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + 1)) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hGamma - (smoothDiracWeylC (n + n)).hGammaDagger + (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))) - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler - 1) - (2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hDirac) ∧
    (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hz * ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (smoothDiracWeylC (n + n)).spinEuler + (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hEulerDagger - (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hGammaDagger) ∧
    (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * (smoothDiracWeylC (n + n)).hzDagger = 0 ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hz * ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (smoothDiracWeylC (n + n)).spinEuler + (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hEulerDagger - (1 / 2 : ℂ) • (smoothDiracWeylC (n + n)).hGammaDagger) := sorry

/-- **[BDeSS08b, Corollary 4], p. 37**: `E_{z†} − β` commutes with `z†`. -/
theorem corollary_4 :
    ((smoothDiracWeylC (n + n)).hEulerDagger - (smoothDiracWeylC (n + n)).spinEuler) * (smoothDiracWeylC (n + n)).hzDagger = (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hEulerDagger - (smoothDiracWeylC (n + n)).spinEuler) := sorry

/-- **[BDeSS08b, Proposition 8], p. 37**: intertwining with `z z†`, items (i)–(ix). -/
theorem proposition_8 :
    (smoothDiracWeylC (n + n)).hEuler * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hEuler + 1) ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hEulerDagger + 1) ∧
    (smoothDiracWeylC (n + n)).spinEuler * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).spinEuler ∧
    (smoothDiracWeylC (n + n)).hGamma * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = -((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hGamma - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler - 1)) + (2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDirac) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = -((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))) + (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + 1)) - (smoothDiracWeylC (n + n)).hNormSq * ((2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))) - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + (smoothDiracWeylC (n + n)).hEulerDagger - (smoothDiracWeylC (n + n)).hGammaDagger) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = -((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger * ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))))) + (smoothDiracWeylC (n + n)).hNormSq * (-((2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n)))) + (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + (smoothDiracWeylC (n + n)).hEuler - (smoothDiracWeylC (n + n)).hEulerDagger + (smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) ∧
    (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = 0 ∧
    (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hzDagger) = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac := sorry

/-- **[BDeSS08b, Proposition 9], p. 38**: intertwining with `z† z`, items (i)–(ix). -/
theorem proposition_9 :
    (smoothDiracWeylC (n + n)).hEuler * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hEuler + 1) ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hEulerDagger + 1) ∧
    (smoothDiracWeylC (n + n)).spinEuler * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).spinEuler ∧
    (smoothDiracWeylC (n + n)).hGamma * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = -((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hGamma - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + 1)) - (smoothDiracWeylC (n + n)).hNormSq * ((2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler + (smoothDiracWeylC (n + n)).hEuler - (smoothDiracWeylC (n + n)).hGamma) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = -((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))) + (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler - 1)) + (2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDiracDagger) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = -((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz * ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))))) + (smoothDiracWeylC (n + n)).hNormSq * (-((2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler) - (smoothDiracWeylC (n + n)).hEuler + (smoothDiracWeylC (n + n)).hEulerDagger + (smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) ∧
    (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger ∧
    (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = 0 ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hz) = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger := sorry

/-- **[BDeSS08b, Proposition 10], p. 38**: intertwining with `|z|²`, items (i)–(ix), item (ii) corrected to `E_{z†}|z|² = |z|²(E_{z†} + 1)`. -/
theorem proposition_10 :
    (smoothDiracWeylC (n + n)).hEuler * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hEuler + 1) ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hEulerDagger + 1) ∧
    (smoothDiracWeylC (n + n)).spinEuler * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).spinEuler ∧
    (smoothDiracWeylC (n + n)).hGamma * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hGamma + (2 : ℂ) • (smoothDiracWeylC (n + n)).hWedge ∧
    (smoothDiracWeylC (n + n)).hGammaDagger * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (smoothDiracWeylC (n + n)).hWedge ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) ∧
    (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger ∧
    (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * (smoothDiracWeylC (n + n)).hNormSq = (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) := sorry

/-- **[BDeSS08b, Proposition 11], p. 39**: intertwining with `z ∧ z†`, items (i)–(ix), item (ix) corrected to `−½|z|²(z∂_z† − z†∂_z)`. -/
theorem proposition_11 :
    (smoothDiracWeylC (n + n)).hEuler * (smoothDiracWeylC (n + n)).hWedge = (smoothDiracWeylC (n + n)).hWedge * ((smoothDiracWeylC (n + n)).hEuler + 1) ∧
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hWedge = (smoothDiracWeylC (n + n)).hWedge * ((smoothDiracWeylC (n + n)).hEulerDagger + 1) ∧
    (smoothDiracWeylC (n + n)).spinEuler * (smoothDiracWeylC (n + n)).hWedge = (smoothDiracWeylC (n + n)).hWedge * (smoothDiracWeylC (n + n)).spinEuler ∧
    (smoothDiracWeylC (n + n)).hGamma * (smoothDiracWeylC (n + n)).hWedge = -((smoothDiracWeylC (n + n)).hWedge * ((smoothDiracWeylC (n + n)).hGamma - (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler)) + (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hEuler + (smoothDiracWeylC (n + n)).spinEuler + (1 / 2 : ℂ) • (1 : Module.End ℂ (cliffordSmoothFun (n + n)))) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger * (smoothDiracWeylC (n + n)).hWedge = -((smoothDiracWeylC (n + n)).hWedge * ((smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))) + (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler)) + (smoothDiracWeylC (n + n)).hNormSq * (-(smoothDiracWeylC (n + n)).hEulerDagger - (n : Module.End ℂ (cliffordSmoothFun (n + n))) + (smoothDiracWeylC (n + n)).spinEuler - (1 / 2 : ℂ) • (1 : Module.End ℂ (cliffordSmoothFun (n + n)))) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) * (smoothDiracWeylC (n + n)).hWedge = -((smoothDiracWeylC (n + n)).hWedge * ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger - (2 : ℂ) • (n : Module.End ℂ (cliffordSmoothFun (n + n))))) + (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hEuler - (smoothDiracWeylC (n + n)).hEulerDagger - (n : Module.End ℂ (cliffordSmoothFun (n + n))) + (2 : ℂ) • (smoothDiracWeylC (n + n)).spinEuler) ∧
    (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * (smoothDiracWeylC (n + n)).hWedge = -((1 / 2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger)) ∧
    (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * (smoothDiracWeylC (n + n)).hWedge = (1 / 2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * (smoothDiracWeylC (n + n)).hWedge = -((1 / 2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger - (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac))) := sorry

/-- **[BDeSS08b, Proposition 12], p. 39**: the actions on type `A`. -/
theorem proposition_12 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeA p ψ = ((p : ℂ) + k) • (smoothDiracWeylC (n + n)).typeA p ψ ∧
    (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeA p ψ = ((p : ℂ) + l) • (smoothDiracWeylC (n + n)).typeA p ψ ∧
    (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeA p ψ = (j : ℂ) • (smoothDiracWeylC (n + n)).typeA p ψ ∧
    (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeA p ψ = (-(k : ℂ)) • (smoothDiracWeylC (n + n)).typeA p ψ +
      (2 * p : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq ^ (p - 1) • ((smoothDiracWeylC (n + n)).hWedge • ψ)) ∧
    (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeA p ψ = (-(l : ℂ)) • (smoothDiracWeylC (n + n)).typeA p ψ -
      (2 * p : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq ^ (p - 1) • ((smoothDiracWeylC (n + n)).hWedge • ψ)) ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • (smoothDiracWeylC (n + n)).typeA p ψ = (-((k : ℂ) + l)) • (smoothDiracWeylC (n + n)).typeA p ψ ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger) • (smoothDiracWeylC (n + n)).typeA p ψ = 0 ∧
    ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) • (smoothDiracWeylC (n + n)).typeA p ψ = 0 := sorry

/-- **[BDeSS08b, Proposition 13], p. 39**: the actions on type `B`, items (iv)–(v) corrected to `(k + 2j + p − 1) B` and `−(l + p) B`. -/
theorem proposition_13 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeB p ψ = ((p : ℂ) + k + 1) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeB p ψ = ((p : ℂ) + l) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeB p ψ = ((j : ℂ) - 1) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeB p ψ = ((k : ℂ) + 2 * j + p - 1) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeB p ψ = (-((l : ℂ) + p)) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • (smoothDiracWeylC (n + n)).typeB p ψ = (2 * (j : ℂ) + k - l - 1) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger) • (smoothDiracWeylC (n + n)).typeB p ψ = 0 ∧
    ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) • (smoothDiracWeylC (n + n)).typeB p ψ = ((j : ℂ) + k) • (smoothDiracWeylC (n + n)).typeC p ψ := sorry

/-- **[BDeSS08b, Proposition 14], p. 40**: the actions on type `C`, items (iv)–(v) corrected to `−(k + p) C` and `(2n − 2j + l + p − 1) C`. -/
theorem proposition_14 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeC p ψ = ((p : ℂ) + k) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
    (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeC p ψ = ((p : ℂ) + l + 1) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
    (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeC p ψ = ((j : ℂ) + 1) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
    (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeC p ψ = (-((k : ℂ) + p)) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
    (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeC p ψ = (2 * (n : ℂ) - 2 * j + l + p - 1) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • (smoothDiracWeylC (n + n)).typeC p ψ =
      (2 * (n : ℂ) - 2 * j - k + l - 1) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger) • (smoothDiracWeylC (n + n)).typeC p ψ = ((n : ℂ) - j + l) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) • (smoothDiracWeylC (n + n)).typeC p ψ = 0 := sorry

/-- **[BDeSS08b, Proposition 15], p. 40**: the actions on type `D`. -/
theorem proposition_15 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeD p ψ = ((p : ℂ) + k + 1) • (smoothDiracWeylC (n + n)).typeD p ψ ∧
    (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeD p ψ = ((p : ℂ) + l + 1) • (smoothDiracWeylC (n + n)).typeD p ψ ∧
    (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeD p ψ = (j : ℂ) • (smoothDiracWeylC (n + n)).typeD p ψ ∧
    (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeD p ψ = ((k : ℂ) + 2 * j) • (smoothDiracWeylC (n + n)).typeD p ψ +
      ((k : ℂ) + j + ((p : ℂ) + 1) / 2) • (smoothDiracWeylC (n + n)).typeA (p + 1) ψ ∧
    (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeD p ψ = ((l : ℂ) - 2 * j + 2 * n) • (smoothDiracWeylC (n + n)).typeD p ψ +
      (-(l : ℂ) + j - n - ((p : ℂ) + 1) / 2) • (smoothDiracWeylC (n + n)).typeA (p + 1) ψ ∧
    ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • (smoothDiracWeylC (n + n)).typeD p ψ = ((k : ℂ) + l + 2 * n) • (smoothDiracWeylC (n + n)).typeD p ψ +
      ((k : ℂ) - l - n + 2 * j) • (smoothDiracWeylC (n + n)).typeA (p + 1) ψ ∧
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger) • (smoothDiracWeylC (n + n)).typeD p ψ = 0 ∧
    ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) • (smoothDiracWeylC (n + n)).typeD p ψ = 0 := sorry

/-- **[BDeSS08b, Corollary 5], p. 41**: `z∂_z† z†∂_z B = (j + k)(n − j + l) B` and `z†∂_z z∂_z† C = (j + k)(n − j + l) C`. -/
theorem corollary_5 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac)) • (smoothDiracWeylC (n + n)).typeB p ψ =
      (((j : ℂ) + k) * ((n : ℂ) - j + l)) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
    ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger)) • (smoothDiracWeylC (n + n)).typeC p ψ =
      (((j : ℂ) + k) * ((n : ℂ) - j + l)) • (smoothDiracWeylC (n + n)).typeC p ψ := sorry

/-- **[BDeSS08b, Theorem 5], p. 41**: the numbers `(p, k, l, j)` of a nonzero `A(p, k, l, j)` are determined by the eigenvalues of `E_z`, `E_{z†}`, `β`, `Γ_z + Γ_{z†}`. -/
theorem theorem_5 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hA : (smoothDiracWeylC (n + n)).typeA p ψ ≠ 0) {a b c d : ℂ}
    (ha : (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeA p ψ = a • (smoothDiracWeylC (n + n)).typeA p ψ)
    (hb : (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeA p ψ = b • (smoothDiracWeylC (n + n)).typeA p ψ)
    (hc : (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeA p ψ = c • (smoothDiracWeylC (n + n)).typeA p ψ)
    (hd : ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • (smoothDiracWeylC (n + n)).typeA p ψ = d • (smoothDiracWeylC (n + n)).typeA p ψ) :
    (p : ℂ) = (a + b + d) / 2 ∧ (k : ℂ) = (a - b - d) / 2 ∧ (l : ℂ) = (b - a - d) / 2 ∧
      (j : ℂ) = c := sorry

/-- **[BDeSS08b, Theorem 6], p. 41**, corrected, type `B`: the eigenvalues determine `j`, `p + k`, `p + l`. -/
theorem theorem_6_B {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hB : (smoothDiracWeylC (n + n)).typeB p ψ ≠ 0) {a b c d e : ℂ}
    (ha : (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeB p ψ = a • (smoothDiracWeylC (n + n)).typeB p ψ)
    (hb : (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeB p ψ = b • (smoothDiracWeylC (n + n)).typeB p ψ)
    (hc : (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeB p ψ = c • (smoothDiracWeylC (n + n)).typeB p ψ)
    (hd : (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeB p ψ = d • (smoothDiracWeylC (n + n)).typeB p ψ)
    (he : (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeB p ψ = e • (smoothDiracWeylC (n + n)).typeB p ψ) :
    (j : ℂ) = c + 1 ∧ (p : ℂ) + k = a - 1 ∧ (p : ℂ) + l = b ∧ d = a + 2 * c ∧ e = -b := sorry

/-- **[BDeSS08b, Theorem 6], p. 41**, corrected, type `C`: the eigenvalues determine `j`, `p + k`, `p + l`. -/
theorem theorem_6_C {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hC : (smoothDiracWeylC (n + n)).typeC p ψ ≠ 0) {a b c d e : ℂ}
    (ha : (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeC p ψ = a • (smoothDiracWeylC (n + n)).typeC p ψ)
    (hb : (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeC p ψ = b • (smoothDiracWeylC (n + n)).typeC p ψ)
    (hc : (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeC p ψ = c • (smoothDiracWeylC (n + n)).typeC p ψ)
    (hd : (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeC p ψ = d • (smoothDiracWeylC (n + n)).typeC p ψ)
    (he : (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeC p ψ = e • (smoothDiracWeylC (n + n)).typeC p ψ) :
    (j : ℂ) = c - 1 ∧ (p : ℂ) + k = a ∧ (p : ℂ) + l = b - 1 ∧ d = -a ∧ e = 2 * n - 2 * c + b := sorry

/-- **[BDeSS08b, Theorem 7], p. 41**: the numbers of `D(p, k, l, j)`, `D` and `A(p + 1)` independent. -/
theorem theorem_7 {ψ : cliffordSmoothFun (n + n)} {k l j : ℕ}
    (h : (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ}
    (hind : LinearIndependent ℂ ![(smoothDiracWeylC (n + n)).typeD p ψ, (smoothDiracWeylC (n + n)).typeA (p + 1) ψ]) {a b c d₁ d₂ : ℂ}
    (ha : (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeD p ψ = a • (smoothDiracWeylC (n + n)).typeD p ψ)
    (hb : (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeD p ψ = b • (smoothDiracWeylC (n + n)).typeD p ψ)
    (hc : (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeD p ψ = c • (smoothDiracWeylC (n + n)).typeD p ψ)
    (hd : ((smoothDiracWeylC (n + n)).hGamma + (smoothDiracWeylC (n + n)).hGammaDagger) • (smoothDiracWeylC (n + n)).typeD p ψ = d₁ • (smoothDiracWeylC (n + n)).typeD p ψ + d₂ • (smoothDiracWeylC (n + n)).typeA (p + 1) ψ) :
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger) • (smoothDiracWeylC (n + n)).typeD p ψ = 0 ∧ ((smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) • (smoothDiracWeylC (n + n)).typeD p ψ = 0 ∧
    (k : ℂ) = (a - b + d₁ - 2 * n) / 2 ∧ (l : ℂ) = (b - a + d₁ - 2 * n) / 2 ∧
    (p : ℂ) = a - 1 - k ∧ (j : ℂ) = c := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDeSS08b, Lemma 23], p. 33**, as printed: "if `τ ∈ ℂ¹ₘ` with `τ² = 0` then, for any
`λ ∈ ℂₘ`, `τλ = 0 ⇒ ∃ μ : λ = τμ`" fails in `ℂ_{2n}`, at `τ = 0`. -/
theorem lemma_23_printed :
    ¬ ∀ u : Fin (n + n) → ℂ, (complexEucGens (n + n)).vecG u * (complexEucGens (n + n)).vecG u = 0 →
      ∀ lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n), (complexEucGens (n + n)).vecG u * lam = 0 →
        ∃ μ, lam = (complexEucGens (n + n)).vecG u * μ := sorry

/-- **[BDeSS08b, Proposition 10 (ii)], p. 38**, as printed: `E_{z†}|z|² = |z|²(E_z + 1)` fails
for `n ≥ 1`, on `z₁ I` (*Errata*). -/
theorem proposition_10_ii_printed (hn : n ≠ 0) :
    (smoothDiracWeylC (n + n)).hEulerDagger * (smoothDiracWeylC (n + n)).hNormSq ≠ (smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hEuler + 1) := sorry

/-- **[BDeSS08b, Proposition 11 (ix)], p. 39**, as printed:
`(z∂_z† + z†∂_z)(z ∧ z†) = −½|z|²(z∂_z† + z†∂_z)` fails for `n ≥ 2`, on `z₂ I` (*Errata*). -/
theorem proposition_11_ix_printed {i j : Fin n} (hij : i ≠ j) :
    ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac) * (smoothDiracWeylC (n + n)).hWedge ≠
      -((1 / 2 : ℂ) • ((smoothDiracWeylC (n + n)).hNormSq * ((smoothDiracWeylC (n + n)).hz * (smoothDiracWeylC (n + n)).hDiracDagger + (smoothDiracWeylC (n + n)).hzDagger * (smoothDiracWeylC (n + n)).hDirac))) := sorry

/-- **[BDeSS08b, Proposition 13 (iv)–(v)], p. 39**, as printed: `Γ_z B = (2j + k) B` and
`Γ_{z†} B = −(l + 1) B` for every `B(p, k, l, j)` fail for `n ≥ 1`, at `p = 0` for the constant
`𝔣₁† I` (*Errata*). -/
theorem proposition_13_printed (hn : n ≠ 0) :
    ¬ ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ), (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j →
      (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeB p ψ = (2 * (j : ℂ) + k) • (smoothDiracWeylC (n + n)).typeB p ψ ∧
        (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeB p ψ = (-((l : ℂ) + 1)) • (smoothDiracWeylC (n + n)).typeB p ψ := sorry

/-- **[BDeSS08b, Proposition 14 (iv)–(v)], p. 40**, as printed: `Γ_z C = −(k + 1) C` and
`Γ_{z†} C = (2n − 2j + l) C` for every `C(p, k, l, j)` fail for `n ≥ 1`, at `p = 0` for the
constant `I` (*Errata*). -/
theorem proposition_14_printed (hn : n ≠ 0) :
    ¬ ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ), (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j →
      (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeC p ψ = (-((k : ℂ) + 1)) • (smoothDiracWeylC (n + n)).typeC p ψ ∧
        (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeC p ψ = (2 * (n : ℂ) - 2 * j + l) • (smoothDiracWeylC (n + n)).typeC p ψ := sorry

/-- **[BDeSS08b, Theorem 6], p. 41**, as printed, type `B`: no function of the eigenvalues of
`E_z`, `E_{z†}`, `β`, `Γ_z`, `Γ_{z†}` returns the numbers `(p, k, l, j)` of every nonzero
`B(p, k, l, j)`, for `n ≥ 2`: `B(0, 1, 1, 1)` of `z₁ z̄₂ 𝔣₁† I` and `B(1, 0, 0, 1)` of `𝔣₁† I`
share the eigenvalues `2, 1, 0, 2, −1` (*Errata*). -/
theorem theorem_6_printed {i j : Fin n} (hij : i ≠ j) :
    ¬ ∃ F : ℂ → ℂ → ℂ → ℂ → ℂ → ℕ × ℕ × ℕ × ℕ, ∀ (ψ : cliffordSmoothFun (n + n)) (k l j p : ℕ),
      (smoothDiracWeylC (n + n)).IsRefinedHSphericalMonogenic ψ k l j → (smoothDiracWeylC (n + n)).typeB p ψ ≠ 0 → ∀ a b c d e : ℂ,
        (smoothDiracWeylC (n + n)).hEuler • (smoothDiracWeylC (n + n)).typeB p ψ = a • (smoothDiracWeylC (n + n)).typeB p ψ →
        (smoothDiracWeylC (n + n)).hEulerDagger • (smoothDiracWeylC (n + n)).typeB p ψ = b • (smoothDiracWeylC (n + n)).typeB p ψ →
        (smoothDiracWeylC (n + n)).spinEuler • (smoothDiracWeylC (n + n)).typeB p ψ = c • (smoothDiracWeylC (n + n)).typeB p ψ →
        (smoothDiracWeylC (n + n)).hGamma • (smoothDiracWeylC (n + n)).typeB p ψ = d • (smoothDiracWeylC (n + n)).typeB p ψ →
        (smoothDiracWeylC (n + n)).hGammaDagger • (smoothDiracWeylC (n + n)).typeB p ψ = e • (smoothDiracWeylC (n + n)).typeB p ψ → F a b c d e = (p, k, l, j) := sorry

/-- **[BDeSS08b, Lemma 14], p. 22**, as printed: "`[∂_z†, {[b, z†], ∂̇_z†}] = 0` for `b ∈ s̃u(n)`"
fails for `n ≥ 2`, at `b = 𝔣ᵢ𝔣ⱼ† − 𝔣ⱼ𝔣ᵢ†`, on `z̄ⱼ 𝔣ᵢ† I` (*Errata*). -/
theorem lemma_14_printed {i j : Fin n} (hij : i ≠ j) :
    ¬ ∀ b ∈ (complexEucGens (n + n)).specialUnitaryLie,
      (smoothDiracWeylC (n + n)).hDiracDagger * ((smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) - ((smoothDiracWeylC (n + n)).anticommDotDagger (smoothCliffordOpCC b * (smoothDiracWeylC (n + n)).hzDagger - (smoothDiracWeylC (n + n)).hzDagger * smoothCliffordOpCC b)) * (smoothDiracWeylC (n + n)).hDiracDagger = 0 := sorry

end CliffordAnalysis.Comparator.BDeSS08b
