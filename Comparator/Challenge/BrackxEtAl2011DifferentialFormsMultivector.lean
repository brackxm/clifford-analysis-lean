/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.DiracWeyl.HermitianKaehlerOperators
public import ClassicalAnalysis.DiracWeyl.HermitianFormsVacuum
public import ClassicalAnalysis.DiracWeyl.HermitianSqueeze
public import CliffordAnalysis.Hermitian.WittBasis
public import CliffordAnalysis.Smooth.MultivectorDirac

/-!
# The comparator challenge: [BDeSS11]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2011DifferentialFormsMultivector.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BDeSS11

/-! ## §2 Multi-vector functions -/

section Clifford

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **[BDeSS11, Lemma 2.1], p. 93**: `X • X| = 0`, the two wedge products, and
`XX| + X|X = X ∧ X| + X| ∧ X = 0`. -/
theorem lemma_2_1 (x y : Fin n → ℂ) :
    CliffordGens.dotProd (𝔊.vecG (Fin.append x y)) (𝔊.vecG (Fin.append y (-x))) = 0 ∧
      CliffordGens.wedgeProd (𝔊.vecG (Fin.append x y)) (𝔊.vecG (Fin.append y (-x))) =
        ∑ j, ∑ k, (if j = k then 0 else (x j * y k) • (𝔊.G (Fin.castAdd n j) * 𝔊.G (Fin.castAdd n k) -
          𝔊.G (Fin.natAdd n k) * 𝔊.G (Fin.natAdd n j))) -
        ∑ j, ∑ k, (x j * x k + y j * y k) • (𝔊.G (Fin.castAdd n j) * 𝔊.G (Fin.natAdd n k)) ∧
      CliffordGens.wedgeProd (𝔊.vecG (Fin.append y (-x))) (𝔊.vecG (Fin.append x y)) =
        ∑ j, ∑ k, (if j = k then 0 else (x j * y k) • (𝔊.G (Fin.castAdd n k) * 𝔊.G (Fin.castAdd n j) -
          𝔊.G (Fin.natAdd n j) * 𝔊.G (Fin.natAdd n k))) -
        ∑ j, ∑ k, (x j * x k + y j * y k) • (𝔊.G (Fin.natAdd n k) * 𝔊.G (Fin.castAdd n j)) ∧
      (𝔊.vecG (Fin.append x y) * 𝔊.vecG (Fin.append y (-x)) +
          𝔊.vecG (Fin.append y (-x)) * 𝔊.vecG (Fin.append x y) = 0 ∧
        CliffordGens.wedgeProd (𝔊.vecG (Fin.append x y)) (𝔊.vecG (Fin.append y (-x))) +
          CliffordGens.wedgeProd (𝔊.vecG (Fin.append y (-x))) (𝔊.vecG (Fin.append x y)) = 0) := sorry

/-- **[BDeSS11], p. 92**: the Grassmann and duality identities of the Witt basis. -/
theorem section_2_witt (j k : Fin n) :
    𝔊.witt j * 𝔊.witt k + 𝔊.witt k * 𝔊.witt j = 0 ∧
      𝔊.wittDagger j * 𝔊.wittDagger k + 𝔊.wittDagger k * 𝔊.wittDagger j = 0 ∧
      𝔊.witt j * 𝔊.wittDagger k + 𝔊.wittDagger k * 𝔊.witt j = if j = k then 1 else 0 := sorry

end Clifford

section DiracWeyl

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **[BDeSS11], p. 94**: `z² = z†² = 0`, `∂_z² = ∂_z†² = 0`, `Δ = 4(∂_z∂_z† + ∂_z†∂_z)`,
`zz† + z†z = |z|² = |X|²`. -/
theorem section_2_isotropy :
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
      S.hDiracDagger * S.hDiracDagger = 0 ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
      S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧ S.normSq = S.hNormSq := sorry

/-- **[BDeSS11], pp. 94–95**: `X = z − z†`, `X| = −i(z + z†)`, `∂_X = 2(∂_z† − ∂_z)`,
`∂_{X|} = −2i(∂_z† + ∂_z)`. -/
theorem section_2_hermitean :
    S.pos = S.hz - S.hzDagger ∧ S.twistedPos = (-Complex.I) • (S.hz + S.hzDagger) ∧
      S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.twistedDirac = (-2 * Complex.I) • (S.hDiracDagger + S.hDirac) := sorry

/-- **[BDeSS11], pp. 104–105**: `E_z = ½E_X + (i/2) X • ∂_{X|}`, `E_z† = ½E_X + (i/2) X| • ∂_X` with
`X • ∂_{X|} = −J`, `X| • ∂_X = J`; `E_z + E_z† = E_X`, `E_z − E_z† = −iJ = i∑(−xⱼ∂_{yⱼ} + yⱼ∂_{xⱼ})`. -/
theorem section_4_euler :
    S.hEuler = (1 / 2 : ℂ) • S.euler + (Complex.I / 2) • (-S.rotGen) ∧
      S.hEulerDagger = (1 / 2 : ℂ) • S.euler + (Complex.I / 2) • S.rotGen ∧
      S.hEuler + S.hEulerDagger = S.euler ∧ S.hEuler - S.hEulerDagger = (-Complex.I) • S.rotGen := sorry

end DiracWeyl

section Forms

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (T : FormCalculus R (n + n))

/-- **[BDeSS11, Property 2.2], p. 96**: `(∂_z ∧)ᶜ = −∂_z† ∧`, `(∂_z •)ᶜ = −∂_z† •`. -/
theorem property_2_2 (c : T.Conj) : c.σ T.hWedge = -T.hWedgeDagger ∧ c.σ T.hDot = -T.hDotDagger := sorry

/-- **[BDeSS11, Property 2.4], p. 96**: isotropy and the anticommutators. -/
theorem property_2_4 :
    (T.hWedge * T.hWedge = 0 ∧ T.hDot * T.hDot = 0 ∧ T.hWedgeDagger * T.hWedgeDagger = 0 ∧
        T.hDotDagger * T.hDotDagger = 0) ∧
      T.hWedge * T.hDot + T.hDot * T.hWedge = 0 ∧
      T.hWedgeDagger * T.hDotDagger + T.hDotDagger * T.hWedgeDagger = 0 ∧
      T.hWedge * T.hWedgeDagger + T.hWedgeDagger * T.hWedge = 0 ∧
      T.hDot * T.hDotDagger + T.hDotDagger * T.hDot = 0 := sorry

/-- **[BDeSS11, Property 2.6], p. 96**: `(∂_z ∧)(∂_z† •) + (∂_z† •)(∂_z ∧) = ⅛Δ`,
`(∂_z† ∧)(∂_z •) + (∂_z •)(∂_z† ∧) = ⅛Δ`. -/
theorem property_2_6 :
    T.hWedge * T.hDotDagger + T.hDotDagger * T.hWedge = (1 / 8 : ℂ) • T.laplacian ∧
      T.hWedgeDagger * T.hDot + T.hDot * T.hWedgeDagger = (1 / 8 : ℂ) • T.laplacian := sorry

/-- **[BDeSS11, Property 2.7], p. 97**: the decompositions of `∂_X ∧`, `∂_X •`, `∂_{X|} ∧`,
`∂_{X|} •` and of `∂_X`, `∂_{X|}`. -/
theorem property_2_7 :
    (T.hWedgeDagger - T.hWedge = (1 / 2 : ℂ) • T.d ∧
        T.hDotDagger - T.hDot = (1 / 2 : ℂ) • T.dStar) ∧
      (T.hWedgeDagger + T.hWedge = (Complex.I / 2) • T.dTw ∧
        T.hDotDagger + T.hDot = (Complex.I / 2) • T.dStarTw) ∧
      T.hWedgeDagger - T.hWedge + T.hDotDagger - T.hDot = (1 / 2 : ℂ) • T.cliffordSystem.dirac ∧
      T.hWedgeDagger + T.hWedge + T.hDotDagger + T.hDot =
        (Complex.I / 2) • T.cliffordSystem.twistedDirac := sorry

/-! ## §3 Differential forms -/

/-- **[BDeSS11], p. 101**: `dzⱼ • = −(∂_{xⱼ}⌋ + i∂_{yⱼ}⌋) = −2∂_{z̄ⱼ}⌋`,
`dz̄ⱼ • = −(∂_{xⱼ}⌋ − i∂_{yⱼ}⌋) = −2∂_{zⱼ}⌋`. -/
theorem section_3_contraction (j : Fin n) :
    (-2 : ℂ) • T.czcC j = -(T.C (Fin.castAdd n j) + Complex.I • T.C (Fin.natAdd n j)) ∧
      (-2 : ℂ) • T.czC j = -(T.C (Fin.castAdd n j) - Complex.I • T.C (Fin.natAdd n j)) := sorry

/-- **[BDeSS11, Property 3.1], p. 100**: `dd| + d|d = 0 = d*d|* + d|*d*`,
`dd|* + d|*d = 0 = d*d| + d|d*`. -/
theorem property_3_1 :
    T.d * T.dTw + T.dTw * T.d = 0 ∧ T.dStar * T.dStarTw + T.dStarTw * T.dStar = 0 ∧
      T.d * T.dStarTw + T.dStarTw * T.d = 0 ∧ T.dStar * T.dTw + T.dTw * T.dStar = 0 := sorry

/-- **[BDeSS11, Property 3.3], p. 102**: the Kähler identities. -/
theorem property_3_3 :
    (T.del * T.delBarStar + T.delBarStar * T.del = 0 ∧
        T.delStar * T.delBar + T.delBar * T.delStar = 0) ∧
      (T.del * T.delBar + T.delBar * T.del = 0 ∧
        T.delStar * T.delBarStar + T.delBarStar * T.delStar = 0) ∧
      (T.del * T.delStar + T.delStar * T.del = (-(1 / 2) : ℂ) • T.laplacian ∧
        T.delBar * T.delBarStar + T.delBarStar * T.delBar = (-(1 / 2) : ℂ) • T.laplacian) := sorry

/-- **[BDeSS11, Property 3.4], pp. 102–103**: `∂ᶜ + ∂ = d`, `∂ᶜ − ∂ = i d|`, `∂* + ∂*ᶜ = d*`,
`∂* − ∂*ᶜ = i d|*`, and `∂ᶜ = ½(d + i d|)`, `∂ = ½(d − i d|)`, `∂* = ½(d* + i d|*)`,
`∂*ᶜ = ½(d* − i d|*)`. -/
theorem property_3_4 :
    (T.del + T.delBar = T.d ∧ T.delBar - T.del = Complex.I • T.dTw) ∧
      (T.delStar + T.delBarStar = T.dStar ∧ T.delStar - T.delBarStar = Complex.I • T.dStarTw) ∧
      (T.delBar = (1 / 2 : ℂ) • (T.d + Complex.I • T.dTw) ∧
        T.del = (1 / 2 : ℂ) • (T.d - Complex.I • T.dTw) ∧
        T.delStar = (1 / 2 : ℂ) • (T.dStar + Complex.I • T.dStarTw) ∧
        T.delBarStar = (1 / 2 : ℂ) • (T.dStar - Complex.I • T.dStarTw)) := sorry

/-! ## §4 The identification -/

omit [Algebra ℂ R] in
/-- **[BDeSS11, Table 1], p. 103**: `∂_X = ∂_X ∧ + ∂_X • = d + d*`, `∂_{X|} = d| + d|*`. -/
theorem table_1 :
    T.cliffordSystem.dirac = T.d + T.dStar ∧ T.cliffordSystem.twistedDirac = T.dTw + T.dStarTw := sorry

/-- **[BDeSS11, Table 2], p. 103**: `𝔣ⱼ† ∧ = −½dzⱼ ∧ = ∂_{z̄ⱼ}⌉`, `𝔣ⱼ† • = −½dzⱼ • = ∂_{z̄ⱼ}⌋`,
`𝔣ⱼ ∧ = ½dz̄ⱼ ∧ = −∂_{zⱼ}⌉`, `𝔣ⱼ • = ½dz̄ⱼ • = −∂_{zⱼ}⌋`. -/
theorem table_2 (j : Fin n) :
    (T.fdW j = (-(1 / 2) : ℂ) • T.dzW j ∧ T.fdW j = T.inflZc j) ∧
      (T.fdC j = (-(1 / 2) : ℂ) • ((-2 : ℂ) • T.czcC j) ∧ T.fdC j = T.czcC j) ∧
      (T.fW j = (1 / 2 : ℂ) • T.dzcW j ∧ T.fW j = -T.inflZ j) ∧
      (T.fC j = (1 / 2 : ℂ) • ((-2 : ℂ) • T.czC j) ∧ T.fC j = -T.czC j) := sorry

/-- **[BDeSS11, Table 3], p. 104**: `∂_z† ∧ = ½∂ᶜ`, `∂_z† • = ½∂*`, `∂_z ∧ = −½∂`, `∂_z • = −½∂*ᶜ`. -/
theorem table_3 :
    T.hWedgeDagger = (1 / 2 : ℂ) • T.delBar ∧ T.hDotDagger = (1 / 2 : ℂ) • T.delStar ∧
      T.hWedge = (-(1 / 2) : ℂ) • T.del ∧ T.hDot = (-(1 / 2) : ℂ) • T.delBarStar := sorry

/-- **[BDeSS11, Proposition 4.2], p. 106**: the contracted and inflated Hermitean Euler operators. -/
theorem proposition_4_2 :
    T.eulerContractZ + T.eulerContractZc = T.eulerContract ∧
      T.eulerInflateZ + T.eulerInflateZc = T.eulerInflate ∧
      T.eulerContractZ - T.eulerContractZc = Complex.I • T.twistContract ∧
      T.eulerInflateZ - T.eulerInflateZc = Complex.I • T.twistInflate ∧
      T.eulerContractZ + T.eulerInflateZ =
        (-(1 / 2) : ℂ) • ∑ j, T.cliffordSystem.zCoord j * ((-2 : ℂ) • T.czC j + T.dzcW j) ∧
      T.eulerContractZc + T.eulerInflateZc =
        (-(1 / 2) : ℂ) • ∑ j, T.cliffordSystem.zcCoord j * ((-2 : ℂ) • T.czcC j + T.dzW j) := sorry

omit [Algebra ℂ R] in
/-- **[BDeSS11, Proposition 4.2 (iii)–(iv)], p. 106**: `X| • dX • = −X • dX| •` and the same for `∧`. -/
theorem proposition_4_2_twist :
    -T.twistContract = ∑ j, (T.X (Fin.castAdd n j) * T.C (Fin.natAdd n j) -
        T.X (Fin.natAdd n j) * T.C (Fin.castAdd n j)) ∧
      -T.twistInflate = -∑ j, (T.X (Fin.castAdd n j) * T.W (Fin.natAdd n j) -
        T.X (Fin.natAdd n j) * T.W (Fin.castAdd n j)) := sorry

/-- **[BDeSS11, Proposition 4.3], pp. 106–107**. -/
theorem proposition_4_3 :
    (T.eulerContractZ + T.eulerContractZc) * (T.eulerContractZ + T.eulerContractZc) = 0 ∧
      (T.eulerInflateZ + T.eulerInflateZc) * (T.eulerInflateZ + T.eulerInflateZc) = 0 ∧
      (T.eulerContractZ + T.eulerInflateZ) * (T.eulerContractZ + T.eulerInflateZ) = 0 ∧
      (T.eulerContractZc + T.eulerInflateZc) * (T.eulerContractZc + T.eulerInflateZc) = 0 ∧
      (T.eulerContractZ + T.eulerInflateZ) * (T.eulerContractZc + T.eulerInflateZc) +
          (T.eulerContractZc + T.eulerInflateZc) * (T.eulerContractZ + T.eulerInflateZ) =
        -T.cliffordSystem.hNormSq ∧
      (T.eulerContractZ + T.eulerContractZc) * (T.eulerInflateZ + T.eulerInflateZc) +
          (T.eulerInflateZ + T.eulerInflateZc) * (T.eulerContractZ + T.eulerContractZc) =
        -T.cliffordSystem.hNormSq := sorry

/-- **[BDeSS11, Proposition 4.4], p. 107**. -/
theorem proposition_4_4 :
    -T.hzDot + T.hzDaggerDot = -T.posDot ∧ -T.hzWedge + T.hzDaggerWedge = -T.posWedge ∧
      -T.hzDot - T.hzDaggerDot = Complex.I • T.twistContract ∧
      -T.hzWedge - T.hzDaggerWedge = Complex.I • T.twistInflate ∧
      -T.hzDot + -T.hzWedge = -T.cliffordSystem.hz ∧
      T.hzDaggerDot + T.hzDaggerWedge = T.cliffordSystem.hzDagger := sorry

/-- **[BDeSS11, Proposition 4.5], p. 107**. -/
theorem proposition_4_5 :
    -T.posDot * T.posDot = 0 ∧ -T.posWedge * T.posWedge = 0 ∧
      (-T.hzDot - T.hzWedge) * (-T.hzDot - T.hzWedge) = 0 ∧
      (T.hzDaggerDot + T.hzDaggerWedge) * (T.hzDaggerDot + T.hzDaggerWedge) = 0 ∧
      -T.cliffordSystem.hz * T.cliffordSystem.hzDagger +
          T.cliffordSystem.hzDagger * -T.cliffordSystem.hz = -T.cliffordSystem.hNormSq ∧
      (-T.hzDot + T.hzDaggerDot - T.hzWedge + T.hzDaggerWedge) * (-T.hzWedge + T.hzDaggerWedge) +
          (-T.hzWedge + T.hzDaggerWedge) * (-T.hzDot + T.hzDaggerDot) =
        -T.cliffordSystem.hNormSq := sorry

omit [Algebra ℂ R] in
/-- **[BDeSS11], p. 108**: `d⌉ = −∑ dxⁱ ∧ dxⁱ ∧` and `d*⌋ = −∑ dxⁱ • dxⁱ •`-type operators vanish. -/
theorem section_4_fermionic_zero : ∑ i, T.W i * -T.W i = 0 ∧ ∑ i, -T.C i * T.C i = 0 := sorry

/-- **[BDeSS11], p. 110**: `∂_X ∧⌋ = 2(∂_z† ∧⌋ − ∂_z ∧⌋) = d⌋`, `∂_X •⌉ = 2(∂_z† •⌉ − ∂_z •⌉) = d*⌉`,
`∂_X ∧⌉ = 0`, `∂_X •⌋ = 0`. -/
theorem section_4_recovery :
    (2 : ℂ) • (T.hWedgeDaggerContract - T.hWedgeContract) = T.degreeOp ∧
      (2 : ℂ) • (T.hDotDaggerInflate - T.hDotInflate) = T.codegreeOp ∧
      (2 : ℂ) • (T.hWedgeDaggerInflate - T.hWedgeInflate) = 0 ∧
      (2 : ℂ) • (T.hDotDaggerContract - T.hDotContract) = 0 := sorry

/-! ## §5 The Kählerian metric -/

/-- **[BDeSS11], p. 111**: `Ω ∧ = ∑ eⱼ ∧ e_{n+j} ∧ = (−2i)∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧ = 2i ∂_z ∧⌉`
([BDeSS11, Definition 5.2]). -/
theorem definition_5_2 :
    T.lefschetz = ∑ j, T.W (Fin.castAdd n j) * T.W (Fin.natAdd n j) ∧
      T.lefschetz = (-2 * Complex.I) • ∑ j, T.fdW j * T.fW j ∧
      T.lefschetz = (2 * Complex.I) • T.hWedgeInflate := sorry

/-- **[BDeSS11, Proposition 5.3], p. 112**. -/
theorem proposition_5_3 :
    (T.lefschetz * T.d - T.d * T.lefschetz = 0 ∧
        T.lefschetz * T.dStar - T.dStar * T.lefschetz = -T.dTw) ∧
      (T.lefschetz * T.hWedgeDagger - T.hWedgeDagger * T.lefschetz = 0 ∧
        T.lefschetz * T.hWedge - T.hWedge * T.lefschetz = 0) ∧
      (T.lefschetz * T.hDotDagger - T.hDotDagger * T.lefschetz = Complex.I • T.hWedgeDagger ∧
        T.lefschetz * T.hDot - T.hDot * T.lefschetz = (-Complex.I) • T.hWedge) := sorry

/-- **[BDeSS11, Definition 5.4], p. 112**: `Λ = ∑ eⱼ • e_{n+j} • = (−2i)∑ 𝔣ⱼ† • 𝔣ⱼ • = 2i ∂_z •⌋`. -/
theorem definition_5_4 :
    T.lambdaOp = (-2 * Complex.I) • ∑ j, T.fdC j * T.fC j ∧
      T.lambdaOp = (2 * Complex.I) • T.hDotContract := sorry

/-- **[BDeSS11, Proposition 5.5], p. 112**. -/
theorem proposition_5_5 :
    (T.lambdaOp * T.d - T.d * T.lambdaOp = -T.dStarTw ∧
        T.lambdaOp * T.dStar - T.dStar * T.lambdaOp = 0) ∧
      (T.lambdaOp * T.hWedgeDagger - T.hWedgeDagger * T.lambdaOp = Complex.I • T.hDotDagger ∧
        T.lambdaOp * T.hWedge - T.hWedge * T.lambdaOp = (-Complex.I) • T.hDot) ∧
      (T.lambdaOp * T.hDotDagger - T.hDotDagger * T.lambdaOp = 0 ∧
        T.lambdaOp * T.hDot - T.hDot * T.lambdaOp = 0) := sorry

/-- **[BDeSS11], p. 112**: `H = n − 2(∂_z† ∧⌋ − ∂_z ∧⌋) = n − d⌋`. -/
theorem section_5_H : T.hOp = (n : R) - T.degreeOp := sorry

/-- **[BDeSS11, Proposition 5.7], p. 113**: `[L, Λ] = H`, `[H, Λ] = 2Λ`, `[H, L] = −2L`. -/
theorem proposition_5_7 :
    T.lefschetz * T.lambdaOp - T.lambdaOp * T.lefschetz = T.hOp ∧
      T.hOp * T.lambdaOp - T.lambdaOp * T.hOp = (2 : ℂ) • T.lambdaOp ∧
      T.hOp * T.lefschetz - T.lefschetz * T.hOp = (-2 : ℂ) • T.lefschetz := sorry

/-! ## §6 The Hodge star -/

/-- **[BDeSS11], p. 113**: `∗² = γ`, `∗⁻¹ = γ∗` (`γ = (−1)ʳ` on `r`-forms), `d* = ∗d∗`, `d|* = ∗d|∗`;
corrected (`section_6_display_printed`): `d = −∗d*∗`, `d| = −∗d*|∗`. -/
theorem section_6_display :
    T.hodge * T.hodge = T.mainInv ∧ T.hodge * (T.mainInv * T.hodge) = 1 ∧
      T.hodge * T.d * T.hodge = T.dStar ∧ T.hodge * T.dStar * T.hodge = -T.d ∧
      T.hodge * T.dTw * T.hodge = T.dStarTw ∧ T.hodge * T.dStarTw * T.hodge = -T.dTw := sorry

/-- **[BDeSS11, Proposition 6.2], p. 114**, corrected (`proposition_6_2_printed`):
`∂_X • = ∗(∂_X ∧)∗`, `∂_X ∧ = −∗(∂_X •)∗`, and the same for `∂_{X|}`, `∂_z`, `∂_z†`. -/
theorem proposition_6_2 :
    (T.dStar = T.hodge * T.d * T.hodge ∧ T.d = -(T.hodge * T.dStar * T.hodge)) ∧
      (T.dStarTw = T.hodge * T.dTw * T.hodge ∧ T.dTw = -(T.hodge * T.dStarTw * T.hodge)) ∧
      (T.hDot = T.hodge * T.hWedge * T.hodge ∧ T.hWedge = -(T.hodge * T.hDot * T.hodge)) ∧
      (T.hDotDagger = T.hodge * T.hWedgeDagger * T.hodge ∧
        T.hWedgeDagger = -(T.hodge * T.hDotDagger * T.hodge)) := sorry

/-- **[BDeSS11, Proposition 6.3], p. 114**, corrected (`proposition_6_3_printed`):
`∂*ᶜ = ∗(∂∧)∗`, `∂ = −∗(∂*ᶜ)∗`, `∂* = ∗(∂ᶜ∧)∗`, `∂ᶜ = −∗(∂*)∗`. -/
theorem proposition_6_3 :
    (T.delBarStar = T.hodge * T.del * T.hodge ∧ T.del = -(T.hodge * T.delBarStar * T.hodge)) ∧
      (T.delStar = T.hodge * T.delBar * T.hodge ∧ T.delBar = -(T.hodge * T.delStar * T.hodge)) := sorry

end Forms

section Module

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ} (T : FormCalculus (Module.End ℂ M) (n + n))

/-- **[BDeSS11, Property 2.3], p. 96**: the shifts of the bidegree. -/
theorem property_2_3 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (p + 1) q (T.hWedge F) ∧ T.IsBidegree p (q - 1) (T.hDot F) ∧
      T.IsBidegree p (q + 1) (T.hWedgeDagger F) ∧ T.IsBidegree (p - 1) q (T.hDotDagger F) := sorry

/-- **[BDeSS11, Property 2.5], p. 96**: the compositions and their actions on `𝓔^{p,q}`. -/
theorem property_2_5 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    (-(T.hWedge * T.hDot) = T.hDot * T.hWedge ∧ T.IsBidegree (p + 1) (q - 1) (T.hWedge (T.hDot F))) ∧
      (-(T.hWedgeDagger * T.hDotDagger) = T.hDotDagger * T.hWedgeDagger ∧
        T.IsBidegree (p - 1) (q + 1) (T.hWedgeDagger (T.hDotDagger F))) ∧
      (T.hWedge * T.hWedgeDagger = -(T.hWedgeDagger * T.hWedge) ∧
        T.IsBidegree (p + 1) (q + 1) (T.hWedge (T.hWedgeDagger F))) ∧
      (T.hDot * T.hDotDagger = -(T.hDotDagger * T.hDot) ∧
        T.IsBidegree (p - 1) (q - 1) (T.hDot (T.hDotDagger F))) := sorry

/-- **[BDeSS11, Proposition 2.8], p. 97**: for a `(p, q)`-function, `∂_X`-, `∂_{X|}`- and
`h`-monogenicity coincide. -/
theorem proposition_2_8 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    (T.cliffordSystem.dirac F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) ∧
      (T.cliffordSystem.twistedDirac F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) ∧
      (T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) := sorry

/-- **[BDeSS11, Property 3.2], p. 102**: the shifts of `∂`, `∂ᶜ`, `∂*`, `∂*ᶜ`. -/
theorem property_3_2 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (p + 1) q (T.del F) ∧ T.IsBidegree p (q + 1) (T.delBar F) ∧
      T.IsBidegree (p - 1) q (T.delStar F) ∧ T.IsBidegree p (q - 1) (T.delBarStar F) := sorry

/-- **[BDeSS11, Proposition 4.1], p. 104**: harmonic `(p, q)`-forms. -/
theorem proposition_4_1 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    ((T.d F = 0 ∧ T.dStar F = 0) ↔
        (T.del F = 0 ∧ T.delBar F = 0 ∧ T.delStar F = 0 ∧ T.delBarStar F = 0)) ∧
      ((T.dTw F = 0 ∧ T.dStarTw F = 0) ↔ (T.d F = 0 ∧ T.dStar F = 0)) ∧
      ((T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0) ↔
        (T.d F = 0 ∧ T.dStar F = 0)) := sorry

/-- **[BDeSS11, Proposition 4.6], p. 109**. -/
theorem proposition_4_6 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.hWedgeContract F = (-(p : ℂ) / 2) • F ∧ T.hWedgeDaggerContract F = ((q : ℂ) / 2) • F ∧
      T.hDotDaggerInflate F = (((n : ℂ) - p) / 2) • F ∧
      T.hDotInflate F = ((-(n : ℂ) + q) / 2) • F := sorry

/-- **[BDeSS11], pp. 108–110**: `∂⌋`, `∂ᶜ⌋`, `∂*⌉`, `∂*ᶜ⌉` and the fermionic Euler operators
`d⌋ = ∂_X ∧⌋`, `d*⌉ = ∂_X •⌉` on `𝓔^{p,q}`. -/
theorem section_4_eigen {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.delContract F = (p : ℂ) • F ∧ T.delBarContract F = (q : ℂ) • F ∧
      T.delStarInflate F = ((n : ℂ) - p) • F ∧ T.delBarStarInflate F = ((n : ℂ) - q) • F ∧
      T.degreeOp F = ((p : ℂ) + q) • F ∧ T.codegreeOp F = (((n + n : ℕ) : ℂ) - (p + q)) • F := sorry

/-- **[BDeSS11, Proposition 5.6], p. 112**: `[L, Λ]F^{p,q} = (n − p − q)F^{p,q}`, and
`H[∑ F^{p,q}] = ∑ (n − p − q)F^{p,q}`. -/
theorem proposition_5_6 {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    (T.lefschetz * T.lambdaOp - T.lambdaOp * T.lefschetz) F = ((n : ℂ) - p - q) • F := sorry

theorem section_5_H_sum {ι : Type*} (s : Finset ι) (p q : ι → ℤ) (F : ι → M)
    (hF : ∀ i, T.IsBidegree (p i) (q i) (F i)) :
    T.hOp (∑ i ∈ s, F i) = ∑ i ∈ s, ((n : ℂ) - p i - q i) • F i := sorry

/-- **[BDeSS11], p. 113**: `∗ : ⋀ʳ → ⋀^{2n−r}`, `∗⁻¹ = (−1)^{r(2n−r)}∗`, `∗² = (−1)^{r(2n−r)}`,
`d*ωʳ = (−1)ʳ ∗d∗⁻¹ωʳ = (−1)^{r(2n+1−r)} ∗d∗ωʳ`. -/
theorem section_6_degree {r : ℕ} (hr : r ≤ n + n) {F : M} (hF : T.degreeOp F = (r : ℂ) • F) :
    T.degreeOp (T.hodge F) = (((n + n : ℕ) : ℂ) - r) • T.hodge F ∧
      (T.hodge (T.hodge F) = ((-1 : ℂ) ^ (r * (n + n - r))) • F ∧
        (T.mainInv * T.hodge) F = ((-1 : ℂ) ^ (r * (n + n - r))) • T.hodge F) ∧
      (T.dStar F = ((-1 : ℂ) ^ r) • T.hodge (T.d ((T.mainInv * T.hodge) F)) ∧
        T.dStar F = ((-1 : ℂ) ^ (r * (n + n + 1 - r))) • T.hodge (T.d (T.hodge F))) := sorry

/-- **[BDeSS11], p. 113**: `∗ : ⋀^{p,q} → ⋀^{n−q,n−p}`, `∗⁻¹ = (−1)^{(p+q)²}∗`, `∗² = (−1)^{(p+q)²}`. -/
theorem section_6_bidegree {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (n - q) (n - p) (T.hodge F) ∧
      T.hodge (T.hodge F) = ((-1 : ℂ) ^ ((p + q) ^ 2)) • F ∧
      (T.mainInv * T.hodge) F = ((-1 : ℂ) ^ ((p + q) ^ 2)) • T.hodge F := sorry

/-- **[BDeSS11], p. 114**: `∗(e_{j₁} ⋯ e_{jᵣ}) = (−1)^{r(r+1)/2} e_M e_{j₁} ⋯ e_{jᵣ}`; on vectors `∗` is
`−e_M`; `∗1 = e_M`, `∗e_M = 1`. -/
theorem section_6_clifford {r : ℕ} {F : M} (hF : T.degreeOp F = (r : ℂ) • F) {v ψ : M}
    (hv : T.degreeOp v = (1 : ℂ) • v) (hψ : T.degreeOp ψ = 0) :
    T.hodge F = ((-1 : ℂ) ^ (r * (r + 1) / 2)) • T.pseudo F ∧ T.hodge v = -T.pseudo v ∧
      T.hodge ψ = T.pseudo ψ ∧ T.hodge (T.pseudo ψ) = ψ := sorry

end Module

/-- **[BDeSS11, Definition 6.1], p. 113**, through [BDS05]: `σ e_{Aᶜ} = (−1)^{#A} e_M e_A^†`, i.e.
`∗e_A = (−1)^{r(r+1)/2} e_M e_A`. -/
theorem definition_6_1 {m : ℕ} (A : Finset (Fin m)) :
    complementSign A • euclideanCliffordMonomial m Aᶜ =
      ((-1 : ℝ) ^ A.card) • (euclideanCliffordMonomial m Finset.univ *
        CliffordAlgebra.reverse (euclideanCliffordMonomial m A)) := sorry

section Pseudoscalar

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **[BDeSS11], p. 114**: `e_M² = (−1)^{m(m+1)/2}`. -/
theorem section_6_pseudoscalar_sq {m : ℕ} (𝔊 : CliffordGens A m) :
    𝔊.pseudoscalar * 𝔊.pseudoscalar = ((-1 : ℂ) ^ (m * (m + 1) / 2)) • (1 : A) := sorry

/-- **[BDeSS11], p. 114**: `e_M` in the Witt basis, `2ⁿ iⁿ (−1)^{n(n−1)/2} 𝔣₁ ∧ 𝔣₁† ∧ ⋯ ∧ 𝔣ₙ ∧ 𝔣ₙ†`. -/
theorem section_6_pseudoscalar_witt {n : ℕ} (𝔊 : CliffordGens A (n + n)) :
    𝔊.pseudoscalar = (List.ofFn fun j => 𝔊.witt j - 𝔊.wittDagger j).prod *
        (List.ofFn fun j => Complex.I • (𝔊.witt j + 𝔊.wittDagger j)).prod ∧
      𝔊.pseudoscalar = (Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
        (List.ofFn fun j => (𝔊.witt j - 𝔊.wittDagger j) * (𝔊.witt j + 𝔊.wittDagger j)).prod ∧
      𝔊.pseudoscalar = (Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
        (List.ofFn fun j => 𝔊.witt j * 𝔊.wittDagger j - 𝔊.wittDagger j * 𝔊.witt j).prod ∧
      𝔊.pseudoscalar = (2 ^ n * Complex.I ^ n * (-1) ^ (n * (n - 1) / 2)) •
        (List.ofFn fun j => CliffordGens.wedgeProd (𝔊.witt j) (𝔊.wittDagger j)).prod := sorry

/-- **[BDeSS11], pp. 114–115**, `m = 4`, `∗v = −e_M v` on vectors: `∗e₁ = −e₂e₃e₄`, `∗e₂ = e₁e₃e₄`,
`∗e₃ = −e₁e₂e₄`, `∗e₄ = e₁e₂e₃`. -/
theorem section_6_example_e (𝔊 : CliffordGens A (2 + 2)) :
    -(𝔊.pseudoscalar * 𝔊.G 0) = -(𝔊.G 1 * 𝔊.G 2 * 𝔊.G 3) ∧
      -(𝔊.pseudoscalar * 𝔊.G 1) = 𝔊.G 0 * 𝔊.G 2 * 𝔊.G 3 ∧
      -(𝔊.pseudoscalar * 𝔊.G 2) = -(𝔊.G 0 * 𝔊.G 1 * 𝔊.G 3) ∧
      -(𝔊.pseudoscalar * 𝔊.G 3) = 𝔊.G 0 * 𝔊.G 1 * 𝔊.G 2 := sorry

/-- **[BDeSS11], p. 115**, `m = 4`, corrected for `∗𝔣₂†` (`section_6_example_printed`):
`∗𝔣₁ = −2𝔣₁ ∧ 𝔣₂ ∧ 𝔣₂†`, `∗𝔣₂ = −2𝔣₁ ∧ 𝔣₁† ∧ 𝔣₂`, `∗𝔣₁† = 2𝔣₁† ∧ 𝔣₂ ∧ 𝔣₂†`, `∗𝔣₂† = 2𝔣₁ ∧ 𝔣₁† ∧ 𝔣₂†`. -/
theorem section_6_example_f (𝔊 : CliffordGens A (2 + 2)) :
    -(𝔊.pseudoscalar * 𝔊.witt 0) =
        (-2 : ℂ) • (𝔊.witt 0 * CliffordGens.wedgeProd (𝔊.witt 1) (𝔊.wittDagger 1)) ∧
      -(𝔊.pseudoscalar * 𝔊.witt 1) =
        (-2 : ℂ) • (CliffordGens.wedgeProd (𝔊.witt 0) (𝔊.wittDagger 0) * 𝔊.witt 1) ∧
      -(𝔊.pseudoscalar * 𝔊.wittDagger 0) =
        (2 : ℂ) • (𝔊.wittDagger 0 * CliffordGens.wedgeProd (𝔊.witt 1) (𝔊.wittDagger 1)) ∧
      -(𝔊.pseudoscalar * 𝔊.wittDagger 1) =
        (2 : ℂ) • (CliffordGens.wedgeProd (𝔊.witt 0) (𝔊.wittDagger 0) * 𝔊.wittDagger 1) := sorry

/-- **[BDeSS11, Proposition 5.1], p. 111**: `[𝔣ₖ, β] = 𝔣ₖ`, `[𝔣ₖ†, β] = −𝔣ₖ†`, `[𝔣ₖ†, βᶜ] = 𝔣ₖ†`,
`[𝔣ₖ, βᶜ] = −𝔣ₖ`. -/
theorem proposition_5_1 {n : ℕ} (𝔊 : CliffordGens A (n + n)) (k : Fin n) :
    (𝔊.witt k * 𝔊.spinElt - 𝔊.spinElt * 𝔊.witt k = 𝔊.witt k ∧
        𝔊.wittDagger k * 𝔊.spinElt - 𝔊.spinElt * 𝔊.wittDagger k = -𝔊.wittDagger k) ∧
      (𝔊.wittDagger k * 𝔊.spinEltC - 𝔊.spinEltC * 𝔊.wittDagger k = 𝔊.wittDagger k ∧
        𝔊.witt k * 𝔊.spinEltC - 𝔊.spinEltC * 𝔊.witt k = -𝔊.witt k) := sorry

/-- **[BDeSS11], p. 111**: `β = n/2 + (i/2)Ω`, `βᶜ = n/2 − (i/2)Ω`, `ω = Ω/(2i) = n/2 − β = βᶜ − n/2
= ∑ 𝔣ⱼ ∧ 𝔣ⱼ†`. -/
theorem section_5_beta {n : ℕ} (𝔊 : CliffordGens A (n + n)) :
    𝔊.spinElt = (n / 2 : ℂ) • (1 : A) + (Complex.I / 2) • 𝔊.fundForm ∧
      𝔊.spinEltC = (n / 2 : ℂ) • (1 : A) - (Complex.I / 2) • 𝔊.fundForm ∧
      ((1 / (2 * Complex.I)) • 𝔊.fundForm = (n / 2 : ℂ) • (1 : A) - 𝔊.spinElt ∧
        (1 / (2 * Complex.I)) • 𝔊.fundForm = 𝔊.spinEltC - (n / 2 : ℂ) • (1 : A)) ∧
      (1 / (2 * Complex.I)) • 𝔊.fundForm =
        ∑ j, CliffordGens.wedgeProd (𝔊.witt j) (𝔊.wittDagger j) := sorry

end Pseudoscalar

section Polynomial

/-- **[BDeSS11], p. 110**, corrected (`section_5_potential_printed`): `Ω = (i/2)∂∂ᶜ|z|²`, and
`Ω ∧ = (i/2)(−2∂_z ∧)(2∂_z† ∧)|z|²`, on a constant `ψ`. -/
theorem section_5_potential {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
    (T : FormCalculus (Module.End ℂ M) (n + n)) {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    ((Complex.I / 2) • (T.del * T.delBar * T.cliffordSystem.hNormSq)) ψ = T.lefschetz ψ ∧
      T.lefschetz ψ = ((Complex.I / 2) • (((-2 : ℂ) • T.hWedge) * ((2 : ℂ) • T.hWedgeDagger) *
        T.cliffordSystem.hNormSq)) ψ := sorry

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **[BDeSS11, Proposition 5.7], p. 113**: `(L, Λ, H)` generate `𝔰𝔩_ℂ(2)`: `(H, Λ, −L)` is an
`𝔰𝔩(2)`-triple on the polynomial forms on `ℂ^{n+1}`. -/
theorem proposition_5_7_sl2 (n : ℕ) :
    IsSl2Triple (polyFormCalculus (n + 1)).hOp (polyFormCalculus (n + 1)).lambdaOp
      (-(polyFormCalculus (n + 1)).lefschetz) := sorry

end Polynomial

/-! ## Errata -/

section Errata

/-- **[BDeSS11], p. 110**, as printed: `Ω ∧ = (i/2)∂∂ᶜU` with `U = ½|z|²`. It fails on the constant
form `1` for `n ≥ 1`: `(i/2)∂∂ᶜU = ½Ω` (`section_5_potential`). -/
theorem section_5_potential_printed (n : ℕ) :
    (polyFormCalculus (n + 1)).lefschetz (formsVacuum (n + 1)) ≠
      ((Complex.I / 2) • ((polyFormCalculus (n + 1)).del * (polyFormCalculus (n + 1)).delBar *
        ((1 / 2 : ℂ) • (polyFormCalculus (n + 1)).cliffordSystem.hNormSq))) (formsVacuum (n + 1)) := sorry

/-- **[BDeSS11], p. 113**, as printed: `d = ∗d*∗` and `d| = ∗d*|∗`. Both fail on the polynomial
forms on `ℂ^{n+1}`: `∗d*∗ = −d`, `∗d*|∗ = −d|` (`section_6_display`), and `d`, `d|` do not vanish. -/
theorem section_6_display_printed (n : ℕ) :
    (polyFormCalculus (n + 1)).d ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).dStar * (polyFormCalculus (n + 1)).hodge ∧
      (polyFormCalculus (n + 1)).dTw ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).dStarTw * (polyFormCalculus (n + 1)).hodge := sorry

/-- **[BDeSS11, Proposition 6.2], p. 114**, as printed, the second halves: `∂_X ∧ = ∗(∂_X •)∗`,
`∂_{X|} ∧ = ∗(∂_{X|} •)∗`, `∂_z ∧ = ∗(∂_z •)∗`, `∂_z† ∧ = ∗(∂_z† •)∗`. Each fails on the polynomial forms
on `ℂ^{n+1}` (`proposition_6_2`: the right-hand sides are the negatives). -/
theorem proposition_6_2_printed (n : ℕ) :
    (polyFormCalculus (n + 1)).d ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).dStar * (polyFormCalculus (n + 1)).hodge ∧
      (polyFormCalculus (n + 1)).dTw ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).dStarTw * (polyFormCalculus (n + 1)).hodge ∧
      (polyFormCalculus (n + 1)).hWedge ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).hDot * (polyFormCalculus (n + 1)).hodge ∧
      (polyFormCalculus (n + 1)).hWedgeDagger ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).hDotDagger * (polyFormCalculus (n + 1)).hodge := sorry

/-- **[BDeSS11, Proposition 6.3], p. 114**, as printed, the second halves: `∂∧ = ∗(∂*ᶜ•)∗`,
`∂ᶜ∧ = ∗(∂*•)∗`. Both fail on the polynomial forms on `ℂ^{n+1}` (`proposition_6_3`). -/
theorem proposition_6_3_printed (n : ℕ) :
    (polyFormCalculus (n + 1)).del ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).delBarStar * (polyFormCalculus (n + 1)).hodge ∧
      (polyFormCalculus (n + 1)).delBar ≠ (polyFormCalculus (n + 1)).hodge *
        (polyFormCalculus (n + 1)).delStar * (polyFormCalculus (n + 1)).hodge := sorry

/-- **[BDeSS11], p. 115**, as printed: `∗𝔣₂† = 2𝔣₁ ∧ 𝔣₂ ∧ 𝔣₂†`, `∗` being `−e_M` on vectors. It fails
in `ℂ₄`: the printed right-hand side is `−∗𝔣₁` (`section_6_example_f`). -/
theorem section_6_example_printed :
    -((complexEucGens (2 + 2)).pseudoscalar * (complexEucGens (2 + 2)).wittDagger 1) ≠
      (2 : ℂ) • ((complexEucGens (2 + 2)).witt 0 * CliffordGens.wedgeProd
        ((complexEucGens (2 + 2)).witt 1) ((complexEucGens (2 + 2)).wittDagger 1)) := sorry

end Errata

end CliffordAnalysis.Comparator.BDeSS11
