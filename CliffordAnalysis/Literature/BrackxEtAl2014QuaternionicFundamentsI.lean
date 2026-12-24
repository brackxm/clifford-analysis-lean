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
# [BDeSELS14]: Fundaments of quaternionic Clifford analysis I: quaternionic structure

F. Brackx, H. De Schepper, D. Eelbode, R. Lávička and V. Souček, "Fundaments of quaternionic
Clifford analysis I: quaternionic structure," the long preprint of 2014-10-31, 41 pp., read in
full; the docstrings cite its pages. (The journal version, *Adv. Appl. Clifford Algebras*, is not
in the corpus.) §1, pp. 1–2: introduction. §2, p. 2: Clifford algebra, (1). §3, pp. 3–11: the
complex structure `I_{4p}` (Definition 1, Propositions 1–3, Remark 1, (2), `Spin_I(4p)`), the
quaternionic structure `(I_{4p}, J_{4p}, K_{4p})` (Definition 1, Remark 2, Propositions 4–6, (3),
(4), `Spin_Q(4p)`, `spin_Q(4p)`). §4, pp. 12–36: the spinor space and its homogeneous parts (5),
the Lie algebras `𝔰𝔩_{2p}(ℂ) ⊃ 𝔰𝔭_{2p}(ℂ) ⊃ 𝔰𝔩_p(ℂ)` (6), the symplectic cells (Lemmas 1–6,
Corollaries 1–2, Propositions 7–9, (9), Theorems 1–2, Remark 3, the examples `p = 1, 2, 3`), the
projections on the cells ((10)–(12), the Casimir operator), the action of the Witt basis
(Lemma 7, Proposition 10, Lemmas 8–11, Proposition 11, Corollary 3) and the alternative proof of
Theorem 1 (Lemmas 12–18). §5, pp. 36–39: Euclidean, Hermitean and quaternionic Dirac operators
((13)–(15), Proposition 12, Definition 2, Propositions 13–14). §6: conclusion.

The modules: `ClassicalAnalysis/Algebra/QuaternionicLinear.lean` (§3, matrices),
`Quaternionic/QuaternionicSpin.lean` (§3, spin groups and bivectors),
`ClassicalAnalysis/Algebra/SymplecticWitt.lean` (`P`, `Q`, `β`, the basis of `𝔰𝔭_{2p}(ℂ)`),
`ClassicalAnalysis/DiracWeyl/SymplecticCells.lean` and `SymplecticCellProjections.lean` (§§4.3–4.5
for an abstract graded `𝔰𝔩(2)`-module with a positive form, `GradedSlTwo`),
`ClassicalAnalysis/Algebra/SymplecticWeylDimension.lean` (Lemma 17),
`Quaternionic/SymplecticSpinorCells.lean` (§4 in the spinor space `symplecticSpinor p`),
`Quaternionic/SymplecticSpinorModules.lean` (the module identifications of Lemmas 12–15),
`ClassicalAnalysis/DiracWeyl/QuaternionicHermitianDirac.lean` and
`Quaternionic/QuaternionicDiracInvariance.lean` (§5).

Where the formal statement departs from the paper:

* coordinates: the paper's `e_{2k−1}`, `e_{2k}` are `e_{xₖ}`, `e_{yₖ}` (`Fin.castAdd`,
  `Fin.natAdd`), and its pairs `(2j − 1, 2j)` of complex (Witt) indices are
  `(Fin.castAdd p j, Fin.natAdd p j)` — a reordering of the basis; the printed matrices act on row
  vectors, the library's maps of vectors are their transposes (commuting is the same condition);
* the Witt basis is taken as the library's, the negative `−𝔣` of the paper's, so `∂_z`, `∂_z†`,
  `∂_z^J`, `∂_z^{†J}` of §5 carry the opposite sign (all printed identities hold with those four
  signs flipped);
* `exp` of a bivector `θ eₐ e_b` (and of sums of commuting ones) is read as the rotor
  `cos θ + sin θ eₐ e_b` (products of rotors): `exp σ_I = s_I`, `exp σ_J = s_J`, `exp σⱼₖ`, …;
* `sp(p)` is `{A ∈ M_p(ℍ) : A + A* = 0}` over all matrices (the printed "`A ∈ GL`" is not used);
  `Sp(p)` is the unitary group of `M_p(ℍ)`; Proposition 5's isomorphism is `φ_{2p} ∘ ψ_p`; the
  argument `det A = det ψ_p(A)` of p. 8 is replaced by the complex symplectic property of `ψ_p(A)`;
* the spinor space `S = ℂ_{4p} I` is read as its Fock model `Λ ℂ^{2p}` (`FockSpace (p + p)`,
  `𝔣ₖ ↦ aₖ`, `𝔣ₖ† ↦ a†ₖ`, `w_A ↔ 𝔣_A† I` up to sign), the Fischer product as the Fock product;
  §4's statements are proved for the abstract `GradedSlTwo` and read in `symplecticSpinor p`;
* Corollary 2's range `k = 0, …, ⌊p/2⌋` is read as `k ≤ p − r` (the cells exist exactly there);
* (10) and (11) are stated with the constant `∏_{i<j} α_s^i` (`= j! p(p − 1) ⋯ (p − j + 1)` for
  `s = 0`, `j! (p − 1) ⋯ (p − j)` for `s = 1`);
* the cited facts of highest weight theory — the theorem of the highest weight and Weyl's
  dimension formula for `𝔰𝔭_{2p}(ℂ)`, the paper's reference [17] (Fulton–Harris) — are the
  explicit hypothesis `SpHighestWeightTheory p` (a highest weight vector in `S` generates an
  irreducible module of Weyl's dimension); Theorems 1–2, (9), Remark 3, Lemmas 17–18 assume it;
  Theorem 1 is proved by the route of §4.6 mirrored (`f†₁f†₃ ⋯ f†_{2r−1} I ∈ S^r_r` generates
  `S^r_r`), so the branching rule (9) is a consequence, not an input;
* likewise the cited fact of highest weight theory for `𝔰𝔩_p(ℂ)` [17] — a highest weight vector
  generates an irreducible module — is the explicit hypothesis `SlHighestWeightTheory p`; the
  irreducibility of `V`, `V̄` (Lemma 13), `ΛᵃV`, `ΛᵇV̄` (Lemma 14) and `ΛᵃV ⊠ ΛᵇV̄` (Lemma 15)
  assumes it, while their generation by the highest weight vectors, the weights and the
  realizations are proved;
* Lemma 12's `S^{2p−r} ≅ Λʳℂ^{2p}` as `𝔰𝔩_{2p}(ℂ)`-modules is the complement map
  `ξ ↦ ξ ⌋ Ω` (`fockHodge`), a linear isomorphism of `S` onto `⋀ʳ ℂ^{2p}` (mathlib's
  `exteriorPower`) carrying the bivectors `𝔣ⱼ𝔣ₖ† = aⱼa†ₖ` to the standard action `a†ⱼaₖ` (`E_{jk}`
  on `Λ¹`), proved without the highest weight theory the paper's proof uses; Lemmas 12–15 are
  also stated as the paper's computations (the dimensions, the membership of the highest weight
  vectors in the homogeneous parts, their weights for the Cartan elements of `𝔰𝔩_{2p}(ℂ)`,
  `𝔰𝔩_p(ℂ)`, Lemma 13 as `S^{2p−1} = V ⊕ V̄`); the `𝔰𝔩_{2p}(ℂ)` Cartan elements of Lemma 12 are
  taken in the Fock order of the Witt vectors;
* `ΛᵃV`, `ΛᵇV̄` are realized as in the paper's proof of Lemma 14, by the `w_A` with only even,
  respectively only odd, labels (`wedgeV`, `wedgeVbar`); `ΛᵃV ⊗ ΛᵇV̄` as their product in `S`, the
  span of the `w_A` with `p − a` even and `p − b` odd labels (`wedgeV_mul_wedgeVbar`), and the
  Cartan product `ΛᵃV ⊠ ΛᵇV̄` as the `𝔰𝔩_p(ℂ)`-module generated by `α` in it; the first display
  of p. 32, `S^{2p−r} ≅ ⊕_{a+b=r} ΛᵃV ⊗ ΛᵇV̄`, is stated as the sum of these products
  (`display_p32`);
* Lemma 14 (i) prints `f†_{2p}f†_{2p−1} ⋯ f†_{2a+2} I`; its proof uses `f†_{2p}f†_{2p−2} ⋯`, which
  is stated; in Lemma 13 the printed `f†₁f†₃ ⋯ f†_{2p} I` of `V` is read as omitting `f†₂`;
* the Remark 3 compact form `𝔰𝔭(p)` acts through the skew-adjoint `g − g†`, `i(g + g†)`, `g` in
  the basis of `𝔰𝔭_{2p}(ℂ)`;
* §5: Proposition 14's `Sp(p)` is realized as the spin elements whose rotations commute with
  `𝕀_{4p}` and `𝕁_{4p}`; functions are smooth.

Errata (checked on the page images): Lemma 7 (ii), p. 27, `[Q², 𝔣ⱼ] = 0 = [P², 𝔣ⱼ†]` is false for
`p ≥ 2` (`lemma_7_ii_printed`; corrected `[Q², 𝔣ₖ] = 2[Q, 𝔣ₖ]Q`); the last odd index
`f†_{2(p−b)+1}` of Lemma 14 (ii), p. 32, carried into Lemmas 15–16, pp. 33–34, is `f†_{2(p−b)−1}`
(`lemma_14_ii_printed`; the proof of Lemma 16 counts `(p − a) + (p − b)` vectors and says "`f†₁` up
to `f†_{2p−2b−1}`"); `γ_p`, p. 3, prints `q₀ + q₁i + q₂j + q₃ik`, `ik = −j`, for `q₃k`
(`display_p3_gamma_printed`).

Not stated: §1 and §6; the `p = 1` examples of pp. 6 and 10–11 (`s_A` and the matrices of
`U(2) ≅ SO_I(4)`, `Sp(1) ≅ SO_Q(4)`); that the bivectors listed on p. 10 span all of `spin_Q(4p)`
(their independence and number `p(2p + 1)` are stated) and that the elements of p. 5 generate
`Spin_I(4p)` (their membership is stated); the explicit bases and conversion tables of
`𝔰𝔭_2(ℂ)`, `𝔰𝔩_2(ℂ)`, `𝔰𝔭_4(ℂ)`, `𝔰𝔩_4(ℂ)` (pp. 13–16), the shape (6) of an `𝔰𝔭_6(ℂ)`-matrix and
the dimension diagram of p. 17; the explicit bases of the cells for `p = 1, 2, 3` (pp. 22–24; the
dimensions are stated); the second display of p. 32, the splitting of `S^{2p−r}` into the Cartan
products `ΛᵃV ⊠ ΛᵇV̄`, `a + b = r − 2j`, by Pieri's formula [17], which no numbered statement
uses (Lemmas 14–16 rest on the highest weight vectors, Theorem 1 on Lemma 17); the operators
`½(1 ± j𝕁_{4p})[∂]` of p. 39, which act by the quaternion `j` on `S`, the setting the paper
itself sets aside.

This file is [BDeSELS14]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Finset Module Matrix

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped Quaternion

namespace CliffordAnalysis.BDeSELS14

/-! ## §2: Clifford algebra -/

/-- **[BDeSELS14, (1)], p. 2**: `eₐ e_b + e_b eₐ = −2δ_{ab}` in `ℝ_{0,m}`. -/
theorem display_1 {m : ℕ} (a b : Fin m) :
    euclideanCliffordGenerator a * euclideanCliffordGenerator b +
      euclideanCliffordGenerator b * euclideanCliffordGenerator a = if a = b then -2 else 0 := by
  split_ifs with h
  · subst h; rw [euclideanCliffordGenerator_sq]; norm_num
  · exact (standardCliffordFrame m).gen_anticommute h

/-! ## §3.1: the complex structure -/

section ComplexStructure

variable {m n : ℕ}

/-- **[BDeSELS14, p. 3]**: `γ_p = α_{2p} ∘ β_p` sends `q = q₀ + q₁i + q₂j + q₃k` to
`(q₀, q₁, q₂, q₃)`. -/
theorem display_p3_gamma {p : ℕ} (q : Fin p → ℍ[ℝ]) (j : Fin p) :
    quaternionToRealVec p q (0, Fin.castAdd p j) = (q j).re ∧
      quaternionToRealVec p q (1, Fin.castAdd p j) = (q j).imI ∧
      quaternionToRealVec p q (0, Fin.natAdd p j) = (q j).imJ ∧
      quaternionToRealVec p q (1, Fin.natAdd p j) = (q j).imK :=
  quaternionToRealVec_apply q j

/-- **[BDeSELS14, p. 3] as printed** fails: `γ_p(q₀ + q₁i + q₂j + q₃ik, …) = (q₀, q₁, q₂, q₃, …)`
cannot hold, `ik = −j`: for `(q₀, q₁, q₂, q₃) = (0, 0, 0, 1)` the quaternion is `−j`, whose last
coordinate is `0`. The intended quaternion is `q₀ + q₁i + q₂j + q₃k`. -/
theorem display_p3_gamma_printed :
    ¬ ∀ q₀ q₁ q₂ q₃ : ℝ, quaternionToRealVec 1 (fun _ => (⟨q₀, q₁, q₂, 0⟩ : ℍ[ℝ]) +
      q₃ • ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ⟨0, 0, 0, 1⟩)) (1, Fin.natAdd 1 0) = q₃ := by
  intro h
  have := (h 0 0 0 1).symm.trans (quaternionToRealVec_apply _ 0).2.2.2
  norm_num [Quaternion.ext_iff] at this

/-- **[BDeSELS14, p. 3]**: the diagram of `φ_{2p}`, `α(z A) = α(z) φ(A)`. -/
theorem display_p3_phi (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealVec m (z ᵥ* A) = complexToRealVec m z ᵥ* complexToRealBlock A :=
  complexToRealVec_vecMul z A

/-- **[BDeSELS14, p. 3]**: the diagram of `φ_{2p} ∘ ψ_p`, `γ_p(q A) = γ_p(q) φ_{2p}(ψ_p(A))`. -/
theorem display_p3_phi_psi {p : ℕ} (q : Fin p → ℍ[ℝ]) (A : Matrix (Fin p) (Fin p) ℍ[ℝ]) :
    quaternionToRealVec p (q ᵥ* A) = quaternionToRealVec p q ᵥ* complexToRealBlock
      (quaternionicToComplex p A) :=
  quaternionToRealVec_vecMul q A

/-- **[BDeSELS14, p. 3]**: `φ_{2p}` is multiplicative and `ψ_p` is injective. -/
theorem display_p3_homomorphisms {p : ℕ} (U V : Matrix (Fin m) (Fin m) ℂ) :
    complexToRealBlock (U * V) = complexToRealBlock U * complexToRealBlock V ∧
      Function.Injective (quaternionicToComplex p) :=
  ⟨complexToRealBlock_mul U V, quaternionicToComplex_injective⟩

/-- **[BDeSELS14, Definition 1], p. 4**: `I_{4p} = φ_{2p}(iE)`, `I_{4p}² = −E`, `I_{4p} ∈ SO(4p)`. -/
theorem definition_1_complex :
    complexToRealBlock (Complex.I • (1 : Matrix (Fin m) (Fin m) ℂ)) = standardComplexStructure m ∧
      standardComplexStructure m * standardComplexStructure m = -1 ∧
      standardComplexStructure m ∈ specialOrthogonalGroup (Fin 2 × Fin m) ℝ :=
  ⟨complexToRealBlock_I_smul_one, standardComplexStructure_mul_self,
    standardComplexStructure_mem_specialOrthogonalGroup⟩

/-- **[BDeSELS14, Proposition 1], p. 4**: a real matrix is complex linear iff
`α⁻¹ ∘ T_B ∘ α` is `ℂ`-linear iff `B` commutes with `I_{4p}`. -/
theorem proposition_1 (B : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    [B ∈ Set.range complexToRealBlock,
      ∀ (c : ℂ) (z : Fin m → ℂ), (complexToRealVec m).symm (complexToRealVec m (c • z) ᵥ* B) =
        c • (complexToRealVec m).symm (complexToRealVec m z ᵥ* B),
      B * standardComplexStructure m = standardComplexStructure m * B].TFAE :=
  complexLinear_tfae B

/-- **[BDeSELS14, Proposition 2], p. 4**: `φ_{2p}(U(2p)) = SO_I(4p)`. -/
theorem proposition_2 :
    complexToRealBlock '' (unitaryGroup (Fin m) ℂ : Set (Matrix (Fin m) (Fin m) ℂ)) =
      {B | ∃ A ∈ specialOrthogonalJ (standardComplexStructure m), A.1 = B} :=
  complexToRealBlock_image_unitaryGroup

/-- **[BDeSELS14, Proposition 3], p. 5**, the matrix half: `φ_{2p}(u(2p)) = so_I(4p)`. -/
theorem proposition_3 :
    complexToRealBlock '' {U : Matrix (Fin m) (Fin m) ℂ | Uᴴ = -U} =
      {B | Bᵀ = -B ∧ B * standardComplexStructure m = standardComplexStructure m * B} :=
  complexToRealBlock_image_skewHermitian

/-- **[BDeSELS14, Proposition 3], p. 5**, the bivector half: `spin_I(4p) ≅ so_I(4p)`, a bivector
commutes with `σ_I` iff its skew map commutes with `I_{4p}`. -/
theorem proposition_3_spin {B : EuclideanCliffordAlgebra (n + n)}
    (hB : B ∈ euclideanGrade (n + n) 2) :
    Commute B (sigmaI n) ↔ bivectorAdRaw (n + n) B * complexI n = complexI n * bivectorAdRaw (n + n) B :=
  commute_sigmaI_iff hB

/-- **[BDeSELS14, Remark 1], p. 6**: `exp(t I_{4p}) = cos t E + sin t I_{4p}`, and
`exp((π/2) I_{4p}) = I_{4p}`. -/
theorem remark_1 (t : ℝ) :
    NormedSpace.exp (t • standardComplexStructure m) =
        Real.cos t • (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) +
          Real.sin t • standardComplexStructure m ∧
      NormedSpace.exp ((Real.pi / 2) • standardComplexStructure m) = standardComplexStructure m :=
  ⟨exp_smul_standardComplexStructure t, exp_pi_div_two_smul_standardComplexStructure⟩

/-- **[BDeSELS14, (2)], p. 5**: `s_I = s₁ ⋯ s_{2p} ∈ Spin(4p)` corresponds to `I_{4p}`:
`s_I X s̄_I = I[X]`. -/
theorem display_2 (v : Fin (n + n) → ℝ) :
    sI n ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧
      sI n * CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) v * star (sI n) =
        CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) (complexI n v) :=
  ⟨sI_mem_spinGroup, sI_mul_ι_mul_star v⟩

/-- **[BDeSELS14, p. 5]**: `exp σ_I = s_I`, and `σ_I` corresponds to `(π/2) I_{4p} = log I_{4p}`. -/
theorem display_p5_sigmaI :
    ((List.finRange n).map fun k => (spinRotor (CliffordGens.castAdd_ne_natAdd k k)
      (Real.pi / 2) : EuclideanCliffordAlgebra (n + n))).prod = sI n ∧
      bivectorAdRaw (n + n) (sigmaI n) = (Real.pi / 2) • complexI n :=
  ⟨prod_spinRotor_eq_sI, bivectorAdRaw_sigmaI⟩

/-- **[BDeSELS14, p. 5]**: `Spin_I(4p)`, the spin elements commuting with `s_I`, is the preimage of
`SO_I(4p)`. -/
theorem display_p5_spinI (s : spinGroup (euclideanQuadraticForm (n + n))) :
    (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ↔
      (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) * LinearMap.toMatrix' (complexI n) =
        LinearMap.toMatrix' (complexI n) * (spinHom s : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) :=
  mem_spinGroupI_iff_commute s

/-- **[BDeSELS14, p. 5]**: `Spin_I(4p) → SO_I(4p)` is onto. -/
theorem display_p5_spinI_onto (A : orthogonalGroup (Fin (n + n)) ℝ)
    (hdet : (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ).det = 1)
    (hA : (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) * LinearMap.toMatrix' (complexI n) =
      LinearMap.toMatrix' (complexI n) * (A : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)) :
    ∃ s : spinGroup (euclideanQuadraticForm (n + n)),
      (s : EuclideanCliffordAlgebra (n + n)) ∈ spinGroupI n ∧ spinHom s = A :=
  exists_spinGroupI_spinHom_eq A hdet hA

/-- **[BDeSELS14, p. 5]**: the generators `sⱼ = exp σⱼ`, `exp σⱼₖ`, `exp σ̃ⱼₖ` (`j ≠ k`) lie in
`Spin_I(4p)`, and the bivectors `σⱼ`, `σⱼₖ`, `σ̃ⱼₖ` in `spin_I(4p)`. -/
theorem display_p5_generators {j k : Fin n} (hjk : j ≠ k) :
    (quarterRotor (Fin.castAdd n j) (Fin.natAdd n j) ∈ spinGroupI n ∧
      spinIGenOne j k ∈ spinGroupI n ∧ spinIGenTwo j k ∈ spinGroupI n) ∧
    Commute (sigmaIOne n j) (sigmaI n) ∧ Commute (sigmaITwo n j k) (sigmaI n) ∧
      Commute (sigmaIThree n j k) (sigmaI n) :=
  ⟨⟨quarterRotor_mem_spinGroupI j, spinIGenOne_mem_spinGroupI hjk, spinIGenTwo_mem_spinGroupI hjk⟩,
    commute_sigmaIOne j, commute_sigmaITwo j k, commute_sigmaIThree hjk⟩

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
        quaternionToRealVec p q ᵥ* ClassicalAnalysis.quaternionicJ p :=
  ⟨quaternionicJ_mem_specialOrthogonalGroup, quaternionicJ_mul_self, quaternionToRealVec_i_smul q,
    quaternionToRealVec_j_smul q⟩

/-- **[BDeSELS14, p. 7]**: neither `I_{4p}` nor `J_{4p}` is quaternionic linear, and `J_{4p}` is
not complex linear (`p ≠ 0`). -/
theorem display_p7_not_linear (hp : p ≠ 0) :
    (¬∃ A, complexToRealBlock (quaternionicToComplex p A) = standardComplexStructure (p + p)) ∧
      (¬∃ A, complexToRealBlock (quaternionicToComplex p A) = ClassicalAnalysis.quaternionicJ p) ∧
      ClassicalAnalysis.quaternionicJ p ∉ Set.range complexToRealBlock :=
  not_quaternionicLinear_standardComplexStructure_quaternionicJ hp

/-- **[BDeSELS14, Definition 1], p. 7**: `I_{4p}` and `J_{4p}` are anticommuting `SO(4p)`-matrices,
a quaternionic structure. -/
theorem definition_1_quaternionic :
    standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p)) ∧
      standardComplexStructure (p + p) ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ ∧
      ClassicalAnalysis.quaternionicJ p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ :=
  ⟨standardComplexStructure_mul_quaternionicJ, standardComplexStructure_mem_specialOrthogonalGroup,
    quaternionicJ_mem_specialOrthogonalGroup⟩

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
    ClassicalAnalysis.quaternionicK p ∈ specialOrthogonalGroup (Fin 2 × Fin (p + p)) ℝ :=
  ⟨quaternionicK_eq, quaternionicK_mul_self, quaternionicK_anticommute,
    quaternionicK_mem_specialOrthogonalGroup⟩

/-- **[BDeSELS14, Remark 2], pp. 7–8**: the scheme `γ_p((−k)q) = γ_p(q) K_{4p}`, `−k = ji`, and
`T_{K_{4p}} = T_{J_{4p}} ∘ T_{I_{4p}}`. -/
theorem remark_2_scheme (q : Fin p → ℍ[ℝ]) (x : Fin 2 × Fin (p + p) → ℝ) :
    quaternionToRealVec p ((⟨0, 0, 0, -1⟩ : ℍ[ℝ]) • q) =
        quaternionToRealVec p q ᵥ* ClassicalAnalysis.quaternionicK p ∧
      x ᵥ* ClassicalAnalysis.quaternionicK p =
        x ᵥ* standardComplexStructure (p + p) ᵥ* ClassicalAnalysis.quaternionicJ p :=
  ⟨quaternionToRealVec_neg_k_smul q, vecMul_quaternionicK x⟩

/-- **[BDeSELS14, Proposition 4], p. 8**: a real matrix is quaternionic linear iff
`γ_p⁻¹ ∘ T_B ∘ γ_p` is left `ℍ`-linear iff `B` commutes with `I_{4p}`, `J_{4p}`, `K_{4p}`. -/
theorem proposition_4 (B : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ) :
    [∃ A, complexToRealBlock (quaternionicToComplex p A) = B,
      ∀ (a : ℍ[ℝ]) (q : Fin p → ℍ[ℝ]),
        (quaternionToRealVec p).symm (quaternionToRealVec p (a • q) ᵥ* B) =
          a • (quaternionToRealVec p).symm (quaternionToRealVec p q ᵥ* B),
      B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B ∧
        B * ClassicalAnalysis.quaternionicJ p = ClassicalAnalysis.quaternionicJ p * B ∧
        B * ClassicalAnalysis.quaternionicK p = ClassicalAnalysis.quaternionicK p * B].TFAE :=
  quaternionicLinear_tfae B

/-- **[BDeSELS14, Proposition 5], p. 8**: `SO_Q(4p)` is a subgroup of `SO_I(4p)` and
`φ_{2p} ∘ ψ_p` maps `Sp(p)` isomorphically onto it. -/
theorem proposition_5 :
    specialOrthogonalQ p ≤ specialOrthogonalJ (standardComplexStructure (p + p)) ∧
      Nonempty (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) ≃* specialOrthogonalQ p) :=
  ⟨specialOrthogonalQ_le, ⟨symplecticEquivSpecialOrthogonalQ p⟩⟩

/-- **[BDeSELS14, p. 8]**: `ψ_p(Sp(p)) = φ_{2p}⁻¹(SO_Q(4p))` and `ψ_p(Sp(p)) ⊆ SU(2p)`. -/
theorem display_p8 {A : Matrix (Fin p) (Fin p) ℍ[ℝ]} (hA : A ∈ unitary (Matrix (Fin p) (Fin p) ℍ[ℝ])) :
    quaternionicToComplex p '' (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) :
        Set (Matrix (Fin p) (Fin p) ℍ[ℝ])) =
      complexToRealBlock ⁻¹' {B | ∃ A ∈ specialOrthogonalQ p, A.1 = B} ∧
    quaternionicToComplex p A ∈ specialUnitaryGroup (Fin (p + p)) ℂ :=
  ⟨quaternionicToComplex_image_unitaryGroup, quaternionicToComplex_mem_specialUnitaryGroup hA⟩

/-- **[BDeSELS14, (3)], p. 9**: `s_J = s̃₁ ⋯ s̃ₚ ∈ Spin(4p)` corresponds to `J_{4p}`:
`s_J X s̄_J = J[X]`. -/
theorem display_3 (v : Fin ((p + p) + (p + p)) → ℝ) :
    sQJ p ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) ∧
      sQJ p * CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p))) v * star (sQJ p) =
        CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p)))
          (quaternionicJMap p v) :=
  ⟨sQJ_mem_spinGroup, sQJ_mul_ι_mul_star v⟩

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
          (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) :=
  mem_spinGroupQ_iff_commute s

/-- **[BDeSELS14, p. 9]**: the rotation of `s ∈ Spin_Q(4p)` commutes with `K_{4p}`. -/
theorem display_p9_spinQ_K {s : spinGroup (euclideanQuadraticForm ((p + p) + (p + p)))}
    (hs : (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p) :
    (spinHom s : Matrix (Fin ((p + p) + (p + p))) (Fin ((p + p) + (p + p))) ℝ) *
        LinearMap.toMatrix' (quaternionicKMap p) =
      LinearMap.toMatrix' (quaternionicKMap p) *
        (spinHom s : Matrix _ (Fin ((p + p) + (p + p))) ℝ) :=
  spinHom_commute_quaternionicK_of_mem_spinGroupQ hs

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
      (s : EuclideanCliffordAlgebra ((p + p) + (p + p))) ∈ spinGroupQ p ∧ spinHom s = A :=
  exists_spinGroupQ_spinHom_eq A hdet hI hJ

/-- **[BDeSELS14, (4)], p. 9**: `ψ_p(A)ᵀ Ω + Ω ψ_p(A) = 0` for `A ∈ sp(p)`. -/
theorem display_4 {A : Matrix (Fin p) (Fin p) ℍ[ℝ]} (hA : A + star A = 0) :
    (quaternionicToComplex p A)ᵀ * quaternionicOmega ℂ p +
      quaternionicOmega ℂ p * quaternionicToComplex p A = 0 :=
  quaternionicToComplex_transpose_mul_omega_add hA

/-- **[BDeSELS14, Proposition 6], p. 9**: `ψ_p(sp(p)) = sp_{2p}(ℂ) ∩ u(2p)`. -/
theorem proposition_6 :
    quaternionicToComplex p '' {A | A + star A = 0} =
      {U | Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0 ∧ Uᴴ = -U} :=
  quaternionicToComplex_image_sp

/-- **[BDeSELS14, p. 9]**: `sp_{2p}(ℂ) = (sp_{2p}(ℂ) ∩ u(2p)) ⊕ i (sp_{2p}(ℂ) ∩ u(2p))`. -/
theorem display_p9_decomposition {U : Matrix (Fin (p + p)) (Fin (p + p)) ℂ}
    (hU : Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0) :
    ∃! V : Matrix (Fin (p + p)) (Fin (p + p)) ℂ × Matrix (Fin (p + p)) (Fin (p + p)) ℂ,
      (V.1ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * V.1 = 0 ∧ V.1ᴴ = -V.1) ∧
        (V.2ᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * V.2 = 0 ∧ V.2ᴴ = -V.2) ∧
        U = V.1 + Complex.I • V.2 :=
  complexSymplecticLie_decomposition hU

/-- **[BDeSELS14, p. 10]**: `φ_{2p}(ψ_p(sp(p))) = so_Q(4p)`. -/
theorem display_p10_soQ :
    (fun A => complexToRealBlock (quaternionicToComplex p A)) '' {A | A + star A = 0} =
      {B | Bᵀ = -B ∧ B * standardComplexStructure (p + p) = standardComplexStructure (p + p) * B ∧
        B * ClassicalAnalysis.quaternionicJ p = ClassicalAnalysis.quaternionicJ p * B} :=
  complexToRealBlock_quaternionicToComplex_image_sp

/-- **[BDeSELS14, p. 10]**: `exp σ_J = s_J`, and `σ_J` corresponds to `(π/2) J_{4p}`. -/
theorem display_p10_sigmaJ :
    bivectorAdRaw ((p + p) + (p + p)) (sigmaQJ p) = (Real.pi / 2) • quaternionicJMap p :=
  bivectorAdRaw_sigmaQJ

/-- **[BDeSELS14, p. 10]**: `spin_Q(4p) ≅ so_Q(4p)`: a bivector commutes with `σ_I` and `σ_J` iff
its skew map commutes with `I_{4p}` and `J_{4p}`. -/
theorem display_p10_spinQ {B : EuclideanCliffordAlgebra ((p + p) + (p + p))}
    (hB : B ∈ euclideanGrade ((p + p) + (p + p)) 2) :
    Commute B (sigmaI (p + p)) ∧ Commute B (sigmaQJ p) ↔
      bivectorAdRaw _ B * complexI (p + p) = complexI (p + p) * bivectorAdRaw _ B ∧
        bivectorAdRaw _ B * quaternionicJMap p =
          quaternionicJMap p * bivectorAdRaw _ B :=
  commute_sigmaI_sigmaQJ_iff hB

/-- **[BDeSELS14, p. 10]**: the listed basis of `spin_Q(4p)` lies in `spin_Q(4p)`, is linearly
independent and spans a space of dimension `p(2p + 1)`. -/
theorem display_p10_basis (i : QuatBivectorIndex p) :
    (Commute (quatBivector i) (sigmaI (p + p)) ∧ Commute (quatBivector i) (sigmaQJ p)) ∧
      LinearIndependent ℝ (quatBivector (p := p)) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (quatBivector (p := p)))) = p * (2 * p + 1) :=
  ⟨commute_quatBivector i, linearIndependent_quatBivector, finrank_span_quatBivector⟩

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
      finrank ℂ ((𝕊).S r) = (2 * p).choose r :=
  ⟨symplecticSpinor_S_eq_span r, finrank_symplecticSpinor_S r⟩

/-- **[BDeSELS14, p. 16]**: the Cartan elements `H_j^{sympl}` of `𝔰𝔭_{2p}(ℂ)` act on `f†_A I` by
`[2j − 1 ∈ A] − [2j ∈ A]`. -/
theorem display_p16_cartan (j : Fin p) (A : Finset (Fin (p + p))) :
    (𝔚).spCartan j (fockBasis (p + p) A) =
      ((if Fin.castAdd p j ∈ A then 1 else 0) - (if Fin.natAdd p j ∈ A then 1 else 0) : ℂ) •
        fockBasis (p + p) A :=
  spCartan_fockBasis j A

/-- **[BDeSELS14, Lemma 1], p. 18**: `[P, Q] = p − β`, `[P, β] = 2P`, `[Q, β] = −2Q`. -/
theorem lemma_1 :
    (𝔚).sympP * (𝔚).sympQ - (𝔚).sympQ * (𝔚).sympP = (p : ℂ) • 1 - (𝔚).spinEuler ∧
      (𝔚).sympP * (𝔚).spinEuler - (𝔚).spinEuler * (𝔚).sympP = (2 : ℂ) • (𝔚).sympP ∧
      (𝔚).sympQ * (𝔚).spinEuler - (𝔚).spinEuler * (𝔚).sympQ = (-2 : ℂ) • (𝔚).sympQ :=
  ⟨(𝔚).sympP_comm_sympQ, (𝔚).sympP_comm_spinEuler, (𝔚).sympQ_comm_spinEuler⟩

/-- **[BDeSELS14, Lemma 2], p. 18**: `P` and `Q` (and `β`) commute with `𝔰𝔭_{2p}(ℂ)`. -/
theorem lemma_2 {x : Module.End ℂ (FockSpace (p + p))} (hx : x ∈ (𝔚).spGens) :
    (𝔚).sympP * x = x * (𝔚).sympP ∧ (𝔚).sympQ * x = x * (𝔚).sympQ ∧
      (𝔚).spinEuler * x = x * (𝔚).spinEuler :=
  ⟨(𝔚).sympP_commute_spGen hx, (𝔚).sympQ_commute_spGen hx, (𝔚).spinEuler_commute_spGen hx⟩

/-- **[BDeSELS14, Lemma 3], p. 18**: `ker P ∩ Sʳ = 0` for `r > p`, `ker Q ∩ Sʳ = 0` for `r < p`,
`ker P ∩ Sᵖ = ker Q ∩ Sᵖ`. -/
theorem lemma_3 {r : ℕ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).S r) :
    (p < r → (𝕊).P x = 0 → x = 0) ∧ (r < p → (𝕊).Q x = 0 → x = 0) ∧
      LinearMap.ker (𝕊).P ⊓ (𝕊).S p = LinearMap.ker (𝕊).Q ⊓ (𝕊).S p :=
  ⟨fun hr => (𝕊).eq_zero_of_P_eq_zero hr hx, fun hr => (𝕊).eq_zero_of_Q_eq_zero hr hx,
    (𝕊).ker_P_inf_S_p⟩

/-- **[BDeSELS14, p. 18]**: the two definitions of the cells agree,
`Pᵏ(ker Q ∩ S^{2p−s}) = Q^{p−s−k}(ker P ∩ Sˢ)`. -/
theorem display_p18_cells {s k : ℕ} (hs : s ≤ p) (hk : k ≤ p - s) :
    (𝕊).swap.cell s k = (𝕊).cell s (p - s - k) :=
  (𝕊).swap_cell hs hk

/-- **[BDeSELS14, Lemma 4], p. 18**: `ker P = ⊕_{r ≤ p} S^r_r`, `ker Q = ⊕_{r ≤ p} S^{2p−r}_r`. -/
theorem lemma_4 :
    LinearMap.ker (𝕊).P = ⨆ s : Fin (p + 1), (𝕊).cell s 0 ∧
      LinearMap.ker (𝕊).Q = ⨆ s : Fin (p + 1), (𝕊).cell s (p - s) :=
  ⟨(𝕊).ker_P_eq, (𝕊).ker_Q_eq⟩

/-- **[BDeSELS14, Lemma 5 (i)], pp. 18–19**: for `s + k < p`, `Q : S^{s+2k}_s → S^{s+2k+2}_s` is an
isomorphism with inverse `(α_s^k)⁻¹ P`, `α_s^k = (k + 1)(p − s − k) = α_s^{p−s−k−1}`. -/
theorem lemma_5_i {s k : ℕ} (h : s + k < p) :
    ((𝕊).cell s k).map (𝕊).Q = (𝕊).cell s (k + 1) ∧
      (∀ x ∈ (𝕊).cell s k, ((𝕊).alpha s k)⁻¹ • (𝕊).P ((𝕊).Q x) = x) ∧
      (∀ x ∈ (𝕊).cell s (k + 1), (𝕊).Q (((𝕊).alpha s k)⁻¹ • (𝕊).P x) = x) ∧
      (𝕊).alpha s k = (𝕊).alpha s (p - s - k - 1) :=
  ⟨((𝕊).lemma_5_Q h).1, ((𝕊).lemma_5_Q h).2.1, ((𝕊).lemma_5_Q h).2.2, (𝕊).alpha_symm h⟩

/-- **[BDeSELS14, Lemma 5 (ii)], pp. 18–19**: for `s + k < p`, `P` maps the mirrored cell
`S^{2p−s−2k}_s = Pᵏ(ker Q ∩ S^{2p−s})` isomorphically onto `S^{2p−s−2k−2}_s` with inverse
`(α_s^k)⁻¹ Q`. -/
theorem lemma_5_ii {s k : ℕ} (h : s + k < p) :
    ((𝕊).swap.cell s k).map (𝕊).P = (𝕊).swap.cell s (k + 1) ∧
      (∀ x ∈ (𝕊).swap.cell s k, ((𝕊).alpha s k)⁻¹ • (𝕊).Q ((𝕊).P x) = x) ∧
      ∀ x ∈ (𝕊).swap.cell s (k + 1), (𝕊).P (((𝕊).alpha s k)⁻¹ • (𝕊).Q x) = x :=
  (𝕊).swap.lemma_5_Q h

/-- **[BDeSELS14, Corollary 1], p. 19**: `PQ = α_s^k` on `S^{s+2k}_s` and on the mirrored
`S^{2p−s−2k−2}_s`, `QP = α_s^k` on `S^{s+2k+2}_s` and on `S^{2p−s−2k}_s`. -/
theorem corollary_1 {s k : ℕ} :
    (∀ x ∈ (𝕊).cell s k, (𝕊).P ((𝕊).Q x) = (𝕊).alpha s k • x) ∧
      (∀ x ∈ (𝕊).swap.cell s (k + 1), (𝕊).P ((𝕊).Q x) = (𝕊).alpha s k • x) ∧
      (∀ x ∈ (𝕊).cell s (k + 1), (𝕊).Q ((𝕊).P x) = (𝕊).alpha s k • x) ∧
      ∀ x ∈ (𝕊).swap.cell s k, (𝕊).Q ((𝕊).P x) = (𝕊).alpha s k • x :=
  ⟨fun _ hx => (𝕊).P_Q_of_mem_cell hx, fun _ hx => (𝕊).swap.Q_P_of_mem_cell hx,
    fun _ hx => (𝕊).Q_P_of_mem_cell hx, fun _ hx => (𝕊).swap.P_Q_of_mem_cell hx⟩

/-- **[BDeSELS14, Lemma 6], p. 20**: `P` and `Q` are adjoint for the Fischer product,
`⟨Pλ, μ⟩ = ⟨λ, Qμ⟩`. -/
theorem lemma_6 (x y : FockSpace (p + p)) : (𝕊).form ((𝕊).P x) y = (𝕊).form x ((𝕊).Q y) :=
  (𝕊).form_P x y

/-- **[BDeSELS14, Proposition 7], p. 20**: `Sʳ = S^r_r ⊕ Q Sʳ⁻²` orthogonally, `r ≤ p`. -/
theorem proposition_7 {r : ℕ} (hr : r ≤ p) :
    LinearMap.ker (𝕊).P ⊓ (𝕊).S r ⊔ ((𝕊).S ((r : ℂ) - 2)).map (𝕊).Q = (𝕊).S r ∧
      LinearMap.ker (𝕊).P ⊓ (𝕊).S r ⊓ ((𝕊).S ((r : ℂ) - 2)).map (𝕊).Q = ⊥ ∧
      (∀ x ∈ (𝕊).S r, (∀ y ∈ ((𝕊).S ((r : ℂ) - 2)).map (𝕊).Q, (𝕊).form y x = 0) ↔ (𝕊).P x = 0) :=
  (𝕊).proposition_7 (by simpa using Nat.le_succ_of_le hr)

/-- **[BDeSELS14, Proposition 8], p. 20**: `S^{2p−r} = S^{2p−r}_r ⊕ P S^{2p−r+2}` orthogonally,
`r ≤ p`; here `(𝕊).swap.S c = S^{2p−c}` (`GradedSlTwo.swap_S`). -/
theorem proposition_8 {r : ℕ} (hr : r ≤ p) :
    LinearMap.ker (𝕊).Q ⊓ (𝕊).swap.S r ⊔ ((𝕊).swap.S ((r : ℂ) - 2)).map (𝕊).P = (𝕊).swap.S r ∧
      LinearMap.ker (𝕊).Q ⊓ (𝕊).swap.S r ⊓ ((𝕊).swap.S ((r : ℂ) - 2)).map (𝕊).P = ⊥ ∧
      (∀ x ∈ (𝕊).swap.S r, (∀ y ∈ ((𝕊).swap.S ((r : ℂ) - 2)).map (𝕊).P, (𝕊).form y x = 0) ↔
        (𝕊).Q x = 0) :=
  (𝕊).swap.proposition_7 (by simpa using Nat.le_succ_of_le hr)

/-- **[BDeSELS14, Proposition 9], p. 20**: every `Sʳ` is the direct sum of its cells. -/
theorem proposition_9 (r : ℕ) :
    (𝕊).S r = (𝕊).degCells r ∧ iSupIndep fun sk : ℕ × ℕ => (𝕊).cell sk.1 sk.2 :=
  ⟨(𝕊).S_eq_degCells r, (𝕊).iSupIndep_cell⟩

/-- **[BDeSELS14, Corollary 2], p. 20**: for `s + k ≤ p`, `dim S^{s+2k}_s = C(2p, s) − C(2p, s − 2)`
and `dim S^{2p−s−2k}_s = dim S^{s+2k}_s`. -/
theorem corollary_2 {s k : ℕ} (h : s + k ≤ p) :
    finrank ℂ ((𝕊).cell s k) = (2 * p).choose s - (if 2 ≤ s then (2 * p).choose (s - 2) else 0) ∧
      finrank ℂ ((𝕊).cell s (p - s - k)) = finrank ℂ ((𝕊).cell s k) :=
  ⟨finrank_symplecticSpinor_cell h, (𝕊).finrank_cell_symm h⟩

/-- **[BDeSELS14, Theorem 1] and (9), p. 21**, given the theorem of the highest weight and Weyl's
dimension formula: for `r ≤ p`, `Sʳ = Sʳ_r ⊕ Sʳ_{r−2} ⊕ ⋯` is an `𝔰𝔭_{2p}(ℂ)`-irreducible
decomposition, `Sʳ_{r−2j} ≅ (1^{r−2j})_s` with highest weight vector `Qʲ f†₁f†₃ ⋯ I`. -/
theorem theorem_1 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) j) ∧
      ((𝕊).Q ^ j) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) j ∧
      IsSpHighestWeight p (((𝕊).Q ^ j) (spinorVec p (r - 2 * j))) (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S r = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) j ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) j :=
  CliffordAnalysis.theorem_1 H hr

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
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) (p - r + j) :=
  CliffordAnalysis.theorem_2 H hr

/-- **[BDeSELS14, Remark 3], p. 21**, given the hypothesis: the cells are irreducible modules for
the compact real form `𝔰𝔭(p) ≅ 𝔰𝔭_{2p}(ℂ) ∩ 𝔲(2p)`. -/
theorem remark_3 (H : SpHighestWeightTheory p) {s k : ℕ} (h : s + k ≤ p) :
    (𝕊).cell s k ≠ ⊥ ∧ IsSpCompactInvariant p ((𝕊).cell s k) ∧
      ∀ U' ≤ (𝕊).cell s k, IsSpCompactInvariant p U' → U' = ⊥ ∨ U' = (𝕊).cell s k :=
  CliffordAnalysis.remark_3 H h

/-- **[BDeSELS14, Examples p = 1, 2], pp. 22–23**: the dimensions of the cells. -/
theorem examples_p_one_two :
    (finrank ℂ ((symplecticSpinor 1).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 1).cell 1 0) = 2 ∧
      finrank ℂ ((symplecticSpinor 1).cell 0 1) = 1) ∧
    (finrank ℂ ((symplecticSpinor 2).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 2).cell 0 1) = 1 ∧
      finrank ℂ ((symplecticSpinor 2).cell 0 2) = 1 ∧
      finrank ℂ ((symplecticSpinor 2).cell 1 0) = 4 ∧
      finrank ℂ ((symplecticSpinor 2).cell 1 1) = 4 ∧
      finrank ℂ ((symplecticSpinor 2).cell 2 0) = 5) :=
  ⟨finrank_cell_p_one, finrank_cell_p_two⟩

/-- **[BDeSELS14, Example p = 3], p. 23**: `dim S⁰₀ = dim S²₀ = dim S⁴₀ = dim S⁶₀ = 1`,
`dim S¹₁ = dim S³₁ = dim S⁵₁ = 6`, `dim S²₂ = dim S⁴₂ = 14`, `dim S³₃ = 14`. -/
theorem example_p_three :
    (finrank ℂ ((symplecticSpinor 3).cell 0 0) = 1 ∧ finrank ℂ ((symplecticSpinor 3).cell 0 1) = 1 ∧
      finrank ℂ ((symplecticSpinor 3).cell 0 2) = 1 ∧ finrank ℂ ((symplecticSpinor 3).cell 0 3) = 1) ∧
    (finrank ℂ ((symplecticSpinor 3).cell 1 0) = 6 ∧ finrank ℂ ((symplecticSpinor 3).cell 1 1) = 6 ∧
      finrank ℂ ((symplecticSpinor 3).cell 1 2) = 6) ∧
    (finrank ℂ ((symplecticSpinor 3).cell 2 0) = 14 ∧
      finrank ℂ ((symplecticSpinor 3).cell 2 1) = 14) ∧
    finrank ℂ ((symplecticSpinor 3).cell 3 0) = 14 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;>
    rw [finrank_symplecticSpinor_cell (by norm_num)] <;> decide

/-! ### §4.4: projections on the cells -/

/-- **[BDeSELS14, (10), (11)], p. 25**: `QʲPʲ = ∏_{i<j} α_s^i` on `S^{s+2j}_s` and `= 0` on the cells
`S^{s'+2k}_{s'}` with `k < j`; so `(∏_{i<j} α_s^i)⁻¹ QʲPʲ` is the projection of `S^{s+2j}` on
`S^{s+2j}_s` for `s = 0, 1` (the only cells of that degree with `k ≥ j` being `S^{s+2j}_s`). -/
theorem display_10_11 {s j s' k : ℕ} (hk : k < j) {x y : FockSpace (p + p)}
    (hx : x ∈ (𝕊).cell s j) (hy : y ∈ (𝕊).cell s' k) :
    ((𝕊).Q ^ j) (((𝕊).P ^ j) x) = (∏ i ∈ range j, (𝕊).alpha s i) • x ∧
      ((𝕊).Q ^ j) (((𝕊).P ^ j) y) = 0 :=
  ⟨(𝕊).Q_pow_P_pow_of_mem_cell hx, (𝕊).Q_pow_P_pow_eq_zero hk hy⟩

/-- **[BDeSELS14, p. 25]**: the Casimir operator `C = QP + ¼H(H + 2)`, `H = p − β`, is
`c_s = ¼(p − s)(p + 2 − s)` on every cell `S^{s+2k}_s`. -/
theorem display_p25_casimir {s k : ℕ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell s k) :
    (𝕊).casimir x = (𝕊).casimirValue s • x :=
  (𝕊).casimir_apply_of_mem_cell hx

/-- **[BDeSELS14, (12)], p. 26**: on `Sʳ`, `r ≤ p`, the product `∏_{t ≠ s} (C − c_t)/(c_s − c_t)` over
the rows `t = r − 2i` is the projection on `Sʳ_s`. -/
theorem display_12 {r s t k : ℕ} (hr : r ≤ p) (hs : s ∈ GradedSlTwo.degRows r) (htk : t + 2 * k = r)
    {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell t k) :
    (𝕊).lagrange (GradedSlTwo.degRows r) s x = if t = s then x else 0 :=
  (𝕊).lagrange_degRows hr hs htk hx

/-! ### §4.5: the Witt basis on the cells -/

/-- **[BDeSELS14, Lemma 7 (i)], p. 27**: `[P, 𝔣ⱼ] = 0 = [Q, 𝔣ⱼ†]`. -/
theorem lemma_7_i (k : Fin (p + p)) :
    (𝔚).sympP * (𝔚).f k = (𝔚).f k * (𝔚).sympP ∧ (𝔚).sympQ * (𝔚).fp k = (𝔚).fp k * (𝔚).sympQ :=
  ⟨(𝔚).sympP_commute_f k, (𝔚).sympQ_commute_fp k⟩

/-- **[BDeSELS14, Lemma 7 (ii)], p. 27, corrected**: `[Q², 𝔣ⱼ] = 2[Q, 𝔣ⱼ]Q` and
`[P², 𝔣ⱼ†] = 2[P, 𝔣ⱼ†]P`, which vanish on `ker Q`, resp. `ker P`. -/
theorem lemma_7_ii (k : Fin (p + p)) :
    (𝔚).sympQ * (𝔚).sympQ * (𝔚).f k - (𝔚).f k * ((𝔚).sympQ * (𝔚).sympQ) =
        (2 : ℂ) • ((𝔚).sympQComm k * (𝔚).sympQ) ∧
      (𝔚).sympP * (𝔚).sympP * (𝔚).fp k - (𝔚).fp k * ((𝔚).sympP * (𝔚).sympP) =
        (2 : ℂ) • ((𝔚).sympPComm k * (𝔚).sympP) :=
  ⟨(𝔚).sympQ_sq_comm_f k, (𝔚).sympP_sq_comm_fp k⟩

/-- **[BDeSELS14, Lemma 7 (ii)], p. 27, as printed** fails for `p ≥ 2`: `[Q², 𝔣₁] ≠ 0`. -/
theorem lemma_7_ii_printed (hp : 2 ≤ p) :
    (𝔚).sympQ * (𝔚).sympQ * (𝔚).f (Fin.castAdd p ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hp⟩) -
      (𝔚).f (Fin.castAdd p ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two hp⟩) * ((𝔚).sympQ * (𝔚).sympQ) ≠ 0 :=
  CliffordAnalysis.lemma_7_ii_printed hp

/-- **[BDeSELS14, Proposition 10], p. 27**: `𝔣ⱼ† : S^{s+2k}_s → S^{s+2k+1}_{s−1} ⊕ S^{s+2k+1}_{s+1}`
and `𝔣ⱼ : S^{s+2k}_s → S^{s+2k−1}_{s−1} ⊕ S^{s+2k−1}_{s+1}`. -/
theorem proposition_10 (j : Fin (p + p)) {s k : ℕ} {x : FockSpace (p + p)}
    (hx : x ∈ (𝕊).cell s k) :
    (∃ u v, u ∈ (𝕊).cell (s - 1) (k + 1) ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) k ∧
      fockCreate j x = u + v) ∧
    ∃ u v, u ∈ (𝕊).cell (s - 1) k ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) (k - 1) ∧
      (k = 0 → v = 0) ∧ fockAnnihilate j x = u + v :=
  ⟨fockCreate_mem_cells j hx, fockAnnihilate_mem_cells j hx⟩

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
        (𝕊).lowPart (fockAnnihilate j) * (𝕊).highPart (fockAnnihilate j) = 0) :=
  ⟨parts_anticomm (shiftsRows_fockAnnihilate j) (shiftsRows_fockAnnihilate k)
      (by rw [zero_smul]; exact fockAnnihilate_anticomm j k),
    parts_sq (shiftsRows_fockAnnihilate j) ((𝔚).f_mul_f_self j)⟩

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
        (𝕊).lowPart (fockCreate j) * (𝕊).highPart (fockCreate j) = 0) :=
  ⟨parts_anticomm (shiftsRows_fockCreate j) (shiftsRows_fockCreate k)
      (by rw [zero_smul]; exact fockCreate_anticomm j k),
    parts_sq (shiftsRows_fockCreate j) ((𝔚).fp_mul_fp_self j)⟩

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
          (if j = k then (1 : ℂ) else 0) • 1 :=
  parts_anticomm (shiftsRows_fockAnnihilate j) (shiftsRows_fockCreate k)
    (by rw [fockAnnihilate_create_add]; split_ifs <;> simp)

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
        ((𝕊).Q ^ k) (((𝕊).P ^ k) (fockAnnihilate j x)) ∈ (𝕊).cell (s + 1) (k - 1)) :=
  ⟨fockCreate_component j hs hsk hx, fockAnnihilate_component j hs hsk hx⟩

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
        ((𝕊).P ^ (k + 1)) (((𝕊).Q ^ (k + 1)) (fockAnnihilate j x)) ∈ (𝕊).swap.cell (s + 1) k) :=
  ⟨fockCreate_component_swap j hs hsk hx, fockAnnihilate_component_swap j hs hsk hx⟩

/-! ### §4.6: the alternative proof of Theorem 1 -/

/-- **[BDeSELS14, Lemma 12], p. 30**: for `r < 2p`, `dim S^{2p−r} = C(2p, r) = dim Λʳℂ^{2p}`, and
`f†_{r+1} ⋯ f†_{2p} I ∈ S^{2p−r}` has the `𝔰𝔩_{2p}(ℂ)`-weight `(1ʳ, 0^{2p−1−r})`. -/
theorem lemma_12 {r : ℕ} (hr : r < p + p) :
    finrank ℂ ((𝕊).S ((2 * p - r : ℕ))) = (2 * p).choose r ∧
      fockBasis (p + p) (topSet (p + p) r) ∈ (𝕊).S ((2 * p - r : ℕ)) ∧
      ∀ j : Fin (p + p), fockSlCartan j (fockBasis (p + p) (topSet (p + p) r)) =
        (if j.val < r then 1 else 0 : ℂ) • fockBasis (p + p) (topSet (p + p) r) :=
  CliffordAnalysis.lemma_12 hr

/-- **[BDeSELS14, Lemma 12], p. 30**: `S^{2p−r} ≅ Λʳℂ^{2p}` as `𝔰𝔩_{2p}(ℂ)`-modules, `r ≤ 2p`:
the complement map `ξ ↦ ξ ⌋ Ω` is a linear isomorphism of `S` carrying `S^{2p−r}` onto `⋀ʳ ℂ^{2p}`
and the bivectors `𝔣ⱼ𝔣ₖ† = aⱼa†ₖ` (all `j`, `k`) to the standard action `a†ⱼaₖ`. -/
theorem lemma_12_module {r : ℕ} (hr : r ≤ 2 * p) :
    ∃ e : FockSpace (p + p) ≃ₗ[ℂ] FockSpace (p + p),
      ((𝕊).S ((2 * p - r : ℕ))).map e.toLinearMap = ⋀[ℂ]^r (Fin (p + p) → ℂ) ∧
      ∀ (j k : Fin (p + p)) (ξ : FockSpace (p + p)),
        e ((fockAnnihilate j * fockCreate k) ξ) = (fockCreate j * fockAnnihilate k) (e ξ) :=
  ⟨fockHodge _, map_fockHodge_S hr, fockHodge_annihilate_mul_create⟩

/-- **[BDeSELS14, Lemma 13], p. 31**: `ℂ^{2p} ≅ S^{2p−1} = V ⊕ V̄`, with highest weight vectors of
`𝔰𝔩_p(ℂ)`-weights `(1, 0, …, 0)` (`f†₂` omitted) and `(1, …, 1)` (`f†_{2p−1}` omitted). -/
theorem lemma_13 (hp : 1 < p) (j : Fin p) :
    ((𝕊).S ((2 * p - 1 : ℕ)) = wittV p ⊔ wittVbar p ∧ Disjoint (wittV p) (wittVbar p)) ∧
    slPCartan j (fockBasis (p + p) (univ.erase (Fin.natAdd p ⟨0, Nat.zero_lt_of_lt hp⟩))) =
      (if j.val = 0 then 1 else 0 : ℂ) • fockBasis (p + p) (univ.erase (Fin.natAdd p ⟨0, Nat.zero_lt_of_lt hp⟩)) ∧
    slPCartan j (fockBasis (p + p) (univ.erase (Fin.castAdd p ⟨p - 1, Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos⟩))) =
      (if j.val < p - 1 then 1 else 0 : ℂ) •
        fockBasis (p + p) (univ.erase (Fin.castAdd p ⟨p - 1, Nat.sub_lt (Nat.zero_lt_of_lt hp) Nat.one_pos⟩)) :=
  ⟨CliffordAnalysis.lemma_13 (by omega), lemma_13_V hp j, lemma_13_Vbar (by omega) j⟩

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
        (fun j => if j.val < p - 1 then 1 else 0)) :=
  ⟨⟨wittV_isSlIrreducible H hp, wittV_eq_slSpan (by omega), wittV_isSlHighestWeight hp⟩,
    ⟨wittVbar_isSlIrreducible H (by omega), wittVbar_eq_slSpan (by omega),
      wittVbar_isSlHighestWeight (by omega)⟩⟩

/-- **[BDeSELS14, p. 32]**, after Lemma 13: `S^{2p−r} ≅ Λʳℂ^{2p} = ⊕_{a+b=r} ΛᵃV ⊗ ΛᵇV̄`,
`r ≤ 2p`: `S^{2p−r}` is the sum of the products `ΛᵃV · ΛᵇV̄`, `a, b ≤ p`, `a + b = r`, the
realization of `ΛᵃV ⊗ ΛᵇV̄` as the span of the `w_A` with `p − a` even and `p − b` odd labels. -/
theorem display_p32 {r : ℕ} (hr : r ≤ 2 * p) :
    (𝕊).S ((2 * p - r : ℕ)) = ⨆ (a : Fin (p + 1)) (b : Fin (p + 1)) (_ : a.val + b.val = r),
        wedgeV p a * wedgeVbar p b ∧
      ∀ a b, wedgeV p a * wedgeVbar p b = fockSpan (bidegFamily p (p - a) (p - b)) :=
  ⟨S_eq_iSup_wedgeV_mul_wedgeVbar hr, wedgeV_mul_wedgeVbar⟩

/-- **[BDeSELS14, Lemma 14], p. 32**: `f†_{2p}f†_{2p−2} ⋯ f†_{2a+2} I` has the `𝔰𝔩_p`-weight
`(1ᵃ, 0^{p−a−1})`, `a < p`, and `f†₁f†₃ ⋯ f†_{2(p−b)−1} I` the weight `(1^{p−b}, 0^{b−1})`,
`1 ≤ b ≤ p`. -/
theorem lemma_14 (j : Fin p) {a b : ℕ} (ha : a < p) (hb : 1 ≤ b) (hbp : b ≤ p) :
    slPCartan j (fockBasis (p + p) (evenSet p a)) =
        (if j.val < a then 1 else 0 : ℂ) • fockBasis (p + p) (evenSet p a) ∧
      slPCartan j (spinorVec p (p - b)) =
        (if j.val < p - b then 1 else 0 : ℂ) • spinorVec p (p - b) :=
  ⟨CliffordAnalysis.lemma_14_i ha j, CliffordAnalysis.lemma_14_ii hb hbp j⟩

/-- **[BDeSELS14, Lemma 14], p. 32**, given the hypothesis `SlHighestWeightTheory p`: `ΛᵃV`
(`a < p`) and `ΛᵇV̄` (`1 ≤ b ≤ p`) are irreducible `𝔰𝔩_p(ℂ)`-modules generated by the highest
weight vectors `f†_{2p}f†_{2p−2} ⋯ f†_{2a+2} I` and `f†₁f†₃ ⋯ f†_{2(p−b)−1} I`. -/
theorem lemma_14_module (H : SlHighestWeightTheory p) {a b : ℕ} (ha : a < p) (hb : 1 ≤ b)
    (hbp : b ≤ p) :
    (IsSlIrreducible p (wedgeV p a) ∧ wedgeV p a = slSpan p (fockBasis (p + p) (evenSet p a)) ∧
      IsSlHighestWeight p (fockBasis (p + p) (evenSet p a)) (fun j => if j.val < a then 1 else 0)) ∧
    (IsSlIrreducible p (wedgeVbar p b) ∧ wedgeVbar p b = slSpan p (spinorVec p (p - b)) ∧
      IsSlHighestWeight p (spinorVec p (p - b)) (fun j => if j.val < p - b then 1 else 0)) :=
  ⟨⟨wedgeV_isSlIrreducible H ha, wedgeV_eq_slSpan ha.le, evenSet_isSlHighestWeight ha⟩,
    ⟨wedgeVbar_isSlIrreducible H hb hbp, wedgeVbar_eq_slSpan hbp,
      spinorVec_isSlHighestWeight hb hbp⟩⟩

/-- **[BDeSELS14, Lemma 14 (ii)], p. 32, as printed** fails: the printed `f†₁f†₃ ⋯ f†_{2(p−b)+1} I`
does not have the weight `(1^{p−b}, 0^{b−1})` (`p = b = 2`). -/
theorem lemma_14_ii_printed :
    ¬ ∀ p b : ℕ, 1 ≤ b → b ≤ p → ∀ j : Fin p, slPCartan j (spinorVec p (p - b + 1)) =
      (if j.val < p - b then 1 else 0 : ℂ) • spinorVec p (p - b + 1) :=
  CliffordAnalysis.lemma_14_ii_printed

/-- **[BDeSELS14, Lemma 15], p. 33**: `α = f†_{2p} ⋯ f†_{2a+2}f†₁f†₃ ⋯ f†_{2(p−b)−1} I` has the
`𝔰𝔩_p`-weight `(1ᵃ, 0^{p−a−1}) + (1^{p−b}, 0^{b−1})` and is killed by the positive root vectors of
`𝔰𝔩_p(ℂ)`. -/
theorem lemma_15 {a b : ℕ} (ha : a < p) (hb : 1 ≤ b) (hbp : b ≤ p) :
    (∀ j : Fin p, slPCartan j (cartanVec p a b) =
      ((if j.val < a then 1 else 0) + (if j.val < p - b then 1 else 0) : ℂ) • cartanVec p a b) ∧
    ∀ j k : Fin p, j < k → (𝔚).spRootDiff j k (cartanVec p a b) = 0 :=
  CliffordAnalysis.lemma_15 ha hb hbp

/-- **[BDeSELS14, Lemma 15], p. 33**, given the hypothesis `SlHighestWeightTheory p`: the Cartan
product `ΛᵃV ⊠ ΛᵇV̄`, the `𝔰𝔩_p(ℂ)`-module generated by `α` inside `ΛᵃV ⊗ ΛᵇV̄`, is irreducible
with highest weight the sum of those of `ΛᵃV` and `ΛᵇV̄`. -/
theorem lemma_15_module (H : SlHighestWeightTheory p) {a b : ℕ} (ha : a < p) (hb : 1 ≤ b)
    (hbp : b ≤ p) :
    IsSlIrreducible p (slSpan p (cartanVec p a b)) ∧
      IsSlHighestWeight p (cartanVec p a b)
        (fun j => (if j.val < a then 1 else 0) + (if j.val < p - b then 1 else 0)) ∧
      slSpan p (cartanVec p a b) ≤ wedgeV p a * wedgeVbar p b :=
  ⟨cartanProduct_isSlIrreducible H ha hb hbp, cartanVec_isSlHighestWeight ha hb hbp,
    slSpan_cartanVec_le ha.le hbp⟩

/-- **[BDeSELS14, Lemma 16], pp. 33–34**: for `a + b = r ≤ p`, `α ∈ S^{2p−r} ∩ ker Q = S^{2p−r}_r`,
with the `𝔰𝔩_p(ℂ)`-module it generates. -/
theorem lemma_16 {a b : ℕ} (hab : a + b ≤ p) :
    cartanVec p a b ∈ (𝕊).S ((2 * p - (a + b) : ℕ)) ∧ (𝕊).Q (cartanVec p a b) = 0 ∧
      cartanVec p a b ∈ (𝕊).cell (a + b) (p - (a + b)) ∧
      slSpan p (cartanVec p a b) ≤ (𝕊).cell (a + b) (p - (a + b)) :=
  CliffordAnalysis.lemma_16 hab

/-- **[BDeSELS14, p. 34]**: `f†_{2p} ⋯ f†_{2r+2}f†₁f†₃ ⋯ f†_{2p−1} I` is a highest weight vector of
`𝔰𝔭_{2p}(ℂ)` of weight `(1ʳ, 0^{p−r})`. -/
theorem display_p34 (r : ℕ) : IsSpHighestWeight p (cartanVec p r 0) (spHighestWeight p r) :=
  cartanVec_isSpHighestWeight r

/-- **[BDeSELS14, Lemma 17], pp. 34–36**: Weyl's product for `(1ʳ, 0^{p−r})` is
`(2/r!)(2p + 1)(2p) ⋯ (2p + 3 − r)(p − r + 1) = C(2p, r) − C(2p, r − 2)`, `1 ≤ r ≤ p`. -/
theorem lemma_17 {r : ℕ} (h1 : 1 ≤ r) (hr : r ≤ p) :
    spWeylDim p (spHighestWeight p r) =
        2 / (r.factorial : ℚ) * ((2 * p + 1).descFactorial (r - 1) : ℕ) * ((p : ℚ) - r + 1) ∧
      spWeylDim p (spHighestWeight p r) =
        ((2 * p).choose r : ℚ) - (if 2 ≤ r then ((2 * p).choose (r - 2) : ℚ) else 0) :=
  ⟨spWeylDim_spHighestWeight h1 hr, spWeylDim_spHighestWeight_eq_choose_sub_choose hr⟩

/-- **[BDeSELS14, Lemma 17], p. 34**, given the hypothesis: the `𝔰𝔭_{2p}(ℂ)`-module `M` generated by
`f†_{2p} ⋯ f†_{2r+2}f†₁f†₃ ⋯ f†_{2p−1} I` has `dim M = dim S^{2p−r}_r`, whence `M = S^{2p−r}_r`. -/
theorem lemma_17_module (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    finrank ℂ (spSpan p (cartanVec p r 0)) = finrank ℂ ((𝕊).cell r (p - r)) ∧
      spSpan p (cartanVec p r 0) = (𝕊).cell r (p - r) :=
  CliffordAnalysis.lemma_17 H hr

/-- **[BDeSELS14, Lemma 18], p. 36**, given the hypothesis: every `S^{2p−r}_{r−2j}` is an irreducible
`𝔰𝔭_{2p}(ℂ)`-module. -/
theorem lemma_18 (H : SpHighestWeightTheory p) {r j : ℕ} (hr : r ≤ p) (hj : j ≤ r / 2) :
    IsSpIrreducible p ((𝕊).cell (r - 2 * j) (p - r + j)) :=
  cell_isSpIrreducible H (by omega)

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
      S.twistDirac (twistI n) = -S.twistedDirac) :=
  ⟨S.twistPos_twistI, S.twistDirac_twistI⟩

/-- **[BDeSELS14, (13) ⇔ (14)], p. 37**: `∂F = 0 = ∂|F` iff `∂_z F = 0 = ∂_z† F`. -/
theorem display_13_14 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (F : V) :
    S.dirac • F = 0 ∧ S.twistDirac (twistI n) • F = 0 ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 :=
  S.dirac_twistI_eq_zero_iff F

/-- **[BDeSELS14, p. 37]**: `∂_z` raises and `∂_z†` lowers the spinor degree by one; on one degree
monogenic and Hermitean monogenic coincide. -/
theorem display_p37 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] {F : V} {r : ℂ} (h : S.spinEuler • F = r • F) :
    S.spinEuler • (S.hDirac • F) = (r + 1) • (S.hDirac • F) ∧
      S.spinEuler • (S.hDiracDagger • F) = (r - 1) • (S.hDiracDagger • F) ∧
      (S.dirac • F = 0 ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0) :=
  ⟨S.spinEuler_smul_hDirac_smul h, S.spinEuler_smul_hDiracDagger_smul h,
    S.dirac_smul_eq_zero_iff_of_spinEuler h⟩

/-- **[BDeSELS14, Proposition 12], p. 38**: `F = ∑ Fʳ`, `Fʳ` of spinor degree `r`, is Hermitean
monogenic iff every `Fʳ` is monogenic. -/
theorem proposition_12 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] {F : ℕ → V}
    (hβ : ∀ r ∈ range (n + 1), S.spinEuler • F r = (r : ℂ) • F r) :
    S.hDirac • ∑ r ∈ range (n + 1), F r = 0 ∧ S.hDiracDagger • ∑ r ∈ range (n + 1), F r = 0 ↔
      ∀ r ∈ range (n + 1), S.dirac • F r = 0 :=
  S.hermitianMonogenic_iff_forall_monogenic hβ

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
      S.wittDagger (Fin.natAdd p j) * S.dzc (Fin.castAdd p j)) :=
  ⟨S.twistWitt_twistJ j, S.twistHDirac_twistJ, S.twistHDiracDagger_twistJ⟩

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
        (-2 : ℂ) • (S.twistHDirac (twistJ p) + S.twistHDiracDagger (twistJ p))) :=
  ⟨S.hDirac_quaternionic_eq, S.quaternionic_dirac_eq⟩

/-- **[BDeSELS14, Definition 2 and (15)], p. 38**: `F` is quaternionic monogenic iff
`∂F = 𝕀[∂]F = 𝕁[∂]F = 𝕂[∂]F = 0`. -/
theorem definition_2 {R : Type*} [Ring R] [Algebra ℝ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧
      S.twistDirac (twistJ p) • F = 0 ∧ S.twistDirac (twistK p) • F = 0 :=
  Iff.rfl

/-- **[BDeSELS14, Proposition 13], p. 39**: `F` is quaternionic monogenic iff
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0`. -/
theorem proposition_13 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module R V] [IsScalarTower ℂ R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧
      S.twistHDirac (twistJ p) • F = 0 ∧ S.twistHDiracDagger (twistJ p) • F = 0 :=
  S.isQuaternionicMonogenic_iff F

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
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).twistHDiracDagger (twistJ p) :=
  quaternionic_hDirac_comm_smoothSpinL s hI hJ

end CliffordAnalysis.BDeSELS14
