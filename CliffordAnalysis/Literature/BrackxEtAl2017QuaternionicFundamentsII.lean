/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicSpin
public import CliffordAnalysis.Quaternionic.QuaternionicDiracInvariance
public import CliffordAnalysis.Quaternionic.SymplecticSpinorModules
public import ClassicalAnalysis.DiracWeyl.QuaternionicSplittingModel
public import ClassicalAnalysis.Algebra.QuaternionicStructureBasis
public import CliffordAnalysis.Quaternionic.SymplecticTensorModules

/-!
# [BDeSELS17]: Fundaments of quaternionic Clifford analysis II: splitting of equations

F. Brackx, H. De Schepper, D. Eelbode, R. Lávička and V. Souček, "Fundaments of quaternionic
Clifford analysis II: splitting of equations," *Complex Var. Elliptic Equ.* **62** (2017),
616–641, read in the preprint in the corpus (PDF of 2016-04-06, 24 pp.); the docstrings cite its
pages. §1, pp. 1–3: introduction. §2, p. 3: Clifford algebra, (1), the quaternions (recalled, not restated). §3, pp. 4–6:
Euclidean and Hermitean Clifford analysis recalled, (2)–(6), Proposition 1. §4, pp. 7–9: the
hypercomplex structure, (7), Definition 1, (8), Remark 1, Propositions 2–4. §5, pp. 10–13: the
symplectic cells, Lemma 1, Proposition 5, the behaviour of the components (pp. 11–12), Lemma 2,
(9), Propositions 6–7, Corollary 1, Remarks 2–3. §6, pp. 14–16: Proposition 8, Lemmas 3–4,
Remark 4, Lemma 5, Definition 2, (10), Lemma 6, Theorem 1, (11). §7, pp. 16–22: the cases A–F
for `p = 2`.

The modules: `ClassicalAnalysis/DiracWeyl/QuaternionicSplitting.lean` (Proposition 4, the cells of
a function module, the splitting of the four operators over the rows `s ± 1`, Propositions 6–7,
Corollary 1, Remarks 2–3, the Stein–Weiss gradients, Lemma 6, Theorem 1, the upper edge),
`ClassicalAnalysis/DiracWeyl/QuaternionicSplittingModel.lean` (the Fock realization of the
spinor-valued functions, the counterexamples), `ClassicalAnalysis/Algebra/QuaternionicStructureBasis.lean`
(Lemma 3, Proposition 8), `CliffordAnalysis/Quaternionic/SymplecticVectorModules.lean` (Lemma 4),
`CliffordAnalysis/Quaternionic/SymplecticTensorModules.lean` (Lemma 5, the Schur step of
Theorem 1). The recalled results of §§2–5 are reused from [BDeSELS14], [BDeSELS15],
[BDeSELS16].

Where the formal statement departs from the paper:

* coordinates, Witt basis and spinor space as in [BDeSELS14]'s key file: the library's Witt basis
  is the negative of the paper's, so the four Hermitean operators carry the opposite sign; every
  statement here but `display_p8_9` (in the library's signs) is about their kernels or is
  homogeneous in them, so these hold as printed;
* the spinor-valued functions are the elements of a complex vector space `M` on which a Dirac–Weyl
  system `S` on `ℝ^{4p}` acts by operators, with the spinor degrees `0, …, 2p`
  (`SpinDegreeBounded`), which the Fock realization `N ⊗ ⋀ℂ^{2p}` of every function space has
  (`fockDiracWeyl_spinDegreeBounded`); "`F` takes its values in the cell `S^{s+2k}_s`" is
  `F = QᵏG` with `PG = 0`, `βG = sG` (`IsCellValued`), the cells existing for `s + k ≤ p`;
* the cited facts of highest weight theory for `𝔰𝔭_{2p}(ℂ)` enter as [BDeSELS14]'s hypothesis
  `SpHighestWeightTheory p`: Proposition 5 (the cells are irreducible, of highest weight
  `(1^{r−2j}, 0, …)`) and Lemma 4 assume it;
* the components `(·)_{s±}` of Remark 2 are the parts in the rows `s ± 1`, cut out by the Casimir
  operator `QP + ¼(p − β)(p − β + 2)` (`rowLow`, `rowHigh`);
* Proposition 6 for a function given as the sum of its cell components; the existence of the
  decomposition (pointwise [BDeSELS14, Proposition 9]) is not restated;
* the "but not conversely" of Proposition 7 is exhibited by polynomials (`z₁ w_∅`, `z̄₁ w_∅` on
  the left edge `S⁰₀`, `z₁ w_{1⋯2p}`, `z̄₁ w_{1⋯2p}` on the right edge `S^{2p}_0`), for every
  `p ≥ 1`, at the vertices of the edges;
* §6: `V` is `ℝ^{4p}` with orthogonal anticommuting complex structures `I`, `J` (matrices); the
  proof of Lemma 3 is a quaternionic Gram–Schmidt instead of the complexification;
  Definition 2's Stein–Weiss gradients `D_{i,±} = π_{i,±}(∇f)` are read in the spinor realization
  `Uₛ = S^r_s`, `W₁ = W`, `W₂ = W†`: the invariant projections `π_{i,±}` are realized, up to the
  injective intertwiners `τ` of the paper, by the Clifford multiplication of the gradient part in
  `Wᵢ ⊗ Uₛ` by the Witt vectors of `Wᵢ` or of `𝕁Wᵢ` followed by the part in the row `s ± 1`
  (`steinWeissRealization`); Theorem 1 is proved for any choice of faithful realizations
  (`IsFaithfulRealization`), which covers the rows without an inner cell (`s = p − 1`), where the
  paper's transfer to an inner cell is not available; the step "a nonvanishing realization is a
  nonzero multiple of `τπ_{i,±}`" is stated pointwise, at a value `t ∈ Wᵢ ⊗ Uₛ` of the gradient
  part (`theorem_1_step`, `theorem_1_step_W`): the Clifford multiplication by `W†` (`∂_z`), resp.
  `W` (`∂_z†`), kills the Cartan component of `t` and maps the components `π_{i,±} t` of Lemma 5
  into the cells of the rows `s ± 1`, injectively for the faithful realizations, so it is
  `τ_{i,±} ∘ π_{i,±}` with `τ_{i,±}` the Clifford multiplication on `U_{i,s±1}`; by Schur's lemma,
  proved (`theorem_1_schur`), every other such `τ` differs from it by a constant;
* Lemma 5 is stated in `End(S) ⊗ S` for `W₂ = W†`, `W₁ = W` (the image of `W† ⊗ Uₛ` under
  `[P, ·] ⊗ 1`, `[P, ·] : W† → W` being an isomorphism of `𝔰𝔭_{2p}(ℂ)`-modules) and
  `Uₛ = S^{s+2k}_s`: the highest weight vectors of the three summands are explicit and proved to be
  highest weight vectors of the weights `(1^{s+1}, 0, …)`, `(1^{s−1}, 0, …)` and, for the Cartan
  product, `(2, 1^{s−1}, 0, …)` (`lemma_5_highestWeight`); the decomposition into the irreducible
  modules they generate, of the dimensions given by Weyl's products, rests on two cited facts taken
  as the explicit hypotheses `SpTensorHighestWeightTheory p` (highest weight theory on
  `End(S) ⊗ S`, the counterpart of [BDeSELS14]'s `SpHighestWeightTheory p`) and `SpPieriRule p`
  (Klimyk's formula [24, §5.9] read in the realization: `W† ⊗ Uₛ` is the sum of the three
  generated modules, the spanning half of Lemma 5 itself, not the abstract multiplicity-free rule);
  "`U_{i,s±1} ≅ U_{s±1}`" is read as irreducible with a highest weight vector of weight
  `(1^{s±1}, 0, …)`; the realization through the Witt vectors ([BDeSELS14, Proposition 10]) is kept (`lemma_5_realization`);
* Lemma 6 is stated as the linear algebra of its proof, the independence of `π_{1,±} + π_{2,±}`
  from the decomposition `V_c = W₁ ⊕ W₂` being its hypothesis;
* §7: the conclusions of the cases are stated in every dimension: a function with values in a cell
  of the upper edge is quaternionic monogenic iff constant (cases A, C, F); the cases B, D, E are
  Proposition 7 and Remark 3 at `p = 2` (left edge, lower vertex, right edge); the coordinate
  expressions of the cases are not restated;
* Remark 2 prints `(∂_z^{†J})^r_{s−} F^r_r`, read as `s = r`.

Errata (checked on the page images of pp. 12–13): Proposition 7's first equivalences "as long as
`0 ≤ s < r`" and Corollary 1's equivalence of (i)–(iii) "for `0 ≤ s < r`" fail on the right edge
`s = 2p − r`, `r > p`, which the proposition itself treats afterwards as one-sided
(`proposition_7_printed`, `corollary_1_printed`: `z₁ w_{1⋯2p}` in `S^{2p}_0`); the proof's proviso
"as long as `∂_z^J F^r_s` does not take values in `ker Q`" is exactly what excludes it.

Not stated: §1; Remark 1 (terminology); the triangular diagram of p. 10; the coordinate displays of
§7.

This file is [BDeSELS17]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Finset Module Matrix

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

open scoped Quaternion TensorProduct

namespace CliffordAnalysis.BDeSELS17

/-! ## §2: Clifford algebra and quaternions -/

/-- **[BDeSELS17, (1)], p. 3**: `e_α e_β + e_β e_α = −2δ_{αβ}` in `ℝ_{0,m}`. -/
theorem display_1 {m : ℕ} (a b : Fin m) :
    euclideanCliffordGenerator a * euclideanCliffordGenerator b +
      euclideanCliffordGenerator b * euclideanCliffordGenerator a = if a = b then -2 else 0 := by
  split_ifs with h
  · subst h; rw [euclideanCliffordGenerator_sq]; norm_num
  · exact (standardCliffordFrame m).gen_anticommute h

/-! ## §3: Euclidean and Hermitean Clifford analysis -/

section Hermitean

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **[BDeSELS17, (2) ⇔ (3)], p. 5**: `∂F = 0 = ∂_I F` iff `∂_z F = 0 = ∂_z† F`. -/
theorem display_2_3 [Algebra ℝ R] {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    (F : V) : S.dirac • F = 0 ∧ S.twistDirac (twistI n) • F = 0 ↔
      S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 :=
  S.dirac_twistI_eq_zero_iff F

/-- **[BDeSELS17, (4)], p. 5**: `ℂ^{2n} = W ⊕ W†`, the eigenspaces of the complex structure. -/
theorem display_4 {m : ℕ} {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} (hJ : J * J = -1) :
    complexStructureSpace J Complex.I ⊔ complexStructureSpace J (-Complex.I) = ⊤ ∧
      complexStructureSpace J Complex.I ⊓ complexStructureSpace J (-Complex.I) = ⊥ :=
  ⟨complexStructureSpace_sup hJ, complexStructureSpace_inf⟩

/-- **[BDeSELS17, p. 6]**: `∂_z` raises and `∂_z†` lowers the spinor degree by one, and on one
degree monogenicity and Hermitean monogenicity coincide. -/
theorem display_p6 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]
    {F : V} {r : ℂ} (h : S.spinEuler • F = r • F) :
    S.spinEuler • (S.hDirac • F) = (r + 1) • (S.hDirac • F) ∧
      S.spinEuler • (S.hDiracDagger • F) = (r - 1) • (S.hDiracDagger • F) ∧
      (S.dirac • F = 0 ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0) :=
  ⟨S.spinEuler_smul_hDirac_smul h, S.spinEuler_smul_hDiracDagger_smul h,
    S.dirac_smul_eq_zero_iff_of_spinEuler h⟩

/-- **[BDeSELS17, Proposition 1], p. 6**: `F = ∑ Fʳ` is Hermitean monogenic iff every `Fʳ` is
monogenic. -/
theorem proposition_1 {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] {F : ℕ → V}
    (hβ : ∀ r ∈ range (n + 1), S.spinEuler • F r = (r : ℂ) • F r) :
    S.hDirac • ∑ r ∈ range (n + 1), F r = 0 ∧ S.hDiracDagger • ∑ r ∈ range (n + 1), F r = 0 ↔
      ∀ r ∈ range (n + 1), S.dirac • F r = 0 :=
  S.hermitianMonogenic_iff_forall_monogenic hβ

end Hermitean

/-- **[BDeSELS17, (6)], p. 6**: `s_I = s₁ ⋯ s_n ∈ Spin(2n)` corresponds to `I_{2n}`. -/
theorem display_6 {n : ℕ} (v : Fin (n + n) → ℝ) :
    sI n ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧
      sI n * CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) v * star (sI n) =
        CliffordAlgebra.ι (euclideanQuadraticForm (n + n)) (complexI n v) :=
  ⟨sI_mem_spinGroup, sI_mul_ι_mul_star v⟩

/-! ## §4: quaternionic Clifford analysis -/

/-- **[BDeSELS17, p. 7]**: `K_{4p} = I_{4p}J_{4p} = −J_{4p}I_{4p}`, `K_{4p}² = −E`, anticommuting
with `I_{4p}`, `J_{4p}`, in `SO(4p)`; `SO_Q(4p) ≅ Sp(p)`. -/
theorem display_p7 {p : ℕ} :
    (ClassicalAnalysis.quaternionicK p =
        standardComplexStructure (p + p) * ClassicalAnalysis.quaternionicJ p ∧
      ClassicalAnalysis.quaternionicK p =
        -(ClassicalAnalysis.quaternionicJ p * standardComplexStructure (p + p))) ∧
    Nonempty (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) ≃* specialOrthogonalQ p) :=
  ⟨quaternionicK_eq, ⟨symplecticEquivSpecialOrthogonalQ p⟩⟩

/-- **[BDeSELS17, (7)], p. 7**: `s_J ∈ Spin(4p)` corresponds to `J_{4p}`. -/
theorem display_7 {p : ℕ} (v : Fin ((p + p) + (p + p)) → ℝ) :
    sQJ p ∈ spinGroup (euclideanQuadraticForm ((p + p) + (p + p))) ∧
      sQJ p * CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p))) v * star (sQJ p) =
        CliffordAlgebra.ι (euclideanQuadraticForm ((p + p) + (p + p))) (quaternionicJMap p v) :=
  ⟨sQJ_mem_spinGroup, sQJ_mul_ι_mul_star v⟩

section Quaternionic

variable {R : Type*} [Ring R] [Algebra ℝ R] {p : ℕ}
  (S : DiracWeylSystem R (p + p + (p + p)))

/-- **[BDeSELS17, Definition 1 and (8)], p. 8**: quaternionic monogenicity,
`∂F = ∂_I F = ∂_J F = ∂_K F = 0`. -/
theorem definition_1 {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧
      S.twistDirac (twistJ p) • F = 0 ∧ S.twistDirac (twistK p) • F = 0 :=
  Iff.rfl

/-- **[BDeSELS17, p. 8]**: `∂_z`, `∂_z†` over the pairs `(2j − 1, 2j)`; `J_{4p}` on the Witt
vectors; `∂_z^J`, `∂_z^{†J}` in the Witt basis. -/
theorem display_p8 [Algebra ℂ R] (j : Fin p) :
    (S.hDirac = ∑ j : Fin p, (S.wittDagger (Fin.castAdd p j) * S.dz (Fin.castAdd p j) +
      S.wittDagger (Fin.natAdd p j) * S.dz (Fin.natAdd p j)) ∧
    S.hDiracDagger = ∑ j : Fin p, (S.witt (Fin.castAdd p j) * S.dzc (Fin.castAdd p j) +
      S.witt (Fin.natAdd p j) * S.dzc (Fin.natAdd p j))) ∧
    (S.twistWitt (twistJ p) (Fin.castAdd p j) = -S.wittDagger (Fin.natAdd p j) ∧
      S.twistWitt (twistJ p) (Fin.natAdd p j) = S.wittDagger (Fin.castAdd p j) ∧
      S.twistWittDagger (twistJ p) (Fin.castAdd p j) = -S.witt (Fin.natAdd p j) ∧
      S.twistWittDagger (twistJ p) (Fin.natAdd p j) = S.witt (Fin.castAdd p j)) ∧
    S.twistHDirac (twistJ p) = ∑ j, (S.witt (Fin.castAdd p j) * S.dz (Fin.natAdd p j) -
      S.witt (Fin.natAdd p j) * S.dz (Fin.castAdd p j)) ∧
    S.twistHDiracDagger (twistJ p) = ∑ j, (S.wittDagger (Fin.castAdd p j) * S.dzc (Fin.natAdd p j) -
      S.wittDagger (Fin.natAdd p j) * S.dzc (Fin.castAdd p j)) :=
  ⟨⟨S.hDirac_eq_sum_pairs, S.hDiracDagger_eq_sum_pairs⟩, S.twistWitt_twistJ j, S.twistHDirac_twistJ,
    S.twistHDiracDagger_twistJ⟩

/-- **[BDeSELS17, pp. 8–9]**: the four Hermitean operators through `∂`, `∂_I`, `∂_J`, `∂_K`, and
conversely, in the library's signs. -/
theorem display_p8_9 [Algebra ℂ R] :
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

/-- **[BDeSELS17, Proposition 2], p. 9**: `F` is quaternionic monogenic iff
`∂_z F = ∂_z† F = ∂_z^J F = ∂_z^{†J} F = 0`. -/
theorem proposition_2 [Algebra ℂ R] {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V]
    [IsScalarTower ℂ R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 ∧
      S.twistHDirac (twistJ p) • F = 0 ∧ S.twistHDiracDagger (twistJ p) • F = 0 :=
  S.isQuaternionicMonogenic_iff F

end Quaternionic

/-- **[BDeSELS17, Proposition 3], p. 9**: `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}` commute with the
L-action of the spin elements whose rotations commute with `𝕀_{4p}` and `𝕁_{4p}` (`Sp(p)`). -/
theorem proposition_3 {p : ℕ} (s : spinGroup (euclideanQuadraticForm (p + p + (p + p))))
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

section Model

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-- **[BDeSELS17, Proposition 4], p. 9**: for `F = ∑ Fʳ`, `Fʳ` of spinor degree `r`, (i) `F` is
quaternionic monogenic iff (ii) every `Fʳ` is, iff (iii) every `Fʳ` is `∂`- and
`∂_J`-monogenic. -/
theorem proposition_4 (F : ℕ → M) (hF : ∀ r ∈ range (p + p + 1), S.spinEuler (F r) = (r : ℂ) • F r) :
    (S.IsQuaternionicMonogenic (∑ r ∈ range (p + p + 1), F r) ↔
      ∀ r ∈ range (p + p + 1), S.IsQuaternionicMonogenic (F r)) ∧
    ((∀ r ∈ range (p + p + 1), S.IsQuaternionicMonogenic (F r)) ↔
      ∀ r ∈ range (p + p + 1), S.dirac (F r) = 0 ∧ S.twistDirac (twistJ p) (F r) = 0) :=
  ⟨S.isQuaternionicMonogenic_sum_iff F _ hF, forall₂_congr fun r hr =>
    S.isQuaternionicMonogenic_iff_dirac_twistJ (hF r hr)⟩

end Model

/-! ## §5: the symplectic cells -/

section Fock

variable {p : ℕ}

local notation "𝔚" => fockWitt (p + p)
local notation "𝕊" => symplecticSpinor p

/-- **[BDeSELS17, p. 10]**: `P = ∑ 𝔣_{2j}𝔣_{2j−1}`, `Q = P†`, `P : Sʳ → Sʳ⁻²`, `Q : Sʳ → Sʳ⁺²`. -/
theorem display_p10 {r : ℂ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).S r) :
    fockAdjoint (𝔚).sympP = (𝔚).sympQ ∧ (𝕊).P x ∈ (𝕊).S (r - 2) ∧ (𝕊).Q x ∈ (𝕊).S (r + 2) :=
  ⟨fockAdjoint_sympP, (𝕊).P_mem_S hx, (𝕊).Q_mem_S hx⟩

/-- **[BDeSELS17, Lemma 1], p. 10**: `ker P = ⊕ Sʳ_r`, `ker Q = ⊕ S^{2p−r}_r`; for `r + k < p`,
`Q : S^{r+2k}_r → S^{r+2k+2}_r` is an isomorphism with inverse `(α_r^k)⁻¹ P`,
`α_r^k = (k + 1)(p − r − k) = α_r^{p−r−k−1}`, and `PQ = α_r^k` on `S^{r+2k}_r`, `QP = α_r^k` on
`S^{r+2k+2}_r` (the mirrored statements: [BDeSELS14, Lemma 5 (ii), Corollary 1]). -/
theorem lemma_1 {s k : ℕ} (h : s + k < p) :
    (LinearMap.ker (𝕊).P = ⨆ s : Fin (p + 1), (𝕊).cell s 0 ∧
      LinearMap.ker (𝕊).Q = ⨆ s : Fin (p + 1), (𝕊).cell s (p - s)) ∧
    (((𝕊).cell s k).map (𝕊).Q = (𝕊).cell s (k + 1) ∧
      (∀ x ∈ (𝕊).cell s k, ((𝕊).alpha s k)⁻¹ • (𝕊).P ((𝕊).Q x) = x) ∧
      (∀ x ∈ (𝕊).cell s (k + 1), (𝕊).Q (((𝕊).alpha s k)⁻¹ • (𝕊).P x) = x) ∧
      (𝕊).alpha s k = (𝕊).alpha s (p - s - k - 1)) :=
  ⟨⟨(𝕊).ker_P_eq, (𝕊).ker_Q_eq⟩, ((𝕊).lemma_5_Q h).1, ((𝕊).lemma_5_Q h).2.1,
    ((𝕊).lemma_5_Q h).2.2, (𝕊).alpha_symm h⟩

/-- **[BDeSELS17, Proposition 5], p. 10**, given the theorem of the highest weight and Weyl's
dimension formula ([BDeSELS14]'s hypothesis): `Sʳ = ⊕ⱼ Sʳ_{r−2j}`, `r ≤ p`, each cell
irreducible. -/
theorem proposition_5 (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) j) ∧
      ((𝕊).Q ^ j) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) j ∧
      IsSpHighestWeight p (((𝕊).Q ^ j) (spinorVec p (r - 2 * j))) (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S r = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) j ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) j :=
  CliffordAnalysis.theorem_1 H hr

/-- **[BDeSELS17, Proposition 5], p. 10**, the mirrored half:
`S^{2p−r} = ⊕ⱼ S^{2p−r}_{r−2j}`, each cell irreducible. -/
theorem proposition_5_mirror (H : SpHighestWeightTheory p) {r : ℕ} (hr : r ≤ p) :
    (∀ j ≤ r / 2, IsSpIrreducible p ((𝕊).cell (r - 2 * j) (p - r + j)) ∧
      ((𝕊).Q ^ (p - r + j)) (spinorVec p (r - 2 * j)) ∈ (𝕊).cell (r - 2 * j) (p - r + j) ∧
      IsSpHighestWeight p (((𝕊).Q ^ (p - r + j)) (spinorVec p (r - 2 * j)))
        (spHighestWeight p (r - 2 * j))) ∧
    (𝕊).S ((2 * p - r : ℕ)) = ⨆ j : Fin (r / 2 + 1), (𝕊).cell (r - 2 * j) (p - r + j) ∧
    iSupIndep fun j : Fin (r / 2 + 1) => (𝕊).cell (r - 2 * j) (p - r + j) :=
  CliffordAnalysis.theorem_2 H hr

/-- **[BDeSELS17, Lemma 5], realized, p. 15**: the multiplications by the Witt vectors map a cell
`S^{s+2k}_s` into the cells of the rows `s ± 1` ([BDeSELS14, Proposition 10]). -/
theorem lemma_5_realization (j : Fin (p + p)) {s k : ℕ} {x : FockSpace (p + p)} (hx : x ∈ (𝕊).cell s k) :
    (∃ u v, u ∈ (𝕊).cell (s - 1) (k + 1) ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) k ∧
      fockCreate j x = u + v) ∧
    ∃ u v, u ∈ (𝕊).cell (s - 1) k ∧ (s = 0 → u = 0) ∧ v ∈ (𝕊).cell (s + 1) (k - 1) ∧
      (k = 0 → v = 0) ∧ fockAnnihilate j x = u + v :=
  ⟨fockCreate_mem_cells j hx, fockAnnihilate_mem_cells j hx⟩

/-- **[BDeSELS17, Lemma 4], p. 15**, given [BDeSELS14]'s hypothesis: `V_c = W ⊕ W†` (the complex
vectors, spanned by the annihilations and the creations), both kept by `𝔰𝔭_{2p}(ℂ)` acting by
commutators, `W ≅ S^{2p−1}_1` through `X ↦ XΩ`, `W† ≅ S¹₁` through `X ↦ X I`, both cells
irreducible of highest weight `(1, 0, …, 0)`: two copies of the defining representation. -/
theorem lemma_4 (H : SpHighestWeightTheory p) (hp : 1 ≤ p) :
    Set.range (fockVector (m := p + p)) =
        ((fockAnnihilateSpan (p + p) ⊔ fockCreateSpan (p + p) : Submodule ℂ _) : Set _) ∧
      Disjoint (fockAnnihilateSpan (p + p)) (fockCreateSpan (p + p)) ∧
      (∀ g ∈ (𝔚).spGens, ∀ X ∈ fockAnnihilateSpan (p + p),
        g * X - X * g ∈ fockAnnihilateSpan (p + p)) ∧
      (∀ g ∈ (𝔚).spGens, ∀ X ∈ fockCreateSpan (p + p), g * X - X * g ∈ fockCreateSpan (p + p)) ∧
      (∀ X ∈ fockAnnihilateSpan (p + p), X (fockBasis (p + p) univ) = 0 → X = 0) ∧
      (∀ X ∈ fockCreateSpan (p + p), X 1 = 0 → X = 0) ∧
      (fockAnnihilateSpan (p + p)).map (LinearMap.applyₗ (fockBasis (p + p) univ)) =
        (𝕊).cell 1 (p - 1) ∧
      (fockCreateSpan (p + p)).map (LinearMap.applyₗ (1 : FockSpace (p + p))) = (𝕊).cell 1 0 ∧
      IsSpIrreducible p ((𝕊).cell 1 (p - 1)) ∧ IsSpIrreducible p ((𝕊).cell 1 0) ∧
      IsSpHighestWeight p (((𝕊).Q ^ (p - 1)) (spinorVec p 1)) (spHighestWeight p 1) ∧
      IsSpHighestWeight p (spinorVec p 1) (spHighestWeight p 1) :=
  complexVectors_eq_two_defining H hp

/-- **[BDeSELS17, Lemma 5], p. 15, the highest weight vectors**: in `W† ⊗ Uₛ ⊆ End(S) ⊗ S`,
`Uₛ = S^{s+2k}_s`, `s + k ≤ p`, the vectors `v₊ = (1 ⊗ Qᵏ) ∑ⱼ a†ⱼ ⊗ aⱼ v_{s+1}`,
`v₋ = (1 ⊗ Qᵏπ) ∑ⱼ a†ⱼ ⊗ aⱼ Q v_{s−1}` and the Cartan product `v' = a†₁ ⊗ Qᵏ v_s` are highest weight
vectors of the weights `(1^{s+1}, 0, …)` (`s < p`), `(1^{s−1}, 0, …)` and `(2, 1^{s−1}, 0, …)`
(`1 ≤ s`); the Clifford multiplication maps them to `(s + 1) Qᵏ v_{s+1}`, `κ_s Q^{k+1} v_{s−1}`
(`κ_s ≠ 0`) and `0`. -/
theorem lemma_5_highestWeight {s k : ℕ} (h : s + k ≤ p) :
    vPlus p s k ∈ tensorCell p s k ∧ vMinus p s k ∈ tensorCell p s k ∧
      vCartan p s k ∈ tensorCell p s k ∧
      (s < p → IsSpTensorHighestWeight p (vPlus p s k) (spHighestWeight p (s + 1)) ∧
        tensorMul p (vPlus p s k) = ((s : ℂ) + 1) • ((𝕊).Q ^ k) (spinorVec p (s + 1))) ∧
      (1 ≤ s → IsSpTensorHighestWeight p (vMinus p s k) (spHighestWeight p (s - 1)) ∧
        tensorMul p (vMinus p s k) = kappa p s • ((𝕊).Q ^ (k + 1)) (spinorVec p (s - 1)) ∧
        kappa p s ≠ 0 ∧
        IsSpTensorHighestWeight p (vCartan p s k) (spHighestWeight p 1 + spHighestWeight p s)) ∧
      tensorMul p (vCartan p s k) = 0 :=
  CliffordAnalysis.lemma_5_highestWeight h

/-- **[BDeSELS17, Lemma 5], p. 15, for `W₂ = W†`**, given the cited highest weight theory on
`End(S) ⊗ S` and the Pieri rule in the realization (`SpPieriRule`, which is the sum below; the
directness, irreducibility and dimensions are proved): `W† ⊗ Uₛ = U_{2,s+1} ⊕ U_{2,s−1} ⊕ U'_{2,s}`,
the irreducible modules generated by `v₊`, `v₋` and the Cartan product `v'`, of the Weyl
dimensions of `(1^{s+1}, 0, …)`, `(1^{s−1}, 0, …)`, `(2, 1^{s−1}, 0, …)` (`U_{2,p+1} = 0`,
`U_{2,−1} = U'_{2,0} = 0`), and `2p · dim Uₛ` is the sum of their dimensions. -/
theorem lemma_5 (HT : SpTensorHighestWeightTheory p) (HP : SpPieriRule p) {s k : ℕ}
    (h : s + k ≤ p) :
    tensorCell p s k = tensorPlus p s k ⊔ tensorMinus p s k ⊔ tensorCartan p s k ∧
      Disjoint (tensorPlus p s k) (tensorMinus p s k ⊔ tensorCartan p s k) ∧
      Disjoint (tensorMinus p s k) (tensorCartan p s k) ∧
      (s < p → IsSpTensorIrreducible p (tensorPlus p s k) ∧
        (finrank ℂ (tensorPlus p s k) : ℚ) = spWeylDim p (spHighestWeight p (s + 1))) ∧
      (1 ≤ s → IsSpTensorIrreducible p (tensorMinus p s k) ∧
        (finrank ℂ (tensorMinus p s k) : ℚ) = spWeylDim p (spHighestWeight p (s - 1)) ∧
        IsSpTensorIrreducible p (tensorCartan p s k) ∧
        (finrank ℂ (tensorCartan p s k) : ℚ) =
          spWeylDim p (spHighestWeight p 1 + spHighestWeight p s)) ∧
      (s = p → tensorPlus p s k = ⊥) ∧
      (s = 0 → tensorMinus p s k = ⊥ ∧ tensorCartan p s k = ⊥) ∧
      (p + p) * finrank ℂ ((𝕊).cell s k) =
        finrank ℂ (tensorPlus p s k) + finrank ℂ (tensorMinus p s k) +
          finrank ℂ (tensorCartan p s k) :=
  lemma_5_decomposition HT HP h

/-- **[BDeSELS17, Lemma 5], p. 15, for `W₁ = W`**, under the same hypotheses: `W ⊗ Uₛ` is the image
of `W† ⊗ Uₛ` under `[P, ·] ⊗ 1`, and `W ⊗ Uₛ = U_{1,s+1} ⊕ U_{1,s−1} ⊕ U'_{1,s}`, the irreducible
modules generated by highest weight vectors of the weights `(1^{s+1}, 0, …)`, `(1^{s−1}, 0, …)`,
`(2, 1^{s−1}, 0, …)`, of the Weyl dimensions. -/
theorem lemma_5_W (HT : SpTensorHighestWeightTheory p) (HP : SpPieriRule p) {s k : ℕ}
    (h : s + k ≤ p) :
    tensorCellW p s k = (tensorCell p s k).map ((fockAd p (𝕊).P).rTensor _) ∧
      tensorCellW p s k = tensorPlusW p s k ⊔ tensorMinusW p s k ⊔ tensorCartanW p s k ∧
      Disjoint (tensorPlusW p s k) (tensorMinusW p s k ⊔ tensorCartanW p s k) ∧
      Disjoint (tensorMinusW p s k) (tensorCartanW p s k) ∧
      (s < p → IsSpTensorHighestWeight p (vPlusW p s k) (spHighestWeight p (s + 1)) ∧
        IsSpTensorIrreducible p (tensorPlusW p s k) ∧
        (finrank ℂ (tensorPlusW p s k) : ℚ) = spWeylDim p (spHighestWeight p (s + 1))) ∧
      (1 ≤ s → IsSpTensorHighestWeight p (vMinusW p s k) (spHighestWeight p (s - 1)) ∧
        IsSpTensorIrreducible p (tensorMinusW p s k) ∧
        (finrank ℂ (tensorMinusW p s k) : ℚ) = spWeylDim p (spHighestWeight p (s - 1)) ∧
        IsSpTensorHighestWeight p (vCartanW p s k)
          (spHighestWeight p 1 + spHighestWeight p s) ∧
        IsSpTensorIrreducible p (tensorCartanW p s k) ∧
        (finrank ℂ (tensorCartanW p s k) : ℚ) =
          spWeylDim p (spHighestWeight p 1 + spHighestWeight p s)) :=
  ⟨tensorCellW_eq_map s k, lemma_5_decomposition_W HT HP h⟩

/-- **[BDeSELS17, proof of Theorem 1 (a)], p. 16, for `W₂ = W†`**: "`(∂_z)_±` is `τ_{2,±} ∘ D_{2,±}`
up to a nonzero multiple", at a value `t ∈ W† ⊗ S^{s+2k}_s` of the gradient part: `t` splits along
Lemma 5 as `t₊ + t₋ + t'`, the Clifford multiplication kills the Cartan component `t'` and maps
`t₊ = π_{2,+} t`, `t₋ = π_{2,−} t` into the cells of the rows `s + 1`, `s − 1`, injectively for the
faithful realizations (`s + k < p` or the lower vertex for `+`, always for `−`). -/
theorem theorem_1_step (HT : SpTensorHighestWeightTheory p) (HP : SpPieriRule p) {s k : ℕ}
    (h : s + k ≤ p) {t : SpTensor p} (ht : t ∈ tensorCell p s k) :
    ∃ tp ∈ tensorPlus p s k, ∃ tm ∈ tensorMinus p s k, ∃ t' ∈ tensorCartan p s k,
      t = tp + tm + t' ∧ tensorMul p t = tensorMul p tp + tensorMul p tm ∧
      tensorMul p tp ∈ (𝕊).cell (s + 1) k ∧ tensorMul p tm ∈ (𝕊).cell (s - 1) (k + 1) ∧
      (s + k < p ∨ s = p ∧ k = 0 → (tensorMul p tp = 0 ↔ tp = 0)) ∧
      (tensorMul p tm = 0 ↔ tm = 0) :=
  tensorMul_split HT HP h ht

/-- **[BDeSELS17, proof of Theorem 1 (a)], p. 16, for `W₁ = W`**: "`(∂_z†)_±` is
`τ_{1,±} ∘ D_{1,±}` up to a nonzero multiple", pointwise: the Clifford multiplication kills the
Cartan component of `t ∈ W ⊗ S^{s+2k}_s` and maps `π_{1,±} t` into the cells of the rows `s ± 1`,
injectively for the faithful realizations (`k ≠ 0` or the lower vertex for `+`, always for `−`). -/
theorem theorem_1_step_W (HT : SpTensorHighestWeightTheory p) (HP : SpPieriRule p) {s k : ℕ}
    (h : s + k ≤ p) {t : SpTensor p} (ht : t ∈ tensorCellW p s k) :
    ∃ tp ∈ tensorPlusW p s k, ∃ tm ∈ tensorMinusW p s k, ∃ t' ∈ tensorCartanW p s k,
      t = tp + tm + t' ∧ tensorMul p t = tensorMul p tp + tensorMul p tm ∧
      tensorMul p tp ∈ (𝕊).cell (s + 1) (k - 1) ∧ tensorMul p tm ∈ (𝕊).cell (s - 1) k ∧
      (k ≠ 0 ∨ s = p ∧ k = 0 → (tensorMul p tp = 0 ↔ tp = 0)) ∧
      (tensorMul p tm = 0 ↔ tm = 0) :=
  tensorMul_split_W HT HP h ht

/-- **[BDeSELS17, proof of Theorem 1 (a)], p. 16, Schur's lemma** ([3, §4]): two intertwiners from
an irreducible summand `U ⊆ End(S) ⊗ S` into an irreducible cell `C`, the second (`τ`) injective on
`U`, differ by a constant on `U`; so the realizations of `theorem_1_step` are multiples of any
`𝔰𝔭_{2p}(ℂ)`-isomorphism `τ_{i,±}` composed with `π_{i,±}`. -/
theorem theorem_1_schur {U : Submodule ℂ (SpTensor p)} (hU : IsSpTensorIrreducible p U)
    {C : Submodule ℂ (FockSpace (p + p))} (hC : IsSpIrreducible p C)
    {Φ τ : SpTensor p →ₗ[ℂ] FockSpace (p + p)} (hΦ : IsSpTensorIntertwiner p Φ)
    (hτ : IsSpTensorIntertwiner p τ) (hΦC : ∀ t ∈ U, Φ t ∈ C) (hτC : ∀ t ∈ U, τ t ∈ C)
    (hinj : ∀ t ∈ U, τ t = 0 → t = 0) : ∃ a : ℂ, ∀ t ∈ U, Φ t = a • τ t :=
  exists_smul_of_isSpIrreducible hU hC hΦ hτ hΦC hτC hinj

end Fock

section Cells

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-- **[BDeSELS17, p. 11 (i)]**: `∂ = 2(∂_z† − ∂_z)` maps `Sʳ` into `Sʳ⁺¹ ⊕ Sʳ⁻¹`. -/
theorem display_p11_i {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) ∧
      S.spinEuler (S.hDirac F) = (c + 1) • S.hDirac F ∧
      S.spinEuler (S.hDiracDagger F) = (c - 1) • S.hDiracDagger F :=
  ⟨S.dirac_eq, S.spinEuler_hDirac_apply_of_eigen h, S.spinEuler_hDiracDagger_apply_of_eigen h⟩

/-- **[BDeSELS17, p. 11 (ii)]**: on `F = QᵏG ∈ S^{s+2k}_s`, `∂_z F = Qᵏ a + Q^{k+1} b` and
`∂_z† F = −k Q^{k−1} a' + (1 − k/(p − s + 1)) Qᵏ b'` with `a, a' ∈ ker P ∩ Sˢ⁺¹`,
`b, b' ∈ ker P ∩ Sˢ⁻¹`: `∂_z : S^r_s → S^{r+1}_{s−1} ⊕ S^{r+1}_{s+1}`,
`∂_z† : S^r_s → S^{r−1}_{s−1} ⊕ S^{r−1}_{s+1}`. -/
theorem display_p11_ii {s : ℕ} (hs : s ≤ p) {G : M} (hG : S.IsLowest s G) (k : ℕ) :
    (S.IsLowest ((s : ℂ) + 1) (S.splitA s G) ∧ S.IsLowest ((s : ℂ) - 1) (S.splitB s G) ∧
      S.IsLowest ((s : ℂ) + 1) (S.splitAd s G) ∧ S.IsLowest ((s : ℂ) - 1) (S.splitBd G)) ∧
    S.hDirac ((S.wittPair.sympQ ^ k) G) =
      (S.wittPair.sympQ ^ k) (S.splitA s G) + (S.wittPair.sympQ ^ (k + 1)) (S.splitB s G) ∧
    S.hDiracDagger ((S.wittPair.sympQ ^ k) G) =
      (-(k : ℂ)) • (S.wittPair.sympQ ^ (k - 1)) (S.splitAd s G) +
        (1 - (k : ℂ) / ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitBd G) :=
  ⟨⟨S.isLowest_splitA hs hG, S.isLowest_splitB hG, S.isLowest_splitAd hs hG,
    S.isLowest_splitBd hG⟩, S.hDirac_cell k, S.hDiracDagger_cell k⟩

/-- **[BDeSELS17, Lemma 2], p. 11**: with `F`, also `PF` and `QF` are quaternionic monogenic. -/
theorem lemma_2 {F : M} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.wittPair.sympP F) ∧
      S.IsQuaternionicMonogenic (S.wittPair.sympQ F) :=
  ⟨IsQuaternionicMonogenic.sympP S hF, IsQuaternionicMonogenic.sympQ S hF⟩

/-- **[BDeSELS17, (9)], p. 12**: `[P, ∂_z] = −∂_z^J`, `[P, ∂_z†] = 0`, `[P, ∂_z^J] = 0`,
`[P, ∂_z^{†J}] = ∂_z†`, `[Q, ∂_z] = 0`, `[Q, ∂_z†] = ∂_z^{†J}`, `[Q, ∂_z^J] = −∂_z`,
`[Q, ∂_z^{†J}] = 0`. -/
theorem display_9 :
    (S.wittPair.sympP * S.hDirac - S.hDirac * S.wittPair.sympP = -S.twistHDirac (twistJ p) ∧
      S.wittPair.sympP * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympP = 0 ∧
      S.wittPair.sympP * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympP =
        0 ∧
      S.wittPair.sympP * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * S.wittPair.sympP = S.hDiracDagger) ∧
    (S.wittPair.sympQ * S.hDirac - S.hDirac * S.wittPair.sympQ = 0 ∧
      S.wittPair.sympQ * S.hDiracDagger - S.hDiracDagger * S.wittPair.sympQ =
        S.twistHDiracDagger (twistJ p) ∧
      S.wittPair.sympQ * S.twistHDirac (twistJ p) - S.twistHDirac (twistJ p) * S.wittPair.sympQ =
        -S.hDirac ∧
      S.wittPair.sympQ * S.twistHDiracDagger (twistJ p) -
        S.twistHDiracDagger (twistJ p) * S.wittPair.sympQ = 0) :=
  ⟨⟨S.sympP_comm_hDirac, S.sympP_comm_hDiracDagger, S.sympP_comm_twistHDirac,
    S.sympP_comm_twistHDiracDagger⟩, ⟨S.sympQ_comm_hDirac, S.sympQ_comm_hDiracDagger,
    S.sympQ_comm_twistHDirac, S.sympQ_comm_twistHDiracDagger⟩⟩

/-- **[BDeSELS17, Proposition 6], p. 12**: `F = ∑ F^{s+2k}_s` is quaternionic monogenic iff its
symplectic components are. -/
theorem proposition_6 (F : ℕ → ℕ → M)
    (hF : ∀ s ∈ range (p + 1), ∀ k ∈ range (p + 1 - s), S.IsCellValued s k (F s k)) :
    S.IsQuaternionicMonogenic (∑ s ∈ range (p + 1), ∑ k ∈ range (p + 1 - s), F s k) ↔
      ∀ s ∈ range (p + 1), ∀ k ∈ range (p + 1 - s), S.IsQuaternionicMonogenic (F s k) :=
  S.isQuaternionicMonogenic_sum_cells_iff F hF

/-- **[BDeSELS17, Proposition 7], p. 12**, on the left edge `s = r < p`: `∂_z F = 0` implies
`∂_z^J F = 0`, `∂_z^{†J} F = 0` implies `∂_z† F = 0`. -/
theorem proposition_7_left {s : ℕ} {G : M} (hG : S.IsLowest s G) :
    (S.hDirac G = 0 → S.twistHDirac (twistJ p) G = 0) ∧
    (S.twistHDiracDagger (twistJ p) G = 0 → S.hDiracDagger G = 0) :=
  S.prop7_left hG

/-! ### Bounded spinor degrees -/

variable (hB : S.SpinDegreeBounded) {s k : ℕ} {G : M}

include hB

/-- **[BDeSELS17, Proposition 7], p. 12**, inside the triangle and on the upper edge
(`0 ≤ s < r = s + 2k`, `s + k < p`): `∂_z F = 0 ⇔ ∂_z^J F = 0`, `∂_z† F = 0 ⇔ ∂_z^{†J} F = 0`. -/
theorem proposition_7_inner (hG : S.IsLowest s G) (hk : k ≠ 0) (h : s + k < p) :
    (S.hDirac ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) :=
  S.prop7_inner hB hG hk h

/-- **[BDeSELS17, Proposition 7], p. 12**, at `(r, s) = (p, p)`: both equivalences. -/
theorem proposition_7_vertex (hG : S.IsLowest p G) :
    (S.hDirac G = 0 ↔ S.twistHDirac (twistJ p) G = 0) ∧
    (S.hDiracDagger G = 0 ↔ S.twistHDiracDagger (twistJ p) G = 0) :=
  S.prop7_vertex hB hG

/-- **[BDeSELS17, Proposition 7], p. 12**, on the right edge `s = 2p − r`, `p < r` (`s + k = p`):
`∂_z^J F = 0` implies `∂_z F = 0`, `∂_z† F = 0` implies `∂_z^{†J} F = 0`. -/
theorem proposition_7_right (hG : S.IsLowest s G) (h : s + k = p) :
    (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 →
      S.hDirac ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 →
      S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) :=
  S.prop7_right hB hG h

/-- **[BDeSELS17, Corollary 1], pp. 12–13**: for `F` in `S^{s+2k}_s` with `1 ≤ k`, `s + k < p`, or
at `(p, p)`: `∂`-monogenic ⇔ `∂_J`-monogenic ⇔ quaternionic monogenic. -/
theorem corollary_1 (hG : S.IsLowest s G) (h : (k ≠ 0 ∧ s + k < p) ∨ (s = p ∧ k = 0)) :
    (S.dirac ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.twistDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G)) :=
  S.corollary1 hB hG h

/-- **[BDeSELS17, Remark 2], p. 13**: the components `(·)_{s∓}`; on the left edge `∂_z^J F = 0`
gives `(∂_z)₋ F = 0`, `∂_z† F = 0` gives `(∂_z^{†J})₋ F = 0`; on the right edge `∂_z F = 0` gives
`(∂_z^J)₋ F = 0`, `∂_z^{†J} F = 0` gives `(∂_z†)₋ F = 0` (in every cell). -/
theorem remark_2 (hG : S.IsLowest s G) (h : s + k ≤ p) :
    (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.hDirac ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) :=
  S.remark2 hB hG h

/-- **[BDeSELS17, Remark 3 (i)], p. 13**: inside the triangle, sixteen choices of four parts. -/
theorem remark_3_i (hG : S.IsLowest s G) (hk : k ≠ 0) (h : s + k < p) :
    (S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowHigh s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) :=
  S.remark3_inner hB hG hk h

/-- **[BDeSELS17, Remark 3 (ii)], p. 13**: on the left edge (`ker P`), four choices. -/
theorem remark_3_ii (hG : S.IsLowest s G) (h : s < p) :
    (S.rowLow s (S.hDirac G) = 0 ↔ S.rowLow s (S.twistHDirac (twistJ p) G) = 0) ∧
    (S.rowLow s (S.hDiracDagger G) = 0 ↔ S.rowLow s (S.twistHDiracDagger (twistJ p) G) = 0) ∧
    (S.IsQuaternionicMonogenic G ↔
      S.rowLow s (S.hDirac G) = 0 ∧ S.rowHigh s (S.hDirac G) = 0 ∧
      S.rowLow s (S.hDiracDagger G) = 0 ∧
      S.rowHigh s (S.twistHDiracDagger (twistJ p) G) = 0) :=
  S.remark3_left hB hG h

/-- **[BDeSELS17, Remark 3 (iii)], p. 13**: on the right edge (`ker Q`), four choices. -/
theorem remark_3_iii (hG : S.IsLowest s G) (hk : k ≠ 0) (h : s + k = p) :
    (S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) :=
  S.remark3_right hB hG hk h

/-- **[BDeSELS17, Remark 3 (iv)], p. 13**: on the upper edge, two operators, four choices. -/
theorem remark_3_iv (hG : S.IsLowest 0 G) (hk : k ≠ 0) (h : k < p) :
    (S.rowHigh 0 (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh 0 (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowHigh 0 (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh 0 (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.rowHigh 0 (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh 0 (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) :=
  S.remark3_upper hB hG hk h

/-- **[BDeSELS17, Remark 3 (v)], p. 13**: at the lower vertex, two operators, four choices. -/
theorem remark_3_v (hG : S.IsLowest p G) :
    (S.rowLow p (S.hDirac G) = 0 ↔ S.rowLow p (S.twistHDirac (twistJ p) G) = 0) ∧
    (S.rowLow p (S.hDiracDagger G) = 0 ↔ S.rowLow p (S.twistHDiracDagger (twistJ p) G) = 0) ∧
    (S.IsQuaternionicMonogenic G ↔
      S.rowLow p (S.hDirac G) = 0 ∧ S.rowLow p (S.hDiracDagger G) = 0) :=
  S.remark3_lower hB hG

/-- **[BDeSELS17, Remark 3 (vi)], p. 13**: at the left upper vertex no choice. -/
theorem remark_3_vi (hG : S.IsLowest 0 G) :
    S.rowHigh 0 (S.twistHDirac (twistJ p) G) = 0 ∧ S.rowHigh 0 (S.hDiracDagger G) = 0 ∧
    (S.IsQuaternionicMonogenic G ↔
      S.rowHigh 0 (S.hDirac G) = 0 ∧ S.rowHigh 0 (S.twistHDiracDagger (twistJ p) G) = 0) :=
  S.remark3_leftVertex hB hG

/-- **[BDeSELS17, Remark 3 (vii)], p. 13**: at the right upper vertex no choice. -/
theorem remark_3_vii (hG : S.IsLowest 0 G) (hp : p ≠ 0) :
    S.rowHigh 0 (S.hDirac ((S.wittPair.sympQ ^ p) G)) = 0 ∧
    S.rowHigh 0 (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ p) G)) = 0 ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ p) G) ↔
      S.rowHigh 0 (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ p) G)) = 0 ∧
      S.rowHigh 0 (S.hDiracDagger ((S.wittPair.sympQ ^ p) G)) = 0) :=
  S.remark3_rightVertex hB hG hp

/-- **[BDeSELS17, Theorem 1 and (11)], p. 16**: `F` with values in `S^{s+2k}_s` is quaternionic
monogenic iff `D_{1,±} F = 0 = D_{2,±} F`, each Stein–Weiss gradient through any faithful
realization (the identification of a faithful realization with `τπ_{i,±}` pointwise:
`theorem_1_step`, `theorem_1_step_W`, `theorem_1_schur`). -/
theorem theorem_1 (hG : S.IsLowest s G) (h : s + k ≤ p) (c : Fin 2 → Bool → Bool)
    (hc : ∀ i ε, IsFaithfulRealization p s k i ε (c i ε)) :
    S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      ∀ i ε, S.steinWeissRealization s i ε (c i ε) ((S.wittPair.sympQ ^ k) G) = 0 :=
  S.isQuaternionicMonogenic_iff_steinWeiss hB hG h c hc

/-- **[BDeSELS17, §7, cases A, C, F], pp. 16–22**, in every dimension: a function with values in a
cell `S^{2k}_0` of the upper edge is quaternionic monogenic iff it is constant. -/
theorem cases_A_C_F (hG : S.IsLowest 0 G) (hk : k ≤ p) :
    S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      ∀ j, S.dz j ((S.wittPair.sympQ ^ k) G) = 0 ∧ S.dzc j ((S.wittPair.sympQ ^ k) G) = 0 :=
  S.isQuaternionicMonogenic_upper_iff hB hG hk

end Cells

/-- **[BDeSELS17, Proposition 7], p. 12, "but not conversely"**: on the left edge (`S⁰₀`) and on
the right edge (`S^{2p}_0`) the one-sided implications are strict, for every `p ≥ 1`. -/
theorem proposition_7_not_converse {p : ℕ} (hp : 0 < p) :
    ((∃ F, (hPolyFockDW p).IsCellValued 0 0 F ∧ (hPolyFockDW p).twistHDirac (twistJ p) F = 0 ∧
      (hPolyFockDW p).hDirac F ≠ 0) ∧
    (∃ F, (hPolyFockDW p).IsCellValued 0 0 F ∧ (hPolyFockDW p).hDiracDagger F = 0 ∧
      (hPolyFockDW p).twistHDiracDagger (twistJ p) F ≠ 0)) ∧
    ((∃ F, (hPolyFockDW p).IsCellValued 0 p F ∧ (hPolyFockDW p).hDirac F = 0 ∧
      (hPolyFockDW p).twistHDirac (twistJ p) F ≠ 0) ∧
    (∃ F, (hPolyFockDW p).IsCellValued 0 p F ∧
      (hPolyFockDW p).twistHDiracDagger (twistJ p) F = 0 ∧ (hPolyFockDW p).hDiracDagger F ≠ 0)) :=
  ⟨exists_leftEdge_counterexamples hp, exists_rightEdge_counterexamples hp⟩

/-- **[BDeSELS17, Proposition 7] as printed**, p. 12, fails: "`∂_z F = 0` and `∂_z^J F = 0` are
equivalent as long as `0 ≤ s < r`" is false on the right edge (`p = 1`, `S²₀`). -/
theorem proposition_7_printed :
    ¬ ∀ (p s k : ℕ) (F : ExtForms (HZPoly (p + p)) (p + p)), (hPolyFockDW p).IsCellValued s k F →
      0 < k → ((hPolyFockDW p).hDirac F = 0 ↔ (hPolyFockDW p).twistHDirac (twistJ p) F = 0) :=
  fun h => by
    obtain ⟨F, hF, h1, h2⟩ := (exists_rightEdge_counterexamples one_pos).1
    exact h2 ((h 1 0 1 F hF one_pos).1 h1)

/-- **[BDeSELS17, Corollary 1] as printed**, p. 12, fails: "`∂`-monogenic iff `∂_J`-monogenic for
`0 ≤ s < r`" is false on the right edge (`p = 1`, `S²₀`). -/
theorem corollary_1_printed :
    ¬ ∀ (p s k : ℕ) (F : ExtForms (HZPoly (p + p)) (p + p)), (hPolyFockDW p).IsCellValued s k F →
      0 < k → ((hPolyFockDW p).dirac F = 0 ↔ (hPolyFockDW p).twistDirac (twistJ p) F = 0) :=
  fun h => by
    obtain ⟨F, hF, h1, h2⟩ := exists_rightEdge_dirac_counterexample one_pos
    exact h2 ((h 1 0 1 F hF one_pos).1 h1)

/-! ## §6: generalized gradients -/

/-- **[BDeSELS17, Lemma 3], p. 14**: for orthogonal anticommuting complex structures `I`, `J` on
`ℝ^{4p}` there is an orthonormal basis in which they are `I_{4p}`, `J_{4p}`. -/
theorem lemma_3 {p : ℕ} {I J : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (hIo : I ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hJo : J ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I)) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ,
      O * I * Oᵀ = standardComplexStructure (p + p) ∧ O * J * Oᵀ = quaternionicJ p :=
  exists_orthogonal_conj_quaternionicStructure hIo hJo hI hJ hIJ

/-- **[BDeSELS17, Proposition 8], p. 14**: `SO_Q(V) ≅ Sp(p)`. -/
theorem proposition_8 {p : ℕ} {I J : Matrix (Fin 2 × Fin (p + p)) (Fin 2 × Fin (p + p)) ℝ}
    (hIo : I ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hJo : J ∈ Matrix.orthogonalGroup (Fin 2 × Fin (p + p)) ℝ)
    (hI : I * I = -1) (hJ : J * J = -1) (hIJ : I * J = -(J * I)) :
    Nonempty (unitary (Matrix (Fin p) (Fin p) ℍ[ℝ]) ≃*
      ↥(specialOrthogonalJ I ⊓ specialOrthogonalJ J)) :=
  nonempty_symplecticEquiv_specialOrthogonalJ_inf hIo hJo hI hJ hIJ

/-- **[BDeSELS17, Remark 4], p. 15**: `sp(p) ≅ sp_{2p}(ℂ) ∩ u(2p)`. -/
theorem remark_4 {p : ℕ} :
    quaternionicToComplex p '' {A | A + star A = 0} =
      {U | Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0 ∧ Uᴴ = -U} :=
  quaternionicToComplex_image_sp

section SteinWeiss

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-- **[BDeSELS17, Definition 2 and (10)], p. 15**, realized: `D_{2,+}` through `∂_z` (the Witt
vectors of `W†`) and through `∂_z^J` (those of `𝕁W†`), followed by the part in the row `s + 1`;
likewise `D_{2,−}` and, with `∂_z†`, `∂_z^{†J}`, `D_{1,±}`. -/
theorem definition_2 (s : ℕ) :
    (S.steinWeissRealization s 1 true false = S.rowHigh s * S.hDirac ∧
      S.steinWeissRealization s 1 true true = S.rowHigh s * S.twistHDirac (twistJ p) ∧
      S.steinWeissRealization s 1 false false = S.rowLow s * S.hDirac ∧
      S.steinWeissRealization s 1 false true = S.rowLow s * S.twistHDirac (twistJ p)) ∧
    (S.steinWeissRealization s 0 true false = S.rowHigh s * S.hDiracDagger ∧
      S.steinWeissRealization s 0 true true = S.rowHigh s * S.twistHDiracDagger (twistJ p) ∧
      S.steinWeissRealization s 0 false false = S.rowLow s * S.hDiracDagger ∧
      S.steinWeissRealization s 0 false true = S.rowLow s * S.twistHDiracDagger (twistJ p)) :=
  ⟨⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩⟩

end SteinWeiss

/-- **[BDeSELS17, Lemma 6], p. 15**: the common kernel of `D_{1,±}`, `D_{2,±}` does not depend on
the decomposition `V_c = W₁ ⊕ W₂`, given that `π_{1,±} + π_{2,±}` (the projection on the isotypic
component) does not. -/
theorem lemma_6 {E X : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup X] [Module ℂ X]
    {π₁ π₂ π₁' π₂' : E →ₗ[ℂ] X} (h : Disjoint (LinearMap.range π₁) (LinearMap.range π₂))
    (h' : Disjoint (LinearMap.range π₁') (LinearMap.range π₂')) (hsum : π₁ + π₂ = π₁' + π₂') :
    LinearMap.ker π₁ ⊓ LinearMap.ker π₂ = LinearMap.ker π₁' ⊓ LinearMap.ker π₂' :=
  ker_inf_ker_eq_of_add_eq h h' hsum

end CliffordAnalysis.BDeSELS17
