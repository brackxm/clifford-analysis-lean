/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorHoweHarmonics
public import CliffordAnalysis.Hermitian.PolynomialFischer

/-!
# The components `S^{1,5}_{2,1}` and `S^{1,6}_{2,1}` meet

[BDeSELS18, Theorem 3, p. 14] states that the sixteen components `S^{r,α}_{a,b}` of
`H^S_{a,b} ⊗ 𝕊^r_r` form a direct sum (8). The two components `S^{r,5}_{a,b}`, `S^{r,6}_{a,b}`
have the same source `S^r_{a−1,b−1}`; the proof on p. 17 separates them by the matrix of
`∂_z†∂_z`, `∂_z^{†J}∂_z^J`, singular only for `r = p` or `a = b` ("otherwise
`S^r_{a−1,b−1} = 0`"). The determinant also vanishes for `r = b = 1` (`ospGram_one_one`), and
there the source `S¹_{a−1,0}` is not zero. In `ℂ_{4p}`-valued polynomials
(`𝔊 = complexEucGens`, Fischer form of `cliffordCBasis`), with the vacuum `I` (`hermIdem`) and
`c` the first complex index (`Fin.castAdd p 0`):

* `s = z_c 𝔣_c† I` is a nonzero vector of `S¹_{1,0}` (`counterexampleVec_ne_zero`,
  `counterexampleVec_mem_ospCellS`);
* for `p ≥ 2`, `∂_z†∂_z S^{1,5}_{2,1} s = ospGram55 · s` with
  `ospGram55 = 16(p−1)(p+1)/(3(2p+1)) ≠ 0` (`ospGram55_two_one_one`), so `S^{1,5}_{2,1} s ≠ 0`
  (`ospWordExpr_five_counterexampleVec_ne_zero`), and `S^{1,5}_{2,1} s = −2 S^{1,6}_{2,1} s =
  S^{1,6}_{2,1}(−2s)` (`ospWordExpr_five_eq_of_one_one`): a nonzero vector in both components
  (`exists_ne_zero_mem_ospSummand_five_six`);
* **for `p ≥ 2` the sum (8) of [BDeSELS18, Theorem 3] at `r = b = 1`, `a = 2` is not direct**
  (`not_iSupIndep_ospSummand_one_two_one`);
* for `p = 1` the matrix vanishes at `(r, a, b) = (1, 2, 1)`, both components are `0`
  (`ospSummand_five_six_eq_bot_of_p_one`), and the sum there is direct
  (`iSupIndep_ospSummand_one_two_one_of_p_one`);
* the same vector `s ∈ S¹_{1,0} ⊆ K¹_{1,0}` refutes the directness of [BDeSELS18, Lemma 3] at
  `r = 0`, `a = b = 1`, for every `p ≥ 1`: `z^{†J} s ∈ z K¹_{0,1}` (`howeK_one_zero_ne_bot`,
  `not_iSupIndep_howeKPiece_zero_one_one`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {p : ℕ}

/-- The complex index `c = 1` of the paper, the first of the first pair `(castAdd j, natAdd j)`. -/
def counterexampleIdx (hp : 0 < p) : Fin (p + p) := Fin.castAdd p ⟨0, hp⟩

/-- **`s = z_c 𝔣_c† I`**, a vector of `S¹_{1,0}` in `ℂ_{4p}`-valued polynomials. -/
def counterexampleVec (hp : 0 < p) :
    HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (p + p + (p + p))) (p + p) :=
  X (Fin.castAdd (p + p) (counterexampleIdx hp)) ⊗ₜ
    ((complexEucGens (p + p + (p + p))).wittDagger (counterexampleIdx hp) *
      (complexEucGens (p + p + (p + p))).hermIdem)

private theorem witt_mul_wittDagger_hermIdem (k c : Fin (p + p)) :
    (complexEucGens (p + p + (p + p))).witt k *
        ((complexEucGens (p + p + (p + p))).wittDagger c *
          (complexEucGens (p + p + (p + p))).hermIdem) =
      if k = c then (complexEucGens (p + p + (p + p))).hermIdem else 0 := by
  rw [← mul_assoc,
    eq_sub_of_add_eq ((complexEucGens (p + p + (p + p))).witt_mul_wittDagger_add k c), sub_mul,
    mul_assoc, CliffordGens.witt_mul_hermIdem, mul_zero, sub_zero]
  split_ifs <;> simp

private theorem eq_zero_of_tmul_eq_zero' {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
    {q : HZPoly n} {v : A} (hv : v ≠ 0) (h : q ⊗ₜ[ℂ] v = 0) : q = 0 := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ A, ℓ v ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 hc)
  have e := congrArg (fun y => TensorProduct.rid ℂ (HZPoly n) (ℓ.lTensor _ y)) h
  simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at e
  exact (smul_eq_zero.1 e).resolve_left hℓ

/-- `s ≠ 0`. -/
theorem counterexampleVec_ne_zero (hp : 0 < p) : counterexampleVec hp ≠ 0 := by
  intro h
  have hw : (complexEucGens (p + p + (p + p))).wittDagger (counterexampleIdx hp) *
      (complexEucGens (p + p + (p + p))).hermIdem ≠ 0 := by
    intro h0
    have := witt_mul_wittDagger_hermIdem (counterexampleIdx hp) (counterexampleIdx hp)
    rw [h0, mul_zero] at this
    exact hermIdem_ne_zero (by simpa using this.symm)
  exact X_ne_zero _ (eq_zero_of_tmul_eq_zero' hw h)

/-- **`s = z_c 𝔣_c† I ∈ S¹_{1,0}`**: bidegree `(1, 0)`, values in `ker P ∩ 𝕊¹`, killed by
`∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}` and `𝓔`. -/
theorem counterexampleVec_mem_ospCellS (hp : 0 < p) :
    counterexampleVec hp ∈ ospCellS (complexEucGens (p + p + (p + p))) 1 1 0 := by
  have hc : counterexampleIdx hp = Fin.castAdd p ⟨0, hp⟩ := rfl
  simp only [ospCellS, quatMonIn, cellPoly, quatMonPoly, Submodule.mem_inf, LinearMap.mem_ker,
    Module.End.mem_eigenspace_iff]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact monomial_tmul_mem_hPolyHom (by rw [degZ_single_castAdd]; norm_num)
      (by rw [degZc_single_castAdd]; norm_num) 1 _
  · rw [DiracWeylSystem.sympP_eq]
    simp only [counterexampleVec, LinearMap.sum_apply, mul_apply_eq_comp, hPolyDW_witt,
      coefOp_tmul, witt_mul_wittDagger_hermIdem, mul_ite, mul_zero,
      CliffordGens.witt_mul_hermIdem, ite_self,
      tmul_zero, Finset.sum_const_zero]
  · rw [spinEuler_hPolyDW]
    simp only [counterexampleVec, coefOp_tmul, CliffordGens.spinElt, Finset.sum_mul, mul_assoc,
      witt_mul_wittDagger_hermIdem, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true,
      Nat.cast_one, one_smul]
  · simp only [DiracWeylSystem.hDirac, counterexampleVec, LinearMap.sum_apply,
      mul_apply_eq_comp, hPolyDW_wittDagger, dz_hPolyDW, hzPolyOp_tmul, coefOp_tmul,
      zVarDer_apply, pderiv_X]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = counterexampleIdx hp
    · subst hj
      rw [← mul_assoc, CliffordGens.wittDagger_mul_self, zero_mul, tmul_zero]
    · have hne : Fin.castAdd (p + p) (counterexampleIdx hp) ≠ Fin.castAdd (p + p) j :=
        fun h => hj ((CliffordGens.castAdd_eq_castAdd_iff _ _).1 h).symm
      simp only [Pi.single_apply, hne, ↓reduceIte, zero_tmul]
  · simp only [DiracWeylSystem.hDiracDagger, counterexampleVec, LinearMap.sum_apply,
      mul_apply_eq_comp, dzc_hPolyDW, hzPolyOp_tmul, zVarDer_apply, pderiv_X, Pi.single_apply,
      CliffordGens.castAdd_ne_natAdd, ↓reduceIte, zero_tmul, map_zero, Finset.sum_const_zero]
  · rw [DiracWeylSystem.twistHDirac_twistJ]
    simp only [counterexampleVec, hc, LinearMap.sum_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, hPolyDW_witt, dz_hPolyDW, hzPolyOp_tmul, coefOp_tmul, zVarDer_apply,
      pderiv_X, Pi.single_apply, witt_mul_wittDagger_hermIdem,
      CliffordGens.castAdd_eq_castAdd_iff, CliffordGens.castAdd_ne_natAdd,
      CliffordGens.natAdd_ne_castAdd, ↓reduceIte, zero_tmul, tmul_zero, map_zero, sub_self,
      Finset.sum_const_zero]
  · rw [DiracWeylSystem.twistHDiracDagger_twistJ]
    simp only [counterexampleVec, LinearMap.sum_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      dzc_hPolyDW, hzPolyOp_tmul, zVarDer_apply, pderiv_X, Pi.single_apply,
      CliffordGens.castAdd_ne_natAdd, ↓reduceIte, zero_tmul, map_zero, sub_self,
      Finset.sum_const_zero]
  · rw [← hPolyDW_sympE (complexEucGens (p + p + (p + p)))]
    simp only [DiracWeylSystem.sympE, counterexampleVec, LinearMap.sum_apply,
      LinearMap.sub_apply, mul_apply_eq_comp, dzc_hPolyDW, hzPolyOp_tmul, zVarDer_apply,
      pderiv_X, Pi.single_apply, CliffordGens.castAdd_ne_natAdd, ↓reduceIte, zero_tmul,
      map_zero, sub_self, Finset.sum_const_zero]

/-! ## The components `S^{1,5}_{2,1}` and `S^{1,6}_{2,1}` -/

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {q : ℕ} (𝔊 : CliffordGens A (q + q + (q + q)))

/-- The components of the source `S¹_{1,0}` of `S^{1,α}_{2,1}`, `α = 5, 6`. -/
private theorem ospSummand_eq_map {α : Fin 16} (hα : ospShift α = (0, -1, -1)) :
    ospSummand 𝔊 1 2 1 α = (ospCellS 𝔊 1 1 0).map (ospWordOp 𝔊 α 2 1 1) := by
  simp only [ospSummand, hα]
  norm_num

end Model

private theorem hA_two_one : (2 : ℂ) - 1 + 2 ≠ 0 := by norm_num

private theorem hP_one (p : ℕ) : (p : ℂ) - 1 + 2 ≠ 0 := by
  rw [show (p : ℂ) - 1 + 2 = ((p + 1 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero p)

private theorem hL_two_one (p : ℕ) : 2 * (p : ℂ) + 2 + 1 - 2 ≠ 0 := by
  rw [show 2 * (p : ℂ) + 2 + 1 - 2 = ((2 * p + 1 : ℕ) : ℂ) by push_cast; ring]
  exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)

private theorem isOspCellVec_counterexampleVec (hp : 0 < p) :
    (hPolyDW (complexEucGens (p + p + (p + p)))).IsOspCellVec 1 (2 - 1) (1 - 1)
      (counterexampleVec hp) := by
  have := isOspCellVec_of_mem_ospCellS (counterexampleVec_mem_ospCellS hp)
  norm_num at this ⊢
  exact this

/-- `∂_z†∂_z S^{1,5}_{2,1} = 16(p−1)(p+1)/(3(2p+1))` on `S¹_{1,0}`. -/
theorem ospGram55_two_one_one (p : ℕ) :
    DiracWeylSystem.ospGram55 p 2 1 1 =
      16 * ((p : ℂ) - 1) * ((p : ℂ) + 1) ^ 2 / (3 * ((p : ℂ) + 1) * (2 * p + 1)) := by
  rw [DiracWeylSystem.ospGram55, DiracWeylSystem.ospGramDen]
  congr 1 <;> ring

private theorem ospGram55_two_one_one_ne_zero (hp : 1 < p) : DiracWeylSystem.ospGram55 p 2 1 1 ≠ 0 := by
  rw [ospGram55_two_one_one]
  have h1 : (p : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hp.ne')
  have h2 : (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
  have h3 : 2 * (p : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * p)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h1) (pow_ne_zero _ h2))
    (mul_ne_zero (mul_ne_zero (by norm_num) h2) h3)

/-- **`S^{1,5}_{2,1} s ≠ 0`** for `p ≥ 2`: `∂_z†∂_z S^{1,5}_{2,1} s = ospGram55 · s` with
`ospGram55 ≠ 0`. -/
theorem ospWordExpr_five_counterexampleVec_ne_zero (hp : 1 < p) :
    (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr 5 2 1 1
      (counterexampleVec (Nat.zero_lt_of_lt hp)) ≠ 0 := by
  intro h
  have g := (hPolyDW (complexEucGens (p + p + (p + p)))).hDiracDagger_hDirac_ospWordExpr_five
    (isOspCellVec_counterexampleVec (Nat.zero_lt_of_lt hp)) hA_two_one (hP_one p) (hL_two_one p)
  simp only [Module.End.smul_def] at g
  rw [h, map_zero] at g
  exact counterexampleVec_ne_zero _
    ((smul_eq_zero.1 g.symm).resolve_left (ospGram55_two_one_one_ne_zero hp))

/-- **`S^{1,5}_{2,1} s = S^{1,6}_{2,1}(−2s)`** (`ospWordExpr_five_eq_of_one_one`). -/
theorem ospWordExpr_five_counterexampleVec_eq_six (hp : 0 < p) :
    (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr 5 2 1 1 (counterexampleVec hp) =
      (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr 6 2 1 1
        ((-2 : ℂ) • counterexampleVec hp) := by
  have h := ospWordExpr_five_eq_of_one_one (cliffordCBasis (p + p + (p + p)))
    (basisInner_complexEucGens (n := p + p)) (isOspCellVec_counterexampleVec hp) hA_two_one
    (hP_one p) (hL_two_one p)
  rw [h, map_smul]
  exact (neg_smul _ _).symm

/-- **`S^{1,6}_{2,1} s ≠ 0`** for `p ≥ 2`. -/
theorem ospWordExpr_six_counterexampleVec_ne_zero (hp : 1 < p) :
    (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr 6 2 1 1
      (counterexampleVec (Nat.zero_lt_of_lt hp)) ≠ 0 := by
  intro h
  apply ospWordExpr_five_counterexampleVec_ne_zero hp
  rw [ospWordExpr_five_counterexampleVec_eq_six, map_smul, h, smul_zero]

/-- **A nonzero vector in both `S^{1,5}_{2,1}` and `S^{1,6}_{2,1}`** for `p ≥ 2`:
`S^{1,5}_{2,1} s`. -/
theorem exists_ne_zero_mem_ospSummand_five_six (hp : 1 < p) :
    ∃ x, x ≠ 0 ∧ x ∈ ospSummand (complexEucGens (p + p + (p + p))) 1 2 1 5 ∧
      x ∈ ospSummand (complexEucGens (p + p + (p + p))) 1 2 1 6 := by
  have hs := counterexampleVec_mem_ospCellS (Nat.zero_lt_of_lt hp)
  refine ⟨_, ospWordExpr_five_counterexampleVec_ne_zero hp, ?_, ?_⟩
  · rw [ospSummand_eq_map _ (by decide)]
    exact ⟨_, hs, rfl⟩
  · rw [ospSummand_eq_map _ (by decide), ospWordExpr_five_counterexampleVec_eq_six]
    exact ⟨_, Submodule.smul_mem _ _ hs, rfl⟩

/-- **[BDeSELS18, Theorem 3], the directness of (8), fails at `r = b = 1`** for `p ≥ 2`: the
components `S^{1,5}_{2,1}` and `S^{1,6}_{2,1}` of the source `S¹_{1,0}` meet in
`S^{1,5}_{2,1} s ≠ 0`, `s = z_c 𝔣_c† I`. The proof on p. 17 separates them by the matrix of
`∂_z†∂_z`, `∂_z^{†J}∂_z^J`, which is singular at `r = b = 1` (`ospGram_one_one`); its "otherwise
`S^r_{a−1,b−1} = 0`" fails there, `s ∈ S¹_{1,0}`. The corrected directness is
`iSupIndep_ospSummandCorr`. For `p = 1` (where `r = p`) the sum at `(1, 2, 1)` is direct
(`iSupIndep_ospSummand_one_two_one_of_p_one`). -/
theorem not_iSupIndep_ospSummand_one_two_one (hp : 1 < p) :
    ¬ iSupIndep (ospSummand (complexEucGens (p + p + (p + p))) 1 2 1) := by
  intro h
  obtain ⟨x, hx0, h5, h6⟩ := exists_ne_zero_mem_ospSummand_five_six hp
  have hd : Disjoint (ospSummand (complexEucGens (p + p + (p + p))) 1 2 1 5)
      (ospSummand (complexEucGens (p + p + (p + p))) 1 2 1 6) :=
    h.pairwiseDisjoint (by decide)
  exact hx0 (Submodule.disjoint_def.1 hd x h5 h6)

/-! ## `p = 1` -/

/-- **For `p = 1` both components `S^{1,5}_{2,1}`, `S^{1,6}_{2,1}` vanish**: the matrix of
`∂_z†∂_z`, `∂_z^{†J}∂_z^J` is `0` at `(p, r, a, b) = (1, 1, 2, 1)`. -/
theorem ospSummand_five_six_eq_bot_of_p_one (hp : p = 1) :
    ospSummand (complexEucGens (p + p + (p + p))) 1 2 1 5 = ⊥ ∧
      ospSummand (complexEucGens (p + p + (p + p))) 1 2 1 6 = ⊥ := by
  have g55 : DiracWeylSystem.ospGram55 p 2 1 1 = 0 := by
    simp only [DiracWeylSystem.ospGram55, DiracWeylSystem.ospGramDen, hp]; norm_num
  have g56 : DiracWeylSystem.ospGram56 p 2 1 1 = 0 := by
    simp only [DiracWeylSystem.ospGram56, DiracWeylSystem.ospGramDen, hp]; norm_num
  have g66 : DiracWeylSystem.ospGram66 p 2 1 1 = 0 := by
    simp only [DiracWeylSystem.ospGram66, DiracWeylSystem.ospGramDen, hp]; norm_num
  have key : ∀ F ∈ ospCellS (complexEucGens (p + p + (p + p))) 1 1 0, ∀ u w : ℂ,
      u • (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr 5 2 1 1 • F +
        w • (hPolyDW (complexEucGens (p + p + (p + p)))).ospWordExpr 6 2 1 1 • F = 0 := by
    intro F hF u w
    have hs := isOspCellVec_of_mem_ospCellS hF
    norm_num at hs
    exact ospWordExpr_five_six_comb_eq_zero (cliffordCBasis (p + p + (p + p)))
      (basisInner_complexEucGens (n := p + p)) (a := 2) (c := 1) (r := 1)
      (by norm_num; exact hs) hA_two_one (hP_one p) (hL_two_one p)
      (by rw [g55, g56]; ring) (by rw [g56, g66]; ring)
  refine ⟨?_, ?_⟩ <;> rw [ospSummand_eq_map _ (by decide), eq_bot_iff] <;>
    rintro _ ⟨F, hF, rfl⟩ <;> rw [Submodule.mem_bot]
  · have h := key F hF 1 0
    simp only [one_smul, zero_smul, add_zero] at h
    exact h
  · have h := key F hF 0 1
    simp only [one_smul, zero_smul, zero_add] at h
    exact h

/-- **For `p = 1` the components at `(r, a, b) = (1, 2, 1)` are independent**: the sum that
`not_iSupIndep_ospSummand_one_two_one` refutes for `p ≥ 2` is direct for `p = 1`. -/
theorem iSupIndep_ospSummand_one_two_one_of_p_one (hp : p = 1) :
    iSupIndep (ospSummand (complexEucGens (p + p + (p + p))) 1 2 1) := by
  have h := iSupIndep_ospSummandCorr (cliffordCBasis (p + p + (p + p)))
    (basisInner_complexEucGens (n := p + p)) (by omega) (r := 1) (a := 2) (c := 1) (by omega)
    (by norm_num)
  convert h using 1
  funext α
  unfold ospSummandCorr
  split_ifs with hα
  · rw [hα.1]; exact (ospSummand_five_six_eq_bot_of_p_one hp).2
  · rfl

/-! ## [BDeSELS18, Lemma 3] at `r = 0` -/

/-- **`K¹_{1,0} ≠ 0`**: it contains `s = z_c 𝔣_c† I ∈ S¹_{1,0}`. -/
theorem howeK_one_zero_ne_bot (hp : 0 < p) :
    howeK (complexEucGens (p + p + (p + p))) 1 0 1 ≠ ⊥ := by
  intro h
  have hs := counterexampleVec_mem_ospCellS hp
  rw [ospCellS_eq_howeK_inf] at hs
  have h0 := (Submodule.mem_inf.1 hs).1
  rw [Nat.cast_one, h, Submodule.mem_bot] at h0
  exact counterexampleVec_ne_zero hp h0

/-- **[BDeSELS18, Lemma 3], the directness at `r = 0`, as printed, is false**: for every `p ≥ 1`
the four summands of `H⁰_{1,1}` are not independent, `z^{†J} K¹_{1,0}` meeting `z K¹_{0,1}`
(the printed proof drops `z K¹_{a−1,b}` from `K⁰_{a,b} = 0` for `a ≥ 1`). -/
theorem not_iSupIndep_howeKPiece_zero_one_one (hp : 0 < p) :
    ¬ iSupIndep (howeKPiece (complexEucGens (p + p + (p + p))) 1 1 0) :=
  iSupIndep_howeKPiece_printed le_rfl le_rfl (by simpa using howeK_one_zero_ne_bot hp)

/-- [BDeSELS16, Theorem 4] as printed, in the form of its key file, refuted for `p ≥ 2`. -/
theorem not_iSupIndep_howePiece_of_shift_printed {p : ℕ} (hp : 1 < p) (shift : Fin 16 → ℤ × ℤ × ℤ)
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
    ¬ iSupIndep piece := fun h => not_iSupIndep_ospSummand_one_two_one hp <| by
  convert h.comp (f := fun α : Fin 16 => (1, 2, 1, α, 0, 0, 0)) (fun _ _ e => by simpa using e)
    using 1
  funext α
  simp only [Function.comp_apply, hpiece, ospSummand, ospWordOp, pow_zero, Module.End.one_eq_id,
    Submodule.map_id, hshift, ospShift]
  split_ifs <;> first | rfl | (exfalso; omega)

end CliffordAnalysis
