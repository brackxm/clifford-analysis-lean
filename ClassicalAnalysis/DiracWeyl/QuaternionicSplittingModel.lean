/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicSplitting
public import ClassicalAnalysis.DiracWeyl.FockFamilies

/-!
# The Fock model of the quaternionic splitting, and the converses that fail

[BDeSELS17, Proposition 7]. In the Fock realization `fockDiracWeyl S` of the spinor-valued
functions `N ⊗ ⋀ℂ^{2p}` over any Weyl system `S` on `ℝ^{4p}` acting on `N`, the spin-Euler operator
`β = ∑ 𝔣ⱼ†𝔣ⱼ` multiplies the coefficient of `w_K` by `#K ≤ 2p`, so its eigenvalues are among
`0, …, 2p` (`fockDiracWeyl_spinDegreeBounded`). A function killed by every `𝔣ₖ` (the vacuum
`x ⊗ w_∅`) lies in the cell `S⁰₀` (`isCellValued_zero_zero_of_vacuum`), and one killed by every
`𝔣ₖ†` (the top `x ⊗ w_{1⋯2p}`, of degree `2p`) lies in the cell `S^{2p}_0`
(`isCellValued_zero_of_top`).

In the polynomial model `hPolyFockDW p`, the forms `ℂ[z, z^c] ⊗ ⋀ℂ^{2p}`, the edges of the
symplectic cells show that the implications of Proposition 7 do not reverse: for `p ≥ 1` and
`z = z₁`, on the left edge `S⁰₀` the function `z w_∅` has `∂_z^J = 0` but `∂_z ≠ 0`, and `z^c w_∅`
has `∂_z† = 0` but `∂_z^{†J} ≠ 0` (`exists_leftEdge_counterexamples`); on the right edge
`S^{2p}_0` the function `z w_{1⋯2p}` has `∂_z = 0` but `∂_z^J ≠ 0`, and `z^c w_{1⋯2p}` has
`∂_z^{†J} = 0` but `∂_z† ≠ 0` (`exists_rightEdge_counterexamples`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct MvPolynomial

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-- **The vacuum lies in the cell `S⁰₀`**: a vector killed by every `𝔣ₖ` is in `ker P` of spinor
degree `0`. -/
theorem isCellValued_zero_zero_of_vacuum {F : M} (hF : ∀ k, S.witt k F = 0) :
    S.IsCellValued 0 0 F := by
  refine ⟨F, ⟨?_, ?_⟩, by rw [pow_zero, one_apply_eq_self]⟩
  · simp only [GrassmannDualPair.sympP, LinearMap.sum_apply, mul_apply_eq_comp, wittPair_f, hF,
      map_zero, sum_const_zero]
  · simp only [spinEuler, LinearMap.sum_apply, mul_apply_eq_comp, hF, map_zero, sum_const_zero,
      Nat.cast_zero, zero_smul]

/-- **The top has spinor degree `2p`**: `β F = 2p F` for `F` killed by every `𝔣ₖ†`. -/
private theorem spinEuler_of_top {F : M} (hF : ∀ k, S.wittDagger k F = 0) :
    S.spinEuler F = ((p + p : ℕ) : ℂ) • F := by
  have h : ∀ k, S.wittDagger k (S.witt k F) = F := fun k => by
    have := LinearMap.congr_fun (S.witt_mul_wittDagger_add k k) F
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hF, map_zero, zero_add, ite_true,
      one_apply_eq_self] at this
    exact this
  simp only [spinEuler, LinearMap.sum_apply, mul_apply_eq_comp, h, sum_const, card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- **The top lies in the cell `S^{2p}_0`**: when the spinor degrees are `0, …, 2p`, a vector
killed by every `𝔣ₖ†` is `Qᵖ G` with `G ∈ ker P` of degree `0`. -/
theorem isCellValued_zero_of_top (hB : S.SpinDegreeBounded) {F : M}
    (hF : ∀ k, S.wittDagger k F = 0) : S.IsCellValued 0 p F := by
  have hQ : S.wittPair.sympQ F = 0 := by
    simp only [GrassmannDualPair.sympQ, LinearMap.sum_apply, mul_apply_eq_comp, wittPair_fp, hF,
      map_zero, sum_const_zero]
  have h := S.isCellValued_of_sympQ_eq_zero hB (Nat.zero_le p) hQ
    (by rw [Nat.sub_zero]; exact S.spinEuler_of_top hF)
  rwa [Nat.sub_zero] at h

end DiracWeylSystem

/-! ## The Fock realization -/

section Fock

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {n : ℕ}

/-- **`𝔣ₖ` kills the vacuum**: `wₖ*⌋ (x ⊗ w_∅) = 0`. -/
private theorem fockDiracWeyl_witt_tmul_empty (S : WeylSystem (Module.End ℂ N) (n + n)) (k : Fin n)
    (x : N) : (fockDiracWeyl S).witt k (x ⊗ₜ fockBasisC n ∅) = 0 := by
  rw [fockDiracWeyl_witt]
  change x ⊗ₜ extContract (LinearMap.proj k) (fockBasisC n ∅) = 0
  rw [contract_basis, ite_eq_right (Finset.notMem_empty k), tmul_zero]

/-- **`𝔣ₖ†` kills the top**: `wₖ ∧ (x ⊗ w_{1⋯n}) = 0`. -/
private theorem fockDiracWeyl_wittDagger_tmul_univ (S : WeylSystem (Module.End ℂ N) (n + n)) (k : Fin n)
    (x : N) : (fockDiracWeyl S).wittDagger k (x ⊗ₜ fockBasisC n univ) = 0 := by
  rw [fockDiracWeyl_wittDagger]
  change x ⊗ₜ (fockVec k * fockBasisC n univ) = 0
  rw [wedge_basis, ite_eq_left (Finset.mem_univ k), tmul_zero]

/-- **`x ⊗ w_L ≠ 0`** for `x ≠ 0`. -/
private theorem tmul_fockBasisC_ne_zero {x : N} (hx : x ≠ 0) (L : Finset (Fin n)) :
    x ⊗ₜ[ℂ] fockBasisC n L ≠ 0 := by
  intro h
  have := congrFun (congrArg (fockCoeff N n) h) L
  rw [fockCoeff_tmul_basis, Pi.single_eq_same, map_zero, Pi.zero_apply] at this
  exact hx this

/-- **The spinor degrees of the Fock realization are `0, …, 2p`**: `β` multiplies the coefficient
of `w_K` by `#K ≤ 2p`. -/
theorem fockDiracWeyl_spinDegreeBounded {p : ℕ}
    (S : WeylSystem (Module.End ℂ N) (p + p + (p + p))) :
    (fockDiracWeyl S).SpinDegreeBounded := by
  intro c F hF hc
  apply (fockCoeff N (p + p)).injective
  funext K
  have e := congrFun (congrArg (fockCoeff N (p + p)) hF) K
  rw [fockCoeff_fockDiracWeyl_spinEuler, map_smul, Pi.smul_apply, ← sub_eq_zero, ← sub_smul] at e
  have hK : K.card ≤ p + p := K.card_le_univ.trans_eq (Fintype.card_fin _)
  rw [map_zero, Pi.zero_apply]
  exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (hc K.card hK).symm)

end Fock

/-! ## The polynomial model -/

section Poly

/-- **The polynomial spinor-valued functions in the Fock realization**: `ℂ[z, z^c] ⊗ ⋀ℂ^{2p}` on
`ℝ^{4p}`. -/
abbrev hPolyFockDW (p : ℕ) :
    DiracWeylSystem (Module.End ℂ (ExtForms (HZPoly (p + p)) (p + p))) (p + p + (p + p)) :=
  fockDiracWeyl (hPolyWeyl (p + p))

variable {p : ℕ}

/-- **`∂_{zⱼ}` of the polynomial model** is the derivative in the variable `zⱼ`. -/
private theorem hPolyFockDW_dz (j : Fin (p + p)) :
    (hPolyFockDW p).dz j = extR (zVarDer (Fin.castAdd (p + p) j)) := by
  change (1 / 2 : ℂ) • (extR (hPolyD (Fin.castAdd (p + p) j)) -
    Complex.I • extR (hPolyD (Fin.natAdd (p + p) j))) = _
  have h : zVarDer (Fin.castAdd (p + p) j) = (1 / 2 : ℂ) • (hPolyD (Fin.castAdd (p + p) j) -
      Complex.I • hPolyD (Fin.natAdd (p + p) j)) := by
    simp only [hPolyD, Fin.addCases_left, Fin.addCases_right, smul_smul, smul_sub, smul_add]
    match_scalars <;> (ring_nf; norm_num [Complex.I_sq])
  rw [h, map_smul, map_sub, map_smul]

/-- **`∂_{zⱼᶜ}` of the polynomial model** is the derivative in the variable `zⱼᶜ`. -/
private theorem hPolyFockDW_dzc (j : Fin (p + p)) :
    (hPolyFockDW p).dzc j = extR (zVarDer (Fin.natAdd (p + p) j)) := by
  change (1 / 2 : ℂ) • (extR (hPolyD (Fin.castAdd (p + p) j)) +
    Complex.I • extR (hPolyD (Fin.natAdd (p + p) j))) = _
  have h : zVarDer (Fin.natAdd (p + p) j) = (1 / 2 : ℂ) • (hPolyD (Fin.castAdd (p + p) j) +
      Complex.I • hPolyD (Fin.natAdd (p + p) j)) := by
    simp only [hPolyD, Fin.addCases_left, Fin.addCases_right, smul_smul, smul_sub, smul_add]
    match_scalars <;> (ring_nf; norm_num [Complex.I_sq])
  rw [h, map_smul, map_add, map_smul]

private theorem dz_self (j : Fin (p + p)) (w : ExteriorAlgebra ℂ (Fin (p + p) → ℂ)) :
    (hPolyFockDW p).dz j ((X (Fin.castAdd (p + p) j) : HZPoly (p + p)) ⊗ₜ w) = 1 ⊗ₜ w := by
  rw [hPolyFockDW_dz]
  change zVarDer _ (X _) ⊗ₜ w = _
  rw [zVarDer_apply, pderiv_X_self]

private theorem dzc_self (j : Fin (p + p)) (w : ExteriorAlgebra ℂ (Fin (p + p) → ℂ)) :
    (hPolyFockDW p).dzc j ((X (Fin.natAdd (p + p) j) : HZPoly (p + p)) ⊗ₜ w) = 1 ⊗ₜ w := by
  rw [hPolyFockDW_dzc]
  change zVarDer _ (X _) ⊗ₜ w = _
  rw [zVarDer_apply, pderiv_X_self]

/-- **[BDeSELS17, Proposition 7], the converses fail on the left edge `S⁰₀`**: for `p ≥ 1`,
`z₁ w_∅` is in the cell `S⁰₀` with `∂_z^J = 0` and `∂_z ≠ 0`, and `z₁ᶜ w_∅` is in `S⁰₀` with
`∂_z† = 0` and `∂_z^{†J} ≠ 0`. -/
theorem exists_leftEdge_counterexamples (hp : 0 < p) :
    (∃ F, (hPolyFockDW p).IsCellValued 0 0 F ∧ (hPolyFockDW p).twistHDirac (twistJ p) F = 0 ∧
      (hPolyFockDW p).hDirac F ≠ 0) ∧
    (∃ F, (hPolyFockDW p).IsCellValued 0 0 F ∧ (hPolyFockDW p).hDiracDagger F = 0 ∧
      (hPolyFockDW p).twistHDiracDagger (twistJ p) F ≠ 0) := by
  set c0 : Fin (p + p) := Fin.castAdd p ⟨0, hp⟩
  have hv : ∀ x : HZPoly (p + p), ∀ k,
      (hPolyFockDW p).witt k (x ⊗ₜ fockBasisC (p + p) ∅) = 0 := fun x k =>
    fockDiracWeyl_witt_tmul_empty _ k x
  have h1 : (1 : HZPoly (p + p)) ≠ 0 := one_ne_zero
  refine ⟨⟨_, (hPolyFockDW p).isCellValued_zero_zero_of_vacuum (hv _),
    (hPolyFockDW p).twistHDirac_eq_zero_of_vacuum (hv (X (Fin.castAdd (p + p) c0))), fun h => ?_⟩,
    ⟨_, (hPolyFockDW p).isCellValued_zero_zero_of_vacuum (hv _),
    (hPolyFockDW p).hDiracDagger_eq_zero_of_vacuum (hv (X (Fin.natAdd (p + p) c0))), fun h => ?_⟩⟩
  · have := ((hPolyFockDW p).hDirac_eq_zero_iff_of_vacuum (hv _)).1 h c0
    rw [dz_self] at this
    exact tmul_fockBasisC_ne_zero h1 _ this
  · have := ((hPolyFockDW p).twistHDiracDagger_eq_zero_iff_of_vacuum (hv _)).1 h c0
    rw [dzc_self] at this
    exact tmul_fockBasisC_ne_zero h1 _ this

/-- **[BDeSELS17, Proposition 7], the converses fail on the right edge `S^{2p}_0`**: for `p ≥ 1`,
`z₁ w_{1⋯2p}` is in the cell `S^{2p}_0` with `∂_z = 0` and `∂_z^J ≠ 0`, and `z₁ᶜ w_{1⋯2p}` is in
`S^{2p}_0` with `∂_z^{†J} = 0` and `∂_z† ≠ 0`. -/
theorem exists_rightEdge_counterexamples (hp : 0 < p) :
    (∃ F, (hPolyFockDW p).IsCellValued 0 p F ∧ (hPolyFockDW p).hDirac F = 0 ∧
      (hPolyFockDW p).twistHDirac (twistJ p) F ≠ 0) ∧
    (∃ F, (hPolyFockDW p).IsCellValued 0 p F ∧
      (hPolyFockDW p).twistHDiracDagger (twistJ p) F = 0 ∧ (hPolyFockDW p).hDiracDagger F ≠ 0) := by
  set c0 : Fin (p + p) := Fin.castAdd p ⟨0, hp⟩
  have ht : ∀ x : HZPoly (p + p), ∀ k,
      (hPolyFockDW p).wittDagger k (x ⊗ₜ fockBasisC (p + p) univ) = 0 := fun x k =>
    fockDiracWeyl_wittDagger_tmul_univ _ k x
  have hB := fockDiracWeyl_spinDegreeBounded (hPolyWeyl (p + p))
  have h1 : (1 : HZPoly (p + p)) ≠ 0 := one_ne_zero
  refine ⟨⟨_, (hPolyFockDW p).isCellValued_zero_of_top hB (ht _),
    (hPolyFockDW p).hDirac_eq_zero_of_top (ht (X (Fin.castAdd (p + p) c0))), fun h => ?_⟩,
    ⟨_, (hPolyFockDW p).isCellValued_zero_of_top hB (ht _),
    (hPolyFockDW p).twistHDiracDagger_eq_zero_of_top (ht (X (Fin.natAdd (p + p) c0))),
    fun h => ?_⟩⟩
  · have := ((hPolyFockDW p).twistHDirac_eq_zero_iff_of_top (ht _)).1 h c0
    rw [dz_self] at this
    exact tmul_fockBasisC_ne_zero h1 _ this
  · have := ((hPolyFockDW p).hDiracDagger_eq_zero_iff_of_top (ht _)).1 h c0
    rw [dzc_self] at this
    exact tmul_fockBasisC_ne_zero h1 _ this

/-- **[BDeSELS17, Corollary 1], the right edge**: for `p ≥ 1`, `z₁ w_{1⋯2p}` in the cell
`S^{2p}_0` is `∂`-monogenic but not `𝕁[∂]`-monogenic. -/
theorem exists_rightEdge_dirac_counterexample (hp : 0 < p) :
    ∃ F, (hPolyFockDW p).IsCellValued 0 p F ∧ (hPolyFockDW p).dirac F = 0 ∧
      (hPolyFockDW p).twistDirac (twistJ p) F ≠ 0 := by
  set c0 : Fin (p + p) := Fin.castAdd p ⟨0, hp⟩
  have ht : ∀ x : HZPoly (p + p), ∀ k,
      (hPolyFockDW p).wittDagger k (x ⊗ₜ fockBasisC (p + p) univ) = 0 := fun x k =>
    fockDiracWeyl_wittDagger_tmul_univ _ k x
  have hB := fockDiracWeyl_spinDegreeBounded (hPolyWeyl (p + p))
  set F : ExtForms (HZPoly (p + p)) (p + p) :=
    (X (Fin.castAdd (p + p) c0) : HZPoly (p + p)) ⊗ₜ[ℂ] fockBasisC (p + p) univ
  have hβ := (hPolyFockDW p).spinEuler_of_top (ht (X (Fin.castAdd (p + p) c0)))
  have hdzc : (hPolyFockDW p).hDiracDagger F = 0 := by
    refine ((hPolyFockDW p).hDiracDagger_eq_zero_iff_of_top (ht _)).2 fun j => ?_
    rw [hPolyFockDW_dzc]
    change zVarDer _ (X _) ⊗ₜ _ = 0
    rw [zVarDer_apply, pderiv_X_of_ne (by simp [Fin.ext_iff]; omega), zero_tmul]
  refine ⟨F, (hPolyFockDW p).isCellValued_zero_of_top hB (ht _), ?_, fun h => ?_⟩
  · rw [((hPolyFockDW p).dirac_eq_zero_iff_of_eigen hβ)]
    exact ⟨(hPolyFockDW p).hDirac_eq_zero_of_top (ht _), hdzc⟩
  · have h0 := (((hPolyFockDW p).twistDirac_twistJ_eq_zero_iff_of_eigen hβ).1 h).1
    have := ((hPolyFockDW p).twistHDirac_eq_zero_iff_of_top (ht _)).1 h0 c0
    rw [dz_self] at this
    exact tmul_fockBasisC_ne_zero one_ne_zero _ this

end Poly

end ClassicalAnalysis
