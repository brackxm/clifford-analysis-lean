/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianMultivectorForms
public import ClassicalAnalysis.DiracWeyl.HermitianPolynomial

/-!
# The constant scalar form and the flat Kähler potential

[BDeSES08c], [BDeSS11, §5]. In the polynomial forms `ℂ[z, z^c] ⊗ ⋀ℂ^{2n}` (`extFormCalculus` of
`hPolyWeyl`), the constant scalar form `1 ⊗ 1` (`formsVacuum`) is nonzero, killed by the
derivatives and the contractions; so the printed potential `U = ½|z|²` of `Ω = (i/2)∂∂̄U` fails
(`not_lefschetz_eq_del_delBar_halfNormSq`): `(i/2)∂∂̄U = ½Ω`, the potential being `|z|²`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct

namespace ClassicalAnalysis

variable (n : ℕ)

/-- **The polynomial forms on `ℂⁿ`**: `ℂ[z, z^c] ⊗ ⋀ℂ^{2n}`. -/
abbrev polyFormCalculus : FormCalculus (Module.End ℂ (ExtForms (HZPoly n) (n + n))) (n + n) :=
  extFormCalculus (hPolyWeyl n)

/-- **The constant scalar form `1`**. -/
def formsVacuum : ExtForms (HZPoly n) (n + n) := 1 ⊗ₜ 1

theorem formsVacuum_ne_zero : formsVacuum n ≠ 0 := by
  intro h
  have := congrArg (TensorProduct.lid ℂ ℂ ∘ TensorProduct.map
    (MvPolynomial.aeval (fun _ => (0 : ℂ))).toLinearMap
    (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := Fin (n + n) → ℂ)).toLinearMap) h
  simp [formsVacuum] at this

theorem polyFormCalculus_C_vacuum (i : Fin (n + n)) :
    (polyFormCalculus n).C i (formsVacuum n) = 0 := by
  change LinearMap.lTensor _ (extContract _) ((1 : HZPoly n) ⊗ₜ 1) = 0
  rw [LinearMap.lTensor_tmul, extContract, CliffordAlgebra.contractLeft_one, tmul_zero]

theorem polyFormCalculus_D_vacuum (i : Fin (n + n)) :
    (polyFormCalculus n).D i (formsVacuum n) = 0 := by
  change LinearMap.rTensor _ (hPolyD i) ((1 : HZPoly n) ⊗ₜ 1) = 0
  rw [LinearMap.rTensor_tmul]
  have h : ∀ a : Fin (n + n), zVarDer (n := n) a 1 = 0 := fun a => by
    simp [zVarDer]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [hPolyD, Fin.addCases_left, Fin.addCases_right, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, h, add_zero, sub_zero, smul_zero, zero_tmul]

/-- **The printed flat Kähler potential fails**: with `U = ½|z|²`, `Ω ≠ (i/2)∂∂̄U` on the constant
form `1`, for `n ≥ 1`; `(i/2)∂∂̄U = ½Ω` (`del_delBar_halfNormSq_apply`). -/
theorem not_lefschetz_eq_del_delBar_halfNormSq :
    (polyFormCalculus (n + 1)).lefschetz (formsVacuum (n + 1)) ≠
      ((Complex.I / 2) • ((polyFormCalculus (n + 1)).del * (polyFormCalculus (n + 1)).delBar *
        ((1 / 2 : ℂ) • (polyFormCalculus (n + 1)).cliffordSystem.hNormSq))) (formsVacuum (n + 1)) := by
  intro h
  rw [(polyFormCalculus (n + 1)).del_delBar_halfNormSq_apply (polyFormCalculus_D_vacuum _)] at h
  have h0 : (polyFormCalculus (n + 1)).lefschetz (formsVacuum (n + 1)) = 0 := by
    have : (1 / 2 : ℂ) • (polyFormCalculus (n + 1)).lefschetz (formsVacuum (n + 1)) = 0 := by
      rw [← sub_eq_zero.2 h]; module
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have := (polyFormCalculus (n + 1)).C_C_lefschetz_apply (polyFormCalculus_C_vacuum _) 0
  rw [h0, map_zero, map_zero] at this
  exact formsVacuum_ne_zero _ this.symm

end ClassicalAnalysis
