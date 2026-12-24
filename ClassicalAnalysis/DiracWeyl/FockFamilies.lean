/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianComplexForms
public import ClassicalAnalysis.DiracWeyl.HermitianConjugatePair
public import ClassicalAnalysis.SeveralComplex.SmoothFamilies
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# The spinor-valued functions in the Fock basis, and the Poincaré lemmata for `∂_z`, `∂_z†`

The fourth step of the `∂̄`-problem. In the Fock realization of the spinor space
`𝕊ₙ = ⋀†(𝔣₁†, …, 𝔣ₙ†) I ≅ ⋀ℂⁿ` (`fockDiracWeyl`, `𝔣ⱼ† = wⱼ ∧`, `𝔣ⱼ = wⱼ*⌋`), a spinor-valued
function `F = ∑_K F_K 𝔣†_K I` is its family of coefficients in the basis
`w_K = w_{k₁} ∧ ⋯ ∧ w_{k_r}` (`k₁ < ⋯ < k_r`, mathlib's `Basis.ExteriorAlgebra`):

* `wedge_basis` — `w_j ∧ w_K = ε(j, K ∪ j) w_{K ∪ j}` for `j ∉ K`, `0` for `j ∈ K`, with the
  Koszul sign `ε(j, L) = (−1)^{#{i ∈ L, i < j}}`; `contract_basis` — `w_j*⌋ w_K = ε(j, K) w_{K ∖ j}`
  for `j ∈ K`, `0` otherwise;
* `fockCoeff` — the coefficients, `N ⊗ ⋀ℂⁿ ≃ (Finset (Fin n) → N)`, under which `wⱼ ∧`, `wⱼ*⌋`
  and the operators on `N` become `kWedge j`, `kContr j` and `famL` of `KoszulFamilies.lean`
  (`fockCoeff_wedge`, `fockCoeff_contract`, `fockCoeff_extR`);
* for the smooth functions on an open `U ⊆ ℂⁿ` (`smoothWeylOn U`): **the Hermitean Dirac operators
  in the Fock basis**, `∂_z = ∑ wⱼ ∧ ∂_{zⱼ}` and `∂_z† = ∑ wⱼ*⌋ ∂_{z̄ⱼ}` (`fockCoeff_hDirac`,
  `fockCoeff_hDiracDagger`), and the spinor degree `∑ 𝔣ⱼ†𝔣ⱼ = #K` (`fockCoeff_spinEuler`, for any
  Weyl system `fockCoeff_fockDiracWeyl_spinEuler`);
* **[BDeSLS13, Theorems 7 and 7']** on a `U` where the `∂̄`-problem is solvable and `Δ` is onto:
  an `𝕊ₙ^{(r)}`-valued `F`, `r ≥ 1`, with `∂_z F = 0` is `∂_z G` with `∂_z† G = 0`, `G` of degree
  `r − 1` (`exists_hDirac_eq_hDiracDagger_eq_zero`); with `∂_z† F = 0`, `r < n`, it is `∂_z† G` with
  `∂_z G = 0`, `G` of degree `r + 1` (`exists_hDiracDagger_eq_hDirac_eq_zero`);
* **[BDeSLS13, Corollaries 1–3]**: the chains of primitives `F₀ ← F₁ ← F₂ ← ⋯` of `∂_z`, `∂_z†`
  alternately, of degrees `r`, `r − 1`, `r`, … (`exists_hDirac_chain`), the dual chain
  (`exists_hDiracDagger_chain`), and for `M₀` Hermitean monogenic an `H` with `(∂_z∂_z†)^k H = M₀`,
  `(∂_z†∂_z)^k H = −M₀`, `(∂_z∂_z† + ∂_z†∂_z)^k H = 0` (`exists_polyharmonic_primitive`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct TopologicalSpace Finset

namespace ClassicalAnalysis

open SeveralComplex

/-! ## The sign of `w_j ∧ w_K` -/

section Sign

variable {n : ℕ}

/-- The basis `w_K` of `⋀ℂⁿ`. -/
def fockBasisC (n : ℕ) : Module.Basis (Finset (Fin n)) ℂ (ExteriorAlgebra ℂ (Fin n → ℂ)) :=
  (Pi.basisFun ℂ (Fin n)).ExteriorAlgebra

/-- `wⱼ`. -/
abbrev fockVec (j : Fin n) : ExteriorAlgebra ℂ (Fin n → ℂ) := ExteriorAlgebra.ι ℂ (Pi.single j 1)

/-- **`w_K = w_{k₁} ∧ ⋯ ∧ w_{k_r}`**, `k₁ < ⋯ < k_r`. -/
private theorem fockBasisC_eq_prod (K : Finset (Fin n)) :
    fockBasisC n K = ((K.sort).map fockVec).prod := by
  rw [fockBasisC, ExteriorAlgebra.basis_apply_ofCard _ (rfl : K.card = K.card),
    ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply, Pi.basisFun_apply]
  rfl

private theorem prod_eq_zero_of_mem (j : Fin n) :
    ∀ l : List (Fin n), j ∈ l → fockVec j * (l.map fockVec).prod = 0
  | [], h => absurd h List.not_mem_nil
  | a :: l, h => by
    rw [List.map_cons, List.prod_cons]
    by_cases hja : j = a
    · subst hja; rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
    · have hl : j ∈ l := (List.mem_cons.1 h).resolve_left hja
      rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul,
        mul_assoc, prod_eq_zero_of_mem j l hl, mul_zero, neg_zero]

private theorem prod_insert (j : Fin n) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) → j ∉ l →
      fockVec j * (l.map fockVec).prod =
        ((-1 : ℂ) ^ (l.filter (· < j)).length) • ((l.orderedInsert (· ≤ ·) j).map fockVec).prod
  | [], _, _ => by simp
  | a :: l, hl, hj => by
    have hja : j ≠ a := fun h => hj (h ▸ List.mem_cons_self)
    have hjl : j ∉ l := fun h => hj (List.mem_cons_of_mem a h)
    have hl' := (List.pairwise_cons.1 hl)
    rw [List.orderedInsert_cons]
    by_cases hle : j ≤ a
    · have hlt : j < a := lt_of_le_of_ne hle hja
      have hf : (a :: l).filter (· < j) = [] := List.filter_eq_nil_iff.2 fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · simp [not_lt.2 hle]
        · simp [not_lt.2 (hlt.trans (hl'.1 x hx)).le]
      simp [hle, hf]
    · have hlt : a < j := lt_of_not_ge hle
      rw [ite_eq_right hle, List.filter_cons_of_pos (by simpa using hlt), List.length_cons,
        List.map_cons,
        List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _), neg_mul, mul_assoc,
        prod_insert j l hl'.2 hjl, mul_smul_comm, pow_succ, mul_neg_one, neg_smul]

/-- **`w_j ∧ w_K = ε(j, K ∪ j) w_{K ∪ j}`** for `j ∉ K`, `0` for `j ∈ K`. -/
theorem wedge_basis (j : Fin n) (K : Finset (Fin n)) :
    fockVec j * fockBasisC n K =
      if j ∈ K then 0 else koszulSign j (insert j K) • fockBasisC n (insert j K) := by
  rw [fockBasisC_eq_prod]
  split_ifs with hj
  · exact prod_eq_zero_of_mem j _ ((Finset.mem_sort _).2 hj)
  have hpw : (K.sort).Pairwise (· < ·) := (Finset.sortedLT_sort K).pairwise
  rw [prod_insert j _ hpw (fun h => hj ((Finset.mem_sort _).1 h)), fockBasisC_eq_prod]
  have hs : (K.sort).orderedInsert (· ≤ ·) j = (insert j K).sort := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) ((Finset.pairwise_sort K _).orderedInsert j)
      (Finset.pairwise_sort _ _) ?_
    refine ((List.perm_orderedInsert _ j _).trans ?_)
    refine (List.perm_ext_iff_of_nodup ?_ (Finset.sort_nodup _ _)).2 fun x => ?_
    · exact List.nodup_cons.2 ⟨fun h => hj ((Finset.mem_sort _).1 h), Finset.sort_nodup _ _⟩
    · simp
  have hc : ((K.sort).filter (· < j)).length = (K.filter (· < j)).card := by
    rw [← List.toFinset_card_of_nodup ((Finset.sort_nodup _ _).filter _), List.toFinset_filter,
      Finset.sort_toFinset]
    rfl
  rw [hs, hc, koszulSign, Finset.filter_insert]
  simp

/-- `w_j*⌋ w_K = 0` for `j ∉ K`. -/
private theorem contract_prod_eq_zero (j : Fin n) :
    ∀ l : List (Fin n), j ∉ l → extContract (LinearMap.proj j) ((l.map fockVec).prod) = 0
  | [], _ => by simp [extContract]
  | a :: l, h => by
    have hja : j ≠ a := fun e => h (e ▸ List.mem_cons_self)
    rw [List.map_cons, List.prod_cons, extContract, fockVec,
      show ExteriorAlgebra.ι ℂ (Pi.single a (1 : ℂ)) =
        CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin n → ℂ)) (Pi.single a 1) from rfl,
      CliffordAlgebra.contractLeft_ι_mul]
    have ih := contract_prod_eq_zero j l fun e => h (List.mem_cons_of_mem a e)
    rw [extContract] at ih
    rw [ih, mul_zero, sub_zero, LinearMap.proj_apply, Pi.single_eq_of_ne hja, zero_smul]

/-- **`w_j*⌋ w_K = ε(j, K) w_{K ∖ j}`** for `j ∈ K`, `0` for `j ∉ K`. -/
theorem contract_basis (j : Fin n) (K : Finset (Fin n)) :
    extContract (LinearMap.proj j) (fockBasisC n K) =
      if j ∈ K then koszulSign j K • fockBasisC n (K.erase j) else 0 := by
  split_ifs with hj
  · have hw := wedge_basis j (K.erase j)
    rw [ite_eq_right (Finset.notMem_erase j K), Finset.insert_erase hj] at hw
    have h0 : extContract (LinearMap.proj j) (fockBasisC n (K.erase j)) = 0 := by
      rw [fockBasisC_eq_prod]
      exact contract_prod_eq_zero j _ fun h => Finset.notMem_erase j K ((Finset.mem_sort _).1 h)
    have hcar := LinearMap.congr_fun (extContract_extWedge (m := n) (LinearMap.proj j)
      (Pi.single j 1)) (fockBasisC n (K.erase j))
    simp only [LinearMap.add_apply, mul_apply_eq_comp, extWedge, LinearMap.mulLeft_apply,
      h0, map_zero, add_zero, LinearMap.proj_apply, Pi.single_eq_same,
      Module.algebraMap_end_apply, one_smul] at hcar
    rw [← hcar, hw, map_smul, smul_smul, koszulSign_mul_self, one_smul]
  · rw [fockBasisC_eq_prod]
    exact contract_prod_eq_zero j _ fun h => hj ((Finset.mem_sort _).1 h)

end Sign

/-! ## The coefficients -/

section Coeff

variable {N : Type*} [AddCommGroup N] [Module ℂ N] {n : ℕ}

/-- **The coefficients of `F ∈ N ⊗ ⋀ℂⁿ`** in the basis `w_K`. -/
def fockCoeff (N : Type*) [AddCommGroup N] [Module ℂ N] (n : ℕ) :
    ExtForms N n ≃ₗ[ℂ] (Finset (Fin n) → N) :=
  (TensorProduct.congr (LinearEquiv.refl ℂ N) (fockBasisC n).equivFun).trans
    (TensorProduct.piScalarRight ℂ ℂ N (Finset (Fin n)))

/-- **The coefficients of `x ⊗ w_L`**: `x` at `L`, `0` elsewhere. -/
theorem fockCoeff_tmul_basis (x : N) (L : Finset (Fin n)) :
    fockCoeff N n (x ⊗ₜ fockBasisC n L) = Pi.single L x := by
  funext K
  simp only [fockCoeff, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
    Module.Basis.equivFun_self, Pi.single_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp

/-- Two linear maps out of `N ⊗ ⋀ℂⁿ` agreeing on the `x ⊗ w_L` agree. -/
private theorem ext_basis {M : Type*} [AddCommGroup M] [Module ℂ M]
    {f g : ExtForms N n →ₗ[ℂ] M} (h : ∀ x L, f (x ⊗ₜ fockBasisC n L) = g (x ⊗ₜ fockBasisC n L)) :
    f = g := by
  refine TensorProduct.ext' fun x ξ => ?_
  have := (fockBasisC n).ext (f₁ := f ∘ₗ TensorProduct.mk ℂ N _ x)
    (f₂ := g ∘ₗ TensorProduct.mk ℂ N _ x) fun L => h x L
  exact LinearMap.congr_fun this ξ

/-- **`wⱼ ∧` in the coefficients is `kWedge j`**. -/
theorem fockCoeff_wedge (j : Fin n) (F : ExtForms N n) :
    fockCoeff N n (extL (extWedge (Pi.single j 1)) F) = kWedge j (fockCoeff N n F) := by
  have := ext_basis (f := (fockCoeff N n).toLinearMap ∘ₗ extL (extWedge (Pi.single j 1)))
    (g := kWedge j ∘ₗ (fockCoeff N n).toLinearMap) fun x L => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change fockCoeff N n (x ⊗ₜ (fockVec j * fockBasisC n L)) = _
      rw [wedge_basis, fockCoeff_tmul_basis]
      funext K
      rw [kWedge_apply]
      split_ifs with h1 h2 h2
      · rw [tmul_zero, map_zero, Pi.single_eq_of_ne (fun e => by simp [← e] at h1)]
        simp
      · rw [tmul_zero, map_zero]; rfl
      · rw [tmul_smul, map_smul, fockCoeff_tmul_basis, Pi.smul_apply]
        by_cases hK : K = insert j L
        · subst hK; rw [Pi.single_eq_same, Finset.erase_insert h1, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hK, smul_zero, Pi.single_eq_of_ne, smul_zero]
          intro e; exact hK (by rw [← e, Finset.insert_erase h2])
      · rw [tmul_smul, map_smul, fockCoeff_tmul_basis, Pi.smul_apply,
          Pi.single_eq_of_ne (by intro e; simp_all), smul_zero]
  exact LinearMap.congr_fun this F

/-- **`wⱼ*⌋` in the coefficients is `kContr j`**. -/
theorem fockCoeff_contract (j : Fin n) (F : ExtForms N n) :
    fockCoeff N n (extL (extContract (LinearMap.proj j)) F) = kContr j (fockCoeff N n F) := by
  have := ext_basis (f := (fockCoeff N n).toLinearMap ∘ₗ extL (extContract (LinearMap.proj j)))
    (g := kContr j ∘ₗ (fockCoeff N n).toLinearMap) fun x L => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change fockCoeff N n (x ⊗ₜ (extContract (LinearMap.proj j) (fockBasisC n L))) = _
      rw [contract_basis, fockCoeff_tmul_basis]
      funext K
      rw [kContr_apply]
      split_ifs with h1 h2 h2
      · rw [tmul_smul, map_smul, fockCoeff_tmul_basis, Pi.smul_apply,
          Pi.single_eq_of_ne (by intro e; simp_all), smul_zero]
      · rw [tmul_smul, map_smul, fockCoeff_tmul_basis, Pi.smul_apply]
        by_cases hK : K = L.erase j
        · subst hK; rw [Pi.single_eq_same, Finset.insert_erase h1, Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne hK, smul_zero, Pi.single_eq_of_ne, smul_zero]
          intro e; exact hK (by rw [← e, Finset.erase_insert h2])
      · rw [tmul_zero, map_zero]; rfl
      · rw [tmul_zero, map_zero, Pi.single_eq_of_ne
          (fun e => h1 (by rw [← e]; exact Finset.mem_insert_self j K))]
        simp
  exact LinearMap.congr_fun this F

/-- **The operators on `N` act on every coefficient**. -/
theorem fockCoeff_extR (a : Module.End ℂ N) (F : ExtForms N n) :
    fockCoeff N n (extR a F) = famL a (fockCoeff N n F) := by
  have := ext_basis (f := (fockCoeff N n).toLinearMap ∘ₗ (extR a : Module.End ℂ (ExtForms N n)))
    (g := famL a ∘ₗ (fockCoeff N n).toLinearMap) fun x L => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      change fockCoeff N n (a x ⊗ₜ fockBasisC n L) = _
      rw [fockCoeff_tmul_basis, fockCoeff_tmul_basis]
      funext K
      rw [famL_apply]
      by_cases hK : K = L
      · subst hK; simp
      · simp [Pi.single_eq_of_ne hK]
  exact LinearMap.congr_fun this F

/-- **The spinor degree in the Fock realization**: for any Weyl system `S` on `N`, `∑ 𝔣ⱼ†𝔣ⱼ` of
`fockDiracWeyl S` multiplies the coefficient of `w_K` by `#K`. -/
theorem fockCoeff_fockDiracWeyl_spinEuler (S : WeylSystem (Module.End ℂ N) (n + n))
    (F : ExtForms N n) (K : Finset (Fin n)) :
    fockCoeff N n ((fockDiracWeyl S).spinEuler F) K = (K.card : ℂ) • fockCoeff N n F K := by
  simp only [DiracWeylSystem.spinEuler, LinearMap.sum_apply, map_sum, mul_apply_eq_comp,
    fockDiracWeyl_witt, fockDiracWeyl_wittDagger, fockCoeff_wedge, fockCoeff_contract,
    Finset.sum_apply]
  have h : ∀ j, kWedge j (kContr j (fockCoeff N n F)) K =
      if j ∈ K then fockCoeff N n F K else 0 := fun j => by
    have := congrFun (LinearMap.congr_fun (kWedge_mul_kContr_add (V := N) j j)
      (fockCoeff N n F)) K
    simp only [ite_true, LinearMap.add_apply, Pi.add_apply, mul_apply_eq_comp,
      one_apply_eq_self] at this
    by_cases hj : j ∈ K
    · rw [ite_eq_left hj, ← this, kContr_apply, ite_eq_left hj, add_zero]
    · rw [ite_eq_right hj, kWedge_apply, ite_eq_right hj]
  simp only [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, Nat.cast_smul_eq_nsmul]

end Coeff

/-! ## The Hermitean Dirac operators on smooth spinor-valued functions -/

section Hermitean

variable {n : ℕ} (U : Opens (Fin n → ℂ))

/-- **The smooth `𝕊ₙ`-valued functions on `U`** with the Hermitean Dirac–Weyl system, in the Fock
realization over the smooth functions on `U`. -/
abbrev smoothFockDW : DiracWeylSystem (Module.End ℂ (ExtForms (SmoothOn U) n)) (n + n) :=
  fockDiracWeyl (smoothWeylOn U)

theorem smoothFockDW_dz (j : Fin n) : (smoothFockDW U).dz j = extR (smoothDz U j) := by
  rw [DiracWeylSystem.dz, smoothDz, map_smul, map_sub, map_smul, ← smoothWeylOn_D_castAdd,
    ← smoothWeylOn_D_natAdd]
  rfl

theorem smoothFockDW_dzc (j : Fin n) : (smoothFockDW U).dzc j = extR (smoothDzc U j) := by
  rw [DiracWeylSystem.dzc, smoothDzc, map_smul, map_add, map_smul, ← smoothWeylOn_D_castAdd,
    ← smoothWeylOn_D_natAdd]
  rfl

/-- **`∂_z = ∑ wⱼ ∧ ∂_{zⱼ}`** in the Fock basis. -/
theorem fockCoeff_hDirac (F : ExtForms (SmoothOn U) n) :
    fockCoeff _ n ((smoothFockDW U).hDirac F) = xDel U (fockCoeff _ n F) := by
  simp only [DiracWeylSystem.hDirac, LinearMap.sum_apply, map_sum, xDel, mul_apply_eq_comp,
    fockDiracWeyl_wittDagger, smoothFockDW_dz, fockCoeff_wedge, fockCoeff_extR]

/-- **`∂_z† = ∑ wⱼ*⌋ ∂_{z̄ⱼ}`** in the Fock basis. -/
theorem fockCoeff_hDiracDagger (F : ExtForms (SmoothOn U) n) :
    fockCoeff _ n ((smoothFockDW U).hDiracDagger F) = yDbar U (fockCoeff _ n F) := by
  simp only [DiracWeylSystem.hDiracDagger, LinearMap.sum_apply, map_sum, yDbar, mul_apply_eq_comp,
    fockDiracWeyl_witt, smoothFockDW_dzc, fockCoeff_contract, fockCoeff_extR]

/-- **The spinor degree**: `∑ 𝔣ⱼ†𝔣ⱼ` multiplies the coefficient of `w_K` by `#K`. -/
theorem fockCoeff_spinEuler (F : ExtForms (SmoothOn U) n) (K : Finset (Fin n)) :
    fockCoeff _ n ((smoothFockDW U).spinEuler F) K = (K.card : ℂ) • fockCoeff _ n F K :=
  fockCoeff_fockDiracWeyl_spinEuler _ F K

/-- `F` takes values in `𝕊ₙ^{(r)}`, `∑ 𝔣ⱼ†𝔣ⱼ F = r F`, iff its coefficients have degree `r`. -/
private theorem spinEuler_eq_iff_isDeg (r : ℕ) (F : ExtForms (SmoothOn U) n) :
    (smoothFockDW U).spinEuler F = (r : ℂ) • F ↔ IsDeg r (fockCoeff _ n F) := by
  rw [← (fockCoeff _ n).injective.eq_iff, map_smul, funext_iff]
  simp only [fockCoeff_spinEuler, Pi.smul_apply]
  refine ⟨fun h K hK => ?_, fun h K => ?_⟩
  · have e := h K
    rw [← sub_eq_zero, ← sub_smul] at e
    exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (by exact_mod_cast hK))
  · by_cases hK : K.card = r
    · rw [hK]
    · rw [h K hK, smul_zero, smul_zero]

/-- **[BDeSLS13, Theorem 7]**: on a `U` where the `∂̄`-problem is solvable and `Δ` is onto, a smooth
`𝕊ₙ^{(r+1)}`-valued `F` with `∂_z F = 0` is `∂_z G`, `G` smooth `𝕊ₙ^{(r)}`-valued with
`∂_z† G = 0`. -/
theorem exists_hDirac_eq_hDiracDagger_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {r : ℕ} {F : ExtForms (SmoothOn U) n}
    (hF : (smoothFockDW U).spinEuler F = ((r + 1 : ℕ) : ℂ) • F)
    (hD : (smoothFockDW U).hDirac F = 0) :
    ∃ G, (smoothFockDW U).spinEuler G = (r : ℂ) • G ∧ (smoothFockDW U).hDirac G = F ∧
      (smoothFockDW U).hDiracDagger G = 0 := by
  rw [spinEuler_eq_iff_isDeg] at hF
  have hcl : xDel U (fockCoeff _ n F) = 0 := by rw [← fockCoeff_hDirac, hD, map_zero]
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_xDel_eq_yDbar_eq_zero hU hL hF hcl
  refine ⟨(fockCoeff _ n).symm ψ, ?_, ?_, ?_⟩
  · rw [spinEuler_eq_iff_isDeg, LinearEquiv.apply_symm_apply]; exact hψ
  · apply (fockCoeff _ n).injective
    rw [fockCoeff_hDirac, LinearEquiv.apply_symm_apply, h1]
  · apply (fockCoeff _ n).injective
    rw [fockCoeff_hDiracDagger, LinearEquiv.apply_symm_apply, h2, map_zero]

/-- **[BDeSLS13, Theorem 7']**: a smooth `𝕊ₙ^{(r)}`-valued `F`, `r < n`, with `∂_z† F = 0` is
`∂_z† G`, `G` smooth `𝕊ₙ^{(r+1)}`-valued with `∂_z G = 0`. -/
theorem exists_hDiracDagger_eq_hDirac_eq_zero {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {r : ℕ} (hr : r + 1 ≤ n) {F : ExtForms (SmoothOn U) n}
    (hF : (smoothFockDW U).spinEuler F = (r : ℂ) • F)
    (hD : (smoothFockDW U).hDiracDagger F = 0) :
    ∃ G, (smoothFockDW U).spinEuler G = ((r + 1 : ℕ) : ℂ) • G ∧
      (smoothFockDW U).hDiracDagger G = F ∧ (smoothFockDW U).hDirac G = 0 := by
  rw [spinEuler_eq_iff_isDeg] at hF
  have hcl : yDbar U (fockCoeff _ n F) = 0 := by rw [← fockCoeff_hDiracDagger, hD, map_zero]
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_yDbar_eq_xDel_eq_zero hU hL hr hF hcl
  refine ⟨(fockCoeff _ n).symm ψ, ?_, ?_, ?_⟩
  · rw [spinEuler_eq_iff_isDeg, LinearEquiv.apply_symm_apply]; exact hψ
  · apply (fockCoeff _ n).injective
    rw [fockCoeff_hDiracDagger, LinearEquiv.apply_symm_apply, h1]
  · apply (fockCoeff _ n).injective
    rw [fockCoeff_hDirac, LinearEquiv.apply_symm_apply, h2, map_zero]

/-- Alternating primitives: from `x₀` with `P x₀`, a sequence with `A F₂ₖ₊₁ = F₂ₖ`,
`B F₂ₖ₊₂ = F₂ₖ₊₁`, the odd terms in `Q`, the even ones in `P`. -/
private theorem exists_alternating_chain {M : Type*} (P Q : M → Prop) (A B : M → M)
    (h1 : ∀ x, P x → ∃ y, Q y ∧ A y = x) (h2 : ∀ y, Q y → ∃ x, P x ∧ B x = y) {x₀ : M}
    (hx₀ : P x₀) : ∃ F : ℕ → M, F 0 = x₀ ∧ ∀ k, Q (F (2 * k + 1)) ∧ A (F (2 * k + 1)) = F (2 * k) ∧
      P (F (2 * k + 2)) ∧ B (F (2 * k + 2)) = F (2 * k + 1) := by
  choose g1 hg1 using h1
  choose g2 hg2 using h2
  let step : {x // P x} → {x // P x} := fun x => ⟨g2 (g1 x.1 x.2) (hg1 x.1 x.2).1, (hg2 _ _).1⟩
  let seq : ℕ → {x // P x} := fun k => step^[k] ⟨x₀, hx₀⟩
  have hseq : ∀ k, seq (k + 1) = step (seq k) := fun k => Function.iterate_succ_apply' _ _ _
  refine ⟨fun m => if m % 2 = 0 then (seq (m / 2)).1 else g1 (seq (m / 2)).1 (seq (m / 2)).2,
    by simp [seq], fun k => ?_⟩
  have e1 : (2 * k + 1) % 2 = 1 := by omega
  have e2 : (2 * k + 1) / 2 = k := by omega
  have e3 : (2 * k) % 2 = 0 := by omega
  have e4 : (2 * k) / 2 = k := by omega
  have e5 : (2 * k + 2) % 2 = 0 := by omega
  have e6 : (2 * k + 2) / 2 = k + 1 := by omega
  simp only [e1, e2, e3, e4, e5, e6, one_ne_zero, ite_true, ite_false, hseq]
  exact ⟨(hg1 _ _).1, (hg1 _ _).2, (hg2 _ _).1, (hg2 _ _).2⟩

/-- **[BDeSLS13, Corollary 1]**: for a smooth `𝕊ₙ^{(r+1)}`-valued `F₀`, `r + 1 ≤ n`, with
`∂_z F₀ = 0`, a sequence of smooth functions with (i) `∂_z F₂ₖ₊₁ = F₂ₖ`, (ii) `∂_z† F₂ₖ₊₁ = 0`,
(iii) `∂_z F₂ₖ₊₂ = 0`, (iv) `∂_z† F₂ₖ₊₂ = F₂ₖ₊₁`, the odd terms `𝕊ₙ^{(r)}`-valued and the even ones
`𝕊ₙ^{(r+1)}`-valued. -/
theorem exists_hDirac_chain {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U) (hL : LapSurj U)
    {r : ℕ} (hr : r + 1 ≤ n) {F₀ : ExtForms (SmoothOn U) n}
    (hF₀ : (smoothFockDW U).spinEuler F₀ = ((r + 1 : ℕ) : ℂ) • F₀)
    (hD : (smoothFockDW U).hDirac F₀ = 0) :
    ∃ F : ℕ → ExtForms (SmoothOn U) n, F 0 = F₀ ∧ ∀ k,
      ((smoothFockDW U).spinEuler (F (2 * k + 1)) = (r : ℂ) • F (2 * k + 1) ∧
        (smoothFockDW U).hDirac (F (2 * k + 1)) = F (2 * k) ∧
        (smoothFockDW U).hDiracDagger (F (2 * k + 1)) = 0) ∧
      ((smoothFockDW U).spinEuler (F (2 * k + 2)) = ((r + 1 : ℕ) : ℂ) • F (2 * k + 2) ∧
        (smoothFockDW U).hDirac (F (2 * k + 2)) = 0 ∧
        (smoothFockDW U).hDiracDagger (F (2 * k + 2)) = F (2 * k + 1)) := by
  obtain ⟨F, h0, hF⟩ := exists_alternating_chain
    (fun x => (smoothFockDW U).spinEuler x = ((r + 1 : ℕ) : ℂ) • x ∧
      (smoothFockDW U).hDirac x = 0)
    (fun y => (smoothFockDW U).spinEuler y = (r : ℂ) • y ∧ (smoothFockDW U).hDiracDagger y = 0)
    (smoothFockDW U).hDirac (smoothFockDW U).hDiracDagger
    (fun x hx => by
      obtain ⟨y, h1, h2, h3⟩ := exists_hDirac_eq_hDiracDagger_eq_zero hU hL hx.1 hx.2
      exact ⟨y, ⟨h1, h3⟩, h2⟩)
    (fun y hy => by
      obtain ⟨x, h1, h2, h3⟩ := exists_hDiracDagger_eq_hDirac_eq_zero hU hL hr hy.1 hy.2
      exact ⟨x, ⟨h1, h3⟩, h2⟩) ⟨hF₀, hD⟩
  exact ⟨F, h0, fun k => ⟨⟨(hF k).1.1, (hF k).2.1, (hF k).1.2⟩,
    ⟨(hF k).2.2.1.1, (hF k).2.2.1.2, (hF k).2.2.2⟩⟩⟩

/-- **[BDeSLS13, Corollary 2]**: for a smooth `𝕊ₙ^{(r)}`-valued `G₀`, `r + 1 ≤ n`, with
`∂_z† G₀ = 0`, a sequence with (i) `∂_z† G₂ₖ₊₁ = G₂ₖ`, (ii) `∂_z G₂ₖ₊₁ = 0`, (iii) `∂_z† G₂ₖ₊₂ = 0`,
(iv) `∂_z G₂ₖ₊₂ = G₂ₖ₊₁`, the odd terms `𝕊ₙ^{(r+1)}`-valued and the even ones `𝕊ₙ^{(r)}`-valued. -/
theorem exists_hDiracDagger_chain {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {r : ℕ} (hr : r + 1 ≤ n) {G₀ : ExtForms (SmoothOn U) n}
    (hG₀ : (smoothFockDW U).spinEuler G₀ = (r : ℂ) • G₀)
    (hD : (smoothFockDW U).hDiracDagger G₀ = 0) :
    ∃ G : ℕ → ExtForms (SmoothOn U) n, G 0 = G₀ ∧ ∀ k,
      ((smoothFockDW U).spinEuler (G (2 * k + 1)) = ((r + 1 : ℕ) : ℂ) • G (2 * k + 1) ∧
        (smoothFockDW U).hDiracDagger (G (2 * k + 1)) = G (2 * k) ∧
        (smoothFockDW U).hDirac (G (2 * k + 1)) = 0) ∧
      ((smoothFockDW U).spinEuler (G (2 * k + 2)) = (r : ℂ) • G (2 * k + 2) ∧
        (smoothFockDW U).hDiracDagger (G (2 * k + 2)) = 0 ∧
        (smoothFockDW U).hDirac (G (2 * k + 2)) = G (2 * k + 1)) := by
  obtain ⟨G, h0, hG⟩ := exists_alternating_chain
    (fun x => (smoothFockDW U).spinEuler x = (r : ℂ) • x ∧ (smoothFockDW U).hDiracDagger x = 0)
    (fun y => (smoothFockDW U).spinEuler y = ((r + 1 : ℕ) : ℂ) • y ∧
      (smoothFockDW U).hDirac y = 0)
    (smoothFockDW U).hDiracDagger (smoothFockDW U).hDirac
    (fun x hx => by
      obtain ⟨y, h1, h2, h3⟩ := exists_hDiracDagger_eq_hDirac_eq_zero hU hL hr hx.1 hx.2
      exact ⟨y, ⟨h1, h3⟩, h2⟩)
    (fun y hy => by
      obtain ⟨x, h1, h2, h3⟩ := exists_hDirac_eq_hDiracDagger_eq_zero hU hL hy.1 hy.2
      exact ⟨x, ⟨h1, h3⟩, h2⟩) ⟨hG₀, hD⟩
  exact ⟨G, h0, fun k => ⟨⟨(hG k).1.1, (hG k).2.1, (hG k).1.2⟩,
    ⟨(hG k).2.2.1.1, (hG k).2.2.1.2, (hG k).2.2.2⟩⟩⟩

/-- **[BDeSLS13, Corollary 3]**: for `M₀` smooth, `𝕊ₙ^{(r+1)}`-valued and Hermitean monogenic,
`r + 2 ≤ n`, and `k ≥ 1`, there is a smooth `H` with `(∂_z∂_z†)^k H = M₀`, `(∂_z†∂_z)^k H = −M₀`
and `(∂_z∂_z† + ∂_z†∂_z)^k H = 0`. -/
theorem exists_polyharmonic_primitive {U : Opens (Fin n → ℂ)} (hU : DbarSolvable U)
    (hL : LapSurj U) {r : ℕ} (hr : r + 2 ≤ n) {M₀ : ExtForms (SmoothOn U) n}
    (hM₀ : (smoothFockDW U).spinEuler M₀ = ((r + 1 : ℕ) : ℂ) • M₀)
    (hD : (smoothFockDW U).hDirac M₀ = 0) (hD' : (smoothFockDW U).hDiracDagger M₀ = 0) {k : ℕ}
    (hk : 1 ≤ k) : ∃ H : ExtForms (SmoothOn U) n,
      (((smoothFockDW U).hDirac * (smoothFockDW U).hDiracDagger) ^ k) H = M₀ ∧
      (((smoothFockDW U).hDiracDagger * (smoothFockDW U).hDirac) ^ k) H = -M₀ ∧
      (((smoothFockDW U).hDirac * (smoothFockDW U).hDiracDagger +
        (smoothFockDW U).hDiracDagger * (smoothFockDW U).hDirac) ^ k) H = 0 := by
  obtain ⟨F, hF0, hF⟩ := exists_hDirac_chain hU hL (by omega) hM₀ hD
  obtain ⟨G, hG0, hG⟩ := exists_hDiracDagger_chain hU hL (by omega) hM₀ hD'
  have cF := (DiracWeylSystem.chain_primitives _ _ F (fun k => (hF k).1.2.1)
    (fun k => (hF k).2.2.2)).1 k
  have cG := (DiracWeylSystem.chain_primitives _ _ G (fun k => (hG k).1.2.1)
    (fun k => (hG k).2.2.2)).1 k
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hF0] at cF
  rw [hG0] at cG
  refine ⟨F (2 * (k' + 1)) - G (2 * (k' + 1)), DiracWeylSystem.corollary_3_of_chains
    (smoothFockDW U).hDirac_mul_hDirac (smoothFockDW U).hDiracDagger_mul_hDiracDagger hk cF ?_ cG
    ?_⟩
  · rw [show 2 * (k' + 1) = 2 * k' + 2 by ring]; exact (hF k').2.2.1
  · rw [show 2 * (k' + 1) = 2 * k' + 2 by ring]; exact (hG k').2.2.1

end Hermitean

end ClassicalAnalysis
