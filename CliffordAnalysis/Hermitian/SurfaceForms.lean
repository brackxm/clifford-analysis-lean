/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.ComplexStructureExtension

/-!
# The Hermitean surface and volume forms

[BDKDeS08, §4, p. 10], [BDKDeSPS09, §3]. On `ℝ^{2N}` with coordinates
`(x₁, …, x_N, y₁, …, y_N)` (indices `Fin (N + N)`), the `ℂ_{2N}`-valued differential forms are
coordinate forms `A ↦ ω_A` (`ClassicalAnalysis/Forms/Coordinate.lean`) with coefficients in
`ℂ ⊗ ℝ_{0,2N}`; `dxⁱ ∧` and `∂_{xᵢ} ⌋` act `ℂ`-linearly (`wedgeC`, `contractC`).

* `dzF`, `dzcF` — `dzⱼ = dxⱼ + i dyⱼ ∧`, `dzⱼᶜ = dxⱼ − i dyⱼ ∧`; `pairF` — `dzⱼ ∧ dzⱼᶜ`,
  `= −2i dxⱼ ∧ dyⱼ` (`pairF_eq`);
* `volForm`, `hermVolForm` — `dV = dx₁ ∧ ⋯ ∧ dx_N ∧ dy₁ ∧ ⋯ ∧ dy_N` and
  `dW(Z, Z†) = (dz₁ ∧ dz₁ᶜ) ∧ ⋯ ∧ (dz_N ∧ dz_Nᶜ)`, with `dV = (−1)^{N(N−1)/2}(i/2)^N dW`
  (`volForm_eq_hermVolForm`);
* `volFormX`, `volFormXJ` — **`dV(X) = dx₁ ∧ ⋯ ∧ dx_N ∧ dy₁ ∧ ⋯ ∧ dy_N`** and
  **`dV(X|) = dy₁ ∧ ⋯ ∧ dy_N ∧ (−dx₁) ∧ ⋯ ∧ (−dx_N)`** as wedge products, with
  **`dV(X) = dV(X|)`** (`volFormX_eq_volFormXJ`) and `dV(X) = dV` (`volFormX_eq_volForm`), by block
  anticommutation `(a₁ ⋯ a_k)(b₁ ⋯ b_m) = (−1)^{km}(b₁ ⋯ b_m)(a₁ ⋯ a_k)`
  (`list_prod_mul_list_prod_of_smul_anticomm`);
* `dzHat`, `dzcHat` — `dẑⱼ = (dz₁ ∧ dz₁ᶜ) ∧ ⋯ ∧ ([dzⱼ] ∧ dzⱼᶜ) ∧ ⋯` and `dẑⱼᶜ` (`dzⱼᶜ` omitted);
* `surfX`, `surfXJ` — `dσ_X = Σⱼ eⱼ(−1)^{j−1} dx̂ⱼ + e_{N+j}(−1)^{N+j−1} dŷⱼ` and
  `dσ_{X|} = 𝒥[dσ_X]`, with `dσ_X = Σₖ eₖ (∂ₖ ⌋ dV)` (`surfX_eq_sum_contract`);
* `surfZ`, `surfZDagger` — `dσ_Z = −¼(−1)^{N(N+1)/2}(2i)^N (dσ_X − i dσ_{X|})` and
  `dσ_{Z†} = −¼(−1)^{N(N+1)/2}(2i)^N (dσ_X + i dσ_{X|})`, and the identities
  **`dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ`** (`surfZ_eq_sum`) and **`dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ`** (`surfZDagger_eq_sum`):
  `∂_{zⱼ} ⌋ dW = dẑⱼ`, `∂_{zⱼᶜ} ⌋ dW = −dẑⱼᶜ`;
* `evalNormal` — the value `Σₖ (−1)^{k−1} νₖ ω_{Ê_k}` of an `(2N − 1)`-form on the oriented tangent
  space of a hypersurface with unit normal `ν`: `evalNormal surfX ν = ν` (`evalNormal_surfX`),
  so `dσ_X = ν dS`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset ClassicalAnalysis
open scoped TensorProduct


namespace CliffordAnalysis

variable {N : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (N + N)
local notation "𝔽" => Finset (Fin (N + N)) → ℂ ⊗[ℝ] EuclideanCliffordAlgebra (N + N)

/-! ## `ℂ`-linear wedge and contraction -/

/-- `dxⁱ ∧`, `ℂ`-linearly. -/
def wedgeC (i : Fin (N + N)) : Module.End ℂ 𝔽 where
  toFun := formWedge i
  map_add' := map_add _
  map_smul' c ω := by
    funext B
    simp only [formWedge_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm c]

/-- `∂_{xᵢ} ⌋`, `ℂ`-linearly. -/
def contractC (i : Fin (N + N)) : Module.End ℂ 𝔽 where
  toFun := formContract i
  map_add' := map_add _
  map_smul' c ω := by
    funext B
    simp only [formContract_apply, Pi.smul_apply, RingHom.id_apply]
    split_ifs <;> simp [smul_comm c]

private theorem wedgeC_apply (i : Fin (N + N)) (ω : 𝔽) : wedgeC i ω = formWedge i ω := rfl

private theorem contractC_apply (i : Fin (N + N)) (ω : 𝔽) : contractC i ω = formContract i ω := rfl

private theorem wedgeC_mul_self (i : Fin (N + N)) : (wedgeC i : Module.End ℂ 𝔽) * wedgeC i = 0 :=
  LinearMap.ext fun ω => LinearMap.congr_fun (formWedge_mul_self (S := 𝔸) i) ω

private theorem wedgeC_anticomm {i j : Fin (N + N)} (h : i ≠ j) :
    (wedgeC i : Module.End ℂ 𝔽) * wedgeC j = -(wedgeC j * wedgeC i) :=
  LinearMap.ext fun ω => LinearMap.congr_fun (formWedge_anticomm (S := 𝔸) h) ω

private theorem contractC_mul_wedgeC (i j : Fin (N + N)) :
    (contractC i : Module.End ℂ 𝔽) * wedgeC j =
      (if i = j then 1 else 0) - wedgeC j * contractC i := by
  rw [eq_sub_iff_add_eq]
  refine LinearMap.ext fun ω => ?_
  have := LinearMap.congr_fun (formContract_mul_formWedge_add (S := 𝔸) i j) ω
  split_ifs with h <;> simp_all [wedgeC_apply, contractC_apply]

/-! ## The forms `dzⱼ`, `dzⱼᶜ`, `dV`, `dW` -/

/-- **`dzⱼ ∧ = (dxⱼ + i dyⱼ) ∧`**. -/
def dzF (j : Fin N) : Module.End ℂ 𝔽 :=
  wedgeC (Fin.castAdd N j) + Complex.I • wedgeC (Fin.natAdd N j)

/-- **`dzⱼᶜ ∧ = (dxⱼ − i dyⱼ) ∧`**. -/
def dzcF (j : Fin N) : Module.End ℂ 𝔽 :=
  wedgeC (Fin.castAdd N j) - Complex.I • wedgeC (Fin.natAdd N j)

/-- `(dzⱼ ∧ dzⱼᶜ) ∧`. -/
def pairF (j : Fin N) : Module.End ℂ 𝔽 := dzF j * dzcF j

/-- `(dxⱼ ∧ dyⱼ) ∧`. -/
private def pairXY (j : Fin N) : Module.End ℂ 𝔽 :=
  wedgeC (Fin.castAdd N j) * wedgeC (Fin.natAdd N j)

/-- **`dzⱼ ∧ dzⱼᶜ = −2i dxⱼ ∧ dyⱼ`**. -/
private theorem pairF_eq (j : Fin N) : pairF (N := N) j = (-2 * Complex.I) • pairXY j := by
  rw [pairF, dzF, dzcF, pairXY, add_mul, mul_sub, mul_sub, wedgeC_mul_self, mul_smul_comm,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, wedgeC_mul_self,
    wedgeC_anticomm (CliffordGens.castAdd_ne_natAdd j j).symm]
  match_scalars
  ring_nf

/-- The constant `0`-form `1`. -/
def unitForm : 𝔽 := Pi.single ∅ 1

/-- **`dV = dx₁ ∧ ⋯ ∧ dx_N ∧ dy₁ ∧ ⋯ ∧ dy_N`**. -/
def volForm : 𝔽 := Pi.single univ 1

/-- **`dW(Z, Z†) = (dz₁ ∧ dz₁ᶜ) ∧ ⋯ ∧ (dz_N ∧ dz_Nᶜ)`**. -/
def hermVolForm : 𝔽 := ((List.finRange N).map pairF).prod unitForm

/-- **`dẑⱼ = (dz₁ ∧ dz₁ᶜ) ∧ ⋯ ∧ ([dzⱼ] ∧ dzⱼᶜ) ∧ ⋯ ∧ (dz_N ∧ dz_Nᶜ)`**. -/
def dzHat (j : Fin N) : 𝔽 :=
  ((List.finRange N).map fun k => if k = j then dzcF k else pairF k).prod unitForm

/-- **`dẑⱼᶜ = (dz₁ ∧ dz₁ᶜ) ∧ ⋯ ∧ (dzⱼ ∧ [dzⱼᶜ]) ∧ ⋯ ∧ (dz_N ∧ dz_Nᶜ)`**. -/
def dzcHat (j : Fin N) : 𝔽 :=
  ((List.finRange N).map fun k => if k = j then dzF k else pairF k).prod unitForm

/-! ## Contractions with `∂_{zⱼ}` and `∂_{zⱼᶜ}` -/

section Contraction

variable {R : Type*} [Ring R] [Algebra ℂ R] {cx cy wx wy : R}

/-- `(cx − i cy)(wx + i wy) = 2 − (wx + i wy)(cx − i cy)` from the canonical relations. -/
private theorem contract_dz_self (h1 : cx * wx = 1 - wx * cx) (h2 : cx * wy = -(wy * cx))
    (h3 : cy * wx = -(wx * cy)) (h4 : cy * wy = 1 - wy * cy) :
    (cx - Complex.I • cy) * (wx + Complex.I • wy) =
      2 - (wx + Complex.I • wy) * (cx - Complex.I • cy) := by
  simp only [sub_mul, mul_add, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2,
    h3, h4, Complex.I_mul_I, smul_sub, smul_neg, smul_add]
  rw [show (2 : R) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two]]
  module

private theorem contract_dzc_self (h1 : cx * wx = 1 - wx * cx) (h2 : cx * wy = -(wy * cx))
    (h3 : cy * wx = -(wx * cy)) (h4 : cy * wy = 1 - wy * cy) :
    (cx - Complex.I • cy) * (wx - Complex.I • wy) =
      -((wx - Complex.I • wy) * (cx - Complex.I • cy)) := by
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2,
    h3, h4, Complex.I_mul_I, smul_sub, smul_neg]
  module

private theorem contractc_dz_self (h1 : cx * wx = 1 - wx * cx) (h2 : cx * wy = -(wy * cx))
    (h3 : cy * wx = -(wx * cy)) (h4 : cy * wy = 1 - wy * cy) :
    (cx + Complex.I • cy) * (wx + Complex.I • wy) =
      -((wx + Complex.I • wy) * (cx + Complex.I • cy)) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2,
    h3, h4, Complex.I_mul_I, smul_sub, smul_neg, smul_add]
  module

private theorem contractc_dzc_self (h1 : cx * wx = 1 - wx * cx) (h2 : cx * wy = -(wy * cx))
    (h3 : cy * wx = -(wx * cy)) (h4 : cy * wy = 1 - wy * cy) :
    (cx + Complex.I • cy) * (wx - Complex.I • wy) =
      2 - (wx - Complex.I • wy) * (cx + Complex.I • cy) := by
  simp only [sub_mul, mul_add, mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, smul_smul, h1, h2,
    h3, h4, Complex.I_mul_I, smul_sub, smul_neg, smul_add]
  rw [show (2 : R) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two]]
  module

/-- Anticommuting with both factors. -/
private theorem contract_anticomm_comb {c c' w w' : R} (a b : ℂ) (h1 : c * w = -(w * c))
    (h2 : c * w' = -(w' * c)) (h3 : c' * w = -(w * c')) (h4 : c' * w' = -(w' * c')) :
    (c + a • c') * (w + b • w') = -((w + b • w') * (c + a • c')) := by
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4]
  module

end Contraction

/-! ## `∂_{zⱼ} ⌋ dW = dẑⱼ` and `∂_{zⱼᶜ} ⌋ dW = −dẑⱼᶜ` -/

/-- `2∂_{zⱼ} ⌋ = (∂_{xⱼ} − i∂_{yⱼ}) ⌋`. -/
def contractZ (j : Fin N) : Module.End ℂ 𝔽 :=
  contractC (Fin.castAdd N j) - Complex.I • contractC (Fin.natAdd N j)

/-- `2∂_{zⱼᶜ} ⌋ = (∂_{xⱼ} + i∂_{yⱼ}) ⌋`. -/
private def contractZc (j : Fin N) : Module.End ℂ 𝔽 :=
  contractC (Fin.castAdd N j) + Complex.I • contractC (Fin.natAdd N j)

private theorem contractC_mul_wedgeC_of_ne {i k : Fin (N + N)} (h : i ≠ k) :
    (contractC i : Module.End ℂ 𝔽) * wedgeC k = -(wedgeC k * contractC i) := by
  rw [contractC_mul_wedgeC]; simp [h]

private theorem contractC_mul_wedgeC_self (i : Fin (N + N)) :
    (contractC i : Module.End ℂ 𝔽) * wedgeC i = 1 - wedgeC i * contractC i := by
  rw [contractC_mul_wedgeC]; simp

private theorem natAdd_ne_natAdd {j k : Fin N} (h : k ≠ j) : Fin.natAdd N j ≠ Fin.natAdd N k :=
  fun e => h (Fin.natAdd_injective _ _ e).symm

private theorem castAdd_ne_castAdd {j k : Fin N} (h : k ≠ j) : Fin.castAdd N j ≠ Fin.castAdd N k :=
  fun e => h (Fin.castAdd_injective _ _ e).symm

/-- `ι(ab) = αb − aβ + abι` from `ιa = α − aι`, `ιb = β − bι`. -/
private theorem mul_pair_of_anticomm {R : Type*} [Ring R] {ι a b α β : R} (ha : ι * a = α - a * ι)
    (hb : ι * b = β - b * ι) : ι * (a * b) = α * b - a * β + a * b * ι := by
  rw [← mul_assoc, ha, sub_mul, mul_assoc, hb, mul_sub, ← mul_assoc]; abel

private theorem contractZ_eq (j : Fin N) : contractZ (N := N) j =
    contractC (Fin.castAdd N j) + (-Complex.I) • contractC (Fin.natAdd N j) := by
  rw [contractZ]; module

private theorem dzcF_eq (j : Fin N) : dzcF (N := N) j =
    wedgeC (Fin.castAdd N j) + (-Complex.I) • wedgeC (Fin.natAdd N j) := by
  rw [dzcF]; module

/-- The four relations between `cx, cy` (index `j`) and `wx, wy` (index `k ≠ j`): all anticommute. -/
private theorem contract_wedge_of_ne {j k : Fin N} (hk : k ≠ j) (a b : ℂ) :
    (contractC (Fin.castAdd N j) + a • contractC (Fin.natAdd N j)) *
        (wedgeC (Fin.castAdd N k) + b • wedgeC (Fin.natAdd N k) : Module.End ℂ 𝔽) =
      0 - (wedgeC (Fin.castAdd N k) + b • wedgeC (Fin.natAdd N k)) *
        (contractC (Fin.castAdd N j) + a • contractC (Fin.natAdd N j)) := by
  rw [zero_sub]
  exact contract_anticomm_comb a b (contractC_mul_wedgeC_of_ne (castAdd_ne_castAdd hk))
    (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd j k))
    (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k j).symm)
    (contractC_mul_wedgeC_of_ne (natAdd_ne_natAdd hk))

private theorem contractZ_mul_dzF (j k : Fin N) :
    contractZ j * dzF (N := N) k = (if k = j then 2 else 0) - dzF k * contractZ j := by
  by_cases hk : k = j
  · subst hk
    simp only [ite_true]
    exact contract_dz_self (contractC_mul_wedgeC_self _)
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k))
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k).symm) (contractC_mul_wedgeC_self _)
  · simp only [hk, ite_false]
    rw [contractZ_eq, dzF, ← one_smul ℂ (wedgeC (Fin.natAdd N k)), ← smul_assoc, smul_eq_mul,
      mul_one]
    exact contract_wedge_of_ne hk _ _

private theorem contractZ_mul_dzcF (j k : Fin N) :
    contractZ j * dzcF (N := N) k = 0 - dzcF k * contractZ j := by
  by_cases hk : k = j
  · subst hk
    rw [zero_sub]
    exact contract_dzc_self (contractC_mul_wedgeC_self _)
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k))
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k).symm) (contractC_mul_wedgeC_self _)
  · rw [contractZ_eq, dzcF_eq]
    exact contract_wedge_of_ne hk _ _

private theorem contractZc_mul_dzF (j k : Fin N) :
    contractZc j * dzF (N := N) k = 0 - dzF k * contractZc j := by
  by_cases hk : k = j
  · subst hk
    rw [zero_sub]
    exact contractc_dz_self (contractC_mul_wedgeC_self _)
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k))
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k).symm) (contractC_mul_wedgeC_self _)
  · exact contract_wedge_of_ne hk _ _

private theorem contractZc_mul_dzcF (j k : Fin N) :
    contractZc j * dzcF (N := N) k = (if k = j then 2 else 0) - dzcF k * contractZc j := by
  by_cases hk : k = j
  · subst hk
    simp only [ite_true]
    exact contractc_dzc_self (contractC_mul_wedgeC_self _)
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k))
      (contractC_mul_wedgeC_of_ne (CliffordGens.castAdd_ne_natAdd k k).symm) (contractC_mul_wedgeC_self _)
  · simp only [hk, ite_false]
    rw [dzcF_eq]
    exact contract_wedge_of_ne hk _ _

private theorem contractZ_mul_pairF (j k : Fin N) :
    contractZ j * pairF (N := N) k =
      (if k = j then (2 : Module.End ℂ 𝔽) * dzcF k else 0) + pairF k * contractZ j := by
  rw [pairF, mul_pair_of_anticomm (contractZ_mul_dzF j k) (contractZ_mul_dzcF j k), mul_zero,
    sub_zero]
  split_ifs <;> simp

private theorem contractZc_mul_pairF (j k : Fin N) :
    contractZc j * pairF (N := N) k =
      -(if k = j then dzF k * (2 : Module.End ℂ 𝔽) else 0) + pairF k * contractZc j := by
  rw [pairF, mul_pair_of_anticomm (contractZc_mul_dzF j k) (contractZc_mul_dzcF j k), zero_mul,
    zero_sub]
  split_ifs <;> simp

/-- `∂ᵢ ⌋ 1 = 0`. -/
private theorem contractC_unitForm (i : Fin (N + N)) : contractC i (unitForm (N := N)) = 0 := by
  rw [contractC_apply, unitForm, formContract_single]; simp

private theorem contractZ_unitForm (j : Fin N) : contractZ j (unitForm (N := N)) = 0 := by
  simp [contractZ, contractC_unitForm]

private theorem contractZc_unitForm (j : Fin N) : contractZc j (unitForm (N := N)) = 0 := by
  simp [contractZc, contractC_unitForm]

/-- `finRange N = s ++ j :: t` with `j ∉ s`, `j ∉ t`. -/
private theorem exists_finRange_split (j : Fin N) :
    ∃ s t, List.finRange N = s ++ j :: t ∧ j ∉ s ∧ j ∉ t := by
  obtain ⟨s, t, h⟩ := List.mem_iff_append.mp (List.mem_finRange j)
  have hn := List.nodup_finRange N
  rw [h, List.nodup_append, List.nodup_cons] at hn
  exact ⟨s, t, h, fun hs => hn.2.2 j hs j (List.mem_cons_self) rfl, hn.2.1.1⟩

/-- **`2∂_{zⱼ} ⌋ dW = 2 dẑⱼ`**. -/
theorem contractZ_hermVolForm (j : Fin N) :
    contractZ j (hermVolForm (N := N)) = (2 : ℂ) • dzHat j := by
  obtain ⟨s, t, h, hs, ht⟩ := exists_finRange_split j
  have hcs : Commute (contractZ j) (s.map pairF).prod := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have hkj : k ≠ j := fun e => hs (e ▸ hk)
    rw [Commute, SemiconjBy, contractZ_mul_pairF]; simp [hkj]
  have hct : Commute (contractZ j) (t.map pairF).prod := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have hkj : k ≠ j := fun e => ht (e ▸ hk)
    rw [Commute, SemiconjBy, contractZ_mul_pairF]; simp [hkj]
  have hQs : s.map (fun k => if k = j then dzcF k else pairF k) = s.map pairF :=
    List.map_congr_left fun k hk => by simp [show k ≠ j from fun e => hs (e ▸ hk)]
  have hQt : t.map (fun k => if k = j then dzcF k else pairF k) = t.map pairF :=
    List.map_congr_left fun k hk => by simp [show k ≠ j from fun e => ht (e ▸ hk)]
  rw [hermVolForm, dzHat, h, List.map_append, List.map_append, List.map_cons, List.map_cons, hQs,
    hQt, List.prod_append, List.prod_append, List.prod_cons, List.prod_cons]
  simp only [ite_true]
  rw [← mul_apply_eq_comp, ← mul_assoc, hcs.eq, mul_assoc, ← mul_assoc (contractZ j),
    contractZ_mul_pairF, add_mul, mul_assoc (pairF j), hct.eq, mul_add, LinearMap.add_apply]
  simp only [ite_true, mul_apply_eq_comp, contractZ_unitForm, map_zero, add_zero]
  rw [show (2 : Module.End ℂ 𝔽) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two]]
  simp

/-- **`2∂_{zⱼᶜ} ⌋ dW = −2 dẑⱼᶜ`**. -/
private theorem contractZc_hermVolForm (j : Fin N) :
    contractZc j (hermVolForm (N := N)) = (-2 : ℂ) • dzcHat j := by
  obtain ⟨s, t, h, hs, ht⟩ := exists_finRange_split j
  have hcs : Commute (contractZc j) (s.map pairF).prod := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have hkj : k ≠ j := fun e => hs (e ▸ hk)
    rw [Commute, SemiconjBy, contractZc_mul_pairF]; simp [hkj]
  have hct : Commute (contractZc j) (t.map pairF).prod := Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    have hkj : k ≠ j := fun e => ht (e ▸ hk)
    rw [Commute, SemiconjBy, contractZc_mul_pairF]; simp [hkj]
  have hQs : s.map (fun k => if k = j then dzF k else pairF k) = s.map pairF :=
    List.map_congr_left fun k hk => by simp [show k ≠ j from fun e => hs (e ▸ hk)]
  have hQt : t.map (fun k => if k = j then dzF k else pairF k) = t.map pairF :=
    List.map_congr_left fun k hk => by simp [show k ≠ j from fun e => ht (e ▸ hk)]
  rw [hermVolForm, dzcHat, h, List.map_append, List.map_append, List.map_cons, List.map_cons, hQs,
    hQt, List.prod_append, List.prod_append, List.prod_cons, List.prod_cons]
  simp only [ite_true]
  rw [← mul_apply_eq_comp, ← mul_assoc, hcs.eq, mul_assoc, ← mul_assoc (contractZc j),
    contractZc_mul_pairF, add_mul, mul_assoc (pairF j), hct.eq, mul_add, LinearMap.add_apply]
  simp only [ite_true, mul_apply_eq_comp, contractZc_unitForm, map_zero, add_zero]
  rw [show (2 : Module.End ℂ 𝔽) = (2 : ℂ) • 1 by rw [two_smul, one_add_one_eq_two]]
  simp

/-! ## `dV = (−1)^{N(N−1)/2} (i/2)^N dW` -/

/-- The indices `{xₖ, yₖ : k ∈ l}`. -/
private def blockSet (l : List (Fin N)) : Finset (Fin (N + N)) :=
  l.foldr (fun k A => insert (Fin.castAdd N k) (insert (Fin.natAdd N k) A)) ∅

private theorem mem_blockSet {l : List (Fin N)} {a : Fin (N + N)} :
    a ∈ blockSet l ↔ ∃ k ∈ l, a = Fin.castAdd N k ∨ a = Fin.natAdd N k := by
  induction l with
  | nil => simp [blockSet]
  | cons k l ih =>
    simp only [blockSet, List.foldr_cons, Finset.mem_insert, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | h | ⟨i, hi, h⟩)
      · exact ⟨k, Or.inl rfl, Or.inl h⟩
      · exact ⟨k, Or.inl rfl, Or.inr h⟩
      · exact ⟨i, Or.inr hi, h⟩
    · rintro ⟨i, (rfl | hi), h | h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨i, hi, Or.inl h⟩)
      · exact Or.inr (Or.inr ⟨i, hi, Or.inr h⟩)

private theorem blockSet_finRange : blockSet (List.finRange N) = univ := by
  ext a
  simp only [mem_blockSet, List.mem_finRange, true_and, Finset.mem_univ, iff_true]
  refine Fin.addCases (fun i => ⟨i, Or.inl rfl⟩) (fun i => ⟨i, Or.inr rfl⟩) a

/-- `(dx_k ∧ dy_k) ∧ (Π_{i ∈ l} dxᵢ ∧ dyᵢ) = (−1)^{|l|} (Π_{i ∈ k :: l})` for `k < l`. -/
private theorem pairXY_single {k : Fin N} {l : List (Fin N)} (hl : ∀ i ∈ l, k < i) (hnd : l.Nodup)
    (f : 𝔸) :
    pairXY (N := N) k (Pi.single (blockSet l) f) =
      Pi.single (blockSet (k :: l)) (((-1 : ℝ) ^ l.length) • f) := by
  have hy : Fin.natAdd N k ∉ blockSet l := fun h => by
    obtain ⟨i, hi, h | h⟩ := mem_blockSet.1 h
    · exact CliffordGens.castAdd_ne_natAdd i k h.symm
    · have := hl i hi; rw [Fin.natAdd_inj] at h; omega
  have hx : Fin.castAdd N k ∉ insert (Fin.natAdd N k) (blockSet l) := fun h => by
    rcases Finset.mem_insert.1 h with h | h
    · exact CliffordGens.castAdd_ne_natAdd k k h
    · obtain ⟨i, hi, h | h⟩ := mem_blockSet.1 h
      · have := hl i hi; rw [Fin.castAdd_inj] at h; omega
      · exact CliffordGens.castAdd_ne_natAdd k i h
  have hsy : wedgeSign (Fin.natAdd N k) (blockSet l) = (-1) ^ l.length := by
    rw [wedgeSign]
    congr 1
    have hf : (blockSet l).filter (· < Fin.natAdd N k) = (l.map (Fin.castAdd N)).toFinset := by
      ext a
      simp only [Finset.mem_filter, mem_blockSet, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨⟨i, hi, h | h⟩, hlt⟩
        · exact ⟨i, hi, h.symm⟩
        · subst h
          have := hl i hi
          rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at hlt
          rw [Fin.lt_def] at this
          omega
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, hi, Or.inl rfl⟩, ?_⟩
        rw [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd]
        omega
    rw [hf, List.toFinset_card_of_nodup (hnd.map (Fin.castAdd_injective N N)), List.length_map]
  have hsx : wedgeSign (Fin.castAdd N k) (insert (Fin.natAdd N k) (blockSet l)) = 1 := by
    rw [wedgeSign]
    have hf : (insert (Fin.natAdd N k) (blockSet l)).filter (· < Fin.castAdd N k) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, mem_blockSet, Finset.notMem_empty,
        iff_false, not_and]
      rintro (rfl | ⟨i, hi, rfl | rfl⟩) hlt <;>
        simp only [Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd] at hlt
      · omega
      · have := hl i hi; rw [Fin.lt_def] at this; omega
      · omega
    rw [hf, Finset.card_empty, pow_zero]
  rw [pairXY, mul_apply_eq_comp, wedgeC_apply, wedgeC_apply, formWedge_single]
  simp only [hy, ite_false]
  rw [formWedge_single]
  simp only [hx, ite_false, hsy, hsx, one_smul]
  rfl

/-- **`Π_{k ∈ l} (dx_k ∧ dy_k) = (−1)^{|l|(|l|−1)/2} dx^{l} ∧ dy^{l}`** for increasing `l`. -/
private theorem prod_pairXY_unitForm {l : List (Fin N)} (hl : l.Pairwise (· < ·)) :
    (l.map pairXY).prod (unitForm (N := N)) =
      Pi.single (blockSet l) (((-1 : ℝ) ^ l.length.choose 2) • (1 : 𝔸)) := by
  induction l with
  | nil => simp [unitForm, blockSet]
  | cons k l ih =>
    rw [List.pairwise_cons] at hl
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hl.2,
      pairXY_single hl.1 (hl.2.imp ne_of_lt).nodup, smul_smul, List.length_cons,
      Nat.choose_succ_succ, Nat.choose_one_right, pow_add]

/-- `Π (dzₖ ∧ dzₖᶜ) = (−2i)^{|l|} Π (dxₖ ∧ dyₖ)`. -/
private theorem prod_pairF (l : List (Fin N)) :
    (l.map pairF).prod = ((-2 * Complex.I) ^ l.length) • (l.map (pairXY (N := N))).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, pairF_eq,
      smul_mul_smul_comm, List.length_cons, pow_succ, mul_comm]

/-- The scalar `λ = (−2i)^N (−1)^{N(N−1)/2}` of `dW = λ dV`. -/
def hermVolConst (N : ℕ) : ℂ := (-2 * Complex.I) ^ N * (((-1 : ℝ) ^ N.choose 2 : ℝ) : ℂ)

/-- **(3.4)**: `dW(Z, Z†) = (−2i)^N (−1)^{N(N−1)/2} dV`, i.e. `dV = (−1)^{N(N−1)/2}(i/2)^N dW`. -/
theorem hermVolForm_eq : hermVolForm (N := N) = hermVolConst N • volForm := by
  rw [hermVolForm, prod_pairF, List.length_finRange, LinearMap.smul_apply,
    prod_pairXY_unitForm (List.pairwise_lt_finRange N), blockSet_finRange, List.length_finRange,
    hermVolConst, mul_smul, volForm]
  congr 1
  ext B
  simp only [Pi.single_apply, Pi.smul_apply]
  split_ifs
  · exact (Complex.coe_smul _ _).symm
  · simp

private theorem hermVolConst_ne_zero : hermVolConst N ≠ 0 := by
  simp [hermVolConst, Complex.I_ne_zero]

/-- **(3.4)** as printed: `dV = (−1)^{N(N−1)/2}(i/2)^N dW(Z, Z†)`. -/
theorem volForm_eq_hermVolForm :
    volForm (N := N) = ((-1 : ℂ) ^ (N * (N - 1) / 2) * (Complex.I / 2) ^ N) • hermVolForm := by
  have h1 : (Complex.I / 2) ^ N * (-2 * Complex.I) ^ N = 1 := by
    rw [← mul_pow, show Complex.I / 2 * (-2 * Complex.I) = 1 by
      ring_nf; rw [Complex.I_sq]; ring, one_pow]
  have h2 : (-1 : ℂ) ^ (N * (N - 1) / 2) * (-1 : ℂ) ^ (N * (N - 1) / 2) = 1 := by
    rw [← mul_pow]; norm_num
  rw [hermVolForm_eq, smul_smul, hermVolConst, Nat.choose_two_right]
  push_cast
  rw [show (-1 : ℂ) ^ (N * (N - 1) / 2) * (Complex.I / 2) ^ N *
      ((-2 * Complex.I) ^ N * (-1 : ℂ) ^ (N * (N - 1) / 2)) =
    ((Complex.I / 2) ^ N * (-2 * Complex.I) ^ N) *
      ((-1 : ℂ) ^ (N * (N - 1) / 2) * (-1 : ℂ) ^ (N * (N - 1) / 2)) by ring, h1, h2, one_mul,
    one_smul]

/-! ## `dV(X) = dV(X|)` -/

section BlockAnticomm

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- `a (b₁ ⋯ b_m) = (−1)^m (b₁ ⋯ b_m) a` when `a` anticommutes with each `bᵢ`. -/
private theorem mul_list_prod_of_smul_anticomm {a : R} {l : List R}
    (h : ∀ b ∈ l, a * b = (-1 : ℂ) • (b * a)) :
    a * l.prod = ((-1 : ℂ) ^ l.length) • (l.prod * a) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.prod_cons, ← mul_assoc, h b List.mem_cons_self, smul_mul_assoc, mul_assoc,
      ih fun c hc => h c (List.mem_cons_of_mem _ hc), mul_smul_comm, smul_smul, ← mul_assoc,
      List.length_cons, pow_succ']

/-- **Block anticommutation**: `(a₁ ⋯ a_k)(b₁ ⋯ b_m) = (−1)^{km} (b₁ ⋯ b_m)(a₁ ⋯ a_k)`. -/
theorem list_prod_mul_list_prod_of_smul_anticomm {l₁ l₂ : List R}
    (h : ∀ a ∈ l₁, ∀ b ∈ l₂, a * b = (-1 : ℂ) • (b * a)) :
    l₁.prod * l₂.prod = ((-1 : ℂ) ^ (l₁.length * l₂.length)) • (l₂.prod * l₁.prod) := by
  induction l₁ with
  | nil => simp
  | cons a l ih =>
    rw [List.prod_cons, mul_assoc, ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha'),
      mul_smul_comm, ← mul_assoc, mul_list_prod_of_smul_anticomm (h a List.mem_cons_self),
      smul_mul_assoc, smul_smul, mul_assoc, List.length_cons, add_mul, one_mul, pow_add]

end BlockAnticomm

private theorem wedgeC_anticomm_smul {i j : Fin (N + N)} (h : i ≠ j) :
    (wedgeC i : Module.End ℂ 𝔽) * wedgeC j = (-1 : ℂ) • (wedgeC j * wedgeC i) := by
  rw [wedgeC_anticomm h]
  refine LinearMap.ext fun ω => ?_
  rw [LinearMap.neg_apply, LinearMap.smul_apply, neg_one_smul]

/-- `dx₁ ∧ ⋯ ∧ dx_N ∧`. -/
def wedgeXs : Module.End ℂ 𝔽 := ((List.finRange N).map fun j => wedgeC (Fin.castAdd N j)).prod

/-- `dy₁ ∧ ⋯ ∧ dy_N ∧`. -/
def wedgeYs : Module.End ℂ 𝔽 := ((List.finRange N).map fun j => wedgeC (Fin.natAdd N j)).prod

/-- **`dV(X) = dx₁ ∧ ⋯ ∧ dx_N ∧ dy₁ ∧ ⋯ ∧ dy_N`**, the oriented volume element of the
coordinates `X = (x₁, …, x_N, y₁, …, y_N)`. -/
def volFormX : 𝔽 := (wedgeXs (N := N) * wedgeYs (N := N)) unitForm

/-- **`dV(X|) = dy₁ ∧ ⋯ ∧ dy_N ∧ (−dx₁) ∧ ⋯ ∧ (−dx_N)`**, the oriented volume element of the
coordinates of `X| = 𝒥[X] = (y₁, …, y_N, −x₁, …, −x_N)`. -/
def volFormXJ : 𝔽 :=
  ((wedgeYs : Module.End ℂ 𝔽) *
    ((List.finRange N).map fun j => -wedgeC (Fin.castAdd N j)).prod) unitForm

private theorem prod_map_neg_wedgeC (l : List (Fin N)) :
    (l.map fun j => -(wedgeC (Fin.castAdd N j) : Module.End ℂ 𝔽)).prod =
      ((-1 : ℂ) ^ l.length) • (l.map fun j => wedgeC (Fin.castAdd N j)).prod := by
  induction l with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ih, ← neg_one_smul ℂ,
      smul_mul_smul_comm, List.length_cons, pow_succ']

private theorem wedgeYs_mul_wedgeXs :
    (wedgeYs : Module.End ℂ 𝔽) * wedgeXs = ((-1 : ℂ) ^ (N * N)) • (wedgeXs * wedgeYs) := by
  rw [wedgeYs, wedgeXs, list_prod_mul_list_prod_of_smul_anticomm, List.length_map, List.length_map,
    List.length_finRange]
  intro a ha b hb
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨k, -, rfl⟩ := List.mem_map.1 hb
  exact wedgeC_anticomm_smul (CliffordGens.castAdd_ne_natAdd k j).symm

/-- **(3.1)**: `dV(X) = dV(X|)`. -/
theorem volFormX_eq_volFormXJ : volFormX (N := N) = volFormXJ := by
  rw [volFormXJ, prod_map_neg_wedgeC, List.length_finRange, mul_smul_comm,
    LinearMap.smul_apply, ← wedgeXs, wedgeYs_mul_wedgeXs, LinearMap.smul_apply, smul_smul,
    ← pow_add, show N + N * N = N * (N + 1) by ring,
    (Nat.even_mul_succ_self N).neg_one_pow, one_smul, volFormX]

/-- `Π_{k ∈ l} (dx_k ∧ dy_k) = (−1)^{|l|(|l|−1)/2} (Π dx_k)(Π dy_k)`. -/
private theorem prod_pairXY_eq (l : List (Fin N)) :
    (l.map (pairXY (N := N))).prod = ((-1 : ℂ) ^ l.length.choose 2) •
      ((l.map fun j => wedgeC (Fin.castAdd N j)).prod *
        (l.map fun j => wedgeC (Fin.natAdd N j)).prod) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    have hy : (wedgeC (Fin.natAdd N k) : Module.End ℂ 𝔽) *
        (l.map fun j => wedgeC (Fin.castAdd N j)).prod =
        ((-1 : ℂ) ^ l.length) • ((l.map fun j => wedgeC (Fin.castAdd N j)).prod *
          wedgeC (Fin.natAdd N k)) := by
      rw [mul_list_prod_of_smul_anticomm, List.length_map]
      intro b hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hb
      exact wedgeC_anticomm_smul (CliffordGens.castAdd_ne_natAdd j k).symm
    rw [List.map_cons, List.prod_cons, ih, mul_smul_comm, pairXY, List.map_cons, List.map_cons,
      List.prod_cons, List.prod_cons, mul_assoc, ← mul_assoc (wedgeC (Fin.natAdd N k)), hy,
      smul_mul_assoc, mul_smul_comm, smul_smul, List.length_cons, Nat.choose_succ_succ,
      Nat.choose_one_right, pow_add, mul_comm ((-1 : ℂ) ^ l.length)]
    simp only [mul_assoc]

/-- `dV(X)` is the coordinate volume form `dV`. -/
theorem volFormX_eq_volForm : volFormX (N := N) = volForm := by
  have h := prod_pairXY_unitForm (N := N) (List.pairwise_lt_finRange N)
  rw [prod_pairXY_eq, LinearMap.smul_apply, blockSet_finRange, List.length_finRange] at h
  have h2 : (-1 : ℂ) ^ N.choose 2 * (-1 : ℂ) ^ N.choose 2 = 1 := by rw [← mul_pow]; norm_num
  have h3 := congrArg (fun v : 𝔽 => ((-1 : ℂ) ^ N.choose 2) • v) h
  simp only [smul_smul, h2, one_smul] at h3
  rw [volFormX, wedgeXs, wedgeYs, h3, volForm]
  ext B
  simp only [Pi.smul_apply, Pi.single_apply]
  split_ifs
  · rw [show ((-1 : ℝ) ^ N.choose 2) • (1 : 𝔸) = ((-1 : ℂ) ^ N.choose 2) • (1 : 𝔸) by
      rw [show ((-1 : ℂ) ^ N.choose 2) = (((-1 : ℝ) ^ N.choose 2 : ℝ) : ℂ) by push_cast; rfl]
      exact (Complex.coe_smul _ _).symm, smul_smul, h2, one_smul]
  · simp

/-! ## The surface forms -/

/-- Left multiplication of the coefficients by `a`. -/
def lmulF (a : 𝔸) : Module.End ℂ 𝔽 :=
  LinearMap.pi fun B => (LinearMap.mulLeft ℂ a).comp (LinearMap.proj B)

@[simp] theorem lmulF_apply (a : 𝔸) (ω : 𝔽) (B : Finset (Fin (N + N))) :
    lmulF a ω B = a * ω B := rfl

private theorem lmulF_add (a b : 𝔸) : lmulF (N := N) (a + b) = lmulF a + lmulF b := by
  ext ω B; simp [add_mul]

private theorem lmulF_neg (a : 𝔸) : lmulF (N := N) (-a) = -lmulF a :=
  LinearMap.ext fun ω => funext fun B => by
    simp only [lmulF_apply, LinearMap.neg_apply, Pi.neg_apply]; exact neg_mul a (ω B)

private theorem lmulF_smul (c : ℂ) (a : 𝔸) : lmulF (N := N) (c • a) = c • lmulF a := by
  ext ω B; simp [smul_mul_assoc]

/-- **`dσ_X = Σⱼ eⱼ(−1)^{j−1} dx̂ⱼ + e_{N+j}(−1)^{N+j−1} dŷⱼ`**, `ℂ_{2N}`-valued. -/
def surfX : 𝔽 :=
  ∑ k, Pi.single (univ.erase k) (((-1 : ℝ) ^ (k : ℕ)) • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator k))

/-- **`dσ_{X|} = 𝒥[dσ_X]`**. -/
def surfXJ : 𝔽 :=
  ∑ k, Pi.single (univ.erase k)
    (((-1 : ℝ) ^ (k : ℕ)) • ((1 : ℂ) ⊗ₜ cliffordJ N (euclideanCliffordGenerator k)))

private theorem wedgeSign_erase (k : Fin (N + N)) : wedgeSign k (univ.erase k) = (-1) ^ (k : ℕ) := by
  rw [wedgeSign]
  congr 1
  have : (univ.erase k).filter (· < k) = univ.filter (fun a : Fin (N + N) => (a : ℕ) < k) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Fin.lt_def]
    exact ⟨fun h => ⟨trivial, h.2⟩, fun h => ⟨fun e => by subst e; omega, h.2⟩⟩
  rw [this, Fin.card_filter_val_lt, min_eq_right k.isLt.le]

/-- `∂ₖ ⌋ dV = (−1)^{k−1} dx̂ₖ`. -/
private theorem contractC_volForm (k : Fin (N + N)) :
    contractC k (volForm (N := N)) = Pi.single (univ.erase k) (((-1 : ℝ) ^ (k : ℕ)) • (1 : 𝔸)) := by
  rw [contractC_apply, volForm, formContract_single, wedgeSign_erase]
  simp

/-- **`dσ_X = Σₖ eₖ (∂ₖ ⌋ dV)`**. -/
private theorem surfX_eq_sum_contract :
    surfX (N := N) = ∑ k, lmulF ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator k) (contractC k volForm) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [contractC_volForm]
  ext B
  simp only [lmulF_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **`dσ_{X|} = Σₖ 𝒥[eₖ] (∂ₖ ⌋ dV)`**. -/
private theorem surfXJ_eq_sum_contract :
    surfXJ (N := N) =
      ∑ k, lmulF ((1 : ℂ) ⊗ₜ cliffordJ N (euclideanCliffordGenerator k)) (contractC k volForm) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [contractC_volForm]
  ext B
  simp only [lmulF_apply, Pi.single_apply]
  split_ifs <;> simp

/-- `𝔣ⱼ† = −½(eⱼ + i e_{N+j})`. -/
private theorem hermWittDagger_eq' (j : Fin N) :
    hermWittDagger j = -((1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j) +
      Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j)))) :=
  (complexEucGens (N + N)).wittDagger_eq j

/-- `𝔣ⱼ = ½(eⱼ − i e_{N+j})`. -/
private theorem hermWitt_eq' (j : Fin N) :
    hermWitt j = (1 / 2 : ℂ) • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j) -
      Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j))) :=
  (complexEucGens (N + N)).witt_eq j

variable (N) in
/-- **The constant** `(−1)^{N(N+1)/2}(2i)^N` of the Hermitean surface elements. -/
def hermSurfConst : ℂ := (-1) ^ (N * (N + 1) / 2) * (2 * Complex.I) ^ N

/-- The constant of `dσ_Z` is the constant of `dW = λ dV`. -/
theorem hermSurfConst_eq_hermVolConst : hermSurfConst N = hermVolConst N := by
  have h : N * (N + 1) / 2 = N + N.choose 2 := by
    have h2 : (N + 1).choose 2 = (N + 1) * N / 2 := by rw [Nat.choose_two_right]; simp
    rw [mul_comm, ← h2, Nat.choose_succ_succ, Nat.choose_one_right]
  rw [hermSurfConst, hermVolConst, h, pow_add, mul_pow, mul_pow]
  push_cast
  rw [show ((-2 : ℂ)) ^ N = (-1) ^ N * 2 ^ N from neg_pow 2 N]
  ring

/-- **`dσ_Z = −¼(−1)^{N(N+1)/2}(2i)^N (dσ_X − i dσ_{X|})`**. -/
def surfZ : 𝔽 := (-(1 / 4 : ℂ) * hermSurfConst N) • (surfX - Complex.I • surfXJ)

/-- **`dσ_{Z†} = −¼(−1)^{N(N+1)/2}(2i)^N (dσ_X + i dσ_{X|})`**. -/
def surfZDagger : 𝔽 := (-(1 / 4 : ℂ) * hermSurfConst N) • (surfX + Complex.I • surfXJ)

private theorem contractZ_volForm (j : Fin N) :
    contractZ j (volForm (N := N)) = ((hermVolConst N)⁻¹ * 2) • dzHat j := by
  have h := contractZ_hermVolForm (N := N) j
  rw [hermVolForm_eq, map_smul] at h
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hermVolConst_ne_zero, one_smul]

private theorem contractZc_volForm (j : Fin N) :
    contractZc j (volForm (N := N)) = ((hermVolConst N)⁻¹ * -2) • dzcHat j := by
  have h := contractZc_hermVolForm (N := N) j
  rw [hermVolForm_eq, map_smul] at h
  rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hermVolConst_ne_zero, one_smul]

/-- **[BDKDeS08, §4, p. 10], [BDKDeSPS09, §3]: `dσ_Z = Σⱼ 𝔣ⱼ† dẑⱼ`**. -/
theorem surfZ_eq_sum : surfZ (N := N) = ∑ j, lmulF (hermWittDagger j) (dzHat j) := by
  have key : ∀ j : Fin N,
      lmulF ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j) -
          Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ N (euclideanCliffordGenerator (Fin.castAdd N j))))
          (contractC (Fin.castAdd N j) volForm) +
        lmulF ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j) -
          Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ N (euclideanCliffordGenerator (Fin.natAdd N j))))
          (contractC (Fin.natAdd N j) volForm) =
      (-4 * (hermVolConst N)⁻¹) • lmulF (hermWittDagger j) (dzHat j) := fun j => by
    have hz := contractZ_volForm (N := N) j
    rw [contractZ, LinearMap.sub_apply, LinearMap.smul_apply] at hz
    rw [cliffordJ_generator_castAdd, cliffordJ_generator_natAdd, hermWittDagger_eq',
      TensorProduct.tmul_neg, smul_neg, sub_neg_eq_add,
      show (1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j) -
        Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j)) =
        (-Complex.I) • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j) +
          Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j))) by
        rw [smul_add, smul_smul, show -Complex.I * Complex.I = 1 by rw [neg_mul, Complex.I_mul_I,
          neg_neg], one_smul, neg_smul]; abel,
      lmulF_smul, LinearMap.smul_apply, ← map_smul, ← map_add, neg_smul, ← sub_eq_add_neg, hz,
      lmulF_neg, lmulF_smul, LinearMap.neg_apply, LinearMap.smul_apply, map_smul]
    module
  have hsum : surfX (N := N) - Complex.I • surfXJ = ∑ k, lmulF ((1 : ℂ) ⊗ₜ
      euclideanCliffordGenerator k - Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ N
        (euclideanCliffordGenerator k))) (contractC k volForm) := by
    rw [surfX_eq_sum_contract, surfXJ_eq_sum_contract, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg (lmulF _ _), sub_eq_add_neg _ (Complex.I • _), lmulF_add, lmulF_neg,
      lmulF_smul]
    rfl
  rw [surfZ, hsum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  simp only [key]
  rw [← Finset.smul_sum, smul_smul, hermSurfConst_eq_hermVolConst,
    show -(1 / 4 : ℂ) * hermVolConst N * (-4 * (hermVolConst N)⁻¹) = 1 by
      field_simp [hermVolConst_ne_zero], one_smul]

/-- **[BDKDeS08, §4, p. 10], [BDKDeSPS09, §3]: `dσ_{Z†} = Σⱼ 𝔣ⱼ dẑⱼᶜ`**. -/
theorem surfZDagger_eq_sum : surfZDagger (N := N) = ∑ j, lmulF (hermWitt j) (dzcHat j) := by
  have key : ∀ j : Fin N,
      lmulF ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j) +
          Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ N (euclideanCliffordGenerator (Fin.castAdd N j))))
          (contractC (Fin.castAdd N j) volForm) +
        lmulF ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j) +
          Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ N (euclideanCliffordGenerator (Fin.natAdd N j))))
          (contractC (Fin.natAdd N j) volForm) =
      (-4 * (hermVolConst N)⁻¹) • lmulF (hermWitt j) (dzcHat j) := fun j => by
    have hz := contractZc_volForm (N := N) j
    rw [contractZc, LinearMap.add_apply, LinearMap.smul_apply] at hz
    rw [cliffordJ_generator_castAdd, cliffordJ_generator_natAdd, hermWitt_eq',
      TensorProduct.tmul_neg, smul_neg, ← sub_eq_add_neg,
      show (1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j) +
        Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j)) =
        Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd N j) -
          Complex.I • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd N j))) by
        rw [smul_sub, smul_smul, Complex.I_mul_I, neg_smul, one_smul, sub_neg_eq_add]
        exact add_comm _ _,
      lmulF_smul, LinearMap.smul_apply, ← map_smul, ← map_add, hz, lmulF_smul,
      LinearMap.smul_apply, map_smul]
    module
  have hsum : surfX (N := N) + Complex.I • surfXJ = ∑ k, lmulF ((1 : ℂ) ⊗ₜ
      euclideanCliffordGenerator k + Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ N
        (euclideanCliffordGenerator k))) (contractC k volForm) := by
    rw [surfX_eq_sum_contract, surfXJ_eq_sum_contract, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [lmulF_add, lmulF_smul]
    rfl
  rw [surfZDagger, hsum, Fin.sum_univ_add, ← Finset.sum_add_distrib]
  simp only [key]
  rw [← Finset.smul_sum, smul_smul, hermSurfConst_eq_hermVolConst,
    show -(1 / 4 : ℂ) * hermVolConst N * (-4 * (hermVolConst N)⁻¹) = 1 by
      field_simp [hermVolConst_ne_zero], one_smul]

/-! ## Forms on a hypersurface -/

/-- **The value of a `(2N − 1)`-form on the oriented tangent space of a hypersurface with unit
normal `ν`**: `Σₖ (−1)^{k−1} νₖ ω_{Êₖ}`, so that `dx̂ₖ` restricts to `(−1)^{k−1} νₖ dS`. -/
def evalNormal (ω : 𝔽) (ν : Fin (N + N) → ℝ) : 𝔸 :=
  ∑ k : Fin (N + N), ((-1 : ℝ) ^ (k : ℕ) * ν k) • ω (univ.erase k)

private theorem single_erase_apply (l k : Fin (N + N)) (a : 𝔸) :
    (Pi.single (univ.erase l) a : 𝔽) (univ.erase k) = if k = l then a else 0 := by
  by_cases h : k = l
  · subst h; simp
  · have h' : univ.erase k ≠ univ.erase l :=
      fun e => h ((Finset.erase_inj _ (Finset.mem_univ k)).1 e)
    simp [h', h]

/-- `Σₖ (Σₗ dx̂ₗ aₗ)` read at `ν`: `Σₖ νₖ aₖ`. -/
private theorem evalNormal_sum_single (a : Fin (N + N) → 𝔸) (ν : Fin (N + N) → ℝ) :
    evalNormal (∑ l, Pi.single (univ.erase l) (((-1 : ℝ) ^ (l : ℕ)) • a l)) ν = ∑ k, ν k • a k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_apply, Finset.sum_eq_single k (fun l _ hl => by
    rw [single_erase_apply]; simp [Ne.symm hl]) (by simp), single_erase_apply]
  simp only [ite_true, smul_smul]
  congr 1
  rw [mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem ι_eq_sum_generator (ν : Fin (N + N) → ℝ) :
    CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν =
      ∑ k, ν k • euclideanCliffordGenerator k := by
  conv_lhs => rw [show ν = ∑ k, ν k • standardBasisVector k from by
    ext i; simp [standardBasisVector, Pi.single_apply]]
  rw [map_sum]
  simp [euclideanCliffordGenerator, map_smul]

/-- **`dσ_X = ν dS`**: `dσ_X` read at the normal `ν` is the Clifford vector `ν`. -/
private theorem evalNormal_surfX (ν : Fin (N + N) → ℝ) :
    evalNormal (surfX (N := N)) ν =
      (1 : ℂ) ⊗ₜ CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν := by
  rw [surfX, evalNormal_sum_single, ι_eq_sum_generator, TensorProduct.tmul_sum]
  simp [TensorProduct.tmul_smul]

/-- **`dσ_{X|} = ν| dS`**. -/
private theorem evalNormal_surfXJ (ν : Fin (N + N) → ℝ) :
    evalNormal (surfXJ (N := N)) ν =
      (1 : ℂ) ⊗ₜ cliffordJ N (CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν) := by
  rw [surfXJ, evalNormal_sum_single, ι_eq_sum_generator, map_sum, TensorProduct.tmul_sum]
  simp [TensorProduct.tmul_smul, map_smul]

/-- **`dσ_Z` read at `ν`**: `−¼(−1)^{N(N+1)/2}(2i)^N (ν − iν|)`. -/
theorem evalNormal_surfZ (ν : Fin (N + N) → ℝ) :
    evalNormal (surfZ (N := N)) ν = (-(1 / 4 : ℂ) * hermSurfConst N) •
      ((1 : ℂ) ⊗ₜ CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν - Complex.I •
        ((1 : ℂ) ⊗ₜ cliffordJ N (CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν))) := by
  rw [← evalNormal_surfX, ← evalNormal_surfXJ, surfZ]
  simp only [evalNormal, Pi.smul_apply, Pi.sub_apply, smul_sub, Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm _ (-(1 / 4 : ℂ) * hermSurfConst N), smul_comm _ (-(1 / 4 : ℂ) * hermSurfConst N),
    smul_comm _ Complex.I]

/-- **`dσ_{Z†}` read at `ν`**: `−¼(−1)^{N(N+1)/2}(2i)^N (ν + iν|)`. -/
theorem evalNormal_surfZDagger (ν : Fin (N + N) → ℝ) :
    evalNormal (surfZDagger (N := N)) ν = (-(1 / 4 : ℂ) * hermSurfConst N) •
      ((1 : ℂ) ⊗ₜ CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν + Complex.I •
        ((1 : ℂ) ⊗ₜ cliffordJ N (CliffordAlgebra.ι (euclideanQuadraticForm (N + N)) ν))) := by
  rw [← evalNormal_surfX, ← evalNormal_surfXJ, surfZDagger]
  simp only [evalNormal, Pi.smul_apply, Pi.add_apply, smul_add, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm _ (-(1 / 4 : ℂ) * hermSurfConst N), smul_comm _ (-(1 / 4 : ℂ) * hermSurfConst N),
    smul_comm _ Complex.I]

end CliffordAnalysis
