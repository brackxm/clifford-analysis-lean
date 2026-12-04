/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-!
# Complex structures and maximal isotropic subspaces

[DSS92, I.4.7.1, pp. 110–113]: a complex structure on `ℝ^{2m}` is a `J` with `J² = −1`; for `J`
also orthogonal, its eigenspace `W_J = {v − i J v} = ker (J_ℂ − i)` (`complexStructureSpace`) is
a maximal isotropic subspace of `ℂ^{2m}`. Both `W_J` and `W̄_J = ker (J_ℂ + i)` are isotropic,
`B(v, w) = B(Jv, Jw) = −B(v, w)` (`isotropic_complexStructureSpace`), and they span `ℂ^{2m}`
with zero intersection, `v = ½(v − iJv) + ½(v + iJv)` (`complexStructureSpace_sup`,
`complexStructureSpace_inf`); as no isotropic subspace exceeds dimension `m`
(`finrank_le_of_isotropic`), both have dimension exactly `m` (`finrank_complexStructureSpace`).
`W_J` determines `J` (`eq_of_complexStructureSpace_eq`): `J` is `i` on `W_J` and `−i` on its
conjugate. The standard structure `J₀ (v₀, v₁) = (v₁, −v₀)` (`standardComplexStructure`) has
`W_{J₀}` the kernel of `v ↦ (v₀ⱼ + i v₁ⱼ)ⱼ` (`vacuumConstraint`, of dimension `m`:
`finrank_ker_vacuumConstraint`), which is the annihilator of the vacuum of the Fock space
(`complexStructureSpace_standard`).

Conversely every maximal isotropic `W` is some `W_J` (`exists_complexStructure_of_isotropic`):
`W` meets its conjugate `W̄` (`conjSubspace`) in `0`, `B(v, v̄) = ∑ |vₚ|²`
(`inf_conjSubspace`), and has its dimension (`finrank_conjSubspace`), so `ℂ^{2m} = W ⊕ W̄`
(`isCompl_conjSubspace`); the map `i` on `W`, `−i` on `W̄` (`isotropicComplexStructureC`) commutes
with the conjugation, so it is a real `J` (`isotropicComplexStructure`), of square `−1`, keeping
`B` since `W` and `W̄` are isotropic. So `J ↦ W_J` is a bijection from the orthogonal complex
structures onto the maximal isotropic subspaces, as in the source.

The real group `O(2m)` acts transitively on the maximal isotropic subspaces
(`exists_orthogonal_map_ker_vacuumConstraint`) [DSS92, I.4.9.2, p. 128]: a Hermitian-orthonormal
family `(fⱼ)` of `W` (`exists_hermitian_orthonormal`, Gram–Schmidt in `EuclideanSpace`) has
`Re fⱼ`, `Im fⱼ` orthogonal of norm `1/√2`, `W` being isotropic, so the matrix `R` with columns
`√2 Re fⱼ`, `√2 Im fⱼ` is orthogonal and carries the vacuum's annihilator onto `W`. As
`W_{R J Rᵀ} = R_ℂ W_J` (`map_complexStructureSpace`), every orthogonal complex structure is
`R J₀ Rᵀ` for an orthogonal `R` (`exists_orthogonal_eq_conj_standardComplexStructure`), so has
determinant `1` (`det_eq_one_of_complexStructure`) [DSS92, I.4.7.1, p. 112].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix

namespace ClassicalAnalysis

variable {m : ℕ}

local notation "𝕍" => Fin 2 × Fin m → ℂ

/-- The linear map `v ↦ (v₀ⱼ + i v₁ⱼ)ⱼ`, whose kernel annihilates the vacuum. -/
def vacuumConstraint : (Fin 2 × Fin m → ℂ) →ₗ[ℂ] Fin m → ℂ where
  toFun v j := v (0, j) + Complex.I * v (1, j)
  map_add' v w := funext fun j => by simp only [Pi.add_apply]; ring
  map_smul' c v := funext fun j => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- **The annihilator of the vacuum has dimension `m`**, half of `2m`: a maximal isotropic
subspace [DSS92, I.4.9.2, p. 128]. -/
theorem finrank_ker_vacuumConstraint :
    Module.finrank ℂ (LinearMap.ker (vacuumConstraint (m := m))) = m := by
  have hsurj : Function.Surjective (vacuumConstraint (m := m)) := fun y =>
    ⟨fun p => if p.1 = 0 then y p.2 else 0, funext fun j => by simp [vacuumConstraint]⟩
  have h := LinearMap.finrank_range_add_finrank_ker (vacuumConstraint (m := m))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
  omega

/-- **An isotropic subspace of `ℂ^{2m}` has dimension at most `m`**: it lies in its own orthogonal,
of dimension `2m` minus its own, the form `∑ vₚ wₚ` being nondegenerate. -/
theorem finrank_le_of_isotropic (W : Submodule ℂ (Fin 2 × Fin m → ℂ))
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) : Module.finrank ℂ W ≤ m := by
  set B := Matrix.toBilin' (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ)
  have hB : B.Nondegenerate :=
    (Matrix.nondegenerate_toBilin'_iff).mpr (Matrix.nondegenerate_of_det_ne_zero (by simp))
  have hBapply : ∀ v w : Fin 2 × Fin m → ℂ, B v w = ∑ p, v p * w p := fun v w => by
    simp [B, Matrix.toBilin'_apply, Matrix.one_apply, Finset.sum_ite_eq, mul_comm]
  have hle : W ≤ B.orthogonal W := fun w hw => by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro v hv
    show B v w = 0
    rw [hBapply]
    exact hW v hv w hw
  have h1 := Submodule.finrank_mono hle
  have h2 := LinearMap.BilinForm.finrank_orthogonal hB W
  have h3 : Module.finrank ℂ (Fin 2 × Fin m → ℂ) = 2 * m := by simp
  rw [h3] at h2
  omega


/-- The complexification `J_ℂ` of a real matrix. -/
abbrev complexify (J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℂ :=
  J.map (↑)

/-- The eigenspace `W_J = {v − i J v} = ker (J_ℂ − i)` of a complex structure. -/
def complexStructureSpace (J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) (c : ℂ) :
    Submodule ℂ 𝕍 :=
  LinearMap.ker (Matrix.toLin' (complexify J) - c • LinearMap.id)

theorem mem_complexStructureSpace {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} {c : ℂ} {v : 𝕍} :
    v ∈ complexStructureSpace J c ↔ complexify J *ᵥ v = c • v := by
  rw [complexStructureSpace, LinearMap.mem_ker, LinearMap.sub_apply, Matrix.toLin'_apply,
    LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]

theorem complexify_mul (J K : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) :
    complexify (J * K) = complexify J * complexify K :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem complexify_one : complexify (1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) = 1 := by
  ext p q
  simp [Matrix.one_apply, apply_ite]

theorem complexify_neg_one :
    complexify (-1 : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) = -1 := by
  ext p q
  simp [Matrix.one_apply, apply_ite]

/-- An orthogonal `J` keeps the bilinear form `∑ vₚ wₚ` on `ℂ^{2m}`. -/
theorem dotProduct_complexify_mulVec {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : Jᵀ * J = 1) (v w : 𝕍) :
    (complexify J *ᵥ v) ⬝ᵥ (complexify J *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, ← transpose_map,
    ← complexify_mul, hJ]
  simp

/-- **The eigenspaces of an orthogonal complex structure are isotropic** [DSS92, I.4.7.1,
p. 112]: `B(v, w) = B(Jv, Jw) = c² B(v, w)` with `c² = −1`. -/
theorem isotropic_complexStructureSpace {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : Jᵀ * J = 1) {c : ℂ} (hc : c * c = -1) {v w : 𝕍} (hv : v ∈ complexStructureSpace J c)
    (hw : w ∈ complexStructureSpace J c) : ∑ p, v p * w p = 0 := by
  rw [mem_complexStructureSpace] at hv hw
  have h := dotProduct_complexify_mulVec hJ v w
  rw [hv, hw, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, hc] at h
  have h2 : v ⬝ᵥ w = 0 := by linear_combination (-1 / 2 : ℂ) * h
  simpa [dotProduct] using h2

theorem complexify_mul_self {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} (hJ : J * J = -1) :
    complexify J * complexify J = -1 := by
  rw [← complexify_mul, hJ, complexify_neg_one]

theorem half_sub_mem_complexStructureSpace {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) (v : 𝕍) :
    (1 / 2 : ℂ) • (v - Complex.I • (complexify J *ᵥ v)) ∈ complexStructureSpace J Complex.I := by
  have hJv : complexify J *ᵥ (complexify J *ᵥ v) = -v := by
    rw [mulVec_mulVec, complexify_mul_self hJ, neg_mulVec, one_mulVec]
  rw [mem_complexStructureSpace, mulVec_smul, mulVec_sub, mulVec_smul, hJv]
  match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * Complex.I_mul_I

/-- **`ℂ^{2m} = W ⊕ W̄`** [DSS92, I.4.7.1, p. 111]: `v = ½(v − iJv) + ½(v + iJv)`. -/
theorem complexStructureSpace_sup {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} (hJ : J * J = -1) :
    complexStructureSpace J Complex.I ⊔ complexStructureSpace J (-Complex.I) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => Submodule.mem_sup.mpr
    ⟨(1 / 2 : ℂ) • (v - Complex.I • (complexify J *ᵥ v)), half_sub_mem_complexStructureSpace hJ v,
      (1 / 2 : ℂ) • (v + Complex.I • (complexify J *ᵥ v)), ?_, ?_⟩
  · have hJv : complexify J *ᵥ (complexify J *ᵥ v) = -v := by
      rw [mulVec_mulVec, complexify_mul_self hJ, neg_mulVec, one_mulVec]
    rw [mem_complexStructureSpace, mulVec_smul, mulVec_add, mulVec_smul, hJv]
    match_scalars <;> first | ring1 | linear_combination (1 / 2 : ℂ) * Complex.I_mul_I
  · module

theorem complexStructureSpace_inf {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} :
    complexStructureSpace J Complex.I ⊓ complexStructureSpace J (-Complex.I) = ⊥ := by
  refine eq_bot_iff.mpr fun v hv => ?_
  obtain ⟨h1, h2⟩ := hv
  rw [SetLike.mem_coe, mem_complexStructureSpace] at h1 h2
  rw [h1, neg_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at h2
  exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp h2).resolve_left (by simp))

/-- **The eigenspace of a complex structure is maximal isotropic** [DSS92, I.4.7.1, p. 112]: for
`J` orthogonal with `J² = −1`, `W_J = {v − i J v}` is isotropic of dimension `m`. -/
theorem finrank_complexStructureSpace {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) (hJo : Jᵀ * J = 1) :
    Module.finrank ℂ (complexStructureSpace J Complex.I) = m := by
  have h1 := finrank_le_of_isotropic _ fun v hv w hw =>
    isotropic_complexStructureSpace hJo Complex.I_mul_I hv hw
  have h2 := finrank_le_of_isotropic _ fun v hv w hw =>
    isotropic_complexStructureSpace hJo (c := -Complex.I) (by rw [neg_mul_neg, Complex.I_mul_I])
      hv hw
  have h := Submodule.finrank_sup_add_finrank_inf_eq (complexStructureSpace J Complex.I)
    (complexStructureSpace J (-Complex.I))
  rw [complexStructureSpace_sup hJ, complexStructureSpace_inf, finrank_top, finrank_bot,
    add_zero, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  omega

variable (m) in
/-- The standard complex structure `J₀ (v₀, v₁) = (v₁, −v₀)` on `ℝ^{2m} = ℝ^m × ℝ^m`. -/
def standardComplexStructure : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ := fun p q =>
  if p.2 = q.2 then (if p.1 = 0 ∧ q.1 = 1 then 1 else if p.1 = 1 ∧ q.1 = 0 then -1 else 0) else 0

theorem complexify_standardComplexStructure_mulVec (v : 𝕍) (j : Fin m) :
    (complexify (standardComplexStructure m) *ᵥ v) (0, j) = v (1, j) ∧
      (complexify (standardComplexStructure m) *ᵥ v) (1, j) = -v (0, j) := by
  constructor <;>
    simp [standardComplexStructure, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      apply_ite (fun x : ℝ => (x : ℂ))]

/-- **The vacuum's annihilator is the eigenspace of the standard complex structure**
[DSS92, I.4.7.1–I.4.7.2, pp. 110–113]: `v · 1 = 0` exactly when `J₀ v = i v`. -/
theorem complexStructureSpace_standard :
    complexStructureSpace (standardComplexStructure m) Complex.I =
      LinearMap.ker (vacuumConstraint (m := m)) := by
  ext v
  rw [mem_complexStructureSpace, LinearMap.mem_ker, funext_iff, funext_iff]
  constructor
  · intro h j
    have h1 := h (1, j)
    rw [(complexify_standardComplexStructure_mulVec v j).2, Pi.smul_apply, smul_eq_mul] at h1
    change v (0, j) + Complex.I * v (1, j) = 0
    linear_combination -h1
  · intro h p
    obtain ⟨a, j⟩ := p
    have hj : v (0, j) + Complex.I * v (1, j) = 0 := h j
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl
    · rw [(complexify_standardComplexStructure_mulVec v j).1, Pi.smul_apply, smul_eq_mul]
      linear_combination (-Complex.I) * hj + v (1, j) * Complex.I_mul_I
    · rw [(complexify_standardComplexStructure_mulVec v j).2, Pi.smul_apply, smul_eq_mul]
      linear_combination -hj

theorem star_smul_vector (c : ℂ) (v : 𝕍) : star (c • v) = star c • star v :=
  funext fun p => by simp

theorem complexify_mulVec_star (J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ) (v : 𝕍) :
    complexify J *ᵥ star v = star (complexify J *ᵥ v) := by
  funext p
  simp [Matrix.mulVec, dotProduct, star_sum, mul_comm]

/-- **A complex structure is determined by its eigenspace** [DSS92, I.4.7.1, p. 111]: `W_J = W_K`
forces `J = K`, `K` being `i` on `W_J` and `−i` on its conjugate. -/
theorem eq_of_complexStructureSpace_eq {J K : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) (h : complexStructureSpace J Complex.I = complexStructureSpace K Complex.I) :
    J = K := by
  have key : ∀ u : 𝕍, star u = u → complexify K *ᵥ u = complexify J *ᵥ u := by
    intro u hu
    set w := (1 / 2 : ℂ) • (u - Complex.I • (complexify J *ᵥ u))
    have hw : complexify K *ᵥ w = Complex.I • w :=
      mem_complexStructureSpace.mp (h ▸ half_sub_mem_complexStructureSpace hJ u)
    have hJu : star (complexify J *ᵥ u) = complexify J *ᵥ u := by
      rw [← complexify_mulVec_star, hu]
    have hsw : star w = (1 / 2 : ℂ) • (u + Complex.I • (complexify J *ᵥ u)) := by
      funext p
      have h1 := congrFun hu p
      have h2 := congrFun hJu p
      simp only [Pi.star_apply, Complex.star_def] at h1 h2
      simp only [w, Pi.star_apply, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul,
        Complex.star_def, map_mul, map_sub, h1, h2, Complex.conj_I, map_div₀, map_one, map_ofNat]
      ring
    have hKsw : complexify K *ᵥ star w = -Complex.I • star w := by
      rw [complexify_mulVec_star, hw, star_smul_vector, Complex.star_def, Complex.conj_I]
    have hu' : u = w + star w := by
      rw [hsw]
      module
    conv_lhs => rw [hu']
    rw [mulVec_add, hw, hKsw, hsw]
    simp only [w]
    match_scalars <;> first | ring1 | linear_combination (-1 : ℂ) * Complex.I_mul_I
  ext p q
  have := congrFun (key (fun r => (((Pi.single q (1 : ℝ) : Fin 2 × Fin m → ℝ) r : ℝ) : ℂ))
    (funext fun r => by simp))
    p
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, apply_ite (fun x : ℝ => (x : ℂ))] using
    this.symm

/-! ### The converse: every maximal isotropic subspace is some `W_J` -/

/-- The conjugate `W̄ = {v̄ : v ∈ W}` of a subspace. -/
def conjSubspace (W : Submodule ℂ 𝕍) : Submodule ℂ 𝕍 where
  carrier := {v | star v ∈ W}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, star_add] at *
    exact W.add_mem ha hb
  zero_mem' := by simp
  smul_mem' c v hv := by
    simp only [Set.mem_ofPred_eq] at *
    rw [star_smul_vector]
    exact W.smul_mem _ hv

theorem mem_conjSubspace {W : Submodule ℂ 𝕍} {v : 𝕍} : v ∈ conjSubspace W ↔ star v ∈ W := Iff.rfl

theorem conjSubspace_conjSubspace (W : Submodule ℂ 𝕍) : conjSubspace (conjSubspace W) = W := by
  ext v
  rw [mem_conjSubspace, mem_conjSubspace, star_star]

theorem isotropic_conjSubspace {W : Submodule ℂ 𝕍}
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) :
    ∀ v ∈ conjSubspace W, ∀ w ∈ conjSubspace W, ∑ p, v p * w p = 0 := by
  intro v hv w hw
  have h := congrArg star (hW _ hv _ hw)
  simpa [star_sum, mul_comm] using h

/-- An isotropic subspace meets its conjugate in `0`: `B(v, v̄) = ∑ |vₚ|²`. -/
theorem inf_conjSubspace {W : Submodule ℂ 𝕍} (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) :
    W ⊓ conjSubspace W = ⊥ := by
  refine eq_bot_iff.mpr fun v hv => ?_
  obtain ⟨h1, h2⟩ := hv
  have h := congrArg Complex.re (hW v h1 _ (mem_conjSubspace.mp h2))
  simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum,
    Complex.ofReal_re, Complex.zero_re] at h
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Complex.normSq_nonneg (v p)).mp h
  exact (Submodule.mem_bot ℂ).mpr
    (funext fun p => Complex.normSq_eq_zero.mp (h0 p (Finset.mem_univ p)))

theorem finrank_le_finrank_conjSubspace (W : Submodule ℂ 𝕍) :
    Module.finrank ℂ W ≤ Module.finrank ℂ (conjSubspace W) := by
  set b := Module.finBasis ℂ W
  let f : Fin (Module.finrank ℂ W) → conjSubspace W := fun i =>
    ⟨star (b i : 𝕍), mem_conjSubspace.mpr (by rw [star_star]; exact (b i).2)⟩
  have hf : LinearIndependent ℂ f := by
    refine LinearIndependent.of_comp (conjSubspace W).subtype ?_
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h := congrArg star hc
    simp only [Function.comp_apply, Submodule.subtype_apply, star_sum, star_smul_vector,
      star_star, star_zero, f] at h
    have h' : ∑ j, star (c j) • b j = 0 := Subtype.ext (by simpa using h)
    have := Fintype.linearIndependent_iff.mp b.linearIndependent _ h' i
    simpa using this
  simpa using hf.fintype_card_le_finrank

theorem finrank_conjSubspace (W : Submodule ℂ 𝕍) :
    Module.finrank ℂ (conjSubspace W) = Module.finrank ℂ W := by
  refine le_antisymm ?_ (finrank_le_finrank_conjSubspace W)
  have := finrank_le_finrank_conjSubspace (conjSubspace W)
  rwa [conjSubspace_conjSubspace] at this

/-- **A maximal isotropic subspace and its conjugate are complementary** [DSS92, I.4.7.1,
p. 112]. -/
theorem isCompl_conjSubspace {W : Submodule ℂ 𝕍} (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0)
    (hm : Module.finrank ℂ W = m) : IsCompl W (conjSubspace W) := by
  have hinf := inf_conjSubspace hW
  refine ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr ?_⟩
  refine Submodule.eq_top_of_finrank_eq ?_
  have h := Submodule.finrank_sup_add_finrank_inf_eq W (conjSubspace W)
  rw [hinf, finrank_bot, add_zero, finrank_conjSubspace, hm] at h
  rw [h, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  ring

/-- The complex-linear `J_ℂ`, `i` on `W` and `−i` on `W̄`. -/
def isotropicComplexStructureC {W : Submodule ℂ 𝕍} (h : IsCompl W (conjSubspace W)) :
    𝕍 →ₗ[ℂ] 𝕍 :=
  LinearMap.ofIsCompl h (Complex.I • W.subtype) ((-Complex.I) • (conjSubspace W).subtype)

theorem isotropicComplexStructureC_add {W : Submodule ℂ 𝕍} (h : IsCompl W (conjSubspace W))
    {a b : 𝕍} (ha : a ∈ W) (hb : b ∈ conjSubspace W) :
    isotropicComplexStructureC h (a + b) = Complex.I • a - Complex.I • b := by
  rw [map_add, isotropicComplexStructureC,
    show a = ((⟨a, ha⟩ : W) : 𝕍) from rfl, show b = ((⟨b, hb⟩ : conjSubspace W) : 𝕍) from rfl,
    LinearMap.ofIsCompl_apply_left, LinearMap.ofIsCompl_apply_right]
  simp [sub_eq_add_neg]

theorem exists_add_of_isCompl {W : Submodule ℂ 𝕍} (h : IsCompl W (conjSubspace W)) (x : 𝕍) :
    ∃ a ∈ W, ∃ b ∈ conjSubspace W, a + b = x :=
  Submodule.mem_sup.mp (h.sup_eq_top ▸ Submodule.mem_top)

theorem isotropicComplexStructureC_star {W : Submodule ℂ 𝕍} (h : IsCompl W (conjSubspace W))
    (x : 𝕍) : isotropicComplexStructureC h (star x) = star (isotropicComplexStructureC h x) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_isCompl h x
  have ha' : star a ∈ conjSubspace W := mem_conjSubspace.mpr (by rwa [star_star])
  rw [star_add, add_comm, isotropicComplexStructureC_add h hb ha',
    isotropicComplexStructureC_add h ha hb, star_sub, star_smul_vector, star_smul_vector,
    Complex.star_def, Complex.conj_I]
  module

theorem isotropicComplexStructureC_mul_self {W : Submodule ℂ 𝕍} (h : IsCompl W (conjSubspace W))
    (x : 𝕍) : isotropicComplexStructureC h (isotropicComplexStructureC h x) = -x := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_isCompl h x
  rw [isotropicComplexStructureC_add h ha hb, sub_eq_add_neg, ← neg_smul,
    isotropicComplexStructureC_add h (W.smul_mem _ ha) ((conjSubspace W).smul_mem _ hb)]
  match_scalars <;> linear_combination Complex.I_mul_I

theorem isotropicComplexStructureC_dotProduct {W : Submodule ℂ 𝕍}
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) (h : IsCompl W (conjSubspace W)) (x y : 𝕍) :
    isotropicComplexStructureC h x ⬝ᵥ isotropicComplexStructureC h y = x ⬝ᵥ y := by
  obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_isCompl h x
  obtain ⟨c, hc, d, hd, rfl⟩ := exists_add_of_isCompl h y
  have hac : a ⬝ᵥ c = 0 := hW a ha c hc
  have hbd : b ⬝ᵥ d = 0 := isotropic_conjSubspace hW b hb d hd
  rw [isotropicComplexStructureC_add h ha hb, isotropicComplexStructureC_add h hc hd]
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, hac, hbd]
  linear_combination (-(b ⬝ᵥ c + a ⬝ᵥ d)) * Complex.I_mul_I

/-- The real matrix of `J_ℂ`, real because `J_ℂ` commutes with the conjugation. -/
def isotropicComplexStructure {W : Submodule ℂ 𝕍} (h : IsCompl W (conjSubspace W)) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  fun p q => (isotropicComplexStructureC h (Pi.single q 1) p).re

theorem complexify_isotropicComplexStructure {W : Submodule ℂ 𝕍}
    (h : IsCompl W (conjSubspace W)) :
    complexify (isotropicComplexStructure h) =
      LinearMap.toMatrix' (isotropicComplexStructureC h) := by
  ext p q
  have hs : star (Pi.single q (1 : ℂ) : 𝕍) = Pi.single q 1 := funext fun r => by
    by_cases hr : r = q
    · subst hr; simp
    · simp [hr]
  have h1 := congrFun (isotropicComplexStructureC_star h (Pi.single q 1)) p
  rw [hs] at h1
  simp only [Pi.star_apply, Complex.star_def] at h1
  rw [LinearMap.toMatrix'_apply]
  change ((isotropicComplexStructureC h (Pi.single q 1) p).re : ℂ) = _
  exact Complex.ext rfl (by rw [Complex.ofReal_im, ← Complex.conj_eq_iff_im.mp h1.symm])

theorem complexify_isotropicComplexStructure_mulVec {W : Submodule ℂ 𝕍}
    (h : IsCompl W (conjSubspace W)) (v : 𝕍) :
    complexify (isotropicComplexStructure h) *ᵥ v = isotropicComplexStructureC h v := by
  rw [complexify_isotropicComplexStructure, LinearMap.toMatrix'_mulVec]

theorem complexify_injective :
    Function.Injective (complexify : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ → _) :=
  Matrix.map_injective Complex.ofReal_injective

/-- **Every maximal isotropic subspace comes from a complex structure** [DSS92, I.4.7.1,
pp. 112–113]: an isotropic `W ⊆ ℂ^{2m}` of dimension `m` is `W_J` for a real `J` orthogonal with
`J² = −1`, the one that is `i` on `W` and `−i` on `W̄`. -/
theorem exists_complexStructure_of_isotropic {W : Submodule ℂ 𝕍}
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) (hm : Module.finrank ℂ W = m) :
    ∃ J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ,
      J * J = -1 ∧ Jᵀ * J = 1 ∧ complexStructureSpace J Complex.I = W := by
  have h := isCompl_conjSubspace hW hm
  set J := isotropicComplexStructure h
  have hJv := complexify_isotropicComplexStructure_mulVec h
  have hc1 := complexify_one (m := m)
  refine ⟨J, complexify_injective ?_, complexify_injective ?_, ?_⟩
  · rw [complexify_mul]
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have hneg := complexify_neg_one (m := m)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, hJv, hJv,
      isotropicComplexStructureC_mul_self, hneg, neg_mulVec, one_mulVec]
  · rw [complexify_mul, hc1, show complexify Jᵀ = (complexify J)ᵀ from rfl]
    ext p q
    have := isotropicComplexStructureC_dotProduct hW h (Pi.single p 1) (Pi.single q 1)
    rw [← hJv, ← hJv, mulVec_single_one, mulVec_single_one] at this
    simp only [Matrix.mul_apply, transpose_apply, dotProduct, col_apply] at this ⊢
    rw [this]
    simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  · ext v
    rw [mem_complexStructureSpace, hJv]
    constructor
    · intro hv
      obtain ⟨a, ha, b, hb, rfl⟩ := exists_add_of_isCompl h v
      rw [isotropicComplexStructureC_add h ha hb] at hv
      have hb0 : b = 0 := by
        have h2 : (2 * Complex.I) • b = 0 := by
          linear_combination (norm := module) (-1 : ℂ) • hv
        exact (smul_eq_zero.mp h2).resolve_left (by simp)
      rw [hb0, add_zero]
      exact ha
    · intro hv
      have := isotropicComplexStructureC_add h hv (conjSubspace W).zero_mem
      rwa [add_zero, smul_zero, sub_zero] at this

/-! ### `O(2m)` acts transitively on maximal isotropic subspaces -/

/-- A subspace of `ℂ^{2m}` of dimension `m` has a basis-sized family orthonormal for the Hermitian
product `∑ \overline{vₚ} wₚ`, by Gram–Schmidt in `EuclideanSpace`. -/
theorem exists_hermitian_orthonormal {W : Submodule ℂ 𝕍} (hm : Module.finrank ℂ W = m) :
    ∃ f : Fin m → 𝕍, (∀ j, f j ∈ W) ∧
      ∀ j k, ∑ p, star (f j p) * f k p = if j = k then 1 else 0 := by
  classical
  set e := (WithLp.linearEquiv 2 ℂ 𝕍).symm
  set W' := W.map e.toLinearMap
  have hW' : Module.finrank ℂ W' = m := by rw [LinearEquiv.finrank_map_eq, hm]
  set b := (stdOrthonormalBasis ℂ W').reindex (finCongr hW')
  refine ⟨fun j => WithLp.ofLp (b j : EuclideanSpace ℂ (Fin 2 × Fin m)), fun j => ?_,
    fun j k => ?_⟩
  · obtain ⟨x, hx, hxb⟩ := Submodule.mem_map.mp (b j).2
    change WithLp.ofLp ((b j : W') : EuclideanSpace ℂ (Fin 2 × Fin m)) ∈ W
    rw [← hxb]
    exact hx
  · have h := b.inner_eq_ite j k
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct]
    exact Finset.sum_congr rfl fun p _ => mul_comm _ _

/-- **`O(2m)` acts transitively on the maximal isotropic subspaces** [DSS92, I.4.9.2, p. 128]:
every isotropic `W ⊆ ℂ^{2m}` of dimension `m` is the image of the vacuum's annihilator
`{v₀ⱼ + i v₁ⱼ = 0}` under a real orthogonal `R`, whose columns `√2 Re fⱼ`, `√2 Im fⱼ` come from a
Hermitian-orthonormal family `(fⱼ)` of `W`. -/
theorem exists_orthogonal_map_ker_vacuumConstraint {W : Submodule ℂ 𝕍}
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) (hm : Module.finrank ℂ W = m) :
    ∃ R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ, Rᵀ * R = 1 ∧
      (LinearMap.ker (vacuumConstraint (m := m))).map (Matrix.toLin' (complexify R)) = W := by
  classical
  obtain ⟨f, hfW, hf⟩ := exists_hermitian_orthonormal hm
  have hB : ∀ j k, ∑ p, f j p * f k p = 0 := fun j k => hW _ (hfW j) _ (hfW k)
  have hS : ∀ j k, (∑ p, (f j p).re * (f k p).re) = (if j = k then 1 / 2 else 0) ∧
      (∑ p, (f j p).im * (f k p).im) = (if j = k then 1 / 2 else 0) ∧
      (∑ p, (f j p).re * (f k p).im) = 0 := by
    intro j k
    have h1 := congrArg Complex.re (hf j k)
    have h2 := congrArg Complex.im (hf j k)
    have h3 := congrArg Complex.re (hB j k)
    have h4 := congrArg Complex.im (hB j k)
    simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      neg_mul, Finset.sum_neg_distrib, Complex.zero_re, Complex.zero_im] at h1 h2 h3 h4
    split_ifs at h1 h2 ⊢ with hjk
    · simp only [Complex.one_re, Complex.one_im] at h1 h2
      refine ⟨by linarith, by linarith, by linarith⟩
    · simp only [Complex.zero_re, Complex.zero_im] at h1 h2
      refine ⟨by linarith, by linarith, by linarith⟩
  set R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ := Matrix.of fun p q =>
    Real.sqrt 2 * (if q.1 = 0 then (f q.2 p).re else (f q.2 p).im) with hR
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hRR : Rᵀ * R = 1 := by
    ext ⟨a, j⟩ ⟨b, k⟩
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [transpose_apply, hR, Matrix.of_apply]
    have key : ∀ x y : ℝ, Real.sqrt 2 * x * (Real.sqrt 2 * y) = 2 * (x * y) := fun x y => by
      rw [show Real.sqrt 2 * x * (Real.sqrt 2 * y) = (Real.sqrt 2 * Real.sqrt 2) * (x * y) by ring,
        h2]
    simp only [key, ← Finset.mul_sum]
    obtain ⟨h00, h11, h01⟩ := hS j k
    have h10 : ∑ p, (f j p).im * (f k p).re = 0 := by
      rw [← (hS k j).2.2]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, Prod.mk.injEq, true_and,
        false_and, h00, h11, h01, h10, mul_zero] <;>
      split_ifs <;> norm_num
  refine ⟨R, hRR, ?_⟩
  have hinj : Function.Injective (Matrix.toLin' (complexify R)) := by
    have hc : complexify Rᵀ * complexify R = 1 := by
      rw [← complexify_mul, hRR]
      ext p q
      simp [Matrix.one_apply, apply_ite]
    refine Function.LeftInverse.injective (g := Matrix.toLin' (complexify Rᵀ)) fun v => ?_
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, mulVec_mulVec, hc, one_mulVec]
  have hle :
      (LinearMap.ker (vacuumConstraint (m := m))).map (Matrix.toLin' (complexify R)) ≤ W := by
    rintro _ ⟨v, hv, rfl⟩
    have hv' : ∀ j, v (1, j) = Complex.I * v (0, j) := fun j => by
      have := congrFun (LinearMap.mem_ker.mp hv) j
      change v (0, j) + Complex.I * v (1, j) = 0 at this
      linear_combination (-Complex.I) * this + v (1, j) * Complex.I_mul_I
    have heq : Matrix.toLin' (complexify R) v = ∑ j, ((Real.sqrt 2 : ℂ) * v (0, j)) • f j := by
      funext p
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        ← Finset.sum_add_distrib, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.map_apply, hR, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
        Pi.smul_apply,
        smul_eq_mul, hv', Complex.ofReal_mul]
      conv_rhs => rw [← Complex.re_add_im (f j p)]
      ring
    rw [heq]
    exact Submodule.sum_mem _ fun j _ => W.smul_mem _ (hfW j)
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [← (Submodule.equivMapOfInjective _ hinj _).finrank_eq, finrank_ker_vacuumConstraint, hm]

/-! ### Every orthogonal complex structure is conjugate to `J₀`, so lies in `SO(2m)` -/

/-- `W_{R J Rᵀ} = R_ℂ W_J` for `R` orthogonal. -/
theorem map_complexStructureSpace {J R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hR : Rᵀ * R = 1) (c : ℂ) :
    (complexStructureSpace J c).map (Matrix.toLin' (complexify R)) =
      complexStructureSpace (R * J * Rᵀ) c := by
  have hR' : R * Rᵀ = 1 := mul_eq_one_comm.mp hR
  have hc1 := complexify_one (m := m)
  have hRc : complexify Rᵀ * complexify R = 1 := by rw [← complexify_mul, hR, hc1]
  have hRc' : complexify R * complexify Rᵀ = 1 := by rw [← complexify_mul, hR', hc1]
  have hT : complexify Rᵀ = (complexify R)ᵀ := rfl
  ext w
  simp only [Submodule.mem_map, mem_complexStructureSpace, Matrix.toLin'_apply]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [complexify_mul, complexify_mul, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hRc,
      Matrix.mul_one, ← mulVec_mulVec, hv, mulVec_smul]
  · intro hw
    refine ⟨complexify Rᵀ *ᵥ w, ?_, by rw [mulVec_mulVec, hRc', one_mulVec]⟩
    rw [complexify_mul, complexify_mul] at hw
    have := congrArg (complexify Rᵀ *ᵥ ·) hw
    simp only [mulVec_mulVec, mulVec_smul, ← Matrix.mul_assoc, hRc, Matrix.one_mul] at this
    rw [mulVec_mulVec]
    exact this

/-- **Every orthogonal complex structure is conjugate to the standard one** [DSS92, I.4.7.1,
p. 112]: `J = R J₀ Rᵀ` with `R` orthogonal, `W_J` being `R_ℂ W_{J₀}`. -/
theorem exists_orthogonal_eq_conj_standardComplexStructure
    {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ} (hJ : J * J = -1) (hJo : Jᵀ * J = 1) :
    ∃ R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ, Rᵀ * R = 1 ∧
      J = R * standardComplexStructure m * Rᵀ := by
  obtain ⟨R, hR, hRW⟩ := exists_orthogonal_map_ker_vacuumConstraint
    (fun v hv w hw => isotropic_complexStructureSpace hJo Complex.I_mul_I hv hw)
    (finrank_complexStructureSpace hJ hJo)
  refine ⟨R, hR, eq_of_complexStructureSpace_eq hJ ?_⟩
  rw [← map_complexStructureSpace hR, complexStructureSpace_standard, hRW]

theorem det_standardComplexStructure : (standardComplexStructure m).det = 1 := by
  have h : standardComplexStructure m =
      Matrix.kroneckerMap (· * ·) !![0, 1; -1, 0] (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext ⟨a, j⟩ ⟨b, k⟩
    rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨b, rfl⟩ with rfl | rfl <;>
      simp [standardComplexStructure, Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  rw [h, Matrix.det_kronecker, Matrix.det_fin_two_of, Matrix.det_one]
  norm_num

/-- **An orthogonal complex structure has determinant `1`** [DSS92, I.4.7.1, p. 112]:
`J ∈ SO(2m)`. -/
theorem det_eq_one_of_complexStructure {J : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hJ : J * J = -1) (hJo : Jᵀ * J = 1) : J.det = 1 := by
  obtain ⟨R, hR, rfl⟩ := exists_orthogonal_eq_conj_standardComplexStructure hJ hJo
  have hdet : Rᵀ.det * R.det = 1 := by rw [← Matrix.det_mul, hR, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, det_standardComplexStructure, mul_one, mul_comm, hdet]

end ClassicalAnalysis
