/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorHilbertL2

/-!
# The Hardy space `H²(ℝᵐ)` and its multi-vector subspaces

On `L² = L²(ℝᵐ; ℂ_{m+1})` (`Hardy/MultivectorHilbertL2.lean`), with `Re`, `Im`, `ē₀` and the grade
projections `[·]_r` acting pointwise:

* `euclideanHardyL2 m` — **the Hardy space** `H²(ℝᵐ) = {g ∈ L² | ē₀H[g] = g}`; `cauchyPlusL2 m` —
  `C⁺ = ½(1 + ē₀H)`, and `g ∈ H²(ℝᵐ)` iff `C⁺[g] = g` (`mem_euclideanHardyL2_iff_cauchyPlusL2`);
  `cauchyPlusL2_mem_euclideanHardyL2` — `C⁺[f] ∈ H²(ℝᵐ)`;
* `hardyAL2 m = 1 + ē₀H`, `hardyBL2 m = H + ē₀ = 𝒜H`; `spatialL2 m` — `L²(ℝᵐ; ℂ_m)`, the `g` with
  `Re g = g`; `eq_hardyAL2_reL2` — **`g = 𝒜[Re g] = ℬ[Im g]`** on `H²(ℝᵐ)`, and
  conversely `𝒜[u], ℬ[v] ∈ H²(ℝᵐ)`; `spatialHardyEquiv` — **`L²(ℝᵐ; ℂ_m) ≅ H²(ℝᵐ)`**;
* `gradedL2 m r`, `hardyGradeL2 m r` — the `r`-vector valued `g` and **`H²_{(r)}(ℝᵐ)`**;
  `plusL2 m r`, `minusL2 m r` — **`L₂^±(ℝᵐ; ℂ^{(r)}_m)`**, the `ℂ_m`-valued `r`-vector `u` with
  `H^±[u] = 0`; `hardyGradeL2_decomp` — **the boundary values in `H²_{(r)}(ℝᵐ)`** as
  `Re g + ē₀H⁻[Re g]` and `H⁺[Im g] + ē₀ Im g`; `hardyTildeAL2_mem`, `hardyTildeBL2_mem` — the
  converse; `plusHardyGradeEquiv`, `minusHardyGradeEquiv` — **`L₂⁺ ≅ H²_{(r)} ≅ L₂⁻`**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter
open scoped ComplexInnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-! ## The constant operators -/

theorem cliffordL2_congr {L M : Module.End ℝ Cl} (h : ∀ a, L a = M a) (g : L2) :
    cliffordL2 m L g = cliffordL2 m M g := by
  rw [LinearMap.ext h]

/-- `Re g + ē₀ Im g = g`. -/
theorem reL2_add_conjGenZeroL2_imL2 (g : L2) :
    cliffordL2 m (reOp m) g + cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (imOp m) g) = g := by
  rw [cliffordL2_cliffordL2, ← add_apply, ← map_add,
    show reOp m + conjGenZeroOp m * imOp m = 1 from LinearMap.ext fun a =>
      reOp_add_conj_gen_zero_mul_imOp a, map_one]
  rfl

theorem imL2_conjGenZeroL2 (g : L2) :
    cliffordL2 m (imOp m) (cliffordL2 m (conjGenZeroOp m) g) = cliffordL2 m (reOp m) g := by
  rw [cliffordL2_cliffordL2]
  exact cliffordL2_congr (fun a => imOp_conjGenZeroOp a) g

theorem reL2_conjGenZeroL2 (g : L2) :
    cliffordL2 m (reOp m) (cliffordL2 m (conjGenZeroOp m) g) = -cliffordL2 m (imOp m) g := by
  rw [cliffordL2_cliffordL2, ← neg_apply, ← map_neg]
  exact cliffordL2_congr (fun a => reOp_conjGenZeroOp a) g

theorem conjGenZeroL2_conjGenZeroL2 (g : L2) :
    cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (conjGenZeroOp m) g) = -g := by
  rw [cliffordL2_cliffordL2, show conjGenZeroOp m * conjGenZeroOp m = -1 from
    LinearMap.ext fun a => conjGenZeroOp_conjGenZeroOp a, map_neg, map_one]
  rfl

theorem imL2_reL2 (g : L2) : cliffordL2 m (imOp m) (cliffordL2 m (reOp m) g) = 0 := by
  rw [cliffordL2_cliffordL2, show imOp m * reOp m = 0 from LinearMap.ext fun a => imOp_reOp a,
    map_zero]
  rfl

theorem reL2_reL2 (g : L2) :
    cliffordL2 m (reOp m) (cliffordL2 m (reOp m) g) = cliffordL2 m (reOp m) g := by
  rw [cliffordL2_cliffordL2, reOp_mul_reOp]

theorem gradeL2_gradeL2 (r s : ℕ) (g : L2) :
    cliffordL2 m (gradeOp m r) (cliffordL2 m (gradeOp m s) g) =
      if r = s then cliffordL2 m (gradeOp m r) g else 0 := by
  rw [cliffordL2_cliffordL2, gradeOp_mul_gradeOp]
  split_ifs
  · rfl
  · rw [map_zero]; rfl

theorem gradeL2_reL2 (r : ℕ) (g : L2) :
    cliffordL2 m (gradeOp m r) (cliffordL2 m (reOp m) g) =
      cliffordL2 m (reOp m) (cliffordL2 m (gradeOp m r) g) := by
  rw [cliffordL2_cliffordL2, cliffordL2_cliffordL2]
  exact cliffordL2_congr (fun a => gradeProj_reOp r a) g

theorem imL2_gradeL2_succ (r : ℕ) (g : L2) :
    cliffordL2 m (imOp m) (cliffordL2 m (gradeOp m (r + 1)) g) =
      cliffordL2 m (gradeOp m r) (cliffordL2 m (imOp m) g) := by
  rw [cliffordL2_cliffordL2, cliffordL2_cliffordL2]
  exact cliffordL2_congr (fun a => imOp_gradeProj_succ r a) g

theorem imL2_gradeL2_zero (g : L2) :
    cliffordL2 m (imOp m) (cliffordL2 m (gradeOp m 0) g) = 0 := by
  rw [cliffordL2_cliffordL2, show imOp m * gradeOp m 0 = 0 from
    LinearMap.ext fun a => imOp_gradeProj_zero a, map_zero]
  rfl

theorem gradeL2_succ_conjGenZeroL2_reL2 (r : ℕ) (g : L2) :
    cliffordL2 m (gradeOp m (r + 1)) (cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (reOp m) g)) =
      cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (reOp m) (cliffordL2 m (gradeOp m r) g)) := by
  simp only [cliffordL2_cliffordL2]
  exact cliffordL2_congr (fun a => gradeProj_conjGenZeroOp_reOp r a) g

theorem gradeL2_zero_conjGenZeroL2_reL2 (g : L2) :
    cliffordL2 m (gradeOp m 0) (cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (reOp m) g)) = 0 := by
  simp only [cliffordL2_cliffordL2]
  rw [show gradeOp m 0 * (conjGenZeroOp m * reOp m) = 0 from
    LinearMap.ext fun a => gradeProj_zero_conjGenZeroOp_reOp a, map_zero]
  rfl

/-! ## `H²(ℝᵐ)` -/

/-- The fixed space `{g | T g = g}` of an operator on `L²`. -/
def fixedL2 (T : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  LinearMap.ker (T - 1).toLinearMap

theorem mem_fixedL2 {T : L2 →L[ℂ] L2} {g : L2} : g ∈ fixedL2 T ↔ T g = g := by
  change (T - 1) g = 0 ↔ _
  rw [sub_apply, one_apply_eq_self, sub_eq_zero]

/-- **The Hardy space** `H²(ℝᵐ) = {g ∈ L²(ℝᵐ; ℂ_{m+1}) | ē₀H[g] = g}`. -/
def euclideanHardyL2 (m : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  fixedL2 (cliffordL2 m (conjGenZeroOp m) * hilbertL2 m)

theorem mem_euclideanHardyL2 {g : L2} :
    g ∈ euclideanHardyL2 m ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) = g :=
  mem_fixedL2

/-- **`L²(ℝᵐ; ℂ_m)`**: the `g ∈ L²(ℝᵐ; ℂ_{m+1})` with values in `ℂ ⊗ ℝ_{0,m}`, `Re g = g`. -/
def spatialL2 (m : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  fixedL2 (cliffordL2 m (reOp m))

theorem mem_spatialL2 {g : L2} : g ∈ spatialL2 m ↔ cliffordL2 m (reOp m) g = g :=
  mem_fixedL2

theorem reL2_mem_spatialL2 (g : L2) : cliffordL2 m (reOp m) g ∈ spatialL2 m :=
  mem_spatialL2.2 (reL2_reL2 g)

theorem imL2_mem_spatialL2 (g : L2) : cliffordL2 m (imOp m) g ∈ spatialL2 m := by
  rw [mem_spatialL2, cliffordL2_cliffordL2]
  exact cliffordL2_congr (fun a => reOp_of_mem (mem_cliffordSpatial_imOp a)) g

/-- `H ē₀ = −ē₀ H`. -/
theorem hilbertL2_conjGenZeroL2 (g : L2) :
    hilbertL2 m (cliffordL2 m (conjGenZeroOp m) g) =
      -cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) := by
  rw [conjGenZeroL2_hilbertL2, neg_neg]

/-- **`C⁺ = ½(1 + ē₀H)`**, the non-tangential boundary value of the Cauchy transform. -/
def cauchyPlusL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (2⁻¹ : ℂ) • (1 + cliffordL2 m (conjGenZeroOp m) * hilbertL2 m)

theorem cauchyPlusL2_apply (f : L2) :
    cauchyPlusL2 m f = (2⁻¹ : ℂ) • (f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) := rfl

/-- **The two characterizations of `H²(ℝᵐ)`** (5), (6): `ē₀H[g] = g` iff `C⁺[g] = g`. -/
theorem mem_euclideanHardyL2_iff_cauchyPlusL2 {g : L2} : g ∈ euclideanHardyL2 m ↔ cauchyPlusL2 m g = g := by
  rw [mem_euclideanHardyL2, cauchyPlusL2_apply]
  constructor
  · intro h
    rw [h, ← two_smul ℂ g, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · intro h
    have h2 := congrArg (fun x => (2 : ℂ) • x) h
    simp only [smul_smul, mul_inv_cancel₀ (two_ne_zero' ℂ), one_smul, two_smul] at h2
    exact add_left_cancel h2

/-- **`ē₀H C⁺[f] = C⁺[f]`**: `C⁺[f] ∈ H²(ℝᵐ)`, `m ≥ 1`. -/
theorem cauchyPlusL2_mem_euclideanHardyL2 (hm : 0 < m) (f : L2) : cauchyPlusL2 m f ∈ euclideanHardyL2 m := by
  rw [mem_euclideanHardyL2, cauchyPlusL2_apply, map_smul, map_smul, map_add, map_add,
    hilbertL2_conjGenZeroL2, map_neg, conjGenZeroL2_conjGenZeroL2, neg_neg, hilbertL2_hilbertL2 hm]
  exact congrArg _ (add_comm _ _)

/-- `𝒜 = 1 + ē₀H`. -/
def hardyAL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  1 + cliffordL2 m (conjGenZeroOp m) * hilbertL2 m

/-- `ℬ = H + ē₀`. -/
def hardyBL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  hilbertL2 m + cliffordL2 m (conjGenZeroOp m)

theorem hardyAL2_apply (f : L2) :
    hardyAL2 m f = f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f) := rfl

theorem hardyBL2_apply (f : L2) :
    hardyBL2 m f = hilbertL2 m f + cliffordL2 m (conjGenZeroOp m) f := rfl

/-- **`ℬ = 𝒜H`**, `m ≥ 1`. -/
theorem hardyBL2_eq (hm : 0 < m) (f : L2) : hardyBL2 m f = hardyAL2 m (hilbertL2 m f) := by
  rw [hardyBL2_apply, hardyAL2_apply, hilbertL2_hilbertL2 hm]

theorem hardyAL2_mem_euclideanHardyL2 (hm : 0 < m) (f : L2) : hardyAL2 m f ∈ euclideanHardyL2 m := by
  have h := cauchyPlusL2_mem_euclideanHardyL2 hm f
  have h2 : hardyAL2 m f = (2 : ℂ) • cauchyPlusL2 m f := by
    rw [cauchyPlusL2_apply, smul_smul, mul_inv_cancel₀ (two_ne_zero' ℂ), one_smul,
      hardyAL2_apply]
  rw [h2]
  exact Submodule.smul_mem _ _ h

theorem hardyBL2_mem_euclideanHardyL2 (hm : 0 < m) (f : L2) : hardyBL2 m f ∈ euclideanHardyL2 m := by
  rw [hardyBL2_eq hm]
  exact hardyAL2_mem_euclideanHardyL2 hm (hilbertL2 m f)

/-- On `H²(ℝᵐ)`: **`Im g = H[Re g]`**. -/
theorem imL2_eq_hilbertL2_reL2 {g : L2} (hg : g ∈ euclideanHardyL2 m) :
    cliffordL2 m (imOp m) g = hilbertL2 m (cliffordL2 m (reOp m) g) := by
  conv_lhs => rw [← mem_euclideanHardyL2.1 hg]
  rw [imL2_conjGenZeroL2, reL2_hilbertL2]

/-- On `H²(ℝᵐ)`: **`Re g = H[Im g]`**. -/
theorem reL2_eq_hilbertL2_imL2 {g : L2} (hg : g ∈ euclideanHardyL2 m) :
    cliffordL2 m (reOp m) g = hilbertL2 m (cliffordL2 m (imOp m) g) := by
  conv_lhs => rw [← mem_euclideanHardyL2.1 hg]
  rw [reL2_conjGenZeroL2, imL2_hilbertL2, neg_neg]

/-- **`g = 𝒜[Re g]`** on `H²(ℝᵐ)`. -/
theorem eq_hardyAL2_reL2 {g : L2} (hg : g ∈ euclideanHardyL2 m) :
    g = hardyAL2 m (cliffordL2 m (reOp m) g) := by
  rw [hardyAL2_apply, ← imL2_eq_hilbertL2_reL2 hg, reL2_add_conjGenZeroL2_imL2]

/-- **`g = ℬ[Im g]`** on `H²(ℝᵐ)`. -/
theorem eq_hardyBL2_imL2 {g : L2} (hg : g ∈ euclideanHardyL2 m) :
    g = hardyBL2 m (cliffordL2 m (imOp m) g) := by
  rw [hardyBL2_apply, ← reL2_eq_hilbertL2_imL2 hg, reL2_add_conjGenZeroL2_imL2]

/-- `Re 𝒜[u] = u` for `u ∈ L²(ℝᵐ; ℂ_m)`. -/
theorem reL2_hardyAL2 {u : L2} (hu : u ∈ spatialL2 m) :
    cliffordL2 m (reOp m) (hardyAL2 m u) = u := by
  rw [hardyAL2_apply, map_add, reL2_conjGenZeroL2, imL2_hilbertL2, ← mem_spatialL2.1 hu,
    imL2_reL2, map_zero, neg_zero, neg_zero, add_zero, reL2_reL2]

/-- **`L²(ℝᵐ; ℂ_m) ≅ H²(ℝᵐ)`** through `𝒜` and `Re`, `m ≥ 1`. -/
def spatialHardyEquiv (hm : 0 < m) : spatialL2 m ≃ₗ[ℂ] euclideanHardyL2 m where
  toFun u := ⟨hardyAL2 m (u : L2), hardyAL2_mem_euclideanHardyL2 hm (u : L2)⟩
  invFun g := ⟨cliffordL2 m (reOp m) (g : L2), reL2_mem_spatialL2 (g : L2)⟩
  map_add' u v := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c u := Subtype.ext (by simp only [Submodule.coe_smul, map_smul, RingHom.id_apply])
  left_inv u := Subtype.ext (reL2_hardyAL2 u.2)
  right_inv g := Subtype.ext (eq_hardyAL2_reL2 g.2).symm

theorem spatialHardyEquiv_apply (hm : 0 < m) (u : spatialL2 m) :
    (spatialHardyEquiv hm u : L2) = hardyAL2 m (u : L2) := rfl
/-! ## The `r`-vector valued subspaces -/

/-- **`L²(ℝᵐ; ℂ^{(r)}_{m+1})`**: the `r`-vector valued `g`, `[g]_r = g`. -/
def gradedL2 (m r : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  fixedL2 (cliffordL2 m (gradeOp m r))

theorem mem_gradedL2 {r : ℕ} {g : L2} : g ∈ gradedL2 m r ↔ cliffordL2 m (gradeOp m r) g = g :=
  mem_fixedL2

/-- **`H²_{(r)}(ℝᵐ)`**: the `r`-vector valued functions of `H²(ℝᵐ)`. -/
def hardyGradeL2 (m r : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  euclideanHardyL2 m ⊓ gradedL2 m r

/-- **`L²(ℝᵐ; ℂ^{(r)}_m)`**: the `ℂ_m`-valued `r`-vectors. -/
def spatialGradeL2 (m r : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  spatialL2 m ⊓ gradedL2 m r

/-- **`L₂⁺(ℝᵐ; ℂ^{(r)}_m)`**: the `u ∈ L²(ℝᵐ; ℂ^{(r)}_m)` with `H⁺[u] = 0`. -/
def plusL2 (m r : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  spatialGradeL2 m r ⊓ LinearMap.ker (hilbertPlusL2 m).toLinearMap

/-- **`L₂⁻(ℝᵐ; ℂ^{(r)}_m)`**: the `v ∈ L²(ℝᵐ; ℂ^{(r)}_m)` with `H⁻[v] = 0`. -/
def minusL2 (m r : ℕ) : Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  spatialGradeL2 m r ⊓ LinearMap.ker (hilbertMinusL2 m).toLinearMap

theorem mem_plusL2 {r : ℕ} {u : L2} :
    u ∈ plusL2 m r ↔ u ∈ spatialL2 m ∧ u ∈ gradedL2 m r ∧ hilbertPlusL2 m u = 0 := by
  simp only [plusL2, spatialGradeL2, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, and_assoc]

theorem mem_minusL2 {r : ℕ} {v : L2} :
    v ∈ minusL2 m r ↔ v ∈ spatialL2 m ∧ v ∈ gradedL2 m r ∧ hilbertMinusL2 m v = 0 := by
  simp only [minusL2, spatialGradeL2, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, and_assoc]

/-- `𝒜̃ = 1 + ē₀H⁻`. -/
def hardyTildeAL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  1 + cliffordL2 m (conjGenZeroOp m) * hilbertMinusL2 m

/-- `ℬ̃ = H⁺ + ē₀`. -/
def hardyTildeBL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  hilbertPlusL2 m + cliffordL2 m (conjGenZeroOp m)

theorem hardyTildeAL2_apply (u : L2) :
    hardyTildeAL2 m u = u + cliffordL2 m (conjGenZeroOp m) (hilbertMinusL2 m u) := rfl

theorem hardyTildeBL2_apply (v : L2) :
    hardyTildeBL2 m v = hilbertPlusL2 m v + cliffordL2 m (conjGenZeroOp m) v := rfl

theorem reL2_of_mem_spatialL2 {u : L2} (hu : u ∈ spatialL2 m) : cliffordL2 m (reOp m) u = u :=
  mem_spatialL2.1 hu

theorem imL2_of_mem_spatialL2 {u : L2} (hu : u ∈ spatialL2 m) : cliffordL2 m (imOp m) u = 0 := by
  rw [← reL2_of_mem_spatialL2 hu, imL2_reL2]

theorem gradeL2_of_mem {r : ℕ} {u : L2} (hu : u ∈ gradedL2 m r) :
    cliffordL2 m (gradeOp m r) u = u :=
  mem_gradedL2.1 hu

theorem gradeL2_of_mem_ne {r s : ℕ} {u : L2} (hu : u ∈ gradedL2 m s) (h : r ≠ s) :
    cliffordL2 m (gradeOp m r) u = 0 := by
  rw [← gradeL2_of_mem hu, gradeL2_gradeL2]
  simp only [h, ↓reduceIte]

theorem hilbertPlusL2_mem_gradedL2 {r : ℕ} {u : L2} (hu : u ∈ gradedL2 m r) :
    hilbertPlusL2 m u ∈ gradedL2 m (r + 1) := by
  rw [mem_gradedL2, gradeL2_succ_hilbertPlusL2, gradeL2_of_mem hu]

theorem hilbertMinusL2_mem_gradedL2 {r : ℕ} {u : L2} (hu : u ∈ gradedL2 m (r + 1)) :
    hilbertMinusL2 m u ∈ gradedL2 m r := by
  rw [mem_gradedL2, gradeL2_hilbertMinusL2, gradeL2_of_mem hu]

theorem hilbertPlusL2_mem_spatialL2 {u : L2} (hu : u ∈ spatialL2 m) :
    hilbertPlusL2 m u ∈ spatialL2 m := by
  rw [mem_spatialL2, reL2_hilbertPlusL2, reL2_of_mem_spatialL2 hu]

theorem hilbertMinusL2_mem_spatialL2 {u : L2} (hu : u ∈ spatialL2 m) :
    hilbertMinusL2 m u ∈ spatialL2 m := by
  rw [mem_spatialL2, reL2_hilbertMinusL2, reL2_of_mem_spatialL2 hu]

theorem reL2_mem_gradedL2 {r : ℕ} {g : L2} (hg : g ∈ gradedL2 m r) :
    cliffordL2 m (reOp m) g ∈ gradedL2 m r := by
  rw [mem_gradedL2, gradeL2_reL2, gradeL2_of_mem hg]

theorem imL2_mem_gradedL2 {r : ℕ} {g : L2} (hg : g ∈ gradedL2 m (r + 1)) :
    cliffordL2 m (imOp m) g ∈ gradedL2 m r := by
  rw [mem_gradedL2, ← imL2_gradeL2_succ, gradeL2_of_mem hg]

theorem conjGenZeroL2_mem_gradedL2 {r : ℕ} {u : L2} (hu : u ∈ spatialL2 m)
    (hr : u ∈ gradedL2 m r) : cliffordL2 m (conjGenZeroOp m) u ∈ gradedL2 m (r + 1) := by
  rw [mem_gradedL2, ← reL2_of_mem_spatialL2 hu, gradeL2_succ_conjGenZeroL2_reL2,
    gradeL2_of_mem hr]

theorem gradeL2_hilbertPlusL2_eq_zero {r s : ℕ} {u : L2} (hu : u ∈ gradedL2 m r)
    (h : s ≠ r + 1) : cliffordL2 m (gradeOp m s) (hilbertPlusL2 m u) = 0 := by
  rcases s with _ | t
  · exact gradeL2_zero_hilbertPlusL2 u
  · rw [gradeL2_succ_hilbertPlusL2, gradeL2_of_mem_ne hu (by omega), map_zero]

theorem gradeL2_hilbertMinusL2_eq_zero {r s : ℕ} {u : L2} (hu : u ∈ gradedL2 m r)
    (h : s + 1 ≠ r) : cliffordL2 m (gradeOp m s) (hilbertMinusL2 m u) = 0 := by
  rw [gradeL2_hilbertMinusL2, gradeL2_of_mem_ne hu h, map_zero]

/-- The `[·]_{r+1}`-part of `H u` for an `r`-vector `u` is `H⁺u`. -/
theorem gradeL2_succ_hilbertL2 {r : ℕ} {u : L2} (hu : u ∈ gradedL2 m r) :
    cliffordL2 m (gradeOp m (r + 1)) (hilbertL2 m u) = hilbertPlusL2 m u := by
  rw [hilbertL2_eq_add, map_add, gradeL2_succ_hilbertPlusL2, gradeL2_of_mem hu,
    gradeL2_hilbertMinusL2_eq_zero hu (by omega), add_zero]

/-- The `[·]_r`-part of `H u` for an `(r + 1)`-vector `u` is `H⁻u`. -/
theorem gradeL2_hilbertL2_of_succ {r : ℕ} {u : L2} (hu : u ∈ gradedL2 m (r + 1)) :
    cliffordL2 m (gradeOp m r) (hilbertL2 m u) = hilbertMinusL2 m u := by
  rw [hilbertL2_eq_add, map_add, gradeL2_hilbertMinusL2, gradeL2_of_mem hu,
    gradeL2_hilbertPlusL2_eq_zero hu (by omega), zero_add]

/-! ## `H²_{(r)}(ℝᵐ)` -/

/-- **The boundary values in `H²_{(r)}(ℝᵐ)`**, `0 < r`, `m ≥ 1`: `g = Re g + ē₀H⁻[Re g]` with
`Re g ∈ L²(ℝᵐ; ℂ^{(r)}_m)`, `H⁺[Re g] = 0`, and `g = H⁺[Im g] + ē₀ Im g` with
`Im g ∈ L²(ℝᵐ; ℂ^{(r−1)}_m)`, `H⁻[Im g] = 0`. -/
theorem hardyGradeL2_decomp {r : ℕ} (hr : 0 < r) {g : L2} (hg : g ∈ hardyGradeL2 m r) :
    (g = cliffordL2 m (reOp m) g +
        cliffordL2 m (conjGenZeroOp m) (hilbertMinusL2 m (cliffordL2 m (reOp m) g)) ∧
      cliffordL2 m (reOp m) g ∈ plusL2 m r) ∧
    (g = hilbertPlusL2 m (cliffordL2 m (imOp m) g) +
        cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (imOp m) g) ∧
      cliffordL2 m (imOp m) g ∈ minusL2 m (r - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hH, hG⟩ := Submodule.mem_inf.1 hg
  have hu : cliffordL2 m (reOp m) g ∈ gradedL2 m (k + 1) := reL2_mem_gradedL2 hG
  have hv : cliffordL2 m (imOp m) g ∈ gradedL2 m k := imL2_mem_gradedL2 hG
  have hvu := imL2_eq_hilbertL2_reL2 hH
  have huv := reL2_eq_hilbertL2_imL2 hH
  have hP : hilbertPlusL2 m (cliffordL2 m (reOp m) g) = 0 := by
    rw [← gradeL2_succ_hilbertL2 hu, ← hvu, gradeL2_of_mem_ne hv (by omega)]
  have hM : hilbertMinusL2 m (cliffordL2 m (imOp m) g) = 0 := by
    rcases k with _ | l
    · rw [← gradeL2_of_mem hv, hilbertMinusL2_gradeL2_zero]
    · rw [← gradeL2_hilbertL2_of_succ hv, ← huv, gradeL2_of_mem_ne hu (by omega)]
  have hHu : hilbertL2 m (cliffordL2 m (reOp m) g) =
      hilbertMinusL2 m (cliffordL2 m (reOp m) g) := by rw [hilbertL2_eq_add, hP, zero_add]
  have hHv : hilbertL2 m (cliffordL2 m (imOp m) g) =
      hilbertPlusL2 m (cliffordL2 m (imOp m) g) := by
    rw [hilbertL2_eq_add]
    exact (congrArg (fun x => hilbertPlusL2 m (cliffordL2 m (imOp m) g) + x) hM).trans
      (add_zero _)
  have hv' : cliffordL2 m (imOp m) g ∈ gradedL2 m (k + 1 - 1) := by simpa using hv
  refine ⟨⟨?_, mem_plusL2.2 ⟨reL2_mem_spatialL2 g, hu, hP⟩⟩,
    ⟨?_, mem_minusL2.2 ⟨imL2_mem_spatialL2 g, hv', hM⟩⟩⟩
  · exact (reL2_add_conjGenZeroL2_imL2 g).symm.trans (congrArg (fun x =>
      cliffordL2 m (reOp m) g + cliffordL2 m (conjGenZeroOp m) x) (hvu.trans hHu))
  · exact (reL2_add_conjGenZeroL2_imL2 g).symm.trans (congrArg (fun x =>
      x + cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (imOp m) g)) (huv.trans hHv))

/-- **`𝒜̃[u] ∈ H²_{(r)}(ℝᵐ)`** for `u ∈ L₂⁺(ℝᵐ; ℂ^{(r)}_m)`, `0 < r`, `m ≥ 1`. -/
theorem hardyTildeAL2_mem (hm : 0 < m) {r : ℕ} (hr : 0 < r) {u : L2} (hu : u ∈ plusL2 m r) :
    hardyTildeAL2 m u ∈ hardyGradeL2 m r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hS, hG, hP⟩ := mem_plusL2.1 hu
  have hA : hardyTildeAL2 m u = hardyAL2 m u := by
    rw [hardyTildeAL2_apply, hardyAL2_apply, hilbertL2_eq_add, hP, zero_add]
  refine Submodule.mem_inf.2 ⟨by rw [hA]; exact hardyAL2_mem_euclideanHardyL2 hm u, ?_⟩
  rw [hardyTildeAL2_apply]
  exact Submodule.add_mem _ hG (conjGenZeroL2_mem_gradedL2 (hilbertMinusL2_mem_spatialL2 hS)
    (hilbertMinusL2_mem_gradedL2 hG))

/-- **`ℬ̃[v] ∈ H²_{(r)}(ℝᵐ)`** for `v ∈ L₂⁻(ℝᵐ; ℂ^{(r−1)}_m)`, `0 < r`, `m ≥ 1`. -/
theorem hardyTildeBL2_mem (hm : 0 < m) {r : ℕ} (hr : 0 < r) {v : L2}
    (hv : v ∈ minusL2 m (r - 1)) : hardyTildeBL2 m v ∈ hardyGradeL2 m r := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hS, hG, hM⟩ := mem_minusL2.1 hv
  simp only [Nat.add_sub_cancel] at hG
  have hB : hardyTildeBL2 m v = hardyBL2 m v := by
    rw [hardyTildeBL2_apply, hardyBL2_apply, hilbertL2_eq_add, hM, add_zero]
  refine Submodule.mem_inf.2 ⟨by rw [hB]; exact hardyBL2_mem_euclideanHardyL2 hm v, ?_⟩
  rw [hardyTildeBL2_apply]
  exact Submodule.add_mem _ (hilbertPlusL2_mem_gradedL2 hG) (conjGenZeroL2_mem_gradedL2 hS hG)

/-- `Re 𝒜̃[u] = u` for `u ∈ L²(ℝᵐ; ℂ_m)`. -/
theorem reL2_hardyTildeAL2 {u : L2} (hu : u ∈ spatialL2 m) :
    cliffordL2 m (reOp m) (hardyTildeAL2 m u) = u := by
  rw [hardyTildeAL2_apply, map_add, reL2_conjGenZeroL2, imL2_hilbertMinusL2,
    imL2_of_mem_spatialL2 hu, map_zero, neg_zero, neg_zero, add_zero, reL2_of_mem_spatialL2 hu]

/-- `Im ℬ̃[v] = v` for `v ∈ L²(ℝᵐ; ℂ_m)`. -/
theorem imL2_hardyTildeBL2 {v : L2} (hv : v ∈ spatialL2 m) :
    cliffordL2 m (imOp m) (hardyTildeBL2 m v) = v := by
  rw [hardyTildeBL2_apply, map_add, imL2_hilbertPlusL2, imL2_of_mem_spatialL2 hv, map_zero,
    neg_zero, zero_add, imL2_conjGenZeroL2, reL2_of_mem_spatialL2 hv]

/-- **`L₂⁺(ℝᵐ; ℂ^{(r)}_m) ≅ H²_{(r)}(ℝᵐ)`** through `𝒜̃` and `Re`, `0 < r`, `m ≥ 1`. -/
def plusHardyGradeEquiv (hm : 0 < m) {r : ℕ} (hr : 0 < r) : plusL2 m r ≃ₗ[ℂ] hardyGradeL2 m r where
  toFun u := ⟨hardyTildeAL2 m (u : L2), hardyTildeAL2_mem hm hr u.2⟩
  invFun g := ⟨cliffordL2 m (reOp m) (g : L2), (hardyGradeL2_decomp hr g.2).1.2⟩
  map_add' u v := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c u := Subtype.ext (by simp only [Submodule.coe_smul, map_smul, RingHom.id_apply])
  left_inv u := Subtype.ext (reL2_hardyTildeAL2 (mem_plusL2.1 u.2).1)
  right_inv g := Subtype.ext ((hardyGradeL2_decomp hr g.2).1.1.symm.trans rfl)

/-- **`L₂⁻(ℝᵐ; ℂ^{(r−1)}_m) ≅ H²_{(r)}(ℝᵐ)`** through `ℬ̃` and `Im`, `0 < r`, `m ≥ 1`. -/
def minusHardyGradeEquiv (hm : 0 < m) {r : ℕ} (hr : 0 < r) :
    minusL2 m (r - 1) ≃ₗ[ℂ] hardyGradeL2 m r where
  toFun v := ⟨hardyTildeBL2 m (v : L2), hardyTildeBL2_mem hm hr v.2⟩
  invFun g := ⟨cliffordL2 m (imOp m) (g : L2), (hardyGradeL2_decomp hr g.2).2.2⟩
  map_add' u v := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c u := Subtype.ext (by simp only [Submodule.coe_smul, map_smul, RingHom.id_apply])
  left_inv v := Subtype.ext (imL2_hardyTildeBL2 (mem_minusL2.1 v.2).1)
  right_inv g := Subtype.ext ((hardyGradeL2_decomp hr g.2).2.1.symm.trans rfl)

/-- **`H⁻` maps `L₂⁺(ℂ^{(r)}_m)` to `L₂⁻(ℂ^{(r−1)}_m)`, and `H⁺H⁻ = 1` there**, `0 < r`, `m ≥ 1`. -/
theorem hilbertMinusL2_mem_minusL2 (hm : 0 < m) {r : ℕ} (hr : 0 < r) {u : L2}
    (hu : u ∈ plusL2 m r) :
    hilbertMinusL2 m u ∈ minusL2 m (r - 1) ∧ hilbertPlusL2 m (hilbertMinusL2 m u) = u := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hS, hG, hP⟩ := mem_plusL2.1 hu
  have hG' : hilbertMinusL2 m u ∈ gradedL2 m (k + 1 - 1) := by
    simpa using hilbertMinusL2_mem_gradedL2 hG
  refine ⟨mem_minusL2.2 ⟨hilbertMinusL2_mem_spatialL2 hS, hG',
    hilbertMinusL2_hilbertMinusL2 u⟩, ?_⟩
  have h := hilbertPlusL2_hilbertMinusL2_add hm u
  rwa [hP, map_zero, add_zero] at h

/-- **`H⁺` maps `L₂⁻(ℂ^{(r−1)}_m)` to `L₂⁺(ℂ^{(r)}_m)`, and `H⁻H⁺ = 1` there**, `0 < r`, `m ≥ 1`. -/
theorem hilbertPlusL2_mem_plusL2 (hm : 0 < m) {r : ℕ} (hr : 0 < r) {v : L2}
    (hv : v ∈ minusL2 m (r - 1)) :
    hilbertPlusL2 m v ∈ plusL2 m r ∧ hilbertMinusL2 m (hilbertPlusL2 m v) = v := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨hS, hG, hM⟩ := mem_minusL2.1 hv
  simp only [Nat.add_sub_cancel] at hG
  refine ⟨mem_plusL2.2 ⟨hilbertPlusL2_mem_spatialL2 hS, hilbertPlusL2_mem_gradedL2 hG,
    hilbertPlusL2_hilbertPlusL2 v⟩, ?_⟩
  have h := hilbertPlusL2_hilbertMinusL2_add hm v
  rwa [hM, map_zero, zero_add] at h

/-! ## `H²_{(r,p,q)}(ℝᵐ)` -/

/-- The projection onto `ℝ^{(r,p,q)}_{0,m+1} = ⊕_{j=p}^q ℝ^{(r+2j)}_{0,m+1}`. -/
def rpqOp (m r p q : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  ∑ j ∈ Finset.Icc p q, gradeOp m (r + 2 * j)

/-- **`H²_{(r,p,q)}(ℝᵐ)`**: the `ℂ^{(r,p,q)}_{m+1}`-valued functions of `H²(ℝᵐ)`. -/
def hardyRPQL2 (m r p q : ℕ) :
    Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  euclideanHardyL2 m ⊓ fixedL2 (cliffordL2 m (rpqOp m r p q))

theorem cliffordL2_rpqOp (r p q : ℕ) (g : L2) :
    cliffordL2 m (rpqOp m r p q) g = ∑ j ∈ Finset.Icc p q, cliffordL2 m (gradeOp m (r + 2 * j)) g := by
  rw [rpqOp, map_sum, FunLike.coe_sum, Finset.sum_apply]

/-- The grade `k` part of a `ℂ^{(r,p,q)}_{m+1}`-valued `g` vanishes off `{r + 2j}`. -/
theorem gradeL2_eq_zero_of_rpq {r p q k : ℕ} {g : L2}
    (hg : cliffordL2 m (rpqOp m r p q) g = g) (hk : ∀ j ∈ Finset.Icc p q, k ≠ r + 2 * j) :
    cliffordL2 m (gradeOp m k) g = 0 := by
  rw [← hg, cliffordL2_rpqOp, map_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [gradeL2_gradeL2]
  simp only [hk j hj, ↓reduceIte]

theorem gradeL2_rpq_of_mem {r p q j : ℕ} (hj : j ∈ Finset.Icc p q) {g : L2}
    (hg : cliffordL2 m (gradeOp m (r + 2 * j)) g = g) :
    cliffordL2 m (rpqOp m r p q) g = g := by
  rw [cliffordL2_rpqOp, Finset.sum_eq_single j]
  · exact hg
  · intro i _ hij
    rw [← hg, gradeL2_gradeL2]
    simp only [show r + 2 * i ≠ r + 2 * j by omega, ↓reduceIte]
  · intro h; exact absurd hj h

/-- `[H x]_k` for an `s`-vector `x`. -/
theorem gradeL2_hilbertL2_of_mem {s k : ℕ} {x : L2} (hx : x ∈ gradedL2 m s) :
    cliffordL2 m (gradeOp m k) (hilbertL2 m x) =
      (if k = s + 1 then hilbertPlusL2 m x else 0) +
        (if k + 1 = s then hilbertMinusL2 m x else 0) := by
  rw [hilbertL2_eq_add, map_add]
  congr 1
  · split_ifs with h
    · subst h; rw [mem_gradedL2.1 (hilbertPlusL2_mem_gradedL2 hx)]
    · exact gradeL2_hilbertPlusL2_eq_zero hx h
  · split_ifs with h
    · subst h; rw [gradeL2_hilbertMinusL2, gradeL2_of_mem hx]
    · exact gradeL2_hilbertMinusL2_eq_zero hx h

theorem gradeL2_hilbertL2_sum {k : ℕ} (s : Finset ℕ) {x : ℕ → L2} {d : ℕ → ℕ}
    (hx : ∀ j ∈ s, x j ∈ gradedL2 m (d j)) :
    cliffordL2 m (gradeOp m k) (hilbertL2 m (∑ j ∈ s, x j)) =
      ∑ j ∈ s, ((if k = d j + 1 then hilbertPlusL2 m (x j) else 0) +
        (if k + 1 = d j then hilbertMinusL2 m (x j) else 0)) := by
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj => gradeL2_hilbertL2_of_mem (hx j hj)

theorem sum_ite_of_iff {s : Finset ℕ} {c : ℕ → Prop} [DecidablePred c] {j₀ : ℕ}
    (h : ∀ i ∈ s, c i ↔ i = j₀) (f : ℕ → L2) :
    ∑ i ∈ s, (if c i then f i else 0) = if j₀ ∈ s then f j₀ else 0 := by
  rw [Finset.sum_congr rfl fun i hi => if_congr (h i hi) rfl rfl, Finset.sum_ite_eq']

theorem gradeL2_mem_gradedL2 (r : ℕ) (g : L2) :
    cliffordL2 m (gradeOp m r) g ∈ gradedL2 m r := by
  rw [mem_gradedL2, gradeL2_gradeL2]
  simp

theorem gradeL2_mem_spatialL2 (r : ℕ) {g : L2} (hg : g ∈ spatialL2 m) :
    cliffordL2 m (gradeOp m r) g ∈ spatialL2 m := by
  rw [mem_spatialL2, ← gradeL2_reL2, reL2_of_mem_spatialL2 hg]

/-- The `ℂ^{(r+2j)}_m` components `u_{r+2j} = [Re W]_{r+2j}` of `Re W`. -/
def rpqReComp (m r : ℕ) (W : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (j : ℕ) : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  cliffordL2 m (gradeOp m (r + 2 * j)) (cliffordL2 m (reOp m) W)

/-- The `ℂ^{(r+2j−1)}_m` components `v_{r+2j−1} = [Im W]_{r+2j−1}` of `Im W`. -/
def rpqImComp (m r : ℕ) (W : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (j : ℕ) : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  cliffordL2 m (gradeOp m (r + 2 * j - 1)) (cliffordL2 m (imOp m) W)

section RPQ

variable {r p q : ℕ} {W : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}

theorem rpqReComp_mem (W : L2) (j : ℕ) : rpqReComp m r W j ∈ spatialGradeL2 m (r + 2 * j) :=
  Submodule.mem_inf.2 ⟨gradeL2_mem_spatialL2 _ (reL2_mem_spatialL2 W), gradeL2_mem_gradedL2 _ _⟩

theorem rpqImComp_mem (W : L2) (j : ℕ) : rpqImComp m r W j ∈ spatialGradeL2 m (r + 2 * j - 1) :=
  Submodule.mem_inf.2 ⟨gradeL2_mem_spatialL2 _ (imL2_mem_spatialL2 W), gradeL2_mem_gradedL2 _ _⟩

theorem gradeL2_reL2_eq_zero_of_rpq (hP : cliffordL2 m (rpqOp m r p q) W = W) {k : ℕ}
    (hk : ∀ j ∈ Finset.Icc p q, k ≠ r + 2 * j) :
    cliffordL2 m (gradeOp m k) (cliffordL2 m (reOp m) W) = 0 := by
  rw [gradeL2_reL2, gradeL2_eq_zero_of_rpq hP hk, map_zero]

theorem gradeL2_imL2_eq_zero_of_rpq (hP : cliffordL2 m (rpqOp m r p q) W = W) {k : ℕ}
    (hk : ∀ j ∈ Finset.Icc p q, k + 1 ≠ r + 2 * j) :
    cliffordL2 m (gradeOp m k) (cliffordL2 m (imOp m) W) = 0 := by
  rw [← imL2_gradeL2_succ, gradeL2_eq_zero_of_rpq hP hk, map_zero]

theorem reL2_eq_sum_rpqReComp (hP : cliffordL2 m (rpqOp m r p q) W = W) :
    cliffordL2 m (reOp m) W = ∑ j ∈ Finset.Icc p q, rpqReComp m r W j := by
  have h1 : ∑ j ∈ Finset.Icc p q, rpqReComp m r W j =
      cliffordL2 m (reOp m) (cliffordL2 m (rpqOp m r p q) W) := by
    rw [cliffordL2_rpqOp, map_sum]
    exact Finset.sum_congr rfl fun j _ => gradeL2_reL2 _ W
  exact ((congrArg (cliffordL2 m (reOp m)) hP).symm.trans h1.symm)

theorem imL2_eq_sum_rpqImComp (hr : 0 < r) (hP : cliffordL2 m (rpqOp m r p q) W = W) :
    cliffordL2 m (imOp m) W = ∑ j ∈ Finset.Icc p q, rpqImComp m r W j := by
  have h1 : ∑ j ∈ Finset.Icc p q, rpqImComp m r W j =
      cliffordL2 m (imOp m) (cliffordL2 m (rpqOp m r p q) W) := by
    rw [cliffordL2_rpqOp, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : r + 2 * j - 1 + 1 = r + 2 * j := by omega
    rw [congrArg (fun k => cliffordL2 m (gradeOp m k) W) e.symm]
    exact (imL2_gradeL2_succ _ W).symm
  exact ((congrArg (cliffordL2 m (imOp m)) hP).symm.trans h1.symm)

/-- `[Im W]_k` through the `u_{r+2j}`. -/
theorem gradeL2_imL2_eq_sum (hW : W ∈ hardyRPQL2 m r p q) (k : ℕ) :
    cliffordL2 m (gradeOp m k) (cliffordL2 m (imOp m) W) =
      ∑ j ∈ Finset.Icc p q, ((if k = r + 2 * j + 1 then hilbertPlusL2 m (rpqReComp m r W j) else 0) +
        (if k + 1 = r + 2 * j then hilbertMinusL2 m (rpqReComp m r W j) else 0)) := by
  obtain ⟨hH, hP⟩ := Submodule.mem_inf.1 hW
  rw [imL2_eq_hilbertL2_reL2 hH, reL2_eq_sum_rpqReComp (mem_fixedL2.1 hP)]
  exact gradeL2_hilbertL2_sum _ fun j _ => (Submodule.mem_inf.1 (rpqReComp_mem W j)).2

/-- `[Re W]_k` through the `v_{r+2j−1}`. -/
theorem gradeL2_reL2_eq_sum (hr : 0 < r) (hW : W ∈ hardyRPQL2 m r p q) (k : ℕ) :
    cliffordL2 m (gradeOp m k) (cliffordL2 m (reOp m) W) =
      ∑ j ∈ Finset.Icc p q, ((if k = r + 2 * j - 1 + 1 then
          hilbertPlusL2 m (rpqImComp m r W j) else 0) +
        (if k + 1 = r + 2 * j - 1 then hilbertMinusL2 m (rpqImComp m r W j) else 0)) := by
  obtain ⟨hH, hP⟩ := Submodule.mem_inf.1 hW
  rw [reL2_eq_hilbertL2_imL2 hH, imL2_eq_sum_rpqImComp hr (mem_fixedL2.1 hP)]
  exact gradeL2_hilbertL2_sum _ fun j _ => (Submodule.mem_inf.1 (rpqImComp_mem W j)).2

/-- **(13)** `H⁺[u_{r+2q}] = 0`. -/
theorem hilbertPlusL2_rpqReComp_top (hpq : p ≤ q) (hW : W ∈ hardyRPQL2 m r p q) :
    hilbertPlusL2 m (rpqReComp m r W q) = 0 := by
  have h := gradeL2_imL2_eq_sum hW (r + 2 * q + 1)
  rw [gradeL2_imL2_eq_zero_of_rpq (mem_fixedL2.1 (Submodule.mem_inf.1 hW).2)
      fun j hj => by simp only [Finset.mem_Icc] at hj; omega, Finset.sum_add_distrib,
    sum_ite_of_iff (j₀ := q) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega),
    sum_ite_of_iff (j₀ := q + 1) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)] at h
  simpa [Finset.mem_Icc.2 ⟨hpq, le_rfl⟩] using h.symm

/-- **(11)** `H⁻[u_{r+2p}] = v_{r+2p−1}`. -/
theorem hilbertMinusL2_rpqReComp_bot (hr : 0 < r) (hpq : p ≤ q) (hW : W ∈ hardyRPQL2 m r p q) :
    hilbertMinusL2 m (rpqReComp m r W p) = rpqImComp m r W p := by
  have h := gradeL2_imL2_eq_sum hW (r + 2 * p - 1)
  rw [Finset.sum_add_distrib,
    sum_ite_of_iff (j₀ := q + 1) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega),
    sum_ite_of_iff (j₀ := p) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)] at h
  simp only [show q + 1 ∉ Finset.Icc p q by simp, Finset.mem_Icc.2 ⟨le_rfl, hpq⟩, ↓reduceIte,
    zero_add] at h
  exact h.symm

/-- **(12)** `H⁺[u_{r+2j}] + H⁻[u_{r+2j+2}] = v_{r+2j+1}`, `p ≤ j < q`. -/
theorem hilbertL2_rpqReComp_mid (hW : W ∈ hardyRPQL2 m r p q) {j : ℕ}
    (hj : j ∈ Finset.Ico p q) :
    hilbertPlusL2 m (rpqReComp m r W j) + hilbertMinusL2 m (rpqReComp m r W (j + 1)) =
      rpqImComp m r W (j + 1) := by
  simp only [Finset.mem_Ico] at hj
  have h := gradeL2_imL2_eq_sum hW (r + 2 * (j + 1) - 1)
  rw [Finset.sum_add_distrib,
    sum_ite_of_iff (j₀ := j) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega),
    sum_ite_of_iff (j₀ := j + 1) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)] at h
  have hj1 : j ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨hj.1, hj.2.le⟩
  have hj2 : j + 1 ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨by omega, hj.2⟩
  simp only [hj1, hj2, ↓reduceIte] at h
  exact h.symm

/-- **(14)** `H⁻[v_{r+2p−1}] = 0`. -/
theorem hilbertMinusL2_rpqImComp_bot (hr : 0 < r) (hpq : p ≤ q) (hW : W ∈ hardyRPQL2 m r p q) :
    hilbertMinusL2 m (rpqImComp m r W p) = 0 := by
  by_cases hz : r + 2 * p - 1 = 0
  · have hg := (Submodule.mem_inf.1 (rpqImComp_mem (r := r) W p)).2
    rw [hz] at hg
    rw [← mem_gradedL2.1 hg, hilbertMinusL2_gradeL2_zero]
  · have h := gradeL2_reL2_eq_sum hr hW (r + 2 * p - 2)
    rw [gradeL2_reL2_eq_zero_of_rpq (mem_fixedL2.1 (Submodule.mem_inf.1 hW).2)
        fun j hj => by simp only [Finset.mem_Icc] at hj; omega, Finset.sum_add_distrib,
      sum_ite_of_iff (j₀ := q + 1) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega),
      sum_ite_of_iff (j₀ := p) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)] at h
    simp only [show q + 1 ∉ Finset.Icc p q by simp, Finset.mem_Icc.2 ⟨le_rfl, hpq⟩, ↓reduceIte,
      zero_add] at h
    exact h.symm

/-- **(15)** `H⁺[v_{r+2j−1}] + H⁻[v_{r+2j+1}] = u_{r+2j}`, `p ≤ j < q`. -/
theorem hilbertL2_rpqImComp_mid (hr : 0 < r) (hW : W ∈ hardyRPQL2 m r p q) {j : ℕ}
    (hj : j ∈ Finset.Ico p q) :
    hilbertPlusL2 m (rpqImComp m r W j) + hilbertMinusL2 m (rpqImComp m r W (j + 1)) =
      rpqReComp m r W j := by
  simp only [Finset.mem_Ico] at hj
  have h := gradeL2_reL2_eq_sum hr hW (r + 2 * j)
  rw [Finset.sum_add_distrib,
    sum_ite_of_iff (j₀ := j) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega),
    sum_ite_of_iff (j₀ := j + 1) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)] at h
  have hj1 : j ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨hj.1, hj.2.le⟩
  have hj2 : j + 1 ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨by omega, hj.2⟩
  simp only [hj1, hj2, ↓reduceIte] at h
  exact h.symm

/-- **(16)** `H⁺[v_{r+2q−1}] = u_{r+2q}`. -/
theorem hilbertPlusL2_rpqImComp_top (hr : 0 < r) (hpq : p ≤ q) (hW : W ∈ hardyRPQL2 m r p q) :
    hilbertPlusL2 m (rpqImComp m r W q) = rpqReComp m r W q := by
  have h := gradeL2_reL2_eq_sum hr hW (r + 2 * q)
  rw [Finset.sum_add_distrib,
    sum_ite_of_iff (j₀ := q) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega),
    sum_ite_of_iff (j₀ := q + 1) (fun i hi => by simp only [Finset.mem_Icc] at hi; omega)] at h
  simp only [show q + 1 ∉ Finset.Icc p q by simp, Finset.mem_Icc.2 ⟨hpq, le_rfl⟩, ↓reduceIte,
    add_zero] at h
  exact h.symm

/-- `W = ∑ u + ē₀(∑_{j<q} H[u_{r+2j}] + H⁻[u_{r+2q}])`. -/
theorem eq_sum_rpqReComp (hpq : p ≤ q) (hW : W ∈ hardyRPQL2 m r p q) :
    W = ∑ j ∈ Finset.Icc p q, rpqReComp m r W j + cliffordL2 m (conjGenZeroOp m)
      (∑ j ∈ Finset.Ico p q, hilbertL2 m (rpqReComp m r W j) +
        hilbertMinusL2 m (rpqReComp m r W q)) := by
  obtain ⟨hH, hP⟩ := Submodule.mem_inf.1 hW
  have hV : cliffordL2 m (imOp m) W = ∑ j ∈ Finset.Ico p q, hilbertL2 m (rpqReComp m r W j) +
      hilbertMinusL2 m (rpqReComp m r W q) := by
    rw [imL2_eq_hilbertL2_reL2 hH, reL2_eq_sum_rpqReComp (mem_fixedL2.1 hP), map_sum,
      ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hpq,
      hilbertL2_eq_add (rpqReComp m r W q), hilbertPlusL2_rpqReComp_top hpq hW, zero_add]
  rw [← hV, ← reL2_eq_sum_rpqReComp (mem_fixedL2.1 hP)]
  exact (reL2_add_conjGenZeroL2_imL2 W).symm

/-- `W = (H⁺[v_{r+2p−1}] + ∑_{j>p} H[v_{r+2j−1}]) + ē₀ ∑ v`. -/
theorem eq_sum_rpqImComp (hr : 0 < r) (hpq : p ≤ q) (hW : W ∈ hardyRPQL2 m r p q) :
    W = (hilbertPlusL2 m (rpqImComp m r W p) +
        ∑ j ∈ Finset.Ioc p q, hilbertL2 m (rpqImComp m r W j)) +
      cliffordL2 m (conjGenZeroOp m) (∑ j ∈ Finset.Icc p q, rpqImComp m r W j) := by
  obtain ⟨hH, hP⟩ := Submodule.mem_inf.1 hW
  have hU : cliffordL2 m (reOp m) W = hilbertPlusL2 m (rpqImComp m r W p) +
      ∑ j ∈ Finset.Ioc p q, hilbertL2 m (rpqImComp m r W j) := by
    rw [reL2_eq_hilbertL2_imL2 hH, imL2_eq_sum_rpqImComp hr (mem_fixedL2.1 hP), map_sum,
      Finset.Icc_eq_cons_Ioc hpq, Finset.sum_cons, hilbertL2_eq_add (rpqImComp m r W p),
      hilbertMinusL2_rpqImComp_bot hr hpq hW, add_zero]
  rw [← hU, ← imL2_eq_sum_rpqImComp hr (mem_fixedL2.1 hP)]
  exact (reL2_add_conjGenZeroL2_imL2 W).symm

end RPQ

/-! ## The converse and the decompositions of `H²_{(r,p,q)}(ℝᵐ)` -/

theorem fixedL2_add {T : L2 →L[ℂ] L2} {f g : L2} (hf : T f = f) (hg : T g = g) :
    T (f + g) = f + g := by
  rw [map_add, hf, hg]

theorem rpq_sum {r p q : ℕ} (s : Finset ℕ) {x : ℕ → L2}
    (hx : ∀ i ∈ s, cliffordL2 m (rpqOp m r p q) (x i) = x i) :
    cliffordL2 m (rpqOp m r p q) (∑ i ∈ s, x i) = ∑ i ∈ s, x i := by
  rw [map_sum]
  exact Finset.sum_congr rfl hx

/-- `ē₀H⁻[u]` for a `ℂ_m`-valued `k`-vector `u` is a `k`-vector. -/
theorem conjGenZeroL2_hilbertMinusL2_mem {k : ℕ} {u : L2} (hS : u ∈ spatialL2 m)
    (hk : u ∈ gradedL2 m k) :
    cliffordL2 m (conjGenZeroOp m) (hilbertMinusL2 m u) ∈ gradedL2 m k := by
  rcases k with _ | l
  · rw [← gradeL2_of_mem hk, hilbertMinusL2_gradeL2_zero, map_zero]
    exact Submodule.zero_mem _
  · exact conjGenZeroL2_mem_gradedL2 (hilbertMinusL2_mem_spatialL2 hS)
      (hilbertMinusL2_mem_gradedL2 hk)

/-- `ē₀H⁺[u]` for a `ℂ_m`-valued `k`-vector `u` is a `(k + 2)`-vector. -/
theorem conjGenZeroL2_hilbertPlusL2_mem {k : ℕ} {u : L2} (hS : u ∈ spatialL2 m)
    (hk : u ∈ gradedL2 m k) :
    cliffordL2 m (conjGenZeroOp m) (hilbertPlusL2 m u) ∈ gradedL2 m (k + 2) :=
  conjGenZeroL2_mem_gradedL2 (hilbertPlusL2_mem_spatialL2 hS) (hilbertPlusL2_mem_gradedL2 hk)

theorem rpq_of_gradedL2 {r p q j : ℕ} (hj : j ∈ Finset.Icc p q) {x : L2}
    (hx : x ∈ gradedL2 m (r + 2 * j)) : cliffordL2 m (rpqOp m r p q) x = x :=
  gradeL2_rpq_of_mem hj (gradeL2_of_mem hx)

/-- `𝒜[u_{r+2j}]` is `ℂ^{(r,p,q)}_{m+1}`-valued, `p ≤ j < q`. -/
theorem rpq_hardyAL2 {r p q j : ℕ} (hj : j ∈ Finset.Ico p q) {u : L2}
    (hu : u ∈ spatialGradeL2 m (r + 2 * j)) :
    cliffordL2 m (rpqOp m r p q) (hardyAL2 m u) = hardyAL2 m u := by
  obtain ⟨hS, hG⟩ := Submodule.mem_inf.1 hu
  simp only [Finset.mem_Ico] at hj
  rw [hardyAL2_apply, hilbertL2_eq_add, (cliffordL2 m (conjGenZeroOp m)).map_add]
  refine fixedL2_add (rpq_of_gradedL2 (Finset.mem_Icc.2 ⟨hj.1, hj.2.le⟩) hG)
    (fixedL2_add (rpq_of_gradedL2 (j := j + 1) (Finset.mem_Icc.2 ⟨by omega, hj.2⟩) ?_)
      (rpq_of_gradedL2 (Finset.mem_Icc.2 ⟨hj.1, hj.2.le⟩)
        (conjGenZeroL2_hilbertMinusL2_mem hS hG)))
  have := conjGenZeroL2_hilbertPlusL2_mem hS hG
  rwa [show r + 2 * j + 2 = r + 2 * (j + 1) by ring] at this

/-- `𝒜̃[u_{r+2q}]` is `ℂ^{(r,p,q)}_{m+1}`-valued. -/
theorem rpq_hardyTildeAL2 {r p q : ℕ} (hpq : p ≤ q) {u : L2}
    (hu : u ∈ spatialGradeL2 m (r + 2 * q)) :
    cliffordL2 m (rpqOp m r p q) (hardyTildeAL2 m u) = hardyTildeAL2 m u := by
  obtain ⟨hS, hG⟩ := Submodule.mem_inf.1 hu
  have hq : q ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨hpq, le_rfl⟩
  rw [hardyTildeAL2_apply]
  exact fixedL2_add (rpq_of_gradedL2 hq hG)
    (rpq_of_gradedL2 hq (conjGenZeroL2_hilbertMinusL2_mem hS hG))

/-- **The converse** [BDDeS12, Proposition 5], first part: `∑_{j<q} 𝒜[u_{r+2j}] + 𝒜̃[u_{r+2q}]`
belongs to `H²_{(r,p,q)}(ℝᵐ)`, `m ≥ 1`. -/
theorem sum_hardyAL2_mem_hardyRPQL2 (hm : 0 < m) {r p q : ℕ} (hpq : p ≤ q) {u : ℕ → L2}
    (hu : ∀ j ∈ Finset.Ico p q, u j ∈ spatialGradeL2 m (r + 2 * j)) (huq : u q ∈ plusL2 m (r + 2 * q)) :
    ∑ j ∈ Finset.Ico p q, hardyAL2 m (u j) + hardyTildeAL2 m (u q) ∈ hardyRPQL2 m r p q := by
  obtain ⟨hS, hG, hP⟩ := mem_plusL2.1 huq
  have hA : hardyTildeAL2 m (u q) = hardyAL2 m (u q) := by
    rw [hardyTildeAL2_apply, hardyAL2_apply, hilbertL2_eq_add, hP, zero_add]
  refine Submodule.mem_inf.2 ⟨Submodule.add_mem _ (Submodule.sum_mem _ fun j _ =>
    hardyAL2_mem_euclideanHardyL2 hm _) (by rw [hA]; exact hardyAL2_mem_euclideanHardyL2 hm _), ?_⟩
  rw [mem_fixedL2]
  exact fixedL2_add (rpq_sum _ fun j hj => rpq_hardyAL2 hj (hu j hj))
    (rpq_hardyTildeAL2 hpq (Submodule.mem_inf.2 ⟨hS, hG⟩))

/-- `ℬ[v_{r+2j−1}]` is `ℂ^{(r,p,q)}_{m+1}`-valued, `p < j ≤ q`, `0 < r`. -/
theorem rpq_hardyBL2 {r p q j : ℕ} (hr : 0 < r) (hj : j ∈ Finset.Ioc p q) {v : L2}
    (hv : v ∈ spatialGradeL2 m (r + 2 * j - 1)) :
    cliffordL2 m (rpqOp m r p q) (hardyBL2 m v) = hardyBL2 m v := by
  obtain ⟨hS, hG⟩ := Submodule.mem_inf.1 hv
  simp only [Finset.mem_Ioc] at hj
  have hj1 : j ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨hj.1.le, hj.2⟩
  have hj0 : j - 1 ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, r + 2 * j - 1 = l + 1 := ⟨r + 2 * j - 2, by omega⟩
  rw [hl] at hG
  rw [hardyBL2_apply, hilbertL2_eq_add]
  refine fixedL2_add (fixedL2_add (rpq_of_gradedL2 hj1 ?_) (rpq_of_gradedL2 hj0 ?_))
    (rpq_of_gradedL2 hj1 ?_)
  · have := hilbertPlusL2_mem_gradedL2 hG
    rwa [show l + 1 + 1 = r + 2 * j by omega] at this
  · have := hilbertMinusL2_mem_gradedL2 hG
    rwa [show l = r + 2 * (j - 1) by omega] at this
  · have := conjGenZeroL2_mem_gradedL2 hS hG
    rwa [show l + 1 + 1 = r + 2 * j by omega] at this

/-- `ℬ̃[v_{r+2p−1}]` is `ℂ^{(r,p,q)}_{m+1}`-valued, `0 < r`. -/
theorem rpq_hardyTildeBL2 {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q) {v : L2}
    (hv : v ∈ spatialGradeL2 m (r + 2 * p - 1)) :
    cliffordL2 m (rpqOp m r p q) (hardyTildeBL2 m v) = hardyTildeBL2 m v := by
  obtain ⟨hS, hG⟩ := Submodule.mem_inf.1 hv
  have hp : p ∈ Finset.Icc p q := Finset.mem_Icc.2 ⟨le_rfl, hpq⟩
  obtain ⟨l, hl⟩ : ∃ l, r + 2 * p - 1 = l := ⟨_, rfl⟩
  rw [hl] at hG
  rw [hardyTildeBL2_apply]
  refine fixedL2_add (rpq_of_gradedL2 hp ?_) (rpq_of_gradedL2 hp ?_)
  · have := hilbertPlusL2_mem_gradedL2 hG
    rwa [show l + 1 = r + 2 * p by omega] at this
  · have := conjGenZeroL2_mem_gradedL2 hS hG
    rwa [show l + 1 = r + 2 * p by omega] at this

/-- **The converse** [BDDeS12, Proposition 5], second part: `ℬ̃[v_{r+2p−1}] + ∑_{j>p} ℬ[v_{r+2j−1}]`
belongs to `H²_{(r,p,q)}(ℝᵐ)`, `0 < r`, `m ≥ 1`. -/
theorem sum_hardyBL2_mem_hardyRPQL2 (hm : 0 < m) {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q)
    {v : ℕ → L2} (hvp : v p ∈ minusL2 m (r + 2 * p - 1))
    (hv : ∀ j ∈ Finset.Ioc p q, v j ∈ spatialGradeL2 m (r + 2 * j - 1)) :
    hardyTildeBL2 m (v p) + ∑ j ∈ Finset.Ioc p q, hardyBL2 m (v j) ∈ hardyRPQL2 m r p q := by
  obtain ⟨hS, hG, hM⟩ := mem_minusL2.1 hvp
  have hB : hardyTildeBL2 m (v p) = hardyBL2 m (v p) := by
    rw [hardyTildeBL2_apply, hardyBL2_apply, hilbertL2_eq_add, hM, add_zero]
  refine Submodule.mem_inf.2 ⟨Submodule.add_mem _ (by rw [hB]; exact hardyBL2_mem_euclideanHardyL2 hm _)
    (Submodule.sum_mem _ fun j _ => hardyBL2_mem_euclideanHardyL2 hm _), ?_⟩
  rw [mem_fixedL2]
  exact fixedL2_add (rpq_hardyTildeBL2 hr hpq (Submodule.mem_inf.2 ⟨hS, hG⟩))
    (rpq_sum _ fun j hj => rpq_hardyBL2 hr hj (hv j hj))

/-- **The `𝒜`-decomposition** [BDDeS12, Corollary 3]: `W ∈ H²_{(r,p,q)}(ℝᵐ)` is
`∑_{j<q} 𝒜[u_{r+2j}] + 𝒜̃[u_{r+2q}]` with `u_{r+2j} = [Re W]_{r+2j}`. -/
theorem eq_sum_hardyAL2_rpqReComp {r p q : ℕ} (hpq : p ≤ q) {W : L2}
    (hW : W ∈ hardyRPQL2 m r p q) :
    W = ∑ j ∈ Finset.Ico p q, hardyAL2 m (rpqReComp m r W j) +
      hardyTildeAL2 m (rpqReComp m r W q) := by
  conv_lhs => rw [eq_sum_rpqReComp hpq hW]
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hpq, map_add, map_sum]
  simp only [hardyAL2_apply, hardyTildeAL2_apply, Finset.sum_add_distrib]
  abel

/-- **The decomposition is unique**: the `u_{r+2j}` of `∑_{j<q} 𝒜[u_{r+2j}] + 𝒜̃[u_{r+2q}]` are
the `[Re W]_{r+2j}`. -/
theorem rpqReComp_sum_hardyAL2 {r p q : ℕ} (hpq : p ≤ q) {u : ℕ → L2}
    (hu : ∀ j ∈ Finset.Icc p q, u j ∈ spatialGradeL2 m (r + 2 * j)) {j : ℕ}
    (hj : j ∈ Finset.Icc p q) :
    rpqReComp m r (∑ i ∈ Finset.Ico p q, hardyAL2 m (u i) + hardyTildeAL2 m (u q)) j = u j := by
  have hS : ∀ i ∈ Finset.Icc p q, u i ∈ spatialL2 m := fun i hi => (Submodule.mem_inf.1 (hu i hi)).1
  have hRe : cliffordL2 m (reOp m)
      (∑ i ∈ Finset.Ico p q, hardyAL2 m (u i) + hardyTildeAL2 m (u q)) =
        ∑ i ∈ Finset.Icc p q, u i := by
    rw [map_add, map_sum, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top hpq,
      reL2_hardyTildeAL2 (hS q (Finset.mem_Icc.2 ⟨hpq, le_rfl⟩))]
    congr 1
    exact Finset.sum_congr rfl fun i hi => reL2_hardyAL2 (hS i (by
      simp only [Finset.mem_Ico] at hi; exact Finset.mem_Icc.2 ⟨hi.1, hi.2.le⟩))
  rw [rpqReComp, hRe, map_sum, Finset.sum_eq_single j]
  · exact gradeL2_of_mem (Submodule.mem_inf.1 (hu j hj)).2
  · intro i hi hij
    exact gradeL2_of_mem_ne (Submodule.mem_inf.1 (hu i hi)).2 (by omega)
  · intro h; exact absurd hj h

/-- **The `ℬ`-decomposition** [BDDeS12, Corollary 3]: `W ∈ H²_{(r,p,q)}(ℝᵐ)` is
`ℬ̃[v_{r+2p−1}] + ∑_{j>p} ℬ[v_{r+2j−1}]` with `v_{r+2j−1} = [Im W]_{r+2j−1}`, `0 < r`. -/
theorem eq_sum_hardyBL2_rpqImComp {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q) {W : L2}
    (hW : W ∈ hardyRPQL2 m r p q) :
    W = hardyTildeBL2 m (rpqImComp m r W p) +
      ∑ j ∈ Finset.Ioc p q, hardyBL2 m (rpqImComp m r W j) := by
  conv_lhs => rw [eq_sum_rpqImComp hr hpq hW]
  rw [Finset.Icc_eq_cons_Ioc hpq, Finset.sum_cons, map_add, map_sum]
  simp only [hardyBL2_apply, hardyTildeBL2_apply, Finset.sum_add_distrib]
  abel

/-- `Im ℬ[v] = v` for `v ∈ L²(ℝᵐ; ℂ_m)`. -/
theorem imL2_hardyBL2 {v : L2} (hv : v ∈ spatialL2 m) :
    cliffordL2 m (imOp m) (hardyBL2 m v) = v := by
  rw [hardyBL2_apply, map_add, imL2_hilbertL2, imL2_of_mem_spatialL2 hv, map_zero,
    neg_zero, zero_add, imL2_conjGenZeroL2, reL2_of_mem_spatialL2 hv]

/-- **The `ℬ`-decomposition is unique**. -/
theorem rpqImComp_sum_hardyBL2 {r p q : ℕ} (hpq : p ≤ q) {v : ℕ → L2}
    (hv : ∀ j ∈ Finset.Icc p q, v j ∈ spatialGradeL2 m (r + 2 * j - 1)) {j : ℕ}
    (hj : j ∈ Finset.Icc p q) :
    rpqImComp m r (hardyTildeBL2 m (v p) + ∑ i ∈ Finset.Ioc p q, hardyBL2 m (v i)) j = v j := by
  have hS : ∀ i ∈ Finset.Icc p q, v i ∈ spatialL2 m := fun i hi => (Submodule.mem_inf.1 (hv i hi)).1
  have hIm : cliffordL2 m (imOp m)
      (hardyTildeBL2 m (v p) + ∑ i ∈ Finset.Ioc p q, hardyBL2 m (v i)) =
        ∑ i ∈ Finset.Icc p q, v i := by
    rw [map_add, map_sum, Finset.Icc_eq_cons_Ioc hpq, Finset.sum_cons,
      imL2_hardyTildeBL2 (hS p (Finset.mem_Icc.2 ⟨le_rfl, hpq⟩))]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    exact imL2_hardyBL2 (hS i (by
      simp only [Finset.mem_Ioc] at hi; exact Finset.mem_Icc.2 ⟨hi.1.le, hi.2⟩))
  rw [rpqImComp, hIm, map_sum, Finset.sum_eq_single j]
  · exact gradeL2_of_mem (Submodule.mem_inf.1 (hv j hj)).2
  · intro i hi hij
    exact gradeL2_of_mem_ne (Submodule.mem_inf.1 (hv i hi)).2 (by omega)
  · intro h; exact absurd hj h

/-! ## `H²_E(ℝᵐ)` -/

/-- `[·]_k = 0` for `k > m + 1`. -/
theorem gradeOp_eq_zero_of_lt {k : ℕ} (hk : m + 1 < k) : gradeOp m k = 0 := by
  ext a : 1
  apply (euclideanCliffordCoordinateEquiv (m + 1)).injective
  funext A
  rw [LinearMap.zero_apply, map_zero, coord_gradeProj]
  split_ifs with h
  · have := A.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  · rfl

theorem gradeL2_eq_zero_of_lt {k : ℕ} (hk : m + 1 < k) (g : L2) :
    cliffordL2 m (gradeOp m k) g = 0 := by
  rw [gradeOp_eq_zero_of_lt hk, map_zero]; rfl

/-- **The even part** `ℝ⁺_{0,m+1} = ⊕_{k even} ℝ^{(k)}_{0,m+1}`, `k = 2j ≤ m + 1`: the
`(r, p, q) = (0, 0, ⌊(m+1)/2⌋)` projection. -/
abbrev evenOp (m : ℕ) : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)) :=
  rpqOp m 0 0 ((m + 1) / 2)

/-- **`H²_E(ℝᵐ)`**: the `ℂ⁺_{m+1}`-valued functions of `H²(ℝᵐ)`. -/
abbrev hardyEvenL2 (m : ℕ) :
    Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  hardyRPQL2 m 0 0 ((m + 1) / 2)

/-- **`L²(ℝᵐ; ℂ⁺_m)`**: the even `ℂ_m`-valued functions. -/
def spatialEvenL2 (m : ℕ) :
    Submodule ℂ (Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
  spatialL2 m ⊓ fixedL2 (cliffordL2 m (evenOp m))

theorem rpq_reL2 {r p q : ℕ} (g : L2) :
    cliffordL2 m (rpqOp m r p q) (cliffordL2 m (reOp m) g) =
      cliffordL2 m (reOp m) (cliffordL2 m (rpqOp m r p q) g) := by
  rw [cliffordL2_rpqOp, cliffordL2_rpqOp, map_sum]
  exact Finset.sum_congr rfl fun j _ => gradeL2_reL2 _ g

/-- A `k`-vector with `k` even is `ℂ⁺_{m+1}`-valued. -/
theorem evenOp_of_gradedL2 {k : ℕ} (hk : Even k) {x : L2} (hx : x ∈ gradedL2 m k) :
    cliffordL2 m (evenOp m) x = x := by
  by_cases hkm : k ≤ m + 1
  · obtain ⟨j, rfl⟩ := hk
    exact rpq_of_gradedL2 (j := j) (Finset.mem_Icc.2 ⟨Nat.zero_le _, by omega⟩)
      (by rwa [show 0 + 2 * j = j + j by ring])
  · rw [← gradeL2_of_mem hx, gradeL2_eq_zero_of_lt (by omega), map_zero]

/-- **`H²_E(ℝᵐ) = 𝒜[L²(ℝᵐ; ℂ⁺_m)]`**, `m ≥ 1`. -/
theorem mem_hardyEvenL2_iff (hm : 0 < m) {W : L2} :
    W ∈ hardyEvenL2 m ↔ ∃ u ∈ spatialEvenL2 m, W = hardyAL2 m u := by
  constructor
  · intro hW
    obtain ⟨hH, hP⟩ := Submodule.mem_inf.1 hW
    refine ⟨cliffordL2 m (reOp m) W, Submodule.mem_inf.2 ⟨reL2_mem_spatialL2 W, ?_⟩,
      eq_hardyAL2_reL2 hH⟩
    rw [mem_fixedL2, rpq_reL2, mem_fixedL2.1 hP]
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨hS, hE⟩ := Submodule.mem_inf.1 hu
    refine Submodule.mem_inf.2 ⟨hardyAL2_mem_euclideanHardyL2 hm u, mem_fixedL2.2 ?_⟩
    have hu' : u = ∑ j ∈ Finset.Icc 0 ((m + 1) / 2), cliffordL2 m (gradeOp m (0 + 2 * j)) u := by
      rw [← cliffordL2_rpqOp]; exact (mem_fixedL2.1 hE).symm
    rw [hu', map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hG := gradeL2_mem_gradedL2 (m := m) (0 + 2 * j) u
    have hS' := gradeL2_mem_spatialL2 (0 + 2 * j) hS
    have hev : Even (0 + 2 * j) := ⟨j, by ring⟩
    rw [hardyAL2_apply, hilbertL2_eq_add, (cliffordL2 m (conjGenZeroOp m)).map_add]
    refine fixedL2_add (evenOp_of_gradedL2 hev hG) (fixedL2_add (evenOp_of_gradedL2 ?_
      (conjGenZeroL2_hilbertPlusL2_mem hS' hG)) (evenOp_of_gradedL2 hev
        (conjGenZeroL2_hilbertMinusL2_mem hS' hG)))
    exact ⟨j + 1, by ring⟩

/-- **`H²_E(ℝᵐ) ≅ L²(ℝᵐ; ℂ⁺_m)`** through `𝒜` and `Re`, `m ≥ 1`. -/
def spatialEvenHardyEquiv (hm : 0 < m) : spatialEvenL2 m ≃ₗ[ℂ] hardyEvenL2 m where
  toFun u := ⟨hardyAL2 m (u : L2), (mem_hardyEvenL2_iff hm).2 ⟨u, u.2, rfl⟩⟩
  invFun W := ⟨cliffordL2 m (reOp m) (W : L2), Submodule.mem_inf.2 ⟨reL2_mem_spatialL2 _, by
    rw [mem_fixedL2, rpq_reL2, mem_fixedL2.1 (Submodule.mem_inf.1 W.2).2]⟩⟩
  map_add' u v := Subtype.ext (by simp only [Submodule.coe_add, map_add])
  map_smul' c u := Subtype.ext (by simp only [Submodule.coe_smul, map_smul, RingHom.id_apply])
  left_inv u := Subtype.ext (reL2_hardyAL2 (Submodule.mem_inf.1 u.2).1)
  right_inv W := Subtype.ext (eq_hardyAL2_reL2 (Submodule.mem_inf.1 W.2).1).symm

/-- `Re[·]_{m+1} = 0`: the `(m + 1)`-vectors contain `e₀`, so `L²(ℝᵐ; ℂ^{(m+1)}_m) = 0`. -/
theorem reOp_gradeProj_top (a : Cl) : reOp m (gradeProj (m + 1) (m + 1) a) = 0 := by
  have hW : wedgeOp 0 (gradeProj (m + 1) (m + 1) a) = 0 := by
    change vectorOuter _ _ = 0
    rw [← gradeProj_vectorOuter, show gradeProj (m + 1) (m + 1 + 1) = (0 : Module.End ℝ Cl) from
      gradeOp_eq_zero_of_lt (by omega)]
    rfl
  have h := dotOp_wedgeOp_apply (m := m) 0 0 (gradeProj (m + 1) (m + 1) a)
  rw [hW, map_zero] at h
  simp only [↓reduceIte] at h
  rw [reOp_apply, neg_add_eq_zero.1 h.symm, add_neg_cancel]

theorem reL2_gradeL2_top (g : L2) :
    cliffordL2 m (reOp m) (cliffordL2 m (gradeOp m (m + 1)) g) = 0 := by
  rw [cliffordL2_cliffordL2, show reOp m * gradeOp m (m + 1) = 0 from
    LinearMap.ext fun a => reOp_gradeProj_top a, map_zero]
  rfl

/-- **`L²(ℝᵐ; ℂ^{(m+1)}_m) = 0`**. -/
theorem eq_zero_of_mem_spatialGradeL2_top {u : L2} (hu : u ∈ spatialGradeL2 m (m + 1)) : u = 0 := by
  obtain ⟨hS, hG⟩ := Submodule.mem_inf.1 hu
  rw [← reL2_of_mem_spatialL2 hS, ← gradeL2_of_mem hG, reL2_gradeL2_top]

/-- **`L₂⁺(ℝᵐ; ℂ^{(m)}_m) = L²(ℝᵐ; ℂ^{(m)}_m)`**: `H⁺` vanishes on the `ℂ_m`-valued `m`-vectors. -/
theorem hilbertPlusL2_eq_zero_of_top {u : L2} (hu : u ∈ spatialGradeL2 m m) :
    hilbertPlusL2 m u = 0 := by
  obtain ⟨hS, hG⟩ := Submodule.mem_inf.1 hu
  exact eq_zero_of_mem_spatialGradeL2_top (Submodule.mem_inf.2
    ⟨hilbertPlusL2_mem_spatialL2 hS, hilbertPlusL2_mem_gradedL2 hG⟩)

/-! ## The decompositions as statements about sets -/

/-- **`H²_{(r)}(ℝᵐ) = 𝒜̃[L₂⁺(ℝᵐ; ℂ^{(r)}_m)]`**, `0 < r`, `m ≥ 1`. -/
theorem mem_hardyGradeL2_iff_plus (hm : 0 < m) {r : ℕ} (hr : 0 < r) {g : L2} :
    g ∈ hardyGradeL2 m r ↔ ∃ u ∈ plusL2 m r, g = hardyTildeAL2 m u :=
  ⟨fun hg => ⟨_, (hardyGradeL2_decomp hr hg).1.2, (hardyGradeL2_decomp hr hg).1.1⟩,
    fun ⟨_, hu, h⟩ => h ▸ hardyTildeAL2_mem hm hr hu⟩

/-- **`H²_{(r)}(ℝᵐ) = ℬ̃[L₂⁻(ℝᵐ; ℂ^{(r−1)}_m)]`**, `0 < r`, `m ≥ 1`. -/
theorem mem_hardyGradeL2_iff_minus (hm : 0 < m) {r : ℕ} (hr : 0 < r) {g : L2} :
    g ∈ hardyGradeL2 m r ↔ ∃ v ∈ minusL2 m (r - 1), g = hardyTildeBL2 m v :=
  ⟨fun hg => ⟨_, (hardyGradeL2_decomp hr hg).2.2, (hardyGradeL2_decomp hr hg).2.1⟩,
    fun ⟨_, hv, h⟩ => h ▸ hardyTildeBL2_mem hm hr hv⟩

/-- **[BDDeS12, Corollary 3]**, the `𝒜`-decomposition:
`H²_{(r,p,q)}(ℝᵐ) = ⊕_{j<q} 𝒜[L²(ℝᵐ; ℂ^{(r+2j)}_m)] ⊕ 𝒜̃[L₂⁺(ℝᵐ; ℂ^{(r+2q)}_m)]`, the components
being unique, `p ≤ q`, `m ≥ 1`. -/
theorem mem_hardyRPQL2_iff_sum_hardyAL2 (hm : 0 < m) {r p q : ℕ} (hpq : p ≤ q) {W : L2} :
    W ∈ hardyRPQL2 m r p q ↔ ∃ u : ℕ → L2, (∀ j ∈ Finset.Ico p q, u j ∈ spatialGradeL2 m (r + 2 * j)) ∧
      u q ∈ plusL2 m (r + 2 * q) ∧
      W = ∑ j ∈ Finset.Ico p q, hardyAL2 m (u j) + hardyTildeAL2 m (u q) := by
  constructor
  · intro hW
    refine ⟨rpqReComp m r W, fun j _ => rpqReComp_mem W j, mem_plusL2.2 ⟨?_, ?_,
      hilbertPlusL2_rpqReComp_top hpq hW⟩, eq_sum_hardyAL2_rpqReComp hpq hW⟩
    · exact (Submodule.mem_inf.1 (rpqReComp_mem W q)).1
    · exact (Submodule.mem_inf.1 (rpqReComp_mem W q)).2
  · rintro ⟨u, hu, huq, rfl⟩
    exact sum_hardyAL2_mem_hardyRPQL2 hm hpq hu huq

/-- **[BDDeS12, Corollary 3]**, the `ℬ`-decomposition:
`H²_{(r,p,q)}(ℝᵐ) = ℬ̃[L₂⁻(ℝᵐ; ℂ^{(r+2p−1)}_m)] ⊕ ⊕_{j>p} ℬ[L²(ℝᵐ; ℂ^{(r+2j−1)}_m)]`, the components
being unique, `0 < r`, `p ≤ q`, `m ≥ 1`. -/
theorem mem_hardyRPQL2_iff_sum_hardyBL2 (hm : 0 < m) {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q)
    {W : L2} :
    W ∈ hardyRPQL2 m r p q ↔ ∃ v : ℕ → L2, v p ∈ minusL2 m (r + 2 * p - 1) ∧
      (∀ j ∈ Finset.Ioc p q, v j ∈ spatialGradeL2 m (r + 2 * j - 1)) ∧
      W = hardyTildeBL2 m (v p) + ∑ j ∈ Finset.Ioc p q, hardyBL2 m (v j) := by
  constructor
  · intro hW
    refine ⟨rpqImComp m r W, mem_minusL2.2 ⟨?_, ?_, hilbertMinusL2_rpqImComp_bot hr hpq hW⟩,
      fun j _ => rpqImComp_mem W j, eq_sum_hardyBL2_rpqImComp hr hpq hW⟩
    · exact (Submodule.mem_inf.1 (rpqImComp_mem W p)).1
    · exact (Submodule.mem_inf.1 (rpqImComp_mem W p)).2
  · rintro ⟨v, hvp, hv, rfl⟩
    exact sum_hardyBL2_mem_hardyRPQL2 hm hr hpq hvp hv

/-- **[BDDeS12, §6]**, `m + 1` even: `H²_E(ℝᵐ) = ⊕_{j=0}^{(m−1)/2} 𝒜[L²(ℝᵐ; ℂ^{(2j)}_m)]`. -/
theorem mem_hardyEvenL2_iff_of_even (hm : 0 < m) (he : Even (m + 1)) {W : L2} :
    W ∈ hardyEvenL2 m ↔ ∃ u : ℕ → L2, (∀ j ∈ Finset.range ((m + 1) / 2),
      u j ∈ spatialGradeL2 m (2 * j)) ∧ W = ∑ j ∈ Finset.range ((m + 1) / 2), hardyAL2 m (u j) := by
  have h2 : 0 + 2 * ((m + 1) / 2) = m + 1 := by obtain ⟨k, hk⟩ := he; omega
  rw [mem_hardyRPQL2_iff_sum_hardyAL2 hm (Nat.zero_le _), Finset.range_eq_Ico]
  constructor
  · rintro ⟨u, hu, huq, rfl⟩
    obtain ⟨hS, hG, -⟩ := mem_plusL2.1 huq
    rw [h2] at hG
    have h0 := eq_zero_of_mem_spatialGradeL2_top (Submodule.mem_inf.2 ⟨hS, hG⟩)
    refine ⟨u, fun j hj => by simpa using hu j hj, ?_⟩
    rw [h0, map_zero, add_zero]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Function.update u ((m + 1) / 2) 0, fun j hj => ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by simp at hj; omega)]
      simpa using hu j hj
    · rw [Function.update_self]; exact Submodule.zero_mem _
    · rw [Function.update_self, map_zero, add_zero]
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (by simp at hj; omega)]

/-- **[BDDeS12, §6]**, `m + 1` odd: `H²_E(ℝᵐ) = ⊕_{j=0}^{m/2−1} 𝒜[L²(ℝᵐ; ℂ^{(2j)}_m)] +
𝒜̃[L²(ℝᵐ; ℂ^{(m)}_m)]`, `L₂⁺(ℝᵐ; ℂ^{(m)}_m) = L²(ℝᵐ; ℂ^{(m)}_m)`. -/
theorem mem_hardyEvenL2_iff_of_odd (hm : 0 < m) (ho : Odd (m + 1)) {W : L2} :
    W ∈ hardyEvenL2 m ↔ ∃ u : ℕ → L2, (∀ j ∈ Finset.range (m / 2),
      u j ∈ spatialGradeL2 m (2 * j)) ∧ u (m / 2) ∈ spatialGradeL2 m m ∧
      W = ∑ j ∈ Finset.range (m / 2), hardyAL2 m (u j) + hardyTildeAL2 m (u (m / 2)) := by
  have hq : (m + 1) / 2 = m / 2 := by obtain ⟨k, hk⟩ := ho; omega
  have h2 : 0 + 2 * (m / 2) = m := by obtain ⟨k, hk⟩ := ho; omega
  rw [mem_hardyRPQL2_iff_sum_hardyAL2 hm (Nat.zero_le _), hq, Finset.range_eq_Ico]
  constructor
  · rintro ⟨u, hu, huq, rfl⟩
    obtain ⟨hS, hG, -⟩ := mem_plusL2.1 huq
    rw [h2] at hG
    exact ⟨u, fun j hj => by simpa using hu j hj, Submodule.mem_inf.2 ⟨hS, hG⟩, rfl⟩
  · rintro ⟨u, hu, huq, rfl⟩
    refine ⟨u, fun j hj => by simpa using hu j hj, mem_plusL2.2 ⟨(Submodule.mem_inf.1 huq).1,
      by rw [h2]; exact (Submodule.mem_inf.1 huq).2, hilbertPlusL2_eq_zero_of_top huq⟩, rfl⟩

/-- **The boundary values of `H²_{(r,p,q)}(ℝ₊^{m+1})`**, all of [BDDeS12, Proposition 4]: the
components `u_{r+2j} = [Re W]_{r+2j}` and `v_{r+2j−1} = [Im W]_{r+2j−1}`, `H⁺[u_{r+2q}] = 0` (13),
`H⁻[v_{r+2p−1}] = 0` (14), the two decompositions of `W`, and (11), (12), (15), (16); `0 < r`,
`p ≤ q`. -/
theorem exists_hardyRPQL2_decomp {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q) {W : L2}
    (hW : W ∈ hardyRPQL2 m r p q) :
    ∃ u v : ℕ → L2,
      (∀ j ∈ Finset.Icc p q, u j ∈ spatialGradeL2 m (r + 2 * j) ∧
        v j ∈ spatialGradeL2 m (r + 2 * j - 1)) ∧
      hilbertPlusL2 m (u q) = 0 ∧ hilbertMinusL2 m (v p) = 0 ∧
      W = ∑ j ∈ Finset.Icc p q, u j + cliffordL2 m (conjGenZeroOp m)
        (∑ j ∈ Finset.Ico p q, hilbertL2 m (u j) + hilbertMinusL2 m (u q)) ∧
      W = (hilbertPlusL2 m (v p) + ∑ j ∈ Finset.Ioc p q, hilbertL2 m (v j)) +
        cliffordL2 m (conjGenZeroOp m) (∑ j ∈ Finset.Icc p q, v j) ∧
      hilbertMinusL2 m (u p) = v p ∧
      (∀ j ∈ Finset.Ico p q, hilbertPlusL2 m (u j) + hilbertMinusL2 m (u (j + 1)) = v (j + 1)) ∧
      (∀ j ∈ Finset.Ico p q, hilbertPlusL2 m (v j) + hilbertMinusL2 m (v (j + 1)) = u j) ∧
      hilbertPlusL2 m (v q) = u q :=
  ⟨rpqReComp m r W, rpqImComp m r W, fun j _ => ⟨rpqReComp_mem W j, rpqImComp_mem W j⟩,
    hilbertPlusL2_rpqReComp_top hpq hW, hilbertMinusL2_rpqImComp_bot hr hpq hW,
    eq_sum_rpqReComp hpq hW, eq_sum_rpqImComp hr hpq hW, hilbertMinusL2_rpqReComp_bot hr hpq hW,
    fun _ hj => hilbertL2_rpqReComp_mid hW hj, fun _ hj => hilbertL2_rpqImComp_mid hr hW hj,
    hilbertPlusL2_rpqImComp_top hr hpq hW⟩

end CliffordAnalysis
