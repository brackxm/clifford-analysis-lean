/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianComplexForms
public import ClassicalAnalysis.DiracWeyl.HermitianIntertwining

/-!
# Hermitean multi-vector functions and complex differential forms

[BDeSES08c], [BDeSS11]. The identification `eⱼ ↔ dxⱼ`, `e_{n+j} ↔ dyⱼ` of [BDS05] makes the
multi-vector functions and the differential forms on `ℝ^{2n}` one object: in a ring with the
relations `FormCalculus` of `∂ᵢ`, `xᵢ`, `dxⁱ ∧` and `∂_{xᵢ}⌋` (complex coefficients, `Algebra ℂ R`),
the outer product `eᵢ ∧` is `dxⁱ ∧` and the inner product `eᵢ •` is `dxⁱ • = −∂_{xᵢ}⌋`, so the
left Clifford multiplication by `eᵢ = eᵢ • + eᵢ ∧` is `Gᵢ = Wᵢ − Cᵢ` (`cliffordSystem`, a
`DiracWeylSystem` whose Dirac operator is `d + d*`). Read in it:

* the Witt dot and wedge operators `𝔣ⱼ ∧ = ½dz̄ⱼ ∧`, `𝔣ⱼ† ∧ = −½dzⱼ ∧`, `𝔣ⱼ • = ½dz̄ⱼ • = −∂_{zⱼ}⌋`,
  `𝔣ⱼ† • = −½dzⱼ • = ∂_{z̄ⱼ}⌋` (`fW`, `fdW`, `fC`, `fdC`; [BDeSS11, Table 2]), whose sums are the
  Witt basis of `cliffordSystem` (`cliffordSystem_witt`);
* the Hermitean Dirac dot and wedge operators `∂_z ∧ = ∑ 𝔣ⱼ† ∧ ∂_{zⱼ}`, `∂_z •`, `∂_z† ∧`, `∂_z† •`
  (`hWedge`, `hDot`, `hWedgeDagger`, `hDotDagger`), identified with `−½∂`, `−½∂̄*`, `½∂̄`, `½∂*`
  ([BDeSS11, Table 3]: `hWedge_eq_del`, …) and splitting `∂_z`, `∂_z†`; their isotropy and
  anticommutators come from the Kähler identities (`hWedge_mul_hWedge`, …,
  `hWedge_mul_hDotDagger_add`);
* the twisted derivatives `d|`, `d|*` (`dTw`, `dStarTw`), `∂̄ − ∂ = i d|`, `∂* − ∂̄* = i d|*` and
  the anticommutation of `d`, `d*` with `d|`, `d|*` ([BDeSS11, Properties 3.1, 3.4, 2.7]);
* the number operators `P = 2∑ 𝔣ⱼ† ∧ 𝔣ⱼ •`, `Q = 2∑ 𝔣ⱼ ∧ 𝔣ⱼ† •` (`numP`, `numQ`, `numP_add_numQ`:
  `P + Q = d⌋`), the bidegree `(p, q)` as their joint eigenspaces (`IsBidegree`), the shifts of
  the four operators ([BDeSS11, Property 2.3]), and the coincidence of `∂_X`-, `∂_{X|}`- and
  `h`-monogenicity of a `(p, q)`-function (`dirac_eq_zero_iff`, [BDeSS11, Proposition 2.8],
  [BDeSES08c, Proposition 1]), right monogenicity included through the main involution
  (`rightDirac`, `rightHDirac`);
* the fundamental form `Ω ∧ = ∑ dxⱼ ∧ dyⱼ ∧ = (−2i) ∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧` (`lefschetz`) and the contracted
  and inflated fermionic operators of [BDeSS11, Proposition 4.6] (`numP`, `numQ` again).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-- `[ab, x] = a{b, x} − {a, x}b`. -/
theorem mul_mul_sub_eq_anticomm {R : Type*} [Ring R] (a b x : R) :
    a * b * x - x * (a * b) = a * (b * x + x * b) - (a * x + x * a) * b := by
  noncomm_ring

namespace FormCalculus

/-! ## The left Clifford multiplication `eᵢ = eᵢ • + eᵢ ∧` -/

section Clifford

variable {R : Type*} [Ring R] {m : ℕ} (S : FormCalculus R m)

/-- **The multi-vector functions**: the left Clifford multiplication by `eᵢ` is
`eᵢ • + eᵢ ∧ = −∂_{xᵢ}⌋ + dxⁱ ∧`. -/
def cliffordSystem : DiracWeylSystem R m where
  toWeylSystem := S.toWeylSystem
  G i := S.W i - S.C i
  G_D i j := by rw [sub_mul, mul_sub, S.W_D, S.C_D]
  G_X i j := by rw [sub_mul, mul_sub, S.W_X, S.C_X]
  G_sq i := by
    have h := S.C_W i i
    simp only [↓reduceIte] at h
    rw [show (S.W i - S.C i) * (S.W i - S.C i) =
        S.W i * S.W i + S.C i * S.C i - (S.C i * S.W i + S.W i * S.C i) by noncomm_ring,
      S.W_sq, S.C_sq, h]
    abel
  G_anticomm i j hij := by
    have h1 := S.C_W i j
    have h2 := S.C_W j i
    simp only [hij, Ne.symm hij, ↓reduceIte] at h1 h2
    have e1 : S.W i * S.C j = -(S.C j * S.W i) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact h2
    have e2 : S.C i * S.W j = -(S.W j * S.C i) := by
      rw [eq_neg_iff_add_eq_zero]; exact h1
    rw [show (S.W i - S.C i) * (S.W j - S.C j) =
        S.W i * S.W j + S.C i * S.C j - S.W i * S.C j - S.C i * S.W j by noncomm_ring,
      S.W_anticomm i j hij, S.C_anticomm i j hij, e1, e2]
    noncomm_ring

private theorem cliffordSystem_G (i : Fin m) : S.cliffordSystem.G i = S.W i - S.C i := rfl

private theorem cliffordSystem_D (i : Fin m) : S.cliffordSystem.D i = S.D i := rfl

private theorem cliffordSystem_X (i : Fin m) : S.cliffordSystem.X i = S.X i := rfl

/-- **`∂_X = ∂_X ∧ + ∂_X • = d + d*`**. -/
theorem cliffordSystem_dirac : S.cliffordSystem.dirac = S.d + S.dStar := by
  rw [DiracWeylSystem.dirac, d, dStar, ← sub_eq_add_neg, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => sub_mul _ _ _

end Clifford

/-! ## The Witt dot and wedge operators -/

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (T : FormCalculus R (n + n))

/-- **`𝔣ⱼ ∧ = ½(eⱼ ∧ − i e_{n+j} ∧) = ½ dz̄ⱼ ∧`**. -/
def fW (j : Fin n) : R := (1 / 2 : ℂ) • T.dzcW j

/-- **`𝔣ⱼ† ∧ = −½(eⱼ ∧ + i e_{n+j} ∧) = −½ dzⱼ ∧`**. -/
def fdW (j : Fin n) : R := (-(1 / 2) : ℂ) • T.dzW j

/-- **`𝔣ⱼ • = ½(eⱼ • − i e_{n+j} •) = ½ dz̄ⱼ • = −∂_{zⱼ}⌋`**. -/
def fC (j : Fin n) : R := -T.czC j

/-- **`𝔣ⱼ† • = −½(eⱼ • + i e_{n+j} •) = −½ dzⱼ • = ∂_{z̄ⱼ}⌋`**. -/
def fdC (j : Fin n) : R := T.czcC j

theorem fW_eq (j : Fin n) :
    T.fW j = (1 / 2 : ℂ) • (T.W (Fin.castAdd n j) - Complex.I • T.W (Fin.natAdd n j)) := by
  rw [fW, dzcW_eq]

theorem fdW_eq (j : Fin n) :
    T.fdW j = -((1 / 2 : ℂ) • (T.W (Fin.castAdd n j) + Complex.I • T.W (Fin.natAdd n j))) := by
  rw [fdW, dzW_eq, neg_smul]

/-- `𝔣ⱼ • = ½(eⱼ • − i e_{n+j} •)` with `e • = −∂⌋`. -/
theorem fC_eq (j : Fin n) :
    T.fC j = (1 / 2 : ℂ) • (-T.C (Fin.castAdd n j) - Complex.I • -T.C (Fin.natAdd n j)) := by
  rw [fC, czC_eq]; module

/-- `𝔣ⱼ† • = −½(eⱼ • + i e_{n+j} •)` with `e • = −∂⌋`. -/
theorem fdC_eq (j : Fin n) :
    T.fdC j = -((1 / 2 : ℂ) • (-T.C (Fin.castAdd n j) + Complex.I • -T.C (Fin.natAdd n j))) := by
  rw [fdC, czcC_eq]; module

/-- `𝔣ⱼ • = ½ dz̄ⱼ •`, `dz̄ⱼ • = −2∂_{zⱼ}⌋`. -/
theorem fC_eq_czC (j : Fin n) : T.fC j = (1 / 2 : ℂ) • ((-2 : ℂ) • T.czC j) := by
  rw [fC, smul_smul]; norm_num

/-- `𝔣ⱼ† • = −½ dzⱼ •`, `dzⱼ • = −2∂_{z̄ⱼ}⌋`. -/
theorem fdC_eq_czcC (j : Fin n) : T.fdC j = (-(1 / 2) : ℂ) • ((-2 : ℂ) • T.czcC j) := by
  rw [fdC, smul_smul]; norm_num

/-- **`𝔣ⱼ = 𝔣ⱼ • + 𝔣ⱼ ∧`**: the Witt basis of the multi-vector functions. -/
theorem cliffordSystem_witt (j : Fin n) : T.cliffordSystem.witt j = T.fW j + T.fC j := by
  rw [DiracWeylSystem.witt_eq, cliffordSystem_G, cliffordSystem_G, fW_eq, fC_eq]; module

/-- **`𝔣ⱼ† = 𝔣ⱼ† • + 𝔣ⱼ† ∧`**. -/
theorem cliffordSystem_wittDagger (j : Fin n) :
    T.cliffordSystem.wittDagger j = T.fdW j + T.fdC j := by
  rw [DiracWeylSystem.wittDagger_eq, cliffordSystem_G, cliffordSystem_G, fdW_eq, fdC_eq]; module

theorem cliffordSystem_dz (j : Fin n) : T.cliffordSystem.dz j = T.Dz j := by
  rw [DiracWeylSystem.dz, Dz_eq]; rfl

theorem cliffordSystem_dzc (j : Fin n) : T.cliffordSystem.dzc j = T.Dzc j := by
  rw [DiracWeylSystem.dzc, Dzc_eq]; rfl

/-! ### The anticommutators of the Witt dot and wedge operators -/

private theorem dzW_anticomm (j k : Fin n) : T.dzW j * T.dzW k + T.dzW k * T.dzW j = 0 :=
  T.wedgeVec_anticomm _ _

private theorem dzcW_anticomm (j k : Fin n) : T.dzcW j * T.dzcW k + T.dzcW k * T.dzcW j = 0 :=
  T.wedgeVec_anticomm _ _

theorem dzW_dzcW_anticomm (j k : Fin n) : T.dzW j * T.dzcW k + T.dzcW k * T.dzW j = 0 :=
  T.wedgeVec_anticomm _ _

private theorem czC_anticomm (j k : Fin n) : T.czC j * T.czC k + T.czC k * T.czC j = 0 :=
  T.contractVec_anticomm _ _

private theorem czcC_anticomm (j k : Fin n) : T.czcC j * T.czcC k + T.czcC k * T.czcC j = 0 :=
  T.contractVec_anticomm _ _

theorem czC_czcC_anticomm (j k : Fin n) : T.czC j * T.czcC k + T.czcC k * T.czC j = 0 :=
  T.contractVec_anticomm _ _

/-- **`𝔣ⱼ • 𝔣ₖ† ∧ + 𝔣ₖ† ∧ 𝔣ⱼ • = ½δⱼₖ`**. -/
theorem fC_fdW (j k : Fin n) :
    T.fC j * T.fdW k + T.fdW k * T.fC j = (1 / 2 : ℂ) • (if j = k then 1 else 0) := by
  rw [fC, fdW, ← T.czC_dzW j k]
  simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, neg_smul, smul_add]
  module

/-- **`𝔣ⱼ† • 𝔣ₖ ∧ + 𝔣ₖ ∧ 𝔣ⱼ† • = ½δⱼₖ`**. -/
theorem fdC_fW (j k : Fin n) :
    T.fdC j * T.fW k + T.fW k * T.fdC j = (1 / 2 : ℂ) • (if j = k then 1 else 0) := by
  rw [fdC, fW, ← T.czcC_dzcW j k]
  simp only [smul_mul_assoc, mul_smul_comm, smul_add]

/-! ## The Hermitean Dirac dot and wedge operators -/

/-- **`∂_z ∧ = ∑ⱼ ∂_{zⱼ} 𝔣ⱼ† ∧`**. -/
def hWedge : R := ∑ j, T.fdW j * T.Dz j

/-- **`∂_z • = ∑ⱼ ∂_{zⱼ} 𝔣ⱼ† •`**. -/
def hDot : R := ∑ j, T.fdC j * T.Dz j

/-- **`∂_z† ∧ = ∑ⱼ ∂_{z̄ⱼ} 𝔣ⱼ ∧`**. -/
def hWedgeDagger : R := ∑ j, T.fW j * T.Dzc j

/-- **`∂_z† • = ∑ⱼ ∂_{z̄ⱼ} 𝔣ⱼ •`**. -/
def hDotDagger : R := ∑ j, T.fC j * T.Dzc j

/-- **`∂_z ∧ ↔ −½ ∂`** ([BDeSS11, Table 3]). -/
theorem hWedge_eq_del : T.hWedge = (-(1 / 2) : ℂ) • T.del := by
  simp only [hWedge, del, fdW, smul_mul_assoc, smul_sum]

/-- **`∂_z • ↔ −½ ∂̄*`**. -/
theorem hDot_eq_delBarStar : T.hDot = (-(1 / 2) : ℂ) • T.delBarStar := by
  simp only [hDot, delBarStar, fdC, smul_mul_assoc, smul_sum, smul_smul]
  norm_num

/-- **`∂_z† ∧ ↔ ½ ∂̄`**. -/
theorem hWedgeDagger_eq_delBar : T.hWedgeDagger = (1 / 2 : ℂ) • T.delBar := by
  simp only [hWedgeDagger, delBar, fW, smul_mul_assoc, smul_sum]

/-- **`∂_z† • ↔ ½ ∂*`**. -/
theorem hDotDagger_eq_delStar : T.hDotDagger = (1 / 2 : ℂ) • T.delStar := by
  simp only [hDotDagger, delStar, fC, smul_mul_assoc, smul_sum, smul_smul, neg_mul]
  norm_num

/-- **`∂_z ∧ + ∂_z • = ∂_z`**. -/
private theorem hWedge_add_hDot : T.hWedge + T.hDot = T.cliffordSystem.hDirac := by
  rw [DiracWeylSystem.hDirac, hWedge, hDot, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [cliffordSystem_wittDagger, cliffordSystem_dz, add_mul]

/-- **`∂_z† ∧ + ∂_z† • = ∂_z†`**. -/
private theorem hWedgeDagger_add_hDotDagger :
    T.hWedgeDagger + T.hDotDagger = T.cliffordSystem.hDiracDagger := by
  rw [DiracWeylSystem.hDiracDagger, hWedgeDagger, hDotDagger, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [cliffordSystem_witt, cliffordSystem_dzc, add_mul]

/-! ### Isotropy, anticommutators and the Laplacian ([BDeSS11, Properties 2.4–2.6]) -/

private theorem smul_anticomm (a b : ℂ) (x y : R) :
    a • x * (b • y) + b • y * (a • x) = (a * b) • (x * y + y * x) := by
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, smul_add, mul_comm b a]

theorem hWedge_mul_hWedge : T.hWedge * T.hWedge = 0 := by
  rw [hWedge_eq_del, smul_mul_assoc, mul_smul_comm, T.del_mul_del, smul_zero, smul_zero]

theorem hDot_mul_hDot : T.hDot * T.hDot = 0 := by
  rw [hDot_eq_delBarStar, smul_mul_assoc, mul_smul_comm, T.delBarStar_mul_delBarStar, smul_zero,
    smul_zero]

theorem hWedgeDagger_mul_hWedgeDagger : T.hWedgeDagger * T.hWedgeDagger = 0 := by
  rw [hWedgeDagger_eq_delBar, smul_mul_assoc, mul_smul_comm, T.delBar_mul_delBar, smul_zero,
    smul_zero]

theorem hDotDagger_mul_hDotDagger : T.hDotDagger * T.hDotDagger = 0 := by
  rw [hDotDagger_eq_delStar, smul_mul_assoc, mul_smul_comm, T.delStar_mul_delStar, smul_zero,
    smul_zero]

theorem hWedge_mul_hDot_add : T.hWedge * T.hDot + T.hDot * T.hWedge = 0 := by
  rw [hWedge_eq_del, hDot_eq_delBarStar, smul_anticomm, T.del_mul_delBarStar_add, smul_zero]

theorem hWedgeDagger_mul_hDotDagger_add :
    T.hWedgeDagger * T.hDotDagger + T.hDotDagger * T.hWedgeDagger = 0 := by
  rw [hWedgeDagger_eq_delBar, hDotDagger_eq_delStar, smul_anticomm, add_comm,
    T.delStar_mul_delBar_add, smul_zero]

theorem hWedge_mul_hWedgeDagger_add :
    T.hWedge * T.hWedgeDagger + T.hWedgeDagger * T.hWedge = 0 := by
  rw [hWedge_eq_del, hWedgeDagger_eq_delBar, smul_anticomm, T.del_mul_delBar_add, smul_zero]

theorem hDot_mul_hDotDagger_add : T.hDot * T.hDotDagger + T.hDotDagger * T.hDot = 0 := by
  rw [hDot_eq_delBarStar, hDotDagger_eq_delStar, smul_anticomm, add_comm,
    T.delStar_mul_delBarStar_add, smul_zero]

/-- **`(∂_z ∧)(∂_z† •) + (∂_z† •)(∂_z ∧) = ⅛Δ`**. -/
theorem hWedge_mul_hDotDagger_add :
    T.hWedge * T.hDotDagger + T.hDotDagger * T.hWedge = (1 / 8 : ℂ) • T.laplacian := by
  rw [hWedge_eq_del, hDotDagger_eq_delStar, smul_anticomm, T.del_mul_delStar_add, smul_smul]
  norm_num

/-- **`(∂_z† ∧)(∂_z •) + (∂_z •)(∂_z† ∧) = ⅛Δ`**. -/
theorem hWedgeDagger_mul_hDot_add :
    T.hWedgeDagger * T.hDot + T.hDot * T.hWedgeDagger = (1 / 8 : ℂ) • T.laplacian := by
  rw [hWedgeDagger_eq_delBar, hDot_eq_delBarStar, smul_anticomm, T.delBar_mul_delBarStar_add,
    smul_smul]
  norm_num

/-! ## The twisted derivatives -/

/-- **The twisted exterior derivative `d| = ∑ⱼ (dxⱼ ∧ ∂_{yⱼ} − dyⱼ ∧ ∂_{xⱼ})`**. -/
def dTw : R :=
  ∑ j, (T.W (Fin.castAdd n j) * T.D (Fin.natAdd n j) - T.W (Fin.natAdd n j) * T.D (Fin.castAdd n j))

/-- **The twisted co-derivative `d|* = ∑ⱼ (dxⱼ • ∂_{yⱼ} − dyⱼ • ∂_{xⱼ})`**, `dx • = −∂_x⌋`. -/
def dStarTw : R :=
  -∑ j, (T.C (Fin.castAdd n j) * T.D (Fin.natAdd n j) - T.C (Fin.natAdd n j) * T.D (Fin.castAdd n j))

omit [Algebra ℂ R] in
/-- **`∂_{X|} = d| + d|*`**. -/
theorem cliffordSystem_twistedDirac : T.cliffordSystem.twistedDirac = T.dTw + T.dStarTw := by
  rw [DiracWeylSystem.twistedDirac, dTw, dStarTw, ← sub_eq_add_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [cliffordSystem_G, cliffordSystem_G, cliffordSystem_D, cliffordSystem_D]
  noncomm_ring

/-- **`∂̄ − ∂ = i d|`** ([BDeSS11, Property 3.4 (i)]). -/
theorem delBar_sub_del : T.delBar - T.del = Complex.I • T.dTw := by
  rw [delBar, del, dTw, ← sum_sub_distrib, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dzW_eq, dzcW_eq, Dz_eq, Dzc_eq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul]
  herm_scalars

/-- **`∂* − ∂̄* = i d|*`** ([BDeSS11, Property 3.4 (ii)]). -/
theorem delStar_sub_delBarStar : T.delStar - T.delBarStar = Complex.I • T.dStarTw := by
  rw [delStar, delBarStar, dStarTw, ← sum_sub_distrib, smul_neg, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [czC_eq, czcC_eq, Dz_eq, Dzc_eq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul, neg_sub]
  herm_scalars

private theorem I_smul_injective {x y : R} (h : Complex.I • x = Complex.I • y) : x = y := by
  have := congrArg (fun z => (-Complex.I) • z) h
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using this

/-- **`d d| + d| d = 0`** ([BDeSS11, Property 3.1 (i)]). -/
theorem d_mul_dTw_add : T.d * T.dTw + T.dTw * T.d = 0 := by
  refine I_smul_injective ?_
  rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← delBar_sub_del, ← T.del_add_delBar, smul_zero]
  rw [show (T.del + T.delBar) * (T.delBar - T.del) + (T.delBar - T.del) * (T.del + T.delBar) =
      (2 : ℂ) • (T.delBar * T.delBar) - (2 : ℂ) • (T.del * T.del) by
    simp only [two_smul]; noncomm_ring, T.del_mul_del, T.delBar_mul_delBar, smul_zero, sub_zero]

/-- **`d* d|* + d|* d* = 0`** ([BDeSS11, Property 3.1 (i)]). -/
theorem dStar_mul_dStarTw_add : T.dStar * T.dStarTw + T.dStarTw * T.dStar = 0 := by
  refine I_smul_injective ?_
  rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← delStar_sub_delBarStar,
    ← T.delStar_add_delBarStar, smul_zero]
  rw [show (T.delStar + T.delBarStar) * (T.delStar - T.delBarStar) +
      (T.delStar - T.delBarStar) * (T.delStar + T.delBarStar) =
      (2 : ℂ) • (T.delStar * T.delStar) - (2 : ℂ) • (T.delBarStar * T.delBarStar) by
    simp only [two_smul]; noncomm_ring, T.delStar_mul_delStar, T.delBarStar_mul_delBarStar,
    smul_zero, sub_zero]

/-- **`d d|* + d|* d = 0`** ([BDeSS11, Property 3.1 (ii)]). -/
theorem d_mul_dStarTw_add : T.d * T.dStarTw + T.dStarTw * T.d = 0 := by
  refine I_smul_injective ?_
  rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← delStar_sub_delBarStar, ← T.del_add_delBar,
    smul_zero]
  have h1 := T.del_mul_delStar_add
  have h2 := T.del_mul_delBarStar_add
  have h3 := T.delStar_mul_delBar_add
  have h4 := T.delBar_mul_delBarStar_add
  rw [show (T.del + T.delBar) * (T.delStar - T.delBarStar) +
      (T.delStar - T.delBarStar) * (T.del + T.delBar) =
      (T.del * T.delStar + T.delStar * T.del) - (T.del * T.delBarStar + T.delBarStar * T.del) +
        (T.delStar * T.delBar + T.delBar * T.delStar) -
        (T.delBar * T.delBarStar + T.delBarStar * T.delBar) by noncomm_ring, h1, h2, h3, h4]
  abel

/-- **`d* d| + d| d* = 0`** ([BDeSS11, Property 3.1 (ii)]). -/
theorem dStar_mul_dTw_add : T.dStar * T.dTw + T.dTw * T.dStar = 0 := by
  refine I_smul_injective ?_
  rw [smul_add, ← mul_smul_comm, ← smul_mul_assoc, ← delBar_sub_del, ← T.delStar_add_delBarStar,
    smul_zero]
  have h1 := T.del_mul_delStar_add
  have h2 := T.del_mul_delBarStar_add
  have h3 := T.delStar_mul_delBar_add
  have h4 := T.delBar_mul_delBarStar_add
  rw [show (T.delStar + T.delBarStar) * (T.delBar - T.del) +
      (T.delBar - T.del) * (T.delStar + T.delBarStar) =
      (T.delStar * T.delBar + T.delBar * T.delStar) - (T.del * T.delStar + T.delStar * T.del) +
        (T.delBar * T.delBarStar + T.delBarStar * T.delBar) -
        (T.del * T.delBarStar + T.delBarStar * T.del) by noncomm_ring, h1, h2, h3, h4]
  abel

/-- **`(∂_z† ∧) − (∂_z ∧) = ½ ∂_X ∧`, `(∂_z† •) − (∂_z •) = ½ ∂_X •`** ([BDeSS11, Property 2.7 (i)]). -/
theorem hWedgeDagger_sub_hWedge :
    T.hWedgeDagger - T.hWedge = (1 / 2 : ℂ) • T.d ∧
      T.hDotDagger - T.hDot = (1 / 2 : ℂ) • T.dStar := by
  refine ⟨?_, ?_⟩
  · rw [hWedgeDagger_eq_delBar, hWedge_eq_del, ← T.del_add_delBar]; module
  · rw [hDotDagger_eq_delStar, hDot_eq_delBarStar, ← T.delStar_add_delBarStar]; module

/-- **`(∂_z† ∧) + (∂_z ∧) = (i/2) ∂_{X|} ∧`, `(∂_z† •) + (∂_z •) = (i/2) ∂_{X|} •`**
([BDeSS11, Property 2.7 (ii)]). -/
theorem hWedgeDagger_add_hWedge :
    T.hWedgeDagger + T.hWedge = (Complex.I / 2) • T.dTw ∧
      T.hDotDagger + T.hDot = (Complex.I / 2) • T.dStarTw := by
  refine ⟨?_, ?_⟩
  · rw [hWedgeDagger_eq_delBar, hWedge_eq_del, show (Complex.I / 2 : ℂ) • T.dTw =
      (1 / 2 : ℂ) • (Complex.I • T.dTw) by rw [smul_smul]; congr 1; ring, ← delBar_sub_del]
    module
  · rw [hDotDagger_eq_delStar, hDot_eq_delBarStar, show (Complex.I / 2 : ℂ) • T.dStarTw =
      (1 / 2 : ℂ) • (Complex.I • T.dStarTw) by rw [smul_smul]; congr 1; ring,
      ← delStar_sub_delBarStar]
    module

/-! ## The number operators and the bidegree -/

/-- **`P = 2∑ 𝔣ⱼ† ∧ 𝔣ⱼ • = ∑ dzⱼ ∧ ∂_{zⱼ}⌋`**, counting the `𝔣†`'s (the `dz`'s). -/
def numP : R := ∑ j, T.dzW j * T.czC j

/-- **`Q = 2∑ 𝔣ⱼ ∧ 𝔣ⱼ† • = ∑ dz̄ⱼ ∧ ∂_{z̄ⱼ}⌋`**, counting the `𝔣`'s (the `dz̄`'s). -/
def numQ : R := ∑ j, T.dzcW j * T.czcC j

theorem numP_eq_fdW_fC : T.numP = (2 : ℂ) • ∑ j, T.fdW j * T.fC j := by
  rw [numP, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fdW, fC, smul_mul_assoc, mul_neg]
  module

theorem numQ_eq_fW_fdC : T.numQ = (2 : ℂ) • ∑ j, T.fW j * T.fdC j := by
  rw [numQ, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fW, fdC, smul_mul_assoc]
  module

/-- **`d⌋ = P + Q`**: the degree is the sum of the bidegree. -/
theorem numP_add_numQ : T.numP + T.numQ = T.degreeOp := by
  rw [numP, numQ, degreeOp, ← sum_add_distrib, Fin.sum_univ_add, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [dzW_eq, dzcW_eq, czC_eq, czcC_eq]
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_sub, smul_smul]
  herm_scalars

omit [Algebra ℂ R] in
/-- A commutator of `∑ aⱼbⱼ` with `x` from the anticommutators of `aⱼ`, `bⱼ` with `x`. -/
private theorem sum_mul_comm_of_anticomm (a b : Fin n → R) (x : R) (c d : Fin n → R)
    (hb : ∀ j, b j * x + x * b j = c j) (ha : ∀ j, a j * x + x * a j = d j) :
    (∑ j, a j * b j) * x = x * (∑ j, a j * b j) + ∑ j, (a j * c j - d j * b j) := by
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← hb, ← ha]; noncomm_ring

/-- `P dzₖ = dzₖ (P + 1)`. -/
private theorem numP_mul_dzW (k : Fin n) : T.numP * T.dzW k = T.dzW k * T.numP + T.dzW k := by
  rw [numP, sum_mul_comm_of_anticomm _ _ _ (fun j => if j = k then 1 else 0) (fun _ => 0)
    (fun j => T.czC_dzW j k) (fun j => T.dzW_anticomm j k)]
  simp

/-- `P ∂_{zₖ}⌋ = ∂_{zₖ}⌋ (P − 1)`. -/
private theorem numP_mul_czC (k : Fin n) : T.numP * T.czC k = T.czC k * T.numP - T.czC k := by
  rw [numP, sum_mul_comm_of_anticomm _ _ _ (fun _ => 0) (fun j => if k = j then 1 else 0)
    (fun j => T.czC_anticomm j k) (fun j => by rw [add_comm]; exact T.czC_dzW k j)]
  simp [sub_eq_add_neg]

private theorem numP_mul_dzcW (k : Fin n) : T.numP * T.dzcW k = T.dzcW k * T.numP := by
  rw [numP, sum_mul_comm_of_anticomm _ _ _ (fun _ => 0) (fun _ => 0)
    (fun j => T.czC_dzcW j k) (fun j => T.dzW_dzcW_anticomm j k)]
  simp

private theorem numP_mul_czcC (k : Fin n) : T.numP * T.czcC k = T.czcC k * T.numP := by
  rw [numP, sum_mul_comm_of_anticomm _ _ _ (fun _ => 0) (fun _ => 0)
    (fun j => T.czC_czcC_anticomm j k) (fun j => by rw [add_comm]; exact T.czcC_dzW k j)]
  simp

private theorem numQ_mul_dzcW (k : Fin n) : T.numQ * T.dzcW k = T.dzcW k * T.numQ + T.dzcW k := by
  rw [numQ, sum_mul_comm_of_anticomm _ _ _ (fun j => if j = k then 1 else 0) (fun _ => 0)
    (fun j => T.czcC_dzcW j k) (fun j => T.dzcW_anticomm j k)]
  simp

private theorem numQ_mul_czcC (k : Fin n) : T.numQ * T.czcC k = T.czcC k * T.numQ - T.czcC k := by
  rw [numQ, sum_mul_comm_of_anticomm _ _ _ (fun _ => 0) (fun j => if k = j then 1 else 0)
    (fun j => T.czcC_anticomm j k) (fun j => by rw [add_comm]; exact T.czcC_dzcW k j)]
  simp [sub_eq_add_neg]

private theorem numQ_mul_dzW (k : Fin n) : T.numQ * T.dzW k = T.dzW k * T.numQ := by
  rw [numQ, sum_mul_comm_of_anticomm _ _ _ (fun _ => 0) (fun _ => 0)
    (fun j => T.czcC_dzW j k) (fun j => by rw [add_comm]; exact T.dzW_dzcW_anticomm k j)]
  simp

private theorem numQ_mul_czC (k : Fin n) : T.numQ * T.czC k = T.czC k * T.numQ := by
  rw [numQ, sum_mul_comm_of_anticomm _ _ _ (fun _ => 0) (fun _ => 0)
    (fun j => by rw [add_comm]; exact T.czC_czcC_anticomm k j)
    (fun j => by rw [add_comm]; exact T.czC_dzcW k j)]
  simp

private theorem wedgeVec_commute_D (u : Fin (n + n) → ℂ) (i : Fin (n + n)) :
    T.wedgeVec u * T.D i = T.D i * T.wedgeVec u := by
  simp only [wedgeVec, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, T.W_D]

private theorem contractVec_commute_D (u : Fin (n + n) → ℂ) (i : Fin (n + n)) :
    T.contractVec u * T.D i = T.D i * T.contractVec u := by
  simp only [contractVec, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, T.C_D]

private theorem numP_commute_derivVec (u : Fin (n + n) → ℂ) :
    T.numP * T.derivVec u = T.derivVec u * T.numP := by
  simp only [numP, sum_mul, mul_sum, mul_assoc]
  refine sum_congr rfl fun j _ => ?_
  rw [czC, T.contractVec_commute_derivVec, ← mul_assoc, dzW, T.wedgeVec_commute_derivVec,
    mul_assoc]

private theorem numQ_commute_derivVec (u : Fin (n + n) → ℂ) :
    T.numQ * T.derivVec u = T.derivVec u * T.numQ := by
  simp only [numQ, sum_mul, mul_sum, mul_assoc]
  refine sum_congr rfl fun j _ => ?_
  rw [czcC, T.contractVec_commute_derivVec, ← mul_assoc, dzcW, T.wedgeVec_commute_derivVec,
    mul_assoc]

/-- A shift of `N` by `s` on each `aⱼ`, `N` commuting with each `bⱼ`, is a shift by `s` on
`∑ c • aⱼ bⱼ`. -/
private theorem sum_shift (N : R) (a b : Fin n → R) (c : ℂ) (s : R) (hs : ∀ x : R, s * x = x * s)
    (ha : ∀ j, N * a j = a j * N + s * a j) (hb : ∀ j, N * b j = b j * N) :
    N * ∑ j, c • a j * b j = (∑ j, c • a j * b j) * N + s * ∑ j, c • a j * b j := by
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add]
  congr 1
  rw [← mul_assoc, ha, add_mul, mul_assoc, hb, mul_assoc, mul_assoc, hs (a j * b j), mul_assoc]

/-- `P ∂_z ∧ = ∂_z ∧ (P + 1)`. -/
theorem numP_mul_hWedge : T.numP * T.hWedge = T.hWedge * T.numP + T.hWedge := by
  have := sum_shift T.numP T.dzW T.Dz (-(1 / 2)) 1 (fun x => by simp)
    (fun j => by rw [numP_mul_dzW, one_mul]) (fun j => T.numP_commute_derivVec _)
  simpa [hWedge, fdW, one_mul] using this

private theorem numQ_mul_hWedge : T.numQ * T.hWedge = T.hWedge * T.numQ := by
  have := sum_shift T.numQ T.dzW T.Dz (-(1 / 2)) 0 (fun x => by simp)
    (fun j => by rw [numQ_mul_dzW, zero_mul, add_zero]) (fun j => T.numQ_commute_derivVec _)
  simpa [hWedge, fdW] using this

private theorem numP_mul_hDot : T.numP * T.hDot = T.hDot * T.numP := by
  have := sum_shift T.numP T.czcC T.Dz 1 0 (fun x => by simp)
    (fun j => by rw [numP_mul_czcC, zero_mul, add_zero]) (fun j => T.numP_commute_derivVec _)
  simpa [hDot, fdC] using this

/-- `Q ∂_z • = ∂_z • (Q − 1)`. -/
private theorem numQ_mul_hDot : T.numQ * T.hDot = T.hDot * T.numQ - T.hDot := by
  have := sum_shift T.numQ T.czcC T.Dz 1 (-1) (fun x => by simp)
    (fun j => by rw [numQ_mul_czcC, neg_one_mul, sub_eq_add_neg])
    (fun j => T.numQ_commute_derivVec _)
  simpa [hDot, fdC, sub_eq_add_neg] using this

private theorem numP_mul_hWedgeDagger : T.numP * T.hWedgeDagger = T.hWedgeDagger * T.numP := by
  have := sum_shift T.numP T.dzcW T.Dzc (1 / 2) 0 (fun x => by simp)
    (fun j => by rw [numP_mul_dzcW, zero_mul, add_zero]) (fun j => T.numP_commute_derivVec _)
  simpa [hWedgeDagger, fW] using this

/-- `Q ∂_z† ∧ = ∂_z† ∧ (Q + 1)`. -/
private theorem numQ_mul_hWedgeDagger :
    T.numQ * T.hWedgeDagger = T.hWedgeDagger * T.numQ + T.hWedgeDagger := by
  have := sum_shift T.numQ T.dzcW T.Dzc (1 / 2) 1 (fun x => by simp)
    (fun j => by rw [numQ_mul_dzcW, one_mul]) (fun j => T.numQ_commute_derivVec _)
  simpa [hWedgeDagger, fW] using this

/-- `P ∂_z† • = ∂_z† • (P − 1)`. -/
private theorem numP_mul_hDotDagger : T.numP * T.hDotDagger = T.hDotDagger * T.numP - T.hDotDagger := by
  have := sum_shift T.numP T.czC T.Dzc (-1) (-1) (fun x => by simp)
    (fun j => by rw [numP_mul_czC, neg_one_mul, sub_eq_add_neg])
    (fun j => T.numP_commute_derivVec _)
  simpa [hDotDagger, fC, sub_eq_add_neg] using this

private theorem numQ_mul_hDotDagger : T.numQ * T.hDotDagger = T.hDotDagger * T.numQ := by
  have := sum_shift T.numQ T.czC T.Dzc (-1) 0 (fun x => by simp)
    (fun j => by rw [numQ_mul_czC, zero_mul, add_zero]) (fun j => T.numQ_commute_derivVec _)
  simpa [hDotDagger, fC] using this


/-! ## Right monogenicity

The right multiplication by `eᵢ` on an `r`-vector is `(−1)ʳ(eᵢ ∧ − eᵢ •)`, i.e.
`(dxⁱ ∧ + ∂_{xᵢ}⌋) ∘ γ` for the main involution `γ`; so `F ∂_X = ∑ (dxⁱ ∧ + ∂_{xᵢ}⌋) γ ∂ᵢ F`,
`F ∂_z = ∑ (𝔣ⱼ† ∧ − 𝔣ⱼ† •) γ ∂_{zⱼ} F` and `F ∂_z† = ∑ (𝔣ⱼ ∧ − 𝔣ⱼ •) γ ∂_{z̄ⱼ} F`. -/

/-- **`F ∂_X`**, `γ` the main involution. -/
def rightDirac (γ : R) : R := ∑ i, (T.W i + T.C i) * γ * T.D i

/-- **`F ∂_z = ∑ ∂_{zⱼ}F 𝔣ⱼ†`**. -/
def rightHDirac (γ : R) : R := ∑ j, (T.fdW j - T.fdC j) * γ * T.Dz j

/-- **`F ∂_z† = ∑ ∂_{z̄ⱼ}F 𝔣ⱼ`**. -/
def rightHDiracDagger (γ : R) : R := ∑ j, (T.fW j - T.fC j) * γ * T.Dzc j

omit [Algebra ℂ R] in
theorem rightDirac_eq {γ : R} (hγ : ∀ i, γ * T.D i = T.D i * γ) :
    T.rightDirac γ = (T.d - T.dStar) * γ := by
  rw [rightDirac, d, dStar, sub_neg_eq_add, add_mul, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc, hγ, mul_assoc, mul_assoc, ← add_mul]

private theorem derivVec_commute_of {γ : R} (hγ : ∀ i, γ * T.D i = T.D i * γ) (u : Fin (n + n) → ℂ) :
    γ * T.derivVec u = T.derivVec u * γ := by
  simp only [derivVec, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, hγ]

theorem rightHDirac_eq {γ : R} (hγ : ∀ i, γ * T.D i = T.D i * γ) :
    T.rightHDirac γ = (T.hWedge - T.hDot) * γ := by
  rw [rightHDirac, hWedge, hDot, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Dz, T.derivVec_commute_of hγ, ← Dz, ← mul_assoc, sub_mul, sub_mul]

theorem rightHDiracDagger_eq {γ : R} (hγ : ∀ i, γ * T.D i = T.D i * γ) :
    T.rightHDiracDagger γ = (T.hWedgeDagger - T.hDotDagger) * γ := by
  rw [rightHDiracDagger, hWedgeDagger, hDotDagger, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc, Dzc, T.derivVec_commute_of hγ, ← Dzc, ← mul_assoc, sub_mul, sub_mul]

/-! ## The fundamental form -/

/-- **The fundamental form `Ω ∧ = ∑ⱼ dxⱼ ∧ dyⱼ ∧ = ∑ⱼ eⱼ ∧ e_{n+j} ∧`**, the operator `L`. -/
def lefschetz : R := ∑ j, T.W (Fin.castAdd n j) * T.W (Fin.natAdd n j)

/-- **`Ω = (i/2) ∑ dzⱼ ∧ dz̄ⱼ`**. -/
theorem lefschetz_eq_dz : T.lefschetz = (Complex.I / 2) • ∑ j, T.dzW j * T.dzcW j := by
  rw [lefschetz, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [dzW_eq, dzcW_eq]
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, T.W_sq,
    T.W_anticomm (Fin.natAdd n j) (Fin.castAdd n j) (CliffordGens.natAdd_ne_castAdd j j),
    smul_zero, smul_add, smul_sub, smul_neg, smul_smul]
  herm_scalars

/-- **`Ω ∧ = (2/i) ∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧ = −2i ∑ 𝔣ⱼ† ∧ 𝔣ⱼ ∧`**. -/
theorem lefschetz_eq_witt : T.lefschetz = (-2 * Complex.I) • ∑ j, T.fdW j * T.fW j := by
  rw [lefschetz_eq_dz, smul_sum, smul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [fdW, fW, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem wedgeVec_commute_X (u : Fin (n + n) → ℂ) (i : Fin (n + n)) :
    T.wedgeVec u * T.X i = T.X i * T.wedgeVec u := by
  simp only [wedgeVec, sum_mul, mul_sum, smul_mul_assoc, mul_smul_comm, T.W_X]

private theorem wedgeVec_commute_zCoord (u : Fin (n + n) → ℂ) (k : Fin n) :
    T.wedgeVec u * T.cliffordSystem.zCoord k = T.cliffordSystem.zCoord k * T.wedgeVec u := by
  rw [DiracWeylSystem.zCoord, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    cliffordSystem_X, cliffordSystem_X, T.wedgeVec_commute_X, T.wedgeVec_commute_X]

private theorem wedgeVec_commute_zcCoord (u : Fin (n + n) → ℂ) (k : Fin n) :
    T.wedgeVec u * T.cliffordSystem.zcCoord k = T.cliffordSystem.zcCoord k * T.wedgeVec u := by
  rw [DiracWeylSystem.zcCoord, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    cliffordSystem_X, cliffordSystem_X, T.wedgeVec_commute_X, T.wedgeVec_commute_X]

private theorem wedgeVec_commute_hNormSq (u : Fin (n + n) → ℂ) :
    T.wedgeVec u * T.cliffordSystem.hNormSq = T.cliffordSystem.hNormSq * T.wedgeVec u := by
  simp only [DiracWeylSystem.hNormSq, mul_sum, sum_mul, ← mul_assoc, T.wedgeVec_commute_zCoord]
  simp only [mul_assoc, T.wedgeVec_commute_zcCoord]

/-- `∂_z† ∧ |z|² = |z|² ∂_z† ∧ + ∑ₖ 𝔣ₖ ∧ zₖ`. -/
private theorem hWedgeDagger_mul_hNormSq :
    T.hWedgeDagger * T.cliffordSystem.hNormSq =
      T.cliffordSystem.hNormSq * T.hWedgeDagger + ∑ k, T.fW k * T.cliffordSystem.zCoord k := by
  rw [hWedgeDagger, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc, ← cliffordSystem_dzc, DiracWeylSystem.dzc_mul_hNormSq, mul_add, ← mul_assoc,
    fW, dzcW, smul_mul_assoc, T.wedgeVec_commute_hNormSq, ← mul_smul_comm, mul_assoc]

private theorem Dz_mul_fW (j k : Fin n) : T.Dz j * T.fW k = T.fW k * T.Dz j := by
  rw [fW, dzcW, Dz, mul_smul_comm, smul_mul_assoc, T.wedgeVec_commute_derivVec]

private theorem Dz_mul_fW_zCoord (j k : Fin n) :
    T.Dz j * (T.fW k * T.cliffordSystem.zCoord k) =
      T.fW k * T.cliffordSystem.zCoord k * T.Dz j + if j = k then T.fW k else 0 := by
  rw [← mul_assoc, Dz_mul_fW, mul_assoc, ← cliffordSystem_dz, DiracWeylSystem.dz_mul_zCoord,
    mul_add, ← mul_assoc]
  split_ifs <;> simp

section Vacuum

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

private theorem derivVec_apply_of {ψ : M} (hψ : ∀ i, T.D i ψ = 0) (u : Fin (n + n) → ℂ) :
    T.derivVec u ψ = 0 := by
  simp [derivVec, hψ]

/-- **`Ω ∧ = (i/2)(−2∂_z ∧)(2∂_z† ∧)|z|²`** on a constant `ψ` (`∂ᵢψ = 0`): the fundamental form
of the flat Kähler metric from the potential `|z|²`. -/
theorem lefschetz_apply_eq {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    T.lefschetz ψ = ((Complex.I / 2) • (((-2 : ℂ) • T.hWedge) * ((2 : ℂ) • T.hWedgeDagger) *
      T.cliffordSystem.hNormSq)) ψ := by
  have hz : ∀ j, T.Dz j ψ = 0 := fun j => T.derivVec_apply_of hψ _
  have hzc : ∀ j, T.Dzc j ψ = 0 := fun j => T.derivVec_apply_of hψ _
  have h1 : T.hWedgeDagger ψ = 0 := by simp [hWedgeDagger, LinearMap.sum_apply, hzc]
  have h2 : ∀ k, (T.hWedge * (T.fW k * T.cliffordSystem.zCoord k)) ψ = (T.fdW k * T.fW k) ψ := by
    intro k
    rw [hWedge, sum_mul]
    simp only [mul_assoc, T.Dz_mul_fW_zCoord, mul_add, LinearMap.sum_apply, LinearMap.add_apply,
      mul_apply_eq_comp, hz, map_zero, zero_add, mul_ite, mul_zero]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_assoc,
    hWedgeDagger_mul_hNormSq, mul_add, mul_sum]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, h2]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, map_zero, map_zero, zero_add, lefschetz_eq_witt,
    LinearMap.smul_apply, LinearMap.sum_apply, smul_smul, smul_smul]
  congr 1
  field_simp

/-- The fundamental form on a scalar (`∂_{xᵢ}⌋ψ = 0`): `∂_{y_{j₀}}⌋ ∂_{x_{j₀}}⌋ Ω ψ = ψ`. -/
theorem C_C_lefschetz_apply {ψ : M} (hψ : ∀ i, T.C i ψ = 0) (j₀ : Fin n) :
    T.C (Fin.natAdd n j₀) (T.C (Fin.castAdd n j₀) (T.lefschetz ψ)) = ψ := by
  have hCW : ∀ i k, T.C i * T.W k = (if i = k then 1 else 0) - T.W k * T.C i := fun i k => by
    rw [← T.C_W i k]; abel
  have key : ∀ j, (T.C (Fin.castAdd n j₀) * (T.W (Fin.castAdd n j) * T.W (Fin.natAdd n j))) ψ =
      if j = j₀ then T.W (Fin.natAdd n j₀) ψ else 0 := by
    intro j
    rw [← mul_assoc, hCW, sub_mul, mul_assoc, hCW, mul_sub]
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, hψ, map_zero, sub_zero,
      CliffordGens.castAdd_eq_castAdd_iff, CliffordGens.castAdd_ne_natAdd, ite_false,
      mul_zero, LinearMap.zero_apply]
    by_cases h : j = j₀
    · subst h; simp
    · simp [h, Ne.symm h]
  have h1 : T.C (Fin.castAdd n j₀) (T.lefschetz ψ) = T.W (Fin.natAdd n j₀) ψ := by
    have := congrArg (fun L : Module.End ℂ M => L ψ) (mul_sum univ
      (fun j => T.W (Fin.castAdd n j) * T.W (Fin.natAdd n j)) (T.C (Fin.castAdd n j₀)))
    simp only [LinearMap.sum_apply, key, sum_ite_eq', mem_univ, ite_true] at this
    simpa [lefschetz] using this
  rw [h1, ← mul_apply_eq_comp, hCW]
  simp [hψ]

/-- **The flat Kähler potential**: with `U = ½|z|²`, `(i/2)∂∂̄U ψ = ½ Ω ψ` on a constant `ψ`. -/
theorem del_delBar_halfNormSq_apply {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    ((Complex.I / 2) • (T.del * T.delBar * ((1 / 2 : ℂ) • T.cliffordSystem.hNormSq))) ψ =
      (1 / 2 : ℂ) • T.lefschetz ψ := by
  rw [T.lefschetz_apply_eq hψ]
  have e1 : T.del = (-2 : ℂ) • T.hWedge := by rw [hWedge_eq_del, smul_smul]; norm_num
  have e2 : T.delBar = (2 : ℂ) • T.hWedgeDagger := by rw [hWedgeDagger_eq_delBar, smul_smul]; norm_num
  rw [e1, e2, mul_smul_comm, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    smul_comm]

/-- **`Ω = (i/2)∂∂̄|z|²`** on a constant `ψ`: the flat Kähler potential is `|z|²`. -/
theorem del_delBar_normSq_apply {ψ : M} (hψ : ∀ i, T.D i ψ = 0) :
    ((Complex.I / 2) • (T.del * T.delBar * T.cliffordSystem.hNormSq)) ψ = T.lefschetz ψ := by
  have h := T.del_delBar_halfNormSq_apply hψ
  rw [mul_smul_comm, smul_smul, mul_comm, ← smul_smul, LinearMap.smul_apply] at h
  have := congrArg (fun x : M => (2 : ℂ) • x) h
  simp only [smul_smul] at this
  norm_num at this
  exact this

end Vacuum

/-! ### Functions of bidegree `(p, q)` -/

section Bidegree

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (T : FormCalculus (Module.End ℂ M) (n + n))

/-- **`F ∈ 𝓔^{p,q}`**: `F` of bidegree `(p, q)`, the joint eigenvector of `P`, `Q` with the
eigenvalues `p`, `q` (in the Grassmann model, the span of the `𝔣†_A ∧ 𝔣_B`, `|A| = p`, `|B| = q`,
with function coefficients). -/
def IsBidegree (p q : ℤ) (F : M) : Prop := T.numP F = (p : ℂ) • F ∧ T.numQ F = (q : ℂ) • F

private theorem isBidegree_of_shift {A : Module.End ℂ M} {p q : ℤ} {F : M} (hF : T.IsBidegree p q F)
    (a b : ℤ) (hP : T.numP * A = A * T.numP + (a : ℂ) • A)
    (hQ : T.numQ * A = A * T.numQ + (b : ℂ) • A) : T.IsBidegree (p + a) (q + b) (A F) := by
  refine ⟨?_, ?_⟩
  · have := congrArg (fun L : Module.End ℂ M => L F) hP
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hF.1,
      map_smul] at this
    rw [this, Int.cast_add, add_smul]
  · have := congrArg (fun L : Module.End ℂ M => L F) hQ
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hF.2,
      map_smul] at this
    rw [this, Int.cast_add, add_smul]

/-- **`∂_z ∧ : 𝓔^{p,q} → 𝓔^{p+1,q}`**. -/
theorem IsBidegree.hWedge {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (p + 1) q (T.hWedge F) := by
  simpa using T.isBidegree_of_shift hF 1 0 (by rw [T.numP_mul_hWedge]; simp)
    (by rw [T.numQ_mul_hWedge]; simp)

/-- **`∂_z • : 𝓔^{p,q} → 𝓔^{p,q−1}`**. -/
theorem IsBidegree.hDot {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree p (q - 1) (T.hDot F) := by
  simpa [sub_eq_add_neg] using T.isBidegree_of_shift hF 0 (-1) (by rw [T.numP_mul_hDot]; simp)
    (by rw [T.numQ_mul_hDot]; simp [sub_eq_add_neg])

/-- **`∂_z† ∧ : 𝓔^{p,q} → 𝓔^{p,q+1}`**. -/
theorem IsBidegree.hWedgeDagger {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree p (q + 1) (T.hWedgeDagger F) := by
  simpa using T.isBidegree_of_shift hF 0 1 (by rw [T.numP_mul_hWedgeDagger]; simp)
    (by rw [T.numQ_mul_hWedgeDagger]; simp)

/-- **`∂_z† • : 𝓔^{p,q} → 𝓔^{p−1,q}`**. -/
theorem IsBidegree.hDotDagger {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    T.IsBidegree (p - 1) q (T.hDotDagger F) := by
  simpa [sub_eq_add_neg] using T.isBidegree_of_shift hF (-1) 0
    (by rw [T.numP_mul_hDotDagger]; simp [sub_eq_add_neg]) (by rw [T.numQ_mul_hDotDagger]; simp)

/-- Four joint eigenvectors of `P`, `Q` with the eigenvalues `(p, q + 1)`, `(p + 1, q)`,
`(p − 1, q)`, `(p, q − 1)` and a vanishing combination with nonzero coefficients all vanish. -/
theorem eq_zero_of_four {p q : ℤ} {a b c e : M} (ha : T.IsBidegree p (q + 1) a)
    (hb : T.IsBidegree (p + 1) q b) (hc : T.IsBidegree (p - 1) q c) (he : T.IsBidegree p (q - 1) e)
    {α β γ δ : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hδ : δ ≠ 0)
    (h : α • a + β • b + γ • c + δ • e = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  have hP : (p : ℂ) • (α • a) + ((p : ℂ) + 1) • (β • b) + ((p : ℂ) - 1) • (γ • c) +
      (p : ℂ) • (δ • e) = 0 := by
    have := congrArg T.numP h
    simp only [map_add, map_smul, ha.1, hb.1, hc.1, he.1, map_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one] at this
    linear_combination (norm := module) this
  have hQ : ((q : ℂ) + 1) • (α • a) + (q : ℂ) • (β • b) + (q : ℂ) • (γ • c) +
      ((q : ℂ) - 1) • (δ • e) = 0 := by
    have := congrArg T.numQ h
    simp only [map_add, map_smul, ha.2, hb.2, hc.2, he.2, map_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one] at this
    linear_combination (norm := module) this
  have h1 : β • b - γ • c = 0 := by
    linear_combination (norm := module) hP - (p : ℂ) • h
  have h2 : α • a - δ • e = 0 := by
    linear_combination (norm := module) hQ - (q : ℂ) • h
  have hP2 : ((p : ℂ) + 1) • (β • b) - ((p : ℂ) - 1) • (γ • c) = 0 := by
    have := congrArg T.numP h1
    simp only [map_sub, map_smul, hb.1, hc.1, map_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one] at this
    linear_combination (norm := module) this
  have hQ2 : ((q : ℂ) + 1) • (α • a) - ((q : ℂ) - 1) • (δ • e) = 0 := by
    have := congrArg T.numQ h2
    simp only [map_sub, map_smul, ha.2, he.2, map_zero, Int.cast_add, Int.cast_sub,
      Int.cast_one] at this
    linear_combination (norm := module) this
  have hb0 : (2 * β) • b = 0 := by
    linear_combination (norm := module) hP2 - ((p : ℂ) - 1) • h1
  have hc0 : (2 * γ) • c = 0 := by
    linear_combination (norm := module) hP2 - ((p : ℂ) + 1) • h1
  have ha0 : (2 * α) • a = 0 := by
    linear_combination (norm := module) hQ2 - ((q : ℂ) - 1) • h2
  have he0 : (2 * δ) • e = 0 := by
    linear_combination (norm := module) hQ2 - ((q : ℂ) + 1) • h2
  have two : (2 : ℂ) ≠ 0 := two_ne_zero
  exact ⟨(smul_eq_zero.1 ha0).resolve_left (mul_ne_zero two hα),
    (smul_eq_zero.1 hb0).resolve_left (mul_ne_zero two hβ),
    (smul_eq_zero.1 hc0).resolve_left (mul_ne_zero two hγ),
    (smul_eq_zero.1 he0).resolve_left (mul_ne_zero two hδ)⟩

private theorem apply_sub_eq (A B : Module.End ℂ M) (F : M) : (A - B) F = A F - B F := rfl

/-- **The four Hermitean dot and wedge equations** of a `(p, q)`-function `F` follow from
`∂_X F = 0`. -/
private theorem four_of_dirac {p q : ℤ} {F : M} (hF : T.IsBidegree p q F)
    (h : T.cliffordSystem.dirac F = 0) :
    T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0 := by
  rw [cliffordSystem_dirac] at h
  have hd := (T.hWedgeDagger_sub_hWedge).1
  have hs := (T.hWedgeDagger_sub_hWedge).2
  have : T.d + T.dStar = (2 : ℂ) • ((T.hWedgeDagger - T.hWedge) + (T.hDotDagger - T.hDot)) := by
    rw [hd, hs]; module
  rw [this] at h
  simp only [LinearMap.smul_apply, LinearMap.add_apply, apply_sub_eq] at h
  have h' : (1 : ℂ) • T.hWedgeDagger F + (-1 : ℂ) • T.hWedge F + (1 : ℂ) • T.hDotDagger F +
      (-1 : ℂ) • T.hDot F = 0 := by
    have h2 := (smul_eq_zero.1 h).resolve_left two_ne_zero
    rw [← h2]; module
  exact T.eq_zero_of_four hF.hWedgeDagger hF.hWedge hF.hDotDagger hF.hDot one_ne_zero
    (neg_ne_zero.2 one_ne_zero) one_ne_zero (neg_ne_zero.2 one_ne_zero) h'

/-- The four Hermitean dot and wedge equations of a `(p, q)`-function follow from
`∂_{X|} F = 0`. -/
private theorem four_of_twistedDirac {p q : ℤ} {F : M} (hF : T.IsBidegree p q F)
    (h : T.cliffordSystem.twistedDirac F = 0) :
    T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0 := by
  rw [cliffordSystem_twistedDirac] at h
  have hd := (T.hWedgeDagger_add_hWedge).1
  have hs := (T.hWedgeDagger_add_hWedge).2
  have : (Complex.I / 2) • (T.dTw + T.dStarTw) =
      (T.hWedgeDagger + T.hWedge) + (T.hDotDagger + T.hDot) := by rw [hd, hs]; module
  have h2 := congrArg (fun L : Module.End ℂ M => L F) this
  simp only [LinearMap.smul_apply, h, smul_zero, LinearMap.add_apply] at h2
  exact T.eq_zero_of_four hF.hWedgeDagger hF.hWedge hF.hDotDagger hF.hDot one_ne_zero
    one_ne_zero one_ne_zero one_ne_zero (by rw [h2]; module)

/-- **For a `(p, q)`-function, `∂_X`-, `∂_{X|}`- and `h`-monogenicity coincide**, each being the
four equations `∂_z† ∧ F = ∂_z ∧ F = ∂_z† • F = ∂_z • F = 0` ([BDeSS11, Proposition 2.8]). -/
theorem dirac_eq_zero_iff {p q : ℤ} {F : M} (hF : T.IsBidegree p q F) :
    (T.cliffordSystem.dirac F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) ∧
      (T.cliffordSystem.twistedDirac F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) ∧
      (T.cliffordSystem.hDirac F = 0 ∧ T.cliffordSystem.hDiracDagger F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) := by
  refine ⟨⟨T.four_of_dirac hF, fun ⟨h1, h2, h3, h4⟩ => ?_⟩,
    ⟨T.four_of_twistedDirac hF, fun ⟨h1, h2, h3, h4⟩ => ?_⟩, ⟨fun ⟨h5, h6⟩ => ?_,
      fun ⟨h1, h2, h3, h4⟩ => ?_⟩⟩
  · rw [cliffordSystem_dirac, show T.d + T.dStar =
      (2 : ℂ) • ((T.hWedgeDagger - T.hWedge) + (T.hDotDagger - T.hDot)) by
        rw [(T.hWedgeDagger_sub_hWedge).1, (T.hWedgeDagger_sub_hWedge).2]; module]
    simp [h1, h2, h3, h4]
  · rw [cliffordSystem_twistedDirac]
    have : T.dTw + T.dStarTw =
        (-2 * Complex.I) • ((T.hWedgeDagger + T.hWedge) + (T.hDotDagger + T.hDot)) := by
      rw [(T.hWedgeDagger_add_hWedge).1, (T.hWedgeDagger_add_hWedge).2, ← smul_add, smul_smul]
      rw [show -2 * Complex.I * (Complex.I / 2) = 1 by
        field_simp; rw [Complex.I_sq]; ring, one_smul]
    rw [this]
    simp [h1, h2, h3, h4]
  · rw [← hWedge_add_hDot] at h5
    rw [← hWedgeDagger_add_hDotDagger] at h6
    refine T.eq_zero_of_four hF.hWedgeDagger hF.hWedge hF.hDotDagger hF.hDot one_ne_zero
      one_ne_zero one_ne_zero one_ne_zero ?_
    simp only [LinearMap.add_apply] at h5 h6
    rw [show (1 : ℂ) • T.hWedgeDagger F + (1 : ℂ) • T.hWedge F + (1 : ℂ) • T.hDotDagger F +
      (1 : ℂ) • T.hDot F = (T.hWedge F + T.hDot F) + (T.hWedgeDagger F + T.hDotDagger F) by module,
      h5, h6, add_zero]
  · rw [← hWedge_add_hDot, ← hWedgeDagger_add_hDotDagger]
    simp [h1, h2, h3, h4]

/-- **For a `(p, q)`-function, left and right `∂_X`- and `h`-monogenicity coincide** ([BDeSES08c,
Proposition 1 (ii)]): `γ` the main involution, `γF = εF`, `ε ≠ 0`. -/
theorem right_monogenic_iff {p q : ℤ} {F : M} (hF : T.IsBidegree p q F)
    {γ : Module.End ℂ M} (hγ : ∀ i, γ * T.D i = T.D i * γ) {ε : ℂ} (hε : ε ≠ 0) (hγF : γ F = ε • F) :
    (T.rightDirac γ F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) ∧
      (T.rightHDirac γ F = 0 ∧ T.rightHDiracDagger γ F = 0 ↔
        T.hWedgeDagger F = 0 ∧ T.hWedge F = 0 ∧ T.hDotDagger F = 0 ∧ T.hDot F = 0) := by
  have hd : T.d - T.dStar = (2 : ℂ) • ((T.hWedgeDagger - T.hWedge) - (T.hDotDagger - T.hDot)) := by
    rw [(T.hWedgeDagger_sub_hWedge).1, (T.hWedgeDagger_sub_hWedge).2]; module
  rw [T.rightDirac_eq hγ, T.rightHDirac_eq hγ, T.rightHDiracDagger_eq hγ]
  simp only [mul_apply_eq_comp, hγF, map_smul, smul_eq_zero, hε, false_or, hd, two_ne_zero,
    LinearMap.smul_apply, LinearMap.sub_apply]
  refine ⟨⟨fun h => T.eq_zero_of_four hF.hWedgeDagger hF.hWedge hF.hDotDagger hF.hDot
      (α := 1) (β := -1) (γ := -1) (δ := 1) one_ne_zero (neg_ne_zero.2 one_ne_zero)
      (neg_ne_zero.2 one_ne_zero) one_ne_zero (by rw [← h]; module), fun ⟨h1, h2, h3, h4⟩ => by
        rw [h1, h2, h3, h4]; simp⟩, ⟨fun ⟨h5, h6⟩ => T.eq_zero_of_four hF.hWedgeDagger hF.hWedge
      hF.hDotDagger hF.hDot (α := 1) (β := 1) (γ := -1) (δ := -1) one_ne_zero one_ne_zero
      (neg_ne_zero.2 one_ne_zero) (neg_ne_zero.2 one_ne_zero) (by
        rw [show (1 : ℂ) • T.hWedgeDagger F + (1 : ℂ) • T.hWedge F + (-1 : ℂ) • T.hDotDagger F +
          (-1 : ℂ) • T.hDot F = (T.hWedge F - T.hDot F) + (T.hWedgeDagger F - T.hDotDagger F) by
          module, h5, h6, add_zero]), fun ⟨h1, h2, h3, h4⟩ => by rw [h1, h2, h3, h4]; simp⟩⟩

end Bidegree

end FormCalculus

end ClassicalAnalysis
