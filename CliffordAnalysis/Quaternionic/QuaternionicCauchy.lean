/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.TwistedStokes
public import ClassicalAnalysis.DiracWeyl.QuaternionicDiracWeyl
public import CliffordAnalysis.Euclidean.Quaternion

/-!
# Cauchy integral formulae in quaternionic Hermitean Clifford analysis

[ABBDeSS12c]. On `ℝ^{4n}` (`EuclideanPoint (4 * n + 4)`, the paper's `n` being `n + 1`), with
the quaternionic Clifford algebra `ℍ_{4n} = ℝ_{0,4n} ⊗ ℍ` (`QAlg`), the paper's objects are built
from the twisted objects of `Quaternionic/TwistedStokes.lean` for the structure matrices
`M_r = 1 ⊗ B_r` (`quatStructure`, `ClassicalAnalysis/DiracWeyl/QuaternionicDiracWeyl.lean`):

* `ℍ_m`: the four `ℝ_{0,m}`-valued parts of an element (`qPart`, `eq_sum_qPart`), the units
  `u = (1, i, j, k)` (`qu`), the integral on the parts (`qInt`, linear: `qInt_add`,
  `qInt_finset_sum`, `qInt_mul_left`; on products `A (P ⊗ p) B`: `qInt_sandwich`), its coordinates
  (`qCoord`, a linear equivalence `qCoordEquiv`, limits through linear maps
  `tendsto_qCoord_map`), the Hermitean conjugation `λ† = ∑_A ē_A λ̄_A` (`qDagger`);
* the paper's §2–3 objects: `X_r`, `Z_s`, `Z_s†` (`qX`, `qZ`, `qZDagger`), the Witt basis
  (`wittF`) and `Z_s = ∑_l f_l^s(…)` (`qZ_eq_sum_wittF`), `X_r` block by block
  (`twistVec_quatStructure`), `∑ Z_s Z_s† = ∑ Z_s† Z_s = 16|X|²` (`sum_qZ_mul_qZDagger`,
  `sum_qZDagger_mul_qZ`), `(Z_s)† = Z_s†` (`qDagger_qZ`); `∂_{X_r}`, `∂_{Z_s}` and their right
  versions on `ℍ_{4n}`-valued functions (`qDiracX`, `qDiracZ`, `qRightDiracX`, `qRightDiracZ`),
  q-Hermitean monogenicity (Definition 2, `IsQHMonogenicAt`) with its two equivalent systems
  (`isQHMonogenicAt_iff`) and "monogenic, hence harmonic" (`isQHMonogenic_parts_harmonic`); the
  kernels `E_r`, `𝓔_s = Z_s†/(a_{4n}|Z|^{4n})` (`qE`, `qKernel`, `qKernel_eq_qZDagger`), the
  normals `n_r`, `𝒩_s` (`qNormal`, `qNormalZ`); **Proposition 1** `𝒟ᵀ𝓔 = δ`
  (`sum_pairing_qDiracZ_qKernel`) and `𝒟ᵀ𝓔 = 𝓔𝒟ᵀ = O` off the pole
  (`qDiracMatT_qKernel_eq_zero`, `qKernel_qRightDiracMatT_eq_zero`);
* the circulant `4 × 4` matrices (`circ4`), `𝒟ᵀG`, `F𝒟ᵀ` (`qDiracMatT`, `qRightDiracMatT`),
  Q-Hermitean monogenicity (Definition 3, `IsQMonogenicAt`), `G₀` (`diagG`,
  `isQMonogenicAt_diagG_iff`);
* **Theorem 1** (`qStokes_matrix`, from the quaternionic Hermitean Stokes theorem `qStokesZ`),
  **Theorem 2** (`qBorelPompeiu_inner`, `qBorelPompeiu_outer`, from the core
  `qBdy_sub_qVol`: `∫_{∂Γ} 𝓔_s 𝒩_{s'} h − ∫_Γ 𝓔_s ∂_{Z_{s'}} h = (1/16) ∑ σ(s,r) ε(s',q) u_r u_q
  T_{rq}` with the twisted Borel–Pompeiu expressions `T_{rq}` (`qBP`) and the algebraic core
  `QuatUnits.sum_patA`), **Theorems 3 and 4** (`qCauchy_matrix`, `qCauchy_diagG`), **(10)**
  (`qBorelPompeiu_diag`) and **Remark 1** (`qBorelPompeiu_offdiag`);
* the limits of §5: `lim ∫_{Γ∖B(Y,R)} = ∫_Γ` (`tendsto_qInt_sdiff_ball`),
  `∑_s [𝓔_s ∂_{Z_s}] = 0` off the pole (`sum_qRightDiracZ_qKernel`), the sphere limits
  `lim ∫_{∂B(Y,R)} 𝓔_s 𝒩_s g = ¼ g(Y)` (`tendsto_qSphereFlux_diag`, from
  `∑_{r,q} σ(s,r) ε(s,q) u_r u_q C_{rq} = 4`, `sum_sphereConst_eq_four`), the `3/4` limit
  (`tendsto_qSphereFlux_three_quarters`) and the `1/4` formula (`tendsto_quarter_formula`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric ClassicalAnalysis
open scoped TensorProduct Quaternion

namespace CliffordAnalysis

/-! ## The quaternionic Clifford algebra `ℍ_m = ℝ_{0,m} ⊗ ℍ` -/

section QAlgebra

/-- The quaternion units `i`, `j` of `ℍ`. -/
def quatUnitsH : QuatUnits ℍ[ℝ] := ⟨quatI, quatJ, quatI_mul_quatI, quatJ_mul_quatJ, quatJ_mul_quatI⟩

/-- The basis `(1, i, j, k)` of `ℍ`. -/
def qb (w : Fin 4) : ℍ[ℝ] := quatUnitsH.u w

private theorem qb_eq_basisOneIJK (w : Fin 4) :
    qb w = QuaternionAlgebra.basisOneIJK (-1) 0 (-1) w := by
  fin_cases w <;> ext <;> simp [qb, QuatUnits.u, quatUnitsH, quatI, quatJ,
    QuaternionAlgebra.basisOneIJK]

/-- The coordinate functional of `qb w`. -/
def qCoordL (w : Fin 4) : ℍ[ℝ] →ₗ[ℝ] ℝ := (QuaternionAlgebra.basisOneIJK (-1) 0 (-1)).coord w

theorem qCoordL_qb (v w : Fin 4) : qCoordL v (qb w) = if w = v then 1 else 0 := by
  rw [qCoordL, qb_eq_basisOneIJK, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

theorem sum_qCoordL_smul_qb (p : ℍ[ℝ]) : ∑ w, qCoordL w p • qb w = p := by
  simp only [qCoordL, qb_eq_basisOneIJK, Module.Basis.coord_apply]
  exact (QuaternionAlgebra.basisOneIJK (-1) 0 (-1)).sum_repr p

theorem qb_mul_qb (r q : Fin 4) : qb r * qb q = qMulSign r q • qb (qMulIdx r q) :=
  quatUnitsH.u_mul_u r q

variable (m : ℕ)

/-- **The quaternionic Clifford algebra** `ℍ_m = ℝ_{0,m} ⊗ ℍ`: the quaternion scalars commute
with the Clifford generators [ABBDeSS12c, p. 3]. -/
abbrev QAlg := EuclideanCliffordAlgebra m ⊗[ℝ] ℍ[ℝ]

variable {m}

/-- **The `ℝ_{0,m}`-valued parts** of `λ ∈ ℍ_m`: `λ = ∑_w λ_w qb_w` (`eq_sum_qPart`). -/
def qPart (w : Fin 4) : QAlg m →ₗ[ℝ] EuclideanCliffordAlgebra m :=
  (TensorProduct.rid ℝ (EuclideanCliffordAlgebra m)).toLinearMap ∘ₗ
    LinearMap.lTensor (EuclideanCliffordAlgebra m) (qCoordL w)

/-- The parts of `a ⊗ p` are `p_w a`. -/
@[simp] theorem qPart_tmul (w : Fin 4) (a : EuclideanCliffordAlgebra m) (p : ℍ[ℝ]) :
    qPart w (a ⊗ₜ p : QAlg m) = qCoordL w p • a := by
  simp [qPart]

theorem eq_sum_qPart (x : QAlg m) : x = ∑ w, qPart w x ⊗ₜ qb w := by
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    simp only [qPart_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
      sum_qCoordL_smul_qb]
  | add x y hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]

theorem qPart_sum_tmul (A : Fin 4 → EuclideanCliffordAlgebra m) (v : Fin 4) :
    qPart v (∑ w, A w ⊗ₜ qb w : QAlg m) = A v := by
  simp [map_sum, qCoordL_qb, ite_smul]

theorem qext {x y : QAlg m} (h : ∀ w, qPart w x = qPart w y) : x = y := by
  rw [eq_sum_qPart x, eq_sum_qPart y]
  simp only [h]

/-- The quaternion units `1 ⊗ i`, `1 ⊗ j` of `ℍ_m`. -/
def quatUnitsQ : QuatUnits (QAlg m) :=
  ⟨1 ⊗ₜ quatI, 1 ⊗ₜ quatJ,
    by rw [Algebra.TensorProduct.tmul_mul_tmul, quatI_mul_quatI, mul_one, TensorProduct.tmul_neg,
      Algebra.TensorProduct.one_def],
    by rw [Algebra.TensorProduct.tmul_mul_tmul, quatJ_mul_quatJ, mul_one, TensorProduct.tmul_neg,
      Algebra.TensorProduct.one_def],
    by rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      quatJ_mul_quatI, TensorProduct.tmul_neg, one_mul]⟩

/-- The units `u = (1, i, j, k)` of `ℍ_m`. -/
abbrev qu (w : Fin 4) : QAlg m := (quatUnitsQ (m := m)).u w

theorem qu_eq (w : Fin 4) : qu (m := m) w = 1 ⊗ₜ qb w := by
  fin_cases w <;> simp [qu, qb, QuatUnits.u, quatUnitsQ, quatUnitsH,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def]

private theorem qu_mul_tmul_one (w : Fin 4) (a : EuclideanCliffordAlgebra m) :
    qu w * (a ⊗ₜ (1 : ℍ[ℝ]) : QAlg m) = a ⊗ₜ qb w := by
  rw [qu_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

private theorem tmul_one_mul_qu (w : Fin 4) (a : EuclideanCliffordAlgebra m) :
    (a ⊗ₜ (1 : ℍ[ℝ]) : QAlg m) * qu w = a ⊗ₜ qb w := by
  rw [qu_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]

theorem qu_commute (w : Fin 4) (a : EuclideanCliffordAlgebra m) :
    qu w * (a ⊗ₜ (1 : ℍ[ℝ]) : QAlg m) = (a ⊗ₜ (1 : ℍ[ℝ])) * qu w := by
  rw [qu_mul_tmul_one, tmul_one_mul_qu]

end QAlgebra

/-! ## Integrals of `ℍ_m`-valued functions -/

section Integral

variable {m : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α)

local notation "𝔈m" => euclideanCliffordCoordinateEquiv m

/-- The integral `∫ A dμ` of a `ℝ_{0,m}`-valued function, in coordinates. -/
def rInt (A : α → EuclideanCliffordAlgebra m) : EuclideanCliffordAlgebra m :=
  (𝔈m).symm (∫ x, 𝔈m (A x) ∂μ)

/-- **The integral of an `ℍ_m`-valued function**, on its four parts:
`∫ F dμ = ∑_w (∫ F_w dμ) qb_w`. -/
def qInt (F : α → QAlg m) : QAlg m := ∑ w, rInt μ (fun x => qPart w (F x)) ⊗ₜ qb w

/-- The four parts of an `ℍ_m`-valued function are integrable. -/
def QInt (F : α → QAlg m) : Prop := ∀ w, Integrable (fun x => 𝔈m (qPart w (F x))) μ

variable {μ}

private theorem qPart_qInt (F : α → QAlg m) (w : Fin 4) :
    qPart w (qInt μ F) = rInt μ (fun x => qPart w (F x)) := by
  rw [qInt, qPart_sum_tmul]

private theorem rInt_sum {ι : Type*} (s : Finset ι) {A : ι → α → EuclideanCliffordAlgebra m}
    (hA : ∀ k ∈ s, Integrable (fun x => 𝔈m (A k x)) μ) :
    rInt μ (fun x => ∑ k ∈ s, A k x) = ∑ k ∈ s, rInt μ (A k) := by
  simp only [rInt, map_sum]
  rw [integral_finsetSum s hA, map_sum]

private theorem rInt_smul (c : ℝ) (A : α → EuclideanCliffordAlgebra m) :
    rInt μ (fun x => c • A x) = c • rInt μ A := by
  simp only [rInt, map_smul, integral_smul]

/-- **`∫ ∑_k A_k ⊗ p_k = ∑_k (∫ A_k) ⊗ p_k`**. -/
private theorem qInt_sum_tmul {ι : Type*} [Fintype ι] (A : ι → α → EuclideanCliffordAlgebra m)
    (p : ι → ℍ[ℝ]) (hA : ∀ k, Integrable (fun x => 𝔈m (A k x)) μ) :
    qInt μ (fun x => ∑ k, A k x ⊗ₜ p k) = ∑ k, rInt μ (A k) ⊗ₜ p k := by
  have e : ∀ w x, qPart w (∑ k, A k x ⊗ₜ p k : QAlg m) = ∑ k, qCoordL w (p k) • A k x :=
    fun w x => by simp [map_sum]
  have hA' : ∀ w k, Integrable (fun x => 𝔈m (qCoordL w (p k) • A k x)) μ := fun w k =>
    ((hA k).smul (qCoordL w (p k))).congr (Eventually.of_forall fun x => by simp)
  calc qInt μ (fun x => ∑ k, A k x ⊗ₜ p k)
      = ∑ w, (∑ k, qCoordL w (p k) • rInt μ (A k)) ⊗ₜ qb w := by
        simp only [qInt, e]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [rInt_sum _ fun k _ => hA' w k]
        simp only [rInt_smul]
    _ = ∑ k, rInt μ (A k) ⊗ₜ ∑ w, qCoordL w (p k) • qb w := by
        simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul]
        exact Finset.sum_comm
    _ = ∑ k, rInt μ (A k) ⊗ₜ p k := by simp only [sum_qCoordL_smul_qb]

theorem QInt.of_sum_tmul {ι : Type*} [Fintype ι] {A : ι → α → EuclideanCliffordAlgebra m}
    (p : ι → ℍ[ℝ]) (hA : ∀ k, Integrable (fun x => 𝔈m (A k x)) μ) :
    QInt μ (fun x => ∑ k, A k x ⊗ₜ p k : α → QAlg m) := fun w => by
  have e : ∀ x, qPart w (∑ k, A k x ⊗ₜ p k : QAlg m) = ∑ k, qCoordL w (p k) • A k x :=
    fun x => by simp [map_sum]
  refine (integrable_finsetSum Finset.univ fun k _ => (hA k).smul (qCoordL w (p k))).congr
    (Eventually.of_forall fun x => ?_)
  simp [e, map_sum]

private theorem qInt_add {F G : α → QAlg m} (hF : QInt μ F) (hG : QInt μ G) :
    qInt μ (fun x => F x + G x) = qInt μ F + qInt μ G := by
  simp only [qInt, rInt, map_add, ← Finset.sum_add_distrib, ← TensorProduct.add_tmul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_add (hF w) (hG w), map_add]

private theorem qInt_sub {F G : α → QAlg m} (hF : QInt μ F) (hG : QInt μ G) :
    qInt μ (fun x => F x - G x) = qInt μ F - qInt μ G := by
  simp only [qInt, rInt, map_sub, ← Finset.sum_sub_distrib, ← TensorProduct.sub_tmul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [integral_sub (hF w) (hG w), map_sub]

private theorem qInt_smul (c : ℝ) (F : α → QAlg m) :
    qInt μ (fun x => c • F x) = c • qInt μ F := by
  simp only [qInt, map_smul, rInt_smul, Finset.smul_sum, TensorProduct.smul_tmul']

theorem qInt_finset_sum {ι : Type*} (s : Finset ι) {F : ι → α → QAlg m}
    (hF : ∀ k ∈ s, QInt μ (F k)) :
    qInt μ (fun x => ∑ k ∈ s, F k x) = ∑ k ∈ s, qInt μ (F k) := by
  simp only [qInt, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [rInt_sum s fun k hk => hF k hk w, TensorProduct.sum_tmul]

theorem QInt.add {F G : α → QAlg m} (hF : QInt μ F) (hG : QInt μ G) :
    QInt μ (fun x => F x + G x) := fun w =>
  ((hF w).add (hG w)).congr (Eventually.of_forall fun x => by simp)

theorem QInt.sub {F G : α → QAlg m} (hF : QInt μ F) (hG : QInt μ G) :
    QInt μ (fun x => F x - G x) := fun w =>
  ((hF w).sub (hG w)).congr (Eventually.of_forall fun x => by simp)

theorem QInt.smul (c : ℝ) {F : α → QAlg m} (hF : QInt μ F) :
    QInt μ (fun x => c • F x) := fun w =>
  ((hF w).smul c).congr (Eventually.of_forall fun x => by simp)

theorem QInt.sum {ι : Type*} (s : Finset ι) {F : ι → α → QAlg m}
    (hF : ∀ k ∈ s, QInt μ (F k)) : QInt μ (fun x => ∑ k ∈ s, F k x) := fun w =>
  (integrable_finsetSum s fun k hk => hF k hk w).congr (Eventually.of_forall fun x => by simp)

theorem QInt.zsmul (c : ℤ) {F : α → QAlg m} (hF : QInt μ F) :
    QInt μ (fun x => c • F x) := fun w =>
  ((hF w).smul (c : ℝ)).congr (Eventually.of_forall fun x => by
    simp [← Int.cast_smul_eq_zsmul ℝ c])

private theorem qInt_zsmul (c : ℤ) (F : α → QAlg m) :
    qInt μ (fun x => c • F x) = c • qInt μ F := by
  have e : (fun x => c • F x) = fun x => (c : ℝ) • F x :=
    funext fun x => (Int.cast_smul_eq_zsmul ℝ c (F x)).symm
  rw [e, qInt_smul]
  exact Int.cast_smul_eq_zsmul ℝ c (qInt μ F)

/-- The product `A (P ⊗ p) B` of `ℍ_m`-valued `A`, `B` and real `P`, on the parts. -/
private theorem mul_tmul_mul_eq_sum (a b : QAlg m) (P : EuclideanCliffordAlgebra m) (p : ℍ[ℝ]) :
    a * (P ⊗ₜ p) * b =
      ∑ vw : Fin 4 × Fin 4, (qPart vw.1 a * P * qPart vw.2 b) ⊗ₜ (qb vw.1 * p * qb vw.2) := by
  conv_lhs => rw [eq_sum_qPart a, eq_sum_qPart b]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  exact Finset.sum_comm

/-- **The sandwich integral** `∫ A (P ⊗ p) B = ∑_{v,w} (∫ A_v P B_w) ⊗ qb_v p qb_w`. -/
theorem qInt_sandwich (A B : α → QAlg m) (P : α → EuclideanCliffordAlgebra m) (p : ℍ[ℝ])
    (h : ∀ v w, Integrable (fun x => 𝔈m (qPart v (A x) * P x * qPart w (B x))) μ) :
    qInt μ (fun x => A x * (P x ⊗ₜ p) * B x) =
      ∑ vw : Fin 4 × Fin 4, rInt μ (fun x => qPart vw.1 (A x) * P x * qPart vw.2 (B x)) ⊗ₜ
        (qb vw.1 * p * qb vw.2) := by
  have e : ∀ x, A x * (P x ⊗ₜ p) * B x =
      ∑ vw : Fin 4 × Fin 4, (qPart vw.1 (A x) * P x * qPart vw.2 (B x)) ⊗ₜ
        (qb vw.1 * p * qb vw.2) := fun x => mul_tmul_mul_eq_sum _ _ _ _
  rw [funext e]
  have hk : ∀ vw : Fin 4 × Fin 4,
      Integrable (fun x => 𝔈m (qPart vw.1 (A x) * P x * qPart vw.2 (B x))) μ :=
    fun vw => h vw.1 vw.2
  apply qInt_sum_tmul
  exact hk

private theorem QInt.sandwich {A B : α → QAlg m} {P : α → EuclideanCliffordAlgebra m} (p : ℍ[ℝ])
    (h : ∀ v w, Integrable (fun x => 𝔈m (qPart v (A x) * P x * qPart w (B x))) μ) :
    QInt μ (fun x => A x * (P x ⊗ₜ p) * B x) := by
  have e : ∀ x, A x * (P x ⊗ₜ p) * B x =
      ∑ vw : Fin 4 × Fin 4, (qPart vw.1 (A x) * P x * qPart vw.2 (B x)) ⊗ₜ
        (qb vw.1 * p * qb vw.2) := fun x => mul_tmul_mul_eq_sum _ _ _ _
  rw [funext e]
  have hk : ∀ vw : Fin 4 × Fin 4,
      Integrable (fun x => 𝔈m (qPart vw.1 (A x) * P x * qPart vw.2 (B x))) μ :=
    fun vw => h vw.1 vw.2
  apply QInt.of_sum_tmul
  exact hk


private theorem qInt_mul_left (p : ℍ[ℝ]) {F : α → QAlg m} (hF : QInt μ F) :
    qInt μ (fun x => (1 ⊗ₜ p) * F x) = (1 ⊗ₜ p) * qInt μ F := by
  have e : ∀ x, (1 ⊗ₜ p : QAlg m) * F x = ∑ w, qPart w (F x) ⊗ₜ (p * qb w) := fun x => by
    conv_lhs => rw [eq_sum_qPart (F x)]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [funext e]
  rw [qInt_sum_tmul (A := fun w x => qPart w (F x)) (p := fun w => p * qb w) hF, qInt,
    Finset.mul_sum]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

theorem QInt.mul_left (p : ℍ[ℝ]) {F : α → QAlg m} (hF : QInt μ F) :
    QInt μ (fun x => (1 ⊗ₜ p) * F x) := by
  have e : ∀ x, (1 ⊗ₜ p : QAlg m) * F x = ∑ w, qPart w (F x) ⊗ₜ (p * qb w) := fun x => by
    conv_lhs => rw [eq_sum_qPart (F x)]
    simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [funext e]
  apply QInt.of_sum_tmul
  exact hF

theorem qPart_tmul_one_mul (a : EuclideanCliffordAlgebra m) (y : QAlg m) (w : Fin 4) :
    qPart w ((a ⊗ₜ (1 : ℍ[ℝ])) * y) = a * qPart w y := by
  conv_lhs => rw [eq_sum_qPart y]
  simp only [Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, qPart_sum_tmul]

private theorem qsmul_sub (c : ℝ) (x y : QAlg m) : c • x - c • y = c • (x - y) :=
  (smul_sub c x y).symm

private theorem qzsmul_sub (c : ℤ) (x y : QAlg m) : c • x - c • y = c • (x - y) :=
  (smul_sub c x y).symm

private theorem qmul_sub (a x y : QAlg m) : a * x - a * y = a * (x - y) := (mul_sub a x y).symm

private theorem qsum_sub {ι : Type*} (s : Finset ι) (f g : ι → QAlg m) :
    ∑ i ∈ s, f i - ∑ i ∈ s, g i = ∑ i ∈ s, (f i - g i) := (Finset.sum_sub_distrib f g).symm

private theorem qsum_sub' {ι : Type*} (s : Finset ι) (f g : ι → QAlg m) :
    ∑ i ∈ s, (f i - g i) = ∑ i ∈ s, f i - ∑ i ∈ s, g i := Finset.sum_sub_distrib f g

private theorem qmul_sub' (a x y : QAlg m) : a * (x - y) = a * x - a * y := mul_sub a x y

private theorem qzsmul_sub' (c : ℤ) (x y : QAlg m) : c • (x - y) = c • x - c • y := smul_sub c x y

private theorem qsmul_sub' (c : ℝ) (x y : QAlg m) : c • (x - y) = c • x - c • y := smul_sub c x y

private theorem qsmul_neg (c : ℝ) (x : QAlg m) : c • -x = -(c • x) := smul_neg c x

private theorem qzsmul_neg (c : ℤ) (x : QAlg m) : c • -x = -(c • x) := smul_neg c x

private theorem qmul_neg (a x : QAlg m) : a * -x = -(a * x) := mul_neg a x

private theorem qneg_mul (a x : QAlg m) : -a * x = -(a * x) := neg_mul a x

private theorem qsum_neg {ι : Type*} (s : Finset ι) (f : ι → QAlg m) :
    ∑ i ∈ s, -f i = -∑ i ∈ s, f i := Finset.sum_neg_distrib f

private theorem qsmul_sum {ι : Type*} (s : Finset ι) (c : ℝ) (f : ι → QAlg m) :
    c • ∑ i ∈ s, f i = ∑ i ∈ s, c • f i := Finset.smul_sum

private theorem qsum_add {ι : Type*} (s : Finset ι) (f g : ι → QAlg m) :
    ∑ i ∈ s, (f i + g i) = ∑ i ∈ s, f i + ∑ i ∈ s, g i := Finset.sum_add_distrib

private theorem qsmul_add (c : ℝ) (x y : QAlg m) : c • (x + y) = c • x + c • y := smul_add c x y

private theorem qadd_tmul (a b : EuclideanCliffordAlgebra m) (p : ℍ[ℝ]) :
    (a ⊗ₜ p : QAlg m) + b ⊗ₜ p = (a + b) ⊗ₜ p := (TensorProduct.add_tmul a b p).symm

private theorem qsub_eq_zero {x y : QAlg m} (h : x - y = 0) : x = y := sub_eq_zero.1 h

private theorem qsub_zero (x : QAlg m) : x - 0 = x := sub_zero x

private theorem qsixteen (x : QAlg m) : (1 / 16 : ℝ) • ((16 : ℤ) • x) = x := by
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]; norm_num

private theorem qu_mul_qu (r q : Fin 4) : qu (m := m) r * qu q = 1 ⊗ₜ (qb r * qb q) := by
  rw [qu_eq, qu_eq, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem qInt_eq_zero_of_ae {F : α → QAlg m} (h : ∀ᵐ x ∂μ, F x = 0) : qInt μ F = 0 := by
  simp only [qInt, rInt]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [integral_eq_zero_of_ae (h.mono fun x hx => by simp [hx]), map_zero, TensorProduct.zero_tmul]

/-- The coordinates of `λ ∈ ℍ_m`: the coordinates of its four parts. -/
def qCoord (x : QAlg m) : Fin 4 → EuclideanCliffordCoordinates m := fun w => 𝔈m (qPart w x)

private theorem qCoord_qInt (F : α → QAlg m) :
    qCoord (qInt μ F) = fun w => ∫ x, 𝔈m (qPart w (F x)) ∂μ := by
  funext w
  simp [qCoord, qPart_qInt, rInt]

/-- `qCoord` is additive. -/
theorem qCoord_add (x y : QAlg m) : qCoord (x + y) = qCoord x + qCoord y := by
  funext w; simp [qCoord]

theorem qCoord_sub (x y : QAlg m) : qCoord (x - y) = qCoord x - qCoord y := by
  funext w; simp [qCoord]

/-- `qCoord` is `ℝ`-homogeneous. -/
theorem qCoord_smul (c : ℝ) (x : QAlg m) : qCoord (c • x) = c • qCoord x := by
  funext w; simp [qCoord]

/-- `qCoord` as a linear equivalence `ℍ_m ≃ (Fin 4 → ℝ^{2^m})`. -/
def qCoordEquiv : QAlg m ≃ₗ[ℝ] (Fin 4 → EuclideanCliffordCoordinates m) where
  toFun := qCoord
  map_add' := qCoord_add
  map_smul' := qCoord_smul
  invFun v := ∑ w, (𝔈m).symm (v w) ⊗ₜ qb w
  left_inv x := by
    simp only [qCoord, LinearEquiv.symm_apply_apply]
    exact (eq_sum_qPart x).symm
  right_inv v := by
    funext w
    simp only [qCoord]
    rw [qPart_sum_tmul, LinearEquiv.apply_symm_apply]

private theorem qCoordEquiv_apply (x : QAlg m) : qCoordEquiv x = qCoord x := rfl

theorem qCoord_sum {ι : Type*} (s : Finset ι) (f : ι → QAlg m) :
    qCoord (∑ i ∈ s, f i) = ∑ i ∈ s, qCoord (f i) := by
  simp only [← qCoordEquiv_apply, map_sum]

theorem qCoord_injective : Function.Injective (qCoord (m := m)) := qCoordEquiv.injective

/-- **Limits through linear maps** of `ℍ_m`, in the coordinates. -/
theorem tendsto_qCoord_map (T : QAlg m →ₗ[ℝ] QAlg m) {ι : Type*} {l : Filter ι}
    {F : ι → QAlg m} {L : QAlg m} (h : Tendsto (fun i => qCoord (F i)) l (𝓝 (qCoord L))) :
    Tendsto (fun i => qCoord (T (F i))) l (𝓝 (qCoord (T L))) := by
  set φ : (Fin 4 → EuclideanCliffordCoordinates m) →ₗ[ℝ] (Fin 4 → EuclideanCliffordCoordinates m) :=
    qCoordEquiv.toLinearMap ∘ₗ T ∘ₗ qCoordEquiv.symm.toLinearMap
  have hφ : ∀ x, qCoord (T x) = φ (qCoord x) := fun x => by
    simp [φ, ← qCoordEquiv_apply]
  simp only [hφ]
  exact (φ.continuous_of_finiteDimensional.tendsto _).comp h

end Integral

/-! ## The objects of the paper -/

section Objects

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

/-- **The twisted vector variables** `X_r = ∑ₐ eₐ (M_r x)ₐ` in `ℍ_{4n}` [ABBDeSS12c, p. 4]. -/
def qX (r : Fin 4) (x : 𝔼) : ℍ𝔸 := twistVec (𝐌 r) x ⊗ₜ 1

/-- **The quaternionic Hermitean variables** `Z_s = X₀ ± iX₁ ± jX₂ ± kX₃` [ABBDeSS12c, p. 5]. -/
def qZ (s : Fin 4) (x : 𝔼) : ℍ𝔸 := ∑ q, qSign s q • (qu q * qX q x)

/-- **The Hermitean conjugates** `Z_s† = −X₀ ± iX₁ ± jX₂ ± kX₃` [ABBDeSS12c, p. 5]. -/
def qZDagger (s : Fin 4) (x : 𝔼) : ℍ𝔸 := -∑ q, qSignBar s q • (qu q * qX q x)

/-- **The Euclidean Cauchy kernels** `E_r = −X_r/(a_{4n} |X|^{4n})` [ABBDeSS12c, p. 5]. -/
def qE (r : Fin 4) (x : 𝔼) : ℍ𝔸 := twistFund (𝐌 r) x ⊗ₜ 1

/-- **The Hermitean Cauchy kernels** `𝓔₀ = E₀ − iE₁ − jE₂ − kE₃`, `𝓔₁ = E₀ − iE₁ + jE₂ + kE₃`,
`𝓔₂ = E₀ + iE₁ − jE₂ + kE₃`, `𝓔₃ = E₀ + iE₁ + jE₂ − kE₃` [ABBDeSS12c, p. 5]. -/
def qKernel (s : Fin 4) (x : 𝔼) : ℍ𝔸 := ∑ q, qSignBar s q • (qu q * qE q x)

/-- **The twisted normals** `n_r = X_r(ν)` on `∂Γ` [ABBDeSS12c, p. 8]. -/
def qNormal (D : SmoothDomain (4 * n + 4)) (r : Fin 4) (ζ : EuclideanSpace ℝ (Fin (4 * n + 4))) :
    ℍ𝔸 := twistNormal D (𝐌 r) ζ ⊗ₜ 1

/-- **The Hermitean normals** `𝒩_s = (1/16)(n₀ ± i n₁ ± j n₂ ± k n₃)` [ABBDeSS12c, p. 8]. -/
def qNormalZ (D : SmoothDomain (4 * n + 4)) (s : Fin 4) (ζ : EuclideanSpace ℝ (Fin (4 * n + 4))) :
    ℍ𝔸 := (1 / 16 : ℝ) • ∑ q, qSign s q • (qu q * qNormal D q ζ)

/-- **`∂_{X_r} g`** for `ℍ_{4n}`-valued `g`, on the parts [ABBDeSS12c, p. 4]. -/
def qDiracX (r : Fin 4) (g : 𝔼 → ℍ𝔸) (x : 𝔼) : ℍ𝔸 :=
  ∑ w, twistDirac (𝐌 r) (fun y => qPart w (g y)) x ⊗ₜ qb w

/-- **`g ∂_{X_r}`**, the right operator, on the parts. -/
def qRightDiracX (r : Fin 4) (g : 𝔼 → ℍ𝔸) (x : 𝔼) : ℍ𝔸 :=
  ∑ w, twistRightDirac (𝐌 r) (fun y => qPart w (g y)) x ⊗ₜ qb w

/-- **The quaternionic Hermitean Dirac operators** `∂_{Z_s} = (1/16)(∂_{X₀} ± i∂_{X₁} ± j∂_{X₂}
± k∂_{X₃})` [ABBDeSS12c, p. 5]. -/
def qDiracZ (s : Fin 4) (g : 𝔼 → ℍ𝔸) (x : 𝔼) : ℍ𝔸 :=
  (1 / 16 : ℝ) • ∑ q, qSign s q • (qu q * qDiracX q g x)

/-- **The right operators**
`g ∂_{Z_s} = (1/16)(g∂_{X₀} ± (g∂_{X₁}) i ± (g∂_{X₂}) j ± (g∂_{X₃}) k)`. -/
def qRightDiracZ (s : Fin 4) (g : 𝔼 → ℍ𝔸) (x : 𝔼) : ℍ𝔸 :=
  (1 / 16 : ℝ) • ∑ q, qSign s q • (qRightDiracX q g x * qu q)

/-- The parts of an `ℍ_{4n}`-valued function are of class `C¹` on `U`. -/
def QC1 (g : 𝔼 → ℍ𝔸) (U : Set 𝔼) : Prop := ∀ w, CliffordContDiffOn 1 (fun y => qPart w (g y)) U

/-- **q-Hermitean monogenicity** at `x` [ABBDeSS12c, Definition 2]: `∂_{Z_s} g(x) = 0`,
`s = 0..3`. -/
def IsQHMonogenicAt (g : 𝔼 → ℍ𝔸) (x : 𝔼) : Prop := ∀ s, qDiracZ s g x = 0

/-! ### Circulant matrices -/

/-- **The circulant matrix** `(g_{a−b})_{ab}` of `g₀, g₁, g₂, g₃` [ABBDeSS12c, (7)]. -/
def circ4 {β : Type*} (g : Fin 4 → β) : Matrix (Fin 4) (Fin 4) β := fun a b => g (a - b)

/-- **`𝒟ᵀG`**: `(𝒟ᵀG)_{ab} = ∑_c ∂_{Z_{c−a}} g_{c−b}`, `𝒟 = circ4(∂_{Z_s})` [ABBDeSS12c, (8)]. -/
def qDiracMatT (g : Fin 4 → 𝔼 → ℍ𝔸) (x : 𝔼) : Matrix (Fin 4) (Fin 4) ℍ𝔸 :=
  fun a b => ∑ c, qDiracZ (c - a) (g (c - b)) x

/-- **`F𝒟ᵀ`**: `(F𝒟ᵀ)_{ab} = ∑_c f_{a−c} ∂_{Z_{b−c}}`, the right operators. -/
def qRightDiracMatT (f : Fin 4 → 𝔼 → ℍ𝔸) (x : 𝔼) : Matrix (Fin 4) (Fin 4) ℍ𝔸 :=
  fun a b => ∑ c, qRightDiracZ (b - c) (f (a - c)) x

/-- **Q-Hermitean monogenicity** of the circulant matrix `G` at `x` [ABBDeSS12c, Definition 3]:
`𝒟ᵀG(x) = O`. -/
def IsQMonogenicAt (g : Fin 4 → 𝔼 → ℍ𝔸) (x : 𝔼) : Prop := qDiracMatT g x = 0

/-- **`G₀ = diag(g, g, g, g)`** [ABBDeSS12c, (9)]: `g₀ = g`, `g₁ = g₂ = g₃ = 0`. -/
def diagG (g : 𝔼 → ℍ𝔸) : Fin 4 → 𝔼 → ℍ𝔸 := fun c => if c = 0 then g else 0

/-- **The integral of a matrix function**, entrywise. -/
def qIntMat {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F : α → Matrix (Fin 4) (Fin 4) ℍ𝔸) : Matrix (Fin 4) (Fin 4) ℍ𝔸 :=
  fun a b => qInt μ (fun x => F x a b)

end Objects

/-! ## The Borel–Pompeiu formula -/

section BorelPompeiu

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

/-! ### Products of the kernels and the normals -/

private theorem qu_mul_tmul_comm (r q : Fin 4) (a : 𝔸) (B : ℍ𝔸) :
    qu r * (a ⊗ₜ (1 : ℍ[ℝ])) * (qu q * B) = qu r * qu q * ((a ⊗ₜ (1 : ℍ[ℝ])) * B) := by
  simp only [mul_assoc]
  rw [← mul_assoc (a ⊗ₜ (1 : ℍ[ℝ])) (qu q), ← qu_commute, mul_assoc]

/-- `(∑_r c_r u_r A_r)(1/16 ∑_q d_q u_q B_q) = 1/16 ∑_{r,q} c_r d_q u_r u_q A_r B_q`. -/
theorem sum_qu_mul_sum_qu (A : Fin 4 → 𝔸) (B : Fin 4 → ℍ𝔸) (c d : Fin 4 → ℤ) :
    (∑ r, c r • (qu r * (A r ⊗ₜ (1 : ℍ[ℝ])))) * ((1 / 16 : ℝ) • ∑ q, d q • (qu q * B q)) =
      (1 / 16 : ℝ) • ∑ r, ∑ q, (c r * d q) •
        (qu r * qu q * ((A r ⊗ₜ (1 : ℍ[ℝ])) * B q)) := by
  rw [mul_smul_comm, Finset.sum_mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_smul_comm, qu_mul_tmul_comm]

theorem qKernel_mul_qNormalZ_mul (D : SmoothDomain (4 * n + 4)) (s s' : Fin 4) (z : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (4 * n + 4))) (h : ℍ𝔸) :
    qKernel s z * qNormalZ D s' ζ * h = (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar s r * qSign s' q) •
      (qu r * qu q * ((qE r z * qNormal D q ζ) * h)) := by
  rw [qKernel, qNormalZ]
  simp only [qE]
  rw [sum_qu_mul_sum_qu, smul_mul_assoc, Finset.sum_mul]
  simp only [Finset.sum_mul, smul_mul_assoc, mul_assoc]

private theorem qKernel_mul_qDiracZ (s s' : Fin 4) (z : 𝔼) (g : 𝔼 → ℍ𝔸) (x : 𝔼) :
    qKernel s z * qDiracZ s' g x = (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar s r * qSign s' q) •
      (qu r * qu q * (qE r z * qDiracX q g x)) := by
  rw [qKernel, qDiracZ]
  simp only [qE]
  rw [sum_qu_mul_sum_qu]

/-! ### Integrability -/

variable (D : SmoothDomain (4 * n + 4))

theorem continuousOn_coord_twistFund_trace
    (M : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    ContinuousOn (fun ζ => 𝔈 (twistFund M (𝔢 ζ - Y))) D.boundary := by
  have h := (cliffordContDiffOn_twistFund_sub M Y).continuousOn
  refine (h.comp (𝔢).continuous.continuousOn fun ζ hζ hY' => hY ?_).congr fun _ _ => rfl
  rw [← mem_singleton_iff.1 hY']
  exact (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ

private theorem continuousOn_coord_comp_trace {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    {f : 𝔼 → 𝔸} (hf : ContinuousOn (cliffordCoordinates f) U) :
    ContinuousOn (fun ζ => 𝔈 (f (𝔢 ζ))) D.boundary :=
  hf.comp (𝔢).continuous.continuousOn fun _ hζ =>
    hsub (domainBoundary_subset_closure_domainInner D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ))

private theorem QInt.bdy_piece {Y : 𝔼} (hY : Y ∉ domainBoundary D) {U : Set 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (r q : Fin 4) :
    QInt D.surfaceMeasure (fun ζ => (qE r (𝔢 ζ - Y) * qNormal D q ζ) * h (𝔢 ζ)) := fun w => by
  simp only [qE, qNormal, Algebra.TensorProduct.tmul_mul_tmul, mul_one, qPart_tmul_one_mul]
  have h1 := continuousOn_coord_twistFund_trace D (𝐌 r) hY
  have h2 := continuousOn_coord_twistNormal D (𝐌 q)
  have h3 := continuousOn_coord_comp_trace D hsub (hh w).continuousOn
  have h4 := continuousOn_coord_mul (continuousOn_coord_mul h1 h2) h3
  apply D.integrable_of_continuousOn
  exact h4

private theorem QInt.vol_piece {Y : 𝔼} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U)
    {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (r q : Fin 4) :
    QInt (volume.restrict (domainInner D)) (fun x => qE r (x - Y) * qDiracX q h x) := fun w => by
  simp only [qE, qPart_tmul_one_mul, qDiracX, qPart_sum_tmul]
  exact (integrableOn_twistFund_sub_mul _ (isCompact_closure_domainInner D)
    ((continuousOn_coord_twistDirac _ hU (hh w)).mono hsub)).mono_set subset_closure

theorem QInt.expand {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Fin 4 → Fin 4 → α → ℍ𝔸} (hF : ∀ r q, QInt μ (F r q)) (c : Fin 4 → Fin 4 → ℤ) :
    QInt μ (fun x => (1 / 16 : ℝ) • ∑ r, ∑ q, c r q • (qu r * qu q * F r q x)) := by
  refine QInt.smul _ (QInt.sum _ fun r _ => QInt.sum _ fun q _ => QInt.zsmul _ ?_)
  simp only [qu_mul_qu]
  exact QInt.mul_left _ (hF r q)

theorem qInt_expand {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Fin 4 → Fin 4 → α → ℍ𝔸} (hF : ∀ r q, QInt μ (F r q)) (c : Fin 4 → Fin 4 → ℤ) :
    qInt μ (fun x => (1 / 16 : ℝ) • ∑ r, ∑ q, c r q • (qu r * qu q * F r q x)) =
      (1 / 16 : ℝ) • ∑ r, ∑ q, c r q • (qu r * qu q * qInt μ (F r q)) := by
  rw [qInt_smul, qInt_finset_sum _ fun r _ => QInt.sum _ fun q _ => QInt.zsmul _
    (by simp only [qu_mul_qu]; exact QInt.mul_left _ (hF r q))]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [qInt_finset_sum _ fun q _ => QInt.zsmul _
    (by simp only [qu_mul_qu]; exact QInt.mul_left _ (hF r q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [qInt_zsmul]
  simp only [qu_mul_qu]
  rw [qInt_mul_left _ (hF r q)]

/-! ### The real Borel–Pompeiu expressions -/

/-- `T_{rq}[h](Y) = ∑_w (∫_{∂Γ} E_r ν_q h_w − ∫_Γ E_r ∂_{X_q} h_w) qb_w`, the twisted
Borel–Pompeiu expression of `twistBP` on the parts. -/
def qBP (r q : Fin 4) (h : 𝔼 → ℍ𝔸) (Y : 𝔼) : ℍ𝔸 :=
  ∑ w, (𝔈).symm (twistBP D (𝐌 r) (𝐌 q) (fun y => qPart w (h y)) Y) ⊗ₜ qb w

private theorem qInt_bdy_piece_sub_vol (Y : 𝔼) (h : 𝔼 → ℍ𝔸) (r q : Fin 4) :
    qInt D.surfaceMeasure (fun ζ => (qE r (𝔢 ζ - Y) * qNormal D q ζ) * h (𝔢 ζ)) -
      qInt (volume.restrict (domainInner D)) (fun x => qE r (x - Y) * qDiracX q h x) =
        qBP D r q h Y := by
  rw [qInt, qInt, ← Finset.sum_sub_distrib, qBP]
  refine Finset.sum_congr rfl fun w _ => ?_
  have e1 : ∀ ζ, qPart w ((qE r (𝔢 ζ - Y) * qNormal D q ζ) * h (𝔢 ζ)) =
      twistFund (𝐌 r) (𝔢 ζ - Y) * twistNormal D (𝐌 q) ζ * qPart w (h (𝔢 ζ)) := fun ζ => by
    rw [qE, qNormal, Algebra.TensorProduct.tmul_mul_tmul, mul_one, qPart_tmul_one_mul]
  have e2 : ∀ x, qPart w (qE r (x - Y) * qDiracX q h x) =
      twistFund (𝐌 r) (x - Y) * twistDirac (𝐌 q) (fun y => qPart w (h y)) x := fun x => by
    rw [qE, qPart_tmul_one_mul, qDiracX, qPart_sum_tmul]
  simp only [e1, e2, rInt]
  rw [← TensorProduct.sub_tmul, ← map_sub, twistBP]

/-- **The core of Theorem 2**: `∫_{∂Γ} 𝓔_s 𝒩_{s'} h − ∫_Γ 𝓔_s ∂_{Z_{s'}} h =
(1/16) ∑_{r,q} σ(s, r) ε(s', q) u_r u_q T_{rq}[h]`. -/
theorem qBdy_sub_qVol {Y : 𝔼} (hY : Y ∉ domainBoundary D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (s s' : Fin 4) :
    qInt D.surfaceMeasure (fun ζ => qKernel s (𝔢 ζ - Y) * qNormalZ D s' ζ * h (𝔢 ζ)) -
      qInt (volume.restrict (domainInner D)) (fun x => qKernel s (x - Y) * qDiracZ s' h x) =
        (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar s r * qSign s' q) • (qu r * qu q * qBP D r q h Y) := by
  simp only [qKernel_mul_qNormalZ_mul, qKernel_mul_qDiracZ]
  rw [qInt_expand (fun r q => QInt.bdy_piece D hY hsub hh r q)
      (fun r q => qSignBar s r * qSign s' q),
    qInt_expand (fun r q => QInt.vol_piece D hU hsub hh r q)
      (fun r q => qSignBar s r * qSign s' q)]
  rw [qsmul_sub, qsum_sub]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [qsum_sub]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [qzsmul_sub, qmul_sub, qInt_bdy_piece_sub_vol D]

private theorem QInt.bdy {Y : 𝔼} (hY : Y ∉ domainBoundary D) {U : Set 𝔼}
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (s s' : Fin 4) :
    QInt D.surfaceMeasure (fun ζ => qKernel s (𝔢 ζ - Y) * qNormalZ D s' ζ * h (𝔢 ζ)) := by
  simp only [qKernel_mul_qNormalZ_mul]
  exact QInt.expand (fun r q => QInt.bdy_piece D hY hsub hh r q) _

private theorem QInt.vol {Y : 𝔼} {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (s s' : Fin 4) :
    QInt (volume.restrict (domainInner D)) (fun x => qKernel s (x - Y) * qDiracZ s' h x) := by
  simp only [qKernel_mul_qDiracZ]
  exact QInt.expand (fun r q => QInt.vol_piece D hU hsub hh r q) _

/-! ### `T_{rr} = h(Y)` and `T_{rq} + T_{qr} = 0` -/

private theorem qBP_self_inner {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (r : Fin 4) :
    qBP D r r h Y = h Y := by
  rw [qBP, eq_sum_qPart (h Y)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [twistCP_inner D (quatStructure_transpose_mul_self n r) hY hU hsub (hh w),
    LinearEquiv.symm_apply_apply]

private theorem qBP_self_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) (r : Fin 4) :
    qBP D r r h Y = 0 := by
  rw [qBP]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [twistCP_outer D (quatStructure_transpose_mul_self n r) hY hU hsub (hh w), map_zero,
    TensorProduct.zero_tmul]

private theorem qBP_add_inner {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) {r q : Fin 4}
    (hrq : r ≠ q) : qBP D r q h Y + qBP D q r h Y = 0 := by
  rw [qBP, qBP, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [← TensorProduct.add_tmul, ← map_add,
    twistMixed_inner D (quatStructure_transpose_mul_add n hrq) hY hU hsub (hh w), map_zero,
    TensorProduct.zero_tmul]

private theorem qBP_add_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → ℍ𝔸} (hh : QC1 h U) {r q : Fin 4}
    (hrq : r ≠ q) : qBP D r q h Y + qBP D q r h Y = 0 := by
  rw [qBP, qBP, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [← TensorProduct.add_tmul, ← map_add,
    twistMixed_outer D (quatStructure_transpose_mul_add n hrq) hY hU hsub (hh w), map_zero,
    TensorProduct.zero_tmul]


/-! ### Theorem 2 -/

/-- The entries of `∫_{∂Γ} 𝓔 𝒩ᵀ G − ∫_Γ 𝓔 [𝒟ᵀG]`. -/
private theorem qBP_matrix_entry {Y : 𝔼} (hY : Y ∉ domainBoundary D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸} (hg : ∀ c, QC1 (g c) U)
    (a b : Fin 4) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) a b -
      qIntMat (volume.restrict (domainInner D))
        (fun x => circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) a b =
      ∑ d, (1 / 16 : ℝ) • ∑ c, ∑ r, ∑ q, (qSignBar (a - c) r * qSign (d - c) q) •
        (qu r * qu q * qBP D r q (g (d - b)) Y) := by
  have e1 : ∀ ζ, (circ4 (fun s => qKernel s (𝔢 ζ - Y)) * (circ4 (fun s => qNormalZ D s ζ)).transpose *
      circ4 (fun c => g c (𝔢 ζ))) a b = ∑ d, ∑ c, qKernel (a - c) (𝔢 ζ - Y) *
        qNormalZ D (d - c) ζ * g (d - b) (𝔢 ζ) := fun ζ => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ4, Finset.sum_mul]
  have e2 : ∀ x, (circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) a b =
      ∑ d, ∑ c, qKernel (a - c) (x - Y) * qDiracZ (d - c) (g (d - b)) x := fun x => by
    simp only [Matrix.mul_apply, qDiracMatT, circ4, Finset.mul_sum]
    exact Finset.sum_comm
  simp only [qIntMat, e1, e2]
  rw [qInt_finset_sum _ fun d _ => QInt.sum _ fun c _ => QInt.bdy D hY hsub (hg _) _ _,
    qInt_finset_sum _ fun d _ => QInt.sum _ fun c _ => QInt.vol D hU hsub (hg _) _ _, qsum_sub]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [qInt_finset_sum _ fun c _ => QInt.bdy D hY hsub (hg _) _ _,
    qInt_finset_sum _ fun c _ => QInt.vol D hU hsub (hg _) _ _, qsum_sub, qsmul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [qBdy_sub_qVol D hY hU hsub (hg _)]

/-- **[ABBDeSS12c, Theorem 2] (Q-Hermitean Borel–Pompeiu formula), `Y ∈ Γ⁺`**: for a circulant
matrix function `G` with entries of class `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X) − ∫_Γ 𝓔(Z − V) [𝒟ᵀG(X)] dV(X) = G(Y)`. -/
theorem qBorelPompeiu_inner {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸} (hg : ∀ c, QC1 (g c) U) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) -
      qIntMat (volume.restrict (domainInner D))
        (fun x => circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) =
      circ4 (fun c => g c Y) := by
  ext a b
  rw [Matrix.sub_apply, qBP_matrix_entry D (notMem_domainBoundary_of_mem_domainInner D hY) hU hsub
    hg a b]
  simp only [fun d => quatUnitsQ.sum_patA (fun r q => qBP D r q (g (d - b)) Y) (g (d - b) Y)
    (fun r => qBP_self_inner D hY hU hsub (hg _) r)
    (fun r q h => eq_neg_of_add_eq_zero_right (qBP_add_inner D hY hU hsub (hg _) h)) a d]
  rw [Finset.sum_eq_single a (fun d _ hd => by simp [Ne.symm hd])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp only [↓reduceIte, qsixteen, circ4]

/-- **[ABBDeSS12c, Theorem 2], `Y ∈ Γ⁻`**: the same difference is `O`. -/
theorem qBorelPompeiu_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸} (hg : ∀ c, QC1 (g c) U) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) -
      qIntMat (volume.restrict (domainInner D))
        (fun x => circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) = 0 := by
  ext a b
  rw [Matrix.sub_apply, qBP_matrix_entry D (notMem_domainBoundary_of_mem_domainOuter D hY) hU hsub
    hg a b, Matrix.zero_apply]
  simp only [fun d => quatUnitsQ.sum_patA (fun r q => qBP D r q (g (d - b)) Y) 0
    (fun r => qBP_self_outer D hY hU hsub (hg _) r)
    (fun r q h => eq_neg_of_add_eq_zero_right (qBP_add_outer D hY hU hsub (hg _) h)) a d]
  refine Finset.sum_eq_zero fun d _ => ?_
  split_ifs <;> simp


/-! ### Theorems 3 and 4, formula (10) and Remark 1 -/

private theorem qDiracZ_zero (s : Fin 4) (x : 𝔼) : qDiracZ s (0 : 𝔼 → ℍ𝔸) x = 0 := by
  have h : ∀ q, twistDirac (𝐌 q) (fun _ => (0 : 𝔸)) x = 0 := fun q => by
    simp only [twistDirac]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [smoothPartial_const, mul_zero]
  simp [qDiracZ, qDiracX, h]

/-- **[ABBDeSS12c, Theorem 4], first step**: for `g` q-Hermitean monogenic, `G₀` is
Q-Hermitean monogenic. -/
private theorem isQMonogenicAt_diagG {g : 𝔼 → ℍ𝔸} {x : 𝔼} (h : IsQHMonogenicAt g x) :
    IsQMonogenicAt (diagG g) x := by
  ext a b
  simp only [qDiracMatT, diagG, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · exact h _
  · exact qDiracZ_zero _ x

/-- **[ABBDeSS12c, p. 8]**: `G₀` is Q-Hermitean monogenic iff `g` is q-Hermitean monogenic. -/
theorem isQMonogenicAt_diagG_iff {g : 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQMonogenicAt (diagG g) x ↔ IsQHMonogenicAt g x := by
  refine ⟨fun h s => ?_, isQMonogenicAt_diagG⟩
  have e := congrFun (congrFun h 0) s
  simp only [qDiracMatT, diagG, Matrix.zero_apply] at e
  rw [Finset.sum_eq_single s (fun c _ hc => by simp [sub_eq_zero, hc, qDiracZ_zero])
    (fun h => absurd (Finset.mem_univ s) h)] at e
  simpa using e

private theorem qIntMat_vol_eq_zero {Y : 𝔼} {g : Fin 4 → 𝔼 → ℍ𝔸}
    (hmon : ∀ x ∈ domainInner D, IsQMonogenicAt g x) :
    qIntMat (volume.restrict (domainInner D))
      (fun x => circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) = 0 := by
  ext a b
  refine qInt_eq_zero_of_ae ((ae_restrict_iff' (isOpen_domainInner D).measurableSet).2
    (Eventually.of_forall fun x hx => ?_))
  change (circ4 (fun s => qKernel s (x - Y)) * qDiracMatT g x) a b = 0
  rw [show qDiracMatT g x = 0 from hmon x hx, Matrix.mul_zero, Matrix.zero_apply]

open Classical in
/-- **[ABBDeSS12c, Theorem 3] (Q-Hermitean Cauchy integral formula)**: for `G` Q-Hermitean
monogenic in `Γ⁺` with entries of class `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X)` is `G(Y)` in `Γ⁺` and `O` in `Γ⁻`. -/
theorem qCauchy_matrix {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : Fin 4 → 𝔼 → ℍ𝔸}
    (hg : ∀ c, QC1 (g c) U) (hmon : ∀ x ∈ domainInner D, IsQMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => g c Y) else 0 := by
  split_ifs with hYi
  · have h := qBorelPompeiu_inner D hYi hU hsub hg
    rwa [qIntMat_vol_eq_zero D hmon, sub_zero] at h
  · have h := qBorelPompeiu_outer D (hY.resolve_left hYi) hU hsub hg
    rwa [qIntMat_vol_eq_zero D hmon, sub_zero] at h

private theorem QC1.diagG {g : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hg : QC1 g U) (c : Fin 4) :
    QC1 (diagG g c) U := by
  intro w
  by_cases hc : c = 0
  · simp only [CliffordAnalysis.diagG, hc, ↓reduceIte]; exact hg w
  · simp only [CliffordAnalysis.diagG, hc, ↓reduceIte, Pi.zero_apply, map_zero]
    exact contDiffOn_const (c := 0) |>.congr fun x _ => by simp [cliffordCoordinates_apply]

open Classical in
/-- **[ABBDeSS12c, Theorem 4] (q-Hermitean Cauchy integral formula)**: for `g` q-Hermitean
monogenic in `Γ⁺` and of class `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G₀(X) dS(X)` is `G₀(Y)` in `Γ⁺` and `O` in `Γ⁻`. -/
theorem qCauchy_diagG {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U)
    (hmon : ∀ x ∈ domainInner D, IsQHMonogenicAt g x) :
    qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => diagG g c (𝔢 ζ))) =
      if Y ∈ domainInner D then circ4 (fun c => diagG g c Y) else 0 :=
  qCauchy_matrix D hY hU hsub (QC1.diagG hg) fun x hx => isQMonogenicAt_diagG (hmon x hx)

private theorem sum_sub_left {f : Fin 4 → ℍ𝔸} : ∑ c, f (0 - c) = ∑ c, f c :=
  Fintype.sum_equiv (Equiv.subLeft 0) _ _ fun _ => rfl

/-- **[ABBDeSS12c, (10)]**: for `Y ∈ Γ⁺` and `g` of class `C¹` near `closure Γ⁺`,
`∑_s [∫_{∂Γ} 𝓔_s(Z − V) 𝒩_s(Z) g(X) dS(X) − ∫_Γ 𝓔_s(Z − V) (∂_{Z_s} g(X)) dV(X)] = g(Y)`. -/
theorem qBorelPompeiu_diag {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) :
    ∑ s, (qInt D.surfaceMeasure (fun ζ => qKernel s (𝔢 ζ - Y) * qNormalZ D s ζ * g (𝔢 ζ)) -
      qInt (volume.restrict (domainInner D)) (fun x => qKernel s (x - Y) * qDiracZ s g x)) =
        g Y := by
  have hY' := notMem_domainBoundary_of_mem_domainInner D hY
  simp only [qBdy_sub_qVol D hY' hU hsub hg]
  rw [← qsmul_sum]
  have h := quatUnitsQ.sum_patA (fun r q => qBP D r q g Y) (g Y)
    (fun r => qBP_self_inner D hY hU hsub hg r)
    (fun r q h => eq_neg_of_add_eq_zero_right (qBP_add_inner D hY hU hsub hg h)) 0 0
  rw [sum_sub_left (f := fun c => ∑ r, ∑ q, (qSignBar c r * qSign c q) •
    (qu r * qu q * qBP D r q g Y))] at h
  simp only [↓reduceIte] at h
  rw [h, qsixteen]

/-- **The entries `(a, 0)`, `a ≠ 0`, of the Borel–Pompeiu formula for `G₀`** [ABBDeSS12c,
Remark 1]: `∑_c [∫_{∂Γ} 𝓔_{a−c} 𝒩_{−c} g − ∫_Γ 𝓔_{a−c} ∂_{Z_{−c}} g] = 0`, in `Γ⁺` and in `Γ⁻`. -/
theorem qBorelPompeiu_offdiag {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U)
    {a : Fin 4} (ha : a ≠ 0) :
    ∑ c, (qInt D.surfaceMeasure (fun ζ => qKernel (a - c) (𝔢 ζ - Y) * qNormalZ D (0 - c) ζ *
      g (𝔢 ζ)) - qInt (volume.restrict (domainInner D))
        (fun x => qKernel (a - c) (x - Y) * qDiracZ (0 - c) g x)) = 0 := by
  have hY' : Y ∉ domainBoundary D := hY.elim (notMem_domainBoundary_of_mem_domainInner D)
    (notMem_domainBoundary_of_mem_domainOuter D)
  simp only [qBdy_sub_qVol D hY' hU hsub hg]
  rw [← qsmul_sum]
  rcases hY with hY | hY
  · rw [quatUnitsQ.sum_patA (fun r q => qBP D r q g Y) (g Y)
      (fun r => qBP_self_inner D hY hU hsub hg r)
      (fun r q h => eq_neg_of_add_eq_zero_right (qBP_add_inner D hY hU hsub hg h)) a 0]
    simp [ha]
  · rw [quatUnitsQ.sum_patA (fun r q => qBP D r q g Y) 0
      (fun r => qBP_self_outer D hY hU hsub hg r)
      (fun r q h => eq_neg_of_add_eq_zero_right (qBP_add_outer D hY hU hsub hg h)) a 0]
    simp


/-! ### Theorem 1 -/

private theorem real_stokes_split {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → 𝔸} (hf : CliffordContDiffOn 1 f U) (hg : CliffordContDiffOn 1 g U)
    (N : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ) :
    rInt D.surfaceMeasure (fun ζ => f (𝔢 ζ) * twistNormal D N ζ * g (𝔢 ζ)) =
      rInt (volume.restrict (domainInner D)) (fun x => twistRightDirac N f x * 1 * g x) +
        rInt (volume.restrict (domainInner D)) (fun x => f x * 1 * twistDirac N g x) := by
  have h := twistFlux_eq_integral_inner D N hU hsub hf hg
  have h1 : IntegrableOn (fun x => 𝔈 (twistRightDirac N f x * g x)) (domainInner D) :=
    ((continuousOn_coord_mul (continuousOn_coord_twistRightDirac N hU hf) hg.continuousOn).mono
      hsub |>.integrableOn_compact (isCompact_closure_domainInner D)).mono_set subset_closure
  have h2 : IntegrableOn (fun x => 𝔈 (f x * twistDirac N g x)) (domainInner D) :=
    ((continuousOn_coord_mul hf.continuousOn (continuousOn_coord_twistDirac N hU hg)).mono
      hsub |>.integrableOn_compact (isCompact_closure_domainInner D)).mono_set subset_closure
  simp only [map_add] at h
  rw [integral_add h1 h2] at h
  simp only [rInt, mul_one, h, map_add]

private theorem integrable_stokes_bdy {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U) (q v w : Fin 4) :
    Integrable (fun ζ => 𝔈 (qPart v (f (𝔢 ζ)) * twistNormal D (𝐌 q) ζ * qPart w (g (𝔢 ζ))))
      D.surfaceMeasure := by
  have h1 := continuousOn_coord_comp_trace D hsub (hf v).continuousOn
  have h2 := continuousOn_coord_twistNormal D (𝐌 q)
  have h3 := continuousOn_coord_comp_trace D hsub (hg w).continuousOn
  have h4 := continuousOn_coord_mul (continuousOn_coord_mul h1 h2) h3
  apply D.integrable_of_continuousOn
  exact h4

private theorem QInt.stokes_bdy {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U) (q : Fin 4) :
    QInt D.surfaceMeasure (fun ζ => f (𝔢 ζ) * (twistNormal D (𝐌 q) ζ ⊗ₜ qb q) * g (𝔢 ζ)) := by
  apply QInt.sandwich
  intro v w
  exact integrable_stokes_bdy D hsub hf hg q v w

private theorem integrable_stokes_right {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U)
    (q v w : Fin 4) : Integrable (fun x => 𝔈 (qPart v (qRightDiracX q f x) * 1 * qPart w (g x)))
      (volume.restrict (domainInner D)) := by
  simp only [qRightDiracX, qPart_sum_tmul, mul_one]
  exact ((continuousOn_coord_mul (continuousOn_coord_twistRightDirac _ hU (hf v))
    (hg w).continuousOn).mono hsub |>.integrableOn_compact
      (isCompact_closure_domainInner D)).mono_set subset_closure

private theorem integrable_stokes_left {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U)
    (q v w : Fin 4) : Integrable (fun x => 𝔈 (qPart v (f x) * 1 * qPart w (qDiracX q g x)))
      (volume.restrict (domainInner D)) := by
  simp only [qDiracX, qPart_sum_tmul, mul_one]
  exact ((continuousOn_coord_mul (hf v).continuousOn
    (continuousOn_coord_twistDirac _ hU (hg w))).mono hsub |>.integrableOn_compact
      (isCompact_closure_domainInner D)).mono_set subset_closure

private theorem stokes_bdy_eq (s : Fin 4) (f g : 𝔼 → ℍ𝔸) (ζ : EuclideanSpace ℝ (Fin (4 * n + 4))) :
    f (𝔢 ζ) * qNormalZ D s ζ * g (𝔢 ζ) = (1 / 16 : ℝ) • ∑ q, qSign s q •
      (f (𝔢 ζ) * (twistNormal D (𝐌 q) ζ ⊗ₜ qb q) * g (𝔢 ζ)) := by
  simp only [qNormalZ, qNormal, qu_mul_tmul_one, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]

private theorem stokes_vol_eq (s : Fin 4) (f g : 𝔼 → ℍ𝔸) (x : 𝔼) :
    qRightDiracZ s f x * g x + f x * qDiracZ s g x = (1 / 16 : ℝ) • ∑ q, qSign s q •
      (qRightDiracX q f x * ((1 : 𝔸) ⊗ₜ qb q) * g x + f x * ((1 : 𝔸) ⊗ₜ qb q) * qDiracX q g x) := by
  simp only [qRightDiracZ, qDiracZ, ← qu_eq, smul_mul_assoc, mul_smul_comm, Finset.sum_mul,
    Finset.mul_sum, smul_add, Finset.sum_add_distrib, mul_assoc]

private theorem QInt.stokesZ_bdy {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U) (s : Fin 4) :
    QInt D.surfaceMeasure (fun ζ => f (𝔢 ζ) * qNormalZ D s ζ * g (𝔢 ζ)) := by
  rw [funext (stokes_bdy_eq D s f g)]
  exact QInt.smul _ (QInt.sum _ fun q _ => QInt.zsmul _ (QInt.stokes_bdy D hsub hf hg q))

private theorem QInt.stokesZ_vol {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U) (s : Fin 4) :
    QInt (volume.restrict (domainInner D))
      (fun x => qRightDiracZ s f x * g x + f x * qDiracZ s g x) := by
  rw [funext (stokes_vol_eq s f g)]
  exact QInt.smul _ (QInt.sum _ fun q _ => QInt.zsmul _
    ((QInt.sandwich (qb q) (integrable_stokes_right D hU hsub hf hg q)).add
      (QInt.sandwich (qb q) (integrable_stokes_left D hU hsub hf hg q))))

/-- **The quaternionic Hermitean Clifford–Stokes theorem**: for `f`, `g` of class `C¹` near
`closure Γ⁺`, `∫_{∂Γ} f 𝒩_s g dS = ∫_Γ ((f ∂_{Z_s}) g + f (∂_{Z_s} g)) dV`. -/
theorem qStokesZ {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → ℍ𝔸} (hf : QC1 f U) (hg : QC1 g U) (s : Fin 4) :
    qInt D.surfaceMeasure (fun ζ => f (𝔢 ζ) * qNormalZ D s ζ * g (𝔢 ζ)) =
      qInt (volume.restrict (domainInner D))
        (fun x => qRightDiracZ s f x * g x + f x * qDiracZ s g x) := by
  have hvR := fun q => QInt.sandwich (qb q) (integrable_stokes_right D hU hsub hf hg q)
  have hvL := fun q => QInt.sandwich (qb q) (integrable_stokes_left D hU hsub hf hg q)
  rw [funext (stokes_bdy_eq D s f g), funext (stokes_vol_eq s f g), qInt_smul, qInt_smul,
    qInt_finset_sum _ fun q _ => (QInt.stokes_bdy D hsub hf hg q).zsmul _,
    qInt_finset_sum _ fun q _ => ((hvR q).add (hvL q)).zsmul _]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [qInt_zsmul, qInt_zsmul, qInt_add (hvR q) (hvL q)]
  congr 1
  rw [qInt_sandwich _ _ _ _ (integrable_stokes_right D hU hsub hf hg q),
    qInt_sandwich _ _ _ _ (integrable_stokes_left D hU hsub hf hg q), ← qsum_add]
  · rw [qInt_sandwich]
    · refine Finset.sum_congr rfl fun vw _ => ?_
      rw [qadd_tmul]
      congr 1
      simp only [qRightDiracX, qDiracX, qPart_sum_tmul]
      exact real_stokes_split D hU hsub (hf vw.1) (hg vw.2) _
    · exact integrable_stokes_bdy D hsub hf hg q

/-- **[ABBDeSS12c, Theorem 1] (the matrix Clifford–Stokes theorem)**: for circulant matrix
functions `F`, `G` with entries of class `C¹` near `closure Γ⁺`,
`∫_Γ [(F 𝒟ᵀ) G + F (𝒟ᵀ G)] dV = ∫_{∂Γ} F 𝒩ᵀ G dS`. -/
theorem qStokes_matrix {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {f g : Fin 4 → 𝔼 → ℍ𝔸} (hf : ∀ c, QC1 (f c) U) (hg : ∀ c, QC1 (g c) U) :
    qIntMat (volume.restrict (domainInner D))
        (fun x => qRightDiracMatT f x * circ4 (fun c => g c x) +
          circ4 (fun c => f c x) * qDiracMatT g x) =
      qIntMat D.surfaceMeasure (fun ζ => circ4 (fun c => f c (𝔢 ζ)) *
        (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => g c (𝔢 ζ))) := by
  ext a b
  have e1 : ∀ ζ, (circ4 (fun c => f c (𝔢 ζ)) * (circ4 (fun s => qNormalZ D s ζ)).transpose *
      circ4 (fun c => g c (𝔢 ζ))) a b = ∑ d, ∑ c, f (a - c) (𝔢 ζ) * qNormalZ D (d - c) ζ *
        g (d - b) (𝔢 ζ) := fun ζ => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ4, Finset.sum_mul]
  have e2 : ∀ x, (qRightDiracMatT f x * circ4 (fun c => g c x) +
      circ4 (fun c => f c x) * qDiracMatT g x) a b = ∑ d, ∑ c,
        (qRightDiracZ (d - c) (f (a - c)) x * g (d - b) x +
          f (a - c) x * qDiracZ (d - c) (g (d - b)) x) := fun x => by
    simp only [Matrix.add_apply, Matrix.mul_apply, qRightDiracMatT, qDiracMatT, circ4,
      Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_comm
  simp only [qIntMat, e1, e2]
  rw [qInt_finset_sum _ fun d _ => QInt.sum _ fun c _ => QInt.stokesZ_bdy D hsub (hf _) (hg _) _,
    qInt_finset_sum _ fun d _ => QInt.sum _ fun c _ =>
      QInt.stokesZ_vol D hU hsub (hf _) (hg _) _]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [qInt_finset_sum _ fun c _ => QInt.stokesZ_bdy D hsub (hf _) (hg _) _,
    qInt_finset_sum _ fun c _ => QInt.stokesZ_vol D hU hsub (hf _) (hg _) _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [qStokesZ D hU hsub (hf _) (hg _)]

end BorelPompeiu

/-! ## The limits of §4 -/

section Limits

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

private theorem qPart_qKernel (s w : Fin 4) (z : 𝔼) :
    qPart w (qKernel s z) = (qSignBar s w : ℝ) • twistFund (𝐌 w) z := by
  simp only [qKernel, qE, qu_mul_tmul_one, map_sum, map_zsmul, qPart_tmul, qCoordL_qb, ite_smul,
    one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Int.cast_smul_eq_zsmul]

/-- `[E_r ∂_{X_q}](x − Y)`, the right twisted derivative of the kernel. -/
def kernelRight (r q : Fin 4) (Y x : 𝔼) : 𝔸 :=
  twistRightDirac (𝐌 q) (fun y => twistFund (𝐌 r) (y - Y)) x

private theorem qRightDiracX_qKernel (s q : Fin 4) (Y x : 𝔼) :
    qRightDiracX q (fun y => qKernel s (y - Y)) x =
      ∑ r, qSignBar s r • (qu r * (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ]))) := by
  simp only [qRightDiracX, qPart_qKernel, twistRightDirac_real_smul, qu_mul_tmul_one,
    kernelRight, TensorProduct.smul_tmul', ← Int.cast_smul_eq_zsmul ℝ]

/-- **`[𝓔_s ∂_{Z_s'}] h = (1/16) ∑_{r,q} σ(s, r) ε(s', q) u_r u_q [E_r ∂_{X_q}] h`**. -/
private theorem qRightDiracZ_qKernel_mul (s s' : Fin 4) (Y x : 𝔼) (h : ℍ𝔸) :
    qRightDiracZ s' (fun y => qKernel s (y - Y)) x * h = (1 / 16 : ℝ) • ∑ r, ∑ q,
      (qSignBar s r * qSign s' q) • (qu r * qu q * ((kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) * h)) := by
  have key : ∀ r q, qSign s' q • (qSignBar s r • (qu r * (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ]))) *
      qu q * h) = (qSignBar s r * qSign s' q) •
        (qu r * qu q * ((kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) * h)) := fun r q => by
    rw [smul_mul_assoc, smul_mul_assoc, smul_smul, mul_comm (qSign s' q : ℤ), mul_assoc (qu r),
      ← qu_commute]
    simp only [mul_assoc]
  simp only [qRightDiracZ, qRightDiracX_qKernel, smul_mul_assoc, Finset.sum_mul,
    Finset.smul_sum, ← key]
  rw [Finset.sum_comm]

private theorem kernelRight_self (r : Fin 4) {Y x : 𝔼} (hx : x ≠ Y) : kernelRight r r Y x = 0 := by
  rw [kernelRight, twistRightDirac_comp_sub]
  exact twistRightDirac_twistFund_self (quatStructure_transpose_mul_self n r) (sub_ne_zero.2 hx)

private theorem kernelRight_swap {r q : Fin 4} (hrq : r ≠ q) {Y x : 𝔼} (hx : x ≠ Y) :
    kernelRight q r Y x = -kernelRight r q Y x := by
  rw [kernelRight, kernelRight, twistRightDirac_comp_sub, twistRightDirac_comp_sub]
  have h := twistRightDirac_twistFund_add (quatStructure_transpose_mul_add n hrq)
    (sub_ne_zero.2 hx)
  exact eq_neg_of_add_eq_zero_right h

private theorem qtmul_neg_one (a : 𝔸) : ((-a) ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸) = -(a ⊗ₜ (1 : ℍ[ℝ])) :=
  TensorProduct.neg_tmul a 1

/-- **[ABBDeSS12c, p. 13]**: `∑_s [𝓔_s(Z − V) ∂_{Z_s}] = 0` for `Z ≠ V`. -/
theorem sum_qRightDiracZ_qKernel {Y x : 𝔼} (hx : x ≠ Y) :
    ∑ s, qRightDiracZ s (fun y => qKernel s (y - Y)) x = 0 := by
  have hd : ∀ r, kernelRight r r Y x ⊗ₜ (1 : ℍ[ℝ]) = (0 : ℍ𝔸) := fun r => by
    rw [kernelRight_self r hx, TensorProduct.zero_tmul]
  have hT : ∀ r q, r ≠ q → (kernelRight q r Y x ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸) =
      -(kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) := fun r q hrq => by
    rw [kernelRight_swap hrq hx, qtmul_neg_one]
  have h := quatUnitsQ.sum_patA (fun r q => kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) 0 hd hT 0 0
  simp only [↓reduceIte, smul_zero] at h
  have e : ∀ s, qRightDiracZ s (fun y => qKernel s (y - Y)) x = (1 / 16 : ℝ) • ∑ r, ∑ q,
      (qSignBar s r * qSign s q) • (qu r * qu q * (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ]))) :=
    fun s => by
    have := qRightDiracZ_qKernel_mul s s Y x 1
    simp only [mul_one] at this
    exact this
  simp only [e]
  rw [← qsmul_sum]
  rw [sum_sub_left (f := fun c => ∑ r, ∑ q, (qSignBar c r * qSign c q) •
    (qu r * qu q * (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ]))))] at h
  rw [h, smul_zero]

variable (D : SmoothDomain (4 * n + 4))

/-- **[ABBDeSS12c, p. 12]**: `lim_{R → 0} ∫_{Γ ∖ B(Y,R)} 𝓔_s(Z − V) [∂_{Z_s} g] dV =
∫_Γ 𝓔_s(Z − V) [∂_{Z_s} g] dV`, in the coordinates. -/
theorem tendsto_qInt_sdiff_ball {Y : 𝔼} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) (s s' : Fin 4) :
    Tendsto (fun R => qCoord (qInt (volume.restrict (domainInner D \ euclideanBall Y R))
        (fun x => qKernel s (x - Y) * qDiracZ s' g x))) (𝓝[>] 0)
      (𝓝 (qCoord (qInt (volume.restrict (domainInner D))
        (fun x => qKernel s (x - Y) * qDiracZ s' g x)))) := by
  simp only [qCoord_qInt]
  refine tendsto_pi_nhds.2 fun w => ?_
  exact tendsto_setIntegral_sdiff_euclideanBall (QInt.vol D hU hsub hg s s' w) Y


/-! ### The sphere limits -/

/-- **`𝒩_s` of the ball**: `(1/16)(X₀(v) ± i X₁(v) ± j X₂(v) ± k X₃(v))` at the outward unit normal
`v` of `∂B(Y, R)`. -/
def qNormalVec (s : Fin 4) (v : Fin (4 * n + 4) → ℝ) : ℍ𝔸 :=
  (1 / 16 : ℝ) • ∑ q, qSign s q • (qu q * (twistVec (𝐌 q) v ⊗ₜ (1 : ℍ[ℝ])))

/-- **`∫_{∂B(Y,R)} 𝓔_s(Z − V) 𝒩_{s'}(Z) h(X) dS(X)`**
`= R^{4n−1} ∫_{S^{4n−1}} 𝓔_s(Rω) 𝒩_{s'}(ω) h(Y + Rω) dσ(ω)`. -/
def qSphereFlux (Y : 𝔼) (R : ℝ) (s s' : Fin 4) (h : 𝔼 → ℍ𝔸) : ℍ𝔸 :=
  qInt (sphereMeasure (4 * n + 4)) (fun u =>
    R ^ (4 * n + 3) • (qKernel s (R • 𝔢 u) * qNormalVec s' (𝔢 u) * h (Y + R • 𝔢 u)))

/-- The pieces `∫_{∂B(Y,R)} E_r ν_q h dS` of `qSphereFlux`. -/
def qSpherePiece (Y : 𝔼) (R : ℝ) (r q : Fin 4) (h : 𝔼 → ℍ𝔸) : ℍ𝔸 :=
  qInt (sphereMeasure (4 * n + 4)) (fun u => R ^ (4 * n + 3) •
    ((qE r (R • 𝔢 u) * (twistVec (𝐌 q) (𝔢 u) ⊗ₜ (1 : ℍ[ℝ]))) * h (Y + R • 𝔢 u)))

private theorem qCoord_qSpherePiece (Y : 𝔼) (R : ℝ) (r q : Fin 4) (h : 𝔼 → ℍ𝔸) :
    qCoord (qSpherePiece Y R r q h) = fun w =>
      twistSphereFlux Y R (𝐌 q) (fun x => twistFund (𝐌 r) (x - Y)) (fun y => qPart w (h y)) := by
  rw [qSpherePiece, qCoord_qInt]
  funext w
  rw [twistSphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [map_smul, qE, Algebra.TensorProduct.tmul_mul_tmul, mul_one, qPart_tmul_one_mul,
    add_sub_cancel_left]

private theorem tendsto_qSpherePiece (r q : Fin 4) {h : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼}
    (hYU : Y ∈ U) (hh : ∀ w, ContinuousOn (cliffordCoordinates fun y => qPart w (h y)) U) :
    Tendsto (fun R => qCoord (qSpherePiece Y R r q h)) (𝓝[>] 0)
      (𝓝 (qCoord ((sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * h Y))) := by
  simp only [qCoord_qSpherePiece]
  refine tendsto_pi_nhds.2 fun w => ?_
  have e : qCoord ((sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * h Y) w =
      𝔈 (sphereConst (𝐌 r) (𝐌 q) * qPart w (h Y)) := by
    simp only [qCoord, qPart_tmul_one_mul]
  rw [e]
  exact tendsto_twistSphereFlux_twistFund_left (𝐌 r) (𝐌 q) hU hYU (hh w)

private theorem sphere_integrand_eq (R : ℝ) (s s' : Fin 4) (z : 𝔼) (v : Fin (4 * n + 4) → ℝ)
    (y : ℍ𝔸) :
    R ^ (4 * n + 3) • (qKernel s z * qNormalVec s' v * y) = (1 / 16 : ℝ) • ∑ r, ∑ q,
      (qSignBar s r * qSign s' q) • (qu r * qu q *
        (R ^ (4 * n + 3) • ((qE r z * (twistVec (𝐌 q) v ⊗ₜ (1 : ℍ[ℝ]))) * y))) := by
  rw [qKernel, qNormalVec]
  simp only [qE]
  rw [sum_qu_mul_sum_qu]
  simp only [smul_mul_assoc, Finset.sum_mul, mul_smul_comm, Finset.smul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  rw [smul_comm (R ^ (4 * n + 3)), smul_comm (R ^ (4 * n + 3))]

private theorem QInt.sphere_piece {Y : 𝔼} {R : ℝ} (hR : 0 < R) (r q : Fin 4) {h : 𝔼 → ℍ𝔸}
    {U : Set 𝔼} (hball : ∀ u : unitSphere (4 * n + 4), Y + R • 𝔢 u ∈ U)
    (hh : ∀ w, ContinuousOn (cliffordCoordinates fun y => qPart w (h y)) U) :
    QInt (sphereMeasure (4 * n + 4)) (fun u => R ^ (4 * n + 3) •
      ((qE r (R • 𝔢 u) * (twistVec (𝐌 q) (𝔢 u) ⊗ₜ (1 : ℍ[ℝ]))) * h (Y + R • 𝔢 u))) := by
  intro w
  apply integrable_sphereMeasure_of_continuous
  have hK : Continuous fun u : unitSphere (4 * n + 4) => 𝔈 (twistFund (𝐌 r) (R • 𝔢 u)) := by
    have h1 := (cliffordContDiffOn_twistFund_sub (𝐌 r) 0).continuousOn
    have hp : Continuous fun u : unitSphere (4 * n + 4) => R • 𝔢 u := by fun_prop
    have hne : ∀ u : unitSphere (4 * n + 4), R • 𝔢 u ∈ ({0}ᶜ : Set 𝔼) := fun u h0 => by
      have := congrArg euclideanNorm (mem_singleton_iff.1 h0)
      rw [euclideanNorm_smul_euclideanSpaceEquiv hR.le] at this
      simp [euclideanNorm, euclideanNormSq] at this
      exact hR.ne' this
    have h2 := h1.comp_continuous hp hne
    exact h2.congr fun u => by simp only [Function.comp_apply, cliffordCoordinates_apply, sub_zero]
  have hX : Continuous fun u : unitSphere (4 * n + 4) => 𝔈 (twistVec (𝐌 q) (𝔢 u)) := by
    simp only [twistVec_eq_sum, map_sum, map_smul, euclideanSpaceEquiv_apply_coord]
    fun_prop
  have hH : Continuous fun u : unitSphere (4 * n + 4) => 𝔈 (qPart w (h (Y + R • 𝔢 u))) :=
    (hh w).comp_continuous (by fun_prop) hball
  have hKX := continuousOn_coord_mul hK.continuousOn hX.continuousOn (s := univ)
  have hKXH := continuousOn_coord_mul hKX hH.continuousOn
  have hc := (continuousOn_univ.1 hKXH).const_smul (R ^ (4 * n + 3))
  refine hc.congr fun u => ?_
  simp only [Pi.smul_apply, map_smul, qE, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    qPart_tmul_one_mul]

private theorem eventually_sphere_subset {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼} (hYU : Y ∈ U) :
    ∀ᶠ R in 𝓝[>] (0 : ℝ), 0 < R ∧ ∀ u : unitSphere (4 * n + 4), Y + R • 𝔢 u ∈ U := by
  obtain ⟨ρ, hρ, hball⟩ := exists_euclideanClosedBall_subset hU hYU
  filter_upwards [Ioo_mem_nhdsGT hρ] with R hR
  refine ⟨hR.1, fun u => hball ?_⟩
  change euclideanNorm (Y + R • 𝔢 u - Y) ≤ ρ
  rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hR.1.le]
  exact hR.2.le

/-- **The sphere limit**: `lim_{R→0} ∫_{∂B(Y,R)} 𝓔_s 𝒩_{s'} h dS =
(1/16) ∑_{r,q} σ(s, r) ε(s', q) u_r u_q C_{rq} h(Y)`. -/
theorem tendsto_qSphereFlux (s s' : Fin 4) {h : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼}
    (hYU : Y ∈ U) (hh : ∀ w, ContinuousOn (cliffordCoordinates fun y => qPart w (h y)) U) :
    Tendsto (fun R => qCoord (qSphereFlux Y R s s' h)) (𝓝[>] 0)
      (𝓝 (qCoord ((1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar s r * qSign s' q) •
        (qu r * qu q * ((sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * h Y))))) := by
  have hT : ∀ r q, Tendsto (fun R => qCoord ((qSignBar s r * qSign s' q) •
      (qu r * qu q * qSpherePiece Y R r q h))) (𝓝[>] 0)
      (𝓝 (qCoord ((qSignBar s r * qSign s' q) •
        (qu r * qu q * ((sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * h Y))))) := fun r q => by
    have := tendsto_qCoord_map (LinearMap.mulLeft ℝ ((qSignBar s r * qSign s' q) •
      (qu r * qu q))) (tendsto_qSpherePiece r q hU hYU hh)
    simpa only [LinearMap.mulLeft_apply, smul_mul_assoc] using this
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun r _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun q _ => hT r q
  have hsm := hsum.const_smul (1 / 16 : ℝ)
  simp only [← qCoord_sum, ← qCoord_smul] at hsm
  refine hsm.congr' ?_
  filter_upwards [eventually_sphere_subset hU hYU] with R ⟨hR, hball⟩
  rw [qSphereFlux, funext fun u => sphere_integrand_eq R s s' _ _ _]
  have hP := fun r q => QInt.sphere_piece hR r q hball hh (Y := Y)
  rw [qInt_smul, qInt_finset_sum _ fun r _ => QInt.sum _ fun q _ => QInt.zsmul _
    (by simp only [qu_mul_qu]; exact QInt.mul_left _ (hP r q))]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [qInt_finset_sum _ fun q _ => QInt.zsmul _
    (by simp only [qu_mul_qu]; exact QInt.mul_left _ (hP r q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [qInt_zsmul]
  simp only [qu_mul_qu]
  rw [qInt_mul_left _ (hP r q), qSpherePiece]


/-! ### The constant `1/4` -/

private theorem sphere_coeff_sum (s t : Fin 4) :
    ∑ r, ∑ q, (if qMulIdx r q = t then (qSignBar s r * qSign s q * qMulSign r q) •
      sphereConst (𝐌 r) (𝐌 q) else 0) = if t = 0 then (4 : ℝ) • (1 : 𝔸) else 0 := by
  have e : ∑ r, ∑ q, (if qMulIdx r q = t then (qSignBar s r * qSign s q * qMulSign r q) •
      sphereConst (𝐌 r) (𝐌 q) else 0) = (-(((4 * n + 3 : ℕ) : ℝ) + 1)⁻¹) •
        gammaLin (∑ r, ∑ q, (if qMulIdx r q = t then qSignBar s r * qSign s q * qMulSign r q
          else 0) • (𝐌 r * (𝐌 q).transpose)) := by
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · rw [sphereConst_eq_gammaLin, map_zsmul, smul_comm]
    · rw [zero_smul, map_zero, smul_zero]
  rw [e, quatStructure_sphere]
  split_ifs
  · rw [show (4 : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ) = (4 : ℕ) • 1 by
      rw [nsmul_one]; norm_num, map_nsmul, gammaLin_one, Algebra.algebraMap_eq_smul_one,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
    congr 1
    have : ((4 * n + 3 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  · rw [map_zero, smul_zero]

/-- **The sphere constant of `𝓔_s 𝒩_s`**: `∑_{r,q} σ(s, r) ε(s, q) u_r u_q C_{rq} = 4`. -/
theorem sum_sphereConst_eq_four (s : Fin 4) :
    ∑ r, ∑ q, (qSignBar s r * qSign s q) •
      (qu r * qu q * (sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ]))) = ((4 : ℝ) • (1 : ℍ𝔸)) := by
  refine qext fun t => ?_
  have e : ∀ r q, qPart t ((qSignBar s r * qSign s q) •
      (qu r * qu q * (sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) : ℍ𝔸)) =
        if qMulIdx r q = t then (qSignBar s r * qSign s q * qMulSign r q) •
          sphereConst (𝐌 r) (𝐌 q) else 0 := fun r q => by
    rw [map_zsmul, qu_mul_qu, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, qb_mul_qb,
      TensorProduct.tmul_smul, map_zsmul, qPart_tmul, qCoordL_qb, mul_smul]
    split_ifs <;> simp [mul_assoc]
  simp only [map_sum, e, sphere_coeff_sum]
  rw [Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', qPart_tmul,
    show (1 : ℍ[ℝ]) = qb 0 from rfl, qCoordL_qb]
  by_cases ht : t = 0
  · subst ht; simp
  · simp only [ht, Ne.symm ht, ↓reduceIte, zero_smul]

/-- **The sphere limit of `𝓔_s 𝒩_s`** [ABBDeSS12c, pp. 12–13]:
`lim_{R→0} ∫_{∂B(Y,R)} 𝓔_s(Z − V) 𝒩_s(Z) g(X) dS(X) = ¼ g(Y)` for `g` continuous near `Y`. -/
theorem tendsto_qSphereFlux_diag (s : Fin 4) {h : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼}
    (hYU : Y ∈ U) (hh : ∀ w, ContinuousOn (cliffordCoordinates fun y => qPart w (h y)) U) :
    Tendsto (fun R => qCoord (qSphereFlux Y R s s h)) (𝓝[>] 0)
      (𝓝 (qCoord ((1 / 4 : ℝ) • h Y))) := by
  have e : (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar s r * qSign s q) •
      (qu r * qu q * ((sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * h Y)) = (1 / 4 : ℝ) • h Y := by
    have h4 := congrArg (· * h Y) (sum_sphereConst_eq_four (n := n) s)
    simp only [Finset.sum_mul, smul_mul_assoc, one_mul] at h4
    simp only [mul_assoc] at h4 ⊢
    rw [h4, smul_smul]
    norm_num
  rw [← e]
  exact tendsto_qSphereFlux s s hU hYU hh

/-- **[ABBDeSS12c, p. 13]**: `lim_{R→0} ∑_{s=1}^3 ∫_{∂B(Y,R)} 𝓔_s(Z − V) 𝒩_s(Z) g(X) dS(X) =
¾ g(Y)`. -/
theorem tendsto_qSphereFlux_three_quarters {h : 𝔼 → ℍ𝔸} {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼}
    (hYU : Y ∈ U) (hh : ∀ w, ContinuousOn (cliffordCoordinates fun y => qPart w (h y)) U) :
    Tendsto (fun R => qCoord (qSphereFlux Y R 1 1 h + qSphereFlux Y R 2 2 h +
      qSphereFlux Y R 3 3 h)) (𝓝[>] 0) (𝓝 (qCoord ((3 / 4 : ℝ) • h Y))) := by
  have h1 := tendsto_qSphereFlux_diag 1 hU hYU hh
  have h2 := tendsto_qSphereFlux_diag 2 hU hYU hh
  have h3 := tendsto_qSphereFlux_diag 3 hU hYU hh
  have e : qCoord ((3 / 4 : ℝ) • h Y) = qCoord ((1 / 4 : ℝ) • h Y) +
      qCoord ((1 / 4 : ℝ) • h Y) + qCoord ((1 / 4 : ℝ) • h Y) := by
    simp only [qCoord_smul, ← add_smul]; norm_num
  rw [e]
  simpa only [qCoord_add] using (h1.add h2).add h3


/-! ### The `1/4` formula -/

private theorem qCoord_qBP (r q : Fin 4) (g : 𝔼 → ℍ𝔸) (Y : 𝔼) :
    qCoord (qBP D r q g Y) = fun w => twistBP D (𝐌 r) (𝐌 q) (fun y => qPart w (g y)) Y := by
  funext w
  change 𝔈 (qPart w (qBP D r q g Y)) = _
  rw [qBP, qPart_sum_tmul, LinearEquiv.apply_symm_apply]

private theorem QInt.kernelRight_piece {Y : 𝔼} {R : ℝ} (hR : 0 < R) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) (r q : Fin 4) :
    QInt (volume.restrict (domainInner D \ euclideanBall Y R))
      (fun x => (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) * g x) := fun w => by
  simp only [qPart_tmul_one_mul]
  have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
  have hK := continuousOn_coord_twistRightDirac (𝐌 q) hUY
    ((cliffordContDiffOn_twistFund_sub (𝐌 r) Y).mono fun x hx => hx.2)
  have hc := continuousOn_coord_mul hK ((hg w).continuousOn.mono sdiff_subset)
  have hsub' : closure (domainInner D) \ euclideanBall Y R ⊆ U \ {Y} := fun x hx =>
    ⟨hsub hx.1, fun h => hx.2 (by
      rw [mem_singleton_iff.1 h]
      change euclideanNorm (Y - Y) < R
      simp [euclideanNorm, euclideanNormSq, hR])⟩
  have hi := ((hc.mono hsub').integrableOn_compact (μ := volume)
    ((isCompact_closure_domainInner D).diff (isOpen_euclideanBall Y R))).mono_set
      (sdiff_subset_sdiff_left subset_closure)
  exact hi

/-- **[ABBDeSS12c, p. 13] (the `1/4` formula)**: for `Y ∈ Γ⁺` and `g` of class `C¹` near
`closure Γ⁺`, `lim_{R→0} ∫_{Γ ∖ B(Y,R)} [𝓔₀(Z − V) ∂_{Z₀}] g(X) dV(X)` exists and
`∫_{∂Γ} 𝓔₀ 𝒩₀ g dS − ∫_Γ 𝓔₀ (∂_{Z₀} g) dV − lim_{R→0} ∫_{Γ∖B(Y,R)} [𝓔₀ ∂_{Z₀}] g dV = ¼ g(Y)`. -/
theorem tendsto_quarter_formula {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → ℍ𝔸} (hg : QC1 g U) :
    Tendsto (fun R => qCoord (qInt (volume.restrict (domainInner D \ euclideanBall Y R))
        (fun x => qRightDiracZ 0 (fun y => qKernel 0 (y - Y)) x * g x))) (𝓝[>] 0)
      (𝓝 (qCoord (qInt D.surfaceMeasure (fun ζ => qKernel 0 (𝔢 ζ - Y) * qNormalZ D 0 ζ * g (𝔢 ζ)) -
        qInt (volume.restrict (domainInner D)) (fun x => qKernel 0 (x - Y) * qDiracZ 0 g x) -
          (1 / 4 : ℝ) • g Y))) := by
  have hY' := notMem_domainBoundary_of_mem_domainInner D hY
  have hpiece : ∀ r q, Tendsto (fun R => qCoord (qInt (volume.restrict
      (domainInner D \ euclideanBall Y R)) (fun x => (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) * g x)))
      (𝓝[>] 0) (𝓝 (qCoord (qBP D r q g Y -
        (sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * g Y))) := fun r q => by
    simp only [qCoord_qInt, qCoord_sub, qCoord_qBP, qPart_tmul_one_mul]
    refine tendsto_pi_nhds.2 fun w => ?_
    have h := tendsto_twistBP_inner D (𝐌 r) (𝐌 q) hY hU hsub (hg w)
    rw [sub_right_comm] at h
    simp only [Pi.sub_apply, qCoord, qPart_tmul_one_mul, twistBP]
    exact h
  have hT : ∀ r q, Tendsto (fun R => qCoord ((qSignBar 0 r * qSign 0 q) • (qu r * qu q *
      qInt (volume.restrict (domainInner D \ euclideanBall Y R))
        (fun x => (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) * g x)))) (𝓝[>] 0)
      (𝓝 (qCoord ((qSignBar 0 r * qSign 0 q) • (qu r * qu q * (qBP D r q g Y -
        (sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * g Y))))) := fun r q => by
    have := tendsto_qCoord_map (LinearMap.mulLeft ℝ ((qSignBar 0 r * qSign 0 q) •
      (qu r * qu q))) (hpiece r q)
    simpa only [LinearMap.mulLeft_apply, smul_mul_assoc] using this
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun r _ =>
    tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun q _ => hT r q
  have hsm := hsum.const_smul (1 / 16 : ℝ)
  simp only [← qCoord_sum, ← qCoord_smul] at hsm
  have hlim : (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar 0 r * qSign 0 q) • (qu r * qu q * (qBP D r q g Y -
      (sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * g Y)) =
      qInt D.surfaceMeasure (fun ζ => qKernel 0 (𝔢 ζ - Y) * qNormalZ D 0 ζ * g (𝔢 ζ)) -
        qInt (volume.restrict (domainInner D)) (fun x => qKernel 0 (x - Y) * qDiracZ 0 g x) -
          (1 / 4 : ℝ) • g Y := by
    have e4 : (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar 0 r * qSign 0 q) •
        (qu r * qu q * ((sphereConst (𝐌 r) (𝐌 q) ⊗ₜ (1 : ℍ[ℝ])) * g Y)) = (1 / 4 : ℝ) • g Y := by
      have h4 := congrArg (· * g Y) (sum_sphereConst_eq_four (n := n) 0)
      simp only [Finset.sum_mul, smul_mul_assoc, one_mul] at h4
      simp only [mul_assoc] at h4 ⊢
      rw [h4, smul_smul]
      norm_num
    simp only [qmul_sub', qzsmul_sub', qsum_sub', qsmul_sub']
    rw [← qBdy_sub_qVol D hY' hU hsub hg 0 0, e4]
  rw [← hlim]
  refine hsm.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
  have hP := fun r q => QInt.kernelRight_piece D (Y := Y) hR hU hsub hg r q
  rw [funext fun x => qRightDiracZ_qKernel_mul 0 0 Y x (g x), qInt_smul,
    qInt_finset_sum _ fun r _ => QInt.sum _ fun q _ => QInt.zsmul _
      (by simp only [qu_mul_qu]; exact QInt.mul_left _ (hP r q))]
  congr 2
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [qInt_finset_sum _ fun q _ => QInt.zsmul _
    (by simp only [qu_mul_qu]; exact QInt.mul_left _ (hP r q))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [qInt_zsmul]
  simp only [qu_mul_qu]
  rw [qInt_mul_left _ (hP r q)]

end Limits

/-! ## Proposition 1, Definition 2 and the algebraic identities -/

section Algebra

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n
local notation "ι'" => CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4))

/-- `(∑_r c_r u_r A_r)(∑_q d_q u_q B_q) = ∑_{r,q} c_r d_q u_r u_q A_r B_q` for real `A`, `B`. -/
private theorem sum_qu_tmul_mul_sum_qu_tmul (A B : Fin 4 → 𝔸) (c d : Fin 4 → ℤ) :
    (∑ r, c r • (qu r * (A r ⊗ₜ (1 : ℍ[ℝ])))) * (∑ q, d q • (qu q * (B q ⊗ₜ (1 : ℍ[ℝ])))) =
      ∑ r, ∑ q, (c r * d q) • (qu r * qu q * ((A r * B q) ⊗ₜ (1 : ℍ[ℝ]))) := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
  rw [smul_mul_smul_comm, qu_mul_tmul_comm, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-! ### Proposition 1 -/

private theorem qDiracX_smul_one (q : Fin 4) (φ : 𝔼 → ℝ) (x : 𝔼) :
    qDiracX q (fun y => φ y • (1 : ℍ𝔸)) x =
      twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x ⊗ₜ (1 : ℍ[ℝ]) := by
  have e : ∀ w y, qPart w (φ y • (1 : ℍ𝔸)) = qCoordL w 1 • (φ y • (1 : 𝔸)) := fun w y => by
    rw [map_smul, Algebra.TensorProduct.one_def, qPart_tmul, smul_comm]
  simp only [qDiracX, e, twistDirac_real_smul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
    sum_qCoordL_smul_qb]

private theorem qDiracZ_smul_one_mul_qKernel (s s' : Fin 4) (φ : 𝔼 → ℝ) (x : 𝔼) :
    qDiracZ s (fun y => φ y • (1 : ℍ𝔸)) x * qKernel s' x = (1 / 16 : ℝ) • ∑ r, ∑ q,
      (qSign s r * qSignBar s' q) • (qu r * qu q *
        ((twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 q) x) ⊗ₜ (1 : ℍ[ℝ]))) := by
  rw [qDiracZ, qKernel, smul_mul_assoc]
  simp only [qDiracX_smul_one, qE]
  rw [sum_qu_tmul_mul_sum_qu_tmul]

theorem qInt_tmul_one {α : Type*} [MeasurableSpace α] {μ : Measure α} (A : α → 𝔸)
    (hA : Integrable (fun x => 𝔈 (A x)) μ) :
    qInt μ (fun x => A x ⊗ₜ (1 : ℍ[ℝ])) = rInt μ A ⊗ₜ (1 : ℍ[ℝ]) := by
  have h := qInt_sum_tmul (μ := μ) (ι := Unit) (fun _ => A) (fun _ => 1) fun _ => hA
  simpa using h

/-- **[ABBDeSS12c, Proposition 1] (`𝒟ᵀ𝓔 = δ`)**: for a real test function `φ` (of class `C¹`
with compact support), `∑_c ⟨∂_{Z_{c−a}} 𝓔_{c−b}, φ⟩ = δ_{ab} φ(0)`, the pairing
`⟨∂_{Z_s} 𝓔_{s'}, φ⟩ = −∫ (∂_{Z_s} φ)(X) 𝓔_{s'}(X) dV(X)`. -/
theorem sum_pairing_qDiracZ_qKernel {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ)
    (a b : Fin 4) :
    ∑ c, -qInt volume (fun x => qDiracZ (c - a) (fun y => φ y • (1 : ℍ𝔸)) x * qKernel (c - b) x) =
      if a = b then φ 0 • (1 : ℍ𝔸) else 0 := by
  set T : Fin 4 → Fin 4 → ℍ𝔸 := fun r q =>
    -qInt volume (fun x => (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 q) x) ⊗ₜ
      (1 : ℍ[ℝ])) with hTdef
  have hint : ∀ r q, Integrable (fun x => 𝔈 (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x *
      twistFund (𝐌 q) x)) := fun r q =>
    integrable_twistDirac_testFunction_mul_twistFund (𝐌 q) (𝐌 r) hφ hcs
  have hQ : ∀ r q, QInt volume (fun x => (twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x *
      twistFund (𝐌 q) x) ⊗ₜ (1 : ℍ[ℝ])) := fun r q => by
    have := QInt.of_sum_tmul (μ := volume) (ι := Unit) (A := fun _ x =>
      twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 q) x) (fun _ => 1)
      fun _ => hint r q
    simpa using this
  have hT : ∀ r q, T r q = (-rInt volume (fun x => twistDirac (𝐌 r) (fun y => φ y • (1 : 𝔸)) x *
      twistFund (𝐌 q) x)) ⊗ₜ (1 : ℍ[ℝ]) := fun r q => by
    simp only [hTdef]
    rw [qInt_tmul_one _ (hint r q), TensorProduct.neg_tmul]
  have hd : ∀ r, T r r = φ 0 • (1 : ℍ𝔸) := fun r => by
    rw [hT, rInt, ← map_neg, integral_twistDirac_mul_twistFund_self
      (quatStructure_transpose_mul_self n r) hφ hcs, LinearEquiv.symm_apply_apply,
      Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  have hTs : ∀ r q, r ≠ q → T q r = -T r q := fun r q hrq => by
    rw [hT, hT, ← TensorProduct.neg_tmul, neg_neg]
    congr 1
    have h := integral_twistDirac_mul_twistFund_add (quatStructure_transpose_mul_add n hrq) hφ hcs
    rw [rInt, rInt, ← map_neg, eq_neg_of_add_eq_zero_left h, neg_neg]
  have hpat := quatUnitsQ.sum_patB T (φ 0 • (1 : ℍ𝔸)) hd hTs a b
  have e : ∀ c, -qInt volume (fun x => qDiracZ (c - a) (fun y => φ y • (1 : ℍ𝔸)) x *
      qKernel (c - b) x) = (1 / 16 : ℝ) • ∑ r, ∑ q, (qSign (c - a) r * qSignBar (c - b) q) •
        (qu r * qu q * T r q) := fun c => by
    simp only [qDiracZ_smul_one_mul_qKernel]
    rw [qInt_expand (fun r q => hQ r q), ← qsmul_neg]
    congr 1
    simp only [hTdef, ← qsum_neg, ← qzsmul_neg, ← qmul_neg]
  simp only [e, ← qsmul_sum]
  rw [hpat]
  split_ifs
  · exact qsixteen _
  · simp

/-! ### `𝒟ᵀ𝓔 = 𝓔𝒟ᵀ = O` off the pole -/

/-- `[∂_{X_q} E_r](x − Y)`, the left twisted derivative of the kernel. -/
def kernelLeft (r q : Fin 4) (Y x : 𝔼) : 𝔸 :=
  twistDirac (𝐌 q) (fun y => twistFund (𝐌 r) (y - Y)) x

private theorem qDiracX_qKernel (s q : Fin 4) (Y x : 𝔼) :
    qDiracX q (fun y => qKernel s (y - Y)) x =
      ∑ r, qSignBar s r • (qu r * (kernelLeft r q Y x ⊗ₜ (1 : ℍ[ℝ]))) := by
  simp only [qDiracX, qPart_qKernel, twistDirac_real_smul, qu_mul_tmul_one,
    kernelLeft, TensorProduct.smul_tmul', ← Int.cast_smul_eq_zsmul ℝ]

/-- **[ABBDeSS12c, p. 9]**: `𝒟ᵀ𝓔 = O` off the pole: `∑_c ∂_{Z_{c−a}} 𝓔_{c−b}(Z − V) = 0`. -/
theorem qDiracMatT_qKernel_eq_zero {Y x : 𝔼} (hx : x ≠ Y) (a b : Fin 4) :
    ∑ c, qDiracZ (c - a) (fun y => qKernel (c - b) (y - Y)) x = 0 := by
  have hd : ∀ r, (kernelLeft r r Y x ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸) = 0 := fun r => by
    rw [kernelLeft, twistDirac_comp_sub,
      twistDirac_twistFund_self (quatStructure_transpose_mul_self n r) (sub_ne_zero.2 hx),
      TensorProduct.zero_tmul]
  have hT : ∀ r q, r ≠ q → (kernelLeft r q Y x ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸) =
      -(kernelLeft q r Y x ⊗ₜ (1 : ℍ[ℝ])) := fun r q hrq => by
    rw [← qtmul_neg_one]
    congr 1
    rw [kernelLeft, kernelLeft, twistDirac_comp_sub, twistDirac_comp_sub]
    have h := twistDirac_twistFund_add (quatStructure_transpose_mul_add n hrq) (sub_ne_zero.2 hx)
    exact eq_neg_of_add_eq_zero_left h
  have hpat := quatUnitsQ.sum_patB (fun q r => kernelLeft r q Y x ⊗ₜ (1 : ℍ[ℝ])) 0
    (fun r => hd r) (fun r q hrq => hT r q hrq) a b
  have e : ∀ c, qDiracZ (c - a) (fun y => qKernel (c - b) (y - Y)) x = (1 / 16 : ℝ) •
      ∑ q, ∑ r, (qSign (c - a) q * qSignBar (c - b) r) •
        (qu q * qu r * (kernelLeft r q Y x ⊗ₜ (1 : ℍ[ℝ]))) := fun c => by
    simp only [qDiracZ, qDiracX_qKernel, Finset.mul_sum, mul_smul_comm, Finset.smul_sum,
      smul_smul, ← mul_assoc]
  simp only [e, ← qsmul_sum]
  rw [hpat]
  simp

/-- **[ABBDeSS12c, p. 9]**: `𝓔𝒟ᵀ = O` off the pole: `∑_c [𝓔_{a−c}(Z − V) ∂_{Z_{b−c}}] = 0`. -/
theorem qKernel_qRightDiracMatT_eq_zero {Y x : 𝔼} (hx : x ≠ Y) (a b : Fin 4) :
    ∑ c, qRightDiracZ (b - c) (fun y => qKernel (a - c) (y - Y)) x = 0 := by
  have hd : ∀ r, kernelRight r r Y x ⊗ₜ (1 : ℍ[ℝ]) = (0 : ℍ𝔸) := fun r => by
    rw [kernelRight_self r hx, TensorProduct.zero_tmul]
  have hT : ∀ r q, r ≠ q → (kernelRight q r Y x ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸) =
      -(kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) := fun r q hrq => by
    rw [kernelRight_swap hrq hx, qtmul_neg_one]
  have hpat := quatUnitsQ.sum_patA (fun r q => kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ])) 0 hd hT a b
  have e : ∀ c, qRightDiracZ (b - c) (fun y => qKernel (a - c) (y - Y)) x = (1 / 16 : ℝ) •
      ∑ r, ∑ q, (qSignBar (a - c) r * qSign (b - c) q) •
        (qu r * qu q * (kernelRight r q Y x ⊗ₜ (1 : ℍ[ℝ]))) := fun c => by
    have := qRightDiracZ_qKernel_mul (a - c) (b - c) Y x 1
    simp only [mul_one] at this
    exact this
  simp only [e, ← qsmul_sum]
  rw [hpat]
  simp

/-! ### Definition 2 -/

/-- **[ABBDeSS12c, Definition 2]**: the two systems are equivalent:
`∂_{Z_s} g = 0` (`s = 0..3`) iff `∂_{X_r} g = 0` (`r = 0..3`). -/
theorem isQHMonogenicAt_iff {g : 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQHMonogenicAt g x ↔ ∀ r, qDiracX r g x = 0 := by
  constructor
  · intro h r
    have e1 : ∀ s, (16 : ℝ) • qDiracZ s g x = ∑ q, qSign s q • (qu q * qDiracX q g x) :=
      fun s => by rw [qDiracZ, smul_smul]; norm_num
    have e : ∑ s, qSign s r • ((16 : ℝ) • qDiracZ s g x) = (4 : ℤ) • (qu r * qDiracX r g x) := by
      simp only [e1, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, sum_qSign_mul_qSign, ite_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h' : ∀ s, qDiracZ s g x = 0 := h
    simp only [h', smul_zero, Finset.sum_const_zero] at e
    have h4 : qu r * qDiracX r g x = 0 := by
      have := congrArg (fun z : ℍ𝔸 => (1 / 4 : ℝ) • z) e
      simp only [smul_zero] at this
      rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul] at this
      norm_num at this
      exact this.symm
    have hsq := (quatUnitsQ (m := 4 * n + 4)).u_mul_u_self r
    calc qDiracX r g x = (qMulSign r r * qMulSign r r) • qDiracX r g x := by
          rw [show qMulSign r r * qMulSign r r = 1 by fin_cases r <;> rfl, one_smul]
      _ = qMulSign r r • (qu r * (qu r * qDiracX r g x)) := by
          rw [← mul_assoc, hsq, smul_mul_assoc, one_mul, smul_smul]
      _ = 0 := by rw [h4, mul_zero, smul_zero]
  · intro h s
    simp [qDiracZ, h]


/-- **Monogenic, hence harmonic** [ABBDeSS12c, p. 5]: a q-Hermitean monogenic function on an open
set `Ω` has `∂_X g = 0` on `Ω`, so its parts are monogenic and harmonic on `Ω`. -/
theorem isQHMonogenic_parts_harmonic {g : 𝔼 → ℍ𝔸} {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hg : QC1 g Ω)
    (hmon : ∀ x ∈ Ω, IsQHMonogenicAt g x) (w : Fin 4) :
    SmoothMonogenicOnNhd (fun y => qPart w (g y)) Ω ∧
      InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 fun y => qPart w (g y))
        ((euclideanSpaceEquiv (4 * n + 4)) ⁻¹' Ω) := by
  have hD : Set.EqOn (smoothDirac fun y => qPart w (g y)) 0 Ω := fun x hx => by
    have h := congrArg (qPart w) ((isQHMonogenicAt_iff.1 (hmon x hx)) 0)
    rw [qDiracX, qPart_sum_tmul, map_zero, quatStructure_zero, twistDirac_one] at h
    exact h
  have hm := smoothMonogenicOnNhd_of_cliffordContDiffOn_one (by omega) hΩ (hg w) hD
  exact ⟨hm, hm.harmonicOnNhd hΩ⟩

/-! ### The variables `Z_s` -/

private theorem qX_mul_qX_self (r : Fin 4) (x : 𝔼) :
    qX r x * qX r x = ((-euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) := by
  rw [qX, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
    twistVec_mul_self (quatStructure_transpose_mul_self n r), Algebra.algebraMap_eq_smul_one]

private theorem qX_mul_qX_swap {r q : Fin 4} (hrq : r ≠ q) (x : 𝔼) :
    qX q x * qX r x = -(qX r x * qX q x) := by
  simp only [qX, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← qtmul_neg_one]
  congr 1
  have h := twistVec_mul_add (𝐌 r) (𝐌 q) x
  rw [dotProduct_mulVec_eq_zero (quatStructure_transpose_mul_add n hrq), mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_right h

private theorem aux16 (ρ : ℝ) :
    -((16 : ℤ) • (((-ρ) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) : ℍ𝔸)) = ((16 * ρ) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) := by
  rw [← Int.cast_smul_eq_zsmul ℝ, TensorProduct.smul_tmul', ← TensorProduct.neg_tmul, smul_smul,
    ← neg_smul]
  congr 2
  push_cast
  ring

/-- **[ABBDeSS12c, p. 5]**: `Z₀Z₀† + Z₁Z₁† + Z₂Z₂† + Z₃Z₃† = 16 |X|²`. -/
theorem sum_qZ_mul_qZDagger (x : 𝔼) :
    ∑ s, qZ s x * qZDagger s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) := by
  have h := quatUnitsQ.sum_patB (fun r q => qX r x * qX q x)
    (((-euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ])) (fun r => qX_mul_qX_self r x)
    (fun r q hrq => qX_mul_qX_swap hrq x) 0 0
  simp only [sub_zero, ↓reduceIte] at h
  have e : ∀ s, qZ s x * qZDagger s x = -∑ r, ∑ q, (qSign s r * qSignBar s q) •
      (qu r * qu q * (qX r x * qX q x)) := fun s => by
    simp only [qZ, qZDagger, qX, qmul_neg]
    rw [sum_qu_tmul_mul_sum_qu_tmul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp only [e, qsum_neg, h]
  exact aux16 _

/-- **[ABBDeSS12c, p. 5]**: `Z₀†Z₀ + Z₁†Z₁ + Z₂†Z₂ + Z₃†Z₃ = 16 |X|²`. -/
theorem sum_qZDagger_mul_qZ (x : 𝔼) :
    ∑ s, qZDagger s x * qZ s x = ((16 * euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ]) := by
  have h := quatUnitsQ.sum_patA (fun r q => qX r x * qX q x)
    (((-euclideanNormSq x) • (1 : 𝔸)) ⊗ₜ (1 : ℍ[ℝ])) (fun r => qX_mul_qX_self r x)
    (fun r q hrq => qX_mul_qX_swap hrq x) 0 0
  simp only [↓reduceIte] at h
  rw [sum_sub_left (f := fun c => ∑ r, ∑ q, (qSignBar c r * qSign c q) •
    (qu r * qu q * (qX r x * qX q x)))] at h
  have e : ∀ s, qZDagger s x * qZ s x = -∑ r, ∑ q, (qSignBar s r * qSign s q) •
      (qu r * qu q * (qX r x * qX q x)) := fun s => by
    simp only [qZ, qZDagger, qX]
    rw [qneg_mul, sum_qu_tmul_mul_sum_qu_tmul]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  simp only [e, qsum_neg, h]
  exact aux16 _

/-! ### The Hermitean conjugation -/

/-- The quaternion conjugation `q ↦ q̄`, real-linear. -/
def quatStarL : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] where
  toFun := star
  map_add' := star_add
  map_smul' c q := by ext <;> simp

/-- **The quaternionic Hermitean conjugation** `λ† = ∑_A ē_A λ̄_A` [ABBDeSS12c, p. 3]: Clifford
conjugation on `ℝ_{0,m}`, quaternion conjugation on `ℍ`. -/
def qDagger : ℍ𝔸 →ₗ[ℝ] ℍ𝔸 := TensorProduct.map cliffordConj quatStarL

/-- `(a ⊗ p)† = ā ⊗ p̄`. -/
theorem qDagger_tmul (a : 𝔸) (p : ℍ[ℝ]) :
    qDagger (a ⊗ₜ p : ℍ𝔸) = cliffordConj a ⊗ₜ star p := rfl

/-- The conjugate of a unit: `q̄_b = ±q_b`, the sign `σ(0, q)`. -/
theorem star_qb (q : Fin 4) : star (qb q) = qSignBar 0 q • qb q := by
  fin_cases q <;> ext <;> simp [qb, QuatUnits.u, quatUnitsH, quatI, quatJ, qSignBar, qSign]

/-- **`Z_s† = (Z_s)†`**: the dagger of `Z_s = X₀ ± iX₁ ± jX₂ ± kX₃` is `−X₀ ± iX₁ ± jX₂ ± kX₃`. -/
private theorem qPart_qZDagger (s w : Fin 4) (x : 𝔼) :
    qPart w (qZDagger s x) = -((qSignBar s w : ℝ) • twistVec (𝐌 w) x) := by
  simp only [qZDagger, qX, qu_mul_tmul_one, map_neg, map_sum, map_zsmul, qPart_tmul, qCoordL_qb,
    ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  rw [Int.cast_smul_eq_zsmul]

/-- `σ(s, w) = ε(s, w) σ(0, w)`. -/
theorem qSignBar_eq_mul : ∀ s w : Fin 4, qSignBar s w = qSign s w * qSignBar 0 w := by
  decide

/-- `Z_s†` is the Hermitean conjugate of `Z_s`. -/
theorem qDagger_qZ (s : Fin 4) (x : 𝔼) : qDagger (qZ s x) = qZDagger s x := by
  refine qext fun w => ?_
  rw [qPart_qZDagger]
  simp only [qZ, qX, qu_mul_tmul_one, map_sum, map_zsmul, qDagger_tmul, star_qb, twistVec,
    cliffordConj_ι, TensorProduct.tmul_smul, qPart_tmul, qCoordL_qb, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [qSignBar_eq_mul s w]
  simp only [smul_neg, smul_smul, neg_inj]
  rw [Int.cast_smul_eq_zsmul]

/-- **[ABBDeSS12c, p. 5]**: `𝓔_s(Z) = Z_s† / (a_{4n} |Z|^{4n})`. -/
theorem qKernel_eq_qZDagger (s : Fin 4) (x : 𝔼) :
    qKernel s x = ((sphereArea (4 * n + 4))⁻¹ * (euclideanNorm x ^ (4 * n + 4))⁻¹) •
      qZDagger s x := by
  refine qext fun w => ?_
  rw [map_smul, qPart_qZDagger, qPart_qKernel, twistFund_eq,
    euclideanNormSq_rpow_neg_natCast_div_two, smul_neg, smul_smul, smul_smul, ← neg_smul]
  congr 1
  ring


/-! ### The Witt basis -/

/-- The generator `e_{4l+t+1}` of `ℝ_{0,4n}`. -/
def qe (l : Fin (n + 1)) (t : Fin 4) : 𝔸 := ι' (standardBasisVector (quatIndex n (l, t)))

/-- **The quaternionic Witt basis** [ABBDeSS12c, Definition 1]: `f_l = e₁ − ie₂ − je₃ − ke₄`,
`f_l^α = e₁ − ie₂ + je₃ + ke₄`, `f_l^β = e₁ + ie₂ − je₃ + ke₄`, `f_l^γ = e₁ + ie₂ + je₃ − ke₄` on
the `l`-th block (`s = 0, 1, 2, 3`). -/
def wittF (s : Fin 4) (l : Fin (n + 1)) : ℍ𝔸 :=
  ∑ t, qSignBar s t • (qu t * (qe l t ⊗ₜ (1 : ℍ[ℝ])))

/-- `f_l = e_{4l−3} − i e_{4l−2} − j e_{4l−1} − k e_{4l}`. -/
theorem wittF_zero (l : Fin (n + 1)) :
    wittF 0 l = qe l 0 ⊗ₜ 1 - qu 1 * (qe l 1 ⊗ₜ 1) - qu 2 * (qe l 2 ⊗ₜ 1) -
      qu 3 * (qe l 3 ⊗ₜ 1) := by
  simp [wittF, Fin.sum_univ_four, qSignBar, qSign, sub_eq_add_neg, add_assoc]

/-- `X_r = ∑_l ∑_t (∑_{t'} (B_r)_{tt'} x_{4l+t'}) e_{4l+t}` [ABBDeSS12c, p. 4]. -/
theorem twistVec_quatStructure (r : Fin 4) (x : 𝔼) :
    twistVec (𝐌 r) x = ∑ l, ∑ t, (∑ t', (quatBlockZ r t t' : ℝ) * x (quatIndex n (l, t'))) •
      qe l t := by
  rw [twistVec, ι_eq_sum_smul_generator, ← Fintype.sum_equiv (quatIndex n) _ _ fun _ => rfl,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun t _ => ?_
  congr 1
  rw [Matrix.mulVec, dotProduct, ← Fintype.sum_equiv (quatIndex n) _ _ fun _ => rfl,
    Fintype.sum_prod_type, Finset.sum_eq_single l]
  · simp [quatStructure_apply]
  · intro l' _ hl'
    simp [quatStructure_apply, Ne.symm hl']
  · simp

private theorem witt_quaternion : ∀ (s t : Fin 4) (xs : Fin 4 → ℝ),
    (qSignBar s t : ℝ) • (qb t * ∑ t', ((qSign s t' : ℝ) * xs t') • qb t') =
      ∑ q, ((qSign s q : ℝ) * ∑ t', (quatBlockZ q t t' : ℝ) * xs t') • qb q := by
  intro s t xs
  fin_cases s <;> fin_cases t <;> ext <;>
    simp [qb, QuatUnits.u, quatUnitsH, quatI, quatJ, Fin.sum_univ_four, qSign, qSignBar,
      quatBlockZ]

/-- **[ABBDeSS12c, p. 5]**: `Z₀ = ∑_l f_l (x_{4l−3} + i x_{4l−2} + j x_{4l−1} + k x_{4l})`,
`Z₁ = ∑_l f_l^α (x_{4l−3} + i x_{4l−2} − j x_{4l−1} − k x_{4l})`,
`Z₂ = ∑_l f_l^β (x_{4l−3} − i x_{4l−2} + j x_{4l−1} − k x_{4l})`,
`Z₃ = ∑_l f_l^γ (x_{4l−3} − i x_{4l−2} − j x_{4l−1} + k x_{4l})`. -/
theorem qZ_eq_sum_wittF (s : Fin 4) (x : 𝔼) :
    qZ s x = ∑ l, wittF s l *
      ((1 : 𝔸) ⊗ₜ ∑ t, ((qSign s t : ℝ) * x (quatIndex n (l, t))) • qb t) := by
  refine qext fun w => ?_
  have e1 : qPart w (qZ s x) = (qSign s w : ℝ) • twistVec (𝐌 w) x := by
    simp only [qZ, qX, qu_mul_tmul_one, map_sum, map_zsmul, qPart_tmul, qCoordL_qb, ite_smul,
      one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Int.cast_smul_eq_zsmul]
  have e2 : ∀ l, qPart w (wittF s l *
      ((1 : 𝔸) ⊗ₜ ∑ t, ((qSign s t : ℝ) * x (quatIndex n (l, t))) • qb t)) =
        ∑ t, qCoordL w ((qSignBar s t : ℝ) • (qb t * ∑ t', ((qSign s t' : ℝ) *
          x (quatIndex n (l, t'))) • qb t')) • qe l t := fun l => by
    simp only [wittF, qu_mul_tmul_one, Finset.sum_mul, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sum, map_zsmul, qPart_tmul, map_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  rw [e1, map_sum]
  simp only [e2, witt_quaternion, map_sum, map_smul, qCoordL_qb, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, twistVec_quatStructure,
    Finset.smul_sum, smul_smul]


/-! ### The norm of `ℍ_{4n}` -/

private theorem qCoordL_zero (p : ℍ[ℝ]) : qCoordL 0 p = p.re := by simp [qCoordL]

private theorem re_qb_mul_star_qb : ∀ v w : Fin 4,
    (qb v * star (qb w)).re = if v = w then 1 else 0 := by
  intro v w
  fin_cases v <;> fin_cases w <;> simp [qb, QuatUnits.u, quatUnitsH, quatI, quatJ]

/-- **The scalar part** `[λ]₀` of `λ ∈ ℍ_{4n}`: the scalar part of `ℝ_{0,4n}` of its real
quaternion part. -/
def qScalar (x : ℍ𝔸) : ℝ := cliffordScalarCoord (4 * n + 4) (qPart 0 x)

/-- **The quaternion coefficient** `λ_A ∈ ℍ` of `e_A` in `λ = ∑_A e_A λ_A`. -/
def qCoeff (A : Finset (Fin (4 * n + 4))) (x : ℍ𝔸) : ℍ[ℝ] :=
  ⟨𝔈 (qPart 0 x) A, 𝔈 (qPart 1 x) A, 𝔈 (qPart 2 x) A, 𝔈 (qPart 3 x) A⟩

/-- The real quaternion part of `λλ†` is `∑_w λ_w λ̄_w`. -/
private theorem qPart_zero_mul_qDagger (x : ℍ𝔸) :
    qPart 0 (x * qDagger x) = ∑ w, qPart w x * cliffordConj (qPart w x) := by
  have e : x * qDagger x = ∑ v, ∑ w, (qPart v x * cliffordConj (qPart w x)) ⊗ₜ
      (qb v * star (qb w)) := by
    conv_lhs => rw [eq_sum_qPart x]
    simp only [map_sum, qDagger_tmul, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
  rw [e]
  simp only [map_sum, qPart_tmul, qCoordL_zero, re_qb_mul_star_qb, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **[ABBDeSS12c, p. 3]**: `[λλ†]₀ = ∑_A |λ_A|²`, the paper's `|λ|` (a squared norm). -/
theorem qScalar_mul_qDagger (x : ℍ𝔸) :
    qScalar (x * qDagger x) = ∑ A, Quaternion.normSq (qCoeff A x) := by
  rw [qScalar, qPart_zero_mul_qDagger, map_sum]
  have h : ∀ a : 𝔸, cliffordScalarCoord (4 * n + 4) (a * cliffordConj a) =
      ∑ A, 𝔈 a A ^ 2 := fun a => by
    rw [cliffordScalarCoord_mul_comm, cliffordScalarCoord_cliffordConj_mul]
    simp [sq, euclideanCliffordCoordinateEquiv]
  simp only [h, Quaternion.normSq_def', qCoeff, Fin.sum_univ_four]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

/-! ### The `ℍ`-involutions -/

/-- `e₁ ↔ i`, `e₂ ↔ j`, `e₁e₂ ↔ k` under `ℍ ≅ ℝ_{0,2}`: `q = x₀ + x₁e₁ + x₂e₂ + x₃e₁e₂`. -/
private theorem cliffordQuaternionEquiv_symm (q : ℍ[ℝ]) : cliffordQuaternionEquiv.symm q =
    q.re • (1 : EuclideanCliffordAlgebra 2) +
      q.imI • CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 0 1) +
      q.imJ • CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 1 1) +
      q.imK • (CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 0 1) *
        CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 1 1)) := by
  rw [AlgEquiv.symm_apply_eq]
  simp only [map_add, map_smul, map_one, map_mul, cliffordQuaternionEquiv_ι]
  ext <;> simp

/-- The `ℍ`-involution `q^α = x₀ + ix₁ − jx₂ − kx₃` [ABBDeSS12c, p. 2]. -/
def quatAlpha (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, q.imI, -q.imJ, -q.imK⟩

/-- The `ℍ`-involution `q^β = x₀ − ix₁ + jx₂ − kx₃` [ABBDeSS12c, p. 2]. -/
def quatBeta (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, -q.imI, q.imJ, -q.imK⟩

/-- The main `ℍ`-involution `q^γ = x₀ − ix₁ − jx₂ + kx₃` [ABBDeSS12c, p. 2]. -/
def quatGamma (q : ℍ[ℝ]) : ℍ[ℝ] := ⟨q.re, -q.imI, -q.imJ, q.imK⟩

/-- **[ABBDeSS12c, p. 2]**: under `ℍ ≅ ℝ_{0,2}`, the Clifford conjugation is the `ℍ`-conjugation
`q̄ = x₀ − ix₁ − jx₂ − kx₃`. -/
theorem cliffordQuaternionEquiv_cliffordConj (q : ℍ[ℝ]) :
    cliffordQuaternionEquiv (cliffordConj (cliffordQuaternionEquiv.symm q)) = star q := by
  rw [cliffordQuaternionEquiv_symm]
  simp only [map_add, map_smul, cliffordConj_one, cliffordConj_mul, cliffordConj_ι, map_one,
    map_mul, map_neg, cliffordQuaternionEquiv_ι]
  ext <;> simp

/-- **[ABBDeSS12c, p. 2]**: under `ℍ ≅ ℝ_{0,2}`, the main involution is
`q^γ = x₀ − ix₁ − jx₂ + kx₃`. -/
theorem cliffordQuaternionEquiv_involute (q : ℍ[ℝ]) :
    cliffordQuaternionEquiv (CliffordAlgebra.involute (cliffordQuaternionEquiv.symm q)) =
      quatGamma q := by
  rw [cliffordQuaternionEquiv_symm]
  simp only [map_add, map_smul, map_one, map_mul, CliffordAlgebra.involute_ι, map_neg,
    cliffordQuaternionEquiv_ι]
  ext <;> simp [quatGamma]

end Algebra

end CliffordAnalysis
