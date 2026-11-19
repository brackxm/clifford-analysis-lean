/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.MatrixSkolemNoether
public import CliffordAnalysis.Euclidean.WeylSpinor
public import CliffordAnalysis.Euclidean.Periodicity
public import ClassicalAnalysis.Algebra.RealQuaternionicStructure

/-!
# Majorana spinors

[DSS92, I.4.5.1, pp. 100–102]: a real (quaternionic) structure on the Dirac spinors `S_{2m}` is an
antilinear `J` with `J² = 1` (`J² = −1`) commuting with `Cl_{0,2m}` (`IsSpinorRealStructure`,
`IsSpinorQuaternionicStructure`). A real structure exists whenever `Cl_{0,2m}` has a real matrix
model `ρ : Cl_{0,2m} → ℝ(n)`, `#n = 2^m` (`exists_isSpinorRealStructure`): the Skolem–Noether
theorem (`ClassicalAnalysis/Algebra/MatrixSkolemNoether.lean`) gives a bijective `P` with `ρ_ℂ(x) P = P γ(x)`, and
`J v = P⁻¹ \overline{P v}` commutes with `γ`, `ρ` being real; the transfer of an antilinear `J₀`
through `P` is `exists_antilinear_transfer`, shared with the quaternionic case. By periodicity
`Cl_{0,8k+6} ≅ ℝ(8 · 16ᵏ)` and `Cl_{0,8k+8} ≅ ℝ(16ᵏ⁺¹)` (`Euclidean/Periodicity.lean`), so the
Majorana spinors exist for `2m ≡ 0, 6 (mod 8)` (`exists_isSpinorRealStructure_of_mod`), the
source's `η = q − p` for `Cl_{0,2m}`. Real and quaternionic structures exclude each other
(`not_isSpinorQuaternionicStructure`): `J K` is linear and commutes with `ℂ_{2m}`, a scalar `λ` by
Schur's lemma, so `K² = |λ|²`; hence there is no quaternionic structure for `2m ≡ 0, 6 (mod 8)`
(`not_isSpinorQuaternionicStructure_of_mod`).

For `2m ≡ 2, 4 (mod 8)` periodicity makes `Cl_{0,2m}` a quaternionic matrix algebra, `ℍ(16ᵏ)` or
`ℍ(2 · 16ᵏ)` from `Cl_{0,2} ≅ ℍ` and `Cl_{0,4} ≅ ℍ(2)`; read in `ℂ(2n)` through `ℍ → ℂ(2)`
(`quaternionBlockHom`) it commutes with the blockwise `(z, w) ↦ (−w̄, z̄)` (`quaternionJ`), which
Skolem–Noether carries to a quaternionic structure on `S_{2m}`
(`exists_isSpinorQuaternionicStructure`, `exists_isSpinorQuaternionicStructure_of_mod`), so there
are no Majorana spinors there (`not_isSpinorRealStructure_of_mod`). Hence Majorana spinors exist
exactly for `2m ≡ 0, 6 (mod 8)` and quaternionic structures exactly for `2m ≡ 2, 4 (mod 8)`
(`exists_isSpinorRealStructure_iff`, `exists_isSpinorQuaternionicStructure_iff`), the source's
table for `η = 2m`.

An antilinear `J` commuting with `Cl_{0,2m}` satisfies `J θ = (−1)^m θ J` for the chirality
`θ = i^m γ_N` (`antilinear_diracChirality`), so for `m` even it preserves the Weyl spinors `S^±`:
Majorana–Weyl spinors for `2m ≡ 0 (mod 8)` and quaternionic Weyl spinors for `2m ≡ 4 (mod 8)`
(`exists_isSpinorRealStructure_weyl`, `exists_isSpinorQuaternionicStructure_weyl`)
[DSS92, I.4.5.2, (i)–(ii)]; for `m` odd it exchanges them (`antilinear_mem_weylSpinor_neg`), and
then `S⁺` carries no real or quaternionic structure commuting with the even part
(`not_exists_weylSpinor_structure`) [DSS92, I.4.5.2, (iii)]: composed with a structure of `S_{2m}`
it would be a nonzero intertwiner `S⁺ → S⁻` of the even part.

Through the general theory of `ClassicalAnalysis/Algebra/RealQuaternionicStructure.lean` [DSS92,
I.4.1]: the Majorana
spinors `Re S_{2m} = {Jv = v}` are a real form of `S_{2m}`, of real dimension `2^m`
(`finrank_majoranaSpinor`), stable under `Cl_{0,2m}` (`cliffordComplexGenHom_mulVec_mem_majoranaSpinor`);
a quaternionic structure makes `S_{2m}` a vector space over `ℍ`, so `m ≥ 1`
(`ne_zero_of_isSpinorQuaternionicStructure`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix TensorProduct

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-- A **real structure** on `S_{2m} = ℂ^{2^m}` commuting with `Cl_{0,2m}`: an antilinear involution
`J` with `J(γ(x) v) = γ(x) J v` for every real Clifford number `x` [DSS92, I.4.5.1, p. 100]. -/
structure IsSpinorRealStructure (J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ) : Prop where
  map_add : ∀ v w, J (v + w) = J v + J w
  map_smul : ∀ (c : ℂ) v, J (c • v) = star c • J v
  involutive : ∀ v, J (J v) = v
  commute : ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
    J (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ J v

/-- A **quaternionic structure** on `S_{2m}` commuting with `Cl_{0,2m}`: as a real structure, but
with `J² = −1` [DSS92, I.4.5.1, p. 100]. -/
structure IsSpinorQuaternionicStructure (J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ) : Prop where
  map_add : ∀ v w, J (v + w) = J v + J w
  map_smul : ∀ (c : ℂ) v, J (c • v) = star c • J v
  square : ∀ v, J (J v) = -v
  commute : ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
    J (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ J v

theorem star_map_ofReal_mulVec {n : Type*} [Fintype n] (M : Matrix n n ℝ) (w : n → ℂ) :
    star ((M.map (↑) : Matrix n n ℂ) *ᵥ w) = (M.map (↑) : Matrix n n ℂ) *ᵥ star w := by
  funext p
  simp [Matrix.mulVec, dotProduct, star_sum, mul_comm]

/-- **Transfer of an antilinear structure by Skolem–Noether**: if `ρ : Cl_{0,2m} → ℂ(n)`,
`#n = 2^m`, commutes with an antilinear `J₀` on `ℂⁿ` with `J₀² = σ`, then `S_{2m}` carries an
antilinear `J` with `J² = σ` commuting with `γ`: `ρ_ℂ(x) P = P γ(x)` for a bijective `P`
(`exists_bijective_mul_eq`) and `J v = P⁻¹ J₀ (P v)`. -/
theorem exists_antilinear_transfer {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 2 ^ m) (ρ : EuclideanCliffordAlgebra (2 * m) →ₐ[ℝ] Matrix n n ℂ)
    (J₀ : (n → ℂ) → n → ℂ) (h0add : ∀ v w, J₀ (v + w) = J₀ v + J₀ w)
    (h0smul : ∀ (c : ℂ) v, J₀ (c • v) = star c • J₀ v) {σ : ℂ}
    (h0sq : ∀ v, J₀ (J₀ v) = σ • v) (h0comm : ∀ x v, J₀ (ρ x *ᵥ v) = ρ x *ᵥ J₀ v) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, (∀ v w, J (v + w) = J v + J w) ∧
      (∀ (c : ℂ) v, J (c • v) = star c • J v) ∧ (∀ v, J (J v) = σ • v) ∧
      ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
        J (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ J v := by
  set ρC : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m) →ₐ[ℂ] Matrix n n ℂ :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ _) ρ fun z _ => Algebra.commute_algebraMap_left z _
  have hρC : ∀ x, ρC (1 ⊗ₜ x) = ρ x := fun x => by
    rw [show ρC (1 ⊗ₜ x) = _ from Algebra.TensorProduct.lift_tmul _ _ _ _ _, map_one, one_mul]
  have : Nonempty n := Fintype.card_pos_iff.mp (by rw [hcard]; positivity)
  obtain ⟨P, hP, hPB⟩ := exists_bijective_mul_eq (by rw [Fintype.card_fin, hcard])
    (ρC.comp (complexCliffordEquiv m).symm.toAlgHom)
    ((injective_of_complexClifford ρC).comp (complexCliffordEquiv m).symm.injective)
  have hγ : ∀ x, ρ x * P = P * cliffordComplexGenHom m x := fun x => by
    have := hPB (cliffordComplexGenHom m x)
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at this
    rwa [complexCliffordEquiv_symm_cliffordComplexGenHom, hρC] at this
  set e := LinearEquiv.ofBijective (Matrix.toLin' P)
    ⟨fun x y h => hP.1 (by rwa [Matrix.toLin'_apply, Matrix.toLin'_apply] at h), fun y => by
      obtain ⟨x, hx⟩ := hP.2 y
      exact ⟨x, by rwa [Matrix.toLin'_apply]⟩⟩
  have he : ∀ v, e v = P *ᵥ v := fun v => rfl
  refine ⟨fun v => e.symm (J₀ (e v)), fun v w => ?_, fun c v => ?_, fun v => ?_, fun x v => ?_⟩
  · simp only [map_add, h0add]
  · dsimp only
    rw [map_smul, h0smul, map_smul]
  · simp only [LinearEquiv.apply_symm_apply, h0sq, map_smul, LinearEquiv.symm_apply_apply]
  · dsimp only
    have key : ∀ w, P *ᵥ (cliffordComplexGenHom m x *ᵥ w) = ρ x *ᵥ (P *ᵥ w) :=
      fun w => by rw [mulVec_mulVec, ← hγ, ← mulVec_mulVec]
    rw [LinearEquiv.symm_apply_eq, he, he, key, key, h0comm, ← he (e.symm _),
      LinearEquiv.apply_symm_apply, he]

/-- **A real matrix model of `Cl_{0,2m}` gives a real structure on `S_{2m}`** [DSS92, I.4.5.1,
p. 101]: for `ρ : Cl_{0,2m} → ℝ(n)`, `#n = 2^m`, injective as `ℂ_{2m}` is simple, the Skolem–Noether
theorem relates its
complexification to `γ` by a bijective `P`, and `J v = P⁻¹ \\overline{P v}` commutes with `γ`, `ρ`
being real. -/
theorem exists_isSpinorRealStructure {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n = 2 ^ m) (ρ : EuclideanCliffordAlgebra (2 * m) →ₐ[ℝ] Matrix n n ℝ) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorRealStructure J := by
  obtain ⟨J, h1, h2, h3, h4⟩ := exists_antilinear_transfer hcard
    ((AlgHom.mapMatrix (Algebra.ofId ℝ ℂ)).comp ρ) star (fun v w => star_add v w)
    (fun c w => funext fun p => by simp) (σ := 1) (fun v => by rw [star_star, one_smul])
    (fun x v => star_map_ofReal_mulVec (ρ x) v)
  exact ⟨J, ⟨h1, h2, fun v => by rw [h3, one_smul], h4⟩⟩

/-- **Majorana spinors exist for `2m ≡ 0, 6 (mod 8)`** [DSS92, I.4.5.1, Theorem, p. 101]: there
`Cl_{0,2m}` is a real matrix algebra, `ℝ(8 · 16ᵏ)` for `2m = 8k + 6` (`cliffordSixMod8Equiv`) and
`ℝ(16ᵏ⁺¹)` for `2m = 8k + 8`, so `S_{2m}` has a real structure commuting with `Cl_{0,2m}`. -/
theorem exists_isSpinorRealStructure_of_mod (hm : m % 4 = 0 ∨ m % 4 = 3) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorRealStructure J := by
  rcases hm with h0 | h3
  · obtain _ | m' := m
    · exact exists_isSpinorRealStructure (n := Fin 1) (by simp)
        ((Algebra.ofId ℝ _).comp (CliffordAlgebra.lift _ ⟨0, fun v => by
          have hv : v = 0 := funext fun i => absurd i.2 (by simp)
          rw [hv]
          simp⟩))
    · obtain ⟨k, hk⟩ : ∃ k, m' + 1 = 4 * k + 4 := ⟨(m' + 1) / 4 - 1, by omega⟩
      rw [hk]
      refine exists_isSpinorRealStructure (n := Fin (16 ^ k) × SixteenIndex) ?_
        (((cliffordPeriodicityPowEquiv k 8).trans
          ((AlgEquiv.mapMatrix cliffordEightMatrixEquiv).trans
            (compAlgEquiv _ _ _ ℝ))).toAlgHom.comp
          (euclideanCliffordCongr (by ring : 2 * (4 * k + 4) = 8 * k + 8)).toAlgHom)
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [pow_succ, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_succ]
      ring
  · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 3 := ⟨m / 4, by omega⟩
    subst hk
    refine exists_isSpinorRealStructure (n := Fin (16 ^ k) × (Fin 2 × Fin 2 × Fin 2)) ?_
      ((cliffordSixMod8Equiv k).toAlgHom.comp
        (euclideanCliffordCongr (by ring : 2 * (4 * k + 3) = 8 * k + 6)).toAlgHom)
    simp only [Fintype.card_prod, Fintype.card_fin]
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    ring

/-! ### Quaternionic structures -/

/-- Quaternionic matrices as complex ones, each entry `q` a block `[[a + bi, c + di],
[−c + di, a − bi]]`. -/
def quaternionBlockHom (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n (Quaternion ℝ) →ₐ[ℝ] Matrix (n × Fin 2) (n × Fin 2) ℂ :=
  (compAlgEquiv n (Fin 2) ℂ ℝ).toAlgHom.comp (AlgHom.mapMatrix quaternionToComplexMatrix)

/-- The standard quaternionic structure `(z, w) ↦ (−w̄, z̄)` on each block. -/
def quaternionJ {n : Type*} (v : n × Fin 2 → ℂ) : n × Fin 2 → ℂ :=
  fun p => if p.2 = 0 then -star (v (p.1, 1)) else star (v (p.1, 0))

theorem quaternionJ_quaternionBlockHom_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n (Quaternion ℝ)) (v : n × Fin 2 → ℂ) :
    quaternionJ (quaternionBlockHom n Q *ᵥ v) = quaternionBlockHom n Q *ᵥ quaternionJ v := by
  have e00 : ∀ q : Quaternion ℝ, quaternionToComplexMatrix q 0 0 = ⟨q.re, q.imI⟩ := fun q => rfl
  have e01 : ∀ q : Quaternion ℝ, quaternionToComplexMatrix q 0 1 = ⟨q.imJ, q.imK⟩ := fun q => rfl
  have e10 : ∀ q : Quaternion ℝ, quaternionToComplexMatrix q 1 0 = ⟨-q.imJ, q.imK⟩ := fun q => rfl
  have e11 : ∀ q : Quaternion ℝ, quaternionToComplexMatrix q 1 1 = ⟨q.re, -q.imI⟩ := fun q => rfl
  have hb : ∀ i a j b, quaternionBlockHom n Q (i, a) (j, b) =
      quaternionToComplexMatrix (Q i j) a b := fun _ _ _ _ => rfl
  funext ⟨i, a⟩
  rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;>
  · simp only [quaternionJ, hb, e00, e01, e10, e11, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, star_sum,
      star_add, star_mul', neg_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    apply Complex.ext <;> simp <;> ring

/-- **A quaternionic matrix model of `Cl_{0,2m}` gives a quaternionic structure on `S_{2m}`**
[DSS92, I.4.5.1, p. 101]: `ρ : Cl_{0,2m} → ℍ(n)`, `2 #n = 2^m`, read in `ℂ(2n)` block by block,
commutes with the blockwise `(z, w) ↦ (−w̄, z̄)`, carried to `S_{2m}` by the Skolem–Noether
theorem. -/
theorem exists_isSpinorQuaternionicStructure {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : Fintype.card n * 2 = 2 ^ m)
    (ρ : EuclideanCliffordAlgebra (2 * m) →ₐ[ℝ] Matrix n n (Quaternion ℝ)) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorQuaternionicStructure J := by
  have hcard' : Fintype.card (n × Fin 2) = 2 ^ m := by
    rw [Fintype.card_prod, Fintype.card_fin, hcard]
  obtain ⟨J, h1, h2, h3, h4⟩ := exists_antilinear_transfer hcard' ((quaternionBlockHom n).comp ρ)
    quaternionJ (fun v w => funext fun p => by
      simp only [quaternionJ, Pi.add_apply, star_add]
      split_ifs <;> ring)
    (fun c v => funext fun p => by
      simp only [quaternionJ, Pi.smul_apply, smul_eq_mul, star_mul']
      split_ifs <;> ring) (σ := -1)
    (fun v => funext fun p => by
      obtain ⟨i, a⟩ := p
      rcases Fin.exists_fin_two.mp ⟨a, rfl⟩ with rfl | rfl <;> simp [quaternionJ])
    (fun x v => quaternionJ_quaternionBlockHom_mulVec (ρ x) v)
  exact ⟨J, ⟨h1, h2, fun v => by rw [h3, neg_one_smul], h4⟩⟩

/-- **Real and quaternionic structures exclude each other** [DSS92, I.4.5.1, Theorem, p. 101]:
`J K` is linear and commutes with `ℂ_{2m}`, so it is a scalar `λ` (Schur), `K = λ̄ J`, and
`K² = |λ|² ≠ −1`. -/
theorem not_isSpinorQuaternionicStructure {J K : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hJ : IsSpinorRealStructure J) : ¬IsSpinorQuaternionicStructure K := by
  intro hK
  set L : (Fin (2 ^ m) → ℂ) →ₗ[ℂ] Fin (2 ^ m) → ℂ :=
    { toFun := fun v => J (K v)
      map_add' := fun v w => by rw [hK.map_add, hJ.map_add]
      map_smul' := fun c v => by rw [hK.map_smul, hJ.map_smul, star_star]; rfl }
  have hcomm : ∀ x : EuclideanCliffordAlgebra (2 * m),
      Commute (cliffordComplexGenHom m x) (LinearMap.toMatrix' L) := fun x => by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec]
    change cliffordComplexGenHom m x *ᵥ J (K v) = J (K (cliffordComplexGenHom m x *ᵥ v))
    rw [hK.commute, hJ.commute]
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute hcomm
  have hL : ∀ v, J (K v) = c • v := fun v => by
    have := congrArg (· *ᵥ v) hc
    simpa [LinearMap.toMatrix'_mulVec, L, smul_mulVec, one_mulVec] using this
  have hKv : ∀ v, K v = star c • J v := fun v => by
    rw [← hJ.involutive (K v), hL, hJ.map_smul]
  set v : Fin (2 ^ m) → ℂ := Pi.single ⟨0, by positivity⟩ 1
  have h := hK.square v
  rw [hKv v, hK.map_smul, star_star, hKv (J v), hJ.involutive, smul_smul] at h
  have h0 := congrFun h ⟨0, by positivity⟩
  simp only [Pi.smul_apply, Pi.neg_apply, v, Pi.single_eq_same, smul_eq_mul, mul_one] at h0
  have h1 := congrArg Complex.re h0
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.neg_re, Complex.one_re] at h1
  nlinarith [sq_nonneg c.re, sq_nonneg c.im]

/-- For `2m ≡ 0, 6 (mod 8)` the Dirac spinors have no quaternionic structure commuting with
`Cl_{0,2m}` [DSS92, I.4.5.1, Theorem, p. 101]. -/
theorem not_isSpinorQuaternionicStructure_of_mod (hm : m % 4 = 0 ∨ m % 4 = 3)
    (K : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ) : ¬IsSpinorQuaternionicStructure K := by
  obtain ⟨J, hJ⟩ := exists_isSpinorRealStructure_of_mod hm
  exact not_isSpinorQuaternionicStructure hJ

/-- **Quaternionic structures exist for `2m ≡ 2, 4 (mod 8)`** [DSS92, I.4.5.1, Theorem, p. 101]:
there `Cl_{0,2m}` is a quaternionic matrix algebra, `ℍ(16ᵏ)` for `2m = 8k + 2` and `ℍ(2 · 16ᵏ)` for
`2m = 8k + 4`, by periodicity from `Cl_{0,2} ≅ ℍ` and `Cl_{0,4} ≅ ℍ(2)`. -/
theorem exists_isSpinorQuaternionicStructure_of_mod (hm : m % 4 = 1 ∨ m % 4 = 2) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorQuaternionicStructure J := by
  rcases hm with h1 | h2
  · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 1 := ⟨m / 4, by omega⟩
    subst hk
    refine exists_isSpinorQuaternionicStructure (n := Fin (16 ^ k)) ?_
      ((AlgEquiv.mapMatrix cliffordQuaternionEquiv).toAlgHom.comp
        ((cliffordPeriodicityPowEquiv k 2).toAlgHom.comp
          (euclideanCliffordCongr (by ring : 2 * (4 * k + 1) = 8 * k + 2)).toAlgHom))
    rw [Fintype.card_fin, show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_succ]
  · obtain ⟨k, hk⟩ : ∃ k, m = 4 * k + 2 := ⟨m / 4, by omega⟩
    subst hk
    refine exists_isSpinorQuaternionicStructure (n := Fin (16 ^ k) × Fin 2) ?_
      ((compAlgEquiv _ _ _ ℝ).toAlgHom.comp
        ((AlgEquiv.mapMatrix cliffordQuaternionMatrixEquiv).toAlgHom.comp
          ((cliffordPeriodicityPowEquiv k 4).toAlgHom.comp
            (euclideanCliffordCongr (by ring : 2 * (4 * k + 2) = 8 * k + 4)).toAlgHom)))
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    ring

/-- For `2m ≡ 2, 4 (mod 8)` the Dirac spinors have no real structure commuting with `Cl_{0,2m}`: no
Majorana spinors [DSS92, I.4.5.1, p. 102]. -/
theorem not_isSpinorRealStructure_of_mod (hm : m % 4 = 1 ∨ m % 4 = 2)
    (J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ) : ¬IsSpinorRealStructure J := by
  obtain ⟨K, hK⟩ := exists_isSpinorQuaternionicStructure_of_mod hm
  exact fun hJ => not_isSpinorQuaternionicStructure hJ hK

/-- **Majorana spinors exist exactly for `2m ≡ 0, 6 (mod 8)`** [DSS92, I.4.5.1, Theorem, p. 101]. -/
theorem exists_isSpinorRealStructure_iff :
    (∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorRealStructure J) ↔
      m % 4 = 0 ∨ m % 4 = 3 := by
  refine ⟨fun ⟨J, hJ⟩ => ?_, exists_isSpinorRealStructure_of_mod⟩
  by_contra h
  exact not_isSpinorRealStructure_of_mod (by omega) J hJ

/-- **Quaternionic structures exist exactly for `2m ≡ 2, 4 (mod 8)`** [DSS92, I.4.5.1, Theorem,
p. 101]. -/
theorem exists_isSpinorQuaternionicStructure_iff :
    (∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorQuaternionicStructure J) ↔
      m % 4 = 1 ∨ m % 4 = 2 := by
  refine ⟨fun ⟨J, hJ⟩ => ?_, exists_isSpinorQuaternionicStructure_of_mod⟩
  by_contra h
  exact not_isSpinorQuaternionicStructure_of_mod (by omega) J hJ

/-! ### Majorana–Weyl spinors [DSS92, I.4.5.2] -/

/-- An antilinear `J` commuting with `Cl_{0,2m}` satisfies `J θ = (−1)^m θ J`, `θ = i^m γ_N`. -/
theorem antilinear_diracChirality {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hsmul : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (hcomm : ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
      J (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ J v)
    (v : Fin (2 ^ m) → ℂ) :
    J (diracChirality m *ᵥ v) = ((-1 : ℂ) ^ m) • (diracChirality m *ᵥ J v) := by
  rw [diracChirality, smul_mulVec, hsmul, hcomm, smul_mulVec, smul_smul, star_pow,
    Complex.star_def, Complex.conj_I, ← mul_pow, neg_one_mul]

theorem antilinear_mem_weylSpinor {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hsmul : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (hcomm : ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
      J (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ J v)
    {ε : ℝ} {v : Fin (2 ^ m) → ℂ} (hv : v ∈ weylSpinor m ε) :
    J v ∈ weylSpinor m (((-1 : ℂ) ^ m) * ε) := by
  rw [mem_weylSpinor] at hv ⊢
  have h := antilinear_diracChirality hsmul hcomm v
  rw [hv, hsmul, Complex.star_def, Complex.conj_ofReal] at h
  have h2 : ((-1 : ℂ) ^ m * (-1) ^ m) = 1 := by rw [← mul_pow]; norm_num
  calc diracChirality m *ᵥ J v
      = ((-1 : ℂ) ^ m * (-1) ^ m) • (diracChirality m *ᵥ J v) := by rw [h2, one_smul]
    _ = ((-1 : ℂ) ^ m * ε) • J v := by rw [mul_smul, ← h, smul_smul, mul_comm]

/-- **Majorana–Weyl spinors exist for `2m ≡ 0 (mod 8)`** [DSS92, I.4.5.2, Theorem (i), p. 103]: the
real structure preserves the Weyl spinors `S^±`, `m` being even. -/
theorem exists_isSpinorRealStructure_weyl (hm : m % 4 = 0) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorRealStructure J ∧
      ∀ (ε : ℝ) v, v ∈ weylSpinor m ε → J v ∈ weylSpinor m ε := by
  obtain ⟨J, hJ⟩ := exists_isSpinorRealStructure_of_mod (Or.inl hm)
  refine ⟨J, hJ, fun ε v hv => ?_⟩
  have := antilinear_mem_weylSpinor hJ.map_smul hJ.commute hv
  rwa [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), one_mul] at this

/-- **Quaternionic Weyl spinors for `2m ≡ 4 (mod 8)`** [DSS92, I.4.5.2, Theorem (ii), p. 103]: the
quaternionic structure preserves `S^±`. -/
theorem exists_isSpinorQuaternionicStructure_weyl (hm : m % 4 = 2) :
    ∃ J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ, IsSpinorQuaternionicStructure J ∧
      ∀ (ε : ℝ) v, v ∈ weylSpinor m ε → J v ∈ weylSpinor m ε := by
  obtain ⟨J, hJ⟩ := exists_isSpinorQuaternionicStructure_of_mod (Or.inr hm)
  refine ⟨J, hJ, fun ε v hv => ?_⟩
  have := antilinear_mem_weylSpinor hJ.map_smul hJ.commute hv
  rwa [Even.neg_one_pow (Nat.even_iff.mpr (by omega)), one_mul] at this

/-- **For `2m ≡ 2, 6 (mod 8)` the structures exchange `S⁺` and `S⁻`** [DSS92, I.4.5.2, p. 104]: an
antilinear `J` commuting with `Cl_{0,2m}`, `m` odd, maps `S^ε` to `S^{−ε}`. -/
theorem antilinear_mem_weylSpinor_neg {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hsmul : ∀ (c : ℂ) v, J (c • v) = star c • J v)
    (hcomm : ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
      J (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ J v)
    (hm : Odd m) {ε : ℝ} {v : Fin (2 ^ m) → ℂ} (hv : v ∈ weylSpinor m ε) :
    J v ∈ weylSpinor m ((-ε : ℝ) : ℂ) := by
  have := antilinear_mem_weylSpinor hsmul hcomm hv
  rwa [hm.neg_one_pow, neg_one_mul, ← Complex.ofReal_neg] at this

/-- **No real or quaternionic structure on `S⁺` for `2m ≡ 2, 6 (mod 8)`** [DSS92, I.4.5.2, Theorem
(iii), p. 103]: an antilinear `d` on `S⁺` with `d² = σ ≠ 0`, commuting with the even part, would
give, composed with a structure `c` of `S_{2m}`, which exchanges `S^±` for `m` odd, a nonzero
intertwiner `S⁺ → S⁻` of the even part, and `S⁺`, `S⁻` are inequivalent. -/
theorem not_exists_weylSpinor_structure (hm : Odd m) {σ : ℂ} (hσ : σ ≠ 0)
    (d : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ)
    (hd_mem : ∀ v ∈ weylSpinor m 1, d v ∈ weylSpinor m 1)
    (hd_add : ∀ v ∈ weylSpinor m 1, ∀ w ∈ weylSpinor m 1, d (v + w) = d v + d w)
    (hd_smul : ∀ (c : ℂ), ∀ v ∈ weylSpinor m 1, d (c • v) = star c • d v)
    (hd_sq : ∀ v ∈ weylSpinor m 1, d (d v) = σ • v)
    (hd_comm : ∀ e ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0, ∀ v ∈ weylSpinor m 1,
      d (cliffordComplexGenHom m e *ᵥ v) = cliffordComplexGenHom m e *ᵥ d v) : False := by
  -- a structure `c` of `S_{2m}`: real for `m ≡ 3`, quaternionic for `m ≡ 1 (mod 4)`
  obtain ⟨c, hc_add, hc_smul, hc_inj, hc_comm⟩ : ∃ c : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ,
      (∀ v w, c (v + w) = c v + c w) ∧ (∀ (a : ℂ) v, c (a • v) = star a • c v) ∧
      (∀ v, c v = 0 → v = 0) ∧
      ∀ (x : EuclideanCliffordAlgebra (2 * m)) v,
        c (cliffordComplexGenHom m x *ᵥ v) = cliffordComplexGenHom m x *ᵥ c v := by
    rcases Nat.odd_iff.mp hm |> fun h => (by omega : m % 4 = 1 ∨ m % 4 = 3) with h1 | h3
    · obtain ⟨J, hJ⟩ := exists_isSpinorQuaternionicStructure_of_mod (Or.inl h1)
      refine ⟨J, hJ.map_add, hJ.map_smul, fun v hv => ?_, hJ.commute⟩
      have h0 : J 0 = 0 := by
        have := hJ.map_smul 0 0
        rwa [zero_smul, star_zero, zero_smul] at this
      have := hJ.square v
      rw [hv, h0] at this
      exact neg_eq_zero.mp this.symm
    · obtain ⟨J, hJ⟩ := exists_isSpinorRealStructure_of_mod (Or.inr h3)
      refine ⟨J, hJ.map_add, hJ.map_smul, fun v hv => ?_, hJ.commute⟩
      have h0 : J 0 = 0 := by
        have := hJ.map_smul 0 0
        rwa [zero_smul, star_zero, zero_smul] at this
      rw [← hJ.involutive v, hv, h0]
  -- the projection onto `S⁺`
  set π : (Fin (2 ^ m) → ℂ) →ₗ[ℂ] Fin (2 ^ m) → ℂ :=
    (2⁻¹ : ℂ) • (LinearMap.id + Matrix.toLin' (diracChirality m))
  have hπ_mem : ∀ v, π v ∈ weylSpinor m 1 := fun v => by
    rw [mem_weylSpinor]
    simp only [π, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      Matrix.toLin'_apply, mulVec_smul, mulVec_add, mulVec_mulVec, diracChirality_mul_self,
      one_mulVec, one_smul, add_comm]
  have hπ_id : ∀ v ∈ weylSpinor m 1, π v = v := fun v hv => by
    rw [mem_weylSpinor, one_smul] at hv
    simp only [π, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      Matrix.toLin'_apply, hv]
    module
  have hd0 : d 0 = 0 := by
    have := hd_add 0 (weylSpinor m 1).zero_mem 0 (weylSpinor m 1).zero_mem
    rw [add_zero] at this
    exact left_eq_add.mp this
  set T : (Fin (2 ^ m) → ℂ) →ₗ[ℂ] Fin (2 ^ m) → ℂ :=
    { toFun := fun v => c (d (π v))
      map_add' := fun v w => by rw [map_add, hd_add _ (hπ_mem v) _ (hπ_mem w), hc_add]
      map_smul' := fun a v => by
        rw [map_smul, hd_smul _ _ (hπ_mem v), hc_smul, star_star]
        rfl }
  have hTv : ∀ v ∈ weylSpinor m 1, T v = c (d v) := fun v hv => by
    change c (d (π v)) = _
    rw [hπ_id v hv]
  have hTS : ∀ v ∈ weylSpinor m 1, T v ∈ weylSpinor m (-1) := fun v hv => by
    rw [hTv v hv]
    have := antilinear_mem_weylSpinor_neg hc_smul hc_comm hm (ε := 1) (by
      exact_mod_cast hd_mem v hv)
    simpa using this
  have hT : ∀ e ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0, ∀ v ∈ weylSpinor m 1,
      T (cliffordComplexGenHom m e *ᵥ v) = cliffordComplexGenHom m e *ᵥ T v := fun e he v hv => by
    rw [hTv _ (mulVec_mem_weylSpinor_of_mem_even m he hv), hTv v hv, hd_comm e he v hv,
      hc_comm]
  -- a nonzero vector of `S⁺`
  have hpos : 0 < Module.finrank ℂ (weylSpinor m 1) := by
    rw [(finrank_weylSpinor m hm.pos).1]
    positivity
  obtain ⟨⟨v, hv⟩, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have h := eq_zero_of_intertwine_weylSpinor m T hTS hT hv
  rw [hTv v hv] at h
  have hdv := hc_inj _ h
  have := hd_sq v hv
  rw [hdv, hd0] at this
  exact hv0' ((smul_eq_zero.mp this.symm).resolve_left hσ)

/-! ## The structures as real and quaternionic structures -/

theorem IsSpinorRealStructure.isRealStructure {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hJ : IsSpinorRealStructure J) : IsRealStructure J :=
  { map_add := hJ.map_add, map_smul := hJ.map_smul, involutive := hJ.involutive }

theorem IsSpinorQuaternionicStructure.isQuaternionicStructure
    {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ} (hJ : IsSpinorQuaternionicStructure J) :
    IsQuaternionicStructure J :=
  { map_add := hJ.map_add, map_smul := hJ.map_smul, square := hJ.square }

/-- **The Majorana spinors** [DSS92, I.4.1.2, I.4.5.1]: for a real structure `J` on `S_{2m}`
commuting with `Cl_{0,2m}`, `Re S_{2m} = {Jv = v}` is a real form of `S_{2m}`, of real dimension
`2^m`, and is stable under `Cl_{0,2m}`: a real representation of `Cl_{0,2m}`. -/
theorem finrank_majoranaSpinor {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hJ : IsSpinorRealStructure J) :
    Module.finrank ℝ (hJ.isRealStructure.toIsAntilinear.realPart) = 2 ^ m := by
  rw [finrank_realPart hJ.isRealStructure, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

theorem cliffordComplexGenHom_mulVec_mem_majoranaSpinor {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hJ : IsSpinorRealStructure J) (x : EuclideanCliffordAlgebra (2 * m)) {v : Fin (2 ^ m) → ℂ}
    (hv : v ∈ hJ.isRealStructure.toIsAntilinear.realPart) :
    cliffordComplexGenHom m x *ᵥ v ∈ hJ.isRealStructure.toIsAntilinear.realPart := by
  rw [mem_realPart] at hv ⊢
  rw [hJ.commute, hv]

/-- **A quaternionic structure on `S_{2m}` makes it a vector space over `ℍ`, so `2^m` is even and
`m ≥ 1`** [DSS92, I.4.1.3, I.4.5.1]. -/
theorem ne_zero_of_isSpinorQuaternionicStructure {J : (Fin (2 ^ m) → ℂ) → Fin (2 ^ m) → ℂ}
    (hJ : IsSpinorQuaternionicStructure J) : m ≠ 0 := by
  have h := even_finrank_of_isQuaternionicStructure hJ.isQuaternionicStructure
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  rintro rfl
  simp at h

/-! ### The names of `Algebra/RealQuaternionicStructure.lean` before 0.3.0

The module moved to the Clifford-free `ClassicalAnalysis/Algebra/RealQuaternionicStructure.lean`,
namespace `ClassicalAnalysis`. -/

@[deprecated (since := "2026-11-18")] alias ConjSpace := ClassicalAnalysis.ConjSpace
@[deprecated (since := "2026-11-18")] alias ConjSpace.smul_star :=
  ClassicalAnalysis.ConjSpace.smul_star
@[deprecated (since := "2026-11-18")] alias ConjSpace.star := ClassicalAnalysis.ConjSpace.star
@[deprecated (since := "2026-11-18")] alias I_smul_mem_imagPart_iff :=
  ClassicalAnalysis.I_smul_mem_imagPart_iff
@[deprecated (since := "2026-11-18")] alias IsAntilinear := ClassicalAnalysis.IsAntilinear
@[deprecated (since := "2026-11-18")] alias IsAntilinear.imagPart :=
  ClassicalAnalysis.IsAntilinear.imagPart
@[deprecated (since := "2026-11-18")] alias IsAntilinear.map_neg :=
  ClassicalAnalysis.IsAntilinear.map_neg
@[deprecated (since := "2026-11-18")] alias IsAntilinear.map_real_smul :=
  ClassicalAnalysis.IsAntilinear.map_real_smul
@[deprecated (since := "2026-11-18")] alias IsAntilinear.map_zero :=
  ClassicalAnalysis.IsAntilinear.map_zero
@[deprecated (since := "2026-11-18")] alias IsAntilinear.realPart :=
  ClassicalAnalysis.IsAntilinear.realPart
@[deprecated (since := "2026-11-18")] alias IsAntilinear.toRealLinear :=
  ClassicalAnalysis.IsAntilinear.toRealLinear
@[deprecated (since := "2026-11-18")] alias IsAntilinear.toRealLinear_apply :=
  ClassicalAnalysis.IsAntilinear.toRealLinear_apply
@[deprecated (since := "2026-11-18")] alias IsQuaternionicStructure :=
  ClassicalAnalysis.IsQuaternionicStructure
@[deprecated (since := "2026-11-18")] alias IsRealStructure := ClassicalAnalysis.IsRealStructure
@[deprecated (since := "2026-11-18")] alias bijective_realPartComplexify :=
  ClassicalAnalysis.bijective_realPartComplexify
@[deprecated (since := "2026-11-18")] alias bijective_realifyComplexify :=
  ClassicalAnalysis.bijective_realifyComplexify
@[deprecated (since := "2026-11-18")] alias complexIOperator := ClassicalAnalysis.complexIOperator
@[deprecated (since := "2026-11-18")] alias complexTensorEquivProd :=
  ClassicalAnalysis.complexTensorEquivProd
@[deprecated (since := "2026-11-18")] alias eq_zero_of_conj_intertwining :=
  ClassicalAnalysis.eq_zero_of_conj_intertwining
@[deprecated (since := "2026-11-18")] alias even_finrank_of_isQuaternionicStructure :=
  ClassicalAnalysis.even_finrank_of_isQuaternionicStructure
@[deprecated (since := "2026-11-18")] alias exists_eq_smul_one_of_commute_irreducible :=
  ClassicalAnalysis.exists_eq_smul_one_of_commute_irreducible
@[deprecated (since := "2026-11-18")] alias exists_realEquiv_conj_intertwining :=
  ClassicalAnalysis.exists_realEquiv_conj_intertwining
@[deprecated (since := "2026-11-18")] alias finrank_realPart := ClassicalAnalysis.finrank_realPart
@[deprecated (since := "2026-11-18")] alias isCompl_realPart_imagPart :=
  ClassicalAnalysis.isCompl_realPart_imagPart
@[deprecated (since := "2026-11-18")] alias isRealStructure_star :=
  ClassicalAnalysis.isRealStructure_star
@[deprecated (since := "2026-11-18")] alias mem_imagPart := ClassicalAnalysis.mem_imagPart
@[deprecated (since := "2026-11-18")] alias mem_realPart := ClassicalAnalysis.mem_realPart
@[deprecated (since := "2026-11-18")] alias quaternionicBasis := ClassicalAnalysis.quaternionicBasis
@[deprecated (since := "2026-11-18")] alias quaternionicHom := ClassicalAnalysis.quaternionicHom
@[deprecated (since := "2026-11-18")] alias realPartComplexify :=
  ClassicalAnalysis.realPartComplexify
@[deprecated (since := "2026-11-18")] alias realPartComplexifyEquiv :=
  ClassicalAnalysis.realPartComplexifyEquiv
@[deprecated (since := "2026-11-18")] alias realPartComplexify_tmul :=
  ClassicalAnalysis.realPartComplexify_tmul
@[deprecated (since := "2026-11-18")] alias realPartEquivImagPart :=
  ClassicalAnalysis.realPartEquivImagPart
@[deprecated (since := "2026-11-18")] alias realifyComplexify := ClassicalAnalysis.realifyComplexify
@[deprecated (since := "2026-11-18")] alias realifyComplexifyEquiv :=
  ClassicalAnalysis.realifyComplexifyEquiv
@[deprecated (since := "2026-11-18")] alias realifyComplexifyInv :=
  ClassicalAnalysis.realifyComplexifyInv
@[deprecated (since := "2026-11-18")] alias realifyComplexifyInv_add :=
  ClassicalAnalysis.realifyComplexifyInv_add
@[deprecated (since := "2026-11-18")] alias realifyComplexify_tmul :=
  ClassicalAnalysis.realifyComplexify_tmul

end CliffordAnalysis
