/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.ComplexStructure
public import CliffordAnalysis.Euclidean.PureSpinor
public import CliffordAnalysis.Spherical.Spin.PinSurjective

/-!
# Maximal isotropic subspaces and pure spinors

[DSS92, I.4.9.2, p. 128]: the maximal isotropic subspaces of `ℂ^{2m}` correspond to the pure
spinors up to scale. For `s ∈ Pin(2m)`, `ŝ = ε s` with `ε = ±1`, so `s eⱼ s̄ = ε ∑ᵢ Aⱼᵢ eᵢ` for the
orthogonal matrix `A` of `s` (`mul_gen_mul_star_eq`), and `v ↦ γ(s) v γ(s̄)` is `ε` times the
complexified `Aᵀ` (`fockVectorConj_eq`, `pinFockMatrix`); so the annihilator of `γ(s) 1` is the
image of the vacuum's under `Aᵀ` (`fockAnnihilator_cliffordFockHom_one`). As `O(2m)` is transitive
on the maximal isotropic subspaces (`Euclidean/ComplexStructure.lean`) and `Pin(2m) → O(2m)` is onto
(`Spherical/Spin/PinSurjective.lean`), every maximal isotropic `W` is the annihilator of some
`γ(s) 1` (`exists_pinGroup_fockAnnihilator_eq`), a pure spinor determined up to scale by `W`
(`exists_pureSpinor_of_isotropic`, with `Euclidean/PureSpinor.lean`). Conversely every pure spinor
is a nonzero multiple of some `γ(s) 1` (`isPureSpinor_iff`), and so, `γ(s)` being even or odd with
`s` (`fockParity_mul_cliffordFockHom`), an even or an odd form (`IsPureSpinor.fockParity_eq_or`):
pure spinors are Weyl spinors. The even ones are exactly the multiples of the `Spin(2m)`-orbit
of the vacuum (`isPureSpinor_and_fockParity_iff`), the source's `S_pure ⊂ S⁺`. The matrix of
`v ↦ γ(s) v γ(s̄)` is orthogonal with the determinant of `s`'s orthogonal matrix
(`pinFockMatrix_transpose_mul_self`, `det_pinFockMatrix`), so the annihilators of even pure spinors
are the images of the vacuum's under `SO(2m)` and those of odd ones under `O(2m) ∖ SO(2m)`
(`exists_det_of_isPureSpinor`), the source's components `IG⁺_n`, `IG⁻_n`, which are disjoint
(`map_ker_vacuumConstraint_ne`): an antirotation keeping the vacuum's annihilator would come from an
odd `t ∈ Pin(2m)` with `γ(t) 1` a multiple of `1`.

The source works with half spinors and `Spin(2n, ℂ)`, and identifies `IG⁺_n` with `P(S_pure)`;
here the real `Pin(2m)` reaches all of `IG_n`, both components, through the vacuum's orbit.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ι₂" => ι (euclideanQuadraticForm (2 * m))

/-- For `s ∈ Pin(2m)` with `ŝ = ε s`, the untwisted action is `ε` times the twisted one:
`s eⱼ s̄ = ε ∑ᵢ Aⱼᵢ eᵢ`. -/
theorem mul_gen_mul_star_eq (s : pinGroup (euclideanQuadraticForm (2 * m))) {ε : ℝ}
    (hε : involute (s : EuclideanCliffordAlgebra (2 * m)) = ε • (s : EuclideanCliffordAlgebra _))
    (hε2 : ε * ε = 1) (j : Fin (2 * m)) :
    (s : EuclideanCliffordAlgebra (2 * m)) * ι₂ (standardBasisVector j) *
        star (s : EuclideanCliffordAlgebra (2 * m)) =
      ε • ∑ i, pinMatrix s j i • ι₂ (standardBasisVector i) := by
  rw [pinMatrix_spec, hε, smul_mul_assoc, smul_mul_assoc, smul_smul, hε2, one_smul,
    pinGroup.coe_star]

/-- The matrix of `v ↦ γ(s) v γ(s̄)` on `ℂ^{2m}`, up to the sign `ε`: the transpose of `s`'s
orthogonal matrix, reindexed by `Fin 2 × Fin m ≃ Fin (2m)`. -/
def pinFockMatrix (s : pinGroup (euclideanQuadraticForm (2 * m))) :
    Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ :=
  Matrix.of fun q p => pinMatrix s (finProdFinEquiv p) (finProdFinEquiv q)

theorem fockVectorConj_eq (s : pinGroup (euclideanQuadraticForm (2 * m))) {ε : ℝ}
    (hε : involute (s : EuclideanCliffordAlgebra (2 * m)) = ε • (s : EuclideanCliffordAlgebra _))
    (hε2 : ε * ε = 1) (v : Fin 2 × Fin m → ℂ) :
    fockVectorConj s.2 v = (ε : ℂ) • (complexify (pinFockMatrix s) *ᵥ v) := by
  have hgen : ∀ p, cliffordFockHom m s * fockPairGen p * cliffordFockHom m (star s) =
      ∑ q, ((ε * pinMatrix s (finProdFinEquiv p) (finProdFinEquiv q) : ℝ) : ℂ) •
        fockPairGen q := by
    intro p
    have hp : fockPairGen p =
        cliffordFockHom m (ι₂ (standardBasisVector (finProdFinEquiv p))) := by
      rw [cliffordFockHom_gen, fockGen, Equiv.symm_apply_apply]
    rw [hp, ← map_mul, ← map_mul, mul_gen_mul_star_eq s hε hε2, map_smul, map_sum,
      Finset.smul_sum]
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun i => ?_
    rw [map_smul, cliffordFockHom_gen, smul_smul, ← Complex.coe_smul, fockGen,
      Equiv.apply_symm_apply]
  apply fockVectorLin_injective
  rw [fockVectorLin_apply, fockVectorLin_apply, fockVector_fockVectorConj, fockVector,
    fockVector, Finset.mul_sum, Finset.sum_mul]
  simp_rw [mul_smul_comm, smul_mul_assoc, hgen, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply,
    pinFockMatrix, Matrix.of_apply, Finset.mul_sum, Complex.ofReal_mul]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- The annihilator of `γ(s) 1` is the image of the vacuum's under `s`'s orthogonal matrix. -/
theorem fockAnnihilator_cliffordFockHom_one (s : pinGroup (euclideanQuadraticForm (2 * m))) :
    fockAnnihilator (cliffordFockHom m s 1) =
      (LinearMap.ker (vacuumConstraint (m := m))).map
        (Matrix.toLin' (complexify (pinFockMatrix s))) := by
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, involute (s : EuclideanCliffordAlgebra (2 * m)) =
      ε • (s : EuclideanCliffordAlgebra _) ∧ ε * ε = 1 := by
    rcases involute_eq_or_eq_neg_of_mem_pinGroup s.2 with h | h
    · exact ⟨1, by rw [h, one_smul], by norm_num⟩
    · exact ⟨-1, by rw [h, neg_one_smul], by norm_num⟩
  have hε0 : (ε : ℂ) ≠ 0 := by
    intro h
    rw [Complex.ofReal_eq_zero] at h
    rw [h, zero_mul] at hε2
    exact zero_ne_one hε2
  have h1 : fockAnnihilator (1 : FockSpace m) = LinearMap.ker (vacuumConstraint (m := m)) :=
    Submodule.ext fun v => fockVector_one_eq_zero_iff_mem_ker v
  have hT : fockVectorConj s.2 = (ε : ℂ) • Matrix.toLin' (complexify (pinFockMatrix s)) :=
    LinearMap.ext fun v => by rw [fockVectorConj_eq s hε hε2, LinearMap.smul_apply,
      Matrix.toLin'_apply]
  rw [← map_fockVectorConj_fockAnnihilator s.2, h1, hT, Submodule.map_smul _ _ _ hε0]

/-- Every orthogonal `R` of `ℝ^{2m}` is the matrix of `v ↦ γ(s) v γ(s̄)` for some `s ∈ Pin(2m)`,
`Pin(2m) → O(2m)` being onto. -/
theorem exists_pinFockMatrix_eq {R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hR : Rᵀ * R = 1) : ∃ s : pinGroup (euclideanQuadraticForm (2 * m)), pinFockMatrix s = R := by
  set φ := (finProdFinEquiv : Fin 2 × Fin m ≃ Fin (2 * m))
  set A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := Matrix.of fun i j => R (φ.symm j) (φ.symm i)
  have hA : A ∈ Matrix.orthogonalGroup (Fin (2 * m)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    have h := congrFun (congrFun hR (φ.symm i)) (φ.symm j)
    simp only [Matrix.mul_apply, transpose_apply, Matrix.one_apply] at h
    simp only [Matrix.mul_apply, transpose_apply, A, Matrix.of_apply, Matrix.one_apply,
      φ.symm.injective.eq_iff] at h ⊢
    rw [← h]
    exact Fintype.sum_equiv φ.symm _ _ fun k => rfl
  obtain ⟨s, -, -, -, hsA, -⟩ := exists_pinOrthogonal_eq ⟨A, hA⟩
  refine ⟨s, ?_⟩
  ext q p
  have := congrArg (fun B : Matrix.orthogonalGroup (Fin (2 * m)) ℝ =>
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) (φ p) (φ q)) hsA
  simp only [pinOrthogonal, Matrix.of_apply, A, Equiv.symm_apply_apply] at this
  simpa [pinFockMatrix] using this

/-- **Every maximal isotropic subspace is the annihilator of a pure spinor** [DSS92, I.4.9.2,
p. 128]: for `W ⊆ ℂ^{2m}` isotropic of dimension `m` there is `s ∈ Pin(2m)` with
`W_{γ(s) 1} = W`; `O(2m)` is transitive on such `W` and `Pin(2m) → O(2m)` is onto. -/
theorem exists_pinGroup_fockAnnihilator_eq {W : Submodule ℂ (Fin 2 × Fin m → ℂ)}
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) (hm : Module.finrank ℂ W = m) :
    ∃ s ∈ pinGroup (euclideanQuadraticForm (2 * m)),
      fockAnnihilator (cliffordFockHom m s 1) = W := by
  obtain ⟨R, hR, hRW⟩ := exists_orthogonal_map_ker_vacuumConstraint hW hm
  obtain ⟨s, hM⟩ := exists_pinFockMatrix_eq hR
  exact ⟨s, s.2, by rw [fockAnnihilator_cliffordFockHom_one, hM, hRW]⟩

/-- **Maximal isotropic subspaces correspond to pure spinors up to scale** [DSS92, I.4.9.2,
p. 128]: every maximal isotropic `W` is the annihilator of `γ(s) 1` for some `s ∈ Pin(2m)`, a pure
spinor, and the spinors killed by `W` are exactly its multiples. -/
theorem exists_pureSpinor_of_isotropic {W : Submodule ℂ (Fin 2 × Fin m → ℂ)}
    (hW : ∀ v ∈ W, ∀ w ∈ W, ∑ p, v p * w p = 0) (hm : Module.finrank ℂ W = m) :
    ∃ a : FockSpace m, IsPureSpinor a ∧ fockAnnihilator a = W ∧
      ∀ b, W ≤ fockAnnihilator b → b ∈ Submodule.span ℂ {a} := by
  obtain ⟨s, hs, hsW⟩ := exists_pinGroup_fockAnnihilator_eq hW hm
  exact ⟨cliffordFockHom m s 1, isPureSpinor_cliffordFockHom_one hs, hsW,
    fun b hb => mem_span_cliffordFockHom_one hs (hsW ▸ hb)⟩

theorem fockAnnihilator_smul {c : ℂ} (hc : c ≠ 0) (a : FockSpace m) :
    fockAnnihilator (c • a) = fockAnnihilator a := by
  ext v
  rw [mem_fockAnnihilator, mem_fockAnnihilator, map_smul, smul_eq_zero, or_iff_right hc]

/-- **The pure spinors are the nonzero multiples of the `Pin(2m)`-orbit of the vacuum**
[DSS92, I.4.9.2, p. 128]: a pure `a` has a maximal isotropic annihilator, which is that of some
`γ(s) 1`, so `a` is a multiple of `γ(s) 1`. -/
theorem isPureSpinor_iff (a : FockSpace m) :
    IsPureSpinor a ↔ ∃ s ∈ pinGroup (euclideanQuadraticForm (2 * m)), ∃ c : ℂ, c ≠ 0 ∧
      a = c • cliffordFockHom m s 1 := by
  constructor
  · intro ha
    obtain ⟨s, hs, hsW⟩ := exists_pinGroup_fockAnnihilator_eq
      (fun v hv w hw => sum_mul_eq_zero_of_fockVector_eq_zero ha.1 hv hw) ha.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_span_cliffordFockHom_one hs hsW.le)
    refine ⟨s, hs, c, fun h0 => ha.1 ?_, hc.symm⟩
    rw [← hc, h0, zero_smul]
  · rintro ⟨s, hs, c, hc, rfl⟩
    have hb := isPureSpinor_cliffordFockHom_one hs
    exact ⟨smul_ne_zero hc hb.1, by rw [fockAnnihilator_smul hc, hb.2]⟩

/-- **Pure spinors are Weyl spinors** [DSS92, I.4.9.2, p. 128]: a pure spinor is an even or an
odd form, `γ(s)` being even or odd with `s`. -/
theorem IsPureSpinor.fockParity_eq_or {a : FockSpace m} (ha : IsPureSpinor a) :
    fockParity m a = a ∨ fockParity m a = -a := by
  obtain ⟨s, hs, c, -, rfl⟩ := (isPureSpinor_iff a).mp ha
  have h1 := fockParity_one (m := m)
  have key : fockParity m (cliffordFockHom m s 1) = cliffordFockHom m (involute s) 1 := by
    rw [← Module.End.mul_apply, fockParity_mul_cliffordFockHom, Module.End.mul_apply, h1]
  rcases involute_eq_or_eq_neg_of_mem_pinGroup hs with h | h
  · left
    rw [map_smul, key, h]
  · right
    rw [map_smul, key, h, map_neg, LinearMap.neg_apply, smul_neg]

/-- **The even pure spinors are the multiples of the `Spin(2m)`-orbit of the vacuum**
[DSS92, I.4.9.2, p. 128]: `S_pure ∩ S⁺` is `ℂ* · Spin(2m) · 1`, an odd `s` giving odd forms. -/
theorem isPureSpinor_and_fockParity_iff (a : FockSpace m) :
    IsPureSpinor a ∧ fockParity m a = a ↔
      ∃ s ∈ spinGroup (euclideanQuadraticForm (2 * m)), ∃ c : ℂ, c ≠ 0 ∧
        a = c • cliffordFockHom m s 1 := by
  have h1 := fockParity_one (m := m)
  constructor
  · rintro ⟨ha, hpa⟩
    obtain ⟨s, hs, c, hc, rfl⟩ := (isPureSpinor_iff _).mp ha
    refine ⟨s, ⟨hs, ?_⟩, c, hc, rfl⟩
    rcases mem_evenOdd_of_mem_pinGroup hs with he | ho
    · rw [← even_toSubmodule] at he
      exact he
    · exfalso
      have key : fockParity m (cliffordFockHom m s 1) = -cliffordFockHom m s 1 := by
        rw [← Module.End.mul_apply, fockParity_mul_cliffordFockHom, Module.End.mul_apply, h1,
          involute_eq_of_mem_odd ho, map_neg, LinearMap.neg_apply]
      rw [map_smul, key, smul_neg, neg_eq_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at hpa
      exact ha.1 (by simpa [hc] using hpa)
  · rintro ⟨s, hs, c, hc, rfl⟩
    refine ⟨(isPureSpinor_iff _).mpr ⟨s, hs.1, c, hc, rfl⟩, ?_⟩
    have he : s ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0 := by
      rw [← even_toSubmodule]
      exact hs.2
    rw [map_smul, ← Module.End.mul_apply, fockParity_mul_cliffordFockHom, Module.End.mul_apply,
      h1, involute_eq_of_mem_even he]

/-! ### The two components of the maximal isotropic subspaces -/

theorem pinFockMatrix_eq (s : pinGroup (euclideanQuadraticForm (2 * m))) :
    pinFockMatrix s = (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm
      ((pinOrthogonal s : Matrix.orthogonalGroup (Fin (2 * m)) ℝ) :
        Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ))ᵀ := by
  ext q p
  rfl

theorem pinFockMatrix_transpose_mul_self (s : pinGroup (euclideanQuadraticForm (2 * m))) :
    (pinFockMatrix s)ᵀ * pinFockMatrix s = 1 := by
  have hA := (pinOrthogonal s).2
  rw [Matrix.mem_orthogonalGroup_iff] at hA
  rw [pinFockMatrix_eq, transpose_transpose, Matrix.transpose_reindex, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_mul_equiv, hA, Matrix.submatrix_one_equiv]

theorem det_pinFockMatrix (s : pinGroup (euclideanQuadraticForm (2 * m))) :
    (pinFockMatrix s).det =
      ((pinOrthogonal s : Matrix.orthogonalGroup (Fin (2 * m)) ℝ) :
        Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).det := by
  rw [pinFockMatrix_eq, det_transpose, Matrix.det_reindex_self]

/-- **The annihilators of even pure spinors form one `SO(2m)`-orbit, those of odd ones the other
coset** [DSS92, I.4.9.2, p. 128]: for a pure spinor `a` of parity `(−1)^k`, `W_a = R_ℂ W_1` with
`R` orthogonal of determinant `(−1)^k`. -/
theorem exists_det_of_isPureSpinor {a : FockSpace m} (ha : IsPureSpinor a) :
    (fockParity m a = a → ∃ R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ, Rᵀ * R = 1 ∧
      R.det = 1 ∧ fockAnnihilator a =
        (LinearMap.ker (vacuumConstraint (m := m))).map (Matrix.toLin' (complexify R))) ∧
    (fockParity m a = -a → ∃ R : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ, Rᵀ * R = 1 ∧
      R.det = -1 ∧ fockAnnihilator a =
        (LinearMap.ker (vacuumConstraint (m := m))).map (Matrix.toLin' (complexify R))) := by
  obtain ⟨s, hs, c, hc, rfl⟩ := (isPureSpinor_iff a).mp ha
  have hW : fockAnnihilator (c • cliffordFockHom m s 1) =
      (LinearMap.ker (vacuumConstraint (m := m))).map
        (Matrix.toLin' (complexify (pinFockMatrix ⟨s, hs⟩))) := by
    rw [fockAnnihilator_smul hc]
    exact fockAnnihilator_cliffordFockHom_one ⟨s, hs⟩
  have h1 := fockParity_one (m := m)
  have hpar : fockParity m (c • cliffordFockHom m s 1) = c • cliffordFockHom m (involute s) 1 := by
    rw [map_smul, ← Module.End.mul_apply, fockParity_mul_cliffordFockHom, Module.End.mul_apply, h1]
  have hne : c • cliffordFockHom m s 1 ≠ 0 := ha.1
  refine ⟨fun hpa => ⟨pinFockMatrix ⟨s, hs⟩, pinFockMatrix_transpose_mul_self _, ?_, hW⟩,
    fun hpa => ⟨pinFockMatrix ⟨s, hs⟩, pinFockMatrix_transpose_mul_self _, ?_, hW⟩⟩
  · rw [det_pinFockMatrix]
    rcases mem_evenOdd_of_mem_pinGroup hs with he | ho
    · exact det_pinOrthogonal_of_even ⟨s, hs⟩ he
    · exfalso
      rw [hpar, involute_eq_of_mem_odd ho, map_neg, LinearMap.neg_apply, smul_neg,
        neg_eq_iff_add_eq_zero, ← two_smul ℂ] at hpa
      exact hne ((smul_eq_zero.mp hpa).resolve_left two_ne_zero)
  · rw [det_pinFockMatrix]
    rcases mem_evenOdd_of_mem_pinGroup hs with he | ho
    · exfalso
      rw [hpar, involute_eq_of_mem_even he, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at hpa
      exact hne ((smul_eq_zero.mp hpa).resolve_left two_ne_zero)
    · exact det_pinOrthogonal_of_odd ⟨s, hs⟩ ho

/-- **The two components are disjoint** [DSS92, I.4.9.2, p. 128]: the vacuum's annihilator is not
moved to one subspace both by a rotation and by an antirotation. Otherwise an antirotation `Q`
keeps it, `Q` comes from an odd `t ∈ Pin(2m)` with `W_{γ(t) 1} = W_1`, so `γ(t) 1` is a multiple
of `1`, an even form, while it is odd and nonzero. -/
theorem map_ker_vacuumConstraint_ne {R R' : Matrix (Fin 2 × Fin m) (Fin 2 × Fin m) ℝ}
    (hR : Rᵀ * R = 1) (hR' : R'ᵀ * R' = 1) (hdet : R.det = 1) (hdet' : R'.det = -1) :
    (LinearMap.ker (vacuumConstraint (m := m))).map (Matrix.toLin' (complexify R)) ≠
      (LinearMap.ker (vacuumConstraint (m := m))).map (Matrix.toLin' (complexify R')) := by
  intro hEq
  set K := LinearMap.ker (vacuumConstraint (m := m))
  set Q := R'ᵀ * R
  have hQ : Qᵀ * Q = 1 := by
    have hR'' : R' * R'ᵀ = 1 := mul_eq_one_comm.mp hR'
    simp only [Q, transpose_mul, transpose_transpose]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R', hR'', Matrix.one_mul, hR]
  have hdetQ : Q.det = -1 := by
    simp only [Q, Matrix.det_mul, hdet, mul_one, det_transpose]
    exact hdet'
  have hc1 := complexify_one (m := m)
  have hQK : K.map (Matrix.toLin' (complexify Q)) = K := by
    have h := congrArg (Submodule.map (Matrix.toLin' (complexify R'ᵀ))) hEq
    rw [← Submodule.map_comp, ← Submodule.map_comp, ← Matrix.toLin'_mul, ← Matrix.toLin'_mul,
      ← complexify_mul, ← complexify_mul, hR', hc1, Matrix.toLin'_one, Submodule.map_id] at h
    exact h
  obtain ⟨t, ht⟩ := exists_pinFockMatrix_eq hQ
  have hW : fockAnnihilator (cliffordFockHom m t 1) = fockAnnihilator (1 : FockSpace m) := by
    rw [fockAnnihilator_cliffordFockHom_one, ht, hQK]
    exact (Submodule.ext fun v => fockVector_one_eq_zero_iff_mem_ker v).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (mem_span_one_of_fockAnnihilator_le hW.ge)
  have hodd :
      (t : EuclideanCliffordAlgebra (2 * m)) ∈ evenOdd (euclideanQuadraticForm (2 * m)) 1 := by
    rcases mem_evenOdd_of_mem_pinGroup t.2 with he | ho
    · have := det_pinOrthogonal_of_even t he
      rw [← det_pinFockMatrix, ht, hdetQ] at this
      norm_num at this
    · exact ho
  have h1 := fockParity_one (m := m)
  have hpar : fockParity m (cliffordFockHom m t 1) = -cliffordFockHom m t 1 := by
    rw [← Module.End.mul_apply, fockParity_mul_cliffordFockHom, Module.End.mul_apply, h1,
      involute_eq_of_mem_odd hodd, map_neg, LinearMap.neg_apply]
  rw [← hc, map_smul, h1, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_smul] at hpar
  have hc0 : c = 0 := by
    have := (smul_eq_zero.mp hpar).resolve_right one_ne_zero
    simpa using this
  have hne := (isPureSpinor_cliffordFockHom_one t.2).1
  rw [← hc, hc0, zero_smul] at hne
  exact hne rfl

end CliffordAnalysis
