/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.ComplexClifford
public import CliffordAnalysis.Euclidean.Grade
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Dirac and Weyl spinors

[DSS92, I.4.3, pp. 96–97]: the space of Dirac spinors `S_{2m} = ℂ^{2^m}`, on which
`ℂ_{2m} ≅ ℂ(2^m)` acts (`complexCliffordEquiv`), is irreducible (`eq_top_of_mulVec_mem`); the
chirality operator `θ = i^m γ_N` squares to `1` (`diracChirality_mul_self`), and its eigenspaces
`S^±_{2m} = {v : θ v = ± v}`, the spaces of Weyl spinors (`weylSpinor`), split `S_{2m}`
(`weylSpinor_sup`, `weylSpinor_disjoint`) into halves of dimension `2^{m−1}`
(`finrank_weylSpinor`), each kept by the even subalgebra, hence by `Spin(2m)`
(`mulVec_mem_weylSpinor_of_mem_even`), and exchanged by the vectors
(`gen_mulVec_mem_weylSpinor_neg`).

`θ` anticommutes with every `γⱼ` (`complexCliffordGen_mul_diracChirality`), so it commutes with
the even part, and `γ₀` maps `S⁺` onto `S⁻` and back, whence the equal dimensions. Conjugation by
`θ` is the main involution (`cliffordComplexGenHom_involute`), so the matrices commuting with `θ`
are the complex span of the even part (`mem_span_even_of_commute`), and each `S^±` is irreducible
under the even part (`weylSpinor_irreducible`): with `P = ½(1 ± θ)`, `P A P` carries a nonzero
`v ∈ S^±` to any `w ∈ S^±` and commutes with `θ`. They are inequivalent
(`eq_zero_of_intertwine_weylSpinor`): `θ` is in the even part and acts as `±1`. As group
representations [DSS92, I.4.4.1, p. 98]: `S_{2m}` is an irreducible `Pin(2m)`-module and `S^±` are
irreducible `Spin(2m)`-modules (`eq_top_of_pinGroup_mulVec_mem`,
`weylSpinor_eq_of_spinGroup_mulVec_mem`), `Pin(2m)` containing the `eᵢ` and `Spin(2m)` the `eᵢ eⱼ`;
`Pin(2m)` acts by unitary matrices (`cliffordComplexGenHom_mem_unitaryGroup`) [DSS92, I.4.6.2,
p. 107]. A matrix commuting with every `γ(x)` is a scalar (`exists_eq_smul_one_of_commute`,
Schur's lemma), so a `Pin(2m)`-invariant Hermitian structure `γ(s)ᴴ H γ(s) = H` is a real multiple
of the standard one (`exists_eq_smul_one_of_pinGroup_invariant`,
`exists_real_of_pinGroup_invariant`) [DSS92, I.4.6.2, Theorem 1, p. 107].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Matrix TensorProduct

namespace CliffordAnalysis

variable (m : ℕ)

local notation "𝕄" => Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ

/-- The chirality operator `θ = i^m γ_N` of `ℂ_{2m}`. -/
def diracChirality : 𝕄 :=
  Complex.I ^ m • cliffordComplexGenHom m (euclideanPseudoscalar (2 * m))

theorem diracChirality_mul_self : diracChirality m * diracChirality m = 1 := by
  rw [diracChirality, smul_mul_smul_comm, ← map_mul, euclideanCliffordMonomial_mul_self,
    Finset.card_univ, Fintype.card_fin, neg_one_pow_card_pseudoscalar, map_smul, map_one,
    ← pow_add, ← two_mul, pow_mul, Complex.I_sq, ← Complex.coe_smul, smul_smul,
    Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one, ← pow_add, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_smul]

theorem complexCliffordGen_mul_diracChirality (i : Fin (2 * m)) :
    complexCliffordGen m i * diracChirality m = -(diracChirality m * complexCliffordGen m i) := by
  rw [diracChirality, mul_smul_comm, smul_mul_assoc, complexCliffordGen_mul_pseudoscalar,
    smul_neg]

/-- The vectors anticommute with `θ`. -/
theorem cliffordComplexGenHom_ι_mul_diracChirality (v : Fin (2 * m) → ℝ) :
    cliffordComplexGenHom m (ι (euclideanQuadraticForm (2 * m)) v) * diracChirality m =
      -(diracChirality m * cliffordComplexGenHom m (ι (euclideanQuadraticForm (2 * m)) v)) := by
  rw [cliffordComplexGenHom, CliffordAlgebra.lift_ι_apply]
  change Fintype.linearCombination ℝ (complexCliffordGen m) v * _ =
    -(_ * Fintype.linearCombination ℝ (complexCliffordGen m) v)
  simp only [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, complexCliffordGen_mul_diracChirality, smul_neg, Finset.sum_neg_distrib]

/-- **`θ` commutes with the even part.** -/
theorem commute_diracChirality_of_mem_even {x : EuclideanCliffordAlgebra (2 * m)}
    (hx : x ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0) :
    Commute (diracChirality m) (cliffordComplexGenHom m x) := by
  induction x, hx using CliffordAlgebra.even_induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right _ _
  | add x y _ _ hx hy => rw [map_add]; exact hx.add_right hy
  | ι_mul_ι_mul a b x _ hx =>
    rw [map_mul, map_mul]
    refine Commute.mul_right ?_ hx
    have ha := cliffordComplexGenHom_ι_mul_diracChirality m a
    have hb := cliffordComplexGenHom_ι_mul_diracChirality m b
    have e : cliffordComplexGenHom m (ι _ a) * cliffordComplexGenHom m (ι _ b) * diracChirality m =
        diracChirality m * (cliffordComplexGenHom m (ι _ a) * cliffordComplexGenHom m (ι _ b)) := by
      rw [mul_assoc, hb, mul_neg, ← mul_assoc, ha, neg_mul, neg_neg, mul_assoc]
    exact e.symm

/-- **The Weyl spinors** `S^ε_{2m} = {v : θ v = ε v}`, `ε = ±1`. -/
def weylSpinor (ε : ℂ) : Submodule ℂ (Fin (2 ^ m) → ℂ) :=
  LinearMap.ker (mulVecLin (diracChirality m) - ε • LinearMap.id)

theorem mem_weylSpinor {ε : ℂ} {v : Fin (2 ^ m) → ℂ} :
    v ∈ weylSpinor m ε ↔ diracChirality m *ᵥ v = ε • v := by
  simp [weylSpinor, sub_eq_zero]

/-- **`S_{2m} = S⁺ + S⁻`**: `v = ½(v + θ v) + ½(v − θ v)`. -/
theorem weylSpinor_sup : weylSpinor m 1 ⊔ weylSpinor m (-1) = ⊤ := by
  refine eq_top_iff.mpr fun v _ => Submodule.mem_sup.mpr
    ⟨(2⁻¹ : ℂ) • (v + diracChirality m *ᵥ v), ?_, (2⁻¹ : ℂ) • (v - diracChirality m *ᵥ v), ?_,
      by module⟩
  · rw [mem_weylSpinor, mulVec_smul, mulVec_add, mulVec_mulVec, diracChirality_mul_self,
      one_mulVec, one_smul, add_comm]
  · rw [mem_weylSpinor, mulVec_smul, mulVec_sub, mulVec_mulVec, diracChirality_mul_self,
      one_mulVec, smul_comm, neg_one_smul, neg_sub]

/-- **`S⁺ ∩ S⁻ = 0`.** -/
theorem weylSpinor_disjoint : Disjoint (weylSpinor m 1) (weylSpinor m (-1)) := by
  rw [Submodule.disjoint_def]
  intro v h1 h2
  rw [mem_weylSpinor] at h1 h2
  rw [h1, one_smul, neg_one_smul, eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h2
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **The vectors exchange `S⁺` and `S⁻`.** -/
theorem gen_mulVec_mem_weylSpinor_neg (i : Fin (2 * m)) {ε : ℂ} {v : Fin (2 ^ m) → ℂ}
    (hv : v ∈ weylSpinor m ε) : complexCliffordGen m i *ᵥ v ∈ weylSpinor m (-ε) := by
  rw [mem_weylSpinor] at hv ⊢
  rw [mulVec_mulVec, ← neg_neg (diracChirality m * _), ← complexCliffordGen_mul_diracChirality,
    neg_mulVec, ← mulVec_mulVec, hv, mulVec_smul, neg_smul]

/-- **The even part keeps `S^±`**, hence so does `Spin(2m)`. -/
theorem mulVec_mem_weylSpinor_of_mem_even {x : EuclideanCliffordAlgebra (2 * m)}
    (hx : x ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0) {ε : ℂ} {v : Fin (2 ^ m) → ℂ}
    (hv : v ∈ weylSpinor m ε) : cliffordComplexGenHom m x *ᵥ v ∈ weylSpinor m ε := by
  rw [mem_weylSpinor] at hv ⊢
  rw [mulVec_mulVec, (commute_diracChirality_of_mem_even m hx).eq, ← mulVec_mulVec, hv,
    mulVec_smul]

/-- **`dim S^± = 2^{m−1}`**, `m ≥ 1`. -/
theorem finrank_weylSpinor (hm : 0 < m) :
    Module.finrank ℂ (weylSpinor m 1) = 2 ^ (m - 1) ∧
      Module.finrank ℂ (weylSpinor m (-1)) = 2 ^ (m - 1) := by
  set i₀ : Fin (2 * m) := ⟨0, by omega⟩
  set γ := mulVecLin (complexCliffordGen m i₀)
  have hγγ : ∀ v : Fin (2 ^ m) → ℂ, γ (γ v) = -v := fun v => by
    simp [γ, mulVec_mulVec, complexCliffordGen_mul_self, neg_mulVec, one_mulVec]
  have hinj : ∀ (p q : Submodule ℂ (Fin (2 ^ m) → ℂ)) (h : ∀ v ∈ p, γ v ∈ q),
      Function.Injective (γ.restrict h) := fun p q h v w hvw => by
    have := congrArg (fun u : q => γ (u : Fin (2 ^ m) → ℂ)) hvw
    simp only [LinearMap.restrict_apply, hγγ, neg_inj] at this
    exact Subtype.ext this
  have hplus : ∀ v ∈ weylSpinor m 1, γ v ∈ weylSpinor m (-1) := fun v hv =>
    gen_mulVec_mem_weylSpinor_neg m i₀ hv
  have hminus : ∀ v ∈ weylSpinor m (-1), γ v ∈ weylSpinor m 1 := fun v hv => by
    have := gen_mulVec_mem_weylSpinor_neg m i₀ hv
    rwa [neg_neg] at this
  have hle₁ := LinearMap.finrank_le_finrank_of_injective (hinj _ _ hplus)
  have hle₂ := LinearMap.finrank_le_finrank_of_injective (hinj _ _ hminus)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (weylSpinor m 1) (weylSpinor m (-1))
  rw [weylSpinor_sup, disjoint_iff.mp (weylSpinor_disjoint m), finrank_top, finrank_bot,
    Module.finrank_fin_fun, add_zero] at hsum
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rw [pow_succ, Nat.add_sub_cancel] at *
  omega

/-- **A nonzero subspace of `ℂ^N` kept by every matrix is everything.** -/
theorem eq_top_of_forall_mulVec_mem {N : ℕ} (W : Submodule ℂ (Fin N → ℂ)) (hW : W ≠ ⊥)
    (h : ∀ A : Matrix (Fin N) (Fin N) ℂ, ∀ v ∈ W, A *ᵥ v ∈ W) : W = ⊤ := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  refine eq_top_iff.mpr fun w _ => ?_
  have : (Matrix.of fun i k => if k = j then w i / v j else 0) *ᵥ v = w := by
    funext i
    simp [mulVec, dotProduct, div_mul_cancel₀ _ hj]
  rw [← this]
  exact h _ v hv

/-- **The Dirac spinors are irreducible**: a nonzero subspace of `ℂ^{2^m}` kept by `ℂ_{2m}` is
all of it. -/
theorem eq_top_of_mulVec_mem (W : Submodule ℂ (Fin (2 ^ m) → ℂ)) (hW : W ≠ ⊥)
    (h : ∀ x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m), ∀ v ∈ W, complexCliffordHom m x *ᵥ v ∈ W) :
    W = ⊤ :=
  eq_top_of_forall_mulVec_mem W hW fun A v hv => by
    obtain ⟨x, rfl⟩ := (complexCliffordHom_bijective m).2 A
    exact h x v hv

/-- Conjugation by `θ`, an algebra map since `θ² = 1`. -/
def chiralityConj : 𝕄 →ₐ[ℝ] 𝕄 where
  toFun A := diracChirality m * A * diracChirality m
  map_one' := by rw [mul_one, diracChirality_mul_self]
  map_mul' A B := by
    rw [show diracChirality m * A * diracChirality m * (diracChirality m * B * diracChirality m) =
      diracChirality m * A * (diracChirality m * diracChirality m) * B * diracChirality m by
        simp only [mul_assoc], diracChirality_mul_self, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' A B := by simp [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes, mul_assoc, diracChirality_mul_self, mul_one]

/-- **The main involution is conjugation by `θ`**: `γ(â) = θ γ(a) θ`. -/
theorem cliffordComplexGenHom_involute (x : EuclideanCliffordAlgebra (2 * m)) :
    cliffordComplexGenHom m (involute x) =
      diracChirality m * cliffordComplexGenHom m x * diracChirality m := by
  have h : (cliffordComplexGenHom m).comp involute =
      (chiralityConj m).comp (cliffordComplexGenHom m) := by
    refine CliffordAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, involute_ι,
      map_neg, chiralityConj, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [mul_assoc, cliffordComplexGenHom_ι_mul_diracChirality, mul_neg, ← mul_assoc,
      diracChirality_mul_self, one_mul]
  exact AlgHom.congr_fun h x

theorem mem_evenOdd_zero_of_involute_eq {a : EuclideanCliffordAlgebra (2 * m)}
    (h : involute a = a) : a ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0 := by
  have hsup := (evenOdd_isCompl (euclideanQuadraticForm (2 * m))).sup_eq_top
  obtain ⟨a₀, ha₀, a₁, ha₁, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_top (x := a))
  rw [map_add, involute_eq_of_mem_even ha₀, involute_eq_of_mem_odd ha₁, add_right_inj,
    neg_eq_iff_add_eq_zero, ← two_smul ℝ, smul_eq_zero] at h
  rw [h.resolve_left two_ne_zero, add_zero]
  exact ha₀

/-- **The matrices commuting with `θ` are the complex span of the even part.** -/
theorem mem_span_even_of_commute {A : 𝕄} (hA : Commute (diracChirality m) A) :
    A ∈ Submodule.span ℂ
      (cliffordComplexGenHom m '' (evenOdd (euclideanQuadraticForm (2 * m)) 0)) := by
  set E := Submodule.span ℂ
    (cliffordComplexGenHom m '' (evenOdd (euclideanQuadraticForm (2 * m)) 0))
  have key : ∀ z : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (2 * m), ∃ B ∈ E, ∃ C : 𝕄,
      diracChirality m * C = -(C * diracChirality m) ∧ complexCliffordHom m z = B + C := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c a =>
      set a₀ := (2⁻¹ : ℝ) • (a + involute a)
      set a₁ := (2⁻¹ : ℝ) • (a - involute a)
      have h₀ : involute a₀ = a₀ := by
        simp only [a₀, map_smul, map_add, involute_involute, add_comm]
      have h₁ : involute a₁ = -a₁ := by
        simp only [a₁, map_smul, map_sub, involute_involute, ← smul_neg, neg_sub]
      refine ⟨c • cliffordComplexGenHom m a₀, Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨a₀, mem_evenOdd_zero_of_involute_eq m h₀, rfl⟩), c • cliffordComplexGenHom m a₁, ?_, ?_⟩
      · have := cliffordComplexGenHom_involute m a₁
        rw [h₁, map_neg] at this
        rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]
        congr 1
        have h2 := congrArg (· * diracChirality m) this
        simp only [mul_assoc, diracChirality_mul_self, mul_one, neg_mul] at h2
        rw [← h2]
      · rw [complexCliffordHom_tmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
          ← smul_add, ← map_add]
        congr 2
        simp only [a₀, a₁]
        module
    | add x y hx hy =>
      obtain ⟨B, hB, C, hC, hxe⟩ := hx
      obtain ⟨B', hB', C', hC', hye⟩ := hy
      refine ⟨B + B', E.add_mem hB hB', C + C', ?_, by rw [map_add, hxe, hye]; abel⟩
      rw [mul_add, add_mul, hC, hC', neg_add]
  have hE : ∀ B ∈ E, Commute (diracChirality m) B := fun B hB => by
    induction hB using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨e, he, rfl⟩ := hy
      exact commute_diracChirality_of_mem_even m he
    | zero => exact Commute.zero_right _
    | add x y _ _ hx hy => exact hx.add_right hy
    | smul c x _ hx => exact hx.smul_right c
  obtain ⟨z, rfl⟩ := (complexCliffordHom_bijective m).2 A
  obtain ⟨B, hB, C, hC, hz⟩ := key z
  have hBc := hE B hB
  have hCc : Commute (diracChirality m) C := by
    have := hA.sub_right hBc
    rwa [hz, add_sub_cancel_left] at this
  have hC0 : C = 0 := by
    have h1 : C * diracChirality m = 0 := by
      have := hCc.eq
      rw [hC, eq_comm, ← sub_eq_zero, sub_neg_eq_add, ← two_smul ℂ, smul_eq_zero] at this
      exact this.resolve_left two_ne_zero
    rw [← mul_one C, ← diracChirality_mul_self, ← mul_assoc, h1, zero_mul]
  rw [hz, hC0, add_zero]
  exact hB

/-- **The Weyl spinors are irreducible** under the even part, hence under `ℂ⁺_{2m}`: a nonzero
subspace of `S^ε` (`ε = ±1`) kept by the even elements is all of `S^ε`. -/
theorem weylSpinor_irreducible {ε : ℂ} (hε : ε * ε = 1) (W : Submodule ℂ (Fin (2 ^ m) → ℂ))
    (hWS : W ≤ weylSpinor m ε) (hW : W ≠ ⊥)
    (h : ∀ e ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0, ∀ v ∈ W,
      cliffordComplexGenHom m e *ᵥ v ∈ W) : W = weylSpinor m ε := by
  refine le_antisymm hWS fun w hw => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hv0 (funext hc)
  set A' : 𝕄 := Matrix.of fun i k => if k = j then w i / v j else 0
  have hA'v : A' *ᵥ v = w := by
    funext i
    simp [A', mulVec, dotProduct, div_mul_cancel₀ _ hj]
  set P : 𝕄 := (2⁻¹ : ℂ) • (1 + ε • diracChirality m)
  have hP : ∀ u ∈ weylSpinor m ε, P *ᵥ u = u := fun u hu => by
    rw [mem_weylSpinor] at hu
    simp only [P, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, hu, smul_smul, hε, one_smul]
    module
  have hθP : diracChirality m * P = ε • P := by
    simp only [P, mul_smul_comm, mul_add, mul_one, diracChirality_mul_self, smul_add, smul_smul]
    match_scalars <;> first | ring1 | linear_combination (-(1 / 2 : ℂ)) * hε
  have hPθ : P * diracChirality m = ε • P := by
    simp only [P, smul_mul_assoc, add_mul, one_mul, diracChirality_mul_self, smul_add, smul_smul]
    match_scalars <;> first | ring1 | linear_combination (-(1 / 2 : ℂ)) * hε
  have hA : Commute (diracChirality m) (P * A' * P) := by
    have e1 : diracChirality m * (P * A' * P) = ε • (P * A' * P) := by
      rw [← mul_assoc, ← mul_assoc, hθP, smul_mul_assoc, smul_mul_assoc]
    have e2 : P * A' * P * diracChirality m = ε • (P * A' * P) := by
      rw [mul_assoc, hPθ, mul_smul_comm]
    rw [Commute, SemiconjBy, e1, e2]
  have hmem := mem_span_even_of_commute m hA
  have hWE : ∀ B ∈ Submodule.span ℂ
      (cliffordComplexGenHom m '' (evenOdd (euclideanQuadraticForm (2 * m)) 0)), B *ᵥ v ∈ W :=
    fun B hB => by
      induction hB using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨e, he, rfl⟩ := hy
        exact h e he v hv
      | zero => simp
      | add x y _ _ hx hy => rw [add_mulVec]; exact W.add_mem hx hy
      | smul c x _ hx => rw [smul_mulVec]; exact W.smul_mem c hx
  have hAv : (P * A' * P) *ᵥ v = w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP v (hWS hv), hA'v, hP w hw]
  rw [← hAv]
  exact hWE _ hmem

/-- **`S⁺` and `S⁻` are inequivalent**: a linear map carrying `S⁺` into `S⁻` and commuting with
the even part on `S⁺` vanishes there, since `θ = i^m γ_N`, `e_N` even, acts as `1` on `S⁺` and as
`−1` on `S⁻`. -/
theorem eq_zero_of_intertwine_weylSpinor (T : (Fin (2 ^ m) → ℂ) →ₗ[ℂ] Fin (2 ^ m) → ℂ)
    (hTS : ∀ v ∈ weylSpinor m 1, T v ∈ weylSpinor m (-1))
    (hT : ∀ e ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0, ∀ v ∈ weylSpinor m 1,
      T (cliffordComplexGenHom m e *ᵥ v) = cliffordComplexGenHom m e *ᵥ T v)
    {v : Fin (2 ^ m) → ℂ} (hv : v ∈ weylSpinor m 1) : T v = 0 := by
  have hN : euclideanPseudoscalar (2 * m) ∈ evenOdd (euclideanQuadraticForm (2 * m)) 0 := by
    have := euclideanCliffordMonomial_mem_evenOdd (n := 2 * m) Finset.univ
    rwa [Finset.card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat,
      show (2 : ZMod 2) = 0 from rfl, zero_mul] at this
  have h1 := hT _ hN v hv
  have hθv : diracChirality m *ᵥ v = v := by rw [(mem_weylSpinor m).mp hv, one_smul]
  have hθT : diracChirality m *ᵥ T v = -T v := by
    rw [(mem_weylSpinor m).mp (hTS v hv), neg_one_smul]
  have e1 : T (diracChirality m *ᵥ v) = diracChirality m *ᵥ T v := by
    rw [diracChirality, smul_mulVec, smul_mulVec, map_smul, h1]
  rw [hθv, hθT, eq_neg_iff_add_eq_zero, ← two_smul ℂ, smul_eq_zero] at e1
  exact e1.resolve_left two_ne_zero

section Groups

variable {m}

/-- The generator `eᵢ` lies in `Pin(n)`. -/
theorem gen_mem_pinGroup {n : ℕ} (i : Fin n) :
    ι (euclideanQuadraticForm n) (standardBasisVector i) ∈ pinGroup (euclideanQuadraticForm n) := by
  have hsq : ι (euclideanQuadraticForm n) (standardBasisVector i) *
      ι (euclideanQuadraticForm n) (standardBasisVector i) = -1 := by
    rw [ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]
  let u : (EuclideanCliffordAlgebra n)ˣ :=
    ⟨ι _ (standardBasisVector i), -ι _ (standardBasisVector i), by rw [mul_neg, hsq, neg_neg],
      by rw [neg_mul, hsq, neg_neg]⟩
  refine pinGroup.units_mem_iff (x := u) |>.mpr ⟨Subgroup.subset_closure ⟨_, rfl⟩, ?_⟩
  rw [Unitary.mem_iff]
  exact ⟨by change star (ι _ _) * ι _ _ = 1; rw [star_ι, neg_mul, hsq, neg_neg],
    by change ι _ _ * star (ι _ _) = 1; rw [star_ι, mul_neg, hsq, neg_neg]⟩

theorem gen_mul_gen_mem_spinGroup {n : ℕ} (i j : Fin n) :
    ι (euclideanQuadraticForm n) (standardBasisVector i) *
      ι (euclideanQuadraticForm n) (standardBasisVector j) ∈ spinGroup (euclideanQuadraticForm n) :=
  ⟨mul_mem (gen_mem_pinGroup i) (gen_mem_pinGroup j), by
    show _ ∈ Subalgebra.toSubmodule (even (euclideanQuadraticForm n))
    rw [even_toSubmodule]
    exact ι_mul_ι_mem_evenOdd_zero _ _ _⟩

/-- A real algebra map out of `Cl_{0,n}` is determined, on a subspace, by the generators. -/
theorem mulVec_mem_of_gen {n N : ℕ}
    (f : EuclideanCliffordAlgebra n →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ) (W : Submodule ℂ (Fin N → ℂ))
    (h : ∀ i, ∀ v ∈ W, f (ι _ (standardBasisVector i)) *ᵥ v ∈ W) (a : EuclideanCliffordAlgebra n) :
    ∀ v ∈ W, f a *ᵥ v ∈ W := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    intro v hv
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    exact Submodule.smul_of_tower_mem _ r hv
  | ι u =>
    intro v hv
    rw [ι_eq_sum_smul_generator, map_sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_mulVec]
    exact Submodule.smul_of_tower_mem _ _ (h i v hv)
  | mul x y hx hy =>
    intro v hv
    rw [map_mul, ← mulVec_mulVec]
    exact hx _ (hy v hv)
  | add x y hx hy =>
    intro v hv
    rw [map_add, add_mulVec]
    exact W.add_mem (hx v hv) (hy v hv)

/-- An intertwiner on the generators intertwines the whole algebra. -/
theorem intertwine_of_gen {n N : ℕ}
    (f g : EuclideanCliffordAlgebra n →ₐ[ℝ] Matrix (Fin N) (Fin N) ℂ)
    (T : (Fin N → ℂ) →ₗ[ℂ] Fin N → ℂ)
    (h : ∀ i v, T (f (ι _ (standardBasisVector i)) *ᵥ v) = g (ι _ (standardBasisVector i)) *ᵥ T v)
    (a : EuclideanCliffordAlgebra n) : ∀ v, T (f a *ᵥ v) = g a *ᵥ T v := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    intro v
    rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec,
      smul_mulVec, one_mulVec, LinearMap.map_smul_of_tower]
  | ι u =>
    intro v
    simp only [ι_eq_sum_smul_generator u, map_sum, map_smul, Matrix.sum_mulVec,
      smul_mulVec, LinearMap.map_smul_of_tower, h]
  | mul x y hx hy =>
    intro v
    rw [map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, hx, hy]
  | add x y hx hy =>
    intro v
    rw [map_add, map_add, add_mulVec, add_mulVec, map_add, hx, hy]

/-- **`Pin(2m)` acts unitarily on the Dirac spinors** [DSS92, I.4.6.2, p. 107]: the Hermitian
product of `ℂ^{2^m}` is `Pin(2m)`-invariant, `γ(s)ᴴ γ(s) = γ(s̄ s) = 1`. -/
theorem cliffordComplexGenHom_mem_unitaryGroup {s : EuclideanCliffordAlgebra (2 * m)}
    (hs : s ∈ pinGroup (euclideanQuadraticForm (2 * m))) :
    cliffordComplexGenHom m s ∈ Matrix.unitaryGroup (Fin (2 ^ m)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← cliffordComplexGenHom_star,
    ← map_mul, pinGroup.mul_star_self_of_mem hs, map_one]

/-- **The Dirac spinors are an irreducible `Pin(2m)`-module** [DSS92, I.4.4.1, p. 98]: `Pin(2m)`
contains the generators, so a subspace it keeps is kept by `ℂ_{2m}`. -/
theorem eq_top_of_pinGroup_mulVec_mem (W : Submodule ℂ (Fin (2 ^ m) → ℂ)) (hW : W ≠ ⊥)
    (h : ∀ s ∈ pinGroup (euclideanQuadraticForm (2 * m)), ∀ v ∈ W,
      cliffordComplexGenHom m s *ᵥ v ∈ W) : W = ⊤ := by
  have hall := mulVec_mem_of_gen (cliffordComplexGenHom m) W
    fun i v hv => h _ (gen_mem_pinGroup i) v hv
  refine eq_top_of_mulVec_mem m W hW fun x v hv => ?_
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    rw [complexCliffordHom_tmul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      smul_mulVec]
    exact W.smul_mem z (hall a v hv)
  | add x y hx hy =>
    rw [map_add, add_mulVec]
    exact W.add_mem hx hy

/-- **The Weyl spinors are irreducible `Spin(2m)`-modules** [DSS92, I.4.4.1, p. 98]: `Spin(2m)`
contains the products `eᵢ eⱼ`, so a subspace of `S^ε` it keeps is kept by the even part. -/
theorem weylSpinor_eq_of_spinGroup_mulVec_mem {ε : ℂ} (hε : ε * ε = 1)
    (W : Submodule ℂ (Fin (2 ^ m) → ℂ)) (hWS : W ≤ weylSpinor m ε) (hW : W ≠ ⊥)
    (h : ∀ s ∈ spinGroup (euclideanQuadraticForm (2 * m)), ∀ v ∈ W,
      cliffordComplexGenHom m s *ᵥ v ∈ W) : W = weylSpinor m ε := by
  refine weylSpinor_irreducible m hε W hWS hW fun e he => ?_
  induction e, he using CliffordAlgebra.even_induction with
  | algebraMap r =>
    intro v hv
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    exact Submodule.smul_of_tower_mem _ r hv
  | add x y _ _ hx hy =>
    intro v hv
    rw [map_add, add_mulVec]
    exact W.add_mem (hx v hv) (hy v hv)
  | ι_mul_ι_mul a b x _ hx =>
    intro v hv
    rw [map_mul, ← mulVec_mulVec, ι_eq_sum_smul_generator a,
      ι_eq_sum_smul_generator b, Finset.sum_mul_sum, map_sum,
      Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_sum, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [smul_mul_smul_comm, map_smul, smul_mulVec]
    exact Submodule.smul_of_tower_mem _ _ (h _ (gen_mul_gen_mem_spinGroup i j) _ (hx v hv))

/-- A matrix commuting with the generators commutes with every `γ(x)`. -/
theorem commute_cliffordComplexGenHom_of_gen {H : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : ∀ i, Commute (complexCliffordGen m i) H) (x : EuclideanCliffordAlgebra (2 * m)) :
    Commute (cliffordComplexGenHom m x) H := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r H
  | ι v =>
    rw [ι_eq_sum_smul_generator, map_sum]
    refine Commute.sum_left _ _ _ fun i _ => ?_
    rw [map_smul, cliffordComplexGenHom_ι_standardBasisVector]
    exact (h i).smul_left _
  | mul x y hx hy => rw [map_mul]; exact hx.mul_left hy
  | add x y hx hy => rw [map_add]; exact hx.add_left hy

/-- **Schur's lemma for `S_{2m}`**: a matrix commuting with every `γ(x)` is a scalar, `ℂ_{2m}`
being all of `ℂ(2^m)`. -/
theorem exists_eq_smul_one_of_commute {H : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : ∀ x : EuclideanCliffordAlgebra (2 * m), Commute (cliffordComplexGenHom m x) H) :
    ∃ c : ℂ, H = c • 1 := by
  have hall : ∀ A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ, Commute A H := fun A => by
    obtain ⟨y, rfl⟩ := (complexCliffordHom_bijective m).2 A
    induction y using TensorProduct.inductionOn with
    | tmul z x =>
      rw [complexCliffordHom_tmul]
      exact (Algebra.commute_algebraMap_left z H).mul_left (h x)
    | add x y hx hy => rw [map_add]; exact hx.add_left hy
  obtain ⟨c, hc⟩ := mem_range_scalar_of_commute_single fun i j _ => hall _
  exact ⟨c, by rw [← hc, scalar_apply, smul_one_eq_diagonal]⟩

/-- **The `Pin(2m)`-invariant Hermitian structure on `S_{2m}` is unique up to a real factor**
[DSS92, I.4.6.2, Theorem 1, p. 107]: if `γ(s)ᴴ H γ(s) = H` for every `s ∈ Pin(2m)` then `H` is a
scalar, real when `H` is Hermitian, the generators being in `Pin(2m)` and skew-Hermitian. -/
theorem exists_eq_smul_one_of_pinGroup_invariant {H : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (h : ∀ s ∈ pinGroup (euclideanQuadraticForm (2 * m)),
      (cliffordComplexGenHom m s)ᴴ * H * cliffordComplexGenHom m s = H) :
    ∃ c : ℂ, H = c • 1 := by
  refine exists_eq_smul_one_of_commute (commute_cliffordComplexGenHom_of_gen fun i => ?_)
  have hi := h _ (gen_mem_pinGroup i)
  rw [cliffordComplexGenHom_ι_standardBasisVector, complexCliffordGen_conjTranspose] at hi
  have hsq := complexCliffordGen_mul_self m i
  calc complexCliffordGen m i * H
      = complexCliffordGen m i * (-complexCliffordGen m i * H * complexCliffordGen m i) := by
        rw [hi]
    _ = -(complexCliffordGen m i * complexCliffordGen m i) * H * complexCliffordGen m i := by
        noncomm_ring
    _ = H * complexCliffordGen m i := by rw [hsq, neg_neg, one_mul]

theorem exists_real_of_pinGroup_invariant {H : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ}
    (hH : Hᴴ = H)
    (h : ∀ s ∈ pinGroup (euclideanQuadraticForm (2 * m)),
      (cliffordComplexGenHom m s)ᴴ * H * cliffordComplexGenHom m s = H) :
    ∃ r : ℝ, H = (r : ℂ) • 1 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_pinGroup_invariant h
  rw [conjTranspose_smul, conjTranspose_one] at hH
  have h00 := congrFun (congrFun hH ⟨0, by positivity⟩) ⟨0, by positivity⟩
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  refine ⟨c.re, ?_⟩
  congr 1
  exact (Complex.conj_eq_iff_re.mp h00).symm

end Groups

end CliffordAnalysis
