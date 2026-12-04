/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureCentre
public import CliffordAnalysis.Algebra.CliffordLipschitz

/-!
# The kernel of the twisted action on `ℝ_{p,q}`

[DSS92, I.1.10.1, p. 71]: the kernel of the twisted adjoint action `v ↦ ŝ v s⁻¹` of the Clifford
group of `ℝ_{p,q}` is `ℝ ∖ {0}`, for every signature, through the monomial basis of
`Euclidean/SignatureCentre.lean`; `Spherical/Spin/CliffordGroup.lean` reads it for `Cl_{0,n}`
(`eq_algebraMap_of_involute_mul_ι`):

* `involute_sigMonomial`, `sigRepr_involute` — `ê_S = (−1)^{|S|} e_S`, coefficientwise.
* `sigRepr_gen_mul_mul_gen` — the coefficients of `e_i y e_i` are `(−1)^{|S ∖ {i}|} e_i² y_S`.
* `eq_zero_of_involute_eq_neg_of_anticommute_sigVec` — an odd element anticommuting with every
  generator vanishes.
* `sigZeroEquivEuclidean_ι`, `sigZeroEquivEuclidean_involute`, `sigZeroIsometryEquiv_sigVec` —
  `ℝ_{0,n} ≅ Cl_{0,n}` on vectors and the main involution, through which `Cl_{0,n}` reads the
  results.
* `exists_eq_algebraMap_of_involute_mul_ι_sigQuadraticForm` — **if `â v = v a` for every vector
  `v`, then `a ∈ ℝ`**: the even part commutes with the vectors, so is central and even, hence real;
  the odd part anticommutes with them, hence vanishes.
* `twistedActionHom_sigQuadraticForm_eq_one_iff` — **the kernel of the twisted action of the
  Lipschitz group (`Algebra/CliffordLipschitz.lean`) is the nonzero scalars**.

## Deviations from the source

The argument is the library's for `Cl_{0,n}`, with `e_i² = ±1`.  `p + q = 0` is allowed: then
`ℝ_{0,0} = ℝ`.  The source's statement is for its Clifford group `Γ(p, q)`; here for mathlib's
Lipschitz group, which it contains; they agree by Cartan–Dieudonné
(`Euclidean/SignatureCartanDieudonne.lean`), not restated.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

local notation "𝔤" i:max => ι (sigQuadraticForm _ _) (sigVec _ _ i)

/-- `e_S` has parity `|S|`. -/
theorem involute_sigMonomial (S : Finset (Fin (p + q))) :
    involute (sigMonomial p q S) = ((-1 : ℝ) ^ S.card) • sigMonomial p q S := by
  rw [sigMonomial, involute_cliffordListProd, length_sigMonomialList]

/-- The coefficients of `ŷ`: `(−1)^{|S|} y_S`. -/
theorem sigRepr_involute (y : SigCliffordAlgebra p q) (S : Finset (Fin (p + q))) :
    (sigCliffordBasis p q).repr (involute y) S =
      (-1 : ℝ) ^ S.card * (sigCliffordBasis p q).repr y S := by
  have hb : ∀ T, involute (sigCliffordBasis p q T) =
      ((-1 : ℝ) ^ T.card) • sigCliffordBasis p q T := fun T => by
    rw [sigCliffordBasis_eq_sigMonomial, involute_sigMonomial]
  conv_lhs => rw [← (sigCliffordBasis p q).sum_repr y]
  simp only [map_sum, map_smul, hb, smul_smul, Module.Basis.repr_self,
    Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- The coefficients of `e_i y e_i`: `(−1)^{|S ∖ {i}|} e_i² y_S`. -/
theorem sigRepr_gen_mul_mul_gen (i : Fin (p + q)) (y : SigCliffordAlgebra p q)
    (S : Finset (Fin (p + q))) :
    (sigCliffordBasis p q).repr (ι (sigQuadraticForm p q) (sigVec p q i) * y *
        ι (sigQuadraticForm p q) (sigVec p q i)) S =
      (-1 : ℝ) ^ (S.erase i).card * sigQuadraticForm p q (sigVec p q i) *
        (sigCliffordBasis p q).repr y S := by
  set g := ι (sigQuadraticForm p q) (sigVec p q i)
  have hgg : g * g = algebraMap ℝ _ (sigQuadraticForm p q (sigVec p q i)) := ι_sq_scalar _ _
  have hsum : g * y * g = ∑ T, ((sigCliffordBasis p q).repr y T *
      ((-1 : ℝ) ^ (T.erase i).card * sigQuadraticForm p q (sigVec p q i))) •
        sigCliffordBasis p q T := by
    conv_lhs => rw [← (sigCliffordBasis p q).sum_repr y]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine sum_congr rfl fun T _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, sigCliffordBasis_eq_sigMonomial, sigGen_mul_sigMonomial,
      smul_mul_assoc, mul_assoc, hgg, ← Algebra.commutes, ← Algebra.smul_def, smul_smul,
      smul_smul, mul_assoc]
  rw [hsum]
  simp only [map_sum, map_smul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- An odd element anticommuting with every generator vanishes. -/
theorem eq_zero_of_involute_eq_neg_of_anticommute_sigVec {a : SigCliffordAlgebra p q}
    (hinv : involute a = -a)
    (hanti : ∀ i, ι (sigQuadraticForm p q) (sigVec p q i) * a =
      -(a * ι (sigQuadraticForm p q) (sigVec p q i))) : a = 0 := by
  refine (sigCliffordBasis p q).ext_elem fun S => ?_
  rw [map_zero, Finsupp.zero_apply]
  by_contra hS
  -- odd: `|S|` is odd
  have hodd : Odd S.card := by
    have h1 := congrArg (fun z => (sigCliffordBasis p q).repr z S) hinv
    simp only [sigRepr_involute, map_neg, Finsupp.neg_apply] at h1
    by_contra hev
    rw [Nat.not_odd_iff_even.mp hev |>.neg_one_pow, one_mul] at h1
    exact hS (by linarith)
  -- anticommuting: every `|S ∖ {i}|` is odd
  have hall : ∀ i, Odd (S.erase i).card := fun i => by
    have hc := sigQuadraticForm_sigVec_ne_zero (p := p) (q := q) i
    have h2 : ι (sigQuadraticForm p q) (sigVec p q i) * a * ι (sigQuadraticForm p q) (sigVec p q i)
        = -(sigQuadraticForm p q (sigVec p q i) • a) := by
      rw [hanti, neg_mul, mul_assoc, ι_sq_scalar, ← Algebra.commutes, ← Algebra.smul_def]
    have h3 := congrArg (fun z => (sigCliffordBasis p q).repr z S) h2
    simp only [sigRepr_gen_mul_mul_gen, map_neg, map_smul, Finsupp.neg_apply, Finsupp.smul_apply,
      smul_eq_mul] at h3
    by_contra hev
    rw [Nat.not_odd_iff_even.mp hev |>.neg_one_pow, one_mul] at h3
    have : sigQuadraticForm p q (sigVec p q i) * (sigCliffordBasis p q).repr a S = 0 := by
      linarith
    exact hS ((mul_eq_zero.mp this).resolve_left hc)
  -- so `S = univ` with `|S| − 1` odd, contradicting `|S|` odd
  obtain ⟨i, hi⟩ : ∃ i, i ∈ S := card_pos.mp hodd.pos
  have := hall i
  rw [card_erase_of_mem hi] at this
  have hpos := card_pos.mpr ⟨i, hi⟩
  obtain ⟨m, hm⟩ := this
  obtain ⟨k, hk⟩ := hodd
  omega

/-- **The kernel of the twisted action is `ℝ`** [DSS92, I.1.10.1, p. 71]: in `ℝ_{p,q}`, if
`â v = v a` for every vector `v`, then `a` is a scalar. -/
theorem exists_eq_algebraMap_of_involute_mul_ι_sigQuadraticForm {a : SigCliffordAlgebra p q}
    (h : ∀ v, involute a * ι (sigQuadraticForm p q) v = ι (sigQuadraticForm p q) v * a) :
    ∃ r : ℝ, a = algebraMap ℝ _ r := by
  have h' : ∀ v, a * ι (sigQuadraticForm p q) v = ι (sigQuadraticForm p q) v * involute a :=
    fun v => by
      have := congrArg involute (h v)
      simp only [map_mul, involute_involute, involute_ι, mul_neg, neg_mul, neg_inj] at this
      exact this
  set a₀ := (2⁻¹ : ℝ) • (a + involute a) with ha₀
  set a₁ := (2⁻¹ : ℝ) • (a - involute a) with ha₁
  have ha : a = a₀ + a₁ := by rw [ha₀, ha₁]; module
  have h0inv : involute a₀ = a₀ := by
    rw [ha₀, map_smul, map_add, involute_involute, add_comm]
  have h1inv : involute a₁ = -a₁ := by
    rw [ha₁, map_smul, map_sub, involute_involute, ← smul_neg, neg_sub]
  have h0comm : ∀ v, a₀ * ι (sigQuadraticForm p q) v = ι (sigQuadraticForm p q) v * a₀ :=
    fun v => by
      rw [ha₀, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h' v, h v, add_comm]
  have h1anti : ∀ i, ι (sigQuadraticForm p q) (sigVec p q i) * a₁ =
      -(a₁ * ι (sigQuadraticForm p q) (sigVec p q i)) := fun i => by
    rw [ha₁, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h' _, h _, ← smul_neg, neg_sub]
  have ha₁0 : a₁ = 0 := eq_zero_of_involute_eq_neg_of_anticommute_sigVec h1inv h1anti
  have hcen : a₀ ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) :=
    mem_center_sigCliffordAlgebra_of_forall_commute fun i => (h0comm _).symm
  clear_value a₀ a₁
  have hz : ∀ S, S ≠ ∅ → (sigCliffordBasis p q).repr a₀ S = 0 := fun S hS0 => by
    by_contra hS
    rcases (mem_center_sigCliffordAlgebra_iff a₀).mp hcen S hS with h1 | ⟨h1, hn⟩
    · exact hS0 h1
    · have h2 := congrArg (fun z => (sigCliffordBasis p q).repr z S) h0inv
      simp only [sigRepr_involute] at h2
      rw [h1, card_univ, Fintype.card_fin, hn.neg_one_pow] at h2
      exact hS (by rw [h1]; linarith)
  refine ⟨(sigCliffordBasis p q).repr a₀ ∅, ?_⟩
  rw [ha, ha₁0, add_zero]
  conv_lhs => rw [← (sigCliffordBasis p q).sum_repr a₀]
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by rw [hz S hS, zero_smul])
    (fun h => absurd (mem_univ _) h), sigCliffordBasis_empty, Algebra.algebraMap_eq_smul_one]

/-- **The kernel of the twisted adjoint action of the Lipschitz group of `ℝ_{p,q}` is `ℝ*`**
[DSS92, I.1.10.1, p. 71]: `ρ(s) = 1` iff `s` is a (nonzero) scalar. -/
theorem twistedActionHom_sigQuadraticForm_eq_one_iff (x : lipschitzGroup (sigQuadraticForm p q)) :
    twistedActionHom x = 1 ↔
      ∃ r : ℝ, (((x : (SigCliffordAlgebra p q)ˣ)) : SigCliffordAlgebra p q) = algebraMap ℝ _ r := by
  set X : SigCliffordAlgebra p q := ((x : (SigCliffordAlgebra p q)ˣ) : SigCliffordAlgebra p q)
  set Xi : SigCliffordAlgebra p q := ((x⁻¹ : (SigCliffordAlgebra p q)ˣ) : SigCliffordAlgebra p q)
  have hXX : Xi * X = 1 := by simp [X, Xi]
  have hXX' : X * Xi = 1 := by simp [X, Xi]
  constructor
  · intro h
    refine exists_eq_algebraMap_of_involute_mul_ι_sigQuadraticForm fun v => ?_
    have hv := congrArg (fun f : Module.End ℝ _ => ι (sigQuadraticForm p q) (f v)) h
    simp only [one_apply_eq_self] at hv
    change ι _ (twistedAction x v) = ι _ v at hv
    rw [ι_twistedAction] at hv
    have := congrArg (· * X) hv
    rwa [mul_assoc, hXX, mul_one] at this
  · rintro ⟨r, hr⟩
    refine LinearMap.ext fun v => cliffordι_injective (sigQuadraticForm p q) ?_
    change ι _ (twistedAction x v) = ι _ v
    rw [ι_twistedAction]
    change involute X * _ * Xi = _
    rw [hr, AlgHom.commutes, Algebra.commutes, mul_assoc, ← hr, hXX', mul_one]

/-! ### `ℝ_{0,n} ≅ Cl_{0,n}` -/

/-- `ℝ_{0,n} ≅ Cl_{0,n}` maps vectors to vectors. -/
theorem sigZeroEquivEuclidean_ι (n : ℕ) (v : (Fin 0 → ℝ) × (Fin n → ℝ)) :
    sigZeroEquivEuclidean n (ι (sigQuadraticForm 0 n) v) =
      ι (euclideanQuadraticForm n) (sigZeroIsometryEquiv n v) :=
  CliffordAlgebra.map_apply_ι _ v

/-- `ℝ_{0,n} ≅ Cl_{0,n}` commutes with the main involution. -/
theorem sigZeroEquivEuclidean_involute (n : ℕ) (b : SigCliffordAlgebra 0 n) :
    sigZeroEquivEuclidean n (involute b) = involute (sigZeroEquivEuclidean n b) := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => simp only [AlgHom.commutes, AlgEquiv.commutes]
  | ι v => rw [involute_ι, map_neg, sigZeroEquivEuclidean_ι, involute_ι]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, map_mul, map_mul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- `ℝ^{0,n} ≅ ℝ^n` maps the basis vector `e_i` to the standard basis vector `e_i`. -/
theorem sigZeroIsometryEquiv_sigVec (n : ℕ) (i : Fin (0 + n)) :
    sigZeroIsometryEquiv n (sigVec 0 n i) = standardBasisVector (Fin.cast (zero_add n) i) := by
  funext j
  change (sigVec 0 n i).2 j = _
  simp [sigVec, finAppendLinearEquiv, standardBasisVector, Pi.single_apply, Fin.ext_iff]

end CliffordAnalysis
