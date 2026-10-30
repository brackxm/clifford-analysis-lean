/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.FischerTwoRowRank

/-!
# The rank of a system of functions and of a two-row function by determinants

[Fis18, §9, pp. 53–54]. The rank of `A(ξ; x)` is defined in `Scalar/FischerTwoRowRank.lean` as
the least `ρ` in a representation (65) `A = Q₁(ξ) P₁(x) + ⋯ + Q_ρ(ξ) P_ρ(x)`, and proved equal
to the rank of the `x`-Schar and of the `ξ`-Schar. This module adds the two determinant
descriptions of §9.

* p. 53, footnote: for any system `Q₁(ξ), …, Q_ρ(ξ)`, its rank (the rank of the smallest Schar
  containing these functions) is the rank of the matrix `Q_β(ξ^(α))`, `α, β = 1, …, ρ`, formed
  with the `ρν` variables `ξ^(α)_i`. Here the matrix is evaluated at points `ξ^(α) = p α`
  (`evalMatrix`): its rank never exceeds the rank of the system (`rank_evalMatrix_le`) and
  attains it at suitable points (`exists_rank_evalMatrix_eq`), so the rank of the system is
  the largest rank of the evaluated matrices (`finrank_span_eq_iSup_rank_evalMatrix`).
* p. 53: the case used in the text, rank `ρ`: `Q₁, …, Q_ρ` are linearly independent exactly
  when there are `ρ` points `ξ^(α)` with `|Q_β(ξ^(α))| ≠ 0`
  (`linearIndependent_iff_exists_det_evalMatrix_ne_zero`), that is, exactly when the
  determinant `|Q_β(ξ^(α))|` in the `ρν` variables `ξ^(α)_i` is not the zero polynomial
  (`linearIndependent_iff_det_systemMatrix_ne_zero`).
* pp. 53–54: the rank of `A(ξ; x)` is the least `ρ` for which the `(ρ + 1)`-rowed determinant
  `|A(ξ^(α); x^(β))|` in the `(ρ + 1)ν` variables `ξ^(α)_i` and the `(ρ + 1)n` variables
  `x^(β)_j` vanishes (`twoRowRank_eq_sInf_twoRowDetPoly`, `isLeast_twoRowRank`), from
  `rank A < m ↔ |A(ξ^(α); x^(β))|_{α, β = 1, …, m} = 0` (`twoRowRank_lt_iff_twoRowDetPoly`), and
  at the level of values from `rank A < m` exactly when `|A(p_α; q_β)| = 0` for all points
  (`twoRowRank_lt_iff_det_twoRowDetMatrix`).

Fischer's coefficients are complex; here they are real, and a polynomial over `ℝ` vanishes
exactly when it vanishes at every real point. Fischer calls both statements evident
("offenbar") and proves neither; the proofs here go through linear forms and the `x`-Schar.
The rank of the matrix of polynomials in the footnote is taken as the largest rank of its
real evaluations (its generic rank); for full rank `ρ` it is also stated with the
determinant polynomial itself.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial Matrix

variable {n ν : ℕ}

/-! ### Linearly independent subfamilies of a spanning family -/

/-- A family `v` whose span has rank at least `m` has `m` members `v (f 1), …, v (f m)` that
are linearly independent. -/
theorem exists_linearIndependent_comp_of_le_finrank {X V : Type*} [AddCommGroup V]
    [Module ℝ V] (v : X → V) {m : ℕ}
    (hm : m ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range v))) :
    ∃ f : Fin m → X, LinearIndependent ℝ (v ∘ f) := by
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent'.{_, _, 0} ℝ v
  have he : ∃ e : Fin m → κ, Function.Injective e := by
    rcases finite_or_infinite κ with hk | hk
    · have := Fintype.ofFinite κ
      have hc := finrank_span_eq_card hli
      rw [hsp] at hc
      obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := κ)
        (by rw [Fintype.card_fin, ← hc]; exact hm)
      exact ⟨e, e.injective⟩
    · exact ⟨fun i => Infinite.natEmbedding κ i,
        (Infinite.natEmbedding κ).injective.comp Fin.val_injective⟩
  obtain ⟨e, he⟩ := he
  exact ⟨a ∘ e, hli.comp e he⟩

/-! ### The matrix `Q_β(ξ^(α))` of a system of functions -/

/-- **The matrix `Q_β(ξ^(α))`** [Fis18, §9, p. 53, footnote] of a system of functions
`Q_β(ξ)` at points `ξ^(α) = p α`. -/
def evalMatrix {κ ι : Type*} (Q : ι → MvPolynomial (Fin ν) ℝ) (p : κ → Fin ν → ℝ) :
    Matrix κ ι ℝ :=
  Matrix.of fun α β => eval (p α) (Q β)

@[simp]
theorem evalMatrix_apply {κ ι : Type*} (Q : ι → MvPolynomial (Fin ν) ℝ) (p : κ → Fin ν → ℝ)
    (α : κ) (β : ι) : evalMatrix Q p α β = eval (p α) (Q β) :=
  rfl

/-- The evaluation of polynomials at the points `p α`, as a linear map to `κ → ℝ`; it sends
`Q_β` to the column `β` of `Q_β(ξ^(α))`. -/
def evalAtPoints {κ : Type*} (p : κ → Fin ν → ℝ) : MvPolynomial (Fin ν) ℝ →ₗ[ℝ] κ → ℝ :=
  LinearMap.pi fun α => (aeval (p α)).toLinearMap

theorem evalAtPoints_apply {κ : Type*} (p : κ → Fin ν → ℝ) (F : MvPolynomial (Fin ν) ℝ)
    (α : κ) : evalAtPoints p F α = eval (p α) F := by
  simp [evalAtPoints]

/-- **The matrix rank is at most the rank of the system** [Fis18, §9, p. 53, footnote]: at any
points, the rank of `Q_β(ξ^(α))` is at most the rank of the smallest Schar containing the
`Q_β`. -/
theorem rank_evalMatrix_le {κ ι : Type*} [Fintype ι]
    (Q : ι → MvPolynomial (Fin ν) ℝ) (p : κ → Fin ν → ℝ) :
    (evalMatrix Q p).rank ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range Q)) := by
  have := FiniteDimensional.span_of_finite ℝ (Set.finite_range Q)
  have hcol : Set.range (evalMatrix Q p).col = evalAtPoints p '' Set.range Q := by
    rw [← Set.range_comp]
    congr 1
  rw [rank_eq_finrank_span_cols, hcol, Submodule.span_image]
  exact Submodule.finrank_map_le _ _

/-- **Linearly independent functions have points with `|Q_β(ξ^(α))| ≠ 0`**
[Fis18, §9, p. 53, with the footnote]: if `Q₁, …, Q_m` are linearly independent, there are
points `ξ^(1), …, ξ^(m)` with nonvanishing determinant. A linear form on `ℝ^m` vanishing on
every vector `(Q_β(ξ))_β` would give a vanishing combination of the `Q_β`; so these vectors
span `ℝ^m`, and `m` of them are linearly independent. -/
theorem exists_det_evalMatrix_ne_zero {m : ℕ} {Q : Fin m → MvPolynomial (Fin ν) ℝ}
    (hQ : LinearIndependent ℝ Q) : ∃ p : Fin m → Fin ν → ℝ, (evalMatrix Q p).det ≠ 0 := by
  let g : (Fin ν → ℝ) → Fin m → ℝ := fun x β => eval x (Q β)
  have hspan : Submodule.span ℝ (Set.range g) = ⊤ := by
    by_contra hne
    obtain ⟨l, hl0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    let c : Fin m → ℝ := fun β => l fun j => if β = j then 1 else 0
    have hsum : ∑ β, c β • Q β = 0 := MvPolynomial.funext fun x => by
      have h1 : l (g x) = 0 := hle (Submodule.subset_span ⟨x, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at h1
      rw [map_sum, map_zero, ← h1]
      exact Finset.sum_congr rfl fun β _ => by rw [smul_eval, smul_eq_mul, mul_comm]
    have hc0 := Fintype.linearIndependent_iff.mp hQ c hsum
    refine hl0 (LinearMap.ext fun v => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp only [LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun β _ => by rw [show l _ = c β from rfl, hc0, smul_zero]
  obtain ⟨p, hp⟩ := exists_linearIndependent_comp_of_le_finrank g (m := m)
    (by rw [hspan, finrank_top, Module.finrank_fin_fun])
  refine ⟨p, ?_⟩
  have hu : IsUnit (evalMatrix Q p) := Matrix.linearIndependent_row_iff_isUnit.mp hp
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- Points with `|Q_β(ξ^(α))| ≠ 0` make `Q₁, …, Q_m` linearly independent: a vanishing
combination `∑ c_β Q_β` gives `Q_β(ξ^(α)) c = 0`. -/
theorem linearIndependent_of_det_evalMatrix_ne_zero {m : ℕ}
    {Q : Fin m → MvPolynomial (Fin ν) ℝ} {p : Fin m → Fin ν → ℝ}
    (hp : (evalMatrix Q p).det ≠ 0) : LinearIndependent ℝ Q := by
  refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
  have hv : evalMatrix Q p *ᵥ c = 0 := funext fun α => by
    have := congrArg (eval (p α)) hc
    simp only [map_sum, smul_eval, map_zero] at this
    simp only [mulVec, dotProduct, evalMatrix_apply, Pi.zero_apply, ← this]
    exact Finset.sum_congr rfl fun β _ => mul_comm _ _
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hp hv)

/-- **Linear independence by a determinant** [Fis18, §9, p. 53, with the footnote]:
`Q₁, …, Q_m` are linearly independent exactly when `|Q_β(ξ^(α))| ≠ 0` at suitable points. -/
theorem linearIndependent_iff_exists_det_evalMatrix_ne_zero {m : ℕ}
    (Q : Fin m → MvPolynomial (Fin ν) ℝ) :
    LinearIndependent ℝ Q ↔ ∃ p : Fin m → Fin ν → ℝ, (evalMatrix Q p).det ≠ 0 :=
  ⟨exists_det_evalMatrix_ne_zero, fun ⟨_, hp⟩ => linearIndependent_of_det_evalMatrix_ne_zero hp⟩

/-- **The rank of the matrix is attained** [Fis18, §9, p. 53, footnote]: for a system
`Q₁, …, Q_ρ` there are points `ξ^(1), …, ξ^(ρ)` at which the rank of `Q_β(ξ^(α))` is the rank
of the system. Linearly independent `Q_{β₁}, …, Q_{β_r}`, `r` the rank, have `r` points with
nonvanishing determinant; the remaining points are arbitrary. -/
theorem exists_rank_evalMatrix_eq {ρ : ℕ} (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) :
    ∃ p : Fin ρ → Fin ν → ℝ,
      (evalMatrix Q p).rank = Module.finrank ℝ (Submodule.span ℝ (Set.range Q)) := by
  set r := Module.finrank ℝ (Submodule.span ℝ (Set.range Q))
  have hr : r ≤ ρ := (finrank_range_le_card Q).trans_eq (Fintype.card_fin ρ)
  obtain ⟨f, hf⟩ := exists_linearIndependent_comp_of_le_finrank Q le_rfl
  obtain ⟨p', hp'⟩ := exists_det_evalMatrix_ne_zero hf
  set p : Fin ρ → Fin ν → ℝ := fun α => if h : (α : ℕ) < r then p' ⟨α, h⟩ else 0 with hpdef
  have hpp : ∀ α : Fin r, p (Fin.castLE hr α) = p' α := fun α => by
    simp [hpdef, α.isLt]
  refine ⟨p, le_antisymm (rank_evalMatrix_le Q p) ?_⟩
  have hli : LinearIndependent ℝ fun γ : Fin r => (evalMatrix Q p).col (f γ) := by
    refine Fintype.linearIndependent_iff.mpr fun c hc => ?_
    have hv : evalMatrix (Q ∘ f) p' *ᵥ c = 0 := funext fun α => by
      have := congrFun hc (Fin.castLE hr α)
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.col_apply, evalMatrix_apply, hpp,
        smul_eq_mul, Pi.zero_apply] at this
      simp only [mulVec, dotProduct, evalMatrix_apply, Function.comp_apply, Pi.zero_apply,
        ← this]
      exact Finset.sum_congr rfl fun β _ => mul_comm _ _
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hp' hv)
  rw [rank_eq_finrank_span_cols]
  calc r = Module.finrank ℝ (Submodule.span ℝ
        (Set.range fun γ : Fin r => (evalMatrix Q p).col (f γ))) := by
        rw [finrank_span_eq_card hli, Fintype.card_fin]
    _ ≤ _ := Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _))

/-- **The rank of a system is the rank of its matrix** [Fis18, §9, p. 53, footnote]: the rank of
`Q₁, …, Q_ρ` (of the smallest Schar containing them) is the largest rank of the matrix
`Q_β(ξ^(α))`, `α, β = 1, …, ρ`, over all points `ξ^(1), …, ξ^(ρ)`. -/
theorem finrank_span_eq_iSup_rank_evalMatrix {ρ : ℕ} (Q : Fin ρ → MvPolynomial (Fin ν) ℝ) :
    Module.finrank ℝ (Submodule.span ℝ (Set.range Q)) =
      ⨆ p : Fin ρ → Fin ν → ℝ, (evalMatrix Q p).rank := by
  obtain ⟨p, hp⟩ := exists_rank_evalMatrix_eq Q
  have hb : BddAbove (Set.range fun p : Fin ρ → Fin ν → ℝ => (evalMatrix Q p).rank) :=
    ⟨_, Set.forall_mem_range.mpr fun p => rank_evalMatrix_le Q p⟩
  exact le_antisymm (hp ▸ le_ciSup hb p) (ciSup_le fun p => rank_evalMatrix_le Q p)

/-! ### The determinant `|Q_β(ξ^(α))|` in `ρν` variables -/

/-- **The matrix `Q_β(ξ^(α))` in the `ρν` variables `ξ^(α)_i`** [Fis18, §9, p. 53, footnote]:
the entry `(α, β)` is `Q_β` with `ξ_i` replaced by the variable `ξ^(α)_i = X (α, i)`. -/
def systemMatrix {m : ℕ} (Q : Fin m → MvPolynomial (Fin ν) ℝ) :
    Matrix (Fin m) (Fin m) (MvPolynomial (Fin m × Fin ν) ℝ) :=
  Matrix.of fun α β => rename (Prod.mk α) (Q β)

/-- The determinant polynomial `|Q_β(ξ^(α))|` at a point `z` is the determinant of the
evaluated matrix at the points `ξ^(α)_i = z (α, i)`. -/
theorem eval_det_systemMatrix {m : ℕ} (Q : Fin m → MvPolynomial (Fin ν) ℝ)
    (z : Fin m × Fin ν → ℝ) :
    eval z (systemMatrix Q).det = (evalMatrix Q fun α i => z (α, i)).det := by
  rw [RingHom.map_det]
  congr 1
  ext α β
  simp [systemMatrix, eval_rename, Function.comp_def]

/-- **Linear independence by the determinant polynomial** [Fis18, §9, p. 53, with the
footnote]: `Q₁, …, Q_m` are linearly independent exactly when the determinant `|Q_β(ξ^(α))|`
in the `mν` variables `ξ^(α)_i` is not the zero polynomial. -/
theorem linearIndependent_iff_det_systemMatrix_ne_zero {m : ℕ}
    (Q : Fin m → MvPolynomial (Fin ν) ℝ) :
    LinearIndependent ℝ Q ↔ (systemMatrix Q).det ≠ 0 := by
  rw [linearIndependent_iff_exists_det_evalMatrix_ne_zero]
  constructor
  · rintro ⟨p, hp⟩ h0
    have := eval_det_systemMatrix Q fun z => p z.1 z.2
    rw [h0, map_zero] at this
    exact hp this.symm
  · intro h
    by_contra hall
    push Not at hall
    exact h (MvPolynomial.funext fun z => by
      rw [eval_det_systemMatrix, map_zero, hall])

/-! ### The determinants `|A(ξ^(α); x^(β))|` -/

/-- **The matrix `A(ξ^(α); x^(β))`** [Fis18, §9, p. 54] at points `ξ^(α) = p α` and
`x^(β) = q β`. -/
def twoRowDetMatrix {m : ℕ} (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (p : Fin m → Fin ν → ℝ)
    (q : Fin m → Fin n → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun α β => eval (Sum.elim (p α) (q β)) A

/-- For a representation (65), `A(ξ^(α); x^(β)) = ∑ₖ Qₖ(ξ^(α)) Pₖ(x^(β))` is the product of
the matrices `Qₖ(ξ^(α))` and `Pₖ(x^(β))ᵀ`. -/
theorem twoRowDetMatrix_twoRowRep {m : ℕ} {ι : Type*} [Fintype ι]
    (Q : ι → MvPolynomial (Fin ν) ℝ) (P : ι → MvPolynomial (Fin n) ℝ) (p : Fin m → Fin ν → ℝ)
    (q : Fin m → Fin n → ℝ) :
    twoRowDetMatrix (twoRowRep Q P) p q = evalMatrix Q p * (evalMatrix P q)ᵀ := by
  ext α β
  simp [twoRowDetMatrix, twoRowRep, Matrix.mul_apply, eval_rename, Function.comp_def]

/-- **The rank by determinants, at the level of values** [Fis18, §9, pp. 53–54]: `A(ξ; x)` has
rank less than `m` exactly when every `m`-rowed determinant `|A(ξ^(α); x^(β))|` vanishes. If
the rank is less than `m`, the matrix factors through a shortest representation (65); if it
is at least `m`, the `x`-Schar has `m` linearly independent members `A(ξ^(α); x)`, and points
`x^(β)` with `|A(ξ^(α); x^(β))| ≠ 0` exist. -/
theorem twoRowRank_lt_iff_det_twoRowDetMatrix (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (m : ℕ) :
    twoRowRank A < m ↔
      ∀ (p : Fin m → Fin ν → ℝ) (q : Fin m → Fin n → ℝ), (twoRowDetMatrix A p q).det = 0 := by
  constructor
  · intro h p q
    by_contra hne
    obtain ⟨Q, P, hA⟩ := exists_twoRowRep_twoRowRank A
    have hu : IsUnit (twoRowDetMatrix A p q) := (Matrix.isUnit_iff_isUnit_det _).mpr
      (Ne.isUnit hne)
    have hrk := Matrix.rank_of_isUnit _ hu
    rw [Fintype.card_fin, hA, twoRowDetMatrix_twoRowRep] at hrk
    have := (Matrix.rank_mul_le_left (evalMatrix Q p) (evalMatrix P q)ᵀ).trans
      (Matrix.rank_le_width (evalMatrix Q p))
    omega
  · intro h
    by_contra hle
    push Not at hle
    rw [twoRowRank_eq_finrank_twoRowXSchar] at hle
    obtain ⟨p, hp⟩ := exists_linearIndependent_comp_of_le_finrank (twoRowSpecRight A) hle
    obtain ⟨q, hq⟩ := exists_det_evalMatrix_ne_zero hp
    refine hq ?_
    have ht : evalMatrix (twoRowSpecRight A ∘ p) q = (twoRowDetMatrix A p q)ᵀ := by
      ext α β
      simp [twoRowDetMatrix, eval_twoRowSpecRight]
    rw [ht, det_transpose, h]

/-- **The determinant `|A(ξ^(α); x^(β))|` in its variables** [Fis18, §9, pp. 53–54]: the
`m`-rowed determinant formed with the `mν` variables `ξ^(α)_i = X (inl (α, i))` and the `mn`
variables `x^(β)_j = X (inr (β, j))`. -/
def twoRowDetPoly (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (m : ℕ) :
    MvPolynomial ((Fin m × Fin ν) ⊕ (Fin m × Fin n)) ℝ :=
  (Matrix.of fun α β : Fin m => rename (Sum.map (Prod.mk α) (Prod.mk β)) A).det

/-- The determinant polynomial at a point is the determinant of the evaluated matrix. -/
theorem eval_twoRowDetPoly (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (m : ℕ)
    (z : (Fin m × Fin ν) ⊕ (Fin m × Fin n) → ℝ) :
    eval z (twoRowDetPoly A m) =
      (twoRowDetMatrix A (fun α i => z (Sum.inl (α, i))) fun β j => z (Sum.inr (β, j))).det := by
  rw [twoRowDetPoly, RingHom.map_det]
  congr 1
  ext α β
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, eval_rename, twoRowDetMatrix]
  congr 2
  funext i
  rcases i with i | i <;> rfl

/-- **Rank less than `m` by the determinant polynomial** [Fis18, §9, pp. 53–54]: `A(ξ; x)` has
rank less than `m` exactly when the `m`-rowed determinant `|A(ξ^(α); x^(β))|` in the
variables `ξ^(α)_i`, `x^(β)_j` is the zero polynomial. -/
theorem twoRowRank_lt_iff_twoRowDetPoly (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) (m : ℕ) :
    twoRowRank A < m ↔ twoRowDetPoly A m = 0 := by
  rw [twoRowRank_lt_iff_det_twoRowDetMatrix]
  constructor
  · intro h
    exact MvPolynomial.funext fun z => by rw [eval_twoRowDetPoly, h, map_zero]
  · intro h p q
    have := eval_twoRowDetPoly A m (Sum.elim (fun z => p z.1 z.2) fun z => q z.1 z.2)
    rw [h, map_zero] at this
    exact this.symm

/-- **The rank as the least `ρ` with vanishing `(ρ + 1)`-rowed determinants**
[Fis18, §9, pp. 53–54]: the rank of `A(ξ; x)` is the least `ρ` for which the `(ρ + 1)`-rowed
determinant `|A(ξ^(α); x^(β))|` in the `(ρ + 1)ν` variables `ξ^(α)_i` and the `(ρ + 1)n`
variables `x^(β)_j` vanishes. -/
theorem isLeast_twoRowRank (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    IsLeast {ρ | twoRowDetPoly A (ρ + 1) = 0} (twoRowRank A) :=
  ⟨(twoRowRank_lt_iff_twoRowDetPoly A _).mp (Nat.lt_succ_self _),
    fun _ h => Nat.lt_succ_iff.mp ((twoRowRank_lt_iff_twoRowDetPoly A _).mpr h)⟩

/-- **The rank by determinants** [Fis18, §9, pp. 53–54]:
`rank A = min {ρ | |A(ξ^(α); x^(β))|_{α, β = 1, …, ρ + 1} = 0}`. -/
theorem twoRowRank_eq_sInf_twoRowDetPoly (A : MvPolynomial (Fin ν ⊕ Fin n) ℝ) :
    twoRowRank A = sInf {ρ | twoRowDetPoly A (ρ + 1) = 0} :=
  (isLeast_twoRowRank A).csInf_eq.symm

end CliffordAnalysis
