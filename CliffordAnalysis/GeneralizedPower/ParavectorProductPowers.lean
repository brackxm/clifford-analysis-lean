/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.QuadraticCone
public import CliffordAnalysis.GeneralizedPower.FueterSceQianFourier
public import CliffordAnalysis.GeneralizedPower.AppellEstimate
public import CliffordAnalysis.Euclidean.InnerOuter
public import ClassicalAnalysis.SphericalHarmonics.SolidGegenbauer

/-!
# Products of paravectors and the powers of `x y^c`

**The paravector product** [ADW21, §1.1, pp. 2–3].  For paravectors `x = x₀ + x`, `y = y₀ + y` of
`ℝ_n = Cl_{0,n}` (`ckParavector`):

* `xy = x₀y₀ − ⟨x, y⟩ + x₀y + y₀x + x ∧ y` (`ckParavector_mul_ckParavector`), with the wedge
  `x ∧ y = ½(xy − yx)` of the library (`vectorOuter`);
* `x ∧ y ∈ ℝ^{n+1}` iff `x ∧ y = 0` iff `x`, `y` are linearly **dependent**
  (`exists_ckParavector_eq_vectorOuter_iff`, `vectorOuter_ι_eq_zero_iff`); the paper prints
  "independent" (`not_forall_vectorOuter_ι_eq_zero_iff_linearIndependent_printed`);
* `x x^c = |x|²`, `x² = x₀² − |x|² + 2x₀x`, `x² = −|x|² = −|x^c|² = (x^c)²` for vectors,
  `x^{−1} = x^c/|x|²`, `(xy^{−1})₀ = ⟨x, y⟩/|y|²`, `(xy^c)₀ = ⟨x, y⟩_{n+1}`.

**The powers of `q = x y^c`** (`paravectorMulConj`, for `x, y ∈ ℝ^{n+1}` read as points of
`EuclideanSpace ℝ (Fin (n + 1))` through `ckSpaceEquiv`).  Since `q + q^c = 2⟨x, y⟩` and
`q q^c = q^c q = |x|²|y|²`, `q² = 2⟨x, y⟩ q − |x|²|y|²`, whence

`q^{k+2} = (|x||y|)^{k+1} C¹_{k+1}(w) q − |x|²|y|² (|x||y|)ᵏ C¹_k(w)`
(`paravectorMulConj_pow_add_two`, [ADW21, Lemma B.3, p. 26]),

`(q^p)₀ = (|x||y|)^p T_p(w)` (`cliffordScalarCoord_paravectorMulConj_pow`), `w = ⟨x, y⟩/(|x||y|)`,
and for `x, y ≠ 0`: `q^{−1} = q^c/(|x|²|y|²)`, `(q^{−k})₀ = (|x||y|)ᵏ T_k(w)/(|x|²|y|²)ᵏ`, and
`((xy^{−1})^{−k})₀ = |y|^{2k} ((xy^c)^{−k})₀` [ADW21, §5, p. 19].  Negative powers are written
with `Ring.inverse`.  The chain (1.17) of [ADW21, §1.3, p. 7] holds in every dimension with the
inversion `x ↦ x/|x|²` written out (`cliffordScalarCoord_inverse_pow_kelvin_chain`); in dimension
`2` this inversion is the Kelvin transform.  (1.16) in polar coordinates of `ℝ²`:
`((xy^c)^k)₀ = (ρ₁ρ₂)ᵏ cos(k(ϑ₁ − ϑ₂)) = Z_k^0(x, y)/2`
(`cliffordScalarCoord_paravectorMulConj_pow_polar`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis InnerProductSpace Polynomial

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The product of two paravectors [ADW21, §1.1] -/

/-- **`xy = x₀y₀ − ⟨x, y⟩ + x₀y + y₀x + x ∧ y`** [ADW21, §1.1, p. 2], with
`x ∧ y = ½(xy − yx)` (`vectorOuter_ι_eq`). -/
theorem ckParavector_mul_ckParavector (p q : ℝ × EuclideanPoint n) :
    ckParavector p * ckParavector q =
      algebraMap ℝ _ (p.1 * q.1 - ∑ i, p.2 i * q.2 i) + p.1 • ιₙ q.2 + q.1 • ιₙ p.2 +
        vectorOuter p.2 (ιₙ q.2) := by
  have h := vectorInner_add_vectorOuter p.2 (ιₙ q.2)
  rw [vectorInner_ι] at h
  simp only [ckParavector, add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, ← h]
  module

/-- **`x ∧ y = 0` iff `x` and `y` are linearly dependent** [ADW21, §1.1, p. 3] (corrected; the
paper prints "independent"). -/
theorem vectorOuter_ι_eq_zero_iff (u v : EuclideanPoint n) :
    vectorOuter u (ιₙ v) = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  have hc : vectorOuter u (ιₙ v) = 0 ↔ Commute (ιₙ u) (ιₙ v) := by
    rw [vectorOuter_ι_eq, smul_eq_zero, sub_eq_zero, commute_iff_eq]
    simp
  rw [hc, commute_ι_iff]
  by_cases hu : u = 0
  · subst hu
    simp only [true_or, true_iff]
    exact fun h => h.ne_zero 0 (by simp)
  · rw [LinearIndependent.pair_iff' hu]
    simp [hu, eq_comm]

/-- **`x ∧ y ∈ ℝ^{n+1}` iff `x ∧ y = 0`** [ADW21, §1.1, p. 3]: the wedge is fixed by the main
involution and has no scalar part. -/
theorem exists_ckParavector_eq_vectorOuter_iff (u v : EuclideanPoint n) :
    (∃ p : ℝ × EuclideanPoint n, ckParavector p = vectorOuter u (ιₙ v)) ↔
      vectorOuter u (ιₙ v) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have hinv : CliffordAlgebra.involute (ckParavector p) = ckParavector p := by
      rw [hp, vectorOuter_ι_eq, map_smul, map_sub, map_mul, map_mul, CliffordAlgebra.involute_ι,
        CliffordAlgebra.involute_ι, neg_mul_neg, neg_mul_neg]
    have hs : cliffordScalarCoord n (vectorOuter u (ιₙ v)) = 0 := by
      rw [vectorOuter_ι_eq, map_smul, map_sub, cliffordScalarCoord_mul_comm, sub_self,
        smul_zero]
    rw [← hp, ckParavector_eq_algebraMap_of_involute hinv, Algebra.algebraMap_eq_smul_one,
      map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one] at hs
    rw [← hp, ckParavector_eq_algebraMap_of_involute hinv, hs, map_zero]
  · intro h
    exact ⟨0, by rw [h]; simp [ckParavector]⟩

/-- The printed form "`x ∧ y = 0` iff `x`, `y` are linearly independent" [ADW21, §1.1, p. 3]
fails (at `x = y = 0`). -/
theorem not_forall_vectorOuter_ι_eq_zero_iff_linearIndependent_printed :
    ¬ ∀ u v : EuclideanPoint n, vectorOuter u (ιₙ v) = 0 ↔ LinearIndependent ℝ ![u, v] := by
  intro h
  exact ((h 0 0).1 (by simp [vectorOuter])).ne_zero 0 (by simp)

/-- **`x x^c = |x|²`** [ADW21, §1.1, p. 3]. -/
theorem ckParavector_mul_cliffordConj_self (p : ℝ × EuclideanPoint n) :
    ckParavector p * cliffordConj (ckParavector p) = algebraMap ℝ _ (ckNormSq p) := by
  rw [cliffordConj_ckParavector, ckParavector_mul_conj]

/-- **`x² = x₀² − |x|² + 2x₀x`** [ADW21, §1.1, p. 3]. -/
theorem ckParavector_sq (p : ℝ × EuclideanPoint n) :
    ckParavector p ^ 2 = algebraMap ℝ _ (p.1 ^ 2 - euclideanNormSq p.2) + (2 * p.1) • ιₙ p.2 := by
  simp only [sq, ckParavector, add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, ι_mul_ι_self]
  module

/-- **`x² = −|x|² = −|x^c|² = (x^c)²`** for a vector `x` [ADW21, §1.1, p. 3]. -/
theorem ι_sq_chain (v : EuclideanPoint n) :
    ιₙ v ^ 2 = algebraMap ℝ _ (-euclideanNormSq v) ∧
      algebraMap ℝ (EuclideanCliffordAlgebra n) (-euclideanNormSq v) =
        algebraMap ℝ _ (-euclideanNormSq (-v)) ∧
      algebraMap ℝ (EuclideanCliffordAlgebra n) (-euclideanNormSq (-v)) =
        cliffordConj (ιₙ v) ^ 2 := by
  refine ⟨by rw [sq, ι_mul_ι_self, Algebra.algebraMap_eq_smul_one], by simp [euclideanNormSq], ?_⟩
  rw [cliffordConj_ι, neg_sq, sq, ι_mul_ι_self, Algebra.algebraMap_eq_smul_one]
  simp [euclideanNormSq]

/-- **`x^{−1} = x^c/|x|²`** for a nonzero paravector [ADW21, §1.1, p. 3]: `x` is a unit with
two-sided inverse `x^c/|x|²`. -/
theorem isUnit_ckParavector {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    IsUnit (ckParavector p) :=
  ⟨⟨_, _, ckParavector_mul_ckParavectorInv hp, ckParavectorInv_mul_ckParavector hp⟩, rfl⟩

private theorem ring_inverse_ckParavector {p : ℝ × EuclideanPoint n} (hp : p ≠ 0) :
    Ring.inverse (ckParavector p) = (ckNormSq p)⁻¹ • ckParavectorConj p := by
  have := Ring.inverse_unit
    ⟨_, _, ckParavector_mul_ckParavectorInv hp, ckParavectorInv_mul_ckParavector hp⟩
  exact this

/-- **`(xy^c)₀ = x₀y₀ + ⟨x, y⟩ = ⟨x, y⟩_{n+1}`** [ADW21, §1.1, p. 3]. -/
theorem cliffordScalarCoord_ckParavector_mul_ckParavectorConj (p q : ℝ × EuclideanPoint n) :
    cliffordScalarCoord n (ckParavector p * ckParavectorConj q) =
      p.1 * q.1 + ∑ i, p.2 i * q.2 i := by
  simp only [ckParavector, ckParavectorConj, add_mul, mul_sub, map_add, map_sub,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_smul,
    cliffordScalarCoord_one, cliffordScalarCoord_ι, cliffordScalarCoord_ι_mul_ι, smul_eq_mul]
  ring

/-- **`(xy^{−1})₀ = (x₀y₀ + ⟨x, y⟩)/|y|² = ⟨x, y⟩_{n+1}/|y|²`** [ADW21, §1.1, p. 3], `y ≠ 0`. -/
theorem cliffordScalarCoord_ckParavector_mul_ring_inverse (p : ℝ × EuclideanPoint n)
    {q : ℝ × EuclideanPoint n} (hq : q ≠ 0) :
    cliffordScalarCoord n (ckParavector p * Ring.inverse (ckParavector q)) =
      (p.1 * q.1 + ∑ i, p.2 i * q.2 i) / ckNormSq q := by
  rw [ring_inverse_ckParavector hq, mul_smul_comm, map_smul,
    cliffordScalarCoord_ckParavector_mul_ckParavectorConj, smul_eq_mul, inv_mul_eq_div]

/-- Two sequences with the same recurrence `a_{k+2} = 2s a_{k+1} − N a_k` and the same first two
terms agree. -/
private theorem eq_of_rec {s N : ℝ} {a b : ℕ → ℝ} (h0 : a 0 = b 0) (h1 : a 1 = b 1)
    (ha : ∀ k, a (k + 2) = 2 * s * a (k + 1) - N * a k)
    (hb : ∀ k, b (k + 2) = 2 * s * b (k + 1) - N * b k) (k : ℕ) : a k = b k := by
  have key : ∀ k, a k = b k ∧ a (k + 1) = b (k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨h0, h1⟩
    | succ k ih => exact ⟨ih.2, by rw [ha, hb, ih.1, ih.2]⟩
  exact (key k).1

/-! ## The algebra of `q = x y^c` -/

/-- **`q = x y^c`** for paravectors `x, y ∈ ℝ^{n+1}`, read as points of
`EuclideanSpace ℝ (Fin (n + 1))`. -/
def paravectorMulConj (x y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanCliffordAlgebra n :=
  ckParavector (ckSpaceEquiv n x) * ckParavectorConj (ckSpaceEquiv n y)

private theorem inner_eq_ck (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ x y = (ckSpaceEquiv n x).1 * (ckSpaceEquiv n y).1 +
      ∑ j, (ckSpaceEquiv n x).2 j * (ckSpaceEquiv n y).2 j := by
  simp only [PiLp.inner_apply, Fin.sum_univ_succ, ckSpaceEquiv_apply, RCLike.inner_apply,
    conj_trivial]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- **`(xy^c)₀ = ⟨x, y⟩`** [ADW21, §1.1, p. 3]. -/
theorem cliffordScalarCoord_paravectorMulConj (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordScalarCoord n (paravectorMulConj x y) = inner ℝ x y := by
  rw [paravectorMulConj, cliffordScalarCoord_ckParavector_mul_ckParavectorConj, inner_eq_ck]

/-- **`(xy^c)^c = y x^c`** [ADW21, Appendix B, p. 23]. -/
theorem cliffordConj_paravectorMulConj (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordConj (paravectorMulConj x y) = paravectorMulConj y x := by
  rw [paravectorMulConj, cliffordConj_mul, ← cliffordConj_ckParavector, cliffordConj_cliffordConj,
    cliffordConj_ckParavector, paravectorMulConj]

/-- **`q + q^c = 2⟨x, y⟩`**. -/
theorem paravectorMulConj_add_cliffordConj (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorMulConj x y + cliffordConj (paravectorMulConj x y) =
      algebraMap ℝ _ (2 * inner ℝ x y) := by
  rw [cliffordConj_paravectorMulConj, inner_eq_ck, paravectorMulConj, paravectorMulConj]
  set p := ckSpaceEquiv n x
  set q := ckSpaceEquiv n y
  have h := ι_mul_ι_add_ι_mul_ι p.2 q.2
  rw [Algebra.algebraMap_eq_smul_one] at h
  have h' : ιₙ q.2 * ιₙ p.2 = (-2 * dotProduct p.2 q.2) • 1 - ιₙ p.2 * ιₙ q.2 :=
    eq_sub_of_add_eq' h
  simp only [ckParavector, ckParavectorConj, add_mul, mul_sub, mul_add,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, h',
    dotProduct]
  module

/-- **`q q^c = |x|²|y|²`**. -/
theorem paravectorMulConj_mul_cliffordConj (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorMulConj x y * cliffordConj (paravectorMulConj x y) =
      algebraMap ℝ _ (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [cliffordConj_paravectorMulConj, paravectorMulConj, paravectorMulConj, mul_assoc,
    ← mul_assoc (ckParavectorConj _), ckParavectorConj_mul, ckNormSq_ckSpaceEquiv,
    ← mul_assoc, ← Algebra.commutes, mul_assoc, ckParavector_mul_conj, ckNormSq_ckSpaceEquiv,
    ← map_mul, mul_comm (‖y‖ ^ 2)]

/-- **`q^c q = |x|²|y|²`**. -/
theorem cliffordConj_mul_paravectorMulConj (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    cliffordConj (paravectorMulConj x y) * paravectorMulConj x y =
      algebraMap ℝ _ (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h := paravectorMulConj_mul_cliffordConj y x
  rw [cliffordConj_paravectorMulConj] at h ⊢
  rw [h, mul_comm]

/-- **`q² = 2⟨x, y⟩ q − |x|²|y|²`**. -/
theorem paravectorMulConj_mul_self (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorMulConj x y * paravectorMulConj x y =
      (2 * inner ℝ x y) • paravectorMulConj x y - (‖x‖ ^ 2 * ‖y‖ ^ 2) • 1 := by
  have h1 := paravectorMulConj_add_cliffordConj x y
  have h2 := paravectorMulConj_mul_cliffordConj x y
  rw [← eq_sub_iff_add_eq'] at h1
  rw [h1, mul_sub, ← Algebra.commutes, ← Algebra.smul_def, Algebra.algebraMap_eq_smul_one] at h2
  rw [← h2]
  abel

/-- **`q^{k+2} = (|x||y|)^{k+1} C¹_{k+1}(w) q − |x|²|y|² (|x||y|)ᵏ C¹_k(w)`**: the powers of `q`
are `A_p q + B_p` with `A_p = (|x||y|)^{p−1} C¹_{p−1}(w)`, `B_p = −|x|²|y|² A_{p−1}`
[ADW21, Lemma B.3, p. 26]. -/
theorem paravectorMulConj_pow_add_two (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    paravectorMulConj x y ^ (k + 2) =
      solidGegenbauer 1 (k + 1) x y • paravectorMulConj x y -
        (‖x‖ ^ 2 * ‖y‖ ^ 2 * solidGegenbauer 1 k x y) • 1 := by
  induction k with
  | zero =>
      rw [pow_two, paravectorMulConj_mul_self, solidGegenbauer_one_one, solidGegenbauer_one_zero,
        mul_one]
  | succ k ih =>
      rw [pow_succ, ih, sub_mul, smul_mul_assoc, paravectorMulConj_mul_self, smul_mul_assoc,
        one_mul, solidGegenbauer_one_add_two]
      module

/-- The scalar parts of the powers satisfy the recurrence of `q`. -/
private theorem cliffordScalarCoord_paravectorMulConj_pow_add_two
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ (k + 2)) =
      2 * inner ℝ x y * cliffordScalarCoord n (paravectorMulConj x y ^ (k + 1)) -
        ‖x‖ ^ 2 * ‖y‖ ^ 2 * cliffordScalarCoord n (paravectorMulConj x y ^ k) := by
  rw [pow_add, pow_two, paravectorMulConj_mul_self, mul_sub, mul_smul_comm, mul_smul_comm,
    mul_one, ← pow_succ, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **`(q^p)₀ = (|x||y|)^p T_p(w)`** for all `p`, `w = ⟨x, y⟩/(|x||y|)`: twice the planar zonal
harmonic `Z_p^0` of [ADW21, (1.14), p. 6] in the two-point form, in every dimension. -/
theorem cliffordScalarCoord_paravectorMulConj_pow (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (p : ℕ) :
    cliffordScalarCoord n (paravectorMulConj x y ^ p) = solidChebyshev p x y :=
  eq_of_rec (a := fun p => cliffordScalarCoord n (paravectorMulConj x y ^ p))
    (b := fun p => solidChebyshev p x y) (by simp [solidChebyshev_zero])
    (by rw [pow_one, cliffordScalarCoord_paravectorMulConj, solidChebyshev_one])
    (cliffordScalarCoord_paravectorMulConj_pow_add_two x y) (fun k => solidChebyshev_add_two k x y)
    p

/-- `(q^c)ᵏ` has the scalar part of `qᵏ`. -/
theorem cliffordScalarCoord_cliffordConj_paravectorMulConj_pow
    (x y : EuclideanSpace ℝ (Fin (n + 1))) (k : ℕ) :
    cliffordScalarCoord n (cliffordConj (paravectorMulConj x y) ^ k) =
      cliffordScalarCoord n (paravectorMulConj x y ^ k) := by
  rw [← cliffordConj_pow, cliffordScalarCoord_cliffordConj]

/-! ## Negative powers -/

private theorem ring_inverse_smul {A : Type*} [Ring A] [Algebra ℝ A] {c : ℝ} (hc : c ≠ 0)
    (a : A) : Ring.inverse (c • a) = c⁻¹ • Ring.inverse a := by
  have hu : IsUnit (algebraMap ℝ A c) := (isUnit_iff_ne_zero.2 hc).map _
  have h1 : algebraMap ℝ A c * algebraMap ℝ A c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hinv : Ring.inverse (algebraMap ℝ A c) = algebraMap ℝ A c⁻¹ := by
    have := (Ring.inverse_mul_eq_iff_eq_mul _ 1 _ hu).2 h1.symm
    rwa [mul_one] at this
  rw [Algebra.smul_def, Ring.inverse_mul (Or.inl hu), hinv, Algebra.smul_def, Algebra.commutes]

private theorem ckSpaceEquiv_ne_zero {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ckSpaceEquiv n y ≠ 0 := fun h => hy ((ckSpaceEquiv n).injective (h.trans (map_zero _).symm))

private theorem normSq_mul_ne_zero {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hy : y ≠ 0) : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≠ 0 :=
  mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))

/-- `q` as a unit, with inverse `q^c/(|x|²|y|²)`. -/
private def paravectorMulConjUnit {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hy : y ≠ 0) : (EuclideanCliffordAlgebra n)ˣ where
  val := paravectorMulConj x y
  inv := (‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ • cliffordConj (paravectorMulConj x y)
  val_inv := by
    rw [mul_smul_comm, paravectorMulConj_mul_cliffordConj, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ (normSq_mul_ne_zero hx hy), one_smul]
  inv_val := by
    rw [smul_mul_assoc, cliffordConj_mul_paravectorMulConj, Algebra.algebraMap_eq_smul_one,
      smul_smul, inv_mul_cancel₀ (normSq_mul_ne_zero hx hy), one_smul]

/-- `q = x y^c` is invertible for `x, y ≠ 0`. -/
theorem isUnit_paravectorMulConj {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hy : y ≠ 0) : IsUnit (paravectorMulConj x y) :=
  ⟨paravectorMulConjUnit hx hy, rfl⟩

/-- **`(xy^c)^{−1} = y x^c/(|x|²|y|²)`** [ADW21, Appendix B, p. 26]. -/
theorem ring_inverse_paravectorMulConj {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0)
    (hy : y ≠ 0) :
    Ring.inverse (paravectorMulConj x y) = (‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ • paravectorMulConj y x := by
  rw [show paravectorMulConj x y = (paravectorMulConjUnit hx hy : EuclideanCliffordAlgebra n)
    from rfl, Ring.inverse_unit]
  show (‖x‖ ^ 2 * ‖y‖ ^ 2)⁻¹ • cliffordConj (paravectorMulConj x y) = _
  rw [cliffordConj_paravectorMulConj]

/-- **`((xy^c)^{−k})₀ = (|x||y|)ᵏ T_k(w)/(|x|²|y|²)ᵏ`** for `x, y ≠ 0`. -/
theorem cliffordScalarCoord_ring_inverse_paravectorMulConj_pow
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) =
      solidChebyshev k x y / (‖x‖ ^ 2 * ‖y‖ ^ 2) ^ k := by
  rw [ring_inverse_paravectorMulConj hx hy, _root_.smul_pow, map_smul,
    ← cliffordConj_paravectorMulConj x y, cliffordScalarCoord_cliffordConj_paravectorMulConj_pow,
    cliffordScalarCoord_paravectorMulConj_pow, smul_eq_mul, inv_pow, inv_mul_eq_div]

/-- **`xy^{−1} = xy^c/|y|²`** for `y ≠ 0` [ADW21, §1.1, p. 3]. -/
theorem ckParavector_mul_ring_inverse_ckParavector (x : EuclideanSpace ℝ (Fin (n + 1)))
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0) :
    ckParavector (ckSpaceEquiv n x) * Ring.inverse (ckParavector (ckSpaceEquiv n y)) =
      (‖y‖ ^ 2)⁻¹ • paravectorMulConj x y := by
  rw [ring_inverse_ckParavector (ckSpaceEquiv_ne_zero hy), ckNormSq_ckSpaceEquiv, mul_smul_comm,
    paravectorMulConj]

/-- **`((xy^{−1})^{−k})₀ = |y|^{2k} ((xy^c)^{−k})₀`** [ADW21, §5, p. 19], for `y ≠ 0`. -/
theorem cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow
    (x : EuclideanSpace ℝ (Fin (n + 1))) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ≠ 0)
    (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (ckParavector (ckSpaceEquiv n x) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k) =
      ‖y‖ ^ (2 * k) * cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) := by
  rw [ckParavector_mul_ring_inverse_ckParavector x hy,
    ring_inverse_smul (inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hy))), inv_inv,
    _root_.smul_pow, map_smul, smul_eq_mul, ← pow_mul]

private theorem paravectorMulConj_smul_left (c : ℝ) (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    paravectorMulConj (c • x) y = c • paravectorMulConj x y := by
  have h : ckParavector (ckSpaceEquiv n (c • x)) = c • ckParavector (ckSpaceEquiv n x) := by
    simp only [map_smul, ckParavector, Prod.smul_fst, Prod.smul_snd, smul_add,
      Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_smul]
  rw [paravectorMulConj, h, smul_mul_assoc, paravectorMulConj]

/-- **The chain (1.17)** of [ADW21, §1.3, p. 7], in every dimension, for `x, y ≠ 0` and with the
inversion `x ↦ x/|x|²` written out (in dimension `2` it is the Kelvin transform `K`):
`((x' y^{−1})^{−k})₀ = |y|^{2k} ((x' y^c)^{−k})₀ = |y|^{2k}|x|^{2k} ((xy^c)^{−k})₀
= |y|^{2k}|x|^{2k} ((yx^c/(|y|²|x|²))^k)₀ = ((yx^c)^k)₀ = (((xy^c)^c)^k)₀ = ((xy^c)^k)₀
= (|x||y|)ᵏ T_k(w)`, `x' = x/|x|²`; the last is `Z_k^0(x, y)/2` in dimension `2`. -/
theorem cliffordScalarCoord_inverse_pow_kelvin_chain {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ≠ 0) (hy : y ≠ 0) (k : ℕ) :
    cliffordScalarCoord n (Ring.inverse (ckParavector (ckSpaceEquiv n ((‖x‖ ^ 2)⁻¹ • x)) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ k) =
      ‖y‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj ((‖x‖ ^ 2)⁻¹ • x) y) ^ k) ∧
    ‖y‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj ((‖x‖ ^ 2)⁻¹ • x) y) ^ k) =
      ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) ∧
    ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ k) =
      ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (((‖y‖ ^ 2 * ‖x‖ ^ 2)⁻¹ • paravectorMulConj y x) ^ k) ∧
    ‖y‖ ^ (2 * k) * ‖x‖ ^ (2 * k) *
        cliffordScalarCoord n (((‖y‖ ^ 2 * ‖x‖ ^ 2)⁻¹ • paravectorMulConj y x) ^ k) =
      cliffordScalarCoord n (paravectorMulConj y x ^ k) ∧
    cliffordScalarCoord n (paravectorMulConj y x ^ k) =
      cliffordScalarCoord n (cliffordConj (paravectorMulConj x y) ^ k) ∧
    cliffordScalarCoord n (cliffordConj (paravectorMulConj x y) ^ k) =
      cliffordScalarCoord n (paravectorMulConj x y ^ k) ∧
    cliffordScalarCoord n (paravectorMulConj x y ^ k) = solidChebyshev k x y := by
  have hx2 : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  refine ⟨cliffordScalarCoord_ring_inverse_mul_ring_inverse_pow _ hy k, ?_, ?_, ?_,
    by rw [cliffordConj_paravectorMulConj], cliffordScalarCoord_cliffordConj_paravectorMulConj_pow
      x y k, cliffordScalarCoord_paravectorMulConj_pow x y k⟩
  · rw [paravectorMulConj_smul_left, ring_inverse_smul (inv_ne_zero hx2), inv_inv,
      _root_.smul_pow, map_smul, smul_eq_mul, ← pow_mul]
    ring
  · rw [ring_inverse_paravectorMulConj hx hy, mul_comm (‖x‖ ^ 2)]
  · rw [_root_.smul_pow, map_smul, smul_eq_mul, inv_pow, mul_pow, ← pow_mul, ← pow_mul,
      ← mul_assoc, mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hy))
        (pow_ne_zero _ (norm_ne_zero_iff.2 hx))), one_mul]

/-- **The negative powers through the inversion** [ADW21, §1.3, p. 7]: for `x, y ≠ 0`,
`((xy^c)^{−m})₀ = K[((xy^{−1})^m)₀](x)` with `K f(x) = f(x/|x|²)`, the case `k = −m < 0` of
"`((xy^c)^k)₀ = K[((xy^{−1})^{−k})₀]` for every integer `k ≠ 0`" (the case `k > 0` is
`cliffordScalarCoord_inverse_pow_kelvin_chain`). -/
theorem cliffordScalarCoord_ring_inverse_paravectorMulConj_pow_eq_kelvin
    {x y : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    cliffordScalarCoord n (Ring.inverse (paravectorMulConj x y) ^ m) =
      cliffordScalarCoord n ((ckParavector (ckSpaceEquiv n ((‖x‖ ^ 2)⁻¹ • x)) *
        Ring.inverse (ckParavector (ckSpaceEquiv n y))) ^ m) := by
  rw [ckParavector_mul_ring_inverse_ckParavector _ hy, paravectorMulConj_smul_left, smul_smul,
    ring_inverse_paravectorMulConj hx hy, _root_.smul_pow, _root_.smul_pow, map_smul, map_smul,
    ← cliffordConj_paravectorMulConj x y, cliffordScalarCoord_cliffordConj_paravectorMulConj_pow,
    mul_inv, mul_comm (‖x‖ ^ 2)⁻¹]

/-! ## Dimension two: (1.16) -/

/-- `cos((k + 2)φ) = 2 cos φ cos((k + 1)φ) − cos(kφ)`. -/
private theorem cos_nat_mul_add_two (k : ℕ) (φ : ℝ) :
    Real.cos (((k + 2 : ℕ) : ℝ) * φ) =
      2 * Real.cos φ * Real.cos (((k + 1 : ℕ) : ℝ) * φ) - Real.cos ((k : ℝ) * φ) := by
  rw [show ((k + 2 : ℕ) : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ + φ by push_cast; ring,
    show (k : ℝ) * φ = ((k + 1 : ℕ) : ℝ) * φ - φ by push_cast; ring, Real.cos_add, Real.cos_sub]
  ring

/-- **(1.16)** of [ADW21, §1.3, p. 7]: for `x = ρ₁e^{iϑ₁}`, `y = ρ₂e^{iϑ₂}` in `ℝ² = ℝ^{1+1}`,
`((xy^c)^k)₀ = (ρ₁ρ₂)ᵏ cos(k(ϑ₁ − ϑ₂)) = (|x||y|)ᵏ T_k(w) = Z_k^0(x, y)/2`. -/
theorem cliffordScalarCoord_paravectorMulConj_pow_polar (ρ₁ ρ₂ θ₁ θ₂ : ℝ) (k : ℕ) :
    cliffordScalarCoord 1 (paravectorMulConj
        (WithLp.toLp 2 ![ρ₁ * Real.cos θ₁, ρ₁ * Real.sin θ₁])
        (WithLp.toLp 2 ![ρ₂ * Real.cos θ₂, ρ₂ * Real.sin θ₂]) ^ k) =
      (ρ₁ * ρ₂) ^ k * Real.cos (k * (θ₁ - θ₂)) ∧
    (ρ₁ * ρ₂) ^ k * Real.cos (k * (θ₁ - θ₂)) =
      solidChebyshev k (WithLp.toLp 2 ![ρ₁ * Real.cos θ₁, ρ₁ * Real.sin θ₁] :
        EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![ρ₂ * Real.cos θ₂, ρ₂ * Real.sin θ₂]) := by
  set x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ρ₁ * Real.cos θ₁, ρ₁ * Real.sin θ₁]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ρ₂ * Real.cos θ₂, ρ₂ * Real.sin θ₂]
  have hinner : inner ℝ x y = ρ₁ * ρ₂ * Real.cos (θ₁ - θ₂) := by
    simp only [x, y, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_sub]
    ring
  have hnorm : ∀ (ρ θ : ℝ), ‖(WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] :
      EuclideanSpace ℝ (Fin 2))‖ ^ 2 = ρ ^ 2 := by
    intro ρ θ
    rw [← real_inner_self_eq_norm_sq]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ
  have h2 : (ρ₁ * ρ₂) ^ k * Real.cos (k * (θ₁ - θ₂)) = solidChebyshev k x y := by
    refine eq_of_rec (s := inner ℝ x y) (N := ‖x‖ ^ 2 * ‖y‖ ^ 2)
      (a := fun k => (ρ₁ * ρ₂) ^ k * Real.cos (k * (θ₁ - θ₂)))
      (b := fun k => solidChebyshev k x y) (by simp [solidChebyshev_zero])
      (by simp [solidChebyshev_one, hinner]) (fun k => ?_) (fun k => solidChebyshev_add_two k x y) k
    simp only [hinner, hnorm, x, y]
    rw [cos_nat_mul_add_two]
    ring
  exact ⟨(cliffordScalarCoord_paravectorMulConj_pow x y k).trans h2.symm, h2⟩

/-! ## Lemma B.3 in the paper's notation -/

/-- **Lemma B.3** of [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`(xy^c)^{k+2} = xy^c Z¹_{k+1}(x, y)/(k + 2) − |x|²|y|² Z¹_k(x, y)/(k + 1)`, with
`Z¹_k = (k + 1) (|x||y|)ᵏ C¹_k(w)` (`solidZonal 1`).  At `k = 0` the printed formula needs
`Z¹_{−1} = 0` and reads `xy^c = xy^c`. -/
theorem paravectorMulConj_pow_add_two_eq_solidZonal (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (k : ℕ) :
    paravectorMulConj x y ^ (k + 2) =
      (((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y) • paravectorMulConj x y -
        (‖x‖ ^ 2 * ‖y‖ ^ 2 / ((k : ℝ) + 1) * solidZonal 1 k x y) • 1 := by
  rw [paravectorMulConj_pow_add_two]
  have h1 : ((k : ℝ) + 2)⁻¹ * solidZonal 1 (k + 1) x y = solidGegenbauer 1 (k + 1) x y := by
    rw [solidZonal]; push_cast; field_simp; ring
  have h2 : ‖x‖ ^ 2 * ‖y‖ ^ 2 / ((k : ℝ) + 1) * solidZonal 1 k x y =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 * solidGegenbauer 1 k x y := by
    rw [solidZonal]; field_simp
  rw [h1, h2]

/-- **Lemma B.3, second form** [ADW21, p. 26], `k ≥ 1` (written `k + 1`):
`(xy^c)^{k+2} = (xy^c C¹_{k+1}(w) − |x||y| C¹_k(w)) (|x||y|)^{k+1}`. -/
theorem paravectorMulConj_pow_add_two_eq_gegenbauer (x y : EuclideanSpace ℝ (Fin (n + 1)))
    (k : ℕ) :
    paravectorMulConj x y ^ (k + 2) =
      ((gegenbauerPolynomial 1 (k + 1)).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (‖x‖ * ‖y‖) ^ (k + 1)) • paravectorMulConj x y -
        (‖x‖ * ‖y‖ * (gegenbauerPolynomial 1 k).eval (inner ℝ x y / (‖x‖ * ‖y‖)) *
          (‖x‖ * ‖y‖) ^ (k + 1)) • 1 := by
  rw [paravectorMulConj_pow_add_two, solidGegenbauer, solidGegenbauer]
  congr 2
  ring

end CliffordAnalysis
