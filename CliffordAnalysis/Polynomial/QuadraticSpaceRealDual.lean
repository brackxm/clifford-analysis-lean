/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordFunctionals
public import CliffordAnalysis.Polynomial.CliffordModuleDuals

/-!
# The quadratic space `V_{n,s}` and the real dual `X'`

Two definitions of [BDS82, §1–2] that the neighbouring modules leave out.

* **The space `V_{n,s}`** [BDS82, 1.2, p. 2]: `ℝⁿ` with basis `e₁, …, eₙ` and the bilinear form
  `(v|w)` with `(eᵢ|eⱼ) = 0` for `i ≠ j`, `(eᵢ|eᵢ) = 1` for `i ≤ s`, `(eᵢ|eᵢ) = −1` for `i > s`
  (`signatureForm`, `signatureForm_single_single_of_ne`, `signatureForm_single_self_of_lt`,
  `signatureForm_single_self_of_le`); it is symmetric (`signatureForm_symm`) and its quadratic
  form is `(v|v) = ∑_{i ≤ s} vᵢ² − ∑_{i > s} vᵢ²` (`signatureForm_self`). As a mathlib quadratic
  form it is the weighted sum of squares `signatureQuadraticForm`, whose polar form is `2(v|w)`
  (`polar_signatureQuadraticForm`); for `s = 0` it is the form of `A = C(V_{n,0}) = Cl_{0,n}`
  used throughout the library (`signatureQuadraticForm_zero`). In the universal Clifford
  algebra `C(V_{n,s})` this gives `vw + wv = 2(v|w)` [BDS82, 1.3, p. 3] (`ι_mul_ι_add_swap_eq`).
* **The real dual** [BDS82, 2.6, p. 15]: for a proper system `P` of seminorms on `X`, the bounded
  real-linear functionals, `|T f| ≤ C p(f)` for some `p ∈ P` and `C > 0`
  (`IsBoundedRealFunctional`), form a real subspace `X'` of the algebraic real dual
  (`realDual`), which only depends on `P` up to equivalence (`IsBoundedRealFunctional.mono`).
  The source calls `X'` the real dual of `X` "looked upon as a real locally convex space": the
  bounded real functionals are exactly the functionals continuous for the topology of `P`
  (`isBoundedRealFunctional_iff_continuous`), [P₂] turning the finitely many seminorms of a
  continuity bound into one. By 2.9, a left `A`-linear `T` lies in the dual `X*` exactly when its
  trace `τ_{e_A} T` lies in `X'`, for any one `A` (`mem_cliffordDual_iff_traceFunctional_mem`,
  from `exists_bounded_iff_exists_traceFunctional_bounded`).

Deviations. The source takes `n ≥ 1` and `0 ≤ s ≤ n`; here `n` and `s` are any naturals, `s ≥ n`
giving the positive definite form, and the indices run over `Fin n` from `0`, so the source's
`i ≤ s` is `i < s` here. `V_{n,s}` is the coordinate space `Fin n → ℝ`, the basis `eᵢ` the
standard vectors `Pi.single i 1`. The real dual is stated, as `X*` in
`CliffordAnalysis.Polynomial.CliffordModuleDuals`, as a subspace cut out by the bound.
-/

@[expose] public section

open Finset

noncomputable section

namespace CliffordAnalysis

/-! ### The space `V_{n,s}` [BDS82, 1.2] -/

/-- The weight `(eᵢ|eᵢ)` of [BDS82, 1.2, p. 2]: `1` for the first `s` basis vectors, `−1` for
the others. -/
def signatureWeight (n s : ℕ) (i : Fin n) : ℝ :=
  if (i : ℕ) < s then 1 else -1

theorem signatureWeight_of_lt {n s : ℕ} {i : Fin n} (h : (i : ℕ) < s) :
    signatureWeight n s i = 1 := by
  simp [signatureWeight, h]

theorem signatureWeight_of_le {n s : ℕ} {i : Fin n} (h : s ≤ (i : ℕ)) :
    signatureWeight n s i = -1 := by
  simp [signatureWeight, not_lt.mpr h]

/-- **The bilinear form `(v|w)` of `V_{n,s}`** [BDS82, 1.2, p. 2]:
`(v|w) = ∑_{i ≤ s} vᵢ wᵢ − ∑_{i > s} vᵢ wᵢ`. -/
def signatureForm (n s : ℕ) : LinearMap.BilinForm ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (fun v w => ∑ i, signatureWeight n s i * (v i * w i))
    (fun v₁ v₂ w => by simp only [Pi.add_apply, add_mul, mul_add, sum_add_distrib])
    (fun c v w => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring)
    (fun v w₁ w₂ => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun c v w => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]; exact sum_congr rfl fun _ _ => by ring)

theorem signatureForm_apply (n s : ℕ) (v w : Fin n → ℝ) :
    signatureForm n s v w = ∑ i, signatureWeight n s i * (v i * w i) :=
  rfl

/-- **`(eᵢ|eⱼ) = 0` for `i ≠ j`** [BDS82, 1.2, p. 2]. -/
theorem signatureForm_single_single_of_ne {n s : ℕ} {i j : Fin n} (h : i ≠ j) :
    signatureForm n s (Pi.single i 1) (Pi.single j 1) = 0 := by
  refine (signatureForm_apply n s _ _).trans (sum_eq_zero fun k _ => ?_)
  rcases eq_or_ne k i with rfl | hk
  · simp [Pi.single_eq_of_ne h]
  · simp [Pi.single_eq_of_ne hk]

theorem signatureForm_single_self (n s : ℕ) (i : Fin n) :
    signatureForm n s (Pi.single i 1) (Pi.single i 1) = signatureWeight n s i := by
  rw [signatureForm_apply, sum_eq_single i (fun k _ hk => by simp [Pi.single_eq_of_ne hk])
    (by simp)]
  simp

/-- **`(eᵢ|eᵢ) = 1` for the first `s` basis vectors** [BDS82, 1.2, p. 2]. -/
theorem signatureForm_single_self_of_lt {n s : ℕ} {i : Fin n} (h : (i : ℕ) < s) :
    signatureForm n s (Pi.single i 1) (Pi.single i 1) = 1 := by
  rw [signatureForm_single_self, signatureWeight_of_lt h]

/-- **`(eᵢ|eᵢ) = −1` for the remaining basis vectors** [BDS82, 1.2, p. 2]. -/
theorem signatureForm_single_self_of_le {n s : ℕ} {i : Fin n} (h : s ≤ (i : ℕ)) :
    signatureForm n s (Pi.single i 1) (Pi.single i 1) = -1 := by
  rw [signatureForm_single_self, signatureWeight_of_le h]

/-- `(v|w) = (w|v)`. -/
theorem signatureForm_symm (n s : ℕ) (v w : Fin n → ℝ) :
    signatureForm n s v w = signatureForm n s w v := by
  simp only [signatureForm_apply, mul_comm (v _)]

/-- **The quadratic form of `V_{n,s}`** [BDS82, 1.2, p. 2]:
`(v|v) = ∑_{i ≤ s} vᵢ² − ∑_{i > s} vᵢ²`. -/
theorem signatureForm_self (n s : ℕ) (v : Fin n → ℝ) :
    signatureForm n s v v =
      ∑ i ∈ univ.filter (fun i : Fin n => (i : ℕ) < s), v i ^ 2 -
        ∑ i ∈ univ.filter (fun i : Fin n => ¬ (i : ℕ) < s), v i ^ 2 := by
  rw [signatureForm_apply, ← sum_filter_add_sum_filter_not univ (fun i : Fin n => (i : ℕ) < s),
    sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [signatureWeight_of_lt (mem_filter.mp hi).2, one_mul, sq]
  · refine sum_congr rfl fun i hi => ?_
    rw [signatureWeight_of_le (not_lt.mp (mem_filter.mp hi).2), sq]
    ring

/-- The quadratic form `v ↦ (v|v)` of `V_{n,s}` as a mathlib quadratic form, the weighted sum of
squares with the weights `(eᵢ|eᵢ)`. -/
def signatureQuadraticForm (n s : ℕ) : QuadraticForm ℝ (Fin n → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ (signatureWeight n s)

/-- The quadratic form is `v ↦ (v|v)` [BDS82, 1.2, p. 2]. -/
theorem signatureQuadraticForm_apply (n s : ℕ) (v : Fin n → ℝ) :
    signatureQuadraticForm n s v = signatureForm n s v v := by
  rw [signatureQuadraticForm, QuadraticMap.weightedSumSquares_apply, signatureForm_apply]
  simp only [smul_eq_mul]

/-- The polar form of `v ↦ (v|v)` is `2(v|w)`. -/
theorem polar_signatureQuadraticForm (n s : ℕ) (v w : Fin n → ℝ) :
    QuadraticMap.polar (signatureQuadraticForm n s) v w = 2 * signatureForm n s v w := by
  simp only [QuadraticMap.polar, signatureQuadraticForm_apply, map_add, LinearMap.add_apply,
    signatureForm_symm n s w v]
  ring

/-- **`V_{n,0}` is the space of `A = Cl_{0,n}`** [BDS82, 1.1–1.2, pp. 1–2]: for `s = 0` the
quadratic form of `V_{n,s}` is the library's `euclideanQuadraticForm`, `Q(x) = −∑ xᵢ²`. -/
theorem signatureQuadraticForm_zero (n : ℕ) :
    signatureQuadraticForm n 0 = euclideanQuadraticForm n := by
  rw [signatureQuadraticForm, euclideanQuadraticForm]
  exact congrArg _ (funext fun i => signatureWeight_of_le (Nat.zero_le _))

/-- **`vw + wv = 2(v|w)` in `C(V_{n,s})`** [BDS82, 1.3, p. 3], for the universal Clifford algebra
of the form of 1.2. -/
theorem ι_mul_ι_add_swap_eq (n s : ℕ) (v w : Fin n → ℝ) :
    CliffordAlgebra.ι (signatureQuadraticForm n s) v * CliffordAlgebra.ι _ w +
        CliffordAlgebra.ι (signatureQuadraticForm n s) w * CliffordAlgebra.ι _ v =
      algebraMap ℝ _ (2 * signatureForm n s v w) := by
  rw [CliffordAlgebra.ι_mul_ι_add_swap, polar_signatureQuadraticForm]

/-! ### The real dual [BDS82, 2.6] -/

section RealDual

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- A real-linear functional is **bounded** for a system `P` [BDS82, 2.6, p. 15]:
`|T f| ≤ C p(f)` for some `p ∈ P` and `C > 0`. -/
def IsBoundedRealFunctional (P : Set (Seminorm ℝ X)) (T : X →ₗ[ℝ] ℝ) : Prop :=
  ∃ p ∈ P, ∃ C : ℝ, 0 < C ∧ ∀ f, |T f| ≤ C * p f

/-- **The real dual `X'`** [BDS82, 2.6, p. 15]: the bounded real-linear functionals on `X`, a real
subspace of the algebraic real dual; a sum is bounded through [P₂]. -/
def realDual {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem act P) : Submodule ℝ (X →ₗ[ℝ] ℝ) where
  carrier := {T | IsBoundedRealFunctional P T}
  zero_mem' := by
    obtain ⟨p, hp⟩ := hP.nonempty
    exact ⟨p, hp, 1, one_pos, fun f => by simp⟩
  add_mem' := by
    rintro T S ⟨p₁, hp₁, C₁, hC₁, h₁⟩ ⟨p₂, hp₂, C₂, hC₂, h₂⟩
    obtain ⟨p, hp, C, hC, h⟩ := hP.exists_le_two hp₁ hp₂
    refine ⟨p, hp, (C₁ + C₂) * C, by positivity, fun f => ?_⟩
    calc |(T + S) f| ≤ |T f| + |S f| := abs_add_le _ _
      _ ≤ C₁ * (C * p f) + C₂ * (C * p f) := add_le_add
          ((h₁ f).trans (mul_le_mul_of_nonneg_left (h f).1 hC₁.le))
          ((h₂ f).trans (mul_le_mul_of_nonneg_left (h f).2 hC₂.le))
      _ = (C₁ + C₂) * C * p f := by ring
  smul_mem' := by
    rintro r T ⟨p, hp, C, hC, h⟩
    refine ⟨p, hp, (|r| + 1) * C, by positivity, fun f => ?_⟩
    rw [LinearMap.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul (by linarith) (h f) (abs_nonneg _) (by positivity)

theorem mem_realDual {act : EuclideanCliffordAlgebra n → X → X} {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem act P) (T : X →ₗ[ℝ] ℝ) :
    T ∈ realDual hP ↔ IsBoundedRealFunctional P T :=
  Iff.rfl

/-- The real dual depends on the system only up to equivalence [BDS82, 2.5–2.6, p. 15]. -/
theorem IsBoundedRealFunctional.mono {P P' : Set (Seminorm ℝ X)} {T : X →ₗ[ℝ] ℝ}
    (hT : IsBoundedRealFunctional P T) (hP : SeminormSystemWeaker P P') :
    IsBoundedRealFunctional P' T := by
  obtain ⟨p, hp, C, hC, h⟩ := hT
  obtain ⟨p', hp', C', hC', h'⟩ := hP p hp
  refine ⟨p', hp', C * C', mul_pos hC hC', fun f => ?_⟩
  calc |T f| ≤ C * p f := h f
    _ ≤ C * (C' * p' f) := mul_le_mul_of_nonneg_left (h' f) hC.le
    _ = C * C' * p' f := by ring

/-- **The real dual is the dual of `X` as a real locally convex space** [BDS82, 2.6, p. 15]: a
real-linear functional is bounded for a proper system `P` exactly when it is continuous for the
topology of `P`. -/
theorem isBoundedRealFunctional_iff_continuous {act : EuclideanCliffordAlgebra n → X → X}
    {P : Set (Seminorm ℝ X)} (hP : IsProperSeminormSystem act P) (T : X →ₗ[ℝ] ℝ) :
    IsBoundedRealFunctional P T ↔ @Continuous X ℝ (seminormSystemTopology P) _ T := by
  let _ : TopologicalSpace X := seminormSystemTopology P
  have hw := withSeminorms_seminormSystemTopology P
  constructor
  · rintro ⟨p, hp, C, hC, h⟩
    refine hw.continuous_real_rng T ⟨{⟨p, hp⟩}, (⟨C, hC.le⟩ : NNReal), fun f => ?_⟩
    rw [Finset.sup_singleton]
    exact (le_abs_self _).trans (h f)
  · intro hT
    have hq : Continuous ((normSeminorm ℝ ℝ).comp T) := continuous_norm.comp hT
    obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hw _ hq
    classical
    obtain ⟨p, hp, D, hD, h⟩ := hP.directed (s.image Subtype.val) (by
      intro q hq
      obtain ⟨q', -, rfl⟩ := Finset.mem_image.mp hq
      exact q'.2)
    refine ⟨p, hp, (C + 1) * D, by positivity, fun f => ?_⟩
    have hs : (s.sup fun q : P => q.1) f ≤ D * p f :=
      Seminorm.finset_sup_apply_le (mul_nonneg hD.le (apply_nonneg _ _)) fun q hq' =>
        h q.1 (Finset.mem_image_of_mem _ hq') f
    calc |T f| ≤ C * (s.sup fun q : P => q.1) f := hC f
      _ ≤ (C + 1) * (D * p f) :=
          mul_le_mul (by linarith) hs (apply_nonneg _ _) (by positivity)
      _ = (C + 1) * D * p f := by ring

variable [Module (EuclideanCliffordAlgebra n) X] [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]

/-- **`X*` through `X'`** [BDS82, 2.6, p. 15; 2.9, Proposition, pp. 19–20]: for a proper system on
a left `A`-module, a left `A`-linear functional `T` lies in the dual `X*` exactly when one of its
traces `τ_{e_A} T` lies in the real dual `X'`, and then all of them do. -/
theorem mem_cliffordDual_iff_traceFunctional_mem {P : Set (Seminorm ℝ X)}
    (hP : IsProperSeminormSystem (· • ·) P)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) (s : Finset (Fin n)) :
    T ∈ cliffordDual hP ↔ traceFunctional s T ∈ realDual hP := by
  obtain ⟨C₀, hC₀, hbound⟩ := hP.bound
  have hK : 0 ≤ C₀ * ∑ t, cliffordNormZero n (euclideanCliffordMonomial n t) :=
    mul_nonneg (by linarith) (sum_nonneg fun t _ => cliffordNormZero_nonneg _)
  have hPK : ∀ p ∈ P, ∀ t f, p (euclideanCliffordMonomial n t • f) ≤
      (C₀ * ∑ t, cliffordNormZero n (euclideanCliffordMonomial n t)) * p f := by
    intro p hp t f
    refine (hbound p hp _ f).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (by linarith)) (apply_nonneg _ _))
    exact single_le_sum (f := fun t => cliffordNormZero n (euclideanCliffordMonomial n t))
      (fun t _ => cliffordNormZero_nonneg _) (mem_univ t)
  generalize C₀ * ∑ t, cliffordNormZero n (euclideanCliffordMonomial n t) = K at hK hPK
  constructor
  · rintro ⟨p, hp, C, hC, h⟩
    refine ⟨p, hp, Real.sqrt (2 ^ n) * |C| + 1, by positivity, fun f => ?_⟩
    have hsq : ∀ f, cliffordInnerZero n (T f) (T f) ≤ (C * p f) ^ 2 := fun f => by
      rw [← cliffordNormZero_sq]
      exact pow_le_pow_left₀ (cliffordNormZero_nonneg _) (h f) 2
    refine (abs_traceFunctional_le_of_bounded p hsq s f).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _)
  · rintro ⟨p, hp, C, hC, h⟩
    have hb := bounded_of_abs_traceFunctional_le p hK hC.le (hPK p hp) h
    have hCK : 0 ≤ C * K * K := mul_nonneg (mul_nonneg hC.le hK) hK
    refine ⟨p, hp, C * K * K + 1, by linarith, fun f => ?_⟩
    have h1 : cliffordNormZero n (T f) ≤ C * K * K * p f := by
      rw [cliffordNormZero]
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hCK (apply_nonneg _ _), hb f⟩
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))

end RealDual

end CliffordAnalysis
