/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polynomial.CliffordHStar
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# `Cl_{0,n}`-linear against real-linear functionals

[BDS82, 2.8, Proposition, pp. 16–19]: on a left `Cl_{0,n}`-module `X`, a left `Cl_{0,n}`-linear
functional `T : X → Cl_{0,n}` is determined by any one of its real traces
`τ_{e_A} T = τ(e_A T(·))`, `τ = 2ⁿ [·]₀` (`traceFunctional`):

* `T f = 2⁻ⁿ ∑_A ⟨τ_{e_A} T, f⟩ ē_A` and `⟨τ_{e_A} T, f⟩ = ⟨τ_{e₀} T, e_A f⟩`
  (`eq_sum_traceFunctional`, `traceFunctional_apply_eq`);
* `T = 0` as soon as `τ_{e_A} T = 0` for one `A` (`eq_zero_of_traceFunctional_eq_zero`);
* every real functional is `τ_{e_A} T_A` for exactly one `Cl_{0,n}`-linear `T_A`
  (`cliffordLinearOfReal`, `traceFunctional_cliffordLinearOfReal`), so `T ↦ τ_{e_A} T` is a
  bijection (`cliffordFunctionalEquiv`, `existsUnique_traceFunctional_eq`,
  `eq_zero_iff_exists_traceFunctional_eq_zero`, the forms of [DB79, Proposition 1.1]).

`T_A f` is the element `μ` with `T(ē_A λ f) = τ(μ λ)` for all `λ`, which exists and is unique
because the trace represents the real functionals on `Cl_{0,n}` (`existsUnique_cliffordTrace`);
its left linearity is that uniqueness again.  The source's formula
`T_A f = 2⁻ⁿ ∑_B ē_B ⟨T, ē_A e_B f⟩` is the reconstruction `eq_sum_traceFunctional` applied to
`T_A`.  
## The Hahn–Banach theorem [BDS82, 2.10]

For a real seminorm `p` on `X` with `p(e_A f) ≤ K p(f)`, a left-linear `T` on a submodule with
`|T g|₀ ≤ C p(g)` extends to a left-linear `T*` on `X` with `|T* f|₀ ≤ C* p(f)`
(`exists_cliffordLinear_extension`, the bounds squared).  As in the source: extend the real
functional `τ_{e₀} T`, bounded by `2^{n/2} C p`
(`cliffordTrace_euclideanCliffordMonomial_mul_sq_le`), by mathlib's
`exists_extension_of_le_sublinear`, and take its `Cl_{0,n}`-linear functional; it agrees with `T` on
the submodule because the difference has zero trace there, and each coefficient of `T* f` is
`± 2⁻ⁿ G(e_A f)`.  In the same setting, `T` is bounded exactly when one of its traces is
[BDS82, 2.9] (`abs_traceFunctional_le_of_bounded`, `bounded_of_abs_traceFunctional_le`); the norm
of `a` is controlled by its traces `τ(e_A a)` (`cliffordInnerZero_self_le_of_abs_cliffordTrace_le`).

## Systems of seminorms and density [BDS82, 2.4, 2.9, 2.11]

The source works with a proper system `P` of seminorms, each with `p(λ f) ≤ C₀ |λ|₀ p(f)` [P₁],
so `p(e_A f) ≤ C₀ 2^{n/2} p(f)`: 2.9 and 2.10 concern one `p ∈ P` at a time and are the theorems
above, 2.9 restated for the system (`exists_bounded_iff_exists_traceFunctional_bounded`).  The
topology of such a system is locally convex, and there a submodule is dense exactly when every
left-linear functional with a continuous trace that vanishes on it vanishes
(`dense_iff_forall_cliffordLinear_eq_zero`, Corollary 2.11): mathlib's
`geometric_hahn_banach_point_closed` separates a point from the closure, a subspace on which the
separating functional must vanish, and its `Cl_{0,n}`-linear functional vanishes on the submodule
because each trace is `G(e_A ·)`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The reconstruction from the trace** [BDS82, 2.8, p. 17]:
`a = 2⁻ⁿ ∑_A τ(e_A a) ē_A`. -/
theorem eq_sum_cliffordTrace_smul (a : EuclideanCliffordAlgebra n) :
    a = ∑ s, (((2 : ℝ) ^ n)⁻¹ * cliffordTrace n (euclideanCliffordMonomial n s * a)) •
      cliffordConj (euclideanCliffordMonomial n s) := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr a]
  refine sum_congr rfl fun s _ => ?_
  rw [cliffordTrace_euclideanCliffordMonomial_mul, cliffordConj_euclideanCliffordMonomial,
    euclideanCliffordMonomial_sq_sign, smul_smul, euclideanCliffordBasis_eq_monomial,
    ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul, mul_comm, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

variable {X : Type*} [AddCommGroup X] [Module (EuclideanCliffordAlgebra n) X] [Module ℝ X]
  [IsScalarTower ℝ (EuclideanCliffordAlgebra n) X]

/-- The real functional `τ_{e_A} T = τ(e_A T(·))` of a left `Cl_{0,n}`-linear functional `T`
[BDS82, 2.8, p. 16]. -/
def traceFunctional (s : Finset (Fin n))
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) : X →ₗ[ℝ] ℝ :=
  (cliffordTrace n) ∘ₗ (LinearMap.mulLeft ℝ (euclideanCliffordMonomial n s)) ∘ₗ
    (T.restrictScalars ℝ)

theorem traceFunctional_apply (s : Finset (Fin n))
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) (f : X) :
    traceFunctional s T f = cliffordTrace n (euclideanCliffordMonomial n s * T f) := rfl

/-- `⟨τ_{e_A} T, f⟩ = ⟨τ_{e₀} T, e_A f⟩` [BDS82, 2.8, p. 16]. -/
theorem traceFunctional_apply_eq (s : Finset (Fin n))
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) (f : X) :
    traceFunctional s T f = traceFunctional ∅ T (euclideanCliffordMonomial n s • f) := by
  rw [traceFunctional_apply, traceFunctional_apply, map_smul, smul_eq_mul,
    euclideanCliffordMonomial_empty, one_mul]

/-- **A `Cl_{0,n}`-linear functional from its real traces** [BDS82, 2.8, Proposition, p. 17]:
`T f = 2⁻ⁿ ∑_A ⟨τ_{e_A} T, f⟩ ē_A`. -/
theorem eq_sum_traceFunctional (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n)
    (f : X) :
    T f = ∑ s, (((2 : ℝ) ^ n)⁻¹ * traceFunctional s T f) •
      cliffordConj (euclideanCliffordMonomial n s) := by
  conv_lhs => rw [eq_sum_cliffordTrace_smul (T f)]
  rfl

/-- **A `Cl_{0,n}`-linear functional vanishes as soon as one real trace does** [BDS82, 2.8,
Proposition, (iii), p. 17]. -/
theorem eq_zero_of_traceFunctional_eq_zero {s : Finset (Fin n)}
    {T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n}
    (h : traceFunctional s T = 0) : T = 0 := by
  ext f
  rw [LinearMap.zero_apply]
  refine eq_zero_of_forall_cliffordTrace_mul_eq_zero (a := T f) fun b => ?_
  have hb := LinearMap.congr_fun h ((cliffordConj (euclideanCliffordMonomial n s) * b) • f)
  rw [traceFunctional_apply, map_smul, smul_eq_mul, LinearMap.zero_apply, ← mul_assoc,
    ← mul_assoc, euclideanCliffordMonomial_mul_cliffordConj_self, one_mul,
    cliffordTrace_mul_comm] at hb
  exact hb

/-- The element `μ` with `T(ē_A λ f) = τ(μ λ)` for every `λ` [BDS82, 2.8, proof (ii), p. 18]. -/
def realFunctionalCoeff (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) (f : X) :
    EuclideanCliffordAlgebra n :=
  (existsUnique_cliffordTrace (T ∘ₗ ((LinearMap.mulLeft ℝ
    (cliffordConj (euclideanCliffordMonomial n s))).smulRight f))).choose

theorem realFunctionalCoeff_spec (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) (f : X)
    (b : EuclideanCliffordAlgebra n) :
    T ((cliffordConj (euclideanCliffordMonomial n s) * b) • f) =
      cliffordTrace n (realFunctionalCoeff s T f * b) :=
  (existsUnique_cliffordTrace (T ∘ₗ ((LinearMap.mulLeft ℝ
    (cliffordConj (euclideanCliffordMonomial n s))).smulRight f))).choose_spec.1 b

theorem realFunctionalCoeff_unique (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) (f : X)
    {a : EuclideanCliffordAlgebra n}
    (ha : ∀ b, T ((cliffordConj (euclideanCliffordMonomial n s) * b) • f) =
      cliffordTrace n (a * b)) :
    a = realFunctionalCoeff s T f :=
  (existsUnique_cliffordTrace (T ∘ₗ ((LinearMap.mulLeft ℝ
    (cliffordConj (euclideanCliffordMonomial n s))).smulRight f))).choose_spec.2 a ha

/-- **The `Cl_{0,n}`-linear functional `T_A` of a real functional `T`** [BDS82, 2.8, Proposition,
p. 17]: `T_A f = μ` with `T(ē_A λ f) = τ(μ λ)`. -/
def cliffordLinearOfReal (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) :
    X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n where
  toFun := realFunctionalCoeff s T
  map_add' f g := (realFunctionalCoeff_unique s T (f + g) fun b => by
    rw [smul_add, map_add, realFunctionalCoeff_spec, realFunctionalCoeff_spec, ← map_add,
      add_mul]).symm
  map_smul' c f := (realFunctionalCoeff_unique s T (c • f) fun b => by
    rw [smul_smul, mul_assoc, realFunctionalCoeff_spec, RingHom.id_apply, smul_eq_mul,
      ← mul_assoc, cliffordTrace_mul_comm, ← mul_assoc]).symm

theorem cliffordLinearOfReal_apply (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) (f : X) :
    cliffordLinearOfReal s T f = realFunctionalCoeff s T f := rfl

/-- **Every real functional is a trace of a `Cl_{0,n}`-linear one** [BDS82, 2.8, Proposition,
p. 17]: `τ_{e_A} T_A = T`. -/
theorem traceFunctional_cliffordLinearOfReal (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) :
    traceFunctional s (cliffordLinearOfReal s T) = T := by
  ext f
  rw [traceFunctional_apply, cliffordLinearOfReal_apply, cliffordTrace_mul_comm,
    ← realFunctionalCoeff_spec, cliffordConj_euclideanCliffordMonomial_mul_self, one_smul]

/-- **… and uniquely** [BDS82, 2.8, Proposition, p. 17]: for each `A`, `T ↦ τ_{e_A} T` is a
bijection from the `Cl_{0,n}`-linear functionals onto the real ones. -/
def cliffordFunctionalEquiv (s : Finset (Fin n)) :
    (X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) ≃ (X →ₗ[ℝ] ℝ) where
  toFun := traceFunctional s
  invFun := cliffordLinearOfReal s
  left_inv U := by
    have h : traceFunctional s (cliffordLinearOfReal s (traceFunctional s U) - U) = 0 := by
      ext f
      rw [LinearMap.zero_apply, traceFunctional_apply, LinearMap.sub_apply, mul_sub, map_sub,
        ← traceFunctional_apply, ← traceFunctional_apply, traceFunctional_cliffordLinearOfReal,
        sub_self]
    exact sub_eq_zero.mp (eq_zero_of_traceFunctional_eq_zero h)
  right_inv := traceFunctional_cliffordLinearOfReal s

/-- **[DB79, Proposition 1.1, p. 15]**: for each `A`, every real functional `T` is `τ_{e_A} T_A`
for exactly one left `Cl_{0,n}`-linear `T_A`. -/
theorem existsUnique_traceFunctional_eq (s : Finset (Fin n)) (T : X →ₗ[ℝ] ℝ) :
    ∃! T' : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n,
      ∀ f, cliffordTrace n (euclideanCliffordMonomial n s * T' f) = T f :=
  ⟨cliffordLinearOfReal s T, fun f =>
    LinearMap.congr_fun (traceFunctional_cliffordLinearOfReal s T) f,
    fun _ h => (cliffordFunctionalEquiv s).injective ((LinearMap.ext h).trans
      (traceFunctional_cliffordLinearOfReal s T).symm)⟩

/-- **[DB79, Proposition 1.1, p. 15]**: `T = 0` iff `τ_{e_A} T = 0` for some `A`. -/
theorem eq_zero_iff_exists_traceFunctional_eq_zero
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    T = 0 ↔ ∃ s : Finset (Fin n), traceFunctional s T = 0 :=
  ⟨fun h => ⟨∅, by rw [h]; ext; simp [traceFunctional_apply]⟩,
    fun ⟨_, hs⟩ => eq_zero_of_traceFunctional_eq_zero hs⟩

/-! ### The Hahn–Banach theorem for `Cl_{0,n}`-modules [BDS82, 2.10] -/

/-- `τ(e_A a)² ≤ 2ⁿ (a, a)₀`. -/
theorem cliffordTrace_euclideanCliffordMonomial_mul_sq_le (s : Finset (Fin n))
    (a : EuclideanCliffordAlgebra n) :
    cliffordTrace n (euclideanCliffordMonomial n s * a) ^ 2 ≤ 2 ^ n * cliffordInnerZero n a a := by
  rw [cliffordTrace_euclideanCliffordMonomial_mul, cliffordInnerZero_self]
  have h := Finset.single_le_sum (f := fun s => ((euclideanCliffordBasis n).repr a s) ^ 2)
    (fun s _ => sq_nonneg _) (mem_univ s)
  have hsign : ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
  calc (2 ^ n * ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2) * (euclideanCliffordBasis n).repr a s)) ^ 2
      = 2 ^ n * (2 ^ n * ((euclideanCliffordBasis n).repr a s) ^ 2) := by
        rw [mul_pow, mul_pow, hsign]; ring
    _ ≤ 2 ^ n * (2 ^ n * ∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h h2) h2

/-- **The norm from the traces**: `(a, a)₀ ≤ M²` as soon as `|τ(e_A a)| ≤ M` for every `A`
[BDS82, 2.9, proof, p. 20]. -/
theorem cliffordInnerZero_self_le_of_abs_cliffordTrace_le (a : EuclideanCliffordAlgebra n) {M : ℝ}
    (h : ∀ s, |cliffordTrace n (euclideanCliffordMonomial n s * a)| ≤ M) :
    cliffordInnerZero n a a ≤ M ^ 2 := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  rw [cliffordInnerZero_self]
  have hcoeff : ∀ s, ((euclideanCliffordBasis n).repr a s) ^ 2 * (2 ^ n) ^ 2 ≤ M ^ 2 := fun s => by
    have hsign : ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    have hsq := sq_le_sq' (abs_le.mp (h s)).1 (abs_le.mp (h s)).2
    rw [cliffordTrace_euclideanCliffordMonomial_mul] at hsq
    calc ((euclideanCliffordBasis n).repr a s) ^ 2 * (2 ^ n) ^ 2
        = (2 ^ n * ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2) *
            (euclideanCliffordBasis n).repr a s)) ^ 2 := by
          rw [mul_pow, mul_pow, hsign]; ring
      _ ≤ M ^ 2 := hsq
  have hsum : (∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2) * (2 ^ n) ^ 2 ≤ 2 ^ n * M ^ 2 := by
    rw [Finset.sum_mul]
    calc ∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2 * (2 ^ n) ^ 2
        ≤ ∑ _s : Finset (Fin n), M ^ 2 := sum_le_sum fun s _ => hcoeff s
      _ = 2 ^ n * M ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have : (2 ^ n * ∑ s, ((euclideanCliffordBasis n).repr a s) ^ 2) * 2 ^ n ≤ M ^ 2 * 2 ^ n := by
    nlinarith [hsum]
  exact le_of_mul_le_mul_right this h2n

/-- **The Hahn–Banach theorem for `Cl_{0,n}`-modules** [BDS82, 2.10, Theorem, pp. 20–21]: let `p`
be a real seminorm on a left `Cl_{0,n}`-module `X` with `p(e_A f) ≤ K p(f)`, and `T` a left-linear
functional on a submodule `Y` with `|T g|₀ ≤ C p(g)`.  Then `T` extends to a left-linear `T*` on
`X` with `|T* f|₀ ≤ C* p(f)`.  The bounds are stated squared, `|a|₀² = (a, a)₀`. -/
theorem exists_cliffordLinear_extension (Y : Submodule (EuclideanCliffordAlgebra n) X)
    (T : Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) (p : Seminorm ℝ X)
    {K C : ℝ} (hC : 0 ≤ C)
    (hpK : ∀ s f, p (euclideanCliffordMonomial n s • f) ≤ K * p f)
    (hT : ∀ g : Y, cliffordInnerZero n (T g) (T g) ≤ (C * p g) ^ 2) :
    ∃ T' : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n,
      (∀ g : Y, T' g = T g) ∧
        ∃ C' : ℝ, ∀ f, cliffordInnerZero n (T' f) (T' f) ≤ (C' * p f) ^ 2 := by
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℝ, C₁ = Real.sqrt (2 ^ n) * C := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := hC₁ ▸ mul_nonneg (Real.sqrt_nonneg _) hC
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  -- the real trace of `T` on `Y`, as a partial functional on `X`
  let t : Y.restrictScalars ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun g => cliffordTrace n (T ⟨g.1, g.2⟩)
      map_add' := fun g h => by
        have e : (⟨(g + h).1, (g + h).2⟩ : Y) = ⟨g.1, g.2⟩ + ⟨h.1, h.2⟩ := rfl
        simp only [e, map_add]
      map_smul' := fun c g => by
        have e : (⟨(c • g).1, (c • g).2⟩ : Y) =
            algebraMap ℝ (EuclideanCliffordAlgebra n) c • ⟨g.1, g.2⟩ :=
          Subtype.ext (by simp [algebraMap_smul])
        simp only [e, map_smul, smul_eq_mul, ← Algebra.smul_def, RingHom.id_apply] }
  have ht : ∀ g : Y.restrictScalars ℝ, |t g| ≤ C₁ * p g := fun g => by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hC₁0 (apply_nonneg _ _))
    calc t g ^ 2 ≤ 2 ^ n * cliffordInnerZero n (T ⟨g.1, g.2⟩) (T ⟨g.1, g.2⟩) := by
          have h := cliffordTrace_euclideanCliffordMonomial_mul_sq_le ∅ (T ⟨g.1, g.2⟩)
          rwa [euclideanCliffordMonomial_empty, one_mul] at h
      _ ≤ 2 ^ n * (C * p g) ^ 2 := mul_le_mul_of_nonneg_left (hT _) h2n.le
      _ = (C₁ * p g) ^ 2 := by
          rw [hC₁, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2n.le]
          ring
  obtain ⟨G, hGt, hGN⟩ := exists_extension_of_le_sublinear ⟨Y.restrictScalars ℝ, t⟩
    (fun f => C₁ * p f)
    (fun c hc f => by rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hc]; ring)
    (fun f g => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (map_add_le_add _ _ _) hC₁0)
    (fun g => (le_abs_self _).trans (ht g))
  have hGabs : ∀ f, |G f| ≤ C₁ * p f := fun f => abs_le.mpr
    ⟨by have := hGN (-f); rw [map_neg, map_neg_eq_map] at this; linarith, hGN f⟩
  refine ⟨cliffordLinearOfReal (∅ : Finset (Fin n)) G, fun g => ?_, C₁ * K, fun f => ?_⟩
  · -- the extension agrees with `T` on `Y`: their difference has zero trace there
    let D : Y →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n :=
      (cliffordLinearOfReal (∅ : Finset (Fin n)) G).comp Y.subtype - T
    have hD : traceFunctional (∅ : Finset (Fin n)) D = 0 := by
      ext y
      have h1 := LinearMap.congr_fun
        (traceFunctional_cliffordLinearOfReal (∅ : Finset (Fin n)) G) (y : X)
      rw [traceFunctional_apply] at h1 ⊢
      rw [LinearMap.zero_apply, LinearMap.sub_apply, mul_sub, map_sub, LinearMap.comp_apply,
        Submodule.subtype_apply, h1, hGt ⟨y.1, y.2⟩, euclideanCliffordMonomial_empty, one_mul]
      exact sub_self _
    have := LinearMap.congr_fun (eq_zero_of_traceFunctional_eq_zero hD) g
    rw [LinearMap.sub_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.zero_apply, sub_eq_zero] at this
    exact this
  · -- the bound, coefficient by coefficient
    refine cliffordInnerZero_self_le_of_abs_cliffordTrace_le _ fun s => ?_
    rw [← traceFunctional_apply, traceFunctional_apply_eq,
      traceFunctional_cliffordLinearOfReal]
    exact (hGabs _).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hpK s f) hC₁0)

/-- **Boundedness through one trace** [BDS82, 2.9, Proposition, pp. 19–20], for one seminorm with
`p(e_A f) ≤ K p(f)`: if `|T f|₀ ≤ C p(f)` then every `|⟨τ_{e_A} T, f⟩| ≤ 2^{n/2} |C| p(f)`;
conversely, if one `|⟨τ_{e_A} T, f⟩| ≤ C p(f)`, then `|T f|₀ ≤ C K² p(f)`.  Squared as before. -/
theorem abs_traceFunctional_le_of_bounded
    {T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n}
    (p : Seminorm ℝ X) {C : ℝ} (hT : ∀ f, cliffordInnerZero n (T f) (T f) ≤ (C * p f) ^ 2)
    (s : Finset (Fin n)) (f : X) :
    |traceFunctional s T f| ≤ Real.sqrt (2 ^ n) * |C| * p f := by
  have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
    (apply_nonneg _ _))
  calc traceFunctional s T f ^ 2 ≤ 2 ^ n * cliffordInnerZero n (T f) (T f) :=
        cliffordTrace_euclideanCliffordMonomial_mul_sq_le s (T f)
    _ ≤ 2 ^ n * (C * p f) ^ 2 := mul_le_mul_of_nonneg_left (hT f) h2n
    _ = (Real.sqrt (2 ^ n) * |C| * p f) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h2n, sq_abs]; ring

theorem bounded_of_abs_traceFunctional_le
    {T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n} (p : Seminorm ℝ X)
    {K C : ℝ} (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hpK : ∀ s f, p (euclideanCliffordMonomial n s • f) ≤ K * p f) {s : Finset (Fin n)}
    (hs : ∀ f, |traceFunctional s T f| ≤ C * p f) (f : X) :
    cliffordInnerZero n (T f) (T f) ≤ (C * K * K * p f) ^ 2 := by
  have h0 : ∀ h, |traceFunctional ∅ T h| ≤ C * K * p h := fun h => by
    have e : traceFunctional ∅ T h =
        traceFunctional s T (cliffordConj (euclideanCliffordMonomial n s) • h) := by
      rw [traceFunctional_apply_eq s, smul_smul, euclideanCliffordMonomial_mul_cliffordConj_self,
        one_smul]
    have hp : p (cliffordConj (euclideanCliffordMonomial n s) • h) =
        p (euclideanCliffordMonomial n s • h) := by
      rw [cliffordConj_euclideanCliffordMonomial, euclideanCliffordMonomial_sq_sign, smul_assoc,
        map_smul_eq_mul, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [e, mul_assoc]
    exact (hs _).trans (mul_le_mul_of_nonneg_left (hp ▸ hpK s h) hC)
  refine cliffordInnerZero_self_le_of_abs_cliffordTrace_le _ fun t => ?_
  rw [← traceFunctional_apply, traceFunctional_apply_eq]
  refine (h0 _).trans ?_
  calc C * K * p (euclideanCliffordMonomial n t • f) ≤ C * K * (K * p f) :=
        mul_le_mul_of_nonneg_left (hpK t f) (mul_nonneg hC hK)
    _ = C * K * K * p f := by ring

/-- **[BDS82, 2.9, Proposition, p. 19], for a system of seminorms**: if every `p ∈ P` satisfies
`p(e_A f) ≤ K p(f)` — as a proper system does by [P₁] (ii), `p(λ f) ≤ C₀ |λ|₀ p(f)`,
`|e_A|₀ = 2^{n/2}` — then `T` is bounded by some `p ∈ P` exactly when some trace `τ_{e_A} T` is. -/
theorem exists_bounded_iff_exists_traceFunctional_bounded (P : Set (Seminorm ℝ X)) {K : ℝ}
    (hK : 0 ≤ K) (hP : ∀ p ∈ P, ∀ s f, p (euclideanCliffordMonomial n s • f) ≤ K * p f)
    (T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n) :
    (∃ p ∈ P, ∃ C : ℝ, ∀ f, cliffordInnerZero n (T f) (T f) ≤ (C * p f) ^ 2) ↔
      ∃ s : Finset (Fin n), ∃ p ∈ P, ∃ C : ℝ, ∀ f, |traceFunctional s T f| ≤ C * p f := by
  constructor
  · rintro ⟨p, hp, C, hC⟩
    exact ⟨∅, p, hp, _, abs_traceFunctional_le_of_bounded p hC ∅⟩
  · rintro ⟨s, p, hp, C, hC⟩
    refine ⟨p, hp, max C 0 * K * K, bounded_of_abs_traceFunctional_le p hK (le_max_right C 0)
      (hP p hp) fun f => (hC f).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (apply_nonneg _ _)

/-! ### Density [BDS82, 2.11] -/

/-- **Density through functionals** [BDS82, 2.11, Corollary, p. 21]: in a locally convex
`Cl_{0,n}`-module, a submodule `Y` is dense exactly when every left-linear functional with a
continuous trace `τ_{e₀} T` that vanishes on `Y` vanishes.  Continuity of one trace is
boundedness of `T` (`bounded_of_abs_traceFunctional_le`). -/
theorem dense_iff_forall_cliffordLinear_eq_zero [TopologicalSpace X] [IsTopologicalAddGroup X]
    [ContinuousSMul ℝ X] [LocallyConvexSpace ℝ X] (Y : Submodule (EuclideanCliffordAlgebra n) X) :
    Dense (Y : Set X) ↔
      ∀ T : X →ₗ[EuclideanCliffordAlgebra n] EuclideanCliffordAlgebra n,
        Continuous (traceFunctional ∅ T) → (∀ y ∈ Y, T y = 0) → T = 0 := by
  constructor
  · intro hY T hT hTY
    refine eq_zero_of_traceFunctional_eq_zero (s := ∅) (LinearMap.ext fun f => ?_)
    have h := hT.ext_on (g := fun _ => (0 : ℝ)) hY continuous_const fun y hy => by
      simp only [traceFunctional_apply, hTY y hy, mul_zero, map_zero]
    exact congrFun h f
  · intro h
    by_contra hd
    obtain ⟨x, hx⟩ : ∃ x, x ∉ (Y.restrictScalars ℝ).topologicalClosure := by
      by_contra hall
      push Not at hall
      refine hd (dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun x => ?_))
      have := hall x
      rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at this
    obtain ⟨g, u, hgx, hgY⟩ := geometric_hahn_banach_point_closed
      (Y.restrictScalars ℝ).topologicalClosure.convex
      (Y.restrictScalars ℝ).isClosed_topologicalClosure hx
    -- `g` vanishes on the closure, a subspace on which it is bounded below
    have hg0 : ∀ b ∈ (Y.restrictScalars ℝ).topologicalClosure, g b = 0 := by
      intro b hb
      by_contra hne
      have hc := hgY (((u - 1) / g b) • b) (Submodule.smul_mem _ _ hb)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hc
      linarith
    have hu : u < 0 := by simpa using hgY 0 (Submodule.zero_mem _)
    have hT := h (cliffordLinearOfReal ∅ (g : X →ₗ[ℝ] ℝ))
      (by rw [traceFunctional_cliffordLinearOfReal]; exact g.continuous) fun y hy => by
        rw [eq_sum_traceFunctional]
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [traceFunctional_apply_eq, traceFunctional_cliffordLinearOfReal,
          ContinuousLinearMap.coe_coe, hg0 _ ((Y.restrictScalars ℝ).le_topologicalClosure
            (Y.smul_mem _ hy)), mul_zero, zero_smul]
    have := congrArg (fun T => traceFunctional ∅ T x) hT
    simp only [traceFunctional_cliffordLinearOfReal, ContinuousLinearMap.coe_coe] at this
    rw [traceFunctional_apply, LinearMap.zero_apply, mul_zero, map_zero] at this
    linarith

end CliffordAnalysis
