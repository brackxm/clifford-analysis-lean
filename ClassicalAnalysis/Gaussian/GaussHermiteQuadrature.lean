/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Gaussian.HermiteChristoffelDarboux
public import Mathlib.LinearAlgebra.Lagrange


/-!
# Gauss–Hermite quadrature

The `n` distinct real zeros of `Heₙ` (`ClassicalAnalysis/Gaussian/HermiteChristoffelDarboux.lean`) are the nodes of
a quadrature rule for the standard Gaussian measure `γ`, exact on the polynomials of degree `< 2n`:

* `gaussHermiteNodes`, `card_gaussHermiteNodes` — the `n` zeros of `Heₙ`;
* `gaussHermiteWeight`, `integral_eval_eq_sum_of_degree_lt` — the weights `w_z = ∫ ℓ_z dγ` of the
  Lagrange basis, exact below degree `n` by interpolation;
* `integral_eval_eq_sum_gaussHermite` — **Gauss–Hermite quadrature**: `∫ f dγ = ∑_z w_z f(z)` for
  `deg f < 2n`, dividing `f` by `Heₙ` and using its orthogonality to the quotient;
* `gaussHermiteWeight_pos`, `sum_gaussHermiteWeight` — **the weights are positive**,
  `w_z = ∫ ℓ_z² dγ`, and sum to `1`;
* `gaussHermiteWeight_eq` — **the Christoffel numbers** `w_z = 1/∑_{k<n} Heₖ(z)²/k! =
  (n − 1)!/(n Heₙ₋₁(z)²)`, from the rule applied to the kernel `∑_{k<n} Heₖ(x) Heₖ(z)/k!`, which
  vanishes at the other nodes by Christoffel–Darboux;
* `integral_ne_sum_gaussHermite` — the rule is not exact at degree `2n`: `f = Heₙ²`.

Classical.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial ProbabilityTheory

namespace ClassicalAnalysis

local notation "γ" => gaussianReal 0 1

/-- The Gauss–Hermite nodes: the `n` zeros of `Heₙ`. -/
def gaussHermiteNodes (n : ℕ) : Finset ℝ := (hermiteReal n).roots.toFinset

/-- There are `n` Gauss–Hermite nodes. -/
theorem card_gaussHermiteNodes (n : ℕ) : (gaussHermiteNodes n).card = n := by
  rw [gaussHermiteNodes, Multiset.toFinset_card_of_nodup (nodup_roots_hermiteReal n),
    card_roots_hermiteReal]

/-- The nodes are zeros of `Heₙ`. -/
theorem eval_hermiteReal_of_mem {n : ℕ} {z : ℝ} (hz : z ∈ gaussHermiteNodes n) :
    (hermiteReal n).eval z = 0 := by
  rw [gaussHermiteNodes, Multiset.mem_toFinset, mem_roots (hermiteReal_ne_zero n)] at hz
  exact hz

/-- The Gauss–Hermite weight of a node `z`: `∫ ℓ_z dγ` for the Lagrange basis polynomial `ℓ_z`. -/
def gaussHermiteWeight (n : ℕ) (z : ℝ) : ℝ :=
  ∫ x, (Lagrange.basis (gaussHermiteNodes n) id z).eval x ∂γ

/-- The rule is exact below degree `n`, by Lagrange interpolation. -/
theorem integral_eval_eq_sum_of_degree_lt {n : ℕ} {r : ℝ[X]} (hr : r.degree < n) :
    ∫ x, r.eval x ∂γ = ∑ z ∈ gaussHermiteNodes n, gaussHermiteWeight n z * r.eval z := by
  have hinj : Set.InjOn (id : ℝ → ℝ) (gaussHermiteNodes n) := Set.injOn_id _
  have h := Lagrange.eq_interpolate hinj (f := r) (by rw [card_gaussHermiteNodes]; exact hr)
  conv_lhs => rw [h]
  simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C, id]
  rw [integral_finsetSum _ fun z _ => (integrable_eval_gaussianReal _).const_mul _]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_const_mul, gaussHermiteWeight, mul_comm]

/-- **Gauss–Hermite quadrature**: `∫ f dγ = ∑_z w_z f(z)` over the zeros `z` of `Heₙ`, for every
real polynomial `f` of degree `< 2n`. -/
theorem integral_eval_eq_sum_gaussHermite {n : ℕ} {f : ℝ[X]} (hf : f.natDegree < 2 * n) :
    ∫ x, f.eval x ∂γ = ∑ z ∈ gaussHermiteNodes n, gaussHermiteWeight n z * f.eval z := by
  set p := hermiteReal n
  have hp : p.Monic := (hermite_monic n).map _
  have hpn : p.natDegree = n := natDegree_hermiteReal n
  have hsplit := modByMonic_add_div f p
  have hq : (f /ₘ p).natDegree < n := by
    rw [natDegree_divByMonic f hp, hpn]; omega
  have hr : (f %ₘ p).degree < n := by
    have := degree_modByMonic_lt f hp
    rwa [degree_eq_natDegree hp.ne_zero, hpn] at this
  have h1 : ∫ x, f.eval x ∂γ = ∫ x, (f %ₘ p).eval x ∂γ + ∫ x, p.eval x * (f /ₘ p).eval x ∂γ := by
    rw [← integral_add (integrable_eval_gaussianReal _)
      ((integrable_eval_gaussianReal (p * (f /ₘ p))).congr (ae_of_all _ fun x => by simp))]
    congr 1; funext x
    conv_lhs => rw [← hsplit]
    simp
  have h2 : ∫ x, p.eval x * (f /ₘ p).eval x ∂γ = 0 := by
    simp_rw [p, eval_hermiteReal]
    exact integral_aeval_hermite_mul_eval_eq_zero hq
  rw [h1, h2, add_zero, integral_eval_eq_sum_of_degree_lt hr]
  refine Finset.sum_congr rfl fun z hz => ?_
  congr 1
  conv_rhs => rw [← hsplit]
  have hz' : p.eval z = 0 := eval_hermiteReal_of_mem hz
  simp [hz']

/-- **The Gauss–Hermite weights are positive**: `w_z = ∫ ℓ_z² dγ > 0`. -/
theorem gaussHermiteWeight_pos {n : ℕ} {z : ℝ} (hz : z ∈ gaussHermiteNodes n) :
    0 < gaussHermiteWeight n z := by
  classical
  have hinj : Set.InjOn (id : ℝ → ℝ) (gaussHermiteNodes n) := Set.injOn_id _
  set ℓ := Lagrange.basis (gaussHermiteNodes n) id z
  have hn : 0 < n := by
    rw [← card_gaussHermiteNodes n]; exact Finset.card_pos.2 ⟨z, hz⟩
  have hdeg : (ℓ ^ 2).natDegree < 2 * n := by
    rw [natDegree_pow, Lagrange.natDegree_basis hinj hz, card_gaussHermiteNodes]; omega
  have h := integral_eval_eq_sum_gaussHermite hdeg
  rw [Finset.sum_eq_single z (fun y hy hyz => by
      rw [eval_pow]
      have := Lagrange.eval_basis_of_ne (v := id) (Ne.symm hyz) hy
      simp only [id] at this
      simp [ℓ, this])
    (fun h => absurd hz h)] at h
  have hself := Lagrange.eval_basis_self hinj hz
  simp only [id] at hself
  rw [eval_pow, hself, one_pow, mul_one] at h
  rw [← h]
  have hpos := integral_eval_mul_sq_pos (u := C 1) (fun _ => by simp) (Lagrange.basis_ne_zero hinj hz)
  simpa using hpos

/-- The Gauss–Hermite weights sum to `1`. -/
theorem sum_gaussHermiteWeight {n : ℕ} (hn : 0 < n) :
    ∑ z ∈ gaussHermiteNodes n, gaussHermiteWeight n z = 1 := by
  have h := integral_eval_eq_sum_gaussHermite (f := C 1) (by simp; omega)
  simpa using h.symm

/-- **The Christoffel numbers**: the Gauss–Hermite weight at a zero `z` of `Heₙ₊₁` is
`w_z = 1/∑_{k ≤ n} Heₖ(z)²/k! = n!/((n + 1) Heₙ(z)²)`. -/
theorem gaussHermiteWeight_eq {n : ℕ} {z : ℝ} (hz : z ∈ gaussHermiteNodes (n + 1)) :
    gaussHermiteWeight (n + 1) z = n.factorial / ((n + 1) * aeval z (hermite n) ^ 2) := by
  classical
  -- the kernel `K(x, z) = ∑_{k ≤ n} Heₖ(x) Heₖ(z)/k!` as a polynomial in `x`
  set K : ℝ[X] := ∑ k ∈ Finset.range (n + 1),
    C (aeval z (hermite k) / k.factorial) * hermiteReal k
  have hKeval : ∀ x, K.eval x = ∑ k ∈ Finset.range (n + 1),
      aeval x (hermite k) * aeval z (hermite k) / k.factorial := fun x => by
    simp only [K, eval_finsetSum, eval_mul, eval_C, eval_hermiteReal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hKdeg : K.natDegree < 2 * (n + 1) := by
    refine (natDegree_sum_le_of_forall_le _ _ (n := n) fun k hk => ?_).trans_lt (by omega)
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_hermiteReal]; exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hq := integral_eval_eq_sum_gaussHermite hKdeg
  -- `∫ K(·, z) dγ = 1`
  have hint : ∫ x, K.eval x ∂γ = 1 := by
    simp_rw [hKeval]
    rw [integral_finsetSum _ fun k _ => by
      simp_rw [mul_div_assoc]
      exact (integrable_aeval_gaussianReal _).mul_const _]
    rw [Finset.sum_eq_single 0]
    · simp [hermite_zero]
    · intro k _ hk
      have h0 := integral_aeval_hermite_mul_eval_eq_zero (n := k) (f := C 1)
        (by simp; omega)
      simp_rw [mul_div_assoc]
      rw [integral_mul_const]
      simp at h0
      rw [h0, zero_mul]
    · simp
  -- `K(y, z) = 0` at the other zeros, by Christoffel–Darboux
  have hoff : ∀ y ∈ gaussHermiteNodes (n + 1), y ≠ z →
      gaussHermiteWeight (n + 1) y * K.eval y = 0 := fun y hy hyz => by
    have hcd := sub_mul_sum_aeval_hermite n y z
    rw [← eval_hermiteReal, ← eval_hermiteReal (n + 1) z, eval_hermiteReal_of_mem hy,
      eval_hermiteReal_of_mem hz] at hcd
    simp only [zero_mul, mul_zero, sub_zero, zero_div] at hcd
    rw [hKeval, (mul_eq_zero.1 hcd).resolve_left (sub_ne_zero.2 hyz), mul_zero]
  rw [Finset.sum_eq_single z hoff (fun h => absurd hz h), hint] at hq
  -- `K(z, z) = (n + 1) Heₙ(z)²/n!`
  have hzz : K.eval z = (n + 1) * aeval z (hermite n) ^ 2 / n.factorial := by
    rw [hKeval]
    have h := sum_aeval_hermite_sq_eq n z
    have h0 : aeval z (hermite (n + 1)) = 0 := by
      rw [← eval_hermiteReal]; exact eval_hermiteReal_of_mem hz
    rw [h0, mul_zero, sub_zero, derivative_hermite_succ, map_mul, map_natCast] at h
    calc ∑ k ∈ Finset.range (n + 1), aeval z (hermite k) * aeval z (hermite k) / k.factorial
        = ∑ k ∈ Finset.range (n + 1), aeval z (hermite k) ^ 2 / k.factorial :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [h]; push_cast; ring
  rw [hzz] at hq
  have hne : (n + 1 : ℝ) * aeval z (hermite n) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, zero_div, mul_zero] at hq
    exact zero_ne_one hq.symm
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [eq_div_iff hne]
  field_simp at hq
  linear_combination -hq

/-- **Gauss–Hermite quadrature is not exact at degree `2n`**: for `f = Heₙ²`, `∫ f dγ = n!` while
`∑_z w_z f(z) = 0`. -/
theorem integral_ne_sum_gaussHermite (n : ℕ) :
    ∫ x, (hermiteReal n ^ 2).eval x ∂γ ≠
      ∑ z ∈ gaussHermiteNodes n, gaussHermiteWeight n z * (hermiteReal n ^ 2).eval z := by
  rw [Finset.sum_eq_zero fun z hz => by rw [eval_pow, eval_hermiteReal_of_mem hz]; simp]
  simp_rw [eval_pow, eval_hermiteReal, sq]
  rw [integral_aeval_hermite_mul_aeval_hermite_gaussianReal]
  simp only [ite_true]
  exact_mod_cast n.factorial_ne_zero

end ClassicalAnalysis
