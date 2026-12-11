/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteRecurrence
public import ClassicalAnalysis.SpecialFunctions.LaguerreOrthogonality
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# The Laguerre forms of the Hermitean Clifford–Hermite polynomials

[BDeSDeSS07, §4]: in a Dirac–Weyl system acting on a module `M`, on a vacuum `v` (`∂ₐ v = 0` for
every `a`) and with `M = ½|z|²`, the radial vectors `a(M) v` (`radOp`) carry the four types of
`h`-Clifford–Hermite vectors in closed form:

* `hDiracDagger_radOp`, `hDirac_radOp`, `hEuler_radOp`, `hEulerDagger_radOp` — `∂_z† a(M) v =
  ½ z a′(M) v`, `∂_z a(M) v = ½ z† a′(M) v`, `E a(M) v = E† a(M) v = (X a′)(M) v`, from the
  commutator rule `mul_aeval_of_comm` (`[T, a(h)] = W a′(h)` when `[T, h] = W` commutes with `h`);
* `gaussShift_hDirac_hz_radOp`, `gaussShift_hDiracDagger_hzDagger_radOp` — the creation of the
  even types out of the odd ones: `(∂_z − ½z†)(z a v) = β a v + z†z b v` and
  `(∂_z† − ½z)(z† a v) = (n − β) a v + z z† b v`, `b = ½(a′ − a)` (`kPoly`);
* `gaussShift_hDiracDagger_even_radOp`, `gaussShift_hDirac_even_radOp` — back to the odd types:
  `(∂_z† − ½z)(β a v + z†z b v) = z c v`, `(∂_z − ½z†)((n − β) a v + z z† b v) = z† c v`,
  `c = (n + 1)b + X b′ − X b` (`nextPoly`);
* `derivative_generalizedLaguerre_succ`, `derivative_sub_generalizedLaguerre`,
  `generalizedLaguerre_add_one_ode` — `(L_{p+1}^α)′ = −L_p^{α+1}`, `(L_p^α)′ − L_p^α = −L_p^{α+1}`,
  `(α + 1)L_p^{α+1} + X (L_p^{α+1})′ − X L_p^{α+1} = (p + 1)L_{p+1}^α`;
* `hcHermite_laguerre` — **(4.4)–(4.6)**: with `H̃_{2p} = 2ᵖ p! L_pⁿ` and
  `K̃_{2p} = (−1)ᵖ 2^{p−2} p! L_p^{n+1}` (`hTildePoly`, `kTildePoly`), `(∂_z† − ½z)Δ'ᵖ v =
  z (−1)ᵖ(−½)H̃_{2p}(M) v`, `(∂_z − ½z†)Δ'ᵖ v = z† (−1)ᵖ(−½)H̃_{2p}(M) v`,
  `(∂_z − ½z†)(∂_z† − ½z)Δ'ᵖ v = z†z K̃_{2p}(M) v + (−1)^{p+1}½ β H̃_{2p}(M) v` and
  `(∂_z† − ½z)(∂_z − ½z†)Δ'ᵖ v = z z† K̃_{2p}(M) v + (−1)^{p+1}½ (n − β) H̃_{2p}(M) v`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

/-! ## Laguerre identities -/

/-- **`(L_{p+1}^α)′ = −L_p^{α+1}`**. -/
theorem derivative_generalizedLaguerre_succ (α : ℝ) (p : ℕ) :
    derivative (generalizedLaguerre α (p + 1)) = -generalizedLaguerre (α + 1) p := by
  ext i
  rw [coeff_derivative, coeff_neg, coeff_generalizedLaguerre, coeff_generalizedLaguerre]
  by_cases hi : i ≤ p
  · rw [ite_eq_left (by omega), ite_eq_left hi,
      show p + 1 - (i + 1) = p - i by omega,
      show ((p + 1 : ℕ) : ℝ) + α = (p : ℝ) + (α + 1) by push_cast; ring, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  · rw [ite_eq_right (by omega), ite_eq_right hi]
    simp

/-- **`(L_p^α)′ − L_p^α = −L_p^{α+1}`**. -/
private theorem derivative_sub_generalizedLaguerre (α : ℝ) (p : ℕ) :
    derivative (generalizedLaguerre α p) - generalizedLaguerre α p =
      -generalizedLaguerre (α + 1) p := by
  rcases p with _ | p
  · simp
  · rw [derivative_generalizedLaguerre_succ, ← generalizedLaguerre_succ_sub α p]
    ring

/-- **`(α + 1)L_p^{α+1} + X (L_p^{α+1})′ − X L_p^{α+1} = (p + 1)L_{p+1}^α`**. -/
theorem generalizedLaguerre_add_one_ode (α : ℝ) (p : ℕ) :
    C (α + 1) * generalizedLaguerre (α + 1) p + X * derivative (generalizedLaguerre (α + 1) p) -
        X * generalizedLaguerre (α + 1) p =
      C ((p : ℝ) + 1) * generalizedLaguerre α (p + 1) := by
  have hX := X_mul_generalizedLaguerre_add_one α p
  rcases p with _ | p
  · simp only [Nat.cast_zero, zero_add, generalizedLaguerre_zero, derivative_one, mul_zero,
      add_zero, mul_one, map_one, one_mul] at hX ⊢
    linear_combination -hX
  · have hX' := X_mul_generalizedLaguerre_add_one (α + 1) p
    have hS := generalizedLaguerre_succ_sub α p
    rw [derivative_generalizedLaguerre_succ, mul_neg, hX', hX, ← hS]
    simp only [map_add, map_natCast, map_one, Nat.cast_add, Nat.cast_one]
    ring

/-! ## The Laguerre polynomials of the four types -/

/-- `b = ½(a′ − a)`, the `z†z`-coefficient of the even type built on `z a`. -/
def kPoly (a : ℂ[X]) : ℂ[X] := C (1 / 2 : ℂ) * (derivative a - a)

/-- `(n + 1)b + X b′ − X b`, `b = kPoly a`: the odd type built on `β a + z†z b`. -/
def stepPoly (n : ℕ) (a : ℂ[X]) : ℂ[X] :=
  C ((n : ℂ) + 1) * kPoly a + X * derivative (kPoly a) - X * kPoly a

/-- `L_p^α` with complex coefficients. -/
def lagC (α : ℝ) (p : ℕ) : ℂ[X] := (generalizedLaguerre α p).map Complex.ofRealHom

/-- **`H̃_{2p} = 2ᵖ p! L_pⁿ`** [BDeSDeSS07, (2.2)], as a polynomial in `½|X|²`. -/
def hTildePoly (n p : ℕ) : ℂ[X] := C ((2 : ℂ) ^ p * p.factorial) * lagC n p

/-- **`K̃_{2p} = (−1)ᵖ 2^{p−2} p! L_p^{n+1}`** [BDeSDeSS07, §4], as a polynomial in `½|X|²`. -/
def kTildePoly (n p : ℕ) : ℂ[X] := C ((-1 : ℂ) ^ p * 2 ^ p * p.factorial / 4) * lagC ((n : ℝ) + 1) p

/-- `(−1)ᵖ(−½)H̃_{2p}`, the radial factor of `H_{2p+1}^{(1)} = z (−1)ᵖ(−½)H̃_{2p}`. -/
def oddPoly (n p : ℕ) : ℂ[X] := C ((-1 : ℂ) ^ p * (-1 / 2)) * hTildePoly n p

private theorem natDegree_lagC_le (α : ℝ) (p : ℕ) : (lagC α p).natDegree ≤ p :=
  natDegree_map_le.trans (by
    rw [generalizedLaguerre]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

theorem natDegree_hTildePoly_le (n p : ℕ) : (hTildePoly n p).natDegree ≤ p :=
  (natDegree_C_mul_le _ _).trans (natDegree_lagC_le _ _)

theorem natDegree_kTildePoly_le (n p : ℕ) : (kTildePoly n p).natDegree ≤ p :=
  (natDegree_C_mul_le _ _).trans (natDegree_lagC_le _ _)

theorem derivative_sub_lagC (α : ℝ) (p : ℕ) :
    derivative (lagC α p) - lagC α p = -lagC (α + 1) p := by
  rw [lagC, lagC, derivative_map, ← Polynomial.map_sub, derivative_sub_generalizedLaguerre,
    Polynomial.map_neg]

theorem lagC_ode (α : ℝ) (p : ℕ) :
    C ((α : ℂ) + 1) * lagC (α + 1) p + X * derivative (lagC (α + 1) p) - X * lagC (α + 1) p =
      C ((p : ℂ) + 1) * lagC α (p + 1) := by
  have h := congrArg (Polynomial.map Complex.ofRealHom) (generalizedLaguerre_add_one_ode α p)
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, ← derivative_map] at h
  simpa [lagC] using h

/-- `½((−1)ᵖ(−½)H̃_{2p})′ − ½(−1)ᵖ(−½)H̃_{2p} = K̃_{2p}`. -/
theorem kPoly_oddPoly (n p : ℕ) : kPoly (oddPoly n p) = kTildePoly n p := by
  have h := derivative_sub_lagC (n : ℝ) p
  rw [kPoly, oddPoly, hTildePoly, kTildePoly, ← mul_assoc, ← C_mul, derivative_C_mul, ← mul_sub, h,
    ← mul_assoc, ← C_mul, mul_neg, ← neg_mul, ← C_neg]
  congr 2
  ring

/-- `4((n + 1)K̃ + X K̃′ − X K̃) = (−1)^{p+1}(−½)H̃_{2p+2}`. -/
private theorem stepPoly_oddPoly (n p : ℕ) :
    C (4 : ℂ) * stepPoly n (oddPoly n p) = oddPoly n (p + 1) := by
  have h := lagC_ode (n : ℝ) p
  rw [stepPoly, kPoly_oddPoly, kTildePoly, derivative_C_mul]
  push_cast at h
  have e : ∀ k : ℂ, C (4 : ℂ) * (C ((n : ℂ) + 1) * (C k * lagC ((n : ℝ) + 1) p) +
      X * (C k * derivative (lagC ((n : ℝ) + 1) p)) - X * (C k * lagC ((n : ℝ) + 1) p)) =
      C (4 * k) * (C ((n : ℂ) + 1) * lagC ((n : ℝ) + 1) p + X * derivative (lagC ((n : ℝ) + 1) p) -
        X * lagC ((n : ℝ) + 1) p) := fun k => by rw [C_mul]; ring
  rw [e, h, oddPoly, hTildePoly]
  simp only [← mul_assoc, ← C_mul]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  ring

/-! ## The radial integrals of Lemma 4.1 -/

/-- **`H̃_{2p}` as a real polynomial in `u = ½r²`**: `2ᵖ p! L_pⁿ`. -/
def hTildeReal (n p : ℕ) : ℝ[X] := C ((2 : ℝ) ^ p * p.factorial) * generalizedLaguerre n p

/-- **`K̃_{2p}` as a real polynomial in `u = ½r²`**: `(−1)ᵖ 2^{p−2} p! L_p^{n+1}`. -/
def kTildeReal (n p : ℕ) : ℝ[X] :=
  C ((-1 : ℝ) ^ p * 2 ^ p * p.factorial / 4) * generalizedLaguerre ((n : ℝ) + 1) p

/-- **The substitution `u = ½r²`**: `∫₀^∞ e^{−r²/2} r^{2k+1} P(½r²) dr = 2ᵏ ∫₀^∞ e^{−u} uᵏ P(u) du`. -/
theorem integral_exp_mul_pow_mul_eval_half_sq (k : ℕ) (P : ℝ[X]) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 1) * P.eval (r ^ 2 / 2) =
      2 ^ k * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ k * P.eval u := by
  set g : ℝ → ℝ := fun y => Real.exp (-y / 2) * y ^ k * P.eval (y / 2) / 2
  have h1 := MeasureTheory.integral_comp_rpow_Ioi g (p := 2) two_ne_zero
  have e1 : ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 1) * P.eval (r ^ 2 / 2) =
      ∫ x in Set.Ioi (0 : ℝ), (|(2 : ℝ)| * x ^ ((2 : ℝ) - 1)) • g (x ^ (2 : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    simp only [g, smul_eq_mul, Real.rpow_two, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      abs_two]
    ring
  have h2 := MeasureTheory.integral_comp_mul_left_Ioi g 0 (b := 2) two_pos
  rw [mul_zero] at h2
  rw [e1, h1, ← smul_eq_mul (2 ^ k), ← MeasureTheory.integral_smul]
  have e2 : ∫ y in Set.Ioi (0 : ℝ), g y = (2 : ℝ) • ∫ x in Set.Ioi (0 : ℝ), g (2 * x) := by
    rw [h2, smul_smul]; norm_num
  rw [e2, ← MeasureTheory.integral_smul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  simp only [g, smul_eq_mul, mul_pow]
  field_simp

/-- **(4.9)** [BDeSDeSS07, Lemma 4.1]: `∫₀^∞ e^{−r²/2} r^{m+3} K̃_{2p}(½r²) K̃_{2q}(½r²) dr = 0`,
`p ≠ q`, `m = 2n`. -/
theorem integral_kTildeReal_mul (n : ℕ) {p q : ℕ} (hpq : p ≠ q) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * n + 3) *
      ((kTildeReal n p).eval (r ^ 2 / 2) * (kTildeReal n q).eval (r ^ 2 / 2)) = 0 := by
  have h := integral_exp_mul_pow_mul_eval_half_sq (n + 1) (kTildeReal n p * kTildeReal n q)
  simp only [eval_mul] at h
  rw [show 2 * n + 3 = 2 * (n + 1) + 1 by ring, h]
  have hL := integral_laguerre_mul_laguerre (α := (n : ℝ) + 1) (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) p q
  simp only [hpq, ↓reduceIte] at hL
  simp only [kTildeReal, eval_mul, eval_C] at hL ⊢
  have e : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (n + 1) *
      ((-1 : ℝ) ^ p * 2 ^ p * p.factorial / 4 * (generalizedLaguerre ((n : ℝ) + 1) p).eval u *
        ((-1 : ℝ) ^ q * 2 ^ q * q.factorial / 4 * (generalizedLaguerre ((n : ℝ) + 1) q).eval u)) =
      ((-1 : ℝ) ^ p * 2 ^ p * p.factorial / 4 * ((-1 : ℝ) ^ q * 2 ^ q * q.factorial / 4)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ ((n : ℝ) + 1) *
          (generalizedLaguerre ((n : ℝ) + 1) p).eval t * (generalizedLaguerre ((n : ℝ) + 1) q).eval t := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    ring
  rw [e, hL, mul_zero, mul_zero]

/-- **(4.10)** [BDeSDeSS07, Lemma 4.1]: `∫₀^∞ e^{−r²/2} r^{m+1} H̃_{2p}(½r²) H̃_{2q}(½r²) dr = 0`,
`p ≠ q`. -/
theorem integral_hTildeReal_mul (n : ℕ) {p q : ℕ} (hpq : p ≠ q) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * n + 1) *
      ((hTildeReal n p).eval (r ^ 2 / 2) * (hTildeReal n q).eval (r ^ 2 / 2)) = 0 := by
  have h := integral_exp_mul_pow_mul_eval_half_sq n (hTildeReal n p * hTildeReal n q)
  simp only [eval_mul] at h
  rw [h]
  have hL := integral_laguerre_mul_laguerre (α := (n : ℝ)) (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) p q
  simp only [hpq, ↓reduceIte] at hL
  simp only [hTildeReal, eval_mul, eval_C] at hL ⊢
  have e : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ n *
      ((2 : ℝ) ^ p * p.factorial * (generalizedLaguerre (n : ℝ) p).eval u *
        ((2 : ℝ) ^ q * q.factorial * (generalizedLaguerre (n : ℝ) q).eval u)) =
      ((2 : ℝ) ^ p * p.factorial * ((2 : ℝ) ^ q * q.factorial)) *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (n : ℝ) *
          (generalizedLaguerre (n : ℝ) p).eval t * (generalizedLaguerre (n : ℝ) q).eval t := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [Real.rpow_natCast]
    ring
  rw [e, hL, mul_zero, mul_zero]

/-! ## Radial vectors -/

/-- `W h = h W` gives `W a(h) = a(h) W`. -/
private theorem mul_aeval_of_commute {A : Type*} [Ring A] [Algebra ℂ A] {W h : A} (hW : W * h = h * W)
    (a : ℂ[X]) : W * aeval h a = aeval h a * W := by
  induction a using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | monomial k c ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mul_assoc, ih, mul_assoc, hW, ← mul_assoc]

/-- **The commutator rule**: if `T h = h T + W` with `W h = h W`, then
`T a(h) = a(h) T + W a′(h)`. -/
private theorem mul_aeval_of_comm {A : Type*} [Ring A] [Algebra ℂ A] {T h W : A} (hT : T * h = h * T + W)
    (hW : W * h = h * W) (a : ℂ[X]) : T * aeval h a = aeval h a * T + W * aeval h (derivative a) := by
  induction a using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]; abel
  | monomial k c ih =>
    have e : C c * X ^ (k + 1) = (C c * X ^ k) * X := by ring
    have hPW := (mul_aeval_of_commute hW (C c * X ^ k)).symm
    rw [e]
    generalize C c * X ^ k = q at ih hPW
    rw [map_mul, aeval_X, derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X,
      ← mul_assoc, ih, add_mul, mul_assoc, hT, mul_add, hPW]
    noncomm_ring

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

/-- `M = ½|z|²`. -/
def halfNormSq : Module.End ℂ M := (1 / 2 : ℂ) • S.hNormSq

/-- **The radial operator** `a(½|z|²)`. -/
def radOp (a : ℂ[X]) : Module.End ℂ M := aeval S.halfNormSq a

theorem radOp_add (a b : ℂ[X]) : S.radOp (a + b) = S.radOp a + S.radOp b := map_add _ a b

theorem radOp_sub (a b : ℂ[X]) : S.radOp (a - b) = S.radOp a - S.radOp b := map_sub _ a b

theorem radOp_C_mul (c : ℂ) (a : ℂ[X]) : S.radOp (C c * a) = c • S.radOp a := by
  simp [radOp, Algebra.smul_def]

theorem radOp_X_mul (a : ℂ[X]) : S.radOp (X * a) = S.halfNormSq * S.radOp a := by
  simp [radOp]

private theorem hNormSq_eq_two_smul : S.hNormSq = (2 : ℂ) • S.halfNormSq := by
  rw [halfNormSq, smul_smul]; norm_num

private theorem hDiracDagger_mul_radOp (a : ℂ[X]) :
    S.hDiracDagger * S.radOp a =
      S.radOp a * S.hDiracDagger + ((1 / 2 : ℂ) • S.hz) * S.radOp (derivative a) :=
  mul_aeval_of_comm (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.hDiracDagger_mul_hNormSq, smul_add])
    (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc, S.hz_mul_hNormSq]) a

private theorem hDirac_mul_radOp (a : ℂ[X]) :
    S.hDirac * S.radOp a =
      S.radOp a * S.hDirac + ((1 / 2 : ℂ) • S.hzDagger) * S.radOp (derivative a) :=
  mul_aeval_of_comm (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.hDirac_mul_hNormSq, smul_add])
    (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc, S.hzDagger_mul_hNormSq]) a

private theorem hEuler_mul_radOp (a : ℂ[X]) :
    S.hEuler * S.radOp a = S.radOp a * S.hEuler + S.radOp (X * derivative a) := by
  rw [radOp_X_mul]
  exact mul_aeval_of_comm (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.hEuler_mul_hNormSq, smul_add]) rfl a

private theorem hEulerDagger_mul_radOp (a : ℂ[X]) :
    S.hEulerDagger * S.radOp a = S.radOp a * S.hEulerDagger + S.radOp (X * derivative a) := by
  rw [radOp_X_mul]
  exact mul_aeval_of_comm (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.hEulerDagger_mul_hNormSq, smul_add]) rfl a

private theorem hz_mul_radOp (a : ℂ[X]) : S.hz * S.radOp a = S.radOp a * S.hz :=
  mul_aeval_of_commute (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.hz_mul_hNormSq]) a

private theorem hzDagger_mul_radOp (a : ℂ[X]) : S.hzDagger * S.radOp a = S.radOp a * S.hzDagger :=
  mul_aeval_of_commute (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.hzDagger_mul_hNormSq]) a

theorem spinEuler_mul_radOp (a : ℂ[X]) : S.spinEuler * S.radOp a = S.radOp a * S.spinEuler :=
  mul_aeval_of_commute (by simp only [halfNormSq, mul_smul_comm, smul_mul_assoc,
    S.spinEuler_commute_hNormSq]) a

/-! ## On a vacuum -/

section Vacuum

variable {S} {v : M} (hv : ∀ a, S.D a v = 0)
include hv

private theorem dz_vacuum (j : Fin n) : S.dz j v = 0 := by simp [dz, hv]

private theorem dzc_vacuum (j : Fin n) : S.dzc j v = 0 := by simp [dzc, hv]

private theorem hDirac_vacuum : S.hDirac v = 0 := by
  simp [hDirac, LinearMap.sum_apply, dz_vacuum hv]

private theorem hDiracDagger_vacuum : S.hDiracDagger v = 0 := by
  simp [hDiracDagger, LinearMap.sum_apply, dzc_vacuum hv]

private theorem hEuler_vacuum : S.hEuler v = 0 := by
  simp [hEuler, LinearMap.sum_apply, dz_vacuum hv]

private theorem hEulerDagger_vacuum : S.hEulerDagger v = 0 := by
  simp [hEulerDagger, LinearMap.sum_apply, dzc_vacuum hv]

/-- **`∂_z† a(M) v = ½ z a′(M) v`**. -/
theorem hDiracDagger_radOp (a : ℂ[X]) :
    S.hDiracDagger (S.radOp a v) = (1 / 2 : ℂ) • S.hz (S.radOp (derivative a) v) := by
  have := LinearMap.congr_fun (S.hDiracDagger_mul_radOp a) v
  simpa [hDiracDagger_vacuum hv] using this

/-- **`∂_z a(M) v = ½ z† a′(M) v`**. -/
theorem hDirac_radOp (a : ℂ[X]) :
    S.hDirac (S.radOp a v) = (1 / 2 : ℂ) • S.hzDagger (S.radOp (derivative a) v) := by
  have := LinearMap.congr_fun (S.hDirac_mul_radOp a) v
  simpa [hDirac_vacuum hv] using this

/-- **`E a(M) v = (X a′)(M) v`**. -/
theorem hEuler_radOp (a : ℂ[X]) : S.hEuler (S.radOp a v) = S.radOp (X * derivative a) v := by
  have := LinearMap.congr_fun (S.hEuler_mul_radOp a) v
  simpa [hEuler_vacuum hv] using this

/-- **`E† a(M) v = (X a′)(M) v`**. -/
theorem hEulerDagger_radOp (a : ℂ[X]) :
    S.hEulerDagger (S.radOp a v) = S.radOp (X * derivative a) v := by
  have := LinearMap.congr_fun (S.hEulerDagger_mul_radOp a) v
  simpa [hEulerDagger_vacuum hv] using this

omit hv in
theorem radOp_kPoly_apply (a : ℂ[X]) :
    S.radOp (kPoly a) v = (1 / 2 : ℂ) • (S.radOp (derivative a) v - S.radOp a v) := by
  rw [kPoly, radOp_C_mul, LinearMap.smul_apply]
  simp [radOp, map_sub]

omit hv in
theorem hNormSq_radOp (a : ℂ[X]) : S.hNormSq (S.radOp a v) = (2 : ℂ) • S.radOp (X * a) v := by
  rw [hNormSq_eq_two_smul, radOp_X_mul]; rfl

/-- **The even type out of type I**: `(∂_z − ½z†)(z a(M) v) = β a(M) v + z†z b(M) v`,
`b = ½(a′ − a)`. -/
theorem gaussShift_hDirac_hz_radOp (a : ℂ[X]) :
    S.gaussShift.hDirac (S.hz (S.radOp a v)) =
      S.spinEuler (S.radOp a v) + S.hzDagger (S.hz (S.radOp (kPoly a) v)) := by
  have e1 := LinearMap.congr_fun S.hz_mul_hDirac_add (S.radOp a v)
  have e2 := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (derivative a) v)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at e1 e2
  rw [hDirac_radOp hv, hEuler_radOp hv, map_smul] at e1
  rw [hNormSq_radOp] at e2
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, radOp_kPoly_apply,
    map_smul, map_smul, map_sub, map_sub]
  have e3 : S.hDirac (S.hz (S.radOp a v)) = S.spinEuler (S.radOp a v) +
      S.radOp (X * derivative a) v - (1 / 2 : ℂ) • S.hz (S.hzDagger (S.radOp (derivative a) v)) := by
    rw [← e1]; abel
  rw [e3]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • e2

/-- **The even type out of type II**: `(∂_z† − ½z)(z† a(M) v) = (n − β) a(M) v + z z† b(M) v`. -/
theorem gaussShift_hDiracDagger_hzDagger_radOp (a : ℂ[X]) :
    S.gaussShift.hDiracDagger (S.hzDagger (S.radOp a v)) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) +
        S.hz (S.hzDagger (S.radOp (kPoly a) v)) := by
  have e1 := LinearMap.congr_fun S.hzDagger_mul_hDiracDagger_add (S.radOp a v)
  have e2 := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (derivative a) v)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at e1 e2
  rw [hDiracDagger_radOp hv, hEulerDagger_radOp hv, map_smul] at e1
  rw [hNormSq_radOp] at e2
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, radOp_kPoly_apply,
    map_smul, map_smul, map_sub, map_sub]
  have e3 : S.hDiracDagger (S.hzDagger (S.radOp a v)) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) + S.radOp (X * derivative a) v -
        (1 / 2 : ℂ) • S.hzDagger (S.hz (S.radOp (derivative a) v)) := by
    rw [← e1]; abel
  rw [e3]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • e2

omit hv in
private theorem radOp_stepPoly_apply (a : ℂ[X]) :
    S.radOp (stepPoly n a) v = ((n : ℂ) + 1) • S.radOp (kPoly a) v +
      S.radOp (X * derivative (kPoly a)) v - S.radOp (X * kPoly a) v := by
  rw [stepPoly, radOp_sub, radOp_add, radOp_C_mul]
  rfl

/-- **The odd type out of type III**: `(∂_z† − ½z)(β a(M) v + z†z b(M) v) = z c(M) v`, `b = ½(a′ − a)`,
`c = (n + 1)b + X b′ − X b`. -/
theorem gaussShift_hDiracDagger_even_radOp (a : ℂ[X]) :
    S.gaussShift.hDiracDagger (S.spinEuler (S.radOp a v) + S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      S.hz (S.radOp (stepPoly n a) v) := by
  have hu := radOp_kPoly_apply (S := S) (v := v) a
  have h1 : S.hDiracDagger (S.spinEuler (S.radOp a v)) =
      (1 / 2 : ℂ) • S.hz (S.spinEuler (S.radOp (derivative a) v)) := by
    have := LinearMap.congr_fun S.spinEuler_mul_hDiracDagger (S.radOp a v)
    have h3 := LinearMap.congr_fun S.spinEuler_mul_hz (S.radOp (derivative a) v)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply] at this h3
    rw [hDiracDagger_radOp hv, map_smul, h3] at this
    linear_combination (norm := module) (-1 : ℂ) • this
  have h2 : S.hDiracDagger (S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.hz (S.radOp (kPoly a) v)) +
        S.hz (S.radOp (X * derivative (kPoly a)) v) := by
    have e := LinearMap.congr_fun S.hzDagger_mul_hDiracDagger_add (S.hz (S.radOp (kPoly a) v))
    have e5 := LinearMap.congr_fun S.hz_mul_hDiracDagger_add (S.radOp (kPoly a) v)
    have e8 := LinearMap.congr_fun S.hEulerDagger_mul_hz (S.radOp (kPoly a) v)
    have e7 := LinearMap.congr_fun S.hz_mul_hz (S.radOp (derivative (kPoly a)) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e5 e8 e7
    rw [hDiracDagger_radOp hv, map_smul, e7, smul_zero, zero_add] at e5
    rw [e5, map_zero, zero_add, e8, hEulerDagger_radOp hv] at e
    exact e
  have h4 : S.hz (S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      (2 : ℂ) • S.hz (S.radOp (X * kPoly a) v) := by
    have e := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.hz (S.radOp (kPoly a) v))
    have e7 := LinearMap.congr_fun S.hz_mul_hz (S.radOp (kPoly a) v)
    have e9 := LinearMap.congr_fun S.hz_mul_hNormSq (S.radOp (kPoly a) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e7 e9
    rw [e7, map_zero, add_zero, ← e9, hNormSq_radOp, map_smul] at e
    exact e
  have h5 := LinearMap.congr_fun S.spinEuler_mul_hz (S.radOp (kPoly a) v)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply] at h5
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_add, h1, h2,
    h4, radOp_stepPoly_apply, map_sub, map_add, map_smul, LinearMap.sub_apply, natCast_apply_eq_smul,
    h5, hu]
  simp only [map_smul, map_sub]
  module

/-- **The odd type out of type IV**: `(∂_z − ½z†)((n − β) a(M) v + z z† b(M) v) = z† c(M) v`. -/
private theorem gaussShift_hDirac_even_radOp (a : ℂ[X]) :
    S.gaussShift.hDirac (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) +
      S.hz (S.hzDagger (S.radOp (kPoly a) v))) = S.hzDagger (S.radOp (stepPoly n a) v) := by
  have hu := radOp_kPoly_apply (S := S) (v := v) a
  have h1 : S.hDirac (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v)) =
      (1 / 2 : ℂ) • S.hzDagger (((n : Module.End ℂ M) - S.spinEuler) (S.radOp (derivative a) v)) := by
    have := LinearMap.congr_fun S.spinEuler_mul_hDirac (S.radOp a v)
    have h3 := LinearMap.congr_fun S.spinEuler_mul_hzDagger (S.radOp (derivative a) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply] at this h3
    rw [hDirac_radOp hv, map_smul, h3] at this
    simp only [LinearMap.sub_apply, map_sub, natCast_apply_eq_smul, map_nsmul, hDirac_radOp hv]
    linear_combination (norm := module) (1 : ℂ) • this
  have h2 : S.hDirac (S.hz (S.hzDagger (S.radOp (kPoly a) v))) =
      S.spinEuler (S.hzDagger (S.radOp (kPoly a) v)) +
        S.hzDagger (S.radOp (X * derivative (kPoly a)) v) := by
    have e := LinearMap.congr_fun S.hz_mul_hDirac_add (S.hzDagger (S.radOp (kPoly a) v))
    have e5 := LinearMap.congr_fun S.hzDagger_mul_hDirac_add (S.radOp (kPoly a) v)
    have e8 := LinearMap.congr_fun S.hEuler_mul_hzDagger (S.radOp (kPoly a) v)
    have e7 := LinearMap.congr_fun S.hzDagger_mul_hzDagger (S.radOp (derivative (kPoly a)) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e5 e8 e7
    rw [hDirac_radOp hv, map_smul, e7, smul_zero, zero_add] at e5
    rw [e5, map_zero, zero_add, e8, hEuler_radOp hv] at e
    exact e
  have h4 : S.hzDagger (S.hz (S.hzDagger (S.radOp (kPoly a) v))) =
      (2 : ℂ) • S.hzDagger (S.radOp (X * kPoly a) v) := by
    have e := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.hzDagger (S.radOp (kPoly a) v))
    have e7 := LinearMap.congr_fun S.hzDagger_mul_hzDagger (S.radOp (kPoly a) v)
    have e9 := LinearMap.congr_fun S.hzDagger_mul_hNormSq (S.radOp (kPoly a) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e7 e9
    rw [e7, map_zero, zero_add, ← e9, hNormSq_radOp, map_smul] at e
    exact e
  have h5 := LinearMap.congr_fun S.spinEuler_mul_hzDagger (S.radOp (kPoly a) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h5
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_add, h1, h2,
    h4, radOp_stepPoly_apply, map_sub, map_add, map_smul, h5, hu]
  simp only [LinearMap.sub_apply, map_sub, natCast_apply_eq_smul, map_nsmul, map_smul]
  module

omit hv in
theorem radOp_C (c : ℂ) : S.radOp (C c) v = c • v := by
  simp [radOp, Algebra.algebraMap_eq_smul_one]

omit hv in
theorem radOp_oddPoly_apply (p : ℕ) :
    S.radOp (oddPoly n p) v = ((-1 : ℂ) ^ p * (-1 / 2)) • S.radOp (hTildePoly n p) v := by
  rw [oddPoly, radOp_C_mul]; rfl

/-- **(4.4)–(4.6)** [BDeSDeSS07, §4]: the four types on a vacuum in closed form,
`(∂_z† − ½z)Δ'ᵖ v = z (−1)ᵖ(−½)H̃_{2p}(M) v`, `(∂_z − ½z†)Δ'ᵖ v = z† (−1)ᵖ(−½)H̃_{2p}(M) v`,
`(∂_z − ½z†)(∂_z† − ½z)Δ'ᵖ v = z†z K̃_{2p}(M) v + (−1)^{p+1}½ β H̃_{2p}(M) v`,
`(∂_z† − ½z)(∂_z − ½z†)Δ'ᵖ v = z z† K̃_{2p}(M) v + (−1)^{p+1}½ (n − β) H̃_{2p}(M) v`,
`M = ½|z|²`, `Δ'` the Laplacian of the Gaussian shift. -/
theorem hcHermite_laguerre (p : ℕ) :
    (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      ((-1 : ℂ) ^ p * (-1 / 2)) • S.hz (S.radOp (hTildePoly n p) v) ∧
    (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      ((-1 : ℂ) ^ p * (-1 / 2)) • S.hzDagger (S.radOp (hTildePoly n p) v) ∧
    (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      S.hzDagger (S.hz (S.radOp (kTildePoly n p) v)) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • S.spinEuler (S.radOp (hTildePoly n p) v) ∧
    (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      S.hz (S.hzDagger (S.radOp (kTildePoly n p) v)) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) •
          ((n : Module.End ℂ M) - S.spinEuler) (S.radOp (hTildePoly n p) v) := by
  have odd : ∀ p, (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      S.hz (S.radOp (oddPoly n p) v) ∧ (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      S.hzDagger (S.radOp (oddPoly n p) v) := by
    intro p
    induction p with
    | zero =>
      have e : oddPoly n 0 = C (-1 / 2 : ℂ) := by simp [oddPoly, hTildePoly, lagC]
      simp only [pow_zero, mul_one, e, radOp_C, map_smul, gaussShift_hDiracDagger,
        gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, hDiracDagger_vacuum hv,
        hDirac_vacuum hv, zero_sub]
      exact ⟨by module, by module⟩
    | succ p ih =>
      have h1 := LinearMap.congr_fun (S.gaussShift.hDiracDagger_mul_laplacian_pow_succ' p) v
      have h2 := LinearMap.congr_fun (S.gaussShift.hDirac_mul_laplacian_pow_succ' p) v
      simp only [LinearMap.smul_apply, mul_apply_eq_comp] at h1 h2
      simp only [mul_apply_eq_comp] at ih
      rw [ih.1, gaussShift_hDirac_hz_radOp hv, gaussShift_hDiracDagger_even_radOp hv] at h1
      rw [ih.2, gaussShift_hDiracDagger_hzDagger_radOp hv, gaussShift_hDirac_even_radOp hv] at h2
      simp only [mul_apply_eq_comp]
      rw [h1, h2, ← stepPoly_oddPoly, radOp_C_mul, LinearMap.smul_apply]
      simp only [map_smul, and_self]
  obtain ⟨o1, o2⟩ := odd p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [o1, radOp_oddPoly_apply, map_smul]
  · rw [o2, radOp_oddPoly_apply, map_smul]
  · simp only [mul_assoc, mul_apply_eq_comp] at o1 ⊢
    rw [o1, gaussShift_hDirac_hz_radOp hv, kPoly_oddPoly, radOp_oddPoly_apply, map_smul,
      add_comm]
    congr 2
    ring
  · simp only [mul_assoc, mul_apply_eq_comp] at o2 ⊢
    rw [o2, gaussShift_hDiracDagger_hzDagger_radOp hv, kPoly_oddPoly, radOp_oddPoly_apply, map_smul,
      add_comm]
    congr 2
    ring

/-- **`∂_z† H_{2p+1}^{(1)} = 0`**: `∂_z†(z a(M) v) = −z ∂_z† a(M) v = −½ z z a′(M) v = 0`. -/
theorem hDiracDagger_hz_radOp (a : ℂ[X]) : S.hDiracDagger (S.hz (S.radOp a v)) = 0 := by
  have e := LinearMap.congr_fun S.hz_mul_hDiracDagger_add (S.radOp a v)
  have e2 := LinearMap.congr_fun S.hz_mul_hz (S.radOp (derivative a) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e2
  rw [hDiracDagger_radOp hv, map_smul, e2, smul_zero, zero_add] at e
  exact e

/-- **`∂_z H_{2p+1}^{(2)} = 0`**. -/
theorem hDirac_hzDagger_radOp (a : ℂ[X]) : S.hDirac (S.hzDagger (S.radOp a v)) = 0 := by
  have e := LinearMap.congr_fun S.hzDagger_mul_hDirac_add (S.radOp a v)
  have e2 := LinearMap.congr_fun S.hzDagger_mul_hzDagger (S.radOp (derivative a) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e2
  rw [hDirac_radOp hv, map_smul, e2, smul_zero, zero_add] at e
  exact e

/-- **`∂_z†∂_z H_2^{(3)} = −¼(n − β)β v`**, with `H_2^{(3)} = (∂_z − ½z†)(∂_z† − ½z)v`. -/
theorem hDiracDagger_hDirac_even_zero :
    S.hDiracDagger (S.hDirac ((S.gaussShift.hDirac * S.gaussShift.hDiracDagger) v)) =
      (-(1 / 4) : ℂ) • ((n : Module.End ℂ M) - S.spinEuler) (S.spinEuler v) := by
  have hv1 : S.radOp (C 1) v = v := by rw [radOp_C, one_smul]
  have h0 : S.gaussShift.hDiracDagger v = (-(1 / 2) : ℂ) • S.hz (S.radOp (C 1) v) := by
    rw [hv1, gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply,
      hDiracDagger_vacuum hv, zero_sub, neg_smul]
  have hk : kPoly (C (1 : ℂ)) = C (-(1 / 2) : ℂ) := by
    rw [kPoly, derivative_C, zero_sub, mul_neg, ← C_mul, ← C_neg]; norm_num
  have hE : (S.gaussShift.hDirac * S.gaussShift.hDiracDagger) v =
      (-(1 / 2) : ℂ) • (S.spinEuler v + (-(1 / 2) : ℂ) • S.hzDagger (S.hz v)) := by
    rw [mul_apply_eq_comp, h0, map_smul, gaussShift_hDirac_hz_radOp hv, hk]
    simp only [radOp_C, one_smul, map_smul]
  have b1 := LinearMap.congr_fun S.spinEuler_mul_hDirac v
  have b2 := LinearMap.congr_fun S.hzDagger_mul_hDirac_add (S.hz v)
  have b3 := LinearMap.congr_fun S.hz_mul_hDirac_add v
  have b4 := LinearMap.congr_fun S.hzDagger_mul_hDiracDagger_add (S.spinEuler v)
  have b5 := LinearMap.congr_fun S.spinEuler_mul_hDiracDagger v
  have b6 := LinearMap.congr_fun (S.spinEuler_commute S.commG_hEulerDagger) v
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply, hDirac_vacuum hv,
    hDiracDagger_vacuum hv, hEuler_vacuum hv, hEulerDagger_vacuum hv, map_zero, zero_add,
    add_zero] at b1 b2 b3 b4 b5 b6
  rw [LinearMap.sub_apply, mul_apply_eq_comp, hDiracDagger_vacuum hv, sub_zero] at b5
  have c2 : S.hDirac (S.hzDagger (S.hz v)) = -S.hzDagger (S.spinEuler v) := by
    rw [← b3]; exact eq_neg_of_add_eq_zero_right b2
  rw [← b5, map_zero, zero_add, ← b6, add_zero] at b4
  rw [hE]
  simp only [map_smul, map_add, ← b1, c2, map_neg, b4, zero_add, smul_neg, smul_smul]
  norm_num

end Vacuum
end DiracWeylSystem

end ClassicalAnalysis
