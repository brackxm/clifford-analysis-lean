/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteLaguerre
public import ClassicalAnalysis.Sphere.Polar

/-!
# The radial integrals of the orthogonality of the generalized Hermitean Clifford–Hermite polynomials

[BDeSDeSES08, §4]: with `N = n + k + ℓ`, `H̃_{2p,k+ℓ}(r) = 2ᵖ p! L_p^N(½r²)` (`hTildeReal N p`),
`K_{2p,k+ℓ}(r) = (−1)ᵖ 2^{p−2} p! L_p^{N+1}(½r²)` (`kTildeReal N p`) and the radial generalized
Clifford–Hermite polynomial `H_{2q,k+ℓ}(X) = 2^q q! L_q^{N−1}(½|X|²)` of `ℝ^{2n}` (`gchpReal N q`):

* `integral_exp_mul_pow_mul_eval_mul_generalizedLaguerre_eq_zero` — `∫₀^∞ e^{−r²/2} r^{2N+1} f(½r²)
  L_q^N(½r²) dr = 0` for every real polynomial `f` of degree `< q`;
* `integral_kTildeReal_mul_hTildeReal` — the radial form of Corollary 4.4,
  `∫₀^∞ e^{−r²/2} r^{2N+1} K_{2p}H̃_{2q} dr = 0` for `p < q`, and `integral_norm_kTildeReal_mul_hTildeReal`, the
  integral over `ℝ^{2n}` with the weight `r^{2k+2ℓ+2}` as printed;
* `integral_hTildeReal_mul_gchpReal`, `integral_X_kTildeReal_mul_gchpReal` — the radial forms of Lemma 4.3:
  `H̃_{2p}` (`p ≤ q`) and `r²K_{2p}` (`p < q`) against `H_{2q+2}` with the weight `r^{2N−1}`;
* `gchpReal_succ_eq` — the radial form of (5), `(−1)^{q+1}¼H_{2q+2} = r²K_{2q} + (−1)^{q+1}½ N H̃_{2q}`;
* `integral_hTildeReal_mul_kTildeReal_eq` — **(17)**, `∫ e^{−r²/2} r^{2N+1}H̃_{2p}K_{2q} dr =
  (−1)^q ½ N ∫ e^{−r²/2} r^{2N−1}H̃_{2p}H̃_{2q} dr` for `p ≤ q`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial Set

namespace ClassicalAnalysis

/-- **The radial generalized Clifford–Hermite polynomial** `H_{2q}(X) = 2^q q! L_q^{N−1}` of `ℝ^{2n}`, `N = n + κ`, as a
real polynomial in `u = ½|X|²`. -/
def gchpReal (N q : ℕ) : ℝ[X] := C ((2 : ℝ) ^ q * q.factorial) * generalizedLaguerre ((N : ℝ) - 1) q

private theorem natDegree_generalizedLaguerre_le (α : ℝ) (p : ℕ) : (generalizedLaguerre α p).natDegree ≤ p := by
  rw [generalizedLaguerre]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

private theorem natDegree_hTildeReal_le (N p : ℕ) : (hTildeReal N p).natDegree ≤ p :=
  (natDegree_C_mul_le _ _).trans (natDegree_generalizedLaguerre_le _ _)

private theorem natDegree_kTildeReal_le (N p : ℕ) : (kTildeReal N p).natDegree ≤ p :=
  (natDegree_C_mul_le _ _).trans (natDegree_generalizedLaguerre_le _ _)

private theorem integrableOn_exp_mul_pow_mul_eval (k : ℕ) (P : ℝ[X]) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ k * P.eval u) (Ioi 0) := by
  refine (integrableOn_rpow_mul_exp_neg_mul_eval (α := (k : ℝ))
    (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith) P).congr_fun (fun u _ => ?_) measurableSet_Ioi
  simp only [Real.rpow_natCast]; ring

/-- `∫₀^∞ e^{−u} uᵏ f(u) L_q^k(u) du = 0` for `deg f < q`. -/
private theorem integral_exp_mul_pow_mul_eval_mul_laguerre_eq_zero (k : ℕ) {f : ℝ[X]} {q : ℕ}
    (hf : f.natDegree < q) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ k * (f * generalizedLaguerre k q).eval u = 0 := by
  have hα : (-1 : ℝ) < k := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hf' : f = ∑ i ∈ Finset.range q, C (f.coeff i) * X ^ i := by
    conv_lhs => rw [f.as_sum_range' q hf]
    simp only [C_mul_X_pow_eq_monomial]
  have hev : ∀ u : ℝ, Real.exp (-u) * u ^ k * (f * generalizedLaguerre k q).eval u =
      ∑ i ∈ Finset.range q, f.coeff i * (u ^ (k : ℝ) * Real.exp (-u) *
        (X ^ i * generalizedLaguerre k q).eval u) := by
    intro u
    conv_lhs => rw [hf']
    rw [Finset.sum_mul, eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [eval_mul, eval_C, eval_pow, eval_X, Real.rpow_natCast]
    ring
  simp_rw [hev]
  rw [integral_finsetSum _ fun i _ => (integrableOn_rpow_mul_exp_neg_mul_eval hα _).const_mul _]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [integral_const_mul, integral_pow_mul_generalizedLaguerre hα q i hi'.le, ite_eq_right hi'.ne, mul_zero]

/-- **Orthogonality to `L_q^N` in the radial variable**: `∫₀^∞ e^{−r²/2} r^{2N+1} f(½r²) L_q^N(½r²) dr = 0` for every
real polynomial `f` of degree `< q`. -/
theorem integral_exp_mul_pow_mul_eval_mul_generalizedLaguerre_eq_zero (N : ℕ) {f : ℝ[X]} {q : ℕ}
    (hf : f.natDegree < q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * N + 1) *
      (f.eval (r ^ 2 / 2) * (generalizedLaguerre N q).eval (r ^ 2 / 2)) = 0 := by
  have h := integral_exp_mul_pow_mul_eval_half_sq N (f * generalizedLaguerre N q)
  simp only [eval_mul] at h
  rw [h]
  have h0 := integral_exp_mul_pow_mul_eval_mul_laguerre_eq_zero N hf
  simp only [eval_mul] at h0
  rw [h0, mul_zero]

/-- `∫ e^{−r²/2} r^{2N+1} f(½r²) (c L_q^N)(½r²) dr = 0` for `deg f < q`. -/
private theorem integral_eq_zero_of_natDegree_lt (N : ℕ) {f : ℝ[X]} {q : ℕ} (hf : f.natDegree < q) (c : ℝ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * N + 1) *
      (f.eval (r ^ 2 / 2) * (C c * generalizedLaguerre N q).eval (r ^ 2 / 2)) = 0 := by
  have h := integral_exp_mul_pow_mul_eval_mul_generalizedLaguerre_eq_zero N
    (f := C c * f) ((natDegree_C_mul_le c f).trans_lt hf)
  simp only [eval_mul, eval_C] at h ⊢
  refine (setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_).trans h
  ring

/-- **Corollary 4.4** [BDeSDeSES08, §4.2], radial form: `∫₀^∞ e^{−r²/2} r^{2N+1} K_{2p}(r) H̃_{2q}(r) dr = 0` for
`p < q`, `N = n + k + ℓ`. -/
theorem integral_kTildeReal_mul_hTildeReal (N : ℕ) {p q : ℕ} (h : p < q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * N + 1) *
      ((kTildeReal N p).eval (r ^ 2 / 2) * (hTildeReal N q).eval (r ^ 2 / 2)) = 0 :=
  integral_eq_zero_of_natDegree_lt N ((natDegree_kTildeReal_le N p).trans_lt h) _

/-- **Corollary 4.4** [BDeSDeSES08, §4.2], p. 9, as printed: `∫_{ℝ^{2n}} e^{−r²/2} r^{2k+2ℓ+2} K_{2p,k+ℓ}(r)
H̃_{2q,k+ℓ}(r) dV = 0` for `p < q`, `n ≥ 1`. -/
theorem integral_norm_kTildeReal_mul_hTildeReal {n : ℕ} (hn : 0 < n) (k ℓ : ℕ) {p q : ℕ} (h : p < q) :
    ∫ x : EuclideanSpace ℝ (Fin (n + n)), Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (2 * k + 2 * ℓ + 2) *
      ((kTildeReal (n + k + ℓ) p).eval (‖x‖ ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (‖x‖ ^ 2 / 2)) = 0 := by
  set g : ℝ → ℝ := fun r => Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 2 * ℓ + 2) *
    ((kTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2))
  have h1 : ∫ x : EuclideanSpace ℝ (Fin (n + n)), Real.exp (-‖x‖ ^ 2 / 2) * ‖x‖ ^ (2 * k + 2 * ℓ + 2) *
      ((kTildeReal (n + k + ℓ) p).eval (‖x‖ ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (‖x‖ ^ 2 / 2)) =
      ∫ y : EuclideanSpace ℝ (Fin (n + n)), g (euclideanNorm (euclideanSpaceEquiv (n + n) y)) := by
    simp only [g, euclideanNorm_euclideanSpaceEquiv]
  rw [h1, integral_euclideanSpaceEquiv (fun x => g (euclideanNorm x)), integral_radial (by omega) g]
  have h2 : ∫ r in Ioi (0 : ℝ), r ^ (n + n - 1) • g r = ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
      r ^ (2 * (n + k + ℓ) + 1) * ((kTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) *
        (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [g, smul_eq_mul]
    rw [show 2 * (n + k + ℓ) + 1 = (n + n - 1) + (2 * k + 2 * ℓ + 2) by omega, pow_add]
    ring
  rw [h2, integral_kTildeReal_mul_hTildeReal _ h, smul_zero]

/-- **Lemma 4.3 (i)** [BDeSDeSES08, §4.2], radial form: `∫₀^∞ e^{−r²/2} r^{2N−1} H̃_{2p}(r) H_{2q+2}(r) dr = 0` for
`p ≤ q`, written with `N = M + 1`. -/
theorem integral_hTildeReal_mul_gchpReal (M : ℕ) {p q : ℕ} (h : p ≤ q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
      ((hTildeReal (M + 1) p).eval (r ^ 2 / 2) * (gchpReal (M + 1) (q + 1)).eval (r ^ 2 / 2)) = 0 := by
  have e : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℕ) := by push_cast; ring
  rw [gchpReal, e]
  exact integral_eq_zero_of_natDegree_lt M ((natDegree_hTildeReal_le _ p).trans_lt (by omega)) _

/-- **Lemma 4.3 (ii)** [BDeSDeSES08, §4.2], radial form: `∫₀^∞ e^{−r²/2} r^{2N−1} r²K_{2p}(r) H_{2q+2}(r) dr = 0` for
`p < q`, `r²K_{2p} = (2XK_{2p})(½r²)`. -/
theorem integral_X_kTildeReal_mul_gchpReal (M : ℕ) {p q : ℕ} (h : p < q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
      ((C 2 * X * kTildeReal (M + 1) p).eval (r ^ 2 / 2) * (gchpReal (M + 1) (q + 1)).eval (r ^ 2 / 2)) = 0 := by
  have e : ((M + 1 : ℕ) : ℝ) - 1 = (M : ℕ) := by push_cast; ring
  rw [gchpReal, e]
  refine integral_eq_zero_of_natDegree_lt M (lt_of_le_of_lt (natDegree_mul_le.trans ?_) (by omega : p + 1 < q + 1)) _
  have h1 : (C (2 : ℝ) * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 := natDegree_kTildeReal_le (M + 1) p
  omega

/-- `N L_q^N − X L_q^{N+1} = (q + 1) L_{q+1}^{N−1}`. -/
private theorem generalizedLaguerre_mul_sub_X_mul (N : ℕ) (q : ℕ) :
    C (N : ℝ) * generalizedLaguerre N q - X * generalizedLaguerre ((N : ℝ) + 1) q =
      C ((q : ℝ) + 1) * generalizedLaguerre ((N : ℝ) - 1) (q + 1) := by
  have h1 := X_mul_generalizedLaguerre_add_one (N : ℝ) q
  have h2 := generalizedLaguerre_succ_sub ((N : ℝ) - 1) q
  rw [sub_add_cancel] at h2
  rw [h1, ← h2]
  simp only [C_add, C_1]
  ring

/-- **(5)** [BDeSDeSES08, §4.2], radial form: `(−1)^{q+1}¼ H_{2q+2,k+ℓ} = r²K_{2q,k+ℓ} + (−1)^{q+1}½ N H̃_{2q,k+ℓ}`,
`r² = 2u`. -/
theorem gchpReal_succ_eq (N q : ℕ) :
    C ((-1 : ℝ) ^ (q + 1) / 4) * gchpReal N (q + 1) =
      C 2 * X * kTildeReal N q + C ((-1 : ℝ) ^ (q + 1) / 2 * N) * hTildeReal N q := by
  have h := generalizedLaguerre_mul_sub_X_mul N q
  rw [gchpReal, kTildeReal, hTildeReal, ← mul_assoc, ← C_mul]
  rw [show (generalizedLaguerre ((N : ℝ) - 1) (q + 1)) =
    C ((q : ℝ) + 1)⁻¹ * (C (N : ℝ) * generalizedLaguerre N q - X * generalizedLaguerre ((N : ℝ) + 1) q) by
      rw [h, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (by positivity), C_1, one_mul]]
  simp only [Nat.factorial_succ, pow_succ]
  have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
  apply Polynomial.funext
  intro u
  simp only [eval_mul, eval_C, eval_sub, eval_X, Nat.cast_mul, Nat.cast_add, Nat.cast_one, eval_add]
  field_simp
  ring

/-- **(17)** [BDeSDeSES08, §4.2], p. 18: `∫₀^∞ e^{−r²/2} r^{2N+1} H̃_{2p} K_{2q} dr = (−1)^q ½ N ∫₀^∞ e^{−r²/2} r^{2N−1}
H̃_{2p} H̃_{2q} dr` for `p ≤ q`, written with `N = M + 1`. -/
theorem integral_hTildeReal_mul_kTildeReal_eq (M : ℕ) {p q : ℕ} (h : p ≤ q) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 3) *
        ((hTildeReal (M + 1) p).eval (r ^ 2 / 2) * (kTildeReal (M + 1) q).eval (r ^ 2 / 2)) =
      (-1) ^ q / 2 * (M + 1 : ℕ) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
        ((hTildeReal (M + 1) p).eval (r ^ 2 / 2) * (hTildeReal (M + 1) q).eval (r ^ 2 / 2)) := by
  set H := hTildeReal (M + 1) p
  set K := kTildeReal (M + 1) q
  set H' := hTildeReal (M + 1) q
  have h0 := integral_hTildeReal_mul_gchpReal M h
  have hI := integral_exp_mul_pow_mul_eval_half_sq M (H * (C ((-1 : ℝ) ^ (q + 1) / 4) * gchpReal (M + 1) (q + 1)))
  have hI' : ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
      (H * (C ((-1 : ℝ) ^ (q + 1) / 4) * gchpReal (M + 1) (q + 1))).eval (r ^ 2 / 2) = 0 := by
    have e : ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
        (H * (C ((-1 : ℝ) ^ (q + 1) / 4) * gchpReal (M + 1) (q + 1))).eval (r ^ 2 / 2) =
        ∫ r in Ioi (0 : ℝ), (-1 : ℝ) ^ (q + 1) / 4 * (Real.exp (-r ^ 2 / 2) * r ^ (2 * M + 1) *
          ((hTildeReal (M + 1) p).eval (r ^ 2 / 2) * (gchpReal (M + 1) (q + 1)).eval (r ^ 2 / 2))) :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ => by simp only [H, eval_mul, eval_C]; ring
    rw [e, integral_const_mul, h0, mul_zero]
  rw [hI', gchpReal_succ_eq] at hI
  have hsplit : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ M *
      (H * (C 2 * X * K + C ((-1 : ℝ) ^ (q + 1) / 2 * (M + 1 : ℕ)) * H')).eval u =
      2 * (∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (M + 1) * (H * K).eval u) +
        (-1 : ℝ) ^ (q + 1) / 2 * (M + 1 : ℕ) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ M * (H * H').eval u := by
    have hA := (integrableOn_exp_mul_pow_mul_eval (M + 1) (H * K)).const_mul 2
    have hB := (integrableOn_exp_mul_pow_mul_eval M (H * H')).const_mul ((-1 : ℝ) ^ (q + 1) / 2 * (M + 1 : ℕ))
    have e := integral_add hA hB
    rw [integral_const_mul, integral_const_mul] at e
    rw [← e]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [eval_mul, eval_add, eval_C, eval_X, pow_succ]
    ring
  rw [hsplit] at hI
  have hL := integral_exp_mul_pow_mul_eval_half_sq (M + 1) (H * K)
  have hR := integral_exp_mul_pow_mul_eval_half_sq M (H * H')
  simp only [eval_mul] at hL hR
  rw [show 2 * M + 3 = 2 * (M + 1) + 1 by ring, hL, hR]
  simp only [eval_mul] at hI
  rw [pow_succ]
  linear_combination -hI

/-! ## The vector variables in the Hermitean variables: (6), (7), (8), (11) -/

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **(6), (7)** [BDeSDeSES08, §4.2]: `z = ½(X + iX|)`, `z† = −½(X − iX|)`, `X| = J[X]`; on the unit sphere `Ξ = z`,
`Ξ† = z†`. -/
theorem hz_eq_pos_twistedPos :
    S.hz = (1 / 2 : ℂ) • (S.pos + Complex.I • S.twistedPos) ∧
      S.hzDagger = (-1 / 2 : ℂ) • (S.pos - Complex.I • S.twistedPos) := by
  rw [S.pos_eq, S.twistedPos_eq, smul_smul]
  have h : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  rw [h, one_smul]
  constructor <;> module

/-- **(8)** [BDeSDeSES08, §4.2]: `z†z = −¼(X − iX|)(X + iX|) = ½|z|² − (i/4)X X| + (i/4)X| X`. -/
theorem hzDagger_mul_hz_eq :
    S.hzDagger * S.hz = (-1 / 4 : ℂ) • ((S.pos - Complex.I • S.twistedPos) * (S.pos + Complex.I • S.twistedPos)) ∧
      S.hzDagger * S.hz = (1 / 2 : ℂ) • S.hNormSq - (Complex.I / 4) • (S.pos * S.twistedPos) +
        (Complex.I / 4) • (S.twistedPos * S.pos) := by
  have h : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have e1 : S.pos - Complex.I • S.twistedPos = (-2 : ℂ) • S.hzDagger := by
    rw [S.pos_eq, S.twistedPos_eq, smul_smul, h, one_smul]; module
  have e2 : S.pos + Complex.I • S.twistedPos = (2 : ℂ) • S.hz := by
    rw [S.pos_eq, S.twistedPos_eq, smul_smul, h, one_smul]; module
  refine ⟨?_, ?_⟩
  · rw [e1, e2, smul_mul_smul_comm, smul_smul]; norm_num
  · rw [S.pos_eq, S.twistedPos_eq, ← S.hz_mul_hzDagger_add, mul_smul_comm, smul_mul_assoc, smul_smul, smul_smul]
    have hz2 := S.hz_mul_hz
    have hzd2 := S.hzDagger_mul_hzDagger
    simp only [sub_mul, mul_sub, add_mul, mul_add, hz2, hzd2]
    have : Complex.I / 4 * -Complex.I = 1 / 4 := by
      rw [div_mul_eq_mul_div, h]
    rw [this]
    module

/-- **The anticommutator of (11)** [BDeSDeSES08, §4.2]: `{∂_X, J[X]} = {2(∂_z† − ∂_z), −i(z + z†)} =
−2i(n − 2β + E_{z†} − E_z)`. -/
theorem dirac_mul_twistedPos_add :
    S.dirac * S.twistedPos + S.twistedPos * S.dirac =
      (-2 * Complex.I) • ((n : R) - S.spinEuler - S.spinEuler + S.hEulerDagger - S.hEuler) := by
  have key : (S.hDiracDagger - S.hDirac) * (S.hz + S.hzDagger) + (S.hz + S.hzDagger) * (S.hDiracDagger - S.hDirac) =
      (S.hz * S.hDiracDagger + S.hDiracDagger * S.hz) + (S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger) -
        (S.hz * S.hDirac + S.hDirac * S.hz) - (S.hzDagger * S.hDirac + S.hDirac * S.hzDagger) := by noncomm_ring
  rw [S.dirac_eq, S.twistedPos_eq, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (-Complex.I), ← smul_add, key,
    S.hz_mul_hDiracDagger_add, S.hzDagger_mul_hDiracDagger_add, S.hz_mul_hDirac_add, S.hzDagger_mul_hDirac_add]
  rw [show (2 : ℂ) * -Complex.I = -2 * Complex.I by ring]
  congr 1
  abel

end DiracWeylSystem

end ClassicalAnalysis
