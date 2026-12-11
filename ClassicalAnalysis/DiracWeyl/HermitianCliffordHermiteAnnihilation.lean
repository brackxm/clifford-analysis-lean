/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteLaguerre

/-!
# The annihilation relations of the Hermitean Clifford–Hermite polynomials

[BDeSDeSS07, §5]: in a Dirac–Weyl system acting on a module `M`, on a vacuum `v`, the unshifted
Hermitean Dirac operators `∂_z`, `∂_z†` lower the four types of `h`-Clifford–Hermite vectors
`H_{2p+1}^{(1)} = (∂_z† − ½z)Δ'ᵖ v`, `H_{2p+1}^{(2)} = (∂_z − ½z†)Δ'ᵖ v`,
`H_{2p+2}^{(3)} = (∂_z − ½z†)(∂_z† − ½z)Δ'ᵖ v`, `H_{2p+2}^{(4)} = (∂_z† − ½z)(∂_z − ½z†)Δ'ᵖ v`
(`Δ'` the Laplacian of the Gaussian shift) into the types of one degree less built on the vacua
`v` and `βv` (`βv` is again a vacuum, `vacuum_spinEuler`):

* `oddPoly_succ`, `derivative_oddPoly_succ`, `kTildePoly_ode` — the Laguerre identities behind
  them: `a_{p+1} = −2(p + 1 + n)a_p − 4X K̃_{2p}`, `a′_{p+1} = −4(p + 1)K̃_{2p}` and
  `(n + 1)K̃_{2p} + X K̃′_{2p} = −½(n + p + 1)a_p` for `a_p = (−1)ᵖ(−½)H̃_{2p}`;
* `hDirac_hz_radOp`, `hDiracDagger_hzDagger_radOp`, `hDirac_even_radOp`, … — `∂_z`, `∂_z†` on the
  closed forms `z a(M) v`, `β a(M) v + z†z b(M) v`, … of (4.4)–(4.6), `M = ½|z|²`;
* `hDirac_odd₁_succ`, `hDiracDagger_odd₂_succ`, `hDirac_even₁`, `hDiracDagger_even₁`,
  `hDirac_even₂`, `hDiracDagger_even₂` — the six non-trivial relations, e.g.
  `∂_z H_{2p+3}^{(1)}[v] = −2H_{2p+2}^{(3)}[(p + 1 + β)v] − 2H_{2p+2}^{(4)}[βv]` and
  `∂_z H_{2p+2}^{(3)}[v] = ½H_{2p+1}^{(2)}[βv]` (the other two, `∂_z† H^{(1)} = 0 = ∂_z H^{(2)}`, are
  `hDiracDagger_hz_radOp`, `hDirac_hzDagger_radOp`);
* `spinEuler_commute_even` — `β` commutes with the even Rodrigues operators;
* `gaussShiftInv`, `gaussShiftInv_hDirac`, `gaussShiftInv_hDiracDagger` — the inverse Gaussian shift
  `(Dᵢ + Xᵢ, Xᵢ, Gᵢ)`, whose Hermitean Dirac operators are `∂_z + ½z†`, `∂_z† + ½z`;
* `hDirac_mul_of_smul`, `hDiracDagger_mul_of_smul`, `laplacian_mul_of_smul` — an element `g` with
  `Dᵢ g = c g Dᵢ'` and `Gᵢ g = g Gᵢ'` gives `∂_z g = c g ∂_z'`, `∂_z† g = c g ∂_z†'`, `Δ g = c² g Δ'`;
* `opMatApply`, `opMatApply_mul` — a matrix of operators applied to a matrix of vectors.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

private theorem X_mul_lagC_add_one (α : ℝ) (p : ℕ) :
    X * lagC (α + 1) p = C ((p : ℂ) + α + 1) * lagC α p - C ((p : ℂ) + 1) * lagC α (p + 1) := by
  have h := congrArg (Polynomial.map Complex.ofRealHom) (X_mul_generalizedLaguerre_add_one α p)
  simpa [lagC, Polynomial.map_sub, Polynomial.map_mul] using h

private theorem derivative_lagC_succ (α : ℝ) (p : ℕ) :
    derivative (lagC α (p + 1)) = -lagC (α + 1) p := by
  rw [lagC, lagC, derivative_map, derivative_generalizedLaguerre_succ, Polynomial.map_neg]

theorem oddPoly_succ (n q : ℕ) :
    oddPoly n (q + 1) = C (-2 * ((q : ℂ) + 1 + n)) * oddPoly n q - C 4 * (X * kTildePoly n q) := by
  have hA := X_mul_lagC_add_one (n : ℝ) q
  simp only [C_mul'] at hA
  simp only [oddPoly, hTildePoly, kTildePoly, C_mul', mul_smul_comm, hA, smul_sub, smul_smul]
  push_cast
  rw [Nat.factorial_succ]
  push_cast
  module

theorem derivative_oddPoly_succ (n q : ℕ) :
    derivative (oddPoly n (q + 1)) = C (-4 * ((q : ℂ) + 1)) * kTildePoly n q := by
  simp only [oddPoly, hTildePoly, kTildePoly, ← mul_assoc, ← C_mul, derivative_C_mul,
    derivative_lagC_succ, mul_neg, ← neg_mul, ← C_neg]
  congr 2
  rw [Nat.factorial_succ]
  push_cast
  ring

theorem kTildePoly_ode (n p : ℕ) :
    C ((n : ℂ) + 1) * kTildePoly n p + X * derivative (kTildePoly n p) =
      C (-(1 / 2) * ((n : ℂ) + p + 1)) * oddPoly n p := by
  have hA := X_mul_lagC_add_one (n : ℝ) p
  have hO := lagC_ode (n : ℝ) p
  simp only [C_mul'] at hA hO
  simp only [oddPoly, hTildePoly, kTildePoly, C_mul', derivative_smul, mul_smul_comm, smul_smul]
  push_cast at hA hO ⊢
  linear_combination (norm := module) ((-1 : ℂ) ^ p * 2 ^ p * p.factorial / 4) • hO +
    ((-1 : ℂ) ^ p * 2 ^ p * p.factorial / 4) • hA

/-- **`H_{2p+2} = H̃_{2p+2} − (2p + 2)H̃_{2p}`** in Laguerre form ([BDeSDeSS07, §2]):
`2^{p+1}(p + 1)! L_{p+1}^{α−1} = 2^{p+1}(p + 1)! L_{p+1}^α − (2p + 2)2ᵖp! L_p^α`. -/
theorem two_pow_mul_factorial_generalizedLaguerre_sub_one (α : ℝ) (p : ℕ) (u : ℝ) :
    2 ^ (p + 1) * (p + 1).factorial * (generalizedLaguerre (α - 1) (p + 1)).eval u =
      2 ^ (p + 1) * (p + 1).factorial * (generalizedLaguerre α (p + 1)).eval u -
        (2 * p + 2) * (2 ^ p * p.factorial * (generalizedLaguerre α p).eval u) := by
  have h := congrArg (Polynomial.eval u) (generalizedLaguerre_succ_sub (α - 1) p)
  rw [sub_add_cancel, Polynomial.eval_sub] at h
  rw [← h, Nat.factorial_succ]
  push_cast
  ring

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  {S : DiracWeylSystem (Module.End ℂ M) (n + n)}

private theorem spinEuler_radOp_apply (a : ℂ[X]) (v : M) :
    S.radOp a (S.spinEuler v) = S.spinEuler (S.radOp a v) :=
  (LinearMap.congr_fun (S.spinEuler_mul_radOp a) v).symm

private theorem vacuum_spinEuler {v : M} (hv : ∀ a, S.D a v = 0) (a : Fin (n + n)) :
    S.D a (S.spinEuler v) = 0 := by
  have := LinearMap.congr_fun (S.spinEuler_commute (S.commG_D a)) v
  simp only [mul_apply_eq_comp, hv, map_zero] at this
  exact this.symm

section Vacuum

variable {v : M} (hv : ∀ a, S.D a v = 0)
include hv

/-- **`∂_z(z a(M) v) = β a(M) v + ½ z†z a′(M) v`**. -/
theorem hDirac_hz_radOp (a : ℂ[X]) :
    S.hDirac (S.hz (S.radOp a v)) =
      S.spinEuler (S.radOp a v) + (1 / 2 : ℂ) • S.hzDagger (S.hz (S.radOp (derivative a) v)) := by
  have h := gaussShift_hDirac_hz_radOp hv a
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, radOp_kPoly_apply] at h
  simp only [map_smul, map_sub] at h
  linear_combination (norm := module) h

/-- **`∂_z†(z† a(M) v) = (n − β) a(M) v + ½ z z† a′(M) v`**. -/
private theorem hDiracDagger_hzDagger_radOp (a : ℂ[X]) :
    S.hDiracDagger (S.hzDagger (S.radOp a v)) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) +
        (1 / 2 : ℂ) • S.hz (S.hzDagger (S.radOp (derivative a) v)) := by
  have h := gaussShift_hDiracDagger_hzDagger_radOp hv a
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, radOp_kPoly_apply] at h
  simp only [map_smul, map_sub] at h
  linear_combination (norm := module) h

/-- `∂_z(β a(M) v) = ½ z†β a′(M) v`. -/
private theorem hDirac_spinEuler_radOp (a : ℂ[X]) :
    S.hDirac (S.spinEuler (S.radOp a v)) =
      (1 / 2 : ℂ) • S.hzDagger (S.spinEuler (S.radOp (derivative a) v)) := by
  have h1 := LinearMap.congr_fun S.spinEuler_mul_hDirac (S.radOp a v)
  have h3 := LinearMap.congr_fun S.spinEuler_mul_hzDagger (S.radOp (derivative a) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h1 h3
  rw [hDirac_radOp hv, map_smul, h3] at h1
  linear_combination (norm := module) (-1 : ℂ) • h1

/-- `∂_z†(β a(M) v) = ½ z β a′(M) v`. -/
private theorem hDiracDagger_spinEuler_radOp (a : ℂ[X]) :
    S.hDiracDagger (S.spinEuler (S.radOp a v)) =
      (1 / 2 : ℂ) • S.hz (S.spinEuler (S.radOp (derivative a) v)) := by
  have h1 := LinearMap.congr_fun S.spinEuler_mul_hDiracDagger (S.radOp a v)
  have h3 := LinearMap.congr_fun S.spinEuler_mul_hz (S.radOp (derivative a) v)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply] at h1 h3
  rw [hDiracDagger_radOp hv, map_smul, h3] at h1
  linear_combination (norm := module) (-1 : ℂ) • h1

/-- `∂_z(β a(M) v + z†z b(M) v) = ½ z†β a(M) v`, `b = ½(a′ − a)`. -/
theorem hDirac_even_radOp (a : ℂ[X]) :
    S.hDirac (S.spinEuler (S.radOp a v) + S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      (1 / 2 : ℂ) • S.hzDagger (S.spinEuler (S.radOp a v)) := by
  have e := LinearMap.congr_fun S.hzDagger_mul_hDirac_add (S.hz (S.radOp (kPoly a) v))
  have e2 := LinearMap.congr_fun S.hzDagger_mul_hzDagger (S.hz (S.radOp (derivative (kPoly a)) v))
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e2
  rw [hDirac_hz_radOp hv, map_add, map_smul, e2, smul_zero, add_zero] at e
  rw [map_add, hDirac_spinEuler_radOp hv, eq_neg_of_add_eq_zero_right e]
  simp only [radOp_kPoly_apply, map_smul, map_sub]
  module

/-- `∂_z†((n − β) a(M) v + z z† b(M) v) = ½ z (n − β) a(M) v`, `b = ½(a′ − a)`. -/
private theorem hDiracDagger_even'_radOp (a : ℂ[X]) :
    S.hDiracDagger (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) +
      S.hz (S.hzDagger (S.radOp (kPoly a) v))) =
      (1 / 2 : ℂ) • S.hz (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v)) := by
  have e := LinearMap.congr_fun S.hz_mul_hDiracDagger_add (S.hzDagger (S.radOp (kPoly a) v))
  have e2 := LinearMap.congr_fun S.hz_mul_hz (S.hzDagger (S.radOp (derivative (kPoly a)) v))
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e2
  rw [hDiracDagger_hzDagger_radOp hv, map_add, map_smul, e2, smul_zero, add_zero] at e
  rw [map_add, eq_neg_of_add_eq_zero_right e]
  simp only [LinearMap.sub_apply, natCast_apply_eq_smul, map_sub, map_nsmul,
    hDiracDagger_spinEuler_radOp hv, hDiracDagger_radOp hv, radOp_kPoly_apply, map_smul]
  module

/-- `∂_z†(β a(M) v + z†z b(M) v) = z ((n + 1)b + X b′)(M) v + ½ z β a(M) v`, `b = ½(a′ − a)`. -/
theorem hDiracDagger_even_radOp (a : ℂ[X]) :
    S.hDiracDagger (S.spinEuler (S.radOp a v) + S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      S.hz (S.radOp (C ((n : ℂ) + 1) * kPoly a + X * derivative (kPoly a)) v) +
        (1 / 2 : ℂ) • S.hz (S.spinEuler (S.radOp a v)) := by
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
  have h5 := LinearMap.congr_fun S.spinEuler_mul_hz (S.radOp (kPoly a) v)
  simp only [mul_apply_eq_comp, LinearMap.sub_apply] at h5
  rw [map_add, hDiracDagger_spinEuler_radOp hv, h2, radOp_add, radOp_C_mul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, natCast_apply_eq_smul, h5]
  simp only [radOp_kPoly_apply, map_smul, map_sub, map_add]
  module

/-- `∂_z((n − β) a(M) v + z z† b(M) v) = z† ((n + 1)b + X b′)(M) v + ½ z† (n − β) a(M) v`. -/
private theorem hDirac_even'_radOp (a : ℂ[X]) :
    S.hDirac (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) +
      S.hz (S.hzDagger (S.radOp (kPoly a) v))) =
      S.hzDagger (S.radOp (C ((n : ℂ) + 1) * kPoly a + X * derivative (kPoly a)) v) +
        (1 / 2 : ℂ) • S.hzDagger (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v)) := by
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
  have h5 := LinearMap.congr_fun S.spinEuler_mul_hzDagger (S.radOp (kPoly a) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h5
  rw [map_add, h2, h5, radOp_add, radOp_C_mul, LinearMap.add_apply, LinearMap.smul_apply]
  simp only [LinearMap.sub_apply, natCast_apply_eq_smul, map_sub, map_nsmul,
    hDirac_spinEuler_radOp hv, hDirac_radOp hv, radOp_kPoly_apply, map_smul, map_add]
  module

/-- `H_{2p+1}^{(1)} = z a(M) v`, `a = (−1)ᵖ(−½)H̃_{2p}` (`oddPoly`). -/
theorem odd₁_radOp (p : ℕ) :
    (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v = S.hz (S.radOp (oddPoly n p) v) := by
  rw [(hcHermite_laguerre hv p).1, radOp_oddPoly_apply, map_smul]

theorem odd₂_radOp (p : ℕ) :
    (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v = S.hzDagger (S.radOp (oddPoly n p) v) := by
  rw [(hcHermite_laguerre hv p).2.1, radOp_oddPoly_apply, map_smul]

/-- `H_{2p+2}^{(3)} = β a(M) v + z†z K̃_{2p}(M) v`. -/
private theorem even₁_radOp (p : ℕ) :
    (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      S.spinEuler (S.radOp (oddPoly n p) v) + S.hzDagger (S.hz (S.radOp (kTildePoly n p) v)) := by
  rw [mul_assoc, mul_apply_eq_comp, odd₁_radOp hv, gaussShift_hDirac_hz_radOp hv, kPoly_oddPoly]

private theorem even₂_radOp (p : ℕ) :
    (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      ((n : Module.End ℂ M) - S.spinEuler) (S.radOp (oddPoly n p) v) +
        S.hz (S.hzDagger (S.radOp (kTildePoly n p) v)) := by
  rw [mul_assoc, mul_apply_eq_comp, odd₂_radOp hv, gaussShift_hDiracDagger_hzDagger_radOp hv,
    kPoly_oddPoly]

omit hv in
/-- `z z† β b(M) v + z†z β b(M) v = 2 β (X b)(M) v`. -/
private theorem hz_hzDagger_spinEuler_radOp (b : ℂ[X]) :
    S.hz (S.hzDagger (S.spinEuler (S.radOp b v))) + S.hzDagger (S.hz (S.spinEuler (S.radOp b v))) =
      (2 : ℂ) • S.spinEuler (S.radOp (X * b) v) := by
  have e := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.spinEuler (S.radOp b v))
  have e2 := LinearMap.congr_fun S.spinEuler_commute_hNormSq (S.radOp b v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at e e2
  rw [e, ← e2, hNormSq_radOp, map_smul]

/-- **`∂_z H_{2p+3}^{(1)} = −2 H_{2p+2}^{(3)}[(p + 1 + β)v] − 2 H_{2p+2}^{(4)}[βv]`**. -/
theorem hDirac_odd₁_succ (p : ℕ) :
    S.hDirac ((S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ (p + 1)) v) =
      (-2 : ℂ) • (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p)
          (((p : ℂ) + 1) • v + S.spinEuler v) +
        (-2 : ℂ) • (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p)
          (S.spinEuler v) := by
  have hβ := vacuum_spinEuler hv
  have e := hz_hzDagger_spinEuler_radOp (S := S) (v := v) (kTildePoly n p)
  rw [odd₁_radOp hv, hDirac_hz_radOp hv, map_add, map_smul, even₁_radOp hv, even₁_radOp hβ,
    even₂_radOp hβ, derivative_oddPoly_succ, oddPoly_succ]
  simp only [radOp_sub, radOp_C_mul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    spinEuler_radOp_apply, natCast_apply_eq_smul]
  linear_combination (norm := module) (2 : ℂ) • e

/-- **`∂_z† H_{2p+3}^{(2)} = 2 H_{2p+2}^{(3)}[(β − n)v] + 2 H_{2p+2}^{(4)}[(β − p − 1 − n)v]`**. -/
theorem hDiracDagger_odd₂_succ (p : ℕ) :
    S.hDiracDagger ((S.gaussShift.hDirac * S.gaussShift.laplacian ^ (p + 1)) v) =
      (2 : ℂ) • (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p)
          (S.spinEuler v - (n : ℂ) • v) +
        (2 : ℂ) • (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p)
          (S.spinEuler v - ((p : ℂ) + 1 + n) • v) := by
  have hβ := vacuum_spinEuler hv
  have e := hz_hzDagger_spinEuler_radOp (S := S) (v := v) (kTildePoly n p)
  have e' := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (kTildePoly n p) v)
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at e'
  rw [hNormSq_radOp] at e'
  rw [odd₂_radOp hv, hDiracDagger_hzDagger_radOp hv, map_sub, map_sub, map_smul, map_smul,
    even₁_radOp hv, even₁_radOp hβ, even₂_radOp hv, even₂_radOp hβ, derivative_oddPoly_succ,
    oddPoly_succ]
  simp only [radOp_sub, radOp_C_mul, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul,
    spinEuler_radOp_apply, natCast_apply_eq_smul]
  linear_combination (norm := module) (-2 : ℂ) • e + ((2 : ℂ) * n) • e'

/-- **`∂_z H_{2p+2}^{(3)} = ½ H_{2p+1}^{(2)}[βv]`**. -/
theorem hDirac_even₁ (p : ℕ) :
    S.hDirac ((S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v) =
      (1 / 2 : ℂ) • (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) (S.spinEuler v) := by
  rw [even₁_radOp hv, ← kPoly_oddPoly, hDirac_even_radOp hv, odd₂_radOp (vacuum_spinEuler hv),
    spinEuler_radOp_apply]

/-- **`∂_z† H_{2p+2}^{(3)} = −½ H_{2p+1}^{(1)}[(n + p + 1 − β)v]`**. -/
theorem hDiracDagger_even₁ (p : ℕ) :
    S.hDiracDagger ((S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v) =
      (-(1 / 2) : ℂ) • (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p)
        (((n : ℂ) + p + 1) • v - S.spinEuler v) := by
  rw [even₁_radOp hv, ← kPoly_oddPoly, hDiracDagger_even_radOp hv, kPoly_oddPoly, kTildePoly_ode,
    map_sub, map_smul, odd₁_radOp hv, odd₁_radOp (vacuum_spinEuler hv), spinEuler_radOp_apply,
    radOp_C_mul]
  simp only [LinearMap.smul_apply, map_smul]
  module

/-- **`∂_z H_{2p+2}^{(4)} = −½ H_{2p+1}^{(2)}[(β + p + 1)v]`**. -/
theorem hDirac_even₂ (p : ℕ) :
    S.hDirac ((S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v) =
      (-(1 / 2) : ℂ) • (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p)
        (S.spinEuler v + ((p : ℂ) + 1) • v) := by
  rw [even₂_radOp hv, ← kPoly_oddPoly, hDirac_even'_radOp hv, kPoly_oddPoly, kTildePoly_ode,
    map_add, map_smul, odd₂_radOp hv, odd₂_radOp (vacuum_spinEuler hv), spinEuler_radOp_apply,
    radOp_C_mul]
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, natCast_apply_eq_smul, map_smul, map_sub,
    map_nsmul]
  module

/-- **`∂_z† H_{2p+2}^{(4)} = ½ H_{2p+1}^{(1)}[(n − β)v]`**. -/
theorem hDiracDagger_even₂ (p : ℕ) :
    S.hDiracDagger ((S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v) =
      (1 / 2 : ℂ) • (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p)
        ((n : ℂ) • v - S.spinEuler v) := by
  rw [even₂_radOp hv, ← kPoly_oddPoly, hDiracDagger_even'_radOp hv, map_sub, map_smul,
    odd₁_radOp hv, odd₁_radOp (vacuum_spinEuler hv), spinEuler_radOp_apply]
  simp only [LinearMap.sub_apply, natCast_apply_eq_smul, map_sub, map_nsmul]
  module

end Vacuum

/-! ## The inverse Gaussian shift and scaled intertwiners -/

section Shift

variable {R : Type*} [Ring R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **The inverse Gaussian shift** `(Dᵢ + Xᵢ, Xᵢ, Gᵢ)`: `∂ᵢ [e^{|x|²/2} g] = e^{|x|²/2} (∂ᵢ + xᵢ) g`. -/
def gaussShiftInv : DiracWeylSystem R m where
  D j := S.D j + S.X j
  X := S.X
  D_comm i j := by
    have h1 := S.D_X i j
    have h2 := S.D_X j i
    simp only [add_mul, mul_add, S.D_comm i j, S.X_comm i j, h1, h2]
    by_cases h : i = j
    · subst h; abel
    · simp only [h, Ne.symm h, ite_false, add_zero]; abel
  X_comm := S.X_comm
  D_X i j := by rw [add_mul, S.D_X, S.X_comm i j, mul_add]; abel
  G := S.G
  G_D i j := by rw [mul_add, add_mul, S.G_D, S.G_X]
  G_X := S.G_X
  G_sq := S.G_sq
  G_anticomm := S.G_anticomm

@[simp] theorem gaussShiftInv_D (j : Fin m) : S.gaussShiftInv.D j = S.D j + S.X j := rfl

@[simp] theorem gaussShiftInv_X (j : Fin m) : S.gaussShiftInv.X j = S.X j := rfl

@[simp] theorem gaussShiftInv_G (j : Fin m) : S.gaussShiftInv.G j = S.G j := rfl

end Shift

section Hermitean

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **`∂_z + ½z†`**, the Hermitean Dirac operator of the inverse Gaussian shift. -/
theorem gaussShiftInv_hDirac : S.gaussShiftInv.hDirac = S.hDirac + (1 / 2 : ℂ) • S.hzDagger := by
  have h : ∀ j, S.gaussShiftInv.dz j = S.dz j + (1 / 2 : ℂ) • S.zcCoord j := fun j => by
    simp only [dz, zcCoord, gaussShiftInv_D, smul_sub, smul_add]
    abel
  simp only [hDirac, hzDagger, h, mul_add, mul_smul_comm, Finset.sum_add_distrib, Finset.smul_sum]
  rfl

/-- **`∂_z† + ½z`**. -/
theorem gaussShiftInv_hDiracDagger :
    S.gaussShiftInv.hDiracDagger = S.hDiracDagger + (1 / 2 : ℂ) • S.hz := by
  have h : ∀ j, S.gaussShiftInv.dzc j = S.dzc j + (1 / 2 : ℂ) • S.zCoord j := fun j => by
    simp only [dzc, zCoord, gaussShiftInv_D, smul_add]
    abel
  simp only [hDiracDagger, hz, h, mul_add, mul_smul_comm, Finset.sum_add_distrib, Finset.smul_sum]
  rfl

variable {S} {T : DiracWeylSystem R (n + n)} {g : R} {c : ℂ}

private theorem dz_mul_of_smul (hD : ∀ j, S.D j * g = c • (g * T.D j)) (j : Fin n) :
    S.dz j * g = c • (g * T.dz j) := by
  simp only [dz, smul_mul_assoc, sub_mul, hD, mul_smul_comm, mul_sub, smul_sub, smul_comm c]

private theorem dzc_mul_of_smul (hD : ∀ j, S.D j * g = c • (g * T.D j)) (j : Fin n) :
    S.dzc j * g = c • (g * T.dzc j) := by
  simp only [dzc, smul_mul_assoc, add_mul, hD, mul_smul_comm, mul_add, smul_add, smul_comm c]

private theorem witt_mul_of (hG : ∀ j, S.G j * g = g * T.G j) (j : Fin n) :
    S.witt j * g = g * T.witt j := by
  simp only [witt_eq, smul_mul_assoc, sub_mul, hG, mul_smul_comm, mul_sub]

private theorem wittDagger_mul_of (hG : ∀ j, S.G j * g = g * T.G j) (j : Fin n) :
    S.wittDagger j * g = g * T.wittDagger j := by
  simp only [wittDagger_eq, neg_mul, mul_neg, smul_mul_assoc, add_mul, hG, mul_smul_comm, mul_add]

/-- **A scaled intertwiner**: `∂ᵢ g = c g ∂ᵢ'` and `eᵢ g = g eᵢ` give `∂_z g = c g ∂_z'`. -/
theorem hDirac_mul_of_smul (hD : ∀ j, S.D j * g = c • (g * T.D j))
    (hG : ∀ j, S.G j * g = g * T.G j) : S.hDirac * g = c • (g * T.hDirac) := by
  simp only [hDirac, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, dz_mul_of_smul hD, mul_smul_comm, ← mul_assoc, wittDagger_mul_of hG, mul_assoc]

theorem hDiracDagger_mul_of_smul (hD : ∀ j, S.D j * g = c • (g * T.D j))
    (hG : ∀ j, S.G j * g = g * T.G j) : S.hDiracDagger * g = c • (g * T.hDiracDagger) := by
  simp only [hDiracDagger, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, dzc_mul_of_smul hD, mul_smul_comm, ← mul_assoc, witt_mul_of hG, mul_assoc]

theorem laplacian_mul_of_smul (hD : ∀ j, S.D j * g = c • (g * T.D j)) :
    S.laplacian * g = (c * c) • (g * T.laplacian) := by
  simp only [WeylSystem.laplacian, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hD, mul_smul_comm, ← mul_assoc, hD, smul_mul_assoc, smul_smul, mul_assoc]

theorem commute_hDirac_of (hD : ∀ j, Commute g (S.D j)) (hG : ∀ j, Commute g (S.G j)) :
    Commute g S.hDirac :=
  ((hDirac_mul_of_smul (T := S) (c := 1) (fun j => by rw [one_smul]; exact (hD j).eq.symm)
    fun j => (hG j).eq.symm).trans (one_smul _ _)).symm

theorem commute_hDiracDagger_of (hD : ∀ j, Commute g (S.D j)) (hG : ∀ j, Commute g (S.G j)) :
    Commute g S.hDiracDagger :=
  ((hDiracDagger_mul_of_smul (T := S) (c := 1) (fun j => by rw [one_smul]; exact (hD j).eq.symm)
    fun j => (hG j).eq.symm).trans (one_smul _ _)).symm

theorem commute_laplacian_of (hD : ∀ j, Commute g (S.D j)) : Commute g S.laplacian :=
  ((laplacian_mul_of_smul (T := S) (c := 1) fun j => by rw [one_smul]; exact (hD j).eq.symm).trans
    (by rw [mul_one, one_smul])).symm

/-- **`β` commutes with the even Rodrigues operators** `(∂_z − ½z†)(∂_z† − ½z)Δ'ᵖ` and
`(∂_z† − ½z)(∂_z − ½z†)Δ'ᵖ`, which keep the spinor degree. -/
theorem spinEuler_commute_even (S : DiracWeylSystem R (n + n)) (p : ℕ) :
    Commute S.spinEuler (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) ∧
      Commute S.spinEuler
        (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) := by
  have e : S.gaussShift.spinEuler = S.spinEuler := rfl
  have hD : ∀ i, Commute S.spinEuler (S.gaussShift.D i) := fun i => by
    rw [← e]; exact S.gaussShift.spinEuler_commute (S.gaussShift.commG_D i)
  have hL : Commute S.spinEuler S.gaussShift.laplacian :=
    Commute.sum_right _ _ _ fun i _ => (hD i).mul_right (hD i)
  have h1 := S.gaussShift.spinEuler_mul_hDirac
  have h2 := S.gaussShift.spinEuler_mul_hDiracDagger
  rw [e] at h1 h2
  refine ⟨Commute.mul_right ?_ (hL.pow_right p), Commute.mul_right ?_ (hL.pow_right p)⟩
  · change S.spinEuler * _ = _ * S.spinEuler
    rw [← mul_assoc, h1, add_mul, mul_assoc, h2]
    noncomm_ring
  · change S.spinEuler * _ = _ * S.spinEuler
    rw [← mul_assoc, h2, sub_mul, mul_assoc, h1]
    noncomm_ring

end Hermitean

end DiracWeylSystem

/-! ## Matrices of operators acting on matrices of vectors -/

/-- A matrix `A` of operators applied to a matrix `Φ` of vectors, `(AΦ)ᵢₖ = ∑ⱼ Aᵢⱼ(Φⱼₖ)`. -/
def opMatApply {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    (A : Matrix ι ι (Module.End ℂ M)) (Φ : Matrix ι ι M) : Matrix ι ι M :=
  Matrix.of fun i k => ∑ j, A i j (Φ j k)

private theorem opMatApply_apply {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    (A : Matrix ι ι (Module.End ℂ M)) (Φ : Matrix ι ι M) (i k : ι) :
    opMatApply A Φ i k = ∑ j, A i j (Φ j k) := rfl

/-- `(AB)Φ = A(BΦ)`. -/
theorem opMatApply_mul {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    (A B : Matrix ι ι (Module.End ℂ M)) (Φ : Matrix ι ι M) :
    opMatApply (A * B) Φ = opMatApply A (opMatApply B Φ) := by
  ext i k
  simp only [opMatApply_apply, Matrix.mul_apply, LinearMap.sum_apply, mul_apply_eq_comp, map_sum]
  exact Finset.sum_comm

/-- A `2 × 2` operator matrix on a `2 × 2` matrix of vectors. -/
theorem opMatApply_two {M : Type*} [AddCommGroup M] [Module ℂ M] (a b c d : Module.End ℂ M)
    (x y z w : M) :
    opMatApply !![a, b; c, d] !![x, y; z, w] = !![a x + b z, a y + b w; c x + d z, c y + d w] := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [opMatApply_apply, Fin.sum_univ_two]

end ClassicalAnalysis
