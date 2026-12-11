/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianCliffordHermiteLaguerre

/-!
# The radial Clifford–Hermite polynomials of `ℝ^{2n}` in Laguerre form

[BDeSS05c, §8]: in a Dirac–Weyl system on `ℝ^{n+n}` acting on a module, on a vacuum `v`, with the
Gaussian shift `∂ⱼ ↦ ∂ⱼ − xⱼ` and `M = ½|z|²` (`radOp`):

* `lagC_mul_sub_X_mul_lagC` — `n L_pⁿ − X L_p^{n+1} = (p + 1) L_{p+1}^{n−1}`;
* `gaussShift_laplacian_pow_vacuum` — `Δ'ᵖ v = (−1)ᵖ 2ᵖ p! L_p^{n−1}(M) v`, so that
  `Δᵖ e^{−|z|²/2} = (−1)ᵖ H_{2p} e^{−|z|²/2}` with the radial
  `H_{2p}(X) = (−∂'_X)^{2p} 1 = 2ᵖ p! L_p^{n−1}(½|X|²)` (`gaussShift_dirac_pow_vacuum`), the
  Laguerre form of the radial Clifford–Hermite polynomial of even degree in dimension `m = 2n`;
* `gaussShift_hDiracDagger_radOp`, `gaussShift_hDirac_radOp` — `(∂_z† − ½z) a(M) v =
  ½ z (a′ − a)(M) v`, `(∂_z − ½z†) a(M) v = ½ z† (a′ − a)(M) v`;
* `hcHermite_laguerre_paper` — the four `h`-Clifford–Hermite vectors in the normalization of
  [BDeSS05c, p. 13]: `(−1)^{p−1} 2^{p−1} p! z L_pⁿ(M) v`, `(−1)^{p−1} 2^{p−1} p! z† L_pⁿ(M) v`,
  `(−1)^{p−1} 2^{p−1} p! (β L_pⁿ(M) − ½ z†z L_p^{n+1}(M)) v` and
  `(−1)^{p−1} 2^{p−1} p! ((n − β) L_pⁿ(M) − ½ z z† L_p^{n+1}(M)) v`, `(−1)^{p−1} 2^{p−1}` written
  `(−1)^{p+1} 2ᵖ/2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

/-- **`n L_pⁿ − X L_p^{n+1} = (p + 1) L_{p+1}^{n−1}`**, from `X L_p^{α+1} = (p + α + 1)L_p^α −
(p + 1)L_{p+1}^α` and `L_{p+1}^α − L_p^α = L_{p+1}^{α−1}`. -/
theorem lagC_mul_sub_X_mul_lagC (α : ℝ) (p : ℕ) :
    C (α : ℂ) * lagC α p - X * lagC (α + 1) p = C ((p : ℂ) + 1) * lagC (α - 1) (p + 1) := by
  have h1 := X_mul_generalizedLaguerre_add_one α p
  have h2 := generalizedLaguerre_succ_sub (α - 1) p
  rw [sub_add_cancel] at h2
  have h : C α * generalizedLaguerre α p - X * generalizedLaguerre (α + 1) p =
      C ((p : ℝ) + 1) * generalizedLaguerre (α - 1) (p + 1) := by
    rw [h1, ← h2]; simp only [C_add, C_1]; ring
  have h' := congrArg (Polynomial.map Complex.ofRealHom) h
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X] at h'
  simpa [lagC] using h'

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  {S : DiracWeylSystem (Module.End ℂ M) (n + n)} {v : M} (hv : ∀ a, S.D a v = 0)
include hv

/-- **`(∂_z† − ½z) a(M) v = ½ z (a′ − a)(M) v`**. -/
theorem gaussShift_hDiracDagger_radOp (a : ℂ[X]) :
    S.gaussShift.hDiracDagger (S.radOp a v) =
      (1 / 2 : ℂ) • S.hz (S.radOp (derivative a - a) v) := by
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, hDiracDagger_radOp hv,
    radOp_sub, LinearMap.sub_apply, map_sub, smul_sub]

/-- **`(∂_z − ½z†) a(M) v = ½ z† (a′ − a)(M) v`**. -/
theorem gaussShift_hDirac_radOp (a : ℂ[X]) :
    S.gaussShift.hDirac (S.radOp a v) =
      (1 / 2 : ℂ) • S.hzDagger (S.radOp (derivative a - a) v) := by
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, hDirac_radOp hv,
    radOp_sub, LinearMap.sub_apply, map_sub, smul_sub]

/-- **`Δ'ᵖ v = (−1)ᵖ 2ᵖ p! L_p^{n−1}(M) v`**, `Δ'` the Laplacian of the Gaussian shift: from
`Δ'^{p+1} = 4(∂'_z∂'_z† + ∂'_z†∂'_z)Δ'ᵖ` and the closed forms of the two even types. -/
theorem gaussShift_laplacian_pow_vacuum (p : ℕ) :
    (S.gaussShift.laplacian ^ p) v =
      S.radOp (C ((-1 : ℂ) ^ p * 2 ^ p * p.factorial) * lagC ((n : ℝ) - 1) p) v := by
  rcases p with _ | p
  · simp [lagC, radOp]
  have h := LinearMap.congr_fun (S.gaussShift.hDirac_mul_hDiracDagger_add_mul_laplacian_pow p) v
  rw [LinearMap.add_apply, (hcHermite_laguerre hv p).2.2.1, (hcHermite_laguerre hv p).2.2.2,
    LinearMap.smul_apply] at h
  have hN := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (kTildePoly n p) v)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at hN
  have e : (S.gaussShift.laplacian ^ (p + 1)) v =
      (4 : ℂ) • (S.hNormSq (S.radOp (kTildePoly n p) v) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2) * n) • S.radOp (hTildePoly n p) v) := by
    have hL : (S.gaussShift.laplacian ^ (p + 1)) v =
        (4 : ℂ) • ((1 / 4 : ℂ) • (S.gaussShift.laplacian ^ (p + 1)) v) := by
      rw [smul_smul]; norm_num
    rw [hL, ← h, ← hN, LinearMap.sub_apply, natCast_apply_eq_smul,
      ← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [e, hNormSq_radOp]
  have hp : C ((-1 : ℂ) ^ (p + 1) * 2 ^ (p + 1) * ((p + 1).factorial : ℂ)) *
      lagC ((n : ℝ) - 1) (p + 1) =
      C (8 : ℂ) * (X * kTildePoly n p) + C (4 * ((-1 : ℂ) ^ (p + 1) * (1 / 2) * n)) *
        hTildePoly n p := by
    have key := lagC_mul_sub_X_mul_lagC (n : ℝ) p
    simp only [← smul_eq_C_mul, Complex.ofReal_natCast] at key
    simp only [kTildePoly, hTildePoly, ← smul_eq_C_mul, mul_smul_comm]
    rw [show ((-1 : ℂ) ^ (p + 1) * 2 ^ (p + 1) * ((p + 1).factorial : ℂ)) •
        lagC ((n : ℝ) - 1) (p + 1) = ((-1 : ℂ) ^ (p + 1) * 2 ^ (p + 1) * (p.factorial : ℂ)) •
          (((p : ℂ) + 1) • lagC ((n : ℝ) - 1) (p + 1)) by
      rw [smul_smul]; congr 1; push_cast [Nat.factorial_succ]; ring]
    rw [← key]
    module
  rw [hp, radOp_add, LinearMap.add_apply, radOp_C_mul, radOp_C_mul, LinearMap.smul_apply,
    LinearMap.smul_apply]
  module

/-- **The radial `H_{2p}`**: `(∂'_X)^{2p} v = (−∂'_X)^{2p} v = 2ᵖ p! L_p^{n−1}(M) v`. -/
theorem gaussShift_dirac_pow_vacuum (p : ℕ) :
    (S.gaussShift.dirac ^ (2 * p)) v =
      S.radOp (C ((2 : ℂ) ^ p * p.factorial) * lagC ((n : ℝ) - 1) p) v := by
  rw [pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ, _root_.smul_pow, LinearMap.smul_apply,
    gaussShift_laplacian_pow_vacuum hv, ← LinearMap.smul_apply, ← radOp_C_mul, ← mul_assoc,
    ← C_mul]
  congr 3
  rw [← mul_assoc, ← mul_assoc, ← mul_pow]
  norm_num

/-- **`(−1)ᵖ(∂_z† − ½z)[H_{2p}]`** and **`(−1)ᵖ(∂_z − ½z†)[H_{2p}]`** [BDeSS05c, p. 13]: with the radial
`H_{2p} = 2ᵖ p! L_p^{n−1}(M)`, `(∂_z† − ½z)H_{2p} v = 2^{p−1} p! z (L̇_p^{n−1} − L_p^{n−1})(M) v =
−2^{p−1} p! z L_pⁿ(M) v`, and the same with `∂_z`, `z†`. -/
theorem gaussShift_hDirac_dirac_pow_vacuum (p : ℕ) :
    S.gaussShift.hDiracDagger ((S.gaussShift.dirac ^ (2 * p)) v) =
      ((2 : ℂ) ^ p * p.factorial / 2) •
        S.hz (S.radOp (derivative (lagC ((n : ℝ) - 1) p) - lagC ((n : ℝ) - 1) p) v) ∧
    S.gaussShift.hDiracDagger ((S.gaussShift.dirac ^ (2 * p)) v) =
      (-((2 : ℂ) ^ p * p.factorial / 2)) • S.hz (S.radOp (lagC n p) v) ∧
    S.gaussShift.hDirac ((S.gaussShift.dirac ^ (2 * p)) v) =
      ((2 : ℂ) ^ p * p.factorial / 2) •
        S.hzDagger (S.radOp (derivative (lagC ((n : ℝ) - 1) p) - lagC ((n : ℝ) - 1) p) v) ∧
    S.gaussShift.hDirac ((S.gaussShift.dirac ^ (2 * p)) v) =
      (-((2 : ℂ) ^ p * p.factorial / 2)) • S.hzDagger (S.radOp (lagC n p) v) := by
  have e : derivative (lagC ((n : ℝ) - 1) p) - lagC ((n : ℝ) - 1) p = -lagC n p := by
    rw [derivative_sub_lagC, sub_add_cancel]
  have h1 : S.gaussShift.hDiracDagger ((S.gaussShift.dirac ^ (2 * p)) v) =
      ((2 : ℂ) ^ p * p.factorial / 2) •
        S.hz (S.radOp (derivative (lagC ((n : ℝ) - 1) p) - lagC ((n : ℝ) - 1) p) v) := by
    rw [gaussShift_dirac_pow_vacuum hv, gaussShift_hDiracDagger_radOp hv, derivative_mul,
      derivative_C, zero_mul, zero_add, ← mul_sub, radOp_C_mul, LinearMap.smul_apply, map_smul,
      smul_smul]
    congr 1; ring
  have h2 : S.gaussShift.hDirac ((S.gaussShift.dirac ^ (2 * p)) v) =
      ((2 : ℂ) ^ p * p.factorial / 2) •
        S.hzDagger (S.radOp (derivative (lagC ((n : ℝ) - 1) p) - lagC ((n : ℝ) - 1) p) v) := by
    rw [gaussShift_dirac_pow_vacuum hv, gaussShift_hDirac_radOp hv, derivative_mul,
      derivative_C, zero_mul, zero_add, ← mul_sub, radOp_C_mul, LinearMap.smul_apply, map_smul,
      smul_smul]
    congr 1; ring
  refine ⟨h1, ?_, h2, ?_⟩
  · rw [h1, e, show -lagC n p = C (-1 : ℂ) * lagC n p by simp, radOp_C_mul, LinearMap.smul_apply,
      map_smul, smul_smul]
    congr 1; ring
  · rw [h2, e, show -lagC n p = C (-1 : ℂ) * lagC n p by simp, radOp_C_mul, LinearMap.smul_apply,
      map_smul, smul_smul]
    congr 1; ring

/-- **The four types in the normalization of [BDeSS05c, p. 13]**:
`H_{2p+1}^{(1)} = (−1)^{p−1} 2^{p−1} p! z L_pⁿ`, `H_{2p+1}^{(2)} = (−1)^{p−1} 2^{p−1} p! z† L_pⁿ`,
`H_{2p+2}^{(1)} = (−1)^{p−1} 2^{p−1} p! (β L_pⁿ − ½ z†z L_p^{n+1})`,
`H_{2p+2}^{(2)} = (−1)^{p−1} 2^{p−1} p! ((n − β) L_pⁿ − ½ z z† L_p^{n+1})`, at `½|z|²`, on the
vacuum; `(−1)^{p−1} 2^{p−1} = (−1)^{p+1} 2ᵖ/2`. -/
theorem hcHermite_laguerre_paper (p : ℕ) :
    (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) • S.hz (S.radOp (lagC n p) v) ∧
    (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) • S.hzDagger (S.radOp (lagC n p) v) ∧
    (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) • (S.spinEuler (S.radOp (lagC n p) v) -
        (1 / 2 : ℂ) • S.hzDagger (S.hz (S.radOp (lagC ((n : ℝ) + 1) p) v))) ∧
    (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
        (((n : Module.End ℂ M) - S.spinEuler) (S.radOp (lagC n p) v) -
          (1 / 2 : ℂ) • S.hz (S.hzDagger (S.radOp (lagC ((n : ℝ) + 1) p) v))) := by
  obtain ⟨h1, h2, h3, h4⟩ := hcHermite_laguerre hv p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1, hTildePoly, radOp_C_mul, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1; ring
  · rw [h2, hTildePoly, radOp_C_mul, LinearMap.smul_apply, map_smul, smul_smul]
    congr 1; ring
  · rw [h3, kTildePoly, hTildePoly, radOp_C_mul, radOp_C_mul]
    simp only [LinearMap.smul_apply, map_smul, smul_sub, smul_smul]
    rw [pow_succ]
    module
  · rw [h4, kTildePoly, hTildePoly, radOp_C_mul, radOp_C_mul]
    simp only [LinearMap.smul_apply, map_smul, smul_sub, smul_smul]
    rw [pow_succ]
    module

end DiracWeylSystem

end ClassicalAnalysis
