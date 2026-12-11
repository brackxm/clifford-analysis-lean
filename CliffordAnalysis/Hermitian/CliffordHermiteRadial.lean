/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermiteOrthogonality
public import ClassicalAnalysis.DiracWeyl.HermitianRadialLaguerre

/-!
# The `h`-Clifford–Hermite polynomials through the radial Clifford–Hermite polynomials

[BDeSS05c, §8, pp. 12–13] expresses the `h`-Clifford–Hermite polynomials of Definition 8.1 through
the radial Clifford–Hermite polynomials `H_{2p}` of `ℝ^{2n}` and the Laguerre polynomials. On
`ℝ^{2n}`, with the Gaussian shift `∂ⱼ ↦ ∂ⱼ − xⱼ` of `smoothDiracWeylC (n + n)`:

* `radialHermite_laguerre` — `H_{2p}(X) = (−∂'_X)^{2p} 1 = 2ᵖ p! L_p^{n−1}(½|z|²)`;
* `laplacian_pow_gaussian` — `Δᵖ e^{−|z|²/2} = (−1)ᵖ H_{2p}(z − z†) e^{−|z|²/2}`;
* `hCliffordHermiteOdd_radial_laguerre` — `(−1)ᵖ(∂_z† − ½z)[H_{2p}] =
  (−1)ᵖ 2^{p−1} p! z (L̇_p^{n−1} − L_p^{n−1})(½|z|²) = (−1)^{p−1} 2^{p−1} p! z L_pⁿ(½|z|²)`, and the
  same with `∂_z`, `z†`;
* `hCliffordHermite_laguerre_paper` — the four types in the paper's Laguerre form;
* `hCliffordHermite_three` — `H₃^{(1)} = (n + 1)z − ½ z z† z`, `H₃^{(2)} = (n + 1)z† − ½ z† z z†`;
* `hCliffordHermite_even_printed` — the printed squares `(∂_z − ½z†)²`, `(∂_z† − ½z)²` vanish,
  so the printed displays of `H_{2p+2}^{(1)}`, `H_{2p+2}^{(2)}` fail (`n ≥ 2`);
* `not_forall_cliffordHermite_printedLaguerre` — the recalled `H_{2l}(x) = (−1)ˡ l! 2ˡ
  L_l^{m/2−1}(|x|²/2)` fails at `l = 1`, `x = 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem Polynomial

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)

/-- **`H_{2p}(X) = (−∂'_X)^{2p} 1 = 2ᵖ p! L_p^{n−1}(½|z|²)`** on `ℝ^{2n}`. -/
theorem radialHermite_laguerre (p : ℕ) :
    (((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)) =
      (𝒮).radOp (C ((2 : ℂ) ^ p * p.factorial) * lagC ((n : ℝ) - 1) p) (smoothOneC (n + n)) :=
  gaussShift_dirac_pow_vacuum (fun a => D_smoothOneC a) p

/-- **`Δᵖ e^{−|z|²/2} = (−1)ᵖ H_{2p}(z − z†) e^{−|z|²/2}`**, `H_{2p} = (−∂'_X)^{2p} 1`. -/
theorem laplacian_pow_gaussian (p : ℕ) :
    ((𝒮).laplacian ^ p) (gaussianMulC (n + n) (smoothOneC (n + n))) =
      gaussianMulC (n + n) (((-1 : ℂ) ^ p) • (((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n))) := by
  have h := LinearMap.congr_fun (((𝒮).semiconjBy_laplacian
    smoothDiracWeylC_D_mul_gaussianMulC).pow_right p).eq (smoothOneC (n + n))
  have e : ((-1 : ℂ) ^ p) • (((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n)) =
      ((𝒮).gaussShift.laplacian ^ p) (smoothOneC (n + n)) := by
    have eop : ((𝒮).gaussShift.dirac) ^ (2 * p) = ((-1 : ℂ) ^ p) • (𝒮).gaussShift.laplacian ^ p := by
      rw [pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ, _root_.smul_pow]
    rw [eop, LinearMap.smul_apply, smul_smul, ← mul_pow]
    norm_num
  rw [e]
  exact h.symm

/-- **[BDeSS05c, p. 13]**: `(−1)ᵖ(∂_z† − ½z)[H_{2p}] = (−1)ᵖ 2^{p−1} p! z (L̇_p^{n−1} − L_p^{n−1}) =
(−1)^{p−1} 2^{p−1} p! z L_pⁿ`, at `½|z|²`, and the same with `∂_z − ½z†`, `z†`; the left sides are
`H_{2p+1}^{(1)}`, `H_{2p+1}^{(2)}` (`hCliffordHermite_radial`). -/
theorem hCliffordHermiteOdd_radial_laguerre (p : ℕ) :
    ((-1 : ℂ) ^ p) • (𝒮).gaussShift.hDiracDagger ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n))) =
      ((-1 : ℂ) ^ p * (2 ^ p * p.factorial / 2)) • (𝒮).hz ((𝒮).radOp
        (derivative (lagC ((n : ℝ) - 1) p) - lagC ((n : ℝ) - 1) p) (smoothOneC (n + n))) ∧
    ((-1 : ℂ) ^ p) • (𝒮).gaussShift.hDiracDagger ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n))) =
      ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) • (𝒮).hz ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) ∧
    ((-1 : ℂ) ^ p) • (𝒮).gaussShift.hDirac ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n))) =
      ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) • (𝒮).hzDagger ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) := by
  obtain ⟨h1, h2, -, h4⟩ := gaussShift_hDirac_dirac_pow_vacuum (fun a => D_smoothOneC a) p
  refine ⟨by rw [h1, smul_smul], by rw [h2, smul_smul]; congr 1; ring,
    by rw [h4, smul_smul]; congr 1; ring⟩

/-- **[BDeSS05c, p. 13]**: `H_{2p+1}^{(1)} = (−1)^{p−1} 2^{p−1} p! z L_pⁿ`,
`H_{2p+1}^{(2)} = (−1)^{p−1} 2^{p−1} p! z† L_pⁿ`,
`H_{2p+2}^{(1)} = (−1)^{p−1} 2^{p−1} p! (β L_pⁿ − ½ z†z L_p^{n+1})`,
`H_{2p+2}^{(2)} = (−1)^{p−1} 2^{p−1} p! ((n − β) L_pⁿ − ½ z z† L_p^{n+1})`, at `½|z|²`. -/
theorem hCliffordHermite_laguerre_paper (p : ℕ) :
    hCliffordHermiteOdd₁ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hz ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) ∧
    hCliffordHermiteOdd₂ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (𝒮).hzDagger ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) ∧
    hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((𝒮).spinEuler ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n))))) ∧
    hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler)
          ((𝒮).radOp (lagC n p) (smoothOneC (n + n))) -
        (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).radOp (lagC ((n : ℝ) + 1) p) (smoothOneC (n + n))))) :=
  hcHermite_laguerre_paper (fun a => D_smoothOneC a) p

private theorem lagC_one (α : ℝ) : lagC α 1 = C ((α : ℂ) + 1) - X := by
  simp [lagC, generalizedLaguerre, Finset.sum_range_succ]
  ring

/-- `z z† z = |z|² z`. -/
theorem hz_hzDagger_hz_apply (g : cliffordSmoothFun (n + n)) :
    (𝒮).hz ((𝒮).hzDagger ((𝒮).hz g)) = (𝒮).hz ((𝒮).hNormSq g) := by
  have e : (𝒮).hz * (𝒮).hNormSq = (𝒮).hz * (𝒮).hzDagger * (𝒮).hz := by
    rw [← (𝒮).hz_mul_hzDagger_add, mul_add, ← mul_assoc, (𝒮).hz_mul_hz, zero_mul, zero_add,
      mul_assoc]
  exact (LinearMap.congr_fun e g).symm

/-- `z† z z† = |z|² z†`. -/
private theorem hzDagger_hz_hzDagger_apply (g : cliffordSmoothFun (n + n)) :
    (𝒮).hzDagger ((𝒮).hz ((𝒮).hzDagger g)) = (𝒮).hzDagger ((𝒮).hNormSq g) := by
  have e : (𝒮).hzDagger * (𝒮).hNormSq = (𝒮).hzDagger * (𝒮).hz * (𝒮).hzDagger := by
    rw [← (𝒮).hz_mul_hzDagger_add, mul_add, ← mul_assoc, ← mul_assoc,
      (𝒮).hzDagger_mul_hzDagger, zero_mul, add_zero]
  exact (LinearMap.congr_fun e g).symm

/-- **The low degree examples `H₃`** [BDeSS05c, §8, p. 12]: `H₃^{(1)} = (n + 1)z − ½ z z† z`,
`H₃^{(2)} = (n + 1)z† − ½ z† z z†`. -/
theorem hCliffordHermite_three :
    hCliffordHermiteOdd₁ n 1 = ((n : ℂ) + 1) • (𝒮).hz (smoothOneC (n + n)) -
      (1 / 2 : ℂ) • (𝒮).hz ((𝒮).hzDagger ((𝒮).hz (smoothOneC (n + n)))) ∧
    hCliffordHermiteOdd₂ n 1 = ((n : ℂ) + 1) • (𝒮).hzDagger (smoothOneC (n + n)) -
      (1 / 2 : ℂ) • (𝒮).hzDagger ((𝒮).hz ((𝒮).hzDagger (smoothOneC (n + n)))) := by
  obtain ⟨h1, h2, -, -⟩ := hCliffordHermite_laguerre_paper (n := n) 1
  have e : (𝒮).radOp (lagC n 1) (smoothOneC (n + n)) =
      ((n : ℂ) + 1) • smoothOneC (n + n) - (1 / 2 : ℂ) • (𝒮).hNormSq (smoothOneC (n + n)) := by
    rw [lagC_one, radOp_sub, LinearMap.sub_apply, radOp_C, radOp, aeval_X, halfNormSq,
      LinearMap.smul_apply, Complex.ofReal_natCast]
  rw [hz_hzDagger_hz_apply, hzDagger_hz_hzDagger_apply, h1, h2, e]
  constructor <;> simp only [map_sub, map_smul] <;> norm_num

/-- **The printed squares fail** [BDeSS05c, p. 13], `n ≥ 2`: `(∂_z − ½z†)² = 0 = (∂_z† − ½z)²`, so
"`H_{2p+2}^{(1)} = (−1)ᵖ(∂_z − ½z†)(∂_z − ½z†)[H_{2p}]`" and
"`H_{2p+2}^{(2)} = (−1)ᵖ(∂_z† − ½z)(∂_z† − ½z)[H_{2p}]`" would give `H₂^{(1)} = 0 = H₂^{(2)}`. -/
theorem hCliffordHermite_even_printed (hn : 2 ≤ n) :
    ¬ (∀ p, hCliffordHermiteEven₁ n p = ((-1 : ℂ) ^ p) • (((𝒮).gaussShift.hDirac * (𝒮).gaussShift.hDirac)
      ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n))))) ∧
    ¬ (∀ p, hCliffordHermiteEven₂ n p = ((-1 : ℂ) ^ p) •
      (((𝒮).gaussShift.hDiracDagger * (𝒮).gaussShift.hDiracDagger)
        ((((𝒮).gaussShift.dirac) ^ (2 * p)) (smoothOneC (n + n))))) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := h 0
    rw [(𝒮).gaussShift.hDirac_mul_hDirac, LinearMap.zero_apply, smul_zero] at h0
    exact gaussPair_even₁_zero_even₂_zero_ne_zero hn (by rw [h0, gaussPair_zero_left])
  · have h0 := h 0
    rw [(𝒮).gaussShift.hDiracDagger_mul_hDiracDagger, LinearMap.zero_apply, smul_zero] at h0
    exact gaussPair_even₁_zero_even₂_zero_ne_zero hn (by rw [h0, gaussPair_zero_right])

/-- **The recalled Laguerre form with the sign `(−1)ˡ` fails** [BDeSS05c, §8, p. 11]:
`H_{2l}(x) = (−1)ˡ l! 2ˡ L_l^{m/2−1}(|x|²/2)` gives `−m` for `H_2(0) = m`. -/
theorem not_forall_cliffordHermite_printedLaguerre {m : ℕ} (hm : 1 ≤ m) :
    ¬ ∀ (l : ℕ) (x : EuclideanPoint m),
      cliffordPolynomialRealize m (cliffordHermite (2 * l) (CliffordPolynomial.ofClifford 1)) x =
        ((-1) ^ l * l.factorial * 2 ^ l *
          (generalizedLaguerre ((m : ℝ) / 2 - 1) l).eval (euclideanNormSq x / 2)) •
          (1 : EuclideanCliffordAlgebra m) := by
  intro h
  apply cliffordHermite_two_ne_printedLaguerre hm
  rw [h 1 0, cliffordPolynomialRealize_ofClifford_one]
  norm_num

end CliffordAnalysis
