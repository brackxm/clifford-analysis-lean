/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianRadialLaguerre
public import ClassicalAnalysis.DiracWeyl.HermitianDiracWeylFourier

/-!
# The generalized Hermitean Clifford–Hermite polynomials

[BDeSDeSS09, §4]: in a Dirac–Weyl system on `ℝ^{2n}` acting on a module `M`, the Gaussian shift
`∂ⱼ ↦ ∂ⱼ − xⱼ` turns the Rodrigues formula (12)
`D_s(∂_z, ∂_z†)(e^{−|z|²/2} P_{k,ℓ}) = H_{s,k,ℓ} e^{−|z|²/2} P_{k,ℓ}` into `D_s(∂'_z, ∂'_z†) P_{k,ℓ} = H_{s,k,ℓ} P_{k,ℓ}`,
`∂'_z = ∂_z − ½z†`, `∂'_z† = ∂_z† − ½z`. On an `h`-spherical monogenic `v` of degree `(k, ℓ)`
(`IsHSphericalMonogenic`: `∂_z v = ∂_z† v = 0`, `E_z v = k v`, `E_{z†} v = ℓ v`) and with `M = ½|z|²`
(`radOp`), `N = n + k + ℓ`:

* `hDiracDagger_radOp_hsm`, …, `hEulerDagger_radOp_hsm` — `∂_z† a(M) v = ½ z a′(M) v`,
  `E_z a(M) v = (X a′)(M) v + k a(M) v`, …;
* `gaussShift_hDirac_hz_radOp_hsm`, `gaussShift_hDiracDagger_hzDagger_radOp_hsm` — the even types out
  of the odd ones: `∂'_z(z a v) = (β + k) a v + z†z b v`, `∂'_z†(z† a v) = (n − β + ℓ) a v + z z† b v`,
  `b = ½(a′ − a)`;
* `gaussShift_hDiracDagger_even_radOp_hsm`, `gaussShift_hDirac_even_radOp_hsm` — back:
  `∂'_z†((β + k) a v + z†z b v) = z c v`, `c = (N + 1)b + X b′ − X b` (`stepPoly N`);
* the four types as operators `H·` (`ghcOdd₁`, `ghcOdd₂`, `ghcEven₁`, `ghcEven₂`): left
  multiplications by `(−1)ᵖ(−½) z H̃_{2p,k+ℓ}`, `(−1)ᵖ(−½) z† H̃_{2p,k+ℓ}`,
  `z†z K_{2p,k+ℓ} + (−1)^{p+1}½(β + k)H̃_{2p,k+ℓ}`, `z z† K_{2p,k+ℓ} + (−1)^{p+1}½(n − β + ℓ)H̃_{2p,k+ℓ}`,
  `H̃_{2p,k+ℓ} = 2ᵖ p! L_p^N(M)`, `K_{2p,k+ℓ} = (−1)ᵖ 2^{p−2} p! L_p^{N+1}(M)`; and the generalized
  Clifford–Hermite polynomials `H_{2p,k+ℓ}(X) = 2ᵖ p! L_p^{N−1}(M)`, `H_{2p+1,k+ℓ}(X) = X H̃_{2p,k+ℓ}`,
  `H_{2p+1,k+ℓ}(X|) = X| H̃_{2p,k+ℓ}` (`gchpEven`, `gchpOdd`, `gchpOddTw`);
* `ghc_rodrigues` — **(12)** with Propositions 2 and 6: `D_s(∂'_z, ∂'_z†) v = H_{s,k,ℓ} v`;
* `gaussShift_laplacian_pow_hsm` — `Δ'ᵖ v = (−1)ᵖ H_{2p,k+ℓ}(X) v`, and `gaussShift_dirac_pow_hsm`,
  `gaussShift_dirac_pow_odd_hsm` — **(1), (7)** in dimension `2n`: `(X − ∂_X)ˢ` on `v`;
* Propositions 1, 3, 5, 7 and Remark 2 on a constant vacuum `u` (`∂ₐ u = 0`), the polynomials themselves
  (`ghc_proposition_1`, …); Propositions 4, 8, 9 on `v` (`ghc_recurrence`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}

/-! ## The polynomials as multiplication operators -/

section Defs

variable (S : DiracWeylSystem (Module.End ℂ M) (n + n))

/-- **`H_{2p+1,k,ℓ}^{(1)} = (−1)ᵖ(−½) z H̃_{2p,k+ℓ}`** (Propositions 1–2), `H̃_{2p,k+ℓ} = 2ᵖ p! L_p^{n+k+ℓ}(½|z|²)`,
as the multiplication operator. -/
def ghcOdd₁ (k ℓ p : ℕ) : Module.End ℂ M :=
  ((-1 : ℂ) ^ p * (-1 / 2)) • (S.hz * S.radOp (hTildePoly (n + k + ℓ) p))

/-- **`H_{2p+1,k,ℓ}^{(2)} = (−1)ᵖ(−½) z† H̃_{2p,k+ℓ}`**. -/
def ghcOdd₂ (k ℓ p : ℕ) : Module.End ℂ M :=
  ((-1 : ℂ) ^ p * (-1 / 2)) • (S.hzDagger * S.radOp (hTildePoly (n + k + ℓ) p))

/-- **`H_{2p+2,k,ℓ}^{(3)} = z†z K_{2p,k+ℓ} + (−1)^{p+1}½ (β + k) H̃_{2p,k+ℓ}`** (Remark 2),
`K_{2p,k+ℓ} = (−1)ᵖ 2^{p−2} p! L_p^{n+k+ℓ+1}(½|z|²)`. -/
def ghcEven₁ (k ℓ p : ℕ) : Module.End ℂ M :=
  S.hzDagger * S.hz * S.radOp (kTildePoly (n + k + ℓ) p) +
    ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • ((S.spinEuler + (k : Module.End ℂ M)) * S.radOp (hTildePoly (n + k + ℓ) p))

/-- **`H_{2p+2,k,ℓ}^{(4)} = z z† K_{2p,k+ℓ} + (−1)^{p+1}½ (n − β + ℓ) H̃_{2p,k+ℓ}`** (Remark 2). -/
def ghcEven₂ (k ℓ p : ℕ) : Module.End ℂ M :=
  S.hz * S.hzDagger * S.radOp (kTildePoly (n + k + ℓ) p) +
    ((-1 : ℂ) ^ (p + 1) * (1 / 2)) •
      (((n : Module.End ℂ M) - S.spinEuler + (ℓ : Module.End ℂ M)) * S.radOp (hTildePoly (n + k + ℓ) p))

/-- **The generalized Clifford–Hermite polynomial `H_{2p,κ}(X) = 2ᵖ p! L_p^{m/2+κ−1}(½|X|²)`**, (7), in
dimension `m = 2n` with `N = n + κ`. -/
def gchpEven (N p : ℕ) : Module.End ℂ M :=
  S.radOp (C ((2 : ℂ) ^ p * p.factorial) * lagC ((N : ℝ) - 1) p)

/-- **`H_{2p+1,κ}(X) = X H̃_{2p,κ}`**, (7), `H̃_{2p,κ} = 2ᵖ p! L_p^{m/2+κ}(½|X|²)`, `N = n + κ`. -/
def gchpOdd (N p : ℕ) : Module.End ℂ M := S.pos * S.radOp (hTildePoly N p)

/-- **`H_{2p+1,κ}(X|) = X| H̃_{2p,κ}`**, the polynomial of (7) at the twisted vector `X| = J[X]`. -/
def gchpOddTw (N p : ℕ) : Module.End ℂ M := S.twistedPos * S.radOp (hTildePoly N p)

end Defs

variable {S : DiracWeylSystem (Module.End ℂ M) (n + n)}

private theorem radOp_stepPoly_apply_gen (N : ℕ) (a : ℂ[X]) (v : M) :
    S.radOp (stepPoly N a) v = ((N : ℂ) + 1) • S.radOp (kPoly a) v +
      S.radOp (X * derivative (kPoly a)) v - S.radOp (X * kPoly a) v := by
  rw [stepPoly, radOp_sub, radOp_add, radOp_C_mul]
  rfl

/-! ## On an `h`-spherical monogenic -/

section HVacuum

variable {v : M} {k ℓ : ℕ} (hv : S.IsHSphericalMonogenic v k ℓ)
include hv

private theorem hDirac_hsm : S.hDirac v = 0 := hv.dirac

private theorem hDiracDagger_hsm : S.hDiracDagger v = 0 := hv.diracDagger

private theorem hEuler_hsm : S.hEuler v = (k : ℂ) • v := hv.euler

private theorem hEulerDagger_hsm : S.hEulerDagger v = (ℓ : ℂ) • v := hv.eulerDagger

/-- **`∂_z† a(M) v = ½ z a′(M) v`**. -/
theorem hDiracDagger_radOp_hsm (a : ℂ[X]) :
    S.hDiracDagger (S.radOp a v) = (1 / 2 : ℂ) • S.hz (S.radOp (derivative a) v) := by
  have := LinearMap.congr_fun (S.hDiracDagger_mul_radOp a) v
  simpa [hDiracDagger_hsm hv] using this

/-- **`∂_z a(M) v = ½ z† a′(M) v`**. -/
theorem hDirac_radOp_hsm (a : ℂ[X]) :
    S.hDirac (S.radOp a v) = (1 / 2 : ℂ) • S.hzDagger (S.radOp (derivative a) v) := by
  have := LinearMap.congr_fun (S.hDirac_mul_radOp a) v
  simpa [hDirac_hsm hv] using this

/-- **`E_z a(M) v = (X a′)(M) v + k a(M) v`**. -/
theorem hEuler_radOp_hsm (a : ℂ[X]) :
    S.hEuler (S.radOp a v) = S.radOp (X * derivative a) v + (k : ℂ) • S.radOp a v := by
  have := LinearMap.congr_fun (S.hEuler_mul_radOp a) v
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hEuler_hsm hv, map_smul] at this
  rw [this, add_comm]

/-- **`E_{z†} a(M) v = (X a′)(M) v + ℓ a(M) v`**. -/
theorem hEulerDagger_radOp_hsm (a : ℂ[X]) :
    S.hEulerDagger (S.radOp a v) = S.radOp (X * derivative a) v + (ℓ : ℂ) • S.radOp a v := by
  have := LinearMap.congr_fun (S.hEulerDagger_mul_radOp a) v
  simp only [LinearMap.add_apply, mul_apply_eq_comp, hEulerDagger_hsm hv, map_smul] at this
  rw [this, add_comm]

/-- **The even type out of type I**: `(∂_z − ½z†)(z a(M) v) = (β + k) a(M) v + z†z b(M) v`,
`b = ½(a′ − a)`. -/
theorem gaussShift_hDirac_hz_radOp_hsm (a : ℂ[X]) :
    S.gaussShift.hDirac (S.hz (S.radOp a v)) =
      S.spinEuler (S.radOp a v) + (k : ℂ) • S.radOp a v + S.hzDagger (S.hz (S.radOp (kPoly a) v)) := by
  have e1 := LinearMap.congr_fun S.hz_mul_hDirac_add (S.radOp a v)
  have e2 := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (derivative a) v)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at e1 e2
  rw [hDirac_radOp_hsm hv, hEuler_radOp_hsm hv, map_smul] at e1
  rw [hNormSq_radOp] at e2
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, radOp_kPoly_apply,
    map_smul, map_smul, map_sub, map_sub]
  have e3 : S.hDirac (S.hz (S.radOp a v)) = S.spinEuler (S.radOp a v) +
      (S.radOp (X * derivative a) v + (k : ℂ) • S.radOp a v) -
        (1 / 2 : ℂ) • S.hz (S.hzDagger (S.radOp (derivative a) v)) := by
    rw [← e1]; abel
  rw [e3]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • e2

/-- **The even type out of type II**: `(∂_z† − ½z)(z† a(M) v) = (n − β + ℓ) a(M) v + z z† b(M) v`. -/
theorem gaussShift_hDiracDagger_hzDagger_radOp_hsm (a : ℂ[X]) :
    S.gaussShift.hDiracDagger (S.hzDagger (S.radOp a v)) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) + (ℓ : ℂ) • S.radOp a v +
        S.hz (S.hzDagger (S.radOp (kPoly a) v)) := by
  have e1 := LinearMap.congr_fun S.hzDagger_mul_hDiracDagger_add (S.radOp a v)
  have e2 := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (derivative a) v)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at e1 e2
  rw [hDiracDagger_radOp_hsm hv, hEulerDagger_radOp_hsm hv, map_smul] at e1
  rw [hNormSq_radOp] at e2
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, radOp_kPoly_apply,
    map_smul, map_smul, map_sub, map_sub]
  have e3 : S.hDiracDagger (S.hzDagger (S.radOp a v)) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) +
        (S.radOp (X * derivative a) v + (ℓ : ℂ) • S.radOp a v) -
        (1 / 2 : ℂ) • S.hzDagger (S.hz (S.radOp (derivative a) v)) := by
    rw [← e1]; abel
  rw [e3]
  linear_combination (norm := module) (-(1 / 2 : ℂ)) • e2

/-- **The odd type out of type III**: `(∂_z† − ½z)((β + k) a(M) v + z†z b(M) v) = z c(M) v`,
`b = ½(a′ − a)`, `c = (N + 1)b + X b′ − X b`, `N = n + k + ℓ`. -/
theorem gaussShift_hDiracDagger_even_radOp_hsm (a : ℂ[X]) :
    S.gaussShift.hDiracDagger (S.spinEuler (S.radOp a v) + (k : ℂ) • S.radOp a v +
        S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      S.hz (S.radOp (stepPoly (n + k + ℓ) a) v) := by
  have hu := radOp_kPoly_apply (S := S) (v := v) a
  have h1 : S.hDiracDagger (S.spinEuler (S.radOp a v)) =
      (1 / 2 : ℂ) • S.hz (S.spinEuler (S.radOp (derivative a) v)) := by
    have := LinearMap.congr_fun S.spinEuler_mul_hDiracDagger (S.radOp a v)
    have h3 := LinearMap.congr_fun S.spinEuler_mul_hz (S.radOp (derivative a) v)
    simp only [mul_apply_eq_comp, LinearMap.sub_apply] at this h3
    rw [hDiracDagger_radOp_hsm hv, map_smul, h3] at this
    linear_combination (norm := module) (-1 : ℂ) • this
  have h2 : S.hDiracDagger (S.hzDagger (S.hz (S.radOp (kPoly a) v))) =
      ((n : Module.End ℂ M) - S.spinEuler) (S.hz (S.radOp (kPoly a) v)) +
        S.hz (S.radOp (X * derivative (kPoly a)) v + (ℓ : ℂ) • S.radOp (kPoly a) v) := by
    have e := LinearMap.congr_fun S.hzDagger_mul_hDiracDagger_add (S.hz (S.radOp (kPoly a) v))
    have e5 := LinearMap.congr_fun S.hz_mul_hDiracDagger_add (S.radOp (kPoly a) v)
    have e8 := LinearMap.congr_fun S.hEulerDagger_mul_hz (S.radOp (kPoly a) v)
    have e7 := LinearMap.congr_fun S.hz_mul_hz (S.radOp (derivative (kPoly a)) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e5 e8 e7
    rw [hDiracDagger_radOp_hsm hv, map_smul, e7, smul_zero, zero_add] at e5
    rw [e5, map_zero, zero_add, e8, hEulerDagger_radOp_hsm hv] at e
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
  have h6 : S.hDiracDagger (S.radOp a v) = (1 / 2 : ℂ) • S.hz (S.radOp (derivative a) v) :=
    hDiracDagger_radOp_hsm hv a
  simp only [mul_apply_eq_comp, LinearMap.sub_apply] at h5
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_add, map_add,
    map_add, map_smul, map_smul, h1, h2, h6, h4, radOp_stepPoly_apply_gen, map_sub, map_add, map_smul,
    LinearMap.sub_apply, natCast_apply_eq_smul, h5, hu]
  simp only [map_smul, map_sub, map_add]
  push_cast
  module

/-- **The odd type out of type IV**: `(∂_z − ½z†)((n − β + ℓ) a(M) v + z z† b(M) v) = z† c(M) v`. -/
theorem gaussShift_hDirac_even_radOp_hsm (a : ℂ[X]) :
    S.gaussShift.hDirac (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v) + (ℓ : ℂ) • S.radOp a v +
      S.hz (S.hzDagger (S.radOp (kPoly a) v))) = S.hzDagger (S.radOp (stepPoly (n + k + ℓ) a) v) := by
  have hu := radOp_kPoly_apply (S := S) (v := v) a
  have h1 : S.hDirac (((n : Module.End ℂ M) - S.spinEuler) (S.radOp a v)) =
      (1 / 2 : ℂ) • S.hzDagger (((n : Module.End ℂ M) - S.spinEuler) (S.radOp (derivative a) v)) := by
    have := LinearMap.congr_fun S.spinEuler_mul_hDirac (S.radOp a v)
    have h3 := LinearMap.congr_fun S.spinEuler_mul_hzDagger (S.radOp (derivative a) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply] at this h3
    rw [hDirac_radOp_hsm hv, map_smul, h3] at this
    simp only [LinearMap.sub_apply, map_sub, natCast_apply_eq_smul, map_nsmul, hDirac_radOp_hsm hv]
    linear_combination (norm := module) (1 : ℂ) • this
  have h2 : S.hDirac (S.hz (S.hzDagger (S.radOp (kPoly a) v))) =
      S.spinEuler (S.hzDagger (S.radOp (kPoly a) v)) +
        S.hzDagger (S.radOp (X * derivative (kPoly a)) v + (k : ℂ) • S.radOp (kPoly a) v) := by
    have e := LinearMap.congr_fun S.hz_mul_hDirac_add (S.hzDagger (S.radOp (kPoly a) v))
    have e5 := LinearMap.congr_fun S.hzDagger_mul_hDirac_add (S.radOp (kPoly a) v)
    have e8 := LinearMap.congr_fun S.hEuler_mul_hzDagger (S.radOp (kPoly a) v)
    have e7 := LinearMap.congr_fun S.hzDagger_mul_hzDagger (S.radOp (derivative (kPoly a)) v)
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.zero_apply] at e e5 e8 e7
    rw [hDirac_radOp_hsm hv, map_smul, e7, smul_zero, zero_add] at e5
    rw [e5, map_zero, zero_add, e8, hEuler_radOp_hsm hv] at e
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
  have h6 : S.hDirac (S.radOp a v) = (1 / 2 : ℂ) • S.hzDagger (S.radOp (derivative a) v) :=
    hDirac_radOp_hsm hv a
  simp only [mul_apply_eq_comp, LinearMap.add_apply] at h5
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, map_add, map_add, map_add, map_add,
    map_smul, map_smul, h1, h2, h6, h4, radOp_stepPoly_apply_gen, map_sub, map_add, map_smul, h5, hu]
  simp only [LinearMap.sub_apply, map_sub, map_add, natCast_apply_eq_smul, map_nsmul, map_smul]
  push_cast
  module

omit hv in
private theorem radOp_oddPoly_apply_gen (N p : ℕ) (w : M) :
    S.radOp (oddPoly N p) w = ((-1 : ℂ) ^ p * (-1 / 2)) • S.radOp (hTildePoly N p) w := by
  rw [oddPoly, radOp_C_mul]; rfl

/-- The odd types on `v`: `(∂_z† − ½z)Δ'ᵖ v = z c_p(M) v`, `(∂_z − ½z†)Δ'ᵖ v = z† c_p(M) v`,
`c_p = (−1)ᵖ(−½)H̃_{2p,k+ℓ}`. -/
private theorem ghc_odd_aux (p : ℕ) :
    (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      S.hz (S.radOp (oddPoly (n + k + ℓ) p) v) ∧
    (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      S.hzDagger (S.radOp (oddPoly (n + k + ℓ) p) v) := by
  induction p with
  | zero =>
    have e : oddPoly (n + k + ℓ) 0 = C (-1 / 2 : ℂ) := by simp [oddPoly, hTildePoly, lagC]
    simp only [pow_zero, mul_one, e, radOp_C, map_smul, gaussShift_hDiracDagger,
      gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, hDiracDagger_hsm hv,
      hDirac_hsm hv, zero_sub]
    exact ⟨by module, by module⟩
  | succ p ih =>
    have h1 := LinearMap.congr_fun (S.gaussShift.hDiracDagger_mul_laplacian_pow_succ' p) v
    have h2 := LinearMap.congr_fun (S.gaussShift.hDirac_mul_laplacian_pow_succ' p) v
    simp only [LinearMap.smul_apply, mul_apply_eq_comp] at h1 h2
    simp only [mul_apply_eq_comp] at ih
    rw [ih.1, gaussShift_hDirac_hz_radOp_hsm hv, gaussShift_hDiracDagger_even_radOp_hsm hv] at h1
    rw [ih.2, gaussShift_hDiracDagger_hzDagger_radOp_hsm hv, gaussShift_hDirac_even_radOp_hsm hv] at h2
    simp only [mul_apply_eq_comp]
    rw [h1, h2, ← stepPoly_oddPoly, radOp_C_mul, LinearMap.smul_apply]
    simp only [map_smul, and_self]

/-- **(12)** [BDeSDeSS09, §4], with **Propositions 2 and 6**: the Rodrigues formulae
`D_s(∂'_z, ∂'_z†) v = H_{s,k,ℓ} v` on an `h`-spherical monogenic `v` of degree `(k, ℓ)`,
`D_{2p+1}^{(1)} = ∂_z†Δᵖ`, `D_{2p+1}^{(2)} = ∂_zΔᵖ`, `D_{2p+2}^{(3)} = ∂_z∂_z†Δᵖ`, `D_{2p+2}^{(4)} = ∂_z†∂_zΔᵖ`
(Gaussian shifted). -/
theorem ghc_rodrigues (p : ℕ) :
    (S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v = S.ghcOdd₁ k ℓ p v ∧
    (S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v = S.ghcOdd₂ k ℓ p v ∧
    (S.gaussShift.hDirac * S.gaussShift.hDiracDagger * S.gaussShift.laplacian ^ p) v =
      S.ghcEven₁ k ℓ p v ∧
    (S.gaussShift.hDiracDagger * S.gaussShift.hDirac * S.gaussShift.laplacian ^ p) v =
      S.ghcEven₂ k ℓ p v := by
  obtain ⟨o1, o2⟩ := ghc_odd_aux hv p
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [o1, radOp_oddPoly_apply_gen, map_smul, ghcOdd₁, LinearMap.smul_apply, mul_apply_eq_comp]
  · rw [o2, radOp_oddPoly_apply_gen, map_smul, ghcOdd₂, LinearMap.smul_apply, mul_apply_eq_comp]
  · simp only [mul_assoc, mul_apply_eq_comp] at o1 ⊢
    rw [o1, gaussShift_hDirac_hz_radOp_hsm hv, kPoly_oddPoly, radOp_oddPoly_apply_gen, ghcEven₁]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_smul,
      natCast_apply_eq_smul]
    rw [show (-1 : ℂ) ^ (p + 1) * (1 / 2) = (-1 : ℂ) ^ p * (-1 / 2) by ring]
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    module
  · simp only [mul_assoc, mul_apply_eq_comp] at o2 ⊢
    rw [o2, gaussShift_hDiracDagger_hzDagger_radOp_hsm hv, kPoly_oddPoly, radOp_oddPoly_apply_gen,
      ghcEven₂]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      map_smul, natCast_apply_eq_smul]
    rw [show (-1 : ℂ) ^ (p + 1) * (1 / 2) = (-1 : ℂ) ^ p * (-1 / 2) by ring]
    simp only [← Nat.cast_smul_eq_nsmul ℂ]
    module

end HVacuum

/-! ## The polynomials themselves -/

section Algebra

variable (S) (k ℓ p : ℕ) (w : M)

/-- **Proposition 2** [BDeSDeSS09, §4.1.2]: `H_{2p+1,k,ℓ}^{(1)} = (−1)^{p−1} 2^{p−1} p! z L_p^{n+k+ℓ}(½|z|²)` and
`H_{2p+1,k,ℓ}^{(2)} = (−1)^{p−1} 2^{p−1} p! z† L_p^{n+k+ℓ}(½|z|²)`, `(−1)^{p−1}2^{p−1} = (−1)^{p+1}2ᵖ/2`. -/
theorem ghc_proposition_2 :
    S.ghcOdd₁ k ℓ p w = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      S.hz (S.radOp (lagC (n + k + ℓ : ℕ) p) w) ∧
    S.ghcOdd₂ k ℓ p w = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      S.hzDagger (S.radOp (lagC (n + k + ℓ : ℕ) p) w) := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [ghcOdd₁, ghcOdd₂, hTildePoly, radOp_C_mul, LinearMap.smul_apply, mul_apply_eq_comp,
      map_smul, smul_smul]
    congr 1
    ring

/-- **Proposition 6** [BDeSDeSS09, §4.2.2]: `H_{2p+2,k,ℓ}^{(3)} = (−1)^{p−1}2^{p−1}p! ((β + k)L_p^N − ½ z†z L_p^{N+1})`,
`H_{2p+2,k,ℓ}^{(4)} = (−1)^{p−1}2^{p−1}p! ((n − β + ℓ)L_p^N − ½ z z† L_p^{N+1})`, at `½|z|²`, `N = n + k + ℓ`. -/
theorem ghc_proposition_6 :
    S.ghcEven₁ k ℓ p w = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      ((S.spinEuler + (k : Module.End ℂ M)) (S.radOp (lagC (n + k + ℓ : ℕ) p) w) -
        (1 / 2 : ℂ) • S.hzDagger (S.hz (S.radOp (lagC ((n + k + ℓ : ℕ) + 1) p) w))) ∧
    S.ghcEven₂ k ℓ p w = ((-1 : ℂ) ^ (p + 1) * 2 ^ p * p.factorial / 2) •
      (((n : Module.End ℂ M) - S.spinEuler + (ℓ : Module.End ℂ M)) (S.radOp (lagC (n + k + ℓ : ℕ) p) w) -
        (1 / 2 : ℂ) • S.hz (S.hzDagger (S.radOp (lagC ((n + k + ℓ : ℕ) + 1) p) w))) := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [ghcEven₁, ghcEven₂, kTildePoly, hTildePoly, radOp_C_mul, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp, map_smul, smul_sub, smul_smul]
    rw [pow_succ]
    module

/-- **Proposition 3** [BDeSDeSS09, §4.1.3]: `(−1)^{p+1}½ H_{2p+1,k+ℓ}(X) = H^{(1)} − H^{(2)}`,
`(−1)^{p+1}(i/2) H_{2p+1,k+ℓ}(X|) = H^{(1)} + H^{(2)}`, and so
`H^{(1)} = (−1)^{p+1}¼ (H_{2p+1,k+ℓ}(X) + i H_{2p+1,k+ℓ}(X|))`,
`H^{(2)} = (−1)^{p+1}¼ (−H_{2p+1,k+ℓ}(X) + i H_{2p+1,k+ℓ}(X|))`. -/
theorem ghc_proposition_3 :
    S.ghcOdd₁ k ℓ p w - S.ghcOdd₂ k ℓ p w =
      ((-1 : ℂ) ^ (p + 1) / 2) • S.gchpOdd (n + k + ℓ) p w ∧
    S.ghcOdd₁ k ℓ p w + S.ghcOdd₂ k ℓ p w =
      ((-1 : ℂ) ^ (p + 1) * Complex.I / 2) • S.gchpOddTw (n + k + ℓ) p w ∧
    S.ghcOdd₁ k ℓ p w = ((-1 : ℂ) ^ (p + 1) / 4) •
      (S.gchpOdd (n + k + ℓ) p w + Complex.I • S.gchpOddTw (n + k + ℓ) p w) ∧
    S.ghcOdd₂ k ℓ p w = ((-1 : ℂ) ^ (p + 1) / 4) •
      (-S.gchpOdd (n + k + ℓ) p w + Complex.I • S.gchpOddTw (n + k + ℓ) p w) := by
  simp only [ghcOdd₁, ghcOdd₂, gchpOdd, gchpOddTw, S.pos_eq, S.twistedPos_eq, LinearMap.smul_apply,
    mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.add_apply, pow_succ]
  have hI : ∀ c : ℂ, c * (Complex.I * -Complex.I) = c := fun c => by
    rw [mul_neg, ← sq, Complex.I_sq, neg_neg, mul_one]
  refine ⟨by module, ?_, ?_, ?_⟩
  · simp only [smul_add, smul_smul]
    rw [show (-1 : ℂ) ^ p * -1 * Complex.I / 2 * -Complex.I =
      (-1) ^ p * -1 / 2 * (Complex.I * -Complex.I) by ring, hI]
    module
  · simp only [smul_add, smul_sub, smul_smul]
    rw [show (-1 : ℂ) ^ p * -1 / 4 * (Complex.I * -Complex.I) = (-1) ^ p * -1 / 4 by rw [hI]]
    module
  · simp only [smul_add, smul_sub, smul_neg, smul_smul]
    rw [show (-1 : ℂ) ^ p * -1 / 4 * (Complex.I * -Complex.I) = (-1) ^ p * -1 / 4 by rw [hI]]
    module

/-- **Proposition 7** [BDeSDeSS09, §4.2.3]: `(−1)^{p+1}¼ H_{2p+2,k+ℓ}(X) = H_{2p+2,k,ℓ}^{(3)} + H_{2p+2,k,ℓ}^{(4)}`. -/
theorem ghc_proposition_7 :
    S.ghcEven₁ k ℓ p w + S.ghcEven₂ k ℓ p w =
      ((-1 : ℂ) ^ (p + 1) / 4) • S.gchpEven (n + k + ℓ) (p + 1) w := by
  have hN := LinearMap.congr_fun S.hz_mul_hzDagger_add (S.radOp (kTildePoly (n + k + ℓ) p) w)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at hN
  have e : S.ghcEven₁ k ℓ p w + S.ghcEven₂ k ℓ p w =
      S.hNormSq (S.radOp (kTildePoly (n + k + ℓ) p) w) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2) * ((n + k + ℓ : ℕ) : ℂ)) •
          S.radOp (hTildePoly (n + k + ℓ) p) w := by
    rw [← hN, ghcEven₁, ghcEven₂]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    module
  rw [e, hNormSq_radOp, gchpEven]
  have key := lagC_mul_sub_X_mul_lagC ((n + k + ℓ : ℕ) : ℝ) p
  have hq : C ((2 : ℂ) ^ (p + 1) * ((p + 1).factorial : ℂ)) *
      lagC (((n + k + ℓ : ℕ) : ℝ) - 1) (p + 1) =
      C ((2 : ℂ) ^ p * p.factorial * 2) * (C (((n + k + ℓ : ℕ) : ℝ) : ℂ) * lagC (n + k + ℓ : ℕ) p -
        X * lagC (((n + k + ℓ : ℕ) : ℝ) + 1) p) := by
    rw [key, ← mul_assoc, ← C_mul]; congr 2; push_cast [Nat.factorial_succ]; ring
  rw [hq, kTildePoly, hTildePoly, mul_left_comm X (C _), mul_sub, radOp_sub]
  simp only [radOp_C_mul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul]
  push_cast
  rw [pow_succ]
  module

end Algebra

/-! ## Propositions 1 and 5: on a constant -/

private theorem kPoly_C_mul (c : ℂ) (a : ℂ[X]) : kPoly (C c * a) = C c * kPoly a := by
  rw [kPoly, kPoly, derivative_C_mul, ← mul_sub, mul_left_comm]

private theorem derivative_sub_gchp (N p : ℕ) :
    derivative (C ((2 : ℂ) ^ p * p.factorial) * lagC ((N : ℝ) - 1) p) -
        C ((2 : ℂ) ^ p * p.factorial) * lagC ((N : ℝ) - 1) p = -hTildePoly N p := by
  rw [derivative_C_mul, ← mul_sub, derivative_sub_lagC, sub_add_cancel, hTildePoly, mul_neg]

section Constant

variable {u : M} (hu : ∀ a, S.D a u = 0)
include hu

/-- `(∂_z† − ½z)[H_{2p,κ}(X)] = −½ z H̃_{2p,κ}` and `(∂_z − ½z†)[H_{2p,κ}(X)] = −½ z† H̃_{2p,κ}` on a constant. -/
private theorem gaussShift_gchpEven (N p : ℕ) :
    S.gaussShift.hDiracDagger (S.gchpEven N p u) =
      S.hz (S.radOp (C (-1 / 2 : ℂ) * hTildePoly N p) u) ∧
    S.gaussShift.hDirac (S.gchpEven N p u) =
      S.hzDagger (S.radOp (C (-1 / 2 : ℂ) * hTildePoly N p) u) := by
  refine ⟨?_, ?_⟩
  · rw [gchpEven, gaussShift_hDiracDagger_radOp hu, derivative_sub_gchp,
      show -hTildePoly N p = C (-1 : ℂ) * hTildePoly N p by simp, radOp_C_mul, LinearMap.smul_apply,
      map_smul, smul_smul, radOp_C_mul, LinearMap.smul_apply, map_smul]
    norm_num
  · rw [gchpEven, gaussShift_hDirac_radOp hu, derivative_sub_gchp,
      show -hTildePoly N p = C (-1 : ℂ) * hTildePoly N p by simp, radOp_C_mul, LinearMap.smul_apply,
      map_smul, smul_smul, radOp_C_mul, LinearMap.smul_apply, map_smul]
    norm_num

/-- **Proposition 1** [BDeSDeSS09, §4.1.1]: `H_{2p+1,k,ℓ}^{(1)} = (−1)ᵖ(−½z + ∂_z†)[H_{2p,k+ℓ}(X)] =
(−1)ᵖ(−½z)H̃_{2p,k+ℓ}(X)` and `H_{2p+1,k,ℓ}^{(2)} = (−1)ᵖ(−½z† + ∂_z)[H_{2p,k+ℓ}(X)] =
(−1)ᵖ(−½z†)H̃_{2p,k+ℓ}(X)`, the polynomials themselves (on the constant `u`). -/
theorem ghc_proposition_1 (k ℓ p : ℕ) :
    S.ghcOdd₁ k ℓ p u = ((-1 : ℂ) ^ p) • S.gaussShift.hDiracDagger (S.gchpEven (n + k + ℓ) p u) ∧
    S.ghcOdd₁ k ℓ p u =
      ((-1 : ℂ) ^ p) • ((-1 / 2 : ℂ) • S.hz (S.radOp (hTildePoly (n + k + ℓ) p) u)) ∧
    S.ghcOdd₂ k ℓ p u = ((-1 : ℂ) ^ p) • S.gaussShift.hDirac (S.gchpEven (n + k + ℓ) p u) ∧
    S.ghcOdd₂ k ℓ p u =
      ((-1 : ℂ) ^ p) • ((-1 / 2 : ℂ) • S.hzDagger (S.radOp (hTildePoly (n + k + ℓ) p) u)) := by
  obtain ⟨h1, h2⟩ := gaussShift_gchpEven hu (n + k + ℓ) p
  simp only [ghcOdd₁, ghcOdd₂, h1, h2, radOp_C_mul, LinearMap.smul_apply, mul_apply_eq_comp,
    map_smul, smul_smul]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- **Proposition 5** [BDeSDeSS09, §4.2.1]: `H_{2p+2,k,ℓ}^{(3)} = (−1)ᵖ(−½z† + ∂_z)(−½z + ∂_z†)[H_{2p,k+ℓ}(X)] +
(−1)^{p+1}½ k H̃_{2p,k+ℓ}(X)` and `H_{2p+2,k,ℓ}^{(4)} = (−1)ᵖ(−½z + ∂_z†)(−½z† + ∂_z)[H_{2p,k+ℓ}(X)] +
(−1)^{p+1}½ ℓ H̃_{2p,k+ℓ}(X)`, the polynomials themselves. -/
theorem ghc_proposition_5 (k ℓ p : ℕ) :
    S.ghcEven₁ k ℓ p u = ((-1 : ℂ) ^ p) •
        S.gaussShift.hDirac (S.gaussShift.hDiracDagger (S.gchpEven (n + k + ℓ) p u)) +
      ((-1 : ℂ) ^ (p + 1) / 2 * k) • S.radOp (hTildePoly (n + k + ℓ) p) u ∧
    S.ghcEven₂ k ℓ p u = ((-1 : ℂ) ^ p) •
        S.gaussShift.hDiracDagger (S.gaussShift.hDirac (S.gchpEven (n + k + ℓ) p u)) +
      ((-1 : ℂ) ^ (p + 1) / 2 * ℓ) • S.radOp (hTildePoly (n + k + ℓ) p) u := by
  obtain ⟨h1, h2⟩ := gaussShift_gchpEven hu (n + k + ℓ) p
  have hK : kPoly (C (-1 / 2 : ℂ) * hTildePoly (n + k + ℓ) p) =
      C ((-1 : ℂ) ^ p) * kTildePoly (n + k + ℓ) p := by
    rw [← kPoly_oddPoly, oddPoly, ← kPoly_C_mul, ← mul_assoc, ← C_mul, ← mul_assoc, ← mul_pow]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [h1, gaussShift_hDirac_hz_radOp hu, hK, ghcEven₁]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, radOp_C_mul, map_smul,
      natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_add, smul_smul]
    have e : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
    rw [e, one_smul, pow_succ]
    module
  · rw [h2, gaussShift_hDiracDagger_hzDagger_radOp hu, hK, ghcEven₂]
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      radOp_C_mul, map_smul, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_add, smul_sub, smul_smul]
    have e : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
    rw [e, one_smul, pow_succ]
    module

/-- A constant (`∂ₐ u = 0`) is an `h`-spherical monogenic of degree `(0, 0)`: for `k = ℓ = 0` the
generalized polynomials are those of [BDeSDeSS07]. -/
theorem isHSphericalMonogenic_of_D_eq_zero : S.IsHSphericalMonogenic u 0 0 where
  euler := by
    show S.hEuler u = _
    simp [hEuler, LinearMap.sum_apply, dz, hu]
  eulerDagger := by
    show S.hEulerDagger u = _
    simp [hEulerDagger, LinearMap.sum_apply, dzc, hu]
  dirac := by
    show S.hDirac u = _
    simp [hDirac, LinearMap.sum_apply, dz, hu]
  diracDagger := by
    show S.hDiracDagger u = _
    simp [hDiracDagger, LinearMap.sum_apply, dzc, hu]

end Constant

/-! ## The Euclidean polynomials, (1) and (7), and the recurrences on an `h`-spherical monogenic -/

section HVacuum'

variable {v : M} {k ℓ : ℕ} (hv : S.IsHSphericalMonogenic v k ℓ)
include hv

/-- **`Δ'ᵖ v = (−1)ᵖ H_{2p,k+ℓ}(X) v`**: the Rodrigues formula of the proof of Proposition 1,
`Δᵖ(e^{−|z|²/2}P_{k,ℓ}) = (−1)ᵖ ∂_X^{2p}(e^{−|X|²/2}P_{k+ℓ}) = (−1)ᵖ H_{2p,k+ℓ}(X) e^{−|X|²/2} P_{k,ℓ}`, from
`Δ'^{p+1} = 4(∂'_z∂'_z† + ∂'_z†∂'_z)Δ'ᵖ` and Proposition 7. -/
theorem gaussShift_laplacian_pow_hsm (p : ℕ) :
    (S.gaussShift.laplacian ^ p) v = ((-1 : ℂ) ^ p) • S.gchpEven (n + k + ℓ) p v := by
  rcases p with _ | p
  · simp [gchpEven, lagC, radOp]
  have h := LinearMap.congr_fun (S.gaussShift.hDirac_mul_hDiracDagger_add_mul_laplacian_pow p) v
  rw [LinearMap.add_apply, (ghc_rodrigues hv p).2.2.1, (ghc_rodrigues hv p).2.2.2,
    ghc_proposition_7, LinearMap.smul_apply] at h
  have e : (S.gaussShift.laplacian ^ (p + 1)) v =
      (4 : ℂ) • ((1 / 4 : ℂ) • (S.gaussShift.laplacian ^ (p + 1)) v) := by
    rw [smul_smul]; norm_num
  rw [e, ← h, smul_smul]
  congr 1
  ring

/-- **(1), (7)** [BDeSDeSS09, §2], in dimension `2n` on `v`: `(X − ∂_X)^{2p} v = (∂'_X)^{2p} v =
H_{2p,k+ℓ}(X) v = 2ᵖ p! L_p^{n+k+ℓ−1}(½|X|²) v`. -/
theorem gaussShift_dirac_pow_hsm (p : ℕ) :
    (S.gaussShift.dirac ^ (2 * p)) v = S.gchpEven (n + k + ℓ) p v := by
  rw [pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ, _root_.smul_pow, LinearMap.smul_apply,
    gaussShift_laplacian_pow_hsm hv, smul_smul, ← mul_pow]
  norm_num

/-- **(1), (7)** [BDeSDeSS09, §2], odd degree, in dimension `2n` on `v`: `(X − ∂_X)^{2p+1} v =
H_{2p+1,k+ℓ}(X) v = X H̃_{2p,k+ℓ} v`, and at the twisted vector
`(X| − ∂_{X|})^{2p+1} v = H_{2p+1,k+ℓ}(X|) v`. -/
theorem gaussShift_dirac_pow_odd_hsm (p : ℕ) :
    ((-S.gaussShift.dirac) ^ (2 * p + 1)) v = S.gchpOdd (n + k + ℓ) p v ∧
    ((-S.gaussShift.twistedDirac) ^ (2 * p + 1)) v = S.gchpOddTw (n + k + ℓ) p v := by
  obtain ⟨o1, o2, -, -⟩ := ghc_rodrigues hv p
  obtain ⟨d1, d2, -, -⟩ := ghc_proposition_3 S k ℓ p v
  have e : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  have hL : ∀ T : Module.End ℂ M, T * T = -S.gaussShift.laplacian →
      ((-T) ^ (2 * p + 1)) v = -((-1 : ℂ) ^ p • T ((S.gaussShift.laplacian ^ p) v)) := by
    intro T hT
    have h2 : (-T) ^ 2 = (-1 : ℂ) • S.gaussShift.laplacian := by rw [neg_sq, sq, hT, neg_one_smul]
    rw [pow_succ', pow_mul, h2, _root_.smul_pow, mul_apply_eq_comp, LinearMap.smul_apply,
      LinearMap.neg_apply, map_smul]
  refine ⟨?_, ?_⟩
  · rw [hL _ (dirac_mul_dirac _), S.gaussShift.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply,
      ← mul_apply_eq_comp, ← mul_apply_eq_comp, o1, o2, d1, smul_smul, smul_smul, ← neg_smul]
    rw [show -((-1 : ℂ) ^ p * 2 * ((-1) ^ (p + 1) / 2)) = 1 by linear_combination e, one_smul]
  · rw [hL _ (twistedDirac_mul_twistedDirac _), S.gaussShift.twistedDirac_eq, LinearMap.smul_apply,
      LinearMap.add_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp, o1, o2, d2, smul_smul,
      smul_smul, ← neg_smul]
    rw [show -((-1 : ℂ) ^ p * (-2 * Complex.I) * ((-1) ^ (p + 1) * Complex.I / 2)) = 1 by
      linear_combination e - ((-1 : ℂ) ^ p * (-1) ^ p) * Complex.I_sq, one_smul]

/-- **Proposition 9** [BDeSDeSS09, §4.2.5]: the even types out of the odd ones,
`H_{2p+2}^{(3)}P = (−½z† + ∂_z)[H_{2p+1}^{(1)}P]`, `H_{2p+2}^{(4)}P = (−½z + ∂_z†)[H_{2p+1}^{(2)}P]`, and
conversely `H_{2p+3}^{(1)}P = 4(−½z + ∂_z†)[H_{2p+2}^{(3)}P]`, `H_{2p+3}^{(2)}P = 4(−½z† + ∂_z)[H_{2p+2}^{(4)}P]`. -/
theorem ghc_proposition_9 (p : ℕ) :
    S.ghcEven₁ k ℓ p v = S.gaussShift.hDirac (S.ghcOdd₁ k ℓ p v) ∧
    S.ghcEven₂ k ℓ p v = S.gaussShift.hDiracDagger (S.ghcOdd₂ k ℓ p v) ∧
    S.ghcOdd₁ k ℓ (p + 1) v = (4 : ℂ) • S.gaussShift.hDiracDagger (S.ghcEven₁ k ℓ p v) ∧
    S.ghcOdd₂ k ℓ (p + 1) v = (4 : ℂ) • S.gaussShift.hDirac (S.ghcEven₂ k ℓ p v) := by
  obtain ⟨o1, o2, e1, e2⟩ := ghc_rodrigues hv p
  obtain ⟨o1', o2', -, -⟩ := ghc_rodrigues hv (p + 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← e1, ← o1, mul_assoc, mul_apply_eq_comp]
  · rw [← e2, ← o2, mul_assoc, mul_apply_eq_comp]
  · rw [← o1', ← e1, S.gaussShift.hDiracDagger_mul_laplacian_pow_succ, LinearMap.smul_apply,
      mul_apply_eq_comp]
  · rw [← o2', ← e2, S.gaussShift.hDirac_mul_laplacian_pow_succ, LinearMap.smul_apply,
      mul_apply_eq_comp]

private theorem gaussShift_hDiracDagger_hsm : S.gaussShift.hDiracDagger v = (-1 / 2 : ℂ) • S.hz v := by
  rw [gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply, hDiracDagger_hsm hv,
    zero_sub, ← neg_smul]; norm_num

private theorem gaussShift_hDirac_hsm : S.gaussShift.hDirac v = (-1 / 2 : ℂ) • S.hzDagger v := by
  rw [gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply, hDirac_hsm hv,
    zero_sub, ← neg_smul]; norm_num

/-- **Proposition 4** [BDeSDeSS09, §4.1.4]: `H_{2p+3}^{(1)}P = 4(−½z + ∂_z†)(−½z† + ∂_z)[H_{2p+1}^{(1)}P]`,
`H_{2p+3}^{(2)}P = 4(−½z† + ∂_z)(−½z + ∂_z†)[H_{2p+1}^{(2)}P]`, `H_1^{(1)}P = −½zP`, `H_1^{(2)}P = −½z†P`,
`H_{2p+1}^{(1)}P = 4ᵖ((−½z + ∂_z†)(−½z† + ∂_z))ᵖ[−½zP]` and
`H_{2p+1}^{(2)}P = 4ᵖ((−½z† + ∂_z)(−½z + ∂_z†))ᵖ[−½z†P]`. -/
theorem ghc_proposition_4 (p : ℕ) :
    S.ghcOdd₁ k ℓ (p + 1) v =
      (4 : ℂ) • S.gaussShift.hDiracDagger (S.gaussShift.hDirac (S.ghcOdd₁ k ℓ p v)) ∧
    S.ghcOdd₂ k ℓ (p + 1) v =
      (4 : ℂ) • S.gaussShift.hDirac (S.gaussShift.hDiracDagger (S.ghcOdd₂ k ℓ p v)) ∧
    S.ghcOdd₁ k ℓ 0 v = (-1 / 2 : ℂ) • S.hz v ∧ S.ghcOdd₂ k ℓ 0 v = (-1 / 2 : ℂ) • S.hzDagger v ∧
    S.ghcOdd₁ k ℓ p v = ((4 : ℂ) ^ p) •
      ((S.gaussShift.hDiracDagger * S.gaussShift.hDirac) ^ p) ((-1 / 2 : ℂ) • S.hz v) ∧
    S.ghcOdd₂ k ℓ p v = ((4 : ℂ) ^ p) •
      ((S.gaussShift.hDirac * S.gaussShift.hDiracDagger) ^ p) ((-1 / 2 : ℂ) • S.hzDagger v) := by
  obtain ⟨a1, a2, a3, a4⟩ := ghc_proposition_9 hv p
  obtain ⟨o1, o2, -, -⟩ := ghc_rodrigues hv p
  refine ⟨by rw [a3, a1], by rw [a4, a2], ?_, ?_, ?_, ?_⟩
  · simp [ghcOdd₁, hTildePoly, lagC, radOp]
  · simp [ghcOdd₂, hTildePoly, lagC, radOp]
  · rw [← o1, S.gaussShift.hDiracDagger_mul_laplacian_pow, LinearMap.smul_apply, mul_apply_eq_comp,
      gaussShift_hDiracDagger_hsm hv]
  · rw [← o2, S.gaussShift.hDirac_mul_laplacian_pow, LinearMap.smul_apply, mul_apply_eq_comp,
      gaussShift_hDirac_hsm hv]

/-- **Proposition 8** [BDeSDeSS09, §4.2.4]: `H_{2p+4}^{(3)}P = 4(−½z† + ∂_z)(−½z + ∂_z†)[H_{2p+2}^{(3)}P]`,
`H_{2p+4}^{(4)}P = 4(−½z + ∂_z†)(−½z† + ∂_z)[H_{2p+2}^{(4)}P]`,
`H_{2p+2}^{(3)}P = 4ᵖ((−½z† + ∂_z)(−½z + ∂_z†))ᵖ(−½z† + ∂_z)[−½zP]`,
`H_{2p+2}^{(4)}P = 4ᵖ((−½z + ∂_z†)(−½z† + ∂_z))ᵖ(−½z + ∂_z†)[−½z†P]`, and
`(−½z† + ∂_z)[−½zP] = (¼z†z − ½(β + k))P = H_2^{(3)}P`,
`(−½z + ∂_z†)[−½z†P] = (¼zz† − ½(n − β + ℓ))P = H_2^{(4)}P`. -/
theorem ghc_proposition_8 (p : ℕ) :
    S.ghcEven₁ k ℓ (p + 1) v =
      (4 : ℂ) • S.gaussShift.hDirac (S.gaussShift.hDiracDagger (S.ghcEven₁ k ℓ p v)) ∧
    S.ghcEven₂ k ℓ (p + 1) v =
      (4 : ℂ) • S.gaussShift.hDiracDagger (S.gaussShift.hDirac (S.ghcEven₂ k ℓ p v)) ∧
    S.ghcEven₁ k ℓ p v = ((4 : ℂ) ^ p) • ((S.gaussShift.hDirac * S.gaussShift.hDiracDagger) ^ p)
      (S.gaussShift.hDirac ((-1 / 2 : ℂ) • S.hz v)) ∧
    S.ghcEven₂ k ℓ p v = ((4 : ℂ) ^ p) • ((S.gaussShift.hDiracDagger * S.gaussShift.hDirac) ^ p)
      (S.gaussShift.hDiracDagger ((-1 / 2 : ℂ) • S.hzDagger v)) ∧
    S.gaussShift.hDirac ((-1 / 2 : ℂ) • S.hz v) =
      (1 / 4 : ℂ) • S.hzDagger (S.hz v) - (1 / 2 : ℂ) • (S.spinEuler v + (k : ℂ) • v) ∧
    S.gaussShift.hDirac ((-1 / 2 : ℂ) • S.hz v) = S.ghcEven₁ k ℓ 0 v ∧
    S.gaussShift.hDiracDagger ((-1 / 2 : ℂ) • S.hzDagger v) =
      (1 / 4 : ℂ) • S.hz (S.hzDagger v) -
        (1 / 2 : ℂ) • (((n : Module.End ℂ M) - S.spinEuler) v + (ℓ : ℂ) • v) ∧
    S.gaussShift.hDiracDagger ((-1 / 2 : ℂ) • S.hzDagger v) = S.ghcEven₂ k ℓ 0 v := by
  obtain ⟨a1, a2, a3, a4⟩ := ghc_proposition_9 hv p
  obtain ⟨b1, b2, -, -⟩ := ghc_proposition_9 hv (p + 1)
  obtain ⟨e0, f0, -, -⟩ := ghc_proposition_9 hv 0
  obtain ⟨-, -, z1, z2, -, -⟩ := ghc_proposition_4 hv 0
  obtain ⟨-, -, r1, r2⟩ := ghc_rodrigues hv p
  have hk : S.gaussShift.hDirac ((-1 / 2 : ℂ) • S.hz v) =
      (1 / 4 : ℂ) • S.hzDagger (S.hz v) - (1 / 2 : ℂ) • (S.spinEuler v + (k : ℂ) • v) := by
    have := gaussShift_hDirac_hz_radOp_hsm hv (C 1)
    simp only [radOp_C, one_smul, kPoly, derivative_C, zero_sub, mul_neg, mul_one, ← C_neg,
      ← C_mul] at this
    rw [map_smul, this]
    simp only [map_smul]
    module
  have hl : S.gaussShift.hDiracDagger ((-1 / 2 : ℂ) • S.hzDagger v) =
      (1 / 4 : ℂ) • S.hz (S.hzDagger v) -
        (1 / 2 : ℂ) • (((n : Module.End ℂ M) - S.spinEuler) v + (ℓ : ℂ) • v) := by
    have := gaussShift_hDiracDagger_hzDagger_radOp_hsm hv (C 1)
    simp only [radOp_C, one_smul, kPoly, derivative_C, zero_sub, mul_neg, mul_one, ← C_neg,
      ← C_mul] at this
    rw [map_smul, this]
    simp only [map_smul]
    module
  refine ⟨by rw [b1, a3, map_smul], by rw [b2, a4, map_smul], ?_, ?_,
    hk, by rw [e0, z1], hl, by rw [f0, z2]⟩
  · rw [← r1, S.gaussShift.hDirac_mul_hDiracDagger_mul_laplacian_pow, LinearMap.smul_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, gaussShift_hDiracDagger_hsm hv]
  · rw [← r2, S.gaussShift.hDiracDagger_mul_hDirac_mul_laplacian_pow, LinearMap.smul_apply,
      mul_apply_eq_comp, mul_apply_eq_comp, gaussShift_hDirac_hsm hv]

/-- **Remark 1** [BDeSDeSS09, §4.1.4]: `−½z + ∂_z†` and `−½z† + ∂_z` are creation operators, raising the
degree by one: `H_{2p+1}^{(1)} → H_{2p+2}^{(3)} → H_{2p+3}^{(1)}` and `H_{2p+1}^{(2)} → H_{2p+2}^{(4)} → H_{2p+3}^{(2)}`
(Proposition 9), starting from `H_0P = P`: `(−½z + ∂_z†)P = H_1^{(1)}P`, `(−½z† + ∂_z)P = H_1^{(2)}P`. -/
theorem ghc_remark_1 (p : ℕ) :
    S.gaussShift.hDiracDagger v = S.ghcOdd₁ k ℓ 0 v ∧ S.gaussShift.hDirac v = S.ghcOdd₂ k ℓ 0 v ∧
    S.gaussShift.hDirac (S.ghcOdd₁ k ℓ p v) = S.ghcEven₁ k ℓ p v ∧
    S.gaussShift.hDiracDagger (S.ghcEven₁ k ℓ p v) = (1 / 4 : ℂ) • S.ghcOdd₁ k ℓ (p + 1) v ∧
    S.gaussShift.hDiracDagger (S.ghcOdd₂ k ℓ p v) = S.ghcEven₂ k ℓ p v ∧
    S.gaussShift.hDirac (S.ghcEven₂ k ℓ p v) = (1 / 4 : ℂ) • S.ghcOdd₂ k ℓ (p + 1) v := by
  obtain ⟨a1, a2, a3, a4⟩ := ghc_proposition_9 hv p
  obtain ⟨-, -, z1, z2, -, -⟩ := ghc_proposition_4 hv 0
  refine ⟨by rw [z1, gaussShift_hDiracDagger_hsm hv], by rw [z2, gaussShift_hDirac_hsm hv],
    a1.symm, ?_, a2.symm, ?_⟩
  · rw [a3, smul_smul]; norm_num
  · rw [a4, smul_smul]; norm_num

/-- **[BDeSDeSS09, §3], p. 7**: a Hermitean inner spherical monogenic of degree `(k, ℓ)` is a Euclidean one of
degree `k + ℓ`, `∂_X v = 0 = ∂_{X|} v` and `E v = (k + ℓ) v`. -/
theorem IsHSphericalMonogenic.dirac_euler :
    S.dirac v = 0 ∧ S.twistedDirac v = 0 ∧ S.euler v = ((k + ℓ : ℕ) : ℂ) • v := by
  refine ⟨?_, ?_, ?_⟩
  · rw [S.dirac_eq, LinearMap.smul_apply, LinearMap.sub_apply, hDiracDagger_hsm hv, hDirac_hsm hv,
      sub_zero, smul_zero]
  · rw [S.twistedDirac_eq, LinearMap.smul_apply, LinearMap.add_apply, hDiracDagger_hsm hv, hDirac_hsm hv,
      add_zero, smul_zero]
  · rw [S.euler_eq_hEuler_add, LinearMap.add_apply, hEuler_hsm hv, hEulerDagger_hsm hv, ← add_smul]
    push_cast; rfl

end HVacuum'

/-! ## The Euclidean and twisted Dirac operators (§§5, 7, 8) -/

section Generic

variable {R : Type*} [Ring R] [Algebra ℂ R] (T : DiracWeylSystem R (n + n))

private theorem neg_one_pow_mul_self (p : ℕ) : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by
  rw [← mul_pow]; norm_num

/-- `∂_X^{2p+1} = 2(−1)ᵖ(∂_z† − ∂_z)Δᵖ`. -/
theorem dirac_pow_two_mul_add_one_eq (p : ℕ) :
    T.dirac ^ (2 * p + 1) = ((2 : ℂ) * (-1) ^ p) • ((T.hDiracDagger - T.hDirac) * T.laplacian ^ p) := by
  rw [pow_succ', pow_mul, sq, dirac_mul_dirac, ← neg_one_smul ℂ T.laplacian, _root_.smul_pow, mul_smul_comm,
    dirac_eq, smul_mul_assoc, smul_smul, mul_comm]

/-- `∂_{X|}^{2p+1} = −2i(−1)ᵖ(∂_z† + ∂_z)Δᵖ`. -/
theorem twistedDirac_pow_two_mul_add_one_eq (p : ℕ) :
    T.twistedDirac ^ (2 * p + 1) =
      ((-2 * Complex.I) * (-1) ^ p) • ((T.hDiracDagger + T.hDirac) * T.laplacian ^ p) := by
  rw [pow_succ', pow_mul, sq, twistedDirac_mul_twistedDirac, ← neg_one_smul ℂ T.laplacian, _root_.smul_pow,
    mul_smul_comm, twistedDirac_eq, smul_mul_assoc, smul_smul, mul_comm]

/-- `∂_X^{2p+2} = ∂_{X|}^{2p+2} = (−1)^{p+1}Δ^{p+1}`. -/
theorem dirac_pow_two_mul_add_two_eq (p : ℕ) :
    T.dirac ^ (2 * p + 2) = ((-1 : ℂ) ^ (p + 1)) • T.laplacian ^ (p + 1) ∧
      T.twistedDirac ^ (2 * p + 2) = ((-1 : ℂ) ^ (p + 1)) • T.laplacian ^ (p + 1) := by
  rw [show 2 * p + 2 = 2 * (p + 1) by ring, pow_mul T.dirac, pow_mul T.twistedDirac, sq, sq,
    dirac_mul_dirac, twistedDirac_mul_twistedDirac, ← neg_one_smul ℂ T.laplacian, _root_.smul_pow]
  exact ⟨rfl, rfl⟩

private theorem commute_hDirac_laplacian : T.hDirac * T.laplacian = T.laplacian * T.hDirac := by
  rw [laplacian_eq, mul_smul_comm, smul_mul_assoc]
  congr 1
  have h := T.hDirac_mul_hDirac
  simp only [mul_add, add_mul, ← mul_assoc, h, zero_mul]
  simp only [mul_assoc, h, mul_zero, add_zero, zero_add]

private theorem commute_hDiracDagger_laplacian :
    T.hDiracDagger * T.laplacian = T.laplacian * T.hDiracDagger := by
  rw [laplacian_eq, mul_smul_comm, smul_mul_assoc]
  congr 1
  have h := T.hDiracDagger_mul_hDiracDagger
  simp only [mul_add, add_mul, ← mul_assoc, h, zero_mul]
  simp only [mul_assoc, h, mul_zero, add_zero, zero_add]

/-- **[BDeSDeSS09, §5]**: `∂_z†Δᵖ = (−1)ᵖ¼(∂_X^{2p+1} + i∂_{X|}^{2p+1})` and
`∂_zΔᵖ = (−1)ᵖ¼(−∂_X^{2p+1} + i∂_{X|}^{2p+1})`. -/
theorem hDiracDagger_mul_laplacian_pow_eq_dirac (p : ℕ) :
    T.hDiracDagger * T.laplacian ^ p =
      ((-1 : ℂ) ^ p / 4) • (T.dirac ^ (2 * p + 1) + Complex.I • T.twistedDirac ^ (2 * p + 1)) ∧
    T.hDirac * T.laplacian ^ p =
      ((-1 : ℂ) ^ p / 4) • (-T.dirac ^ (2 * p + 1) + Complex.I • T.twistedDirac ^ (2 * p + 1)) := by
  have hI : Complex.I * (-2 * Complex.I) = 2 := by linear_combination (-2 : ℂ) * Complex.I_sq
  have e := neg_one_pow_mul_self p
  rw [dirac_pow_two_mul_add_one_eq, twistedDirac_pow_two_mul_add_one_eq, sub_mul, add_mul]
  have s1 : (-1 : ℂ) ^ p / 4 * (2 * (-1) ^ p) = 1 / 2 := by linear_combination (1 / 2 : ℂ) * e
  have s2 : (-1 : ℂ) ^ p / 4 * (Complex.I * (-2 * Complex.I * (-1) ^ p)) = 1 / 2 := by
    linear_combination ((-1 : ℂ) ^ p * (-1) ^ p / 4) * hI + (1 / 2 : ℂ) * e
  refine ⟨?_, ?_⟩ <;>
  · simp only [smul_add, smul_sub, smul_smul, neg_sub, s1, s2]
    module

/-- **[BDeSDeSS09, §7.2]**: `∂_z∂_z†Δᵖ = (−1)^{p+1}⅛(∂_X^{2p+2} + i∂_X^{2p+1}∂_{X|})` and
`∂_z†∂_zΔᵖ = (−1)^{p+1}⅛(∂_X^{2p+2} − i∂_X^{2p+1}∂_{X|})`. -/
theorem hDirac_mul_hDiracDagger_mul_laplacian_pow_eq_dirac (p : ℕ) :
    T.hDirac * T.hDiracDagger * T.laplacian ^ p = ((-1 : ℂ) ^ (p + 1) / 8) •
      (T.dirac ^ (2 * p + 2) + Complex.I • (T.dirac ^ (2 * p + 1) * T.twistedDirac)) ∧
    T.hDiracDagger * T.hDirac * T.laplacian ^ p = ((-1 : ℂ) ^ (p + 1) / 8) •
      (T.dirac ^ (2 * p + 2) - Complex.I • (T.dirac ^ (2 * p + 1) * T.twistedDirac)) := by
  have hc : ∀ q : ℕ, (T.hDiracDagger - T.hDirac) * T.laplacian ^ q * (T.hDiracDagger + T.hDirac) =
      (T.hDiracDagger * T.hDirac - T.hDirac * T.hDiracDagger) * T.laplacian ^ q := by
    intro q
    have h1 := (Commute.pow_right (commute_hDirac_laplacian T) q).eq
    have h2 := (Commute.pow_right (commute_hDiracDagger_laplacian T) q).eq
    rw [mul_assoc, mul_add, ← h1, ← h2, sub_mul, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, T.hDiracDagger_mul_hDiracDagger, T.hDirac_mul_hDirac]
    noncomm_ring
  have hL := T.hDirac_mul_hDiracDagger_add_mul_laplacian_pow p
  have e := neg_one_pow_mul_self p
  have hA : T.laplacian ^ (p + 1) = (4 : ℂ) • (T.hDirac * T.hDiracDagger * T.laplacian ^ p +
      T.hDiracDagger * T.hDirac * T.laplacian ^ p) := by rw [hL, smul_smul]; norm_num
  have k1 : (-1 : ℂ) ^ (p + 1) / 8 * (-1) ^ (p + 1) * 4 = 1 / 2 := by
    linear_combination (1 / 2 : ℂ) * neg_one_pow_mul_self (p + 1)
  have k2 : (-1 : ℂ) ^ (p + 1) / 8 * Complex.I * (2 * (-1) ^ p * (-2 * Complex.I)) = -1 / 2 := by
    linear_combination ((1 : ℂ) / 2 * ((-1) ^ p * (-1) ^ p)) * Complex.I_sq - (1 / 2 : ℂ) * e
  rw [(dirac_pow_two_mul_add_two_eq T p).1, dirac_pow_two_mul_add_one_eq, twistedDirac_eq,
    smul_mul_smul_comm, hc p, hA, sub_mul]
  refine ⟨?_, ?_⟩
  · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul, k1, k2]
    module
  · rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, k1, k2]
    module

end Generic

end DiracWeylSystem

/-- **(5)** [BDeSDeSS09, §2] in Laguerre form: with `H_{2p+2,κ} = 2^{p+1}(p+1)! L_{p+1}^{α−1}(u)`,
`H̃_{2p,κ} = 2ᵖp! L_p^α(u)`, `u = ½|X|²`, `α = m/2 + κ`, the identity
`H_{2p+2,κ} = (−|X|² + m + 2κ)H̃_{2p,κ} − ∂_X[H̃_{2p,κ}]X` reads
`2^{p+1}(p+1)! L_{p+1}^{α−1}(u) = (−2u + 2α) 2ᵖp! L_p^α(u) + 2u 2ᵖp! (L_p^α)′(u)`
(`∂_X[f(½|X|²)] = f′X`, `X² = −|X|²`). -/
theorem gchp_equation_5_laguerre (α : ℝ) (p : ℕ) (u : ℝ) :
    2 ^ (p + 1) * ((p + 1).factorial : ℝ) * (generalizedLaguerre (α - 1) (p + 1)).eval u =
      (-2 * u + 2 * α) * (2 ^ p * p.factorial * (generalizedLaguerre α p).eval u) +
        2 * u * (2 ^ p * p.factorial * (Polynomial.derivative (generalizedLaguerre α p)).eval u) := by
  have h := congrArg (Polynomial.eval u) (generalizedLaguerre_add_one_ode (α - 1) p)
  simp only [sub_add_cancel, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X] at h
  push_cast [Nat.factorial_succ]
  linear_combination (-(2 : ℝ) ^ (p + 1) * p.factorial) * h

end ClassicalAnalysis
