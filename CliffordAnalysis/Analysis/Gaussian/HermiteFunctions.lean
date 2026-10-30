/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.SegalBargmannLp
public import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
public import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-!
# The Hermite functions and the Bargmann functions

The Hermite functions `hₖ(y) = Hₖ(y) e^{−y²/2}`, `Hₖ` the physicists' Hermite polynomial,
written as `2^{k/2} Heₖ(√2 y)` through mathlib's probabilists' `Heₖ = Polynomial.hermite k`. They
are the preimages of the Bargmann functions `eₖ(z) = zᵏ e^{−z²/4}` under the Segal–Bargmann
transform `U[f](z) = (2π)^{−1/2} ∫ e^{−(z − y)²/2} f(y) dy` of `Analysis/Gaussian/SegalBargmannLp.lean`:

* `hₖ₊₁ = y hₖ − hₖ′` (the creation operator, `hasDerivAt_hermiteFunction`), `hₖ₊₁′ = 2(k + 1) hₖ − y hₖ₊₁`
  (the annihilation operator), the recurrence `hₖ₊₂ = 2y hₖ₊₁ − 2(k + 1) hₖ`, and
  `−hₖ″ + y² hₖ = (2k + 1) hₖ` (`hermiteFunction_harmonicOscillator`), from
  `Heₙ₊₁′ = (n + 1) Heₙ` (`derivative_hermite_succ`, not in mathlib);
* `U[y g − g′] = z U[g]` (`segalBargmann_mul_sub_deriv`), so with `U[e^{−y²/2}] = 2^{−1/2} e^{−z²/4}`,
  `U[hₖ] = 2^{−1/2} zᵏ e^{−z²/4}` (`segalBargmann_hermiteFunction`), so
  `e^{Δ/2} hₖ(x) = 2^{−1/2} xᵏ e^{−x²/4}` (`heatSemigroup_hermiteFunction`); `U[y g] = z U[g] + U[g]′`, so
  **`U` carries `−d²/dy² + y²` to `2z d/dz + z² + 1`** (`segalBargmann_harmonicOscillator`); and
  `U[f(· − a)](z) = U[f](z − a)`, `U[e^{iby} f](z) = e^{ibz − b²/2} U[f](z + ib)`
  (`segalBargmannC_comp_sub`, `segalBargmannC_mul_cexp`);
* by `⟨U f, U g⟩ = √π ⟨f, g⟩` and the orthogonality of the `eₖ` in the Bargmann space,
  `∫ hⱼ hₖ = √π 2ᵏ k! δⱼₖ` (`integral_hermiteFunction_mul`);
* by the completeness of the `eₖ` and the injectivity of `U`, an `F ∈ L²(ℝ, ℂ)` orthogonal to
  every `hₖ` vanishes (`eq_zero_of_inner_hermiteLp`), and the normalized `hₖ` form a Hilbert
  basis of `L²(ℝ, ℂ)` (`hermiteHilbertBasis`), and their images under `π^{−1/4} U` a Hilbert basis
  of the Bargmann space, the classes of `(2π 2ᵏ k!)^{−1/2} zᵏ e^{−z²/4} e^{−y²/2}`
  (`bargmannHilbertBasis`, `coeFn_bargmannHilbertBasis`), the reproducing kernel being
  `(2π)^{−1} e^{−(z̄ − w)²/4} = ∑ₖ conj(eₖ(z)) eₖ(w)/(2π 2ᵏ k!)` (`hasSum_bargmannKernel`);
* the `hₖ` are eigenfunctions of the Fourier transform, `𝓕[hₖ](ξ) = √(2π) (−i)ᵏ hₖ(2πξ)` for
  mathlib's `𝓕 f(ξ) = ∫ e^{−2πiyξ} f(y) dy` (`fourier_hermiteFunction`), by induction through
  `𝓕[hₖ′] = 2πiξ 𝓕[hₖ]` and `(𝓕[hₖ])′ = 𝓕[−2πiy hₖ]` from `𝓕[e^{−y²/2}] = √(2π) e^{−2π²ξ²}`;
* `U[F](z) = (2π)^{−1/2} ⟪k̄_z, F⟫` (`segalBargmannC_eq_inner`), so expanding `F` in the Hermite
  basis, `U[F](z) = ∑ₖ ⟨hₖ, F⟩/(√π 2ᵏ k!) · 2^{−1/2} zᵏ e^{−z²/4}` at every `z`
  (`hasSum_segalBargmannC_hermite`), and Parseval `‖F‖² = ∑ₖ |⟨hₖ, F⟩|²/(√π 2ᵏ k!)`
  (`hasSum_norm_sq_inner_hermiteLp`); so `e^{z²/4} U[F](z) = ∑ₖ aₖ zᵏ` with
  `aₖ = 2^{−1/2} ⟨hₖ, F⟩/(√π 2ᵏ k!)` and `∑ₖ |aₖ|² 2π 2ᵏ k! = √π ‖F‖²`
  (`hasSum_bargmannTaylorCoeff`, `hasSum_norm_sq_bargmannTaylorCoeff`), and conversely every
  `∑ₖ aₖ zᵏ` with `∑ₖ |aₖ|² 2π 2ᵏ k! < ∞` is `e^{z²/4} U[F]` (`exists_hasSum_mul_pow_eq_segalBargmannC`);
* the rescaled `φₖ(x) = hₖ(√(2π) x)` satisfy `𝓕 φₖ = (−i)ᵏ φₖ` (`fourier_scaledHermite`), also for
  the `L²` Fourier transform (`fourier_scaledHermiteLp`), through `𝓕[f(a ·)](ξ) = a⁻¹ 𝓕f(ξ/a)`;
  the `φₖ` are complete (`eq_zero_of_inner_scaledHermiteLp`), so **`𝓕⁴ = 1` on `L²(ℝ, ℂ)`**
  (`fourier_fourier_fourier_fourier_Lp`); normalized, they are a Hilbert basis in which
  `𝓕 F = ∑ₖ (−i)ᵏ ⟨ψₖ, F⟩ ψₖ` (`fourierHermiteHilbertBasis`, `hasSum_fourier_fourierHermite`).

These are classical (Bargmann's basis `zᵏ/√k!` of the Fock space, here in the normalization of
the Bargmann space `HL²(ℂ, e^{−y²})`); the proof of completeness is the transfer of the Bargmann
space's through `U`, not the classical one through the Fourier transform of `e^{−y²/2 + ay}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate MeasureTheory Real Polynomial FourierTransform

namespace CliffordAnalysis

/-! ### Polynomials times the Gaussian -/

/-- `yⁿ e^{−y²/2} ∈ L²(ℝ)`. -/
theorem memLp_pow_mul_gaussian (n : ℕ) : MemLp (fun y : ℝ => y ^ n * rexp (-(y ^ 2) / 2)) 2 volume := by
  have hc : Continuous fun y : ℝ => y ^ n * rexp (-(y ^ 2) / 2) := by fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos
    (s := ((2 * n : ℕ) : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) (2 * n); linarith)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.rpow_natCast, mul_pow, ← pow_mul, ← Real.exp_nat_mul]
  congr 2
  · ring
  · push_cast; ring

/-- `yᵐ p(a y) e^{−y²/2} ∈ L²(ℝ)` for an integer polynomial `p`. -/
theorem memLp_pow_mul_aeval_mul_gaussian (m : ℕ) (p : ℤ[X]) (a : ℝ) :
    MemLp (fun y : ℝ => y ^ m * aeval (a * y) p * rexp (-(y ^ 2) / 2)) 2 volume := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr_norm ?_ (Filter.Eventually.of_forall fun y => ?_)
    · exact (by fun_prop : Continuous fun y : ℝ => y ^ m * aeval (a * y) (p + q) *
        rexp (-(y ^ 2) / 2)).aestronglyMeasurable
    · simp only [Pi.add_apply, map_add]
      ring_nf
  | monomial n c =>
    refine ((memLp_pow_mul_gaussian (m + n)).const_mul ((c : ℝ) * a ^ n)).congr_norm
      (by fun_prop : Continuous fun y : ℝ => y ^ m * aeval (a * y) (monomial n c) *
        rexp (-(y ^ 2) / 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    simp only [aeval_monomial, algebraMap_int_eq, eq_intCast]
    ring_nf

/-! ### The Hermite functions -/

/-- **The Hermite functions** `hₖ(y) = Hₖ(y) e^{−y²/2}`, `Hₖ(y) = 2^{k/2} Heₖ(√2 y)` the
physicists' Hermite polynomial, written through mathlib's probabilists' `Heₖ = hermite k`. -/
def hermiteFunction (k : ℕ) (y : ℝ) : ℝ :=
  √2 ^ k * aeval (√2 * y) (hermite k) * rexp (-(y ^ 2) / 2)

theorem hermiteFunction_zero (y : ℝ) : hermiteFunction 0 y = rexp (-(y ^ 2) / 2) := by
  simp [hermiteFunction]

theorem memLp_hermiteFunction (k : ℕ) : MemLp (hermiteFunction k) 2 volume := by
  refine ((memLp_pow_mul_aeval_mul_gaussian 0 (hermite k) √2).const_mul (√2 ^ k)).congr_norm
    (by unfold hermiteFunction; fun_prop : Continuous (hermiteFunction k)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [hermiteFunction, pow_zero, one_mul, mul_assoc]

theorem memLp_mul_hermiteFunction (k : ℕ) : MemLp (fun y => y * hermiteFunction k y) 2 volume := by
  refine ((memLp_pow_mul_aeval_mul_gaussian 1 (hermite k) √2).const_mul (√2 ^ k)).congr_norm
    (by unfold hermiteFunction; fun_prop : Continuous fun y => y * hermiteFunction k y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [hermiteFunction, pow_one]
  ring_nf

/-- **The creation operator**: `hₖ′ = y hₖ − hₖ₊₁`, from `Heₖ₊₁ = x Heₖ − Heₖ′`. -/
theorem hasDerivAt_hermiteFunction (k : ℕ) (y : ℝ) :
    HasDerivAt (hermiteFunction k) (y * hermiteFunction k y - hermiteFunction (k + 1) y) y := by
  have h1 : HasDerivAt (fun y : ℝ => aeval (√2 * y) (hermite k))
      (aeval (√2 * y) (derivative (hermite k)) * √2) y :=
    ((hermite k).hasDerivAt_aeval (√2 * y)).comp y ((hasDerivAt_id y).const_mul √2 |>.congr_deriv
      (by simp))
  have hq : HasDerivAt (fun y : ℝ => -(y ^ 2) / 2) (-y) y := by
    have := ((hasDerivAt_id y).mul (hasDerivAt_id y)).neg.div_const 2
    simp only [id, ← sq] at this
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℝ => rexp (-(y ^ 2) / 2)) (rexp (-(y ^ 2) / 2) * -y) y := hq.exp
  have h : HasDerivAt (fun y => √2 ^ k * aeval (√2 * y) (hermite k) * rexp (-(y ^ 2) / 2))
      (√2 ^ k * (aeval (√2 * y) (derivative (hermite k)) * √2) * rexp (-(y ^ 2) / 2) +
        √2 ^ k * aeval (√2 * y) (hermite k) * (rexp (-(y ^ 2) / 2) * -y)) y :=
    (h1.const_mul (√2 ^ k)).mul h2
  refine h.congr_deriv ?_
  simp only [hermiteFunction, hermite_succ, map_sub, map_mul, aeval_X]
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ √2 k]
  linear_combination (√2 ^ k * aeval (√2 * y) (hermite k) * rexp (-(y ^ 2) / 2) * y) * hs

/-- `Heₙ₊₁′ = (n + 1) Heₙ`, by induction from `Heₙ₊₁ = X Heₙ − Heₙ′`. -/
theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = ((n + 1 : ℕ) : ℤ[X]) * hermite n := by
  induction n with
  | zero => simp [hermite_succ, hermite_zero]
  | succ n ih =>
    have h := hermite_succ n
    rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, ih, derivative_mul,
      derivative_natCast]
    push_cast
    linear_combination (-((n : ℤ[X]) + 1)) * h

/-- The three-term recurrence `hₖ₊₂ = 2y hₖ₊₁ − 2(k + 1) hₖ`, from
`Heₖ₊₂ = x Heₖ₊₁ − (k + 1) Heₖ`. -/
theorem hermiteFunction_add_two (k : ℕ) (y : ℝ) :
    hermiteFunction (k + 2) y = 2 * y * hermiteFunction (k + 1) y - 2 * (k + 1) * hermiteFunction k y := by
  simp only [hermiteFunction]
  rw [hermite_succ (k + 1), derivative_hermite_succ]
  simp only [map_sub, map_mul, aeval_X, map_natCast]
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [pow_succ √2 (k + 1), pow_succ √2 k]
  push_cast
  linear_combination (√2 ^ k * rexp (-(y ^ 2) / 2) *
    (√2 * y * aeval (√2 * y) (hermite (k + 1)) - (k + 1) * aeval (√2 * y) (hermite k))) * hs

/-- **The annihilation operator**: `hₖ₊₁′ = 2(k + 1) hₖ − y hₖ₊₁`. -/
theorem hasDerivAt_hermiteFunction_succ (k : ℕ) (y : ℝ) :
    HasDerivAt (hermiteFunction (k + 1))
      (2 * (k + 1) * hermiteFunction k y - y * hermiteFunction (k + 1) y) y := by
  refine (hasDerivAt_hermiteFunction (k + 1) y).congr_deriv ?_
  rw [hermiteFunction_add_two]
  ring

theorem deriv_hermiteFunction (k : ℕ) :
    deriv (hermiteFunction k) = fun y => y * hermiteFunction k y - hermiteFunction (k + 1) y :=
  funext fun y => (hasDerivAt_hermiteFunction k y).deriv

/-- **The Hermite functions are the eigenfunctions of the harmonic oscillator**:
`−hₖ″ + y² hₖ = (2k + 1) hₖ`. -/
theorem hermiteFunction_harmonicOscillator (k : ℕ) (y : ℝ) :
    -deriv (deriv (hermiteFunction k)) y + y ^ 2 * hermiteFunction k y =
      (2 * k + 1) * hermiteFunction k y := by
  have h : HasDerivAt (fun y => y * hermiteFunction k y - hermiteFunction (k + 1) y)
      (1 * hermiteFunction k y + y * (y * hermiteFunction k y - hermiteFunction (k + 1) y) -
        (2 * (k + 1) * hermiteFunction k y - y * hermiteFunction (k + 1) y)) y :=
    ((hasDerivAt_id y).mul (hasDerivAt_hermiteFunction k y)).sub
      (hasDerivAt_hermiteFunction_succ k y)
  rw [deriv_hermiteFunction, h.deriv]
  ring

/-! ### The Segal–Bargmann transform of the Hermite functions -/

/-- **`U` intertwines `y − d/dy` with multiplication by `z`**: for `g` differentiable with
`g, g′, y g ∈ L²`, `U[y g − g′] = z U[g]`. -/
theorem segalBargmann_mul_sub_deriv {g g' : ℝ → ℝ} (hg : MemLp g 2 volume) (hg' : MemLp g' 2 volume)
    (hyg : MemLp (fun y => y * g y) 2 volume) (hd : ∀ y, HasDerivAt g (g' y) y) (z : ℂ) :
    segalBargmann (fun y => y * g y - g' y) z = z * segalBargmann g z := by
  have h1 : segalBargmann g' z = deriv (segalBargmann g) z := by
    rw [deriv_segalBargmann_of_isWeakDeriv hg hg' (isWeakDeriv_of_hasDerivAt hg hg' hd)]
  have h2 := (hasDerivAt_segalBargmann hg z).deriv
  have hsub : segalBargmann (fun y => y * g y - g' y) z =
      segalBargmann (fun y => y * g y) z - segalBargmann g' z := by
    have := segalBargmann_add hyg (hg'.const_smul (-1 : ℝ)) z
    rw [segalBargmann_smul (-1) g'] at this
    convert this using 2
    · funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · push_cast; ring
  rw [hsub, h1, h2]
  simp only [segalBargmann]
  rw [← mul_sub, ← mul_assoc, mul_comm z, mul_assoc, ← integral_const_mul, ← integral_sub
    (integrable_segalBargmannKernel_mul hyg z)]
  · congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only
    push_cast
    ring
  · exact ((integrable_segalBargmannKernel_mul hg z).const_mul z).sub
      ((integrable_segalBargmannKernel_mul hyg z)) |>.neg.congr
      (Filter.Eventually.of_forall fun y => by simp only [Pi.neg_apply, Pi.sub_apply]; push_cast; ring)

/-- **The Hermite functions go to the Bargmann functions**: `U[hₖ] = 2^{−1/2} zᵏ e^{−z²/4}`. -/
theorem segalBargmann_hermiteFunction (k : ℕ) (z : ℂ) :
    segalBargmann (hermiteFunction k) z = ((√2)⁻¹ : ℝ) * bargmannMonomial k z := by
  induction k generalizing z with
  | zero =>
    have h := segalBargmann_gaussian 0 z
    simp only [sub_zero, Complex.ofReal_zero] at h
    rw [show hermiteFunction 0 = fun t => rexp (-(t ^ 2) / 2) from funext hermiteFunction_zero, h,
      bargmannMonomial, pow_zero, one_mul]
  | succ k ih =>
    have h := segalBargmann_mul_sub_deriv (memLp_hermiteFunction k)
      ((memLp_mul_hermiteFunction k).sub (memLp_hermiteFunction (k + 1))) (memLp_mul_hermiteFunction k)
      (hasDerivAt_hermiteFunction k) z
    simp only [Pi.sub_apply, sub_sub_cancel] at h
    rw [ih, bargmannMonomial] at h
    rw [bargmannMonomial]
    rw [h]
    ring

/-- **`U` intertwines multiplication by `y`**: `U[y g] = z U[g] + U[g]′` for `g, y g ∈ L²`. -/
theorem segalBargmann_mul_eq {g : ℝ → ℝ} (hg : MemLp g 2 volume)
    (hyg : MemLp (fun y => y * g y) 2 volume) (z : ℂ) :
    segalBargmann (fun y => y * g y) z = z * segalBargmann g z + deriv (segalBargmann g) z := by
  rw [(hasDerivAt_segalBargmann hg z).deriv]
  simp only [segalBargmann]
  have i1 := (integrable_segalBargmannKernel_mul hg z).const_mul z
  have i2 : Integrable fun y : ℝ => -(z - y) * segalBargmannKernel z y * (g y : ℂ) :=
    ((integrable_segalBargmannKernel_mul hyg z).sub i1).congr
      (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply]; push_cast; ring)
  rw [show z * ((segalBargmannConst : ℂ) * ∫ y, segalBargmannKernel z y * (g y : ℂ)) +
      (segalBargmannConst : ℂ) * ∫ y, -(z - y) * segalBargmannKernel z y * (g y : ℂ) =
      (segalBargmannConst : ℂ) * ((∫ y, z * (segalBargmannKernel z y * (g y : ℂ))) +
        ∫ y, -(z - y) * segalBargmannKernel z y * (g y : ℂ)) by rw [integral_const_mul]; ring,
    ← integral_add i1 i2]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only
  push_cast
  ring

/-- **The Bargmann transform of the harmonic oscillator** is `2z d/dz + z² + 1`: for `f`
twice differentiable with `f, f′, f″, y f, y² f ∈ L²`,
`U[−f″ + y² f] = z² U[f] + 2z U[f]′ + U[f]`. -/
theorem segalBargmann_harmonicOscillator {f f₁ f₂ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (hd₁ : ∀ y, HasDerivAt f (f₁ y) y)
    (hd₂ : ∀ y, HasDerivAt f₁ (f₂ y) y) (hy : MemLp (fun y => y * f y) 2 volume)
    (hyy : MemLp (fun y => y * (y * f y)) 2 volume) (z : ℂ) :
    segalBargmann (fun y => -f₂ y + y * (y * f y)) z =
      z ^ 2 * segalBargmann f z + 2 * z * deriv (segalBargmann f) z + segalBargmann f z := by
  have D1 : deriv (segalBargmann f) = segalBargmann f₁ :=
    deriv_segalBargmann_of_isWeakDeriv hf hf₁ (isWeakDeriv_of_hasDerivAt hf hf₁ hd₁)
  have D2 : deriv (segalBargmann f₁) = segalBargmann f₂ :=
    deriv_segalBargmann_of_isWeakDeriv hf₁ hf₂ (isWeakDeriv_of_hasDerivAt hf₁ hf₂ hd₂)
  -- `U[y f] = z U[f] + U[f₁]`
  have hY : segalBargmann (fun y => y * f y) = fun w => w * segalBargmann f w + segalBargmann f₁ w :=
    funext fun w => by rw [segalBargmann_mul_eq hf hy, D1]
  -- `U[y (y f)] = z U[y f] + U[y f]′`
  have hYY := segalBargmann_mul_eq hy hyy z
  have hd : HasDerivAt (fun w => w * segalBargmann f w + segalBargmann f₁ w)
      (1 * segalBargmann f z + z * segalBargmann f₁ z + segalBargmann f₂ z) z := by
    have h1 := (differentiable_segalBargmann hf z).hasDerivAt
    have h2 := (differentiable_segalBargmann hf₁ z).hasDerivAt
    rw [D1] at h1
    rw [D2] at h2
    exact ((hasDerivAt_id z).mul h1).add h2
  rw [hY, hd.deriv] at hYY
  -- linearity
  have hlin : segalBargmann (fun y => -f₂ y + y * (y * f y)) z =
      -segalBargmann f₂ z + segalBargmann (fun y => y * (y * f y)) z := by
    have := segalBargmann_add (hf₂.const_smul (-1 : ℝ)) hyy z
    rw [segalBargmann_smul] at this
    convert this using 2
    · funext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · push_cast; ring
  rw [hlin, hYY, D1]
  ring

/-- **The heat semigroup on the Hermite functions**: `e^{Δ/2} hₖ(x) = 2^{−1/2} xᵏ e^{−x²/4}`, the
restriction of `U[hₖ]` to the real axis. -/
theorem heatSemigroup_hermiteFunction (k : ℕ) (x : ℝ) :
    heatSemigroup (hermiteFunction k) x = (√2)⁻¹ * x ^ k * Real.exp (-(x ^ 2) / 4) := by
  have h := segalBargmann_hermiteFunction k x
  rw [segalBargmann_ofReal, bargmannMonomial] at h
  have h2 : ((((√2)⁻¹ * x ^ k * Real.exp (-(x ^ 2) / 4) : ℝ)) : ℂ) =
      (((√2)⁻¹ : ℝ) : ℂ) * ((x : ℂ) ^ k * cexp (-((x : ℂ) ^ 2) / 4)) := by
    push_cast; ring
  exact_mod_cast h.trans h2.symm

/-! ### Covariance under translations and modulations -/

/-- **`U` intertwines translations**: `U[f(· − a)](z) = U[f](z − a)` for real `a`. -/
theorem segalBargmannC_comp_sub (f : ℝ → ℂ) (a : ℝ) (z : ℂ) :
    segalBargmannC (fun y => f (y - a)) z = segalBargmannC f (z - a) := by
  simp only [segalBargmannC]
  congr 1
  rw [← integral_add_right_eq_self (fun y => segalBargmannKernel z y * f (y - a)) a]
  congr 1
  funext y
  simp only [add_sub_cancel_right, segalBargmannKernel]
  congr 2
  push_cast
  ring

/-- **`U` intertwines modulations**: `U[e^{iby} f](z) = e^{ibz − b²/2} U[f](z + ib)` for real `b`. -/
theorem segalBargmannC_mul_cexp (f : ℝ → ℂ) (b : ℝ) (z : ℂ) :
    segalBargmannC (fun y => cexp (I * b * y) * f y) z =
      cexp (I * b * z - b ^ 2 / 2) * segalBargmannC f (z + I * b) := by
  have h : ∀ y : ℝ, segalBargmannKernel z y * (cexp (I * b * y) * f y) =
      cexp (I * b * z - b ^ 2 / 2) * (segalBargmannKernel (z + I * b) y * f y) := fun y => by
    simp only [segalBargmannKernel]
    rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [segalBargmannC]
  simp_rw [h, integral_const_mul]
  ring

/-! ### Orthogonality and completeness in `L²(ℝ, ℂ)` -/

/-- The Hermite function `hₖ` as an element of `L²(ℝ, ℂ)`. -/
def hermiteLp (k : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_hermiteFunction k).ofReal.toLp _

theorem segalBargmannC_hermiteLp (k : ℕ) (z : ℂ) :
    segalBargmannC (hermiteLp k) z = ((√2)⁻¹ : ℝ) * bargmannMonomial k z := by
  rw [hermiteLp, segalBargmannC_congr_ae (memLp_hermiteFunction k).ofReal.coeFn_toLp]
  exact segalBargmann_hermiteFunction k z

/-- `⟨U hₖ, U F⟩ = 2^{−1/2} ∫ conj(zᵏ e^{−z²/4}) U[F](z) e^{−y²}` over `ℂ`. -/
theorem inner_segalBargmannLpC_hermiteLp (k : ℕ) (F : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (segalBargmannLpC (hermiteLp k)) (segalBargmannLpC F) =
      ((√2)⁻¹ : ℝ) * ∫ z : ℂ, conj (bargmannMonomial k z) * segalBargmannC F z *
        (rexp (-(z.im ^ 2)) : ℂ) := by
  rw [L2.inner_def]
  have hae : (fun p => inner ℂ ((segalBargmannLpC (hermiteLp k) : ℝ × ℝ → ℂ) p)
      ((segalBargmannLpC F : ℝ × ℝ → ℂ) p)) =ᵐ[volume] fun p =>
      inner ℂ (bargmannFunctionC (hermiteLp k) p) (bargmannFunctionC F p) := by
    filter_upwards [MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp (hermiteLp k))),
      MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp F))] with p h1 h2
    change inner ℂ (((memLp_bargmannFunctionC (Lp.memLp (hermiteLp k))).toLp _ : ℝ × ℝ → ℂ) p)
      (((memLp_bargmannFunctionC (Lp.memLp F)).toLp _ : ℝ × ℝ → ℂ) p) = _
    rw [h1, h2]
  rw [integral_congr_ae hae, ← integral_const_mul, ← integral_prod_eq_integral_complex]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [bargmannFunctionC, segalBargmannC_hermiteLp, RCLike.inner_apply', map_mul,
    Complex.conj_ofReal, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im,
    Complex.I_re, Complex.ofReal_re, mul_zero, mul_one, zero_add, add_zero]
  have he : rexp (-(p.2 ^ 2) / 2) * rexp (-(p.2 ^ 2) / 2) = rexp (-(p.2 ^ 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [← he]
  push_cast
  ring

/-- **The Hermite functions are orthogonal**: `∫ hⱼ hₖ = 0` for `j ≠ k`, in `L²(ℝ, ℂ)`. -/
theorem inner_hermiteLp_of_ne {j k : ℕ} (hjk : j ≠ k) : inner ℂ (hermiteLp j) (hermiteLp k) = 0 := by
  have h := inner_segalBargmannLpC (hermiteLp j) (hermiteLp k)
  rw [inner_segalBargmannLpC_hermiteLp] at h
  simp only [segalBargmannC_hermiteLp] at h
  have hz : (∫ z : ℂ, conj (bargmannMonomial j z) * (((√2)⁻¹ : ℝ) * bargmannMonomial k z) *
      (rexp (-(z.im ^ 2)) : ℂ)) = ((√2)⁻¹ : ℝ) * ∫ z : ℂ, conj (bargmannMonomial j z) *
      bargmannMonomial k z * (rexp (-(z.im ^ 2)) : ℂ) := by
    rw [← integral_const_mul]; congr 1; funext z; ring
  rw [hz, integral_conj_bargmannMonomial_mul_of_ne hjk, mul_zero, mul_zero] at h
  have hs : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  exact (mul_eq_zero.1 h.symm).resolve_left hs

/-- **The norms of the Hermite functions**: `∫ hₖ² = √π 2ᵏ k!`. -/
theorem inner_hermiteLp_self (k : ℕ) :
    inner ℂ (hermiteLp k) (hermiteLp k) = ((√π * 2 ^ k * k.factorial : ℝ) : ℂ) := by
  have h := inner_segalBargmannLpC (hermiteLp k) (hermiteLp k)
  rw [inner_segalBargmannLpC_hermiteLp] at h
  simp only [segalBargmannC_hermiteLp] at h
  have hz : (∫ z : ℂ, conj (bargmannMonomial k z) * (((√2)⁻¹ : ℝ) * bargmannMonomial k z) *
      (rexp (-(z.im ^ 2)) : ℂ)) = ((√2)⁻¹ : ℝ) *
      ((∫ z : ℂ, ‖bargmannMonomial k z‖ ^ 2 * rexp (-(z.im ^ 2)) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_const_mul]; congr 1; funext z
    have hc := Complex.mul_conj' (bargmannMonomial k z)
    push_cast
    rw [← hc]
    ring
  rw [hz, integral_norm_sq_bargmannMonomial] at h
  have hs : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have h2 : ((√2)⁻¹ : ℝ) * ((√2)⁻¹ : ℝ) = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpi : (π : ℝ) = √π * √π := (Real.mul_self_sqrt Real.pi_pos.le).symm
  apply mul_left_cancel₀ hs
  rw [← h, ← mul_assoc, ← Complex.ofReal_mul, h2]
  push_cast
  rw [show ((π : ℝ) : ℂ) = (√π : ℂ) * √π by exact_mod_cast hpi]
  ring

/-- **The orthogonality relations of the Hermite functions**:
`∫ hⱼ hₖ = √π 2ᵏ k!` for `j = k` and `0` otherwise. -/
theorem integral_hermiteFunction_mul (j k : ℕ) :
    ∫ y, hermiteFunction j y * hermiteFunction k y =
      if j = k then √π * 2 ^ k * k.factorial else 0 := by
  have h : inner ℂ (hermiteLp j) (hermiteLp k) = ((∫ y, hermiteFunction j y * hermiteFunction k y : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [((memLp_hermiteFunction j).ofReal (K := ℂ)).coeFn_toLp,
      ((memLp_hermiteFunction k).ofReal (K := ℂ)).coeFn_toLp] with y h1 h2
    change inner ℂ (((memLp_hermiteFunction j).ofReal.toLp _ : ℝ → ℂ) y)
      (((memLp_hermiteFunction k).ofReal.toLp _ : ℝ → ℂ) y) = _
    rw [h1, h2, RCLike.inner_apply']
    simp
  split_ifs with hjk
  · subst hjk
    exact_mod_cast h.symm.trans (inner_hermiteLp_self j)
  · exact_mod_cast h.symm.trans (inner_hermiteLp_of_ne hjk)

/-- **The Hermite functions are complete in `L²(ℝ, ℂ)`**: an `F` orthogonal to every `hₖ`
vanishes. By `⟨U hₖ, U F⟩ = √π ⟨hₖ, F⟩`, `U[F]` is orthogonal in the Bargmann space to every
`zᵏ e^{−z²/4}`, so `U[F] = 0`, and `U` is injective. -/
theorem eq_zero_of_inner_hermiteLp {F : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ k, inner ℂ (hermiteLp k) F = 0) : F = 0 := by
  have hi : Integrable fun z : ℂ => ‖segalBargmannC F z‖ ^ 2 * rexp (-(z.im ^ 2)) := by
    rw [← integrable_prod_iff_integrable_complex]
    refine (integrable_and_integral_norm_sq_segalBargmannC (Lp.memLp F)).1.congr
      (Filter.Eventually.of_forall fun p => ?_)
    simp
  have hs : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hs2 : (((√2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hG : ∀ z, segalBargmannC F z = 0 :=
    eq_zero_of_integral_conj_bargmannMonomial_mul (differentiable_segalBargmannC (Lp.memLp F)) hi
      fun k => by
        have h1 := inner_segalBargmannLpC (hermiteLp k) F
        rw [inner_segalBargmannLpC_hermiteLp, h k, mul_zero] at h1
        exact (mul_eq_zero.1 h1).resolve_left hs2
  have hU : segalBargmannLpC F = 0 := by
    refine Lp.ext ((MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp F))).trans ?_)
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (ℝ × ℝ))] with p hp
    rw [hp, bargmannFunctionC, hG, zero_mul, Pi.zero_apply]
  have hn := norm_sq_segalBargmannLpC F
  rw [hU, norm_zero, zero_pow two_ne_zero] at hn
  have hpos : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have : ‖F‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖F‖]
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The normalized Hermite functions `(√π 2ᵏ k!)^{−1/2} hₖ`. -/
def normalizedHermiteLp (k : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (((√(√π * 2 ^ k * k.factorial))⁻¹ : ℝ) : ℂ) • hermiteLp k

theorem orthonormal_normalizedHermiteLp : Orthonormal ℂ normalizedHermiteLp := by
  rw [orthonormal_iff_ite]
  intro j k
  simp only [normalizedHermiteLp, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  split_ifs with hjk
  · subst hjk
    rw [inner_hermiteLp_self]
    have hp : 0 < √π * 2 ^ j * j.factorial := by positivity
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  · rw [inner_hermiteLp_of_ne hjk, mul_zero, mul_zero]

/-- **The Hermite functions form a Hilbert basis of `L²(ℝ, ℂ)`**, normalized. -/
def hermiteHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_normalizedHermiteLp (by
    rw [Submodule.eq_bot_iff]
    intro F hF
    refine eq_zero_of_inner_hermiteLp fun k => ?_
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self k)) hF
    rw [normalizedHermiteLp, inner_smul_left, Complex.conj_ofReal] at h
    have hp : 0 < √π * 2 ^ k * k.factorial := by positivity
    have hc : (((√(√π * 2 ^ k * k.factorial))⁻¹ : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 hp).ne'
    exact (mul_eq_zero.1 h).resolve_left hc)

theorem coe_hermiteHilbertBasis : ⇑hermiteHilbertBasis = normalizedHermiteLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-! ### Bargmann's basis -/

instance : CompleteSpace bargmannSpace := isClosed_bargmannSpace.completeSpace_coe

/-- **Bargmann's basis**: the images of the normalized Hermite functions under the unitary
`π^{−1/4} U`, a Hilbert basis of the Bargmann space `HL²(ℂ, e^{−y²})`. -/
def bargmannHilbertBasis : HilbertBasis ℕ ℂ bargmannSpace :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_normalizedHermiteLp.comp_linearIsometryEquiv segalBargmannLIE) (by
    rw [Submodule.eq_bot_iff]
    intro G hG
    have h0 : segalBargmannLIE.symm G = 0 := by
      refine hermiteHilbertBasis.repr.injective ?_
      ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, HilbertBasis.repr_apply_apply,
        coe_hermiteHilbertBasis]
      have h := Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self k)) hG
      rw [Function.comp_apply, ← segalBargmannLIE.inner_map_map,
        LinearIsometryEquiv.apply_symm_apply] at *
      simpa using h
    simpa using congrArg segalBargmannLIE h0)

theorem coe_bargmannHilbertBasis :
    ⇑bargmannHilbertBasis = segalBargmannLIE ∘ normalizedHermiteLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **The vectors of Bargmann's basis**: the `k`-th is the class of
`(2π 2ᵏ k!)^{−1/2} zᵏ e^{−z²/4} e^{−y²/2}`, `z = x + iy`. -/
theorem coeFn_bargmannHilbertBasis (k : ℕ) :
    ((bargmannHilbertBasis k : bargmannSpace) : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =ᵐ[volume]
      fun p => (((π ^ (-(1 / 4 : ℝ))) * (√(√π * 2 ^ k * k.factorial))⁻¹ * (√2)⁻¹ : ℝ) : ℂ) *
        (bargmannMonomial k ((p.1 : ℂ) + p.2 * I) * (rexp (-(p.2 ^ 2) / 2) : ℂ)) := by
  rw [coe_bargmannHilbertBasis, Function.comp_apply, coe_segalBargmannLIE]
  filter_upwards [Lp.coeFn_smul (((π ^ (-(1 / 4 : ℝ))) : ℝ) : ℂ)
      (segalBargmannLpC (normalizedHermiteLp k)),
    MemLp.coeFn_toLp (memLp_bargmannFunctionC (Lp.memLp (normalizedHermiteLp k)))] with p h1 h2
  rw [h1, Pi.smul_apply]
  change (((π ^ (-(1 / 4 : ℝ))) : ℝ) : ℂ) • ((memLp_bargmannFunctionC
    (Lp.memLp (normalizedHermiteLp k))).toLp _ : ℝ × ℝ → ℂ) p = _
  rw [h2, bargmannFunctionC, normalizedHermiteLp,
    segalBargmannC_congr_ae (Lp.coeFn_smul _ (hermiteLp k)), segalBargmannC_smul,
    segalBargmannC_hermiteLp, smul_eq_mul]
  push_cast
  ring

/-- **The reproducing kernel in Bargmann's basis**: `(2π)^{−1} e^{−(z̄ − w)²/4} =
∑ₖ conj(eₖ(z)) eₖ(w)/(2π 2ᵏ k!)`, `eₖ(z) = zᵏ e^{−z²/4}`, the kernel of `eq_integral_bargmannKernel`
expanded in the orthogonal basis of squared norms `2π 2ᵏ k!`. -/
theorem hasSum_bargmannKernel (z w : ℂ) :
    HasSum (fun k : ℕ => conj (bargmannMonomial k z) * bargmannMonomial k w /
        ((2 * π * 2 ^ k * k.factorial : ℝ) : ℂ))
      ((2 * π : ℂ)⁻¹ * cexp (-((conj z - w) ^ 2) / 4)) := by
  have h := (hasSum_pow_div_factorial_cexp (conj z * w / 2)).mul_left
    ((2 * π : ℂ)⁻¹ * cexp (-(conj z ^ 2) / 4) * cexp (-(w ^ 2) / 4))
  have he : (2 * π : ℂ)⁻¹ * cexp (-(conj z ^ 2) / 4) * cexp (-(w ^ 2) / 4) * cexp (conj z * w / 2) =
      (2 * π : ℂ)⁻¹ * cexp (-((conj z - w) ^ 2) / 4) := by
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    ring
  rw [he] at h
  refine h.congr_fun fun k => ?_
  simp only [bargmannMonomial, map_mul, map_pow]
  rw [← Complex.exp_conj, map_div₀, map_neg, map_pow]
  have h4 : (starRingEnd ℂ) (4 : ℂ) = 4 := map_ofNat _ 4
  rw [h4]
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  push_cast
  field_simp
  rw [div_pow, mul_pow]
  field_simp

/-! ### The Fourier transform of the Hermite functions -/

/-- `yᵐ p(a y) e^{−y²/2}` is integrable for an integer polynomial `p`. -/
theorem integrable_pow_mul_aeval_mul_gaussian (m : ℕ) (p : ℤ[X]) (a : ℝ) :
    Integrable (fun y : ℝ => y ^ m * aeval (a * y) p * rexp (-(y ^ 2) / 2)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply, map_add]
    ring
  | monomial n c =>
    have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      (s := ((m + n : ℕ) : ℝ)) (by have := Nat.cast_nonneg (α := ℝ) (m + n); linarith)
    refine (h.const_mul ((c : ℝ) * a ^ n)).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [aeval_monomial, algebraMap_int_eq, eq_intCast, Real.rpow_natCast]
    rw [show -(1 / 2 : ℝ) * y ^ 2 = -(y ^ 2) / 2 by ring]
    ring

theorem integrable_hermiteFunction (k : ℕ) : Integrable (hermiteFunction k) := by
  refine ((integrable_pow_mul_aeval_mul_gaussian 0 (hermite k) √2).const_mul (√2 ^ k)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [hermiteFunction, pow_zero, one_mul, mul_assoc]

theorem integrable_mul_hermiteFunction (k : ℕ) : Integrable (fun y => y * hermiteFunction k y) := by
  refine ((integrable_pow_mul_aeval_mul_gaussian 1 (hermite k) √2).const_mul (√2 ^ k)).congr
    (Filter.Eventually.of_forall fun y => ?_)
  simp only [hermiteFunction, pow_one]
  ring

/-- `𝓕[e^{−y²/2}](ξ) = √(2π) e^{−2π²ξ²}`, mathlib's `𝓕 f(ξ) = ∫ e^{−2πiyξ} f(y) dy`. -/
theorem fourier_hermiteFunction_zero (ξ : ℝ) :
    𝓕 (fun y => (hermiteFunction 0 y : ℂ)) ξ = (√(2 * π) : ℂ) * hermiteFunction 0 (2 * π * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h : ∀ v : ℝ, cexp (↑(-2 * π * v * ξ) * I) • ((hermiteFunction 0 v : ℝ) : ℂ) =
      cexp (-(1 / 2 : ℂ) * v ^ 2 + (-2 * π * I * ξ) * v + 0) := fun v => by
    rw [hermiteFunction_zero, smul_eq_mul, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [integral_cexp_quadratic (by norm_num), hermiteFunction_zero]
  have hpi : (π : ℂ) / -(-(1 / 2 : ℂ)) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
  rw [hpi, show ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Complex.ofReal_exp]
  congr 2
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem integrable_fourier_integrand {f : ℝ → ℂ} (hf : Integrable f) (ξ : ℝ) :
    Integrable fun v : ℝ => cexp (↑(-2 * π * v * ξ) * I) • f v := by
  refine hf.norm.mono' ((by fun_prop : Continuous fun v : ℝ =>
    cexp (↑(-2 * π * v * ξ) * I)).aestronglyMeasurable.smul hf.1)
    (Filter.Eventually.of_forall fun v => ?_)
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- `𝓕[c g − d] = c 𝓕g − 𝓕d` for integrable `g`, `d`. -/
theorem fourier_smul_sub {g d : ℝ → ℂ} (hg : Integrable g) (hd : Integrable d) (c : ℂ) (ξ : ℝ) :
    𝓕 (fun y => c • g y - d y) ξ = c * 𝓕 g ξ - 𝓕 d ξ := by
  simp only [Real.fourier_real_eq_integral_exp_smul, smul_sub]
  rw [integral_sub ((integrable_fourier_integrand hg ξ).const_mul c |>.congr
    (Filter.Eventually.of_forall fun v => by simp only [smul_eq_mul]; ring))
    (integrable_fourier_integrand hd ξ), ← integral_const_mul]
  congr 1
  · congr 1; funext v; simp only [smul_eq_mul]; ring

/-- **The Hermite functions are eigenfunctions of the Fourier transform**:
`𝓕[hₖ](ξ) = √(2π) (−i)ᵏ hₖ(2πξ)`, mathlib's `𝓕 f(ξ) = ∫ e^{−2πiyξ} f(y) dy`. By induction
through `hₖ₊₁ = y hₖ − hₖ′`, `𝓕[hₖ′] = 2πiξ 𝓕[hₖ]` and `(𝓕[hₖ])′ = 𝓕[−2πiy hₖ]`. -/
theorem fourier_hermiteFunction (k : ℕ) :
    𝓕 (fun y => (hermiteFunction k y : ℂ)) =
      fun ξ => (√(2 * π) : ℂ) * (-I) ^ k * hermiteFunction k (2 * π * ξ) := by
  induction k with
  | zero =>
    funext ξ
    rw [fourier_hermiteFunction_zero, pow_zero, mul_one]
  | succ k ih =>
    set A : ℝ → ℂ := fun y => (hermiteFunction k y : ℂ) with hAdef
    have hA : Integrable A := (integrable_hermiteFunction k).ofReal
    have hxA : Integrable fun x : ℝ => x • A x :=
      (integrable_mul_hermiteFunction k).ofReal.congr
        (Filter.Eventually.of_forall fun x => by simp [A, Complex.real_smul])
    have hdA : ∀ y, HasDerivAt A ((y * hermiteFunction k y - hermiteFunction (k + 1) y : ℝ) : ℂ) y :=
      fun y => (hasDerivAt_hermiteFunction k y).ofReal_comp
    have hD : deriv A = fun y => ((y * hermiteFunction k y - hermiteFunction (k + 1) y : ℝ) : ℂ) :=
      funext fun y => (hdA y).deriv
    have hdiff : Differentiable ℝ A := fun y => (hdA y).differentiableAt
    have hDint : Integrable (deriv A) := by
      rw [hD]
      exact ((integrable_mul_hermiteFunction k).sub (integrable_hermiteFunction (k + 1))).ofReal
    have h1 := Real.fourier_deriv hA hdiff hDint
    have hm : Integrable fun x : ℝ => (-2 * π * I * x) • A x :=
      (hxA.const_mul (-2 * π * I)).congr
        (Filter.Eventually.of_forall fun x => by simp only [Complex.real_smul, smul_eq_mul]; ring)
    funext ξ
    -- the derivative of `𝓕 A` from the induction hypothesis
    have hη : HasDerivAt (fun ξ : ℝ => hermiteFunction k (2 * π * ξ))
        (((2 * π * ξ) * hermiteFunction k (2 * π * ξ) - hermiteFunction (k + 1) (2 * π * ξ)) * (2 * π))
        ξ :=
      (hasDerivAt_hermiteFunction k (2 * π * ξ)).comp ξ
        (((hasDerivAt_id ξ).const_mul (2 * π)).congr_deriv (by simp))
    have h2 : HasDerivAt (𝓕 A) ((√(2 * π) : ℂ) * (-I) ^ k *
        (((2 * π * ξ) * hermiteFunction k (2 * π * ξ) - hermiteFunction (k + 1) (2 * π * ξ)) *
          (2 * π) : ℝ)) ξ := by
      rw [hAdef, ih]
      exact hη.ofReal_comp.const_mul _
    have h3 := (Real.hasDerivAt_fourier hA hxA ξ).unique h2
    have hfun : (fun y => (hermiteFunction (k + 1) y : ℂ)) =
        fun y : ℝ => (-2 * π * I)⁻¹ • ((-2 * π * I * y) • A y) - deriv A y := by
      funext y
      have hpi : (-2 * π * I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      rw [hD, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
      simp only [A]
      push_cast
      ring
    rw [hfun, fourier_smul_sub hm hDint, h1, h3]
    simp only [smul_eq_mul]
    rw [hAdef, ih]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show hermiteFunction (k + 1) (2 * π * ξ) = (2 * π * ξ) * hermiteFunction k (2 * π * ξ) -
      ((2 * π * ξ) * hermiteFunction k (2 * π * ξ) - hermiteFunction (k + 1) (2 * π * ξ)) by ring]
    push_cast
    field_simp
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ### The Hermite expansion -/

theorem memLp_conj_segalBargmannKernel (z : ℂ) :
    MemLp (fun y => conj (segalBargmannKernel z y)) 2 volume := by
  have hk : (fun y => conj (segalBargmannKernel z y)) = segalBargmannKernel (conj z) :=
    funext fun y => (segalBargmannKernel_conj z y).symm
  rw [hk]
  exact memLp_segalBargmannKernel _

/-- The class of `y ↦ conj (e^{−(z − y)²/2})` in `L²(ℝ, ℂ)`. -/
def segalBargmannKernelLp (z : ℂ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_conj_segalBargmannKernel z).toLp _

/-- **`U[F](z)` is an inner product**: `U[F](z) = (2π)^{−1/2} ⟪k̄_z, F⟫`. -/
theorem segalBargmannC_eq_inner (F : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    segalBargmannC F z = (segalBargmannConst : ℂ) * inner ℂ (segalBargmannKernelLp z) F := by
  rw [segalBargmannC, L2.inner_def]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [(memLp_conj_segalBargmannKernel z).coeFn_toLp] with y hy
  change _ = inner ℂ ((segalBargmannKernelLp z : ℝ → ℂ) y) ((F : ℝ → ℂ) y)
  rw [segalBargmannKernelLp, hy, RCLike.inner_apply, Complex.conj_conj, mul_comm]

/-- **The Hermite expansion of the Bargmann transform**: for `F ∈ L²(ℝ, ℂ)`,
`U[F](z) = ∑ₖ ⟨hₖ, F⟩/(√π 2ᵏ k!) · 2^{−1/2} zᵏ e^{−z²/4}` at every `z`. -/
theorem hasSum_segalBargmannC_hermite (F : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    HasSum (fun k => inner ℂ (hermiteLp k) F / ((√π * 2 ^ k * k.factorial : ℝ) : ℂ) *
      (((√2)⁻¹ : ℝ) * bargmannMonomial k z)) (segalBargmannC F z) := by
  have h := (hermiteHilbertBasis.hasSum_repr F).mapL (innerSL ℂ (segalBargmannKernelLp z))
  have h2 := h.mul_left (segalBargmannConst : ℂ)
  rw [innerSL_apply_apply, ← segalBargmannC_eq_inner] at h2
  refine h2.congr_fun fun k => ?_
  simp only [innerSL_apply_apply, inner_smul_right, HilbertBasis.repr_apply_apply,
    coe_hermiteHilbertBasis, normalizedHermiteLp, inner_smul_left, Complex.conj_ofReal]
  have hU : (segalBargmannConst : ℂ) * inner ℂ (segalBargmannKernelLp z) (hermiteLp k) =
      ((√2)⁻¹ : ℝ) * bargmannMonomial k z := by
    rw [← segalBargmannC_eq_inner, segalBargmannC_hermiteLp]
  have hp : 0 < √π * 2 ^ k * k.factorial := by positivity
  have hs : (√(√π * 2 ^ k * k.factorial))⁻¹ * (√(√π * 2 ^ k * k.factorial))⁻¹ =
      (√π * 2 ^ k * k.factorial)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hp.le]
  rw [← hU, div_eq_mul_inv]
  have hc : (((√(√π * 2 ^ k * k.factorial))⁻¹ : ℝ) : ℂ) *
      (((√(√π * 2 ^ k * k.factorial))⁻¹ : ℝ) : ℂ) = (((√π * 2 ^ k * k.factorial : ℝ) : ℂ))⁻¹ := by
    rw [← Complex.ofReal_mul, hs, Complex.ofReal_inv]
  linear_combination (-(inner ℂ (hermiteLp k) F * (segalBargmannConst : ℂ)) *
    inner ℂ (segalBargmannKernelLp z) (hermiteLp k)) * hc

/-- **Parseval for the Hermite expansion**: `‖F‖² = ∑ₖ |⟨hₖ, F⟩|²/(√π 2ᵏ k!)`. -/
theorem hasSum_norm_sq_inner_hermiteLp (F : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k => ‖inner ℂ (hermiteLp k) F‖ ^ 2 / (√π * 2 ^ k * k.factorial)) (‖F‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) (hermiteHilbertBasis.repr F)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map] at h
  refine h.congr_fun fun k => ?_
  rw [HilbertBasis.repr_apply_apply, coe_hermiteHilbertBasis, normalizedHermiteLp, inner_smul_left,
    Complex.conj_ofReal, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity), div_eq_inv_mul]

/-- The Taylor coefficients `aₖ = 2^{−1/2} ⟨hₖ, F⟩/(√π 2ᵏ k!)` of `e^{z²/4} U[F]`. -/
def bargmannTaylorCoeff (F : Lp ℂ 2 (volume : Measure ℝ)) (k : ℕ) : ℂ :=
  ((√2)⁻¹ : ℝ) * (inner ℂ (hermiteLp k) F / ((√π * 2 ^ k * k.factorial : ℝ) : ℂ))

/-- **The Taylor series of `e^{z²/4} U[F]`**: `e^{z²/4} U[F](z) = ∑ₖ aₖ zᵏ` at every `z`, with
`aₖ = 2^{−1/2} ⟨hₖ, F⟩/(√π 2ᵏ k!)`, the Hermite coefficients of `F`. -/
theorem hasSum_bargmannTaylorCoeff (F : Lp ℂ 2 (volume : Measure ℝ)) (z : ℂ) :
    HasSum (fun k => bargmannTaylorCoeff F k * z ^ k) (cexp (z ^ 2 / 4) * segalBargmannC F z) := by
  have h := (hasSum_segalBargmannC_hermite F z).mul_left (cexp (z ^ 2 / 4))
  refine h.congr_fun fun k => ?_
  rw [bargmannTaylorCoeff, bargmannMonomial]
  have he : cexp (z ^ 2 / 4) * cexp (-(z ^ 2) / 4) = 1 := by
    rw [← Complex.exp_add, show z ^ 2 / 4 + -(z ^ 2) / 4 = 0 by ring, Complex.exp_zero]
  linear_combination (-(inner ℂ (hermiteLp k) F / ((√π * 2 ^ k * k.factorial : ℝ) : ℂ) *
    (((√2)⁻¹ : ℝ) : ℂ) * z ^ k)) * he

/-- **Parseval for the Taylor coefficients**: `∑ₖ |aₖ|² 2π 2ᵏ k! = √π ‖F‖² = ‖U F‖²`, the weights
`2π 2ᵏ k!` being the squared norms of the `zᵏ e^{−z²/4}` in the Bargmann space. -/
theorem hasSum_norm_sq_bargmannTaylorCoeff (F : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k => ‖bargmannTaylorCoeff F k‖ ^ 2 * (2 * π * 2 ^ k * k.factorial))
      (√π * ‖F‖ ^ 2) := by
  have h := (hasSum_norm_sq_inner_hermiteLp F).mul_left √π
  refine h.congr_fun fun k => ?_
  have hp : 0 < √π * 2 ^ k * k.factorial := by positivity
  have hs2 : (√2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [bargmannTaylorCoeff, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hp.le, mul_pow, div_pow, hs2]
  field_simp
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- **The Bargmann space by Taylor coefficients**: every power series `∑ₖ aₖ zᵏ` with
`∑ₖ |aₖ|² 2π 2ᵏ k! < ∞` is `e^{z²/4} U[F]` for some `F ∈ L²(ℝ, ℂ)`, the converse of
`hasSum_norm_sq_bargmannTaylorCoeff`; `F` has the Hermite coefficients `⟨hₖ, F⟩ = √2 (√π 2ᵏ k!) aₖ`. -/
theorem exists_hasSum_bargmannTaylorCoeff {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖ ^ 2 * (2 * π * 2 ^ k * k.factorial)) :
    ∃ F : Lp ℂ 2 (volume : Measure ℝ), ∀ k, bargmannTaylorCoeff F k = a k := by
  set ν : ℕ → ℝ := fun k => √(√π * 2 ^ k * k.factorial)
  have hν : ∀ k, 0 < ν k := fun k => Real.sqrt_pos.2 (by positivity)
  have hν2 : ∀ k, ν k ^ 2 = √π * 2 ^ k * k.factorial := fun k => Real.sq_sqrt (by positivity)
  set v : ℕ → ℂ := fun k => ((√2 * ν k : ℝ) : ℂ) * a k
  have hv : Memℓp v 2 := by
    refine memℓp_gen ?_
    have hpi : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
    refine (ha.mul_left (√π)⁻¹).congr fun k => ?_
    simp only [v, ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by have := hν k; positivity : (0 : ℝ) ≤ √2 * ν k), mul_pow, hν2,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    field_simp
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring
  refine ⟨hermiteHilbertBasis.repr.symm ⟨v, hv⟩, fun k => ?_⟩
  have hb : inner ℂ (hermiteHilbertBasis k) (hermiteHilbertBasis.repr.symm ⟨v, hv⟩) = v k := by
    rw [← HilbertBasis.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  rw [coe_hermiteHilbertBasis, normalizedHermiteLp, inner_smul_left, Complex.conj_ofReal] at hb
  have hh : inner ℂ (hermiteLp k) (hermiteHilbertBasis.repr.symm ⟨v, hv⟩) = (ν k : ℂ) * v k := by
    have hne : (ν k : ℂ) ≠ 0 := by exact_mod_cast (hν k).ne'
    have : (((ν k)⁻¹ : ℝ) : ℂ) = ((ν k : ℂ))⁻¹ := by push_cast; ring
    rw [this, ← div_eq_inv_mul, div_eq_iff hne] at hb
    rw [hb]; ring
  rw [bargmannTaylorCoeff, hh]
  simp only [v]
  have hν' : ((√π * 2 ^ k * k.factorial : ℝ) : ℂ) = (ν k : ℂ) * ν k := by
    rw [← hν2 k]; push_cast; ring
  rw [hν']
  have hne : (ν k : ℂ) ≠ 0 := by exact_mod_cast (hν k).ne'
  field_simp
  rw [← Complex.ofReal_mul, show 1 / √2 * (√2 * ν k) = ν k by field_simp]

/-- **Every weighted-`ℓ²` power series times `e^{−z²/4}` is in the image of `U`**: for
`∑ₖ |aₖ|² 2π 2ᵏ k! < ∞`, some `F ∈ L²(ℝ, ℂ)` has `e^{z²/4} U[F](z) = ∑ₖ aₖ zᵏ` at every `z`. -/
theorem exists_hasSum_mul_pow_eq_segalBargmannC {a : ℕ → ℂ}
    (ha : Summable fun k => ‖a k‖ ^ 2 * (2 * π * 2 ^ k * k.factorial)) :
    ∃ F : Lp ℂ 2 (volume : Measure ℝ), ∀ z : ℂ,
      HasSum (fun k => a k * z ^ k) (cexp (z ^ 2 / 4) * segalBargmannC F z) := by
  obtain ⟨F, hF⟩ := exists_hasSum_bargmannTaylorCoeff ha
  exact ⟨F, fun z => by simpa [hF] using hasSum_bargmannTaylorCoeff F z⟩

/-! ### The rescaled Hermite functions and the `L²` Fourier transform -/

/-- `𝓕[f(a ·)](ξ) = a⁻¹ 𝓕f(ξ/a)` for `a > 0`. -/
theorem fourier_comp_mul_left {f : ℝ → ℂ} {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x => f (a * x)) ξ = (a⁻¹ : ℂ) * 𝓕 f (a⁻¹ * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
  have h := Measure.integral_comp_mul_left
    (fun v : ℝ => cexp (↑(-2 * π * v * (a⁻¹ * ξ)) * I) • f v) a
  rw [abs_of_pos (inv_pos.2 ha), Complex.real_smul] at h
  have hint : (fun x : ℝ => cexp (↑(-2 * π * x * ξ) * I) • f (a * x)) =
      fun x => cexp (↑(-2 * π * (a * x) * (a⁻¹ * ξ)) * I) • f (a * x) := funext fun x => by
    congr 4
    field_simp
  rw [hint, h, Complex.ofReal_inv]

/-- The rescaled Hermite functions `φₖ(x) = hₖ(√(2π) x)`. -/
def scaledHermite (k : ℕ) (x : ℝ) : ℝ := hermiteFunction k (√(2 * π) * x)

/-- **The rescaled Hermite functions are eigenfunctions of the Fourier transform**:
`𝓕 φₖ = (−i)ᵏ φₖ`. -/
theorem fourier_scaledHermite (k : ℕ) :
    𝓕 (fun x => (scaledHermite k x : ℂ)) = fun ξ => (-I) ^ k * scaledHermite k ξ := by
  have ha : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  funext ξ
  have h := fourier_comp_mul_left (f := fun y => (hermiteFunction k y : ℂ)) ha ξ
  rw [show (fun x => (scaledHermite k x : ℂ)) = fun x => (hermiteFunction k (√(2 * π) * x) : ℂ)
    from rfl, h, fourier_hermiteFunction]
  simp only
  rw [show 2 * π * ((√(2 * π))⁻¹ * ξ) = √(2 * π) * ξ by field_simp; rw [Real.sq_sqrt (by positivity)]]
  rw [scaledHermite]
  field_simp

theorem integrable_scaledHermite (k : ℕ) : Integrable (scaledHermite k) :=
  (integrable_hermiteFunction k).comp_mul_left' (Real.sqrt_pos.2 (by positivity)).ne'

theorem memLp_scaledHermite (k : ℕ) : MemLp (scaledHermite k) 2 volume := by
  have hc : Continuous (scaledHermite k) := by
    unfold scaledHermite hermiteFunction; fun_prop
  rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
  exact (memLp_hermiteFunction k).integrable_sq.comp_mul_left'
    (Real.sqrt_pos.2 (by positivity)).ne'

/-- `φₖ` as an element of `L²(ℝ, ℂ)`. -/
def scaledHermiteLp (k : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_scaledHermite k).ofReal.toLp _

/-- **The `L²` Fourier transform is diagonal on the rescaled Hermite functions**:
`𝓕 φₖ = (−i)ᵏ φₖ` in `L²(ℝ, ℂ)`, so `𝓕⁴ φₖ = φₖ`. -/
theorem fourier_scaledHermiteLp (k : ℕ) :
    𝓕 (scaledHermiteLp k) = (-I) ^ k • scaledHermiteLp k := by
  refine Lp.ext ?_
  have h := coeFn_fourier_toLp_ae_eq (integrable_scaledHermite k).ofReal
    (memLp_scaledHermite k).ofReal
  refine h.trans ?_
  filter_upwards [Lp.coeFn_smul ((-I) ^ k) (scaledHermiteLp k),
    ((memLp_scaledHermite k).ofReal (K := ℂ)).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul]
  refine (congrFun (fourier_scaledHermite k) ξ).trans ?_
  change _ = (-I) ^ k * (((memLp_scaledHermite k).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) ξ
  rw [h2]
  rfl

/-- **The rescaled Hermite functions are complete in `L²(ℝ, ℂ)`**: an `F` orthogonal to every
`φₖ = hₖ(√(2π) ·)` vanishes, `F(·/√(2π))` being orthogonal to every `hₖ`. -/
theorem eq_zero_of_inner_scaledHermiteLp {F : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ∀ k, inner ℂ (scaledHermiteLp k) F = 0) : F = 0 := by
  set a : ℝ := √(2 * π)
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  set G : ℝ → ℂ := fun y => (F : ℝ → ℂ) (a⁻¹ * y)
  have hqa : QuasiMeasurePreserving (fun y : ℝ => a⁻¹ * y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (inv_ne_zero ha.ne')
  have hqb : QuasiMeasurePreserving (fun y : ℝ => a * y) volume volume :=
    Measure.quasiMeasurePreserving_smul volume ha.ne'
  have hGm : AEStronglyMeasurable G volume :=
    (Lp.aestronglyMeasurable F).comp_quasiMeasurePreserving hqa
  have hG : MemLp G 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hGm]
    exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).1 (Lp.memLp F)).comp_mul_left'
      (inv_ne_zero ha.ne')
  have hG0 : hG.toLp G = 0 := eq_zero_of_inner_hermiteLp fun k => by
    have hk := h k
    rw [L2.inner_def] at hk ⊢
    have e1 : (∫ y, inner ℂ ((hermiteLp k : ℝ → ℂ) y) ((hG.toLp G : ℝ → ℂ) y)) =
        ∫ y, conj ((hermiteFunction k y : ℂ)) * G y := by
      refine integral_congr_ae ?_
      filter_upwards [((memLp_hermiteFunction k).ofReal (K := ℂ)).coeFn_toLp, hG.coeFn_toLp]
        with y h1 h2
      change inner ℂ ((((memLp_hermiteFunction k).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y) _ = _
      rw [h1, h2, RCLike.inner_apply']
      rfl
    have e2 : (∫ y, inner ℂ ((scaledHermiteLp k : ℝ → ℂ) y) ((F : ℝ → ℂ) y)) =
        ∫ x, conj ((hermiteFunction k (a * x) : ℂ)) * (F : ℝ → ℂ) x := by
      refine integral_congr_ae ?_
      filter_upwards [((memLp_scaledHermite k).ofReal (K := ℂ)).coeFn_toLp] with y h1
      change inner ℂ ((((memLp_scaledHermite k).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y) _ = _
      rw [h1, RCLike.inner_apply']
      rfl
    have e3 := Measure.integral_comp_mul_left
      (fun y => conj ((hermiteFunction k y : ℂ)) * G y) a
    rw [abs_of_pos (inv_pos.2 ha)] at e3
    have e4 : (fun x => conj ((hermiteFunction k (a * x) : ℂ)) * G (a * x)) =
        fun x => conj ((hermiteFunction k (a * x) : ℂ)) * (F : ℝ → ℂ) x := funext fun x => by
      simp only [G, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    rw [e4, ← e2, hk] at e3
    rw [e1]
    have := e3.symm
    rw [Complex.real_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast (inv_pos.2 ha).ne')
  -- `G = 0` a.e., so `F = 0` a.e.
  have hGae : G =ᵐ[volume] 0 := by
    have h1 := hG.coeFn_toLp
    rw [hG0] at h1
    exact h1.symm.trans (Lp.coeFn_zero ℂ 2 volume)
  have h2 : (F : ℝ → ℂ) =ᵐ[volume] 0 := (hqb.ae_eq_comp hGae).mono fun x hx => by
    simpa [G, ← mul_assoc, inv_mul_cancel₀ ha.ne'] using hx
  exact Lp.ext (h2.trans (Lp.coeFn_zero ℂ 2 volume).symm)

/-- The span of the `φₖ` is dense in `L²(ℝ, ℂ)`. -/
theorem dense_span_scaledHermiteLp :
    Dense (Submodule.span ℂ (Set.range scaledHermiteLp) : Set (Lp ℂ 2 (volume : Measure ℝ))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro F hF
  exact eq_zero_of_inner_scaledHermiteLp fun k =>
    Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hF

/-- **`𝓕⁴ = 1` on `L²(ℝ, ℂ)`**: the continuous `𝓕⁴` and the identity agree on the `φₖ`, where
`𝓕⁴ φₖ = (−i)^{4k} φₖ = φₖ`, and the `φₖ` span a dense subspace. -/
theorem fourier_fourier_fourier_fourier_Lp (F : Lp ℂ 2 (volume : Measure ℝ)) :
    𝓕 (𝓕 (𝓕 (𝓕 F))) = F := by
  set L := Lp.fourierTransformₗᵢ ℝ ℂ
  set T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
    (((L.trans L).trans L).trans L).toContinuousLinearEquiv.toContinuousLinearMap
  have hT : T = ContinuousLinearMap.id ℂ _ := by
    refine ContinuousLinearMap.ext_on dense_span_scaledHermiteLp ?_
    rintro _ ⟨k, rfl⟩
    have h1 : L (scaledHermiteLp k) = (-I) ^ k • scaledHermiteLp k := fourier_scaledHermiteLp k
    change L (L (L (L (scaledHermiteLp k)))) = scaledHermiteLp k
    simp only [h1, map_smul, smul_smul, ← pow_add]
    rw [show k + k + k + k = 4 * k by ring, pow_mul,
      show (-I : ℂ) ^ 4 = 1 by rw [neg_pow, Complex.I_pow_four]; norm_num, one_pow, one_smul]
  exact congrArg (fun T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) => T F) hT

/-- `⟨φⱼ, φₖ⟩ = (2π)^{−1/2} ⟨hⱼ, hₖ⟩`. -/
theorem inner_scaledHermiteLp (j k : ℕ) :
    inner ℂ (scaledHermiteLp j) (scaledHermiteLp k) =
      (((√(2 * π))⁻¹ * if j = k then √π * 2 ^ k * k.factorial else 0 : ℝ) : ℂ) := by
  have ha : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)
  rw [L2.inner_def]
  have e : (∫ y, inner ℂ ((scaledHermiteLp j : ℝ → ℂ) y) ((scaledHermiteLp k : ℝ → ℂ) y)) =
      ∫ x, ((hermiteFunction j (√(2 * π) * x) * hermiteFunction k (√(2 * π) * x) : ℝ) : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [((memLp_scaledHermite j).ofReal (K := ℂ)).coeFn_toLp,
      ((memLp_scaledHermite k).ofReal (K := ℂ)).coeFn_toLp] with y h1 h2
    change inner ℂ ((((memLp_scaledHermite j).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y)
      ((((memLp_scaledHermite k).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y) = _
    rw [h1, h2, RCLike.inner_apply']
    simp [scaledHermite]
  rw [e, Measure.integral_comp_mul_left
    (fun y => ((hermiteFunction j y * hermiteFunction k y : ℝ) : ℂ)) (√(2 * π)),
    abs_of_pos (inv_pos.2 ha), integral_complex_ofReal, integral_hermiteFunction_mul,
    Complex.real_smul, ← Complex.ofReal_mul]

/-- The normalized rescaled Hermite functions. -/
def normalizedScaledHermiteLp (k : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (((√((√(2 * π))⁻¹ * (√π * 2 ^ k * k.factorial)))⁻¹ : ℝ) : ℂ) • scaledHermiteLp k

theorem orthonormal_normalizedScaledHermiteLp : Orthonormal ℂ normalizedScaledHermiteLp := by
  rw [orthonormal_iff_ite]
  intro j k
  simp only [normalizedScaledHermiteLp, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_scaledHermiteLp]
  split_ifs with hjk
  · subst hjk
    have hp : 0 < (√(2 * π))⁻¹ * (√π * 2 ^ j * j.factorial) := by positivity
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne', Complex.ofReal_one]
  · simp

/-- **The Fourier–Hermite basis** of `L²(ℝ, ℂ)`: the normalized `φₖ`, eigenvectors of `𝓕`. -/
def fourierHermiteHilbertBasis : HilbertBasis ℕ ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_normalizedScaledHermiteLp (by
    rw [Submodule.eq_bot_iff]
    intro F hF
    refine eq_zero_of_inner_scaledHermiteLp fun k => ?_
    have h := Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (Set.mem_range_self k)) hF
    rw [normalizedScaledHermiteLp, inner_smul_left, Complex.conj_ofReal] at h
    have hp : 0 < (√(2 * π))⁻¹ * (√π * 2 ^ k * k.factorial) := by positivity
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast inv_ne_zero (Real.sqrt_pos.2 hp).ne'))

theorem coe_fourierHermiteHilbertBasis : ⇑fourierHermiteHilbertBasis = normalizedScaledHermiteLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **The spectral decomposition of the `L²` Fourier transform**:
`𝓕 F = ∑ₖ (−i)ᵏ ⟨ψₖ, F⟩ ψₖ` in the Fourier–Hermite basis. -/
theorem hasSum_fourier_fourierHermite (F : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun k => ((-I) ^ k * inner ℂ (fourierHermiteHilbertBasis k) F) •
      fourierHermiteHilbertBasis k) (𝓕 F) := by
  set L := Lp.fourierTransformₗᵢ ℝ ℂ
  have h := (fourierHermiteHilbertBasis.hasSum_repr F).map L L.continuous
  refine h.congr_fun fun k => ?_
  have hb : L (normalizedScaledHermiteLp k) = (-I) ^ k • normalizedScaledHermiteLp k := by
    rw [normalizedScaledHermiteLp, map_smul,
      show L (scaledHermiteLp k) = _ from fourier_scaledHermiteLp k, smul_comm]
  change _ = L (_ • _)
  rw [map_smul, HilbertBasis.repr_apply_apply, coe_fourierHermiteHilbertBasis, hb, smul_smul,
    mul_comm]

end CliffordAnalysis
