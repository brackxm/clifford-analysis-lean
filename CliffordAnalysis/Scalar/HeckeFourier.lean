/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Scalar.Fischer
public import ClassicalAnalysis.Fourier.RieszFourier
public import ClassicalAnalysis.Fourier.UnitaryFourier
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The Hecke identity and the Fourier transform of `|x|^λ H_p`

Plan item 6, step `6a`. For a harmonic polynomial `H` homogeneous of degree `p` on `ℝ^d`
(`ScalarHarmonic`, `MvPolynomial.IsHomogeneous`), with mathlib's normalization
`𝓕 f(ξ) = ∫ e^{−2πi⟨x, ξ⟩} f(x) dx`:

* `polyEval`, `polyGauss` — `H` as a function on `EuclideanSpace ℝ (Fin d)` and `H(x) e^{−π|x|²}`;
* `exists_abs_polyEval_le`, `integrable_norm_pow_mul_polyGauss` — polynomial growth, so
  `|x|^k H(x) e^{−π|x|²}` is integrable;
* `hasFDerivAt_polyEval`, `fderiv_polyGauss_single` — `∂ⱼ(H e^{−π|x|²}) = (∂ⱼH − 2πxⱼH) e^{−π|x|²}`;
* `polyEval_smul`, `exists_abs_polyEval_le_norm_pow` — `H(cx) = cᵖ H(x)` and `|H(x)| ≤ C|x|ᵖ`;
* `fourierPolyGauss`, `fourier_polyGauss_add_C_mul`, `fourier_polyGauss_sum`, `fourier_clm_apply`,
  `fourier_polyGauss_C` — `𝓕[q e^{−π|x|²}]`, its linearity in `q`, and the Gaussian's self-duality;
* `fderiv_fourier_polyGauss_single`, `fourier_polyGauss_pderiv` — `∂ⱼ𝓕[q e^{−π|x|²}] =
  −2πi 𝓕[xⱼ q e^{−π|x|²}]` and `2πiξⱼ 𝓕[q e^{−π|x|²}] = 𝓕[∂ⱼq e^{−π|x|²}] − 2π 𝓕[xⱼ q e^{−π|x|²}]`;
* `fourier_polyGauss_zero_of_harmonic`, `scalarHarmonic_pderiv` — `∫ H e^{−π|x|²} = 0` for `H`
  harmonic of degree `≥ 1` (Euler's identity and `∫ ∂ⱼ(·) = 0`), and `∂ⱼH` is harmonic;
* `fourierPolyGauss_of_harmonic` — **the Hecke identity** `𝓕[H e^{−π|x|²}] = (−i)ᵖ H e^{−π|ξ|²}`, by
  induction on `p`: `e^{π|ξ|²}𝓕[H e^{−π|x|²}] − (−i)ᵖ H` has zero gradient and vanishes at `0`;
* `unitaryFourier_polyEval_mul_gaussian` — the Hecke identity for the unitary transform of
  `ClassicalAnalysis/Fourier/UnitaryFourier.lean`: `F[H e^{−|x|²/2}] = (−i)ᵖ H e^{−|y|²/2}`;
* `fourier_comp_smul`, `integral_gaussian_polyEval_smul_fourier` — scaling, and
  `∫ e^{−πt|x|²} H 𝓕φ = (−i)ᵖ t^{−d/2−p} ∫ e^{−π|ξ|²/t} H φ`;
* `integrable_norm_rpow_neg_polyEval_smul`, `integral_norm_rpow_neg_polyEval_smul_fourier` —
  **the Fourier transform of `|x|^{−a} H`**, `p < a < d + p`: `(−i)ᵖ π^{a−d/2−p}
  Γ((d + 2p − a)/2)/Γ(a/2) |ξ|^{a−d−2p} H(ξ)`, as tempered distributions, by Gaussian subordination
  and Fubini twice as in `ClassicalAnalysis/Fourier/RieszFourier.lean`, which is the case `p = 0` [BDKD06, §4].

The Hecke identity is classical; the proof here is an induction on the degree that needs only the
two derivative identities of the Fourier transform. The source pinned is [BDKD06, §4], whose proof of
`F[T*_{λ,p}] = i^{−p}T*_{−λ−m−2p,p}` starts from the strip formula and cites Stein–Weiss for it;
Stein–Weiss itself is not in the reference key.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {d : ℕ}

/-- A real polynomial as a function on `EuclideanSpace ℝ (Fin d)`. -/
def polyEval (q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  MvPolynomial.eval (fun i => x i) q

/-- `q(x) e^{−π|x|²}`, real. -/
def polyGauss (q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  polyEval q x * rexp (-(π * ‖x‖ ^ 2))

theorem continuous_polyEval (q : MvPolynomial (Fin d) ℝ) : Continuous (polyEval q) :=
  (MvPolynomial.continuous_eval q).comp (by fun_prop)

theorem continuous_polyGauss (q : MvPolynomial (Fin d) ℝ) : Continuous (polyGauss q) :=
  (continuous_polyEval q).mul (by fun_prop)

/-- **Polynomial growth**: `|q(x)| ≤ C (1 + |x|)^N`. -/
theorem exists_abs_polyEval_le (q : MvPolynomial (Fin d) ℝ) :
    ∃ C N, 0 ≤ C ∧ ∀ x, |polyEval q x| ≤ C * (1 + ‖x‖) ^ N := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x => by simp [polyEval]⟩
  | add p q hp hq =>
    obtain ⟨C₁, N₁, h₁, hp⟩ := hp
    obtain ⟨C₂, N₂, h₂, hq⟩ := hq
    refine ⟨C₁ + C₂, N₁ + N₂, by positivity, fun x => ?_⟩
    have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := le_add_of_nonneg_right (norm_nonneg x)
    have e₁ := pow_le_pow_right₀ h1 (Nat.le_add_right N₁ N₂)
    have e₂ := pow_le_pow_right₀ h1 (Nat.le_add_left N₂ N₁)
    calc |polyEval (p + q) x| ≤ |polyEval p x| + |polyEval q x| := by
          simp only [polyEval, map_add]; exact abs_add_le _ _
      _ ≤ C₁ * (1 + ‖x‖) ^ N₁ + C₂ * (1 + ‖x‖) ^ N₂ := add_le_add (hp x) (hq x)
      _ ≤ C₁ * (1 + ‖x‖) ^ (N₁ + N₂) + C₂ * (1 + ‖x‖) ^ (N₁ + N₂) := by gcongr
      _ = (C₁ + C₂) * (1 + ‖x‖) ^ (N₁ + N₂) := by ring
  | mul_X p i hp =>
    obtain ⟨C, N, h0, hp⟩ := hp
    refine ⟨C, N + 1, h0, fun x => ?_⟩
    have hxi : |x i| ≤ 1 + ‖x‖ :=
      (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_left zero_le_one)
    calc |polyEval (p * MvPolynomial.X i) x| = |polyEval p x| * |x i| := by
          simp [polyEval, abs_mul]
      _ ≤ C * (1 + ‖x‖) ^ N * (1 + ‖x‖) :=
          mul_le_mul (hp x) hxi (abs_nonneg _) (by positivity)
      _ = C * (1 + ‖x‖) ^ (N + 1) := by ring

/-- `r^k (1 + r)^N e^{−πr²}` is integrable on `(0, ∞)`. -/
theorem integrableOn_pow_mul_one_add_pow_mul_exp (k N : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ k * (1 + r) ^ N * rexp (-(π * r ^ 2))) (Ioi 0) := by
  have hexp : ∀ r : ℝ, r ^ k * (1 + r) ^ N * rexp (-(π * r ^ 2)) =
      ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (r ^ (k + i) * rexp (-π * r ^ 2)) := by
    intro r
    rw [add_comm (1 : ℝ) r, add_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, pow_add]
    ring_nf
  simp_rw [hexp]
  refine integrable_finsetSum _ fun i _ => (Integrable.const_mul ?_ _).integrableOn
  have := integrable_rpow_mul_exp_neg_mul_sq (b := π) pi_pos (s := ((k + i : ℕ) : ℝ))
    (by have := Nat.cast_nonneg (α := ℝ) (k + i); linarith)
  simpa only [Real.rpow_natCast, neg_mul] using this

/-- **`|x|^k q(x) e^{−π|x|²}` is integrable**, `d ≥ 1`. -/
theorem integrable_norm_pow_mul_polyGauss (hd : 0 < d) (q : MvPolynomial (Fin d) ℝ) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ ^ k * |polyGauss q x|) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  obtain ⟨C, N, hC, hq⟩ := exists_abs_polyEval_le q
  set g : ℝ → ℝ := fun r => C * (r ^ k * (1 + r) ^ N * rexp (-(π * r ^ 2))) with hg
  have hgi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => g ‖x‖) := by
    rw [integrable_fun_norm_addHaar]
    have h := (integrableOn_pow_mul_one_add_pow_mul_exp (Module.finrank ℝ
      (EuclideanSpace ℝ (Fin d)) - 1 + k) N).const_mul C
    refine IntegrableOn.congr_fun h (fun r _ => ?_) measurableSet_Ioi
    simp only [hg, smul_eq_mul, pow_add]
    ring
  refine hgi.mono' (((continuous_norm.pow k).mul (continuous_polyGauss q).abs).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (pow_nonneg (norm_nonneg x) k), polyGauss, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have := hq x
  simp only [hg]
  have he := Real.exp_pos (-(π * ‖x‖ ^ 2))
  calc ‖x‖ ^ k * (|polyEval q x| * rexp (-(π * ‖x‖ ^ 2)))
      ≤ ‖x‖ ^ k * (C * (1 + ‖x‖) ^ N * rexp (-(π * ‖x‖ ^ 2))) := by gcongr
    _ = C * (‖x‖ ^ k * (1 + ‖x‖) ^ N * rexp (-(π * ‖x‖ ^ 2))) := by ring

/-- **The derivative of a polynomial**: `Dq(x) = ∑ⱼ ∂ⱼq(x) eⱼ*`. -/
theorem hasFDerivAt_polyEval (q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (polyEval q)
      (∑ j, polyEval (MvPolynomial.pderiv j q) x • EuclideanSpace.proj (𝕜 := ℝ) j) x := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    have h := hasFDerivAt_const (𝕜 := ℝ) a x
    have e : polyEval (d := d) (MvPolynomial.C a) = fun _ => a := by funext y; simp [polyEval]
    rw [e]
    refine h.congr_fderiv ?_
    simp [polyEval]
  | add p q hp hq =>
    have e : polyEval (p + q) = fun y => polyEval p y + polyEval q y := by
      funext y; simp [polyEval]
    rw [e]
    refine (hp.add hq).congr_fderiv ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [polyEval, add_smul]
  | mul_X p i hp =>
    have hX : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y i)
        (EuclideanSpace.proj (𝕜 := ℝ) i) x := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    have h := hp.mul hX
    have heq : polyEval (p * MvPolynomial.X i) = fun y => polyEval p y * y i := by
      funext y; simp [polyEval]
    rw [heq]
    refine h.congr_fderiv ?_
    ext v
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, add_apply, smul_eq_mul, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X, polyEval, map_add, map_mul, Finset.mul_sum, PiLp.proj_apply,
      MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    simp only [apply_ite (MvPolynomial.eval _), map_one, map_zero, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by ring

/-- **Homogeneity**: `q(c x) = cᵖ q(x)` for `q` homogeneous of degree `p`. -/
theorem polyEval_smul {p : ℕ} {q : MvPolynomial (Fin d) ℝ} (hh : q.IsHomogeneous p) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : polyEval q (c • x) = c ^ p * polyEval q x := by
  simp only [polyEval, MvPolynomial.eval_eq', PiLp.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ i, m i = p := by
    have := hh (MvPolynomial.mem_support_iff.1 hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  rw [Finset.prod_pow_eq_pow_sum, hdeg]
  ring

/-- **The bound `|q(x)| ≤ C |x|ᵖ`** for `q` homogeneous of degree `p`. -/
theorem exists_abs_polyEval_le_norm_pow {p : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hh : q.IsHomogeneous p) : ∃ C, 0 ≤ C ∧ ∀ x, |polyEval q x| ≤ C * ‖x‖ ^ p := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).exists_bound_of_continuousOn
    (continuous_polyEval q).continuousOn
  refine ⟨max C 0 + |polyEval q 0|, by positivity, fun x => ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · rw [pow_zero, mul_one]
      exact le_add_of_nonneg_left (le_max_right _ _)
    · have h0 := polyEval_smul hh 0 0
      rw [zero_smul, zero_pow hp.ne', zero_mul] at h0
      rw [h0, abs_zero]; positivity
  · have hn := norm_pos_iff.2 hx
    have hu : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      simp [norm_smul, hn.ne']
    have := hC _ hu
    rw [polyEval_smul hh, Real.norm_eq_abs, abs_mul, inv_pow, abs_inv,
      abs_of_pos (pow_pos hn p)] at this
    calc |polyEval q x| = ‖x‖ ^ p * ((‖x‖ ^ p)⁻¹ * |polyEval q x|) := by field_simp
      _ ≤ ‖x‖ ^ p * max C 0 := by gcongr; exact this.trans (le_max_left _ _)
      _ ≤ (max C 0 + |polyEval q 0|) * ‖x‖ ^ p := by
        rw [mul_comm]; gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

/-! ## The weights `q(x) e^{−π|x|²}` and their Fourier transforms -/

theorem polyGauss_add_C_mul (a b : MvPolynomial (Fin d) ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    polyGauss (a + MvPolynomial.C c * b) x = polyGauss a x + c * polyGauss b x := by
  simp [polyGauss, polyEval]; ring

theorem polyGauss_X_mul (q : MvPolynomial (Fin d) ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    polyGauss (MvPolynomial.X j * q) x = x j * polyGauss q x := by
  simp [polyGauss, polyEval]; ring

/-- The Gaussian's derivative, `D e^{−π|x|²} = e^{−π|x|²} (−2π) ⟨x, ·⟩`. -/
theorem hasFDerivAt_gaussian_one (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => rexp (-(π * ‖y‖ ^ 2)))
      (rexp (-(π * ‖x‖ ^ 2)) • ((-(2 * π)) • innerSL ℝ x)) x := by
  simpa using hasFDerivAt_gaussian_div 1 x

theorem hasFDerivAt_polyGauss (q : MvPolynomial (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (polyGauss q) (polyEval q x • (rexp (-(π * ‖x‖ ^ 2)) • ((-(2 * π)) • innerSL ℝ x)) +
      rexp (-(π * ‖x‖ ^ 2)) •
        ∑ j, polyEval (MvPolynomial.pderiv j q) x • EuclideanSpace.proj (𝕜 := ℝ) j) x :=
  (hasFDerivAt_polyEval q x).mul (hasFDerivAt_gaussian_one x)

theorem differentiable_polyGauss (q : MvPolynomial (Fin d) ℝ) : Differentiable ℝ (polyGauss q) :=
  fun x => (hasFDerivAt_polyGauss q x).differentiableAt

/-- **`∂ⱼ(q e^{−π|x|²}) = (∂ⱼq − 2π xⱼ q) e^{−π|x|²}`**. -/
theorem fderiv_polyGauss_single (q : MvPolynomial (Fin d) ℝ) (j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (polyGauss q) x (EuclideanSpace.single j 1) =
      polyGauss (MvPolynomial.pderiv j q - MvPolynomial.C (2 * π) * MvPolynomial.X j * q) x := by
  rw [(hasFDerivAt_polyGauss q x).fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, FunLike.coe_sum, Finset.sum_apply,
    PiLp.proj_apply, smul_eq_mul]
  simp [PiLp.single_apply, polyGauss, polyEval, Finset.sum_ite_eq']
  ring

/-- A continuous linear functional on `ℝ^d` through its values on the basis. -/
theorem clm_eq_sum_single {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : EuclideanSpace ℝ (Fin d) →L[ℝ] F) :
    L = ∑ j, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (L (EuclideanSpace.single j 1)) := by
  ext v
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

variable (hd : 0 < d)
include hd

theorem integrable_polyGauss (q : MvPolynomial (Fin d) ℝ) : Integrable (polyGauss q) := by
  have := integrable_norm_pow_mul_polyGauss hd q 0
  simp only [pow_zero, one_mul] at this
  exact (integrable_norm_iff (continuous_polyGauss q).aestronglyMeasurable).1
    (by simpa [Real.norm_eq_abs] using this)

theorem integrable_ofReal_polyGauss (q : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x => (polyGauss q x : ℂ)) :=
  (integrable_polyGauss hd q).ofReal

theorem integrable_norm_mul_ofReal_polyGauss (q : MvPolynomial (Fin d) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖ * ‖(polyGauss q x : ℂ)‖) := by
  have := integrable_norm_pow_mul_polyGauss hd q 1
  simpa [Complex.norm_real, Real.norm_eq_abs] using this

/-- **Linearity**: `𝓕[(a + c b) e^{−π|x|²}] = 𝓕[a e^{−π|x|²}] + c 𝓕[b e^{−π|x|²}]`. -/
theorem fourier_polyGauss_add_C_mul (a b : MvPolynomial (Fin d) ℝ) (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => (polyGauss (a + MvPolynomial.C c * b) x : ℂ)) ξ =
      𝓕 (fun x => (polyGauss a x : ℂ)) ξ + c * 𝓕 (fun x => (polyGauss b x : ℂ)) ξ := by
  simp only [polyGauss_add_C_mul, Complex.ofReal_add, Complex.ofReal_mul]
  have ha : Integrable (fun v => 𝐞 (-⟪v, ξ⟫_ℝ) • (polyGauss a v : ℂ)) :=
    (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (EuclideanSpace ℝ (Fin d)))
      Real.continuous_fourierChar continuous_inner ξ).2 (integrable_ofReal_polyGauss hd a)
  have hb : Integrable (fun v => 𝐞 (-⟪v, ξ⟫_ℝ) • (polyGauss b v : ℂ)) :=
    (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (EuclideanSpace ℝ (Fin d)))
      Real.continuous_fourierChar continuous_inner ξ).2 (integrable_ofReal_polyGauss hd b)
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul,
    ← integral_add ha (hb.const_mul _)]
  congr 1
  funext x
  simp only [smul_eq_mul, Circle.smul_def]
  ring

omit hd in
/-- `(𝓕G)(ξ)(v) = 𝓕(G(·)(v))(ξ)` for an integrable `G` with values in linear functionals. -/
theorem fourier_clm_apply {G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ}
    (hG : Integrable G) (ξ v : EuclideanSpace ℝ (Fin d)) :
    𝓕 G ξ v = 𝓕 (fun x => G x v) ξ := by
  have h : Integrable (fun x => 𝐞 (-⟪x, ξ⟫_ℝ) • G x) :=
    (VectorFourier.fourierIntegral_convergent_iff (L := innerₗ (EuclideanSpace ℝ (Fin d)))
      Real.continuous_fourierChar continuous_inner ξ).2 hG
  rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply h]
  rfl

omit hd in
/-- `𝓕[q e^{−π|x|²}]`. -/
def fourierPolyGauss (q : MvPolynomial (Fin d) ℝ) : EuclideanSpace ℝ (Fin d) → ℂ :=
  𝓕 (fun x : EuclideanSpace ℝ (Fin d) => ((polyGauss q x : ℝ) : ℂ))

theorem fourierPolyGauss_add_C_mul (a b : MvPolynomial (Fin d) ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierPolyGauss (a + MvPolynomial.C c * b) ξ = fourierPolyGauss a ξ + c * fourierPolyGauss b ξ :=
  fourier_polyGauss_add_C_mul hd a b c ξ

/-- **The derivative of the transform**: `∂ⱼ𝓕[q e^{−π|x|²}] = −2πi 𝓕[xⱼ q e^{−π|x|²}]`. -/
theorem fderiv_fourier_polyGauss_single (q : MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    fderiv ℝ (fourierPolyGauss q) ξ (EuclideanSpace.single j 1) =
      -(2 * π * Complex.I) * fourierPolyGauss (MvPolynomial.X j * q) ξ := by
  rw [fourierPolyGauss, fourierPolyGauss]
  set f := fun x : EuclideanSpace ℝ (Fin d) => ((polyGauss q x : ℝ) : ℂ) with hf
  have hG : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) f) := by
    refine ((integrable_norm_mul_ofReal_polyGauss hd q).const_mul
      (2 * π * ‖innerSL ℝ (E := EuclideanSpace ℝ (Fin d))‖)).mono'
      ((integrable_ofReal_polyGauss hd q).aestronglyMeasurable.fourierSMulRight)
      (Eventually.of_forall fun x => ?_)
    have := VectorFourier.norm_fourierSMulRight_le (innerSL ℝ) f x
    calc _ ≤ _ := this
      _ = _ := by ring
  rw [Real.fderiv_fourier (integrable_ofReal_polyGauss hd q)
    (integrable_norm_mul_ofReal_polyGauss hd q), fourier_clm_apply hG]
  have e : (fun x => VectorFourier.fourierSMulRight (innerSL ℝ) f x (EuclideanSpace.single j 1)) =
      (-(2 * π * Complex.I)) • fun x => ((polyGauss (MvPolynomial.X j * q) x : ℝ) : ℂ) := by
    funext x
    simp only [VectorFourier.fourierSMulRight_apply, Pi.smul_apply, hf, polyGauss_X_mul]
    rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]
    simp [smul_eq_mul]
  rw [e]
  exact congrFun (VectorFourier.fourierIntegral_const_smul _ _ _ _ _) ξ

/-- **The transform of the derivative**:
`2πi ξⱼ 𝓕[q e^{−π|x|²}] = 𝓕[∂ⱼq e^{−π|x|²}] − 2π 𝓕[xⱼ q e^{−π|x|²}]`. -/
theorem fourier_polyGauss_pderiv (q : MvPolynomial (Fin d) ℝ) (ξ : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    2 * π * Complex.I * ξ j * fourierPolyGauss q ξ =
      fourierPolyGauss (MvPolynomial.pderiv j q) ξ - 2 * π * fourierPolyGauss (MvPolynomial.X j * q) ξ := by
  simp only [fourierPolyGauss]
  set f := fun x : EuclideanSpace ℝ (Fin d) => ((polyGauss q x : ℝ) : ℂ) with hf
  have hfd : ∀ x, HasFDerivAt f (Complex.ofRealCLM.comp (fderiv ℝ (polyGauss q) x)) x := fun x =>
    Complex.ofRealCLM.hasFDerivAt.comp x (differentiable_polyGauss q x).hasFDerivAt
  have hdiff : Differentiable ℝ f := fun x => (hfd x).differentiableAt
  obtain ⟨r, hr⟩ : ∃ r : Fin d → MvPolynomial (Fin d) ℝ,
      r = fun k => MvPolynomial.pderiv k q - MvPolynomial.C (2 * π) * MvPolynomial.X k * q :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ,
      M = fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (1 : ℂ) := ⟨_, rfl⟩
  have hsum : fderiv ℝ f = fun x => ∑ k, ((polyGauss (r k) x : ℝ) : ℂ) • M k := by
    funext x
    rw [(hfd x).fderiv, clm_eq_sum_single (Complex.ofRealCLM.comp (fderiv ℝ (polyGauss q) x))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.comp_apply, fderiv_polyGauss_single, hr]
    ext v
    simp [hM, mul_comm]
  have hint : Integrable (fderiv ℝ f) := by
    rw [hsum]
    refine integrable_finsetSum (f := fun k x => ((polyGauss (r k) x : ℝ) : ℂ) • M k)
      Finset.univ fun k _ => ?_
    have hk : Integrable (fun x : EuclideanSpace ℝ (Fin d) => ((polyGauss (r k) x : ℝ) : ℂ)) :=
      integrable_ofReal_polyGauss hd (r k)
    exact hk.smul_const (M k)
  have h := congrArg (fun L => L (EuclideanSpace.single j (1 : ℝ)))
    (congrFun (Real.fourier_fderiv (integrable_ofReal_polyGauss hd q) hdiff hint) ξ)
  rw [fourier_clm_apply hint] at h
  have e : (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) =
      fun x => ((polyGauss (r j) x : ℝ) : ℂ) := by
    funext x
    rw [(hfd x).fderiv, ContinuousLinearMap.comp_apply, fderiv_polyGauss_single, hr]
    rfl
  rw [e] at h
  have hrj : r j = MvPolynomial.pderiv j q + MvPolynomial.C (-(2 * π)) * (MvPolynomial.X j * q) := by
    rw [hr, map_neg]; simp only; ring
  rw [hrj, fourier_polyGauss_add_C_mul hd] at h
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply] at h
  rw [innerSL_apply_apply, EuclideanSpace.inner_single_right] at h
  simp only [one_mul, conj_trivial, smul_eq_mul, Complex.real_smul] at h
  push_cast at h
  linear_combination -h

omit hd in
/-- **The Gaussian is its own transform**: `𝓕[c e^{−π|x|²}] = c e^{−π|ξ|²}`. -/
theorem fourier_polyGauss_C (c : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierPolyGauss (MvPolynomial.C c) ξ = ((polyGauss (MvPolynomial.C c) ξ : ℝ) : ℂ) := by
  have e : (fun x : EuclideanSpace ℝ (Fin d) => ((polyGauss (MvPolynomial.C c) x : ℝ) : ℂ)) =
      (c : ℂ) • fun x => Complex.exp (-(π : ℂ) * ‖x‖ ^ 2) := by
    funext x
    simp [polyGauss, polyEval, Complex.ofReal_exp]
  rw [fourierPolyGauss, e, show 𝓕 ((c : ℂ) • fun x : EuclideanSpace ℝ (Fin d) => Complex.exp (-(π : ℂ) * ‖x‖ ^ 2)) =
    (c : ℂ) • 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => Complex.exp (-(π : ℂ) * ‖x‖ ^ 2)) from
    VectorFourier.fourierIntegral_const_smul _ _ _ _ _]
  have hb : 0 < (π : ℂ).re := by simp [pi_pos]
  rw [Pi.smul_apply, fourier_gaussian_innerProductSpace hb]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_pos.ne'
  simp only [div_self hπ, Complex.one_cpow, one_mul, smul_eq_mul, polyGauss, polyEval,
    MvPolynomial.eval_C]
  push_cast
  rw [show -(π : ℂ) ^ 2 * ‖ξ‖ ^ 2 / π = -(π * ‖ξ‖ ^ 2) by field_simp]

/-- The transform of a finite sum of weights. -/
theorem fourier_polyGauss_sum {ι : Type*} (I : Finset ι) (r : ι → MvPolynomial (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierPolyGauss (∑ i ∈ I, r i) ξ = ∑ i ∈ I, fourierPolyGauss (r i) ξ := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa [polyGauss, polyEval] using fourier_polyGauss_C 0 ξ
  | insert a I ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      show r a + ∑ i ∈ I, r i = r a + MvPolynomial.C 1 * ∑ i ∈ I, r i by simp,
      fourierPolyGauss_add_C_mul hd]
    push_cast
    ring

/-- **The integral of `H e^{−π|x|²}` vanishes** for `H` harmonic and homogeneous of degree
`p + 1`: by Euler's identity and `∫ ∂ⱼ(·) = 0`, `(p + 1) ∫ H e^{−π|x|²} = (2π)⁻¹ ∫ ΔH e^{−π|x|²}`. -/
theorem fourier_polyGauss_zero_of_harmonic {p : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hh : q.IsHomogeneous (p + 1)) (hq : ScalarHarmonic q) : fourierPolyGauss q 0 = 0 := by
  have hx : ∀ r : MvPolynomial (Fin d) ℝ, ∀ k, fourierPolyGauss (MvPolynomial.X k * r) 0 =
      (2 * π : ℂ)⁻¹ * fourierPolyGauss (MvPolynomial.pderiv k r) 0 := fun r k => by
    have := fourier_polyGauss_pderiv hd r 0 k
    simp only [PiLp.zero_apply, Complex.ofReal_zero, mul_zero, zero_mul] at this
    have h2 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    rw [eq_inv_mul_iff_mul_eq₀ h2]
    linear_combination this
  have hE := hh.sum_X_mul_pderiv
  have hsum := fourier_polyGauss_sum hd Finset.univ
    (fun k => MvPolynomial.X k * MvPolynomial.pderiv k q) 0
  rw [hE] at hsum
  simp only [hx] at hsum
  rw [← Finset.mul_sum, ← fourier_polyGauss_sum hd] at hsum
  have hΔ : ∑ k, MvPolynomial.pderiv k (MvPolynomial.pderiv k q) = 0 := by
    rw [← scalarLaplacian_apply]; exact hq
  rw [hΔ] at hsum
  have h0 : fourierPolyGauss (0 : MvPolynomial (Fin d) ℝ) 0 = 0 := by
    simpa [polyGauss, polyEval] using fourier_polyGauss_C 0 0
  rw [h0, mul_zero, nsmul_eq_mul,
    show ((p + 1 : ℕ) : MvPolynomial (Fin d) ℝ) * q = 0 + MvPolynomial.C ((p + 1 : ℕ) : ℝ) * q by
      simp, fourierPolyGauss_add_C_mul hd, h0, zero_add] at hsum
  have hp : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.1 hsum).resolve_left (by exact_mod_cast hp)

omit hd in
/-- A derivative of a harmonic polynomial is harmonic. -/
theorem scalarHarmonic_pderiv {q : MvPolynomial (Fin d) ℝ} (hq : ScalarHarmonic q) (j : Fin d) :
    ScalarHarmonic (MvPolynomial.pderiv j q) := by
  unfold ScalarHarmonic at hq ⊢
  rw [scalarLaplacian_apply] at hq ⊢
  have : ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (MvPolynomial.pderiv j q)) =
      MvPolynomial.pderiv j (∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i q)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.pderiv_comm i j, MvPolynomial.pderiv_comm i j]
  rw [this, hq, map_zero]

/-- **The Hecke identity** (classical): for `H` harmonic and homogeneous of
degree `p`, `𝓕[H e^{−π|x|²}] = (−i)^p H e^{−π|ξ|²}`. By induction on `p`: with
`K(ξ) = e^{π|ξ|²} 𝓕[H e^{−π|x|²}](ξ) − (−i)^p H(ξ)`, the two derivative identities and the identity
for the harmonic `∂ⱼH` give `∂ⱼK = 0`, and `K(0) = ∫ H e^{−π|x|²} − 0 = 0`. -/
theorem fourierPolyGauss_of_harmonic (p : ℕ) :
    ∀ q : MvPolynomial (Fin d) ℝ, q.IsHomogeneous p → ScalarHarmonic q →
      ∀ ξ, fourierPolyGauss q ξ = (-Complex.I) ^ p * ((polyGauss q ξ : ℝ) : ℂ) := by
  induction p with
  | zero =>
    intro q hh _ ξ
    have hq : q = MvPolynomial.C (q.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hh.totalDegree_le)
    rw [hq, fourier_polyGauss_C, pow_zero, one_mul]
  | succ p ih =>
    intro q hh hq
    set c : ℂ := (-Complex.I) ^ (p + 1) with hc
    set E : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => ((rexp (π * ‖ξ‖ ^ 2) : ℝ) : ℂ) with hE
    set F := fourierPolyGauss q with hF
    set K : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ => E ξ * F ξ - c * ((polyEval q ξ : ℝ) : ℂ)
      with hK
    have hFdiff : Differentiable ℝ F := by
      rw [hF, fourierPolyGauss]
      exact Real.differentiable_fourier (integrable_ofReal_polyGauss hd q)
        (integrable_norm_mul_ofReal_polyGauss hd q)
    have hEd : ∀ ξ, HasFDerivAt E (Complex.ofRealCLM.comp
        (rexp (π * ‖ξ‖ ^ 2) • ((2 * π) • innerSL ℝ ξ))) ξ := fun ξ => by
      have h1 := ((hasFDerivAt_id ξ).norm_sq.const_mul π).exp
      have e : (fun x : EuclideanSpace ℝ (Fin d) => rexp (π * ‖id x‖ ^ 2)) =
          fun x => rexp (π * ‖x‖ ^ 2) := rfl
      rw [e] at h1
      refine Complex.ofRealCLM.hasFDerivAt.comp ξ (h1.congr_fderiv ?_)
      ext v
      simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.id_apply, id_eq]
      ring
    have hqd : ∀ ξ, HasFDerivAt (fun ξ => ((polyEval q ξ : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (∑ j, polyEval (MvPolynomial.pderiv j q) ξ •
          EuclideanSpace.proj (𝕜 := ℝ) j)) ξ := fun ξ =>
      Complex.ofRealCLM.hasFDerivAt.comp ξ (hasFDerivAt_polyEval q ξ)
    have hKd : ∀ ξ, HasFDerivAt K (E ξ • fderiv ℝ F ξ + F ξ • Complex.ofRealCLM.comp
        (rexp (π * ‖ξ‖ ^ 2) • ((2 * π) • innerSL ℝ ξ)) - c • Complex.ofRealCLM.comp
          (∑ j, polyEval (MvPolynomial.pderiv j q) ξ • EuclideanSpace.proj (𝕜 := ℝ) j)) ξ :=
      fun ξ => ((hEd ξ).mul (hFdiff ξ).hasFDerivAt).sub ((hqd ξ).const_mul c)
    have hKdiff : Differentiable ℝ K := fun ξ => (hKd ξ).differentiableAt
    have hEG : ∀ ξ : EuclideanSpace ℝ (Fin d), E ξ * ((rexp (-(π * ‖ξ‖ ^ 2)) : ℝ) : ℂ) = 1 :=
      fun ξ => by
        rw [hE, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
          Complex.ofReal_one]
    have hK0 : ∀ ξ, fderiv ℝ K ξ = 0 := fun ξ => by
      rw [clm_eq_sum_single (fderiv ℝ K ξ)]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hj : fderiv ℝ K ξ (EuclideanSpace.single j 1) = 0 := by
        rw [(hKd ξ).fderiv]
        have hD1 := fderiv_fourier_polyGauss_single hd q ξ j
        have hD2 := fourier_polyGauss_pderiv hd q ξ j
        have hIH := ih (MvPolynomial.pderiv j q) hh.pderiv (scalarHarmonic_pderiv hq j) ξ
        rw [← hF] at hD1 hD2
        simp only [sub_apply, add_apply,
          smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
          Complex.ofRealCLM_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
          FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, smul_eq_mul, hD1]
        simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, one_mul, conj_trivial]
        have hEGξ := hEG ξ
        have hEξ : E ξ = Complex.exp (π * ‖ξ‖ ^ 2) := by
          rw [hE]; push_cast; rfl
        rw [hIH] at hD2
        simp only [polyGauss, Complex.ofReal_mul] at hD2 hEGξ ⊢
        push_cast at hD2 hEGξ ⊢
        rw [hEξ] at hEGξ ⊢
        rw [hc]
        linear_combination (-Complex.I * Complex.exp (π * ‖ξ‖ ^ 2)) * hD2 +
          (-Complex.I * (-Complex.I) ^ p * (polyEval (MvPolynomial.pderiv j q) ξ : ℂ)) * hEGξ +
          (2 * Complex.exp (π * ‖ξ‖ ^ 2) * π * F ξ * (ξ j : ℂ)) * Complex.I_sq
      rw [hj]
      ext v
      simp
    -- `K` is constant, and `K(0) = 0`
    have hKc : ∀ ξ, K ξ = K 0 := fun ξ => is_const_of_fderiv_eq_zero hKdiff hK0 ξ 0
    have hq0 : polyEval q 0 = 0 := by
      rw [show polyEval q 0 = MvPolynomial.constantCoeff q by
        simp [polyEval, MvPolynomial.eval_zero'], MvPolynomial.constantCoeff_eq]
      exact hh.coeff_eq_zero (by simp)
    have hKzero : K 0 = 0 := by
      simp only [hK, hF, fourier_polyGauss_zero_of_harmonic hd hh hq, hq0, mul_zero,
        Complex.ofReal_zero, sub_zero]
    intro ξ
    have h := (hKc ξ).trans hKzero
    simp only [hK, sub_eq_zero] at h
    have hEGξ := hEG ξ
    simp only [polyGauss, Complex.ofReal_mul]
    linear_combination ((rexp (-(π * ‖ξ‖ ^ 2)) : ℝ) : ℂ) * h - F ξ * hEGξ

omit hd in
/-- **Scaling**: `𝓕[g(s ·)](ξ) = s^{−d} 𝓕g(ξ/s)`, `s > 0`. -/
theorem fourier_comp_smul {g : EuclideanSpace ℝ (Fin d) → ℂ} {s : ℝ} (hs : 0 < s)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    𝓕 (fun x => g (s • x)) ξ = ((s ^ d)⁻¹ : ℝ) • 𝓕 g (s⁻¹ • ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin d) → ℂ,
      h = fun y => 𝐞 (-⟪s⁻¹ • y, ξ⟫_ℝ) • g y := ⟨_, rfl⟩
  have e : ∀ x : EuclideanSpace ℝ (Fin d), 𝐞 (-⟪x, ξ⟫_ℝ) • g (s • x) = h (s • x) := fun x => by
    simp only [hh, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  calc ∫ x, 𝐞 (-⟪x, ξ⟫_ℝ) • g (s • x) = ∫ x, h (s • x) :=
        integral_congr_ae (Eventually.of_forall e)
    _ = |(s ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)))⁻¹| • ∫ y, h y :=
        Measure.integral_comp_smul (μ := volume) h s
    _ = _ := by
        rw [finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hs d))]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [hh, real_inner_smul_left, real_inner_smul_right]

/-- **The Gaussian pairing with a harmonic weight**: for `t > 0`,
`∫ e^{−πt|x|²} H(x) 𝓕φ(x) dx = (−i)^p t^{−d/2−p} ∫ e^{−π|ξ|²/t} H(ξ) φ(ξ) dξ`, by the
multiplication formula, scaling and the Hecke identity. -/
theorem integral_gaussian_polyEval_smul_fourier {p : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hh : q.IsHomogeneous p) (hq : ScalarHarmonic q) {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, (rexp (-(π * ‖x‖ ^ 2) * t) * polyEval q x) • 𝓕 (⇑φ) x =
      ((-Complex.I) ^ p * ((Real.sqrt t ^ d * Real.sqrt t ^ (2 * p))⁻¹ : ℝ)) •
        ∫ ξ, (rexp (-(π * ‖ξ‖ ^ 2) / t) * polyEval q ξ) • φ ξ := by
  set s := Real.sqrt t with hsdef
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht.le
  set f : EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x => (((rexp (-(π * ‖x‖ ^ 2) * t) * polyEval q x) : ℝ) : ℂ) with hf
  have hfg : f = fun x => (((s ^ p)⁻¹ : ℝ) : ℂ) * ((polyGauss q (s • x) : ℝ) : ℂ) := by
    funext x
    simp only [hf, polyGauss, polyEval_smul hh, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, hs2]
    push_cast
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  have hfi : Integrable f := by
    rw [hfg]
    exact ((integrable_ofReal_polyGauss hd q).comp_smul hs.ne').const_mul _
  have hmul := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ _)
    Real.continuous_fourierChar continuous_inner hfi (φ.integrable (μ := volume))
  have e2 : (innerₗ (EuclideanSpace ℝ (Fin d))).flip = innerₗ _ := by
    ext x y; simp
  rw [e2] at hmul
  change ∫ ξ, 𝓕 f ξ • φ ξ = ∫ x, f x • 𝓕 (⇑φ) x at hmul
  have hFf : ∀ ξ, 𝓕 f ξ = ((-Complex.I) ^ p * ((s ^ d * s ^ (2 * p))⁻¹ : ℝ)) *
      (((rexp (-(π * ‖ξ‖ ^ 2) / t) * polyEval q ξ) : ℝ) : ℂ) := fun ξ => by
    rw [hfg]
    have hc : 𝓕 (fun x => (((s ^ p)⁻¹ : ℝ) : ℂ) * ((polyGauss q (s • x) : ℝ) : ℂ)) ξ =
        (((s ^ p)⁻¹ : ℝ) : ℂ) • 𝓕 (fun x => ((polyGauss q (s • x) : ℝ) : ℂ)) ξ :=
      congrFun (VectorFourier.fourierIntegral_const_smul _ _ _
        (fun x => ((polyGauss q (s • x) : ℝ) : ℂ)) _) ξ
    rw [hc, fourier_comp_smul (g := fun y => ((polyGauss q y : ℝ) : ℂ)) hs, ← fourierPolyGauss, fourierPolyGauss_of_harmonic hd p q hh hq]
    simp only [polyGauss, polyEval_smul hh, norm_smul, Real.norm_of_nonneg (inv_pos.2 hs).le,
      smul_eq_mul, Complex.real_smul]
    push_cast
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [show (t : ℂ) = (s : ℂ) ^ 2 by exact_mod_cast hs2.symm, inv_pow]
    field_simp
    ring
  simp_rw [hFf] at hmul
  have hL : ∫ x, (rexp (-(π * ‖x‖ ^ 2) * t) * polyEval q x) • 𝓕 (⇑φ) x =
      ∫ x, f x • 𝓕 (⇑φ) x := by
    congr 1
  rw [hL, ← hmul, smul_eq_mul, ← integral_const_mul]
  congr 1; funext ξ
  simp only [Complex.real_smul, smul_eq_mul]
  ring

omit hd in
/-- `|x|^{−s} H(x) ψ(x)` is integrable for `p ≤ s < d + p`, `H` homogeneous of degree `p` and `ψ`
integrable and bounded: it is `|x|^{−(s−p)}` times the bounded `|x|^{−p} H(x) ψ(x)`. -/
theorem integrable_norm_rpow_neg_polyEval_smul {p : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hh : q.IsHomogeneous p) {s : ℝ} (hs : (p : ℝ) ≤ s) (hsd : s < d + p)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : Integrable ψ) {B : ℝ}
    (hB : ∀ x, ‖ψ x‖ ≤ B) :
    Integrable (fun x => (‖x‖ ^ (-s) * polyEval q x) • ψ x) := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_polyEval_le_norm_pow hh
  set g : EuclideanSpace ℝ (Fin d) → ℂ := fun x => (‖x‖ ^ (-(p : ℝ)) * polyEval q x) • ψ x with hg
  have hgb : ∀ x, ‖(‖x‖ ^ (-(p : ℝ)) * polyEval q x : ℝ)‖ ≤ C := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rcases Nat.eq_zero_or_pos p with rfl | hp
      · simpa using hC 0
      · have h0 := hC 0
        rw [norm_zero, zero_pow hp.ne', mul_zero, abs_nonpos_iff] at h0
        simp [h0, hC0]
    · have hn := norm_pos_iff.2 hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hn _), Real.rpow_neg hn.le,
        Real.rpow_natCast]
      calc (‖x‖ ^ p)⁻¹ * |polyEval q x| ≤ (‖x‖ ^ p)⁻¹ * (C * ‖x‖ ^ p) := by gcongr; exact hC x
        _ = C := by field_simp
  have hmeas : AEStronglyMeasurable g volume :=
    ((((continuous_norm.measurable).pow_const _).mul (continuous_polyEval q).measurable
      ).aestronglyMeasurable).smul hψ.aestronglyMeasurable
  have hgi : Integrable g := by
    refine (hψ.norm.const_mul C).mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [hg, norm_smul]
    exact mul_le_mul_of_nonneg_right (hgb x) (norm_nonneg _)
  have hgB : ∀ x, ‖g x‖ ≤ C * B := fun x => by
    rw [hg, norm_smul]
    exact mul_le_mul (hgb x) (hB x) (norm_nonneg _) hC0
  have h := integrable_norm_rpow_neg_smul (V := EuclideanSpace ℝ (Fin d)) (α := s - p)
    (by linarith) (by rw [finrank_euclideanSpace_fin]; linarith) hgi hgB
  refine h.congr ?_
  have hd' : 0 < d := by exact_mod_cast (by linarith : (0 : ℝ) < d)
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd'⟩⟩
    infer_instance
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [hae] with x hx
  have hn := norm_pos_iff.2 hx
  simp only [hg, smul_smul]
  congr 1
  rw [← mul_assoc, ← Real.rpow_add hn]
  congr 2
  ring

/-- **The Fourier transform of `|x|^{−a} H(x)`** [BDKD06, §4, the formula its proof starts from;
Stein–Weiss, *Introduction to Fourier analysis on Euclidean spaces*, IV, Theorem 4.1, cited there]:
for `H` harmonic and homogeneous of degree `p` on `ℝ^d` and `p < a < d + p`, as tempered
distributions,

`∫ |x|^{−a} H(x) 𝓕φ(x) dx = (−i)^p π^{a − d/2 − p} Γ((d + 2p − a)/2)/Γ(a/2) ∫ |ξ|^{a−d−2p} H(ξ) φ(ξ) dξ`,

by Gaussian subordination, the harmonic Gaussian pairing and Fubini twice. At `p = 0` it is Riesz's
formula `integral_norm_rpow_neg_smul_fourier`; in the source's notation, `λ = −a`, it is
`F[T_λ P_p] = i^{−p} π^{−m/2−λ−p} Γ((λ + m)/2 + p)/Γ(−λ/2) T_{−λ−m−2p} P_p` on the strip
`−m − p < λ < −p`. -/
theorem integral_norm_rpow_neg_polyEval_smul_fourier {p : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hh : q.IsHomogeneous p) (hq : ScalarHarmonic q) {a : ℝ} (ha : (p : ℝ) < a)
    (had : a < d + p) (φ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    ∫ x, (‖x‖ ^ (-a) * polyEval q x) • 𝓕 (⇑φ) x =
      ((-Complex.I) ^ p * ((π ^ (a - d / 2 - p) * Real.Gamma ((d + 2 * p - a) / 2) /
        Real.Gamma (a / 2) : ℝ) : ℂ)) •
        ∫ ξ, (‖ξ‖ ^ (a - d - 2 * p) * polyEval q ξ) • φ ξ := by
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.cast_nonneg p) ha
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ≠ 0 := by
    rw [ae_iff]; simp
  set Fs : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := 𝓕 φ with hFs'
  set F : EuclideanSpace ℝ (Fin d) → ℂ := 𝓕 (⇑φ) with hF
  have hFs : F = ⇑Fs := by rw [hF, hFs', SchwartzMap.fourier_coe]
  have hFc : Continuous F := by rw [hFs]; exact Fs.continuous
  have hFi : Integrable F := by rw [hFs]; exact Fs.integrable
  have hFb : ∀ x, ‖F x‖ ≤ SchwartzMap.seminorm ℝ 0 0 Fs := fun x => by
    rw [hFs]; exact Fs.norm_le_seminorm ℝ x
  have hφb : ∀ x, ‖φ x‖ ≤ SchwartzMap.seminorm ℝ 0 0 φ := fun x => φ.norm_le_seminorm ℝ x
  have hG1 : 0 < Real.Gamma (a / 2) := Real.Gamma_pos_of_pos (by positivity)
  set C₁ : ℝ := π ^ (a / 2) / Real.Gamma (a / 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  set Q : EuclideanSpace ℝ (Fin d) → ℝ := polyEval q with hQ
  have hQc : Continuous Q := continuous_polyEval q
  -- the first Fubini
  set f₁ : EuclideanSpace ℝ (Fin d) × ℝ → ℂ := fun z =>
    (C₁ * (z.2 ^ (a / 2 - 1) * rexp (-(π * ‖z.1‖ ^ 2) * z.2)) * Q z.1) • F z.1 with hf₁
  have hK₁ : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      IntegrableOn (fun t : ℝ => t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t)) (Ioi 0) :=
    fun x hx => by
      have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := a / 2 - 1)
        (b := π * ‖x‖ ^ 2) (by linarith) one_pos (by have := norm_pos_iff.2 hx; positivity)
      simpa only [Real.rpow_one, mul_comm (π * ‖x‖ ^ 2)] using h
  have hsub : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ^ (-a) =
      C₁ * ∫ t in Ioi (0 : ℝ), t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t) := fun x hx =>
    rpow_neg_eq_integral_gaussian ha0 (norm_pos_iff.2 hx)
  have hf₁m : Measurable f₁ := by
    have h1 : Measurable fun z : EuclideanSpace ℝ (Fin d) × ℝ =>
        C₁ * (z.2 ^ (a / 2 - 1) * rexp (-(π * ‖z.1‖ ^ 2) * z.2)) * Q z.1 := by
      refine (measurable_const.mul ((measurable_snd.pow_const _).mul ?_)).mul
        (hQc.measurable.comp measurable_fst)
      exact Real.continuous_exp.measurable.comp ((by fun_prop :
        Continuous fun z : EuclideanSpace ℝ (Fin d) × ℝ => -(π * ‖z.1‖ ^ 2) * z.2).measurable)
    exact h1.smul (hFc.measurable.comp measurable_fst)
  have hnorm₁ : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      ∫ t in Ioi (0 : ℝ), ‖f₁ (x, t)‖ = ‖x‖ ^ (-a) * (|Q x| * ‖F x‖) := by
    intro x hx
    rw [hsub x hx]
    have : ∀ t ∈ Ioi (0 : ℝ), ‖f₁ (x, t)‖ =
        (C₁ * (t ^ (a / 2 - 1) * rexp (-(π * ‖x‖ ^ 2) * t))) * (|Q x| * ‖F x‖) :=
      fun t (ht : 0 < t) => by
        rw [hf₁, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
        ring
    rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, integral_const_mul]
  have hint₁ : Integrable f₁ (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hf₁m.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with x hx
      exact ((hK₁ x hx).const_mul C₁ |>.mul_const (Q x)).smul_const (F x)
    · have h := (integrable_norm_rpow_neg_polyEval_smul hh ha.le
        (by linarith) hFi hFb).norm
      refine h.congr ?_
      filter_upwards [hae] with x hx
      rw [hnorm₁ x hx, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hx) _)]
      ring
  -- the second Fubini
  set c : ℝ := (a - d - 2 * p) / 2 with hc
  have hc0 : c < 0 := by rw [hc]; linarith
  set C₂ : ℝ := C₁ * (π ^ c * Real.Gamma (-c)) with hC₂
  set f₂ : ℝ × EuclideanSpace ℝ (Fin d) → ℂ := fun z =>
    (C₁ * (z.1 ^ (c - 1) * rexp (-(π * ‖z.2‖ ^ 2) / z.1)) * Q z.2) • φ z.2 with hf₂
  have hval₂ : ∀ ξ : EuclideanSpace ℝ (Fin d), ξ ≠ 0 →
      ∫ t in Ioi (0 : ℝ), C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) =
        C₂ * ‖ξ‖ ^ (a - d - 2 * p) := fun ξ hξ => by
    have hn := norm_pos_iff.2 hξ
    rw [integral_const_mul, integral_rpow_mul_exp_neg_div hc0 (by positivity),
      Real.mul_rpow pi_pos.le (by positivity), ← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hn.le,
      hC₂]
    rw [show ((2 : ℕ) : ℝ) * c = a - d - 2 * p by rw [hc]; push_cast; ring]
    ring
  have hf₂m : Measurable f₂ := by
    have h1 : Measurable fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        C₁ * (z.1 ^ (c - 1) * rexp (-(π * ‖z.2‖ ^ 2) / z.1)) * Q z.2 := by
      refine (measurable_const.mul ((measurable_fst.pow_const _).mul ?_)).mul
        (hQc.measurable.comp measurable_snd)
      refine Real.continuous_exp.measurable.comp (Measurable.div ?_ measurable_fst)
      exact (by fun_prop : Continuous fun z : ℝ × EuclideanSpace ℝ (Fin d) =>
        -(π * ‖z.2‖ ^ 2)).measurable
    exact h1.smul (φ.continuous.measurable.comp measurable_snd)
  have hint₂ : Integrable f₂ ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff' hf₂m.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [hae] with ξ hξ
      have hβ : 0 < π * ‖ξ‖ ^ 2 := by have := norm_pos_iff.2 hξ; positivity
      have hI : IntegrableOn (fun t : ℝ => t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t)) (Ioi 0) :=
        integrableOn_rpow_mul_exp_neg_div (β := π * ‖ξ‖ ^ 2) hc0 hβ
      exact ((hI.const_mul C₁).mul_const (Q ξ)).smul_const (φ ξ)
    · have h := ((integrable_norm_rpow_neg_polyEval_smul hh (s := d + 2 * p - a) (by linarith)
        (by linarith) (φ.integrable (μ := volume)) hφb).norm).const_mul C₂
      refine h.congr ?_
      filter_upwards [hae] with ξ hξ
      have : ∀ t ∈ Ioi (0 : ℝ), ‖f₂ (t, ξ)‖ =
          (C₁ * (t ^ (c - 1) * rexp (-(π * ‖ξ‖ ^ 2) / t))) * (|Q ξ| * ‖φ ξ‖) :=
        fun t (ht : 0 < t) => by
          rw [hf₂, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
          ring
      rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, hval₂ ξ hξ, norm_smul,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.2 hξ) _),
        show -(d + 2 * p - a : ℝ) = a - d - 2 * p by ring]
      ring
  -- the chain
  have hA : ∫ x, (‖x‖ ^ (-a) * Q x) • F x = ∫ x, ∫ t in Ioi (0 : ℝ), f₁ (x, t) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [hf₁]
    rw [integral_smul_const, integral_mul_const, integral_const_mul, ← hsub x hx]
  have hC : ∀ t ∈ Ioi (0 : ℝ), ∫ x, f₁ (x, t) = (-Complex.I) ^ p • ∫ ξ, f₂ (t, ξ) :=
    fun t (ht : 0 < t) => by
      have hst : (Real.sqrt t ^ d * Real.sqrt t ^ (2 * p))⁻¹ = t ^ (-(d / 2 + p : ℝ)) := by
        rw [← pow_add, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ht.le,
          ← Real.rpow_neg ht.le]
        congr 1; push_cast; ring
      have e : ∀ x, f₁ (x, t) = (C₁ * t ^ (a / 2 - 1)) •
          ((rexp (-(π * ‖x‖ ^ 2) * t) * Q x) • F x) := by
        intro x; simp only [hf₁, smul_smul]; ring_nf
      have e' : ∀ ξ, f₂ (t, ξ) = (C₁ * t ^ (a / 2 - 1) * t ^ (-(d / 2 + p : ℝ))) •
          ((rexp (-(π * ‖ξ‖ ^ 2) / t) * Q ξ) • φ ξ) := by
        intro ξ
        simp only [hf₂, smul_smul]
        congr 1
        rw [show t ^ (c - 1) = t ^ (a / 2 - 1) * t ^ (-(d / 2 + p : ℝ)) by
          rw [← Real.rpow_add ht, hc]; ring_nf]
        ring
      simp_rw [e, e', integral_smul]
      rw [integral_gaussian_polyEval_smul_fourier hd hh hq ht φ, hst]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
  have hD : ∫ ξ, ∫ t in Ioi (0 : ℝ), f₂ (t, ξ) = C₂ • ∫ ξ, (‖ξ‖ ^ (a - d - 2 * p) * Q ξ) • φ ξ := by
    rw [← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hae] with ξ hξ
    simp only [hf₂]
    rw [integral_smul_const, integral_mul_const, hval₂ ξ hξ, smul_smul]
    ring_nf
  rw [hA, integral_integral_swap hint₁, setIntegral_congr_fun measurableSet_Ioi hC, integral_smul,
    integral_integral_swap hint₂, hD]
  simp only [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  congr 2
  rw [hC₂, hC₁, hc]
  have hπ : π ^ (a / 2) * π ^ ((a - d - 2 * p) / 2) = π ^ (a - d / 2 - p) := by
    rw [← Real.rpow_add pi_pos]; ring_nf
  rw [show -((a - d - 2 * p) / 2) = (d + 2 * p - a) / 2 by ring, ← hπ]
  field_simp

/-- **The Hecke identity for the unitary Fourier transform**
`F[f](y) = (2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx`: for `H` harmonic and homogeneous of degree `p` and
`f(x) = H(x) e^{−|x|²/2}`, `F[f] = (−i)ᵖ f`. -/
theorem unitaryFourier_polyEval_mul_gaussian {p : ℕ} {q : MvPolynomial (Fin d) ℝ}
    (hh : q.IsHomogeneous p) (hq : ScalarHarmonic q) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hf : ∀ x, f x = ((polyEval q x * rexp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ)) (y : EuclideanSpace ℝ (Fin d)) :
    unitaryFourier _ ℂ f y = (-Complex.I) ^ p * f y := by
  set c := √(2 * π)
  have hc : 0 < c := sqrt_two_pi_pos
  have hc2 : c ^ 2 = 2 * π := sqrt_two_pi_sq
  have hS : ⇑(schwartzDilation _ ℂ c hc.ne' f) =
      fun x => (c : ℂ) ^ p * ((polyGauss q x : ℝ) : ℂ) := by
    funext x
    rw [schwartzDilation_apply, hf, polyEval_smul hh, norm_smul, Real.norm_of_nonneg hc.le, polyGauss]
    push_cast
    rw [show -((c : ℂ) * ‖x‖) ^ 2 / 2 = -(π * ‖x‖ ^ 2) by
      rw [mul_pow, ← Complex.ofReal_pow, hc2]; push_cast; ring]
    ring
  rw [unitaryFourier_apply_eq, SchwartzMap.fourier_coe, hS]
  have h1 : 𝓕 (fun x : EuclideanSpace ℝ (Fin d) => (c : ℂ) ^ p * ((polyGauss q x : ℝ) : ℂ)) =
      fun ξ => (c : ℂ) ^ p * fourierPolyGauss q ξ := by
    funext ξ
    rw [fourierPolyGauss, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  rw [h1]
  simp only
  rw [fourierPolyGauss_of_harmonic hd p q hh hq, hf, polyGauss, polyEval_smul hh, norm_smul,
    Real.norm_of_nonneg (inv_pos.2 hc).le]
  push_cast
  have hexp : Real.exp (-(π * (c⁻¹ * ‖y‖) ^ 2)) = Real.exp (-(‖y‖ ^ 2) / 2) := by
    congr 1
    field_simp
    rw [hc2]; ring
  rw [show Complex.exp (-(π * ((c : ℂ)⁻¹ * ‖y‖) ^ 2)) = Complex.exp (-(‖y‖ : ℂ) ^ 2 / 2) by
    exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) hexp]
  have hcp : (c : ℂ) ^ p * ((c : ℂ)⁻¹) ^ p = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ (by exact_mod_cast hc.ne'), one_pow]
  linear_combination ((-Complex.I) ^ p * (polyEval q y : ℂ) * Complex.exp (-(‖y‖ : ℂ) ^ 2 / 2)) * hcp

end CliffordAnalysis
