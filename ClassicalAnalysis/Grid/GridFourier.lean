/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Grid.GridDifference
public import ClassicalAnalysis.PotentialTheory.MetricPoisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# The discrete-time Fourier transform on `ℤᵐ` and integrals over the torus `[−π, π]ᵐ`

The frequency-space side of [BDeSSV09, §4]. Here:

* `gridFourier` — **the discrete-time Fourier transform**
  `𝓕[f](ξ) = ∑_{x ∈ ℤᵐ} exp(−i⟨ξ, x⟩) f(x)` of a function with values in a complex vector space;
  `gridFourier_comp_add_gridUnit`, `gridFourier_comp_sub_gridUnit` — translation,
  `𝓕[f(· ± eⱼ)] = exp(±iξⱼ) 𝓕[f]`; `gridFourier_gridFwd`, `gridFourier_gridBwd` — the
  differences, `𝓕[Δⱼ^± f] = ∓(1 − exp(±iξⱼ)) 𝓕[f]`; `gridFourier_single` — `𝓕[δ] = 1`;
  `gridFourier_add_two_pi` — `2π`-periodicity; `continuous_gridFourier`,
  `norm_gridFourier_le` — continuity and boundedness; `gridFourier_add`, `gridFourier_sum`,
  `gridFourier_mul_const` — linearity;
* `gridTorus` — the torus `[−π, π]ᵐ`; `integral_gridTorus_exp` —
  `∫_{[−π,π]ᵐ} exp(i⟨ξ, x⟩) dξ = (2π)ᵐ δₓ₀`; `torusCoeff` — the Fourier coefficient
  `(2π)^{−m} ∫ a(ξ) exp(i⟨ξ, x⟩) dξ`, `torusCoeff_add_sub`, `gridFwd_torusCoeff`,
  `gridBwd_torusCoeff` — its differences; `sum_torusCoeff_smul` — a pointwise identity
  `∑ᵢ cᵢ(ξ) vᵢ = w` between vector-valued symbols passes to the coefficients;
* `gridSymbolDenom` — the denominator
  `D_g(ξ) = ∑ⱼ sin²(ξⱼ/2) − 8g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2)` of [BDeSSV09, (4.7)];
  `gridSymbolDenom_eq_sum` — `D_g = ∑ⱼ (1 − 4g ∑_{k≠j} sin²(ξₖ/2)) sin²(ξⱼ/2)`;
  `mul_sum_le_gridSymbolDenom` — `D_g ≥ min(1, 1 − 4(m−1)g) ∑ⱼ sin²(ξⱼ/2)` for
  `4(m−1)g < 1`; `gridSymbolDenom_ne_zero` — its only zero in `[0, 2π)ᵐ` is `0`;
  `exists_gridSymbolDenom_eq_zero` — for `m = 2` and `g > 1/4` there are others;
  `ae_gridSymbolDenom_ne_zero` — for `4(m−1)g < 1` it is nonzero a.e. on the torus;
  `one_sub_exp_sub`, `one_sub_exp_mul` — `(1 − e^{−iθ}) ∓ (e^{iθ} − 1)` in terms of `sin²(θ/2)`;
* `integrableOn_gridTorus_of_le_inv_norm` — a function bounded by `C‖ξ‖⁻¹` on the torus is
  integrable there for `m ≥ 2`; `integrableOn_div_gridSymbolDenom` — so are the coefficients
  of (4.7); `not_intervalIntegrable_cot` — `cot(t/2)` is not, for `m = 1`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Function Set MeasureTheory Complex
open scoped Real

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## The discrete-time Fourier transform -/

/-- The phase `exp(−i⟨ξ, x⟩)`. -/
def gridPhase (ξ : Fin m → ℝ) (x : Fin m → ℤ) : ℂ :=
  Complex.exp (-(I * ∑ j, (ξ j : ℂ) * (x j : ℂ)))

/-- The phase is a character: `e^{−i⟨ξ, x + y⟩} = e^{−i⟨ξ, x⟩}e^{−i⟨ξ, y⟩}`. -/
theorem gridPhase_add (ξ : Fin m → ℝ) (x y : Fin m → ℤ) :
    gridPhase ξ (x + y) = gridPhase ξ x * gridPhase ξ y := by
  simp only [gridPhase, ← Complex.exp_add, Pi.add_apply, Int.cast_add, mul_add,
    Finset.sum_add_distrib]
  ring_nf

/-- The phase at `eⱼ` is `e^{−iξⱼ}`. -/
theorem gridPhase_gridUnit (ξ : Fin m → ℝ) (j : Fin m) :
    gridPhase ξ (gridUnit j) = Complex.exp (-(I * ξ j)) := by
  simp only [gridPhase]
  congr 3
  rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- The phase at `−x` is the inverse of the phase at `x`. -/
theorem gridPhase_neg (ξ : Fin m → ℝ) (x : Fin m → ℤ) :
    gridPhase ξ (-x) = (gridPhase ξ x)⁻¹ := by
  simp only [gridPhase, ← Complex.exp_neg, Pi.neg_apply, Int.cast_neg, mul_neg,
    Finset.sum_neg_distrib]

section Fourier

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **The discrete-time Fourier transform** `𝓕[f](ξ) = ∑_{x ∈ ℤᵐ} exp(−i⟨ξ, x⟩) f(x)`
[BDeSSV09, (4.4), p. 12], for `f` with finite support. -/
def gridFourier (f : (Fin m → ℤ) → M) (ξ : Fin m → ℝ) : M :=
  ∑ᶠ x, gridPhase ξ x • f x

/-- A scalar multiple of a finitely supported function is finitely supported. -/
theorem support_smul_finite {f : (Fin m → ℤ) → M} (c : (Fin m → ℤ) → ℂ)
    (hf : (support f).Finite) : (support fun x => c x • f x).Finite :=
  hf.subset fun x hx h => hx (by simp [show f x = 0 by simpa using h])

/-- The transform is additive on finitely supported functions. -/
theorem gridFourier_sub {f g : (Fin m → ℤ) → M} (hf : (support f).Finite)
    (hg : (support g).Finite) (ξ : Fin m → ℝ) :
    gridFourier (f - g) ξ = gridFourier f ξ - gridFourier g ξ := by
  simp only [gridFourier, Pi.sub_apply, smul_sub]
  exact finsum_sub_distrib (support_smul_finite _ hf) (support_smul_finite _ hg)

/-- The transform is additive on finitely supported functions. -/
theorem gridFourier_add {f g : (Fin m → ℤ) → M} (hf : (support f).Finite)
    (hg : (support g).Finite) (ξ : Fin m → ℝ) :
    gridFourier (f + g) ξ = gridFourier f ξ + gridFourier g ξ := by
  simp only [gridFourier, Pi.add_apply, smul_add]
  exact finsum_add_distrib (support_smul_finite _ hf) (support_smul_finite _ hg)

/-- The transform commutes with finite sums of finitely supported functions. -/
theorem gridFourier_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin m → ℤ) → M}
    (hf : ∀ i ∈ s, (support (f i)).Finite) (ξ : Fin m → ℝ) :
    gridFourier (fun x => ∑ i ∈ s, f i x) ξ = ∑ i ∈ s, gridFourier (f i) ξ := by
  simp only [gridFourier, Finset.smul_sum]
  exact finsum_sum_comm s _ fun i hi => support_smul_finite _ (hf i hi)

/-- **Translation** [BDeSSV09, Lemma 4.8 (i), p. 12]:
`𝓕[f(· + eⱼ)](ξ) = exp(iξⱼ) 𝓕[f](ξ)`. -/
theorem gridFourier_comp_add_gridUnit {f : (Fin m → ℤ) → M} (hf : (support f).Finite)
    (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x + gridUnit j)) ξ = Complex.exp (I * ξ j) • gridFourier f ξ := by
  simp only [gridFourier]
  rw [← finsum_comp_equiv (Equiv.subRight (gridUnit j)), smul_finsum' _
    (support_smul_finite _ hf)]
  refine finsum_congr fun y => ?_
  simp only [Equiv.subRight_apply, smul_smul, sub_eq_add_neg, gridPhase_add,
    gridPhase_neg, gridPhase_gridUnit, ← Complex.exp_neg, neg_neg]
  ring_nf

/-- **Translation** [BDeSSV09, Lemma 4.8 (i), p. 12]:
`𝓕[f(· − eⱼ)](ξ) = exp(−iξⱼ) 𝓕[f](ξ)`. -/
theorem gridFourier_comp_sub_gridUnit {f : (Fin m → ℤ) → M} (hf : (support f).Finite)
    (j : Fin m) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f (x - gridUnit j)) ξ =
      Complex.exp (-(I * ξ j)) • gridFourier f ξ := by
  simp only [gridFourier]
  rw [← finsum_comp_equiv (Equiv.addRight (gridUnit j)), smul_finsum' _
    (support_smul_finite _ hf)]
  refine finsum_congr fun y => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, smul_smul, gridPhase_add,
    gridPhase_gridUnit]
  ring_nf

/-- **The forward difference** [BDeSSV09, Lemma 4.8 (ii), p. 12]:
`𝓕[Δⱼ⁺ f] = −(1 − exp(iξⱼ)) 𝓕[f]`. -/
theorem gridFourier_gridFwd {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m)
    (ξ : Fin m → ℝ) :
    gridFourier (gridFwd j f) ξ = -(1 - Complex.exp (I * ξ j)) • gridFourier f ξ := by
  have h : gridFwd j f = (fun x => f (x + gridUnit j)) - f := rfl
  rw [h, gridFourier_sub (support_comp_add_finite _ hf) hf, gridFourier_comp_add_gridUnit hf,
    neg_sub, sub_smul, one_smul]

/-- **The backward difference** [BDeSSV09, Lemma 4.8 (ii), p. 12]:
`𝓕[Δⱼ⁻ f] = (1 − exp(−iξⱼ)) 𝓕[f]`. -/
theorem gridFourier_gridBwd {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (j : Fin m)
    (ξ : Fin m → ℝ) :
    gridFourier (gridBwd j f) ξ = (1 - Complex.exp (-(I * ξ j))) • gridFourier f ξ := by
  have h : gridBwd j f = f - fun x => f (x - gridUnit j) := rfl
  have hs : (support fun x => f (x - gridUnit j)).Finite := by
    simpa [sub_eq_add_neg] using support_comp_add_finite (-gridUnit j) hf
  rw [h, gridFourier_sub hf hs, gridFourier_comp_sub_gridUnit hf, sub_smul, one_smul]

/-- **The Fourier transform of `δ`** [BDeSSV09, Lemma 4.8 (iv), p. 12]: `𝓕[δ v] = v`. -/
theorem gridFourier_single (v : M) (ξ : Fin m → ℝ) :
    gridFourier (Pi.single 0 v) ξ = v := by
  rw [gridFourier, finsum_eq_single _ 0 (fun x hx => by simp [hx])]
  simp [gridPhase]

/-- The transform is `2π`-periodic in each variable [BDeSSV09, §4, p. 12]. -/
theorem gridFourier_add_two_pi (f : (Fin m → ℤ) → M) (ξ : Fin m → ℝ) (j : Fin m) :
    gridFourier f (ξ + Pi.single j (2 * π)) = gridFourier f ξ := by
  refine finsum_congr fun x => ?_
  congr 1
  have hs : ∑ k, ((Pi.single j (2 * π) : Fin m → ℝ) k : ℂ) * (x k : ℂ) = 2 * π * x j := by
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (by simp)]
    simp
  have : (I * ∑ k, (((ξ + Pi.single j (2 * π) : Fin m → ℝ) k : ℝ) : ℂ) * (x k : ℂ)) =
      I * ∑ k, (ξ k : ℂ) * (x k : ℂ) + (x j : ℤ) * (2 * π * I) := by
    simp only [Pi.add_apply, ofReal_add, add_mul, Finset.sum_add_distrib, mul_add, hs]
    ring
  rw [gridPhase, gridPhase, this, neg_add, Complex.exp_add, Complex.exp_neg
    ((x j : ℂ) * _), Complex.exp_int_mul_two_pi_mul_I, inv_one, mul_one]

/-- A finitely supported transform is a finite sum. -/
theorem gridFourier_eq_sum {f : (Fin m → ℤ) → M} (hf : (support f).Finite) (ξ : Fin m → ℝ) :
    gridFourier f ξ = ∑ x ∈ hf.toFinset, gridPhase ξ x • f x :=
  finsum_eq_sum_of_support_subset _ fun x hx => by
    simp only [Set.Finite.coe_toFinset, mem_support]
    intro h; exact hx (by simp [h])

/-- The phase is continuous in `ξ`. -/
theorem continuous_gridPhase (x : Fin m → ℤ) : Continuous fun ξ => gridPhase ξ x := by
  unfold gridPhase; fun_prop

/-- The phase has modulus `1`. -/
theorem norm_gridPhase (ξ : Fin m → ℝ) (x : Fin m → ℤ) : ‖gridPhase ξ x‖ = 1 := by
  rw [gridPhase, Complex.norm_exp]
  simp [← Complex.ofReal_intCast, ← Complex.ofReal_mul, ← Complex.ofReal_sum]

end Fourier

/-- `𝓕[fc] = 𝓕[f]c` for a constant `c` of a complex algebra. -/
theorem gridFourier_mul_const {A : Type*} [Ring A] [Algebra ℂ A] {f : (Fin m → ℤ) → A}
    (hf : (support f).Finite) (c : A) (ξ : Fin m → ℝ) :
    gridFourier (fun x => f x * c) ξ = gridFourier f ξ * c := by
  simp only [gridFourier, ← smul_mul_assoc]
  exact (finsum_mul' _ c (support_smul_finite _ hf)).symm

section FourierNormed

variable {M : Type*} [NormedAddCommGroup M] [NormedSpace ℂ M]

/-- The transform of a finitely supported `f` is continuous [BDeSSV09, §4, p. 12]. -/
theorem continuous_gridFourier {f : (Fin m → ℤ) → M} (hf : (support f).Finite) :
    Continuous (gridFourier f) := by
  simp only [funext (gridFourier_eq_sum hf)]
  exact continuous_finsetSum _ fun x _ => (continuous_gridPhase x).smul continuous_const

/-- The transform of a finitely supported `f` is bounded by `∑ ‖f(x)‖` [BDeSSV09, §4, p. 12]. -/
theorem norm_gridFourier_le {f : (Fin m → ℤ) → M} (hf : (support f).Finite)
    (ξ : Fin m → ℝ) : ‖gridFourier f ξ‖ ≤ ∑ x ∈ hf.toFinset, ‖f x‖ := by
  rw [gridFourier_eq_sum hf]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  rw [norm_smul, norm_gridPhase, one_mul]

end FourierNormed

/-! ## Integrals over the torus `[−π, π]ᵐ` -/

/-- The torus `[−π, π]ᵐ`, the basic period of the transform. -/
def gridTorus (m : ℕ) : Set (Fin m → ℝ) := Set.univ.pi fun _ => Set.Icc (-π) π

/-- The torus is measurable. -/
theorem measurableSet_gridTorus : MeasurableSet (gridTorus m) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- The torus is compact. -/
theorem isCompact_gridTorus : IsCompact (gridTorus m) :=
  isCompact_univ_pi fun _ => isCompact_Icc

/-- `∫_{−π}^{π} exp(itn) dt = 2π δₙ₀`. -/
theorem integral_Icc_exp_int (n : ℤ) :
    ∫ t in Icc (-π) π, Complex.exp (I * t * n) = if n = 0 then (2 * π : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  split_ifs with hn
  · subst hn; simp; ring
  · have hc : I * n ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hn)
    have : (fun t : ℝ => Complex.exp (I * t * n)) = fun t : ℝ => Complex.exp ((I * n) * t) := by
      funext t; ring_nf
    rw [this, integral_exp_mul_complex hc, div_eq_zero_iff, sub_eq_zero]
    left
    have h2 : I * n * π = I * n * (-π : ℝ) + n * (2 * π * I) := by push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `exp(i⟨ξ, x⟩) = ∏ⱼ exp(iξⱼxⱼ)`. -/
theorem gridPhase_neg_eq_prod (ξ : Fin m → ℝ) (x : Fin m → ℤ) :
    gridPhase ξ (-x) = ∏ j, Complex.exp (I * ξ j * x j) := by
  rw [gridPhase, ← Complex.exp_sum]
  congr 1
  simp only [Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_neg,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Orthogonality** `∫_{[−π,π]ᵐ} exp(i⟨ξ, x⟩) dξ = (2π)ᵐ δₓ₀`. -/
theorem integral_gridTorus_exp (x : Fin m → ℤ) :
    ∫ ξ in gridTorus m, gridPhase ξ (-x) = if x = 0 then (2 * π) ^ m else 0 := by
  simp only [gridPhase_neg_eq_prod, gridTorus, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (f := fun j (t : ℝ) => Complex.exp (I * t * x j))]
  simp only [integral_Icc_exp_int]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

/-- **The Fourier coefficient** `(2π)^{−m} ∫_{[−π,π]ᵐ} a(ξ) exp(i⟨ξ, x⟩) dξ`. -/
def torusCoeff (a : (Fin m → ℝ) → ℂ) (x : Fin m → ℤ) : ℂ :=
  ((2 * π : ℂ) ^ m)⁻¹ * ∫ ξ in gridTorus m, a ξ * gridPhase ξ (-x)

/-- The coefficients of `1` are `δₓ₀`. -/
theorem torusCoeff_one (x : Fin m → ℤ) :
    torusCoeff (fun _ => 1) x = if x = 0 then 1 else 0 := by
  simp only [torusCoeff, one_mul, integral_gridTorus_exp]
  split_ifs
  · push_cast; exact inv_mul_cancel₀ (pow_ne_zero _ (by simp [Real.pi_ne_zero]))
  · simp

/-- An integrable symbol times a phase is integrable on the torus. -/
theorem integrableOn_mul_gridPhase {a : (Fin m → ℝ) → ℂ}
    (ha : IntegrableOn a (gridTorus m)) (x : Fin m → ℤ) :
    IntegrableOn (fun ξ => a ξ * gridPhase ξ x) (gridTorus m) :=
  ha.mul_continuousOn (continuous_gridPhase x).continuousOn isCompact_gridTorus

/-- The coefficients are additive over finite sums. -/
theorem torusCoeff_sum {ι : Type*} (s : Finset ι) {a : ι → (Fin m → ℝ) → ℂ}
    (ha : ∀ i ∈ s, IntegrableOn (a i) (gridTorus m)) (x : Fin m → ℤ) :
    torusCoeff (fun ξ => ∑ i ∈ s, a i ξ) x = ∑ i ∈ s, torusCoeff (a i) x := by
  simp only [torusCoeff, Finset.sum_mul, ← Finset.mul_sum]
  rw [integral_finsetSum _ fun i hi => integrableOn_mul_gridPhase (ha i hi) _]

/-- The coefficients are homogeneous. -/
theorem torusCoeff_mul_const (a : (Fin m → ℝ) → ℂ) (c : ℂ) (x : Fin m → ℤ) :
    torusCoeff (fun ξ => a ξ * c) x = torusCoeff a x * c := by
  simp only [torusCoeff, mul_right_comm _ c, integral_mul_const]; ring

/-- The coefficients only see `a` almost everywhere on the torus. -/
theorem torusCoeff_congr_ae {a b : (Fin m → ℝ) → ℂ}
    (h : ∀ᵐ ξ ∂(volume.restrict (gridTorus m)), a ξ = b ξ) (x : Fin m → ℤ) :
    torusCoeff a x = torusCoeff b x := by
  simp only [torusCoeff]
  congr 1
  exact setIntegral_congr_ae measurableSet_gridTorus
    ((ae_restrict_iff' measurableSet_gridTorus).1 (h.mono fun ξ h => by rw [h]))

/-- **A translate of the coefficients**:
`ĉ(x + y) − ĉ(x) = (2π)^{−m} ∫ a (e^{−i⟨ξ,y⟩} − 1) e^{i⟨ξ,x⟩}`, `ĉ = torusCoeff a`. -/
theorem torusCoeff_add_sub {a : (Fin m → ℝ) → ℂ} (ha : IntegrableOn a (gridTorus m))
    (y x : Fin m → ℤ) :
    torusCoeff a (x + y) - torusCoeff a x =
      torusCoeff (fun ξ => a ξ * (gridPhase ξ (-y) - 1)) x := by
  have hp : ∀ ξ, gridPhase ξ (-(x + y)) = gridPhase ξ (-x) * gridPhase ξ (-y) := fun ξ => by
    rw [neg_add, gridPhase_add]
  simp only [torusCoeff, hp, ← mul_sub]
  rw [← integral_sub _ (integrableOn_mul_gridPhase ha _)]
  · congr 1; refine integral_congr_ae (ae_of_all _ fun ξ => ?_); simp only; ring
  · refine (IntegrableOn.integrable ?_).congr (ae_of_all _ fun ξ => mul_assoc _ _ _)
    exact (integrableOn_mul_gridPhase ha (-x)).mul_continuousOn
      (continuous_gridPhase _).continuousOn isCompact_gridTorus

/-- **The backward difference of the coefficients**:
`Δₖ⁻[(2π)^{−m} ∫ a e^{i⟨ξ,·⟩}] = (2π)^{−m} ∫ a (1 − e^{−iξₖ}) e^{i⟨ξ,·⟩}`. -/
theorem gridBwd_torusCoeff {a : (Fin m → ℝ) → ℂ} (ha : IntegrableOn a (gridTorus m))
    (k : Fin m) (x : Fin m → ℤ) :
    gridBwd k (torusCoeff a) x =
      torusCoeff (fun ξ => a ξ * (1 - Complex.exp (-(I * ξ k)))) x := by
  have h := torusCoeff_add_sub ha (-gridUnit k) x
  rw [neg_neg, ← sub_eq_add_neg] at h
  rw [gridBwd, ← neg_sub (torusCoeff a (x - gridUnit k)), h]
  simp only [torusCoeff, gridPhase_gridUnit]
  rw [← mul_neg, ← integral_neg]
  congr 2; funext ξ; ring

/-- **The forward difference of the coefficients**:
`Δₖ⁺[(2π)^{−m} ∫ a e^{i⟨ξ,·⟩}] = (2π)^{−m} ∫ a (e^{iξₖ} − 1) e^{i⟨ξ,·⟩}`. -/
theorem gridFwd_torusCoeff {a : (Fin m → ℝ) → ℂ} (ha : IntegrableOn a (gridTorus m))
    (k : Fin m) (x : Fin m → ℤ) :
    gridFwd k (torusCoeff a) x =
      torusCoeff (fun ξ => a ξ * (Complex.exp (I * ξ k) - 1)) x := by
  simp only [gridFwd, torusCoeff_add_sub ha, gridPhase_neg, gridPhase_gridUnit,
    ← Complex.exp_neg, neg_neg]

/-- **Coefficients of a vector-valued symbol**: if `∑ᵢ cᵢ(ξ) vᵢ = w` almost everywhere on the
torus, then `∑ᵢ ĉᵢ(x) vᵢ = δₓ₀ w`, `ĉᵢ = torusCoeff cᵢ`, in any complex vector space. -/
theorem sum_torusCoeff_smul {M : Type*} [AddCommGroup M] [Module ℂ M] {ι : Type*}
    (s : Finset ι) {c : ι → (Fin m → ℝ) → ℂ} (v : ι → M) (w : M)
    (hc : ∀ i ∈ s, IntegrableOn (c i) (gridTorus m))
    (h : ∀ᵐ ξ ∂(volume.restrict (gridTorus m)), ∑ i ∈ s, c i ξ • v i = w) (x : Fin m → ℤ) :
    ∑ i ∈ s, torusCoeff (c i) x • v i = (if x = 0 then (1 : ℂ) else 0) • w := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  simp only [map_sub, map_sum, map_smul, smul_eq_mul]
  have h1 : ∑ i ∈ s, torusCoeff (c i) x * φ (v i) =
      torusCoeff (fun ξ => ∑ i ∈ s, c i ξ * φ (v i)) x := by
    rw [torusCoeff_sum s (fun i hi => (hc i hi).mul_const _)]
    exact Finset.sum_congr rfl fun i _ => (torusCoeff_mul_const _ _ _).symm
  have h2 : torusCoeff (fun ξ => ∑ i ∈ s, c i ξ * φ (v i)) x =
      torusCoeff (fun _ => 1) x * φ w := by
    rw [← torusCoeff_mul_const]
    refine torusCoeff_congr_ae (h.mono fun ξ hξ => ?_) x
    rw [one_mul, ← hξ, map_sum]
    simp [smul_eq_mul]
  rw [h1, h2, torusCoeff_one, sub_self]

/-! ## The denominator of the fundamental solution -/

/-- **The denominator** of [BDeSSV09, (4.7), p. 14],
`D_g(ξ) = ∑ⱼ sin²(ξⱼ/2) − 8g ∑_{j<k} sin²(ξⱼ/2) sin²(ξₖ/2)`. -/
def gridSymbolDenom (g : ℝ) (ξ : Fin m → ℝ) : ℝ :=
  ∑ j, Real.sin (ξ j / 2) ^ 2 -
    8 * g * ∑ j, ∑ k ∈ Finset.Ioi j, Real.sin (ξ j / 2) ^ 2 * Real.sin (ξ k / 2) ^ 2

/-- **The rewritten denominator** [BDeSSV09, Proposition 4.9, proof, p. 15]:
`D_g = ∑ⱼ (1 − 4g ∑_{k≠j} sin²(ξₖ/2)) sin²(ξⱼ/2)`. -/
theorem gridSymbolDenom_eq_sum (g : ℝ) (ξ : Fin m → ℝ) :
    gridSymbolDenom g ξ = ∑ j, (1 - 4 * g * ∑ k ∈ Finset.univ.erase j,
      Real.sin (ξ k / 2) ^ 2) * Real.sin (ξ j / 2) ^ 2 := by
  have h := (Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag (α := Fin m)
    fun k j => Real.sin (ξ k / 2) ^ 2 * Real.sin (ξ j / 2) ^ 2).symm
  simp only [Finset.compl_singleton] at h
  have e : ∀ j, (1 - 4 * g * ∑ k ∈ Finset.univ.erase j, Real.sin (ξ k / 2) ^ 2) *
      Real.sin (ξ j / 2) ^ 2 = Real.sin (ξ j / 2) ^ 2 - 4 * g *
        ∑ k ∈ Finset.univ.erase j, Real.sin (ξ k / 2) ^ 2 * Real.sin (ξ j / 2) ^ 2 := by
    intro j; rw [← Finset.sum_mul]; ring
  have e2 : ∀ j, ∑ k ∈ Finset.Ioi j, (Real.sin (ξ k / 2) ^ 2 * Real.sin (ξ j / 2) ^ 2 +
      Real.sin (ξ j / 2) ^ 2 * Real.sin (ξ k / 2) ^ 2) =
        2 * ∑ k ∈ Finset.Ioi j, Real.sin (ξ j / 2) ^ 2 * Real.sin (ξ k / 2) ^ 2 := by
    intro j; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.mul_sum, h,
    Finset.sum_congr rfl fun j _ => e2 j, ← Finset.mul_sum, gridSymbolDenom]
  ring

/-- **The lower bound** behind [BDeSSV09, Proposition 4.9, p. 15]: for `4(m − 1)g < 1`,
`D_g(ξ) ≥ min(1, 1 − 4(m − 1)g) ∑ⱼ sin²(ξⱼ/2)`. -/
theorem mul_sum_le_gridSymbolDenom (g : ℝ)
    (ξ : Fin m → ℝ) :
    min 1 (1 - 4 * ((m : ℝ) - 1) * g) * ∑ j, Real.sin (ξ j / 2) ^ 2 ≤
      gridSymbolDenom g ξ := by
  rw [gridSymbolDenom_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hT0 : 0 ≤ ∑ k ∈ Finset.univ.erase j, Real.sin (ξ k / 2) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hT : ∑ k ∈ Finset.univ.erase j, Real.sin (ξ k / 2) ^ 2 ≤ (m : ℝ) - 1 := by
    calc ∑ k ∈ Finset.univ.erase j, Real.sin (ξ k / 2) ^ 2
        ≤ ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => by
            rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _
      _ = (m : ℝ) - 1 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
            Nat.cast_sub (Nat.one_le_iff_ne_zero.2 (Fin.pos j).ne')]
          simp
  rcases le_or_gt 0 g with h0 | h0
  · exact (min_le_right _ _).trans (by nlinarith)
  · exact (min_le_left _ _).trans (by nlinarith)

/-- The constant of the lower bound is positive. -/
theorem min_one_sub_pos {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1) :
    0 < min 1 (1 - 4 * ((m : ℝ) - 1) * g) :=
  lt_min one_pos (by linarith)

/-- **[BDeSSV09, Proposition 4.9, p. 15]**: for `4(m − 1)g < 1`, the denominator `D_g` has no
zero in `[0, 2π)ᵐ` other than `ξ = 0`. -/
theorem gridSymbolDenom_ne_zero {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1) {ξ : Fin m → ℝ}
    (hξ : ∀ j, ξ j ∈ Ico 0 (2 * π)) (h0 : ξ ≠ 0) : gridSymbolDenom g ξ ≠ 0 := by
  intro hD
  have hsum : ∑ j, Real.sin (ξ j / 2) ^ 2 = 0 := by
    have h1 := mul_sum_le_gridSymbolDenom g ξ
    have h2 : 0 ≤ ∑ j, Real.sin (ξ j / 2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := min_one_sub_pos hg
    rw [hD] at h1
    nlinarith
  apply h0
  funext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 hsum j
    (Finset.mem_univ _)
  have hs : Real.sin (ξ j / 2) = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hj
  have := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [(hξ j).1, Real.pi_pos])
    (by linarith [(hξ j).2])).1 hs
  simp only [Pi.zero_apply]; linarith

/-- **[BDeSSV09, Proposition 4.9, p. 15]** in the printed form: for `m ≥ 2` and
`g < 1/(4(m − 1))`, `D_g(ξ) ≠ 0` for `ξ ∈ [0, 2π)ᵐ`, `ξ ≠ 0`. -/
theorem gridSymbolDenom_ne_zero' (hm : 2 ≤ m) {g : ℝ} (hg : g < 1 / (4 * ((m : ℝ) - 1)))
    {ξ : Fin m → ℝ} (hξ : ∀ j, ξ j ∈ Ico 0 (2 * π)) (h0 : ξ ≠ 0) : gridSymbolDenom g ξ ≠ 0 := by
  have hm' : (0 : ℝ) < 4 * ((m : ℝ) - 1) := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  refine gridSymbolDenom_ne_zero ?_ hξ h0
  rw [lt_div_iff₀ hm'] at hg
  linarith

/-- **[BDeSSV09, §4, p. 14]**: for `m = 2` and `g > 1/4` the denominator vanishes at points
`ξ ≠ 0` of `(0, 2π)²`: the curves of the second Figure 3. -/
theorem exists_gridSymbolDenom_eq_zero {g : ℝ} (hg : 1 / 4 < g) :
    ∃ ξ : Fin 2 → ℝ, (∀ j, ξ j ∈ Ioo 0 (2 * π)) ∧ ξ ≠ 0 ∧ gridSymbolDenom g ξ = 0 := by
  set s : ℝ := 1 / (4 * g)
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by rw [div_lt_one (by linarith)]; linarith
  set θ := 2 * Real.arcsin (Real.sqrt s)
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
  have hsq1 : Real.sqrt s < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hs1
  have hθ0 : 0 < θ := by have := Real.arcsin_pos.2 hsq; positivity
  have hθ : θ < 2 * π := by
    have := Real.arcsin_le_pi_div_two (Real.sqrt s); linarith [Real.pi_pos]
  have hsin : Real.sin (θ / 2) ^ 2 = s := by
    rw [show θ / 2 = Real.arcsin (Real.sqrt s) by ring,
      Real.sin_arcsin (by linarith) hsq1.le, Real.sq_sqrt hs0.le]
  refine ⟨fun _ => θ, fun _ => ⟨hθ0, hθ⟩, fun h => hθ0.ne' (congrFun h 0), ?_⟩
  simp only [gridSymbolDenom, Fin.sum_univ_two, hsin]
  rw [show (Finset.Ioi (0 : Fin 2)) = {1} by decide, show (Finset.Ioi (1 : Fin 2)) = ∅ by decide]
  simp only [Finset.sum_singleton, Finset.sum_empty, s]
  field_simp
  ring

/-! ## Integrability on the torus -/

/-- `sin²(t/2) ≥ t²/π²` on `[−π, π]` (Jordan's inequality). -/
theorem sq_div_le_sin_sq {t : ℝ} (ht : |t| ≤ π) : t ^ 2 / π ^ 2 ≤ Real.sin (t / 2) ^ 2 := by
  have h1 := Real.mul_le_sin (x := |t| / 2) (by positivity) (by linarith)
  have h2 : Real.sin (|t| / 2) = |Real.sin (t / 2)| := by
    rcases abs_cases t with ⟨h, _⟩ | ⟨h, ht0⟩
    · rw [h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
    · have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := -t / 2) (by linarith) (by linarith)
      rw [h, abs_of_nonpos (by rw [neg_div, Real.sin_neg] at hs; linarith), neg_div,
        Real.sin_neg]
  rw [h2] at h1
  have h3 : |t| / π ≤ |Real.sin (t / 2)| := by
    calc |t| / π = 2 / π * (|t| / 2) := by field_simp
      _ ≤ _ := h1
  have := pow_le_pow_left₀ (by positivity) h3 2
  rwa [div_pow, sq_abs, sq_abs] at this

/-- On the torus, `‖ξ‖²/π² ≤ ∑ⱼ sin²(ξⱼ/2)`. -/
theorem norm_sq_div_le_sum_sin_sq {ξ : Fin m → ℝ} (hξ : ξ ∈ gridTorus m) :
    ‖ξ‖ ^ 2 / π ^ 2 ≤ ∑ j, Real.sin (ξ j / 2) ^ 2 := by
  calc ‖ξ‖ ^ 2 / π ^ 2 ≤ (∑ j, ξ j ^ 2) / π ^ 2 :=
        div_le_div_of_nonneg_right ((sq_norm_le_dotProduct_self ξ).trans_eq
          (by simp [dotProduct, sq])) (by positivity)
    _ = ∑ j, ξ j ^ 2 / π ^ 2 := Finset.sum_div _ _ _
    _ ≤ _ := Finset.sum_le_sum fun j _ => sq_div_le_sin_sq (abs_le.2 (hξ j (mem_univ j)))

/-- The torus lies in the closed ball of radius `π`. -/
theorem norm_le_pi_of_mem_gridTorus {ξ : Fin m → ℝ} (hξ : ξ ∈ gridTorus m) : ‖ξ‖ ≤ π :=
  (pi_norm_le_iff_of_nonneg Real.pi_pos.le).2 fun j => by
    rw [Real.norm_eq_abs]; exact abs_le.2 (hξ j (mem_univ j))

/-- For `4(m − 1)g < 1`, `D_g ≠ 0` almost everywhere on the torus. -/
theorem ae_gridSymbolDenom_ne_zero (hm : 0 < m) {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1) :
    ∀ᵐ ξ ∂(volume.restrict (gridTorus m)), gridSymbolDenom g ξ ≠ 0 := by
  have hne : ∀ᵐ ξ ∂(volume.restrict (gridTorus m)), ξ ≠ 0 := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [hne, ae_restrict_mem measurableSet_gridTorus] with ξ h0 hξ
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.2 h0
  have h1 := mul_sum_le_gridSymbolDenom g ξ
  have h2 := norm_sq_div_le_sum_sin_sq hξ
  have h3 := min_one_sub_pos hg
  have h4 : 0 < ‖ξ‖ ^ 2 / π ^ 2 := by positivity
  exact (lt_of_lt_of_le (mul_pos h3 (lt_of_lt_of_le h4 h2)) h1).ne'

/-- **Integrability for `m ≥ 2`**: a function bounded by `C‖ξ‖⁻¹` on the torus is integrable
there. -/
theorem integrableOn_gridTorus_of_le_inv_norm (hm : 2 ≤ m) {h : (Fin m → ℝ) → ℂ}
    (hmeas : AEStronglyMeasurable h (volume.restrict (gridTorus m))) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ ξ ∈ gridTorus m, ‖h ξ‖ ≤ C * ‖ξ‖⁻¹) : IntegrableOn h (gridTorus m) := by
  have hball : IntegrableOn ((gridTorus m).indicator h) (Metric.ball 0 5) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (α := 1) (C := C)
      (by rw [Module.finrank_fin_fun]; omega) (by rw [Module.finrank_fin_fun]; exact_mod_cast
        (by omega : 1 < m)) (ae_of_all _ fun ξ => ?_)
      ((aestronglyMeasurable_indicator_iff measurableSet_gridTorus).2 hmeas)
    rw [Real.rpow_neg_one]
    by_cases hξ : ξ ∈ gridTorus m
    · rw [indicator_of_mem hξ]; exact hb ξ hξ
    · rw [indicator_of_notMem hξ, norm_zero]; positivity
  refine (hball.mono_set fun ξ hξ => ?_).congr_fun (fun ξ hξ => indicator_of_mem hξ _)
    measurableSet_gridTorus
  rw [Metric.mem_ball, dist_zero_right]
  linarith [norm_le_pi_of_mem_gridTorus hξ, Real.pi_le_four]

/-! ## The coefficient symbols -/

/-- `‖1 − exp(−it)‖ = 2|sin(t/2)|`. -/
theorem norm_one_sub_exp_neg (t : ℝ) :
    ‖1 - Complex.exp (-(I * t))‖ = 2 * |Real.sin (t / 2)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (-t)
  rw [← norm_neg, neg_sub] at h
  rw [show -(I * (t : ℂ)) = I * ((-t : ℝ) : ℂ) by push_cast; ring, h, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, neg_div, Real.sin_neg, abs_neg]
  norm_num

/-- `‖exp(it) − 1‖ = 2|sin(t/2)|`. -/
theorem norm_exp_sub_one (t : ℝ) :
    ‖Complex.exp (I * t) - 1‖ = 2 * |Real.sin (t / 2)| := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  norm_num

/-- `e^{iθ} = cos θ + i sin θ`. -/
theorem exp_I_mul_ofReal (θ : ℝ) : Complex.exp (I * θ) = Real.cos θ + I * Real.sin θ := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, mul_comm I]

/-- `e^{−iθ} = cos θ − i sin θ`. -/
theorem exp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-(I * θ)) = Real.cos θ - I * Real.sin θ := by
  rw [show -(I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast; ring

/-- `(1 − e^{−iθ}) − (e^{iθ} − 1) = 4 sin²(θ/2)`. -/
theorem one_sub_exp_sub (θ : ℝ) :
    (1 - Complex.exp (-(I * θ))) - (Complex.exp (I * θ) - 1) =
      4 * (Real.sin (θ / 2) ^ 2 : ℝ) := by
  have hc : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h2
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
  rw [exp_I_mul_ofReal, exp_neg_I_mul_ofReal, hc]
  push_cast; ring

/-- `(1 − e^{−iθ})(e^{iθ} − 1) = −4 sin²(θ/2)`. -/
theorem one_sub_exp_mul (θ : ℝ) :
    (1 - Complex.exp (-(I * θ))) * (Complex.exp (I * θ) - 1) =
      -(4 * (Real.sin (θ / 2) ^ 2 : ℝ)) := by
  have h : Complex.exp (-(I * θ)) * Complex.exp (I * θ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  linear_combination -h - one_sub_exp_sub θ

/-- The coefficient `(1 − e^{−iξⱼ})/(4D_g(ξ))` of `eⱼ⁺` in `Ê(ξ)` [BDeSSV09, (4.6)]. -/
def symbolFwdCoeff (g : ℝ) (j : Fin m) (ξ : Fin m → ℝ) : ℂ :=
  (1 - Complex.exp (-(I * ξ j))) / ((4 * gridSymbolDenom g ξ : ℝ) : ℂ)

/-- The coefficient `(e^{iξⱼ} − 1)/(4D_g(ξ))` of `eⱼ⁻` in `Ê(ξ)` [BDeSSV09, (4.6)]. -/
def symbolBwdCoeff (g : ℝ) (j : Fin m) (ξ : Fin m → ℝ) : ℂ :=
  (Complex.exp (I * ξ j) - 1) / ((4 * gridSymbolDenom g ξ : ℝ) : ℂ)

/-- The denominator is continuous. -/
theorem continuous_gridSymbolDenom (g : ℝ) : Continuous (gridSymbolDenom (m := m) g) := by
  unfold gridSymbolDenom; fun_prop

/-- The bound `‖z/(4D_g(ξ))‖ ≤ π/(2c) ‖ξ‖⁻¹` for `‖z‖ = 2|sin(ξⱼ/2)|` on the torus. -/
theorem norm_div_denom_le {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1) {ξ : Fin m → ℝ}
    (hξ : ξ ∈ gridTorus m) (j : Fin m) {z : ℂ} (hz : ‖z‖ = 2 * |Real.sin (ξ j / 2)|) :
    ‖z / ((4 * gridSymbolDenom g ξ : ℝ) : ℂ)‖ ≤
      π / (2 * min 1 (1 - 4 * ((m : ℝ) - 1) * g)) * ‖ξ‖⁻¹ := by
  have hc := min_one_sub_pos hg
  set c := min 1 (1 - 4 * ((m : ℝ) - 1) * g)
  set S := ∑ k, Real.sin (ξ k / 2) ^ 2 with hSdef
  have hD : c * S ≤ gridSymbolDenom g ξ := mul_sum_le_gridSymbolDenom g ξ
  have hS : ‖ξ‖ ^ 2 / π ^ 2 ≤ S := norm_sq_div_le_sum_sin_sq hξ
  have hsj : Real.sin (ξ j / 2) ^ 2 ≤ S :=
    Finset.single_le_sum (f := fun k => Real.sin (ξ k / 2) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
  · have : ξ = 0 := norm_eq_zero.1 h0.symm
    subst this
    simp [gridSymbolDenom]
  have hS0 : 0 < S := lt_of_lt_of_le (div_pos (pow_pos hpos 2) (by positivity)) hS
  have hDpos : 0 < gridSymbolDenom g ξ := lt_of_lt_of_le (mul_pos hc hS0) hD
  have hsin : |Real.sin (ξ j / 2)| ≤ Real.sqrt S := Real.abs_le_sqrt hsj
  have hr : 0 < Real.sqrt S := Real.sqrt_pos.2 hS0
  have hsqS' : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS0.le
  have hxi : ‖ξ‖ ≤ π * Real.sqrt S := by
    have h1 : ‖ξ‖ ^ 2 ≤ (π * Real.sqrt S) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS0.le]
      rwa [div_le_iff₀ (by positivity), mul_comm] at hS
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).1 h1
  have h4D : 0 < 4 * gridSymbolDenom g ξ := mul_pos four_pos hDpos
  rw [norm_div, hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h4D, div_le_iff₀ h4D]
  have key : 2 * Real.sqrt S * (2 * c) * ‖ξ‖ ≤ π * (4 * gridSymbolDenom g ξ) := by
    have h1 : 4 * c * Real.sqrt S * ‖ξ‖ ≤ 4 * c * Real.sqrt S * (π * Real.sqrt S) :=
      mul_le_mul_of_nonneg_left hxi (by positivity)
    have h2 : 4 * c * Real.sqrt S * (π * Real.sqrt S) = π * (4 * (c * S)) := by
      calc 4 * c * Real.sqrt S * (π * Real.sqrt S)
          = π * (4 * (c * (Real.sqrt S * Real.sqrt S))) := by ring
        _ = π * (4 * (c * S)) := by rw [hsqS']
    nlinarith [Real.pi_pos]
  calc 2 * |Real.sin (ξ j / 2)| ≤ 2 * Real.sqrt S := by linarith
    _ = 2 * Real.sqrt S * (2 * c) * ‖ξ‖ / (2 * c) * ‖ξ‖⁻¹ := by field_simp
    _ ≤ π * (4 * gridSymbolDenom g ξ) / (2 * c) * ‖ξ‖⁻¹ := by gcongr
    _ = _ := by ring

/-- A symbol `n(ξ)/(4D_g(ξ))` with a continuous numerator of modulus `2|sin(ξⱼ/2)|` is integrable
on the torus for `m ≥ 2` and `4(m − 1)g < 1`. -/
theorem integrableOn_div_gridSymbolDenom (hm : 2 ≤ m) {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1)
    (j : Fin m) {n : (Fin m → ℝ) → ℂ} (hn : Continuous n)
    (hnorm : ∀ ξ, ‖n ξ‖ = 2 * |Real.sin (ξ j / 2)|) :
    IntegrableOn (fun ξ => n ξ / ((4 * gridSymbolDenom g ξ : ℝ) : ℂ)) (gridTorus m) := by
  refine integrableOn_gridTorus_of_le_inv_norm hm ?_ (by
    have := min_one_sub_pos hg; positivity) fun ξ hξ => norm_div_denom_le hg hξ j (hnorm ξ)
  exact (hn.measurable.div
    (Complex.measurable_ofReal.comp ((continuous_gridSymbolDenom g).measurable.const_mul 4))
    ).aestronglyMeasurable

/-- **[BDeSSV09, (4.7)] is integrable for `m ≥ 2`**: the coefficient of `eⱼ⁺`. -/
theorem integrableOn_symbolFwdCoeff (hm : 2 ≤ m) {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1)
    (j : Fin m) : IntegrableOn (symbolFwdCoeff g j) (gridTorus m) :=
  integrableOn_div_gridSymbolDenom hm hg j (by fun_prop) fun _ => norm_one_sub_exp_neg _

/-- **[BDeSSV09, (4.7)] is integrable for `m ≥ 2`**: the coefficient of `eⱼ⁻`. -/
theorem integrableOn_symbolBwdCoeff (hm : 2 ≤ m) {g : ℝ} (hg : 4 * ((m : ℝ) - 1) * g < 1)
    (j : Fin m) : IntegrableOn (symbolBwdCoeff g j) (gridTorus m) :=
  integrableOn_div_gridSymbolDenom hm hg j (by fun_prop) fun _ => norm_exp_sub_one _

/-- **The dimension restriction**: for `m = 1` the coefficient of `e₁⁺` in `Ê(ξ)`,
`(1 − e^{−iξ})/(4 sin²(ξ/2))`, of norm `1/(2|sin(ξ/2)|)`, is not integrable on `[−π, π]`. -/
theorem not_integrableOn_symbolFwdCoeff_one (g : ℝ) :
    ¬ IntegrableOn (symbolFwdCoeff (m := 1) g 0) (gridTorus 1) := by
  intro h
  have he := (volume_preserving_funUnique (Fin 1) ℝ).symm
  replace h := (he.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 h
  have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' gridTorus 1 = Icc (-π) π := by
    ext t
    simp only [mem_preimage, gridTorus, mem_univ_pi]
    simp [MeasurableEquiv.funUnique]
  rw [hpre] at h
  have h2 : IntegrableOn (fun t : ℝ => t ^ (-1 : ℝ)) (Ioo 0 π) := by
    refine Integrable.mono' (h.mono_set (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc (by linarith [Real.pi_pos]) le_rfl)) |>.norm)
      (measurable_id.pow_const _).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun t ht => ?_)
    have hs : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hsle : Real.sin (t / 2) ≤ t / 2 := Real.sin_le (by linarith [ht.1])
    have hD : gridSymbolDenom (m := 1) g (fun _ => t) = Real.sin (t / 2) ^ 2 := by
      simp [gridSymbolDenom]
    have hsymm : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm t = fun _ => t :=
      funext fun i => by fin_cases i; rfl
    simp only [Function.comp_apply, hsymm, symbolFwdCoeff]
    rw [Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _), Real.rpow_neg_one, norm_div,
      norm_one_sub_exp_neg, hD, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs,
      abs_of_pos (by positivity),
      show 2 * Real.sin (t / 2) / (4 * Real.sin (t / 2) ^ 2) = (2 * Real.sin (t / 2))⁻¹ by
        field_simp; ring]
    exact inv_anti₀ (by positivity) (by linarith)
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff Real.pi_pos] at h2
  exact lt_irrefl _ h2

end ClassicalAnalysis
