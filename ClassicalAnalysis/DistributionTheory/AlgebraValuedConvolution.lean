/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.SolidHarmonicFourier
public import ClassicalAnalysis.NormalizedRadial.Convolution
public import ClassicalAnalysis.Fourier.SobolevFourierFunction

/-!
# Tempered distributions valued in a real algebra with a finite basis

A tempered distribution valued in a real algebra `𝔄` with a finite basis `b_J` is read through every
linear functional `ℓ` on `𝔄`, as a family `ℓ ↦ ℓ(A)` of complex tempered distributions on `ℝ^m`.
Here, for every such algebra and basis (the Clifford algebras `R_{0,m}` and `ℝ_{p,q}` in
`CliffordAnalysis`):

* `IsBasisConvolution` — **`W = A ∗ B` as a genuine convolution**, `ℓ(W) = ∑_{I,J} ℓ(b_Ib_J) A_I ∗ B_J`,
  `A_I = A(b_I^*)`, each `A_I ∗ B_J` genuine through the Fourier transform
  (`IsTemperedConvolutionSum`); `dual_mul_eq_sum` — `ℓ(xy) = ∑_{I,J} x_I y_J ℓ(b_Ib_J)`;
* `isBasisConvolution_of_fourier` — the convolution is genuine when `F[A]`, `F[B]`, `F[W]` are the
  functions `c₁|ξ|^aℓ(R₁(ξ))`, `c₂|ξ|^bℓ(R₂(ξ))`, `c₁c₂|ξ|^{a+b}ℓ(R₁(ξ)R₂(ξ))`, `R₁`, `R₂`
  homogeneous of degrees `d₁`, `d₂`, `Re(a + b) + d₁ + d₂ > −m`;
* `basisOfCoords` — the distribution `∑_J f_J b_J` with given coordinates; `IsBasisHardyBoundary` —
  `g ∈ L²` with `H ∗ g = g` for a kernel `H` ([BDKD05bb, (5.32)]); `IsCoordSobolev` — every
  coordinate in `W₂ˢ`;
* `isBasisConvolution_of_symbol`, `exists_isBasisConvolution_of_symbol`,
  `basisConvolution_sobolev_bound`, `isBasisHardyBoundary_of_symbol` — convolutions through
  their symbols, and their bounds on Sobolev spaces ([BDKD05bb, Proposition 5.4, Corollary 5.5]).

Moved out of `CliffordAnalysis/Spherical/SphericalMonogenicConvolution.lean` and
`CliffordAnalysis/Spherical/GeneralizedHilbertSobolev.lean`, which use no Clifford algebra for it
(to the Clifford-free library).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module TemperedDistribution
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace ENNReal

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## Algebra-valued convolution -/

section Basis

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] {κ : Type*} [Fintype κ]

/-- **`W = A ∗ B` as a genuine convolution of `𝔄`-valued tempered distributions**, `𝔄` a real
algebra with a finite basis `bs`, read through every `ℓ`: `ℓ(W) = ∑_{I,J} ℓ(b_Ib_J) A_I ∗ B_J`,
`A_I = A(b_I^*)` the coordinates in the basis. -/
def IsBasisConvolution (bs : Module.Basis κ ℝ 𝔄)
    (A B W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) : Prop :=
  ∀ ℓ : Module.Dual ℝ 𝔄,
    IsTemperedConvolutionSum (ι := κ × κ) (fun I => (ℓ (bs I.1 * bs I.2) : ℂ) • A (bs.coord I.1))
      (fun I => B (bs.coord I.2)) (W ℓ)

/-- `ℓ(xy) = ∑_{I,J} xᵢ yⱼ ℓ(b_Ib_J)` in the coordinates of a basis `b`. -/
theorem dual_mul_eq_sum (bs : Module.Basis κ ℝ 𝔄) (ℓ : Module.Dual ℝ 𝔄) (x y : 𝔄) :
    ℓ (x * y) = ∑ I : κ × κ, bs.coord I.1 x * bs.coord I.2 y * ℓ (bs I.1 * bs I.2) := by
  conv_lhs => rw [← bs.sum_repr x, ← bs.sum_repr y]
  rw [Finset.sum_mul_sum, map_sum, ← Finset.univ_product_univ, Finset.sum_product]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [smul_mul_smul_comm, map_smul, smul_eq_mul, Basis.coord_apply, Basis.coord_apply]

end Basis

/-- A continuous homogeneous function is bounded by `C|ξ|ᵈ`, read through `ℓ`. -/
theorem exists_abs_dual_le {𝔄 : Type*} [AddCommGroup 𝔄] [Module ℝ 𝔄]
    {R : EuclideanSpace ℝ (Fin m) → 𝔄} {d : ℕ} (hR : ∀ ℓ : Module.Dual ℝ 𝔄, Continuous fun ξ => ℓ (R ξ))
    (hh : ∀ (t : ℝ) ξ, R (t • ξ) = t ^ d • R ξ) (ℓ : Module.Dual ℝ 𝔄) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (R ξ)| ≤ C * ‖ξ‖ ^ d := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_of_homogeneous (hR ℓ) (p := d) fun t ξ => by
    rw [hh, map_smul, smul_eq_mul]
  exact ⟨C, hC0, fun ξ => by simpa [Real.norm_eq_abs] using hC ξ⟩

/-- `|ξ|^a|ξ|^b u = |ξ|^{a+b+d}(u/|ξ|ᵈ)` off `0`. -/
theorem cpow_norm_mul_cpow_norm_eq {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) (a b : ℂ) (d : ℕ)
    (u : ℂ) : (‖ξ‖ : ℂ) ^ a * (‖ξ‖ : ℂ) ^ b * u =
      (‖ξ‖ : ℂ) ^ (a + b + d) * (u / ((‖ξ‖ ^ d : ℝ) : ℂ)) := by
  have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  rw [Complex.cpow_add _ _ hn, Complex.cpow_add _ _ hn, Complex.cpow_natCast]
  push_cast
  field_simp

/-- **The convolution is genuine when the Fourier transforms are functions**:
`F[A] = c₁|ξ|^aℓ(R₁(ξ))`, `F[B] = c₂|ξ|^bℓ(R₂(ξ))`, `F[W] = c₁c₂|ξ|^{a+b}ℓ(R₁(ξ)R₂(ξ))` with `R₁`,
`R₂` continuous and homogeneous of degrees `d₁`, `d₂`, `Re(a + b) + d₁ + d₂ > −m`; for every real
algebra `𝔄` with a finite basis `bs` (`ℝ_{0,m}` and its basis `e_A` for `IsCliffordConvolution` of `CliffordAnalysis`). -/
theorem isBasisConvolution_of_fourier {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] {κ : Type*}
    [Fintype κ] {bs : Module.Basis κ ℝ 𝔄}
    {A B W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {c₁ c₂ a b : ℂ} {d₁ d₂ : ℕ}
    {R₁ R₂ : EuclideanSpace ℝ (Fin m) → 𝔄}
    (hR₁ : ∀ ℓ : Module.Dual ℝ 𝔄, Continuous fun ξ => ℓ (R₁ ξ))
    (hR₂ : ∀ ℓ : Module.Dual ℝ 𝔄, Continuous fun ξ => ℓ (R₂ ξ))
    (hh₁ : ∀ (t : ℝ) ξ, R₁ (t • ξ) = t ^ d₁ • R₁ ξ) (hh₂ : ∀ (t : ℝ) ξ, R₂ (t • ξ) = t ^ d₂ • R₂ ξ)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c₁ * ((‖ξ‖ : ℂ) ^ a * (ℓ (R₁ ξ) : ℂ)))
    (hB : ∀ ℓ, IsFunctionDist (𝓕 (B ℓ)) fun ξ => c₂ * ((‖ξ‖ : ℂ) ^ b * (ℓ (R₂ ξ) : ℂ)))
    (hW : ∀ ℓ, IsFunctionDist (𝓕 (W ℓ))
      fun ξ => c₁ * c₂ * ((‖ξ‖ : ℂ) ^ (a + b) * (ℓ (R₁ ξ * R₂ ξ) : ℂ)))
    (hm : 0 < m) (hexp : -(m : ℝ) < (a + b).re + d₁ + d₂) : IsBasisConvolution bs A B W := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  intro ℓ
  set Bs := bs
  set e : κ × κ → ℂ := fun I => (ℓ (Bs I.1 * Bs I.2) : ℂ)
  refine Or.inl ⟨fun I ξ => e I * (c₁ * ((‖ξ‖ : ℂ) ^ a * (Bs.coord I.1 (R₁ ξ) : ℂ))),
    fun I ξ => c₂ * ((‖ξ‖ : ℂ) ^ b * (Bs.coord I.2 (R₂ ξ) : ℂ)), fun I => ?_, fun I => hB _,
    fun I φ => ?_, ?_⟩
  · show IsFunctionDist (𝓕 (e I • A (Bs.coord I.1))) _
    rw [FourierTransform.fourier_smul]
    exact (hA _).smul _
  · obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_dual_le hR₁ hh₁ (Bs.coord I.1)
    obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_dual_le hR₂ hh₂ (Bs.coord I.2)
    set w : EuclideanSpace ℝ (Fin m) → ℂ := fun ξ =>
      ((Bs.coord I.1 (R₁ ξ) * Bs.coord I.2 (R₂ ξ) : ℝ) : ℂ) / ((‖ξ‖ ^ (d₁ + d₂) : ℝ) : ℂ)
    have hwm : AEStronglyMeasurable w := by
      exact ((Complex.measurable_ofReal.comp ((hR₁ _).mul (hR₂ _)).measurable).div
        (Complex.measurable_ofReal.comp (continuous_norm.pow _).measurable)).aestronglyMeasurable
    have hwb : ∀ ξ, ‖w ξ‖ ≤ C₁ * C₂ := fun ξ => by
      rcases eq_or_ne ξ 0 with rfl | hξ
      · simp only [w, norm_zero]
        rcases Nat.eq_zero_or_pos (d₁ + d₂) with h0 | h0
        · rw [h0, pow_zero, Complex.ofReal_one, div_one, Complex.norm_real, Real.norm_eq_abs,
            abs_mul]
          have h1 := hC₁ 0; have h2 := hC₂ 0
          simp only [norm_zero] at h1 h2
          have hd₁ : d₁ = 0 := by omega
          have hd₂ : d₂ = 0 := by omega
          rw [hd₁, pow_zero, mul_one] at h1; rw [hd₂, pow_zero, mul_one] at h2
          exact mul_le_mul h1 h2 (abs_nonneg _) hC₁0
        · rw [zero_pow h0.ne', Complex.ofReal_zero, div_zero, norm_zero]
          exact mul_nonneg hC₁0 hC₂0
      · have hp : (0 : ℝ) < ‖ξ‖ ^ (d₁ + d₂) := pow_pos (norm_pos_iff.2 hξ) _
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos hp, div_le_iff₀ hp, abs_mul, pow_add]
        calc |Bs.coord I.1 (R₁ ξ)| * |Bs.coord I.2 (R₂ ξ)|
            ≤ (C₁ * ‖ξ‖ ^ d₁) * (C₂ * ‖ξ‖ ^ d₂) :=
              mul_le_mul (hC₁ ξ) (hC₂ ξ) (abs_nonneg _) (by positivity)
          _ = C₁ * C₂ * (‖ξ‖ ^ d₁ * ‖ξ‖ ^ d₂) := by ring
    have hexp' : -(finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) <
        (a + b + ((d₁ + d₂ : ℕ) : ℂ)).re := by
      have := hexp
      simp only [Complex.add_re] at this
      simp only [finrank_euclideanSpace_fin, Complex.add_re, Complex.natCast_re]
      push_cast; linarith
    have hi := (integrable_cpow_norm_mul_bdd hexp' hwm hwb φ).const_mul (e I * c₁ * c₂)
    refine hi.congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
    simp only [w]
    rw [show e I * (c₁ * ((‖ξ‖ : ℂ) ^ a * (Bs.coord I.1 (R₁ ξ) : ℂ))) *
        (c₂ * ((‖ξ‖ : ℂ) ^ b * (Bs.coord I.2 (R₂ ξ) : ℂ))) * φ ξ =
        e I * c₁ * c₂ * ((‖ξ‖ : ℂ) ^ a * (‖ξ‖ : ℂ) ^ b *
          (((Bs.coord I.1 (R₁ ξ) * Bs.coord I.2 (R₂ ξ) : ℝ) : ℂ))) * φ ξ by push_cast; ring,
      cpow_norm_mul_cpow_norm_eq hξ a b (d₁ + d₂)]
    ring
  · refine (hW ℓ).congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
    rw [dual_mul_eq_sum Bs ℓ (R₁ ξ) (R₂ ξ)]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← cpow_norm_mul_cpow_norm hξ a b]
    simp only [e]
    ring

/-- Scaling a genuine convolution. -/
theorem IsBasisConvolution.smul {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] {κ : Type*} [Fintype κ]
    {bs : Module.Basis κ ℝ 𝔄} {A B W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    (h : IsBasisConvolution bs A B W) (c c' : ℂ) :
    IsBasisConvolution bs (fun ℓ => c • A ℓ) (fun ℓ => c' • B ℓ) (fun ℓ => (c * c') • W ℓ) :=
  fun ℓ => by
  have h1 := (h ℓ).smul_left c
  have h2 := h1.smul_right c'
  simp only [smul_smul, mul_comm _ c] at h2 ⊢
  convert h2 using 2

/-- **The genuine convolution is unique.** -/
theorem IsBasisConvolution.unique {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] {κ : Type*} [Fintype κ]
    {bs : Module.Basis κ ℝ 𝔄} {A B W W' : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    (h : IsBasisConvolution bs A B W) (h' : IsBasisConvolution bs A B W') : W = W' :=
  funext fun ℓ => IsTemperedConvolutionSum.unique (h ℓ) (h' ℓ)

/-! ## Algebra-valued distributions by their coordinates -/

section Basis

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] {κ : Type*} [Fintype κ] (bs : Module.Basis κ ℝ 𝔄)

/-- **The `𝔄`-valued distribution `f = ∑_J f_J b_J`** with coordinates `u J = f_J` in the basis `bs`,
read through `ℓ`: `ℓ(f) = ∑_J ℓ(b_J) f_J`. -/
def basisOfCoords (u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) (ℓ : Module.Dual ℝ 𝔄) :
    𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  ∑ J, (ℓ (bs J) : ℂ) • u J

/-- **`g ∈ H²`** by [BDKD05bb, (5.32)], p. 17, for `𝔄`-valued `g` and a Hilbert kernel `H`: (C1)
every `ℓ(g)` is an `L²` function, (C2) `H ∗ g = g`, a genuine convolution in the basis `bs`. -/
def IsBasisHardyBoundary (H G : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) : Prop :=
  (∀ ℓ, MemSobolev 0 2 (G ℓ)) ∧ IsBasisConvolution bs H G G

variable {bs}

theorem isFunctionDist_fourier_basisOfCoords {u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {û : κ → EuclideanSpace ℝ (Fin m) → ℂ} (hû : ∀ J, IsFunctionDist (𝓕 (u J)) (û J))
    (ℓ : Module.Dual ℝ 𝔄) :
    IsFunctionDist (𝓕 (basisOfCoords bs u ℓ)) fun ξ => ∑ J, (ℓ (bs J) : ℂ) * û J ξ := by
  rw [basisOfCoords, FourierTransform.fourier_sum]
  simp only [FourierTransform.fourier_smul]
  exact IsFunctionDist.sum Finset.univ fun J _ => (hû J).smul _

/-- **A convolution through symbols**: `F[A] = cℓ(R)`, `F[B] = ∑_j (ℓ(X_j) + iℓ(Y_j))v_j` with the
products integrable against Schwartz functions; then `A ∗ B = W` is genuine whenever
`F[W] = c∑_j (ℓ(RX_j) + iℓ(RY_j))v_j`. -/
theorem isBasisConvolution_of_symbol {A B W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {c : ℂ} {R : EuclideanSpace ℝ (Fin m) → 𝔄} {ι : Type*} [Fintype ι]
    {X Y : ι → EuclideanSpace ℝ (Fin m) → 𝔄} {v : ι → EuclideanSpace ℝ (Fin m) → ℂ}
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ (R ξ) : ℂ))
    (hB : ∀ ℓ, IsFunctionDist (𝓕 (B ℓ)) fun ξ =>
      ∑ j, ((ℓ (X j ξ) : ℂ) + Complex.I * (ℓ (Y j ξ) : ℂ)) * v j ξ)
    (hX : ∀ (ℓ ℓ' : Module.Dual ℝ 𝔄) j (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)),
      Integrable fun ξ => (ℓ (R ξ) : ℂ) * (ℓ' (X j ξ) : ℂ) * v j ξ * φ ξ)
    (hY : ∀ (ℓ ℓ' : Module.Dual ℝ 𝔄) j (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)),
      Integrable fun ξ => (ℓ (R ξ) : ℂ) * (ℓ' (Y j ξ) : ℂ) * v j ξ * φ ξ)
    (hW : ∀ ℓ, IsFunctionDist (𝓕 (W ℓ)) fun ξ =>
      c * ∑ j, ((ℓ (R ξ * X j ξ) : ℂ) + Complex.I * (ℓ (R ξ * Y j ξ) : ℂ)) * v j ξ) :
    IsBasisConvolution bs A B W := by
  intro ℓ
  set e : κ × κ → ℂ := fun I => (ℓ (bs I.1 * bs I.2) : ℂ)
  refine Or.inl ⟨fun I ξ => e I * (c * (bs.coord I.1 (R ξ) : ℂ)),
    fun I ξ => ∑ j, ((bs.coord I.2 (X j ξ) : ℂ) + Complex.I * (bs.coord I.2 (Y j ξ) : ℂ)) * v j ξ,
    fun I => ?_, fun I => hB _, fun I φ => ?_, ?_⟩
  · show IsFunctionDist (𝓕 (e I • A (bs.coord I.1))) _
    rw [FourierTransform.fourier_smul]
    exact (hA _).smul _
  · have h := integrable_finsetSum Finset.univ fun j _ =>
      ((hX (bs.coord I.1) (bs.coord I.2) j φ).const_mul (e I * c)).add
        ((hY (bs.coord I.1) (bs.coord I.2) j φ).const_mul (e I * c * Complex.I))
    refine h.congr (Eventually.of_forall fun ξ => ?_)
    simp only [Finset.mul_sum, Finset.sum_mul, Pi.add_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  · refine (hW ℓ).congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [dual_mul_eq_sum bs ℓ (R ξ)]
    push_cast
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [add_mul, Finset.sum_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [e]
    ring

/-! ### Convolutions through symbols on Sobolev spaces -/

section Symbol

variable {A : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)} {c : ℂ}
  {R : EuclideanSpace ℝ (Fin m) → 𝔄} {p : ℕ}
  (hRm : ∀ ℓ : Module.Dual ℝ 𝔄, Measurable fun ξ => ℓ (R ξ))
  (hR : ∀ ℓ : Module.Dual ℝ 𝔄, ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (R ξ)| ≤ C * ‖ξ‖ ^ p)
include hRm hR

omit hRm in
/-- The coefficients `cℓ(R(ξ)b_J)` of `F[A ∗ f]` are bounded by `C|ξ|ᵖ`, uniformly in `J`. -/
theorem exists_symbol_coeff_bound (c : ℂ) (ℓ : Module.Dual ℝ 𝔄) :
    ∃ C, 0 ≤ C ∧ ∀ J ξ, ‖c * (ℓ (R ξ * bs J) : ℂ)‖ ≤ C * ‖ξ‖ ^ p :=
  exists_uniform_norm_le_pow fun J => by
    obtain ⟨C, hC0, hC⟩ := hR (ℓ ∘ₗ LinearMap.mulRight ℝ (bs J))
    refine ⟨‖c‖ * C, by positivity, fun ξ => ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    gcongr
    exact hC ξ

omit hR [Fintype κ] in
theorem aestronglyMeasurable_symbol_coeff (c : ℂ) (ℓ : Module.Dual ℝ 𝔄) (J : κ) :
    AEStronglyMeasurable fun ξ => c * (ℓ (R ξ * bs J) : ℂ) :=
  ((Complex.measurable_ofReal.comp (hRm (ℓ ∘ₗ LinearMap.mulRight ℝ (bs J)))).const_mul
    _).aestronglyMeasurable

/-- **`A ∗ f` on `W₂ˢ`**, `s ≥ p`, a genuine convolution, for `F[A] = cℓ(R)` with `|ℓ(R(ξ))| ≤
C|ξ|ᵖ`: for `f` with coordinates `u`, `𝓕u_J = û_J`, `(1 + |ξ|²)^{s/2}û_J ∈ L²`, the convolution
exists, its Fourier transform is the function `c ∑_J ℓ(R(ξ)b_J) û_J`, and every coordinate is in
`W₂^{s−p}`. -/
theorem exists_isBasisConvolution_of_symbol
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ (R ξ) : ℂ)) {s : ℝ} (hps : (p : ℝ) ≤ s)
    {u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)} {û : κ → EuclideanSpace ℝ (Fin m) → ℂ}
    (hû : ∀ J, IsFunctionDist (𝓕 (u J)) (û J))
    (hL : ∀ J, MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2) :
    ∃ W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      IsBasisConvolution bs A (basisOfCoords bs u) W ∧
      ∀ ℓ, IsFunctionDist (𝓕 (W ℓ)) (fun ξ => ∑ J, c * (ℓ (R ξ * bs J) : ℂ) * û J ξ) ∧
        MemSobolev (s - p) 2 (W ℓ) := by
  have hM : ∀ ℓ : Module.Dual ℝ 𝔄,
      MemLp (fun ξ => (sobolevWeight (s - p) ξ : ℂ) *
        ∑ J, c * (ℓ (R ξ * bs J) : ℂ) * û J ξ) 2 := fun ℓ => by
    obtain ⟨C, hC0, hC⟩ := exists_symbol_coeff_bound (bs := bs) hR c ℓ
    exact (memLp_sum_mul_of_norm_le_pow hC0 (aestronglyMeasurable_symbol_coeff (bs := bs) hRm c ℓ)
      hC (by linarith) hL).1
  choose W hW hWS using fun ℓ => exists_memSobolev_of_memLp (hM ℓ)
  refine ⟨W, ?_, fun ℓ => ⟨hW ℓ, hWS ℓ⟩⟩
  refine isBasisConvolution_of_symbol (c := c) (R := R) (X := fun J _ => bs J)
    (Y := fun _ _ => 0) (v := û) hA (fun ℓ => ?_) (fun ℓ ℓ' J φ => ?_) (fun ℓ ℓ' J φ => ?_)
    (fun ℓ => ?_)
  · refine (isFunctionDist_fourier_basisOfCoords hû ℓ).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    simp
  · obtain ⟨C, hC0, hC⟩ := hR ℓ
    refine integrable_mul_mul_schwartz_of_norm_le_pow (a := fun ξ =>
      (ℓ (R ξ) : ℂ) * (ℓ' (bs J) : ℂ)) (C := C * ‖(ℓ' (bs J) : ℂ)‖) (by positivity)
      ((Complex.measurable_ofReal.comp (hRm ℓ)).mul_const _).aestronglyMeasurable
      (fun ξ => ?_) hps (hL J) φ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ℓ (R ξ)| * ‖(ℓ' (bs J) : ℂ)‖ ≤ C * ‖ξ‖ ^ p * ‖(ℓ' (bs J) : ℂ)‖ := by
          gcongr; exact hC ξ
      _ = _ := by ring
  · simp only [map_zero, Complex.ofReal_zero, mul_zero, zero_mul]
    exact integrable_zero _ _ _
  · refine (hW ℓ).congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [mul_zero, map_zero, Complex.ofReal_zero, add_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring

/-- **`A ∗` is bounded `W₂ˢ → W₂^{s−p}`**, `s ≥ p`, for `F[A] = cℓ(R)` with `|ℓ(R(ξ))| ≤ C|ξ|ᵖ`: for
each `ℓ` there is `C` with, for every `f` with coordinates `u`, `𝓕u_J = û_J`, the convolution
`W = A ∗ f` (genuine) in `W₂^{s−p}` and `‖(1 + |ξ|²)^{(s−p)/2} F[ℓ(W)]‖₂ ≤
C ∑_J ‖(1 + |ξ|²)^{s/2} û_J‖₂`. -/
theorem basisConvolution_sobolev_bound
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ (R ξ) : ℂ)) {s : ℝ} (hps : (p : ℝ) ≤ s)
    (ℓ : Module.Dual ℝ 𝔄) :
    ∃ C, 0 ≤ C ∧ ∀ (u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
      (û : κ → EuclideanSpace ℝ (Fin m) → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2) →
      ∃ W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
        IsBasisConvolution bs A (basisOfCoords bs u) W ∧
        (∀ ℓ', MemSobolev (s - p) 2 (W ℓ')) ∧
        ∃ ŵ : EuclideanSpace ℝ (Fin m) → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight (s - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2 := by
  obtain ⟨C, hC0, hC⟩ := exists_symbol_coeff_bound (bs := bs) hR c ℓ
  refine ⟨C, hC0, fun u û hû hL => ?_⟩
  obtain ⟨W, hWc, hW⟩ := exists_isBasisConvolution_of_symbol hRm hR hA hps hû hL
  exact ⟨W, hWc, fun ℓ' => (hW ℓ').2, _, (hW ℓ).1, (memLp_sum_mul_of_norm_le_pow hC0
    (aestronglyMeasurable_symbol_coeff (bs := bs) hRm c ℓ) hC (by linarith) hL).2⟩

/-- **The boundary value `½D + ½A ∗ f` lies in `H²`** [BDKD05bb, Proposition 5.4] read through
symbols: for `F[H] = iℓ(U)` with `U` bounded, `F[A] = icℓ(R)` and `F[D] = c ∑_J ℓ(S(ξ)b_J)û_J`
(`D = P_p(∂)f`) with `R`, `S` of growth `|ξ|ᵖ` and `US = R`, `UR = −S`, and `f ∈ W₂ˢ`, `s ≥ p`: the
symbol `½(S + iR)c 𝓕f` is square integrable and fixed by `iU`. -/
theorem isBasisHardyBoundary_of_symbol {H D : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {U S : EuclideanSpace ℝ (Fin m) → 𝔄}
    (hH : ∀ ℓ, IsFunctionDist (𝓕 (H ℓ)) fun ξ => Complex.I * (ℓ (U ξ) : ℂ))
    (hUm : ∀ ℓ : Module.Dual ℝ 𝔄, Measurable fun ξ => ℓ (U ξ))
    (hU : ∀ ℓ : Module.Dual ℝ 𝔄, ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (U ξ)| ≤ C)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => Complex.I * c * (ℓ (R ξ) : ℂ))
    (hSm : ∀ ℓ : Module.Dual ℝ 𝔄, Measurable fun ξ => ℓ (S ξ))
    (hS : ∀ ℓ : Module.Dual ℝ 𝔄, ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (S ξ)| ≤ C * ‖ξ‖ ^ p)
    (hUS : ∀ ξ, U ξ * S ξ = R ξ) (hUR : ∀ᵐ ξ, U ξ * R ξ = -S ξ) {s : ℝ} (hps : (p : ℝ) ≤ s)
    {u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)} {û : κ → EuclideanSpace ℝ (Fin m) → ℂ}
    (hû : ∀ J, IsFunctionDist (𝓕 (u J)) (û J))
    (hL : ∀ J, MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2)
    (hD : ∀ ℓ, IsFunctionDist (𝓕 (D ℓ)) fun ξ => c * ∑ J, (ℓ (S ξ * bs J) : ℂ) * û J ξ) :
    ∃ W : Module.Dual ℝ 𝔄 → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      IsBasisConvolution bs A (basisOfCoords bs u) W ∧
      IsBasisHardyBoundary bs H fun ℓ => (1 / 2 : ℂ) • D ℓ + (1 / 2 : ℂ) • W ℓ := by
  obtain ⟨W, hWc, hW⟩ := exists_isBasisConvolution_of_symbol hRm hR hA hps hû hL
  refine ⟨W, hWc, ?_⟩
  set k : ℂ := c / 2 with hk
  have hG : ∀ ℓ, IsFunctionDist (𝓕 ((1 / 2 : ℂ) • D ℓ + (1 / 2 : ℂ) • W ℓ)) fun ξ =>
      ∑ J, ((ℓ (S ξ * bs J) : ℂ) + Complex.I * (ℓ (R ξ * bs J) : ℂ)) * (k * û J ξ) := by
    intro ℓ
    rw [FourierAdd.fourier_add, FourierTransform.fourier_smul, FourierTransform.fourier_smul]
    refine (((hD ℓ).smul _).add ((hW ℓ).1.smul _)).congr_ae (Eventually.of_forall fun ξ => ?_)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, hk]
    refine Finset.sum_congr rfl fun J _ => ?_
    ring
  have hint : ∀ (a : EuclideanSpace ℝ (Fin m) → ℂ) J, AEStronglyMeasurable a →
      (∃ C, 0 ≤ C ∧ ∀ ξ, ‖a ξ‖ ≤ C * ‖ξ‖ ^ p) → ∀ φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
        Integrable fun ξ => a ξ * û J ξ * φ ξ := fun a J ha ⟨C, hC0, hC⟩ φ =>
    integrable_mul_mul_schwartz_of_norm_le_pow hC0 ha hC hps (hL J) φ
  refine ⟨fun ℓ => ?_, ?_⟩
  · obtain ⟨C, hC0, hC⟩ := exists_uniform_norm_le_pow (a := fun J ξ =>
        ((ℓ (S ξ * bs J) : ℂ) + Complex.I * (ℓ (R ξ * bs J) : ℂ)) * k)
      fun J => by
        obtain ⟨C₁, h₁0, h₁⟩ := hS (ℓ ∘ₗ LinearMap.mulRight ℝ (bs J))
        obtain ⟨C₂, h₂0, h₂⟩ := hR (ℓ ∘ₗ LinearMap.mulRight ℝ (bs J))
        refine ⟨(C₁ + C₂) * ‖k‖, by positivity, fun ξ => ?_⟩
        have h3 : ‖(ℓ (S ξ * bs J) : ℂ) + Complex.I * (ℓ (R ξ * bs J) : ℂ)‖ ≤
            (C₁ + C₂) * ‖ξ‖ ^ p := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
          linarith [show |ℓ (S ξ * bs J)| ≤ C₁ * ‖ξ‖ ^ p from h₁ ξ,
            show |ℓ (R ξ * bs J)| ≤ C₂ * ‖ξ‖ ^ p from h₂ ξ]
        rw [norm_mul]
        calc _ ≤ (C₁ + C₂) * ‖ξ‖ ^ p * ‖k‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
          _ = _ := by ring
    have hmeas : ∀ J, AEStronglyMeasurable fun ξ => ((ℓ (S ξ * bs J) : ℂ) +
        Complex.I * (ℓ (R ξ * bs J) : ℂ)) * k := fun J =>
      (((Complex.measurable_ofReal.comp (hSm (ℓ ∘ₗ LinearMap.mulRight ℝ (bs J)))).add
        ((Complex.measurable_ofReal.comp
          (hRm (ℓ ∘ₗ LinearMap.mulRight ℝ (bs J)))).const_mul _)).mul_const k).aestronglyMeasurable
    have h := (memLp_sum_mul_of_norm_le_pow hC0 hmeas hC (t := 0) (by linarith) hL).1
    refine memSobolev_two_iff.2 ⟨_, hG ℓ, h.ae_eq (Eventually.of_forall fun ξ => ?_)⟩
    simp only [sobolevWeight_zero, Complex.ofReal_one, one_mul]
    exact Finset.sum_congr rfl fun J _ => by ring
  · refine isBasisConvolution_of_symbol (c := Complex.I) (R := U)
      (X := fun J ξ => S ξ * bs J) (Y := fun J ξ => R ξ * bs J)
      (v := fun J ξ => k * û J ξ) hH hG ?_ ?_ fun ℓ => (hG ℓ).congr_ae ?_
    · intro ℓ ℓ' J φ
      obtain ⟨C₁, h₁0, h₁⟩ := hU ℓ
      obtain ⟨C₂, h₂0, h₂⟩ := hS (ℓ' ∘ₗ LinearMap.mulRight ℝ (bs J))
      refine (hint (fun ξ => (ℓ (U ξ) : ℂ) * (ℓ' (S ξ * bs J) : ℂ) * k) J
        ((((Complex.measurable_ofReal.comp (hUm ℓ)).mul
          (Complex.measurable_ofReal.comp
            (hSm (ℓ' ∘ₗ LinearMap.mulRight ℝ (bs J))))).mul_const k).aestronglyMeasurable)
        ⟨C₁ * C₂ * ‖k‖, by positivity, fun ξ => ?_⟩ φ).congr
        (Eventually.of_forall fun ξ => by simp only; ring)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |ℓ (U ξ)| * |ℓ' (S ξ * bs J)| * ‖k‖ ≤ C₁ * (C₂ * ‖ξ‖ ^ p) * ‖k‖ := by
            gcongr; exacts [h₁ ξ, h₂ ξ]
        _ = _ := by ring
    · intro ℓ ℓ' J φ
      obtain ⟨C₁, h₁0, h₁⟩ := hU ℓ
      obtain ⟨C₂, h₂0, h₂⟩ := hR (ℓ' ∘ₗ LinearMap.mulRight ℝ (bs J))
      refine (hint (fun ξ => (ℓ (U ξ) : ℂ) * (ℓ' (R ξ * bs J) : ℂ) * k) J
        ((((Complex.measurable_ofReal.comp (hUm ℓ)).mul
          (Complex.measurable_ofReal.comp
            (hRm (ℓ' ∘ₗ LinearMap.mulRight ℝ (bs J))))).mul_const k).aestronglyMeasurable)
        ⟨C₁ * C₂ * ‖k‖, by positivity, fun ξ => ?_⟩ φ).congr
        (Eventually.of_forall fun ξ => by simp only; ring)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc |ℓ (U ξ)| * |ℓ' (R ξ * bs J)| * ‖k‖ ≤ C₁ * (C₂ * ‖ξ‖ ^ p) * ‖k‖ := by
            gcongr; exacts [h₁ ξ, h₂ ξ]
        _ = _ := by ring
    · filter_upwards [hUR] with ξ hξ
      simp only [← mul_assoc (U ξ), hUS, hξ, neg_mul, map_neg, Complex.ofReal_neg, Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      linear_combination ((ℓ (S ξ * bs J) : ℂ) * (k * û J ξ)) * Complex.I_sq

end Symbol
end Basis

variable (m) in
/-- **`f ∈ W₂ˢ(ℝ^m; 𝔄)`**: every coordinate `u J` of `f` is in `W₂ˢ` (mathlib's
`MemSobolev s 2`). -/
def IsCoordSobolev (s : ℝ) {κ : Type*} (u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) : Prop :=
  ∀ J, MemSobolev s 2 (u J)

end ClassicalAnalysis
