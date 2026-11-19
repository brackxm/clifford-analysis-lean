/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicConvolution

/-!
# The generalized Hilbert transforms on Sobolev spaces

[BDKD05bb, §5.2, pp. 16–17]: Proposition 5.4 and Corollary 5.5. A tempered distribution valued in a
real algebra `𝔄` with a finite basis `b_J` is given by its coordinates `u J = f_J`, its family
`ℓ ↦ ℓ(f) = ∑_J ℓ(b_J) f_J` (`basisOfCoords`; `cliffordOfCoords` for the basis `e_A` of `R_{0,m}`);
`f ∈ W₂ˢ` when every coordinate is in mathlib's `MemSobolev s 2` (`IsCoordSobolev`), i.e. `𝓕f_J`
is a function with `(1 + |ξ|²)^{s/2} 𝓕f_J ∈ L²` (`memSobolev_two_iff`). The boundary space `H²` is
read by its characterization (5.32), p. 17: `g ∈ L²` (C1) and `𝓗[g] = g` (C2), with `𝓗 = H ∗` a
Hilbert transform (`IsBasisHardyBoundary`; `IsCliffordHardyBoundary` for that of the CK model).
The results are proved through symbols for any such algebra
(`ClassicalAnalysis/DistributionTheory/AlgebraValuedConvolution.lean`, with `isBasisConvolution_of_symbol`,
`exists_isBasisConvolution_of_symbol`, `basisConvolution_sobolev_bound` and
`isBasisHardyBoundary_of_symbol`), and read in `R_{0,m}` here and in `ℝ_{3,0}` in
`Hardy/SpaceCauchyKernel.lean`:

* `isFunctionDist_fourier_hilbertPFamily_symbol` — `F[H_p] = i(2πi)ᵖ ω P_p(ξ)`, `ω = ξ/|ξ|`
  (`hilbertPSymbol` = `ωP_p(ξ)`), and `isFunctionDist_fourier_hilbertFamily_unitVecAt` — `F[H] = iω`;
* `isFunctionDist_fourier_polyDerivLeft_basisOfCoords` — `F[P_p(∂)f] = (2πi)ᵖ∑_J ℓ(P_p(ξ)b_J)𝓕f_J`;
* `IsCliffordMonogenicHomogeneous.hilbertPFamily_conv_mem_hardy` — **[BDKD05bb, Proposition 5.4]**:
  `½P_p(∂)f + ½𝓗_p[f] ∈ H²(ℝ^m)` for `f ∈ W₂ˢ`, `s ≥ p`: its symbol `½(1 + iω)(2πi)ᵖP_p(ξ)𝓕f` is
  square integrable and fixed by `iω`, `(iω)² = 1`;
* `IsCliffordMonogenicHomogeneous.hilbertPFamily_conv_sobolev_bound` —
  **[BDKD05bb, Corollary 5.5]**: `𝓗_p : W₂ˢ → W₂^{s−p}` is bounded,
  `‖(1 + |ξ|²)^{(s−p)/2}F[𝓗_p f]_ℓ‖₂ ≤ C ∑_J ‖(1 + |ξ|²)^{s/2}𝓕f_J‖₂`.

The paper's proof of Proposition 5.4 claims `H_p ∈ L₁` (refuted, `not_integrable_inv`); the
statement holds through the symbol, which is a polynomial of degree `p` times the bounded `iω`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module TemperedDistribution
open scoped ContDiff SchwartzMap FourierTransform ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## `P_p(∂)` on algebra-valued distributions -/

section Basis

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℝ 𝔄] {κ : Type*} [Fintype κ] (bs : Module.Basis κ ℝ 𝔄)

variable {bs}

/-- **`F[P_p(∂)f]`** for `f` with coordinates `u` in the basis `bs`, `𝓕u_J = û_J`, and
`P_p = ∑ₖ Pₖbₖ` with the `Pₖ` of temperate growth: `(2πi)ᵖ ∑_J ℓ(P_p(ξ)b_J) û_J`. -/
theorem isFunctionDist_fourier_polyDerivLeft_basisOfCoords {ι : Type*} [Fintype ι]
    {P : ι → EuclideanPoint m → ℝ} (b : ι → 𝔄) (p : ℕ)
    (hP : ∀ k, (fun ξ => (((P k ∘ euclideanSpaceEquiv m) ξ : ℝ) : ℂ)).HasTemperateGrowth)
    {u : κ → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)}
    {û : κ → EuclideanSpace ℝ (Fin m) → ℂ} (hû : ∀ J, IsFunctionDist (𝓕 (u J)) (û J))
    (ℓ : Module.Dual ℝ 𝔄) :
    IsFunctionDist (𝓕 (polyDerivLeft m P b p (basisOfCoords bs u) ℓ)) fun ξ =>
      (2 * Real.pi * Complex.I) ^ p * ∑ J, (ℓ (polyAt m P b ξ * bs J) : ℂ) * û J ξ := by
  simp only [polyDerivLeft, FourierTransform.fourier_sum, fourier_polyDerivOp]
  have hk : ∀ k, IsFunctionDist (((2 * Real.pi * Complex.I) ^ p) •
      solidMul (EuclideanSpace ℝ (Fin m)) (P k ∘ euclideanSpaceEquiv m)
        (𝓕 (basisOfCoords bs u (ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)))))
      (fun ξ => (2 * Real.pi * Complex.I) ^ p * (((P k ∘ euclideanSpaceEquiv m) ξ : ℂ) *
        ∑ J, ((ℓ ∘ₗ LinearMap.mulLeft ℝ (b k)) (bs J) : ℂ) * û J ξ)) :=
    fun k => ((isFunctionDist_fourier_basisOfCoords hû _).smulLeftCLM (hP k)).smul _
  refine (IsFunctionDist.sum Finset.univ fun k _ => hk k).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  simp only [polyAt, Finset.sum_mul, map_sum, smul_mul_assoc, map_smul, smul_eq_mul,
    LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun k _ => ?_
  ring

end Basis

variable (m) in
/-- **The Clifford-valued distribution `f = ∑_J f_J e_J`** with coordinates `u J = f_J`, read
through `ℓ`: `ℓ(f) = ∑_J ℓ(e_J) f_J`. -/
abbrev cliffordOfCoords (u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) :=
  basisOfCoords (euclideanCliffordBasis m) u

variable (m) in
/-- **`g ∈ H²(ℝ^m)`** by [BDKD05bb, (5.32)], p. 17: (C1) every `ℓ(g)` is an `L²` function, (C2)
`𝓗[g] = g`, `𝓗 = H ∗` the Hilbert transform, a genuine convolution. -/
abbrev IsCliffordHardyBoundary
    (G : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) : Prop :=
  IsBasisHardyBoundary (euclideanCliffordBasis m) (hilbertFamily m) G

/-! ## The symbols `ω` and `ωP_p(ξ)` -/

variable (m) in
/-- `ω = ξ/|ξ|` in `R_{0,m}` (`0` at `ξ = 0`). -/
def unitVecAt (ξ : EuclideanSpace ℝ (Fin m)) : EuclideanCliffordAlgebra m :=
  ‖ξ‖⁻¹ • vecAt m ξ

variable (m) in
/-- `ωP_p(ξ) = ξP_p(ξ)/|ξ|`, the symbol of `H_p` up to `i(2πi)ᵖ`. -/
def hilbertPSymbol {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanCliffordAlgebra m :=
  ‖ξ‖⁻¹ • (vecAt m ξ * polyAt m P b ξ)

theorem unitVecAt_mul_polyAt {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitVecAt m ξ * polyAt m P b ξ = hilbertPSymbol m P b ξ := by
  rw [unitVecAt, hilbertPSymbol, smul_mul_assoc]

/-- `ω · ωP_p(ξ) = −P_p(ξ)` off `0`. -/
theorem unitVecAt_mul_hilbertPSymbol {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) :
    unitVecAt m ξ * hilbertPSymbol m P b ξ = -polyAt m P b ξ := by
  have hn : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  rw [unitVecAt, hilbertPSymbol, smul_mul_smul_comm, ← mul_assoc, vecAt_mul_vecAt, smul_mul_assoc,
    one_mul, smul_smul, show ‖ξ‖⁻¹ * ‖ξ‖⁻¹ * -‖ξ‖ ^ 2 = -1 by field_simp, neg_one_smul]

theorem dual_unitVecAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (ξ : EuclideanSpace ℝ (Fin m)) : ℓ (unitVecAt m ξ) = ‖ξ‖⁻¹ * ℓ (vecAt m ξ) := by
  rw [unitVecAt, map_smul, smul_eq_mul]

theorem measurable_dual_unitVecAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Measurable fun ξ => ℓ (unitVecAt m ξ) := by
  simp only [dual_unitVecAt]
  exact measurable_norm.inv.mul (continuous_dual_vecAt ℓ).measurable

theorem exists_abs_dual_unitVecAt_le (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (unitVecAt m ξ)| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_dual_le (R := vecAt m) (d := 1) continuous_dual_vecAt
    (fun t ξ => by rw [pow_one, vecAt_smul]) ℓ
  refine ⟨C, hC0, fun ξ => ?_⟩
  rw [dual_unitVecAt, abs_mul, abs_inv, abs_norm]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [hC0]
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    calc ‖ξ‖⁻¹ * |ℓ (vecAt m ξ)| ≤ ‖ξ‖⁻¹ * (C * ‖ξ‖ ^ 1) := by gcongr; exact hC ξ
      _ = C := by field_simp

theorem dual_hilbertPSymbol_mul {ι : Type*} [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanCliffordAlgebra m) (ξ : EuclideanSpace ℝ (Fin m)) :
    ℓ (hilbertPSymbol m P b ξ * y) = ‖ξ‖⁻¹ * ℓ (vecAt m ξ * polyAt m P b ξ * y) := by
  rw [hilbertPSymbol, smul_mul_assoc, map_smul, smul_eq_mul]

/-- **`F[H] = iω`**, `ω = ξ/|ξ|`. -/
theorem isFunctionDist_fourier_hilbertFamily_unitVecAt (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertFamily m ℓ)) fun ξ => Complex.I * (ℓ (unitVecAt m ξ) : ℂ) :=
  (isFunctionDist_fourier_hilbertFamily hm ℓ).congr_ae (Eventually.of_forall fun ξ => by
    simp only
    rw [dual_unitVecAt, Complex.ofReal_mul, Complex.ofReal_inv, Complex.cpow_neg_one])

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

theorem exists_abs_dual_polyAt_mul_le (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanCliffordAlgebra m) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (polyAt m P b ξ * y)| ≤ C * ‖ξ‖ ^ p :=
  exists_abs_dual_le hP.continuous_dual_polyAt hP.polyAt_smul (ℓ ∘ₗ LinearMap.mulRight ℝ y)

theorem measurable_dual_polyAt_mul (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanCliffordAlgebra m) : Measurable fun ξ => ℓ (polyAt m P b ξ * y) :=
  (hP.continuous_dual_polyAt (ℓ ∘ₗ LinearMap.mulRight ℝ y)).measurable

variable (hb : LinearIndependent ℝ b)
include hb

theorem measurable_dual_hilbertPSymbol_mul (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanCliffordAlgebra m) : Measurable fun ξ => ℓ (hilbertPSymbol m P b ξ * y) := by
  simp only [dual_hilbertPSymbol_mul P b]
  exact measurable_norm.inv.mul
    (hP.continuous_dual_vecAt_mul_polyAt hb (ℓ ∘ₗ LinearMap.mulRight ℝ y)).measurable

theorem exists_abs_dual_hilbertPSymbol_mul_le (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (y : EuclideanCliffordAlgebra m) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (hilbertPSymbol m P b ξ * y)| ≤ C * ‖ξ‖ ^ p := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_dual_le (hP.continuous_dual_vecAt_mul_polyAt hb)
    hP.vecAt_mul_polyAt_smul (ℓ ∘ₗ LinearMap.mulRight ℝ y)
  refine ⟨C, hC0, fun ξ => ?_⟩
  rw [dual_hilbertPSymbol_mul P b, abs_mul, abs_inv, abs_norm]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp [hC0]
    · simp [zero_pow hp.ne']
  · have hn : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
    calc ‖ξ‖⁻¹ * |ℓ (vecAt m ξ * polyAt m P b ξ * y)| ≤ ‖ξ‖⁻¹ * (C * ‖ξ‖ ^ (p + 1)) := by
          gcongr; exact hC ξ
      _ = C * ‖ξ‖ ^ p := by field_simp; ring

/-- **[BDKD05bb, (5.31)] as a function**: `F[H_p] = i(2πi)ᵖ ωP_p(ξ)`. -/
theorem isFunctionDist_fourier_hilbertPFamily_symbol (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertPFamily m p P b ℓ)) fun ξ =>
      Complex.I * (2 * Real.pi * Complex.I) ^ p * (ℓ (hilbertPSymbol m P b ξ) : ℂ) := by
  refine (hP.isFunctionDist_fourier_hilbertPFamily hb hm ℓ).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  have hc := two_div_cauchyConst_mul_radialNormalizer (m := m) p
  have hpow : ((-2 : ℂ)) ^ p * (Real.pi : ℂ) ^ p * (-Complex.I) ^ p =
      (2 * Real.pi * Complex.I) ^ p := by
    rw [← mul_pow, ← mul_pow]; congr 1; ring
  simp only
  rw [Complex.cpow_neg_one, hilbertPSymbol, map_smul, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, pow_succ]
  set X : ℂ := (‖ξ‖ : ℂ)⁻¹ * (ℓ (vecAt m ξ * polyAt m P b ξ) : ℂ)
  linear_combination (-(-Complex.I) ^ p * (-Complex.I) * X) * hc + (-(-Complex.I) * X) * hpow

theorem measurable_dual_hilbertPSymbol (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Measurable fun ξ => ℓ (hilbertPSymbol m P b ξ) := by
  simpa only [mul_one] using hP.measurable_dual_hilbertPSymbol_mul hb ℓ 1

theorem exists_abs_dual_hilbertPSymbol_le (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (hilbertPSymbol m P b ξ)| ≤ C * ‖ξ‖ ^ p := by
  simpa only [mul_one] using hP.exists_abs_dual_hilbertPSymbol_mul_le hb ℓ 1

/-- **[BDKD05bb, Proposition 5.4]**: for `P_p` homogeneous monogenic of degree `p` and `f ∈ W₂ˢ`,
`s ≥ p`, the boundary value `½P_p(∂)f + ½𝓗_p[f]`, `𝓗_p[f] = H_p ∗ f` a genuine convolution, lies
in `H²(ℝ^m)`, read by (5.32): it is square integrable (C1) and fixed by `𝓗 = H ∗` (C2): its symbol
`½(1 + iω)(2πi)ᵖP_p(ξ)𝓕f`, `(iω)² = 1`. -/
theorem hilbertPFamily_conv_mem_hardy (hm : 0 < m) {s : ℝ} (hps : (p : ℝ) ≤ s)
    {u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)} (hu : IsCoordSobolev m s u) :
    ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
      IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
      IsCliffordHardyBoundary m fun ℓ =>
        (1 / 2 : ℂ) • polyDerivLeft m P b p (cliffordOfCoords m u) ℓ + (1 / 2 : ℂ) • W ℓ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  choose û hû hL using fun J => memSobolev_two_iff.1 (hu J)
  exact isBasisHardyBoundary_of_symbol (hP.measurable_dual_hilbertPSymbol hb)
    (hP.exists_abs_dual_hilbertPSymbol_le hb) (isFunctionDist_fourier_hilbertFamily_unitVecAt hm)
    measurable_dual_unitVecAt exists_abs_dual_unitVecAt_le
    (hP.isFunctionDist_fourier_hilbertPFamily_symbol hb hm)
    (fun ℓ => by simpa only [mul_one] using hP.measurable_dual_polyAt_mul ℓ 1)
    (fun ℓ => by simpa only [mul_one] using hP.exists_abs_dual_polyAt_mul_le ℓ 1)
    (unitVecAt_mul_polyAt P b)
    (by filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ using
      unitVecAt_mul_hilbertPSymbol P b hξ) hps hû hL
    (isFunctionDist_fourier_polyDerivLeft_basisOfCoords b p
      (fun k => (hP.isSolidHarmonic_coord hb k).hasTemperateGrowth_ofReal) hû)

/-- **[BDKD05bb, Corollary 5.5]**: `𝓗_p` is a bounded operator `W₂ˢ → W₂^{s−p}`, `s ≥ p`: for each
`ℓ` there is `C` with, for every `f` with coordinates `u`, `𝓕u_J = û_J`, the convolution
`W = H_p ∗ f` (genuine) in `W₂^{s−p}` and
`‖(1 + |ξ|²)^{(s−p)/2} F[ℓ(W)]‖₂ ≤ C ∑_J ‖(1 + |ξ|²)^{s/2} û_J‖₂`, the `W₂ˢ` norms on the Fourier
side: the symbol `i(2πi)ᵖωP_p(ξ)` is a polynomial of degree `p` times the bounded `iω`. -/
theorem hilbertPFamily_conv_sobolev_bound (hm : 0 < m) {s : ℝ} (hps : (p : ℝ) ≤ s)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : Finset (Fin m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ))
      (û : Finset (Fin m) → EuclideanSpace ℝ (Fin m) → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2) →
      ∃ W : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(EuclideanSpace ℝ (Fin m), ℂ),
        IsCliffordConvolution m (hilbertPFamily m p P b) (cliffordOfCoords m u) W ∧
        (∀ ℓ', MemSobolev (s - p) 2 (W ℓ')) ∧
        ∃ ŵ : EuclideanSpace ℝ (Fin m) → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight (s - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2 :=
  basisConvolution_sobolev_bound (hP.measurable_dual_hilbertPSymbol hb)
    (hP.exists_abs_dual_hilbertPSymbol_le hb)
    (hP.isFunctionDist_fourier_hilbertPFamily_symbol hb hm) hps ℓ

end IsCliffordMonogenicHomogeneous

end CliffordAnalysis
