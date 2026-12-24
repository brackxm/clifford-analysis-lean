/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorSzegoL2
public import ClassicalAnalysis.Fourier.MultiplierReflection

/-!
# The Cauchy transform `C⁻` and the Hardy projections on `L²(ℝᵐ; ℂ_{m+1})`

On `L² = L²(ℝᵐ; ℂ_{m+1})` (`Hardy/MultivectorHardyL2.lean`), beside `C⁺ = ½(1 + ē₀H)`
(`cauchyPlusL2`), the second Cauchy transform of the Plemelj–Sokhotski formulae,

`C⁻ = −½ + ½ ē₀H` (`cauchyMinusL2`), `C⁻ = C⁺ − 1`,

and the facts [BDKD10, §2.1] lists for them, `m ≥ 1`:

* `cauchyPlusL2_sub_cauchyMinusL2`, `cauchyPlusL2_cauchyPlusL2`, `neg_cauchyMinusL2_neg_cauchyMinusL2`,
  `cauchyPlusL2_cauchyMinusL2`, `cauchyMinusL2_cauchyPlusL2`, `inner_cauchyPlusL2_cauchyMinusL2` —
  **`C⁺` and `−C⁻` are the complementary orthogonal projections**: `f = C⁺f − C⁻f`, `(C⁺)² = C⁺`,
  `(−C⁻)² = −C⁻`, `C⁺C⁻ = C⁻C⁺ = 0`, `⟨C⁺f, C⁻f⟩ = 0`;
* `mem_euclideanHardyL2_iff_cauchyMinusL2` — `g ∈ H²(ℝᵐ)` iff `C⁻g = 0`;
* `mem_orthogonal_euclideanHardyL2_iff` — **the characterizations of `H²(ℝᵐ)^⊥`**: `h ⊥ H²(ℝᵐ)` iff
  `ē₀H h = −h`, iff `C⁺h = 0`, iff `C⁻h = −h`;
* `fourier_cauchyPlusL2`, `fourier_cauchyMinusL2` — **the spectra of the Cauchy transforms**:
  `C^± = 𝓕⁻[±ψ± 𝓕f]`, `𝓕[C^±f] = ±ψ±𝓕[f]` with `±ψ± = ½(±1 + ē₀ iξ/|ξ|)` acting on `ℂ_{m+1}`
  (`cauchyPlusSymbol`, `cauchyMinusSymbol`, bounded and measurable: `isL2Symbol_cauchyPlusSymbol`,
  `isL2Symbol_cauchyMinusSymbol`), and `fourier_of_mem_euclideanHardyL2` — the spectrum
  `𝓕[g] = 2ψ+𝓕[u]` of `g = u + ē₀v ∈ H²(ℝᵐ)`;
* `hilbertL2_fourier` — `H[𝓕f] = −𝓕[(iξ/|ξ|) f]`;
* `cauchyTransformL2_cauchyPlusL2_of_neg`, `cauchyTransformL2_neg_cauchyMinusL2_of_pos` — **the
  Cauchy integral of `C⁺f` vanishes in `ℝ₋^{m+1}`, that of `−C⁻f` in `ℝ₊^{m+1}`**, through
  `C⁺[f(−·)] = −(C⁻f)(−·)` (`cauchyPlusL2_reflectL2`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis
open scoped ComplexInnerProductSpace FourierTransform

namespace CliffordAnalysis

variable {m : ℕ}

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-- **`C⁻ = ½(−1 + ē₀H)`**, the boundary value from the lower half space. -/
def cauchyMinusL2 (m : ℕ) :
    Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) →L[ℂ]
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))) :=
  (2⁻¹ : ℂ) • (-1 + cliffordL2 m (conjGenZeroOp m) * hilbertL2 m)

private theorem cauchyMinusL2_apply (f : L2) :
    cauchyMinusL2 m f = (2⁻¹ : ℂ) • (-f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) := rfl

/-- **`C⁻ = C⁺ − 1`**. -/
private theorem cauchyMinusL2_eq (f : L2) : cauchyMinusL2 m f = cauchyPlusL2 m f - f := by
  rw [cauchyMinusL2_apply, cauchyPlusL2_apply]
  module

/-- **`f = C⁺[f] − C⁻[f]`**. -/
theorem cauchyPlusL2_sub_cauchyMinusL2 (f : L2) : cauchyPlusL2 m f - cauchyMinusL2 m f = f := by
  rw [cauchyMinusL2_eq, sub_sub_cancel]

/-- **`C⁺[C⁺[f]] = C⁺[f]`**, `m ≥ 1`. -/
theorem cauchyPlusL2_cauchyPlusL2 (hm : 0 < m) (f : L2) :
    cauchyPlusL2 m (cauchyPlusL2 m f) = cauchyPlusL2 m f :=
  mem_euclideanHardyL2_iff_cauchyPlusL2.1 (cauchyPlusL2_mem_euclideanHardyL2 hm f)

/-- **`C⁺[C⁻[f]] = 0`**, `m ≥ 1`. -/
theorem cauchyPlusL2_cauchyMinusL2 (hm : 0 < m) (f : L2) : cauchyPlusL2 m (cauchyMinusL2 m f) = 0 := by
  rw [cauchyMinusL2_eq, map_sub, cauchyPlusL2_cauchyPlusL2 hm, sub_self]

/-- **`C⁻[C⁺[f]] = 0`**, `m ≥ 1`. -/
theorem cauchyMinusL2_cauchyPlusL2 (hm : 0 < m) (f : L2) : cauchyMinusL2 m (cauchyPlusL2 m f) = 0 := by
  rw [cauchyMinusL2_eq, cauchyPlusL2_cauchyPlusL2 hm, sub_self]

/-- **`(−C⁻)[−C⁻[f]] = −C⁻[f]`**, `m ≥ 1`. -/
theorem neg_cauchyMinusL2_neg_cauchyMinusL2 (hm : 0 < m) (f : L2) :
    -cauchyMinusL2 m (-cauchyMinusL2 m f) = -cauchyMinusL2 m f := by
  rw [map_neg, neg_neg, cauchyMinusL2_eq (cauchyMinusL2 m f), cauchyPlusL2_cauchyMinusL2 hm, zero_sub]

/-- `−C⁻` is the orthogonal projection onto `H²(ℝᵐ)^⊥`, `m ≥ 1`. -/
private theorem starProjection_orthogonal_euclideanHardyL2_eq_neg_cauchyMinusL2 (hm : 0 < m) (f : L2) :
    (euclideanHardyL2 m)ᗮ.starProjection f = -cauchyMinusL2 m f := by
  rw [starProjection_orthogonal_euclideanHardyL2 hm, cauchyMinusL2_apply]
  module

/-- **`⟨C⁺[f], C⁻[f]⟩ = 0`**, `m ≥ 1`. -/
theorem inner_cauchyPlusL2_cauchyMinusL2 (hm : 0 < m) (f g : L2) :
    ⟪cauchyPlusL2 m f, cauchyMinusL2 m g⟫ = 0 := by
  have h : -cauchyMinusL2 m g ∈ (euclideanHardyL2 m)ᗮ := by
    rw [← starProjection_orthogonal_euclideanHardyL2_eq_neg_cauchyMinusL2 hm]
    exact Submodule.starProjection_apply_mem _ g
  have h0 := h (cauchyPlusL2 m f) (cauchyPlusL2_mem_euclideanHardyL2 hm f)
  rw [inner_neg_right, neg_eq_zero] at h0
  exact h0

/-- **`g ∈ H²(ℝᵐ)` iff `C⁻[g] = 0`**. -/
theorem mem_euclideanHardyL2_iff_cauchyMinusL2 {g : L2} : g ∈ euclideanHardyL2 m ↔ cauchyMinusL2 m g = 0 := by
  rw [cauchyMinusL2_eq, sub_eq_zero, mem_euclideanHardyL2_iff_cauchyPlusL2]

/-- **The characterizations of `H²(ℝᵐ)^⊥`**: `h ⊥ H²(ℝᵐ)` iff `ē₀H[h] = −h`, iff `C⁺[h] = 0`, iff
`C⁻[h] = −h`, `m ≥ 1`. -/
theorem mem_orthogonal_euclideanHardyL2_iff (hm : 0 < m) {h : L2} :
    (h ∈ (euclideanHardyL2 m)ᗮ ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m h) = -h) ∧
      (h ∈ (euclideanHardyL2 m)ᗮ ↔ cauchyPlusL2 m h = 0) ∧
      (h ∈ (euclideanHardyL2 m)ᗮ ↔ cauchyMinusL2 m h = -h) := by
  have h1 : cauchyPlusL2 m h = 0 ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m h) = -h := by
    rw [cauchyPlusL2_apply]
    simp only [smul_eq_zero, inv_eq_zero, two_ne_zero, false_or]
    exact ⟨fun h0 => eq_neg_of_add_eq_zero_right h0, fun h0 => by rw [h0, add_neg_cancel]⟩
  have h2 : h ∈ (euclideanHardyL2 m)ᗮ ↔ cauchyPlusL2 m h = 0 := by
    rw [← Submodule.starProjection_eq_self_iff,
      starProjection_orthogonal_euclideanHardyL2_eq_neg_cauchyMinusL2 hm, cauchyMinusL2_eq, neg_sub,
      sub_eq_self]
  have h3 : cauchyMinusL2 m h = -h ↔ cauchyPlusL2 m h = 0 := by
    rw [cauchyMinusL2_eq, sub_eq_neg_self]
  exact ⟨h2.trans h1, h2, h2.trans h3.symm⟩

/-! ## The spectra of the Cauchy transforms -/

variable (m) in
/-- **The symbol `ψ+ = ½(1 + ē₀ iξ/|ξ|)` of `C⁺`**, acting on `ℂ_{m+1}`. -/
def cauchyPlusSymbol (ξ : EuclideanSpace ℝ (Fin m)) : CliffordC m →L[ℂ] CliffordC m :=
  (2⁻¹ : ℂ) • (1 + cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ)

variable (m) in
/-- **The symbol `−ψ− = ½(−1 + ē₀ iξ/|ξ|)` of `C⁻`**, acting on `ℂ_{m+1}`. -/
def cauchyMinusSymbol (ξ : EuclideanSpace ℝ (Fin m)) : CliffordC m →L[ℂ] CliffordC m :=
  (2⁻¹ : ℂ) • (-1 + cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ)

private theorem isL2Symbol_ezeroHilbert :
    IsL2Symbol fun ξ : EuclideanSpace ℝ (Fin m) =>
      cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ :=
  (IsL2Symbol.const _).mul isL2Symbol_hilbertSymbol

theorem isL2Symbol_cauchyPlusSymbol : IsL2Symbol (cauchyPlusSymbol m) :=
  ((IsL2Symbol.const 1).add isL2Symbol_ezeroHilbert).const_smul _

theorem isL2Symbol_cauchyMinusSymbol : IsL2Symbol (cauchyMinusSymbol m) :=
  ((IsL2Symbol.const (-1)).add isL2Symbol_ezeroHilbert).const_smul _

private theorem opFourierMultiplierL2_ezeroHilbert (g : L2) :
    opFourierMultiplierL2 (fun ξ => cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ) g =
      cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) := by
  rw [← opFourierMultiplierL2_comp (IsL2Symbol.const _) isL2Symbol_hilbertSymbol,
    opFourierMultiplierL2_const, ← hilbertL2_eq, cliffordL2_apply]

/-- **[BDKD10, (31)]**: `C⁺ = 𝓕⁻[ψ+ 𝓕f]`. -/
theorem cauchyPlusL2_eq_opFourierMultiplierL2 (f : L2) :
    cauchyPlusL2 m f = opFourierMultiplierL2 (cauchyPlusSymbol m) f := by
  unfold cauchyPlusSymbol
  rw [opFourierMultiplierL2_smul _ ((IsL2Symbol.const 1).add
    isL2Symbol_ezeroHilbert), opFourierMultiplierL2_add (IsL2Symbol.const 1) isL2Symbol_ezeroHilbert,
    opFourierMultiplierL2_const, ptwL2_one, opFourierMultiplierL2_ezeroHilbert, cauchyPlusL2_apply]

/-- **[BDKD10, (31)]**: `C⁻ = 𝓕⁻[−ψ− 𝓕f]`. -/
theorem cauchyMinusL2_eq_opFourierMultiplierL2 (f : L2) :
    cauchyMinusL2 m f = opFourierMultiplierL2 (cauchyMinusSymbol m) f := by
  unfold cauchyMinusSymbol
  rw [opFourierMultiplierL2_smul _ ((IsL2Symbol.const (-1)).add
    isL2Symbol_ezeroHilbert), opFourierMultiplierL2_add (IsL2Symbol.const (-1))
    isL2Symbol_ezeroHilbert, opFourierMultiplierL2_const, opFourierMultiplierL2_ezeroHilbert,
    cauchyMinusL2_apply, show (-1 : CliffordC m →L[ℂ] CliffordC m) = (-1 : ℂ) • 1 from
      (neg_one_smul ℂ _).symm,
    ptwL2_smul, ptwL2_one, neg_one_smul]

/-- **[BDKD10, (29)]**: `𝓕[C⁺f] = ψ+𝓕[f]`. -/
theorem fourier_cauchyPlusL2 (f : L2) :
    𝓕 (cauchyPlusL2 m f) = opSymbolMulL2 (cauchyPlusSymbol m) (𝓕 f) := by
  rw [cauchyPlusL2_eq_opFourierMultiplierL2, fourier_opFourierMultiplierL2]

/-- **[BDKD10, (29)]**: `𝓕[C⁻f] = −ψ−𝓕[f]`. -/
theorem fourier_cauchyMinusL2 (f : L2) :
    𝓕 (cauchyMinusL2 m f) = opSymbolMulL2 (cauchyMinusSymbol m) (𝓕 f) := by
  rw [cauchyMinusL2_eq_opFourierMultiplierL2, fourier_opFourierMultiplierL2]

/-- **[BDKD10, (37)]**: an analytic signal `g = u + ē₀v ∈ H²(ℝᵐ)` has the spectrum
`𝓕[g] = (1 + ē₀ iξ/|ξ|)𝓕[u] = 2ψ+𝓕[u]`. -/
theorem fourier_of_mem_euclideanHardyL2 {g : L2} (hg : g ∈ euclideanHardyL2 m) :
    𝓕 g = opSymbolMulL2 (fun ξ => 1 + cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ)
        (𝓕 (cliffordL2 m (reOp m) g)) ∧
      𝓕 g = (2 : ℂ) • opSymbolMulL2 (cauchyPlusSymbol m) (𝓕 (cliffordL2 m (reOp m) g)) := by
  set u := cliffordL2 m (reOp m) g
  have key : opFourierMultiplierL2
      (fun ξ => 1 + cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ) u =
      u + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m u) := by
    rw [opFourierMultiplierL2_add (IsL2Symbol.const 1) isL2Symbol_ezeroHilbert,
      opFourierMultiplierL2_const, ptwL2_one, opFourierMultiplierL2_ezeroHilbert]
  have h1 : 𝓕 g = opSymbolMulL2 (fun ξ => 1 + cliffordLift m (conjGenZeroOp m) * hilbertSymbol m ξ)
      (𝓕 u) := by
    conv_lhs => rw [eq_hardyAL2_reL2 hg, hardyAL2_apply, ← key]
    rw [fourier_opFourierMultiplierL2]
  refine ⟨h1, ?_⟩
  unfold cauchyPlusSymbol
  rw [h1, opSymbolMulL2_smul _ ((IsL2Symbol.const 1).add isL2Symbol_ezeroHilbert),
    smul_smul]
  norm_num

private theorem hilbertSymbol_neg (ξ : EuclideanSpace ℝ (Fin m)) :
    hilbertSymbol m (-ξ) = -hilbertSymbol m ξ := by
  have h : spatialVec (-ξ) = -spatialVec ξ := by
    simp [spatialVec, Finset.sum_neg_distrib]
  rw [hilbertSymbol, hilbertSymbol, h, map_neg, map_neg, smul_neg]
  simp only [hilbertScalar, norm_neg]

/-- **[BDKD10, (26)], the second formula**: `H[𝓕f] = −𝓕[(iξ/|ξ|) f]`, the survey's
`ē₀H[𝓕f] = e₀𝓕[iω f]`. -/
theorem hilbertL2_fourier (g : L2) :
    hilbertL2 m (𝓕 g) = -𝓕 (opSymbolMulL2 (hilbertSymbol m) g) := by
  rw [hilbertL2_eq, opFourierMultiplierL2_fourier isL2Symbol_hilbertSymbol]
  simp only [hilbertSymbol_neg]
  have e : (fun ξ : EuclideanSpace ℝ (Fin m) => -hilbertSymbol m ξ) =
      fun ξ => (-1 : ℂ) • hilbertSymbol m ξ := funext fun ξ => (neg_one_smul ℂ _).symm
  rw [e, opSymbolMulL2_smul _ isL2Symbol_hilbertSymbol, neg_one_smul]
  exact (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin m)) (CliffordC m)).map_neg _

private theorem cauchyPlusSymbol_neg (ξ : EuclideanSpace ℝ (Fin m)) :
    cauchyPlusSymbol m (-ξ) = -cauchyMinusSymbol m ξ := by
  unfold cauchyPlusSymbol cauchyMinusSymbol
  rw [hilbertSymbol_neg, show ∀ A B : CliffordC m →L[ℂ] CliffordC m, A * -B = -(A * B) from
    fun A B => mul_neg A B]
  module

theorem reflectL2_eq_reflectionL2 (f : L2) : reflectL2 f = reflectionL2 f := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg
    (volume : Measure (EuclideanSpace ℝ (Fin m)))), coeFn_reflectionL2 f] with y h1 h2
  rw [reflectL2, h1, h2]
  rfl

/-- **`C⁺[f(−·)] = −(C⁻f)(−·)`**. -/
theorem cauchyPlusL2_reflectL2 (f : L2) : cauchyPlusL2 m (reflectL2 f) = -reflectL2 (cauchyMinusL2 m f) := by
  have hs : IsL2Symbol (cauchyPlusSymbol m) :=
    ((IsL2Symbol.const 1).add isL2Symbol_ezeroHilbert).const_smul _
  have hm : IsL2Symbol (cauchyMinusSymbol m) :=
    ((IsL2Symbol.const (-1)).add isL2Symbol_ezeroHilbert).const_smul _
  rw [reflectL2_eq_reflectionL2, reflectL2_eq_reflectionL2, cauchyPlusL2_eq_opFourierMultiplierL2,
    opFourierMultiplierL2_reflectionL2 hs, cauchyMinusL2_eq_opFourierMultiplierL2, ← map_neg]
  congr 1
  simp only [cauchyPlusSymbol_neg]
  have e : (fun ξ : EuclideanSpace ℝ (Fin m) => -cauchyMinusSymbol m ξ) =
      fun ξ => (-1 : ℂ) • cauchyMinusSymbol m ξ := funext fun ξ => (neg_one_smul ℂ _).symm
  rw [e, opFourierMultiplierL2_smul _ hm, neg_one_smul]

private theorem poissonL2_zero (q : EuclideanSpace ℝ (Fin m) × ℝ) : poissonL2 m 0 q = 0 := by
  rw [← zero_smul ℂ (0 : L2), poissonL2_smul, zero_smul]

/-- **[BDKD10, (38)]**: `C[C⁺f] = 0` in `ℝ₋^{m+1}`, `m ≥ 1`. -/
theorem cauchyTransformL2_cauchyPlusL2_of_neg (hm : 0 < m) (f : L2)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : q.2 < 0) : cauchyTransformL2 m (cauchyPlusL2 m f) q = 0 := by
  have hq' : 0 < (-q).2 := by rw [Prod.snd_neg]; linarith
  rw [cauchyTransformL2_eq_neg_reflect, cauchyTransformL2_eq_poissonL2 _ hq', cauchyPlusL2_reflectL2,
    cauchyMinusL2_cauchyPlusL2 hm, reflectL2_eq_reflectionL2, map_zero, neg_zero,
    poissonL2_zero, neg_zero]

/-- **[BDKD10, (39)]**: `C[−C⁻f] = 0` in `ℝ₊^{m+1}`, `m ≥ 1`. -/
theorem cauchyTransformL2_neg_cauchyMinusL2_of_pos (hm : 0 < m) (f : L2)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m (-cauchyMinusL2 m f) q = 0 := by
  rw [cauchyTransformL2_eq_poissonL2 _ hq, map_neg, cauchyPlusL2_cauchyMinusL2 hm, neg_zero,
    poissonL2_zero]

end CliffordAnalysis
