/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorCauchyL2
public import ClassicalAnalysis.HalfSpace.PoissonLp

/-!
# The Hardy spaces `Hᵖ(ℝ₊^{m+1})` of monogenic functions; the case `p = 2`

On the half space `ℝ₊^{m+1} = {(x̲, x₀) | x₀ > 0}`, for `ℂ_{m+1}`-valued functions
(`Hardy/MultivectorHardyHalfSpace.lean`):

* `hardyNormHS p F` — **`‖F‖_{Hᵖ} = sup_{x₀>0} ‖F(·, x₀)‖_{Lᵖ(ℝᵐ)}`**, in `ℝ≥0∞`, for every
  `p : ℝ≥0∞`; `IsHardyHpUpperHS p F` — **`F ∈ Hᵖ(ℝ₊^{m+1})`**: monogenic in `x₀ > 0` with
  `‖F‖_{Hᵖ} < ∞`; its slices are in `Lᵖ` (`IsHardyHpUpperHS.memLp`);
* `isHardyHpUpperHS_two_iff` — **at `p = 2` it is `H²(ℝ₊^{m+1})`** (`IsHardyUpperHS`, bounded
  `∫ |F(·, x₀)|²`);
* `IsHardyUpperHS.hardyNormHS_eq` — **the boundary map is isometric**: `‖F‖_{H²} = ‖F⁺‖_{L²}` for
  the boundary value `F⁺` of `F` (`IsHardyUpperHS.exists_boundary`); the slices increase to `F⁺`
  in norm, `‖F(·, x₀)‖₂ ≤ ‖F⁺‖₂` (`IsHardyUpperHS.eLpNorm_slice_le`);
* `hardyNormHS_poissonL2_le`, `isHardyHpUpperHS_cauchyTransformL2` — **`P[g]`, `C[g]` in `Hᵖ`**:
  `‖P[g]‖_{Hᵖ} ≤ ‖g‖_p` for `1 ≤ p < ∞` (`ClassicalAnalysis/HalfSpace/PoissonLp.lean`), so
  `C[g] = P[g] ∈ Hᵖ(ℝ₊^{m+1})` for `g ∈ H²(ℝᵐ) ∩ Lᵖ(ℝᵐ)` — the first step of stage 2;
* `mem_euclideanHardyL2_iff_cauchyMinusSymbol`, `mem_euclideanHardyL2_iff_cauchyPlusSymbol` —
  **the Paley–Wiener characterization of `H²(ℝᵐ)`**: `g ∈ H²(ℝᵐ)` iff `ψ⁻(ξ)𝓕g(ξ) = 0` almost
  everywhere, iff `ψ⁺(ξ)𝓕g(ξ) = 𝓕g(ξ)`, `ψ^± = ½(±1 + ē₀ iξ/|ξ|)`;
* `isHardyUpperHS_iff_paleyWiener` — **the Paley–Wiener characterization of `H²(ℝ₊^{m+1})`**:
  `F ∈ H²(ℝ₊^{m+1})` iff `F(x̲, x₀) = 𝓕⁻(e^{−2π|ξ|x₀}𝓕g)(x̲)` on `x₀ > 0` for some `g ∈ L²(ℝᵐ)`
  with `ψ⁻𝓕g = 0`, `m ≥ 1`;
* `isSelfAdjoint_cauchyPlusL2`, `kerzmanSteinL2`, `kerzmanSteinL2_eq_zero` — **the Kerzman–Stein
  operator `A = C⁺ − (C⁺)*` of the flat boundary vanishes**: `C⁺ = ½(1 + ē₀H)` is self-adjoint,
  so the Szegő projection is the Cauchy projection (`starProjection_euclideanHardyL2`), the flat
  case of [BDeS08, §7];
* `hardyNormHS_eq_and_tendsto_of_poisson`, `hardyNormHS_cauchyTransformL2_eq` — **a Poisson
  integral `F = P[f]` of `f ∈ Lᵖ`, `1 ≤ p < ∞`, has `‖F‖_{Hᵖ} = ‖f‖_p` and `F(·, x₀) → f` in
  `Lᵖ`** (`ClassicalAnalysis.tendsto_eLpNorm_poisson_sub`); so for `C[g]`, `g ∈ H²(ℝᵐ) ∩ Lᵖ`;
* `IsHardyUpperHS.eq_integral_poisson_add` — **the semigroup property of `H²(ℝ₊^{m+1})`**,
  `F(·, x₀ + s) = P_s ∗ F(·, x₀)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology FourierTransform
open scoped ENNReal ComplexInnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-! ## The spaces `Hᵖ(ℝ₊^{m+1})` -/

variable (m) in
/-- **`‖F‖_{Hᵖ} = sup_{x₀>0} ‖F(·, x₀)‖_{Lᵖ(ℝᵐ)}`**, in `ℝ≥0∞`. -/
def hardyNormHS (p : ℝ≥0∞) (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) : ℝ≥0∞ :=
  ⨆ z > (0 : ℝ), eLpNorm (fun x => F (x, z)) p volume

/-- **`F ∈ Hᵖ(ℝ₊^{m+1})`**: monogenic in `x₀ > 0` with `sup_{x₀>0} ‖F(·, x₀)‖_p < ∞`. -/
def IsHardyHpUpperHS (p : ℝ≥0∞) (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) : Prop :=
  IsMonogenicHS F {q | 0 < q.2} ∧ hardyNormHS m p F < ∞

theorem eLpNorm_slice_le_hardyNormHS (p : ℝ≥0∞) (F : 𝔼 × ℝ → CliffordC m) {z : ℝ} (hz : 0 < z) :
    eLpNorm (fun x => F (x, z)) p volume ≤ hardyNormHS m p F :=
  le_iSup₂ (f := fun z (_ : 0 < z) => eLpNorm (fun x => F (x, z)) p volume) z hz

/-- **The slices of `F ∈ Hᵖ(ℝ₊^{m+1})` are in `Lᵖ(ℝᵐ)`.** -/
theorem IsHardyHpUpperHS.memLp {p : ℝ≥0∞} {F : 𝔼 × ℝ → CliffordC m} (hF : IsHardyHpUpperHS p F)
    {z : ℝ} (hz : 0 < z) : MemLp (fun x => F (x, z)) p :=
  (eLpNorm_slice_le_hardyNormHS p F hz).trans_lt hF.2

/-- `∫ |f|² = ‖f‖₂²` for `f ∈ L²`. -/
private theorem integral_norm_sq_eq {f : 𝔼 → CliffordC m} (hf : MemLp f 2) :
    ∫ x, ‖f x‖ ^ 2 = (eLpNorm f 2 volume).toReal ^ 2 := by
  rw [← Lp.norm_toLp f hf, L2_norm_sq_eq_integral (𝕜 := ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

/-- **`H²(ℝ₊^{m+1})` is `Hᵖ(ℝ₊^{m+1})` at `p = 2`**. -/
theorem isHardyHpUpperHS_two_iff {F : 𝔼 × ℝ → CliffordC m} :
    IsHardyHpUpperHS 2 F ↔ IsHardyUpperHS F := by
  constructor
  · intro hF
    refine ⟨hF.1, fun z hz => hF.memLp hz, ⟨(hardyNormHS m 2 F).toReal ^ 2, ?_⟩⟩
    rintro r ⟨z, hz, rfl⟩
    rw [integral_norm_sq_eq (hF.memLp hz)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      (ENNReal.toReal_mono hF.2.ne (eLpNorm_slice_le_hardyNormHS 2 F hz)) 2
  · rintro ⟨hmono, hL, M, hM⟩
    refine ⟨hmono, lt_of_le_of_lt (iSup₂_le fun z hz => ?_)
      (ENNReal.ofReal_lt_top (r := Real.sqrt M))⟩
    have h := hM ⟨z, hz, rfl⟩
    rw [integral_norm_sq_eq (hL z hz)] at h
    rw [← ENNReal.ofReal_toReal (hL z hz).eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le h)

/-! ## The norm of the boundary value -/

/-- **The slices of `F ∈ H²(ℝ₊^{m+1})` are bounded by its boundary value**:
`‖F(·, x₀)‖₂ ≤ ‖F⁺‖₂` whenever `F = C[F⁺]` with `F⁺ ∈ H²(ℝᵐ)`. -/
theorem IsHardyUpperHS.eLpNorm_slice_le {F : 𝔼 × ℝ → CliffordC m} (hF : IsHardyUpperHS F)
    {g : L2} (hg : g ∈ euclideanHardyL2 m)
    (hC : ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) {z : ℝ} (hz : 0 < z) :
    eLpNorm (fun x => F (x, z)) 2 volume ≤ eLpNorm g 2 volume := by
  have hext : ∀ x, F (x, z) = halfSpaceExt ((𝓕 g : L2) : 𝔼 → CliffordC m) (x, z) := fun x => by
    have hq : 0 < (x, z).2 := hz
    rw [hC _ hq, cauchyTransformL2_eq_poissonL2_of_mem hg hq, poissonL2_eq_halfSpaceExt g hq]
  have h1 : ∫ x, ‖F (x, z)‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    simp_rw [hext]
    refine (integral_norm_sq_halfSpaceExt_le (Lp.memLp _) hz).trans_eq ?_
    rw [← L2_norm_sq_eq_integral (𝕜 := ℂ), Lp.norm_fourier_eq]
  rw [integral_norm_sq_eq (hF.2.1 z hz), Lp.norm_def] at h1
  rw [← ENNReal.ofReal_toReal (hF.2.1 z hz).eLpNorm_ne_top,
    ← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  exact ENNReal.ofReal_le_ofReal ((pow_le_pow_iff_left₀ ENNReal.toReal_nonneg
    ENNReal.toReal_nonneg two_ne_zero).1 h1)

/-- **The boundary map `H²(ℝ₊^{m+1}) → H²(ℝᵐ)` is isometric**: `‖F‖_{H²} = ‖F⁺‖₂` for the boundary
value `F⁺` of `F`, the limit of the slices in `L²`, `m ≥ 1`. -/
theorem IsHardyUpperHS.hardyNormHS_eq (hm : 0 < m) {F : 𝔼 × ℝ → CliffordC m}
    (hF : IsHardyUpperHS F) {g : L2}
    (hlim : Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    hardyNormHS m 2 F = eLpNorm g 2 volume := by
  obtain ⟨g', hg', hC, hlim', -⟩ := hF.exists_boundary hm
  have hgg : g' = g := eq_of_tendsto_L2 hF.2.1 hlim' hlim
  subst hgg
  refine le_antisymm (iSup₂_le fun z hz => hF.eLpNorm_slice_le hg' hC hz) ?_
  -- the slices tend to `g` in `L²`, so their norms tend to `‖g‖₂`
  set s : ℝ → L2 := fun z => if hz : 0 < z then (hF.2.1 z hz).toLp _ else 0
  have hs : ∀ z, 0 < z → ‖s z - g'‖ ^ 2 = ∫ x, ‖F (x, z) - (g' : 𝔼 → CliffordC m) x‖ ^ 2 :=
    fun z hz => by
      rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (s z) g', (hF.2.1 z hz).coeFn_toLp] with x h1 h2
      simp only [s, hz, dite_true] at h1 ⊢
      rw [h1, Pi.sub_apply, h2]
  have hts : Tendsto s (𝓝[>] 0) (𝓝 g') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h2 : Tendsto (fun z => ‖s z - g'‖ ^ 2) (𝓝[>] 0) (𝓝 0) :=
      hlim'.congr' (eventually_nhdsWithin_of_forall fun z hz => (hs z hz).symm)
    have h3 := h2.sqrt
    rw [Real.sqrt_zero] at h3
    exact h3.congr fun z => Real.sqrt_sq (norm_nonneg _)
  have hen : Tendsto (fun z => ‖s z‖ₑ) (𝓝[>] 0) (𝓝 ‖g'‖ₑ) :=
    (continuous_eNorm.tendsto g').comp hts
  rw [← Lp.eNorm_def]
  refine le_of_tendsto hen (eventually_nhdsWithin_of_forall fun z hz' => ?_)
  have hz : 0 < z := hz'
  simp only [s, hz, dite_true, Lp.eNorm_def]
  rw [eLpNorm_congr_ae (hF.2.1 z hz).coeFn_toLp]
  exact eLpNorm_slice_le_hardyNormHS 2 F hz

/-! ## Poisson and Cauchy integrals in `Hᵖ(ℝ₊^{m+1})`, `1 ≤ p < ∞` -/

/-- **`‖P[g]‖_{Hᵖ} ≤ ‖g‖_p`** for `g ∈ L²(ℝᵐ)` and `1 ≤ p < ∞`, the Poisson integral contracting
`Lᵖ` (`ClassicalAnalysis.eLpNorm_poisson_le`). -/
theorem hardyNormHS_poissonL2_le {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (g : L2) :
    hardyNormHS m p (poissonL2 m g) ≤ eLpNorm g p volume :=
  iSup₂_le fun _ hz => eLpNorm_poisson_le (Lp.aestronglyMeasurable g) hp hpt hz

/-- **`C[g] ∈ Hᵖ(ℝ₊^{m+1})` for `g ∈ H²(ℝᵐ) ∩ Lᵖ(ℝᵐ)`**, `1 ≤ p < ∞`, `m ≥ 1`, with
`‖C[g]‖_{Hᵖ} ≤ ‖g‖_p`: `C[g] = P[g]` on `H²(ℝᵐ)`. -/
theorem isHardyHpUpperHS_cauchyTransformL2 (hm : 0 < m) {g : L2} (hg : g ∈ euclideanHardyL2 m)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hgp : MemLp g p) :
    IsHardyHpUpperHS p (cauchyTransformL2 m g) ∧
      hardyNormHS m p (cauchyTransformL2 m g) ≤ eLpNorm g p volume := by
  have heq : hardyNormHS m p (cauchyTransformL2 m g) = hardyNormHS m p (poissonL2 m g) := by
    refine iSup_congr fun z => iSup_congr fun hz => ?_
    congr 1
    funext x
    exact cauchyTransformL2_eq_poissonL2_of_mem hg (q := (x, z)) hz
  have hle : hardyNormHS m p (cauchyTransformL2 m g) ≤ eLpNorm g p volume :=
    heq ▸ hardyNormHS_poissonL2_le hp hpt g
  exact ⟨⟨(isHardyUpperHS_cauchyTransformL2 hm g).1, hle.trans_lt hgp⟩, hle⟩

/-! ## The Paley–Wiener characterization -/

/-- `ψ⁻(ξ)w = −½(w − ē₀ iξ/|ξ| w)`, half the growing spectral projection of the system. -/
private theorem cauchyMinusSymbol_eq_halfSpaceProj (ξ : 𝔼) (w : CliffordC m) :
    cauchyMinusSymbol m ξ w = -(2⁻¹ : ℂ) • halfSpaceProj (systemHS m) 1 ξ w := by
  rw [halfSpaceProj_systemHS, show cauchyMinusSymbol m ξ w = (2⁻¹ : ℂ) •
    (-w + cliffordLift m (conjGenZeroOp m) (hilbertSymbol m ξ w)) from rfl]
  module

private theorem cauchyPlusSymbol_eq (ξ : 𝔼) (w : CliffordC m) :
    cauchyPlusSymbol m ξ w = w + cauchyMinusSymbol m ξ w := by
  rw [show cauchyMinusSymbol m ξ w = (2⁻¹ : ℂ) •
      (-w + cliffordLift m (conjGenZeroOp m) (hilbertSymbol m ξ w)) from rfl,
    show cauchyPlusSymbol m ξ w = (2⁻¹ : ℂ) •
      (w + cliffordLift m (conjGenZeroOp m) (hilbertSymbol m ξ w)) from rfl]
  module

/-- **The Paley–Wiener characterization of `H²(ℝᵐ)`**: `g ∈ H²(ℝᵐ)` iff its spectrum lies in the
range of `ψ⁺`, i.e. `ψ⁻(ξ)𝓕g(ξ) = 0` almost everywhere, `ψ⁻ = ½(−1 + ē₀ iξ/|ξ|)`. -/
theorem mem_euclideanHardyL2_iff_cauchyMinusSymbol (g : L2) :
    g ∈ euclideanHardyL2 m ↔
      ∀ᵐ ξ, cauchyMinusSymbol m ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) = 0 := by
  rw [mem_euclideanHardyL2_iff_halfSpaceProj]
  refine Filter.eventually_congr (Eventually.of_forall fun ξ => ?_)
  rw [cauchyMinusSymbol_eq_halfSpaceProj, smul_eq_zero]
  simp

/-- **The Paley–Wiener characterization of `H²(ℝᵐ)`**, with `ψ⁺ = ½(1 + ē₀ iξ/|ξ|)`:
`g ∈ H²(ℝᵐ)` iff `ψ⁺(ξ)𝓕g(ξ) = 𝓕g(ξ)` almost everywhere. -/
theorem mem_euclideanHardyL2_iff_cauchyPlusSymbol (g : L2) :
    g ∈ euclideanHardyL2 m ↔
      ∀ᵐ ξ, cauchyPlusSymbol m ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) =
        ((𝓕 g : L2) : 𝔼 → CliffordC m) ξ := by
  rw [mem_euclideanHardyL2_iff_cauchyMinusSymbol]
  refine Filter.eventually_congr (Eventually.of_forall fun ξ => ?_)
  rw [cauchyPlusSymbol_eq, add_eq_left]

/-- **The Paley–Wiener characterization of `H²(ℝ₊^{m+1})`**, `m ≥ 1`: `F ∈ H²(ℝ₊^{m+1})` iff
`F(x̲, x₀) = 𝓕⁻(e^{−2π|ξ|x₀}𝓕g)(x̲)` on `x₀ > 0` for some `g ∈ L²(ℝᵐ)` with
`ψ⁻(ξ)𝓕g(ξ) = 0` almost everywhere; `g` is then the boundary value of `F`. -/
theorem isHardyUpperHS_iff_paleyWiener (hm : 0 < m) {F : 𝔼 × ℝ → CliffordC m} :
    IsHardyUpperHS F ↔ ∃ g : L2,
      (∀ᵐ ξ, cauchyMinusSymbol m ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) = 0) ∧
        ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = halfSpaceExt ((𝓕 g : L2) : 𝔼 → CliffordC m) q := by
  constructor
  · intro hF
    obtain ⟨g, hg, hC, -, -⟩ := hF.exists_boundary hm
    refine ⟨g, (mem_euclideanHardyL2_iff_cauchyMinusSymbol g).1 hg, fun q hq => ?_⟩
    rw [hC q hq, cauchyTransformL2_eq_poissonL2_of_mem hg hq, poissonL2_eq_halfSpaceExt g hq]
  · rintro ⟨g, hg, hF⟩
    have hdec := (mem_euclideanHardyL2_iff_halfSpaceProj g).1
      ((mem_euclideanHardyL2_iff_cauchyMinusSymbol g).2 hg)
    exact (isHardyUpperHS_halfSpaceExt (Lp.memLp _) hdec).congr fun q hq => (hF q hq).symm

/-! ## The Kerzman–Stein operator of the flat boundary -/

/-- **`C⁺ = ½(1 + ē₀H)` is self-adjoint**, `ē₀H` being self-adjoint. -/
theorem isSelfAdjoint_cauchyPlusL2 : IsSelfAdjoint (cauchyPlusL2 m) := by
  refine ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 fun f g => ?_
  have h : ∀ f : L2, cauchyPlusL2 m f =
      (2⁻¹ : ℂ) • (f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) := fun f => rfl
  rw [ContinuousLinearMap.coe_coe, h, h, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, inner_conjGenZeroL2_hilbertL2]
  congr 1
  simp [map_inv₀, map_ofNat]

variable (m) in
/-- **The Kerzman–Stein operator** `A = C⁺ − (C⁺)*` of `L²(ℝᵐ; ℂ_{m+1})` [BDeS08, §7]. -/
def kerzmanSteinL2 : L2 →L[ℂ] L2 :=
  cauchyPlusL2 m - ContinuousLinearMap.adjoint (cauchyPlusL2 m)

/-- **The Kerzman–Stein operator of the flat boundary vanishes**: `(C⁺)* = C⁺`, so the Szegő
projection onto `H²(ℝᵐ)` is the Cauchy projection `C⁺` (`starProjection_euclideanHardyL2`). -/
theorem kerzmanSteinL2_eq_zero : kerzmanSteinL2 m = 0 := by
  rw [kerzmanSteinL2, ← ContinuousLinearMap.star_eq_adjoint, isSelfAdjoint_cauchyPlusL2.star_eq,
    sub_self]

/-! ## Poisson integrals of `Lᵖ` functions: the norm and the boundary values -/

/-- **A Poisson integral of `f ∈ Lᵖ` has `Hᵖ` norm `‖f‖_p` and boundary value `f` in `Lᵖ`**,
`1 ≤ p < ∞`: if `F(x̲, x₀) = (P_{x₀} ∗ f)(x̲)` on `x₀ > 0`, then `‖F‖_{Hᵖ} = ‖f‖_p` and
`F(·, x₀) → f` in `Lᵖ` as `x₀ → 0⁺` (`ClassicalAnalysis.tendsto_eLpNorm_poisson_sub`). -/
theorem hardyNormHS_eq_and_tendsto_of_poisson {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞)
    {f : 𝔼 → CliffordC m} (hf : MemLp f p) {F : 𝔼 × ℝ → CliffordC m}
    (hF : ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = ∫ y, halfSpacePoisson m q.2 (q.1 - y) • f y) :
    hardyNormHS m p F = eLpNorm f p volume ∧
      Tendsto (fun z => eLpNorm (fun x => F (x, z) - f x) p volume) (𝓝[>] 0) (𝓝 0) := by
  constructor
  · rw [← iSup_eLpNorm_poisson_eq hp hpt hf]
    refine iSup_congr fun z => iSup_congr fun hz => ?_
    congr 1
    funext x
    exact hF (x, z) hz
  · refine (tendsto_eLpNorm_poisson_sub hp hpt hf).congr'
      (eventually_nhdsWithin_of_forall fun z hz => ?_)
    congr 1
    funext x
    rw [hF (x, z) hz]

/-- **`‖C[g]‖_{Hᵖ} = ‖g‖_p`, and `C[g](·, x₀) → g` in `Lᵖ`** for `g ∈ H²(ℝᵐ) ∩ Lᵖ(ℝᵐ)`,
`1 ≤ p < ∞`: `C[g] = P[g]` on `H²(ℝᵐ)`. -/
theorem hardyNormHS_cauchyTransformL2_eq {g : L2} (hg : g ∈ euclideanHardyL2 m) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hpt : p ≠ ∞) (hgp : MemLp g p) :
    hardyNormHS m p (cauchyTransformL2 m g) = eLpNorm g p volume ∧
      Tendsto (fun z => eLpNorm (fun x => cauchyTransformL2 m g (x, z) -
        (g : 𝔼 → CliffordC m) x) p volume) (𝓝[>] 0) (𝓝 0) :=
  hardyNormHS_eq_and_tendsto_of_poisson hp hpt hgp fun _ hq =>
    cauchyTransformL2_eq_poissonL2_of_mem hg hq

/-- **The semigroup property of `H²(ℝ₊^{m+1})`**: `F(·, x₀ + s) = P_s ∗ F(·, x₀)` for
`F ∈ H²(ℝ₊^{m+1})`, `x₀, s > 0`, `m ≥ 1`, from the Paley–Wiener form
`F = 𝓕⁻(e^{−2π|ξ|x₀}𝓕g)` (`ClassicalAnalysis.halfSpaceExt_add_eq_integral_poisson`). -/
theorem IsHardyUpperHS.eq_integral_poisson_add (hm : 0 < m) {F : 𝔼 × ℝ → CliffordC m}
    (hF : IsHardyUpperHS F) {z s : ℝ} (hz : 0 < z) (hs : 0 < s) (x : 𝔼) :
    F (x, z + s) = ∫ y, halfSpacePoisson m s (x - y) • F (y, z) := by
  obtain ⟨g, -, hFg⟩ := (isHardyUpperHS_iff_paleyWiener hm).1 hF
  rw [hFg (x, z + s) (add_pos hz hs), halfSpaceExt_add_eq_integral_poisson (Lp.memLp _) hz hs x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [hFg (y, z) hz]

end CliffordAnalysis
