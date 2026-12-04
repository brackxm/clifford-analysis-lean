/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.RegularAtInfinity
public import CliffordAnalysis.Harmonic.MonogenicSpace

/-!
# Regularity at infinity through asymptotic extensions

The definition of regularity at infinity with respect to `E` [BDS82, 17.2, p. 144], at the level
of functions, in the model `ℝ^{n+1}` with `Cl_{0,n+1}`: for `K` compact and `f` on `ℝ^{n+1} ∖ K`,
an *asymptotic extension* of `f` is a `C¹` function `g` on `ℝ^{n+1}` agreeing with `f` outside a
compact set `H ⊇ K` (`IsAsymptoticExtension`), and `f` is *regular at infinity with respect to
`E`* when every asymptotic extension satisfies `E ⋆ D g = g`, that is
`g(x) = ∫ E(x − t) D g(t) dt` for every `x` (`IsRegularAtInfinity`). For `f` monogenic off `K`
this is vanishing at infinity, the reading of `Harmonic/CauchyTransform.lean` and
`Harmonic/RegularAtInfinity.lean`, which this module justifies.

## Main results

* `isRegularAtInfinity_of_tendsto` — a `C¹` function monogenic off `K` and vanishing at infinity
  is regular at infinity [BDS82, 17.17, p. 149], from the representation formula
  `cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto`.
* `tendsto_cocompact_of_isRegularAtInfinity` — **a function regular at infinity vanishes at
  infinity** [BDS82, 17.16, p. 149], `n + 1 ≥ 2`: off a compact set `f = E ⋆ D g` with `D g`
  continuous of compact support, whose Cauchy transform vanishes at infinity.
* `isRegularAtInfinity_iff_tendsto`, `isRegularAtInfinity_iff_exists` — the two together; and
  "any asymptotic extension" in [BDS82, 17.2 (ii), p. 144] may be weakened to "some", an
  asymptotic extension existing (`exists_isAsymptoticExtension`, a cutoff `(1 − φ) f`).
* `IsRegularAtInfinity.of_eqOn_compl` — [BDS82, 17.5 (iii), p. 145]: regularity at infinity only
  depends on `f` off a compact set.
* `isRegularAtInfinity_fundamentalSolution` — **`E` is regular at infinity with respect to `E`**
  [BDS82, 17.5 (ii), p. 145], `n + 1 ≥ 2`.
* `isRegularAtInfinity_integral_fundamentalSolution_mul` — the Cauchy transform `E ⋆ Ψ` of an
  integrable density of compact support is regular at infinity off the support of `Ψ`
  [BDS82, 17.5 (i), (iv), p. 145] (with [BDS82, 17.10, p. 147]).
* `isRegularAtInfinity_of_tendstoLocallyUniformlyOn` — a limit, uniform on the compact subsets of
  `ℝ^{n+1} ∖ K`, of functions regular at infinity is regular at infinity, the function form of
  [BDS82, 17.6, p. 145], through [BDS82, 17.8, p. 146].
* `cliffordCoordinates_eq_neg_ballFluxMul_of_isRegularAtInfinity` — **Cauchy's integral formula
  outside a compact set** [BDS82, 17.15, p. 149] for a sphere around `K`:
  `f(x) = −∫_{|t − c| = R} E(t − x) dσ_t f(t)` for `|x − c| > R`.

## Deviations from the source

The source's asymptotic extensions are left `A`-distributions `T` coinciding with `f` off a
compact `K* ⊇ K`, and regularity is the distributional identity `E ⋆ D T = T`; here `T` is a
function of class `C¹` and the identity is pointwise. The source's spaces `M̃(Ω)`, the topology of
`D'_b` in 17.6 and the Fréchet structure are not formalized: 17.6 is stated for locally uniform
convergence off `K`, of `C²` functions, as in `Harmonic/RegularAtInfinity.lean`. 17.5 (i) and (iv)
are stated for the convolution `E ⋆ Ψ` of an integrable density of compact support (the "in
particular" of (iv)), not for distributions. The surface `∂K_η` of 17.13 and 17.15, the boundary
of a closed `η`-neighbourhood of `K`, carries no surface measure here; 17.15 is stated for a sphere
`|t − c| = R` enclosing `K` (for `K` a closed ball of radius `r`, its `η`-neighbourhood is the
closed ball of radius `r + η`), and 17.13 on spheres and boxes is the Cauchy integral formula
[BDS82, 9.6, p. 54] (`ballFluxMul_fundamentalSolution_sub`, `boxFluxMul_fundamentalSolution_sub`).
The source derives 17.16 from 17.15; here it comes from the representation `f = E ⋆ D g` off a
compact set [BDS82, 17.14, p. 149] and the decay of the Cauchy transform of `D g` [BDS82, 17.10,
p. 147], and 17.15 is then derived from it. Left monogenic functions only; the right case is the
mirror image.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **An asymptotic extension** [BDS82, 17.2 (i), p. 144], at the level of functions: `g` of class
`C¹` on `ℝ^{n+1}` agreeing with `f` outside a compact set `H ⊇ K`. -/
def IsAsymptoticExtension (K : Set (EuclideanPoint (n + 1)))
    (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) : Prop :=
  CliffordContDiffOn 1 g univ ∧ ∃ H, IsCompact H ∧ K ⊆ H ∧ ∀ y, y ∉ H → g y = f y

/-- **Regularity at infinity with respect to `E`** [BDS82, 17.2 (ii), p. 144], at the level of
functions: every asymptotic extension `g` of `f` satisfies `E ⋆ D g = g`, that is
`g(x) = ∫ E(x − t) D g(t) dt` for every `x`. -/
def IsRegularAtInfinity (K : Set (EuclideanPoint (n + 1)))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) : Prop :=
  ∀ g, IsAsymptoticExtension K f g → ∀ x, cliffordCoordinates g x =
    ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * smoothDirac g y) y

/-- The Dirac derivative of an asymptotic extension of a function monogenic off `K` vanishes off
the compact set outside which the extension agrees with `f`. -/
theorem smoothDirac_eq_zero_of_notMem {K H : Set (EuclideanPoint (n + 1))} (hH : IsCompact H)
    (hKH : K ⊆ H) {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hD : EqOn (smoothDirac f) 0 Kᶜ) (hgf : ∀ y, y ∉ H → g y = f y) {y : EuclideanPoint (n + 1)}
    (hy : y ∉ H) : smoothDirac g y = 0 := by
  rw [smoothDirac_congr_of_eventuallyEq (g := f)
    (eventuallyEq_of_mem (hH.isClosed.isOpen_compl.mem_nhds hy) fun z hz => hgf z hz)]
  exact hD fun hyK => hy (hKH hyK)

/-- An asymptotic extension of `f` has the limit of `f` at infinity. -/
theorem tendsto_cocompact_iff_of_isAsymptoticExtension {K : Set (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : IsAsymptoticExtension K f g) {a : EuclideanCliffordCoordinates (n + 1)} :
    Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 a) ↔
      Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 a) := by
  obtain ⟨-, H, hH, -, hgf⟩ := hg
  refine tendsto_congr' ?_
  filter_upwards [hH.compl_mem_cocompact] with y hy
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, hgf y hy]

/-- **An asymptotic extension exists** for `f` of class `C¹` off a compact `K`: `(1 − φ) f`, for
`φ` smooth of compact support with `φ = 1` near `K`. -/
theorem exists_isAsymptoticExtension {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Kᶜ) : ∃ g, IsAsymptoticExtension K f g := by
  obtain ⟨δ, hδ, -, φ, hφ, hφc, -, -, hφ1⟩ := exists_contDiff_cutoff hK isOpen_univ (subset_univ K)
  have hKt : K ⊆ thickening δ K := self_subset_thickening hδ K
  have hψ : ContDiff ℝ ∞ (fun y => 1 - φ y) := contDiff_const.sub hφ
  have hψK : tsupport (fun y => 1 - φ y) ⊆ Kᶜ := by
    have hsupp : Function.support (fun y => 1 - φ y) ⊆ (thickening δ K)ᶜ :=
      fun y hy hyt => Function.mem_support.1 hy (by simp [hφ1 y hyt])
    exact Set.Subset.trans (closure_minimal hsupp isOpen_thickening.isClosed_compl)
      (compl_subset_compl.2 hKt)
  refine ⟨fun y => (1 - φ y) • f y,
    (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hψ hK.isClosed.isOpen_compl
      hψK hf).contDiffOn, tsupport φ, hφc, fun y hy => subset_tsupport φ ?_, fun y hy => ?_⟩
  · rw [Function.mem_support, hφ1 y (hKt hy)]; exact one_ne_zero
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **A function monogenic off `K` and vanishing at infinity is regular at infinity with respect to
`E`** [BDS82, 17.17, p. 149]: each asymptotic extension `g` is `C¹`, monogenic off a compact set and
vanishing at infinity, so `g = E ⋆ D g`
(`cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto`). -/
theorem isRegularAtInfinity_of_tendsto {K : Set (EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hD : EqOn (smoothDirac f) 0 Kᶜ) (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    IsRegularAtInfinity K f := fun g hg x => by
  obtain ⟨hgc, H, hH, hKH, hgf⟩ := hg
  exact cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_tendsto hH hgc
    (fun y hy => smoothDirac_eq_zero_of_notMem hH hKH hD hgf hy)
    ((tendsto_cocompact_iff_of_isAsymptoticExtension ⟨hgc, H, hH, hKH, hgf⟩).2 hlim) x

/-- **One asymptotic extension with `E ⋆ D g = g` forces `f → 0`** [BDS82, 17.16, p. 149],
`n + 1 ≥ 2`: `D g` is continuous with compact support, so its Cauchy transform vanishes at infinity
(`tendsto_integral_fundamentalSolution_mul_cocompact`), and `g = f` off a compact set. -/
theorem tendsto_cocompact_of_isAsymptoticExtension (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hD : EqOn (smoothDirac f) 0 Kᶜ) (hg : IsAsymptoticExtension K f g)
    (hrep : ∀ x, cliffordCoordinates g x =
      ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * smoothDirac g y) y) :
    Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) := by
  refine (tendsto_cocompact_iff_of_isAsymptoticExtension hg).1 ?_
  obtain ⟨hgc, H, hH, hKH, hgf⟩ := hg
  have hDg : ∀ y, y ∉ H → smoothDirac g y = 0 := fun y hy =>
    smoothDirac_eq_zero_of_notMem hH hKH hD hgf hy
  have hcont : Continuous (cliffordCoordinates (smoothDirac g)) :=
    continuousOn_univ.1 (continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hgc)
  have hcs : HasCompactSupport (cliffordCoordinates (smoothDirac g)) :=
    HasCompactSupport.intro hH fun y hy => by rw [cliffordCoordinates_apply, hDg y hy, map_zero]
  have hbdd : Bornology.IsBounded (Function.support (smoothDirac g)) :=
    hH.isBounded.subset fun y hy => by
      by_contra hyH
      exact hy (hDg y hyH)
  rw [funext hrep]
  exact tendsto_integral_fundamentalSolution_mul_cocompact hn
    (hcont.integrable_of_hasCompactSupport hcs) hbdd

/-- **A function regular at infinity with respect to `E` vanishes at infinity** [BDS82, 17.16,
p. 149], `n + 1 ≥ 2`, for `f` of class `C¹` and monogenic off `K` compact: through any asymptotic
extension (`exists_isAsymptoticExtension`, `tendsto_cocompact_of_isAsymptoticExtension`). -/
theorem tendsto_cocompact_of_isRegularAtInfinity (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ)
    (hreg : IsRegularAtInfinity K f) : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) := by
  obtain ⟨g, hg⟩ := exists_isAsymptoticExtension hK hf
  exact tendsto_cocompact_of_isAsymptoticExtension hn hD hg (hreg g hg)

/-- **Regular at infinity with respect to `E` is vanishing at infinity** [BDS82, 17.16–17.17,
p. 149], `n + 1 ≥ 2`, for `f` of class `C¹` and monogenic off `K` compact. -/
theorem isRegularAtInfinity_iff_tendsto (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ) :
    IsRegularAtInfinity K f ↔ Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) :=
  ⟨tendsto_cocompact_of_isRegularAtInfinity hn hK hf hD, isRegularAtInfinity_of_tendsto hD⟩

/-- **"Any asymptotic extension" in [BDS82, 17.2 (ii), p. 144] may be read "some"**, `n + 1 ≥ 2`,
for `f` of class `C¹` and monogenic off `K` compact: one asymptotic extension with `E ⋆ D g = g`
makes `f` vanish at infinity, hence regular at infinity. -/
theorem isRegularAtInfinity_iff_exists (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ) :
    IsRegularAtInfinity K f ↔ ∃ g, IsAsymptoticExtension K f g ∧ ∀ x,
      cliffordCoordinates g x = ∫ y,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * smoothDirac g y) y := by
  refine ⟨fun hreg => ?_, fun ⟨g, hg, hrep⟩ => isRegularAtInfinity_of_tendsto hD
    (tendsto_cocompact_of_isAsymptoticExtension hn hD hg hrep)⟩
  obtain ⟨g, hg⟩ := exists_isAsymptoticExtension hK hf
  exact ⟨g, hg, hreg g hg⟩

/-- **Regularity at infinity only depends on `f` off a compact set** [BDS82, 17.5 (iii), p. 145]:
if `f₁ = f₂` outside a compact `L` and `f₁` is regular at infinity, so is `f₂` — the asymptotic
extensions of `f₂` are those of `f₁`. -/
theorem IsRegularAtInfinity.of_eqOn_compl {K L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L)
    {f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (h : EqOn f₁ f₂ Lᶜ)
    (hreg : IsRegularAtInfinity K f₁) : IsRegularAtInfinity K f₂ := fun g hg => by
  obtain ⟨hgc, H, hH, hKH, hgf⟩ := hg
  refine hreg g ⟨hgc, H ∪ L, hH.union hL, hKH.trans subset_union_left, fun y hy => ?_⟩
  rw [mem_union, not_or] at hy
  rw [hgf y hy.1, h hy.2]

/-- **`E` is regular at infinity with respect to `E`** [BDS82, 17.5 (ii), p. 145], `n + 1 ≥ 2`:
`E` is monogenic off the origin and vanishes at infinity. -/
theorem isRegularAtInfinity_fundamentalSolution (hn : 2 ≤ n + 1) :
    IsRegularAtInfinity {0} (fundamentalSolution (n + 1)) := by
  refine isRegularAtInfinity_of_tendsto (fun x hx => ?_)
    (tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn)
  have hx0 : x ≠ 0 := hx
  have hE : fundamentalSolution (n + 1) =
      fun y => (-((sphereMeasure (n + 1)).real univ)⁻¹) • cauchyKernel (n + 1) y := rfl
  rw [hE, smoothDirac_const_smul_apply
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hx0)).differentiableAt (by simp)),
    smoothDirac_cauchyKernel hx0, smul_zero, Pi.zero_apply]

/-- **The Cauchy transform of a density of compact support is regular at infinity**
[BDS82, 17.5 (i), (iv), p. 145; 17.10, p. 147], `n + 1 ≥ 2`: for `Ψ` integrable with compact
support, `E ⋆ Ψ` is regular at infinity with respect to `E` off the support of `Ψ`. -/
theorem isRegularAtInfinity_integral_fundamentalSolution_mul (hn : 2 ≤ n + 1)
    {Ψ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hΨ : Integrable (cliffordCoordinates Ψ)) (hs : HasCompactSupport Ψ) :
    IsRegularAtInfinity (tsupport Ψ) (fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (x - y) * Ψ y) y)) := by
  obtain ⟨hmono, hlim⟩ := smoothMonogenicOnNhd_integral_fundamentalSolution_mul_of_hasCompactSupport
    hn hΨ hs
  refine isRegularAtInfinity_of_tendsto
    ((smoothMonogenicOnNhd_iff_of_isOpen (isClosed_tsupport Ψ).isOpen_compl).1 hmono).2 ?_
  refine hlim.congr fun x => ?_
  rw [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]

/-- **A locally uniform limit of functions regular at infinity is regular at infinity**, the
function form of [BDS82, 17.6, p. 145], `n + 1 ≥ 2`: for `F_j` of class `C²` and monogenic off `K`
compact, each regular at infinity, converging to `f` uniformly on the compact subsets of
`ℝ^{n+1} ∖ K`, with `f` of class `C¹` and monogenic off `K`, `f` is regular at infinity — the
`F_j` vanish at infinity, hence so does `f` [BDS82, 17.8, p. 146]
(`tendsto_cocompact_of_tendstoLocallyUniformlyOn`). -/
theorem isRegularAtInfinity_of_tendstoLocallyUniformlyOn (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : ∀ j, CliffordContDiffOn 2 (F j) Kᶜ) (hFD : ∀ j, EqOn (smoothDirac (F j)) 0 Kᶜ)
    (hreg : ∀ j, IsRegularAtInfinity K (F j))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hD : EqOn (smoothDirac f) 0 Kᶜ)
    (hconv : TendstoLocallyUniformlyOn (fun j => cliffordCoordinates (F j))
      (cliffordCoordinates f) atTop Kᶜ) :
    IsRegularAtInfinity K f :=
  isRegularAtInfinity_of_tendsto hD (tendsto_cocompact_of_tendstoLocallyUniformlyOn hn hK hF hFD
    (fun j => tendsto_cocompact_of_isRegularAtInfinity hn hK
      ((hF j).of_le (by norm_num)) (hFD j) (hreg j)) hconv)

/-- **Cauchy's integral formula outside a compact set** [BDS82, 17.15, p. 149], on a sphere around
`K`, `n + 1 ≥ 2`: for `f` of class `C¹`, monogenic off `K` compact and regular at infinity with
respect to `E`, `K` inside the ball `|t − c| < R`, `f(x) = −∫_{|t − c| = R} E(t − x) dσ_t f(t)`
for `|x − c| > R` — the Cauchy integral formula outside a ball [BDS82, 9.8, p. 55]
(`cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`) with limit `0` at infinity. -/
theorem cliffordCoordinates_eq_neg_ballFluxMul_of_isRegularAtInfinity (hn : 2 ≤ n + 1)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ)
    (hreg : IsRegularAtInfinity K f) {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hKR : ∀ y ∈ K, euclideanNorm (y - c) < R) (hxR : R < euclideanNorm (x - c)) :
    cliffordCoordinates f x =
      -ballFluxMul c R (fun t => fundamentalSolution (n + 1) (t - x)) f := by
  have hlim := tendsto_cocompact_of_isRegularAtInfinity hn hK hf hD hreg
  rw [← map_zero (euclideanCliffordCoordinateEquiv (n + 1))] at hlim
  rw [cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto hR hxR hK.isClosed.isOpen_compl
    (fun y hy hyK => (not_le.2 (hKR y hyK)) hy) hf hD hlim, map_zero, zero_sub]

end CliffordAnalysis
