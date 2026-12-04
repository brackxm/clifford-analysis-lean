/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.AnalyticFunctionals
public import CliffordAnalysis.Harmonic.SphericalTransformIntegral

/-!
# The bidual of the monogenic functions: `f ↦ (u ↦ ∫ u D(φ f))`, pairing level

The elementary part of the source's identification of `M_(r)(Ω; A)` with the dual of the
indicatrices of Fantappiè [BDS82, 23, pp. 181–184], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`.
A function `f` monogenic in `Ω` defines the functional `𝕋_f : u ↦ T_u f = ∫ u D(φ f)` on the
indicatrices `u` [BDS82, 23.1, p. 181], and `I(f) = 𝕋_f` [BDS82, 23.1, p. 182]; here `I(f)` is
read through the pairing `fantappiePairing u φ f` of `AnalyticFunctional/AnalyticFunctionals.lean`.

## Main results

* `fantappiePairing_add_right`, `fantappiePairing_mul_right` — **`I` is right `A`-linear**
  [BDS82, 23.2, p. 182]: `T_u (f₁ + f₂) = T_u f₁ + T_u f₂` and `T_u (f c) = (T_u f) c`.
* `norm_fantappiePairing_le` — **the bound of 23.1** [BDS82, 23.1, p. 181]: for fixed `φ` and
  `f` there is `C ≥ 0` with `|T_u f| ≤ C sup_{supp φ ∖ ω_φ} |u|` for every `u`, `ω_φ` an open
  set where `φ = 1`.
* `tendsto_fantappiePairing_of_tendstoUniformlyOn` — **passage to the limit in `𝕋_f`**: if
  `u_s → u` uniformly on `supp φ ∖ ω_φ`, then `T_{u_s} f → T_u f`, the step
  "`⟨𝕋_f − 𝕋, h_s⟩ = 0` for all `s`, so that also `⟨𝕋_f − 𝕋, [u]_k⟩ = 0`" of
  [BDS82, 23.2, p. 183] on the side of `𝕋_f`.
* `eqOn_of_forall_fantappiePairing_fundamentalSolution_eq`, `eqOn_of_forall_fantappiePairing_eq`,
  `eqOn_zero_of_forall_fantappiePairing_eq_zero` — **`I` is injective** [BDS82, 23.2, p. 182]:
  if `∫ E(a − x) D(φ f)(x) dx = 0` for all `a ∈ Ω` and all `φ`, then `f = 0` in `Ω`; in
  particular `f₁ = f₂` in `Ω` as soon as `T_u f₁ = T_u f₂` for every indicatrix `u`.

Not formalized: the spaces `M̃_(1)(ℝ^{m+1} ∖ Ω; A)_ind` and their duals, the decomposition
`[F] = ∑ [F_k]_k` and the bound by `inf ∑ C_k p̃_k([F_k]_k)` (23.1), and the topological statement
23.3; the surjectivity of `I` for functionals on functions, and the estimates behind 23.3, are
`AnalyticFunctional/AnalyticFunctionalsSurjective.lean`.

Deviations: the injectivity is proved from the representation formula
`f(a) = ∫ E(a − t) D(φ f)(t) dt` [BDS82, 17.12, p. 148] (`AnalyticFunctionals.lean`), not by Green's
identity on a neighbourhood `K_η` and Cauchy's integral formula as in the source; it uses only the
indicatrices `E(a − ·)`, right monogenic off `{a}` (the source's `K_j` with `a ∈ K_j`), and asks `f`
only of class `C¹` in `Ω`. As in `AnalyticFunctionals.lean`, the indicatrices are `C¹` and right
monogenic off a compact `K`, with no regularity at infinity. The bound of 23.1 is stated with the
sup norm of the coordinates for the equivalent `|·|₀` of the source, with an explicit constant
`C = ‖B‖ ∫ |D(φ f)|`, `B` the Clifford product in coordinates; the source's constant `C_k` is not
specified.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The coordinates of `D(φ f)` are continuous and of compact support, for `φ` smooth of compact
support in `Ω` open and `f` of class `C¹` in `Ω`. -/
theorem continuous_hasCompactSupport_smoothDirac_smul {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω) {φ : EuclideanPoint (n + 1) → ℝ} (hφs : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    Continuous (cliffordCoordinates (smoothDirac fun z => φ z • f z)) ∧
      HasCompactSupport (cliffordCoordinates (smoothDirac fun z => φ z • f z)) := by
  have hF : CliffordContDiffOn 1 (fun z => φ z • f z) univ :=
    (contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf).contDiffOn
  refine ⟨continuousOn_univ.1 (continuousOn_cliffordCoordinates_smoothDirac isOpen_univ hF), ?_⟩
  refine hφc.mono' fun t ht => ?_
  by_contra h
  exact ht (by rw [cliffordCoordinates_apply, smoothDirac_smul_eq_zero_of_notMem_tsupport h,
    map_zero])

/-- **`T_u (f₁ + f₂) = T_u f₁ + T_u f₂`** [BDS82, 23.2, p. 182]: the additive half of "`I` is
right `A`-linear", for `u` continuous off `K`, `φ ∈ Φ(K)` and `f₁, f₂` monogenic of class `C¹`
in `Ω`. -/
theorem fantappiePairing_add_right {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) (hf₁ : CliffordContDiffOn 1 f₁ Ω)
    (hDf₁ : ∀ t ∈ Ω, smoothDirac f₁ t = 0) (hf₂ : CliffordContDiffOn 1 f₂ Ω)
    (hDf₂ : ∀ t ∈ Ω, smoothDirac f₂ t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) :
    fantappiePairing u φ (fun y => f₁ y + f₂ y) =
      fantappiePairing u φ f₁ + fantappiePairing u φ f₂ := by
  rw [fantappiePairing, fantappiePairing, fantappiePairing,
    ← integral_add (integrable_fantappiePairing hK hΩ hu hf₁ hDf₁ hφ)
      (integrable_fantappiePairing hK hΩ hu hf₂ hDf₂ hφ)]
  obtain ⟨hφs, -, hφΩ, -⟩ := hφ
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  have h₁ := contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf₁
  have h₂ := contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf₂
  rw [show (fun z => φ z • (f₁ z + f₂ z)) = fun z => φ z • f₁ z + φ z • f₂ z by
      funext z; rw [smul_add],
    smoothDirac_add_apply (h₁.differentiable one_ne_zero t) (h₂.differentiable one_ne_zero t),
    mul_add, map_add]

/-- **`T_u (f c) = (T_u f) c`** [BDS82, 23.2, p. 182]: the pairing is right `Cl_{0,n+1}`-linear
in `f` — "`I` is right `A`-linear" — in coordinates, for `u` continuous off `K`, `φ ∈ Φ(K)`,
`f` monogenic of class `C¹` in `Ω` and `c` constant. -/
theorem fantappiePairing_mul_right {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ) (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : EuclideanPoint (n + 1) → ℝ}
    (hφ : φ ∈ fantappieCutoffs K Ω) (c : EuclideanCliffordAlgebra (n + 1)) :
    fantappiePairing u φ (fun y => f y * c) =
      cliffordMulCoord (n + 1) (fantappiePairing u φ f)
        (euclideanCliffordCoordinateEquiv (n + 1) c) := by
  have hI := integrable_fantappiePairing hK hΩ hu hf hDf hφ
  have hL := ((cliffordMulCoord (n + 1)).flip
    (euclideanCliffordCoordinateEquiv (n + 1) c)).integral_comp_comm hI
  simp only [ContinuousLinearMap.flip_apply] at hL
  rw [fantappiePairing, fantappiePairing, ← hL]
  obtain ⟨hφs, -, hφΩ, -⟩ := hφ
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  have h := contDiff_cliffordCoordinates_smul_of_tsupport_subset (m := 1) hφs hΩ hφΩ hf
  rw [show (fun z => φ z • (f z * c)) = fun z => φ z • f z * c by
      funext z; rw [smul_mul_assoc],
    smoothDirac_mul_const_apply (h.differentiable one_ne_zero t), cliffordMulCoord_apply,
    mul_assoc]

/-- **The bound of 23.1** [BDS82, 23.1, p. 181]: for `φ` smooth of compact support in `Ω` and
`f` monogenic of class `C¹` in `Ω` there is `C ≥ 0` such that, for every open `V` on which
`φ = 1` (the source's `ω_φ`) and every `u` with `|u| ≤ M` on `supp φ ∖ V`,
`|∫ u D(φ f)| ≤ C M`; here `C = ‖B‖ ∫ |D(φ f)|`, `B` the product in coordinates. -/
theorem norm_fantappiePairing_le {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφs : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφΩ : tsupport φ ⊆ Ω) :
    ∃ C, 0 ≤ C ∧ ∀ V : Set (EuclideanPoint (n + 1)), IsOpen V → (∀ y ∈ V, φ y = 1) →
      ∀ (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (M : ℝ), 0 ≤ M →
        (∀ t ∈ tsupport φ, t ∉ V → ‖cliffordCoordinates u t‖ ≤ M) →
          ‖fantappiePairing u φ f‖ ≤ C * M := by
  obtain ⟨hDc, hDcs⟩ := continuous_hasCompactSupport_smoothDirac_smul hΩ hf hφs hφc hφΩ
  set g := cliffordCoordinates (smoothDirac fun z => φ z • f z) with hg
  have hgi : Integrable fun t => ‖g t‖ := (hDc.integrable_of_hasCompactSupport hDcs).norm
  refine ⟨‖cliffordMulCoord (n + 1)‖ * ∫ t, ‖g t‖, by positivity,
    fun V hV hφV u M hM hu => ?_⟩
  rw [fantappiePairing, mul_right_comm, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hgi.const_mul _)) (Eventually.of_forall fun t => ?_)
  rw [cliffordCoordinates_mul_eq]
  change ‖cliffordMulCoord (n + 1) (cliffordCoordinates u t) (g t)‖ ≤ _
  have hB := ((cliffordMulCoord (n + 1)).le_opNorm₂ (cliffordCoordinates u t) (g t))
  by_cases htV : t ∈ V
  · have h0 : g t = 0 := by
      rw [hg, cliffordCoordinates_apply, smoothDirac_smul_eq_of_eqOn_one hV hφV htV,
        hDf t (mem_of_tsupport_subset_of_eq_one hφΩ (hφV t htV)), map_zero]
    rw [h0, map_zero, norm_zero, mul_zero]
  · by_cases hts : t ∈ tsupport φ
    · calc _ ≤ _ := hB
        _ ≤ ‖cliffordMulCoord (n + 1)‖ * M * ‖g t‖ := by
          gcongr
          exact hu t hts htV
    · have h0 : g t = 0 := by
        rw [hg, cliffordCoordinates_apply, smoothDirac_smul_eq_zero_of_notMem_tsupport hts,
          map_zero]
      rw [h0, map_zero, norm_zero, mul_zero]

/-- **Passage to the limit in `𝕋_f`** [BDS82, 23.2, p. 183]: for `K` compact, `φ ∈ Φ(K)` equal
to `1` on the open `V`, `f` monogenic of class `C¹` in `Ω`, and `u_s, u` continuous off `K` with
`u_s → u` uniformly on `supp φ ∖ V`, `∫ u_s D(φ f) → ∫ u D(φ f)` — by 23.1, the step from
`⟨𝕋_f, h_s⟩` to `⟨𝕋_f, [u]_k⟩` in the proof that `𝕋 = 𝕋_f`. -/
theorem tendsto_fantappiePairing_of_tendstoUniformlyOn {ι : Type*} {l : Filter ι}
    {K Ω V : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hV : IsOpen V)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    {φ : EuclideanPoint (n + 1) → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (hφV : ∀ y ∈ V, φ y = 1)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {us : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (cliffordCoordinates u) Kᶜ)
    (hus : ∀ s, ContinuousOn (cliffordCoordinates (us s)) Kᶜ)
    (hlim : TendstoUniformlyOn (fun s => cliffordCoordinates (us s)) (cliffordCoordinates u) l
      (tsupport φ \ V)) :
    Tendsto (fun s => fantappiePairing (us s) φ f) l (𝓝 (fantappiePairing u φ f)) := by
  obtain ⟨C, hC, hCb⟩ := norm_fantappiePairing_le hΩ hf hDf hφ.1 hφ.2.1 hφ.2.2.1
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hε' : 0 < ε / (C + 1) := by positivity
  filter_upwards [hlim _ (dist_mem_uniformity hε')] with s hs
  rw [dist_eq_norm, ← fantappiePairing_sub hK hΩ (hus s) hu hf hDf hφ]
  refine (hCb V hV hφV _ (ε / (C + 1)) hε'.le fun t ht htV => ?_).trans_lt ?_
  · have h := (hs t ⟨ht, htV⟩).le
    rw [dist_eq_norm', cliffordCoordinates_apply, cliffordCoordinates_apply] at h
    rw [cliffordCoordinates_apply, map_sub]
    exact h
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

/-- `T_u 0 = 0`. -/
theorem fantappiePairing_zero_right (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (φ : EuclideanPoint (n + 1) → ℝ) : fantappiePairing u φ (fun _ => 0) = 0 := by
  rw [fantappiePairing]
  refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
  rw [cliffordCoordinates_apply,
    smoothDirac_eq_zero_of_eventuallyEq_zero (Eventually.of_forall fun z => smul_zero (φ z)),
    mul_zero, map_zero]

/-- `E(a − ·)` is an indicatrix off `{a}`: of class `C¹` there. -/
theorem cliffordContDiffOn_fundamentalSolution_sub (a : EuclideanPoint (n + 1)) :
    CliffordContDiffOn 1 (fun t => fundamentalSolution (n + 1) (a - t)) {a}ᶜ := fun _ hx =>
  ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_fundamentalSolution_sub hx)).of_le
    (by exact_mod_cast le_top)).contDiffWithinAt

/-- **`I` is injective, through the indicatrices `E(a − ·)`** [BDS82, 23.2, p. 182]: for `f₁, f₂`
of class `C¹` in `Ω` open, if `∫ E(a − x) D(φ f₁)(x) dx = ∫ E(a − x) D(φ f₂)(x) dx` for every
`a ∈ Ω` and every `φ ∈ Φ({a})`, then `f₁ = f₂` in `Ω`: both sides are `f₁(a)` and `f₂(a)` by
the representation formula [BDS82, 17.12, p. 148]. -/
theorem eqOn_of_forall_fantappiePairing_fundamentalSolution_eq {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf₁ : CliffordContDiffOn 1 f₁ Ω) (hf₂ : CliffordContDiffOn 1 f₂ Ω)
    (h : ∀ a ∈ Ω, ∀ φ ∈ fantappieCutoffs {a} Ω,
      fantappiePairing (fun t => fundamentalSolution (n + 1) (a - t)) φ f₁ =
        fantappiePairing (fun t => fundamentalSolution (n + 1) (a - t)) φ f₂) :
    EqOn f₁ f₂ Ω := by
  intro a ha
  obtain ⟨δ, hδ, -, φ, hφs, hφc, hφΩ, -, hφ1⟩ :=
    exists_contDiff_cutoff isCompact_singleton hΩ (singleton_subset_iff.2 ha)
  have hφ : φ ∈ fantappieCutoffs {a} Ω :=
    ⟨hφs, hφc, hφΩ, thickening δ {a}, isOpen_thickening, self_subset_thickening hδ _, hφ1⟩
  have e₁ := cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ hf₁ hφ rfl
  have e₂ := cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ hf₂ hφ rfl
  rw [cliffordCoordinates_apply] at e₁ e₂
  exact (euclideanCliffordCoordinateEquiv (n + 1)).injective
    (e₁.trans ((h a ha φ hφ).trans e₂.symm))

/-- **`I` is injective** [BDS82, 23.2, p. 182]: for `f₁, f₂` of class `C¹` in `Ω` open, if
`T_u f₁ = T_u f₂` for every compact `K ⊆ Ω`, every `φ ∈ Φ(K)` and every `u` of class `C¹` and
right monogenic off `K`, then `f₁ = f₂` in `Ω`. -/
theorem eqOn_of_forall_fantappiePairing_eq {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf₁ : CliffordContDiffOn 1 f₁ Ω) (hf₂ : CliffordContDiffOn 1 f₂ Ω)
    (h : ∀ K ⊆ Ω, IsCompact K → ∀ φ ∈ fantappieCutoffs K Ω,
      ∀ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 1 u Kᶜ → (∀ t ∉ K, smoothRightDirac u t = 0) →
          fantappiePairing u φ f₁ = fantappiePairing u φ f₂) :
    EqOn f₁ f₂ Ω :=
  eqOn_of_forall_fantappiePairing_fundamentalSolution_eq hΩ hf₁ hf₂ fun a ha φ hφ =>
    h {a} (singleton_subset_iff.2 ha) isCompact_singleton φ hφ _
      (cliffordContDiffOn_fundamentalSolution_sub a)
      fun _ ht => smoothRightDirac_fundamentalSolution_sub ht

/-- **`I(f) = 0` implies `f = 0`** [BDS82, 23.2, p. 182], the source's form of the injectivity:
for `f` of class `C¹` in `Ω` open, if `T_u f = 0` for every compact `K ⊆ Ω`, every `φ ∈ Φ(K)`
and every `u` of class `C¹` and right monogenic off `K`, then `f = 0` in `Ω`. -/
theorem eqOn_zero_of_forall_fantappiePairing_eq_zero {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f Ω)
    (h : ∀ K ⊆ Ω, IsCompact K → ∀ φ ∈ fantappieCutoffs K Ω,
      ∀ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        CliffordContDiffOn 1 u Kᶜ → (∀ t ∉ K, smoothRightDirac u t = 0) →
          fantappiePairing u φ f = 0) :
    EqOn f (fun _ => 0) Ω :=
  eqOn_of_forall_fantappiePairing_eq hΩ hf contDiffOn_const fun K hKΩ hK φ hφ u hu huD => by
    rw [h K hKΩ hK φ hφ u hu huD, fantappiePairing_zero_right]

end CliffordAnalysis
