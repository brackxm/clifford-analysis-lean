/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceBoundaryValues
public import CliffordAnalysis.Hardy.HypersurfaceSzego
public import CliffordAnalysis.Smooth.NormalConjugatedDirac
public import CliffordAnalysis.FunctionTheory.RadialConjugate

/-!
# Extension of the unit normal off a smooth closed hypersurface

[BDeS08, §9]. For a smooth domain `Ω⁺ = {ρ < 0}` of `ℝ^{n+1}` (`n + 1 ≥ 2`), with the `L²`
Cauchy integral `C`, the Szegő projection `P` onto `H₂⁺(∂Ω)` and the interior normal boundary
values of `CliffordAnalysis/Hardy/HypersurfaceBoundaryValues.lean` (the `L²(∂Ω)` limits of the
traces `ξ ↦ F(ξ − tν(ξ))`, which is how the paper's limits `Ω⁺ ∋ x → ξ` of `L²` data are read):

* **the extended normal** (p. 17): on the open collar `Ñ = {∇ρ ≠ 0} ⊇ ∂Ω` (`normalCollar`) the
  field `N = ∂ρ/|∂ρ|` (`normalExtension`), `∂ρ = ∑ eⱼ ∂ⱼρ = ∇ρ` (`definingDirac_eq`), is smooth,
  `(∂ρ)² = −|∇ρ|²` with `∂ρ ≠ 0`, `N² = −1` and `N = ν` on `∂Ω` (`exists_normalExtension`);
* **traces of `N G`**: `N(ξ − tν(ξ)) → ν(ξ)` uniformly on `∂Ω` (`exists_offset_mem_normalCollar`),
  so `N G` has interior normal boundary value `ν h` when `G`, continuous in `Ω⁺`, has `h`
  (`HasInnerBoundaryValue.normalExtension_mul`);
* **the function of p. 18**: `F₁ = C[P f]`, `F₂ = N C[P(ν f)]`, `F = F₁ − F₂`
  (`szegoExtensionMonogenic`, `szegoExtensionNormal`, `szegoExtension`) vanish in `Ω⁻`, with
  interior boundary values `P f`, `ν P(ν f) = −P⊥ f` and `P f − ν P(ν f) = f`
  (`hasInnerBoundaryValue_szegoExtension`) and exterior boundary values `0`;
* **Proposition 9.3 (i), (ii)** with the true content of the proof: `F₁` monogenic and
  `ΔF₁ = 0` in `Ñ ∖ ∂Ω`, `∂* F₂ = 0` and `(∂*)² F₂ = 0` there (`szegoExtensionMonogenic_properties`,
  `szegoExtensionNormal_properties`);
* **the Garabedian kernel** (pp. 19–20): for `h ⊥ H₂⁺(∂Ω)` and `x ∈ Ω⁺`,
  `N C[ν h] = −N ⟨ν S(·, x), h⟩`, `−N C[ν h] = N ⟨L(·, x), h⟩`, and this function is a null
  solution of `∂*` in `Ñ ∩ Ω⁺` with interior boundary value `h` (`garabedianKernelL2_reproducing`);
* **Remark 9.4**: the harmonic Hardy space `ℋ₂(Ω⁺)` (`harmonicHardyInner`) contains `H₂(Ω⁺)`
  (`hardyDomainInner_le_harmonicHardyInner`); the boundary-value map is injective on `H₂(Ω⁺)`
  with closed image `H₂⁺(∂Ω)` (`eqOn_zero_of_mem_hardyDomainInner`,
  `isClosed_setOf_hasInnerBoundaryValue_hardyDomainInner`); a function of `ℋ₂(Ω⁺)` with boundary
  value in `H₂⁺(∂Ω)` is `C[h]` plus a function of `ℋ₂(Ω⁺)` with boundary value `0`
  (`exists_eqOn_add_of_mem_harmonicHardyInner`); the closedness of `H₂(Ω⁺)` in `ℋ₂(Ω⁺)` for the
  Hardy norm is in `Hardy/HypersurfaceHarmonicHardy.lean`.
* **The unit ball** `ρ = |x|² − 1` as a smooth domain (`unitBallDomain`, Clifford-free), whose
  extended normal is `x/|x|` (`normalExtension_unitBallDomain`) on `Ñ = ℝ^{n+1} ∖ {0}`.

Errata and departures:
* **Proposition 9.3 (iii)**, "`F` is harmonic in `Ñ ∖ ∂Ω`", is false, and with it the conclusion
  drawn on p. 18: on every smooth domain, `f = −ν` gives `P(ν f) = P 1 = 1`, `P f = 0` and
  `F = −N` in `Ω⁺` (`szegoExtension_neg_normalMul_one`); on the unit ball `F = −x/|x|`, with
  `ΔF ≠ 0` and `∂F ≠ 0` at every point of `Ñ ∩ Ω⁺` (`szegoExtension_unitBallDomain_ne_zero`,
  `not_forall_szegoExtension_harmonic`). The proof's `ΔF₂ = (∂*)² F₂` uses the false
  Lemma 9.2 (`not_forall_diracStar_diracStar_eq_neg_smoothLaplacian`).
* "`F` is not left-monogenic in `Ñ`" holds for some `f`
  (`exists_not_smoothMonogenicOnNhd_szegoExtension`), not for all: for `f ∈ H₂⁺(∂Ω)`,
  `F = C[f]` (`szegoExtension_of_mem_hardyPlusBoundary`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The extended normal `N = ∂ρ/|∂ρ|` -/

section NormalExtension

variable {m : ℕ} (D : SmoothDomain m)

/-- **The collar `Ñ` of `∂Ω`** on which the normal extends: the open set where `∇ρ ≠ 0`, in the
coordinates `EuclideanPoint m`. -/
def normalCollar : Set (EuclideanPoint m) :=
  (euclideanSpaceEquiv m).symm ⁻¹' {x | gradient D.ρ x ≠ 0}

/-- **The extended unit normal** `N(x) = ∇ρ(x)/|∇ρ(x)|` [BDeS08, p. 17], as a Clifford vector
(`0` where `∇ρ = 0`). -/
def normalExtension (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  cliffordNormal D ((euclideanSpaceEquiv m).symm x)

/-- **The Dirac operator of the defining function**, `∂ρ = ∑ⱼ eⱼ ∂ⱼρ`, `ρ` read as a scalar
Clifford-valued function. -/
def definingDirac (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  smoothDirac (fun y => algebraMap ℝ (EuclideanCliffordAlgebra m)
    (D.ρ ((euclideanSpaceEquiv m).symm y))) x

variable {D}

/-- The collar is open. -/
theorem isOpen_normalCollar : IsOpen (normalCollar D) :=
  D.isOpen_gradient_ne_zero.preimage (euclideanSpaceEquiv m).symm.continuous

/-- The collar contains the boundary. -/
theorem domainBoundary_subset_normalCollar : domainBoundary D ⊆ normalCollar D :=
  fun _ hx => D.gradient_ne_zero _ hx

/-- **`N = ν` on the boundary** (indeed `N ∘ 𝔢 = ν` everywhere, by definition). -/
theorem normalExtension_euclideanSpaceEquiv (ξ : EuclideanSpace ℝ (Fin m)) :
    normalExtension D (euclideanSpaceEquiv m ξ) = cliffordNormal D ξ := by
  rw [normalExtension, ContinuousLinearEquiv.symm_apply_apply]

/-- **`N² = −1`, i.e. `|N| = 1`**, on the collar. -/
theorem normalExtension_mul_self {x : EuclideanPoint m} (hx : x ∈ normalCollar D) :
    normalExtension D x * normalExtension D x = -1 := by
  rw [normalExtension, cliffordNormal, ι_mul_ι_self_eq_neg_sq_euclideanNorm,
    euclideanNorm_euclideanSpaceEquiv, D.norm_normal hx]
  simp

/-- The coordinates of `N` are `normalCoordMap ∘ ν ∘ 𝔢⁻¹`. -/
theorem cliffordCoordinates_normalExtension :
    cliffordCoordinates (normalExtension D) =
      fun x => normalCoordMap m (D.normal ((euclideanSpaceEquiv m).symm x)) :=
  rfl

/-- **`N` is smooth on the collar.** -/
theorem cliffordSmoothOn_normalExtension :
    CliffordSmoothOn (normalExtension D) (normalCollar D) := by
  change ContDiffOn ℝ ∞ (cliffordCoordinates (normalExtension D)) _
  rw [cliffordCoordinates_normalExtension]
  exact (normalCoordMap m).contDiff.comp_contDiffOn (D.contDiffOn_normal.comp
    (euclideanSpaceEquiv m).symm.contDiff.contDiffOn fun _ hx => hx)

/-- **`∂ρ = ι(∇ρ)`**: the Dirac operator of the scalar defining function is the gradient, read as
a Clifford vector. -/
theorem definingDirac_eq (x : EuclideanPoint m) :
    definingDirac D x = CliffordAlgebra.ι (euclideanQuadraticForm m)
      (euclideanSpaceEquiv m (gradient D.ρ ((euclideanSpaceEquiv m).symm x))) := by
  have hd : DifferentiableAt ℝ (fun y => D.ρ ((euclideanSpaceEquiv m).symm y)) x :=
    (D.differentiable _).comp x (euclideanSpaceEquiv m).symm.differentiableAt
  rw [definingDirac, smoothDirac_algebraMap_comp hd]
  congr 1
  funext i
  rw [coordGradient]
  change fderiv ℝ (D.ρ ∘ (euclideanSpaceEquiv m).symm) x _ = _
  rw [fderiv_comp x (D.differentiable _)
    (euclideanSpaceEquiv m).symm.differentiableAt, ContinuousLinearEquiv.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, D.fderiv_apply,
    ← euclideanSpaceEquiv_basisFun, ContinuousLinearEquiv.symm_apply_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

/-- **`(∂ρ)² = −|∇ρ|²`**: so `|∂ρ| = |∇ρ|`. -/
theorem definingDirac_mul_self (x : EuclideanPoint m) :
    definingDirac D x * definingDirac D x =
      -(‖gradient D.ρ ((euclideanSpaceEquiv m).symm x)‖ ^ 2) •
        (1 : EuclideanCliffordAlgebra m) := by
  rw [definingDirac_eq, ι_mul_ι_self_eq_neg_sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]

/-- **`∂ρ ≠ 0` on the collar.** -/
theorem definingDirac_ne_zero {x : EuclideanPoint m} (hx : x ∈ normalCollar D) :
    definingDirac D x ≠ 0 := by
  intro h0
  have h := definingDirac_mul_self (D := D) x
  rw [h0, zero_mul, eq_comm, smul_eq_zero] at h
  rcases h with h | h
  · exact hx (norm_eq_zero.1 (pow_eq_zero_iff (two_ne_zero) |>.1 (neg_eq_zero.1 h)))
  · exact euclideanCliffordMonomial_ne_zero (∅ : Finset (Fin m))
      (by rw [euclideanCliffordMonomial_empty]; exact h)

/-- **`N = ∂ρ/|∂ρ|`** [BDeS08, p. 17], with `|∂ρ| = |∇ρ|` (`definingDirac_mul_self`). -/
theorem normalExtension_eq_inv_smul_definingDirac (x : EuclideanPoint m) :
    normalExtension D x =
      ‖gradient D.ρ ((euclideanSpaceEquiv m).symm x)‖⁻¹ • definingDirac D x := by
  rw [definingDirac_eq, normalExtension, cliffordNormal, SmoothDomain.normal, map_smul, map_smul]

/-- **`ν = ∂ρ/|∂ρ|` on the boundary** [BDeS08, p. 17]. -/
theorem cliffordNormal_eq_inv_smul_definingDirac (ξ : EuclideanSpace ℝ (Fin m)) :
    cliffordNormal D ξ =
      ‖gradient D.ρ ξ‖⁻¹ • definingDirac D (euclideanSpaceEquiv m ξ) := by
  rw [← normalExtension_euclideanSpaceEquiv, normalExtension_eq_inv_smul_definingDirac,
    ContinuousLinearEquiv.symm_apply_apply]

variable (D) in
/-- **The extension of the unit normal** [BDeS08, §9, p. 17]: on the open neighbourhood `Ñ` of
`∂Ω` the field `N = ∂ρ/|∂ρ|` is smooth, `|∂ρ| ≠ 0`, `N² = −1` (`|N| = 1`), and `N = ν` on `∂Ω`. -/
theorem exists_normalExtension :
    ∃ U : Set (EuclideanPoint m), IsOpen U ∧ domainBoundary D ⊆ U ∧
      CliffordSmoothOn (normalExtension D) U ∧
      (∀ x ∈ U, definingDirac D x ≠ 0 ∧ normalExtension D x * normalExtension D x = -1 ∧
        normalExtension D x =
          ‖gradient D.ρ ((euclideanSpaceEquiv m).symm x)‖⁻¹ • definingDirac D x) ∧
      ∀ ξ ∈ D.boundary, normalExtension D (euclideanSpaceEquiv m ξ) = cliffordNormal D ξ :=
  ⟨normalCollar D, isOpen_normalCollar, domainBoundary_subset_normalCollar,
    cliffordSmoothOn_normalExtension, fun _ hx => ⟨definingDirac_ne_zero hx,
      normalExtension_mul_self hx, normalExtension_eq_inv_smul_definingDirac _⟩,
    fun ξ _ => normalExtension_euclideanSpaceEquiv ξ⟩

end NormalExtension

/-! ## Traces of `N G` on the inner parallel surfaces -/

section NormalTrace

variable {m : ℕ} {D : SmoothDomain m}

/-- The Euclidean coordinates of a Clifford vector, `v ↦ κ(ι v)`, as a continuous linear map. -/
def vectorCoordE2 (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  (cliffordCoordinatesEuclideanEquiv m : EuclideanCliffordCoordinates m →L[ℝ] _).comp
    (normalCoordMap m)

/-- `κ(ν(ζ)) = vectorCoordE2 (ν ζ)`; true by `rfl`. -/
theorem cliffordEuclideanCoord_cliffordNormal (ζ : EuclideanSpace ℝ (Fin m)) :
    cliffordEuclideanCoord m (cliffordNormal D ζ) = vectorCoordE2 m (D.normal ζ) :=
  rfl

/-- The normal is continuous on the boundary, in the Euclidean coordinates. -/
theorem continuousOn_cliffordEuclideanCoord_cliffordNormal :
    ContinuousOn (fun ζ => cliffordEuclideanCoord m (cliffordNormal D ζ)) D.boundary :=
  (vectorCoordE2 m).continuous.comp_continuousOn
    (D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero ζ hζ)

/-- The product of a density continuous on `∂Ω` with a square-integrable one is square
integrable. -/
theorem memLp_mul_of_continuousOn {a u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (ha : ContinuousOn (fun ξ => cliffordEuclideanCoord m (a ξ)) D.boundary)
    (hu : MemLp (fun ξ => cliffordEuclideanCoord m (u ξ)) 2 D.surfaceMeasure) :
    MemLp (fun ξ => cliffordEuclideanCoord m (a ξ * u ξ)) 2 D.surfaceMeasure := by
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn ha
  refine hu.of_le_mul (c := ‖cliffordMulE2 m‖ * M) ?_ ?_
  · exact ((cliffordMulE2 m).aestronglyMeasurable_comp₂
      (SmoothDomain.aestronglyMeasurable_of_continuousOn ha) hu.aestronglyMeasurable).congr
      (Eventually.of_forall fun ξ => cliffordMulE2_apply _ _)
  · filter_upwards [D.ae_mem_boundary] with ξ hξ
    rw [← cliffordMulE2_apply]
    refine ((cliffordMulE2 m).le_opNorm₂ _ _).trans ?_
    gcongr
    exact hM ξ hξ

/-- **`‖[a u]‖ ≤ ‖·‖ ε ‖[u]‖`** for `|a| ≤ ε` on `∂Ω` (in the Euclidean coordinates). -/
theorem norm_boundaryL2_mul_le {a u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (ha : ContinuousOn (fun ξ => cliffordEuclideanCoord m (a ξ)) D.boundary)
    (hu : MemLp (fun ξ => cliffordEuclideanCoord m (u ξ)) 2 D.surfaceMeasure) {ε : ℝ}
    (hε : ∀ ξ ∈ D.boundary, ‖cliffordEuclideanCoord m (a ξ)‖ ≤ ε) :
    ‖boundaryL2 D (fun ξ => a ξ * u ξ)‖ ≤ ‖cliffordMulE2 m‖ * ε * ‖boundaryL2 D u‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [boundaryL2_ae_eq (memLp_mul_of_continuousOn ha hu), boundaryL2_ae_eq hu,
    D.ae_mem_boundary] with ξ h1 h2 hξ
  rw [h1, h2, ← cliffordMulE2_apply]
  refine ((cliffordMulE2 m).le_opNorm₂ _ _).trans ?_
  gcongr
  exact hε ξ hξ

/-- **Multiplying traces by a factor converging uniformly to `ν`**: if `a_t → ν` uniformly on
`∂Ω` (each `a_t` continuous on `∂Ω`) and `[u_t] → g` in `L²(∂Ω)`, then `[a_t u_t] → ν g`. -/
theorem tendsto_boundaryL2_mul_of_tendstoUniformly {a u : ℝ → EuclideanSpace ℝ (Fin m) →
      EuclideanCliffordAlgebra m} {g : HypersurfaceL2 D}
    (ha : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ContinuousOn (fun ξ => cliffordEuclideanCoord m (a t ξ)) D.boundary)
    (hau : ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ξ ∈ D.boundary,
      ‖cliffordEuclideanCoord m (a t ξ) - cliffordEuclideanCoord m (cliffordNormal D ξ)‖ ≤ ε)
    (hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp (fun ξ => cliffordEuclideanCoord m (u t ξ)) 2
      D.surfaceMeasure)
    (hg : Tendsto (fun t => boundaryL2 D (u t)) (𝓝[>] 0) (𝓝 g)) :
    Tendsto (fun t => boundaryL2 D (fun ξ => a t ξ * u t ξ)) (𝓝[>] 0) (𝓝 (normalMul D g)) := by
  set e : ℝ → HypersurfaceL2 D :=
    fun t => boundaryL2 D (fun ξ => (a t ξ - cliffordNormal D ξ) * u t ξ) with he
  have hν := continuousOn_cliffordEuclideanCoord_cliffordNormal (D := D)
  have hdiff : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn
      (fun ξ => cliffordEuclideanCoord m (a t ξ - cliffordNormal D ξ)) D.boundary := by
    filter_upwards [ha] with t ht
    exact (ht.sub hν).congr fun ξ _ => by simp [map_sub]
  have hsplit : ∀ᶠ t in 𝓝[>] (0 : ℝ), boundaryL2 D (fun ξ => a t ξ * u t ξ) =
      normalMul D (boundaryL2 D (u t)) + e t := by
    filter_upwards [hu, hdiff] with t hut hdt
    rw [normalMul_boundaryL2 hut, he, ← boundaryL2_add (memLp_mul_of_continuousOn hν hut)
      (memLp_mul_of_continuousOn hdt hut)]
    exact congrArg (boundaryL2 D) (funext fun ξ => by rw [sub_mul, add_sub_cancel])
  have he0 : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hKdef⟩ : ∃ K, ‖cliffordMulE2 m‖ = K := ⟨_, rfl⟩
    have hK : 0 ≤ K := hKdef ▸ ContinuousLinearMap.opNorm_nonneg _
    set ε' := ε / (2 * ((K + 1) * (‖g‖ + 1))) with hε'
    have hpos : 0 < 2 * ((K + 1) * (‖g‖ + 1)) := by positivity
    have hε'pos : 0 < ε' := div_pos hε hpos
    have hbd : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖boundaryL2 D (u t)‖ ≤ ‖g‖ + 1 := by
      filter_upwards [Metric.tendsto_nhds.1 hg 1 one_pos] with t ht
      rw [dist_eq_norm] at ht
      have := norm_le_insert' (boundaryL2 D (u t)) g
      linarith
    filter_upwards [hu, hdiff, hau ε' hε'pos, hbd] with t hut hdt hat hbt
    rw [dist_zero_right]
    have h1 := norm_boundaryL2_mul_le hdt hut (ε := ε') fun ξ hξ => by
      rw [map_sub]; exact hat ξ hξ
    rw [hKdef] at h1
    have h2 : K * ε' * ‖boundaryL2 D (u t)‖ ≤ (K + 1) * ε' * (‖g‖ + 1) := by
      gcongr
      linarith
    have h3 : (K + 1) * ε' * (‖g‖ + 1) = ε / 2 := by
      rw [hε']
      field_simp
    calc ‖e t‖ ≤ K * ε' * ‖boundaryL2 D (u t)‖ := h1
      _ ≤ ε / 2 := h2.trans h3.le
      _ < ε := by linarith
  have hlim := (((normalMul D).continuous.tendsto g).comp hg).add he0
  rw [add_zero] at hlim
  exact hlim.congr' (EventuallyEq.symm hsplit)

end NormalTrace

section NormalTraceCollar

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)

/-- **The inner offsets stay in the collar and `N(ξ − tν(ξ)) → ν(ξ)` uniformly on `∂Ω`**. -/
theorem exists_offset_mem_normalCollar :
    ∃ t₁ > 0, (∀ ξ ∈ D.boundary, ∀ t : ℝ, 0 ≤ t → t ≤ t₁ →
        gradient D.ρ (ξ - t • D.normal ξ) ≠ 0) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ ξ ∈ D.boundary,
        ‖κ (normalExtension D (𝔢 (ξ - t • D.normal ξ))) - κ (cliffordNormal D ξ)‖ ≤ ε := by
  obtain ⟨δ, hδ, hK⟩ := D.isCompact_boundary.exists_cthickening_subset_open
    D.isOpen_gradient_ne_zero fun x hx => D.gradient_ne_zero x hx
  have hKc : IsCompact (cthickening δ D.boundary) := D.isCompact_boundary.cthickening
  have hdist : ∀ ξ : EuclideanSpace ℝ (Fin (n + 1)), ∀ t : ℝ, 0 ≤ t →
      dist (ξ - t • D.normal ξ) ξ ≤ t := by
    intro ξ t ht
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht (D.norm_normal_le ξ)
  have hmem : ∀ ξ ∈ D.boundary, ∀ t : ℝ, 0 ≤ t → t ≤ δ →
      ξ - t • D.normal ξ ∈ cthickening δ D.boundary := fun ξ hξ t ht htδ =>
    mem_cthickening_of_dist_le _ ξ _ _ hξ ((hdist ξ t ht).trans htδ)
  refine ⟨δ, hδ, fun ξ hξ t ht htδ => hK (hmem ξ hξ t ht htδ), fun ε hε => ?_⟩
  have hu := hKc.uniformContinuousOn_of_continuous (D.continuousOn_normal.mono hK)
  set L := vectorCoordE2 (n + 1)
  obtain ⟨η, hη, hηu⟩ := Metric.uniformContinuousOn_iff_le.1 hu (ε / (‖L‖ + 1))
    (div_pos hε (by positivity))
  filter_upwards [Ioc_mem_nhdsGT (lt_min hδ hη)] with t ht ξ hξ
  rw [normalExtension_euclideanSpaceEquiv, cliffordEuclideanCoord_cliffordNormal,
    cliffordEuclideanCoord_cliffordNormal, ← map_sub]
  have h1 := hηu _ (hmem ξ hξ t ht.1.le (ht.2.trans (min_le_left _ _))) ξ
    (self_subset_cthickening _ hξ) ((hdist ξ t ht.1.le).trans (ht.2.trans (min_le_right _ _)))
  rw [dist_eq_norm] at h1
  calc ‖L (D.normal (ξ - t • D.normal ξ) - D.normal ξ)‖
      ≤ ‖L‖ * ‖D.normal (ξ - t • D.normal ξ) - D.normal ξ‖ := L.le_opNorm _
    _ ≤ (‖L‖ + 1) * (ε / (‖L‖ + 1)) := by gcongr; linarith
    _ = ε := by field_simp

/-- The factor `ξ ↦ N(ξ − tν(ξ))` is eventually continuous on `∂Ω`. -/
theorem eventually_continuousOn_normalExtension_offset :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousOn
      (fun ξ => κ (normalExtension D (𝔢 (ξ - t • D.normal ξ)))) D.boundary := by
  obtain ⟨t₁, ht₁, hcol, -⟩ := exists_offset_mem_normalCollar (D := D)
  filter_upwards [Ioc_mem_nhdsGT ht₁] with t ht
  have hoff : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin (n + 1)) => ξ - t • D.normal ξ)
      D.boundary := (continuousOn_offset (D := D) (-t)).congr fun ξ _ => by
    simp only [neg_smul, sub_eq_add_neg]
  refine ((vectorCoordE2 (n + 1)).continuous.comp_continuousOn
    (D.continuousOn_normal.comp hoff fun ξ hξ => hcol ξ hξ t ht.1.le ht.2)).congr fun ξ _ => ?_
  simp only [Function.comp_apply, normalExtension_euclideanSpaceEquiv,
    cliffordEuclideanCoord_cliffordNormal]

/-- **The traces of `N G` are eventually square integrable**, for `G` continuous on `Ω⁺`. -/
theorem eventually_memLp_innerTrace_normalExtension_mul {G : EuclideanPoint (n + 1) → 𝔸}
    (hG : ContinuousOn (cliffordCoordinates G) (domainInner D)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), MemLp
      (fun ξ => κ (innerTrace D (fun x => normalExtension D x * G x) t ξ)) 2 D.surfaceMeasure := by
  filter_upwards [eventually_continuousOn_normalExtension_offset (D := D),
    eventually_memLp_innerTrace hG] with t h1 h2
  exact memLp_mul_of_continuousOn h1 h2

/-- **The interior normal boundary value of `N G` is `ν h`** [BDeS08, p. 18]: for `G` continuous
on `Ω⁺` with interior normal boundary value `h`, the traces `N(ξ − tν(ξ)) G(ξ − tν(ξ))` converge
in `L²(∂Ω)` to `ν h`, since `N(ξ − tν(ξ)) → ν(ξ)` uniformly on `∂Ω`. -/
theorem HasInnerBoundaryValue.normalExtension_mul {G : EuclideanPoint (n + 1) → 𝔸}
    (hG : ContinuousOn (cliffordCoordinates G) (domainInner D)) {h : HypersurfaceL2 D}
    (hh : HasInnerBoundaryValue D G h) :
    HasInnerBoundaryValue D (fun x => normalExtension D x * G x) (normalMul D h) := by
  obtain ⟨-, -, -, hunif⟩ := exists_offset_mem_normalCollar (D := D)
  exact tendsto_boundaryL2_mul_of_tendstoUniformly
    (a := fun t ξ => normalExtension D (𝔢 (ξ - t • D.normal ξ))) (u := innerTrace D G)
    eventually_continuousOn_normalExtension_offset hunif (eventually_memLp_innerTrace hG) hh

end NormalTraceCollar

/-! ## The function `F = C[P f] − N C[P(ν f)]` of p. 18 -/

section Extension

variable {n : ℕ} (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)

/-- **The first term** `F₁ = C[P f]` [BDeS08, p. 18]. -/
def szegoExtensionMonogenic (f : HypersurfaceL2 D) : EuclideanPoint (n + 1) → 𝔸 :=
  hypersurfaceCauchyL2 D ((hypersurfaceHilbertData D hn).P f)

/-- **The second term** `F₂ = N C[P(ν f)]` [BDeS08, p. 18]. -/
def szegoExtensionNormal (f : HypersurfaceL2 D) : EuclideanPoint (n + 1) → 𝔸 :=
  fun x => normalExtension D x *
    hypersurfaceCauchyL2 D ((hypersurfaceHilbertData D hn).P (normalMul D f)) x

/-- **The function** `F = C[P f] − N C[P(ν f)]` [BDeS08, p. 18], meant on `Ñ ∖ ∂Ω`. -/
def szegoExtension (f : HypersurfaceL2 D) : EuclideanPoint (n + 1) → 𝔸 :=
  fun x => szegoExtensionMonogenic D hn f x - szegoExtensionNormal D hn f x

variable {D}

include hn in
/-- `P g ∈ H₂⁺(∂Ω)`. -/
theorem P_mem_hardyPlusBoundary (g : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P g ∈ hardyPlusBoundary D := by
  rw [hardyPlusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).P_mem g

/-- The zero function has interior normal boundary value `0`. -/
theorem hasInnerBoundaryValue_zero :
    HasInnerBoundaryValue D (0 : EuclideanPoint (n + 1) → 𝔸) 0 :=
  tendsto_const_nhds.congr fun t => by
    rw [show innerTrace D (0 : EuclideanPoint (n + 1) → 𝔸) t = 0 from rfl, boundaryL2_zero_fun]

/-- The zero function has exterior normal boundary value `0`. -/
theorem hasOuterBoundaryValue_zero :
    HasOuterBoundaryValue D (0 : EuclideanPoint (n + 1) → 𝔸) 0 :=
  tendsto_const_nhds.congr fun t => by
    rw [show outerTrace D (0 : EuclideanPoint (n + 1) → 𝔸) t = 0 from rfl, boundaryL2_zero_fun]

include hn in
/-- The Cauchy integral of an `L²` density is monogenic in `Ω⁺`. -/
theorem smoothMonogenicOnNhd_hypersurfaceCauchyL2_domainInner (g : HypersurfaceL2 D) :
    SmoothMonogenicOnNhd (hypersurfaceCauchyL2 D g) (domainInner D) :=
  fun x hx => smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn g x
    (notMem_domainBoundary_of_mem_domainInner D hx)

include hn in
/-- The Cauchy integral of an `L²` density is continuous in `Ω⁺`. -/
theorem continuousOn_hypersurfaceCauchyL2_domainInner (g : HypersurfaceL2 D) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyL2 D g)) (domainInner D) :=
  ((smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1
    (smoothMonogenicOnNhd_hypersurfaceCauchyL2_domainInner hn g)).1.continuousOn

/-- `C[0] = 0` off the boundary. -/
theorem hypersurfaceCauchyL2_zero {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    hypersurfaceCauchyL2 D 0 x = 0 := by
  have h := hypersurfaceCauchyL2_smul D hx (0 : ℝ) 0
  rwa [zero_smul, zero_smul] at h

/-! ### The first term -/

/-- **`F₁ = C[P f]` is monogenic in `ℝ^{n+1} ∖ ∂Ω`** [BDeS08, p. 18 and Proposition 9.3 (i)]. -/
theorem smoothMonogenicOnNhd_szegoExtensionMonogenic (f : HypersurfaceL2 D) :
    SmoothMonogenicOnNhd (szegoExtensionMonogenic D hn f) (domainBoundary D)ᶜ :=
  smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn _

/-- **`F₁ = 0` in `Ω⁻`** [BDeS08, p. 18]: `P f ∈ H₂⁺(∂Ω)`. -/
theorem szegoExtensionMonogenic_eq_zero (f : HypersurfaceL2 D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) : szegoExtensionMonogenic D hn f x = 0 :=
  hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary (P_mem_hardyPlusBoundary hn f) hx

/-- **The interior normal boundary value of `F₁` is `P f`** [BDeS08, p. 18]. -/
theorem hasInnerBoundaryValue_szegoExtensionMonogenic (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (szegoExtensionMonogenic D hn f)
      ((hypersurfaceHilbertData D hn).P f) :=
  hasInnerBoundaryValue_of_mem_hardyPlusBoundary hn (P_mem_hardyPlusBoundary hn f)

/-- **The exterior normal boundary value of `F₁` is `0`** [BDeS08, p. 18]. -/
theorem hasOuterBoundaryValue_szegoExtensionMonogenic (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (szegoExtensionMonogenic D hn f) 0 :=
  hasOuterBoundaryValue_zero.congr fun _ hx => (szegoExtensionMonogenic_eq_zero hn f hx).symm

/-! ### The second term -/

/-- **`F₂ = 0` in `Ω⁻`** [BDeS08, p. 18]. -/
theorem szegoExtensionNormal_eq_zero (f : HypersurfaceL2 D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) : szegoExtensionNormal D hn f x = 0 := by
  rw [szegoExtensionNormal, hypersurfaceCauchyL2_eq_zero_of_mem_hardyPlusBoundary
    (P_mem_hardyPlusBoundary hn _) hx, mul_zero]

/-- `ν P(ν f) = −P⊥ f`. -/
theorem normalMul_P_normalMul (f : HypersurfaceL2 D) :
    normalMul D ((hypersurfaceHilbertData D hn).P (normalMul D f)) =
      -(hypersurfaceHilbertData D hn).Pperp f := by
  rw [(hypersurfaceHilbertData D hn).Pperp_eq_neg_ν_P_ν, neg_neg]
  rfl

/-- **The interior normal boundary value of `F₂` is `ν P(ν f) = −P⊥ f`** [BDeS08, p. 18]. -/
theorem hasInnerBoundaryValue_szegoExtensionNormal (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (szegoExtensionNormal D hn f)
      (normalMul D ((hypersurfaceHilbertData D hn).P (normalMul D f))) :=
  (hasInnerBoundaryValue_szegoExtensionMonogenic hn (normalMul D f)).normalExtension_mul
    (continuousOn_hypersurfaceCauchyL2_domainInner hn _)

/-- **The exterior normal boundary value of `F₂` is `0`** [BDeS08, p. 18]. -/
theorem hasOuterBoundaryValue_szegoExtensionNormal (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (szegoExtensionNormal D hn f) 0 :=
  hasOuterBoundaryValue_zero.congr fun _ hx => (szegoExtensionNormal_eq_zero hn f hx).symm

/-! ### The function `F` -/

/-- **`F = 0` in `Ω⁻`** [BDeS08, p. 18]. -/
theorem szegoExtension_eq_zero (f : HypersurfaceL2 D) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) : szegoExtension D hn f x = 0 := by
  rw [szegoExtension, szegoExtensionMonogenic_eq_zero hn f hx,
    szegoExtensionNormal_eq_zero hn f hx, sub_zero]

/-- **The interior normal boundary value of `F` is `P f − ν P(ν f) = f`** [BDeS08, p. 18]. -/
theorem hasInnerBoundaryValue_szegoExtension (f : HypersurfaceL2 D) :
    HasInnerBoundaryValue D (szegoExtension D hn f) f := by
  have h := (hasInnerBoundaryValue_szegoExtensionMonogenic hn f).sub
    (hasInnerBoundaryValue_szegoExtensionNormal hn f)
  rw [show normalMul D = (hypersurfaceHilbertData D hn).ν from rfl,
    (hypersurfaceHilbertData D hn).P_sub_ν_P_ν] at h
  refine h.congr' ?_
  filter_upwards [eventually_memLp_innerTrace
      (continuousOn_hypersurfaceCauchyL2_domainInner hn ((hypersurfaceHilbertData D hn).P f)),
    eventually_memLp_innerTrace_normalExtension_mul
      (continuousOn_hypersurfaceCauchyL2_domainInner hn
        ((hypersurfaceHilbertData D hn).P (normalMul D f)))] with t h1 h2
  change MemLp (fun ξ => κ (innerTrace D (szegoExtensionMonogenic D hn f) t ξ)) 2 _ at h1
  change MemLp (fun ξ => κ (innerTrace D (szegoExtensionNormal D hn f) t ξ)) 2 _ at h2
  have e : innerTrace D (szegoExtension D hn f) t = fun ξ =>
      innerTrace D (szegoExtensionMonogenic D hn f) t ξ -
        innerTrace D (szegoExtensionNormal D hn f) t ξ := rfl
  rw [e, boundaryL2_sub h1 h2]

/-- **The exterior normal boundary value of `F` is `0`** [BDeS08, p. 18]. -/
theorem hasOuterBoundaryValue_szegoExtension (f : HypersurfaceL2 D) :
    HasOuterBoundaryValue D (szegoExtension D hn f) 0 :=
  hasOuterBoundaryValue_zero.congr fun _ hx => (szegoExtension_eq_zero hn f hx).symm

/-! ### Proposition 9.3 (i) and (ii) -/

/-- **Proposition 9.3 (i)** [BDeS08, p. 18]: `F₁` is monogenic, hence harmonic, in `Ñ ∖ ∂Ω`, and
`F₁ = 0` in `Ñ⁻ = Ñ ∩ Ω⁻`. -/
theorem szegoExtensionMonogenic_properties (f : HypersurfaceL2 D) :
    SmoothMonogenicOnNhd (szegoExtensionMonogenic D hn f) (normalCollar D \ domainBoundary D) ∧
      EqOn (smoothLaplacian (szegoExtensionMonogenic D hn f)) 0
        (normalCollar D \ domainBoundary D) ∧
      EqOn (szegoExtensionMonogenic D hn f) 0 (normalCollar D ∩ domainOuter D) := by
  have hm := smoothMonogenicOnNhd_szegoExtensionMonogenic hn f
  refine ⟨fun x hx => hm x hx.2, fun x hx => ?_,
    fun x hx => szegoExtensionMonogenic_eq_zero hn f hx.2⟩
  exact hm.smoothLaplacian_eqOn_zero (isClosed_domainBoundary D).isOpen_compl hx.2

/-- **Proposition 9.3 (ii)** [BDeS08, p. 18], with the true content of its proof: `F₂ = N C[P(ν f)]`
is a null solution of `∂* = N ∂ N` in `Ñ ∖ ∂Ω` (Lemma 9.1, `C[P(ν f)]` being monogenic there),
hence `(∂*)² F₂ = 0`; and `F₂ = 0` in `Ñ⁻`. -/
theorem szegoExtensionNormal_properties (f : HypersurfaceL2 D) :
    EqOn (diracStar (normalExtension D) (szegoExtensionNormal D hn f)) 0
        (normalCollar D \ domainBoundary D) ∧
      EqOn (diracStar (normalExtension D) (diracStar (normalExtension D)
        (szegoExtensionNormal D hn f))) 0 (normalCollar D \ domainBoundary D) ∧
      EqOn (szegoExtensionNormal D hn f) 0 (normalCollar D ∩ domainOuter D) := by
  have hU : IsOpen (normalCollar D \ domainBoundary D) :=
    isOpen_normalCollar.sdiff (isClosed_domainBoundary D)
  have hN : ∀ y ∈ normalCollar D \ domainBoundary D,
      normalExtension D y * normalExtension D y = -1 := fun y hy => normalExtension_mul_self hy.1
  have hG : EqOn (smoothDirac (hypersurfaceCauchyL2 D
      ((hypersurfaceHilbertData D hn).P (normalMul D f)))) 0
      (normalCollar D \ domainBoundary D) := fun x hx =>
    (smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn _ x hx.2).2
  exact ⟨diracStar_mul_eqOn_zero hU hN hG, diracStar_diracStar_mul_eqOn_zero hU hN hG,
    fun x hx => szegoExtensionNormal_eq_zero hn f hx.2⟩

/-! ### The printed Proposition 9.3 (iii) -/

/-- **For `f ∈ H₂⁺(∂Ω)`, `F = C[f]` off `∂Ω`**: `ν f ⊥ H₂⁺`, so `F₂ = 0`; for such `f`, `F` *is*
monogenic, so "`F` is not left-monogenic" (p. 18) holds only for suitable `f`. -/
theorem szegoExtension_of_mem_hardyPlusBoundary {f : HypersurfaceL2 D}
    (hf : f ∈ hardyPlusBoundary D) {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    szegoExtension D hn f x = hypersurfaceCauchyL2 D f x := by
  have h0 : (hypersurfaceHilbertData D hn).P (normalMul D f) = 0 := by
    have hν : normalMul D f ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ :=
      (hypersurfaceHilbertData D hn).ν_mem_hardyPlus_orthogonal ((hardyPlusBoundary_eq hn) ▸ hf)
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 hν
  rw [szegoExtension, szegoExtensionNormal, szegoExtensionMonogenic, h0,
    hypersurfaceCauchyL2_zero hx, mul_zero, sub_zero, P_of_mem_hardyPlusBoundary hn hf]

/-- **`F = −N` in `Ω⁺` for `f = −ν`**, on every smooth domain: `P(ν f) = P 1 = 1` (`1 ∈ H₂⁺`),
`P f = −P ν = 0` (`ν ⊥ H₂⁺`), and `C[1] = 1` in `Ω⁺`, so `F = C[0] − N C[1] = −N`. -/
theorem szegoExtension_neg_normalMul_one {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    szegoExtension D hn (-normalMul D (boundaryL2 D fun _ => 1)) x = -normalExtension D x := by
  have hxb := notMem_domainBoundary_of_mem_domainInner D hx
  have h1 := one_mem_hardyPlusBoundary (D := D) hn
  have hPν : (hypersurfaceHilbertData D hn).P (normalMul D (-normalMul D
      (boundaryL2 D fun _ => 1))) = boundaryL2 D fun _ => 1 := by
    rw [map_neg, normalMul_normalMul, neg_neg, P_of_mem_hardyPlusBoundary hn h1]
  have hP : (hypersurfaceHilbertData D hn).P (-normalMul D (boundaryL2 D fun _ => 1)) = 0 := by
    have hν : normalMul D (boundaryL2 D fun _ => 1) ∈ (hypersurfaceHilbertData D hn).hardyPlusᗮ :=
      (hardyPlusBoundary_eq hn) ▸ normalMul_one_mem_orthogonal hn
    rw [map_neg, neg_eq_zero]
    exact (Submodule.starProjection_apply_eq_zero_iff _).2 hν
  have hC1 : hypersurfaceCauchyL2 D (boundaryL2 D fun _ => 1) x = 1 := by
    rw [hypersurfaceCauchyL2_boundaryL2
      (memLp_of_mem_lipschitzSubmodule (one_mem_lipschitzSubmodule (D := D))),
      hypersurfaceCauchy_one_of_mem_domainInner D hx]
  rw [szegoExtension, szegoExtensionNormal, szegoExtensionMonogenic, hPν, hP,
    hypersurfaceCauchyL2_zero hxb, hC1, mul_one, zero_sub]

end Extension

/-! ## The unit ball -/

section UnitBall

/-- The defining function `ρ(x) = |x|² − 1` of the unit ball. -/
def unitBallDefining (m : ℕ) (x : EuclideanSpace ℝ (Fin m)) : ℝ := ‖x‖ ^ 2 - 1

/-- `∇(|x|² − 1) = 2x`. -/
theorem gradient_unitBallDefining {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    gradient (unitBallDefining m) x = (2 : ℝ) • x := by
  have h : HasFDerivAt (unitBallDefining m) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const 1
  rw [hasFDerivAt_iff_hasGradientAt] at h
  rw [h.gradient]
  apply (toDual ℝ (EuclideanSpace ℝ (Fin m))).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  ext y
  simp [toDual_apply_apply, two_mul]

/-- **The unit ball** `{|x| < 1}` as a smooth domain, with `ρ(x) = |x|² − 1`. -/
def unitBallDomain (m : ℕ) : SmoothDomain m where
  ρ := unitBallDefining m
  contDiff := (contDiff_norm_sq ℝ).sub contDiff_const
  isCompact_le_one := by
    refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) 2).of_isClosed_subset
      (isClosed_le ((continuous_norm.pow 2).sub continuous_const) continuous_const) fun x hx => ?_
    simp only [mem_ofPred_eq, unitBallDefining] at hx
    rw [mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  gradient_ne_zero x hx := by
    rw [gradient_unitBallDefining]
    intro h
    have hx0 : x = 0 := (smul_eq_zero.1 h).resolve_left two_ne_zero
    simp [unitBallDefining, hx0] at hx
  exists_neg := ⟨0, by simp [unitBallDefining]⟩

variable {n : ℕ}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **For the unit ball, `N = ∂ρ/|∂ρ|` is the radial unit field `x/|x|`**, everywhere. -/
theorem normalExtension_unitBallDomain :
    normalExtension (unitBallDomain (n + 1)) = radialUnitField (n + 1) := by
  funext x
  have hg := gradient_unitBallDefining ((𝔢).symm x)
  have hρ : (unitBallDomain (n + 1)).ρ = unitBallDefining (n + 1) := rfl
  rw [normalExtension, cliffordNormal, SmoothDomain.normal, hρ, hg, radialUnitField, norm_smul]
  simp only [map_smul, smul_smul, ContinuousLinearEquiv.apply_symm_apply,
    norm_euclideanSpaceEquiv_symm]
  rcases eq_or_ne x 0 with h0 | h0
  · simp [h0]
  · have hpos : 0 < euclideanNorm x := by
      rw [euclideanNorm]
      exact Real.sqrt_pos.2 (euclideanNormSq_pos h0)
    congr 1
    rw [euclideanNorm]
    norm_num
    field_simp

/-- **The collar of the unit ball is `ℝ^{n+1} ∖ {0}`**. -/
theorem normalCollar_unitBallDomain : normalCollar (unitBallDomain (n + 1)) = {0}ᶜ := by
  ext x
  have hρ : (unitBallDomain (n + 1)).ρ = unitBallDefining (n + 1) := rfl
  simp only [normalCollar, mem_preimage, mem_ofPred_eq, hρ, gradient_unitBallDefining,
    mem_compl_iff, mem_singleton_iff, ne_eq, smul_eq_zero, two_ne_zero, false_or]
  exact (map_eq_zero_iff _ (𝔢).symm.injective).not

/-- The point `½ e₁` lies in `Ñ ∩ Ω⁺` for the unit ball. -/
theorem half_mem_normalCollar_inter_domainInner_unitBallDomain :
    𝔢 (EuclideanSpace.single 0 (1 / 2)) ∈
      normalCollar (unitBallDomain (n + 1)) ∩ domainInner (unitBallDomain (n + 1)) := by
  refine ⟨?_, ?_⟩
  · rw [normalCollar_unitBallDomain, mem_compl_singleton_iff]
    intro h
    have := congrArg (·.ofLp 0) ((map_eq_zero_iff _ (𝔢).injective).1 h)
    simp at this
  · show unitBallDefining (n + 1) ((𝔢).symm (𝔢 _)) < 0
    rw [ContinuousLinearEquiv.symm_apply_apply, unitBallDefining]
    simp
    norm_num

end UnitBall

/-! ## The printed Proposition 9.3 (iii) is false -/

section Counterexample

variable {n : ℕ} (hn : 2 ≤ n + 1)

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔹" => unitBallDomain (n + 1)

/-- **The witness**: on the unit ball, for `f = −ν`, `F = −x/|x|` in `Ñ ∩ Ω⁺ = B ∖ {0}`, which
is neither harmonic nor monogenic at any of its points: `ΔF ≠ 0` and `∂F ≠ 0` there. -/
theorem szegoExtension_unitBallDomain_ne_zero {x : EuclideanPoint (n + 1)}
    (hx : x ∈ normalCollar 𝔹 ∩ domainInner 𝔹) :
    smoothLaplacian (szegoExtension 𝔹 hn (-normalMul 𝔹 (boundaryL2 𝔹 fun _ => 1))) x ≠ 0 ∧
      smoothDirac (szegoExtension 𝔹 hn (-normalMul 𝔹 (boundaryL2 𝔹 fun _ => 1))) x ≠ 0 := by
  have hx0 : x ≠ 0 := by
    have := hx.1
    rwa [normalCollar_unitBallDomain, mem_compl_singleton_iff] at this
  have hloc : szegoExtension 𝔹 hn (-normalMul 𝔹 (boundaryL2 𝔹 fun _ => 1)) =ᶠ[𝓝 x]
      fun y => -radialUnitField (n + 1) y := by
    filter_upwards [(isOpen_domainInner 𝔹).mem_nhds hx.2] with y hy
    rw [szegoExtension_neg_normalMul_one hn hy, normalExtension_unitBallDomain]
  refine ⟨?_, ?_⟩
  · rw [smoothLaplacian_congr_of_eventuallyEq hloc]
    exact smoothLaplacian_neg_radialUnitField_ne_zero hn hx0
  · rw [smoothDirac_congr_of_eventuallyEq hloc, smoothDirac_fun_neg, Pi.neg_apply,
      smoothDirac_radialUnitField_apply hx0, neg_ne_zero]
    have hm : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
      linarith
    refine smul_ne_zero (neg_ne_zero.2 (div_pos hm (Real.sqrt_pos.2
      (euclideanNormSq_pos hx0))).ne') ?_
    exact fun h => euclideanCliffordMonomial_ne_zero (∅ : Finset (Fin (n + 1)))
      (by rw [euclideanCliffordMonomial_empty]; exact h)

/-- **Erratum: Proposition 9.3 (iii) of [BDeS08] is false.**  The printed claim "`F = F₁ − F₂`
is harmonic in `Ñ ∖ ∂Ω`" fails: for the unit ball and `f = −ν`, `F = −x/|x|` is not harmonic at
any point of `Ñ ∩ Ω⁺`.  (The proof's `ΔF₂ = (∂*)²F₂` rests on the false Lemma 9.2,
`not_forall_diracStar_diracStar_eq_neg_smoothLaplacian`.) -/
theorem not_forall_szegoExtension_harmonic :
    ¬ ∀ (D : SmoothDomain (n + 1)) (f : HypersurfaceL2 D),
      EqOn (smoothLaplacian (szegoExtension D hn f)) 0 (normalCollar D \ domainBoundary D) := by
  intro h
  have hx := half_mem_normalCollar_inter_domainInner_unitBallDomain (n := n)
  refine (szegoExtension_unitBallDomain_ne_zero hn hx).1 (h 𝔹 _ ⟨hx.1, ?_⟩)
  exact notMem_domainBoundary_of_mem_domainInner 𝔹 hx.2

/-- **"`F` is not left-monogenic in `Ñ`"** [BDeS08, p. 18], in its true form: for some `f`
(the unit ball, `f = −ν`), `F` is not monogenic on `Ñ ∖ ∂Ω`; for `f ∈ H₂⁺(∂Ω)` it is
(`szegoExtension_of_mem_hardyPlusBoundary`). -/
theorem exists_not_smoothMonogenicOnNhd_szegoExtension :
    ∃ (D : SmoothDomain (n + 1)) (f : HypersurfaceL2 D),
      ¬ SmoothMonogenicOnNhd (szegoExtension D hn f) (normalCollar D \ domainBoundary D) := by
  refine ⟨𝔹, -normalMul 𝔹 (boundaryL2 𝔹 fun _ => 1), fun h => ?_⟩
  have hx := half_mem_normalCollar_inter_domainInner_unitBallDomain (n := n)
  exact (szegoExtension_unitBallDomain_ne_zero hn hx).2
    (h _ ⟨hx.1, notMem_domainBoundary_of_mem_domainInner 𝔹 hx.2⟩).2

end Counterexample

/-! ## The Garabedian kernel reproduces `H₂⁺(∂Ω)⊥` (pp. 19–20) -/

section Garabedian

variable {n : ℕ} {D : SmoothDomain (n + 1)} (hn : 2 ≤ n + 1)

local notation "κ" => cliffordEuclideanCoord (n + 1)

/-- **The `L²` Cauchy integral is the Clifford inner product with the Cauchy kernel**:
`C[f](x) = ⟨C(·, x), f⟩` for every `f ∈ L²(∂Ω)` and `x ∉ ∂Ω`. -/
theorem hypersurfaceCauchyL2_eq_cliffordInnerL2 {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) (f : HypersurfaceL2 D) :
    hypersurfaceCauchyL2 D f x = cliffordInnerL2 D (cauchyKernelL2 D x) f := by
  have hf : MemLp (fun ζ => κ ((κ).symm (f ζ))) 2 D.surfaceMeasure := by
    simpa only [LinearEquiv.apply_symm_apply] using Lp.memLp f
  have hb : boundaryL2 D (fun ζ => (κ).symm (f ζ)) = f := by
    refine Lp.ext ?_
    filter_upwards [boundaryL2_ae_eq hf] with ζ h
    rw [h, LinearEquiv.apply_symm_apply]
  conv_rhs => rw [← hb]
  rw [cliffordInnerL2_cauchyKernelL2_boundaryL2 hx hf]
  rfl

/-- **The Garabedian kernel and `N`** [BDeS08, p. 19]: for `h ∈ H₂⁺(∂Ω)⊥` and `x ∈ Ω⁺`,
`C[ν h](x) = ⟨S(·, x), ν h⟩`, `N(x) C[ν h](x) = −N(x) ⟨ν S(·, x), h⟩` and
`−N(x) C[ν h](x) = N(x) ⟨L(·, x), h⟩`, `L(·, x) = ν S(·, x)` (`garabedianKernelL2`). -/
theorem normalExtension_mul_hypersurfaceCauchyL2_normalMul {h : HypersurfaceL2 D}
    (hh : h ∈ (hardyPlusBoundary D)ᗮ) {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceCauchyL2 D (normalMul D h) x =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (normalMul D h) ∧
      normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x =
        -(normalExtension D x *
          cliffordInnerL2 D (normalMul D (szegoKernelL2 D hn x)) h) ∧
      -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x) =
        normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h := by
  obtain ⟨h1, h2⟩ := cliffordInnerL2_cauchyKernelL2_normalMul hn x hh
  have hC : hypersurfaceCauchyL2 D (normalMul D h) x =
      -cliffordInnerL2 D (garabedianKernelL2 D hn x) h := by
    rw [hypersurfaceCauchyL2_eq_cliffordInnerL2 (notMem_domainBoundary_of_mem_domainInner D hx),
      h1, h2]
  refine ⟨by rw [hypersurfaceCauchyL2_eq_cliffordInnerL2
    (notMem_domainBoundary_of_mem_domainInner D hx), h1], ?_, ?_⟩
  · rw [hC, mul_neg]
    rfl
  · rw [hC, mul_neg, neg_neg]

include hn in
/-- **`−N C[ν h]` is a null solution of `∂*`** in `Ñ ∖ ∂Ω` (Lemma 9.1), for every `h`. -/
theorem diracStar_neg_normalExtension_mul_hypersurfaceCauchyL2 (h : HypersurfaceL2 D) :
    EqOn (diracStar (normalExtension D)
        fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x)) 0
      (normalCollar D \ domainBoundary D) := by
  have hU : IsOpen (normalCollar D \ domainBoundary D) :=
    isOpen_normalCollar.sdiff (isClosed_domainBoundary D)
  have hG : EqOn (smoothDirac fun y => -hypersurfaceCauchyL2 D (normalMul D h) y) 0
      (normalCollar D \ domainBoundary D) := fun x hx => by
    rw [smoothDirac_fun_neg, Pi.neg_apply,
      (smoothMonogenicOnNhd_hypersurfaceCauchyL2 D hn _ x hx.2).2, Pi.zero_apply, neg_zero]
  have hfun : (fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x)) =
      fun x => normalExtension D x * -hypersurfaceCauchyL2 D (normalMul D h) x :=
    funext fun x => (mul_neg _ _).symm
  rw [hfun]
  exact diracStar_mul_eqOn_zero hU (fun y hy => normalExtension_mul_self hy.1) hG

include hn in
/-- **`−N C[ν h]` has interior normal boundary value `h`** for `h ∈ H₂⁺(∂Ω)⊥` [BDeS08, p. 20]:
`ν h ∈ H₂⁺(∂Ω)`, so `C[ν h]` has boundary value `ν h`, `N C[ν h]` has `ν ν h = −h`. -/
theorem hasInnerBoundaryValue_neg_normalExtension_mul_hypersurfaceCauchyL2
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyPlusBoundary D)ᗮ) :
    HasInnerBoundaryValue D
      (fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x)) h := by
  have hc := continuousOn_hypersurfaceCauchyL2_domainInner hn (normalMul D h)
  have h1 := (hasInnerBoundaryValue_of_mem_hardyPlusBoundary hn
    (normalMul_mem_hardyPlusBoundary hn hh)).normalExtension_mul hc
  rw [normalMul_normalMul] at h1
  have h2 := h1.neg
  rw [neg_neg] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_memLp_innerTrace_normalExtension_mul hc] with t ht
  rw [← neg_one_smul ℝ (boundaryL2 D _), ← boundaryL2_smul _ ht]
  exact congrArg (boundaryL2 D) (funext fun ξ => neg_one_smul ℝ _)

/-- **The Garabedian kernel is reproducing for `H₂⁺(∂Ω)⊥`** [BDeS08, p. 20]: for
`h ∈ H₂⁺(∂Ω)⊥`, the function `x ↦ N(x) ⟨L(·, x), h⟩` equals `−N C[ν h]` in `Ω⁺`, is a null
solution of `∂*` in `Ñ⁺ = Ñ ∩ Ω⁺`, and has interior normal boundary value `h`. -/
theorem garabedianKernelL2_reproducing {h : HypersurfaceL2 D}
    (hh : h ∈ (hardyPlusBoundary D)ᗮ) :
    EqOn (fun x => normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h)
        (fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x))
        (domainInner D) ∧
      EqOn (diracStar (normalExtension D)
          fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x)) 0
        (normalCollar D ∩ domainInner D) ∧
      HasInnerBoundaryValue D
        (fun x => normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h) h := by
  have heq : EqOn (fun x => normalExtension D x * cliffordInnerL2 D (garabedianKernelL2 D hn x) h)
      (fun x => -(normalExtension D x * hypersurfaceCauchyL2 D (normalMul D h) x))
      (domainInner D) := fun x hx =>
    ((normalExtension_mul_hypersurfaceCauchyL2_normalMul hn hh hx).2.2).symm
  refine ⟨heq, fun x hx => diracStar_neg_normalExtension_mul_hypersurfaceCauchyL2 hn h
    ⟨hx.1, notMem_domainBoundary_of_mem_domainInner D hx.2⟩, ?_⟩
  exact (hasInnerBoundaryValue_neg_normalExtension_mul_hypersurfaceCauchyL2 hn hh).congr
    fun x hx => (heq hx).symm

end Garabedian

/-! ## Remark 9.4: the harmonic Hardy space `ℋ₂(Ω⁺)` -/

section HarmonicHardy

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)

/-- The coordinates on the inner product model of a sum are the sum of the coordinates. -/
theorem cliffordCoordinatesL2_add (F G : EuclideanPoint (n + 1) → 𝔸) :
    cliffordCoordinatesL2 (F + G) = cliffordCoordinatesL2 F + cliffordCoordinatesL2 G :=
  funext fun y => by simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_add]

/-- The coordinates on the inner product model of a real multiple. -/
theorem cliffordCoordinatesL2_smul (c : ℝ) (F : EuclideanPoint (n + 1) → 𝔸) :
    cliffordCoordinatesL2 (c • F) = c • cliffordCoordinatesL2 F :=
  funext fun y => by simp [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul]

/-- `𝔢⁻¹(Ω⁺)` in the inner product model is `Ω⁺`. -/
theorem preimage_domainInner : (𝔢) ⁻¹' domainInner D = D.inner :=
  Set.ext fun y => by
    show (𝔢).symm (𝔢 y) ∈ D.inner ↔ y ∈ D.inner
    rw [ContinuousLinearEquiv.symm_apply_apply]

/-- A function harmonic on `Ω⁺` (in the inner product model) is continuous there. -/
theorem continuousOn_cliffordCoordinates_of_harmonicOnNhd {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : HarmonicOnNhd (cliffordCoordinatesL2 F) D.inner) :
    ContinuousOn (cliffordCoordinates F) (domainInner D) :=
  (hF.continuousOn.comp (𝔢).symm.continuous.continuousOn fun _ hx => hx).congr fun x _ => by
    simp [cliffordCoordinatesL2]

/-- Interior normal boundary values add, for functions continuous on `Ω⁺`. -/
theorem HasInnerBoundaryValue.add_of_continuousOn {F G : EuclideanPoint (n + 1) → 𝔸}
    {g₁ g₂ : HypersurfaceL2 D} (hF : ContinuousOn (cliffordCoordinates F) (domainInner D))
    (hG : ContinuousOn (cliffordCoordinates G) (domainInner D))
    (h₁ : HasInnerBoundaryValue D F g₁) (h₂ : HasInnerBoundaryValue D G g₂) :
    HasInnerBoundaryValue D (F + G) (g₁ + g₂) := by
  refine (h₁.add h₂).congr' ?_
  filter_upwards [eventually_memLp_innerTrace hF, eventually_memLp_innerTrace hG] with t ht1 ht2
  rw [← boundaryL2_add ht1 ht2]
  rfl

/-- Interior normal boundary values scale, for functions continuous on `Ω⁺`. -/
theorem HasInnerBoundaryValue.const_smul_of_continuousOn {F : EuclideanPoint (n + 1) → 𝔸}
    {g : HypersurfaceL2 D} (hF : ContinuousOn (cliffordCoordinates F) (domainInner D))
    (h : HasInnerBoundaryValue D F g) (c : ℝ) : HasInnerBoundaryValue D (c • F) (c • g) := by
  refine (h.const_smul c).congr' ?_
  filter_upwards [eventually_memLp_innerTrace hF] with t ht
  rw [← boundaryL2_smul c ht]
  rfl

variable (D) in
/-- **The harmonic Hardy space `ℋ₂(Ω⁺)`** [BDeS08, Remark 9.4]: the functions harmonic in `Ω⁺`
(their coordinates, on the inner product model, `HarmonicOnNhd`) with an interior normal boundary
value in `L²(∂Ω)` (the `L²` limit of the traces on the inner parallel surfaces). -/
def harmonicHardyInner : Submodule ℝ (EuclideanPoint (n + 1) → 𝔸) where
  carrier := {F | HarmonicOnNhd (cliffordCoordinatesL2 F) D.inner ∧
    ∃ h, HasInnerBoundaryValue D F h}
  zero_mem' := ⟨by
    have : cliffordCoordinatesL2 (0 : EuclideanPoint (n + 1) → 𝔸) = fun _ => 0 :=
      funext fun y => by simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [this]
    exact harmonicOnNhd_const 0, 0, hasInnerBoundaryValue_zero⟩
  add_mem' := by
    rintro F G ⟨hF, h₁, hh₁⟩ ⟨hG, h₂, hh₂⟩
    refine ⟨by rw [cliffordCoordinatesL2_add]; exact hF.add hG, h₁ + h₂, ?_⟩
    exact hh₁.add_of_continuousOn (continuousOn_cliffordCoordinates_of_harmonicOnNhd hF)
      (continuousOn_cliffordCoordinates_of_harmonicOnNhd hG) hh₂
  smul_mem' := by
    rintro c F ⟨hF, h, hh⟩
    refine ⟨by rw [cliffordCoordinatesL2_smul]; exact hF.const_smul, c • h, ?_⟩
    exact hh.const_smul_of_continuousOn (continuousOn_cliffordCoordinates_of_harmonicOnNhd hF) c

/-- **`H₂(Ω⁺) ⊆ ℋ₂(Ω⁺)`** [BDeS08, Remark 9.4]: monogenic functions are harmonic. -/
theorem hardyDomainInner_le_harmonicHardyInner : hardyDomainInner D ≤ harmonicHardyInner D := by
  rintro F ⟨hFm, h, hh⟩
  refine ⟨?_, h, hh⟩
  have := hFm.harmonicOnNhd (isOpen_domainInner D)
  rwa [preimage_domainInner] at this

/-- **The boundary-value map is injective on `H₂(Ω⁺)`**: a function of `H₂(Ω⁺)` with interior
normal boundary value `0` vanishes in `Ω⁺` (Cauchy's formula `F = C[0]`). -/
theorem eqOn_zero_of_mem_hardyDomainInner {F : EuclideanPoint (n + 1) → 𝔸}
    (hF : F ∈ hardyDomainInner D) (h0 : HasInnerBoundaryValue D F 0) :
    EqOn F 0 (domainInner D) := fun x hx => by
  rw [h0.eq_hypersurfaceCauchyL2 hF.1 hx, Pi.zero_apply,
    hypersurfaceCauchyL2_zero (notMem_domainBoundary_of_mem_domainInner D hx)]

/-- **The boundary values of `H₂(Ω⁺)` are exactly `H₂⁺(∂Ω)`** [BDeS08, §5 and Remark 9.4]. -/
theorem setOf_hasInnerBoundaryValue_hardyDomainInner (hn : 2 ≤ n + 1) :
    {h | ∃ F ∈ hardyDomainInner D, HasInnerBoundaryValue D F h} = hardyPlusBoundary D := by
  ext h
  refine ⟨fun ⟨F, hF, hh⟩ => hh.mem_hardyPlusBoundary hn hF.1, fun hh => ?_⟩
  exact ⟨_, hypersurfaceCauchyL2_mem_hardyDomainInner hn h,
    hasInnerBoundaryValue_of_mem_hardyPlusBoundary hn hh⟩

/-- **`H₂(Ω⁺)` is closed, through its boundary values** [BDeS08, Remark 9.4]: the boundary values
of `H₂(Ω⁺)` form the closed subspace `H₂⁺(∂Ω)` of `L²(∂Ω)`. -/
theorem isClosed_setOf_hasInnerBoundaryValue_hardyDomainInner (hn : 2 ≤ n + 1) :
    IsClosed {h : HypersurfaceL2 D | ∃ F ∈ hardyDomainInner D, HasInnerBoundaryValue D F h} := by
  rw [setOf_hasInnerBoundaryValue_hardyDomainInner hn]
  exact Submodule.isClosed_topologicalClosure _

/-- **`H₂(Ω⁺)` inside `ℋ₂(Ω⁺)`, modulo null boundary values**: a function `F ∈ ℋ₂(Ω⁺)` whose
boundary value `h` lies in `H₂⁺(∂Ω)` (the closure of the boundary values of `H₂(Ω⁺)`) is, in `Ω⁺`,
`C[h] + K` with `C[h] ∈ H₂(Ω⁺)` and `K ∈ ℋ₂(Ω⁺)` of boundary value `0`. -/
theorem exists_eqOn_add_of_mem_harmonicHardyInner (hn : 2 ≤ n + 1)
    {F : EuclideanPoint (n + 1) → 𝔸} (hF : F ∈ harmonicHardyInner D) {h : HypersurfaceL2 D}
    (hh : HasInnerBoundaryValue D F h) (hplus : h ∈ hardyPlusBoundary D) :
    ∃ K ∈ harmonicHardyInner D, HasInnerBoundaryValue D K 0 ∧
      F = hypersurfaceCauchyL2 D h + K := by
  have hC := hardyDomainInner_le_harmonicHardyInner (hypersurfaceCauchyL2_mem_hardyDomainInner hn h)
  refine ⟨F - hypersurfaceCauchyL2 D h, Submodule.sub_mem _ hF hC, ?_, by abel⟩
  have hc := continuousOn_cliffordCoordinates_of_harmonicOnNhd hF.1
  have hc' := continuousOn_cliffordCoordinates_of_harmonicOnNhd hC.1
  have h2 := (hasInnerBoundaryValue_of_mem_hardyPlusBoundary hn hplus).const_smul_of_continuousOn
    hc' (-1)
  have h3 := hh.add_of_continuousOn hc ((continuousOn_cliffordCoordinates_of_harmonicOnNhd
    ((harmonicHardyInner D).smul_mem (-1) hC).1)) h2
  simp only [neg_one_smul, add_neg_cancel] at h3
  rwa [sub_eq_add_neg]

end HarmonicHardy

end CliffordAnalysis
