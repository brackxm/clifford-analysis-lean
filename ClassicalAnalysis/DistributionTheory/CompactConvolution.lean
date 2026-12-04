/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.TestTranslates

/-!
# The convolution of distributions, one of them with compact support

For distributions `S` (real) and `T` (with values in a normed space `F`) on a finite-dimensional
real space `E`, at least one of them with compact support,
`⟨S ∗ T, φ⟩ = ⟨T_y, ⟨S_x, φ(x + y)⟩⟩` [Sch66, VI §3, Théorème VII, p. 157; DB79, Definition 2.2]:
the inner function `y ↦ ⟨S, φ(· + y)⟩` is smooth (`contDiff_translateApply`); it is a test function
when `S` has compact support, and when `T` has compact support `T` is applied to it after a
cut-off `χ` equal to `1` near the support of `T` (`distConv_apply_of_cutoff`, independent of `χ`).

* `convTest`, `cutoffConvTest` — `φ ↦ ⟨S, φ(· + y)⟩` and `φ ↦ χ(y)⟨S, φ(· + y)⟩` as continuous
  linear maps of test functions;
* `distConv` — `S ∗ T`; `distConv_apply_of_cutoff`, `distConv_apply_of_isCompact_left` — the two
  readings of the definition, which agree when both supports are compact;
* linearity (`distConv_add_left`, `distConv_smul_left`, `distConv_add_right`,
  `distConv_smul_right`, `distConv_mapCLM`), **derivatives**
  `∂(S ∗ T) = ∂S ∗ T = S ∗ ∂T` (`lineDerivCLM_distConv`, `distConv_lineDerivCLM`), **the identity**
  `δ ∗ T = T`, `S ∗ (δ c) = S c` (`distConv_delta_left`, `distConv_delta_right`), **the support**
  `supp(S ∗ T) ⊆ supp S + supp T` (`dsupport_distConv_subset`), **associativity**
  `(S ∗ T) ∗ U = S ∗ (T ∗ U)` for `T`, `U` with compact support (`distConv_assoc`), **limits**
  in the second argument with supports in a fixed compact set (`tendsto_distConv`);
* **functions**: for `f` locally integrable and `g` integrable with compact support,
  `f ∗ g` as distributions is the distribution of the function `f ∗ g` (`distConv_ofFun`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopologicalSpace MeasureTheory
open scoped Distributions ContDiff Pointwise

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- A distribution from a continuous linear map of test functions. -/
def distributionOfCLM (L : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] F) : 𝓓'((⊤ : Opens E), F) where
  toLinearMap := L.toLinearMap
  cont := L.cont

omit [FiniteDimensional ℝ E] in
@[simp]
theorem distributionOfCLM_apply (L : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    distributionOfCLM L φ = L φ := rfl

/-- `T ∘ Φ`. -/
def distComp (T : 𝓓'((⊤ : Opens E), F)) (Φ : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ)) :
    𝓓'((⊤ : Opens E), F) where
  toFun φ := T (Φ φ)
  map_add' φ ψ := by simp
  map_smul' c φ := by simp
  cont := T.continuous.comp Φ.continuous

omit [FiniteDimensional ℝ E] in
@[simp]
theorem distComp_apply (T : 𝓓'((⊤ : Opens E), F))
    (Φ : 𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    distComp T Φ φ = T (Φ φ) := rfl

/-! ## Supports -/

omit [FiniteDimensional ℝ E] in
theorem dsupport_mapCLM_subset (A : F →L[ℝ] F') (T : 𝓓'((⊤ : Opens E), F)) :
    Distribution.dsupport (Distribution.mapCLM A T) ⊆ Distribution.dsupport T := by
  intro x hx
  by_contra h
  obtain ⟨s, hv, ho, hxs⟩ := (Distribution.notMem_dsupport_iff x).1 h
  refine (Distribution.notMem_dsupport_iff x).2 ⟨s, fun φ hφ => ?_, ho, hxs⟩ hx
  change A (T φ) = 0
  rw [hv φ hφ, map_zero]

omit [FiniteDimensional ℝ E] in
theorem dsupport_lineDerivCLM_subset (v : E) (T : 𝓓'((⊤ : Opens E), F)) :
    Distribution.dsupport (Distribution.lineDerivCLM v T : 𝓓'((⊤ : Opens E), F)) ⊆
      Distribution.dsupport T :=
  Distribution.dsupport_subset_dsupport fun s _ hs φ hφ => by
    rw [Distribution.lineDerivCLM_apply, hs _ ((tsupport_lineDerivCLM_subset φ v).trans hφ),
      neg_zero]

omit [FiniteDimensional ℝ E] in
theorem dsupport_add_subset (T₁ T₂ : 𝓓'((⊤ : Opens E), F)) :
    Distribution.dsupport (T₁ + T₂) ⊆ Distribution.dsupport T₁ ∪ Distribution.dsupport T₂ := by
  intro x hx
  by_contra h
  simp only [mem_union, not_or] at h
  obtain ⟨s₁, hv₁, ho₁, hx₁⟩ := (Distribution.notMem_dsupport_iff x).1 h.1
  obtain ⟨s₂, hv₂, ho₂, hx₂⟩ := (Distribution.notMem_dsupport_iff x).1 h.2
  refine (Distribution.notMem_dsupport_iff x).2 ⟨s₁ ∩ s₂, fun φ hφ => ?_, ho₁.inter ho₂,
    ⟨hx₁, hx₂⟩⟩ hx
  change T₁ φ + T₂ φ = 0
  rw [hv₁ φ (hφ.trans inter_subset_left), hv₂ φ (hφ.trans inter_subset_right), add_zero]

omit [FiniteDimensional ℝ E] in
theorem isCompact_dsupport_of_subset {T : 𝓓'((⊤ : Opens E), F)} {T' : 𝓓'((⊤ : Opens E), F')}
    (hT : IsCompact (Distribution.dsupport T))
    (h : Distribution.dsupport T' ⊆ Distribution.dsupport T) :
    IsCompact (Distribution.dsupport T') :=
  hT.of_isClosed_subset Distribution.isClosed_dsupport h

/-! ## The inner function as a test function -/

variable (S : 𝓓'((⊤ : Opens E), ℝ))

theorem hasCompactSupport_translateApply (hS : IsCompact (Distribution.dsupport S))
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    HasCompactSupport (translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ) :=
  HasCompactSupport.intro' (isCompact_sub φ.hasCompactSupport.isCompact hS)
    (by rw [sub_eq_add_neg]
        exact (Distribution.isClosed_dsupport (f := ⇑S)).neg.add_left_of_isCompact
          φ.hasCompactSupport.isCompact)
    fun y hy => by
      by_contra h
      exact hy (support_translateApply_subset _ φ h)

/-- `y ↦ ⟨S, φ(· + y)⟩` as a test function, `S` with compact support. -/
def translateTest (hS : IsCompact (Distribution.dsupport S)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    𝓓((⊤ : Opens E), ℝ) :=
  ⟨translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ,
    contDiff_translateApply _ S.continuous φ, hasCompactSupport_translateApply S hS φ,
    subset_univ _⟩

@[simp]
theorem translateTest_apply (hS : IsCompact (Distribution.dsupport S)) (φ : 𝓓((⊤ : Opens E), ℝ))
    (y : E) : translateTest S hS φ y = S (testTranslate y φ) := rfl

/-- `y ↦ χ(y) ⟨S, φ(· + y)⟩` as a test function. -/
def cutoffTranslateTest (χ φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun y => χ y * translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ y,
    χ.contDiff.mul (contDiff_translateApply _ S.continuous φ), χ.hasCompactSupport.mul_right,
    subset_univ _⟩

@[simp]
theorem cutoffTranslateTest_apply (χ φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    cutoffTranslateTest S χ φ y = χ y * S (testTranslate y φ) := rfl

/-- **`φ ↦ ⟨S, φ(· + y)⟩`** for `S` with compact support, a continuous linear map of test
functions. -/
def convTest (hS : IsCompact (Distribution.dsupport S)) :
    𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
  let L : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
    { toFun := translateTest S hS
      map_add' := fun φ ψ => by ext y; simp [testTranslate_add]
      map_smul' := fun c φ => by ext y; simp [testTranslate_smul] }
  { toLinearMap := L
    cont := by
      refine testFunction_continuous_of_bound L fun K hK _ => ?_
      set Y := K - Distribution.dsupport S
      have hY : IsCompact Y := isCompact_sub hK hS
      have hYc : IsClosed Y := hY.isClosed
      refine ⟨Y, hY, subset_univ _, fun φ hφ => ?_, fun i => ?_⟩
      · refine closure_minimal ?_ hYc
        refine (support_translateApply_subset _ φ).trans ?_
        exact Set.sub_subset_sub_right hφ
      · obtain ⟨N, C, hC0, hC⟩ := norm_iteratedFDeriv_translateApply_le
          (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) S.continuous hK hY
        refine ⟨N + i, C, fun φ hφ M hM hφM y => ?_⟩
        by_cases hy : y ∈ Y
        · exact hC i φ hφ M hM hφM y hy
        · have hsupp : y ∉ tsupport (iteratedFDeriv ℝ i (L φ)) := fun h' => hy <|
            closure_minimal ((support_translateApply_subset _ φ).trans
              (Set.sub_subset_sub_right hφ)) hYc (tsupport_iteratedFDeriv_subset i h')
          rw [image_eq_zero_of_notMem_tsupport hsupp, norm_zero]
          exact mul_nonneg hC0 hM }

@[simp]
theorem convTest_apply (hS : IsCompact (Distribution.dsupport S)) (φ : 𝓓((⊤ : Opens E), ℝ))
    (y : E) : convTest S hS φ y = S (testTranslate y φ) := rfl

/-- **`φ ↦ χ(y) ⟨S, φ(· + y)⟩`**, a continuous linear map of test functions. -/
def cutoffConvTest (χ : 𝓓((⊤ : Opens E), ℝ)) :
    𝓓((⊤ : Opens E), ℝ) →L[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
  let L : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] 𝓓((⊤ : Opens E), ℝ) :=
    { toFun := cutoffTranslateTest S χ
      map_add' := fun φ ψ => by ext y; simp [testTranslate_add, mul_add]
      map_smul' := fun c φ => by ext y; simp [testTranslate_smul]; ring }
  { toLinearMap := L
    cont := by
      refine testFunction_continuous_of_bound L fun K hK _ => ?_
      set Y := tsupport χ
      have hY : IsCompact Y := χ.hasCompactSupport.isCompact
      refine ⟨Y, hY, subset_univ _, fun φ _ => tsupport_mul_subset_left, fun i => ?_⟩
      obtain ⟨N, C, hC0, hC⟩ := norm_iteratedFDeriv_translateApply_le
        (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) S.continuous hK hY
      have hχb : ∀ l : ℕ, ∃ B, 0 ≤ B ∧ ∀ y, ‖iteratedFDeriv ℝ l χ y‖ ≤ B := fun l => by
        obtain ⟨B, hB⟩ := (χ.contDiff.continuous_iteratedFDeriv (m := l)
          (by exact_mod_cast le_top)).bounded_above_of_compact_support
          (χ.hasCompactSupport.iteratedFDeriv l)
        exact ⟨max B 0, le_max_right _ _, fun y => (hB y).trans (le_max_left _ _)⟩
      choose B hB0 hB using hχb
      refine ⟨N + i, ∑ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * (B l * C), fun φ hφ M hM hφM y => ?_⟩
      have hg := contDiff_translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) S.continuous φ
      change ‖iteratedFDeriv ℝ i (fun y => χ y *
        translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ y) y‖ ≤ _
      refine (norm_iteratedFDeriv_mul_le (N := ∞) χ.contDiff hg y
        (by exact_mod_cast le_top) (𝕜 := ℝ) (A := ℝ)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun l hl => ?_
      have key : ‖iteratedFDeriv ℝ l χ y‖ *
          ‖iteratedFDeriv ℝ (i - l) (translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ) y‖ ≤
            B l * C * M := by
        by_cases hy : y ∈ Y
        · have h2 := hC (i - l) φ hφ M hM (fun j hj x => hφM j (by
              have := Finset.mem_range.1 hl; omega) x) y hy
          calc _ ≤ B l * (C * M) := mul_le_mul (hB l y) h2 (norm_nonneg _) (hB0 l)
            _ = B l * C * M := by ring
        · have : iteratedFDeriv ℝ l χ y = 0 :=
            image_eq_zero_of_notMem_tsupport fun h' => hy (tsupport_iteratedFDeriv_subset l h')
          rw [this, norm_zero, zero_mul]
          exact mul_nonneg (mul_nonneg (hB0 l) hC0) hM
      have hc : (0 : ℝ) ≤ (i.choose l : ℝ) := Nat.cast_nonneg _
      calc (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l χ y‖ *
            ‖iteratedFDeriv ℝ (i - l) (translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ) y‖
          = (i.choose l : ℝ) * (‖iteratedFDeriv ℝ l χ y‖ *
            ‖iteratedFDeriv ℝ (i - l) (translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ) y‖) :=
            by ring
        _ ≤ (i.choose l : ℝ) * (B l * C * M) := mul_le_mul_of_nonneg_left key hc
        _ = (i.choose l : ℝ) * (B l * C) * M := by ring }

@[simp]
theorem cutoffConvTest_apply (χ φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    cutoffConvTest S χ φ y = χ y * S (testTranslate y φ) := rfl


/-! ## The convolution -/

/-- A test function equal to `1` on an open neighbourhood of a compact set. -/
theorem exists_cutoff_nhds {K : Set E} (hK : IsCompact K) :
    ∃ χ : 𝓓((⊤ : Opens E), ℝ), ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1 := by
  obtain ⟨χ, -, hV, -⟩ := exists_testCutoff (Ω := ⊤) hK isOpen_univ (subset_univ K) (by simp)
  exact ⟨χ, hV⟩

/-- The chosen cut-off of a compact set. -/
def compactCutoff {K : Set E} (hK : IsCompact K) : 𝓓((⊤ : Opens E), ℝ) :=
  (exists_cutoff_nhds hK).choose

theorem compactCutoff_spec {K : Set E} (hK : IsCompact K) :
    ∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, compactCutoff hK x = 1 :=
  (exists_cutoff_nhds hK).choose_spec

/-- **The convolution** `⟨S ∗ T, φ⟩ = ⟨T_y, ⟨S_x, φ(x + y)⟩⟩` of a real distribution `S` and an
`F`-valued distribution `T`, one of them with compact support (and `0` otherwise): if `T` has
compact support it is applied to `y ↦ χ(y)⟨S, φ(· + y)⟩`, `χ` a cut-off of its support; else, if
`S` has compact support, to the test function `y ↦ ⟨S, φ(· + y)⟩`. -/
@[no_expose] def distConv (T : 𝓓'((⊤ : Opens E), F)) : 𝓓'((⊤ : Opens E), F) :=
  open scoped Classical in
  if hT : IsCompact (Distribution.dsupport T) then
    distComp T (cutoffConvTest S (compactCutoff hT))
  else if hS : IsCompact (Distribution.dsupport S) then distComp T (convTest S hS) else 0

/-- **`S ∗ T` for `T` with compact support**, through any cut-off `χ` equal to `1` on an open
set containing the support of `T`. -/
theorem distConv_apply_of_cutoff {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) {χ : 𝓓((⊤ : Opens E), ℝ)} {V : Set E}
    (hV : IsOpen V) (hTV : Distribution.dsupport T ⊆ V) (hχ : ∀ x ∈ V, χ x = 1)
    (φ : 𝓓((⊤ : Opens E), ℝ)) : distConv S T φ = T (cutoffConvTest S χ φ) := by
  simp only [distConv, hT, dite_true, distComp_apply]
  obtain ⟨V', hV', hTV', hχ'⟩ := compactCutoff_spec hT
  refine apply_eq_of_eqOn_nhds (T : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) (hV'.inter hV)
    (subset_inter hTV' hTV) fun x hx => ?_
  simp [hχ x hx.2, hχ' x hx.1]

/-- **`S ∗ T` for `S` with compact support**: `⟨S ∗ T, φ⟩ = ⟨T, y ↦ ⟨S, φ(· + y)⟩⟩`. -/
theorem distConv_apply_of_isCompact_left (hS : IsCompact (Distribution.dsupport S))
    (T : 𝓓'((⊤ : Opens E), F)) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    distConv S T φ = T (convTest S hS φ) := by
  by_cases hT : IsCompact (Distribution.dsupport T)
  · obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
    rw [distConv_apply_of_cutoff S hT hV hTV hχ]
    exact apply_eq_of_eqOn_nhds (T : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) hV hTV fun x hx => by
      simp [hχ x hx]
  · simp only [distConv, hT, hS, dite_true, dite_false, distComp_apply]

/-! ## Linearity -/

theorem cutoffConvTest_add_left (S₁ S₂ : 𝓓'((⊤ : Opens E), ℝ)) (χ φ : 𝓓((⊤ : Opens E), ℝ)) :
    cutoffConvTest (S₁ + S₂) χ φ = cutoffConvTest S₁ χ φ + cutoffConvTest S₂ χ φ := by
  ext y; simp [mul_add]

theorem cutoffConvTest_smul_left (c : ℝ) (χ φ : 𝓓((⊤ : Opens E), ℝ)) :
    cutoffConvTest (c • S) χ φ = c • cutoffConvTest S χ φ := by
  ext y; simp; ring

theorem distConv_add_left (S₁ S₂ : 𝓓'((⊤ : Opens E), ℝ)) {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) :
    distConv (S₁ + S₂) T = distConv S₁ T + distConv S₂ T := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  ext φ
  rw [add_apply, distConv_apply_of_cutoff _ hT hV hTV hχ,
    distConv_apply_of_cutoff _ hT hV hTV hχ, distConv_apply_of_cutoff _ hT hV hTV hχ,
    cutoffConvTest_add_left, map_add]

theorem distConv_smul_left (c : ℝ) {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) : distConv (c • S) T = c • distConv S T := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  ext φ
  rw [smul_apply, distConv_apply_of_cutoff _ hT hV hTV hχ,
    distConv_apply_of_cutoff _ hT hV hTV hχ, cutoffConvTest_smul_left, map_smul]

omit [FiniteDimensional ℝ E] in
theorem isCompact_dsupport_add {T₁ T₂ : 𝓓'((⊤ : Opens E), F)}
    (h₁ : IsCompact (Distribution.dsupport T₁)) (h₂ : IsCompact (Distribution.dsupport T₂)) :
    IsCompact (Distribution.dsupport (T₁ + T₂)) :=
  (h₁.union h₂).of_isClosed_subset Distribution.isClosed_dsupport (dsupport_add_subset T₁ T₂)

theorem distConv_add_right {T₁ T₂ : 𝓓'((⊤ : Opens E), F)}
    (h₁ : IsCompact (Distribution.dsupport T₁)) (h₂ : IsCompact (Distribution.dsupport T₂)) :
    distConv S (T₁ + T₂) = distConv S T₁ + distConv S T₂ := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec (h₁.union h₂)
  ext φ
  rw [add_apply,
    distConv_apply_of_cutoff S (isCompact_dsupport_add h₁ h₂) hV
      ((dsupport_add_subset T₁ T₂).trans hTV) hχ,
    distConv_apply_of_cutoff S h₁ hV (subset_union_left.trans hTV) hχ,
    distConv_apply_of_cutoff S h₂ hV (subset_union_right.trans hTV) hχ]
  rfl

omit [FiniteDimensional ℝ E] in
theorem dsupport_smul_subset (c : ℝ) (T : 𝓓'((⊤ : Opens E), F)) :
    Distribution.dsupport (c • T) ⊆ Distribution.dsupport T := by
  intro x hx
  by_contra h
  obtain ⟨s, hv, ho, hxs⟩ := (Distribution.notMem_dsupport_iff x).1 h
  refine (Distribution.notMem_dsupport_iff x).2 ⟨s, fun φ hφ => ?_, ho, hxs⟩ hx
  change c • T φ = 0
  rw [hv φ hφ, smul_zero]

theorem distConv_smul_right (c : ℝ) {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) : distConv S (c • T) = c • distConv S T := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  ext φ
  rw [smul_apply,
    distConv_apply_of_cutoff S (isCompact_dsupport_of_subset hT (dsupport_smul_subset c T)) hV
      ((dsupport_smul_subset c T).trans hTV) hχ, distConv_apply_of_cutoff S hT hV hTV hχ]
  rfl

omit [FiniteDimensional ℝ E] in
theorem isCompact_dsupport_sub {T₁ T₂ : 𝓓'((⊤ : Opens E), F)}
    (h₁ : IsCompact (Distribution.dsupport T₁)) (h₂ : IsCompact (Distribution.dsupport T₂)) :
    IsCompact (Distribution.dsupport (T₁ - T₂)) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ T₂]
  exact isCompact_dsupport_add h₁ (isCompact_dsupport_of_subset h₂ (dsupport_smul_subset _ _))

theorem distConv_sub_right {T₁ T₂ : 𝓓'((⊤ : Opens E), F)}
    (h₁ : IsCompact (Distribution.dsupport T₁)) (h₂ : IsCompact (Distribution.dsupport T₂)) :
    distConv S (T₁ - T₂) = distConv S T₁ - distConv S T₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ T₂,
    distConv_add_right S h₁ (isCompact_dsupport_of_subset h₂ (dsupport_smul_subset _ _)),
    distConv_smul_right S _ h₂, neg_one_smul, ← sub_eq_add_neg]

theorem distConv_mapCLM (A : F →L[ℝ] F') {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) :
    distConv S (Distribution.mapCLM A T) = Distribution.mapCLM A (distConv S T) := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  ext φ
  rw [Distribution.mapCLM_apply,
    distConv_apply_of_cutoff S (T := Distribution.mapCLM A T)
      (isCompact_dsupport_of_subset hT (dsupport_mapCLM_subset A T)) hV
      ((dsupport_mapCLM_subset A T).trans hTV) hχ, distConv_apply_of_cutoff S hT hV hTV hχ]
  rfl

theorem distConv_zero_left {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) : distConv 0 T = 0 := by
  have := distConv_smul_left (0 : 𝓓'((⊤ : Opens E), ℝ)) 0 hT
  rwa [zero_smul, zero_smul] at this

theorem distConv_finsetSum_left {ι : Type*} (s : Finset ι) (S' : ι → 𝓓'((⊤ : Opens E), ℝ))
    {T : 𝓓'((⊤ : Opens E), F)} (hT : IsCompact (Distribution.dsupport T)) :
    distConv (∑ i ∈ s, S' i) T = ∑ i ∈ s, distConv (S' i) T := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [distConv_zero_left hT]
  | insert a s ha ih => rw [Finset.sum_insert ha, distConv_add_left _ _ hT, ih,
      Finset.sum_insert ha]

/-! ## Derivatives -/

/-- **`∂(S ∗ T) = ∂S ∗ T`** for `T` with compact support. -/
theorem lineDerivCLM_distConv (v : E) {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) :
    (Distribution.lineDerivCLM v : 𝓓'((⊤ : Opens E), F) →L[ℝ] 𝓓'((⊤ : Opens E), F))
        (distConv S T) =
      distConv ((Distribution.lineDerivCLM v : 𝓓'((⊤ : Opens E), ℝ) →L[ℝ] 𝓓'((⊤ : Opens E), ℝ))
        S) T := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  ext φ
  rw [Distribution.lineDerivCLM_apply, distConv_apply_of_cutoff S hT hV hTV hχ,
    distConv_apply_of_cutoff _ hT hV hTV hχ, ← map_neg]
  congr 1
  ext y
  simp [Distribution.lineDerivCLM_apply, testTranslate_lineDeriv]

/-- `∂ᵥ(χ ⟨S, φ(· + ·)⟩) = ∂ᵥχ ⟨S, φ(· + ·)⟩ + χ ⟨S, ∂ᵥφ(· + ·)⟩`. -/
theorem lineDerivCLM_cutoffConvTest (v : E) (χ φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    (TestFunction.lineDerivCLM ℝ v (cutoffConvTest S χ φ) : 𝓓((⊤ : Opens E), ℝ)) y =
      fderiv ℝ χ y v * S (testTranslate y φ) +
        χ y * S (testTranslate y (TestFunction.lineDerivCLM ℝ v φ)) := by
  rw [lineDerivCLM_apply_eq]
  have hg := (contDiff_translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) S.continuous
    φ).differentiable (by simp) y
  have hχd := (χ.contDiff.differentiable (by simp)) y
  change fderiv ℝ (fun y => χ y * translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) φ y) y v = _
  rw [fderiv_fun_mul hχd hg, add_apply, smul_apply,
    smul_apply, fderiv_translateApply_apply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) S.continuous, smul_eq_mul,
    smul_eq_mul]
  simp only [translateApply]
  change χ y * S (testTranslate y (TestFunction.lineDerivCLM ℝ v φ)) +
    S (testTranslate y φ) * fderiv ℝ χ y v = _
  ring

/-- **`S ∗ ∂T = ∂S ∗ T`** for `T` with compact support: differentiation under the distribution
sign, the derivative of the cut-off vanishing near the support of `T`. -/
theorem distConv_lineDerivCLM (v : E) {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) :
    distConv S ((Distribution.lineDerivCLM v : 𝓓'((⊤ : Opens E), F) →L[ℝ] 𝓓'((⊤ : Opens E), F))
        T) =
      distConv ((Distribution.lineDerivCLM v : 𝓓'((⊤ : Opens E), ℝ) →L[ℝ] 𝓓'((⊤ : Opens E), ℝ))
        S) T := by
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  set χ := compactCutoff hT
  have hsub := dsupport_lineDerivCLM_subset v T
  ext φ
  rw [distConv_apply_of_cutoff S (isCompact_dsupport_of_subset hT hsub) hV (hsub.trans hTV) hχ,
    distConv_apply_of_cutoff _ hT hV hTV hχ, Distribution.lineDerivCLM_apply, ← map_neg]
  refine apply_eq_of_eqOn_nhds (T : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) hV hTV fun y hy => ?_
  have hd : fderiv ℝ χ y = 0 := by
    have : (χ : E → ℝ) =ᶠ[𝓝 y] fun _ => 1 :=
      Filter.eventually_of_mem (hV.mem_nhds hy) fun x hx => hχ x hx
    rw [this.fderiv_eq, fderiv_const_apply]
  change -(TestFunction.lineDerivCLM ℝ v (cutoffConvTest S χ φ) : 𝓓((⊤ : Opens E), ℝ)) y = _
  rw [lineDerivCLM_cutoffConvTest, hd]
  simp [Distribution.lineDerivCLM_apply, testTranslate_lineDeriv]

/-! ## The identity -/

theorem dsupport_delta_zero :
    Distribution.dsupport (Distribution.delta (0 : E) : 𝓓'((⊤ : Opens E), ℝ)) = {0} :=
  Distribution.dsupport_delta 0 (mem_univ _)

theorem isCompact_dsupport_delta :
    IsCompact (Distribution.dsupport (Distribution.delta (0 : E) : 𝓓'((⊤ : Opens E), ℝ))) := by
  rw [dsupport_delta_zero]; exact isCompact_singleton

/-- **`δ ∗ T = T`**. -/
theorem distConv_delta_left (T : 𝓓'((⊤ : Opens E), F)) :
    distConv (Distribution.delta (0 : E)) T = T := by
  have hδ : IsCompact (Distribution.dsupport (Distribution.delta (0 : E) :
      𝓓'((⊤ : Opens E), ℝ))) := by rw [dsupport_delta_zero]; exact isCompact_singleton
  ext φ
  rw [distConv_apply_of_isCompact_left _ hδ]
  congr 1
  ext y
  simp

/-- **`S ∗ (δ c) = S c`**. -/
theorem distConv_delta_right (c : F) :
    distConv S (Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ c)
      (Distribution.delta (0 : E))) =
      Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ c) S := by
  have hsub := dsupport_mapCLM_subset (E := E) (ContinuousLinearMap.toSpanSingleton ℝ c)
    (Distribution.delta (0 : E))
  rw [dsupport_delta_zero] at hsub
  have hK : IsCompact (Distribution.dsupport (Distribution.mapCLM
      (ContinuousLinearMap.toSpanSingleton ℝ c) (Distribution.delta (0 : E) :
        𝓓'((⊤ : Opens E), ℝ)))) := isCompact_singleton.of_isClosed_subset
    Distribution.isClosed_dsupport hsub
  obtain ⟨V, hV, h0V, hχ⟩ := compactCutoff_spec (isCompact_singleton (x := (0 : E)))
  ext φ
  rw [distConv_apply_of_cutoff S hK hV (hsub.trans h0V) hχ]
  simp [hχ 0 (h0V rfl), testTranslate_zero]

/-! ## The support -/

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem isClosed_sub_of_isCompact {K A : Set E} (hK : IsCompact K) (hA : IsClosed A) :
    IsClosed (K - A) := by
  rw [sub_eq_add_neg]
  exact hA.neg.add_left_of_isCompact hK

/-- **`supp(S ∗ T) ⊆ supp S + supp T`** for `T` with compact support. -/
theorem dsupport_distConv_subset {T : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) :
    Distribution.dsupport (distConv S T) ⊆ Distribution.dsupport S + Distribution.dsupport T := by
  have hcl : IsClosed (Distribution.dsupport S + Distribution.dsupport T) :=
    Distribution.isClosed_dsupport.add_right_of_isCompact hT
  intro x hx
  by_contra h
  refine (Distribution.notMem_dsupport_iff x).2 ⟨_, fun φ hφ => ?_, hcl.isOpen_compl, h⟩ hx
  -- the inner function vanishes near `supp T`
  set W := (tsupport φ - Distribution.dsupport S)ᶜ
  have hW : IsOpen W := (isClosed_sub_of_isCompact φ.hasCompactSupport.isCompact
    Distribution.isClosed_dsupport).isOpen_compl
  have hTW : Distribution.dsupport T ⊆ W := by
    rintro y hy ⟨a, ha, b, hb, rfl⟩
    exact hφ ha ⟨b, hb, a - b, hy, add_sub_cancel b a⟩
  obtain ⟨V, hV, hTV, hχ⟩ := compactCutoff_spec hT
  rw [distConv_apply_of_cutoff S hT hV hTV hχ]
  rw [show T (cutoffConvTest S (compactCutoff hT) φ) = T 0 from
    apply_eq_of_eqOn_nhds (T : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) hW hTW fun y hy => ?_, map_zero]
  have : S (testTranslate y φ) = 0 := by
    refine isVanishingOn_compl_dsupport (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ) _ fun x hx hxS => hy ?_
    rw [tsupport_testTranslate] at hx
    exact ⟨x + y, hx, x, hxS, add_sub_cancel_left x y⟩
  simp [this]



theorem isCompact_dsupport_distConv {T : 𝓓'((⊤ : Opens E), F)}
    (hS : IsCompact (Distribution.dsupport S)) (hT : IsCompact (Distribution.dsupport T)) :
    IsCompact (Distribution.dsupport (distConv S T)) :=
  (hS.add hT).of_isClosed_subset Distribution.isClosed_dsupport (dsupport_distConv_subset S hT)

/-! ## Associativity -/

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
/-- Thickenings of two compact sets whose sum lies in an open set, with sum in it. -/
theorem exists_thickening_add_subset {A B V : Set E} (hA : IsCompact A) (hB : IsCompact B)
    (hV : IsOpen V) (h : A + B ⊆ V) : ∃ δ > 0, thickening δ A + thickening δ B ⊆ V := by
  obtain ⟨ε, hε, hεV⟩ := (hA.add hB).exists_thickening_subset_open hV h
  refine ⟨ε / 2, half_pos hε, ?_⟩
  rintro _ ⟨a', ha', b', hb', rfl⟩
  rw [mem_thickening_iff] at ha' hb'
  obtain ⟨a, ha, hda⟩ := ha'
  obtain ⟨b, hb, hdb⟩ := hb'
  refine hεV (mem_thickening_iff.2 ⟨a + b, ⟨a, ha, b, hb, rfl⟩, ?_⟩)
  calc dist (a' + b') (a + b) ≤ dist a' a + dist b' b := dist_add_add_le _ _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add hda hdb
    _ = ε := add_halves ε

/-- **Associativity** `(S ∗ T) ∗ U = S ∗ (T ∗ U)` for `T`, `U` with compact support: both sides
are `⟨U_z, ⟨T_y, ⟨S_x, φ(x + y + z)⟩⟩⟩`, the cut-offs equal to `1` near the supports. -/
theorem distConv_assoc (T : 𝓓'((⊤ : Opens E), ℝ)) {U : 𝓓'((⊤ : Opens E), F)}
    (hT : IsCompact (Distribution.dsupport T)) (hU : IsCompact (Distribution.dsupport U)) :
    distConv (distConv S T) U = distConv S (distConv T U) := by
  have hTU : IsCompact (Distribution.dsupport (distConv T U)) :=
    (hT.add hU).of_isClosed_subset Distribution.isClosed_dsupport (dsupport_distConv_subset T hU)
  obtain ⟨V', hV', hV'sub, hχ'⟩ := compactCutoff_spec (hT.add hU)
  obtain ⟨δ, hδ, hδV⟩ := exists_thickening_add_subset hT hU hV' hV'sub
  obtain ⟨VT, hVT, hTVT, hχT⟩ := compactCutoff_spec hT
  obtain ⟨VU, hVU, hUVU, hχU⟩ := compactCutoff_spec hU
  ext φ
  rw [distConv_apply_of_cutoff S hTU hV' ((dsupport_distConv_subset T hU).trans hV'sub) hχ',
    distConv_apply_of_cutoff T hU hVU hUVU hχU, distConv_apply_of_cutoff (distConv S T) hU hVU
      hUVU hχU]
  refine apply_eq_of_eqOn_nhds (U : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F)
    (hVU.inter isOpen_thickening) (subset_inter hUVU (self_subset_thickening hδ _))
    fun y hy => ?_
  simp only [cutoffConvTest_apply]
  congr 1
  rw [distConv_apply_of_cutoff S hT hVT hTVT hχT]
  refine apply_eq_of_eqOn_nhds (T : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] ℝ)
    (hVT.inter isOpen_thickening) (subset_inter hTVT (self_subset_thickening hδ _))
    fun z hz => ?_
  simp only [cutoffConvTest_apply, testTranslate_apply, testTranslate_testTranslate]
  rw [hχT z hz.1, hχ' (z + y) (hδV ⟨z, hz.2, y, hy.2, rfl⟩), one_mul]

/-! ## Limits -/

/-- **Sequential continuity in the second argument**: if `U_a → U` on every test function, all
supported in a fixed compact set, then `S ∗ U_a → S ∗ U` on every test function. -/
theorem tendsto_distConv {α : Type*} {l : Filter α} {U : α → 𝓓'((⊤ : Opens E), F)}
    {U₀ : 𝓓'((⊤ : Opens E), F)} {K : Set E} (hK : IsCompact K)
    (hU : ∀ a, Distribution.dsupport (U a) ⊆ K) (hU₀ : Distribution.dsupport U₀ ⊆ K)
    (h : ∀ ψ, Tendsto (fun a => U a ψ) l (𝓝 (U₀ ψ))) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Tendsto (fun a => distConv S (U a) φ) l (𝓝 (distConv S U₀ φ)) := by
  obtain ⟨V, hV, hKV, hχ⟩ := compactCutoff_spec hK
  have e : ∀ a, distConv S (U a) φ = U a (cutoffConvTest S (compactCutoff hK) φ) := fun a =>
    distConv_apply_of_cutoff S (hK.of_isClosed_subset Distribution.isClosed_dsupport (hU a)) hV
      ((hU a).trans hKV) hχ φ
  simp_rw [e, distConv_apply_of_cutoff S (hK.of_isClosed_subset Distribution.isClosed_dsupport
    hU₀) hV (hU₀.trans hKV) hχ φ]
  exact h _



/-! ## Either factor with compact support -/

section EitherCompact

variable {S}

theorem convTest_smul (c : ℝ) (hS : IsCompact (Distribution.dsupport S))
    (hcS : IsCompact (Distribution.dsupport (c • S))) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    convTest (c • S) hcS φ = c • convTest S hS φ := by
  ext y; simp

theorem distConv_mapCLM' (A : F →L[ℝ] F') {T : 𝓓'((⊤ : Opens E), F)}
    (h : IsCompact (Distribution.dsupport S) ∨ IsCompact (Distribution.dsupport T)) :
    distConv S (Distribution.mapCLM A T) = Distribution.mapCLM A (distConv S T) := by
  rcases h with hS | hT
  · ext φ
    rw [Distribution.mapCLM_apply, distConv_apply_of_isCompact_left S hS,
      distConv_apply_of_isCompact_left S hS]
    rfl
  · exact distConv_mapCLM S A hT

theorem lineDerivCLM_distConv' (v : E) {T : 𝓓'((⊤ : Opens E), F)}
    (h : IsCompact (Distribution.dsupport S) ∨ IsCompact (Distribution.dsupport T)) :
    (Distribution.lineDerivCLM v : 𝓓'((⊤ : Opens E), F) →L[ℝ] 𝓓'((⊤ : Opens E), F))
        (distConv S T) =
      distConv ((Distribution.lineDerivCLM v : 𝓓'((⊤ : Opens E), ℝ) →L[ℝ] 𝓓'((⊤ : Opens E), ℝ))
        S) T := by
  rcases h with hS | hT
  · have hdS := isCompact_dsupport_of_subset hS (dsupport_lineDerivCLM_subset v S)
    ext φ
    rw [Distribution.lineDerivCLM_apply, distConv_apply_of_isCompact_left S hS,
      distConv_apply_of_isCompact_left _ hdS, ← map_neg]
    congr 1
    ext y
    simp [Distribution.lineDerivCLM_apply, testTranslate_lineDeriv]
  · exact lineDerivCLM_distConv S v hT

theorem distConv_smul_left' (c : ℝ) {T : 𝓓'((⊤ : Opens E), F)}
    (h : IsCompact (Distribution.dsupport S) ∨ IsCompact (Distribution.dsupport T)) :
    distConv (c • S) T = c • distConv S T := by
  rcases h with hS | hT
  · have hcS := isCompact_dsupport_of_subset hS (dsupport_smul_subset c S)
    ext φ
    rw [smul_apply, distConv_apply_of_isCompact_left _ hcS, distConv_apply_of_isCompact_left _ hS,
      convTest_smul c hS hcS, map_smul]
  · exact distConv_smul_left S c hT

theorem distConv_add_left' (S₁ S₂ : 𝓓'((⊤ : Opens E), ℝ)) {T : 𝓓'((⊤ : Opens E), F)}
    (h : (IsCompact (Distribution.dsupport S₁) ∧ IsCompact (Distribution.dsupport S₂)) ∨
      IsCompact (Distribution.dsupport T)) :
    distConv (S₁ + S₂) T = distConv S₁ T + distConv S₂ T := by
  rcases h with ⟨h₁, h₂⟩ | hT
  · have h12 := isCompact_dsupport_add h₁ h₂
    ext φ
    rw [add_apply, distConv_apply_of_isCompact_left _ h12, distConv_apply_of_isCompact_left _ h₁,
      distConv_apply_of_isCompact_left _ h₂, ← map_add]
    rfl
  · exact distConv_add_left _ _ hT

omit [FiniteDimensional ℝ E] in
theorem isCompact_dsupport_zero : IsCompact (Distribution.dsupport (0 : 𝓓'((⊤ : Opens E), F))) := by
  have : Distribution.dsupport (0 : 𝓓'((⊤ : Opens E), F)) = ∅ := by
    ext x
    simp only [mem_empty_iff_false, iff_false]
    exact (Distribution.notMem_dsupport_iff x).2 ⟨univ, fun φ _ => rfl, isOpen_univ, trivial⟩
  rw [this]
  exact isCompact_empty

omit [FiniteDimensional ℝ E] in
theorem isCompact_dsupport_finsetSum {ι : Type*} (s : Finset ι) (T' : ι → 𝓓'((⊤ : Opens E), F))
    (h : ∀ i, IsCompact (Distribution.dsupport (T' i))) :
    IsCompact (Distribution.dsupport ⇑(∑ i ∈ s, T' i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCompact_dsupport_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact isCompact_dsupport_add (h a) ih

theorem distConv_finsetSum_left' {ι : Type*} (s : Finset ι) (S' : ι → 𝓓'((⊤ : Opens E), ℝ))
    {T : 𝓓'((⊤ : Opens E), F)}
    (h : (∀ i, IsCompact (Distribution.dsupport (S' i))) ∨ IsCompact (Distribution.dsupport T)) :
    distConv (∑ i ∈ s, S' i) T = ∑ i ∈ s, distConv (S' i) T := by
  rcases h with hS | hT
  · classical
    induction s using Finset.induction_on with
    | empty =>
      ext φ
      rw [Finset.sum_empty, distConv_apply_of_isCompact_left _ isCompact_dsupport_zero]
      rw [show convTest (0 : 𝓓'((⊤ : Opens E), ℝ)) isCompact_dsupport_zero φ = 0 by ext; rfl]
      simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, distConv_add_left' _ _
        (Or.inl ⟨hS a, isCompact_dsupport_finsetSum s S' hS⟩), ih, Finset.sum_insert ha]
  · exact distConv_finsetSum_left s S' hT


theorem convTest_testTranslate (hS : IsCompact (Distribution.dsupport S))
    (φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    convTest S hS (testTranslate y φ) = testTranslate y (convTest S hS φ) := by
  ext z; simp [testTranslate_testTranslate]

/-- **Associativity** `(S ∗ T) ∗ U = S ∗ (T ∗ U)` for `S`, `T` with compact support. -/
theorem distConv_assoc_of_isCompact_left (T : 𝓓'((⊤ : Opens E), ℝ)) (U : 𝓓'((⊤ : Opens E), F))
    (hS : IsCompact (Distribution.dsupport S)) (hT : IsCompact (Distribution.dsupport T)) :
    distConv (distConv S T) U = distConv S (distConv T U) := by
  have hST : IsCompact (Distribution.dsupport (distConv S T)) :=
    (hS.add hT).of_isClosed_subset Distribution.isClosed_dsupport (dsupport_distConv_subset S hT)
  ext φ
  rw [distConv_apply_of_isCompact_left _ hST, distConv_apply_of_isCompact_left _ hS,
    distConv_apply_of_isCompact_left _ hT]
  congr 1
  ext y
  rw [convTest_apply, convTest_apply, distConv_apply_of_isCompact_left _ hS,
    convTest_testTranslate]

/-- **Associativity** `(S ∗ T) ∗ U = S ∗ (T ∗ U)` for `S`, `U` with compact support. -/
theorem distConv_assoc_of_isCompact_left_right (T : 𝓓'((⊤ : Opens E), ℝ))
    {U : 𝓓'((⊤ : Opens E), F)} (hS : IsCompact (Distribution.dsupport S))
    (hU : IsCompact (Distribution.dsupport U)) :
    distConv (distConv S T) U = distConv S (distConv T U) := by
  obtain ⟨V, hV, hUV, hχ⟩ := compactCutoff_spec hU
  ext φ
  rw [distConv_apply_of_cutoff _ hU hV hUV hχ, distConv_apply_of_isCompact_left _ hS,
    distConv_apply_of_cutoff _ hU hV hUV hχ]
  congr 1
  ext y
  rw [cutoffConvTest_apply, cutoffConvTest_apply, distConv_apply_of_isCompact_left _ hS,
    convTest_testTranslate]


theorem distConv_zero_right : distConv S (0 : 𝓓'((⊤ : Opens E), F)) = 0 := by
  obtain ⟨V, hV, hV0, hχ⟩ := compactCutoff_spec (isCompact_empty (X := E))
  ext φ
  rw [distConv_apply_of_cutoff S isCompact_dsupport_zero hV (by
    rw [show Distribution.dsupport (0 : 𝓓'((⊤ : Opens E), F)) = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx =>
        (Distribution.notMem_dsupport_iff x).2 ⟨univ, fun φ _ => rfl, isOpen_univ, trivial⟩ hx]
    exact empty_subset _) hχ]
  rfl

theorem distConv_finsetSum_right' {ι : Type*} (s : Finset ι) (T' : ι → 𝓓'((⊤ : Opens E), F))
    (h : IsCompact (Distribution.dsupport S) ∨ ∀ i, IsCompact (Distribution.dsupport (T' i))) :
    distConv S (∑ i ∈ s, T' i) = ∑ i ∈ s, distConv S (T' i) := by
  rcases h with hS | hT
  · ext φ
    rw [distConv_apply_of_isCompact_left _ hS, sum_apply, sum_apply]
    simp_rw [distConv_apply_of_isCompact_left _ hS]
  · classical
    induction s using Finset.induction_on with
    | empty => simpa using distConv_zero_right (S := S) (F := F)
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, distConv_add_right _ (hT a) (isCompact_dsupport_finsetSum s T' hT),
        ih, Finset.sum_insert ha]

end EitherCompact

/-! ## Functions -/

section Functions

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [CompleteSpace F]

omit [FiniteDimensional ℝ E] [CompleteSpace F] [μ.IsAddHaarMeasure] in
/-- The distribution of a function is supported in its support. -/
theorem dsupport_ofFun_subset (g : E → F) :
    Distribution.dsupport (Distribution.ofFun (⊤ : Opens E) g μ ⊤) ⊆ tsupport g := by
  intro x hx
  by_contra h
  refine (Distribution.notMem_dsupport_iff x).2 ⟨(tsupport g)ᶜ, fun φ hφ => ?_,
    (isClosed_tsupport g).isOpen_compl, h⟩ hx
  rw [Distribution.ofFun_apply_eq_ite]
  split_ifs
  · refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ tsupport g
    · simp [image_eq_zero_of_notMem_tsupport fun h' => hφ h' hy]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · rfl

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] [CompleteSpace F] in
/-- On `K`, `∫ f(x − y) g(y) dy` only sees `f` on `K − supp g`. -/
theorem integral_sub_smul_eq_indicator {f : E → ℝ} {g : E → F} {K : Set E} {x : E}
    (hx : x ∈ K) :
    ∫ y, f (x - y) • g y ∂μ = ∫ y, (K - tsupport g).indicator f (x - y) • g y ∂μ := by
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport g
  · simp only
    rw [indicator_of_mem (show x - y ∈ K - tsupport g from ⟨x, hx, y, hy, rfl⟩)]
  · simp [image_eq_zero_of_notMem_tsupport hy]

/-- **`f ∗ g` as distributions is the function `f ∗ g`** [DB79, §2, Remark 4]: for `f` locally
integrable and `g` integrable with compact support, `x ↦ ∫ f(x − y) g(y) dy` is locally
integrable and its distribution is the convolution of the distributions of `f` and `g`. -/
theorem distConv_ofFun {f : E → ℝ} {g : E → F} (hf : LocallyIntegrable f μ) (hg : Integrable g μ)
    (hgc : HasCompactSupport g) :
    LocallyIntegrable (fun x => ∫ y, f (x - y) • g y ∂μ) μ ∧
      distConv (Distribution.ofFun (⊤ : Opens E) f μ ⊤) (Distribution.ofFun (⊤ : Opens E) g μ ⊤) =
        Distribution.ofFun (⊤ : Opens E) (fun x => ∫ y, f (x - y) • g y ∂μ) μ ⊤ := by
  set Kg := tsupport g
  have hKg : IsCompact Kg := hgc.isCompact
  -- the truncations of `f`
  have hfL : ∀ {K : Set E}, IsCompact K → Integrable ((K - Kg).indicator f) μ := fun hK =>
    (integrable_indicator_iff (isCompact_sub hK hKg).measurableSet).2
      (hf.integrableOn_isCompact (isCompact_sub hK hKg))
  set L : F →L[ℝ] ℝ →L[ℝ] F := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip
  have hLapp : ∀ (a : F) (b : ℝ), L a b = b • a := fun a b => rfl
  -- local integrability
  have hloc : LocallyIntegrable (fun x => ∫ y, f (x - y) • g y ∂μ) μ := by
    refine (locallyIntegrable_iff (μ := μ)).2 fun K hK => ?_
    have hconv := (hg.integrable_convolution L (hfL hK) (μ := μ))
    refine (hconv.integrableOn (s := K)).congr_fun (fun x hx => ?_) hK.measurableSet
    rw [integral_sub_smul_eq_indicator μ hx]
    simp only [convolution, hLapp]
    rfl
  refine ⟨hloc, ?_⟩
  have hfloc : LocallyIntegrableOn f (⊤ : Opens E) μ := by
    simpa using hf.locallyIntegrableOn univ
  have hgloc : LocallyIntegrableOn g (⊤ : Opens E) μ := by
    simpa using hg.locallyIntegrable.locallyIntegrableOn univ
  have hcloc : LocallyIntegrableOn (fun x => ∫ y, f (x - y) • g y ∂μ) (⊤ : Opens E) μ := by
    simpa using hloc.locallyIntegrableOn univ
  have hTc : IsCompact (Distribution.dsupport (Distribution.ofFun (⊤ : Opens E) g μ ⊤)) :=
    hKg.of_isClosed_subset Distribution.isClosed_dsupport (dsupport_ofFun_subset μ g)
  obtain ⟨V, hV, hKgV, hχ⟩ := compactCutoff_spec hKg
  ext φ
  rw [distConv_apply_of_cutoff _ hTc hV ((dsupport_ofFun_subset μ g).trans hKgV) hχ,
    Distribution.ofFun_apply hgloc, Distribution.ofFun_apply hcloc]
  set K := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport.isCompact
  set fL := (K - Kg).indicator f
  -- the left side
  have hleft : ∀ y, (cutoffConvTest (Distribution.ofFun (⊤ : Opens E) f μ ⊤) (compactCutoff hKg)
      φ) y • g y = (∫ x, φ (x + y) * fL x ∂μ) • g y := by
    intro y
    by_cases hy : y ∈ Kg
    · rw [cutoffConvTest_apply, hχ y (hKgV hy), one_mul, Distribution.ofFun_apply hfloc]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x + y ∈ K
      · simp only [testTranslate_apply, smul_eq_mul, fL]
        rw [indicator_of_mem (show x ∈ K - Kg from ⟨x + y, hx, y, hy, add_sub_cancel_right x y⟩)]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  simp_rw [hleft]
  -- the right side
  have hright : ∀ z, φ z • ∫ y, f (z - y) • g y ∂μ = ∫ y, φ z • (fL (z - y) • g y) ∂μ := by
    intro z
    by_cases hz : z ∈ K
    · rw [integral_sub_smul_eq_indicator μ hz, integral_smul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  simp_rw [hright]
  -- Fubini
  have hint : Integrable (Function.uncurry fun z y => φ z • (fL (z - y) • g y)) (μ.prod μ) := by
    have h0 := hg.convolution_integrand L (hfL hK) (μ := μ) (ν := μ)
    obtain ⟨C, hC⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
    refine (h0.smul C).mono ((φ.continuous.comp continuous_fst).aestronglyMeasurable.smul
      h0.aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hLapp, norm_smul, Pi.smul_apply]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [Real.norm_eq_abs C]
    exact (hC p.1).trans (le_abs_self C)
  rw [integral_integral_swap hint]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  simp_rw [smul_smul]
  rw [integral_smul_const]
  congr 1
  rw [← integral_add_right_eq_self (μ := μ) (fun x => φ x * fL (x - y)) y]
  simp [add_sub_cancel_right]

end Functions

end ClassicalAnalysis
