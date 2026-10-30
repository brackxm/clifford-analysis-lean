/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Analysis.Gaussian.HermiteFunctions
public import CliffordAnalysis.Analysis.DiagonalOperator
public import CliffordAnalysis.Analysis.DiagonalFunctionalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial


/-!
# The harmonic oscillator on `L²(ℝ)`

The Hermite functions `hₖ` of `Analysis/Gaussian/HermiteFunctions.lean` solve `−hₖ″ + y² hₖ = (2k + 1) hₖ`
and are complete; here, in the real `L²(ℝ)`:

* `inner_hermiteLpR`, `eq_zero_of_inner_hermiteLpR`, `hermiteLine_isHilbertSum` — the `hₖ` are
  orthogonal and complete in the real `L²(ℝ)` (completeness through the complexification), so
  **`L²(ℝ) = ⨁̂ₖ ℝ hₖ`**, an internal Hilbert sum of lines;
* `harmonicOscillatorL2`, `isSelfAdjoint_harmonicOscillatorL2` — **the harmonic oscillator**
  `H = −d²/dy² + y²` as the diagonal operator of `Analysis/DiagonalOperator.lean` with eigenvalue
  `2k + 1` on `ℝ hₖ`, **self-adjoint**;
* `harmonicOscillatorL2_hermiteLpR`, `harmonicOscillatorL2_hermiteLpR_eq` — `H hₖ = (2k + 1) hₖ`,
  the class of `−hₖ″ + y² hₖ`;
* `closure_domRestrict_span_hermiteLpR` — the finite Hermite expansions are a core: `H` restricted
  to the span of the `hₖ` has closure `H`, so `−d²/dy² + y²` there is essentially self-adjoint;
* `exists_eq_of_harmonicOscillatorL2_eq_smul` — the eigenvalues are exactly the `2k + 1`, each
  simple: `H x = μ x`, `x ≠ 0`, forces `μ = 2k + 1` and `x ∈ ℝ hₖ`;
* `norm_sq_le_inner_harmonicOscillatorL2` — `H ≥ 1`, `⟪H x, x⟫ ≥ ‖x‖²`;
* `oscillatorSemigroup` — the semigroup `e^{−tH}`, `t ≥ 0`, by the functional calculus of
  `Analysis/DiagonalFunctionalCalculus.lean`: `e^{−tH} hₖ = e^{−(2k+1)t} hₖ`,
  `e^{−sH} e^{−tH} = e^{−(s+t)H}`, `e^{−0H} = 1`, `‖e^{−tH} x‖ ≤ e^{−t} ‖x‖`, and `e^{−tH} x → x` as
  `t → 0⁺` (`tendsto_oscillatorSemigroup`), a strongly continuous contraction semigroup, whose
  generator is `−H`: `(e^{−tH} x − x)/t → −H x` on the domain (`tendsto_oscillatorSemigroup_sub_div`);
* `mem_graph_oscillatorSemigroup`, `norm_oscillatorSmoothing_le` — the semigroup is smoothing:
  for `t > 0`, `e^{−tH}` maps into the domain of `H` with `‖H e^{−tH} x‖ ≤ (e t)⁻¹ ‖x‖`;
* `oscillatorResolvent` — `(H − λ)⁻¹` for `λ < 1`, with `‖(H − λ)⁻¹‖ ≤ 1/(1 − λ)` and
  `(H − λ)(H − λ)⁻¹ = 1` (`harmonicOscillatorL2_oscillatorResolvent`) and `(H − λ)⁻¹ (H − λ) = 1` on
  the domain (`oscillatorResolvent_harmonicOscillatorL2`), so `λ < 1` lies in the resolvent set;
* `mem_graph_harmonicOscillatorL2` — **`H` is `−d²/dy² + y²` on `W^{2,2}` functions with
  `y² f ∈ L²`**: for `f, f′, f″ ∈ L²(ℝ)`, the derivatives weak, and `−f″ + y² f ∈ L²`, `f` lies in
  the domain of `H` and `H f = −f″ + y² f`, by `∫ hₖ (−f″ + y² f) = (2k + 1) ∫ hₖ f`, the two
  derivatives moved onto `hₖ` (`integral_hermiteFunction_mul_oscillator`);
* `closure_domRestrict_testFunctionLp` — **`−d²/dy² + y²` is essentially self-adjoint on the
  smooth compactly supported functions**: there it is `H` (`mem_graph_harmonicOscillatorL2_of_contDiff`),
  and the closure of `H` restricted to them is `H`, since the cutoffs `χ(y/(n + 1)) hₖ` converge to
  `hₖ` in the graph norm (`tendsto_cutoffHermite`, `tendsto_cutoffHermiteOsc`);
* `sq_integral_sq_le_of_contDiff` — **Heisenberg's uncertainty principle**
  `(∫ φ²)² ≤ 4 ∫ φ′² ∫ y² φ²` for test functions, from `H ≥ 1` in the form
  `∫ φ² ≤ ∫ φ′² + ∫ y² φ²` (`integral_sq_le_of_contDiff`) applied to the dilations `φ(λ ·)`.

Classical; `H` is defined spectrally, and its agreement with the differential operator is proved on
the Hermite functions and on the test functions, each a core, and on `W^{2,2}` with `y² f ∈ L²`;
that this is the whole domain is not claimed.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Polynomial Filter Topology

open scoped LinearPMap ContDiff

namespace CliffordAnalysis

/-! ### The Hermite functions in `L²(ℝ)` -/

/-- The Hermite function `hₖ` as an element of the real `L²(ℝ)`. -/
def hermiteLpR (k : ℕ) : Lp ℝ 2 (volume : Measure ℝ) := (memLp_hermiteFunction k).toLp _

theorem inner_hermiteLpR (j k : ℕ) :
    inner ℝ (hermiteLpR j) (hermiteLpR k) = if j = k then √π * 2 ^ k * k.factorial else 0 := by
  rw [← integral_hermiteFunction_mul, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_hermiteFunction j).coeFn_toLp, (memLp_hermiteFunction k).coeFn_toLp]
    with y h1 h2
  change inner ℝ (((memLp_hermiteFunction j).toLp _ : ℝ → ℝ) y)
    (((memLp_hermiteFunction k).toLp _ : ℝ → ℝ) y) = _
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

/-- **The Hermite functions are complete in `L²(ℝ)`**: an `F` orthogonal to every `hₖ` is `0`,
by its complexification and `eq_zero_of_inner_hermiteLp`. -/
theorem eq_zero_of_inner_hermiteLpR {F : Lp ℝ 2 (volume : Measure ℝ)}
    (h : ∀ k, inner ℝ (hermiteLpR k) F = 0) : F = 0 := by
  set G : Lp ℂ 2 (volume : Measure ℝ) := ((Lp.memLp F).ofReal (K := ℂ)).toLp _
  have hG : G = 0 := eq_zero_of_inner_hermiteLp fun k => by
    have hk := h k
    rw [L2.inner_def] at hk ⊢
    have : (∫ y, inner ℂ ((hermiteLp k : ℝ → ℂ) y) ((G : ℝ → ℂ) y)) =
        ((∫ y, inner ℝ ((hermiteLpR k : ℝ → ℝ) y) ((F : ℝ → ℝ) y) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      refine integral_congr_ae ?_
      filter_upwards [((memLp_hermiteFunction k).ofReal (K := ℂ)).coeFn_toLp,
        ((Lp.memLp F).ofReal (K := ℂ)).coeFn_toLp, (memLp_hermiteFunction k).coeFn_toLp]
        with y h1 h2 h3
      change inner ℂ ((((memLp_hermiteFunction k).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y)
        ((((Lp.memLp F).ofReal (K := ℂ)).toLp _ : ℝ → ℂ) y) =
        ((inner ℝ (((memLp_hermiteFunction k).toLp _ : ℝ → ℝ) y) ((F : ℝ → ℝ) y) : ℝ) : ℂ)
      rw [h1, h2, h3]
      simp only [RCLike.inner_apply, conj_trivial, RCLike.conj_ofReal, Complex.ofReal_mul]
      rfl
    rw [this, hk, Complex.ofReal_zero]
  refine Lp.ext ?_
  have hae := ((Lp.memLp F).ofReal (K := ℂ)).coeFn_toLp
  rw [show ((Lp.memLp F).ofReal (K := ℂ)).toLp _ = G from rfl, hG] at hae
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ), Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)]
    with y h1 h2 h3
  rw [h3, Pi.zero_apply]
  rw [h2, Pi.zero_apply] at h1
  exact RCLike.ofReal_eq_zero.1 h1.symm

/-- The lines `ℝ hₖ`. -/
def hermiteLine (k : ℕ) : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) := ℝ ∙ hermiteLpR k

instance (k : ℕ) : CompleteSpace (hermiteLine k) := by
  unfold hermiteLine; infer_instance

instance (k : ℕ) : (hermiteLine k).HasOrthogonalProjection := by
  unfold hermiteLine; infer_instance

theorem hermiteLpR_mem_hermiteLine (k : ℕ) : hermiteLpR k ∈ hermiteLine k :=
  Submodule.mem_span_singleton_self _

/-- **`L²(ℝ) = ⨁̂ₖ ℝ hₖ`**, the Hermite functions as an internal Hilbert sum. -/
theorem hermiteLine_isHilbertSum :
    IsHilbertSum ℝ (fun k => hermiteLine k) fun k => (hermiteLine k).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.2 fun j k hjk => ?_) ?_
  · change hermiteLine j ⟂ hermiteLine k
    rw [hermiteLine, hermiteLine, Submodule.isOrtho_span]
    rintro _ rfl _ rfl
    simp [inner_hermiteLpR, hjk]
  · rw [top_le_iff, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    intro F hF
    exact eq_zero_of_inner_hermiteLpR fun k => Submodule.inner_right_of_mem_orthogonal
      (Submodule.mem_iSup_of_mem k (hermiteLpR_mem_hermiteLine k)) hF

/-! ### The harmonic oscillator -/

/-- **The harmonic oscillator** `H = −d²/dy² + y²` on `L²(ℝ)`, the diagonal operator with
eigenvalue `2k + 1` on `ℝ hₖ`. -/
def harmonicOscillatorL2 : Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  diagonalOperator hermiteLine_isHilbertSum.OrthogonalFamily fun k => (2 * k + 1 : ℝ)

/-- **The harmonic oscillator is self-adjoint**. -/
theorem isSelfAdjoint_harmonicOscillatorL2 : IsSelfAdjoint harmonicOscillatorL2 :=
  isSelfAdjoint_diagonalOperator (fun k : ℕ => (2 * k + 1 : ℝ)) hermiteLine_isHilbertSum

theorem hermiteLpR_mem_domain (k : ℕ) : hermiteLpR k ∈ harmonicOscillatorL2.domain :=
  mem_diagonalDomain_of_mem hermiteLine_isHilbertSum.OrthogonalFamily _ (hermiteLpR_mem_hermiteLine k)

/-- **`H hₖ = (2k + 1) hₖ`**. -/
theorem harmonicOscillatorL2_hermiteLpR (k : ℕ) :
    harmonicOscillatorL2 ⟨hermiteLpR k, hermiteLpR_mem_domain k⟩ = (2 * k + 1 : ℝ) • hermiteLpR k :=
  diagonalOperator_of_mem hermiteLine_isHilbertSum.OrthogonalFamily _ (hermiteLpR_mem_hermiteLine k)

theorem memLp_harmonicOscillator_hermiteFunction (k : ℕ) :
    MemLp (fun y => -deriv (deriv (hermiteFunction k)) y + y ^ 2 * hermiteFunction k y) 2 volume := by
  rw [show (fun y => -deriv (deriv (hermiteFunction k)) y + y ^ 2 * hermiteFunction k y) =
    fun y => (2 * k + 1 : ℝ) * hermiteFunction k y from funext (hermiteFunction_harmonicOscillator k)]
  exact (memLp_hermiteFunction k).const_mul _

/-- **`H` is `−d²/dy² + y²` on the Hermite functions**: `H hₖ` is the class of `−hₖ″ + y² hₖ`. -/
theorem harmonicOscillatorL2_hermiteLpR_eq (k : ℕ) :
    harmonicOscillatorL2 ⟨hermiteLpR k, hermiteLpR_mem_domain k⟩ =
      (memLp_harmonicOscillator_hermiteFunction k).toLp _ := by
  rw [harmonicOscillatorL2_hermiteLpR, hermiteLpR, ← MemLp.toLp_const_smul]
  refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun y => ?_)
  rw [Pi.smul_apply, smul_eq_mul]
  exact (hermiteFunction_harmonicOscillator k y).symm

/-- **The finite Hermite expansions are a core**: `H` restricted to the span of the `hₖ` has
closure `H`, so `−d²/dy² + y²` on the span is essentially self-adjoint. -/
theorem closure_domRestrict_span_hermiteLpR :
    (harmonicOscillatorL2.domRestrict (Submodule.span ℝ (Set.range hermiteLpR))).closure =
      harmonicOscillatorL2 :=
  closure_eq_diagonalOperator (fun k : ℕ => (2 * k + 1 : ℝ)) hermiteLine_isHilbertSum
    LinearPMap.domRestrict_le fun k => by
    rw [LinearPMap.domRestrict_domain]
    refine le_inf (Submodule.span_mono (Set.singleton_subset_iff.2 (Set.mem_range_self k))) ?_
    rw [hermiteLine, Submodule.span_singleton_le_iff_mem]
    exact hermiteLpR_mem_domain k

/-- **The eigenvalues of the harmonic oscillator are the `2k + 1`, each simple**: if
`H x = μ x` with `x ≠ 0`, then `μ = 2k + 1` for some `k` and `x ∈ ℝ hₖ`. -/
theorem exists_eq_of_harmonicOscillatorL2_eq_smul {x : harmonicOscillatorL2.domain} {μ : ℝ}
    (hx : harmonicOscillatorL2 x = μ • (x : Lp ℝ 2 (volume : Measure ℝ)))
    (hne : (x : Lp ℝ 2 (volume : Measure ℝ)) ≠ 0) :
    ∃ k : ℕ, μ = 2 * k + 1 ∧ (x : Lp ℝ 2 (volume : Measure ℝ)) ∈ hermiteLine k := by
  set P : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun j => (hermiteLine j).starProjection x
  have hP : ∀ j : ℕ, ((2 * j + 1 : ℝ) - μ) • P j = 0 := fun j => by
    have h1 := starProjection_diagonalOperator hermiteLine_isHilbertSum.OrthogonalFamily
      (fun k : ℕ => (2 * k + 1 : ℝ)) x j
    change (hermiteLine j).starProjection (harmonicOscillatorL2 x) = _ at h1
    rw [hx, map_smul] at h1
    rw [sub_smul, ← h1, sub_self]
  have hsum := hasSum_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (x : Lp ℝ 2 (volume : Measure ℝ))
  obtain ⟨k, hk⟩ : ∃ k, P k ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (hsum.unique (by simp [P, h, hasSum_zero]))
  have hμ : μ = 2 * k + 1 := by
    have := hP k
    rw [smul_eq_zero] at this
    rcases this with h | h
    · linarith
    · exact absurd h hk
  refine ⟨k, hμ, ?_⟩
  have hx' : (x : Lp ℝ 2 (volume : Measure ℝ)) = P k := hsum.unique (hasSum_single k fun j hj => by
    have := hP j
    rw [smul_eq_zero] at this
    rcases this with h | h
    · exfalso; apply hj
      have : (2 * j + 1 : ℝ) = 2 * k + 1 := by linarith
      exact_mod_cast (by linarith : (j : ℝ) = k)
    · exact h)
  rw [hx']
  exact Submodule.starProjection_apply_mem _ _

/-- **`H ≥ 1`**: `⟪H x, x⟫ = ∑ₖ (2k + 1) ‖Pₖ x‖² ≥ ‖x‖²`. -/
theorem norm_sq_le_inner_harmonicOscillatorL2 (x : harmonicOscillatorL2.domain) :
    ‖(x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 ≤ inner ℝ (harmonicOscillatorL2 x) (x : Lp ℝ 2 volume) := by
  have h := hasSum_inner_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (harmonicOscillatorL2 x) x
  have hP : ∀ k, (hermiteLine k).starProjection (harmonicOscillatorL2 x) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ)) :=
    fun k => starProjection_diagonalOperator hermiteLine_isHilbertSum.OrthogonalFamily _ x k
  simp_rw [hP, real_inner_smul_left] at h
  have h0 := hasSum_inner_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (x : Lp ℝ 2 (volume : Measure ℝ)) x
  rw [real_inner_self_eq_norm_sq] at h0
  refine hasSum_le (fun k => ?_) h0 h
  have hk : (0 : ℝ) ≤ inner ℝ ((hermiteLine k).starProjection (x : Lp ℝ 2 volume))
      ((hermiteLine k).starProjection (x : Lp ℝ 2 volume)) := real_inner_self_nonneg
  have : (1 : ℝ) ≤ 2 * k + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  nlinarith

/-! ### The oscillator semigroup -/

/-- The multiplier `λ ↦ e^{−t max(λ, 1)}`, `e^{−tλ}` on the spectrum `{2k + 1}` of `H`. -/
def oscillatorHeatMultiplier (t lam : ℝ) : ℝ := Real.exp (-(t * max lam 1))

theorem abs_oscillatorHeatMultiplier_le {t : ℝ} (ht : 0 ≤ t) (lam : ℝ) :
    |oscillatorHeatMultiplier t lam| ≤ Real.exp (-t) := by
  rw [oscillatorHeatMultiplier, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
  exact le_mul_of_one_le_right ht (le_max_right _ _)

/-- **The oscillator semigroup** `e^{−tH}`, `t ≥ 0`, through the functional calculus of `H`. -/
def oscillatorSemigroup (t : ℝ) (x : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  diagonalCalc hermiteLine (fun k : ℕ => (2 * k + 1 : ℝ)) (oscillatorHeatMultiplier t) x

/-- **`e^{−tH} hₖ = e^{−(2k + 1)t} hₖ`**. -/
theorem oscillatorSemigroup_hermiteLpR {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    oscillatorSemigroup t (hermiteLpR k) = Real.exp (-((2 * k + 1) * t)) • hermiteLpR k := by
  refine eq_of_starProjection_eq hermiteLine_isHilbertSum fun j => ?_
  rw [oscillatorSemigroup, starProjection_diagonalCalc hermiteLine_isHilbertSum _
    (abs_oscillatorHeatMultiplier_le ht), map_smul]
  by_cases hjk : j = k
  · subst hjk
    rw [Submodule.starProjection_eq_self_iff.2 (hermiteLpR_mem_hermiteLine j),
      oscillatorHeatMultiplier, max_eq_left (by have := Nat.cast_nonneg (α := ℝ) j; linarith)]
    congr 2; ring
  · rw [starProjection_eq_zero_of_mem hermiteLine_isHilbertSum.OrthogonalFamily (Ne.symm hjk)
      (hermiteLpR_mem_hermiteLine k), smul_zero, smul_zero]

/-- **The semigroup law** `e^{−sH} e^{−tH} = e^{−(s + t)H}`. -/
theorem oscillatorSemigroup_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    oscillatorSemigroup s (oscillatorSemigroup t x) = oscillatorSemigroup (s + t) x := by
  rw [oscillatorSemigroup, oscillatorSemigroup, oscillatorSemigroup,
    ← diagonalCalc_mul hermiteLine_isHilbertSum _ (abs_oscillatorHeatMultiplier_le hs)
      (abs_oscillatorHeatMultiplier_le ht)]
  congr 1
  funext lam
  rw [oscillatorHeatMultiplier, oscillatorHeatMultiplier, oscillatorHeatMultiplier,
    ← Real.exp_add]
  congr 1; ring

theorem oscillatorSemigroup_zero (x : Lp ℝ 2 (volume : Measure ℝ)) : oscillatorSemigroup 0 x = x := by
  rw [oscillatorSemigroup, show oscillatorHeatMultiplier 0 = fun _ => 1 from funext fun lam => by
    simp [oscillatorHeatMultiplier]]
  exact diagonalCalc_one hermiteLine_isHilbertSum _ x

/-- **Exponential decay**, the spectral gap `H ≥ 1`: `‖e^{−tH} x‖ ≤ e^{−t} ‖x‖`. -/
theorem norm_oscillatorSemigroup_le {t : ℝ} (ht : 0 ≤ t) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖oscillatorSemigroup t x‖ ≤ Real.exp (-t) * ‖x‖ :=
  norm_diagonalCalc_le hermiteLine_isHilbertSum _ (abs_oscillatorHeatMultiplier_le ht) x

/-- **The oscillator semigroup is strongly continuous**: `e^{−tH} x → x` as `t → 0⁺`. -/
theorem tendsto_oscillatorSemigroup (x : Lp ℝ 2 (volume : Measure ℝ)) :
    Tendsto (fun t => oscillatorSemigroup t x) (𝓝[≥] 0) (𝓝 x) := by
  set μ : ℕ → ℝ := fun k => (2 * k + 1 : ℝ)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  -- `‖e^{−tH} x − x‖² = ∑ₖ (φₜ(μₖ) − 1)² ‖Pₖ x‖²`
  have hsq : ∀ t, 0 ≤ t → ‖oscillatorSemigroup t x - x‖ ^ 2 =
      ∑' k, (oscillatorHeatMultiplier t (μ k) - 1) ^ 2 * ‖(hermiteLine k).starProjection x‖ ^ 2 :=
    fun t ht => by
    refine ((hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
      (oscillatorSemigroup t x - x)).congr_fun fun k => ?_).tsum_eq.symm
    rw [map_sub, oscillatorSemigroup, starProjection_diagonalCalc hermiteLine_isHilbertSum _
      (abs_oscillatorHeatMultiplier_le ht),
      show ∀ (c : ℝ) (v : Lp ℝ 2 (volume : Measure ℝ)), c • v - v = (c - 1) • v from
        fun c v => by rw [sub_smul, one_smul], norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
  have hlim : Tendsto (fun t => ∑' k, (oscillatorHeatMultiplier t (μ k) - 1) ^ 2 *
      ‖(hermiteLine k).starProjection x‖ ^ 2) (𝓝[≥] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k =>
      ‖(hermiteLine k).starProjection x‖ ^ 2)
      (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum x).summable
      (fun k => ?_) ?_
    · have hc : Continuous fun t => (oscillatorHeatMultiplier t (μ k) - 1) ^ 2 *
          ‖(hermiteLine k).starProjection x‖ ^ 2 := by
        unfold oscillatorHeatMultiplier; fun_prop
      have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici 0))
      simpa [oscillatorHeatMultiplier] using this
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have h1 : 0 < oscillatorHeatMultiplier t (μ k) := Real.exp_pos _
      have h2 : oscillatorHeatMultiplier t (μ k) ≤ 1 :=
        (le_abs_self _).trans ((abs_oscillatorHeatMultiplier_le ht (μ k)).trans
          (Real.exp_le_one_iff.2 (neg_nonpos.2 ht)))
      rw [Real.norm_of_nonneg (by positivity)]
      have : (oscillatorHeatMultiplier t (μ k) - 1) ^ 2 ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left (by positivity) this
  rw [tsum_zero] at hlim
  have h2 : Tendsto (fun t => ‖oscillatorSemigroup t x - x‖ ^ 2) (𝓝[≥] 0) (𝓝 0) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => (hsq t ht).symm)
  have h3 := (continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

/-- `(e^{−tμ} − 1)/t → −μ` as `t → 0⁺`. -/
theorem tendsto_exp_neg_mul_sub_one_div (μ : ℝ) :
    Tendsto (fun t : ℝ => t⁻¹ * (Real.exp (-(t * μ)) - 1)) (𝓝[>] 0) (𝓝 (-μ)) := by
  have h : HasDerivAt (fun t : ℝ => Real.exp (-(t * μ))) (-μ) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).mul_const μ).neg.exp
    simpa using this
  have := (hasDerivAt_iff_tendsto_slope_zero.1 h).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun t ht => ne_of_gt ht)
  simpa using this

/-- `0 ≤ μ + (e^{−tμ} − 1)/t ≤ μ` for `t > 0`, `μ ≥ 0`. -/
theorem abs_inv_mul_exp_sub_one_add_le {t μ : ℝ} (ht : 0 < t) (hμ : 0 ≤ μ) :
    |t⁻¹ * (Real.exp (-(t * μ)) - 1) + μ| ≤ μ := by
  have h1 : 1 - t * μ ≤ Real.exp (-(t * μ)) := by
    have := Real.add_one_le_exp (-(t * μ)); linarith
  have h2 : Real.exp (-(t * μ)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  rw [abs_le]
  constructor
  · have : t⁻¹ * (Real.exp (-(t * μ)) - 1) ≥ t⁻¹ * (-(t * μ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 ht.le)
    rw [show t⁻¹ * (-(t * μ)) = -μ by field_simp] at this
    linarith
  · have : t⁻¹ * (Real.exp (-(t * μ)) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.le) (by linarith)
    linarith

/-- **The generator of the oscillator semigroup is `−H`**: for `x` in the domain of `H`,
`(e^{−tH} x − x)/t → −H x` as `t → 0⁺`. -/
theorem tendsto_oscillatorSemigroup_sub_div (x : harmonicOscillatorL2.domain) :
    Tendsto (fun t => t⁻¹ • (oscillatorSemigroup t (x : Lp ℝ 2 (volume : Measure ℝ)) - x))
      (𝓝[>] 0) (𝓝 (-harmonicOscillatorL2 x)) := by
  set μ : ℕ → ℝ := fun k => (2 * k + 1 : ℝ)
  have hμ1 : ∀ k, 1 ≤ μ k := fun k => by have := Nat.cast_nonneg (α := ℝ) k; simp only [μ]; linarith
  have hHx : ∀ k, (hermiteLine k).starProjection (harmonicOscillatorL2 x) =
      μ k • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ)) :=
    fun k => starProjection_diagonalOperator hermiteLine_isHilbertSum.OrthogonalFamily _ x k
  have hdom : Summable fun k => ‖μ k • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 :=
    mem_diagonalDomain.1 x.2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ t, 0 < t → ‖t⁻¹ • (oscillatorSemigroup t (x : Lp ℝ 2 (volume : Measure ℝ)) - (x : Lp ℝ 2 (volume : Measure ℝ))) - -harmonicOscillatorL2 x‖ ^ 2 =
      ∑' k, (t⁻¹ * (Real.exp (-(t * μ k)) - 1) + μ k) ^ 2 *
        ‖(hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2 := fun t ht => by
    refine ((hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum _).congr_fun
      fun k => ?_).tsum_eq.symm
    rw [map_sub, map_neg, map_smul, map_sub, hHx, oscillatorSemigroup,
      starProjection_diagonalCalc hermiteLine_isHilbertSum _ (abs_oscillatorHeatMultiplier_le ht.le),
      oscillatorHeatMultiplier, max_eq_left (hμ1 k)]
    rw [show t⁻¹ • (Real.exp (-(t * μ k)) • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ)) -
        (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))) - -(μ k • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))) =
        (t⁻¹ * (Real.exp (-(t * μ k)) - 1) + μ k) • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ)) by module,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hlim : Tendsto (fun t => ∑' k, (t⁻¹ * (Real.exp (-(t * μ k)) - 1) + μ k) ^ 2 *
      ‖(hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2) (𝓝[>] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun k =>
      ‖μ k • (hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2) hdom (fun k => ?_) ?_
    · have := (((tendsto_exp_neg_mul_sub_one_div (μ k)).add_const (μ k)).pow 2).mul_const
        (‖(hermiteLine k).starProjection (x : Lp ℝ 2 (volume : Measure ℝ))‖ ^ 2)
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t) k
      have hb := abs_inv_mul_exp_sub_one_add_le ht (zero_le_one.trans (hμ1 k))
      rw [Real.norm_of_nonneg (by positivity), norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans (hμ1 k))]
      exact mul_le_mul_of_nonneg_right
        (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2) (by positivity)
  rw [tsum_zero] at hlim
  have h2 : Tendsto (fun t => ‖t⁻¹ • (oscillatorSemigroup t (x : Lp ℝ 2 (volume : Measure ℝ)) - (x : Lp ℝ 2 (volume : Measure ℝ))) - -harmonicOscillatorL2 x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) :=
    hlim.congr' (eventually_nhdsWithin_of_forall fun t ht => (hsq t ht).symm)
  have h3 := (continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

/-- `s e^{−s} ≤ e^{−1}` for real `s`. -/
theorem mul_exp_neg_le_exp_neg_one (s : ℝ) : s * Real.exp (-s) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (s - 1)
  have hp := Real.exp_pos (-s)
  have : s * Real.exp (-s) ≤ Real.exp (s - 1) * Real.exp (-s) := by nlinarith
  rwa [← Real.exp_add, show s - 1 + -s = -1 by ring] at this

/-- The multiplier `λ ↦ max(λ, 1) e^{−t max(λ, 1)}` of `H e^{−tH}`. -/
def oscillatorSmoothingMultiplier (t lam : ℝ) : ℝ := max lam 1 * Real.exp (-(t * max lam 1))

theorem abs_oscillatorSmoothingMultiplier_le {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    |oscillatorSmoothingMultiplier t lam| ≤ (Real.exp 1 * t)⁻¹ := by
  have hm : 0 < max lam 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  rw [oscillatorSmoothingMultiplier, abs_of_pos (mul_pos hm (Real.exp_pos _))]
  have h := mul_exp_neg_le_exp_neg_one (t * max lam 1)
  rw [Real.exp_neg 1] at h
  rw [mul_inv, show (Real.exp 1)⁻¹ * t⁻¹ = (Real.exp 1)⁻¹ / t by ring, le_div_iff₀ ht]
  linarith [h, show max lam 1 * Real.exp (-(t * max lam 1)) * t =
    t * max lam 1 * Real.exp (-(t * max lam 1)) by ring]

/-- **The oscillator semigroup is smoothing**: for `t > 0`, `e^{−tH} x` lies in the domain of `H`,
with `H e^{−tH} x` the functional calculus at `λ e^{−tλ}`; so `‖H e^{−tH} x‖ ≤ (e t)⁻¹ ‖x‖`. -/
theorem mem_graph_oscillatorSemigroup {t : ℝ} (ht : 0 < t) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    (oscillatorSemigroup t x, diagonalCalc hermiteLine (fun k : ℕ => (2 * k + 1 : ℝ))
      (oscillatorSmoothingMultiplier t) x) ∈ harmonicOscillatorL2.graph := by
  set μ : ℕ → ℝ := fun k => (2 * k + 1 : ℝ)
  have hμ1 : ∀ k, 1 ≤ μ k := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k; simp only [μ]; linarith
  have hproj : ∀ k, (hermiteLine k).starProjection (diagonalCalc hermiteLine μ
      (oscillatorSmoothingMultiplier t) x) = μ k • (hermiteLine k).starProjection
        (oscillatorSemigroup t x) := fun k => by
    rw [starProjection_diagonalCalc hermiteLine_isHilbertSum _
      (abs_oscillatorSmoothingMultiplier_le ht), oscillatorSemigroup,
      starProjection_diagonalCalc hermiteLine_isHilbertSum _ (abs_oscillatorHeatMultiplier_le ht.le),
      smul_smul, oscillatorSmoothingMultiplier, oscillatorHeatMultiplier, max_eq_left (hμ1 k)]
  refine (mem_graph_diagonalOperator_iff _ hermiteLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (diagonalCalc hermiteLine μ (oscillatorSmoothingMultiplier t) x)).summable.congr fun k => by
      rw [hproj]

theorem norm_oscillatorSmoothing_le {t : ℝ} (ht : 0 < t) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖diagonalCalc hermiteLine (fun k : ℕ => (2 * k + 1 : ℝ)) (oscillatorSmoothingMultiplier t) x‖ ≤
      (Real.exp 1 * t)⁻¹ * ‖x‖ :=
  norm_diagonalCalc_le hermiteLine_isHilbertSum _ (abs_oscillatorSmoothingMultiplier_le ht) x

/-! ### The resolvent -/

/-- The resolvent multiplier `t ↦ 1/(max(t, 1) − λ)`, `1/(t − λ)` on the spectrum of `H`. -/
def oscillatorResolventMultiplier (lam t : ℝ) : ℝ := (max t 1 - lam)⁻¹

theorem abs_oscillatorResolventMultiplier_le {lam : ℝ} (hl : lam < 1) (t : ℝ) :
    |oscillatorResolventMultiplier lam t| ≤ (1 - lam)⁻¹ := by
  have h1 : 0 < 1 - lam := by linarith
  have h2 : 1 - lam ≤ max t 1 - lam := by linarith [le_max_right t 1]
  rw [oscillatorResolventMultiplier, abs_of_pos (inv_pos.2 (h1.trans_le h2))]
  exact inv_anti₀ h1 h2

/-- **The resolvent of the harmonic oscillator**, `(H − λ)⁻¹` for `λ < 1`. -/
def oscillatorResolvent (lam : ℝ) (x : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  diagonalCalc hermiteLine (fun k : ℕ => (2 * k + 1 : ℝ)) (oscillatorResolventMultiplier lam) x

/-- **`‖(H − λ)⁻¹ x‖ ≤ ‖x‖/(1 − λ)`** for `λ < 1`. -/
theorem norm_oscillatorResolvent_le {lam : ℝ} (hl : lam < 1) (x : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖oscillatorResolvent lam x‖ ≤ (1 - lam)⁻¹ * ‖x‖ :=
  norm_diagonalCalc_le hermiteLine_isHilbertSum _ (abs_oscillatorResolventMultiplier_le hl) x

/-- **`(H − λ)⁻¹` inverts `H − λ`** for `λ < 1`: `(H − λ)⁻¹ x` lies in the domain of `H`, and
`H (H − λ)⁻¹ x − λ (H − λ)⁻¹ x = x`, so `λ < 1` is not in the spectrum. -/
theorem harmonicOscillatorL2_oscillatorResolvent {lam : ℝ} (hl : lam < 1)
    (x : Lp ℝ 2 (volume : Measure ℝ)) :
    (oscillatorResolvent lam x, x + lam • oscillatorResolvent lam x) ∈ harmonicOscillatorL2.graph := by
  set μ : ℕ → ℝ := fun k => (2 * k + 1 : ℝ)
  have hμ1 : ∀ k, 1 ≤ μ k := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k; simp only [μ]; linarith
  have hne : ∀ k, μ k - lam ≠ 0 := fun k => by have := hμ1 k; linarith
  have hP : ∀ k, (hermiteLine k).starProjection (oscillatorResolvent lam x) =
      (μ k - lam)⁻¹ • (hermiteLine k).starProjection x := fun k => by
    rw [oscillatorResolvent, starProjection_diagonalCalc hermiteLine_isHilbertSum _
      (abs_oscillatorResolventMultiplier_le hl), oscillatorResolventMultiplier,
      max_eq_left (hμ1 k)]
  have hproj : ∀ k, (hermiteLine k).starProjection (x + lam • oscillatorResolvent lam x) =
      μ k • (hermiteLine k).starProjection (oscillatorResolvent lam x) := fun k => by
    rw [map_add, map_smul, hP, smul_smul, smul_smul]
    have h : μ k * (μ k - lam)⁻¹ = 1 + lam * (μ k - lam)⁻¹ := by field_simp [hne k]; ring
    rw [h, add_smul, one_smul]
  refine (mem_graph_diagonalOperator_iff _ hermiteLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (x + lam • oscillatorResolvent lam x)).summable.congr fun k => by rw [hproj]

/-- **`(H − λ)⁻¹` is a left inverse too**: `(H − λ)⁻¹ (H y − λ y) = y` for `y` in the domain of
`H`, `λ < 1`; with `harmonicOscillatorL2_oscillatorResolvent`, `H − λ` is a bijection of the
domain onto `L²(ℝ)` with bounded inverse. -/
theorem oscillatorResolvent_harmonicOscillatorL2 {lam : ℝ} (hl : lam < 1)
    (y : harmonicOscillatorL2.domain) :
    oscillatorResolvent lam (harmonicOscillatorL2 y - lam • (y : Lp ℝ 2 (volume : Measure ℝ))) =
      y := by
  refine eq_of_starProjection_eq hermiteLine_isHilbertSum fun k => ?_
  have hμ : (1 : ℝ) ≤ 2 * k + 1 := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hne : (2 * k + 1 : ℝ) - lam ≠ 0 := by linarith
  have hP : (hermiteLine k).starProjection (harmonicOscillatorL2 y) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection (y : Lp ℝ 2 (volume : Measure ℝ)) :=
    starProjection_diagonalOperator hermiteLine_isHilbertSum.OrthogonalFamily
      (fun k : ℕ => (2 * k + 1 : ℝ)) y k
  rw [oscillatorResolvent, starProjection_diagonalCalc hermiteLine_isHilbertSum _
    (abs_oscillatorResolventMultiplier_le hl), oscillatorResolventMultiplier, max_eq_left hμ,
    map_sub, map_smul, hP, ← sub_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- `H − λ` is injective on the domain for `λ < 1`. -/
theorem eq_zero_of_harmonicOscillatorL2_eq_smul {lam : ℝ} (hl : lam < 1)
    {y : harmonicOscillatorL2.domain}
    (hy : harmonicOscillatorL2 y = lam • (y : Lp ℝ 2 (volume : Measure ℝ))) :
    (y : Lp ℝ 2 (volume : Measure ℝ)) = 0 := by
  rw [← oscillatorResolvent_harmonicOscillatorL2 hl y, hy, sub_self, oscillatorResolvent,
    diagonalCalc]
  simp [calcTerm]

/-! ### The domain: `W^{2,2}` functions with `y² f ∈ L²` -/

theorem contDiff_hermiteFunction (k : ℕ) : ContDiff ℝ ∞ (hermiteFunction k) := by
  unfold hermiteFunction
  have h := (Polynomial.contDiff_aeval (𝕜 := ℝ) (hermite k) ∞).comp
    (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun y : ℝ => √2 * y)
  exact (contDiff_const.mul h).mul (by fun_prop)

theorem memLp_deriv_hermiteFunction (k : ℕ) : MemLp (deriv (hermiteFunction k)) 2 volume := by
  rw [deriv_hermiteFunction]
  exact (memLp_mul_hermiteFunction k).sub (memLp_hermiteFunction (k + 1))

theorem contDiff_deriv_hermiteFunction (k : ℕ) : ContDiff ℝ ∞ (deriv (hermiteFunction k)) := by
  rw [deriv_hermiteFunction]
  exact (contDiff_id.mul (contDiff_hermiteFunction k)).sub (contDiff_hermiteFunction (k + 1))

/-- **Moving two weak derivatives onto `hₖ`**: `∫ f″ hₖ = ∫ f hₖ″`. -/
theorem integral_mul_hermiteFunction_of_isWeakDeriv {f f₁ f₂ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (h₁ : IsWeakDeriv f f₁)
    (h₂ : IsWeakDeriv f₁ f₂) (k : ℕ) :
    ∫ y, f₂ y * hermiteFunction k y = ∫ y, f y * deriv (deriv (hermiteFunction k)) y := by
  have hdd : MemLp (deriv (deriv (hermiteFunction k))) 2 volume := by
    have : deriv (deriv (hermiteFunction k)) =
        fun y => (y ^ 2 - (2 * k + 1)) * hermiteFunction k y := funext fun y => by
      have := hermiteFunction_harmonicOscillator k y; linarith
    rw [this]
    have hA : MemLp (fun y => y ^ 2 * hermiteFunction k y) 2 volume :=
      ((memLp_pow_mul_aeval_mul_gaussian 2 (hermite k) √2).const_mul (√2 ^ k)).ae_eq
        (Filter.Eventually.of_forall fun y => by simp only [hermiteFunction]; ring)
    exact (hA.sub ((memLp_hermiteFunction k).const_mul (2 * k + 1))).ae_eq
      (Filter.Eventually.of_forall fun y => by simp only [Pi.sub_apply]; ring)
  have e1 := h₂.integral_mul_deriv (contDiff_hermiteFunction k)
    (hf₁.integrable_mul (memLp_deriv_hermiteFunction k)) (hf₁.integrable_mul (memLp_hermiteFunction k))
    (hf₂.integrable_mul (memLp_hermiteFunction k))
  have e2 := h₁.integral_mul_deriv (contDiff_deriv_hermiteFunction k) (hf.integrable_mul hdd)
    (hf.integrable_mul (memLp_deriv_hermiteFunction k))
    (hf₁.integrable_mul (memLp_deriv_hermiteFunction k))
  linarith

theorem inner_hermiteLpR_toLp {g : ℝ → ℝ} (hg : MemLp g 2 volume) (k : ℕ) :
    inner ℝ (hermiteLpR k) (hg.toLp g) = ∫ y, hermiteFunction k y * g y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_hermiteFunction k).coeFn_toLp, hg.coeFn_toLp] with y h1 h2
  change inner ℝ (((memLp_hermiteFunction k).toLp _ : ℝ → ℝ) y) ((hg.toLp g : ℝ → ℝ) y) = _
  rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply', conj_trivial]
  rfl

theorem memLp_deriv_deriv_hermiteFunction (k : ℕ) :
    MemLp (deriv (deriv (hermiteFunction k))) 2 volume := by
  have : deriv (deriv (hermiteFunction k)) =
      fun y => y ^ 2 * hermiteFunction k y - (2 * k + 1) * hermiteFunction k y :=
    funext fun y => by have := hermiteFunction_harmonicOscillator k y; linarith
  rw [this]
  exact (((memLp_pow_mul_aeval_mul_gaussian 2 (hermite k) √2).const_mul (√2 ^ k)).ae_eq
    (Filter.Eventually.of_forall fun y => by simp only [hermiteFunction]; ring)).sub
    ((memLp_hermiteFunction k).const_mul _)

/-- `∫ hₖ (−f″ + y² f) = (2k + 1) ∫ hₖ f` for `f, f′, f″ ∈ L²`, the derivatives weak. -/
theorem integral_hermiteFunction_mul_oscillator {f f₁ f₂ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (h₁ : IsWeakDeriv f f₁)
    (h₂ : IsWeakDeriv f₁ f₂) (k : ℕ) :
    ∫ y, hermiteFunction k y * (-f₂ y + y ^ 2 * f y) =
      (2 * k + 1 : ℝ) * ∫ y, hermiteFunction k y * f y := by
  have hI := integral_mul_hermiteFunction_of_isWeakDeriv hf hf₁ hf₂ h₁ h₂ k
  have i1 : Integrable fun y => f₂ y * hermiteFunction k y :=
    hf₂.integrable_mul (memLp_hermiteFunction k)
  have i2 : Integrable fun y => f y * deriv (deriv (hermiteFunction k)) y :=
    hf.integrable_mul (memLp_deriv_deriv_hermiteFunction k)
  have i3 : Integrable fun y => hermiteFunction k y * f y :=
    (memLp_hermiteFunction k).integrable_mul hf
  have hpt : ∀ y, hermiteFunction k y * (-f₂ y + y ^ 2 * f y) =
      -(f₂ y * hermiteFunction k y) + (f y * deriv (deriv (hermiteFunction k)) y +
        (2 * k + 1 : ℝ) * (hermiteFunction k y * f y)) := fun y => by
    have := hermiteFunction_harmonicOscillator k y
    linear_combination (f y) * this
  simp_rw [hpt]
  have e1 := integral_add i1.neg (i2.add (i3.const_mul (2 * k + 1 : ℝ)))
  have e2 := integral_add i2 (i3.const_mul (2 * k + 1 : ℝ))
  simp only [Pi.add_apply, Pi.neg_apply] at e1 e2
  rw [e1, e2, integral_neg, integral_const_mul, hI]
  ring

theorem starProjection_hermiteLine (k : ℕ) (w : Lp ℝ 2 (volume : Measure ℝ)) :
    (hermiteLine k).starProjection w =
      (inner ℝ (hermiteLpR k) w / ‖hermiteLpR k‖ ^ 2) • hermiteLpR k := by
  have h := Submodule.starProjection_singleton ℝ (v := hermiteLpR k) w
  simp only [RCLike.ofReal_real_eq_id, id] at h
  convert h
  rfl

/-- **The oscillator on `W^{2,2}` with `y² f ∈ L²`**: if `f, f′, f″ ∈ L²(ℝ)`, the derivatives
weak, and `−f″ + y² f ∈ L²` (equivalently `y² f ∈ L²`), then `f` lies in the domain of `H` and
`H f = −f″ + y² f`. -/
theorem mem_graph_harmonicOscillatorL2 {f f₁ f₂ : ℝ → ℝ} (hf : MemLp f 2 volume)
    (hf₁ : MemLp f₁ 2 volume) (hf₂ : MemLp f₂ 2 volume) (h₁ : IsWeakDeriv f f₁)
    (h₂ : IsWeakDeriv f₁ f₂) (hg : MemLp (fun y => -f₂ y + y ^ 2 * f y) 2 volume) :
    (hf.toLp f, hg.toLp _) ∈ harmonicOscillatorL2.graph := by
  have hproj : ∀ k : ℕ, (hermiteLine k).starProjection (hg.toLp _) =
      (2 * k + 1 : ℝ) • (hermiteLine k).starProjection (hf.toLp f) := fun k => by
    rw [starProjection_hermiteLine, starProjection_hermiteLine, smul_smul, inner_hermiteLpR_toLp,
      inner_hermiteLpR_toLp, integral_hermiteFunction_mul_oscillator hf hf₁ hf₂ h₁ h₂]
    ring_nf
  refine (mem_graph_diagonalOperator_iff _ hermiteLine_isHilbertSum).2 ⟨?_, hproj⟩
  exact (hasSum_norm_sq_starProjection_of_isHilbertSum hermiteLine_isHilbertSum
    (hg.toLp _)).summable.congr fun k => by rw [hproj]

/-! ### Test functions -/

/-- **Test functions lie in the domain**: for `φ` smooth with compact support, `H φ = −φ″ + y² φ`. -/
theorem mem_graph_harmonicOscillatorL2_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hm : MemLp φ 2 volume)
    (hg : MemLp (fun y => -deriv (deriv φ) y + y ^ 2 * φ y) 2 volume) :
    (hm.toLp φ, hg.toLp _) ∈ harmonicOscillatorL2.graph := by
  have h1 : ContDiff ℝ ∞ (deriv φ) := hφ.iterate_deriv 1
  have h2 : ContDiff ℝ ∞ (deriv (deriv φ)) := hφ.iterate_deriv 2
  have m1 : MemLp (deriv φ) 2 volume := h1.continuous.memLp_of_hasCompactSupport hc.deriv
  have m2 : MemLp (deriv (deriv φ)) 2 volume :=
    h2.continuous.memLp_of_hasCompactSupport hc.deriv.deriv
  have d1 : ∀ y, HasDerivAt φ (deriv φ y) y := fun y =>
    (hφ.differentiable (by simp) y).hasDerivAt
  have d2 : ∀ y, HasDerivAt (deriv φ) (deriv (deriv φ) y) y := fun y =>
    (h1.differentiable (by simp) y).hasDerivAt
  exact mem_graph_harmonicOscillatorL2 hm m1 m2 (isWeakDeriv_of_hasDerivAt hm m1 d1)
    (isWeakDeriv_of_hasDerivAt m1 m2 d2) hg

/-! ### Cutoffs -/

/-- `‖e_n‖_{L²} → 0` for `e_n → 0` pointwise under a square-integrable bound. -/
theorem tendsto_norm_toLp_of_dominated {e : ℕ → ℝ → ℝ} (he : ∀ n, MemLp (e n) 2 volume)
    {G : ℝ → ℝ} (hG : MemLp G 2 volume) (hb : ∀ n y, |e n y| ≤ G y)
    (hl : ∀ y, Tendsto (fun n => e n y) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(he n).toLp (e n)‖) atTop (𝓝 0) := by
  have hsq : ∀ n, ‖(he n).toLp (e n)‖ ^ 2 = ∫ y, e n y ^ 2 := fun n => by
    rw [norm_sq_Lp_eq]
    exact integral_congr_ae ((he n).coeFn_toLp.mono fun y hy => by simp only [hy])
  have hI : Tendsto (fun n => ∫ y, e n y ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (fun y => G y ^ 2)
      (fun n => ((he n).aestronglyMeasurable.pow 2)) hG.integrable_sq
      (fun n => Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, Pi.pow_apply, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb n y) 2)
      (Eventually.of_forall fun y => by simpa using (hl y).pow 2)
    simpa using this
  have h2 : Tendsto (fun n => ‖(he n).toLp (e n)‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]; exact hI
  have h3 := (continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h3
  exact h3

/-- The cutoff `χ`, `1` on `[−1, 1]`, supported in `[−2, 2]`. -/
def oscillatorCutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

theorem hasDerivAt_of_contDiff {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (y : ℝ) :
    HasDerivAt u (deriv u y) y :=
  (hu.differentiable (by simp) y).hasDerivAt

/-- `(χ(c ·) u)″ = c² χ″(c ·) u + 2c χ′(c ·) u′ + χ(c ·) u″` for smooth `u`. -/
theorem deriv_deriv_cutoff_mul {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (c y : ℝ) :
    deriv (deriv fun t => oscillatorCutoff (c * t) * u t) y =
      c ^ 2 * deriv (deriv oscillatorCutoff) (c * y) * u y +
        2 * c * deriv oscillatorCutoff (c * y) * deriv u y +
        oscillatorCutoff (c * y) * deriv (deriv u) y := by
  set χ := oscillatorCutoff
  have hχ : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ1 : ContDiff ℝ ∞ (deriv χ) := hχ.iterate_deriv 1
  have hu1 : ContDiff ℝ ∞ (deriv u) := hu.iterate_deriv 1
  have hl : ∀ t, HasDerivAt (fun t : ℝ => c * t) c t := fun t => by
    simpa using (hasDerivAt_id t).const_mul c
  have h1 : deriv (fun t => χ (c * t) * u t) =
      fun t => c * deriv χ (c * t) * u t + χ (c * t) * deriv u t := funext fun t => by
    have := ((hasDerivAt_of_contDiff hχ (c * t)).comp t (hl t)).mul (hasDerivAt_of_contDiff hu t)
    refine HasDerivAt.deriv ?_
    convert this using 1
    · funext t; simp only [Pi.mul_apply, Function.comp_apply]
    · simp only [Function.comp_apply]; ring
  rw [h1]
  have h2 := (((hasDerivAt_of_contDiff hχ1 (c * y)).comp y (hl y)).const_mul c).mul
    (hasDerivAt_of_contDiff hu y)
  have h3 := ((hasDerivAt_of_contDiff hχ (c * y)).comp y (hl y)).mul (hasDerivAt_of_contDiff hu1 y)
  refine HasDerivAt.deriv ?_
  convert h2.add h3 using 1
  · funext t; simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply]
  · simp only [Function.comp_apply]; ring

/-- The cutoff Hermite functions `χ(cₙ y) hₖ(y)`, `cₙ = 1/(n + 1)`. -/
def cutoffHermite (k n : ℕ) (y : ℝ) : ℝ :=
  oscillatorCutoff (((n : ℝ) + 1)⁻¹ * y) * hermiteFunction k y

theorem contDiff_cutoffHermite (k n : ℕ) : ContDiff ℝ ∞ (cutoffHermite k n) :=
  (oscillatorCutoff.contDiff.comp (contDiff_const.mul contDiff_id)).mul (contDiff_hermiteFunction k)

theorem hasCompactSupport_cutoffHermite (k n : ℕ) : HasCompactSupport (cutoffHermite k n) := by
  have : HasCompactSupport fun y : ℝ => oscillatorCutoff (((n : ℝ) + 1)⁻¹ • y) :=
    oscillatorCutoff.hasCompactSupport.comp_smul (by positivity)
  simp only [smul_eq_mul] at this
  exact this.mul_right

theorem memLp_cutoffHermite (k n : ℕ) : MemLp (cutoffHermite k n) 2 volume :=
  (contDiff_cutoffHermite k n).continuous.memLp_of_hasCompactSupport
    (hasCompactSupport_cutoffHermite k n)

/-- `−φ″ + y² φ` for `φ = χ(cₙ ·) hₖ`. -/
def cutoffHermiteOsc (k n : ℕ) (y : ℝ) : ℝ :=
  -deriv (deriv (cutoffHermite k n)) y + y ^ 2 * cutoffHermite k n y

theorem memLp_cutoffHermiteOsc (k n : ℕ) : MemLp (cutoffHermiteOsc k n) 2 volume := by
  have hc := hasCompactSupport_cutoffHermite k n
  refine Continuous.memLp_of_hasCompactSupport ?_ ?_
  · exact ((contDiff_cutoffHermite k n).iterate_deriv 2).continuous.neg.add
      ((continuous_pow 2).mul (contDiff_cutoffHermite k n).continuous)
  · exact hc.deriv.deriv.neg.add hc.mul_left

theorem cutoffHermiteOsc_sub (k n : ℕ) (y : ℝ) :
    cutoffHermiteOsc k n y - (2 * k + 1) * hermiteFunction k y =
      (2 * k + 1) * (oscillatorCutoff (((n : ℝ) + 1)⁻¹ * y) - 1) * hermiteFunction k y -
        2 * ((n : ℝ) + 1)⁻¹ * deriv oscillatorCutoff (((n : ℝ) + 1)⁻¹ * y) *
          deriv (hermiteFunction k) y -
        (((n : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv oscillatorCutoff) (((n : ℝ) + 1)⁻¹ * y) *
          hermiteFunction k y := by
  have hd := deriv_deriv_cutoff_mul (contDiff_hermiteFunction k) (((n : ℝ) + 1)⁻¹) y
  have ho := hermiteFunction_harmonicOscillator k y
  rw [cutoffHermiteOsc, show cutoffHermite k n = fun t =>
    oscillatorCutoff (((n : ℝ) + 1)⁻¹ * t) * hermiteFunction k t from rfl, hd]
  linear_combination oscillatorCutoff (((n : ℝ) + 1)⁻¹ * y) * ho

theorem tendsto_inv_nat_add_one : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => by simp

theorem tendsto_oscillatorCutoff (y : ℝ) :
    Tendsto (fun n : ℕ => oscillatorCutoff (((n : ℝ) + 1)⁻¹ * y)) atTop (𝓝 1) := by
  have h0 : oscillatorCutoff 0 = 1 := oscillatorCutoff.one_of_mem_closedBall (by simp [oscillatorCutoff])
  have := (oscillatorCutoff.continuous.tendsto 0).comp (by simpa using tendsto_inv_nat_add_one.mul_const y)
  rwa [h0] at this

/-- **`χ(cₙ ·) hₖ → hₖ` in `L²`**. -/
theorem tendsto_cutoffHermite (k : ℕ) :
    Tendsto (fun n => (memLp_cutoffHermite k n).toLp _) atTop (𝓝 (hermiteLpR k)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : ∀ n, MemLp (fun y => cutoffHermite k n y - hermiteFunction k y) 2 volume := fun n =>
    (memLp_cutoffHermite k n).sub (memLp_hermiteFunction k)
  have hrw : ∀ n, (memLp_cutoffHermite k n).toLp _ - hermiteLpR k = (he n).toLp _ := fun n => by
    rw [hermiteLpR, ← MemLp.toLp_sub]; rfl
  simp_rw [hrw]
  refine tendsto_norm_toLp_of_dominated he (memLp_hermiteFunction k).norm (fun n y => ?_)
    (fun y => ?_)
  · have h1 := oscillatorCutoff.nonneg (x := ((n : ℝ) + 1)⁻¹ * y)
    have h2 := oscillatorCutoff.le_one (x := ((n : ℝ) + 1)⁻¹ * y)
    rw [show cutoffHermite k n y - hermiteFunction k y =
      (oscillatorCutoff (((n : ℝ) + 1)⁻¹ * y) - 1) * hermiteFunction k y by
        rw [cutoffHermite]; ring, abs_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le]; constructor <;> linarith)
  · have := ((tendsto_oscillatorCutoff y).sub_const 1).mul_const (hermiteFunction k y)
    simp only [sub_self, zero_mul] at this
    refine this.congr fun n => ?_
    rw [cutoffHermite]; ring

theorem inv_nat_add_one_mem_Icc (n : ℕ) : 0 ≤ ((n : ℝ) + 1)⁻¹ ∧ ((n : ℝ) + 1)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)])⟩

/-- **`−(χ(cₙ ·) hₖ)″ + y² χ(cₙ ·) hₖ → (2k + 1) hₖ` in `L²`**. -/
theorem tendsto_cutoffHermiteOsc (k : ℕ) :
    Tendsto (fun n => (memLp_cutoffHermiteOsc k n).toLp _) atTop
      (𝓝 ((2 * k + 1 : ℝ) • hermiteLpR k)) := by
  set χ := oscillatorCutoff
  obtain ⟨B₁, hB₁⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous
    ((χ.contDiff.iterate_deriv 1).continuous)
  obtain ⟨B₂, hB₂⟩ := χ.hasCompactSupport.deriv.deriv.exists_bound_of_continuous
    ((χ.contDiff.iterate_deriv 2).continuous)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have he : ∀ n, MemLp (fun y => cutoffHermiteOsc k n y - (2 * k + 1) * hermiteFunction k y) 2
      volume := fun n => (memLp_cutoffHermiteOsc k n).sub ((memLp_hermiteFunction k).const_mul _)
  have hrw : ∀ n, (memLp_cutoffHermiteOsc k n).toLp _ - (2 * k + 1 : ℝ) • hermiteLpR k =
      (he n).toLp _ := fun n => by
    rw [hermiteLpR, ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]; rfl
  simp_rw [hrw]
  have hG : MemLp (fun y => (2 * k + 1 + B₂) * ‖hermiteFunction k y‖ +
      2 * B₁ * ‖deriv (hermiteFunction k) y‖) 2 volume :=
    ((memLp_hermiteFunction k).norm.const_mul _).add
      ((memLp_deriv_hermiteFunction k).norm.const_mul _)
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 0)
  have hB₂0 : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ 0)
  refine tendsto_norm_toLp_of_dominated he hG (fun n y => ?_) (fun y => ?_)
  · obtain ⟨hc0, hc1⟩ := inv_nat_add_one_mem_Icc n
    set c := ((n : ℝ) + 1)⁻¹
    rw [cutoffHermiteOsc_sub]
    have h1 := χ.nonneg (x := c * y)
    have h2 := χ.le_one (x := c * y)
    have a1 : |χ (c * y) - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have a2 : |deriv χ (c * y)| ≤ B₁ := by simpa using hB₁ (c * y)
    have a3 : |deriv (deriv χ) (c * y)| ≤ B₂ := by simpa using hB₂ (c * y)
    have hc2 : c ^ 2 ≤ 1 := by nlinarith
    simp only [Real.norm_eq_abs]
    calc |(2 * k + 1) * (χ (c * y) - 1) * hermiteFunction k y -
            2 * c * deriv χ (c * y) * deriv (hermiteFunction k) y -
            c ^ 2 * deriv (deriv χ) (c * y) * hermiteFunction k y|
        ≤ (2 * k + 1) * |χ (c * y) - 1| * |hermiteFunction k y| +
            2 * c * |deriv χ (c * y)| * |deriv (hermiteFunction k) y| +
            c ^ 2 * |deriv (deriv χ) (c * y)| * |hermiteFunction k y| := by
          have hk : (0 : ℝ) ≤ 2 * k + 1 := by positivity
          refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg hk]
          · rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0]; norm_num
          · rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg c)]
      _ ≤ (2 * k + 1) * 1 * |hermiteFunction k y| + 2 * 1 * B₁ * |deriv (hermiteFunction k) y| +
            1 * B₂ * |hermiteFunction k y| := by
          have hk : (0 : ℝ) ≤ 2 * k + 1 := by positivity
          gcongr
      _ = _ := by ring
  · have t1 := ((tendsto_oscillatorCutoff y).sub_const 1).const_mul (2 * k + 1 : ℝ)
    have t2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * deriv χ (((n : ℝ) + 1)⁻¹ * y)) atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * B₁) (fun n => by
        rw [norm_mul, Real.norm_of_nonneg (inv_nat_add_one_mem_Icc n).1]
        exact mul_le_mul_of_nonneg_left (hB₁ _) (inv_nat_add_one_mem_Icc n).1)
        (by simpa using tendsto_inv_nat_add_one.mul_const B₁)
    have t3 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 * deriv (deriv χ) (((n : ℝ) + 1)⁻¹ * y))
        atTop (𝓝 0) :=
      squeeze_zero_norm (a := fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2 * B₂) (fun n => by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hB₂ _) (sq_nonneg _))
        (by simpa using (tendsto_inv_nat_add_one.pow 2).mul_const B₂)
    have := ((t1.mul_const (hermiteFunction k y)).sub
      ((t2.const_mul 2).mul_const (deriv (hermiteFunction k) y))).sub
      (t3.mul_const (hermiteFunction k y))
    simp only [sub_self, mul_zero, zero_mul] at this
    refine this.congr fun n => ?_
    rw [cutoffHermiteOsc_sub]; ring

/-! ### Essential self-adjointness on test functions -/

/-- The span of the classes of the smooth compactly supported functions in `L²(ℝ)`. -/
def testFunctionLp : Submodule ℝ (Lp ℝ 2 (volume : Measure ℝ)) :=
  Submodule.span ℝ {F | ∃ (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
    F = (hφ.continuous.memLp_of_hasCompactSupport hc).toLp φ}

theorem graph_harmonicOscillatorL2_testFunction {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    ((hφ.continuous.memLp_of_hasCompactSupport hc : MemLp φ 2 volume).toLp φ,
      (((hφ.iterate_deriv 2).continuous.neg.add ((continuous_pow 2).mul hφ.continuous)).memLp_of_hasCompactSupport
        (hc.deriv.deriv.neg.add hc.mul_left) : MemLp (fun y => -deriv (deriv φ) y + y ^ 2 * φ y) 2
          volume).toLp _) ∈ harmonicOscillatorL2.graph :=
  mem_graph_harmonicOscillatorL2_of_contDiff hφ hc _ _

theorem testFunctionLp_le_domain : testFunctionLp ≤ harmonicOscillatorL2.domain :=
  Submodule.span_le.2 (by
    rintro _ ⟨φ, hφ, hc, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (graph_harmonicOscillatorL2_testFunction hφ hc))

theorem linearPMap_closure_eq_self_of_isClosed {T : Lp ℝ 2 (volume : Measure ℝ) →ₗ.[ℝ]
    Lp ℝ 2 (volume : Measure ℝ)} (hT : T.IsClosed) : T.closure = T :=
  LinearPMap.eq_of_eq_graph (by
    rw [← hT.isClosable.graph_closure_eq_closure_graph]
    exact IsClosed.submodule_topologicalClosure_eq hT)

/-- **The harmonic oscillator is essentially self-adjoint on the test functions**: `H`
restricted to the smooth compactly supported functions, where it is `−d²/dy² + y²`, has closure
`H`. The cutoffs `χ(y/(n + 1)) hₖ` converge to `hₖ` in the graph norm, so the closure contains
every `ℝ hₖ`, a core. -/
theorem closure_domRestrict_testFunctionLp :
    (harmonicOscillatorL2.domRestrict testFunctionLp).closure = harmonicOscillatorL2 := by
  set S := harmonicOscillatorL2.domRestrict testFunctionLp
  have hHc : harmonicOscillatorL2.IsClosed := isSelfAdjoint_harmonicOscillatorL2.isClosed
  have hS : S.IsClosable := hHc.isClosable.leIsClosable LinearPMap.domRestrict_le
  have hle : S.closure ≤ harmonicOscillatorL2 := by
    have := hHc.isClosable.closure_mono (LinearPMap.domRestrict_le : S ≤ harmonicOscillatorL2)
    rwa [linearPMap_closure_eq_self_of_isClosed hHc] at this
  -- `(hₖ, (2k + 1) hₖ)` lies in the closure of the graph of `S`
  have hk : ∀ k : ℕ, (hermiteLpR k, (2 * k + 1 : ℝ) • hermiteLpR k) ∈ S.closure.graph := by
    intro k
    rw [← hS.graph_closure_eq_closure_graph]
    refine mem_closure_of_tendsto ((tendsto_cutoffHermite k).prodMk_nhds (tendsto_cutoffHermiteOsc k))
      (Eventually.of_forall fun n => ?_)
    have hφ := contDiff_cutoffHermite k n
    have hc := hasCompactSupport_cutoffHermite k n
    have hG := graph_harmonicOscillatorL2_testFunction hφ hc
    have hD : (memLp_cutoffHermite k n).toLp (cutoffHermite k n) ∈ testFunctionLp :=
      Submodule.subset_span ⟨_, hφ, hc, rfl⟩
    obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 hG
    have hxD : (x : Lp ℝ 2 (volume : Measure ℝ)) ∈ testFunctionLp := by rw [hx1]; exact hD
    refine (LinearPMap.mem_graph_iff _).2 ⟨⟨x, ⟨hxD, x.2⟩⟩, hx1, ?_⟩
    exact (LinearPMap.domRestrict_apply (y := x) rfl).trans hx2
  have hVS : ∀ k, hermiteLine k ≤ S.closure.domain := fun k => by
    rw [hermiteLine, Submodule.span_singleton_le_iff_mem]
    exact LinearPMap.mem_domain_of_mem_graph (hk k)
  have h := closure_eq_diagonalOperator (fun k : ℕ => (2 * k + 1 : ℝ)) hermiteLine_isHilbertSum
    hle hVS
  rwa [linearPMap_closure_eq_self_of_isClosed hS.closure_isClosed] at h

/-! ### Heisenberg's uncertainty principle -/

/-- **`H ≥ 1` on test functions**: `∫ φ² ≤ ∫ φ′² + ∫ y² φ²`. -/
theorem integral_sq_le_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∫ y, φ y ^ 2 ≤ (∫ y, deriv φ y ^ 2) + ∫ y, y ^ 2 * φ y ^ 2 := by
  have hG := graph_harmonicOscillatorL2_testFunction hφ hc
  obtain ⟨x, hx1, hx2⟩ := (LinearPMap.mem_graph_iff _).1 hG
  have hle := norm_sq_le_inner_harmonicOscillatorL2 x
  rw [hx2, hx1] at hle
  simp only at hle
  rw [norm_sq_Lp_eq, L2.inner_def] at hle
  have hm := (hφ.continuous.memLp_of_hasCompactSupport hc : MemLp φ 2 volume)
  have e1 : ∫ y, ((hm.toLp φ : Lp ℝ 2 volume) : ℝ → ℝ) y ^ 2 = ∫ y, φ y ^ 2 :=
    integral_congr_ae (hm.coeFn_toLp.mono fun y hy => by simp only [hy])
  rw [e1] at hle
  set hg := (((hφ.iterate_deriv 2).continuous.neg.add ((continuous_pow 2).mul hφ.continuous)).memLp_of_hasCompactSupport
    (hc.deriv.deriv.neg.add hc.mul_left) : MemLp (fun y => -deriv (deriv φ) y + y ^ 2 * φ y) 2 volume)
  have e2 : (∫ y, inner ℝ (((hg.toLp _ : Lp ℝ 2 volume) : ℝ → ℝ) y)
      (((hm.toLp φ : Lp ℝ 2 volume) : ℝ → ℝ) y)) =
      ∫ y, (-deriv (deriv φ) y + y ^ 2 * φ y) * φ y := by
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp, hm.coeFn_toLp] with y h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial]
    simp [mul_comm]
  rw [e2] at hle
  -- `−∫ φ″ φ = ∫ φ′²`
  have h1 : ContDiff ℝ ∞ (deriv φ) := hφ.iterate_deriv 1
  have m1 : MemLp (deriv φ) 2 volume := h1.continuous.memLp_of_hasCompactSupport hc.deriv
  have m2 : MemLp (deriv (deriv φ)) 2 volume :=
    (hφ.iterate_deriv 2).continuous.memLp_of_hasCompactSupport hc.deriv.deriv
  have hw := isWeakDeriv_of_hasDerivAt m1 m2 fun y => (h1.differentiable (by simp) y).hasDerivAt
  have hp := hw φ hφ hc
  have i1 : Integrable fun y => deriv (deriv φ) y * φ y := m2.integrable_mul hm
  have i2 : Integrable fun y => y ^ 2 * φ y * φ y :=
    ((continuous_pow 2).mul hφ.continuous |>.mul hφ.continuous).integrable_of_hasCompactSupport
      (hc.mul_left.mul_right)
  have hsplit : (∫ y, (-deriv (deriv φ) y + y ^ 2 * φ y) * φ y) =
      -(∫ y, deriv (deriv φ) y * φ y) + ∫ y, y ^ 2 * φ y ^ 2 := by
    have i2' : Integrable fun y => y ^ 2 * φ y ^ 2 :=
      i2.congr (Eventually.of_forall fun y => by ring)
    rw [show (fun y => (-deriv (deriv φ) y + y ^ 2 * φ y) * φ y) =
      fun y => -(deriv (deriv φ) y * φ y) + y ^ 2 * φ y ^ 2 from funext fun y => by ring]
    have e := integral_add i1.neg i2'
    simp only [Pi.neg_apply] at e
    rw [e, integral_neg]
  rw [hsplit] at hle
  have : (∫ y, deriv φ y * deriv φ y) = ∫ y, deriv φ y ^ 2 := by congr 1; funext y; ring
  linarith

/-- `A ≤ t B + C/t` for every `t > 0` gives `A² ≤ 4BC`, for `A, B, C ≥ 0`. -/
theorem sq_le_four_mul_of_forall_le {A B C : ℝ} (hA0 : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → A ≤ t * B + C / t) : A ^ 2 ≤ 4 * B * C := by
  by_contra hlt
  have hlt := lt_of_not_ge hlt
  rcases le_or_gt A 0 with hA | hA
  · have hA' : A = 0 := le_antisymm hA hA0
    subst hA'
    nlinarith [mul_nonneg hB hC]
  rcases eq_or_lt_of_le hB with hB0 | hB0
  · subst hB0
    have := h (2 * (C + 1) / A) (by positivity)
    rw [mul_zero, zero_add, div_div_eq_mul_div] at this
    have h2 : C * A / (2 * (C + 1)) < A := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have := h (A / (2 * B)) (by positivity)
    have e : A / (2 * B) * B + C / (A / (2 * B)) = A / 2 + 2 * B * C / A := by
      field_simp
    rw [e] at this
    have h2 : 2 * B * C / A < A / 2 := by
      rw [div_lt_iff₀ hA]; nlinarith
    linarith

/-- **Heisenberg's uncertainty principle**: for `φ` smooth with compact support,
`(∫ φ²)² ≤ 4 ∫ φ′² ∫ y² φ²`, from `H ≥ 1` applied to the dilations `φ(λ ·)`. -/
theorem sq_integral_sq_le_of_contDiff {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∫ y, φ y ^ 2) ^ 2 ≤ 4 * (∫ y, deriv φ y ^ 2) * ∫ y, y ^ 2 * φ y ^ 2 := by
  refine sq_le_four_mul_of_forall_le (integral_nonneg fun y => sq_nonneg _)
    (integral_nonneg fun y => sq_nonneg _)
    (integral_nonneg fun y => by positivity) fun t ht => ?_
  set l := Real.sqrt t
  have hl : 0 < l := Real.sqrt_pos.2 ht
  have hl2 : l ^ 2 = t := Real.sq_sqrt ht.le
  have hψ : ContDiff ℝ ∞ fun y => φ (l * y) := hφ.comp (contDiff_const.mul contDiff_id)
  have hψc : HasCompactSupport fun y => φ (l * y) := by
    have := hc.comp_smul hl.ne'
    simpa only [smul_eq_mul] using this
  have h := integral_sq_le_of_contDiff hψ hψc
  have hd : ∀ y, deriv (fun y => φ (l * y)) y = l * deriv φ (l * y) := fun y => by
    have := ((hφ.differentiable (by simp) (l * y)).hasDerivAt).comp y
      ((hasDerivAt_id y).const_mul l)
    rw [show (fun y => φ (l * y)) = φ ∘ HMul.hMul l from rfl, this.deriv, mul_one, mul_comm]
  simp_rw [hd] at h
  have e1 : (∫ y, φ (l * y) ^ 2) = l⁻¹ * ∫ y, φ y ^ 2 := by
    rw [Measure.integral_comp_mul_left (fun y => φ y ^ 2) l, abs_of_pos (inv_pos.2 hl), smul_eq_mul]
  have e2 : (∫ y, (l * deriv φ (l * y)) ^ 2) = l * ∫ y, deriv φ y ^ 2 := by
    rw [show (fun y => (l * deriv φ (l * y)) ^ 2) = fun y => l ^ 2 * deriv φ (l * y) ^ 2 from
      funext fun y => by ring, integral_const_mul,
      Measure.integral_comp_mul_left (fun y => deriv φ y ^ 2) l, abs_of_pos (inv_pos.2 hl),
      smul_eq_mul]
    field_simp
  have e3 : (∫ y, y ^ 2 * φ (l * y) ^ 2) = (l ^ 3)⁻¹ * ∫ y, y ^ 2 * φ y ^ 2 := by
    rw [show (fun y => y ^ 2 * φ (l * y) ^ 2) = fun y => (l ^ 2)⁻¹ * ((l * y) ^ 2 * φ (l * y) ^ 2)
      from funext fun y => by field_simp, integral_const_mul,
      Measure.integral_comp_mul_left (fun y => y ^ 2 * φ y ^ 2) l, abs_of_pos (inv_pos.2 hl),
      smul_eq_mul]
    field_simp
  rw [e1, e2, e3] at h
  have hB : 0 ≤ ∫ y, deriv φ y ^ 2 := integral_nonneg fun y => sq_nonneg _
  have hC : 0 ≤ ∫ y, y ^ 2 * φ y ^ 2 := integral_nonneg fun y => by positivity
  rw [← hl2]
  have h' := mul_le_mul_of_nonneg_left h hl.le
  rw [show l * (l⁻¹ * ∫ y, φ y ^ 2) = ∫ y, φ y ^ 2 by field_simp] at h'
  calc (∫ y, φ y ^ 2) ≤ l * (l * (∫ y, deriv φ y ^ 2) + (l ^ 3)⁻¹ * ∫ y, y ^ 2 * φ y ^ 2) := h'
    _ = l ^ 2 * (∫ y, deriv φ y ^ 2) + (∫ y, y ^ 2 * φ y ^ 2) / l ^ 2 := by field_simp

end CliffordAnalysis
