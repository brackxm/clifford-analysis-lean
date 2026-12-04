/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.SphericalDerivations
public import ClassicalAnalysis.RadialDistribution.RadialDeltaRelations
public import ClassicalAnalysis.DistributionTheory.SingularWeakDerivative
public import ClassicalAnalysis.Algebra.PlaneRotationGenerators

/-!
# Difference quotients of a smooth family of test functions

Clifford-free. For `Φ : ℝ × E → F` smooth with `Φ(t, x) = 0` off a compact `K`, the difference
quotients `θ⁻¹(Φ(θ, ·) − Φ(0, ·))` converge to `∂_tΦ(0, ·)` with every derivative, uniformly:
`‖Dⁱ(θ⁻¹(Φ(θ, ·) − Φ(0, ·)) − ∂_tΦ(0, ·))(x)‖ ≤ Mθ` for `0 < θ ≤ 1`
(`exists_norm_iteratedFDeriv_diffQuot_sub_le`) — the `x`-derivatives commute with `∂_t` by the
symmetry of the iterated derivative (`iteratedFDeriv_slice`, `hasDerivAt_iteratedFDeriv_slice`),
and the mean value inequality twice. With the finite order of a continuous functional on the test
functions supported in a compact set (`exists_bound_of_continuous`), `t ↦ T(Φ(t, ·))` has
derivative `T(∂_tΦ(0, ·))` at `0` (`hasDerivWithinAt_apply_of_family` from the right,
`hasDerivAt_apply_of_family` two-sided through `Φ(−t, x)`), so a continuous functional invariant
under the family has `T(∂_tΦ(0, ·)) = 0` (`apply_eq_zero_of_forall_apply_eq`).

On `ℝ^m` the rotations `R_θ` of the `(xⱼ, xₖ)`-plane give `∂_θφ(R_θx)|_{θ=0} = L_{jk}φ`,
`L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`, and `d/dθ T(φ∘R_θ) = T(L_{jk}(φ∘R_θ))` at every `θ` by the group law
(`hasDerivAt_apply_comp_planeRotation`): for a continuous functional, `T(φ∘R_θ) = Tφ` for all `θ`
and `φ` if and only if `T(L_{jk}φ) = 0` for all `φ` (`apply_angMom_eq_zero_of_forall_rotation`,
`apply_comp_planeRotation_eq_of_angMom`) — rotation invariance read on the group and read
infinitesimally agree. `R_θ` is the matrix `planeRot` of
`ClassicalAnalysis/Algebra/PlaneRotationGenerators.lean` acting on `ℝ^m` (`soCLE_planeRot`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Function
open scoped ContDiff Distributions

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Derivatives in `x` of a family `Φ(t, x)` -/

/-- **`Dⁱ_x Φ(t, x)` is `DⁱΦ(t, x)` on the directions `(0, v)`**. -/
theorem iteratedFDeriv_slice {Φ : ℝ × E → F} (hΦ : ContDiff ℝ ∞ Φ) (i : ℕ) (t : ℝ) (x : E) :
    iteratedFDeriv ℝ i (fun y => Φ (t, y)) x =
      (iteratedFDeriv ℝ i Φ (t, x)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inr ℝ ℝ E) := by
  have h1 : (fun y => Φ (t, y)) =
      (fun z => Φ (((t, 0) : ℝ × E) + z)) ∘ ContinuousLinearMap.inr ℝ ℝ E := by
    funext y; simp
  have hc : ContDiff ℝ ∞ (fun z : ℝ × E => Φ (((t, 0) : ℝ × E) + z)) :=
    hΦ.comp (contDiff_const.add contDiff_id)
  rw [h1, ContinuousLinearMap.iteratedFDeriv_comp_right _ hc _ (by exact_mod_cast le_top),
    iteratedFDeriv_comp_add_left]
  simp

/-- **The `t`-derivative of `Dⁱ_x Φ(t, x)` is `Dⁱ_x (∂_tΦ)(t, x)`**, `∂_tΦ(z) = DΦ(z)(1, 0)`. -/
theorem hasDerivAt_iteratedFDeriv_slice {Φ : ℝ × E → F} (hΦ : ContDiff ℝ ∞ Φ) (i : ℕ) (t : ℝ)
    (x : E) :
    HasDerivAt (fun s => iteratedFDeriv ℝ i (fun y => Φ (s, y)) x)
      (iteratedFDeriv ℝ i (fun y => fderiv ℝ Φ (t, y) ((1 : ℝ), (0 : E))) x) t := by
  have hΨ : ContDiff ℝ ∞ (fun z : ℝ × E => fderiv ℝ Φ z ((1 : ℝ), (0 : E))) :=
    (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
  simp_rw [iteratedFDeriv_slice hΦ, iteratedFDeriv_slice hΨ]
  set e := ContinuousLinearMap.inr ℝ ℝ E
  set C := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    (fun _ : Fin i => e)
  have hline : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) ((1 : ℝ), (0 : E)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i Φ) (t, x) :=
    (hΦ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) _
  have h := (C.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hline))
  refine h.congr_deriv ?_
  ext v
  change (fderiv ℝ (iteratedFDeriv ℝ i Φ) (t, x) ((1 : ℝ), (0 : E))) (fun k => e (v k)) =
    (iteratedFDeriv ℝ i (fun z : ℝ × E => fderiv ℝ Φ z ((1 : ℝ), (0 : E))) (t, x))
      (fun k => e (v k))
  symm
  have happ : (fun z : ℝ × E => fderiv ℝ Φ z ((1 : ℝ), (0 : E))) =
      (ContinuousLinearMap.apply ℝ F ((1 : ℝ), (0 : E))) ∘ fderiv ℝ Φ := rfl
  rw [happ, ContinuousLinearMap.iteratedFDeriv_comp_left _
    ((hΦ.fderiv_right (m := ∞) (by simp)).contDiffAt) (by exact_mod_cast le_top)]
  change (iteratedFDeriv ℝ i (fderiv ℝ Φ) (t, x) (fun k => e (v k))) ((1 : ℝ), (0 : E)) = _
  have hl := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := Φ) (x := (t, x))
    (Fin.cons ((1 : ℝ), (0 : E)) (fun k => e (v k)))
  simp only [Fin.cons_zero, Fin.tail_cons] at hl
  rw [← hl]
  have hr := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := Φ) (x := (t, x))
    (Fin.snoc (fun k => e (v k)) ((1 : ℝ), (0 : E)))
  simp only [Fin.init_snoc, Fin.snoc_last] at hr
  rw [← hr, Fin.snoc_eq_cons_rotate]
  exact iteratedFDeriv_comp_perm_of_contDiff hΦ _ _ _

/-! ## The estimate -/

/-- **The difference quotients converge with every derivative**: for `Φ` smooth on `ℝ × E`,
vanishing for `x ∉ K`, `K` compact, `‖Dⁱ(θ⁻¹(Φ(θ, ·) − Φ(0, ·)) − ∂_tΦ(0, ·))(x)‖ ≤ Mθ` for
`0 < θ ≤ 1`. -/
theorem exists_norm_iteratedFDeriv_diffQuot_sub_le {Φ : ℝ × E → F} (hΦ : ContDiff ℝ ∞ Φ)
    {K : Set E} (hK : IsCompact K) (hz : ∀ t, ∀ x ∉ K, Φ (t, x) = 0) (i : ℕ) :
    ∃ M, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ x, ‖iteratedFDeriv ℝ i (fun y => θ⁻¹ • (Φ (θ, y) - Φ (0, y)) -
      fderiv ℝ Φ (0, y) ((1 : ℝ), (0 : E))) x‖ ≤ M * θ := by
  set Ψ : ℝ × E → F := fun z => fderiv ℝ Φ z ((1 : ℝ), (0 : E)) with hΨdef
  have hΨ : ContDiff ℝ ∞ Ψ := (hΦ.fderiv_right (by simp)).clm_apply contDiff_const
  -- the bound of `D^{i+1}Ψ` on `[0, 1] × K`
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn
    ((hΨ.continuous_iteratedFDeriv (m := i + 1) (by exact_mod_cast le_top)).continuousOn)
  refine ⟨max S 0, fun θ hθ x => ?_⟩
  have hθ0 : 0 < θ := hθ.1
  -- the derivatives in `x` of the pieces
  have hslice : ∀ t, ContDiff ℝ ∞ (fun y => Φ (t, y)) := fun t =>
    hΦ.comp (contDiff_const.prodMk contDiff_id)
  have hsliceΨ : ContDiff ℝ ∞ (fun y => Ψ (0, y)) := hΨ.comp (contDiff_const.prodMk contDiff_id)
  have hfun : (fun y => θ⁻¹ • (Φ (θ, y) - Φ (0, y)) - Ψ (0, y)) =
      θ⁻¹ • ((fun y => Φ (θ, y)) - fun y => Φ (0, y)) - fun y => Ψ (0, y) := by
    funext y; simp
  have hD : iteratedFDeriv ℝ i (fun y => θ⁻¹ • (Φ (θ, y) - Φ (0, y)) - Ψ (0, y)) x =
      θ⁻¹ • (iteratedFDeriv ℝ i (fun y => Φ (θ, y)) x -
        iteratedFDeriv ℝ i (fun y => Φ (0, y)) x) - iteratedFDeriv ℝ i (fun y => Ψ (0, y)) x := by
    have hle : ((i : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have h1 : ContDiffAt ℝ i (θ⁻¹ • ((fun y => Φ (θ, y)) - fun y => Φ (0, y))) x :=
      ((((hslice θ).sub (hslice 0)).const_smul θ⁻¹).of_le hle).contDiffAt
    have h2 : ContDiffAt ℝ i ((fun y => Φ (θ, y)) - fun y => Φ (0, y)) x :=
      (((hslice θ).sub (hslice 0)).of_le hle).contDiffAt
    rw [hfun, iteratedFDeriv_sub_apply h1 (hsliceΨ.of_le hle).contDiffAt,
      iteratedFDeriv_const_smul_apply h2,
      iteratedFDeriv_sub_apply ((hslice θ).of_le hle).contDiffAt ((hslice 0).of_le hle).contDiffAt]
  change ‖iteratedFDeriv ℝ i (fun y => θ⁻¹ • (Φ (θ, y) - Φ (0, y)) - Ψ (0, y)) x‖ ≤ _
  rw [hD]
  by_cases hx : x ∈ K
  · -- `g(t) = Dⁱ_xΦ(t, x) − t Dⁱ_xΨ(0, x)`, `‖g′(t)‖ ≤ tS` on `[0, θ]`
    set A : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F :=
      fun s => iteratedFDeriv ℝ i (fun y => Φ (s, y)) x
    set B : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin i => E) F :=
      fun s => iteratedFDeriv ℝ i (fun y => Ψ (s, y)) x
    have hA : ∀ s, HasDerivAt A (B s) s := fun s => hasDerivAt_iteratedFDeriv_slice hΦ i s x
    have hB : ∀ s, HasDerivAt B (fderiv ℝ (iteratedFDeriv ℝ i Ψ) (s, x) ((1 : ℝ), (0 : E))
        |>.compContinuousLinearMap fun _ => ContinuousLinearMap.inr ℝ ℝ E) s := by
      intro s
      simp_rw [B, iteratedFDeriv_slice hΨ]
      have hline : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × E)) ((1 : ℝ), (0 : E)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
      have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ i Ψ) (s, x) :=
        (hΨ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)) _
      exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
        (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℝ E)).hasFDerivAt.comp_hasDerivAt s
        (hd.hasFDerivAt.comp_hasDerivAt s hline)
    have hBbound : ∀ s ∈ Icc (0 : ℝ) 1, ‖(fderiv ℝ (iteratedFDeriv ℝ i Ψ) (s, x)
        ((1 : ℝ), (0 : E))).compContinuousLinearMap
          fun _ => ContinuousLinearMap.inr ℝ ℝ E‖ ≤ max S 0 := by
      intro s hs
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hp : ∏ _k : Fin i, ‖ContinuousLinearMap.inr ℝ ℝ E‖ ≤ 1 := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E)
      have h1 : ‖fderiv ℝ (iteratedFDeriv ℝ i Ψ) (s, x) ((1 : ℝ), (0 : E))‖ ≤ max S 0 := by
        refine ((fderiv ℝ (iteratedFDeriv ℝ i Ψ) (s, x)).le_opNorm _).trans ?_
        rw [norm_fderiv_iteratedFDeriv]
        have hn : ‖((1 : ℝ), (0 : E))‖ = 1 := by simp
        rw [hn, mul_one]
        exact (hS (s, x) ⟨hs, hx⟩).trans (le_max_left _ _)
      calc _ ≤ max S 0 * 1 := mul_le_mul h1 hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            (le_max_right _ _)
        _ = max S 0 := mul_one _
    -- `‖B s − B 0‖ ≤ s · max S 0`
    have hBdiff : ∀ s ∈ Icc (0 : ℝ) θ, ‖B s - B 0‖ ≤ max S 0 * s := by
      intro s hs
      have := norm_image_sub_le_of_norm_deriv_le_segment' (f := B) (a := 0) (b := s)
        (fun r _ => (hB r).hasDerivWithinAt) (fun r hr => hBbound r
          ⟨hr.1, (hr.2.le.trans hs.2).trans hθ.2⟩) s (right_mem_Icc.2 hs.1)
      simpa using this
    -- `‖g θ − g 0‖ ≤ θ · (θ max S 0)`
    have hg := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => A s - s • B 0) (a := 0)
      (b := θ) (f' := fun s => B s - B 0) (C := max S 0 * θ)
      (fun s _ => ((hA s).sub ((hasDerivAt_id s).smul_const (B 0))).hasDerivWithinAt.congr_deriv
        (by simp)) (fun s hs => (hBdiff s ⟨hs.1, hs.2.le⟩).trans (mul_le_mul_of_nonneg_left
          hs.2.le (le_max_right _ _))) θ (right_mem_Icc.2 hθ0.le)
    simp only [zero_smul, sub_zero] at hg
    have hrew : θ⁻¹ • (A θ - A 0) - B 0 = θ⁻¹ • (A θ - θ • B 0 - A 0) := by
      have h1 : θ⁻¹ • (θ • B 0) = B 0 := by rw [smul_smul, inv_mul_cancel₀ hθ0.ne', one_smul]
      simp only [smul_sub, h1]; abel
    change ‖θ⁻¹ • (A θ - A 0) - B 0‖ ≤ _
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ0]
    have hg' : ‖A θ - θ • B 0 - A 0‖ ≤ max S 0 * θ * θ := hg
    calc θ⁻¹ * ‖A θ - θ • B 0 - A 0‖ ≤ θ⁻¹ * (max S 0 * θ * θ) :=
          mul_le_mul_of_nonneg_left hg' (inv_nonneg.2 hθ0.le)
      _ = max S 0 * θ := by field_simp
  · -- off `K` all the slices vanish near `x`
    have hloc : ∀ t, (fun y => Φ (t, y)) =ᶠ[𝓝 x] fun _ => (0 : F) :=
      fun t => Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx)
        fun y hy => hz t y hy
    have hlocΨ : (fun y => Ψ (0, y)) =ᶠ[𝓝 x] fun _ => (0 : F) := by
      have hopen : IsOpen ((univ : Set ℝ) ×ˢ Kᶜ) := isOpen_univ.prod hK.isClosed.isOpen_compl
      refine Filter.eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => ?_
      have h0 : Φ =ᶠ[𝓝 ((0 : ℝ), y)] fun _ => (0 : F) :=
        Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨mem_univ _, hy⟩) fun z hz' => by
          obtain ⟨-, hz2⟩ := hz'
          have := hz z.1 z.2 hz2
          simpa using this
      change fderiv ℝ Φ ((0 : ℝ), y) ((1 : ℝ), (0 : E)) = 0
      rw [h0.fderiv_eq]; simp
    rw [((hloc θ).iteratedFDeriv ℝ i).eq_of_nhds, ((hloc 0).iteratedFDeriv ℝ i).eq_of_nhds,
      (hlocΨ.iteratedFDeriv ℝ i).eq_of_nhds]
    simp only [iteratedFDeriv_fun_zero, Pi.zero_apply, sub_self, smul_zero, norm_zero]
    exact mul_nonneg (le_max_right _ _) hθ0.le


/-- Off `K`, `∂_tΦ(t, x) = 0` when `Φ` vanishes on `ℝ × Kᶜ`. -/
theorem fderiv_apply_eq_zero_of_not_mem {Φ : ℝ × E → F} {K : Set E} (hK : IsClosed K)
    (hz : ∀ t, ∀ x ∉ K, Φ (t, x) = 0) {x : E} (hx : x ∉ K) (t : ℝ) (w : ℝ × E) :
    fderiv ℝ Φ (t, x) w = 0 := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Kᶜ) := isOpen_univ.prod hK.isOpen_compl
  have h0 : Φ =ᶠ[𝓝 (t, x)] fun _ => (0 : F) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds ⟨mem_univ _, hx⟩) fun z hz' => hz z.1 z.2 hz'.2
  rw [h0.fderiv_eq]; simp

/-! ## The finite order of a continuous functional -/

/-- **The right derivative of `t ↦ T(Φ(t, ·))` at `0` is `T(∂_tΦ(0, ·))`** for a continuous
functional `T` and `Φ` smooth, vanishing off a compact set. -/
theorem hasDerivWithinAt_apply_of_family {Ω : TopologicalSpace.Opens E} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : 𝓓(Ω, ℝ) →ₗ[ℝ] V) (hT : Continuous T)
    {Φ : ℝ × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (K : TopologicalSpace.Compacts E)
    (hK : (K : Set E) ⊆ Ω) (hz : ∀ t, ∀ x ∉ (K : Set E), Φ (t, x) = 0)
    (f : ℝ → 𝓓(Ω, ℝ)) (hf : ∀ t x, f t x = Φ (t, x))
    (g : 𝓓(Ω, ℝ)) (hg : ∀ x, g x = fderiv ℝ Φ (0, x) ((1 : ℝ), (0 : E))) :
    HasDerivWithinAt (fun t => T (f t)) (T g) (Ici 0) 0 := by
  obtain ⟨N, C, hC, hbound⟩ := exists_bound_of_continuous T hT K.isCompact hK
  have hM : ∀ i, ∃ M, ∀ θ ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖iteratedFDeriv ℝ i (fun y => θ⁻¹ • (Φ (θ, y) - Φ (0, y)) -
        fderiv ℝ Φ (0, y) ((1 : ℝ), (0 : E))) x‖ ≤ M * θ :=
    fun i => exists_norm_iteratedFDeriv_diffQuot_sub_le hΦ K.isCompact hz i
  choose M hM using hM
  set Mt := ∑ i ∈ Finset.range (N + 1), |M i|
  have hMt : ∀ i ≤ N, M i ≤ Mt := fun i hi =>
    (le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega)))
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hmain : ∀ θ ∈ Ioc (0 : ℝ) 1, ‖θ⁻¹ • (T (f θ) - T (f 0)) - T g‖ ≤ C * (Mt * θ) := by
    intro θ hθ
    set ψ : 𝓓(Ω, ℝ) := θ⁻¹ • (f θ - f 0) - g
    have hψ : ⇑ψ = fun y => θ⁻¹ • (Φ (θ, y) - Φ (0, y)) -
        fderiv ℝ Φ (0, y) ((1 : ℝ), (0 : E)) := by
      funext y; simp [ψ, hf, hg]
    have hTψ : T ψ = θ⁻¹ • (T (f θ) - T (f 0)) - T g := by
      simp only [ψ, map_sub, map_smul]
    have hsupp : Function.support ψ ⊆ K := by
      intro y hy
      by_contra hyK
      apply hy
      rw [hψ]
      simp [hz θ y hyK, hz 0 y hyK,
        fderiv_apply_eq_zero_of_not_mem K.isCompact.isClosed hz hyK 0]
    have h := hbound ψ (closure_minimal hsupp K.isCompact.isClosed) (Mt * θ)
      (mul_nonneg hMt0 hθ.1.le) fun i hi x => by
        rw [hψ]
        exact (hM i θ hθ x).trans (mul_le_mul_of_nonneg_right (hMt i hi) hθ.1.le)
    rwa [hTψ] at h
  have hlim : Tendsto (fun θ : ℝ => C * (Mt * θ)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun θ : ℝ => C * (Mt * θ)) (𝓝 0) (𝓝 (C * (Mt * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with θ hθ
  rw [slope_def_module, sub_zero]
  exact hmain θ ⟨hθ.1, hθ.2.le⟩

/-- **The derivative of `t ↦ T(Φ(t, ·))` at `0` is `T(∂_tΦ(0, ·))`**, two-sided: the left
derivative is the right one of `Φ(−t, x)`. -/
theorem hasDerivAt_apply_of_family {Ω : TopologicalSpace.Opens E} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : 𝓓(Ω, ℝ) →ₗ[ℝ] V) (hT : Continuous T)
    {Φ : ℝ × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (K : TopologicalSpace.Compacts E)
    (hK : (K : Set E) ⊆ Ω) (hz : ∀ t, ∀ x ∉ (K : Set E), Φ (t, x) = 0)
    (f : ℝ → 𝓓(Ω, ℝ)) (hf : ∀ t x, f t x = Φ (t, x))
    (g : 𝓓(Ω, ℝ)) (hg : ∀ x, g x = fderiv ℝ Φ (0, x) ((1 : ℝ), (0 : E))) :
    HasDerivAt (fun t => T (f t)) (T g) 0 := by
  have hr := hasDerivWithinAt_apply_of_family T hT hΦ K hK hz f hf g hg
  -- the reflected family `Φ(−t, x)`
  set L : ℝ × E →L[ℝ] ℝ × E :=
    (-ContinuousLinearMap.fst ℝ ℝ E).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hΦ' : ContDiff ℝ ∞ (Φ ∘ L) := hΦ.comp L.contDiff
  have hg' : ∀ x, (-g) x = fderiv ℝ (Φ ∘ L) (0, x) ((1 : ℝ), (0 : E)) := fun x => by
    have hd : DifferentiableAt ℝ Φ (L (0, x)) := hΦ.differentiable (by simp) _
    rw [(hd.hasFDerivAt.comp (0, x) L.hasFDerivAt).fderiv]
    have h1 : L (0, x) = (0, x) := by simp [L]
    have h2 : L ((1 : ℝ), (0 : E)) = -((1 : ℝ), (0 : E)) := by simp [L]
    rw [ContinuousLinearMap.comp_apply, h1, h2, map_neg, ← hg]
    rfl
  have hl := hasDerivWithinAt_apply_of_family T hT hΦ' K hK (fun t x hx => hz (-t) x hx)
    (fun t => f (-t)) (fun t x => by rw [hf]; rfl) (-g) hg'
  have hl' : HasDerivWithinAt (fun t => T (f t)) (T g) (Iic 0) 0 := by
    have hneg : HasDerivWithinAt (fun t : ℝ => -t) (-1) (Iic 0) 0 :=
      (hasDerivAt_neg 0).hasDerivWithinAt
    have := HasDerivWithinAt.scomp (0 : ℝ) (h := fun t : ℝ => -t) (by simpa using hl) hneg
      (fun t ht => by simpa using ht)
    simpa [Function.comp_def, map_neg] using this
  have := hl'.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

/-- **A continuous functional invariant under a smooth family annihilates its `t`-derivative**:
`T(Φ(t, ·)) = T(Φ(0, ·))` for all `t` gives `T(∂_tΦ(0, ·)) = 0`. -/
theorem apply_eq_zero_of_forall_apply_eq {Ω : TopologicalSpace.Opens E} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (T : 𝓓(Ω, ℝ) →ₗ[ℝ] V) (hT : Continuous T)
    {Φ : ℝ × E → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (K : TopologicalSpace.Compacts E)
    (hK : (K : Set E) ⊆ Ω) (hz : ∀ t, ∀ x ∉ (K : Set E), Φ (t, x) = 0)
    (f : ℝ → 𝓓(Ω, ℝ)) (hf : ∀ t x, f t x = Φ (t, x)) (hinv : ∀ t, T (f t) = T (f 0))
    (g : 𝓓(Ω, ℝ)) (hg : ∀ x, g x = fderiv ℝ Φ (0, x) ((1 : ℝ), (0 : E))) : T g = 0 := by
  have h1 := hasDerivWithinAt_apply_of_family T hT hΦ K hK hz f hf g hg
  have h2 : HasDerivWithinAt (fun t => T (f t)) 0 (Ici 0) 0 := by
    rw [show (fun t => T (f t)) = fun _ => T (f 0) from funext hinv]
    exact hasDerivWithinAt_const _ _ _
  exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ h1 h2

/-! ## Rotations of a coordinate plane -/

variable {m : ℕ}

/-- **`|R_θx| = |x|`**: the rotation of the `(xⱼ, xₖ)`-plane, `j ≠ k`, keeps the Euclidean
norm. -/
theorem euclideanNormSq_planeRotationCoord {j k : Fin m} (hjk : j ≠ k) (θ : ℝ)
    (x : EuclideanPoint m) :
    euclideanNormSq (planeRotationCoord j k θ x) = euclideanNormSq x := by
  have hc := Real.cos_sq_add_sin_sq θ
  have hcoord : ∀ l, planeRotationCoord j k θ x l =
      if l = j then Real.cos θ * x j - Real.sin θ * x k
      else if l = k then Real.sin θ * x j + Real.cos θ * x k else x l := by
    intro l
    by_cases hlj : l = j
    · subst hlj; simp [planeRotationCoord, hjk]; ring
    · by_cases hlk : l = k
      · subst hlk; simp [planeRotationCoord, hlj]; ring
      · simp [planeRotationCoord, hlj, hlk]
  have hk : k ∈ Finset.univ.erase j := Finset.mem_erase.2 ⟨hjk.symm, Finset.mem_univ k⟩
  rw [euclideanNormSq, euclideanNormSq, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hk,
    ← Finset.add_sum_erase _ _ hk]
  have hrest : ∑ l ∈ ((Finset.univ.erase j).erase k), planeRotationCoord j k θ x l ^ 2 =
      ∑ l ∈ ((Finset.univ.erase j).erase k), x l ^ 2 :=
    Finset.sum_congr rfl fun l hl => by
      obtain ⟨hlk, hl'⟩ := Finset.mem_erase.1 hl
      rw [hcoord l]; simp [Finset.ne_of_mem_erase hl', hlk]
  have e1 : planeRotationCoord j k θ x j = Real.cos θ * x j - Real.sin θ * x k := by
    rw [hcoord]; simp
  have e2 : planeRotationCoord j k θ x k = Real.sin θ * x j + Real.cos θ * x k := by
    rw [hcoord]; simp [hjk.symm]
  rw [hrest, e1, e2]
  linear_combination (x j ^ 2 + x k ^ 2) * hc

theorem contDiff_planeRotationCoord (j k : Fin m) :
    ContDiff ℝ ∞ (fun p : ℝ × EuclideanPoint m => planeRotationCoord j k p.1 p.2) := by
  unfold planeRotationCoord
  fun_prop

/-- **`L_{jk}φ = xⱼ∂ₖφ − xₖ∂ⱼφ`** on test functions. -/
def testAngMom (j k : Fin m) : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  ((testCoordMul m j).toLinearMap.comp (testCoordDeriv m k).toLinearMap -
    (testCoordMul m k).toLinearMap.comp (testCoordDeriv m j).toLinearMap)

theorem testAngMom_apply (j k : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) (x : EuclideanPoint m) :
    testAngMom j k φ x = angMomAt φ x j k := by
  simp [testAngMom, coe_testCoordMul, coe_testCoordDeriv, angMomAt, pdAt, coordDeriv]

/-- **The derivative of `θ ↦ T(φ∘R_θ)` at `0` is `T(L_{jk}φ)`** for a continuous `T`. -/
theorem hasDerivAt_apply_comp_planeRotation_zero {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] V) (hT : Continuous T) {j k : Fin m}
    (hjk : j ≠ k) (f : ℝ → 𝓓(euclideanOpens m, ℝ) → 𝓓(euclideanOpens m, ℝ))
    (hf : ∀ θ φ x, f θ φ x = φ (planeRotationCoord j k θ x)) (φ : 𝓓(euclideanOpens m, ℝ)) :
    HasDerivAt (fun θ => T (f θ φ)) (T (testAngMom j k φ)) 0 := by
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  set Φ : ℝ × EuclideanPoint m → ℝ := fun p => φ (planeRotationCoord j k p.1 p.2)
  have hΦ : ContDiff ℝ ∞ Φ := φ.contDiff.comp (contDiff_planeRotationCoord j k)
  let K : TopologicalSpace.Compacts (EuclideanPoint m) :=
    ⟨Metric.closedBall 0 (m * max R 0), isCompact_closedBall _ _⟩
  have hz : ∀ t, ∀ x ∉ (K : Set (EuclideanPoint m)), Φ (t, x) = 0 := by
    intro t x hx
    show φ (planeRotationCoord j k t x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right] at h1
    have hx' : m * max R 0 < ‖x‖ := by
      simpa [K, Metric.mem_closedBall, dist_zero_right, not_le] using hx
    have h2 : euclideanNorm (planeRotationCoord j k t x) = euclideanNorm x := by
      rw [euclideanNorm, euclideanNorm, euclideanNormSq_planeRotationCoord hjk]
    have h3 := euclideanNorm_le_natCast_mul_norm (planeRotationCoord j k t x)
    have h4 := norm_le_euclideanNorm x
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 j.pos
    have h5 : (m : ℝ) * max R 0 < m * ‖planeRotationCoord j k t x‖ := by linarith
    have h6 := lt_of_mul_lt_mul_left h5 hm.le
    linarith [le_max_left R 0]
  refine hasDerivAt_apply_of_family T hT hΦ K (by simp) hz (fun θ => f θ φ)
    (fun θ x => hf θ φ x) _ fun x => ?_
  rw [testAngMom_apply]
  have hline : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × EuclideanPoint m)) ((1 : ℝ), 0) 0 :=
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 x)
  have h1 := ((hΦ.differentiable (by simp)) (0, x)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  have h2 := hasDerivAt_planeRotationCoord (φ.contDiff.differentiable (by simp) x) j k
  exact h2.unique h1

/-- **A continuous functional invariant under the rotations of the `(xⱼ, xₖ)`-plane annihilates
`L_{jk}φ`**: `T(φ∘R_θ) = Tφ` for all `θ` gives `T(L_{jk}φ) = 0`. -/
theorem apply_angMom_eq_zero_of_forall_rotation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] V) (hT : Continuous T) {j k : Fin m}
    (hjk : j ≠ k) (f : ℝ → 𝓓(euclideanOpens m, ℝ) → 𝓓(euclideanOpens m, ℝ))
    (hf : ∀ θ φ x, f θ φ x = φ (planeRotationCoord j k θ x)) (hinv : ∀ θ φ, T (f θ φ) = T φ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : T (testAngMom j k φ) = 0 := by
  have h := hasDerivAt_apply_comp_planeRotation_zero T hT hjk f hf φ
  rw [show (fun θ => T (f θ φ)) = fun _ => T φ from funext fun θ => hinv θ φ] at h
  exact h.unique (hasDerivAt_const _ _)

/-- The coordinates of `R_θx`, `j ≠ k`. -/
theorem planeRotationCoord_apply {j k : Fin m} (hjk : j ≠ k) (θ : ℝ) (x : EuclideanPoint m)
    (l : Fin m) : planeRotationCoord j k θ x l =
      if l = j then Real.cos θ * x j - Real.sin θ * x k
      else if l = k then Real.sin θ * x j + Real.cos θ * x k else x l := by
  by_cases hlj : l = j
  · subst hlj; simp [planeRotationCoord, hjk]; ring
  · by_cases hlk : l = k
    · subst hlk; simp [planeRotationCoord, hlj]; ring
    · simp [planeRotationCoord, hlj, hlk]

/-- **The group law** `R_a R_b = R_{a+b}`. -/
theorem planeRotationCoord_planeRotationCoord {j k : Fin m} (hjk : j ≠ k) (a b : ℝ)
    (x : EuclideanPoint m) :
    planeRotationCoord j k a (planeRotationCoord j k b x) = planeRotationCoord j k (a + b) x := by
  funext l
  have ej := planeRotationCoord_apply hjk b x j
  have ek := planeRotationCoord_apply hjk b x k
  simp only [↓reduceIte, hjk.symm] at ej ek
  rw [planeRotationCoord_apply hjk, planeRotationCoord_apply hjk (a + b), ej, ek,
    Real.cos_add, Real.sin_add]
  split_ifs with h1 h2
  · ring
  · ring
  · rw [planeRotationCoord_apply hjk]; simp [h1, h2]

theorem planeRotationCoord_zero (j k : Fin m) (x : EuclideanPoint m) :
    planeRotationCoord j k 0 x = x := by
  simp [planeRotationCoord]

/-- **The rotation `R_θ` of the `(xⱼ, xₖ)`-plane** as a continuous linear equivalence. -/
def planeRotCLE {j k : Fin m} (hjk : j ≠ k) (θ : ℝ) :
    EuclideanPoint m ≃L[ℝ] EuclideanPoint m :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := planeRotationCoord j k θ
      map_add' := fun x y => by
        funext l; simp only [Pi.add_apply, planeRotationCoord_apply hjk]; split_ifs <;> ring
      map_smul' := fun c x => by
        funext l
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, planeRotationCoord_apply hjk]
        split_ifs <;> ring
      invFun := planeRotationCoord j k (-θ)
      left_inv := fun x => by
        rw [planeRotationCoord_planeRotationCoord hjk, neg_add_cancel, planeRotationCoord_zero]
      right_inv := fun x => by
        rw [planeRotationCoord_planeRotationCoord hjk, add_neg_cancel, planeRotationCoord_zero] }

@[simp] theorem planeRotCLE_apply {j k : Fin m} (hjk : j ≠ k) (θ : ℝ) (x : EuclideanPoint m) :
    planeRotCLE hjk θ x = planeRotationCoord j k θ x := rfl

/-! ## Back from the infinitesimal rotations -/

/-- **The derivative of `θ ↦ T(φ∘R_θ)` is `T(L_{jk}(φ∘R_θ))`** at every `θ`, by the group law. -/
theorem hasDerivAt_apply_comp_planeRotation {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] V) (hT : Continuous T) {j k : Fin m}
    (hjk : j ≠ k) (f : ℝ → 𝓓(euclideanOpens m, ℝ) → 𝓓(euclideanOpens m, ℝ))
    (hf : ∀ θ φ x, f θ φ x = φ (planeRotationCoord j k θ x)) (φ : 𝓓(euclideanOpens m, ℝ))
    (θ₀ : ℝ) : HasDerivAt (fun θ => T (f θ φ)) (T (testAngMom j k (f θ₀ φ))) θ₀ := by
  have hshift : (fun θ => T (f θ φ)) = fun θ => T (f (θ - θ₀) (f θ₀ φ)) := by
    funext θ
    congr 1
    refine DFunLike.ext _ _ fun x => ?_
    rw [hf, hf, hf, planeRotationCoord_planeRotationCoord hjk, add_sub_cancel]
  rw [hshift]
  exact HasDerivAt.comp_sub_const θ₀ θ₀ (by
    simpa using hasDerivAt_apply_comp_planeRotation_zero T hT hjk f hf (f θ₀ φ))

/-- **A continuous functional annihilating `L_{jk}` is invariant under the rotations of the
`(xⱼ, xₖ)`-plane**: `θ ↦ T(φ∘R_θ)` has derivative `0` everywhere. -/
theorem apply_comp_planeRotation_eq_of_angMom {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] V) (hT : Continuous T) {j k : Fin m}
    (hjk : j ≠ k) (f : ℝ → 𝓓(euclideanOpens m, ℝ) → 𝓓(euclideanOpens m, ℝ))
    (hf : ∀ θ φ x, f θ φ x = φ (planeRotationCoord j k θ x))
    (h0 : ∀ ψ, T (testAngMom j k ψ) = 0) (θ : ℝ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    T (f θ φ) = T φ := by
  have hd : ∀ θ, HasDerivAt (fun θ => T (f θ φ)) 0 θ := fun θ => by
    simpa [h0] using hasDerivAt_apply_comp_planeRotation T hT hjk f hf φ θ
  rw [is_const_of_deriv_eq_zero (fun θ => (hd θ).differentiableAt) (fun θ => (hd θ).deriv) θ 0]
  congr 1
  exact DFunLike.ext _ _ fun x => by rw [hf, planeRotationCoord_zero]

/-- **The plane rotation matrix acts as `R_θ`**: `planeRotMatrix j k θ x = R_θx`. -/
theorem planeRotMatrix_mulVec_eq {j k : Fin m} (hjk : j ≠ k) (θ : ℝ) (x : EuclideanPoint m) :
    Matrix.mulVec (planeRotMatrix j k θ) x = planeRotationCoord j k θ x := by
  funext l
  rw [planeRotMatrix_mulVec hjk, planeRotationCoord_apply hjk]

theorem soCLE_planeRot {j k : Fin m} (hjk : j ≠ k) (θ : ℝ) :
    soCLE (planeRot hjk θ) = planeRotCLE hjk θ :=
  ContinuousLinearEquiv.ext <| funext fun x => by
    rw [soCLE_apply, coe_planeRot, planeRotMatrix_mulVec_eq hjk, planeRotCLE_apply]

end ClassicalAnalysis
