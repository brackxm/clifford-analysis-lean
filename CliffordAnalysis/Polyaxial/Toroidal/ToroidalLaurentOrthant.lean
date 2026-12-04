/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentVector
public import Mathlib.Analysis.Calculus.TangentCone.Pi

/-!
# Monogenic across the axes with coefficients on the closed orthant

The monogenicity of a radial sum `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` across the block axes, from its
Laurent system off the axes. The squared radii `s_j = r_j²` of points of `ℝ^m` are never negative;
this file needs the coefficients only on the closed orthant `s_j ≥ 0`, with derivatives within it
([DSS92, II.2.3.4, (2.9), p. 239; II.2.4.3, (2.14), p. 242]). `Polyaxial/Toroidal/ToroidalLaurentBall.lean`
specialises the statements to coefficients `C¹` on an open set.

* `polyOrthant`, `uniqueDiffOn_polyOrthant_inter` — the closed orthant `{s : s_j ≥ 0}`, on which
  derivatives within are unique.
* `hasDerivAt_radial_update_within`, `differentiableAt_comp_polyBlockRadiusSq`,
  `differentiableAt_cliffordCoordinates_polyRadialSum_of_comp` — the chain rule for `G`
  differentiable within the closed orthant: the squared radii stay in the orthant.
* `eq_zero_of_forall_pos_eq_zero_orthant`, `continuousOn_polyaxialLaurentCoeffOfDeriv_within` — the
  Laurent coefficients within the orthant are continuous on `{s ≥ 0} ∩ U`, so the Laurent system
  at the points with all `s_j > 0` extends to `{s ≥ 0} ∩ U`.
* `smoothDirac_sum_polyRadialSum_eq_zero_of_laurent_pos_orthant` — **across the axes, closed
  orthant**: for `G_{k,σ,i}` that are `C¹` on `{s ≥ 0} ∩ U`, `U` open, the Laurent systems at the
  points of `U` with all `s_j > 0` make `∑_{(k) ∈ K} ∑_σ x^σ ∑_i G_{k,σ,i}(r²) P_{k,i}` monogenic
  on `{x : r²(x) ∈ U}`.
* `contDiffOn_polySignCoordExt`, `cliffordContDiffOn_polyRadialSum`,
  `cliffordContDiffOn_toroidalRadialSum_orthant` — the coordinates in `M⁺_{(k)}`, and the radial
  and toroidal sums, are `C^n` where the coefficients are.
* `smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent_orthant`,
  `smoothDirac_toroidalRadialSum_eq_zero_on_ball_orthant`, `toroidal_series_monogenic_orthant` —
  **(2.14) at positive radii gives monogenicity across the axes**, on `{x : r²(x) ∈ U}`, on the
  ball, and for series over the orders, with the coefficients `C¹` (`C²` for series) on
  `{s ≥ 0} ∩ U` only.

## Deviations from the source

The source does not state this converse. Regularity of the building blocks at the axes is
assumed through `H_γ` being `C¹` (`C²` for series) within the closed orthant `{s ≥ 0} ∩ U`; that
the family of a monogenic function has a weaker regularity, enough for the converse, is
`Polyaxial/Block/BlockRadialCharacterization.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## The closed orthant -/

/-- **The closed orthant** `{s : s_j ≥ 0}` of squared radii. -/
def polyOrthant (N : ℕ) : Set (Fin N → ℝ) :=
  Set.univ.pi fun _ => Set.Ici 0

theorem mem_polyOrthant {s : Fin N → ℝ} : s ∈ polyOrthant N ↔ ∀ j, 0 ≤ s j := by
  simp only [polyOrthant, Set.mem_univ_pi, Set.mem_Ici]

/-- The squared radii lie in the closed orthant. -/
theorem polyBlockRadiusSq_mem_polyOrthant (x : EuclideanPoint (polyDim m)) :
    polyBlockRadiusSq m x ∈ polyOrthant N :=
  mem_polyOrthant.2 fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Derivatives within `{s ≥ 0} ∩ U`, `U` open, are unique. -/
theorem uniqueDiffOn_polyOrthant_inter {U : Set (Fin N → ℝ)} (hU : IsOpen U) :
    UniqueDiffOn ℝ (polyOrthant N ∩ U) :=
  (UniqueDiffOn.univ_pi fun _ => uniqueDiffOn_Ici 0).inter hU

/-! ## Derivatives within the closed orthant -/

/-- **The chain rule along coordinate lines within the closed orthant**: if `G` has derivative
`G'` within `{s ≥ 0} ∩ U` at `r²(x) ∈ U`, `U` open, then for `l ∈ M_j`,
`d/dt G(r²(x + (t − xₗ)eₗ)) = 2xₗ G'(e_j)` at `t = xₗ`: the squared radii stay in the orthant. -/
theorem hasDerivAt_radial_update_within {G : (Fin N → ℝ) → ℝ} {G' : (Fin N → ℝ) →L[ℝ] ℝ}
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (x : EuclideanPoint (polyDim m))
    (hx : polyBlockRadiusSq m x ∈ U) {j : Fin N} {l : Fin (polyDim m)} (hl : l ∈ polyBlock m j)
    (hG : HasFDerivWithinAt G G' (polyOrthant N ∩ U) (polyBlockRadiusSq m x)) :
    HasDerivAt (fun t => G (polyBlockRadiusSq m (Function.update x l t)))
      (2 * x l * G' (Pi.single j 1)) (x l) := by
  have hG' : HasFDerivWithinAt G G' (polyOrthant N)
      (polyBlockRadiusSq m (Function.update x l (x l))) := by
    rw [Function.update_eq_self]
    exact (hasFDerivWithinAt_inter (hU.mem_nhds hx)).1 hG
  have h := hG'.comp_hasDerivWithinAt (x l)
    (hasDerivAt_polyBlockRadiusSq_update x hl).hasDerivWithinAt (s := Set.univ)
    fun t _ => polyBlockRadiusSq_mem_polyOrthant _
  rw [hasDerivWithinAt_univ] at h
  simpa only [Function.comp_def, map_smul, smul_eq_mul] using h

/-- A coefficient differentiable within `{s ≥ 0} ∩ U` at `r²(x) ∈ U` makes `y ↦ G(r²(y))`
differentiable at `x`. -/
theorem differentiableAt_comp_polyBlockRadiusSq {G : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) {x : EuclideanPoint (polyDim m)} (hx : polyBlockRadiusSq m x ∈ U)
    (hG : DifferentiableWithinAt ℝ G (polyOrthant N ∩ U) (polyBlockRadiusSq m x)) :
    DifferentiableAt ℝ (fun y => G (polyBlockRadiusSq m y)) x := by
  have hG' : DifferentiableWithinAt ℝ G (polyOrthant N) (polyBlockRadiusSq m x) :=
    (differentiableWithinAt_inter (hU.mem_nhds hx)).1 hG
  have hr : DifferentiableAt ℝ (polyBlockRadiusSq m) x := by
    unfold polyBlockRadiusSq
    fun_prop
  have h := hG'.comp x hr.differentiableWithinAt (s := Set.univ)
    fun y _ => polyBlockRadiusSq_mem_polyOrthant y
  rw [differentiableWithinAt_univ] at h
  exact h

/-- A radial sum is differentiable at `x` when its coefficients composed with `r²` are. -/
theorem differentiableAt_cliffordCoordinates_polyRadialSum_of_comp (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {x : EuclideanPoint (polyDim m)}
    (hG : ∀ σ i, DifferentiableAt ℝ (fun y => G σ i (polyBlockRadiusSq m y)) x) :
    DifferentiableAt ℝ (cliffordCoordinates (polyRadialSum m k G)) x := by
  have hc : cliffordCoordinates (polyRadialSum m k G) = fun y => ∑ σ, ∑ i,
      G σ i (polyBlockRadiusSq m y) • cliffordCoordinates
        (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i)) y := by
    funext y
    simp [cliffordCoordinates, polyRadialSum, map_sum, map_smul]
  rw [hc]
  exact DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.fun_sum fun i _ =>
    (hG σ i).smul (((cliffordPolynomialRealize_smooth _).differentiable (by simp)) x)

/-- A function continuous on `{s ≥ 0} ∩ U`, `U` open, vanishing at the points of `U` with all
`s_j > 0`, vanishes on `{s ≥ 0} ∩ U`. -/
theorem eq_zero_of_forall_pos_eq_zero_orthant {B : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)}
    (hU : IsOpen U) (hB : ContinuousOn B (polyOrthant N ∩ U))
    (h0 : ∀ s ∈ U, (∀ j, 0 < s j) → B s = 0) {s : Fin N → ℝ} (hs : s ∈ polyOrthant N ∩ U) :
    B s = 0 := by
  have hs0 := mem_polyOrthant.1 hs.1
  have hlim0 : Tendsto (fun t : ℝ => fun j => s j + t) (𝓝[>] 0) (𝓝 s) := by
    have h : Tendsto (fun t : ℝ => fun j => s j + t) (𝓝 0) (𝓝 fun j => s j + 0) :=
      (by fun_prop : Continuous fun t : ℝ => fun j => s j + t).tendsto 0
    simp only [add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun j => s j + t) ∈ U ∧ ∀ j, 0 < s j + t := by
    filter_upwards [hlim0 (hU.mem_nhds hs.2), self_mem_nhdsWithin] with t ht htpos
    refine ⟨ht, fun j => ?_⟩
    have := hs0 j
    have ht' : (0 : ℝ) < t := htpos
    linarith
  have hlim : Tendsto (fun t : ℝ => fun j => s j + t) (𝓝[>] 0) (𝓝[polyOrthant N ∩ U] s) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim0, hev.mono fun t ht =>
      ⟨mem_polyOrthant.2 fun j => (ht.2 j).le, ht.1⟩⟩
  have hB' : Tendsto (fun t => B (fun j => s j + t)) (𝓝[>] 0) (𝓝 (B s)) :=
    (hB s hs).tendsto.comp hlim
  have hz : (fun t => B (fun j => s j + t)) =ᶠ[𝓝[>] 0] fun _ => 0 :=
    hev.mono fun t ht => h0 _ ht.1 ht.2
  exact tendsto_nhds_unique (hB'.congr' hz) tendsto_const_nhds

/-- The Laurent coefficient within `{s ≥ 0} ∩ U` of a `C¹` coefficient is continuous there. -/
theorem continuousOn_polyaxialLaurentCoeffOfDeriv_within (m k : Fin N → ℕ) (j : Fin N) (b : Bool)
    {G : (Fin N → ℝ) → ℝ} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hG : ContDiffOn ℝ 1 G (polyOrthant N ∩ U)) :
    ContinuousOn (polyaxialLaurentCoeffOfDeriv m k j b G (fderivWithin ℝ G (polyOrthant N ∩ U)))
      (polyOrthant N ∩ U) := by
  have hd : ContinuousOn (fun s => fderivWithin ℝ G (polyOrthant N ∩ U) s (Pi.single j 1))
      (polyOrthant N ∩ U) :=
    (hG.continuousOn_fderivWithin (uniqueDiffOn_polyOrthant_inter hU) le_rfl).clm_apply
      continuousOn_const
  unfold polyaxialLaurentCoeffOfDeriv
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact continuousOn_const.mul hd
  · simp only [↓reduceIte]
    exact ((continuousOn_const.mul hG.continuousOn).add
      ((continuousOn_const.mul (continuous_apply j).continuousOn).mul hd)).neg

/-- **Monogenic across the axes with coefficients on the closed orthant** ([DSS92, II.2.3.4,
(2.9), p. 239]): for coefficients `G_{k,σ,i}` that are `C¹` on `{s ≥ 0} ∩ U`, `U` open, if the
Laurent system of every order `(k) ∈ K` holds at the points of `U` with all `s_j > 0`, then
`∑_{(k) ∈ K} ∑_σ x^σ ∑_i G_{k,σ,i}(r²) P_{k,i}` is monogenic on all of `{x : r²(x) ∈ U}`. -/
theorem smoothDirac_sum_polyRadialSum_eq_zero_of_laurent_pos_orthant (K : Finset (Fin N → ℕ))
    (G : (k : Fin N → ℕ) → (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hG : ∀ k ∈ K, ∀ σ i, ContDiffOn ℝ 1 (G k σ i) (polyOrthant N ∩ U))
    (hL : ∀ k ∈ K, ∀ τ i, ∀ s ∈ U, (∀ j, 0 < s j) → ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffSmooth m k j (!τ j) (G k (blockFlip j τ) i) s = 0) :
    Set.EqOn (smoothDirac fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) 0
      (polyBlockRadiusSq m ⁻¹' U) := by
  intro x hx
  have hxS : polyBlockRadiusSq m x ∈ polyOrthant N ∩ U :=
    ⟨polyBlockRadiusSq_mem_polyOrthant x, hx⟩
  have hGw : ∀ k ∈ K, ∀ σ i, DifferentiableWithinAt ℝ (G k σ i) (polyOrthant N ∩ U)
      (polyBlockRadiusSq m x) := fun k hk σ i =>
    (hG k hk σ i).differentiableOn one_ne_zero _ hxS
  have hcomp : ∀ k ∈ K, ∀ σ i,
      DifferentiableAt ℝ (fun y => G k σ i (polyBlockRadiusSq m y)) x := fun k hk σ i =>
    differentiableAt_comp_polyBlockRadiusSq hU hx (hGw k hk σ i)
  -- `∂ₓ` of the sum is the sum of the `∂ₓ`
  have hsum : smoothDirac (fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) x =
      ∑ k ∈ K, smoothDirac (polyRadialSum m k (G k)) x := by
    classical
    clear hL hGw
    induction K using Finset.induction_on with
    | empty => simp [smoothDirac, smoothPartial_const]
    | insert a K ha ih =>
      simp only [Finset.sum_insert ha]
      have hdK : DifferentiableAt ℝ
          (cliffordCoordinates fun y => ∑ k ∈ K, polyRadialSum m k (G k) y) x := by
        rw [cliffordCoordinates_finset_sum]
        exact DifferentiableAt.sum fun k hk =>
          differentiableAt_cliffordCoordinates_polyRadialSum_of_comp k (G k)
            (hcomp k (Finset.mem_insert_of_mem hk))
      rw [smoothDirac_add_apply (differentiableAt_cliffordCoordinates_polyRadialSum_of_comp a
        (G a) (hcomp a (Finset.mem_insert_self a K))) hdK,
        ih (fun k hk => hG k (Finset.mem_insert_of_mem hk))
          (fun k hk => hcomp k (Finset.mem_insert_of_mem hk))]
  rw [hsum, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [smoothDirac_polyRadialSum_of_hasDerivAt k (G k)
    (fun σ i => fderivWithin ℝ (G k σ i) (polyOrthant N ∩ U))
    fun σ i j l hl => hasDerivAt_radial_update_within hU x hx hl (hGw k hk σ i).hasFDerivWithinAt]
  refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun i _ => ?_
  have hc : ContinuousOn (fun s => ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffOfDeriv m k j (!τ j) (G k (blockFlip j τ) i)
        (fderivWithin ℝ (G k (blockFlip j τ) i) (polyOrthant N ∩ U)) s) (polyOrthant N ∩ U) :=
    continuousOn_finsetSum _ fun j _ => continuousOn_const.mul
      (continuousOn_polyaxialLaurentCoeffOfDeriv_within m k j _ hU (hG k hk _ i))
  have h0 : ∀ s ∈ U, (∀ j, 0 < s j) → ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffOfDeriv m k j (!τ j) (G k (blockFlip j τ) i)
        (fderivWithin ℝ (G k (blockFlip j τ) i) (polyOrthant N ∩ U)) s = 0 := by
    intro s hs hpos
    have hmem : polyOrthant N ∩ U ∈ 𝓝 s := by
      refine Filter.inter_mem ?_ (hU.mem_nhds hs)
      have hopen : IsOpen {t : Fin N → ℝ | ∀ j, 0 < t j} := by
        have h : {t : Fin N → ℝ | ∀ j, 0 < t j} = ⋂ j, {t | 0 < t j} := by ext; simp
        rw [h]
        exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
      exact Filter.mem_of_superset (hopen.mem_nhds hpos) fun t ht =>
        mem_polyOrthant.2 fun j => (ht j).le
    rw [← hL k hk τ i s hs hpos]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [polyaxialLaurentCoeffOfDeriv, polyaxialLaurentCoeffSmooth,
      fderivWithin_of_mem_nhds hmem]
  rw [eq_zero_of_forall_pos_eq_zero_orthant hU hc h0 hxS, zero_smul]

/-! ## Toroidal sums -/

attribute [local instance] blockMonogenicNormedAddCommGroup blockMonogenicNormedSpace

/-- The coordinates of a `C^n` map into `M⁺_{(k)}` (through `polyMonogenicProj`) are `C^n`. -/
theorem contDiffOn_polySignCoordExt (k : Fin N → ℕ) {n : ℕ}
    {H : (Fin N → ℝ) → CliffordPolynomial (polyDim m)} {U : Set (Fin N → ℝ)}
    (hH : ContDiffOn ℝ n (fun s => polyMonogenicProj m k (H s)) U)
    (i : Fin (polySignDim m k)) :
    ContDiffOn ℝ n (fun s => polySignCoordExt m k (H s) i) U := by
  obtain ⟨L, hL⟩ : ∃ L : blockMonogenicSubmodule (polyBlock m) k →L[ℝ] ℝ,
      ∀ P, L P = (polySignBasis m k).equivFun P i :=
    ⟨LinearMap.toContinuousLinearMap
      ((LinearMap.proj i).comp (polySignBasis m k).equivFun.toLinearMap), fun P => rfl⟩
  refine (L.contDiff.comp_contDiffOn hH).congr fun s _ => ?_
  simp only [Function.comp_apply, hL, equivFun_polyMonogenicProj]

/-- **(2.14) at positive radii makes a toroidal sum monogenic across the axes, coefficients on
the closed orthant** ([DSS92, II.2.4.3, (2.14), p. 242]): as
`smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent`, with `H_{γ(σ, (k))}` `C¹` (in
`M⁺_{(k)}`) only on `{s ≥ 0} ∩ U`. -/
theorem smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent_orthant (hm2 : ∀ j, m j = 2)
    (K : Finset (Fin N → ℕ)) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ, ContDiffOn ℝ 1
      (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) (polyOrthant N ∩ U))
    (hL : ∀ k ∈ K, ∀ τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m k
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ k) ρ = 0) :
    Set.EqOn (smoothDirac (toroidalRadialSum m K H)) 0 (polyBlockRadiusSq m ⁻¹' U) := by
  have hm : ∀ j, 0 < m j := fun j => by rw [hm2 j]; norm_num
  obtain ⟨V, hVdef⟩ : ∃ V : Set (Fin N → ℝ), V = U ∩ {s | ∀ j, 0 < s j} := ⟨_, rfl⟩
  have hV : IsOpen V := by
    rw [hVdef]
    refine hU.inter ?_
    have h : {s : Fin N → ℝ | ∀ j, 0 < s j} = ⋂ j, {s | 0 < s j} := by ext; simp
    rw [h]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hpos : ∀ s ∈ V, ∀ j, 0 < s j := fun s hs => by rw [hVdef] at hs; exact hs.2
  have hVU : V ⊆ polyOrthant N ∩ U := fun s hs => by
    rw [hVdef] at hs
    exact ⟨mem_polyOrthant.2 fun j => (hs.2 j).le, hs.1⟩
  have hC : ∀ k ∈ K, ∀ σ i, ContDiffOn ℝ 1
      (fun s => polySignCoordExt m k (H (toroidalIndex σ k) s) i) (polyOrthant N ∩ U) :=
    fun k hk σ i => contDiffOn_polySignCoordExt k (hH k hk σ) i
  have hmono := (smoothDirac_toroidalRadialSum_eq_zero_iff hm2 K H hpos hV hmem
    (fun k hk σ => ((hH k hk σ).differentiableOn one_ne_zero).mono hVU)).2
    (fun k hk τ ρ hρ hs => hL k hk τ ρ hρ (hVU hs).2)
  rw [toroidalRadialSum_eq_sum_polyRadialSum K H hmem] at hmono ⊢
  have hLV := (smoothDirac_sum_polyRadialSum_eq_zero_iff hm K _ hpos
    (fun k hk σ i => ((hC k hk σ i).differentiableOn one_ne_zero).mono hVU) hV).1 hmono
  exact smoothDirac_sum_polyRadialSum_eq_zero_of_laurent_pos_orthant K _ hU hC
    fun k hk τ i s hs hs0 => hLV k hk τ i s (by rw [hVdef]; exact ⟨hs, hs0⟩)

/-- **Toroidally monogenic on the ball from (2.14), coefficients on the closed orthant**: as
`smoothDirac_toroidalRadialSum_eq_zero_on_ball`, with `H_{γ(σ, (k))}` `C¹` only on
`{s ≥ 0} ∩ U`, `U` containing the squared radii of `B(0, R)`. -/
theorem smoothDirac_toroidalRadialSum_eq_zero_on_ball_orthant (hm2 : ∀ j, m j = 2)
    (K : Finset (Fin N → ℕ)) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) {R : ℝ}
    (hUR : ∀ s : Fin N → ℝ, (∀ j, 0 ≤ s j) → Real.sqrt (∑ j, s j) < R → s ∈ U)
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ, ContDiffOn ℝ 1
      (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) (polyOrthant N ∩ U))
    (hL : ∀ k ∈ K, ∀ τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m k
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ k) ρ = 0) :
    Set.EqOn (smoothDirac (toroidalRadialSum m K H)) 0
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  refine (smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent_orthant hm2 K H hU hmem hH
    hL).mono fun x hx => ?_
  rw [Set.mem_preimage, mem_ball_zero_iff, norm_symm_eq_sqrt_sum_polyBlockRadiusSq] at hx
  exact hUR _ (fun j => Finset.sum_nonneg fun l _ => sq_nonneg _) hx

/-- **A radial sum is `C^n` where its coefficients are**: for `G_{σ,i}` `C^n` on `{s ≥ 0} ∩ U`,
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` is `C^n` on `{x : r²(x) ∈ U}`. -/
theorem cliffordContDiffOn_polyRadialSum (k : Fin N → ℕ) {n : ℕ}
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ) {U : Set (Fin N → ℝ)}
    (hG : ∀ σ i, ContDiffOn ℝ n (G σ i) (polyOrthant N ∩ U)) :
    CliffordContDiffOn n (polyRadialSum m k G) (polyBlockRadiusSq m ⁻¹' U) := by
  have hc : cliffordCoordinates (polyRadialSum m k G) = fun y => ∑ σ, ∑ i,
      G σ i (polyBlockRadiusSq m y) • cliffordCoordinates
        (cliffordPolynomialRealize (polyDim m) (polySignPoly m σ k i)) y := by
    funext y
    simp [cliffordCoordinates, polyRadialSum, map_sum, map_smul]
  have hr : ContDiff ℝ n (polyBlockRadiusSq m) := by
    unfold polyBlockRadiusSq
    fun_prop
  unfold CliffordContDiffOn
  rw [hc]
  exact ContDiffOn.sum fun σ _ => ContDiffOn.sum fun i _ =>
    ((hG σ i).comp hr.contDiffOn fun y hy => ⟨polyBlockRadiusSq_mem_polyOrthant y, hy⟩).smul
      ((cliffordPolynomialRealize_smooth _).of_le (by exact_mod_cast le_top)).contDiffOn

/-- **A toroidal sum is `C^n` where its coefficients are**, in `M⁺_{(k)}`, on `{s ≥ 0} ∩ U`. -/
theorem cliffordContDiffOn_toroidalRadialSum_orthant (K : Finset (Fin N → ℕ)) {n : ℕ}
    (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m)) {U : Set (Fin N → ℝ)}
    (hmem : ∀ k ∈ K, ∀ σ s, H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hH : ∀ k ∈ K, ∀ σ, ContDiffOn ℝ n
      (fun s => polyMonogenicProj m k (H (toroidalIndex σ k) s)) (polyOrthant N ∩ U)) :
    CliffordContDiffOn n (toroidalRadialSum m K H) (polyBlockRadiusSq m ⁻¹' U) := by
  rw [toroidalRadialSum_eq_sum_polyRadialSum K H hmem]
  exact CliffordContDiffOn.finset_sum fun k hk => cliffordContDiffOn_polyRadialSum k _
    fun σ i => contDiffOn_polySignCoordExt k (hH k hk σ) i

/-- **Toroidal Laurent series, coefficients on the closed orthant** ([DSS92, II.2.4.3, (2.14),
p. 242; II.0.2.2, Corollary 1, p. 149]): as `toroidal_series_monogenic`, with the
`H_{γ(σ, e(n))}` `C²` only on `{s ≥ 0} ∩ U`. -/
theorem toroidal_series_monogenic_orthant (hm2 : ∀ j, m j = 2) (hn : 2 ≤ polyDim m)
    (e : ℕ → Fin N → ℕ) (H : (Fin N → ℤ) → (Fin N → ℝ) → CliffordPolynomial (polyDim m))
    {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    (hmem : ∀ n σ s, H (toroidalIndex σ (e n)) s ∈ blockMonogenicSubmodule (polyBlock m) (e n))
    (hH : ∀ n σ, ContDiffOn ℝ 2
      (fun s => polyMonogenicProj m (e n) (H (toroidalIndex σ (e n)) s)) (polyOrthant N ∩ U))
    (hL : ∀ n τ, ∀ ρ : Fin N → ℝ, (∀ l, 0 < ρ l) → (fun l => ρ l ^ 2) ∈ U →
        toroidalLaurentVec (fun γ r => polyMonogenicProj m (e n)
          ((∏ l, r l ^ (γ l).natAbs) • H γ (fun l => r l ^ 2))) (toroidalIndex τ (e n)) ρ = 0)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hlim : TendstoLocallyUniformlyOn
      (fun M => cliffordCoordinatesL2
        (fun x => ∑ n ∈ Finset.range M, toroidalRadialSum m {e n} H x))
      (cliffordCoordinatesL2 f) atTop
      (euclideanSpaceEquiv (polyDim m) ⁻¹' (polyBlockRadiusSq m ⁻¹' U))) :
    CliffordContDiffOn 2 f (polyBlockRadiusSq m ⁻¹' U) ∧
      Set.EqOn (smoothDirac f) 0 (polyBlockRadiusSq m ⁻¹' U) := by
  have hΩ : IsOpen (polyBlockRadiusSq m ⁻¹' U) := hU.preimage continuous_polyBlockRadiusSq
  refine (smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum hn hΩ (fun n => ?_) hlim).1
  have hmem' : ∀ k ∈ ({e n} : Finset (Fin N → ℕ)), ∀ σ s,
      H (toroidalIndex σ k) s ∈ blockMonogenicSubmodule (polyBlock m) k := fun k hk => by
    rw [Finset.mem_singleton.1 hk]; exact hmem n
  refine ⟨cliffordContDiffOn_toroidalRadialSum_orthant {e n} H hmem' fun k hk => ?_,
    smoothDirac_toroidalRadialSum_eq_zero_of_toroidalLaurent_orthant hm2 {e n} H hU hmem'
      (fun k hk σ => ?_) fun k hk => ?_⟩
  · rw [Finset.mem_singleton.1 hk]; exact hH n
  · rw [Finset.mem_singleton.1 hk]; exact (hH n σ).of_le (by norm_num)
  · rw [Finset.mem_singleton.1 hk]; exact hL n

end CliffordAnalysis
