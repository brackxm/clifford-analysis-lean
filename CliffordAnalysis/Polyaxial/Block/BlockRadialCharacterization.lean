/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockRadialCoefficientRegular
public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentOrthant

/-!
# Monogenic radial sums on a ball and the Laurent system

For `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}` and an order `(k)`, this file characterizes the radial sums
`∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` that are monogenic on a ball, block axes included, by the Laurent
system (2.9) of [DSS92, II.2.3.4, p. 239] at positive radii, for coefficients with the
regularity up to the axes that the coefficients of a monogenic function have.

**Radial regularity.** Coefficients `G` with partial derivatives `D_j G` on
`{s ≥ 0} ∩ U` (`RadialRegular`): `G` and the `D_j G` are continuous on `{s ≥ 0} ∩ U`, and along the
curves `t ↦ (…, s_j − a² + t², …)`, `a² ≤ s_j`, traced by the squared radii on the coordinate
lines of `ℝ^m`, `G` has derivative `2a D_j G(s)` at `t = a`.

* `polyBlockRadiusSq_update`, `sq_le_polyBlockRadiusSq` — on the coordinate line
  `t ↦ x + (t − x_l)e_l`, `l ∈ M_j`, the squared radii are `(…, r_j² − x_l² + t², …)`.
* `radialDerivCLM` — the partial derivatives as a linear map.
* `smoothDirac_polyRadialSum_eq_zero_of_radialRegular` — **the converse**: radially regular
  coefficients satisfying the Laurent system (with the `D_j G` as derivatives) at the points of
  `U` with all `s_j > 0` give a radial sum monogenic on `{x : r²(x) ∈ U}`, axes included.
* `polyOrthant_inter_sqrt_lt`, `radialRegular_polySignRadialSeries`,
  `polySignRadialSeriesDeriv_eq_fderiv`, `laurent_polySignRadialSeries` — **the forward
  direction**: for `f` monogenic near `B(0, R)`, the radial coefficients `G̃_{σ,i}` of `f`, with
  `D_j G̃_{σ,i}`, are radially regular on `{s ≥ 0, √(∑_j s_j) < R}` and satisfy the Laurent system
  at positive radii.
* `smoothDirac_polyRadialSum_polySignRadialSeries` — hence the radial sum of every order of a
  monogenic `f`, `Π_{(k)} f`, is monogenic on the whole ball through this route as well.

## Deviations from the source

The source does not discuss the block axes. Differentiability of the coefficients is along the
curves of squared radii (`RadialRegular`), the form that the coefficients of a monogenic
function are shown to have (`Polyaxial/Block/BlockRadialCoefficientRegular.lean`); the Laurent system is
written with the partial derivatives `D_j G` in place of `∂_j G`, which agree at positive radii.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-- On the coordinate line `t ↦ x + (t − x_l)e_l`, `l ∈ M_j`, the squared radii are
`(…, r_j² − x_l² + t², …)`. -/
theorem polyBlockRadiusSq_update (x : EuclideanPoint (polyDim m)) {j : Fin N}
    {l : Fin (polyDim m)} (hl : l ∈ polyBlock m j) (t : ℝ) :
    polyBlockRadiusSq m (Function.update x l t) =
      Function.update (polyBlockRadiusSq m x) j (polyBlockRadiusSq m x j - x l ^ 2 + t ^ 2) := by
  funext j'
  by_cases hj : j' = j
  · subst hj
    rw [Function.update_self]
    simp only [polyBlockRadiusSq]
    rw [← Finset.add_sum_erase _ _ hl, ← Finset.add_sum_erase _ _ hl, Function.update_self,
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
    ring
  · rw [Function.update_of_ne hj]
    simp only [polyBlockRadiusSq]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hil : i ≠ l := fun h => by
      subst h
      exact Finset.disjoint_left.1 (polyBlock_disjoint m j' j hj) hi hl
    rw [Function.update_of_ne hil]

/-- `x_l² ≤ r_j²` for `l ∈ M_j`. -/
theorem sq_le_polyBlockRadiusSq (x : EuclideanPoint (polyDim m)) {j : Fin N}
    {l : Fin (polyDim m)} (hl : l ∈ polyBlock m j) : x l ^ 2 ≤ polyBlockRadiusSq m x j :=
  Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) hl

/-- The partial derivatives `(D_j)_j` as a linear map `v ↦ ∑_j D_j v_j`. -/
def radialDerivCLM (D : Fin N → (Fin N → ℝ) → ℝ) (s : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ j, D j s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) j

theorem radialDerivCLM_single (D : Fin N → (Fin N → ℝ) → ℝ) (s : Fin N → ℝ) (j : Fin N) :
    radialDerivCLM D s (Pi.single j 1) = D j s := by
  simp [radialDerivCLM, Pi.single_apply]

/-- **Radial regularity** of a coefficient `G` with partial derivatives `D_j` on `{s ≥ 0} ∩ U`:
`G` and the `D_j` are continuous there, and `t ↦ G(…, s_j − a² + t², …)` has derivative
`2a D_j(s)` at `t = a` for `a² ≤ s_j`. -/
def RadialRegular (G : (Fin N → ℝ) → ℝ) (D : Fin N → (Fin N → ℝ) → ℝ) (U : Set (Fin N → ℝ)) :
    Prop :=
  ContinuousOn G (polyOrthant N ∩ U) ∧ (∀ j, ContinuousOn (D j) (polyOrthant N ∩ U)) ∧
    ∀ j, ∀ s ∈ polyOrthant N ∩ U, ∀ a : ℝ, a ^ 2 ≤ s j →
      HasDerivAt (fun t => G (Function.update s j (s j - a ^ 2 + t ^ 2))) (2 * a * D j s) a

/-- **The converse, for radially regular coefficients** ([DSS92, II.2.3.4, (2.9), p. 239]): if
the coefficients `G_{σ,i}` with partial derivatives `D_{σ,i,j}` are radially regular on
`{s ≥ 0} ∩ U`, `U` open, and satisfy the Laurent system (with the `D` as derivatives) at the
points of `U` with all `s_j > 0`, then `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` is monogenic on all of
`{x : r²(x) ∈ U}`, the block axes included. -/
theorem smoothDirac_polyRadialSum_eq_zero_of_radialRegular (k : Fin N → ℕ)
    (G : (Fin N → Bool) → Fin (polySignDim m k) → (Fin N → ℝ) → ℝ)
    (D : (Fin N → Bool) → Fin (polySignDim m k) → Fin N → (Fin N → ℝ) → ℝ)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hreg : ∀ σ i, RadialRegular (G σ i) (D σ i) U)
    (hL : ∀ τ i, ∀ s ∈ U, (∀ j, 0 < s j) → ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffOfDeriv m k j (!τ j) (G (blockFlip j τ) i)
        (radialDerivCLM (D (blockFlip j τ) i)) s = 0) :
    Set.EqOn (smoothDirac (polyRadialSum m k G)) 0 (polyBlockRadiusSq m ⁻¹' U) := by
  intro x hx
  have hxS : polyBlockRadiusSq m x ∈ polyOrthant N ∩ U :=
    ⟨polyBlockRadiusSq_mem_polyOrthant x, hx⟩
  rw [smoothDirac_polyRadialSum_of_hasDerivAt k G (fun σ i => radialDerivCLM (D σ i)) fun σ i j l
      hl => ?_,
    Pi.zero_apply]
  · refine Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun i _ => ?_
    have hc : ContinuousOn (fun s => ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
        polyaxialLaurentCoeffOfDeriv m k j (!τ j) (G (blockFlip j τ) i)
          (radialDerivCLM (D (blockFlip j τ) i)) s) (polyOrthant N ∩ U) := by
      refine continuousOn_finsetSum _ fun j _ => continuousOn_const.mul ?_
      have hG := (hreg (blockFlip j τ) i).1
      have hDj := (hreg (blockFlip j τ) i).2.1 j
      unfold polyaxialLaurentCoeffOfDeriv
      simp only [radialDerivCLM_single]
      cases (!τ j)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact continuousOn_const.mul hDj
      · simp only [↓reduceIte]
        exact ((continuousOn_const.mul hG).add
          ((continuousOn_const.mul (continuous_apply j).continuousOn).mul hDj)).neg
    rw [eq_zero_of_forall_pos_eq_zero_orthant hU hc (hL τ i) hxS, zero_smul]
  · -- the line derivative from radial regularity
    have h := (hreg σ i).2.2 j _ hxS (x l) (sq_le_polyBlockRadiusSq x hl)
    rw [radialDerivCLM_single]
    have hfun : (fun t => G σ i (polyBlockRadiusSq m (Function.update x l t))) =
        fun t => G σ i (Function.update (polyBlockRadiusSq m x) j
          (polyBlockRadiusSq m x j - x l ^ 2 + t ^ 2)) := by
      funext t; rw [polyBlockRadiusSq_update x hl]
    rw [hfun]
    exact h

/-- The domain `{s : √(∑_j s_j) < R}`; with the orthant it is `{s ≥ 0, √(∑_j s_j) < R}`. -/
theorem polyOrthant_inter_sqrt_lt {R : ℝ} (s : Fin N → ℝ) :
    s ∈ polyOrthant N ∩ {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} ↔
      (∀ j, 0 ≤ s j) ∧ Real.sqrt (∑ j, s j) < R := by
  rw [Set.mem_inter_iff, mem_polyOrthant]; rfl

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The radial coefficients of a monogenic function are radially regular**
([DSS92, II.2.3.4, p. 239]): `G̃_{σ,i}` with `D_j G̃_{σ,i}` is radially regular on
`{s ≥ 0, √(∑_j s_j) < R}`. -/
theorem radialRegular_polySignRadialSeries (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) :
    RadialRegular (polySignRadialSeries m f σ k i) (polySignRadialSeriesDeriv m f σ k i)
      {s | Real.sqrt (∑ j, s j) < R} := by
  have hset : polyOrthant N ∩ {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} =
      {s | (∀ j, 0 ≤ s j) ∧ Real.sqrt (∑ j, s j) < R} := by
    ext s; exact polyOrthant_inter_sqrt_lt s
  refine ⟨?_, fun j => ?_, fun j s hs a ha => ?_⟩
  · rw [hset]; exact continuousOn_polySignRadialSeries hm hn hΩ hf hD hB σ k i
  · rw [hset]; exact continuousOn_polySignRadialSeriesDeriv hm hn hΩ hf hD hB σ k i j
  · rw [hset] at hs
    exact hasDerivAt_polySignRadialSeries_update hm hn hΩ hf hD hB σ k i j hs.1 hs.2 ha

/-- At positive radii `G̃_{σ,i}` is the smooth radial coefficient `G_{σ,i}` near `s`, and
`D_j G̃_{σ,i}(s) = ∂_j G_{σ,i}(s)`. -/
theorem polySignRadialSeriesDeriv_eq_fderiv (σ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) (j : Fin N) {s : Fin N → ℝ} (hs : s ∈ polyRadialDomain N R) :
    polySignRadialSeriesDeriv m f σ k i j s =
      fderiv ℝ (polySignRadialCoeff m f σ k i) s (Pi.single j 1) := by
  have hsd : DifferentiableAt ℝ (polySignRadialCoeff m f σ k i) s :=
    ((contDiffOn_polySignRadialCoeff hm hn hΩ hf hD hB σ k i).contDiffAt
      ((isOpen_polyRadialDomain R).mem_nhds hs)).differentiableAt (by simp)
  -- the curve through `s` at `a = √(s_j)`
  obtain ⟨a, ha⟩ : ∃ a, a = √(s j) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; exact Real.sqrt_pos.2 (hs.1 j)
  have ha2 : a ^ 2 = s j := by rw [ha, Real.sq_sqrt (hs.1 j).le]
  have h1 := hasDerivAt_polySignRadialSeries_update hm hn hΩ hf hD hB σ k i j
    (fun l => (hs.1 l).le) hs.2 ha2.le
  -- the same curve, through the smooth coefficient
  have hcurve : HasDerivAt (fun t : ℝ => Function.update s j (s j - a ^ 2 + t ^ 2))
      ((2 * a) • (Pi.single j 1 : Fin N → ℝ)) a := by
    have h := (hasDerivAt_update s j (s j - a ^ 2 + a ^ 2)).scomp a
      ((hasDerivAt_pow 2 a).const_add (s j - a ^ 2))
    simpa [Function.comp_def] using h
  have hupd : Function.update s j (s j - a ^ 2 + a ^ 2) = s := by simp
  have hsd' : HasFDerivAt (polySignRadialCoeff m f σ k i)
      (fderiv ℝ (polySignRadialCoeff m f σ k i) s)
      (Function.update s j (s j - a ^ 2 + a ^ 2)) := by rw [hupd]; exact hsd.hasFDerivAt
  have h2 := hsd'.comp_hasDerivAt a hcurve
  -- the two agree near `a`
  have hev : (fun t => polySignRadialSeries m f σ k i
      (Function.update s j (s j - a ^ 2 + t ^ 2))) =ᶠ[𝓝 a]
      (polySignRadialCoeff m f σ k i ∘ fun t => Function.update s j (s j - a ^ 2 + t ^ 2)) := by
    have hcont : ContinuousAt (fun t : ℝ => Function.update s j (s j - a ^ 2 + t ^ 2)) a :=
      hcurve.continuousAt
    have hmem : (fun t : ℝ => Function.update s j (s j - a ^ 2 + t ^ 2)) a ∈
        polyRadialDomain N R := by simp only [hupd]; exact hs
    filter_upwards [hcont.preimage_mem_nhds ((isOpen_polyRadialDomain R).mem_nhds hmem)]
      with t ht
    exact polySignRadialSeries_eq_polySignRadialCoeff hm hn hΩ hf hD hB σ k i ht.1 ht.2
  have h3 := h1.congr_of_eventuallyEq hev.symm
  have huniq := h3.unique h2
  rw [map_smul, smul_eq_mul] at huniq
  have h2a : (2 * a) ≠ 0 := by positivity
  exact mul_left_cancel₀ h2a huniq

/-- **The Laurent system for the radial coefficients of a monogenic function**, with the
partial derivatives `D_j G̃`, at positive radii in the ball ([DSS92, II.2.3.4, (2.9), p. 239]). -/
theorem laurent_polySignRadialSeries (τ : Fin N → Bool) (k : Fin N → ℕ)
    (i : Fin (polySignDim m k)) {s : Fin N → ℝ} (hsR : Real.sqrt (∑ j, s j) < R)
    (hpos : ∀ j, 0 < s j) :
    ∑ j, (-1 : ℝ) ^ blockSignExponent τ j *
      polyaxialLaurentCoeffOfDeriv m k j (!τ j) (polySignRadialSeries m f (blockFlip j τ) k i)
        (radialDerivCLM (polySignRadialSeriesDeriv m f (blockFlip j τ) k i)) s = 0 := by
  have hs : s ∈ polyRadialDomain N R := ⟨hpos, hsR⟩
  rw [← sum_polyaxialLaurentCoeffSmooth_eq_zero hm hn hΩ hf hD hB τ k i hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [polyaxialLaurentCoeffOfDeriv, polyaxialLaurentCoeffSmooth, radialDerivCLM_single,
    polySignRadialSeriesDeriv_eq_fderiv hm hn hΩ hf hD hB _ k i j hs,
    polySignRadialSeries_eq_polySignRadialCoeff hm hn hΩ hf hD hB _ k i hpos hsR]

/-- **Each order of a monogenic function, through its radial coefficients, is monogenic on the
ball** ([DSS92, II.2.3.4, p. 239]): `∑_σ x^σ ∑_i G̃_{σ,i}(r²) P_i` is monogenic on `B(0, R)`,
block axes included, by the converse `smoothDirac_polyRadialSum_eq_zero_of_radialRegular`
applied to the radially regular coefficients of `f`. -/
theorem smoothDirac_polyRadialSum_polySignRadialSeries (k : Fin N → ℕ) :
    Set.EqOn (smoothDirac (polyRadialSum m k fun σ i => polySignRadialSeries m f σ k i)) 0
      ((euclideanSpaceEquiv (polyDim m)).symm ⁻¹' ball 0 R) := by
  have hU : IsOpen {s : Fin N → ℝ | Real.sqrt (∑ j, s j) < R} :=
    isOpen_lt (by fun_prop) continuous_const
  refine (smoothDirac_polyRadialSum_eq_zero_of_radialRegular k _
    (fun σ i => polySignRadialSeriesDeriv m f σ k i) hU
    (fun σ i => radialRegular_polySignRadialSeries hm hn hΩ hf hD hB σ k i)
    fun τ i s hs hpos => laurent_polySignRadialSeries hm hn hΩ hf hD hB τ k i hs hpos).mono
    fun x hx => ?_
  rw [Set.mem_preimage, mem_ball_zero_iff, norm_symm_eq_sqrt_sum_polyBlockRadiusSq] at hx
  exact hx

end Expansion

end CliffordAnalysis
