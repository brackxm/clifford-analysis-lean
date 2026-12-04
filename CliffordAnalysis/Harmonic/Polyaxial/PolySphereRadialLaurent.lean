/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Polyaxial.PolySphereDiracLaurent
public import CliffordAnalysis.Harmonic.Polyaxial.PolyaxialDomainRadialDerivative

/-!
# The Laurent system `∑_j Ω_j(∂_{r_j} + Γ_{ω_j}/r_j) Π_{(k)} f = 0` in `L₂(S; V)`

[DSS92, II.2.3.3–2.3.4, pp. 237–239]: for `f` monogenic, `∂ₓ Π_{(k)} f = 0`, and with
`∂_{x_j} = ω_j(∂_{r_j} + Γ_{ω_j}/r_j)` this is the system (2.8) for the pieces of `Π_{(k)} f`.
For `f` of class `C¹` near the products of spheres of radii close to `ρ`, `ρ_j ≠ 0`, this file
identifies the Euler term of `Harmonic/Polyaxial/PolySphereDiracLaurent.lean` with the radial derivative
of the `L₂(S; V)`-valued map `ρ ↦ f|_ρ`:

* `hasDerivAt_continuousMap_of_partial_local` — the differentiation of
  `Harmonic/Polyaxial/PolySphereRadialDerivative.lean` with hypotheses near one parameter only.
* `polySphereRadialClassFn` — `ρ ↦ f|_ρ ∈ L₂(S; V)`, `0` where `f|_ρ` is not continuous.
* `smoothBlockEuler_polySphereRadialPoint` — `E_j f(ρω) = ρ_j Df(ρω)(ω_j)`.
* `hasDerivAt_polySphereRadialClassFn` — **`∂_{ρ_j} f|_ρ = ρ_j⁻¹ (E_j f)|_ρ`** in `L₂(S; V)`.
* `sum_polySphereVecL2_hasDerivAt_eq_zero` — **the Laurent system** ([DSS92, II.2.3.4, (2.8),
  pp. 238–239], in `L₂(S; V)`): for `f` monogenic, `m_j ≥ 1`, the `L₂(S; V)`-valued map
  `ρ ↦ Π_{(k)} f|_ρ` has partial derivatives `D_j` with
  `∑_j Ω_j (D_j + ρ_j⁻¹ ∑_σ λ_j(σ) P^σ_{(k)} f|_ρ) = 0`, `λ_j(σ) = (−1)^{σ_j+1} k_j + σ_j(m_j − 1)`.

## Deviations from the source

The source writes (2.8) pointwise for the functions `A^σ_{(k)}(r)` of the radii of a monogenic
`f` on its domain; here it is the identity of `L₂(S; V)` classes at one radius `ρ`, for `f` of
class `C¹` and monogenic on an open set containing the products of spheres of radii near `ρ`,
with `P^σ_{(k)} f|_ρ` in place of `ω^σ A^σ_{(k)}`. The source does not restrict the domain to a
ball; neither does this statement.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

section Curry

variable {Y : Type*} [UniformSpace Y] [CompactSpace Y] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- **Differentiating a family of continuous functions near one parameter**: if `F t = f(t, ·)`
for `t` near `t₀`, `∂_t f` exists there and is jointly continuous there, then `F` has the
derivative `∂_t f(t₀, ·)` at `t₀` in `C(Y, E)`. -/
theorem hasDerivAt_continuousMap_of_partial_local {f f' : ℝ → Y → E} {F : ℝ → C(Y, E)}
    {t₀ ε : ℝ} (hε : 0 < ε) (hF : ∀ t ∈ Metric.ball t₀ ε, ⇑(F t) = f t)
    (hf' : ContinuousOn (fun p : ℝ × Y => f' p.1 p.2) (Metric.ball t₀ ε ×ˢ univ))
    (hd : ∀ t ∈ Metric.ball t₀ ε, ∀ y, HasDerivAt (fun s => f s y) (f' t y) t)
    (hc : Continuous (f' t₀)) :
    HasDerivAt F ⟨f' t₀, hc⟩ t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro η hη
  have hTU : TendstoUniformly f' (f' t₀) (𝓝 t₀) :=
    ContinuousOn.tendstoUniformly (f := f') (Metric.ball_mem_nhds t₀ hε) hf'
  have hU := Metric.tendstoUniformly_iff.1 hTU η hη
  obtain ⟨δ, hδ, hδη⟩ := Metric.eventually_nhds_iff.1 hU
  have hδ'0 : 0 < min δ ε := lt_min hδ hε
  have hsub : Metric.ball t₀ (min δ ε) ⊆ Metric.ball t₀ ε :=
    Metric.ball_subset_ball (min_le_right _ _)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ'0] with h hh
  have hth : t₀ + h ∈ Metric.ball t₀ (min δ ε) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, ← sub_zero h, ← dist_eq_norm]
    exact hh
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun y => ?_
  have hb : ∀ τ ∈ Metric.ball t₀ (min δ ε), ‖f' τ y - f' t₀ y‖ ≤ η := by
    intro τ hτ
    have := hδη (lt_of_lt_of_le hτ (min_le_left _ _)) y
    rw [← dist_eq_norm, dist_comm]
    exact this.le
  have hg : ∀ τ ∈ Metric.ball t₀ (min δ ε), HasDerivAt (fun τ => f τ y - τ • f' t₀ y)
      (f' τ y - f' t₀ y) τ := fun τ hτ => by
    have := (hd τ (hsub hτ) y).sub ((hasDerivAt_id τ).smul_const (f' t₀ y))
    convert this using 1
    · funext s
      simp
    · simp
  have key := (convex_ball t₀ (min δ ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun τ => f τ y - τ • f' t₀ y) (f' := fun τ => f' τ y - f' t₀ y)
    (fun τ hτ => (hg τ hτ).hasDerivWithinAt) hb (Metric.mem_ball_self hδ'0) hth
  simp only [ContinuousMap.sub_apply, ContinuousMap.coe_mk, ContinuousMap.smul_apply,
    hF _ (hsub hth), hF _ (hsub (Metric.mem_ball_self hδ'0))]
  rw [add_sub_cancel_left] at key
  convert key using 2
  rw [add_smul]
  abel

end Curry

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- `ρ ↦ f|_ρ ∈ L₂(S; V)`, the class of `q ↦ f(ρ_1q_1, …, ρ_Nq_N)`, and `0` where that is not
continuous. -/
def polySphereRadialClassFn (ρ : Fin N → ℝ)
    (h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) : PolySphereL2 m := by
  classical
  exact if hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
    (h (polySphereRadialPoint m ρ q)) then polySphereRadialClass m ρ h hc else 0

theorem polySphereRadialClassFn_eq (ρ : Fin N → ℝ)
    {h : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
      (h (polySphereRadialPoint m ρ q))) :
    polySphereRadialClassFn m ρ h = polySphereRadialClass m ρ h hc := by
  simp only [polySphereRadialClassFn, hc, ↓reduceDIte]

/-- `∑_{i ∈ M_j} x_i e_i = ρ_j ω_j` at `x = (ρ_1ω_1, …)`, as a point of `ℝ^m`. -/
theorem sum_polySphereRadialPoint_single (ρ : Fin N → ℝ) (q : PolySphere m) (j : Fin N) :
    ∑ i ∈ polyBlock m j, polySphereRadialPoint m ρ q i • (Pi.single i 1 : EuclideanPoint _) =
      ρ j • polyBlockDir m j q := by
  funext i'
  obtain ⟨j', r, rfl⟩ := exists_polyIndex_eq m i'
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, polyBlockDir, polyFlattenEquiv_polyIndex]
  by_cases hj : j' = j
  · subst hj
    simp [mem_polyBlock, polySphereRadialPoint, polyFlattenEquiv_polyIndex]
  · have hnot : polyIndex m j' r ∉ polyBlock m j := fun h => by
      obtain ⟨r', hr'⟩ := mem_polyBlock.1 h
      exact hj (polyIndex_block_eq m hr').symm
    simp [hnot, hj]

/-- **`E_j f(ρω) = ρ_j Df(ρω)(ω_j)`**: the block Euler operator is `ρ_j ∂_{ρ_j}`. -/
theorem smoothBlockEuler_polySphereRadialPoint (ρ : Fin N → ℝ) (q : PolySphere m) (j : Fin N)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hf : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y))
      (polySphereRadialPoint m ρ q)) :
    smoothBlockEuler (polyBlock m j) f (polySphereRadialPoint m ρ q) =
      ρ j • (euclideanCliffordCoordinateEquiv (polyDim m)).symm (fderiv ℝ
        (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y))
          (polySphereRadialPoint m ρ q) (polyBlockDir m j q)) := by
  simp only [smoothBlockEuler, smoothPartial_eq_fderiv _ hf]
  rw [← map_smul, ← map_smul, ← sum_polySphereRadialPoint_single, map_sum, map_sum]
  simp only [map_smul]

/-- **`∂_{ρ_j} f|_ρ = ρ_j⁻¹ (E_j f)|_ρ` in `L₂(S; V)`**, for `f` of class `C¹` on an open set
containing the products of spheres of radii `(ρ_1, …, t, …, ρ_N)`, `|t − ρ_j| < ε`. -/
theorem hasDerivAt_polySphereRadialClassFn
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    {ρ : Fin N → ℝ} {j : Fin N} (hρ : ρ j ≠ 0) {ε : ℝ} (hε : 0 < ε)
    (hS : ∀ t ∈ Metric.ball (ρ j) ε, ∀ q,
      polySphereRadialPoint m (Function.update ρ j t) q ∈ U) :
    HasDerivAt (fun t => polySphereRadialClassFn m (Function.update ρ j t) f)
      ((ρ j)⁻¹ • polySphereRadialClass m ρ (smoothBlockEuler (polyBlock m j) f)
        (continuous_coord_smoothBlockEuler hU hf ρ (fun q => by
          simpa using hS (ρ j) (Metric.mem_ball_self hε) q) _)) (ρ j) := by
  classical
  have hS0 : ∀ q, polySphereRadialPoint m ρ q ∈ U := fun q => by
    simpa using hS (ρ j) (Metric.mem_ball_self hε) q
  obtain ⟨Fc, hFc⟩ : ∃ Fc, Fc = fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y) :=
    ⟨_, rfl⟩
  rw [← hFc] at hf
  -- the curve of continuous functions
  obtain ⟨F, hF⟩ : ∃ F : ℝ → C(PolySphere m, EuclideanCliffordCoordinates (polyDim m)),
      F = fun t => if hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (f (polySphereRadialPoint m (Function.update ρ j t) q)) then ⟨_, hc⟩ else 0 :=
    ⟨_, rfl⟩
  have hfun : (fun t => polySphereRadialClassFn m (Function.update ρ j t) f) =
      fun t => polySphereContinuousL2 m (F t) := by
    funext t
    simp only [hF, polySphereRadialClassFn]
    split_ifs with h
    · rfl
    · exact (map_zero _).symm
  have hγ : Continuous fun p : ℝ × PolySphere m =>
      polySphereRadialPoint m (Function.update ρ j p.1) p.2 :=
    continuous_polyPolarReal.comp
      (((continuous_const.update j continuous_id).comp continuous_fst).prodMk continuous_snd)
  have hmaps : MapsTo (fun p : ℝ × PolySphere m =>
      polySphereRadialPoint m (Function.update ρ j p.1) p.2) (Metric.ball (ρ j) ε ×ˢ univ) U :=
    fun p hp => hS p.1 hp.1 p.2
  have hcont : ∀ t ∈ Metric.ball (ρ j) ε, Continuous fun q => euclideanCliffordCoordinateEquiv
      (polyDim m) (f (polySphereRadialPoint m (Function.update ρ j t) q)) := fun t ht => by
    have := hf.continuousOn.comp_continuous (hγ.comp (continuous_const.prodMk continuous_id))
      (fun q => hS t ht q)
    rw [hFc] at this
    exact this
  have hc0 : Continuous fun q => fderiv ℝ Fc (polySphereRadialPoint m ρ q) (polyBlockDir m j q) :=
    ((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous
      (continuous_polySphereRadialPoint ρ) hS0).clm_apply (continuous_polyBlockDir j)
  have hd := hasDerivAt_continuousMap_of_partial_local (F := F) (t₀ := ρ j)
    (f := fun t q => Fc (polySphereRadialPoint m (Function.update ρ j t) q))
    (f' := fun t q => fderiv ℝ Fc (polySphereRadialPoint m (Function.update ρ j t) q)
      (polyBlockDir m j q)) hε
    (fun t ht => by
      rw [hF]
      simp only [hcont t ht, ↓reduceDIte, ContinuousMap.coe_mk, hFc])
    (((hf.continuousOn_fderiv_of_isOpen hU le_rfl).comp hγ.continuousOn hmaps).clm_apply
      ((continuous_polyBlockDir j).comp continuous_snd).continuousOn)
    (fun t ht q => ((hf.contDiffAt (hU.mem_nhds (hS t ht q))).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_polyPolarReal ρ j q t))
    (by rw [Function.update_eq_self]; exact hc0)
  rw [hfun]
  convert (polySphereContinuousL2 m).hasFDerivAt.comp_hasDerivAt (ρ j) hd using 1
  · rfl
  · simp only [Function.update_eq_self]
    have key : ∀ hc : Continuous fun q => euclideanCliffordCoordinateEquiv (polyDim m)
        (smoothBlockEuler (polyBlock m j) f (polySphereRadialPoint m ρ q)),
        polySphereContinuousL2 m ⟨_, hc⟩ = ρ j • polySphereContinuousL2 m ⟨_, hc0⟩ := by
      intro hc
      rw [← map_smul]
      congr 1
      ext q s
      have hdq : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y))
          (polySphereRadialPoint m ρ q) := by
        rw [← hFc]
        exact (hf.contDiffAt (hU.mem_nhds (hS0 q))).differentiableAt one_ne_zero
      simp [smoothBlockEuler_polySphereRadialPoint ρ q j hdq, hFc]
    rw [polySphereRadialClass, key, smul_smul, inv_mul_cancel₀ hρ, one_smul]

/-- **The Laurent system in `L₂(S; V)`** ([DSS92, II.2.3.3–2.3.4, (2.8), pp. 237–239]),
`m_j ≥ 1`, all `ρ_j ≠ 0`: for `f` of class `C¹` and monogenic on an open set containing the
products of spheres of radii `ρ` and `(ρ_1, …, t, …, ρ_N)`, `|t − ρ_j| < ε`, the
`L₂(S; V)`-valued map `ρ ↦ Π_{(k)} f|_ρ` has partial derivatives `D_j` at `ρ` with
`∑_j Ω_j (D_j + ρ_j⁻¹ ∑_σ λ_j(σ) P^σ_{(k)} f|_ρ) = 0`, `λ_j(σ) = (−1)^{σ_j+1} k_j + σ_j(m_j − 1)`:
`∂ₓ Π_{(k)} f = ∑_j ω_j (∂_{r_j} + Γ_{ω_j}/r_j) Π_{(k)} f = 0` on the product. -/
theorem exists_hasDerivAt_polySphereLaurent (hm : ∀ j, 0 < m j)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
    (hD : ∀ x ∈ U, smoothDirac f x = 0) {ρ : Fin N → ℝ} (hρ : ∀ j, ρ j ≠ 0) {ε : ℝ}
    (hε : 0 < ε) (hS0 : ∀ q, polySphereRadialPoint m ρ q ∈ U)
    (hS : ∀ j, ∀ t ∈ Metric.ball (ρ j) ε, ∀ q,
      polySphereRadialPoint m (Function.update ρ j t) q ∈ U) (k : Fin N → ℕ) :
    ∃ D : Fin N → PolySphereL2 m,
      (∀ j, HasDerivAt (fun t => (polySphereMonogenicL2 m k).starProjection
        (polySphereRadialClassFn m (Function.update ρ j t) f)) (D j) (ρ j)) ∧
      ∑ j, polySphereVecL2 m j (D j + (ρ j)⁻¹ •
        ∑ σ, ((-1 : ℝ) ^ ((σ j).toNat + 1) * k j + (σ j).toNat * ((m j : ℝ) - 1)) •
          (polySpherePieceL2 m σ k).starProjection (polySphereRadialClass m ρ f
            (hf.continuousOn.comp_continuous (continuous_polySphereRadialPoint ρ) hS0))) = 0 := by
  refine ⟨fun j => (polySphereMonogenicL2 m k).starProjection ((ρ j)⁻¹ •
    polySphereRadialClass m ρ (smoothBlockEuler (polyBlock m j) f)
      (continuous_coord_smoothBlockEuler hU hf ρ hS0 _)), fun j => ?_, ?_⟩
  · exact (polySphereMonogenicL2 m k).starProjection.hasFDerivAt.comp_hasDerivAt (ρ j)
      (hasDerivAt_polySphereRadialClassFn hU hf (hρ j) hε (hS j))
  · have h := sum_polySphereVecL2_eq_zero_of_smoothDirac_eq_zero hm hU hf hD hρ hS0 k
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only
    rw [map_smul ((polySphereMonogenicL2 m k).starProjection), ← smul_add, map_smul, add_comm]

end CliffordAnalysis
