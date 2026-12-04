/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.TraceBound

/-!
# The pairing of `ML²` through the traces, and the ball pairing in polar coordinates

[BDS82, 29.6.1, p. 228] puts, on the functions monogenic in the open unit ball with
`lim_{r→1⁻} ∫_{S^{n−1}} |f(rω)|₀² dS < ∞`, the inner product
`(f, g)_{1,S} = lim_{r→1⁻} ∫_{S^{n−1}} f̄(rω) g(rω) dS`, and [BDS82, 29.6.3 (1), (29.6), p. 230]
identifies it with the pairing of the boundary values: `(f, g)_{1,S} = (f, g)_S`, and
`‖f‖²_{1,S} = ‖f‖²_S`. [BDS82, 29.7.1, pp. 231–232] writes the pairing of `ML²(B(0,1))` in polar
coordinates: `∫_{B(0,1)} f̄(x) g(x) dx = ∫₀¹ rᵐ (∫_{S^m} f̄(rω) g(rω) dS) dr`, `m + 1` the
dimension.

Here: the traces `g_r = g(r ·)` of a function monogenic in the ball with bounded sphere integrals
converge in `L²(S^{n−1}; Cl_{0,n})` (`exists_tendsto_sphereContinuousL2_iff_bounded`), and the
pairings of the traces converge to the pairing of the limits, Clifford-valued
(`cliffordSphereInnerL2`, in coordinates since `Cl_{0,n}` carries no topology here), real-valued,
and for the norm; this needs only the convergence of the traces, so it is stated first for any
functions with convergent traces. The polar formula is `setIntegral_euclideanBall_of_integrableOn`
read for the integrand `f̄ g`.

## Main results

* `continuous_cliffordSphereInnerL2` — the Clifford-valued pairing of `L²(S^{n−1}; Cl_{0,n})` is
  jointly continuous, in coordinates.
* `exists_continuous_eq_trace` — a continuous coordinate map agreeing with the trace `g_r` is the
  coordinate map of `g_r`.
* `tendsto_sphereInner_of_tendsto`, `tendsto_sphereScalarInner_of_tendsto`,
  `tendsto_sphereScalarInner_self_of_tendsto` — **the pairings of the traces converge to the
  pairing of the boundary values** [BDS82, (29.6)].
* `exists_tendsto_sphereInner_of_bounded` — **the inner product of `ML²` is well defined and is that
  of the boundary values** [BDS82, 29.6.1, 29.6.3 (1)], for monogenic functions with bounded sphere
  integrals, `n ≥ 2`.
* `setIntegral_euclideanBall_eq_integral_sphereInner`,
  `setIntegral_euclideanBall_eq_integral_sphereScalarInner` — **the ball pairing in polar
  coordinates** [BDS82, 29.7.1].

## Deviations

The source's normalization `1/ω_{m+1}` is dropped on both sides, and its `ℝ^{m+1}` with values in
`A` is `ℝⁿ` with values in `Cl_{0,n}`, as in `AnalyticFunctional/TraceBound.lean`. The source's
finite limit of the sphere integrals is read as their boundedness for `0 < r < 1` (they increase
with `r`, see `exists_tendsto_sphereContinuousL2_iff_bounded`). The source's `dS` on `S^m` is the
surface measure `σ` of `S^{n−1}`. The polar formula is stated for any `f`, `g` whose product is
integrable on the ball, monogenic or not.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric MeasureTheory

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The pairing of the traces -/

/-- **The Clifford-valued pairing of `L²(S^{n−1}; Cl_{0,n})` is jointly continuous**, in the
coordinates of `Cl_{0,n}`: the `e_T`-coordinate of `(f, g)` is `⟪f e_T, g⟫`. -/
theorem continuous_cliffordSphereInnerL2 :
    Continuous fun p : CliffordSphereL2 n × CliffordSphereL2 n =>
      euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 p.1 p.2) := by
  refine continuous_pi fun T => ?_
  simp only [euclideanCliffordCoordinateEquiv_cliffordSphereInnerL2]
  exact ((sphereMulRightL2 (monomialUnitary T)).continuous.comp continuous_fst).inner
    continuous_snd

/-- A continuous coordinate map `G` agreeing with the trace `g_r = g(r ·)` on the sphere is the
coordinate map of `g_r`, which is therefore continuous. -/
theorem exists_continuous_eq_trace {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {r : ℝ}
    (G : C(unitSphere n, EuclideanCliffordCoordinates n))
    (hG : ∀ ω : unitSphere n, G ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) :
    ∃ hc : Continuous (sphereCoordinates fun ω : unitSphere n =>
        g (euclideanSpaceEquiv n (r • (ω : 𝔼)))),
      G = ⟨sphereCoordinates fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼))),
        hc⟩ := by
  have heq : (G : unitSphere n → EuclideanCliffordCoordinates n) =
      sphereCoordinates fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼))) :=
    funext fun ω => by
      rw [hG ω, sphereCoordinates_apply]
      rfl
  exact ⟨heq ▸ G.continuous, ContinuousMap.ext fun ω => congrFun heq ω⟩

/-- **The pairings of the traces converge to the pairing of the boundary values** [BDS82, 29.6.3
(1), (29.6), p. 230]: if the traces `g₁(r ·)`, `g₂(r ·)` converge in `L²(S^{n−1}; Cl_{0,n})` to
`f₁`, `f₂` as `r → 1⁻`, then `∫_{S^{n−1}} ḡ₁(rω) g₂(rω) dσ(ω) → (f₁, f₂) = ∫ f̄₁ f₂ dσ`, in the
coordinates of `Cl_{0,n}`. -/
theorem tendsto_sphereInner_of_tendsto {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (F₁ F₂ : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF₁ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₁ r ω = cliffordCoordinatesL2 g₁ (r • (ω : 𝔼)))
    (hF₂ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₂ r ω = cliffordCoordinatesL2 g₂ (r • (ω : 𝔼)))
    {f₁ f₂ : CliffordSphereL2 n}
    (h₁ : Tendsto (fun r => sphereContinuousL2 n (F₁ r)) (𝓝[<] 1) (𝓝 f₁))
    (h₂ : Tendsto (fun r => sphereContinuousL2 n (F₂ r)) (𝓝[<] 1) (𝓝 f₂)) :
    Tendsto (fun r : ℝ => euclideanCliffordCoordinateEquiv n
        (sphereInner (fun ω : unitSphere n => g₁ (euclideanSpaceEquiv n (r • (ω : 𝔼))))
          (fun ω : unitSphere n => g₂ (euclideanSpaceEquiv n (r • (ω : 𝔼))))))
      (𝓝[<] 1) (𝓝 (euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 f₁ f₂))) := by
  have hL := (continuous_cliffordSphereInnerL2.tendsto (f₁, f₂)).comp (h₁.prodMk_nhds h₂)
  refine hL.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  obtain ⟨hc₁, he₁⟩ := exists_continuous_eq_trace (F₁ r) (hF₁ r hr.1 hr.2)
  obtain ⟨hc₂, he₂⟩ := exists_continuous_eq_trace (F₂ r) (hF₂ r hr.1 hr.2)
  simp only [Function.comp_apply]
  rw [he₁, he₂, cliffordSphereInnerL2_sphereContinuousL2]

/-- **The real pairings of the traces converge to the inner product of the boundary values**
[BDS82, (29.6), p. 230]: `∫_{S^{n−1}} [ḡ₁(rω) g₂(rω)]₀ dσ(ω) → ⟪f₁, f₂⟫` as `r → 1⁻`, for traces
converging in `L²` to `f₁`, `f₂`. -/
theorem tendsto_sphereScalarInner_of_tendsto {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (F₁ F₂ : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF₁ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₁ r ω = cliffordCoordinatesL2 g₁ (r • (ω : 𝔼)))
    (hF₂ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₂ r ω = cliffordCoordinatesL2 g₂ (r • (ω : 𝔼)))
    {f₁ f₂ : CliffordSphereL2 n}
    (h₁ : Tendsto (fun r => sphereContinuousL2 n (F₁ r)) (𝓝[<] 1) (𝓝 f₁))
    (h₂ : Tendsto (fun r => sphereContinuousL2 n (F₂ r)) (𝓝[<] 1) (𝓝 f₂)) :
    Tendsto (fun r : ℝ =>
        sphereScalarInner (fun ω : unitSphere n => g₁ (euclideanSpaceEquiv n (r • (ω : 𝔼))))
          (fun ω : unitSphere n => g₂ (euclideanSpaceEquiv n (r • (ω : 𝔼)))))
      (𝓝[<] 1) (𝓝 (inner ℝ f₁ f₂)) := by
  refine (h₁.inner h₂).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  obtain ⟨hc₁, he₁⟩ := exists_continuous_eq_trace (F₁ r) (hF₁ r hr.1 hr.2)
  obtain ⟨hc₂, he₂⟩ := exists_continuous_eq_trace (F₂ r) (hF₂ r hr.1 hr.2)
  rw [he₁, he₂, inner_sphereContinuousL2]

/-- **The norms of the traces converge to the norm of the boundary value** [BDS82, 29.6.3 (1),
p. 230]: `∫_{S^{n−1}} |g(rω)|₀² dσ(ω) → ‖f‖²` as `r → 1⁻`, the source's `‖f‖²_{1,S} = ‖f‖²_S`. -/
theorem tendsto_sphereScalarInner_self_of_tendsto
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼)))
    {f : CliffordSphereL2 n} (hlim : Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 f)) :
    Tendsto (fun r : ℝ =>
        sphereScalarInner (fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼))))
          (fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼)))))
      (𝓝[<] 1) (𝓝 (‖f‖ ^ 2)) := by
  rw [← real_inner_self_eq_norm_sq]
  exact tendsto_sphereScalarInner_of_tendsto F F hF hF hlim hlim

/-- **The inner product of `ML²` is that of the boundary values** [BDS82, 29.6.1, p. 228; 29.6.3
(1), (29.6), p. 230], `n ≥ 2`: for `g₁`, `g₂` `C²` and monogenic on open sets containing `B(0, 1)`
whose sphere integrals `∫_{S^{n−1}} |gᵢ(rω)|₀² dσ(ω)` are bounded for `0 < r < 1`, the traces
converge in `L²(S^{n−1}; Cl_{0,n})` to some `f₁`, `f₂`, and
`lim_{r→1⁻} ∫_{S^{n−1}} ḡ₁(rω) g₂(rω) dσ(ω) = (f₁, f₂) = ∫ f̄₁ f₂ dσ`, in coordinates. -/
theorem exists_tendsto_sphereInner_of_bounded (hn : 2 ≤ n)
    {g₁ g₂ : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω₁ Ω₂ : Set (EuclideanPoint n)}
    (hΩ₁ : IsOpen Ω₁) (hg₁ : CliffordContDiffOn 2 g₁ Ω₁) (hD₁ : Set.EqOn (smoothDirac g₁) 0 Ω₁)
    (hB₁ : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω₁)
    (hΩ₂ : IsOpen Ω₂) (hg₂ : CliffordContDiffOn 2 g₂ Ω₂) (hD₂ : Set.EqOn (smoothDirac g₂) 0 Ω₂)
    (hB₂ : ball (0 : 𝔼) 1 ⊆ euclideanSpaceEquiv n ⁻¹' Ω₂)
    (F₁ F₂ : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n))
    (hF₁ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₁ r ω = cliffordCoordinatesL2 g₁ (r • (ω : 𝔼)))
    (hF₂ : ∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
      F₂ r ω = cliffordCoordinatesL2 g₂ (r • (ω : 𝔼)))
    (hC₁ : ∃ C, ∀ r : ℝ, 0 < r → r < 1 →
      sphereScalarInner (fun ω : unitSphere n => g₁ (euclideanSpaceEquiv n (r • (ω : 𝔼))))
        (fun ω : unitSphere n => g₁ (euclideanSpaceEquiv n (r • (ω : 𝔼)))) ≤ C)
    (hC₂ : ∃ C, ∀ r : ℝ, 0 < r → r < 1 →
      sphereScalarInner (fun ω : unitSphere n => g₂ (euclideanSpaceEquiv n (r • (ω : 𝔼))))
        (fun ω : unitSphere n => g₂ (euclideanSpaceEquiv n (r • (ω : 𝔼)))) ≤ C) :
    ∃ f₁ f₂ : CliffordSphereL2 n,
      Tendsto (fun r => sphereContinuousL2 n (F₁ r)) (𝓝[<] 1) (𝓝 f₁) ∧
      Tendsto (fun r => sphereContinuousL2 n (F₂ r)) (𝓝[<] 1) (𝓝 f₂) ∧
      Tendsto (fun r : ℝ => euclideanCliffordCoordinateEquiv n
          (sphereInner (fun ω : unitSphere n => g₁ (euclideanSpaceEquiv n (r • (ω : 𝔼))))
            (fun ω : unitSphere n => g₂ (euclideanSpaceEquiv n (r • (ω : 𝔼))))))
        (𝓝[<] 1) (𝓝 (euclideanCliffordCoordinateEquiv n (cliffordSphereInnerL2 f₁ f₂))) := by
  -- the bounds on the sphere integrals bound the `L²` norms of the traces
  have hbd : ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
      (F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n)),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = cliffordCoordinatesL2 g (r • (ω : 𝔼))) →
      (∃ C, ∀ r : ℝ, 0 < r → r < 1 →
        sphereScalarInner (fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼))))
          (fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼)))) ≤ C) →
      ∃ C, ∀ r, 0 < r → r < 1 → ‖sphereContinuousL2 n (F r)‖ ≤ C := by
    intro g F hF ⟨C, hC⟩
    refine ⟨Real.sqrt C, fun r hr0 hr1 => Real.le_sqrt_of_sq_le ?_⟩
    obtain ⟨hc, he⟩ := exists_continuous_eq_trace (F r) (hF r hr0 hr1)
    rw [he, norm_sq_sphereContinuousL2]
    exact hC r hr0 hr1
  obtain ⟨f₁, h₁⟩ := (exists_tendsto_sphereContinuousL2_iff_bounded hn hΩ₁ hg₁ hD₁ hB₁ F₁ hF₁).2
    (hbd F₁ hF₁ hC₁)
  obtain ⟨f₂, h₂⟩ := (exists_tendsto_sphereContinuousL2_iff_bounded hn hΩ₂ hg₂ hD₂ hB₂ F₂ hF₂).2
    (hbd F₂ hF₂ hC₂)
  exact ⟨f₁, f₂, h₁, h₂, tendsto_sphereInner_of_tendsto F₁ F₂ hF₁ hF₂ h₁ h₂⟩

/-! ## The ball pairing in polar coordinates -/

/-- **The pairing on the unit ball in polar coordinates** [BDS82, 29.7.1, pp. 231–232]: for `f`, `g`
with `f̄ g` integrable on `B(0, 1)`,
`∫_{B(0,1)} f̄(x) g(x) dx = ∫₀¹ r^{n−1} (∫_{S^{n−1}} f̄(rω) g(rω) dσ(ω)) dr`, in the coordinates of
`Cl_{0,n}`. -/
theorem setIntegral_euclideanBall_eq_integral_sphereInner (hn : 0 < n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfg : IntegrableOn (fun x => euclideanCliffordCoordinateEquiv n (cliffordConj (f x) * g x))
      (euclideanBall 0 1)) :
    ∫ x in euclideanBall 0 1, euclideanCliffordCoordinateEquiv n (cliffordConj (f x) * g x) =
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (n - 1) • euclideanCliffordCoordinateEquiv n
        (sphereInner (fun ω : unitSphere n => f (euclideanSpaceEquiv n (r • (ω : 𝔼))))
          (fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼))))) := by
  rw [setIntegral_euclideanBall_of_integrableOn hn hfg]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only [sphereInner, euclideanCliffordCoordinateEquiv_sphereIntegral, sphereCoordinates_apply,
    zero_add, map_smul]

/-- **The real pairing on the unit ball in polar coordinates** [BDS82, 29.7.1, pp. 231–232]: for
`f`, `g` with `[f̄ g]₀` integrable on `B(0, 1)`,
`∫_{B(0,1)} [f̄(x) g(x)]₀ dx = ∫₀¹ r^{n−1} (∫_{S^{n−1}} [f̄(rω) g(rω)]₀ dσ(ω)) dr`. -/
theorem setIntegral_euclideanBall_eq_integral_sphereScalarInner (hn : 0 < n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hfg : IntegrableOn (fun x => cliffordScalarCoord n (cliffordConj (f x) * g x))
      (euclideanBall 0 1)) :
    ∫ x in euclideanBall 0 1, cliffordScalarCoord n (cliffordConj (f x) * g x) =
      ∫ r in Set.Ioo (0 : ℝ) 1, r ^ (n - 1) *
        sphereScalarInner (fun ω : unitSphere n => f (euclideanSpaceEquiv n (r • (ω : 𝔼))))
          (fun ω : unitSphere n => g (euclideanSpaceEquiv n (r • (ω : 𝔼)))) := by
  rw [setIntegral_euclideanBall_of_integrableOn hn hfg]
  refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
  simp only [sphereScalarInner, smul_eq_mul, zero_add, map_smul]

end CliffordAnalysis
