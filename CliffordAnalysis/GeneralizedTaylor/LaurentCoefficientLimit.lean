/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.LaurentCoefficient

/-!
# The generalized Laurent coefficient as a weak limit, for general `f`

[DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276; (5.4)–(5.6), p. 275], the pairing argument
for a general function, read at the level of functionals and pairings. The source writes the
restrictions of `f ∈ L_{l,k}(ℝ^m ∖ K)` and of the test function `ϕ = T_k⁻¹(φ)` to `S_ρ × U` as
`f_ρ = f¹_ρ − ξ f²_ρ` and `ϕ_ρ = ϕ¹_ρ − ϕ²_ρ ξ`, uses `dσ = ρ^{p−1} ξ dΣ dy` on `S_ρ × U`, and
computes, with `V_n = B(0, 1/n) × U` and `ρ = 1/n`,

`⟨L_k(f), φ⟩ = ∫_{∂V_n} ϕ dσ f = ρ^{p−1} ∫_U ⟨ϕ¹_ρ, f²_ρ⟩ dy + ρ^{p−1} ∫_U ⟨ϕ²_ρ, f¹_ρ⟩ dy`;

from `ρ^{k+p−1} f^i_ρ → f^i_0` weakly, `ρ^{−k} ϕ¹_ρ → φ` and `ρ^{−k} ϕ²_ρ → 0` it concludes
`⟨L_k(f), φ⟩ = ⟨f²_0, φ⟩`, i.e. `L_k(f) = f²_0`.

* **The pointwise algebra** (p. 275): for `|ξ| = 1`, `ξ² = −1` gives
  `(a − bξ) ξ (c − ξd) = aξc + ad + bc − bξd`, the four pieces of `ϕ dσ f`, of which the
  source keeps `ad` and `bc` (`mul_unit_mul_eq_four_pieces`).
* **Weak limits along convergent test functions**: for continuous linear functionals `Λⱼ` on a
  Banach space converging pointwise to `T` and `ψⱼ → φ`, `Λⱼ ψⱼ → T φ`, by Banach–Steinhaus
  (`tendsto_apply_of_tendsto_pointwise`); this is the step "`ρ^{k+p−1} f^i_{1/n} → f^i_0|_U` and
  `ρ^{−k} ϕ¹_{1/n} → φ`, `ρ^{−k} ϕ²_{1/n} → 0`, whence" of the proof, which the source does not
  spell out.
* **Theorem 5.4.2, abstract form**: `Λ²ⱼ ψ¹ⱼ + Λ¹ⱼ ψ²ⱼ → T² φ` for `ψ¹ⱼ → φ`, `ψ²ⱼ → 0`
  (`tendsto_add_generalizedLaurent`), and a value `L` equal to these pairings for all large `j` is
  `T² φ` (`eq_of_eventually_eq_add_generalizedLaurent`).
* **Theorem 5.4.2, one-dimensional axis**: with `q = 1`, `U = (−R, R)`, the test functions
  continuous on `[−R, R]` with the sup norm and the pairing
  `⟨θ, g⟩ = ∫_{−R}^{R} θ(t) g(t) dt` (`generalizedLaurentPairing`, a continuous linear functional
  for `g` integrable), if `ρⱼ^{k+p−1} ⟨θ, f^iⱼ⟩ → T^i(θ)` for every `θ`, `i = 1, 2`, and
  `ρⱼ^{−k} ϕ¹ⱼ → φ`, `ρⱼ^{−k} ϕ²ⱼ → 0` uniformly, then
  `ρⱼ^{p−1} (⟨ϕ¹ⱼ, f²ⱼ⟩ + ⟨ϕ²ⱼ, f¹ⱼ⟩) → T²(φ)` (`tendsto_generalizedLaurentPairing`), and a value
  `⟨L_k(f), φ⟩` equal to these for all large `j` is `T²(φ)`
  (`eq_of_eventually_eq_generalizedLaurentPairing`). As the right-hand side is the same for every
  `U`, so is the left: the limit `f²_0` does not depend on `U`.

## Deviations

The source's test functions are analytic on a neighbourhood of `Ū`, `M_r^+(p, k; C)`-valued, and the
weak topology is that of the analytic functionals `A'(Ū, M_r^+(p, k; C))`; here the test functions
form a Banach space (abstractly any; concretely the continuous functions on `[−R, R]`,
Clifford-valued in the coordinates `euclideanCliffordCoordinateEquiv`, with values off `[−R, R]`
given by `Set.IccExtend`), the limits are taken along a sequence `ρⱼ > 0` (the source takes `ρ =
1/n`), pointwise in `ξ` before the integration over `S^{p−1}`. The identity `⟨L_k(f), φ⟩ = ∫_{∂V_n}
ϕ dσ f` for all large `n` (the Cauchy theorem), the decompositions `f_ρ = f¹_ρ − ξ f²_ρ`, `ϕ_ρ =
ϕ¹_ρ − ϕ²_ρ ξ` into spherical monogenics, the vanishing of the pieces `aξc` and `bξd` after
integration over the sphere and the limits `ρ^{−k} ϕ^i_ρ` of (5.5), (5.6) are hypotheses, not proved
here; for test functions `φ P̃ₖ` with `φ` a polynomial they are proved in
`GeneralizedTaylor/LaurentCoefficientTube.lean`, extended to continuous `φ` in
`GeneralizedTaylor/LaurentCoefficientContinuous.lean`. The generalized Taylor series of II.5.2 on a
ball about the origin is `GeneralizedTaylor/Series.lean`; the generalized Laurent series of II.5.3
(the projections `Π(k)` of functions on the sphere, the duality `M_{l,0}(ℝ^m ∖ K; C) ≃ M_r'(K; C)`
of Theorem 5.3.2 and the splittings (5.2), (5.3) and of Theorem 5.3.4) is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The four pieces of `ϕ dσ f` -/

section FourPieces

variable {n : ℕ}

/-- **The four pieces of `ϕ dσ f`** [DSS92, II.5.4, p. 275]: for `|ξ| = 1`,
`(a − bξ) ξ (c − ξd) = aξc + ad + bc − bξd`, from `ξ² = −1`; with `ϕ_ρ = a − bξ`,
`f_ρ = c − ξd` and `dσ = ρ^{p−1} ξ dΣ dy` the source keeps the pieces `ad` and `bc`. -/
theorem mul_unit_mul_eq_four_pieces {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1)
    (a b c d : EuclideanCliffordAlgebra n) :
    (a - b * CliffordAlgebra.ι (euclideanQuadraticForm n) ξ) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) ξ *
        (c - CliffordAlgebra.ι (euclideanQuadraticForm n) ξ * d) =
      a * CliffordAlgebra.ι (euclideanQuadraticForm n) ξ * c + a * d + b * c -
        b * CliffordAlgebra.ι (euclideanQuadraticForm n) ξ * d := by
  set e := CliffordAlgebra.ι (euclideanQuadraticForm n) ξ
  have he : e * e = -1 := by rw [ι_mul_ι_self, hξ, neg_smul, one_smul]
  have h : (a - b * e) * e * (c - e * d) =
      a * e * c - a * (e * e) * d - b * (e * e) * c + b * (e * e) * e * d := by noncomm_ring
  rw [h, he]
  noncomm_ring

end FourPieces

/-! ## Weak limits along convergent test functions -/

section Abstract

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Weak limits along convergent test functions** [DSS92, II.5.4, proof of Theorem 5.4.2,
p. 276]: for continuous linear functionals `Λⱼ` on a Banach space with `Λⱼ θ → T θ` for every
`θ`, and `ψⱼ → φ`, `Λⱼ ψⱼ → T φ`; the `Λⱼ` are uniformly bounded by Banach–Steinhaus. -/
theorem tendsto_apply_of_tendsto_pointwise {Λ : ℕ → V →L[ℝ] G} {T : V → G}
    (hΛ : ∀ θ, Tendsto (fun j => Λ j θ) atTop (𝓝 (T θ))) {ψ : ℕ → V} {θ₀ : V}
    (hψ : Tendsto ψ atTop (𝓝 θ₀)) :
    Tendsto (fun j => Λ j (ψ j)) atTop (𝓝 (T θ₀)) := by
  have hb : ∀ θ, ∃ C, ∀ j, ‖Λ j θ‖ ≤ C := fun θ =>
    (isBounded_iff_forall_norm_le.1
      (Metric.isBounded_range_of_tendsto _ (hΛ θ))).imp fun C hC j => hC _ ⟨j, rfl⟩
  obtain ⟨C, hC⟩ := banach_steinhaus hb
  have h0 : Tendsto (fun j => Λ j (ψ j - θ₀)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun j => (Λ j).le_of_opNorm_le (hC j) _)
      (by simpa using ((hψ.sub_const θ₀).norm.const_mul C))
  simpa using (hΛ θ₀).add h0

/-- **Theorem 5.4.2, abstract form** [DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276]: for
continuous linear functionals `Λ¹ⱼ`, `Λ²ⱼ` on a Banach space converging pointwise to `T¹`, `T²`
(the weak limits `f¹_0`, `f²_0`), `ψ¹ⱼ → φ` and `ψ²ⱼ → 0`, `Λ²ⱼ ψ¹ⱼ + Λ¹ⱼ ψ²ⱼ → T² φ`. -/
theorem tendsto_add_generalizedLaurent {Λ₁ Λ₂ : ℕ → V →L[ℝ] G} {T₁ T₂ : V → G}
    (h₁ : ∀ θ, Tendsto (fun j => Λ₁ j θ) atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ, Tendsto (fun j => Λ₂ j θ) atTop (𝓝 (T₂ θ))) {ψ₁ ψ₂ : ℕ → V} {θ₀ : V}
    (hψ₁ : Tendsto ψ₁ atTop (𝓝 θ₀)) (hψ₂ : Tendsto ψ₂ atTop (𝓝 0)) :
    Tendsto (fun j => Λ₂ j (ψ₁ j) + Λ₁ j (ψ₂ j)) atTop (𝓝 (T₂ θ₀)) := by
  have hT : T₁ 0 = 0 := tendsto_nhds_unique (h₁ 0) (by simp)
  simpa [hT] using (tendsto_apply_of_tendsto_pointwise h₂ hψ₁).add
    (tendsto_apply_of_tendsto_pointwise h₁ hψ₂)

/-- **The Laurent coefficient is the weak limit** [DSS92, II.5.4, Theorem 5.4.2, p. 276]: under
the hypotheses of `tendsto_add_generalizedLaurent`, a value `L` (the source's `⟨L_k(f), φ⟩`) equal
to `Λ²ⱼ ψ¹ⱼ + Λ¹ⱼ ψ²ⱼ` for all large `j` is `T² φ`. -/
theorem eq_of_eventually_eq_add_generalizedLaurent {Λ₁ Λ₂ : ℕ → V →L[ℝ] G} {T₁ T₂ : V → G}
    (h₁ : ∀ θ, Tendsto (fun j => Λ₁ j θ) atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ, Tendsto (fun j => Λ₂ j θ) atTop (𝓝 (T₂ θ))) {ψ₁ ψ₂ : ℕ → V} {θ₀ : V}
    (hψ₁ : Tendsto ψ₁ atTop (𝓝 θ₀)) (hψ₂ : Tendsto ψ₂ atTop (𝓝 0)) {L : G}
    (hL : ∀ᶠ j in atTop, Λ₂ j (ψ₁ j) + Λ₁ j (ψ₂ j) = L) :
    L = T₂ θ₀ :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' (hL.mono fun _ h => h.symm))
    (tendsto_add_generalizedLaurent h₁ h₂ hψ₁ hψ₂)

end Abstract

/-! ## The pairing on `(−R, R)` -/

section Pairing

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

private theorem norm_pairing_integrand_le {R : ℝ} (hR : -R ≤ R)
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) (t : ℝ)
    (v : EuclideanCliffordCoordinates n) :
    ‖cliffordMulCoord n (IccExtend hR θ t) v‖ ≤ ‖cliffordMulCoord n‖ * ‖θ‖ * ‖v‖ := by
  refine ((cliffordMulCoord n).le_opNorm₂ _ _).trans ?_
  gcongr
  rw [IccExtend_apply]
  exact θ.norm_coe_le_norm _

/-- The integrand `θ(t) g(t)` of the pairing on `(−R, R)`, in coordinates, is integrable for `g`
integrable; `θ` is continuous on `[−R, R]`, extended constantly outside. -/
theorem integrableOn_generalizedLaurentPairing {R : ℝ} (hR : -R ≤ R)
    {g : ℝ → EuclideanCliffordCoordinates n}
    (hg : IntegrableOn g (Ioo (-R) R)) (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    IntegrableOn (fun t => cliffordMulCoord n (IccExtend hR θ t) (g t)) (Ioo (-R) R) := by
  refine Integrable.mono' (hg.norm.const_mul (‖cliffordMulCoord n‖ * ‖θ‖)) ?_ ?_
  · exact (cliffordMulCoord n).aestronglyMeasurable_comp₂
      (θ.continuous.Icc_extend').aestronglyMeasurable hg.aestronglyMeasurable
  · exact Eventually.of_forall fun t => norm_pairing_integrand_le hR θ t (g t)

/-- **The pairing `⟨θ, g⟩ = ∫_{−R}^{R} θ(t) g(t) dt`** [DSS92, II.5.4, p. 274], `q = 1`,
`U = (−R, R)`, in coordinates: for `g` integrable on `(−R, R)` a continuous linear functional on
the continuous test functions on `[−R, R]` with the sup norm, of norm at most
`‖·‖ ∫_{−R}^{R} |g|`. -/
def generalizedLaurentPairing {R : ℝ} (hR : -R ≤ R) {g : ℝ → EuclideanCliffordCoordinates n}
    (hg : IntegrableOn g (Ioo (-R) R)) :
    C(Icc (-R) R, EuclideanCliffordCoordinates n) →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.mkContinuous
    { toFun := fun θ => ∫ t in Ioo (-R) R, cliffordMulCoord n (IccExtend hR θ t) (g t)
      map_add' := fun θ₁ θ₂ => by
        rw [← integral_add (integrableOn_generalizedLaurentPairing hR hg θ₁)
          (integrableOn_generalizedLaurentPairing hR hg θ₂)]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp [IccExtend_apply]
      map_smul' := fun c θ => by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp [IccExtend_apply] }
    (‖cliffordMulCoord n‖ * ∫ t in Ioo (-R) R, ‖g t‖) fun θ => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      calc ‖∫ t in Ioo (-R) R, cliffordMulCoord n (IccExtend hR θ t) (g t)‖
          ≤ ∫ t in Ioo (-R) R, ‖cliffordMulCoord n‖ * ‖θ‖ * ‖g t‖ := by
            exact norm_integral_le_of_norm_le (hg.norm.const_mul _)
              (Eventually.of_forall fun t => norm_pairing_integrand_le hR θ t (g t))
        _ = ‖cliffordMulCoord n‖ * (∫ t in Ioo (-R) R, ‖g t‖) * ‖θ‖ := by
            rw [integral_const_mul]; ring

/-- The pairing `⟨θ, g⟩`, unfolded. -/
theorem generalizedLaurentPairing_apply {R : ℝ} (hR : -R ≤ R)
    {g : ℝ → EuclideanCliffordCoordinates n}
    (hg : IntegrableOn g (Ioo (-R) R)) (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    generalizedLaurentPairing hR hg θ =
      ∫ t in Ioo (-R) R, cliffordMulCoord n (IccExtend hR θ t) (g t) := rfl

/-- The pairing in Clifford form: for `g = 𝔈 ∘ f`, the integrand is `𝔈(θ(t) f(t))`. -/
theorem generalizedLaurentPairing_eq_integral_mul {R : ℝ} (hR : -R ≤ R)
    {f : ℝ → EuclideanCliffordAlgebra n} (hf : IntegrableOn (fun t => 𝔈 (f t)) (Ioo (-R) R))
    (θ : C(Icc (-R) R, EuclideanCliffordCoordinates n)) :
    generalizedLaurentPairing hR hf θ = ∫ t in Ioo (-R) R,
        𝔈 ((𝔈).symm (IccExtend hR θ t) * f t) := by
  simp [generalizedLaurentPairing_apply, cliffordMulCoord_apply_coords]

/-- **Theorem 5.4.2 for general `f`** [DSS92, II.5.4, Theorem 5.4.2 and its proof, p. 276],
`q = 1`, `U = (−R, R)`, in coordinates: if `ρⱼ > 0`, `ρⱼ^{k+p−1} ⟨θ, f^iⱼ⟩ → T^i(θ)` for every
continuous test function `θ` on `[−R, R]`, `i = 1, 2` (the weak limits `f^i_0`), and
`ρⱼ^{−k} ϕ¹ⱼ → φ`, `ρⱼ^{−k} ϕ²ⱼ → 0` uniformly on `[−R, R]`, then
`ρⱼ^{p−1} (⟨ϕ¹ⱼ, f²ⱼ⟩ + ⟨ϕ²ⱼ, f¹ⱼ⟩) → T²(φ)`. -/
theorem tendsto_generalizedLaurentPairing {R : ℝ} (hR : -R ≤ R) {k p : ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ j, 0 < ρ j) {f₁ f₂ : ℕ → ℝ → EuclideanCliffordCoordinates n}
    (hf₁ : ∀ j, IntegrableOn (f₁ j) (Ioo (-R) R)) (hf₂ : ∀ j, IntegrableOn (f₂ j) (Ioo (-R) R))
    {T₁ T₂ : C(Icc (-R) R, EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    (h₁ : ∀ θ, Tendsto (fun j => ρ j ^ ((k : ℝ) + p - 1) • generalizedLaurentPairing hR (hf₁ j) θ)
      atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ, Tendsto (fun j => ρ j ^ ((k : ℝ) + p - 1) • generalizedLaurentPairing hR (hf₂ j) θ)
      atTop (𝓝 (T₂ θ)))
    {ψ₁ ψ₂ : ℕ → C(Icc (-R) R, EuclideanCliffordCoordinates n)}
    {θ₀ : C(Icc (-R) R, EuclideanCliffordCoordinates n)}
    (hψ₁ : Tendsto (fun j => (ρ j ^ k)⁻¹ • ψ₁ j) atTop (𝓝 θ₀))
    (hψ₂ : Tendsto (fun j => (ρ j ^ k)⁻¹ • ψ₂ j) atTop (𝓝 0)) :
    Tendsto (fun j => ρ j ^ ((p : ℝ) - 1) •
        (generalizedLaurentPairing hR (hf₂ j) (ψ₁ j) + generalizedLaurentPairing hR (hf₁ j) (ψ₂ j)))
      atTop (𝓝 (T₂ θ₀)) := by
  have h := tendsto_add_generalizedLaurent (Λ₁ := fun j => ρ j ^ ((k : ℝ) + p - 1) •
      generalizedLaurentPairing hR (hf₁ j)) (Λ₂ := fun j => ρ j ^ ((k : ℝ) + p - 1) •
      generalizedLaurentPairing hR (hf₂ j)) h₁ h₂ hψ₁ hψ₂
  refine h.congr fun j => ?_
  have hk : ρ j ^ ((k : ℝ) + p - 1) = ρ j ^ k * ρ j ^ ((p : ℝ) - 1) := by
    rw [add_sub_assoc, Real.rpow_add (hρ j), Real.rpow_natCast]
  have hk0 : ρ j ^ k ≠ 0 := pow_ne_zero _ (hρ j).ne'
  simp only [smul_apply, map_smul, smul_smul, hk, smul_add]
  rw [inv_mul_cancel_left₀ hk0]

/-- **The Laurent coefficient is the weak limit `f²_0`** [DSS92, II.5.4, Theorem 5.4.2,
p. 276], `q = 1`, `U = (−R, R)`: under the hypotheses of `tendsto_generalizedLaurentPairing`, a
value `L` (the source's `⟨L_k(f), φ⟩ = ∫_{∂V_n} ϕ dσ f`) equal to
`ρⱼ^{p−1} (⟨ϕ¹ⱼ, f²ⱼ⟩ + ⟨ϕ²ⱼ, f¹ⱼ⟩)` for all large `j` is `T²(φ)`. -/
theorem eq_of_eventually_eq_generalizedLaurentPairing {R : ℝ} (hR : -R ≤ R) {k p : ℕ} {ρ : ℕ → ℝ}
    (hρ : ∀ j, 0 < ρ j) {f₁ f₂ : ℕ → ℝ → EuclideanCliffordCoordinates n}
    (hf₁ : ∀ j, IntegrableOn (f₁ j) (Ioo (-R) R)) (hf₂ : ∀ j, IntegrableOn (f₂ j) (Ioo (-R) R))
    {T₁ T₂ : C(Icc (-R) R, EuclideanCliffordCoordinates n) → EuclideanCliffordCoordinates n}
    (h₁ : ∀ θ, Tendsto (fun j => ρ j ^ ((k : ℝ) + p - 1) • generalizedLaurentPairing hR (hf₁ j) θ)
      atTop (𝓝 (T₁ θ)))
    (h₂ : ∀ θ, Tendsto (fun j => ρ j ^ ((k : ℝ) + p - 1) • generalizedLaurentPairing hR (hf₂ j) θ)
      atTop (𝓝 (T₂ θ)))
    {ψ₁ ψ₂ : ℕ → C(Icc (-R) R, EuclideanCliffordCoordinates n)}
    {θ₀ : C(Icc (-R) R, EuclideanCliffordCoordinates n)}
    (hψ₁ : Tendsto (fun j => (ρ j ^ k)⁻¹ • ψ₁ j) atTop (𝓝 θ₀))
    (hψ₂ : Tendsto (fun j => (ρ j ^ k)⁻¹ • ψ₂ j) atTop (𝓝 0))
    {L : EuclideanCliffordCoordinates n}
    (hL : ∀ᶠ j in atTop, ρ j ^ ((p : ℝ) - 1) •
        (generalizedLaurentPairing hR (hf₂ j) (ψ₁ j) +
            generalizedLaurentPairing hR (hf₁ j) (ψ₂ j)) = L) :
    L = T₂ θ₀ :=
  tendsto_nhds_unique (tendsto_const_nhds.congr' (hL.mono fun _ h => h.symm))
    (tendsto_generalizedLaurentPairing hR hρ hf₁ hf₂ h₁ h₂ hψ₁ hψ₂)

end Pairing

end CliffordAnalysis
