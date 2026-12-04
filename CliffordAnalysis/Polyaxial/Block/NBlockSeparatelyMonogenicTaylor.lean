/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.SeparatelyMonogenicTaylor
public import CliffordAnalysis.Harmonic.Polyaxial.PolySeparatelyMonogenicCauchy

/-!
# The Taylor series of a separately monogenic function on a product of `N` balls

**Theorem 3.3.2** of [DSS92, II.3.3, p. 246] for `ℝ^m = ℝ^{a₀+1} × ⋯ × ℝ^{a_{N−1}+1}`: a
function `f` separately monogenic near `B̄(0, R₀) × ⋯ × B̄(0, R_{N−1})` is `f = ∑_{(k)} P_{(k)} f`
on the open product, with `P_{(k)} f` the iterated flux of the homogeneous Taylor terms of the
Cauchy kernels, and the series is dominated by a product of geometric series. The source
obtains it from Cauchy's formula on product domains (Theorem 3.2.2,
`Harmonic/Polyaxial/PolySeparatelyMonogenicCauchy.lean`) by expanding each kernel; two blocks are
`Polyaxial/SeparatelyMonogenicTaylor.lean`, whose one-block estimates this file iterates.

* `sphereProdPoint c R u` — the point `(cⱼ + Rⱼ ωⱼ)ⱼ` of the product of the spheres.
* `polySepTaylorTerm ρ R f k x` — **the terms**
  `P_{(k)} f(x) = ∫_{|y₀|=R₀} κ_{k₀}(x₀, y₀) dσ₀ ⋯ ∫_{|y_{N−1}|=R_{N−1}} κ_{k_{N−1}}(x_{N−1},
  y_{N−1}) dσ_{N−1} f(y)`, `κₖ` the `k`-th homogeneous term of the Cauchy kernel
  (`taylorKernel`), as an `iteratedActFlux`; `P_{(k)} f(t x) = (∏ⱼ tⱼ^{kⱼ}) P_{(k)} f(x)`
  (`polySepTaylorTerm_smul`).
* `exists_norm_polySepTaylorTerm_le` — **the geometric bound**: for `0 ≤ sⱼ < Rⱼ` there are `K`
  and `rⱼ ∈ [0, 1)` with `|P_{(k)} f(x)| ≤ K ∏ⱼ rⱼ^{kⱼ} H` for `|xⱼ| ≤ sⱼ` and every `f` bounded
  by `H` on the product of the spheres; `∑_{(k)} ∏ⱼ rⱼ^{kⱼ}` converges
  (`summable_prod_pow`).
* `continuous_polySepTaylorTerm_param` — `P_{(k)}` of a family continuous on the product of the
  spheres is continuous in the parameter.
* `hasSum_polySepTaylorTerm` — **the theorem**: for `f` separately monogenic on an open
  `Ω ⊇ ∏ⱼ B̄(0, Rⱼ)` and continuous on the closed product, blocks of dimension at least `2`,
  `f(x) = ∑_{(k)} P_{(k)} f(x)` for `x` in the open product, the sum over `(k) ∈ ℕ^N`; by
  induction on `N`: the one-block Cauchy formula in `x₀`, the induction hypothesis for
  `x' ↦ f(y₀, x')` under the outer integral by dominated convergence, the outer kernel expanded
  (`hasSum_actFlux_taylorKernel`), and the double series from the geometric bound;
  `tendstoUniformlyOn_polySepTaylorTerm` — the partial sums converge to `f` uniformly on every
  `∏ⱼ B̄(0, sⱼ)`, `sⱼ < Rⱼ` (the Weierstrass test with the geometric bound).

## Deviations from the source

Blocks of dimension at least `2`, which the expansion of the Cauchy kernel needs (in a block of
dimension `1` a separately monogenic function is constant in that block). `f` is assumed
continuous on the closed product and `C¹` in each block, which the source obtains from Siciak's
theorem. The source's uniform convergence on compact subsets is stated on the products
`∏ⱼ B̄(0, sⱼ)`, `sⱼ < Rⱼ`, which exhaust the open product. The terms are those built on the
spheres `|yⱼ| = Rⱼ`; that they are inner separately spherical monogenic polynomials, their
coefficients in the Fueter bases and the uniqueness are
`Polyaxial/Block/NBlockSeparatelyMonogenicTaylorCoefficients.lean` and
`Polyaxial/Block/NBlockSeparatelyMonogenicTaylorDerivatives.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

open ClassicalAnalysis

namespace CliffordAnalysis

section Summable

/-- `∑_{(k) ∈ ℕ^N} ∏ⱼ rⱼ^{kⱼ}` converges for `rⱼ ∈ [0, 1)`. -/
theorem summable_prod_pow : ∀ {N : ℕ} {r : Fin N → ℝ}, (∀ j, 0 ≤ r j) → (∀ j, r j < 1) →
    Summable fun k : Fin N → ℕ => ∏ j, r j ^ k j
  | 0, _, _, _ => by
    have : Finite (Fin 0 → ℕ) := Finite.of_subsingleton
    exact Summable.of_finite
  | N + 1, r, h0, h1 => by
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => ℕ).summable_iff]
    have h := (summable_geometric_of_lt_one (h0 0) (h1 0)).mul_of_nonneg
      (summable_prod_pow (r := fun j : Fin N => r j.succ) (fun j => h0 _) fun j => h1 _)
      (fun k => pow_nonneg (h0 0) k) fun k => Finset.prod_nonneg fun j _ => pow_nonneg (h0 _) _
    refine h.congr fun p => ?_
    simp [Fin.consEquiv, Fin.prod_univ_succ]

end Summable

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The point `(cⱼ + Rⱼ ωⱼ)ⱼ` of the product of the spheres `|yⱼ − cⱼ| = Rⱼ`. -/
def sphereProdPoint {N : ℕ} {a : Fin N → ℕ} (c : ∀ j, EuclideanPoint (a j + 1)) (R : Fin N → ℝ)
    (u : ∀ j, unitSphere (a j + 1)) : ∀ j, EuclideanPoint (a j + 1) :=
  fun j => c j + R j • euclideanSpaceEquiv (a j + 1) (u j)

/-- The point `(cⱼ + Rⱼ ωⱼ)ⱼ` with the first sphere split off. -/
theorem sphereProdPoint_cons {N : ℕ} {a : Fin (N + 1) → ℕ} (c : ∀ j, EuclideanPoint (a j + 1))
    (R : Fin (N + 1) → ℝ) (u₀ : unitSphere (a 0 + 1))
    (u' : ∀ j : Fin N, unitSphere (a j.succ + 1)) :
    sphereProdPoint c R (Fin.cons u₀ u' : ∀ j, unitSphere (a j + 1)) =
      Fin.cons (c 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀)
        (sphereProdPoint (fun j => c j.succ) (fun j => R j.succ) u') := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [sphereProdPoint]
  · simp [sphereProdPoint]

/-- `sphereProdPoint_cons` at the centre `0`. -/
theorem sphereProdPoint_zero_cons {N : ℕ} {a : Fin (N + 1) → ℕ} (R : Fin (N + 1) → ℝ)
    (u₀ : unitSphere (a 0 + 1)) (u' : ∀ j : Fin N, unitSphere (a j.succ + 1)) :
    sphereProdPoint 0 R (Fin.cons u₀ u' : ∀ j, unitSphere (a j + 1)) =
      Fin.cons (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀)
        (sphereProdPoint 0 (fun j => R j.succ) u') := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [sphereProdPoint]
  · simp [sphereProdPoint]

theorem sphereProdPoint_mem {N : ℕ} {a : Fin N → ℕ} (c : ∀ j, EuclideanPoint (a j + 1))
    {R : Fin N → ℝ} (hR : ∀ j, 0 ≤ R j) (u : ∀ j, unitSphere (a j + 1)) :
    sphereProdPoint c R u ∈ Set.pi univ fun j => euclideanClosedBall (c j) (R j) :=
  fun j _ => sphere_point_mem_euclideanClosedBall (c j) (hR j) (u j)

theorem continuous_sphereProdPoint {N : ℕ} {a : Fin N → ℕ} (c : ∀ j, EuclideanPoint (a j + 1))
    (R : Fin N → ℝ) : Continuous (sphereProdPoint (a := a) c R) :=
  continuous_pi fun j => continuous_const.add
    ((((euclideanSpaceEquiv (a j + 1)).continuous.comp continuous_subtype_val).comp
      (continuous_apply j)).const_smul (R j))

/-- **The terms of the Taylor series** of `f` on the product of the balls `|xⱼ| < Rⱼ`
[DSS92, II.3.3, Theorem 3.3.2, p. 246]:
`P_{(k)} f(x) = ∫_{|y₀|=R₀} κ_{k₀}(x₀, y₀) dσ₀ ⋯ ∫_{|y_{N−1}|=R_{N−1}} κ_{k_{N−1}}(x_{N−1},
y_{N−1}) dσ_{N−1} f(y)`, the Cauchy kernels of Theorem 3.2.2 replaced by their homogeneous Taylor
terms. -/
def polySepTaylorTerm {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (R : Fin N → ℝ)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)) :
    W :=
  iteratedActFlux ρ 0 R (fun j y => taylorKernel (a j + 1) (k j) (x j) y) f

theorem polySepTaylorTerm_zero {a : Fin 0 → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (R : Fin 0 → ℝ)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (k : Fin 0 → ℕ)
    (x y : ∀ j, EuclideanPoint (a j + 1)) : polySepTaylorTerm ρ R f k x = f y :=
  iteratedActFlux_zero ρ 0 R _ f y

theorem polySepTaylorTerm_succ {N : ℕ} {a : Fin (N + 1) → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (R : Fin (N + 1) → ℝ)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (k : Fin (N + 1) → ℕ)
    (x : ∀ j, EuclideanPoint (a j + 1)) :
    polySepTaylorTerm ρ R f k x = actFlux (ρ 0) 0 (R 0)
      (fun y => taylorKernel (a 0 + 1) (k 0) (x 0) y) fun y₀ =>
        polySepTaylorTerm (fun j => ρ j.succ) (fun j => R j.succ)
          (fun x' => f (Fin.cons y₀ x')) (fun j => k j.succ) (fun j => x j.succ) :=
  rfl

/-- **`P_{(k)} f` is homogeneous of degree `(k)`**:
`P_{(k)} f(t₀ x₀, …, t_{N−1} x_{N−1}) = (∏ⱼ tⱼ^{kⱼ}) P_{(k)} f(x)`. -/
theorem polySepTaylorTerm_smul : ∀ {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) (R : Fin N → ℝ)
    (f : (∀ j, EuclideanPoint (a j + 1)) → W) (k : Fin N → ℕ) (t : Fin N → ℝ)
    (x : ∀ j, EuclideanPoint (a j + 1)),
    polySepTaylorTerm ρ R f k (fun j => t j • x j) = (∏ j, t j ^ k j) • polySepTaylorTerm ρ R f k x
  | 0, _, ρ, R, f, k, t, x => by
    rw [polySepTaylorTerm_zero ρ R f k _ x, polySepTaylorTerm_zero ρ R f k x x]
    simp
  | N + 1, a, ρ, R, f, k, t, x => by
    rw [polySepTaylorTerm_succ, polySepTaylorTerm_succ]
    simp only [polySepTaylorTerm_smul (fun j => ρ j.succ) (fun j => R j.succ) _
      (fun j => k j.succ) (fun j => t j.succ) (fun j => x j.succ), taylorKernel_smul,
      actFlux_smul_kernel, actFlux_smul_fun, smul_smul, Fin.prod_univ_succ]
    rw [mul_comm]

variable [FiniteDimensional ℝ W]

/-- **The geometric bound** [DSS92, II.3.3, Theorem 3.3.2]: for `0 ≤ sⱼ < Rⱼ` there are `K ≥ 0`
and `rⱼ ∈ [0, 1)` with `|P_{(k)} f(x)| ≤ K ∏ⱼ rⱼ^{kⱼ} H` for `|xⱼ| ≤ sⱼ`, for every `f` bounded
by `H ≥ 0` on the product of the spheres `|yⱼ| = Rⱼ`, blocks of dimension at least `2`. -/
theorem exists_norm_polySepTaylorTerm_le : ∀ {N : ℕ} {a : Fin N → ℕ}, (∀ j, 2 ≤ a j + 1) →
    ∀ (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) {R s : Fin N → ℝ},
      (∀ j, 0 ≤ s j) → (∀ j, s j < R j) →
      ∃ K : ℝ, ∃ r : Fin N → ℝ, 0 ≤ K ∧ (∀ j, 0 ≤ r j) ∧ (∀ j, r j < 1) ∧
        ∀ (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1))
          (f : (∀ j, EuclideanPoint (a j + 1)) → W) (H : ℝ), 0 ≤ H →
          (∀ j, euclideanNorm (x j) ≤ s j) → (∀ u, ‖f (sphereProdPoint 0 R u)‖ ≤ H) →
          ‖polySepTaylorTerm ρ R f k x‖ ≤ K * (∏ j, r j ^ k j) * H
  | 0, _, _, ρ, R, s, _, _ => by
    refine ⟨1, fun j => Fin.elim0 j, zero_le_one, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
      fun k x f H _ _ hf => ?_⟩
    rw [polySepTaylorTerm_zero ρ R f k x (sphereProdPoint 0 R fun j => Fin.elim0 j)]
    simpa using hf _
  | N + 1, a, ha, ρ, R, s, hs, hsR => by
    obtain ⟨K', r', hK', hr'0, hr'1, hb'⟩ := exists_norm_polySepTaylorTerm_le (fun j => ha j.succ)
      (fun j => ρ j.succ) (R := fun j => R j.succ) (s := fun j => s j.succ) (fun j => hs _)
      fun j => hsR _
    have hR₀ : 0 < R 0 := (hs 0).trans_lt (hsR 0)
    obtain ⟨hθ0, hθ1, hr0, hr1⟩ := taylorRatio_lt_one (hs 0) (hsR 0)
    obtain ⟨K₀, hK₀, hb₀⟩ := exists_norm_actFlux_taylorKernel_le (ha 0) (ρ 0) hR₀ hθ0 hθ1
    refine ⟨K₀ * K', Fin.cons (s 0 / ((1 + s 0 / R 0) / 2 * R 0)) r', by positivity,
      fun j => Fin.cases hr0 (fun i => hr'0 i) j, fun j => Fin.cases hr1 (fun i => hr'1 i) j,
      fun k x f H hH hx hf => ?_⟩
    rw [polySepTaylorTerm_succ]
    have hinner : ∀ u₀ : unitSphere (a 0 + 1),
        ‖polySepTaylorTerm (fun j => ρ j.succ) (fun j => R j.succ)
          (fun x' => f (Fin.cons (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u₀) x'))
          (fun j => k j.succ) (fun j => x j.succ)‖ ≤
          K' * (∏ j : Fin N, r' j ^ k j.succ) * H := fun u₀ =>
      hb' _ _ _ H hH (fun j => hx j.succ) fun u' => by
        rw [← sphereProdPoint_zero_cons]; exact hf _
    refine (hb₀ (k 0) (x 0) _ _ hinner).trans ?_
    have hq : (euclideanNorm (x 0) / ((1 + s 0 / R 0) / 2 * R 0)) ^ k 0 ≤
        (s 0 / ((1 + s 0 / R 0) / 2 * R 0)) ^ k 0 := by
      have := euclideanNorm_nonneg (x 0)
      gcongr
      exact hx 0
    have hP : 0 ≤ ∏ j : Fin N, r' j ^ k j.succ :=
      Finset.prod_nonneg fun j _ => pow_nonneg (hr'0 j) _
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    calc K₀ * (euclideanNorm (x 0) / ((1 + s 0 / R 0) / 2 * R 0)) ^ k 0 *
          (K' * (∏ j : Fin N, r' j ^ k j.succ) * H)
        ≤ K₀ * (s 0 / ((1 + s 0 / R 0) / 2 * R 0)) ^ k 0 *
          (K' * (∏ j : Fin N, r' j ^ k j.succ) * H) := by gcongr
      _ = _ := by ring

/-- **`P_{(k)}` of a continuous family is continuous in the parameter**: if
`(p, ω) ↦ F_p(R ω)` is continuous on `X × ∏ⱼ S^{a_j}`, then `p ↦ P_{(k)} F_p(x)` is continuous. -/
theorem continuous_polySepTaylorTerm_param {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [LocallyCompactSpace X] : ∀ {N : ℕ} {a : Fin N → ℕ}
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) {R : Fin N → ℝ},
    (∀ j, 0 < R j) → ∀ (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1))
      {F : X → (∀ j, EuclideanPoint (a j + 1)) → W},
      Continuous (fun q : X × (∀ j, unitSphere (a j + 1)) => F q.1 (sphereProdPoint 0 R q.2)) →
      Continuous fun p => polySepTaylorTerm ρ R (F p) k x
  | 0, a, ρ, R, _, k, x, F, hF => by
    obtain ⟨u, -⟩ : ∃ u : ∀ j, unitSphere (a j + 1), True := ⟨fun j => Fin.elim0 j, trivial⟩
    have h : (fun p => polySepTaylorTerm ρ R (F p) k x) =
        fun p => F (p, u).1 (sphereProdPoint 0 R (p, u).2) :=
      funext fun p => polySepTaylorTerm_zero ρ R (F p) k x _
    rw [h]
    exact hF.comp (continuous_id.prodMk continuous_const)
  | N + 1, a, ρ, R, hR, k, x, F, hF => by
    have hΦ : Continuous fun q : X × unitSphere (a 0 + 1) =>
        polySepTaylorTerm (fun j => ρ j.succ) (fun j => R j.succ)
          (fun x' => F q.1 (Fin.cons (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) q.2) x'))
          (fun j => k j.succ) (fun j => x j.succ) := by
      refine continuous_polySepTaylorTerm_param (X := X × unitSphere (a 0 + 1))
        (fun j => ρ j.succ) (fun j => hR j.succ) (fun j => k j.succ) (fun j => x j.succ) ?_
      have h := hF.comp ((continuous_fst.comp continuous_fst).prodMk
        ((continuous_snd.comp continuous_fst).finCons continuous_snd))
      refine h.congr fun q => ?_
      simp only [Function.comp_apply, sphereProdPoint_zero_cons]
    have hK := continuous_taylorFlux_kernel (ρ 0) (k 0) (hR 0) (x 0)
    have hG := (hK.comp continuous_snd).clm_apply hΦ
    have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure (a 0 + 1))
      (f := fun p u => (R 0 ^ a 0 • actCoordCLM (ρ 0) (cliffordMulCoord (a 0 + 1)
        (euclideanCliffordCoordinateEquiv (a 0 + 1) (taylorKernel (a 0 + 1) (k 0) (x 0)
          (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u)))
        (cliffordVectorCoord (a 0 + 1) (euclideanSpaceEquiv (a 0 + 1) u))))
        (polySepTaylorTerm (fun j => ρ j.succ) (fun j => R j.succ)
          (fun x' => F p (Fin.cons (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u) x'))
          (fun j => k j.succ) (fun j => x j.succ))) hG isCompact_univ
    simp only [Measure.restrict_univ] at h
    refine h.congr fun p => ?_
    rw [polySepTaylorTerm_succ]
    unfold actFlux
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [smul_apply, act_mul_ι_eq]

/-- **The Taylor series of a separately monogenic function on a product of `N` balls**
[DSS92, II.3.3, Theorem 3.3.2, p. 246], blocks of dimension at least `2`: for `f` separately
monogenic on an open `Ω ⊇ ∏ⱼ B̄(0, Rⱼ)` and continuous on the closed product,
`f(x) = ∑_{(k) ∈ ℕ^N} P_{(k)} f(x)` for `x` in the open product. -/
theorem hasSum_polySepTaylorTerm : ∀ {N : ℕ} {a : Fin N → ℕ}, (∀ j, 2 ≤ a j + 1) →
    ∀ (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) {R : Fin N → ℝ}
      {x : ∀ j, EuclideanPoint (a j + 1)}, (∀ j, x j ∈ euclideanBall 0 (R j)) →
      ∀ {f : (∀ j, EuclideanPoint (a j + 1)) → W} {Ω : Set (∀ j, EuclideanPoint (a j + 1))},
      IsOpen Ω → Set.pi univ (fun j => euclideanClosedBall 0 (R j)) ⊆ Ω →
      IsPolySeparatelyMonogenicOn ρ f Ω →
      ContinuousOn f (Set.pi univ fun j => euclideanClosedBall 0 (R j)) →
      HasSum (fun k => polySepTaylorTerm ρ R f k x) (f x)
  | 0, _, _, ρ, R, x, _, f, Ω, _, _, _, _ => by
    have h : (fun k => polySepTaylorTerm ρ R f k x) = fun _ => f x :=
      funext fun k => polySepTaylorTerm_zero ρ R f k x x
    rw [h]
    have : Unique (Fin 0 → ℕ) := Pi.uniqueOfIsEmpty _
    simp
  | N + 1, a, ha, ρ, R, x, hx, f, Ω, hΩ, hsub, hf, hc => by
    have hx' : ∀ j, euclideanNorm (x j) < R j := fun j => by simpa [euclideanBall] using hx j
    have hR : ∀ j, 0 < R j := fun j => (euclideanNorm_nonneg _).trans_lt (hx' j)
    -- points of the closed product
    have hcons : ∀ (y₀ : EuclideanPoint (a 0 + 1))
        (x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1)),
        y₀ ∈ euclideanClosedBall 0 (R 0) →
        x' ∈ Set.pi univ (fun j : Fin N => euclideanClosedBall 0 (R j.succ)) →
        (Fin.cons y₀ x' : ∀ j, EuclideanPoint (a j + 1)) ∈
          Set.pi univ (fun j => euclideanClosedBall 0 (R j)) := fun y₀ x' hy₀ hx' j _ => by
      refine Fin.cases ?_ (fun i => ?_) j
      · simpa only [Fin.cons_zero] using hy₀
      · simpa only [Fin.cons_succ] using hx' i trivial
    have hxt : (fun j : Fin N => x j.succ) ∈
        Set.pi univ (fun j : Fin N => euclideanClosedBall 0 (R j.succ)) := fun j _ =>
      euclideanBall_subset_euclideanClosedBall _ _ (hx j.succ)
    obtain ⟨pt, hpt⟩ : ∃ pt : unitSphere (a 0 + 1) → EuclideanPoint (a 0 + 1),
        pt = fun u : unitSphere (a 0 + 1) => 0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u :=
      ⟨_, rfl⟩
    have hptm : ∀ u, pt u ∈ euclideanClosedBall 0 (R 0) := fun u => by
      rw [hpt]; exact sphere_point_mem_euclideanClosedBall 0 (hR 0).le u
    have hptc : Continuous pt := by
      rw [hpt]
      fun_prop
    -- `f` on the product of the spheres
    have hFc : Continuous fun u => f (sphereProdPoint 0 R u) :=
      hc.comp_continuous (continuous_sphereProdPoint 0 R)
        (sphereProdPoint_mem 0 fun j => (hR j).le)
    obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
    -- the inner terms and their bound
    obtain ⟨K', r', hK', hr'0, hr'1, hb'⟩ := exists_norm_polySepTaylorTerm_le
      (fun j => ha j.succ) (fun j => ρ j.succ) (R := fun j => R j.succ)
      (s := fun j => euclideanNorm (x j.succ)) (fun j => euclideanNorm_nonneg _)
      fun j => hx' j.succ
    obtain ⟨g, hgdef⟩ : ∃ g : (Fin N → ℕ) → EuclideanPoint (a 0 + 1) → W, g = fun k' y₀ =>
        polySepTaylorTerm (fun j => ρ j.succ) (fun j => R j.succ)
          (fun x' => f (Fin.cons y₀ x')) k' (fun j => x j.succ) := ⟨_, rfl⟩
    obtain ⟨G, hGdef⟩ : ∃ G : EuclideanPoint (a 0 + 1) → W,
        G = fun y₀ => f (Fin.cons y₀ fun j => x j.succ) := ⟨_, rfl⟩
    have hg : ∀ k' u, ‖g k' (pt u)‖ ≤ K' * (∏ j, r' j ^ k' j) * max S 0 := fun k' u => by
      rw [hgdef]
      refine hb' _ _ _ _ (le_max_right _ _) (fun j => le_rfl) fun u' => ?_
      rw [hpt, ← sphereProdPoint_zero_cons]
      exact (hS _ trivial).trans (le_max_left _ _)
    have hgc : ∀ k', Continuous fun u => g k' (pt u) := fun k' => by
      rw [hgdef]
      refine continuous_polySepTaylorTerm_param (X := unitSphere (a 0 + 1))
        (F := fun u x' => f (Fin.cons (pt u) x')) (fun j => ρ j.succ) (fun j => hR j.succ) k'
        (fun j => x j.succ) ?_
      have h := hFc.comp (continuous_fst.finCons continuous_snd)
      refine h.congr fun q => ?_
      simp only [Function.comp_apply, sphereProdPoint_zero_cons, hpt]
    -- the inner series at every point of the first sphere
    have hinner : ∀ u, HasSum (fun k' => g k' (pt u)) (G (pt u)) := fun u => by
      rw [hgdef, hGdef]
      have hpre : IsOpen {x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1) |
          (Fin.cons (pt u) x' : ∀ j, EuclideanPoint (a j + 1)) ∈ Ω} :=
        hΩ.preimage (by fun_prop)
      exact hasSum_polySepTaylorTerm (fun j => ha j.succ) (fun j => ρ j.succ)
        (fun j => hx j.succ) hpre (fun x' hx' => hsub (hcons _ x' (hptm u) hx'))
        (hf.cons (pt u))
        (hc.comp (by fun_prop : Continuous fun x' : ∀ j : Fin N, EuclideanPoint (a j.succ + 1) =>
          (Fin.cons (pt u) x' : ∀ j, EuclideanPoint (a j + 1))).continuousOn
          fun x' hx' => hcons _ x' (hptm u) hx')
    -- the outer Cauchy kernel
    have hx₀ne : euclideanNorm (x 0 - 0) ≠ R 0 := by rw [sub_zero]; exact (hx' 0).ne
    have hK := continuous_cauchyFlux_kernel (ρ 0) (hR 0).le hx₀ne
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hK.continuousOn
    have hKw : ∀ (u : unitSphere (a 0 + 1)) (w : W),
        R 0 ^ a 0 • ρ 0 (fundamentalSolution (a 0 + 1) (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u -
          x 0) * CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
            (euclideanSpaceEquiv (a 0 + 1) u)) w =
        (R 0 ^ a 0 • actCoordCLM (ρ 0) (euclideanCliffordCoordinateEquiv (a 0 + 1)
          (fundamentalSolution (a 0 + 1) (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u - x 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm (a 0 + 1))
              (euclideanSpaceEquiv (a 0 + 1) u)))) w :=
      fun u w => by rw [smul_apply, actCoordCLM_apply]
    -- the inner series under the outer integral
    have hstep1 : HasSum (fun k' => actFlux (ρ 0) 0 (R 0)
        (fun y₀ => fundamentalSolution (a 0 + 1) (y₀ - x 0)) (g k'))
        (actFlux (ρ 0) 0 (R 0) (fun y₀ => fundamentalSolution (a 0 + 1) (y₀ - x 0)) G) := by
      unfold actFlux
      simp only [hKw]
      have hgc' : ∀ k', Continuous fun u : unitSphere (a 0 + 1) =>
          g k' (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u) := by
        intro k'; simpa only [hpt] using hgc k'
      refine hasSum_integral_of_dominated_convergence
        (fun k' _ => max B 0 * (K' * (∏ j, r' j ^ k' j) * max S 0))
        (fun k' => (hK.clm_apply (hgc' k')).aestronglyMeasurable)
        (fun k' => Eventually.of_forall fun u => ?_)
        (Eventually.of_forall fun _ =>
          (((summable_prod_pow hr'0 hr'1).mul_left K').mul_right (max S 0)).mul_left _)
        (integrable_const _) (Eventually.of_forall fun u => ?_)
      · refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have := hg k' u
        simp only [hpt] at this
        exact mul_le_mul ((hB u trivial).trans (le_max_left _ _)) this (norm_nonneg _)
          (le_max_right _ _)
      · have := hinner u
        simp only [hpt] at this
        exact this.mapL _
    -- the outer kernel expanded
    have hstep2 : ∀ k', HasSum (fun k₀ => polySepTaylorTerm ρ R f (Fin.cons k₀ k') x)
        (actFlux (ρ 0) 0 (R 0) (fun y₀ => fundamentalSolution (a 0 + 1) (y₀ - x 0)) (g k')) :=
      fun k' => by
        have hgc' : Continuous fun u : unitSphere (a 0 + 1) =>
            g k' (0 + R 0 • euclideanSpaceEquiv (a 0 + 1) u) := by
          simpa only [hpt] using hgc k'
        have h := hasSum_actFlux_taylorKernel (ha 0) (ρ 0) (hR 0) (hx' 0) hgc'
        rw [hgdef] at h ⊢
        exact h
    -- the one-block Cauchy formula
    have hU : IsOpen {y₀ | (Fin.cons y₀ (fun j => x j.succ) : ∀ j, EuclideanPoint (a j + 1)) ∈ Ω} :=
      hΩ.preimage (by fun_prop)
    have hCauchy := actFlux_fundamentalSolution_sub (ρ 0) (hx 0) hU
      (fun y₀ hy₀ => hsub (hcons y₀ _ hy₀ hxt)) (hf.contDiffOn_cons _)
      (fun y₀ hy₀ => hf.actDirac_cons _ y₀ hy₀)
    have hxeq : (Fin.cons (x 0) (fun j => x j.succ) : ∀ j, EuclideanPoint (a j + 1)) = x :=
      Fin.cons_self_tail x
    rw [hxeq] at hCauchy
    rw [← hCauchy, show (fun y₀ => f (Fin.cons y₀ fun j => x j.succ)) = G from hGdef.symm]
    -- the double series
    obtain ⟨K, r, hK0, hr0, hr1, hb⟩ := exists_norm_polySepTaylorTerm_le ha ρ
      (s := fun j => euclideanNorm (x j)) (fun j => euclideanNorm_nonneg _) hx'
    have hprod := hasSum_prod_of_hasSum_of_norm_le
      (T := fun k₀ k' => polySepTaylorTerm ρ R f (Fin.cons k₀ k') x)
      (u := fun k₀ => K * r 0 ^ k₀ * max S 0) (v := fun k' => ∏ j : Fin N, r j.succ ^ k' j)
      (((summable_geometric_of_lt_one (hr0 0) (hr1 0)).mul_left K).mul_right _)
      (summable_prod_pow (fun j => hr0 _) fun j => hr1 _)
      (fun k₀ => by have := hr0 0; positivity)
      (fun k' => Finset.prod_nonneg fun j _ => pow_nonneg (hr0 _) _)
      (fun k₀ k' => ?_) hstep2 hstep1
    · rw [← (Fin.consEquiv fun _ : Fin (N + 1) => ℕ).hasSum_iff]
      exact hprod
    · refine (hb _ x f _ (le_max_right _ _) (fun j => le_rfl)
        fun u => (hS u trivial).trans (le_max_left _ _)).trans_eq ?_
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring

/-- **Uniform convergence** [DSS92, II.3.3, Theorem 3.3.2, p. 246]: under the hypotheses of
`hasSum_polySepTaylorTerm`, the partial sums `∑_{(k) ∈ t} P_{(k)} f` converge to `f` uniformly on
`∏ⱼ B̄(0, sⱼ)` for every `0 ≤ sⱼ < Rⱼ`, by the geometric bound. -/
theorem tendstoUniformlyOn_polySepTaylorTerm {N : ℕ} {a : Fin N → ℕ} (ha : ∀ j, 2 ≤ a j + 1)
    (ρ : ∀ j, EuclideanCliffordAlgebra (a j + 1) →ₐ[ℝ] Module.End ℝ W) {R s : Fin N → ℝ}
    (hs : ∀ j, 0 ≤ s j) (hsR : ∀ j, s j < R j) {f : (∀ j, EuclideanPoint (a j + 1)) → W}
    {Ω : Set (∀ j, EuclideanPoint (a j + 1))} (hΩ : IsOpen Ω)
    (hsub : Set.pi univ (fun j => euclideanClosedBall 0 (R j)) ⊆ Ω)
    (hf : IsPolySeparatelyMonogenicOn ρ f Ω)
    (hc : ContinuousOn f (Set.pi univ fun j => euclideanClosedBall 0 (R j))) :
    TendstoUniformlyOn (fun t : Finset (Fin N → ℕ) => fun x => ∑ k ∈ t, polySepTaylorTerm ρ R f k x)
      f atTop (Set.pi univ fun j => euclideanClosedBall 0 (s j)) := by
  have hR : ∀ j, 0 < R j := fun j => (hs j).trans_lt (hsR j)
  obtain ⟨K, r, hK, hr0, hr1, hb⟩ := exists_norm_polySepTaylorTerm_le ha ρ hs hsR
  have hFc : Continuous fun u => f (sphereProdPoint 0 R u) :=
    hc.comp_continuous (continuous_sphereProdPoint 0 R)
      (sphereProdPoint_mem 0 fun i => (hR i).le)
  obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn hFc.continuousOn
  have hnorm : ∀ x : ∀ j, EuclideanPoint (a j + 1),
      x ∈ Set.pi univ (fun j => euclideanClosedBall 0 (s j)) → ∀ j,
      euclideanNorm (x j) ≤ s j := fun x hx j => by
    simpa [euclideanClosedBall] using hx j trivial
  have hu : Summable fun k : Fin N → ℕ => K * (∏ j, r j ^ k j) * max S 0 :=
    ((summable_prod_pow hr0 hr1).mul_left K).mul_right _
  have hbound : ∀ (k : Fin N → ℕ) (x : ∀ j, EuclideanPoint (a j + 1)),
      x ∈ Set.pi univ (fun j => euclideanClosedBall 0 (s j)) →
      ‖polySepTaylorTerm ρ R f k x‖ ≤ K * (∏ j, r j ^ k j) * max S 0 := fun k x hx =>
    hb k x f _ (le_max_right _ _) (hnorm x hx) fun u => (hS u trivial).trans (le_max_left _ _)
  have hT := tendstoUniformlyOn_tsum hu hbound
  refine hT.congr_right fun x hx => ?_
  have hmem : ∀ j, x j ∈ euclideanBall 0 (R j) := fun j => by
    show euclideanNorm (x j - 0) < R j
    rw [sub_zero]
    exact (hnorm x hx j).trans_lt (hsR j)
  exact (hasSum_polySepTaylorTerm ha ρ hmem hΩ hsub hf hc).tsum_eq

end CliffordAnalysis
