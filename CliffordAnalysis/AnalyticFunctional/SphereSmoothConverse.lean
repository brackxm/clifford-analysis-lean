/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphereAngularSymmetry
public import CliffordAnalysis.Spherical.SupBound
public import CliffordAnalysis.Hardy.Boundary
public import CliffordAnalysis.AnalyticFunctional.SphereSmoothExpansion

/-!
# Smooth functions on the sphere have rapidly decreasing monogenic expansions

[BDS82, 28.9 (ii′), p. 221], the converse direction and the equivalence: a function on the unit
sphere `S^n ⊆ ℝ^{n+1}`, `Cl_{0,n+1}`-valued and read in coordinates, is smooth on mathlib's sphere
manifold exactly when it is `∑ₖ (Pₖ + Qₖ)` with inner and outer surface spherical monogenics
`Pₖ = Aₖ|_S`, `Qₖ = (x Bₖ)|_S`, `Aₖ, Bₖ ∈ M_k`, and `sup_S |Pₖ|, sup_S |Qₖ| ≤ C_s/(k + 1)^s` for
every `s`; `n ≥ 1`.

* `cliffordSmooth_iterate_smoothAngular`, `starProjection_sphereContinuousL2_iterate_smoothAngular`,
  `norm_starProjection_mul_le` — for `f` smooth, `Pᵢ[(Γ^s f)|_S] = μᵢ^s Pᵢ[f|_S]` on the pieces
  `M_k`, `ω M_k` of the Hilbert sum (`Spherical/SphereAngularSymmetry.lean`), so
  `‖Pᵢ[f|_S]‖ |μᵢ|^s ≤ ‖[(Γ^s f)|_S]‖`, `μ = −k` on `M_k` and `k + n` on `ω M_k`.
* `norm_euclideanCliffordCoordinateEquiv_sphereRestrict_le` — `|H(ω)| ≤ (k + 1)^n/√σ ‖[H|_S]‖`
  for `H` harmonic and homogeneous of degree `k`
  (`abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le`, `sphericalHarmonicSupConst_le`).
* `eq_of_sphereContinuousL2_eq` — continuous functions on the sphere with one `L²` class are
  equal.
* `le_div_pow_of_decay` — the arithmetic turning these into `C_s/(k + 1)^s`.
* `exists_rapidDecrease_of_cliffordSmooth` — **smooth implies rapidly decreasing**: for `f`
  smooth on `ℝ^{n+1}`, `Aₖ`, `Bₖ` with `Aₖ|_S = P(k)[f|_S]`, `(x Bₖ)|_S = Q(k)[f|_S]` have the
  decay, and the series, uniformly convergent, sums to `f|_S` pointwise, its `L²` class being
  `∑ₖ (P(k) + Q(k))[f|_S] = [f|_S]` (`hasSum_sphericalMonogenicProjection_add`).
* `contDiffAt_sphereRadialExtension`, `sphereRadialExtension_coe`,
  `exists_cliffordSmooth_eq_of_contMDiff` — a smooth function on the sphere manifold is the trace
  of the smooth function `χ(x) g(x/|x|)` on `ℝ^{n+1}`, `χ` a smooth cut-off equal to `1` near `S`.
* `contMDiff_sphere_iff_rapidDecrease` — **28.9 (ii′)**: smooth on `S^n` iff such an expansion,
  the other direction being `contMDiff_sphere_of_rapidDecrease`
  (`AnalyticFunctional/SphereSmoothExpansion.lean`).

## Deviations from the source

The source derives (ii′) from the classical characterization of `E(S^m)` by surface spherical
harmonics (its 28.9 (ii), reference [17]) through 28.8 and the estimates (28.4); here the
decay comes from the eigenvalues of the spherical Dirac operator `Γ` on smooth functions, through
its symmetry on the sphere, and the sup bound of spherical harmonics by their `L²` norm, with
polynomial constants. The decay is written `C_s/(k + 1)^s` rather than `k^s sup ≤ C_s`, the same
condition. Smoothness on `S^m` is mathlib's `ContMDiff (𝓡 n) 𝓘(ℝ, ·) ∞` in the coordinates of
`Cl_{0,n+1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set
open scoped Manifold ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

theorem cliffordSmooth_iterate_smoothAngular {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (s : ℕ) : CliffordSmooth (smoothAngular^[s] f) := by
  induction s with
  | zero => exact hf
  | succ s ih => rw [Function.iterate_succ_apply']; exact ih.smoothAngular

/-- **`Γ^s` on the pieces of the Hilbert sum**: `Pᵢ[(Γ^s f)|_S] = μᵢ^s Pᵢ[f|_S]`, `n ≥ 1`. -/
theorem starProjection_sphereContinuousL2_iterate_smoothAngular (hn : 0 < n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) (i : ℕ ⊕ ℕ)
    (s : ℕ) :
    (sphericalDiracPiece n i).starProjection (sphereContinuousL2 n
        ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
          (cliffordSmooth_iterate_smoothAngular hf s)⟩) =
      sphericalDiracEigenvalue n i ^ s • (sphericalDiracPiece n i).starProjection
        (sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hf⟩) := by
  induction s with
  | zero => simp
  | succ s ih =>
    have h := starProjection_sphereContinuousL2_smoothAngular hn
      (cliffordSmooth_iterate_smoothAngular hf s) i
    have he : smoothAngular^[s + 1] f = smoothAngular (smoothAngular^[s] f) :=
      Function.iterate_succ_apply' _ _ _
    have hc : (⟨_, continuous_sphereCoordinates_of_cliffordSmooth
        (cliffordSmooth_iterate_smoothAngular hf (s + 1))⟩ :
        C(unitSphere n, EuclideanCliffordCoordinates n)) =
        ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
          (cliffordSmooth_iterate_smoothAngular hf s).smoothAngular⟩ := by
      ext1 v
      simp only [ContinuousMap.coe_mk, he]
    rw [hc, h, ih, smul_smul, pow_succ, mul_comm]

/-- `‖Pᵢ[f]‖ |μᵢ|^s ≤ ‖[Γ^s f]‖`. -/
theorem norm_starProjection_mul_le (hn : 0 < n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) (i : ℕ ⊕ ℕ)
    (s : ℕ) :
    ‖(sphericalDiracPiece n i).starProjection
        (sphereContinuousL2 n ⟨_, continuous_sphereCoordinates_of_cliffordSmooth hf⟩)‖ *
        |sphericalDiracEigenvalue n i| ^ s ≤
      ‖sphereContinuousL2 n
        ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
          (cliffordSmooth_iterate_smoothAngular hf s)⟩‖ := by
  have h := starProjection_sphereContinuousL2_iterate_smoothAngular hn hf i s
  have hle := Submodule.norm_starProjection_apply_le (sphericalDiracPiece n i) (sphereContinuousL2 n
    ⟨_, continuous_sphereCoordinates_of_cliffordSmooth (cliffordSmooth_iterate_smoothAngular hf s)⟩)
  rwa [h, norm_smul, norm_pow, Real.norm_eq_abs, mul_comm] at hle

/-- **The Clifford-valued sup bound by the `L²` norm**: for `H` harmonic and homogeneous of degree
`k`, `|H(ω)| ≤ (k + 1)^n / √σ · ‖[H|_S]‖` in the sup norm of the coordinates. -/
theorem norm_euclideanCliffordCoordinateEquiv_sphereRestrict_le (hn : 0 < n) {k : ℕ}
    {H : CliffordPolynomial n} (hH : H ∈ homogeneousHarmonicSubmodule n k) (v : unitSphere n) :
    ‖euclideanCliffordCoordinateEquiv n (sphereRestrict n H v)‖ ≤
      ((k : ℝ) + 1) ^ n / Real.sqrt ((sphereMeasure n).real Set.univ) *
        ‖sphereRestrictL2 n H‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun T => ?_
  rw [Real.norm_eq_abs]
  exact (abs_euclideanCliffordCoordinateEquiv_sphereRestrict_le hH v T).trans
    (mul_le_mul_of_nonneg_right (sphericalHarmonicSupConst_le hn k) (norm_nonneg _))

/-- Continuous maps on the sphere with the same `L²` class are equal. -/
theorem eq_of_sphereContinuousL2_eq {F G : C(unitSphere n, EuclideanCliffordCoordinates n)}
    (h : sphereContinuousL2 n F = sphereContinuousL2 n G) : F = G := by
  set H : unitSphere n → EuclideanCliffordAlgebra n :=
    fun v => (euclideanCliffordCoordinateEquiv n).symm (F v - G v) with hH
  have hc : Continuous (sphereCoordinates H) := by
    rw [show sphereCoordinates H = fun v => F v - G v from
      funext fun v => by simp [hH, sphereCoordinates_apply]]
    exact F.continuous.sub G.continuous
  have hFG : (⟨sphereCoordinates H, hc⟩ : C(unitSphere n, EuclideanCliffordCoordinates n)) =
      F - G := by
    ext1 v; simp [hH, sphereCoordinates_apply]
  have h0 : sphereScalarInner H H = 0 := by
    rw [← norm_sq_sphereContinuousL2 hc, hFG, map_sub, h, sub_self, norm_zero]
    norm_num
  have hH0 := (sphereScalarInner_self_eq_zero_iff hc).1 h0
  ext v T
  have := congrFun hH0 v
  simp only [hH, Pi.zero_apply,
    map_eq_zero_iff _ (euclideanCliffordCoordinateEquiv n).symm.injective,
    sub_eq_zero] at this
  rw [this]

/-- The arithmetic of the decay: from `y ≤ (2(k + 1))^N K x`, `x ≤ E₀` and `x m^t ≤ E_t` with
`m ≥ (k + 1)/2` unless `k = 0`, `t = s + N`, follows `y ≤ 2^N K (E₀ + 2^t E_t)/(k + 1)^s`. -/
theorem le_div_pow_of_decay {y x K E₀ Eₜ m : ℝ} {k s N : ℕ} (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hEt : 0 ≤ Eₜ) (hy : y ≤ (2 * ((k : ℝ) + 1)) ^ N * K * x) (hx0 : x ≤ E₀)
    (hxt : x * m ^ (s + N) ≤ Eₜ) (hm : k = 0 ∨ ((k : ℝ) + 1) / 2 ≤ m) :
    y ≤ 2 ^ N * K * (E₀ + 2 ^ (s + N) * Eₜ) / ((k : ℝ) + 1) ^ s := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [le_div_iff₀ (pow_pos hk s)]
  rcases hm with rfl | hm
  · simp only [Nat.cast_zero, zero_add, one_pow, mul_one] at hy ⊢
    exact hy.trans (by
      gcongr
      linarith [mul_nonneg (pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) (s + N)) hEt])
  · have hm0 : 0 ≤ m := le_trans (by positivity) hm
    have hkey : x * ((k : ℝ) + 1) ^ (s + N) ≤ 2 ^ (s + N) * Eₜ := by
      have h1 : ((k : ℝ) + 1) ^ (s + N) ≤ 2 ^ (s + N) * m ^ (s + N) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hk.le (by linarith) _
      calc x * ((k : ℝ) + 1) ^ (s + N) ≤ x * (2 ^ (s + N) * m ^ (s + N)) :=
            mul_le_mul_of_nonneg_left h1 hx
        _ = 2 ^ (s + N) * (x * m ^ (s + N)) := by ring
        _ ≤ 2 ^ (s + N) * Eₜ := mul_le_mul_of_nonneg_left hxt (by positivity)
    calc y * ((k : ℝ) + 1) ^ s ≤ (2 * ((k : ℝ) + 1)) ^ N * K * x * ((k : ℝ) + 1) ^ s :=
          mul_le_mul_of_nonneg_right hy (by positivity)
      _ = 2 ^ N * K * (x * ((k : ℝ) + 1) ^ (s + N)) := by rw [mul_pow, pow_add]; ring
      _ ≤ 2 ^ N * K * (2 ^ (s + N) * Eₜ) := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ 2 ^ N * K * (E₀ + 2 ^ (s + N) * Eₜ) := by
          gcongr
          linarith [hx.trans hx0]

/-- **28.9 (ii′), smooth functions have rapidly decreasing expansions** [BDS82, 28.9 (ii′),
p. 221], `n ≥ 1`: for `f` smooth on `ℝ^{n+1}`, `f|_S = ∑ₖ (Aₖ|_S + (x Bₖ)|_S)` pointwise, with
`Aₖ|_S = P(k)[f|_S]`, `(x Bₖ)|_S = Q(k)[f|_S]`, `Aₖ, Bₖ ∈ M_k`, and
`|Aₖ|_S|, |(x Bₖ)|_S| ≤ C_s/(k + 1)^s` for every `s`. -/
theorem exists_rapidDecrease_of_cliffordSmooth (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordSmooth f) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1),
      (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ s : ℕ, ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
        ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖ ≤
            C / ((k : ℝ) + 1) ^ s ∧
          ‖euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤ C / ((k : ℝ) + 1) ^ s) ∧
      ∀ v : unitSphere (n + 1), HasSum (fun k =>
        euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v) +
        euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) v))
        (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) v)) := by
  have hN : 0 < n + 1 := by omega
  have hcf := continuous_sphereCoordinates_of_cliffordSmooth hf
  set F := sphereContinuousL2 (n + 1) ⟨_, hcf⟩ with hF
  have hA : ∀ k, ∃ A, A ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      sphereRestrictL2 (n + 1) A = sphericalMonogenicProjection (n + 1) k F := fun k =>
    Submodule.mem_map.1 (Submodule.starProjection_apply_mem _ F)
  have hB : ∀ k, ∃ B, B ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      sphereRestrictL2 (n + 1) (polynomialPosition B) =
        sphericalMonogenicPositionProjection (n + 1) k F := fun k => by
    obtain ⟨Q, hQ, hQe⟩ := Submodule.mem_map.1 (Submodule.starProjection_apply_mem
      (sphericalMonogenicPositionL2 (n + 1) k) F)
    obtain ⟨B, hB, rfl⟩ := Submodule.mem_map.1 hQ
    exact ⟨B, hB, hQe⟩
  choose A hAm hAe using hA
  choose B hBm hBe using hB
  have hAh : ∀ k, A k ∈ homogeneousHarmonicSubmodule (n + 1) k := fun k => by
    obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).1 (hAm k)
    exact (mem_homogeneousHarmonicSubmodule _).2 ⟨h1, PolynomialMonogenic.polynomialHarmonic _ h2⟩
  have hBh : ∀ k, polynomialPosition (B k) ∈ homogeneousHarmonicSubmodule (n + 1) (k + 1) :=
    fun k => (mem_homogeneousHarmonicSubmodule _).2
      ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (hBm k)).1,
        polynomialHarmonic_polynomialPosition (hBm k)⟩
  set K : ℝ := 1 / Real.sqrt ((sphereMeasure (n + 1)).real Set.univ) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the pointwise bounds by the `L²` norms of the projections
  have hsupA : ∀ k v, ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖
      ≤ (2 * ((k : ℝ) + 1)) ^ (n + 1) * K * ‖sphericalMonogenicProjection (n + 1) k F‖ :=
    fun k v => by
      refine (norm_euclideanCliffordCoordinateEquiv_sphereRestrict_le hN (hAh k) v).trans ?_
      rw [hAe, hK, div_eq_mul_one_div]
      gcongr
      linarith
  have hsupB : ∀ k v, ‖euclideanCliffordCoordinateEquiv (n + 1)
      (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤
      (2 * ((k : ℝ) + 1)) ^ (n + 1) * K * ‖sphericalMonogenicPositionProjection (n + 1) k F‖ :=
    fun k v => by
      refine (norm_euclideanCliffordCoordinateEquiv_sphereRestrict_le hN (hBh k) v).trans ?_
      rw [hBe, hK, div_eq_mul_one_div]
      gcongr
      push_cast
      linarith
  -- the decay of the projections
  have hdecA : ∀ k t, ‖sphericalMonogenicProjection (n + 1) k F‖ * (k : ℝ) ^ t ≤
      ‖sphereContinuousL2 (n + 1) ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
        (cliffordSmooth_iterate_smoothAngular hf t)⟩‖ := fun k t => by
    have h := norm_starProjection_mul_le hN hf (Sum.inl k) t
    simp only [sphericalDiracEigenvalue, abs_neg, Nat.abs_cast] at h
    exact h
  have hdecB : ∀ k t, ‖sphericalMonogenicPositionProjection (n + 1) k F‖ * ((k : ℝ) + n) ^ t ≤
      ‖sphereContinuousL2 (n + 1) ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
        (cliffordSmooth_iterate_smoothAngular hf t)⟩‖ := fun k t => by
    have h := norm_starProjection_mul_le hN hf (Sum.inr k) t
    have he0 : sphericalDiracEigenvalue (n + 1) (Sum.inr k) = (k : ℝ) + n := by
      simp only [sphericalDiracEigenvalue]; push_cast; ring
    rwa [he0, abs_of_nonneg (by positivity)] at h
  have hbound : ∀ s : ℕ, ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖ ≤
          C / ((k : ℝ) + 1) ^ s ∧
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤ C / ((k : ℝ) + 1) ^ s := by
    intro s
    refine ⟨2 ^ (n + 1) * K * (‖F‖ + 2 ^ (s + (n + 1)) *
      ‖sphereContinuousL2 (n + 1) ⟨_, continuous_sphereCoordinates_of_cliffordSmooth
        (cliffordSmooth_iterate_smoothAngular hf (s + (n + 1)))⟩‖), fun k v => ⟨?_, ?_⟩⟩
    · refine le_div_pow_of_decay hK0 (norm_nonneg _) (norm_nonneg _) (hsupA k v)
        (Submodule.norm_starProjection_apply_le _ F) (hdecA k _) ?_
      rcases Nat.eq_zero_or_pos k with hk | hk
      · exact Or.inl hk
      · exact Or.inr (by linarith [(by exact_mod_cast hk : (1 : ℝ) ≤ k)])
    · refine le_div_pow_of_decay hK0 (norm_nonneg _) (norm_nonneg _) (hsupB k v)
        (Submodule.norm_starProjection_apply_le _ F) (hdecB k _) (Or.inr ?_)
      have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  refine ⟨A, B, fun k => ⟨hAm k, hBm k⟩, hbound, fun v => ?_⟩
  -- the uniform sum is the function
  obtain ⟨C, hC⟩ := hbound 2
  obtain ⟨T, hTdef⟩ : ∃ T : ℕ → C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
      T = fun k => sphereRestrictCoord (n + 1) (A k + polynomialPosition (B k)) := ⟨_, rfl⟩
  have hTb : ∀ k, ‖T k‖ ≤ 2 * C * (1 / ((k : ℝ) + 1) ^ 2) := fun k => by
    have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 v).1
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
    rw [hTdef, sphereRestrictCoord_apply, sphereCoordinates_apply, map_add, Pi.add_apply, map_add]
    refine (norm_add_le _ _).trans ?_
    have h1 := (hC k u).1
    have h2 := (hC k u).2
    rw [div_eq_mul_one_div] at h1 h2
    linarith
  have hTs : Summable T := Summable.of_norm_bounded
    (summable_one_div_nat_add_one_sq.mul_left (2 * C)) hTb
  have hL2 : HasSum (fun k => sphereContinuousL2 (n + 1) (T k))
      (sphereContinuousL2 (n + 1) (∑' k, T k)) :=
    hTs.hasSum.map (sphereContinuousL2 (n + 1)) (sphereContinuousL2 (n + 1)).continuous
  have hterm : ∀ k, sphereContinuousL2 (n + 1) (T k) =
      sphericalMonogenicProjection (n + 1) k F + sphericalMonogenicPositionProjection (n + 1) k F :=
    fun k => by
      rw [← hAe, ← hBe, hTdef]
      show sphereRestrictL2 (n + 1) (A k + polynomialPosition (B k)) = _
      rw [map_add]
  simp only [hterm] at hL2
  have hΦ : (∑' k, T k) = ⟨_, hcf⟩ :=
    eq_of_sphereContinuousL2_eq (hL2.unique (hasSum_sphericalMonogenicProjection_add F))
  have hv := hTs.hasSum.map (ContinuousMap.evalCLM ℝ v) (ContinuousMap.evalCLM ℝ v).continuous
  rw [hΦ] at hv
  have hval : (ContinuousMap.evalCLM ℝ v) (⟨_, hcf⟩ :
      C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1))) =
      cliffordCoordinates f (euclideanSpaceEquiv (n + 1) v) := rfl
  rw [hval] at hv
  convert hv using 2 with k
  simp [hTdef, sphereRestrictCoord_apply, sphereCoordinates_apply, map_add]

/-- **The radial extension of a smooth function on the sphere manifold is smooth** off the
origin. -/
theorem contDiffAt_sphereRadialExtension {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, F) ∞ g) {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (sphereRadialExtension g) x := by
  set U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hN : ContDiffOn ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) => ‖y‖⁻¹ • y) U :=
    fun y (hy : y ≠ 0) =>
      (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).contDiffWithinAt
  have hN' : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
      (fun y : U =>
        ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1)))) :=
    (contMDiffOn_iff_contDiffOn.2 hN).comp_contMDiff contMDiff_subtype_val fun y => y.2
  have hS : ∀ y : U,
      ‖(y : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (y : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y => by
    have : (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := y.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 this)]
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have hc := hg.comp (hN'.codRestrict_sphere hS)
  have hU : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) 𝓘(ℝ, F) ∞
      (fun y : U => sphereRadialExtension g y) ⟨x, hx⟩ := by
    refine (hc ⟨x, hx⟩).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    have : (y : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := y.2
    simp [sphereRadialExtension, this]
    rfl
  exact contMDiffAt_iff_contDiffAt.1 (contMDiffAt_subtype_iff.1 hU)

/-- The radial extension is the function on the sphere. -/
theorem sphereRadialExtension_coe {F : Type*} [NormedAddCommGroup F]
    (g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → F)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereRadialExtension g v = g v := by
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  have hv0 : (v : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 := fun h => by
    rw [h, norm_zero] at hv; exact zero_ne_one hv
  simp only [sphereRadialExtension, hv0, ↓reduceDIte]
  congr 1
  ext1
  simp [hv]

/-- **A smooth function on the sphere manifold is the trace of a smooth function on `ℝ^{n+1}`**:
`χ(x) g(x/|x|)`, `χ` smooth, `1` near the sphere and `0` near the origin. -/
theorem exists_cliffordSmooth_eq_of_contMDiff
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanCliffordCoordinates (n + 1)}
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞ g) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordSmooth f ∧
      ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        euclideanCliffordCoordinateEquiv (n + 1) (f (euclideanSpaceEquiv (n + 1) v)) = g v := by
  let β₂ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let β₀ : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  set G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1) :=
    fun x => (β₂ x - β₀ x) • sphereRadialExtension g x with hGdef
  have hG : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : ‖x‖ < 1 / 4
    · refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates (n + 1)))
        ).congr_of_eventuallyEq ?_
      have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4) ∈ nhds x :=
        Metric.isOpen_ball.mem_nhds (by rwa [mem_ball_zero_iff])
      filter_upwards [hball] with y hy
      rw [mem_ball_zero_iff] at hy
      have h2 : β₂ y = 1 := β₂.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]; show ‖y‖ ≤ 3 / 2; linarith)
      have h0 : β₀ y = 1 := β₀.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff]; show ‖y‖ ≤ 1 / 4; linarith)
      simp [hGdef, h2, h0]
    · have hx0 : x ≠ 0 := fun h => hx (by rw [h, norm_zero]; norm_num)
      exact (β₂.contDiff.sub β₀.contDiff).contDiffAt.smul
        (contDiffAt_sphereRadialExtension hg hx0)
  refine ⟨fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
    (G ((euclideanSpaceEquiv (n + 1)).symm y)), ?_, fun v => ?_⟩
  · show ContDiff ℝ ∞ (fun y => euclideanCliffordCoordinateEquiv (n + 1)
      ((euclideanCliffordCoordinateEquiv (n + 1)).symm (G ((euclideanSpaceEquiv (n + 1)).symm y))))
    simp only [LinearEquiv.apply_symm_apply]
    exact hG.comp (euclideanSpaceEquiv (n + 1)).symm.contDiff
  · have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
    have h2 : β₂ v = 1 := β₂.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]; show ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ ≤ 3 / 2
      rw [hv]; norm_num)
    have h0 : β₀ v = 0 := β₀.zero_of_le_dist (by
      rw [dist_zero_right]; show 1 / 2 ≤ ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖
      rw [hv]; norm_num)
    simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply, hGdef, h2,
      h0, sub_zero, one_smul, sphereRadialExtension_coe]

/-- **28.9 (ii′)** [BDS82, 28.9 (ii′), p. 221], `n ≥ 1`: a function `g` on the sphere, in
coordinates, is smooth on mathlib's sphere manifold exactly when
`g = ∑ₖ (Aₖ|_S + (x Bₖ)|_S)` pointwise, `Aₖ, Bₖ ∈ M_k`, with `|Aₖ|_S|, |(x Bₖ)|_S| ≤ C_s/(k + 1)^s`
for every `s`. -/
theorem contMDiff_sphere_iff_rapidDecrease (hn : n ≠ 0)
    {g : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      EuclideanCliffordCoordinates (n + 1)} :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞ g ↔
      ∃ A B : ℕ → CliffordPolynomial (n + 1),
        (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
          B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
        (∀ s : ℕ, ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
          ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖ ≤
              C / ((k : ℝ) + 1) ^ s ∧
            ‖euclideanCliffordCoordinateEquiv (n + 1)
              (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤ C / ((k : ℝ) + 1) ^ s) ∧
        ∀ v : unitSphere (n + 1), HasSum (fun k =>
          euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v) +
          euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (polynomialPosition (B k)) v)) (g v) := by
  constructor
  · intro hg
    obtain ⟨f, hf, hfg⟩ := exists_cliffordSmooth_eq_of_contMDiff hg
    obtain ⟨A, B, hAB, hb, hsum⟩ := exists_rapidDecrease_of_cliffordSmooth hn hf
    refine ⟨A, B, hAB, hb, fun v => ?_⟩
    have h := hsum v
    rwa [cliffordCoordinates_apply, hfg v] at h
  · rintro ⟨A, B, hAB, hb, hsum⟩
    have h := contMDiff_sphere_of_rapidDecrease hn
      (f := fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (sphereRadialExtension g ((euclideanSpaceEquiv (n + 1)).symm y))) hAB hb (fun v => by
        rw [cliffordCoordinates_apply]
        simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
        rw [sphereRadialExtension_coe g v]
        exact hsum v)
    convert h using 1
    funext v
    simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
      sphereRadialExtension_coe]

end CliffordAnalysis
