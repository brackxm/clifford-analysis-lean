/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.SphereHilbertExtension
public import CliffordAnalysis.Hardy.ConjugatePoissonBall
public import CliffordAnalysis.FunctionTheory.SphericalConjugatePotential
public import CliffordAnalysis.Spherical.MonogenicEquivariant
public import ClassicalAnalysis.Operator.HilbertLikeOperator
public import CliffordAnalysis.Euclidean.BivectorLie

/-!
# Conjugate harmonicity in the unit ball through Hilbert-like operators

[BDKDE05b, §§4–6] on the unit ball `B` of `ℝⁿ` (the paper's `ℝ^{m+1}`, `n = m + 1`), with the
Hardy space `H²(S^{n−1}) = M²` (`hardyL2`), the Szegő projection `P` (`hardyProjection`), the
Hilbert transform `H` (`sphereHilbert`), the Cauchy integral `C[f]` (`cauchyTransform`) and the
Poisson transform

`P[f](x) = (1/a_n) ∫ (1 − |x|²)/|x − ζ|ⁿ f(ζ) dS(ζ)`   (`ballPoissonL2`),

with the `H`-conjugate Poisson transform

`Q[f](x) = (1/a_n) ∫ (1 + |x|² + 2xζ)/|x − ζ|ⁿ f(ζ) dS(ζ)`   (`ballConjPoissonL2`).

* `ballPoissonL2_eq`, `ballConjPoissonL2_eq` — `P[f] = C[Pf] − x C[P(ζf)]` and
  `Q[f] = C[Pf] + x C[P(ζf)]` in `B` (the harmonic extensions of [BDeS09, §5]), `n ≥ 3`; so `P[·]`
  is linear (`ballPoissonL2_add`, `ballPoissonL2_smul`) and `P[H f] = Q[f]`
  (`ballPoissonL2_sphereHilbert`).
* `mem_hardyL2_iff_tendsto_cauchyTransform` — **[BDKDE05b, Proposition 4.1]** on the ball:
  `h ∈ H²` iff the interior boundary value of `C[h]` is `h`.
* `mem_hardyL2_iff_cauchyTransform_eq_ballPoissonL2` — **[BDKDE05b, Proposition 4.2]** on the
  ball: `h ∈ H²` iff `C[h] = P[h]` in `B`.
* `cauchyTransform_eq_half_ballPoissonL2` — **[BDKDE05b, Examples 4.5, 4.7]**:
  `C[f] = ½P[f] + ½P[H f] = ½P[f] + ½Q[f]` in `B`, every `f ∈ L²`.
* `reflectionOperator_hardyL2_eq_sphereHilbert` — **the `K`-transform is `H` on the sphere**
  [BDKDE05b, p. 8]; `spherePositionL2_sphereHilbert_spherePositionL2` — `N H N = H = H*`.
* `ballPoissonL2_conjPoisson_grades` — for a real-valued `f`,
  `P[f]` is real and `P[K f] = Q[f]` a para-bivector [BDKDE05b, p. 8].
* `sphereExteriorDTransform` — the exterior `D`-transform of [BDKDE05b, Definition 5.7], without
  the term `−P₀[f]` of [BDeS09]'s `H⁻`; bounded and self-adjoint, zero on constants; the formula
  for `D^int + D^ext`, and `D^ext = −D^int` for `n = 2` (`sphereExteriorDTransform_two`).
* `ballConjPoisson_ne_kernel`, `not_ballConjPoisson_printed` — the `D^int`-conjugate Poisson kernel
  `Q̃` is not `Q`, and is not the printed kernel with `∂_r F = r^{(m+1)/2}/(…)^{(m+1)/2}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝔢" => euclideanSpaceEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## The Poisson and conjugate Poisson transforms of the ball -/

variable (n) in
/-- **The Poisson transform** `P[f](x) = (1/a_n) ∫ (1 − |x|²)/|x − ζ|ⁿ f(ζ) dS(ζ)`
[BDKDE05b, Example 4.7]. -/
def ballPoissonL2 (f : CliffordSphereL2 n) (x : EuclideanPoint n) : EuclideanCliffordAlgebra n :=
  sphereIntegral fun ζ : unitSphere n =>
    algebraMap ℝ (EuclideanCliffordAlgebra n)
      ((1 - euclideanNormSq x) / ((sphereMeasure n).real Set.univ *
        euclideanNorm (𝔢 ζ - x) ^ n)) * sphereL2Clifford f ζ

variable (n) in
/-- **The `H`-conjugate Poisson transform**
`Q[f](x) = (1/a_n) ∫ (1 + |x|² + 2xζ)/|x − ζ|ⁿ f(ζ) dS(ζ)` [BDKDE05b, Example 4.7], with
`1 + |x|² = 1 − x²`. -/
def ballConjPoissonL2 (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    EuclideanCliffordAlgebra n :=
  sphereIntegral fun ζ : unitSphere n =>
    ((sphereMeasure n).real Set.univ * euclideanNorm (𝔢 ζ - x) ^ n)⁻¹ •
      (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ (𝔢 ζ))) * sphereL2Clifford f ζ

theorem ballPoissonL2_eq (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballPoissonL2 n f x = cauchyTransform n (hardyProjection n f) x -
      ιₙ x * cauchyTransform n (hardyProjection n (spherePositionL2 n f)) x :=
  (harmonicExtension_interior hn f hx).1.symm

theorem ballConjPoissonL2_eq (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballConjPoissonL2 n f x = cauchyTransform n (hardyProjection n f) x +
      ιₙ x * cauchyTransform n (hardyProjection n (spherePositionL2 n f)) x :=
  (harmonicExtension_interior hn f hx).2.symm

/-- **`P[f + g] = P[f] + P[g]`** in the ball, `n ≥ 3`. -/
theorem ballPoissonL2_add (hn : 3 ≤ n) (f g : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballPoissonL2 n (f + g) x = ballPoissonL2 n f x + ballPoissonL2 n g x := by
  have hx1 := euclideanNormSq_ne_one_of_lt hx
  rw [ballPoissonL2_eq hn _ hx, ballPoissonL2_eq hn _ hx, ballPoissonL2_eq hn _ hx, map_add,
    map_add, map_add, cauchyTransform_add (by omega) _ _ hx1,
    cauchyTransform_add (by omega) _ _ hx1, mul_add]
  abel

/-- **`P[c f] = c P[f]`** in the ball, `n ≥ 3`. -/
theorem ballPoissonL2_smul (hn : 3 ≤ n) (c : ℝ) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballPoissonL2 n (c • f) x = c • ballPoissonL2 n f x := by
  rw [ballPoissonL2_eq hn _ hx, ballPoissonL2_eq hn _ hx, map_smul, map_smul, map_smul,
    cauchyTransform_smul_class, cauchyTransform_smul_class, mul_smul_comm, smul_sub]

/-- **`P[H f] = Q[f]`**: the Poisson transform of the Hilbert transform is the conjugate Poisson
transform [BDKDE05b, Example 4.7], `n ≥ 3`. -/
theorem ballPoissonL2_sphereHilbert (hn : 3 ≤ n) (f : CliffordSphereL2 n) {x : EuclideanPoint n}
    (hx : euclideanNorm x < 1) :
    ballPoissonL2 n (sphereHilbert n f) x = ballConjPoissonL2 n f x := by
  obtain ⟨-, -, hH, -⟩ := spherePosition_decomposition f
  have hPf : hardyProjection n f ∈ hardyL2 n := Submodule.starProjection_apply_mem _ _
  have hPz : hardyProjection n (spherePositionL2 n f) ∈ hardyL2 n :=
    Submodule.starProjection_apply_mem _ _
  have h1 : hardyProjection n (sphereHilbert n f) = hardyProjection n f := by
    rw [hH, map_add, hardyProjection_spherePositionL2_of_mem hPz, add_zero,
      hardyProjection_of_mem hPf]
  have h2 : hardyProjection n (spherePositionL2 n (sphereHilbert n f)) =
      -hardyProjection n (spherePositionL2 n f) := by
    rw [hH, map_add, map_add, spherePositionL2_spherePositionL2, map_neg,
      hardyProjection_spherePositionL2_of_mem hPf, hardyProjection_of_mem hPz, zero_add]
  rw [ballPoissonL2_eq hn _ hx, ballConjPoissonL2_eq hn _ hx, h1, h2, cauchyTransform_neg,
    mul_neg, sub_neg_eq_add]

/-! ## Propositions 4.1–4.2 on the ball -/

/-- **[BDKDE05b, Proposition 4.1]** on the ball, `n ≥ 3`: `h ∈ H²` iff the interior boundary value
of its Cauchy integral, the `L²` limit of `ω ↦ C[h](rω)` as `r → 1⁻`, is `h`. -/
theorem mem_hardyL2_iff_tendsto_cauchyTransform (hn : 3 ≤ n) (h : CliffordSphereL2 n) :
    h ∈ hardyL2 n ↔ ∀ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n, F r ω = 𝔈 (cauchyTransform n h (𝔢 (r • (ω : 𝔼))))) →
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 h) := by
  obtain ⟨-, -, ⟨G, hG, hGl⟩, -⟩ := cauchyTransform_boundaryValues hn h
  have hlim : ∀ F : ℝ → C(unitSphere n, EuclideanCliffordCoordinates n),
      (∀ r, 0 < r → r < 1 → ∀ ω : unitSphere n,
        F r ω = 𝔈 (cauchyTransform n h (𝔢 (r • (ω : 𝔼))))) →
      Tendsto (fun r => sphereContinuousL2 n (F r)) (𝓝[<] 1) (𝓝 (sphereCauchyPlus n h)) := by
    intro F hF
    refine hGl.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with r hr
    congr 1
    ext ω : 1
    rw [hG r hr.1 hr.2 ω, hF r hr.1 hr.2 ω]
  constructor
  · intro hh F hF
    have := hlim F hF
    rwa [(mem_hardyL2_iff_sphereCauchy (g := h)).1.1 hh] at this
  · intro H
    have e := tendsto_nhds_unique (hlim G hG) (H G hG)
    exact (mem_hardyL2_iff_sphereCauchy (g := h)).1.2 e

/-- `C[g] = 0` in the punctured ball forces `g = 0` for `g ∈ H²`, `n ≥ 3`: its interior boundary
value is `C⁺ g = g`. -/
theorem eq_zero_of_cauchyTransform_eq_zero (hn : 3 ≤ n) {g : CliffordSphereL2 n}
    (hg : g ∈ hardyL2 n)
    (h0 : ∀ x : EuclideanPoint n, x ≠ 0 → euclideanNorm x < 1 → cauchyTransform n g x = 0) :
    g = 0 := by
  obtain ⟨-, -, ⟨G, hG, hGl⟩, -⟩ := cauchyTransform_boundaryValues hn g
  have hz : Tendsto (fun r => sphereContinuousL2 n (G r)) (𝓝[<] 1) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [hmem] with r hr
    have : G r = 0 := by
      ext ω : 1
      have hnorm : euclideanNorm (𝔢 (r • (ω : 𝔼))) = r := by
        rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
          norm_eq_of_mem_sphere ω, mul_one]
      rw [hG r hr.1 hr.2 ω, h0 _ (fun e => by
        have := congrArg euclideanNorm e
        rw [hnorm] at this
        exact hr.1.ne' (this.trans (by simp [euclideanNorm, euclideanNormSq]))) (by rw [hnorm]; exact hr.2), map_zero]
      rfl
    rw [this, map_zero]
  have e := tendsto_nhds_unique hGl hz
  rwa [(mem_hardyL2_iff_sphereCauchy (g := g)).1.1 hg] at e

/-- **[BDKDE05b, Proposition 4.2]** on the ball, `n ≥ 3`: `h ∈ H²` iff its Cauchy integral and its
Poisson transform coincide in `B`. -/
theorem mem_hardyL2_iff_cauchyTransform_eq_ballPoissonL2 (hn : 3 ≤ n) (h : CliffordSphereL2 n) :
    h ∈ hardyL2 n ↔ ∀ x : EuclideanPoint n, euclideanNorm x < 1 →
      cauchyTransform n h x = ballPoissonL2 n h x := by
  have hC : ∀ x : EuclideanPoint n, euclideanNorm x < 1 →
      cauchyTransform n h x = cauchyTransform n (hardyProjection n h) x := fun x hx => by
    rw [← cauchyTransform_sphereCauchyPlus hn h hx, sphereCauchyPlus_eq_hardyProjection]
  constructor
  · intro hh x hx
    rw [ballPoissonL2_eq hn h hx, hardyProjection_spherePositionL2_of_mem hh,
      ← zero_smul ℝ (0 : CliffordSphereL2 n), cauchyTransform_smul_class, zero_smul, mul_zero,
      sub_zero, hardyProjection_of_mem hh]
  · intro H
    set g := hardyProjection n (spherePositionL2 n h)
    have hg : g ∈ hardyL2 n := Submodule.starProjection_apply_mem _ _
    have hxg : ∀ x : EuclideanPoint n, euclideanNorm x < 1 → ιₙ x * cauchyTransform n g x = 0 :=
      fun x hx => by
        have e := H x hx
        rw [ballPoissonL2_eq hn h hx, hC x hx] at e
        exact sub_eq_self.1 e.symm
    have g0 : g = 0 := eq_zero_of_cauchyTransform_eq_zero hn hg fun x hx0 hx => by
      have e := congrArg (ιₙ x * ·) (hxg x hx)
      simp only [mul_zero, ← mul_assoc, ι_mul_ι_self_eq_neg_normSq, smul_mul_assoc, one_mul] at e
      have hs : euclideanNormSq x ≠ 0 := by
        exact fun e0 => hx0 (euclideanNormSq_eq_zero_iff.1 e0)
      exact (smul_eq_zero.1 e).resolve_left (neg_ne_zero.2 hs)
    have hperp : spherePositionL2 n h ∈ (hardyL2 n)ᗮ := by
      rw [← Submodule.starProjection_apply_eq_zero_iff]
      have : hardyProjection n (spherePositionL2 n h) = 0 := g0
      rw [hardyProjection] at this
      exact this
    rw [(orthogonal_hardyL2_eq_map_spherePosition (n := n)).1] at hperp
    obtain ⟨k, hk, hkh⟩ := hperp
    have : k = h := (spherePositionL2 n).injective hkh
    exact this ▸ hk

/-! ## Examples 4.5–4.7: the Cauchy integral as a sum of conjugate harmonics -/

/-- **[BDKDE05b, Examples 4.5, 4.7]**, `n ≥ 3`: in the ball,
`C[f] = ½P[f] + ½P[H f] = ½P[f] + ½Q[f]` for every `f ∈ L²`, and
`C[½f + ½H f] = C[f]`. -/
theorem cauchyTransform_eq_half_ballPoissonL2 (hn : 3 ≤ n) (f : CliffordSphereL2 n)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    cauchyTransform n f x =
        (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballPoissonL2 n (sphereHilbert n f) x ∧
      cauchyTransform n f x =
        (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballConjPoissonL2 n f x ∧
      cauchyTransform n ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • sphereHilbert n f) x =
        cauchyTransform n f x := by
  have hQ : cauchyTransform n f x =
      (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballConjPoissonL2 n f x := by
    rw [ballPoissonL2_eq hn f hx, ballConjPoissonL2_eq hn f hx,
      ← cauchyTransform_sphereCauchyPlus hn f hx, sphereCauchyPlus_eq_hardyProjection]
    module
  refine ⟨by rw [ballPoissonL2_sphereHilbert hn f hx]; exact hQ, hQ, ?_⟩
  rw [← sphereCauchyPlus_apply, cauchyTransform_sphereCauchyPlus hn f hx]

/-- **[BDKDE05b, Example 4.7], p. 9**: the Cauchy integral of the ball in the form (4.1),
`C[f](x) = (1/a_n) ∫ (x − ξ)/|x − ξ|ⁿ ξ f(ξ) dS(ξ)`, since `(x − ξ)ξ = 1 + xξ` on the sphere. -/
theorem cauchyTransform_eq_sphereIntegral_sub_mul (f : CliffordSphereL2 n) (x : EuclideanPoint n) :
    cauchyTransform n f x = sphereIntegral fun ξ : unitSphere n =>
      (((sphereMeasure n).real Set.univ * euclideanNorm (x - 𝔢 ξ) ^ n)⁻¹ •
        (ιₙ (x - 𝔢 ξ) * ιₙ (𝔢 ξ))) * sphereL2Clifford f ξ := by
  rw [cauchyTransform]
  congr 1
  funext ξ
  rw [ι_sub_mul_ι_of_normSq_eq_one (euclideanNormSq_euclideanSpaceEquiv ξ), norm_symm_sub_eq,
    euclideanNorm_sub_comm]

/-- **The kernels of Example 4.7**: `½ P(x, ξ) + ½ Q(x, ξ) = (1 + xξ)/|x − ξ|ⁿ`, with
`P = (1 − |x|²)/|x − ξ|ⁿ`, `Q = (1 + |x|² + 2xξ)/|x − ξ|ⁿ` (without `1/a_n`). -/
theorem half_poisson_add_half_conjPoisson_kernel (x ξ : EuclideanPoint n) :
    (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
        ((1 - euclideanNormSq x) / euclideanNorm (x - ξ) ^ n) +
      (1 / 2 : ℝ) • ((euclideanNorm (x - ξ) ^ n)⁻¹ • (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ξ))) =
      (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 + ιₙ x * ιₙ ξ) := by
  rw [ι_mul_ι_self_eq_neg_normSq, Algebra.algebraMap_eq_smul_one, div_eq_mul_inv]
  module

/-- **The decomposition of `Q`** [BDKDE05, §2.2]: for `|ξ| = 1`,
`(1 + |x|² + 2xξ)/|x − ξ|ⁿ = 1/|x − ξ|^{n−2} + 2 x ∧ ξ/|x − ξ|ⁿ`. -/
theorem conjPoisson_kernel_eq_add_wedge {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1)
    (x : EuclideanPoint n) (hx : x ≠ ξ) :
    (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ξ)) =
      (euclideanNorm (x - ξ) ^ (n - 2 : ℤ))⁻¹ • (1 : EuclideanCliffordAlgebra n) +
        (2 / euclideanNorm (x - ξ) ^ n) • cliffordOuter (ιₙ x) (ιₙ ξ) := by
  have hpos : 0 < euclideanNorm (x - ξ) := euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hx)
  have h2 : euclideanNormSq (x - ξ) =
      euclideanNormSq x - 2 * ∑ i, x i * ξ i + euclideanNormSq ξ := by
    simp only [euclideanNormSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsq : euclideanNorm (x - ξ) ^ 2 = 1 + euclideanNormSq x - 2 * ∑ i, x i * ξ i := by
    rw [sq_euclideanNorm, h2, hξ]; ring
  have hxy : ιₙ x * ιₙ ξ = algebraMap ℝ _ (-∑ i, x i * ξ i) + cliffordOuter (ιₙ x) (ιₙ ξ) := by
    rw [cliffordOuter_ι_ι, ← wedgeBivector, ι_mul_ι_eq_wedgeBivector, map_neg, dotProduct]
    abel
  rw [ι_mul_ι_self_eq_neg_normSq, hxy, Algebra.algebraMap_eq_smul_one]
  have hz : euclideanNorm (x - ξ) ^ (n : ℤ) = euclideanNorm (x - ξ) ^ (n - 2 : ℤ) *
      euclideanNorm (x - ξ) ^ 2 := by
    rw [← zpow_natCast _ 2, ← zpow_add₀ hpos.ne']; congr 1; push_cast; ring
  have hz' : euclideanNorm (x - ξ) ^ n = euclideanNorm (x - ξ) ^ (n - 2 : ℤ) *
      (1 + euclideanNormSq x - 2 * ∑ i, x i * ξ i) := by
    rw [← zpow_natCast, hz, hsq]
  rw [hz']
  have hne : euclideanNorm (x - ξ) ^ (n - 2 : ℤ) ≠ 0 := (zpow_pos hpos _).ne'
  have hne2 : 1 + euclideanNormSq x - 2 * ∑ i, x i * ξ i ≠ 0 := by
    rw [← hsq]; positivity
  simp only [smul_add, smul_sub, smul_smul, neg_smul]
  rw [div_eq_mul_inv]
  match_scalars
  · field_simp; ring
  · field_simp

/-- **[BDKDE05, §2.2], p. 2**: the conjugate of the Cauchy kernel
`C(η, x) = (1 + ηx)/|η − x|ⁿ` is `½P(x, η) + ½Q(x, η)` (without `1/a_n`). -/
theorem cliffordConj_cauchyKernel_eq_half_poisson (x η : EuclideanPoint n) :
    cliffordConj ((euclideanNorm (η - x) ^ n)⁻¹ • (1 + ιₙ η * ιₙ x)) =
      (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
          ((1 - euclideanNormSq x) / euclideanNorm (x - η) ^ n) +
        (1 / 2 : ℝ) • ((euclideanNorm (x - η) ^ n)⁻¹ •
          (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ η))) := by
  rw [cliffordConj_szegoKernel, half_poisson_add_half_conjPoisson_kernel]

/-! ## The `K`-transform of the sphere is the Hilbert transform -/

/-- `ζ` maps `H²` onto `H²ᗮ`, and squares to `−1`: the hypotheses of `reflectionOperator`. -/
theorem spherePositionL2_hypotheses :
    (∀ f, spherePositionL2 n (spherePositionL2 n f) = -f) ∧
      (hardyL2 n).map ((spherePositionL2 n).toLinearEquiv :
        CliffordSphereL2 n →ₗ[ℝ] CliffordSphereL2 n) = (hardyL2 n)ᗮ :=
  ⟨spherePositionL2_spherePositionL2, orthogonal_hardyL2_eq_map_spherePosition.1.symm⟩

/-- **On the sphere `K = H`** [BDKDE05b, p. 8], `K f = P f + ζ P[ζ f]`. -/
theorem reflectionOperator_hardyL2_eq_sphereHilbert :
    reflectionOperator (hardyL2 n) (spherePositionL2 n) = sphereHilbert n := by
  ext f : 1
  rw [reflectionOperator_apply, (spherePosition_decomposition f).2.2.1]
  rfl

/-- **`H* = N H N = H` on the sphere** [BDKDE05b, p. 8]: `ζ H[ζ f] = H f`, with `H* = H`. -/
theorem spherePositionL2_sphereHilbert_spherePositionL2 (f : CliffordSphereL2 n) :
    spherePositionL2 n (sphereHilbert n (spherePositionL2 n f)) = sphereHilbert n f ∧
      IsSelfAdjoint (sphereHilbert n) := by
  refine ⟨?_, isSelfAdjoint_sphereHilbert⟩
  rw [(spherePosition_decomposition (spherePositionL2 n f)).2.2.1,
    (spherePosition_decomposition f).2.2.1, spherePositionL2_spherePositionL2, map_neg, map_add,
    spherePositionL2_spherePositionL2, add_comm]
  abel

/-- **`(1 + H)/2 = P`, idempotent onto `H²`**: `H` is Hilbert-like [BDKDE05b, Example 4.5]. -/
theorem sphereHilbert_isHilbertLike :
    IsIdempotentElem ((1 / 2 : ℝ) • (1 + sphereHilbert n)) ∧
      LinearMap.range (((1 / 2 : ℝ) • (1 + sphereHilbert n) : CliffordSphereL2 n →L[ℝ] _) :
        CliffordSphereL2 n →ₗ[ℝ] _) = hardyL2 n := by
  have h : (1 / 2 : ℝ) • (1 + sphereHilbert n) = hardyProjection n := by
    rw [← sphereCauchyPlus_eq]; rfl
  rw [h]
  exact ⟨Submodule.isIdempotentElem_starProjection (hardyL2 n), Submodule.range_starProjection _⟩

/-! ## The interior and exterior `D`-transforms -/

variable (n) in
/-- The multipliers of the exterior `D`-transform of [BDKDE05b, Definition 5.7]: `0` on `M₀`,
`−1` on `M_k`, `k ≥ 1`, `(n + j − 1)/(j + 1)` on `ω M_j`. -/
def sphereExteriorDCoeff : ℕ ⊕ ℕ → ℝ
  | .inl 0 => 0
  | .inl (_ + 1) => -1
  | .inr j => ((n : ℝ) + j - 1) / ((j : ℝ) + 1)

variable (n) in
/-- **The exterior `D`-transform** [BDKDE05b, Definition 5.7]
`D^ext[f] = ∑_{k≥1} −P_k[f] + ((m + k − 1)/k) Q_{k−1}[f]`, `m + 1 = n`: [BDeS09]'s exterior Hilbert
transform without its term `−P₀[f]`. -/
def sphereExteriorDTransform (f : CliffordSphereL2 n) : CliffordSphereL2 n :=
  sphereMultiplierL2 (sphereExteriorDCoeff n) f

theorem abs_sphereExteriorDCoeff_le (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) :
    |sphereExteriorDCoeff n i| ≤ n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rcases i with (_ | k) | j
  · simp only [sphereExteriorDCoeff, abs_zero]; linarith
  · simp only [sphereExteriorDCoeff, abs_neg, abs_one]; linarith
  · have := abs_sphereExteriorHilbertCoeff_le hn (.inr j)
    simpa [sphereExteriorHilbertCoeff, sphereExteriorDCoeff] using this

/-- **[BDKDE05b, Definition 5.7]**: `D^ext[f] = ∑_{k≥1} −P_k[f] + ∑ⱼ ((n + j − 1)/(j + 1)) Q_j[f]`,
`n ≥ 2`. -/
theorem hasSum_sphereExteriorDTransform (hn : 2 ≤ n) (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => (if k = 0 then (0 : ℝ) else -1) •
        (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun j : ℕ => (((n : ℝ) + j - 1) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece n (.inr j)).starProjection f) i)
      (sphereExteriorDTransform n f) := by
  unfold sphereExteriorDTransform
  convert hasSum_sphereMultiplierL2 (abs_sphereExteriorDCoeff_le hn) f using 1
  funext i
  rcases i with (_ | k) | j <;> simp [sphereExteriorDCoeff]

/-- **[BDKDE05b, Proposition 5.8]**: `D^ext` is a bounded, linear, self-adjoint operator on `L²`,
`‖D^ext f‖ ≤ n ‖f‖`, `n ≥ 2`. -/
theorem sphereExteriorDTransform_bounded_selfAdjoint (hn : 2 ≤ n) :
    (∀ f g : CliffordSphereL2 n, sphereExteriorDTransform n (f + g) =
      sphereExteriorDTransform n f + sphereExteriorDTransform n g) ∧
    (∀ (c : ℝ) (f : CliffordSphereL2 n), sphereExteriorDTransform n (c • f) =
      c • sphereExteriorDTransform n f) ∧
    (∀ f : CliffordSphereL2 n, ‖sphereExteriorDTransform n f‖ ≤ n * ‖f‖) ∧
    (∀ f g : CliffordSphereL2 n,
      inner ℝ (sphereExteriorDTransform n f) g = inner ℝ f (sphereExteriorDTransform n g)) :=
  sphereMultiplierL2_bounded_selfAdjoint (abs_sphereExteriorDCoeff_le hn)

/-- **[BDKDE05b, §5], p. 13**: the `D`-transforms of a constant are zero, `n ≥ 2`. -/
theorem sphereDTransforms_const (hn : 2 ≤ n) (a : EuclideanCliffordAlgebra n) :
    sphereInteriorHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) = 0 ∧
      sphereExteriorDTransform n (sphereRestrictL2 n (CliffordPolynomial.ofClifford a)) = 0 := by
  refine ⟨sphereInteriorHilbert_const hn a, ?_⟩
  rw [sphereExteriorDTransform, sphereMultiplierL2_of_mem (abs_sphereExteriorDCoeff_le hn)
    (j := .inl 0) (sphereRestrictL2_ofClifford_mem a)]
  simp [sphereExteriorDCoeff]

/-- **[BDKDE05b, §5], p. 13**: `D^int + D^ext = (m − 1) ∑_{k≥1} [−P_k/(m + k − 1) + Q_{k−1}/k]`,
`m + 1 = n ≥ 2`. -/
theorem hasSum_sphereInteriorHilbert_add_sphereExteriorDTransform (hn : 2 ≤ n)
    (f : CliffordSphereL2 n) :
    HasSum (fun i : ℕ ⊕ ℕ => Sum.elim
      (fun k : ℕ => (((n : ℝ) - 2) * (if k = 0 then (0 : ℝ) else -(1 / ((n : ℝ) + k - 2)))) •
        (sphericalDiracPiece n (.inl k)).starProjection f)
      (fun j : ℕ => (((n : ℝ) - 2) / ((j : ℝ) + 1)) •
        (sphericalDiracPiece n (.inr j)).starProjection f) i)
      (sphereInteriorHilbert n f + sphereExteriorDTransform n f) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  convert (hasSum_sphereInteriorHilbert hn f).add (hasSum_sphereExteriorDTransform hn f) using 1
  funext i
  rcases i with (_ | k) | j
  · simp
  · simp only [Sum.elim_inl, Nat.succ_ne_zero, ite_false, ← add_smul]
    congr 1
    have : (0 : ℝ) < (n : ℝ) + ((k + 1 : ℕ) : ℝ) - 2 := by push_cast; linarith
    field_simp
    push_cast
    ring
  · simp only [Sum.elim_inr]
    rw [← neg_one_smul ℝ ((sphericalDiracPiece n (.inr j)).starProjection f), ← add_smul]
    congr 1
    have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    field_simp
    ring

/-- **For `m = 1` (`n = 2`) the exterior `D`-transform is minus the interior one**:
`D^ext = −D^int`, both `∑_{k≥1} ∓(P_k − Q_{k−1})`. -/
theorem sphereExteriorDTransform_two (f : CliffordSphereL2 2) :
    sphereExteriorDTransform 2 f = -sphereInteriorHilbert 2 f := by
  have hc : sphereExteriorDCoeff 2 = fun i => -sphereInteriorHilbertCoeff 2 i := by
    funext i
    rcases i with (_ | k) | j
    · simp [sphereExteriorDCoeff, sphereInteriorHilbertCoeff]
    · simp only [sphereExteriorDCoeff, sphereInteriorHilbertCoeff]
      push_cast
      rw [show (2 : ℝ) + (k + 1) - 2 = k + 1 by ring, div_self (by positivity)]
    · simp only [sphereExteriorDCoeff, sphereInteriorHilbertCoeff]
      push_cast
      rw [show (2 : ℝ) + j - 1 = j + 1 by ring, div_self (by positivity), neg_neg]
  rw [sphereExteriorDTransform, sphereInteriorHilbert, sphereMultiplierL2, sphereMultiplierL2, hc,
    ← tsum_neg]
  simp only [neg_smul]

/-- **The `D`-transforms differ in every dimension**, `n ≥ 2`: on `ω`, `D^int ω = −ω` while
`D^ext ω = (n − 1) ω`. -/
theorem sphereInteriorHilbert_ne_sphereExteriorDTransform (hn : 2 ≤ n) :
    sphereInteriorHilbert n (spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)))
      ≠ sphereExteriorDTransform n
        (spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))) := by
  set w := spherePositionL2 n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))
  have hw : w ≠ 0 := fun h =>
    sphereRestrictL2_one_ne_zero (by omega) ((spherePositionL2 n).map_eq_zero_iff.1 h)
  rw [sphereInteriorHilbert, sphereExteriorDTransform,
    sphereMultiplierL2_of_mem (abs_sphereInteriorHilbertCoeff_le hn) spherePositionL2_one_mem,
    sphereMultiplierL2_of_mem (abs_sphereExteriorDCoeff_le hn) spherePositionL2_one_mem]
  simp only [sphereInteriorHilbertCoeff, sphereExteriorDCoeff, CharP.cast_eq_zero, add_zero,
    zero_add, div_one]
  intro h
  have : ((n : ℝ) - 1 + 1) • w = 0 := by rw [add_smul, one_smul, ← h]; simp [w]
  have hn' : (n : ℝ) - 1 + 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact hw ((smul_eq_zero.1 this).resolve_left hn')

/-- **[BDKDE05b, §5], p. 13**, as printed: "for `m = 1` the interior and exterior `D`-transforms
coincide" fails, `D^ext = −D^int` there (`sphereExteriorDTransform_two`). -/
theorem not_sphereInteriorHilbert_eq_sphereExteriorDTransform_two_printed :
    ¬ ∀ f : CliffordSphereL2 2, sphereInteriorHilbert 2 f = sphereExteriorDTransform 2 f :=
  fun h => sphereInteriorHilbert_ne_sphereExteriorDTransform le_rfl (h _)

/-- **The `D`-transforms do not square to the identity, and `D^int ≠ H`** [BDKDE05b, §§5–6],
`n ≥ 2`: on `1`, `(D^int)²[1] = (D^ext)²[1] = 0` and `D^int[1] = 0`, while `H[1] = 1 ≠ 0`. -/
theorem sphereDTransforms_not_involutive (hn : 2 ≤ n) :
    sphereInteriorHilbert n (sphereInteriorHilbert n
        (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))) ≠
        sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) ∧
      sphereExteriorDTransform n (sphereExteriorDTransform n
        (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1))) ≠
        sphereRestrictL2 n (CliffordPolynomial.ofClifford 1) ∧
      sphereInteriorHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) ≠
        sphereHilbert n (sphereRestrictL2 n (CliffordPolynomial.ofClifford 1)) := by
  have h1 := sphereRestrictL2_one_ne_zero (n := n) (by omega)
  obtain ⟨hi, he⟩ := sphereDTransforms_const hn 1
  have hlin := (sphereInteriorHilbert_bounded_selfAdjoint hn).2.1 0 0
  have hlin' := (sphereExteriorDTransform_bounded_selfAdjoint hn).2.1 0 0
  simp only [zero_smul] at hlin hlin'
  refine ⟨?_, ?_, ?_⟩
  · rw [hi, hlin]; exact h1.symm
  · rw [he, hlin']; exact h1.symm
  · rw [hi, (sphereHilbert_one_normal rfl).2.1]; exact h1.symm

/-! ## The `D^int`-conjugate Poisson kernel `Q̃` -/

/-- **`Q̃ ≠ Q`** [BDKDE05b, §6, p. 14]: the `D^int`-conjugate Poisson kernel `Q̃` (`ballConjPoisson`,
a bivector) is not the `H`-conjugate kernel `Q = (1 + |x|² + 2xξ)/|x − ξ|ⁿ`, whose scalar part
`1/|x − ξ|^{n−2}` does not vanish; so `½P + ½Q̃` is not the (conjugated) Cauchy kernel
`(1 + xξ)/|x − ξ|ⁿ = ½P + ½Q`. -/
theorem ballConjPoisson_ne_kernel {ξ : EuclideanPoint n} (hξ : euclideanNormSq ξ = 1)
    {x : EuclideanPoint n} (hx : euclideanNormSq x < 1) :
    ballConjPoisson x ξ ≠
        (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ξ)) ∧
      (1 / 2 : ℝ) • algebraMap ℝ (EuclideanCliffordAlgebra n)
          ((1 - euclideanNormSq x) / euclideanNorm (x - ξ) ^ n) +
        (1 / 2 : ℝ) • ballConjPoisson x ξ ≠ (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 + ιₙ x * ιₙ ξ) := by
  have hxξ : x ≠ ξ := fun h => by rw [h, hξ] at hx; exact lt_irrefl _ hx
  have hne : ballConjPoisson x ξ ≠
      (euclideanNorm (x - ξ) ^ n)⁻¹ • (1 - ιₙ x * ιₙ x + (2 : ℝ) • (ιₙ x * ιₙ ξ)) := by
    rw [conjPoisson_kernel_eq_add_wedge hξ x hxξ]
    intro h
    set W := cliffordOuter (ιₙ x) (ιₙ ξ)
    have hW : W ∈ euclideanGrade n 2 := cliffordOuter_mem_euclideanGrade (p := 1) (q := 1)
      (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ x)
      (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ ξ)
    set c : ℝ := (euclideanNorm (x - ξ) ^ (n - 2 : ℤ))⁻¹
    have hc : c ≠ 0 := inv_ne_zero (zpow_pos (euclideanNorm_pos_of_ne_zero (sub_ne_zero.2 hxξ)) _).ne'
    have h2 : c • (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 2 := by
      have : c • (1 : EuclideanCliffordAlgebra n) =
          ballConjPoisson x ξ - (2 / euclideanNorm (x - ξ) ^ n) • W := by rw [h]; abel
      rw [this]
      exact Submodule.sub_mem _ (ballConjPoisson_mem_euclideanGrade x ξ)
        (Submodule.smul_mem _ _ hW)
    have h0 : c • (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 0 := by
      rw [euclideanGrade_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have := eq_zero_of_mem_euclideanGrade_of_mem (by norm_num : (0 : ℕ) ≠ 2) h0 h2
    exact one_ne_zero ((smul_eq_zero.1 this).resolve_left hc)
  refine ⟨hne, fun h => hne ?_⟩
  have h' := (half_poisson_add_half_conjPoisson_kernel x ξ).trans h.symm
  exact (smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) (add_left_cancel h')).symm

variable (n) in
/-- The primitive printed in [BDKDE05b, Example 5.3], `F(0, t) = 0`,
`∂_r F = r^{(m+1)/2}/(1 − 2rt + r²)^{(m+1)/2}`, `m + 1 = n`. -/
def conjPoissonPrimitivePrinted (r t : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..r, ρ ^ ((n : ℝ) / 2) / conjPoissonA ρ t ^ ((n : ℝ) / 2)

/-- **The printed `Q̃` fails** [BDKDE05b, Example 5.3, p. 11, and §6, p. 14]: with the printed
`∂_r F = r^{(m+1)/2}/(1 − 2r⟨ω, η⟩ + r²)^{(m+1)/2}`, the kernel
`(2/|rω − η|^{m+1} − ((m − 1)/r^m) F(r, ⟨ω, η⟩)) rω ∧ η` is not the harmonic complement `Q̃` of
the Poisson kernel; the correct `∂_r F = r^{m−1}/(…)^{(m+1)/2}` gives `Q̃`
(`ballConjPoisson_eq`). Counterexample: `m = 2`, `x = ½e₁`, `η = e₂`, where
`∫₀^{1/2} ρ^{3/2}/(1 + ρ²)^{3/2} dρ < ∫₀^{1/2} ρ/(1 + ρ²)^{3/2} dρ`. -/
theorem not_ballConjPoisson_printed :
    ¬ ∀ n : ℕ, 2 ≤ n → ∀ x y : EuclideanPoint n, x ≠ 0 → euclideanNormSq x < 1 →
      euclideanNormSq y = 1 →
      ballConjPoisson x y =
        (2 / euclideanNorm (y - x) ^ n - ((n : ℝ) - 2) / euclideanNorm x ^ (n - 1) *
          conjPoissonPrimitivePrinted n (euclideanNorm x)
            ((∑ i, x i * y i) / euclideanNorm x)) •
        cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm n) x)
          (CliffordAlgebra.ι (euclideanQuadraticForm n) y) := by
  intro H
  set x : EuclideanPoint 3 := fun i => if i = 0 then 1 / 2 else 0 with hxdef
  set y : EuclideanPoint 3 := fun i => if i = 1 then 1 else 0 with hydef
  have hx2 : euclideanNormSq x = 1 / 4 := by
    simp [euclideanNormSq, hxdef]; norm_num
  have hy2 : euclideanNormSq y = 1 := by simp [euclideanNormSq, hydef]
  have hxy : ∑ i, x i * y i = 0 := by simp [hxdef, hydef]
  have hx0 : x ≠ 0 := fun h => by
    have := congrFun h 0; simp [hxdef] at this
  have hxn : euclideanNorm x = 1 / 2 := by
    rw [euclideanNorm, hx2, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hx1 : euclideanNormSq x < 1 := by rw [hx2]; norm_num
  have h1 := H 3 (by norm_num) x y hx0 hx1 hy2
  rw [ballConjPoisson_eq (by norm_num) hx0 hx1 hy2] at h1
  set W := cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm 3) x)
    (CliffordAlgebra.ι (euclideanQuadraticForm 3) y)
  have hW : W ≠ 0 := by
    have hWe : W = CliffordAlgebra.ι (euclideanQuadraticForm 3) x *
        CliffordAlgebra.ι (euclideanQuadraticForm 3) y := by
      have hs := ι_mul_ι_add_ι_mul_ι x y
      rw [show dotProduct x y = 0 from hxy, mul_zero, map_zero] at hs
      change cliffordOuter _ _ = _
      rw [cliffordOuter_ι_ι, eq_neg_of_add_eq_zero_right hs]
      module
    intro h0
    have := congrArg (· * CliffordAlgebra.ι (euclideanQuadraticForm 3) y) h0
    simp only [zero_mul, hWe, mul_assoc, ι_mul_ι_self_eq_neg_normSq, hy2, neg_smul, one_smul,
      mul_neg, mul_one, neg_eq_zero] at this
    have h2 := congrArg (· * CliffordAlgebra.ι (euclideanQuadraticForm 3) x) this
    simp only [zero_mul, ι_mul_ι_self_eq_neg_normSq, hx2] at h2
    have h3 := congrArg (fun a => euclideanCliffordCoordinateEquiv 3 a ∅) h2
    simp only [map_zero, Pi.zero_apply, map_smul, Pi.smul_apply, smul_eq_mul] at h3
    rw [← map_one (algebraMap ℝ (EuclideanCliffordAlgebra 3)),
      euclideanCliffordCoordinateEquiv_algebraMap_empty] at h3
    norm_num at h3
  have hcoef := smul_left_injective ℝ hW h1
  rw [hxn, hxy, zero_div] at hcoef
  have hF : conjPoissonPrimitive 3 (1 / 2) 0 = conjPoissonPrimitivePrinted 3 (1 / 2) 0 := by
    have h' := sub_right_injective hcoef
    have hc : (((3 : ℕ) : ℝ) - 2) / (1 / 2 : ℝ) ^ (3 - 1) ≠ 0 := by norm_num
    exact mul_left_cancel₀ hc h'
  have hA : ∀ ρ : ℝ, 0 < conjPoissonA ρ 0 := fun ρ => conjPoissonA_pos (by norm_num) ρ
  have hlt : conjPoissonPrimitivePrinted 3 (1 / 2) 0 < conjPoissonPrimitive 3 (1 / 2) 0 := by
    rw [conjPoissonPrimitivePrinted, conjPoissonPrimitive]
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      (by norm_num) ?_ ?_ ?_ ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
    · refine ContinuousOn.div ?_ (continuous_conjPoissonA_rpow (by norm_num) _).continuousOn
        fun ρ _ => (Real.rpow_pos_of_pos (hA ρ) _).ne'
      exact fun ρ hρ => (Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))).continuousWithinAt
    · refine ContinuousOn.div (continuous_pow _).continuousOn
        (continuous_conjPoissonA_rpow (by norm_num) _).continuousOn
        fun ρ _ => (Real.rpow_pos_of_pos (hA ρ) _).ne'
    · intro ρ hρ
      have hρ0 : 0 < ρ := hρ.1
      have hρ1 : ρ ≤ 1 / 2 := hρ.2
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_pos_of_pos (hA ρ) _).le
      have := Real.rpow_le_rpow_of_exponent_ge hρ0 (by linarith)
        (show (1 : ℝ) ≤ ((3 : ℕ) : ℝ) / 2 by norm_num)
      simpa using this
    · refine div_lt_div_of_pos_right ?_ (Real.rpow_pos_of_pos (hA _) _)
      have := Real.rpow_lt_rpow_of_exponent_gt (x := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
        (show (1 : ℝ) < ((3 : ℕ) : ℝ) / 2 by norm_num)
      simpa using this
  linarith

/-! ## Real-valued data: `P[f]` is real and `Q[f]` a para-bivector -/

/-- The coordinate `e_A` of a `p`-vector vanishes unless `|A| = p`. -/
theorem coord_eq_zero_of_mem_euclideanGrade {a : EuclideanCliffordAlgebra n} {p : ℕ}
    (ha : a ∈ euclideanGrade n p) {A : Finset (Fin n)} (hA : A.card ≠ p) : 𝔈 a A = 0 :=
  repr_eq_zero_of_mem_euclideanGrade ha hA

/-- **[BDKDE05b, Example 4.6], p. 8**: for a real-valued `f`, `P[f]` is real-valued (its
coordinates `e_A`, `A ≠ ∅`, vanish) and `Q[f] = P[H f] = P[K f]` is a para-bivector (its
coordinates `e_A` vanish unless `|A| ∈ {0, 2}`), in the ball. -/
theorem ballPoissonL2_conjPoisson_grades {f : CliffordSphereL2 n}
    (hf : ∀ᵐ ζ ∂sphereMeasure n, sphereL2Clifford f ζ ∈ euclideanGrade n 0)
    {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    (∀ A : Finset (Fin n), A.card ≠ 0 → 𝔈 (ballPoissonL2 n f x) A = 0) ∧
      ∀ A : Finset (Fin n), A.card ≠ 0 → A.card ≠ 2 → 𝔈 (ballConjPoissonL2 n f x) A = 0 := by
  have hreal : ∀ ζ, sphereL2Clifford f ζ ∈ euclideanGrade n 0 →
      ∃ t : ℝ, sphereL2Clifford f ζ = t • 1 := fun ζ h => by
    rw [euclideanGrade_zero, Submodule.mem_span_singleton] at h
    obtain ⟨t, ht⟩ := h
    exact ⟨t, ht.symm⟩
  have h1 : (1 : EuclideanCliffordAlgebra n) ∈ euclideanGrade n 0 := by
    rw [euclideanGrade_zero]; exact Submodule.subset_span rfl
  refine ⟨fun A hA => coord_sphereIntegral_eq_zero (hf.mono fun ζ hζ => ?_),
    fun A hA0 hA2 => coord_sphereIntegral_eq_zero (hf.mono fun ζ hζ => ?_)⟩
  · obtain ⟨t, ht⟩ := hreal ζ hζ
    rw [ht, mul_smul_comm, mul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
    exact coord_eq_zero_of_mem_euclideanGrade (Submodule.smul_mem _ _ h1) hA
  · obtain ⟨t, ht⟩ := hreal ζ hζ
    have hxζ : x ≠ 𝔢 ζ := fun h => by
      rw [h, euclideanNorm, euclideanNormSq_euclideanSpaceEquiv, Real.sqrt_one] at hx
      exact lt_irrefl _ hx
    have hk := conjPoisson_kernel_eq_add_wedge (euclideanNormSq_euclideanSpaceEquiv ζ) x hxζ
    have hW : cliffordOuter (ιₙ x) (ιₙ (𝔢 ζ)) ∈ euclideanGrade n 2 :=
      cliffordOuter_mem_euclideanGrade (p := 1) (q := 1)
        (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ x)
        (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ _)
    rw [ht, mul_smul_comm, mul_one, mul_inv, ← smul_smul, euclideanNorm_sub_comm, hk,
      map_smul, map_smul, map_add, map_smul, map_smul]
    simp only [Pi.smul_apply, Pi.add_apply, coord_eq_zero_of_mem_euclideanGrade h1 hA0,
      coord_eq_zero_of_mem_euclideanGrade hW hA2, smul_zero, add_zero]

/-! ## The outer spherical monogenics -/

/-- **[BDKDE05b, §2], p. 4**, corrected: the restriction to the sphere of
`Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` is `−ω P_k(ω)`, since `ω̄ = −ω`. -/
theorem outerSphericalMonogenic_restrict (P : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (k : ℕ) {ω : EuclideanPoint n} (hω : euclideanNorm ω = 1) :
    (euclideanNorm ω ^ (n + 2 * k))⁻¹ • (cliffordConj (ιₙ ω) * P ω) = -(ιₙ ω * P ω) := by
  rw [hω, one_pow, inv_one, one_smul, cliffordConj_ι, neg_mul]

/-- **[BDKDE05b, §2], p. 4**, as printed: the restriction `Q_k(ω) = ω P_k(ω)` of
`Q_k(x) = x̄ P_k(x)/|x|^{m+2k}` fails already for `k = 0`, `P₀ = 1`, `n = 1`: it would give
`−e₁ = e₁`. -/
theorem not_outerSphericalMonogenic_restrict_printed :
    ¬ ∀ n k : ℕ, ∀ P ∈ homogeneousMonogenicSubmodule n k, ∀ ω : EuclideanPoint n,
      euclideanNorm ω = 1 →
      (euclideanNorm ω ^ (n + 2 * k))⁻¹ •
          (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) ω) *
            cliffordPolynomialRealize n P ω) =
        CliffordAlgebra.ι (euclideanQuadraticForm n) ω * cliffordPolynomialRealize n P ω := by
  intro H
  have hmem : CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra 1) ∈
      homogeneousMonogenicSubmodule 1 0 :=
    (mem_homogeneousMonogenicSubmodule _).2
      ⟨CliffordPolynomial.ofClifford_mem_degree_zero 1, polynomialDirac_ofClifford 1⟩
  set ω : EuclideanPoint 1 := fun _ => 1
  have hω : euclideanNorm ω = 1 := by simp [ω, euclideanNorm, euclideanNormSq]
  have h := H 1 0 _ hmem ω hω
  rw [outerSphericalMonogenic_restrict _ 0 hω] at h
  have h2 : (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm 1) ω *
      cliffordPolynomialRealize 1 (CliffordPolynomial.ofClifford 1) ω) = 0 := by
    rw [two_smul]; nth_rw 1 [← h]; abel
  have hr : cliffordPolynomialRealize 1 (CliffordPolynomial.ofClifford
      (1 : EuclideanCliffordAlgebra 1)) ω = 1 := by
    simp [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul]
  rw [hr, mul_one] at h2
  have h3 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have h4 := congrArg (· * CliffordAlgebra.ι (euclideanQuadraticForm 1) ω) h3
  simp only [zero_mul, ι_mul_ι_self_eq_neg_normSq] at h4
  have hn : euclideanNormSq ω = 1 := by rw [← sq_euclideanNorm, hω, one_pow]
  rw [hn, neg_smul, one_smul, neg_eq_zero] at h4
  exact one_ne_zero h4

/-! ## The calculations of Example 5.3, term by term -/

/-- **[BDKDE05b, Example 5.3], p. 12**: on `H_{k+1} = M_{k+1} ⊕ x M_k` the spherical Dirac operator is
`−(k + 1)` on `M_{k+1}` and `k + n − 1` on `x M_k`, the spherical-monogenic parts are
`P_{k+1} = ((k + n − 1) − Γ)/(2k + n) S` and `Q_k = ((k + 1) + Γ)/(2k + n) S`, and the boundary value
of the harmonic complement is `−Γ S/(n + k − 1) = ((k + 1)/(n + k − 1)) P_{k+1} − Q_k`, `n ≥ 1`. -/
theorem polynomialAngular_harmonic_decomposition (hn : 0 < n) {k : ℕ} {A B : CliffordPolynomial n}
    (hA : A ∈ homogeneousMonogenicSubmodule n (k + 1))
    (hB : B ∈ homogeneousMonogenicSubmodule n k) :
    polynomialAngular A = -((k : ℝ) + 1) • A ∧
      polynomialAngular (polynomialPosition B) = ((k : ℝ) + n - 1) • polynomialPosition B ∧
      harmonicMonogenicProjection n (k + 1) (A + polynomialPosition B) = A ∧
      ((2 * ((k + 1 : ℕ) : ℝ) + n - 2))⁻¹ • (((k : ℝ) + 1) • (A + polynomialPosition B) +
        polynomialAngular (A + polynomialPosition B)) = polynomialPosition B ∧
      (((n : ℝ) + k - 1) ≠ 0 → -(((n : ℝ) + k - 1)⁻¹ • polynomialAngular (A + polynomialPosition B)) =
        (((k : ℝ) + 1) / ((n : ℝ) + k - 1)) • A - polynomialPosition B) := by
  obtain ⟨hA₁, hA₂⟩ := (mem_homogeneousMonogenicSubmodule A).1 hA
  obtain ⟨hB₁, hB₂⟩ := (mem_homogeneousMonogenicSubmodule B).1 hB
  have hΓA : polynomialAngular A = -((k : ℝ) + 1) • A := by
    rw [polynomialAngular_of_homogeneous_monogenic hA₁ hA₂]; push_cast; rfl
  have hΓB : polynomialAngular (polynomialPosition B) = ((k : ℝ) + n - 1) • polynomialPosition B :=
    polynomialAngular_polynomialPositionPower_odd hB₁ hB₂ 0
  have hS : polynomialAngular (A + polynomialPosition B) =
      -((k : ℝ) + 1) • A + ((k : ℝ) + n - 1) • polynomialPosition B := by
    rw [polynomialAngular_add, hΓA, hΓB]
  refine ⟨hΓA, hΓB, harmonicMonogenicProjection_add_polynomialPosition hn hA hB, ?_, fun hc => ?_⟩
  · have hc : (2 * ((k + 1 : ℕ) : ℝ) + n - 2) ≠ 0 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      push_cast; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
    rw [hS]
    match_scalars
    · ring
    · push_cast at hc ⊢; field_simp; ring
  · rw [hS, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
    rw [show -(((n : ℝ) + k - 1)⁻¹ * ((k : ℝ) + n - 1)) = -1 by field_simp; ring]
    rw [show -(((n : ℝ) + k - 1)⁻¹ * -((k : ℝ) + 1)) = ((k : ℝ) + 1) / ((n : ℝ) + k - 1) by
      field_simp]
    simp only [neg_smul, one_smul, sub_eq_add_neg]

/-- **[BDKDE05b, Example 5.3], p. 11**: `h = r^{1−m} ∫₀ʳ ρ^{m+k−2} S_k(ω) dρ = S_k(x)/(m + k − 1)`
term by term: for `u` positively homogeneous of degree `k` with `n + k ≥ 3`, the potential of
Proposition 5.2 with `c = 0`, `C = 0` is `u/(n + k − 2)` (`m + 1 = n`). -/
theorem sphericalConjugatePotential_homogeneous {u : EuclideanPoint n → ℝ} {k : ℕ}
    (hk : 3 ≤ n + k) (hhom : ∀ x, ∀ t : ℝ, 0 < t → u (t • x) = t ^ k * u x)
    {x : EuclideanPoint n} (hx : x ≠ 0) :
    sphericalConjugatePotential u (fun _ => 0) 0 x = u x / ((n : ℝ) + k - 2) := by
  have hr : 0 < euclideanNorm x := euclideanNorm_pos_of_ne_zero hx
  set r := euclideanNorm x
  have hint : ∫ ρ in (0 : ℝ)..r, ρ ^ ((n : ℤ) - 3) * u ((ρ / r) • x) =
      ∫ ρ in (0 : ℝ)..r, (r ^ k)⁻¹ * u x * ρ ^ (n + k - 3) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun ρ hρ => ?_)
    rw [Set.uIoc_of_le hr.le] at hρ
    have hρ0 : 0 < ρ := hρ.1
    rw [hhom x _ (div_pos hρ0 hr), div_pow]
    have : ρ ^ ((n : ℤ) - 3) * ρ ^ k = ρ ^ (n + k - 3) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hρ0.ne']
      congr 1; push_cast [Nat.cast_sub (by omega : 3 ≤ n + k)]; ring
    rw [← this]
    field_simp
  rw [sphericalConjugatePotential, add_zero, hint, intervalIntegral.integral_const_mul,
    integral_pow]
  have hk' : ((n + k - 3 : ℕ) : ℝ) + 1 = (n : ℝ) + k - 2 := by
    push_cast [Nat.cast_sub (by omega : 3 ≤ n + k)]; ring
  rw [hk', zero_pow (by omega), sub_zero]
  have hne : (n : ℝ) + k - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n + k := by exact_mod_cast hk
    linarith
  have hpow : r ^ (2 - (n : ℤ)) * ((r ^ k)⁻¹ * r ^ (n + k - 3 + 1)) = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne']
    convert zpow_zero r using 2
    push_cast [Nat.cast_sub (by omega : 3 ≤ n + k)]; ring
  calc r ^ (2 - (n : ℤ)) * ((r ^ k)⁻¹ * u x * (r ^ (n + k - 3 + 1) / ((n : ℝ) + k - 2)))
      = (r ^ (2 - (n : ℤ)) * ((r ^ k)⁻¹ * r ^ (n + k - 3 + 1))) * (u x / ((n : ℝ) + k - 2)) := by
        ring
    _ = u x / ((n : ℝ) + k - 2) := by rw [hpow, one_mul]

/-! ## Proposition 5.2 (iii) and the Dirac operator in spherical form -/

/-- **[BDKDE05b, Proposition 5.2 (iii)]**: `f = u + w = (E − Γ + m − 1)[h]`, `m + 1 = n`, with `h`
the potential and `w = −Γ[h]` of [BDeS04, Theorem 3]. -/
theorem add_neg_smoothAngular_sphericalConjugatePotential {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint n → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (u y)) x = 0)
    {C : EuclideanPoint n → ℝ} (hC : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    algebraMap ℝ (EuclideanCliffordAlgebra n) (u x) +
        -smoothAngular (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x =
      smoothEuler (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x -
        smoothAngular (fun y => algebraMap ℝ _ (sphericalConjugatePotential u C c y)) x +
        ((n : ℝ) - 2) • algebraMap ℝ _ (sphericalConjugatePotential u C c x) := by
  have hus := contDiffOn_of_smoothLaplacian_algebraMap_eq_zero hΩ hu hΔu
  rw [← sub_two_smul_add_smoothEuler_sphericalConjugatePotential hΩ hc hrad hus hC hC0 hx]
  abel

/-! ## Definition 4.4 on the ball and radially normal domains -/

/-- **[BDKDE05b, §4], p. 7, and Definition 4.4**, on the ball, `n ≥ 3`: for a Hilbert-like `B`
(`(1 + B)/2` a projection onto `H²`), `h = ½f + ½B f ∈ H²` and
`C[½f + ½B f] = ½P[f] + ½P[B f]`: `P[f]` and `P[B f]` add up to a monogenic function. -/
theorem cauchyTransform_hilbertLike (hn : 3 ≤ n) {B : CliffordSphereL2 n →L[ℝ] CliffordSphereL2 n}
    (hidem : IsIdempotentElem ((1 / 2 : ℝ) • (1 + B)))
    (hrange : LinearMap.range (((1 / 2 : ℝ) • (1 + B) : CliffordSphereL2 n →L[ℝ] _) :
      CliffordSphereL2 n →ₗ[ℝ] _) = hardyL2 n)
    (f : CliffordSphereL2 n) {x : EuclideanPoint n} (hx : euclideanNorm x < 1) :
    (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f ∈ hardyL2 n ∧
      cauchyTransform n ((1 / 2 : ℝ) • f + (1 / 2 : ℝ) • B f) x =
        (1 / 2 : ℝ) • ballPoissonL2 n f x + (1 / 2 : ℝ) • ballPoissonL2 n (B f) x := by
  have hmem := (hilbertLike_half_add_mem hidem hrange f).1
  refine ⟨hmem, ?_⟩
  rw [(mem_hardyL2_iff_cauchyTransform_eq_ballPoissonL2 hn _).1 hmem x hx,
    ballPoissonL2_add hn _ _ hx, ballPoissonL2_smul hn _ _ hx, ballPoissonL2_smul hn _ _ hx]

/-- **[BDKDE05b, Definition 5.1], p. 9**: the punctured unit ball and the exterior of the unit ball
are radially normal, with any `c ∈ (0, 1)`, respectively `c > 1`: they contain with each `x = rω`
the radial segment from `cω` to `x`. -/
theorem radiallyNormal_ball_exterior :
    (∀ c : ℝ, 0 < c → c < 1 → ∀ x ∈ {x : EuclideanPoint n | x ≠ 0 ∧ euclideanNorm x < 1},
      x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x),
        (t / euclideanNorm x) • x ∈ {x : EuclideanPoint n | x ≠ 0 ∧ euclideanNorm x < 1}) ∧
    ∀ c : ℝ, 1 < c → ∀ x ∈ {x : EuclideanPoint n | 1 < euclideanNorm x},
      x ≠ 0 ∧ ∀ t ∈ Set.uIcc c (euclideanNorm x),
        (t / euclideanNorm x) • x ∈ {x : EuclideanPoint n | 1 < euclideanNorm x} := by
  have key : ∀ x : EuclideanPoint n, x ≠ 0 → ∀ t : ℝ, 0 < t →
      (t / euclideanNorm x) • x ≠ 0 ∧ euclideanNorm ((t / euclideanNorm x) • x) = t := by
    intro x hx t ht
    have hr := euclideanNorm_pos_of_ne_zero hx
    have hn : euclideanNorm ((t / euclideanNorm x) • x) = t := by
      rw [← norm_euclideanSpaceEquiv_symm, map_smul, norm_smul, norm_euclideanSpaceEquiv_symm,
        Real.norm_eq_abs, abs_of_pos (div_pos ht hr), div_mul_cancel₀ _ hr.ne']
    refine ⟨fun h => ?_, hn⟩
    rw [h] at hn
    simp [euclideanNorm, euclideanNormSq] at hn
    exact ht.ne' hn.symm
  refine ⟨fun c hc0 hc1 x hx => ⟨hx.1, fun t ht => ?_⟩, fun c hc x hx => ⟨?_, fun t ht => ?_⟩⟩
  · have ht0 : 0 < t := lt_of_lt_of_le (lt_min hc0 (euclideanNorm_pos_of_ne_zero hx.1)) ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 (max_lt hc1 hx.2)
    obtain ⟨h1, h2⟩ := key x hx.1 t ht0
    exact ⟨h1, by rw [h2]; exact ht1⟩
  · rintro rfl
    simp [euclideanNorm, euclideanNormSq] at hx
    linarith
  · have hx0 : x ≠ 0 := by
      rintro rfl; simp [euclideanNorm, euclideanNormSq] at hx; linarith
    have ht1 : 1 < t := lt_of_lt_of_le (lt_min hc hx) ht.1
    obtain ⟨-, h2⟩ := key x hx0 t (by linarith)
    show 1 < euclideanNorm _
    rw [h2]; exact ht1

end CliffordAnalysis
