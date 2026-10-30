/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.CauchyTransformParts
public import CliffordAnalysis.Spherical.Dirichlet
public import CliffordAnalysis.Harmonic.RemovableSingularity

/-!
# Generalized Laurent functions of order `k` on the spheres about the axis

[DSS92, II.5.3.2, Definition 5.3.3 and Theorem 5.3.4, pp. 272–273; II.5.4, Theorem 5.4.4,
p. 279], for a one-dimensional axis, read in the `(x₀, x)` model without topologies. The source
defines the generalized Laurent functions of order `k`, `L_{l,k}(ℝ^m ∖ K)`, through the duality
`M_{l,0}(ℝ^m ∖ K) ≅ M_r'(K)` of Theorem 5.3.2, as the annihilator of the generalized Taylor
functions of the other orders, and states `M_{l,0}(ℝ^m ∖ K) = ⊕ₖ L_{l,k}(ℝ^m ∖ K)` (Theorem
5.3.4). Theorem 5.4.5 (the Laurent coefficients of every `f ∈ L_{l,k}` are the weak limits of
Theorem 5.4.2) rests on that duality — its proof writes `L_k(f)` through the isomorphism `L_k`
and recovers `f` from it by the Cauchy transform `B⁻¹` — and is not formalized. What is proved
here is the part of Theorem 5.3.4 that can be read on the spheres about the axis:

* `generalizedLaurentOrderSubmodule`, `IsGeneralizedLaurentOrder` — **order `k`**: on every sphere
  `{t} × S_ρ`, `ρ > 0`, `ξ ↦ g(t, ρξ)` is the restriction of an element of
  `M⁺(n, k) ⊕ ξ M⁺(n, k)`, i.e. lies in `M(k)` of the monogenic Hilbert sum of `L²(S^{n−1})`
  (`sphereRestrictL2_mem_sphericalMonogenicPairL2`); closed under sums and real multiples
  (`isGeneralizedLaurentOrder_zero`, `IsGeneralizedLaurentOrder.add`, `.smul`, `.sub`,
  `isGeneralizedLaurentOrder_sum`).
* `realize_eq_zero_of_sum_eq_zero` — **the orders are independent on the sphere**: a vanishing
  finite sum of restrictions of elements of `M⁺(n, k) ⊕ ξ M⁺(n, k)`, distinct `k`, has vanishing
  terms, by the orthogonality of the `M(k)` in `L²(S^{n−1}; Cl_{0,n})`.
* `IsGeneralizedLaurentOrder.eq_zero_of_sum_eq_zero`, `IsGeneralizedLaurentOrder.eq_of_sum_eq_sum` —
  **the sum `⊕ₖ` is direct**: off the axis, a finite sum of functions of orders `k ∈ s` vanishes
  only if each term does, so the decomposition into orders is unique (`exists_pos_smul_unit`,
  `exists_unitSphere_eq` — the polar form of a point off the axis).
* `isGeneralizedLaurentOrder_generalizedCauchyTransform` — **`C_k(F)` is of order `k`**: on every
  sphere, `C_k(F)(t, ρξ) = λ Pₖ(ξ) − μ ξ Pₖ(ξ)` with real `λ`, `μ` (from
  `generalizedCauchyTransform_smul_unit`).
* `generalizedLaurentSeries_sum_generalizedCauchyTransform` — **the generalized Laurent series of
  `f = ∑_{k ∈ s} C_k^{P_k}(F_k)`**: its terms are monogenic off `[a, b] × {0}`, vanish at
  infinity, are of order `k`, and are the only decomposition of `f` into functions of orders
  `k ∈ s`.

## Deviations from the source

The source's `L_{l,k}` is defined by duality and carries the topology of `M_{l,0}`; here order `k`
is the property of the restrictions to the spheres `{t} × S_ρ`, which `C_k(F)` has and which makes
the sum direct, with no topology. The existence half of Theorem 5.3.4, the splitting of an arbitrary
`f ∈ M_{l,0}(ℝ^{n+1} ∖ K)` into a locally uniformly convergent series of monogenic terms of order
`k`, is proved here for the finite sums of Cauchy transforms of continuous densities on `[a, b]`
(the source's analytic functionals on `K` are not formalized, nor is their density); for a general
`f` it is `GeneralizedTaylor/LaurentOrderTerms.lean` and
`GeneralizedTaylor/LaurentOrderUnique.lean`, with convergence in `L²` on the spheres. Theorem 5.4.5
needs Theorem 5.3.2 and is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Order `k` on the spheres -/

/-- The polynomials whose restrictions to `S^{n−1}` are of order `k`: `M⁺(n, k) ⊕ ξ M⁺(n, k)`. -/
def generalizedLaurentOrderSubmodule (n k : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  homogeneousMonogenicSubmodule n k ⊔ homogeneousMonogenicPositionSubmodule n k

/-- **`g` is of order `k` on the spheres about the axis**: on every sphere `{t} × S_ρ`, `ρ > 0`,
`ξ ↦ g(t, ρξ)` is the restriction of an element of `M⁺(n, k) ⊕ ξ M⁺(n, k)`. -/
def IsGeneralizedLaurentOrder (k : ℕ) (g : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n)
    : Prop :=
  ∀ t ρ : ℝ, 0 < ρ → ∃ R ∈ generalizedLaurentOrderSubmodule n k, ∀ ξ : EuclideanPoint n,
    euclideanSqNorm ξ = 1 → g (t, ρ • ξ) = cliffordPolynomialRealize n R ξ

theorem isGeneralizedLaurentOrder_zero (k : ℕ) :
    IsGeneralizedLaurentOrder k (0 : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n) :=
  fun _ _ _ => ⟨0, zero_mem _, fun _ _ => by simp⟩

theorem IsGeneralizedLaurentOrder.add {k : ℕ} {f g : ℝ × EuclideanPoint n →
    EuclideanCliffordAlgebra n}
    (hf : IsGeneralizedLaurentOrder k f) (hg : IsGeneralizedLaurentOrder k g) :
        IsGeneralizedLaurentOrder k (f + g) := by
  intro t ρ hρ
  obtain ⟨R, hR, h⟩ := hf t ρ hρ
  obtain ⟨S, hS, h'⟩ := hg t ρ hρ
  exact ⟨R + S, add_mem hR hS, fun ξ hξ => by simp [h ξ hξ, h' ξ hξ]⟩

theorem IsGeneralizedLaurentOrder.smul {k : ℕ} {f : ℝ × EuclideanPoint n →
    EuclideanCliffordAlgebra n}
    (hf : IsGeneralizedLaurentOrder k f) (c : ℝ) : IsGeneralizedLaurentOrder k (c • f) := by
  intro t ρ hρ
  obtain ⟨R, hR, h⟩ := hf t ρ hρ
  exact ⟨c • R, Submodule.smul_mem _ c hR, fun ξ hξ => by simp [h ξ hξ]⟩

theorem IsGeneralizedLaurentOrder.sub {k : ℕ} {f g : ℝ × EuclideanPoint n →
    EuclideanCliffordAlgebra n}
    (hf : IsGeneralizedLaurentOrder k f) (hg : IsGeneralizedLaurentOrder k g) :
        IsGeneralizedLaurentOrder k (f - g) := by
  have h := hf.add (hg.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at h

theorem isGeneralizedLaurentOrder_sum {k : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ i ∈ s, IsGeneralizedLaurentOrder k (f i)) :
        IsGeneralizedLaurentOrder k (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isGeneralizedLaurentOrder_zero (n := n) k
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- The restrictions of order-`k` polynomials lie in `M(k) = M⁺(k) ⊕ M⁻(k)` of
`L²(S^{n−1}; Cl_{0,n})`. -/
theorem sphereRestrictL2_mem_sphericalMonogenicPairL2 {k : ℕ} {R : CliffordPolynomial n}
    (hR : R ∈ generalizedLaurentOrderSubmodule n k) :
    sphereRestrictL2 n R ∈ sphericalMonogenicPairL2 n k := by
  rw [sphericalMonogenicPairL2, sphericalMonogenicL2, sphericalMonogenicPositionL2,
    ← Submodule.map_sup]
  exact Submodule.mem_map_of_mem hR

/-- A point of the unit sphere in the coordinate model. -/
theorem exists_unitSphere_eq {ξ : EuclideanPoint n} (hξ : euclideanSqNorm ξ = 1) :
    ∃ u : unitSphere n, euclideanSpaceEquiv n u.1 = ξ := by
  refine ⟨⟨(euclideanSpaceEquiv n).symm ξ, ?_⟩, by simp⟩
  have h := euclideanNormSq_euclideanSpaceEquiv_apply ((euclideanSpaceEquiv n).symm ξ)
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  have h1 : ‖(euclideanSpaceEquiv n).symm ξ‖ ^ 2 = 1 := by rw [← h]; exact hξ
  rw [mem_sphere_zero_iff_norm]
  have h0 := norm_nonneg ((euclideanSpaceEquiv n).symm ξ)
  nlinarith

/-- **Independence of the orders on the sphere** [DSS92, II, Theorem 1.3.4, p. 165]: if
`∑_{k ∈ s} R_k = 0` on `S^{n−1}` with `R_k ∈ M⁺(n, k) ⊕ ξ M⁺(n, k)`, every `R_k` vanishes on
`S^{n−1}`. -/
theorem realize_eq_zero_of_sum_eq_zero {s : Finset ℕ} {R : ℕ → CliffordPolynomial n}
    (hR : ∀ k ∈ s, R k ∈ generalizedLaurentOrderSubmodule n k)
    (hsum : ∀ ξ : EuclideanPoint n, euclideanSqNorm ξ = 1 →
      ∑ k ∈ s, cliffordPolynomialRealize n (R k) ξ = 0) :
    ∀ k ∈ s, ∀ ξ : EuclideanPoint n, euclideanSqNorm ξ = 1 →
      cliffordPolynomialRealize n (R k) ξ = 0 := by
  have h0 : sphereRestrictL2 n (∑ k ∈ s, R k) = 0 := by
    have : sphereRestrict n (∑ k ∈ s, R k) = sphereRestrict n 0 := by
      funext u
      rw [sphereRestrict_apply, sphereRestrict_apply, map_sum, map_zero]
      simp only [Finset.sum_apply, Pi.zero_apply]
      exact hsum _ (euclideanNormSq_euclideanSpaceEquiv u)
    rw [sphereRestrictL2_eq_of_sphereRestrict_eq this, map_zero]
  rw [map_sum] at h0
  intro k hk ξ hξ
  have hv : sphereRestrictL2 n (R k) = 0 := by
    have hin : inner ℝ (sphereRestrictL2 n (R k)) (∑ j ∈ s, sphereRestrictL2 n (R j)) =
        inner ℝ (sphereRestrictL2 n (R k)) (sphereRestrictL2 n (R k)) := by
      rw [inner_sum, Finset.sum_eq_single k]
      · intro j hj hjk
        exact (sphericalMonogenicPairL2_isOrtho (Ne.symm hjk)).inner_eq
          (sphereRestrictL2_mem_sphericalMonogenicPairL2 (hR k hk))
          (sphereRestrictL2_mem_sphericalMonogenicPairL2 (hR j hj))
      · intro h; exact absurd hk h
    rw [h0, inner_zero_right] at hin
    exact inner_self_eq_zero.1 hin.symm
  have hz := sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hv
  obtain ⟨u, rfl⟩ := exists_unitSphere_eq hξ
  have := congrFun hz u
  rwa [sphereRestrict_apply] at this

/-- `x = |x| (x/|x|)` with `x/|x|` a unit vector, for `x ≠ 0`. -/
theorem exists_pos_smul_unit {x : EuclideanPoint n} (hx : x ≠ 0) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ ξ : EuclideanPoint n, euclideanSqNorm ξ = 1 ∧ x = ρ • ξ := by
  have hs : 0 < euclideanSqNorm x := by
    rcases (euclideanSqNorm_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso; apply hx
      funext i
      have h' : ∑ j, x j ^ 2 = 0 := by simpa [euclideanSqNorm, euclideanNormSq] using h.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).1 h' i
        (Finset.mem_univ _)
      simpa using this
  set ρ := √(euclideanSqNorm x) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hs
  refine ⟨ρ, hρ, ρ⁻¹ • x, ?_, by rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]⟩
  have e : euclideanSqNorm (ρ⁻¹ • x) = ρ⁻¹ ^ 2 * euclideanSqNorm x := by
    simp only [euclideanSqNorm, euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
  rw [e, inv_pow, hρdef, Real.sq_sqrt hs.le, inv_mul_cancel₀ hs.ne']

/-- **The orders are independent** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273, the directness of
`⊕ₖ L_{l,k}`]: if `g_k` is of order `k` for every `k` and `∑_{k ∈ s} g_k = 0` off the axis, every
`g_k`, `k ∈ s`, vanishes off the axis. -/
theorem IsGeneralizedLaurentOrder.eq_zero_of_sum_eq_zero {s : Finset ℕ}
    {g : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ k, IsGeneralizedLaurentOrder k (g k))
    (hsum : ∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 → ∑ k ∈ s, g k p = 0) :
    ∀ k ∈ s, ∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 → g k p = 0 := by
  intro k hk p hp
  obtain ⟨ρ, hρ, ξ, hξ, hx⟩ := exists_pos_smul_unit hp
  choose R hR hRe using fun j => hg j p.1 ρ hρ
  have hsum' : ∀ η : EuclideanPoint n, euclideanSqNorm η = 1 →
      ∑ j ∈ s, cliffordPolynomialRealize n (R j) η = 0 := by
    intro η hη
    have hη0 : η ≠ 0 := by
      rintro rfl; simp [euclideanSqNorm, euclideanNormSq] at hη
    have hne : ((p.1, ρ • η) : ℝ × EuclideanPoint n).2 ≠ 0 := smul_ne_zero hρ.ne' hη0
    rw [← hsum _ hne]
    exact Finset.sum_congr rfl fun j _ => (hRe j η hη).symm
  have h := realize_eq_zero_of_sum_eq_zero (fun j _ => hR j) hsum' k hk ξ hξ
  rw [← hRe k ξ hξ] at h
  rwa [show ((p.1, ρ • ξ) : ℝ × EuclideanPoint n) = p from Prod.ext rfl hx.symm] at h

/-- **The decomposition into orders is unique** [DSS92, II.5.3.2, Theorem 5.3.4, p. 273]: if
`∑_{k ∈ s} f_k = ∑_{k ∈ s} g_k` off the axis with `f_k`, `g_k` of order `k`, then `f_k = g_k` off
the axis for `k ∈ s`. -/
theorem IsGeneralizedLaurentOrder.eq_of_sum_eq_sum {s : Finset ℕ}
    {f g : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : ∀ k, IsGeneralizedLaurentOrder k (f k)) (hg : ∀ k, IsGeneralizedLaurentOrder k (g k))
    (h : ∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 → ∑ k ∈ s, f k p = ∑ k ∈ s, g k p) :
    ∀ k ∈ s, ∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 → f k p = g k p := by
  intro k hk p hp
  have h0 := IsGeneralizedLaurentOrder.eq_zero_of_sum_eq_zero (s := s) (g := fun j => f j - g j)
    (fun j => (hf j).sub (hg j)) (fun q hq => by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib]
      rw [h q hq, sub_self]) k hk p hp
  simpa [sub_eq_zero] using h0

/-! ## The Cauchy transforms of order `k` -/

/-- **The Cauchy transform of order `k` is of order `k`** [DSS92, II.5.4, Theorem 5.4.4,
p. 279, `C_k(F) ∈ L_{l,k}`]: for `Pₖ` homogeneous monogenic of degree `k` and `F` continuous,
on every sphere `C_k(F)(t, ρξ) = λ Pₖ(ξ) − μ ξ Pₖ(ξ)` with real `λ`, `μ`. -/
theorem isGeneralizedLaurentOrder_generalizedCauchyTransform {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousMonogenicSubmodule n k) {F : ℝ → ℝ} (hF : Continuous F) (a b : ℝ) :
    IsGeneralizedLaurentOrder k (generalizedCauchyTransform k P F a b) := by
  have hhom := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  intro t ρ hρ
  set α : ℝ := ∫ s in a..b, F s * ((t - s) * ρ ^ k *
    ((t - s) ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) with hα
  set β : ℝ := ∫ s in a..b, F s * (ρ ^ (k + 1) *
    ((t - s) ^ 2 + ρ ^ 2) ^ (-(((n : ℝ) + 1) / 2 + k))) with hβ
  have hpos : polynomialPosition P ∈ homogeneousMonogenicPositionSubmodule n k :=
    Submodule.mem_map_of_mem hP
  refine ⟨α • P - β • polynomialPosition P, Submodule.sub_mem _
    (Submodule.smul_mem _ _ (Submodule.mem_sup_left hP))
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right hpos)), fun ξ hξ => ?_⟩
  apply (𝔈).injective
  rw [generalizedCauchyTransform_smul_unit hhom hξ hρ.ne' hF]
  have h1 : generalizedCauchyTransformFirstPart k P F a b ξ ρ t = α •
      𝔈 (cliffordPolynomialRealize n P ξ) := by
    simp only [generalizedCauchyTransformFirstPart, generalizedCKFirstPart, map_smul, smul_smul]
    rw [intervalIntegral.integral_smul_const]
  have h2 : generalizedCauchyTransformSecondPart k P F a b ξ ρ t = β •
      𝔈 (cliffordPolynomialRealize n P ξ) := by
    simp only [generalizedCauchyTransformSecondPart, generalizedCKSecondPart, map_smul, smul_smul]
    rw [intervalIntegral.integral_smul_const]
  rw [h1, h2, map_smul, cliffordMulCoord_apply_coords]
  simp only [map_sub, map_smul, LinearEquiv.symm_apply_apply,
    cliffordPolynomialRealize_polynomialPosition, Pi.sub_apply, Pi.smul_apply, smoothPosition]

/-- **Generalized Laurent series of sums of Cauchy transforms** [DSS92, II.5.3.2,
Theorem 5.3.4, p. 273; II.5.4, Theorem 5.4.4, p. 279]: for `f = ∑_{k ∈ s} C_k^{P_k}(F_k)`, the
terms `f_k = C_k^{P_k}(F_k)` are monogenic off `[a, b] × {0}`, vanish at infinity and are of
order `k`, and they are the only such decomposition: any `f = ∑_{k ∈ s} g_k` off the axis with
`g_k` of order `k` has `g_k = f_k` off the axis. -/
theorem generalizedLaurentSeries_sum_generalizedCauchyTransform {s : Finset ℕ}
    {P : ℕ → CliffordPolynomial n}
    (hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule n k) {F : ℕ → ℝ → ℝ}
    (hF : ∀ k, Continuous (F k)) {a b : ℝ} (hab : a ≤ b) (hn : 1 ≤ n) :
    (∀ k, SmoothCKMonogenicOnNhd (generalizedCauchyTransform k (P k) (F k) a b)
        ((fun s => (s, (0 : EuclideanPoint n))) '' Icc a b)ᶜ) ∧
      (∀ k, Tendsto (ckCoordinates (generalizedCauchyTransform k (P k) (F k) a b)) (cocompact _)
        (𝓝 0)) ∧
      (∀ k, IsGeneralizedLaurentOrder k (generalizedCauchyTransform k (P k) (F k) a b)) ∧
      ∀ g : ℕ → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n,
        (∀ k, IsGeneralizedLaurentOrder k (g k)) →
        (∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 →
          ∑ k ∈ s, generalizedCauchyTransform k (P k) (F k) a b p = ∑ k ∈ s, g k p) →
        ∀ k ∈ s, ∀ p : ℝ × EuclideanPoint n, p.2 ≠ 0 →
          g k p = generalizedCauchyTransform k (P k) (F k) a b p := by
  have hord : ∀ k, IsGeneralizedLaurentOrder k (generalizedCauchyTransform k (P k) (F k) a b) :=
    fun k => isGeneralizedLaurentOrder_generalizedCauchyTransform (hP k) (hF k) a b
  refine ⟨fun k => smoothCKMonogenicOnNhd_generalizedCauchyTransform (hP k) hab (hF k).continuousOn,
    fun k => tendsto_generalizedCauchyTransform_cocompact (by omega) (hP k) hab (hF k).continuousOn,
    hord, fun g hg h k hk p hp => ?_⟩
  exact (IsGeneralizedLaurentOrder.eq_of_sum_eq_sum hord hg h k hk p hp).symm

end CliffordAnalysis
