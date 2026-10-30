/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereManifoldAnalytic
public import CliffordAnalysis.Polyaxial.Block.BlockLaurentEquations
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.PSeries

/-!
# Smooth functions on the sphere from rapidly decreasing spherical monogenics

[BDS82, 28.9 (ii′), p. 221], the direction from the coefficients to the function: if
`f|_S = ∑ₖ (Pₖ + Qₖ)` with inner and outer surface spherical monogenics `Pₖ = Aₖ|_S`,
`Qₖ = (x Bₖ)|_S`, `Aₖ, Bₖ ∈ M_k`, and `sup_S |Pₖ|, sup_S |Qₖ| ≤ C_s/(k + 1)^s` for every `s`, then
`f|_S` is smooth (`E(S^m)`), read as `ContMDiff (𝓡 n) 𝓘(ℝ, ·) ∞` on mathlib's sphere manifold;
`ℝ^{n+1}` with `Cl_{0,n+1}`, `n ≥ 1`.

* `exists_sphereRetraction` — a smooth map `ν` of `ℝ^{n+1}` into the closed unit ball, the
  identity on the sphere, with all derivatives bounded: `ν(x) = β(x) · 2x/(1 + |x|²)`, `β` a
  smooth bump.
* `one_add_inv_pow_le_three` — `(1 + 1/(d + 1))^d ≤ 3`.
* `norm_iteratedFDeriv_coord_realize_comp_le` — **polynomial derivative bounds**: for `P` harmonic
  and homogeneous of degree `d`, `|P| ≤ M` on the sphere, each Clifford coordinate of `P ∘ ν` has
  `‖D^m‖ ≤ m! ((n + 1) m (d + 1))^m · 3M · D^m`: the interior estimates for harmonic functions
  (`norm_iteratedFDeriv_le_of_harmonicOnNhd`) on balls of radius `1/(d + 1)` about points of the
  unit ball, where homogeneity gives `|P| ≤ (1 + 1/(d + 1))^d M`, and the Faà di Bruno bound
  (`norm_iteratedFDeriv_comp_le`).
* `contMDiff_sphere_of_rapidDecrease` — **28.9 (ii′), one direction**: the series
  `∑ₖ (Aₖ + x Bₖ)(ν(y))` has `m`-th derivatives of its terms `O(1/(k + 1)²)` against
  `C_{m+2}`, so it is smooth on `ℝ^{n+1}` (`contDiff_tsum`), and on the sphere it is `f`.

## Deviations from the source

The source states (ii′) as an equivalence, obtained from the classical characterization of
`E(S^m)` by surface spherical harmonics (28.9 (ii), its reference [17]) through 28.8 and the
estimates (28.4); here only the direction from rapid decrease to smoothness is proved, directly
from the interior estimates, not through spherical harmonics. The decay is written
`C_s/(k + 1)^s` rather than `k^s sup ≤ C_s`, which is the same condition.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ContDiff Nat Manifold

namespace CliffordAnalysis

variable {n : ℕ}

/-- **A smooth retraction into the unit ball, the identity on the sphere**:
`ν(x) = β(x) · 2x/(1 + |x|²)`, `β` a smooth bump equal to `1` on `|x| ≤ 1` and supported in
`|x| < 2`; `|ν| ≤ 1`, and every derivative of `ν` is bounded. -/
theorem exists_sphereRetraction :
    ∃ ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
      ContDiff ℝ ∞ ν ∧ (∀ x, ‖ν x‖ ≤ 1) ∧ (∀ x, ‖x‖ = 1 → ν x = x) ∧
        ∀ m : ℕ, ∃ D : ℝ, 1 ≤ D ∧ ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i ν x‖ ≤ D ^ i := by
  let β : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) := ⟨1, 2, one_pos, one_lt_two⟩
  have hpos : ∀ x : EuclideanSpace ℝ (Fin (n + 1)), 0 < 1 + ‖x‖ ^ 2 := fun x => by positivity
  refine ⟨fun x => β x • ((2 / (1 + ‖x‖ ^ 2)) • x), ?_, fun x => ?_, fun x hx => ?_, fun m => ?_⟩
  · exact β.contDiff.smul ((contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ))
      fun x => (hpos x).ne').smul contDiff_id)
  · rw [norm_smul, norm_smul, Real.norm_of_nonneg β.nonneg,
      Real.norm_of_nonneg (div_nonneg zero_le_two (hpos x).le)]
    have h1 : 2 / (1 + ‖x‖ ^ 2) * ‖x‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (hpos x)]
      nlinarith [sq_nonneg (‖x‖ - 1)]
    calc β x * (2 / (1 + ‖x‖ ^ 2) * ‖x‖) ≤ 1 * 1 :=
          mul_le_mul β.le_one h1 (by positivity) zero_le_one
      _ = 1 := one_mul 1
  · have hβ : β x = 1 := β.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, hx])
    simp only [hβ, hx, one_smul]
    norm_num
  · have hc : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
        β x • ((2 / (1 + ‖x‖ ^ 2)) • x)) :=
      β.hasCompactSupport.smul_right
    have hcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (n + 1)) =>
        β x • ((2 / (1 + ‖x‖ ^ 2)) • x)) :=
      β.contDiff.smul ((contDiff_const.div (contDiff_const.add (contDiff_norm_sq ℝ))
        fun x => (hpos x).ne').smul contDiff_id)
    choose C hC using fun i : ℕ =>
      (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
        (hc.iteratedFDeriv i)
    refine ⟨1 + ∑ i ∈ Finset.range (m + 1), |C i|, le_add_of_nonneg_right
      (Finset.sum_nonneg fun _ _ => abs_nonneg _), fun i hi1 him x => ?_⟩
    have hle : C i ≤ ∑ j ∈ Finset.range (m + 1), |C j| :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun j => |C j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega)))
    have hD1 : 1 ≤ 1 + ∑ j ∈ Finset.range (m + 1), |C j| :=
      le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    calc ‖iteratedFDeriv ℝ i _ x‖ ≤ C i := hC i x
      _ ≤ 1 + ∑ j ∈ Finset.range (m + 1), |C j| := by linarith
      _ = (1 + ∑ j ∈ Finset.range (m + 1), |C j|) ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hD1 hi1


/-- `(1 + 1/(d + 1))^d ≤ 3`. -/
theorem one_add_inv_pow_le_three (d : ℕ) : (1 + 1 / ((d : ℝ) + 1)) ^ d ≤ 3 := by
  have hd : (0 : ℝ) < d + 1 := by positivity
  calc (1 + 1 / ((d : ℝ) + 1)) ^ d ≤ Real.exp (1 / ((d : ℝ) + 1)) ^ d := by
        gcongr
        rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (d / ((d : ℝ) + 1)) := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
    _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by rw [div_le_one hd]; linarith)
    _ ≤ 3 := Real.exp_one_lt_three.le

/-- **Derivative bounds for a harmonic homogeneous polynomial composed with a map into the unit
ball**, in one Clifford coordinate: for `P` harmonic, homogeneous of degree `d`, with
`|P| ≤ M` on the sphere, and `ν` smooth into the closed unit ball with `‖D^i ν‖ ≤ D^i`,
`‖D^m (P_T ∘ ν)‖ ≤ m! ((n + 1) m (d + 1))^m · 3M · D^m`: by the interior estimates on balls of
radius `1/(d + 1)` about points of the unit ball, where `|P| ≤ (1 + 1/(d + 1))^d M ≤ 3M`, and the
Faà di Bruno bound. The growth in `d` is polynomial. -/
theorem norm_iteratedFDeriv_coord_realize_comp_le (hn : n ≠ 0) {P : CliffordPolynomial (n + 1)}
    {d : ℕ} (hP : P ∈ homogeneousCliffordSubmodule (n + 1) d) (hPh : polynomialLaplacian P = 0)
    {M : ℝ} (hM : ∀ v : unitSphere (n + 1),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) P v)‖ ≤ M)
    (T : Finset (Fin (n + 1)))
    {ν : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hν : ContDiff ℝ ∞ ν) (hν1 : ∀ x, ‖ν x‖ ≤ 1) {m : ℕ} {D : ℝ}
    (hD : ∀ i, 1 ≤ i → i ≤ m → ∀ x, ‖iteratedFDeriv ℝ i ν x‖ ≤ D ^ i)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖iteratedFDeriv ℝ m (fun y => euclideanCliffordCoordinateEquiv (n + 1)
        (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) (ν y))) T) x‖ ≤
      m ! * ((((n : ℝ) + 1) * m * (d + 1)) ^ m * (3 * M)) * D ^ m := by
  obtain ⟨u, hudef⟩ : ∃ u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      u = fun y => euclideanCliffordCoordinateEquiv (n + 1)
        (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) y)) T := ⟨_, rfl⟩
  have hu : InnerProductSpace.HarmonicOnNhd u univ := by
    have h := (harmonicOnNhd_cliffordCoordinatesL2_realize hPh).comp_CLM
      (ContinuousLinearMap.proj T : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ)
    convert h using 1
    rw [hudef]
    rfl
  have hus : ContDiff ℝ ∞ u := by
    rw [hudef]
    exact (ContinuousLinearMap.proj T : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ
      ).contDiff.comp ((cliffordPolynomialRealize_smooth P).comp
        (euclideanSpaceEquiv (n + 1)).contDiff)
  have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ unitSphere (n + 1) := by
    simp
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨_, hu0⟩)
  have hR : (0 : ℝ) < 1 / ((d : ℝ) + 1) := by positivity
  -- the sup bound on the ball of radius `1 + R`
  have hsup : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), ‖y‖ ≤ 1 + 1 / ((d : ℝ) + 1) →
      |u y| ≤ (1 + 1 / ((d : ℝ) + 1)) ^ d * M := fun y hy => by
    obtain ⟨v, hv⟩ := exists_norm_realize_le hP (by positivity) hy
    rw [realize_smul_eq_smul_sphereRestrict hP, map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity)] at hv
    rw [hudef]
    calc |euclideanCliffordCoordinateEquiv (n + 1)
          (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) y)) T|
        ≤ ‖euclideanCliffordCoordinateEquiv (n + 1)
          (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) y))‖ := by
          rw [← Real.norm_eq_abs]; exact norm_le_pi_norm _ T
      _ ≤ _ := hv
      _ ≤ _ := mul_le_mul_of_nonneg_left (hM v) (by positivity)
  have hC : ∀ i, i ≤ m → ‖iteratedFDeriv ℝ i u (ν x)‖ ≤
      (((n : ℝ) + 1) * m * (d + 1)) ^ m * (3 * M) := fun i hi => by
    have h := norm_iteratedFDeriv_le_of_harmonicOnNhd (by omega) isOpen_univ hu hR
      (subset_univ _) (fun y hy => hsup y (by
        rw [mem_closedBall, dist_eq_norm] at hy
        exact (norm_le_norm_add_norm_sub' y (ν x)).trans (add_le_add (hν1 x) hy))) i
    push_cast at h
    refine h.trans ?_
    have hb : ((n : ℝ) + 1) * i / (1 / ((d : ℝ) + 1)) = ((n : ℝ) + 1) * i * (d + 1) := by
      field_simp
    rw [hb]
    have hpow : (((n : ℝ) + 1) * i * (d + 1)) ^ i ≤ (((n : ℝ) + 1) * m * (d + 1)) ^ m := by
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm
        rw [Nat.le_zero.1 hi]
      · have hB : 1 ≤ ((n : ℝ) + 1) * m * (d + 1) := by
          have : (1 : ℝ) ≤ m := by exact_mod_cast hm
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
          have h2 : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)]
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 this) h2
        calc (((n : ℝ) + 1) * i * (d + 1)) ^ i ≤ (((n : ℝ) + 1) * m * (d + 1)) ^ i := by
              gcongr
          _ ≤ _ := pow_le_pow_right₀ hB hi
    exact mul_le_mul hpow (mul_le_mul_of_nonneg_right (one_add_inv_pow_le_three d) hM0)
      (by positivity) (by positivity)
  have h := norm_iteratedFDeriv_comp_le hus hν (by exact_mod_cast le_top) x hC
    (fun i h1 h2 => hD i h1 h2 x)
  rw [hudef] at h
  exact h


/-- `∑ₖ 1/(k + 1)²` converges. -/
theorem summable_one_div_nat_add_one_sq :
    Summable fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2 := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  convert h using 2 with k
  push_cast
  ring

/-- **28.9 (ii′), rapidly decreasing coefficients give a smooth function** [BDS82, 28.9 (ii′),
p. 221], `n ≥ 1`: if `f|_S = ∑ₖ (Aₖ|_S + (x Bₖ)|_S)` pointwise, `Aₖ, Bₖ ∈ M_k`, with
`|Aₖ|_S|, |(x Bₖ)|_S| ≤ C_s/(k + 1)^s` for every `s`, then the trace of `f` is smooth on the
sphere manifold. The series `∑ₖ (Aₖ + x Bₖ)(ν(y))`, `ν` a smooth retraction into the unit ball
equal to the identity on `S` (`exists_sphereRetraction`), is smooth on `ℝ^{n+1}` by term-wise
differentiation (`contDiff_tsum`): the `m`-th derivatives of its terms are `O((k + 1)^{m} C_{m+2}
/(k + 1)^{m+2})` (`norm_iteratedFDeriv_coord_realize_comp_le`). -/
theorem contMDiff_sphere_of_rapidDecrease (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hb : ∀ s : ℕ, ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖ ≤
          C / ((k : ℝ) + 1) ^ s ∧
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤ C / ((k : ℝ) + 1) ^ s)
    (hsum : ∀ v : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v) +
      euclideanCliffordCoordinateEquiv (n + 1)
        (sphereRestrict (n + 1) (polynomialPosition (B k)) v))
      (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) v))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        euclideanCliffordCoordinateEquiv (n + 1) (f (euclideanSpaceEquiv (n + 1) v))) := by
  obtain ⟨ν, hν, hν1, hνS, hνD⟩ := exists_sphereRetraction (n := n)
  choose C hC using hb
  choose D hD1 hD using hνD
  have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ unitSphere (n + 1) := by
    simp
  have hC0 : ∀ s, 0 ≤ C s := fun s => by
    have h := (norm_nonneg _).trans (hC s 0 ⟨_, hu0⟩).1
    simpa using h
  -- the homogeneity and harmonicity of the terms
  have hA : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k ∧
      polynomialLaplacian (A k) = 0 := fun k => by
    obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).1 (hAB k).1
    exact ⟨h1, PolynomialMonogenic.polynomialHarmonic _ h2⟩
  have hB : ∀ k, polynomialPosition (B k) ∈ homogeneousCliffordSubmodule (n + 1) (k + 1) ∧
      polynomialLaplacian (polynomialPosition (B k)) = 0 := fun k =>
    ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1,
      polynomialHarmonic_polynomialPosition (hAB k).2⟩
  -- one coordinate
  have hT : ∀ T : Finset (Fin (n + 1)), ContDiff ℝ ∞ fun y => ∑' k,
      (euclideanCliffordCoordinateEquiv (n + 1)
          (cliffordPolynomialRealize (n + 1) (A k) (euclideanSpaceEquiv (n + 1) (ν y))) T +
        euclideanCliffordCoordinateEquiv (n + 1) (cliffordPolynomialRealize (n + 1)
          (polynomialPosition (B k)) (euclideanSpaceEquiv (n + 1) (ν y))) T) := fun T => by
    have hsm : ∀ (P : CliffordPolynomial (n + 1)), ContDiff ℝ ∞ fun y =>
        euclideanCliffordCoordinateEquiv (n + 1)
          (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) (ν y))) T :=
      fun P => (ContinuousLinearMap.proj T : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ
        ).contDiff.comp ((cliffordPolynomialRealize_smooth P).comp
          ((euclideanSpaceEquiv (n + 1)).contDiff.comp hν))
    -- the bound on one term, for degree `d ≤ k + 1`
    have hterm : ∀ (m k d : ℕ) (P : CliffordPolynomial (n + 1)), d ≤ k + 1 →
        P ∈ homogeneousCliffordSubmodule (n + 1) d → polynomialLaplacian P = 0 →
        (∀ v : unitSphere (n + 1), ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) P v)‖ ≤ C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)) →
        ∀ x, ‖iteratedFDeriv ℝ m (fun y => euclideanCliffordCoordinateEquiv (n + 1)
          (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) (ν y))) T) x‖ ≤
          m ! * (((n : ℝ) + 1) * m * 2) ^ m * 3 * C (m + 2) * D m ^ m /
            ((k : ℝ) + 1) ^ 2 := fun m k d P hd hP hPh hM x => by
      refine (norm_iteratedFDeriv_coord_realize_comp_le hn hP hPh hM T hν hν1
        (fun i h1 h2 x => hD m i h1 h2 x) x).trans ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hdk : (d : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by
        have : (d : ℝ) ≤ k + 1 := by exact_mod_cast hd
        linarith
      have hD0 : 0 ≤ D m := (zero_le_one).trans (hD1 m)
      calc (m ! : ℝ) * ((((n : ℝ) + 1) * m * (d + 1)) ^ m *
            (3 * (C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)))) * D m ^ m
          ≤ (m ! : ℝ) * ((((n : ℝ) + 1) * m * (2 * ((k : ℝ) + 1))) ^ m *
            (3 * (C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)))) * D m ^ m := by
            have h3 : 0 ≤ 3 * (C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)) := by
              have := hC0 (m + 2); positivity
            gcongr
        _ = _ := by
            rw [show ((n : ℝ) + 1) * m * (2 * ((k : ℝ) + 1)) =
              (((n : ℝ) + 1) * m * 2) * ((k : ℝ) + 1) by ring, mul_pow, pow_add]
            field_simp
    refine contDiff_tsum (v := fun (m k : ℕ) => 2 * (m ! * (((n : ℝ) + 1) * m * 2) ^ m * 3 *
        C (m + 2) * D m ^ m / ((k : ℝ) + 1) ^ 2)) (fun k => (hsm _).add (hsm _))
      (fun m _ => ?_) (fun m k x _ => ?_)
    · have := summable_one_div_nat_add_one_sq.mul_left
        (2 * (m ! * (((n : ℝ) + 1) * m * 2) ^ m * 3 * C (m + 2) * D m ^ m))
      convert this using 2 with k
      ring
    · refine (congrArg norm (iteratedFDeriv_add_apply
        ((hsm (A k)).contDiffAt.of_le (by exact_mod_cast le_top))
        ((hsm (polynomialPosition (B k))).contDiffAt.of_le (by exact_mod_cast le_top)))).le.trans
        ((norm_add_le _ _).trans ?_)
      rw [two_mul]
      exact add_le_add
        (hterm m k k (A k) (by omega) (hA k).1 (hA k).2 (fun v => (hC (m + 2) k v).1) x)
        (hterm m k (k + 1) _ le_rfl (hB k).1 (hB k).2 (fun v => (hC (m + 2) k v).2) x)
  have hG := contDiff_pi.2 hT
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h := hG.contMDiff.comp (contMDiff_coe_sphere (n := n) (m := ∞))
  convert h using 1
  funext v
  funext T
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  simp only [Function.comp_apply, hνS _ hv]
  refine ((Pi.hasSum.1 (hsum v) T).tsum_eq).symm.trans ?_
  rfl

end CliffordAnalysis
