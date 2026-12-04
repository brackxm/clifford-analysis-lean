/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereSmoothConverse

/-!
# Smooth functions on the sphere as series of spherical harmonics

[BDS82, 28.9 (ii), pp. 220–221], here Clifford-valued: a function on the unit sphere
`S^n ⊆ ℝ^{n+1}`, read in the coordinates of `Cl_{0,n+1}`, is smooth on mathlib's sphere manifold
exactly when it is `∑ₖ Sₖ` pointwise with surface spherical harmonics `Sₖ = Hₖ|_S`, `Hₖ` harmonic
and homogeneous of degree `k`, and `sup_S |Sₖ| ≤ C_s/(k + 1)^s` for every `s`; `n ≥ 1`.

* `contMDiff_sphere_of_rapidDecrease_harmonic` — rapidly decreasing harmonics give a smooth
  function: the proof of `contMDiff_sphere_of_rapidDecrease` with one harmonic term per degree
  (term-wise differentiation of `∑ₖ Hₖ(ν(y))`, the derivative bounds
  `norm_iteratedFDeriv_coord_realize_comp_le`).
* `contMDiff_sphere_iff_rapidDecrease_harmonic` — **28.9 (ii)**: forwards from 28.9 (ii′)
  (`contMDiff_sphere_iff_rapidDecrease`) with `H₀ = A₀`, `H_{k+1} = A_{k+1} + x Bₖ`, the inner
  and outer parts summed separately and the outer one shifted by one degree.

## Deviations from the source

The source quotes (ii) for scalar functions from the literature (its reference [17]) and derives
(ii′) from it through 28.8; here the order is reversed, (ii) following from (ii′), proved through
the spherical Dirac operator (`AnalyticFunctional/SphereSmoothConverse.lean`). The functions are
Clifford-valued; the scalar case is not stated separately. The decay is written `C_s/(k + 1)^s`
rather than `k^s sup ≤ C_s`, the same condition.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped ContDiff Nat Manifold

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **Rapidly decreasing spherical harmonics give a smooth function** [BDS82, 28.9 (ii), p. 221],
`n ≥ 1`: if `f|_S = ∑ₖ Hₖ|_S` pointwise with `Hₖ` Clifford-valued harmonic and homogeneous of
degree `k` and `sup_S |Hₖ| ≤ C_s/(k + 1)^s` for every `s`, the trace of `f` is smooth on the
sphere manifold; as `contMDiff_sphere_of_rapidDecrease`, one term per degree. -/
theorem contMDiff_sphere_of_rapidDecrease_harmonic (hn : n ≠ 0)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {H : ℕ → CliffordPolynomial (n + 1)}
    (hH : ∀ k, H k ∈ homogeneousHarmonicSubmodule (n + 1) k)
    (hb : ∀ s : ℕ, ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (H k) v)‖ ≤
        C / ((k : ℝ) + 1) ^ s)
    (hsum : ∀ v : unitSphere (n + 1), HasSum (fun k =>
      euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (H k) v))
      (cliffordCoordinates f (euclideanSpaceEquiv (n + 1) v))) :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞
      (fun v : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 =>
        euclideanCliffordCoordinateEquiv (n + 1) (f (euclideanSpaceEquiv (n + 1) v))) := by
  obtain ⟨ν, hν, hν1, hνS, hνD⟩ := exists_sphereRetraction (n := n)
  choose C hC using hb
  choose D hD1 hD using hνD
  have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈ unitSphere (n + 1) := by
    simp
  have hC0 : ∀ s, 0 ≤ C s := fun s => by simpa using (norm_nonneg _).trans (hC s 0 ⟨_, hu0⟩)
  have hH' : ∀ k, H k ∈ homogeneousCliffordSubmodule (n + 1) k ∧
      polynomialLaplacian (H k) = 0 := fun k => (mem_homogeneousHarmonicSubmodule _).1 (hH k)
  have hT : ∀ T : Finset (Fin (n + 1)), ContDiff ℝ ∞ fun y => ∑' k,
      euclideanCliffordCoordinateEquiv (n + 1)
        (cliffordPolynomialRealize (n + 1) (H k) (euclideanSpaceEquiv (n + 1) (ν y))) T :=
      fun T => by
    have hsm : ∀ (P : CliffordPolynomial (n + 1)), ContDiff ℝ ∞ fun y =>
        euclideanCliffordCoordinateEquiv (n + 1)
          (cliffordPolynomialRealize (n + 1) P (euclideanSpaceEquiv (n + 1) (ν y))) T :=
      fun P => (ContinuousLinearMap.proj T : EuclideanCliffordCoordinates (n + 1) →L[ℝ] ℝ
        ).contDiff.comp ((cliffordPolynomialRealize_smooth P).comp
          ((euclideanSpaceEquiv (n + 1)).contDiff.comp hν))
    refine contDiff_tsum (v := fun (m k : ℕ) => m ! * (((n : ℝ) + 1) * m * 2) ^ m * 3 *
        C (m + 2) * D m ^ m / ((k : ℝ) + 1) ^ 2) (fun k => hsm _)
      (fun m _ => ?_) (fun m k x _ => ?_)
    · convert summable_one_div_nat_add_one_sq.mul_left
        (m ! * (((n : ℝ) + 1) * m * 2) ^ m * 3 * C (m + 2) * D m ^ m) using 2 with k
      ring
    · refine (norm_iteratedFDeriv_coord_realize_comp_le hn (hH' k).1 (hH' k).2
        (fun v => hC (m + 2) k v) T hν hν1 (fun i h1 h2 x => hD m i h1 h2 x) x).trans ?_
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hD0 : 0 ≤ D m := (zero_le_one).trans (hD1 m)
      calc (m ! : ℝ) * ((((n : ℝ) + 1) * m * (k + 1)) ^ m *
            (3 * (C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)))) * D m ^ m
          ≤ (m ! : ℝ) * ((((n : ℝ) + 1) * m * (2 * ((k : ℝ) + 1))) ^ m *
            (3 * (C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)))) * D m ^ m := by
            have h3 : 0 ≤ 3 * (C (m + 2) / ((k : ℝ) + 1) ^ (m + 2)) := by
              have := hC0 (m + 2); positivity
            gcongr
            linarith
        _ = _ := by
            rw [show ((n : ℝ) + 1) * m * (2 * ((k : ℝ) + 1)) =
              (((n : ℝ) + 1) * m * 2) * ((k : ℝ) + 1) by ring, mul_pow, pow_add]
            field_simp
  have hG := contDiff_pi.2 hT
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (n + 1))
  have h := hG.contMDiff.comp (contMDiff_coe_sphere (n := n) (m := ∞))
  convert h using 1
  funext v T
  have hv : ‖(v : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 v.2
  simp only [Function.comp_apply, hνS _ hv]
  exact ((Pi.hasSum.1 (hsum v) T).tsum_eq).symm

/-- **28.9 (ii)** [BDS82, 28.9 (ii), p. 221], Clifford-valued, `n ≥ 1`: a function `g` on the
sphere, in coordinates, is smooth on mathlib's sphere manifold exactly when `g = ∑ₖ Hₖ|_S`
pointwise with `Hₖ` harmonic and homogeneous of degree `k` and
`sup_S |Hₖ| ≤ C_s/(k + 1)^s` for every `s`. From 28.9 (ii′)
(`contMDiff_sphere_iff_rapidDecrease`) with `H₀ = A₀`, `H_{k+1} = A_{k+1} + x Bₖ`, and
conversely `contMDiff_sphere_of_rapidDecrease_harmonic`. -/
theorem contMDiff_sphere_iff_rapidDecrease_harmonic (hn : n ≠ 0)
    {g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → EuclideanCliffordCoordinates (n + 1)} :
    ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanCliffordCoordinates (n + 1)) ∞ g ↔
      ∃ H : ℕ → CliffordPolynomial (n + 1),
        (∀ k, H k ∈ homogeneousHarmonicSubmodule (n + 1) k) ∧
        (∀ s : ℕ, ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
          ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (H k) v)‖ ≤
            C / ((k : ℝ) + 1) ^ s) ∧
        ∀ v : unitSphere (n + 1), HasSum (fun k =>
          euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (H k) v)) (g v) := by
  constructor
  · intro hg
    obtain ⟨A, B, hAB, hb, hsum⟩ := (contMDiff_sphere_iff_rapidDecrease hn).1 hg
    obtain ⟨H, hH0, hHs⟩ : ∃ H : ℕ → CliffordPolynomial (n + 1), H 0 = A 0 ∧
        ∀ k, H (k + 1) = A (k + 1) + polynomialPosition (B k) :=
      ⟨fun k => Nat.casesOn k (A 0) fun j => A (j + 1) + polynomialPosition (B j), rfl,
        fun _ => rfl⟩
    have hAh : ∀ k, A k ∈ homogeneousHarmonicSubmodule (n + 1) k := fun k => by
      obtain ⟨h1, h2⟩ := (mem_homogeneousMonogenicSubmodule _).1 (hAB k).1
      exact (mem_homogeneousHarmonicSubmodule _).2
        ⟨h1, PolynomialMonogenic.polynomialHarmonic _ h2⟩
    have hBh : ∀ k, polynomialPosition (B k) ∈ homogeneousHarmonicSubmodule (n + 1) (k + 1) :=
      fun k => (mem_homogeneousHarmonicSubmodule _).2
        ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1
          (hAB k).2).1, polynomialHarmonic_polynomialPosition (hAB k).2⟩
    have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        unitSphere (n + 1) := by simp
    refine ⟨H, fun k => ?_, fun s => ?_, fun v => ?_⟩
    · cases k with
      | zero => rw [hH0]; exact hAh 0
      | succ k => rw [hHs]; exact Submodule.add_mem _ (hAh _) (hBh k)
    · obtain ⟨C, hC⟩ := hb s
      have hC0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0 ⟨_, hu0⟩).1
      refine ⟨2 ^ (s + 1) * C, fun k v => ?_⟩
      cases k with
      | zero =>
        rw [hH0]
        refine (hC 0 v).1.trans ?_
        simp only [Nat.cast_zero, zero_add, one_pow, div_one]
        nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := s + 1)]
      | succ k =>
        rw [hHs, map_add, Pi.add_apply, map_add]
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have h1 := (hC (k + 1) v).1
        have h2 := (hC k v).2
        have hpow : ((((k + 1 : ℕ) : ℝ) + 1)) ^ s ≤ 2 ^ s * ((k : ℝ) + 1) ^ s := by
          rw [← mul_pow]; push_cast
          exact pow_le_pow_left₀ (by positivity) (by linarith) s
        have h2' : C / ((k : ℝ) + 1) ^ s ≤ 2 ^ s * C / (((k + 1 : ℕ) : ℝ) + 1) ^ s := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact (mul_le_mul_of_nonneg_left hpow hC0).trans_eq (by ring)
        have h1' : C / (((k + 1 : ℕ) : ℝ) + 1) ^ s ≤ 2 ^ s * C / (((k + 1 : ℕ) : ℝ) + 1) ^ s := by
          gcongr
          nlinarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := s)]
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ 2 ^ s * C / (((k + 1 : ℕ) : ℝ) + 1) ^ s + 2 ^ s * C / (((k + 1 : ℕ) : ℝ) + 1) ^ s :=
              add_le_add (h1.trans h1') (h2.trans h2')
          _ = _ := by rw [pow_succ]; ring
    · -- the two halves separately
      have hsumm : ∀ (P : ℕ → CliffordPolynomial (n + 1)), (∀ s : ℕ, ∃ C : ℝ, ∀ k,
          ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (P k) v)‖ ≤
            C / ((k : ℝ) + 1) ^ s) →
          Summable fun k => euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (P k) v) := fun P hP => by
        obtain ⟨C, hC⟩ := hP 2
        exact Summable.of_norm_bounded (summable_one_div_nat_add_one_sq.mul_left C) fun k => by
          rw [mul_one_div]; exact hC k
      have ha := hsumm A fun s => let ⟨C, hC⟩ := hb s; ⟨C, fun k => (hC k v).1⟩
      have hb' := hsumm (fun k => polynomialPosition (B k)) fun s =>
        let ⟨C, hC⟩ := hb s; ⟨C, fun k => (hC k v).2⟩
      have hval := (ha.hasSum.add hb'.hasSum).unique (hsum v)
      have hshift : HasSum (fun k => Nat.casesOn (motive := fun _ => EuclideanCliffordCoordinates
          (n + 1)) k 0 fun j => euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (polynomialPosition (B j)) v))
          (∑' k, euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (polynomialPosition (B k)) v)) := by
        simpa using (hasSum_nat_add_iff (f := fun k => Nat.casesOn (motive := fun _ =>
          EuclideanCliffordCoordinates (n + 1)) k 0 fun j =>
            euclideanCliffordCoordinateEquiv (n + 1)
              (sphereRestrict (n + 1) (polynomialPosition (B j)) v)) 1).1 hb'.hasSum
      rw [← hval]
      convert ha.hasSum.add hshift using 1
      funext k
      cases k with
      | zero => simp [hH0]
      | succ k => simp [hHs, map_add]
  · rintro ⟨H, hH, hb, hsum⟩
    have h := contMDiff_sphere_of_rapidDecrease_harmonic hn
      (f := fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (sphereRadialExtension g ((euclideanSpaceEquiv (n + 1)).symm y))) hH hb (fun v => by
        rw [cliffordCoordinates_apply]
        simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
        rw [sphereRadialExtension_coe g v]
        exact hsum v)
    convert h using 1
    funext v
    simp only [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply,
      sphereRadialExtension_coe]

end CliffordAnalysis
