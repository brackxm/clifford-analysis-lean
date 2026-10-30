/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereTrace
public import CliffordAnalysis.Harmonic.OuterExpansion
public import CliffordAnalysis.Harmonic.SphericalExpansion

/-!
# The expansions of a function monogenic off the sphere

[BDS82, 28.9 (iv′), p. 222], at the level of functions: an analytic functional `T` on the unit
sphere is represented by its Cauchy transform `T̂`, monogenic on `ℝ^{n+1} ∖ S^n` and vanishing at
infinity (28.6, `AnalyticFunctional/AnalyticFunctionalsSphere.lean`), and (iv′) describes `T` by the
surface spherical monogenics `Pₖ T`, `Qₖ T` of the expansions of `T̂` inside and outside the sphere
(28.2), with `sup_S |Pₖ T|, sup_S |Qₖ T| ≤ C_ε e^{εk}` for every `ε > 0`. Here, `n + 1 ≥ 3`:

* `exists_hasSum_of_monogenic_off_sphere` — for `f` monogenic on `ℝ^{n+1} ∖ S^n` and vanishing at
  infinity, `f = ∑ₖ Aₖ` on the open unit ball (the Taylor series at `0`,
  `hasSum_cliffordTaylorTerm_of_ball_subset`) and `f = ∑ₖ x Bₖ/|x|^{n+1+2k}` outside it (the
  Laurent expansion at infinity, `exists_hasSum_outerMonogenic`), `Aₖ, Bₖ ∈ M_k`, with
  `|Aₖ|_S|, |(x Bₖ)|_S| ≤ C_ε e^{εk}` on `S` for every `ε > 0`: the terms are bounded by a summable
  sequence on the spheres of radius `e^{∓ε}` (`exists_summable_norm_cliffordTaylorTerm_le`, the
  normal convergence of the outer expansion), and homogeneity moves the bound to `S`
  (`realize_smul_eq_smul_sphereRestrict`, `outerTerm_eq`).
* `smoothMonogenicOnNhd_tsum_of_local_bound` — a series of monogenic functions with local
  summable bounds is monogenic (Weierstrass).
* `outerMonogenicTerm`, `norm_cliffordCoordinatesL2_realize_le`,
  `norm_cliffordCoordinatesL2_outerMonogenicTerm_le` — inner terms on balls `|z| ≤ ρ` and outer
  terms outside `|z| ≥ ρ`, bounded by `ρ^k` and `ρ^{−(n+k)}` times their sup on `S`.
* `exists_monogenic_off_sphere_of_subexponential` — **the converse**: `Aₖ, Bₖ ∈ M_k` with
  `|Aₖ|_S|, |(x Bₖ)|_S| ≤ C_ε e^{εk}` for every `ε > 0` give the function `∑ₖ Aₖ` in the ball,
  `∑ₖ x Bₖ/|x|^{n+1+2k}` outside, monogenic on `ℝ^{n+1} ∖ S^n` and vanishing at infinity: the
  series converge locally uniformly on either side (`ε` chosen with `ρ e^ε < 1`, resp.
  `e^ε < ρ`), and outside `|x| ≥ 2` the sum is at most `4 C |x|^{−n}`.

## Deviations from the source

The functionals and their topology are not formalized: the statement is about the function `f`
that represents a functional, and the coefficients are those of its expansions, which are the
source's `Pₖ T`, `Qₖ T` of (28.2) for `f = T̂`; that identification is not proved here. The
bound is written `C_ε e^{εk}`, the source's form. The two directions are separate theorems, the
inner and outer expansions stated in coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The expansions of a function monogenic off the sphere** [BDS82, 28.9 (iv′), p. 222], at the
level of the Cauchy transforms of analytic functionals, `n + 1 ≥ 3`: for `f` monogenic on
`ℝ^{n+1} ∖ S^n` and vanishing at infinity, `f = ∑ₖ Aₖ` inside the unit ball and
`f = ∑ₖ x Bₖ/|x|^{n+1+2k}` outside, `Aₖ, Bₖ ∈ M_k`, and the surface spherical monogenics
`Pₖ = Aₖ|_S`, `Qₖ = (x Bₖ)|_S` satisfy `|Pₖ|, |Qₖ| ≤ C_ε e^{εk}` on `S` for every `ε > 0`. -/
theorem exists_hasSum_of_monogenic_off_sphere (hn : 2 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 2 f {y | euclideanNorm y ≠ 1})
    (hD : EqOn (smoothDirac f) 0 {y | euclideanNorm y ≠ 1})
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    ∃ A B : ℕ → CliffordPolynomial (n + 1),
      (∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
        B k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ y, euclideanNorm y < 1 → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
        (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates f y)) ∧
      (∀ y, 1 < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
        ((euclideanNorm y ^ (n + 1 + 2 * k))⁻¹ •
          (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) y *
            cliffordPolynomialRealize (n + 1) (B k) y))) (cliffordCoordinates f y)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
        ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖ ≤
            C * Real.exp (ε * k) ∧
          ‖euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤ C * Real.exp (ε * k) := by
  set Ω : Set (EuclideanPoint (n + 1)) := {y | euclideanNorm y ≠ 1} with hΩ
  have hΩo : IsOpen Ω := isOpen_ne_fun continuous_euclideanNorm continuous_const
  -- the inner expansion: the Taylor series at `0`
  have hball : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ⊆ euclideanSpaceEquiv (n + 1) ⁻¹' Ω :=
    fun x hx => by
      show euclideanNorm (euclideanSpaceEquiv (n + 1) x) ≠ 1
      rw [euclideanNorm_euclideanSpaceEquiv]
      rw [mem_ball_zero_iff] at hx
      exact hx.ne
  have h0 : euclideanSpaceEquiv (n + 1) (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ Ω :=
    hball (mem_ball_self one_pos)
  choose Q hQ hQe using fun k => exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm
    (by omega) hΩo hf hD h0 k
  have hsub : {y : EuclideanPoint (n + 1) | 1 < euclideanNorm y} ⊆ Ω := fun y hy =>
    (ne_of_lt hy).symm
  obtain ⟨B, hBm, hBsum, hBb⟩ := exists_hasSum_outerMonogenic (n := n + 1) (by omega) one_pos
    (ContDiffOn.mono hf hsub) (hD.mono hsub) hlim
  have hAm : ∀ k, ((k.factorial : ℝ))⁻¹ • Q k ∈ homogeneousMonogenicSubmodule (n + 1) k :=
    fun k => Submodule.smul_mem _ _ (hQ k)
  have hAh : ∀ k, ((k.factorial : ℝ))⁻¹ • Q k ∈ homogeneousCliffordSubmodule (n + 1) k :=
    fun k => ((mem_homogeneousMonogenicSubmodule _).1 (hAm k)).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k :=
    fun k => ((mem_homogeneousMonogenicSubmodule _).1 (hBm k)).1
  -- the inner terms, in coordinates
  have hterm : ∀ k (x : EuclideanSpace ℝ (Fin (n + 1))),
      ((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) (x - 0) =
        euclideanCliffordCoordinateEquiv (n + 1) (cliffordPolynomialRealize (n + 1)
          (((k.factorial : ℝ))⁻¹ • Q k) (euclideanSpaceEquiv (n + 1) x)) := fun k x => by
    rw [sub_zero, ← hQe k, map_smul, Pi.smul_apply, map_smul]
    rfl
  refine ⟨fun k => ((k.factorial : ℝ))⁻¹ • Q k, B, fun k => ⟨hAm k, hBm k⟩, fun y hy => ?_,
    hBsum, fun ε hε => ?_⟩
  · have hx : (euclideanSpaceEquiv (n + 1)).symm y ∈
        ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      rw [mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm]
      exact hy
    have h := hasSum_cliffordTaylorTerm_of_ball_subset (by omega) hΩo hf hD hball hx
    simp only [hterm, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  · -- the inner bound, on the sphere of radius `e^{−ε}`
    set ρ := Real.exp (-ε) with hρ
    have hρ0 : 0 < ρ := Real.exp_pos _
    have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
    obtain ⟨M, hMs, hM⟩ := exists_summable_norm_cliffordTaylorTerm_le (by omega) hΩo hf hD hball
      hρ1
    -- the outer bound, on the sphere of radius `e^{ε}`
    set ρ' := Real.exp ε with hρ'
    have hρ'1 : 1 < ρ' := Real.one_lt_exp_iff.2 hε
    obtain ⟨M', hM's, hM'⟩ := hBb ρ' hρ'1
    have hM0 : ∀ k, 0 ≤ M k := fun k =>
      (norm_nonneg _).trans (hM k 0 (mem_closedBall_self hρ0.le))
    have hM'0 : ∀ k, 0 ≤ M' k := fun k => by
      have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
          unitSphere (n + 1) := by simp
      exact (norm_nonneg _).trans (hM' k (ρ' • euclideanSpaceEquiv (n + 1)
        (⟨_, hu0⟩ : unitSphere (n + 1)))
        (by rw [euclideanNorm_smul_euclideanSpaceEquiv (by positivity)]))
    refine ⟨∑' k, M k + Real.exp (ε * n) * ∑' k, M' k, fun k v => ⟨?_, ?_⟩⟩
    · have hv := hM k (ρ • (v : EuclideanSpace ℝ (Fin (n + 1)))) (by
        rw [mem_closedBall_zero_iff, norm_smul, mem_unitSphere_iff.1 v.2, Real.norm_of_nonneg
          hρ0.le, mul_one])
      rw [hterm, (euclideanSpaceEquiv (n + 1)).map_smul,
        realize_smul_eq_smul_sphereRestrict (hAh k), map_smul, norm_smul,
        Real.norm_of_nonneg (pow_nonneg hρ0.le _)] at hv
      have hρk : ρ ^ k * Real.exp (ε * k) = 1 := by
        rw [hρ, ← Real.exp_nat_mul, ← Real.exp_add]; simp; ring_nf
      have hMk : M k ≤ ∑' j, M j + Real.exp (ε * n) * ∑' j, M' j :=
        (hMs.le_tsum k fun j _ => hM0 j).trans (le_add_of_nonneg_right
          (mul_nonneg (Real.exp_pos _).le (tsum_nonneg hM'0)))
      calc _ = ρ ^ k * ‖euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) ((k.factorial : ℝ)⁻¹ • Q k) v)‖ * Real.exp (ε * k) := by
            beta_reduce
            rw [mul_right_comm, hρk, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hv.trans hMk) (Real.exp_pos _).le
    · have hv := hM' k (ρ' • euclideanSpaceEquiv (n + 1) v)
        (by rw [euclideanNorm_smul_euclideanSpaceEquiv (by positivity)])
      rw [outerTerm_eq (hBh k) (by positivity), map_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg (by positivity) _))] at hv
      have hpos : 0 < ρ' ^ (n + k) := pow_pos (by positivity) _
      have hρ'n : ρ' ^ (n + k) = Real.exp (ε * n) * Real.exp (ε * k) := by
        rw [hρ', ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      have hM'k : Real.exp (ε * n) * M' k ≤ ∑' j, M j + Real.exp (ε * n) * ∑' j, M' j :=
        (mul_le_mul_of_nonneg_left (hM's.le_tsum k fun j _ => hM'0 j) (Real.exp_pos _).le).trans
          (le_add_of_nonneg_left (tsum_nonneg hM0))
      calc _ = ρ' ^ (n + k) * ((ρ' ^ (n + k))⁻¹ * ‖euclideanCliffordCoordinateEquiv (n + 1)
            (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ ρ' ^ (n + k) * M' k := mul_le_mul_of_nonneg_left hv hpos.le
        _ = Real.exp (ε * n) * M' k * Real.exp (ε * k) := by rw [hρ'n]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hM'k (Real.exp_pos _).le


/-- **A series of monogenic functions with local summable bounds is monogenic**, `n + 1 ≥ 2`: if
each `Fₖ` is monogenic on an open `Ω` and near every point of `Ω` the coordinates of the `Fₖ`
are bounded by a summable sequence, then `x ↦ ∑ₖ Fₖ(x)`, in coordinates, is monogenic on `Ω`
(Weierstrass, `smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum`). -/
theorem smoothMonogenicOnNhd_tsum_of_local_bound (hn : 1 ≤ n)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hF : ∀ k, SmoothMonogenicOnNhd (F k) Ω)
    (hloc : ∀ y ∈ euclideanSpaceEquiv (n + 1) ⁻¹' Ω, ∃ U ∈ 𝓝 y, ∃ M : ℕ → ℝ, Summable M ∧
      ∀ k, ∀ z ∈ U, ‖cliffordCoordinatesL2 (F k) z‖ ≤ M k) :
    SmoothMonogenicOnNhd (fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (∑' k, euclideanCliffordCoordinateEquiv (n + 1) (F k x))) Ω := by
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (∑' k, euclideanCliffordCoordinateEquiv (n + 1) (F k x)) with hfdef
  have hFm : ∀ k, CliffordContDiffOn 2 (F k) Ω ∧ EqOn (smoothDirac (F k)) 0 Ω := fun k => by
    obtain ⟨hs, hd⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 (hF k)
    exact ⟨hs.cliffordContDiffOn 2, hd⟩
  have hfL2 : cliffordCoordinatesL2 f = fun x => ∑' k, cliffordCoordinatesL2 (F k) x := by
    funext x
    simp [hfdef, cliffordCoordinatesL2, cliffordCoordinates]
  have hpart : ∀ N, cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, F k x) =
      fun y => ∑ k ∈ Finset.range N, cliffordCoordinatesL2 (F k) y := fun N => by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates, map_sum]
  have hconv : TendstoLocallyUniformlyOn
      (fun N => cliffordCoordinatesL2 (fun x => ∑ k ∈ Finset.range N, F k x))
      (cliffordCoordinatesL2 f) atTop (euclideanSpaceEquiv (n + 1) ⁻¹' Ω) := by
    simp_rw [hpart]
    rw [hfL2]
    refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun y hy => ?_
    obtain ⟨U, hU, M, hMs, hMb⟩ := hloc y hy
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, tendstoUniformlyOn_tsum_nat hMs hMb⟩
  obtain ⟨⟨hs, hd⟩, -⟩ := smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn_sum
    (by omega : 2 ≤ n + 1) hΩ hFm hconv
  exact smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) hΩ hs hd


/-- An inner term on a ball, from its bound on the sphere: `|A(z)| ≤ ρ^k M` for `|z| ≤ ρ`. -/
theorem norm_cliffordCoordinatesL2_realize_le {k : ℕ} {A : CliffordPolynomial (n + 1)}
    (hA : A ∈ homogeneousCliffordSubmodule (n + 1) k) {M : ℝ}
    (hM : ∀ v : unitSphere (n + 1),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) A v)‖ ≤ M)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : ‖z‖ ≤ ρ) :
    ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) A) z‖ ≤ ρ ^ k * M := by
  obtain ⟨v, hv⟩ := exists_norm_realize_le hA hρ hz
  rw [realize_smul_eq_smul_sphereRestrict hA, map_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hρ k)] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (hM v) (pow_nonneg hρ k))

/-- The outer term `x B/|x|^{n+1+2k}`. -/
def outerMonogenicTerm (B : CliffordPolynomial (n + 1)) (k : ℕ) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun x => (euclideanNorm x ^ (n + 1 + 2 * k))⁻¹ •
    (CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) x * cliffordPolynomialRealize (n + 1) B x)

/-- An outer term outside a ball, from its bound on the sphere:
`|x B/|x|^{n+1+2k}| ≤ ρ^{−(n+k)} M` for `|z| ≥ ρ`. -/
theorem norm_cliffordCoordinatesL2_outerMonogenicTerm_le {k : ℕ} {B : CliffordPolynomial (n + 1)}
    (hB : B ∈ homogeneousCliffordSubmodule (n + 1) k) {M : ℝ}
    (hM : ∀ v : unitSphere (n + 1), ‖euclideanCliffordCoordinateEquiv (n + 1)
      (sphereRestrict (n + 1) (polynomialPosition B) v)‖ ≤ M)
    {ρ : ℝ} (hρ : 0 < ρ) {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : ρ ≤ ‖z‖) :
    ‖cliffordCoordinatesL2 (outerMonogenicTerm B k) z‖ ≤ (ρ ^ (n + k))⁻¹ * M := by
  obtain ⟨v, hv⟩ := exists_norm_outerTerm_le hB hρ hz
  have e : ‖euclideanCliffordCoordinateEquiv (n + 1) ((ρ ^ (n + k))⁻¹ •
      sphereRestrict (n + 1) (polynomialPosition B) v)‖ = (ρ ^ (n + k))⁻¹ *
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition B) v)‖ := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (pow_nonneg hρ.le _))]
  rw [outerTerm_eq hB hρ, e] at hv
  have hq : (ρ / ‖z‖) ^ n ≤ 1 := pow_le_one₀ (div_nonneg hρ.le (norm_nonneg _))
    ((div_le_one (hρ.trans_le hz)).2 hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM v)
  calc ‖cliffordCoordinatesL2 (outerMonogenicTerm B k) z‖ ≤ _ := hv
    _ ≤ 1 * ((ρ ^ (n + k))⁻¹ * M) := by
        gcongr
        exact hM v
    _ = _ := one_mul _

/-- **Conversely, subexponential coefficients give a function monogenic off the sphere**
[BDS82, 28.9 (iv′), p. 222], `n + 1 ≥ 3`: for `Aₖ, Bₖ ∈ M_k` with
`|Aₖ|_S|, |(x Bₖ)|_S| ≤ C_ε e^{εk}` for every `ε > 0`, the function equal to `∑ₖ Aₖ` in the unit
ball and to `∑ₖ x Bₖ/|x|^{n+1+2k}` outside it is monogenic on `ℝ^{n+1} ∖ S^n` and vanishes at
infinity. -/
theorem exists_monogenic_off_sphere_of_subexponential (hn : 2 ≤ n)
    {A B : ℕ → CliffordPolynomial (n + 1)}
    (hAB : ∀ k, A k ∈ homogeneousMonogenicSubmodule (n + 1) k ∧
      B k ∈ homogeneousMonogenicSubmodule (n + 1) k)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ k (v : unitSphere (n + 1)),
      ‖euclideanCliffordCoordinateEquiv (n + 1) (sphereRestrict (n + 1) (A k) v)‖ ≤
          C * Real.exp (ε * k) ∧
        ‖euclideanCliffordCoordinateEquiv (n + 1)
          (sphereRestrict (n + 1) (polynomialPosition (B k)) v)‖ ≤ C * Real.exp (ε * k)) :
    ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      SmoothMonogenicOnNhd f {y | euclideanNorm y ≠ 1} ∧
      Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0) ∧
      (∀ y, euclideanNorm y < 1 → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
        (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates f y)) ∧
      ∀ y, 1 < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv (n + 1)
        (outerMonogenicTerm (B k) k y)) (cliffordCoordinates f y) := by
  have hAh : ∀ k, A k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).1
  have hBh : ∀ k, B k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).1
  -- monogenicity of the terms
  have hAm : ∀ k, SmoothMonogenicOnNhd (cliffordPolynomialRealize (n + 1) (A k)) univ :=
    fun k x _ => (polynomialMonogenic_realize_smoothMonogenic
      ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).1).2).smoothMonogenicAt x
  have hBm : ∀ k, SmoothMonogenicOnNhd (outerMonogenicTerm (B k) k) {y | 1 < euclideanNorm y} :=
    fun k x hx => by
      have hx0 : x ≠ 0 := fun h => by
        rw [h] at hx
        simp [euclideanNorm, euclideanNormSq] at hx
        linarith
      have h2 := (polynomialMonogenic_realize_smoothMonogenic
        ((mem_homogeneousMonogenicSubmodule _).1 (hAB k).2).2).smoothInversion x hx0
      have he : outerMonogenicTerm (B k) k =
          smoothInversion (cliffordPolynomialRealize (n + 1) (B k)) := by
        funext y; exact outerTerm_eq_smoothInversion (hBh k) y
      rw [he]; exact h2
  -- the local bounds
  have hinner : ∀ ρ : ℝ, 0 ≤ ρ → ρ < 1 → ∃ M : ℕ → ℝ, Summable M ∧ ∀ k
      (z : EuclideanSpace ℝ (Fin (n + 1))), ‖z‖ ≤ ρ →
        ‖cliffordCoordinatesL2 (cliffordPolynomialRealize (n + 1) (A k)) z‖ ≤ M k := by
    intro ρ hρ0 hρ1
    obtain ⟨C, hC⟩ := hb (Real.log (2 / (1 + ρ))) (Real.log_pos (by
      rw [lt_div_iff₀ (by linarith)]; linarith))
    have hq : ρ * Real.exp (Real.log (2 / (1 + ρ))) < 1 := by
      rw [Real.exp_log (by positivity), mul_div_assoc', div_lt_one (by linarith)]
      linarith
    refine ⟨fun k => C * (ρ * Real.exp (Real.log (2 / (1 + ρ)))) ^ k,
      (summable_geometric_of_lt_one (by positivity) hq).mul_left C, fun k z hz => ?_⟩
    refine (norm_cliffordCoordinatesL2_realize_le (hAh k) (fun v => (hC k v).1) hρ0 hz).trans
      (le_of_eq ?_)
    beta_reduce
    rw [mul_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) (Real.log _)]
    ring
  have houter : ∀ ρ : ℝ, 1 < ρ → ∃ M : ℕ → ℝ, Summable M ∧ ∀ k
      (z : EuclideanSpace ℝ (Fin (n + 1))), ρ ≤ ‖z‖ →
        ‖cliffordCoordinatesL2 (outerMonogenicTerm (B k) k) z‖ ≤ M k := by
    intro ρ hρ1
    have hρ0 : 0 < ρ := by linarith
    obtain ⟨C, hC⟩ := hb (Real.log ((1 + ρ) / 2)) (Real.log_pos (by
      rw [lt_div_iff₀ (by norm_num)]; linarith))
    have hq : Real.exp (Real.log ((1 + ρ) / 2)) / ρ < 1 := by
      rw [Real.exp_log (by positivity), div_lt_one hρ0]
      linarith
    refine ⟨fun k => (ρ ^ n)⁻¹ * C * (Real.exp (Real.log ((1 + ρ) / 2)) / ρ) ^ k,
      (summable_geometric_of_lt_one (by positivity) hq).mul_left _, fun k z hz => ?_⟩
    refine (norm_cliffordCoordinatesL2_outerMonogenicTerm_le (hBh k) (fun v => (hC k v).2)
      hρ0 hz).trans (le_of_eq ?_)
    beta_reduce
    rw [div_pow, ← Real.exp_nat_mul, mul_comm (k : ℝ) (Real.log _), pow_add]
    field_simp
  set 𝔈' := euclideanCliffordCoordinateEquiv (n + 1) with h𝔈
  set fi : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => 𝔈'.symm (∑' k, 𝔈' (cliffordPolynomialRealize (n + 1) (A k) x)) with hfi
  set fo : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => 𝔈'.symm (∑' k, 𝔈' (outerMonogenicTerm (B k) k x)) with hfo
  have hIo : IsOpen {y : EuclideanPoint (n + 1) | euclideanNorm y < 1} :=
    isOpen_lt continuous_euclideanNorm continuous_const
  have hOo : IsOpen {y : EuclideanPoint (n + 1) | 1 < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hmi : SmoothMonogenicOnNhd fi {y | euclideanNorm y < 1} := by
    refine smoothMonogenicOnNhd_tsum_of_local_bound (by omega) hIo
      (fun k => (hAm k).mono (subset_univ _)) fun y hy => ?_
    have hy' : ‖y‖ < 1 := by
      have : euclideanNorm (euclideanSpaceEquiv (n + 1) y) < 1 := hy
      rwa [euclideanNorm_euclideanSpaceEquiv] at this
    obtain ⟨M, hMs, hM⟩ := hinner ((‖y‖ + 1) / 2) (by positivity) (by linarith)
    refine ⟨{z | ‖z‖ < (‖y‖ + 1) / 2}, (isOpen_lt continuous_norm continuous_const).mem_nhds
      (by show ‖y‖ < _; linarith), M, hMs, fun k z hz => hM k z (le_of_lt hz)⟩
  have hmo : SmoothMonogenicOnNhd fo {y | 1 < euclideanNorm y} := by
    refine smoothMonogenicOnNhd_tsum_of_local_bound (by omega) hOo hBm fun y hy => ?_
    have hy' : 1 < ‖y‖ := by
      have : 1 < euclideanNorm (euclideanSpaceEquiv (n + 1) y) := hy
      rwa [euclideanNorm_euclideanSpaceEquiv] at this
    obtain ⟨M, hMs, hM⟩ := houter ((1 + ‖y‖) / 2) (by linarith)
    refine ⟨{z | (1 + ‖y‖) / 2 < ‖z‖}, (isOpen_lt continuous_const continuous_norm).mem_nhds
      (by show _ < ‖y‖; linarith), M, hMs, fun k z hz => hM k z (le_of_lt hz)⟩
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun x => if euclideanNorm x < 1 then fi x else fo x with hf
  have hfi_eq : ∀ x, euclideanNorm x < 1 → f x = fi x := fun x hx => by simp [hf, hx]
  have hfo_eq : ∀ x, 1 < euclideanNorm x → f x = fo x := fun x hx => by
    simp [hf, not_lt.2 hx.le]
  -- the sums
  have hsumi : ∀ y, euclideanNorm y < 1 → HasSum (fun k => 𝔈'
      (cliffordPolynomialRealize (n + 1) (A k) y)) (cliffordCoordinates f y) := fun y hy => by
    obtain ⟨M, hMs, hM⟩ := hinner (euclideanNorm y) (euclideanNorm_nonneg y) hy
    have hs : Summable fun k => 𝔈' (cliffordPolynomialRealize (n + 1) (A k) y) :=
      Summable.of_norm_bounded hMs fun k => by
        have := hM k ((euclideanSpaceEquiv (n + 1)).symm y)
          (by rw [norm_euclideanSpaceEquiv_symm])
        simpa [cliffordCoordinatesL2, cliffordCoordinates] using this
    rw [cliffordCoordinates_apply, hfi_eq y hy, hfi]
    show HasSum _ (𝔈' (𝔈'.symm _))
    rw [LinearEquiv.apply_symm_apply]
    exact hs.hasSum
  have hsumo : ∀ y, 1 < euclideanNorm y → HasSum (fun k => 𝔈'
      (outerMonogenicTerm (B k) k y)) (cliffordCoordinates f y) := fun y hy => by
    obtain ⟨M, hMs, hM⟩ := houter (euclideanNorm y) hy
    have hs : Summable fun k => 𝔈' (outerMonogenicTerm (B k) k y) :=
      Summable.of_norm_bounded hMs fun k => by
        have := hM k ((euclideanSpaceEquiv (n + 1)).symm y)
          (by rw [norm_euclideanSpaceEquiv_symm])
        simpa [cliffordCoordinatesL2, cliffordCoordinates] using this
    rw [cliffordCoordinates_apply, hfo_eq y hy, hfo]
    show HasSum _ (𝔈' (𝔈'.symm _))
    rw [LinearEquiv.apply_symm_apply]
    exact hs.hasSum
  refine ⟨f, fun x hx => ?_, ?_, hsumi, hsumo⟩
  · rcases lt_or_gt_of_ne (show euclideanNorm x ≠ 1 from hx) with h | h
    · refine (hmi x h).congr_of_eventuallyEq ?_
      filter_upwards [hIo.mem_nhds h] with y hy
      exact (hfi_eq y hy).symm
    · refine (hmo x h).congr_of_eventuallyEq ?_
      filter_upwards [hOo.mem_nhds h] with y hy
      exact (hfo_eq y hy).symm
  · -- vanishing at infinity
    obtain ⟨C, hC⟩ := hb (Real.log (3 / 2)) (Real.log_pos (by norm_num))
    have hu0 : (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        unitSphere (n + 1) := by simp
    have hC0 : 0 ≤ C := by
      have h := (norm_nonneg _).trans (hC 0 ⟨_, hu0⟩).1
      simpa using h
    have hnorm : Tendsto (fun x : EuclideanPoint (n + 1) => euclideanNorm x) (cocompact _)
        atTop :=
      tendsto_atTop_mono norm_le_euclideanNorm tendsto_norm_cocompact_atTop
    have hg : Tendsto (fun x : EuclideanPoint (n + 1) => 4 * C * (euclideanNorm x ^ n)⁻¹)
        (cocompact _) (𝓝 0) := by
      have := ((tendsto_pow_atTop (by omega : n ≠ 0)).comp hnorm).inv_tendsto_atTop
      simpa using this.const_mul (4 * C)
    refine squeeze_zero_norm' ?_ hg
    filter_upwards [hnorm.eventually_ge_atTop 2] with x hx
    have hx1 : 1 < euclideanNorm x := by linarith
    have hx0 : 0 < euclideanNorm x := by linarith
    set q := (3 / 2) / euclideanNorm x with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 3 / 4 := by
      rw [hq, div_le_iff₀ hx0]; linarith
    have hbd : ∀ k, ‖𝔈' (outerMonogenicTerm (B k) k x)‖ ≤
        (euclideanNorm x ^ n)⁻¹ * C * q ^ k := fun k => by
      have h := norm_cliffordCoordinatesL2_outerMonogenicTerm_le (hBh k) (fun v => (hC k v).2)
        hx0 (z := (euclideanSpaceEquiv (n + 1)).symm x) (by rw [norm_euclideanSpaceEquiv_symm])
      simp only [cliffordCoordinatesL2, cliffordCoordinates, ContinuousLinearEquiv.apply_symm_apply]
        at h
      refine h.trans (le_of_eq ?_)
      rw [hq, div_pow, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log (by norm_num),
        pow_add]
      field_simp
    have hgs : Summable fun k => (euclideanNorm x ^ n)⁻¹ * C * q ^ k :=
      (summable_geometric_of_lt_one hq0 (by linarith)).mul_left _
    rw [(hsumo x hx1).tsum_eq.symm]
    calc ‖∑' k, 𝔈' (outerMonogenicTerm (B k) k x)‖
        ≤ ∑' k, (euclideanNorm x ^ n)⁻¹ * C * q ^ k :=
          tsum_of_norm_bounded hgs.hasSum hbd
      _ = (euclideanNorm x ^ n)⁻¹ * C * (1 - q)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 (by linarith)]
      _ ≤ (euclideanNorm x ^ n)⁻¹ * C * 4 := by
          gcongr
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
      _ = 4 * C * (euclideanNorm x ^ n)⁻¹ := by ring

end CliffordAnalysis
