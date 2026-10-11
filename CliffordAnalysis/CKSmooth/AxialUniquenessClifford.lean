/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CKSmooth.AxialUniqueness
import CliffordAnalysis.CKSmooth.GeneralizedCKExtension
import CliffordAnalysis.Axial.FueterSceLocal

/-!
# Axial monogenic functions with Clifford-valued coefficients

[DDG23, Theorem 2.10 (uniqueness) and Definition 2.8, p. 7]. The source's axial monogenic functions
are `A(x₀, |x|) + ω B(x₀, |x|)` with `A`, `B` valued in the Clifford algebra; written in the basis
`e_S` on the right, such a function is

`F = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`

with real `a_S`, `b_S`. `CKSmooth/AxialUniqueness.lean` treats one real pair. Here:

* `smoothCKDirac_sum_mul_const` — `(∂₀ + D)(∑ᵢ Gᵢ cᵢ) = ∑ᵢ ((∂₀ + D) Gᵢ) cᵢ` at a point where the
  `Gᵢ` are differentiable;
* `axialCauchyRiemann_of_smoothCKMonogenicOnNhd_sum` — if `F` is monogenic on `axialDomain n U`,
  then every pair `(a_S, b_S)` satisfies the axial Cauchy–Riemann system on `s ≥ 0`: at `±x` the
  values `α + x β` and `α − x β` of `(∂₀ + D) F` vanish, with
  `α = ∑ (∂₀ a_S − n b_S − 2s ∂_s b_S) e_S` and `β = ∑ (∂₀ b_S + 2 ∂_s a_S) e_S`, so `α = 0` and
  `x β = 0`;
* `eqOn_zero_of_sum_smoothAxial_axis` — **an axial monogenic function with Clifford-valued
  coefficients vanishing on the axis vanishes**, every `n ≥ 1`: each pair is then monogenic, and
  `eqOn_zero_of_smoothAxial_axis` applies to it.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- **`∂₀ + D` of a sum of functions times constants**, at a point where they are differentiable. -/
theorem smoothCKDirac_sum_mul_const {ι : Type*} (s : Finset ι)
    {G : ι → ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n} (c : ι → EuclideanCliffordAlgebra n)
    {p : ℝ × EuclideanPoint n} (hG : ∀ i ∈ s, DifferentiableAt ℝ (ckCoordinates (G i)) p) :
    smoothCKDirac (fun q => ∑ i ∈ s, G i q * c i) p = ∑ i ∈ s, smoothCKDirac (G i) p * c i := by
  set R : ι → EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    fun i => cliffordCoordinateMulRight (c i)
  have hcoord : ckCoordinates (fun q => ∑ i ∈ s, G i q * c i) =
      fun q => ∑ i ∈ s, R i (ckCoordinates (G i) q) := by
    funext q
    simp [R, cliffordCoordinateMulRight_apply, ckCoordinates, map_sum]
  have hdiff : ∀ i ∈ s, DifferentiableAt ℝ (fun q => R i (ckCoordinates (G i) q)) p :=
    fun i hi => (R i).differentiableAt.comp p (hG i hi)
  have hD : DifferentiableAt ℝ (ckCoordinates (fun q => ∑ i ∈ s, G i q * c i)) p := by
    rw [hcoord]; exact DifferentiableAt.fun_sum hdiff
  have hfd : fderiv ℝ (ckCoordinates (fun q => ∑ i ∈ s, G i q * c i)) p =
      ∑ i ∈ s, (R i).comp (fderiv ℝ (ckCoordinates (G i)) p) := by
    rw [hcoord, fderiv_fun_sum hdiff]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact ((R i).hasFDerivAt.comp p (hG i hi).hasFDerivAt).fderiv
  have hcomm : ∀ i j v, cliffordCoordinateMulι j (R i v) = R i (cliffordCoordinateMulι j v) := by
    intro i j v
    simp [R, cliffordCoordinateMulRight_apply, cliffordCoordinateMulι, mul_assoc]
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_smoothCKDirac hD, hfd, map_sum]
  simp only [sum_apply, ContinuousLinearMap.comp_apply, map_sum, hcomm]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : 𝔈 (smoothCKDirac (G i) p * c i) = R i (𝔈 (smoothCKDirac (G i) p)) := by
    simp [R, cliffordCoordinateMulRight_apply]
  rw [h1, euclideanCliffordCoordinateEquiv_smoothCKDirac (hG i hi), map_add, map_sum]

/-- `(∂₀ + D)(a + x b)` at a point of `axialDomain n U`, for `a`, `b` smooth on `U` only. -/
theorem smoothCKDirac_smoothAxial_of_mem {U : Set (ℝ × ℝ)} (hU : IsOpen U) {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) {p : ℝ × EuclideanPoint n}
    (hp : p ∈ axialDomain n U) :
    smoothCKDirac (smoothAxial n a b) p =
      (axialTimeDeriv a (p.1, euclideanSqNorm p.2) - n * b (p.1, euclideanSqNorm p.2) -
          2 * euclideanSqNorm p.2 * axialRadialDeriv b (p.1, euclideanSqNorm p.2)) • 1 +
        (axialTimeDeriv b (p.1, euclideanSqNorm p.2) +
          2 * axialRadialDeriv a (p.1, euclideanSqNorm p.2)) • ιₙ p.2 := by
  have hq : (p.1, euclideanSqNorm p.2) ∈ U := hp
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn ha hU hq
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn hb hU hq
  rw [smoothCKDirac_congr_of_eventuallyEq (smoothAxial_eventuallyEq haa' hbb'),
    smoothCKDirac_smoothAxial (ha'.differentiable (by simp)) (hb'.differentiable (by simp))]
  simp only [smoothAxial]
  rw [(axialTimeDeriv_eventuallyEq haa').eq_of_nhds, hbb'.eq_of_nhds,
    (axialRadialDeriv_eventuallyEq hbb').eq_of_nhds, (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds,
    (axialRadialDeriv_eventuallyEq haa').eq_of_nhds]

theorem contDiffOn_ckCoordinates_smoothAxial {U : Set (ℝ × ℝ)} {a b : ℝ × ℝ → ℝ}
    (ha : ContDiffOn ℝ ∞ a U) (hb : ContDiffOn ℝ ∞ b U) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothAxial n a b)) (axialDomain n U) := by
  have h := contDiffOn_ckCoordinates_smoothAxialMul (n := n) ha hb (Q := fun _ => 1) contDiff_const
  have he : smoothAxialMul n a b (fun _ => 1) = smoothAxial n a b := by
    funext p; simp [smoothAxialMul_apply, smoothAxial]
  rwa [he] at h

/-- The coordinates of `∑_S r_S e_S` are `r`. -/
theorem euclideanCliffordCoordinateEquiv_sum_smul_basis (r : Finset (Fin n) → ℝ) :
    𝔈 (∑ S, r S • euclideanCliffordBasis n S) = r := by
  classical
  funext B
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single B]
  · rw [map_smul, Pi.smul_apply, show 𝔈 (euclideanCliffordBasis n B) B =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n B) B from rfl,
      Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  · intro S _ hS
    rw [map_smul, Pi.smul_apply, show 𝔈 (euclideanCliffordBasis n S) B =
      (euclideanCliffordBasis n).repr (euclideanCliffordBasis n S) B from rfl,
      Module.Basis.repr_self, Finsupp.single_apply, ite_eq_right_iff.2 (fun h => absurd h hS),
      smul_zero]
  · simp

/-- **Monogenicity of `∑_S (a_S + x b_S) e_S` gives the axial Cauchy–Riemann system for every pair
on `s ≥ 0`**, `n ≥ 1`. -/
theorem axialCauchyRiemann_of_smoothCKMonogenicOnNhd_sum (hn : 1 ≤ n) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) {a b : Finset (Fin n) → ℝ × ℝ → ℝ} (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U)
    (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {q : ℝ × ℝ} (hq : q ∈ U) (hs : 0 ≤ q.2) (S : Finset (Fin n)) :
    axialTimeDeriv (a S) q - n * b S q - 2 * q.2 * axialRadialDeriv (b S) q = 0 ∧
      axialTimeDeriv (b S) q + 2 * axialRadialDeriv (a S) q = 0 := by
  set V₁ : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q =>
    axialTimeDeriv (a S) q - n * b S q - 2 * q.2 * axialRadialDeriv (b S) q
  set V₂ : Finset (Fin n) → ℝ × ℝ → ℝ := fun S q =>
    axialTimeDeriv (b S) q + 2 * axialRadialDeriv (a S) q
  have hDom : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  -- at a point of the domain, `(∂₀ + D) F = α + x β`
  have hval : ∀ p ∈ axialDomain n U,
      (∑ S, V₁ S (p.1, euclideanSqNorm p.2) • euclideanCliffordBasis n S) +
        ιₙ p.2 * (∑ S, V₂ S (p.1, euclideanSqNorm p.2) • euclideanCliffordBasis n S) = 0 := by
    intro p hp
    have hd : ∀ S ∈ (Finset.univ : Finset (Finset (Fin n))),
        DifferentiableAt ℝ (ckCoordinates (smoothAxial n (a S) (b S))) p := fun S _ =>
      ((contDiffOn_ckCoordinates_smoothAxial (ha S) (hb S)).contDiffAt
        (hDom.mem_nhds hp)).differentiableAt (by simp)
    have h := (hF p hp).2
    rw [smoothCKDirac_sum_mul_const Finset.univ _ hd] at h
    simp only [smoothCKDirac_smoothAxial_of_mem hU (ha _) (hb _) hp] at h
    rw [← h, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm]
  have hpos : ∀ q ∈ U, 0 < q.2 → ∀ S, V₁ S q = 0 ∧ V₂ S q = 0 := by
    intro q hq hs S
    set e : EuclideanPoint n := Pi.single ⟨0, by omega⟩ 1
    set x : EuclideanPoint n := Real.sqrt q.2 • e
    have hxsq : euclideanSqNorm x = q.2 := by
      simp only [euclideanSqNorm, euclideanNormSq, x, e, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj => by simp [hj]) (by simp)]
      simp [Real.sq_sqrt hs.le]
    have hxsq' : euclideanSqNorm (-x) = q.2 := by
      rw [← hxsq]; simp [euclideanSqNorm, euclideanNormSq]
    have hp : (q.1, x) ∈ axialDomain n U := by rw [mem_axialDomain]; simpa [hxsq] using hq
    have hp' : (q.1, -x) ∈ axialDomain n U := by rw [mem_axialDomain]; simpa [hxsq'] using hq
    have h1 := hval _ hp
    have h2 := hval _ hp'
    simp only [hxsq, hxsq', map_neg, neg_mul] at h1 h2
    set α := ∑ S, V₁ S q • euclideanCliffordBasis n S
    set β := ∑ S, V₂ S q • euclideanCliffordBasis n S
    have hα : α = 0 := by
      have h3 : α + α = 0 := by
        calc α + α = (α + ιₙ x * β) + (α + -(ιₙ x * β)) := by abel
          _ = 0 := by rw [h1, h2, add_zero]
      have : (2 : ℝ) • α = 0 := by rw [two_smul]; exact h3
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have hxβ : ιₙ x * β = 0 := by rw [hα, zero_add] at h1; exact h1
    have hβ : β = 0 := by
      have : ιₙ x * (ιₙ x * β) = 0 := by rw [hxβ, mul_zero]
      rw [← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul, hxsq] at this
      exact (smul_eq_zero.1 this).resolve_left (neg_ne_zero.2 hs.ne')
    have hcα := congrFun (euclideanCliffordCoordinateEquiv_sum_smul_basis (fun S => V₁ S q)) S
    have hcβ := congrFun (euclideanCliffordCoordinateEquiv_sum_smul_basis (fun S => V₂ S q)) S
    rw [show (∑ S, V₁ S q • euclideanCliffordBasis n S) = α from rfl, hα, map_zero] at hcα
    rw [show (∑ S, V₂ S q • euclideanCliffordBasis n S) = β from rfl, hβ, map_zero] at hcβ
    exact ⟨hcα.symm, hcβ.symm⟩
  rcases hs.lt_or_eq with hs' | hs'
  · exact hpos q hq hs' S
  -- the boundary `s = 0`, by continuity
  have hcont₁ : ContinuousOn (V₁ S) U :=
    ((contDiffOn_axialTimeDeriv_of_isOpen (ha S) hU).continuousOn.sub
      (continuousOn_const.mul (hb S).continuousOn)).sub
      ((continuousOn_const.mul continuous_snd.continuousOn).mul
        (contDiffOn_axialRadialDeriv_of_isOpen (hb S) hU).continuousOn)
  have hcont₂ : ContinuousOn (V₂ S) U :=
    (contDiffOn_axialTimeDeriv_of_isOpen (hb S) hU).continuousOn.add
      (continuousOn_const.mul (contDiffOn_axialRadialDeriv_of_isOpen (ha S) hU).continuousOn)
  have hcl : q ∈ closure (U ∩ {q : ℝ × ℝ | 0 < q.2}) := by
    rw [mem_closure_iff_nhds]
    intro N hN
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hN (hU.mem_nhds hq))
    have hmem : (q.1, q.2 + ε / 2) ∈ Metric.ball q ε := by
      simp [Prod.dist_eq, abs_of_pos hε, half_lt_self hε, hε]
    refine ⟨(q.1, q.2 + ε / 2), (hball hmem).1, (hball hmem).2, ?_⟩
    show 0 < q.2 + ε / 2
    linarith
  have hzero : ∀ V : ℝ × ℝ → ℝ, ContinuousOn V U → (∀ q ∈ U, 0 < q.2 → V q = 0) → V q = 0 :=
    fun V hV hVz => by
      have h := ((hV.continuousAt (hU.mem_nhds hq)).continuousWithinAt
        (s := U ∩ {q : ℝ × ℝ | 0 < q.2})).mem_closure_image hcl
      have hsub : V '' (U ∩ {q : ℝ × ℝ | 0 < q.2}) ⊆ {0} := by
        rintro _ ⟨q', hq', rfl⟩
        exact hVz q' hq'.1 hq'.2
      simpa using closure_mono hsub h
  exact ⟨hzero (V₁ S) hcont₁ fun q hq hs => (hpos q hq hs S).1,
    hzero (V₂ S) hcont₂ fun q hq hs => (hpos q hq hs S).2⟩

/-- **An axial monogenic function with Clifford-valued coefficients vanishing on the axis
vanishes** [DDG23, Theorem 2.10, p. 7 (uniqueness half); Definition 2.8, p. 7], every `n ≥ 1`:
`F = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S`, `a_S`, `b_S` smooth on an open `U`, monogenic on
the connected `axialDomain n U` meeting the axis, with `F(x₀, 0) = 0` there, is `0`. -/
theorem eqOn_zero_of_sum_smoothAxial_axis (hn : 1 ≤ n) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hUc : IsPreconnected (axialDomain n U)) {a b : Finset (Fin n) → ℝ × ℝ → ℝ}
    (ha : ∀ S, ContDiffOn ℝ ∞ (a S) U) (hb : ∀ S, ContDiffOn ℝ ∞ (b S) U)
    (hF : SmoothCKMonogenicOnNhd
      (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) (axialDomain n U))
    {t₀ : ℝ} (ht₀ : (t₀, (0 : ℝ)) ∈ U)
    (h0 : ∀ t, (t, (0 : ℝ)) ∈ U →
      ∑ S, smoothAxial n (a S) (b S) (t, 0) * euclideanCliffordBasis n S = 0) :
    EqOn (fun p => ∑ S, smoothAxial n (a S) (b S) p * euclideanCliffordBasis n S) 0
      (axialDomain n U) := by
  have hDom : IsOpen (axialDomain n U) := isOpen_axialDomain hU
  -- each pair is monogenic
  have hmono : ∀ S, SmoothCKMonogenicOnNhd (smoothAxial n (a S) (b S)) (axialDomain n U) := by
    intro S
    rw [smoothCKMonogenicOnNhd_iff_of_isOpen hDom]
    refine ⟨contDiffOn_ckCoordinates_smoothAxial (ha S) (hb S), fun p hp => ?_⟩
    have hq : (p.1, euclideanSqNorm p.2) ∈ U := hp
    obtain ⟨h1, h2⟩ := axialCauchyRiemann_of_smoothCKMonogenicOnNhd_sum hn hU ha hb hF hq
      (by simp [euclideanSqNorm, euclideanNormSq]; positivity) S
    rw [smoothCKDirac_smoothAxial_of_mem hU (ha S) (hb S) hp, Pi.zero_apply]
    simp only at h1 h2
    rw [h1, h2, zero_smul, zero_smul, add_zero]
  -- each `a_S` vanishes on the axis
  have haxis : ∀ S t, (t, (0 : ℝ)) ∈ U → a S (t, 0) = 0 := by
    intro S t ht
    have h := congrFun (congrArg (euclideanCliffordCoordinateEquiv n) (h0 t ht)) S
    have hs : ∀ S', smoothAxial n (a S') (b S') (t, 0) * euclideanCliffordBasis n S' =
        a S' (t, 0) • euclideanCliffordBasis n S' := fun S' => by
      simp [smoothAxial, euclideanSqNorm, euclideanNormSq]
    simp only [hs] at h
    rw [euclideanCliffordCoordinateEquiv_sum_smul_basis, map_zero] at h
    exact h
  intro p hp
  simp only [Pi.zero_apply]
  refine Finset.sum_eq_zero fun S _ => ?_
  rw [eqOn_zero_of_smoothAxial_axis hn hU hUc (ha S) (hb S) (hmono S) ht₀ (haxis S) hp,
    Pi.zero_apply, zero_mul]

end CliffordAnalysis
