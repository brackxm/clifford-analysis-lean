/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.SphericalTransformIntegral
import CliffordAnalysis.Harmonic.StarLikeAlmansi
import CliffordAnalysis.Hardy.OuterBasis
import CliffordAnalysis.Hardy.SphericalTransformSeries

/-!
# The printed spherical transform: monogenicity, the kernel, outside a ball, the series

[BDS82, 13.2–13.10, pp. 103–107] for the printed transform `s f = (n − 2)⁻¹ D_r K[f̄]`
(`sphericalTransformDirac`, `Harmonic/SphericalTransformIntegral.lean`), in `ℝⁿ` with `Cl_{0,n}`,
`n = m + 1`, `D̄_u` read as `−D_r` as there. Everything goes through
`s f = (I* (f + 2 E f/(m − 1)))‾` (`sphericalTransformDirac_eq`), `E` the Euler operator: `f + c E f`
is monogenic with `f`, so the results for the conjugated inversion `(I* g)‾`
(`Spherical/SphericalTransform.lean`) carry over, and on the series the factor `1 + 2k/(m − 1)`
falls on the homogeneous terms of degree `k`.

## Main results

* `SmoothMonogenicOnNhd.sphericalTransformDirac`,
  `tendsto_sphericalTransformDirac_cocompact`,
  `smoothRightMonogenicOnNhd_sphericalTransformDirac_of_euclideanBall` — **the printed transform is
  right monogenic and vanishes at infinity** [BDS82, 13.3, p. 103]: for `f` monogenic in
  `|x| < R`, `s f` is right monogenic in `|u| > 1/R` with `lim_{u→∞} s f(u) = 0`; outside a ball
  (`smoothRightMonogenicOnNhd_sphericalTransformDirac_outer`) [BDS82, 13.6, p. 105], `g` monogenic
  in `|y| > R` gives `s g` right monogenic in `0 < |u| < 1/R`.
* `smoothMonogenicOnNhd_sphericalKernel`, `smoothRightMonogenicOnNhd_sphericalKernel` — **the
  kernel `s(y, u)` is left monogenic in `y` and right monogenic in `u`** for `y ≠ u/|u|²`
  [BDS82, 13.2, p. 103]: in `u` it is the printed transform of `x ↦ E(x − y)`
  (`sphericalKernel_eq_sphericalTransformDirac`); in `y`, its closed form `sphericalKernel_eq`
  has `E(y − x)` and `E_x E(y − x) = −∑ᵢ xᵢ (∂ᵢE)(y − x)`
  (`smoothEuler_fundamentalSolution_sub_eq_sum`), both monogenic in `y`, times `u` on the right.
* `ballFluxMul_sphericalKernel_outer` — **the integral form outside a ball** [BDS82, 13.6, p. 105]:
  for `g` monogenic near `|y| ≥ R` and vanishing at infinity, and `0 < |u| < 1/R`,
  `s g(u) = −∫_{|y|=R} ḡ(y) dσ_y s(y, u)`, by Cauchy's formula outside a ball and its derivative
  (`fderiv_cliffordCoordinates_eq_ballFluxMul_of_tendsto`), differentiation under the integral
  for a point off the sphere (`hasFDerivAt_ballFluxMul_cauchyKernel_sub_of_ne`).
* `hasSum_sphericalTransformDirac_cliffordTaylorTerm` — **the Laurent series (13.5)**
  [BDS82, 13.5, pp. 104–105]: `s f = ∑ₖ s(Pₖ f)` in `|u| > 1/R`, through the Taylor series of
  `E f` (`hasSum_smoothEuler_cliffordTaylorTerm`).
* `exists_hasSum_sphericalTransformDirac_outer` — **the Taylor series (13.8)** [BDS82, 13.8, p. 106]:
  `s g = ∑ₖ s(Qₖ g)` in `0 < |u| < 1/ρ` for the Laurent terms `Qₖ g` of `g` outside a ball,
  through the Laurent series of `E g` (`exists_hasSum_smoothEuler_outerMonogenic`).
* `hasSum_weighted_sphericalTransformDirac_cliffordTaylorTerm` — **13.10 for the printed
  transform** [BDS82, 13.10, p. 107]: `∑ₖ ((m − 1)/(m + 2k − 1)) s(Pₖ f)` converges in `|u| > 1/R`
  to `(I* f)‾`, right monogenic there and vanishing at infinity.

## Not covered

The Gegenbauer forms (13.1) and (13.3) of the kernel expansions, their normal convergence, the
first formula of 13.2 (the `D_y`, `D_u` derivatives of the harmonic function, whose operators the
scan cuts), the value of `s g` at `u = 0` in 13.6 (the source's `s g` is right monogenic in the
whole ball `|u| < 1/R`; here `u ≠ 0`), the derivation of the series through the expansions (13.2),
(13.4) of the kernel under the integral; 13.9, 13.11, 13.12 for the printed transform are in
`Hardy/SphericalTransformAdjoint.lean`. The library's
ε: the source integrates over `|y| = R ± ε` for `f` monogenic in the open ball or its exterior;
here `f` is monogenic near the closed ball, resp. near `|y| ≥ R`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Right monogenicity and the limit at infinity -/

/-- Right monogenicity at a point only sees the germ of its argument. -/
theorem SmoothRightMonogenicAt.congr_of_eventuallyEq
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hf : SmoothRightMonogenicAt f x) (h : f =ᶠ[𝓝 x] g) : SmoothRightMonogenicAt g x := by
  rw [smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse] at hf ⊢
  exact hf.congr_of_eventuallyEq (h.mono fun y hy => by simp only [smoothReverse, hy])

/-- `f + c E f` is monogenic on an open set where `f` is, `E` the Euler operator. -/
theorem SmoothMonogenicOnNhd.add_smul_smoothEuler
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) (c : ℝ) :
    SmoothMonogenicOnNhd (fun x => f x + c • smoothEuler f x) Ω := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2
    ⟨hs.add ((cliffordSmoothOn_smoothEuler hΩ hs).real_smul c), fun y hy => ?_⟩
  have h := smoothDirac_smul_add_smoothEuler_eq_zero hΩ hs (fun z hz => hD hz) 1 c hy
  simpa only [one_smul, Pi.zero_apply] using h

/-- The punctured inverse image `{u ≠ 0 : u/|u|² ∈ Ω}` of an open set is open. -/
theorem isOpen_compl_zero_inter_preimage_inversionMap {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) : IsOpen ({0}ᶜ ∩ inversionMap ⁻¹' Ω) :=
  ContinuousOn.isOpen_inter_preimage
    (fun _ hu => (differentiableAt_inversionMap hu).continuousAt.continuousWithinAt)
    isOpen_compl_singleton hΩ

/-- **The printed spherical transform of a monogenic function is right monogenic**
[BDS82, 13.3, p. 103], `n ≠ 2`: for `f` monogenic on the open set `Ω`, `s f` is right monogenic
on `{u ≠ 0 : u/|u|² ∈ Ω}`. Near each such `u`, `s f = (I* g)‾` with `g = f + 2 E f/(m − 1)`
monogenic on `Ω` (`sphericalTransformDirac_eq`), and `(I* g)‾` is right monogenic
(`SmoothMonogenicOnNhd.sphericalTransform`). -/
theorem SmoothMonogenicOnNhd.sphericalTransformDirac (hn : (n : ℝ) ≠ 2)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) :
    SmoothRightMonogenicOnNhd (sphericalTransformDirac f) ({0}ᶜ ∩ inversionMap ⁻¹' Ω) := by
  have hg := (hf.add_smul_smoothEuler hΩ (2 / ((n : ℝ) - 2))).sphericalTransform
  intro u hu
  refine (hg u hu).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_compl_zero_inter_preimage_inversionMap hΩ).mem_nhds hu] with v hv
  exact (sphericalTransformDirac_eq hn hv.1 ((hf _ hv.2).1.differentiableAt (by simp))
    (hf _ hv.2).2).symm

/-- **The printed spherical transform vanishes at infinity** [BDS82, 13.3, p. 103], `n ≥ 3`: for
`f` monogenic on an open set containing `0`, `lim_{u→∞} s f(u) = 0`, in coordinates; the
conjugated inversion of `f + 2 E f/(m − 1)` decays like `|u|^{1−n}`
(`tendsto_smoothInversion_cocompact`). -/
theorem tendsto_sphericalTransformDirac_cocompact (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanPoint n) ∈ Ω) (hf : SmoothMonogenicOnNhd f Ω) :
    Tendsto (cliffordCoordinates (sphericalTransformDirac f)) (cocompact _) (𝓝 0) := by
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun x => f x + (2 / ((n : ℝ) - 2)) • smoothEuler f x with hgdef
  have hg : SmoothMonogenicOnNhd g Ω := hf.add_smul_smoothEuler hΩ _
  have hI := tendsto_smoothInversion_cocompact (f := g) (by omega) (hg 0 h0).1.continuousAt
  have hconj : cliffordCoordinates (sphericalTransform g) =
      cliffordConjCoordinates n ∘ cliffordCoordinates (smoothInversion g) := by
    funext y
    simp only [Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoordinates_apply,
      sphericalTransform, smoothConj]
  have hS : Tendsto (cliffordCoordinates (sphericalTransform g)) (cocompact _) (𝓝 0) := by
    rw [hconj]
    simpa using ((cliffordConjCoordinates n).continuous.tendsto 0).comp hI
  refine hS.congr' ?_
  filter_upwards [isCompact_singleton.compl_mem_cocompact,
    tendsto_inversionMap_cocompact.eventually (hΩ.mem_nhds h0)] with u hu hxu
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, sphericalTransformDirac_eq hn' hu
    ((hf _ hxu).1.differentiableAt (by simp)) (hf _ hxu).2]

/-- `|u| > 1/R` puts `u/|u|²` in the ball `|x| < R`. -/
theorem inversionMap_mem_euclideanBall_of_inv_lt {R : ℝ} (hR : 0 < R) {u : EuclideanPoint n}
    (huR : R⁻¹ < euclideanNorm u) : u ≠ 0 ∧ inversionMap u ∈ euclideanBall 0 R := by
  have hu0 : 0 < euclideanNorm u := (inv_pos.2 hR).trans huR
  refine ⟨fun h => by simp [h, euclideanNorm, euclideanNormSq] at hu0, ?_⟩
  show euclideanNorm (inversionMap u - 0) < R
  rw [sub_zero, euclideanNorm_inversionMap]
  exact (inv_lt_comm₀ hu0 hR).2 huR

/-- **The printed spherical transform of a function monogenic in a ball** [BDS82, 13.3, p. 103],
`n ≥ 3`: for `f` monogenic in `|x| < R`, `s f` is right monogenic in `|u| > 1/R` with
`lim_{u→∞} s f(u) = 0`. -/
theorem smoothRightMonogenicOnNhd_sphericalTransformDirac_of_euclideanBall (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {R : ℝ} (hR : 0 < R)
    (hf : SmoothMonogenicOnNhd f (euclideanBall 0 R)) :
    SmoothRightMonogenicOnNhd (sphericalTransformDirac f) {u | R⁻¹ < euclideanNorm u} ∧
      Tendsto (cliffordCoordinates (sphericalTransformDirac f)) (cocompact _) (𝓝 0) := by
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hB : IsOpen (euclideanBall (0 : EuclideanPoint n) R) := isOpen_euclideanBall 0 R
  refine ⟨fun u hu => hf.sphericalTransformDirac hn' hB u
    (inversionMap_mem_euclideanBall_of_inv_lt hR hu), ?_⟩
  refine tendsto_sphericalTransformDirac_cocompact hn hB ?_ hf
  show euclideanNorm ((0 : EuclideanPoint n) - 0) < R
  simpa [euclideanNorm, euclideanNormSq] using hR

/-- **The printed spherical transform of a function monogenic outside a ball**
[BDS82, 13.6, p. 105], `n ≠ 2`: for `g` monogenic in `|y| > R`, `s g` is right monogenic in
`0 < |u| < 1/R`. -/
theorem smoothRightMonogenicOnNhd_sphericalTransformDirac_outer (hn : (n : ℝ) ≠ 2)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {R : ℝ} (hR : 0 < R)
    (hg : SmoothMonogenicOnNhd g {y | R < euclideanNorm y}) :
    SmoothRightMonogenicOnNhd (sphericalTransformDirac g)
      {u | u ≠ 0 ∧ euclideanNorm u < R⁻¹} := by
  have hΩo : IsOpen {y : EuclideanPoint n | R < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  refine fun u hu => hg.sphericalTransformDirac hn hΩo u ⟨hu.1, ?_⟩
  have hu0 : 0 < euclideanNorm u := Real.sqrt_pos.2
    (lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu.1).symm)
  show R < euclideanNorm (inversionMap u)
  rw [euclideanNorm_inversionMap]
  exact (lt_inv_comm₀ hR hu0).2 hu.2

/-! ## The kernel is monogenic in both variables -/

/-- `Ē(x − y) = E(y − x)`: the fundamental solution is odd and has vector values. -/
theorem smoothConj_fundamentalSolution_sub (y : EuclideanPoint n) :
    smoothConj (fun x => fundamentalSolution n (x - y)) =
      fun x => fundamentalSolution n (y - x) := by
  funext x
  show cliffordConj (fundamentalSolution n (x - y)) = _
  rw [cliffordConj_fundamentalSolution, ← neg_sub y x, fundamentalSolution, fundamentalSolution,
    cauchyKernel_neg, smul_neg, neg_neg]

/-- **The kernel is the printed transform of `x ↦ E(x − y)`** [BDS82, 13.2, 13.3, p. 103]:
`s(y, u) = s[E(· − y)](u)`, since `Ē(x − y) = E(y − x)`. -/
theorem sphericalKernel_eq_sphericalTransformDirac (y : EuclideanPoint n) :
    sphericalKernel n y = sphericalTransformDirac (fun x => fundamentalSolution n (x - y)) := by
  funext u
  simp only [sphericalKernel, sphericalTransformDirac, smoothConj_fundamentalSolution_sub]

/-- The fundamental solution is monogenic off the origin. -/
theorem smoothMonogenicOnNhd_fundamentalSolution :
    SmoothMonogenicOnNhd (fundamentalSolution n) {0}ᶜ := fun z hz =>
  ((smoothMonogenicOnNhd_cauchyKernel z hz).real_smul (-((sphereMeasure n).real univ)⁻¹))

/-- `x ↦ E(x − y)` is monogenic off `y`. -/
theorem smoothMonogenicAt_fundamentalSolution_sub {y x : EuclideanPoint n} (hx : x ≠ y) :
    SmoothMonogenicAt (fun x => fundamentalSolution n (x - y)) x := by
  have hK := (smoothMonogenicOnNhd_fundamentalSolution (n := n) (-y + (1 : ℝ) • x)
    (by rw [one_smul, neg_add_eq_sub]; exact sub_ne_zero.2 hx)).comp_affine (-y) 1
  refine hK.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp only [one_smul, neg_add_eq_sub]

/-- **The kernel is right monogenic in `u`** [BDS82, 13.2, p. 103], `n ≠ 2`: `u ↦ s(y, u)` is right
monogenic for `u ≠ 0`, `u/|u|² ≠ y`. -/
theorem smoothRightMonogenicOnNhd_sphericalKernel (hn : (n : ℝ) ≠ 2) (y : EuclideanPoint n) :
    SmoothRightMonogenicOnNhd (sphericalKernel n y) {u | u ≠ 0 ∧ inversionMap u ≠ y} := by
  rw [sphericalKernel_eq_sphericalTransformDirac]
  have h := SmoothMonogenicOnNhd.sphericalTransformDirac hn isOpen_compl_singleton
    (f := fun x => fundamentalSolution n (x - y))
    (fun _ hx => smoothMonogenicAt_fundamentalSolution_sub hx)
  exact fun u hu => h u ⟨hu.1, hu.2⟩

/-- A function monogenic at `x` stays monogenic multiplied on the right by a constant. -/
theorem SmoothMonogenicAt.mul_const {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : SmoothMonogenicAt f x) (a : EuclideanCliffordAlgebra n) :
    SmoothMonogenicAt (fun y => f y * a) x := by
  have hd := hf.1.differentiableAt (by simp)
  refine ⟨?_, ?_⟩
  · change ContDiffAt ℝ ∞ (cliffordCoordinates fun y => LinearMap.mulRight ℝ a (f y)) x
    rw [cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x hf.1
  · have hp : ∀ i, smoothPartial i (fun y => f y * a) x = smoothPartial i f x * a := fun i => by
      rw [show (fun y => f y * a) = fun y => LinearMap.mulRight ℝ a (f y) from rfl,
        smoothPartial_comp_linearMap_apply i _ hd, LinearMap.mulRight_apply]
    have h2 := hf.2
    simp only [smoothDirac] at h2 ⊢
    simp only [hp, smul_eq_mul, ← mul_assoc, ← Finset.sum_mul] at h2 ⊢
    rw [h2, zero_mul]

/-- A finite sum of functions monogenic at `x` is monogenic at `x`. -/
theorem SmoothMonogenicAt.finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (h : ∀ i ∈ s, SmoothMonogenicAt (F i) x) :
    SmoothMonogenicAt (fun y => ∑ i ∈ s, F i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffAt_const, by simp [smoothDirac, smoothPartial_const]⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The partial derivatives of `f` under an affine change of variable `y ↦ v + c y`. -/
theorem smoothPartial_comp_affine_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (v : EuclideanPoint n) (c : ℝ)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (v + c • x)) (i : Fin n) :
    smoothPartial i (fun y => f (v + c • y)) x = c • smoothPartial i f (v + c • x) := by
  classical
  have hφ : DifferentiableAt ℝ (fun y : EuclideanPoint n => v + c • y) x :=
    (differentiableAt_const v).add (differentiableAt_id.const_smul c)
  rw [smoothPartial_comp_apply i hφ hf (J := fun j => c * standardBasisVector i j)
    (fun j => hasDerivAt_affine_update v c x i j)]
  rw [Finset.sum_eq_single i]
  · simp [standardBasisVector]
  · intro j _ hji
    simp [standardBasisVector, Ne.symm hji]
  · simp

/-- The Euler derivative in `x` of `E(y − x)` through the partial derivatives of `E`:
`(E_x E(y − x))(x) = −∑ᵢ xᵢ (∂ᵢE)(y − x)` for `x ≠ y`. -/
theorem smoothEuler_fundamentalSolution_sub_eq_sum {y x : EuclideanPoint n} (hx : x ≠ y) :
    smoothEuler (fun x => fundamentalSolution n (y - x)) x =
      -∑ i, x i • smoothPartial i (fundamentalSolution n) (y - x) := by
  have hfun : (fun x => fundamentalSolution n (y - x)) =
      fun x => fundamentalSolution n (y + (-1 : ℝ) • x) := by
    funext z
    rw [neg_one_smul, ← sub_eq_add_neg]
  have hd : DifferentiableAt ℝ (cliffordCoordinates (fundamentalSolution n)) (y + (-1 : ℝ) • x) :=
    (smoothMonogenicOnNhd_fundamentalSolution _ (by
      rw [neg_one_smul, ← sub_eq_add_neg]; exact sub_ne_zero.2 hx.symm)).1.differentiableAt
      (by simp)
  have hp : ∀ i, smoothPartial i (fun x => fundamentalSolution n (y - x)) x =
      -smoothPartial i (fundamentalSolution n) (y - x) := fun i => by
    rw [hfun, smoothPartial_comp_affine_apply y (-1) hd, neg_one_smul, neg_one_smul,
      ← sub_eq_add_neg]
  simp only [smoothEuler, hp, smul_neg, Finset.sum_neg_distrib]

/-- **The kernel is left monogenic in `y`** [BDS82, 13.2, p. 103], `n ≠ 2`: for `u ≠ 0`,
`y ↦ s(y, u)` is monogenic for `y ≠ u/|u|²`. In the closed form `sphericalKernel_eq`, both
`E(y − x)` and `E_x E(y − x) = −∑ᵢ xᵢ (∂ᵢE)(y − x)` are monogenic in `y`, and the factor `u`
stands on the right. -/
theorem smoothMonogenicOnNhd_sphericalKernel (hn : (n : ℝ) ≠ 2) {u : EuclideanPoint n}
    (hu : u ≠ 0) :
    SmoothMonogenicOnNhd (fun y => sphericalKernel n y u) {y | y ≠ inversionMap u} := by
  set x := inversionMap u with hxdef
  set c : ℝ := 2 / ((n : ℝ) - 2)
  set P : ℝ := euclideanNormSq u ^ (-(n : ℝ) / 2)
  set H : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y =>
    (-P) • ((fundamentalSolution n (y - x) + c • (-∑ i, x i •
      smoothPartial i (fundamentalSolution n) (y - x))) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) u) with hHdef
  have hEq : ∀ y, y ≠ x → sphericalKernel n y u = H y := fun y hy => by
    rw [sphericalKernel_eq hn hu hy, smoothEuler_fundamentalSolution_sub_eq_sum (Ne.symm hy),
      ← hxdef]
    simp only [hHdef, neg_smul]
    rfl
  intro y hy
  have hy' : y ≠ x := hy
  have hpart : ∀ i, SmoothMonogenicAt
      (fun z => x i • smoothPartial i (fundamentalSolution n) (z - x)) y := fun i => by
    have h := (smoothMonogenicOnNhd_smoothPartial (smoothMonogenicOnNhd_fundamentalSolution (n := n))
      isOpen_compl_singleton i (-x + (1 : ℝ) • y)
      (by rw [one_smul, neg_add_eq_sub]; exact sub_ne_zero.2 hy')).comp_affine (-x) 1
    refine (h.real_smul (x i)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [one_smul, neg_add_eq_sub]
  have hH : SmoothMonogenicAt H y := by
    have h1 := (SmoothMonogenicAt.finset_sum Finset.univ fun i _ => hpart i).real_smul (-1)
    have h2 := ((smoothMonogenicAt_fundamentalSolution_sub hy').add (h1.real_smul c)).mul_const
      (CliffordAlgebra.ι (euclideanQuadraticForm n) u)
    refine (h2.real_smul (-P)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    simp only [hHdef, neg_one_smul]
  refine hH.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hy'] with z hz
  exact (hEq z hz).symm

/-! ## The integral form outside a ball -/

section Outer

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **Differentiation under the Cauchy integral on a sphere, off the sphere**: for `x₀` not on
`|y − c| = R` and `f` continuous on the sphere, `x ↦ ∫_{|y−c|=R} K(y − x) dσ_y f(y)` is
differentiable at `x₀`, the kernel differentiated under the integral. The argument of
`hasFDerivAt_ballFluxMul_cauchyKernel_sub`, which takes `x₀` inside the ball. -/
theorem hasFDerivAt_ballFluxMul_cauchyKernel_sub_of_ne {c x₀ : EuclideanPoint (n + 1)} {R : ℝ}
    (hR : 0 ≤ R) (hx₀ : euclideanNorm (x₀ - c) ≠ R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R}) :
    HasFDerivAt (fun x => ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f)
      (∫ u, R ^ n • (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u))).comp
          ((fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (c + R • 𝔢 u - x₀)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) ∂sphereMeasure (n + 1)) x₀ := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz => by
    rw [hGdef]; exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  obtain ⟨d, hd⟩ : ∃ d, d = euclideanNorm (x₀ - c) := ⟨_, rfl⟩
  obtain ⟨ε, hεdef⟩ : ∃ ε, ε = |R - d| / 2 := ⟨_, rfl⟩
  have hRd : 0 < |R - d| := abs_pos.2 (sub_ne_zero.2 (by rw [hd]; exact Ne.symm hx₀))
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hpS : ∀ u : unitSphere (n + 1), c + R • 𝔢 u ∈ {y | euclideanNorm (y - c) = R} := fun u =>
    euclideanNorm_sphere_point hR u
  have hne : ∀ x ∈ euclideanClosedBall x₀ ε, ∀ u : unitSphere (n + 1), c + R • 𝔢 u - x ≠ 0 :=
    fun x hx u h => by
      have h1 := euclideanNorm_sphere_point (c := c) hR u
      rw [sub_eq_zero.1 h] at h1
      have hxx : euclideanNorm (x - x₀) ≤ ε := hx
      have ht1 := euclideanNorm_add_le' (x - x₀) (x₀ - c)
      have ht2 := euclideanNorm_add_le' (x₀ - x) (x - c)
      rw [show x - x₀ + (x₀ - c) = x - c by abel, h1, ← hd] at ht1
      rw [show x₀ - x + (x - c) = x₀ - c by abel, h1, ← hd, euclideanNorm_sub_comm] at ht2
      have : |R - d| ≤ ε := abs_le.2 ⟨by linarith, by linarith⟩
      rw [hεdef] at this
      linarith
  have hK : IsCompact (euclideanClosedBall x₀ ε) := isCompact_euclideanClosedBall x₀ ε
  have hBn : euclideanBall x₀ ε ∈ 𝓝 x₀ := (isOpen_euclideanBall x₀ ε).mem_nhds (by
    show euclideanNorm (x₀ - x₀) < ε
    rw [sub_self, show euclideanNorm (0 : EuclideanPoint (n + 1)) = 0 by
      simp [euclideanNorm, euclideanNormSq]]; exact hε)
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hf.comp_continuous hp hpS
  have hSc : Continuous fun u : unitSphere (n + 1) =>
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) := by
    have h1 : Continuous fun u : unitSphere (n + 1) =>
        (𝕄).flip (cliffordCoordinates f (c + R • 𝔢 u)) :=
      (𝕄).flip.continuous.comp hfy
    have h2 : Continuous fun u : unitSphere (n + 1) =>
        (𝕄).flip (cliffordVectorCoord (n + 1) (𝔢 u)) :=
      (𝕄).flip.continuous.comp hv
    exact h1.clm_comp h2
  obtain ⟨F', hF'def⟩ : ∃ F' : EuclideanPoint (n + 1) → unitSphere (n + 1) →
      EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
      F' = fun x (u : unitSphere (n + 1)) =>
    R ^ n • (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
      (cliffordCoordinates f (c + R • 𝔢 u))).comp
      ((fderiv ℝ G (c + R • 𝔢 u - x)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) :=
    ⟨_, rfl⟩
  have hF'c : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) => F' q.1 q.2)
      (euclideanClosedBall x₀ ε ×ˢ univ) := by
    have h2 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        fderiv ℝ G (c + R • 𝔢 q.2 - q.1)) (euclideanClosedBall x₀ ε ×ˢ univ) :=
      hG'.comp ((hp.comp continuous_snd).sub continuous_fst).continuousOn
        fun q hq => hne q.1 hq.1 q.2
    have h3 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        (fderiv ℝ G (c + R • 𝔢 q.2 - q.1)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))
        (euclideanClosedBall x₀ ε ×ˢ univ) := h2.clm_comp continuousOn_const
    have h4 : ContinuousOn (fun q : EuclideanPoint (n + 1) × unitSphere (n + 1) =>
        sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 q.2))
          (cliffordCoordinates f (c + R • 𝔢 q.2)))
        (euclideanClosedBall x₀ ε ×ˢ univ) := (hSc.comp continuous_snd).continuousOn
    rw [hF'def]
    beta_reduce
    exact (continuousOn_const (c := R ^ n)).smul (h4.clm_comp h3)
  obtain ⟨B, hB⟩ := (hK.prod isCompact_univ).exists_bound_of_continuousOn hF'c
  have hrep : ∀ x (u : unitSphere (n + 1)), R ^ n • cliffordCoordinates
      (fun y => cauchyKernel (n + 1) (y - x) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (𝔢 u) * f y) (c + R • 𝔢 u) =
      R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x)) := fun x u => by
    simp [sphereMulCoord_apply, hGdef, cliffordCoordinates_apply, cliffordMulCoord_apply,
      cliffordVectorCoord_apply]
  have hfun : (fun x => ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f) = fun x =>
      ∫ u, R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x)) ∂sphereMeasure (n + 1) := by
    funext x
    unfold ballFluxMul
    exact integral_congr_ae (Eventually.of_forall fun u => hrep x u)
  have hFc : ∀ x ∈ euclideanClosedBall x₀ ε, Continuous fun u : unitSphere (n + 1) =>
      R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x)) := by
    intro x hx
    have h1 : Continuous fun u : unitSphere (n + 1) => G (c + R • 𝔢 u - x) :=
      hG.continuousOn.comp_continuous (hp.sub continuous_const) fun u => hne x hx u
    exact (hSc.clm_apply h1).const_smul (R ^ n)
  have hx₀K : x₀ ∈ euclideanClosedBall x₀ ε :=
    euclideanBall_subset_euclideanClosedBall x₀ ε (mem_of_mem_nhds hBn)
  rw [hfun]
  suffices h : HasFDerivAt _ (∫ u, F' x₀ u ∂sphereMeasure (n + 1)) x₀ by
    rw [hF'def] at h; exact h
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
    (F := fun x (u : unitSphere (n + 1)) => R ^ n •
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
      (cliffordCoordinates f (c + R • 𝔢 u)) (G (c + R • 𝔢 u - x))) (F' := F') hBn ?_
    (integrable_sphereMeasure_of_continuous (hFc x₀ hx₀K)) ?_ ?_ (integrable_const B) ?_
  · filter_upwards [hBn] with x hx
    exact (hFc x (euclideanBall_subset_euclideanClosedBall x₀ ε hx)).aestronglyMeasurable
  · have h : Continuous fun u : unitSphere (n + 1) => F' x₀ u :=
      hF'c.comp_continuous (f := fun u : unitSphere (n + 1) => (x₀, u))
        (continuous_const.prodMk continuous_id) fun u => ⟨hx₀K, trivial⟩
    exact h.aestronglyMeasurable
  · exact Eventually.of_forall fun u x hx =>
      hB (x, u) ⟨euclideanBall_subset_euclideanClosedBall x₀ ε hx, trivial⟩
  · refine Eventually.of_forall fun u x hx => ?_
    have hz := hne x (euclideanBall_subset_euclideanClosedBall x₀ ε hx) u
    have hd : HasFDerivAt G (fderiv ℝ G (c + R • 𝔢 u - x)) (c + R • 𝔢 u - x) :=
      ((hG.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt
        (by simp)).hasFDerivAt
    have hsub : HasFDerivAt (fun x' : EuclideanPoint (n + 1) => c + R • 𝔢 u - x')
        (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))) x := (hasFDerivAt_id x).const_sub _
    have hGc := hd.comp x hsub
    obtain ⟨L, hL⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
        EuclideanCliffordCoordinates (n + 1),
        L = R ^ n • sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
          (cliffordCoordinates f (c + R • 𝔢 u)) :=
      ⟨_, rfl⟩
    have hcomp := L.hasFDerivAt.comp x hGc
    subst hL
    refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)).congr_fderiv ?_
    · simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply]
    · rw [hF'def]
      ext w
      simp [ContinuousLinearMap.comp_apply]

/-- **Cauchy's formula for the derivatives outside a ball** [BDS82, 9.8, p. 55]: for `f` monogenic
of class `C¹` on `|y − c| ≥ R` with a limit at infinity, and `|x₀ − c| > R`,
`∂ᵥ f(x₀) = −σ(S^{n−1})⁻¹ ∫_{|y−c|=R} (∂ᵥ K)(y − x₀) dσ_y f(y)`, `K(z) = z/|z|ⁿ`, in
coordinates: the derivative of the Cauchy formula outside a ball
(`cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`). -/
theorem fderiv_cliffordCoordinates_eq_ballFluxMul_of_tendsto {c x₀ : EuclideanPoint (n + 1)}
    {R : ℝ} (hR : 0 < R) (hx₀ : R < euclideanNorm (x₀ - c))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : {y | R ≤ euclideanNorm (y - c)} ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {A : EuclideanCliffordAlgebra (n + 1)}
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 (𝔈 A)))
    (v : EuclideanPoint (n + 1)) :
    fderiv ℝ (cliffordCoordinates f) x₀ v = (-((sphereMeasure (n + 1)).real univ)⁻¹) •
      ballFluxMul c R (fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x₀) v)) f := by
  set σ := (sphereMeasure (n + 1)).real univ
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hfs : ContinuousOn (cliffordCoordinates f) {y | euclideanNorm (y - c) = R} :=
    hfc.mono fun y hy => hsub (le_of_eq hy.symm)
  have hopen : IsOpen {x : EuclideanPoint (n + 1) | R < euclideanNorm (x - c)} := by
    have : Continuous fun x : EuclideanPoint (n + 1) => euclideanNorm (x - c) := by
      unfold euclideanNorm euclideanNormSq
      fun_prop
    exact isOpen_lt continuous_const this
  have hev : cliffordCoordinates f =ᶠ[𝓝 x₀] fun x =>
      σ⁻¹ • ballFluxMul c R (fun y => cauchyKernel (n + 1) (y - x)) f + 𝔈 A := by
    filter_upwards [hopen.mem_nhds hx₀] with x hx
    rw [cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto hR hx hU hsub hf hD hlim]
    rw [show (fun y => fundamentalSolution (n + 1) (y - x)) =
        fun y => (-σ⁻¹) • cauchyKernel (n + 1) (y - x) from rfl, ballFluxMul_smul_left, neg_smul]
    abel
  have hder := (((hasFDerivAt_ballFluxMul_cauchyKernel_sub_of_ne hR.le (ne_of_gt hx₀)
    hfs).const_smul σ⁻¹).add_const (𝔈 A)).congr_of_eventuallyEq hev
  rw [hder.fderiv]
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  rw [← hGdef]
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz => by
    rw [hGdef]; exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hp : Continuous fun u : unitSphere (n + 1) => c + R • 𝔢 u := by fun_prop
  have hne : ∀ u : unitSphere (n + 1), c + R • 𝔢 u - x₀ ≠ 0 := fun u h => by
    have h1 := euclideanNorm_sphere_point (c := c) hR.le u
    rw [sub_eq_zero.1 h] at h1
    exact (ne_of_gt hx₀) h1
  have hv : Continuous fun u : unitSphere (n + 1) => cliffordVectorCoord (n + 1) (𝔢 u) :=
    (cliffordVectorCoord (n + 1)).continuous.comp ((𝔢).continuous.comp continuous_subtype_val)
  have hfy : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (c + R • 𝔢 u) :=
    hfs.comp_continuous hp fun u => euclideanNorm_sphere_point hR.le u
  have hSc : Continuous fun u : unitSphere (n + 1) =>
      sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u)) :=
    ((𝕄).flip.continuous.comp hfy).clm_comp ((𝕄).flip.continuous.comp hv)
  have h2 : Continuous fun u : unitSphere (n + 1) => fderiv ℝ G (c + R • 𝔢 u - x₀) :=
    hG'.comp_continuous (hp.sub continuous_const) hne
  have hint : Integrable (fun u : unitSphere (n + 1) => R ^ n •
      (sphereMulCoord (cliffordVectorCoord (n + 1) (𝔢 u))
        (cliffordCoordinates f (c + R • 𝔢 u))).comp
        ((fderiv ℝ G (c + R • 𝔢 u - x₀)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))))
      (sphereMeasure (n + 1)) :=
    integrable_sphereMeasure_of_continuous
      ((continuous_const (y := R ^ n)).smul (hSc.clm_comp (h2.clm_comp continuous_const)))
  rw [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.integral_apply hint, ballFluxMul,
    neg_smul, ← smul_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, map_neg, sphereMulCoord_apply, cliffordCoordinates_apply,
    smul_neg]
  rw [← cliffordMulCoord_apply, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply,
    cliffordVectorCoord_apply]

/-- **The integral form of the spherical transform outside a ball** [BDS82, 13.6, p. 105],
`m = n ≥ 2` in `ℝ^{n+1}`: for `g` monogenic of class `C¹` near `|y| ≥ R` and vanishing at infinity,
and `0 < |u| < 1/R`, `s g(u) = −∫_{|y|=R} ḡ(y) dσ_y s(y, u)`, in coordinates. Cauchy's formula
outside a ball (`cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto`) and its derivative
(`fderiv_cliffordCoordinates_eq_ballFluxMul_of_tendsto`) give the two terms of the closed form
of `s(y, u)` (`sphericalKernel_eq`). The source integrates over `|y| = R + ε` for `g` monogenic in
`|y| > R`. -/
theorem ballFluxMul_sphericalKernel_outer (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : {y | R ≤ euclideanNorm y} ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hD : EqOn (smoothDirac g) 0 U)
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0))
    {u : EuclideanPoint (n + 1)} (hu : u ≠ 0) (huR : euclideanNorm u < R⁻¹) :
    ballFluxMul 0 R (smoothConj g) (fun y => sphericalKernel (n + 1) y u) =
      -cliffordCoordinates (sphericalTransformDirac g) u := by
  set x := inversionMap u with hxdef
  set area := (sphereMeasure (n + 1)).real univ with hareadef
  have harea : 0 < area := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hn' : ((n + 1 : ℕ) : ℝ) ≠ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith
  have hu0 : 0 < euclideanNorm u :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu).symm)
  have hxR : R < euclideanNorm x := by
    rw [hxdef, euclideanNorm_inversionMap]
    exact (lt_inv_comm₀ hR hu0).2 huR
  have hx0 : R < euclideanNorm (x - 0) := by rw [sub_zero]; exact hxR
  have hsub' : {y : EuclideanPoint (n + 1) | R ≤ euclideanNorm (y - 0)} ⊆ U := fun y hy =>
    hsub (show R ≤ euclideanNorm y by
      have h : R ≤ euclideanNorm (y - 0) := hy
      rwa [sub_zero] at h)
  have hS : {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R} ⊆ U := fun y hy =>
    hsub' (show R ≤ euclideanNorm (y - 0) from le_of_eq (Eq.symm hy))
  have hSx : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R}, y ≠ x :=
    fun y hy hyx => by
      have h1 : euclideanNorm (y - 0) = R := hy
      rw [hyx] at h1
      rw [h1] at hx0
      exact lt_irrefl _ hx0
  have hlim' : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 (𝔈 0)) := by
    rw [map_zero]; exact hlim
  have hgc : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have hdiff : ∀ z ∈ U, DifferentiableAt ℝ (cliffordCoordinates g) z := fun z hz =>
    (hgc.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
  have hxU : x ∈ U := hsub hxR.le
  have hR0 : 0 ≤ R := hR.le
  -- the constants
  set c₀ : ℝ := 2 / (((n + 1 : ℕ) : ℝ) - 2)
  set V : EuclideanCliffordAlgebra (n + 1) :=
    -(euclideanNormSq u ^ (-((n + 1 : ℕ) : ℝ) / 2) •
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) u)
  set A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
    fun y => fundamentalSolution (n + 1) (y - x)
  set B : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y =>
    (euclideanCliffordCoordinateEquiv (n + 1)).symm
      (fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x) x)
  -- the kernel on the sphere
  have hker : ∀ y ∈ {y : EuclideanPoint (n + 1) | euclideanNorm (y - 0) = R},
      sphericalKernel (n + 1) y u = (A y + (c₀ * area⁻¹) • B y) * V := fun y hy => by
    rw [sphericalKernel_eq hn' hu (hSx y hy), smoothEuler_fundamentalSolution_sub (hSx y hy).symm]
    simp only [A, B, V, smul_smul, mul_neg, mul_smul_comm]
    rfl
  -- continuity on the sphere
  have hKon : ContDiffOn ℝ ∞ (cliffordCoordinates (cauchyKernel (n + 1))) {0}ᶜ := fun z hz =>
    (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hcK : ContinuousOn (fun z => fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) z)
      {0}ᶜ :=
    hKon.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hA : ContinuousOn (cliffordCoordinates A) {y | euclideanNorm (y - 0) = R} := by
    have : cliffordCoordinates A =
        fun y => (-area⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) := by
      funext y
      simp only [A, cliffordCoordinates_apply, fundamentalSolution, map_smul, area]
    rw [this]
    intro y hy
    have hc : ContinuousAt (fun y => cliffordCoordinates (cauchyKernel (n + 1)) (y - x)) y :=
      (cliffordSmoothAt_cauchyKernel (sub_ne_zero.2 (hSx y hy))).continuousAt.comp
        (f := fun y => y - x) (continuousAt_id.sub continuousAt_const)
    exact (hc.const_smul (-area⁻¹)).continuousWithinAt
  have hB : ContinuousOn (cliffordCoordinates B) {y | euclideanNorm (y - 0) = R} := by
    have : cliffordCoordinates B =
        fun y => fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x) x := by
      funext y
      simp only [B, cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
    rw [this]
    refine ContinuousOn.clm_apply ?_ continuousOn_const
    refine hcK.comp (continuousOn_id.sub continuousOn_const) fun y hy => ?_
    exact sub_ne_zero.2 (hSx y hy)
  have hconj : cliffordCoordinates (smoothConj g) = cliffordConjCoordinates (n + 1) ∘
      cliffordCoordinates g := by
    funext y
    simp only [Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoordinates_apply,
      smoothConj]
  have hgS : ContinuousOn (cliffordCoordinates (smoothConj g))
      {y | euclideanNorm (y - 0) = R} := by
    rw [hconj]
    exact (cliffordConjCoordinates (n + 1)).continuous.comp_continuousOn (hgc.continuousOn.mono hS)
  -- the two fluxes
  have hfluxA : ballFluxMul 0 R (smoothConj g) A = -𝔈 (smoothConj g x) := by
    rw [ballFluxMul_smoothConj_of_cliffordConj_eq_neg fun y => cliffordConj_fundamentalSolution _]
    have h := cliffordCoordinates_eq_sub_ballFluxMul_of_tendsto hR hx0 hU hsub' hg hD hlim'
    have hA' : ballFluxMul 0 R A g = -cliffordCoordinates g x := by
      rw [h, map_zero]
      abel
    rw [hA', map_neg, ← Function.comp_apply (f := cliffordConjCoordinates (n + 1)), ← hconj]
    rfl
  have hfluxB : ballFluxMul 0 R (smoothConj g) B =
      (-area) • 𝔈 (smoothEuler (smoothConj g) x) := by
    rw [ballFluxMul_smoothConj_of_cliffordConj_eq_neg fun y =>
      cliffordConj_symm_fderiv_cauchyKernel _ _]
    have hd := fderiv_cliffordCoordinates_eq_ballFluxMul_of_tendsto hR hx0 hU hsub' hg hD hlim' x
    rw [← hareadef] at hd
    have hB' : ballFluxMul 0 R B g = (-area) • fderiv ℝ (cliffordCoordinates g) x x := by
      rw [hd, smul_smul, neg_mul_neg, mul_inv_cancel₀ harea.ne', one_smul]
    rw [hB', map_smul, cliffordCoordinates_smoothEuler_apply
      (differentiableAt_cliffordCoordinates_smoothConj (hdiff x hxU)), hconj,
      ContinuousLinearEquiv.comp_fderiv]
    rfl
  -- assemble
  have hcoef : c₀ * area⁻¹ * -area = -c₀ := by field_simp
  rw [ballFluxMul_congr (g₂ := smoothConj g) (f₂ := fun y => (A y + (c₀ * area⁻¹) • B y) * V)
      fun w => ⟨rfl, hker _ (euclideanNorm_sphere_point hR0 w)⟩,
    ballFluxMul_add_smul_mul_const hR0 hgS hA hB, hfluxA, hfluxB, smul_smul, hcoef]
  have h1 : -𝔈 (smoothConj g x) + (-c₀) • 𝔈 (smoothEuler (smoothConj g) x) =
      𝔈 (-(smoothConj g x + c₀ • smoothEuler (smoothConj g) x)) := by
    rw [map_neg, map_add, map_smul, neg_smul]
    abel
  have hD' : smoothRightDirac (smoothConj g) x = 0 := by
    rw [smoothRightDirac_smoothConj_apply (hdiff x hxU), hD hxU, Pi.zero_apply, map_zero,
      neg_zero]
  rw [h1, cliffordMulCoord_apply, cliffordCoordinates_apply (sphericalTransformDirac g),
    sphericalTransformDirac, smul_smoothRightDirac_kelvinTransform_apply hn' hu
      (differentiableAt_cliffordCoordinates_smoothConj (hdiff x hxU)) hD', ← map_neg]
  congr 1
  simp only [V, neg_mul, mul_neg, neg_neg, mul_smul_comm, smul_neg]
  rfl

end Outer

/-! ## The Laurent series of the printed transform -/

/-- **The Euler derivative through the Taylor series**, `n ≥ 2`: for `f` monogenic of class `C²` on
an open `Ω ⊇ B(0, R)` and `|x| < R`, `E f(x) = ∑ₖ (k/k!) T_k(x)`, `T_k = D^k f(0)(x, …, x)` the
Taylor terms at `0` (`cliffordTaylorTerm`), in coordinates: along the ray through `x` the Taylor
series is a power series in `t`, differentiated term by term at `t = 1`
(`hasDerivAt_tsum_pow_smul_one`). -/
theorem hasSum_smoothEuler_cliffordTaylorTerm (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {x : EuclideanPoint n} (hx : euclideanNorm x < R) :
    HasSum (fun k : ℕ => ((k : ℝ) * ((k.factorial : ℝ))⁻¹) •
        cliffordCoordinates (cliffordTaylorTerm f 0 k) x)
      (euclideanCliffordCoordinateEquiv n (smoothEuler f x)) := by
  set e := euclideanSpaceEquiv n
  set x' := e.symm x with hx'
  have hnx : ‖x'‖ = euclideanNorm x := norm_euclideanSpaceEquiv_symm x
  have hex : e x' = x := by rw [hx', ContinuousLinearEquiv.apply_symm_apply]
  set a : ℕ → EuclideanCliffordCoordinates n := fun k =>
    ((k.factorial : ℝ))⁻¹ • cliffordCoordinates (cliffordTaylorTerm f 0 k) x with hadef
  -- the series along the ray
  have hray : ∀ s : ℝ, ‖s • x'‖ < R →
      HasSum (fun k => s ^ k • a k) (cliffordCoordinates f (s • x)) := fun s hs => by
    have h := hasSum_cliffordTaylorTerm_of_ball_subset hn hΩ hf hD hB (x := s • x')
      (mem_ball_zero_iff.2 hs)
    have hpt : e (s • x' - 0) = s • x := by rw [sub_zero, map_smul, hex]
    have hpt' : e (s • x') = s • x := by rw [map_smul, hex]
    simp only [cliffordCoordinatesL2] at h
    rw [hpt'] at h
    convert h using 1
    funext k
    rw [hpt, hadef]
    simp only [cliffordCoordinates_apply, cliffordTaylorTerm_smul, map_smul]
    rw [smul_comm]
  -- the bound
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (‖x'‖ + R) / 2 := ⟨_, rfl⟩
  have hxρ : ‖x'‖ < ρ := by rw [hρ, hnx]; linarith
  have hρR : ρ < R := by rw [hρ, hnx] at *; linarith
  have hρ0 : 0 < ρ := (norm_nonneg _).trans_lt hxρ
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hf hD hB hρR
  have h0C : ∀ k, 0 ≤ C k := fun k =>
    (norm_nonneg _).trans (hCb k 0 (mem_closedBall_self hρ0.le))
  set M := ∑' k, C k
  set z : EuclideanSpace ℝ (Fin n) := (ρ / ‖x'‖) • x' with hzdef
  have hz : z ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) ρ := by
    rw [mem_closedBall_zero_iff, hzdef, norm_smul, Real.norm_of_nonneg (by positivity)]
    rcases eq_or_ne ‖x'‖ 0 with h | h
    · rw [h, mul_zero]; exact hρ0.le
    · rw [div_mul_cancel₀ _ h]
  have hxz : x = (‖x'‖ / ρ) • e z := by
    rcases eq_or_ne ‖x'‖ 0 with h | h
    · have : x' = 0 := norm_eq_zero.1 h
      rw [h, zero_div, zero_smul, ← hex, this, map_zero]
    · rw [hzdef, map_smul, hex, smul_smul, div_mul_div_comm, mul_comm ‖x'‖ ρ,
        div_self (mul_ne_zero hρ0.ne' h), one_smul]
  have ha : ∀ k, ‖a k‖ ≤ M * (‖x'‖ / ρ) ^ k := fun k => by
    have hb := hCb k z hz
    rw [sub_zero] at hb
    have hak : a k = (‖x'‖ / ρ) ^ k • (((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) z) := by
      rw [hadef]
      simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
      conv_lhs => rw [hxz, cliffordTaylorTerm_smul, map_smul]
      rw [smul_comm]
    rw [hak, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul (hb.trans (hC.le_tsum k fun j _ => h0C j)) le_rfl (by positivity)
      ((h0C k).trans (hC.le_tsum k fun j _ => h0C j))
  obtain ⟨hDer, hS⟩ := hasDerivAt_tsum_pow_smul_one (div_nonneg (norm_nonneg _) hρ0.le)
    ((div_lt_one hρ0).2 hxρ) ha
  -- the derivative along the ray through the Euler operator
  have hxΩ : x ∈ Ω := by
    have : x' ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_ball_zero_iff, hnx]; exact hx
    have h := hB this
    rwa [Set.mem_preimage, hex] at h
  have hG : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    ((show ContDiffOn ℝ 2 (cliffordCoordinates f) Ω from hf).differentiableOn
      (by norm_num)).differentiableAt (hΩ.mem_nhds hxΩ)
  have hchain : HasDerivAt (fun s : ℝ => cliffordCoordinates f (s • x))
      (fderiv ℝ (cliffordCoordinates f) x x) 1 := by
    have hl : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const x
    rw [one_smul] at hl
    exact hG.hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (by rw [one_smul])
  have hev : (fun s : ℝ => cliffordCoordinates f (s • x)) =ᶠ[𝓝 1]
      fun s => ∑' k, s ^ k • a k := by
    have hopen : IsOpen {s : ℝ | ‖s • x'‖ < R} :=
      isOpen_lt (continuous_id.smul continuous_const).norm continuous_const
    filter_upwards [hopen.mem_nhds (by simpa [hnx] using hx)] with s hs
    rw [(hray s hs).tsum_eq]
  have heq := (hDer.congr_of_eventuallyEq hev).unique hchain
  rw [cliffordCoordinates_smoothEuler_apply hG, ← heq]
  convert hS.hasSum using 1
  funext k
  rw [hadef, smul_smul]

/-- **The Laurent series of the printed spherical transform** [BDS82, 13.5, pp. 104–105], `n ≥ 3`:
for `f` monogenic of class `C²` on an open set containing `B(0, R)`, `s f(u) = ∑ₖ s(Pₖ f)(u)` for
`|u| > 1/R`, `Pₖ f = T_k/k!` the Taylor terms of `f` at `0`, `s` the printed transform, in
coordinates. Each `s(Pₖ f)` is `((m + 2k − 1)/(m − 1)) (I* Pₖ f)‾`
(`sphericalTransformDirac_of_mem_homogeneousMonogenic`), a right outer spherical monogenic of order
`k`, and `s f = (I* (f + 2 E f/(m − 1)))‾` (`sphericalTransformDirac_eq`) with
`E f = ∑ₖ k Pₖ f` (`hasSum_smoothEuler_cliffordTaylorTerm`). -/
theorem hasSum_sphericalTransformDirac_cliffordTaylorTerm (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hR : 0 < R) (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {u : EuclideanPoint n} (hu : u ≠ 0) (huR : R⁻¹ < euclideanNorm u) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u)
      (cliffordCoordinates (sphericalTransformDirac f) u) := by
  set E := euclideanCliffordCoordinateEquiv n
  have hn2 : 2 ≤ n := by omega
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn'
  set c : ℝ := 2 / ((n : ℝ) - 2) with hcdef
  set x := inversionMap u with hxdef
  have hu0 : 0 < euclideanNorm u := (inv_pos.2 hR).trans huR
  have hxR : euclideanNorm x < R := by
    rw [hxdef, euclideanNorm_inversionMap]
    exact (inv_lt_comm₀ hu0 hR).2 huR
  have hx' : (euclideanSpaceEquiv n).symm x ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
    rw [mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm]; exact hxR
  have hxΩ : x ∈ Ω := by
    have h := hB hx'
    rwa [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at h
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates f) x :=
    ((show ContDiffOn ℝ 2 (cliffordCoordinates f) Ω from hf).differentiableOn
      (by norm_num)).differentiableAt (hΩ.mem_nhds hxΩ)
  -- the Taylor series of `f` and of `E f` at `x`
  have hT : HasSum (fun k => ((k.factorial : ℝ))⁻¹ •
      cliffordCoordinates (cliffordTaylorTerm f 0 k) x) (cliffordCoordinates f x) := by
    have h := hasSum_cliffordTaylorTerm_of_ball_subset hn2 hΩ hf hD hB hx'
    simpa only [cliffordCoordinatesL2, sub_zero, ContinuousLinearEquiv.apply_symm_apply] using h
  have hE := hasSum_smoothEuler_cliffordTaylorTerm hn2 hΩ hf hD hB hxR
  have hsum := hT.add (hE.const_smul c)
  -- the conjugated inversion acts linearly on the value at `x`
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap (E.toLinearMap ∘ₗ cliffordConj ∘ₗ
      (LinearMap.mulLeft ℝ (cauchyKernel n u)) ∘ₗ E.symm.toLinearMap)
  have hLg : ∀ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      L (cliffordCoordinates g x) = cliffordCoordinates (sphericalTransform g) u := fun g => by
    simp [L, E, cliffordCoordinates_apply, sphericalTransform, smoothConj, smoothInversion, x]
  have hL := L.hasSum hsum
  convert hL using 1
  · funext k
    obtain ⟨Q, hQ, hQeq⟩ := exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn2 hΩ hf
      hD (y₀ := 0) (by rw [map_zero]; exact hB (mem_ball_self hR)) k
    have hs := sphericalTransformDirac_of_mem_homogeneousMonogenic hn' hQ hu
    rw [hQeq] at hs
    rw [cliffordCoordinates_apply, hs, map_smul, ← cliffordCoordinates_apply, ← hLg, map_add,
      map_smul, map_smul, map_smul, smul_smul, smul_smul, ← add_smul]
    congr 1
    rw [hcdef]
    field_simp
  · rw [cliffordCoordinates_apply, sphericalTransformDirac_eq hn' hu hdiff (hD hxΩ),
      ← cliffordCoordinates_apply, ← hLg, cliffordCoordinates_apply, map_add, map_smul]
    rfl

/-- **The weighted series of printed transforms** [BDS82, 13.10, p. 107], `n ≥ 3`: for `f`
monogenic on an open set containing `B(0, R)`, the series
`∑ₖ ((m − 1)/(m + 2k − 1)) s(Pₖ f)(u)`, `s` the printed transform, converges on `|u| > 1/R` to the
conjugated inversion `(I* f)‾` (`sphericalTransform`), right monogenic there and vanishing at
infinity: the weights undo the factors of `sphericalTransformDirac_of_mem_homogeneousMonogenic`,
leaving the Laurent series of `(I* f)‾` (`hasSum_sphericalTransform_cliffordTaylorTerm`). -/
theorem hasSum_weighted_sphericalTransformDirac_cliffordTaylorTerm (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) {R : ℝ} (hR : 0 < R)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    SmoothRightMonogenicOnNhd (sphericalTransform f) {u | R⁻¹ < euclideanNorm u} ∧
      Tendsto (cliffordCoordinates (sphericalTransform f)) (cocompact _) (𝓝 0) ∧
      ∀ u : EuclideanPoint n, R⁻¹ < euclideanNorm u →
        HasSum (fun k : ℕ => (((n : ℝ) - 2) /((n : ℝ) - 2 + 2 * k) * ((k.factorial : ℝ))⁻¹) •
            cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u)
          (cliffordCoordinates (sphericalTransform f) u) := by
  have hn2 : 2 ≤ n := by omega
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have hf2 : CliffordContDiffOn 2 f Ω := hs.cliffordContDiffOn 2
  have hball : euclideanBall (0 : EuclideanPoint n) R ⊆ Ω := fun y hy => by
    have : (euclideanSpaceEquiv n).symm y ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R := by
      rw [mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm, ← sub_zero y]; exact hy
    have h := hB this
    rwa [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at h
  have h0 : (0 : EuclideanPoint n) ∈ Ω := hball (by
    show euclideanNorm ((0 : EuclideanPoint n) - 0) < R
    simpa [euclideanNorm, euclideanNormSq] using hR)
  refine ⟨fun u hu => hf.sphericalTransform u ?_, ?_, fun u hu => ?_⟩
  · obtain ⟨hu0, hux⟩ := inversionMap_mem_euclideanBall_of_inv_lt hR hu
    exact ⟨hu0, hball hux⟩
  · have hI := tendsto_smoothInversion_cocompact (f := f) hn2 (hf 0 h0).1.continuousAt
    have hconj : cliffordCoordinates (sphericalTransform f) =
        cliffordConjCoordinates n ∘ cliffordCoordinates (smoothInversion f) := by
      funext y
      simp only [Function.comp_apply, cliffordCoordinates_apply, cliffordConjCoordinates_apply,
        sphericalTransform, smoothConj]
    rw [hconj]
    simpa using ((cliffordConjCoordinates n).continuous.tendsto 0).comp hI
  · have hu0 := (inversionMap_mem_euclideanBall_of_inv_lt hR hu).1
    have h := hasSum_sphericalTransform_cliffordTaylorTerm hn2 hΩ hf2 hD hR hB hu0 hu
    convert h using 1
    funext k
    obtain ⟨Q, hQ, hQeq⟩ := exists_homogeneousMonogenic_realize_eq_cliffordTaylorTerm hn2 hΩ hf2
      hD (y₀ := 0) (by rw [map_zero]; exact h0) k
    have hsk := sphericalTransformDirac_of_mem_homogeneousMonogenic hn' hQ hu0
    rw [hQeq] at hsk
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hpos : (n : ℝ) - 2 + 2 * k ≠ 0 := by intro h; linarith
    have hn2' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn'
    rw [cliffordCoordinates_apply, hsk, map_smul, ← cliffordCoordinates_apply, smul_smul]
    congr 1
    field_simp

/-! ## The Taylor series of the printed transform outside a ball -/

/-- **The Euler derivative through the Laurent series outside a ball**, `n ≥ 3`: for `g` monogenic
of class `C²` on `|y| > ρ` and vanishing at infinity, with Laurent series `g = ∑ₖ I* Bₖ`
(`exists_hasSum_outerMonogenic`), `E g(x) = ∑ₖ (1 − n − k) (I* Bₖ)(x)` for `|x| > ρ`, in
coordinates: `I* Bₖ` is homogeneous of degree `1 − n − k`, and along the ray through `x` the
series is `s^{1−n}` times a power series in `1/s`, differentiated term by term at `s = 1`. -/
theorem exists_hasSum_smoothEuler_outerMonogenic (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      ∀ x, ρ < euclideanNorm x → HasSum (fun k : ℕ => (1 - (n : ℝ) - k) •
        euclideanCliffordCoordinateEquiv n (smoothInversion (cliffordPolynomialRealize n (B k)) x))
        (euclideanCliffordCoordinateEquiv n (smoothEuler g x)) := by
  set E := euclideanCliffordCoordinateEquiv n
  obtain ⟨B, hB, hsum, hbd⟩ := exists_hasSum_outerMonogenic hn hρ hg hD hlim
  have hI : ∀ k y, smoothInversion (cliffordPolynomialRealize n (B k)) y =
      (euclideanNorm y ^ (n + 2 * k))⁻¹ • (CliffordAlgebra.ι (euclideanQuadraticForm n) y *
        cliffordPolynomialRealize n (B k) y) := fun k y =>
    smoothInversion_realize_eq ((mem_homogeneousMonogenicSubmodule _).1 (hB k)).1 y
  have hsum' : ∀ y, ρ < euclideanNorm y → HasSum (fun k => E
      (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y) :=
    fun y hy => by simpa only [hI] using hsum y hy
  refine ⟨B, hB, hsum', fun x hx => ?_⟩
  set Q : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun k => smoothInversion (cliffordPolynomialRealize n (B k)) with hQdef
  have hhom : ∀ k (t : ℝ), 0 < t → ∀ y, Q k (t • y) = t ^ (-((k : ℝ) + n - 1)) • Q k y :=
    fun k => (isOuterSphericalMonogenic_smoothInversion (hB k)).2
  set p : ℝ := 1 - (n : ℝ) with hp
  set b : ℕ → EuclideanCliffordCoordinates n := fun k => E (Q k x) with hb
  have hx0 : 0 < euclideanNorm x := hρ.trans hx
  have hnorm_smul : ∀ s : ℝ, 0 < s → euclideanNorm (s • x) = s * euclideanNorm x := fun s hs => by
    rw [euclideanNorm, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le,
      ← euclideanNorm]
  have hpow : ∀ s : ℝ, 0 < s → ∀ k : ℕ,
      s ^ (-((k : ℝ) + n - 1)) = s ^ p * (s⁻¹) ^ k := fun s hs k => by
    rw [hp, ← Real.rpow_natCast, Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, ← Real.rpow_add hs]
    congr 1
    ring
  -- the series along the ray
  have hray : ∀ s : ℝ, 0 < s → ρ < euclideanNorm (s • x) →
      HasSum (fun k => s ^ p • ((s⁻¹) ^ k • b k)) (cliffordCoordinates g (s • x)) :=
      fun s hs hsx => by
    convert hsum' (s • x) hsx using 1
    funext k
    show s ^ p • (s⁻¹) ^ k • E (Q k x) = E (Q k (s • x))
    rw [hhom k s hs x, map_smul, hpow s hs k, smul_smul]
  have hray1 := hray 1 one_pos (by rw [one_smul]; exact hx)
  simp only [Real.one_rpow, inv_one, one_pow, one_smul] at hray1
  -- the bound
  obtain ⟨ρ', hρ'⟩ : ∃ ρ', ρ' = (ρ + euclideanNorm x) / 2 := ⟨_, rfl⟩
  have hρρ' : ρ < ρ' := by rw [hρ']; linarith
  have hρ'x : ρ' < euclideanNorm x := by rw [hρ']; linarith
  have hρ'0 : 0 < ρ' := hρ.trans hρρ'
  obtain ⟨C, hC, hCb⟩ := hbd ρ' hρρ'
  have h0C : ∀ k, 0 ≤ C k := fun k => (norm_nonneg _).trans (hCb k x hρ'x.le)
  set t : ℝ := euclideanNorm x / ρ' with htdef
  have ht : 0 < t := div_pos hx0 hρ'0
  set y := t⁻¹ • x with hydef
  have hy : ρ' ≤ euclideanNorm y := by
    rw [hydef, hnorm_smul _ (inv_pos.2 ht), htdef, inv_div, div_mul_cancel₀ _ hx0.ne']
  have hxy : x = t • y := by rw [hydef, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  set M : ℝ := t ^ p * ∑' k, C k
  have hb_le : ∀ k, ‖b k‖ ≤ M * (ρ' / euclideanNorm x) ^ k := fun k => by
    have hk := hCb k y hy
    rw [← hI] at hk
    have hbk : b k = (t ^ p * (t⁻¹) ^ k) • E (Q k y) := by
      rw [hb]
      simp only
      rw [hxy, hhom k t ht y, map_smul, hpow t ht k]
    rw [hbk, norm_smul, Real.norm_of_nonneg (by positivity), htdef, inv_div]
    have hCk : C k ≤ ∑' j, C j := hC.le_tsum k fun j _ => h0C j
    calc (euclideanNorm x / ρ') ^ p * (ρ' / euclideanNorm x) ^ k * ‖E (Q k y)‖
        ≤ (euclideanNorm x / ρ') ^ p * (ρ' / euclideanNorm x) ^ k * ∑' j, C j := by
          gcongr
          exact hk.trans hCk
      _ = M * (ρ' / euclideanNorm x) ^ k := by
          show _ = ((euclideanNorm x / ρ') ^ p * ∑' j, C j) * _
          ring
  obtain ⟨hDer, hS⟩ := hasDerivAt_tsum_pow_smul_one (div_nonneg hρ'0.le hx0.le)
    ((div_lt_one hx0).2 hρ'x) hb_le
  -- the derivative of `s ↦ s^p P(1/s)` at `1`
  have hQ1 : HasDerivAt ((fun t : ℝ => ∑' k, t ^ k • b k) ∘ fun s : ℝ => s⁻¹)
      ((-((1 : ℝ) ^ 2)⁻¹) • ∑' k : ℕ, (k : ℝ) • b k) 1 :=
    hDer.scomp_of_eq 1 (hasDerivAt_inv one_ne_zero) (by rw [inv_one])
  have hpow1 : HasDerivAt (fun s : ℝ => s ^ p) (p * (1 : ℝ) ^ (p - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hΦ := hpow1.smul hQ1
  simp only [Real.one_rpow, one_pow, inv_one, mul_one, one_smul, Function.comp_apply] at hΦ
  have hxΩ : x ∈ {y : EuclideanPoint n | ρ < euclideanNorm y} := hx
  have hΩo : IsOpen {y : EuclideanPoint n | ρ < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hG : DifferentiableAt ℝ (cliffordCoordinates g) x :=
    ((show ContDiffOn ℝ 2 (cliffordCoordinates g) _ from hg).differentiableOn
      (by norm_num)).differentiableAt (hΩo.mem_nhds hxΩ)
  have hchain : HasDerivAt (fun s : ℝ => cliffordCoordinates g (s • x))
      (fderiv ℝ (cliffordCoordinates g) x x) 1 := by
    have hl : HasDerivAt (fun s : ℝ => s • x) ((1 : ℝ) • x) 1 :=
      (hasDerivAt_id (1 : ℝ)).smul_const x
    rw [one_smul] at hl
    exact hG.hasFDerivAt.comp_hasDerivAt_of_eq 1 hl (by rw [one_smul])
  have hev : (fun s : ℝ => cliffordCoordinates g (s • x)) =ᶠ[𝓝 1]
      fun s => s ^ p • ∑' k, (s⁻¹) ^ k • b k := by
    have hopen : IsOpen {s : ℝ | 0 < s ∧ ρ < euclideanNorm (s • x)} :=
      (isOpen_lt continuous_const continuous_id).inter
        (isOpen_lt continuous_const (continuous_euclideanNorm.comp
          (continuous_id.smul continuous_const)))
    filter_upwards [hopen.mem_nhds ⟨one_pos, by rw [one_smul]; exact hx⟩] with s hs
    rw [← (hray s hs.1 hs.2).tsum_eq, tsum_const_smul'']
  have heq := (hΦ.congr_of_eventuallyEq hev).unique hchain
  rw [cliffordCoordinates_smoothEuler_apply hG, ← heq]
  have hsum2 := (hray1.const_smul p).add (hS.hasSum.neg)
  convert hsum2 using 1
  · funext k
    rw [hb, hp, sub_smul, sub_eq_add_neg]
  · rw [hray1.tsum_eq]
    simp only [neg_smul, one_smul]
    abel

/-- **The Taylor series of the printed spherical transform** [BDS82, 13.8, p. 106], `n ≥ 3`: for
`g` monogenic of class `C²` on `|y| > ρ` and vanishing at infinity, with Laurent series
`g = ∑ₖ Qₖ g`, `Qₖ g = I* Bₖ` outer spherical monogenics of order `k`
(`exists_hasSum_outerMonogenic`), `s g(u) = ∑ₖ s(Qₖ g)(u)` for `0 < |u| < 1/ρ`, `s` the printed
transform, in coordinates; each `s(Qₖ g)` is `((m + 2k + 1)/(m − 1)) B̄ₖ`, a right inner spherical
monogenic of order `k` (`sphericalTransformDirac_of_isOuterSphericalMonogenic`). -/
theorem exists_hasSum_sphericalTransformDirac_outer (hn : 3 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {ρ : ℝ} (hρ : 0 < ρ)
    (hg : CliffordContDiffOn 2 g {y | ρ < euclideanNorm y})
    (hD : Set.EqOn (smoothDirac g) 0 {y | ρ < euclideanNorm y})
    (hlim : Tendsto (cliffordCoordinates g) (cocompact _) (𝓝 0)) :
    ∃ B : ℕ → CliffordPolynomial n, (∀ k, B k ∈ homogeneousMonogenicSubmodule n k) ∧
      (∀ y, ρ < euclideanNorm y → HasSum (fun k => euclideanCliffordCoordinateEquiv n
        (smoothInversion (cliffordPolynomialRealize n (B k)) y)) (cliffordCoordinates g y)) ∧
      ∀ u : EuclideanPoint n, u ≠ 0 → euclideanNorm u < ρ⁻¹ →
        HasSum (fun k => cliffordCoordinates
            (sphericalTransformDirac (smoothInversion (cliffordPolynomialRealize n (B k)))) u)
          (cliffordCoordinates (sphericalTransformDirac g) u) := by
  set E := euclideanCliffordCoordinateEquiv n
  have hn' : (n : ℝ) ≠ 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn2' : (n : ℝ) - 2 ≠ 0 := sub_ne_zero.2 hn'
  obtain ⟨B, hB, hsum, hE⟩ := exists_hasSum_smoothEuler_outerMonogenic hn hρ hg hD hlim
  refine ⟨B, hB, hsum, fun u hu huρ => ?_⟩
  set c : ℝ := 2 / ((n : ℝ) - 2) with hcdef
  set x := inversionMap u with hxdef
  have hu0 : 0 < euclideanNorm u :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg u) (euclideanNormSq_ne_zero hu).symm)
  have hx : ρ < euclideanNorm x := by
    rw [hxdef, euclideanNorm_inversionMap]
    exact (lt_inv_comm₀ hρ hu0).2 huρ
  have hΩo : IsOpen {y : EuclideanPoint n | ρ < euclideanNorm y} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  have hdiff : DifferentiableAt ℝ (cliffordCoordinates g) x :=
    ((show ContDiffOn ℝ 2 (cliffordCoordinates g) _ from hg).differentiableOn
      (by norm_num)).differentiableAt (hΩo.mem_nhds hx)
  have hs := (hsum x hx).add ((hE x hx).const_smul c)
  set L : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
    LinearMap.toContinuousLinearMap (E.toLinearMap ∘ₗ cliffordConj ∘ₗ
      (LinearMap.mulLeft ℝ (cauchyKernel n u)) ∘ₗ E.symm.toLinearMap)
  have hLg : ∀ h : EuclideanPoint n → EuclideanCliffordAlgebra n,
      L (E (h x)) = cliffordCoordinates (sphericalTransform h) u := fun h => by
    simp [L, E, cliffordCoordinates_apply, sphericalTransform, smoothConj, smoothInversion, x]
  have hL := L.hasSum hs
  convert hL using 1
  · funext k
    have hQ := isOuterSphericalMonogenic_smoothInversion (hB k)
    rw [cliffordCoordinates_apply, (hQ.1 _ (inversionMap_ne_zero
      hu)).sphericalTransformDirac_of_homogeneous hn' hu (a := -((k : ℝ) + n - 1))
      fun t ht => hQ.2 t ht _, map_smul,
      ← cliffordCoordinates_apply, ← hLg, smul_smul, map_add, map_smul]
    have key : 1 + 2 * -((k : ℝ) + n - 1) / ((n : ℝ) - 2) = 1 + c * (1 - n - k) := by
      rw [hcdef]
      field_simp
      ring
    rw [key, add_smul, one_smul]
  · rw [cliffordCoordinates_apply, sphericalTransformDirac_eq hn' hu hdiff (hD hx),
      ← cliffordCoordinates_apply, ← hLg, map_add, map_smul]
    rfl

end CliffordAnalysis
