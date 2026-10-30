/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HomogeneousDirac
public import CliffordAnalysis.Polynomial.Position
public import CliffordAnalysis.Smooth.Euler
public import CliffordAnalysis.Smooth.ScaleInvariantHarmonic

/-!
# A homogeneous monogenic function on `ℝⁿ ∖ {0}` of degree `k ∈ ℕ` is a polynomial

Let `n ≥ 2` and let `g` be monogenic on `ℝⁿ ∖ {0}` and positively homogeneous there of a
natural degree `k`.  Then `g` agrees on `ℝⁿ ∖ {0}` with the realization of a homogeneous
monogenic polynomial of degree `k` (`SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn`):
the singularity at the origin is removable, and what fills it is an inner spherical monogenic.
This is what `Spherical/OuterMonogenic.lean` needs for the converse of
[DSS92, II.1.2, Remark (5), p. 159].

The proof is an induction on `k` with no integration beyond the base case.

* **Degree `0`.**  Each real coordinate of `g`, read on mathlib's Euclidean space, is harmonic
  on the punctured space (`SmoothMonogenicOnNhd.harmonicOnNhd`) and scale-invariant, hence
  constant (`exists_const_of_harmonicOnNhd_of_scaleInvariant`) — the one analytic input, and
  the place `n ≥ 2` is used.
* **Degree `k + 1`.**  Every `∂ᵢ g` is again monogenic on the punctured space and homogeneous of
  degree `k` (`smoothPartial_homogeneous`), so by induction `∂ᵢ g` is a polynomial `Pᵢ` there.
  Euler's identity `E g = (k + 1) g` (`CliffordSmoothOn.smoothEuler_eqOn_smul`) then writes `g`
  itself as the polynomial `(k + 1)⁻¹ ∑ᵢ xᵢ Pᵢ`.

The polynomial is monogenic because its Dirac derivative realizes to `0` on the dense set
`ℝⁿ ∖ {0}` (`cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero`).

For `n = 1` the statement is false in degree `0`: a function equal to different constants on the
two half-lines is monogenic and homogeneous of degree `0` on `ℝ ∖ {0}`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Realized polynomials vanishing off the origin -/

/-- A realized Clifford polynomial vanishing on `ℝⁿ ∖ {0}` is zero, for `n ≥ 1`: the punctured
space is dense and realizations are continuous and injective. -/
theorem cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero (hn : 1 ≤ n)
    {P : CliffordPolynomial n}
    (hP : Set.EqOn (cliffordPolynomialRealize n P) 0 {0}ᶜ) : P = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcoord : cliffordCoordinates (cliffordPolynomialRealize n P) =
      cliffordCoordinates (cliffordPolynomialRealize n 0) :=
    Continuous.ext_on (dense_compl_singleton (0 : EuclideanPoint n))
      (cliffordPolynomialRealize_smooth P).continuous
      (cliffordPolynomialRealize_smooth 0).continuous
      fun x hx => by simp [cliffordCoordinates_apply, hP hx]
  exact cliffordPolynomialRealize_injective n (cliffordCoordinates_injective hcoord)

/-! ## Coordinate derivatives on the punctured space -/

/-- Coordinate derivatives of a function monogenic on an open set are monogenic there. -/
theorem smoothMonogenicOnNhd_smoothPartial {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hg : SmoothMonogenicOnNhd g Ω) (hΩ : IsOpen Ω) (i : Fin n) :
    SmoothMonogenicOnNhd (smoothPartial i g) Ω := by
  obtain ⟨hsmooth, hdirac⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hg
  refine (smoothMonogenicOnNhd_iff_of_isOpen hΩ).2 ⟨hsmooth.smoothPartial hΩ i, fun x hx => ?_⟩
  obtain ⟨G, hG, hgG⟩ := hsmooth.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hpartial : smoothPartial i g =ᶠ[nhds x] smoothPartial i G := by
    filter_upwards [Filter.Eventually.eventually_nhds hgG] with y hy
    exact smoothPartial_congr_of_eventuallyEq i hy
  have hDG : smoothDirac G =ᶠ[nhds x] fun _ => 0 := by
    filter_upwards [Filter.Eventually.eventually_nhds hgG, hΩ.mem_nhds hx] with y hy hyΩ
    rw [← smoothDirac_congr_of_eventuallyEq hy]
    exact hdirac hyΩ
  have hcomm : smoothDirac (smoothPartial i G) = smoothPartial i (smoothDirac G) := by
    rw [smoothPartial_smoothDirac i hG]
    funext y
    exact Finset.sum_congr rfl fun j _ => by rw [smoothPartial_comm j i hG]
  change smoothDirac (smoothPartial i g) x = 0
  rw [smoothDirac_congr_of_eventuallyEq hpartial, hcomm,
    smoothPartial_congr_of_eventuallyEq i hDG, smoothPartial_const]

/-- **A coordinate derivative of a homogeneous function is homogeneous of one degree less**, on
the punctured space: if `g (t y) = t^(d+1) g(y)` there, then `∂ᵢ g (t y) = t^d ∂ᵢ g (y)`. -/
theorem smoothPartial_homogeneous {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : CliffordSmoothOn g {0}ᶜ) {d : ℝ}
    (hhom : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = t ^ (d + 1) • g y)
    (i : Fin n) {y : EuclideanPoint n} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    smoothPartial i g (t • y) = t ^ d • smoothPartial i g y := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  set c := cliffordCoordinates g
  have hdiff : ∀ z : EuclideanPoint n, z ≠ 0 → DifferentiableAt ℝ c z := fun z hz =>
    (hg.cliffordSmoothAt hU hz).differentiableAt (by simp)
  -- the two sides of the homogeneity identity agree near `y`
  have heq : (fun z => c (t • z)) =ᶠ[nhds y] t ^ (d + 1) • c := by
    filter_upwards [hU.mem_nhds hy] with z hz
    simp only [c, Pi.smul_apply, cliffordCoordinates_apply, hhom z hz t ht, map_smul]
  have hleft : HasFDerivAt (fun z => c (t • z))
      ((fderiv ℝ c (t • y)).comp (t • ContinuousLinearMap.id ℝ (EuclideanPoint n))) y :=
    (hdiff _ hty).hasFDerivAt.comp y
      ((ContinuousLinearMap.id ℝ (EuclideanPoint n)).hasFDerivAt.const_smul t)
  have hright : HasFDerivAt (t ^ (d + 1) • c) (t ^ (d + 1) • fderiv ℝ c y) y :=
    (hdiff y hy).hasFDerivAt.const_smul _
  have hderiv := (hleft.congr_of_eventuallyEq heq.symm).unique hright
  have happly := congrArg (fun L => L (standardBasisVector i)) hderiv
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul] at happly
  -- `t • ∂ᵢ c (t y) = t^(d+1) • ∂ᵢ c (y)`; divide by `t`
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i g _ (hdiff _ hty),
    map_smul, ← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i g _
      (hdiff y hy)]
  have hpow : t ^ (d + 1) = t * t ^ d := by
    rw [Real.rpow_add ht, Real.rpow_one, mul_comm]
  rw [hpow, mul_smul] at happly
  exact smul_right_injective _ ht.ne' happly

/-! ## Degree zero -/

/-- **A scale-invariant function with harmonic coordinates on `ℝⁿ ∖ {0}` is constant there**, for
`n ≥ 2`: each real coordinate is harmonic and scale-invariant on the punctured Euclidean space,
hence constant (`exists_const_of_harmonicOnNhd_of_scaleInvariant`). -/
theorem exists_const_of_harmonicOnNhd_cliffordCoordinatesL2_of_scaleInvariant (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hharm : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 g)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))))
    (hscale : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = g y) :
    ∃ a : EuclideanCliffordAlgebra n, ∀ y : EuclideanPoint n, y ≠ 0 → g y = a := by
  have hdim : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hcoord : ∀ s : Finset (Fin n), ∃ a : ℝ, ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 →
      cliffordCoordinatesL2 g z s = a := by
    intro s
    refine exists_const_of_harmonicOnNhd_of_scaleInvariant hdim
      (hharm.comp_CLM (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Finset (Fin n) => ℝ) s)) fun t ht z hz => ?_
    have hz' : euclideanSpaceEquiv n z ≠ 0 := by simpa using hz
    simp only [cliffordCoordinatesL2,
      cliffordCoordinates_apply, map_smul, hscale _ hz' t ht]
  choose a ha using hcoord
  refine ⟨(euclideanCliffordCoordinateEquiv n).symm a, fun y hy => ?_⟩
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext s
  have := ha s ((euclideanSpaceEquiv n).symm y) (by simpa using hy)
  simpa [cliffordCoordinatesL2] using this

/-- **Degree zero: a scale-invariant function monogenic on `ℝⁿ ∖ {0}` is constant there**, for
`n ≥ 2`: its coordinates are harmonic
(`exists_const_of_harmonicOnNhd_cliffordCoordinatesL2_of_scaleInvariant`). -/
theorem SmoothMonogenicOnNhd.exists_const_of_scaleInvariant (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : SmoothMonogenicOnNhd g {0}ᶜ)
    (hscale : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = g y) :
    ∃ a : EuclideanCliffordAlgebra n, ∀ y : EuclideanPoint n, y ≠ 0 → g y = a := by
  have hpre : (euclideanSpaceEquiv n) ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) = {0}ᶜ := by
    ext z
    simp
  have hharm := hg.harmonicOnNhd isOpen_compl_singleton
  rw [hpre] at hharm
  exact exists_const_of_harmonicOnNhd_cliffordCoordinatesL2_of_scaleInvariant hn hharm hscale

/-! ## The induction on the degree -/

/-- **A homogeneous function of degree `k ∈ ℕ`, monogenic on `ℝⁿ ∖ {0}`, is a homogeneous
polynomial there**, for `n ≥ 2`.  The induction of the module docstring. -/
theorem SmoothMonogenicOnNhd.exists_homogeneous_eqOn (hn : 2 ≤ n) (k : ℕ) :
    ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n}, SmoothMonogenicOnNhd g {0}ᶜ →
      (∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = t ^ (k : ℝ) • g y) →
      ∃ P ∈ homogeneousCliffordSubmodule n k,
        Set.EqOn g (cliffordPolynomialRealize n P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  induction k with
  | zero =>
      intro g hg hhom
      obtain ⟨a, ha⟩ := hg.exists_const_of_scaleInvariant hn fun y hy t ht => by
        simpa using hhom y hy t ht
      refine ⟨CliffordPolynomial.tmul a 1,
        CliffordPolynomial.tmul_mem_homogeneous a (MvPolynomial.isHomogeneous_one _ _),
        fun y hy => ?_⟩
      rw [cliffordPolynomialRealize_tmul, ha y hy, map_one, one_smul]
  | succ k ih =>
      intro g hg hhom
      have hsmooth : CliffordSmoothOn g {0}ᶜ :=
        ((smoothMonogenicOnNhd_iff_of_isOpen hU).1 hg).1
      -- every coordinate derivative is a homogeneous polynomial of degree `k`
      have hpartial : ∀ i : Fin n, ∃ P ∈ homogeneousCliffordSubmodule n k,
          Set.EqOn (smoothPartial i g) (cliffordPolynomialRealize n P) {0}ᶜ := fun i =>
        ih (smoothMonogenicOnNhd_smoothPartial hg hU i) fun y hy t ht =>
          smoothPartial_homogeneous hsmooth (d := k)
            (fun z hz s hs => by rw [hhom z hz s hs]; push_cast; rfl) i hy ht
      choose P hPhom hPeq using hpartial
      -- Euler's identity rebuilds `g` from its derivatives
      have heuler : Set.EqOn (smoothEuler g) (((k + 1 : ℕ) : ℝ) • g) {0}ᶜ :=
        hsmooth.smoothEuler_eqOn_smul hU fun y hy t ht _ => hhom y hy t ht
      refine ⟨((k + 1 : ℕ) : ℝ)⁻¹ • ∑ i, polynomialCoordinateMultiplication i (P i), ?_,
        fun y hy => ?_⟩
      · refine Submodule.smul_of_tower_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
        exact polynomialCoordinateMultiplication_mem_homogeneous i (hPhom i)
      · have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hEy := heuler hy
        simp only [smoothEuler, Pi.smul_apply] at hEy
        rw [map_smul, Pi.smul_apply, map_sum, Finset.sum_apply]
        simp only [cliffordPolynomialRealize_polynomialCoordinateMultiplication]
        rw [← Finset.sum_congr rfl fun i _ => by rw [← hPeq i hy], hEy, smul_smul,
          inv_mul_cancel₀ hk, one_smul]

/-- **Removable singularity for homogeneous monogenics of natural degree**: for `n ≥ 2`, a
function monogenic on `ℝⁿ ∖ {0}` and positively homogeneous there of degree `k ∈ ℕ` agrees
off the origin with an inner spherical monogenic of order `k`. -/
theorem SmoothMonogenicOnNhd.exists_homogeneousMonogenic_eqOn (hn : 2 ≤ n) {k : ℕ}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : SmoothMonogenicOnNhd g {0}ᶜ)
    (hhom : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = t ^ (k : ℝ) • g y) :
    ∃ P ∈ homogeneousMonogenicSubmodule n k,
      Set.EqOn g (cliffordPolynomialRealize n P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  obtain ⟨P, hPhom, hPeq⟩ := hg.exists_homogeneous_eqOn hn k hhom
  refine ⟨P, (mem_homogeneousMonogenicSubmodule P).2 ⟨hPhom, ?_⟩, hPeq⟩
  apply cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero (by omega)
  intro y hy
  rw [← smoothDirac_cliffordPolynomialRealize, ← smoothDirac_eqOn_of_eqOn hU hPeq hy]
  exact (hg y hy).2

end CliffordAnalysis
