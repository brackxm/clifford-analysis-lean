/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.Kelvin

/-!
# Homogeneous harmonic functions on `ℝⁿ ∖ {0}`

Let `n ≥ 2`.

* **Removable singularity** (`exists_homogeneousHarmonic_eqOn`): a function smooth and harmonic on
  `ℝⁿ ∖ {0}` and positively homogeneous there of a natural degree `k` agrees there with a
  homogeneous harmonic polynomial of degree `k`.
* **The outer spherical harmonics are all of them** (`exists_homogeneousHarmonic_eqOn_outer`): a
  function smooth and harmonic on `ℝⁿ ∖ {0}` and positively homogeneous there of degree
  `2 − n − k` is `|x|^{2−n−2k} h_k(x)` there, with `h_k` a homogeneous harmonic polynomial of
  degree `k`.  This is the harmonic analogue of `M⁻(k) = I* M⁺(k)`
  (`Spherical/OuterMonogenic.lean`), and the converse of `smoothLaplacian_outerSphericalHarmonic`
  (`Spherical/Kelvin.lean`), which proves `|x|^{2−n−2k} h_k` harmonic off the origin.
* **The Kelvin transform at infinity** (`tendsto_kelvinTransform_cocompact`,
  `kelvinTransform_harmonic_and_tendsto_cocompact`): for `n ≥ 3` and `u` harmonic on an open set
  containing `0`, `K[u]` is harmonic on the inverted set and vanishes at infinity — the forward
  half of [DSS92, II.0.2.5, p. 155].

Values are in `Cl_{0,n}`, so `h_k` is a Clifford-valued harmonic polynomial: each of its real
coordinates is a scalar one.

## The argument

The removable singularity is `Spherical/HomogeneousMonogenic.lean`'s induction with `Δ` for `D`.
In degree `0`, each real coordinate is harmonic and scale-invariant on the punctured space, hence
constant (`exists_const_of_harmonicOnNhd_of_scaleInvariant`) — the one analytic input, and where
`n ≥ 2` is used.  In degree `k + 1`, every `∂ᵢ g` is again smooth, harmonic
(`smoothLaplacian_smoothPartial_eqOn_zero`) and homogeneous of degree `k`, hence a polynomial
`Pᵢ`, and Euler's identity `E g = (k + 1) g` writes `g` as `(k + 1)⁻¹ ∑ᵢ xᵢ Pᵢ`.

For the outer statement, the Kelvin transform `K[F](x) = |x|^{2−n} F(x/|x|²)` is smooth
(`CliffordSmoothOn.kelvinTransform`) and harmonic off the origin, and turns homogeneity of degree
`d` into homogeneity of degree `2 − n − d` (`kelvinTransform_smul_of_homogeneous`), here `k`.  So
`K[F]` is a harmonic polynomial `h_k` off the origin, and `F = K[K[F]] = K[h_k] = |x|^{2−n−2k} h_k`
there.

For `n = 1` the removable singularity fails in degree `0`, as for monogenics: two different
constants on the two half-lines.
-/

noncomputable section

open Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Coordinate derivatives of harmonic functions -/

/-- **Coordinate derivatives of a smooth harmonic function are harmonic**, on an open set:
`Δ ∂ᵢ = ∂ᵢ Δ` for smooth functions, applied to a smooth function agreeing with `g` near each
point. -/
theorem smoothLaplacian_smoothPartial_eqOn_zero
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hg : CliffordSmoothOn g Ω) (hΩ : IsOpen Ω) (hΔ : Set.EqOn (smoothLaplacian g) 0 Ω)
    (i : Fin n) : Set.EqOn (smoothLaplacian (smoothPartial i g)) 0 Ω := by
  intro x hx
  obtain ⟨G, hG, hgG⟩ := hg.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hpartial : smoothPartial i g =ᶠ[𝓝 x] smoothPartial i G := by
    filter_upwards [Filter.Eventually.eventually_nhds hgG] with y hy
    exact smoothPartial_congr_of_eventuallyEq i hy
  have hΔG : smoothLaplacian G =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [Filter.Eventually.eventually_nhds hgG, hΩ.mem_nhds hx] with y hy hyΩ
    rw [← smoothLaplacian_congr_of_eventuallyEq hy]
    exact hΔ hyΩ
  have hcomm : smoothLaplacian (smoothPartial i G) = smoothPartial i (smoothLaplacian G) := by
    rw [smoothLaplacian_eq_sum (hG.smoothPartial i), smoothLaplacian_eq_sum hG,
      smoothPartial_sum i _ fun j _ => (hG.smoothPartial j).smoothPartial j]
    funext y
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smoothPartial_comm j i hG, smoothPartial_comm j i (hG.smoothPartial j)]
  change smoothLaplacian (smoothPartial i g) x = 0
  rw [smoothLaplacian_congr_of_eventuallyEq hpartial, hcomm,
    smoothPartial_congr_of_eventuallyEq i hΔG, smoothPartial_const]

/-! ## Degree zero -/

/-- **Degree zero: a scale-invariant function smooth and harmonic on `ℝⁿ ∖ {0}` is constant
there**, for `n ≥ 2`. -/
theorem exists_const_of_smoothLaplacian_eqOn_zero_of_scaleInvariant (hn : 2 ≤ n)
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g {0}ᶜ)
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {0}ᶜ)
    (hscale : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = g y) :
    ∃ a : EuclideanCliffordAlgebra n, ∀ y : EuclideanPoint n, y ≠ 0 → g y = a := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  have hC2 : CliffordContDiffOn 2 g {0}ᶜ := ContDiffOn.of_le hg (by simp)
  have hharm : InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 g)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) := fun z hz =>
    harmonicAt_of_smoothLaplacian_eqOn_zero hC2 hU hΔ (by simpa using hz)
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
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_smul, hscale _ hz' t ht]
  choose a ha using hcoord
  refine ⟨(euclideanCliffordCoordinateEquiv n).symm a, fun y hy => ?_⟩
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext s
  have := ha s ((euclideanSpaceEquiv n).symm y) (by simpa using hy)
  simpa [cliffordCoordinatesL2] using this

/-! ## The induction on the degree -/

/-- **A homogeneous function of degree `k ∈ ℕ`, smooth and harmonic on `ℝⁿ ∖ {0}`, is a
homogeneous polynomial there**, for `n ≥ 2`. -/
theorem exists_homogeneous_eqOn_of_smoothLaplacian_eqOn_zero (hn : 2 ≤ n) (k : ℕ) :
    ∀ {g : EuclideanPoint n → EuclideanCliffordAlgebra n}, CliffordSmoothOn g {0}ᶜ →
      Set.EqOn (smoothLaplacian g) 0 {0}ᶜ →
      (∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = t ^ (k : ℝ) • g y) →
      ∃ P ∈ homogeneousCliffordSubmodule n k,
        Set.EqOn g (cliffordPolynomialRealize n P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  induction k with
  | zero =>
      intro g hg hΔ hhom
      obtain ⟨a, ha⟩ := exists_const_of_smoothLaplacian_eqOn_zero_of_scaleInvariant hn hg hΔ
        fun y hy t ht => by simpa using hhom y hy t ht
      refine ⟨CliffordPolynomial.tmul a 1,
        CliffordPolynomial.tmul_mem_homogeneous a (MvPolynomial.isHomogeneous_one _ _),
        fun y hy => ?_⟩
      rw [cliffordPolynomialRealize_tmul, ha y hy, map_one, one_smul]
  | succ k ih =>
      intro g hg hΔ hhom
      have hpartial : ∀ i : Fin n, ∃ P ∈ homogeneousCliffordSubmodule n k,
          Set.EqOn (smoothPartial i g) (cliffordPolynomialRealize n P) {0}ᶜ := fun i =>
        ih (hg.smoothPartial hU i) (smoothLaplacian_smoothPartial_eqOn_zero hg hU hΔ i)
          fun y hy t ht => smoothPartial_homogeneous hg (d := k)
            (fun z hz s hs => by rw [hhom z hz s hs]; push_cast; rfl) i hy ht
      choose P hPhom hPeq using hpartial
      have heuler : Set.EqOn (smoothEuler g) (((k + 1 : ℕ) : ℝ) • g) {0}ᶜ :=
        hg.smoothEuler_eqOn_smul hU fun y hy t ht _ => hhom y hy t ht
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

/-- **Removable singularity for homogeneous harmonics of natural degree**: for `n ≥ 2`, a
function smooth and harmonic on `ℝⁿ ∖ {0}` and positively homogeneous there of degree `k ∈ ℕ`
agrees off the origin with a homogeneous harmonic polynomial of degree `k`. -/
theorem exists_homogeneousHarmonic_eqOn (hn : 2 ≤ n) {k : ℕ}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hg : CliffordSmoothOn g {0}ᶜ)
    (hΔ : Set.EqOn (smoothLaplacian g) 0 {0}ᶜ)
    (hhom : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → g (t • y) = t ^ (k : ℝ) • g y) :
    ∃ P ∈ homogeneousHarmonicSubmodule n k,
      Set.EqOn g (cliffordPolynomialRealize n P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  obtain ⟨P, hPhom, hPeq⟩ := exists_homogeneous_eqOn_of_smoothLaplacian_eqOn_zero hn k hg hΔ hhom
  refine ⟨P, (mem_homogeneousHarmonicSubmodule P).2 ⟨hPhom, ?_⟩, hPeq⟩
  apply cliffordPolynomialRealize_eq_zero_of_eqOn_compl_zero (by omega)
  intro y hy
  rw [← smoothLaplacian_cliffordPolynomialRealize, ← smoothLaplacian_eqOn_of_eqOn hU hPeq hy]
  exact hΔ hy

/-! ## The Kelvin transform on smooth homogeneous functions -/

/-- The Kelvin transform of a function smooth on `ℝⁿ ∖ {0}` is smooth there. -/
theorem CliffordSmoothOn.kelvinTransform {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : CliffordSmoothOn u {0}ᶜ) : CliffordSmoothOn (kelvinTransform u) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  rw [cliffordSmoothOn_iff_forall_cliffordSmoothAt hU]
  intro x hx
  have hx0 : x ≠ 0 := hx
  have hcoord : cliffordCoordinates (CliffordAnalysis.kelvinTransform u) = fun y =>
      euclideanNormSq y ^ ((2 - (n : ℝ)) / 2) • cliffordCoordinates u (inversionMap y) := by
    funext y
    simp [CliffordAnalysis.kelvinTransform, cliffordCoordinates_apply, map_smul]
  change ContDiffAt ℝ ∞ _ x
  rw [hcoord]
  exact ((contDiff_euclideanNormSq.contDiffAt.of_le (by simp)).rpow_const_of_ne
    (euclideanNormSq_ne_zero hx0)).smul
    ((hu.cliffordSmoothAt hU (inversionMap_ne_zero hx0)).comp x (contDiffAt_inversionMap hx0))

/-- **The Kelvin transform exchanges the degrees `d` and `2 − n − d`**: if `u` is positively
homogeneous of degree `d` on `ℝⁿ ∖ {0}`, then `K[u]` is positively homogeneous of degree
`2 − n − d` there. -/
theorem kelvinTransform_smul_of_homogeneous
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {d : ℝ}
    (hu : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t → u (t • y) = t ^ d • u y)
    {y : EuclideanPoint n} (hy : y ≠ 0) {t : ℝ} (ht : 0 < t) :
    kelvinTransform u (t • y) = t ^ (2 - (n : ℝ) - d) • kelvinTransform u y := by
  have hty : t • y ≠ 0 := smul_ne_zero ht.ne' hy
  rw [kelvinTransform_of_homogeneous (k := d) hty fun s hs => by
      rw [smul_smul, hu y hy _ (mul_pos hs ht), hu y hy t ht, smul_smul,
        Real.mul_rpow hs.le ht.le],
    kelvinTransform_of_homogeneous (k := d) hy fun s hs => hu y hy s hs,
    hu y hy t ht, euclideanNormSq_smul, Real.mul_rpow (by positivity) (euclideanNormSq_nonneg y),
    smul_smul, smul_smul]
  congr 1
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, mul_right_comm, ← Real.rpow_add ht]
  congr 2
  push_cast
  ring

/-! ## The outer spherical harmonics -/

/-- The **outer spherical harmonic** `|x|^{2−n−2k} P(x)` attached to a Clifford polynomial `P`,
read in degree `k`; `outerSphericalHarmonic` is the case of a scalar polynomial
(`outerSphericalHarmonic_eq_cliffordOuterSphericalHarmonic`). -/
def cliffordOuterSphericalHarmonic (n k : ℕ) (P : CliffordPolynomial n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun y => euclideanNormSq y ^ ((2 - (n : ℝ) - 2 * k) / 2) • cliffordPolynomialRealize n P y

theorem outerSphericalHarmonic_eq_cliffordOuterSphericalHarmonic (k : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    outerSphericalHarmonic n k p =
      cliffordOuterSphericalHarmonic n k (CliffordPolynomial.ofMvPolynomial p) := rfl

/-- `|x|^{2−n−2k} P` is smooth on `ℝⁿ ∖ {0}`. -/
theorem cliffordSmoothOn_cliffordOuterSphericalHarmonic (k : ℕ) (P : CliffordPolynomial n) :
    CliffordSmoothOn (cliffordOuterSphericalHarmonic n k P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  rw [cliffordSmoothOn_iff_forall_cliffordSmoothAt hU]
  intro x hx
  have hcoord : cliffordCoordinates (cliffordOuterSphericalHarmonic n k P) = fun y =>
      euclideanNormSq y ^ ((2 - (n : ℝ) - 2 * k) / 2) •
        cliffordCoordinates (cliffordPolynomialRealize n P) y := by
    funext y
    simp [cliffordOuterSphericalHarmonic, cliffordCoordinates_apply, map_smul]
  change ContDiffAt ℝ ∞ _ x
  rw [hcoord]
  exact ((contDiff_euclideanNormSq.contDiffAt.of_le (by simp)).rpow_const_of_ne
    (euclideanNormSq_ne_zero hx)).smul ((cliffordPolynomialRealize_smooth P).cliffordSmoothAt x)

/-- `|x|^{2−n−2k} P` is positively homogeneous of degree `2 − n − k` for `P` homogeneous of
degree `k`. -/
theorem cliffordOuterSphericalHarmonic_smul {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousCliffordSubmodule n k) {t : ℝ} (ht : 0 < t) (y : EuclideanPoint n) :
    cliffordOuterSphericalHarmonic n k P (t • y) =
      t ^ (2 - (n : ℝ) - k) • cliffordOuterSphericalHarmonic n k P y := by
  simp only [cliffordOuterSphericalHarmonic]
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hP, euclideanNormSq_smul,
    Real.mul_rpow (by positivity) (euclideanNormSq_nonneg y), smul_smul, smul_smul]
  congr 1
  rw [← Real.rpow_natCast t 2, ← Real.rpow_natCast t k, ← Real.rpow_mul ht.le, mul_right_comm,
    ← Real.rpow_add ht]
  congr 2
  push_cast
  ring

/-- `|x|^{2−n−2k} h_k` is harmonic on `ℝⁿ ∖ {0}` for every Clifford-valued `h_k ∈ H_k`. -/
theorem smoothLaplacian_cliffordOuterSphericalHarmonic {k : ℕ} {P : CliffordPolynomial n}
    (hP : P ∈ homogeneousHarmonicSubmodule n k) :
    Set.EqOn (smoothLaplacian (cliffordOuterSphericalHarmonic n k P)) 0 {0}ᶜ := fun x hx => by
  obtain ⟨hPhom, hPharm⟩ := (mem_homogeneousHarmonicSubmodule P).1 hP
  unfold cliffordOuterSphericalHarmonic
  rw [smoothLaplacian_rpow_smul_of_homogeneous (k := (k : ℝ)) hx
    (contDiffAt_two_cliffordPolynomialRealize P x)
    (eventually_homogeneous_of_forall fun t _ => by
      rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hPhom, Real.rpow_natCast]),
    smoothLaplacian_cliffordPolynomialRealize, (hPharm : polynomialLaplacian P = 0), map_zero]
  have hc : (2 - (n : ℝ) - 2 * k) + n - 2 + 2 * k = 0 := by ring
  simp [hc]

/-- **Every homogeneous harmonic function of degree `2 − n − k` on `ℝⁿ ∖ {0}` is an outer
spherical harmonic**: for `n ≥ 2`, a function smooth and harmonic on `ℝⁿ ∖ {0}` and positively
homogeneous there of degree `2 − n − k` is `|x|^{2−n−2k} h_k(x)` off the origin, with `h_k` a
homogeneous harmonic polynomial of degree `k` — the Kelvin transform of `F`. -/
theorem exists_homogeneousHarmonic_eqOn_outer (hn : 2 ≤ n) {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : CliffordSmoothOn F {0}ᶜ)
    (hΔ : Set.EqOn (smoothLaplacian F) 0 {0}ᶜ)
    (hhom : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t →
      F (t • y) = t ^ (2 - (n : ℝ) - k) • F y) :
    ∃ P ∈ homogeneousHarmonicSubmodule n k,
      Set.EqOn F (cliffordOuterSphericalHarmonic n k P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  have hgΔ : Set.EqOn (smoothLaplacian (kelvinTransform F)) 0 {0}ᶜ := fun x hx =>
    kelvinTransform_smoothLaplacian_eqOn_zero hU (ContDiffOn.of_le hF (by simp)) hΔ
      ⟨hx, inversionMap_ne_zero hx⟩
  have hghom : ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t →
      kelvinTransform F (t • y) = t ^ (k : ℝ) • kelvinTransform F y := fun y hy t ht => by
    rw [kelvinTransform_smul_of_homogeneous hhom hy ht]
    congr 2
    ring
  obtain ⟨P, hP, hPeq⟩ := exists_homogeneousHarmonic_eqOn hn hF.kelvinTransform hgΔ hghom
  refine ⟨P, hP, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := hx
  have hK := kelvinTransform_of_homogeneous (u := cliffordPolynomialRealize n P) (k := (k : ℝ))
    hx0 fun t _ => by
      rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
        ((mem_homogeneousHarmonicSubmodule P).1 hP).1, Real.rpow_natCast]
  rw [← kelvinTransform_kelvinTransform (u := F) hx0]
  change euclideanNormSq x ^ ((2 - (n : ℝ)) / 2) • kelvinTransform F (inversionMap x) = _
  rw [hPeq (inversionMap_ne_zero hx0)]
  simpa only [kelvinTransform, cliffordOuterSphericalHarmonic] using hK

/-- **The homogeneous harmonic functions of degree `2 − n − k` on `ℝⁿ ∖ {0}` are exactly the
outer spherical harmonics**, for `n ≥ 2`: `F` is smooth and harmonic on `ℝⁿ ∖ {0}` and positively
homogeneous there of degree `2 − n − k` if and only if `F = |x|^{2−n−2k} h_k` there for a
Clifford-valued `h_k ∈ H_k`. -/
theorem smoothHarmonicHomogeneous_iff_eqOn_cliffordOuterSphericalHarmonic (hn : 2 ≤ n) {k : ℕ}
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} :
    (CliffordSmoothOn F {0}ᶜ ∧ Set.EqOn (smoothLaplacian F) 0 {0}ᶜ ∧
      ∀ y : EuclideanPoint n, y ≠ 0 → ∀ t : ℝ, 0 < t →
        F (t • y) = t ^ (2 - (n : ℝ) - k) • F y) ↔
      ∃ P ∈ homogeneousHarmonicSubmodule n k,
        Set.EqOn F (cliffordOuterSphericalHarmonic n k P) {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  constructor
  · rintro ⟨hF, hΔ, hhom⟩
    exact exists_homogeneousHarmonic_eqOn_outer hn hF hΔ hhom
  · rintro ⟨P, hP, hEq⟩
    refine ⟨?_, fun x hx => ?_, fun y hy t ht => ?_⟩
    · refine (cliffordSmoothOn_cliffordOuterSphericalHarmonic k P).congr fun x hx => ?_
      simp only [hEq hx]
    · rw [smoothLaplacian_eqOn_of_eqOn hU hEq hx]
      exact smoothLaplacian_cliffordOuterSphericalHarmonic hP hx
    · rw [hEq (smul_ne_zero ht.ne' hy : t • y ≠ 0), hEq hy,
        cliffordOuterSphericalHarmonic_smul ((mem_homogeneousHarmonicSubmodule P).1 hP).1 ht]

/-! ## The Kelvin transform at infinity -/

/-- `|x|^{2a} → 0` at infinity for `a < 0`. -/
theorem tendsto_euclideanNormSq_rpow_cocompact {a : ℝ} (ha : a < 0) :
    Tendsto (fun x : EuclideanPoint n => euclideanNormSq x ^ a) (cocompact _) (𝓝 0) := by
  have hlim : Tendsto (fun x : EuclideanPoint n => ‖x‖ ^ (2 * a)) (cocompact _) (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (y := -(2 * a)) (by linarith)).comp
      (tendsto_norm_cocompact_atTop (E := EuclideanPoint n))
    simpa [Function.comp_def] using h
  refine squeeze_zero' (Eventually.of_forall fun x =>
    Real.rpow_nonneg (euclideanNormSq_nonneg x) a) ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop (E := EuclideanPoint n)).eventually_gt_atTop 0]
    with x hx
  have hpos : 0 < ‖x‖ ^ 2 := by positivity
  calc euclideanNormSq x ^ a ≤ (‖x‖ ^ 2) ^ a :=
        Real.rpow_le_rpow_of_nonpos hpos (sq_norm_le_euclideanNormSq x) ha.le
    _ = ‖x‖ ^ (2 * a) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        norm_num

/-- **The Kelvin transform vanishes at infinity**, coordinatewise, for `n ≥ 3` and `u` continuous
at `0`: `K[u](x) = |x|^{2−n} u(x/|x|²)` with `x/|x|² → 0`. -/
theorem tendsto_kelvinTransform_cocompact (hn : 3 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hu : ContinuousAt (cliffordCoordinates u) 0) :
    Tendsto (cliffordCoordinates (kelvinTransform u)) (cocompact _) (𝓝 0) := by
  have hcoord : cliffordCoordinates (kelvinTransform u) = fun y =>
      euclideanNormSq y ^ ((2 - (n : ℝ)) / 2) • cliffordCoordinates u (inversionMap y) := by
    funext y
    simp [kelvinTransform, cliffordCoordinates_apply, map_smul]
  have ha : (2 - (n : ℝ)) / 2 < 0 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h := (tendsto_euclideanNormSq_rpow_cocompact ha).smul
    (hu.tendsto.comp tendsto_inversionMap_cocompact)
  rw [hcoord]
  simpa [Function.comp_def] using h

/-- **The forward half of [DSS92, II.0.2.5, p. 155]**, `n ≥ 3`: if `u` is `C²` and harmonic on an
open set `Ω ∋ 0`, then `K[u]` is harmonic on `{x ≠ 0 : x/|x|² ∈ Ω}` — for `Ω` the ball
`B(0, R)`, the exterior of `B(0, 1/R)` — and vanishes at infinity. -/
theorem kelvinTransform_harmonic_and_tendsto_cocompact (hn : 3 ≤ n)
    {u : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (h0 : (0 : EuclideanPoint n) ∈ Ω) (hu : CliffordContDiffOn 2 u Ω)
    (hΔ : Set.EqOn (smoothLaplacian u) 0 Ω) :
    Set.EqOn (smoothLaplacian (kelvinTransform u)) 0 ({0}ᶜ ∩ inversionMap ⁻¹' Ω) ∧
      Tendsto (cliffordCoordinates (kelvinTransform u)) (cocompact _) (𝓝 0) :=
  ⟨kelvinTransform_smoothLaplacian_eqOn_zero hΩ hu hΔ,
    tendsto_kelvinTransform_cocompact hn
      ((ContDiffOn.contDiffAt hu (hΩ.mem_nhds h0)).continuousAt)⟩

end CliffordAnalysis
