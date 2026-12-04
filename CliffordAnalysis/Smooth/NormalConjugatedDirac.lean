/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.CauchyKernel
public import CliffordAnalysis.Polynomial.FischerScalarPart
public import CliffordAnalysis.Euclidean.Grade

/-!
# The normal-conjugated Dirac operator `∂* = N ∂ N`

F. Brackx and H. De Schepper, *The Hilbert transform on a smooth closed hypersurface* (the
"hypersurface paper" below), work in §9 with the operator `∂* = N ∂ N`, `N` the unit normal
field extended off the surface, so that `N² = −1`.  This file proves, for any Clifford-valued
`N` with `N² = −1` on an open set `U` (`diracStar N F = N ∂(N F)`):

* `∂*(N F) = −N ∂F` and `N ∂* F = −∂(N F)` (`diracStar_mul_eqOn`, `mul_diracStar_apply`),
  with no regularity, because `∂` only sees the germ of its argument;
* Lemma 9.1: `∂F = 0` exactly when `∂*(N F) = 0`
  (`smoothDirac_eq_zero_iff_diracStar_mul_eq_zero`,
  `smoothDirac_eqOn_zero_iff_diracStar_mul_eqOn_zero`);
* the true form of the printed Lemma 9.2: `(∂*)² F = N Δ(N F)` for `N F` of class `C²`
  (`diracStar_diracStar_eqOn`), and `∂*(N G) = (∂*)²(N G) = 0` for `G` monogenic.

The printed `(∂*)² = −Δ` is false: for `N = x/|x|` on `ℝᵐ ∖ {0}`, `m ≥ 2`, and `F = 1`,
`(∂*)² 1 = (m − 1)/|x|²` while `Δ1 = 0`
(`not_forall_diracStar_diracStar_eq_neg_smoothLaplacian`).  On the way,
`∂(x/|x|) = −(m − 1)/|x|` and `Δ(x/|x|) = −(m − 1) x/|x|³`, so neither `x/|x|` nor `−x/|x|`
is monogenic or harmonic off the origin.  These computations go through the radial-power
formula `∂(ρ^a x) = −(m + 2a) ρ^a`, `ρ = |x|²` (`smoothDirac_rpow_smul_ι_apply`,
`Smooth/CauchyKernel.lean`, whose case `a = −m/2` is the monogenicity of the Cauchy kernel).
`|x|` is written `√(|x|²)`, which is `euclideanNorm x` by definition.

Finally, the proof of Prop 6.3 uses `ā a = |a|²` for every parabivector `a` (scalar plus
bivector).  This holds for a scalar plus a simple bivector, `a = α + u v`, with
`ā a = α² − 2α⟨u, v⟩ + |u|²|v|² ≥ 0`
(`cliffordConj_mul_self_algebraMap_add_ι_mul_ι`), hence whenever `m ≤ 3`, where every
bivector is simple; it fails from `m = 4` on: for `a = e₁e₂ + e₃e₄`,
`ā a = 2 − 2 e₁e₂e₃e₄` is not a scalar
(`not_forall_parabivector_cliffordConj_mul_self_eq_algebraMap`).
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

open Filter Topology
open scoped ContDiff

variable {m : ℕ}

/-! ## Negation under the coordinate derivatives, without regularity -/

/-- The Dirac operator commutes with negation, for every function. -/
theorem smoothDirac_fun_neg (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothDirac (fun y => -f y) = -smoothDirac f := by
  funext x
  simp only [smoothDirac, smoothPartial_neg, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib]

/-- The Laplacian commutes with negation, for every function. -/
theorem smoothLaplacian_fun_neg (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothLaplacian (fun y => -f y) = -smoothLaplacian f := by
  have hcoord : cliffordCoordinatesL2 (fun y => -f y) = -cliffordCoordinatesL2 f := by
    funext y
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, map_neg, Pi.neg_apply]
  funext x
  simp only [smoothLaplacian, hcoord, InnerProductSpace.laplacian_neg, Pi.neg_apply, map_neg]

/-- The Laplacian of a constant vanishes. -/
theorem smoothLaplacian_const (a : EuclideanCliffordAlgebra m) :
    smoothLaplacian (fun _ : EuclideanPoint m => a) = 0 := by
  have hcoord : cliffordCoordinatesL2 (fun _ : EuclideanPoint m => a) =
      fun _ => euclideanCliffordCoordinateEquiv m a := rfl
  funext x
  simp only [smoothLaplacian, hcoord, InnerProductSpace.laplacian_const, Pi.zero_apply, map_zero]

/-! ## The operator `∂* = N ∂ N` -/

/-- The **normal-conjugated Dirac operator** `∂* F = N ∂ (N F)`, `N` a Clifford-valued field
(on a hypersurface, its unit normal extended off the surface): `(∂* F)(x) = N(x) ∂(N F)(x)`. -/
def diracStar (N F : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fun x => N x * smoothDirac (fun y => N y * F y) x

variable {N F G : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
  {x : EuclideanPoint m}

/-- **`(∂* ∘ N) F = −N ∂F`** on an open set where `N² = −1`: there `N (N F) = −F` near each
point, and `∂` only sees the germ.  No regularity of `N` or `F` is needed. -/
theorem diracStar_mul_eqOn (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1) :
    Set.EqOn (diracStar N fun y => N y * F y) (fun x => -(N x * smoothDirac F x)) U := by
  intro x hx
  have hloc : (fun y => N y * (N y * F y)) =ᶠ[𝓝 x] fun y => -F y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← mul_assoc, hN y hy, neg_one_mul]
  simp only [diracStar]
  rw [smoothDirac_congr_of_eventuallyEq hloc, smoothDirac_fun_neg, Pi.neg_apply, mul_neg]

/-- **`N ∂* F = −∂(N F)`** at every point where `N² = −1`; pure algebra. -/
theorem mul_diracStar_apply (hx : N x * N x = -1) :
    N x * diracStar N F x = -smoothDirac (fun y => N y * F y) x := by
  rw [diracStar, ← mul_assoc, hx, neg_one_mul]

/-- **Lemma 9.1 of the hypersurface paper, pointwise**: on an open set where `N² = −1`,
`∂F (x) = 0` exactly when `∂*(N F)(x) = 0`, `N(x)` being invertible. -/
theorem smoothDirac_eq_zero_iff_diracStar_mul_eq_zero (hU : IsOpen U)
    (hN : ∀ y ∈ U, N y * N y = -1) (hx : x ∈ U) :
    smoothDirac F x = 0 ↔ diracStar N (fun y => N y * F y) x = 0 := by
  rw [diracStar_mul_eqOn hU hN hx, neg_eq_zero]
  constructor
  · intro h
    rw [h, mul_zero]
  · intro h
    have h' := congrArg (N x * ·) h
    simp only [mul_zero, ← mul_assoc, hN x hx, neg_one_mul, neg_eq_zero] at h'
    exact h'

/-- **Lemma 9.1 of the hypersurface paper, on the set**: `F` is monogenic on the open set `U`
(where `N² = −1`) exactly when `N F` is annihilated by `∂*` there. -/
theorem smoothDirac_eqOn_zero_iff_diracStar_mul_eqOn_zero (hU : IsOpen U)
    (hN : ∀ y ∈ U, N y * N y = -1) :
    Set.EqOn (smoothDirac F) 0 U ↔ Set.EqOn (diracStar N fun y => N y * F y) 0 U :=
  ⟨fun h _ hx => (smoothDirac_eq_zero_iff_diracStar_mul_eq_zero hU hN hx).1 (h hx),
    fun h _ hx => (smoothDirac_eq_zero_iff_diracStar_mul_eq_zero hU hN hx).2 (h hx)⟩

/-- **The square of `∂*`: `(∂*)² F = N Δ(N F)`** on an open set where `N² = −1` and `N F` is
`C²` — the true form of the printed `(∂*)² = −Δ`.  `N ∂*` is `−∂(N ·)`, so
`(∂*)² F = N ∂(N ∂* F) = −N ∂²(N F) = N Δ(N F)`. -/
theorem diracStar_diracStar_eqOn (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1)
    (hNF : CliffordContDiffOn 2 (fun y => N y * F y) U) :
    Set.EqOn (diracStar N (diracStar N F))
      (fun x => N x * smoothLaplacian (fun y => N y * F y) x) U := by
  intro x hx
  have hloc : (fun y => N y * diracStar N F y) =ᶠ[𝓝 x]
      fun y => -smoothDirac (fun z => N z * F z) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact mul_diracStar_apply (hN y hy)
  have hsq := hNF.smoothDirac_smoothDirac_eqOn hU hx
  simp only [Pi.neg_apply] at hsq
  change N x * smoothDirac (fun y => N y * diracStar N F y) x = _
  rw [smoothDirac_congr_of_eventuallyEq hloc, smoothDirac_fun_neg, Pi.neg_apply, hsq, neg_neg]

/-- **`∂*` annihilates `N G` for `G` monogenic** on an open set where `N² = −1`. -/
theorem diracStar_mul_eqOn_zero (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1)
    (hG : Set.EqOn (smoothDirac G) 0 U) :
    Set.EqOn (diracStar N fun y => N y * G y) 0 U :=
  (smoothDirac_eqOn_zero_iff_diracStar_mul_eqOn_zero hU hN).1 hG

/-- **`(∂*)²` annihilates `N G` for `G` monogenic** on an open set where `N² = −1`.  No
regularity is needed: `∂*(N G)` already vanishes on `U`. -/
theorem diracStar_diracStar_mul_eqOn_zero (hU : IsOpen U) (hN : ∀ y ∈ U, N y * N y = -1)
    (hG : Set.EqOn (smoothDirac G) 0 U) :
    Set.EqOn (diracStar N (diracStar N fun y => N y * G y)) 0 U := by
  intro x hx
  have h0 := diracStar_mul_eqOn_zero hU hN hG
  have hloc : (fun y => N y * diracStar N (fun z => N z * G z) y) =ᶠ[𝓝 x]
      (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [h0 hy, Pi.zero_apply, mul_zero]
  change N x * smoothDirac (fun y => N y * diracStar N (fun z => N z * G z) y) x = 0
  rw [smoothDirac_congr_of_eventuallyEq hloc, smoothDirac_zero, Pi.zero_apply, mul_zero]

/-! ## Radial powers: two Dirac derivatives off the origin -/

/-- **`∂(c ρ^b) = 2bc ρ^(b−1) x`** at `x ≠ 0` for the scalar function `c ρ^b`, `ρ = |x|²`. -/
theorem smoothDirac_const_mul_rpow_smul_one_apply (hx : x ≠ 0) (c b : ℝ) :
    smoothDirac (fun y => (c * euclideanNormSq y ^ b) • (1 : EuclideanCliffordAlgebra m)) x =
      (2 * b * c * euclideanNormSq x ^ (b - 1)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  have hfun : (fun y : EuclideanPoint m =>
      (c * euclideanNormSq y ^ b) • (1 : EuclideanCliffordAlgebra m)) =
      fun y => ∑ _j : Unit, (c * euclideanNormSq y ^ b) • (1 : EuclideanCliffordAlgebra m) := by
    funext y
    rw [Fintype.sum_unique]
  have hp : ∀ i, smoothPartial i (fun y : EuclideanPoint m => ∑ _j : Unit,
      (c * euclideanNormSq y ^ b) • (1 : EuclideanCliffordAlgebra m)) x =
      ∑ _j : Unit, (c * (2 * x i * b * euclideanNormSq x ^ (b - 1))) •
        (1 : EuclideanCliffordAlgebra m) := by
    intro i
    refine smoothPartial_sum_smul_apply i x (fun _ y => c * euclideanNormSq y ^ b) _ _
      (fun _ => ?_)
    have hρ := (hasDerivAt_euclideanNormSq_update x i).rpow_const (p := b)
      (Or.inl (by rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hx))
    simp only [Function.update_eq_self] at hρ
    exact hρ.const_mul c
  rw [hfun]
  change ∑ i, _ • smoothPartial i _ x = _
  simp_rw [hp, Fintype.sum_unique]
  rw [ι_eq_sum_smul_generator, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, Algebra.smul_def, mul_one, ← Algebra.commutes, ← Algebra.smul_def,
    smul_smul]
  congr 1
  ring

/-! ## The radial unit field `N(x) = x / |x|` -/

/-- The **radial unit field** `N(x) = x / |x|`, the unit normal of the spheres centred at the
origin, extended to `ℝᵐ ∖ {0}`; `|x|` is written `√(|x|²)`, which is `euclideanNorm x` by
definition.  At the origin it is `0`. -/
def radialUnitField (m : ℕ) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (Real.sqrt (euclideanNormSq x))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) x

/-- `1 / |x| = (|x|²)^(−1/2)`. -/
theorem inv_sqrt_euclideanNormSq (x : EuclideanPoint m) :
    (Real.sqrt (euclideanNormSq x))⁻¹ = euclideanNormSq x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_neg (euclideanNormSq_nonneg x)]

/-- `N = ρ^(−1/2) x`, `ρ = |x|²`: the radial-power form of the radial unit field. -/
theorem radialUnitField_eq_rpow_smul :
    radialUnitField m = fun y =>
      euclideanNormSq y ^ (-(1 / 2 : ℝ)) • CliffordAlgebra.ι (euclideanQuadraticForm m) y :=
  funext fun y => by rw [radialUnitField, inv_sqrt_euclideanNormSq]

/-- **`N² = −1`** off the origin. -/
theorem radialUnitField_mul_self (hx : x ≠ 0) :
    radialUnitField m x * radialUnitField m x = -1 := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hs : Real.sqrt (euclideanNormSq x) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  rw [radialUnitField, smul_mul_smul_comm, ι_mul_ι_self, smul_smul, ← neg_one_smul ℝ (1 : _)]
  congr 1
  field_simp
  rw [Real.sq_sqrt hρ.le]

/-- The radial unit field is smooth off the origin. -/
theorem cliffordSmoothOn_radialUnitField : CliffordSmoothOn (radialUnitField m) {0}ᶜ := by
  intro y hy
  have hρ : ContDiffAt ℝ ∞ (fun z : EuclideanPoint m => euclideanNormSq z ^ (-(1 / 2 : ℝ))) y :=
    (contDiff_euclideanNormSq (k := ∞)).contDiffAt.rpow_const_of_ne (euclideanNormSq_ne_zero hy)
  have hcoord : cliffordCoordinates (radialUnitField m) = fun z =>
      euclideanNormSq z ^ (-(1 / 2 : ℝ)) •
        euclideanCliffordCoordinateEquiv m (CliffordAlgebra.ι (euclideanQuadraticForm m) z) := by
    funext z
    rw [radialUnitField_eq_rpow_smul, cliffordCoordinates_apply, map_smul]
  change ContDiffWithinAt ℝ ∞ (cliffordCoordinates (radialUnitField m)) _ y
  rw [hcoord]
  exact (hρ.smul ((cliffordSmooth_ι (n := m)).contDiffAt)).contDiffWithinAt

/-- `∂N = −(m − 1) ρ^(−1/2)` off the origin, in radial-power form. -/
theorem smoothDirac_radialUnitField_apply_rpow (hx : x ≠ 0) :
    smoothDirac (radialUnitField m) x =
      (-((m : ℝ) - 1) * euclideanNormSq x ^ (-(1 / 2 : ℝ))) • (1 : EuclideanCliffordAlgebra m) := by
  rw [radialUnitField_eq_rpow_smul, smoothDirac_rpow_smul_ι_apply hx]
  congr 1
  ring

/-- **`∂(x/|x|) = −(m − 1)/|x|`** off the origin: the radial unit field is not monogenic for
`m ≥ 2`. -/
theorem smoothDirac_radialUnitField_apply (hx : x ≠ 0) :
    smoothDirac (radialUnitField m) x =
      (-(((m : ℝ) - 1) / Real.sqrt (euclideanNormSq x))) • (1 : EuclideanCliffordAlgebra m) := by
  rw [smoothDirac_radialUnitField_apply_rpow hx, ← inv_sqrt_euclideanNormSq]
  congr 1
  ring

/-- **`Δ(x/|x|) = −(m − 1) x/|x|³`** off the origin. -/
theorem smoothLaplacian_radialUnitField_apply (hx : x ≠ 0) :
    smoothLaplacian (radialUnitField m) x =
      (-(((m : ℝ) - 1) / Real.sqrt (euclideanNormSq x) ^ 3)) •
        CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hs : Real.sqrt (euclideanNormSq x) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hsq := cliffordSmoothOn_radialUnitField.smoothDirac_smoothDirac_eqOn
    isOpen_compl_singleton (Set.mem_compl_singleton_iff.2 hx)
  have hloc : smoothDirac (radialUnitField m) =ᶠ[𝓝 x] fun y =>
      (-((m : ℝ) - 1) * euclideanNormSq y ^ (-(1 / 2 : ℝ))) • (1 : EuclideanCliffordAlgebra m) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (Set.mem_compl_singleton_iff.2 hx)] with y hy
    exact smoothDirac_radialUnitField_apply_rpow hy
  rw [smoothDirac_congr_of_eventuallyEq hloc, smoothDirac_const_mul_rpow_smul_one_apply hx,
    Pi.neg_apply] at hsq
  rw [← neg_neg (smoothLaplacian _ x), ← hsq, ← neg_smul]
  congr 1
  rw [Real.rpow_sub_one hρ.ne', ← inv_sqrt_euclideanNormSq]
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (euclideanNormSq x) := ⟨_, rfl⟩
  have hρs : euclideanNormSq x = s ^ 2 := by rw [hsdef, Real.sq_sqrt hρ.le]
  have hs0 : s ≠ 0 := hsdef ▸ hs
  rw [← hsdef, hρs]
  field_simp

/-- A nonzero vector is nonzero in the Clifford algebra. -/
theorem ι_ne_zero_of_ne_zero (hx : x ≠ 0) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x ≠ 0 := by
  intro h
  have h2 := ι_mul_ι_self x
  rw [h, zero_mul, eq_comm, smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact (euclideanNormSq_pos hx).ne' (neg_eq_zero.1 h2)
  · exact euclideanCliffordMonomial_ne_zero (∅ : Finset (Fin m))
      (by rw [euclideanCliffordMonomial_empty]; exact h2)

/-- **`x/|x|` is not harmonic**: for `m ≥ 2` its Laplacian vanishes at no point `x ≠ 0`. -/
theorem smoothLaplacian_radialUnitField_ne_zero (hm : 2 ≤ m) (hx : x ≠ 0) :
    smoothLaplacian (radialUnitField m) x ≠ 0 := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hm' : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  rw [smoothLaplacian_radialUnitField_apply hx]
  refine smul_ne_zero ?_ (ι_ne_zero_of_ne_zero hx)
  exact neg_ne_zero.2 (div_pos hm' (pow_pos (Real.sqrt_pos.2 hρ) 3)).ne'

/-- **`−x/|x|` is not harmonic** either: `Δ(−N) = −ΔN`. -/
theorem smoothLaplacian_neg_radialUnitField_ne_zero (hm : 2 ≤ m) (hx : x ≠ 0) :
    smoothLaplacian (fun y => -radialUnitField m y) x ≠ 0 := by
  rw [smoothLaplacian_fun_neg, Pi.neg_apply, neg_ne_zero]
  exact smoothLaplacian_radialUnitField_ne_zero hm hx

/-- **Neither `x/|x|` nor `−x/|x|` is harmonic on any nonempty subset of `ℝᵐ ∖ {0}`**,
`m ≥ 2`. -/
theorem not_eqOn_smoothLaplacian_radialUnitField_zero (hm : 2 ≤ m) {V : Set (EuclideanPoint m)}
    (hV : V ⊆ {0}ᶜ) (hne : V.Nonempty) :
    ¬ Set.EqOn (smoothLaplacian (radialUnitField m)) 0 V ∧
      ¬ Set.EqOn (smoothLaplacian fun y => -radialUnitField m y) 0 V := by
  obtain ⟨y, hy⟩ := hne
  have hy0 : y ≠ 0 := hV hy
  exact ⟨fun h => smoothLaplacian_radialUnitField_ne_zero hm hy0 (h hy),
    fun h => smoothLaplacian_neg_radialUnitField_ne_zero hm hy0 (h hy)⟩

/-! ## `(∂*)² ≠ −Δ`: the printed Lemma 9.2 fails for `N = x/|x|` -/

/-- **`∂* 1 = −(m − 1) x/|x|²`** for `N = x/|x|`, off the origin. -/
theorem diracStar_radialUnitField_one_apply (hx : x ≠ 0) :
    diracStar (radialUnitField m) (fun _ => 1) x =
      (-(((m : ℝ) - 1) / euclideanNormSq x)) • CliffordAlgebra.ι (euclideanQuadraticForm m) x := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hs : Real.sqrt (euclideanNormSq x) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  simp only [diracStar, mul_one]
  rw [smoothDirac_radialUnitField_apply hx, radialUnitField, smul_mul_smul_comm, mul_one]
  congr 1
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (euclideanNormSq x) := ⟨_, rfl⟩
  have hρs : euclideanNormSq x = s ^ 2 := by rw [hsdef, Real.sq_sqrt hρ.le]
  have hs0 : s ≠ 0 := hsdef ▸ hs
  rw [← hsdef, hρs]
  field_simp

/-- **`(∂*)² 1 = (m − 1)/|x|²`** for `N = x/|x|`, off the origin: by `(∂*)² F = N Δ(N F)`,
it is `N ΔN = (m − 1)/|x|²`. -/
theorem diracStar_diracStar_radialUnitField_one_apply (hx : x ≠ 0) :
    diracStar (radialUnitField m) (diracStar (radialUnitField m) fun _ => 1) x =
      (((m : ℝ) - 1) / euclideanNormSq x) • (1 : EuclideanCliffordAlgebra m) := by
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hs : Real.sqrt (euclideanNormSq x) ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
  have hC2 : CliffordContDiffOn 2 (fun y => radialUnitField m y * 1) {0}ᶜ := by
    simp only [mul_one]
    exact cliffordSmoothOn_radialUnitField.cliffordContDiffOn 2
  rw [diracStar_diracStar_eqOn isOpen_compl_singleton (fun y hy => radialUnitField_mul_self hy)
    hC2 (Set.mem_compl_singleton_iff.2 hx)]
  simp only [mul_one]
  rw [smoothLaplacian_radialUnitField_apply hx, radialUnitField, smul_mul_smul_comm,
    ι_mul_ι_self, smul_smul]
  congr 1
  obtain ⟨s, hsdef⟩ : ∃ s, s = Real.sqrt (euclideanNormSq x) := ⟨_, rfl⟩
  have hρs : euclideanNormSq x = s ^ 2 := by rw [hsdef, Real.sq_sqrt hρ.le]
  have hs0 : s ≠ 0 := hsdef ▸ hs
  rw [← hsdef, hρs]
  field_simp

/-- **The printed Lemma 9.2, `(∂*)² = −Δ`, is false**: for `m ≥ 2`, `N = x/|x|` (with `N² = −1`
on the open set `ℝᵐ ∖ {0}`, `cliffordSmoothOn_radialUnitField`, `radialUnitField_mul_self`) and
`F = 1`, `(∂*)² 1 = (m − 1)/|x|² ≠ 0 = −Δ 1` at every `x ≠ 0`. -/
theorem not_forall_diracStar_diracStar_eq_neg_smoothLaplacian (hm : 2 ≤ m) :
    ¬ ∀ x : EuclideanPoint m, x ≠ 0 →
      diracStar (radialUnitField m) (diracStar (radialUnitField m) fun _ => 1) x =
        -smoothLaplacian (fun _ => (1 : EuclideanCliffordAlgebra m)) x := by
  intro h
  set x : EuclideanPoint m := standardBasisVector ⟨0, by omega⟩ with hxdef
  have hx : x ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [hxdef, standardBasisVector] at this
  have hρ : 0 < euclideanNormSq x := euclideanNormSq_pos hx
  have hm' : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  have := h x hx
  rw [diracStar_diracStar_radialUnitField_one_apply hx, smoothLaplacian_const, Pi.zero_apply,
    neg_zero, smul_eq_zero] at this
  rcases this with h1 | h1
  · exact (div_pos hm' hρ).ne' h1
  · exact euclideanCliffordMonomial_ne_zero (∅ : Finset (Fin m))
      (by rw [euclideanCliffordMonomial_empty]; exact h1)

/-! ## `ā a` for a parabivector `a` -/

/-- Conjugation fixes scalars. -/
theorem cliffordConj_algebraMap (α : ℝ) :
    cliffordConj (algebraMap ℝ (EuclideanCliffordAlgebra m) α) = algebraMap ℝ _ α := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, cliffordConj_one]

/-- **`ā a` for a scalar plus a simple bivector**: for `a = α + u v` (`u v` the Clifford product
of two vectors, a scalar plus the simple bivector `u ∧ v`),
`ā a = α² − 2α⟨u, v⟩ + |u|²|v|²`, a scalar. -/
theorem cliffordConj_mul_self_algebraMap_add_ι_mul_ι (α : ℝ) (u v : EuclideanPoint m) :
    cliffordConj (algebraMap ℝ (EuclideanCliffordAlgebra m) α +
        CliffordAlgebra.ι (euclideanQuadraticForm m) u *
          CliffordAlgebra.ι (euclideanQuadraticForm m) v) *
      (algebraMap ℝ (EuclideanCliffordAlgebra m) α +
        CliffordAlgebra.ι (euclideanQuadraticForm m) u *
          CliffordAlgebra.ι (euclideanQuadraticForm m) v) =
      algebraMap ℝ (EuclideanCliffordAlgebra m)
        (α ^ 2 - 2 * α * ∑ i, u i * v i + euclideanNormSq u * euclideanNormSq v) := by
  set A := algebraMap ℝ (EuclideanCliffordAlgebra m) α with hA
  set ιu := CliffordAlgebra.ι (euclideanQuadraticForm m) u
  set ιv := CliffordAlgebra.ι (euclideanQuadraticForm m) v
  have hconj : cliffordConj (A + ιu * ιv) = A + ιv * ιu := by
    rw [map_add, hA, cliffordConj_algebraMap, cliffordConj_mul, cliffordConj_ι, cliffordConj_ι,
      neg_mul_neg]
  have huu : ιu * ιu = algebraMap ℝ _ (-euclideanNormSq u) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply]
  have hvv : ιv * ιv = algebraMap ℝ _ (-euclideanNormSq v) := by
    rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_apply]
  have hswap : ιu * ιv + ιv * ιu = algebraMap ℝ _ (-2 * ∑ i, u i * v i) := by
    rw [CliffordAlgebra.ι_mul_ι_add_swap, polar_euclideanQuadraticForm_eq_sum]
  have hc : ιv * ιu * A = A * (ιv * ιu) := (Algebra.commutes α _).symm
  rw [hconj]
  calc (A + ιv * ιu) * (A + ιu * ιv)
      = A * A + A * (ιu * ιv + ιv * ιu) + ιv * (ιu * ιu) * ιv := by
        rw [add_mul, mul_add, mul_add, hc]
        noncomm_ring
    _ = _ := by
        rw [huu, hswap, ← Algebra.commutes (-euclideanNormSq u) ιv, mul_assoc, hvv, hA,
          ← map_mul, ← map_mul, ← map_mul, ← map_add, ← map_add]
        congr 1
        ring

/-- **`ā a = |a|² ≥ 0` for a scalar plus a simple bivector** `a = α + u v`: the scalar
`α² − 2α⟨u, v⟩ + |u|²|v|² = (α − ⟨u, v⟩)² + |u|²|v|² − ⟨u, v⟩²` is nonnegative by
Cauchy–Schwarz. -/
theorem exists_nonneg_cliffordConj_mul_self_algebraMap_add_ι_mul_ι (α : ℝ)
    (u v : EuclideanPoint m) :
    ∃ r : ℝ, 0 ≤ r ∧
      cliffordConj (algebraMap ℝ (EuclideanCliffordAlgebra m) α +
          CliffordAlgebra.ι (euclideanQuadraticForm m) u *
            CliffordAlgebra.ι (euclideanQuadraticForm m) v) *
        (algebraMap ℝ (EuclideanCliffordAlgebra m) α +
          CliffordAlgebra.ι (euclideanQuadraticForm m) u *
            CliffordAlgebra.ι (euclideanQuadraticForm m) v) =
        algebraMap ℝ (EuclideanCliffordAlgebra m) r := by
  refine ⟨_, ?_, cliffordConj_mul_self_algebraMap_add_ι_mul_ι α u v⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hs : euclideanNormSq u * euclideanNormSq v = (∑ i, u i ^ 2) * ∑ i, v i ^ 2 := rfl
  nlinarith [sq_nonneg (α - ∑ i, u i * v i)]

/-- `e₁e₂ = e_{12}` in `Cl_{0,4}` (indices `0, 1`). -/
theorem euclideanCliffordMonomial_four_01 :
    euclideanCliffordMonomial 4 {0, 1} =
      CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) := by
  rw [euclideanCliffordMonomial_insert_of_lt (by decide) (by decide),
    euclideanCliffordMonomial_singleton]

/-- `e₃e₄ = e_{34}` in `Cl_{0,4}` (indices `2, 3`). -/
theorem euclideanCliffordMonomial_four_23 :
    euclideanCliffordMonomial 4 {2, 3} =
      CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3) := by
  rw [euclideanCliffordMonomial_insert_of_lt (by decide) (by decide),
    euclideanCliffordMonomial_singleton]

/-- **`ā a = 2 − 2 e₁e₂e₃e₄` for the non-simple bivector `a = e₁e₂ + e₃e₄`** of `Cl_{0,4}`, in
monomials: `ā = −a`, `(e₁e₂)² = (e₃e₄)² = −1`, and `e₁e₂` and `e₃e₄` commute with product
`e_{1234}`. -/
theorem cliffordConj_mul_self_monomial_four :
    cliffordConj (euclideanCliffordMonomial 4 {0, 1} + euclideanCliffordMonomial 4 {2, 3}) *
        (euclideanCliffordMonomial 4 {0, 1} + euclideanCliffordMonomial 4 {2, 3}) =
      (2 : ℝ) • (1 : EuclideanCliffordAlgebra 4) -
        (2 : ℝ) • euclideanCliffordMonomial 4 {0, 1, 2, 3} := by
  have hc : ∀ S : Finset (Fin 4), S.card = 2 →
      cliffordConj (euclideanCliffordMonomial 4 S) = -euclideanCliffordMonomial 4 S := by
    intro S hS
    rw [cliffordConj_euclideanCliffordMonomial, hS]
    norm_num
  have hsq : ∀ S : Finset (Fin 4), S.card = 2 →
      euclideanCliffordMonomial 4 S * euclideanCliffordMonomial 4 S = -1 := by
    intro S hS
    rw [euclideanCliffordMonomial_mul_self, hS]
    norm_num
  have h1 : euclideanCliffordMonomial 4 {0, 1} * euclideanCliffordMonomial 4 {2, 3} =
      euclideanCliffordMonomial 4 {0, 1, 2, 3} := by
    rw [euclideanCliffordMonomial_mul, euclideanMonomialSign,
      show symmDiff ({0, 1} : Finset (Fin 4)) {2, 3} = {0, 1, 2, 3} by decide,
      show (({0, 1} : Finset (Fin 4)) ∩ {2, 3}).card +
        ∑ x ∈ ({0, 1} : Finset (Fin 4)), (({2, 3} : Finset (Fin 4)).filter (· < x)).card = 0 by
        decide]
    simp
  have h2 : euclideanCliffordMonomial 4 {2, 3} * euclideanCliffordMonomial 4 {0, 1} =
      euclideanCliffordMonomial 4 {0, 1, 2, 3} := by
    rw [euclideanCliffordMonomial_mul, euclideanMonomialSign,
      show symmDiff ({2, 3} : Finset (Fin 4)) {0, 1} = {0, 1, 2, 3} by decide,
      show (({2, 3} : Finset (Fin 4)) ∩ {0, 1}).card +
        ∑ x ∈ ({2, 3} : Finset (Fin 4)), (({0, 1} : Finset (Fin 4)).filter (· < x)).card = 4 by
        decide]
    norm_num
  rw [map_add, hc _ (by decide), hc _ (by decide)]
  have hexp : ∀ P Q : EuclideanCliffordAlgebra 4,
      (-P + -Q) * (P + Q) = -(P * P + P * Q + Q * P + Q * Q) := fun P Q => by noncomm_ring
  rw [hexp, hsq _ (by decide), hsq _ (by decide), h1, h2, two_smul, two_smul]
  abel

/-- `e₁e₂e₃e₄ = e_{1234}` in `Cl_{0,4}` (indices `0, 1, 2, 3`). -/
theorem euclideanCliffordMonomial_four_0123 :
    euclideanCliffordMonomial 4 {0, 1, 2, 3} =
      CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) *
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3) := by
  rw [euclideanCliffordMonomial_insert_of_lt (by decide) (by decide),
    euclideanCliffordMonomial_insert_of_lt (by decide) (by decide),
    euclideanCliffordMonomial_insert_of_lt (by decide) (by decide),
    euclideanCliffordMonomial_singleton, mul_assoc, mul_assoc]

/-- **`ā a = 2 − 2 e₁e₂e₃e₄` for `a = e₁e₂ + e₃e₄`** in `Cl_{0,4}` (indices `0, 1, 2, 3`). -/
theorem cliffordConj_mul_self_ι_four :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) +
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3)) *
      (CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) +
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3)) =
      algebraMap ℝ (EuclideanCliffordAlgebra 4) 2 -
        (2 : ℝ) • (CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3)) := by
  rw [← euclideanCliffordMonomial_four_0123, ← euclideanCliffordMonomial_four_01,
    ← euclideanCliffordMonomial_four_23, cliffordConj_mul_self_monomial_four,
    Algebra.algebraMap_eq_smul_one]

/-- **`ā a` is not a scalar for the parabivector `a = e₁e₂ + e₃e₄`** of `Cl_{0,4}`: its
`e₁e₂e₃e₄`-coordinate is `−2`. -/
theorem not_exists_cliffordConj_mul_self_ι_four_eq_algebraMap :
    ¬ ∃ r : ℝ,
      cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) +
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
            CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3)) *
        (CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
            CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) +
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
            CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3)) =
        algebraMap ℝ (EuclideanCliffordAlgebra 4) r := by
  rintro ⟨r, hr⟩
  rw [← euclideanCliffordMonomial_four_01, ← euclideanCliffordMonomial_four_23,
    cliffordConj_mul_self_monomial_four, Algebra.algebraMap_eq_smul_one,
    ← euclideanCliffordMonomial_empty] at hr
  have h := congrArg (fun z => euclideanCliffordCoordinateEquiv 4 z {0, 1, 2, 3}) hr
  simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
    ← euclideanCliffordBasis_eq_monomial, euclideanCliffordCoordinateEquiv_basis_apply] at h
  have hne : (∅ : Finset (Fin 4)) ≠ {0, 1, 2, 3} := by decide
  simp only [hne, ite_false, ite_true] at h
  norm_num at h

/-- `e₁e₂ + e₃e₄` is a bivector of `Cl_{0,4}`. -/
theorem ι_four_bivector_mem_euclideanGrade :
    CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 0) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 1) +
        CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 2) *
          CliffordAlgebra.ι (euclideanQuadraticForm 4) (standardBasisVector 3) ∈
      euclideanGrade 4 2 := by
  rw [← euclideanCliffordMonomial_four_01, ← euclideanCliffordMonomial_four_23]
  exact add_mem (euclideanCliffordMonomial_mem_euclideanGrade (n := 4) {0, 1})
    (euclideanCliffordMonomial_mem_euclideanGrade (n := 4) {2, 3})

/-- **The claim `ā a = |a|²` for every parabivector `a` fails** (in the proof of Prop 6.3 of the
hypersurface paper): in `Cl_{0,4}` some scalar-plus-bivector `a` has `ā a` not a scalar.  The
bivector `e₁e₂ + e₃e₄` is not simple; for a scalar plus a simple bivector the claim holds
(`exists_nonneg_cliffordConj_mul_self_algebraMap_add_ι_mul_ι`). -/
theorem not_forall_parabivector_cliffordConj_mul_self_eq_algebraMap :
    ¬ ∀ a ∈ euclideanGrade 4 0 ⊔ euclideanGrade 4 2,
      ∃ r : ℝ, cliffordConj a * a = algebraMap ℝ (EuclideanCliffordAlgebra 4) r :=
  fun h => not_exists_cliffordConj_mul_self_ι_four_eq_algebraMap
    (h _ (Submodule.mem_sup_right ι_four_bivector_mem_euclideanGrade))

end CliffordAnalysis
