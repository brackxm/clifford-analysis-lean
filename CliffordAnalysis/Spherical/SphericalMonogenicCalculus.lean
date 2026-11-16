/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicDistributions

/-!
# The calculus of a vector-valued homogeneous monogenic

[BDS04, §7, pp. 18–21]. For `P_p = ∑ₖ Pₖeₖ` vector-valued, homogeneous of degree `p`, left and
right monogenic (`IsVectorMonogenicHomogeneous`), with `x` read in `Cl_{0,m}` through `ι`.

Most results are stated for `IsCliffordMonogenicHomogeneous p P b`, `P_p = ∑ₖ Pₖbₖ` with
constants `bₖ` satisfying `∑ᵢ eᵢbₖeᵢ = c bₖ`, which [BDKD05] uses for `s`-vector constants,
`c = (−1)^{s+1}(m − 2s)` (`Spherical/MultivectorSphericalMonogenic.lean`); the vector case is
`bₖ = eₖ`, `c = m − 2`. Here:

* `smoothDirac_position_mul_vector`, `smoothRightDirac_mul_position_vector`,
  `smoothRightDirac_position_mul_vector`, `smoothRightDirac_position_mul_mul_position` — the
  list of [BDS04, p. 18]: `∂(xP_p) = (P_px)∂ = −(m + 2p)P_p`, `(xP_p)∂ = (m − 2)P_p` (with
  `∂(P_px) = (m − 2)P_p`, `smoothDirac_mul_position`), and
  `(xP_px)∂ = −(m + 2p + 2)xP_p − (m − 2)P_px`, the right form of Lemma 7.1;
* `neg_smoothDirac_smoothDirac_position_mul_mul_position` — `−∂²(xP_px) = 2(m − 2)P_p`, so
  `Δ(xP_px) = 2(m − 2)P_p` (`Δ = −∂²`); the printed `−2(m − 2)P_p` fails
  (`exists_neg_smoothDirac_smoothDirac_ne_printed`), and `−∂²P_p = −∂²(xP_p) = −∂²(P_px) = 0`;
* `sphericalDiracOmega`, `sphericalDiracOmegaRight` — the angular Dirac operator `∂_ω` from the
  left and from the right, `∂ = ω∂_r + ∂_ω/r`: at `|x| = 1`, `∂_ωF = ∂F − ωEF` and
  `F∂_ω = F∂ − (EF)ω`, `E = r∂_r` the Euler operator, the same for every homogeneous extension of
  a function on the sphere; `position_mul_smoothAngular_eq` — `∂_ω = ωΓ` there;
* `sphericalDiracOmega_vector`, …, `sphericalDiracOmegaRight_position_mul_mul_position` — **the
  list of [BDS04, p. 20]**: `∂_ωP_p = −pωP_p`, `P_p∂_ω = −pP_pω`, `ω∂_ωP_p = P_p∂_ωω = pP_p`,
  `∂_ω(ωP_p) = (P_pω)∂_ω = −(m + p − 1)P_p`, `∂_ω(P_pω) = (ωP_p)∂_ω = (m − 2)P_p − (p + 1)ωP_pω`,
  `∂_ω(ωP_pω) = −(m + p)P_pω − (m − 2)ωP_p`, `(ωP_pω)∂_ω = −(m + p)ωP_p − (m − 2)P_pω`;
* `laplaceBeltrami_coord` — `Δ*P_p = −p(p + m − 2)P_p`, `Δ*` read through
  `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`, i.e. `Δ* = r²Δ − E² − (m − 2)E`, in coordinates;
* `position_mul_add_mul_position` — `xP_p + P_px = −2(p + 1)S_{p+1}` for `P_p = ∂S_{p+1}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐞" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Linearity of the coordinate derivatives -/

theorem smoothPartial_smul_add_smul_apply (i : Fin m)
    {F G : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x)
    (hG : DifferentiableAt ℝ (cliffordCoordinates G) x) (a b : ℝ) :
    smoothPartial i (fun y => a • F y + b • G y) x =
      a • smoothPartial i F x + b • smoothPartial i G x := by
  have hcF : cliffordCoordinates (fun y => a • F y) = a • cliffordCoordinates F := by
    funext y; simp [cliffordCoordinates]
  have hcG : cliffordCoordinates (fun y => b • G y) = b • cliffordCoordinates G := by
    funext y; simp [cliffordCoordinates]
  have haF : DifferentiableAt ℝ (cliffordCoordinates (fun y => a • F y)) x := by
    rw [hcF]; exact hF.const_smul a
  have hbG : DifferentiableAt ℝ (cliffordCoordinates (fun y => b • G y)) x := by
    rw [hcG]; exact hG.const_smul b
  rw [smoothPartial_add_apply i haF hbG]
  congr 1
  · apply (euclideanCliffordCoordinateEquiv m).injective
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i _ x haF, hcF,
      fderiv_const_smul hF, map_smul, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i _ x hF]
    rfl
  · apply (euclideanCliffordCoordinateEquiv m).injective
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i _ x hbG, hcG,
      fderiv_const_smul hG, map_smul, ← cliffordCoordinates_apply,
      cliffordCoordinates_smoothPartial_apply i _ x hG]
    rfl

theorem smoothDirac_smul_add_smul_apply
    {F G : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x)
    (hG : DifferentiableAt ℝ (cliffordCoordinates G) x) (a b : ℝ) :
    smoothDirac (fun y => a • F y + b • G y) x = a • smoothDirac F x + b • smoothDirac G x := by
  simp only [smoothDirac, smoothPartial_smul_add_smul_apply _ hF hG, smul_eq_mul, mul_add,
    mul_smul_comm, Finset.sum_add_distrib, Finset.smul_sum]

/-! ## The left and right Dirac operator on `xP_p`, `P_px`, `xP_px` -/

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

theorem differentiableAt_vector (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates (fun y => ∑ k, P k y • b k)) x :=
  differentiableAt_cliffordCoordinates_sum_smul P b fun k => hP.differentiable k x

theorem vector_homogeneous (x : EuclideanPoint m) (t : ℝ) (_ht : 0 < t) :
    ∑ k, P k (t • x) • b k = t ^ (p : ℝ) • ∑ k, P k x • b k := by
  simp only [hP.homogeneous, Real.rpow_natCast, Finset.smul_sum, smul_smul]

theorem differentiableAt_position_mul (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates (fun y => ιₘ y * ∑ k, P k y • b k)) x := by
  have hFsum : (fun y => ιₘ y * ∑ k, P k y • b k) =
      fun y => ∑ lk : Fin m × ι, (y lk.1 * P lk.2 y) • (𝐞 lk.1 * b lk.2) := by
    funext y
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [hFsum]
  exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun lk =>
    (differentiableAt_apply lk.1 x).mul (hP.differentiable lk.2 x)

theorem position_mul_homogeneous (x : EuclideanPoint m) (t : ℝ) (ht : 0 < t) :
    ιₘ (t • x) * ∑ k, P k (t • x) • b k = t ^ ((p : ℝ) + 1) • (ιₘ x * ∑ k, P k x • b k) := by
  rw [hP.vector_homogeneous x t ht, map_smul, smul_mul_smul_comm, Real.rpow_add ht,
    Real.rpow_one, mul_comm]

/-- `∑ⱼ xⱼ∂ⱼP_p = pP_p`, Euler's identity, Clifford-valued. -/
theorem sum_coord_smul_smoothPartial (x : EuclideanPoint m) :
    ∑ i, x i • ∑ k, coordDeriv i (P k) x • b k = (p : ℝ) • ∑ k, P k x • b k := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul, ← hP.euler k x]

/-- **`∂(xP_p) = −(m + 2p)P_p`** [BDS04, §7]. -/
theorem smoothDirac_position_mul_vector (x : EuclideanPoint m) :
    smoothDirac (fun y => ιₘ y * ∑ k, P k y • b k) x = -((m : ℝ) + 2 * p) • ∑ k, P k x • b k := by
  have hd := hP.differentiableAt_vector x
  have h := smoothDirac_smoothPosition_add hd
  have h0 : smoothDirac (fun y => ∑ k, P k y • b k) x = 0 := by
    simpa using congrFun hP.left x
  rw [h0, mul_zero, add_zero, smoothEuler_eq_smul_of_homogeneous (hP.vector_homogeneous x) hd] at h
  refine h.trans ?_
  module

/-- **`(P_px)∂ = −(m + 2p)P_p`** [BDS04, §7]. -/
theorem smoothRightDirac_mul_position_vector (x : EuclideanPoint m) :
    smoothRightDirac (fun y => (∑ k, P k y • b k) * ιₘ y) x =
      -((m : ℝ) + 2 * p) • ∑ k, P k x • b k := by
  have hd := hP.differentiableAt_vector x
  have h := smoothRightDirac_mul_position_add hd
  have h0 : smoothRightDirac (fun y => ∑ k, P k y • b k) x = 0 := by
    simpa using congrFun hP.right x
  rw [h0, zero_mul, add_zero, smoothEuler_eq_smul_of_homogeneous (hP.vector_homogeneous x) hd] at h
  refine h.trans ?_
  module

/-- **`(xP_p)∂ = cP_p`** where `∑ᵢ eᵢbₖeᵢ = cbₖ` [BDS04, §7], [BDKD05, Proposition 3.1 (ii)]:
`(m − 2)P_p` for vectors, `(−1)^{s+1}(m − 2s)P_p` for `s`-vectors. -/
theorem smoothRightDirac_position_mul_vector {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    smoothRightDirac (fun y => ιₘ y * ∑ k, P k y • b k) x = c • ∑ k, P k x • b k := by
  rw [smoothRightDirac_position_mul_eq (hP.differentiableAt_vector x)
    (sum_generator_mul_sum_mul_generator hc _), congrFun hP.right x, Pi.zero_apply, mul_zero,
    zero_add]

/-- **`(xP_px)∂ = −(m + 2p + 2)xP_p − cP_px`** [BDS04, §7], [BDKD05, Proposition 3.1 (iv)], the
right form of [BDS04, Lemma 7.1]; `−c = (−1)^s(m − 2s)` for `s`-vectors. -/
theorem smoothRightDirac_position_mul_mul_position {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (x : EuclideanPoint m) :
    smoothRightDirac (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) x =
      -((m : ℝ) + 2 * p + 2) • (ιₘ x * ∑ k, P k x • b k) - c • ((∑ k, P k x • b k) * ιₘ x) := by
  have hd := hP.differentiableAt_position_mul x
  have h := smoothRightDirac_mul_position_add hd
  rw [smoothEuler_eq_smul_of_homogeneous (hP.position_mul_homogeneous x) hd,
    hP.smoothRightDirac_position_mul_vector hc x] at h
  rw [eq_sub_of_add_eq h]
  simp only [smul_mul_assoc]
  module

/-! ## The Laplacian, `Δ = −∂²` -/

/-- `∂(xP_px)` as a function. -/
theorem smoothDirac_position_mul_mul_position_fun {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) :
    smoothDirac (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) =
      fun y => (-((m : ℝ) + 2 * p + 2)) • ((∑ k, P k y • b k) * ιₘ y) +
        (-c) • (ιₘ y * ∑ k, P k y • b k) := by
  funext y
  rw [hP.smoothDirac_position_mul_mul_position hc y, sub_eq_add_neg, neg_smul, neg_smul]

/-- **`−∂²(xP_px) = 2cP_p`**, i.e. `Δ(xP_px) = 2(m − 2)P_p` for vectors and
`2(−1)^{s+1}(m − 2s)P_p` for `s`-vectors, `Δ = −∂²` [BDS04, §7], [BDKD05, Proposition 3.1 (vi)]. -/
theorem neg_smoothDirac_smoothDirac_position_mul_mul_position {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (x : EuclideanPoint m) :
    -smoothDirac (smoothDirac (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y)) x =
      (2 * c) • ∑ k, P k x • b k := by
  rw [hP.smoothDirac_position_mul_mul_position_fun hc,
    smoothDirac_smul_add_smul_apply (hP.differentiableAt_mul_position x)
      (hP.differentiableAt_position_mul x),
    hP.smoothDirac_mul_position hc x, hP.smoothDirac_position_mul_vector x]
  module

/-- **`−∂²P_p = −∂²(xP_p) = −∂²(P_px) = 0`**, i.e. `ΔP_p = Δ(xP_p) = Δ(P_px) = 0` [BDS04, §7]. -/
theorem neg_smoothDirac_smoothDirac_eq_zero {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (x : EuclideanPoint m) :
    -smoothDirac (smoothDirac (fun y => ∑ k, P k y • b k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => ιₘ y * ∑ k, P k y • b k)) x = 0 ∧
      -smoothDirac (smoothDirac (fun y => (∑ k, P k y • b k) * ιₘ y)) x = 0 := by
  have hD : smoothDirac (fun y => ∑ k, P k y • b k) = fun _ => 0 := hP.left
  have h0 : ∀ G : EuclideanPoint m → EuclideanCliffordAlgebra m,
      DifferentiableAt ℝ (cliffordCoordinates G) x → (∀ y, smoothDirac G y = 0) →
      smoothDirac (fun y => (1 : ℝ) • G y + (0 : ℝ) • G y) x = 0 := fun G hG h => by
    rw [smoothDirac_smul_add_smul_apply hG hG, h]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hD]
    have := h0 (fun _ => 0) (by simp [cliffordCoordinates])
      (fun y => by simp [smoothDirac])
    simpa using this
  · have hfun : smoothDirac (fun y => ιₘ y * ∑ k, P k y • b k) =
        fun y => (-((m : ℝ) + 2 * p)) • (∑ k, P k y • b k) + (0 : ℝ) • (∑ k, P k y • b k) := by
      funext y; rw [hP.smoothDirac_position_mul_vector y]; simp
    rw [hfun, smoothDirac_smul_add_smul_apply (hP.differentiableAt_vector x)
      (hP.differentiableAt_vector x), congrFun hP.left x]
    simp
  · have hfun : smoothDirac (fun y => (∑ k, P k y • b k) * ιₘ y) =
        fun y => c • (∑ k, P k y • b k) + (0 : ℝ) • (∑ k, P k y • b k) := by
      funext y; rw [hP.smoothDirac_mul_position hc y]; simp
    rw [hfun, smoothDirac_smul_add_smul_apply (hP.differentiableAt_vector x)
      (hP.differentiableAt_vector x), congrFun hP.left x]
    simp

end IsCliffordMonogenicHomogeneous

/-! ## The angular Dirac operator `∂_ω` -/

/-- **The angular Dirac operator from the left** at a point of the unit sphere, `∂_ωF = ∂F − ωEF`:
by `∂ = ω∂_r + ∂_ω/r` and `E = r∂_r` [BDS04, §2], at `r = 1`. For a function on the sphere it is
the same on every homogeneous extension `F`. -/
def sphericalDiracOmega (F : EuclideanPoint m → EuclideanCliffordAlgebra m) (x : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  smoothDirac F x - ιₘ x * smoothEuler F x

/-- **The angular Dirac operator from the right**, `F∂_ω = F∂ − (EF)ω` at `r = 1`. -/
def sphericalDiracOmegaRight (F : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  smoothRightDirac F x - smoothEuler F x * ιₘ x

/-- `∂_ω = ωΓ` on the unit sphere, `Γ = −x∂ − E` (`smoothAngular`), as `Γ_ω = −ω∂_ω`. -/
theorem position_mul_smoothAngular_eq (F : EuclideanPoint m → EuclideanCliffordAlgebra m)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    ιₘ x * smoothAngular F x = sphericalDiracOmega F x := by
  rw [smoothAngular, sphericalDiracOmega, mul_sub, mul_neg, ← mul_assoc,
    ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]
  simp

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

theorem position_mul_mul_position_homogeneous (x : EuclideanPoint m) (t : ℝ) (ht : 0 < t) :
    ιₘ (t • x) * (∑ k, P k (t • x) • b k) * ιₘ (t • x) =
      t ^ ((p : ℝ) + 2) • (ιₘ x * (∑ k, P k x • b k) * ιₘ x) := by
  rw [hP.position_mul_homogeneous x t ht, map_smul, smul_mul_smul_comm, Real.rpow_add ht,
    Real.rpow_add ht, Real.rpow_one, Real.rpow_two]
  congr 1
  ring

theorem differentiableAt_position_mul_mul_position (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates
      (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y)) x := by
  have hFsum : (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) =
      fun y => ∑ a : Fin m × ι × Fin m,
        (y a.2.2 * (P a.2.1 y * y a.1)) • (𝐞 a.2.2 * (b a.2.1 * 𝐞 a.1)) := by
    funext y
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    rw [mul_assoc, ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul, smul_mul_smul_comm]
  rw [hFsum]
  exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun a =>
    (differentiableAt_apply a.2.2 x).mul ((hP.differentiable a.2.1 x).mul
      (differentiableAt_apply a.1 x))

/-- **`∂_ωP_p = −pωP_p`** and **`P_p∂_ω = −pP_pω`** [BDS04, p. 20]. -/
theorem sphericalDiracOmega_vector (x : EuclideanPoint m) :
    sphericalDiracOmega (fun y => ∑ k, P k y • b k) x = -(p : ℝ) • (ιₘ x * ∑ k, P k x • b k) ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • b k) x =
        -(p : ℝ) • ((∑ k, P k x • b k) * ιₘ x) := by
  have hd := hP.differentiableAt_vector x
  have hE := smoothEuler_eq_smul_of_homogeneous (hP.vector_homogeneous x) hd
  constructor
  · rw [sphericalDiracOmega, congrFun hP.left x, hE, Pi.zero_apply, mul_smul_comm]
    module
  · rw [sphericalDiracOmegaRight, congrFun hP.right x, hE, Pi.zero_apply, smul_mul_assoc]
    module

/-- **`ω∂_ωP_p = P_p∂_ωω = pP_p`** on the unit sphere [BDS04, p. 20]. -/
theorem position_mul_sphericalDiracOmega_vector {x : EuclideanPoint m}
    (hx : euclideanNorm x = 1) :
    ιₘ x * sphericalDiracOmega (fun y => ∑ k, P k y • b k) x = (p : ℝ) • ∑ k, P k x • b k ∧
      sphericalDiracOmegaRight (fun y => ∑ k, P k y • b k) x * ιₘ x =
        (p : ℝ) • ∑ k, P k x • b k := by
  obtain ⟨h1, h2⟩ := hP.sphericalDiracOmega_vector x
  have hsq : ιₘ x * ιₘ x = -1 := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]; simp
  constructor
  · rw [h1, mul_smul_comm, ← mul_assoc, hsq]
    simp
  · rw [h2, smul_mul_assoc, mul_assoc, hsq]
    simp

/-- **`∂_ω(ωP_p) = (P_pω)∂_ω = −(m + p − 1)P_p`** on the unit sphere [BDS04, p. 20]. -/
theorem sphericalDiracOmega_position_mul {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    sphericalDiracOmega (fun y => ιₘ y * ∑ k, P k y • b k) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • b k ∧
      sphericalDiracOmegaRight (fun y => (∑ k, P k y • b k) * ιₘ y) x =
        -((m : ℝ) + p - 1) • ∑ k, P k x • b k := by
  have hsq : ιₘ x * ιₘ x = -1 := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]; simp
  constructor
  · rw [sphericalDiracOmega, hP.smoothDirac_position_mul_vector x,
      smoothEuler_eq_smul_of_homogeneous (hP.position_mul_homogeneous x)
        (hP.differentiableAt_position_mul x)]
    simp only [mul_smul_comm, ← mul_assoc, hsq, neg_one_mul, smul_neg]
    module
  · rw [sphericalDiracOmegaRight, hP.smoothRightDirac_mul_position_vector x,
      smoothEuler_eq_smul_of_homogeneous (hP.mul_position_homogeneous x)
        (hP.differentiableAt_mul_position x)]
    simp only [smul_mul_assoc, mul_assoc, hsq, mul_neg_one, smul_neg]
    module

/-- **`∂_ω(P_pω) = (ωP_p)∂_ω = cP_p − (p + 1)ωP_pω`** on the unit sphere where
`∑ᵢ eᵢbₖeᵢ = cbₖ` [BDS04, p. 20], the corrected [BDS04, Lemma 7.2] and its right form; for
`s`-vectors `c = (−1)^{s+1}(m − 2s)` ([BDKD05, Proposition 3.8] prints `(−1)^{s+1}(m − 2)`). -/
theorem sphericalDiracOmega_mul_position {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    sphericalDiracOmega (fun y => (∑ k, P k y • b k) * ιₘ y) x =
        c • ∑ k, P k x • b k -
          ((p : ℝ) + 1) • (ιₘ x * (∑ k, P k x • b k) * ιₘ x) ∧
      sphericalDiracOmegaRight (fun y => ιₘ y * ∑ k, P k y • b k) x =
        c • ∑ k, P k x • b k -
          ((p : ℝ) + 1) • (ιₘ x * (∑ k, P k x • b k) * ιₘ x) := by
  constructor
  · rw [sphericalDiracOmega, hP.smoothDirac_mul_position hc x,
      smoothEuler_eq_smul_of_homogeneous (hP.mul_position_homogeneous x)
        (hP.differentiableAt_mul_position x), mul_smul_comm, ← mul_assoc]
  · rw [sphericalDiracOmegaRight, hP.smoothRightDirac_position_mul_vector hc x,
      smoothEuler_eq_smul_of_homogeneous (hP.position_mul_homogeneous x)
        (hP.differentiableAt_position_mul x), smul_mul_assoc]

/-- **`∂_ω(ωP_pω) = −(m + p)P_pω − cωP_p`** and **`(ωP_pω)∂_ω = −(m + p)ωP_p − cP_pω`** on the
unit sphere where `∑ᵢ eᵢbₖeᵢ = cbₖ` [BDS04, p. 20], [BDKD05, Proposition 3.8]; `−c = −(m − 2)`
for vectors, `(−1)^s(m − 2s)` for `s`-vectors. -/
theorem sphericalDiracOmega_position_mul_mul_position {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) {x : EuclideanPoint m}
    (hx : euclideanNorm x = 1) :
    sphericalDiracOmega (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) x =
        -((m : ℝ) + p) • ((∑ k, P k x • b k) * ιₘ x) - c • (ιₘ x * ∑ k, P k x • b k) ∧
      sphericalDiracOmegaRight (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) x =
        -((m : ℝ) + p) • (ιₘ x * ∑ k, P k x • b k) - c • ((∑ k, P k x • b k) * ιₘ x) := by
  have hsq : ιₘ x * ιₘ x = -1 := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]; simp
  have hE := smoothEuler_eq_smul_of_homogeneous (hP.position_mul_mul_position_homogeneous x)
    (hP.differentiableAt_position_mul_mul_position x)
  constructor
  · rw [sphericalDiracOmega, hP.smoothDirac_position_mul_mul_position hc x, hE, mul_smul_comm,
      ← mul_assoc, ← mul_assoc, hsq]
    simp only [neg_mul, one_mul, smul_neg]
    module
  · rw [sphericalDiracOmegaRight, hP.smoothRightDirac_position_mul_mul_position hc x, hE,
      smul_mul_assoc, mul_assoc, hsq]
    simp only [mul_neg, mul_one, smul_neg]
    module

/-- **`∂_ω²P_p = P_p∂_ω² = p(m + p − 1)P_p`** on the unit sphere [BDS04, p. 20]: `∂_ω` applied to
`∂_ωP_p = −pωP_p`, through its extension `−pxP_p`, and from the right likewise. -/
theorem sphericalDiracOmega_sq_vector {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    sphericalDiracOmega (fun y => -(p : ℝ) • (ιₘ y * ∑ k, P k y • b k)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • b k ∧
      sphericalDiracOmegaRight (fun y => -(p : ℝ) • ((∑ k, P k y • b k) * ιₘ y)) x =
        ((p : ℝ) * ((m : ℝ) + p - 1)) • ∑ k, P k x • b k := by
  obtain ⟨h1, h2⟩ := hP.sphericalDiracOmega_position_mul hx
  have hl : sphericalDiracOmega (fun y => -(p : ℝ) • (ιₘ y * ∑ k, P k y • b k)) x =
      -(p : ℝ) • sphericalDiracOmega (fun y => ιₘ y * ∑ k, P k y • b k) x := by
    have hd := hP.differentiableAt_position_mul x
    have h := smoothDirac_smul_add_smul_apply hd hd (-(p : ℝ)) 0
    simp only [zero_smul, add_zero] at h
    have hE : smoothEuler (fun y => -(p : ℝ) • (ιₘ y * ∑ k, P k y • b k)) x =
        -(p : ℝ) • smoothEuler (fun y => ιₘ y * ∑ k, P k y • b k) x := by
      rw [smoothEuler_eq_smul_of_homogeneous (lam := (p : ℝ) + 1) (fun t ht => by
          simp only [hP.position_mul_homogeneous x t ht]; exact smul_comm _ _ _) (by
          have hc : cliffordCoordinates (fun y => -(p : ℝ) • (ιₘ y * ∑ k, P k y • b k)) =
              -(p : ℝ) • cliffordCoordinates (fun y => ιₘ y * ∑ k, P k y • b k) := by
            funext y; simp [cliffordCoordinates]
          rw [hc]; exact hd.const_smul _),
        smoothEuler_eq_smul_of_homogeneous (hP.position_mul_homogeneous x) hd, smul_comm]
    rw [sphericalDiracOmega, sphericalDiracOmega, h, hE, mul_smul_comm, smul_sub]
  have hr : sphericalDiracOmegaRight (fun y => -(p : ℝ) • ((∑ k, P k y • b k) * ιₘ y)) x =
      -(p : ℝ) • sphericalDiracOmegaRight (fun y => (∑ k, P k y • b k) * ιₘ y) x := by
    have hd := hP.differentiableAt_mul_position x
    have hc : cliffordCoordinates (fun y => -(p : ℝ) • ((∑ k, P k y • b k) * ιₘ y)) =
        -(p : ℝ) • cliffordCoordinates (fun y => (∑ k, P k y • b k) * ιₘ y) := by
      funext y; simp [cliffordCoordinates]
    have hd' : DifferentiableAt ℝ
        (cliffordCoordinates (fun y => -(p : ℝ) • ((∑ k, P k y • b k) * ιₘ y))) x := by
      rw [hc]; exact hd.const_smul _
    have hR : smoothRightDirac (fun y => -(p : ℝ) • ((∑ k, P k y • b k) * ιₘ y)) x =
        -(p : ℝ) • smoothRightDirac (fun y => (∑ k, P k y • b k) * ιₘ y) x := by
      have := fun i => smoothPartial_smul_add_smul_apply i hd hd (-(p : ℝ)) 0
      simp only [zero_smul, add_zero] at this
      simp only [smoothRightDirac, this, Finset.smul_sum, smul_mul_assoc]
    have hE : smoothEuler (fun y => -(p : ℝ) • ((∑ k, P k y • b k) * ιₘ y)) x =
        -(p : ℝ) • smoothEuler (fun y => (∑ k, P k y • b k) * ιₘ y) x := by
      rw [smoothEuler_eq_smul_of_homogeneous (lam := (p : ℝ) + 1) (fun t ht => by
          simp only [hP.mul_position_homogeneous x t ht]; exact smul_comm _ _ _) hd',
        smoothEuler_eq_smul_of_homogeneous (hP.mul_position_homogeneous x) hd, smul_comm]
    rw [sphericalDiracOmegaRight, sphericalDiracOmegaRight, hR, hE, smul_mul_assoc, smul_sub]
  refine ⟨?_, ?_⟩
  · rw [hl, h1, smul_smul]; congr 1; ring
  · rw [hr, h2, smul_smul]; congr 1; ring

/-- **`Δ*P_p = −p(p + m − 2)P_p`** on the unit sphere [BDS04, p. 20], in coordinates, with `Δ*`
read through `Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²`: `Δ* = r²Δ − E² − (m − 2)E`. -/
theorem laplaceBeltrami_coord (hb : LinearIndependent ℝ b) (k : ι) {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    euclideanNorm x ^ 2 * hessianTrace (P k) x - eulerOp (eulerOp (P k)) x -
        ((m : ℝ) - 2) * eulerOp (P k) x = -((p : ℝ) * (p + m - 2)) * P k x := by
  rw [hx, one_pow, one_mul]
  have hE : eulerOp (P k) = fun y => (p : ℝ) * P k y := funext fun y => hP.euler k y
  have hEE : eulerOp (eulerOp (P k)) x = (p : ℝ) * (p * P k x) := by
    rw [hE]
    have hc : ContDiff ℝ ∞ (fun y => (p : ℝ) * P k y) := contDiff_const.mul (hP.contDiff k)
    simp only [eulerOp]
    have : ∀ j, coordDeriv j (fun y => (p : ℝ) * P k y) x = p * coordDeriv j (P k) x := fun j => by
      have := congrFun (coordDeriv_add_const_mul (f := fun _ => (0 : ℝ)) contDiff_const
        (hP.contDiff k) (p : ℝ) j) x
      simpa [coordDeriv] using this
    simp only [this]
    rw [← hP.euler k x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hP.hessianTrace_eq_zero hb, hEE, hE]
  simp only [Pi.zero_apply, zero_sub]
  ring

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ}

/-- **`xP_p + P_px = −2(p + 1)S_{p+1}`** [BDS04, p. 19] for `P_p = ∂S_{p+1}`, `S_{p+1}` homogeneous
of degree `p + 1`; on the sphere `ωP_p(ω) + P_p(ω)ω = −2(p + 1)S_{p+1}(ω)`. -/
theorem position_mul_add_mul_position {S : EuclideanPoint m → ℝ}
    (hS : ∀ k, P k = coordDeriv k S) (hSs : ContDiff ℝ ∞ S)
    (hSh : ∀ (t : ℝ) x, S (t • x) = t ^ (p + 1) * S x) (x : EuclideanPoint m) :
    ιₘ x * (∑ k, P k x • 𝐞 k) + (∑ k, P k x • 𝐞 k) * ιₘ x =
      (-2 * ((p : ℝ) + 1) * S x) • (1 : EuclideanCliffordAlgebra m) := by
  have heul : ∑ j, x j * coordDeriv j S x = ((p : ℝ) + 1) * S x := by
    have hfun : (fun t : ℝ => S (t • x)) = fun t => t ^ (p + 1) * S x :=
      funext fun t => hSh t x
    have h1 : HasDerivAt (fun t : ℝ => S (t • x)) (fderiv ℝ S x x) 1 := by
      have := ((hSs.differentiable (by simp)) ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
        ((hasDerivAt_id (1 : ℝ)).smul_const x)
      simp only [one_smul, id] at this
      exact this
    have h2 : HasDerivAt (fun t : ℝ => t ^ (p + 1) * S x) (((p + 1 : ℕ) : ℝ) * S x) 1 := by
      simpa using (hasDerivAt_pow (p + 1) (1 : ℝ)).mul_const (S x)
    rw [hfun] at h1
    rw [← fderiv_apply_eq_sum_coordDeriv, h1.unique h2]
    push_cast
    ring
  have hx : ιₘ x = ∑ j, x j • 𝐞 j := ι_eq_sum_smul_generator x
  rw [hx]
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm m) x (fun k => P k x)
  rw [ι_eq_sum_smul_generator, ι_eq_sum_smul_generator] at h
  change (∑ j, x j • 𝐞 j) * (∑ k, P k x • 𝐞 k) + (∑ k, P k x • 𝐞 k) * (∑ j, x j • 𝐞 j) = _ at h
  rw [h, Algebra.algebraMap_eq_smul_one]
  congr 1
  have hxP : ∑ j, x j * P j x = ((p : ℝ) + 1) * S x := by
    rw [← heul]; exact Finset.sum_congr rfl fun j _ => by rw [hS j]
  have hsum : ∑ k, (x k + P k x) ^ 2 = ∑ k, x k ^ 2 + 2 * ∑ k, x k * P k x + ∑ k, P k x ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [QuadraticMap.polar, euclideanQuadraticForm_eq_neg_sum, euclideanQuadraticForm_eq_neg_sum,
    euclideanQuadraticForm_eq_neg_sum]
  simp only [Pi.add_apply]
  rw [hsum, hxP]
  ring

end IsVectorMonogenicHomogeneous

/-! ## The printed `Δ(xP_px) = −2(m − 2)P_p` -/

/-- A constant vector `e₀`, a vector-valued homogeneous monogenic of degree `0`. -/
theorem isVectorMonogenicHomogeneous_const (m : ℕ) (k₀ : Fin m) :
    IsVectorMonogenicHomogeneous 0 (fun k (_ : EuclideanPoint m) => if k = k₀ then (1 : ℝ) else 0) := by
  have hz : ∀ i x, smoothPartial i
      (fun y : EuclideanPoint m => ∑ k, (if k = k₀ then (1 : ℝ) else 0) • 𝐞 k) x = 0 := by
    intro i x
    rw [smoothPartial_vector (fun k => differentiable_const _)]
    simp [coordDeriv]
  refine ⟨fun k => contDiff_const, fun k t x => by simp, ?_, ?_⟩
  · funext x; simp [smoothDirac]
  · funext x; simp [smoothRightDirac]

/-- **The printed `Δ(xP_p(x)x) = −2(m − 2)P_p(x)` [BDS04, p. 18] fails**: with `Δ = −∂²` it is
`2(m − 2)P_p` (`neg_smoothDirac_smoothDirac_position_mul_mul_position`); at `m = 3`, `P = e₀`
(`p = 0`) and `x = 0` the two sides are `2e₀` and `−2e₀`. -/
theorem exists_neg_smoothDirac_smoothDirac_ne_printed :
    -smoothDirac (smoothDirac (fun y : EuclideanPoint 3 => CliffordAlgebra.ι (euclideanQuadraticForm 3) y *
        (∑ k, (if k = (0 : Fin 3) then (1 : ℝ) else 0) • 𝐞 k) * CliffordAlgebra.ι (euclideanQuadraticForm 3) y)) 0 ≠
      (-2 * (((3 : ℕ) : ℝ) - 2)) • ∑ k, (if k = (0 : Fin 3) then (1 : ℝ) else 0) • 𝐞 k := by
  rw [(isVectorMonogenicHomogeneous_const 3 0).neg_smoothDirac_smoothDirac_position_mul_mul_position
    sum_euclideanCliffordGenerator_sandwich]
  intro h
  set v := ∑ k, (if k = (0 : Fin 3) then (1 : ℝ) else 0) • 𝐞 k with hv
  have h2 : (4 : ℝ) • v = 0 := by
    rw [show (4 : ℝ) = 2 * (((3 : ℕ) : ℝ) - 2) - -2 * (((3 : ℕ) : ℝ) - 2) by norm_num, sub_smul, h,
      sub_self]
  have h3 : v = 0 := (smul_eq_zero.1 h2).resolve_left (by norm_num)
  have hv0 : v = 𝐞 (0 : Fin 3) := by simp [hv]
  rw [hv0] at h3
  have := congrArg (fun a => a * a) h3
  simp only [euclideanCliffordGenerator_sq, mul_zero, neg_eq_zero] at this
  exact one_ne_zero this
