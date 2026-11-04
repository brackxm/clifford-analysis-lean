/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.SphericalConjugateHarmonic
public import CliffordAnalysis.FunctionTheory.RadialConjugate
public import CliffordAnalysis.Harmonic.StarLikeAlmansi

/-!
# The spherical conjugate harmonic of [BDeS04, Theorem 3]

On a radially normal domain `Ω` with constant `c > 0` (an open set avoiding `0` that contains,
with each `x = rω`, the radial segment from `cω` to `x`), let `u` be real, `C²` and harmonic in
`Ω`, and `C(ω)` real, `C^∞` on `ℝᵐ ∖ {0}` and homogeneous of degree `0`, with
`Δ* C = −c^{m−1} (∂_r u)(cω)`.  The potential `h(rω) = r^{2−m}(∫_c^r ρ^{m−3} u(ρω) dρ + C(ω))`
(`sphericalConjugatePotential`) is harmonic in `Ω`, `w = −Γ[h]` is a harmonic bivector field and
`f = u + w = (E − Γ + m − 2)[h]` is monogenic (`sphericalConjugatePotential_conjugateHarmonic`,
[BDeS04, Theorem 3]); and `E[u] = −Δ*[h]`, `Γ[u] = −(E + m − 2)[w]`, `E[u] = −(Γ − m + 2)[w]`
(`sphericalConjugatePotential_euler_angular`, [BDeS04, Corollary 4]).

## The argument

* *Regularity.*  `u` is `C^∞` (`contDiffOn_of_smoothLaplacian_algebraMap_eq_zero`: Poisson's
  formula for `m ≥ 2`, a vanishing second derivative for `m = 1`).  The substitution
  `ρ = (r − c)s + c` writes the primitive as `(r − c) K(x)` with
  `K(x) = ∫₀¹ ρ_s^{m−3} u(ρ_s ω) ds` (`integral_eq_mul_sphericalReducedPrimitive`), `C^∞` by
  smoothness under the integral (`contDiffOn_sphericalReducedPrimitive`); so
  `h = r^{2−m}((r − c) K + C)` is `C^∞` in `Ω` (`contDiffOn_sphericalConjugatePotential`).
* *`u = (E + m − 2) h`.*  Differentiating `h(tx) = (tr)^{2−m}(∫_c^{tr} ρ^{m−3} u(ρω) dρ + C(ω))`
  at `t = 1` gives `E h = (2 − m) h + u` (`fderiv_sphericalConjugatePotential_apply_self`).
* *`E u = −Δ* h`.*  [BDeS04, Lemma 1] and the commutation of `E` and `Γ` give
  `r² Δ = E(E + m − 2) + Δ*` (`euclideanNormSq_smul_smoothLaplacian_eq_add`) and `E Δ* = Δ* E`
  (`smoothEuler_smoothLaplaceBeltrami`).  So `ψ = E u + Δ* h` satisfies
  `E ψ = Δ*(u − (m − 2) h) + E² u = −(m − 2) ψ`, `Δ* u = −E(E + m − 2) u` for `u` harmonic, and
  `r^{m−2} ψ` is constant on each radial segment (`eq_zero_of_smoothEuler_eq_smul`).  On the
  sphere `|x| = c`, `Δ*` commutes with the radial factors `r^{2−m}(r − c)` and `r^{2−m}`
  (`CliffordSmoothOn.smoothLaplaceBeltrami_radial_mul`: `Γ` annihilates radial functions), the
  first vanishing there, so `Δ* h = c^{2−m} Δ* C = −c ∂_r u = −E u` and `ψ = 0`
  (`smoothEuler_add_smoothLaplaceBeltrami_sphericalConjugatePotential`).
* *Theorem 3.*  `r² Δ h = E u + Δ* h = 0`.  Then `f = (m − 2 + E − Γ) h`, so
  `−x D f = (E + Γ) f = r² Δ h = 0` by Lemma 1 and `D f = 0`, `x ≠ 0` being invertible; and
  `Δ w = −D² w = D² u = −Δ u = 0`.  For a real `g`, `−Γ g = x ∧ ∇g` is a bivector
  (`neg_smoothAngular_algebraMap_comp_mem`).
* *Corollary 4* is `ψ = 0` with `Γ(E + m − 2) = (E + m − 2)Γ` and `Δ* = (m − 2)Γ − Γ²`.

The identities of `FunctionTheory/SphericalConjugateHarmonic.lean`, proved for globally smooth
functions, are carried to the open set through a local smooth extension
(`CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq`) and the locality of `E`, `D`, `Γ` and `Δ*`
(`smoothAngular_congr_of_eventuallyEq`, `smoothLaplaceBeltrami_congr_of_eventuallyEq`).

The paper's statements: `Literature/BrackxDeSchepper2004ConjugateHarmonicSpherical.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory ClassicalAnalysis
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## The Euclidean norm away from the origin -/

/-- `|x| > 0` for `x ≠ 0`. -/
theorem euclideanNorm_pos {x : EuclideanPoint m} (hx : x ≠ 0) : 0 < euclideanNorm x :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (euclideanNormSq_nonneg x) (euclideanNormSq_ne_zero hx).symm)

/-- The derivative of `|x|` at `x ≠ 0`: `v ↦ ⟨x, v⟩ / |x|`. -/
theorem hasFDerivAt_euclideanNorm {x : EuclideanPoint m} (hx : x ≠ 0) :
    HasFDerivAt euclideanNorm ((1 / (2 * euclideanNorm x)) •
      ∑ i, (2 • x i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => ℝ) i) x :=
  (HasFDerivAt.fun_sum (A := fun i (y : EuclideanPoint m) => y i ^ 2) (u := Finset.univ)
    fun i _ => (hasFDerivAt_apply i x).pow 2).sqrt (euclideanNormSq_ne_zero hx)

/-- `|·|` is `C^∞` away from the origin. -/
theorem contDiffAt_euclideanNorm {x : EuclideanPoint m} (hx : x ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k euclideanNorm x :=
  contDiff_euclideanNormSq.contDiffAt.sqrt (euclideanNormSq_ne_zero hx)

/-- **The gradient of a radial function**: `∇(a(|x|)) = (a'(|x|)/|x|) x`. -/
theorem coordGradient_comp_euclideanNorm {a : ℝ → ℝ} {x : EuclideanPoint m} (hx : x ≠ 0)
    (ha : DifferentiableAt ℝ a (euclideanNorm x)) :
    coordGradient (fun y => a (euclideanNorm y)) x =
      (deriv a (euclideanNorm x) / euclideanNorm x) • x := by
  have hN := euclideanNorm_pos hx
  have h := ha.hasDerivAt.comp_hasFDerivAt x (hasFDerivAt_euclideanNorm hx)
  funext i
  rw [coordGradient, show (fun y => a (euclideanNorm y)) = a ∘ euclideanNorm from rfl, h.fderiv]
  simp [standardBasisVector, Pi.single_apply]
  field_simp

/-! ## Real functions read in `ℝ_{0,m}` -/

/-- `E (a ∘ g) = a(g'(x) x)` for `g` real, differentiable at `x`. -/
theorem smoothEuler_algebraMap_comp {g : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (hg : DifferentiableAt ℝ g x) :
    smoothEuler (fun y => 𝔞 (g y)) x = 𝔞 (fderiv ℝ g x x) := by
  set L := LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ Algebra.linearMap ℝ
    (EuclideanCliffordAlgebra m))
  have hc : cliffordCoordinates (fun y => 𝔞 (g y)) = L ∘ g := rfl
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => 𝔞 (g y)) x :=
    differentiableAt_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hg
  apply (𝔈).injective
  rw [cliffordCoordinates_smoothEuler_apply hd, hc,
    fderiv_comp x L.differentiableAt hg, L.fderiv]
  rfl

/-- `g'(x) x = ∑ᵢ xᵢ ∂ᵢ g(x)`. -/
theorem fderiv_apply_self_eq_sum (g : EuclideanPoint m → ℝ) (x : EuclideanPoint m) :
    fderiv ℝ g x x = ∑ i, x i * coordGradient g x i := by
  have hx : x = ∑ i, x i • standardBasisVector i := by
    funext k; simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  rw [show fderiv ℝ g x x = fderiv ℝ g x (∑ i, x i • standardBasisVector i) from
    congrArg _ hx]
  simp [map_sum, coordGradient]

/-- **`Γ` on a real function**: `Γ g = −x ∇g − ⟨x, ∇g⟩`, for `g` differentiable at `x`. -/
theorem smoothAngular_algebraMap_comp {g : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (hg : DifferentiableAt ℝ g x) :
    smoothAngular (fun y => 𝔞 (g y)) x =
      -(ιₘ x * ιₘ (coordGradient g x)) - 𝔞 (∑ i, x i * coordGradient g x i) := by
  rw [smoothAngular, smoothDirac_algebraMap_comp hg, smoothEuler_algebraMap_comp hg,
    fderiv_apply_self_eq_sum]

/-- **`Γ` maps real functions to bivectors** [BDeS04, Theorem 3 (ii)]: `−Γ g = x ∧ ∇g`. -/
theorem neg_smoothAngular_algebraMap_comp_mem {g : EuclideanPoint m → ℝ} {x : EuclideanPoint m}
    (hg : DifferentiableAt ℝ g x) :
    -smoothAngular (fun y => 𝔞 (g y)) x ∈ euclideanGrade m 2 := by
  set v := coordGradient g x
  have h1 : ιₘ v * ιₘ x = 𝔞 (-2 * ∑ i, x i * v i) - ιₘ x * ιₘ v := by
    rw [← polar_euclideanQuadraticForm_eq_sum, ← CliffordAlgebra.ι_mul_ι_add_swap]
    abel
  have h : -smoothAngular (fun y => 𝔞 (g y)) x = cliffordOuter (ιₘ x) (ιₘ v) := by
    have h2 : 𝔞 (-2 * ∑ i, x i * v i) = (-2 : ℝ) • 𝔞 (∑ i, x i * v i) := by
      rw [Algebra.smul_def, ← map_mul]
    rw [smoothAngular_algebraMap_comp hg, cliffordOuter_ι_ι, h1, h2]
    module
  have hx : ιₘ x ∈ euclideanGrade m 1 := by
    rw [← range_ι_eq_euclideanGrade_one]; exact LinearMap.mem_range_self _ x
  have hv : ιₘ v ∈ euclideanGrade m 1 := by
    rw [← range_ι_eq_euclideanGrade_one]; exact LinearMap.mem_range_self _ v
  rw [h]
  exact cliffordOuter_mem_euclideanGrade (p := 1) (q := 1) hx hv

/-- **`Γ` annihilates radial functions**: `Γ[a(|x|)] = 0` at `x ≠ 0`. -/
theorem smoothAngular_algebraMap_comp_euclideanNorm {a : ℝ → ℝ} {x : EuclideanPoint m}
    (hx : x ≠ 0) (ha : DifferentiableAt ℝ a (euclideanNorm x)) :
    smoothAngular (fun y => 𝔞 (a (euclideanNorm y))) x = 0 := by
  have hd : DifferentiableAt ℝ (fun y => a (euclideanNorm y)) x :=
    ha.comp x (hasFDerivAt_euclideanNorm hx).differentiableAt
  rw [smoothAngular_algebraMap_comp hd, coordGradient_comp_euclideanNorm hx ha, map_smul,
    mul_smul_comm, ι_mul_ι_self]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show ∑ i, x i * (deriv a (euclideanNorm x) / euclideanNorm x * x i) =
    deriv a (euclideanNorm x) / euclideanNorm x * euclideanNormSq x by
      simp only [euclideanNormSq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
    Algebra.algebraMap_eq_smul_one]
  module

/-- **The product rule for `Γ` with a real factor**: `Γ(φ F) = φ Γ F + Γ[φ] F`. -/
theorem smoothAngular_algebraMap_mul {φ : EuclideanPoint m → ℝ}
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hφ : DifferentiableAt ℝ φ x) (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothAngular (fun y => 𝔞 (φ y) * F y) x =
      𝔞 (φ x) * smoothAngular F x + smoothAngular (fun y => 𝔞 (φ y)) x * F x := by
  have hu : DifferentiableAt ℝ (cliffordCoordinates fun y => 𝔞 (φ y)) x :=
    differentiableAt_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hφ
  have hD : smoothDirac (fun y => 𝔞 (φ y) * F y) x =
      smoothDirac (fun y => 𝔞 (φ y)) x * F x + 𝔞 (φ x) * smoothDirac F x := by
    simp only [smoothDirac, smoothPartial_mul_apply _ hu hF, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, Algebra.left_comm]
  have hE : smoothEuler (fun y => 𝔞 (φ y) * F y) x =
      smoothEuler (fun y => 𝔞 (φ y)) x * F x + 𝔞 (φ x) * smoothEuler F x := by
    simp only [smoothEuler, smoothPartial_mul_apply _ hu hF, smul_add, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  simp only [smoothAngular, hD, hE, mul_add, mul_sub, sub_mul, neg_mul, mul_neg, ← mul_assoc,
    ← Algebra.commutes]
  abel

/-! ## The operators at a point: linearity and locality -/

section Operators

variable {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}

/-- The coordinates of `a f` are `a` times those of `f`. -/
theorem cliffordCoordinates_const_smul (a : ℝ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    cliffordCoordinates (fun y => a • f y) = a • cliffordCoordinates f := by
  funext y; simp [cliffordCoordinates_apply, map_smul]

/-- The coordinates of `f − g` are the difference of those of `f` and `g`. -/
theorem cliffordCoordinates_sub (f g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    cliffordCoordinates (fun y => f y - g y) = cliffordCoordinates f - cliffordCoordinates g := by
  funext y; simp [cliffordCoordinates_apply]

/-- The coordinates of `f + g` are differentiable where those of `f` and `g` are. -/
theorem differentiableAt_cliffordCoordinates_add
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => f y + g y) x := by
  rw [CliffordAnalysis.cliffordCoordinates_add]; exact hf.add hg

/-- The coordinates of `f − g` are differentiable where those of `f` and `g` are. -/
theorem differentiableAt_cliffordCoordinates_sub
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => f y - g y) x := by
  rw [CliffordAnalysis.cliffordCoordinates_sub]; exact hf.sub hg

/-- The coordinates of `a f` are differentiable where those of `f` are. -/
theorem differentiableAt_cliffordCoordinates_const_smul
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (a : ℝ) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => a • f y) x := by
  rw [CliffordAnalysis.cliffordCoordinates_const_smul]; exact hf.const_smul a

/-- `E` is homogeneous at points of differentiability. -/
theorem smoothEuler_const_smul_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (a : ℝ) : smoothEuler (fun y => a • f y) x = a • smoothEuler f x := by
  apply (𝔈).injective
  rw [cliffordCoordinates_smoothEuler_apply (differentiableAt_cliffordCoordinates_const_smul hf a),
    map_smul,
    cliffordCoordinates_smoothEuler_apply hf, cliffordCoordinates_const_smul,
    fderiv_const_smul hf]
  rfl

/-- `E` commutes with differences at points of differentiability. -/
theorem smoothEuler_sub_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothEuler (fun y => f y - g y) x = smoothEuler f x - smoothEuler g x := by
  have hng : DifferentiableAt ℝ (cliffordCoordinates fun y => -g y) x := by
    rw [cliffordCoordinates_neg]; exact hg.neg
  simp only [sub_eq_add_neg]
  rw [smoothEuler_add_apply hf hng, smoothEuler_neg_apply hg]

/-- `D` commutes with differences at points of differentiability. -/
theorem smoothDirac_sub_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothDirac (fun y => f y - g y) x = smoothDirac f x - smoothDirac g x := by
  have hng : DifferentiableAt ℝ (cliffordCoordinates fun y => -g y) x := by
    rw [cliffordCoordinates_neg]; exact hg.neg
  simp only [sub_eq_add_neg]
  rw [smoothDirac_add_apply hf hng, smoothDirac_neg_apply hg]

/-- `Γ` is additive at points of differentiability. -/
theorem smoothAngular_add_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothAngular (fun y => f y + g y) x = smoothAngular f x + smoothAngular g x := by
  simp only [smoothAngular, smoothDirac_add_apply hf hg, smoothEuler_add_apply hf hg, mul_add]
  abel

/-- `Γ` commutes with differences at points of differentiability. -/
theorem smoothAngular_sub_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) :
    smoothAngular (fun y => f y - g y) x = smoothAngular f x - smoothAngular g x := by
  simp only [smoothAngular, smoothDirac_sub_apply hf hg, smoothEuler_sub_apply hf hg, mul_sub]
  abel

/-- `Γ` is homogeneous at points of differentiability. -/
theorem smoothAngular_const_smul_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (a : ℝ) : smoothAngular (fun y => a • f y) x = a • smoothAngular f x := by
  simp only [smoothAngular, smoothDirac_const_smul_apply hf, smoothEuler_const_smul_apply hf,
    mul_smul_comm, smul_sub, smul_neg]

/-- `Γ` is odd at points of differentiability. -/
theorem smoothAngular_neg_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothAngular (fun y => -f y) x = -smoothAngular f x := by
  simp only [smoothAngular, smoothDirac_neg_apply hf, smoothEuler_neg_apply hf, mul_neg]
  abel

/-- `Γ` only sees the germ of its argument. -/
theorem smoothAngular_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    smoothAngular f x = smoothAngular g x := by
  simp only [smoothAngular, smoothDirac_congr_of_eventuallyEq h,
    smoothEuler_congr_of_eventuallyEq h]

/-- An operator that only sees germs maps germs at `x` to germs at `x`. -/
theorem eventuallyEq_of_germ
    {op : (EuclideanPoint m → EuclideanCliffordAlgebra m) → EuclideanPoint m →
      EuclideanCliffordAlgebra m}
    (hop : ∀ {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {y : EuclideanPoint m},
      f =ᶠ[𝓝 y] g → op f y = op g y) (h : f =ᶠ[𝓝 x] g) : op f =ᶠ[𝓝 x] op g :=
  h.eventually_nhds.mono fun _ hy => hop hy

/-- `Δ*` only sees the germ of its argument. -/
theorem smoothLaplaceBeltrami_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    smoothLaplaceBeltrami f x = smoothLaplaceBeltrami g x := by
  refine smoothAngular_congr_of_eventuallyEq ?_
  filter_upwards [h, eventuallyEq_of_germ smoothAngular_congr_of_eventuallyEq h] with y hy hΓ
  rw [hy, hΓ]

/-- A local operator preserving smoothness preserves smoothness on open sets. -/
theorem CliffordSmoothOn.of_germ
    {op : (EuclideanPoint m → EuclideanCliffordAlgebra m) → EuclideanPoint m →
      EuclideanCliffordAlgebra m}
    (hop : ∀ {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {y : EuclideanPoint m},
      f =ᶠ[𝓝 y] g → op f y = op g y)
    (hsm : ∀ {g : EuclideanPoint m → EuclideanCliffordAlgebra m}, CliffordSmooth g →
      CliffordSmooth (op g)) {Ω : Set (EuclideanPoint m)} (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) : CliffordSmoothOn (op f) Ω := by
  rw [cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ]
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have h := eventuallyEq_of_germ hop hfg
  exact ContDiffAt.congr_of_eventuallyEq (f := cliffordCoordinates (op g))
    ((hsm hg).cliffordSmoothAt x) (h.mono fun y hy => by simp [cliffordCoordinates_apply, hy])

end Operators

/-! ## The operator identities on smooth functions -/

section Identities

variable {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}

/-- `a f − g` is smooth when `f` and `g` are. -/
theorem CliffordSmooth.const_smul_sub (hf : CliffordSmooth f) (hg : CliffordSmooth g) (a : ℝ) :
    CliffordSmooth (fun y => a • f y - g y) := by
  rw [cliffordSmooth_iff, cliffordCoordinates_sub, cliffordCoordinates_const_smul]
  exact (hf.const_smul a).sub hg

/-- `Δ* = (m − 2) Γ − Γ²` on smooth functions. -/
theorem smoothLaplaceBeltrami_apply_of_cliffordSmooth (hf : CliffordSmooth f)
    (x : EuclideanPoint m) :
    smoothLaplaceBeltrami f x =
      ((m : ℝ) - 2) • smoothAngular f x - smoothAngular (smoothAngular f) x := by
  have hd := hf.differentiable_cliffordCoordinates x
  rw [smoothLaplaceBeltrami, smoothAngular_sub_apply
    (differentiableAt_cliffordCoordinates_const_smul hd _)
    (hf.smoothAngular.differentiable_cliffordCoordinates x), smoothAngular_const_smul_apply hd]

/-- **`r² Δ = E(E + m − 2) + Δ*`** on smooth functions, from [BDeS04, Lemma 1] and the
commutation of `E` and `Γ`. -/
theorem euclideanNormSq_smul_smoothLaplacian_eq_add (hf : CliffordSmooth f)
    (x : EuclideanPoint m) :
    euclideanNormSq x • smoothLaplacian f x =
      smoothEuler (fun y => ((m : ℝ) - 2) • f y + smoothEuler f y) x +
        smoothLaplaceBeltrami f x := by
  have hd := hf.differentiable_cliffordCoordinates x
  have hEd := hf.smoothEuler.differentiable_cliffordCoordinates x
  have hΓd := hf.smoothAngular.differentiable_cliffordCoordinates x
  have hsd := differentiableAt_cliffordCoordinates_const_smul hd ((m : ℝ) - 2)
  rw [euclideanNormSq_smul_smoothLaplacian hf x,
    smoothEuler_sub_apply (differentiableAt_cliffordCoordinates_add hsd hEd) hΓd,
    smoothAngular_sub_apply (differentiableAt_cliffordCoordinates_add hsd hEd) hΓd,
    smoothAngular_add_apply hsd hEd, smoothAngular_const_smul_apply hd,
    smoothLaplaceBeltrami_apply_of_cliffordSmooth hf, smoothEuler_smoothAngular hf x]
  abel

/-- **`E` and `Δ*` commute** on smooth functions. -/
theorem smoothEuler_smoothLaplaceBeltrami (hf : CliffordSmooth f) (x : EuclideanPoint m) :
    smoothEuler (smoothLaplaceBeltrami f) x = smoothLaplaceBeltrami (smoothEuler f) x := by
  have hΓ := hf.smoothAngular
  have h1 : smoothLaplaceBeltrami f = fun y =>
      ((m : ℝ) - 2) • smoothAngular f y - smoothAngular (smoothAngular f) y :=
    funext (smoothLaplaceBeltrami_apply_of_cliffordSmooth hf)
  have hEΓ : smoothEuler (smoothAngular f) = smoothAngular (smoothEuler f) :=
    funext (smoothEuler_smoothAngular hf)
  rw [h1, smoothEuler_sub_apply (differentiableAt_cliffordCoordinates_const_smul
      (hΓ.differentiable_cliffordCoordinates x) _)
      (hΓ.smoothAngular.differentiable_cliffordCoordinates x),
    smoothEuler_const_smul_apply (hΓ.differentiable_cliffordCoordinates x),
    smoothEuler_smoothAngular hΓ x, hEΓ,
    smoothLaplaceBeltrami_apply_of_cliffordSmooth hf.smoothEuler]

/-- `Γ(a + E) = a Γ + E Γ` on smooth functions. -/
theorem smoothAngular_const_smul_add_smoothEuler (hf : CliffordSmooth f) (a : ℝ)
    (x : EuclideanPoint m) :
    smoothAngular (fun y => a • f y + smoothEuler f y) x =
      a • smoothAngular f x + smoothEuler (smoothAngular f) x := by
  have hd := hf.differentiable_cliffordCoordinates x
  rw [smoothAngular_add_apply (differentiableAt_cliffordCoordinates_const_smul hd a)
    (hf.smoothEuler.differentiable_cliffordCoordinates x), smoothAngular_const_smul_apply hd,
    smoothEuler_smoothAngular hf x]

/-- `Δ*` is linear on smooth functions. -/
theorem smoothLaplaceBeltrami_add_const_smul (hf : CliffordSmooth f) (hg : CliffordSmooth g)
    (a : ℝ) (x : EuclideanPoint m) :
    smoothLaplaceBeltrami (fun y => f y + a • g y) x =
      smoothLaplaceBeltrami f x + a • smoothLaplaceBeltrami g x := by
  have hfg : CliffordSmooth (fun y => f y + a • g y) := by
    rw [cliffordSmooth_iff, show cliffordCoordinates (fun y => f y + a • g y) =
      cliffordCoordinates f + a • cliffordCoordinates g by
        funext y; simp [cliffordCoordinates_apply]]
    exact ContDiff.add hf (hg.const_smul a)
  have hΓ : smoothAngular (fun y => f y + a • g y) =
      fun y => smoothAngular f y + a • smoothAngular g y := by
    funext y
    rw [smoothAngular_add_apply (hf.differentiable_cliffordCoordinates y)
      (differentiableAt_cliffordCoordinates_const_smul (hg.differentiable_cliffordCoordinates y)
        a), smoothAngular_const_smul_apply (hg.differentiable_cliffordCoordinates y)]
  rw [smoothLaplaceBeltrami_apply_of_cliffordSmooth hfg,
    smoothLaplaceBeltrami_apply_of_cliffordSmooth hf,
    smoothLaplaceBeltrami_apply_of_cliffordSmooth hg, hΓ,
    smoothAngular_add_apply (hf.smoothAngular.differentiable_cliffordCoordinates x)
      (differentiableAt_cliffordCoordinates_const_smul
        (hg.smoothAngular.differentiable_cliffordCoordinates x) a),
    smoothAngular_const_smul_apply (hg.smoothAngular.differentiable_cliffordCoordinates x)]
  module

/-- `Δ*` preserves smoothness. -/
theorem CliffordSmooth.smoothLaplaceBeltrami (hf : CliffordSmooth f) :
    CliffordSmooth (smoothLaplaceBeltrami f) :=
  (hf.const_smul_sub hf.smoothAngular _).smoothAngular

end Identities

/-! ## The identities on an open set -/

section Local

variable {F G : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
  {x : EuclideanPoint m}

/-- `Γ` preserves smoothness on open sets. -/
theorem cliffordSmoothOn_smoothAngular (hF : CliffordSmoothOn F Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (smoothAngular F) Ω :=
  CliffordSmoothOn.of_germ smoothAngular_congr_of_eventuallyEq
    (fun hg => CliffordSmooth.smoothAngular hg) hF hΩ

/-- **[BDeS04, Lemma 1] on an open set**: `r² Δ = (E + Γ)(m − 2 + E − Γ)`. -/
theorem CliffordSmoothOn.euclideanNormSq_smul_smoothLaplacian (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    euclideanNormSq x • smoothLaplacian F x =
      smoothEuler (fun y => ((m : ℝ) - 2) • F y + smoothEuler F y - smoothAngular F y) x +
        smoothAngular (fun y => ((m : ℝ) - 2) • F y + smoothEuler F y - smoothAngular F y) x := by
  obtain ⟨g, hg, hFg⟩ := hF.exists_cliffordSmooth_eventuallyEq hΩ hx
  have h : (fun y => ((m : ℝ) - 2) • F y + smoothEuler F y - smoothAngular F y) =ᶠ[𝓝 x]
      fun y => ((m : ℝ) - 2) • g y + smoothEuler g y - smoothAngular g y := by
    filter_upwards [hFg, eventuallyEq_of_germ smoothEuler_congr_of_eventuallyEq hFg,
      eventuallyEq_of_germ smoothAngular_congr_of_eventuallyEq hFg] with y h1 h2 h3
    rw [h1, h2, h3]
  rw [smoothLaplacian_congr_of_eventuallyEq hFg, smoothEuler_congr_of_eventuallyEq h,
    smoothAngular_congr_of_eventuallyEq h]
  exact CliffordAnalysis.euclideanNormSq_smul_smoothLaplacian hg x

/-- **`r² Δ = E(E + m − 2) + Δ*` on an open set.** -/
theorem CliffordSmoothOn.euclideanNormSq_smul_smoothLaplacian_eq_add (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    euclideanNormSq x • smoothLaplacian F x =
      smoothEuler (fun y => ((m : ℝ) - 2) • F y + smoothEuler F y) x +
        smoothLaplaceBeltrami F x := by
  obtain ⟨g, hg, hFg⟩ := hF.exists_cliffordSmooth_eventuallyEq hΩ hx
  have h : (fun y => ((m : ℝ) - 2) • F y + smoothEuler F y) =ᶠ[𝓝 x]
      fun y => ((m : ℝ) - 2) • g y + smoothEuler g y := by
    filter_upwards [hFg, eventuallyEq_of_germ smoothEuler_congr_of_eventuallyEq hFg] with y h1 h2
    rw [h1, h2]
  rw [smoothLaplacian_congr_of_eventuallyEq hFg, smoothEuler_congr_of_eventuallyEq h,
    smoothLaplaceBeltrami_congr_of_eventuallyEq hFg]
  exact CliffordAnalysis.euclideanNormSq_smul_smoothLaplacian_eq_add hg x

/-- **`E` and `Δ*` commute on an open set.** -/
theorem CliffordSmoothOn.smoothEuler_smoothLaplaceBeltrami (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    smoothEuler (smoothLaplaceBeltrami F) x = smoothLaplaceBeltrami (smoothEuler F) x := by
  obtain ⟨g, hg, hFg⟩ := hF.exists_cliffordSmooth_eventuallyEq hΩ hx
  rw [smoothEuler_congr_of_eventuallyEq
      (eventuallyEq_of_germ smoothLaplaceBeltrami_congr_of_eventuallyEq hFg),
    smoothLaplaceBeltrami_congr_of_eventuallyEq
      (eventuallyEq_of_germ smoothEuler_congr_of_eventuallyEq hFg)]
  exact CliffordAnalysis.smoothEuler_smoothLaplaceBeltrami hg x

/-- `Γ(a + E) = a Γ + E Γ` on an open set. -/
theorem CliffordSmoothOn.smoothAngular_const_smul_add_smoothEuler (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (a : ℝ) :
    smoothAngular (fun y => a • F y + smoothEuler F y) x =
      a • smoothAngular F x + smoothEuler (smoothAngular F) x := by
  obtain ⟨g, hg, hFg⟩ := hF.exists_cliffordSmooth_eventuallyEq hΩ hx
  have h : (fun y => a • F y + smoothEuler F y) =ᶠ[𝓝 x] fun y => a • g y + smoothEuler g y := by
    filter_upwards [hFg, eventuallyEq_of_germ smoothEuler_congr_of_eventuallyEq hFg] with y h1 h2
    rw [h1, h2]
  rw [smoothAngular_congr_of_eventuallyEq h, smoothAngular_congr_of_eventuallyEq hFg,
    smoothEuler_congr_of_eventuallyEq
      (eventuallyEq_of_germ smoothAngular_congr_of_eventuallyEq hFg)]
  exact CliffordAnalysis.smoothAngular_const_smul_add_smoothEuler hg a x

/-- `Δ* = (m − 2) Γ − Γ²` on an open set. -/
theorem CliffordSmoothOn.smoothLaplaceBeltrami_apply (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    smoothLaplaceBeltrami F x =
      ((m : ℝ) - 2) • smoothAngular F x - smoothAngular (smoothAngular F) x := by
  obtain ⟨g, hg, hFg⟩ := hF.exists_cliffordSmooth_eventuallyEq hΩ hx
  rw [smoothLaplaceBeltrami_congr_of_eventuallyEq hFg, smoothAngular_congr_of_eventuallyEq hFg,
    smoothAngular_congr_of_eventuallyEq
      (eventuallyEq_of_germ smoothAngular_congr_of_eventuallyEq hFg)]
  exact smoothLaplaceBeltrami_apply_of_cliffordSmooth hg x

/-- `Δ*` is linear on an open set. -/
theorem CliffordSmoothOn.smoothLaplaceBeltrami_add_const_smul (hF : CliffordSmoothOn F Ω)
    (hG : CliffordSmoothOn G Ω) (hΩ : IsOpen Ω) (hx : x ∈ Ω) (a : ℝ) :
    smoothLaplaceBeltrami (fun y => F y + a • G y) x =
      smoothLaplaceBeltrami F x + a • smoothLaplaceBeltrami G x := by
  obtain ⟨f, hf, hFf⟩ := hF.exists_cliffordSmooth_eventuallyEq hΩ hx
  obtain ⟨g, hg, hGg⟩ := hG.exists_cliffordSmooth_eventuallyEq hΩ hx
  have h : (fun y => F y + a • G y) =ᶠ[𝓝 x] fun y => f y + a • g y := by
    filter_upwards [hFf, hGg] with y h1 h2
    rw [h1, h2]
  rw [smoothLaplaceBeltrami_congr_of_eventuallyEq h,
    smoothLaplaceBeltrami_congr_of_eventuallyEq hFf,
    smoothLaplaceBeltrami_congr_of_eventuallyEq hGg]
  exact CliffordAnalysis.smoothLaplaceBeltrami_add_const_smul hf hg a x

/-- `Δ*` preserves smoothness on open sets. -/
theorem cliffordSmoothOn_smoothLaplaceBeltrami (hF : CliffordSmoothOn F Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (smoothLaplaceBeltrami F) Ω :=
  CliffordSmoothOn.of_germ smoothLaplaceBeltrami_congr_of_eventuallyEq
    (fun hg => CliffordSmooth.smoothLaplaceBeltrami hg) hF hΩ

/-- **`Δ*` commutes with radial factors**: `Δ*[a(|x|) F] = a(|x|) Δ* F` at `x ≠ 0`, `Γ`
annihilating radial functions (`smoothAngular_algebraMap_comp_euclideanNorm`). -/
theorem CliffordSmoothOn.smoothLaplaceBeltrami_radial_mul (hF : CliffordSmoothOn F Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) (hx0 : x ≠ 0) {a : ℝ → ℝ}
    (ha : ∀ᶠ s in 𝓝 (euclideanNorm x), DifferentiableAt ℝ a s) :
    smoothLaplaceBeltrami (fun y => 𝔞 (a (euclideanNorm y)) * F y) x =
      𝔞 (a (euclideanNorm x)) * smoothLaplaceBeltrami F x := by
  have hΓF := cliffordSmoothOn_smoothAngular hF hΩ
  have hN : ContinuousAt (euclideanNorm (n := m)) x :=
    (contDiffAt_euclideanNorm (k := 0) hx0).continuousAt
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ y ≠ 0 ∧ DifferentiableAt ℝ a (euclideanNorm y) :=
    (hΩ.eventually_mem hx).and ((isOpen_ne.eventually_mem hx0).and (hN.eventually ha))
  have hrad : ∀ y, y ∈ Ω ∧ y ≠ 0 ∧ DifferentiableAt ℝ a (euclideanNorm y) →
      ∀ {G : EuclideanPoint m → EuclideanCliffordAlgebra m},
      DifferentiableAt ℝ (cliffordCoordinates G) y →
      smoothAngular (fun z => 𝔞 (a (euclideanNorm z)) * G z) y =
        𝔞 (a (euclideanNorm y)) * smoothAngular G y := by
    rintro y ⟨-, hy0, hay⟩ G hG
    rw [smoothAngular_algebraMap_mul (φ := fun z => a (euclideanNorm z))
      (hay.comp y (hasFDerivAt_euclideanNorm hy0).differentiableAt) hG,
      smoothAngular_algebraMap_comp_euclideanNorm hy0 hay, zero_mul, add_zero]
  have h : (fun y => ((m : ℝ) - 2) • (𝔞 (a (euclideanNorm y)) * F y) -
      smoothAngular (fun z => 𝔞 (a (euclideanNorm z)) * F z) y) =ᶠ[𝓝 x]
      fun y => 𝔞 (a (euclideanNorm y)) * (((m : ℝ) - 2) • F y - smoothAngular F y) := by
    filter_upwards [hnear] with y hy
    rw [hrad y hy (hF.differentiableAt hΩ hy.1), mul_sub, mul_smul_comm]
  rw [smoothLaplaceBeltrami, smoothAngular_congr_of_eventuallyEq h,
    hrad x ⟨hx, hx0, ha.self_of_nhds⟩ (differentiableAt_cliffordCoordinates_sub
      (differentiableAt_cliffordCoordinates_const_smul (hF.differentiableAt hΩ hx) _)
      (hΓF.differentiableAt hΩ hx))]
  rfl

/-- **A solution of `E ψ = λ ψ` vanishing at one point of a radial segment vanishes at its end**:
`t ↦ t^{−λ} ψ(tω)` has derivative zero along the segment. -/
theorem eq_zero_of_smoothEuler_eq_smul {ψ : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hψ : CliffordSmoothOn ψ Ω) (hΩ : IsOpen Ω) {lam : ℝ}
    (hE : ∀ y ∈ Ω, smoothEuler ψ y = lam • ψ y) (hx0 : x ≠ 0) {c : ℝ} (hc : 0 < c)
    (hseg : ∀ t ∈ uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    (h0 : ψ ((c / euclideanNorm x) • x) = 0) : ψ x = 0 := by
  set r := euclideanNorm x
  have hr : 0 < r := euclideanNorm_pos hx0
  set q : ℝ → EuclideanCliffordCoordinates m :=
    fun t => t ^ (-lam) • cliffordCoordinates ψ ((t / r) • x) with hq
  have hderiv : ∀ t ∈ uIcc c r, HasDerivAt q 0 t := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le (lt_inf_iff.2 ⟨hc, hr⟩) ht.1
    set p := (t / r) • x with hp_def
    have hp : p ∈ Ω := hseg t ht
    have hd := hψ.differentiableAt hΩ hp
    have h1 : HasDerivAt (fun t : ℝ => (t / r) • x) (r⁻¹ • x) t := by
      simpa [div_eq_mul_inv, mul_comm] using ((hasDerivAt_id t).div_const r).smul_const x
    have h2 := hd.hasFDerivAt.comp_hasDerivAt t h1
    have h4 := (Real.hasDerivAt_rpow_const (x := t) (p := -lam) (Or.inl ht0.ne')).smul h2
    refine h4.congr_deriv ?_
    have hE' : fderiv ℝ (cliffordCoordinates ψ) p p = lam • cliffordCoordinates ψ p := by
      rw [← cliffordCoordinates_smoothEuler_apply hd, hE p hp, map_smul]
      rfl
    have hpx : r⁻¹ • x = t⁻¹ • p := by
      rw [hp_def, smul_smul]
      congr 1
      field_simp
    rw [hpx, map_smul, hE', Real.rpow_sub_one ht0.ne']
    simp only [smul_smul, Function.comp_apply, ← hp_def]
    rw [← add_smul]
    exact smul_eq_zero_of_left (by field_simp; ring) _
  have hconst := (convex_uIcc c r).norm_image_sub_le_of_norm_hasDerivWithin_le (f := q)
    (f' := fun _ => 0) (C := 0) (fun t ht => (hderiv t ht).hasDerivWithinAt) (fun _ _ => by simp)
    left_mem_uIcc right_mem_uIcc
  have hqr : q r = q c := by
    rw [← sub_eq_zero, ← norm_le_zero_iff]
    simpa using hconst
  have hqc : q c = 0 := by simp [hq, h0]
  have hqx : r ^ (-lam) • cliffordCoordinates ψ x = 0 := by
    have := hqr.trans hqc
    simpa [hq, div_self hr.ne'] using this
  rcases smul_eq_zero.1 hqx with h | h
  · exact absurd h (Real.rpow_pos_of_pos hr _).ne'
  · exact (𝔈).injective (by simpa using h)

end Local

/-! ## Harmonic functions are smooth, in every dimension -/

/-- The scalar coordinate of `a(t)` is `t`. -/
theorem euclideanCliffordCoordinateEquiv_algebraMap_empty (t : ℝ) : 𝔈 (𝔞 t) ∅ = t := by
  rw [Algebra.algebraMap_eq_smul_one, ← euclideanCliffordBasis_empty, map_smul]
  simp only [euclideanCliffordCoordinateEquiv, LinearEquiv.trans_apply, Module.Basis.repr_self]
  simp

/-- **Harmonic functions on the line are smooth**: in dimension `1` a harmonic function has
vanishing second derivative. -/
theorem contDiffOn_of_harmonicOnNhd_one {g : EuclideanSpace ℝ (Fin 1) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin 1))} (hs : IsOpen s)
    (hg : InnerProductSpace.HarmonicOnNhd g s) : ContDiffOn ℝ ∞ g s := by
  have h2 : ContDiffOn ℝ 2 g s := fun y hy => (hg y hy).1.contDiffWithinAt
  set b := EuclideanSpace.basisFun (Fin 1) ℝ
  have hb : ∀ v : EuclideanSpace ℝ (Fin 1), v = v 0 • b 0 := fun v => by
    ext i; fin_cases i; simp [b]
  have hzero : ∀ y ∈ s, fderiv ℝ (fderiv ℝ g) y = 0 := by
    intro y hy
    have hΔ : Laplacian.laplacian g y = 0 := (hg y hy).2.eq_of_nhds
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis g b] at hΔ
    simp only [Fin.sum_univ_one] at hΔ
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    have hvw : ![v, w] = fun j => (![v 0, w 0] j) • (fun _ : Fin 2 => b 0) j := by
      funext j; fin_cases j
      · exact hb v
      · exact hb w
    have hbb : (fun _ : Fin 2 => b 0) = ![b 0, b 0] := by
      funext j; fin_cases j <;> rfl
    have h := iteratedFDeriv_two_apply (𝕜 := ℝ) g y ![v, w]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [zero_apply, zero_apply, ← h, hvw, ContinuousMultilinearMap.map_smul_univ, hbb, hΔ,
      smul_zero]
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hs]
  refine ⟨h2.differentiableOn (by norm_num), ?_⟩
  rw [contDiffOn_infty_iff_fderiv_of_isOpen hs]
  refine ⟨(h2.fderiv_of_isOpen hs (m := 1) (by norm_num)).differentiableOn (by norm_num), ?_⟩
  exact contDiffOn_const.congr fun y hy => hzero y hy

/-- **A real `C²` function with vanishing Laplacian on an open set is `C^∞` there**, in every
dimension: Poisson's formula for `m ≥ 2` (`contDiffOn_of_harmonicOnNhd`), the vanishing second
derivative for `m = 1`. -/
theorem contDiffOn_of_smoothLaplacian_algebraMap_eq_zero {u : EuclideanPoint m → ℝ}
    {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hΔ : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0) : ContDiffOn ℝ ∞ u Ω := by
  set e := euclideanSpaceEquiv m
  have hU : CliffordContDiffOn 2 (fun y => 𝔞 (u y)) Ω :=
    (LinearMap.toContinuousLinearMap
      ((𝔈).toLinearMap ∘ₗ Algebra.linearMap ℝ _)).contDiff.comp_contDiffOn hu
  have hH : InnerProductSpace.HarmonicOnNhd (u ∘ e) (e ⁻¹' Ω) := by
    intro y hy
    have h := (harmonicAt_of_smoothLaplacian_eqOn_zero hU hΩ (fun x hx => hΔ x hx) hy).comp_CLM
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin m) => ℝ) ∅)
    convert h using 1
    funext z
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, e,
      euclideanCliffordCoordinateEquiv_algebraMap_empty]
  have hs : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have hsm : ContDiffOn ℝ ∞ (u ∘ e) (e ⁻¹' Ω) := by
    rcases Nat.lt_or_ge m 2 with hm | hm
    · interval_cases m
      · exact contDiffOn_const.congr fun y _ => congrArg (u ∘ e) (Subsingleton.elim y 0)
      · exact contDiffOn_of_harmonicOnNhd_one hs hH
    · exact contDiffOn_of_harmonicOnNhd hm hH
  have := hsm.comp e.symm.contDiff.contDiffOn (fun x hx => by simpa using hx)
  exact this.congr fun x _ => by simp

/-! ## The potential -/

/-- Integer powers of a `C^k` function are `C^k` where it does not vanish. -/
theorem contDiffAt_zpow_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} {k : WithTop ℕ∞} (hf : ContDiffAt ℝ k f x) (hx : f x ≠ 0) (j : ℤ) :
    ContDiffAt ℝ k (fun y => f y ^ j) x := by
  simpa only [Real.rpow_intCast] using hf.rpow_const_of_ne (p := (j : ℝ)) hx

/-- The radius `c + s(r − c)` of the segment from `c` to `r`, `s ∈ [0, 1]`, lies between them. -/
theorem sub_mul_add_mem_uIcc {c r s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (r - c) * s + c ∈ uIcc c r := by
  rw [mem_uIcc]
  rcases le_total c r with h | h
  · left; constructor <;> nlinarith [hs.1, hs.2]
  · right; constructor <;> nlinarith [hs.1, hs.2]

/-- **The reduced primitive** `K(x) = ∫₀¹ ρ_s^{m−3} u(ρ_s ω) ds`, `ρ_s = (|x| − c) s + c`: the
primitive `∫_c^{|x|} ρ^{m−3} u(ρω) dρ` is `(|x| − c) K(x)`. -/
def sphericalReducedPrimitive (u : EuclideanPoint m → ℝ) (c : ℝ) (x : EuclideanPoint m) : ℝ :=
  ∫ s in (0 : ℝ)..1, ((euclideanNorm x - c) * s + c) ^ ((m : ℤ) - 3) *
    u ((((euclideanNorm x - c) * s + c) / euclideanNorm x) • x)

/-- `∫_c^{|x|} ρ^{m−3} u(ρω) dρ = (|x| − c) K(x)`, by the substitution `ρ = (|x| − c) s + c`. -/
theorem integral_eq_mul_sphericalReducedPrimitive (u : EuclideanPoint m → ℝ) (c : ℝ)
    (x : EuclideanPoint m) :
    ∫ ρ in c..euclideanNorm x, ρ ^ ((m : ℤ) - 3) * u ((ρ / euclideanNorm x) • x) =
      (euclideanNorm x - c) * sphericalReducedPrimitive u c x := by
  have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
    (fun ρ => ρ ^ ((m : ℤ) - 3) * u ((ρ / euclideanNorm x) • x)) (euclideanNorm x - c) c
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at h
  rw [← h, sphericalReducedPrimitive]

/-- The potential through the reduced primitive: `h = r^{2−m}((r − c) K + C)`. -/
theorem sphericalConjugatePotential_eq (u C : EuclideanPoint m → ℝ) (c : ℝ) (x : EuclideanPoint m) :
    sphericalConjugatePotential u C c x = euclideanNorm x ^ (2 - (m : ℤ)) *
      ((euclideanNorm x - c) * sphericalReducedPrimitive u c x + C x) := by
  rw [sphericalConjugatePotential, integral_eq_mul_sphericalReducedPrimitive]

variable {Ω : Set (EuclideanPoint m)} {c : ℝ} {u : EuclideanPoint m → ℝ}

/-- **The reduced primitive is `C^∞`** on a radially normal domain, `u` being `C^∞` there:
smoothness under the integral (`contDiffOn_integral_of_contDiffOn`). -/
theorem contDiffOn_sphericalReducedPrimitive (hΩ : IsOpen Ω) (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) : ContDiffOn ℝ ∞ (sphericalReducedPrimitive u c) Ω := by
  have hN : Continuous (euclideanNorm (n := m)) :=
    Real.continuous_sqrt.comp (contDiff_euclideanNormSq (k := 0)).continuous
  set ρ : EuclideanPoint m × ℝ → ℝ := fun q => (euclideanNorm q.1 - c) * q.2 + c with hρ
  set P : EuclideanPoint m × ℝ → EuclideanPoint m :=
    fun q => (ρ q / euclideanNorm q.1) • q.1 with hP
  have hρc : Continuous ρ := by fun_prop
  set W₀ : Set (EuclideanPoint m × ℝ) := {q | q.1 ≠ 0} ∩ {q | 0 < ρ q} with hW₀
  have hW₀o : IsOpen W₀ :=
    (isOpen_ne_fun continuous_fst continuous_const).inter (isOpen_lt continuous_const hρc)
  have hPc : ContinuousOn P W₀ := by
    refine ContinuousOn.smul (ContinuousOn.div hρc.continuousOn (hN.comp_continuousOn
      continuous_fst.continuousOn) fun q hq => (euclideanNorm_pos hq.1).ne') ?_
    exact continuous_fst.continuousOn
  set W := W₀ ∩ P ⁻¹' Ω
  have hWo : IsOpen W := hPc.isOpen_inter_preimage hW₀o hΩ
  have hK : ContDiffOn ℝ ∞ (fun q => ρ q ^ ((m : ℤ) - 3) * u (P q)) W := by
    intro q hq
    have hN1 : ContDiffAt ℝ ∞ (fun q : EuclideanPoint m × ℝ => euclideanNorm q.1) q :=
      (contDiffAt_euclideanNorm hq.1.1).comp q contDiffAt_fst
    have hρd : ContDiffAt ℝ ∞ ρ q := (hN1.sub contDiffAt_const).mul contDiffAt_snd |>.add
      contDiffAt_const
    have hPd : ContDiffAt ℝ ∞ P q :=
      (hρd.div hN1 (euclideanNorm_pos hq.1.1).ne').smul contDiffAt_fst
    refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_zpow_comp hρd hq.1.2.ne' _).mul
      ((hu.contDiffAt (hΩ.mem_nhds hq.2)).comp q hPd)
  have hmem : ∀ y ∈ Ω, ∀ a : unitInterval, (y, (a : ℝ)) ∈ W := by
    intro y hy a
    obtain ⟨hy0, hseg⟩ := hrad y hy
    have hmem := sub_mul_add_mem_uIcc (r := euclideanNorm y) (c := c) a.2
    have hpos : 0 < (euclideanNorm y - c) * a + c := by
      rcases mem_uIcc.1 hmem with h | h
      · linarith [h.1]
      · linarith [h.1, euclideanNorm_pos hy0]
    exact ⟨⟨hy0, hpos⟩, hseg _ hmem⟩
  have h := contDiffOn_integral_of_contDiffOn (μ := (volume : Measure unitInterval)) hWo hK
    (j := Subtype.val) continuous_subtype_val (c := fun _ => (1 : ℝ)) continuous_const hΩ hmem
  refine h.congr fun y _ => ?_
  rw [sphericalReducedPrimitive, intervalIntegral_zero_one_eq_integral_unitInterval]
  simp [ρ, P]

/-- **The potential is `C^∞`** on a radially normal domain. -/
theorem contDiffOn_sphericalConjugatePotential (hΩ : IsOpen Ω) (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) {C : EuclideanPoint m → ℝ}
    (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0}) : ContDiffOn ℝ ∞ (sphericalConjugatePotential u C c) Ω := by
  have hK := contDiffOn_sphericalReducedPrimitive hΩ hc hrad hu
  intro x hx
  have hx0 := (hrad x hx).1
  have hN : ContDiffAt ℝ ∞ euclideanNorm x := contDiffAt_euclideanNorm hx0
  refine ContDiffAt.contDiffWithinAt ?_
  have h : ContDiffAt ℝ ∞ (fun y => euclideanNorm y ^ (2 - (m : ℤ)) *
      ((euclideanNorm y - c) * sphericalReducedPrimitive u c y + C y)) x :=
    (contDiffAt_zpow_comp hN (euclideanNorm_pos hx0).ne' _).mul (((hN.sub contDiffAt_const).mul
      (hK.contDiffAt (hΩ.mem_nhds hx))).add (hC.contDiffAt (isOpen_ne.mem_nhds hx0)))
  exact h.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y => sphericalConjugatePotential_eq u C c y)

/-- **The Euler identity of the potential** [BDeS04, proof of Theorem 3]: `E h = (2 − m) h + u`,
i.e. `u = (E + m − 2) h`, by differentiating `h(tx) = (t r)^{2−m}(∫_c^{tr} ρ^{m−3} u(ρω) dρ + C(ω))`
at `t = 1`. -/
theorem fderiv_sphericalConjugatePotential_apply_self (hΩ : IsOpen Ω) (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    (hu : ContinuousOn u Ω) {C : EuclideanPoint m → ℝ}
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x) {x : EuclideanPoint m} (hx : x ∈ Ω)
    (hd : DifferentiableAt ℝ (sphericalConjugatePotential u C c) x) :
    fderiv ℝ (sphericalConjugatePotential u C c) x x =
      (2 - (m : ℝ)) * sphericalConjugatePotential u C c x + u x := by
  obtain ⟨hx0, hseg⟩ := hrad x hx
  set r := euclideanNorm x with hr_def
  have hr : 0 < r := euclideanNorm_pos hx0
  set f : ℝ → ℝ := fun ρ => ρ ^ ((m : ℤ) - 3) * u ((ρ / r) • x) with hf_def
  set V : Set ℝ := {ρ | 0 < ρ} ∩ (fun ρ => (ρ / r) • x) ⁻¹' Ω
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const continuous_id).inter (hΩ.preimage (by fun_prop))
  have hfV : ContinuousOn f V := fun ρ hρ =>
    ((continuousAt_zpow₀ ρ _ (Or.inl hρ.1.ne')).mul (ContinuousAt.comp (g := u)
      (f := fun ρ : ℝ => (ρ / r) • x) (hu.continuousAt (hΩ.mem_nhds hρ.2))
      (by fun_prop : Continuous fun ρ : ℝ => (ρ / r) • x).continuousAt)).continuousWithinAt
  have hsub : uIcc c r ⊆ V := fun ρ hρ =>
    ⟨lt_of_lt_of_le (lt_inf_iff.2 ⟨hc, hr⟩) hρ.1, hseg ρ hρ⟩
  have hrV : r ∈ V := hsub right_mem_uIcc
  have hF : HasDerivAt (fun s => ∫ ρ in c..s, f ρ) (f r) (1 * r) := by
    rw [one_mul]
    exact intervalIntegral.integral_hasDerivAt_right (hfV.mono hsub).intervalIntegrable
      (hfV.stronglyMeasurableAtFilter hVo r hrV) (hfV.continuousAt (hVo.mem_nhds hrV))
  have h1 : HasDerivAt (fun t : ℝ => t * r) r 1 := by simpa using hasDerivAt_mul_const (x := 1) r
  have hF1 := hF.comp 1 h1
  have hP1 := (hasDerivAt_zpow (2 - (m : ℤ)) (1 * r) (Or.inl (by positivity))).comp 1 h1
  have hG := hP1.mul (hF1.add_const (C x))
  have heq : (fun t : ℝ => sphericalConjugatePotential u C c (t • x)) =ᶠ[𝓝 1]
      (fun s => s ^ (2 - (m : ℤ))) ∘
      (fun t => t * r) * ((fun s => ∫ ρ in c..s, f ρ) ∘ (fun t => t * r) + fun _ => C x) := by
    filter_upwards [Ioi_mem_nhds one_pos] with t ht
    have htx : euclideanNorm (t • x) = t * r := by rw [euclideanNorm_smul, abs_of_pos ht]
    simp only [sphericalConjugatePotential, htx, hC0 x t ht, Pi.mul_apply, Pi.add_apply,
      Function.comp_apply]
    congr 2
    refine intervalIntegral.integral_congr fun ρ _ => ?_
    simp only [hf_def, smul_smul]
    congr 3
    field_simp [(show t ≠ 0 from ne_of_gt ht)]
  have := (DifferentiableAt.hasDerivAt_comp_smul_one hd).unique (hG.congr_of_eventuallyEq heq)
  rw [this]
  have e1 : r ^ (2 - (m : ℤ) - 1) * r = r ^ (2 - (m : ℤ)) := by
    rw [zpow_sub_one₀ hr.ne', inv_mul_cancel_right₀ hr.ne']
  have e2 : r ^ (2 - (m : ℤ)) * r ^ ((m : ℤ) - 3) * r = 1 := by
    rw [← zpow_add₀ hr.ne', show 2 - (m : ℤ) + ((m : ℤ) - 3) = -1 by ring, zpow_neg_one,
      inv_mul_cancel₀ hr.ne']
  simp only [Function.comp_apply, one_mul, hf_def, div_self hr.ne', one_smul,
    sphericalConjugatePotential, ← hr_def]
  push_cast
  linear_combination (2 - (m : ℝ)) * ((∫ ρ in c..r, ρ ^ ((m : ℤ) - 3) * u ((ρ / r) • x)) + C x) *
    e1 + u x * e2

/-! ## [BDeS04, Theorem 3 and Corollary 4] -/

section Construction

variable {Ω : Set (EuclideanPoint m)} {c : ℝ} {u C : EuclideanPoint m → ℝ}

/-- A radial function `a(|x|)`, `a` smooth on `(0, ∞)` near the radii met, is smooth on a set
avoiding the origin. -/
theorem cliffordSmoothOn_algebraMap_radial {a : ℝ → ℝ}
    (ha : ∀ s, 0 < s → ContDiffAt ℝ ∞ a s) (hΩ0 : ∀ y ∈ Ω, y ≠ 0) :
    CliffordSmoothOn (fun y => 𝔞 (a (euclideanNorm y))) Ω := by
  refine contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) ?_
  intro y hy
  exact ((ha _ (euclideanNorm_pos (hΩ0 y hy))).comp y
    (contDiffAt_euclideanNorm (hΩ0 y hy))).contDiffWithinAt

/-- **`u = (E + m − 2) h`** [BDeS04, proof of Theorem 3], in `ℝ_{0,m}`. -/
theorem sub_two_smul_add_smoothEuler_sphericalConjugatePotential (hΩ : IsOpen Ω) (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x) {x : EuclideanPoint m} (hx : x ∈ Ω) :
    ((m : ℝ) - 2) • 𝔞 (sphericalConjugatePotential u C c x) +
      smoothEuler (fun y => 𝔞 (sphericalConjugatePotential u C c y)) x = 𝔞 (u x) := by
  have hd : DifferentiableAt ℝ (sphericalConjugatePotential u C c) x :=
    ((contDiffOn_sphericalConjugatePotential hΩ hc hrad hu hC).contDiffAt
      (hΩ.mem_nhds hx)).differentiableAt (by simp)
  rw [smoothEuler_algebraMap_comp hd,
    fderiv_sphericalConjugatePotential_apply_self hΩ hc hrad hu.continuousOn hC0 hx hd,
    Algebra.smul_def, ← map_mul,
    ← map_add]
  congr 1
  ring

/-- **The key identity `E u = −Δ* h`** [BDeS04, Corollary 4 (i)]: `ψ = E u + Δ* h` solves
`E ψ = −(m − 2) ψ` (`E` commutes with `Δ*`, and `Δ* u = −E(E + m − 2) u` for `u` harmonic) and
vanishes on the sphere `|x| = c`, where `h = c^{2−m} C` up to a radial factor vanishing there, by
the hypothesis on `Δ* C`. -/
theorem smoothEuler_add_smoothLaplaceBeltrami_sphericalConjugatePotential (hΩ : IsOpen Ω)
    (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    (hu : ContDiffOn ℝ ∞ u Ω) (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0)
    (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0}) (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω, smoothLaplaceBeltrami (fun y => 𝔞 (C y)) x =
      𝔞 (-(c ^ (m - 1) * radialDeriv u ((c / euclideanNorm x) • x))))
    {x : EuclideanPoint m} (hx : x ∈ Ω) :
    smoothEuler (fun y => 𝔞 (u y)) x +
      smoothLaplaceBeltrami (fun y => 𝔞 (sphericalConjugatePotential u C c y)) x = 0 := by
  set H : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun y => 𝔞 (sphericalConjugatePotential u C c y) with hH_def
  set U : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => 𝔞 (u y) with hU_def
  have hHs : CliffordSmoothOn H Ω := contDiffOn_cliffordCoordinates_linearMap_comp
    (Algebra.linearMap ℝ _) (contDiffOn_sphericalConjugatePotential hΩ hc hrad hu hC)
  have hUs : CliffordSmoothOn U Ω :=
    contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hu
  have hEul : ∀ y ∈ Ω, ((m : ℝ) - 2) • H y + smoothEuler H y = U y := fun y hy =>
    sub_two_smul_add_smoothEuler_sphericalConjugatePotential hΩ hc hrad hu hC hC0 hy
  have hEU := cliffordSmoothOn_smoothEuler hΩ hUs
  have hLH := cliffordSmoothOn_smoothLaplaceBeltrami hHs hΩ
  -- `E ψ = −(m − 2) ψ`
  have hEψ : ∀ y ∈ Ω, smoothEuler (fun z => smoothEuler U z + smoothLaplaceBeltrami H z) y =
      (-((m : ℝ) - 2)) • (smoothEuler U y + smoothLaplaceBeltrami H y) := by
    intro y hy
    have h1 : smoothEuler H =ᶠ[𝓝 y] fun z => U z + (-((m : ℝ) - 2)) • H z := by
      filter_upwards [hΩ.eventually_mem hy] with z hz
      rw [← hEul z hz]
      module
    have h2 := hUs.euclideanNormSq_smul_smoothLaplacian_eq_add hΩ hy
    rw [hΔu y hy, smul_zero, smoothEuler_add_apply (differentiableAt_cliffordCoordinates_const_smul
      (hUs.differentiableAt hΩ hy) _) (hEU.differentiableAt hΩ hy),
      smoothEuler_const_smul_apply (hUs.differentiableAt hΩ hy)] at h2
    rw [smoothEuler_add_apply (hEU.differentiableAt hΩ hy) (hLH.differentiableAt hΩ hy),
      hHs.smoothEuler_smoothLaplaceBeltrami hΩ hy, smoothLaplaceBeltrami_congr_of_eventuallyEq h1,
      hUs.smoothLaplaceBeltrami_add_const_smul hHs hΩ hy]
    have h3 : smoothLaplaceBeltrami U y =
        -(((m : ℝ) - 2) • smoothEuler U y + smoothEuler (smoothEuler U) y) :=
      eq_neg_of_add_eq_zero_right h2.symm
    rw [h3]
    module
  -- `ψ = 0` on the sphere `|x| = c`
  obtain ⟨hx0, hseg⟩ := hrad x hx
  have hr := euclideanNorm_pos hx0
  set x₀ := (c / euclideanNorm x) • x with hx₀_def
  have hx₀ : x₀ ∈ Ω := hseg c left_mem_uIcc
  have hnx₀ : euclideanNorm x₀ = c := by
    rw [hx₀_def, euclideanNorm_smul, abs_of_pos (div_pos hc hr), div_mul_cancel₀ _ hr.ne']
  clear_value x₀
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact absurd (Subsingleton.elim x 0) hx0
    · exact hm
  have hΩ0 : ∀ y ∈ Ω, y ≠ 0 := fun y hy => (hrad y hy).1
  have hKs : CliffordSmoothOn (fun y => 𝔞 (sphericalReducedPrimitive u c y)) Ω :=
    contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _)
      (contDiffOn_sphericalReducedPrimitive hΩ hc hrad hu)
  have hCs : CliffordSmoothOn (fun y => 𝔞 (C y)) Ω :=
    contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _)
      (hC.mono fun y hy => hΩ0 y hy)
  set a₁ : ℝ → ℝ := fun s => s ^ (2 - (m : ℤ)) * (s - c) with ha₁
  set a₂ : ℝ → ℝ := fun s => s ^ (2 - (m : ℤ)) with ha₂
  have ha₂d : ∀ s, 0 < s → ContDiffAt ℝ ∞ a₂ s := fun s hs =>
    contDiffAt_zpow_comp contDiffAt_id hs.ne' _
  have ha₁d : ∀ s, 0 < s → ContDiffAt ℝ ∞ a₁ s := fun s hs =>
    (ha₂d s hs).mul (contDiffAt_id.sub contDiffAt_const)
  have hev : ∀ a : ℝ → ℝ, (∀ s, 0 < s → ContDiffAt ℝ ∞ a s) →
      ∀ᶠ s in 𝓝 (euclideanNorm x₀), DifferentiableAt ℝ a s := fun a ha => by
    filter_upwards [lt_mem_nhds (hnx₀ ▸ hc)] with s hs
    exact (ha s hs).differentiableAt (by simp)
  have hHeq : H = fun y => 𝔞 (a₁ (euclideanNorm y)) * 𝔞 (sphericalReducedPrimitive u c y) +
      (1 : ℝ) • (𝔞 (a₂ (euclideanNorm y)) * 𝔞 (C y)) := by
    funext y
    simp only [hH_def, sphericalConjugatePotential_eq, ha₁, ha₂, one_smul, ← map_mul, ← map_add]
    congr 1
    ring
  have hLx₀ : smoothLaplaceBeltrami H x₀ =
      𝔞 (c ^ (2 - (m : ℤ))) * smoothLaplaceBeltrami (fun y => 𝔞 (C y)) x₀ := by
    rw [hHeq,
      ((cliffordSmoothOn_algebraMap_radial ha₁d hΩ0).mul hKs).smoothLaplaceBeltrami_add_const_smul
      ((cliffordSmoothOn_algebraMap_radial ha₂d hΩ0).mul hCs) hΩ hx₀,
      hKs.smoothLaplaceBeltrami_radial_mul hΩ hx₀ (hΩ0 _ hx₀) (hev a₁ ha₁d),
      hCs.smoothLaplaceBeltrami_radial_mul hΩ hx₀ (hΩ0 _ hx₀) (hev a₂ ha₂d), hnx₀]
    simp [ha₁, ha₂]
  have hud : DifferentiableAt ℝ u x₀ := (hu.contDiffAt (hΩ.mem_nhds hx₀)).differentiableAt
    (by simp)
  have hψ₀ : smoothEuler U x₀ + smoothLaplaceBeltrami H x₀ = 0 := by
    have hx₀' : (c / euclideanNorm x₀) • x₀ = x₀ := by rw [hnx₀, div_self hc.ne', one_smul]
    have hpow : c ^ (2 - (m : ℤ)) * c ^ (m - 1) * c⁻¹ = 1 := by
      rw [← zpow_natCast, Nat.cast_sub hm, ← zpow_add₀ hc.ne', Nat.cast_one,
        show 2 - (m : ℤ) + ((m : ℤ) - 1) = 1 by ring, zpow_one, mul_inv_cancel₀ hc.ne']
    rw [hLx₀, h5 x₀ hx₀, hx₀', hU_def, smoothEuler_algebraMap_comp hud, ← map_mul, ← map_add,
      radialDeriv, hnx₀, map_smul, smul_eq_mul]
    rw [show fderiv ℝ u x₀ x₀ + c ^ (2 - (m : ℤ)) * -(c ^ (m - 1) * (c⁻¹ * fderiv ℝ u x₀ x₀)) =
      (1 - c ^ (2 - (m : ℤ)) * c ^ (m - 1) * c⁻¹) * fderiv ℝ u x₀ x₀ by ring, hpow, sub_self,
      zero_mul, map_zero]
  exact eq_zero_of_smoothEuler_eq_smul (hEU.add hLH) hΩ hEψ hx0 hc hseg (hx₀_def ▸ hψ₀)

end Construction

/-- **[BDeS04, Theorem 3]**: on a radially normal domain `Ω` with constant `c > 0`, for `u` real,
`C²` and harmonic in `Ω` and `C(ω)` real, `C^∞` and homogeneous of degree `0` on `ℝᵐ ∖ {0}` with
`Δ* C(ω) = −c^{m−1} (∂_r u)(cω)`, the potential `h(rω) = r^{2−m}(∫_c^r ρ^{m−3} u(ρω) dρ + C(ω))`
(`sphericalConjugatePotential`) is harmonic in `Ω`; `w = −Γ[h]` is bivector-valued and harmonic in
`Ω`; and `f = u + w` is monogenic in `Ω`. -/
theorem sphericalConjugatePotential_conjugateHarmonic {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint m → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0)
    {C : EuclideanPoint m → ℝ} (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω, smoothLaplaceBeltrami (fun y => 𝔞 (C y)) x =
      𝔞 (-(c ^ (m - 1) * radialDeriv u ((c / euclideanNorm x) • x)))) :
    (∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (sphericalConjugatePotential u C c y)) x = 0) ∧
    (∀ x ∈ Ω,
      smoothLaplacian (fun y => -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y)
        x = 0 ∧
      -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) x ∈ euclideanGrade m 2) ∧
    ∀ x ∈ Ω, smoothDirac (fun y => 𝔞 (u y) +
      -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x = 0 := by
  have hus := contDiffOn_of_smoothLaplacian_algebraMap_eq_zero hΩ hu hΔu
  have hC' : ContDiffOn ℝ ∞ C {x | x ≠ 0} := hC
  have hhs := contDiffOn_sphericalConjugatePotential hΩ hc hrad hus hC'
  set H : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun y => 𝔞 (sphericalConjugatePotential u C c y)
  set U : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => 𝔞 (u y)
  have hHs : CliffordSmoothOn H Ω :=
    contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hhs
  have hUs : CliffordSmoothOn U Ω :=
    contDiffOn_cliffordCoordinates_linearMap_comp (Algebra.linearMap ℝ _) hus
  have hWs : CliffordSmoothOn (fun y => -smoothAngular H y) Ω :=
    (cliffordSmoothOn_smoothAngular hHs hΩ).neg
  have hEul : ∀ {y}, y ∈ Ω → ((m : ℝ) - 2) • H y + smoothEuler H y = U y := fun hy =>
    sub_two_smul_add_smoothEuler_sphericalConjugatePotential hΩ hc hrad hus hC' hC0 hy
  -- (i) `r² Δ h = E u + Δ* h = 0`
  have hΔH : ∀ x ∈ Ω, smoothLaplacian H x = 0 := by
    intro x hx
    have h := hHs.euclideanNormSq_smul_smoothLaplacian_eq_add hΩ hx
    have hE : (fun y => ((m : ℝ) - 2) • H y + smoothEuler H y) =ᶠ[𝓝 x] U := by
      filter_upwards [hΩ.eventually_mem hx] with y hy using hEul hy
    rw [smoothEuler_congr_of_eventuallyEq hE,
      smoothEuler_add_smoothLaplaceBeltrami_sphericalConjugatePotential hΩ hc hrad hus hΔu hC' hC0
        h5 hx] at h
    exact (smul_eq_zero.1 h).resolve_left (euclideanNormSq_ne_zero (hrad x hx).1)
  -- (iii) `−x D f = (E + Γ)(m − 2 + E − Γ) h = r² Δ h = 0`
  have hD : ∀ x ∈ Ω, smoothDirac (fun y => U y + -smoothAngular H y) x = 0 := by
    intro x hx
    have h := hHs.euclideanNormSq_smul_smoothLaplacian hΩ hx
    have hg : (fun y => ((m : ℝ) - 2) • H y + smoothEuler H y - smoothAngular H y) =ᶠ[𝓝 x]
        fun y => U y + -smoothAngular H y := by
      filter_upwards [hΩ.eventually_mem hx] with y hy
      rw [hEul hy, sub_eq_add_neg]
    rw [hΔH x hx, smul_zero, smoothEuler_congr_of_eventuallyEq hg,
      smoothAngular_congr_of_eventuallyEq hg, smoothEuler_add_smoothAngular, eq_comm,
      neg_eq_zero] at h
    have h2 := congrArg (fun a => ιₘ x * a) h
    simp only [mul_zero, ← mul_assoc, ι_mul_ι_self, smul_mul_assoc, one_mul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 (euclideanNormSq_ne_zero (hrad x hx).1))
  refine ⟨hΔH, fun x hx => ⟨?_, ?_⟩, hD⟩
  · -- (ii) `D w = −D u` in `Ω`, so `Δ w = −D² w = D² u = −Δ u = 0`
    have hDW : smoothDirac (fun y => -smoothAngular H y) =ᶠ[𝓝 x] fun y => -smoothDirac U y := by
      filter_upwards [hΩ.eventually_mem hx] with y hy
      have h := hD y hy
      rw [smoothDirac_add_apply (hUs.differentiableAt hΩ hy) (hWs.differentiableAt hΩ hy)] at h
      exact eq_neg_of_add_eq_zero_right h
    have h1 := (hWs.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩ hx
    rw [smoothDirac_congr_of_eventuallyEq hDW,
      smoothDirac_neg_apply ((hUs.smoothDirac hΩ).differentiableAt hΩ hx),
      (hUs.cliffordContDiffOn 2).smoothDirac_smoothDirac_eqOn hΩ hx, Pi.neg_apply, Pi.neg_apply,
      hΔu x hx] at h1
    simpa using h1.symm
  · exact neg_smoothAngular_algebraMap_comp_mem
      ((hhs.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))

/-- **[BDeS04, Corollary 4]**: with `h` and `w = −Γ[h]` as in Theorem 3, in `Ω`:
(i) `E[u] = −Δ*[h]`; (ii) `Γ[u] = −(E + m − 2)[w]`; (iii) `E[u] = −(Γ − m + 2)[w]`. -/
theorem sphericalConjugatePotential_euler_angular {Ω : Set (EuclideanPoint m)}
    (hΩ : IsOpen Ω) {c : ℝ} (hc : 0 < c)
    (hrad : ∀ x ∈ Ω, x ≠ 0 ∧
      ∀ t ∈ Set.uIcc c (euclideanNorm x), (t / euclideanNorm x) • x ∈ Ω)
    {u : EuclideanPoint m → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    (hΔu : ∀ x ∈ Ω, smoothLaplacian (fun y => 𝔞 (u y)) x = 0)
    {C : EuclideanPoint m → ℝ} (hC : ContDiffOn ℝ ∞ C {x | x ≠ 0})
    (hC0 : ∀ x, ∀ t : ℝ, 0 < t → C (t • x) = C x)
    (h5 : ∀ x ∈ Ω, smoothLaplaceBeltrami (fun y => 𝔞 (C y)) x =
      𝔞 (-(c ^ (m - 1) * radialDeriv u ((c / euclideanNorm x) • x)))) :
    ∀ x ∈ Ω,
      smoothEuler (fun y => 𝔞 (u y)) x =
          -smoothLaplaceBeltrami (fun y => 𝔞 (sphericalConjugatePotential u C c y)) x ∧
        smoothAngular (fun y => 𝔞 (u y)) x =
          -(smoothEuler (fun y => -smoothAngular
              (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x +
            ((m : ℝ) - 2) • -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z)) x) ∧
        smoothEuler (fun y => 𝔞 (u y)) x =
          -(smoothAngular (fun y => -smoothAngular
              (fun z => 𝔞 (sphericalConjugatePotential u C c z)) y) x -
            ((m : ℝ) - 2) • -smoothAngular (fun z => 𝔞 (sphericalConjugatePotential u C c z))
              x) := by
  have hus := contDiffOn_of_smoothLaplacian_algebraMap_eq_zero hΩ hu hΔu
  have hC' : ContDiffOn ℝ ∞ C {x | x ≠ 0} := hC
  set H : EuclideanPoint m → EuclideanCliffordAlgebra m :=
    fun y => 𝔞 (sphericalConjugatePotential u C c y)
  set U : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => 𝔞 (u y)
  have hHs : CliffordSmoothOn H Ω := contDiffOn_cliffordCoordinates_linearMap_comp
    (Algebra.linearMap ℝ _) (contDiffOn_sphericalConjugatePotential hΩ hc hrad hus hC')
  intro x hx
  have hΓd := (cliffordSmoothOn_smoothAngular hHs hΩ).differentiableAt hΩ hx
  have h1 : smoothEuler U x = -smoothLaplaceBeltrami H x := eq_neg_of_add_eq_zero_left
    (smoothEuler_add_smoothLaplaceBeltrami_sphericalConjugatePotential hΩ hc hrad hus hΔu hC' hC0
      h5 hx)
  refine ⟨h1, ?_, ?_⟩
  · have hU : U =ᶠ[𝓝 x] fun y => ((m : ℝ) - 2) • H y + smoothEuler H y := by
      filter_upwards [hΩ.eventually_mem hx] with y hy
      exact (sub_two_smul_add_smoothEuler_sphericalConjugatePotential hΩ hc hrad hus hC' hC0
        hy).symm
    rw [smoothAngular_congr_of_eventuallyEq hU,
      hHs.smoothAngular_const_smul_add_smoothEuler hΩ hx, smoothEuler_neg_apply hΓd]
    module
  · rw [h1, hHs.smoothLaplaceBeltrami_apply hΩ hx, smoothAngular_neg_apply hΓd]
    module

end CliffordAnalysis
