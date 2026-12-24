/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.RadialVariable
public import CliffordAnalysis.CKSmooth.Leibniz
public import CliffordAnalysis.CKSmooth.MonogenicC1
public import CliffordAnalysis.FunctionTheory.CauchyKernelTerms
public import CliffordAnalysis.FunctionTheory.ConjugateHarmonic
public import CliffordAnalysis.FunctionTheory.RadialConjugate
public import CliffordAnalysis.Spherical.SphericalMonogenicDistributions
public import ClassicalAnalysis.SpecialFunctions.BesselIntegerOrder

/-!
# Two-sided axial monogenic functions

[PS12, §2, pp. 3–6]. For a homogeneous two-sided monogenic `Pₖ,ₗ` of degree `k` with values in the
`l`-vectors (`IsHomogeneousTwoSided k l P`) and real `A, B, C, D` of `(x₀, r)`, `r = |x|`, on an
open set `Ξ` of the half plane `r > 0`, the function

`F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x`   (`twoSidedAxialMul m A B C D P`)

on `Ξ* = {(x₀, x) : (x₀, |x|) ∈ Ξ}` (`radialAxialDomain m Ξ`). With `σ = (−1)ˡ(2l − m)`
(`∑ⱼ eⱼ Pₖ,ₗ eⱼ = σ Pₖ,ₗ`, `sum_gen_mul_mul_gen_of_mem_euclideanGrade`):

* `smoothCKDirac_twoSidedAxialMul` — `(∂ₓ₀ + ∂ₓ) F` is again of this form, with the left sides
  minus the right sides of the system (3) as coefficients; `smoothCKSpatialDirac_twoSidedAxialMul`
  — `∂ₓF`, and `smoothCKSpatialDirac_twoSidedAxialMul_A`, …, `_D` the displays of [PS12, pp. 3–4]
  (`∂ₓ(A Pₖ,ₗ) = (∂ᵣA/r) x Pₖ,ₗ`, …), `smoothCKSpatialDirac_radial` (`∂ₓA = (∂ᵣA/r) x`);
* `smoothCKRightDirac_twoSidedAxialMul`, `smoothRightDirac_twoSidedAxialMul` and
  `smoothRightDirac_twoSidedAxialMul_A`, …, `_D` — the same on the right, the system (4), through
  the reversion (`reverse_twoSidedAxialMul`);
* `smoothDirac_ι_mul_eq`, `smoothRightDirac_mul_ι_eq` — the Leibniz rules (2) of [PS12, p. 3];
* `smoothCKMonogenicOnNhd_twoSidedAxialMul`, `smoothCKRightDirac_twoSidedAxialMul_eq_zero` —
  (3) makes `F` left and (4) right monogenic; `isTwoSidedMonogenic_twoSidedAxialMul` — [PS12,
  Proposition 1]; `isTwoSidedMonogenic_exp_cylinder` — [PS12, Proposition 2] for every family
  `Z` with the Bessel recurrences, `isTwoSidedMonogenic_exp_besselJ` for `Z = C₁ J`, and
  `isTwoSidedMonogenic_exp_besselJ_besselY` for `Z = C₁J + C₂Y`;
* `vekua_of_smoothCKDirac_radialAxialMul_eq_zero` — the axial monogenic functions
  `(A + (x/r) B) Pₖ` of [PS12, (1)] satisfy the Vekua-type system
  `∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B`, `∂ₓ₀B + ∂ᵣA = 0`.

## The argument

`A Pₖ,ₗ + B x Pₖ,ₗ = (A + ω (rB)) Pₖ,ₗ` and `C Pₖ,ₗ + D x Pₖ,ₗ = (C + ω (rD)) Pₖ,ₗ` are axial
functions of `Axial/RadialVariable.lean` (`smoothCKDirac_radialAxialMul`); the second is multiplied
by `x` on the right, and `∂ₓ(H x) = (∂ₓH) x + ∑ⱼ eⱼ H eⱼ` (`smoothDirac_mul_ι_apply`) with
`∑ⱼ eⱼ x Pₖ,ₗ eⱼ = −σ x Pₖ,ₗ − 2 Pₖ,ₗ x`. The reversion maps `F` to the function with `B`, `C`
exchanged and `Pₖ,ₗ` replaced by its reversion, again homogeneous two-sided monogenic of grade `l`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## Homogeneous two-sided monogenic `l`-vectors -/

/-- **A homogeneous two-sided monogenic `l`-vector of degree `k`** [PS12, p. 3]: `P` smooth with
`∂ₓP = 0 = P∂ₓ`, `P(tx) = tᵏ P(x)` and `P(x)` an `l`-vector. (A polynomial in the paper; a smooth
function homogeneous for all real scalings is one.) -/
structure IsHomogeneousTwoSided (k l : ℕ) (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    Prop where
  smooth : CliffordSmooth P
  dirac : smoothDirac P = 0
  rightDirac : smoothRightDirac P = 0
  homogeneous : ∀ (t : ℝ) (x : EuclideanPoint m), P (t • x) = t ^ k • P x
  grade : ∀ x, P x ∈ euclideanGrade m l

namespace IsHomogeneousTwoSided

variable {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
  (hP : IsHomogeneousTwoSided k l P)
include hP

private theorem differentiableAt (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates P) x :=
  (hP.smooth.differentiable (by simp)) x

private theorem smoothMonogenic : SmoothMonogenic P := ⟨hP.smooth, hP.dirac⟩

/-- **Euler's theorem**: `E Pₖ,ₗ = k Pₖ,ₗ`. -/
theorem smoothEuler_eq (x : EuclideanPoint m) : smoothEuler P x = (k : ℝ) • P x :=
  smoothEuler_eq_smul_of_homogeneous (fun t _ => by rw [hP.homogeneous, Real.rpow_natCast])
    (hP.differentiableAt x)

/-- **`∑ⱼ eⱼ Pₖ,ₗ eⱼ = (−1)ˡ(2l − m) Pₖ,ₗ`** [PS12, p. 4]. -/
theorem sum_gen_mul_mul_gen (x : EuclideanPoint m) :
    ∑ j, ιₘ (standardBasisVector j) * P x * ιₘ (standardBasisVector j) =
      ((-1 : ℝ) ^ l * (2 * l - m : ℝ)) • P x := by
  rw [sum_gen_mul_mul_gen_of_mem_euclideanGrade (hP.grade x)]
  congr 1
  ring

/-- **`∂ₓ(Pₖ,ₗ x) = (−1)ˡ(2l − m) Pₖ,ₗ`** [PS12, p. 4]. -/
theorem smoothDirac_mul_ι (x : EuclideanPoint m) :
    smoothDirac (fun y => P y * ιₘ y) x = ((-1 : ℝ) ^ l * (2 * l - m : ℝ)) • P x := by
  rw [smoothDirac_mul_ι_apply (hP.differentiableAt x), hP.sum_gen_mul_mul_gen, hP.dirac,
    Pi.zero_apply, zero_mul, zero_add]

/-- The reversion of `Pₖ,ₗ` is again a homogeneous two-sided monogenic `l`-vector. -/
theorem reverse : IsHomogeneousTwoSided k l (fun x => CliffordAlgebra.reverse (P x)) where
  smooth := by
    have e := cliffordCoordinates_comp_linearMap (CliffordAlgebra.reverse :
      EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m) P
    change ContDiff ℝ ∞ (cliffordCoordinates fun x => CliffordAlgebra.reverse (P x))
    rw [e]
    exact (cliffordCoordinateMap _).contDiff.comp hP.smooth
  dirac := by
    funext x
    have h := reverse_smoothDirac_apply (hP.differentiableAt x)
    rw [hP.dirac, Pi.zero_apply, map_zero] at h
    have h' := smoothRightDirac_apply_eq_reverse (hP.differentiableAt x)
    rw [hP.rightDirac, Pi.zero_apply] at h'
    have h'' := congrArg CliffordAlgebra.reverse h'
    rw [map_zero, CliffordAlgebra.reverse_reverse] at h''
    exact h''.symm
  rightDirac := by
    funext x
    have h := reverse_smoothDirac_apply (hP.differentiableAt x)
    rw [hP.dirac, Pi.zero_apply, map_zero] at h
    exact h.symm
  homogeneous t x := by rw [hP.homogeneous, map_smul]
  grade x := by
    refine Submodule.span_induction (p := fun y _ => CliffordAlgebra.reverse y ∈ euclideanGrade m l)
      ?_ ?_ ?_ ?_ (hP.grade x)
    · rintro y ⟨s, hs, rfl⟩
      rw [euclideanCliffordBasis_eq_monomial, reverse_euclideanCliffordMonomial]
      refine Submodule.smul_mem _ _ ?_
      rw [← euclideanCliffordBasis_eq_monomial]
      exact Submodule.subset_span ⟨s, hs, rfl⟩
    · simp
    · intro y z _ _ hy hz; rw [map_add]; exact Submodule.add_mem _ hy hz
    · intro c y _ hy; rw [map_smul]; exact Submodule.smul_mem _ c hy

end IsHomogeneousTwoSided

/-! ## The functions `A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` -/

/-- **The two-sided axial function** `A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` of [PS12, p. 3],
the coefficients taken at `(x₀, r)`, `r = |x|`. -/
def twoSidedAxialMul (m : ℕ) (A B C D : (Fin 2 → ℝ) → ℝ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) (p : ℝ × EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  A (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) • P p.2 +
    B (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) •
      (CliffordAlgebra.ι (euclideanQuadraticForm m) p.2 * P p.2) +
    C (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) •
      (P p.2 * CliffordAlgebra.ι (euclideanQuadraticForm m) p.2) +
    D (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) •
      (CliffordAlgebra.ι (euclideanQuadraticForm m) p.2 * P p.2 *
        CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)

/-- `t ↦ t₁ g(t)`. -/
private def coordOneMul (g : (Fin 2 → ℝ) → ℝ) (t : Fin 2 → ℝ) : ℝ := t 1 * g t

/-- The splitting `F = (A + ω (rB)) Pₖ,ₗ + (C + ω (rD)) Pₖ,ₗ x`. -/
private theorem twoSidedAxialMul_eq (A B C D : (Fin 2 → ℝ) → ℝ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    twoSidedAxialMul m A B C D P = fun p =>
      radialAxialMul m A (coordOneMul B) P p + radialAxialMul m C (coordOneMul D) P p * ιₘ p.2 := by
  funext p
  obtain ⟨x₀, x⟩ := p
  simp only [twoSidedAxialMul, radialAxialMul, coordOneMul]
  have h1 : (radialPlanePoint x₀ (Real.sqrt (euclideanNormSq x))) 1 =
      Real.sqrt (euclideanNormSq x) := by simp [radialPlanePoint]
  rw [h1]
  by_cases hx : x = 0
  · subst hx; simp
  · have hr := (sqrt_euclideanNormSq_pos hx).ne'
    have e : ∀ c : ℝ, Real.sqrt (euclideanNormSq x) * c * (Real.sqrt (euclideanNormSq x))⁻¹ = c :=
      fun c => by field_simp
    rw [smul_smul, smul_smul, e, e]
    simp only [add_mul, smul_mul_assoc, one_mul]
    abel

private theorem contDiffOn_coordOneMul {Ξ : Set (Fin 2 → ℝ)} {g : (Fin 2 → ℝ) → ℝ}
    (hg : ContDiffOn ℝ 1 g Ξ) : ContDiffOn ℝ 1 (coordOneMul g) Ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff.contDiffOn.mul hg

/-- `∂ₜ₀(t₁ g) = t₁ ∂ₜ₀g`, `∂ₜ₁(t₁ g) = g + t₁ ∂ₜ₁g`. -/
private theorem coordDeriv_coordOneMul {g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ}
    (hg : DifferentiableAt ℝ g t) :
    coordDeriv 0 (coordOneMul g) t = t 1 * coordDeriv 0 g t ∧
      coordDeriv 1 (coordOneMul g) t = g t + t 1 * coordDeriv 1 g t := by
  have hd : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => s 1 * g s) t :=
    (differentiableAt_apply 1 t).mul hg
  constructor
  · refine coordDeriv_eq_of_hasDerivAt 0 hd ?_
    simpa [coordOneMul] using (coordDeriv_hasDerivAt_update hg 0).const_mul (t 1)
  · refine coordDeriv_eq_of_hasDerivAt 1 hd ?_
    convert (hasDerivAt_id' (t 1)).mul (coordDeriv_hasDerivAt_update hg 1) using 1
    · funext τ; simp
    · simp [Function.update_eq_self]

/-- `∑ⱼ eⱼ x a eⱼ = −x (∑ⱼ eⱼ a eⱼ) − 2 a x`. -/
private theorem sum_gen_mul_ι_mul_mul_gen (x : EuclideanPoint m) (a : EuclideanCliffordAlgebra m) :
    ∑ j, ιₘ (standardBasisVector j) * (ιₘ x * a) * ιₘ (standardBasisVector j) =
      -(ιₘ x * ∑ j, ιₘ (standardBasisVector j) * a * ιₘ (standardBasisVector j)) -
        (2 : ℝ) • (a * ιₘ x) := by
  have hsw : ∀ j, ιₘ (standardBasisVector j) * ιₘ x =
      algebraMap ℝ (EuclideanCliffordAlgebra m) (-2 * x j) - ιₘ x * ιₘ (standardBasisVector j) :=
    fun j => by rw [← ι_standardBasisVector_mul_ι_add x j]; abel
  have hx : a * ιₘ x = ∑ j, x j • (a * ιₘ (standardBasisVector j)) := by
    rw [ι_eq_sum_smul_generator x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_smul_comm _ _ _
  rw [hx, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, hsw j, sub_mul, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul, smul_mul_assoc, smul_smul]
  simp only [mul_assoc]
  module

/-- `H x` is `C¹` where `H` is. -/
private theorem contDiffOn_ckCoordinates_mul_ι {S : Set (ℝ × EuclideanPoint m)}
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m} (hH : ContDiffOn ℝ 1 (ckCoordinates H) S) :
    ContDiffOn ℝ 1 (ckCoordinates fun q => H q * ιₘ q.2) S := by
  have hι : ContDiffOn ℝ 1 (fun q : ℝ × EuclideanPoint m =>
      euclideanCliffordCoordinateEquiv m (ιₘ q.2)) S :=
    ((LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv m).toLinearMap.comp
      (ιₘ))).contDiff.comp contDiff_snd).contDiffOn
  exact contDiffOn_euclideanCliffordCoordinateEquiv_mul hH hι

variable {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}

/-- `F` is `C¹` on `Ξ*` when `A, B, C, D` are `C¹` on `Ξ`. -/
theorem contDiffOn_ckCoordinates_twoSidedAxialMul (hpos : ∀ t ∈ Ξ, 0 < t 1)
    {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) (hP : CliffordSmooth P) :
    ContDiffOn ℝ 1 (ckCoordinates (twoSidedAxialMul m A B C D P)) (radialAxialDomain m Ξ) := by
  rw [twoSidedAxialMul_eq]
  have h₁ := contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hA (contDiffOn_coordOneMul hB) hP
  have h₃ := contDiffOn_ckCoordinates_mul_ι
    (contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hC (contDiffOn_coordOneMul hD) hP)
  have e : ckCoordinates (fun p => radialAxialMul m A (coordOneMul B) P p +
      radialAxialMul m C (coordOneMul D) P p * ιₘ p.2) =
      ckCoordinates (radialAxialMul m A (coordOneMul B) P) +
        ckCoordinates (fun q => radialAxialMul m C (coordOneMul D) P q * ιₘ q.2) := by
    funext q; simp [ckCoordinates]
  rw [e]
  exact h₁.add h₃

/-- `∂(H x) = (∂H) x + ∑ⱼ eⱼ H eⱼ` at a point where `H` is differentiable. -/
private theorem smoothCKDirac_mul_ι {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {p : ℝ × EuclideanPoint m} (hH : DifferentiableAt ℝ (ckCoordinates H) p) :
    smoothCKDirac (fun q => H q * ιₘ q.2) p = smoothCKDirac H p * ιₘ p.2 +
      ∑ j, ιₘ (standardBasisVector j) * H p * ιₘ (standardBasisVector j) := by
  obtain ⟨x₀, x⟩ := p
  have ht := smoothCKTimeDerivative_sum_mul_const (Finset.univ : Finset Unit) (G := fun _ => H)
    (fun _ => ιₘ x) (p := (x₀, x)) (fun _ _ => hH)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at ht
  have hs : DifferentiableAt ℝ (cliffordCoordinates fun y => H (x₀, y)) x :=
    hH.comp x ((differentiableAt_const _).prodMk differentiableAt_id)
  have hx := smoothDirac_mul_ι_apply hs
  simp only [smoothCKDirac, smoothCKSpatialDirac] at hx ⊢
  rw [show smoothCKTimeDerivative (fun q => H q * ιₘ q.2) (x₀, x) =
    smoothCKTimeDerivative (fun q => H q * ιₘ x) (x₀, x) from rfl, ht, hx, add_mul]
  abel

/-- **The Cauchy–Riemann operator on `F`** [PS12, pp. 3–4]: on `Ξ*`,
`(∂ₓ₀ + ∂ₓ)F = α Pₖ,ₗ + β x Pₖ,ₗ + γ Pₖ,ₗ x + δ x Pₖ,ₗ x` with
`α = ∂ₓ₀A − r∂ᵣB − ((2k + m)B + (−1)^{l+1}(2l − m)C)`, `β = ∂ₓ₀B + (1/r)∂ᵣA − (−1)ˡ(2l − m)D`,
`γ = ∂ₓ₀C − r∂ᵣD − (2k + m + 2)D`, `δ = ∂ₓ₀D + (1/r)∂ᵣC`: the left sides minus the right sides of
(3). -/
theorem smoothCKDirac_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKDirac (twoSidedAxialMul m A B C D P))
      (twoSidedAxialMul m
        (fun t => coordDeriv 0 A t - t 1 * coordDeriv 1 B t -
          ((2 * k + m : ℝ) * B t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * C t))
        (fun t => coordDeriv 0 B t + 1 / t 1 * coordDeriv 1 A t -
          (-1) ^ l * (2 * l - m : ℝ) * D t)
        (fun t => coordDeriv 0 C t - t 1 * coordDeriv 1 D t - (2 * k + m + 2 : ℝ) * D t)
        (fun t => coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 C t) P)
      (radialAxialDomain m Ξ) := by
  intro p hp
  have hO := isOpen_radialAxialDomain (m := m) hΞ hpos
  have c₁ : ContDiffOn ℝ 1 (ckCoordinates (radialAxialMul m A (coordOneMul B) P))
      (radialAxialDomain m Ξ) :=
    contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hA (contDiffOn_coordOneMul hB) hP.smooth
  have c₂ : ContDiffOn ℝ 1 (ckCoordinates (radialAxialMul m C (coordOneMul D) P))
      (radialAxialDomain m Ξ) :=
    contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hC (contDiffOn_coordOneMul hD) hP.smooth
  have d₁ := (c₁.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero
  have d₂ := (c₂.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero
  have d₂x := ((contDiffOn_ckCoordinates_mul_ι c₂).contDiffAt (hO.mem_nhds hp)).differentiableAt
    one_ne_zero
  rw [twoSidedAxialMul_eq, smoothCKDirac_add_apply d₁ d₂x, smoothCKDirac_mul_ι d₂,
    smoothCKDirac_radialAxialMul hΞ hpos (lam := k) hA (contDiffOn_coordOneMul hB)
      hP.smoothMonogenic hP.smoothEuler_eq hp,
    smoothCKDirac_radialAxialMul hΞ hpos (lam := k) hC (contDiffOn_coordOneMul hD)
      hP.smoothMonogenic hP.smoothEuler_eq hp]
  obtain ⟨x₀, x⟩ := p
  obtain ⟨t, ht_def⟩ : ∃ t, t = radialPlanePoint x₀ (Real.sqrt (euclideanNormSq x)) := ⟨_, rfl⟩
  have ht : t ∈ Ξ := by rw [ht_def]; exact hp
  have hr : t 1 = Real.sqrt (euclideanNormSq x) := by simp [ht_def, radialPlanePoint]
  have hr0 : t 1 ≠ 0 := (hpos t ht).ne'
  have dB := (hB.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero
  have dD := (hD.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero
  have hH₂ : radialAxialMul m C (coordOneMul D) P (x₀, x) =
      C t • P x + D t • (ιₘ x * P x) := by
    simp only [radialAxialMul, coordOneMul]
    rw [← ht_def, ← hr, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, smul_mul_assoc, smul_smul,
      show t 1 * D t * (t 1)⁻¹ = D t by field_simp]
  have hsum : ∑ j, ιₘ (standardBasisVector j) * (C t • P x + D t • (ιₘ x * P x)) *
      ιₘ (standardBasisVector j) = C t • ∑ j, ιₘ (standardBasisVector j) * P x *
        ιₘ (standardBasisVector j) + D t • ∑ j, ιₘ (standardBasisVector j) * (ιₘ x * P x) *
        ιₘ (standardBasisVector j) := by
    simp only [mul_add, add_mul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul_comm,
      smul_mul_assoc]
  rw [hH₂, hsum, sum_gen_mul_ι_mul_mul_gen, hP.sum_gen_mul_mul_gen]
  simp only [radialAxialMul, twoSidedAxialMul, coordOneMul]
  rw [← ht_def, ← hr, (coordDeriv_coordOneMul dB).1, (coordDeriv_coordOneMul dB).2,
    (coordDeriv_coordOneMul dD).1, (coordDeriv_coordOneMul dD).2]
  simp only [add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc, smul_smul]
  match_scalars <;> field_simp <;> ring

/-- **`∂ₓ₀F`** on `Ξ*`: `∂ₓ₀A Pₖ,ₗ + ∂ₓ₀B x Pₖ,ₗ + ∂ₓ₀C Pₖ,ₗ x + ∂ₓ₀D x Pₖ,ₗ x`. -/
theorem smoothCKTimeDerivative_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : CliffordSmooth P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKTimeDerivative (twoSidedAxialMul m A B C D P))
      (twoSidedAxialMul m (coordDeriv 0 A) (coordDeriv 0 B) (coordDeriv 0 C) (coordDeriv 0 D) P)
      (radialAxialDomain m Ξ) := by
  intro p hp
  have hO := isOpen_radialAxialDomain (m := m) hΞ hpos
  have c₁ := contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hA (contDiffOn_coordOneMul hB) hP
  have c₂ := contDiffOn_ckCoordinates_radialAxialMul (k := 1) hpos hC (contDiffOn_coordOneMul hD) hP
  have d₁ := (c₁.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero
  have d₂ := (c₂.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero
  have d₂x := ((contDiffOn_ckCoordinates_mul_ι c₂).contDiffAt (hO.mem_nhds hp)).differentiableAt
    one_ne_zero
  rw [twoSidedAxialMul_eq, smoothCKTimeDerivative_add_apply d₁ d₂x]
  obtain ⟨x₀, x⟩ := p
  have ht := smoothCKTimeDerivative_sum_mul_const (Finset.univ : Finset Unit)
    (G := fun _ => radialAxialMul m C (coordOneMul D) P) (fun _ => ιₘ x) (p := (x₀, x))
    (fun _ _ => d₂)
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at ht
  rw [show smoothCKTimeDerivative (fun q => radialAxialMul m C (coordOneMul D) P q * ιₘ q.2)
    (x₀, x) = smoothCKTimeDerivative (fun q => radialAxialMul m C (coordOneMul D) P q * ιₘ x)
      (x₀, x) from rfl, ht,
    smoothCKTimeDerivative_radialAxialMul hΞ hpos hA (contDiffOn_coordOneMul hB) P hp,
    smoothCKTimeDerivative_radialAxialMul hΞ hpos hC (contDiffOn_coordOneMul hD) P hp]
  obtain ⟨t, ht_def⟩ : ∃ t, t = radialPlanePoint x₀ (Real.sqrt (euclideanNormSq x)) := ⟨_, rfl⟩
  have htΞ : t ∈ Ξ := by rw [ht_def]; exact hp
  have hr : t 1 = Real.sqrt (euclideanNormSq x) := by simp [ht_def, radialPlanePoint]
  have hr0 : t 1 ≠ 0 := (hpos t htΞ).ne'
  have dB := (hB.contDiffAt (hΞ.mem_nhds htΞ)).differentiableAt one_ne_zero
  have dD := (hD.contDiffAt (hΞ.mem_nhds htΞ)).differentiableAt one_ne_zero
  simp only [radialAxialMul, twoSidedAxialMul]
  rw [← ht_def, ← hr, (coordDeriv_coordOneMul dB).1, (coordDeriv_coordOneMul dD).1]
  simp only [add_mul, smul_mul_assoc, one_mul, mul_assoc, smul_smul]
  match_scalars <;> field_simp

/-- **The vector Dirac operator on `F`** [PS12, pp. 3–4]: on `Ξ*`,
`∂ₓF = (−r∂ᵣB − (2k + m)B − (−1)^{l+1}(2l − m)C) Pₖ,ₗ + ((1/r)∂ᵣA − (−1)ˡ(2l − m)D) x Pₖ,ₗ
+ (−r∂ᵣD − (2k + m + 2)D) Pₖ,ₗ x + (1/r)∂ᵣC x Pₖ,ₗ x`. -/
theorem smoothCKSpatialDirac_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m A B C D P))
      (twoSidedAxialMul m
        (fun t => -(t 1 * coordDeriv 1 B t) -
          ((2 * k + m : ℝ) * B t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * C t))
        (fun t => 1 / t 1 * coordDeriv 1 A t - (-1) ^ l * (2 * l - m : ℝ) * D t)
        (fun t => -(t 1 * coordDeriv 1 D t) - (2 * k + m + 2 : ℝ) * D t)
        (fun t => 1 / t 1 * coordDeriv 1 C t) P)
      (radialAxialDomain m Ξ) := by
  intro p hp
  have h := smoothCKDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD hp
  rw [smoothCKDirac, smoothCKTimeDerivative_twoSidedAxialMul hΞ hpos hP.smooth hA hB hC hD hp]
    at h
  rw [eq_sub_of_add_eq' h]
  simp only [twoSidedAxialMul]
  module

/-- **The reversion of `F`**: `(A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x)^†
= A Pₖ,ₗ^† + C x Pₖ,ₗ^† + B Pₖ,ₗ^† x + D x Pₖ,ₗ^† x`. -/
theorem reverse_twoSidedAxialMul (A B C D : (Fin 2 → ℝ) → ℝ)
    (P : EuclideanPoint m → EuclideanCliffordAlgebra m) (p : ℝ × EuclideanPoint m) :
    CliffordAlgebra.reverse (twoSidedAxialMul m A B C D P p) =
      twoSidedAxialMul m A C B D (fun x => CliffordAlgebra.reverse (P x)) p := by
  simp only [twoSidedAxialMul, map_add, map_smul, CliffordAlgebra.reverse.map_mul,
    CliffordAlgebra.reverse_ι, mul_assoc]
  abel

/-- **The right Cauchy–Riemann operator on `F`** [PS12, p. 4]: on `Ξ*`,
`F(∂ₓ₀ + ∂ₓ) = α Pₖ,ₗ + γ x Pₖ,ₗ + β Pₖ,ₗ x + δ x Pₖ,ₗ x` with
`α = ∂ₓ₀A − r∂ᵣC − ((2k + m)C + (−1)^{l+1}(2l − m)B)`, `β = ∂ₓ₀C + (1/r)∂ᵣA − (−1)ˡ(2l − m)D`,
`γ = ∂ₓ₀B − r∂ᵣD − (2k + m + 2)D`, `δ = ∂ₓ₀D + (1/r)∂ᵣB`: the left sides minus the right sides of
(4). -/
theorem smoothCKRightDirac_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKRightDirac (twoSidedAxialMul m A B C D P))
      (twoSidedAxialMul m
        (fun t => coordDeriv 0 A t - t 1 * coordDeriv 1 C t -
          ((2 * k + m : ℝ) * C t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * B t))
        (fun t => coordDeriv 0 B t - t 1 * coordDeriv 1 D t - (2 * k + m + 2 : ℝ) * D t)
        (fun t => coordDeriv 0 C t + 1 / t 1 * coordDeriv 1 A t -
          (-1) ^ l * (2 * l - m : ℝ) * D t)
        (fun t => coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t) P)
      (radialAxialDomain m Ξ) := by
  intro p hp
  have hO := isOpen_radialAxialDomain (m := m) hΞ hpos
  have hc := contDiffOn_ckCoordinates_twoSidedAxialMul hpos hA hB hC hD hP.smooth
  have hd : DifferentiableAt ℝ (ckCoordinates (twoSidedAxialMul m A B C D P)) p :=
    (hc.contDiffAt (hO.mem_nhds hp)).differentiableAt one_ne_zero
  have h2 : DifferentiableAt ℝ (fun x : EuclideanPoint m => (p.1, x)) p.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  have hs : DifferentiableAt ℝ
      (cliffordCoordinates fun x => twoSidedAxialMul m A B C D P (p.1, x)) p.2 := by
    have h1 : DifferentiableAt ℝ (ckCoordinates (twoSidedAxialMul m A B C D P)) (p.1, p.2) := hd
    exact h1.comp p.2 h2
  rw [smoothCKRightDirac_eq_reverse_smoothCKDirac hs]
  have e : (fun q => CliffordAlgebra.reverse (twoSidedAxialMul m A B C D P q)) =
      twoSidedAxialMul m A C B D (fun x => CliffordAlgebra.reverse (P x)) :=
    funext (reverse_twoSidedAxialMul A B C D P)
  rw [e, smoothCKDirac_twoSidedAxialMul hΞ hpos hP.reverse hA hC hB hD hp,
    reverse_twoSidedAxialMul]
  simp only [CliffordAlgebra.reverse_reverse]

/-- **The right vector Dirac operator on `F`** [PS12, p. 4]: on `Ξ*`,
`F∂ₓ = (−r∂ᵣC − (2k + m)C − (−1)^{l+1}(2l − m)B) Pₖ,ₗ + (−r∂ᵣD − (2k + m + 2)D) x Pₖ,ₗ
+ ((1/r)∂ᵣA − (−1)ˡ(2l − m)D) Pₖ,ₗ x + (1/r)∂ᵣB x Pₖ,ₗ x`. -/
theorem smoothRightDirac_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m A B C D P (p.1, x)) p.2 =
      twoSidedAxialMul m
        (fun t => -(t 1 * coordDeriv 1 C t) -
          ((2 * k + m : ℝ) * C t + (-1) ^ (l + 1) * (2 * l - m : ℝ) * B t))
        (fun t => -(t 1 * coordDeriv 1 D t) - (2 * k + m + 2 : ℝ) * D t)
        (fun t => 1 / t 1 * coordDeriv 1 A t - (-1) ^ l * (2 * l - m : ℝ) * D t)
        (fun t => 1 / t 1 * coordDeriv 1 B t) P p := by
  have h := smoothCKRightDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD hp
  rw [smoothCKRightDirac, smoothCKTimeDerivative_twoSidedAxialMul hΞ hpos hP.smooth hA hB hC hD hp]
    at h
  rw [eq_sub_of_add_eq' h]
  simp only [twoSidedAxialMul]
  module

/-- `|c x|² = c² |x|²`. -/
private theorem euclideanNormSq_smul' (c : ℝ) (x : EuclideanPoint m) :
    euclideanNormSq (c • x) = c ^ 2 * euclideanNormSq x := by
  simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private theorem radialAxialDomain_zero (hpos : ∀ t ∈ Ξ, 0 < t 1) :
    radialAxialDomain 0 Ξ = ∅ := by
  ext p
  simp only [mem_empty_iff_false, iff_false]
  intro hp
  have h := hpos _ hp
  have h0 : p.2 = 0 := Subsingleton.elim _ _
  simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at h
  rw [h0, euclideanNormSq_eq_zero_iff.2 rfl, Real.sqrt_zero] at h
  exact lt_irrefl _ h

/-- **[PS12, p. 4]: `F` is left monogenic if (3) holds** on `Ξ`, for `C¹` coefficients. -/
theorem smoothCKMonogenicOnNhd_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (h : TwoSidedVekuaLeftOn k m l A B C D Ξ) :
    SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [radialAxialDomain_zero hpos]; intro p hp; exact hp.elim
  refine smoothCKMonogenicOnNhd_of_contDiffOn_one hm (isOpen_radialAxialDomain hΞ hpos)
    (contDiffOn_ckCoordinates_twoSidedAxialMul hpos hA hB hC hD hP.smooth) fun p hp => ?_
  have ht : radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2)) ∈ Ξ := hp
  rw [smoothCKDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD hp]
  simp only [twoSidedAxialMul, sub_eq_zero_of_eq (h.eq₁ _ ht), sub_eq_zero_of_eq (h.eq₂ _ ht),
    sub_eq_zero_of_eq (h.eq₃ _ ht), h.eq₄ _ ht, zero_smul, add_zero]

/-- **[PS12, p. 5]: `F` is right monogenic if (4) holds** on `Ξ`, for `C¹` coefficients. -/
theorem smoothCKRightDirac_twoSidedAxialMul_eq_zero (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    (hB : ContDiffOn ℝ 1 B Ξ) (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (h : TwoSidedVekuaRightOn k m l A B C D Ξ) :
    ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0 := by
  intro p hp
  have ht : radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2)) ∈ Ξ := hp
  rw [smoothCKRightDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD hp]
  simp only [twoSidedAxialMul, sub_eq_zero_of_eq (h.eq₁ _ ht), sub_eq_zero_of_eq (h.eq₂ _ ht),
    sub_eq_zero_of_eq (h.eq₃ _ ht), h.eq₄ _ ht, zero_smul, add_zero]

/-- **[PS12, Proposition 1], p. 5**: if `A₁, A₂, A₃` are `C¹` on the open `Ξ ⊂ ℝ²₊` and solve the
overdetermined system (5), then `A₁ Pₖ,ₗ + A₂ x Pₖ,ₗ + A₂ Pₖ,ₗ x + A₃ x Pₖ,ₗ x` is two-sided
monogenic in `Ξ*`. -/
theorem isTwoSidedMonogenic_twoSidedAxialMul (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A₁ A₂ A₃ : (Fin 2 → ℝ) → ℝ} (h₁ : ContDiffOn ℝ 1 A₁ Ξ)
    (h₂ : ContDiffOn ℝ 1 A₂ Ξ) (h₃ : ContDiffOn ℝ 1 A₃ Ξ) (h : TwoSidedVekuaOn k m l A₁ A₂ A₃ Ξ) :
    SmoothCKMonogenicOnNhd (twoSidedAxialMul m A₁ A₂ A₂ A₃ P) (radialAxialDomain m Ξ) ∧
      ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A₁ A₂ A₂ A₃ P) p = 0 :=
  ⟨smoothCKMonogenicOnNhd_twoSidedAxialMul hΞ hpos hP h₁ h₂ h₂ h₃ h.left,
    smoothCKRightDirac_twoSidedAxialMul_eq_zero hΞ hpos hP h₁ h₂ h₂ h₃ h.right⟩

/-- `{(x₀, x) : |x| > 0} = ℝ^{m+1} ∖ {x = 0}`. -/
theorem radialAxialDomain_pos :
    radialAxialDomain m {t : Fin 2 → ℝ | 0 < t 1} = {p : ℝ × EuclideanPoint m | p.2 ≠ 0} := by
  ext p
  change 0 < (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) 1 ↔ p.2 ≠ 0
  simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine ⟨fun h h0 => ?_, sqrt_euclideanNormSq_pos⟩
  rw [h0, euclideanNormSq_eq_zero_iff.2 rfl, Real.sqrt_zero] at h
  exact lt_irrefl _ h

private theorem contDiffOn_exp_mul {a : ℝ → ℝ} (ha : ContDiffOn ℝ 1 a (Ioi 0)) :
    ContDiffOn ℝ 1 (fun t : Fin 2 → ℝ => Real.exp (t 0) * a (t 1)) {t | 0 < t 1} := by
  have h0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff (n := 1)
  have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff (n := 1)
  exact (Real.contDiff_exp.comp h0).contDiffOn.mul
    (ha.comp h1.contDiffOn fun t ht => ht)

/-- **[PS12, Proposition 2], p. 6**: for `Z` with the recurrence relations of the cylinder
functions at the orders `ν = k + m/2` and `ν + 1` (`Z = C₁ J + C₂ Y` in the paper) and
`a₂ = r^{−ν} Z_ν`, `a₃ = r^{−ν−1} Z_{ν+1}`, `a₁ = ((2k + m) + (−1)^{l+1}(2l − m)) a₂ − r² a₃`,
`exp(x₀)(a₁ Pₖ,ₗ + a₂ x Pₖ,ₗ + a₂ Pₖ,ₗ x + a₃ x Pₖ,ₗ x)` is two-sided monogenic in
`ℝ^{m+1} ∖ {x = 0}`. -/
theorem isTwoSidedMonogenic_exp_cylinder (hP : IsHomogeneousTwoSided k l P)
    {Z : ℝ → ℝ → ℝ} (hZ : IsCylinderAt Z (k + m / 2)) (hZ' : IsCylinderAt Z (k + m / 2 + 1)) :
    SmoothCKMonogenicOnNhd
        (twoSidedAxialMul m (fun t => Real.exp (t 0) * cylinderA₁ k m l Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m Z (t 1)) P)
        {p : ℝ × EuclideanPoint m | p.2 ≠ 0} ∧
      ∀ p ∈ {p : ℝ × EuclideanPoint m | p.2 ≠ 0}, smoothCKRightDirac
        (twoSidedAxialMul m (fun t => Real.exp (t 0) * cylinderA₁ k m l Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m Z (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m Z (t 1)) P) p = 0 := by
  obtain ⟨c₁, c₂, c₃⟩ := contDiffOn_cylinderA (l := l) hZ hZ'
  have hsys := (twoSidedVekuaOn_exp_iff (k := k) (m := m) (l := l) isOpen_Ioi
    (c₁.differentiableOn one_ne_zero) (c₂.differentiableOn one_ne_zero)
    (c₃.differentiableOn one_ne_zero)).2 (twoSidedBesselSystemOn_cylinder hZ hZ')
  rw [← radialAxialDomain_pos]
  exact isTwoSidedMonogenic_twoSidedAxialMul (isOpen_lt continuous_const (continuous_apply 1))
    (fun t ht => ht) hP (contDiffOn_exp_mul c₁) (contDiffOn_exp_mul c₂) (contDiffOn_exp_mul c₃)
    hsys

/-- **[PS12, Proposition 2], p. 6, for `Z = C₁ J`**: with `a₂ = C₁ r^{−ν} J_ν`,
`a₃ = C₁ r^{−ν−1} J_{ν+1}`, `ν = k + m/2`, the function is two-sided monogenic in
`ℝ^{m+1} ∖ {x = 0}`, `m ≥ 1`. -/
theorem isTwoSidedMonogenic_exp_besselJ (hm : 1 ≤ m) (hP : IsHomogeneousTwoSided k l P)
    (C₁ : ℝ) :
    SmoothCKMonogenicOnNhd
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) * cylinderA₁ k m l (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m (fun α s => C₁ * besselJ α s) (t 1)) P)
        {p : ℝ × EuclideanPoint m | p.2 ≠ 0} ∧
      ∀ p ∈ {p : ℝ × EuclideanPoint m | p.2 ≠ 0}, smoothCKRightDirac
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) * cylinderA₁ k m l (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₂ k m (fun α s => C₁ * besselJ α s) (t 1))
          (fun t => Real.exp (t 0) * cylinderA₃ k m (fun α s => C₁ * besselJ α s) (t 1)) P) p =
        0 := by
  have hν : (0 : ℝ) < k + m / 2 := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    positivity
  have h₁ := (isCylinderAt_besselJ hν).linearCombination (isCylinderAt_besselJ hν) C₁ 0
  have h₂ := (isCylinderAt_besselJ (by linarith : (0 : ℝ) < k + m / 2 + 1)).linearCombination
    (isCylinderAt_besselJ (by linarith : (0 : ℝ) < k + m / 2 + 1)) C₁ 0
  simp only [zero_mul, add_zero] at h₁ h₂
  exact isTwoSidedMonogenic_exp_cylinder hP h₁ h₂

/-- **[PS12, Proposition 2], p. 6, for `Z = C₁J + C₂Y`**: with
`a₂ = r^{−ν}(C₁J_ν + C₂Y_ν)`, `a₃ = r^{−ν−1}(C₁J_{ν+1} + C₂Y_{ν+1})`, `ν = k + m/2`, the function is
two-sided monogenic in `ℝ^{m+1} ∖ {x = 0}`. -/
theorem isTwoSidedMonogenic_exp_besselJ_besselY
    (hP : IsHomogeneousTwoSided k l P) (C₁ C₂ : ℝ) :
    SmoothCKMonogenicOnNhd
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) *
            cylinderA₁ k m l (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₃ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1)) P)
        {p : ℝ × EuclideanPoint m | p.2 ≠ 0} ∧
      ∀ p ∈ {p : ℝ × EuclideanPoint m | p.2 ≠ 0}, smoothCKRightDirac
        (twoSidedAxialMul m
          (fun t => Real.exp (t 0) *
            cylinderA₁ k m l (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₂ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1))
          (fun t => Real.exp (t 0) *
            cylinderA₃ k m (fun α s => C₁ * besselJ α s + C₂ * besselY α s) (t 1)) P) p =
        0 :=
  isTwoSidedMonogenic_exp_cylinder hP (isCylinderAt_besselJ_besselY _ C₁ C₂)
    (isCylinderAt_besselJ_besselY _ C₁ C₂)

/-- **[PS12, p. 2]: the axial monogenic functions satisfy the Vekua-type system.** For `Pₖ` smooth
monogenic, homogeneous of degree `k` and not identically zero, `m ≥ 1`, and `A`, `B` of class `C¹`
on an open `Ξ ⊂ ℝ²₊`: if `(A + (x/r) B) Pₖ` is monogenic in `Ξ*`, then
`∂ₓ₀A − ∂ᵣB = ((2k + m − 1)/r) B` and `∂ₓ₀B + ∂ᵣA = 0` on `Ξ`. -/
theorem vekua_of_smoothCKDirac_radialAxialMul_eq_zero (hm : 1 ≤ m) (hΞ : IsOpen Ξ)
    (hpos : ∀ t ∈ Ξ, 0 < t 1) {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : SmoothMonogenic Q) (hhom : ∀ (s : ℝ) (x : EuclideanPoint m), Q (s • x) = s ^ k • Q x)
    (hQ0 : Q ≠ 0) {A B : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (hF : ∀ p ∈ radialAxialDomain m Ξ, smoothCKDirac (radialAxialMul m A B Q) p = 0) :
    ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (2 * k + m - 1) / t 1 * B t ∧
      coordDeriv 0 B t + coordDeriv 1 A t = 0 := by
  intro t ht
  have hE : ∀ x, smoothEuler Q x = (k : ℝ) • Q x := fun x =>
    smoothEuler_eq_smul_of_homogeneous (fun s _ => by rw [hhom, Real.rpow_natCast])
      ((hQ.1.differentiable (by simp)) x)
  -- a unit vector `w` with `Q(w) ≠ 0`
  obtain ⟨w, hw1, hw⟩ : ∃ w : EuclideanPoint m, euclideanNormSq w = 1 ∧ Q w ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, Q x ≠ 0 := by
      by_contra h; push Not at h; exact hQ0 (funext h)
    have e₀ : ∃ v : EuclideanPoint m, euclideanNormSq v = 1 := by
      refine ⟨Pi.single ⟨0, hm⟩ 1, ?_⟩
      simp [euclideanNormSq, Pi.single_apply]
    by_cases hx0 : x = 0
    · obtain ⟨v, hv⟩ := e₀
      refine ⟨v, hv, fun hQv => hx ?_⟩
      have h0 := hhom 0 v
      rw [zero_smul, hx0] at *
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa [hQv] using h0
      · simpa [zero_pow hk.ne'] using h0
    · have hr := sqrt_euclideanNormSq_pos hx0
      refine ⟨(Real.sqrt (euclideanNormSq x))⁻¹ • x, ?_, ?_⟩
      · rw [euclideanNormSq_smul', inv_pow, Real.sq_sqrt (euclideanNormSq_nonneg x)]
        exact inv_mul_cancel₀ (Real.sqrt_pos.1 hr).ne'
      · rw [hhom]; exact smul_ne_zero (pow_ne_zero _ (inv_ne_zero hr.ne')) hx
  -- the point `(t₀, t₁ w)` of `Ξ*`
  have ht1 := hpos t ht
  set y : EuclideanPoint m := t 1 • w
  have hy : Real.sqrt (euclideanNormSq y) = t 1 := by
    rw [euclideanNormSq_smul', hw1, mul_one, Real.sqrt_sq ht1.le]
  have hpt : radialPlanePoint (t 0) (t 1) = t := by ext i; fin_cases i <;> rfl
  have hp : (t 0, y) ∈ radialAxialDomain m Ξ := by
    show radialPlanePoint (t 0) (Real.sqrt (euclideanNormSq y)) ∈ Ξ
    rw [hy, hpt]; exact ht
  have h := hF _ hp
  rw [smoothCKDirac_radialAxialMul hΞ hpos hA hB hQ hE hp] at h
  simp only [radialAxialMul, hy, hpt] at h
  have hQy : Q y = (t 1 ^ k) • Q w := hhom _ _
  have hιy : CliffordAlgebra.ι (euclideanQuadraticForm m) y =
      t 1 • CliffordAlgebra.ι (euclideanQuadraticForm m) w := map_smul _ _ _
  rw [hQy, hιy] at h
  set α := coordDeriv 0 A t - coordDeriv 1 B t - (m + 2 * k - 1) / t 1 * B t
  set β := coordDeriv 0 B t + coordDeriv 1 A t
  have h2 : (t 1 ^ k) • (α • Q w + β • (ιₘ w * Q w)) = 0 := by
    rw [← h]
    simp only [add_mul, smul_mul_assoc, mul_smul_comm, one_mul, smul_add, smul_smul]
    match_scalars <;> field_simp
  have h' := (smul_eq_zero.1 h2).resolve_left (pow_ne_zero _ ht1.ne')
  obtain ⟨e₁, e₂⟩ := eq_zero_of_smul_add_smul_ι_mul_eq_zero hw1 hw h'
  exact ⟨by linear_combination e₁, by linear_combination e₂⟩


/-! ## The displays of [PS12, pp. 3–4] -/

/-- **The Leibniz rule (2), left** [PS12, p. 3]:
`∂ₓ(x f) = −m f − 2 ∑ⱼ xⱼ ∂ₓⱼ f − x ∂ₓ f` where `f` is differentiable. -/
theorem smoothDirac_ι_mul_eq {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothDirac (fun y => ιₘ y * f y) x =
      -(m : ℝ) • f x - (2 : ℝ) • smoothEuler f x - ιₘ x * smoothDirac f x := by
  have h := smoothDirac_smoothPosition_add hf
  rw [show smoothPosition f = fun y => ιₘ y * f y from rfl] at h
  rw [eq_sub_of_add_eq h]
  module

/-- **The Leibniz rule (2), right** [PS12, p. 3]:
`(f x)∂ₓ = −m f − 2 ∑ⱼ xⱼ ∂ₓⱼ f − (f ∂ₓ) x` where `f` is differentiable. -/
theorem smoothRightDirac_mul_ι_eq {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac (fun y => f y * ιₘ y) x =
      -(m : ℝ) • f x - (2 : ℝ) • smoothEuler f x - smoothRightDirac f x * ιₘ x := by
  rw [eq_sub_of_add_eq (smoothRightDirac_mul_position_add hf)]
  module

private theorem smoothDirac_const' (c : EuclideanCliffordAlgebra m) :
    smoothDirac (fun _ : EuclideanPoint m => c) = 0 := by
  funext x; simp [smoothDirac, smoothPartial, ← Pi.zero_def]

private theorem smoothRightDirac_const' (c : EuclideanCliffordAlgebra m) :
    smoothRightDirac (fun _ : EuclideanPoint m => c) = 0 := by
  funext x; simp [smoothRightDirac, smoothPartial, ← Pi.zero_def]

/-- The constant `1` is a homogeneous two-sided monogenic `0`-vector of degree `0`. -/
theorem isHomogeneousTwoSided_one :
    IsHomogeneousTwoSided 0 0 (fun _ : EuclideanPoint m => (1 : EuclideanCliffordAlgebra m)) where
  smooth := contDiff_const
  dirac := smoothDirac_const' 1
  rightDirac := smoothRightDirac_const' 1
  homogeneous t x := by simp
  grade x := by rw [euclideanGrade_zero]; exact Submodule.mem_span_singleton_self 1

variable {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}

/-- **[PS12, p. 3]: `∂ₓA = (∂ᵣA/r) x`** for `A` of class `C¹` on `Ξ`, on `Ξ*`. -/
theorem smoothCKSpatialDirac_radial (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    {A : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) {p : ℝ × EuclideanPoint m}
    (hp : p ∈ radialAxialDomain m Ξ) :
    smoothCKSpatialDirac
        (fun q => A (radialPlanePoint q.1 (Real.sqrt (euclideanNormSq q.2))) •
          (1 : EuclideanCliffordAlgebra m)) p =
      (1 / Real.sqrt (euclideanNormSq p.2) *
        coordDeriv 1 A (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2)))) • ιₘ p.2 := by
  have h := smoothCKSpatialDirac_twoSidedAxialMul hΞ hpos isHomogeneousTwoSided_one hA
    (B := 0) (C := 0) (D := 0) contDiffOn_const contDiffOn_const contDiffOn_const hp
  have e : twoSidedAxialMul m A 0 0 0 (fun _ => 1) = fun q =>
      A (radialPlanePoint q.1 (Real.sqrt (euclideanNormSq q.2))) • (1 : EuclideanCliffordAlgebra m) := by
    funext q; simp [twoSidedAxialMul]
  rw [e] at h
  rw [h]
  simp [twoSidedAxialMul, radialPlanePoint]

/-- **[PS12, p. 3]: `∂ₓ(A Pₖ,ₗ) = (∂ᵣA/r) x Pₖ,ₗ`** on `Ξ*`. -/
theorem smoothCKSpatialDirac_twoSidedAxialMul_A (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m A 0 0 0 P))
      (twoSidedAxialMul m 0 (fun t => 1 / t 1 * coordDeriv 1 A t) 0 0 P)
      (radialAxialDomain m Ξ) := fun p hp => by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothCKSpatialDirac_twoSidedAxialMul hΞ hpos hP hA h0 h0
    h0 hp]
  simp [twoSidedAxialMul]

/-- **[PS12, p. 4]: `∂ₓ(B x Pₖ,ₗ) = −((2k + m)B + r∂ᵣB) Pₖ,ₗ`** on `Ξ*`. -/
theorem smoothCKSpatialDirac_twoSidedAxialMul_B (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {B : (Fin 2 → ℝ) → ℝ} (hB : ContDiffOn ℝ 1 B Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 B 0 0 P))
      (twoSidedAxialMul m (fun t => -((2 * k + m : ℝ) * B t + t 1 * coordDeriv 1 B t)) 0 0 0 P)
      (radialAxialDomain m Ξ) := fun p hp => by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothCKSpatialDirac_twoSidedAxialMul hΞ hpos hP h0 hB h0
    h0 hp]
  simp only [twoSidedAxialMul, coordDeriv_zero, Pi.zero_apply]
  module

/-- **[PS12, p. 4]: `∂ₓ(C Pₖ,ₗ x) = (−1)ˡ(2l − m) C Pₖ,ₗ + (∂ᵣC/r) x Pₖ,ₗ x`** on `Ξ*`. -/
theorem smoothCKSpatialDirac_twoSidedAxialMul_C (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {C : (Fin 2 → ℝ) → ℝ} (hC : ContDiffOn ℝ 1 C Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 0 C 0 P))
      (twoSidedAxialMul m (fun t => (-1) ^ l * (2 * l - m : ℝ) * C t) 0 0
        (fun t => 1 / t 1 * coordDeriv 1 C t) P)
      (radialAxialDomain m Ξ) := fun p hp => by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothCKSpatialDirac_twoSidedAxialMul hΞ hpos hP h0 h0 hC
    h0 hp]
  simp only [twoSidedAxialMul, coordDeriv_zero, Pi.zero_apply]
  match_scalars <;> ring

/-- **[PS12, p. 4]: `∂ₓ(D x Pₖ,ₗ x) = (−1)^{l+1}(2l − m) D x Pₖ,ₗ
− ((2k + m + 2)D + r∂ᵣD) Pₖ,ₗ x`** on `Ξ*`. -/
theorem smoothCKSpatialDirac_twoSidedAxialMul_D (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {D : (Fin 2 → ℝ) → ℝ} (hD : ContDiffOn ℝ 1 D Ξ) :
    EqOn (smoothCKSpatialDirac (twoSidedAxialMul m 0 0 0 D P))
      (twoSidedAxialMul m 0 (fun t => (-1) ^ (l + 1) * (2 * l - m : ℝ) * D t)
        (fun t => -((2 * k + m + 2 : ℝ) * D t + t 1 * coordDeriv 1 D t)) 0 P)
      (radialAxialDomain m Ξ) := fun p hp => by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothCKSpatialDirac_twoSidedAxialMul hΞ hpos hP h0 h0
    h0 hD hp]
  simp only [twoSidedAxialMul, coordDeriv_zero, Pi.zero_apply]
  match_scalars <;> ring

/-- **[PS12, p. 4]: `(A Pₖ,ₗ)∂ₓ = (∂ᵣA/r) Pₖ,ₗ x`** on `Ξ*`. -/
theorem smoothRightDirac_twoSidedAxialMul_A (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {A : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m A 0 0 0 P (p.1, x)) p.2 =
      twoSidedAxialMul m 0 0 (fun t => 1 / t 1 * coordDeriv 1 A t) 0 P p := by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothRightDirac_twoSidedAxialMul hΞ hpos hP hA h0 h0
    h0 hp]
  simp [twoSidedAxialMul]

/-- **[PS12, p. 4]: `(B x Pₖ,ₗ)∂ₓ = (−1)ˡ(2l − m) B Pₖ,ₗ + (∂ᵣB/r) x Pₖ,ₗ x`** on `Ξ*`. -/
theorem smoothRightDirac_twoSidedAxialMul_B (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {B : (Fin 2 → ℝ) → ℝ} (hB : ContDiffOn ℝ 1 B Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m 0 B 0 0 P (p.1, x)) p.2 =
      twoSidedAxialMul m (fun t => (-1) ^ l * (2 * l - m : ℝ) * B t) 0 0
        (fun t => 1 / t 1 * coordDeriv 1 B t) P p := by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothRightDirac_twoSidedAxialMul hΞ hpos hP h0 hB h0
    h0 hp]
  simp only [twoSidedAxialMul, coordDeriv_zero, Pi.zero_apply]
  match_scalars <;> ring

/-- **[PS12, p. 4]: `(C Pₖ,ₗ x)∂ₓ = −((2k + m)C + r∂ᵣC) Pₖ,ₗ`** on `Ξ*`. -/
theorem smoothRightDirac_twoSidedAxialMul_C (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {C : (Fin 2 → ℝ) → ℝ} (hC : ContDiffOn ℝ 1 C Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m 0 0 C 0 P (p.1, x)) p.2 =
      twoSidedAxialMul m (fun t => -((2 * k + m : ℝ) * C t + t 1 * coordDeriv 1 C t)) 0 0 0 P p := by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothRightDirac_twoSidedAxialMul hΞ hpos hP h0 h0 hC
    h0 hp]
  simp only [twoSidedAxialMul, coordDeriv_zero, Pi.zero_apply]
  module

/-- **[PS12, p. 4]: `(D x Pₖ,ₗ x)∂ₓ = −((2k + m + 2)D + r∂ᵣD) x Pₖ,ₗ
+ (−1)^{l+1}(2l − m) D Pₖ,ₗ x`** on `Ξ*`. -/
theorem smoothRightDirac_twoSidedAxialMul_D (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) {D : (Fin 2 → ℝ) → ℝ} (hD : ContDiffOn ℝ 1 D Ξ)
    {p : ℝ × EuclideanPoint m} (hp : p ∈ radialAxialDomain m Ξ) :
    smoothRightDirac (fun x => twoSidedAxialMul m 0 0 0 D P (p.1, x)) p.2 =
      twoSidedAxialMul m 0 (fun t => -((2 * k + m + 2 : ℝ) * D t + t 1 * coordDeriv 1 D t))
        (fun t => (-1) ^ (l + 1) * (2 * l - m : ℝ) * D t) 0 P p := by
  have h0 : ContDiffOn ℝ 1 (0 : (Fin 2 → ℝ) → ℝ) Ξ := contDiffOn_const
  rw [smoothRightDirac_twoSidedAxialMul hΞ hpos hP h0 h0
    h0 hD hp]
  simp only [twoSidedAxialMul, coordDeriv_zero, Pi.zero_apply]
  match_scalars <;> ring

end CliffordAnalysis
