/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.AxisFueter
public import CliffordAnalysis.Smooth.ParametricIntegral

/-!
# The Fueter–Funk–Hecke theorem

[PS15, §3]: on `ℝ^{p+q} = ℝᵖ ⊕ ℝ^q`, `p ≥ 3`, `q` odd, with `r = |x|`, `ρ = |y|`, `ω = x/r`,
`ν = y/ρ`, `Pₖ`, `Pℓ` homogeneous monogenic with values in the even subalgebras, and
`h = u + iv` holomorphic on an open `Ξ` of the upper half plane invariant under `(r, ρ) ↦ (rt, ρ)`,
`t ∈ [−1, 1]`:

`Ft[h, Pₖ, Pℓ] = (Δₓ + Δ_y)^{ℓ+(q−1)/2} [(A(r, ρ) − ων B(r, ρ)) Pₖ(x) Pℓ(y)]`
(`fueterFunkHecke`) is monogenic on `Ω = {(x, y) : (r, ρ) ∈ Ξ}`
(`smoothMonogenicOnNhd_fueterFunkHecke`), with

`A(r, ρ) = Cₖ(1)⁻¹ r⁻ᵏ ∫_{−1}^{1} u(rt, ρ) Cₖ(t) (1 − t²)^{(p−3)/2} dt` (7),
`B(r, ρ) = C_{k+1}(1)⁻¹ r⁻ᵏ ∫_{−1}^{1} v(rt, ρ) C_{k+1}(t) (1 − t²)^{(p−3)/2} dt` (8)

(`funkHeckeA`, `funkHeckeB`), `Cₖ = C_k^{(p−2)/2}`. The proof is the source's: the function is
`|S^{p−2}|⁻¹ ∫_{S^{p−1}} [(u(⟨x, t⟩, ρ) − tν v(⟨x, t⟩, ρ)) Pℓ(y)] Pₖ(t) dσ(t)` by the monogenic
Funk–Hecke formulas (`biaxialFunkHeckeMul_eq_integral`), the Laplacians and the Dirac operator
pass under the integral (`Smooth/ParametricIntegral.lean`), and each integrand is monogenic by
[PS15, Theorem 2] and Remark 1 (`Polyaxial/AxisFueter.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Complex MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {p q : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## The functions -/

/-- The first block `x` of `X = x + y`. -/
def firstBlockPart (q : ℕ) (X : EuclideanPoint (p + q)) : EuclideanPoint p :=
  fun i => X (Fin.castAdd q i)

/-- **`ω = x/|x|`**, in `Cl_{0,p+q}`. -/
def firstBlockUnit (q : ℕ) (X : EuclideanPoint (p + q)) : EuclideanCliffordAlgebra (p + q) :=
  (Real.sqrt (euclideanNormSq (firstBlockPart q X)))⁻¹ •
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X))

/-- **[PS15, (7)]**: `A(r, ρ) = Cₖ(1)⁻¹ r⁻ᵏ ∫_{−1}^{1} u(rt, ρ) Cₖ(t) (1 − t²)^{(p−3)/2} dt`,
`Cₖ = C_k^{(p−2)/2}`. -/
def funkHeckeA (p k : ℕ) (u : (Fin 2 → ℝ) → ℝ) (r ρ : ℝ) : ℝ :=
  ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval 1)⁻¹ * (r ^ k)⁻¹ *
    ∫ t in (-1 : ℝ)..1, u (radialPlanePoint (r * t) ρ) *
      (gegenbauerPolynomial (((p : ℝ) - 2) / 2) k).eval t * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)

/-- **[PS15, (8)]**:
`B(r, ρ) = C_{k+1}(1)⁻¹ r⁻ᵏ ∫_{−1}^{1} v(rt, ρ) C_{k+1}(t) (1 − t²)^{(p−3)/2} dt`.
-/
def funkHeckeB (p k : ℕ) (v : (Fin 2 → ℝ) → ℝ) (r ρ : ℝ) : ℝ :=
  ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval 1)⁻¹ * (r ^ k)⁻¹ *
    ∫ t in (-1 : ℝ)..1, v (radialPlanePoint (r * t) ρ) *
      (gegenbauerPolynomial (((p : ℝ) - 2) / 2) (k + 1)).eval t * (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2)

/-- **`(M(r, ρ) + ων N(r, ρ)) Pₖ(x) Pℓ(y)`**, the biaxial functions of [PS15, §3], for `Pₖ` with
values in `Cl_{0,p}` and `Pℓ` in `Cl_{0,q}`, embedded in `Cl_{0,p+q}` blockwise. -/
def biaxialMul (q : ℕ) (M N : ℝ → ℝ → ℝ) (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (X : EuclideanPoint (p + q)) :
    EuclideanCliffordAlgebra (p + q) :=
  (M (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) • 1 +
    N (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
      (Real.sqrt (euclideanNormSq (secondBlockPart p X))) •
        (firstBlockUnit q X * secondBlockUnit p X)) *
    firstBlockHom p q (Pk (firstBlockPart q X)) * secondBlockHom p q (Pl (secondBlockPart p X))

/-- **The Fueter–Funk–Hecke mapping** [PS15, Theorem 4]:
`Ft[h, Pₖ, Pℓ] = (Δₓ + Δ_y)^{ℓ+(q−1)/2} [(A(r, ρ) − ων B(r, ρ)) Pₖ(x) Pℓ(y)]`, `u + iv = h`. -/
def fueterFunkHecke (p q ℓ k : ℕ) (h : ℂ → ℂ) (Pk : CliffordPolynomial p)
    (Pl : CliffordPolynomial q) : EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
  smoothLaplacian^[ℓ + (q - 1) / 2]
    (biaxialMul q (funkHeckeA p k (holPlaneRe h)) (fun r ρ => -funkHeckeB p k (holPlaneIm h) r ρ)
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))

/-- **The domain** `Ω = {(x, y) : (|x|, |y|) ∈ Ξ}`. -/
def biaxialDomain (p q : ℕ) (Ξ : Set (Fin 2 → ℝ)) : Set (EuclideanPoint (p + q)) :=
  {X | radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)))
    (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ}

theorem isOpen_biaxialDomain {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) :
    IsOpen (biaxialDomain p q Ξ) := by
  refine hΞ.preimage (continuous_pi fun i => ?_)
  fin_cases i
  · exact Real.continuous_sqrt.comp ((contDiff_euclideanNormSq (k := 0)).continuous.comp
      (continuous_pi fun i => continuous_apply _))
  · exact Real.continuous_sqrt.comp ((contDiff_euclideanNormSq (k := 0)).continuous.comp
      (continuous_pi fun i => continuous_apply _))

/-! ## The algebra of the two blocks -/

theorem firstBlockHom_ι (v : EuclideanPoint p) :
    firstBlockHom p q (CliffordAlgebra.ι _ v) =
      CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) v) :=
  CliffordAlgebra.map_apply_ι _ _

/-- `y a = α(a) y` for `y` in the second block and `a` in the first. -/
theorem ι_secondBlock_mul_firstBlockHom (w : EuclideanPoint q) (a : EuclideanCliffordAlgebra p) :
    CliffordAlgebra.ι (euclideanQuadraticForm (p + q)) (coordExtend (Fin.natAddEmb p) w) *
        firstBlockHom p q a =
      firstBlockHom p q (CliffordAlgebra.involute a) *
        CliffordAlgebra.ι _ (coordExtend (Fin.natAddEmb p) w) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι v =>
      rw [CliffordAlgebra.involute_ι, map_neg, neg_mul, firstBlockHom_ι,
        ← neg_eq_iff_eq_neg.2 (ι_firstBlock_mul_ι_secondBlock v w)]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc, map_mul, map_mul]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, map_add, add_mul]

/-- **Even elements of the first block commute with the second block.** -/
theorem secondBlockHom_mul_firstBlockHom_of_involute_eq {a : EuclideanCliffordAlgebra p}
    (ha : CliffordAlgebra.involute a = a) (b : EuclideanCliffordAlgebra q) :
    secondBlockHom p q b * firstBlockHom p q a = firstBlockHom p q a * secondBlockHom p q b := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι w => rw [secondBlockHom_ι, ι_secondBlock_mul_firstBlockHom, ha]
  | mul b c hb hc => rw [map_mul, mul_assoc, hc, ← mul_assoc, hb, mul_assoc]
  | add b c hb hc => rw [map_add, add_mul, hb, hc, mul_add]

private theorem secondBlockUnit_mul_firstBlockHom_of_involute_eq {a : EuclideanCliffordAlgebra p}
    (ha : CliffordAlgebra.involute a = a) (X : EuclideanPoint (p + q)) :
    secondBlockUnit p X * firstBlockHom p q a = firstBlockHom p q a * secondBlockUnit p X := by
  rw [secondBlockUnit, smul_mul_assoc, secondBlockHom_mul_firstBlockHom_of_involute_eq ha,
    mul_smul_comm]

/-- An element of the even subalgebra is fixed by the grade involution. -/
theorem involute_eq_of_forall_mem_even {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (h : ∀ x, f x ∈ CliffordAlgebra.even (euclideanQuadraticForm n)) (x : EuclideanPoint n) :
    CliffordAlgebra.involute (f x) = f x :=
  CliffordAlgebra.involute_eq_of_mem_even (by rw [← CliffordAlgebra.even_toSubmodule]; exact h x)

/-- **Even elements of the first block commute with the second block**, membership form. -/
theorem secondBlockHom_mul_firstBlockHom_of_mem_even {a : EuclideanCliffordAlgebra p}
    (ha : a ∈ CliffordAlgebra.even (euclideanQuadraticForm p)) (b : EuclideanCliffordAlgebra q) :
    secondBlockHom p q b * firstBlockHom p q a = firstBlockHom p q a * secondBlockHom p q b :=
  secondBlockHom_mul_firstBlockHom_of_involute_eq
    (involute_eq_of_forall_mem_even (f := fun _ : EuclideanPoint p => a) (fun _ => ha) 0) b

/-! ## The integrand -/

/-- **The integrand** `[(u(⟨x, τ⟩, ρ) − τν v(⟨x, τ⟩, ρ)) Pℓ(y)] c Pₖ(τ)` of [PS15, proof of
Theorem 4], at `τ ∈ ℝᵖ`. -/
def fueterFunkHeckeKernel (q : ℕ) (u v : (Fin 2 → ℝ) → ℝ)
    (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (c : ℝ)
    (z : EuclideanPoint (p + q) × EuclideanPoint p) : EuclideanCliffordAlgebra (p + q) :=
  (u (radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
      (Real.sqrt (euclideanNormSq (secondBlockPart p z.1)))) • 1 -
    v (radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
      (Real.sqrt (euclideanNormSq (secondBlockPart p z.1)))) •
        (CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) z.2) * secondBlockUnit p z.1)) *
    secondBlockHom p q (Pl (secondBlockPart p z.1)) * (c • firstBlockHom p q (Pk z.2))

private theorem fueterFunkHeckeKernel_spherePoint (u v : (Fin 2 → ℝ) → ℝ)
    (Pk : EuclideanPoint p → EuclideanCliffordAlgebra p)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) (c : ℝ) (t : unitSphere p)
    (X : EuclideanPoint (p + q)) :
    fueterFunkHeckeKernel q u v Pk Pl c (X, spherePoint t) =
      axisMul t u v Pl X * (c • firstBlockHom p q (Pk (spherePoint t))) := by
  simp only [fueterFunkHeckeKernel, axisMul, axisProj_apply, axisVector]

/-- The open set `{(X, τ) : |y| > 0, (⟨x, τ⟩, |y|) ∈ Ξ}` where the integrand is smooth. -/
def fueterFunkHeckeKernelDomain (q : ℕ) (Ξ : Set (Fin 2 → ℝ)) :
    Set (EuclideanPoint (p + q) × EuclideanPoint p) :=
  {z | 0 < euclideanNormSq (secondBlockPart p z.1) ∧
      radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
      (Real.sqrt (euclideanNormSq (secondBlockPart p z.1))) ∈ Ξ}

private theorem contDiff_secondBlockPart :
    ContDiff ℝ ∞ fun z : EuclideanPoint (p + q) × EuclideanPoint p => secondBlockPart p z.1 :=
  (contDiff_pi.2 fun j => contDiff_apply ℝ (fun _ => ℝ) (Fin.natAdd p j)).comp contDiff_fst

private theorem contDiff_secondNormSq :
    ContDiff ℝ ∞ fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      euclideanNormSq (secondBlockPart p z.1) :=
  contDiff_euclideanNormSq.comp contDiff_secondBlockPart

private theorem contDiff_inner :
    ContDiff ℝ ∞ fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      ∑ i, z.2 i * z.1 (Fin.castAdd q i) :=
  ContDiff.sum fun i _ => ((contDiff_apply ℝ (fun _ => ℝ) i).comp contDiff_snd).mul
    ((contDiff_apply ℝ (fun _ => ℝ) _).comp contDiff_fst)

private theorem contDiffOn_planePoint :
    ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
        (Real.sqrt (euclideanNormSq (secondBlockPart p z.1))))
      {z | 0 < euclideanNormSq (secondBlockPart p z.1)} := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_inner.contDiffOn
  · intro z hz
    exact ((Real.contDiffAt_sqrt (ne_of_gt hz)).comp z
      contDiff_secondNormSq.contDiffAt).contDiffWithinAt

private theorem isOpen_fueterFunkHeckeKernelDomain {Ξ : Set (Fin 2 → ℝ)} (hΞ : IsOpen Ξ) :
    IsOpen (fueterFunkHeckeKernelDomain (p := p) q Ξ) := by
  have h0 : IsOpen {z : EuclideanPoint (p + q) × EuclideanPoint p |
      0 < euclideanNormSq (secondBlockPart p z.1)} :=
    isOpen_lt continuous_const contDiff_secondNormSq.continuous
  exact contDiffOn_planePoint.continuousOn.isOpen_inter_preimage h0 hΞ

private theorem contDiff_coord_algHom {m m' : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : EuclideanCliffordAlgebra m →ₐ[ℝ] EuclideanCliffordAlgebra m')
    {f : E → EuclideanCliffordAlgebra m} {s : Set E}
    (hf : ContDiffOn ℝ ∞ (fun z => 𝔈 m (f z)) s) :
    ContDiffOn ℝ ∞ (fun z => 𝔈 m' (L (f z))) s := by
  set L' : EuclideanCliffordCoordinates m →L[ℝ] EuclideanCliffordCoordinates m' :=
    LinearMap.toContinuousLinearMap ((𝔈 m').toLinearMap ∘ₗ L.toLinearMap ∘ₗ (𝔈 m).symm.toLinearMap)
  refine (L'.contDiff.comp_contDiffOn hf).congr fun z _ => ?_
  simp [L']

private theorem contDiff_coord_smul {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {f : E → EuclideanCliffordAlgebra m} {s : Set E}
    (hg : ContDiffOn ℝ ∞ g s) (hf : ContDiffOn ℝ ∞ (fun z => 𝔈 m (f z)) s) :
    ContDiffOn ℝ ∞ (fun z => 𝔈 m (g z • f z)) s :=
  (hg.smul hf).congr fun z _ => by simp

/-- **The integrand is smooth** in `(X, τ)` where `|y| > 0` and `(⟨x, τ⟩, |y|) ∈ Ξ`. -/
theorem contDiffOn_fueterFunkHeckeKernel {Ξ : Set (Fin 2 → ℝ)} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    {Pk : EuclideanPoint p → EuclideanCliffordAlgebra p} (hPk : CliffordSmooth Pk)
    {Pl : EuclideanPoint q → EuclideanCliffordAlgebra q} (hPl : CliffordSmooth Pl) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun z => 𝔈 (p + q) (fueterFunkHeckeKernel q u v Pk Pl c z))
      (fueterFunkHeckeKernelDomain q Ξ) := by
  set W := fueterFunkHeckeKernelDomain (p := p) q Ξ
  have hW0 : W ⊆ {z | 0 < euclideanNormSq (secondBlockPart p z.1)} := fun z hz => hz.1
  have hpt := contDiffOn_planePoint (p := p) (q := q)
  have hU : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      u (radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
        (Real.sqrt (euclideanNormSq (secondBlockPart p z.1))))) W :=
    hu.comp (hpt.mono hW0) fun z hz => hz.2
  have hV : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      v (radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
        (Real.sqrt (euclideanNormSq (secondBlockPart p z.1))))) W :=
    hv.comp (hpt.mono hW0) fun z hz => hz.2
  have hι : ∀ m : ℕ, ContDiff ℝ ∞ fun w : EuclideanPoint m => 𝔈 m (CliffordAlgebra.ι _ w) :=
    fun m => (LinearMap.toContinuousLinearMap ((𝔈 m).toLinearMap ∘ₗ
      CliffordAlgebra.ι (euclideanQuadraticForm m))).contDiff
  have hT : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      𝔈 (p + q) (CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) z.2))) W :=
    ((hι (p + q)).comp ((LinearMap.toContinuousLinearMap
      (coordExtend (Fin.castAddEmb q))).contDiff.comp contDiff_snd)).contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      𝔈 (p + q) (secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p z.1)))) W :=
    contDiff_coord_algHom _ ((hι q).comp contDiff_secondBlockPart).contDiffOn
  have hρinv : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      (Real.sqrt (euclideanNormSq (secondBlockPart p z.1)))⁻¹) W := by
    intro z hz
    refine (((Real.contDiffAt_sqrt (ne_of_gt hz.1)).comp z
      contDiff_secondNormSq.contDiffAt).inv ?_).contDiffWithinAt
    exact (Real.sqrt_pos.2 hz.1).ne'
  have hν : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      𝔈 (p + q) (secondBlockUnit p z.1)) W := contDiff_coord_smul hρinv hy
  have hA : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      𝔈 (p + q) (u (radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
          (Real.sqrt (euclideanNormSq (secondBlockPart p z.1)))) • 1 -
        v (radialPlanePoint (∑ i, z.2 i * z.1 (Fin.castAdd q i))
          (Real.sqrt (euclideanNormSq (secondBlockPart p z.1)))) •
          (CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) z.2)
              * secondBlockUnit p z.1))) W := by
    simp only [map_sub]
    exact (contDiff_coord_smul hU contDiffOn_const).sub
      (contDiff_coord_smul hV (contDiffOn_euclideanCliffordCoordinateEquiv_mul hT hν))
  have hB : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      𝔈 (p + q) (secondBlockHom p q (Pl (secondBlockPart p z.1)))) W := by
    exact contDiff_coord_algHom _ (hPl.comp contDiff_secondBlockPart).contDiffOn
  have hC : ContDiffOn ℝ ∞ (fun z : EuclideanPoint (p + q) × EuclideanPoint p =>
      𝔈 (p + q) (c • firstBlockHom p q (Pk z.2))) W :=
    contDiff_coord_smul contDiffOn_const
        (contDiff_coord_algHom _ (hPk.comp contDiff_snd).contDiffOn)
  exact contDiffOn_euclideanCliffordCoordinateEquiv_mul
    (contDiffOn_euclideanCliffordCoordinateEquiv_mul hA hB) hC

/-! ## The coefficients `A`, `B` as Funk–Hecke constants -/

private theorem gegenbauer_integral_eq_funkHeckeCoefficient (hp : 3 ≤ p) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc (-1) 1)) (j : ℕ) :
    ((gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval 1)⁻¹ *
        ∫ t in (-1 : ℝ)..1, F t * (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval t *
          (1 - t ^ 2) ^ (((p : ℝ) - 3) / 2) =
      ((sphereMeasure (p - 1)).real univ)⁻¹ * funkHeckeCoefficient p j F := by
  have hσ : (sphereMeasure (p - 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (by omega)).ne'
  have hC : (gegenbauerPolynomial (((p : ℝ) - 2) / 2) j).eval 1 ≠ 0 :=
    (gegenbauerPolynomial_eval_one_pos hp j).ne'
  rw [funkHeckeCoefficient_eq_intervalIntegral_of_continuousOn hp hF j, ← mul_assoc,
    inv_mul_cancel₀ hσ, one_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  field_simp

/-- **`A(r, ρ) rᵏ = |S^{p−2}|⁻¹ λₖ(u(r ·, ρ))`** for `r ≠ 0` or `k = 0`. -/
private theorem funkHeckeA_mul_pow (hp : 3 ≤ p) {k : ℕ} {u : (Fin 2 → ℝ) → ℝ} {r ρ : ℝ}
    (hrk : r ^ k ≠ 0) (hF : ContinuousOn (fun a => u (radialPlanePoint (r * a) ρ)) (Icc (-1) 1)) :
    funkHeckeA p k u r ρ * r ^ k =
      ((sphereMeasure (p - 1)).real univ)⁻¹ * funkHeckeCoefficient p k fun a =>
          u (radialPlanePoint (r * a) ρ) := by
  rw [← gegenbauer_integral_eq_funkHeckeCoefficient hp hF, funkHeckeA]
  field_simp

/-- **`B(r, ρ) rᵏ = |S^{p−2}|⁻¹ λ_{k+1}(v(r ·, ρ))`** for `r ≠ 0` or `k = 0`. -/
private theorem funkHeckeB_mul_pow (hp : 3 ≤ p) {k : ℕ} {v : (Fin 2 → ℝ) → ℝ} {r ρ : ℝ}
    (hrk : r ^ k ≠ 0) (hF : ContinuousOn (fun a => v (radialPlanePoint (r * a) ρ)) (Icc (-1) 1)) :
    funkHeckeB p k v r ρ * r ^ k =
      ((sphereMeasure (p - 1)).real univ)⁻¹ * funkHeckeCoefficient p (k + 1) fun a =>
          v (radialPlanePoint (r * a) ρ) := by
  rw [← gegenbauer_integral_eq_funkHeckeCoefficient hp hF, funkHeckeB]
  field_simp

/-- `λⱼ` of a constant vanishes for `j ≥ 1`. -/
private theorem funkHeckeCoefficient_const {j : ℕ} (hj : 0 < j) (c : ℝ) :
    funkHeckeCoefficient p j (fun _ => c) = 0 := by
  have h := funkHeckeCoefficient_const_mul (n := p) c (fun t => t ^ 0) j
  simp only [pow_zero, mul_one] at h
  have h0 := funkHeckeCoefficient_pow_eq_zero (n := p) (b := 0) hj
  simp only [pow_zero] at h0
  rw [h, h0, mul_zero]

/-! ## The integral formula -/

/-- Every `x ∈ ℝᵖ` is `|x| η` with `η ∈ S^{p−1}`. -/
private theorem exists_eq_sqrt_smul_spherePoint (hp : 0 < p) (x : EuclideanPoint p) :
    ∃ η : unitSphere p, x = Real.sqrt (euclideanNormSq x) • spherePoint η := by
  obtain ⟨r, η, hx⟩ := exists_eq_smul_spherePoint hp x
  have hn : euclideanNormSq x = r ^ 2 := by
    rw [hx, spherePoint, euclideanNormSq_smul_euclideanSpaceEquiv]
  rcases le_or_gt 0 r with hr | hr
  · exact ⟨η, by rw [hn, Real.sqrt_sq hr, hx]⟩
  · refine ⟨⟨-η.1, by simp⟩, ?_⟩
    rw [hn, Real.sqrt_sq_eq_abs, abs_of_neg hr, hx]
    ext i
    simp [spherePoint]

/-- The integral of `Λ(g₁, g₂)` for a real-linear `Λ` is `Λ` of the integrals. -/
private theorem cliffordParamIntegral_linear
    (Λ : EuclideanCliffordAlgebra p × EuclideanCliffordAlgebra p →ₗ[ℝ]
      EuclideanCliffordAlgebra (p + q)) {g₁ g₂ : unitSphere p → EuclideanCliffordAlgebra p}
    (h₁ : Continuous (sphereCoordinates g₁)) (h₂ : Continuous (sphereCoordinates g₂)) :
    cliffordParamIntegral (sphereMeasure p) (fun t => Λ (g₁ t, g₂ t)) =
      Λ (sphereIntegral g₁, sphereIntegral g₂) := by
  set Λc : EuclideanCliffordCoordinates p × EuclideanCliffordCoordinates p →L[ℝ]
      EuclideanCliffordCoordinates (p + q) :=
    LinearMap.toContinuousLinearMap ((𝔈 (p + q)).toLinearMap ∘ₗ Λ ∘ₗ
      (LinearMap.prodMap (𝔈 p).symm.toLinearMap (𝔈 p).symm.toLinearMap))
  have hΛ : ∀ a b, 𝔈 (p + q) (Λ (a, b)) = Λc (𝔈 p a, 𝔈 p b) := fun a b => by simp [Λc]
  have hi : Integrable (fun t => (sphereCoordinates g₁ t, sphereCoordinates g₂ t))
      (sphereMeasure p) :=
    (integrable_sphereCoordinates h₁).prodMk (integrable_sphereCoordinates h₂)
  apply (𝔈 (p + q)).injective
  rw [cliffordParamIntegral, LinearEquiv.apply_symm_apply, hΛ]
  simp only [hΛ]
  rw [show (fun t => Λc (𝔈 p (g₁ t), 𝔈 p (g₂ t))) =
      fun t => Λc (sphereCoordinates g₁ t, sphereCoordinates g₂ t) from rfl,
    Λc.integral_comp_comm hi, integral_pair (integrable_sphereCoordinates h₁)
      (integrable_sphereCoordinates h₂), ← euclideanCliffordCoordinateEquiv_sphereIntegral,
    ← euclideanCliffordCoordinateEquiv_sphereIntegral]

/-! ## The Clifford algebra of `x`, `y` -/

theorem firstBlockHom_eq_zero {X : EuclideanPoint (p + q)}
    (hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = 0) :
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) = 0 := by
  rw [Real.sqrt_eq_zero (euclideanNormSq_nonneg _), euclideanNormSq_eq_zero_iff] at hr
  rw [hr, map_zero, map_zero]

/-- `(r c) ων = (c/ρ) x y`. -/
theorem smul_firstBlockUnit_mul (X : EuclideanPoint (p + q)) (c : ℝ) :
    (Real.sqrt (euclideanNormSq (firstBlockPart q X)) * c) •
        (firstBlockUnit q X * secondBlockUnit p X) =
      (c * (Real.sqrt (euclideanNormSq (secondBlockPart p X)))⁻¹) •
        (firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) *
          secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X))) := by
  rw [firstBlockUnit, secondBlockUnit, smul_mul_smul_comm, smul_smul]
  rcases eq_or_ne (Real.sqrt (euclideanNormSq (firstBlockPart q X))) 0 with hr | hr
  · rw [firstBlockHom_eq_zero hr]
    simp
  · congr 1
    field_simp

/-- `x² = −r²`. -/
theorem firstBlockHom_mul_self (X : EuclideanPoint (p + q)) :
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) *
        firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) =
      (-Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ 2) • 1 := by
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, euclideanQuadraticForm_apply,
    Real.sq_sqrt (euclideanNormSq_nonneg _), Algebra.algebraMap_eq_smul_one]

/-- `y² = −ρ²`. -/
theorem secondBlockHom_mul_self (X : EuclideanPoint (p + q)) :
    secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) *
        secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) =
      (-Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ 2) • 1 := by
  rw [← map_mul, CliffordAlgebra.ι_sq_scalar, AlgHom.commutes, euclideanQuadraticForm_apply,
    Real.sq_sqrt (euclideanNormSq_nonneg _), Algebra.algebraMap_eq_smul_one]

theorem firstBlockHom_sq (X : EuclideanPoint (p + q)) :
    firstBlockHom p q (CliffordAlgebra.ι _ (firstBlockPart q X)) ^ 2 =
      (-Real.sqrt (euclideanNormSq (firstBlockPart q X)) ^ 2) • 1 := by
  rw [sq, firstBlockHom_mul_self]

theorem secondBlockHom_sq (X : EuclideanPoint (p + q)) :
    secondBlockHom p q (CliffordAlgebra.ι _ (secondBlockPart p X)) ^ 2 =
      (-Real.sqrt (euclideanNormSq (secondBlockPart p X)) ^ 2) • 1 := by
  rw [sq, secondBlockHom_mul_self]

theorem firstBlockHom_realize_eq_zero {k : ℕ} {P : CliffordPolynomial p}
    (hP : P ∈ homogeneousMonogenicSubmodule p (k + 1)) {X : EuclideanPoint (p + q)}
    (hr : Real.sqrt (euclideanNormSq (firstBlockPart q X)) = 0) :
    firstBlockHom p q (cliffordPolynomialRealize p P (firstBlockPart q X)) = 0 := by
  rw [Real.sqrt_eq_zero (euclideanNormSq_nonneg _), euclideanNormSq_eq_zero_iff] at hr
  rw [hr, show (0 : EuclideanPoint p) = (0 : ℝ) • (0 : EuclideanPoint p) by simp,
    cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 hP).1]
  simp

section Identity

variable {Ξ : Set (Fin 2 → ℝ)}
  (hinv : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ)

include hinv in
private theorem mem_of_mem_biaxialDomain {X : EuclideanPoint (p + q)} (hX : X ∈ biaxialDomain p q Ξ)
    (η t : unitSphere p) :
    radialPlanePoint (Real.sqrt (euclideanNormSq (firstBlockPart q X)) *
      inner ℝ (t : EuclideanSpace ℝ (Fin p)) η)
        (Real.sqrt (euclideanNormSq (secondBlockPart p X))) ∈ Ξ := by
  have := hinv _ hX _ (inner_unitSphere_mem_Icc t η)
  simpa [mul_comm] using this

private theorem sum_spherePoint_mul {X : EuclideanPoint (p + q)} {η : unitSphere p}
    (hη : firstBlockPart q X = Real.sqrt (euclideanNormSq (firstBlockPart q X)) • spherePoint η)
    (t : unitSphere p) :
    ∑ i, spherePoint t i * X (Fin.castAdd q i) =
      Real.sqrt (euclideanNormSq (firstBlockPart q X))
          * inner ℝ (t : EuclideanSpace ℝ (Fin p)) η := by
  have h : ∀ i, X (Fin.castAdd q i) =
      Real.sqrt (euclideanNormSq (firstBlockPart q X)) * spherePoint η i := fun i => by
    have := congrFun hη i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact this
  simp only [h]
  rw [← spherePoint_dotProduct_spherePoint η t, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **[PS15, proof of Theorem 4], the Funk–Hecke step**: on `Ω`, for `Pₖ` with even values,
`(A − ωνB) Pₖ(x) Pℓ(y) = |S^{p−2}|⁻¹ ∫_{S^{p−1}} [(u(⟨x, t⟩, ρ) − tν v(⟨x, t⟩, ρ)) Pℓ(y)] Pₖ(t) dσ(t)`:
`I₁ = Pₖ(ω) |S^{p−2}| Cₖ(1)⁻¹ ∫ u(rt, ρ) Cₖ(t)(1 − t²)^{(p−3)/2} dt` and the same for `I₂` with
`ωPₖ(ω)`, `v` and `C_{k+1}`. -/
theorem biaxialMul_eq_cliffordParamIntegral (hp : 3 ≤ p) {Ξ : Set (Fin 2 → ℝ)}
    (hinv : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ)
    {u v : (Fin 2 → ℝ) → ℝ} (hu : ContinuousOn u Ξ) (hv : ContinuousOn v Ξ) {k : ℕ}
    {Pk : CliffordPolynomial p} (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize p Pk x) =
      cliffordPolynomialRealize p Pk x)
    (Pl : EuclideanPoint q → EuclideanCliffordAlgebra q) {X : EuclideanPoint (p + q)}
    (hX : X ∈ biaxialDomain p q Ξ) :
    biaxialMul q (funkHeckeA p k u) (fun r ρ => -funkHeckeB p k v r ρ)
        (cliffordPolynomialRealize p Pk) Pl X =
      cliffordParamIntegral (sphereMeasure p) fun t => fueterFunkHeckeKernel q u v
        (cliffordPolynomialRealize p Pk) Pl ((sphereMeasure (p - 1)).real univ)⁻¹
          (X, spherePoint t) := by
  obtain ⟨η, hη⟩ := exists_eq_sqrt_smul_spherePoint (by omega) (firstBlockPart q X)
  have hmem := mem_of_mem_biaxialDomain hinv hX η
  set r := Real.sqrt (euclideanNormSq (firstBlockPart q X)) with hr
  set ρ := Real.sqrt (euclideanNormSq (secondBlockPart p X)) with hρ
  set σ := (sphereMeasure (p - 1)).real univ
  set C1 := secondBlockHom p q (Pl (secondBlockPart p X))
  set ν := secondBlockUnit p X
  set Fu : ℝ → ℝ := fun a => u (radialPlanePoint (r * a) ρ) with hFu_def
  set Fv : ℝ → ℝ := fun a => v (radialPlanePoint (r * a) ρ) with hFv_def
  have hcont : ContinuousOn (fun a : ℝ => radialPlanePoint (r * a) ρ) (Icc (-1) 1) :=
    (continuous_pi fun i => by fin_cases i <;> fun_prop).continuousOn
  have hmaps : MapsTo (fun a : ℝ => radialPlanePoint (r * a) ρ) (Icc (-1) 1) Ξ := fun a ha => by
    have := hinv _ hX a ha; simpa [mul_comm] using this
  have hFu : ContinuousOn Fu (Icc (-1) 1) := hu.comp hcont hmaps
  have hFv : ContinuousOn Fv (Icc (-1) 1) := hv.comp hcont hmaps
  have hin : Continuous fun t : unitSphere p => inner ℝ (t : EuclideanSpace ℝ (Fin p)) η :=
    continuous_subtype_val.inner continuous_const
  have hgu : Continuous fun t : unitSphere p => Fu (inner ℝ (t : EuclideanSpace ℝ (Fin p)) η) :=
    hFu.comp_continuous hin fun t => inner_unitSphere_mem_Icc t η
  have hgv : Continuous fun t : unitSphere p => Fv (inner ℝ (t : EuclideanSpace ℝ (Fin p)) η) :=
    hFv.comp_continuous hin fun t => inner_unitSphere_mem_Icc t η
  have hposn : ∀ t : unitSphere p, CliffordAlgebra.ι (euclideanQuadraticForm p)
      (euclideanSpaceEquiv p t) * sphereRestrict p Pk t =
        sphereRestrict p (polynomialPosition Pk) t := fun t => by
    simp only [sphereRestrict_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition]
  -- the linear map `Λ(a, b) = σ⁻¹ (a C₁ − b ν C₁)`
  set Λ : EuclideanCliffordAlgebra p × EuclideanCliffordAlgebra p →ₗ[ℝ]
      EuclideanCliffordAlgebra (p + q) :=
    σ⁻¹ • ((LinearMap.mulRight ℝ C1 ∘ₗ (firstBlockHom p q).toLinearMap ∘ₗ LinearMap.fst ℝ _ _) -
      (LinearMap.mulRight ℝ (ν * C1) ∘ₗ (firstBlockHom p q).toLinearMap ∘ₗ LinearMap.snd ℝ _ _))
  have hΛ : ∀ a b, Λ (a, b) = σ⁻¹ • (firstBlockHom p q a * C1 - firstBlockHom p q b * (ν * C1)) :=
    fun a b => rfl
  -- the integrand
  have hker : ∀ t : unitSphere p, fueterFunkHeckeKernel q u v (cliffordPolynomialRealize p Pk) Pl
      σ⁻¹ (X, spherePoint t) = Λ (Fu (inner ℝ (t : EuclideanSpace ℝ (Fin p)) η) •
        sphereRestrict p Pk t, Fv (inner ℝ (t : EuclideanSpace ℝ (Fin p)) η) •
          (CliffordAlgebra.ι (euclideanQuadraticForm p) (euclideanSpaceEquiv p t) *
            sphereRestrict p Pk t)) := fun t => by
    have hev' := hev (spherePoint t)
    have hc1 : C1 * firstBlockHom p q (cliffordPolynomialRealize p Pk (spherePoint t)) =
        firstBlockHom p q (cliffordPolynomialRealize p Pk (spherePoint t)) * C1 :=
      secondBlockHom_mul_firstBlockHom_of_involute_eq hev' _
    have hν := secondBlockUnit_mul_firstBlockHom_of_involute_eq hev' X
    rw [hΛ, fueterFunkHeckeKernel, sum_spherePoint_mul hη t]
    simp only [sphereRestrict_apply, map_smul, map_mul, firstBlockHom_ι]
    change (Fu _ • 1 - Fv _ • _) * C1 * _ = _
    rw [← firstBlockHom_ι]
    simp only [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, smul_smul]
    have e2 : firstBlockHom p q (CliffordAlgebra.ι _ (spherePoint t)) * secondBlockUnit p X * C1 *
        firstBlockHom p q (cliffordPolynomialRealize p Pk (spherePoint t)) =
        CliffordAlgebra.ι _ (coordExtend (Fin.castAddEmb q) (spherePoint t)) *
          firstBlockHom p q (cliffordPolynomialRealize p Pk (spherePoint t)) * (ν * C1) := by
      simp only [mul_assoc]
      rw [hc1, ← mul_assoc (secondBlockUnit p X), hν, mul_assoc, firstBlockHom_ι]
    rw [hc1, e2]
    rfl
  -- the Funk–Hecke formulas
  have hI : (cliffordParamIntegral (sphereMeasure p) fun t => fueterFunkHeckeKernel q u v
      (cliffordPolynomialRealize p Pk) Pl σ⁻¹ (X, spherePoint t)) =
      σ⁻¹ • (funkHeckeCoefficient p k Fu • firstBlockHom p q (sphereRestrict p Pk η) * C1 -
        funkHeckeCoefficient p (k + 1) Fv • firstBlockHom p q (CliffordAlgebra.ι _
          (euclideanSpaceEquiv p η) * sphereRestrict p Pk η) * (ν * C1)) := by
    simp only [hker]
    rw [cliffordParamIntegral_linear Λ (continuous_sphereCoordinates_smul_sphereRestrict hgu Pk)
      (by simp only [hposn]; exact continuous_sphereCoordinates_smul_sphereRestrict hgv _),
      sphereIntegral_comp_inner_smul_of_mem_homogeneousMonogenic hFu hPk η,
      sphereIntegral_comp_inner_smul_position_of_mem_homogeneousMonogenic hFv hPk η, hΛ, map_smul,
      map_smul, smul_mul_assoc, smul_mul_assoc]
  rw [hI]
  -- the left-hand side
  have hPx : cliffordPolynomialRealize p Pk (firstBlockPart q X) =
      r ^ k • sphereRestrict p Pk η := by
    rw [hη, cliffordPolynomialRealize_smul_of_mem_homogeneous
      ((mem_homogeneousMonogenicSubmodule _).1 hPk).1]
    rfl
  have hν := secondBlockUnit_mul_firstBlockHom_of_involute_eq (hev (spherePoint η)) X
  simp only [biaxialMul, hPx, map_smul]
  rcases eq_or_ne r 0 with h0 | h0
  · -- `x = 0`
    have hω : firstBlockUnit q X = 0 := by
      simp only [firstBlockUnit, ← hr, h0, inv_zero, zero_smul]
    have hFv0 : funkHeckeCoefficient p (k + 1) Fv = 0 := by
      rw [show Fv = fun _ => v (radialPlanePoint 0 ρ) by funext a; simp [hFv_def, h0]]
      exact funkHeckeCoefficient_const (Nat.succ_pos k) _
    rw [hω, zero_mul, smul_zero, add_zero, hFv0, zero_smul, zero_mul, sub_zero]
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      have hA := funkHeckeA_mul_pow hp (k := 0) (by simp) hFu
      simp only [pow_zero, mul_one, one_smul] at hA ⊢
      rw [← hr, ← hρ, hA]
      simp only [smul_mul_assoc, one_mul, smul_smul]
      rfl
    · have hFu0 : funkHeckeCoefficient p k Fu = 0 := by
        rw [show Fu = fun _ => u (radialPlanePoint 0 ρ) by funext a; simp [hFu_def, h0]]
        exact funkHeckeCoefficient_const hk _
      rw [hFu0, h0, zero_pow hk.ne']
      simp
  · -- `x ≠ 0`: `ω = η`
    have hrk : r ^ k ≠ 0 := pow_ne_zero _ h0
    have hω : firstBlockUnit q X = firstBlockHom p q (CliffordAlgebra.ι _ (spherePoint η)) := by
      rw [firstBlockUnit, ← hr, hη, map_smul, map_smul, smul_smul, inv_mul_cancel₀ h0, one_smul]
    have hA := funkHeckeA_mul_pow hp hrk hFu
    have hB := funkHeckeB_mul_pow hp hrk hFv
    rw [hω, ← hr, ← hρ]
    have hνQ : ν * (firstBlockHom p q (sphereRestrict p Pk η) * C1) =
        firstBlockHom p q (sphereRestrict p Pk η) * (ν * C1) := by
      rw [← mul_assoc, show ν * firstBlockHom p q (sphereRestrict p Pk η) =
        firstBlockHom p q (sphereRestrict p Pk η) * ν from hν, mul_assoc]
    have e : (funkHeckeA p k u r ρ • 1 + -funkHeckeB p k v r ρ •
          (firstBlockHom p q (CliffordAlgebra.ι _ (spherePoint η)) * secondBlockUnit p X)) *
          r ^ k • firstBlockHom p q (sphereRestrict p Pk η) * C1 =
        (funkHeckeA p k u r ρ * r ^ k) • (firstBlockHom p q (sphereRestrict p Pk η) * C1) -
          (funkHeckeB p k v r ρ * r ^ k)
              • (firstBlockHom p q (CliffordAlgebra.ι _ (spherePoint η)) *
            (firstBlockHom p q (sphereRestrict p Pk η) * (ν * C1))) := by
      simp only [add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
      rw [show secondBlockUnit p X * (firstBlockHom p q (sphereRestrict p Pk η) * C1) =
        firstBlockHom p q (sphereRestrict p Pk η) * (ν * C1) from hνQ]
      module
    rw [e, hA, hB]
    simp only [map_mul, smul_mul_assoc, mul_assoc, spherePoint]
    module

end Identity

/-! ## [PS15, Theorem 4] -/

/-- The invariance of `Ξ ⊂ ℂ` under `(r, ρ) ↦ (rt, ρ)`, read in the plane. -/
private theorem planeInvariant {Ξc : Set ℂ}
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξc) :
    ∀ s ∈ planeToC ⁻¹' Ξc, ∀ a ∈ Icc (-1 : ℝ) 1,
        radialPlanePoint (a * s 0) (s 1) ∈ planeToC ⁻¹' Ξc :=
  fun s hs a ha => by
    have := hinv _ hs a ha
    simpa [planeToC] using this

private theorem planePos {Ξc : Set ℂ} (hΞc : ∀ z ∈ Ξc, 0 < z.im) :
    ∀ s ∈ planeToC ⁻¹' Ξc, 0 < s 1 := fun s hs => by simpa [planeToC] using hΞc _ hs

private theorem mem_kernelDomain {Ξ : Set (Fin 2 → ℝ)} (hpos : ∀ s ∈ Ξ, 0 < s 1)
    (hinv : ∀ s ∈ Ξ, ∀ a ∈ Icc (-1 : ℝ) 1, radialPlanePoint (a * s 0) (s 1) ∈ Ξ)
    {X : EuclideanPoint (p + q)} (hX : X ∈ biaxialDomain p q Ξ) (hp : 0 < p) (t : unitSphere p) :
    (X, spherePoint t) ∈ fueterFunkHeckeKernelDomain q Ξ ∧ X ∈ axisDomain q t Ξ := by
  obtain ⟨η, hη⟩ := exists_eq_sqrt_smul_spherePoint hp (firstBlockPart q X)
  have hmem := mem_of_mem_biaxialDomain hinv hX η t
  rw [← sum_spherePoint_mul hη t] at hmem
  have hy : 0 < euclideanNormSq (secondBlockPart p X) := by
    have := hpos _ hX
    simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    exact Real.sqrt_pos.1 this
  refine ⟨⟨hy, hmem⟩, ?_⟩
  show radialPlanePoint _ _ ∈ Ξ
  rw [axisProj_apply]
  exact hmem

/-- **[PS15, proof of Theorem 4]**: for `q = 2M + 1` and `h = u + iv` holomorphic on an open `Ξ` of
the upper half plane invariant under `(r, ρ) ↦ (rt, ρ)`, `t ∈ [−1, 1]`,
`(∂ₓ + ∂_y)(Δₓ + Δ_y)^{ℓ+(q−1)/2} I = 0` on `Ω` (and `(Δₓ + Δ_y)^{ℓ+(q−1)/2} I` is smooth there),
for `I(x, y) = ∫_{S^{p−1}} [(u(⟨x, t⟩, ρ) − tν v(⟨x, t⟩, ρ)) Pℓ(y)] c Pₖ(t) dσ(t)`: the operators
pass under the integral and each integrand is monogenic by [PS15, Theorem 2] and Remark 1. -/
theorem smoothMonogenicOnNhd_smoothLaplacian_iterate_fueterFunkHeckeIntegral (hp : 0 < p)
    {M ℓ : ℕ} (hqM : q = 2 * M + 1) {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) (Pk : CliffordPolynomial p)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) (c : ℝ) :
    SmoothMonogenicOnNhd (smoothLaplacian^[ℓ + (q - 1) / 2] fun X =>
      cliffordParamIntegral (sphereMeasure p) fun t => fueterFunkHeckeKernel q (holPlaneRe h)
        (holPlaneIm h) (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) c
          (X, spherePoint t)) (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have : CompactSpace (unitSphere p) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set Ξ := planeToC ⁻¹' Ξc
  have hΞ' : IsOpen Ξ := isOpen_preimage_planeToC hΞ
  have hpos := planePos hΞc
  have hinv' := planeInvariant hinv
  have hu := contDiffOn_holPlaneRe hΞ hh
  have hv := contDiffOn_holPlaneIm hΞ hh
  have hU : IsOpen (biaxialDomain p q Ξ) := isOpen_biaxialDomain hΞ'
  set F : unitSphere p → EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
    fun t X => fueterFunkHeckeKernel q (holPlaneRe h) (holPlaneIm h)
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) c (X, spherePoint t)
  have hker : IsSmoothKernelOn spherePoint (biaxialDomain p q Ξ) F :=
    ⟨_, _, isOpen_fueterFunkHeckeKernelDomain hΞ', contDiffOn_fueterFunkHeckeKernel hu hv
      (cliffordPolynomialRealize_smooth Pk) (cliffordPolynomialRealize_smooth Pl) c,
      fun X hX t => (mem_kernelDomain hpos hinv' hX hp t).1, fun _ _ _ => rfl⟩
  have hN : ℓ + (q - 1) / 2 = ℓ + M := by subst hqM; omega
  have hmono : ∀ t, ∀ X ∈ biaxialDomain p q Ξ,
      smoothDirac (smoothLaplacian^[ℓ + M] (F t)) X = 0 := fun t X hX => by
    have hF : F t = fun X => axisMul t (holPlaneRe h) (holPlaneIm h)
        (cliffordPolynomialRealize q Pl) X * (c • firstBlockHom p q
          (cliffordPolynomialRealize p Pk (spherePoint t))) := by
      funext X; exact fueterFunkHeckeKernel_spherePoint _ _ _ _ _ t X
    rw [hF]
    exact (smoothMonogenicOnNhd_smoothLaplacian_iterate_axisMul_mul_of_cauchyRiemann hΞ' hpos hqM
      hPl t hu hv (fun s hs => (holPlane_cauchyRiemann hΞ hh hs).1)
      (fun s hs => (holPlane_cauchyRiemann hΞ hh hs).2) _ X
      (mem_kernelDomain hpos hinv' hX hp t).2).2
  rw [hN]
  exact smoothMonogenicOnNhd_smoothLaplacian_iterate_cliffordParamIntegral
    (μ := sphereMeasure p) continuous_spherePoint hU hker (ℓ + M) hmono

/-- **[PS15, Theorem 4] (Fueter–Funk–Hecke theorem)**: for `p ≥ 3`, `q = 2M + 1` odd, `h = u + iv`
holomorphic on an open `Ξ` of the upper half plane invariant under `(r, ρ) ↦ (rt, ρ)`,
`t ∈ [−1, 1]`, `Pₖ` homogeneous monogenic of degree `k` in `ℝᵖ` with values in `Cl⁺_{0,p}` and `Pℓ`
homogeneous monogenic of degree `ℓ` in `ℝ^q`, `Ft[h, Pₖ, Pℓ]` is monogenic on
`Ω = {(x, y) : (r, ρ) ∈ Ξ}`. -/
theorem smoothMonogenicOnNhd_fueterFunkHecke (hp : 3 ≤ p) {M ℓ k : ℕ} (hqM : q = 2 * M + 1)
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize p Pk x) =
      cliffordPolynomialRealize p Pk x)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    SmoothMonogenicOnNhd (fueterFunkHecke p q ℓ k h Pk Pl)
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have hΞ' : IsOpen (planeToC ⁻¹' Ξc) := isOpen_preimage_planeToC hΞ
  have hU : IsOpen (biaxialDomain p q (planeToC ⁻¹' Ξc)) := isOpen_biaxialDomain hΞ'
  rw [fueterFunkHecke, smoothMonogenicOnNhd_congr hU (smoothLaplacian_iterate_eqOn_of_eqOn hU
    (fun X hX => biaxialMul_eq_cliffordParamIntegral hp (planeInvariant hinv)
      (contDiffOn_holPlaneRe hΞ hh).continuousOn (contDiffOn_holPlaneIm hΞ hh).continuousOn hPk hev
      _ hX) _)]
  exact smoothMonogenicOnNhd_smoothLaplacian_iterate_fueterFunkHeckeIntegral (by omega) hqM hΞ hΞc
    hinv hh Pk hPl _

/-- **The closed form of `Ft`** ([PS15, proof of Theorem 4 and Remark 2]): on `Ω`,
`Ft[h, Pₖ, Pℓ] = (A[𝒜] − ων B[ℬ]) Pₖ(x) Pℓ(y)` with `𝒜 = (2ℓ + q − 1)!! (ρ⁻¹∂_ρ)^{ℓ+M} u` and
`ℬ = (2ℓ + q − 1)!! (∂_ρ ρ⁻¹)^{ℓ+M} v` (`Polyaxial/AxisFueter.lean`), and `A[·]`, `B[·]` the
transforms (7), (8). -/
theorem fueterFunkHecke_eqOn (hp : 3 ≤ p) {M ℓ k : ℕ} (hqM : q = 2 * M + 1)
    {Ξc : Set ℂ} (hΞ : IsOpen Ξc) (hΞc : ∀ z ∈ Ξc, 0 < z.im)
    (hinv : ∀ z ∈ Ξc, ∀ a ∈ Icc (-1 : ℝ) 1, ((a * z.re : ℝ) : ℂ) + z.im * I ∈ Ξc)
    {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h Ξc) {Pk : CliffordPolynomial p}
    (hPk : Pk ∈ homogeneousMonogenicSubmodule p k)
    (hev : ∀ x, CliffordAlgebra.involute (cliffordPolynomialRealize p Pk x) =
      cliffordPolynomialRealize p Pk x)
    {Pl : CliffordPolynomial q} (hPl : Pl ∈ homogeneousMonogenicSubmodule q ℓ) :
    EqOn (fueterFunkHecke p q ℓ k h Pk Pl)
      (biaxialMul q (funkHeckeA p k fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
          (invCoordDeriv 1)^[ℓ + M] (holPlaneRe h) s)
        (fun r ρ => -funkHeckeB p k (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
          (derivInvCoord 1)^[ℓ + M] (holPlaneIm h) s) r ρ)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl))
      (biaxialDomain p q (planeToC ⁻¹' Ξc)) := by
  have : CompactSpace (unitSphere p) := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  set Ξ := planeToC ⁻¹' Ξc
  have hΞ' : IsOpen Ξ := isOpen_preimage_planeToC hΞ
  have hpos := planePos hΞc
  have hpos' : ∀ s ∈ Ξ, s 1 ≠ 0 := fun s hs => (hpos s hs).ne'
  have hinv' := planeInvariant hinv
  have hu := contDiffOn_holPlaneRe hΞ hh
  have hv := contDiffOn_holPlaneIm hΞ hh
  have hU : IsOpen (biaxialDomain p q Ξ) := isOpen_biaxialDomain hΞ'
  obtain ⟨hA, -⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ' hpos' hu (ℓ + M) 0
  obtain ⟨-, hB⟩ := contDiffOn_invCoordDeriv_iterate_planarLaplacian_iterate hΞ' hpos' hv (ℓ + M) 0
  simp only [Function.iterate_zero, id_eq] at hA hB
  have hA' : ContDiffOn ℝ ∞ (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
      (invCoordDeriv 1)^[ℓ + M] (holPlaneRe h) s) Ξ := contDiffOn_const.mul hA
  have hB' : ContDiffOn ℝ ∞ (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
      (derivInvCoord 1)^[ℓ + M] (holPlaneIm h) s) Ξ := contDiffOn_const.mul hB
  set σ := (sphereMeasure (p - 1)).real univ
  set F : unitSphere p → EuclideanPoint (p + q) → EuclideanCliffordAlgebra (p + q) :=
    fun t X => fueterFunkHeckeKernel q (holPlaneRe h) (holPlaneIm h)
      (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) σ⁻¹ (X, spherePoint t)
  have hker : IsSmoothKernelOn spherePoint (biaxialDomain p q Ξ) F :=
    ⟨_, _, isOpen_fueterFunkHeckeKernelDomain hΞ', contDiffOn_fueterFunkHeckeKernel hu hv
      (cliffordPolynomialRealize_smooth Pk) (cliffordPolynomialRealize_smooth Pl) σ⁻¹,
      fun X hX t => (mem_kernelDomain hpos hinv' hX (by omega) t).1, fun _ _ _ => rfl⟩
  have hN : ℓ + (q - 1) / 2 = ℓ + M := by subst hqM; omega
  have heq : EqOn (biaxialMul q (funkHeckeA p k (holPlaneRe h))
      (fun r ρ => -funkHeckeB p k (holPlaneIm h) r ρ) (cliffordPolynomialRealize p Pk)
        (cliffordPolynomialRealize q Pl))
      (fun X => cliffordParamIntegral (sphereMeasure p) fun t => F t X) (biaxialDomain p q Ξ) :=
    fun X hX => biaxialMul_eq_cliffordParamIntegral hp hinv' hu.continuousOn hv.continuousOn hPk
      hev _ hX
  have hint : ∀ X ∈ biaxialDomain p q Ξ, (fun t => smoothLaplacian^[ℓ + M] (F t) X) =
      fun t => fueterFunkHeckeKernel q (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
          (invCoordDeriv 1)^[ℓ + M] (holPlaneRe h) s)
        (fun s => lemmaTwoCoeff (2 * (ℓ + M : ℕ)) (ℓ + M) *
          (derivInvCoord 1)^[ℓ + M] (holPlaneIm h) s)
        (cliffordPolynomialRealize p Pk) (cliffordPolynomialRealize q Pl) σ⁻¹
            (X, spherePoint t) := by
    intro X hX
    funext t
    have hF : F t = fun X => axisMul t (holPlaneRe h) (holPlaneIm h)
        (cliffordPolynomialRealize q Pl) X * (σ⁻¹ • firstBlockHom p q
          (cliffordPolynomialRealize p Pk (spherePoint t))) := by
      funext X; exact fueterFunkHeckeKernel_spherePoint _ _ _ _ _ t X
    rw [hF, smoothLaplacian_iterate_axisMul_mul_eqOn_of_cauchyRiemann hΞ' hpos hqM hPl t hu hv
      (fun s hs => (holPlane_cauchyRiemann hΞ hh hs).1)
      (fun s hs => (holPlane_cauchyRiemann hΞ hh hs).2) _
      (mem_kernelDomain hpos hinv' hX (by omega) t).2, fueterFunkHeckeKernel_spherePoint]
  intro X hX
  rw [fueterFunkHecke, hN, smoothLaplacian_iterate_eqOn_of_eqOn hU heq (ℓ + M) hX,
    (smoothLaplacian_iterate_cliffordParamIntegral continuous_spherePoint hU hker (ℓ + M)).2 hX]
  dsimp only
  rw [hint X hX]
  exact (biaxialMul_eq_cliffordParamIntegral hp hinv' hA'.continuousOn hB'.continuousOn hPk hev _
    hX).symm
