/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorHardyL2
public import CliffordAnalysis.Hardy.SpaceHardyHalfSpace
public import ClassicalAnalysis.Fourier.OperatorMultiplierSchwartz
public import ClassicalAnalysis.HalfSpace.HarmonicRepresentation

/-!
# The Hardy space `H²(ℝ₊^{m+1})` of `ℂ_{m+1}`-valued monogenic functions

On the half space `ℝ₊^{m+1} = {(x̲, x₀) | x₀ > 0}` (points `(x̲, x₀) : ℝᵐ × ℝ`), for functions with
values in `ℂ_{m+1}` (`CliffordC m`):

* `cauchyKernelHS m x₀ x̲ = (1/a_{m+1})(x₀ − ē₀x̲)/|x|^{m+1}`, the fundamental solution of the
  Cauchy–Riemann operator, `a_{m+1}` the area of the unit sphere of `ℝ^{m+1}` (`sphereAreaHS`);
  `cauchyTransformL2 m f` — **the Cauchy transform** `C[f](x) = ∫ C(x₀, x̲ − y̲) f(y̲) dy̲` of
  `f ∈ L²(ℝᵐ; ℂ_{m+1})`; `poissonL2 m g` — **the Poisson transform** `P[g]`;
* `cauchyTransformL2_eq_halfSpaceExt` — `C[f] = 𝓕⁻(e^{−2π|ξ|x₀}𝓕[C⁺f])` for `x₀ > 0`, so
  **`C[f] = P[C⁺[f]] = ½(P[f] + ē₀P[H f])`** (`cauchyTransformL2_eq_poissonL2`), from the Fourier
  transform of the conjugate Poisson kernel (`ClassicalAnalysis/HalfSpace/ConjugatePoisson.lean`);
* `IsMonogenicHS`, `IsHardyUpperHS` — monogenic in `x₀ > 0` (of class `C¹`, `∂ₓF = 0`) and
  **`H²(ℝ₊^{m+1})`** (`sup_{x₀>0} ∫|F(x̲, x₀)|² dx̲ < ∞`);
* the properties of [BDDeS12, §3]: `C[f]` is monogenic off `ℝᵐ` (`isMonogenic_cauchyTransformL2`,
  `isMonogenicLower_cauchyTransformL2`), its non-tangential limit is `C⁺[f]`
  (`ae_tendsto_cauchyTransformL2`), `C[f] ∈ H²(ℝ₊^{m+1})`, `C[g] = P[g]` on `H²(ℝᵐ)`, and the
  boundary value map is an isomorphism `H²(ℝ₊^{m+1}) ≅ H²(ℝᵐ)` (`IsHardyUpperHS.exists_boundary`,
  `isHardyUpperHS_cauchyTransformL2`), also for the subspaces of functions with values in the range
  of a constant projection commuting with `ē₀` and the `eⱼ` (grades, `(r, p, q)`, even part).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology FourierTransform
open scoped ComplexInnerProductSpace

namespace CliffordAnalysis

variable {m : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (m + 1)

local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))

local notation "𝔼" => EuclideanSpace ℝ (Fin m)

local notation "L2" => Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

/-! ## The kernels -/

/-- The area `a_{m+1} = 2π^{(m+1)/2}/Γ((m+1)/2)` of the unit sphere of `ℝ^{m+1}`. -/
def sphereAreaHS (m : ℕ) : ℝ :=
  2 * Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)

theorem sphereAreaHS_pos : 0 < sphereAreaHS m := by
  unfold sphereAreaHS
  have := Real.Gamma_pos_of_pos (show (0 : ℝ) < ((m : ℝ) + 1) / 2 by positivity)
  positivity

theorem inv_sphereAreaHS : (sphereAreaHS m)⁻¹ =
    Real.Gamma (((m : ℝ) + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) / 2 := by
  rw [sphereAreaHS, inv_div]
  ring

/-- **The Poisson kernel** `P(x̲, x₀) = (1/a_{m+1}) 2x₀/|x|^{m+1}` is `halfSpacePoisson`. -/
theorem halfSpacePoisson_eq_sphereAreaHS (t : ℝ) (u : 𝔼) :
    halfSpacePoisson m t u = (sphereAreaHS m)⁻¹ * (2 * t) / (t ^ 2 + ‖u‖ ^ 2) ^ (((m : ℝ) + 1) / 2) := by
  rw [inv_sphereAreaHS, halfSpacePoisson]
  ring

/-- **The fundamental solution** `C(x) = (1/a_{m+1})(x₀ − ē₀x̲)/|x|^{m+1}` of the Cauchy–Riemann
operator `D = ∂_{x₀} + ē₀∂_{x̲}`, at `x = (x̲, x₀)`. -/
def cauchyKernelHS (m : ℕ) (t : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanCliffordAlgebra (m + 1) :=
  ((sphereAreaHS m)⁻¹ * ((t ^ 2 + ‖u‖ ^ 2) ^ (((m : ℝ) + 1) / 2))⁻¹) •
    (algebraMap ℝ _ t - cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
      (standardBasisVector 0)) * CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (spatialVec u))

/-- **The Cauchy transform** `C[f](x) = ∫ C(x₀, x̲ − y̲) f(y̲) dy̲` of `f ∈ L²(ℝᵐ; ℂ_{m+1})`. -/
def cauchyTransformL2 (m : ℕ)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (q : EuclideanSpace ℝ (Fin m) × ℝ) : CliffordC m :=
  ∫ y, cliffordLift m (Algebra.lmul ℝ _ (cauchyKernelHS m q.2 (q.1 - y))) (f y)

/-- **The Poisson transform** `P[g](x) = (1/a_{m+1}) ∫ 2x₀/|x − y̲|^{m+1} g(y̲) dy̲`. -/
def poissonL2 (m : ℕ) (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))
    (q : EuclideanSpace ℝ (Fin m) × ℝ) : CliffordC m :=
  ∫ y, halfSpacePoisson m q.2 (q.1 - y) • g y

/-- `lmul (ē₀ e_{j+1})` on the coordinates. -/
abbrev conjGenZeroGenC (m : ℕ) (j : Fin m) : CliffordC m →L[ℂ] CliffordC m :=
  cliffordLift m (Algebra.lmul ℝ _ (cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
    (standardBasisVector 0)) * CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
      (standardBasisVector j.succ)))

/-- **The Cauchy kernel is `½P − ½∑ⱼ Qⱼ ē₀eⱼ`**, `Qⱼ` the conjugate Poisson kernels. -/
theorem cliffordLift_cauchyKernelHS (t : ℝ) (u : 𝔼) :
    cliffordLift m (Algebra.lmul ℝ _ (cauchyKernelHS m t u)) =
      ((2⁻¹ * halfSpacePoisson m t u : ℝ) : ℂ) • 1 -
        ∑ j : Fin m, ((2⁻¹ * halfSpaceConjPoisson m j t u : ℝ) : ℂ) • conjGenZeroGenC m j := by
  have hv : CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) (spatialVec u) =
      ∑ j : Fin m, u j • CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector j.succ) := by
    rw [spatialVec, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  rw [cauchyKernelHS, hv, Finset.mul_sum, smul_sub, Finset.smul_sum, map_sub, map_sum, map_sub,
    map_sum, Algebra.algebraMap_eq_smul_one, smul_smul, map_smul, map_one, cliffordLift_smul,
    map_one]
  congr 1
  · congr 2
    rw [halfSpacePoisson, inv_sphereAreaHS]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, smul_smul, map_smul, cliffordLift_smul]
    congr 2
    rw [halfSpaceConjPoisson, inv_sphereAreaHS]
    ring

/-! ## The Cauchy transform through the Fourier transform -/

/-- `P[g] = 𝓕⁻(e^{−2π|ξ|x₀}𝓕g)` for `x₀ > 0`. -/
theorem poissonL2_eq_halfSpaceExt (g : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    poissonL2 m g q = halfSpaceExt ((𝓕 g : L2) : 𝔼 → CliffordC m) q := by
  have h := halfSpaceExt_eq_integral_poisson (Lp.memLp (𝓕 g)) hq q.1
  rw [Lp.toLp_coeFn, fourierInv_fourier_eq] at h
  exact h.symm

/-- `∫ Qⱼ(x̲ − y̲) g(y̲) dy̲ = 𝓕⁻(e^{−2π|ξ|x₀}(−iξⱼ/|ξ|)𝓕g)` for `x₀ > 0`. -/
theorem integral_conjPoisson_eq_halfSpaceExt (j : Fin m) (g : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    ∫ y, halfSpaceConjPoisson m j q.2 (q.1 - y) • g y =
      halfSpaceExt (fun ξ => rieszCoordSymbol j ξ • ((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) q := by
  have h := halfSpaceExt_rieszCoordSymbol_smul_eq_integral j hq (Lp.memLp (𝓕 g)) q.1
  rw [Lp.toLp_coeFn, fourierInv_fourier_eq] at h
  exact h.symm

theorem memLp_rieszCoordSymbol_smul (j : Fin m) (g : L2) :
    MemLp (fun ξ => rieszCoordSymbol j ξ • (g : 𝔼 → CliffordC m) ξ) 2 :=
  (Lp.memLp g).of_le ((measurable_rieszCoordSymbol j).aestronglyMeasurable.smul
    (Lp.aestronglyMeasurable g)) (ae_of_all _ fun ξ => by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_rieszCoordSymbol_le j ξ))

theorem cliffordLift_cauchyKernelHS_apply (t : ℝ) (u : 𝔼) (w : CliffordC m) :
    cliffordLift m (Algebra.lmul ℝ _ (cauchyKernelHS m t u)) w =
      (2⁻¹ : ℂ) • (halfSpacePoisson m t u • w) -
        ∑ j : Fin m, (2⁻¹ : ℂ) • conjGenZeroGenC m j (halfSpaceConjPoisson m j t u • w) := by
  rw [cliffordLift_cauchyKernelHS]
  simp only [sub_apply, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
    Finset.sum_apply, one_apply_eq_self]
  congr 1
  · rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Complex.coe_smul (halfSpaceConjPoisson m j t u) w, map_smul, smul_smul]
    congr 1; push_cast; ring

/-- `C[f] = ½P[f] − ½∑ⱼ ē₀e_{j+1}∫Qⱼ f` for `x₀ > 0`. -/
theorem cauchyTransformL2_eq_sub (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = (2⁻¹ : ℂ) • poissonL2 m f q -
      ∑ j : Fin m, (2⁻¹ : ℂ) • conjGenZeroGenC m j
        (∫ y, halfSpaceConjPoisson m j q.2 (q.1 - y) • f y) := by
  have hP := integrable_halfSpacePoisson_smul (Lp.memLp f) hq q.1
  have hQ := fun j : Fin m => integrable_halfSpaceConjPoisson_smul j (Lp.memLp f) hq q.1
  have hX : Integrable (fun y => (2⁻¹ : ℂ) • (halfSpacePoisson m q.2 (q.1 - y) • f y)) :=
    hP.smul (2⁻¹ : ℂ)
  have hYj : ∀ j : Fin m, Integrable (fun y => (2⁻¹ : ℂ) • conjGenZeroGenC m j
      (halfSpaceConjPoisson m j q.2 (q.1 - y) • f y)) := fun j =>
    ((conjGenZeroGenC m j).integrable_comp (hQ j)).smul (2⁻¹ : ℂ)
  have hY : Integrable (fun y => ∑ j : Fin m, (2⁻¹ : ℂ) • conjGenZeroGenC m j
      (halfSpaceConjPoisson m j q.2 (q.1 - y) • f y)) :=
    integrable_finsetSum _ fun j _ => hYj j
  simp only [cauchyTransformL2, cliffordLift_cauchyKernelHS_apply]
  rw [integral_sub hX hY, integral_finsetSum _ fun j _ => hYj j, integral_smul, poissonL2]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, (conjGenZeroGenC m j).integral_comp_comm (hQ j)]

/-- `C[f] = 𝓕⁻(e^{−2π|ξ|x₀}(½ − ½∑ⱼ(−iξⱼ/|ξ|)ē₀e_{j+1})𝓕f)` for `x₀ > 0`. -/
theorem cauchyTransformL2_eq_halfSpaceExt' (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = halfSpaceExt (fun ξ => (2⁻¹ : ℂ) • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ -
      ∑ j : Fin m, (2⁻¹ : ℂ) • conjGenZeroGenC m j
        (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) q := by
  have hF := Lp.memLp (𝓕 f)
  have hS : ∀ j : Fin m, MemLp (fun ξ => (2⁻¹ : ℂ) • conjGenZeroGenC m j
      (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) 2 := fun j => by
    have := ((conjGenZeroGenC m j).comp_memLp' (memLp_rieszCoordSymbol_smul j (𝓕 f))).const_smul
      (2⁻¹ : ℂ)
    exact this
  have hA : MemLp (fun ξ => (2⁻¹ : ℂ) • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) 2 :=
    hF.const_smul (2⁻¹ : ℂ)
  have hB : MemLp (fun ξ => (-1 : ℂ) • ∑ j : Fin m, (2⁻¹ : ℂ) • conjGenZeroGenC m j
      (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) 2 :=
    (memLp_finsetSum Finset.univ fun j _ => hS j).const_smul (-1 : ℂ)
  have e : (fun ξ => (2⁻¹ : ℂ) • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ - ∑ j : Fin m,
      (2⁻¹ : ℂ) • conjGenZeroGenC m j (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) =
      fun ξ => (2⁻¹ : ℂ) • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ + (-1 : ℂ) • ∑ j : Fin m,
        (2⁻¹ : ℂ) • conjGenZeroGenC m j
          (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) :=
    funext fun ξ => by rw [neg_one_smul, sub_eq_add_neg]
  rw [e, halfSpaceExt_add hA.halfSpaceSymbol hB.halfSpaceSymbol hq, halfSpaceExt_smul, halfSpaceExt_smul,
    halfSpaceExt_sum _ (fun j _ => (hS j).halfSpaceSymbol) hq, ← poissonL2_eq_halfSpaceExt f hq, neg_one_smul,
    cauchyTransformL2_eq_sub f hq, sub_eq_add_neg]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [halfSpaceExt_smul, halfSpaceExt_clm _ (memLp_rieszCoordSymbol_smul j (𝓕 f)).halfSpaceSymbol hq,
    integral_conjPoisson_eq_halfSpaceExt j f hq]

/-- The Fourier transform of `H f`. -/
theorem coeFn_fourier_hilbertL2 (g : L2) :
    ((𝓕 (hilbertL2 m g) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => hilbertSymbol m ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) := by
  rw [hilbertL2_eq, fourier_opFourierMultiplierL2]
  exact coeFn_opSymbolMulL2 isL2Symbol_hilbertSymbol _

/-- The Fourier transform of a constant operator applied pointwise. -/
theorem coeFn_fourier_cliffordL2 (L : Module.End ℝ Cl) (g : L2) :
    ((𝓕 (cliffordL2 m L g) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => cliffordLift m L (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) := by
  rw [cliffordL2_apply, fourier_ptwL2]
  exact coeFn_ptwL2 _ _

theorem cliffordLift_conjGenZeroOp_hilbertSymbol (ξ : 𝔼) (w : CliffordC m) :
    cliffordLift m (conjGenZeroOp m) (hilbertSymbol m ξ w) =
      -∑ j : Fin m, conjGenZeroGenC m j (rieszCoordSymbol j ξ • w) := by
  rw [hilbertSymbol, ← sum_rieszCoordSymbol_smul_cliffordLift (lmulι m) ξ]
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, map_sum,
    map_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordLift_cliffordLift, ← smul_neg]
  congr 1
  rw [← neg_apply, ← map_neg]
  congr 2
  ext a
  simp [conjGenZeroOp, lmulι, cliffordConj_ι, mul_assoc]

/-- **The symbol of `C⁺`**: `𝓕[C⁺f] = ½(1 − ∑ⱼ(−iξⱼ/|ξ|)ē₀e_{j+1})𝓕f`. -/
theorem coeFn_fourier_cauchyPlusL2 (f : L2) :
    ((𝓕 (cauchyPlusL2 m f) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => (2⁻¹ : ℂ) • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ - ∑ j : Fin m, (2⁻¹ : ℂ) •
        conjGenZeroGenC m j (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) := by
  have hF : 𝓕 (cauchyPlusL2 m f) = (2⁻¹ : ℂ) • (𝓕 f + 𝓕 (cliffordL2 m (conjGenZeroOp m)
      (hilbertL2 m f))) := by
    rw [cauchyPlusL2_apply]
    change (Lp.fourierTransformₗᵢ _ _) _ = (2⁻¹ : ℂ) • ((Lp.fourierTransformₗᵢ _ _) f +
      (Lp.fourierTransformₗᵢ _ _) _)
    rw [map_smul, map_add]
  rw [hF]
  filter_upwards [Lp.coeFn_smul (2⁻¹ : ℂ) (𝓕 f + 𝓕 (cliffordL2 m (conjGenZeroOp m)
      (hilbertL2 m f))), Lp.coeFn_add (𝓕 f) (𝓕 (cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f))),
    coeFn_fourier_cliffordL2 (conjGenZeroOp m) (hilbertL2 m f), coeFn_fourier_hilbertL2 f]
    with ξ h1 h2 h3 h4
  rw [h1, Pi.smul_apply, h2, Pi.add_apply, h3, h4, cliffordLift_conjGenZeroOp_hilbertSymbol,
    smul_add, smul_neg, Finset.smul_sum, ← sub_eq_add_neg]

/-- **`C[f] = 𝓕⁻(e^{−2π|ξ|x₀}𝓕[C⁺f])`** for `x₀ > 0`. -/
theorem cauchyTransformL2_eq_halfSpaceExt (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q =
      halfSpaceExt ((𝓕 (cauchyPlusL2 m f) : L2) : 𝔼 → CliffordC m) q := by
  rw [cauchyTransformL2_eq_halfSpaceExt' f hq, halfSpaceExt_congr_ae (coeFn_fourier_cauchyPlusL2 f)]

/-- **[BDDeS12, Property 8]**: `C[f] = P[C⁺[f]]` on `x₀ > 0`. -/
theorem cauchyTransformL2_eq_poissonL2 (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = poissonL2 m (cauchyPlusL2 m f) q := by
  rw [cauchyTransformL2_eq_halfSpaceExt f hq, poissonL2_eq_halfSpaceExt _ hq]

theorem poissonL2_add (f g : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    poissonL2 m (f + g) q = poissonL2 m f q + poissonL2 m g q := by
  rw [poissonL2, poissonL2, poissonL2, ← integral_add (integrable_halfSpacePoisson_smul
    (Lp.memLp f) hq q.1) (integrable_halfSpacePoisson_smul (Lp.memLp g) hq q.1)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add f g] with y hy
  rw [hy, Pi.add_apply, smul_add]

theorem poissonL2_smul (c : ℂ) (f : L2) (q : 𝔼 × ℝ) :
    poissonL2 m (c • f) q = c • poissonL2 m f q := by
  rw [poissonL2, poissonL2, ← integral_smul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c f] with y hy
  rw [hy, Pi.smul_apply, smul_comm]

theorem poissonL2_cliffordL2 (L : Module.End ℝ Cl) (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    poissonL2 m (cliffordL2 m L f) q = cliffordLift m L (poissonL2 m f q) := by
  rw [poissonL2, poissonL2, ← (cliffordLift m L).integral_comp_comm
    (integrable_halfSpacePoisson_smul (Lp.memLp f) hq q.1)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ptwL2 (cliffordLift m L) f] with y hy
  rw [cliffordL2_apply, hy, (cliffordLift m L).map_smul_of_tower]

/-- **[BDDeS12, (10)]**: `C[f] = ½(P[f] + ē₀P[H[f]])` on `x₀ > 0`. -/
theorem cauchyTransformL2_eq_half (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m f q = (2⁻¹ : ℂ) • (poissonL2 m f q +
      cliffordLift m (conjGenZeroOp m) (poissonL2 m (hilbertL2 m f) q)) := by
  rw [cauchyTransformL2_eq_poissonL2 f hq, cauchyPlusL2_apply, poissonL2_smul,
    poissonL2_add _ _ hq, poissonL2_cliffordL2 _ _ hq]

/-! ## Monogenic functions in the half space and `H²(ℝ₊^{m+1})` -/

/-- **The Dirac operator** `∂ₓF = e₀∂_{x₀}F + ∑ⱼ e_{j+1}∂_{xⱼ}F` on `ℂ_{m+1}`-valued functions of
`(x̲, x₀)`. -/
def diracHS (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) (q : EuclideanSpace ℝ (Fin m) × ℝ) :
    CliffordC m :=
  cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector 0))) (fderiv ℝ F q (0, 1)) +
    ∑ j : Fin m, cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector j.succ)))
      (fderiv ℝ F q (EuclideanSpace.single j 1, 0))

/-- **`F` is (left) monogenic in `S`**: of class `C¹` there with `∂ₓF = 0`. -/
def IsMonogenicHS (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m)
    (S : Set (EuclideanSpace ℝ (Fin m) × ℝ)) : Prop :=
  ContDiffOn ℝ 1 F S ∧ ∀ q ∈ S, diracHS F q = 0

/-- **`F ∈ H²(ℝ₊^{m+1})`**: monogenic in `x₀ > 0` with `sup_{x₀>0} ∫ |F(x̲, x₀)|² dx̲ < ∞`. -/
def IsHardyUpperHS (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) : Prop :=
  IsMonogenicHS F {q | 0 < q.2} ∧ (∀ z, 0 < z → MemLp (fun x => F (x, z)) 2) ∧
    BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖F (x, z)‖ ^ 2}

/-- The system `∂_{x₀}F = ∑ⱼ Aⱼ ∂ⱼF`, `Aⱼ = e₀e_{j+1}`. -/
abbrev systemHS (m : ℕ) (j : Fin m) : CliffordC m →L[ℂ] CliffordC m :=
  cliffordLift m (Algebra.lmul ℝ _ (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
    (standardBasisVector 0) * CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
      (standardBasisVector j.succ)))

theorem ι_zero_mul_self : ι (standardBasisVector (0 : Fin (m + 1))) *
    ι (standardBasisVector 0) = -1 := by
  rw [CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_standardBasisVector, map_neg, map_one]

theorem cliffordLift_lmul_mul_apply (a b : Cl) (w : CliffordC m) :
    cliffordLift m (Algebra.lmul ℝ _ a) (cliffordLift m (Algebra.lmul ℝ _ b) w) =
      cliffordLift m (Algebra.lmul ℝ _ (a * b)) w := by
  rw [cliffordLift_cliffordLift, ← map_mul (Algebra.lmul ℝ Cl)]

theorem cliffordLift_lmul_neg_apply (a : Cl) (w : CliffordC m) :
    cliffordLift m (Algebra.lmul ℝ _ (-a)) w = -cliffordLift m (Algebra.lmul ℝ _ a) w := by
  rw [map_neg, map_neg, neg_apply]

theorem cliffordLift_lmul_one_apply (w : CliffordC m) :
    cliffordLift m (Algebra.lmul ℝ _ 1) w = w := by
  rw [map_one, map_one]; rfl

/-- **`∂ₓF = 0` iff `∂_{x₀}F = ∑ⱼ e₀e_{j+1}∂ⱼF`**. -/
theorem diracHS_eq_zero_iff (F : 𝔼 × ℝ → CliffordC m) (q : 𝔼 × ℝ) :
    diracHS F q = 0 ↔ fderiv ℝ F q (0, 1) =
      ∑ j : Fin m, systemHS m j (fderiv ℝ F q (EuclideanSpace.single j 1, 0)) := by
  set a := fderiv ℝ F q (0, 1)
  set b := fun j : Fin m => fderiv ℝ F q (EuclideanSpace.single j 1, 0)
  have key : ∀ x : CliffordC m, cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector 0)))
      (cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector 0))) x) = -x := fun x => by
    rw [cliffordLift_lmul_mul_apply, ι_zero_mul_self, cliffordLift_lmul_neg_apply,
      cliffordLift_lmul_one_apply]
  have hS : ∑ j : Fin m, systemHS m j (b j) =
      cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector 0)))
        (∑ j : Fin m, cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector j.succ))) (b j)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => (cliffordLift_lmul_mul_apply _ _ _).symm
  rw [hS, diracHS]
  constructor
  · intro h
    have h2 := congrArg (cliffordLift m (Algebra.lmul ℝ _ (ι (standardBasisVector 0)))) h
    rw [map_add, key, map_zero] at h2
    exact (neg_add_eq_zero.1 h2)
  · intro h
    rw [show fderiv ℝ F q (0, 1) = _ from h, key, neg_add_cancel]

theorem ι_zero_mul_spatialVec (ξ : 𝔼) :
    ι (standardBasisVector 0) * ι (spatialVec ξ) = -(ι (spatialVec ξ) * ι (standardBasisVector 0)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm (m + 1))
    (standardBasisVector 0) (spatialVec ξ)
  rw [polar_euclideanQuadraticForm_eq_sum] at h
  have h0 : ∑ i, standardBasisVector (0 : Fin (m + 1)) i * spatialVec ξ i = 0 := by
    simp [standardBasisVector, Pi.single_apply, spatialVec_zero]
  rw [h0, mul_zero, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

theorem diracSymbol_systemHS (ξ : 𝔼) :
    diracSymbol (systemHS m) ξ = cliffordLift m (Algebra.lmul ℝ _
      (ι (standardBasisVector 0) * ι (spatialVec ξ))) := by
  simp only [diracSymbol, systemHS, spatialVec, map_sum, map_smul, Finset.mul_sum, mul_smul_comm,
    cliffordLift_smul]

theorem systemHS_sq (ξ : 𝔼) (w : CliffordC m) :
    diracSymbol (systemHS m) ξ (diracSymbol (systemHS m) ξ w) = -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w := by
  rw [diracSymbol_systemHS, cliffordLift_lmul_mul_apply]
  have h : ι (standardBasisVector 0) * ι (spatialVec ξ) *
      (ι (standardBasisVector 0) * ι (spatialVec ξ)) = (-‖ξ‖ ^ 2 : ℝ) • (1 : Cl) := by
    calc ι (standardBasisVector 0) * ι (spatialVec ξ) *
        (ι (standardBasisVector 0) * ι (spatialVec ξ))
        = ι (standardBasisVector 0) * (ι (spatialVec ξ) * ι (standardBasisVector 0)) *
            ι (spatialVec ξ) := by noncomm_ring
      _ = -(ι (standardBasisVector 0) * ι (standardBasisVector 0) *
            (ι (spatialVec ξ) * ι (spatialVec ξ))) := by
          rw [show ι (spatialVec ξ) * ι (standardBasisVector 0) =
            -(ι (standardBasisVector 0) * ι (spatialVec ξ)) by rw [ι_zero_mul_spatialVec, neg_neg]]
          noncomm_ring
      _ = (-‖ξ‖ ^ 2 : ℝ) • (1 : Cl) := by
          rw [ι_zero_mul_self, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
            sum_sq_spatialVec, Algebra.algebraMap_eq_smul_one]
          simp
  rw [h, map_smul, cliffordLift_smul, map_one, map_one]
  push_cast
  simp

/-- **The decaying eigenspace is the symbol of `H²(ℝᵐ)`**:
`w + i e₀(ξ̲/|ξ|) w = w − ē₀ (i/|ξ|)ξ̲ w`. -/
theorem halfSpaceProj_systemHS (ξ : 𝔼) (w : CliffordC m) :
    halfSpaceProj (systemHS m) 1 ξ w =
      w - cliffordLift m (conjGenZeroOp m) (hilbertSymbol m ξ w) := by
  have h1 : diracSymbol (systemHS m) (‖ξ‖⁻¹ • ξ) = ((‖ξ‖⁻¹ : ℝ) : ℂ) • cliffordLift m
      (Algebra.lmul ℝ _ (ι (standardBasisVector 0) * ι (spatialVec ξ))) := by
    rw [diracSymbol_smul, diracSymbol_systemHS]
  have h3 : conjGenZeroOp m * lmulι m (spatialVec ξ) =
      -Algebra.lmul ℝ Cl (ι (standardBasisVector 0) * ι (spatialVec ξ)) := by
    ext a
    simp [conjGenZeroOp, lmulι, cliffordConj_ι, mul_assoc]
  have h2 : cliffordLift m (conjGenZeroOp m) (hilbertSymbol m ξ w) =
      -((Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) • cliffordLift m
        (Algebra.lmul ℝ _ (ι (standardBasisVector 0) * ι (spatialVec ξ))) w) := by
    rw [hilbertSymbol, FunLike.coe_smul, Pi.smul_apply, map_smul, cliffordLift_cliffordLift, h3,
      map_neg, neg_apply, smul_neg]
  rw [halfSpaceProj, h1, h2, sub_neg_eq_add, Complex.ofReal_one, one_mul, FunLike.coe_smul,
    Pi.smul_apply, smul_smul, mul_comm]

/-- **`g ∈ H²(ℝᵐ)` iff `𝓕g` lies in the decaying eigenspace** of the system. -/
theorem mem_euclideanHardyL2_iff_halfSpaceProj (g : L2) :
    g ∈ euclideanHardyL2 m ↔
      ∀ᵐ ξ, halfSpaceProj (systemHS m) 1 ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) = 0 := by
  have h := coeFn_fourier_cliffordL2 (conjGenZeroOp m) (hilbertL2 m g)
  have h2 := coeFn_fourier_hilbertL2 g
  rw [mem_euclideanHardyL2]
  constructor
  · intro hg
    rw [hg] at h
    filter_upwards [h, h2] with ξ h3 h4
    rw [halfSpaceProj_systemHS, ← h4, ← h3, sub_self]
  · intro hP
    have : (𝓕 (cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g)) : L2) = 𝓕 g := by
      refine Lp.ext ?_
      filter_upwards [h, h2, hP] with ξ h3 h4 h5
      rw [h3, h4]
      rw [halfSpaceProj_systemHS] at h5
      exact (sub_eq_zero.1 h5).symm
    have h6 := congrArg (fun x : L2 => 𝓕⁻ x) this
    simpa only [fourierInv_fourier_eq] using h6

/-- **`P[g] ∈ H²(ℝ₊^{m+1})`** for `g ∈ H²(ℝᵐ)`: the extension of `𝓕g` solves the system. -/
theorem isHardyUpperHS_halfSpaceExt {G : 𝔼 → CliffordC m} (hG : MemLp G 2)
    (hdec : ∀ᵐ ξ, halfSpaceProj (systemHS m) 1 ξ (G ξ) = 0) :
    IsHardyUpperHS (halfSpaceExt G) := by
  refine ⟨⟨contDiffOn_halfSpaceExt hG.halfSpaceSymbol, fun q hq => ?_⟩,
    fun z hz => memLp_halfSpaceExt hG hz,
    ⟨∫ ξ, ‖G ξ‖ ^ 2, ?_⟩⟩
  · exact (diracHS_eq_zero_iff _ q).2 (fderiv_halfSpaceExt_system hG.halfSpaceSymbol hdec hq)
  · rintro r ⟨z, hz, rfl⟩
    exact integral_norm_sq_halfSpaceExt_le hG hz

theorem IsHardyUpperHS.congr {F F' : 𝔼 × ℝ → CliffordC m} (hF : IsHardyUpperHS F)
    (h : ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = F' q) : IsHardyUpperHS F' := by
  have hS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  have heq : ∀ q : 𝔼 × ℝ, 0 < q.2 → F =ᶠ[𝓝 q] F' := fun q hq =>
    Filter.eventually_of_mem (hS.mem_nhds hq) fun p hp => h p hp
  have hc : ContDiffOn ℝ 1 F {q | 0 < q.2} := hF.1.1
  have hd := hF.1.2
  have hL : ∀ z, 0 < z → MemLp (fun x => F (x, z)) 2 := hF.2.1
  have hB := hF.2.2
  refine ⟨⟨hc.congr fun q hq => (h q hq).symm, fun q hq => ?_⟩, fun z hz => ?_, ?_⟩
  · rw [diracHS, ← (heq q hq).fderiv_eq]; exact hd q hq
  · exact (hL z hz).ae_eq (ae_of_all _ fun x => h (x, z) hz)
  · convert hB using 3 with r
    refine ⟨fun ⟨z, hz, hr⟩ => ⟨z, hz, ?_⟩, fun ⟨z, hz, hr⟩ => ⟨z, hz, ?_⟩⟩
    · rw [hr]; exact integral_congr_ae (ae_of_all _ fun x => by simp only [h (x, z) hz])
    · rw [hr]; exact integral_congr_ae (ae_of_all _ fun x => by simp only [h (x, z) hz])

/-- **[BDDeS12, Property 8]**: `C[f] ∈ H²(ℝ₊^{m+1})` for every `f ∈ L²(ℝᵐ; ℂ_{m+1})`, `m ≥ 1`. -/
theorem isHardyUpperHS_cauchyTransformL2 (hm : 0 < m) (f : L2) :
    IsHardyUpperHS (cauchyTransformL2 m f) := by
  refine (isHardyUpperHS_halfSpaceExt (Lp.memLp _) ((mem_euclideanHardyL2_iff_halfSpaceProj _).1
    (cauchyPlusL2_mem_euclideanHardyL2 hm f))).congr fun q hq => ?_
  exact (cauchyTransformL2_eq_halfSpaceExt f hq).symm

/-! ## The lower half space -/

theorem cauchyKernelHS_neg (t : ℝ) (u : 𝔼) :
    cauchyKernelHS m (-t) (-u) = -cauchyKernelHS m t u := by
  have hv : spatialVec (-u) = -spatialVec u := by simp [spatialVec, Finset.sum_neg_distrib]
  simp only [cauchyKernelHS, norm_neg, neg_sq, hv, map_neg, mul_neg, sub_neg_eq_add,
    ← smul_neg, neg_sub', map_neg]

/-- `f(−y̲)`, for `f ∈ L²(ℝᵐ; ℂ_{m+1})`. -/
def reflectL2 (f : L2) : L2 :=
  Lp.compMeasurePreserving (fun y : 𝔼 => -y) (Measure.measurePreserving_neg volume) f

/-- `C[f](x̲, x₀) = −C[f(−·)](−x̲, −x₀)`: the lower half space is the reflection of the upper. -/
theorem cauchyTransformL2_eq_neg_reflect (f : L2) (q : 𝔼 × ℝ) :
    cauchyTransformL2 m f q = -cauchyTransformL2 m (reflectL2 f) (-q) := by
  have h := Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_neg (volume : Measure 𝔼))
  rw [cauchyTransformL2, cauchyTransformL2, ← integral_neg,
    ← integral_neg_eq_self (fun y => -cliffordLift m (Algebra.lmul ℝ _
      (cauchyKernelHS m (-q).2 ((-q).1 - y))) ((reflectL2 f : L2) y))]
  refine integral_congr_ae ?_
  filter_upwards [(Measure.measurePreserving_neg (volume : Measure 𝔼)).quasiMeasurePreserving
    |>.tendsto_ae.eventually h] with y hy
  simp only [Function.comp_apply, neg_neg] at hy
  rw [reflectL2, hy, Prod.fst_neg, Prod.snd_neg, sub_neg_eq_add, show -q.1 + y = -(q.1 - y) by
    abel, cauchyKernelHS_neg, map_neg, map_neg, neg_apply, neg_neg]

/-- **[BDDeS12, Property 1]**, `x₀ < 0`: `C[f]` is monogenic in `ℝ₋^{m+1}`, `m ≥ 1`. -/
theorem isMonogenicLower_cauchyTransformL2 (hm : 0 < m) (f : L2) :
    IsMonogenicHS (cauchyTransformL2 m f) {q | q.2 < 0} := by
  set G := cauchyTransformL2 m (reflectL2 f)
  have hG := (isHardyUpperHS_cauchyTransformL2 hm (reflectL2 f)).1
  have hF : cauchyTransformL2 m f = fun q => -G (-q) :=
    funext fun q => cauchyTransformL2_eq_neg_reflect f q
  have hmaps : Set.MapsTo (fun q : 𝔼 × ℝ => -q) {q | q.2 < 0} {q | 0 < q.2} :=
    fun q hq => by simp only [Set.mem_ofPred_eq, Prod.snd_neg] at hq ⊢; linarith
  rw [hF]
  refine ⟨(hG.1.comp contDiff_neg.contDiffOn hmaps).neg, fun q hq => ?_⟩
  have hfd : fderiv ℝ (fun p => -G (-p)) q = fderiv ℝ G (-q) := by
    have h := (ContinuousLinearEquiv.neg ℝ (M := 𝔼 × ℝ)).comp_right_fderiv (f := G) (x := q)
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_fun_neg, neg_apply, show (fun p => G (-p)) = G ∘ ContinuousLinearEquiv.neg ℝ from
      rfl, h]
    simp
  simp only [diracHS, hfd]
  exact hG.2 _ (hmaps hq)

/-- **[BDDeS12, Property 1]**: `C[f]` is monogenic in `ℝ^{m+1} ∖ ℝᵐ`, `m ≥ 1`. -/
theorem isMonogenic_cauchyTransformL2 (hm : 0 < m) (f : L2) :
    IsMonogenicHS (cauchyTransformL2 m f) {q | q.2 ≠ 0} := by
  have hU := (isHardyUpperHS_cauchyTransformL2 hm f).1
  have hL := isMonogenicLower_cauchyTransformL2 hm f
  have ho : ∀ q : 𝔼 × ℝ, q.2 ≠ 0 → (0 < q.2 ∧ {p : 𝔼 × ℝ | 0 < p.2} ∈ 𝓝 q) ∨
      (q.2 < 0 ∧ {p : 𝔼 × ℝ | p.2 < 0} ∈ 𝓝 q) := fun q hq => by
    rcases hq.lt_or_gt with h | h
    · exact Or.inr ⟨h, (isOpen_lt continuous_snd continuous_const).mem_nhds h⟩
    · exact Or.inl ⟨h, (isOpen_lt continuous_const continuous_snd).mem_nhds h⟩
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · rcases ho q hq with ⟨h, hn⟩ | ⟨h, hn⟩
    · exact ((hU.1 q h).contDiffAt hn).contDiffWithinAt
    · exact ((hL.1 q h).contDiffAt hn).contDiffWithinAt
  · rcases ho q hq with ⟨h, -⟩ | ⟨h, -⟩
    · exact hU.2 q h
    · exact hL.2 q h

/-- **[BDDeS12, Property 9]**: `C[g] = P[g]` on `x₀ > 0` for `g ∈ H²(ℝᵐ)`. -/
theorem cauchyTransformL2_eq_poissonL2_of_mem {g : L2} (hg : g ∈ euclideanHardyL2 m)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) : cauchyTransformL2 m g q = poissonL2 m g q := by
  rw [cauchyTransformL2_eq_poissonL2 g hq, (mem_euclideanHardyL2_iff_cauchyPlusL2.1 hg)]

/-- The cone `{(x̲, x₀) | x₀ > 0, |x̲ − y̲| < αx₀}` with vertex `(y̲, 0)`, as a filter. -/
def coneHS (y : EuclideanSpace ℝ (Fin m)) (α : ℝ) : Filter (EuclideanSpace ℝ (Fin m) × ℝ) :=
  𝓝[{p | 0 < p.2 ∧ ‖p.1 - y‖ < α * p.2}] (y, 0)

/-- **[BDDeS12, Property 2]**: the non-tangential limit of `C[f]` is `C⁺[f]`, almost everywhere,
inside every cone. -/
theorem ae_tendsto_cauchyTransformL2 (f : L2) :
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneHS y α)
      (𝓝 (((cauchyPlusL2 m f : L2) : 𝔼 → CliffordC m) y)) := by
  filter_upwards [ae_tendsto_integral_halfSpacePoisson_nontangential (Lp.memLp (cauchyPlusL2 m f))]
    with y hy α hα
  refine (hy α hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (cauchyTransformL2_eq_poissonL2 f hp.1).symm

/-- **The boundary value** [BDDeS12, Property 7]: `F ∈ H²(ℝ₊^{m+1})` has a boundary value
`F⁺ ∈ H²(ℝᵐ)`, the limit of `F(·, x₀)` in `L²` and non-tangentially almost everywhere, and
`F = C[F⁺]` on `x₀ > 0`, `m ≥ 1`. -/
theorem IsHardyUpperHS.exists_boundary (hm : 0 < m) {F : 𝔼 × ℝ → CliffordC m}
    (hF : IsHardyUpperHS F) :
    ∃ g ∈ euclideanHardyL2 m, (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
      Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : 𝔼 → CliffordC m) y)) := by
  obtain ⟨⟨hc, hd⟩, hL, ⟨M, hM⟩⟩ := hF
  obtain ⟨G, hG, hdec, hrep, -⟩ := exists_eq_halfSpaceExt (n := m) (A := systemHS m) hm hc
    (fun q hq => (diracHS_eq_zero_iff F q).1 (hd q hq)) hL (fun z hz => hM ⟨z, hz, rfl⟩)
    systemHS_sq
  set g : L2 := 𝓕⁻ (hG.toLp G)
  have hFg : ((𝓕 g : L2) : 𝔼 → CliffordC m) =ᵐ[volume] G := by
    rw [fourier_fourierInv_eq]; exact hG.coeFn_toLp
  have hg : g ∈ euclideanHardyL2 m := by
    rw [mem_euclideanHardyL2_iff_halfSpaceProj]
    filter_upwards [hFg, hdec] with ξ h1 h2
    rw [h1]; exact h2
  have hFP : ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = poissonL2 m g q := fun q hq => by
    rw [hrep q hq, poissonL2_eq_halfSpaceExt g hq, halfSpaceExt_congr_ae hFg]
  refine ⟨g, hg, fun q hq => by rw [hFP q hq, cauchyTransformL2_eq_poissonL2_of_mem hg hq], ?_, ?_⟩
  · refine (tendsto_halfSpaceExt hG).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hrep (x, z) hz]
    rfl
  · filter_upwards [ae_tendsto_integral_halfSpacePoisson_nontangential (Lp.memLp g)] with y hy α hα
    refine (hy α hα).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hFP p hp.1).symm

/-! ## The isomorphism `H²(ℝ₊^{m+1}) ≅ H²(ℝᵐ)` and its subspaces -/

/-- **`L²` boundary values are unique**. -/
theorem eq_of_tendsto_L2 {F : 𝔼 × ℝ → CliffordC m} (hL : ∀ z, 0 < z → MemLp (fun x => F (x, z)) 2)
    {g g' : L2} (h₁ : Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (h₂ : Tendsto (fun z => ∫ x, ‖F (x, z) - (g' : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    g = g' :=
  Lp.ext (ae_eq_of_tendsto_integral_norm_sub_sq (V := fun z x => F (x, z)) hL (Lp.memLp g)
    (Lp.memLp g') h₁ h₂)

/-- The Cauchy transform of `g ∈ H²(ℝᵐ)` has `L²` boundary value `g`. -/
theorem tendsto_cauchyTransformL2 {g : L2} (hg : g ∈ euclideanHardyL2 m) :
    Tendsto (fun z => ∫ x, ‖cauchyTransformL2 m g (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_halfSpaceExt (Lp.memLp (𝓕 g))
  rw [Lp.toLp_coeFn, fourierInv_fourier_eq] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hz' : 0 < (x, z).2 := hz
  simp only
  rw [cauchyTransformL2_eq_poissonL2_of_mem hg hz', poissonL2_eq_halfSpaceExt g hz']

/-- **The boundary value of an `L`-valued function is `L`-valued**, `L` a pointwise operator. -/
theorem cliffordL2_eq_of_tendsto (L : Module.End ℝ Cl) {F : 𝔼 × ℝ → CliffordC m}
    (hL : ∀ z, 0 < z → MemLp (fun x => F (x, z)) 2)
    (hP : ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m L (F q) = F q) {g : L2}
    (h : Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    cliffordL2 m L g = g := by
  refine eq_of_tendsto_L2 hL ?_ h
  have hb : ∀ z, 0 < z → ∫ x, ‖F (x, z) - (cliffordL2 m L g : 𝔼 → CliffordC m) x‖ ^ 2 ≤
      ‖cliffordLift m L‖ ^ 2 * ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2 := fun z hz => by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((hL z hz).sub (Lp.memLp g)).integrable_norm_pow two_ne_zero |>.const_mul _) ?_
    filter_upwards [coeFn_ptwL2 (cliffordLift m L) g] with x hx
    rw [cliffordL2_apply, hx, ← mul_pow]
    calc ‖F (x, z) - cliffordLift m L ((g : 𝔼 → CliffordC m) x)‖ ^ 2
        = ‖cliffordLift m L (F (x, z) - (g : 𝔼 → CliffordC m) x)‖ ^ 2 := by
          rw [map_sub, hP (x, z) hz]
      _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) ((cliffordLift m L).le_opNorm _) 2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h.const_mul (‖cliffordLift m L‖ ^ 2))
    (Eventually.of_forall fun z => integral_nonneg fun x => by positivity)
    (eventually_nhdsWithin_of_forall fun z hz => hb z hz)

/-- **`H²(ℝ₊^{m+1}) ≅ H²(ℝᵐ)`**, for the functions with values in the range of a pointwise
operator `L` [BDDeS12, Properties 7, 10, 11, 12]: an `L`-valued `F ∈ H²(ℝ₊^{m+1})` has an
`L`-valued boundary value `F⁺ ∈ H²(ℝᵐ)`, in `L²` and non-tangentially, with `F = C[F⁺]`; every
`L`-valued `g ∈ H²(ℝᵐ)` is the boundary value of the `L`-valued `C[g] ∈ H²(ℝ₊^{m+1})`; and the
boundary value determines `F`. `m ≥ 1`. -/
theorem hardyUpperHS_iso (hm : 0 < m) (L : Module.End ℝ Cl) :
    (∀ F : 𝔼 × ℝ → CliffordC m, IsHardyUpperHS F →
      (∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m L (F q) = F q) →
      ∃ g ∈ euclideanHardyL2 m, cliffordL2 m L g = g ∧
        (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
        Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : 𝔼 → CliffordC m) y))) ∧
    (∀ g ∈ euclideanHardyL2 m, cliffordL2 m L g = g →
      IsHardyUpperHS (cauchyTransformL2 m g) ∧
        (∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m L (cauchyTransformL2 m g q) =
          cauchyTransformL2 m g q) ∧
        Tendsto (fun z => ∫ x, ‖cauchyTransformL2 m g (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2)
          (𝓝[>] 0) (𝓝 0)) ∧
    ∀ F : 𝔼 × ℝ → CliffordC m, IsHardyUpperHS F → ∀ g : L2,
      Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0) →
      ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q := by
  refine ⟨fun F hF hP => ?_, fun g hg hP => ?_, fun F hF g hlim q hq => ?_⟩
  · obtain ⟨g, hg, hC, hlim, hnt⟩ := hF.exists_boundary hm
    exact ⟨g, hg, cliffordL2_eq_of_tendsto L hF.2.1 hP hlim, hC, hlim, hnt⟩
  · refine ⟨isHardyUpperHS_cauchyTransformL2 hm g, fun q hq => ?_, tendsto_cauchyTransformL2 hg⟩
    rw [cauchyTransformL2_eq_poissonL2_of_mem hg hq, ← poissonL2_cliffordL2 L g hq, hP]
  · obtain ⟨g', -, hC, hlim', -⟩ := hF.exists_boundary hm
    rw [hC q hq, eq_of_tendsto_L2 hF.2.1 hlim' hlim]

/-! ## The wedge and dot parts of the Cauchy transform -/

/-- `(1/a_{m+1})(x̲ ∧ ·)/|x|^{m+1}` (`K = vectorOuterLin`) or `(1/a_{m+1})(x̲ · ·)/|x|^{m+1}`
(`K = vectorInnerLin`), at `x = (x̲, x₀)`. -/
def partKernelHS (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (t : ℝ) (u : 𝔼) :
    CliffordC m →L[ℂ] CliffordC m :=
  (((sphereAreaHS m)⁻¹ * ((t ^ 2 + ‖u‖ ^ 2) ^ (((m : ℝ) + 1) / 2))⁻¹ : ℝ) : ℂ) •
    cliffordLift m (K (spatialVec u))

/-- `∫ (1/a_{m+1})((x̲ − y̲) ∧ f(y̲))/|x − y̲|^{m+1} dy̲`, or with `·` for `K = vectorInnerLin`. -/
def partTransformL2 (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (f : L2) (q : 𝔼 × ℝ) :
    CliffordC m :=
  ∫ y, partKernelHS K q.2 (q.1 - y) (f y)

theorem partKernelHS_apply (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (t : ℝ) (u : 𝔼)
    (w : CliffordC m) :
    partKernelHS K t u w = ∑ j : Fin m, (2⁻¹ : ℂ) •
      cliffordLift m (K (standardBasisVector j.succ)) (halfSpaceConjPoisson m j t u • w) := by
  rw [partKernelHS, FunLike.coe_smul, Pi.smul_apply, spatialVec, map_sum, map_sum,
    FunLike.coe_sum, Finset.sum_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, cliffordLift_smul, FunLike.coe_smul, Pi.smul_apply, smul_smul,
    ← Complex.coe_smul (halfSpaceConjPoisson m j t u) w, map_smul, smul_smul, halfSpaceConjPoisson,
    inv_sphereAreaHS]
  congr 1
  push_cast
  ring

/-- `∫ (1/a)((x̲ − y̲) K f(y̲))/|x − y̲|^{m+1} = −½P[∑ⱼ K(ēⱼ) Rⱼ f]` for `x₀ > 0`. -/
theorem partTransformL2_eq (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (f : L2) {q : 𝔼 × ℝ}
    (hq : 0 < q.2) :
    partTransformL2 K f q = -(2⁻¹ : ℂ) • halfSpaceExt (fun ξ => hilbertScalar ξ •
      cliffordLift m (K (spatialVec ξ)) (((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) q := by
  have hQ := fun j : Fin m => integrable_halfSpaceConjPoisson_smul j (Lp.memLp f) hq q.1
  have hY : ∀ j : Fin m, Integrable (fun y => (2⁻¹ : ℂ) • cliffordLift m
      (K (standardBasisVector j.succ)) (halfSpaceConjPoisson m j q.2 (q.1 - y) • f y)) := fun j =>
    ((cliffordLift m (K (standardBasisVector j.succ))).integrable_comp (hQ j)).smul (2⁻¹ : ℂ)
  simp only [partTransformL2, partKernelHS_apply]
  rw [integral_finsetSum _ fun j _ => hY j]
  have hS : ∀ j : Fin m, MemLp (fun ξ => rieszCoordSymbol j ξ •
      ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) 2 := fun j => memLp_rieszCoordSymbol_smul j (𝓕 f)
  have e : (fun ξ => hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))
      (((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) = fun ξ => ∑ j : Fin m, (-1 : ℂ) •
        cliffordLift m (K (standardBasisVector j.succ))
          (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ) := by
    funext ξ
    change (hilbertScalar ξ • cliffordLift m (K (spatialVec ξ))) _ = _
    rw [← sum_rieszCoordSymbol_smul_cliffordLift K ξ, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_neg, cliffordLift_neg, FunLike.coe_smul, Pi.smul_apply, neg_apply, map_smul,
      neg_one_smul, smul_neg]
  have hS' : ∀ j : Fin m, MemLp (fun ξ => (-1 : ℂ) • cliffordLift m (K (standardBasisVector j.succ))
      (rieszCoordSymbol j ξ • ((𝓕 f : L2) : 𝔼 → CliffordC m) ξ)) 2 := fun j => by
    have := ((cliffordLift m (K (standardBasisVector j.succ))).comp_memLp' (hS j)).const_smul
      (-1 : ℂ)
    exact this
  rw [e, halfSpaceExt_sum _ (fun j _ => (hS' j).halfSpaceSymbol) hq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_smul, (cliffordLift m _).integral_comp_comm (hQ j),
    integral_conjPoisson_eq_halfSpaceExt j f hq, halfSpaceExt_smul,
    halfSpaceExt_clm _ (hS j).halfSpaceSymbol hq, smul_smul]
  norm_num

theorem coeFn_fourier_hilbertPlusL2 (g : L2) :
    ((𝓕 (hilbertPlusL2 m g) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => hilbertPlusSymbol m ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) := by
  rw [hilbertPlusL2_eq, fourier_opFourierMultiplierL2]
  exact coeFn_opSymbolMulL2 isL2Symbol_hilbertPlusSymbol _

theorem coeFn_fourier_hilbertMinusL2 (g : L2) :
    ((𝓕 (hilbertMinusL2 m g) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => hilbertMinusSymbol m ξ (((𝓕 g : L2) : 𝔼 → CliffordC m) ξ) := by
  rw [hilbertMinusL2_eq, fourier_opFourierMultiplierL2]
  exact coeFn_opSymbolMulL2 isL2Symbol_hilbertMinusSymbol _

/-- `∫ (1/a)((x̲ − y̲) ∧ f(y̲))/|x − y̲|^{m+1} dy̲ = −½P[H⁺f]` for `x₀ > 0`. -/
theorem partTransformL2_wedge (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    partTransformL2 (vectorOuterLin m) f q = -(2⁻¹ : ℂ) • poissonL2 m (hilbertPlusL2 m f) q := by
  rw [partTransformL2_eq _ f hq, poissonL2_eq_halfSpaceExt _ hq,
    halfSpaceExt_congr_ae (coeFn_fourier_hilbertPlusL2 f)]
  rfl

/-- `∫ (1/a)((x̲ − y̲) · f(y̲))/|x − y̲|^{m+1} dy̲ = −½P[H⁻f]` for `x₀ > 0`. -/
theorem partTransformL2_dot (f : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    partTransformL2 (vectorInnerLin m) f q = -(2⁻¹ : ℂ) • poissonL2 m (hilbertMinusL2 m f) q := by
  rw [partTransformL2_eq _ f hq, poissonL2_eq_halfSpaceExt _ hq,
    halfSpaceExt_congr_ae (coeFn_fourier_hilbertMinusL2 f)]
  rfl

/-- The Poisson transform has non-tangential limits almost everywhere. -/
theorem ae_tendsto_poissonL2 (g : L2) :
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (poissonL2 m g) (coneHS y α) (𝓝 ((g : 𝔼 → CliffordC m) y)) :=
  ae_tendsto_integral_halfSpacePoisson_nontangential (Lp.memLp g)

/-- **[BDDeS12, Remark 1]**: the wedge and dot parts of the Cauchy transform,
`−ē₀∫ (1/a)((x̲ − y̲) ∧ f)/|x − y̲|^{m+1}` and the same with `·`, tend non-tangentially to
`½ē₀H⁺[f]` and `½ē₀H⁻[f]`. -/
theorem ae_tendsto_partTransformL2 (f : L2) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (fun q => -cliffordLift m (conjGenZeroOp m)
      (partTransformL2 (vectorOuterLin m) f q)) (coneHS y α)
        (𝓝 ((2⁻¹ : ℂ) • cliffordLift m (conjGenZeroOp m)
          (((hilbertPlusL2 m f : L2) : 𝔼 → CliffordC m) y)))) ∧
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (fun q => -cliffordLift m (conjGenZeroOp m)
      (partTransformL2 (vectorInnerLin m) f q)) (coneHS y α)
        (𝓝 ((2⁻¹ : ℂ) • cliffordLift m (conjGenZeroOp m)
          (((hilbertMinusL2 m f : L2) : 𝔼 → CliffordC m) y))) := by
  constructor
  · filter_upwards [ae_tendsto_poissonL2 (hilbertPlusL2 m f)] with y hy α hα
    have h := ((cliffordLift m (conjGenZeroOp m)).continuous.tendsto _).comp
      ((hy α hα).const_smul (2⁻¹ : ℂ))
    rw [map_smul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [Function.comp_apply]
    rw [partTransformL2_wedge f hp.1, neg_smul, map_neg, neg_neg]
  · filter_upwards [ae_tendsto_poissonL2 (hilbertMinusL2 m f)] with y hy α hα
    have h := ((cliffordLift m (conjGenZeroOp m)).continuous.tendsto _).comp
      ((hy α hα).const_smul (2⁻¹ : ℂ))
    rw [map_smul] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    simp only [Function.comp_apply]
    rw [partTransformL2_dot f hp.1, neg_smul, map_neg, neg_neg]

/-! ## Remark 4: the Stein–Weiss conjugate system -/

theorem poissonL2_sum {κ : Type*} (s : Finset κ) (g : κ → L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    poissonL2 m (∑ i ∈ s, g i) q = ∑ i ∈ s, poissonL2 m (g i) q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := poissonL2_smul (m := m) 0 0 q
    rwa [zero_smul, zero_smul] at h
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, poissonL2_add _ _ hq, ih]

theorem coeFn_fourier_rieszL2 (j : Fin m) (g : L2) :
    ((𝓕 (rieszL2 m j g) : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
      fun ξ => rieszCoordSymbol j ξ • ((𝓕 g : L2) : 𝔼 → CliffordC m) ξ := by
  rw [rieszL2, fourier_opFourierMultiplierL2]
  filter_upwards [coeFn_opSymbolMulL2 (isL2Symbol_cliffordRieszSymbol j) (𝓕 g)] with ξ h
  rw [h]
  rfl

/-- **[BDDeS12, Remark 4]**, the formula: for `v₀ ∈ L₂⁻(ℝᵐ; ℂ^{(0)}_m)`,
`C[H⁺[v₀] + ē₀v₀] = P[H⁺[v₀] + ē₀v₀] = ē₀P[v₀] + ∑ⱼ ēⱼP[Rⱼ[v₀]]`, `m ≥ 1`. -/
theorem cauchyTransformL2_hardyTildeBL2_scalar (hm : 0 < m) {v : L2} (hv : v ∈ minusL2 m 0)
    {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m (hardyTildeBL2 m v) q = poissonL2 m (hardyTildeBL2 m v) q ∧
      poissonL2 m (hardyTildeBL2 m v) q = cliffordLift m (conjGenZeroOp m) (poissonL2 m v q) +
        ∑ j : Fin m, cliffordLift m (conjGenOp m j.succ) (poissonL2 m (rieszL2 m j v) q) := by
  have hmem := hardyTildeBL2_mem hm (r := 1) one_pos (by simpa using hv)
  refine ⟨cauchyTransformL2_eq_poissonL2_of_mem (Submodule.mem_inf.1 hmem).1 hq, ?_⟩
  obtain ⟨-, -, hM⟩ := mem_minusL2.1 hv
  have hH : hilbertPlusL2 m v = hilbertL2 m v := by rw [hilbertL2_eq_add, hM, add_zero]
  rw [hardyTildeBL2_apply, hH, poissonL2_add _ _ hq, poissonL2_cliffordL2 _ _ hq, add_comm,
    hilbertL2, FunLike.coe_sum, Finset.sum_apply, poissonL2_sum _ _ hq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  exact poissonL2_cliffordL2 _ _ hq

theorem fderiv_poissonL2 (g : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (poissonL2 m g) q = fderiv ℝ (halfSpaceExt ((𝓕 g : L2) : 𝔼 → CliffordC m)) q := by
  have hS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd
  exact Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hS.mem_nhds hq)
    fun p hp => poissonL2_eq_halfSpaceExt g hp)

theorem fderiv_poissonL2_rieszL2 (j : Fin m) (g : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (poissonL2 m (rieszL2 m j g)) q = fderiv ℝ (halfSpaceExt (fun ξ =>
      rieszCoordSymbol j ξ • ((𝓕 g : L2) : 𝔼 → CliffordC m) ξ)) q := by
  rw [fderiv_poissonL2 _ hq, halfSpaceExt_congr_ae (coeFn_fourier_rieszL2 j g)]

/-- **[BDDeS12, Remark 4]**: `(P[v₀], P[R₁v₀], …, P[Rₘv₀])` is a system of conjugate harmonic
functions in the sense of Stein and Weiss: `∂_{x₀}P[v₀] + ∑ⱼ ∂ⱼP[Rⱼv₀] = 0`,
`∂ⱼP[v₀] = ∂_{x₀}P[Rⱼv₀]` and `∂ₖP[Rⱼv₀] = ∂ⱼP[Rₖv₀]`, for every `v₀ ∈ L²`, on `x₀ > 0`. -/
theorem steinWeiss_poissonL2_rieszL2 (v : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (poissonL2 m v) q (0, 1) +
        ∑ j : Fin m, fderiv ℝ (poissonL2 m (rieszL2 m j v)) q (EuclideanSpace.single j 1, 0) = 0 ∧
      (∀ j : Fin m, fderiv ℝ (poissonL2 m v) q (EuclideanSpace.single j 1, 0) =
        fderiv ℝ (poissonL2 m (rieszL2 m j v)) q (0, 1)) ∧
      ∀ j k : Fin m, fderiv ℝ (poissonL2 m (rieszL2 m j v)) q (EuclideanSpace.single k 1, 0) =
        fderiv ℝ (poissonL2 m (rieszL2 m k v)) q (EuclideanSpace.single j 1, 0) := by
  have hV := Lp.memLp (𝓕 v)
  have hS := fun j : Fin m => memLp_rieszCoordSymbol_smul j (𝓕 v)
  simp only [fderiv_poissonL2_rieszL2 _ _ hq]
  simp only [fderiv_poissonL2 _ hq]
  simp only [fderiv_halfSpaceExt hV.halfSpaceSymbol hq,
    fderiv_halfSpaceExt (hS _).halfSpaceSymbol hq]
  set V := ((𝓕 v : L2) : 𝔼 → CliffordC m)
  have hsum : ∀ ξ : 𝔼, ∑ j : Fin m, (ξ j : ℂ) * rieszCoordSymbol j ξ = -Complex.I * (‖ξ‖ : ℂ) := by
    intro ξ
    rcases eq_or_ne ξ 0 with rfl | h0
    · simp [rieszCoordSymbol_apply]
    have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    have hr : ∑ j : Fin m, ξ j ^ 2 = ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    have hc : ∑ j : Fin m, ((ξ j : ℂ)) ^ 2 = (‖ξ‖ : ℂ) ^ 2 := by exact_mod_cast hr
    simp only [rieszCoordSymbol_apply]
    push_cast
    rw [show ∑ j : Fin m, (ξ j : ℂ) * (-Complex.I * ((ξ j : ℂ) / (‖ξ‖ : ℂ))) =
      -Complex.I / (‖ξ‖ : ℂ) * ∑ j : Fin m, ((ξ j : ℂ)) ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hc]
    field_simp
  have hI := fun (w : 𝔼) (t : ℝ) =>
    integrable_fderiv_halfSpaceExt_integrand hV.halfSpaceSymbol hq w t
  have hIS := fun (j : Fin m) (w : 𝔼) (t : ℝ) =>
    integrable_fderiv_halfSpaceExt_integrand (hS j).halfSpaceSymbol hq w t
  refine ⟨?_, fun j => Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) q.1,
    fun j k => Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) q.1⟩
  · rw [← fourierInv_sum_of_integrable _ (fun j _ => hIS j _ _),
      ← fourierInv_add_of_integrable (hI _ _) (integrable_finsetSum _ fun j _ => hIS j _ _)]
    have h0 : ∀ ξ : 𝔼, ((2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ ξ (0 : 𝔼) : ℝ) : ℂ) -
        ((2 * Real.pi * ‖ξ‖ * 1 : ℝ) : ℂ)) *
          ((Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ)) • V ξ + ∑ j : Fin m,
        ((2 * (Real.pi : ℂ) * Complex.I * ((inner ℝ ξ (EuclideanSpace.single j 1) : ℝ) : ℂ) -
          ((2 * Real.pi * ‖ξ‖ * 0 : ℝ) : ℂ)) *
            ((Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ)) • (rieszCoordSymbol j ξ • V ξ) = 0 := by
      intro ξ
      generalize ((Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ) = e
      simp only [inner_zero_right, EuclideanSpace.inner_single_right, smul_smul, ← Finset.sum_smul,
        ← add_smul]
      convert zero_smul ℂ (V ξ) using 2
      have := hsum ξ
      simp only [conj_trivial, one_mul, Complex.ofReal_zero, mul_zero, zero_sub, mul_one,
        sub_zero]
      rw [show ∑ j : Fin m, 2 * (Real.pi : ℂ) * Complex.I * ((ξ j : ℝ) : ℂ) * e *
          rieszCoordSymbol j ξ = 2 * Real.pi * Complex.I * e *
            ∑ j : Fin m, (ξ j : ℂ) * rieszCoordSymbol j ξ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, this]
      push_cast
      linear_combination (-2 * (Real.pi : ℂ) * ‖ξ‖ * e) * Complex.I_mul_I
    refine (Real.fourierInv_congr_ae (Filter.Eventually.of_forall h0) q.1).trans ?_
    simp [Real.fourierInv_eq]
  · have h := rieszCoordSymbol_mul_norm j ξ
    simp only [inner_zero_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
      smul_smul, Complex.ofReal_zero, mul_zero, sub_zero, zero_sub, mul_one]
    congr 1
    generalize ((Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ) = e
    push_cast
    linear_combination (2 * (Real.pi : ℂ) * e) * h
  · simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_smul,
      Complex.ofReal_zero, mul_zero, sub_zero, rieszCoordSymbol_apply]
    congr 1
    generalize ((Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ) = e
    push_cast
    ring

/-! ## Remark 5: `H⁺[u] = 0` and `∂⁺_{x̲}P[u] = 0` -/

/-- `∂⁺_{x̲}F = ∑ⱼ e_{j+1} ∧ ∂ⱼF`, the wedge part of the spatial Dirac operator. -/
def spatialDiracPlusHS (F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m)
    (q : EuclideanSpace ℝ (Fin m) × ℝ) : CliffordC m :=
  ∑ j : Fin m, cliffordLift m (wedgeOp j.succ) (fderiv ℝ F q (EuclideanSpace.single j 1, 0))

theorem cliffordLift_vectorOuterL_spatialVec (ξ : 𝔼) :
    cliffordLift m (vectorOuterL (spatialVec ξ)) =
      ∑ j : Fin m, ((ξ j : ℝ) : ℂ) • cliffordLift m (wedgeOp j.succ) := by
  change cliffordLift m (vectorOuterLin m (spatialVec ξ)) = _
  simp only [spatialVec, map_sum, map_smul, cliffordLift_smul]
  rfl

/-- `∂⁺_{x̲}P[u](·, x₀) = 𝓕⁻(2π|ξ|e^{−2π|ξ|x₀}𝓕[H⁺u])`. -/
theorem spatialDiracPlusHS_poissonL2 (u : L2) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    spatialDiracPlusHS (poissonL2 m u) q = 𝓕⁻ (fun ξ => ((2 * Real.pi * ‖ξ‖ *
      Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ) •
        ((𝓕 (hilbertPlusL2 m u) : L2) : 𝔼 → CliffordC m) ξ) q.1 := by
  have hV := Lp.memLp (𝓕 u)
  have hI := fun (j : Fin m) => integrable_fderiv_halfSpaceExt_integrand hV.halfSpaceSymbol hq
    (EuclideanSpace.single j 1) 0
  simp only [spatialDiracPlusHS, fderiv_poissonL2 _ hq, fderiv_halfSpaceExt hV.halfSpaceSymbol hq]
  rw [Finset.sum_congr rfl fun j _ => continuousLinearMap_apply_fourierInv _ (hI j) q.1,
    ← fourierInv_sum_of_integrable _ fun j _ => (cliffordLift m (wedgeOp j.succ)).integrable_comp
      (hI j)]
  have hae : (fun ξ => ((2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ) •
      hilbertPlusSymbol m ξ (((𝓕 u : L2) : 𝔼 → CliffordC m) ξ)) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * q.2)) : ℝ) : ℂ) •
        ((𝓕 (hilbertPlusL2 m u) : L2) : 𝔼 → CliffordC m) ξ :=
    (coeFn_fourier_hilbertPlusL2 u).mono fun ξ hξ => by simp only [hξ]
  refine (Real.fourierInv_congr_ae (Filter.Eventually.of_forall fun ξ => ?_) q.1).trans
    (Real.fourierInv_congr_ae hae q.1)
  simp only [EuclideanSpace.inner_single_right, conj_trivial, one_mul, map_smul,
    Complex.ofReal_zero, mul_zero, sub_zero, hilbertPlusSymbol, FunLike.coe_smul, Pi.smul_apply,
    smul_smul, cliffordLift_vectorOuterL_spatialVec, FunLike.coe_sum, Finset.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rcases eq_or_ne ξ 0 with rfl | h0
  · simp
  · have hn : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
    push_cast
    field_simp
    rw [Complex.ofReal_div, Complex.ofReal_one, mul_assoc, mul_one_div_cancel hn, mul_one]

theorem mul_exp_neg_lt_one (y : ℝ) : y * Real.exp (-y) < 1 := by
  have h := Real.add_one_le_exp y
  have hp := Real.exp_pos y
  rw [Real.exp_neg, mul_inv_lt_iff₀ hp]
  linarith

/-- **[BDDeS12, Remark 5]** corrected: for `u ∈ L²` and `U = P[u]`, `H⁺[u] = 0` **iff**
`∂⁺_{x̲}U = 0` in `x₀ > 0`, `m ≥ 1`. -/
theorem hilbertPlusL2_eq_zero_iff (hm : 0 < m) (u : L2) :
    hilbertPlusL2 m u = 0 ↔ ∀ q : 𝔼 × ℝ, 0 < q.2 → spatialDiracPlusHS (poissonL2 m u) q = 0 := by
  constructor
  · intro h q hq
    rw [spatialDiracPlusHS_poissonL2 u hq, h]
    have h0 : ((𝓕 (0 : L2) : L2) : 𝔼 → CliffordC m) =ᵐ[volume] 0 := by
      rw [show 𝓕 (0 : L2) = 0 from (Lp.fourierTransformₗᵢ _ _).map_zero]
      exact Lp.coeFn_zero _ _ _
    rw [Real.fourierInv_congr_ae (h0.mono fun ξ hξ => by rw [hξ, Pi.zero_apply, smul_zero]) q.1]
    simp [Real.fourierInv_eq]
  · intro h
    set Hh := ((𝓕 (hilbertPlusL2 m u) : L2) : 𝔼 → CliffordC m)
    set c : 𝔼 → ℝ := fun ξ => 2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * 1))
    have hc1 : ∀ ξ, ‖((c ξ : ℝ) : ℂ)‖ ≤ 1 := fun ξ => by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have := mul_exp_neg_lt_one (2 * Real.pi * ‖ξ‖)
      simp only [c, mul_one]
      linarith
    have hm' : AEStronglyMeasurable (fun ξ => ((c ξ : ℝ) : ℂ)) volume :=
      (by fun_prop : Continuous fun ξ : 𝔼 => ((c ξ : ℝ) : ℂ)).aestronglyMeasurable
    have hK2 : MemLp (fun ξ => ((c ξ : ℝ) : ℂ) • Hh ξ) 2 :=
      (Lp.memLp _).of_le (hm'.smul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun ξ => by
        rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hc1 ξ))
    have hK1 : Integrable (fun ξ => ((c ξ : ℝ) : ℂ) • Hh ξ) :=
      ((integrable_one_add_norm_mul_exp_mul_norm (Lp.memLp (𝓕 (hilbertPlusL2 m u))) one_pos).const_mul
        (2 * Real.pi)).mono' (hm'.smul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun ξ => by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          simp only [c]
          have he := (Real.exp_pos (-(2 * Real.pi * ‖ξ‖ * 1))).le
          have hp : 0 ≤ 2 * Real.pi := by positivity
          calc 2 * Real.pi * ‖ξ‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * 1)) * ‖Hh ξ‖
              = 2 * Real.pi * (‖ξ‖ * Real.exp (-(2 * Real.pi * ‖ξ‖ * 1)) * ‖Hh ξ‖) := by ring
            _ ≤ 2 * Real.pi * ((1 + ‖ξ‖) * Real.exp (-(2 * Real.pi * ‖ξ‖ * 1)) * ‖Hh ξ‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (le_add_of_nonneg_left zero_le_one) he) (norm_nonneg _)) hp)
    have hzero : ∀ x : 𝔼, 𝓕⁻ (fun ξ => ((c ξ : ℝ) : ℂ) • Hh ξ) x = 0 := fun x => by
      have := h (x, 1) one_pos
      rw [spatialDiracPlusHS_poissonL2 u (show (0 : ℝ) < (x, (1 : ℝ)).2 from one_pos)] at this
      exact this
    have hL : (𝓕⁻ (hK2.toLp _) : L2) = 0 := by
      refine Lp.ext ?_
      filter_upwards [coeFn_fourierInv_toLp_ae_eq hK1 hK2, Lp.coeFn_zero (CliffordC m) 2
        (volume : Measure 𝔼)] with x h1 h2
      rw [h1, h2, hzero]; rfl
    have hT : hK2.toLp _ = 0 := by
      have := congrArg (fun y : L2 => 𝓕 y) hL
      simp only [fourier_fourierInv_eq] at this
      rw [this]; exact (Lp.fourierTransformₗᵢ _ _).map_zero
    have hae : Hh =ᵐ[volume] 0 := by
      have h1 := Lp.eq_zero_iff_ae_eq_zero.1 hT
      filter_upwards [h1, hK2.coeFn_toLp, ae_ne_zero hm] with ξ hξ' hξ'' hne
      have hξ : ((c ξ : ℝ) : ℂ) • Hh ξ = 0 := by rw [← hξ'', hξ']; rfl
      have hc : ((c ξ : ℝ) : ℂ) ≠ 0 := by
        simp only [c, ne_eq, Complex.ofReal_eq_zero]
        have := Real.pi_pos
        have := norm_pos_iff.2 hne
        positivity
      exact (smul_eq_zero.1 hξ).resolve_left hc
    have hF : (𝓕 (hilbertPlusL2 m u) : L2) = 0 := by
      exact Lp.eq_zero_iff_ae_eq_zero.2 hae
    have := congrArg (fun y : L2 => 𝓕⁻ y) hF
    simpa only [fourierInv_fourier_eq, show 𝓕⁻ (0 : L2) = 0 from
      (Lp.fourierTransformₗᵢ _ _).symm.map_zero] using this

/-- **[BDDeS12, Remark 5]** as printed: "the condition `H⁺[u_r] = 0` implies `∂⁺_{x̲}U_r = 0`,
**but not conversely**" — the converse holds: no `u ∈ L²(ℝᵐ; ℂ^{(r)}_m)` has `∂⁺_{x̲}P[u] = 0`
and `H⁺[u] ≠ 0`, `m ≥ 1`. -/
theorem not_exists_remark5_printed (hm : 0 < m) :
    ¬ ∃ r : ℕ, ∃ u ∈ spatialGradeL2 m r, (∀ q : 𝔼 × ℝ, 0 < q.2 →
      spatialDiracPlusHS (poissonL2 m u) q = 0) ∧ hilbertPlusL2 m u ≠ 0 := by
  rintro ⟨r, u, -, h1, h2⟩
  exact h2 ((hilbertPlusL2_eq_zero_iff hm u).2 h1)

/-! ## Proposition 3: conjugate harmonics -/

/-- **`Harm²(ℝ₊^{m+1})` with values in the range of `L`** [BDDeS12, Definition 2]: harmonic in
`x₀ > 0` (of class `C²`, `ΔU = 0`), `L`-valued, with `sup_{x₀>0} ∫|U(x̲, x₀)|² dx̲ < ∞`. -/
def IsHarmonicHardyHS (L : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)))
    (U : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) : Prop :=
  ContDiffOn ℝ 2 U {q | 0 < q.2} ∧ (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
    halfSpaceLaplacian U q = 0) ∧
    (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cliffordLift m L (U q) = U q) ∧
    (∀ z, 0 < z → MemLp (fun x => U (x, z)) 2) ∧
    BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖U (x, z)‖ ^ 2}

theorem IsHarmonicHardyHS.valued {L : Module.End ℝ Cl} {U : 𝔼 × ℝ → CliffordC m}
    (hU : IsHarmonicHardyHS L U) {q : 𝔼 × ℝ} (hq : 0 < q.2) : cliffordLift m L (U q) = U q :=
  hU.2.2.1 q hq

theorem IsHarmonicHardyHS.memLp {L : Module.End ℝ Cl} {U : 𝔼 × ℝ → CliffordC m}
    (hU : IsHarmonicHardyHS L U) : ∀ z, 0 < z → MemLp (fun x => U (x, z)) 2 :=
  hU.2.2.2.1

/-- A pointwise operator carries `L²` boundary values along. -/
theorem tendsto_cliffordLift_L2 (L : Module.End ℝ Cl) {F : 𝔼 × ℝ → CliffordC m}
    (hL : ∀ z, 0 < z → MemLp (fun x => F (x, z)) 2) {g : L2}
    (h : Tendsto (fun z => ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z => ∫ x, ‖cliffordLift m L (F (x, z)) -
      (cliffordL2 m L g : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have hb : ∀ z, 0 < z → ∫ x, ‖cliffordLift m L (F (x, z)) -
      (cliffordL2 m L g : 𝔼 → CliffordC m) x‖ ^ 2 ≤
      ‖cliffordLift m L‖ ^ 2 * ∫ x, ‖F (x, z) - (g : 𝔼 → CliffordC m) x‖ ^ 2 := fun z hz => by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((hL z hz).sub (Lp.memLp g)).integrable_norm_pow two_ne_zero |>.const_mul _) ?_
    filter_upwards [coeFn_ptwL2 (cliffordLift m L) g] with x hx
    rw [cliffordL2_apply, hx, ← map_sub, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((cliffordLift m L).le_opNorm _) 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using h.const_mul (‖cliffordLift m L‖ ^ 2))
    (Eventually.of_forall fun z => integral_nonneg fun x => by positivity)
    (eventually_nhdsWithin_of_forall fun z hz => hb z hz)

theorem cliffordLift_reOp_of {L : Module.End ℝ Cl} {w : CliffordC m}
    (h : cliffordLift m (reOp m * L) w = w) : cliffordLift m (reOp m) w = w := by
  conv_lhs => rw [← h]
  rw [cliffordLift_cliffordLift, ← mul_assoc, reOp_mul_reOp, h]

theorem cliffordLift_gradeOp_of {r : ℕ} {w : CliffordC m}
    (h : cliffordLift m (reOp m * gradeOp m r) w = w) : cliffordLift m (gradeOp m r) w = w := by
  have hc : gradeOp m r * reOp m = reOp m * gradeOp m r :=
    LinearMap.ext fun a => gradeProj_reOp r a
  conv_lhs => rw [← h]
  rw [cliffordLift_cliffordLift, ← mul_assoc, hc, mul_assoc, gradeOp_mul_gradeOp]
  simp only [↓reduceIte]
  exact h

theorem cliffordLift_reOp_conjGenZeroOp (w : CliffordC m) :
    cliffordLift m (reOp m) (cliffordLift m (conjGenZeroOp m) w) = -cliffordLift m (imOp m) w := by
  rw [cliffordLift_cliffordLift, ← neg_apply, ← map_neg]
  congr 2
  exact LinearMap.ext fun a => reOp_conjGenZeroOp a

theorem cliffordLift_imOp_conjGenZeroOp (w : CliffordC m) :
    cliffordLift m (imOp m) (cliffordLift m (conjGenZeroOp m) w) = cliffordLift m (reOp m) w := by
  rw [cliffordLift_cliffordLift]
  congr 2
  exact LinearMap.ext fun a => imOp_conjGenZeroOp a

theorem cliffordLift_imOp_reOp (w : CliffordC m) :
    cliffordLift m (imOp m) (cliffordLift m (reOp m) w) = 0 := by
  rw [cliffordLift_cliffordLift, show imOp m * reOp m = 0 from
    LinearMap.ext fun a => imOp_reOp a, map_zero]
  rfl

/-- **[BDDeS12, Proposition 3]**, "only if": if `U ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r)}_m)` has `L²` boundary
value `u` and a conjugate harmonic `ē₀V`, `V ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r−1)}_m)`, `U + ē₀V`
monogenic in `H²(ℝ₊^{m+1})`, then `H⁺[u] = 0`; `0 < r`, `m ≥ 1`. -/
theorem hilbertPlusL2_eq_zero_of_conjugate (hm : 0 < m) {r : ℕ} (hr : 0 < r)
    {U V : 𝔼 × ℝ → CliffordC m} (hU : IsHarmonicHardyHS (reOp m * gradeOp m r) U)
    (hV : IsHarmonicHardyHS (reOp m * gradeOp m (r - 1)) V) {u : L2}
    (hu : u ∈ spatialGradeL2 m r)
    (hlim : Tendsto (fun z => ∫ x, ‖U (x, z) - (u : 𝔼 → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hF : IsHardyUpperHS (fun q => U q + cliffordLift m (conjGenZeroOp m) (V q))) :
    hilbertPlusL2 m u = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hV
  obtain ⟨g, hg, -, hgl, -⟩ := hF.exists_boundary hm
  have hUR : ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m (reOp m) (U q) = U q := fun q hq =>
    cliffordLift_reOp_of (hU.valued hq)
  have hVR : ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m (reOp m) (V q) = V q := fun q hq =>
    cliffordLift_reOp_of (hV.valued hq)
  have hRe : ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m (reOp m)
      (U q + cliffordLift m (conjGenZeroOp m) (V q)) = U q := fun q hq => by
    rw [map_add, hUR q hq, cliffordLift_reOp_conjGenZeroOp, ← hVR q hq, cliffordLift_imOp_reOp,
      neg_zero, add_zero]
  have hIm : ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m (imOp m)
      (U q + cliffordLift m (conjGenZeroOp m) (V q)) = V q := fun q hq => by
    rw [map_add, ← hUR q hq, cliffordLift_imOp_reOp, cliffordLift_imOp_conjGenZeroOp, hVR q hq,
      zero_add]
  -- `Re g = u`
  have h1 := tendsto_cliffordLift_L2 (F := fun q => U q + cliffordLift m (conjGenZeroOp m) (V q))
    (reOp m) hF.2.1 hgl
  have h1' : Tendsto (fun z => ∫ x, ‖U (x, z) - (cliffordL2 m (reOp m) g : 𝔼 → CliffordC m) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hRe (x, z) hz]
  have hReg : cliffordL2 m (reOp m) g = u := eq_of_tendsto_L2 hU.memLp h1' hlim
  -- `[Im g]_k = Im g`
  have h2 := tendsto_cliffordLift_L2 (F := fun q => U q + cliffordLift m (conjGenZeroOp m) (V q))
    (imOp m) hF.2.1 hgl
  have h2' : Tendsto (fun z => ∫ x, ‖V (x, z) - (cliffordL2 m (imOp m) g : 𝔼 → CliffordC m) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hIm (x, z) hz]
  have hImg : cliffordL2 m (gradeOp m k) (cliffordL2 m (imOp m) g) = cliffordL2 m (imOp m) g :=
    cliffordL2_eq_of_tendsto (gradeOp m k) hV.memLp
      (fun q hq => cliffordLift_gradeOp_of (hV.valued hq)) h2'
  calc hilbertPlusL2 m u = cliffordL2 m (gradeOp m (k + 1 + 1)) (hilbertL2 m u) :=
        (gradeL2_succ_hilbertL2 (Submodule.mem_inf.1 hu).2).symm
    _ = cliffordL2 m (gradeOp m (k + 1 + 1)) (cliffordL2 m (imOp m) g) := by
        rw [← hReg, imL2_eq_hilbertL2_reL2 hg]
    _ = cliffordL2 m (gradeOp m (k + 1 + 1)) (cliffordL2 m (gradeOp m k)
          (cliffordL2 m (imOp m) g)) := by rw [hImg]
    _ = 0 := by rw [gradeL2_gradeL2]; simp only [show k + 1 + 1 ≠ k by omega, ↓reduceIte]

/-- **[BDDeS12, Proposition 3]**, "if", in its monogenic part: for `u ∈ L₂⁺(ℝᵐ; ℂ^{(r)}_m)`,
`ē₀V = ē₀P[H[u]]` makes `P[u] + ē₀V = C[𝒜u]` a function of `H²(ℝ₊^{m+1})`, and `V` is
`ℂ^{(r−1)}_m`-valued; `0 < r`, `m ≥ 1`. -/
theorem conjugate_of_mem_plusL2 (hm : 0 < m) {r : ℕ} (hr : 0 < r) {u : L2}
    (hu : u ∈ plusL2 m r) :
    IsHardyUpperHS (fun q => poissonL2 m u q +
        cliffordLift m (conjGenZeroOp m) (poissonL2 m (hilbertL2 m u) q)) ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → cliffordLift m (reOp m * gradeOp m (r - 1))
        (poissonL2 m (hilbertL2 m u) q) = poissonL2 m (hilbertL2 m u) q := by
  obtain ⟨hS, hG, hP⟩ := mem_plusL2.1 hu
  have hHu : hilbertL2 m u = hilbertMinusL2 m u := by rw [hilbertL2_eq_add, hP, zero_add]
  obtain ⟨hM, -⟩ := hilbertMinusL2_mem_minusL2 hm hr hu
  obtain ⟨hMS, hMG, -⟩ := mem_minusL2.1 hM
  refine ⟨(isHardyUpperHS_cauchyTransformL2 hm (hardyAL2 m u)).congr fun q hq => ?_,
    fun q hq => ?_⟩
  · rw [cauchyTransformL2_eq_poissonL2_of_mem (hardyAL2_mem_euclideanHardyL2 hm u) hq,
      hardyAL2_apply, poissonL2_add _ _ hq, poissonL2_cliffordL2 _ _ hq]
  · rw [← poissonL2_cliffordL2 _ _ hq, map_mul, show (cliffordL2 m (reOp m) *
      cliffordL2 m (gradeOp m (r - 1))) (hilbertL2 m u) = cliffordL2 m (reOp m)
        (cliffordL2 m (gradeOp m (r - 1)) (hilbertL2 m u)) from rfl, hHu,
      gradeL2_of_mem hMG, reL2_of_mem_spatialL2 hMS]

/-! ## Remark 2 with the derivatives after the transforms -/

section AfterTransforms

open SchwartzMap LineDeriv
open scoped RealInnerProductSpace

variable {σ : EuclideanSpace ℝ (Fin m) → CliffordC m →L[ℂ] CliffordC m}

theorem integrable_inner_smul_opSymbol_fourier (hσ : IsL2Symbol σ) (f : 𝓢(𝔼, CliffordC m))
    (v : 𝔼) :
    Integrable (fun ξ => ((2 * Real.pi * ⟪ξ, v⟫ : ℝ) * Complex.I) • σ ξ (𝓕 f ξ)) := by
  refine ((integrable_pow_mul_opSymbol_fourier hσ f 1).const_mul (2 * Real.pi * ‖v‖)).mono'
    (((by fun_prop : Continuous fun ξ : 𝔼 => ((2 * Real.pi * ⟪ξ, v⟫ : ℝ) : ℂ) * Complex.I)
      ).aestronglyMeasurable.smul (aestronglyMeasurable_opSymbol_fourier hσ f))
    (Eventually.of_forall fun ξ => ?_)
  rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), pow_one]
  have := abs_real_inner_le_norm ξ v
  have h0 := norm_nonneg (σ ξ (𝓕 f ξ))
  nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_right this h0]

theorem sum_cliffordLift_inner_smul (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (ξ : 𝔼)
    (w : CliffordC m) :
    ∑ j : Fin m, cliffordLift m (K (standardBasisVector j.succ))
        (((2 * Real.pi * ⟪ξ, EuclideanSpace.single j 1⟫ : ℝ) * Complex.I) • w) =
      (2 * Real.pi * Complex.I) • cliffordLift m (K (spatialVec ξ)) w := by
  simp only [spatialVec, map_sum, map_smul, cliffordLift_smul, sum_apply, smul_apply,
    Finset.smul_sum, smul_smul, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  push_cast
  ring

theorem integrable_cliffordLift_spatialVec_opSymbol (hσ : IsL2Symbol σ)
    (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (f : 𝓢(𝔼, CliffordC m)) :
    Integrable (fun ξ => (2 * Real.pi * Complex.I) •
      cliffordLift m (K (spatialVec ξ)) (σ ξ (𝓕 f ξ))) :=
  (integrable_finsetSum _ fun j _ =>
    (cliffordLift m (K (standardBasisVector j.succ))).integrable_comp
      (integrable_inner_smul_opSymbol_fourier hσ f (EuclideanSpace.single j 1))).congr
    (Eventually.of_forall fun ξ => sum_cliffordLift_inner_smul K ξ _)

/-- `∑ⱼ K(e_{j+1}) ∂ⱼ 𝓕⁻(σ𝓕f) = 𝓕⁻(2πi K(ξ̲) σ𝓕f)` for a Schwartz function `f`. -/
theorem sum_cliffordLift_fderiv_fourierInv (hσ : IsL2Symbol σ)
    (K : (Fin (m + 1) → ℝ) →ₗ[ℝ] Module.End ℝ Cl) (f : 𝓢(𝔼, CliffordC m)) (x : 𝔼) :
    ∑ j : Fin m, cliffordLift m (K (standardBasisVector j.succ))
        (fderiv ℝ (𝓕⁻ fun ξ => σ ξ (𝓕 f ξ)) x (EuclideanSpace.single j 1)) =
      𝓕⁻ (fun ξ => (2 * Real.pi * Complex.I) •
        cliffordLift m (K (spatialVec ξ)) (σ ξ (𝓕 f ξ))) x := by
  have hi := fun v => integrable_inner_smul_opSymbol_fourier hσ f v
  simp only [fderiv_fourierInv_apply (integrable_opSymbol_fourier hσ f)
    (by simpa using integrable_pow_mul_opSymbol_fourier hσ f 1)]
  rw [Finset.sum_congr rfl fun j _ => continuousLinearMap_apply_fourierInv _ (hi _) x,
    ← fourierInv_sum_of_integrable _ (fun j _ => (cliffordLift m _).integrable_comp (hi _)) x]
  exact Real.fourierInv_congr_ae
    (Eventually.of_forall fun ξ => sum_cliffordLift_inner_smul K ξ _) x

theorem fourierInv_zero_apply (x : 𝔼) : 𝓕⁻ (fun _ : 𝔼 => (0 : CliffordC m)) x = 0 := by
  simp [Real.fourierInv_eq]

/-- `2π|ξ| 𝓕f = (i/|ξ|)ξ̲ 𝓕[∂ₓf]`. -/
theorem twoPiNorm_smul_fourier_eq (f : 𝓢(𝔼, CliffordC m)) (ξ : 𝔼) :
    ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ =
      hilbertSymbol m ξ (𝓕 (diracPartSchwartz m (lmulι m) f) ξ) := by
  rw [fourier_diracPartSchwartz, map_smul, show hilbertSymbol m ξ (cliffordLift m
    (lmulι m (spatialVec ξ)) (𝓕 f ξ)) = (hilbertSymbol m ξ * cliffordLift m
      (lmulι m (spatialVec ξ))) (𝓕 f ξ) from rfl, hilbertSymbol, smul_cliffordLift_mul_apply,
    lmulι_mul_self, cliffordLift_smul, map_one]
  simp only [smul_apply, one_apply_eq_self, smul_smul]
  rw [← mul_assoc, hilbertScalar_mul_sq]

theorem exists_memLp_fourierInv_twoPiNorm (f : 𝓢(𝔼, CliffordC m)) :
    ∃ h : MemLp (𝓕⁻ fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ) 2 volume,
      ((𝓕 h.toLp : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
        fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  rw [funext (twoPiNorm_smul_fourier_eq f)]
  exact exists_memLp_fourierInv (integrable_opSymbol_fourier isL2Symbol_hilbertSymbol _)
    (memLp_opSymbol_fourier isL2Symbol_hilbertSymbol _)

/-- **[BDDeS12, Remark 2]**: `∂ₓH[f] = (−Δ)^{1/2}[f]` for a Schwartz function `f`: `H[f]` has the
smooth representative `𝓕⁻((i/|ξ|)ξ̲ 𝓕f)`, whose `∂ₓ` has the Fourier transform `2π|ξ|𝓕f`. -/
theorem dirac_hilbertL2_schwartz (f : 𝓢(𝔼, CliffordC m)) :
    ∃ F : 𝔼 → CliffordC m, ContDiff ℝ 1 F ∧
      F =ᵐ[volume] (hilbertL2 m (f.toLp 2) : 𝔼 → CliffordC m) ∧
      ∃ h : MemLp (fun x => ∑ j : Fin m, cliffordLift m (lmulι m (standardBasisVector j.succ))
          (fderiv ℝ F x (EuclideanSpace.single j 1))) 2 volume,
        ((𝓕 h.toLp : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
          fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  refine ⟨_, contDiff_fourierInv_of_integrable_pow fun k _ =>
      integrable_pow_mul_opSymbol_fourier isL2Symbol_hilbertSymbol f k, ?_, ?_⟩
  · rw [hilbertL2_eq]
    exact (coeFn_opFourierMultiplierL2_schwartz isL2Symbol_hilbertSymbol f).symm
  have hD : (fun x => ∑ j : Fin m, cliffordLift m (lmulι m (standardBasisVector j.succ))
      (fderiv ℝ (𝓕⁻ fun ξ => hilbertSymbol m ξ (𝓕 f ξ)) x (EuclideanSpace.single j 1))) =
      𝓕⁻ fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
    funext x
    rw [sum_cliffordLift_fderiv_fourierInv isL2Symbol_hilbertSymbol]
    refine Real.fourierInv_congr_ae (Eventually.of_forall fun ξ => ?_) x
    rw [twoPiNorm_smul_fourier_eq, fourier_diracPartSchwartz, map_smul, hilbertSymbol,
      smul_apply, smul_apply, map_smul, smul_comm]
  rw [hD]
  exact exists_memLp_fourierInv_twoPiNorm f

/-- **[BDDeS12, Remark 2]**: `∂ₓ⁺H⁺ = 0`, `∂ₓ⁻H⁻ = 0` and `∂ₓ⁺H⁻ + ∂ₓ⁻H⁺ = (−Δ)^{1/2}` on
Schwartz functions, for the smooth representatives `𝓕⁻((i/|ξ|)ξ̲ ∧/· 𝓕f)` of `H^±[f]`. -/
theorem dirac_hilbertPlusMinusL2_schwartz (f : 𝓢(𝔼, CliffordC m)) :
    ∃ Fp Fm : 𝔼 → CliffordC m, ContDiff ℝ 1 Fp ∧ ContDiff ℝ 1 Fm ∧
      Fp =ᵐ[volume] (hilbertPlusL2 m (f.toLp 2) : 𝔼 → CliffordC m) ∧
      Fm =ᵐ[volume] (hilbertMinusL2 m (f.toLp 2) : 𝔼 → CliffordC m) ∧
      (∀ x, ∑ j : Fin m, cliffordLift m (vectorOuterLin m (standardBasisVector j.succ))
          (fderiv ℝ Fp x (EuclideanSpace.single j 1)) = 0) ∧
      (∀ x, ∑ j : Fin m, cliffordLift m (vectorInnerLin m (standardBasisVector j.succ))
          (fderiv ℝ Fm x (EuclideanSpace.single j 1)) = 0) ∧
      ∃ h : MemLp (fun x => ∑ j : Fin m, (cliffordLift m (vectorOuterLin m
          (standardBasisVector j.succ)) (fderiv ℝ Fm x (EuclideanSpace.single j 1)) +
          cliffordLift m (vectorInnerLin m (standardBasisVector j.succ))
            (fderiv ℝ Fp x (EuclideanSpace.single j 1)))) 2 volume,
        ((𝓕 h.toLp : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
          fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  have hP := isL2Symbol_hilbertPlusSymbol (m := m)
  have hM := isL2Symbol_hilbertMinusSymbol (m := m)
  refine ⟨_, _, contDiff_fourierInv_of_integrable_pow fun k _ =>
      integrable_pow_mul_opSymbol_fourier hP f k,
    contDiff_fourierInv_of_integrable_pow fun k _ => integrable_pow_mul_opSymbol_fourier hM f k,
    ?_, ?_, fun x => ?_, fun x => ?_, ?_⟩
  · rw [hilbertPlusL2_eq]
    exact (coeFn_opFourierMultiplierL2_schwartz hP f).symm
  · rw [hilbertMinusL2_eq]
    exact (coeFn_opFourierMultiplierL2_schwartz hM f).symm
  · rw [sum_cliffordLift_fderiv_fourierInv hP, ← fourierInv_zero_apply x]
    refine Real.fourierInv_congr_ae (Eventually.of_forall fun ξ => ?_) x
    rw [hilbertPlusSymbol, smul_apply, map_smul, show cliffordLift m (vectorOuterLin m
      (spatialVec ξ)) (cliffordLift m (vectorOuterL (spatialVec ξ)) (𝓕 f ξ)) =
        cliffordLift m (vectorOuterL (spatialVec ξ) * vectorOuterL (spatialVec ξ)) (𝓕 f ξ) by
      rw [map_mul]; rfl, vectorOuterL_mul_self, map_zero, zero_apply, smul_zero, smul_zero]
  · rw [sum_cliffordLift_fderiv_fourierInv hM, ← fourierInv_zero_apply x]
    refine Real.fourierInv_congr_ae (Eventually.of_forall fun ξ => ?_) x
    rw [hilbertMinusSymbol, smul_apply, map_smul, show cliffordLift m (vectorInnerLin m
      (spatialVec ξ)) (cliffordLift m (vectorInnerL (spatialVec ξ)) (𝓕 f ξ)) =
        cliffordLift m (vectorInnerL (spatialVec ξ) * vectorInnerL (spatialVec ξ)) (𝓕 f ξ) by
      rw [map_mul]; rfl, vectorInnerL_mul_self, map_zero, zero_apply, smul_zero, smul_zero]
  have hD : (fun x => ∑ j : Fin m, (cliffordLift m (vectorOuterLin m
      (standardBasisVector j.succ)) (fderiv ℝ (𝓕⁻ fun ξ => hilbertMinusSymbol m ξ (𝓕 f ξ)) x
        (EuclideanSpace.single j 1)) + cliffordLift m (vectorInnerLin m
          (standardBasisVector j.succ)) (fderiv ℝ (𝓕⁻ fun ξ => hilbertPlusSymbol m ξ (𝓕 f ξ)) x
            (EuclideanSpace.single j 1)))) =
      𝓕⁻ fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
    funext x
    rw [Finset.sum_add_distrib, sum_cliffordLift_fderiv_fourierInv hM,
      sum_cliffordLift_fderiv_fourierInv hP, ← fourierInv_add_of_integrable
        (integrable_cliffordLift_spatialVec_opSymbol hM _ f)
        (integrable_cliffordLift_spatialVec_opSymbol hP _ f)]
    refine Real.fourierInv_congr_ae (Eventually.of_forall fun ξ => ?_) x
    rw [hilbertMinusSymbol, hilbertPlusSymbol, smul_apply, smul_apply, map_smul, map_smul,
      ← smul_add, ← smul_add, show cliffordLift m (vectorOuterLin m (spatialVec ξ))
        (cliffordLift m (vectorInnerL (spatialVec ξ)) (𝓕 f ξ)) + cliffordLift m (vectorInnerLin m
          (spatialVec ξ)) (cliffordLift m (vectorOuterL (spatialVec ξ)) (𝓕 f ξ)) =
        cliffordLift m (vectorInnerL (spatialVec ξ) * vectorOuterL (spatialVec ξ) +
          vectorOuterL (spatialVec ξ) * vectorInnerL (spatialVec ξ)) (𝓕 f ξ) by
      rw [map_add, map_mul, map_mul, add_comm]; rfl,
      vectorInnerL_mul_vectorOuterL_add, cliffordLift_smul, map_one]
    simp only [smul_apply, one_apply_eq_self, smul_smul]
    rw [← mul_assoc, hilbertScalar_mul_sq]
  rw [hD]
  exact exists_memLp_fourierInv_twoPiNorm f

/-- **[BDDeS12, Remark 2]**: `∑ⱼ ∂ⱼRⱼ[f] = (−Δ)^{1/2}[f]` for a Schwartz function `f`, for the
smooth representatives `𝓕⁻(−iξⱼ/|ξ| 𝓕f)` of `Rⱼ[f]`. -/
theorem sum_coordDeriv_rieszL2_schwartz (f : 𝓢(𝔼, CliffordC m)) :
    ∃ F : Fin m → 𝔼 → CliffordC m, (∀ j, ContDiff ℝ 1 (F j) ∧
      F j =ᵐ[volume] (rieszL2 m j (f.toLp 2) : 𝔼 → CliffordC m)) ∧
      ∃ h : MemLp (fun x => ∑ j : Fin m, fderiv ℝ (F j) x (EuclideanSpace.single j 1)) 2 volume,
        ((𝓕 h.toLp : L2) : 𝔼 → CliffordC m) =ᵐ[volume]
          fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
  have hR := fun j => isL2Symbol_cliffordRieszSymbol (m := m) j
  refine ⟨fun j => 𝓕⁻ fun ξ => cliffordRieszSymbol m j ξ (𝓕 f ξ), fun j =>
    ⟨contDiff_fourierInv_of_integrable_pow fun k _ =>
      integrable_pow_mul_opSymbol_fourier (hR j) f k,
      (coeFn_opFourierMultiplierL2_schwartz (hR j) f).symm⟩, ?_⟩
  have hD : (fun x => ∑ j : Fin m, fderiv ℝ (𝓕⁻ fun ξ => cliffordRieszSymbol m j ξ (𝓕 f ξ)) x
      (EuclideanSpace.single j 1)) = 𝓕⁻ fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := by
    funext x
    rw [Finset.sum_congr rfl fun j _ => fderiv_fourierInv_apply
      (integrable_opSymbol_fourier (hR j) f)
      (by simpa using integrable_pow_mul_opSymbol_fourier (hR j) f 1) x _,
      ← fourierInv_sum_of_integrable _ (fun j _ =>
        integrable_inner_smul_opSymbol_fourier (hR j) f _) x]
    refine Real.fourierInv_congr_ae (Eventually.of_forall fun ξ => ?_) x
    simp only [cliffordRieszSymbol, smul_apply, one_apply_eq_self, smul_smul,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, ← Finset.sum_smul,
      ← sum_rieszCoordSymbol_mul ξ]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [hD]
  exact exists_memLp_fourierInv_twoPiNorm f

end AfterTransforms

/-! ## Monogenicity under constants and restriction -/

open Topology

theorem cliffordLift_comm_apply {L L' : Module.End ℝ Cl} (h : L * L' = L' * L) (w : CliffordC m) :
    cliffordLift m L (cliffordLift m L' w) = cliffordLift m L' (cliffordLift m L w) := by
  rw [← mul_apply_eq_comp, ← map_mul, h, map_mul, mul_apply_eq_comp]

/-- **Right multiplication by a constant preserves monogenicity** in an open set. -/
theorem IsMonogenicHS.mulRight {F : 𝔼 × ℝ → CliffordC m} {S : Set (𝔼 × ℝ)} (hS : IsOpen S)
    (hF : IsMonogenicHS F S) (a : Cl) :
    IsMonogenicHS (fun q => cliffordLift m (LinearMap.mulRight ℝ a) (F q)) S := by
  set L := cliffordLift m (LinearMap.mulRight ℝ a)
  refine ⟨(L.restrictScalars ℝ).contDiff.comp_contDiffOn hF.1, fun q hq => ?_⟩
  have hd : DifferentiableAt ℝ F q :=
    (hF.1.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds hq)
  have hD : fderiv ℝ (fun q => L (F q)) q = (L.restrictScalars ℝ).comp (fderiv ℝ F q) :=
    ((L.restrictScalars ℝ).hasFDerivAt.comp q hd.hasFDerivAt).fderiv
  have hc : ∀ x : Cl, cliffordLift m (Algebra.lmul ℝ Cl x) ∘ L = L ∘ cliffordLift m
      (Algebra.lmul ℝ Cl x) := fun x => funext fun w =>
    cliffordLift_comm_apply (LinearMap.commute_mulLeft_right x a).eq w
  have h0 := hF.2 q hq
  simp only [diracHS, hD, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars'] at h0 ⊢
  rw [show ∀ x v, cliffordLift m (Algebra.lmul ℝ Cl x) (L v) = L (cliffordLift m
    (Algebra.lmul ℝ Cl x) v) from fun x v => congrFun (hc x) v]
  simp only [show ∀ x v, cliffordLift m (Algebra.lmul ℝ Cl x) (L v) = L (cliffordLift m
    (Algebra.lmul ℝ Cl x) v) from fun x v => congrFun (hc x) v, ← map_sum, ← map_add, h0,
    map_zero]

/-- **A constant multiple of a monogenic function is monogenic.** -/
theorem IsMonogenicHS.const_smul {F : 𝔼 × ℝ → CliffordC m} {S : Set (𝔼 × ℝ)} (hS : IsOpen S)
    (hF : IsMonogenicHS F S) (s : ℂ) : IsMonogenicHS (fun q => s • F q) S := by
  have h := hF.mulRight hS 1
  have h1 : cliffordLift m (LinearMap.mulRight ℝ (1 : Cl)) = ContinuousLinearMap.id ℂ _ := by
    rw [LinearMap.mulRight_one]; exact map_one _
  simp only [h1, ContinuousLinearMap.id_apply] at h
  refine ⟨h.1.const_smul s, fun q hq => ?_⟩
  have hd : DifferentiableAt ℝ F q :=
    (hF.1.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds hq)
  have hD : fderiv ℝ (fun q => s • F q) q = s • fderiv ℝ F q := fderiv_const_smul hd s
  have h0 := hF.2 q hq
  simp only [diracHS, hD, smul_apply, map_smul, ← Finset.smul_sum,
    ← smul_add] at h0 ⊢
  rw [h0, smul_zero]

/-- A function monogenic on an open set `S` and equal on an open `T ⊆ S` to `G` makes `G`
monogenic on `T`. -/
theorem IsMonogenicHS.congr_of_subset {F G : 𝔼 × ℝ → CliffordC m} {S T : Set (𝔼 × ℝ)}
    (hF : IsMonogenicHS F S) (hT : IsOpen T) (hTS : T ⊆ S) (h : ∀ q ∈ T, F q = G q) :
    IsMonogenicHS G T := by
  refine ⟨(hF.1.mono hTS).congr fun q hq => (h q hq).symm, fun q hq => ?_⟩
  have hev : G =ᶠ[𝓝 q] F := by
    filter_upwards [hT.mem_nhds hq] with p hp
    exact (h p hp).symm
  have := hF.2 q (hTS hq)
  simp only [diracHS, hev.fderiv_eq] at this ⊢
  exact this

theorem isOpen_upperHS : IsOpen {q : 𝔼 × ℝ | 0 < q.2} := isOpen_lt continuous_const continuous_snd

theorem isOpen_lowerHS : IsOpen {q : 𝔼 × ℝ | q.2 < 0} := isOpen_lt continuous_snd continuous_const

/-! ## The kernel of the Cauchy transform -/

/-- `C⁺[g − ē₀H g] = 0`, `m ≥ 1`: `g − ē₀H g ∈ H²(ℝᵐ)^⊥`. -/
theorem cauchyPlusL2_sub_conjGenZeroL2_hilbertL2 (hm : 0 < m) (g : L2) :
    cauchyPlusL2 m (g - cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g)) = 0 := by
  rw [cauchyPlusL2_apply, map_sub, map_sub, hilbertL2_conjGenZeroL2, map_neg, conjGenZeroL2_conjGenZeroL2,
    neg_neg, hilbertL2_hilbertL2 hm]
  simp

/-- **The Cauchy transform on `L²(ℝᵐ)` is not injective on `x₀ > 0`**, `m ≥ 1`: some `f ≠ 0` (in `H²(ℝᵐ)^⊥`) has
`C[f] = 0` on the upper half space. -/
theorem exists_ne_zero_cauchyTransformL2_eq_zero (hm : 0 < m) :
    ∃ f : L2, f ≠ 0 ∧ ∀ q : 𝔼 × ℝ, 0 < q.2 → cauchyTransformL2 m f q = 0 := by
  have hC : ∀ g : L2, ∀ q : 𝔼 × ℝ, 0 < q.2 →
      cauchyTransformL2 m (g - cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g)) q = 0 := fun g q hq => by
    rw [cauchyTransformL2_eq_poissonL2 _ hq, cauchyPlusL2_sub_conjGenZeroL2_hilbertL2 hm,
      ← zero_smul ℂ (0 : L2), poissonL2_smul, zero_smul]
  by_contra! h
  have hfix : ∀ g : L2, cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) = g := fun g => by
    by_contra hg
    exact (h _ (sub_ne_zero.2 (Ne.symm hg))).elim fun q hq => hq.2 (hC g q hq.1)
  have h0 : ∀ g : L2, g = 0 := fun g => by
    have h1 := hfix (cliffordL2 m (conjGenZeroOp m) g)
    rw [hilbertL2_conjGenZeroL2, map_neg, conjGenZeroL2_conjGenZeroL2, neg_neg] at h1
    have h2 := hfix g
    rw [h1, conjGenZeroL2_conjGenZeroL2] at h2
    have h3 : (2 : ℂ) • g = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h2]; exact neg_add_cancel g
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  have hb : volume (Metric.ball (0 : 𝔼) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have hb0 : volume (Metric.ball (0 : 𝔼) 1) ≠ 0 := (Metric.measure_ball_pos volume _ one_pos).ne'
  obtain ⟨c, hc⟩ := exists_ne (0 : CliffordC m)
  have := h0 (indicatorConstLp 2 measurableSet_ball hb c)
  rw [← norm_eq_zero, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top] at this
  rcases mul_eq_zero.1 this with h3 | h3
  · exact hc (norm_eq_zero.1 h3)
  · exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hb0 hb) _).ne' h3

/-- **The Cauchy integral and `H²(ℝ₊^{m+1}) ≅ H²(ℝᵐ)`**, `m ≥ 1`: `C[f] ∈ H²(ℝ₊^{m+1})` for `f ∈ L²(ℝᵐ)`; every
`F ∈ H²(ℝ₊^{m+1})` is `C[g]` for some `g ∈ H²(ℝᵐ)`; and `C` is injective on `H²(ℝᵐ)`. -/
theorem cauchyTransformL2_hardy_iso (hm : 0 < m) :
    (∀ f : L2, IsHardyUpperHS (cauchyTransformL2 m f)) ∧
    (∀ F : 𝔼 × ℝ → CliffordC m, IsHardyUpperHS F →
      ∃ g ∈ euclideanHardyL2 m, ∀ q : 𝔼 × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
    ∀ g ∈ euclideanHardyL2 m, ∀ g' ∈ euclideanHardyL2 m,
      (∀ q : 𝔼 × ℝ, 0 < q.2 → cauchyTransformL2 m g q = cauchyTransformL2 m g' q) → g = g' := by
  refine ⟨isHardyUpperHS_cauchyTransformL2 hm, fun F hF => ?_, fun g hg g' hg' h => ?_⟩
  · obtain ⟨g, hg, hC, -, -⟩ := hF.exists_boundary hm
    exact ⟨g, hg, hC⟩
  · refine eq_of_tendsto_L2 (isHardyUpperHS_cauchyTransformL2 hm g).2.1 (tendsto_cauchyTransformL2 hg)
      ((tendsto_cauchyTransformL2 hg').congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with z (hz : 0 < z)
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [h (x, z) hz]

end CliffordAnalysis
