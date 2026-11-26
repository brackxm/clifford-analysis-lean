/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PaleyWiener
public import ClassicalAnalysis.HalfSpace.PoissonNontangential
public import CliffordAnalysis.Hardy.SpaceCauchyKernel
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# The Hardy space `H²(ℝ³₊; ℝ₃)` and its boundary values

[BDKD06c, §2.3] defines `H²(ℝ³₊; ℝ₃)` as the left monogenic `F(x, z)`, `∂̲F = (e₁∂ₓ + e₂∂_y +
e₃∂_z)F = 0` in `z > 0`, with `sup_{z>0} ∫|F(x, z)|² dV(x) < ∞`, and `H²(ℝ²; ℝ₃)` as the closure in
`L₂` of their non-tangential boundary values, and states that the two are isomorphic.  Here, in the
complexified coordinates `ℂ⁸` of `ℝ_{3,0}` (`spaceC`, `spaceRe`, left multiplication `spaceMulC`),
`e₃∂̲F = 0` is `∂_zF = ∑ⱼ (−e₃eⱼ)∂ⱼF`, the system of `ClassicalAnalysis/HalfSpace/PaleyWiener.lean`
with `A(ξ) = −e₃ξ`, `A(ξ)² = −|ξ|²` (`spaceHardySymbol`, `spaceHardySymbol_sq`), and its decaying
eigenspace is `F[f] = −iωe₃F[f]`, `−iωe₃ = F[h]` the symbol of the Hilbert kernel
(`halfSpaceProj_spaceHardySymbol_eq_zero_iff`):

* `IsSpaceHardyUpper` — **`H²(ℝ³₊; ℝ₃)`**; `IsSpaceHilbertFixed` — `f ∈ L₂` with `𝓗[f] = f`;
* `IsSpaceHardyUpper.exists_rep` — `F = 𝓕⁻(e^{−2π|ξ|z}G)`, and every `L₂` boundary value of `F`
  is `𝓕⁻G`;
* `IsSpaceHardyUpper.exists_boundary` — **the boundary value** `f = lim_{z→0+} F(·, z)` in `L₂`, with
  `𝓗[f] = f` and `∫|f|² = sup_{z>0} ∫|F(·, z)|²`;
* `IsSpaceHilbertFixed.exists_hardy` — **every such `f` is a boundary value**, of the real part of
  `𝓕⁻(e^{−2π|ξ|z}F[f])`; `IsSpaceHardyUpper.eq_of_tendsto` — of one `F` only;
* `isSpaceHilbertFixed_iff` — **the two readings of `𝓗[f] = f` agree on `L₂`**: `F[f] = −iωe₃F[f]`
  iff `f = ∑_A f_Ae_A` is fixed by the genuine convolution `h ∗` (`IsSpaceHardyBoundary` of
  `Hardy/SpaceCauchyKernel.lean`), through the reading `spaceDualC` of `ℓ` on the complexified
  coordinates and the left multiplication rule `sum_dual_basis_mul`.
* `IsSpaceHardyUpper.ae_tendsto_nontangential` — **non-tangential convergence** almost everywhere
  inside every cone (`spaceCone`), `F` being the Poisson integral of its boundary value;
* `IsSpaceHardyPlane` — **`H²(ℝ²; ℝ₃)`**, the closure in `L₂` of the non-tangential boundary values
  (`IsSpaceNontangentialBoundary`); `isSpaceHardyPlane_iff` — it is `{f ∈ L₂ | 𝓗[f] = f}`, a closed
  set (`isClosed_spaceHilbertFixedSet`); `isSpaceHardyPlane_iff_isSpaceHardyBoundary` — the same with
  the distributional `𝓗 = h ∗`;
* `spaceHardyUpper_iso` — **`H²(ℝ³₊; ℝ₃) ≅ H²(ℝ²; ℝ₃)`**, all together.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform Filter Topology
open scoped InnerProductSpace SchwartzMap Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ℝ₃" => SigCliffordAlgebra 3 0
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)
local notation "ℂ₃" => EuclideanSpace ℂ (Finset (Fin 3))

/-! ### The complexified coordinates of `ℝ_{3,0}` -/

/-- Real coordinates to complex coordinates. -/
def spaceCoordToC : (Finset (Fin 3) → ℝ) →L[ℝ] ℂ₃ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 fun A => (y A : ℂ)
      map_add' := fun y y' => by ext A; simp
      map_smul' := fun r y => by ext A; simp [Complex.real_smul] }

/-- **The complexified coordinates** `a ↦ (a_A)_A ∈ ℂ⁸` of `a ∈ ℝ_{3,0}`. -/
def spaceC (a : ℝ₃) : ℂ₃ := spaceCoordToC (spaceCoord a)

theorem spaceC_apply (a : ℝ₃) (A : Finset (Fin 3)) : spaceC a A = (spaceCoord a A : ℂ) := rfl

theorem spaceC_add (a b : ℝ₃) : spaceC (a + b) = spaceC a + spaceC b := by
  simp [spaceC]

theorem spaceC_smul (r : ℝ) (a : ℝ₃) : spaceC (r • a) = r • spaceC a := by
  simp [spaceC]

theorem spaceC_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ₃) :
    spaceC (∑ i ∈ s, a i) = ∑ i ∈ s, spaceC (a i) := by
  simp [spaceC]

theorem spaceC_injective : Function.Injective spaceC := fun a b h => by
  refine spaceCoord.injective (funext fun A => ?_)
  have := congrArg (fun w : ℂ₃ => w A) h
  simpa [spaceC_apply] using this

/-- `|a|² = ∑_A a_A²`, the norm of `ℝ_{3,0}` used for `L₂`. -/
theorem norm_spaceC_sq (a : ℝ₃) : ‖spaceC a‖ ^ 2 = ∑ A, spaceCoord a A ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [spaceC_apply, Complex.norm_real, sq_abs]

/-- **Left multiplication by `b ∈ ℝ_{3,0}` on the complexified coordinates.** -/
def spaceMulC (b : ℝ₃) : ℂ₃ →L[ℂ] ℂ₃ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ A, w A • spaceC (b * sigCliffordBasis 3 0 A)
      map_add' := fun w w' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [smul_smul, Finset.smul_sum] }

theorem spaceMulC_apply (b : ℝ₃) (w : ℂ₃) :
    spaceMulC b w = ∑ A, w A • spaceC (b * sigCliffordBasis 3 0 A) := rfl

theorem spaceMulC_spaceC (b a : ℝ₃) : spaceMulC b (spaceC a) = spaceC (b * a) := by
  conv_rhs => rw [← (sigCliffordBasis 3 0).sum_equivFun a]
  rw [spaceMulC_apply, Finset.mul_sum, spaceC_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [spaceC_apply, mul_smul_comm, spaceC_smul, Complex.coe_smul]
  rfl

theorem spaceMulC_mul (b b' : ℝ₃) (w : ℂ₃) :
    spaceMulC b (spaceMulC b' w) = spaceMulC (b * b') w := by
  rw [spaceMulC_apply b', map_sum, spaceMulC_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_smul, spaceMulC_spaceC, mul_assoc]

theorem spaceMulC_add (b b' : ℝ₃) : spaceMulC (b + b') = spaceMulC b + spaceMulC b' := by
  ext1 w
  simp [spaceMulC_apply, add_mul, spaceC_add, Finset.sum_add_distrib]

theorem spaceMulC_smul (r : ℝ) (b : ℝ₃) : spaceMulC (r • b) = (r : ℂ) • spaceMulC b := by
  ext1 w
  simp only [spaceMulC_apply, smul_mul_assoc, spaceC_smul, FunLike.coe_smul,
    Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [← Complex.coe_smul, smul_comm]

theorem spaceMulC_one (w : ℂ₃) : spaceMulC 1 w = w := by
  rw [spaceMulC_apply]
  ext B
  simp only [one_mul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    spaceC_apply, spaceCoord, Module.Basis.equivFun_self, smul_eq_mul]
  simp [apply_ite, Finset.sum_ite_eq']

/-- The real part of complexified coordinates, `ℂ⁸ → ℝ_{3,0}` in coordinates. -/
def spaceReCoord : ℂ₃ →L[ℝ] (Finset (Fin 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w A => (w A).re
      map_add' := fun w w' => by ext A; simp
      map_smul' := fun r w => by ext A; simp }

/-- **The real part** `w ↦ ∑_A Re(w_A) e_A ∈ ℝ_{3,0}`. -/
def spaceRe (w : ℂ₃) : ℝ₃ := spaceCoord.symm (spaceReCoord w)

theorem spaceCoord_spaceRe (w : ℂ₃) : spaceCoord (spaceRe w) = spaceReCoord w := by
  simp [spaceRe]

theorem spaceRe_spaceC (a : ℝ₃) : spaceRe (spaceC a) = a := by
  refine spaceCoord.injective (funext fun A => ?_)
  simp [spaceCoord_spaceRe, spaceReCoord, spaceC_apply]

theorem spaceRe_sub (w w' : ℂ₃) : spaceRe (w - w') = spaceRe w - spaceRe w' := by
  simp [spaceRe]

theorem norm_spaceC_spaceRe_le (w : ℂ₃) : ‖spaceC (spaceRe w)‖ ≤ ‖w‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_spaceC_sq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun A _ => ?_
  rw [spaceCoord_spaceRe]
  simp only [spaceReCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem spaceRe_spaceMulC (b : ℝ₃) (w : ℂ₃) : spaceRe (spaceMulC b w) = b * spaceRe w := by
  have hw : spaceRe w = ∑ A, (w A).re • sigCliffordBasis 3 0 A := by
    conv_lhs => rw [← (sigCliffordBasis 3 0).sum_equivFun (spaceRe w)]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [show (sigCliffordBasis 3 0).equivFun (spaceRe w) A = spaceCoord (spaceRe w) A from rfl,
      spaceCoord_spaceRe]
    rfl
  refine spaceCoord.injective (funext fun B => ?_)
  rw [hw, Finset.mul_sum, map_sum, spaceCoord_spaceRe, spaceMulC_apply]
  simp only [spaceReCoord, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Complex.re_sum, mul_smul_comm, map_smul, spaceC_apply, Complex.re_mul_ofReal]

/-! ### The symbol of `D_x = e₃∂̲` -/

/-- **`Aⱼ = −e₃eⱼ`**: `e₃∂̲F = 0` reads `∂_zF = ∑ⱼ Aⱼ∂ⱼF`, on the complexified coordinates. -/
def spaceHardySymbol (j : Fin 2) : ℂ₃ →L[ℂ] ℂ₃ :=
  spaceMulC (-(spaceGen 2 * spaceGen (Fin.castSucc j)))

/-- The vector `ξ₁e₁ + ξ₂e₂` of `ℝ_{3,0}`. -/
def spacePlaneVec (ξ : 𝔼) : ℝ₃ := ξ 0 • spaceGen 0 + ξ 1 • spaceGen 1

theorem diracSymbol_spaceHardySymbol (ξ : 𝔼) :
    diracSymbol spaceHardySymbol ξ = spaceMulC (-(spaceGen 2 * spacePlaneVec ξ)) := by
  have h : -(spaceGen 2 * spacePlaneVec ξ) = ξ 0 • (-(spaceGen 2 * spaceGen 0)) +
      ξ 1 • (-(spaceGen 2 * spaceGen 1)) := by
    simp only [spacePlaneVec, mul_add, mul_smul_comm, smul_neg, neg_add]
  rw [h, spaceMulC_add, spaceMulC_smul, spaceMulC_smul]
  ext1 w
  simp [diracSymbol_apply, Fin.sum_univ_two, spaceHardySymbol]

theorem spaceHardySymbol_sq (ξ : 𝔼) (w : ℂ₃) :
    diracSymbol spaceHardySymbol ξ (diracSymbol spaceHardySymbol ξ w) =
      -((‖ξ‖ ^ 2 : ℝ) : ℂ) • w := by
  rw [diracSymbol_spaceHardySymbol, spaceMulC_mul]
  set X := spacePlaneVec ξ
  have h1 : spaceGen 2 * X = -(X * spaceGen 2) := spaceGen_two_mul_planeVector (fun i => ξ i)
  have h2 : X * X = algebraMap ℝ ℝ₃ (ξ 0 * ξ 0 + ξ 1 * ξ 1) := planeVector_mul_self (fun i => ξ i)
  have hX : spaceGen 2 * X * (spaceGen 2 * X) = -(X * X) := by
    calc spaceGen 2 * X * (spaceGen 2 * X) = -(X * spaceGen 2) * (spaceGen 2 * X) := by rw [h1]
      _ = -(X * (spaceGen 2 * spaceGen 2) * X) := by noncomm_ring
      _ = -(X * X) := by rw [spaceGen_mul_self, mul_one]
  have hn : ‖ξ‖ ^ 2 = ξ 0 * ξ 0 + ξ 1 * ξ 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs, sq, sq]
  rw [neg_mul_neg, hX, h2, Algebra.algebraMap_eq_smul_one, ← neg_smul, ← hn, spaceMulC_smul]
  simp only [FunLike.coe_smul, Pi.smul_apply, spaceMulC_one]
  push_cast
  rfl

/-! ### `H²(ℝ³₊; ℝ₃)` -/

/-- `∂_vF` in `ℝ_{3,0}`, through the coordinates. -/
def spaceUpperDeriv (F : 𝔼 × ℝ → ℝ₃) (q v : 𝔼 × ℝ) : ℝ₃ :=
  spaceCoord.symm (fderiv ℝ (fun q => spaceCoord (F q)) q v)

/-- **The Dirac operator `∂̲ = e₁∂ₓ + e₂∂_y + e₃∂_z` of `ℝ³`** on `F(x, z)`, `x = (x, y)`. -/
def spaceUpperDirac (F : 𝔼 × ℝ → ℝ₃) (q : 𝔼 × ℝ) : ℝ₃ :=
  spaceGen 0 * spaceUpperDeriv F q (EuclideanSpace.single 0 1, 0) +
    spaceGen 1 * spaceUpperDeriv F q (EuclideanSpace.single 1 1, 0) +
      spaceGen 2 * spaceUpperDeriv F q (0, 1)

/-- **`F ∈ H²(ℝ³₊; ℝ₃)`** [BDKD06c, §2.3]: `F` is left monogenic in `ℝ³₊ = {(x, z) | z > 0}`
(of class `C¹`, `∂̲F = 0`) and `sup_{z>0} ∫ |F(x, z)|² dV(x) < ∞`, `|a|² = ∑_A a_A²`. -/
def IsSpaceHardyUpper (F : 𝔼 × ℝ → ℝ₃) : Prop :=
  ContDiffOn ℝ 1 (fun q => spaceCoord (F q)) {q | 0 < q.2} ∧
    (∀ q : 𝔼 × ℝ, 0 < q.2 → spaceUpperDirac F q = 0) ∧
    (∀ z, 0 < z → MemLp (fun x => spaceCoord (F (x, z))) 2) ∧
    BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖spaceC (F (x, z))‖ ^ 2}

/-- The unit vector `ω = ξ/|ξ|` of `ℝ_{3,0}`. -/
def spaceUnitVec (ξ : 𝔼) : ℝ₃ := spacePlaneVec (‖ξ‖⁻¹ • ξ)

/-- **`f ∈ L₂(ℝ²; ℝ₃)` with `𝓗[f] = f`**: square integrable, with `F[f] = −iωe₃F[f]`, `−iωe₃` the
symbol `F[h]` of the Hilbert kernel (`isFunctionDist_fourier_spaceHilbertFamily`), in the complexified
coordinates. -/
def IsSpaceHilbertFixed (f : 𝔼 → ℝ₃) : Prop :=
  ∃ h : MemLp (fun x => spaceC (f x)) 2, ∀ᵐ ξ,
    ((𝓕 (h.toLp _) : Lp ℂ₃ 2 (volume : Measure 𝔼)) : 𝔼 → ℂ₃) ξ =
      (-Complex.I) • spaceMulC (spaceUnitVec ξ * spaceGen 2)
        (((𝓕 (h.toLp _) : Lp ℂ₃ 2 (volume : Measure 𝔼)) : 𝔼 → ℂ₃) ξ)

theorem halfSpaceProj_spaceHardySymbol_eq_zero_iff (ξ : 𝔼) (w : ℂ₃) :
    halfSpaceProj spaceHardySymbol 1 ξ w = 0 ↔
      w = (-Complex.I) • spaceMulC (spaceUnitVec ξ * spaceGen 2) w := by
  have h : diracSymbol spaceHardySymbol (‖ξ‖⁻¹ • ξ) = spaceMulC (spaceUnitVec ξ * spaceGen 2) := by
    have h1 : spaceGen 2 * spacePlaneVec (‖ξ‖⁻¹ • ξ) =
        -(spacePlaneVec (‖ξ‖⁻¹ • ξ) * spaceGen 2) := spaceGen_two_mul_planeVector _
    rw [diracSymbol_spaceHardySymbol, spaceUnitVec, h1, neg_neg]
  rw [halfSpaceProj, h, Complex.ofReal_one, one_mul]
  constructor
  · intro h0
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left h0
  · intro h0
    have hB : spaceMulC (spaceUnitVec ξ * spaceGen 2) w = Complex.I • w := by
      conv_rhs => rw [h0]
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    rw [hB, smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

theorem hasFDerivAt_spaceC {F : 𝔼 × ℝ → ℝ₃}
    (hF : ContDiffOn ℝ 1 (fun q => spaceCoord (F q)) {q | 0 < q.2}) {q : 𝔼 × ℝ} (hq : 0 < q.2) :
    fderiv ℝ (fun q => spaceC (F q)) q =
      spaceCoordToC.comp (fderiv ℝ (fun q => spaceCoord (F q)) q) := by
  have hd : DifferentiableAt ℝ (fun q => spaceCoord (F q)) q :=
    (hF.differentiableOn one_ne_zero q hq).differentiableAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)
  exact (spaceCoordToC.hasFDerivAt.comp q hd.hasFDerivAt).fderiv

/-- **A function of `H²(ℝ³₊; ℝ₃)` solves the system of `ClassicalAnalysis`** in its complexified
coordinates: `∂̲F = 0` is `∂_zF = ∑ⱼ (−e₃eⱼ)∂ⱼF`. -/
theorem IsSpaceHardyUpper.system {F : 𝔼 × ℝ → ℝ₃} (hF : IsSpaceHardyUpper F) :
    ContDiffOn ℝ 1 (fun q => spaceC (F q)) {q | 0 < q.2} ∧
      ∀ q : 𝔼 × ℝ, 0 < q.2 → fderiv ℝ (fun q => spaceC (F q)) q (0, 1) =
        ∑ j, spaceHardySymbol j (fderiv ℝ (fun q => spaceC (F q)) q
          (EuclideanSpace.single j 1, 0)) := by
  refine ⟨spaceCoordToC.contDiff.comp_contDiffOn hF.1, fun q hq => ?_⟩
  have hD := hF.2.1 q hq
  have hd : ∀ v, fderiv ℝ (fun q => spaceC (F q)) q v = spaceC (spaceUpperDeriv F q v) := fun v => by
    rw [hasFDerivAt_spaceC hF.1 hq]
    simp [spaceC, spaceUpperDeriv]
  simp only [hd, Fin.sum_univ_two, spaceHardySymbol, spaceMulC_spaceC, ← spaceC_add]
  congr 1
  have h2 := congrArg (spaceGen 2 * ·) hD
  simp only [spaceUpperDirac, mul_add, ← mul_assoc, spaceGen_mul_self, one_mul, mul_zero] at h2
  rw [show (Fin.castSucc (0 : Fin 2)) = 0 from rfl, show (Fin.castSucc (1 : Fin 2)) = 1 from rfl]
  simp only [neg_mul]
  rw [eq_neg_of_add_eq_zero_right h2, neg_add]

theorem spaceC_sub (a b : ℝ₃) : spaceC (a - b) = spaceC a - spaceC b := by
  simp [spaceC]

theorem spaceRe_add (w w' : ℂ₃) : spaceRe (w + w') = spaceRe w + spaceRe w' := by
  simp [spaceRe]

theorem memLp_spaceC_comp {g : 𝔼 → ℝ₃} (hg : MemLp (fun x => spaceCoord (g x)) 2) :
    MemLp (fun x => spaceC (g x)) 2 :=
  spaceCoordToC.comp_memLp' hg

theorem memLp_spaceC_spaceRe {w : 𝔼 → ℂ₃} (hw : MemLp w 2) :
    MemLp (fun x => spaceC (spaceRe (w x))) 2 := by
  have h : (fun x => spaceC (spaceRe (w x))) = fun x => spaceCoordToC (spaceReCoord (w x)) := by
    funext x; simp [spaceC, spaceCoord_spaceRe]
  rw [h]
  exact spaceCoordToC.comp_memLp' (spaceReCoord.comp_memLp' hw)

theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a - b‖ ^ 2 ≤ 2 * ‖a - c‖ ^ 2 + 2 * ‖c - b‖ ^ 2 := by
  have h := norm_sub_le_norm_sub_add_norm_sub a c b
  nlinarith [norm_nonneg (a - b), sq_nonneg (‖a - c‖ - ‖c - b‖)]

/-- **The representation of `H²(ℝ³₊; ℝ₃)`**: `F = 𝓕⁻(e^{−2π|ξ|z}G)` in complexified coordinates,
with `G ∈ L²` in the decaying eigenspace, `∫|G|²` the least bound of `∫|F(·, z)|²`; and every `L₂`
boundary value of `F` is `𝓕⁻G`. -/
theorem IsSpaceHardyUpper.exists_rep {F : 𝔼 × ℝ → ℝ₃} (hF : IsSpaceHardyUpper F) :
    ∃ G : 𝔼 → ℂ₃, MemLp G 2 ∧ (∀ᵐ ξ, halfSpaceProj spaceHardySymbol 1 ξ (G ξ) = 0) ∧
      (∀ q : 𝔼 × ℝ, 0 < q.2 → spaceC (F q) = halfSpaceExt G q) ∧
      (∀ M, (∀ z, 0 < z → ∫ x, ‖spaceC (F (x, z))‖ ^ 2 ≤ M) → ∫ ξ, ‖G ξ‖ ^ 2 ≤ M) ∧
      ∀ f : 𝔼 → ℝ₃, MemLp (fun x => spaceC (f x)) 2 →
        Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) →
        (fun x => spaceC (f x)) =ᵐ[volume] halfSpaceTrace G := by
  obtain ⟨hu, hsys⟩ := hF.system
  have hL2 : ∀ z, 0 < z → MemLp (fun x => spaceC (F (x, z))) 2 := fun z hz =>
    memLp_spaceC_comp (hF.2.2.1 z hz)
  obtain ⟨M, hM⟩ := hF.2.2.2
  have hM' : ∀ z, 0 < z → ∫ x, ‖spaceC (F (x, z))‖ ^ 2 ≤ M := fun z hz => hM ⟨z, hz, rfl⟩
  obtain ⟨G, hG, hdec, hrep, hGM⟩ :=
    exists_eq_halfSpaceExt (n := 2) (F := ℂ₃) (A := spaceHardySymbol)
      (u := fun q => spaceC (F q)) two_pos hu hsys hL2 hM' spaceHardySymbol_sq
  refine ⟨G, hG, hdec, hrep, hGM, fun f hf hlim => ?_⟩
  have hfc : MemLp (halfSpaceTrace G) 2 := memLp_halfSpaceTrace G
  have hT := tendsto_halfSpaceExt hG
  rw [← halfSpaceTrace_of_memLp hG] at hT
  -- `∫ |f − (halfSpaceTrace G)|²` is bounded by the two vanishing limits
  have hle : ∀ z, 0 < z → ∫ x, ‖spaceC (f x) - (halfSpaceTrace G) x‖ ^ 2 ≤
      2 * (∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) +
        2 * ∫ x, ‖halfSpaceExt G (x, z) - (halfSpaceTrace G) x‖ ^ 2 := by
    intro z hz
    have h1 : Integrable fun x => ‖spaceC (F (x, z) - f x)‖ ^ 2 := by
      simp_rw [spaceC_sub]
      exact ((hL2 z hz).sub hf).integrable_norm_pow two_ne_zero
    have h2 : Integrable fun x => ‖halfSpaceExt G (x, z) - (halfSpaceTrace G) x‖ ^ 2 :=
      ((memLp_halfSpaceExt hG hz).sub hfc).integrable_norm_pow two_ne_zero
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h1.const_mul 2)
      (h2.const_mul 2)]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      ((h1.const_mul 2).add (h2.const_mul 2)) (Eventually.of_forall fun x => ?_)
    have e : spaceC (F (x, z) - f x) = halfSpaceExt G (x, z) - spaceC (f x) := by
      rw [← hrep (x, z) hz, spaceC_sub]
    have := norm_sub_sq_le_two_mul (spaceC (f x)) ((halfSpaceTrace G) x) (halfSpaceExt G (x, z))
    simp only
    rw [e, norm_sub_rev (halfSpaceExt G (x, z))]
    exact this
  have hlim0 : Tendsto (fun z => 2 * (∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) +
      2 * ∫ x, ‖halfSpaceExt G (x, z) - (halfSpaceTrace G) x‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have := (hlim.const_mul 2).add (hT.const_mul 2)
    rwa [mul_zero, add_zero] at this
  have h0 : ∫ x, ‖spaceC (f x) - (halfSpaceTrace G) x‖ ^ 2 ≤ 0 :=
    ge_of_tendsto hlim0 (eventually_nhdsWithin_of_forall fun z hz => hle z hz)
  have hint : Integrable fun x => ‖spaceC (f x) - (halfSpaceTrace G) x‖ ^ 2 :=
    (hf.sub hfc).integrable_norm_pow two_ne_zero
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1
    (le_antisymm h0 (integral_nonneg fun x => by positivity))
  filter_upwards [hz] with x hx
  have h' : ‖spaceC (f x) - (halfSpaceTrace G) x‖ ^ 2 = 0 := hx
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h'))


/-! ### The isomorphism `H²(ℝ³₊; ℝ₃) ≅ H²(ℝ²; ℝ₃)` -/

/-- **The boundary value of `F ∈ H²(ℝ³₊; ℝ₃)`** [BDKD06c, §2.3]: `F(·, z) → f` in `L₂` as `z → 0+`,
`f ∈ L₂` with `𝓗[f] = f`, and `∫|f|² = sup_{z>0} ∫|F(·, z)|²`. -/
theorem IsSpaceHardyUpper.exists_boundary {F : 𝔼 × ℝ → ℝ₃} (hF : IsSpaceHardyUpper F) :
    ∃ f : 𝔼 → ℝ₃, IsSpaceHilbertFixed f ∧
      Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      IsLUB {r | ∃ z, 0 < z ∧ r = ∫ x, ‖spaceC (F (x, z))‖ ^ 2} (∫ x, ‖spaceC (f x)‖ ^ 2) := by
  obtain ⟨G, hG, hdec, hrep, hGM, hbd⟩ := hF.exists_rep
  set f : 𝔼 → ℝ₃ := fun x => spaceRe (halfSpaceTrace G x)
  have hf : MemLp (fun x => spaceC (f x)) 2 := memLp_spaceC_spaceRe (memLp_halfSpaceTrace G)
  have hT := tendsto_halfSpaceExt hG
  rw [← halfSpaceTrace_of_memLp hG] at hT
  have hlim : Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall fun z => integral_nonneg fun x => by positivity)
      (eventually_nhdsWithin_of_forall fun z hz => ?_)
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((memLp_halfSpaceExt hG hz).sub (memLp_halfSpaceTrace G)).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => ?_)
    have e : F (x, z) - f x = spaceRe (halfSpaceExt G (x, z) - halfSpaceTrace G x) := by
      rw [spaceRe_sub, ← hrep (x, z) hz, spaceRe_spaceC]
    simp only
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_spaceC_spaceRe_le _) 2
  have hae := hbd f hf hlim
  have hnorm : ∫ x, ‖spaceC (f x)‖ ^ 2 = ∫ ξ, ‖G ξ‖ ^ 2 := by
    rw [← integral_norm_sq_halfSpaceTrace hG]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    simp only [hx]
  refine ⟨f, ⟨hf, ?_⟩, hlim, ⟨?_, fun M hM => ?_⟩⟩
  · have h1 : hf.toLp (fun x => spaceC (f x)) = 𝓕⁻ (hG.toLp G) := by
      refine Lp.ext ?_
      filter_upwards [hf.coeFn_toLp, hae] with x h1 h2
      rw [h1, h2, halfSpaceTrace_of_memLp hG]
    rw [h1, fourier_fourierInv_eq]
    filter_upwards [hG.coeFn_toLp, hdec] with ξ h1 h2
    rw [h1]
    exact (halfSpaceProj_spaceHardySymbol_eq_zero_iff ξ (G ξ)).1 h2
  · rintro r ⟨z, hz, rfl⟩
    rw [hnorm]
    have h := integral_norm_sq_halfSpaceExt_le hG hz
    simp only [← hrep (_, z) hz] at h
    exact h
  · rw [hnorm]
    exact hGM M fun z hz => hM ⟨z, hz, rfl⟩

/-- **The extension of `f ∈ H²(ℝ²; ℝ₃)`** [BDKD06c, §2.3]: every `f ∈ L₂` with `𝓗[f] = f` is the
`L₂` boundary value of some `F ∈ H²(ℝ³₊; ℝ₃)`, the Cauchy (Poisson) extension
`F = 𝓕⁻(e^{−2π|ξ|z}F[f])`. -/
theorem IsSpaceHilbertFixed.exists_hardy {f : 𝔼 → ℝ₃} (hf : IsSpaceHilbertFixed f) :
    ∃ F : 𝔼 × ℝ → ℝ₃, IsSpaceHardyUpper F ∧
      Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨h, hfix⟩ := hf
  set G : 𝔼 → ℂ₃ := ((𝓕 (h.toLp _) : Lp ℂ₃ 2 (volume : Measure 𝔼)) : 𝔼 → ℂ₃)
  have hG : MemLp G 2 := Lp.memLp _
  have hdec : ∀ᵐ ξ, halfSpaceProj spaceHardySymbol 1 ξ (G ξ) = 0 :=
    hfix.mono fun ξ hξ => (halfSpaceProj_spaceHardySymbol_eq_zero_iff ξ (G ξ)).2 hξ
  have htr : halfSpaceTrace G =ᵐ[volume] fun x => spaceC (f x) := by
    rw [halfSpaceTrace_of_memLp hG, Lp.toLp_coeFn, fourierInv_fourier_eq]
    exact h.coeFn_toLp
  set U := halfSpaceExt G
  set F : 𝔼 × ℝ → ℝ₃ := fun q => spaceRe (U q)
  have hFc : (fun q => spaceCoord (F q)) = fun q => spaceReCoord (U q) := by
    funext q; exact spaceCoord_spaceRe _
  have hUc := contDiffOn_halfSpaceExt hG.halfSpaceSymbol
  have hbound : ∀ z, 0 < z → ∫ x, ‖spaceC (F (x, z))‖ ^ 2 ≤ ∫ ξ, ‖G ξ‖ ^ 2 := fun z hz =>
    (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      ((memLp_halfSpaceExt hG hz).integrable_norm_pow two_ne_zero)
      (Eventually.of_forall fun x => pow_le_pow_left₀ (norm_nonneg _)
        (norm_spaceC_spaceRe_le _) 2)).trans (integral_norm_sq_halfSpaceExt_le hG hz)
  refine ⟨F, ⟨?_, fun q hq => ?_, fun z hz => ?_, ⟨∫ ξ, ‖G ξ‖ ^ 2, ?_⟩⟩, ?_⟩
  · rw [hFc]
    exact spaceReCoord.contDiff.comp_contDiffOn hUc
  · have hd : DifferentiableAt ℝ U q :=
      (hUc.differentiableOn one_ne_zero q hq).differentiableAt
        ((isOpen_lt continuous_const continuous_snd).mem_nhds hq)
    have hder : ∀ v, spaceUpperDeriv F q v = spaceRe (fderiv ℝ U q v) := fun v => by
      have hf := (spaceReCoord.hasFDerivAt.comp q hd.hasFDerivAt).fderiv
      rw [spaceUpperDeriv, hFc, show (fun q => spaceReCoord (U q)) = ⇑spaceReCoord ∘ U from rfl, hf]
      rfl
    have hsys := fderiv_halfSpaceExt_system hG.halfSpaceSymbol hdec hq
    have hz : spaceRe (fderiv ℝ U q (0, 1)) =
        -(spaceGen 2 * spaceGen 0) * spaceRe (fderiv ℝ U q (EuclideanSpace.single 0 1, 0)) +
          -(spaceGen 2 * spaceGen 1) * spaceRe (fderiv ℝ U q (EuclideanSpace.single 1 1, 0)) := by
      rw [hsys, Fin.sum_univ_two, spaceRe_add, spaceHardySymbol, spaceHardySymbol,
        spaceRe_spaceMulC, spaceRe_spaceMulC]
      rfl
    rw [spaceUpperDirac, hder, hder, hder, hz]
    simp only [mul_add, neg_mul, mul_neg, ← mul_assoc, spaceGen_mul_self, one_mul]
    abel
  · rw [show (fun x => spaceCoord (F (x, z))) = fun x => spaceReCoord (U (x, z)) from
      funext fun x => spaceCoord_spaceRe _]
    exact spaceReCoord.comp_memLp' (memLp_halfSpaceExt hG hz)
  · rintro r ⟨z, hz, rfl⟩
    exact hbound z hz
  · have hT := tendsto_halfSpaceExt hG
    rw [← halfSpaceTrace_of_memLp hG] at hT
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT
      (Eventually.of_forall fun z => integral_nonneg fun x => by positivity)
      (eventually_nhdsWithin_of_forall fun z hz => ?_)
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      (((memLp_halfSpaceExt hG hz).sub (memLp_halfSpaceTrace G)).integrable_norm_pow two_ne_zero)
      ?_
    filter_upwards [htr] with x hx
    have e : F (x, z) - f x = spaceRe (U (x, z) - halfSpaceTrace G x) := by
      rw [spaceRe_sub, hx, spaceRe_spaceC]
    rw [e]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_spaceC_spaceRe_le _) 2

/-- **The boundary value determines `F ∈ H²(ℝ³₊; ℝ₃)`** [BDKD06c, §2.3]. -/
theorem IsSpaceHardyUpper.eq_of_tendsto {F₁ F₂ : 𝔼 × ℝ → ℝ₃} (h₁ : IsSpaceHardyUpper F₁)
    (h₂ : IsSpaceHardyUpper F₂) {f : 𝔼 → ℝ₃} (hf : MemLp (fun x => spaceC (f x)) 2)
    (hl₁ : Tendsto (fun z => ∫ x, ‖spaceC (F₁ (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    (hl₂ : Tendsto (fun z => ∫ x, ‖spaceC (F₂ (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0))
    {q : 𝔼 × ℝ} (hq : 0 < q.2) : F₁ q = F₂ q := by
  obtain ⟨G₁, hG₁, -, hrep₁, -, hbd₁⟩ := h₁.exists_rep
  obtain ⟨G₂, hG₂, -, hrep₂, -, hbd₂⟩ := h₂.exists_rep
  have hae := (hbd₁ f hf hl₁).symm.trans (hbd₂ f hf hl₂)
  rw [halfSpaceTrace_of_memLp hG₁, halfSpaceTrace_of_memLp hG₂] at hae
  have hL : hG₁.toLp G₁ = hG₂.toLp G₂ := by
    have := congrArg 𝓕 (Lp.ext hae)
    rwa [fourier_fourierInv_eq, fourier_fourierInv_eq] at this
  have hG := (MemLp.toLp_eq_toLp_iff hG₁ hG₂).1 hL
  refine spaceC_injective ?_
  rw [hrep₁ q hq, hrep₂ q hq, halfSpaceExt_congr_ae hG]

/-! ### The two readings of `𝓗[f] = f` -/

/-- **The reading `ℓ` of `ℝ_{3,0}` on the complexified coordinates**, `w ↦ ∑_A ℓ(e_A)w_A`. -/
def spaceDualC (ℓ : Module.Dual ℝ ℝ₃) : ℂ₃ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => ∑ A, (ℓ (sigCliffordBasis 3 0 A) : ℂ) * w A
      map_add' := fun w w' => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w => by simp [Finset.mul_sum, mul_left_comm] }

theorem spaceDualC_apply (ℓ : Module.Dual ℝ ℝ₃) (w : ℂ₃) :
    spaceDualC ℓ w = ∑ A, (ℓ (sigCliffordBasis 3 0 A) : ℂ) * w A := rfl

/-- **`ℓ` read on `spaceC a` is `ℓ(a)`.** -/
theorem spaceDualC_spaceC (ℓ : Module.Dual ℝ ℝ₃) (a : ℝ₃) : spaceDualC ℓ (spaceC a) = ℓ a := by
  conv_rhs => rw [← (sigCliffordBasis 3 0).sum_equivFun a]
  rw [map_sum, Complex.ofReal_sum, spaceDualC_apply]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm, spaceC_apply]
  rfl

/-- **The coordinate `e_A` read on the complexified coordinates is the `A`-th one.** -/
theorem spaceDualC_coord (A : Finset (Fin 3)) (w : ℂ₃) :
    spaceDualC ((sigCliffordBasis 3 0).coord A) w = w A := by
  simp [spaceDualC_apply, Module.Basis.coord_apply, Finsupp.single_apply, apply_ite,
    Finset.sum_ite_eq']

/-- **`ℓ(bw) = ∑_J w_J ℓ(be_J)`** on the complexified coordinates. -/
theorem spaceDualC_spaceMulC (ℓ : Module.Dual ℝ ℝ₃) (b : ℝ₃) (w : ℂ₃) :
    spaceDualC ℓ (spaceMulC b w) = ∑ J, w J * ℓ (b * sigCliffordBasis 3 0 J) := by
  rw [spaceMulC_apply, map_sum]
  simp only [map_smul, spaceDualC_spaceC, smul_eq_mul]

/-- **`∑_{I,J} ℓ(e_Ie_J) b_I w_J = ∑_J w_J ℓ(be_J)`**, the left multiplication rule of `ℝ_{3,0}`
in the basis `e_A`. -/
theorem sum_dual_basis_mul (ℓ : Module.Dual ℝ ℝ₃) (b : ℝ₃) (w : Finset (Fin 3) → ℂ) :
    ∑ I : Finset (Fin 3) × Finset (Fin 3),
        (ℓ (sigCliffordBasis 3 0 I.1 * sigCliffordBasis 3 0 I.2) : ℂ) *
          ((sigCliffordBasis 3 0).coord I.1 b : ℂ) * w I.2 =
      ∑ J, w J * ℓ (b * sigCliffordBasis 3 0 J) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun J _ => ?_
  conv_rhs => rw [← (sigCliffordBasis 3 0).sum_repr b]
  rw [Finset.sum_mul, map_sum, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Module.Basis.coord_apply]
  push_cast
  ring

/-- `κ(ω) = −ωe₃`, `ω = ξ/|ξ|`. -/
theorem spaceEven_unitVecAt (ξ : 𝔼) :
    spaceEven (unitVecAt 2 ξ) = -(spaceUnitVec ξ * spaceGen 2) := by
  rw [unitVecAt, map_smul, vecAt, spaceEven_ι', spaceUnitVec, spacePlaneVec]
  simp only [smul_neg, PiLp.smul_apply, smul_eq_mul, mul_smul, ← smul_add, smul_mul_assoc]
  rfl

/-- **The two readings of `𝓗[f] = f` agree on `L₂`**: for `f` with square integrable coordinates
`f_A`, the Fourier-multiplier reading `F[f] = −iωe₃F[f]` (`IsSpaceHilbertFixed`) holds iff the
distribution `∑_A f_A e_A` is fixed by the genuine convolution `h ∗` (`IsSpaceHardyBoundary`). -/
theorem isSpaceHilbertFixed_iff {f : 𝔼 → ℝ₃}
    (hf : ∀ A, MemLp (fun x => (spaceCoord (f x) A : ℂ)) 2) :
    IsSpaceHilbertFixed f ↔ IsSpaceHardyBoundary (spaceOfCoords fun A =>
      (((hf A).toLp _ : Lp ℂ 2 (volume : Measure 𝔼)) : 𝓢'(𝔼, ℂ))) := by
  have hc : MemLp (fun x => spaceC (f x)) 2 := MemLp.of_eval_piLp hf
  set g : 𝔼 → ℂ₃ := ((𝓕 (hc.toLp _) : Lp ℂ₃ 2 (volume : Measure 𝔼)) : 𝔼 → ℂ₃)
  have hg : MemLp g 2 := Lp.memLp _
  -- the coordinates of `F[f]` are the Fourier transforms of the coordinates of `f`
  have hu : ∀ A, IsFunctionDist (𝓕 (((hf A).toLp _ : Lp ℂ 2 (volume : Measure 𝔼)) : 𝓢'(𝔼, ℂ)))
      fun ξ => g ξ A := by
    intro A φ
    refine ⟨(hg.eval_piLp A).integrable_mul (φ.memLp 2), ?_⟩
    have hF := congrArg (fun T : 𝓢'(𝔼, ℂ₃) => T φ)
      (Lp.fourier_toTemperedDistribution_eq (hc.toLp _))
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hF ⊢
    have hF' := congrArg (fun w : ℂ₃ => w A) hF
    simp only at hF'
    rw [eval_integral_piLp (fun i => ((𝓕 φ).memLp 2).integrable_mul
        ((Lp.memLp (hc.toLp _)).eval_piLp i)),
      eval_integral_piLp (fun i => (φ.memLp 2).integrable_mul (hg.eval_piLp i))] at hF'
    calc ∫ x, 𝓕 φ x • ((hf A).toLp _ : Lp ℂ 2 (volume : Measure 𝔼)) x
        = ∫ x, 𝓕 φ x • (hc.toLp _ : Lp ℂ₃ 2 (volume : Measure 𝔼)) x A := by
          refine integral_congr_ae ?_
          filter_upwards [(hf A).coeFn_toLp, hc.coeFn_toLp] with x h1 h2
          rw [h1, h2]
          rfl
      _ = ∫ ξ, φ ξ • g ξ A := hF'
      _ = ∫ ξ, g ξ A * φ ξ := by simp only [smul_eq_mul, mul_comm]
  have hG : ∀ ℓ, IsFunctionDist (𝓕 (spaceOfCoords (fun A =>
      (((hf A).toLp _ : Lp ℂ 2 (volume : Measure 𝔼)) : 𝓢'(𝔼, ℂ))) ℓ))
      fun ξ => spaceDualC ℓ (g ξ) := fun ℓ =>
    isFunctionDist_fourier_basisOfCoords (bs := sigCliffordBasis 3 0) hu ℓ
  -- the symbol `F[h] = iκ(ω)` read through every functional
  set σ : Module.Dual ℝ ℝ₃ → 𝔼 → ℂ := fun ℓ ξ =>
    Complex.I * (ℓ (spaceEven (unitVecAt 2 ξ)) : ℂ) with hσ_def
  have hσm : ∀ ℓ, Measurable (σ ℓ) := fun ℓ => measurable_const.mul
    (Complex.measurable_ofReal.comp (measurable_dual_unitVecAt (ℓ ∘ₗ spaceEven.toLinearMap)))
  have hσb : ∀ ℓ, ∃ C, ∀ ξ, ‖σ ℓ ξ‖ ≤ C := fun ℓ => by
    obtain ⟨C, -, hC⟩ := exists_abs_dual_unitVecAt_le (ℓ ∘ₗ spaceEven.toLinearMap)
    refine ⟨C, fun ξ => ?_⟩
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hC ξ
  set p : Module.Dual ℝ ℝ₃ → Finset (Fin 3) × Finset (Fin 3) → 𝔼 → ℂ := fun ℓ I ξ =>
    (ℓ (sigCliffordBasis 3 0 I.1 * sigCliffordBasis 3 0 I.2) : ℂ) *
      σ ((sigCliffordBasis 3 0).coord I.1) ξ with hp_def
  set q : Finset (Fin 3) × Finset (Fin 3) → 𝔼 → ℂ := fun I ξ =>
    spaceDualC ((sigCliffordBasis 3 0).coord I.2) (g ξ) with hq_def
  have hp : ∀ ℓ I, IsFunctionDist (𝓕 ((ℓ (sigCliffordBasis 3 0 I.1 * sigCliffordBasis 3 0 I.2) :
      ℂ) • spaceHilbertFamily ((sigCliffordBasis 3 0).coord I.1))) (p ℓ I) := fun ℓ I => by
    rw [FourierTransform.fourier_smul]
    exact (isFunctionDist_fourier_spaceHilbertFamily_spaceEven _).smul _
  have hM : ∀ ℓ I, MemLp (fun ξ => p ℓ I ξ * q I ξ) 2 := fun ℓ I => by
    obtain ⟨C, hC⟩ := hσb ((sigCliffordBasis 3 0).coord I.1)
    have hq2 : MemLp (q I) 2 := (spaceDualC _).comp_memLp' hg
    refine hq2.of_le_mul (c := ‖(ℓ (sigCliffordBasis 3 0 I.1 * sigCliffordBasis 3 0 I.2) : ℂ)‖ * C)
      ((measurable_const.mul (hσm _)).aestronglyMeasurable.mul hq2.aestronglyMeasurable)
      (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul, norm_mul]
    gcongr
    exact hC ξ
  have hi : ∀ ℓ I (φ : 𝓢(𝔼, ℂ)), Integrable fun ξ => p ℓ I ξ * q I ξ * φ ξ := fun ℓ I φ =>
    (hM ℓ I).integrable_mul (φ.memLp 2)
  -- `∑_I F[h]_I F[f]_I = ℓ(−iωe₃F[f])`
  have hP : ∀ ℓ ξ, ∑ I, p ℓ I ξ * q I ξ =
      spaceDualC ℓ ((-Complex.I) • spaceMulC (spaceUnitVec ξ * spaceGen 2) (g ξ)) := fun ℓ ξ => by
    have h := sum_dual_basis_mul ℓ (-(spaceUnitVec ξ * spaceGen 2)) fun J => g ξ J
    simp only [hp_def, hq_def, hσ_def, spaceDualC_coord, spaceEven_unitVecAt]
    rw [map_smul, spaceDualC_spaceMulC, smul_eq_mul]
    calc ∑ I : Finset (Fin 3) × Finset (Fin 3),
          (ℓ (sigCliffordBasis 3 0 I.1 * sigCliffordBasis 3 0 I.2) : ℂ) *
            (Complex.I * ((sigCliffordBasis 3 0).coord I.1 (-(spaceUnitVec ξ * spaceGen 2)) : ℂ)) *
              g ξ I.2
        = Complex.I * ∑ I : Finset (Fin 3) × Finset (Fin 3),
          (ℓ (sigCliffordBasis 3 0 I.1 * sigCliffordBasis 3 0 I.2) : ℂ) *
            ((sigCliffordBasis 3 0).coord I.1 (-(spaceUnitVec ξ * spaceGen 2)) : ℂ) * g ξ I.2 := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun I _ => by ring
      _ = _ := by
          rw [h, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun J _ => ?_
          rw [neg_mul, map_neg, Complex.ofReal_neg]
          ring
  constructor
  · rintro ⟨h, hfix⟩
    have hfix' : ∀ᵐ ξ, g ξ = (-Complex.I) • spaceMulC (spaceUnitVec ξ * spaceGen 2) (g ξ) := hfix
    refine ⟨fun ℓ => memSobolev_two_iff.2 ⟨_, hG ℓ, ?_⟩, fun ℓ => ?_⟩
    · have h2 := (spaceDualC ℓ).comp_memLp' hg
      simpa only [sobolevWeight_zero, Complex.ofReal_one, one_mul, Function.comp_def] using h2
    · refine isTemperedProductSum_of_functions (hp ℓ) (fun I => hG _) (hi ℓ)
        ((hG ℓ).congr_ae ?_)
      filter_upwards [hfix'] with ξ hξ
      rw [hP ℓ ξ, ← hξ]
  · rintro ⟨-, hconv⟩
    refine ⟨hc, ?_⟩
    have hae : ∀ A, ∀ᵐ ξ, g ξ A =
        ((-Complex.I) • spaceMulC (spaceUnitVec ξ * spaceGen 2) (g ξ)) A := fun A => by
      have hS : MemLp (fun ξ => ∑ I, p ((sigCliffordBasis 3 0).coord A) I ξ * q I ξ) 2 :=
        memLp_finsetSum _ fun I _ => hM _ I
      have hR := (isFunctionDist_lp (hS.toLp _)).congr_ae hS.coeFn_toLp
      have hU := IsTemperedProductSum.unique (hconv ((sigCliffordBasis 3 0).coord A))
        (isTemperedProductSum_of_functions (hp _) (fun I => hG _) (hi _) hR)
      have h1 := hG ((sigCliffordBasis 3 0).coord A)
      rw [hU] at h1
      filter_upwards [h1.ae_eq hR] with ξ hξ
      rw [← spaceDualC_coord A (g ξ), hξ, hP, spaceDualC_coord]
    filter_upwards [ae_all_iff.2 hae] with ξ hξ
    ext A
    exact hξ A

/-! ### Non-tangential boundary values and `H²(ℝ²; ℝ₃)` -/

/-- The cone `{(x, z) | z > 0, |x − x₀| < αz}` with vertex `(x₀, 0)`, as a filter at the vertex. -/
def spaceCone (x₀ : 𝔼) (α : ℝ) : Filter (𝔼 × ℝ) :=
  𝓝[{p | 0 < p.2 ∧ ‖p.1 - x₀‖ < α * p.2}] (x₀, 0)

theorem spaceCone_neBot (x₀ : 𝔼) {α : ℝ} (hα : 0 < α) : (spaceCone x₀ α).NeBot := by
  rw [spaceCone, ← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  refine ⟨(x₀, ε / 2), ⟨by positivity, by simp only [sub_self, norm_zero]; positivity⟩, ?_⟩
  rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by positivity)]
  simp only [max_lt_iff]
  exact ⟨hε, by linarith⟩

/-- **Non-tangential convergence** [BDKD06c, §2.3]: `F ∈ H²(ℝ³₊; ℝ₃)` converges to its `L₂`
boundary value `f` inside every cone `|x − x₀| < αz`, at almost every `x₀`: `F` is the Poisson
integral of `f` (`halfSpaceExt_eq_integral_poisson`), which converges at the Lebesgue points of `f`
(`ae_tendsto_integral_halfSpacePoisson_nontangential`). -/
theorem IsSpaceHardyUpper.ae_tendsto_nontangential {F : 𝔼 × ℝ → ℝ₃} (hF : IsSpaceHardyUpper F)
    {f : 𝔼 → ℝ₃} (hf : MemLp (fun x => spaceC (f x)) 2)
    (hlim : Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0)) :
    ∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p => spaceC (F p)) (spaceCone x₀ α) (𝓝 (spaceC (f x₀))) := by
  obtain ⟨G, hG, -, hrep, -, hbd⟩ := hF.exists_rep
  filter_upwards [ae_tendsto_integral_halfSpacePoisson_nontangential (memLp_halfSpaceTrace G),
    hbd f hf hlim] with x₀ h1 h2 α hα
  have h2' : spaceC (f x₀) = halfSpaceTrace G x₀ := h2
  rw [h2']
  refine (h1 α hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [hrep p hp.1, show halfSpaceExt G p = halfSpaceExt G (p.1, p.2) from rfl,
    halfSpaceExt_eq_integral_poisson hG hp.1, halfSpaceTrace_of_memLp hG]

/-- **`f` is a non-tangential boundary value**: the non-tangential limit of some
`F ∈ H²(ℝ³₊; ℝ₃)` at almost every point, inside every cone. -/
def IsSpaceNontangentialBoundary (f : 𝔼 → ℝ₃) : Prop :=
  ∃ F : 𝔼 × ℝ → ℝ₃, IsSpaceHardyUpper F ∧
    ∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p => spaceC (F p)) (spaceCone x₀ α) (𝓝 (spaceC (f x₀)))

/-- **`f ∈ H²(ℝ²; ℝ₃)`** [BDKD06c, §2.3]: the class of `f` lies in the closure in `L₂` of the
non-tangential boundary values of the functions of `H²(ℝ³₊; ℝ₃)`. -/
def IsSpaceHardyPlane (f : 𝔼 → ℝ₃) : Prop :=
  ∃ hf : MemLp (fun x => spaceC (f x)) 2 (volume : Measure 𝔼), hf.toLp _ ∈ closure
    {φ : Lp ℂ₃ 2 (volume : Measure 𝔼) | ∃ g : 𝔼 → ℝ₃, IsSpaceNontangentialBoundary g ∧
      ∃ hg : MemLp (fun x => spaceC (g x)) 2 (volume : Measure 𝔼), φ = hg.toLp _}

/-- The classes in `L₂` with `F[f] = −iωe₃F[f]`. -/
def spaceHilbertFixedSet : Set (Lp ℂ₃ 2 (volume : Measure 𝔼)) :=
  {φ | ∀ᵐ ξ, ((𝓕 φ : Lp ℂ₃ 2 (volume : Measure 𝔼)) : 𝔼 → ℂ₃) ξ =
    (-Complex.I) • spaceMulC (spaceUnitVec ξ * spaceGen 2)
      (((𝓕 φ : Lp ℂ₃ 2 (volume : Measure 𝔼)) : 𝔼 → ℂ₃) ξ)}

/-- **`{f ∈ L₂ | 𝓗[f] = f}` is closed**: an `L₂` limit has an almost everywhere convergent
subsequence, also after the Fourier transform. -/
theorem isClosed_spaceHilbertFixedSet : IsClosed spaceHilbertFixedSet := by
  refine isClosed_of_closure_subset fun φ hφ => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hφ
  have hF : Tendsto (fun k => (𝓕 (u k) : Lp ℂ₃ 2 (volume : Measure 𝔼))) atTop (𝓝 (𝓕 φ)) :=
    ((Lp.fourierTransformₗᵢ 𝔼 ℂ₃).continuous.tendsto φ).comp hlim
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hF).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 fun k => hu (ns k)] with ξ hξ hk
  have h1 := (((spaceMulC (spaceUnitVec ξ * spaceGen 2)).continuous.const_smul
    (-Complex.I)).tendsto _).comp hξ
  exact tendsto_nhds_unique hξ (h1.congr' (Eventually.of_forall fun k => (hk k).symm))

/-- **A non-tangential boundary value is the `L₂` boundary value**, so it is fixed by `𝓗`. -/
theorem IsSpaceNontangentialBoundary.isSpaceHilbertFixed {g : 𝔼 → ℝ₃}
    (hg : IsSpaceNontangentialBoundary g) : IsSpaceHilbertFixed g := by
  obtain ⟨F, hF, hnt⟩ := hg
  obtain ⟨f, ⟨hf, hfix⟩, hlim, -⟩ := hF.exists_boundary
  have hae : (fun x => spaceC (f x)) =ᵐ[volume] fun x => spaceC (g x) := by
    filter_upwards [hF.ae_tendsto_nontangential hf hlim, hnt] with x₀ h1 h2
    have := spaceCone_neBot x₀ one_pos
    exact tendsto_nhds_unique (h1 1 one_pos) (h2 1 one_pos)
  have hg2 : MemLp (fun x => spaceC (g x)) 2 := hf.ae_eq hae
  refine ⟨hg2, ?_⟩
  rw [show hg2.toLp _ = hf.toLp _ from (MemLp.toLp_eq_toLp_iff _ _).2 hae.symm]
  exact hfix

/-- **`H²(ℝ²; ℝ₃) = {f ∈ L₂ | 𝓗[f] = f}`**: every `f ∈ L₂` with `𝓗[f] = f` is a non-tangential
boundary value, and these form a closed set. -/
theorem isSpaceHardyPlane_iff {f : 𝔼 → ℝ₃} : IsSpaceHardyPlane f ↔ IsSpaceHilbertFixed f := by
  constructor
  · rintro ⟨hf, hcl⟩
    refine ⟨hf, closure_minimal ?_ isClosed_spaceHilbertFixedSet hcl⟩
    rintro φ ⟨g, hg, hg2, rfl⟩
    obtain ⟨hg2', hk⟩ := hg.isSpaceHilbertFixed
    exact hk
  · intro hfix
    obtain ⟨F, hF, hlim⟩ := hfix.exists_hardy
    obtain ⟨hf, -⟩ := hfix
    exact ⟨hf, subset_closure ⟨f, ⟨F, hF, hF.ae_tendsto_nontangential hf hlim⟩, hf, rfl⟩⟩

/-- **`H²(ℝ²; ℝ₃)` is the `L₂` space fixed by the Hilbert transform `𝓗 = h ∗`** of
[BDKD06c, §4], a genuine convolution of tempered distributions (`IsSpaceHardyBoundary`). -/
theorem isSpaceHardyPlane_iff_isSpaceHardyBoundary {f : 𝔼 → ℝ₃}
    (hf : ∀ A, MemLp (fun x => (spaceCoord (f x) A : ℂ)) 2) :
    IsSpaceHardyPlane f ↔ IsSpaceHardyBoundary (spaceOfCoords fun A =>
      (((hf A).toLp _ : Lp ℂ 2 (volume : Measure 𝔼)) : 𝓢'(𝔼, ℂ))) :=
  isSpaceHardyPlane_iff.trans (isSpaceHilbertFixed_iff hf)

/-- **`H²(ℝ³₊; ℝ₃) ≅ H²(ℝ²; ℝ₃)`** [BDKD06c, §2.3]: the boundary value, non-tangential almost
everywhere and in `L₂`, is an isometric bijection from `H²(ℝ³₊; ℝ₃)` onto `H²(ℝ²; ℝ₃)`,
`‖f‖₂² = sup_{z>0} ‖F(·, z)‖₂²`. -/
theorem spaceHardyUpper_iso :
    (∀ F : 𝔼 × ℝ → ℝ₃, IsSpaceHardyUpper F → ∃ f : 𝔼 → ℝ₃, IsSpaceHardyPlane f ∧
      (∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p => spaceC (F p)) (spaceCone x₀ α)
        (𝓝 (spaceC (f x₀)))) ∧
      Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      IsLUB {r | ∃ z, 0 < z ∧ r = ∫ x, ‖spaceC (F (x, z))‖ ^ 2} (∫ x, ‖spaceC (f x)‖ ^ 2)) ∧
    (∀ f : 𝔼 → ℝ₃, IsSpaceHardyPlane f → ∃ F : 𝔼 × ℝ → ℝ₃, IsSpaceHardyUpper F ∧
      (∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p => spaceC (F p)) (spaceCone x₀ α)
        (𝓝 (spaceC (f x₀)))) ∧
      Tendsto (fun z => ∫ x, ‖spaceC (F (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ (F₁ F₂ : 𝔼 × ℝ → ℝ₃) (f : 𝔼 → ℝ₃), IsSpaceHardyUpper F₁ → IsSpaceHardyUpper F₂ →
      MemLp (fun x => spaceC (f x)) 2 →
      Tendsto (fun z => ∫ x, ‖spaceC (F₁ (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun z => ∫ x, ‖spaceC (F₂ (x, z) - f x)‖ ^ 2) (𝓝[>] 0) (𝓝 0) →
      ∀ q : 𝔼 × ℝ, 0 < q.2 → F₁ q = F₂ q := by
  refine ⟨fun F hF => ?_, fun f hf => ?_,
    fun _ _ _ h₁ h₂ hf hl₁ hl₂ _ hq => h₁.eq_of_tendsto h₂ hf hl₁ hl₂ hq⟩
  · obtain ⟨f, hfix, hlim, hlub⟩ := hF.exists_boundary
    exact ⟨f, isSpaceHardyPlane_iff.2 hfix, hF.ae_tendsto_nontangential hfix.1 hlim, hlim, hlub⟩
  · have hfix := isSpaceHardyPlane_iff.1 hf
    obtain ⟨F, hF, hlim⟩ := hfix.exists_hardy
    exact ⟨F, hF, hF.ae_tendsto_nontangential hfix.1 hlim, hlim⟩

end CliffordAnalysis
