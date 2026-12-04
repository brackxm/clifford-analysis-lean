/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Hardy.HarmonicRotationBounds
public import CliffordAnalysis.Hardy.SzegoDiagonals.Eulerian.EulerianTransportCorrection

@[expose] public section

/-!
# Smooth scalar multiplication: quantitative Casimir estimates on each mode

Work in the algebraic submodule of globally smooth ambient functions.
Rotations and smooth restriction are genuine linear maps there. A word
of r ordered angular derivatives of hP has L² norm bounded by
C(h,word) (1+d)^r ||P||_2 when P is homogeneous harmonic of degree d.
Induction uses the exact product rule and harmonic rotation energy.

The same estimate for (1-Casimir)^s costs 2s powers of degree.
The bound is deliberately non-sharp but uniform in d and P.
It supplies the finite-mode estimates needed for rapidly decreasing
Hardy expansions.
-/

noncomputable section

set_option maxRecDepth 4096

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierCasimir

open ExistingSphereGradientIBP ExistingHarmonicRotationBounds

/-- The ambient space `ℝᵐ`. -/
abbrev A (m : ℕ) := EuclideanSpace ℝ (Fin m)
/-- The coefficient space of the Clifford algebra of `ℝᵐ`, indexed by the subsets of `Fin m`. -/
abbrev V (m : ℕ) := EuclideanSpace ℝ (Finset (Fin m))
/-- The Clifford-valued `L²` space of the unit sphere `S^{m-1}`. -/
abbrev H (m : ℕ) := CliffordSphereL2 m

/-- The submodule of `C^∞` functions `ℝᵐ → W`. -/
abbrev smoothSpace (m : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :
    Submodule ℝ (A m → W) where
  carrier := {f | ContDiff ℝ ∞ f}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : A m => (0 : W))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ f at hf
    change ContDiff ℝ ∞ g at hg
    exact hf.add hg
  smul_mem' := by
    intro c f hf
    change ContDiff ℝ ∞ f at hf
    exact contDiff_const.smul hf

/-- The space of `C^∞` functions `ℝᵐ → W`, as a real vector space. -/
abbrev SmoothFn (m : ℕ) (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] :=
  smoothSpace m W

theorem smoothFn_contDiff {m : ℕ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f : SmoothFn m W) :
    ContDiff ℝ ∞ f.1 := f.2

/-- The restriction of a smooth Clifford-valued function on `ℝᵐ` to the unit sphere, as a linear map
into the sphere `L²` space. -/
def traceLinear (m : ℕ) : SmoothFn m (V m) →ₗ[ℝ] H m where
  toFun := fun f => smoothSphereTrace f.1 f.2
  map_add' := fun f g => by
    apply Lp.ext
    filter_upwards [smoothSphereTrace_ae (f+g).1 (f+g).2,
      Lp.coeFn_add (smoothSphereTrace f.1 f.2) (smoothSphereTrace g.1 g.2),
      smoothSphereTrace_ae f.1 f.2,smoothSphereTrace_ae g.1 g.2]
      with θ h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.add_apply,h₃,h₄] ; rfl
  map_smul' := fun c f => by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [smoothSphereTrace_ae (c • f).1 (c • f).2,
      Lp.coeFn_smul c (smoothSphereTrace f.1 f.2),
      smoothSphereTrace_ae f.1 f.2] with θ h₁ h₂ h₃
    rw [h₁,h₂,Pi.smul_apply,h₃] ; rfl

/-- A Clifford polynomial as a smooth function on `ℝᵐ`. -/
def polyFn (P : CliffordPolynomial m) : SmoothFn m (V m) :=
  ⟨realizedPolynomial P,smooth_realizedPolynomial P⟩

theorem traceLinear_polyFn (P : CliffordPolynomial m) :
    traceLinear m (polyFn P) = sphereRestrictL2 m P :=
  trace_realizedPolynomial P

/-- The pointwise product `h • f` of a smooth scalar function `h` and a smooth function `f`. -/
def smoothProduct {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (h : SmoothFn m ℝ) (f : SmoothFn m W) : SmoothFn m W :=
  ⟨fun x => h.1 x • f.1 x,(smoothFn_contDiff h).smul (smoothFn_contDiff f)⟩

/-- The restriction of a smooth scalar function to the unit sphere, as a continuous function. -/
def scalarBoundary (h : SmoothFn m ℝ) : C(unitSphere m,ℝ) :=
  ⟨fun θ => h.1 θ.1,(smoothFn_contDiff h).continuous.comp continuous_subtype_val⟩

theorem norm_traceLinear_product_le (h : SmoothFn m ℝ) (f : SmoothFn m (V m)) :
    ‖traceLinear m (smoothProduct h f)‖ ≤
      ‖scalarBoundary h‖ * ‖traceLinear m f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [smoothSphereTrace_ae (smoothProduct h f).1 (smoothProduct h f).2,
    smoothSphereTrace_ae f.1 f.2] with θ h₁ h₂
  change ‖(smoothSphereTrace (smoothProduct h f).1 (smoothProduct h f).2) θ‖ ≤
    ‖scalarBoundary h‖ * ‖(smoothSphereTrace f.1 f.2) θ‖
  rw [h₁,h₂]
  change ‖(scalarBoundary h) θ • f.1 θ.1‖ ≤ ‖scalarBoundary h‖ * ‖f.1 θ.1‖
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right ((scalarBoundary h).norm_coe_le_norm θ) (norm_nonneg _)

/-- The angular derivative `L_{ij}` along the rotation field of the `(i, j)` plane, as a linear map
on smooth functions. -/
def rotationLinear {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i j : Fin m) : SmoothFn m W →ₗ[ℝ] SmoothFn m W where
  toFun := fun f => ⟨sphereRotationDerivative i j f.1,
    smooth_sphereRotationDerivative i j f.2⟩
  map_add' := fun f g => by
    apply Subtype.ext
    funext x
    change fderiv ℝ (f.1+g.1) x (angularField i j x) =
      fderiv ℝ f.1 x (angularField i j x) + fderiv ℝ g.1 x (angularField i j x)
    rw [fderiv_add ((smoothFn_contDiff f).differentiable (by simp) x) ((smoothFn_contDiff g).differentiable (by simp) x)] ; rfl
  map_smul' := fun c f => by
    apply Subtype.ext
    funext x
    change fderiv ℝ (c • f.1) x (angularField i j x) =
      c • fderiv ℝ f.1 x (angularField i j x)
    rw [fderiv_const_smul ((smoothFn_contDiff f).differentiable (by simp) x) c] ; rfl

theorem rotationLinear_polyFn (i j : Fin m) (P : CliffordPolynomial m) :
    rotationLinear i j (polyFn P) = polyFn (polynomialAngularMomentum i j P) := by
  apply Subtype.ext
  exact sphereRotationDerivative_realizedPolynomial i j P

/-- Exact first Leibniz rule on the smooth-function submodule. -/
theorem rotationLinear_product {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i j : Fin m) (h : SmoothFn m ℝ) (f : SmoothFn m W) :
    rotationLinear i j (smoothProduct h f) =
      smoothProduct (rotationLinear i j h) f + smoothProduct h (rotationLinear i j f) := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (h.1 • f.1) x (angularField i j x) =
    (fderiv ℝ h.1 x (angularField i j x)) • f.1 x +
      h.1 x • fderiv ℝ f.1 x (angularField i j x)
  rw [fderiv_smul ((smoothFn_contDiff h).differentiable (by simp) x) ((smoothFn_contDiff f).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,
    ContinuousLinearMap.smulRight_apply]
  exact add_comm _ _

theorem norm_rotation_le_all (hm : 3 ≤ m) (P : CliffordPolynomial m) (d : ℕ)
    (hP : P ∈ homogeneousHarmonicSubmodule m d) (i j : Fin m) :
    ‖sphereRestrictL2 m (polynomialAngularMomentum i j P)‖ ≤
      ((m : ℝ)+1)*(1+(d : ℝ))*‖sphereRestrictL2 m P‖ := by
  by_cases hij : i < j
  · exact norm_rotation_le hm P d hP i j hij
  by_cases he : i = j
  · subst j
    rw [polynomialAngularMomentum_eq_coordinatePartial,sub_self,map_zero,norm_zero]
    positivity
  have hji : j < i := lt_of_le_of_ne (le_of_not_gt hij) (Ne.symm he)
  have hneg : polynomialAngularMomentum i j P = -polynomialAngularMomentum j i P := by
    rw [polynomialAngularMomentum_eq_coordinatePartial,
      polynomialAngularMomentum_eq_coordinatePartial]
    abel
  rw [hneg,map_neg,norm_neg]
  exact norm_rotation_le hm P d hP j i hji

/-- The head is applied first. This orientation makes induction
use the product rule before the remaining derivative word. -/
def rotationWord {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    List (Fin m × Fin m) → (SmoothFn m W →ₗ[ℝ] SmoothFn m W)
  | [] => LinearMap.id
  | ij :: w => (rotationWord w).comp (rotationLinear ij.1 ij.2)

/-- The positive scalar Casimir as a linear map on smooth functions.
Its value is exactly 1-Delta_S in the previous actual smooth model. -/
def positiveCasimirLinear (m : ℕ) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] :
    SmoothFn m W →ₗ[ℝ] SmoothFn m W :=
  LinearMap.id - ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
    (rotationLinear i j).comp (rotationLinear i j)

theorem rotationLinear_coe {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (i j : Fin m) (f : SmoothFn m W) :
    (rotationLinear i j f).1 = sphereRotationDerivative i j f.1 := rfl

theorem positiveCasimirLinear_coe (f : SmoothFn m (V m)) :
    (positiveCasimirLinear m f).1 =
      fun x => f.1 x - smoothSphereCasimir f.1 x := by
  funext x
  simp only [positiveCasimirLinear,LinearMap.sub_apply,LinearMap.id_apply,
    LinearMap.sum_apply,LinearMap.comp_apply,Submodule.coe_sub,Submodule.coe_sum,
    Pi.sub_apply,Finset.sum_apply,rotationLinear_coe,smoothSphereCasimir]

/-- The `s`-th power `(1 - C)ˢ f` of the positive Casimir operator, `C = ∑_{i<j} L_{ij}²` the sum of
squared angular derivatives. -/
def casimirIterate {m : ℕ} : ℕ → SmoothFn m (V m) → SmoothFn m (V m)
  | 0, f => f
  | s + 1, f => positiveCasimirLinear m (casimirIterate s f)

theorem casimirIterate_coe (s : ℕ) (f : SmoothFn m (V m)) :
    (casimirIterate s f).1 = casimirPower s f.1 := by
  induction s with
  | zero => rfl
  | succ s ih =>
      change (positiveCasimirLinear m (casimirIterate s f)).1 = _
      rw [positiveCasimirLinear_coe,ih] ; rfl

theorem traceLinear_casimirIterate (s : ℕ) (f : SmoothFn m (V m)) :
    traceLinear m (casimirIterate s f) =
      smoothSphereTrace (casimirPower s f.1) (smooth_casimirPower s f.1 f.2) := by
  apply Lp.ext
  filter_upwards [smoothSphereTrace_ae (casimirIterate s f).1 (casimirIterate s f).2,
    smoothSphereTrace_ae (casimirPower s f.1) (smooth_casimirPower s f.1 f.2)]
    with θ h₁ h₂
  change (smoothSphereTrace (casimirIterate s f).1 (casimirIterate s f).2) θ = _
  rw [h₁,h₂,casimirIterate_coe]

end CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierCasimir

namespace CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierDegree

open ExistingSmoothMultiplierCasimir ExistingSphereGradientIBP
open ExistingEulerianTransportCorrection ExistingHarmonicRotationBounds


/-- Use the actual bounded L² multiplier, not a polynomial product
or an abstract assumed Sobolev multiplier. -/
theorem traceLinear_product_eq_multiplier (h : SmoothFn m ℝ)
    (f : SmoothFn m (V m)) :
    traceLinear m (smoothProduct h f) =
      scalarMultiplier (scalarBoundary h) (traceLinear m f) := by
  apply Lp.ext
  filter_upwards [smoothSphereTrace_ae (smoothProduct h f).1 (smoothProduct h f).2,
    scalarMultiplier_ae (scalarBoundary h) (traceLinear m f),
    smoothSphereTrace_ae f.1 f.2] with θ h₁ h₂ h₃
  change (smoothSphereTrace (smoothProduct h f).1 (smoothProduct h f).2) θ =
    (scalarMultiplier (scalarBoundary h) (traceLinear m f)) θ
  rw [h₁,h₂]
  change (h.1 θ.1 • f.1 θ.1) = h.1 θ.1 •
    (smoothSphereTrace f.1 f.2) θ
  rw [h₃]

/-- Orthogonal harmonic modes need square summability, not absolute
summability. The actual spherical harmonic Hilbert sum reconstructs
their L² limit with the sharp majorant norm. -/
theorem exists_hasSum_harmonic_modes_of_majorant {m : ℕ}
    (P : ℕ → CliffordPolynomial m) (b : ℕ → ℝ) (B : ℝ)
    (hP : ∀ d, P d ∈ homogeneousHarmonicSubmodule m d)
    (hB : 0 ≤ B) (hb : HasSum (fun d => b d ^ 2) (B ^ 2))
    (h : ∀ d, ‖sphereRestrictL2 m (P d)‖ ≤ b d) :
    ∃ Q : CliffordSphereL2 m, HasSum (fun d => sphereRestrictL2 m (P d)) Q ∧
      ‖Q‖ ≤ B := by
  have hm (d : ℕ) : sphereRestrictL2 m (P d) ∈ cliffordSphericalHarmonicL2 m d :=
    ⟨P d, hP d, rfl⟩
  have hs : Summable (fun d => ‖sphereRestrictL2 m (P d)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun d => pow_le_pow_left₀ (norm_nonneg _) (h d) 2) hb.summable
  let u : (d : ℕ) → cliffordSphericalHarmonicL2 m d :=
    fun d => ⟨sphereRestrictL2 m (P d), hm d⟩
  have hu : Memℓp u (2 : ENNReal) := by
    apply memℓp_gen
    have htwo : (2 : ENNReal).toReal = 2 := by norm_num
    change Summable (fun d : ℕ =>
      ‖sphereRestrictL2 m (P d)‖ ^ ((2 : ENNReal).toReal))
    simpa only [htwo, Real.rpow_ofNat] using hs
  let U : lp (fun d => ↥(cliffordSphericalHarmonicL2 m d)) 2 := ⟨u, hu⟩
  let Hsum := cliffordSphericalHarmonicL2_isHilbertSum (n := m)
  let Q := Hsum.linearIsometryEquiv.symm U
  have hQ : HasSum (fun d => sphereRestrictL2 m (P d)) Q :=
    Hsum.hasSum_linearIsometryEquiv_symm U
  have hQsq : HasSum (fun d => ‖sphereRestrictL2 m (P d)‖ ^ 2) (‖Q‖ ^ 2) :=
    (hasSum_norm_sq_starProjection_of_isHilbertSum Hsum Q).congr_fun fun d => by
      rw [starProjection_eq_of_hasSum Hsum.OrthogonalFamily hm hQ d]
  have hle := hQsq.summable.tsum_le_tsum
    (fun d => pow_le_pow_left₀ (norm_nonneg _) (h d) 2) hb.summable
  rw [hQsq.tsum_eq, hb.tsum_eq] at hle
  exact ⟨Q, hQ, (sq_le_sq₀ (norm_nonneg _) hB).mp hle⟩

/-- A series bound for a polynomial operation measured on actual harmonic
degree modes. This predicate asks for convergence of the operated series,
not summability of the individual output norms. -/
def DegreeSeriesBound {m : ℕ} (k : ℕ)
    (F : CliffordPolynomial m → CliffordSphereL2 m) (C : ℝ) : Prop :=
  ∀ (P : ℕ → CliffordPolynomial m) (b : ℕ → ℝ) (B : ℝ),
    (∀ d, P d ∈ homogeneousHarmonicSubmodule m d) →
    0 ≤ B → HasSum (fun d => b d ^ 2) (B ^ 2) →
    (∀ d : ℕ, (1+(d : ℝ))^k * ‖sphereRestrictL2 m (P d)‖ ≤ b d) →
    ∃ Q : CliffordSphereL2 m, HasSum (fun d => F (P d)) Q ∧ ‖Q‖ ≤ C*B

theorem DegreeSeriesBound.mono {m k l : ℕ}
    {F : CliffordPolynomial m → CliffordSphereL2 m} {C : ℝ}
    (h : DegreeSeriesBound k F C) (hkl : k ≤ l) : DegreeSeriesBound l F C := by
  intro P b B hP hB hb hmajor
  apply h P b B hP hB hb
  intro d
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  exact (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith : 1 ≤ 1+(d : ℝ)) hkl)
    (norm_nonneg _)).trans (hmajor d)

theorem DegreeSeriesBound.zero (m k : ℕ) :
    DegreeSeriesBound k (fun _ : CliffordPolynomial m => (0 : CliffordSphereL2 m)) 0 := by
  intro P b B hP hB hb hmajor
  exact ⟨0, hasSum_zero, by simp⟩

theorem DegreeSeriesBound.add {m k : ℕ}
    {F G : CliffordPolynomial m → CliffordSphereL2 m} {C D : ℝ}
    (hF : DegreeSeriesBound k F C) (hG : DegreeSeriesBound k G D) :
    DegreeSeriesBound k (fun P => F P + G P) (C+D) := by
  intro P b B hP hB hb hmajor
  obtain ⟨Q,hQ,hQb⟩ := hF P b B hP hB hb hmajor
  obtain ⟨R,hR,hRb⟩ := hG P b B hP hB hb hmajor
  refine ⟨Q+R,hQ.add hR,?_⟩
  calc
    ‖Q+R‖ ≤ ‖Q‖+‖R‖ := norm_add_le _ _
    _ ≤ C*B+D*B := add_le_add hQb hRb
    _ = _ := by ring

theorem DegreeSeriesBound.sub {m k : ℕ}
    {F G : CliffordPolynomial m → CliffordSphereL2 m} {C D : ℝ}
    (hF : DegreeSeriesBound k F C) (hG : DegreeSeriesBound k G D) :
    DegreeSeriesBound k (fun P => F P - G P) (C+D) := by
  intro P b B hP hB hb hmajor
  obtain ⟨Q,hQ,hQb⟩ := hF P b B hP hB hb hmajor
  obtain ⟨R,hR,hRb⟩ := hG P b B hP hB hb hmajor
  refine ⟨Q-R,hQ.sub hR,?_⟩
  calc
    ‖Q-R‖ ≤ ‖Q‖+‖R‖ := norm_sub_le _ _
    _ ≤ C*B+D*B := add_le_add hQb hRb
    _ = _ := by ring

theorem degreeSeriesBound_finset_sum {m k : ℕ} {ι : Type*}
    (S : Finset ι) {F : ι → CliffordPolynomial m → CliffordSphereL2 m}
    {C : ι → ℝ} (h : ∀ i ∈ S, DegreeSeriesBound k (F i) (C i)) :
    DegreeSeriesBound k (fun P => ∑ i ∈ S, F i P) (∑ i ∈ S, C i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using DegreeSeriesBound.zero m k
  | insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (h i (Finset.mem_insert_self _ _)).add
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The extra rotation is absorbed by one degree weight before the
operation, since rotations preserve each harmonic subspace. -/
theorem DegreeSeriesBound.rotation {m k : ℕ} (hm : 3 ≤ m)
    {F : CliffordPolynomial m → CliffordSphereL2 m} {C : ℝ}
    (h : DegreeSeriesBound k F C) (i j : Fin m) :
    DegreeSeriesBound (k+1) (fun P => F (polynomialAngularMomentum i j P))
      (C*((m : ℝ)+1)) := by
  intro P b B hP hB hb hmajor
  let c : ℝ := (m : ℝ)+1
  let Q (d : ℕ) := polynomialAngularMomentum i j (P d)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hQ (d : ℕ) : Q d ∈ homogeneousHarmonicSubmodule m d :=
    ExistingHarmonicRotationBounds.angularMomentum_mem_homogeneousHarmonic (P d) d (hP d) i j
  have hb' : HasSum (fun d => (c*b d)^2) ((c*B)^2) := by
    simpa only [mul_pow, smul_eq_mul] using hb.const_smul (c^2)
  have hmajor' (d : ℕ) :
      (1+(d : ℝ))^k * ‖sphereRestrictL2 m (Q d)‖ ≤ c*b d := by
    calc
      _ ≤ (1+(d : ℝ))^k * (c*(1+(d : ℝ))*‖sphereRestrictL2 m (P d)‖) :=
        mul_le_mul_of_nonneg_left (norm_rotation_le_all hm (P d) d (hP d) i j)
          (by positivity)
      _ = c*((1+(d : ℝ))^(k+1)*‖sphereRestrictL2 m (P d)‖) := by
        rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmajor d) hc
  obtain ⟨R,hR,hRb⟩ := h Q (fun d => c*b d) (c*B) hQ
    (mul_nonneg hc hB) hb' hmajor'
  refine ⟨R,hR,?_⟩
  calc
    ‖R‖ ≤ C*(c*B) := hRb
    _ = C*((m : ℝ)+1)*B := by dsimp [c]; ring

/-- The differentiated smooth product is an unconditionally convergent
series with the exact rotation-word degree cost. Leibniz splitting uses
finite sums of convergent orthogonal-input series, not an ℓ¹ estimate
of the individual differentiated products. -/
theorem exists_degreeSeriesBound_rotationWord_product (hm : 3 ≤ m)
    (w : List (Fin m × Fin m)) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ DegreeSeriesBound w.length
      (fun P => traceLinear m (rotationWord w (smoothProduct h (polyFn P)))) C := by
  induction w generalizing h with
  | nil =>
      let M := scalarMultiplier (scalarBoundary h)
      refine ⟨‖M‖,norm_nonneg _,?_⟩
      intro P b B hP hB hb hmajor
      have hmajor' (d : ℕ) : ‖sphereRestrictL2 m (P d)‖ ≤ b d := by
        simpa only [List.length_nil,pow_zero,one_mul] using hmajor d
      obtain ⟨Q,hQ,hQb⟩ := exists_hasSum_harmonic_modes_of_majorant P b B hP hB hb hmajor'
      refine ⟨M Q,?_,?_⟩
      · simpa only [rotationWord,LinearMap.id_apply,traceLinear_product_eq_multiplier,
          traceLinear_polyFn] using hQ.mapL M
      · exact (M.le_opNorm Q).trans (mul_le_mul_of_nonneg_left hQb (norm_nonneg M))
  | cons ij w ih =>
      obtain ⟨C,hC,h₁⟩ := ih (rotationLinear ij.1 ij.2 h)
      obtain ⟨D,hD,h₂⟩ := ih h
      refine ⟨C+D*((m : ℝ)+1),by positivity,?_⟩
      have h₁' := DegreeSeriesBound.mono h₁ (Nat.le_succ w.length)
      have h₂' := DegreeSeriesBound.rotation hm h₂ ij.1 ij.2
      simpa only [List.length_cons,rotationWord,LinearMap.comp_apply,
        rotationLinear_product,rotationLinear_polyFn,map_add] using h₁'.add h₂'

/-- The positive Casimir is a finite sum of rotation pairs and the
identity. The same convergent-series calculus therefore gives its
exact order 2s, including any subsequent rotation word. -/
theorem exists_degreeSeriesBound_rotationWord_casimir (hm : 3 ≤ m) (s : ℕ)
    (w : List (Fin m × Fin m)) (h : SmoothFn m ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ DegreeSeriesBound (2*s+w.length)
      (fun P => traceLinear m (rotationWord w (casimirIterate s (smoothProduct h (polyFn P))))) C := by
  induction s generalizing w with
  | zero =>
      simpa only [casimirIterate,mul_zero,zero_add] using
        exists_degreeSeriesBound_rotationWord_product hm w h
  | succ s ih =>
      obtain ⟨C,hC,h₀⟩ := ih w
      have hp (i j : Fin m) := ih ((i,j)::(i,j)::w)
      choose K hK hterm using hp
      refine ⟨C+∑ i : Fin m, ∑ j ∈ Finset.Ioi i, K i j,
        add_nonneg hC (Finset.sum_nonneg fun i _ =>
          Finset.sum_nonneg fun j _ => hK i j),?_⟩
      have h₀' : DegreeSeriesBound (2*(s+1)+w.length)
          (fun P => traceLinear m (rotationWord w (casimirIterate s (smoothProduct h (polyFn P))))) C :=
        h₀.mono (by omega)
      have hterm' (i j : Fin m) : DegreeSeriesBound (2*(s+1)+w.length)
          (fun P => traceLinear m (rotationWord ((i,j)::(i,j)::w)
            (casimirIterate s (smoothProduct h (polyFn P))))) (K i j) := by
        have he : 2*s+((i,j)::(i,j)::w).length = 2*(s+1)+w.length := by
          simp only [List.length_cons]; omega
        simpa only [he] using hterm i j
      have hsum : DegreeSeriesBound (2*(s+1)+w.length)
          (fun P => ∑ i : Fin m, ∑ j ∈ Finset.Ioi i,
            traceLinear m (rotationWord ((i,j)::(i,j)::w)
              (casimirIterate s (smoothProduct h (polyFn P)))))
          (∑ i : Fin m, ∑ j ∈ Finset.Ioi i, K i j) :=
        degreeSeriesBound_finset_sum Finset.univ (fun i _ =>
          degreeSeriesBound_finset_sum (Finset.Ioi i) (fun j _ => hterm' i j))
      simpa only [casimirIterate,positiveCasimirLinear,LinearMap.sub_apply,
        LinearMap.id_apply,LinearMap.sum_apply,LinearMap.comp_apply,
        map_sub,map_sum,rotationWord] using h₀'.sub hsum

/-- A series bound includes the original pointwise estimate, by testing
on a sequence supported at a single harmonic degree. In particular,
the series theorem forces the operation to vanish at the zero polynomial. -/
theorem DegreeSeriesBound.pointwise {m k : ℕ}
    {F : CliffordPolynomial m → CliffordSphereL2 m} {C : ℝ}
    (h : DegreeSeriesBound k F C) (d : ℕ) (P : CliffordPolynomial m)
    (hp : P ∈ homogeneousHarmonicSubmodule m d) :
    ‖F P‖ ≤ C * (1+(d : ℝ))^k * ‖sphereRestrictL2 m P‖ := by
  obtain ⟨Q₀,hQ₀,_⟩ := h (fun _ => 0) (fun _ => 0) 0
    (fun j => (homogeneousHarmonicSubmodule m j).zero_mem) le_rfl
    (by simp)
    (by intro j; simp)
  have hzero : F 0 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => F 0) atTop (𝓝 (F 0)))
    hQ₀.summable.tendsto_atTop_zero
  let B : ℝ := (1+(d : ℝ))^k * ‖sphereRestrictL2 m P‖
  let p : ℕ → CliffordPolynomial m := fun j => if j = d then P else 0
  let b : ℕ → ℝ := fun j => if j = d then B else 0
  have hp' (j : ℕ) : p j ∈ homogeneousHarmonicSubmodule m j := by
    by_cases hj : j = d
    · subst j
      simpa only [p,ite_eq_left rfl] using hp
    · simpa only [p,ite_eq_right hj] using (homogeneousHarmonicSubmodule m j).zero_mem
  have hb : HasSum (fun j => b j ^ 2) (B ^ 2) := by
    have hs : HasSum (fun j => b j ^ 2) (b d ^ 2) :=
      hasSum_single d (fun j hj => by simp [b,hj])
    simpa only [b,ite_eq_left rfl] using hs
  have hmajor (j : ℕ) :
      (1+(j : ℝ))^k * ‖sphereRestrictL2 m (p j)‖ ≤ b j := by
    by_cases hj : j = d
    · subst j
      simp only [p,b,ite_eq_left rfl,B,le_refl]
    · simp [p,b,hj]
  obtain ⟨Q,hQ,hQb⟩ := h p b B hp' (by dsimp [B]; positivity) hb hmajor
  have hs : HasSum (fun j => F (p j)) (F (p d)) :=
    hasSum_single d (fun j hj => by simp [p,hj,hzero])
  have he : Q = F P := by simpa only [p,ite_eq_left rfl] using hQ.unique hs
  rw [he] at hQb
  simpa only [B,mul_assoc] using hQb

end CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierDegree

namespace CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierCasimir

open ExistingSmoothMultiplierDegree ExistingSphereGradientIBP ExistingHarmonicRotationBounds

theorem norm_rotationWord_product_le (hm : 3 ≤ m) (w : List (Fin m × Fin m))
    (h : SmoothFn m ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (P : CliffordPolynomial m),
      P ∈ homogeneousHarmonicSubmodule m d →
        ‖traceLinear m (rotationWord w (smoothProduct h (polyFn P)))‖ ≤
          K * (1+(d : ℝ))^w.length * ‖sphereRestrictL2 m P‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_degreeSeriesBound_rotationWord_product hm w h
  exact ⟨C,hC,fun d P hP => hbound.pointwise d P hP⟩

/-- All powers of the positive Casimir, with any additional rotation
word, have polynomially bounded L² norms on hP, uniformly in degree.
The induction keeps the entire rotation word so no commutation
of variable coefficients with the Casimir is assumed. -/
theorem norm_rotationWord_casimirIterate_product_le (hm : 3 ≤ m) (s : ℕ)
    (w : List (Fin m × Fin m)) (h : SmoothFn m ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (P : CliffordPolynomial m),
      P ∈ homogeneousHarmonicSubmodule m d →
        ‖traceLinear m (rotationWord w (casimirIterate s (smoothProduct h (polyFn P))))‖ ≤
          K * (1+(d : ℝ))^(2*s+w.length) * ‖sphereRestrictL2 m P‖ := by
  obtain ⟨C,hC,hbound⟩ := exists_degreeSeriesBound_rotationWord_casimir hm s w h
  exact ⟨C,hC,fun d P hP => hbound.pointwise d P hP⟩

theorem norm_casimirIterate_product_le (hm : 3 ≤ m) (s : ℕ) (h : SmoothFn m ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (d : ℕ) (P : CliffordPolynomial m),
      P ∈ homogeneousHarmonicSubmodule m d →
        ‖traceLinear m (casimirIterate s (smoothProduct h (polyFn P)))‖ ≤
          K * (1+(d : ℝ))^(2*s) * ‖sphereRestrictL2 m P‖ := by
  simpa only [rotationWord,LinearMap.id_apply,List.length_nil,add_zero] using
    norm_rotationWord_casimirIterate_product_le hm s [] h

end CliffordAnalysis.SzegoDiagonals.ExistingSmoothMultiplierCasimir
