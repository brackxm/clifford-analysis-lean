/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.PoissonBoundedMeans
public import CliffordAnalysis.Hardy.ConjugatePoissonBall
public import CliffordAnalysis.Harmonic.SubharmonicPoisson
public import CliffordAnalysis.FunctionTheory.CK.CKSubconstant
public import ClassicalAnalysis.PotentialTheory.SteinWeiss
public import ClassicalAnalysis.Lp.WeakL1Limit

/-!
# Monogenic functions with bounded `L¹` means

[BVA89, Theorem 3.4] for `p = 1`, `m = n + 1 ≥ 2`: a left monogenic `f` in the unit ball has
`sup_{r<1} ∫ |f(rξ)| dσ(ξ) < ∞` iff `f = ω⁻¹ P[F]` for some `F ∈ L_1⁺`
(`bounded_means_iff_poisson_one`); with `bounded_means_iff_poisson`, the theorem holds for
`1 ≤ p < ∞`.

## The argument

The paper's proof takes a weak limit of the slices `f(r ·)` in the unit ball of `L₁`, which is not
weakly compact; a weak limit is a measure. Here the limit is kept absolutely continuous by the
subharmonicity of `|f|^q`, `q = n/(n + 1) < 1`, as in Stein and Weiss.

* **Stein–Weiss** (`le_poisson_rpow`): with `|a|₀² = 2ᵐ ∑ a_A²`, left multiplication by `eᵢ` is
  an isometry with `(eᵢa, eⱼa)₀ = 0` for `i ≠ j` (`cliffordLeftMul`), so `∑ eᵢ∂ᵢf = 0` gives
  `m ∑ (f, ∂ᵢf)₀² ≤ (m − 1)|f|₀² ∑ |∂ᵢf|₀²` (`ClassicalAnalysis.card_mul_sum_inner_sq_le`), and
  `(|f|₀² + ε)^{q/2}` is subharmonic in the ball (`ClassicalAnalysis.laplacian_rpow_normSq_add_nonneg`);
  so it lies below its Poisson integrals on the spheres of radius `ρ < 1`
  (`le_poissonIntegral_of_laplacian_nonneg`), and so does `|f|₀^q`, `ε → 0`.
* **A harmonic majorant**: the slices `|f(r ·)|₀^q` are bounded in `L^{1/q}`, so have a weak limit
  `h` (`ClassicalAnalysis.exists_ultrafilter_tendsto_integral_mul`), and `|f(x)|₀^q ≤ ω⁻¹ P[|h|](x)`;
  by Jensen's inequality `|f(x)|₀ ≤ ω⁻¹ P[k](x)`, `k = |h|^{1/q} ∈ L¹`.
* **The weak limit in `L¹`**: the coordinates of `f(r ·)` are dominated by `K_r = ω⁻¹ P[k](r ·)`,
  and `∫ ψ K_r = ∫ k ω⁻¹ P[ψ](r ·) → ∫ ψ k` for continuous `ψ` (`P(rξ, η) = P(rη, ξ)` and the
  uniform boundary values of `P[ψ]`), so the slices have a weak limit `F ∈ L¹`
  (`ClassicalAnalysis.exists_ultrafilter_tendsto_integral_mul_of_abs_le`), and
  `isBallHardyPlus_and_eq_of_tendsto` concludes as for `p > 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric InnerProductSpace Laplacian
open scoped ENNReal NNReal BoundedContinuousFunction

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanSpaceEquiv

variable {n : ℕ}

/-! ## The norm `|a|₀` and left multiplication by the generators -/

section Norms

variable {m : ℕ}

/-- A coordinate is at most `|a|₀`. -/
theorem abs_coord_le_norm_ofCl (a : EuclideanCliffordAlgebra m) (s : Finset (Fin m)) :
    |𝔈 m a s| ≤ ‖CliffordSelf.ofCl a‖ := by
  have hsq : (𝔈 m a s) ^ 2 ≤ ‖CliffordSelf.ofCl a‖ ^ 2 := by
    rw [sq_norm_ofCl]
    have h1 : (𝔈 m a s) ^ 2 ≤ ∑ t, (𝔈 m a t) ^ 2 :=
      Finset.single_le_sum (f := fun t => (𝔈 m a t) ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ s)
    have h2 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    nlinarith [Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => sq_nonneg (𝔈 m a t)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 (by rwa [sq_abs])

/-- `|a|₀ ≤ 2ᵐ max_A |a_A|`. -/
theorem norm_ofCl_le (a : EuclideanCliffordAlgebra m) :
    ‖CliffordSelf.ofCl a‖ ≤ 2 ^ m * ‖𝔈 m a‖ := by
  have h1 : ∑ s, (𝔈 m a s) ^ 2 ≤ 2 ^ m * ‖𝔈 m a‖ ^ 2 := by
    calc ∑ s, (𝔈 m a s) ^ 2 ≤ ∑ _s : Finset (Fin m), ‖𝔈 m a‖ ^ 2 := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (by
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (𝔈 m a) s) 2
      _ = 2 ^ m * ‖𝔈 m a‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast; ring
  have h2 : ‖CliffordSelf.ofCl a‖ ^ 2 ≤ (2 ^ m * ‖𝔈 m a‖) ^ 2 := by
    rw [sq_norm_ofCl, mul_pow, ← pow_mul, show m * 2 = m + m by ring, pow_add, mul_assoc]
    gcongr
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- **Left multiplication by a generator**, an isometry of `(·, ·)₀`. -/
def cliffordLeftMul (i : Fin m) : CliffordSelf m →ₗᵢ[ℝ] CliffordSelf m where
  toFun w := CliffordSelf.ofCl (ιₘ (standardBasisVector i) * w.toCl)
  map_add' a b := mul_add (ιₘ (standardBasisVector i)) a.toCl b.toCl
  map_smul' c a := mul_smul_comm c (ιₘ (standardBasisVector i)) a.toCl
  norm_map' w := by
    have h : inner ℝ (CliffordSelf.ofCl (ιₘ (standardBasisVector i) * w.toCl))
        (CliffordSelf.ofCl (ιₘ (standardBasisVector i) * w.toCl)) = inner ℝ w w := by
      change cliffordInnerZero m (ιₘ (standardBasisVector i) * w.toCl)
        (ιₘ (standardBasisVector i) * w.toCl) = _
      rw [cliffordInnerZero_mul_left, cliffordConj_ι, neg_mul, ← mul_assoc, CliffordAlgebra.ι_sq_scalar,
        euclideanQuadraticForm_standardBasisVector, map_neg, map_one, neg_mul, one_mul, neg_neg]
      rfl
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem cliffordLeftMul_apply (i : Fin m) (a : EuclideanCliffordAlgebra m) :
    cliffordLeftMul i (CliffordSelf.ofCl a) = CliffordSelf.ofCl (ιₘ (standardBasisVector i) * a) :=
  rfl

/-- `(eᵢa, eⱼa)₀ = 0` for `i ≠ j`: `(a, B a)₀ = −(a, B a)₀` for the bivector `B = eᵢeⱼ`. -/
theorem inner_cliffordLeftMul_eq_zero {i j : Fin m} (hij : i ≠ j) (w : CliffordSelf m) :
    inner ℝ (cliffordLeftMul i w) (cliffordLeftMul j w) = 0 := by
  set B := ιₘ (standardBasisVector i) * ιₘ (standardBasisVector j)
  have hB : cliffordConj B = -B := by
    rw [cliffordConj_mul, cliffordConj_ι, cliffordConj_ι, neg_mul_neg,
      ι_standardBasisVector_mul_comm hij.symm]
  have h1 : inner ℝ (cliffordLeftMul i w) (cliffordLeftMul j w) =
      -cliffordInnerZero m w.toCl (B * w.toCl) := by
    change cliffordInnerZero m (ιₘ (standardBasisVector i) * w.toCl)
      (ιₘ (standardBasisVector j) * w.toCl) = _
    rw [cliffordInnerZero_mul_left, cliffordConj_ι, neg_mul, ← mul_assoc]
    simp only [cliffordInnerZero, map_neg, mul_neg]
    rfl
  have h2 : cliffordInnerZero m w.toCl (B * w.toCl) = 0 := by
    have e : cliffordInnerZero m w.toCl (B * w.toCl) = -cliffordInnerZero m w.toCl (B * w.toCl) := by
      conv_lhs => rw [cliffordInnerZero_comm, cliffordInnerZero_mul_left, hB, neg_mul]
      simp only [cliffordInnerZero, map_neg, mul_neg]
    linarith
  rw [h1, h2, neg_zero]

end Norms

/-! ## Stein–Weiss for monogenic functions -/

section SteinWeiss

variable {m : ℕ}

/-- Coordinates as elements of `CliffordSelf`. -/
def coordToCliffordSelf (m : ℕ) : EuclideanCliffordCoordinates m →L[ℝ] CliffordSelf m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => CliffordSelf.ofCl ((𝔈 m).symm c)
      map_add' := fun a b => map_add (𝔈 m).symm a b
      map_smul' := fun c a => map_smul (𝔈 m).symm c a }

theorem coordToCliffordSelf_apply (c : EuclideanCliffordCoordinates m) :
    coordToCliffordSelf m c = CliffordSelf.ofCl ((𝔈 m).symm c) := rfl

theorem ofCl_eq_coordToCliffordSelf (a : EuclideanCliffordAlgebra m) :
    CliffordSelf.ofCl a = coordToCliffordSelf m (𝔈 m a) := by
  rw [coordToCliffordSelf_apply, LinearEquiv.symm_apply_apply]

/-- `f` read in `CliffordSelf`, on `EuclideanSpace ℝ (Fin m)`. -/
def cliffordSelfForm (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (y : EuclideanSpace ℝ (Fin m)) : CliffordSelf m :=
  coordToCliffordSelf m (cliffordCoordinatesL2 f y)

theorem cliffordSelfForm_apply (f : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (y : EuclideanSpace ℝ (Fin m)) : cliffordSelfForm f y = CliffordSelf.ofCl (f (𝔢 m y)) := by
  rw [cliffordSelfForm, ofCl_eq_coordToCliffordSelf]; rfl

theorem preimage_unitBall :
    (𝔢 m) ⁻¹' {x | euclideanNormSq x < 1} = ball (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  ext y
  simp only [mem_preimage, mem_ofPred_eq, mem_ball_zero_iff]
  rw [← euclideanNorm_euclideanSpaceEquiv]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    have : 1 ≤ euclideanNorm (𝔢 m y) ^ 2 := one_le_pow₀ h'
    rw [sq_euclideanNorm] at this
    linarith
  · intro h
    rw [← sq_euclideanNorm]
    nlinarith [euclideanNorm_nonneg (𝔢 m y)]

variable {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

theorem contDiffOn_cliffordCoordinatesL2 (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) :
    ContDiffOn ℝ (⊤ : ℕ∞) (cliffordCoordinatesL2 f) (ball 0 1) := by
  obtain ⟨hsm, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
  rw [← preimage_unitBall]
  exact hsm.comp (𝔢 (n + 1)).contDiff.contDiffOn fun y hy => hy

theorem contDiffAt_cliffordSelfForm (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    : ContDiffAt ℝ 2 (cliffordSelfForm f) y :=
  (coordToCliffordSelf (n + 1)).contDiff.contDiffAt.comp y
    (((contDiffOn_cliffordCoordinatesL2 hf).contDiffAt (isOpen_ball.mem_nhds hy)).of_le
      (by simp))

theorem laplacian_cliffordSelfForm (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    Δ (cliffordSelfForm f) y = 0 := by
  obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
  have hh := (hsm.cliffordContDiffOn 2).harmonicOnNhd isOpen_unitBall hD
  rw [preimage_unitBall] at hh
  have h2 : ContDiffAt ℝ 2 (cliffordCoordinatesL2 f) y :=
    ((contDiffOn_cliffordCoordinatesL2 hf).contDiffAt (isOpen_ball.mem_nhds hy)).of_le
      (by simp)
  have e := h2.laplacian_CLM_comp_left (l := coordToCliffordSelf (n + 1))
  change Δ (coordToCliffordSelf (n + 1) ∘ cliffordCoordinatesL2 f) y = 0
  rw [e, Function.comp_apply, (hh y hy).2.eq_of_nhds, Pi.zero_apply, map_zero]

theorem fderiv_cliffordSelfForm (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (i : Fin (n + 1)) :
    fderiv ℝ (cliffordSelfForm f) y (EuclideanSpace.single i 1) =
      CliffordSelf.ofCl (smoothPartial i f (𝔢 (n + 1) y)) := by
  have hy' : 𝔢 (n + 1) y ∈ {x | euclideanNormSq x < 1} := by
    rw [← mem_preimage, preimage_unitBall]; exact hy
  obtain ⟨hsm, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
  have hd : DifferentiableAt ℝ (cliffordCoordinates f) (𝔢 (n + 1) y) :=
    ((hsm.contDiffAt (isOpen_unitBall.mem_nhds hy')).differentiableAt (by simp))
  have hg : HasFDerivAt (cliffordCoordinatesL2 f)
      ((fderiv ℝ (cliffordCoordinates f) (𝔢 (n + 1) y)).comp
        ((𝔢 (n + 1) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanPoint (n + 1)))) y :=
    hd.hasFDerivAt.comp y (𝔢 (n + 1)).hasFDerivAt
  have h := ((coordToCliffordSelf (n + 1)).hasFDerivAt.comp y hg).fderiv
  change fderiv ℝ (coordToCliffordSelf (n + 1) ∘ cliffordCoordinatesL2 f) y _ = _
  rw [h, smoothPartial_eq_fderiv i hd, ofCl_eq_coordToCliffordSelf, LinearEquiv.apply_symm_apply]
  rfl

/-- **The Stein–Weiss inequality for monogenic functions**:
`m ∑ (f, ∂ᵢf)₀² ≤ (m − 1) |f|₀² ∑ |∂ᵢf|₀²`, `m = n + 1`. -/
theorem steinWeiss_cliffordSelfForm (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ((n : ℝ) + 1) * ∑ i, inner ℝ (cliffordSelfForm f y)
        (fderiv ℝ (cliffordSelfForm f) y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) ^ 2 ≤
      n * ‖cliffordSelfForm f y‖ ^ 2 *
        ∑ i, ‖fderiv ℝ (cliffordSelfForm f) y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)‖ ^ 2 := by
  have hy' : 𝔢 (n + 1) y ∈ {x | euclideanNormSq x < 1} := by
    rw [← mem_preimage, preimage_unitBall]; exact hy
  have hD : smoothDirac f (𝔢 (n + 1) y) = 0 :=
    ((smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf).2 hy'
  have ha : ∑ i, cliffordLeftMul i
      (fderiv ℝ (cliffordSelfForm f) y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) = 0 := by
    simp only [EuclideanSpace.basisFun_apply, fderiv_cliffordSelfForm hf hy, cliffordLeftMul_apply]
    have : CliffordSelf.ofCl (smoothDirac f (𝔢 (n + 1) y)) = 0 := by rw [hD]; rfl
    rw [← this, smoothDirac]
    simp only [smul_eq_mul]
    rfl
  have h := card_mul_sum_inner_sq_le (fun i => cliffordLeftMul i)
    (fun i j w hij => inner_cliffordLeftMul_eq_zero hij w) _ ha (cliffordSelfForm f y)
  simpa [Fintype.card_fin] using h

/-- The exponent `q = n/(n + 1)`. -/
abbrev steinWeissExp (n : ℕ) : ℝ := n / (n + 1)

/-- **`(|f|₀² + ε)^{q/2}` is subharmonic** in the ball, `q = n/(n + 1)`, `n ≥ 1`. -/
theorem laplacian_cliffordSelfForm_rpow_nonneg (hn : 1 ≤ n)
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {ε : ℝ} (hε : 0 < ε)
    {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    0 ≤ Δ (fun z => (‖cliffordSelfForm f z‖ ^ 2 + ε) ^ (steinWeissExp n / 2)) y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine laplacian_rpow_normSq_add_nonneg (contDiffAt_cliffordSelfForm hf hy) (laplacian_cliffordSelfForm hf hy)
    (by positivity) hε (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) ?_
  have h := steinWeiss_cliffordSelfForm hf hy
  set X := ∑ i, inner ℝ (cliffordSelfForm f y)
    (fderiv ℝ (cliffordSelfForm f) y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)) ^ 2
  set Y := ‖cliffordSelfForm f y‖ ^ 2 *
    ∑ i, ‖fderiv ℝ (cliffordSelfForm f) y (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)‖ ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [mul_assoc] at h
  have e : 2 - steinWeissExp n = (n + 2) / (n + 1) := by
    simp only [steinWeissExp]; field_simp; ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

end SteinWeiss

/-! ## `|f|₀^q` lies below its Poisson integrals -/

section SubPoisson

variable {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

/-- The Poisson integral of `Harmonic/PoissonHarmonic.lean` in the ball's coordinates. -/
theorem poissonIntegral_symm_eq (g : unitSphere (n + 1) → ℝ) {x : EuclideanPoint (n + 1)}
    (hx : euclideanNormSq x < 1) :
    poissonIntegral (n + 1) g ((𝔢 (n + 1)).symm x) =
      ((sphereMeasure (n + 1)).real univ)⁻¹ * ∫ u, poissonBCF hx u * g u ∂sphereMeasure (n + 1) := by
  rw [poissonIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [poissonBCF_apply]
  have := poisson_eq_poissonKernelFun (m := n + 1) (𝔢 (n + 1) u) x
  rw [ContinuousLinearEquiv.symm_apply_apply] at this
  rw [this]
  push_cast
  ring

theorem continuous_norm_ofCl_slice (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous fun u : unitSphere (n + 1) => ‖CliffordSelf.ofCl (f (r • 𝔢 (n + 1) u))‖ := by
  simp only [ofCl_eq_coordToCliffordSelf]
  exact ((coordToCliffordSelf (n + 1)).continuous.comp (continuous_slice hf hr0 hr1)).norm

/-- **`|f|₀^q` lies below its Poisson integrals**: `|f(ρx)|₀^q ≤ ω⁻¹ ∫ P(x, u) |f(ρu)|₀^q dσ(u)`
for `0 < ρ < 1`, `|x| < 1`, `q = n/(n + 1)`. -/
theorem rpow_norm_le_poisson (hn : 1 ≤ n) (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1})
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    ‖CliffordSelf.ofCl (f (ρ • x))‖ ^ steinWeissExp n ≤
      ((sphereMeasure (n + 1)).real univ)⁻¹ * ∫ u, poissonBCF hx u *
        ‖CliffordSelf.ofCl (f (ρ • 𝔢 (n + 1) u))‖ ^ steinWeissExp n ∂sphereMeasure (n + 1) := by
  set q := steinWeissExp n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by simp only [q, steinWeissExp]; exact div_pos (by linarith) (by linarith)
  have hq1 : q ≤ 1 := by
    simp only [q, steinWeissExp]; rw [div_le_one (by positivity)]; linarith
  set σ := sphereMeasure (n + 1)
  set ω := σ.real univ
  have hω0 : 0 < ω := sphereMeasure_real_univ_pos (by omega)
  set N : unitSphere (n + 1) → ℝ := fun u => ‖CliffordSelf.ofCl (f (ρ • 𝔢 (n + 1) u))‖
  have hNc : Continuous N := continuous_norm_ofCl_slice hf hρ0.le hρ1
  have hP0 := poisson_nonneg hx
  -- the regularized inequality
  have hreg : ∀ ε > 0, (‖CliffordSelf.ofCl (f (ρ • x))‖ ^ 2 + ε) ^ (q / 2) ≤
      ω⁻¹ * ∫ u, poissonBCF hx u * (N u ^ 2 + ε) ^ (q / 2) ∂σ := by
    intro ε hε
    set v : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z => (‖cliffordSelfForm f z‖ ^ 2 + ε) ^ (q / 2)
    have hball : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) ρ ⊆ ball 0 1 :=
      closedBall_subset_ball hρ1
    have hv2 : ∀ z ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ContDiffAt ℝ 2 v z := fun z hz =>
      contDiffAt_rpow_normSq_add (contDiffAt_cliffordSelfForm hf hz) hε _
    have hy : (𝔢 (n + 1)).symm x ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
      rw [mem_ball_zero_iff, norm_euclideanSpaceEquiv_symm]
      exact euclideanNormSq_lt_one_iff.1 hx
    have h := le_poissonIntegral_of_laplacian_nonneg (by omega) (u := v) hρ0
      (fun z hz => (hv2 z (hball hz)).continuousAt.continuousWithinAt)
      (fun z hz => hv2 z (ball_subset_ball hρ1.le hz))
      (fun z hz => laplacian_cliffordSelfForm_rpow_nonneg hn hf hε (ball_subset_ball hρ1.le hz)) hy
    rw [poissonIntegral_symm_eq _ hx] at h
    simp only [v, cliffordSelfForm_apply, map_smul, ContinuousLinearEquiv.apply_symm_apply] at h
    exact h
  -- `ε → 0`
  have hpow : ∀ a : ℝ, 0 ≤ a → (a ^ 2) ^ (q / 2) = a ^ q := fun a ha => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; congr 1; push_cast; ring
  have hint : ∀ c : unitSphere (n + 1) → ℝ, Continuous c →
      Integrable (fun u => poissonBCF hx u * c u) σ := fun c hc =>
    ((poissonBCF hx).continuous.mul hc).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨η₀⟩ : Nonempty (unitSphere (n + 1)) := by
    obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (E := EuclideanSpace ℝ (Fin (n + 1))) (x := 0)
      (r := 1)).2 zero_le_one
    exact ⟨⟨u, hu⟩⟩
  have hPi : ∫ u, poissonBCF hx u ∂σ = ω := integral_poisson_eq (by omega) η₀ hx
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ ^ (2 / q)
  have hε : 0 < ε := Real.rpow_pos_of_pos hδ _
  have hεq : ε ^ (q / 2) = δ := by
    rw [← Real.rpow_mul hδ.le, show 2 / q * (q / 2) = 1 by field_simp, Real.rpow_one]
  calc ‖CliffordSelf.ofCl (f (ρ • x))‖ ^ q
      = (‖CliffordSelf.ofCl (f (ρ • x))‖ ^ 2) ^ (q / 2) := (hpow _ (norm_nonneg _)).symm
    _ ≤ (‖CliffordSelf.ofCl (f (ρ • x))‖ ^ 2 + ε) ^ (q / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) (by linarith) (by positivity)
    _ ≤ ω⁻¹ * ∫ u, poissonBCF hx u * (N u ^ 2 + ε) ^ (q / 2) ∂σ := hreg ε hε
    _ ≤ ω⁻¹ * ∫ u, poissonBCF hx u * (N u ^ q + δ) ∂σ := by
        gcongr
        · exact hint _ ((hNc.pow 2).add continuous_const |>.rpow_const fun _ =>
            Or.inr (by positivity))
        · exact hint _ ((hNc.rpow_const fun _ => Or.inr hq0.le).add continuous_const)
        · intro u
          refine mul_le_mul_of_nonneg_left ?_ (hP0 u)
          rw [← hεq, ← hpow _ (norm_nonneg _)]
          exact Real.rpow_add_le_add_rpow (sq_nonneg _) hε.le (by positivity) (by linarith)
    _ = ω⁻¹ * ∫ u, poissonBCF hx u * N u ^ q ∂σ + δ := by
        simp only [mul_add]
        rw [integral_add (hint _ (hNc.rpow_const fun _ => Or.inr hq0.le))
          ((poissonBCF hx).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _) |>.mul_const δ), integral_mul_const, hPi,
          mul_add, ← mul_assoc, inv_mul_cancel₀ hω0.ne', one_mul]

end SubPoisson

/-! ## A Poisson majorant of `|f|₀` with an integrable density -/

section Majorant

variable {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

theorem integrable_poissonBCF_mul {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1)
    {c : unitSphere (n + 1) → ℝ} (hc : Integrable c (sphereMeasure (n + 1))) :
    Integrable (fun u => poissonBCF hx u * c u) (sphereMeasure (n + 1)) :=
  hc.bdd_mul (c := ‖poissonBCF hx‖) (poissonBCF hx).continuous.aestronglyMeasurable
    (Eventually.of_forall fun u => (poissonBCF hx).norm_coe_le_norm u)

/-- `ω⁻¹ ∫ P(x, ·) c` in `lintegral` form, `c ≥ 0` integrable. -/
theorem ofReal_inv_mul_integral_poisson {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1)
    {c : unitSphere (n + 1) → ℝ} (hc : Integrable c (sphereMeasure (n + 1))) (hc0 : ∀ u, 0 ≤ c u) :
    ENNReal.ofReal (((sphereMeasure (n + 1)).real univ)⁻¹ *
        ∫ u, poissonBCF hx u * c u ∂sphereMeasure (n + 1)) =
      (ENNReal.ofReal ((sphereMeasure (n + 1)).real univ))⁻¹ *
        ∫⁻ v, ENNReal.ofReal ((1 - euclideanNormSq x) / euclideanNorm (x - 𝔢 (n + 1) v) ^ (n + 1)) *
          ENNReal.ofReal (c v) ∂sphereMeasure (n + 1) := by
  have hω0 : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (by omega)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hω0,
    ofReal_integral_eq_lintegral_ofReal (integrable_poissonBCF_mul hx hc)
      (Eventually.of_forall fun u => mul_nonneg (poisson_nonneg hx u) (hc0 u))]
  congr 1
  refine lintegral_congr fun v => ?_
  rw [ENNReal.ofReal_mul (p := poissonBCF hx v) (poisson_nonneg hx v)]
  rfl

/-- **A Poisson majorant**: if `∫ |f(rξ)| dσ(ξ) ≤ M` for `r < 1`, there is an integrable `k ≥ 0`
with `|f(x)|₀ ≤ ω⁻¹ ∫ P(x, u) k(u) dσ(u)` in the ball: a weak limit `h` in `L^{1/q}` of the slices
`|f(r ·)|₀^q` majorizes `|f|₀^q` (`rpow_norm_le_poisson`), and `k = |h|^{1/q}` by Jensen's
inequality (`lintegral_poisson_rpow_le`). -/
theorem exists_poisson_majorant (hn : 1 ≤ n)
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {M : ℝ}
    (hM : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ∂sphereMeasure (n + 1) ≤ M) :
    ∃ k : unitSphere (n + 1) → ℝ, Measurable k ∧ Integrable k (sphereMeasure (n + 1)) ∧
      (∀ u, 0 ≤ k u) ∧ ∀ x (hx : euclideanNormSq x < 1), ‖CliffordSelf.ofCl (f x)‖ ≤
        ((sphereMeasure (n + 1)).real univ)⁻¹ * ∫ u, poissonBCF hx u * k u ∂sphereMeasure (n + 1) := by
  classical
  set q := steinWeissExp n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq0 : 0 < q := by simp only [q, steinWeissExp]; exact div_pos (by linarith) (by linarith)
  set s : ℝ := (n + 1) / n
  have hs : 1 < s := by simp only [s]; rw [one_lt_div (by linarith)]; linarith
  have hs0 : 0 < s := by linarith
  have hqs : q * s = 1 := by simp only [q, s, steinWeissExp]; field_simp
  have hpq := Real.HolderConjugate.conjExponent hs
  set σ := sphereMeasure (n + 1)
  set ω := σ.real univ
  have hω0 : 0 < ω := sphereMeasure_real_univ_pos (by omega)
  set B : ℝ := 2 ^ (n + 1) * max M 0
  -- the slices `|f(r ·)|₀^q`
  set g : ℝ → Unit → unitSphere (n + 1) → ℝ := fun r _ u =>
    if r ∈ Ioo (0 : ℝ) 1 then ‖CliffordSelf.ofCl (f (r • 𝔢 (n + 1) u))‖ ^ q else 0
  have hgm : ∀ r k, Measurable (g r k) := fun r k => by
    simp only [g]; split_ifs with hr
    · exact ((continuous_norm_ofCl_slice hf hr.1.le hr.2).rpow_const fun _ =>
        Or.inr hq0.le).measurable
    · exact measurable_const
  have hgb : ∀ r k, eLpNorm (g r k) (ENNReal.ofReal s) σ ≤ ENNReal.ofReal B ^ (1 / s) := by
    intro r k
    simp only [g]; split_ifs with hr
    · have hc := continuous_norm_ofCl_slice hf hr.1.le hr.2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hs0) ENNReal.ofReal_ne_top
        (hc.rpow_const fun _ => Or.inr hq0.le).aestronglyMeasurable, ENNReal.toReal_ofReal hs0.le]
      gcongr
      have hci : Integrable (fun u : unitSphere (n + 1) => ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖) σ :=
        (continuous_slice hf hr.1.le hr.2).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫⁻ u, ‖‖CliffordSelf.ofCl (f (r • 𝔢 (n + 1) u))‖ ^ q‖ₑ ^ s ∂σ
          ≤ ∫⁻ u, ENNReal.ofReal (2 ^ (n + 1) * ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖) ∂σ := by
            refine lintegral_mono fun u => ?_
            rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_nonneg (by positivity)
              hs0.le, ← Real.rpow_mul (norm_nonneg _), hqs, Real.rpow_one]
            exact ENNReal.ofReal_le_ofReal (norm_ofCl_le _)
        _ = ENNReal.ofReal (2 ^ (n + 1) * ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ∂σ) := by
            rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hci.const_mul _)
              (Eventually.of_forall fun _ => by positivity)]
        _ ≤ ENNReal.ofReal B := by
            refine ENNReal.ofReal_le_ofReal ?_
            simp only [B]
            gcongr
            exact (hM r ⟨hr.1.le, hr.2⟩).trans (le_max_left _ _)
    · simp
  obtain ⟨U, hUl, h, hhm, hlim⟩ := ClassicalAnalysis.exists_ultrafilter_tendsto_integral_mul hpq
    (𝓝[<] (1 : ℝ)) g hgm (ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hgb
  set h₀ := h ()
  have hh₀i : Integrable h₀ σ := (hhm ()).2.integrable (by simpa using ENNReal.ofReal_le_ofReal hs.le)
  set k : unitSphere (n + 1) → ℝ := fun u => |h₀ u| ^ s
  have hki : Integrable k σ := by
    have := (hhm ()).2.integrable_norm_rpow'
    rw [ENNReal.toReal_ofReal hs0.le] at this
    simpa [k, Real.norm_eq_abs] using this
  have hev : ∀ᶠ r in (U : Filter ℝ), r ∈ Ioo (0 : ℝ) 1 :=
    hUl (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1))
  refine ⟨k, (continuous_abs.measurable.comp (hhm ()).1).pow_const s, hki, fun u => by positivity, fun x hx => ?_⟩
  -- the majorant of `|f|₀^q`
  have hmaj : ‖CliffordSelf.ofCl (f x)‖ ^ q ≤ ω⁻¹ * ∫ u, poissonBCF hx u * |h₀ u| ∂σ := by
    have h1 : Tendsto (fun r : ℝ => ‖CliffordSelf.ofCl (f (r • x))‖ ^ q) (U : Filter ℝ)
        (𝓝 (‖CliffordSelf.ofCl (f x)‖ ^ q)) := by
      obtain ⟨hsm, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen isOpen_unitBall).1 hf
      have hca : ContinuousAt (fun y => ‖CliffordSelf.ofCl (f y)‖ ^ q) x := by
        simp only [ofCl_eq_coordToCliffordSelf]
        exact (((coordToCliffordSelf (n + 1)).continuous.continuousAt.comp
          (hsm.continuousOn.continuousAt (isOpen_unitBall.mem_nhds hx))).norm.rpow_const
            (Or.inr hq0.le))
      have hr : Tendsto (fun r : ℝ => r • x) (U : Filter ℝ) (𝓝 x) := by
        have : Tendsto (fun r : ℝ => r • x) (𝓝 1) (𝓝 ((1 : ℝ) • x)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at this
        exact this.mono_left (hUl.trans nhdsWithin_le_nhds)
      exact hca.tendsto.comp hr
    have h2 : Tendsto (fun r => ω⁻¹ * ∫ u, poissonBCF hx u * g r () u ∂σ) (U : Filter ℝ)
        (𝓝 (ω⁻¹ * ∫ u, poissonBCF hx u * h₀ u ∂σ)) := (hlim () (poissonBCF hx)).const_mul _
    have h3 : ∀ᶠ r in (U : Filter ℝ), ‖CliffordSelf.ofCl (f (r • x))‖ ^ q ≤
        ω⁻¹ * ∫ u, poissonBCF hx u * g r () u ∂σ := by
      filter_upwards [hev] with r hr
      have e : ∀ u, g r () u = ‖CliffordSelf.ofCl (f (r • 𝔢 (n + 1) u))‖ ^ q := fun u => by
        simp only [g]; rw [ite_eq_left_of_eq_true _ _ (eq_true hr)]
      simp only [e]
      exact rpow_norm_le_poisson hn hf hr.1 hr.2 hx
    refine (le_of_tendsto_of_tendsto h1 h2 h3).trans ?_
    gcongr
    · exact integrable_poissonBCF_mul hx hh₀i
    · exact integrable_poissonBCF_mul hx hh₀i.abs
    · exact fun u => mul_le_mul_of_nonneg_left (le_abs_self _) (poisson_nonneg hx u)
  -- Jensen
  set A := ω⁻¹ * ∫ u, poissonBCF hx u * |h₀ u| ∂σ with hA
  have hA0 : 0 ≤ A := (Real.rpow_nonneg (norm_nonneg _) _).trans hmaj
  have hJ := lintegral_poisson_rpow_le hn hs.le
    (a := fun v => ENNReal.ofReal |h₀ v|) hh₀i.abs.aemeasurable.ennreal_ofReal hx
  have hk' : ∀ v, ENNReal.ofReal |h₀ v| ^ s = ENNReal.ofReal (k v) := fun v =>
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs0.le
  have hJ' : ENNReal.ofReal (A ^ s) ≤ ENNReal.ofReal (ω⁻¹ * ∫ u, poissonBCF hx u * k u ∂σ) := by
    calc ENNReal.ofReal (A ^ s) = ENNReal.ofReal A ^ s :=
          (ENNReal.ofReal_rpow_of_nonneg hA0 hs0.le).symm
      _ = _ := by rw [hA, ofReal_inv_mul_integral_poisson hx hh₀i.abs (fun _ => abs_nonneg _)]
      _ ≤ _ := hJ
      _ = _ := by simp only [hk']
      _ = _ := (ofReal_inv_mul_integral_poisson hx hki (fun _ => by positivity)).symm
  have hJ'' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun u =>
      mul_nonneg (poisson_nonneg hx u) (by positivity)))).1 hJ'
  calc ‖CliffordSelf.ofCl (f x)‖ = (‖CliffordSelf.ofCl (f x)‖ ^ q) ^ s := by
        rw [← Real.rpow_mul (norm_nonneg _), hqs, Real.rpow_one]
    _ ≤ A ^ s := Real.rpow_le_rpow (by positivity) hmaj hs0.le
    _ ≤ _ := hJ''

end Majorant

/-! ## The weak limit in `L¹` -/

section WeakLimit

variable {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

/-- The Poisson kernel on the slices, `P(rξ, η)`. -/
abbrev slicePoissonKernel (r : ℝ) (u v : unitSphere (n + 1)) : ℝ :=
  (1 - euclideanNormSq (r • 𝔢 (n + 1) u)) / euclideanNorm (r • 𝔢 (n + 1) u - 𝔢 (n + 1) v) ^ (n + 1)

/-- The Poisson integral `ω⁻¹ P[k](rξ)` of `k` on the sphere of radius `r`, `0 < r < 1`, and `0`
for other `r`. -/
def slicePoisson (k : unitSphere (n + 1) → ℝ) (r : ℝ) (u : unitSphere (n + 1)) : ℝ :=
  if r ∈ Ioo (0 : ℝ) 1 then
    ((sphereMeasure (n + 1)).real univ)⁻¹ * ∫ v, slicePoissonKernel r u v * k v ∂sphereMeasure (n + 1)
  else 0

theorem euclideanNormSq_smul_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (u : unitSphere (n + 1)) :
    euclideanNormSq (r • 𝔢 (n + 1) u) < 1 := by
  rw [euclideanNormSq_lt_one_iff, euclideanNorm_smul_euclideanSpaceEquiv hr0]; exact hr1

theorem exists_abs_slicePoissonKernel_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C, ∀ u v : unitSphere (n + 1), |slicePoissonKernel r u v| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_poisson_slice (n := n) hr0 hr1).continuousOn
  exact ⟨C, fun u v => by have := hC (u, v) (mem_univ _); rwa [Real.norm_eq_abs] at this⟩

theorem continuous_slicePoisson {k : unitSphere (n + 1) → ℝ}
    (hk : Integrable k (sphereMeasure (n + 1))) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    Continuous (slicePoisson k r) := by
  have e : slicePoisson k r = fun u => ((sphereMeasure (n + 1)).real univ)⁻¹ *
      ∫ v, slicePoissonKernel r u v * k v ∂sphereMeasure (n + 1) := by
    funext u; rw [slicePoisson, ite_eq_left_of_eq_true _ _ (eq_true hr)]
  rw [e]
  obtain ⟨C, hC⟩ := exists_abs_slicePoissonKernel_le (n := n) hr.1.le hr.2
  have hcont := continuous_poisson_slice (n := n) hr.1.le hr.2
  refine continuous_const.mul (continuous_of_dominated (bound := fun v => C * |k v|) ?_ ?_
    (hk.abs.const_mul C) ?_)
  · exact fun u => (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.mul hk.1
  · exact fun u => Eventually.of_forall fun v => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hC u v) (abs_nonneg _)
  · exact Eventually.of_forall fun v =>
      (hcont.comp (continuous_id.prodMk continuous_const)).mul continuous_const

theorem integrable_slicePoisson {k : unitSphere (n + 1) → ℝ}
    (hk : Integrable k (sphereMeasure (n + 1))) (r : ℝ) :
    Integrable (slicePoisson k r) (sphereMeasure (n + 1)) := by
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · exact (continuous_slicePoisson hk hr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · have : slicePoisson k r = 0 := funext fun u => by
      rw [slicePoisson, ite_eq_right_of_eq_false _ _ (eq_false hr), Pi.zero_apply]
    rw [this]; exact integrable_zero _ _ _

/-- The coordinates of the slices are dominated by the slices of the Poisson majorant. -/
theorem abs_ballSliceCoord_le_slicePoisson {k : unitSphere (n + 1) → ℝ}
    (hk : ∀ x (hx : euclideanNormSq x < 1), ‖CliffordSelf.ofCl (f x)‖ ≤
      ((sphereMeasure (n + 1)).real univ)⁻¹ * ∫ u, poissonBCF hx u * k u ∂sphereMeasure (n + 1))
    (r : ℝ) (A : Finset (Fin (n + 1))) (u : unitSphere (n + 1)) :
    |ballSliceCoord f r A u| ≤ slicePoisson k r u := by
  by_cases hr : r ∈ Ioo (0 : ℝ) 1
  · rw [ballSliceCoord_of_mem hr, slicePoisson, ite_eq_left_of_eq_true _ _ (eq_true hr)]
    exact (abs_coord_le_norm_ofCl _ _).trans (hk _ (euclideanNormSq_smul_lt_one hr.1.le hr.2 u))
  · rw [ballSliceCoord, slicePoisson, ite_eq_right_of_eq_false _ _ (eq_false hr),
      ite_eq_right_of_eq_false _ _ (eq_false hr), abs_zero]

/-- **`∫ ψ ω⁻¹ P[k](r ·) → ∫ ψ k`**, `r → 1⁻`, for `ψ` bounded continuous and `k` integrable: by
Fubini and `P(rξ, η) = P(rη, ξ)` the integral is `∫ ω⁻¹ P[ψ](r ·) k`, and `ω⁻¹ P[ψ](r ·) → ψ`
uniformly (`tendstoUniformly_poissonIntegral`). -/
theorem tendsto_integral_mul_slicePoisson (hn : 1 ≤ n) {k : unitSphere (n + 1) → ℝ}
    (hk : Integrable k (sphereMeasure (n + 1))) (ψ : unitSphere (n + 1) →ᵇ ℝ) :
    Tendsto (fun r => ∫ u, ψ u * slicePoisson k r u ∂sphereMeasure (n + 1)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫ u, ψ u * k u ∂sphereMeasure (n + 1))) := by
  set σ := sphereMeasure (n + 1)
  set ω := σ.real univ
  set Ψ : ℝ → unitSphere (n + 1) → ℝ := fun r v =>
    poissonIntegral (n + 1) ψ (r • (v : EuclideanSpace ℝ (Fin (n + 1))))
  have hU := tendstoUniformly_poissonIntegral (n := n + 1) (by omega) ψ.continuous
  -- Fubini
  have hswap : ∀ r ∈ Ioo (0 : ℝ) 1, ∫ u, ψ u * slicePoisson k r u ∂σ = ∫ v, Ψ r v * k v ∂σ := by
    intro r hr
    obtain ⟨C, hC⟩ := exists_abs_slicePoissonKernel_le (n := n) hr.1.le hr.2
    have hcont := continuous_poisson_slice (n := n) hr.1.le hr.2
    have hint : Integrable (Function.uncurry fun u v => ψ u * slicePoissonKernel r u v * k v)
        (σ.prod σ) := by
      refine (hk.comp_snd σ).bdd_mul (c := ‖ψ‖ * C)
        ((ψ.continuous.comp continuous_fst).mul hcont).aestronglyMeasurable
        (Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (ψ.norm_coe_le_norm _) (hC _ _) (abs_nonneg _) (norm_nonneg _)
    have hΨ : ∀ v, Ψ r v = ω⁻¹ * ∫ u, slicePoissonKernel r v u * ψ u ∂σ := fun v => by
      have h := poissonIntegral_symm_eq (n := n) ψ (euclideanNormSq_smul_lt_one hr.1.le hr.2 v)
      rw [map_smul, ContinuousLinearEquiv.symm_apply_apply] at h
      rw [show Ψ r v = _ from h]
      rfl
    calc ∫ u, ψ u * slicePoisson k r u ∂σ
        = ω⁻¹ * ∫ u, ∫ v, ψ u * slicePoissonKernel r u v * k v ∂σ ∂σ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only [slicePoisson, ite_eq_left_of_eq_true _ _ (eq_true hr)]
          rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          ring
      _ = ω⁻¹ * ∫ v, ∫ u, ψ u * slicePoissonKernel r u v * k v ∂σ ∂σ := by
          rw [integral_integral_swap hint]
      _ = ∫ v, Ψ r v * k v ∂σ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          dsimp only
          rw [hΨ v, mul_assoc, ← integral_mul_const]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun u => ?_)
          simp only
          rw [show slicePoissonKernel r u v = slicePoissonKernel r v u from poisson_slice_symm r u v]
          ring
  -- dominated convergence
  have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT (by norm_num)
  have hlim : Tendsto (fun r => ∫ v, Ψ r v * k v ∂σ) (𝓝[<] (1 : ℝ)) (𝓝 (∫ v, ψ v * k v ∂σ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun v => (‖ψ‖ + 1) * |k v|) ?_ ?_
      (hk.abs.const_mul _) (Eventually.of_forall fun v => (hU.tendsto_at v).mul_const _)
    · filter_upwards [hev] with r hr
      refine Continuous.aestronglyMeasurable ?_ |>.mul hk.1
      refine continuous_iff_continuousAt.2 fun v => ?_
      have hv : r • (v : EuclideanSpace ℝ (Fin (n + 1))) ∈
          ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1,
          mem_unitSphere_iff.1 v.2, mul_one]
        exact hr.2
      exact ((harmonicOnNhd_poissonIntegral ψ.continuous) _ hv).1.continuousAt.comp_of_eq
        ((continuous_const_smul r).comp continuous_subtype_val).continuousAt rfl
    · filter_upwards [Metric.tendstoUniformly_iff.1 hU 1 one_pos] with r hr
      refine Eventually.of_forall fun v => ?_
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h1 := hr v
      rw [Real.dist_eq] at h1
      have h2 := ψ.norm_coe_le_norm v
      rw [Real.norm_eq_abs] at h2
      have := abs_sub_abs_le_abs_sub (Ψ r v) (ψ v)
      rw [abs_sub_comm] at h1
      linarith
  exact hlim.congr' (by filter_upwards [hev] with r hr; exact (hswap r hr).symm)

/-- **[BVA89, Theorem 3.4], `H_1^{(1)} ⊆ H_1^{(2)}`**: a left monogenic `f` in the unit ball with
`sup_{r<1} ∫ |f(rξ)| dσ(ξ) < ∞` is `ω⁻¹ P[F]` for an `F ∈ L_1⁺`: its coordinates on the slices are
dominated by `ω⁻¹ P[k](r ·)`, `k ∈ L¹` (`exists_poisson_majorant`), so have a weak limit in `L¹`
(`exists_ultrafilter_tendsto_integral_mul_of_abs_le`), and `isBallHardyPlus_and_eq_of_tendsto`. -/
theorem exists_isBallHardyPlus_of_bounded_means_one (hn : 1 ≤ n)
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) {M : ℝ}
    (hM : ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ∂sphereMeasure (n + 1) ≤ M) :
    ∃ F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1), IsBallHardyPlus F ∧
      ∀ x, euclideanNormSq x < 1 →
        𝔈 (n + 1) (f x) = ((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x := by
  obtain ⟨k, -, hki, -, hmaj⟩ := exists_poisson_majorant hn hf hM
  obtain ⟨U, hUl, h, hhi, hlim⟩ := exists_ultrafilter_tendsto_integral_mul_of_abs_le
    (μ := sphereMeasure (n + 1)) (𝓝[<] (1 : ℝ)) (ballSliceCoord f) (measurable_ballSliceCoord hf)
    (slicePoisson k) (integrable_slicePoisson hki) (abs_ballSliceCoord_le_slicePoisson hmaj) hki
    (tendsto_integral_mul_slicePoisson hn hki)
  exact ⟨_, isBallHardyPlus_and_eq_of_tendsto hf hUl hhi hlim⟩

/-- **[BVA89, Theorem 3.4] for `p = 1`**: `H_1^{(1)} = H_1^{(2)}`, `m = n + 1 ≥ 2`. -/
theorem bounded_means_iff_poisson_one (hn : 1 ≤ n)
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) :
    (∃ M : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ∂sphereMeasure (n + 1) ≤ M) ↔
    ∃ F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1), IsBallHardyPlus F ∧
      ∀ x, euclideanNormSq x < 1 →
        𝔈 (n + 1) (f x) = ((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x := by
  refine ⟨fun ⟨M, hM⟩ => exists_isBallHardyPlus_of_bounded_means_one hn hf hM, ?_⟩
  rintro ⟨F, hF, hrep⟩
  have hFp : MemLp (fun u => 𝔈 (n + 1) (F u)) (ENNReal.ofReal 1) (sphereMeasure (n + 1)) := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]; exact hF.1
  refine ⟨(∫⁻ v, ‖𝔈 (n + 1) (F v)‖ₑ ^ (1 : ℝ) ∂sphereMeasure (n + 1)).toReal, fun r hr => ?_⟩
  have h := integral_slice_rpow_le hn le_rfl hF.1.aestronglyMeasurable hFp hf hrep hr.1 hr.2
  simpa only [Real.rpow_one] using h

/-- **[BVA89, Theorem 3.4]**, `1 ≤ p < ∞`: `H_p^{(1)} = H_p^{(2)}`, `m = n + 1 ≥ 2`. -/
theorem bounded_means_iff_poisson_of_one_le (hn : 1 ≤ n) {p : ℝ} (hp : 1 ≤ p)
    (hf : SmoothMonogenicOnNhd f {x | euclideanNormSq x < 1}) :
    (∃ M : ℝ, ∀ r ∈ Ico (0 : ℝ) 1,
      ∫ u, ‖𝔈 (n + 1) (f (r • 𝔢 (n + 1) u))‖ ^ p ∂sphereMeasure (n + 1) ≤ M) ↔
    ∃ F : unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1), IsBallHardyPlus F ∧
      MemLp (fun u => 𝔈 (n + 1) (F u)) (ENNReal.ofReal p) (sphereMeasure (n + 1)) ∧
      ∀ x, euclideanNormSq x < 1 →
        𝔈 (n + 1) (f x) = ((sphereMeasure (n + 1)).real univ)⁻¹ • ballPoissonIntegral F x := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [Real.rpow_one, ENNReal.ofReal_one, memLp_one_iff_integrable]
    rw [bounded_means_iff_poisson_one hn hf]
    exact ⟨fun ⟨F, hF, hr⟩ => ⟨F, hF, hF.1, hr⟩, fun ⟨F, hF, _, hr⟩ => ⟨F, hF, hr⟩⟩
  · exact bounded_means_iff_poisson hn hp hf

end WeakLimit

end CliffordAnalysis
