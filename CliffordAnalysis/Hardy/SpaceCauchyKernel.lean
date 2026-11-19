/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpaceGeometricAlgebra
public import CliffordAnalysis.Hardy.HilbertTransformDilation
public import CliffordAnalysis.Hardy.GeneralizedCauchyBoundary
public import CliffordAnalysis.Spherical.PlaneSphericalMonogenic
public import CliffordAnalysis.Spherical.GeneralizedHilbertSobolev
public import CliffordAnalysis.Smooth.PermutationSubstitution

/-!
# The Cauchy and Hilbert kernels of `ℝ_{3,0}`

[BDKD06c, §§4, 5.2] embeds the plane in `ℝ³`, `x̲ = x + ze₃`, and works in `ℝ₃ = ℝ_{3,0}`: the
Cauchy kernel `c(x, z) = (1/4π)(xe₃ + z)/|x + ze₃|³` of `D_x = e₃∂̲`, the Hilbert kernel
`h = (1/2π) Pv xe₃/|x|³`, the generalized kernels `c_p`, `h_p`.  The library proves these in
its Cauchy–Kowalewski model `Cl_{0,2}` on `ℝ × ℝ²`, and they are read here through
`κ : Cl_{0,2} → ℝ⁺_{3,0}`, `𝐠ⱼ ↦ e₃eⱼ` (`Euclidean/SpaceGeometricAlgebra.lean`), which is
continuous, linear and injective, so that it commutes with integrals and limits:

* `spaceEvenCoord`, `spaceOddCoord` — `a ↦ κ(a)`, `a ↦ κ(a)e₃` in coordinates; the second is
  injective, so that `∫ κ(G)e₃ = κ(∫ G)e₃` with no integrability hypothesis
  (`integral_spaceCoord_spaceEven_mul`).
* `spaceCauchyKernel`, `spaceHilbertKernel` — `c` and `h`; **`c = κ(E)`, `h = κ(𝓗)`**
  (`spaceCauchyKernel_eq`, `spaceHilbertKernel_eq`): the paravector `x₀ − x` of the CK model is
  `κ(x₀ − x) = x₀ + xe₃`.
* `spaceHilbertFamily` — the distribution `(1/2π)U*_{−2,0}e₃`;
  `tendsto_principalValue_spaceHilbertKernel` — **`h = (1/2π) Pv ω/r² e₃ = (1/2π)U*_{−2,0}e₃`**;
  `isFunctionDist_fourier_spaceHilbertFamily` — **`F[h] = −iξe₃`**, `ξ ∈ S¹`.
* `tendsto_spaceCauchyKernel_pairing` — **`c(x, 0±) = ±½δ + ½h`**;
  `spaceHilbertTransform` — `𝓗[f] = h ∗ f`, the principal value; `spaceHilbertTransform_comp_sub`,
  `spaceHilbertTransform_comp_smul` — `P(1)`, `P(2)`;
  `tendsto_spaceCauchyTransform_plemelj` — **the Plemelj–Sokhotzki formulae
  `C^±[f] = ±½f + ½𝓗[f]`** for `ℝe₃`-valued test functions `f = fe₃`.
* `spaceCauchyRiemann` — **`D_x = e₃∂̲`** on `ℝ_{3,0}`-valued distributions of `ℝ³`, the points
  written `(z, x, y)`; `spaceCauchyRiemann_mapCLM` — `D_xκ(T) = κ(DT)`, `D = ∂_{x₀} + 𝐠₁∂₁ + 𝐠₂∂₂`;
  `spaceCauchyRiemann_spaceCauchyKernel` — **`D_x c = δ`**.
* `spaceGeneralizedCauchyKernel` — `c_p = (1/a_{3,p})(xe₃ + z)P_p(x)/|x + ze₃|^{2p+3}`;
  `spaceGeneralizedCauchyKernel_zero` — **`c₀ = c`**; `spaceGeneralizedCauchyKernel_eq` —
  `c_p = −κ(C_p)e₃` for a vector-valued `P_p`; `spaceHilbertPFamily` — `h_p = (2/a_{3,p})ē₃U*_{−2p−2,p}`,
  `−κ(H_p)e₃` (`hilbertPFamily_spaceOddDual`); `tendsto_spaceGeneralizedCauchyKernel` —
  **`c_p(x, 0±) = ±½P_p(∂)δ + ½h_p`**; `fourier_spaceHilbertPFamily` — **`F[h_p] =
  (2/a_{3,p})i^{−p−1}ē₃U*_{0,p}`**.
* `spaceTransfer` — **the transfer `Ψ : Cl_{0,3} → ℝ_{3,0}`**, `𝐠₀ ↦ e₃`, `𝐠₁ ↦ e₁`, `𝐠₂ ↦ e₂`
  (`sigTransfer 3` after the relabeling `permCliffordHom`), with `Ψ(−𝐠₀𝐠ⱼa) = e₃Ψ(𝐠ⱼ)Ψ(a)`
  (`spaceTransfer_neg_gen_zero_mul`); `spaceCauchyRiemannTempered` — `D_x = e₃∂̲` on `ℝ_{3,0}`-valued
  tempered distributions of `ℝ³`, `D_xΨ(A) = Ψ(ē₀∂A)` (`spaceCauchyRiemannTempered_spaceOf`);
  `spaceGeneralizedCauchyFamily` — the distribution `c_p = Ψ(C_p)`;
  `spaceCauchyRiemannTempered_spaceGeneralizedCauchyFamily` — **`D_xc_p = P_p(∂)δ`** [BDKD06c,
  Proposition 5.3 (ii)], [BDKD05bb]'s `D_xC_p = P_p(∂)δ` for `P_p` lifted to `ℝ³`
  (`IsCliffordMonogenicHomogeneous.comp_tail`).
* `spaceGeneralizedCauchyKernel_smul` — `c_p` is homogeneous of degree `−p − 2`;
  `tendsto_spaceGeneralizedCauchyKernel_cocompact` — **`lim_{|x̲|→∞} c_p(x̲) = 0`** [BDKD06c,
  Proposition 5.3 (i)];
  `not_forall_locallyIntegrable_spaceGeneralizedCauchyKernel_printed` — **"`c_p ∈ L₁^loc`" fails** at
  `p = 1` [BDKD06c, Proposition 5.3 (i)].
* `spaceOfCoords`, `IsSpaceConvolution`, `IsSpaceHardyBoundary` — `ℝ_{3,0}`-valued distributions of
  `ℝ²` by their coordinates, their convolution in the basis `e_A`, and the boundary reading of
  `H²(ℝ³₊; ℝ₃)` (square integrable, fixed by `𝓗 = h ∗`); `spaceHilbertPFamily_conv_sobolev_bound` —
  **`𝓗_p : W₂ⁿ → W₂^{n−p}`**; `spaceHilbertPFamily_conv_mem_hardy` — **[BDKD06c, Proposition 5.6]**,
  the instances in `ℝ_{3,0}` of `basisConvolution_sobolev_bound` and `isBasisHardyBoundary_of_symbol`
  with the symbols `κ(ω)`, `−κ(ωP_p(ξ))e₃`, `P_p(ξ) = −κ(P_p(ξ))e₃` (`polyAt_spaceGen`).
* `spaceHilbertPFamily_eq_iterate` — **[BDKD06c, Remark 5.8]** corrected, `h_p = ē₃c∂ᵖT_{−p−2,p}`,
  resp. `ē₃c∂ᵖU_{−p−2,p}`; `not_forall_spaceHilbertPFamily_eq_iterate_printed` — the printed constants
  fail at `p = 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module Real CliffordAlgebra
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace Distributions LineDeriv

namespace CliffordAnalysis

open ClassicalAnalysis


local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝐠" => euclideanCliffordGenerator

/-! ### The dictionary in coordinates -/

/-- `a ↦ κ(a)` in coordinates. -/
def spaceEvenCoord : EuclideanCliffordCoordinates 2 →L[ℝ] (Finset (Fin 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    (spaceCoord.toLinearMap ∘ₗ spaceEven.toLinearMap ∘ₗ (𝔈 2).symm.toLinearMap)

/-- `a ↦ κ(a)e₃` in coordinates. -/
def spaceOddCoord : EuclideanCliffordCoordinates 2 →L[ℝ] (Finset (Fin 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    (spaceCoord.toLinearMap ∘ₗ LinearMap.mulRight ℝ (spaceGen 2) ∘ₗ spaceEven.toLinearMap ∘ₗ
      (𝔈 2).symm.toLinearMap)

theorem spaceEvenCoord_apply (a : EuclideanCliffordAlgebra 2) :
    spaceEvenCoord (𝔈 2 a) = spaceCoord (spaceEven a) := by
  simp [spaceEvenCoord]

theorem spaceOddCoord_apply (a : EuclideanCliffordAlgebra 2) :
    spaceOddCoord (𝔈 2 a) = spaceCoord (spaceEven a * spaceGen 2) := by
  simp [spaceOddCoord]

theorem spaceOddCoord_injective : Function.Injective spaceOddCoord := by
  intro a b h
  rw [← (𝔈 2).apply_symm_apply a, ← (𝔈 2).apply_symm_apply b, spaceOddCoord_apply,
    spaceOddCoord_apply] at h
  have h' := congrArg (· * spaceGen 2) (spaceCoord.injective h)
  simp only [mul_assoc, spaceGen_mul_self, mul_one] at h'
  exact (𝔈 2).symm.injective (spaceEven_injective h')

/-- **`∫ κ(G)e₃ = κ(∫ G)e₃`.** -/
theorem integral_spaceCoord_spaceEven_mul {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (G : X → EuclideanCliffordAlgebra 2) :
    ∫ x, spaceCoord (spaceEven (G x) * spaceGen 2) ∂μ = spaceOddCoord (∫ x, 𝔈 2 (G x) ∂μ) := by
  obtain ⟨K, -, hK⟩ := (spaceOddCoord : _ →L[ℝ] _).toLinearMap.injective_iff_antilipschitz.1
    spaceOddCoord_injective
  rw [← ContinuousLinearMap.integral_comp_comm' _ hK]
  simp only [spaceOddCoord_apply]

/-! ### The Cauchy kernel and the Hilbert kernel -/

theorem planeToSpace_planeVec (x : Fin 2 → ℝ) :
    planeToSpace (planeVec x) = x 0 • spaceGen 0 + x 1 • spaceGen 1 :=
  planeToSpace_ι (x, 0)

/-- **The Cauchy kernel of `ℝ³`** [BDKD06c, §4, p. 10]: `c(x, z) = (1/4π)(xe₃ + z)/|x + ze₃|³`, the
point `x̲ = x + ze₃` written `(z, x)`. -/
def spaceCauchyKernel (q : ℝ × EuclideanPoint 2) : SigCliffordAlgebra 3 0 :=
  ((4 * π)⁻¹ * (q.1 ^ 2 + euclideanNorm q.2 ^ 2) ^ (-(3 / 2 : ℝ))) •
    (planeToSpace (planeVec q.2) * spaceGen 2 + q.1 • 1)

/-- **`c = κ(E)`**: the Cauchy kernel of `ℝ_{3,0}` is `κ` of the CK model's `E = (x₀ − x)/(a₃|x|³)`. -/
theorem spaceCauchyKernel_eq (q : ℝ × EuclideanPoint 2) :
    spaceCauchyKernel q = spaceEven (cauchyKernelE 2 q) := by
  rw [spaceCauchyKernel, planeToSpace_planeVec, cauchyKernelE, ckCauchyKernel_eq_smul_conj,
    ckParavectorConj, ckNormSq, map_smul, map_smul, map_sub, AlgHom.commutes, spaceEven_ι',
    sphereMeasure_real_univ_three, ← sq_euclideanNorm, smul_smul, Algebra.algebraMap_eq_smul_one,
    sub_neg_eq_add, add_comm (q.1 • (1 : SigCliffordAlgebra 3 0))]
  norm_num

/-- **The Hilbert kernel of `ℝ_{3,0}`** [BDKD06c, §4, p. 10]: `h(x) = (1/2π) xe₃/|x|³`, off the
origin. -/
def spaceHilbertKernel (x : EuclideanPoint 2) : SigCliffordAlgebra 3 0 :=
  ((2 * π)⁻¹ * (euclideanNorm x ^ 2) ^ (-(3 / 2 : ℝ))) • (planeToSpace (planeVec x) * spaceGen 2)

/-- **`h = κ(𝓗)`**: the Hilbert kernel of `ℝ_{3,0}` is `κ` of the CK model's `𝓗 = (2/a₃) x̄/|x|³`. -/
theorem spaceHilbertKernel_eq (x : EuclideanPoint 2) :
    spaceHilbertKernel x = spaceEven (hilbertKernel 2 x) := by
  rw [spaceHilbertKernel, planeToSpace_planeVec, hilbertKernel, ckCauchyKernel_eq_smul_conj,
    ckParavectorConj, ckNormSq, map_smul, map_smul, map_sub, AlgHom.commutes, spaceEven_ι',
    sphereMeasure_real_univ_three, ← sq_euclideanNorm, smul_smul, map_zero, zero_sub, neg_neg]
  congr 1
  have : (π : ℝ) ≠ 0 := pi_ne_zero
  norm_num
  field_simp
  left; norm_num

/-- **`h` is homogeneous of degree `−2`** [BDKD06c, Proposition 4.1, P(2)]: `h(ax) = a^{−2}h(x)`. -/
theorem spaceHilbertKernel_smul {a : ℝ} (ha : 0 < a) (x : EuclideanPoint 2) :
    spaceHilbertKernel (a • x) = (a ^ 2)⁻¹ • spaceHilbertKernel x := by
  rw [spaceHilbertKernel_eq, spaceHilbertKernel_eq, hilbertKernel_smul ha, map_smul]

/-- **The symbol `−iξe₃` squares to `1`** [BDKD06c, Proposition 4.1, P(4)]: `(ξe₃)² = −1` for
`|ξ| = 1`. -/
theorem planeToSpace_planeVec_mul_spaceGen_two_sq {ξ : Fin 2 → ℝ} (hξ : ξ 0 ^ 2 + ξ 1 ^ 2 = 1) :
    planeToSpace (planeVec ξ) * spaceGen 2 * (planeToSpace (planeVec ξ) * spaceGen 2) = -1 := by
  rw [planeToSpace_planeVec, mul_assoc, ← mul_assoc (spaceGen 2), spaceGen_two_mul_planeVector,
    neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, planeVector_mul_self, mul_assoc,
    spaceGen_mul_self, mul_one, show ξ 0 * ξ 0 + ξ 1 * ξ 1 = 1 by linear_combination hξ, map_one]

/-! ### The distribution `h = (1/2π)U*_{−2,0}e₃` and its symbol -/

/-- An `ℝ_{3,0}`-valued tempered distribution on `ℝ²`, read through every linear functional. -/
abbrev SpaceDist := Module.Dual ℝ (SigCliffordAlgebra 3 0) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)

/-- `a ↦ ℓ(ae₃)` on `ℝ_{2,0}`: an `ℝ_{2,0}`-valued `A` times `e₃` is read through it. -/
def spaceRightE3Dual (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) : Module.Dual ℝ PlaneAlgebra :=
  ℓ ∘ₗ LinearMap.mulRight ℝ (spaceGen 2) ∘ₗ planeToSpace.toLinearMap

theorem spaceRightE3Dual_planeGen (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) (j : Fin 2) :
    spaceRightE3Dual ℓ (planeGen j) = ℓ (spaceGen (Fin.castSucc j) * spaceGen 2) := by
  simp [spaceRightE3Dual, planeGen, planeToSpace_gen]

/-- **The Hilbert kernel `h = (1/2π)U*_{−2,0}e₃`** [BDKD06c, §4, p. 10], `U*_{−2,0}` of `ℝ_{2,0}`
at `P₀ = 1`. -/
def spaceHilbertFamily : SpaceDist := fun ℓ =>
  (((2 * π)⁻¹ : ℝ) : ℂ) • planeUStarOne (-2) (spaceRightE3Dual ℓ)

/-- The pointwise form of `ℓ(h)`: `ℓ(h(y)) = (1/2π) ∑ⱼ ℓ(eⱼe₃) yⱼ/|y| · |y|^{−2}`. -/
theorem dual_spaceHilbertKernel (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) {y : EuclideanPoint 2}
    (hy : 0 < euclideanNorm y) :
    ℓ (spaceHilbertKernel y) = (2 * π)⁻¹ * ∑ j : Fin 2, ℓ (spaceGen (Fin.castSucc j) * spaceGen 2) *
      (y j / euclideanNorm y * euclideanNorm y ^ (-((2 : ℕ) : ℝ))) := by
  have hr : (euclideanNorm y ^ 2) ^ (-(3 / 2 : ℝ)) =
      (euclideanNorm y)⁻¹ * euclideanNorm y ^ (-((2 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (euclideanNorm y) 2, ← Real.rpow_mul hy.le, ← Real.rpow_neg_one,
      ← Real.rpow_add hy]
    norm_num
  rw [spaceHilbertKernel, map_smul, planeToSpace_planeVec, hr, Fin.sum_univ_two]
  simp only [add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul, Fin.castSucc_zero,
    Fin.castSucc_one]
  ring

/-- **[BDKD06c, §4, p. 10]: `h = (1/2π) Pv ω/r² e₃ = (1/2π)U*_{−2,0}e₃`**: for a test function `φ`,
`lim_{ε→0+} ∫_{|y|>ε} ℓ(h(y))φ(y) dy = ⟨ℓ((1/2π)U*_{−2,0}e₃), φ⟩`. -/
theorem tendsto_principalValue_spaceHilbertKernel {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y},
        ℓ (spaceHilbertKernel y) * φ y : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (spaceHilbertFamily ℓ (testSchwartz hφ hcs))) := by
  set F : Fin 2 → EuclideanPoint 2 → ℝ := fun j y =>
    y j / euclideanNorm y * (euclideanNorm y ^ (-((2 : ℕ) : ℝ)) * φ y)
  have hlim := (tendsto_finsetSum Finset.univ fun j _ =>
    (tendsto_principalValue_uStar two_pos hφ hcs j).const_mul
      ((ℓ (spaceGen (Fin.castSucc j) * spaceGen 2) : ℝ) : ℂ)).const_mul ((((2 * π)⁻¹ : ℝ)) : ℂ)
  have hval : spaceHilbertFamily ℓ (testSchwartz hφ hcs) = (((2 * π)⁻¹ : ℝ) : ℂ) *
      ∑ j : Fin 2, ((ℓ (spaceGen (Fin.castSucc j) * spaceGen 2) : ℝ) : ℂ) *
        uStar (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1) (-((2 : ℕ) : ℂ))
          (testSchwartz hφ hcs) := by
    simp [spaceHilbertFamily, planeUStarOne, spaceRightE3Dual_planeGen, Fin.sum_univ_two]
    ring
  rw [hval]
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hint : ∀ j, IntegrableOn (F j) {y : EuclideanPoint 2 | ε < euclideanNorm y} := fun j => by
    refine integrableOn_lt_euclideanNorm (fun y (hy : y ≠ 0) => ?_) ?_ hε
    · have hn : euclideanNorm y ≠ 0 := (euclideanNorm_pos_of_ne_zero hy).ne'
      exact (((continuous_apply j).continuousAt.div continuous_euclideanNorm.continuousAt hn).mul
        ((continuous_euclideanNorm.continuousAt.rpow_const (Or.inl hn)).mul
          hφ.continuous.continuousAt)).continuousWithinAt
    · exact hcs.mul_left.mul_left
  have heq : ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y}, ℓ (spaceHilbertKernel y) * φ y =
      (2 * π)⁻¹ * ∑ j : Fin 2, ℓ (spaceGen (Fin.castSucc j) * spaceGen 2) *
        ∫ y in {y : EuclideanPoint 2 | ε < euclideanNorm y}, F j y := by
    simp only [← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => (hint j).const_mul _, ← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_euclideanNorm)
      fun y (hy : ε < euclideanNorm y) => ?_
    rw [dual_spaceHilbertKernel ℓ (hε.trans hy)]
    simp only [F, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [heq]
  push_cast
  rfl

/-- **[BDKD06c, Proposition 4.1, P(3)], p. 11: `F[h] = −iξe₃`**, `ξ ∈ S¹`: the Fourier transform of
`ℓ(h)` is the bounded function `−i|ξ|⁻¹ℓ(ξe₃)`. -/
theorem isFunctionDist_fourier_spaceHilbertFamily (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    IsFunctionDist (𝓕 (spaceHilbertFamily ℓ)) fun ξ => -Complex.I * ((‖ξ‖ : ℂ) ^ (-1 : ℂ) *
      (ℓ (planeToSpace (planeVec (euclideanSpaceEquiv 2 ξ)) * spaceGen 2) : ℂ)) := by
  have hπ : 0 < π := pi_pos
  have hN : radialNormalizer (EuclideanSpace ℝ (Fin 2)) (0 + 1) = ((2 * π : ℝ) : ℂ) := by
    rw [zero_add, show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp, radialNormalizer_ofReal,
      finrank_euclideanSpace_fin]
    congr 1
    rw [show ((1 : ℝ) + (2 : ℕ)) / 2 = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.rpow_add hπ, Real.rpow_one, Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
    have hs : 0 < Real.sqrt π := Real.sqrt_pos.2 hπ
    field_simp
  have hF : ∀ j : Fin 2, 𝓕 (uStar (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1) (-2)) =
      (-Complex.I) • uStar (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1) 0 := fun j => by
    rw [← fourier_uStar_neg_sub, finrank_euclideanSpace_fin]; norm_num
  have h := (IsFunctionDist.sum Finset.univ fun j _ =>
    (((isFunctionDist_uStar (V := EuclideanSpace ℝ (Fin 2)) (EuclideanSpace.single j 1) (s := 0)
      (by simp)).smul (-Complex.I)).smul ((spaceRightE3Dual ℓ (planeGen j) : ℝ) : ℂ))).smul
        ((((2 * π)⁻¹ : ℝ)) : ℂ)
  simp only [spaceHilbertFamily, planeUStarOne, FourierTransform.fourier_smul,
    FourierTransform.fourier_sum, hF]
  refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only [hN, spaceRightE3Dual_planeGen, Fin.sum_univ_two, EuclideanSpace.inner_single_right,
    planeToSpace_planeVec, add_mul, smul_mul_assoc, map_add, map_smul, smul_eq_mul,
    Fin.castSucc_zero, Fin.castSucc_one, Complex.cpow_zero]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  · have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
    simp only [Complex.cpow_neg_one]
    push_cast
    field_simp
    simp [euclideanSpaceEquiv]
    ring

/-! ### `c(x, 0±) = ±½δ + ½h` and the Plemelj–Sokhotzki formulae -/

/-- `ℓ ∘ κ` on coordinates. -/
def spaceEvenDualCoord (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    EuclideanCliffordCoordinates 2 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (ℓ ∘ₗ spaceEven.toLinearMap ∘ₗ (𝔈 2).symm.toLinearMap)

theorem spaceEvenDualCoord_apply (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0))
    (a : EuclideanCliffordAlgebra 2) : spaceEvenDualCoord ℓ (𝔈 2 a) = ℓ (spaceEven a) := by
  simp [spaceEvenDualCoord]

/-- **[BDKD06c, Proposition 4.1, P(6)], p. 11: `c(x, 0±) = ±½δ + ½h`**: for a test function `φ`,
`∫ ℓ(c(x, z))φ(x) dx → ±½ℓ(1)φ(0) + ½⟨ℓ(h), φ⟩` as `z → 0±`. -/
theorem tendsto_spaceCauchyKernel_pairing {φ : EuclideanPoint 2 → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Tendsto (fun z : ℝ => ((∫ x, ℓ (spaceCauchyKernel (z, x)) * φ x : ℝ) : ℂ)) (𝓝[>] 0)
        (𝓝 ((1 / 2 : ℂ) * ((ℓ 1 * φ 0 : ℝ) : ℂ) +
          (1 / 2 : ℂ) * spaceHilbertFamily ℓ (testSchwartz hφ hcs))) ∧
      Tendsto (fun z : ℝ => ((∫ x, ℓ (spaceCauchyKernel (z, x)) * φ x : ℝ) : ℂ)) (𝓝[<] 0)
        (𝓝 (-((1 / 2 : ℂ) * ((ℓ 1 * φ 0 : ℝ) : ℂ)) +
          (1 / 2 : ℂ) * spaceHilbertFamily ℓ (testSchwartz hφ hcs))) := by
  set Ψ : EuclideanPoint 2 → EuclideanCliffordAlgebra 2 := fun y => φ y • 1
  have hΨ : CliffordSmooth Ψ := cliffordSmooth_smul_one hφ
  have hΨc : HasCompactSupport (cliffordCoordinates Ψ) := hasCompactSupport_smul_one hcs
  obtain ⟨H, h1, h2, h3⟩ := tendsto_cauchyKernel_pairing (n := 2) one_le_two hΨ hΨc
  set Λ := spaceEvenDualCoord ℓ
  have hpt : ∀ q : ℝ × EuclideanPoint 2, Λ (𝔈 2 (cauchyKernelE 2 q * Ψ q.2)) =
      ℓ (spaceCauchyKernel q) * φ q.2 := fun q => by
    rw [spaceEvenDualCoord_apply, spaceCauchyKernel_eq, map_mul, map_smul, map_one, mul_smul_comm,
      mul_one, map_smul, smul_eq_mul, mul_comm]
  -- the principal value: `Λ(H) = ⟨ℓ(h), φ⟩`
  have hH : ((Λ H : ℝ) : ℂ) = spaceHilbertFamily ℓ (testSchwartz hφ hcs) := by
    refine tendsto_nhds_unique ((Complex.continuous_ofReal.tendsto _).comp
      ((Λ.continuous.tendsto H).comp h1)) ((tendsto_principalValue_spaceHilbertKernel hφ hcs ℓ).congr'
        ?_)
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hint : IntegrableOn (fun x => 𝔈 2 (hilbertKernel 2 x * Ψ x))
        {x : EuclideanPoint 2 | ε < euclideanNorm x} := by
      have e : (fun x => 𝔈 2 (hilbertKernel 2 x * Ψ x)) = fun x =>
          φ x • ((2 / (sphereMeasure (2 + 1)).real univ) • 𝔈 2 (ckCauchyKernel 2 ((0 : ℝ), x))) := by
        funext x; rw [mul_smul_comm, mul_one, map_smul, hilbertKernel, map_smul]
      rw [e]
      exact integrableOn_lt_euclideanNorm (hφ.continuous.continuousOn.smul (ContinuousOn.const_smul (M := ℝ)
        (continuousOn_ckCauchyKernel.comp (f := fun x : EuclideanPoint 2 => ((0 : ℝ), x))
          (continuous_const.prodMk continuous_id).continuousOn
          fun x (hx : x ∈ {x : EuclideanPoint 2 | x ≠ 0}) =>
            show ((0 : ℝ), x) ≠ 0 from fun h => hx (congrArg Prod.snd h)) _))
        hcs.smul_right hε
    simp only [Function.comp_apply]
    rw [← Λ.integral_comp_comm hint]
    congr 1
    refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_euclideanNorm)
      fun x _ => ?_
    simp only [Λ, spaceEvenDualCoord_apply, Ψ, spaceHilbertKernel_eq, mul_smul_comm, mul_one,
      map_smul, smul_eq_mul, mul_comm]
  have h1' : Λ (𝔈 2 1) = ℓ 1 := by rw [spaceEvenDualCoord_apply, map_one]
  have hval : ∀ s : ℝ, Λ (s • 𝔈 2 (Ψ 0) + (1 / 2 : ℝ) • H) = s * (ℓ 1 * φ 0) + 1 / 2 * Λ H := by
    intro s
    simp only [Ψ, map_add, map_smul, h1', smul_eq_mul]
    ring
  have hlim : ∀ {F : Filter ℝ} (_ : ∀ᶠ z in F, z ≠ 0) {L : EuclideanCliffordCoordinates 2},
      Tendsto (fun z : ℝ => ∫ x, 𝔈 2 (cauchyKernelE 2 (z, x) * Ψ x)) F (𝓝 L) →
      Tendsto (fun z : ℝ => ((∫ x, ℓ (spaceCauchyKernel (z, x)) * φ x : ℝ) : ℂ)) F
        (𝓝 ((Λ L : ℝ) : ℂ)) := by
    intro F hF L h
    refine ((Complex.continuous_ofReal.tendsto _).comp ((Λ.continuous.tendsto L).comp h)).congr' ?_
    filter_upwards [hF] with z hz
    have hi : Integrable fun x => 𝔈 2 (cauchyKernelE 2 (z, x) * Ψ x) :=
      integrable_cauchyKernelE_comp_mul continuous_id hΨ hΨc hz
    simp only [Function.comp_apply]
    rw [← Λ.integral_comp_comm hi]
    congr 2
    funext x
    exact hpt (z, x)
  refine ⟨?_, ?_⟩
  · have := hlim (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => hz.ne') h2
    have e : (1 / 2 : ℂ) * ((ℓ 1 * φ 0 : ℝ) : ℂ) +
        (1 / 2 : ℂ) * spaceHilbertFamily ℓ (testSchwartz hφ hcs) =
        ((Λ ((1 / 2 : ℝ) • 𝔈 2 (Ψ 0) + (1 / 2 : ℝ) • H) : ℝ) : ℂ) := by
      rw [hval, ← hH]; push_cast; ring
    exact e ▸ this
  · have := hlim (eventually_nhdsWithin_of_forall fun z (hz : z < 0) => hz.ne) h3
    have e : -((1 / 2 : ℂ) * ((ℓ 1 * φ 0 : ℝ) : ℂ)) +
        (1 / 2 : ℂ) * spaceHilbertFamily ℓ (testSchwartz hφ hcs) =
        ((Λ (-(1 / 2 : ℝ) • 𝔈 2 (Ψ 0) + (1 / 2 : ℝ) • H) : ℝ) : ℂ) := by
      rw [hval, ← hH]; push_cast; ring
    exact e ▸ this

/-- **The Hilbert transform of `ℝ_{3,0}`** [BDKD06c, (4.1)], `𝓗[f] = h ∗ f`, the principal value
`𝓗[f](x) = lim_{ε→0+} ∫_{|u|>ε} h(u) f(x − u) dV(u)` in coordinates. -/
def spaceHilbertTransform (f : EuclideanPoint 2 → SigCliffordAlgebra 3 0) (x : EuclideanPoint 2) :
    SigCliffordAlgebra 3 0 :=
  spaceCoord.symm (limUnder (𝓝[>] (0 : ℝ)) fun ε =>
    ∫ u in {u : EuclideanPoint 2 | ε < euclideanNorm u}, spaceCoord (spaceHilbertKernel u * f (x - u)))

/-- **[BDKD06c, Proposition 4.1, P(1)], p. 11: `𝓗` is translation invariant**,
`𝓗[f(· − t)](x) = 𝓗[f](x − t)`. -/
theorem spaceHilbertTransform_comp_sub (f : EuclideanPoint 2 → SigCliffordAlgebra 3 0)
    (t x : EuclideanPoint 2) :
    spaceHilbertTransform (fun y => f (y - t)) x = spaceHilbertTransform f (x - t) := by
  simp only [spaceHilbertTransform, sub_right_comm]

theorem spaceHilbertKernel_mul_smul (f : ℝ) (u : EuclideanPoint 2) :
    spaceHilbertKernel u * (f • spaceGen 2) =
      spaceEven (hilbertKernel 2 u * (f • (1 : EuclideanCliffordAlgebra 2))) * spaceGen 2 := by
  simp only [spaceHilbertKernel_eq, map_smul, mul_smul_comm, mul_one,
    smul_mul_assoc]

/-- **`𝓗[fe₃] = κ(𝓗[f])e₃`**, the principal value existing, for a test function `f`. -/
theorem tendsto_spaceHilbertTransform {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : EuclideanPoint 2) :
    Tendsto (fun ε : ℝ => ∫ u in {u : EuclideanPoint 2 | ε < euclideanNorm u},
        spaceCoord (spaceHilbertKernel u * (f (x - u) • spaceGen 2))) (𝓝[>] 0)
        (𝓝 (spaceCoord (spaceHilbertTransform (fun y => f y • spaceGen 2) x))) ∧
      spaceHilbertTransform (fun y => f y • spaceGen 2) x =
        spaceEven (hilbertTransform 2 (fun y => f y • (1 : EuclideanCliffordAlgebra 2)) x) *
          spaceGen 2 := by
  have h := (spaceOddCoord.continuous.tendsto _).comp
    (tendsto_hilbertTransform (n := 2) one_le_two (cliffordSmooth_smul_one hf)
      (hasCompactSupport_smul_one hc) x)
  have e : (fun ε : ℝ => ∫ u in {u : EuclideanPoint 2 | ε < euclideanNorm u},
      spaceCoord (spaceHilbertKernel u * (f (x - u) • spaceGen 2))) =
      spaceOddCoord ∘ fun ε : ℝ => ∫ u in {u : EuclideanPoint 2 | ε < euclideanNorm u},
        𝔈 2 (hilbertKernel 2 u * (f (x - u) • (1 : EuclideanCliffordAlgebra 2))) := by
    funext ε
    simp only [Function.comp_apply, spaceHilbertKernel_mul_smul, integral_spaceCoord_spaceEven_mul]
  replace h := (spaceOddCoord_apply _ ▸ h).congr fun ε => (congrFun e ε).symm
  have hx : spaceHilbertTransform (fun y => f y • spaceGen 2) x =
      spaceEven (hilbertTransform 2 (fun y => f y • (1 : EuclideanCliffordAlgebra 2)) x) *
        spaceGen 2 := by
    simp only [spaceHilbertTransform]
    rw [h.limUnder_eq, LinearEquiv.symm_apply_apply]
  rw [hx]
  exact ⟨h, rfl⟩

/-- **[BDKD06c, Proposition 4.1, P(2)], p. 11: `𝓗` is dilation invariant**, `𝓗[f(a·)](x) = 𝓗[f](ax)`,
`a > 0`, for `ℝe₃`-valued test functions `f = fe₃`. -/
theorem spaceHilbertTransform_comp_smul {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) {a : ℝ} (ha : 0 < a) (x : EuclideanPoint 2) :
    spaceHilbertTransform (fun y => f (a • y) • spaceGen 2) x =
      spaceHilbertTransform (fun y => f y • spaceGen 2) (a • x) := by
  have h1 := (tendsto_spaceHilbertTransform (f := fun y => f (a • y))
    (hf.comp (contDiff_id.const_smul a)) (hc.comp_homeomorph (Homeomorph.smulOfNeZero a ha.ne')) x).2
  have h2 := (tendsto_spaceHilbertTransform hf hc (a • x)).2
  have h3 := hilbertTransform_comp_smul (n := 2) one_le_two (cliffordSmooth_smul_one hf)
    (hasCompactSupport_smul_one hc) ha x
  refine h1.trans (Eq.trans ?_ h2.symm)
  exact congrArg (fun A => spaceEven A * spaceGen 2) h3

/-- **[BDKD06c, §4], p. 11: the Plemelj–Sokhotzki formulae** `C^±[f] = ±½f + ½𝓗[f]` for an
`ℝe₃`-valued test function `f = fe₃`: the Cauchy transform `C[f](x, z) = ∫ c(x − y, z)f(y) dV(y)`
tends to `±½f(x) + ½𝓗[f](x)` as `z → 0±`. -/
theorem tendsto_spaceCauchyTransform_plemelj {f : EuclideanPoint 2 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (x : EuclideanPoint 2) :
    Tendsto (fun z : ℝ => ∫ y, spaceCoord (spaceCauchyKernel (z, x - y) * (f y • spaceGen 2)))
        (𝓝[>] 0) (𝓝 (spaceCoord ((1 / 2 : ℝ) • (f x • spaceGen 2) +
          (1 / 2 : ℝ) • spaceHilbertTransform (fun y => f y • spaceGen 2) x))) ∧
      Tendsto (fun z : ℝ => ∫ y, spaceCoord (spaceCauchyKernel (z, x - y) * (f y • spaceGen 2)))
        (𝓝[<] 0) (𝓝 (spaceCoord (-(1 / 2 : ℝ) • (f x • spaceGen 2) +
          (1 / 2 : ℝ) • spaceHilbertTransform (fun y => f y • spaceGen 2) x))) := by
  have hΨ := cliffordSmooth_smul_one hf
  have hΨc := hasCompactSupport_smul_one hc
  obtain ⟨H, h1, h2, h3⟩ := tendsto_cauchyTransform_plemelj (n := 2) one_le_two hΨ hΨc x
  have hH : H = 𝔈 2 (hilbertTransform 2 (fun y => f y • (1 : EuclideanCliffordAlgebra 2)) x) :=
    tendsto_nhds_unique h1 (tendsto_hilbertTransform (n := 2) one_le_two hΨ hΨc x)
  have e : (fun z : ℝ => ∫ y, spaceCoord (spaceCauchyKernel (z, x - y) * (f y • spaceGen 2))) =
      spaceOddCoord ∘ fun z : ℝ => ∫ y, 𝔈 2 (cauchyKernelE 2 (z, x - y) *
        (f y • (1 : EuclideanCliffordAlgebra 2))) := by
    funext z
    simp only [Function.comp_apply, ← integral_spaceCoord_spaceEven_mul]
    congr 1; funext y
    simp only [spaceCauchyKernel_eq, map_smul, mul_smul_comm, mul_one,
      smul_mul_assoc]
  have hval : ∀ s : ℝ, spaceOddCoord (s • 𝔈 2 (f x • (1 : EuclideanCliffordAlgebra 2)) +
      (1 / 2 : ℝ) • H) = spaceCoord (s • (f x • spaceGen 2) +
        (1 / 2 : ℝ) • spaceHilbertTransform (fun y => f y • spaceGen 2) x) := by
    intro s
    rw [(tendsto_spaceHilbertTransform hf hc x).2, hH, ← map_smul, ← map_smul, ← map_add,
      spaceOddCoord_apply]
    simp only [map_add, map_smul, map_one, add_mul, smul_mul_assoc, one_mul]
  rw [← hval, ← hval]
  exact ⟨((spaceOddCoord.continuous.tendsto _).comp h2).congr fun z => (congrFun e z).symm,
    ((spaceOddCoord.continuous.tendsto _).comp h3).congr fun z => (congrFun e z).symm⟩

/-! ### `c` is the fundamental solution of `D_x = e₃∂̲` -/

/-- `ℝ_{3,0}`-valued distributions on `ℝ³`, the coordinates of a point in the order `(z, x, y)`. -/
abbrev SpaceDistribution := 𝓓'(euclideanOpens 3, Finset (Fin 3) → ℝ)

/-- `v ↦ av` in coordinates. -/
def spaceCoordMulLeft (a : SigCliffordAlgebra 3 0) :
    (Finset (Fin 3) → ℝ) →L[ℝ] (Finset (Fin 3) → ℝ) :=
  LinearMap.toContinuousLinearMap
    (spaceCoord.toLinearMap ∘ₗ LinearMap.mulLeft ℝ a ∘ₗ spaceCoord.symm.toLinearMap)

theorem spaceCoordMulLeft_apply (a b : SigCliffordAlgebra 3 0) :
    spaceCoordMulLeft a (spaceCoord b) = spaceCoord (a * b) := by
  simp [spaceCoordMulLeft]

/-- **The Cauchy–Riemann operator `D_x = e₃∂̲`** [BDKD06c, §4, p. 11], `∂̲ = e₁∂ₓ + e₂∂_y + e₃∂_z`,
on `ℝ_{3,0}`-valued distributions of `ℝ³`. -/
def spaceCauchyRiemann : SpaceDistribution →L[ℝ] SpaceDistribution :=
  (Distribution.mapCLM (spaceCoordMulLeft (spaceGen 2))).comp
    ((Distribution.mapCLM (spaceCoordMulLeft (spaceGen 2))).comp
        (Distribution.lineDerivCLM (standardBasisVector 0)) +
      ∑ i : Fin 2, (Distribution.mapCLM (spaceCoordMulLeft (spaceGen (Fin.castSucc i)))).comp
        (Distribution.lineDerivCLM (standardBasisVector i.succ)))

/-- `δ` in `ℝ_{3,0}`, `φ ↦ φ(0) · 1`. -/
def spaceDelta : SpaceDistribution :=
  Distribution.mapCLM (ContinuousLinearMap.toSpanSingleton ℝ (spaceCoord 1)) (Distribution.delta 0)

/-- **`D_x κ(T) = κ(DT)`**: `κ` intertwines `e₃∂̲` and the CK operator `∂_{x₀} + 𝐠₁∂₁ + 𝐠₂∂₂`. -/
theorem spaceCauchyRiemann_mapCLM (T : CKDistribution 2) :
    spaceCauchyRiemann (Distribution.mapCLM spaceEvenCoord T) =
      Distribution.mapCLM spaceEvenCoord (ckDistributionalDirac 2 T) := by
  have h0 : ∀ v, spaceCoordMulLeft (spaceGen 2) (spaceCoordMulLeft (spaceGen 2)
      (spaceEvenCoord v)) = spaceEvenCoord v := fun v => by
    obtain ⟨a, rfl⟩ := (𝔈 2).surjective v
    rw [spaceEvenCoord_apply, spaceCoordMulLeft_apply, spaceCoordMulLeft_apply, ← mul_assoc,
      spaceGen_mul_self, one_mul]
  have hi : ∀ (i : Fin 2) v, spaceCoordMulLeft (spaceGen 2) (spaceCoordMulLeft
      (spaceGen (Fin.castSucc i)) (spaceEvenCoord v)) =
      spaceEvenCoord (cliffordGeneratorCoordinateMap 2 i v) := fun i v => by
    obtain ⟨a, rfl⟩ := (𝔈 2).surjective v
    rw [spaceEvenCoord_apply, spaceCoordMulLeft_apply, spaceCoordMulLeft_apply,
      cliffordGeneratorCoordinateMap, cliffordCoordinateMap_apply, spaceEvenCoord_apply,
      LinearMap.mulLeft_apply, map_mul spaceEven, spaceEven_gen, mul_assoc]
  ext φ : 1
  simp only [spaceCauchyRiemann, ckDistributionalDirac, ContinuousLinearMap.comp_apply,
    Distribution.mapCLM_apply, ckDistributionalDiracWith_apply, add_apply,
    FunLike.coe_sum, Finset.sum_apply, Distribution.lineDerivCLM_apply, map_add,
    map_sum, map_neg, h0, hi]

/-- **[BDKD06c, §4], p. 11: the Cauchy kernel `c` is the fundamental solution of `D_x = e₃∂̲`**,
`D_x c = δ` in `ℝ³`. -/
theorem spaceCauchyRiemann_spaceCauchyKernel :
    spaceCauchyRiemann (Distribution.ofFun (euclideanOpens 3)
      (fun x => spaceCoord (spaceCauchyKernel (ckPointEquiv 2 x))) volume ⊤) = spaceDelta := by
  have hpt : ∀ x, spaceCoord (spaceCauchyKernel (ckPointEquiv 2 x)) =
      spaceEvenCoord (𝔈 2 (ckFundamentalSolution 2 x)) := fun x => by
    rw [spaceEvenCoord_apply, spaceCauchyKernel_eq, ckFundamentalSolution, ckCauchyKernelPoint,
      cauchyKernelE]
  have hloc : LocallyIntegrable fun x => spaceEvenCoord (𝔈 2 (ckFundamentalSolution 2 x)) := by
    rw [← locallyIntegrableOn_univ]
    exact spaceEvenCoord.locallyIntegrableOn_comp
      (locallyIntegrable_ckFundamentalSolution.locallyIntegrableOn _)
  have hof : Distribution.ofFun (euclideanOpens 3)
      (fun x => spaceCoord (spaceCauchyKernel (ckPointEquiv 2 x))) volume ⊤ =
      Distribution.mapCLM spaceEvenCoord (ckOfFun (ckFundamentalSolution 2)) := by
    ext φ : 1
    simp only [hpt]
    rw [Distribution.mapCLM_apply, ckOfFun_apply locallyIntegrable_ckFundamentalSolution,
      Distribution.ofFun_apply (hloc.locallyIntegrableOn _),
      ← ContinuousLinearMap.integral_comp_comm _
        (φ.integrable_smul (locallyIntegrable_ckFundamentalSolution.locallyIntegrableOn _))]
    simp
  rw [hof, spaceCauchyRiemann_mapCLM, ckDistributionalDirac_ckFundamentalSolution]
  ext φ : 1
  rw [Distribution.mapCLM_apply, ckDelta_apply, map_smul, spaceEvenCoord_apply, map_one, spaceDelta,
    Distribution.mapCLM_apply]
  simp

/-! ### The generalized kernels `c_p`, `h_p` of [BDKD06c, §5.2] -/

/-- `e₃eⱼ = −eⱼe₃`. -/
theorem spaceGen_two_mul_castSucc (j : Fin 2) :
    spaceGen 2 * spaceGen (Fin.castSucc j) = -(spaceGen (Fin.castSucc j) * spaceGen 2) :=
  spaceGen_mul_comm_of_ne (by fin_cases j <;> decide)

/-- `κ(𝐠ⱼ)e₃ = −eⱼ`. -/
theorem spaceEven_gen_mul_spaceGen_two (j : Fin 2) :
    spaceEven (euclideanCliffordGenerator j) * spaceGen 2 = -spaceGen (Fin.castSucc j) := by
  rw [euclideanCliffordGenerator, spaceEven_gen, spaceGen_two_mul_castSucc, neg_mul, mul_assoc,
    spaceGen_mul_self, mul_one]

/-- `ℓ ↦ −ℓ(κ(·)e₃)`: an `ℝ_{3,0}`-valued `−κ(A)e₃` is read through it. -/
def spaceOddDual (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Module.Dual ℝ (EuclideanCliffordAlgebra 2) :=
  -(ℓ ∘ₗ LinearMap.mulRight ℝ (spaceGen 2) ∘ₗ spaceEven.toLinearMap)

theorem spaceOddDual_apply (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0))
    (a : EuclideanCliffordAlgebra 2) : spaceOddDual ℓ a = -ℓ (spaceEven a * spaceGen 2) := rfl

/-- `a ↦ ℓ(ē₃a)` on `ℝ_{2,0}`, `ē₃ = −e₃`. -/
def spaceBarE3Dual (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) : Module.Dual ℝ PlaneAlgebra :=
  ℓ ∘ₗ LinearMap.mulLeft ℝ (-spaceGen 2) ∘ₗ planeToSpace.toLinearMap

/-- The two readings agree on the bivectors: `−ℓ(κ(𝐠ᵢ𝐠ₖ)e₃) = ℓ(ē₃ψ(𝐠ᵢ𝐠ₖ))`. -/
theorem spaceOddDual_gen_mul_gen (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) (i k : Fin 2) :
    spaceOddDual ℓ (euclideanCliffordGenerator i * euclideanCliffordGenerator k) =
      spaceBarE3Dual ℓ (planeTransfer (euclideanCliffordGenerator i * euclideanCliffordGenerator k)) := by
  have hκ : spaceEven (euclideanCliffordGenerator i) = spaceGen 2 * spaceGen (Fin.castSucc i) :=
    spaceEven_gen i
  rw [spaceOddDual_apply, map_mul spaceEven, mul_assoc, spaceEven_gen_mul_spaceGen_two, hκ,
    planeTransfer_gen_mul, involute_gen, map_neg, planeTransfer_gen, mul_neg]
  simp only [spaceBarE3Dual, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    AlgHom.toLinearMap_apply, map_neg, map_mul, planeGen, planeToSpace_gen, neg_mul, mul_neg, neg_neg]
  congr 1
  rw [mul_assoc, ← mul_assoc (spaceGen 2), spaceGen_two_mul_castSucc, neg_mul, mul_assoc,
    spaceGen_two_mul_castSucc, mul_neg, neg_neg, ← mul_assoc]

/-- **`ℓ(U*_{λ,p})` read through `−ℓ(κ(·)e₃)` is `−ℓ(ē₃U*_{λ,p})`**, `U*` of `Cl_{0,2}` and of
`ℝ_{2,0}`. -/
theorem sphericalUStarCoord_spaceOddDual {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) (s : ℂ) :
    sphericalUStarCoord 2 p P euclideanCliffordGenerator (spaceOddDual ℓ) s =
      -planeUStar p P s (spaceBarE3Dual ℓ) := by
  have hw : weightU P euclideanCliffordGenerator (spaceOddDual ℓ) ∘ euclideanSpaceEquiv 2 =
      fun x => -(weightU P euclideanCliffordGenerator (-(spaceBarE3Dual ℓ ∘ₗ planeTransfer.toLinearMap)) ∘
        euclideanSpaceEquiv 2) x := by
    funext x
    simp only [Function.comp_apply, weightU, map_sum, map_smul, LinearMap.neg_apply,
      LinearMap.coe_comp, LinearEquiv.coe_coe, spaceOddDual_gen_mul_gen, smul_neg,
      Finset.sum_neg_distrib, neg_neg]
  rw [planeUStar, planeOf, sphericalUStarCoord, hw,
    (hP.isSolidHarmonic_weightU' _).solidHarmonicTStar_neg]

/-- **The generalized Cauchy kernel** [BDKD06c, §5.2, p. 14]:
`c_p(x, z) = (1/a_{3,p}) (xe₃ + z)/|x + ze₃|^{2p+3} P_p(x)`, the point `x̲ = x + ze₃` written `(z, x)`. -/
def spaceGeneralizedCauchyKernel (p : ℕ) (Pp : EuclideanSpace ℝ (Fin 2) → SigCliffordAlgebra 3 0)
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) : SigCliffordAlgebra 3 0 :=
  ((cauchyConst 3 p)⁻¹ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ (-(3 / 2 + p : ℝ))) •
    ((planeToSpace (planeVec (euclideanSpaceEquiv 2 q.2)) * spaceGen 2 + q.1 • 1) * Pp q.2)

/-- **`c₀ = c`** [BDKD06c, Proposition 5.3 (iii)]: at `P₀ = 1` the generalized Cauchy kernel is the
Cauchy kernel. -/
theorem spaceGeneralizedCauchyKernel_zero (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceGeneralizedCauchyKernel 0 (fun _ => 1) q =
      spaceCauchyKernel (q.1, euclideanSpaceEquiv 2 q.2) := by
  rw [spaceGeneralizedCauchyKernel, spaceCauchyKernel, mul_one, cauchyConst_three,
    euclideanNorm_euclideanSpaceEquiv]
  norm_num

/-- **`c_p = −κ(C_p)e₃`** for a vector-valued `P_p = P₁e₁ + P₂e₂`, `C_p` the CK model's kernel. -/
theorem spaceGeneralizedCauchyKernel_eq {p : ℕ} (P : Fin 2 → EuclideanPoint 2 → ℝ)
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceGeneralizedCauchyKernel p
        (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) q =
      -(spaceEven (ckGeneralizedCauchyKernel 2 p P euclideanCliffordGenerator q) * spaceGen 2) := by
  have hP : spaceEven (polyAt 2 P euclideanCliffordGenerator q.2) * spaceGen 2 =
      -planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 q.2) • planeGen k) := by
    simp only [polyAt, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
      spaceEven_gen_mul_spaceGen_two, planeGen, planeToSpace_gen, smul_neg, Finset.sum_neg_distrib]
  rw [ckGeneralizedCauchyKernel, map_smul, smul_mul_assoc, map_mul, mul_assoc, hP, map_sub, map_smul,
    map_one, vecAt, spaceEven_ι', ← planeToSpace_planeVec, spaceGeneralizedCauchyKernel,
    cauchyConst_three, mul_neg, smul_neg, neg_neg, sub_neg_eq_add,
    add_comm (q.1 • (1 : SigCliffordAlgebra 3 0))]
  norm_num

/-- `P_p(∂)δ` in `ℝ_{3,0}` [BDKD06c, §5.2]: `ℓ(P_p(∂)δ) = ∑ₖ ℓ(eₖ)Pₖ(∂)δ`. -/
def spacePolyDelta (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) : SpaceDist := fun ℓ =>
  ∑ k, (ℓ (spaceGen (Fin.castSucc k)) : ℂ) •
    polyDerivOp (EuclideanSpace ℝ (Fin 2)) (P k ∘ euclideanSpaceEquiv 2) p
      (TemperedDistribution.delta 0)

theorem polyDerivLeft_spaceOddDual (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ)
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    polyDerivLeft 2 P euclideanCliffordGenerator p (deltaFamily 2) (spaceOddDual ℓ) =
      spacePolyDelta p P ℓ := by
  simp only [polyDerivLeft, deltaFamily, spacePolyDelta, polyDerivOp_smul, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, mul_one, spaceOddDual_apply,
    spaceEven_gen_mul_spaceGen_two, map_neg, neg_neg]

/-- **The generalized Hilbert kernel `h_p = (2/a_{3,p})ē₃U*_{−2p−2,p}`** [BDKD06c, Proposition 5.5,
p. 15], `U*` of `ℝ_{2,0}`. -/
def spaceHilbertPFamily (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) : SpaceDist := fun ℓ =>
  (2 / (cauchyConst 3 p : ℂ)) • planeUStar p P (-2 * p - 2) (spaceBarE3Dual ℓ)

/-- **`h_p = −κ(H_p)e₃`**, `H_p` the CK model's generalized Hilbert kernel. -/
theorem hilbertPFamily_spaceOddDual {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    hilbertPFamily 2 p P euclideanCliffordGenerator (spaceOddDual ℓ) = spaceHilbertPFamily p P ℓ := by
  rw [hilbertPFamily, sphericalUStarCoord_spaceOddDual hP, spaceHilbertPFamily, smul_neg, ← neg_smul,
    neg_neg]
  congr 2
  push_cast; ring

/-- **[BDKD06c, Proposition 5.5], p. 15: `c_p(x, 0±) = ±½P_p(∂)δ + ½h_p`**, for a vector-valued
`P_p`, read through `ℓ`, on every Schwartz function. -/
theorem tendsto_spaceGeneralizedCauchyKernel {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    Tendsto (fun z : ℝ => ∫ x, (ℓ (spaceGeneralizedCauchyKernel p
        (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) (z, x)) : ℂ) * φ x)
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℂ) * spacePolyDelta p P ℓ φ + (1 / 2 : ℂ) * spaceHilbertPFamily p P ℓ φ)) ∧
    Tendsto (fun z : ℝ => ∫ x, (ℓ (spaceGeneralizedCauchyKernel p
        (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) (z, x)) : ℂ) * φ x)
      (𝓝[<] 0) (𝓝 (-((1 / 2 : ℂ) * spacePolyDelta p P ℓ φ) +
        (1 / 2 : ℂ) * spaceHilbertPFamily p P ℓ φ)) := by
  have h := hP.tendsto_ckGeneralizedCauchyKernel linearIndependent_euclideanCliffordGenerator two_pos
    (spaceOddDual ℓ) φ
  simp only [polyDerivLeft_spaceOddDual, hilbertPFamily_spaceOddDual hP, spaceOddDual_apply] at h
  simp only [spaceGeneralizedCauchyKernel_eq, map_neg]
  exact h

/-- **[BDKD06c, §5.2], p. 15: `F[h_p] = (2/a_{3,p})i^{−p−1}ē₃U*_{0,p}`.** -/
theorem fourier_spaceHilbertPFamily {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ}
    (hP : IsVectorMonogenicHomogeneous p P) (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    𝓕 (spaceHilbertPFamily p P ℓ) =
      ((2 / (cauchyConst 3 p : ℂ)) * Complex.I ^ (-(p : ℤ) - 1)) • planeUStar p P 0 (spaceBarE3Dual ℓ) := by
  rw [← hilbertPFamily_spaceOddDual hP, hP.fourier_hilbertPFamily
    linearIndependent_euclideanCliffordGenerator two_pos, sphericalUStarCoord_spaceOddDual hP,
    smul_neg, ← neg_smul]
  congr 1
  rw [show -(p : ℤ) - 1 = -((p + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast, ← inv_pow,
    Complex.inv_I]
  push_cast; ring

/-! ### `D_xc_p = P_p(∂)δ` in `ℝ³`: [BDKD06c, Proposition 5.3] -/

/-- **The transfer `Ψ : Cl_{0,3} → ℝ_{3,0}`**, `𝐠₀ ↦ e₃`, `𝐠₁ ↦ e₁`, `𝐠₂ ↦ e₂`: the relabeling
`𝐠ⱼ ↦ 𝐠_{σ(j)}`, `σ = (0 2 1)`, then `ψ = sigTransfer 3`. -/
def spaceTransfer : EuclideanCliffordAlgebra 3 →ₗ[ℝ] SigCliffordAlgebra 3 0 :=
  (sigTransfer 3).toLinearMap ∘ₗ (permCliffordHom (finRotate 3).symm).toLinearMap

/-- **`Ψ(𝐠ⱼa) = e_{σ(j)}Ψ(â)`.** -/
theorem spaceTransfer_gen_mul (j : Fin 3) (a : EuclideanCliffordAlgebra 3) :
    spaceTransfer (𝐠 j * a) = spaceGen ((finRotate 3).symm j) * spaceTransfer (involute a) := by
  simp only [spaceTransfer, LinearMap.coe_comp, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply,
    Function.comp_apply, map_mul, euclideanCliffordGenerator, permCliffordHom_ι_standardBasisVector,
    sigTransfer_gen_mul, involute_permCliffordHom]
  rfl

theorem spaceTransfer_one : spaceTransfer 1 = 1 := by
  simp [spaceTransfer]

theorem spaceTransfer_gen (j : Fin 3) : spaceTransfer (𝐠 j) = spaceGen ((finRotate 3).symm j) := by
  have h := spaceTransfer_gen_mul j 1
  rwa [mul_one, map_one, spaceTransfer_one, mul_one] at h

/-- `Ψ(−𝐠₀𝐠ⱼa) = e₃e_{σ(j)}Ψ(a)`: `D_x = ē₀∂` of `Cl_{0,3}` is `e₃∂̲` of `ℝ_{3,0}`. -/
theorem spaceTransfer_neg_gen_zero_mul (j : Fin 3) (a : EuclideanCliffordAlgebra 3) :
    spaceTransfer (-𝐠 0 * (𝐠 j * a)) =
      spaceGen 2 * spaceGen ((finRotate 3).symm j) * spaceTransfer a := by
  rw [neg_mul, map_neg, spaceTransfer_gen_mul, map_mul, euclideanCliffordGenerator, involute_ι,
    neg_mul, map_neg, ← euclideanCliffordGenerator, spaceTransfer_gen_mul, involute_involute,
    mul_neg,
    neg_neg, ← mul_assoc, show (finRotate 3).symm 0 = 2 by decide]

/-- An `ℝ_{3,0}`-valued tempered distribution on `ℝ³`, read through every linear functional, the
coordinates of a point in the order `(z, x, y)`. -/
abbrev SpaceTemperedDist := Module.Dual ℝ (SigCliffordAlgebra 3 0) → 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)

/-- A `Cl_{0,3}`-valued distribution read in `ℝ_{3,0}` through `Ψ`: `ℓ(ΨA) = (ℓ ∘ Ψ)(A)`. -/
def spaceOf (A : Module.Dual ℝ (EuclideanCliffordAlgebra 3) → 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ)) :
    SpaceTemperedDist :=
  fun ℓ => A (ℓ ∘ₗ spaceTransfer)

/-- **The Cauchy–Riemann operator `D_x = e₃∂̲`** [BDKD06c, §4, p. 11] on `ℝ_{3,0}`-valued tempered
distributions of `ℝ³`: `ℓ(D_xA) = ∂_z ℓ(A) + ∂ₓ ℓ(e₃e₁A) + ∂_y ℓ(e₃e₂A)`. -/
def spaceCauchyRiemannTempered (A : SpaceTemperedDist) : SpaceTemperedDist := fun ℓ =>
  ∑ j : Fin 3, ∂_{EuclideanSpace.single j (1 : ℝ)}
    (A (ℓ ∘ₗ LinearMap.mulLeft ℝ (spaceGen 2 * spaceGen ((finRotate 3).symm j))))

/-- **`D_xΨ(A) = Ψ(ē₀∂A)`.** -/
theorem spaceCauchyRiemannTempered_spaceOf
    (A : Module.Dual ℝ (EuclideanCliffordAlgebra 3) → 𝓢'(EuclideanSpace ℝ (Fin 3), ℂ))
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    spaceCauchyRiemannTempered (spaceOf A) ℓ =
      cliffordDiracLeft A (ℓ ∘ₗ spaceTransfer ∘ₗ LinearMap.mulLeft ℝ (-𝐠 0)) := by
  simp only [spaceCauchyRiemannTempered, spaceOf, cliffordDiracLeft]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  refine LinearMap.ext fun a => ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    spaceTransfer_neg_gen_zero_mul]

/-- **The generalized Cauchy kernel `c_p` of `ℝ³`** [BDKD06c, §5.2, p. 14], as a distribution:
`Ψ(C_p)`, `C_p = (1/a_{3,p}) x̄𝐠₀P_p(x)/|x|^{2p+3}` the kernel of [BDKD05bb, (5.6)]
(`generalizedCauchyFamily`) on `P_p = P₁𝐠₁ + P₂𝐠₂`, independent of `x₀ = z`; `Ψ(x̄𝐠₀P_p) =
(xe₃ + z)P_p`. -/
def spaceGeneralizedCauchyFamily (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) : SpaceTemperedDist :=
  spaceOf (generalizedCauchyFamily 2 p (fun k x => P k (Fin.tail x)) fun k => 𝐠 k.succ)

/-- `P_p(∂)δ` in `ℝ³` [BDKD06c, Proposition 5.3 (ii)]: `ℓ(P_p(∂)δ) = ∑ₖ ℓ(eₖ)Pₖ(∂ₓ, ∂_y)δ`. -/
def spacePolyDeltaThree (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ) : SpaceTemperedDist := fun ℓ =>
  ∑ k, (ℓ (spaceGen (Fin.castSucc k)) : ℂ) •
    polyDerivOp (EuclideanSpace ℝ (Fin 3)) (fun x => P k (Fin.tail (euclideanSpaceEquiv 3 x))) p
      (TemperedDistribution.delta 0)

/-- **[BDKD06c, Proposition 5.3 (ii)], p. 14: `D_xc_p = P_p(∂)δ`** in `ℝ³`, `D_x = e₃∂̲`
(`cauchyRiemann_generalizedCauchyFamily` read through `Ψ`). -/
theorem IsVectorMonogenicHomogeneous.spaceCauchyRiemannTempered_spaceGeneralizedCauchyFamily
    {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P) :
    spaceCauchyRiemannTempered (spaceGeneralizedCauchyFamily p P) = spacePolyDeltaThree p P := by
  have hP' : IsCliffordMonogenicHomogeneous p (fun k x => P k (Fin.tail x))
      (fun k : Fin 2 => 𝐠 k.succ) := by
    simpa only [cliffordShift_gen] using hP.comp_tail
  have hb : LinearIndependent ℝ fun k : Fin 2 => (𝐠 k.succ : EuclideanCliffordAlgebra 3) :=
    linearIndependent_euclideanCliffordGenerator.comp _ (Fin.succ_injective _)
  have h0 : ∀ k x, coordDeriv 0 (fun x => P k (Fin.tail x)) x = 0 := fun k x => by
    rw [coordDeriv_comp_tail (hP.differentiable k), Fin.cases_zero]
  have hσ : ∀ k : Fin 2, (finRotate 3).symm k.succ = k.castSucc := by decide
  funext ℓ
  rw [spaceGeneralizedCauchyFamily, spaceCauchyRiemannTempered_spaceOf]
  refine (hP'.cauchyRiemann_generalizedCauchyFamily hb h0 (ℓ ∘ₗ spaceTransfer)).trans ?_
  simp only [polyDerivLeft, deltaFamily, spacePolyDeltaThree, polyDerivOp_smul, LinearMap.coe_comp,
    Function.comp_apply, LinearMap.mulLeft_apply, mul_one]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show spaceTransfer (𝐠 k.succ) = spaceGen k.castSucc by rw [spaceTransfer_gen, hσ]]
  rfl

/-- **`c_p` is homogeneous of degree `−p − 2`** for `P_p` homogeneous of degree `p`. -/
theorem spaceGeneralizedCauchyKernel_smul {p : ℕ}
    {Pp : EuclideanSpace ℝ (Fin 2) → SigCliffordAlgebra 3 0}
    (hPp : ∀ (t : ℝ) x, Pp (t • x) = t ^ p • Pp x) {t : ℝ} (ht : 0 < t)
    (q : ℝ × EuclideanSpace ℝ (Fin 2)) :
    spaceGeneralizedCauchyKernel p Pp (t • q) =
      (t ^ (p + 2))⁻¹ • spaceGeneralizedCauchyKernel p Pp q := by
  have hb : (t • q).1 ^ 2 + ‖(t • q).2‖ ^ 2 = t ^ 2 * (q.1 ^ 2 + ‖q.2‖ ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul]
    ring
  have hr : (t ^ 2 * (q.1 ^ 2 + ‖q.2‖ ^ 2)) ^ (-(3 / 2 + p : ℝ)) =
      (t ^ (2 * p + 3))⁻¹ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ (-(3 / 2 + p : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast t 2,
      ← Real.rpow_mul ht.le, ← Real.rpow_natCast t (2 * p + 3), ← Real.rpow_neg ht.le]
    congr 2
    push_cast; ring
  have hv : planeVec (euclideanSpaceEquiv 2 (t • q).2) =
      t • planeVec (euclideanSpaceEquiv 2 q.2) := by
    simp only [Prod.smul_snd, planeVec]
    rw [map_smul (euclideanSpaceEquiv 2), ← map_smul (CliffordAlgebra.ι _)]
    congr 1
    rw [Prod.smul_mk, smul_zero]
  have hn : t • (planeToSpace (planeVec (euclideanSpaceEquiv 2 q.2)) * spaceGen 2) +
      (t • q.1) • (1 : SigCliffordAlgebra 3 0) =
      t • (planeToSpace (planeVec (euclideanSpaceEquiv 2 q.2)) * spaceGen 2 + q.1 • 1) := by
    rw [smul_add, smul_eq_mul, mul_smul]
  rw [spaceGeneralizedCauchyKernel, spaceGeneralizedCauchyKernel, hb, hr, hv, Prod.smul_snd,
    hPp, map_smul, Prod.smul_fst, smul_mul_assoc, hn, smul_mul_smul_comm, smul_smul, smul_smul]
  congr 1
  have ht0 : t ≠ 0 := ht.ne'
  field_simp
  ring

/-- **[BDKD06c, Proposition 5.3 (i)], p. 14: `lim_{|x̲|→∞} c_p(x̲) = 0`**, read through `ℓ`: `c_p` is
continuous off the origin and homogeneous of degree `−p − 2`. -/
theorem IsVectorMonogenicHomogeneous.tendsto_spaceGeneralizedCauchyKernel_cocompact {p : ℕ}
    {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ℓ (spaceGeneralizedCauchyKernel p
      (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) q))
      (cocompact _) (𝓝 0) := by
  set Pp : EuclideanSpace ℝ (Fin 2) → SigCliffordAlgebra 3 0 := fun x =>
    planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)
  set g : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := fun q => ℓ (spaceGeneralizedCauchyKernel p Pp q)
  have hPh : ∀ (t : ℝ) x, Pp (t • x) = t ^ p • Pp x := fun t x => by
    simp only [Pp, map_smul, hP.homogeneous, ← smul_smul, ← Finset.smul_sum, map_smul]
  have hg : ∀ t : ℝ, 0 < t → ∀ q, g (t • q) = (t ^ (p + 2))⁻¹ * g q := fun t ht q => by
    simp only [g, spaceGeneralizedCauchyKernel_smul hPh ht, map_smul, smul_eq_mul]
  -- `g` is continuous off the origin
  have hN : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
      ℓ ((planeToSpace (planeVec (euclideanSpaceEquiv 2 q.2)) * spaceGen 2 + q.1 • 1) * Pp q.2) := by
    have hc : ∀ k, Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        P k (euclideanSpaceEquiv 2 q.2) := fun k =>
      (hP.contDiff k).continuous.comp ((euclideanSpaceEquiv 2).continuous.comp continuous_snd)
    simp only [Pp, planeToSpace_planeVec, map_sum, map_smul, map_add, Finset.mul_sum, add_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_eq_mul]
    refine continuous_finsetSum _ fun k _ => ?_
    have h0 : ∀ i, Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) => euclideanSpaceEquiv 2 q.2 i :=
      fun i => (continuous_apply i).comp ((euclideanSpaceEquiv 2).continuous.comp continuous_snd)
    exact (((hc k).mul ((h0 0).mul continuous_const)).add ((hc k).mul ((h0 1).mul
      continuous_const))).add ((hc k).mul (continuous_fst.mul continuous_const))
  have hcont : ContinuousOn g {q | q ≠ 0} := by
    intro q (hq : q ≠ 0)
    have hpos : q.1 ^ 2 + ‖q.2‖ ^ 2 ≠ 0 := by
      intro h0
      have h1 : q.1 = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg ‖q.2‖]
      have h2 : ‖q.2‖ = 0 := by nlinarith [sq_nonneg q.1, sq_nonneg ‖q.2‖]
      exact hq (Prod.ext h1 (norm_eq_zero.1 h2))
    have hb : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (cauchyConst 3 p)⁻¹ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ (-(3 / 2 + (p : ℝ)))) q :=
      continuousAt_const.mul ((by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        q.1 ^ 2 + ‖q.2‖ ^ 2).continuousAt.rpow_const (Or.inl hpos))
    exact ((hb.mul hN.continuousAt).congr (Eventually.of_forall fun q => by
      simp only [Pi.mul_apply, g, spaceGeneralizedCauchyKernel, map_smul, smul_eq_mul])).continuousWithinAt
  -- a bound on the unit sphere
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : ℝ × EuclideanSpace ℝ (Fin 2)) 1).exists_bound_of_continuousOn
    (hcont.mono fun q hq h0 => by simp [h0] at hq)
  have hbound : ∀ q : ℝ × EuclideanSpace ℝ (Fin 2), q ≠ 0 → ‖g q‖ ≤ M * (‖q‖ ^ (p + 2))⁻¹ := by
    intro q hq
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
    have hu : ‖q‖⁻¹ • q ∈ Metric.sphere (0 : ℝ × EuclideanSpace ℝ (Fin 2)) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have e : g q = (‖q‖⁻¹ ^ (p + 2))⁻¹⁻¹ * ((‖q‖⁻¹ ^ (p + 2))⁻¹ * g q) := by
      rw [inv_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hn.ne')), one_mul]
    rw [e, ← hg _ (inv_pos.2 hn), norm_mul, inv_inv, norm_pow, norm_inv, norm_norm, inv_pow, mul_comm]
    gcongr
    exact hM _ hu
  -- `M|q|^{−p−2} → 0`
  have hlim : Tendsto (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => M * (‖q‖ ^ (p + 2))⁻¹)
      (cocompact _) (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : p + 2 ≠ 0)).comp
      tendsto_norm_cocompact_atTop)).const_mul M
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [(tendsto_norm_cocompact_atTop.eventually_gt_atTop 0)] with q hq
  exact hbound q (norm_pos_iff.1 hq)

/-- **[BDKD06c, Proposition 5.3 (i)], p. 14, as printed: "`c_p ∈ L₁^loc(ℝ³; ℝ₃)` for all `p ∈ ℕ`"
fails** (kept from [BDKD05bb, Proposition 5.1 (i)]): at `p = 1`, `P = x₂e₁ + x₁e₂`, `c₁` is
homogeneous of degree `−3` on `ℝ³ = ℝ × ℝ²` and `ℓ(c₁) ≠ 0` at `(z, x, y) = (0, 1, 0)`
(`not_locallyIntegrable_of_homogeneous`). -/
theorem not_forall_locallyIntegrable_spaceGeneralizedCauchyKernel_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      ∀ ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0),
        LocallyIntegrable (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => ℓ (spaceGeneralizedCauchyKernel p
          (fun x => planeToSpace (∑ k, P k (euclideanSpaceEquiv 2 x) • planeGen k)) q)) volume := by
  intro h
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  set Pp : EuclideanSpace ℝ (Fin 2) → SigCliffordAlgebra 3 0 := fun x =>
    planeToSpace (∑ k, gradientProductPlane k (euclideanSpaceEquiv 2 x) • planeGen k)
  have hPp : ∀ x, Pp x = (euclideanSpaceEquiv 2 x) 1 • spaceGen 0 +
      (euclideanSpaceEquiv 2 x) 0 • spaceGen 1 := fun x => by
    simp [Pp, gradientProductPlane, Fin.sum_univ_two, planeGen, planeToSpace_gen]
  set x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  set q₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, x₀)
  have hx₀ : euclideanSpaceEquiv 2 x₀ = ![1, 0] := by
    ext i; fin_cases i <;> simp [x₀, euclideanSpaceEquiv]
  have hv : spaceGeneralizedCauchyKernel 1 Pp q₀ =
      (cauchyConst 3 1)⁻¹ • (spaceGen 0 * spaceGen 2 * spaceGen 1) := by
    rw [spaceGeneralizedCauchyKernel, hPp, hx₀, planeToSpace_planeVec]
    simp [q₀, x₀]
  have hu : ∀ j, IsUnit (spaceGen j) := fun j =>
    ⟨⟨spaceGen j, spaceGen j, spaceGen_mul_self j, spaceGen_mul_self j⟩, rfl⟩
  have hunit : IsUnit (spaceGen 0 * spaceGen 2 * spaceGen 1) := ((hu 0).mul (hu 2)).mul (hu 1)
  have ha : cauchyConst 3 1 ≠ 0 := cauchyConst_ne_zero (by norm_num) 1
  have hne : spaceGeneralizedCauchyKernel 1 Pp q₀ ≠ 0 := by
    rw [hv]
    exact smul_ne_zero (inv_ne_zero ha) hunit.ne_zero
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℝ hne
  have hl : LocallyIntegrable (fun q => ℓ (spaceGeneralizedCauchyKernel 1 Pp q)) volume :=
    h 1 gradientProductPlane hP ℓ
  have hPh : ∀ (t : ℝ) x, Pp (t • x) = t ^ 1 • Pp x := fun t x => by
    rw [hPp, hPp, map_smul]
    simp [smul_add, smul_smul]
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  refine not_locallyIntegrable_of_homogeneous volume (x₀ := q₀) ?_ ?_ ?_ hℓ hl
  · intro t ht q _
    have hfin : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) = 1 + 2 := by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_self]
    rw [hfin, spaceGeneralizedCauchyKernel_smul hPh ht, map_smul, smul_eq_mul]
  · simp [q₀, x₀]
  · have hcont : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        ℓ ((planeToSpace (planeVec (euclideanSpaceEquiv 2 q.2)) * spaceGen 2 + q.1 • 1) *
          Pp q.2) := by
      simp only [hPp, planeToSpace_planeVec, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        map_add, map_smul, smul_eq_mul, one_mul]
      fun_prop
    have hb : ContinuousAt (fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        (cauchyConst 3 1)⁻¹ * (q.1 ^ 2 + ‖q.2‖ ^ 2) ^ (-(3 / 2 + ((1 : ℕ) : ℝ)))) q₀ :=
      continuousAt_const.mul ((by fun_prop : Continuous fun q : ℝ × EuclideanSpace ℝ (Fin 2) =>
        q.1 ^ 2 + ‖q.2‖ ^ 2).continuousAt.rpow_const (Or.inl (by simp [q₀, x₀])))
    exact (hb.mul hcont.continuousAt).congr (Filter.Eventually.of_forall fun q => by
      simp only [Pi.mul_apply, spaceGeneralizedCauchyKernel, map_smul, smul_eq_mul])

/-! ### `𝓗_p` on Sobolev spaces: [BDKD06c, §5.2, Proposition 5.6] -/

/-- **The `ℝ_{3,0}`-valued distribution `f = ∑_A f_A e_A` of `ℝ²`** with coordinates `u A = f_A`. -/
abbrev spaceOfCoords (u : Finset (Fin 3) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)) : SpaceDist :=
  basisOfCoords (sigCliffordBasis 3 0) u

/-- **`W = A ∗ B` for `ℝ_{3,0}`-valued tempered distributions of `ℝ²`**, coordinatewise in the basis
`e_A`: `ℓ(W) = ∑_{A,B} ℓ(e_Ae_B) A_A ∗ B_B`. -/
abbrev IsSpaceConvolution (A B W : SpaceDist) : Prop :=
  IsBasisConvolution (sigCliffordBasis 3 0) A B W

/-- **`g ∈ H²(ℝ³₊; ℝ₃)`** read on the boundary, as (5.32) of [BDKD05bb]: (C1) every `ℓ(g)` is an
`L²` function of `ℝ²`, (C2) `𝓗[g] = g`, `𝓗 = h ∗` the Hilbert transform of [BDKD06c, §4],
`h = (1/2π)U*_{−2,0}e₃`, a genuine convolution in the basis `e_A` of `ℝ_{3,0}`. -/
abbrev IsSpaceHardyBoundary (G : SpaceDist) : Prop :=
  IsBasisHardyBoundary (sigCliffordBasis 3 0) spaceHilbertFamily G

/-- `F[h] = iκ(ω)`, `κ(ω) = −ωe₃`, `ω = ξ/|ξ|`. -/
theorem isFunctionDist_fourier_spaceHilbertFamily_spaceEven
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    IsFunctionDist (𝓕 (spaceHilbertFamily ℓ)) fun ξ =>
      Complex.I * (ℓ (spaceEven (unitVecAt 2 ξ)) : ℂ) := by
  refine (isFunctionDist_fourier_spaceHilbertFamily ℓ).congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [unitVecAt, map_smul, vecAt, spaceEven_ι', ← planeToSpace_planeVec, smul_neg, map_neg,
    map_smul, smul_eq_mul, Complex.cpow_neg_one]
  push_cast
  ring

/-- `P_p(ξ) = ∑ₖ Pₖ(ξ)eₖ` in `ℝ_{3,0}` is `−κ(P_p(ξ))e₃`, `P_p(ξ)` of `Cl_{0,2}`. -/
theorem polyAt_spaceGen (P : Fin 2 → EuclideanPoint 2 → ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    polyAt 2 P (fun k => spaceGen (Fin.castSucc k)) ξ =
      -(spaceEven (polyAt 2 P 𝐠 ξ) * spaceGen 2) := by
  simp only [polyAt, map_sum, map_smul, Finset.sum_mul, smul_mul_assoc,
    spaceEven_gen_mul_spaceGen_two, smul_neg, Finset.sum_neg_distrib, neg_neg]

theorem dual_spaceHilbertPSymbol (P : Fin 2 → EuclideanPoint 2 → ℝ)
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ℓ (-(spaceEven (hilbertPSymbol 2 P 𝐠 ξ) * spaceGen 2)) =
      spaceOddDual ℓ (hilbertPSymbol 2 P 𝐠 ξ) := by
  rw [spaceOddDual_apply, map_neg]

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

/-- **`F[h_p] = i(2πi)ᵖ(−κ(ωP_p(ξ))e₃)`**, `ωP_p(ξ)` of `Cl_{0,2}`. -/
theorem isFunctionDist_fourier_spaceHilbertPFamily_symbol
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    IsFunctionDist (𝓕 (spaceHilbertPFamily p P ℓ)) fun ξ =>
      Complex.I * (2 * Real.pi * Complex.I) ^ p *
        (ℓ (-(spaceEven (hilbertPSymbol 2 P 𝐠 ξ) * spaceGen 2)) : ℂ) := by
  rw [← hilbertPFamily_spaceOddDual hP]
  simpa only [dual_spaceHilbertPSymbol P] using
    hP.isFunctionDist_fourier_hilbertPFamily_symbol linearIndependent_euclideanCliffordGenerator
      two_pos (spaceOddDual ℓ)

theorem measurable_dual_spaceHilbertPSymbol (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    Measurable fun ξ => ℓ (-(spaceEven (hilbertPSymbol 2 P 𝐠 ξ) * spaceGen 2)) := by
  simpa only [dual_spaceHilbertPSymbol P] using
    hP.measurable_dual_hilbertPSymbol linearIndependent_euclideanCliffordGenerator (spaceOddDual ℓ)

theorem exists_abs_dual_spaceHilbertPSymbol_le (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    ∃ C, 0 ≤ C ∧ ∀ ξ, |ℓ (-(spaceEven (hilbertPSymbol 2 P 𝐠 ξ) * spaceGen 2))| ≤ C * ‖ξ‖ ^ p := by
  simpa only [dual_spaceHilbertPSymbol P] using
    hP.exists_abs_dual_hilbertPSymbol_le linearIndependent_euclideanCliffordGenerator
      (spaceOddDual ℓ)

/-- **[BDKD06c, §5.2], p. 15: `𝓗_p : W₂ⁿ → W₂^{n−p}` is bounded**, `n ≥ p`, for `ℝ_{3,0}`-valued
`f`: the symbol of `h_p` is a polynomial of degree `p` times the bounded `iκ(ω)`. -/
theorem spaceHilbertPFamily_conv_sobolev_bound {s : ℝ} (hps : (p : ℝ) ≤ s)
    (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) :
    ∃ C, 0 ≤ C ∧ ∀ (u : Finset (Fin 3) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ))
      (û : Finset (Fin 3) → EuclideanSpace ℝ (Fin 2) → ℂ),
      (∀ J, IsFunctionDist (𝓕 (u J)) (û J)) →
      (∀ J, MemLp (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2) →
      ∃ W : SpaceDist, IsSpaceConvolution (spaceHilbertPFamily p P) (spaceOfCoords u) W ∧
        (∀ ℓ', TemperedDistribution.MemSobolev (s - p) 2 (W ℓ')) ∧
        ∃ ŵ : EuclideanSpace ℝ (Fin 2) → ℂ, IsFunctionDist (𝓕 (W ℓ)) ŵ ∧
          eLpNorm (fun ξ => (sobolevWeight (s - p) ξ : ℂ) * ŵ ξ) 2 ≤
            ENNReal.ofReal C * ∑ J, eLpNorm (fun ξ => (sobolevWeight s ξ : ℂ) * û J ξ) 2 :=
  basisConvolution_sobolev_bound hP.measurable_dual_spaceHilbertPSymbol
    hP.exists_abs_dual_spaceHilbertPSymbol_le hP.isFunctionDist_fourier_spaceHilbertPFamily_symbol
    hps ℓ

/-- **[BDKD06c, Proposition 5.6], p. 15**: for `f ∈ W₂ˢ(ℝ²; ℝ₃)`, `s ≥ p`, the boundary value
`½P_p(∂)f + ½𝓗_p[f]` of the generalized Cauchy transform, `𝓗_p[f] = h_p ∗ f` a genuine convolution,
lies in `H²`: square integrable and fixed by `𝓗 = h ∗`, its symbol
`½(1 + iκ(ω))(2πi)ᵖP_p(ξ)𝓕f`, `(iκ(ω))² = 1`. -/
theorem spaceHilbertPFamily_conv_mem_hardy {s : ℝ} (hps : (p : ℝ) ≤ s)
    {u : Finset (Fin 3) → 𝓢'(EuclideanSpace ℝ (Fin 2), ℂ)} (hu : IsCoordSobolev 2 s u) :
    ∃ W : SpaceDist, IsSpaceConvolution (spaceHilbertPFamily p P) (spaceOfCoords u) W ∧
      IsSpaceHardyBoundary fun ℓ =>
        (1 / 2 : ℂ) • polyDerivLeft 2 P (fun k => spaceGen (Fin.castSucc k)) p (spaceOfCoords u) ℓ +
          (1 / 2 : ℂ) • W ℓ := by
  have hb := linearIndependent_euclideanCliffordGenerator (m := 2)
  choose û hû hL using fun J => memSobolev_two_iff.1 (hu J)
  have eS : ∀ (ℓ : Module.Dual ℝ (SigCliffordAlgebra 3 0)) ξ,
      ℓ (polyAt 2 P (fun k => spaceGen (Fin.castSucc k)) ξ) =
        spaceOddDual ℓ (polyAt 2 P 𝐠 ξ * 1) := by
    intro ℓ ξ
    rw [polyAt_spaceGen, mul_one, spaceOddDual_apply, map_neg]
  refine isBasisHardyBoundary_of_symbol hP.measurable_dual_spaceHilbertPSymbol
    hP.exists_abs_dual_spaceHilbertPSymbol_le isFunctionDist_fourier_spaceHilbertFamily_spaceEven
    (fun ℓ => measurable_dual_unitVecAt (ℓ ∘ₗ spaceEven.toLinearMap))
    (fun ℓ => exists_abs_dual_unitVecAt_le (ℓ ∘ₗ spaceEven.toLinearMap))
    hP.isFunctionDist_fourier_spaceHilbertPFamily_symbol
    (fun ℓ => by simpa only [eS] using hP.measurable_dual_polyAt_mul (spaceOddDual ℓ) 1)
    (fun ℓ => by simpa only [eS] using hP.exists_abs_dual_polyAt_mul_le (spaceOddDual ℓ) 1)
    (fun ξ => ?_) ?_ hps hû hL
    (isFunctionDist_fourier_polyDerivLeft_basisOfCoords _ p
      (fun k => (hP.isSolidHarmonic_coord hb k).hasTemperateGrowth_ofReal) hû)
  · rw [polyAt_spaceGen, mul_neg, ← mul_assoc, ← map_mul, unitVecAt_mul_polyAt]
  · have : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
      Module.nontrivial_of_finrank_pos (R := ℝ) (by simp)
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
    rw [polyAt_spaceGen, mul_neg, ← mul_assoc, ← map_mul, unitVecAt_mul_hilbertPSymbol _ _ hξ,
      map_neg, neg_mul]

end IsVectorMonogenicHomogeneous

/-! ### `h_p` as a Dirac derivative: [BDKD06c, Remark 5.8] -/

theorem spaceOddDual_surjective : Function.Surjective spaceOddDual := by
  intro L
  have hinj : Function.Injective (LinearMap.mulRight ℝ (spaceGen 2) ∘ₗ spaceEven.toLinearMap) :=
    fun a b h => spaceEven_injective (by
      have h' := congrArg (· * spaceGen 2) h
      simpa only [LinearMap.coe_comp, Function.comp_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply, mul_assoc, spaceGen_mul_self, mul_one] using h')
  obtain ⟨ℓ, hℓ⟩ := LinearMap.dualMap_surjective_of_injective hinj (-L)
  have e : ℓ ∘ₗ LinearMap.mulRight ℝ (spaceGen 2) ∘ₗ spaceEven.toLinearMap = -L := hℓ
  exact ⟨ℓ, by rw [spaceOddDual, e, neg_neg]⟩

/-- **[BDKD06c, Remark 5.8], p. 16**, the constants corrected: `h_p = ē₃c∂ᵖT_{−p−2,p}` for odd `p`,
`h_p = ē₃c∂ᵖU_{−p−2,p}` for even `p`, with `c = (−1)^{⌊p/2⌋}Γ((2 + p)/2)/(πΓ(p/2))`, resp.
`(−1)^{p/2}Γ((3 + p)/2)/(πΓ((p + 1)/2))`: `ℓ(h_p) = ℓ(ē₃ ·)(c∂ᵖT)`. -/
theorem IsVectorMonogenicHomogeneous.spaceHilbertPFamily_eq_iterate {p : ℕ}
    {P : Fin 2 → EuclideanPoint 2 → ℝ} (hP : IsVectorMonogenicHomogeneous p P) :
    (Odd p → spaceHilbertPFamily p P = fun ℓ =>
      (((-1) ^ (p / 2) * (Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) /
          (Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2))) : ℝ) : ℂ) •
        planeDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
            planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) ∧
    (Even p → spaceHilbertPFamily p P = fun ℓ =>
      (((-1) ^ (p / 2) * (Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) /
          (Real.pi ^ (((2 : ℕ) : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2))) : ℝ) : ℂ) •
        planeDiracLeft^[p] (fun ℓ =>
          ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
            planeUStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) :=
  ⟨fun hp => funext fun ℓ => congrFun (hP.planeUStar_eq_iterate_planeTStar hp) (spaceBarE3Dual ℓ),
    fun hp => funext fun ℓ => congrFun (hP.planeUStar_eq_iterate_planeUStar hp) (spaceBarE3Dual ℓ)⟩

/-- **The printed constants of [BDKD06c, Remark 5.8], p. 16 fail** (kept from [BDKD05bb,
Remark 5.6]):
`h_p = ē₃(−1/(2^{(p+1)/2}(p − 2)!!) Γ((p + 2)/2)/Γ((2p + 3)/2)) ∂ᵖT_{−p−2,p}` for odd `p` (and the
even form) is false at `p = 1`, `P = (x₂, x₁)`: the true constant is `1/(2π)`
(`spaceHilbertPFamily_eq_iterate`), the printed one `−1/3`, and `h₁ ≠ 0`. -/
theorem not_forall_spaceHilbertPFamily_eq_iterate_printed :
    ¬ ∀ (p : ℕ) (P : Fin 2 → EuclideanPoint 2 → ℝ), IsVectorMonogenicHomogeneous p P →
      (Odd p → spaceHilbertPFamily p P = fun ℓ =>
        ((-(1 / (2 ^ ((p + 1) / 2) * ((p - 2).doubleFactorial : ℝ))) *
            (Real.Gamma ((((2 : ℕ) : ℝ) + p) / 2) /
              Real.Gamma ((((2 : ℕ) : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          planeDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma ((p : ℝ) / 2) / Real.pi ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
              planeTStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) ∧
      (Even p → spaceHilbertPFamily p P = fun ℓ =>
        (((1 / (2 ^ (p / 2) * ((p - 1).doubleFactorial : ℝ))) *
            (Real.Gamma ((((2 : ℕ) : ℝ) + p + 1) / 2) /
              Real.Gamma ((((2 : ℕ) : ℝ) + 2 * p + 1) / 2)) : ℝ) : ℂ) •
          planeDiracLeft^[p] (fun ℓ =>
            ((Real.Gamma (((p : ℝ) + 1) / 2) / Real.pi ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
              planeUStar p P (-((2 : ℕ) : ℂ) - p) ℓ) (spaceBarE3Dual ℓ)) := by
  intro h
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  have h1 := (h 1 gradientProductPlane hP).1 odd_one
  have h2 := hP.spaceHilbertPFamily_eq_iterate.1 odd_one
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, spaceHilbertPFamily 1 gradientProductPlane ℓ ≠ 0 := by
    obtain ⟨L, hL⟩ := exists_hilbertPFamily_gradientProductPlane_ne_zero
    obtain ⟨ℓ, rfl⟩ := spaceOddDual_surjective L
    exact ⟨ℓ, by rwa [← hilbertPFamily_spaceOddDual hP]⟩
  have e1 := congrFun h1 ℓ
  have e2 := congrFun h2 ℓ
  set X := planeDiracLeft^[1] (fun ℓ =>
    ((Real.Gamma (((1 : ℕ) : ℝ) / 2) / Real.pi ^ (((1 : ℕ) : ℝ) / 2) : ℝ) : ℂ) •
      planeTStar 1 gradientProductPlane (-((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) ℓ) (spaceBarE3Dual ℓ)
  have hX : X ≠ 0 := fun hX => hℓ (by rw [e2, hX]; ext φ; simp)
  have hc := Complex.ofReal_injective (smul_left_injective ℂ hX (e1.symm.trans e2))
  have h32 : Real.Gamma (3 / 2) = 1 / 2 * Real.Gamma (1 / 2) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have h52 : Real.Gamma (5 / 2) = 3 / 2 * Real.Gamma (3 / 2) := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)]
  have hg := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  norm_num at hc
  rw [h52, h32] at hc
  field_simp at hc
  nlinarith [Real.pi_pos]

end CliffordAnalysis
