/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Bergman.Projection
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# The Bergman space as a right Clifford module

[BDS82, 24.2, 24.10, pp. 185–188]: the source works with `ML²(B(0,1))` as a unitary right Hilbert
`A`-module, with the Clifford-valued inner product `(f, g) = ∫ f̄ g`, and writes the reproducing
property as `f(t) = (B(·, t), f)`. Right multiplication by `a ∈ Cl_{0,n}` acts on `L²(B(0,1); Cl_{0,n})`
and preserves the Bergman space. The Clifford-valued inner product is read coordinatewise through
real inner products: its `T`-th coordinate is `⟨F e_T, G⟩`, which is `∫ [(F e_T)‾ G]₀ = ∫ (F̄ G)_T`
(`euclideanCliffordCoordinateEquiv_cliffordConj_mul_apply`), and its scalar part is the real inner
product. The reproducing formula then takes the source's form.

## Main results

* `ballRightMul`, `ballRightMul_mem_bergmanSpace` — right multiplication, preserving `ML²(B(0,1))`.
* `cliffordInnerBall`, `cliffordScalarCoord_cliffordInnerBall` — the `Cl_{0,n}`-valued inner product,
  with scalar part the real one.
* `exists_cliffordCoordinatesL2_eq_cliffordInnerBall` — **`g(t) = (K_t, F)`**, `n ≥ 3`.
* `eq_of_cliffordCoordinatesL2_eq_cliffordInnerBall` — the reproducing kernel is unique.
* `euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral`, `cliffordInnerBall_ballRightMul_right`,
  `cliffordInnerBall_ballRightMul_left`, `cliffordInnerBall_comm` — `(F, G) = ∫ F̄ G`, right
  `Cl_{0,n}`-linear and Hermitian.
* `norm_cliffordInnerBall_le` — the Clifford-valued Cauchy–Schwarz inequality.
* `secondCountableTopology_bergmanSpace` — the Bergman space is separable.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Right multiplication by `a`, on Euclidean coordinates. -/
def rightMulEuclid (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    EuclideanSpace ℝ (Finset (Fin n)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin n)) :=
  (cliffordCoordinatesEuclideanEquiv n).toContinuousLinearMap.comp
    ((cliffordCoordinateMap (LinearMap.mulRight ℝ a)).comp
      (cliffordCoordinatesEuclideanEquiv n).symm.toContinuousLinearMap)

theorem rightMulEuclid_apply (a b : EuclideanCliffordAlgebra n) :
    rightMulEuclid n a (cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n b)) =
      cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n (b * a)) := by
  simp [rightMulEuclid]

/-- **Right multiplication by `a ∈ Cl_{0,n}` on `L²(B(0,1); Cl_{0,n})`**. -/
def ballRightMul (n : ℕ) (a : EuclideanCliffordAlgebra n) : CliffordUnitBallL2 n →L[ℝ] CliffordUnitBallL2 n :=
  (rightMulEuclid n a).compLpL 2 (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin n)) 1))

theorem ballRightMul_ae_eq (a : EuclideanCliffordAlgebra n) (F : CliffordUnitBallL2 n) :
    (ballRightMul n a F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      fun y => rightMulEuclid n a (F y) :=
  (rightMulEuclid n a).coeFn_compLpL F

/-- On a class represented by `g`, right multiplication is represented by `g a`. -/
theorem ballRightMul_ae_eq_ballCoordinates (a : EuclideanCliffordAlgebra n) {F : CliffordUnitBallL2 n}
    {g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates g) :
    (ballRightMul n a F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates fun x => g x * a := by
  filter_upwards [ballRightMul_ae_eq a F, hF] with y h₁ h₂
  rw [h₁, h₂]
  simp only [ballCoordinates, cliffordCoordinatesL2, cliffordCoordinates_apply, rightMulEuclid_apply]

/-- **The Bergman space is a right `Cl_{0,n}`-module** [BDS82, 24.5, 29.7.1]: `g` monogenic makes
`g a` monogenic (`smoothDirac_mul_const_apply`). -/
theorem ballRightMul_mem_bergmanSpace (a : EuclideanCliffordAlgebra n) {F : CliffordUnitBallL2 n}
    (hF : F ∈ bergmanSpace n) : ballRightMul n a F ∈ bergmanSpace n := by
  obtain ⟨g, ⟨hg, hD⟩, hFg⟩ := hF
  refine ⟨fun x => g x * a, ⟨?_, fun y hy => ?_⟩, ballRightMul_ae_eq_ballCoordinates a hFg⟩
  · have hcoord : cliffordCoordinates (fun x => g x * a) =
        cliffordCoordinateMap (LinearMap.mulRight ℝ a) ∘ cliffordCoordinates g := by
      funext y
      simp [cliffordCoordinates_apply, cliffordCoordinateMap_apply]
    unfold CliffordContDiffOn
    rw [hcoord]
    exact (cliffordCoordinateMap (LinearMap.mulRight ℝ a)).contDiff.comp_contDiffOn hg
  · have hd : DifferentiableAt ℝ (cliffordCoordinates g) y :=
      (hg.differentiableOn (by norm_num)).differentiableAt (isOpen_unitBallPoint.mem_nhds hy)
    rw [smoothDirac_mul_const_apply hd, hD hy, Pi.zero_apply, zero_mul]

/-- Right multiplication by `1` is the identity. -/
theorem ballRightMul_one (F : CliffordUnitBallL2 n) : ballRightMul n 1 F = F := by
  refine Lp.ext ?_
  filter_upwards [ballRightMul_ae_eq 1 F] with y hy
  rw [hy]
  have h := rightMulEuclid_apply (n := n) 1 ((euclideanCliffordCoordinateEquiv n).symm
    ((cliffordCoordinatesEuclideanEquiv n).symm (F y)))
  simpa using h

/-- **The `Cl_{0,n}`-valued inner product** `(F, G) = ∫_{B(0,1)} F̄ G` of `L²(B(0,1); Cl_{0,n})`
[BDS82, 24.2, p. 185], through its coordinates: the `T`-th is `⟨F e_T, G⟩`. -/
def cliffordInnerBall (F G : CliffordUnitBallL2 n) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm fun T =>
    inner ℝ (ballRightMul n (euclideanCliffordMonomial n T) F) G

theorem euclideanCliffordCoordinateEquiv_cliffordInnerBall (F G : CliffordUnitBallL2 n)
    (T : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (cliffordInnerBall F G) T =
      inner ℝ (ballRightMul n (euclideanCliffordMonomial n T) F) G := by
  simp [cliffordInnerBall]

/-- **The scalar part of the Clifford-valued inner product is the real one**: `[(F, G)]₀ = ⟨F, G⟩`. -/
theorem cliffordScalarCoord_cliffordInnerBall (F G : CliffordUnitBallL2 n) :
    cliffordScalarCoord n (cliffordInnerBall F G) = inner ℝ F G := by
  have h := euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord (cliffordInnerBall F G) ∅
  rw [euclideanCliffordMonomial_empty, cliffordConj_one, one_mul] at h
  rw [← h, euclideanCliffordCoordinateEquiv_cliffordInnerBall, euclideanCliffordMonomial_empty,
    ballRightMul_one]

/-- **The reproducing formula in the source's form** [BDS82, 24.10, p. 188], `n ≥ 3`: the class `K`
of `K_t = 𝔅_t‾` lies in the Bergman space, and for every `F ∈ ML²(B(0,1))` represented by `g`,
`g(sω₀) = (K, F)`, the `Cl_{0,n}`-valued inner product; each coordinate is
`exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply` and
`cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_mem_bergmanSpace`. -/
theorem exists_cliffordCoordinatesL2_eq_cliffordInnerBall (hn : 3 ≤ n) (ω₀ : unitSphere n)
    {M : ℕ → CliffordPolynomial n} (hM : ∀ k, M k ∈ homogeneousMonogenicSubmodule n k)
    (hMK : ∀ k ω, sphericalMonogenicKernel n k ω ω₀ = sphereRestrict n (M k) ω) {s : ℝ}
    (hs0 : 0 ≤ s) (hs : s < 1) :
    ∃ K ∈ bergmanSpace n,
      (K : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
        ballCoordinates (bergmanKernelMonogenic n M s) ∧
      ∀ {F : CliffordUnitBallL2 n} {g : EuclideanPoint n → EuclideanCliffordAlgebra n},
        CliffordContDiffOn 2 g (unitBallPoint n) → Set.EqOn (smoothDirac g) 0 (unitBallPoint n) →
        (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
          ballCoordinates g →
        cliffordCoordinatesL2 g (s • (ω₀ : 𝔼)) =
          euclideanCliffordCoordinateEquiv n (cliffordInnerBall K F) := by
  obtain ⟨K, hK, hKae, -⟩ :=
    exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply hn ω₀ hM hMK hs0 hs ∅
  have hK1 : (K : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      ballCoordinates (bergmanKernelMonogenic n M s) := by
    simpa [euclideanCliffordMonomial_empty] using hKae
  refine ⟨K, hK, hK1, fun {F g} hg hD hFg => ?_⟩
  rw [cliffordCoordinatesL2_eq_setIntegral_bergmanKernel_of_orthogonal hn (P := F)
    (by rw [sub_self]; exact Submodule.zero_mem _) hg hD hFg ω₀ hM hMK hs0 hs]
  funext T
  obtain ⟨Φ, -, hΦae, hint⟩ :=
    exists_mem_bergmanSpace_setIntegral_bergmanKernel_apply hn ω₀ hM hMK hs0 hs T
  rw [hint, euclideanCliffordCoordinateEquiv_cliffordInnerBall]
  congr 1
  refine Lp.ext ?_
  filter_upwards [hΦae, ballRightMul_ae_eq_ballCoordinates (euclideanCliffordMonomial n T) hK1]
    with y h₁ h₂
  rw [h₁, h₂]

/-- **An element of the Bergman space is determined by its Clifford inner products** with the Bergman
space: `(K₁ − K₂, K₁ − K₂)` has scalar part `‖K₁ − K₂‖²`. -/
theorem eq_of_cliffordInnerBall_eq {K₁ K₂ : CliffordUnitBallL2 n} (h₁ : K₁ ∈ bergmanSpace n)
    (h₂ : K₂ ∈ bergmanSpace n)
    (h : ∀ F ∈ bergmanSpace n, cliffordInnerBall K₁ F = cliffordInnerBall K₂ F) : K₁ = K₂ := by
  have hsub : K₁ - K₂ ∈ bergmanSpace n := Submodule.sub_mem _ h₁ h₂
  have h0 : inner ℝ (K₁ - K₂) (K₁ - K₂) = (0 : ℝ) := by
    rw [inner_sub_left, ← cliffordScalarCoord_cliffordInnerBall, ← cliffordScalarCoord_cliffordInnerBall,
      h _ hsub, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- **The reproducing kernel is unique** [BDS82, 24.4, p. 186]: two elements `K₁, K₂` of the Bergman
space with `g(t) = (Kᵢ, F)` for every `F` in it, represented by `g`, are equal. -/
theorem eq_of_cliffordCoordinatesL2_eq_cliffordInnerBall {t : 𝔼} {K₁ K₂ : CliffordUnitBallL2 n}
    (h₁ : K₁ ∈ bergmanSpace n) (h₂ : K₂ ∈ bergmanSpace n)
    (hK₁ : ∀ {F : CliffordUnitBallL2 n} {g : EuclideanPoint n → EuclideanCliffordAlgebra n},
        CliffordContDiffOn 2 g (unitBallPoint n) → Set.EqOn (smoothDirac g) 0 (unitBallPoint n) →
        (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
          ballCoordinates g →
        cliffordCoordinatesL2 g t = euclideanCliffordCoordinateEquiv n (cliffordInnerBall K₁ F))
    (hK₂ : ∀ {F : CliffordUnitBallL2 n} {g : EuclideanPoint n → EuclideanCliffordAlgebra n},
        CliffordContDiffOn 2 g (unitBallPoint n) → Set.EqOn (smoothDirac g) 0 (unitBallPoint n) →
        (F : 𝔼 → EuclideanSpace ℝ (Finset (Fin n))) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
          ballCoordinates g →
        cliffordCoordinatesL2 g t = euclideanCliffordCoordinateEquiv n (cliffordInnerBall K₂ F)) :
    K₁ = K₂ := by
  refine eq_of_cliffordInnerBall_eq h₁ h₂ fun F hF => ?_
  obtain ⟨g, ⟨hg, hD⟩, hFg⟩ := hF
  exact (euclideanCliffordCoordinateEquiv n).injective ((hK₁ hg hD hFg).symm.trans (hK₂ hg hD hFg))

/-- **The Bergman space is separable** [BDS82, 24.11, p. 188]: a subspace of `L²(B(0,1); Cl_{0,n})`,
which is second countable (mathlib's `Lp.SecondCountableTopology`, the Borel σ-algebra of `ℝⁿ` being
countably generated). -/
theorem secondCountableTopology_bergmanSpace : SecondCountableTopology (bergmanSpace n) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology (CliffordUnitBallL2 n) := Lp.SecondCountableTopology
  exact TopologicalSpace.Subtype.secondCountableTopology _

/-! ## The module axioms -/

/-- The Clifford value of a class at a point. -/
def ballCliffordValue (F : CliffordUnitBallL2 n) (y : 𝔼) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm (F y))

/-- `F̄ G` is integrable over the ball, coordinate `T` being `⟨F e_T, G⟩` a.e. -/
theorem integrable_cliffordConj_mul (F G : CliffordUnitBallL2 n) :
    Integrable (fun y => euclideanCliffordCoordinateEquiv n
      (cliffordConj (ballCliffordValue F y) * ballCliffordValue G y)) (volume.restrict (ball (0 : 𝔼) 1)) ∧
    ∀ T, (fun y => euclideanCliffordCoordinateEquiv n
      (cliffordConj (ballCliffordValue F y) * ballCliffordValue G y) T) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      fun y => inner ℝ ((ballRightMul n (euclideanCliffordMonomial n T) F : 𝔼 → _) y) (G y) := by
  have hae : ∀ T, (fun y => euclideanCliffordCoordinateEquiv n
      (cliffordConj (ballCliffordValue F y) * ballCliffordValue G y) T) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      fun y => inner ℝ ((ballRightMul n (euclideanCliffordMonomial n T) F : 𝔼 → _) y) (G y) := fun T => by
    filter_upwards [ballRightMul_ae_eq (euclideanCliffordMonomial n T) F] with y hy
    rw [hy, euclideanCliffordCoordinateEquiv_cliffordConj_mul_apply]
    have hF : F y = cliffordCoordinatesEuclideanEquiv n
        (euclideanCliffordCoordinateEquiv n (ballCliffordValue F y)) := by simp [ballCliffordValue]
    have hG : G y = cliffordCoordinatesEuclideanEquiv n
        (euclideanCliffordCoordinateEquiv n (ballCliffordValue G y)) := by simp [ballCliffordValue]
    rw [hG, hF, rightMulEuclid_apply]
  refine ⟨integrable_pi_iff.2 fun T => ?_, hae⟩
  exact (L2.integrable_inner (ballRightMul n (euclideanCliffordMonomial n T) F) G).congr (hae T).symm

/-- **`(F, G) = ∫_{B(0,1)} F̄ G`**, in coordinates [BDS82, 24.2, p. 185]. -/
theorem euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral (F G : CliffordUnitBallL2 n) :
    euclideanCliffordCoordinateEquiv n (cliffordInnerBall F G) =
      ∫ y in ball (0 : 𝔼) 1, euclideanCliffordCoordinateEquiv n
        (cliffordConj (ballCliffordValue F y) * ballCliffordValue G y) := by
  obtain ⟨hint, hae⟩ := integrable_cliffordConj_mul F G
  funext T
  rw [euclideanCliffordCoordinateEquiv_cliffordInnerBall, eval_integral (integrable_pi_iff.1 hint),
    L2.inner_def, integral_congr_ae (hae T)]

/-- The class `G a` has values `G(y) a` a.e. -/
theorem ballCliffordValue_ballRightMul (a : EuclideanCliffordAlgebra n) (G : CliffordUnitBallL2 n) :
    ballCliffordValue (ballRightMul n a G) =ᵐ[volume.restrict (ball (0 : 𝔼) 1)]
      fun y => ballCliffordValue G y * a := by
  filter_upwards [ballRightMul_ae_eq a G] with y hy
  have hG : G y = cliffordCoordinatesEuclideanEquiv n
      (euclideanCliffordCoordinateEquiv n (ballCliffordValue G y)) := by simp [ballCliffordValue]
  simp only [ballCliffordValue, hy]
  rw [hG, rightMulEuclid_apply]
  simp

/-- **Right `Cl_{0,n}`-linearity**: `(F, G a) = (F, G) a` [BDS82, 24.2, p. 185]. -/
theorem cliffordInnerBall_ballRightMul_right (a : EuclideanCliffordAlgebra n) (F G : CliffordUnitBallL2 n) :
    cliffordInnerBall F (ballRightMul n a G) = cliffordInnerBall F G * a := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [show cliffordInnerBall F G * a = LinearMap.mulRight ℝ a (cliffordInnerBall F G) from rfl,
    euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral,
    ← cliffordCoordinateMap_apply (LinearMap.mulRight ℝ a),
    euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral,
    ← (cliffordCoordinateMap (LinearMap.mulRight ℝ a)).integral_comp_comm
      (integrable_cliffordConj_mul F G).1]
  refine integral_congr_ae ?_
  filter_upwards [ballCliffordValue_ballRightMul a G] with y hy
  rw [hy, cliffordCoordinateMap_apply, LinearMap.mulRight_apply, mul_assoc]

/-- `(F a, G) = ā (F, G)`. -/
theorem cliffordInnerBall_ballRightMul_left (a : EuclideanCliffordAlgebra n) (F G : CliffordUnitBallL2 n) :
    cliffordInnerBall (ballRightMul n a F) G = cliffordConj a * cliffordInnerBall F G := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [show cliffordConj a * cliffordInnerBall F G =
      LinearMap.mulLeft ℝ (cliffordConj a) (cliffordInnerBall F G) from rfl,
    euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral,
    ← cliffordCoordinateMap_apply (LinearMap.mulLeft ℝ (cliffordConj a)),
    euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral,
    ← (cliffordCoordinateMap (LinearMap.mulLeft ℝ (cliffordConj a))).integral_comp_comm
      (integrable_cliffordConj_mul F G).1]
  refine integral_congr_ae ?_
  filter_upwards [ballCliffordValue_ballRightMul a F] with y hy
  rw [hy, cliffordCoordinateMap_apply, LinearMap.mulLeft_apply, cliffordConj_mul, mul_assoc]

/-- **Hermitian symmetry**: `(G, F) = (F, G)‾` [BDS82, 24.2, 7.1]. -/
theorem cliffordInnerBall_comm (F G : CliffordUnitBallL2 n) :
    cliffordInnerBall G F = cliffordConj (cliffordInnerBall F G) := by
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral,
    ← cliffordCoordinateMap_apply (cliffordConj (n := n)),
    euclideanCliffordCoordinateEquiv_cliffordInnerBall_eq_integral,
    ← (cliffordCoordinateMap (cliffordConj (n := n))).integral_comp_comm
      (integrable_cliffordConj_mul F G).1]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [cliffordCoordinateMap_apply, cliffordConj_mul, cliffordConj_cliffordConj]

/-- Right multiplication by `e_T` preserves the coordinate inner product: `e_T ē_T = 1` and the
scalar part is a trace. -/
theorem inner_rightMulEuclid_monomial (T : Finset (Fin n)) (v w : EuclideanSpace ℝ (Finset (Fin n))) :
    inner ℝ (rightMulEuclid n (euclideanCliffordMonomial n T) v)
      (rightMulEuclid n (euclideanCliffordMonomial n T) w) = inner ℝ v w := by
  obtain ⟨a, rfl⟩ : ∃ a, cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n a) = v :=
    ⟨(euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm v), by simp⟩
  obtain ⟨b, rfl⟩ : ∃ b, cliffordCoordinatesEuclideanEquiv n (euclideanCliffordCoordinateEquiv n b) = w :=
    ⟨(euclideanCliffordCoordinateEquiv n).symm ((cliffordCoordinatesEuclideanEquiv n).symm w), by simp⟩
  rw [rightMulEuclid_apply, rightMulEuclid_apply,
    inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv,
    inner_cliffordCoordinatesEuclideanEquiv_euclideanCliffordCoordinateEquiv, cliffordConj_mul,
    mul_assoc, cliffordScalarCoord_mul_comm, mul_assoc, mul_assoc,
    euclideanCliffordMonomial_mul_cliffordConj_self, mul_one]

/-- and on `L²(B(0,1))`. -/
theorem inner_ballRightMul_monomial (T : Finset (Fin n)) (F G : CliffordUnitBallL2 n) :
    inner ℝ (ballRightMul n (euclideanCliffordMonomial n T) F)
      (ballRightMul n (euclideanCliffordMonomial n T) G) = inner ℝ F G := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ballRightMul_ae_eq (euclideanCliffordMonomial n T) F,
    ballRightMul_ae_eq (euclideanCliffordMonomial n T) G] with y hF hG
  rw [hF, hG, inner_rightMulEuclid_monomial]

/-- `‖F e_T‖ = ‖F‖`. -/
theorem norm_ballRightMul_monomial (T : Finset (Fin n)) (F : CliffordUnitBallL2 n) :
    ‖ballRightMul n (euclideanCliffordMonomial n T) F‖ = ‖F‖ := by
  have h := inner_ballRightMul_monomial T F F
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- **The Clifford-valued Cauchy–Schwarz inequality** [BDS82, 24.3, p. 185; 7.1]: every coordinate of
`(F, G)` is at most `‖F‖ ‖G‖`, `|(F, G)_T| = |⟨F e_T, G⟩|`. -/
theorem norm_cliffordInnerBall_le (F G : CliffordUnitBallL2 n) :
    ‖euclideanCliffordCoordinateEquiv n (cliffordInnerBall F G)‖ ≤ ‖F‖ * ‖G‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun T => ?_
  rw [euclideanCliffordCoordinateEquiv_cliffordInnerBall, Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [norm_ballRightMul_monomial]

end CliffordAnalysis
