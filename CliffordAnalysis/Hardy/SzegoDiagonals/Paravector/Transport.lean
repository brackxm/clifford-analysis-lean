/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Paravector.Algebra

@[expose] public section

/-!
# Paravector coefficient isometry and analytic transport

The same oriented full-algebra embedding as in the preceding module
preserves the scalar part. This is checked on the eight ordered
monomial basis elements, then extended by real linearity. Together
with multiplication and conjugation preservation this gives an
isometry for the actual Euclidean coefficient norms.

The analytic partials of Cl(0,3)-valued functions on R^4 are defined
using their real coordinate Frechet derivatives. The fixed coefficient
embedding commutes with these derivatives. Consequently the actual
paravector Cauchy--Riemann operator vanishes exactly when its embedded
vector Dirac operator vanishes.

The boundary Hilbert space uses the original surface measure with
Cl(0,3) Euclidean coefficients. The induced map preserves the full
Clifford pairing, not only its real part. The remaining task is
surjectivity onto the even closed Hardy subspace and transport of the
reproducing column itself.
-/

noncomputable section

set_option maxRecDepth 4096

open Set MeasureTheory InnerProductSpace
open scoped Topology ContDiff
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorTransport

open ExistingPaperParavectorAlgebra ExistingPaperDiagonalForm

/-! ## Arbitrary-dimensional coefficient and differential transport -/

open scoped symmDiff

/-- The image of a source monomial is a scalar multiple of an ambient
monomial, and its support on the first n coordinates is precisely the
source support. The last coordinate accounts for parity. -/
theorem embedN_monomial_support (n : ℕ) (T : Finset (Fin n)) :
    ∃ c : ℝ, ∃ U : Finset (Fin (n+1)),
      paravectorEmbedN n (euclideanCliffordMonomial n T) =
        c • euclideanCliffordMonomial (n+1) U ∧
      ∀ j : Fin n, Fin.castSucc j ∈ U ↔ j ∈ T := by
  classical
  induction T using Finset.induction_on_min with
  | empty =>
    refine ⟨1,∅,?_,?_⟩
    · simp
    · intro j
      simp
  | insert i T hi ih =>
    have hiT : i ∉ T := fun h => lt_irrefl i (hi i h)
    obtain ⟨c,U,hU,hmem⟩ := ih
    rw [euclideanCliffordMonomial_insert_of_lt hi hiT,map_mul,
      paravectorEmbedN_generator,hU,mul_assoc,mul_smul_comm,mul_smul_comm]
    rw [gen_mul_euclideanCliffordMonomial,mul_smul_comm,
      gen_mul_euclideanCliffordMonomial,smul_smul,smul_smul]
    refine ⟨_,_,rfl,?_⟩
    intro j
    have hjlast := Fin.castSucc_ne_last j
    by_cases hji : j = i
    · subst j
      have hnot : Fin.castSucc i ∉ U := fun h => hiT ((hmem i).mp h)
      simp [Finset.mem_symmDiff,hjlast,hnot]
    · have hcast : Fin.castSucc j ≠ Fin.castSucc i := by
        intro h
        exact hji (Fin.ext (congrArg (fun k : Fin (n+1) => k.val) h))
      simp [Finset.mem_symmDiff,hjlast,hcast,hmem j,hji]

theorem scalarCoord_embedN_monomial (n : ℕ) (T : Finset (Fin n)) :
    cliffordScalarCoord (n+1) (paravectorEmbedN n (euclideanCliffordMonomial n T)) =
      cliffordScalarCoord n (euclideanCliffordMonomial n T) := by
  classical
  by_cases hT : T = ∅
  · subst T
    simp [cliffordScalarCoord_one]
  · obtain ⟨c,U,hU,hmem⟩ := embedN_monomial_support n T
    have hne : U ≠ ∅ := by
      intro he
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hi' := (hmem i).mpr hi
      simp [he] at hi'
    rw [hU,map_smul]
    simp [cliffordScalarCoord_euclideanCliffordMonomial,hne,hT]

theorem scalarCoord_embedN (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord (n+1) (paravectorEmbedN n a) = cliffordScalarCoord n a := by
  let c := euclideanCliffordCoordinateEquiv n a
  have ha : (∑ T : Finset (Fin n), c T • euclideanCliffordMonomial n T) = a :=
    sum_coord_smul_euclideanCliffordMonomial a
  calc
    _ = cliffordScalarCoord (n+1) (paravectorEmbedN n
        (∑ T : Finset (Fin n), c T • euclideanCliffordMonomial n T)) :=
      congrArg (fun z => cliffordScalarCoord (n+1) (paravectorEmbedN n z)) ha.symm
    _ = cliffordScalarCoord n (∑ T : Finset (Fin n), c T • euclideanCliffordMonomial n T) := by
      simp only [map_sum,map_smul,scalarCoord_embedN_monomial]
    _ = _ := congrArg (cliffordScalarCoord n) ha

/-- Euclidean coordinate space `ℝ^{𝒫(Fin n)}` of the Clifford algebra `ℝ_{0,n}`. -/
abbrev EN (n : ℕ) := EuclideanSpace ℝ (Finset (Fin n))

/-- The paravector embedding `ℝ_{0,n} → ℝ_{0,n+1}` read in Euclidean Clifford coordinates. -/
def paravectorE2MapN (n : ℕ) : EN n →L[ℝ] EN (n+1) :=
  LinearMap.toContinuousLinearMap
    ((cliffordEuclideanCoord (n+1)).toLinearMap ∘ₗ (paravectorEmbedN n).toLinearMap ∘ₗ
      (cliffordEuclideanCoord n).symm.toLinearMap)

theorem paravectorE2MapN_apply (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    paravectorE2MapN n (cliffordEuclideanCoord n a) =
      cliffordEuclideanCoord (n+1) (paravectorEmbedN n a) := by
  simp [paravectorE2MapN]

theorem paravectorE2MapN_inner (n : ℕ) (v z : EN n) :
    inner ℝ (paravectorE2MapN n v) (paravectorE2MapN n z) = inner ℝ v z := by
  obtain ⟨a,rfl⟩ := (cliffordEuclideanCoord n).surjective v
  obtain ⟨b,rfl⟩ := (cliffordEuclideanCoord n).surjective z
  rw [paravectorE2MapN_apply,paravectorE2MapN_apply,
    inner_cliffordEuclideanCoord,inner_cliffordEuclideanCoord,
    ← paravectorEmbedN_conj,← map_mul,scalarCoord_embedN]

/-- The paravector embedding in Euclidean Clifford coordinates, as a linear isometry. -/
def paravectorE2IsometryN (n : ℕ) : EN n →ₗᵢ[ℝ] EN (n+1) :=
  (paravectorE2MapN n).toLinearMap.isometryOfInner (paravectorE2MapN_inner n)

/-- Symbol identity with the last coordinate as the scalar direction. -/
theorem paravector_dirac_symbolN (n : ℕ) (p : Fin (n+1) → EuclideanCliffordAlgebra n) :
    paravectorEmbedN n (p (Fin.last n) + ∑ i : Fin n, gen n i * p (Fin.castSucc i)) =
      (-gen (n+1) (Fin.last n)) *
        (∑ i : Fin (n+1), gen (n+1) i * paravectorEmbedN n (p i)) := by
  rw [Fin.sum_univ_castSucc,mul_add,Finset.mul_sum,map_add,map_sum]
  simp only [map_mul,paravectorEmbedN_generator]
  have hlast : (-gen (n+1) (Fin.last n)) * gen (n+1) (Fin.last n) = 1 := by
    rw [neg_mul,gen_mul_gen_self,neg_neg]
  have hterm (i : Fin n) : (-gen (n+1) (Fin.last n)) * gen (n+1) (Fin.castSucc i) =
      gen (n+1) (Fin.castSucc i) * gen (n+1) (Fin.last n) := by
    rw [neg_mul,ι_standardBasisVector_mul_comm (Ne.symm (Fin.castSucc_ne_last i)),neg_neg]
  simp_rw [← mul_assoc,hlast,one_mul,hterm]
  exact add_comm _ _

/-- The paravector embedding `ℝ_{0,n} → ℝ_{0,n+1}` read in the finite Pi coordinate spaces. -/
def paravectorCoordMapN (n : ℕ) : EuclideanCliffordCoordinates n →L[ℝ]
    EuclideanCliffordCoordinates (n+1) :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv (n+1)).toLinearMap ∘ₗ (paravectorEmbedN n).toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

theorem paravectorCoordMap_applyN (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    (paravectorCoordMapN n) (euclideanCliffordCoordinateEquiv n a) =
      euclideanCliffordCoordinateEquiv (n+1) (paravectorEmbedN n a) := by
  simp [paravectorCoordMapN]

/-- The real coordinates of an `ℝ_{0,n}`-valued function on `ℝ^{n+1}`. -/
def paravectorCoordsN {n : ℕ} (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n+1) → EuclideanCliffordCoordinates n :=
  fun x => euclideanCliffordCoordinateEquiv n (f x)

/-- An `ℝ_{0,n}`-valued function on `ℝ^{n+1}` is smooth: its real coordinates are `C^∞`. -/
def ParavectorSmoothN {n : ℕ} (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n) : Prop :=
  ContDiff ℝ ∞ (paravectorCoordsN f)

/-- The partial derivative `∂_i f` of an `ℝ_{0,n}`-valued function on `ℝ^{n+1}`, taken
coordinatewise. -/
def paravectorPartialN {n : ℕ} (i : Fin (n+1)) (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n+1)) : EuclideanCliffordAlgebra n :=
  (euclideanCliffordCoordinateEquiv n).symm
    (fderiv ℝ (paravectorCoordsN f) x (standardBasisVector i))

theorem paravectorCoords_embedN {n : ℕ} (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun x => paravectorEmbedN n (f x)) =
      fun x => (paravectorCoordMapN n) (paravectorCoordsN f x) := by
  funext x
  exact (paravectorCoordMap_applyN n (f x)).symm

theorem paravectorSmooth_embedN {n : ℕ} {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n}
    (hf : ParavectorSmoothN f) : CliffordSmooth (fun x => paravectorEmbedN n (f x)) := by
  rw [cliffordSmooth_iff,paravectorCoords_embedN]
  exact (paravectorCoordMapN n).contDiff.comp hf

theorem smoothPartial_embedN {n : ℕ} {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n}
    (hf : ParavectorSmoothN f) (i : Fin (n+1)) (x : EuclideanPoint (n+1)) :
    smoothPartial i (fun y => paravectorEmbedN n (f y)) x =
      paravectorEmbedN n (paravectorPartialN i f x) := by
  have hd : DifferentiableAt ℝ (paravectorCoordsN f) x := hf.differentiable (by simp) x
  have hc := (paravectorCoordMapN n).hasFDerivAt.comp x hd.hasFDerivAt
  change HasFDerivAt (fun y => (paravectorCoordMapN n) (paravectorCoordsN f y))
    ((paravectorCoordMapN n).comp (fderiv ℝ (paravectorCoordsN f) x)) x at hc
  rw [← paravectorCoords_embedN f] at hc
  rw [smoothPartial_eq_fderiv i hc.differentiableAt]
  change (euclideanCliffordCoordinateEquiv (n+1)).symm
    (fderiv ℝ (cliffordCoordinates (fun y => paravectorEmbedN n (f y))) x
      (standardBasisVector i)) = _
  rw [hc.fderiv,ContinuousLinearMap.comp_apply]
  apply (euclideanCliffordCoordinateEquiv (n+1)).injective
  rw [LinearEquiv.apply_symm_apply,← paravectorCoordMap_applyN]
  simp only [paravectorPartialN,LinearEquiv.apply_symm_apply,standardBasisVector]

/-- The last ambient coordinate is the scalar direction. -/
def paravectorDiracN {n : ℕ} (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n) (x : EuclideanPoint (n+1)) : EuclideanCliffordAlgebra n :=
  paravectorPartialN (Fin.last n) f x +
    ∑ i : Fin n, gen n i * paravectorPartialN (Fin.castSucc i) f x

theorem paravectorDirac_embedN {n : ℕ} {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n}
    (hf : ParavectorSmoothN f) (x : EuclideanPoint (n+1)) :
    paravectorEmbedN n (paravectorDiracN f x) =
      (-gen (n+1) (Fin.last n)) * smoothDirac (fun y => paravectorEmbedN n (f y)) x := by
  rw [paravectorDiracN,paravector_dirac_symbolN n (fun i => paravectorPartialN i f x)]
  simp only [smoothDirac,smul_eq_mul,smoothPartial_embedN hf]

theorem paravectorDirac_zero_iffN {n : ℕ} {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n}
    (hf : ParavectorSmoothN f) (x : EuclideanPoint (n+1)) :
    paravectorDiracN f x = 0 ↔ smoothDirac (fun y => paravectorEmbedN n (f y)) x = 0 := by
  constructor
  · intro h
    have he := paravectorDirac_embedN hf x
    rw [h,map_zero] at he
    have hz := congrArg (gen (n+1) (Fin.last n) * ·) he.symm
    rw [← mul_assoc,mul_neg,gen_mul_gen_self,neg_neg,one_mul,mul_zero] at hz
    exact hz
  · intro h
    apply (paravectorEmbedN_injective n)
    rw [paravectorDirac_embedN hf x,h,mul_zero,map_zero]

/-- An `ℝ_{0,n}`-valued function on `ℝ^{n+1}` is paravector monogenic on `U`: smooth, with
vanishing paravector Cauchy–Riemann operator on `U`. -/
def ParavectorMonogenicOnN {n : ℕ} (U : Set (EuclideanPoint (n+1))) (f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n) : Prop :=
  ParavectorSmoothN f ∧ ∀ x ∈ U, paravectorDiracN f x = 0

/-- Forward transport of actual monogenic test functions. -/
theorem paravectorMonogenicOn_embedN {n : ℕ} (D : SmoothDomain (n+1))
    {f : EuclideanPoint (n+1) → EuclideanCliffordAlgebra n} (hf : ParavectorMonogenicOnN (domainInner D) f) :
    (fun y => paravectorEmbedN n (f y)) ∈ monogenicInner D := by
  refine ⟨paravectorSmooth_embedN hf.1,?_⟩
  intro x hx
  exact (paravectorDirac_zero_iffN hf.1 x).mp (hf.2 x hx)

/-- The boundary space `L²(∂Ω; ℝ_{0,n})` of a domain in `ℝ^{n+1}`, with Euclidean coefficients. -/
abbrev ParavectorBoundaryL2N {n : ℕ} (D : SmoothDomain (n+1)) :=
  Lp (EN n) 2 D.surfaceMeasure

/-- The paravector embedding applied pointwise, from `L²(∂Ω; ℝ_{0,n})` to `L²(∂Ω; ℝ_{0,n+1})`. -/
def paravectorBoundaryMapN {n : ℕ} (D : SmoothDomain (n+1)) :
    ParavectorBoundaryL2N D →L[ℝ] HypersurfaceL2 D :=
  (paravectorE2MapN n).compLpL 2 D.surfaceMeasure

theorem paravectorBoundaryMap_aeN {n : ℕ} (D : SmoothDomain (n+1)) (f : ParavectorBoundaryL2N D) :
    paravectorBoundaryMapN D f =ᵐ[D.surfaceMeasure]
      fun x => (paravectorE2MapN n) (f x) :=
  (paravectorE2MapN n).coeFn_compLpL f

theorem paravectorBoundaryMap_innerN {n : ℕ} (D : SmoothDomain (n+1))
    (f g : ParavectorBoundaryL2N D) :
    inner ℝ (paravectorBoundaryMapN D f) (paravectorBoundaryMapN D g) =
      inner ℝ f g := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [paravectorBoundaryMap_aeN D f,paravectorBoundaryMap_aeN D g] with x h₁ h₂
  rw [h₁,h₂,paravectorE2MapN_inner]

/-- Isometric inclusion of the full paravector
boundary coefficient space, without changing the boundary measure. -/
def paravectorBoundaryIsometryN {n : ℕ} (D : SmoothDomain (n+1)) :
    ParavectorBoundaryL2N D →ₗᵢ[ℝ] HypersurfaceL2 D :=
  (paravectorBoundaryMapN D).toLinearMap.isometryOfInner (paravectorBoundaryMap_innerN D)

/-- Independently defined Clifford-valued integral in Cl(0,n) on the
actual hypersurface; the integrand is integrable by Holder. -/
def paravectorBoundaryPairingN {n : ℕ} (D : SmoothDomain (n+1))
    (f g : ParavectorBoundaryL2N D) : EuclideanCliffordAlgebra n :=
  (cliffordEuclideanCoord n).symm
    (∫ x, cliffordMulE2 n (cliffordConjE2 n (f x)) (g x) ∂D.surfaceMeasure)

theorem integrable_paravectorPairingN {n : ℕ} (D : SmoothDomain (n+1))
    (f g : ParavectorBoundaryL2N D) :
    Integrable (fun x => cliffordMulE2 n (cliffordConjE2 n (f x)) (g x))
      D.surfaceMeasure :=
  integrable_bilin_of_memLp_two (f := fun x => cliffordConjE2 n (f x)) _
    ((cliffordConjE2 n).comp_memLp' (Lp.memLp f)) (Lp.memLp g)

/-- The complete Clifford-valued pairing is transported by the same
isometry. In particular no normalization of surface area is introduced. -/
theorem paravectorBoundaryPairing_embedN {n : ℕ} (D : SmoothDomain (n+1))
    (f g : ParavectorBoundaryL2N D) :
    paravectorEmbedN n (paravectorBoundaryPairingN D f g) =
      cliffordInnerL2 D (paravectorBoundaryMapN D f) (paravectorBoundaryMapN D g) := by
  apply (cliffordEuclideanCoord (n+1)).injective
  rw [← paravectorE2MapN_apply,paravectorBoundaryPairingN,
    LinearEquiv.apply_symm_apply,
    ← (paravectorE2MapN n).integral_comp_comm (integrable_paravectorPairingN D f g),
    cliffordInnerL2,LinearEquiv.apply_symm_apply]
  apply integral_congr_ae
  filter_upwards [paravectorBoundaryMap_aeN D f,paravectorBoundaryMap_aeN D g] with x h₁ h₂
  rw [h₁,h₂]
  obtain ⟨a,ha⟩ := (cliffordEuclideanCoord n).surjective (f x)
  obtain ⟨b,hb⟩ := (cliffordEuclideanCoord n).surjective (g x)
  simp only [← ha,← hb,cliffordConjE2_apply,cliffordMulE2_apply,
    paravectorE2MapN_apply,map_mul,paravectorEmbedN_conj]

/-! ## Rank-three specializations -/

/-- The product of two distinct embedded generators cancels the two
copies of the fourth generator, with positive sign. -/
theorem embedded_pair (i j : Fin 3) :
    paravectorEmbed (gen 3 i * gen 3 j) =
      gen 4 (Fin.castAdd 1 i) * gen 4 (Fin.castAdd 1 j) := by
  rw [paravectorEmbed_eq_N]
  exact embed_generator_pairN 3 i j

theorem embedded_monomial_singleton (i : Fin 3) :
    paravectorEmbed (euclideanCliffordMonomial 3 {i}) = euclideanCliffordMonomial 4 {Fin.castAdd 1 i,3} := by
  have hi : Fin.castAdd 1 i < (3 : Fin 4) := by
    change i.val < 3
    exact i.isLt
  rw [euclideanCliffordMonomial_singleton,paravectorEmbed_generator,
    euclideanCliffordMonomial_insert_of_lt
      (a := Fin.castAdd 1 i) (s := {(3 : Fin 4)})
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hi)
      (by simpa using ne_of_lt hi),
    euclideanCliffordMonomial_singleton]

theorem embedded_monomial_pair (i j : Fin 3) (hij : i < j) :
    paravectorEmbed (euclideanCliffordMonomial 3 {i,j}) = euclideanCliffordMonomial 4 {Fin.castAdd 1 i,Fin.castAdd 1 j} := by
  have hcast : Fin.castAdd 1 i < Fin.castAdd 1 j := hij
  rw [euclideanCliffordMonomial_insert_of_lt
    (a := i) (s := {j})
    (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hij)
    (by simpa using ne_of_lt hij),
    euclideanCliffordMonomial_singleton,embedded_pair,
    euclideanCliffordMonomial_insert_of_lt
      (a := Fin.castAdd 1 i) (s := {Fin.castAdd 1 j})
      (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hcast)
      (by simpa using ne_of_lt hcast),
    euclideanCliffordMonomial_singleton]

theorem monomial_three_volume : euclideanCliffordMonomial 3 {0,1,2} = paravectorVolume := by
  rw [euclideanCliffordMonomial_insert_of_lt (a := (0 : Fin 3))
    (s := {1,2}) (by decide) (by decide),
    euclideanCliffordMonomial_insert_of_lt (a := (1 : Fin 3))
    (s := {2}) (by decide) (by decide),euclideanCliffordMonomial_singleton]
  unfold paravectorVolume
  noncomm_ring

/-- Specialize the general monomial-support argument to rank three. -/
theorem scalarCoord_embed_monomial (T : Finset (Fin 3)) :
    cliffordScalarCoord 4 (paravectorEmbed (euclideanCliffordMonomial 3 T)) =
      cliffordScalarCoord 3 (euclideanCliffordMonomial 3 T) := by
  rw [paravectorEmbed_eq_N]
  exact scalarCoord_embedN_monomial 3 T

theorem scalarCoord_embed (a : Cl3) :
    cliffordScalarCoord 4 (paravectorEmbed a) = cliffordScalarCoord 3 a := by
  rw [paravectorEmbed_eq_N]
  exact scalarCoord_embedN 3 a

/-- Euclidean coordinate space of `ℝ_{0,3}`. -/
abbrev E3 := EuclideanSpace ℝ (Finset (Fin 3))
/-- Euclidean coordinate space of `ℝ_{0,4}`. -/
abbrev E4 := EuclideanSpace ℝ (Finset (Fin 4))

/-- The fixed coefficient embedding in the actual Euclidean L² coordinates. -/
def paravectorE2Map : E3 →L[ℝ] E4 :=
  LinearMap.toContinuousLinearMap
    ((cliffordEuclideanCoord 4).toLinearMap ∘ₗ paravectorEmbed.toLinearMap ∘ₗ
      (cliffordEuclideanCoord 3).symm.toLinearMap)

/-- The legacy Euclidean coefficient map is the rank-three specialization. -/
theorem paravectorE2Map_eq_N : paravectorE2Map = paravectorE2MapN 3 := by
  unfold paravectorE2Map paravectorE2MapN
  rw [paravectorEmbed_eq_N]

theorem paravectorE2Map_apply (a : Cl3) :
    paravectorE2Map (cliffordEuclideanCoord 3 a) =
      cliffordEuclideanCoord 4 (paravectorEmbed a) := by
  rw [paravectorE2Map_eq_N, paravectorEmbed_eq_N]
  exact paravectorE2MapN_apply 3 a

theorem paravectorE2Map_inner (v z : E3) :
    inner ℝ (paravectorE2Map v) (paravectorE2Map z) = inner ℝ v z := by
  rw [paravectorE2Map_eq_N]
  exact paravectorE2MapN_inner 3 v z

/-- The paravector embedding `ℝ_{0,3} → ℝ_{0,4}` in Euclidean coordinates, as a linear isometry. -/
def paravectorE2Isometry : E3 →ₗᵢ[ℝ] E4 :=
  paravectorE2Map.toLinearMap.isometryOfInner paravectorE2Map_inner

/-- The fixed coefficient embedding in the finite Pi coordinate
spaces used for the actual spatial Frechet derivatives. -/
def paravectorCoordMap : EuclideanCliffordCoordinates 3 →L[ℝ]
    EuclideanCliffordCoordinates 4 :=
  LinearMap.toContinuousLinearMap
    ((euclideanCliffordCoordinateEquiv 4).toLinearMap ∘ₗ paravectorEmbed.toLinearMap ∘ₗ
      (euclideanCliffordCoordinateEquiv 3).symm.toLinearMap)

theorem paravectorCoordMap_eq_N : paravectorCoordMap = paravectorCoordMapN 3 := by
  unfold paravectorCoordMap paravectorCoordMapN
  rw [paravectorEmbed_eq_N]

theorem paravectorCoordMap_apply (a : Cl3) :
    paravectorCoordMap (euclideanCliffordCoordinateEquiv 3 a) =
      euclideanCliffordCoordinateEquiv 4 (paravectorEmbed a) := by
  rw [paravectorCoordMap_eq_N, paravectorEmbed_eq_N]
  exact paravectorCoordMap_applyN 3 a

/-- The real coordinates of an `ℝ_{0,3}`-valued function on `ℝ⁴`. -/
def paravectorCoords (f : EuclideanPoint 4 → Cl3) :
    EuclideanPoint 4 → EuclideanCliffordCoordinates 3 :=
  fun x => euclideanCliffordCoordinateEquiv 3 (f x)

/-- An `ℝ_{0,3}`-valued function on `ℝ⁴` is smooth: its real coordinates are `C^∞`. -/
def ParavectorSmooth (f : EuclideanPoint 4 → Cl3) : Prop :=
  ContDiff ℝ ∞ (paravectorCoords f)

/-- The partial derivative `∂_i f` of an `ℝ_{0,3}`-valued function on `ℝ⁴`, taken coordinatewise. -/
def paravectorPartial (i : Fin 4) (f : EuclideanPoint 4 → Cl3)
    (x : EuclideanPoint 4) : Cl3 :=
  (euclideanCliffordCoordinateEquiv 3).symm
    (fderiv ℝ (paravectorCoords f) x (standardBasisVector i))

theorem paravectorCoords_embed (f : EuclideanPoint 4 → Cl3) :
    cliffordCoordinates (fun x => paravectorEmbed (f x)) =
      fun x => paravectorCoordMap (paravectorCoords f x) := by
  rw [paravectorEmbed_eq_N, paravectorCoordMap_eq_N]
  exact paravectorCoords_embedN (n := 3) f

theorem paravectorSmooth_embed {f : EuclideanPoint 4 → Cl3}
    (hf : ParavectorSmooth f) : CliffordSmooth (fun x => paravectorEmbed (f x)) := by
  rw [paravectorEmbed_eq_N]
  exact paravectorSmooth_embedN (n := 3) hf

theorem smoothPartial_embed {f : EuclideanPoint 4 → Cl3}
    (hf : ParavectorSmooth f) (i : Fin 4) (x : EuclideanPoint 4) :
    smoothPartial i (fun y => paravectorEmbed (f y)) x =
      paravectorEmbed (paravectorPartial i f x) := by
  rw [paravectorEmbed_eq_N]
  exact smoothPartial_embedN (n := 3) hf i x

/-- The scalar coordinate is the fourth ambient coordinate, as in the paper. -/
def paravectorDirac (f : EuclideanPoint 4 → Cl3) (x : EuclideanPoint 4) : Cl3 :=
  paravectorPartial 3 f x +
    gen 3 0 * paravectorPartial 0 f x +
    gen 3 1 * paravectorPartial 1 f x +
    gen 3 2 * paravectorPartial 2 f x

/-- The explicit four-term operator equals the dimension-independent sum. -/
theorem paravectorDirac_eq_N (f : EuclideanPoint 4 → Cl3) (x : EuclideanPoint 4) :
    paravectorDirac f x = paravectorDiracN f x := by
  simp only [paravectorDirac, paravectorDiracN, Fin.sum_univ_three]
  change paravectorPartial 3 f x +
    gen 3 0 * paravectorPartial 0 f x +
    gen 3 1 * paravectorPartial 1 f x +
    gen 3 2 * paravectorPartial 2 f x =
    paravectorPartial 3 f x +
      (gen 3 0 * paravectorPartial 0 f x +
        gen 3 1 * paravectorPartial 1 f x +
        gen 3 2 * paravectorPartial 2 f x)
  abel

theorem paravectorDirac_embed {f : EuclideanPoint 4 → Cl3}
    (hf : ParavectorSmooth f) (x : EuclideanPoint 4) :
    paravectorEmbed (paravectorDirac f x) =
      (-gen 4 3) * smoothDirac (fun y => paravectorEmbed (f y)) x := by
  rw [paravectorEmbed_eq_N, paravectorDirac_eq_N]
  exact paravectorDirac_embedN (n := 3) hf x

theorem paravectorDirac_zero_iff {f : EuclideanPoint 4 → Cl3}
    (hf : ParavectorSmooth f) (x : EuclideanPoint 4) :
    paravectorDirac f x = 0 ↔ smoothDirac (fun y => paravectorEmbed (f y)) x = 0 := by
  rw [paravectorEmbed_eq_N, paravectorDirac_eq_N]
  exact paravectorDirac_zero_iffN (n := 3) hf x

/-- An `ℝ_{0,3}`-valued function on `ℝ⁴` is paravector monogenic on `U`: smooth, with vanishing
paravector Cauchy–Riemann operator on `U`. -/
def ParavectorMonogenicOn (U : Set (EuclideanPoint 4)) (f : EuclideanPoint 4 → Cl3) : Prop :=
  ParavectorSmooth f ∧ ∀ x ∈ U, paravectorDirac f x = 0

/-- Forward transport of actual monogenic test functions. -/
theorem paravectorMonogenicOn_embed (D : SmoothDomain 4)
    {f : EuclideanPoint 4 → Cl3} (hf : ParavectorMonogenicOn (domainInner D) f) :
    (fun y => paravectorEmbed (f y)) ∈ monogenicInner D := by
  rw [paravectorEmbed_eq_N]
  apply paravectorMonogenicOn_embedN (n := 3) D
  exact ⟨hf.1, fun x hx => by rw [← paravectorDirac_eq_N]; exact hf.2 x hx⟩

/-- The boundary space `L²(∂Ω; ℝ_{0,3})` of a domain in `ℝ⁴`, with Euclidean coefficients. -/
abbrev ParavectorBoundaryL2 (D : SmoothDomain 4) :=
  Lp E3 2 D.surfaceMeasure

/-- The paravector embedding applied pointwise, from `L²(∂Ω; ℝ_{0,3})` to `L²(∂Ω; ℝ_{0,4})`. -/
def paravectorBoundaryMap (D : SmoothDomain 4) :
    ParavectorBoundaryL2 D →L[ℝ] HypersurfaceL2 D :=
  paravectorE2Map.compLpL 2 D.surfaceMeasure

theorem paravectorBoundaryMap_eq_N (D : SmoothDomain 4) :
    paravectorBoundaryMap D = paravectorBoundaryMapN D := by
  unfold paravectorBoundaryMap paravectorBoundaryMapN
  rw [paravectorE2Map_eq_N]

theorem paravectorBoundaryMap_ae (D : SmoothDomain 4) (f : ParavectorBoundaryL2 D) :
    paravectorBoundaryMap D f =ᵐ[D.surfaceMeasure]
      fun x => paravectorE2Map (f x) :=
  paravectorE2Map.coeFn_compLpL f

theorem paravectorBoundaryMap_inner (D : SmoothDomain 4)
    (f g : ParavectorBoundaryL2 D) :
    inner ℝ (paravectorBoundaryMap D f) (paravectorBoundaryMap D g) =
      inner ℝ f g := by
  rw [paravectorBoundaryMap_eq_N]
  exact paravectorBoundaryMap_innerN (n := 3) D f g

/-- Isometric inclusion of the full eight-dimensional paravector
boundary coefficient space, without changing the boundary measure. -/
def paravectorBoundaryIsometry (D : SmoothDomain 4) :
    ParavectorBoundaryL2 D →ₗᵢ[ℝ] HypersurfaceL2 D :=
  (paravectorBoundaryMap D).toLinearMap.isometryOfInner (paravectorBoundaryMap_inner D)

/-- Independently defined Clifford-valued integral in Cl(0,3) on the
actual hypersurface; the integrand is integrable by Holder. -/
def paravectorBoundaryPairing (D : SmoothDomain 4)
    (f g : ParavectorBoundaryL2 D) : Cl3 :=
  (cliffordEuclideanCoord 3).symm
    (∫ x, cliffordMulE2 3 (cliffordConjE2 3 (f x)) (g x) ∂D.surfaceMeasure)

theorem integrable_paravectorPairing (D : SmoothDomain 4)
    (f g : ParavectorBoundaryL2 D) :
    Integrable (fun x => cliffordMulE2 3 (cliffordConjE2 3 (f x)) (g x))
      D.surfaceMeasure :=
  integrable_bilin_of_memLp_two (f := fun x => cliffordConjE2 3 (f x)) _
    ((cliffordConjE2 3).comp_memLp' (Lp.memLp f)) (Lp.memLp g)

/-- The complete Clifford-valued pairing is transported by the same
isometry. In particular no normalization of surface area is introduced. -/
theorem paravectorBoundaryPairing_embed (D : SmoothDomain 4)
    (f g : ParavectorBoundaryL2 D) :
    paravectorEmbed (paravectorBoundaryPairing D f g) =
      cliffordInnerL2 D (paravectorBoundaryMap D f) (paravectorBoundaryMap D g) := by
  rw [paravectorEmbed_eq_N, paravectorBoundaryMap_eq_N]
  exact paravectorBoundaryPairing_embedN (n := 3) D f g

end CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorTransport
