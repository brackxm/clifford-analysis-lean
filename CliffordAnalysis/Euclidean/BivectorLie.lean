/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.Grade
public import CliffordAnalysis.Euclidean.Centre
public import CliffordAnalysis.Euclidean.VectorAlgebraThree

/-!
# The bivectors as the Lie algebra `so(n)`

[DSS92, I.1.10.4, pp. 74–75]: the commutator of a bivector and a vector is a vector,
`[x ∧ y, z] = 2⟨x, z⟩ y − 2⟨y, z⟩ x` (`wedgeBivector_mul_ι_sub`), which is the computation behind
the source's identification of the Lie algebra of `Spin(n)` with the bivectors `C²`. Here its
infinitesimal content: `B ↦ (x ↦ [B, x])` (`bivectorAd`, `ι_bivectorAdRaw`) maps `C²` onto the
skew-symmetric maps of `ℝⁿ` (`bivectorAdRaw_skew`, `bivectorAd_surjective`), injectively
(`bivectorAd_injective`), so `C² ≅ so(n)` (`bivectorAdEquiv`); `C²` is closed under the commutator
(`commutator_mem_euclideanGrade_two`) and the map turns it into the commutator of maps
(`bivectorAdRaw_commutator`).

`C²` is spanned by the outer products `x ∧ y` (`euclideanGrade_two_eq_span`), `eᵢ ∧ eⱼ = eᵢeⱼ` for
`i < j`. Skewness is `[B, xy + yx] = 0`; injectivity holds because an element commuting with every
vector is central, `ℝ` or `ℝ ⊕ ℝ e_N` [DSS92, I.1.8.1, p. 66], which meets `C²` in `0`; the
preimage of a skew `A` is `¼ ∑ᵢ eᵢ ∧ A eᵢ`. Closure: `[x ∧ y, zw] = [x ∧ y, z] w + z [x ∧ y, w]`, a
sum of outer products once the scalar parts `⟨[x ∧ y, z], w⟩ + ⟨z, [x ∧ y, w]⟩` cancel by skewness.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `xy = x ∧ y − ⟨x, y⟩`. -/
theorem ι_mul_ι_eq_wedgeBivector (a b : Fin n → ℝ) :
    ιₙ a * ιₙ b = wedgeBivector a b - algebraMap ℝ _ (a ⬝ᵥ b) := by
  have h := ι_mul_ι_add_ι_mul_ι_euclidean a b
  rw [wedgeBivector, eq_sub_iff_add_eq]
  have h2 : algebraMap ℝ (EuclideanCliffordAlgebra n) (a ⬝ᵥ b) =
      -(2⁻¹ : ℝ) • (ιₙ a * ιₙ b + ιₙ b * ιₙ a) := by
    rw [h, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
    congr 1
    ring
  rw [h2]
  module

/-- **`[x ∧ y, z] = 2⟨x, z⟩ y − 2⟨y, z⟩ x`** [DSS92, I.1.10.4, p. 74]. -/
theorem wedgeBivector_mul_ι_sub (a b c : Fin n → ℝ) :
    wedgeBivector a b * ιₙ c - ιₙ c * wedgeBivector a b =
      ιₙ ((2 * (a ⬝ᵥ c)) • b - (2 * (b ⬝ᵥ c)) • a) := by
  have hab : wedgeBivector a b = ιₙ a * ιₙ b + algebraMap ℝ _ (a ⬝ᵥ b) := by
    rw [ι_mul_ι_eq_wedgeBivector, sub_add_cancel]
  have hbc := ι_mul_ι_add_ι_mul_ι_euclidean b c
  have hac := ι_mul_ι_add_ι_mul_ι_euclidean a c
  rw [hab, add_mul, mul_add, Algebra.commutes, add_sub_add_right_eq_sub, map_sub, map_smul,
    map_smul]
  have e1 : ιₙ a * ιₙ b * ιₙ c = ιₙ a * (algebraMap ℝ _ (-2 * (b ⬝ᵥ c)) - ιₙ c * ιₙ b) := by
    rw [mul_assoc, ← hbc, add_sub_cancel_right]
  have e2 : ιₙ a * (ιₙ c * ιₙ b) = (algebraMap ℝ _ (-2 * (a ⬝ᵥ c)) - ιₙ c * ιₙ a) * ιₙ b := by
    rw [← mul_assoc, ← hac, add_sub_cancel_right]
  rw [e1, mul_sub, e2, sub_mul, ← Algebra.commutes, Algebra.smul_def, Algebra.smul_def,
    ← mul_assoc (ιₙ c)]
  simp only [map_mul, map_neg, map_ofNat]
  noncomm_ring

/-- The vector part `x ↦ (x_{{i}})ᵢ`, the coefficients of the generators. -/
def vectorPart (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] Fin n → ℝ :=
  LinearMap.pi fun i => (Finsupp.lapply {i}).comp (euclideanCliffordBasis n).repr.toLinearMap

theorem vectorPart_ι (v : Fin n → ℝ) : vectorPart n (ιₙ v) = v :=
  funext fun i => repr_ι_singleton v i

/-- `B ↦ (x ↦ [B, x])`, read off the vector part; on `C²` it is the commutator itself
(`ι_bivectorAdRaw`). -/
def bivectorAdRaw (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] Module.End ℝ (Fin n → ℝ) :=
  LinearMap.mk₂ ℝ (fun B x => vectorPart n
      (B * ι (euclideanQuadraticForm n) x - ι (euclideanQuadraticForm n) x * B))
    (fun B B' x => by simp only [add_mul, mul_add]; rw [← map_add]; congr 1; abel)
    (fun r B x => by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, map_smul])
    (fun B x y => by rw [map_add, mul_add, add_mul, ← map_add]; congr 1; abel)
    (fun r B x => by rw [map_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, map_smul])

theorem bivectorAdRaw_apply (B : EuclideanCliffordAlgebra n) (x : Fin n → ℝ) :
    bivectorAdRaw n B x = vectorPart n (B * ιₙ x - ιₙ x * B) :=
  rfl

/-- `eᵢ ∧ eⱼ = eᵢeⱼ = e_{{i, j}}` for `i < j`. -/
theorem wedgeBivector_standardBasisVector_of_lt {i j : Fin n} (h : i < j) :
    wedgeBivector (standardBasisVector i) (standardBasisVector j) =
      euclideanCliffordMonomial n {i, j} := by
  rw [euclideanCliffordMonomial_insert_of_lt (by simpa using h) (by simpa using h.ne),
    euclideanCliffordMonomial_singleton, wedgeBivector]
  have hji := ι_mul_ι_add_ι_mul_ι_euclidean (n := n) (standardBasisVector j) (standardBasisVector i)
  have hd : standardBasisVector j ⬝ᵥ standardBasisVector i = 0 := by
    simp [standardBasisVector, h.ne']
  rw [hd, mul_zero, map_zero, add_eq_zero_iff_eq_neg] at hji
  rw [hji, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

theorem wedgeBivector_self (a : Fin n → ℝ) : wedgeBivector a a = 0 := by
  rw [wedgeBivector, sub_self, smul_zero]

theorem wedgeBivector_swap (a b : Fin n → ℝ) : wedgeBivector b a = -wedgeBivector a b := by
  rw [wedgeBivector, wedgeBivector, ← smul_neg, neg_sub]

/-- `x ∧ y = ∑ᵢⱼ xᵢ yⱼ eᵢ ∧ eⱼ`. -/
theorem wedgeBivector_eq_sum (a b : Fin n → ℝ) :
    wedgeBivector a b = ∑ i, ∑ j, (a i * b j) •
      wedgeBivector (standardBasisVector i) (standardBasisVector j) := by
  have hv : ∀ v : Fin n → ℝ, v = ∑ i, v i • standardBasisVector i := fun v => by
    funext k
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  have e : ∀ u w : Fin n → ℝ, ιₙ u * ιₙ w = ∑ i, ∑ j, (u i * w j) •
      (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j)) := fun u w => by
    conv_lhs => rw [hv u, hv w]
    simp only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [wedgeBivector, e a b, e b a, Finset.sum_comm (f := fun i j => (b i * a j) •
    (ιₙ (standardBasisVector i) * ιₙ (standardBasisVector j))), ← Finset.sum_sub_distrib,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wedgeBivector, mul_comm (b j)]
  module

theorem wedgeBivector_mem_euclideanGrade_two (a b : Fin n → ℝ) :
    wedgeBivector a b ∈ euclideanGrade n 2 := by
  rw [wedgeBivector_eq_sum]
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
  have hlt : ∀ {i j : Fin n}, i < j →
      wedgeBivector (standardBasisVector i) (standardBasisVector j) ∈ euclideanGrade n 2 :=
    fun {i j} h => by
      rw [wedgeBivector_standardBasisVector_of_lt h]
      have := euclideanCliffordMonomial_mem_euclideanGrade (n := n) {i, j}
      rwa [Finset.card_pair h.ne] at this
  rcases lt_trichotomy i j with h | rfl | h
  · exact hlt h
  · rw [wedgeBivector_self]; exact Submodule.zero_mem _
  · rw [wedgeBivector_swap]; exact Submodule.neg_mem _ (hlt h)

/-- **`C²` is spanned by the outer products `x ∧ y`.** -/
theorem euclideanGrade_two_eq_span :
    euclideanGrade n 2 =
      Submodule.span ℝ (Set.range fun p : (Fin n → ℝ) × (Fin n → ℝ) => wedgeBivector p.1 p.2) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [euclideanGrade, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
    rw [euclideanCliffordBasis_eq_monomial]
    rcases hij.lt_or_gt with h | h
    · rw [← wedgeBivector_standardBasisVector_of_lt h]
      exact Submodule.subset_span ⟨(_, _), rfl⟩
    · rw [Finset.pair_comm, ← wedgeBivector_standardBasisVector_of_lt h]
      exact Submodule.subset_span ⟨(_, _), rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact wedgeBivector_mem_euclideanGrade_two p.1 p.2

/-- **The commutator of a bivector and a vector is a vector.** -/
theorem exists_ι_eq_commutator {B : EuclideanCliffordAlgebra n} (hB : B ∈ euclideanGrade n 2)
    (x : Fin n → ℝ) : ∃ v, ιₙ v = B * ιₙ x - ιₙ x * B := by
  rw [euclideanGrade_two_eq_span] at hB
  induction hB using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    exact ⟨_, (wedgeBivector_mul_ι_sub p.1 p.2 x).symm⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨v, hv⟩ := hy
    obtain ⟨w, hw⟩ := hz
    exact ⟨v + w, by rw [map_add, hv, hw]; noncomm_ring⟩
  | smul r y _ hy =>
    obtain ⟨v, hv⟩ := hy
    exact ⟨r • v, by rw [map_smul, hv, smul_mul_assoc, mul_smul_comm, smul_sub]⟩

/-- On `C²`, `bivectorAdRaw B x` is the vector `[B, x]`. -/
theorem ι_bivectorAdRaw {B : EuclideanCliffordAlgebra n} (hB : B ∈ euclideanGrade n 2)
    (x : Fin n → ℝ) : ιₙ (bivectorAdRaw n B x) = B * ιₙ x - ιₙ x * B := by
  obtain ⟨v, hv⟩ := exists_ι_eq_commutator hB x
  rw [bivectorAdRaw_apply, ← hv, vectorPart_ι]

/-- **`x ↦ [B, x]` is skew-symmetric.** -/
theorem bivectorAdRaw_skew {B : EuclideanCliffordAlgebra n} (hB : B ∈ euclideanGrade n 2)
    (x y : Fin n → ℝ) : bivectorAdRaw n B x ⬝ᵥ y = -(x ⬝ᵥ bivectorAdRaw n B y) := by
  have key : algebraMap ℝ (EuclideanCliffordAlgebra n)
      (-2 * (bivectorAdRaw n B x ⬝ᵥ y) + -2 * (x ⬝ᵥ bivectorAdRaw n B y)) = 0 := by
    rw [map_add, ← ι_mul_ι_add_ι_mul_ι_euclidean, ← ι_mul_ι_add_ι_mul_ι_euclidean,
      ι_bivectorAdRaw hB, ι_bivectorAdRaw hB]
    have hxy := ι_mul_ι_add_ι_mul_ι_euclidean x y
    calc (B * ιₙ x - ιₙ x * B) * ιₙ y + ιₙ y * (B * ιₙ x - ιₙ x * B) +
          (ιₙ x * (B * ιₙ y - ιₙ y * B) + (B * ιₙ y - ιₙ y * B) * ιₙ x)
        = B * (ιₙ x * ιₙ y + ιₙ y * ιₙ x) - (ιₙ x * ιₙ y + ιₙ y * ιₙ x) * B := by noncomm_ring
      _ = 0 := by rw [hxy, Algebra.commutes, sub_self]
  have h0 := (algebraMap ℝ (EuclideanCliffordAlgebra n)).injective (key.trans (map_zero _).symm)
  linarith

/-- **A bivector commuting with every vector is `0`**: it is central, hence in `ℝ` or
`ℝ ⊕ ℝ e_N` [DSS92, I.1.8.1, p. 66], which meets `C²` in `0`. -/
theorem eq_zero_of_mem_euclideanGrade_two_of_commute {B : EuclideanCliffordAlgebra n}
    (hB : B ∈ euclideanGrade n 2) (h : ∀ x, B * ιₙ x = ιₙ x * B) : B = 0 := by
  have hc : B ∈ Subalgebra.center ℝ (EuclideanCliffordAlgebra n) :=
    mem_center_of_forall_commute_gen fun i => (h _).symm
  refine (euclideanCliffordBasis n).ext_elem fun s => ?_
  rw [map_zero, Finsupp.zero_apply]
  by_contra hs
  have h2 := (mem_euclideanGrade_iff B).mp hB s hs
  rcases (mem_center_iff B).mp hc s hs with rfl | ⟨rfl, hodd⟩
  · simp at h2
  · rw [Finset.card_univ, Fintype.card_fin] at h2
    subst h2
    exact Nat.not_odd_iff_even.mpr even_two hodd

/-- The skew-symmetric endomorphisms of `ℝⁿ`, the Lie algebra `so(n)`. -/
def skewMaps (n : ℕ) : Submodule ℝ (Module.End ℝ (Fin n → ℝ)) where
  carrier := {A | ∀ x y, A x ⬝ᵥ y = -(x ⬝ᵥ A y)}
  add_mem' {A A'} hA hA' x y := by
    simp only [LinearMap.add_apply, add_dotProduct, dotProduct_add, hA x y, hA' x y, neg_add]
  zero_mem' x y := by simp
  smul_mem' r A hA x y := by
    simp only [LinearMap.smul_apply, smul_dotProduct, dotProduct_smul, hA x y, smul_neg]

/-- `B ↦ (x ↦ [B, x])`, `C² → so(n)`. -/
def bivectorAd (n : ℕ) : euclideanGrade n 2 →ₗ[ℝ] skewMaps n where
  toFun B := ⟨bivectorAdRaw n B, bivectorAdRaw_skew B.2⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem coe_bivectorAd (B : euclideanGrade n 2) :
    (bivectorAd n B : Module.End ℝ (Fin n → ℝ)) = bivectorAdRaw n B :=
  rfl

theorem bivectorAd_apply (B : euclideanGrade n 2) (x : Fin n → ℝ) :
    ιₙ ((bivectorAd n B : Module.End ℝ (Fin n → ℝ)) x) = (B : EuclideanCliffordAlgebra n) * ιₙ x -
      ιₙ x * B :=
  ι_bivectorAdRaw B.2 x

theorem bivectorAd_injective : Function.Injective (bivectorAd n) := by
  refine (injective_iff_map_eq_zero _).mpr fun B hB => ?_
  refine Subtype.ext (eq_zero_of_mem_euclideanGrade_two_of_commute B.2 fun x => ?_)
  have := bivectorAd_apply B x
  rw [hB] at this
  simp only [ZeroMemClass.coe_zero, LinearMap.zero_apply, map_zero] at this
  exact (sub_eq_zero.mp this.symm)

/-- The preimage `¼ ∑ᵢ eᵢ ∧ A eᵢ` of a skew `A`. -/
def skewBivector (A : Module.End ℝ (Fin n → ℝ)) : EuclideanCliffordAlgebra n :=
  (4⁻¹ : ℝ) • ∑ i, wedgeBivector (standardBasisVector i) (A (standardBasisVector i))

theorem skewBivector_mem (A : Module.End ℝ (Fin n → ℝ)) : skewBivector A ∈ euclideanGrade n 2 :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun _ _ => wedgeBivector_mem_euclideanGrade_two _ _)

theorem bivectorAdRaw_skewBivector {A : Module.End ℝ (Fin n → ℝ)} (hA : A ∈ skewMaps n) :
    bivectorAdRaw n (skewBivector A) = A := by
  have hv : ∀ v : Fin n → ℝ, ∑ i, v i • standardBasisVector i = v := fun v => by
    funext k
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  have hd : ∀ (i : Fin n) (v : Fin n → ℝ), standardBasisVector i ⬝ᵥ v = v i := fun i v => by
    simp [standardBasisVector]
  refine LinearMap.ext fun x => ι_euclidean_injective ?_
  rw [ι_bivectorAdRaw (skewBivector_mem A), skewBivector, smul_mul_assoc, mul_smul_comm,
    ← smul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [wedgeBivector_mul_ι_sub]
  rw [← map_sum, ← map_smul]
  congr 1
  have h1 : ∑ i, (2 * (standardBasisVector i ⬝ᵥ x)) • A (standardBasisVector i) =
      (2 : ℝ) • A x := by
    simp only [hd, mul_smul, ← Finset.smul_sum, ← map_smul, ← map_sum, hv]
  have h2 : ∑ i, (2 * (A (standardBasisVector i) ⬝ᵥ x)) • standardBasisVector i =
      -(2 : ℝ) • A x := by
    simp only [hA _ x, hd, mul_neg, neg_smul, Finset.sum_neg_distrib, mul_smul, ← Finset.smul_sum,
      hv]
  rw [Finset.sum_sub_distrib, h1, h2]
  module

theorem bivectorAd_surjective : Function.Surjective (bivectorAd n) := by
  intro A
  refine ⟨⟨skewBivector (A : Module.End ℝ (Fin n → ℝ)), skewBivector_mem _⟩, ?_⟩
  apply Subtype.ext
  rw [coe_bivectorAd]
  exact bivectorAdRaw_skewBivector A.2

/-- **`C² ≅ so(n)`**: the bivectors act on the vectors by commutators as exactly the
skew-symmetric maps, injectively. -/
def bivectorAdEquiv (n : ℕ) : euclideanGrade n 2 ≃ₗ[ℝ] skewMaps n :=
  LinearEquiv.ofBijective (bivectorAd n) ⟨bivectorAd_injective, bivectorAd_surjective⟩

/-- `dim so(n) = (n choose 2)`. -/
theorem finrank_skewMaps : Module.finrank ℝ (skewMaps n) = n.choose 2 := by
  rw [← (bivectorAdEquiv n).finrank_eq, finrank_euclideanGrade]

/-- **`C²` is closed under the commutator**: `[x ∧ y, zw] = [x ∧ y, z] w + z [x ∧ y, w]`, a sum of
outer products, the scalar parts cancelling by skewness. -/
theorem commutator_mem_euclideanGrade_two {B B' : EuclideanCliffordAlgebra n}
    (hB : B ∈ euclideanGrade n 2) (hB' : B' ∈ euclideanGrade n 2) :
    B * B' - B' * B ∈ euclideanGrade n 2 := by
  rw [euclideanGrade_two_eq_span] at hB'
  induction hB' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨c, d⟩, rfl⟩ := hy
    have hcd : wedgeBivector c d = ιₙ c * ιₙ d + algebraMap ℝ _ (c ⬝ᵥ d) := by
      rw [ι_mul_ι_eq_wedgeBivector, sub_add_cancel]
    have hu := ι_bivectorAdRaw hB c
    have hw := ι_bivectorAdRaw hB d
    have hsk := bivectorAdRaw_skew hB c d
    have key : B * wedgeBivector c d - wedgeBivector c d * B =
        wedgeBivector (bivectorAdRaw n B c) d + wedgeBivector c (bivectorAdRaw n B d) := by
      rw [← sub_eq_zero]
      have e : B * wedgeBivector c d - wedgeBivector c d * B =
          ιₙ (bivectorAdRaw n B c) * ιₙ d + ιₙ c * ιₙ (bivectorAdRaw n B d) := by
        rw [hu, hw, hcd, mul_add, add_mul, Algebra.commutes]
        noncomm_ring
      rw [e, ι_mul_ι_eq_wedgeBivector, ι_mul_ι_eq_wedgeBivector, hsk]
      simp only [map_neg]
      abel
    rw [key]
    exact Submodule.add_mem _ (wedgeBivector_mem_euclideanGrade_two _ _)
      (wedgeBivector_mem_euclideanGrade_two _ _)
  | zero => simp
  | add y z _ _ hy hz =>
    rw [show B * (y + z) - (y + z) * B = (B * y - y * B) + (B * z - z * B) by noncomm_ring]
    exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub]
    exact Submodule.smul_mem _ _ hy

/-- **The action is a Lie algebra map**: `[[B, B'], x] = [B, [B', x]] − [B', [B, x]]`. -/
theorem bivectorAdRaw_commutator {B B' : EuclideanCliffordAlgebra n}
    (hB : B ∈ euclideanGrade n 2) (hB' : B' ∈ euclideanGrade n 2) :
    bivectorAdRaw n (B * B' - B' * B) =
      bivectorAdRaw n B * bivectorAdRaw n B' - bivectorAdRaw n B' * bivectorAdRaw n B := by
  refine LinearMap.ext fun x => ι_euclidean_injective ?_
  rw [ι_bivectorAdRaw (commutator_mem_euclideanGrade_two hB hB'), LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.mul_apply, map_sub, ι_bivectorAdRaw hB,
    ι_bivectorAdRaw hB', ι_bivectorAdRaw hB', ι_bivectorAdRaw hB]
  noncomm_ring

end CliffordAnalysis
