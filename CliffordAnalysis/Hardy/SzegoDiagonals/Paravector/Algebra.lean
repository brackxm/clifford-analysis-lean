/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import CliffordAnalysis.Hardy.SzegoDiagonals.Symmetry.DiagonalForm

@[expose] public section

/-!
# The actual full-algebra paravector identification

Mathlib's equivEven uses the product quadratic form Q(v)-r² and sends
a vector to e0*v. To match the manuscript's convention f_j -> e_j*e4,
the quadratic isometry into four coordinates sends (v,r) to (v,-r).
The induced algebra equivalence therefore has exactly the required
sign, not its opposite.

We construct the algebra isomorphism onto the even subalgebra, identify
the generators and oriented volume element, and prove the pointwise
algebraic Dirac-symbol identity. The analytic transport of the closed
Hardy space and of the reproducing pairing is a further obligation.
-/

noncomputable section

set_option maxRecDepth 4096

open Set
open ClassicalAnalysis CliffordAnalysis

open ClassicalAnalysis.SzegoDiagonals

namespace CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorAlgebra

open ExistingClifford ExistingPaperDiagonalForm

/-- The Euclidean quadratic form of `ℝ³`, `e_j² = -1`. -/
abbrev Q3 := euclideanQuadraticForm 3
/-- The Euclidean quadratic form of `ℝ⁴`, `e_j² = -1`. -/
abbrev Q4 := euclideanQuadraticForm 4
/-- The quadratic form `Q'(v, r) = Q3(v) - r²` on `ℝ³ × ℝ` of Mathlib's identification of
`Cl3` with an even subalgebra. -/
abbrev Q34 := CliffordAlgebra.EquivEven.Q' Q3
/-- The Clifford algebra of Euclidean `ℝ³`. -/
abbrev Cl3 := EuclideanCliffordAlgebra 3
/-- The Clifford algebra of Euclidean `ℝ⁴`. -/
abbrev Cl4 := EuclideanCliffordAlgebra 4

/-- A coordinate identification with the sign that realizes e_j e_4,
rather than e_4 e_j, on the paravector generators. -/
def augmentLinear : (EuclideanPoint 3 × ℝ) ≃ₗ[ℝ] EuclideanPoint 4 where
  toFun p := ![p.1 0,p.1 1,p.1 2,-p.2]
  invFun y := (![y 0,y 1,y 2],-y 3)
  left_inv p := by
    rcases p with ⟨v,r⟩
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · simp
  right_inv y := by
    funext i
    fin_cases i <;> simp
  map_add' p q := by
    funext i
    fin_cases i <;> simp [Pi.add_apply,add_comm]
  map_smul' c p := by
    funext i
    fin_cases i <;> simp [Pi.smul_apply,smul_eq_mul]

/-- The isometry `(v, r) ↦ (v, -r)` of the quadratic form `Q34` on `ℝ³ × ℝ` onto the Euclidean
form `Q4` on `ℝ⁴`. -/
def augmentIsometry : Q34.IsometryEquiv Q4 where
  toLinearEquiv := augmentLinear
  map_app' := by
    rintro ⟨v,r⟩
    rw [CliffordAlgebra.EquivEven.Q'_apply,
      euclideanQuadraticForm_eq_neg_sum,euclideanQuadraticForm_eq_neg_sum]
    simp [augmentLinear,Fin.sum_univ_three,Fin.sum_univ_four]
    ; ring

/-- This is the actual isometry-induced algebra equivalence, not a
freely chosen linear correspondence between coefficient arrays. -/
def augmentClifford : CliffordAlgebra Q34 ≃ₐ[ℝ] Cl4 :=
  CliffordAlgebra.equivOfIsometry augmentIsometry

/-- Isometry-induced Clifford maps preserve the even subalgebra.
Prove it directly by the universal even induction principle. -/
theorem map_mem_even
    {M N : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N]
    {Q : QuadraticForm ℝ M} {Q' : QuadraticForm ℝ N}
    (e : Q →qᵢ Q') {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.evenOdd Q 0) :
    CliffordAlgebra.map e x ∈ CliffordAlgebra.evenOdd Q' 0 := by
  induction x,hx using CliffordAlgebra.even_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact (CliffordAlgebra.even Q').algebraMap_mem r
  | add x y hx hy ihx ihy =>
    rw [map_add]
    exact add_mem ihx ihy
  | ι_mul_ι_mul v w x hx ih =>
    simp only [map_mul,CliffordAlgebra.map_apply_ι]
    exact (CliffordAlgebra.even Q').mul_mem
      (CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero Q' (e v) (e w)) ih

/-- The generator `e_i` of the Euclidean Clifford algebra of `ℝᵐ`. -/
abbrev gen (m : ℕ) (i : Fin m) : EuclideanCliffordAlgebra m :=
  CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i)

/-! ## Dimension-independent even-algebra identification -/

/-- The Euclidean quadratic form of `ℝⁿ`. -/
abbrev Qn (n : ℕ) := euclideanQuadraticForm n
/-- The quadratic form `Q'(v, r) = Qn(v) - r²` on `ℝⁿ × ℝ` of Mathlib's even-subalgebra
identification. -/
abbrev Qaug (n : ℕ) := CliffordAlgebra.EquivEven.Q' (Qn n)

/-- Append the negative scalar coordinate. The last coordinate is the
paravector scalar direction in every dimension. -/
def augmentLinearN (n : ℕ) : (EuclideanPoint n × ℝ) ≃ₗ[ℝ] EuclideanPoint (n+1) where
  toFun p := Fin.snoc p.1 (-p.2)
  invFun y := (fun i => y (Fin.castSucc i), -y (Fin.last n))
  left_inv p := by
    rcases p with ⟨v,r⟩
    apply Prod.ext
    · funext i
      simp
    · simp
  right_inv y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp
  map_add' p q := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Pi.add_apply, add_comm]
    · simp [Pi.add_apply]
  map_smul' c p := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Pi.smul_apply,smul_eq_mul]
    · simp [Pi.smul_apply,smul_eq_mul]

/-- The isometry `(v, r) ↦ (v, -r)` of `Qaug n` on `ℝⁿ × ℝ` onto the Euclidean form of `ℝⁿ⁺¹`,
the negated scalar coordinate appended last. -/
def augmentIsometryN (n : ℕ) : (Qaug n).IsometryEquiv (Qn (n+1)) where
  toLinearEquiv := augmentLinearN n
  map_app' := by
    rintro ⟨v,r⟩
    rw [CliffordAlgebra.EquivEven.Q'_apply,
      euclideanQuadraticForm_eq_neg_sum,euclideanQuadraticForm_eq_neg_sum,
      Fin.sum_univ_castSucc]
    simp [augmentLinearN]
    ; ring

/-- The algebra equivalence of Clifford algebras induced by the isometry `augmentIsometryN n`. -/
def augmentCliffordN (n : ℕ) :
    CliffordAlgebra (Qaug n) ≃ₐ[ℝ] EuclideanCliffordAlgebra (n+1) :=
  CliffordAlgebra.equivOfIsometry (augmentIsometryN n)

/-- The actual universal Clifford embedding in arbitrary dimension. -/
def paravectorEmbedN (n : ℕ) :
    EuclideanCliffordAlgebra n →ₐ[ℝ] EuclideanCliffordAlgebra (n+1) :=
  (augmentCliffordN n).toAlgHom.comp
    ((CliffordAlgebra.even (Qaug n)).val.comp (CliffordAlgebra.toEven (Qn n)))

theorem paravectorEmbedN_injective (n : ℕ) : Function.Injective (paravectorEmbedN n) := by
  intro a b h
  have h' : ((CliffordAlgebra.toEven (Qn n) a : CliffordAlgebra (Qaug n))) =
      (CliffordAlgebra.toEven (Qn n) b : CliffordAlgebra (Qaug n)) :=
    (augmentCliffordN n).injective h
  exact (CliffordAlgebra.equivEven (Qn n)).injective (Subtype.ext h')

theorem paravectorEmbedN_mem_even (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    paravectorEmbedN n a ∈ CliffordAlgebra.even (Qn (n+1)) := by
  change CliffordAlgebra.map (augmentIsometryN n).toIsometry
    (CliffordAlgebra.toEven (Qn n) a : CliffordAlgebra (Qaug n)) ∈
      CliffordAlgebra.evenOdd (Qn (n+1)) 0
  exact map_mem_even (augmentIsometryN n).toIsometry (CliffordAlgebra.toEven (Qn n) a).property

theorem paravectorEmbedN_surj_even (n : ℕ) (a : CliffordAlgebra.even (Qn (n+1))) :
    ∃ b : EuclideanCliffordAlgebra n, paravectorEmbedN n b = (a : EuclideanCliffordAlgebra (n+1)) := by
  let z := (augmentCliffordN n).symm (a : EuclideanCliffordAlgebra (n+1))
  have hz : z ∈ CliffordAlgebra.even (Qaug n) := by
    change CliffordAlgebra.map (augmentIsometryN n).symm.toIsometry
      (a : EuclideanCliffordAlgebra (n+1)) ∈ CliffordAlgebra.evenOdd (Qaug n) 0
    exact map_mem_even (augmentIsometryN n).symm.toIsometry a.property
  obtain ⟨b,hb⟩ := (CliffordAlgebra.equivEven (Qn n)).surjective
    (⟨z,hz⟩ : CliffordAlgebra.even (Qaug n))
  refine ⟨b,?_⟩
  change augmentCliffordN n (CliffordAlgebra.toEven (Qn n) b : CliffordAlgebra (Qaug n)) =
    (a : EuclideanCliffordAlgebra (n+1))
  have hb' : (CliffordAlgebra.toEven (Qn n) b : CliffordAlgebra (Qaug n)) = z :=
    congrArg Subtype.val hb
  rw [hb']
  exact (augmentCliffordN n).apply_symm_apply _

/-- Full real Clifford algebra, with no quotient or projection. -/
def paravectorEvenEquivN (n : ℕ) :
    EuclideanCliffordAlgebra n ≃ₐ[ℝ] CliffordAlgebra.even (Qn (n+1)) :=
  AlgEquiv.ofBijective ((paravectorEmbedN n).codRestrict _ (paravectorEmbedN_mem_even n))
    ⟨fun a b h => paravectorEmbedN_injective n (congrArg Subtype.val h),
      fun a => by
        obtain ⟨b,hb⟩ := paravectorEmbedN_surj_even n a
        exact ⟨b,Subtype.ext hb⟩⟩

theorem paravectorEvenEquivN_apply (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    (paravectorEvenEquivN n a : EuclideanCliffordAlgebra (n+1)) = paravectorEmbedN n a := rfl

theorem augment_lastN (n : ℕ) :
    augmentLinearN n ((0 : EuclideanPoint n),(1 : ℝ)) =
      -standardBasisVector (Fin.last n) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [augmentLinearN,standardBasisVector]
  · have h : Fin.last n ≠ Fin.castSucc i := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
      omega
    simp [augmentLinearN,standardBasisVector,h.symm]

theorem augment_basisN (n : ℕ) (i : Fin n) :
    augmentLinearN n (standardBasisVector i,(0 : ℝ)) =
      standardBasisVector (Fin.castSucc i) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · have h : Fin.last n ≠ Fin.castSucc i := by
      intro he
      have hv := congrArg Fin.val he
      simp at hv
      omega
    simp [augmentLinearN,standardBasisVector,h]
  · simp [augmentLinearN,standardBasisVector,Pi.single_apply]

theorem paravectorEmbedN_generator (n : ℕ) (i : Fin n) :
    paravectorEmbedN n (gen n i) =
      gen (n+1) (Fin.castSucc i) * gen (n+1) (Fin.last n) := by
  change CliffordAlgebra.map (augmentIsometryN n).toIsometry
    (CliffordAlgebra.toEven (Qn n) (CliffordAlgebra.ι (Qn n) (standardBasisVector i)) :
      CliffordAlgebra (Qaug n)) = _
  rw [CliffordAlgebra.toEven_ι,map_mul]
  change CliffordAlgebra.map (augmentIsometryN n).toIsometry
      (CliffordAlgebra.ι (Qaug n) (0,1)) *
    CliffordAlgebra.map (augmentIsometryN n).toIsometry
      (CliffordAlgebra.ι (Qaug n) (standardBasisVector i,0)) = _
  simp only [CliffordAlgebra.map_apply_ι]
  change CliffordAlgebra.ι (Qn (n+1)) (augmentLinearN n (0,1)) *
    CliffordAlgebra.ι (Qn (n+1)) (augmentLinearN n (standardBasisVector i,0)) = _
  rw [augment_lastN,augment_basisN,map_neg,neg_mul]
  have hne : Fin.last n ≠ Fin.castSucc i := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [ι_standardBasisVector_mul_comm hne,neg_neg]

/-- Pairing two embedded generators cancels the last ambient generator,
with the positive sign required by the manuscript's convention. -/
theorem embed_generator_pairN (n : ℕ) (i j : Fin n) :
    paravectorEmbedN n (gen n i * gen n j) =
      gen (n+1) (Fin.castSucc i) * gen (n+1) (Fin.castSucc j) := by
  have hj : Fin.last n ≠ Fin.castSucc j := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [map_mul,paravectorEmbedN_generator,paravectorEmbedN_generator]
  calc
    _ = gen (n+1) (Fin.castSucc i) *
        (gen (n+1) (Fin.last n) * gen (n+1) (Fin.castSucc j)) *
        gen (n+1) (Fin.last n) := by noncomm_ring
    _ = _ := by
      rw [ι_standardBasisVector_mul_comm hj]
      calc
        _ = -(gen (n+1) (Fin.castSucc i) * gen (n+1) (Fin.castSucc j) *
            (gen (n+1) (Fin.last n) * gen (n+1) (Fin.last n))) := by noncomm_ring
        _ = _ := by rw [gen_mul_gen_self,mul_neg_one,neg_neg]

theorem paravectorEmbedN_conj_generator (n : ℕ) (i : Fin n) :
    paravectorEmbedN n (cliffordConj (gen n i)) =
      cliffordConj (paravectorEmbedN n (gen n i)) := by
  rw [cliffordConj_ι,map_neg,paravectorEmbedN_generator,cliffordConj_mul,
    cliffordConj_ι,cliffordConj_ι,neg_mul_neg]
  symm
  apply ι_standardBasisVector_mul_comm
  intro h
  have hv := congrArg Fin.val h
  simp at hv
  omega

theorem paravectorEmbedN_conj_vector (n : ℕ) (v : EuclideanPoint n) :
    paravectorEmbedN n (cliffordConj (CliffordAlgebra.ι (Qn n) v)) =
      cliffordConj (paravectorEmbedN n (CliffordAlgebra.ι (Qn n) v)) := by
  rw [ι_eq_sum_smul_generator]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (v i • ·) (paravectorEmbedN_conj_generator n i)

theorem paravectorEmbedN_conj (n : ℕ) (a : EuclideanCliffordAlgebra n) :
    paravectorEmbedN n (cliffordConj a) = cliffordConj (paravectorEmbedN n a) := by
  induction a using CliffordAlgebra.induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one,cliffordConj_one]
  | ι v => exact paravectorEmbedN_conj_vector n v
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | mul x y hx hy => rw [cliffordConj_mul,map_mul,map_mul,cliffordConj_mul,hx,hy]

/-- The injective algebra map `Cl3 → Cl4` onto the even subalgebra, sending `e_j` to `e_j e_4`. -/
def paravectorEmbed : Cl3 →ₐ[ℝ] Cl4 :=
  augmentClifford.toAlgHom.comp
    ((CliffordAlgebra.even Q34).val.comp (CliffordAlgebra.toEven Q3))

/-- The legacy coordinate identification is exactly the rank-three
specialization of the general signed last-coordinate identification. -/
theorem augmentIsometry_eq_N : augmentIsometry = augmentIsometryN 3 := by
  apply DFunLike.ext
  intro p
  funext i
  change augmentLinear p i = augmentLinearN 3 p i
  fin_cases i <;> rfl

/-- Both original algebra homomorphisms are retained; this equality
allows their analytic consequences to share the general proofs. -/
theorem paravectorEmbed_eq_N : paravectorEmbed = paravectorEmbedN 3 := by
  unfold paravectorEmbed paravectorEmbedN augmentClifford augmentCliffordN
  rw [augmentIsometry_eq_N]

theorem paravectorEmbed_injective : Function.Injective paravectorEmbed := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_injective 3

theorem paravectorEmbed_mem_even (a : Cl3) :
    paravectorEmbed a ∈ CliffordAlgebra.even Q4 := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_mem_even 3 a

theorem paravectorEmbed_surj_even (a : CliffordAlgebra.even Q4) :
    ∃ b : Cl3, paravectorEmbed b = (a : Cl4) := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_surj_even 3 a

/-- The full eight-dimensional Cl(0,3), not either quaternionic quotient. -/
def paravectorEvenEquiv : Cl3 ≃ₐ[ℝ] CliffordAlgebra.even Q4 :=
  AlgEquiv.ofBijective (paravectorEmbed.codRestrict _ paravectorEmbed_mem_even)
    ⟨fun a b h => paravectorEmbed_injective (congrArg Subtype.val h),
      fun a => by
        obtain ⟨b,hb⟩ := paravectorEmbed_surj_even a
        exact ⟨b,Subtype.ext hb⟩⟩

theorem paravectorEvenEquiv_apply (a : Cl3) :
    (paravectorEvenEquiv a : Cl4) = paravectorEmbed a := rfl

theorem augment_last :
    augmentLinear ((0 : EuclideanPoint 3),(1 : ℝ)) = -standardBasisVector (3 : Fin 4) := by
  funext j
  fin_cases j <;> simp [augmentLinear,standardBasisVector]

theorem augment_basis (i : Fin 3) :
    augmentLinear (standardBasisVector i,(0 : ℝ)) =
      standardBasisVector (Fin.castAdd 1 i) := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [augmentLinear,standardBasisVector]

/-- The precise generator convention of the manuscript. -/
theorem paravectorEmbed_generator (i : Fin 3) :
    paravectorEmbed (gen 3 i) = gen 4 (Fin.castAdd 1 i) * gen 4 3 := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_generator 3 i

theorem paravectorEmbed_conj_generator (i : Fin 3) :
    paravectorEmbed (cliffordConj (gen 3 i)) =
      cliffordConj (paravectorEmbed (gen 3 i)) := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_conj_generator 3 i

theorem paravectorEmbed_conj_vector (v : EuclideanPoint 3) :
    paravectorEmbed (cliffordConj (CliffordAlgebra.ι Q3 v)) =
      cliffordConj (paravectorEmbed (CliffordAlgebra.ι Q3 v)) := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_conj_vector 3 v

/-- The full conjugation is preserved, by the Clifford universal induction
on actual algebra elements. -/
theorem paravectorEmbed_conj (a : Cl3) :
    paravectorEmbed (cliffordConj a) = cliffordConj (paravectorEmbed a) := by
  rw [paravectorEmbed_eq_N]
  exact paravectorEmbedN_conj 3 a

/-- The oriented volume in Cl(0,3) maps to the positive oriented I4. -/
def paravectorVolume : Cl3 := gen 3 0 * gen 3 1 * gen 3 2

/-- The ordered ambient blade is the product of the first four generators,
with indices embedded using the dimension bound rather than modular numerals. -/
theorem bladeFour_eq_generatorsN (m : ℕ) (hm : 4 ≤ m) :
    bladeFour m hm =
      gen m (Fin.castLE hm (0 : Fin 4)) *
        (gen m (Fin.castLE hm (1 : Fin 4)) *
          (gen m (Fin.castLE hm (2 : Fin 4)) * gen m (Fin.castLE hm (3 : Fin 4)))) := by
  classical
  let i₀ := Fin.castLE hm (0 : Fin 4)
  let i₁ := Fin.castLE hm (1 : Fin 4)
  let i₂ := Fin.castLE hm (2 : Fin 4)
  let i₃ := Fin.castLE hm (3 : Fin 4)
  have hB : firstFourBlade m hm = {i₀,i₁,i₂,i₃} := by
    ext i
    simp only [firstFourBlade,Finset.mem_map,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨j,rfl⟩
      fin_cases j <;> simp [i₀,i₁,i₂,i₃]
    · rintro (rfl|rfl|rfl|rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  have h01 : i₀ < i₁ := by
    change (0 : ℕ) < 1
    decide
  have h02 : i₀ < i₂ := by
    change (0 : ℕ) < 2
    decide
  have h03 : i₀ < i₃ := by
    change (0 : ℕ) < 3
    decide
  have h12 : i₁ < i₂ := by
    change (1 : ℕ) < 2
    decide
  have h13 : i₁ < i₃ := by
    change (1 : ℕ) < 3
    decide
  have h23 : i₂ < i₃ := by
    change (2 : ℕ) < 3
    decide
  unfold bladeFour
  rw [hB]
  rw [euclideanCliffordMonomial_insert_of_lt (a := i₀) (s := {i₁,i₂,i₃})
    (by intro j hj; simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl|rfl
        · exact h01
        · exact h02
        · exact h03)
    (by simp [ne_of_lt h01,ne_of_lt h02,ne_of_lt h03])]
  rw [euclideanCliffordMonomial_insert_of_lt (a := i₁) (s := {i₂,i₃})
    (by intro j hj; simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl|rfl
        · exact h12
        · exact h13)
    (by simp [ne_of_lt h12,ne_of_lt h13])]
  rw [euclideanCliffordMonomial_insert_of_lt (a := i₂) (s := {i₃})
    (by intro j hj; rw [Finset.mem_singleton.mp hj]; exact h23)
    (by simp [ne_of_lt h23]),euclideanCliffordMonomial_singleton]

theorem fourBlade_eq_generators :
    bladeFour 4 (by decide) = gen 4 0 * (gen 4 1 * (gen 4 2 * gen 4 3)) := by
  exact bladeFour_eq_generatorsN 4 (by decide)

theorem paravectorEmbed_volume :
    paravectorEmbed paravectorVolume = bladeFour 4 (by decide) := by
  unfold paravectorVolume
  rw [paravectorEmbed_eq_N, map_mul, embed_generator_pairN, paravectorEmbedN_generator,
    fourBlade_eq_generators]
  change gen 4 0 * gen 4 1 * (gen 4 2 * gen 4 3) =
    gen 4 0 * (gen 4 1 * (gen 4 2 * gen 4 3))
  noncomm_ring

/-- The scalar coordinate and the orientation of the non-scalar term
are unchanged by this algebra identification. -/
theorem paravectorEmbed_twoComponent (a b : ℝ) :
    paravectorEmbed (a • (1 : Cl3) + b • paravectorVolume) =
      a • (1 : Cl4) + b • bladeFour 4 (by decide) := by
  rw [map_add,map_smul,map_smul,map_one,paravectorEmbed_volume]

theorem paravector_twoComponent_nonscalar (a b : ℝ) (hb : b ≠ 0) :
    ∀ r : ℝ, a • (1 : Cl3) + b • paravectorVolume ≠ algebraMap ℝ Cl3 r := by
  intro r h
  have he := congrArg paravectorEmbed h
  rw [paravectorEmbed_twoComponent,AlgHom.commutes] at he
  have hc := congrArg (gradeFourCoefficient 4 (by decide)) he
  have h1 : gradeFourCoefficient 4 (by decide) (1 : Cl4) = 0 := by
    simpa using gradeFourCoefficient_scalar 4 (by decide) 1
  simp only [map_add,map_smul,h1,bladeFour,
    gradeFourCoefficient_monomial,gradeFourCoefficient_scalar,smul_eq_mul,mul_one] at hc
  exact hb (by simpa using hc)

/-- Algebraic identity for the Cauchy--Riemann and vector Dirac symbols
on the four independent partial values, with the fourth coordinate
the paravector scalar direction. The analytic chain rule is separate. -/
theorem paravector_dirac_symbol (p0 p1 p2 p3 : Cl3) :
    paravectorEmbed (p3 + gen 3 0 * p0 + gen 3 1 * p1 + gen 3 2 * p2) =
      (-gen 4 3) * (gen 4 0 * paravectorEmbed p0 +
        gen 4 1 * paravectorEmbed p1 + gen 4 2 * paravectorEmbed p2 +
        gen 4 3 * paravectorEmbed p3) := by
  have h0 : (-gen 4 3)*gen 4 0 = gen 4 0*gen 4 3 := by
    rw [neg_mul,ι_standardBasisVector_mul_comm (by decide : (3 : Fin 4) ≠ 0),neg_neg]
  have h1 : (-gen 4 3)*gen 4 1 = gen 4 1*gen 4 3 := by
    rw [neg_mul,ι_standardBasisVector_mul_comm (by decide : (3 : Fin 4) ≠ 1),neg_neg]
  have h2 : (-gen 4 3)*gen 4 2 = gen 4 2*gen 4 3 := by
    rw [neg_mul,ι_standardBasisVector_mul_comm (by decide : (3 : Fin 4) ≠ 2),neg_neg]
  have h3 : (-gen 4 3)*gen 4 3 = 1 := by
    rw [neg_mul,gen_mul_gen_self,neg_neg]
  simp only [map_add,map_mul,paravectorEmbed_generator]
  change paravectorEmbed p3 +
    (gen 4 0*gen 4 3)*paravectorEmbed p0 +
    (gen 4 1*gen 4 3)*paravectorEmbed p1 +
    (gen 4 2*gen 4 3)*paravectorEmbed p2 = _
  calc
    _ = ((-gen 4 3)*gen 4 0)*paravectorEmbed p0 +
        ((-gen 4 3)*gen 4 1)*paravectorEmbed p1 +
        ((-gen 4 3)*gen 4 2)*paravectorEmbed p2 +
        ((-gen 4 3)*gen 4 3)*paravectorEmbed p3 := by
      rw [h0,h1,h2,h3,one_mul]
      abel
    _ = _ := by noncomm_ring

/-- An algebraic preimage of each genuine dimension-four diagonal
inside the full paravector algebra. This does not yet identify it with
an independently constructed paravector reproducing kernel. -/
theorem actual_diagonal_paravector_preimage (D : SmoothDomain 4)
    {x : EuclideanPoint 4} (hx : x ∈ domainInner D) :
    ∃! a : Cl3, paravectorEmbed a = hypersurfaceSzegoKernel D (by decide) x x := by
  let S := hypersurfaceSzegoKernel D (by decide) x x
  let a := euclideanCliffordCoordinateEquiv 4 S ∅
  let b := gradeFourCoefficient 4 (by decide) S
  refine ⟨a • (1 : Cl3) + b • paravectorVolume,?_,?_⟩
  · change paravectorEmbed (a • (1 : Cl3) + b • paravectorVolume) = S
    rw [paravectorEmbed_twoComponent]
    exact (diagonal_four_eq_twoComponent D hx).symm
  · intro u hu
    change paravectorEmbed u = S at hu
    apply paravectorEmbed_injective
    rw [hu,paravectorEmbed_twoComponent]
    exact diagonal_four_eq_twoComponent D hx

end CliffordAnalysis.SzegoDiagonals.ExistingPaperParavectorAlgebra
