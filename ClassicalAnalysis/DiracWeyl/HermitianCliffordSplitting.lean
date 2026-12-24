/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSqueeze
public import Mathlib.RingTheory.Idempotents
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The spinor, Grassmann, `𝒥`- and `𝒦`-splittings of the Clifford numbers

[BDeSS11b]. For anticommuting square roots `eₐ` of `−1` in a complex algebra `R` (`CliffordGens`,
`m = n + n`) with the Witt elements `𝔣ⱼ`, `𝔣ⱼ†`:

* the idempotents `Iⱼ = 𝔣ⱼ𝔣ⱼ†`, `Kⱼ = 𝔣ⱼ†𝔣ⱼ` (`wittIdem`, `dualWittIdem`): idempotent, commuting,
  `IⱼKⱼ = KⱼIⱼ = 0`, `Iⱼ + Kⱼ = 1`; the products `P_A = ∏_{j ∈ A} Iⱼ ∏_{j ∉ A} Kⱼ` (`spinorIdem`)
  are a complete family of orthogonal idempotents, with `P_A β = β P_A = |Aᶜ| P_A` and
  `βᶜ P_A = P_A βᶜ = |A| P_A`;
* the spinor spaces `𝕊_A = R P_A` and the dual spinor spaces `𝕋_A = P_A R` (`spinorSpace`,
  `dualSpinorSpace`), each family a direct sum decomposition of `R`; their sums `𝕊^{(s)}`, `𝕋^{(v)}`
  over `|Aᶜ| = s`, `|A| = v` (`spinorPart`, `dualSpinorPart`) are the eigenspaces of `β` acting on
  the right and of `βᶜ` acting on the left; the cells `𝕌^{(s,v)} = 𝕊^{(s)} ∩ 𝕋^{(v)}`
  (`spinorCell`) decompose `R`; the left multiplications by `𝔣ⱼ`, `𝔣ⱼ†` give exact sequences on the
  homogeneous parts `𝕊_A ∩ 𝕋^{(v)}`, the right ones on `𝕋_A ∩ 𝕊^{(s)}`;
* `𝒥`, `𝒦` act on `𝕌^{(s,v)}` by `v + s − n` and `v − s`; their eigenspaces are the sums of the
  cells on the anti-diagonals and the diagonals (`jSpace`, `kSpace`), their joint eigenspaces are
  the cells (`jkSpace`);
* the Grassmann vectors (`grassmannVec`), ordered products over `j` of `1`, `𝔣ⱼ†`, `𝔣ⱼ` or
  `𝔣ⱼ† ∧ 𝔣ⱼ`, span the Grassmann parts `⋀^{p,q}` (`grassmannPart`), on which `𝒥` is `q − p`;
  when the `eₐ` generate `R` they span `R`, and the `𝒥`-eigenspaces are the diagonal sums of the
  `⋀^{p,q}`.

The general part: a complete family of orthogonal projections `πᵢ` decomposes a module into their
ranges, a sum of ranges is cut out by the vanishing of the other projections, and an operator
`∑ cᵢ πᵢ` has as `a`-eigenspace the sum of the ranges with `cᵢ = a`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## Complete families of orthogonal projections -/

namespace CompleteOrthogonalIdempotents

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M]
  {π : ι → Module.End ℂ M}

omit [DecidableEq ι] in
theorem sum_apply (h : CompleteOrthogonalIdempotents π) (x : M) : ∑ i, π i x = x := by
  simpa [LinearMap.sum_apply] using congrArg (fun T : Module.End ℂ M => T x) h.complete

theorem apply_apply (h : CompleteOrthogonalIdempotents π) (i j : ι) (x : M) :
    π i (π j x) = if i = j then π i x else 0 := by
  split_ifs with hij
  · subst hij; exact congrArg (fun T : Module.End ℂ M => T x) (h.idem i).eq
  · exact congrArg (fun T : Module.End ℂ M => T x) (h.ortho hij)

/-- A family `W` of submodules cut out by the projections: `x ∈ W k` iff `πᵢ x = 0` whenever
`f i ≠ k`. Then `x ∈ ⨆_{p k} W k` iff `πᵢ x = 0` whenever `¬ p (f i)`. -/
theorem mem_iSup_iff (h : CompleteOrthogonalIdempotents π) {κ : Type*} (f : ι → κ)
    (W : κ → Submodule ℂ M) (hW : ∀ k x, x ∈ W k ↔ ∀ i, f i ≠ k → π i x = 0) (p : κ → Prop)
    (x : M) : x ∈ ⨆ k, ⨆ (_ : p k), W k ↔ ∀ i, ¬ p (f i) → π i x = 0 := by
  constructor
  · intro hx
    have hle : (⨆ k, ⨆ (_ : p k), W k) ≤ ⨅ i, ⨅ (_ : ¬ p (f i)), LinearMap.ker (π i) := by
      refine iSup₂_le fun k hk y hy => ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun i hi => (hW k y).1 hy i fun hik => hi (hik ▸ hk)
    simpa using hle hx
  · intro hx
    rw [← sum_apply h x]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : p (f i)
    · refine Submodule.mem_iSup_of_mem (f i) (Submodule.mem_iSup_of_mem hi ((hW _ _).2 ?_))
      intro j hj
      rw [apply_apply h, ite_eq_right fun hji => hj (congrArg f hji)]
    · rw [hx i hi]; exact zero_mem _

/-- **The decomposition into the pieces `W k`** of a family cut out by the projections. -/
theorem isInternal (h : CompleteOrthogonalIdempotents π) {κ : Type*} [DecidableEq κ] (f : ι → κ)
    (W : κ → Submodule ℂ M) (hW : ∀ k x, x ∈ W k ↔ ∀ i, f i ≠ k → π i x = 0) :
    DirectSum.IsInternal W := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro k
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have hle : (⨆ k' ≠ k, W k') ≤ ⨅ i, ⨅ (_ : f i = k), LinearMap.ker (π i) := by
      refine iSup₂_le fun k' hk' y hy => ?_
      simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun i hi => (hW k' y).1 hy i (hi ▸ fun h' => hk' h'.symm)
    have h2 := hle hx'
    simp only [Submodule.mem_iInf, LinearMap.mem_ker] at h2
    rw [← sum_apply h x]
    exact sum_eq_zero fun i _ => if hi : f i = k then h2 i hi else (hW k x).1 hx i hi
  · rw [eq_top_iff]
    intro x _
    rw [← sum_apply h x]
    refine Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem (f i) ((hW _ _).2 ?_)
    intro j hj
    rw [apply_apply h, ite_eq_right fun hji => hj (congrArg f hji)]

/-- `x ∈ range πᵢ` iff `πⱼ x = 0` for `j ≠ i`. -/
private theorem mem_range_iff (h : CompleteOrthogonalIdempotents π) (i : ι) (x : M) :
    x ∈ LinearMap.range (π i) ↔ ∀ j, j ≠ i → π j x = 0 := by
  constructor
  · rintro ⟨y, rfl⟩ j hj
    rw [apply_apply h, ite_eq_right hj]
  · intro hx
    refine ⟨x, ?_⟩
    conv_rhs => rw [← sum_apply h x]
    rw [sum_eq_single i (fun j _ hj => hx j hj) (by simp)]

/-- **The eigenspaces of `T = ∑ cᵢ πᵢ`**: `T x = a x` iff `πᵢ x = 0` whenever `cᵢ ≠ a`. -/
theorem apply_eq_smul_iff (h : CompleteOrthogonalIdempotents π) (c : ι → ℂ) {T : Module.End ℂ M}
    (hT : T = ∑ i, c i • π i) (a : ℂ) (x : M) :
    T x = a • x ↔ ∀ i, c i ≠ a → π i x = 0 := by
  have hπT : ∀ i, π i (T x) = c i • π i x := by
    intro i
    simp only [hT, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, apply_apply h,
      smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
  constructor
  · intro hx i hi
    have e := hπT i
    rw [hx, map_smul] at e
    have e' : (a - c i) • π i x = 0 := by rw [sub_smul, e, sub_self]
    exact (smul_eq_zero.1 e').resolve_left (sub_ne_zero.2 (Ne.symm hi))
  · intro hx
    rw [hT, LinearMap.sum_apply]
    conv_rhs => rw [← sum_apply h x]
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : c i = a
    · simp [hi]
    · simp [hx i hi]

private theorem sum_smul_mul_apply (h : CompleteOrthogonalIdempotents π) (c : ι → ℂ) (i : ι) (x : M) :
    ∑ j, c j • (π j * π i) x = c i • π i x := by
  simp only [mul_apply_eq_comp, apply_apply h, smul_ite, smul_zero, sum_ite_eq', mem_univ, ite_true]

omit [DecidableEq ι] in
/-- A vector killed by every projection is zero. -/
private theorem eq_zero_of_forall (h : CompleteOrthogonalIdempotents π) {x : M} (hx : ∀ i, π i x = 0) :
    x = 0 := by
  rw [← sum_apply h x]; exact sum_eq_zero fun i _ => hx i

end CompleteOrthogonalIdempotents

namespace CliffordGens

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : CliffordGens R (n + n))

/-! ## The idempotents `Iⱼ`, `Kⱼ` -/

/-- **The idempotent `Kⱼ = 𝔣ⱼ†𝔣ⱼ`**. -/
def dualWittIdem (j : Fin n) : R := S.wittDagger j * S.witt j

private theorem witt_wittDagger_witt (j : Fin n) :
    S.witt j * S.wittDagger j * S.witt j = S.witt j := by
  have h := S.wittDagger_mul_witt j j
  simp only [↓reduceIte] at h
  rw [mul_assoc, h, mul_sub, mul_one, ← mul_assoc, S.witt_mul_self, zero_mul, sub_zero]

private theorem wittDagger_witt_wittDagger (j : Fin n) :
    S.wittDagger j * S.witt j * S.wittDagger j = S.wittDagger j := by
  have h := S.wittDagger_mul_witt j j
  simp only [↓reduceIte] at h
  rw [h, sub_mul, one_mul, mul_assoc, S.wittDagger_mul_self, mul_zero, sub_zero]

private theorem wittIdem_add_dualWittIdem (j : Fin n) : S.wittIdem j + S.dualWittIdem j = 1 := by
  simpa [wittIdem, dualWittIdem] using S.witt_mul_wittDagger_add j j

theorem wittIdem_mul_self (j : Fin n) : S.wittIdem j * S.wittIdem j = S.wittIdem j := by
  rw [wittIdem, ← mul_assoc, S.witt_wittDagger_witt]

theorem dualWittIdem_mul_self (j : Fin n) :
    S.dualWittIdem j * S.dualWittIdem j = S.dualWittIdem j := by
  rw [dualWittIdem, ← mul_assoc, S.wittDagger_witt_wittDagger]

theorem wittIdem_mul_dualWittIdem (j : Fin n) : S.wittIdem j * S.dualWittIdem j = 0 := by
  rw [wittIdem, dualWittIdem, mul_assoc, ← mul_assoc (S.wittDagger j), S.wittDagger_mul_self,
    zero_mul, mul_zero]

theorem dualWittIdem_mul_wittIdem (j : Fin n) : S.dualWittIdem j * S.wittIdem j = 0 := by
  rw [wittIdem, dualWittIdem, mul_assoc, ← mul_assoc (S.witt j), S.witt_mul_self, zero_mul,
    mul_zero]

omit [Algebra ℂ R] in
private theorem commute_mul_of_anticomm {a b c : R} (hb : a * b = -(b * a))
    (hc : a * c = -(c * a)) :
    Commute a (b * c) := by
  show a * (b * c) = b * c * a
  rw [← mul_assoc, hb, neg_mul, mul_assoc, hc, mul_neg, neg_neg, mul_assoc]

/-- The Witt elements of index `j` anticommute with those of index `k ≠ j`. -/
private theorem witt_anticomm_of_ne {j k : Fin n} (h : j ≠ k) :
    S.witt j * S.witt k = -(S.witt k * S.witt j) ∧
      S.witt j * S.wittDagger k = -(S.wittDagger k * S.witt j) ∧
      S.wittDagger j * S.witt k = -(S.witt k * S.wittDagger j) ∧
      S.wittDagger j * S.wittDagger k = -(S.wittDagger k * S.wittDagger j) := by
  have h1 := S.witt_mul_wittDagger_add j k
  have h2 := S.witt_mul_wittDagger_add k j
  simp only [h, Ne.symm h, ↓reduceIte] at h1 h2
  exact ⟨S.witt_mul_witt j k, eq_neg_of_add_eq_zero_left h1,
    by rw [eq_neg_of_add_eq_zero_left h2, neg_neg], S.wittDagger_mul_wittDagger j k⟩

private theorem commute_witt_pair {j k : Fin n} (h : j ≠ k) (x : R)
    (hx : x = S.witt j ∨ x = S.wittDagger j) :
    Commute x (S.wittIdem k) ∧ Commute x (S.dualWittIdem k) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.witt_anticomm_of_ne h
  rcases hx with rfl | rfl
  · exact ⟨commute_mul_of_anticomm h1 h2, commute_mul_of_anticomm h2 h1⟩
  · exact ⟨commute_mul_of_anticomm h3 h4, commute_mul_of_anticomm h4 h3⟩

/-- `Iⱼ`, `Kⱼ` commute with `Iₖ`, `Kₖ`. -/
theorem commute_idem (j k : Fin n) :
    Commute (S.wittIdem j) (S.wittIdem k) ∧ Commute (S.wittIdem j) (S.dualWittIdem k) ∧
      Commute (S.dualWittIdem j) (S.wittIdem k) ∧
        Commute (S.dualWittIdem j) (S.dualWittIdem k) := by
  by_cases h : j = k
  · subst h
    refine ⟨Commute.refl _, ?_, ?_, Commute.refl _⟩
    · show _ * _ = _ * _; rw [S.wittIdem_mul_dualWittIdem, S.dualWittIdem_mul_wittIdem]
    · show _ * _ = _ * _; rw [S.wittIdem_mul_dualWittIdem, S.dualWittIdem_mul_wittIdem]
  · have a := S.commute_witt_pair h _ (Or.inl rfl)
    have b := S.commute_witt_pair h _ (Or.inr rfl)
    exact ⟨a.1.mul_left b.1, a.2.mul_left b.2, b.1.mul_left a.1, b.2.mul_left a.2⟩

/-! ### The commutative algebra of the idempotents -/

private def idemSet : Set R := Set.range S.wittIdem ∪ Set.range S.dualWittIdem

private theorem idemSet_pairwise : S.idemSet.Pairwise Commute := by
  rintro x (⟨j, rfl⟩ | ⟨j, rfl⟩) y (⟨k, rfl⟩ | ⟨k, rfl⟩) -
  · exact (S.commute_idem j k).1
  · exact (S.commute_idem j k).2.1
  · exact (S.commute_idem j k).2.2.1
  · exact (S.commute_idem j k).2.2.2

private abbrev idemAlg : Subalgebra ℂ R := Algebra.adjoin ℂ S.idemSet

private theorem idemAlg_isMulCommutative : IsMulCommutative S.idemAlg :=
  Algebra.isMulCommutative_adjoin ℂ S.idemSet_pairwise

attribute [local instance] idemAlg_isMulCommutative

open scoped IsMulCommutative

private def idemI (j : Fin n) : S.idemAlg := ⟨S.wittIdem j, Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)⟩

private def idemK (j : Fin n) : S.idemAlg :=
  ⟨S.dualWittIdem j, Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)⟩

private def idemQ (A : Finset (Fin n)) (j : Fin n) : S.idemAlg :=
  if j ∈ A then S.idemI j else S.idemK j

private theorem idemQ_mul_idemQ (A B : Finset (Fin n)) (j : Fin n) :
    S.idemQ A j * S.idemQ B j = if (j ∈ A ↔ j ∈ B) then S.idemQ A j else 0 := by
  unfold idemQ
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B <;> simp only [hA, hB, ↓reduceIte, iff_true,
    iff_false, not_true] <;> apply Subtype.ext <;>
    simp [idemI, idemK, S.wittIdem_mul_self, S.dualWittIdem_mul_self, S.wittIdem_mul_dualWittIdem,
      S.dualWittIdem_mul_wittIdem]

private theorem prodQ_mul_prodQ (A B : Finset (Fin n)) :
    (∏ j, S.idemQ A j) * ∏ j, S.idemQ B j = if A = B then ∏ j, S.idemQ A j else 0 := by
  rw [← prod_mul_distrib]
  split_ifs with hAB
  · subst hAB; simp [idemQ_mul_idemQ]
  · obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ A ↔ j ∈ B) := by
      by_contra hc; push Not at hc; exact hAB (Finset.ext hc)
    exact prod_eq_zero (mem_univ j) (by rw [idemQ_mul_idemQ, ite_eq_right hj])

private theorem sum_prodQ : ∑ A : Finset (Fin n), ∏ j, S.idemQ A j = 1 := by
  have h1 : ∏ j : Fin n, (S.idemI j + S.idemK j) = 1 := by
    refine prod_eq_one fun j _ => Subtype.ext ?_
    simp [idemI, idemK, S.wittIdem_add_dualWittIdem]
  rw [← h1, prod_add, ← powerset_univ]
  refine sum_congr rfl fun A _ => ?_
  simp only [idemQ]
  rw [prod_ite]
  congr 1
  · congr 1; ext; simp
  · congr 1; ext; simp

private theorem prodQ_mul_idemK (A : Finset (Fin n)) (i : Fin n) :
    (∏ j, S.idemQ A j) * S.idemK i = if i ∈ A then 0 else ∏ j, S.idemQ A j := by
  rw [← mul_prod_erase univ _ (mem_univ i), mul_right_comm]
  have : S.idemQ A i * S.idemK i = if i ∈ A then 0 else S.idemQ A i := by
    unfold idemQ
    split_ifs <;> apply Subtype.ext <;>
      simp [idemI, idemK, S.wittIdem_mul_dualWittIdem, S.dualWittIdem_mul_self]
  rw [this]; split_ifs <;> simp

private theorem prodQ_mul_idemI (A : Finset (Fin n)) (i : Fin n) :
    (∏ j, S.idemQ A j) * S.idemI i = if i ∈ A then ∏ j, S.idemQ A j else 0 := by
  rw [← mul_prod_erase univ _ (mem_univ i), mul_right_comm]
  have : S.idemQ A i * S.idemI i = if i ∈ A then S.idemQ A i else 0 := by
    unfold idemQ
    split_ifs <;> apply Subtype.ext <;>
      simp [idemI, idemK, S.wittIdem_mul_self, S.dualWittIdem_mul_wittIdem]
  rw [this]; split_ifs <;> simp

/-! ### The spinor idempotents `P_A` -/

/-- **The idempotent `P_A = ∏_{j ∈ A} Iⱼ ∏_{j ∉ A} Kⱼ`**, the factors in the order of `j`
(they commute). -/
def spinorIdem (A : Finset (Fin n)) : R :=
  (List.ofFn fun j => if j ∈ A then S.wittIdem j else S.dualWittIdem j).prod

private theorem spinorIdem_eq_coe (A : Finset (Fin n)) :
    S.spinorIdem A = ((∏ j, S.idemQ A j : S.idemAlg) : R) := by
  rw [← List.prod_ofFn, ← S.idemAlg.val_apply, map_list_prod, List.map_ofFn, spinorIdem]
  congr 1
  refine List.ofFn_inj.2 (funext fun j => ?_)
  simp only [Function.comp_apply, idemQ]
  split_ifs <;> rfl

private theorem spinorIdem_mul_spinorIdem (A B : Finset (Fin n)) :
    S.spinorIdem A * S.spinorIdem B = if A = B then S.spinorIdem A else 0 := by
  rw [S.spinorIdem_eq_coe, S.spinorIdem_eq_coe, ← Subalgebra.coe_mul, prodQ_mul_prodQ]
  split_ifs <;> rfl

theorem sum_spinorIdem : ∑ A, S.spinorIdem A = 1 := by
  simp_rw [S.spinorIdem_eq_coe]
  simpa using congrArg (fun x : S.idemAlg => (x : R)) S.sum_prodQ

/-- **`P_A` is a complete family of orthogonal idempotents**: `P_A P_B = δ_{AB} P_A`,
`∑ P_A = 1`. -/
theorem spinorIdem_complete : CompleteOrthogonalIdempotents S.spinorIdem :=
  ⟨⟨fun A => by
      show _ * _ = _; simp [spinorIdem_mul_spinorIdem],
    fun A B h => by simp only; rw [spinorIdem_mul_spinorIdem, ite_eq_right h]⟩,
    S.sum_spinorIdem⟩

private theorem coe_idemK_mul (A : Finset (Fin n)) (i : Fin n) :
    S.spinorIdem A * S.dualWittIdem i = S.dualWittIdem i * S.spinorIdem A := by
  rw [S.spinorIdem_eq_coe, show S.dualWittIdem i = (S.idemK i : R) from rfl, ← Subalgebra.coe_mul,
    ← Subalgebra.coe_mul, mul_comm]

private theorem coe_idemI_mul (A : Finset (Fin n)) (i : Fin n) :
    S.spinorIdem A * S.wittIdem i = S.wittIdem i * S.spinorIdem A := by
  rw [S.spinorIdem_eq_coe, show S.wittIdem i = (S.idemI i : R) from rfl, ← Subalgebra.coe_mul,
    ← Subalgebra.coe_mul, mul_comm]

private theorem spinorIdem_mul_dualWittIdem (A : Finset (Fin n)) (i : Fin n) :
    S.spinorIdem A * S.dualWittIdem i = if i ∈ A then 0 else S.spinorIdem A := by
  rw [S.spinorIdem_eq_coe, show S.dualWittIdem i = (S.idemK i : R) from rfl, ← Subalgebra.coe_mul,
    prodQ_mul_idemK]
  split_ifs <;> rfl

private theorem spinorIdem_mul_wittIdem (A : Finset (Fin n)) (i : Fin n) :
    S.spinorIdem A * S.wittIdem i = if i ∈ A then S.spinorIdem A else 0 := by
  rw [S.spinorIdem_eq_coe, show S.wittIdem i = (S.idemI i : R) from rfl, ← Subalgebra.coe_mul,
    prodQ_mul_idemI]
  split_ifs <;> rfl

theorem spinElt_eq_sum : S.spinElt = ∑ i, S.dualWittIdem i := rfl

theorem spinEltC_eq_sum : S.spinEltC = ∑ i, S.wittIdem i := rfl

private theorem sum_ite_mem_smul (A : Finset (Fin n)) (x : R) :
    (∑ i, if i ∈ A then (0 : R) else x) = ((Aᶜ.card : ℕ) : ℂ) • x := by
  rw [sum_ite, sum_const_zero, zero_add, sum_const, Nat.cast_smul_eq_nsmul]
  congr 2; ext; simp

private theorem sum_ite_mem_smul' (A : Finset (Fin n)) (x : R) :
    (∑ i, if i ∈ A then x else 0) = ((A.card : ℕ) : ℂ) • x := by
  rw [sum_ite, sum_const_zero, add_zero, sum_const, Nat.cast_smul_eq_nsmul]
  congr 2; ext; simp

/-- **`P_A β = |Aᶜ| P_A`**. -/
theorem spinorIdem_mul_spinElt (A : Finset (Fin n)) :
    S.spinorIdem A * S.spinElt = ((Aᶜ.card : ℕ) : ℂ) • S.spinorIdem A := by
  rw [spinElt_eq_sum, mul_sum]
  simp_rw [spinorIdem_mul_dualWittIdem]
  exact sum_ite_mem_smul A _

theorem spinElt_mul_spinorIdem (A : Finset (Fin n)) :
    S.spinElt * S.spinorIdem A = ((Aᶜ.card : ℕ) : ℂ) • S.spinorIdem A := by
  rw [spinElt_eq_sum, sum_mul]
  simp_rw [← coe_idemK_mul, spinorIdem_mul_dualWittIdem]
  exact sum_ite_mem_smul A _

/-- **`βᶜ P_A = |A| P_A`**. -/
theorem spinEltC_mul_spinorIdem (A : Finset (Fin n)) :
    S.spinEltC * S.spinorIdem A = ((A.card : ℕ) : ℂ) • S.spinorIdem A := by
  rw [spinEltC_eq_sum, sum_mul]
  simp_rw [← coe_idemI_mul, spinorIdem_mul_wittIdem]
  exact sum_ite_mem_smul' A _

/-! ## Spinor spaces and dual spinor spaces -/

/-- **The spinor space `𝕊_A = R P_A`**, `P_A = ∏_{j ∈ A} Iⱼ ∏_{j ∉ A} Kⱼ`. -/
def spinorSpace (A : Finset (Fin n)) : Submodule ℂ R :=
  LinearMap.range (LinearMap.mulRight ℂ (S.spinorIdem A))

/-- **The dual spinor space `𝕋_A = P_A R`**. -/
def dualSpinorSpace (A : Finset (Fin n)) : Submodule ℂ R :=
  LinearMap.range (LinearMap.mulLeft ℂ (S.spinorIdem A))

private theorem rightProj_complete :
    CompleteOrthogonalIdempotents fun A => LinearMap.mulRight ℂ (S.spinorIdem A) :=
  ⟨⟨fun A => LinearMap.ext fun x => by
      simp [mul_assoc, spinorIdem_mul_spinorIdem],
    fun A B h => LinearMap.ext fun x => by
      simp [mul_assoc, spinorIdem_mul_spinorIdem, Ne.symm h]⟩,
    LinearMap.ext fun x => by simp [LinearMap.sum_apply, ← mul_sum, sum_spinorIdem]⟩

private theorem leftProj_complete :
    CompleteOrthogonalIdempotents fun A => LinearMap.mulLeft ℂ (S.spinorIdem A) :=
  ⟨⟨fun A => LinearMap.ext fun x => by
      simp [← mul_assoc, spinorIdem_mul_spinorIdem],
    fun A B h => LinearMap.ext fun x => by
      simp [← mul_assoc, spinorIdem_mul_spinorIdem, h]⟩,
    LinearMap.ext fun x => by simp [LinearMap.sum_apply, ← sum_mul, sum_spinorIdem]⟩

private theorem mem_spinorSpace_iff (A : Finset (Fin n)) (x : R) :
    x ∈ S.spinorSpace A ↔ x * S.spinorIdem A = x := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [mul_assoc, spinorIdem_mul_spinorIdem]
  · exact fun h => ⟨x, h⟩

private theorem mem_dualSpinorSpace_iff (A : Finset (Fin n)) (x : R) :
    x ∈ S.dualSpinorSpace A ↔ S.spinorIdem A * x = x := by
  constructor
  · rintro ⟨y, rfl⟩
    simp [← mul_assoc, spinorIdem_mul_spinorIdem]
  · exact fun h => ⟨x, h⟩

/-- **[BDeSS11b, Lemma 3.2]**: `σβ = sσ` on `𝕊_A`, `s = |Aᶜ|`. -/
theorem mul_spinElt_of_mem_spinorSpace {A : Finset (Fin n)} {x : R} (hx : x ∈ S.spinorSpace A) :
    x * S.spinElt = ((Aᶜ.card : ℕ) : ℂ) • x := by
  rw [mem_spinorSpace_iff] at hx
  rw [← hx, mul_assoc, spinorIdem_mul_spinElt, mul_smul_comm]

/-- **[BDeSS11b, Lemma 3.4]**: `βᶜτ = vτ` on `𝕋_A`, `v = |A|`. -/
theorem spinEltC_mul_of_mem_dualSpinorSpace {A : Finset (Fin n)} {x : R}
    (hx : x ∈ S.dualSpinorSpace A) : S.spinEltC * x = ((A.card : ℕ) : ℂ) • x := by
  rw [mem_dualSpinorSpace_iff] at hx
  rw [← hx, ← mul_assoc, spinEltC_mul_spinorIdem, smul_mul_assoc]

/-- **`R = ⊕_A 𝕊_A`**. -/
theorem isInternal_spinorSpace : DirectSum.IsInternal S.spinorSpace :=
  CompleteOrthogonalIdempotents.isInternal S.rightProj_complete id _
    fun A x => CompleteOrthogonalIdempotents.mem_range_iff S.rightProj_complete A x

/-- **`R = ⊕_A 𝕋_A`**. -/
theorem isInternal_dualSpinorSpace : DirectSum.IsInternal S.dualSpinorSpace :=
  CompleteOrthogonalIdempotents.isInternal S.leftProj_complete id _
    fun A x => CompleteOrthogonalIdempotents.mem_range_iff S.leftProj_complete A x

/-- **`𝕊^{(s)} = ⊕_{|Aᶜ| = s} 𝕊_A`**. -/
def spinorPart (s : ℕ) : Submodule ℂ R := ⨆ A, ⨆ (_ : Aᶜ.card = s), S.spinorSpace A

/-- **`𝕋^{(v)} = ⊕_{|A| = v} 𝕋_A`**. -/
def dualSpinorPart (v : ℕ) : Submodule ℂ R := ⨆ A, ⨆ (_ : A.card = v), S.dualSpinorSpace A

private theorem mulRight_spinElt_eq :
    LinearMap.mulRight ℂ S.spinElt =
      ∑ A, ((Aᶜ.card : ℕ) : ℂ) • LinearMap.mulRight ℂ (S.spinorIdem A) := by
  ext x
  simp only [LinearMap.mulRight_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  conv_lhs => rw [← mul_one x, ← S.sum_spinorIdem, mul_sum, sum_mul]
  refine sum_congr rfl fun A _ => ?_
  rw [mul_assoc, spinorIdem_mul_spinElt, mul_smul_comm]

private theorem mulLeft_spinEltC_eq :
    LinearMap.mulLeft ℂ S.spinEltC =
      ∑ A, ((A.card : ℕ) : ℂ) • LinearMap.mulLeft ℂ (S.spinorIdem A) := by
  ext x
  simp only [LinearMap.mulLeft_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  conv_lhs => rw [← one_mul x, ← S.sum_spinorIdem, sum_mul, mul_sum]
  refine sum_congr rfl fun A _ => ?_
  rw [← mul_assoc, spinEltC_mul_spinorIdem, smul_mul_assoc]

/-- **[BDeSS11b, Corollary 3.3]**: `𝕊^{(s)}` is the eigenspace of `β` acting on the right with
eigenvalue `s`. -/
theorem mem_spinorPart_iff (s : ℕ) (x : R) : x ∈ S.spinorPart s ↔ x * S.spinElt = (s : ℂ) • x := by
  rw [spinorPart]; unfold spinorSpace
  rw [CompleteOrthogonalIdempotents.mem_iSup_iff S.rightProj_complete id _
    (fun A x => CompleteOrthogonalIdempotents.mem_range_iff S.rightProj_complete A x),
    ← LinearMap.mulRight_apply (R := ℂ),
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.rightProj_complete _ S.mulRight_spinElt_eq]
  simp [Nat.cast_inj]

/-- **[BDeSS11b, Corollary 3.5]**: `𝕋^{(v)}` is the eigenspace of `βᶜ` acting on the left with
eigenvalue `v`. -/
theorem mem_dualSpinorPart_iff (v : ℕ) (x : R) :
    x ∈ S.dualSpinorPart v ↔ S.spinEltC * x = (v : ℂ) • x := by
  rw [dualSpinorPart]; unfold dualSpinorSpace
  rw [CompleteOrthogonalIdempotents.mem_iSup_iff S.leftProj_complete id _
    (fun A x => CompleteOrthogonalIdempotents.mem_range_iff S.leftProj_complete A x),
    ← LinearMap.mulLeft_apply (R := ℂ),
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.leftProj_complete _ S.mulLeft_spinEltC_eq]
  simp [Nat.cast_inj]

omit S in
/-- There are `C(n, v)` subsets `A` with `|A| = v`. -/
theorem card_filter_card_eq (v : ℕ) :
    (univ.filter fun A : Finset (Fin n) => A.card = v).card = n.choose v := by
  rw [show (univ.filter fun A : Finset (Fin n) => A.card = v) = powersetCard v univ by
    ext; simp, card_powersetCard, card_univ, Fintype.card_fin]

omit S in
/-- There are `C(n, s)` subsets `A` with `|Aᶜ| = s`. -/
theorem card_filter_card_compl_eq (s : ℕ) :
    (univ.filter fun A : Finset (Fin n) => Aᶜ.card = s).card = n.choose s := by
  rw [← card_filter_card_eq s, show (univ.filter fun A : Finset (Fin n) => Aᶜ.card = s) =
    (univ.filter fun A : Finset (Fin n) => A.card = s).map ⟨compl, compl_injective⟩ by
      ext A; simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      exact ⟨fun h => ⟨Aᶜ, h, compl_compl A⟩, by rintro ⟨B, h, rfl⟩; rwa [compl_compl]⟩,
    card_map]

private theorem eq_zero_of_spinEltC_mul {x : R} {c : ℂ} (hc : ∀ v : ℕ, v ≤ n → (v : ℂ) ≠ c)
    (h : S.spinEltC * x = c • x) : x = 0 := by
  rw [← LinearMap.mulLeft_apply (R := ℂ),
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.leftProj_complete _ S.mulLeft_spinEltC_eq]
    at h
  exact CompleteOrthogonalIdempotents.eq_zero_of_forall S.leftProj_complete fun A =>
    h A (hc _ (by simpa using card_le_univ A))

private theorem eq_zero_of_mul_spinElt {x : R} {c : ℂ} (hc : ∀ s : ℕ, s ≤ n → (s : ℂ) ≠ c)
    (h : x * S.spinElt = c • x) : x = 0 := by
  rw [← LinearMap.mulRight_apply (R := ℂ),
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.rightProj_complete _ S.mulRight_spinElt_eq]
    at h
  exact CompleteOrthogonalIdempotents.eq_zero_of_forall S.rightProj_complete fun A =>
    h A (hc _ (by simpa using card_le_univ Aᶜ))

/-! ## The homogeneous parts and the exact sequences -/

/-- **The homogeneous part `𝕊_A^{(v)} = 𝕊_A ∩ 𝕋^{(v)}`**. -/
def spinorHomPart (A : Finset (Fin n)) (v : ℕ) : Submodule ℂ R :=
  S.spinorSpace A ⊓ S.dualSpinorPart v

/-- **The homogeneous part `𝕋_A^{(s)} = 𝕋_A ∩ 𝕊^{(s)}`**. -/
def dualSpinorHomPart (A : Finset (Fin n)) (s : ℕ) : Submodule ℂ R :=
  S.dualSpinorSpace A ⊓ S.spinorPart s

private theorem witt_mul_spinElt' (j : Fin n) :
    S.witt j * S.spinElt = S.spinElt * S.witt j + S.witt j := by
  have := (S.witt_comm_spinElt j).1
  rw [sub_eq_iff_eq_add] at this; rw [this]; abel

private theorem wittDagger_mul_spinElt' (j : Fin n) :
    S.wittDagger j * S.spinElt = S.spinElt * S.wittDagger j - S.wittDagger j := by
  have := (S.witt_comm_spinElt j).2
  rw [sub_eq_iff_eq_add] at this; rw [this]; abel

private theorem mul_mem_spinorSpace {A : Finset (Fin n)} {x : R} (hx : x ∈ S.spinorSpace A)
    (y : R) : y * x ∈ S.spinorSpace A := by
  rw [mem_spinorSpace_iff] at hx ⊢; rw [mul_assoc, hx]

private theorem mem_dualSpinorSpace_mul {A : Finset (Fin n)} {x : R} (hx : x ∈ S.dualSpinorSpace A)
    (y : R) : x * y ∈ S.dualSpinorSpace A := by
  rw [mem_dualSpinorSpace_iff] at hx ⊢; rw [← mul_assoc, hx]

private theorem witt_mul_wittDagger_add_self (j : Fin n) :
    S.witt j * S.wittDagger j + S.wittDagger j * S.witt j = 1 := by
  simpa using S.witt_mul_wittDagger_add j j

/-- **`𝔣ⱼ : 𝕊_A^{(v)} → 𝕊_A^{(v+1)}`** under left multiplication. -/
theorem witt_mul_mem_spinorHomPart {A : Finset (Fin n)} {v : ℕ} {x : R}
    (hx : x ∈ S.spinorHomPart A v) (j : Fin n) : S.witt j * x ∈ S.spinorHomPart A (v + 1) := by
  refine Submodule.mem_inf.2 ⟨S.mul_mem_spinorSpace (Submodule.mem_inf.1 hx).1 _, ?_⟩
  have h := (S.mem_dualSpinorPart_iff v x).1 (Submodule.mem_inf.1 hx).2
  rw [mem_dualSpinorPart_iff, ← mul_assoc, spinEltC_mul_witt, add_mul, mul_assoc, h]
  push_cast; rw [mul_smul_comm, add_smul, one_smul]

/-- **`𝔣ⱼ† : 𝕊_A^{(v+1)} → 𝕊_A^{(v)}`** under left multiplication. -/
theorem wittDagger_mul_mem_spinorHomPart {A : Finset (Fin n)} {v : ℕ} {x : R}
    (hx : x ∈ S.spinorHomPart A (v + 1)) (j : Fin n) :
    S.wittDagger j * x ∈ S.spinorHomPart A v := by
  refine Submodule.mem_inf.2 ⟨S.mul_mem_spinorSpace (Submodule.mem_inf.1 hx).1 _, ?_⟩
  have h := (S.mem_dualSpinorPart_iff _ x).1 (Submodule.mem_inf.1 hx).2
  rw [mem_dualSpinorPart_iff, ← mul_assoc, spinEltC_mul_wittDagger, sub_mul, mul_assoc, h]
  push_cast; rw [mul_smul_comm, add_smul, one_smul, add_sub_cancel_right]

/-- **`𝔣ⱼ† 𝕊_A^{(0)} = 0`**. -/
theorem wittDagger_mul_eq_zero_of_mem {A : Finset (Fin n)} {x : R} (hx : x ∈ S.spinorHomPart A 0)
    (j : Fin n) : S.wittDagger j * x = 0 := by
  have h := (S.mem_dualSpinorPart_iff 0 x).1 (Submodule.mem_inf.1 hx).2
  refine S.eq_zero_of_spinEltC_mul (c := -1) (fun v _ => ?_) ?_
  · intro hv; have : (0 : ℝ) ≤ v := v.cast_nonneg
    have := congrArg Complex.re hv; simp at this; linarith
  · rw [← mul_assoc, spinEltC_mul_wittDagger, sub_mul, mul_assoc, h]; simp

/-- **`𝔣ⱼ 𝕊_A^{(n)} = 0`**. -/
theorem witt_mul_eq_zero_of_mem {A : Finset (Fin n)} {x : R} (hx : x ∈ S.spinorHomPart A n)
    (j : Fin n) : S.witt j * x = 0 := by
  have h := (Submodule.mem_inf.1 (S.witt_mul_mem_spinorHomPart hx j)).2
  rw [mem_dualSpinorPart_iff] at h
  refine S.eq_zero_of_spinEltC_mul (c := ((n + 1 : ℕ) : ℂ)) (fun v hv hv' => ?_) h
  rw [Nat.cast_inj] at hv'; omega

/-- **Exactness at `𝕊_A^{(v+1)}`**: the kernel of `𝔣ⱼ` is `𝔣ⱼ 𝕊_A^{(v)}`. -/
theorem exists_witt_mul_eq {A : Finset (Fin n)} {v : ℕ} {x : R} (hx : x ∈ S.spinorHomPart A (v + 1))
    (j : Fin n) (h0 : S.witt j * x = 0) : ∃ y ∈ S.spinorHomPart A v, S.witt j * y = x :=
  ⟨S.wittDagger j * x, S.wittDagger_mul_mem_spinorHomPart hx j, by
    rw [← mul_assoc]; conv_rhs => rw [← one_mul x, ← S.witt_mul_wittDagger_add_self j]
    rw [add_mul, mul_assoc (S.wittDagger j), h0, mul_zero, add_zero]⟩

/-- **Exactness at `𝕊_A^{(0)}`**: `𝔣ⱼ` is injective there. -/
theorem eq_zero_of_witt_mul_eq_zero {A : Finset (Fin n)} {x : R} (hx : x ∈ S.spinorHomPart A 0)
    (j : Fin n) (h0 : S.witt j * x = 0) : x = 0 := by
  rw [← one_mul x, ← S.witt_mul_wittDagger_add_self j, add_mul, mul_assoc, mul_assoc,
    S.wittDagger_mul_eq_zero_of_mem hx, h0]; simp

/-- **Exactness at `𝕊_A^{(v)}`** for `𝔣ⱼ†`: its kernel is `𝔣ⱼ† 𝕊_A^{(v+1)}`. -/
theorem exists_wittDagger_mul_eq {A : Finset (Fin n)} {v : ℕ} {x : R}
    (hx : x ∈ S.spinorHomPart A v) (j : Fin n) (h0 : S.wittDagger j * x = 0) :
    ∃ y ∈ S.spinorHomPart A (v + 1), S.wittDagger j * y = x :=
  ⟨S.witt j * x, S.witt_mul_mem_spinorHomPart hx j, by
    rw [← mul_assoc]; conv_rhs => rw [← one_mul x, ← S.witt_mul_wittDagger_add_self j]
    rw [add_mul, mul_assoc (S.witt j), h0, mul_zero, zero_add]⟩

/-- **`𝔣ⱼ : 𝕋_A^{(s)} → 𝕋_A^{(s+1)}`** under right multiplication. -/
theorem mul_witt_mem_dualSpinorHomPart {A : Finset (Fin n)} {s : ℕ} {x : R}
    (hx : x ∈ S.dualSpinorHomPart A s) (j : Fin n) :
    x * S.witt j ∈ S.dualSpinorHomPart A (s + 1) := by
  refine Submodule.mem_inf.2 ⟨S.mem_dualSpinorSpace_mul (Submodule.mem_inf.1 hx).1 _, ?_⟩
  have h := (S.mem_spinorPart_iff s x).1 (Submodule.mem_inf.1 hx).2
  rw [mem_spinorPart_iff, mul_assoc, witt_mul_spinElt', mul_add, ← mul_assoc, h]
  push_cast; rw [smul_mul_assoc, add_smul, one_smul]

/-- **`𝔣ⱼ† : 𝕋_A^{(s+1)} → 𝕋_A^{(s)}`** under right multiplication. -/
theorem mul_wittDagger_mem_dualSpinorHomPart {A : Finset (Fin n)} {s : ℕ} {x : R}
    (hx : x ∈ S.dualSpinorHomPart A (s + 1)) (j : Fin n) :
    x * S.wittDagger j ∈ S.dualSpinorHomPart A s := by
  refine Submodule.mem_inf.2 ⟨S.mem_dualSpinorSpace_mul (Submodule.mem_inf.1 hx).1 _, ?_⟩
  have h := (S.mem_spinorPart_iff _ x).1 (Submodule.mem_inf.1 hx).2
  rw [mem_spinorPart_iff, mul_assoc, wittDagger_mul_spinElt', mul_sub, ← mul_assoc, h]
  push_cast; rw [smul_mul_assoc, add_smul, one_smul, add_sub_cancel_right]

/-- **`𝕋_A^{(0)} 𝔣ⱼ† = 0`**. -/
theorem mul_wittDagger_eq_zero_of_mem {A : Finset (Fin n)} {x : R}
    (hx : x ∈ S.dualSpinorHomPart A 0) (j : Fin n) : x * S.wittDagger j = 0 := by
  have h := (S.mem_spinorPart_iff 0 x).1 (Submodule.mem_inf.1 hx).2
  refine S.eq_zero_of_mul_spinElt (c := -1) (fun v _ => ?_) ?_
  · intro hv; have : (0 : ℝ) ≤ v := v.cast_nonneg
    have := congrArg Complex.re hv; simp at this; linarith
  · rw [mul_assoc, wittDagger_mul_spinElt', mul_sub, ← mul_assoc, h]; simp

/-- **`𝕋_A^{(n)} 𝔣ⱼ = 0`**. -/
theorem mul_witt_eq_zero_of_mem {A : Finset (Fin n)} {x : R} (hx : x ∈ S.dualSpinorHomPart A n)
    (j : Fin n) : x * S.witt j = 0 := by
  have h := (Submodule.mem_inf.1 (S.mul_witt_mem_dualSpinorHomPart hx j)).2
  rw [mem_spinorPart_iff] at h
  refine S.eq_zero_of_mul_spinElt (c := ((n + 1 : ℕ) : ℂ)) (fun v hv hv' => ?_) h
  rw [Nat.cast_inj] at hv'; omega

/-- **Exactness at `𝕋_A^{(s+1)}`**: the kernel of `· 𝔣ⱼ` is `𝕋_A^{(s)} 𝔣ⱼ`. -/
theorem exists_mul_witt_eq {A : Finset (Fin n)} {s : ℕ} {x : R}
    (hx : x ∈ S.dualSpinorHomPart A (s + 1)) (j : Fin n) (h0 : x * S.witt j = 0) :
    ∃ y ∈ S.dualSpinorHomPart A s, y * S.witt j = x :=
  ⟨x * S.wittDagger j, S.mul_wittDagger_mem_dualSpinorHomPart hx j, by
    rw [mul_assoc]; conv_rhs => rw [← mul_one x, ← S.witt_mul_wittDagger_add_self j]
    rw [mul_add, ← mul_assoc x (S.witt j), h0, zero_mul, zero_add]⟩

/-- **Exactness at `𝕋_A^{(0)}`**: `· 𝔣ⱼ` is injective there. -/
theorem eq_zero_of_mul_witt_eq_zero {A : Finset (Fin n)} {x : R}
    (hx : x ∈ S.dualSpinorHomPart A 0) (j : Fin n) (h0 : x * S.witt j = 0) : x = 0 := by
  rw [← mul_one x, ← S.witt_mul_wittDagger_add_self j, mul_add, ← mul_assoc, ← mul_assoc,
    S.mul_wittDagger_eq_zero_of_mem hx, h0]; simp

/-- **Exactness at `𝕋_A^{(s)}`** for `· 𝔣ⱼ†`: its kernel is `𝕋_A^{(s+1)} 𝔣ⱼ†`. -/
theorem exists_mul_wittDagger_eq {A : Finset (Fin n)} {s : ℕ} {x : R}
    (hx : x ∈ S.dualSpinorHomPart A s) (j : Fin n) (h0 : x * S.wittDagger j = 0) :
    ∃ y ∈ S.dualSpinorHomPart A (s + 1), y * S.wittDagger j = x :=
  ⟨x * S.witt j, S.mul_witt_mem_dualSpinorHomPart hx j, by
    rw [mul_assoc]; conv_rhs => rw [← mul_one x, ← S.witt_mul_wittDagger_add_self j]
    rw [mul_add, ← mul_assoc x (S.wittDagger j), h0, zero_mul, add_zero]⟩

/-! ## The cells `𝕌^{(s,v)}` and the operators `𝒥`, `𝒦` -/

/-- **The cell `𝕌^{(s,v)} = 𝕊^{(s)} ∩ 𝕋^{(v)}`**. -/
def spinorCell (s v : ℕ) : Submodule ℂ R := S.spinorPart s ⊓ S.dualSpinorPart v

theorem mem_spinorCell_iff (s v : ℕ) (x : R) :
    x ∈ S.spinorCell s v ↔ x * S.spinElt = (s : ℂ) • x ∧ S.spinEltC * x = (v : ℂ) • x := by
  rw [spinorCell, Submodule.mem_inf, mem_spinorPart_iff, mem_dualSpinorPart_iff]

/-- The projections `x ↦ P_B x P_A`. -/
private def cellProj (AB : Finset (Fin n) × Finset (Fin n)) : Module.End ℂ R :=
  LinearMap.mulLeft ℂ (S.spinorIdem AB.2) * LinearMap.mulRight ℂ (S.spinorIdem AB.1)

private theorem cellProj_apply (AB : Finset (Fin n) × Finset (Fin n)) (x : R) :
    S.cellProj AB x = S.spinorIdem AB.2 * (x * S.spinorIdem AB.1) := rfl

private theorem cellProj_mul_apply (AB AB' : Finset (Fin n) × Finset (Fin n)) (x : R) :
    (S.cellProj AB * S.cellProj AB') x =
      (if AB.2 = AB'.2 then S.spinorIdem AB.2 else 0) * x *
        (if AB'.1 = AB.1 then S.spinorIdem AB'.1 else 0) := by
  rw [mul_apply_eq_comp, cellProj_apply, cellProj_apply, ← spinorIdem_mul_spinorIdem,
    ← spinorIdem_mul_spinorIdem]
  noncomm_ring

private theorem cellProj_complete : CompleteOrthogonalIdempotents S.cellProj := by
  refine ⟨⟨fun AB => LinearMap.ext fun x => ?_, fun AB AB' h => LinearMap.ext fun x => ?_⟩,
    LinearMap.ext fun x => ?_⟩
  · rw [cellProj_mul_apply]; simp [cellProj_apply, mul_assoc]
  · rw [cellProj_mul_apply]
    by_cases h2 : AB.2 = AB'.2
    · have h1 : AB'.1 ≠ AB.1 := fun h1 => h (Prod.ext h1.symm h2)
      simp [h1]
    · simp [h2]
  · simp only [LinearMap.sum_apply, cellProj_apply, Fintype.sum_prod_type, ← sum_mul,
      S.sum_spinorIdem, one_mul, ← mul_sum, mul_one, one_apply_eq_self]

private theorem mulRight_spinElt_eq_cell :
    LinearMap.mulRight ℂ S.spinElt = ∑ AB, ((AB.1ᶜ.card : ℕ) : ℂ) • S.cellProj AB := by
  ext x
  simp only [LinearMap.mulRight_apply, LinearMap.sum_apply, LinearMap.smul_apply, cellProj_apply,
    Fintype.sum_prod_type, ← smul_sum, ← sum_mul, S.sum_spinorIdem, one_mul]
  have := congrArg (fun T : Module.End ℂ R => T x) S.mulRight_spinElt_eq
  simpa [LinearMap.sum_apply] using this

private theorem mulLeft_spinEltC_eq_cell :
    LinearMap.mulLeft ℂ S.spinEltC = ∑ AB, ((AB.2.card : ℕ) : ℂ) • S.cellProj AB := by
  ext x
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [LinearMap.mulLeft_apply, LinearMap.sum_apply, LinearMap.smul_apply, cellProj_apply,
    ← smul_sum, ← mul_sum, S.sum_spinorIdem, mul_one]
  have := congrArg (fun T : Module.End ℂ R => T x) S.mulLeft_spinEltC_eq
  simpa [LinearMap.sum_apply] using this

private theorem forall_and_forall {ι : Type*} {P p q : ι → Prop} :
    ((∀ i, ¬ p i → P i) ∧ ∀ i, ¬ q i → P i) ↔ ∀ i, ¬ (p i ∧ q i) → P i := by
  constructor
  · rintro ⟨h1, h2⟩ i hi
    by_cases hp : p i
    · exact h2 i fun hq => hi ⟨hp, hq⟩
    · exact h1 i hp
  · intro h
    exact ⟨fun i hi => h i fun hpq => hi hpq.1, fun i hi => h i fun hpq => hi hpq.2⟩

private theorem mem_spinorCell_iff' (s v : ℕ) (x : R) :
    x ∈ S.spinorCell s v ↔ ∀ AB : Finset (Fin n) × Finset (Fin n),
      ¬ (AB.1ᶜ.card = s ∧ AB.2.card = v) → S.cellProj AB x = 0 := by
  rw [mem_spinorCell_iff, ← LinearMap.mulRight_apply (R := ℂ), ← LinearMap.mulLeft_apply (R := ℂ),
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.cellProj_complete _
      S.mulRight_spinElt_eq_cell,
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.cellProj_complete _
      S.mulLeft_spinEltC_eq_cell]
  simp only [ne_eq, Nat.cast_inj]
  exact forall_and_forall

/-- **[BDeSS11b, §3]**: `R = ⊕_{s, v = 0}^n 𝕌^{(s,v)}`. -/
theorem isInternal_spinorCell :
    DirectSum.IsInternal fun sv : Fin (n + 1) × Fin (n + 1) => S.spinorCell sv.1 sv.2 := by
  have hle : ∀ A : Finset (Fin n), A.card < n + 1 := fun A =>
    Nat.lt_succ_of_le ((card_le_univ A).trans (Fintype.card_fin n).le)
  refine CompleteOrthogonalIdempotents.isInternal S.cellProj_complete
    (fun AB => (⟨AB.1ᶜ.card, hle _⟩, ⟨AB.2.card, hle _⟩)) _ fun sv x => ?_
  rw [mem_spinorCell_iff']
  simp [Prod.ext_iff, Fin.ext_iff]

private theorem cellProj_sum_eq (c : Finset (Fin n) × Finset (Fin n) → ℂ) (x : R) :
    (∑ AB, c AB • S.cellProj AB) x = ∑ AB, c AB • S.cellProj AB x := by
  simp [LinearMap.sum_apply]

/-- `𝒥 = ∑ (|Aᶜ| + |B| − n) 𝓟_{A,B}`. -/
private theorem derivJ_eq_cell :
    S.derivJ = ∑ AB : Finset (Fin n) × Finset (Fin n),
      ((((AB.1ᶜ.card + AB.2.card : ℕ) : ℤ) - n : ℤ) : ℂ) • S.cellProj AB := by
  ext x
  have e1 := congrArg (fun T : Module.End ℂ R => T x) S.mulRight_spinElt_eq_cell
  have e2 := congrArg (fun T : Module.End ℂ R => T x) S.mulLeft_spinEltC_eq_cell
  have e3 := CompleteOrthogonalIdempotents.sum_apply S.cellProj_complete x
  simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, cellProj_sum_eq] at e1 e2
  rw [cellProj_sum_eq, derivJ_apply]
  have hβ : S.spinElt * x = (n : ℂ) • x - S.spinEltC * x := by
    rw [spinEltC_eq, sub_mul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; abel
  have e4 : (n : ℂ) • x = ∑ AB, (n : ℂ) • S.cellProj AB x := by rw [← smul_sum, e3]
  rw [hβ, e1, e2, e4, show ∀ a c b : R, a - (c - b) = a + b - c from fun a c b => by abel,
    ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun AB _ => ?_
  push_cast; module

/-- `𝒦 = ∑ (|B| − |Aᶜ|) 𝓟_{A,B}`. -/
private theorem squeezeK_eq_cell :
    S.squeezeK = ∑ AB : Finset (Fin n) × Finset (Fin n),
      ((((AB.2.card : ℕ) : ℤ) - (AB.1ᶜ.card : ℕ) : ℤ) : ℂ) • S.cellProj AB := by
  ext x
  have e1 := congrArg (fun T : Module.End ℂ R => T x) S.mulRight_spinElt_eq_cell
  have e2 := congrArg (fun T : Module.End ℂ R => T x) S.mulLeft_spinEltC_eq_cell
  simp only [LinearMap.mulRight_apply, LinearMap.mulLeft_apply, cellProj_sum_eq] at e1 e2
  rw [cellProj_sum_eq, (S.squeezeK_eq x).2.2.1, e1, e2, ← sum_sub_distrib]
  refine sum_congr rfl fun AB _ => ?_
  push_cast; module

/-- **[BDeSS11b, §4]**: `𝒥[μ] = (v + s − n)μ` on `𝕌^{(s,v)}`. -/
theorem derivJ_of_mem_spinorCell {s v : ℕ} {x : R} (hx : x ∈ S.spinorCell s v) :
    S.derivJ x = ((v : ℂ) + s - n) • x := by
  obtain ⟨h1, h2⟩ := (S.mem_spinorCell_iff s v x).1 hx
  rw [derivJ_apply, show S.spinElt * x = (n : ℂ) • x - S.spinEltC * x by
    rw [spinEltC_eq, sub_mul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]; abel, h1, h2]
  module

/-- **[BDeSS11b, §5]**: `𝒦[μ] = (v − s)μ` on `𝕌^{(s,v)}`. -/
theorem squeezeK_of_mem_spinorCell {s v : ℕ} {x : R} (hx : x ∈ S.spinorCell s v) :
    S.squeezeK x = ((v : ℂ) - s) • x := by
  obtain ⟨h1, h2⟩ := (S.mem_spinorCell_iff s v x).1 hx
  rw [(S.squeezeK_eq x).2.2.1, h1, h2, sub_smul]

/-- **`𝔸^{(j)} = ⊕_{v+s=j+n} 𝕌^{(s,v)}`**, on the anti-diagonal `v + s = j + n`. -/
def jSpace (j : ℤ) : Submodule ℂ R :=
  ⨆ sv : Fin (n + 1) × Fin (n + 1), ⨆ (_ : ((sv.2 : ℕ) : ℤ) + (sv.1 : ℕ) = j + n),
    S.spinorCell sv.1 sv.2

/-- **`𝔹^{(k)} = ⊕_{v−s=k} 𝕌^{(s,v)}`**, on the diagonal `v − s = k`. -/
def kSpace (k : ℤ) : Submodule ℂ R :=
  ⨆ sv : Fin (n + 1) × Fin (n + 1), ⨆ (_ : ((sv.2 : ℕ) : ℤ) - (sv.1 : ℕ) = k),
    S.spinorCell sv.1 sv.2

private theorem card_lt (A : Finset (Fin n)) : A.card < n + 1 :=
  Nat.lt_succ_of_le ((card_le_univ A).trans (Fintype.card_fin n).le)

private theorem mem_iSup_spinorCell_iff (p : Fin (n + 1) × Fin (n + 1) → Prop) (x : R) :
    x ∈ (⨆ sv, ⨆ (_ : p sv), S.spinorCell sv.1 sv.2) ↔ ∀ AB : Finset (Fin n) × Finset (Fin n),
      ¬ p (⟨AB.1ᶜ.card, card_lt _⟩, ⟨AB.2.card, card_lt _⟩) → S.cellProj AB x = 0 :=
  CompleteOrthogonalIdempotents.mem_iSup_iff S.cellProj_complete
    (fun AB => (⟨AB.1ᶜ.card, card_lt _⟩, ⟨AB.2.card, card_lt _⟩)) _
    (fun sv x => by rw [mem_spinorCell_iff']; simp [Prod.ext_iff, Fin.ext_iff]) p x

/-- **[BDeSS11b, §4]**: `𝔸^{(j)}` is the eigenspace of `𝒥` with eigenvalue `j`. -/
theorem mem_jSpace_iff (j : ℤ) (x : R) : x ∈ S.jSpace j ↔ S.derivJ x = (j : ℂ) • x := by
  rw [jSpace, mem_iSup_spinorCell_iff,
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.cellProj_complete _ S.derivJ_eq_cell]
  refine forall_congr' fun AB => imp_congr_left ?_
  rw [Ne, Int.cast_inj]
  push_cast
  omega

/-- **[BDeSS11b, §5]**: `𝔹^{(k)}` is the eigenspace of `𝒦` with eigenvalue `k`. -/
theorem mem_kSpace_iff (k : ℤ) (x : R) : x ∈ S.kSpace k ↔ S.squeezeK x = (k : ℂ) • x := by
  rw [kSpace, mem_iSup_spinorCell_iff,
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.cellProj_complete _ S.squeezeK_eq_cell]
  refine forall_congr' fun AB => imp_congr_left ?_
  rw [Ne, Int.cast_inj]

/-- **`ℂ^{(j,k)} = 𝔸^{(j)} ∩ 𝔹^{(k)}`**. -/
def jkSpace (j k : ℤ) : Submodule ℂ R := S.jSpace j ⊓ S.kSpace k

/-- **[BDeSS11b, §6]**: `ℂ^{(j,k)}` is the joint eigenspace of `𝒥` and `𝒦`. -/
theorem mem_jkSpace_iff (j k : ℤ) (x : R) :
    x ∈ S.jkSpace j k ↔ S.derivJ x = (j : ℂ) • x ∧ S.squeezeK x = (k : ℂ) • x := by
  rw [jkSpace, Submodule.mem_inf, mem_jSpace_iff, mem_kSpace_iff]

private theorem mem_jkSpace_iff' (j k : ℤ) (x : R) :
    x ∈ S.jkSpace j k ↔ ∀ AB : Finset (Fin n) × Finset (Fin n),
      ¬ ((((AB.1ᶜ.card + AB.2.card : ℕ) : ℤ) - n = j) ∧
        ((AB.2.card : ℕ) : ℤ) - (AB.1ᶜ.card : ℕ) = k)
        → S.cellProj AB x = 0 := by
  rw [mem_jkSpace_iff,
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.cellProj_complete _ S.derivJ_eq_cell,
    CompleteOrthogonalIdempotents.apply_eq_smul_iff S.cellProj_complete _ S.squeezeK_eq_cell]
  simp only [ne_eq, Int.cast_inj]
  exact forall_and_forall

/-- **[BDeSS11b, §6]**: `𝕊^{(s)} ∩ 𝕋^{(v)} = 𝕌^{(s,v)} = ℂ^{(v+s−n, v−s)}`. -/
theorem spinorCell_eq_jkSpace (s v : ℕ) :
    S.spinorCell s v = S.jkSpace ((v : ℤ) + s - n) ((v : ℤ) - s) := by
  ext x
  rw [mem_spinorCell_iff', mem_jkSpace_iff']
  refine forall_congr' fun AB => imp_congr_left (not_congr ?_)
  push_cast
  omega

/-- **[BDeSS11b, §6]**: `𝔸^{(j)} ∩ 𝔹^{(k)} = ℂ^{(j,k)} = 𝕌^{((n+j−k)/2, (n+j+k)/2)}`. -/
theorem jkSpace_eq_spinorCell {j k : ℤ} {s v : ℕ} (hs : 2 * (s : ℤ) = n + j - k)
    (hv : 2 * (v : ℤ) = n + j + k) : S.jkSpace j k = S.spinorCell s v := by
  rw [spinorCell_eq_jkSpace]
  congr 1 <;> omega

/-- **[BDeSS11b, §6]**: `R = ⊕_{j,k} ℂ^{(j,k)}`. -/
theorem isInternal_jkSpace : DirectSum.IsInternal fun jk : ℤ × ℤ => S.jkSpace jk.1 jk.2 :=
  CompleteOrthogonalIdempotents.isInternal S.cellProj_complete
    (fun AB => ((((AB.1ᶜ.card + AB.2.card : ℕ) : ℤ) - n),
      (((AB.2.card : ℕ) : ℤ) - (AB.1ᶜ.card : ℕ))))
    _ fun jk x => by rw [mem_jkSpace_iff']; simp [Prod.ext_iff]

private theorem cellProj_mem_jkSpace (AB : Finset (Fin n) × Finset (Fin n)) (x : R) :
    S.cellProj AB x ∈ S.jkSpace ((((AB.1ᶜ.card + AB.2.card : ℕ) : ℤ) - n))
      (((AB.2.card : ℕ) : ℤ) - (AB.1ᶜ.card : ℕ)) := by
  rw [mem_jkSpace_iff']
  intro AB' h
  rw [← mul_apply_eq_comp, (S.cellProj_complete.ortho fun e => h (e ▸ ⟨rfl, rfl⟩) :
    S.cellProj AB' * S.cellProj AB = 0)]
  rfl

/-- **[BDeSS11b, §6]**: `ℂ^{(j)} = ⊕_k ℂ^{(j,k)}`, `k` running from `|j| − n` to `n − |j|` in
steps of `2`. -/
theorem jSpace_eq_iSup_jkSpace (j : ℤ) :
    S.jSpace j = ⨆ k : ℤ, ⨆ (_ : |j| - n ≤ k ∧ k ≤ n - |j| ∧ Even ((n : ℤ) + j + k)),
      S.jkSpace j k := by
  refine le_antisymm (fun x hx => ?_) (iSup₂_le fun k _ => inf_le_left)
  have hx' := (S.mem_jkSpace_iff' j 0 x)
  rw [jSpace, mem_iSup_spinorCell_iff] at hx
  rw [← CompleteOrthogonalIdempotents.sum_apply S.cellProj_complete x]
  refine Submodule.sum_mem _ fun AB _ => ?_
  by_cases hj : (((AB.1ᶜ.card + AB.2.card : ℕ) : ℤ) - n) = j
  · have hA := card_le_univ AB.1ᶜ
    have hB := card_le_univ AB.2
    simp only [Fintype.card_fin] at hA hB
    refine Submodule.mem_iSup_of_mem (((AB.2.card : ℕ) : ℤ) - (AB.1ᶜ.card : ℕ))
      (Submodule.mem_iSup_of_mem ⟨?_, ?_, ?_⟩ (hj ▸ S.cellProj_mem_jkSpace AB x))
    · push_cast at hj ⊢; rcases abs_cases j with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    · push_cast at hj ⊢; rcases abs_cases j with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
    · exact ⟨(AB.2.card : ℤ), by push_cast at hj ⊢; omega⟩
  · rw [hx AB (by push_cast at hj ⊢; omega)]
    exact zero_mem _

/-- **[BDeSS11b, §6]**, corrected: `ℂ^{(j,k)} = {μ : ωμ = ½(j + k)μ, μω = ½(k − j)μ}`,
`ω = Ω/(2i)`. -/
theorem mem_jkSpace_iff_fundForm (j k : ℤ) (x : R) :
    x ∈ S.jkSpace j k ↔
      (1 / (2 * Complex.I)) • S.fundForm * x = (((j : ℂ) + k) / 2) • x ∧
        x * ((1 / (2 * Complex.I)) • S.fundForm) = (((k : ℂ) - j) / 2) • x := by
  rw [mem_jkSpace_iff, (S.derivJ_eq x).1, (S.squeezeK_eq x).2.2.2, ← (S.fundForm_div n rfl).1]
  set a := (1 / (2 * Complex.I)) • S.fundForm * x
  set b := x * ((1 / (2 * Complex.I)) • S.fundForm)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2
    · linear_combination (norm := module) (-1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · linear_combination (norm := module) h1 - h2
    · linear_combination (norm := module) h1 + h2

/-- **[BDeSS11b, Definition 4.1]**: `𝒥[λ] = [ω, λ] = [βᶜ, λ] = [λ, β] = βᶜλ + λβ − nλ`,
`ω = Ω/(2i)`. -/
theorem derivJ_eq_fundForm (x : R) :
    S.derivJ x = (1 / (2 * Complex.I)) • S.fundForm * x - x * ((1 / (2 * Complex.I)) • S.fundForm) ∧
      S.derivJ x = S.spinEltC * x - x * S.spinEltC ∧ S.derivJ x = x * S.spinElt - S.spinElt * x ∧
      S.derivJ x = S.spinEltC * x + x * S.spinElt - (n : R) * x := by
  refine ⟨by rw [(S.fundForm_div (n : ℂ) rfl).1]; exact (S.derivJ_eq x).1, (S.derivJ_eq x).2, rfl,
    by rw [derivJ_apply, spinEltC_eq, sub_mul]; abel⟩

/-- **[BDeSS11b, Definition 5.1]**: `𝒦[λ] = {ω, λ} = βᶜλ − λβ = nλ − {β, λ} = {βᶜ, λ} − nλ`. -/
theorem squeezeK_eq_fundForm (x : R) :
    S.squeezeK x =
        (1 / (2 * Complex.I)) • S.fundForm * x + x * ((1 / (2 * Complex.I)) • S.fundForm) ∧
      S.squeezeK x = S.spinEltC * x - x * S.spinElt ∧
      S.squeezeK x = (n : R) * x - (S.spinElt * x + x * S.spinElt) ∧
      S.squeezeK x = S.spinEltC * x + x * S.spinEltC - (n : R) * x := by
  refine ⟨by rw [(S.fundForm_div (n : ℂ) rfl).1]; exact (S.squeezeK_eq x).2.2.2,
    (S.squeezeK_eq x).2.2.1, (S.squeezeK_eq x).1, (S.squeezeK_eq x).2.1⟩

/-- **[BDeSS11b, Proposition 5.2]**: `𝒦[λμ] = 𝒦[λ]μ − λ𝒥[μ] = 𝒥[λ]μ + λ𝒦[μ]`. -/
theorem squeezeK_mul (x y : R) :
    S.squeezeK (x * y) = S.squeezeK x * y - x * S.derivJ y ∧
      S.squeezeK (x * y) = S.derivJ x * y + x * S.squeezeK y := by
  simp only [(S.squeezeK_eq _).2.2.2, (S.derivJ_eq _).1]
  constructor <;> noncomm_ring

/-- **[BDeSS11b, Proposition 5.3]**: `𝒥` and `𝒦` commute. -/
theorem derivJ_squeezeK_comm (x : R) : S.derivJ (S.squeezeK x) = S.squeezeK (S.derivJ x) := by
  rw [S.derivJ_eq_cell, S.squeezeK_eq_cell]
  simp only [cellProj_sum_eq, map_sum, map_smul]
  refine sum_congr rfl fun AB _ => ?_
  simp only [← mul_apply_eq_comp,
    CompleteOrthogonalIdempotents.sum_smul_mul_apply S.cellProj_complete]
  exact smul_comm _ _ _

/-! ## The Grassmann vectors and `⋀^{p,q}` -/

/-- The factor of index `j` of a Grassmann vector: `1`, `𝔣ⱼ†`, `𝔣ⱼ` or `𝔣ⱼ† ∧ 𝔣ⱼ`, as `j` lies in
neither, the first only, the second only or both of the two index sets. -/
def wittBlock (j : Fin n) : Bool → Bool → R
  | false, false => 1
  | true, false => S.wittDagger j
  | false, true => S.witt j
  | true, true => wedgeProd (S.wittDagger j) (S.witt j)

/-- **The Grassmann vector `𝔣†_A ∧ 𝔣_B`** (up to its sign): the ordered product over `j` of
`1`, `𝔣ⱼ†`, `𝔣ⱼ` or `𝔣ⱼ† ∧ 𝔣ⱼ`, as `j` lies in neither, `A` only, `B` only or both. -/
def grassmannVec (A B : Finset (Fin n)) : R :=
  (List.ofFn fun j => S.wittBlock j (decide (j ∈ A)) (decide (j ∈ B))).prod

/-- **The Grassmann part `⋀^{p,q}`**: the span of the `𝔣†_A ∧ 𝔣_B` with `|A| = p`, `|B| = q`. -/
def grassmannPart (p q : ℕ) : Submodule ℂ R :=
  Submodule.span ℂ {x | ∃ A B : Finset (Fin n), A.card = p ∧ B.card = q ∧ S.grassmannVec A B = x}

private theorem derivJ_ofFn_prod : ∀ {m : ℕ} (f : Fin m → R) (c : Fin m → ℂ),
    (∀ i, S.derivJ (f i) = c i • f i) →
      S.derivJ (List.ofFn f).prod = (∑ i, c i) • (List.ofFn f).prod
  | 0, f, c, _ => by simp [derivJ_apply]
  | m + 1, f, c, h => by
    rw [List.ofFn_succ, List.prod_cons, derivJ_mul, h 0,
      derivJ_ofFn_prod (fun i => f i.succ) (fun i => c i.succ) (fun i => h i.succ),
      Fin.sum_univ_succ, smul_mul_assoc, mul_smul_comm, add_smul]

private theorem derivJ_wittBlock (j : Fin n) (a b : Bool) :
    S.derivJ (S.wittBlock j a b) =
      ((if b then (1 : ℂ) else 0) - if a then 1 else 0) • S.wittBlock j a b := by
  cases a <;> cases b
  · simp [wittBlock, derivJ_apply]
  · simp [wittBlock, derivJ_witt]
  · simp [wittBlock, derivJ_wittDagger]
  · simp only [wittBlock, wedgeProd, map_smul, map_sub, derivJ_mul, derivJ_witt,
      derivJ_wittDagger]
    simp

/-- **[BDeSS11b, Proposition 4.4]**: `𝒥[𝔣†_A ∧ 𝔣_B] = (q − p) 𝔣†_A ∧ 𝔣_B`, `p = |A|`,
`q = |B|`. -/
theorem derivJ_grassmannVec (A B : Finset (Fin n)) :
    S.derivJ (S.grassmannVec A B) = ((B.card : ℂ) - A.card) • S.grassmannVec A B := by
  rw [grassmannVec, S.derivJ_ofFn_prod _ _ fun j => S.derivJ_wittBlock j _ _]
  congr 1
  rw [sum_sub_distrib]
  simp

/-- **`⋀^{p,q}` lies in the eigenspace of `𝒥` with eigenvalue `q − p`**. -/
theorem grassmannPart_le_eigenspace (p q : ℕ) :
    S.grassmannPart p q ≤ Module.End.eigenspace S.derivJ ((q : ℂ) - p) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨A, B, rfl, rfl, rfl⟩
  exact Module.End.mem_eigenspace_iff.2 (S.derivJ_grassmannVec A B)

/-! ### The Grassmann vectors span when the generators generate -/

theorem witt_mul_wittBlock_of_ne {i j : Fin n} (h : i ≠ j) (a b : Bool) :
    (∃ c : ℂ, S.witt i * S.wittBlock j a b = c • (S.wittBlock j a b * S.witt i)) ∧
      ∃ c : ℂ, S.wittDagger i * S.wittBlock j a b = c • (S.wittBlock j a b * S.wittDagger i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.witt_anticomm_of_ne h
  cases a <;> cases b
  · exact ⟨⟨1, by simp [wittBlock]⟩, ⟨1, by simp [wittBlock]⟩⟩
  · exact ⟨⟨-1, by simp [wittBlock, h1]⟩, ⟨-1, by simp [wittBlock, h3]⟩⟩
  · exact ⟨⟨-1, by simp [wittBlock, h2]⟩, ⟨-1, by simp [wittBlock, h4]⟩⟩
  · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
    · simp only [wittBlock, wedgeProd, one_smul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
      rw [(commute_mul_of_anticomm h2 h1).eq, (commute_mul_of_anticomm h1 h2).eq]
    · simp only [wittBlock, wedgeProd, one_smul, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]
      rw [(commute_mul_of_anticomm h4 h3).eq, (commute_mul_of_anticomm h3 h4).eq]

/-- Moving `x` into the `i`th factor of an ordered product, past the factors before it, each up to
a scalar. -/
private theorem mul_ofFn_prod_update : ∀ {m : ℕ} (f : Fin m → R) (x : R) (i : Fin m),
    (∀ j, j < i → ∃ c : ℂ, x * f j = c • (f j * x)) →
      ∃ c : ℂ, x * (List.ofFn f).prod = c • (List.ofFn (Function.update f i (x * f i))).prod
  | 0, _, _, i, _ => i.elim0
  | m + 1, f, x, i, h => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨1, ?_⟩
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, one_smul, ← mul_assoc,
        Function.update_self]
      congr 2
    | succ i =>
      obtain ⟨c0, hc0⟩ := h 0 (Fin.succ_pos i)
      obtain ⟨c, hc⟩ := mul_ofFn_prod_update (fun j => f j.succ) x i
        (fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj))
      refine ⟨c0 * c, ?_⟩
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, hc0, smul_mul_assoc, mul_assoc, hc,
        List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        mul_smul_comm, smul_smul]
      congr 3
      exact List.ofFn_inj.2 (funext fun j => by simp [Function.update_apply, Fin.succ_inj])

private def setMem (A : Finset (Fin n)) (i : Fin n) (a : Bool) : Finset (Fin n) :=
  if a then insert i A else A.erase i

private theorem update_blocks (A B : Finset (Fin n)) (i : Fin n) (a b : Bool) :
    Function.update (fun j => S.wittBlock j (decide (j ∈ A)) (decide (j ∈ B))) i
        (S.wittBlock i a b) =
      fun j => S.wittBlock j (decide (j ∈ setMem A i a)) (decide (j ∈ setMem B i b)) := by
  funext j
  by_cases h : j = i
  · subst h; cases a <;> cases b <;> simp [setMem]
  · rw [Function.update_of_ne h]
    cases a <;> cases b <;> simp [setMem, h]

private theorem ofFn_update_mem {V : Submodule ℂ R} (g : Fin n → R) (i : Fin n) {u w : R}
    (hu : (List.ofFn (Function.update g i u)).prod ∈ V)
    (hw : (List.ofFn (Function.update g i w)).prod ∈ V) (c d : ℂ) :
    (List.ofFn (Function.update g i (c • u + d • w))).prod ∈ V := by
  have e : ∀ y, (List.ofFn (Function.update g i y)).prod =
      MultilinearMap.mkPiAlgebraFin ℂ n R (Function.update g i y) := fun y =>
    (MultilinearMap.mkPiAlgebraFin_apply _).symm
  rw [e, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_smul, ← e, ← e]
  exact add_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ hw)

private theorem wedge_eq (j : Fin n) :
    wedgeProd (S.wittDagger j) (S.witt j) = S.wittDagger j * S.witt j - (1 / 2 : ℂ) • 1 ∧
      wedgeProd (S.wittDagger j) (S.witt j) = (1 / 2 : ℂ) • 1 - S.witt j * S.wittDagger j := by
  have h := S.witt_mul_wittDagger_add_self j
  rw [wedgeProd]
  constructor
  · rw [show S.witt j * S.wittDagger j = 1 - S.wittDagger j * S.witt j by rw [← h]; abel]; module
  · rw [show S.wittDagger j * S.witt j = 1 - S.witt j * S.wittDagger j by rw [← h]; abel]; module

/-- `𝔣ᵢ` times the factor of index `i`, a combination of the factors of index `i`. -/
private theorem witt_mul_wittBlock_self (i : Fin n) (a b : Bool) :
    ∃ (a₁ b₁ a₂ b₂ : Bool) (c d : ℂ), S.witt i * S.wittBlock i a b =
      c • S.wittBlock i a₁ b₁ + d • S.wittBlock i a₂ b₂ := by
  obtain ⟨e1, e2⟩ := S.wedge_eq i
  cases a <;> cases b
  · exact ⟨false, true, false, true, 1, 0, by simp [wittBlock]⟩
  · exact ⟨false, true, false, true, 0, 0, by simp [wittBlock, S.witt_mul_self]⟩
  · refine ⟨false, false, true, true, 1 / 2, -1, ?_⟩
    simp only [wittBlock, e2]; module
  · refine ⟨false, true, false, true, 1 / 2, 0, ?_⟩
    simp only [wittBlock, e1, mul_sub, ← mul_assoc, S.witt_wittDagger_witt, mul_smul_comm, mul_one]
    module

/-- `𝔣ᵢ†` times the factor of index `i`, a combination of the factors of index `i`. -/
private theorem wittDagger_mul_wittBlock_self (i : Fin n) (a b : Bool) :
    ∃ (a₁ b₁ a₂ b₂ : Bool) (c d : ℂ), S.wittDagger i * S.wittBlock i a b =
      c • S.wittBlock i a₁ b₁ + d • S.wittBlock i a₂ b₂ := by
  obtain ⟨e1, e2⟩ := S.wedge_eq i
  cases a <;> cases b
  · exact ⟨true, false, true, false, 1, 0, by simp [wittBlock]⟩
  · refine ⟨false, false, true, true, 1 / 2, 1, ?_⟩
    simp only [wittBlock, e1]; module
  · exact ⟨true, false, true, false, 0, 0, by simp [wittBlock, S.wittDagger_mul_self]⟩
  · refine ⟨true, false, true, false, -1 / 2, 0, ?_⟩
    simp only [wittBlock, e2, mul_sub, ← mul_assoc, S.wittDagger_witt_wittDagger, mul_smul_comm,
      mul_one]
    module

private theorem mul_grassmannVec_mem {y : R} (i : Fin n)
    (hpass : ∀ j a b, i ≠ j → ∃ c : ℂ, y * S.wittBlock j a b = c • (S.wittBlock j a b * y))
    (hself : ∀ a b, ∃ (a₁ b₁ a₂ b₂ : Bool) (c d : ℂ),
      y * S.wittBlock i a b = c • S.wittBlock i a₁ b₁ + d • S.wittBlock i a₂ b₂)
    (A B : Finset (Fin n)) :
    y * S.grassmannVec A B ∈ Submodule.span ℂ
      (Set.range fun AB : Finset (Fin n) × Finset (Fin n) => S.grassmannVec AB.1 AB.2) := by
  obtain ⟨c, hc⟩ := mul_ofFn_prod_update (fun j => S.wittBlock j (decide (j ∈ A)) (decide (j ∈ B)))
    y i fun j hj => hpass j _ _ (ne_of_gt hj)
  rw [grassmannVec, hc]
  refine Submodule.smul_mem _ _ ?_
  obtain ⟨a₁, b₁, a₂, b₂, c', d', h⟩ := hself (decide (i ∈ A)) (decide (i ∈ B))
  simp only [h]
  refine ofFn_update_mem _ _ ?_ ?_ c' d' <;> rw [update_blocks] <;>
    exact Submodule.subset_span ⟨(_, _), rfl⟩

private theorem grassmannVec_empty : S.grassmannVec ∅ ∅ = 1 := by
  simp [grassmannVec, wittBlock]

/-- **The Grassmann vectors span `R`** when the generators generate `R` as an algebra. -/
theorem span_grassmannVec (hgen : Algebra.adjoin ℂ (Set.range S.G) = ⊤) :
    Submodule.span ℂ (Set.range fun AB : Finset (Fin n) × Finset (Fin n) =>
      S.grassmannVec AB.1 AB.2) = ⊤ := by
  set V := Submodule.span ℂ (Set.range fun AB : Finset (Fin n) × Finset (Fin n) =>
    S.grassmannVec AB.1 AB.2)
  have hmul : ∀ y : R, (∀ A B, y * S.grassmannVec A B ∈ V) → ∀ v ∈ V, y * v ∈ V := by
    intro y hy v hv
    induction hv using Submodule.span_induction with
    | mem x hx => obtain ⟨⟨A, B⟩, rfl⟩ := hx; exact hy A B
    | zero => simp
    | add x z _ _ hx hz => rw [mul_add]; exact add_mem hx hz
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  have hf : ∀ i, ∀ v ∈ V, S.witt i * v ∈ V := fun i => hmul _ fun A B =>
    S.mul_grassmannVec_mem i (fun j a b h => (S.witt_mul_wittBlock_of_ne h a b).1)
      (S.witt_mul_wittBlock_self i) A B
  have hfd : ∀ i, ∀ v ∈ V, S.wittDagger i * v ∈ V := fun i => hmul _ fun A B =>
    S.mul_grassmannVec_mem i (fun j a b h => (S.witt_mul_wittBlock_of_ne h a b).2)
      (S.wittDagger_mul_wittBlock_self i) A B
  have hG : ∀ a, ∀ v ∈ V, S.G a * v ∈ V := by
    intro a v hv
    induction a using Fin.addCases with
    | left j => rw [S.G_castAdd_eq, sub_mul]; exact sub_mem (hf j v hv) (hfd j v hv)
    | right j =>
      rw [S.G_natAdd_eq, smul_mul_assoc, add_mul]
      exact Submodule.smul_mem _ _ (add_mem (hf j v hv) (hfd j v hv))
  have hall : ∀ x ∈ Algebra.adjoin ℂ (Set.range S.G), ∀ v ∈ V, x * v ∈ V := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨a, rfl⟩ := hx; exact hG a
    | algebraMap r => intro v hv; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ r hv
    | add x z _ _ hx hz => intro v hv; rw [add_mul]; exact add_mem (hx v hv) (hz v hv)
    | mul x z _ _ hx hz => intro v hv; rw [mul_assoc]; exact hx _ (hz v hv)
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : R) ∈ V := S.grassmannVec_empty ▸ Submodule.subset_span ⟨(∅, ∅), rfl⟩
  simpa using hall x (hgen ▸ Algebra.mem_top) 1 h1

/-- **[BDeSS11b, §2]**: `R = ∑_{p,q} ⋀^{p,q}` when the generators generate `R`. -/
theorem iSup_grassmannPart (hgen : Algebra.adjoin ℂ (Set.range S.G) = ⊤) :
    ⨆ p, ⨆ q, S.grassmannPart p q = ⊤ := by
  rw [eq_top_iff, ← S.span_grassmannVec hgen, Submodule.span_le]
  rintro _ ⟨⟨A, B⟩, rfl⟩
  exact Submodule.mem_iSup_of_mem A.card (Submodule.mem_iSup_of_mem B.card
    (Submodule.subset_span ⟨A, B, rfl, rfl, rfl⟩))

/-- **`ℂ^{(j)} = ⊕_{q−p=j} ⋀^{p,q}`**, on the diagonal `q − p = j`. -/
def grassmannDiag (j : ℤ) : Submodule ℂ R :=
  ⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_ : (q : ℤ) - p = j), S.grassmannPart p q

/-- **[BDeSS11b, §4]**: when the generators generate `R`, `ℂ^{(j)} = ⊕_{q−p=j} ⋀^{p,q}` is the
eigenspace of `𝒥` with eigenvalue `j`, so it equals `𝔸^{(j)} = ⊕_{v+s=j+n} 𝕌^{(s,v)}`. -/
theorem grassmannDiag_eq_jSpace (hgen : Algebra.adjoin ℂ (Set.range S.G) = ⊤) (j : ℤ) :
    S.grassmannDiag j = S.jSpace j := by
  have hle : ∀ p q : ℕ, (q : ℤ) - p = j → S.grassmannPart p q ≤
      Module.End.eigenspace S.derivJ (j : ℂ) := fun p q h =>
    (S.grassmannPart_le_eigenspace p q).trans (le_of_eq (by rw [← h]; push_cast; rfl))
  have hdiag : S.grassmannDiag j ≤ Module.End.eigenspace S.derivJ (j : ℂ) :=
    iSup_le fun p => iSup_le fun q => iSup_le fun h => hle p q h
  ext x
  rw [mem_jSpace_iff, ← Module.End.mem_eigenspace_iff]
  refine ⟨fun hx => hdiag hx, fun hx => ?_⟩
  have htop : ⊤ ≤ S.grassmannDiag j ⊔
      ⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_ : (q : ℤ) - p ≠ j), S.grassmannPart p q := by
    rw [← S.iSup_grassmannPart hgen]
    refine iSup_le fun p => iSup_le fun q => ?_
    by_cases h : (q : ℤ) - p = j
    · exact le_sup_of_le_left (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le h le_rfl)))
    · exact le_sup_of_le_right (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le h le_rfl)))
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (htop (Submodule.mem_top : x ∈ ⊤))
  have hz1 : z ∈ Module.End.eigenspace S.derivJ (j : ℂ) := by
    have := sub_mem hx (hdiag hy)
    rwa [add_sub_cancel_left] at this
  have hz2 : z ∈ ⨆ μ, ⨆ (_ : μ ≠ (j : ℂ)), Module.End.eigenspace S.derivJ μ := by
    refine (iSup_le fun p => iSup_le fun q => iSup_le fun h => ?_ :
      (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_ : (q : ℤ) - p ≠ j), S.grassmannPart p q) ≤ _) hz
    refine (S.grassmannPart_le_eigenspace p q).trans (le_iSup_of_le ((q : ℂ) - p)
      (le_iSup_of_le ?_ le_rfl))
    intro e; apply h; exact_mod_cast e
  have hdis := iSupIndep_def.1 (Module.End.eigenspaces_iSupIndep S.derivJ) (j : ℂ)
  rw [Submodule.disjoint_def] at hdis
  rw [hdis z hz1 hz2, add_zero]
  exact hy

/-! ## The dot and wedge operators of the Witt elements on `⋀^{p,q}` -/

section Operators

variable (α : R →ₐ[ℂ] R)

/-- **`x ∧ λ = ½(xλ + λ̃x)`**, `λ̃ = α(λ)` the main involution: for a vector `x` and an `r`-vector
`λ` the outer product `½(xλ + (−1)ʳλx)`. -/
def wedgeOp (x : R) : R →ₗ[ℂ] R :=
  (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ x + LinearMap.mulRight ℂ x ∘ₗ α.toLinearMap)

/-- **`x • λ = ½(xλ − λ̃x)`**: for a vector `x` and an `r`-vector `λ` the inner product
`½(xλ − (−1)ʳλx)`. -/
def dotOp (x : R) : R →ₗ[ℂ] R :=
  (1 / 2 : ℂ) • (LinearMap.mulLeft ℂ x - LinearMap.mulRight ℂ x ∘ₗ α.toLinearMap)

private theorem wedgeOp_apply (x y : R) : wedgeOp α x y = (1 / 2 : ℂ) • (x * y + α y * x) := by
  simp [wedgeOp]

private theorem dotOp_apply (x y : R) : dotOp α x y = (1 / 2 : ℂ) • (x * y - α y * x) := by
  simp [dotOp]

/-- **The homotopy** `(x ∧)(y •) + (y •)(x ∧) = ½` for vectors with `xy + yx = 1`. -/
theorem wedgeOp_dotOp_add (hαα : ∀ z, α (α z) = z) {x y : R} (hx : α x = -x) (hy : α y = -y)
    (hxy : x * y + y * x = 1) (z : R) :
    wedgeOp α x (dotOp α y z) + dotOp α y (wedgeOp α x z) = (1 / 2 : ℂ) • z := by
  calc wedgeOp α x (dotOp α y z) + dotOp α y (wedgeOp α x z)
      = (1 / 4 : ℂ) • ((x * y + y * x) * z + z * (x * y + y * x)) := by
        simp only [wedgeOp_apply, dotOp_apply, map_smul, map_add, map_sub, map_mul, hx, hy, hαα]
        simp only [mul_add, add_mul, mul_assoc, neg_mul, mul_neg, smul_add, smul_sub, smul_neg]
        module
    _ = (1 / 2 : ℂ) • z := by rw [hxy, one_mul, mul_one]; module

/-- **`(x ∧)² = 0`** for `x² = 0`. -/
theorem wedgeOp_wedgeOp (hαα : ∀ z, α (α z) = z) {x : R} (hx : α x = -x) (hxx : x * x = 0)
    (z : R) : wedgeOp α x (wedgeOp α x z) = 0 := by
  simp only [wedgeOp_apply, map_smul, map_add, map_mul, hx, hαα]
  simp only [neg_mul, mul_neg, smul_add, smul_neg, ← mul_assoc, hxx, zero_mul]
  simp only [mul_assoc, hxx, mul_zero]
  module

/-- **Exactness from a homotopy**: `W`, `D` raising and lowering a grading `V`, `D` killing `V 0`,
with `WD + DW = ½`: the kernel of `W` on `V (q+1)` is `W(V q)`, `W` is injective on `V 0`, and
the kernel of `D` on `V q` is `D(V (q+1))`. -/
theorem exact_of_homotopy {V : ℕ → Submodule ℂ R} (W D : R →ₗ[ℂ] R)
    (hW : ∀ q, ∀ z ∈ V q, W z ∈ V (q + 1)) (hD : ∀ q, ∀ z ∈ V (q + 1), D z ∈ V q)
    (hD0 : ∀ z ∈ V 0, D z = 0) (hh : ∀ z, W (D z) + D (W z) = (1 / 2 : ℂ) • z) :
    (∀ q, ∀ z ∈ V (q + 1), W z = 0 → ∃ y ∈ V q, W y = z) ∧ (∀ z ∈ V 0, W z = 0 → z = 0) ∧
      ∀ q, ∀ z ∈ V q, D z = 0 → ∃ y ∈ V (q + 1), D y = z := by
  have two : ∀ z, (2 : ℂ) • (W (D z) + D (W z)) = z := fun z => by rw [hh, smul_smul]; norm_num
  refine ⟨fun q z hz h0 => ⟨(2 : ℂ) • D z, Submodule.smul_mem _ _ (hD q z hz), ?_⟩,
    fun z hz h0 => ?_, fun q z hz h0 => ⟨(2 : ℂ) • W z, Submodule.smul_mem _ _ (hW q z hz), ?_⟩⟩
  · rw [map_smul]; conv_rhs => rw [← two z]
    rw [h0, map_zero, add_zero]
  · rw [← two z, h0, hD0 z hz, map_zero, map_zero, add_zero, smul_zero]
  · rw [map_smul]; conv_rhs => rw [← two z]
    rw [h0, map_zero, zero_add]

end Operators

section OperatorsGrassmann

variable (α : R →ₐ[ℂ] R) (hα : ∀ a, α (S.G a) = -S.G a)
include hα

private theorem alg_witt (j : Fin n) : α (S.witt j) = -S.witt j := by
  simp [witt, vecG, map_sum, map_smul, hα]

private theorem alg_wittDagger (j : Fin n) : α (S.wittDagger j) = -S.wittDagger j := by
  simp [wittDagger, vecG, map_sum, map_smul, hα]

omit hα in
/-- The parity sign of a factor: `1` for `1` and `𝔣ⱼ† ∧ 𝔣ⱼ`, `−1` for `𝔣ⱼ`, `𝔣ⱼ†`. -/
private def blockSign (a b : Bool) : ℂ := if a = b then 1 else -1

private theorem alg_wittBlock (j : Fin n) (a b : Bool) :
    α (S.wittBlock j a b) = blockSign a b • S.wittBlock j a b := by
  have e1 := S.alg_witt α hα j
  have e2 := S.alg_wittDagger α hα j
  cases a <;> cases b <;> simp [wittBlock, blockSign, wedgeProd, e1, e2]

omit hα in
private theorem witt_mul_wittBlock_sign {i j : Fin n} (h : i ≠ j) (a b : Bool) :
    S.witt i * S.wittBlock j a b = blockSign a b • (S.wittBlock j a b * S.witt i) ∧
      S.wittDagger i * S.wittBlock j a b = blockSign a b • (S.wittBlock j a b * S.wittDagger i) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.witt_anticomm_of_ne h
  cases a <;> cases b
  · simp [wittBlock, blockSign]
  · simp [wittBlock, blockSign, h1, h3]
  · simp [wittBlock, blockSign, h2, h4]
  · refine ⟨?_, ?_⟩
    · simp only [wittBlock, blockSign, wedgeProd, ite_true, one_smul, mul_smul_comm, smul_mul_assoc,
        mul_sub, sub_mul]
      rw [(commute_mul_of_anticomm h2 h1).eq, (commute_mul_of_anticomm h1 h2).eq]
    · simp only [wittBlock, blockSign, wedgeProd, ite_true, one_smul, mul_smul_comm, smul_mul_assoc,
        mul_sub, sub_mul]
      rw [(commute_mul_of_anticomm h4 h3).eq, (commute_mul_of_anticomm h3 h4).eq]

omit hα in
private theorem blockSign_ne_zero (a b : Bool) : blockSign a b ≠ 0 := by
  unfold blockSign; split_ifs <;> norm_num

omit hα in
/-- Two factors of different indices commute up to a nonzero scalar. -/
private theorem wittBlock_mul_wittBlock {i j : Fin n} (h : j ≠ i) (a b a' b' : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ S.wittBlock j a b * S.wittBlock i a' b' =
      c • (S.wittBlock i a' b' * S.wittBlock j a b) := by
  obtain ⟨h1, h2⟩ := S.witt_mul_wittBlock_sign h a' b'
  have hs := blockSign_ne_zero a' b'
  cases a <;> cases b
  · exact ⟨1, one_ne_zero, by simp [wittBlock]⟩
  · exact ⟨_, hs, h1⟩
  · exact ⟨_, hs, h2⟩
  · refine ⟨blockSign a' b' * blockSign a' b', mul_ne_zero hs hs, ?_⟩
    have e : ∀ x y : R, ∀ c d : ℂ, x * S.wittBlock i a' b' = c • (S.wittBlock i a' b' * x) →
        y * S.wittBlock i a' b' = d • (S.wittBlock i a' b' * y) →
        x * y * S.wittBlock i a' b' = (c * d) • (S.wittBlock i a' b' * (x * y)) := by
      intro x y c d hx hy
      rw [mul_assoc, hy, mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, smul_smul, mul_assoc,
        mul_comm c d]
    show wedgeProd (S.wittDagger j) (S.witt j) * _ = _ • (_ * wedgeProd (S.wittDagger j) (S.witt j))
    rw [wedgeProd, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, e _ _ _ _ h2 h1,
      e _ _ _ _ h1 h2]
    module

omit hα in
private theorem mul_ofFn_prod_update_ne : ∀ {m : ℕ} (f : Fin m → R) (x : R) (i : Fin m),
    (∀ j, j < i → ∃ c : ℂ, c ≠ 0 ∧ x * f j = c • (f j * x)) →
      ∃ c : ℂ, c ≠ 0 ∧
        x * (List.ofFn f).prod = c • (List.ofFn (Function.update f i (x * f i))).prod
  | 0, _, _, i, _ => i.elim0
  | m + 1, f, x, i, h => by
    induction i using Fin.cases with
    | zero =>
      refine ⟨1, one_ne_zero, ?_⟩
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, one_smul, ← mul_assoc,
        Function.update_self]
      congr 2
    | succ i =>
      obtain ⟨c0, hc0', hc0⟩ := h 0 (Fin.succ_pos i)
      obtain ⟨c, hc', hc⟩ := mul_ofFn_prod_update_ne (fun j => f j.succ) x i
        (fun j hj => h j.succ (Fin.succ_lt_succ_iff.2 hj))
      refine ⟨c0 * c, mul_ne_zero hc0' hc', ?_⟩
      rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, hc0, smul_mul_assoc, mul_assoc, hc,
        List.ofFn_succ, List.prod_cons, Function.update_of_ne (Fin.succ_ne_zero i).symm,
        mul_smul_comm, smul_smul]
      congr 3
      exact List.ofFn_inj.2 (funext fun j => by simp [Function.update_apply, Fin.succ_inj])

omit hα in
/-- The product of the factors of index `≠ j`. -/
private def restProd (j : Fin n) (A B : Finset (Fin n)) : R :=
  (List.ofFn (Function.update (fun i => S.wittBlock i (decide (i ∈ A)) (decide (i ∈ B))) j 1)).prod

omit hα in
private theorem wittBlock_mul_restProd (j : Fin n) (A B : Finset (Fin n)) (a b : Bool) :
    ∃ c : ℂ, c ≠ 0 ∧ S.wittBlock j a b * S.restProd j A B =
      c • S.grassmannVec (setMem A j a) (setMem B j b) := by
  obtain ⟨c, hc', hc⟩ := mul_ofFn_prod_update_ne
    (Function.update (fun i => S.wittBlock i (decide (i ∈ A)) (decide (i ∈ B))) j 1)
    (S.wittBlock j a b) j fun k hk => by
      rw [Function.update_of_ne (ne_of_lt hk)]
      exact S.wittBlock_mul_wittBlock (ne_of_lt hk).symm a b _ _
  refine ⟨c, hc', ?_⟩
  rw [restProd, hc, Function.update_self, mul_one, Function.update_idem, update_blocks]
  rfl

omit hα in
private theorem setMem_self (A : Finset (Fin n)) (j : Fin n) : setMem A j (decide (j ∈ A)) = A := by
  unfold setMem; by_cases h : j ∈ A <;> simp [h]

private theorem mul_restProd {x : R} {j : Fin n} (hx : x = S.witt j ∨ x = S.wittDagger j)
    (A B : Finset (Fin n)) : x * S.restProd j A B = α (S.restProd j A B) * x := by
  have key : ∀ l : List R, (∀ y ∈ l, x * y = α y * x) → x * l.prod = α l.prod * x := by
    intro l hl
    induction l with
    | nil => simp
    | cons y l ih =>
      rw [List.prod_cons, map_mul, ← mul_assoc, hl y List.mem_cons_self, mul_assoc,
        ih fun z hz => hl z (List.mem_cons_of_mem _ hz), mul_assoc]
  refine key _ fun y hy => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
  by_cases hi : i = j
  · subst hi; simp
  · rw [Function.update_of_ne hi, S.alg_wittBlock α hα, smul_mul_assoc]
    rcases hx with rfl | rfl
    · exact (S.witt_mul_wittBlock_sign (fun h => hi h.symm) _ _).1
    · exact (S.witt_mul_wittBlock_sign (fun h => hi h.symm) _ _).2

/-- An operator that passes `restProd` on the right acts on a Grassmann vector through the factor
of index `j`. -/
private theorem op_grassmannVec (Op : R →ₗ[ℂ] R) {x : R} {j : Fin n}
    (hx : x = S.witt j ∨ x = S.wittDagger j)
    (hOp : ∀ y z : R, x * z = α z * x → Op (y * z) = Op y * z) (A B : Finset (Fin n)) (a b : Bool)
    (d : ℂ) (hloc : Op (S.wittBlock j (decide (j ∈ A)) (decide (j ∈ B))) = d • S.wittBlock j a b) :
    ∃ e : ℂ, Op (S.grassmannVec A B) = e • S.grassmannVec (setMem A j a) (setMem B j b) ∧
      (d = 0 → e = 0) := by
  obtain ⟨c, hc', hc⟩ := S.wittBlock_mul_restProd j A B (decide (j ∈ A)) (decide (j ∈ B))
  obtain ⟨c', -, hc2⟩ := S.wittBlock_mul_restProd j A B a b
  rw [setMem_self, setMem_self] at hc
  have hgv : S.grassmannVec A B = c⁻¹ • (S.wittBlock j (decide (j ∈ A)) (decide (j ∈ B)) *
      S.restProd j A B) := by rw [hc, smul_smul, inv_mul_cancel₀ hc', one_smul]
  refine ⟨c⁻¹ * d * c', ?_, fun hd => by rw [hd, mul_zero, zero_mul]⟩
  rw [hgv, map_smul, hOp _ _ (S.mul_restProd α hα hx A B), hloc, smul_mul_assoc, hc2, smul_smul,
    smul_smul, mul_assoc]

omit hα in
private theorem wedgeOp_mul {x : R} (y z : R) (h : x * z = α z * x) :
    wedgeOp α x (y * z) = wedgeOp α x y * z := by
  rw [wedgeOp_apply, wedgeOp_apply, map_mul, smul_mul_assoc, add_mul, mul_assoc, mul_assoc, ← h,
    mul_assoc]

omit hα in
private theorem dotOp_mul {x : R} (y z : R) (h : x * z = α z * x) :
    dotOp α x (y * z) = dotOp α x y * z := by
  rw [dotOp_apply, dotOp_apply, map_mul, smul_mul_assoc, sub_mul, mul_assoc, mul_assoc, ← h,
    mul_assoc]

omit hα in
private theorem witt_mul_wedge (j : Fin n) :
    S.witt j * wedgeProd (S.wittDagger j) (S.witt j) = (1 / 2 : ℂ) • S.witt j ∧
      wedgeProd (S.wittDagger j) (S.witt j) * S.witt j = (-1 / 2 : ℂ) • S.witt j ∧
      S.wittDagger j * wedgeProd (S.wittDagger j) (S.witt j) = (-1 / 2 : ℂ) • S.wittDagger j ∧
      wedgeProd (S.wittDagger j) (S.witt j) * S.wittDagger j = (1 / 2 : ℂ) • S.wittDagger j := by
  obtain ⟨e1, e2⟩ := S.wedge_eq j
  have a1 := S.witt_wittDagger_witt j
  have a2 := S.wittDagger_witt_wittDagger j
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1, mul_sub, ← mul_assoc, a1, mul_smul_comm, mul_one]; module
  · rw [e2, sub_mul, a1, smul_mul_assoc, one_mul]; module
  · rw [e2, mul_sub, ← mul_assoc (S.wittDagger j), a2, mul_smul_comm, mul_one]; module
  · rw [e1, sub_mul, a2, smul_mul_assoc, one_mul]; module

private theorem wedgeOp_witt_wittBlock (j : Fin n) (a b : Bool) :
    wedgeOp α (S.witt j) (S.wittBlock j a b) =
      (if b then (0 : ℂ) else if a then -1 else 1) • S.wittBlock j a true := by
  obtain ⟨w1, w2, -, -⟩ := S.witt_mul_wedge j
  rw [wedgeOp_apply, S.alg_wittBlock α hα]
  cases a <;> cases b <;> simp [wittBlock, blockSign, S.witt_mul_self, w1, w2] <;>
    (try simp only [wedgeProd]) <;> module

private theorem dotOp_wittDagger_wittBlock (j : Fin n) (a b : Bool) :
    dotOp α (S.wittDagger j) (S.wittBlock j a b) =
      (if b then (if a then (-1 / 2 : ℂ) else 1 / 2) else 0) • S.wittBlock j a false := by
  obtain ⟨-, -, w3, w4⟩ := S.witt_mul_wedge j
  have h := S.witt_mul_wittDagger_add_self j
  rw [dotOp_apply, S.alg_wittBlock α hα]
  cases a <;> cases b <;> simp [wittBlock, blockSign, S.wittDagger_mul_self, w3, w4]
  · rw [← h]; module
  · module

private theorem wedgeOp_wittDagger_wittBlock (j : Fin n) (a b : Bool) :
    wedgeOp α (S.wittDagger j) (S.wittBlock j a b) = (if a then (0 : ℂ) else 1) • S.wittBlock j true b := by
  obtain ⟨-, -, w3, w4⟩ := S.witt_mul_wedge j
  rw [wedgeOp_apply, S.alg_wittBlock α hα]
  cases a <;> cases b <;> simp [wittBlock, blockSign, S.wittDagger_mul_self, w3, w4] <;>
    (try simp only [wedgeProd]) <;> module

private theorem dotOp_witt_wittBlock (j : Fin n) (a b : Bool) :
    dotOp α (S.witt j) (S.wittBlock j a b) = (if a then (1 / 2 : ℂ) else 0) • S.wittBlock j false b := by
  obtain ⟨w1, w2, -, -⟩ := S.witt_mul_wedge j
  have h := S.witt_mul_wittDagger_add_self j
  rw [dotOp_apply, S.alg_wittBlock α hα]
  cases a <;> cases b <;> simp [wittBlock, blockSign, S.witt_mul_self, w1, w2]
  · rw [← h]; module
  · module

omit hα in
private theorem map_grassmannPart (T : R →ₗ[ℂ] R) {p q : ℕ} {V : Submodule ℂ R}
    (h : ∀ A B : Finset (Fin n), A.card = p → B.card = q → T (S.grassmannVec A B) ∈ V) {z : R}
    (hz : z ∈ S.grassmannPart p q) : T z ∈ V := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨A, B, hA, hB, rfl⟩ := hx; exact h A B hA hB
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

omit hα in
private theorem grassmannVec_mem (A B : Finset (Fin n)) :
    S.grassmannVec A B ∈ S.grassmannPart A.card B.card :=
  Submodule.subset_span ⟨A, B, rfl, rfl, rfl⟩

/-- **`𝔣ⱼ ∧ : ⋀^{p,q} → ⋀^{p,q+1}`**, killing `⋀^{p,n}`. -/
theorem wedgeOp_witt_mem (j : Fin n) {p q : ℕ} {z : R} (hz : z ∈ S.grassmannPart p q) :
    wedgeOp α (S.witt j) z ∈ S.grassmannPart p (q + 1) ∧ (q = n → wedgeOp α (S.witt j) z = 0) := by
  have key : ∀ A B : Finset (Fin n), ∃ e : ℂ, wedgeOp α (S.witt j) (S.grassmannVec A B) =
      e • S.grassmannVec A (insert j B) ∧ (j ∈ B → e = 0) := fun A B => by
    obtain ⟨e, he, he0⟩ := S.op_grassmannVec α hα _ (j := j) (Or.inl rfl) (wedgeOp_mul α) A B
      (decide (j ∈ A)) true _ (S.wedgeOp_witt_wittBlock α hα j (decide (j ∈ A)) (decide (j ∈ B)))
    refine ⟨e, ?_, fun h => he0 (by simp [h])⟩
    rw [he, setMem_self]; rfl
  refine ⟨S.map_grassmannPart _ (fun A B hA hB => ?_) hz, fun hq => ?_⟩
  · obtain ⟨e, he, he0⟩ := key A B
    rw [he]
    by_cases h : j ∈ B
    · rw [he0 h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have := S.grassmannVec_mem A (insert j B)
      rwa [card_insert_of_notMem h, hA, hB] at this
  · subst hq
    refine (Submodule.mem_bot ℂ).1 (S.map_grassmannPart _ (fun A B _ hB => ?_) hz)
    obtain ⟨e, he, he0⟩ := key A B
    have hj : j ∈ B := by
      rw [Finset.eq_univ_of_card B (by simpa using hB)]; exact mem_univ j
    rw [he, he0 hj, zero_smul]; exact zero_mem _

/-- **`𝔣ⱼ† • : ⋀^{p,q+1} → ⋀^{p,q}`**, killing `⋀^{p,0}`. -/
theorem dotOp_wittDagger_mem (j : Fin n) {p q : ℕ} {z : R} :
    (z ∈ S.grassmannPart p (q + 1) → dotOp α (S.wittDagger j) z ∈ S.grassmannPart p q) ∧
      (z ∈ S.grassmannPart p 0 → dotOp α (S.wittDagger j) z = 0) := by
  have key : ∀ A B : Finset (Fin n), ∃ e : ℂ, dotOp α (S.wittDagger j) (S.grassmannVec A B) =
      e • S.grassmannVec A (B.erase j) ∧ (j ∉ B → e = 0) := fun A B => by
    obtain ⟨e, he, he0⟩ := S.op_grassmannVec α hα _ (j := j) (Or.inr rfl) (dotOp_mul α) A B
      (decide (j ∈ A)) false _ (S.dotOp_wittDagger_wittBlock α hα j (decide (j ∈ A)) (decide (j ∈ B)))
    refine ⟨e, ?_, fun h => he0 (by simp [h])⟩
    rw [he, setMem_self]; rfl
  refine ⟨fun hz => S.map_grassmannPart _ (fun A B hA hB => ?_) hz, fun hz => ?_⟩
  · obtain ⟨e, he, he0⟩ := key A B
    rw [he]
    by_cases h : j ∈ B
    · refine Submodule.smul_mem _ _ ?_
      have := S.grassmannVec_mem A (B.erase j)
      rwa [card_erase_of_mem h, hA, hB, Nat.add_sub_cancel] at this
    · rw [he0 h, zero_smul]; exact zero_mem _
  · refine (Submodule.mem_bot ℂ).1 (S.map_grassmannPart _ (fun A B _ hB => ?_) hz)
    obtain ⟨e, he, he0⟩ := key A B
    rw [he, he0 (by simp [card_eq_zero.1 hB]), zero_smul]; exact zero_mem _

/-- **`𝔣ⱼ† ∧ : ⋀^{p,q} → ⋀^{p+1,q}`**, killing `⋀^{n,q}`. -/
theorem wedgeOp_wittDagger_mem (j : Fin n) {p q : ℕ} {z : R} (hz : z ∈ S.grassmannPart p q) :
    wedgeOp α (S.wittDagger j) z ∈ S.grassmannPart (p + 1) q ∧
      (p = n → wedgeOp α (S.wittDagger j) z = 0) := by
  have key : ∀ A B : Finset (Fin n), ∃ e : ℂ, wedgeOp α (S.wittDagger j) (S.grassmannVec A B) =
      e • S.grassmannVec (insert j A) B ∧ (j ∈ A → e = 0) := fun A B => by
    obtain ⟨e, he, he0⟩ := S.op_grassmannVec α hα _ (j := j) (Or.inr rfl) (wedgeOp_mul α) A B
      true (decide (j ∈ B)) _ (S.wedgeOp_wittDagger_wittBlock α hα j (decide (j ∈ A)) (decide (j ∈ B)))
    refine ⟨e, ?_, fun h => he0 (by simp [h])⟩
    rw [he, setMem_self]; rfl
  refine ⟨S.map_grassmannPart _ (fun A B hA hB => ?_) hz, fun hp => ?_⟩
  · obtain ⟨e, he, he0⟩ := key A B
    rw [he]
    by_cases h : j ∈ A
    · rw [he0 h, zero_smul]; exact zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have := S.grassmannVec_mem (insert j A) B
      rwa [card_insert_of_notMem h, hA, hB] at this
  · subst hp
    refine (Submodule.mem_bot ℂ).1 (S.map_grassmannPart _ (fun A B hA _ => ?_) hz)
    obtain ⟨e, he, he0⟩ := key A B
    have hj : j ∈ A := by
      rw [Finset.eq_univ_of_card A (by simpa using hA)]; exact mem_univ j
    rw [he, he0 hj, zero_smul]; exact zero_mem _

/-- **`𝔣ⱼ • : ⋀^{p+1,q} → ⋀^{p,q}`**, killing `⋀^{0,q}`. -/
theorem dotOp_witt_mem (j : Fin n) {p q : ℕ} {z : R} :
    (z ∈ S.grassmannPart (p + 1) q → dotOp α (S.witt j) z ∈ S.grassmannPart p q) ∧
      (z ∈ S.grassmannPart 0 q → dotOp α (S.witt j) z = 0) := by
  have key : ∀ A B : Finset (Fin n), ∃ e : ℂ, dotOp α (S.witt j) (S.grassmannVec A B) =
      e • S.grassmannVec (A.erase j) B ∧ (j ∉ A → e = 0) := fun A B => by
    obtain ⟨e, he, he0⟩ := S.op_grassmannVec α hα _ (j := j) (Or.inl rfl) (dotOp_mul α) A B
      false (decide (j ∈ B)) _ (S.dotOp_witt_wittBlock α hα j (decide (j ∈ A)) (decide (j ∈ B)))
    refine ⟨e, ?_, fun h => he0 (by simp [h])⟩
    rw [he, setMem_self]; rfl
  refine ⟨fun hz => S.map_grassmannPart _ (fun A B hA hB => ?_) hz, fun hz => ?_⟩
  · obtain ⟨e, he, he0⟩ := key A B
    rw [he]
    by_cases h : j ∈ A
    · refine Submodule.smul_mem _ _ ?_
      have := S.grassmannVec_mem (A.erase j) B
      rwa [card_erase_of_mem h, hA, hB, Nat.add_sub_cancel] at this
    · rw [he0 h, zero_smul]; exact zero_mem _
  · refine (Submodule.mem_bot ℂ).1 (S.map_grassmannPart _ (fun A B hA _ => ?_) hz)
    obtain ⟨e, he, he0⟩ := key A B
    rw [he, he0 (by simp [card_eq_zero.1 hA]), zero_smul]; exact zero_mem _

/-- **[BDeSS11b, §2]**: the exact sequence `0 ← ⋀^{p,0} ⇄ ⋀^{p,1} ⇄ ⋯ ⇄ ⋀^{p,n} → 0` of `𝔣ⱼ ∧`
(to the right) and `𝔣ⱼ† •` (to the left), when `α` is an involution. -/
theorem exact_witt_wedge (hαα : ∀ z, α (α z) = z) (j : Fin n) (p : ℕ) :
    (∀ q, ∀ z ∈ S.grassmannPart p (q + 1), wedgeOp α (S.witt j) z = 0 →
      ∃ y ∈ S.grassmannPart p q, wedgeOp α (S.witt j) y = z) ∧
    (∀ z ∈ S.grassmannPart p 0, wedgeOp α (S.witt j) z = 0 → z = 0) ∧
    ∀ q, ∀ z ∈ S.grassmannPart p q, dotOp α (S.wittDagger j) z = 0 →
      ∃ y ∈ S.grassmannPart p (q + 1), dotOp α (S.wittDagger j) y = z :=
  exact_of_homotopy (V := fun q => S.grassmannPart p q) _ _
    (fun _ _ hz => (S.wedgeOp_witt_mem α hα j hz).1)
    (fun _ _ hz => (S.dotOp_wittDagger_mem α hα j).1 hz)
    (fun _ hz => (S.dotOp_wittDagger_mem α hα j (q := 0)).2 hz)
    (wedgeOp_dotOp_add α hαα (S.alg_witt α hα j) (S.alg_wittDagger α hα j)
      (S.witt_mul_wittDagger_add_self j))

/-- **[BDeSS11b, §2]**: the exact sequence `0 ← ⋀^{0,q} ⇄ ⋀^{1,q} ⇄ ⋯ ⇄ ⋀^{n,q} → 0` of `𝔣ⱼ† ∧`
(downwards) and `𝔣ⱼ •` (upwards), when `α` is an involution. -/
theorem exact_wittDagger_wedge (hαα : ∀ z, α (α z) = z) (j : Fin n) (q : ℕ) :
    (∀ p, ∀ z ∈ S.grassmannPart (p + 1) q, wedgeOp α (S.wittDagger j) z = 0 →
      ∃ y ∈ S.grassmannPart p q, wedgeOp α (S.wittDagger j) y = z) ∧
    (∀ z ∈ S.grassmannPart 0 q, wedgeOp α (S.wittDagger j) z = 0 → z = 0) ∧
    ∀ p, ∀ z ∈ S.grassmannPart p q, dotOp α (S.witt j) z = 0 →
      ∃ y ∈ S.grassmannPart (p + 1) q, dotOp α (S.witt j) y = z :=
  exact_of_homotopy (V := fun p => S.grassmannPart p q) _ _
    (fun _ _ hz => (S.wedgeOp_wittDagger_mem α hα j hz).1)
    (fun _ _ hz => (S.dotOp_witt_mem α hα j).1 hz)
    (fun _ hz => (S.dotOp_witt_mem α hα j (p := 0)).2 hz)
    (wedgeOp_dotOp_add α hαα (S.alg_wittDagger α hα j) (S.alg_witt α hα j)
      (by rw [add_comm]; exact S.witt_mul_wittDagger_add_self j))

end OperatorsGrassmann

/-! ## The example `n = 2`: the basis of `𝔸^{(0)}_4` reshuffled -/

section NTwo

variable (T : CliffordGens R (2 + 2))

/-- The six elements `f₁f₁†f₂f₂†, f₁f₁†f₂†f₂, f₁†f₁f₂f₂†, f₁†f₁f₂†f₂, f₁f₂†, f₂f₁†` of p. 13. -/
def exampleCells : Set R :=
  {T.witt 0 * T.wittDagger 0 * T.witt 1 * T.wittDagger 1,
    T.witt 0 * T.wittDagger 0 * T.wittDagger 1 * T.witt 1,
    T.wittDagger 0 * T.witt 0 * T.witt 1 * T.wittDagger 1,
    T.wittDagger 0 * T.witt 0 * T.wittDagger 1 * T.witt 1,
    T.witt 0 * T.wittDagger 1, T.witt 1 * T.wittDagger 0}

/-- The six elements `1, f₁† ∧ f₁, f₂† ∧ f₂, f₁† ∧ f₂, f₁ ∧ f₂†, f₁† ∧ f₂† ∧ f₁ ∧ f₂` of p. 13, the
last read as `(f₁† ∧ f₁)(f₂† ∧ f₂)`. -/
def exampleGrassmann : Set R :=
  {1, wedgeProd (T.wittDagger 0) (T.witt 0), wedgeProd (T.wittDagger 1) (T.witt 1),
    wedgeProd (T.wittDagger 0) (T.witt 1), wedgeProd (T.witt 0) (T.wittDagger 1),
    wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.wittDagger 1) (T.witt 1)}

/-- Closes membership of a combination of the elements of a listed set in its span. -/
local macro "span_comb" : tactic =>
  `(tactic| repeat' (first |
    (apply Submodule.subset_span; simp [exampleGrassmann, exampleCells]; done) |
    apply Submodule.add_mem | apply Submodule.sub_mem | apply Submodule.smul_mem |
    apply Submodule.neg_mem))

private theorem ff_eq (j : Fin 2) :
    T.witt j * T.wittDagger j = (1 / 2 : ℂ) • 1 + wedgeProd (T.witt j) (T.wittDagger j) ∧
      T.witt j * T.wittDagger j = (1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger j) (T.witt j) ∧
      T.wittDagger j * T.witt j = (1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger j) (T.witt j) := by
  obtain ⟨e1, e2⟩ := T.wedge_eq j
  refine ⟨?_, by rw [e2]; abel, by rw [e1]; abel⟩
  rw [wedgeProd_comm, e2]; abel

/-- **[BDeSS11b, §4], p. 13**: the four products of idempotents in Grassmann form,
`f₁f₁†f₂f₂† = ¼ + ½ f₂ ∧ f₂† + ½ f₁ ∧ f₁† + (f₁ ∧ f₁†)(f₂ ∧ f₂†)`, …. -/
theorem example_expansions :
    T.witt 0 * T.wittDagger 0 * T.witt 1 * T.wittDagger 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • wedgeProd (T.witt 1) (T.wittDagger 1) +
        (1 / 2 : ℂ) • wedgeProd (T.witt 0) (T.wittDagger 0) +
        wedgeProd (T.witt 0) (T.wittDagger 0) * wedgeProd (T.witt 1) (T.wittDagger 1) ∧
      T.witt 0 * T.wittDagger 0 * T.wittDagger 1 * T.witt 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • wedgeProd (T.wittDagger 1) (T.witt 1) +
        (1 / 2 : ℂ) • wedgeProd (T.witt 0) (T.wittDagger 0) +
        wedgeProd (T.witt 0) (T.wittDagger 0) * wedgeProd (T.wittDagger 1) (T.witt 1) ∧
      T.wittDagger 0 * T.witt 0 * T.witt 1 * T.wittDagger 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • wedgeProd (T.witt 1) (T.wittDagger 1) +
        (1 / 2 : ℂ) • wedgeProd (T.wittDagger 0) (T.witt 0) +
        wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.witt 1) (T.wittDagger 1) ∧
      T.wittDagger 0 * T.witt 0 * T.wittDagger 1 * T.witt 1 = (1 / 4 : ℂ) • 1 +
        (1 / 2 : ℂ) • wedgeProd (T.wittDagger 1) (T.witt 1) +
        (1 / 2 : ℂ) • wedgeProd (T.wittDagger 0) (T.witt 0) +
        wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.wittDagger 1) (T.witt 1) := by
  obtain ⟨a0, -, c0⟩ := T.ff_eq 0
  obtain ⟨a1, -, c1⟩ := T.ff_eq 1
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [mul_assoc (_ * _)]
    simp only [a0, a1, c0, c1, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul]
    module

private theorem cells_eq :
    T.witt 0 * T.wittDagger 0 * T.witt 1 * T.wittDagger 1 =
        ((1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger 0) (T.witt 0)) *
          ((1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger 1) (T.witt 1)) ∧
      T.witt 0 * T.wittDagger 0 * T.wittDagger 1 * T.witt 1 =
        ((1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger 0) (T.witt 0)) *
          ((1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger 1) (T.witt 1)) ∧
      T.wittDagger 0 * T.witt 0 * T.witt 1 * T.wittDagger 1 =
        ((1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger 0) (T.witt 0)) *
          ((1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger 1) (T.witt 1)) ∧
      T.wittDagger 0 * T.witt 0 * T.wittDagger 1 * T.witt 1 =
        ((1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger 0) (T.witt 0)) *
          ((1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger 1) (T.witt 1)) ∧
      T.witt 0 * T.wittDagger 1 = wedgeProd (T.witt 0) (T.wittDagger 1) ∧
      T.witt 1 * T.wittDagger 0 = -wedgeProd (T.wittDagger 0) (T.witt 1) := by
  obtain ⟨-, b0, c0⟩ := T.ff_eq 0
  obtain ⟨-, b1, c1⟩ := T.ff_eq 1
  refine ⟨?_, ?_, ?_, ?_, (T.wedgeProd_witt_wittDagger_of_ne (by decide)).symm, ?_⟩
  · rw [mul_assoc (_ * _), b0, b1]
  · rw [mul_assoc (_ * _), b0, c1]
  · rw [mul_assoc (_ * _), c0, b1]
  · rw [mul_assoc (_ * _), c0, c1]
  · rw [wedgeProd_comm, neg_neg, T.wedgeProd_witt_wittDagger_of_ne (by decide)]

/-- **[BDeSS11b, §4], p. 13**: the spans of the two lists coincide. -/
theorem span_exampleCells : Submodule.span ℂ T.exampleCells = Submodule.span ℂ T.exampleGrassmann := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := T.cells_eq
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · simp only [exampleCells, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1, show ((1 / 2 : ℂ) • (1 : R) - wedgeProd (T.wittDagger 0) (T.witt 0)) * ((1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger 1) (T.witt 1)) =
        (1 / 4 : ℂ) • 1 - (1 / 2 : ℂ) • wedgeProd (T.wittDagger 1) (T.witt 1) - (1 / 2 : ℂ) • wedgeProd (T.wittDagger 0) (T.witt 0) + wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.wittDagger 1) (T.witt 1) by
          simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module]
      span_comb
    · rw [e2, show ((1 / 2 : ℂ) • (1 : R) - wedgeProd (T.wittDagger 0) (T.witt 0)) * ((1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger 1) (T.witt 1)) =
        (1 / 4 : ℂ) • 1 + (1 / 2 : ℂ) • wedgeProd (T.wittDagger 1) (T.witt 1) - (1 / 2 : ℂ) • wedgeProd (T.wittDagger 0) (T.witt 0) - wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.wittDagger 1) (T.witt 1) by
          simp only [sub_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module]
      span_comb
    · rw [e3, show ((1 / 2 : ℂ) • (1 : R) + wedgeProd (T.wittDagger 0) (T.witt 0)) * ((1 / 2 : ℂ) • 1 - wedgeProd (T.wittDagger 1) (T.witt 1)) =
        (1 / 4 : ℂ) • 1 - (1 / 2 : ℂ) • wedgeProd (T.wittDagger 1) (T.witt 1) + (1 / 2 : ℂ) • wedgeProd (T.wittDagger 0) (T.witt 0) - wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.wittDagger 1) (T.witt 1) by
          simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module]
      span_comb
    · rw [e4, show ((1 / 2 : ℂ) • (1 : R) + wedgeProd (T.wittDagger 0) (T.witt 0)) * ((1 / 2 : ℂ) • 1 + wedgeProd (T.wittDagger 1) (T.witt 1)) =
        (1 / 4 : ℂ) • 1 + (1 / 2 : ℂ) • wedgeProd (T.wittDagger 1) (T.witt 1) + (1 / 2 : ℂ) • wedgeProd (T.wittDagger 0) (T.witt 0) + wedgeProd (T.wittDagger 0) (T.witt 0) * wedgeProd (T.wittDagger 1) (T.witt 1) by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
          module]
      span_comb
    · rw [e5]; span_comb
    · rw [e6]; span_comb
  · simp only [exampleGrassmann, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    have hI : ∀ x y : R, ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 - y) +
        ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 + y) +
        ((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 - y) +
        ((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 + y) = 1 ∧
      (1 / 2 : ℂ) • (((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 - y) +
        ((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 + y) -
        ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 - y) -
        ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 + y)) = x ∧
      (1 / 2 : ℂ) • (((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 + y) +
        ((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 + y) -
        ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 - y) -
        ((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 - y)) = y ∧
      (1 / 4 : ℂ) • (((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 + y) -
        ((1 / 2 : ℂ) • (1 : R) + x) * ((1 / 2 : ℂ) • 1 - y) -
        ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 + y) +
        ((1 / 2 : ℂ) • (1 : R) - x) * ((1 / 2 : ℂ) • 1 - y)) = x * y := by
      intro x y
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      · simp only [add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul,
          mul_one, smul_smul, smul_add, smul_sub]
        module
    obtain ⟨h1, h2, h3, h4⟩ := hI (wedgeProd (T.wittDagger 0) (T.witt 0)) (wedgeProd (T.wittDagger 1) (T.witt 1))
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← h1, ← e1, ← e2, ← e3, ← e4]; span_comb
    · rw [← h2, ← e1, ← e2, ← e3, ← e4]; span_comb
    · rw [← h3, ← e1, ← e2, ← e3, ← e4]; span_comb
    · rw [show wedgeProd (T.wittDagger 0) (T.witt 1) = -(T.witt 1 * T.wittDagger 0) by
        rw [e6, neg_neg]]
      span_comb
    · rw [← e5]; span_comb
    · rw [← h4, ← e1, ← e2, ← e3, ← e4]; span_comb

private theorem univ_finset_fin_two :
    (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide

/-- **[BDeSS11b, §4], p. 13**: the second list spans `ℂ^{(0)}_4 = ⊕_p ⋀^{p,p}_4`. -/
theorem span_exampleGrassmann : Submodule.span ℂ T.exampleGrassmann = T.grassmannDiag 0 := by
  have hdf : T.wittDagger 0 * T.witt 1 = wedgeProd (T.wittDagger 0) (T.witt 1) := by
    rw [wedgeProd_comm, T.wedgeProd_witt_wittDagger_of_ne (by decide),
      T.wittDagger_mul_witt 1 0]
    simp
  have hfd : T.witt 0 * T.wittDagger 1 = wedgeProd (T.witt 0) (T.wittDagger 1) :=
    (T.wedgeProd_witt_wittDagger_of_ne (by decide)).symm
  have hmem : ∀ A B : Finset (Fin 2), A.card = B.card → T.grassmannVec A B ∈ T.grassmannDiag 0 :=
    fun A B h => Submodule.mem_iSup_of_mem A.card (Submodule.mem_iSup_of_mem B.card
      (Submodule.mem_iSup_of_mem (by rw [h]; ring) (T.grassmannVec_mem A B)))
  refine le_antisymm (Submodule.span_le.2 ?_) (iSup_le fun p => iSup_le fun q => iSup_le fun h => ?_)
  · simp only [exampleGrassmann, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [grassmannVec, wittBlock] using hmem ∅ ∅ rfl
    · simpa [grassmannVec, wittBlock, List.ofFn_succ] using hmem {0} {0} rfl
    · simpa [grassmannVec, wittBlock, List.ofFn_succ] using hmem {1} {1} rfl
    · simpa [grassmannVec, wittBlock, List.ofFn_succ, hdf] using hmem {0} {1} rfl
    · simpa [grassmannVec, wittBlock, List.ofFn_succ, hfd] using hmem {1} {0} rfl
    · simpa [grassmannVec, wittBlock, List.ofFn_succ] using hmem {0, 1} {0, 1} rfl
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨A, B, rfl, rfl, rfl⟩
    have hA : A ∈ (univ : Finset (Finset (Fin 2))) := mem_univ A
    have hB : B ∈ (univ : Finset (Finset (Fin 2))) := mem_univ B
    rw [univ_finset_fin_two] at hA hB
    simp only [mem_insert, mem_singleton] at hA hB
    rcases hA with rfl | rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl | rfl <;>
      simp at h <;>
      exact Submodule.subset_span (by
        simp [exampleGrassmann, grassmannVec, wittBlock, List.ofFn_succ, hdf, hfd])

end NTwo

/-! ## The spinor spaces are isomorphic -/

/-- `Fⱼ = 𝔣ⱼ + 𝔣ⱼ†`, with `Fⱼ² = 1`, `FⱼIⱼFⱼ = Kⱼ`, `FⱼKⱼFⱼ = Iⱼ`. -/
private def swapElt (j : Fin n) : R := S.witt j + S.wittDagger j

private theorem swapElt_mul_self (j : Fin n) : S.swapElt j * S.swapElt j = 1 := by
  simp only [swapElt, add_mul, mul_add, S.witt_mul_self, S.wittDagger_mul_self, zero_add, add_zero]
  rw [add_comm]; exact S.witt_mul_wittDagger_add_self j

private theorem swap_conj (A : Finset (Fin n)) (j k : Fin n) :
    S.swapElt j * (if k ∈ A then S.wittIdem k else S.dualWittIdem k) * S.swapElt j =
      if k ∈ symmDiff A {j} then S.wittIdem k else S.dualWittIdem k := by
  by_cases hk : k = j
  · subst hk
    have e1 := S.witt_wittDagger_witt k
    have e2 := S.wittDagger_witt_wittDagger k
    have e3 : S.witt k * S.wittDagger k * S.wittDagger k = 0 := by
      rw [mul_assoc, S.wittDagger_mul_self, mul_zero]
    have e4 : S.wittDagger k * S.witt k * S.witt k = 0 := by
      rw [mul_assoc, S.witt_mul_self, mul_zero]
    by_cases hA : k ∈ A
    · have : k ∉ symmDiff A {k} := by simp [Finset.mem_symmDiff, hA]
      rw [ite_eq_left hA, ite_eq_right this]
      calc S.swapElt k * S.wittIdem k * S.swapElt k
          = S.swapElt k * (S.witt k * S.wittDagger k * S.witt k) +
              S.swapElt k * (S.witt k * S.wittDagger k * S.wittDagger k) := by
            simp only [wittIdem, swapElt]; noncomm_ring
        _ = S.dualWittIdem k := by
            rw [e1, e3, mul_zero, add_zero, swapElt, add_mul, S.witt_mul_self, zero_add]; rfl
    · have : k ∈ symmDiff A {k} := by simp [Finset.mem_symmDiff, hA]
      rw [ite_eq_right hA, ite_eq_left this]
      calc S.swapElt k * S.dualWittIdem k * S.swapElt k
          = S.swapElt k * (S.wittDagger k * S.witt k * S.witt k) +
              S.swapElt k * (S.wittDagger k * S.witt k * S.wittDagger k) := by
            simp only [dualWittIdem, swapElt]; noncomm_ring
        _ = S.wittIdem k := by
            rw [e2, e4, mul_zero, zero_add, swapElt, add_mul, S.wittDagger_mul_self, add_zero]; rfl
  · have hmem : (k ∈ symmDiff A {j}) = (k ∈ A) := by simp [Finset.mem_symmDiff, hk]
    simp only [hmem]
    have a := S.commute_witt_pair (fun h => hk h.symm) _ (Or.inl rfl)
    have b := S.commute_witt_pair (fun h => hk h.symm) _ (Or.inr rfl)
    have hc : Commute (S.swapElt j) (if k ∈ A then S.wittIdem k else S.dualWittIdem k) := by
      split_ifs
      · exact a.1.add_left b.1
      · exact a.2.add_left b.2
    rw [hc.eq, mul_assoc, swapElt_mul_self, mul_one]

omit [Algebra ℂ R] in
private theorem conj_ofFn_prod {x : R} (hx : x * x = 1) :
    ∀ {m : ℕ} (f : Fin m → R), x * (List.ofFn f).prod * x = (List.ofFn fun i => x * f i * x).prod
  | 0, f => by simp [hx]
  | m + 1, f => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      ← conj_ofFn_prod hx (fun i => f i.succ),
      show x * f 0 * x * (x * (List.ofFn fun i => f i.succ).prod * x) =
        x * f 0 * (x * x) * (List.ofFn fun i => f i.succ).prod * x by noncomm_ring, hx, mul_one]
    noncomm_ring

private theorem swap_conj_spinorIdem (A : Finset (Fin n)) (j : Fin n) :
    S.swapElt j * S.spinorIdem A * S.swapElt j = S.spinorIdem (symmDiff A {j}) := by
  rw [spinorIdem, conj_ofFn_prod (S.swapElt_mul_self j)]
  simp_rw [swap_conj]
  rfl

private theorem symmDiff_symmDiff_singleton (A : Finset (Fin n)) (j : Fin n) :
    symmDiff (symmDiff A {j}) {j} = A := by
  rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]

private def swapEquivR (j : Fin n) : R ≃ₗ[ℂ] R :=
  LinearEquiv.ofLinearMap (LinearMap.mulRight ℂ (S.swapElt j)) (LinearMap.mulRight ℂ (S.swapElt j))
    (LinearMap.ext fun x => by simp [mul_assoc, swapElt_mul_self])
    (LinearMap.ext fun x => by simp [mul_assoc, swapElt_mul_self])

private def swapEquivL (j : Fin n) : R ≃ₗ[ℂ] R :=
  LinearEquiv.ofLinearMap (LinearMap.mulLeft ℂ (S.swapElt j)) (LinearMap.mulLeft ℂ (S.swapElt j))
    (LinearMap.ext fun x => by simp [← mul_assoc, swapElt_mul_self])
    (LinearMap.ext fun x => by simp [← mul_assoc, swapElt_mul_self])

private theorem swapEquivR_apply (j : Fin n) (x : R) : S.swapEquivR j x = x * S.swapElt j := rfl

private theorem swapEquivL_apply (j : Fin n) (x : R) : S.swapEquivL j x = S.swapElt j * x := rfl

private theorem map_swap_spinorSpace (A : Finset (Fin n)) (j : Fin n) :
    (S.spinorSpace A).map (S.swapEquivR j).toLinearMap =
      S.spinorSpace (symmDiff A {j}) := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_spinorSpace_iff] at hx ⊢
    simp only [LinearEquiv.coe_coe, swapEquivR_apply]
    rw [← swap_conj_spinorIdem, ← mul_assoc, ← mul_assoc, mul_assoc x, swapElt_mul_self,
      mul_one, hx]
  · intro hy
    refine ⟨y * S.swapElt j, ?_, by simp [swapEquivR_apply, mul_assoc, swapElt_mul_self]⟩
    rw [mem_spinorSpace_iff] at hy ⊢
    rw [← symmDiff_symmDiff_singleton A j, ← swap_conj_spinorIdem, ← mul_assoc, ← mul_assoc,
      mul_assoc y, swapElt_mul_self, mul_one, hy]

private theorem map_swap_dualSpinorSpace (A : Finset (Fin n)) (j : Fin n) :
    (S.dualSpinorSpace A).map (S.swapEquivL j).toLinearMap =
      S.dualSpinorSpace (symmDiff A {j}) := by
  ext y
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_dualSpinorSpace_iff] at hx ⊢
    simp only [LinearEquiv.coe_coe, swapEquivL_apply]
    rw [← swap_conj_spinorIdem, mul_assoc, mul_assoc, ← mul_assoc (S.swapElt j) (S.swapElt j),
      swapElt_mul_self, one_mul, hx]
  · intro hy
    refine ⟨S.swapElt j * y, ?_, by simp [swapEquivL_apply, ← mul_assoc, swapElt_mul_self]⟩
    rw [mem_dualSpinorSpace_iff] at hy ⊢
    rw [← symmDiff_symmDiff_singleton A j, ← swap_conj_spinorIdem, mul_assoc, mul_assoc,
      ← mul_assoc (S.swapElt j) (S.swapElt j), swapElt_mul_self, one_mul, hy]

private theorem insert_eq_symmDiff {A : Finset (Fin n)} {j : Fin n} (h : j ∉ A) :
    insert j A = symmDiff A {j} := by
  ext k; by_cases hk : k = j <;> simp [Finset.mem_symmDiff, hk, h]

/-- **The spinor spaces are isomorphic**: they all have the same dimension. -/
theorem finrank_spinorSpace_eq (A B : Finset (Fin n)) :
    Module.finrank ℂ (S.spinorSpace A) = Module.finrank ℂ (S.spinorSpace B) := by
  suffices h : ∀ A, Module.finrank ℂ (S.spinorSpace A) = Module.finrank ℂ (S.spinorSpace ∅) by
    rw [h A, h B]
  intro A
  induction A using Finset.induction_on with
  | empty => rfl
  | insert j A hj ih =>
    rw [insert_eq_symmDiff hj, ← map_swap_spinorSpace, LinearEquiv.finrank_map_eq, ih]

/-- **The dual spinor spaces are isomorphic**. -/
theorem finrank_dualSpinorSpace_eq (A B : Finset (Fin n)) :
    Module.finrank ℂ (S.dualSpinorSpace A) = Module.finrank ℂ (S.dualSpinorSpace B) := by
  suffices h : ∀ A, Module.finrank ℂ (S.dualSpinorSpace A) =
      Module.finrank ℂ (S.dualSpinorSpace ∅) by
    rw [h A, h B]
  intro A
  induction A using Finset.induction_on with
  | empty => rfl
  | insert j A hj ih =>
    rw [insert_eq_symmDiff hj, ← map_swap_dualSpinorSpace, LinearEquiv.finrank_map_eq, ih]

end CliffordGens

end ClassicalAnalysis
