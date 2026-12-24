/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.GeneralizedMoisilTheodoresco
public import CliffordAnalysis.Polynomial.CoordinateEmbedding
public import CliffordAnalysis.Spherical.MonogenicKernel

/-!
# Conjugate harmonics, harmonic potentials and primitives of generalized Moisil–Théodoresco systems

[Del10, §2, §4, pp. 151–162], on `ℝ^{m+1}` with points `(x₀, x)`: the paper's `e₀, e₁, …, e_m` are
the generators of index `0, …, m` of `Cl_{0,m+1}`, `Cl_{0,m}` is spanned by the `e_A` with `0 ∉ A`
(the image of `Cl_{0,m}` under `eⱼ ↦ e_{j+1}`, `spatialClifford`), `∂ₓ = ∑_{j≥1} eⱼ∂ⱼ` is
`diracOn (spatialIndices m)` and `∂ₓ^±` are `diracOuterOn`, `diracInnerOn` over the same indices.

* `cliffordCoordFilter_zero_notMem_add_mem`, `exists_eq_add_conjE0_smul`,
  `eq_zero_of_add_conjE0_smul_eq_zero` — **(2.3)**: every `Cl_{0,m+1}`-valued polynomial is uniquely
  `W = U + ē₀V` with `U`, `V` `Cl_{0,m}`-valued (`ē₀ = −e₀`), and `W` is `Cl^{(c,p,q)}`-valued iff
  `U` is `Cl^{(c,p,q)}_{0,m}`- and `V` is `Cl^{(c−1,p,q)}_{0,m}`-valued
  (`add_conjE0_smul_mem_gmt_iff`);
* `polynomialDirac_add_conjE0_smul` — `∂(U + ē₀V) = (∂ₓU + ∂₀V) + e₀(∂₀U + ∂ₓV)`, and
  `polynomialDirac_add_conjE0_smul_eq_zero_iff` — **(4.2)**: `W` is monogenic iff
  `∂₀U + ∂ₓV = 0` and `∂ₓU + ∂₀V = 0`; `cauchyRiemann_eq` — `Dₓ = ē₀∂ₓ = ∂₀ + ē₀∂ₓ`, and
  `conjCauchyRiemann` — `D̄ₓ = ∂₀ − ē₀∂ₓ`;
* polynomials in `x` only are the image of `CliffordPolynomial m` under `polyEmbed (Fin.succEmb m)`
  (`exists_polyEmbed_eq`), which carries `∂^±`, `Δ`, the grades and the degrees across;
* `exists_harmonic_polyPartial_zero_eq` — a harmonic `U` homogeneous of degree `k` with
  coefficients in a filter is `∂₀H̃` for a harmonic `H̃` of degree `k + 1` with coefficients in the
  same filter, `m ≥ 1` (the step (4.6)–(4.7));
* `exists_conjugate_iff` — **Theorem 4.1**, `exists_harmonicPotential` — the potential `H*` of
  (4.9) with Remark (1), `harmonicPlus_eq_of_le` — **Remark (2), Proposition 4.2**,
  `mem_gmtMonogenic_iff_exists_conjCauchyRiemann` — **Theorem 4.4**, and
  `exists_primitive` — **Theorem 4.6**.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "e₀" => euclideanCliffordGenerator (0 : Fin (m + 1))

/-! ### The spatial indices and the `Cl_{0,m}`-valued polynomials -/

/-- The spatial indices `1, …, m` of `ℝ^{m+1}`. -/
def spatialIndices (m : ℕ) : Finset (Fin (m + 1)) :=
  univ.map (Fin.succEmb m)

private theorem mem_spatialIndices {i : Fin (m + 1)} : i ∈ spatialIndices m ↔ i ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨j, -, rfl⟩ := mem_map.1 h
    exact Fin.succ_ne_zero j
  · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h
    exact mem_map.2 ⟨j, mem_univ _, rfl⟩

private theorem insert_zero_spatialIndices : insert (0 : Fin (m + 1)) (spatialIndices m) = univ := by
  ext i
  by_cases h : i = 0 <;> simp [h, mem_spatialIndices]

private theorem zero_notMem_spatialIndices : (0 : Fin (m + 1)) ∉ spatialIndices m := by
  simp [mem_spatialIndices]

/-- **The `Cl_{0,m}`-valued polynomials** on `ℝ^{m+1}`: coefficients `e_A` with `0 ∉ A`. -/
def spatialCoeffPolynomials (m : ℕ) : Submodule ℝ (CliffordPolynomial (m + 1)) :=
  coordFilterPolynomials fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A

/-- The embedding `Cl_{0,m} → Cl_{0,m+1}`, `eⱼ ↦ e_{j+1}`. -/
abbrev spatialClifford (m : ℕ) : EuclideanCliffordAlgebra m →ₐ[ℝ] EuclideanCliffordAlgebra (m + 1) :=
  CliffordAlgebra.map (coordExtendIsometry (Fin.succEmb m))

/-! ### `e₀` on the coefficients -/

private theorem genZero_mul_monomial_of_notMem {B : Finset (Fin (m + 1))} (hB : 0 ∉ B) :
    e₀ * euclideanCliffordMonomial (m + 1) B = euclideanCliffordMonomial (m + 1) (insert 0 B) := by
  rw [euclideanCliffordMonomial_insert_of_lt (fun x hx => Fin.pos_of_ne_zero
    (fun h => hB (h ▸ hx))) hB]
  rfl

private theorem genZero_mul_monomial_of_mem {A : Finset (Fin (m + 1))} (hA : 0 ∈ A) :
    e₀ * euclideanCliffordMonomial (m + 1) A = -euclideanCliffordMonomial (m + 1) (A.erase 0) := by
  conv_lhs => rw [← insert_erase hA, ← genZero_mul_monomial_of_notMem (notMem_erase 0 A)]
  rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]

/-- The filter `0 ∉ A` plus the filter `0 ∈ A` is the identity. -/
theorem cliffordCoordFilter_zero_notMem_add_mem :
    cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) +
      cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) = 1 := by
  apply (euclideanCliffordBasis (m + 1)).ext
  intro B
  simp only [LinearMap.add_apply, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial,
    one_apply_eq_self]
  by_cases h : (0 : Fin (m + 1)) ∈ B <;> simp [h]

/-- `e₀` sends the `Cl_{0,m}`-coefficients to the filter `0 ∈ A`. -/
private theorem genZero_comp_filter_notMem :
    cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) ∘ₗ
        LinearMap.mulLeft ℝ e₀ ∘ₗ
          cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) =
      LinearMap.mulLeft ℝ e₀ ∘ₗ
        cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) :=
  cliffordCoordFilter_comp_of_monomial _ fun B hB => by
    simp only [LinearMap.mulLeft_apply, genZero_mul_monomial_of_notMem hB,
      cliffordCoordFilter_monomial, mem_insert_self, ite_true]

/-- `e₀` sends the filter `0 ∈ A` to the `Cl_{0,m}`-coefficients. -/
private theorem genZero_comp_filter_mem :
    cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) ∘ₗ
        LinearMap.mulLeft ℝ e₀ ∘ₗ
          cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) =
      LinearMap.mulLeft ℝ e₀ ∘ₗ
        cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) :=
  cliffordCoordFilter_comp_of_monomial _ fun B hB => by
    simp only [LinearMap.mulLeft_apply, genZero_mul_monomial_of_mem hB, map_neg,
      cliffordCoordFilter_monomial, notMem_erase, not_false_eq_true, ite_true]

private theorem genZero_smul_mem_filter_mem {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) :
    e₀ • V ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A := by
  rw [← polyCoeffMap_mulLeft]
  exact polyCoeffMap_mem_coordFilterPolynomials genZero_comp_filter_notMem hV

private theorem genZero_smul_mem_spatial {F : CliffordPolynomial (m + 1)}
    (hF : F ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) :
    e₀ • F ∈ spatialCoeffPolynomials m := by
  rw [← polyCoeffMap_mulLeft]
  exact polyCoeffMap_mem_coordFilterPolynomials genZero_comp_filter_mem hF

private theorem conjE0_mul_genZero : -e₀ * e₀ = 1 := by
  rw [neg_mul, euclideanCliffordGenerator_sq, neg_neg]

private theorem genZero_mul_conjE0 : e₀ * -e₀ = 1 := by
  rw [mul_neg, euclideanCliffordGenerator_sq, neg_neg]

/-- **[Del10, (2.3)], uniqueness**: for `Cl_{0,m}`-valued `U`, `V`, `U + ē₀V = 0` forces
`U = V = 0`. -/
theorem eq_zero_of_add_conjE0_smul_eq_zero {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m)
    (h : U + (-e₀) • V = 0) : U = 0 ∧ V = 0 := by
  have hV' : polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∉ A) ((-e₀) • V) = 0 := by
    rw [show (-e₀) • V = -(e₀ • V) from neg_smul e₀ V, map_neg, neg_eq_zero]
    exact polyCoeffMap_eq_zero_of_disjoint (fun A hA hA' => hA' hA) (genZero_smul_mem_filter_mem hV)
  have h1 := congrArg (polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∉ A)) h
  rw [map_add, hV', add_zero, map_zero, show polyCoeffMap _ U = U from hU] at h1
  refine ⟨h1, ?_⟩
  rw [h1, zero_add] at h
  have h2 := congrArg (e₀ • ·) h
  simpa only [smul_smul, genZero_mul_conjE0, one_smul, smul_zero] using h2

/-- **[Del10, (2.3)], existence**: every `W` is `U + ē₀V` with `U`, `V` `Cl_{0,m}`-valued:
`U = [W]_{0 ∉ A}`, `V = e₀[W]_{0 ∈ A}`. -/
theorem exists_eq_add_conjE0_smul (W : CliffordPolynomial (m + 1)) :
    ∃ U ∈ spatialCoeffPolynomials m, ∃ V ∈ spatialCoeffPolynomials m, W = U + (-e₀) • V := by
  set F := polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
    (0 : Fin (m + 1)) ∈ A) W
  refine ⟨_, polyCoeffMap_cliffordCoordFilter_mem _ W, e₀ • F,
    genZero_smul_mem_spatial (polyCoeffMap_cliffordCoordFilter_mem _ W), ?_⟩
  rw [smul_smul, conjE0_mul_genZero, one_smul, ← LinearMap.add_apply, ← polyCoeffMap_add,
    cliffordCoordFilter_zero_notMem_add_mem, polyCoeffMap_one]
  rfl

/-! ### Grades and `e₀` -/

private theorem gradeProj_monomial (s : ℕ) (B : Finset (Fin (m + 1))) :
    gradeProj (m + 1) s (euclideanCliffordMonomial (m + 1) B) =
      if B.card = s then euclideanCliffordMonomial (m + 1) B else 0 := by
  have hB := euclideanCliffordMonomial_mem_euclideanGrade (n := m + 1) B
  split_ifs with h
  · exact gradeProj_of_mem (by simpa [h] using hB)
  · exact gradeProj_of_mem_of_ne hB h

/-- `[e₀V]_{s+1} = e₀[V]_s` for `Cl_{0,m}`-valued `V`. -/
private theorem polyGradeProj_succ_genZero_smul (s : ℕ) {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) :
    polyGradeProj (m + 1) (s + 1) (e₀ • V) = e₀ • polyGradeProj (m + 1) s V := by
  have hL : gradeProj (m + 1) (s + 1) * LinearMap.mulLeft ℝ e₀ *
      cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) =
      LinearMap.mulLeft ℝ e₀ * gradeProj (m + 1) s *
        cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) := by
    apply (euclideanCliffordBasis (m + 1)).ext
    intro B
    simp only [mul_apply_eq_comp, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial]
    by_cases hB : (0 : Fin (m + 1)) ∈ B
    · simp [hB]
    · simp only [hB, not_false_eq_true, ite_true]
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, genZero_mul_monomial_of_notMem hB,
        gradeProj_monomial, gradeProj_monomial, card_insert_of_notMem hB]
      split_ifs <;> simp_all [genZero_mul_monomial_of_notMem hB]
  have key := congrArg (fun L => polyCoeffMap L V) hL
  simp only [← polyCoeffMap_mul, mul_apply_eq_comp] at key
  rw [show polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∉ A) V = V from hV, polyCoeffMap_mulLeft, polyCoeffMap_mulLeft] at key
  exact key

/-- `[e₀V]_0 = 0` for `Cl_{0,m}`-valued `V`. -/
private theorem polyGradeProj_zero_genZero_smul {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) : polyGradeProj (m + 1) 0 (e₀ • V) = 0 :=
  polyGradeProj_eq_zero_of_mem_coordFilter_card (G := fun s => s ≠ 0)
    (coordFilterPolynomials_mono (fun A hA => by
      simp only [ne_eq, card_eq_zero]; rintro rfl; exact notMem_empty _ hA)
      (genZero_smul_mem_filter_mem hV)) (by simp)

/-- `[e₀F]_s = e₀[F]_{s+1}` for `F` in the filter `0 ∈ A`. -/
private theorem polyGradeProj_genZero_smul_of_mem (s : ℕ) {F : CliffordPolynomial (m + 1)}
    (hF : F ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) :
    polyGradeProj (m + 1) s (e₀ • F) = e₀ • polyGradeProj (m + 1) (s + 1) F := by
  have hL : gradeProj (m + 1) s * LinearMap.mulLeft ℝ e₀ *
      cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) =
      LinearMap.mulLeft ℝ e₀ * gradeProj (m + 1) (s + 1) *
        cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) := by
    apply (euclideanCliffordBasis (m + 1)).ext
    intro B
    simp only [mul_apply_eq_comp, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial]
    by_cases hB : (0 : Fin (m + 1)) ∈ B
    · simp only [hB, ite_true]
      rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, genZero_mul_monomial_of_mem hB, map_neg,
        gradeProj_monomial, gradeProj_monomial, card_erase_of_mem hB]
      have : 1 ≤ B.card := card_pos.2 ⟨0, hB⟩
      split_ifs with h1 h2 h2
      · rw [genZero_mul_monomial_of_mem hB]
      · omega
      · omega
      · simp
    · simp [hB]
  have key := congrArg (fun L => polyCoeffMap L F) hL
  simp only [← polyCoeffMap_mul, mul_apply_eq_comp] at key
  rw [show polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∈ A) F = F from hF, polyCoeffMap_mulLeft, polyCoeffMap_mulLeft] at key
  exact key

/-- The grade parts of a `Cl_{0,m}`-valued polynomial are `Cl_{0,m}`-valued. -/
private theorem polyGradeProj_mem_spatial (s : ℕ) {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) : polyGradeProj (m + 1) s V ∈ spatialCoeffPolynomials m := by
  refine polyCoeffMap_mem_coordFilterPolynomials (cliffordCoordFilter_comp_of_monomial _
    fun B hB => ?_) hV
  rw [gradeProj_monomial]
  split_ifs
  · simp [cliffordCoordFilter_monomial, hB]
  · rw [map_zero]

/-! ### The spatial operators keep the `Cl_{0,m}`-valued polynomials -/

private theorem filter_spatial_of_symmDiff {i : Fin (m + 1)} (hi : i ≠ 0)
    (L : EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1))
    (hL : ∀ B, ∃ c : ℝ, L (euclideanCliffordMonomial (m + 1) B) =
      c • euclideanCliffordMonomial (m + 1) (symmDiff B {i})) {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) : polyCoeffMap L P ∈ spatialCoeffPolynomials m :=
  polyCoeffMap_mem_coordFilterPolynomials (cliffordCoordFilter_comp_of_monomial _ fun B hB => by
    obtain ⟨c, hc⟩ := hL B
    have h0 : (0 : Fin (m + 1)) ∉ symmDiff B {i} := by
      simp only [mem_symmDiff, mem_singleton]; tauto
    rw [hc, map_smul, cliffordCoordFilter_monomial]
    simp [h0]) hP

private theorem gen_mul_monomial_symmDiff (i : Fin (m + 1)) (B : Finset (Fin (m + 1))) :
    ∃ c : ℝ, euclideanCliffordGenerator i * euclideanCliffordMonomial (m + 1) B =
      c • euclideanCliffordMonomial (m + 1) (symmDiff B {i}) :=
  ⟨_, gen_mul_euclideanCliffordMonomial i B⟩

private theorem coeffOuter_mem_spatial {i : Fin (m + 1)} (hi : i ≠ 0)
    {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) : coeffOuter i P ∈ spatialCoeffPolynomials m :=
  filter_spatial_of_symmDiff hi _ (fun B => by
    obtain ⟨c, hc⟩ := gen_mul_monomial_symmDiff i B
    change ∃ c', vectorOuter _ _ = _
    rw [vectorOuter_gen_monomial]
    split_ifs
    · exact ⟨0, by simp⟩
    · exact ⟨c, hc⟩) hP

private theorem coeffInner_mem_spatial {i : Fin (m + 1)} (hi : i ≠ 0)
    {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) : coeffInner i P ∈ spatialCoeffPolynomials m :=
  filter_spatial_of_symmDiff hi _ (fun B => by
    obtain ⟨c, hc⟩ := gen_mul_monomial_symmDiff i B
    change ∃ c', vectorInner _ _ = _
    rw [vectorInner_gen_monomial]
    split_ifs
    · exact ⟨c, hc⟩
    · exact ⟨0, by simp⟩) hP

private theorem diracOuterOn_mem_spatial {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) :
    diracOuterOn (spatialIndices m) P ∈ spatialCoeffPolynomials m := by
  rw [diracOuterOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => coeffOuter_mem_spatial (mem_spatialIndices.1 hi)
    (polyPartial_mem_coordFilterPolynomials i hP)

private theorem diracInnerOn_mem_spatial {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) :
    diracInnerOn (spatialIndices m) P ∈ spatialCoeffPolynomials m := by
  rw [diracInnerOn, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i hi => coeffInner_mem_spatial (mem_spatialIndices.1 hi)
    (polyPartial_mem_coordFilterPolynomials i hP)

theorem diracOn_mem_spatial {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) :
    diracOn (spatialIndices m) P ∈ spatialCoeffPolynomials m := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply]
  exact add_mem (diracOuterOn_mem_spatial hP) (diracInnerOn_mem_spatial hP)

/-! ### (4.2): the Dirac operator on `U + ē₀V` -/

private theorem polyPartial_cliffordSmul {n : ℕ} (i : Fin n) (a : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) : polyPartial i (a • P) = a • polyPartial i P :=
  (polynomialPartialDerivative i).map_smul a P

/-- `∂ = e₀∂₀ + ∂ₓ`. -/
theorem polynomialDirac_eq_genZero_add (P : CliffordPolynomial (m + 1)) :
    polynomialDirac P = e₀ • polyPartial 0 P + diracOn (spatialIndices m) P := by
  rw [← diracOn_univ, ← insert_zero_spatialIndices, diracOn, diracOn,
    sum_insert zero_notMem_spatialIndices, LinearMap.add_apply, mul_apply_eq_comp,
    polyCoeffMap_mulLeft]

/-- `∂ₓ(e₀V) = −e₀∂ₓV`: the spatial generators anticommute with `e₀`. -/
private theorem diracOn_spatial_genZero_smul (V : CliffordPolynomial (m + 1)) :
    diracOn (spatialIndices m) (e₀ • V) = -(e₀ • diracOn (spatialIndices m) V) := by
  simp only [diracOn, LinearMap.sum_apply, smul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [mul_apply_eq_comp, polyCoeffMap_mulLeft]
  change euclideanCliffordGenerator i • polynomialPartialDerivative i (e₀ • V) = _
  rw [map_smul, smul_smul, smul_smul, ← neg_smul]
  congr 1
  exact eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute
    (mem_spatialIndices.1 hi))

/-- **`∂(U + ē₀V) = (∂ₓU + ∂₀V) + e₀(∂₀U + ∂ₓV)`**. -/
theorem polynomialDirac_add_conjE0_smul (U V : CliffordPolynomial (m + 1)) :
    polynomialDirac (U + (-e₀) • V) =
      (diracOn (spatialIndices m) U + polyPartial 0 V) +
        e₀ • (polyPartial 0 U + diracOn (spatialIndices m) V) := by
  rw [polynomialDirac_eq_genZero_add, show (-e₀) • V = -(e₀ • V) from neg_smul e₀ V, map_add,
    map_neg, map_add, map_neg, diracOn_spatial_genZero_smul]
  rw [polyPartial_cliffordSmul, smul_add, smul_neg, smul_smul, euclideanCliffordGenerator_sq,
    neg_smul, one_smul, neg_neg, neg_neg, smul_add]
  abel

/-- **[Del10, (4.2)]**: for `Cl_{0,m}`-valued `U`, `V`, `U + ē₀V` is monogenic iff
`∂₀U + ∂ₓV = 0` and `∂ₓU + ∂₀V = 0`. -/
theorem polynomialDirac_add_conjE0_smul_eq_zero_iff {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m) :
    polynomialDirac (U + (-e₀) • V) = 0 ↔
      polyPartial 0 U + diracOn (spatialIndices m) V = 0 ∧
        diracOn (spatialIndices m) U + polyPartial 0 V = 0 := by
  rw [polynomialDirac_add_conjE0_smul]
  constructor
  · intro h
    have hA := add_mem (diracOn_mem_spatial hU) (polyPartial_mem_coordFilterPolynomials 0 hV)
    have hB := neg_mem (add_mem (polyPartial_mem_coordFilterPolynomials 0 hU)
      (diracOn_mem_spatial hV))
    obtain ⟨h1, h2⟩ := eq_zero_of_add_conjE0_smul_eq_zero hA hB (by
      rw [show ∀ X : CliffordPolynomial (m + 1), (-e₀) • X = -(e₀ • X) from fun X => neg_smul e₀ X,
        smul_neg, neg_neg]; exact h)
    exact ⟨neg_eq_zero.mp h2, h1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, smul_zero, add_zero]

/-! ### The Cauchy–Riemann operators -/

/-- **The Cauchy–Riemann operator** `Dₓ = ∂₀ + ē₀∂ₓ` of `ℝ^{m+1}` [Del10, §4, p. 156]. -/
def cauchyRiemann (m : ℕ) : Module.End ℝ (CliffordPolynomial (m + 1)) :=
  polyPartial 0 + polyCoeffMap (LinearMap.mulLeft ℝ (-euclideanCliffordGenerator (0 : Fin (m + 1)))) *
    diracOn (spatialIndices m)

/-- **Its conjugate** `D̄ₓ = ∂₀ − ē₀∂ₓ` [Del10, §4, p. 156]. -/
def conjCauchyRiemann (m : ℕ) : Module.End ℝ (CliffordPolynomial (m + 1)) :=
  polyPartial 0 - polyCoeffMap (LinearMap.mulLeft ℝ (-euclideanCliffordGenerator (0 : Fin (m + 1)))) *
    diracOn (spatialIndices m)

theorem conjCauchyRiemann_apply (P : CliffordPolynomial (m + 1)) :
    conjCauchyRiemann m P = polyPartial 0 P + (-e₀) • (-diracOn (spatialIndices m) P) := by
  rw [conjCauchyRiemann, LinearMap.sub_apply, mul_apply_eq_comp, polyCoeffMap_mulLeft, smul_neg,
    sub_eq_add_neg]

/-- **`Dₓ = ē₀∂ₓ`** [Del10, §4, p. 156]. -/
theorem cauchyRiemann_eq (P : CliffordPolynomial (m + 1)) :
    cauchyRiemann m P = (-e₀) • polynomialDirac P := by
  rw [cauchyRiemann, LinearMap.add_apply, mul_apply_eq_comp, polyCoeffMap_mulLeft,
    polynomialDirac_eq_genZero_add, smul_add, smul_smul, conjE0_mul_genZero, one_smul]

/-- **`∂ₓF = 0 ⇔ DₓF = 0`** [Del10, (4.2)]. -/
theorem cauchyRiemann_eq_zero_iff (P : CliffordPolynomial (m + 1)) :
    cauchyRiemann m P = 0 ↔ polynomialDirac P = 0 := by
  rw [cauchyRiemann_eq]
  refine ⟨fun h => ?_, fun h => by rw [h, smul_zero]⟩
  have h2 := congrArg (e₀ • ·) h
  simpa only [smul_smul, genZero_mul_conjE0, one_smul, smul_zero] using h2

/-! ### Polynomials in `x` only: `polyEmbed (Fin.succEmb m)` -/

local notation "ι₀" => polyEmbed (Fin.succEmb m)

theorem strictMono_succEmb : StrictMono (Fin.succEmb m) := by
  rw [Fin.coe_succEmb]; exact Fin.strictMono_succ

private theorem polyCoeffMap_polyEmbed
    (L : EuclideanCliffordAlgebra (m + 1) →ₗ[ℝ] EuclideanCliffordAlgebra (m + 1))
    (L' : EuclideanCliffordAlgebra m →ₗ[ℝ] EuclideanCliffordAlgebra m)
    (h : L ∘ₗ (spatialClifford m).toLinearMap = (spatialClifford m).toLinearMap ∘ₗ L')
    (Q : CliffordPolynomial m) : polyCoeffMap L (ι₀ Q) = ι₀ (polyCoeffMap L' Q) := by
  induction Q using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polyEmbed_tmul, polyCoeffMap_tmul, polyCoeffMap_tmul, polyEmbed_tmul]
      exact congrArg (· ⊗ₜ[ℝ] _) (LinearMap.congr_fun h a)
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add, map_add]

private theorem spatialClifford_monomial (B : Finset (Fin m)) :
    spatialClifford m (euclideanCliffordMonomial m B) =
      euclideanCliffordMonomial (m + 1) (B.map (Fin.succEmb m)) :=
  cliffordMap_coordExtend_monomial strictMono_succEmb B

private theorem zero_notMem_map_succEmb (B : Finset (Fin m)) :
    (0 : Fin (m + 1)) ∉ B.map (Fin.succEmb m) := by
  simp [Fin.succ_ne_zero]

/-- `polyEmbed` lands in the `Cl_{0,m}`-valued polynomials. -/
theorem polyEmbed_mem_spatial (Q : CliffordPolynomial m) : ι₀ Q ∈ spatialCoeffPolynomials m := by
  change polyCoeffMap _ (ι₀ Q) = ι₀ Q
  rw [polyCoeffMap_polyEmbed _ LinearMap.id ?_, polyCoeffMap, LinearMap.rTensor_id,
    LinearMap.id_apply]
  apply (euclideanCliffordBasis m).ext
  intro B
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, euclideanCliffordBasis_eq_monomial,
    spatialClifford_monomial, cliffordCoordFilter_monomial, LinearMap.id_apply]
  simp

/-- `polyEmbed` gives polynomials independent of `x₀`. -/
theorem polyPartial_zero_polyEmbed (Q : CliffordPolynomial m) : polyPartial 0 (ι₀ Q) = 0 := by
  change polynomialPartialDerivative 0 (ι₀ Q) = 0
  exact polynomialPartialDerivative_polyEmbed_of_notMem _
    (fun ⟨j, hj⟩ => Fin.succ_ne_zero j (by rwa [Fin.coe_succEmb] at hj)) Q

private theorem polyPartial_succ_polyEmbed (j : Fin m) (Q : CliffordPolynomial m) :
    polyPartial j.succ (ι₀ Q) = ι₀ (polyPartial j Q) := by
  change polynomialPartialDerivative j.succ (ι₀ Q) = ι₀ (polynomialPartialDerivative j Q)
  rw [← polynomialPartialDerivative_polyEmbed (Fin.succEmb m) j Q, Fin.coe_succEmb]

private theorem polyGradeProj_polyEmbed (s : ℕ) (Q : CliffordPolynomial m) :
    polyGradeProj (m + 1) s (ι₀ Q) = ι₀ (polyGradeProj m s Q) := by
  refine polyCoeffMap_polyEmbed _ _ ?_ Q
  apply (euclideanCliffordBasis m).ext
  intro B
  have h1 := euclideanCliffordMonomial_mem_euclideanGrade (n := m) B
  have h2 := euclideanCliffordMonomial_mem_euclideanGrade (n := m + 1) (B.map (Fin.succEmb m))
  rw [card_map] at h2
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, euclideanCliffordBasis_eq_monomial,
    spatialClifford_monomial]
  by_cases h : B.card = s
  · rw [gradeProj_of_mem (by simpa [h] using h2), gradeProj_of_mem (by simpa [h] using h1),
      spatialClifford_monomial]
  · rw [gradeProj_of_mem_of_ne h2 h, gradeProj_of_mem_of_ne h1 h, map_zero]

private theorem spatialClifford_vectorOuter (j : Fin m) :
    vectorOuterL (standardBasisVector j.succ) ∘ₗ (spatialClifford m).toLinearMap =
      (spatialClifford m).toLinearMap ∘ₗ vectorOuterL (standardBasisVector j) := by
  apply (euclideanCliffordBasis m).ext
  intro B
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, euclideanCliffordBasis_eq_monomial,
    spatialClifford_monomial]
  change vectorOuter _ _ = spatialClifford m (vectorOuter _ _)
  rw [vectorOuter_gen_monomial, vectorOuter_gen_monomial]
  have hj : j.succ ∈ B.map (Fin.succEmb m) ↔ j ∈ B := by simp
  split_ifs with h1 h2 h2
  · rw [map_zero]
  · exact absurd (hj.1 h1) h2
  · exact absurd (hj.2 h2) h1
  · rw [map_mul, spatialClifford_monomial]
    have := (cliffordMap_coordExtend_generator (Fin.succEmb m) j).symm
    rw [Fin.coe_succEmb] at this
    exact congrArg (· * _) this

private theorem spatialClifford_vectorInner (j : Fin m) :
    vectorInnerL (standardBasisVector j.succ) ∘ₗ (spatialClifford m).toLinearMap =
      (spatialClifford m).toLinearMap ∘ₗ vectorInnerL (standardBasisVector j) := by
  apply (euclideanCliffordBasis m).ext
  intro B
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, euclideanCliffordBasis_eq_monomial,
    spatialClifford_monomial]
  change vectorInner _ _ = spatialClifford m (vectorInner _ _)
  rw [vectorInner_gen_monomial, vectorInner_gen_monomial]
  have hj : j.succ ∈ B.map (Fin.succEmb m) ↔ j ∈ B := by simp
  split_ifs with h1 h2 h2
  · rw [map_mul, spatialClifford_monomial]
    have := (cliffordMap_coordExtend_generator (Fin.succEmb m) j).symm
    rw [Fin.coe_succEmb] at this
    exact congrArg (· * _) this
  · exact absurd (hj.1 h1) h2
  · exact absurd (hj.2 h2) h1
  · rw [map_zero]

/-- `∂ₓ ∧ polyEmbed Q = polyEmbed (∂ ∧ Q)`. -/
private theorem diracOuterOn_polyEmbed (Q : CliffordPolynomial m) :
    diracOuterOn (spatialIndices m) (ι₀ Q) = ι₀ (diracOuterOn univ Q) := by
  rw [diracOuterOn, diracOuterOn, spatialIndices, sum_map, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp, Fin.coe_succEmb]
  rw [polyPartial_succ_polyEmbed, coeffOuter, coeffOuter,
    polyCoeffMap_polyEmbed _ _ (spatialClifford_vectorOuter j)]

/-- `∂ₓ • polyEmbed Q = polyEmbed (∂ • Q)`. -/
private theorem diracInnerOn_polyEmbed (Q : CliffordPolynomial m) :
    diracInnerOn (spatialIndices m) (ι₀ Q) = ι₀ (diracInnerOn univ Q) := by
  rw [diracInnerOn, diracInnerOn, spatialIndices, sum_map, LinearMap.sum_apply, LinearMap.sum_apply,
    map_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_apply_eq_comp, Fin.coe_succEmb]
  rw [polyPartial_succ_polyEmbed, coeffInner, coeffInner,
    polyCoeffMap_polyEmbed _ _ (spatialClifford_vectorInner j)]

/-- `∂ₓ polyEmbed Q = polyEmbed (∂Q)`. -/
theorem diracOn_polyEmbed (Q : CliffordPolynomial m) :
    diracOn (spatialIndices m) (ι₀ Q) = ι₀ (polynomialDirac Q) := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply, diracOuterOn_polyEmbed,
    diracInnerOn_polyEmbed, ← map_add, ← LinearMap.add_apply, diracOuterOn_add_diracInnerOn,
    diracOn_univ]

/-- `Δ polyEmbed Q = polyEmbed (ΔQ)`. -/
private theorem polynomialLaplacian_polyEmbed (Q : CliffordPolynomial m) :
    polynomialLaplacian (ι₀ Q) = ι₀ (polynomialLaplacian Q) := by
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, Fin.sum_univ_succ, map_sum]
  rw [show polynomialPartialDerivative 0 (ι₀ Q) = 0 from polyPartial_zero_polyEmbed Q, map_zero,
    zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [show polynomialPartialDerivative j.succ (ι₀ Q) = ι₀ (polyPartial j Q) from
    polyPartial_succ_polyEmbed j Q]
  exact polyPartial_succ_polyEmbed j _

/-- `E polyEmbed Q = polyEmbed (EQ)`. -/
private theorem polynomialEuler_polyEmbed (Q : CliffordPolynomial m) :
    polynomialEuler (ι₀ Q) = ι₀ (polynomialEuler Q) := by
  rw [polynomialEuler_eq_sum, polynomialEuler_eq_sum, Fin.sum_univ_succ, map_sum]
  rw [show polynomialPartialDerivative 0 (ι₀ Q) = 0 from polyPartial_zero_polyEmbed Q, map_zero,
    zero_add]
  refine sum_congr rfl fun j _ => ?_
  rw [show polynomialPartialDerivative j.succ (ι₀ Q) = ι₀ (polyPartial j Q) from
    polyPartial_succ_polyEmbed j Q, polyEmbed_coordinateMultiplication, Fin.coe_succEmb]
  rfl

theorem polyEmbed_mem_homogeneous {k : ℕ} {Q : CliffordPolynomial m}
    (hQ : Q ∈ homogeneousCliffordSubmodule m k) :
    ι₀ Q ∈ homogeneousCliffordSubmodule (m + 1) k := by
  obtain ⟨z, rfl⟩ := hQ
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul]
      exact CliffordPolynomial.tmul_mem_homogeneous _
        (((MvPolynomial.mem_homogeneousSubmodule _ _).mp p.2).rename_isHomogeneous)
  | add x y hx hy => rw [map_add, map_add]; exact add_mem hx hy

/-- `polyEmbed` reflects homogeneity. -/
private theorem mem_homogeneous_of_polyEmbed {k : ℕ} {Q : CliffordPolynomial m}
    (hQ : ι₀ Q ∈ homogeneousCliffordSubmodule (m + 1) k) :
    Q ∈ homogeneousCliffordSubmodule m k := by
  by_cases h0 : Q = 0
  · rw [h0]; exact zero_mem _
  have hE : polynomialEuler Q = (k : ℝ) • Q := by
    apply polyEmbed_injective strictMono_succEmb
    rw [← polynomialEuler_polyEmbed, polynomialEuler_eq_nsmul_of_mem_homogeneous hQ, map_smul,
      Nat.cast_smul_eq_nsmul]
  obtain ⟨l, hl, hQl⟩ := exists_mem_homogeneous_of_polynomialEuler_eq_smul h0 hE
  rwa [show l = k by exact_mod_cast hl] at hQl

/-- `polyEmbed` reflects the grades. -/
private theorem polyGradeProj_eq_zero_of_polyEmbed {s : ℕ} {Q : CliffordPolynomial m}
    (h : polyGradeProj (m + 1) s (ι₀ Q) = 0) : polyGradeProj m s Q = 0 :=
  polyEmbed_injective strictMono_succEmb (by rw [← polyGradeProj_polyEmbed, h, map_zero])

private theorem mem_coordFilter_card_of_polyEmbed {G : ℕ → Prop} [DecidablePred G]
    {Q : CliffordPolynomial m}
    (h : ι₀ Q ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => G A.card) :
    Q ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card :=
  mem_coordFilter_card_iff.2 fun s hs =>
    polyGradeProj_eq_zero_of_polyEmbed (mem_coordFilter_card_iff.1 h s hs)

theorem polyEmbed_mem_coordFilter_card {G : ℕ → Prop} [DecidablePred G] {Q : CliffordPolynomial m}
    (h : Q ∈ coordFilterPolynomials fun A : Finset (Fin m) => G A.card) :
    ι₀ Q ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => G A.card :=
  mem_coordFilter_card_iff.2 fun s hs => by
    rw [polyGradeProj_polyEmbed, mem_coordFilter_card_iff.1 h s hs, map_zero]

/-! #### Every polynomial in `x` only is a `polyEmbed` -/

theorem cliffordPolynomialCoordinate_polyCoeffMap_filter {n : ℕ}
    (p : Finset (Fin n) → Prop) [DecidablePred p] (P : CliffordPolynomial n)
    (A : Finset (Fin n)) :
    cliffordPolynomialCoordinate n (polyCoeffMap (cliffordCoordFilter p) P) A =
      if p A then cliffordPolynomialCoordinate n P A else 0 := by
  induction P using TensorProduct.inductionOn with
  | tmul a q =>
      rw [polyCoeffMap_tmul, cliffordPolynomialCoordinate_tmul, cliffordPolynomialCoordinate_tmul,
        coord_cliffordCoordFilter]
      split_ifs <;> simp
  | add P Q hP hQ =>
      rw [map_add, map_add, Pi.add_apply, hP, hQ, map_add, Pi.add_apply]
      split_ifs <;> simp

private theorem exists_rename_succ_eq {q : MvPolynomial (Fin (m + 1)) ℝ}
    (h : MvPolynomial.pderiv 0 q = 0) : ∃ d : MvPolynomial (Fin m) ℝ,
      MvPolynomial.rename Fin.succ d = q := by
  set f : Fin (m + 1) ≃ Option (Fin m) := (ckVariableEquiv m).symm
  have hf0 : f 0 = none := rfl
  have h' : MvPolynomial.pderiv none (MvPolynomial.rename f q) = 0 := by
    have := MvPolynomial.pderiv_rename f.injective 0 q
    rw [hf0, h] at this
    simpa using this
  obtain ⟨d, hd⟩ := exists_rename_some_eq_of_pderiv_none_eq_zero h'
  refine ⟨d, ?_⟩
  have := congrArg (MvPolynomial.rename f.symm) hd
  rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, Equiv.symm_comp_self,
    MvPolynomial.rename_id, AlgHom.id_apply] at this
  rw [← this]
  congr 1

private theorem exists_map_succEmb_eq {A : Finset (Fin (m + 1))} (hA : (0 : Fin (m + 1)) ∉ A) :
    ∃ B : Finset (Fin m), B.map (Fin.succEmb m) = A := by
  refine ⟨A.preimage Fin.succ (Fin.succ_injective _).injOn, ?_⟩
  ext x
  simp only [mem_map, mem_preimage, Fin.coe_succEmb]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx
    obtain ⟨y, rfl⟩ := Fin.exists_succ_eq.2 (fun h => hA (h ▸ hx))
    exact ⟨y, hx, rfl⟩

/-- **The polynomials in `x` only**: a `Cl_{0,m}`-valued polynomial on `ℝ^{m+1}` independent of
`x₀` is `polyEmbed Q` for a polynomial `Q` on `ℝ^m`. -/
theorem exists_polyEmbed_eq {P : CliffordPolynomial (m + 1)} (hP : P ∈ spatialCoeffPolynomials m)
    (h0 : polyPartial 0 P = 0) : ∃ Q : CliffordPolynomial m, ι₀ Q = P := by
  set c := cliffordPolynomialCoordinate (m + 1) P
  have hc0 : ∀ A, (0 : Fin (m + 1)) ∈ A → c A = 0 := fun A hA => by
    have := cliffordPolynomialCoordinate_polyCoeffMap_filter
      (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) P A
    rw [show polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∉ A) P = P from hP] at this
    simpa [hA] using this
  have hcd : ∀ A, MvPolynomial.pderiv 0 (c A) = 0 := fun A => by
    rw [← cliffordPolynomialCoordinate_polynomialPartialDerivative]
    change cliffordPolynomialCoordinate (m + 1) (polyPartial 0 P) A = 0
    rw [h0, map_zero, Pi.zero_apply]
  choose d hd using fun A => exists_rename_succ_eq (hcd A)
  refine ⟨∑ B : Finset (Fin m), euclideanCliffordBasis m B ⊗ₜ[ℝ] d (B.map (Fin.succEmb m)), ?_⟩
  have hinj : Function.Injective fun B : Finset (Fin m) => B.map (Fin.succEmb m) :=
    Finset.map_injective _
  set F : Finset (Fin (m + 1)) → CliffordPolynomial (m + 1) :=
    fun A => euclideanCliffordBasis (m + 1) A ⊗ₜ[ℝ] c A
  have key : ∑ A, F A = ∑ B : Finset (Fin m), F (B.map (Fin.succEmb m)) := by
    calc ∑ A, F A = ∑ A ∈ univ.image fun B : Finset (Fin m) => B.map (Fin.succEmb m), F A := by
          refine (sum_subset (subset_univ _) fun A _ hA => ?_).symm
          have h0A : (0 : Fin (m + 1)) ∈ A := by
            by_contra h
            obtain ⟨B, rfl⟩ := exists_map_succEmb_eq h
            exact hA (mem_image_of_mem _ (mem_univ B))
          simp only [F, hc0 A h0A, TensorProduct.tmul_zero]
      _ = _ := sum_image fun _ _ _ _ h => hinj h
  have hP' : P = ∑ A, F A := (sum_tmul_cliffordPolynomialCoordinate P).symm
  rw [hP', key, map_sum]
  refine sum_congr rfl fun B _ => ?_
  simp only [F]
  rw [polyEmbed_tmul, euclideanCliffordBasis_eq_monomial, euclideanCliffordBasis_eq_monomial,
    spatialClifford_monomial, Fin.coe_succEmb, hd]

/-! ### Harmonic lifts in `x₀` -/

/-- For `m ≥ 1` a solid harmonic `u` of degree `k` on `ℝ^{m+1}` is `∂₀h` for a solid harmonic `h`
of degree `k + 1` ([Del07, (2.3)], read in the variables `Fin (m + 1)`). -/
theorem exists_pderiv_zero_eq_of_mem_scalarHarmonic (hm : 1 ≤ m) {k : ℕ}
    {u : MvPolynomial (Fin (m + 1)) ℝ} (hu : u ∈ scalarHarmonicSubmodule (m + 1) k) :
    ∃ h ∈ scalarHarmonicSubmodule (m + 1) (k + 1), MvPolynomial.pderiv 0 h = u := by
  rw [← map_solidHarmonicSubmodule] at hu
  obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hu
  obtain ⟨w, hw, hwv⟩ := exists_pderiv_none_eq_of_mem_solidHarmonicSubmodule hm hv
  refine ⟨MvPolynomial.rename (ckVariableEquiv m) w, ?_, ?_⟩
  · rw [← map_solidHarmonicSubmodule]
    exact Submodule.mem_map_of_mem hw
  · have := MvPolynomial.pderiv_rename (ckVariableEquiv m).injective none w
    rw [hwv] at this
    exact this

/-- **The harmonic lift in `x₀`** ([Del10, (4.6)–(4.7)]): for `m ≥ 1`, a harmonic `U` homogeneous of
degree `k` with coefficients in a filter is `∂₀H̃` for a harmonic `H̃` homogeneous of degree `k + 1`
with coefficients in the same filter. -/
theorem exists_harmonic_polyPartial_zero_eq (hm : 1 ≤ m) {p : Finset (Fin (m + 1)) → Prop}
    [DecidablePred p] {k : ℕ} {U : CliffordPolynomial (m + 1)}
    (hU : U ∈ homogeneousHarmonicSubmodule (m + 1) k) (hUp : U ∈ coordFilterPolynomials p) :
    ∃ H ∈ homogeneousHarmonicSubmodule (m + 1) (k + 1), H ∈ coordFilterPolynomials p ∧
      polyPartial 0 H = U := by
  rw [mem_homogeneousHarmonicSubmodule] at hU
  have hc : ∀ A, cliffordPolynomialCoordinate (m + 1) U A ∈ scalarHarmonicSubmodule (m + 1) k :=
    fun A => (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hU.1 A,
      by rw [ScalarHarmonic, ← cliffordPolynomialCoordinate_polynomialLaplacian, hU.2, map_zero,
        Pi.zero_apply]⟩
  choose h hh hhd using fun A => exists_pderiv_zero_eq_of_mem_scalarHarmonic hm (hc A)
  set H₀ := ∑ A, euclideanCliffordBasis (m + 1) A ⊗ₜ[ℝ] h A
  have hH₀ : H₀ ∈ homogeneousHarmonicSubmodule (m + 1) (k + 1) := by
    rw [mem_homogeneousHarmonicSubmodule]
    refine ⟨Submodule.sum_mem _ fun A _ => CliffordPolynomial.tmul_mem_homogeneous _
      ((mem_scalarHarmonicSubmodule _).1 (hh A)).1, ?_⟩
    rw [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_sum]
    refine sum_eq_zero fun A _ => ?_
    rw [polynomialLaplacianLinearMap_apply, show euclideanCliffordBasis (m + 1) A ⊗ₜ[ℝ] h A =
      CliffordPolynomial.tmul _ _ from rfl, polynomialLaplacian_tmul,
      (mem_scalarHarmonicSubmodule _).1 (hh A) |>.2, CliffordPolynomial.tmul, TensorProduct.tmul_zero]
  have hd : polyPartial 0 H₀ = U := by
    rw [map_sum]
    conv_rhs => rw [← sum_tmul_cliffordPolynomialCoordinate U]
    refine sum_congr rfl fun A _ => ?_
    rw [polyPartial_tmul, hhd]
  refine ⟨polyCoeffMap (cliffordCoordFilter p) H₀, ?_, polyCoeffMap_cliffordCoordFilter_mem p H₀, ?_⟩
  · rw [mem_homogeneousHarmonicSubmodule] at hH₀ ⊢
    exact ⟨polyCoeffMap_mem_homogeneous _ hH₀.1, by
      rw [PolynomialHarmonic, ← polyCoeffMap_polynomialLaplacian, hH₀.2, map_zero]⟩
  · rw [← mul_apply_eq_comp, ← polyCoeffMap_mul_polyPartial, mul_apply_eq_comp, hd]
    exact hUp

/-! ### `∂ₓ² = −Δ + ∂₀²` and the Cauchy–Riemann operators -/

private theorem polyPartial_diracOn (i : Fin (m + 1)) (S : Finset (Fin (m + 1)))
    (P : CliffordPolynomial (m + 1)) :
    polyPartial i (diracOn S P) = diracOn S (polyPartial i P) := by
  rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply, LinearMap.add_apply, map_add,
    polyPartial_diracOuterOn, polyPartial_diracInnerOn]

/-- **`∂ₓ² = −Δ + ∂₀²`**: the square of the spatial Dirac operator. -/
theorem diracOn_spatial_diracOn_spatial (P : CliffordPolynomial (m + 1)) :
    diracOn (spatialIndices m) (diracOn (spatialIndices m) P) =
      -polynomialLaplacian P + polyPartial 0 (polyPartial 0 P) := by
  have h := polynomialDirac_sq P
  rw [polynomialDirac_eq_genZero_add, polynomialDirac_eq_genZero_add] at h
  rw [← h]
  simp only [map_add, polyPartial_cliffordSmul, smul_add, smul_smul, euclideanCliffordGenerator_sq,
    neg_smul, one_smul, diracOn_spatial_genZero_smul, polyPartial_diracOn]
  abel

/-- **`D̄ₓDₓ = DₓD̄ₓ = Δ`** [Del10, §4, p. 156]. -/
theorem cauchyRiemann_conjCauchyRiemann (P : CliffordPolynomial (m + 1)) :
    cauchyRiemann m (conjCauchyRiemann m P) = polynomialLaplacian P ∧
      conjCauchyRiemann m (cauchyRiemann m P) = polynomialLaplacian P := by
  have hD : ∀ Q, cauchyRiemann m Q = polyPartial 0 Q + (-e₀) • diracOn (spatialIndices m) Q :=
    fun Q => by rw [cauchyRiemann, LinearMap.add_apply, mul_apply_eq_comp, polyCoeffMap_mulLeft]
  have hDb : ∀ Q, conjCauchyRiemann m Q =
      polyPartial 0 Q - (-e₀) • diracOn (spatialIndices m) Q :=
    fun Q => by rw [conjCauchyRiemann, LinearMap.sub_apply, mul_apply_eq_comp, polyCoeffMap_mulLeft]
  have hsq := diracOn_spatial_diracOn_spatial P
  have hc : ∀ Q : CliffordPolynomial (m + 1), (-e₀) • Q = -(e₀ • Q) := fun Q => neg_smul e₀ Q
  constructor
  · rw [hDb, hD, map_sub, map_sub, polyPartial_cliffordSmul, polyPartial_diracOn, hc, hc, hc,
      map_neg, diracOn_spatial_genZero_smul, smul_sub, smul_neg, smul_neg, neg_neg, smul_smul,
      euclideanCliffordGenerator_sq, neg_smul, one_smul, hsq]
    abel
  · rw [hD, hDb, map_add, map_add, polyPartial_cliffordSmul, polyPartial_diracOn, hc, hc, hc,
      map_neg, diracOn_spatial_genZero_smul, smul_add, smul_neg, smul_neg, neg_neg, smul_smul,
      euclideanCliffordGenerator_sq, neg_smul, one_smul, hsq]
    abel

/-- `D̄ₓD̄ₓH = 2D̄ₓ∂₀H − ΔH`. -/
private theorem conjCauchyRiemann_conjCauchyRiemann (H : CliffordPolynomial (m + 1)) :
    conjCauchyRiemann m (conjCauchyRiemann m H) =
      (2 : ℝ) • conjCauchyRiemann m (polyPartial 0 H) - polynomialLaplacian H := by
  have hDb : ∀ Q, conjCauchyRiemann m Q =
      polyPartial 0 Q - (-e₀) • diracOn (spatialIndices m) Q :=
    fun Q => by rw [conjCauchyRiemann, LinearMap.sub_apply, mul_apply_eq_comp, polyCoeffMap_mulLeft]
  have hc : ∀ Q : CliffordPolynomial (m + 1), (-e₀) • Q = -(e₀ • Q) := fun Q => neg_smul e₀ Q
  have hsq := diracOn_spatial_diracOn_spatial H
  simp only [hDb, hc, map_sub, map_neg, polyPartial_cliffordSmul, polyPartial_diracOn,
    diracOn_spatial_genZero_smul, smul_sub, smul_neg, neg_neg, smul_smul,
    euclideanCliffordGenerator_sq, neg_smul, one_smul, hsq, two_smul]
  abel

/-! ### Filters and grades of `Cl_{0,m}`-valued polynomials -/

private theorem polyCoeffMap_cliffordCoordFilter_mem_of_mem {p q : Finset (Fin (m + 1)) → Prop}
    [DecidablePred p] [DecidablePred q] {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ coordFilterPolynomials q) :
    polyCoeffMap (cliffordCoordFilter p) P ∈ coordFilterPolynomials q :=
  polyCoeffMap_mem_coordFilterPolynomials (cliffordCoordFilter_comp_of_monomial _ fun B hB => by
    rw [cliffordCoordFilter_monomial]
    split_ifs
    · simp [cliffordCoordFilter_monomial, hB]
    · simp) hP

theorem mem_coordFilter_and {p q : Finset (Fin (m + 1)) → Prop} [DecidablePred p]
    [DecidablePred q] {P : CliffordPolynomial (m + 1)} :
    P ∈ coordFilterPolynomials (fun A => p A ∧ q A) ↔
      P ∈ coordFilterPolynomials p ∧ P ∈ coordFilterPolynomials q := by
  refine ⟨fun h => ⟨coordFilterPolynomials_mono (fun _ h => h.1) h,
    coordFilterPolynomials_mono (fun _ h => h.2) h⟩, fun ⟨hp, hq⟩ => ?_⟩
  have hL : cliffordCoordFilter (fun A : Finset (Fin (m + 1)) => p A ∧ q A) =
      cliffordCoordFilter p * cliffordCoordFilter q := by
    apply (euclideanCliffordBasis (m + 1)).ext
    intro B
    simp only [mul_apply_eq_comp, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial]
    by_cases h1 : p B <;> by_cases h2 : q B <;> simp [h1, h2, cliffordCoordFilter_monomial]
  rw [mem_coordFilterPolynomials, hL, ← polyCoeffMap_mul, mul_apply_eq_comp]
  rw [show polyCoeffMap (cliffordCoordFilter q) P = P from hq]
  exact hp

/-- A `Cl_{0,m}`-valued polynomial has no grades above `m`. -/
private theorem polyGradeProj_eq_zero_of_spatial {t : ℕ} (ht : m < t)
    {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) : polyGradeProj (m + 1) t P = 0 := by
  refine polyGradeProj_eq_zero_of_mem_coordFilter_card (G := fun s => s ≤ m)
    (coordFilterPolynomials_mono (fun A hA => ?_) hP) (by omega)
  have : A ⊆ univ.erase 0 := fun x hx => mem_erase.2 ⟨fun h => hA (h ▸ hx), mem_univ x⟩
  have := card_le_card this
  simp at this
  omega

/-- `∂ₓ^+` vanishes on `Cl_{0,m}`-valued polynomials of grade `≥ m`. -/
private theorem diracOuterOn_spatial_eq_zero_of_le {s : ℕ} (hs : m ≤ s)
    {P : CliffordPolynomial (m + 1)}
    (hP : P ∈ spatialCoeffPolynomials m) (hPs : P ∈ gradePolynomials (m + 1) s) :
    diracOuterOn (spatialIndices m) P = 0 := by
  rw [← polyGradeProj_of_mem (diracOuterOn_mem_gradePolynomials _ hPs)]
  exact polyGradeProj_eq_zero_of_spatial (by omega) (diracOuterOn_mem_spatial hP)

/-- `e₀V` is `Cl^{(c,p,q)}`-valued for a `Cl^{(c−1,p,q)}_{0,m}`-valued `V`. -/
private theorem genZero_smul_mem_gmt {c : ℤ} {p q : ℕ} {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) (hVg : V ∈ gmtPolynomials (m + 1) (c - 1) p q) :
    e₀ • V ∈ gmtPolynomials (m + 1) c p q := by
  rw [gmtPolynomials, mem_coordFilter_card_iff]
  intro s hs
  rcases s with _ | s
  · exact polyGradeProj_zero_genZero_smul hV
  · rw [polyGradeProj_succ_genZero_smul s hV, polyGradeProj_eq_zero_of_mem_coordFilter_card hVg
      (fun ⟨j, hj, he⟩ => hs ⟨j, hj, by push_cast at he ⊢; omega⟩), smul_zero]

/-- `e₀F` is `Cl^{(c−1,p,q)}`-valued for a `Cl^{(c,p,q)}`-valued `F` in the filter `0 ∈ A`. -/
private theorem genZero_smul_mem_gmt_of_mem {c : ℤ} {p q : ℕ} {F : CliffordPolynomial (m + 1)}
    (hF : F ∈ coordFilterPolynomials fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A)
    (hFg : F ∈ gmtPolynomials (m + 1) c p q) : e₀ • F ∈ gmtPolynomials (m + 1) (c - 1) p q := by
  rw [gmtPolynomials, mem_coordFilter_card_iff]
  intro s hs
  rw [polyGradeProj_genZero_smul_of_mem s hF, polyGradeProj_eq_zero_of_mem_coordFilter_card hFg
    (fun ⟨j, hj, he⟩ => hs ⟨j, hj, by push_cast at he ⊢; omega⟩), smul_zero]

/-! ### The spaces `H(m + 1; k; Cl^{(c,p,q)}_{0,m})` and `H₊` -/

/-- **`H(m + 1; k; Cl^{(c,p,q)}_{0,m})`**: the `Cl^{(c,p,q)}_{0,m}`-valued solid harmonics of
degree `k` on `ℝ^{m+1}` [Del10, §4.1, p. 157]. -/
def harmonicGMTSubmodule (m : ℕ) (c : ℤ) (p q k : ℕ) : Submodule ℝ (CliffordPolynomial (m + 1)) :=
  homogeneousHarmonicSubmodule (m + 1) k ⊓ spatialCoeffPolynomials m ⊓ gmtPolynomials (m + 1) c p q

/-- **`H₊(m + 1; k; Cl^{(r,p,q)}_{0,m})`**: those with `∂ₓ^+ U^{r+2q} = 0` [Del10, §4.1, p. 159]. -/
def harmonicPlusGMTSubmodule (m r p q k : ℕ) : Submodule ℝ (CliffordPolynomial (m + 1)) :=
  harmonicGMTSubmodule m r p q k ⊓
    LinearMap.ker (diracOuterOn (spatialIndices m) * polyGradeProj (m + 1) (r + 2 * q))

theorem mem_harmonicGMTSubmodule {c : ℤ} {p q k : ℕ} {U : CliffordPolynomial (m + 1)} :
    U ∈ harmonicGMTSubmodule m c p q k ↔ U ∈ homogeneousHarmonicSubmodule (m + 1) k ∧
      U ∈ spatialCoeffPolynomials m ∧ U ∈ gmtPolynomials (m + 1) c p q := by
  simp [harmonicGMTSubmodule, and_assoc]

private theorem mem_harmonicPlusGMTSubmodule {r p q k : ℕ} {U : CliffordPolynomial (m + 1)} :
    U ∈ harmonicPlusGMTSubmodule m r p q k ↔ U ∈ harmonicGMTSubmodule m r p q k ∧
      diracOuterOn (spatialIndices m) (polyGradeProj (m + 1) (r + 2 * q) U) = 0 := by
  simp [harmonicPlusGMTSubmodule, mul_apply_eq_comp]

/-- **The necessary condition** [Del10, §4.1, p. 157]: if `U + ē₀V` is monogenic with `U`
`Cl^{(r,p,q)}_{0,m}`- and `V` `Cl^{(r−1,p,q)}_{0,m}`-valued, then `∂ₓ^+U^{r+2q} = 0`. -/
theorem diracOuterOn_top_eq_zero_of_monogenic {r p q : ℕ} {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hUg : U ∈ gmtPolynomials (m + 1) r p q)
    (hV : V ∈ spatialCoeffPolynomials m) (hVg : V ∈ gmtPolynomials (m + 1) ((r : ℤ) - 1) p q)
    (hW : polynomialDirac (U + (-e₀) • V) = 0) :
    diracOuterOn (spatialIndices m) (polyGradeProj (m + 1) (r + 2 * q) U) = 0 := by
  have h := ((polynomialDirac_add_conjE0_smul_eq_zero_iff hU hV).1 hW).2
  have h' := congrArg (polyGradeProj (m + 1) (r + 2 * q + 1)) h
  rw [map_add, polyGradeProj_succ_diracOn, polyGradeProj_polyPartial,
    polyGradeProj_eq_zero_of_mem_coordFilter_card hUg (s := r + 2 * q + 2)
      (fun ⟨j, hj, he⟩ => by simp at hj; omega),
    polyGradeProj_eq_zero_of_mem_coordFilter_card hVg (s := r + 2 * q + 1)
      (fun ⟨j, hj, he⟩ => by simp at hj; push_cast at he; omega),
    map_zero, map_zero, add_zero, add_zero, map_zero] at h'
  exact h'

/-- **[Del10, §4.1, the potential (4.9) and Remark (1)]**: for `m ≥ 1`, `p < q`, `k ≥ 1` and
`U ∈ H₊(m + 1; k; Cl^{(r,p,q)}_{0,m})` there is `H* ∈ H₊(m + 1; k + 1; Cl^{(r,p,q)}_{0,m})` with
`∂₀H* = U`: the harmonic lift `H̃` corrected by a harmonic `h` in `x` only with
`∂ₓ^+h = ∂ₓ^+H̃^{r+2q}`. -/
theorem exists_harmonicPotential (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hk : 1 ≤ k)
    {U : CliffordPolynomial (m + 1)} (hU : U ∈ harmonicPlusGMTSubmodule m r p q k) :
    ∃ H ∈ harmonicPlusGMTSubmodule m r p q (k + 1), polyPartial 0 H = U := by
  obtain ⟨⟨hUh, hUs, hUg⟩, hU0⟩ := mem_harmonicPlusGMTSubmodule.1 hU |>.imp_left
    mem_harmonicGMTSubmodule.1
  obtain ⟨Ht, hHth, hHtf, hHtU⟩ := exists_harmonic_polyPartial_zero_eq hm hUh
    (p := fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A ∧ IsGMTGrade r p q A.card)
    (mem_coordFilter_and.2 ⟨hUs, hUg⟩)
  obtain ⟨hHts, hHtg⟩ := mem_coordFilter_and.1 hHtf
  rw [mem_homogeneousHarmonicSubmodule] at hHth
  have hGs : diracOuterOn (spatialIndices m) (polyGradeProj (m + 1) (r + 2 * q) Ht) ∈
      spatialCoeffPolynomials m :=
    diracOuterOn_mem_spatial (polyGradeProj_mem_spatial _ hHts)
  have hG0 : polyPartial 0 (diracOuterOn (spatialIndices m) (polyGradeProj (m + 1) (r + 2 * q) Ht))
      = 0 := by
    rw [polyPartial_diracOuterOn, ← polyGradeProj_polyPartial, hHtU, hU0]
  obtain ⟨g, hgG⟩ := exists_polyEmbed_eq hGs hG0
  have hgs : g ∈ gradePolynomials m (r + 2 * q + 1) :=
    mem_coordFilter_card_of_polyEmbed (G := fun t => t = r + 2 * q + 1) (by
      rw [hgG]; exact diracOuterOn_mem_gradePolynomials _ (polyGradeProj_mem _ Ht))
  have hgk : g ∈ homogeneousCliffordSubmodule m k := by
    refine mem_homogeneous_of_polyEmbed ?_
    rw [hgG]
    have := diracOuterOn_mem_homogeneous (spatialIndices m)
      (polyGradeProj_mem_homogeneous (r + 2 * q) hHth.1)
    rwa [Nat.add_sub_cancel] at this
  have hgΔ : polynomialLaplacian g = 0 := by
    apply polyEmbed_injective strictMono_succEmb
    rw [← polynomialLaplacian_polyEmbed, hgG, polynomialLaplacian_diracOuterOn,
      ← polyGradeProj_polynomialLaplacian, show polynomialLaplacian Ht = 0 from hHth.2, map_zero,
      map_zero, map_zero]
  have hgo : diracOuterOn univ g = 0 := by
    apply polyEmbed_injective strictMono_succEmb
    rw [← diracOuterOn_polyEmbed, hgG, diracOuterOn_diracOuterOn, map_zero]
  obtain ⟨y, hys, hyk, hyΔ, hyg⟩ := exists_harmonic_diracOuter_eq (show 0 < m by omega)
    (by omega) hk hgs hgk hgΔ hgo
  rw [show r + 2 * q + 1 - 1 = r + 2 * q by omega] at hys
  have hy' : ι₀ y ∈ gmtPolynomials (m + 1) r p q :=
    gradePolynomials_le_coordFilter_card ⟨q, by simp; omega, by push_cast; ring⟩
      (polyEmbed_mem_coordFilter_card (G := fun t => t = r + 2 * q) hys)
  refine ⟨Ht - ι₀ y, mem_harmonicPlusGMTSubmodule.2 ⟨mem_harmonicGMTSubmodule.2
    ⟨?_, sub_mem hHts (polyEmbed_mem_spatial y), sub_mem hHtg hy'⟩, ?_⟩, ?_⟩
  · rw [mem_homogeneousHarmonicSubmodule]
    refine ⟨sub_mem hHth.1 (polyEmbed_mem_homogeneous hyk), ?_⟩
    rw [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_sub,
      polynomialLaplacianLinearMap_apply, polynomialLaplacianLinearMap_apply,
      polynomialLaplacian_polyEmbed, hyΔ, map_zero, hHth.2, sub_zero]
  · rw [map_sub, map_sub, polyGradeProj_polyEmbed, polyGradeProj_of_mem hys,
      diracOuterOn_polyEmbed, hyg, hgG, sub_self]
  · rw [map_sub, polyPartial_zero_polyEmbed, sub_zero, hHtU]

/-- **`D̄ₓ` maps `H₊(m + 1; k + 1; Cl^{(r,p,q)}_{0,m})` into `MT⁺(m + 1; k; Cl^{(r,p,q)}_{0,m+1})`**
[Del10, §4.1, p. 158]: `D̄ₓH = ∂₀H + ē₀Ṽ` with `Ṽ = −∂ₓH ∈ H(m + 1; k; Cl^{(r−1,p,q)}_{0,m})`. -/
theorem conjCauchyRiemann_mem_gmtMonogenic {r p q k : ℕ} {H : CliffordPolynomial (m + 1)}
    (hH : H ∈ harmonicPlusGMTSubmodule m r p q (k + 1)) :
    -diracOn (spatialIndices m) H ∈ harmonicGMTSubmodule m ((r : ℤ) - 1) p q k ∧
      conjCauchyRiemann m H ∈ gmtMonogenicSubmodule (m + 1) r p q k := by
  obtain ⟨⟨hHh, hHs, hHg⟩, hH0⟩ := mem_harmonicPlusGMTSubmodule.1 hH |>.imp_left
    mem_harmonicGMTSubmodule.1
  rw [mem_homogeneousHarmonicSubmodule] at hHh
  set V := -diracOn (spatialIndices m) H
  have hVs : V ∈ spatialCoeffPolynomials m := neg_mem (diracOn_mem_spatial hHs)
  have hVk : V ∈ homogeneousCliffordSubmodule (m + 1) k := by
    refine neg_mem ?_
    rw [← diracOuterOn_add_diracInnerOn, LinearMap.add_apply]
    have h1 := diracOuterOn_mem_homogeneous (spatialIndices m) hHh.1
    have h2 := diracInnerOn_mem_homogeneous (spatialIndices m) hHh.1
    rw [Nat.add_sub_cancel] at h1 h2
    exact add_mem h1 h2
  have hVΔ : polynomialLaplacian V = 0 := by
    rw [← polynomialLaplacianLinearMap_apply, map_neg, polynomialLaplacianLinearMap_apply,
      ← diracOuterOn_add_diracInnerOn, LinearMap.add_apply, ← polynomialLaplacianLinearMap_apply,
      map_add, polynomialLaplacianLinearMap_apply, polynomialLaplacianLinearMap_apply,
      polynomialLaplacian_diracOuterOn, polynomialLaplacian_diracInnerOn, hHh.2, map_zero,
      map_zero, add_zero, neg_zero]
  have hz : ∀ s, ¬IsGMTGrade r p q s → polyGradeProj (m + 1) s H = 0 := fun s hs =>
    polyGradeProj_eq_zero_of_mem_coordFilter_card hHg hs
  have hVg : V ∈ gmtPolynomials (m + 1) ((r : ℤ) - 1) p q := by
    refine neg_mem ?_
    rw [gmtPolynomials, mem_coordFilter_card_iff]
    intro s hs
    rcases s with _ | t
    · rw [polyGradeProj_zero_diracOn,
        hz 1 (fun ⟨j, hj, he⟩ => hs ⟨j, hj, by push_cast at he ⊢; omega⟩), map_zero]
    · rw [polyGradeProj_succ_diracOn,
        hz (t + 2) (fun ⟨j, hj, he⟩ => hs ⟨j, hj, by push_cast at he ⊢; omega⟩), map_zero, add_zero]
      by_cases ht : IsGMTGrade r p q t
      · obtain ⟨j, hj, he⟩ := ht
        simp at hj
        have hjq : j = q := by
          by_contra hne
          exact hs ⟨j + 1, by simp; omega, by push_cast at he ⊢; omega⟩
        subst hjq
        rw [show t = r + 2 * j by omega]
        exact hH0
      · rw [hz t ht, map_zero]
  refine ⟨mem_harmonicGMTSubmodule.2 ⟨(mem_homogeneousHarmonicSubmodule _).2 ⟨hVk, hVΔ⟩, hVs,
    hVg⟩, ?_⟩
  have hU : polyPartial 0 H ∈ spatialCoeffPolynomials m := polyPartial_mem_coordFilterPolynomials 0 hHs
  have hW := conjCauchyRiemann_apply H
  refine ⟨(mem_homogeneousMonogenicSubmodule _).2 ⟨?_, ?_⟩, ?_⟩
  · rw [hW]
    refine add_mem ?_ (Submodule.smul_mem _ _ hVk)
    have := polynomialPartialDerivative_mem_homogeneous 0 hHh.1
    rwa [Nat.add_sub_cancel] at this
  · rw [PolynomialMonogenic, hW, polynomialDirac_add_conjE0_smul_eq_zero_iff hU hVs]
    constructor
    · rw [map_neg, diracOn_spatial_diracOn_spatial, show polynomialLaplacian H = 0 from hHh.2]
      simp
    · rw [map_neg, polyPartial_diracOn, add_neg_cancel]
  · rw [hW]
    refine add_mem (polyPartial_mem_coordFilterPolynomials 0 hHg) ?_
    rw [show (-e₀) • V = -(e₀ • V) from neg_smul e₀ V]
    exact neg_mem (genZero_smul_mem_gmt hVs hVg)

/-- **[Del10, Theorem 4.1]**: for `m ≥ 1`, `p < q`, `k ≥ 1`, `U ∈ H(m + 1; k; Cl^{(r,p,q)}_{0,m})`
has a conjugate harmonic `Ṽ ∈ H(m + 1; k; Cl^{(r−1,p,q)}_{0,m})`, `U + ē₀Ṽ ∈ MT⁺(m + 1; k;
Cl^{(r,p,q)}_{0,m+1})`, iff `U ∈ H₊(m + 1; k; Cl^{(r,p,q)}_{0,m})`. -/
theorem exists_conjugate_iff (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hk : 1 ≤ k)
    {U : CliffordPolynomial (m + 1)} (hU : U ∈ harmonicGMTSubmodule m r p q k) :
    (∃ V ∈ harmonicGMTSubmodule m ((r : ℤ) - 1) p q k,
      U + (-e₀) • V ∈ gmtMonogenicSubmodule (m + 1) r p q k) ↔
      U ∈ harmonicPlusGMTSubmodule m r p q k := by
  constructor
  · rintro ⟨V, hV, hW⟩
    obtain ⟨-, hUs, hUg⟩ := mem_harmonicGMTSubmodule.1 hU
    obtain ⟨-, hVs, hVg⟩ := mem_harmonicGMTSubmodule.1 hV
    exact mem_harmonicPlusGMTSubmodule.2 ⟨hU, diracOuterOn_top_eq_zero_of_monogenic hUs hUg hVs hVg
      ((mem_homogeneousMonogenicSubmodule _).1 hW.1).2⟩
  · intro hU'
    obtain ⟨H, hH, hHU⟩ := exists_harmonicPotential hm hpq hk hU'
    obtain ⟨hV, hW⟩ := conjCauchyRiemann_mem_gmtMonogenic hH
    refine ⟨_, hV, ?_⟩
    rwa [conjCauchyRiemann_apply, hHU] at hW

/-- **[Del10, Remark (2) of §4.1, Proposition 4.2 (i)]**: for `r + 2q ≥ m` the condition is void,
`H₊(m + 1; k; Cl^{(r,p,q)}_{0,m}) = H(m + 1; k; Cl^{(r,p,q)}_{0,m})`. -/
theorem harmonicPlusGMTSubmodule_eq_of_le {r p q k : ℕ} (h : m ≤ r + 2 * q) :
    harmonicPlusGMTSubmodule m r p q k = harmonicGMTSubmodule m r p q k := by
  refine le_antisymm inf_le_left fun U hU => mem_harmonicPlusGMTSubmodule.2 ⟨hU, ?_⟩
  exact diracOuterOn_spatial_eq_zero_of_le h
    (polyGradeProj_mem_spatial _ (mem_harmonicGMTSubmodule.1 hU).2.1) (polyGradeProj_mem _ U)

/-! ### Theorem 4.4: harmonic potentials -/

theorem filter_notMem_conjE0_smul {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) :
    polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A)
      ((-e₀) • V) = 0 := by
  rw [show (-e₀) • V = -(e₀ • V) from neg_smul e₀ V, map_neg, neg_eq_zero]
  exact polyCoeffMap_eq_zero_of_disjoint (fun A hA hA' => hA' hA) (genZero_smul_mem_filter_mem hV)

private theorem filter_mem_conjE0_smul {V : CliffordPolynomial (m + 1)}
    (hV : V ∈ spatialCoeffPolynomials m) :
    polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A)
      ((-e₀) • V) = (-e₀) • V := by
  rw [show (-e₀) • V = -(e₀ • V) from neg_smul e₀ V, map_neg]
  exact congrArg _ (genZero_smul_mem_filter_mem hV)

private theorem filter_mem_of_spatial {U : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) :
    polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) U =
      0 :=
  polyCoeffMap_eq_zero_of_disjoint (fun _ hA hA' => hA hA') hU

/-- **[Del10, (2.3)–(2.4)] with grades**: for `Cl_{0,m}`-valued `U`, `V`, `U + ē₀V` is
`Cl^{(c,p,q)}_{0,m+1}`-valued iff `U` is `Cl^{(c,p,q)}_{0,m}`- and `V` is
`Cl^{(c−1,p,q)}_{0,m}`-valued. -/
theorem add_conjE0_smul_mem_gmt_iff {c : ℤ} {p q : ℕ} {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m) :
    U + (-e₀) • V ∈ gmtPolynomials (m + 1) c p q ↔
      U ∈ gmtPolynomials (m + 1) c p q ∧ V ∈ gmtPolynomials (m + 1) (c - 1) p q := by
  constructor
  · intro h
    have h1 := polyCoeffMap_cliffordCoordFilter_mem_of_mem
      (p := fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∉ A) h
    rw [map_add, filter_notMem_conjE0_smul hV, add_zero, show polyCoeffMap _ U = U from hU] at h1
    have h2 := genZero_smul_mem_gmt_of_mem (polyCoeffMap_cliffordCoordFilter_mem
      (fun A : Finset (Fin (m + 1)) => (0 : Fin (m + 1)) ∈ A) (U + (-e₀) • V))
      (polyCoeffMap_cliffordCoordFilter_mem_of_mem h)
    rw [map_add, filter_mem_of_spatial hU, zero_add, filter_mem_conjE0_smul hV, smul_smul,
      genZero_mul_conjE0, one_smul] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [show (-e₀) • V = -(e₀ • V) from neg_smul e₀ V]
    exact add_mem h1 (neg_mem (genZero_smul_mem_gmt hV h2))

/-- A harmonic `Cl^{(c,p,q)}_{0,m+1}`-valued `W`, homogeneous of degree `k`, is `U + ē₀V` with
`U ∈ H(m + 1; k; Cl^{(c,p,q)}_{0,m})` and `V ∈ H(m + 1; k; Cl^{(c−1,p,q)}_{0,m})` [Del10, (4.11)].
-/
theorem exists_eq_add_conjE0_smul_of_harmonic {c : ℤ} {p q k : ℕ} {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtPolynomials (m + 1) c p q) (hWh : W ∈ homogeneousHarmonicSubmodule (m + 1) k) :
    ∃ U ∈ harmonicGMTSubmodule m c p q k, ∃ V ∈ harmonicGMTSubmodule m (c - 1) p q k,
      W = U + (-e₀) • V := by
  obtain ⟨U, hU, V, hV, rfl⟩ := exists_eq_add_conjE0_smul W
  obtain ⟨hUg, hVg⟩ := (add_conjE0_smul_mem_gmt_iff hU hV).1 hW
  rw [mem_homogeneousHarmonicSubmodule] at hWh
  have hUW : U = polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∉ A) (U + (-e₀) • V) := by
    rw [map_add, filter_notMem_conjE0_smul hV, add_zero]; exact hU.symm
  have hVW : V = e₀ • polyCoeffMap (cliffordCoordFilter fun A : Finset (Fin (m + 1)) =>
      (0 : Fin (m + 1)) ∈ A) (U + (-e₀) • V) := by
    rw [map_add, filter_mem_of_spatial hU, zero_add, filter_mem_conjE0_smul hV, smul_smul,
      genZero_mul_conjE0, one_smul]
  refine ⟨U, mem_harmonicGMTSubmodule.2 ⟨(mem_homogeneousHarmonicSubmodule _).2 ⟨?_, ?_⟩, hU, hUg⟩,
    V, mem_harmonicGMTSubmodule.2 ⟨(mem_homogeneousHarmonicSubmodule _).2 ⟨?_, ?_⟩, hV, hVg⟩, rfl⟩
  · rw [hUW]; exact polyCoeffMap_mem_homogeneous _ hWh.1
  · rw [hUW, PolynomialHarmonic, ← polyCoeffMap_polynomialLaplacian,
      show polynomialLaplacian _ = 0 from hWh.2, map_zero]
  · rw [hVW]; exact Submodule.smul_mem _ _ (polyCoeffMap_mem_homogeneous _ hWh.1)
  · rw [hVW, PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_smul,
      polynomialLaplacianLinearMap_apply, ← polyCoeffMap_polynomialLaplacian,
      show polynomialLaplacian _ = 0 from hWh.2, map_zero, smul_zero]

/-- **[Del10, Theorem 4.4]**: for `m ≥ 1`, `p < q`, `r + 2q ≤ m + 1`, `k ≥ 1` and
`W ∈ P(m + 1; k) ⊗ Cl^{(r,p,q)}_{0,m+1}`, `W ∈ MT⁺(m + 1; k; Cl^{(r,p,q)}_{0,m+1})` iff `W = D̄ₓL`
for some `L ∈ H₊(m + 1; k + 1; Cl^{(r,p,q)}_{0,m})`: `D̄ₓ` maps `H₊` onto `MT⁺`. -/
theorem mem_gmtMonogenic_iff_exists_conjCauchyRiemann (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q)
    (hrq : r + 2 * q ≤ m + 1) (hk : 1 ≤ k) {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtPolynomials (m + 1) r p q) (hWk : W ∈ homogeneousCliffordSubmodule (m + 1) k) :
    W ∈ gmtMonogenicSubmodule (m + 1) r p q k ↔
      ∃ L ∈ harmonicPlusGMTSubmodule m r p q (k + 1), W = conjCauchyRiemann m L := by
  refine ⟨fun hWm => ?_, fun ⟨L, hL, hWL⟩ => hWL ▸ (conjCauchyRiemann_mem_gmtMonogenic hL).2⟩
  have hWD : polynomialDirac W = 0 := ((mem_homogeneousMonogenicSubmodule W).1 hWm.1).2
  have hWh : W ∈ homogeneousHarmonicSubmodule (m + 1) k := (mem_homogeneousHarmonicSubmodule _).2
    ⟨hWk, by rw [PolynomialHarmonic, ← neg_eq_zero, ← polynomialDirac_sq, hWD,
      polynomialDirac_zero]⟩
  obtain ⟨U, hU, V, hV, rfl⟩ := exists_eq_add_conjE0_smul_of_harmonic hW hWh
  obtain ⟨-, hUs, hUg⟩ := mem_harmonicGMTSubmodule.1 hU
  obtain ⟨hVh, hVs, hVg⟩ := mem_harmonicGMTSubmodule.1 hV
  have hU' : U ∈ harmonicPlusGMTSubmodule m r p q k :=
    mem_harmonicPlusGMTSubmodule.2 ⟨hU, diracOuterOn_top_eq_zero_of_monogenic hUs hUg hVs hVg hWD⟩
  obtain ⟨H, hH, hHU⟩ := exists_harmonicPotential hm hpq hk hU'
  obtain ⟨hVt, hWt⟩ := conjCauchyRiemann_mem_gmtMonogenic hH
  obtain ⟨hVth, hVts, hVtg⟩ := mem_harmonicGMTSubmodule.1 hVt
  set Vt := -diracOn (spatialIndices m) H
  -- `D = Ṽ − V` is independent of `x₀` and monogenic in `x`
  have hWtD : polynomialDirac (U + (-e₀) • Vt) = 0 := by
    rw [← hHU, ← conjCauchyRiemann_apply]
    exact ((mem_homogeneousMonogenicSubmodule _).1 hWt.1).2
  have hDiff : polynomialDirac (0 + (-e₀) • (Vt - V)) = 0 := by
    rw [smul_sub, ← add_sub_add_left_eq_sub _ _ U, zero_add]
    rw [← polynomialDiracLinearMap_apply, map_sub, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, hWtD, hWD, sub_zero]
  have hDs : Vt - V ∈ spatialCoeffPolynomials m := sub_mem hVts hVs
  obtain ⟨hD1, hD2⟩ := (polynomialDirac_add_conjE0_smul_eq_zero_iff (zero_mem _) hDs).1 hDiff
  rw [map_zero, zero_add] at hD1
  rw [map_zero, zero_add] at hD2
  obtain ⟨d, hd⟩ := exists_polyEmbed_eq hDs hD2
  have hdg : d ∈ gmtPolynomials m ((r : ℤ) - 1) p q :=
    mem_coordFilter_card_of_polyEmbed (by rw [hd]; exact sub_mem hVtg hVg)
  have hdk : d ∈ homogeneousCliffordSubmodule m k :=
    mem_homogeneous_of_polyEmbed (by
      rw [hd]
      exact sub_mem ((mem_homogeneousHarmonicSubmodule _).1 hVth).1
        ((mem_homogeneousHarmonicSubmodule _).1 hVh).1)
  have hdD : polynomialDirac d = 0 :=
    polyEmbed_injective strictMono_succEmb (by rw [← diracOn_polyEmbed, hd, hD1, map_zero])
  obtain ⟨h, hhg, hhh, hhd⟩ := exists_harmonic_polynomialDirac_eq_of_mem_gmt (show 0 < m by omega)
    hpq (by omega) (by omega)
    (show d ∈ gmtMonogenicSubmodule m ((r : ℤ) - 1) p q k from
      ⟨(mem_homogeneousMonogenicSubmodule d).2 ⟨hdk, hdD⟩, hdg⟩)
  rw [sub_add_cancel] at hhg
  rw [mem_homogeneousHarmonicSubmodule] at hhh
  -- `L = H* + H**`
  have hh' : ι₀ h ∈ gmtPolynomials (m + 1) r p q :=
    gmtPolynomials_mono (fun s ⟨j, hj, he⟩ => ⟨j, by simp at hj ⊢; omega, he⟩)
      (polyEmbed_mem_coordFilter_card hhg)
  obtain ⟨⟨hHh, hHs, hHg⟩, hH0⟩ := mem_harmonicPlusGMTSubmodule.1 hH |>.imp_left
    mem_harmonicGMTSubmodule.1
  rw [mem_homogeneousHarmonicSubmodule] at hHh
  refine ⟨H + ι₀ h, mem_harmonicPlusGMTSubmodule.2 ⟨mem_harmonicGMTSubmodule.2
    ⟨(mem_homogeneousHarmonicSubmodule _).2 ⟨add_mem hHh.1 (polyEmbed_mem_homogeneous hhh.1), ?_⟩,
      add_mem hHs (polyEmbed_mem_spatial h), add_mem hHg hh'⟩, ?_⟩, ?_⟩
  · rw [PolynomialHarmonic, ← polynomialLaplacianLinearMap_apply, map_add,
      polynomialLaplacianLinearMap_apply, polynomialLaplacianLinearMap_apply,
      polynomialLaplacian_polyEmbed, show polynomialLaplacian h = 0 from hhh.2, map_zero,
      show polynomialLaplacian H = 0 from hHh.2, add_zero]
  · rw [map_add, map_add, hH0, zero_add, polyGradeProj_polyEmbed,
      polyGradeProj_eq_zero_of_mem_coordFilter_card hhg (fun ⟨j, hj, he⟩ => by
        simp at hj; omega), map_zero, map_zero]
  · rw [map_add, conjCauchyRiemann_apply H, conjCauchyRiemann_apply (ι₀ h), hHU,
      polyPartial_zero_polyEmbed, diracOn_polyEmbed, hhd, hd, zero_add]
    simp only [show ∀ X : CliffordPolynomial (m + 1), (-e₀) • X = -(e₀ • X) from
      fun X => neg_smul e₀ X, Vt, smul_neg, smul_sub, neg_sub, neg_neg]
    abel

/-- **[Del10, Proposition 4.5 (i)]**: for `m ≥ 1`, `p < q`, `m ≤ r + 2q ≤ m + 1` and `k ≥ 1`,
`D̄ₓ : H(m + 1; k + 1; Cl^{(r,p,q)}_{0,m}) → MT⁺(m + 1; k; Cl^{(r,p,q)}_{0,m+1})` is onto. -/
theorem conjCauchyRiemann_surjective_of_le (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q)
    (hrq : r + 2 * q ≤ m + 1) (hrq' : m ≤ r + 2 * q) (hk : 1 ≤ k) {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gmtMonogenicSubmodule (m + 1) r p q k) :
    ∃ L ∈ harmonicGMTSubmodule m r p q (k + 1), conjCauchyRiemann m L = W := by
  obtain ⟨L, hL, rfl⟩ := (mem_gmtMonogenic_iff_exists_conjCauchyRiemann hm hpq hrq hk hW.2
    ((mem_homogeneousMonogenicSubmodule W).1 hW.1).1).1 hW
  exact ⟨L, harmonicPlusGMTSubmodule_eq_of_le hrq' ▸ hL, rfl⟩

/-! ### Theorem 4.6: primitives -/

/-- **[Del10, Theorem 4.6]**: for `m ≥ 1`, `p < q`, `r + 2q ≤ m + 1`, `k ≥ 1`, every
`W ∈ MT⁺(m + 1; k; Cl^{(r,p,q)}_{0,m+1})` is `D̄ₓW'` for some
`W' ∈ MT⁺(m + 1; k + 1; Cl^{(r,p,q)}_{0,m+1})`: `W' = ½D̄ₓL*`, `L*` the potential of `L`,
`W = D̄ₓL`. -/
theorem exists_primitive (hm : 1 ≤ m) {r p q k : ℕ} (hpq : p < q) (hrq : r + 2 * q ≤ m + 1)
    (hk : 1 ≤ k) {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtMonogenicSubmodule (m + 1) r p q k) :
    ∃ W' ∈ gmtMonogenicSubmodule (m + 1) r p q (k + 1), W = conjCauchyRiemann m W' := by
  obtain ⟨L, hL, rfl⟩ := (mem_gmtMonogenic_iff_exists_conjCauchyRiemann hm hpq hrq hk hW.2
    ((mem_homogeneousMonogenicSubmodule W).1 hW.1).1).1 hW
  obtain ⟨Ls, hLs, hLsL⟩ := exists_harmonicPotential hm hpq (by omega) hL
  refine ⟨(2⁻¹ : ℝ) • conjCauchyRiemann m Ls,
    Submodule.smul_mem _ _ (conjCauchyRiemann_mem_gmtMonogenic hLs).2, ?_⟩
  have hΔ : polynomialLaplacian Ls = 0 := ((mem_homogeneousHarmonicSubmodule _).1
    (mem_harmonicGMTSubmodule.1 (mem_harmonicPlusGMTSubmodule.1 hLs).1).1).2
  rw [map_smul, conjCauchyRiemann_conjCauchyRiemann, hΔ, sub_zero, hLsL, smul_smul]
  norm_num

/-! ### The kernel of `D̄ₓ` -/

/-- A monogenic `Cl^{(c,p,q)}_{0,m}`-valued polynomial on `ℝ^m` is a harmonic polynomial on
`ℝ^{m+1}` killed by `D̄ₓ`. -/
private theorem polyEmbed_mem_ker_conjCauchyRiemann {c : ℤ} {p q k : ℕ} {l : CliffordPolynomial m}
    (hl : l ∈ gmtMonogenicSubmodule m c p q k) :
    ι₀ l ∈ harmonicGMTSubmodule m c p q k ⊓ LinearMap.ker (conjCauchyRiemann m) := by
  obtain ⟨hlm, hlg⟩ := hl
  obtain ⟨hlk, hlD⟩ := (mem_homogeneousMonogenicSubmodule l).1 hlm
  refine ⟨mem_harmonicGMTSubmodule.2 ⟨(mem_homogeneousHarmonicSubmodule _).2
    ⟨polyEmbed_mem_homogeneous hlk, ?_⟩, polyEmbed_mem_spatial l,
      polyEmbed_mem_coordFilter_card hlg⟩, ?_⟩
  · have hΔ : polynomialLaplacian l = 0 := by
      rw [← neg_eq_zero, ← polynomialDirac_sq, show polynomialDirac l = 0 from hlD,
        polynomialDirac_zero]
    rw [PolynomialHarmonic, polynomialLaplacian_polyEmbed, hΔ, map_zero]
  · change conjCauchyRiemann m (ι₀ l) = 0
    rw [conjCauchyRiemann_apply, polyPartial_zero_polyEmbed, diracOn_polyEmbed,
      show polynomialDirac l = 0 from hlD, map_zero, neg_zero, smul_zero, add_zero]

/-- **The kernel of `D̄ₓ` on `H(m + 1; k; Cl^{(c,p,q)}_{0,m})`** is the image under `polyEmbed` of
`MT⁺(m; k; Cl^{(c,p,q)}_{0,m})`, the monogenic polynomials in `x` only. -/
theorem harmonicGMT_inf_ker_conjCauchyRiemann {c : ℤ} {p q k : ℕ} :
    harmonicGMTSubmodule m c p q k ⊓ LinearMap.ker (conjCauchyRiemann m) =
      (gmtMonogenicSubmodule m c p q k).map (polyEmbed (Fin.succEmb m)).toLinearMap := by
  refine le_antisymm (fun L ⟨hL, hL0⟩ => ?_) (Submodule.map_le_iff_le_comap.2 fun l hl =>
    polyEmbed_mem_ker_conjCauchyRiemann hl)
  obtain ⟨⟨hLk, hLΔ⟩, hLs, hLg⟩ := mem_harmonicGMTSubmodule.1 hL |>.imp_left
    (mem_homogeneousHarmonicSubmodule _).1
  replace hL0 : conjCauchyRiemann m L = 0 := hL0
  rw [conjCauchyRiemann_apply] at hL0
  obtain ⟨h1, h2⟩ := eq_zero_of_add_conjE0_smul_eq_zero
    (polyPartial_mem_coordFilterPolynomials 0 hLs) (neg_mem (diracOn_mem_spatial hLs)) hL0
  obtain ⟨l, rfl⟩ := exists_polyEmbed_eq hLs h1
  refine ⟨l, ⟨(mem_homogeneousMonogenicSubmodule l).2 ⟨mem_homogeneous_of_polyEmbed hLk, ?_⟩,
    mem_coordFilter_card_of_polyEmbed hLg⟩, rfl⟩
  exact polyEmbed_injective strictMono_succEmb (by
    rw [← diracOn_polyEmbed, map_zero, ← neg_eq_zero, h2])

/-- `dim (H(m + 1; k; Cl^{(c,p,q)}_{0,m}) ∩ ker D̄ₓ) = dim MT⁺(m; k; Cl^{(c,p,q)}_{0,m})`. -/
theorem finrank_harmonicGMT_inf_ker_conjCauchyRiemann {c : ℤ} {p q k : ℕ} :
    Module.finrank ℝ (harmonicGMTSubmodule m c p q k ⊓ LinearMap.ker (conjCauchyRiemann m) :
      Submodule ℝ (CliffordPolynomial (m + 1))) =
      Module.finrank ℝ (gmtMonogenicSubmodule m c p q k) := by
  rw [harmonicGMT_inf_ker_conjCauchyRiemann]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (polyEmbed_injective strictMono_succEmb) _)).symm

/-! ### §2: right multiplication by the pseudoscalars -/

/-- `e_{M°} = e₁ ⋯ e_m`, the pseudoscalar of `Cl_{0,m}` inside `Cl_{0,m+1}`. -/
abbrev spatialPseudoscalar (m : ℕ) : EuclideanCliffordAlgebra (m + 1) :=
  euclideanCliffordMonomial (m + 1) (spatialIndices m)

/-- `#(B ∆ univ) = n − #B`. -/
theorem card_symmDiff_univ {n : ℕ} (B : Finset (Fin n)) :
    (symmDiff B univ).card = n - B.card := by
  have h := card_symmDiff_add_two_mul_card_inter B univ
  rw [inter_univ, card_univ, Fintype.card_fin] at h
  omega

private theorem card_symmDiff_spatialIndices (B : Finset (Fin (m + 1))) :
    (symmDiff B (spatialIndices m)).card + B.card =
      if (0 : Fin (m + 1)) ∈ B then m + 2 else m := by
  have h := card_symmDiff_add_two_mul_card_inter B (spatialIndices m)
  have hc : (spatialIndices m).card = m := by simp [spatialIndices]
  rw [hc] at h
  split_ifs with h0
  · have : B ∩ spatialIndices m = B.erase 0 := by
      ext x; by_cases hx : x = 0 <;> simp [hx, mem_spatialIndices]
    rw [this, card_erase_of_mem h0] at h
    have := card_pos.2 ⟨_, h0⟩
    omega
  · have : B ∩ spatialIndices m = B := by
      ext x; by_cases hx : x = 0
      · subst hx; simp [h0]
      · simp [hx, mem_spatialIndices]
    rw [this] at h
    omega

/-- **[Del10, §2, (i)]**: `Wˢ e_M` is `(m + 1 − s)`-vector valued. -/
theorem polynomialRightMul_pseudoscalar_mem_grade {s : ℕ} {W : CliffordPolynomial (m + 1)}
    (hW : W ∈ gradePolynomials (m + 1) s) :
    polynomialRightMul (pseudoscalar m) W ∈ gradePolynomials (m + 1) (m + 1 - s) :=
  polynomialRightMul_monomial_mem_coordFilter univ (fun B hB => by
    rw [card_symmDiff_univ, show B.card = s from hB]) hW

/-- **[Del10, §2, (ii)]**: `Wˢ e_{M°}` is `Cl^{(m−s)} ⊕ Cl^{(m−s+2)}`-valued, `s ≤ m`. -/
theorem polynomialRightMul_spatialPseudoscalar_mem {s : ℕ} (hs : s ≤ m)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gradePolynomials (m + 1) s) :
    polynomialRightMul (spatialPseudoscalar m) W ∈ coordFilterPolynomials
      fun A : Finset (Fin (m + 1)) => A.card = m - s ∨ A.card = m - s + 2 :=
  polynomialRightMul_monomial_mem_coordFilter _ (fun B hB => by
    have h := card_symmDiff_spatialIndices B
    rw [show B.card = s from hB] at h
    split_ifs at h <;> omega) hW

/-- **[Del10, §2], the types**: for `W ∈ Cl^{(s,p,q)}`, `s + 2q ≤ m + 1`, `W e_M` is
`Cl^{(s*,0,q*)}`-valued with `s* = m + 1 − (s + 2q)`, `q* = q − p`. -/
theorem polynomialRightMul_pseudoscalar_mem_gmt {s p q : ℕ} (hpq : p ≤ q) (hsq : s + 2 * q ≤ m + 1)
    {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) s p q) :
    polynomialRightMul (pseudoscalar m) W ∈
      gmtPolynomials (m + 1) ((m + 1 - (s + 2 * q) : ℕ) : ℤ) 0 (q - p) :=
  polynomialRightMul_monomial_mem_coordFilter univ (fun B ⟨j, hj, he⟩ => ⟨q - j, by
    simp only [mem_Icc] at hj ⊢; omega, by
      rw [card_symmDiff_univ]; simp only [mem_Icc] at hj; omega⟩) hW

/-- **[Del10, §2], the types**: for `W ∈ Cl^{(s,p,q)}`, `s + 2q ≤ m`, `W e_{M°}` is
`Cl^{(s*,0,q*)}`-valued with `s* = m − s − 2q`, `q* = q − p + 1`. -/
theorem polynomialRightMul_spatialPseudoscalar_mem_gmt {s p q : ℕ} (hpq : p ≤ q)
    (hsq : s + 2 * q ≤ m) {W : CliffordPolynomial (m + 1)} (hW : W ∈ gmtPolynomials (m + 1) s p q) :
    polynomialRightMul (spatialPseudoscalar m) W ∈
      gmtPolynomials (m + 1) ((m - s - 2 * q : ℕ) : ℤ) 0 (q - p + 1) :=
  polynomialRightMul_monomial_mem_coordFilter _ (fun B ⟨j, hj, he⟩ => by
    have h := card_symmDiff_spatialIndices B
    simp only [mem_Icc] at hj
    split_ifs at h
    · exact ⟨q - j + 1, by simp only [mem_Icc]; omega, by push_cast; omega⟩
    · exact ⟨q - j, by simp only [mem_Icc]; omega, by omega⟩) hW

/-- Right multiplication by a monomial `e_T` is invertible: `(P e_T) e_T = ±P`. -/
theorem polynomialRightMul_monomial_monomial {n : ℕ} (T : Finset (Fin n))
    (P : CliffordPolynomial n) :
    polynomialRightMul (euclideanCliffordMonomial n T)
        (polynomialRightMul (euclideanCliffordMonomial n T) P) =
      ((-1 : ℝ) ^ (T.card + T.card.choose 2)) • P := by
  induction P using TensorProduct.inductionOn with
  | tmul a q =>
      change polynomialRightMul _ (polynomialRightMul _ (CliffordPolynomial.tmul a q)) = _
      rw [polynomialRightMul_tmul, polynomialRightMul_tmul, mul_assoc,
        euclideanCliffordMonomial_mul_self, mul_smul_comm, mul_one, CliffordPolynomial.tmul,
        ← TensorProduct.smul_tmul']
  | add R S hR hS => rw [map_add, map_add, hR, hS, smul_add]

/-- **[Del10, §2]: the odd part is the even part times a pseudoscalar of odd degree**: for an odd
`#T`, `P ↦ P e_T` maps the `Cl⁻`-valued polynomials onto the `Cl⁺`-valued ones (`e_T = e_M` for
`m + 1` odd, `e_{M°}` for `m + 1` even). -/
theorem polynomialRightMul_odd_monomial {n : ℕ} {T : Finset (Fin n)} (hT : Odd T.card) :
    (∀ P ∈ coordFilterPolynomials fun A : Finset (Fin n) => Odd A.card,
      polynomialRightMul (euclideanCliffordMonomial n T) P ∈
        coordFilterPolynomials fun A : Finset (Fin n) => Even A.card) ∧
    ∀ Q ∈ coordFilterPolynomials fun A : Finset (Fin n) => Even A.card,
      ∃ P ∈ coordFilterPolynomials fun A : Finset (Fin n) => Odd A.card,
        polynomialRightMul (euclideanCliffordMonomial n T) P = Q := by
  have hpar : ∀ B : Finset (Fin n), (symmDiff B T).card % 2 = (B.card + T.card) % 2 := fun B => by
    have h := card_symmDiff_add_two_mul_card_inter B T
    omega
  refine ⟨fun P hP => polynomialRightMul_monomial_mem_coordFilter T (fun B hB => by
    rw [Nat.even_iff, hpar]; rw [Nat.odd_iff] at hB hT; omega) hP, fun Q hQ => ?_⟩
  refine ⟨((-1 : ℝ) ^ (T.card + T.card.choose 2)) •
    polynomialRightMul (euclideanCliffordMonomial n T) Q, Submodule.smul_mem _ _
      (polynomialRightMul_monomial_mem_coordFilter T (fun B hB => by
        rw [Nat.odd_iff, hpar]; rw [Nat.even_iff] at hB; rw [Nat.odd_iff] at hT; omega) hQ), ?_⟩
  rw [map_smul, polynomialRightMul_monomial_monomial, smul_smul, ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- **[Del10, §4, p. 157]**: a conjugate harmonic pair is harmonic: if `U + ē₀V` is monogenic for
`Cl_{0,m}`-valued `U`, `V`, then `ΔU = ΔV = 0`. -/
theorem polynomialLaplacian_eq_zero_of_conjugate {U V : CliffordPolynomial (m + 1)}
    (hU : U ∈ spatialCoeffPolynomials m) (hV : V ∈ spatialCoeffPolynomials m)
    (h : polynomialDirac (U + (-e₀) • V) = 0) :
    polynomialLaplacian U = 0 ∧ polynomialLaplacian V = 0 := by
  refine eq_zero_of_add_conjE0_smul_eq_zero (polynomialLaplacian_mem_coordFilter hU)
    (polynomialLaplacian_mem_coordFilter hV) ?_
  rw [← polynomialLaplacianLinearMap_apply, ← polynomialLaplacianLinearMap_apply,
    ← map_smul, ← map_add, polynomialLaplacianLinearMap_apply, ← neg_eq_zero, ← polynomialDirac_sq,
    h, polynomialDirac_zero]

end CliffordAnalysis
