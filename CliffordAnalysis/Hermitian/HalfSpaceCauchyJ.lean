/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HalfSpaceHilbert
public import CliffordAnalysis.Hermitian.ComplexStructureSpin

/-!
# The twisted Hardy space `H|²` and the Cauchy integral `𝒞|`

[BDKDeSDeSS07, §§3, 7]: on `ℝ^{2n+1}_+ = {(X̲, x₀) | x₀ > 0}` the twisted Dirac operator
`∂| = e₀∂_{x₀} + ∂_{X̲|}`, `∂_{X̲|} = ∑ⱼ (eⱼ∂_{yⱼ} − e_{n+j}∂_{xⱼ})` (`diracJHS`), its Hardy space
`H|²(ℝ^{2n+1}_+)` (`IsHardyJUpperHS`), the closure `H|²(ℝ^{2n})` of the non-tangential boundary
values (`hardyJL2`), and the Cauchy integral
`𝒞|[f](X̲, x₀) = (1/a_{2n+1}) ∫ (x₀ + e₀(X̲| − U̲|))/|x₀e₀ + X̲ − U̲|^{2n+1} f(U̲) dU̲`
(`cauchyJTransformL2`), all carried to the untwisted ones by the spin element `s_J` of the complex
structure, lifted to `ℝ_{0,2n+1}` on the generators `e₁, …, e_{2n}` (`sJC`):

* `sJC_conj_succ` — `s_J e_k s̄_J = J(e_k)`, and `s_J` commutes with `e₀` (`commute_ι_zero_sJC`), so
  `∂|(s_JG) = s_J ∂G` and `∂(s̄_JF) = s̄_J ∂|F` (`diracJHS_sJC`, `diracHS_sJCInv`);
* `hilbertXJL2_eq_conj` — `H_X| = s_J H_X s̄_J`;
* `hardyJL2_eq` — **`H|²(ℝ^{2n}) = {H_X| f = f}`** (Proposition 3.2's "similar observations");
  `IsHardyJUpperHS.exists_boundary` — every `F ∈ H|²(ℝ^{2n+1}_+)` is `𝒞|` of its boundary value;
* `cauchyJTransformL2_eq` — `𝒞|[f] = s_J 𝒞[s̄_Jf]`; it is `∂|`-monogenic off `ℝ^{2n}`
  (`isMonogenicJ_cauchyJTransformL2`), in `H|²(ℝ^{2n+1}_+)`, and has the non-tangential limits
  **`𝒞|^±[f] = ±½f + ½H_X|[f]`** (`ae_tendsto_cauchyJTransformL2`,
  `ae_tendsto_cauchyJTransformL2_lower`); with `ae_tendsto_cauchyTransformL2_lower` of
  `Hardy/MultivectorSzegoL2.lean`, `𝒞^−[f] = −½f + ½H_X[f]`;
* `starProjection_hardyJ` — `𝒞|⁺ = ℙ|`, `𝒞|⁻ = −ℙ|^⊥`, the Szegő projections of `H|²(ℝ^{2n})`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis Filter Topology
open scoped ComplexInnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

local notation "ιJ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

local notation "L2" => Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))

/-! ## The spin element of `J` in `ℝ_{0,2n+1}` -/

variable (n) in
/-- **`s_J`** on the generators `e₁, …, e_{2n}` of `ℝ_{0,2n+1}`. -/
def sJC : EuclideanCliffordAlgebra (n + n + 1) := cliffordShift (n + n) (sJ n)

variable (n) in
/-- **`s̄_J`**. -/
def sJCInv : EuclideanCliffordAlgebra (n + n + 1) := cliffordShift (n + n) (star (sJ n))

private theorem sJC_mul_sJCInv : sJC n * sJCInv n = 1 := by
  rw [sJC, sJCInv, ← map_mul, spinGroup.mul_star_self_of_mem (sJ_mem_spinGroup (n := n)), map_one]

private theorem sJCInv_mul_sJC : sJCInv n * sJC n = 1 := by
  rw [sJC, sJCInv, ← map_mul, spinGroup.star_mul_self_of_mem (sJ_mem_spinGroup (n := n)), map_one]

/-- **`s_J e_k s̄_J = J(e_k)`**. -/
theorem sJC_conj_succ (k : Fin (n + n)) :
    sJC n * ιJ (standardBasisVector k.succ) * sJCInv n =
      ιJ (jRotSpatial n (standardBasisVector k.succ)) := by
  change cliffordShift (n + n) (sJ n) * euclideanCliffordGenerator k.succ *
    cliffordShift (n + n) (star (sJ n)) = _
  rw [← cliffordShift_gen, ← map_mul, ← map_mul]
  induction k using Fin.addCases with
  | left j =>
    rw [sJ_conj_castAdd, map_neg, cliffordShift_gen, jRotSpatial_castAdd, map_neg]
    rfl
  | right j =>
    rw [sJ_conj_natAdd, cliffordShift_gen, jRotSpatial_natAdd]
    rfl

/-- **`e₀` commutes with `s_J`**. -/
theorem commute_ι_zero_sJC : Commute (ιJ (standardBasisVector 0)) (sJC n) := by
  rw [sJC, sJ, map_list_prod, List.map_map]
  refine Commute.list_prod_right _ _ fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
  simp only [Function.comp_apply, sPara, map_add, map_smul, map_one, map_mul, cliffordShift_gen]
  have h0 : ∀ a : Fin (n + n), (0 : Fin (n + n + 1)) ≠ a.succ := fun a => (Fin.succ_ne_zero a).symm
  refine ((Commute.one_right _).smul_right _).add_right (Commute.smul_right ?_ _)
  exact (commute_bivector (eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute
    (h0 _))) (eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute (h0 _)))).symm

private theorem commute_ι_zero_sJCInv : Commute (ιJ (standardBasisVector 0)) (sJCInv n) := by
  have h := commute_ι_zero_sJC (n := n)
  change ιJ _ * sJCInv n = sJCInv n * ιJ _
  calc ιJ (standardBasisVector 0) * sJCInv n =
      sJCInv n * (sJC n * ιJ (standardBasisVector 0)) * sJCInv n := by
        rw [← mul_assoc, sJCInv_mul_sJC, one_mul]
    _ = sJCInv n * ιJ (standardBasisVector 0) * (sJC n * sJCInv n) := by
        rw [← h.eq]; noncomm_ring
    _ = sJCInv n * ιJ (standardBasisVector 0) := by rw [sJC_mul_sJCInv, mul_one]

private theorem sJC_conj_spatialVec (ξ : 𝔼) :
    sJC n * ιJ (spatialVec ξ) * sJCInv n = ιJ (spatialVec (jRotVec ξ)) := by
  rw [← jRotSpatial_spatialVec, spatialVec, map_sum, map_sum, map_sum, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_smul, mul_smul_comm, smul_mul_assoc, sJC_conj_succ]

private theorem cliffordLift_sJC_sJCInv (w : CliffordC (n + n)) :
    cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) w) = w := by
  rw [cliffordLift_cliffordLift, ← map_mul, sJC_mul_sJCInv, map_one, map_one]
  rfl

private theorem cliffordLift_sJCInv_sJC (w : CliffordC (n + n)) :
    cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n))
      (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)) w) = w := by
  rw [cliffordLift_cliffordLift, ← map_mul, sJCInv_mul_sJC, map_one, map_one]
  rfl

private theorem cliffordL2_sJC_sJCInv (g : L2) :
    cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) g) = g := by
  rw [cliffordL2_cliffordL2, ← map_mul, sJC_mul_sJCInv, map_one, map_one]
  rfl

private theorem cliffordL2_sJCInv_sJC (g : L2) :
    cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n))
      (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n)) g) = g := by
  rw [cliffordL2_cliffordL2, ← map_mul, sJCInv_mul_sJC, map_one, map_one]
  rfl

/-! ## `H_X| = s_J H_X s̄_J` -/

private theorem hilbertJL2_eq_conj (g : L2) :
    hilbertJL2 n g = cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (hilbertL2 (n + n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) g)) := by
  rw [hilbertL2_eq, hilbertJL2_eq', cliffordL2_eq, cliffordL2_eq,
    opFourierMultiplierL2_comp isL2Symbol_hilbertSymbol (IsL2Symbol.const _),
    opFourierMultiplierL2_comp (IsL2Symbol.const _)
      (isL2Symbol_hilbertSymbol.mul (IsL2Symbol.const _))]
  refine congrArg (fun σ => opFourierMultiplierL2 σ g) (funext fun ξ => ?_)
  simp only [hilbertSymbol, smul_mul_assoc, mul_smul_comm, ← map_mul]
  congr 2
  change _ = Algebra.lmul ℝ Cl (sJC n) * Algebra.lmul ℝ Cl (ιJ (spatialVec ξ)) *
    Algebra.lmul ℝ Cl (sJCInv n)
  rw [← map_mul, ← map_mul, sJC_conj_spatialVec, jLmul, LinearMap.comp_apply,
    jRotSpatial_spatialVec]
  rfl

/-- **`H_X| = s_J H_X s̄_J`**. -/
theorem hilbertXJL2_eq_conj (g : L2) :
    hilbertXJL2 n g = cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (hilbertXL2 n (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) g)) := by
  have e1 : conjGenZeroOp (n + n) = Algebra.lmul ℝ Cl (-ιJ (standardBasisVector 0)) := by
    rw [← cliffordConj_ι]; rfl
  have hc : conjGenZeroOp (n + n) * Algebra.lmul ℝ Cl (sJC n) =
      Algebra.lmul ℝ Cl (sJC n) * conjGenZeroOp (n + n) := by
    rw [e1, ← map_mul, ← map_mul, neg_mul, mul_neg, commute_ι_zero_sJC.eq]
  rw [hilbertXJL2_apply, hilbertXL2_apply, hilbertJL2_eq_conj]
  set X := hilbertL2 (n + n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) g)
  calc cliffordL2 (n + n) (conjGenZeroOp (n + n)) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n)) X)
      = cliffordL2 (n + n) (conjGenZeroOp (n + n) * Algebra.lmul ℝ Cl (sJC n)) X :=
        cliffordL2_cliffordL2 _ _ _
    _ = cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n) * conjGenZeroOp (n + n)) X :=
        congrArg (fun L => cliffordL2 (n + n) L X) hc
    _ = _ := (cliffordL2_cliffordL2 _ _ _).symm

/-! ## The twisted Dirac operator and its Hardy space -/

variable (n) in
/-- **The twisted Dirac operator** `∂| = e₀∂_{x₀} + ∂_{X̲|}`,
`∂_{X̲|} = ∑ₖ J(e_k)∂_k = ∑ⱼ (eⱼ∂_{yⱼ} − e_{n+j}∂_{xⱼ})`, on `ℂ_{2n+1}`-valued functions of
`(X̲, x₀)`. -/
def diracJHS (F : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n))
    (q : EuclideanSpace ℝ (Fin (n + n)) × ℝ) : CliffordC (n + n) :=
  cliffordLift (n + n) (Algebra.lmul ℝ _ (CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))
      (standardBasisVector 0))) (fderiv ℝ F q (0, 1)) +
    ∑ k : Fin (n + n), cliffordLift (n + n) (Algebra.lmul ℝ _
      (CliffordAlgebra.ι (euclideanQuadraticForm (n + n + 1))
        (jRotSpatial n (standardBasisVector k.succ)))) (fderiv ℝ F q (EuclideanSpace.single k 1, 0))

variable (n) in
/-- **`F` is `∂|`-monogenic in `S`**: of class `C¹` there with `∂|F = 0`. -/
def IsMonogenicJHS (F : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n))
    (S : Set (EuclideanSpace ℝ (Fin (n + n)) × ℝ)) : Prop :=
  ContDiffOn ℝ 1 F S ∧ ∀ q ∈ S, diracJHS n F q = 0

variable (n) in
/-- **`F ∈ H|²(ℝ^{2n+1}_+)`**: `∂|`-monogenic in `x₀ > 0` with
`sup_{x₀>0} ∫ |F(X̲, x₀)|² dX̲ < ∞`. -/
def IsHardyJUpperHS (F : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n)) : Prop :=
  IsMonogenicJHS n F {q | 0 < q.2} ∧ (∀ z, 0 < z → MemLp (fun x => F (x, z)) 2) ∧
    BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖F (x, z)‖ ^ 2}

private theorem fderiv_cliffordLift_comp {F : 𝔼 × ℝ → CliffordC (n + n)} {q : 𝔼 × ℝ}
    (hd : DifferentiableAt ℝ F q) (L : Module.End ℝ Cl) (v : 𝔼 × ℝ) :
    fderiv ℝ (fun p => cliffordLift (n + n) L (F p)) q v = cliffordLift (n + n) L (fderiv ℝ F q v) := by
  have h := (((cliffordLift (n + n) L).restrictScalars ℝ).hasFDerivAt).comp q hd.hasFDerivAt
  rw [show (fun p => cliffordLift (n + n) L (F p)) =
    ⇑((cliffordLift (n + n) L).restrictScalars ℝ) ∘ F from rfl, h.fderiv]
  rfl

/-- **`∂(s̄_J F) = s̄_J ∂|F`**. -/
theorem diracHS_sJCInv {F : 𝔼 × ℝ → CliffordC (n + n)} {q : 𝔼 × ℝ} (hd : DifferentiableAt ℝ F q) :
    diracHS (fun p => cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) (F p)) q =
      cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) (diracJHS n F q) := by
  simp only [diracHS, diracJHS, fderiv_cliffordLift_comp hd, map_add, map_sum,
    cliffordLift_cliffordLift, ← map_mul]
  congr 1
  · rw [commute_ι_zero_sJCInv.eq]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sJC_conj_succ]
    congr 3
    calc ιJ (standardBasisVector k.succ) * sJCInv n =
        sJCInv n * sJC n * ιJ (standardBasisVector k.succ) * sJCInv n := by
          rw [sJCInv_mul_sJC, one_mul]
      _ = _ := by noncomm_ring

/-- **`∂|(s_J G) = s_J ∂G`**. -/
theorem diracJHS_sJC {G : 𝔼 × ℝ → CliffordC (n + n)} {q : 𝔼 × ℝ} (hd : DifferentiableAt ℝ G q) :
    diracJHS n (fun p => cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)) (G p)) q =
      cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)) (diracHS G q) := by
  simp only [diracHS, diracJHS, fderiv_cliffordLift_comp hd, map_add, map_sum,
    cliffordLift_cliffordLift, ← map_mul]
  congr 1
  · rw [commute_ι_zero_sJC.eq]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [← sJC_conj_succ]
    congr 3
    rw [mul_assoc, sJCInv_mul_sJC, mul_one]

/-- A pointwise operator keeps the slices square integrable and their norms bounded. -/
private theorem slices_cliffordLift {F : 𝔼 × ℝ → CliffordC (n + n)}
    (hL2 : ∀ z, 0 < z → MemLp (fun x => F (x, z)) 2)
    (hB : BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖F (x, z)‖ ^ 2}) (L : Module.End ℝ Cl) :
    (∀ z, 0 < z → MemLp (fun x => cliffordLift (n + n) L (F (x, z))) 2) ∧
      BddAbove {r | ∃ z, 0 < z ∧ r = ∫ x, ‖cliffordLift (n + n) L (F (x, z))‖ ^ 2} := by
  set T := cliffordLift (n + n) L
  refine ⟨fun z hz => T.comp_memLp' (hL2 z hz), ?_⟩
  obtain ⟨B, hB⟩ := hB
  refine ⟨‖T‖ ^ 2 * B, ?_⟩
  rintro r ⟨z, hz, rfl⟩
  have hi : Integrable (fun x => ‖F (x, z)‖ ^ 2) := (memLp_two_iff_integrable_sq_norm
    (hL2 z hz).aestronglyMeasurable).1 (hL2 z hz)
  calc ∫ x, ‖T (F (x, z))‖ ^ 2 ≤ ∫ x, ‖T‖ ^ 2 * ‖F (x, z)‖ ^ 2 :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
          (hi.const_mul _) (Eventually.of_forall fun x => by
            change ‖T (F (x, z))‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖F (x, z)‖ ^ 2
            rw [← mul_pow]; gcongr; exact T.le_opNorm _)
    _ = ‖T‖ ^ 2 * ∫ x, ‖F (x, z)‖ ^ 2 := integral_const_mul _ _
    _ ≤ ‖T‖ ^ 2 * B := by gcongr; exact hB ⟨z, hz, rfl⟩

private theorem contDiffOn_cliffordLift {F : 𝔼 × ℝ → CliffordC (n + n)} {S : Set (𝔼 × ℝ)}
    (hF : ContDiffOn ℝ 1 F S) (L : Module.End ℝ Cl) :
    ContDiffOn ℝ 1 (fun p => cliffordLift (n + n) L (F p)) S :=
  ((cliffordLift (n + n) L).restrictScalars ℝ).contDiff.comp_contDiffOn hF

theorem IsMonogenicJHS.sJCInv {F : 𝔼 × ℝ → CliffordC (n + n)} {S : Set (𝔼 × ℝ)} (hS : IsOpen S)
    (hF : IsMonogenicJHS n F S) :
    IsMonogenicHS (fun p => cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) (F p)) S := by
  refine ⟨contDiffOn_cliffordLift hF.1 _, fun q hq => ?_⟩
  rw [diracHS_sJCInv ((hF.1.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds hq)),
    hF.2 q hq, map_zero]

theorem IsMonogenicHS.sJC {G : 𝔼 × ℝ → CliffordC (n + n)} {S : Set (𝔼 × ℝ)} (hS : IsOpen S)
    (hG : IsMonogenicHS G S) :
    IsMonogenicJHS n (fun p => cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)) (G p)) S := by
  refine ⟨contDiffOn_cliffordLift hG.1 _, fun q hq => ?_⟩
  rw [diracJHS_sJC ((hG.1.differentiableOn (by norm_num)).differentiableAt (hS.mem_nhds hq)),
    hG.2 q hq, map_zero]

theorem IsHardyJUpperHS.sJCInv {F : 𝔼 × ℝ → CliffordC (n + n)} (hF : IsHardyJUpperHS n F) :
    IsHardyUpperHS (fun p => cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) (F p)) :=
  ⟨hF.1.sJCInv isOpen_upperHS, slices_cliffordLift hF.2.1 hF.2.2 _⟩

theorem IsHardyUpperHS.sJC {G : 𝔼 × ℝ → CliffordC (n + n)} (hG : IsHardyUpperHS G) :
    IsHardyJUpperHS n (fun p => cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)) (G p)) :=
  ⟨hG.1.sJC isOpen_upperHS, slices_cliffordLift hG.2.1 hG.2.2 _⟩

variable (n) in
/-- **`H|²(ℝ^{2n})`**: the closure in `L²` of the non-tangential boundary values of
`H|²(ℝ^{2n+1}_+)`. -/
def hardyJL2 : Set (Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :=
  closure {g | ∃ F : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n), IsHardyJUpperHS n F ∧
    ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
      (𝓝 ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y))}

private theorem mem_euclideanHardyL2_sJCInv_iff (g : L2) :
    cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) g ∈ euclideanHardyL2 (n + n) ↔
      hilbertXJL2 n g = g := by
  rw [euclideanHardyL2_eq, mem_eigenSpace, one_smul, hilbertXJL2_eq_conj]
  constructor
  · intro h; rw [h, cliffordL2_sJC_sJCInv]
  · intro h
    rw [← h, cliffordL2_sJCInv_sJC]
    conv_rhs => rw [← h]
    rw [cliffordL2_sJCInv_sJC]

/-- **`H|²(ℝ^{2n}) = {H_X| f = f}`** [BDKDeSDeSS07, §3], `n ≥ 1`. -/
theorem hardyJL2_eq (hn : 0 < n) : hardyJL2 n = (eigenSpace (hilbertXJL2 n) 1 : Set L2) := by
  have hset : {g : L2 | ∃ F : 𝔼 × ℝ → CliffordC (n + n), IsHardyJUpperHS n F ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : 𝔼 → CliffordC (n + n)) y))} =
      (eigenSpace (hilbertXJL2 n) 1 : Set L2) := by
    ext g
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, mem_eigenSpace, one_smul]
    rw [← mem_euclideanHardyL2_sJCInv_iff, ← SetLike.mem_coe,
      ← setOf_boundaryValues_eq_euclideanHardyL2 (by omega)]
    constructor
    · rintro ⟨F, hF, hlim⟩
      refine ⟨_, hF.sJCInv, ?_⟩
      filter_upwards [hlim, coeFn_ptwL2 (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n))) g]
        with y hy hc α hα
      rw [cliffordL2_apply, hc]
      exact ((cliffordLift (n + n) _).continuous.tendsto _).comp (hy α hα)
    · rintro ⟨G, hG, hlim⟩
      refine ⟨_, hG.sJC, ?_⟩
      filter_upwards [hlim, coeFn_ptwL2 (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n))) g]
        with y hy hc α hα
      rw [cliffordL2_apply, hc] at hy
      have := ((cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n))).continuous.tendsto _).comp
        (hy α hα)
      rwa [cliffordLift_sJC_sJCInv] at this
  rw [hardyJL2, hset, (isClosed_eigenSpace _ _).closure_eq]

/-! ## The Cauchy integral `𝒞|` -/

variable (n) in
/-- **The Cauchy integral `𝒞|`** [BDKDeSDeSS07, §7]:
`𝒞|[f](X̲, x₀) = (1/a_{2n+1}) ∫ (x₀ + e₀(X̲| − U̲|))/|x₀e₀ + X̲ − U̲|^{2n+1} f(U̲) dU̲`, the Cauchy
kernel `cauchyKernelHS` at `(x₀, (X̲ − U̲)|)` (`cauchyKernelHS_jRotVec_eq`). -/
def cauchyJTransformL2
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))))
    (q : EuclideanSpace ℝ (Fin (n + n)) × ℝ) : CliffordC (n + n) :=
  ∫ y, cliffordLift (n + n) (Algebra.lmul ℝ _ (cauchyKernelHS (n + n) q.2 (jRotVec (q.1 - y))))
    (f y)

/-- The kernel of `𝒞|` as printed: `(1/a_{2n+1})(x₀ + e₀U̲|)/|x₀e₀ + U̲|^{2n+1}`. -/
private theorem cauchyKernelHS_jRotVec_eq (t : ℝ) (u : 𝔼) :
    cauchyKernelHS (n + n) t (jRotVec u) =
      ((sphereAreaHS (n + n))⁻¹ * ((t ^ 2 + ‖u‖ ^ 2) ^ ((((n + n : ℕ) : ℝ) + 1) / 2))⁻¹) •
        (algebraMap ℝ Cl t + ιJ (standardBasisVector 0) * ιJ (spatialVec (jRotVec u))) := by
  rw [cauchyKernelHS, norm_jRotVec, cliffordConj_ι, neg_mul, sub_neg_eq_add]

/-- **`C(x₀, U̲|) = s_J C(x₀, U̲) s̄_J`**. -/
private theorem cauchyKernelHS_jRotVec (t : ℝ) (u : 𝔼) :
    cauchyKernelHS (n + n) t (jRotVec u) = sJC n * cauchyKernelHS (n + n) t u * sJCInv n := by
  have h1 : sJC n * algebraMap ℝ Cl t * sJCInv n = algebraMap ℝ Cl t := by
    rw [← Algebra.commutes, mul_assoc, sJC_mul_sJCInv, mul_one]
  have h2 : sJC n * (ιJ (standardBasisVector 0) * ιJ (spatialVec u)) * sJCInv n =
      ιJ (standardBasisVector 0) * ιJ (spatialVec (jRotVec u)) := by
    rw [← sJC_conj_spatialVec, ← mul_assoc, ← commute_ι_zero_sJC.eq]
    noncomm_ring
  rw [cauchyKernelHS, cauchyKernelHS, norm_jRotVec, mul_smul_comm, smul_mul_assoc]
  congr 1
  rw [cliffordConj_ι, neg_mul, sub_neg_eq_add, neg_mul, sub_neg_eq_add, mul_add, add_mul, h1, h2]

/-- **`𝒞|[f] = s_J 𝒞[s̄_J f]`**. -/
theorem cauchyJTransformL2_eq (f : L2) (q : 𝔼 × ℝ) :
    cauchyJTransformL2 n f q = cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (cauchyTransformL2 (n + n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f) q) := by
  set A := cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n))
  set B := cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJCInv n))
  set E : CliffordC (n + n) ≃L[ℂ] CliffordC (n + n) := ContinuousLinearEquiv.equivOfInverse A B
    cliffordLift_sJCInv_sJC cliffordLift_sJC_sJCInv
  rw [cauchyJTransformL2, cauchyTransformL2]
  symm
  change E _ = _
  rw [← E.integral_comp_comm]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_ptwL2 B f] with y hy
  rw [cliffordL2_apply, hy, cauchyKernelHS_jRotVec]
  change A (cliffordLift (n + n) (Algebra.lmul ℝ _ (cauchyKernelHS (n + n) q.2 (q.1 - y)))
    (B (f y))) = _
  rw [map_mul, map_mul, map_mul, map_mul]
  rfl

/-- **`𝒞|[f]` is `∂|`-monogenic off `ℝ^{2n}`**, `n ≥ 1`. -/
theorem isMonogenicJ_cauchyJTransformL2 (hn : 0 < n) (f : L2) :
    IsMonogenicJHS n (cauchyJTransformL2 n f) {q | q.2 ≠ 0} := by
  have h := (isMonogenic_cauchyTransformL2 (m := n + n) (by omega)
    (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f)).sJC
    (isOpen_ne_fun continuous_snd continuous_const)
  rwa [show cauchyJTransformL2 n f = _ from funext (cauchyJTransformL2_eq f)]

/-- **`𝒞|[f] ∈ H|²(ℝ^{2n+1}_+)`**, `n ≥ 1`. -/
theorem isHardyJUpperHS_cauchyJTransformL2 (hn : 0 < n) (f : L2) :
    IsHardyJUpperHS n (cauchyJTransformL2 n f) := by
  rw [show cauchyJTransformL2 n f = _ from funext (cauchyJTransformL2_eq f)]
  exact (isHardyUpperHS_cauchyTransformL2 (by omega) _).sJC

private theorem cliffordL2_sJC_pPlus (f : L2) :
    cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (pPlus (hilbertXL2 n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f)) =
      pPlus (hilbertXJL2 n) f := by
  rw [pPlus_apply, pPlus_apply, map_smul, map_add, cliffordL2_sJC_sJCInv, hilbertXJL2_eq_conj]

/-- **`𝒞|⁺[f] = ½f + ½H_X|[f]`**: the non-tangential limit of `𝒞|[f]` from above. -/
theorem ae_tendsto_cauchyJTransformL2 (f : L2) :
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n f) (coneHS y α)
      (𝓝 (((pPlus (hilbertXJL2 n) f : L2) : 𝔼 → CliffordC (n + n)) y)) := by
  rw [← cliffordL2_sJC_pPlus, ← cauchyPlusL2_eq]
  filter_upwards [ae_tendsto_cauchyTransformL2
      (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f),
    coeFn_ptwL2 (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)))
      (cauchyPlusL2 (n + n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f))]
    with y hy hc α hα
  rw [cliffordL2_apply, hc, show cauchyJTransformL2 n f = _ from funext (cauchyJTransformL2_eq f)]
  exact ((cliffordLift (n + n) _).continuous.tendsto _).comp (hy α hα)

/-- **`𝒞|⁻[f] = −½f + ½H_X|[f]`**: the non-tangential limit of `𝒞|[f]` from below. -/
theorem ae_tendsto_cauchyJTransformL2_lower (f : L2) :
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n f) (coneLowerHS y α)
      (𝓝 (((pPlus (hilbertXJL2 n) f - f : L2) : 𝔼 → CliffordC (n + n)) y)) := by
  have e : pPlus (hilbertXJL2 n) f - f = cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n))
      (cauchyPlusL2 (n + n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f) -
        cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f) := by
    rw [map_sub, cliffordL2_sJC_sJCInv, cauchyPlusL2_eq, cliffordL2_sJC_pPlus]
  rw [e]
  filter_upwards [ae_tendsto_cauchyTransformL2_lower
      (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f),
    coeFn_ptwL2 (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n)))
      (cauchyPlusL2 (n + n) (cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f) -
        cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJCInv n)) f)]
    with y hy hc α hα
  rw [cliffordL2_apply, hc, show cauchyJTransformL2 n f = _ from funext (cauchyJTransformL2_eq f)]
  exact ((cliffordLift (n + n) _).continuous.tendsto _).comp (hy α hα)

/-- **`𝒞⁻[f] = −½f + ½H_X[f]`**. -/
private theorem cauchyPlusL2_sub_eq (f : L2) :
    cauchyPlusL2 (n + n) f - f = -pMinus (hilbertXL2 n) f := by
  rw [cauchyPlusL2_eq, pPlus_apply, pMinus_apply]
  module

/-- **The boundary value of `F ∈ H|²(ℝ^{2n+1}_+)`**: `F = 𝒞|[F⁺]` with `F⁺ ∈ H|²(ℝ^{2n})` its
non-tangential limit, `n ≥ 1`. -/
theorem IsHardyJUpperHS.exists_boundary (hn : 0 < n) {F : 𝔼 × ℝ → CliffordC (n + n)}
    (hF : IsHardyJUpperHS n F) :
    ∃ g ∈ hardyJL2 n, (∀ q : 𝔼 × ℝ, 0 < q.2 → F q = cauchyJTransformL2 n g q) ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α) (𝓝 ((g : 𝔼 → CliffordC (n + n)) y)) := by
  obtain ⟨g', hg', hFg, -, hlim⟩ := hF.sJCInv.exists_boundary (m := n + n) (by omega)
  set g := cliffordL2 (n + n) (Algebra.lmul ℝ Cl (sJC n)) g'
  have hg : g ∈ hardyJL2 n := by
    rw [hardyJL2_eq hn, SetLike.mem_coe, mem_eigenSpace, one_smul,
      ← mem_euclideanHardyL2_sJCInv_iff, cliffordL2_sJCInv_sJC]
    exact hg'
  refine ⟨g, hg, fun q hq => ?_, ?_⟩
  · rw [cauchyJTransformL2_eq, cliffordL2_sJCInv_sJC, ← hFg q hq, cliffordLift_sJC_sJCInv]
  · filter_upwards [hlim, coeFn_ptwL2 (cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n))) g']
      with y hy hc α hα
    change Tendsto F _ (𝓝 ((ptwL2 _ g' : 𝔼 → CliffordC (n + n)) y))
    rw [hc]
    have := ((cliffordLift (n + n) (Algebra.lmul ℝ Cl (sJC n))).continuous.tendsto _).comp
      (hy α hα)
    simpa only [Function.comp_def, cliffordLift_sJC_sJCInv] using this

/-- **The Szegő projections of `H|²(ℝ^{2n})` are the Hardy projections**: `ℙ| = 𝒞|⁺`,
`ℙ|^⊥ = −𝒞|⁻`. -/
theorem starProjection_hardyJ (hn : 0 < n) (f : L2) :
    (eigenSpace (hilbertXJL2 n) 1).starProjection f = pPlus (hilbertXJL2 n) f ∧
      (eigenSpace (hilbertXJL2 n) 1)ᗮ.starProjection f = -(pPlus (hilbertXJL2 n) f - f) := by
  have h := anticommInvolutions_hilbertX hn
  refine ⟨starProjection_eigenSpace_one h.V_V h.inner_V f, ?_⟩
  rw [starProjection_orthogonal_eigenSpace_one h.V_V h.inner_V f, pPlus_apply, pMinus_apply]
  module

/-! ## `H|²(ℝ^{2n})` in the statements of the paper -/

/-- **`f ∈ H|²(ℝ^{2n})` iff `H_X|f = f`; `f ⊥ H|²(ℝ^{2n})` iff `H_X|f = −f`**. -/
theorem hardyJ_iff (hn : 0 < n) (f : L2) :
    (f ∈ hardyJL2 n ↔ hilbertXJL2 n f = f) ∧
      ((∀ g ∈ hardyJL2 n, ⟪g, f⟫ = 0) ↔ hilbertXJL2 n f = -f) := by
  have h := anticommInvolutions_hilbertX hn
  rw [hardyJL2_eq hn, ← mem_orthogonal_eigenSpace_one h.V_V h.inner_V, SetLike.mem_coe,
    mem_eigenSpace, one_smul, Submodule.mem_orthogonal]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- **`H²(ℝ^{2n}) ∩ H|²(ℝ^{2n}) = {0}`**. -/
theorem euclideanHardyL2_inter_hardyJL2 (hn : 0 < n) :
    (euclideanHardyL2 (n + n) : Set L2) ∩ hardyJL2 n = {0} := by
  rw [hardyJL2_eq hn, ← Submodule.coe_inf, euclideanHardyL2_eq,
    eigenSpace_one_inf_eq_bot (anticommInvolutions_hilbertX hn), Submodule.bot_coe]

/-- `H|²(ℝ^{2n})` and its complement through `K`. -/
theorem kOp_hardyJ_iff (hn : 0 < n) (f : L2) :
    (f ∈ hardyJL2 n ↔ kOp (hilbertXL2 n) (hilbertXJL2 n) f = Complex.I • hilbertXL2 n f) ∧
      ((∀ g ∈ hardyJL2 n, ⟪g, f⟫ = 0) ↔
        kOp (hilbertXL2 n) (hilbertXJL2 n) f = -(Complex.I • hilbertXL2 n f)) := by
  have h := anticommInvolutions_hilbertX hn
  rw [(hardyJ_iff hn f).1, (hardyJ_iff hn f).2]
  exact ⟨(h.kOp_eq_iff_V f).symm, (h.kOp_eq_iff_V_neg f).symm⟩

/-- **The Hardy projections `𝒞^± = ±½ + ½H_X`** as the non-tangential limits of `𝒞[f]` from
above and below. -/
theorem ae_tendsto_cauchyTransformL2_hilbertX (f : L2) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 (n + n) f) (coneHS y α)
      (𝓝 (((pPlus (hilbertXL2 n) f : L2) : 𝔼 → CliffordC (n + n)) y))) ∧
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 (n + n) f) (coneLowerHS y α)
      (𝓝 ((((pPlus (hilbertXL2 n) - 1) f : L2) : 𝔼 → CliffordC (n + n)) y)) := by
  have e : (pPlus (hilbertXL2 n) - 1) f = cauchyPlusL2 (n + n) f - f := by
    rw [sub_apply, one_apply_eq_self, cauchyPlusL2_eq]
  rw [e, ← cauchyPlusL2_eq]
  exact ⟨ae_tendsto_cauchyTransformL2 f, ae_tendsto_cauchyTransformL2_lower f⟩

/-- **The Hardy projections `𝒞|^± = ±½ + ½H_X|`** as the non-tangential limits of `𝒞|[f]`. -/
theorem ae_tendsto_cauchyJTransformL2_hilbertXJ (f : L2) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n f) (coneHS y α)
      (𝓝 (((pPlus (hilbertXJL2 n) f : L2) : 𝔼 → CliffordC (n + n)) y))) ∧
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n f) (coneLowerHS y α)
      (𝓝 ((((pPlus (hilbertXJL2 n) - 1) f : L2) : 𝔼 → CliffordC (n + n)) y)) := by
  rw [sub_apply, one_apply_eq_self]
  exact ⟨ae_tendsto_cauchyJTransformL2 f, ae_tendsto_cauchyJTransformL2_lower f⟩

/-- **The Hardy projections are the Szegő projections**: `𝒞⁺ = ℙ`, `𝒞⁻ = −ℙ^⊥`, `𝒞|⁺ = ℙ|`,
`𝒞|⁻ = −ℙ|^⊥`, `H|²(ℝ^{2n})` being `{H_X| f = f}`. -/
theorem starProjection_hardy (hn : 0 < n) (f : L2) :
    (euclideanHardyL2 (n + n)).starProjection f = pPlus (hilbertXL2 n) f ∧
      (euclideanHardyL2 (n + n))ᗮ.starProjection f = -((pPlus (hilbertXL2 n) - 1) f) ∧
      hardyJL2 n = (eigenSpace (hilbertXJL2 n) 1 : Set L2) ∧
      (eigenSpace (hilbertXJL2 n) 1).starProjection f = pPlus (hilbertXJL2 n) f ∧
      (eigenSpace (hilbertXJL2 n) 1)ᗮ.starProjection f = -((pPlus (hilbertXJL2 n) - 1) f) := by
  have h1 := starProjection_euclideanHardyL2 (m := n + n) (by omega) f
  have h2 := starProjection_orthogonal_euclideanHardyL2 (m := n + n) (by omega) f
  obtain ⟨h3, h4⟩ := starProjection_hardyJ hn f
  refine ⟨h1.trans (cauchyPlusL2_eq f), ?_, hardyJL2_eq hn, h3, ?_⟩
  · rw [h2, sub_apply (pPlus (hilbertXL2 n)) 1 f, one_apply_eq_self, pPlus_apply]
    change _ = -((1 / 2 : ℂ) • (f + cliffordL2 (n + n) (conjGenZeroOp (n + n))
      (hilbertL2 (n + n) f)) - f)
    module
  · exact h4

end CliffordAnalysis
