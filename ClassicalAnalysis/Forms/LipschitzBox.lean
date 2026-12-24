/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.LipschitzBoundaryMeasure
public import ClassicalAnalysis.Forms.PiecewiseSmoothDomain

/-!
# Boxes as Lipschitz domains

Plan item 7, stage 2, examples: the open box
`∏ᵢ (aᵢ, bᵢ)` of `ℝ^{n+1}` is a Lipschitz domain, and its boundary flux is the flux of the
piecewise-smooth box.

* `LipschitzDomain.exists_box_charts` — **finitely many Lipschitz charts of the box cover its
  boundary**: at a boundary point `p` with active faces `I` (`pᵢ = aᵢ` or `pᵢ = bᵢ`, signs
  `sᵢ = ±1`), the box is near `p` the cone `{sᵢ (xᵢ − pᵢ) > 0, i ∈ I}`; a Householder reflection
  `Q` takes `e₀` to the unit vector `d = m^{−1/2} ∑_{i ∈ I} sᵢ eᵢ`, `m = |I|`, and in the
  coordinates `x = Q z + p` the cone is the region above the graph of
  `φ(z') = max_{i ∈ I} −sᵢ (Q (0, z'))ᵢ m^{1/2}`, Lipschitz as a maximum of linear functions;
* `LipschitzDomain.box` — **the box as a Lipschitz domain** (`LipschitzDomain.ofCharts`);
* `LipschitzDomain.flux_box` — **its boundary flux is the flux of the piecewise-smooth box**
  `PiecewiseSmoothDomain.box`, both being `∫_Ω div V` by the two divergence theorems.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric Matrix

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## A reflection taking `e_k` to a unit vector -/

/-- **An orthogonal matrix taking `e_k` to a given unit vector `d`**: the identity if `d = e_k`,
else the Householder reflection `1 − 2 u uᵀ / |u|²`, `u = e_k − d`. -/
theorem exists_orthogonal_mulVec_single (k : Fin (n + 1)) {d : Fin (n + 1) → ℝ}
    (hd : d ⬝ᵥ d = 1) :
    ∃ Q : Matrix.orthogonalGroup (Fin (n + 1)) ℝ, Q.1 *ᵥ Pi.single k 1 = d := by
  by_cases hdk : d = Pi.single k 1
  · refine ⟨1, ?_⟩
    rw [hdk]
    exact one_mulVec _
  set u : Fin (n + 1) → ℝ := Pi.single k 1 - d with hu_def
  set q := u ⬝ᵥ u with hq_def
  have hu : u ≠ 0 := sub_ne_zero.2 (Ne.symm hdk)
  have hq : q ≠ 0 := fun h => hu (dotProduct_self_eq_zero.1 h)
  set M := vecMulVec u u with hM_def
  have hMt : Mᵀ = M := transpose_vecMulVec u u
  have hMM : M * M = q • M := by rw [hM_def, vecMulVec_mul_vecMulVec, vecMulVec_smul]
  have hα : 2 / q * (2 / q) * q = 2 * (2 / q) := by field_simp
  have hH : (1 - (2 / q) • M) ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, transpose_sub, transpose_one, transpose_smul, hMt,
      sub_mul, Matrix.one_mul, mul_sub, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, hMM,
      smul_smul, smul_smul, hα]
    module
  have hq2 : q = 2 * u k := by
    simp only [hq_def, hu_def, sub_dotProduct, dotProduct_sub, single_dotProduct,
      dotProduct_single, hd, Pi.sub_apply, Pi.single_eq_same]
    ring
  have huk : u k ≠ 0 := fun h => hq (by rw [hq2, h, mul_zero])
  have hc : 2 / q * u k = 1 := by rw [hq2]; field_simp
  refine ⟨⟨1 - (2 / q) • M, hH⟩, ?_⟩
  show (1 - (2 / q) • M) *ᵥ Pi.single k 1 = d
  rw [sub_mulVec, one_mulVec, smul_mulVec, hM_def, vecMulVec_mulVec, op_smul_eq_smul,
    dotProduct_single, mul_one, smul_smul, hc, one_smul, hu_def, sub_sub_cancel]

/-! ## The charts of a box -/

/-- The point `z` is `z₀ e₀ + (0, z')`. -/
private theorem eq_smul_single_add (z : Fin (n + 1) → ℝ) :
    z = z 0 • Pi.single 0 1 + insertZeroCLM 0 (fun l => z (Fin.succAbove 0 l)) := by
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · simp [insertZeroCLM_apply]
  · simp [insertZeroCLM_apply]

/-- The closure of the open box is the closed box. -/
private theorem closure_box {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i) :
    closure (univ.pi fun i => Ioo (a i) (b i)) = Icc a b := by
  rw [closure_pi_set, ← pi_univ_Icc]
  congr 1
  funext i
  exact closure_Ioo (hab i).ne

/-- **A Lipschitz chart of the box at a boundary point**: a rigid motion taking `e₀` to the
diagonal of the active faces, and the maximum of linear functions as the graph. -/
private theorem exists_box_chart {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i)
    {p : Fin (n + 1) → ℝ} (hp : p ∈ frontier (univ.pi fun i => Ioo (a i) (b i))) :
    ∃ c : LipschitzChart n, p ∈ c.Z ∧
      (univ.pi fun i => Ioo (a i) (b i)) ∩ c.Z = c.region ∩ c.Z := by
  classical
  have hΩo : IsOpen (univ.pi fun i => Ioo (a i) (b i)) :=
    isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  rw [frontier, hΩo.interior_eq, closure_box hab] at hp
  obtain ⟨hpc, hpΩ⟩ := hp
  -- the active faces and their signs
  set I : Finset (Fin (n + 1)) := Finset.univ.filter fun i => p i = a i ∨ p i = b i with hI_def
  have hI : I.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    exact hpΩ fun i _ => ⟨lt_of_le_of_ne (hpc.1 i) (fun e => h (Finset.mem_univ i) (Or.inl e.symm)),
      lt_of_le_of_ne (hpc.2 i) (fun e => h (Finset.mem_univ i) (Or.inr e))⟩
  set s : Fin (n + 1) → ℝ := fun i => if p i = a i then 1 else -1 with hs_def
  have hs2 : ∀ i, s i * s i = 1 := fun i => by
    simp only [hs_def]
    split_ifs <;> norm_num
  set m : ℝ := (I.card : ℝ) with hm_def
  have hm : 0 < m := Nat.cast_pos.2 hI.card_pos
  set c0 : ℝ := (√m)⁻¹ with hc0_def
  have hc0 : 0 < c0 := inv_pos.2 (Real.sqrt_pos.2 hm)
  set d : Fin (n + 1) → ℝ := fun i => if i ∈ I then c0 * s i else 0 with hd_def
  have hdd : ∀ i, d i * d i = if i ∈ I then c0 * c0 else 0 := fun i => by
    simp only [hd_def]
    split_ifs
    · linear_combination (c0 * c0) * hs2 i
    · ring
  have hd : d ⬝ᵥ d = 1 := by
    rw [dotProduct]
    simp_rw [hdd]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← hm_def, hc0_def,
      ← mul_inv, Real.mul_self_sqrt hm.le, mul_inv_cancel₀ hm.ne']
  obtain ⟨Q, hQ⟩ := exists_orthogonal_mulVec_single 0 hd
  -- the graph function
  set ℓ : Fin (n + 1) → ((Fin n → ℝ) →L[ℝ] ℝ) := fun i =>
    (-(s i / c0)) • ((ContinuousLinearMap.proj i).comp ((rotCLM Q).comp (insertZeroCLM 0)))
    with hℓ_def
  have hℓ : ∀ i x, ℓ i x = -(s i * (Q.1 *ᵥ insertZeroCLM 0 x) i) / c0 := fun i x => by
    simp only [hℓ_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_comp,
      Function.comp_apply, ContinuousLinearMap.proj_apply, rotCLM_apply]
    ring
  set φ : (Fin n → ℝ) → ℝ := fun x => I.sup' hI fun i => ℓ i x with hφ_def
  have hφ : LipschitzWith (∑ i ∈ I, ‖ℓ i‖₊) φ := by
    refine LipschitzWith.of_le_add_mul _ fun x y => Finset.sup'_le hI _ fun i hi => ?_
    have h1 : ℓ i x ≤ ℓ i y + ‖ℓ i‖₊ * dist x y := by
      have := (ℓ i).lipschitzWith.dist_le_mul x y
      rw [Real.dist_eq] at this
      linarith [le_abs_self (ℓ i x - ℓ i y)]
    have h2 : ℓ i y ≤ φ y := Finset.le_sup' (fun i => ℓ i y) hi
    have h3 : (‖ℓ i‖₊ : ℝ) ≤ ((∑ j ∈ I, ‖ℓ j‖₊ : NNReal) : ℝ) :=
      NNReal.coe_le_coe.2 (Finset.single_le_sum (f := fun j => ‖ℓ j‖₊) (fun j _ => zero_le) hi)
    have h4 := mul_le_mul_of_nonneg_right h3 (dist_nonneg (x := x) (y := y))
    linarith
  -- the chart box
  set rr : Fin (n + 1) → ℝ := fun i =>
    if p i = a i ∨ p i = b i then b i - a i else min (p i - a i) (b i - p i) with hrr_def
  set r := Finset.univ.inf' Finset.univ_nonempty rr with hr_def
  have hr : 0 < r := (Finset.lt_inf'_iff _).2 fun i _ => by
    simp only [hrr_def]
    split_ifs with h
    · linarith [hab i]
    · push Not at h
      exact lt_min (sub_pos.2 (lt_of_le_of_ne (hpc.1 i) (Ne.symm h.1)))
        (sub_pos.2 (lt_of_le_of_ne (hpc.2 i) h.2))
  let c : LipschitzChart n := ⟨Q, p, 0, φ, _, hφ, ball p r, isOpen_ball⟩
  -- in the chart box, the box is the cone of the active faces
  have hbox : ∀ y ∈ ball p r,
      (y ∈ univ.pi (fun i => Ioo (a i) (b i)) ↔ ∀ i ∈ I, 0 < s i * (y i - p i)) := by
    intro y hy
    have hyr : ∀ i, |y i - p i| < rr i := fun i => by
      have h2 := (dist_pi_lt_iff hr).1 (show dist y p < r from hy) i
      rw [Real.dist_eq] at h2
      exact h2.trans_le (Finset.inf'_le _ (Finset.mem_univ i))
    constructor
    · intro hyΩ i hi
      have hyi : y i ∈ Ioo (a i) (b i) := hyΩ i (mem_univ i)
      simp only [hs_def]
      by_cases h' : p i = a i
      · rw [ite_eq_left h', h']
        linarith [hyi.1]
      · have hb : p i = b i := ((Finset.mem_filter.1 hi).2).resolve_left h'
        rw [ite_eq_right h', hb]
        linarith [hyi.2]
    · intro hc i _
      have hri := hyr i
      simp only [hrr_def] at hri
      rw [abs_lt] at hri
      by_cases hiI : p i = a i ∨ p i = b i
      · rw [ite_eq_left hiI] at hri
        have hci := hc i (Finset.mem_filter.2 ⟨Finset.mem_univ i, hiI⟩)
        simp only [hs_def] at hci
        by_cases h' : p i = a i
        · rw [ite_eq_left h', one_mul, h'] at hci
          rw [h'] at hri
          exact ⟨by linarith, by linarith⟩
        · have hb : p i = b i := hiI.resolve_left h'
          rw [ite_eq_right h', hb] at hci
          rw [hb] at hri
          exact ⟨by linarith, by linarith⟩
      · rw [ite_eq_right hiI] at hri
        have e1 := min_le_left (p i - a i) (b i - p i)
        have e2 := min_le_right (p i - a i) (b i - p i)
        exact ⟨by linarith, by linarith⟩
  -- the region of the chart is the cone
  have hcone : ∀ y, y ∈ c.region ↔ ∀ i ∈ I, 0 < s i * (y i - p i) := by
    intro y
    set z := Q.1ᵀ *ᵥ (y - p) with hz_def
    have hyz : rigidMotion Q p z = y := c.rigidMotion_transpose y
    have hreg : y ∈ c.region ↔ z ∈ epigraphSet 0 φ := by
      constructor
      · rintro ⟨w, hw, hwy⟩
        rwa [(rigidMotion Q p).injective (hwy.trans hyz.symm)] at hw
      · exact fun hz => ⟨z, hz, hyz⟩
    rw [hreg]
    show φ (fun l => z (Fin.succAbove 0 l)) < z 0 ↔ _
    rw [hφ_def, Finset.sup'_lt_iff]
    have hQz : Q.1 *ᵥ z = z 0 • d + Q.1 *ᵥ insertZeroCLM 0 (fun l => z (Fin.succAbove 0 l)) := by
      conv_lhs => rw [eq_smul_single_add z]
      rw [mulVec_add, mulVec_smul, hQ]
    refine forall₂_congr fun i hi => ?_
    have hyi : y i - p i =
        z 0 * d i + (Q.1 *ᵥ insertZeroCLM 0 (fun l => z (Fin.succAbove 0 l))) i := by
      rw [← hyz, rigidMotion_apply, Pi.add_apply, add_sub_cancel_right, hQz, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
    have hdi : d i = c0 * s i := ite_eq_left hi
    rw [hyi, hℓ, div_lt_iff₀ hc0, hdi]
    have e : s i * (z 0 * (c0 * s i) +
        (Q.1 *ᵥ insertZeroCLM 0 (fun l => z (Fin.succAbove 0 l))) i) =
        z 0 * c0 + s i * (Q.1 *ᵥ insertZeroCLM 0 (fun l => z (Fin.succAbove 0 l))) i := by
      linear_combination (z 0 * c0) * hs2 i
    rw [e]
    constructor <;> intro h <;> linarith
  refine ⟨c, mem_ball_self hr, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hcone y).2 ((hbox y h2).1 h1), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hbox y h2).2 ((hcone y).1 h1), h2⟩

namespace LipschitzDomain

/-- **Finitely many Lipschitz charts of the box `∏ᵢ (aᵢ, bᵢ)` cover its boundary.** -/
theorem exists_box_charts {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i) :
    ∃ (N : ℕ) (c : Fin N → LipschitzChart n),
      (∀ i, (univ.pi fun j => Ioo (a j) (b j)) ∩ (c i).Z = (c i).region ∩ (c i).Z) ∧
      frontier (univ.pi fun j => Ioo (a j) (b j)) ⊆ ⋃ i, (c i).Z := by
  have hK : IsCompact (frontier (univ.pi fun j => Ioo (a j) (b j))) := by
    refine IsCompact.of_isClosed_subset ?_ isClosed_frontier frontier_subset_closure
    rw [closure_box hab]
    exact isCompact_Icc
  choose cp hcp using fun p : frontier (univ.pi fun j => Ioo (a j) (b j)) =>
    exists_box_chart hab p.2
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun p => (cp p).Z) (fun p => (cp p).isOpen_Z)
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, (hcp ⟨p, hp⟩).1⟩
  refine ⟨t.card, fun i => cp (t.equivFin.symm i).1, fun i => (hcp _).2, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
  refine mem_iUnion.2 ⟨t.equivFin ⟨q, hq⟩, ?_⟩
  show p ∈ (cp (t.equivFin.symm (t.equivFin ⟨q, hq⟩)).1).Z
  rw [Equiv.symm_apply_apply]
  exact hpq

/-- **The box `∏ᵢ (aᵢ, bᵢ)` as a Lipschitz domain**, with the charts of `exists_box_charts`. -/
def box (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i) : LipschitzDomain n :=
  ofCharts (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo)
    ((Metric.isBounded_Icc a b).subset fun _ hx =>
      ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩)
    (exists_box_charts hab).choose_spec.choose (exists_box_charts hab).choose_spec.choose_spec.1
    (exists_box_charts hab).choose_spec.choose_spec.2

@[simp]
theorem box_Ω (a b : Fin (n + 1) → ℝ) (hab : ∀ i, a i < b i) :
    (box a b hab).Ω = univ.pi fun i => Ioo (a i) (b i) :=
  rfl

/-- **The boundary flux of the Lipschitz box is the flux of the piecewise-smooth box**, for `V` of
class `C¹` on an open set containing `[a, b]`: both are `∫_Ω div V`. -/
theorem flux_box {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {a b : Fin (n + 1) → ℝ} (hab : ∀ i, a i < b i) {V : Fin (n + 1) → (Fin (n + 1) → ℝ) → F}
    {U : Set (Fin (n + 1) → ℝ)} (hU : IsOpen U) (hK : Icc a b ⊆ U)
    (hV : ∀ j, ContDiffOn ℝ 1 (V j) U) :
    (box a b hab).flux V =
      cubeChainIntegral (PiecewiseSmoothDomain.box a b hab).boundary (fluxForm V) := by
  rw [← (box a b hab).setIntegral_familyDiv hU (by rw [box_Ω, closure_box hab]; exact hK) hV,
    ← (PiecewiseSmoothDomain.box a b hab).setIntegral_familyDiv hU
      (by rw [PiecewiseSmoothDomain.carrier_box]; exact hK) hV,
    PiecewiseSmoothDomain.carrier_box, box_Ω]
  exact setIntegral_congr_set Measure.univ_pi_Ioo_ae_eq_Icc

end LipschitzDomain

end ClassicalAnalysis
