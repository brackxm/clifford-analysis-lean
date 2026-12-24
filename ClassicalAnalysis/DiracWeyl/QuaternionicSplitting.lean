/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicOspRelations
public import ClassicalAnalysis.DiracWeyl.HermitianSplitting

/-!
# The splitting of the quaternionic monogenic system over the symplectic cells

[BDeSELS17, §§4–5]. In a Dirac–Weyl system `S` on `ℝ^{4p}` acting on a complex vector space `M`
(the spinor-valued functions), with `P`, `Q`, `β` of the Witt pair (`wittPair`) and the four
operators `∂_z`, `∂_z†`, `∂_z^J`, `∂_z^{†J}`:

* the degrees: `∂_z`, `∂_z^{†J}` raise and `∂_z†`, `∂_z^J` lower the eigenvalue of `β` by one, so
  `F = ∑ Fʳ` is quaternionic monogenic iff every `Fʳ` is, iff every `Fʳ` is `∂`- and
  `𝕁[∂]`-monogenic (`isQuaternionicMonogenic_sum_iff`,
  `isQuaternionicMonogenic_iff_dirac_twistJ`), and the quaternionic monogenics are kept by `β`;
* the `𝔰𝔩(2)`-triples `(β − p, Q, P)` and `(p − β, P, Q)` (`isSlTwoTriple_spin`,
  `isSlTwoTriple_spin_swap`); a vector `G` with `PG = 0`, `βG = σG` (`IsLowest`) has
  `P Q^{k+1} G = (k + 1)(p − σ − k) Qᵏ G`, and `Qᵏ` is injective on such `G` while `p − σ − i ≠ 0`
  for `i < k`;
* the values in the symplectic cell `S^{s+2k}_s = Qᵏ(ker P ∩ Sˢ)` (`IsCellValued`); when `β` has
  its eigenvalues among `0, …, 2p` (`SpinDegreeBounded`), the cells with `s + k > p` vanish
  (`sympQ_pow_eq_zero_of_lt`), and the mirrored cells `ker Q ∩ S^{2p−s}` are cells
  (`isCellValued_of_sympQ_eq_zero`);
* the Casimir operator `C = QP + ¼(p − β)(p − β + 2)`, equal to `c_σ = ¼(p − σ)(p − σ + 2)` on the
  row `σ` (`casimirSp_sympQ_pow`), and the parts of a vector in the rows `s ± 1`
  (`rowLow`, `rowHigh`), [BDeSELS17, Remark 2];
* **the splitting**: for `F = QᵏG`, `G ∈ ker P ∩ Sˢ`, with `b = −(p − s + 1)⁻¹ ∂_z^J G`,
  `a = ∂_z G − Q b`, `b' = ∂_z† G`, `a' = ∂_z^{†J} G − (p − s + 1)⁻¹ Q b'` (`splitA`, …), all four
  in `ker P` of degrees `s ± 1`:
  `∂_z F = Qᵏ a + Q^{k+1} b`, `∂_z^J F = k Q^{k−1} a + (k − p + s − 1) Qᵏ b`,
  `∂_z^{†J} F = Qᵏ a' + (p − s + 1)⁻¹ Q^{k+1} b'`,
  `∂_z† F = −k Q^{k−1} a' + (1 − k/(p − s + 1)) Qᵏ b'` (`hDirac_cell`, …), so each operator maps
  the cell `S^r_s` into `S^{r±1}_{s−1} ⊕ S^{r±1}_{s+1}`; and `F` is quaternionic monogenic iff
  `a = b = a' = b' = 0` (`isQuaternionicMonogenic_cell_iff`);
* the cell components of the quaternionic monogenics are quaternionic monogenic
  (`isQuaternionicMonogenic_sum_cells_iff`), through the invariance of the kernel under `β` and
  `QP`, whose joint eigenvalues `(s + 2k, k(p − s − k + 1))` separate the cells
  (`mem_of_sum_eigen₂`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## Eigenvectors in an invariant subspace -/

section Eigen

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Joint eigenvectors of two operators, with distinct pairs of eigenvalues, whose sum lies in
a subspace invariant under both, lie in it.** -/
theorem mem_of_sum_eigen₂ (K : Submodule ℂ V) (T₁ T₂ : Module.End ℂ V)
    (h₁ : ∀ x ∈ K, T₁ x ∈ K) (h₂ : ∀ x ∈ K, T₂ x ∈ K) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (μ ν : ι → ℂ) (hμν : ∀ i ∈ s, ∀ j ∈ s, μ i = μ j → ν i = ν j → i = j) (v : ι → V)
    (hv₁ : ∀ i ∈ s, T₁ (v i) = μ i • v i) (hv₂ : ∀ i ∈ s, T₂ (v i) = ν i • v i)
    (h : ∑ i ∈ s, v i ∈ K) : ∀ i ∈ s, v i ∈ K := by
  classical
  have hsum : ∑ i ∈ s, v i = ∑ c ∈ s.image μ, ∑ i ∈ s.filter (fun i => μ i = c), v i :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem μ hi) v).symm
  have hw := mem_of_sum_eigen K T₁ h₁ (s.image μ) id (Set.injOn_id _)
    (fun c => ∑ i ∈ s.filter (fun i => μ i = c), v i)
    (fun c _ => by
      rw [map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hv₁ i (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2, id]) (hsum ▸ h)
  intro i hi
  have hf := mem_of_sum_eigen K T₂ h₂ (s.filter fun j => μ j = μ i) ν
    (fun j hj k hk e => hμν j (Finset.mem_filter.1 hj).1 k (Finset.mem_filter.1 hk).1
      ((Finset.mem_filter.1 hj).2.trans (Finset.mem_filter.1 hk).2.symm) e) v
    (fun j hj => hv₂ j (Finset.mem_filter.1 hj).1) (hw (μ i) (Finset.mem_image_of_mem μ hi))
  exact hf i (Finset.mem_filter.2 ⟨hi, rfl⟩)

end Eigen

/-- **The Casimir value `c_σ = ¼(p − σ)(p − σ + 2)`** of the row `σ` of the symplectic cells. -/
def spCasimirValue (p : ℕ) (σ : ℂ) : ℂ := ((p : ℂ) - σ) * ((p : ℂ) - σ + 2) / 4

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {p : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (p + p + (p + p)))

/-! ## Commutators applied -/

private theorem apply_of_comm {a b c : Module.End ℂ M} (h : a * b - b * a = c) (x : M) :
    a (b x) = b (a x) + c x := by
  have := LinearMap.congr_fun h x
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at this
  rw [← this]; abel

private theorem apply_of_comm_zero {a b : Module.End ℂ M} (h : a * b - b * a = 0) (x : M) :
    a (b x) = b (a x) := by
  rw [apply_of_comm h, LinearMap.zero_apply, add_zero]

/-- `Q ∂_z = ∂_z Q`. -/
private theorem sympQ_hDirac_apply (x : M) :
    S.wittPair.sympQ (S.hDirac x) = S.hDirac (S.wittPair.sympQ x) :=
  apply_of_comm_zero S.sympQ_comm_hDirac x

/-- `P ∂_z = ∂_z P − ∂_z^J`. -/
private theorem sympP_hDirac_apply (x : M) :
    S.wittPair.sympP (S.hDirac x) = S.hDirac (S.wittPair.sympP x) - S.twistHDirac (twistJ p) x := by
  rw [apply_of_comm S.sympP_comm_hDirac, LinearMap.neg_apply, ← sub_eq_add_neg]

/-- `P ∂_z^J = ∂_z^J P`. -/
private theorem sympP_twistHDirac_apply (x : M) :
    S.wittPair.sympP (S.twistHDirac (twistJ p) x) =
      S.twistHDirac (twistJ p) (S.wittPair.sympP x) :=
  apply_of_comm_zero S.sympP_comm_twistHDirac x

/-- `Q ∂_z^J = ∂_z^J Q − ∂_z`. -/
private theorem sympQ_twistHDirac_apply (x : M) :
    S.wittPair.sympQ (S.twistHDirac (twistJ p) x) =
      S.twistHDirac (twistJ p) (S.wittPair.sympQ x) - S.hDirac x := by
  rw [apply_of_comm S.sympQ_comm_twistHDirac, LinearMap.neg_apply, ← sub_eq_add_neg]

/-- `P ∂_z† = ∂_z† P`. -/
private theorem sympP_hDiracDagger_apply (x : M) :
    S.wittPair.sympP (S.hDiracDagger x) = S.hDiracDagger (S.wittPair.sympP x) :=
  apply_of_comm_zero S.sympP_comm_hDiracDagger x

/-- `Q ∂_z† = ∂_z† Q + ∂_z^{†J}`. -/
private theorem sympQ_hDiracDagger_apply (x : M) :
    S.wittPair.sympQ (S.hDiracDagger x) =
      S.hDiracDagger (S.wittPair.sympQ x) + S.twistHDiracDagger (twistJ p) x :=
  apply_of_comm S.sympQ_comm_hDiracDagger x

/-- `Q ∂_z^{†J} = ∂_z^{†J} Q`. -/
private theorem sympQ_twistHDiracDagger_apply (x : M) :
    S.wittPair.sympQ (S.twistHDiracDagger (twistJ p) x) =
      S.twistHDiracDagger (twistJ p) (S.wittPair.sympQ x) :=
  apply_of_comm_zero S.sympQ_comm_twistHDiracDagger x

/-- `P ∂_z^{†J} = ∂_z^{†J} P + ∂_z†`. -/
private theorem sympP_twistHDiracDagger_apply (x : M) :
    S.wittPair.sympP (S.twistHDiracDagger (twistJ p) x) =
      S.twistHDiracDagger (twistJ p) (S.wittPair.sympP x) + S.hDiracDagger x :=
  apply_of_comm S.sympP_comm_twistHDiracDagger x

/-! ## The degrees of the four operators -/

/-- `∂_z^J` lowers the spinor degree by one. -/
private theorem spinEuler_twistHDirac_apply_of_eigen {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.spinEuler (S.twistHDirac (twistJ p) F) = (c - 1) • S.twistHDirac (twistJ p) F := by
  rw [apply_of_comm S.spinEuler_comm_twistHDirac, h, map_smul, LinearMap.neg_apply]
  module

/-- `∂_z^{†J}` raises the spinor degree by one. -/
private theorem spinEuler_twistHDiracDagger_apply_of_eigen {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.spinEuler (S.twistHDiracDagger (twistJ p) F) =
      (c + 1) • S.twistHDiracDagger (twistJ p) F := by
  rw [apply_of_comm S.spinEuler_comm_twistHDiracDagger, h, map_smul]
  module

private theorem eq_zero_of_add_of_eigen {A B : M} {c : ℂ} (hA : S.spinEuler A = (c + 1) • A)
    (hB : S.spinEuler B = (c - 1) • B) (h : A + B = 0) : A = 0 ∧ B = 0 := by
  have hB' : B = -A := eq_neg_of_add_eq_zero_right h
  have h2 := congrArg S.spinEuler h
  rw [map_add, hA, hB, hB', map_zero, smul_neg, ← sub_eq_add_neg, ← sub_smul] at h2
  have hA0 : A = 0 := by
    have : (2 : ℂ) • A = 0 := by rw [← h2]; congr 1; ring
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  exact ⟨hA0, by rw [hB', hA0, neg_zero]⟩

/-- **`𝕁[∂]F = 0` iff `∂_z^J F = 0 = ∂_z^{†J} F`** for `F` of one spinor degree, as `∂F = 0` iff
`∂_z F = 0 = ∂_z† F` (`dirac_smul_eq_zero_iff_of_spinEuler`). -/
theorem twistDirac_twistJ_eq_zero_iff_of_eigen {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.twistDirac (twistJ p) F = 0 ↔
      S.twistHDirac (twistJ p) F = 0 ∧ S.twistHDiracDagger (twistJ p) F = 0 := by
  rw [S.quaternionic_dirac_eq.2.2.1, LinearMap.smul_apply, smul_eq_zero, LinearMap.sub_apply,
    sub_eq_add_neg]
  simp only [two_ne_zero, false_or]
  constructor
  · intro h0
    have := S.eq_zero_of_add_of_eigen (S.spinEuler_twistHDiracDagger_apply_of_eigen h)
      (by rw [map_neg, S.spinEuler_twistHDirac_apply_of_eigen h, smul_neg]) h0
    exact ⟨neg_eq_zero.1 this.2, this.1⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2, neg_zero, add_zero]

/-- `∂F = 0` iff `∂_z F = 0 = ∂_z† F`, for `F` of one spinor degree. -/
theorem dirac_eq_zero_iff_of_eigen {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.dirac F = 0 ↔ S.hDirac F = 0 ∧ S.hDiracDagger F = 0 := by
  have := S.dirac_smul_eq_zero_iff_of_spinEuler (V := M) (F := F) (r := c) h
  simpa only [Module.End.smul_def] using this

/-- `F` is quaternionic monogenic iff `∂_z F`, `∂_z† F`, `∂_z^J F`, `∂_z^{†J} F` vanish. -/
private theorem isQuaternionicMonogenic_iff_apply (F : M) :
    S.IsQuaternionicMonogenic F ↔
      S.hDirac F = 0 ∧ S.hDiracDagger F = 0 ∧ S.twistHDirac (twistJ p) F = 0 ∧
        S.twistHDiracDagger (twistJ p) F = 0 := by
  rw [isQuaternionicMonogenic_iff]
  simp only [Module.End.smul_def]

/-- **[BDeSELS17, Proposition 4] (i) ⇔ (iii)**, for one degree: `F` of one spinor degree is
quaternionic monogenic iff it is `∂`- and `𝕁[∂]`-monogenic. -/
theorem isQuaternionicMonogenic_iff_dirac_twistJ {F : M} {c : ℂ} (h : S.spinEuler F = c • F) :
    S.IsQuaternionicMonogenic F ↔ S.dirac F = 0 ∧ S.twistDirac (twistJ p) F = 0 := by
  rw [isQuaternionicMonogenic_iff_apply, S.dirac_eq_zero_iff_of_eigen h,
    S.twistDirac_twistJ_eq_zero_iff_of_eigen h]
  tauto

/-- **[BDeSELS17, Proposition 4] (i) ⇔ (ii)**: `F = ∑ Fʳ`, `Fʳ` of spinor degree `r`, is
quaternionic monogenic iff every `Fʳ` is. -/
theorem isQuaternionicMonogenic_sum_iff (F : ℕ → M) (N : ℕ)
    (hF : ∀ r ∈ range N, S.spinEuler (F r) = (r : ℂ) • F r) :
    S.IsQuaternionicMonogenic (∑ r ∈ range N, F r) ↔
      ∀ r ∈ range N, S.IsQuaternionicMonogenic (F r) := by
  have key : ∀ (T : Module.End ℂ M) (d : ℂ),
      (∀ r ∈ range N, S.spinEuler (T (F r)) = ((r : ℂ) + d) • T (F r)) →
      (T (∑ r ∈ range N, F r) = 0 ↔ ∀ r ∈ range N, T (F r) = 0) := fun T d hT => by
    rw [map_sum]
    exact ⟨fun h => eq_zero_of_sum_eigen S.spinEuler _ (fun r : ℕ => (r : ℂ) + d)
      (fun a _ b _ hab => by exact_mod_cast add_right_cancel hab) _ hT h,
      fun h => Finset.sum_eq_zero h⟩
  simp only [isQuaternionicMonogenic_iff_apply]
  rw [key _ 1 fun r hr => S.spinEuler_hDirac_apply_of_eigen (hF r hr),
    key _ (-1) fun r hr => by
      rw [S.spinEuler_hDiracDagger_apply_of_eigen (hF r hr), sub_eq_add_neg],
    key _ (-1) fun r hr => by
      rw [S.spinEuler_twistHDirac_apply_of_eigen (hF r hr), sub_eq_add_neg],
    key _ 1 fun r hr => S.spinEuler_twistHDiracDagger_apply_of_eigen (hF r hr)]
  exact ⟨fun ⟨a, b, c, d⟩ r hr => ⟨a r hr, b r hr, c r hr, d r hr⟩,
    fun h => ⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2.1, fun r hr => (h r hr).2.2.1,
      fun r hr => (h r hr).2.2.2⟩⟩

/-- **The quaternionic monogenics are kept by `β`**: each of the four operators shifts `β` by a
constant. -/
theorem IsQuaternionicMonogenic.spinEuler {F : M} (hF : S.IsQuaternionicMonogenic F) :
    S.IsQuaternionicMonogenic (S.spinEuler F) := by
  rw [isQuaternionicMonogenic_iff_apply] at hF ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := LinearMap.congr_fun S.spinEuler_mul_hDirac F
    simp only [mul_apply_eq_comp, LinearMap.add_apply, h1, map_zero] at this
    simpa only [add_zero] using this.symm
  · have := LinearMap.congr_fun S.spinEuler_mul_hDiracDagger F
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, h2, map_zero] at this
    simpa only [sub_zero] using this.symm
  · have e := apply_of_comm S.spinEuler_comm_twistHDirac F
    rw [h3, map_zero, LinearMap.neg_apply, h3, neg_zero, add_zero] at e
    exact e.symm
  · have e := apply_of_comm S.spinEuler_comm_twistHDiracDagger F
    rw [h4, map_zero, add_zero] at e
    exact e.symm

/-- **The quaternionic monogenic elements**, a subspace. -/
def quatMonSub : Submodule ℂ M :=
  LinearMap.ker S.hDirac ⊓ LinearMap.ker S.hDiracDagger ⊓
    LinearMap.ker (S.twistHDirac (twistJ p)) ⊓ LinearMap.ker (S.twistHDiracDagger (twistJ p))

private theorem mem_quatMonSub {F : M} : F ∈ S.quatMonSub ↔ S.IsQuaternionicMonogenic F := by
  rw [isQuaternionicMonogenic_iff_apply]
  simp only [quatMonSub, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

/-! ## The `𝔰𝔩(2)` of `β − p`, `Q`, `P` -/

/-- **`(β − p, Q, P)` is an `𝔰𝔩(2)`-triple** ([BDeSELS14, Lemma 1]). -/
theorem isSlTwoTriple_spin :
    IsSlTwoTriple (S.spinEuler - (p : ℂ) • 1) S.wittPair.sympQ S.wittPair.sympP := by
  have e : S.wittPair.spinEuler = S.spinEuler := rfl
  have h1 := S.wittPair.sympQ_comm_spinEuler
  have h2 := S.wittPair.sympP_comm_spinEuler
  have h3 := S.wittPair.sympP_comm_sympQ
  rw [e] at h1 h2 h3
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · have h := LinearMap.congr_fun h1 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at h ⊢
    linear_combination (norm := module) -h
  · have h := LinearMap.congr_fun h2 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at h ⊢
    linear_combination (norm := module) -h
  · have h := LinearMap.congr_fun h3 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h ⊢
    linear_combination (norm := module) -h

/-- **`(p − β, P, Q)` is an `𝔰𝔩(2)`-triple**, the mirror. -/
theorem isSlTwoTriple_spin_swap :
    IsSlTwoTriple ((p : ℂ) • 1 - S.spinEuler) S.wittPair.sympP S.wittPair.sympQ := by
  have e : S.wittPair.spinEuler = S.spinEuler := rfl
  have h1 := S.wittPair.sympQ_comm_spinEuler
  have h2 := S.wittPair.sympP_comm_spinEuler
  have h3 := S.wittPair.sympP_comm_sympQ
  rw [e] at h1 h2 h3
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, h3⟩
  · have h := LinearMap.congr_fun h2 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at h ⊢
    linear_combination (norm := module) h
  · have h := LinearMap.congr_fun h1 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at h ⊢
    linear_combination (norm := module) h

/-- **The vectors of `ker P` of spinor degree `σ`**: `PG = 0`, `βG = σG`. -/
def IsLowest (σ : ℂ) (G : M) : Prop := S.wittPair.sympP G = 0 ∧ S.spinEuler G = σ • G

private theorem spin_H_apply {σ : ℂ} {G : M} (h : S.spinEuler G = σ • G) :
    (S.spinEuler - (p : ℂ) • 1) G = (σ - p) • G := by
  rw [LinearMap.sub_apply, h, LinearMap.smul_apply, one_apply_eq_self, sub_smul]

/-- `β Qᵏ G = (σ + 2k) Qᵏ G`. -/
private theorem spinEuler_sympQ_pow {σ : ℂ} {G : M} (h : S.spinEuler G = σ • G) (k : ℕ) :
    S.spinEuler ((S.wittPair.sympQ ^ k) G) = (σ + 2 * k) • (S.wittPair.sympQ ^ k) G := by
  have := S.isSlTwoTriple_spin.H_X_pow (S.spin_H_apply h) k
  rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_iff_eq_add] at this
  rw [this]; module

/-- **`P Q^{k+1} G = (k + 1)(p − σ − k) Qᵏ G`** for `G ∈ ker P` of degree `σ`
([BDeSELS14, Lemma 5, Corollary 1]). -/
private theorem sympP_sympQ_pow_succ {σ : ℂ} {G : M} (hG : S.IsLowest σ G) (k : ℕ) :
    S.wittPair.sympP ((S.wittPair.sympQ ^ (k + 1)) G) =
      (((k : ℂ) + 1) * ((p : ℂ) - σ - k)) • (S.wittPair.sympQ ^ k) G := by
  rw [S.isSlTwoTriple_spin.Y_X_pow_succ (S.spin_H_apply hG.2) hG.1 k]
  congr 1; ring

/-- `QP Qᵏ G = k(p − σ − k + 1) Qᵏ G`. -/
private theorem sympQ_sympP_sympQ_pow {σ : ℂ} {G : M} (hG : S.IsLowest σ G) (k : ℕ) :
    S.wittPair.sympQ (S.wittPair.sympP ((S.wittPair.sympQ ^ k) G)) =
      ((k : ℂ) * ((p : ℂ) - σ - k + 1)) • (S.wittPair.sympQ ^ k) G := by
  cases k with
  | zero => simp [hG.1]
  | succ k =>
    rw [S.sympP_sympQ_pow_succ hG, map_smul, ← mul_apply_eq_comp, ← pow_succ']
    congr 1; push_cast; ring

/-- `Pᵏ Qᵏ G = ∏_{i<k} (i + 1)(p − σ − i) G`. -/
theorem sympP_pow_sympQ_pow {σ : ℂ} {G : M} (hG : S.IsLowest σ G) (k : ℕ) :
    (S.wittPair.sympP ^ k) ((S.wittPair.sympQ ^ k) G) =
      (∏ i ∈ range k, (((i : ℂ) + 1) * ((p : ℂ) - σ - i))) • G := by
  have := S.isSlTwoTriple_spin.Y_pow_X_pow_add (S.spin_H_apply hG.2) hG.1 k 0
  simp only [zero_add, pow_zero, one_apply_eq_self] at this
  rw [this]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  ring

/-- **`Qᵏ` is injective on `ker P ∩ S^σ`** while `p − σ − i ≠ 0` for `i < k`. -/
private theorem eq_zero_of_sympQ_pow_eq_zero {σ : ℂ} {G : M} (hG : S.IsLowest σ G) {k : ℕ}
    (hσ : ∀ i < k, (p : ℂ) - σ - i ≠ 0) (h : (S.wittPair.sympQ ^ k) G = 0) : G = 0 := by
  have e := S.sympP_pow_sympQ_pow hG k
  rw [h, map_zero] at e
  exact (smul_eq_zero.1 e.symm).resolve_left
    (prod_ne_zero_iff.2 fun i hi => mul_ne_zero (Nat.cast_add_one_ne_zero i) (hσ i (mem_range.1 hi)))

/-! ## Spinor degrees `0, …, 2p` -/

/-- **The spinor degrees are `0, …, 2p`**: an eigenvector of `β` of another eigenvalue vanishes
(true for the spinor space and its function spaces, `β = ∑ 𝔣ⱼ†𝔣ⱼ` counting the factors `𝔣ⱼ†`). -/
def SpinDegreeBounded : Prop :=
  ∀ (c : ℂ) (F : M), S.spinEuler F = c • F → (∀ r : ℕ, r ≤ p + p → c ≠ r) → F = 0

private theorem eq_zero_of_spinEuler_eq_neg_one (hB : S.SpinDegreeBounded) {F : M}
    (h : S.spinEuler F = (-1 : ℂ) • F) : F = 0 :=
  hB _ F h fun r _ e => by
    have := congrArg Complex.re e
    simp only [Complex.neg_re, Complex.one_re, Complex.natCast_re] at this
    have : (0 : ℝ) ≤ r := r.cast_nonneg
    linarith

private theorem eq_zero_of_spinEuler_eq_of_lt (hB : S.SpinDegreeBounded) {c : ℕ} (hc : p + p < c)
    {F : M} (h : S.spinEuler F = (c : ℂ) • F) : F = 0 :=
  hB _ F h fun r hr e => by
    have : c = r := by exact_mod_cast e
    omega

private theorem descent {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ}
    (hw : H w = c • w) (hy : Y w = 0) {k : ℕ} (hc : ∀ j, k ≤ j → c + j ≠ 0) (N : ℕ)
    (htop : (X ^ (k + N)) w = 0) : (X ^ k) w = 0 := by
  induction N with
  | zero => simpa using htop
  | succ N ih =>
    refine ih ?_
    have e := h.Y_X_pow_succ hw hy (k + N)
    rw [← add_assoc] at htop
    rw [htop, map_zero] at e
    exact (smul_eq_zero.1 e.symm).resolve_left
      (neg_ne_zero.2 (mul_ne_zero (Nat.cast_add_one_ne_zero _) (hc _ (by omega))))

/-- **The cells `S^{s+2k}_s` with `s + k > p` vanish**: `Qᵏ G = 0` for `G ∈ ker P ∩ Sˢ`. -/
theorem sympQ_pow_eq_zero_of_lt (hB : S.SpinDegreeBounded) {s : ℕ} {G : M}
    (hG : S.IsLowest s G) {k : ℕ} (h : p < s + k) : (S.wittPair.sympQ ^ k) G = 0 := by
  refine descent S.isSlTwoTriple_spin (S.spin_H_apply hG.2) hG.1
    (fun j hj e => ?_) (p + p + 1) ?_
  · have h1 : ((s + j : ℕ) : ℂ) = p := by push_cast; linear_combination e
    have h2 : s + j = p := by exact_mod_cast h1
    omega
  · refine S.eq_zero_of_spinEuler_eq_of_lt hB (c := s + 2 * (k + (p + p + 1))) (by omega) ?_
    rw [S.spinEuler_sympQ_pow hG.2]
    push_cast; ring_nf

/-- `ker P ∩ Sˢ = 0` for `s > p`. -/
private theorem lowest_eq_zero_of_lt (hB : S.SpinDegreeBounded) {s : ℕ} {G : M} (hG : S.IsLowest s G)
    (h : p < s) : G = 0 := by
  simpa using S.sympQ_pow_eq_zero_of_lt hB hG (k := 0) (by omega)

/-- **The mirrored vanishing**: `Pᵏ w = 0` for `w ∈ ker Q ∩ Sᵗ`, `t < p + k`. -/
private theorem sympP_pow_eq_zero_of_lt (hB : S.SpinDegreeBounded) {t : ℕ} {w : M}
    (hQ : S.wittPair.sympQ w = 0) (hw : S.spinEuler w = (t : ℂ) • w) {k : ℕ} (h : t < p + k) :
    (S.wittPair.sympP ^ k) w = 0 := by
  have hH : ((p : ℂ) • 1 - S.spinEuler) w = ((p : ℂ) - t) • w := by
    rw [LinearMap.sub_apply, hw, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
  refine descent S.isSlTwoTriple_spin_swap hH hQ (fun j hj e => ?_) (p + p + 1) ?_
  · have h1 : ((p + j : ℕ) : ℂ) = t := by push_cast; linear_combination e
    have h2 : p + j = t := by exact_mod_cast h1
    omega
  · have hd := S.isSlTwoTriple_spin_swap.H_X_pow hH (k + (p + p + 1))
    rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hd
    set x := (S.wittPair.sympP ^ (k + (p + p + 1))) w with hx
    have hneg : S.spinEuler x = ((t : ℂ) - 2 * ((k + (p + p + 1) : ℕ) : ℂ)) • x := by
      rw [sub_eq_iff_eq_add] at hd
      rw [show S.spinEuler x = (p : ℂ) • x -
          ((p : ℂ) - t + 2 * ((k + (p + p + 1) : ℕ) : ℂ)) • x by rw [hd]; abel]
      module
    refine hB _ x hneg fun r _ e => ?_
    have := congrArg Complex.re e
    simp only [Complex.sub_re, Complex.natCast_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_im, zero_mul, sub_zero] at this
    have h1 : (t : ℝ) < 2 * ((k + (p + p + 1) : ℕ) : ℝ) := by
      have : t < 2 * (k + (p + p + 1)) := by omega
      exact_mod_cast this
    have : (0 : ℝ) ≤ r := r.cast_nonneg
    linarith

/-! ## The symplectic cells -/

/-- **Values in the symplectic cell `S^{s+2k}_s = Qᵏ(ker P ∩ Sˢ)`**. -/
def IsCellValued (s k : ℕ) (F : M) : Prop := ∃ G, S.IsLowest s G ∧ F = (S.wittPair.sympQ ^ k) G

/-- **The mirrored cells are cells**: `ker Q ∩ S^{2p−s} = S^{2p−s}_s = Q^{p−s}(ker P ∩ Sˢ)`. -/
theorem isCellValued_of_sympQ_eq_zero (hB : S.SpinDegreeBounded) {s : ℕ} (hs : s ≤ p) {F : M}
    (hQ : S.wittPair.sympQ F = 0) (hF : S.spinEuler F = ((p + p - s : ℕ) : ℂ) • F) :
    S.IsCellValued s (p - s) F := by
  have hH : ((p : ℂ) • 1 - S.spinEuler) F = ((s : ℂ) - p) • F := by
    rw [LinearMap.sub_apply, hF, LinearMap.smul_apply, one_apply_eq_self, ← sub_smul]
    congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e := S.isSlTwoTriple_spin_swap.Y_pow_X_pow_add hH hQ (p - s) 0
  simp only [zero_add, pow_zero, one_apply_eq_self] at e
  set κ : ℂ := ∏ i ∈ range (p - s), -(((i : ℂ) + 1) * ((s : ℂ) - p + i)) with hκ
  have hκ0 : κ ≠ 0 := prod_ne_zero_iff.2 fun i hi => neg_ne_zero.2 (mul_ne_zero
    (Nat.cast_add_one_ne_zero i) (by
      have hi' := mem_range.1 hi
      have h1 : ((s + i : ℕ) : ℂ) ≠ p := by exact_mod_cast (show s + i ≠ p by omega)
      intro h0; apply h1; push_cast; linear_combination h0))
  have hdeg := S.isSlTwoTriple_spin_swap.H_X_pow hH (p - s)
  refine ⟨κ⁻¹ • (S.wittPair.sympP ^ (p - s)) F, ⟨?_, ?_⟩, ?_⟩
  · rw [map_smul, ← mul_apply_eq_comp, ← pow_succ',
      S.sympP_pow_eq_zero_of_lt hB hQ hF (by omega), smul_zero]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_eq_iff_eq_add] at hdeg
    have hy : S.spinEuler ((S.wittPair.sympP ^ (p - s)) F) =
        (s : ℂ) • (S.wittPair.sympP ^ (p - s)) F := by
      rw [show S.spinEuler ((S.wittPair.sympP ^ (p - s)) F) =
        (p : ℂ) • (S.wittPair.sympP ^ (p - s)) F - ((s : ℂ) - p + 2 * ((p - s : ℕ) : ℂ)) •
          (S.wittPair.sympP ^ (p - s)) F by rw [hdeg]; abel]
      rw [Nat.cast_sub hs]
      module
    rw [map_smul, hy, smul_comm]
  · rw [map_smul, e, smul_smul, inv_mul_cancel₀ hκ0, one_smul]

/-! ## The Casimir operator and the rows -/

/-- **The Casimir operator** `C = QP + ¼(p − β)(p − β + 2)` ([BDeSELS14, §4.4]). -/
def casimirSp : Module.End ℂ M :=
  S.wittPair.sympQ * S.wittPair.sympP +
    (1 / 4 : ℂ) • (((p : ℂ) • 1 - S.spinEuler) * ((p : ℂ) • 1 - S.spinEuler + (2 : ℂ) • 1))

/-- **`C = c_σ` on the row `σ`**: on every `Qᵏ G`, `G ∈ ker P ∩ S^σ`. -/
theorem casimirSp_sympQ_pow {σ : ℂ} {G : M} (hG : S.IsLowest σ G) (k : ℕ) :
    S.casimirSp ((S.wittPair.sympQ ^ k) G) = spCasimirValue p σ • (S.wittPair.sympQ ^ k) G := by
  have hβ := S.spinEuler_sympQ_pow hG.2 k
  simp only [casimirSp, LinearMap.add_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    LinearMap.sub_apply, one_apply_eq_self, S.sympQ_sympP_sympQ_pow hG,
    hβ, map_sub, map_add, map_smul, spCasimirValue]
  module

/-- **The part in the row `s − 1`** of a vector with parts in the rows `s ± 1` ([BDeSELS17,
Remark 2]): `(p − s + 1)⁻¹ (C − c_{s+1})`. -/
def rowLow (s : ℕ) : Module.End ℂ M :=
  ((p : ℂ) - s + 1)⁻¹ • (S.casimirSp - spCasimirValue p ((s : ℂ) + 1) • 1)

/-- **The part in the row `s + 1`**, `1 − rowLow s`. -/
def rowHigh (s : ℕ) : Module.End ℂ M := 1 - S.rowLow s

private theorem cval_ne_zero {s : ℕ} (hs : s ≤ p) : (p : ℂ) - s + 1 ≠ 0 := by
  have h1 : ((p + 1 : ℕ) : ℂ) ≠ s := by exact_mod_cast (show p + 1 ≠ s by omega)
  intro h0; apply h1; push_cast; linear_combination h0

private theorem rowLow_add {s : ℕ} (hs : s ≤ p) {A B : M}
    (hA : S.casimirSp A = spCasimirValue p ((s : ℂ) + 1) • A)
    (hB : S.casimirSp B = spCasimirValue p ((s : ℂ) - 1) • B) : S.rowLow s (A + B) = B := by
  simp only [rowLow, LinearMap.smul_apply, LinearMap.sub_apply, map_add, hA, hB,
    one_apply_eq_self]
  rw [sub_self, smul_zero, zero_add, ← sub_smul, smul_smul,
    show spCasimirValue p ((s : ℂ) - 1) - spCasimirValue p ((s : ℂ) + 1) = (p : ℂ) - s + 1 by
      simp only [spCasimirValue]; ring, inv_mul_cancel₀ (cval_ne_zero hs), one_smul]

private theorem rowHigh_add {s : ℕ} (hs : s ≤ p) {A B : M}
    (hA : S.casimirSp A = spCasimirValue p ((s : ℂ) + 1) • A)
    (hB : S.casimirSp B = spCasimirValue p ((s : ℂ) - 1) • B) : S.rowHigh s (A + B) = A := by
  rw [rowHigh, LinearMap.sub_apply, one_apply_eq_self, S.rowLow_add hs hA hB, add_sub_cancel_right]

private theorem rowLow_add_rowHigh (s : ℕ) (X : M) : S.rowLow s X + S.rowHigh s X = X := by
  rw [rowHigh, LinearMap.sub_apply, one_apply_eq_self, add_sub_cancel]

private theorem eq_zero_iff_rowLow_rowHigh (s : ℕ) (X : M) :
    X = 0 ↔ S.rowLow s X = 0 ∧ S.rowHigh s X = 0 := by
  refine ⟨fun h => by simp [h], fun ⟨h1, h2⟩ => ?_⟩
  rw [← S.rowLow_add_rowHigh s X, h1, h2, add_zero]

/-! ## The four operators on a cell -/

/-- `b = −(p − s + 1)⁻¹ ∂_z^J G`, the part of `∂_z G` in the row `s − 1` before `Q`. -/
def splitB (s : ℕ) (G : M) : M := (-((p : ℂ) - s + 1)⁻¹) • S.twistHDirac (twistJ p) G

/-- `a = ∂_z G − Q b`, the part of `∂_z G` in the row `s + 1`. -/
def splitA (s : ℕ) (G : M) : M := S.hDirac G - S.wittPair.sympQ (S.splitB s G)

/-- `b' = ∂_z† G`. -/
def splitBd (G : M) : M := S.hDiracDagger G

/-- `a' = ∂_z^{†J} G − (p − s + 1)⁻¹ Q b'`, the part of `∂_z^{†J} G` in the row `s + 1`. -/
def splitAd (s : ℕ) (G : M) : M :=
  S.twistHDiracDagger (twistJ p) G - ((p : ℂ) - s + 1)⁻¹ • S.wittPair.sympQ (S.splitBd G)

section Split

variable {s : ℕ} {G : M}

private theorem sympP_sympQ_lowest {σ : ℂ} {x : M} (hx : S.IsLowest σ x) :
    S.wittPair.sympP (S.wittPair.sympQ x) = ((p : ℂ) - σ) • x := by
  have := S.sympP_sympQ_pow_succ hx 0
  simpa using this

theorem isLowest_splitB (hG : S.IsLowest s G) : S.IsLowest ((s : ℂ) - 1) (S.splitB s G) := by
  refine ⟨?_, ?_⟩
  · rw [splitB, map_smul, S.sympP_twistHDirac_apply, hG.1, map_zero, smul_zero]
  · rw [splitB, map_smul, S.spinEuler_twistHDirac_apply_of_eigen hG.2, smul_comm]

theorem isLowest_splitA (hs : s ≤ p) (hG : S.IsLowest s G) :
    S.IsLowest ((s : ℂ) + 1) (S.splitA s G) := by
  have hb := S.isLowest_splitB hG
  refine ⟨?_, ?_⟩
  · rw [splitA, map_sub, S.sympP_hDirac_apply, hG.1, map_zero, zero_sub,
      S.sympP_sympQ_lowest hb, splitB, smul_smul]
    rw [show ((p : ℂ) - ((s : ℂ) - 1)) * -((p : ℂ) - s + 1)⁻¹ = -1 by
      field_simp [cval_ne_zero hs]; ring]
    rw [neg_one_smul, sub_neg_eq_add, neg_add_cancel]
  · have hq := S.spinEuler_sympQ_pow hb.2 1
    rw [pow_one] at hq
    rw [splitA, map_sub, S.spinEuler_hDirac_apply_of_eigen hG.2, hq, smul_sub]
    congr 1; congr 1; push_cast; ring

theorem isLowest_splitBd (hG : S.IsLowest s G) : S.IsLowest ((s : ℂ) - 1) (S.splitBd G) :=
  ⟨by rw [splitBd, S.sympP_hDiracDagger_apply, hG.1, map_zero],
    S.spinEuler_hDiracDagger_apply_of_eigen hG.2⟩

theorem isLowest_splitAd (hs : s ≤ p) (hG : S.IsLowest s G) :
    S.IsLowest ((s : ℂ) + 1) (S.splitAd s G) := by
  have hb := S.isLowest_splitBd hG
  refine ⟨?_, ?_⟩
  · rw [splitAd, map_sub, map_smul, S.sympP_twistHDiracDagger_apply, hG.1, map_zero, zero_add,
      S.sympP_sympQ_lowest hb, smul_smul]
    rw [show ((p : ℂ) - s + 1)⁻¹ * ((p : ℂ) - ((s : ℂ) - 1)) = 1 by
      field_simp [cval_ne_zero hs]; ring, one_smul, splitBd, sub_self]
  · have hq := S.spinEuler_sympQ_pow hb.2 1
    rw [pow_one] at hq
    rw [splitAd, map_sub, map_smul, S.spinEuler_twistHDiracDagger_apply_of_eigen hG.2, hq,
      smul_comm, smul_sub]
    congr 1; congr 1; push_cast; ring

/-- `∂_z Qᵏ = Qᵏ ∂_z`. -/
private theorem hDirac_sympQ_pow (k : ℕ) (x : M) :
    S.hDirac ((S.wittPair.sympQ ^ k) x) = (S.wittPair.sympQ ^ k) (S.hDirac x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← S.sympQ_hDirac_apply, ih]

/-- `∂_z^{†J} Qᵏ = Qᵏ ∂_z^{†J}`. -/
private theorem twistHDiracDagger_sympQ_pow (k : ℕ) (x : M) :
    S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) x) =
      (S.wittPair.sympQ ^ k) (S.twistHDiracDagger (twistJ p) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ← S.sympQ_twistHDiracDagger_apply, ih]

private theorem sympQ_sympQ_pow (n : ℕ) (y : M) :
    S.wittPair.sympQ ((S.wittPair.sympQ ^ n) y) = (S.wittPair.sympQ ^ (n + 1)) y := by
  rw [pow_succ', mul_apply_eq_comp]

/-- `∂_z^J Q^{k+1} = Q^{k+1} ∂_z^J + (k + 1) Qᵏ ∂_z`. -/
private theorem twistHDirac_sympQ_pow_succ (k : ℕ) (x : M) :
    S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ (k + 1)) x) =
      (S.wittPair.sympQ ^ (k + 1)) (S.twistHDirac (twistJ p) x) +
        ((k : ℂ) + 1) • (S.wittPair.sympQ ^ k) (S.hDirac x) := by
  have step : ∀ y, S.twistHDirac (twistJ p) (S.wittPair.sympQ y) =
      S.wittPair.sympQ (S.twistHDirac (twistJ p) y) + S.hDirac y := fun y => by
    rw [S.sympQ_twistHDirac_apply]; abel
  induction k with
  | zero => simp only [pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, zero_add, one_smul,
      step]
  | succ k ih =>
    rw [← S.sympQ_sympQ_pow (k + 1), step, ih, map_add, map_smul, S.hDirac_sympQ_pow,
      S.sympQ_sympQ_pow, S.sympQ_sympQ_pow]
    push_cast
    module

/-- `∂_z† Q^{k+1} = Q^{k+1} ∂_z† − (k + 1) Qᵏ ∂_z^{†J}`. -/
private theorem hDiracDagger_sympQ_pow_succ (k : ℕ) (x : M) :
    S.hDiracDagger ((S.wittPair.sympQ ^ (k + 1)) x) =
      (S.wittPair.sympQ ^ (k + 1)) (S.hDiracDagger x) -
        ((k : ℂ) + 1) • (S.wittPair.sympQ ^ k) (S.twistHDiracDagger (twistJ p) x) := by
  have step : ∀ y, S.hDiracDagger (S.wittPair.sympQ y) =
      S.wittPair.sympQ (S.hDiracDagger y) - S.twistHDiracDagger (twistJ p) y := fun y => by
    rw [S.sympQ_hDiracDagger_apply]; abel
  induction k with
  | zero => simp only [pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, zero_add, one_smul,
      step]
  | succ k ih =>
    rw [← S.sympQ_sympQ_pow (k + 1), step, ih, map_sub, map_smul,
      S.twistHDiracDagger_sympQ_pow, S.sympQ_sympQ_pow, S.sympQ_sympQ_pow]
    push_cast
    module

/-- **The splitting of `∂_z` on a cell**: `∂_z Qᵏ G = Qᵏ a + Q^{k+1} b`. -/
theorem hDirac_cell (k : ℕ) :
    S.hDirac ((S.wittPair.sympQ ^ k) G) =
      (S.wittPair.sympQ ^ k) (S.splitA s G) + (S.wittPair.sympQ ^ (k + 1)) (S.splitB s G) := by
  rw [S.hDirac_sympQ_pow, pow_succ, mul_apply_eq_comp, ← map_add, splitA, sub_add_cancel]

/-- **The splitting of `∂_z^J` on a cell**:
`∂_z^J Qᵏ G = k Q^{k−1} a + (k − p + s − 1) Qᵏ b`. -/
theorem twistHDirac_cell (hs : s ≤ p) (k : ℕ) :
    S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) =
      (k : ℂ) • (S.wittPair.sympQ ^ (k - 1)) (S.splitA s G) +
        ((k : ℂ) - ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitB s G) := by
  have hJ : S.twistHDirac (twistJ p) G = (-((p : ℂ) - s + 1)) • S.splitB s G := by
    rw [splitB, smul_smul, neg_mul_neg, mul_inv_cancel₀ (cval_ne_zero hs), one_smul]
  cases k with
  | zero => simp [hJ]
  | succ k =>
    rw [S.twistHDirac_sympQ_pow_succ, hJ, map_smul, Nat.add_sub_cancel, splitA, map_sub,
      ← mul_apply_eq_comp _ (S.wittPair.sympQ), ← pow_succ, smul_sub]
    push_cast
    module

/-- **The splitting of `∂_z^{†J}` on a cell**: `∂_z^{†J} Qᵏ G = Qᵏ a' + (p − s + 1)⁻¹ Q^{k+1} b'`. -/
theorem twistHDiracDagger_cell (k : ℕ) :
    S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) =
      (S.wittPair.sympQ ^ k) (S.splitAd s G) +
        ((p : ℂ) - s + 1)⁻¹ • (S.wittPair.sympQ ^ (k + 1)) (S.splitBd G) := by
  rw [S.twistHDiracDagger_sympQ_pow, pow_succ, mul_apply_eq_comp, ← map_smul, ← map_add, splitAd,
    sub_add_cancel]

/-- **The splitting of `∂_z†` on a cell**:
`∂_z† Qᵏ G = −k Q^{k−1} a' + (1 − k/(p − s + 1)) Qᵏ b'`. -/
theorem hDiracDagger_cell (k : ℕ) :
    S.hDiracDagger ((S.wittPair.sympQ ^ k) G) =
      (-(k : ℂ)) • (S.wittPair.sympQ ^ (k - 1)) (S.splitAd s G) +
        (1 - (k : ℂ) / ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitBd G) := by
  cases k with
  | zero => simp [splitBd]
  | succ k =>
    have hJ : S.twistHDiracDagger (twistJ p) G =
        S.splitAd s G + ((p : ℂ) - s + 1)⁻¹ • S.wittPair.sympQ (S.splitBd G) := by
      rw [splitAd, sub_add_cancel]
    rw [S.hDiracDagger_sympQ_pow_succ, hJ, map_add, map_smul, Nat.add_sub_cancel,
      ← mul_apply_eq_comp _ (S.wittPair.sympQ), ← pow_succ, splitBd]
    push_cast
    rw [div_eq_mul_inv]
    module

end Split

/-! ## The parts of the four operators in the rows `s ± 1` -/

section Parts

variable {s : ℕ} {G : M}

private theorem casimir_high (hs : s ≤ p) (hG : S.IsLowest s G) (j : ℕ) (c : ℂ) :
    S.casimirSp (c • (S.wittPair.sympQ ^ j) (S.splitA s G)) =
      spCasimirValue p ((s : ℂ) + 1) • c • (S.wittPair.sympQ ^ j) (S.splitA s G) := by
  rw [map_smul, S.casimirSp_sympQ_pow (S.isLowest_splitA hs hG), smul_comm]

private theorem casimir_low (hG : S.IsLowest s G) (j : ℕ) (c : ℂ) :
    S.casimirSp (c • (S.wittPair.sympQ ^ j) (S.splitB s G)) =
      spCasimirValue p ((s : ℂ) - 1) • c • (S.wittPair.sympQ ^ j) (S.splitB s G) := by
  rw [map_smul, S.casimirSp_sympQ_pow (S.isLowest_splitB hG), smul_comm]

private theorem casimir_highd (hs : s ≤ p) (hG : S.IsLowest s G) (j : ℕ) (c : ℂ) :
    S.casimirSp (c • (S.wittPair.sympQ ^ j) (S.splitAd s G)) =
      spCasimirValue p ((s : ℂ) + 1) • c • (S.wittPair.sympQ ^ j) (S.splitAd s G) := by
  rw [map_smul, S.casimirSp_sympQ_pow (S.isLowest_splitAd hs hG), smul_comm]

private theorem casimir_lowd (hG : S.IsLowest s G) (j : ℕ) (c : ℂ) :
    S.casimirSp (c • (S.wittPair.sympQ ^ j) (S.splitBd G)) =
      spCasimirValue p ((s : ℂ) - 1) • c • (S.wittPair.sympQ ^ j) (S.splitBd G) := by
  rw [map_smul, S.casimirSp_sympQ_pow (S.isLowest_splitBd hG), smul_comm]

/-- **[BDeSELS17, Remark 2]: the parts of `∂_z`, `∂_z^J`, `∂_z†`, `∂_z^{†J}` on the cell
`S^{s+2k}_s`** in the rows `s + 1` (`rowHigh`) and `s − 1` (`rowLow`). -/
theorem rowParts_cell (hs : s ≤ p) (hG : S.IsLowest s G) (k : ℕ) :
    (S.rowHigh s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = (S.wittPair.sympQ ^ k) (S.splitA s G) ∧
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) =
        (S.wittPair.sympQ ^ (k + 1)) (S.splitB s G)) ∧
    (S.rowHigh s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) =
        (k : ℂ) • (S.wittPair.sympQ ^ (k - 1)) (S.splitA s G) ∧
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) =
        ((k : ℂ) - ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitB s G)) ∧
    (S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) =
        (-(k : ℂ)) • (S.wittPair.sympQ ^ (k - 1)) (S.splitAd s G) ∧
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) =
        (1 - (k : ℂ) / ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitBd G)) ∧
    (S.rowHigh s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) =
        (S.wittPair.sympQ ^ k) (S.splitAd s G) ∧
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) =
        ((p : ℂ) - s + 1)⁻¹ • (S.wittPair.sympQ ^ (k + 1)) (S.splitBd G)) := by
  have h1 := S.casimir_high hs hG k 1
  have h2 := S.casimir_low hG (k + 1) 1
  have h3 := S.casimir_high hs hG (k - 1) k
  have h4 := S.casimir_low hG k ((k : ℂ) - ((p : ℂ) - s + 1))
  have h5 := S.casimir_highd hs hG (k - 1) (-(k : ℂ))
  have h6 := S.casimir_lowd hG k (1 - (k : ℂ) / ((p : ℂ) - s + 1))
  have h7 := S.casimir_highd hs hG k 1
  have h8 := S.casimir_lowd hG (k + 1) ((p : ℂ) - s + 1)⁻¹
  simp only [one_smul] at h1 h2 h7
  rw [S.hDirac_cell, S.twistHDirac_cell hs, S.hDiracDagger_cell, S.twistHDiracDagger_cell]
  exact ⟨⟨S.rowHigh_add hs h1 h2, S.rowLow_add hs h1 h2⟩, ⟨S.rowHigh_add hs h3 h4,
    S.rowLow_add hs h3 h4⟩, ⟨S.rowHigh_add hs h5 h6, S.rowLow_add hs h5 h6⟩,
    ⟨S.rowHigh_add hs h7 h8, S.rowLow_add hs h7 h8⟩⟩

/-- `b = 0` and `b' = 0` in the top row `s = 0`. -/
private theorem splitB_eq_zero_of_zero (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h0 : s = 0) :
    S.splitB s G = 0 ∧ S.splitBd G = 0 := by
  subst h0
  have h1 := S.isLowest_splitB hG
  have h2 := S.isLowest_splitBd hG
  simp only [Nat.cast_zero, zero_sub] at h1 h2
  exact ⟨S.eq_zero_of_spinEuler_eq_neg_one hB h1.2, S.eq_zero_of_spinEuler_eq_neg_one hB h2.2⟩

/-- `a = 0` and `a' = 0` at the lower vertex `s = p`. -/
private theorem splitA_eq_zero_of_vertex (hB : S.SpinDegreeBounded) (hG : S.IsLowest p G) :
    S.splitA p G = 0 ∧ S.splitAd p G = 0 := by
  have h1 := S.isLowest_splitA le_rfl hG
  have h2 := S.isLowest_splitAd le_rfl hG
  rw [← Nat.cast_add_one] at h1 h2
  exact ⟨S.lowest_eq_zero_of_lt hB h1 (by omega), S.lowest_eq_zero_of_lt hB h2 (by omega)⟩

private theorem inj_low {x : M} (hx : S.IsLowest ((s : ℂ) - 1) x) {j : ℕ} (h : s + j ≤ p + 1)
    (h0 : (S.wittPair.sympQ ^ j) x = 0) : x = 0 :=
  S.eq_zero_of_sympQ_pow_eq_zero hx (fun i hi => by
    have h1 : ((s + i : ℕ) : ℂ) ≠ p + 1 := by exact_mod_cast (show s + i ≠ p + 1 by omega)
    intro e; apply h1; push_cast; linear_combination -e) h0

private theorem inj_high {x : M} (hx : S.IsLowest ((s : ℂ) + 1) x) {j : ℕ} (h : s + 1 + j ≤ p)
    (h0 : (S.wittPair.sympQ ^ j) x = 0) : x = 0 :=
  S.eq_zero_of_sympQ_pow_eq_zero hx (fun i hi => by
    have h1 : ((s + 1 + i : ℕ) : ℂ) ≠ p := by exact_mod_cast (show s + 1 + i ≠ p by omega)
    intro e; apply h1; push_cast; linear_combination -e) h0

private theorem vanish_high (hB : S.SpinDegreeBounded) {x : M} (hx : S.IsLowest ((s : ℂ) + 1) x)
    {j : ℕ} (h : p < s + 1 + j) : (S.wittPair.sympQ ^ j) x = 0 := by
  rw [← Nat.cast_add_one] at hx
  exact S.sympQ_pow_eq_zero_of_lt hB hx h

private theorem cval_sub_ne_zero {k : ℕ} (h : s + k ≤ p) : (k : ℂ) - ((p : ℂ) - s + 1) ≠ 0 := by
  have h1 : ((k + s : ℕ) : ℂ) ≠ p + 1 := by exact_mod_cast (show k + s ≠ p + 1 by omega)
  intro e; apply h1; push_cast; linear_combination e

private theorem one_sub_div_ne_zero {k : ℕ} (h : s + k ≤ p) :
    1 - (k : ℂ) / ((p : ℂ) - s + 1) ≠ 0 := by
  rw [one_sub_div (cval_ne_zero (by omega))]
  exact div_ne_zero (by
    have := cval_sub_ne_zero h
    intro e; apply this; linear_combination -e) (cval_ne_zero (by omega))

/-- **The parts of a cell vector**: `Qᵏ G` (`s + k ≤ p`) is quaternionic monogenic iff
`a = b = a' = b' = 0`. -/
theorem isQuaternionicMonogenic_cell_iff (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) {k : ℕ}
    (h : s + k ≤ p) :
    S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.splitA s G = 0 ∧ S.splitB s G = 0 ∧ S.splitAd s G = 0 ∧ S.splitBd G = 0 := by
  have hs : s ≤ p := by omega
  rw [isQuaternionicMonogenic_iff_apply, S.eq_zero_iff_rowLow_rowHigh s (S.hDirac _),
    S.eq_zero_iff_rowLow_rowHigh s (S.hDiracDagger _),
    S.eq_zero_iff_rowLow_rowHigh s (S.twistHDirac (twistJ p) _),
    S.eq_zero_iff_rowLow_rowHigh s (S.twistHDiracDagger (twistJ p) _)]
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩⟩ := S.rowParts_cell hs hG k
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  have ha := S.isLowest_splitA hs hG
  have hb := S.isLowest_splitB hG
  have had := S.isLowest_splitAd hs hG
  have hbd := S.isLowest_splitBd hG
  constructor
  · rintro ⟨⟨l1, h1⟩, ⟨-, h2⟩, ⟨-, h3⟩, ⟨l4, h4⟩⟩
    have vtx : s = p → S.splitA s G = 0 ∧ S.splitAd s G = 0 := by
      rintro rfl; exact S.splitA_eq_zero_of_vertex hB hG
    have hk0 : k ≠ 0 → (k : ℂ) ≠ 0 := fun hk => by exact_mod_cast hk
    refine ⟨?_, S.inj_low hb (j := k + 1) (by omega) l1, ?_,
      S.inj_low hbd (j := k + 1) (by omega)
        ((smul_eq_zero.1 l4).resolve_left (inv_ne_zero (cval_ne_zero hs)))⟩
    · rcases Nat.lt_or_ge (s + k) p with hlt | hge
      · exact S.inj_high ha (by omega) h1
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · exact (vtx (by omega)).1
        · exact S.inj_high ha (j := k - 1) (by omega)
            ((smul_eq_zero.1 h3).resolve_left (hk0 hk.ne'))
    · rcases Nat.lt_or_ge (s + k) p with hlt | hge
      · exact S.inj_high had (by omega) h4
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · exact (vtx (by omega)).2
        · exact S.inj_high had (j := k - 1) (by omega)
            ((smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 (hk0 hk.ne')))
  · rintro ⟨h1, h2, h3, h4⟩
    simp [h1, h2, h3, h4]

end Parts

/-! ## Each operator on a cell -/

section Ops

variable {s k : ℕ} {G : M}

private theorem cell_facts (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p) :
    ((S.wittPair.sympQ ^ k) (S.splitA s G) = 0 ↔ (s + k < p → S.splitA s G = 0)) ∧
    ((S.wittPair.sympQ ^ (k + 1)) (S.splitB s G) = 0 ↔ S.splitB s G = 0) ∧
    ((k : ℂ) • (S.wittPair.sympQ ^ (k - 1)) (S.splitA s G) = 0 ↔ (k ≠ 0 → S.splitA s G = 0)) ∧
    (((k : ℂ) - ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitB s G) = 0 ↔
      S.splitB s G = 0) ∧
    ((-(k : ℂ)) • (S.wittPair.sympQ ^ (k - 1)) (S.splitAd s G) = 0 ↔
      (k ≠ 0 → S.splitAd s G = 0)) ∧
    ((1 - (k : ℂ) / ((p : ℂ) - s + 1)) • (S.wittPair.sympQ ^ k) (S.splitBd G) = 0 ↔
      S.splitBd G = 0) ∧
    ((S.wittPair.sympQ ^ k) (S.splitAd s G) = 0 ↔ (s + k < p → S.splitAd s G = 0)) ∧
    (((p : ℂ) - s + 1)⁻¹ • (S.wittPair.sympQ ^ (k + 1)) (S.splitBd G) = 0 ↔
      S.splitBd G = 0) := by
  have hs : s ≤ p := by omega
  have ha := S.isLowest_splitA hs hG
  have hb := S.isLowest_splitB hG
  have had := S.isLowest_splitAd hs hG
  have hbd := S.isLowest_splitBd hG
  have hk0 : k ≠ 0 → (k : ℂ) ≠ 0 := fun hk => by exact_mod_cast hk
  have high : ∀ {x : M}, S.IsLowest ((s : ℂ) + 1) x →
      ((S.wittPair.sympQ ^ k) x = 0 ↔ (s + k < p → x = 0)) := fun {x} hx => by
    refine ⟨fun h0 hlt => S.inj_high hx (by omega) h0, fun h0 => ?_⟩
    rcases Nat.lt_or_ge (s + k) p with hlt | hge
    · rw [h0 hlt, map_zero]
    · exact S.vanish_high hB hx (by omega)
  have high' : ∀ {x : M} {c : ℂ}, S.IsLowest ((s : ℂ) + 1) x → (k ≠ 0 → c ≠ 0) →
      (k = 0 → c = 0) →
      (c • (S.wittPair.sympQ ^ (k - 1)) x = 0 ↔ (k ≠ 0 → x = 0)) := fun {x c} hx hc hc0 => by
    refine ⟨fun h0 hk => S.inj_high hx (j := k - 1) (by omega)
      ((smul_eq_zero.1 h0).resolve_left (hc hk)), fun h0 => ?_⟩
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hc0 hk, zero_smul]
    · rw [h0 hk.ne', map_zero, smul_zero]
  have low : ∀ {x : M} {j : ℕ} {c : ℂ}, S.IsLowest ((s : ℂ) - 1) x → s + j ≤ p + 1 → c ≠ 0 →
      (c • (S.wittPair.sympQ ^ j) x = 0 ↔ x = 0) := fun {x j c} hx hj hc =>
    ⟨fun h0 => S.inj_low hx hj ((smul_eq_zero.1 h0).resolve_left hc),
      fun h0 => by rw [h0, map_zero, smul_zero]⟩
  refine ⟨high ha, ?_, high' ha hk0 (fun hk => by rw [hk, Nat.cast_zero]),
    low hb (by omega) (cval_sub_ne_zero h),
    high' had (fun hk => neg_ne_zero.2 (hk0 hk)) (fun hk => by rw [hk, Nat.cast_zero, neg_zero]), low hbd (by omega) (one_sub_div_ne_zero h),
    high had, low hbd (by omega) (inv_ne_zero (cval_ne_zero hs))⟩
  simpa using low hb (j := k + 1) (c := 1) (by omega) one_ne_zero

/-- **[BDeSELS17, Remark 2] for `∂_z`, `∂_z^J`, `∂_z†`, `∂_z^{†J}` on the cell `S^{s+2k}_s`**,
`s + k ≤ p`: which parts vanish when. -/
private theorem rowParts_cell_eq_zero_iff (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G)
    (h : s + k ≤ p) :
    (S.rowHigh s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔ (s + k < p → S.splitA s G = 0)) ∧
    (S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔ S.splitB s G = 0) ∧
    (S.rowHigh s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      (k ≠ 0 → S.splitA s G = 0)) ∧
    (S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0 ↔ S.splitB s G = 0) ∧
    (S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      (k ≠ 0 → S.splitAd s G = 0)) ∧
    (S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔ S.splitBd G = 0) ∧
    (S.rowHigh s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      (s + k < p → S.splitAd s G = 0)) ∧
    (S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.splitBd G = 0) := by
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, ⟨e5, e6⟩, ⟨e7, e8⟩⟩ := S.rowParts_cell (by omega) hG k
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  exact S.cell_facts hB hG h

/-- **Each of the four operators on the cell `S^{s+2k}_s`**, `s + k ≤ p`. -/
private theorem ops_cell_eq_zero_iff (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p) :
    (S.hDirac ((S.wittPair.sympQ ^ k) G) = 0 ↔
      (s + k < p → S.splitA s G = 0) ∧ S.splitB s G = 0) ∧
    (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 ↔
      (k ≠ 0 → S.splitA s G = 0) ∧ S.splitB s G = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 ↔
      (k ≠ 0 → S.splitAd s G = 0) ∧ S.splitBd G = 0) ∧
    (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 ↔
      (s + k < p → S.splitAd s G = 0) ∧ S.splitBd G = 0) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := S.rowParts_cell_eq_zero_iff hB hG h
  rw [S.eq_zero_iff_rowLow_rowHigh s (S.hDirac _),
    S.eq_zero_iff_rowLow_rowHigh s (S.hDiracDagger _),
    S.eq_zero_iff_rowLow_rowHigh s (S.twistHDirac (twistJ p) _),
    S.eq_zero_iff_rowLow_rowHigh s (S.twistHDiracDagger (twistJ p) _), f1, f2, f3, f4, f5, f6, f7,
    f8]
  exact ⟨and_comm, and_comm, and_comm, and_comm⟩

end Ops

/-! ## The vacuum and the top -/

section Extreme

variable {n : ℕ}

private theorem sum_wittDagger_addCases {T : DiracWeylSystem (Module.End ℂ M) (n + n + (n + n))}
    (X Y : Fin n → M) :
    ∑ j, (T.wittDagger (Fin.castAdd n j) (X j) - T.wittDagger (Fin.natAdd n j) (Y j)) =
      ∑ m, T.wittDagger m (Fin.addCases (motive := fun _ => M) X (fun j => -Y j) m) := by
  rw [Fin.sum_univ_add, sum_sub_distrib]
  simp only [Fin.addCases_left, Fin.addCases_right, map_neg, sum_neg_distrib, sub_eq_add_neg]

private theorem sum_witt_addCases {T : DiracWeylSystem (Module.End ℂ M) (n + n + (n + n))}
    (X Y : Fin n → M) :
    ∑ j, (T.witt (Fin.castAdd n j) (X j) - T.witt (Fin.natAdd n j) (Y j)) =
      ∑ m, T.witt m (Fin.addCases (motive := fun _ => M) X (fun j => -Y j) m) := by
  rw [Fin.sum_univ_add, sum_sub_distrib]
  simp only [Fin.addCases_left, Fin.addCases_right, map_neg, sum_neg_distrib, sub_eq_add_neg]

omit [Module ℂ M] in
private theorem addCases_eq_zero_iff (X Y : Fin p → M) :
    (∀ m, Fin.addCases (motive := fun _ => M) X (fun j => -Y j) m = 0) ↔ (∀ j, X j = 0) ∧ ∀ j, Y j = 0 := by
  refine ⟨fun h => ⟨fun j => by simpa only [Fin.addCases_left] using h (Fin.castAdd p j),
    fun j => by simpa only [Fin.addCases_right, neg_eq_zero] using h (Fin.natAdd p j)⟩,
    fun ⟨hX, hY⟩ m => ?_⟩
  induction m using Fin.addCases with
  | left j => rw [Fin.addCases_left, hX]
  | right j => rw [Fin.addCases_right, hY, neg_zero]

private theorem forall_addCases {P : Fin (p + p) → Prop} :
    (∀ m, P m) ↔ (∀ j, P (Fin.castAdd p j)) ∧ ∀ j, P (Fin.natAdd p j) :=
  ⟨fun h => ⟨fun j => h _, fun j => h _⟩, fun ⟨h1, h2⟩ m => by
    induction m using Fin.addCases with
    | left j => exact h1 j
    | right j => exact h2 j⟩

/-- **`∂_z^J F = 0`** for `F` killed by every `𝔣ₖ` (spinor degree `0`, `F = φI`). -/
theorem twistHDirac_eq_zero_of_vacuum {F : M} (hF : ∀ k, S.witt k F = 0) :
    S.twistHDirac (twistJ p) F = 0 := by
  rw [S.twistHDirac_twistJ]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  refine sum_eq_zero fun j _ => ?_
  rw [S.witt_dz_apply, S.witt_dz_apply, hF, hF, map_zero, map_zero, sub_zero]

/-- **`∂_z^{†J} F = 0` iff every `∂_{z̄ⱼ} F = 0`** for `F` killed by every `𝔣ₖ`. -/
theorem twistHDiracDagger_eq_zero_iff_of_vacuum {F : M} (hF : ∀ k, S.witt k F = 0) :
    S.twistHDiracDagger (twistJ p) F = 0 ↔ ∀ j, S.dzc j F = 0 := by
  have hc : ∀ l j, S.witt l (S.dzc j F) = 0 := fun l j => by
    have := LinearMap.congr_fun (S.witt_commute_dzc l j) F
    simp only [mul_apply_eq_comp] at this
    rw [this, hF, map_zero]
  rw [S.twistHDiracDagger_twistJ]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  rw [sum_wittDagger_addCases (fun j => S.dzc (Fin.natAdd p j) F)
    (fun j => S.dzc (Fin.castAdd p j) F)]
  have hG : ∀ m l, S.witt l (Fin.addCases (motive := fun _ => M) (fun j => S.dzc (Fin.natAdd p j) F)
      (fun j => -S.dzc (Fin.castAdd p j) F) m) = 0 := fun m l => by
    induction m using Fin.addCases with
    | left j => rw [Fin.addCases_left]; exact hc _ _
    | right j => rw [Fin.addCases_right, map_neg, hc, neg_zero]
  constructor
  · intro h0
    have hm : ∀ m, Fin.addCases (motive := fun _ => M) (fun j => S.dzc (Fin.natAdd p j) F)
        (fun j => -S.dzc (Fin.castAdd p j) F) m = 0 := fun m => by
      rw [← S.witt_sum_wittDagger_apply m hG, h0, map_zero]
    obtain ⟨h1, h2⟩ := (addCases_eq_zero_iff _ _).1 hm
    exact forall_addCases.2 ⟨h2, h1⟩
  · intro h0
    refine sum_eq_zero fun m _ => ?_
    induction m using Fin.addCases with
    | left j => rw [Fin.addCases_left, h0, map_zero]
    | right j => rw [Fin.addCases_right, h0, neg_zero, map_zero]

/-- **`∂_z^{†J} F = 0`** for `F` killed by every `𝔣ₖ†` (spinor degree `2p`). -/
theorem twistHDiracDagger_eq_zero_of_top {F : M} (hF : ∀ k, S.wittDagger k F = 0) :
    S.twistHDiracDagger (twistJ p) F = 0 := by
  have hc : ∀ l j, S.wittDagger l (S.dzc j F) = 0 := fun l j => by
    have := LinearMap.congr_fun (S.wittDagger_commute_dzc l j) F
    simp only [mul_apply_eq_comp] at this
    rw [this, hF, map_zero]
  rw [S.twistHDiracDagger_twistJ]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  exact sum_eq_zero fun j _ => by rw [hc, hc, sub_zero]

/-- **`∂_z^J F = 0` iff every `∂_{zⱼ} F = 0`** for `F` killed by every `𝔣ₖ†`. -/
theorem twistHDirac_eq_zero_iff_of_top {F : M} (hF : ∀ k, S.wittDagger k F = 0) :
    S.twistHDirac (twistJ p) F = 0 ↔ ∀ j, S.dz j F = 0 := by
  have hc : ∀ l j, S.wittDagger l (S.dz j F) = 0 := fun l j => by
    have := LinearMap.congr_fun (S.wittDagger_commute_dz l j) F
    simp only [mul_apply_eq_comp] at this
    rw [this, hF, map_zero]
  rw [S.twistHDirac_twistJ]
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, mul_apply_eq_comp]
  rw [sum_witt_addCases (fun j => S.dz (Fin.natAdd p j) F) (fun j => S.dz (Fin.castAdd p j) F)]
  have hG : ∀ m l, S.wittDagger l (Fin.addCases (motive := fun _ => M) (fun j => S.dz (Fin.natAdd p j) F)
      (fun j => -S.dz (Fin.castAdd p j) F) m) = 0 := fun m l => by
    induction m using Fin.addCases with
    | left j => rw [Fin.addCases_left]; exact hc _ _
    | right j => rw [Fin.addCases_right, map_neg, hc, neg_zero]
  constructor
  · intro h0
    have hm : ∀ m, Fin.addCases (motive := fun _ => M) (fun j => S.dz (Fin.natAdd p j) F)
        (fun j => -S.dz (Fin.castAdd p j) F) m = 0 := fun m => by
      rw [← S.wittDagger_sum_witt_apply m hG, h0, map_zero]
    obtain ⟨h1, h2⟩ := (addCases_eq_zero_iff _ _).1 hm
    exact forall_addCases.2 ⟨h2, h1⟩
  · intro h0
    refine sum_eq_zero fun m _ => ?_
    induction m using Fin.addCases with
    | left j => rw [Fin.addCases_left, h0, map_zero]
    | right j => rw [Fin.addCases_right, h0, neg_zero, map_zero]

end Extreme

/-! ## The upper edge: constants -/

/-- `∂_{zⱼ}`, `∂_{z̄ⱼ}` commute with `P`, `Q`, `β`. -/
private theorem dz_facts (j : Fin (p + p)) :
    Commute S.wittPair.sympP (S.dz j) ∧ Commute S.wittPair.sympQ (S.dz j) ∧
      Commute S.spinEuler (S.dz j) ∧ Commute S.wittPair.sympP (S.dzc j) ∧
      Commute S.wittPair.sympQ (S.dzc j) ∧ Commute S.spinEuler (S.dzc j) :=
  ⟨S.commute_sympP fun k => S.witt_commute_dz k j,
    S.commute_sympQ fun k => S.wittDagger_commute_dz k j,
    S.commute_spinEuler (fun k => S.witt_commute_dz k j) fun k => S.wittDagger_commute_dz k j,
    S.commute_sympP fun k => S.witt_commute_dzc k j,
    S.commute_sympQ fun k => S.wittDagger_commute_dzc k j,
    S.commute_spinEuler (fun k => S.witt_commute_dzc k j) fun k => S.wittDagger_commute_dzc k j⟩

private theorem commute_pow_apply {a b : Module.End ℂ M} (h : Commute a b) (k : ℕ) (x : M) :
    b ((a ^ k) x) = (a ^ k) (b x) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, (h.pow_left k).eq]

private theorem isLowest_comm {a : Module.End ℂ M} (h1 : Commute S.wittPair.sympP a)
    (h2 : Commute S.spinEuler a) {σ : ℂ} {G : M} (hG : S.IsLowest σ G) : S.IsLowest σ (a G) :=
  ⟨by rw [← mul_apply_eq_comp, h1.eq, mul_apply_eq_comp, hG.1, map_zero],
    by rw [← mul_apply_eq_comp, h2.eq, mul_apply_eq_comp, hG.2, map_smul]⟩

/-- **[BDeSELS17, §7, cases A, C, F], in every dimension**: a function with values in a cell
`S^{2k}_0` of the upper edge is quaternionic monogenic iff it is constant, `∂_{zⱼ} F = 0 =
∂_{z̄ⱼ} F` for all `j`. -/
theorem isQuaternionicMonogenic_upper_iff (hB : S.SpinDegreeBounded) {G : M}
    (hG : S.IsLowest 0 G) {k : ℕ} (hk : k ≤ p) :
    S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      ∀ j, S.dz j ((S.wittPair.sympQ ^ k) G) = 0 ∧ S.dzc j ((S.wittPair.sympQ ^ k) G) = 0 := by
  have hG' : S.IsLowest ((0 : ℕ) : ℂ) G := by simpa using hG
  have hvac : ∀ l, S.witt l G = 0 := fun l =>
    S.eq_zero_of_spinEuler_eq_neg_one hB (by
      rw [S.spinEuler_witt_apply_of_eigen l hG.2]; norm_num)
  obtain ⟨hb, hbd⟩ := S.splitB_eq_zero_of_zero hB hG' rfl
  rw [S.isQuaternionicMonogenic_cell_iff hB hG' (by omega), hb, hbd]
  have ha : S.splitA 0 G = S.hDirac G := by rw [splitA, hb, map_zero, sub_zero]
  have had : S.splitAd 0 G = S.twistHDiracDagger (twistJ p) G := by
    rw [splitAd, hbd, map_zero, smul_zero, sub_zero]
  rw [ha, had, S.hDirac_eq_zero_iff_of_vacuum hvac,
    S.twistHDiracDagger_eq_zero_iff_of_vacuum hvac]
  have inj : ∀ {a : Module.End ℂ M}, Commute S.wittPair.sympP a → Commute S.wittPair.sympQ a →
      Commute S.spinEuler a → ((S.wittPair.sympQ ^ k) (a G) = 0 ↔ a G = 0) :=
    fun {a} h1 h2 h3 => ⟨S.eq_zero_of_sympQ_pow_eq_zero (S.isLowest_comm h1 h3 hG) fun i hi => by
      have h4 : (i : ℂ) ≠ p := by exact_mod_cast (show i ≠ p by omega)
      intro e; apply h4; linear_combination -e, fun h0 => by rw [h0, map_zero]⟩
  simp only [fun j => commute_pow_apply (S.dz_facts j).2.1 k G,
    fun j => commute_pow_apply (S.dz_facts j).2.2.2.2.1 k G,
    fun j => inj (S.dz_facts j).1 (S.dz_facts j).2.1 (S.dz_facts j).2.2.1,
    fun j => inj (S.dz_facts j).2.2.2.1 (S.dz_facts j).2.2.2.2.1 (S.dz_facts j).2.2.2.2.2,
    and_true, true_and]
  exact ⟨fun ⟨h1, h2⟩ j => ⟨h1 j, h2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

/-! ## The symplectic components of a quaternionic monogenic function -/

private theorem cell_pair_inj {s k s' k' : ℕ} (h : s + k ≤ p)
    (e1 : (s : ℂ) + 2 * k = s' + 2 * k')
    (e2 : (k : ℂ) * ((p : ℂ) - s - k + 1) = k' * ((p : ℂ) - s' - k' + 1)) : s = s' ∧ k = k' := by
  have f1 : (s : ℤ) + 2 * k = s' + 2 * k' := by exact_mod_cast e1
  have f2 : (k : ℤ) * ((p : ℤ) - s - k + 1) = k' * ((p : ℤ) - s' - k' + 1) := by
    have : ((k * ((p : ℤ) - s - k + 1) : ℤ) : ℂ) = ((k' * ((p : ℤ) - s' - k' + 1) : ℤ) : ℂ) := by
      push_cast; exact e2
    exact_mod_cast this
  have f3 : ((k : ℤ) - k') * ((p : ℤ) - s + 1 - k + k') = 0 := by
    have : (s' : ℤ) = s + 2 * k - 2 * k' := by linarith
    rw [this] at f2
    linear_combination f2
  rcases mul_eq_zero.1 f3 with f | f
  · omega
  · omega

/-- **[BDeSELS17, Proposition 6]**: `F = ∑ F^{s+2k}_s`, `F^{s+2k}_s` with values in the cell
`S^{s+2k}_s` (`s + k ≤ p`), is quaternionic monogenic iff every component is. -/
theorem isQuaternionicMonogenic_sum_cells_iff (F : ℕ → ℕ → M)
    (hF : ∀ s ∈ range (p + 1), ∀ k ∈ range (p + 1 - s), S.IsCellValued s k (F s k)) :
    S.IsQuaternionicMonogenic (∑ s ∈ range (p + 1), ∑ k ∈ range (p + 1 - s), F s k) ↔
      ∀ s ∈ range (p + 1), ∀ k ∈ range (p + 1 - s), S.IsQuaternionicMonogenic (F s k) := by
  constructor
  · intro h
    have hK := S.mem_quatMonSub.2 h
    rw [Finset.sum_sigma'] at hK
    have hmem := mem_of_sum_eigen₂ S.quatMonSub S.spinEuler
      (S.wittPair.sympQ * S.wittPair.sympP)
      (fun x hx => S.mem_quatMonSub.2 (IsQuaternionicMonogenic.spinEuler S (S.mem_quatMonSub.1 hx)))
      (fun x hx => by
        have := IsQuaternionicMonogenic.sympQ S (IsQuaternionicMonogenic.sympP S
          (S.mem_quatMonSub.1 hx))
        simp only [Module.End.smul_def] at this
        exact S.mem_quatMonSub.2 (by rwa [mul_apply_eq_comp]))
      ((range (p + 1)).sigma fun s => range (p + 1 - s)) (fun x => (x.1 : ℂ) + 2 * x.2)
      (fun x => (x.2 : ℂ) * ((p : ℂ) - x.1 - x.2 + 1))
      (fun x hx y hy e1 e2 => by
        obtain ⟨hx1, hx2⟩ := Finset.mem_sigma.1 hx
        obtain ⟨hy1, hy2⟩ := Finset.mem_sigma.1 hy
        have hx3 := mem_range.1 hx2
        have hy3 := mem_range.1 hy2
        obtain ⟨h1, h2⟩ := cell_pair_inj (by omega) e1 e2
        exact Sigma.ext h1 (heq_of_eq h2))
      (fun x => F x.1 x.2)
      (fun x hx => by
        obtain ⟨G, hG, e⟩ := hF x.1 (Finset.mem_sigma.1 hx).1 x.2 (Finset.mem_sigma.1 hx).2
        simp only [e]
        exact S.spinEuler_sympQ_pow hG.2 x.2)
      (fun x hx => by
        obtain ⟨G, hG, e⟩ := hF x.1 (Finset.mem_sigma.1 hx).1 x.2 (Finset.mem_sigma.1 hx).2
        simp only [e, mul_apply_eq_comp]
        exact S.sympQ_sympP_sympQ_pow hG x.2) hK
    exact fun s hs k hk => S.mem_quatMonSub.1 (hmem ⟨s, k⟩ (Finset.mem_sigma.2 ⟨hs, hk⟩))
  · intro h
    rw [← S.mem_quatMonSub]
    exact Submodule.sum_mem _ fun s hs => Submodule.sum_mem _ fun k hk =>
      S.mem_quatMonSub.2 (h s hs k hk)

/-! ## Proposition 7, Corollary 1 and Remark 3 -/

section Prop7

variable {s k : ℕ} {G : M}

/-- **[BDeSELS17, Proposition 7]**, inside the triangle and on the upper edge (`1 ≤ k`,
`s + k < p`): `∂_z F = 0 ⇔ ∂_z^J F = 0` and `∂_z† F = 0 ⇔ ∂_z^{†J} F = 0` for `F` with values in
`S^{s+2k}_s`. -/
theorem prop7_inner (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (hk : k ≠ 0)
    (h : s + k < p) :
    (S.hDirac ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) := by
  obtain ⟨e1, e2, e3, e4⟩ := S.ops_cell_eq_zero_iff hB hG h.le
  rw [e1, e2, e3, e4]
  simp only [h, hk, ne_eq, not_false_eq_true, true_implies]
  simp

/-- **[BDeSELS17, Proposition 7]** at the lower vertex `(r, s) = (p, p)`: both equivalences. -/
theorem prop7_vertex (hB : S.SpinDegreeBounded) (hG : S.IsLowest p G) :
    (S.hDirac G = 0 ↔ S.twistHDirac (twistJ p) G = 0) ∧
    (S.hDiracDagger G = 0 ↔ S.twistHDiracDagger (twistJ p) G = 0) := by
  have e := S.ops_cell_eq_zero_iff (k := 0) hB hG (by omega)
  simp only [pow_zero, one_apply_eq_self] at e
  obtain ⟨e1, e2, e3, e4⟩ := e
  rw [e1, e2, e3, e4]
  simp

/-- **[BDeSELS17, Proposition 7]** on the left edge `S^r_r`, `r < p`: `∂_z F = 0` implies
`∂_z^J F = 0`, and `∂_z^{†J} F = 0` implies `∂_z† F = 0` (for every `F ∈ ker P`). -/
theorem prop7_left (hG : S.IsLowest s G) :
    (S.hDirac G = 0 → S.twistHDirac (twistJ p) G = 0) ∧
    (S.twistHDiracDagger (twistJ p) G = 0 → S.hDiracDagger G = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := S.sympP_hDirac_apply G
    rw [h, map_zero, hG.1, map_zero, zero_sub, eq_comm, neg_eq_zero] at this
    exact this
  · have := S.sympP_twistHDiracDagger_apply G
    rw [h, map_zero, hG.1, map_zero, zero_add, eq_comm] at this
    exact this

/-- **[BDeSELS17, Proposition 7]** on the right edge `S^{2p−s}_s`, `p < 2p − s`
(`s + k = p`, `1 ≤ k`): `∂_z^J F = 0` implies `∂_z F = 0`, and `∂_z† F = 0` implies
`∂_z^{†J} F = 0`. -/
theorem prop7_right (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k = p) :
    (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 →
      S.hDirac ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 →
      S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) := by
  obtain ⟨e1, e2, e3, e4⟩ := S.ops_cell_eq_zero_iff hB hG h.le
  rw [e1, e2, e3, e4]
  exact ⟨fun h' => ⟨fun hlt => absurd hlt (by omega), h'.2⟩,
    fun h' => ⟨fun hlt => absurd hlt (by omega), h'.2⟩⟩

/-- **[BDeSELS17, Corollary 1]**: for `F` with values in `S^{s+2k}_s` inside the triangle or on
the upper edge (`1 ≤ k`, `s + k < p`), or at `(p, p)`: `F` is `∂`-monogenic iff `𝕁[∂]`-monogenic
iff quaternionic monogenic. -/
theorem corollary1 (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G)
    (h : (k ≠ 0 ∧ s + k < p) ∨ (s = p ∧ k = 0)) :
    (S.dirac ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.twistDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G)) := by
  have hβ := S.spinEuler_sympQ_pow hG.2 k
  have e : (S.hDirac ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0) := by
    rcases h with ⟨hk, hlt⟩ | ⟨rfl, rfl⟩
    · exact S.prop7_inner hB hG hk hlt
    · simpa using S.prop7_vertex hB hG
  rw [S.isQuaternionicMonogenic_iff_dirac_twistJ hβ, S.dirac_eq_zero_iff_of_eigen hβ,
    S.twistDirac_twistJ_eq_zero_iff_of_eigen hβ, e.1, e.2]
  exact ⟨Iff.rfl, and_self_iff.symm⟩

/-- **[BDeSELS17, Remark 2]**, the partial results: on the left edge `∂_z^J F = 0` implies
`(∂_z)₋ F = 0` and `∂_z† F = 0` implies `(∂_z^{†J})₋ F = 0`; on the right edge `∂_z F = 0`
implies `(∂_z^J)₋ F = 0` and `∂_z^{†J} F = 0` implies `(∂_z†)₋ F = 0`. -/
theorem remark2 (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p) :
    (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.hDiracDagger ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.hDirac ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G) = 0 →
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) := by
  obtain ⟨-, f2, -, f4, -, f6, -, f8⟩ := S.rowParts_cell_eq_zero_iff hB hG h
  obtain ⟨e1, e2, e3, e4⟩ := S.ops_cell_eq_zero_iff hB hG h
  rw [f2, f4, f6, f8, e1, e2, e3, e4]
  exact ⟨fun h' => h'.2, fun h' => h'.2, fun h' => h'.2, fun h' => h'.2⟩

private theorem parts_iff (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p) :
    S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.splitA s G = 0 ∧ S.splitB s G = 0 ∧ S.splitAd s G = 0 ∧ S.splitBd G = 0 :=
  S.isQuaternionicMonogenic_cell_iff hB hG h

/-- **[BDeSELS17, Remark 3 (i)]**: inside the triangle (`1 ≤ s`, `1 ≤ k`, `s + k < p`) the
parts of `∂_z` and `∂_z^J`, and of `∂_z†` and `∂_z^{†J}`, in each row are interchangeable, and four
of them express quaternionic monogenicity: sixteen choices. -/
theorem remark3_inner (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (hk : k ≠ 0)
    (h : s + k < p) :
    (S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowHigh s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := S.rowParts_cell_eq_zero_iff hB hG h.le
  rw [f1, f2, f3, f4, f5, f6, f7, f8, S.parts_iff hB hG h.le]
  clear f1 f2 f3 f4 f5 f6 f7 f8
  generalize S.splitA s G = A
  generalize S.splitB s G = B
  generalize S.splitAd s G = A'
  generalize S.splitBd G = B'
  have hk' : k ≠ 0 := hk
  clear hB hG
  tauto

/-- **[BDeSELS17, Remark 3 (ii)]**: on the left edge (`k = 0`, `1 ≤ s < p`): either `(∂_z)₋` or
`(∂_z^J)₋`, `(∂_z)₊`, either `(∂_z†)₋` or `(∂_z^{†J})₋`, and `(∂_z^{†J})₊`. -/
theorem remark3_left (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s < p) :
    (S.rowLow s (S.hDirac G) = 0 ↔ S.rowLow s (S.twistHDirac (twistJ p) G) = 0) ∧
    (S.rowLow s (S.hDiracDagger G) = 0 ↔ S.rowLow s (S.twistHDiracDagger (twistJ p) G) = 0) ∧
    (S.IsQuaternionicMonogenic G ↔
      S.rowLow s (S.hDirac G) = 0 ∧ S.rowHigh s (S.hDirac G) = 0 ∧
      S.rowLow s (S.hDiracDagger G) = 0 ∧
      S.rowHigh s (S.twistHDiracDagger (twistJ p) G) = 0) := by
  have e := S.rowParts_cell_eq_zero_iff (k := 0) hB hG (by omega)
  have q := S.parts_iff (k := 0) hB hG (by omega)
  simp only [pow_zero, one_apply_eq_self, add_zero] at e q
  obtain ⟨f1, f2, -, f4, -, f6, f7, f8⟩ := e
  rw [f1, f2, f4, f6, f7, f8, q]
  simp only [h, true_implies]
  clear * -
  tauto

/-- **[BDeSELS17, Remark 3 (iii)]**: on the right edge (`1 ≤ k`, `s + k = p`): either `(∂_z)₋`
or `(∂_z^J)₋`, `(∂_z^J)₊`, either `(∂_z†)₋` or `(∂_z^{†J})₋`, and `(∂_z†)₊`. -/
theorem remark3_right (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (hk : k ≠ 0)
    (h : s + k = p) :
    (S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowLow s (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.rowLow s (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowLow s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh s (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) := by
  obtain ⟨-, f2, f3, f4, f5, f6, -, f8⟩ := S.rowParts_cell_eq_zero_iff hB hG h.le
  rw [f2, f3, f4, f5, f6, f8, S.parts_iff hB hG h.le]
  simp only [hk, ne_eq, not_false_eq_true, true_implies]
  clear * -
  tauto

/-- **[BDeSELS17, Remark 3 (iv)]**: on the upper edge (`s = 0`, `1 ≤ k < p`) two operators:
either `(∂_z)₊` or `(∂_z^J)₊`, and either `(∂_z†)₊` or `(∂_z^{†J})₊`. -/
theorem remark3_upper (hB : S.SpinDegreeBounded) (hG : S.IsLowest 0 G) (hk : k ≠ 0)
    (h : k < p) :
    (S.rowHigh 0 (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh 0 (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.rowHigh 0 (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0 ↔
      S.rowHigh 0 (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ k) G)) = 0) ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      S.rowHigh 0 (S.hDirac ((S.wittPair.sympQ ^ k) G)) = 0 ∧
      S.rowHigh 0 (S.hDiracDagger ((S.wittPair.sympQ ^ k) G)) = 0) := by
  have hG' : S.IsLowest ((0 : ℕ) : ℂ) G := by simpa using hG
  obtain ⟨hb, hbd⟩ := S.splitB_eq_zero_of_zero hB hG' rfl
  obtain ⟨f1, -, f3, -, f5, -, f7, -⟩ := S.rowParts_cell_eq_zero_iff (k := k) hB hG' (by omega)
  rw [f1, f3, f5, f7, S.parts_iff (k := k) hB hG' (by omega), hb, hbd]
  simp only [zero_add, h, hk, ne_eq, not_false_eq_true, true_implies, and_true]
  clear * -
  tauto

/-- **[BDeSELS17, Remark 3 (v)]**: at the lower vertex `(p, p)` two operators: either `(∂_z)₋`
or `(∂_z^J)₋`, and either `(∂_z†)₋` or `(∂_z^{†J})₋`. -/
theorem remark3_lower (hB : S.SpinDegreeBounded) (hG : S.IsLowest p G) :
    (S.rowLow p (S.hDirac G) = 0 ↔ S.rowLow p (S.twistHDirac (twistJ p) G) = 0) ∧
    (S.rowLow p (S.hDiracDagger G) = 0 ↔ S.rowLow p (S.twistHDiracDagger (twistJ p) G) = 0) ∧
    (S.IsQuaternionicMonogenic G ↔
      S.rowLow p (S.hDirac G) = 0 ∧ S.rowLow p (S.hDiracDagger G) = 0) := by
  obtain ⟨ha, had⟩ := S.splitA_eq_zero_of_vertex hB hG
  have e := S.rowParts_cell_eq_zero_iff (k := 0) hB hG (by omega)
  have q := S.parts_iff (k := 0) hB hG (by omega)
  simp only [pow_zero, one_apply_eq_self] at e q
  obtain ⟨-, f2, -, f4, -, f6, -, f8⟩ := e
  rw [f2, f4, f6, f8, q, ha, had]
  clear * -
  tauto

/-- **[BDeSELS17, Remark 3 (vi)]**: at the left upper vertex `S⁰₀` no choice: `(∂_z)₊` and
`(∂_z^{†J})₊`, the other two parts `(∂_z^J)₊`, `(∂_z†)₊` vanishing identically. -/
theorem remark3_leftVertex (hB : S.SpinDegreeBounded) (hG : S.IsLowest 0 G) :
    S.rowHigh 0 (S.twistHDirac (twistJ p) G) = 0 ∧ S.rowHigh 0 (S.hDiracDagger G) = 0 ∧
    (S.IsQuaternionicMonogenic G ↔
      S.rowHigh 0 (S.hDirac G) = 0 ∧ S.rowHigh 0 (S.twistHDiracDagger (twistJ p) G) = 0) := by
  have hG' : S.IsLowest ((0 : ℕ) : ℂ) G := by simpa using hG
  obtain ⟨hb, hbd⟩ := S.splitB_eq_zero_of_zero hB hG' rfl
  have e := S.rowParts_cell_eq_zero_iff (k := 0) hB hG' (by omega)
  have q := S.parts_iff (k := 0) hB hG' (by omega)
  simp only [pow_zero, one_apply_eq_self] at e q
  obtain ⟨f1, -, f3, -, f5, -, f7, -⟩ := e
  rw [f1, f3, f5, f7, q, hb, hbd]
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst hp
    obtain ⟨ha, had⟩ := S.splitA_eq_zero_of_vertex hB hG'
    simp [ha, had]
  · simp only [zero_add, hp, true_implies, ne_eq, not_true_eq_false, false_implies, true_and,
      and_true]

/-- **[BDeSELS17, Remark 3 (vii)]**: at the right upper vertex `S^{2p}_0` (`k = p ≥ 1`) no choice:
`(∂_z^J)₊` and `(∂_z†)₊`, the other two parts `(∂_z)₊`, `(∂_z^{†J})₊` vanishing identically. -/
theorem remark3_rightVertex (hB : S.SpinDegreeBounded) (hG : S.IsLowest 0 G) (hp : p ≠ 0) :
    S.rowHigh 0 (S.hDirac ((S.wittPair.sympQ ^ p) G)) = 0 ∧
    S.rowHigh 0 (S.twistHDiracDagger (twistJ p) ((S.wittPair.sympQ ^ p) G)) = 0 ∧
    (S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ p) G) ↔
      S.rowHigh 0 (S.twistHDirac (twistJ p) ((S.wittPair.sympQ ^ p) G)) = 0 ∧
      S.rowHigh 0 (S.hDiracDagger ((S.wittPair.sympQ ^ p) G)) = 0) := by
  have hG' : S.IsLowest ((0 : ℕ) : ℂ) G := by simpa using hG
  obtain ⟨hb, hbd⟩ := S.splitB_eq_zero_of_zero hB hG' rfl
  obtain ⟨f1, -, f3, -, f5, -, f7, -⟩ := S.rowParts_cell_eq_zero_iff hB hG' (k := p) (by omega)
  rw [f1, f3, f5, f7, S.parts_iff hB hG' (by omega), hb, hbd]
  simp only [zero_add, lt_self_iff_false, false_implies, hp, ne_eq, not_false_eq_true,
    true_implies, true_and, and_true]

end Prop7

/-! ## The Stein–Weiss gradients -/

/-- **[BDeSELS17, Definition 2], realized in the spinor model**: on functions with values in the
row `s`, the Stein–Weiss gradient `D_{i,±}` (`i = 1`: the part `(∂_{z̄ⱼ}f)ⱼ ∈ W ⊗ Uₛ` of the
gradient, `i = 2`: the part `(∂_{zⱼ}f)ⱼ ∈ W† ⊗ Uₛ`; `±`: the target `U_{s±1}`) is read through its
two Clifford realizations, the multiplication by the Witt vectors of `Wᵢ` (`b = false`: `∂_z†`
for `i = 1`, `∂_z` for `i = 2`) and by their `𝕁`-images (`b = true`: `∂_z^{†J}`, `∂_z^J`), followed
by the part in the row `s ± 1`. -/
def steinWeissRealization (s : ℕ) : Fin 2 → Bool → Bool → Module.End ℂ M
  | 0, true, false => S.rowHigh s * S.hDiracDagger
  | 0, true, true => S.rowHigh s * S.twistHDiracDagger (twistJ p)
  | 0, false, false => S.rowLow s * S.hDiracDagger
  | 0, false, true => S.rowLow s * S.twistHDiracDagger (twistJ p)
  | 1, true, false => S.rowHigh s * S.hDirac
  | 1, true, true => S.rowHigh s * S.twistHDirac (twistJ p)
  | 1, false, false => S.rowLow s * S.hDirac
  | 1, false, true => S.rowLow s * S.twistHDirac (twistJ p)

/-- **When a realization is faithful on the cell `S^{s+2k}_s`** (a nonzero multiple of the
Stein–Weiss gradient, or the gradient's target row empty): the realizations into the row `s − 1`
always; `∂_z` and `∂_z^{†J}` into the row `s + 1` off the right edge (`s + k < p`), `∂_z^J` and
`∂_z†` into the row `s + 1` off the left edge (`k ≠ 0`); every realization at the lower vertex
`(p, p)`, where the target `U_{p+1}` of `D_{i,+}` is `0`. -/
def IsFaithfulRealization (p s k : ℕ) (i : Fin 2) (ε b : Bool) : Prop :=
  if ε = false then True
  else if (i = 1 ↔ b = false) then s + k < p ∨ (s = p ∧ k = 0) else k ≠ 0 ∨ (s = p ∧ k = 0)

section SteinWeiss

variable {s k : ℕ} {G : M}

private theorem sw_high_one (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p)
    {b : Bool} (hb : IsFaithfulRealization p s k 1 true b) :
    S.steinWeissRealization s 1 true b ((S.wittPair.sympQ ^ k) G) = 0 ↔ S.splitA s G = 0 := by
  obtain ⟨f1, -, f3, -, -, -, -, -⟩ := S.rowParts_cell_eq_zero_iff hB hG h
  have vtx : s = p ∧ k = 0 → S.splitA s G = 0 := by
    rintro ⟨rfl, -⟩; exact (S.splitA_eq_zero_of_vertex hB hG).1
  cases b <;> simp only [steinWeissRealization, IsFaithfulRealization, mul_apply_eq_comp,
    f1, f3] at hb ⊢
  · rcases hb with hb | hb
    · exact ⟨fun h' => h' hb, fun h' _ => h'⟩
    · exact ⟨fun _ => vtx hb, fun h' _ => h'⟩
  · rcases hb with hb | hb
    · exact ⟨fun h' => h' hb, fun h' _ => h'⟩
    · exact ⟨fun _ => vtx hb, fun h' _ => h'⟩

private theorem sw_high_zero (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p)
    {b : Bool} (hb : IsFaithfulRealization p s k 0 true b) :
    S.steinWeissRealization s 0 true b ((S.wittPair.sympQ ^ k) G) = 0 ↔ S.splitAd s G = 0 := by
  obtain ⟨-, -, -, -, f5, -, f7, -⟩ := S.rowParts_cell_eq_zero_iff hB hG h
  have vtx : s = p ∧ k = 0 → S.splitAd s G = 0 := by
    rintro ⟨rfl, -⟩; exact (S.splitA_eq_zero_of_vertex hB hG).2
  cases b <;> simp only [steinWeissRealization, IsFaithfulRealization, mul_apply_eq_comp,
    f5, f7] at hb ⊢
  · rcases hb with hb | hb
    · exact ⟨fun h' => h' hb, fun h' _ => h'⟩
    · exact ⟨fun _ => vtx hb, fun h' _ => h'⟩
  · rcases hb with hb | hb
    · exact ⟨fun h' => h' hb, fun h' _ => h'⟩
    · exact ⟨fun _ => vtx hb, fun h' _ => h'⟩

private theorem sw_low (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G) (h : s + k ≤ p)
    (b : Bool) :
    (S.steinWeissRealization s 1 false b ((S.wittPair.sympQ ^ k) G) = 0 ↔
      S.splitB s G = 0) ∧
    (S.steinWeissRealization s 0 false b ((S.wittPair.sympQ ^ k) G) = 0 ↔ S.splitBd G = 0) := by
  obtain ⟨-, f2, -, f4, -, f6, -, f8⟩ := S.rowParts_cell_eq_zero_iff hB hG h
  cases b <;> simp only [steinWeissRealization, mul_apply_eq_comp, f2, f4, f6, f8, and_self]

/-- **[BDeSELS17, Theorem 1], in the spinor model**: a function `F` with values in the cell
`S^{s+2k}_s` is quaternionic monogenic iff it is a null solution of the four Stein–Weiss
gradients `D_{1,±}`, `D_{2,±}`, each read through any of its faithful realizations. -/
theorem isQuaternionicMonogenic_iff_steinWeiss (hB : S.SpinDegreeBounded) (hG : S.IsLowest s G)
    (h : s + k ≤ p) (c : Fin 2 → Bool → Bool)
    (hc : ∀ i ε, IsFaithfulRealization p s k i ε (c i ε)) :
    S.IsQuaternionicMonogenic ((S.wittPair.sympQ ^ k) G) ↔
      ∀ i ε, S.steinWeissRealization s i ε (c i ε) ((S.wittPair.sympQ ^ k) G) = 0 := by
  rw [S.parts_iff hB hG h]
  have e10 := S.sw_high_zero hB hG h (hc 0 true)
  have e11 := S.sw_high_one hB hG h (hc 1 true)
  have e00 := (S.sw_low hB hG h (c 0 false)).2
  have e01 := (S.sw_low hB hG h (c 1 false)).1
  constructor
  · rintro ⟨ha, hb, had, hbd⟩ i ε
    fin_cases i <;> cases ε
    · exact e00.2 hbd
    · exact e10.2 had
    · exact e01.2 hb
    · exact e11.2 ha
  · intro hall
    exact ⟨e11.1 (hall 1 true), e01.1 (hall 1 false), e10.1 (hall 0 true), e00.1 (hall 0 false)⟩

end SteinWeiss

/-- **[BDeSELS17, Lemma 6]**, the linear algebra of its proof: if `π₁ + π₂ = π̃₁ + π̃₂` (the
projection on the isotypic component `2U_{j±1}`, independent of the decomposition
`V_c = W₁ ⊕ W₂`) and the images of `π₁`, `π₂` (of `π̃₁`, `π̃₂`) are independent (the summands
`U_{1,j±1}`, `U_{2,j±1}`), then `π₁`, `π₂` and `π̃₁`, `π̃₂` have the same common kernel. -/
theorem ker_inf_ker_eq_of_add_eq {E X : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup X]
    [Module ℂ X] {π₁ π₂ π₁' π₂' : E →ₗ[ℂ] X}
    (h : Disjoint (LinearMap.range π₁) (LinearMap.range π₂))
    (h' : Disjoint (LinearMap.range π₁') (LinearMap.range π₂')) (hsum : π₁ + π₂ = π₁' + π₂') :
    LinearMap.ker π₁ ⊓ LinearMap.ker π₂ = LinearMap.ker π₁' ⊓ LinearMap.ker π₂' := by
  have key : ∀ {a b : E →ₗ[ℂ] X}, Disjoint (LinearMap.range a) (LinearMap.range b) →
      LinearMap.ker a ⊓ LinearMap.ker b = LinearMap.ker (a + b) := fun {a b} hab => by
    ext x
    simp only [Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply]
    refine ⟨fun ⟨h1, h2⟩ => by rw [h1, h2, add_zero], fun h0 => ?_⟩
    have e : a x = -b x := eq_neg_of_add_eq_zero_left h0
    have hm : a x ∈ LinearMap.range a ⊓ LinearMap.range b :=
      ⟨LinearMap.mem_range_self a x, by rw [e]; exact neg_mem (LinearMap.mem_range_self b x)⟩
    rw [hab.eq_bot, Submodule.mem_bot] at hm
    exact ⟨hm, by rw [← neg_eq_zero, ← e, hm]⟩
  rw [key h, key h', hsum]

end DiracWeylSystem

end ClassicalAnalysis
