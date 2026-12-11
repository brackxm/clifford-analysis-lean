/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Two anticommuting self-adjoint involutions

The operator algebra behind F. Brackx–B. De Knock–H. De Schepper–N. De Schepper–F. Sommen, *A new
Hilbert transform in Hermitean Clifford analysis* [BDKDeSDeSS07]: on a complex inner product space,
two self-adjoint involutions `U`, `V` (`U² = V² = 1`) that anticommute (`UV = −VU`), the paper's
`H_X`, `H_X|` (`AnticommInvolutions`). Then

* `K = iUV` (`kOp`) is a self-adjoint involution anticommuting with `U` and `V`, an isometry;
* `H_Z = ½(U + iV)`, `H_{Z†} = −½(U − iV)` (`hZOp`, `hZdOp`) are isotropic,
  `H_Z H_{Z†} + H_{Z†} H_Z = −1`,
  `H_Z H_{Z†} − H_{Z†} H_Z = K`, `½(1 + K) = −H_{Z†}H_Z`, `½(1 − K) = −H_Z H_{Z†}`, and for the
  Hermitian inner product `H_Z* = −H_{Z†}`;
* the "Hardy spaces" `{Uf = f}` (`fixedSpace`) have orthogonal complement `{Uf = −f}`, those of `U`
  and `V` meet in `0`; `K² = {Kf = f} = ker H_{Z†}`, `(K²)^⊥ = {Kf = −f} = ker H_Z`, and the
  characterizations of `{Uf = f}` through `K`; the matching of the two decompositions;
* an operator `T` anticommuting with `U` and `V` commutes with `K`;
* the Hardy projections `C⁺ = ½(1 + U)`, `C⁻ = C⁺ − 1`, `C|^±` likewise for `V`:
  `½K = [C⁺, iC|⁺] = [C⁻, iC|⁻]` and `C^± ± iC|^± = …`;
* `starProjection_eigenSpace_one` — the orthogonal projection onto `{Tf = f}` is `½(1 + T)`, onto
  its complement `½(1 − T)`, `T` a self-adjoint involution.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ComplexInnerProductSpace

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Two anticommuting self-adjoint involutions.** -/
structure AnticommInvolutions (U V : E →L[ℂ] E) : Prop where
  U_U : ∀ f, U (U f) = f
  V_V : ∀ f, V (V f) = f
  U_V : ∀ f, U (V f) = -V (U f)
  inner_U : ∀ f g, ⟪U f, g⟫ = ⟪f, U g⟫
  inner_V : ∀ f g, ⟪V f, g⟫ = ⟪f, V g⟫

/-- `K = iUV`. -/
def kOp (U V : E →L[ℂ] E) : E →L[ℂ] E := Complex.I • (U.comp V)

/-- `H_Z = ½(U + iV)`. -/
def hZOp (U V : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (U + Complex.I • V)

/-- `H_{Z†} = −½(U − iV)`. -/
def hZdOp (U V : E →L[ℂ] E) : E →L[ℂ] E := (-1 / 2 : ℂ) • (U - Complex.I • V)

/-- The subspace `{f | T f = c f}`. -/
def eigenSpace (T : E →L[ℂ] E) (c : ℂ) : Submodule ℂ E :=
  LinearMap.ker (T - c • (1 : E →L[ℂ] E)).toLinearMap

theorem mem_eigenSpace {T : E →L[ℂ] E} {c : ℂ} {f : E} : f ∈ eigenSpace T c ↔ T f = c • f := by
  simp [eigenSpace, sub_eq_zero]

variable {U V : E →L[ℂ] E}

theorem kOp_apply (f : E) : kOp U V f = Complex.I • U (V f) := rfl

theorem hZOp_apply (f : E) : hZOp U V f = (1 / 2 : ℂ) • (U f + Complex.I • V f) := rfl

theorem hZdOp_apply (f : E) : hZdOp U V f = (-1 / 2 : ℂ) • (U f - Complex.I • V f) := rfl

/-- The range of `T`. -/
def rangeOp (T : E →L[ℂ] E) : Submodule ℂ E := LinearMap.range T.toLinearMap

private theorem mem_rangeOp {T : E →L[ℂ] E} {f : E} : f ∈ rangeOp T ↔ ∃ g, T g = f := Iff.rfl

namespace AnticommInvolutions

variable (h : AnticommInvolutions U V)
include h

private theorem V_U (f : E) : V (U f) = -U (V f) := by rw [h.U_V, neg_neg]

/-- Normal ordering: `U` before `V`, `U² = V² = 1`, `I² = −1`. -/
macro "aci_nf" h:term : tactic => `(tactic| (
  simp only [kOp_apply, hZOp_apply, hZdOp_apply, map_smul, map_add, map_sub, map_neg,
    smul_add, smul_sub, smul_neg, smul_smul, AnticommInvolutions.V_U $h,
    AnticommInvolutions.U_U $h, AnticommInvolutions.V_V $h, neg_neg, Complex.I_mul_I, neg_one_smul]
  try first
    | module
    | (ring_nf; (try simp only [Complex.I_sq, neg_smul, one_smul, smul_neg, neg_neg]); module)))

theorem kOp_kOp (f : E) : kOp U V (kOp U V f) = f := by aci_nf h

theorem U_kOp (f : E) : U (kOp U V f) = -kOp U V (U f) := by aci_nf h

theorem V_kOp (f : E) : V (kOp U V f) = -kOp U V (V f) := by aci_nf h

theorem inner_kOp (f g : E) : ⟪kOp U V f, g⟫ = ⟪f, kOp U V g⟫ := by
  rw [kOp_apply, kOp_apply, inner_smul_left, inner_smul_right, h.inner_U, h.inner_V, h.V_U,
    inner_neg_right, Complex.conj_I]
  ring

theorem inner_U_U (f g : E) : ⟪U f, U g⟫ = ⟪f, g⟫ := by rw [h.inner_U, h.U_U]

theorem inner_V_V (f g : E) : ⟪V f, V g⟫ = ⟪f, g⟫ := by rw [h.inner_V, h.V_V]

theorem inner_kOp_kOp (f g : E) : ⟪kOp U V f, kOp U V g⟫ = ⟪f, g⟫ := by
  rw [h.inner_kOp, h.kOp_kOp]

omit h in
theorem norm_of_inner {T : E →L[ℂ] E} (hT : ∀ f g, ⟪T f, T g⟫ = ⟪f, g⟫) (f : E) :
    ‖T f‖ = ‖f‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ), hT]

/-- **`H_Z* = −H_{Z†}`** for the Hermitian inner product. -/
theorem inner_hZOp (f g : E) : ⟪hZOp U V f, g⟫ = ⟪f, -hZdOp U V g⟫ := by
  simp only [hZOp_apply, hZdOp_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_sub_right, inner_neg_right, h.inner_U, h.inner_V, Complex.conj_I, map_div₀, map_one,
    map_ofNat]
  ring

theorem hZOp_hZOp (f : E) : hZOp U V (hZOp U V f) = 0 := by aci_nf h

theorem hZdOp_hZdOp (f : E) : hZdOp U V (hZdOp U V f) = 0 := by aci_nf h

theorem hZOp_hZdOp_add (f : E) : hZOp U V (hZdOp U V f) + hZdOp U V (hZOp U V f) = -f := by
  aci_nf h

theorem hZOp_hZdOp_sub (f : E) : hZOp U V (hZdOp U V f) - hZdOp U V (hZOp U V f) = kOp U V f := by
  aci_nf h

theorem hZOp_hZdOp_sub' (f : E) : hZOp U V (hZdOp U V f) - hZdOp U V (hZOp U V f) =
    (1 / 2 : ℂ) • (Complex.I • U (V f) - Complex.I • V (U f)) := by aci_nf h

theorem half_add_kOp (f : E) : (1 / 2 : ℂ) • (f + kOp U V f) = -hZdOp U V (hZOp U V f) := by
  aci_nf h

theorem half_sub_kOp (f : E) : (1 / 2 : ℂ) • (f - kOp U V f) = -hZOp U V (hZdOp U V f) := by
  aci_nf h

end AnticommInvolutions

/-! ## Projections and the spaces -/

/-- `½(1 + T)`. -/
def pPlus (T : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (1 + T)

/-- `½(1 − T)`. -/
def pMinus (T : E →L[ℂ] E) : E →L[ℂ] E := (1 / 2 : ℂ) • (1 - T)

theorem pPlus_apply (T : E →L[ℂ] E) (f : E) : pPlus T f = (1 / 2 : ℂ) • (f + T f) := rfl

theorem pMinus_apply (T : E →L[ℂ] E) (f : E) : pMinus T f = (1 / 2 : ℂ) • (f - T f) := rfl

/-- **The orthogonal complement of `{Tf = f}`** is `{Tf = −f}`, `T` a self-adjoint involution. -/
theorem mem_orthogonal_eigenSpace_one {T : E →L[ℂ] E} (hT : ∀ f, T (T f) = f)
    (hs : ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) {f : E} : f ∈ (eigenSpace T 1)ᗮ ↔ T f = -f := by
  constructor
  · intro hf
    set a := pPlus T f
    have ha : a ∈ eigenSpace T 1 := mem_eigenSpace.2 (by
      simp only [a, pPlus_apply, map_smul, map_add, hT, one_smul]; module)
    have h0 : ⟪a, f⟫ = 0 := Submodule.inner_right_of_mem_orthogonal ha hf
    have hab : ⟪a, pMinus T f⟫ = 0 := by
      have e : ⟪a, pMinus T f⟫ = -⟪a, pMinus T f⟫ := by
        conv_lhs => rw [← (mem_eigenSpace.1 ha).trans (one_smul ℂ a), hs]
        rw [← inner_neg_right]
        congr 1
        simp only [pMinus_apply, map_smul, map_sub, hT]; module
      linear_combination e / 2
    have haa : ⟪a, a⟫ = 0 := by
      have : f = a + pMinus T f := by simp only [a, pPlus_apply, pMinus_apply]; module
      rw [this, inner_add_right, hab, add_zero] at h0
      exact h0
    have ha0 : a = 0 := inner_self_eq_zero.1 haa
    have := congrArg (fun x => (2 : ℂ) • x) ha0
    simp only [a, pPlus_apply, smul_smul, smul_zero] at this
    norm_num at this
    exact eq_neg_of_add_eq_zero_right this
  · intro hf u hu
    have e : ⟪u, f⟫ = -⟪u, f⟫ := by
      conv_lhs => rw [← (mem_eigenSpace.1 hu).trans (one_smul ℂ u), hs, hf, inner_neg_right]
    linear_combination e / 2

theorem isClosed_eigenSpace (T : E →L[ℂ] E) (c : ℂ) : IsClosed (eigenSpace T c : Set E) :=
  ContinuousLinearMap.isClosed_ker _

instance [CompleteSpace E] (T : E →L[ℂ] E) (c : ℂ) : CompleteSpace (eigenSpace T c) :=
  (isClosed_eigenSpace T c).completeSpace_coe

/-- **The orthogonal projection onto `{Tf = f}` is `½(1 + T)`**, `T` a self-adjoint involution. -/
theorem starProjection_eigenSpace_one [CompleteSpace E] {T : E →L[ℂ] E} (hT : ∀ f, T (T f) = f)
    (hs : ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) (f : E) : (eigenSpace T 1).starProjection f = pPlus T f := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_eigenSpace.2 ?_) fun g hg => ?_
  · simp only [pPlus_apply, map_smul, map_add, hT, one_smul]; module
  · have hm : f - pPlus T f ∈ (eigenSpace T 1)ᗮ := (mem_orthogonal_eigenSpace_one hT hs).2 (by
      simp only [pPlus_apply, map_sub, map_smul, map_add, hT]; module)
    exact inner_eq_zero_symm.1 (hm g hg)

/-- **The orthogonal projection onto `{Tf = f}^⊥` is `½(1 − T)`**. -/
theorem starProjection_orthogonal_eigenSpace_one [CompleteSpace E] {T : E →L[ℂ] E}
    (hT : ∀ f, T (T f) = f) (hs : ∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) (f : E) :
    (eigenSpace T 1)ᗮ.starProjection f = pMinus T f := by
  rw [Submodule.starProjection_orthogonal_val, starProjection_eigenSpace_one hT hs, pPlus_apply,
    pMinus_apply]
  module

theorem eigenSpace_one_inf_eq_bot (h : AnticommInvolutions U V) :
    eigenSpace U 1 ⊓ eigenSpace V 1 = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  obtain ⟨hU, hV⟩ := Submodule.mem_inf.1 hf
  rw [mem_eigenSpace, one_smul] at hU hV
  have hK : kOp U V f = Complex.I • f := by rw [kOp_apply, hV, hU]
  have := h.kOp_kOp f
  rw [hK, map_smul, hK, smul_smul, Complex.I_mul_I, neg_one_smul] at this
  have h2 : (2 : ℂ) • f = 0 := by rw [two_smul]; nth_rw 1 [← this]; exact neg_add_cancel f
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

namespace AnticommInvolutions

variable (h : AnticommInvolutions U V)
include h

theorem pPlus_kOp_idem (f : E) : pPlus (kOp U V) (pPlus (kOp U V) f) = pPlus (kOp U V) f := by
  simp only [pPlus_apply]; aci_nf h

theorem pMinus_kOp_idem (f : E) : pMinus (kOp U V) (pMinus (kOp U V) f) = pMinus (kOp U V) f := by
  simp only [pMinus_apply]; aci_nf h

theorem pPlus_pMinus_kOp (f : E) : pPlus (kOp U V) (pMinus (kOp U V) f) = 0 ∧
    pMinus (kOp U V) (pPlus (kOp U V) f) = 0 := by
  simp only [pPlus_apply, pMinus_apply]; constructor <;> aci_nf h

theorem inner_pPlus_pMinus_kOp (f g : E) :
    ⟪pPlus (kOp U V) f, pMinus (kOp U V) g⟫ = 0 := by
  have : pMinus (kOp U V) g = -kOp U V (pMinus (kOp U V) g) := by
    simp only [pMinus_apply]; aci_nf h
  have e : ⟪pPlus (kOp U V) f, pMinus (kOp U V) g⟫ = -⟪pPlus (kOp U V) f, pMinus (kOp U V) g⟫ := by
    conv_lhs => rw [this, inner_neg_right, ← h.inner_kOp]
    congr 2
    simp only [pPlus_apply]; aci_nf h
  linear_combination e / 2

omit h in
theorem mem_rangeOp_pPlus_iff {T : E →L[ℂ] E} (hT : ∀ f, T (T f) = f) {f : E} :
    f ∈ rangeOp (pPlus T) ↔ T f = f := by
  constructor
  · rintro ⟨g, rfl⟩; simp only [ContinuousLinearMap.coe_coe, pPlus_apply, map_smul, map_add, hT]
    module
  · intro hf; exact ⟨f, by simp only [ContinuousLinearMap.coe_coe, pPlus_apply, hf]; module⟩

omit h in
theorem mem_rangeOp_pMinus_iff {T : E →L[ℂ] E} (hT : ∀ f, T (T f) = f) {f : E} :
    f ∈ rangeOp (pMinus T) ↔ T f = -f := by
  constructor
  · rintro ⟨g, rfl⟩; simp only [ContinuousLinearMap.coe_coe, pMinus_apply, map_smul, map_sub, hT]
    module
  · intro hf; exact ⟨f, by simp only [ContinuousLinearMap.coe_coe, pMinus_apply, hf]; module⟩

/-- `Kf = −iVf` iff `Uf = f`. -/
theorem kOp_eq_iff_U (f : E) : kOp U V f = -(Complex.I • V f) ↔ U f = f := by
  rw [kOp_apply, h.U_V, smul_neg, neg_inj]
  constructor
  · intro e
    have e' := congrArg (fun x => (-Complex.I) • V x) e
    simpa only [map_smul, h.V_V, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using e'
  · intro e; rw [e]

theorem kOp_eq_iff_U_neg (f : E) : kOp U V f = Complex.I • V f ↔ U f = -f := by
  rw [kOp_apply, h.U_V, smul_neg, neg_eq_iff_eq_neg, ← smul_neg, ← map_neg]
  constructor
  · intro e
    have e' := congrArg (fun x => (-Complex.I) • V x) e
    simpa only [map_smul, h.V_V, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using e'
  · intro e; rw [e]

theorem kOp_eq_iff_V (f : E) : kOp U V f = Complex.I • U f ↔ V f = f := by
  rw [kOp_apply]
  constructor
  · intro e
    have e' := congrArg (fun x => (-Complex.I) • U x) e
    simpa only [map_smul, h.U_U, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using e'
  · intro e; rw [e]

theorem kOp_eq_iff_V_neg (f : E) : kOp U V f = -(Complex.I • U f) ↔ V f = -f := by
  rw [kOp_apply, ← smul_neg, ← map_neg]
  constructor
  · intro e
    have e' := congrArg (fun x => (-Complex.I) • U x) e
    simpa only [map_smul, map_neg, h.U_U, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
      smul_neg] using e'
  · intro e; rw [e]

/-- **`ker H_{Z†} = {Kf = f}`.** -/
theorem hZdOp_eq_zero_iff (f : E) : hZdOp U V f = 0 ↔ kOp U V f = f := by
  rw [hZdOp_apply, smul_eq_zero, or_iff_right (by norm_num), sub_eq_zero, kOp_apply]
  constructor
  · intro e; rw [← map_smul, ← e, h.U_U]
  · intro e
    have e' := congrArg U e
    rwa [map_smul, h.U_U, eq_comm] at e'

/-- **`ker H_Z = {Kf = −f}`.** -/
theorem hZOp_eq_zero_iff (f : E) : hZOp U V f = 0 ↔ kOp U V f = -f := by
  rw [hZOp_apply, smul_eq_zero, or_iff_right (by norm_num), add_eq_zero_iff_eq_neg, kOp_apply]
  constructor
  · intro e; rw [← map_smul, show Complex.I • V f = -U f by rw [e, neg_neg], map_neg, h.U_U]
  · intro e
    have e' := congrArg U e
    rw [map_smul, h.U_U, map_neg] at e'
    rw [e', neg_neg]

/-- **`k ∈ K²` iff `U k ∈ (K²)^⊥`**, and the three companions. -/
private theorem kOp_U_iff (f : E) : (kOp U V (U f) = -U f ↔ kOp U V f = f) ∧
    (kOp U V (V f) = -V f ↔ kOp U V f = f) ∧ (kOp U V (U f) = U f ↔ kOp U V f = -f) ∧
    (kOp U V (V f) = V f ↔ kOp U V f = -f) := by
  have hu : kOp U V (U f) = -U (kOp U V f) := by aci_nf h
  have hv : kOp U V (V f) = -V (kOp U V f) := by aci_nf h
  have inj : ∀ {T : E →L[ℂ] E}, (∀ f, T (T f) = f) → ∀ {a b : E}, T a = T b ↔ a = b :=
    fun {T} hT a b => ⟨fun e => by simpa [hT] using congrArg T e, fun e => by rw [e]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu, neg_inj, inj h.U_U]
  · rw [hv, neg_inj, inj h.V_V]
  · rw [hu, neg_eq_iff_eq_neg, ← map_neg, inj h.U_U]
  · rw [hv, neg_eq_iff_eq_neg, ← map_neg, inj h.V_V]

/-- **The matching of the decompositions** (5.2)–(5.5) and its companions: with
`h_k = Q⁺P⁺f`, `g_k = Q⁺P⁻f`, `h_ℓ = Q⁻P⁺f`, `g_ℓ = Q⁻P⁻f` (`P^± = ½(1 ± U)`, `Q^± = ½(1 ± K)`). -/
theorem decomp_KP (f : E) :
    let hk := pPlus (kOp U V) (pPlus U f); let gk := pPlus (kOp U V) (pMinus U f)
    let hl := pMinus (kOp U V) (pPlus U f); let gl := pMinus (kOp U V) (pMinus U f)
    f = hk + gk + hl + gl ∧ U f = hk - gk + hl - gl ∧ kOp U V f = hk + gk - hl - gl ∧
      U (kOp U V f) = Complex.I • V f ∧ Complex.I • V f = -hk + gk + hl - gl ∧
      U hk = hl ∧ U gk = -gl ∧ U hl = hk ∧ U gl = -gk ∧
      kOp U V hk = hk ∧ kOp U V gk = gk ∧ kOp U V hl = -hl ∧ kOp U V gl = -gl ∧
      hZOp U V f = hl - gl ∧ hZdOp U V f = gk - hk ∧
      hk = (1 / 4 : ℂ) • (f + U f + kOp U V f - U (kOp U V f)) ∧
      gk = (1 / 4 : ℂ) • (f - U f + kOp U V f + U (kOp U V f)) ∧
      hl = (1 / 4 : ℂ) • (f + U f - kOp U V f + U (kOp U V f)) ∧
      gl = (1 / 4 : ℂ) • (f - U f - kOp U V f - U (kOp U V f)) := by
  intro hk gk hl gl
  simp only [hk, gk, hl, gl, pPlus_apply, pMinus_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> aci_nf h

/-- **The second matching** (5.6)–(5.9): `k_h = P⁺Q⁺f`, `k_g = P⁻Q⁺f`, `ℓ_h = P⁺Q⁻f`,
`ℓ_g = P⁻Q⁻f`. -/
theorem decomp_PK (f : E) :
    let kh := pPlus U (pPlus (kOp U V) f); let kg := pMinus U (pPlus (kOp U V) f)
    let lh := pPlus U (pMinus (kOp U V) f); let lg := pMinus U (pMinus (kOp U V) f)
    f = kh + kg + lh + lg ∧ U f = kh - kg + lh - lg ∧ kOp U V f = kh + kg - lh - lg ∧
      Complex.I • V f = kh - kg - lh + lg ∧
      U kh = kh ∧ U kg = -kg ∧ U lh = lh ∧ U lg = -lg ∧
      kOp U V kh = kg ∧ kOp U V kg = kh ∧ kOp U V lh = -lg ∧ kOp U V lg = -lh ∧
      hZOp U V f = kh - kg ∧ hZdOp U V f = lg - lh ∧
      kh = (1 / 4 : ℂ) • (f + U f + kOp U V f + U (kOp U V f)) ∧
      kg = (1 / 4 : ℂ) • (f - U f + kOp U V f - U (kOp U V f)) ∧
      lh = (1 / 4 : ℂ) • (f + U f - kOp U V f - U (kOp U V f)) ∧
      lg = (1 / 4 : ℂ) • (f - U f - kOp U V f + U (kOp U V f)) := by
  intro kh kg lh lg
  simp only [kh, kg, lh, lg, pPlus_apply, pMinus_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> aci_nf h

/-- **`T` anticommuting with `U` and `V`** commutes with `K`, maps `{Uf = ±f}` to `{Uf = ∓f}`,
and the analytic signal `A = f + Uf` has `UA = A`, `U(TA) = −TA`. -/
theorem anticomm_T {T : E →L[ℂ] E} (hTU : ∀ f, U (T f) = -T (U f)) (hTV : ∀ f, V (T f) = -T (V f))
    (f : E) : kOp U V (T f) = T (kOp U V f) ∧ (U f = f → U (T f) = -T f) ∧
      (U f = -f → U (T f) = T f) ∧ U (f + U f) = f + U f ∧
      U (T (f + U f)) = -T (f + U f) := by
  refine ⟨?_, fun e => by rw [hTU, e], fun e => by rw [hTU, e, map_neg, neg_neg], by
    rw [map_add, h.U_U, add_comm], by rw [hTU, map_add, h.U_U, add_comm]⟩
  rw [kOp_apply, kOp_apply, hTV, map_neg, hTU, neg_neg, map_smul]

/-- **Proposition 7.1–7.2**: with `C^± = ±½ + ½U`, `C|^± = ±½ + ½V`, `½K = [C⁺, iC|⁺] = [C⁻, iC|⁻]`
and `C^± ± iC|^±` through `H_Z`, `H_{Z†}`. -/
theorem cauchy_commutator (f : E) :
    (1 / 2 : ℂ) • kOp U V f = pPlus U (Complex.I • pPlus V f) - Complex.I • pPlus V (pPlus U f) ∧
    (1 / 2 : ℂ) • kOp U V f = (pPlus U - 1) (Complex.I • (pPlus V - 1) f) -
      Complex.I • (pPlus V - 1) ((pPlus U - 1) f) ∧
    pPlus U f + Complex.I • pPlus V f = ((1 + Complex.I) / 2) • f + hZOp U V f ∧
    pPlus U f - Complex.I • pPlus V f = ((1 - Complex.I) / 2) • f - hZdOp U V f ∧
    (pPlus U - 1) f + Complex.I • (pPlus V - 1) f = -(((1 + Complex.I) / 2) • f) + hZOp U V f ∧
    (pPlus U - 1) f - Complex.I • (pPlus V - 1) f = -(((1 - Complex.I) / 2) • f) - hZdOp U V f := by
  simp only [sub_apply, one_apply_eq_self, pPlus_apply]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> aci_nf h

/-- **Theorem 5.1 (a)(iii)**: `Kf = f` iff `H_Z f = Uf = iVf`. -/
theorem kOp_eq_self_iff (f : E) :
    kOp U V f = f ↔ hZOp U V f = U f ∧ U f = Complex.I • V f := by
  rw [← h.hZdOp_eq_zero_iff, hZdOp_apply, smul_eq_zero, or_iff_right (by norm_num), sub_eq_zero]
  constructor
  · intro e; refine ⟨?_, e⟩; rw [hZOp_apply, ← e]; module
  · exact fun e => e.2

/-- **Theorem 5.1 (b)(iii)**: `Kf = −f` iff `H_{Z†} f = −Uf = iVf`. -/
theorem kOp_eq_neg_iff (f : E) :
    kOp U V f = -f ↔ hZdOp U V f = -U f ∧ -U f = Complex.I • V f := by
  rw [← h.hZOp_eq_zero_iff, hZOp_apply, smul_eq_zero, or_iff_right (by norm_num),
    add_eq_zero_iff_eq_neg]
  constructor
  · intro e
    have e' : -U f = Complex.I • V f := by rw [e, neg_neg]
    refine ⟨?_, e'⟩; rw [hZdOp_apply, ← e']; module
  · intro e; rw [← e.2, neg_neg]

/-- **Corollary 5.3**: `U`, `V` exchange `K² = {Kf = f}` and `(K²)^⊥ = {Kf = −f}`. -/
theorem mem_rangeOp_kOp_iff (f : E) :
    (f ∈ rangeOp (pPlus (kOp U V)) ↔ U f ∈ rangeOp (pMinus (kOp U V))) ∧
    (f ∈ rangeOp (pPlus (kOp U V)) ↔ V f ∈ rangeOp (pMinus (kOp U V))) ∧
    (f ∈ rangeOp (pMinus (kOp U V)) ↔ U f ∈ rangeOp (pPlus (kOp U V))) ∧
    (f ∈ rangeOp (pMinus (kOp U V)) ↔ V f ∈ rangeOp (pPlus (kOp U V))) := by
  simp only [mem_rangeOp_pPlus_iff h.kOp_kOp, mem_rangeOp_pMinus_iff h.kOp_kOp]
  obtain ⟨h1, h2, h3, h4⟩ := h.kOp_U_iff f
  exact ⟨h1.symm, h2.symm, h3.symm, h4.symm⟩

/-- `L² = K² ⊕⊥ (K²)^⊥`: `f = ½(1 + K)f + ½(1 − K)f`, the parts orthogonal. -/
theorem kOp_decomp (f : E) : f = pPlus (kOp U V) f + pMinus (kOp U V) f ∧
    ⟪pPlus (kOp U V) f, pMinus (kOp U V) f⟫ = 0 :=
  ⟨by simp only [pPlus_apply, pMinus_apply]; module, h.inner_pPlus_pMinus_kOp f f⟩

end AnticommInvolutions

end ClassicalAnalysis
