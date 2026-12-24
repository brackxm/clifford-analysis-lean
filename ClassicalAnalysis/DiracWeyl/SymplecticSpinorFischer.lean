/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicOspLowestWeight
public import ClassicalAnalysis.DiracWeyl.QuaternionicOspFischer

/-!
# The Fischer decomposition of `H^S_{a,b} ⊗ 𝕊^r_r` into `osp(4|2)`-monogenics

[BDeSELS18, §§2, 5]. Generalised symmetries and [BDeSELS18, Lemma 1]
(`IsGeneralisedSymmetry`, `IsGeneralisedSymmetry.commutator`); the Fischer decomposition for a
finite family of adjoint pairs (`sup_ker_iSup_map_adjoint_eq`); an eigenvector in a sum of
eigenvector spaces (`mem_iSup_of_le_eigenspace`). In the polynomial model `ℂ[z, z̄] ⊗ A` (`A`
finite-dimensional with anticommuting square roots `𝔊` of `−1`, skew for the inner product
`(·, ·)_b` of a basis `b`, so that the Fischer form `⟨·, ·⟩` makes every raising operator of
`osp(4|2)` adjoint to a lowering one):

* **the adjoints**: `z^J ↔ ∂_z^J`, `z^{†J} ↔ ∂_z^{†J}`, `Q ↔ P`, `𝓔† ↔ 𝓔`, `|z|² ↔ Δ/4`
  (`hPolyFischerForm_twistHz`, …), so every raising operator of `osp(4|2)` has a lowering adjoint
  (`ospRaising_adjoint`), and the raising words on two cells `S^r_{a,b}` of different bidegree or
  spin degree are orthogonal (`raisingSpan_ospCellS_orthogonal`);
* `H^S_{a,b} ⊗ 𝕊^r_r` (`ospHarmCell`), the sixteen components `S^{r,α}_{a,b}` of [BDeSELS16, p. 21]
  with their shifts (`ospShift`, `ospWordOp`, `ospSummand`), lying in it
  (`ospWordOp_mem_ospHarmCell`);
* **`S⁰_{a,b} = 0` for `(a, b) ≠ (0, 0)`** (`ospCellS_zero_eq_bot`);
* the two components `S^{r,5}`, `S^{r,6}` of the source `S^r_{a−1,b−1}`: a combination in the kernel
  of their matrix under `∂_z†∂_z`, `∂_z^{†J}∂_z^J` vanishes (`ospWordExpr_five_six_comb_eq_zero`),
  and they are independent where the determinant does not vanish
  (`eq_zero_of_ospWordExpr_five_add_six`);
* **the directness of [BDeSELS18, Theorem 3], corrected** (`iSupIndep_ospSummandCorr`): the
  components are independent once `S^{r,6}_{a,b}` is dropped for `r = p`, `a = b`, and also for
  `r = b = 1` (`OspDegenerate`), where the matrix is singular as well.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset TensorProduct

namespace ClassicalAnalysis

/-- **`Δ = 4 ∑ⱼ ∂_{zⱼ}∂_{z̄ⱼ}`** in a Dirac–Weyl system. -/
theorem DiracWeylSystem.laplacian_eq_sum {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.laplacian = (4 : ℂ) • ∑ j, S.dz j * S.dzc j := by
  rw [S.laplacian_eq, DiracWeylSystem.hDirac, DiracWeylSystem.hDiracDagger,
    DiracWeylSystem.sum_mul_sum_anticomm _ _ _ _ (fun j k => (S.witt_commute_dz k j).symm)
    (fun j k => (S.wittDagger_commute_dzc j k).symm) S.dz_mul_dzc]
  have h : ∀ j k, (S.wittDagger j * S.witt k + S.witt k * S.wittDagger j) * (S.dz j * S.dzc k) =
      if j = k then S.dz j * S.dzc j else 0 := by
    intro j k
    rw [add_comm, S.witt_mul_wittDagger_add k j]
    split_ifs with h1 h2 h2
    · subst h1; rw [one_mul]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rw [zero_mul]
  simp_rw [h, sum_ite_eq, mem_univ, ite_true]


/-! ## Generalised symmetries -/

/-- **A generalised symmetry `φ` of `D`** [BDeSELS18, Definition 1]: `[φ, D] = ψ D` for some `ψ`;
a (proper) symmetry when `[φ, D] = 0`. -/
def IsGeneralisedSymmetry {R : Type*} [Ring R] (D φ : R) : Prop :=
  ∃ ψ : R, φ * D - D * φ = ψ * D

/-- **[BDeSELS18, Lemma 1]**: the commutator of two generalised symmetries is a generalised
symmetry. -/
theorem IsGeneralisedSymmetry.commutator {R : Type*} [Ring R] {D φ₁ φ₂ : R}
    (h₁ : IsGeneralisedSymmetry D φ₁) (h₂ : IsGeneralisedSymmetry D φ₂) :
    IsGeneralisedSymmetry D (φ₁ * φ₂ - φ₂ * φ₁) := by
  obtain ⟨ψ₁, e₁⟩ := h₁
  obtain ⟨ψ₂, e₂⟩ := h₂
  refine ⟨ψ₁ * φ₂ - ψ₁ * ψ₂ + φ₁ * ψ₂ - ψ₂ * φ₁ + ψ₂ * ψ₁ - φ₂ * ψ₁, ?_⟩
  have d₁ : D * φ₁ = φ₁ * D - ψ₁ * D := by rw [← e₁]; abel
  have d₂ : D * φ₂ = φ₂ * D - ψ₂ * D := by rw [← e₂]; abel
  have key : (φ₁ * φ₂ - φ₂ * φ₁) * D - D * (φ₁ * φ₂ - φ₂ * φ₁) =
      φ₁ * (φ₂ * D - D * φ₂) + (φ₁ * D - D * φ₁) * φ₂ - φ₂ * (φ₁ * D - D * φ₁) -
        (φ₂ * D - D * φ₂) * φ₁ := by noncomm_ring
  rw [key, e₁, e₂, mul_assoc ψ₁ D φ₂, mul_assoc ψ₂ D φ₁, d₁, d₂]
  noncomm_ring

/-- **The Fischer decomposition for a finite family of adjoint pairs**:
`V = (V ∩ ⋂ᵢ ker Tᵢ) + ∑ᵢ Sᵢ(Wᵢ)` when `Sᵢ` is adjoint to `Tᵢ` for a positive definite Hermitian
form, `Tᵢ` maps `V` into `Wᵢ` and `Sᵢ` maps `Wᵢ` into `V`, all finite-dimensional. -/
theorem sup_ker_iSup_map_adjoint_eq {V : Type*} [AddCommGroup V] [Module ℂ V] {ι : Type*}
    [Fintype ι] (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (hB : ∀ x y, starRingEnd ℂ (B x y) = B y x)
    (hnn : ∀ v, ∃ t : ℝ, 0 ≤ t ∧ B v v = t) (hpos : ∀ v, B v v = 0 → v = 0)
    (T S : ι → Module.End ℂ V) (U : Submodule ℂ V) (W : ι → Submodule ℂ V)
    [FiniteDimensional ℂ U] [∀ i, FiniteDimensional ℂ (W i)]
    (hadj : ∀ i x y, B (S i x) y = B x (T i y))
    (hT : ∀ i, ∀ v ∈ U, T i v ∈ W i) (hS : ∀ i, ∀ w ∈ W i, S i w ∈ U) :
    U ⊓ (⨅ i, LinearMap.ker (T i)) ⊔ ⨆ i, (W i).map (S i) = U := by
  classical
  let hN : (ι → V) →ₗ⋆[ℂ] (ι → V) →ₗ[ℂ] ℂ :=
    ∑ i, (B.compl₂ (LinearMap.proj i)).comp (LinearMap.proj i)
  have hN_apply : ∀ x y, hN x y = ∑ i, B (x i) (y i) := fun x y => by
    simp [hN, LinearMap.sum_apply]
  let T' : V →ₗ[ℂ] (ι → V) := LinearMap.pi T
  let S' : (ι → V) →ₗ[ℂ] V := ∑ i, S i ∘ₗ LinearMap.proj i
  have S'_apply : ∀ x, S' x = ∑ i, S i (x i) := fun x => by simp [S', LinearMap.sum_apply]
  let W' : Submodule ℂ (ι → V) := Submodule.pi Set.univ W
  have : FiniteDimensional ℂ W' := by
    let f : W' →ₗ[ℂ] (∀ i, W i) :=
      { toFun := fun x i => ⟨x.1 i, x.2 i trivial⟩
        map_add' := fun x y => rfl
        map_smul' := fun c x => rfl }
    refine Module.Finite.of_injective f fun x y h => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun h i)
  have key := sup_ker_map_adjoint_eq B hN T' S' U W' (fun v _ h => hpos v h)
    (fun w _ h => by
      rw [hN_apply] at h
      funext i
      refine hpos _ ?_
      choose t ht using hnn
      have hsum : ∑ j, (t (w j) : ℂ) = 0 := by rw [← h]; exact Finset.sum_congr rfl fun j _ =>
        (ht (w j)).2.symm
      have hreal : ∑ j, t (w j) = 0 := by exact_mod_cast hsum
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => (ht (w j)).1).1 hreal i
        (Finset.mem_univ i)
      rw [(ht (w i)).2, this, Complex.ofReal_zero])
    (fun v _ w _ => by
      rw [hN_apply, S'_apply, map_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [← hB]; change starRingEnd ℂ (B (w i) (T i v)) = _; rw [← hadj, hB])
    (fun v _ w _ => by
      rw [hN_apply, S'_apply, map_sum, LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hadj i _ _)
    (fun v hv i _ => hT i v hv)
    (fun w hw => by rw [S'_apply]; exact Submodule.sum_mem _ fun i _ => hS i _ (hw i trivial))
  have hker : LinearMap.ker T' = ⨅ i, LinearMap.ker (T i) := LinearMap.ker_pi T
  have hmap : W'.map S' = ⨆ i, (W i).map (S i) := by
    refine le_antisymm ?_ (iSup_le fun i => ?_)
    · rintro _ ⟨w, hw, rfl⟩
      rw [S'_apply]
      exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i ⟨w i, hw i trivial, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨Pi.single i w, fun j _ => ?_, ?_⟩
      · by_cases h : j = i
        · subst h; simpa using hw
        · simp [h]
      · rw [S'_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
        simp
  rwa [hker, hmap] at key

/-- `S^r_{a,b}` is closed under negation. -/
theorem DiracWeylSystem.IsOspCellVec.neg {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    {S : DiracWeylSystem R (p + p + (p + p))} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module R V] {r a b : ℂ} {F : V} (h : S.IsOspCellVec r a b F) :
    S.IsOspCellVec r a b (-F) :=
  { hDirac := by rw [smul_neg, h.hDirac, neg_zero]
    hDiracDagger := by rw [smul_neg, h.hDiracDagger, neg_zero]
    twistHDirac := by rw [smul_neg, h.twistHDirac, neg_zero]
    twistHDiracDagger := by rw [smul_neg, h.twistHDiracDagger, neg_zero]
    sympE := by rw [smul_neg, h.sympE, neg_zero]
    sympP := by rw [smul_neg, h.sympP, neg_zero]
    spinEuler := by rw [smul_neg, h.spinEuler, smul_neg]
    hEuler := by rw [smul_neg, h.hEuler, smul_neg]
    hEulerDagger := by rw [smul_neg, h.hEulerDagger, smul_neg] }

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (𝔊 : CliffordGens A (p + p + (p + p)))

/-! ## The adjoints -/

section Adjoint

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

omit hG in
private theorem fischer_coef_var (k : Fin (p + p + (p + p))) {c c' : A}
    (hc : ∀ x y, basisInner b (c * x) y = basisInner b x (c' * y)) (v w : HPoly A (p + p)) :
    hPolyFischerForm b
        ((coefOp c * hzPolyOp A (zVarMul k) : Module.End ℂ (HPoly A (p + p))) v) w =
      hPolyFischerForm b v
        ((coefOp c' * hzPolyOp A (zVarDer k) : Module.End ℂ (HPoly A (p + p))) w) := by
  rw [mul_apply_eq_comp, hPolyFischerForm_coefOp b hc,
    hPolyFischerForm_polyOp b (fun p q => hermFischer_X_mul _ p q), ← mul_apply_eq_comp,
    ← coefOp_commute_polyOp]
  rfl

omit hG in
private theorem fischer_sum_sub {κ : Type*} (s : Finset κ)
    (T T' U U' : κ → Module.End ℂ (HPoly A (p + p)))
    (hT : ∀ k v w, hPolyFischerForm b (T k v) w = hPolyFischerForm b v (T' k w))
    (hU : ∀ k v w, hPolyFischerForm b (U k v) w = hPolyFischerForm b v (U' k w))
    (v w : HPoly A (p + p)) :
    hPolyFischerForm b ((∑ k ∈ s, (T k - U k)) v) w =
      hPolyFischerForm b v ((∑ k ∈ s, (T' k - U' k)) w) := by
  simp only [LinearMap.sum_apply, LinearMap.sub_apply, map_sum, map_sub, LinearMap.sum_apply,
    LinearMap.sub_apply, hT, hU]

/-- **`z^J` is adjoint to `∂_z^J`**. -/
theorem hPolyFischerForm_twistHz (v w : HPoly A (p + p)) :
    hPolyFischerForm b ((hPolyDW 𝔊).twistHz (twistJ p) v) w =
      hPolyFischerForm b v ((hPolyDW 𝔊).twistHDirac (twistJ p) w) := by
  rw [DiracWeylSystem.twistHz_twistJ, DiracWeylSystem.twistHDirac_twistJ]
  refine fischer_sum_sub b _ _ _ _ _ (fun k v w => ?_) (fun k v w => ?_) v w <;>
  · simp only [hPolyDW_wittDagger, hPolyDW_witt, zCoord_hPolyDW, dz_hPolyDW]
    exact fischer_coef_var b _ (basisInner_wittDagger_mul b 𝔊 hG _) v w

/-- **`z^{†J}` is adjoint to `∂_z^{†J}`**. -/
theorem hPolyFischerForm_twistHzDagger (v w : HPoly A (p + p)) :
    hPolyFischerForm b ((hPolyDW 𝔊).twistHzDagger (twistJ p) v) w =
      hPolyFischerForm b v ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) w) := by
  rw [DiracWeylSystem.twistHzDagger_twistJ, DiracWeylSystem.twistHDiracDagger_twistJ]
  refine fischer_sum_sub b _ _ _ _ _ (fun k v w => ?_) (fun k v w => ?_) v w <;>
  · simp only [hPolyDW_wittDagger, hPolyDW_witt, zcCoord_hPolyDW, dzc_hPolyDW]
    exact fischer_coef_var b _ (basisInner_witt_mul b 𝔊 hG _) v w

private theorem basisInner_wittDagger_mul_wittDagger (j k : Fin (p + p)) (x y : A) :
    basisInner b (𝔊.wittDagger j * 𝔊.wittDagger k * x) y =
      basisInner b x (𝔊.witt k * 𝔊.witt j * y) := by
  rw [mul_assoc, basisInner_wittDagger_mul b 𝔊 hG, basisInner_wittDagger_mul b 𝔊 hG, mul_assoc]

/-- **`Q` is adjoint to `P`**. -/
theorem hPolyFischerForm_sympQ (v w : HPoly A (p + p)) :
    hPolyFischerForm b ((hPolyDW 𝔊).wittPair.sympQ v) w =
      hPolyFischerForm b v ((hPolyDW 𝔊).wittPair.sympP w) := by
  simp only [GrassmannDualPair.sympQ, GrassmannDualPair.sympP, DiracWeylSystem.wittPair_fp,
    DiracWeylSystem.wittPair_f, hPolyDW_wittDagger, hPolyDW_witt, LinearMap.sum_apply, map_sum,
    LinearMap.sum_apply, ← coefOp_mul]
  exact Finset.sum_congr rfl fun j _ =>
    hPolyFischerForm_coefOp b (basisInner_wittDagger_mul_wittDagger 𝔊 b hG _ _) v w

omit hG in
/-- **`𝓔†` is adjoint to `𝓔`**. -/
theorem hPolyFischerForm_sympEDagger (v w : HPoly A (p + p)) :
    hPolyFischerForm b ((hPolyDW 𝔊).sympEDagger v) w =
      hPolyFischerForm b v ((hPolyDW 𝔊).sympE w) := by
  rw [hPolyDW_sympEDagger, hPolyDW_sympE]
  exact hPolyFischerForm_polyOp b hermFischer_sympEDagger v w

omit hG in
/-- **`|z|²` is adjoint to `Δ/4`**. -/
theorem hPolyFischerForm_hNormSq (v w : HPoly A (p + p)) :
    hPolyFischerForm b ((hPolyDW 𝔊).hNormSq v) w =
      hPolyFischerForm b v (((4 : ℂ)⁻¹ • (hPolyDW 𝔊).laplacian) w) := by
  rw [DiracWeylSystem.laplacian_eq_sum, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul,
    DiracWeylSystem.hNormSq]
  simp only [LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zCoord_hPolyDW, zcCoord_hPolyDW, dz_hPolyDW, dzc_hPolyDW, ← hzPolyOp_mul, ← hzPolyOp_mul,
    hPolyFischerForm_polyOp b (fun p q => ?_) v w]
  rw [mul_apply_eq_comp, mul_apply_eq_comp, zVarMul_apply, zVarMul_apply, hermFischer_X_mul,
    hermFischer_X_mul, zVarDer_apply, zVarDer_apply, MvPolynomial.pderiv_comm]

end Adjoint


/-! ## The cells `S^r_{a,b}` as `osp(4|2)`-monogenic vectors -/

variable {𝔊} in
/-- A polynomial of `S^r_{a,b}` is `osp(4|2)`-monogenic of bidegree `(a, b)` and spin degree `r`. -/
theorem isOspCellVec_of_mem_ospCellS {r : ℕ} {a b : ℤ} {F : HPoly A (p + p)}
    (hF : F ∈ ospCellS 𝔊 r a b) : (hPolyDW 𝔊).IsOspCellVec (r : ℂ) (a : ℂ) (b : ℂ) F := by
  simp only [ospCellS, quatMonIn, cellPoly, quatMonPoly, Submodule.mem_inf,
    LinearMap.mem_ker] at hF
  obtain ⟨⟨⟨hhom, hP, hβ⟩, ⟨⟨h1, h2⟩, h3⟩, h4⟩, hE⟩ := hF
  exact
    { hDirac := h1
      hDiracDagger := h2
      twistHDirac := h3
      twistHDiracDagger := h4
      sympE := by
        change (hPolyDW 𝔊).sympE F = 0
        rw [hPolyDW_sympE]; exact hE
      sympP := hP
      spinEuler := Module.End.mem_eigenspace_iff.1 hβ
      hEuler := hEuler_hPolyDW_of_mem 𝔊 hhom
      hEulerDagger := hEulerDagger_hPolyDW_of_mem 𝔊 hhom }


/-! ## Eigenvectors in a sum of eigenvector spaces -/

/-- **An eigenvector of `T` in a sum of subspaces of eigenvectors of `T` lies in the sum of those
of its eigenvalue.** -/
theorem mem_iSup_of_le_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) {ι : Type*} (μ : ι → ℂ) (G : ι → Submodule ℂ V)
    (hG : ∀ i, G i ≤ Module.End.eigenspace T (μ i)) {c : ℂ} {x : V} (hx : x ∈ ⨆ i, G i)
    (hc : T x = c • x) : x ∈ ⨆ (i) (_ : μ i = c), G i := by
  classical
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp G x).1 hx
  set y := ∑ i ∈ f.support with μ i = c, f i
  set z := ∑ i ∈ f.support with μ i ≠ c, f i
  have hyz : (f.sum fun _ v => v) = y + z := by
    rw [Finsupp.sum, ← Finset.sum_filter_add_sum_filter_not f.support (fun i => μ i = c)]
  have hy : y ∈ ⨆ (i) (_ : μ i = c), G i :=
    Submodule.sum_mem _ fun i hi => by
      obtain ⟨-, hi⟩ := Finset.mem_filter.1 hi
      exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi (hf i))
  have hyE : y ∈ Module.End.eigenspace T c :=
    Submodule.sum_mem _ fun i hi => by
      obtain ⟨-, hi⟩ := Finset.mem_filter.1 hi
      exact hi ▸ hG i (hf i)
  have hzE : z ∈ Module.End.eigenspace T c := by
    have hxE : (f.sum fun _ v => v) ∈ Module.End.eigenspace T c :=
      Module.End.mem_eigenspace_iff.2 hc
    rw [hyz] at hxE
    simpa using Submodule.sub_mem _ hxE hyE
  have hzO : z ∈ ⨆ (d) (_ : d ≠ c), Module.End.eigenspace T d :=
    Submodule.sum_mem _ fun i hi => by
      obtain ⟨-, hi⟩ := Finset.mem_filter.1 hi
      exact Submodule.mem_iSup_of_mem (μ i) (Submodule.mem_iSup_of_mem hi (hG i (hf i)))
  have hz0 : z = 0 := (Submodule.disjoint_def.1
    ((Module.End.eigenspaces_iSupIndep T) c)) z hzE hzO
  rw [hyz, hz0, add_zero]
  exact hy

/-- **A polynomial with Euler eigenvalues `a`, `b` is bihomogeneous of bidegree `(a, b)`**. -/
theorem mem_hPolyHom_of_euler {n : ℕ} (𝔊' : CliffordGens A (n + n)) {a b : ℕ}
    {v : HPoly A n} (ha : (hPolyDW 𝔊').hEuler v = (a : ℂ) • v)
    (hb : (hPolyDW 𝔊').hEulerDagger v = (b : ℂ) • v) : v ∈ hPolyHom A n a b := by
  have h1 := mem_iSup_of_le_eigenspace (hPolyDW 𝔊').hEuler (fun x : ℕ × ℕ => (x.1 : ℂ))
    (fun x => hPolyHom A n x.1 x.2)
    (fun x w hw => Module.End.mem_eigenspace_iff.2 (by simpa using hEuler_hPolyDW_of_mem 𝔊' hw))
    (by rw [iSup_hPolyHom]; exact Submodule.mem_top) ha
  rw [iSup_subtype'] at h1
  have h2 := mem_iSup_of_le_eigenspace (hPolyDW 𝔊').hEulerDagger
    (fun x : {x : ℕ × ℕ // (x.1 : ℂ) = a} => (x.1.2 : ℂ)) (fun x => hPolyHom A n x.1.1 x.1.2)
    (fun x w hw => Module.End.mem_eigenspace_iff.2
      (by simpa using hEulerDagger_hPolyDW_of_mem 𝔊' hw)) h1 hb
  have hle : (⨆ (x : {x : ℕ × ℕ // (x.1 : ℂ) = a}) (_ : (x.1.2 : ℂ) = b),
      hPolyHom A n x.1.1 x.1.2) ≤ hPolyHom A n a b := by
    refine iSup₂_le fun x hx => ?_
    obtain ⟨⟨k, l⟩, hk⟩ := x
    simp only [Nat.cast_inj] at hk hx
    subst hk hx
    exact le_rfl
  exact hle h2

/-! ## The components `S^{r,α}_{a,b}` -/

/-- **`H^S_{a,b} ⊗ 𝕊^r_r`**: the polynomials of bidegree `(a, b)` in `ker Δ ∩ ker 𝓔` with values in
the cell `ker P ∩ 𝕊^r`. -/
def ospHarmCell (r : ℕ) (a b : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  hPolyHom A (p + p) a b ⊓ LinearMap.ker (hPolyDW 𝔊).laplacian ⊓
    LinearMap.ker (hzPolyOp A (sympE p)) ⊓ cellPoly 𝔊 r

/-- **The shifts `(δr, δa, δb)` of the sixteen components** of [BDeSELS16, p. 21]:
`S^{r,α}_{a,b}` is the image of `S^{r+δr}_{a+δa,b+δb}`; `α = 0` the cell itself, `α = 1, …, 15`
the words `z, z^{†J}, z†, z^J, zz†, z^Jz^{†J}, zz^{†J}, z^Jz†, zz^J, z†z^{†J}, zz†z^J, zz†z^{†J},
zz^Jz^{†J}, z†z^Jz^{†J}, zz†z^Jz^{†J}`. -/
def ospShift : Fin 16 → ℤ × ℤ × ℤ :=
  ![(0, 0, 0), (1, -1, 0), (1, 0, -1), (-1, 0, -1), (-1, -1, 0), (0, -1, -1), (0, -1, -1),
    (2, -1, -1), (-2, -1, -1), (0, -2, 0), (0, 0, -2), (-1, -2, -1), (1, -1, -2), (1, -2, -1),
    (-1, -1, -2), (0, -2, -2)]

/-- **The embedding factor of the component `α`**: the identity for `α = 0`, `ospWordExpr α`
otherwise. -/
def ospWordOp (α : Fin 16) (a b r : ℂ) : Module.End ℂ (HPoly A (p + p)) :=
  if α = 0 then 1 else (hPolyDW 𝔊).ospWordExpr α a b r

/-- **The component `S^{r,α}_{a,b}`**: the image of `S^{r+δr}_{a+δa,b+δb}` under the embedding
factor (`⊥` when `r + δr < 0`). -/
def ospSummand (r : ℕ) (a b : ℕ) (α : Fin 16) : Submodule ℂ (HPoly A (p + p)) :=
  if 0 ≤ (r : ℤ) + (ospShift α).1 then
    (ospCellS 𝔊 ((r : ℤ) + (ospShift α).1).toNat ((a : ℤ) + (ospShift α).2.1)
      ((b : ℤ) + (ospShift α).2.2)).map (ospWordOp 𝔊 α a b r)
  else ⊥

variable {𝔊}

/-- The component of an `osp(4|2)`-monogenic `F`: in `ker Δ ∩ ker P ∩ ker 𝓔`, of bidegree `(a, b)`
and spin degree `r`. -/
theorem ospWordOp_spec (α : Fin 16) {a b r : ℂ} {F : HPoly A (p + p)}
    (hF : (hPolyDW 𝔊).IsOspCellVec (r + ((ospShift α).1 : ℂ)) (a + ((ospShift α).2.1 : ℂ))
      (b + ((ospShift α).2.2 : ℂ)) F)
    (hA : a - b + 2 ≠ 0) (hA3 : a - b + 3 ≠ 0) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hP3 : (p : ℂ) - r + 3 ≠ 0) (hL : α.val ∈ ({5, 6, 11, 12, 13, 14, 15} : Finset ℕ) →
      2 * (p : ℂ) + a + b - 2 ≠ 0) (hL3 : α.val = 15 → 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    let G := ospWordOp 𝔊 α a b r F
    (hPolyDW 𝔊).laplacian G = 0 ∧ (hPolyDW 𝔊).wittPair.sympP G = 0 ∧
      (hPolyDW 𝔊).sympE G = 0 ∧ (hPolyDW 𝔊).hEuler G = a • G ∧
      (hPolyDW 𝔊).hEulerDagger G = b • G ∧ (hPolyDW 𝔊).spinEuler G = r • G := by
  intro G
  fin_cases α <;>
    simp only [ospShift, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val,
      Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, add_zero, ← sub_eq_add_neg]
      at hF <;>
    simp only [G, ospWordOp, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceFinMk, ite_true,
      Fin.reduceEq, ite_false, Finset.mem_insert, Finset.mem_singleton] at hL hL3 ⊢
  · exact ⟨hF.laplacian, hF.sympP, hF.sympE, hF.hEuler, hF.hEulerDagger, hF.spinEuler⟩
  · exact ⟨((hPolyDW 𝔊).ospWordExpr_one_mem_ker hF).1, ((hPolyDW 𝔊).ospWordExpr_one_mem_ker hF).2.1,
      ((hPolyDW 𝔊).ospWordExpr_one_mem_ker hF).2.2, (hPolyDW 𝔊).ospWordExpr_one_cartan hF⟩
  · exact ⟨((hPolyDW 𝔊).ospWordExpr_two_mem_ker hF hA).1,
      ((hPolyDW 𝔊).ospWordExpr_two_mem_ker hF hA).2.1,
      ((hPolyDW 𝔊).ospWordExpr_two_mem_ker hF hA).2.2, (hPolyDW 𝔊).ospWordExpr_two_cartan hF⟩
  · exact ⟨((hPolyDW 𝔊).ospWordExpr_three_mem_ker hF hA hP).1,
      ((hPolyDW 𝔊).ospWordExpr_three_mem_ker hF hA hP).2.1,
      ((hPolyDW 𝔊).ospWordExpr_three_mem_ker hF hA hP).2.2, (hPolyDW 𝔊).ospWordExpr_three_cartan hF⟩
  · exact ⟨((hPolyDW 𝔊).ospWordExpr_four_mem_ker hF hP).1,
      ((hPolyDW 𝔊).ospWordExpr_four_mem_ker hF hP).2.1,
      ((hPolyDW 𝔊).ospWordExpr_four_mem_ker hF hP).2.2, (hPolyDW 𝔊).ospWordExpr_four_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_five_mem_ker hF hA hP (hL (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_five_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_six_mem_ker hF hA hP (hL (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_six_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_seven_mem_ker hF
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_seven_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_eight_mem_ker hF hP hP3
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_eight_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_nine_mem_ker hF
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_nine_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_ten_mem_ker hF hA hA3
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_ten_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_eleven_mem_ker hF hP (hL (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_eleven_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_twelve_mem_ker hF hA (hL (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_twelve_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_thirteen_mem_ker hF (hL (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_thirteen_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_fourteen_mem_ker hF hA hP (hL (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_fourteen_cartan hF⟩
  · have h := (hPolyDW 𝔊).ospWordExpr_fifteen_mem_ker hF (hL (by simp)) (hL3 (by simp))
    exact ⟨h.1, h.2.1, h.2.2, (hPolyDW 𝔊).ospWordExpr_fifteen_cartan hF⟩

variable (𝔊) in
theorem ospCellS_le_hPolyHom (r : ℕ) (a b : ℤ) : ospCellS 𝔊 r a b ≤ hPolyHom A (p + p) a b :=
  inf_le_left.trans (inf_le_left.trans inf_le_left)

private theorem two_le_of_source {α : Fin 16} {a b : ℕ}
    (hα : α.val ∈ ({5, 6, 11, 12, 13, 14, 15} : Finset ℕ))
    (ha : 0 ≤ (a : ℤ) + (ospShift α).2.1) (hb : 0 ≤ (b : ℤ) + (ospShift α).2.2) : 2 ≤ a + b := by
  fin_cases α <;> simp_all [ospShift] <;> omega

private theorem four_le_of_source {α : Fin 16} {a b : ℕ} (hα : α.val = 15)
    (ha : 0 ≤ (a : ℤ) + (ospShift α).2.1) (hb : 0 ≤ (b : ℤ) + (ospShift α).2.2) : 4 ≤ a + b := by
  fin_cases α <;> simp_all [ospShift]; omega

private theorem natCast_ne_zero_of {x : ℂ} {n : ℕ} (hx : x = n) (hn : n ≠ 0) : x ≠ 0 := by
  rw [hx]; exact_mod_cast hn

/-- **The components lie in `H^S_{a,b} ⊗ 𝕊^r_r`** ([BDeSELS16, p. 21]): for `r ≤ p`, `b ≤ a`, the
image under `ospWordOp α` of `S^{r+δr}_{a+δa,b+δb}`. -/
theorem ospWordOp_mem_ospHarmCell (hp : 0 < p) {r a b : ℕ} (hr : r ≤ p) (hab : b ≤ a)
    (α : Fin 16) (h0 : 0 ≤ (r : ℤ) + (ospShift α).1) {F : HPoly A (p + p)}
    (hF : F ∈ ospCellS 𝔊 ((r : ℤ) + (ospShift α).1).toNat ((a : ℤ) + (ospShift α).2.1)
      ((b : ℤ) + (ospShift α).2.2)) :
    ospWordOp 𝔊 α a b r F ∈ ospHarmCell 𝔊 r a b := by
  by_cases hsrc : 0 ≤ (a : ℤ) + (ospShift α).2.1 ∧ 0 ≤ (b : ℤ) + (ospShift α).2.2
  swap
  · have hF0 : F = 0 := by
      have hle : ospCellS 𝔊 ((r : ℤ) + (ospShift α).1).toNat ((a : ℤ) + (ospShift α).2.1)
          ((b : ℤ) + (ospShift α).2.2) ≤ ⊥ := by
        refine le_trans (ospCellS_le_hPolyHom 𝔊 _ _ _) (le_of_eq ?_)
        rcases not_and_or.1 hsrc with h | h
        · exact hPolyHom_eq_bot_of_neg_left (lt_of_not_ge h)
        · exact hPolyHom_eq_bot_of_neg_right (lt_of_not_ge h)
      simpa using hle hF
    rw [hF0, map_zero]; exact zero_mem _
  obtain ⟨hsa, hsb⟩ := hsrc
  have hF' : (hPolyDW 𝔊).IsOspCellVec ((r : ℂ) + ((ospShift α).1 : ℂ))
      ((a : ℂ) + ((ospShift α).2.1 : ℂ)) ((b : ℂ) + ((ospShift α).2.2 : ℂ)) F := by
    have h := isOspCellVec_of_mem_ospCellS hF
    have e1 : ((((r : ℤ) + (ospShift α).1).toNat : ℕ) : ℂ) = (r : ℂ) + ((ospShift α).1 : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]; push_cast; ring
    rw [e1] at h
    push_cast at h
    exact h
  have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
  have hrp : (r : ℝ) ≤ p := by exact_mod_cast hr
  have spec := ospWordOp_spec α hF'
    (natCast_ne_zero_of (n := a - b + 2) (by push_cast [Nat.cast_sub hab]; ring) (by omega))
    (natCast_ne_zero_of (n := a - b + 3) (by push_cast [Nat.cast_sub hab]; ring) (by omega))
    (natCast_ne_zero_of (n := p - r + 2) (by push_cast [Nat.cast_sub hr]; ring) (by omega))
    (natCast_ne_zero_of (n := p - r + 3) (by push_cast [Nat.cast_sub hr]; ring) (by omega))
    (fun hα => by
      have h2 := two_le_of_source hα hsa hsb
      exact natCast_ne_zero_of (n := 2 * p + a + b - 2)
        (by push_cast [Nat.cast_sub (show 2 ≤ 2 * p + a + b by omega)]; ring) (by omega))
    (fun hα => by
      have h4 := four_le_of_source hα hsa hsb
      exact natCast_ne_zero_of (n := 2 * p + a + b - 3)
        (by push_cast [Nat.cast_sub (show 3 ≤ 2 * p + a + b by omega)]; ring) (by omega))
  obtain ⟨hΔ, hP, hE, ha, hb, hβ⟩ := spec
  refine ⟨⟨⟨mem_hPolyHom_of_euler 𝔊 ha hb, hΔ⟩, ?_⟩, hP, Module.End.mem_eigenspace_iff.2 hβ⟩
  change hzPolyOp A (sympE p) _ = 0
  rw [← hPolyDW_sympE]; exact hE

/-! ## Orthogonality -/

section Orthogonal

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **Every raising operator of `osp(4|2)` has a lowering adjoint** for the Fischer form. -/
theorem ospRaising_adjoint : ∀ X ∈ (hPolyDW 𝔊).ospRaising,
    ∃ L ∈ Submodule.span ℂ (hPolyDW 𝔊).ospLowering,
      ∀ x y, hPolyFischerForm b (X x) y = hPolyFischerForm b x (L y) := by
  intro X hX
  simp only [DiracWeylSystem.ospRaising, Set.mem_insert_iff, Set.mem_singleton_iff] at hX
  have mem : ∀ L ∈ (hPolyDW 𝔊).ospLowering, L ∈ Submodule.span ℂ (hPolyDW 𝔊).ospLowering :=
    fun L hL => Submodule.subset_span hL
  rcases hX with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, mem _ (by simp [DiracWeylSystem.ospLowering]), hPolyFischerForm_hz b 𝔊 hG⟩
  · exact ⟨_, mem _ (by simp [DiracWeylSystem.ospLowering]), hPolyFischerForm_hzDagger b 𝔊 hG⟩
  · exact ⟨_, mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
      hPolyFischerForm_twistHz 𝔊 b hG⟩
  · exact ⟨_, mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))), hPolyFischerForm_twistHzDagger 𝔊 b hG⟩
  · exact ⟨_, mem _ (by simp [DiracWeylSystem.ospLowering]), hPolyFischerForm_sympEDagger 𝔊 b⟩
  · exact ⟨_, mem _ (by simp [DiracWeylSystem.ospLowering]), hPolyFischerForm_sympQ 𝔊 b hG⟩
  · exact ⟨_, Submodule.smul_mem _ _ (mem _ (by simp [DiracWeylSystem.ospLowering])),
      hPolyFischerForm_hNormSq 𝔊 b⟩

omit hG in
private theorem eigen_orth {T : Module.End ℂ (HPoly A (p + p))}
    (hT : ∀ x y, hPolyFischerForm b (T x) y = hPolyFischerForm b x (T y)) {m n : ℕ} (hmn : m ≠ n)
    {x y : HPoly A (p + p)} (hx : T x = (m : ℂ) • x) (hy : T y = (n : ℂ) • y) :
    hPolyFischerForm b x y = 0 := by
  have h := hT x y
  rw [hx, hy, LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, Complex.conj_natCast,
    smul_eq_mul, smul_eq_mul, ← sub_eq_zero, ← sub_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 (by exact_mod_cast hmn))

/-- `β` is self-adjoint. -/
theorem hPolyFischerForm_spinEuler (x y : HPoly A (p + p)) :
    hPolyFischerForm b ((hPolyDW 𝔊).spinEuler x) y =
      hPolyFischerForm b x ((hPolyDW 𝔊).spinEuler y) := by
  simp only [DiracWeylSystem.spinEuler, hPolyDW_wittDagger, hPolyDW_witt, ← coefOp_mul,
    LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => hPolyFischerForm_coefOp b (fun u v => ?_) x y
  rw [mul_assoc, basisInner_wittDagger_mul b 𝔊 hG, basisInner_witt_mul b 𝔊 hG, mul_assoc]

/-- **Two cells of different bidegree or spin degree are orthogonal.** -/
theorem hPolyFischerForm_ospCellS_eq_zero {r r' : ℕ} {a a' b' b'' : ℕ}
    (hne : (r, a, b') ≠ (r', a', b'')) {F F' : HPoly A (p + p)}
    (hF : F ∈ ospCellS 𝔊 r a b') (hF' : F' ∈ ospCellS 𝔊 r' a' b'') :
    hPolyFischerForm b F F' = 0 := by
  have hc := isOspCellVec_of_mem_ospCellS hF
  have hc' := isOspCellVec_of_mem_ospCellS hF'
  by_cases hr : r = r'
  · subst hr
    by_cases ha : a = a'
    · subst ha
      have hb : b' ≠ b'' := fun h => hne (by rw [h])
      refine eigen_orth b (T := hzPolyOp A (hzEulerDaggerOp (p + p)))
        (hPolyFischerForm_polyOp b hermFischer_hzEulerDaggerOp) hb ?_ ?_
      · simpa using hzEulerDaggerOp_of_mem (ospCellS_le_hPolyHom 𝔊 _ _ _ hF)
      · simpa using hzEulerDaggerOp_of_mem (ospCellS_le_hPolyHom 𝔊 _ _ _ hF')
    · refine eigen_orth b (T := hzPolyOp A (hzEulerOp (p + p)))
        (hPolyFischerForm_polyOp b hermFischer_hzEulerOp) ha ?_ ?_
      · simpa using hzEulerOp_of_mem (ospCellS_le_hPolyHom 𝔊 _ _ _ hF)
      · simpa using hzEulerOp_of_mem (ospCellS_le_hPolyHom 𝔊 _ _ _ hF')
  · exact eigen_orth b (hPolyFischerForm_spinEuler b hG) hr hc.spinEuler hc'.spinEuler

/-- **The raising words on two cells of different bidegree or spin degree are orthogonal.** -/
theorem raisingSpan_ospCellS_orthogonal {r r' : ℕ} {a a' b' b'' : ℕ}
    (hne : (r, a, b') ≠ (r', a', b'')) {F F' : HPoly A (p + p)}
    (hF : F ∈ ospCellS 𝔊 r a b') (hF' : F' ∈ ospCellS 𝔊 r' a' b'') :
    ∀ x ∈ raisingSpan (hPolyDW 𝔊).ospRaising F, ∀ y ∈ raisingSpan (hPolyDW 𝔊).ospRaising F',
      hPolyFischerForm b x y = 0 :=
  raisingSpan_orthogonal (hPolyFischerForm b) (hPolyFischerForm_conj b) (ospRaising_adjoint b hG)
    (isOspCellVec_of_mem_ospCellS hF).lowering_eq_zero
    (isOspCellVec_of_mem_ospCellS hF').lowering_mem_raisingSpan
    (hPolyFischerForm_ospCellS_eq_zero b hG hne hF hF')

end Orthogonal

/-! ## The two components with the same source -/

section Pair

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- A vector of `ker 𝓔 ∩ ker P ∩ ker Δ` is orthogonal to the images of `𝓔†`, `Q`, `|z|²`. -/
theorem hPolyFischerForm_correction_eq_zero {v : HPoly A (p + p)}
    (hE : (hPolyDW 𝔊).sympE v = 0) (hP : (hPolyDW 𝔊).wittPair.sympP v = 0)
    (hΔ : (hPolyDW 𝔊).laplacian v = 0) (y : HPoly A (p + p)) :
    hPolyFischerForm b v ((hPolyDW 𝔊).sympEDagger y) = 0 ∧
      hPolyFischerForm b v ((hPolyDW 𝔊).wittPair.sympQ y) = 0 ∧
      hPolyFischerForm b v ((hPolyDW 𝔊).hNormSq y) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hPolyFischerForm_conj, hPolyFischerForm_sympEDagger, hE, map_zero, map_zero]
  · rw [← hPolyFischerForm_conj, hPolyFischerForm_sympQ 𝔊 b hG, hP, map_zero, map_zero]
  · rw [← hPolyFischerForm_conj, hPolyFischerForm_hNormSq, LinearMap.smul_apply, hΔ, smul_zero,
      map_zero, map_zero]

omit hG in
private theorem ospWordExpr_five_eq (a b r : ℂ) :
    (hPolyDW 𝔊).ospWordExpr 5 a b r = (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger +
      (hPolyDW 𝔊).sympEDagger * ((a - b + 2)⁻¹ • ((hPolyDW 𝔊).hz *
        (hPolyDW 𝔊).twistHz (twistJ p))) +
      (hPolyDW 𝔊).wittPair.sympQ * (((p : ℂ) - r + 2)⁻¹ • ((hPolyDW 𝔊).hz *
        (hPolyDW 𝔊).twistHzDagger (twistJ p))) -
      (hPolyDW 𝔊).hNormSq * (((2 * p + b - r - 1) / (2 * p + a + b - 2) : ℂ) • 1) := by
  simp only [DiracWeylSystem.ospWordExpr, mul_smul_comm, mul_one, mul_assoc]

omit hG in
private theorem ospWordExpr_six_eq (a b r : ℂ) :
    (hPolyDW 𝔊).ospWordExpr 6 a b r =
      (hPolyDW 𝔊).twistHz (twistJ p) * (hPolyDW 𝔊).twistHzDagger (twistJ p) -
      (hPolyDW 𝔊).sympEDagger * ((a - b + 2)⁻¹ • ((hPolyDW 𝔊).twistHz (twistJ p) *
        (hPolyDW 𝔊).hz)) -
      (hPolyDW 𝔊).wittPair.sympQ * (((p : ℂ) - r + 2)⁻¹ • ((hPolyDW 𝔊).hz *
        (hPolyDW 𝔊).twistHzDagger (twistJ p))) -
      (hPolyDW 𝔊).hNormSq * (((b + r - 1) / (2 * p + a + b - 2) : ℂ) • 1) := by
  simp only [DiracWeylSystem.ospWordExpr, mul_smul_comm, mul_one, mul_assoc]

/-- **`⟨v, S^{r,5}⟩ = ⟨∂_z†∂_z v, S⟩`** for `v ∈ ker 𝓔 ∩ ker P ∩ ker Δ`. -/
theorem hPolyFischerForm_ospWordExpr_five {v : HPoly A (p + p)}
    (hE : (hPolyDW 𝔊).sympE v = 0) (hP : (hPolyDW 𝔊).wittPair.sympP v = 0)
    (hΔ : (hPolyDW 𝔊).laplacian v = 0) (a c r : ℂ) (s : HPoly A (p + p)) :
    hPolyFischerForm b v ((hPolyDW 𝔊).ospWordExpr 5 a c r s) =
      starRingEnd ℂ (hPolyFischerForm b s
        (((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac) v)) := by
  have hc := hPolyFischerForm_correction_eq_zero b hG hE hP hΔ
  rw [ospWordExpr_five_eq]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_add, map_sub,
    (hc _).1, (hc _).2.1, (hc _).2.2, add_zero, sub_zero]
  rw [← hPolyFischerForm_conj, hPolyFischerForm_hz b 𝔊 hG, hPolyFischerForm_hzDagger b 𝔊 hG]

/-- **`⟨v, S^{r,6}⟩ = ⟨∂_z^{†J}∂_z^J v, S⟩`** for `v ∈ ker 𝓔 ∩ ker P ∩ ker Δ`. -/
theorem hPolyFischerForm_ospWordExpr_six {v : HPoly A (p + p)}
    (hE : (hPolyDW 𝔊).sympE v = 0) (hP : (hPolyDW 𝔊).wittPair.sympP v = 0)
    (hΔ : (hPolyDW 𝔊).laplacian v = 0) (a c r : ℂ) (s : HPoly A (p + p)) :
    hPolyFischerForm b v ((hPolyDW 𝔊).ospWordExpr 6 a c r s) =
      starRingEnd ℂ (hPolyFischerForm b s
        (((hPolyDW 𝔊).twistHDiracDagger (twistJ p) * (hPolyDW 𝔊).twistHDirac (twistJ p)) v)) := by
  have hc := hPolyFischerForm_correction_eq_zero b hG hE hP hΔ
  rw [ospWordExpr_six_eq]
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, map_sub,
    (hc _).1, (hc _).2.1, (hc _).2.2, sub_zero]
  rw [← hPolyFischerForm_conj, hPolyFischerForm_twistHz 𝔊 b hG,
    hPolyFischerForm_twistHzDagger 𝔊 b hG]

end Pair

/-! ## The determinant and its zeros -/

/-- At `r = p`: `M₅₆ = M₅₅` and `M₆₆ = M₅₆`. -/
theorem ospGram_spin_top (p : ℕ) (a b : ℂ) :
    1 * DiracWeylSystem.ospGram55 p a b p + (-1) * DiracWeylSystem.ospGram56 p a b p = 0 ∧
      1 * DiracWeylSystem.ospGram56 p a b p + (-1) * DiracWeylSystem.ospGram66 p a b p = 0 := by
  simp only [DiracWeylSystem.ospGram55, DiracWeylSystem.ospGram56, DiracWeylSystem.ospGram66,
    one_mul, neg_one_mul, ← neg_div, ← add_div]
  exact ⟨div_eq_zero_iff.2 (Or.inl (by ring)), div_eq_zero_iff.2 (Or.inl (by ring))⟩

/-- At `a = b`: `M₅₆ = −M₅₅` and `M₆₆ = −M₅₆`. -/
theorem ospGram_diag (p : ℕ) (b r : ℂ) :
    1 * DiracWeylSystem.ospGram55 p b b r + 1 * DiracWeylSystem.ospGram56 p b b r = 0 ∧
      1 * DiracWeylSystem.ospGram56 p b b r + 1 * DiracWeylSystem.ospGram66 p b b r = 0 := by
  simp only [DiracWeylSystem.ospGram55, DiracWeylSystem.ospGram56, DiracWeylSystem.ospGram66,
    one_mul, ← add_div]
  exact ⟨div_eq_zero_iff.2 (Or.inl (by ring)), div_eq_zero_iff.2 (Or.inl (by ring))⟩

/-- At `r = b = 1`: `M₅₅ = −a M₅₆` and `M₅₆ = −a M₆₆`. -/
theorem ospGram_one_one (p : ℕ) (a : ℂ) :
    1 * DiracWeylSystem.ospGram55 p a 1 1 + a * DiracWeylSystem.ospGram56 p a 1 1 = 0 ∧
      1 * DiracWeylSystem.ospGram56 p a 1 1 + a * DiracWeylSystem.ospGram66 p a 1 1 = 0 := by
  simp only [DiracWeylSystem.ospGram55, DiracWeylSystem.ospGram56, DiracWeylSystem.ospGram66,
    one_mul, ← mul_div_assoc, ← add_div]
  exact ⟨div_eq_zero_iff.2 (Or.inl (by ring)), div_eq_zero_iff.2 (Or.inl (by ring))⟩

section Pair'

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **A vanishing combination of the two components with the same source**: if `(u, w)` is in the
kernel of the matrix, `u S^{r,5} + w S^{r,6} = 0`. -/
theorem ospWordExpr_five_six_comb_eq_zero {a c r : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec r (a - 1) (c - 1) s) (hA : a - c + 2 ≠ 0)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + c - 2 ≠ 0) {u w : ℂ}
    (h₁ : u * DiracWeylSystem.ospGram55 p a c r + w * DiracWeylSystem.ospGram56 p a c r = 0)
    (h₂ : u * DiracWeylSystem.ospGram56 p a c r + w * DiracWeylSystem.ospGram66 p a c r = 0) :
    u • (hPolyDW 𝔊).ospWordExpr 5 a c r s + w • (hPolyDW 𝔊).ospWordExpr 6 a c r s = 0 := by
  set v := u • (hPolyDW 𝔊).ospWordExpr 5 a c r s + w • (hPolyDW 𝔊).ospWordExpr 6 a c r s
  have k5 := (hPolyDW 𝔊).ospWordExpr_five_mem_ker hs hA hP hL
  have k6 := (hPolyDW 𝔊).ospWordExpr_six_mem_ker hs hA hP hL
  have hE : (hPolyDW 𝔊).sympE v = 0 := by
    simp only [v, map_add, map_smul]
    rw [show (hPolyDW 𝔊).sympE ((hPolyDW 𝔊).ospWordExpr 5 a c r s) = 0 from k5.2.2,
      show (hPolyDW 𝔊).sympE ((hPolyDW 𝔊).ospWordExpr 6 a c r s) = 0 from k6.2.2]; simp
  have hP' : (hPolyDW 𝔊).wittPair.sympP v = 0 := by
    simp only [v, map_add, map_smul]
    rw [show (hPolyDW 𝔊).wittPair.sympP ((hPolyDW 𝔊).ospWordExpr 5 a c r s) = 0 from k5.2.1,
      show (hPolyDW 𝔊).wittPair.sympP ((hPolyDW 𝔊).ospWordExpr 6 a c r s) = 0 from k6.2.1]; simp
  have hΔ : (hPolyDW 𝔊).laplacian v = 0 := by
    simp only [v, map_add, map_smul]
    rw [show (hPolyDW 𝔊).laplacian ((hPolyDW 𝔊).ospWordExpr 5 a c r s) = 0 from k5.1,
      show (hPolyDW 𝔊).laplacian ((hPolyDW 𝔊).ospWordExpr 6 a c r s) = 0 from k6.1]; simp
  have g55 := (hPolyDW 𝔊).hDiracDagger_hDirac_ospWordExpr_five hs hA hP hL
  have g56 := (hPolyDW 𝔊).hDiracDagger_hDirac_ospWordExpr_six hs hA hP hL
  have g65 := (hPolyDW 𝔊).twistHDiracDagger_twistHDirac_ospWordExpr_five hs hA hP hL
  have g66 := (hPolyDW 𝔊).twistHDiracDagger_twistHDirac_ospWordExpr_six hs hA hP hL
  have L5 : ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac) v = 0 := by
    simp only [v, map_add, map_smul]
    rw [show ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac) ((hPolyDW 𝔊).ospWordExpr 5 a c r s) =
      _ from g55, show ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac)
        ((hPolyDW 𝔊).ospWordExpr 6 a c r s) = _ from g56, smul_smul, smul_smul, ← add_smul, h₁,
      zero_smul]
  have L6 : ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) * (hPolyDW 𝔊).twistHDirac (twistJ p)) v =
      0 := by
    simp only [v, map_add, map_smul]
    rw [show ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) * (hPolyDW 𝔊).twistHDirac (twistJ p))
        ((hPolyDW 𝔊).ospWordExpr 5 a c r s) = _ from g65,
      show ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) * (hPolyDW 𝔊).twistHDirac (twistJ p))
        ((hPolyDW 𝔊).ospWordExpr 6 a c r s) = _ from g66, smul_smul, smul_smul, ← add_smul, h₂,
      zero_smul]
  refine hPolyFischerForm_self_eq_zero b ?_
  conv_lhs => arg 2; rw [show v = u • (hPolyDW 𝔊).ospWordExpr 5 a c r s +
    w • (hPolyDW 𝔊).ospWordExpr 6 a c r s from rfl]
  rw [map_add, map_smul, map_smul, hPolyFischerForm_ospWordExpr_five b hG hE hP' hΔ,
    hPolyFischerForm_ospWordExpr_six b hG hE hP' hΔ, L5, L6]
  simp

omit hG in
/-- **The two components with the same source are independent** when the determinant does not
vanish: `S^{r,5} F + S^{r,6} F' = 0` forces `F = F' = 0`. -/
theorem eq_zero_of_ospWordExpr_five_add_six {a c r : ℂ} {s s' : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec r (a - 1) (c - 1) s)
    (hs' : (hPolyDW 𝔊).IsOspCellVec r (a - 1) (c - 1) s') (hA : a - c + 2 ≠ 0)
    (hP : (p : ℂ) - r + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + c - 2 ≠ 0)
    (hdet : DiracWeylSystem.ospGram55 p a c r * DiracWeylSystem.ospGram66 p a c r -
      DiracWeylSystem.ospGram56 p a c r ^ 2 ≠ 0)
    (h : (hPolyDW 𝔊).ospWordExpr 5 a c r s + (hPolyDW 𝔊).ospWordExpr 6 a c r s' = 0) :
    s = 0 ∧ s' = 0 := by
  have e5 := congrArg ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac) h
  have e6 := congrArg ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) *
    (hPolyDW 𝔊).twistHDirac (twistJ p)) h
  rw [map_add, map_zero] at e5 e6
  rw [show ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac) ((hPolyDW 𝔊).ospWordExpr 5 a c r s) =
      _ from (hPolyDW 𝔊).hDiracDagger_hDirac_ospWordExpr_five hs hA hP hL,
    show ((hPolyDW 𝔊).hDiracDagger * (hPolyDW 𝔊).hDirac) ((hPolyDW 𝔊).ospWordExpr 6 a c r s') =
      _ from (hPolyDW 𝔊).hDiracDagger_hDirac_ospWordExpr_six hs' hA hP hL] at e5
  rw [show ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) * (hPolyDW 𝔊).twistHDirac (twistJ p))
        ((hPolyDW 𝔊).ospWordExpr 5 a c r s) = _ from
      (hPolyDW 𝔊).twistHDiracDagger_twistHDirac_ospWordExpr_five hs hA hP hL,
    show ((hPolyDW 𝔊).twistHDiracDagger (twistJ p) * (hPolyDW 𝔊).twistHDirac (twistJ p))
        ((hPolyDW 𝔊).ospWordExpr 6 a c r s') = _ from
      (hPolyDW 𝔊).twistHDiracDagger_twistHDirac_ospWordExpr_six hs' hA hP hL] at e6
  set M₁ := DiracWeylSystem.ospGram55 p a c r
  set M₂ := DiracWeylSystem.ospGram56 p a c r
  set M₃ := DiracWeylSystem.ospGram66 p a c r
  have hs0 : (M₁ * M₃ - M₂ ^ 2) • s = 0 := by
    have : M₃ • (M₁ • s + M₂ • s') - M₂ • (M₂ • s + M₃ • s') = (M₁ * M₃ - M₂ ^ 2) • s := by
      module
    rw [← this, e5, e6, smul_zero, smul_zero, sub_zero]
  have hs'0 : (M₁ * M₃ - M₂ ^ 2) • s' = 0 := by
    have : M₁ • (M₂ • s + M₃ • s') - M₂ • (M₁ • s + M₂ • s') = (M₁ * M₃ - M₂ ^ 2) • s' := by
      module
    rw [← this, e5, e6, smul_zero, smul_zero, sub_zero]
  exact ⟨(smul_eq_zero.1 hs0).resolve_left hdet, (smul_eq_zero.1 hs'0).resolve_left hdet⟩

/-- **`S⁰_{a,b} = 0` unless `(a, b) = (0, 0)`** ([BDeSELS18, Remark 6, Corollary 1]): a
polynomial with values in the vacuum is killed by every `𝔣ⱼ`, hence by `z` and `z^{†J}`, and
`{∂_z, z} = β + E_z`, `{∂_z^{†J}, z^{†J}} = E_z† + β` give `aF = bF = 0`. -/
theorem ospCellS_zero_eq_bot {a c : ℕ} (h : a ≠ 0 ∨ c ≠ 0) : ospCellS 𝔊 0 a c = ⊥ := by
  refine eq_bot_iff.2 fun F hF => (Submodule.mem_bot ℂ).2 ?_
  have hv := isOspCellVec_of_mem_ospCellS hF
  have hβ : (hPolyDW 𝔊).spinEuler F = 0 := by
    have := hv.spinEuler; rw [Nat.cast_zero, zero_smul] at this; exact this
  -- `𝔣ⱼ F = 0`
  have hw : ∀ j, (hPolyDW 𝔊).witt j F = 0 := by
    have hsum : ∑ j, hPolyFischerForm b ((hPolyDW 𝔊).witt j F) ((hPolyDW 𝔊).witt j F) = 0 := by
      have h0 : hPolyFischerForm b ((hPolyDW 𝔊).spinEuler F) F = 0 := by rw [hβ, map_zero,
        LinearMap.zero_apply]
      rw [DiracWeylSystem.spinEuler, LinearMap.sum_apply, map_sum, LinearMap.sum_apply] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_apply_eq_comp, hPolyDW_wittDagger, hPolyDW_witt,
        hPolyFischerForm_coefOp b (basisInner_wittDagger_mul b 𝔊 hG j)]
    intro j
    refine hPolyFischerForm_self_eq_zero b ?_
    choose t ht using fun x => hPolyFischerForm_self_eq_ofReal b x
    have hreal : ∑ i, t ((hPolyDW 𝔊).witt i F) = 0 := by
      have : (∑ i, (t ((hPolyDW 𝔊).witt i F) : ℂ)) = 0 := by
        rw [← hsum]; exact Finset.sum_congr rfl fun i _ => (ht _).2.symm
      exact_mod_cast this
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => (ht ((hPolyDW 𝔊).witt i F)).1).1 hreal j
      (Finset.mem_univ j)
    rw [(ht _).2, this, Complex.ofReal_zero]
  have hcomm : ∀ j (T : Module.End ℂ (HZPoly (p + p))),
      (hPolyDW 𝔊).witt j (hzPolyOp A T F) = 0 := fun j T => by
    rw [hPolyDW_witt, ← mul_apply_eq_comp, coefOp_commute_polyOp, mul_apply_eq_comp,
      ← hPolyDW_witt, hw j, map_zero]
  have hz : (hPolyDW 𝔊).hz F = 0 := by
    simp only [DiracWeylSystem.hz, LinearMap.sum_apply, mul_apply_eq_comp, zCoord_hPolyDW, hcomm,
      Finset.sum_const_zero]
  have hzJ : (hPolyDW 𝔊).twistHzDagger (twistJ p) F = 0 := by
    simp only [DiracWeylSystem.twistHzDagger_twistJ, LinearMap.sum_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, zcCoord_hPolyDW, hcomm, sub_self, Finset.sum_const_zero]
  have ha : (a : ℂ) • F = 0 := by
    have := LinearMap.congr_fun (hPolyDW 𝔊).hz_mul_hDirac_add F
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hz, map_zero] at this
    rw [show (hPolyDW 𝔊).hDirac F = 0 from hv.hDirac, map_zero, zero_add, hβ, zero_add] at this
    have he : (hPolyDW 𝔊).hEuler F = (a : ℂ) • F := by
      have := hv.hEuler; push_cast at this; exact this
    rw [← he, ← this]
  have hc : (c : ℂ) • F = 0 := by
    have := LinearMap.congr_fun (hPolyDW 𝔊).twistHDiracDagger_mul_twistHzDagger_add F
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hzJ, map_zero] at this
    rw [show (hPolyDW 𝔊).twistHDiracDagger (twistJ p) F = 0 from hv.twistHDiracDagger,
      map_zero, add_zero, hβ, add_zero] at this
    have he : (hPolyDW 𝔊).hEulerDagger F = (c : ℂ) • F := by
      have := hv.hEulerDagger; push_cast at this; exact this
    rw [← he, ← this]
  rcases h with h | h
  · exact (smul_eq_zero.1 ha).resolve_left (by exact_mod_cast h)
  · exact (smul_eq_zero.1 hc).resolve_left (by exact_mod_cast h)

end Pair'

/-! ## The independence of the components -/

/-- **The degenerate parameters** of [BDeSELS18, Theorem 3], corrected: `r = p`, `a = b`, or
`r = b = 1`; there `S^{r,6}_{a,b} ⊆ S^{r,5}_{a,b}`. -/
def OspDegenerate (p r a b : ℕ) : Prop := r = p ∨ a = b ∨ (r = 1 ∧ b = 1)

instance (p r a b : ℕ) : Decidable (OspDegenerate p r a b) := by
  unfold OspDegenerate; infer_instance

variable (𝔊) in
/-- **The components of [BDeSELS18, Theorem 3], corrected**: `S^{r,6}_{a,b}` dropped for the
degenerate parameters. -/
def ospSummandCorr (r a b : ℕ) (α : Fin 16) : Submodule ℂ (HPoly A (p + p)) :=
  if α = 6 ∧ OspDegenerate p r a b then ⊥ else ospSummand 𝔊 r a b α

theorem ospShift_eq_iff : ∀ α β : Fin 16, α ≠ β → ospShift α = ospShift β →
    (α = 5 ∧ β = 6) ∨ (α = 6 ∧ β = 5) := by
  unfold ospShift; decide

/-- An element of a component is `0` or the image of a cell vector of the source. -/
theorem mem_ospSummand {r a b : ℕ} {α : Fin 16} {x : HPoly A (p + p)}
    (hx : x ∈ ospSummand 𝔊 r a b α) : x = 0 ∨ ∃ (r' a' b' : ℕ) (F : HPoly A (p + p)),
      F ∈ ospCellS 𝔊 r' a' b' ∧ (r' : ℤ) = r + (ospShift α).1 ∧
      (a' : ℤ) = a + (ospShift α).2.1 ∧ (b' : ℤ) = b + (ospShift α).2.2 ∧
      x = ospWordOp 𝔊 α a b r F := by
  unfold ospSummand at hx
  split_ifs at hx with h0
  · obtain ⟨F, hF, rfl⟩ := hx
    by_cases hs : 0 ≤ (a : ℤ) + (ospShift α).2.1 ∧ 0 ≤ (b : ℤ) + (ospShift α).2.2
    · refine Or.inr ⟨_, ((a : ℤ) + (ospShift α).2.1).toNat, ((b : ℤ) + (ospShift α).2.2).toNat,
        F, ?_, Int.toNat_of_nonneg h0, Int.toNat_of_nonneg hs.1, Int.toNat_of_nonneg hs.2, rfl⟩
      rwa [Int.toNat_of_nonneg hs.1, Int.toNat_of_nonneg hs.2]
    · left
      have : F = 0 := by
        have hle := ospCellS_le_hPolyHom 𝔊 _ _ _ hF
        rcases not_and_or.1 hs with h | h
        · rwa [hPolyHom_eq_bot_of_neg_left (lt_of_not_ge h)] at hle
        · rwa [hPolyHom_eq_bot_of_neg_right (lt_of_not_ge h)] at hle
      rw [this, map_zero]
  · exact Or.inl ((Submodule.mem_bot ℂ).1 hx)

private theorem intCast_ne_zero_of {x : ℂ} {n : ℤ} (hx : x = n) (hn : n ≠ 0) : x ≠ 0 := by
  rw [hx]; exact_mod_cast hn

section Indep

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **Components of different shifts are orthogonal.** -/
theorem ospSummand_orthogonal {r a c : ℕ} {α β : Fin 16} (hαβ : ospShift α ≠ ospShift β)
    {x y : HPoly A (p + p)} (hx : x ∈ ospSummand 𝔊 r a c α) (hy : y ∈ ospSummand 𝔊 r a c β) :
    hPolyFischerForm b x y = 0 := by
  rcases mem_ospSummand hx with rfl | ⟨r₁, a₁, b₁, F, hF, e₁, e₂, e₃, rfl⟩
  · simp
  rcases mem_ospSummand hy with rfl | ⟨r₂, a₂, b₂, F', hF', f₁, f₂, f₃, rfl⟩
  · simp
  have hne : (r₁, a₁, b₁) ≠ (r₂, a₂, b₂) := by
    intro h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3
    exact hαβ (Prod.ext (by omega) (Prod.ext (by omega) (by omega)))
  have mem : ∀ (γ : Fin 16) (G : HPoly A (p + p)),
      ospWordOp 𝔊 γ a c r G ∈ raisingSpan (hPolyDW 𝔊).ospRaising G := fun γ G => by
    unfold ospWordOp
    split_ifs
    · exact mem_raisingSpan_self
    · exact (hPolyDW 𝔊).ospWordExpr_mem_raisingSpan _ _ _ _ _
  exact raisingSpan_ospCellS_orthogonal b hG hne hF hF' _ (mem α F) _ (mem β F')

/-- **The two components of the source `S^r_{a−1,b−1}` are independent** for the non-degenerate
parameters. -/
theorem disjoint_ospSummand_five_six (hp : 0 < p) {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a)
    (hnd : ¬ OspDegenerate p r a c) : Disjoint (ospSummand 𝔊 r a c 5) (ospSummand 𝔊 r a c 6) := by
  simp only [OspDegenerate, not_or, not_and] at hnd
  obtain ⟨hrp, hne, h11⟩ := hnd
  rw [Submodule.disjoint_def]
  intro x hx5 hx6
  rcases mem_ospSummand hx5 with rfl | ⟨r₁, a₁, b₁, F, hF, e₁, e₂, e₃, rfl⟩
  · rfl
  rcases mem_ospSummand hx6 with h0 | ⟨r₂, a₂, b₂, F', hF', f₁, f₂, f₃, hx⟩
  · exact h0
  simp only [ospShift, Matrix.cons_val, Fin.isValue] at e₁ e₂ e₃ f₁ f₂ f₃
  have hr₁ : r₁ = r := by omega
  have hr₂ : r₂ = r := by omega
  have ha₁ : a₁ + 1 = a := by omega
  have ha₂ : a₂ + 1 = a := by omega
  have hb₁ : b₁ + 1 = c := by omega
  have hb₂ : b₂ + 1 = c := by omega
  rw [hr₁] at hF
  rw [hr₂] at hF'
  -- the source `S⁰_{a−1,1}` vanishes
  by_cases h20 : r = 0 ∧ c = 2
  · obtain ⟨rfl, rfl⟩ := h20
    have : F = 0 := by
      have := ospCellS_zero_eq_bot b hG (a := a₁) (c := b₁) (Or.inr (by omega)) ▸ hF
      exact (Submodule.mem_bot ℂ).1 this
    simp [this, ospWordOp]
  have hlt : c < a := lt_of_le_of_ne hac (Ne.symm hne)
  have hsrc : ∀ {G : HPoly A (p + p)} {r' a' b' : ℕ}, G ∈ ospCellS 𝔊 r' a' b' → r' = r →
      a' + 1 = a → b' + 1 = c →
      (hPolyDW 𝔊).IsOspCellVec (r : ℂ) ((a : ℂ) - 1) ((c : ℂ) - 1) G := by
    intro G r' a' b' hG' h1 h2 h3
    subst h1
    have := isOspCellVec_of_mem_ospCellS hG'
    rw [← h2, ← h3] at *
    push_cast at this ⊢
    simpa using this
  have hs := hsrc hF rfl ha₁ hb₁
  have hs' := hsrc hF' rfl ha₂ hb₂
  have hA : (a : ℂ) - c + 2 ≠ 0 :=
    intCast_ne_zero_of (n := a - c + 2) (by push_cast; ring) (by omega)
  have hP : (p : ℂ) - r + 2 ≠ 0 :=
    intCast_ne_zero_of (n := p - r + 2) (by push_cast; ring) (by omega)
  have hL : 2 * (p : ℂ) + a + c - 2 ≠ 0 :=
    intCast_ne_zero_of (n := 2 * p + a + c - 2) (by push_cast; ring) (by omega)
  have hdet : DiracWeylSystem.ospGram55 p a c r * DiracWeylSystem.ospGram66 p a c r -
      DiracWeylSystem.ospGram56 p a c r ^ 2 ≠ 0 := by
    rw [DiracWeylSystem.ospGram_det hA hP hL]
    refine div_ne_zero ?_ (mul_ne_zero (mul_ne_zero hA hP) hL)
    have hrb : (c : ℤ) + r - 2 ≠ 0 := by
      intro h; apply h20 ⟨by omega, by omega⟩
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
      ?_) ?_) ?_) ?_
    · exact intCast_ne_zero_of (n := a - c) (by push_cast; ring) (by omega)
    · exact intCast_ne_zero_of (n := p - r) (by push_cast; ring) (by omega)
    · exact intCast_ne_zero_of (n := a + c + 2 * p) (by push_cast; ring) (by omega)
    · exact intCast_ne_zero_of (n := a + r - 1) (by push_cast; ring) (by omega)
    · exact intCast_ne_zero_of (n := c + 2 * p - r) (by push_cast; ring) (by omega)
    · exact intCast_ne_zero_of (n := c + r - 2) (by push_cast; ring) hrb
    · exact intCast_ne_zero_of (n := a + 2 * p - r + 1) (by push_cast; ring) (by omega)
  have h5 : ospWordOp 𝔊 5 a c r = (hPolyDW 𝔊).ospWordExpr 5 a c r := rfl
  have h6 : ospWordOp 𝔊 6 a c r = (hPolyDW 𝔊).ospWordExpr 6 a c r := rfl
  have hsum : (hPolyDW 𝔊).ospWordExpr 5 a c r F + (hPolyDW 𝔊).ospWordExpr 6 a c r (-F') = 0 := by
    rw [map_neg, ← h6, ← hx, h5, add_neg_cancel]
  have := (eq_zero_of_ospWordExpr_five_add_six (𝔊 := 𝔊) hs hs'.neg hA hP hL hdet
    hsum).1
  simp [this, ospWordOp]

end Indep

section Indep'

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **[BDeSELS18, Theorem 3], the directness, corrected**: for `r ≤ p` and `b ≤ a`, the sixteen
components `S^{r,α}_{a,b}` of `H^S_{a,b} ⊗ 𝕊^r_r` are independent once `S^{r,6}_{a,b}` is dropped
for `r = p`, `a = b` and `r = b = 1`: components of different shifts are orthogonal (the raising
words on cells of different bidegree or spin degree), and the two components of the source
`S^r_{a−1,b−1}` are independent off those parameters (their matrix under `∂_z†∂_z`,
`∂_z^{†J}∂_z^J` is invertible; `S⁰_{a−1,1} = 0`). -/
theorem iSupIndep_ospSummandCorr (hp : 0 < p) {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a) :
    iSupIndep (ospSummandCorr 𝔊 r a c) := by
  classical
  set N := ospSummandCorr 𝔊 r a c
  have hN : ∀ α, N α ≤ ospSummand 𝔊 r a c α := fun α => by
    simp only [N, ospSummandCorr]; split_ifs
    · exact bot_le
    · exact le_rfl
  let Q : ℤ × ℤ × ℤ → Submodule ℂ (HPoly A (p + p)) :=
    fun s => ⨆ (α : {α : Fin 16 // ospShift α = s}), N α
  have hQ : iSupIndep Q := by
    refine iSupIndep_of_orthogonal (hPolyFischerForm b)
      (fun v h => hPolyFischerForm_self_eq_zero b h)
      Q fun s s' hss' x hx y hy => ?_
    have h1 : Q s ≤ LinearMap.ker ((hPolyFischerForm b).flip y) := by
      refine iSup_le fun α => fun x' hx' => ?_
      have h2 : Q s' ≤ LinearMap.ker (hPolyFischerForm b x') := by
        refine iSup_le fun β => fun y' hy' => ?_
        exact ospSummand_orthogonal b hG (by rw [α.2, β.2]; exact hss') (hN _ hx') (hN _ hy')
      exact h2 hy
    exact h1 hx
  refine iSupIndep_of_fiber ospShift hQ (fun α => le_iSup_of_le ⟨α, rfl⟩ le_rfl) fun s => ?_
  refine iSupIndep_of_ne_bot_pair fun i j hij hi hj => ?_
  have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
  have key := ospShift_eq_iff i.1 j.1 hij' (i.2.trans j.2.symm)
  have hnd : ¬ OspDegenerate p r a c := by
    intro hd
    rcases key with ⟨-, h6⟩ | ⟨h6, -⟩
    · exact hj (by simp only [N, ospSummandCorr, h6, hd, and_self, ite_true])
    · exact hi (by simp only [N, ospSummandCorr, h6, hd, and_self, ite_true])
  have hN' : ∀ α : Fin 16, N α = ospSummand 𝔊 r a c α := fun α => by
    simp only [N, ospSummandCorr, hnd, and_false, ite_false]
  refine ⟨?_, fun l hl => ?_⟩
  · rw [hN', hN']
    rcases key with ⟨h5, h6⟩ | ⟨h6, h5⟩
    · rw [h5, h6]; exact disjoint_ospSummand_five_six b hG hp hr hac hnd
    · rw [h5, h6]; exact (disjoint_ospSummand_five_six b hG hp hr hac hnd).symm
  · by_contra hcon
    rw [not_or] at hcon
    have hli : l.1 ≠ i.1 := fun h => hcon.1 (Subtype.ext h)
    have hlj : l.1 ≠ j.1 := fun h => hcon.2 (Subtype.ext h)
    have k1 := ospShift_eq_iff l.1 i.1 hli (l.2.trans i.2.symm)
    have k2 := ospShift_eq_iff l.1 j.1 hlj (l.2.trans j.2.symm)
    omega

end Indep'

section Pair''

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **For `r = p` and `a = b` both components of `S^p_{a−1,a−1}` vanish** ([BDeSELS18, (12),
Remark 8]). -/
theorem spin_top_diag_eq_zero {c : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec p (c - 1) (c - 1) s) (hL : 2 * (p : ℂ) + c + c - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 c c p s = 0 ∧ (hPolyDW 𝔊).ospWordExpr 6 c c p s = 0 := by
  have h₁ := ospWordExpr_five_six_comb_eq_zero b hG hs (by simp) (by simp) hL
    (ospGram_spin_top p c c).1 (ospGram_spin_top p c c).2
  have h₂ := ospWordExpr_five_six_comb_eq_zero b hG hs (by simp) (by simp) hL
    (ospGram_diag p c p).1 (ospGram_diag p c p).2
  simp only [one_smul] at h₁ h₂
  set x := (hPolyDW 𝔊).ospWordExpr 5 c c p s
  set y := (hPolyDW 𝔊).ospWordExpr 6 c c p s
  have hx : (2 : ℂ) • x = 0 := by
    rw [show (2 : ℂ) • x = (x + (-1 : ℂ) • y) + (x + y) by module, h₁, h₂, add_zero]
  have hx0 : x = 0 := (smul_eq_zero.1 hx).resolve_left two_ne_zero
  refine ⟨hx0, ?_⟩
  rw [hx0, zero_add] at h₂
  exact h₂

/-- **For `r = p`, `S^{p,5} = S^{p,6}`** vector by vector ([BDeSELS18, (11)]). -/
theorem ospWordExpr_five_eq_six_of_top {a c : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec p (a - 1) (c - 1) s) (hA : a - c + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + a + c - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 a c p s = (hPolyDW 𝔊).ospWordExpr 6 a c p s := by
  have h := ospWordExpr_five_six_comb_eq_zero b hG hs hA (by simp) hL
    (ospGram_spin_top p a c).1 (ospGram_spin_top p a c).2
  exact sub_eq_zero.1 (by rw [← h]; module)

/-- **For `a = b`, `S^{r,5} = −S^{r,6}`** vector by vector ([BDeSELS18, (11)]). -/
theorem ospWordExpr_five_eq_neg_six_of_diag {c r : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec r (c - 1) (c - 1) s) (hP : (p : ℂ) - r + 2 ≠ 0)
    (hL : 2 * (p : ℂ) + c + c - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 c c r s = -(hPolyDW 𝔊).ospWordExpr 6 c c r s := by
  have h := ospWordExpr_five_six_comb_eq_zero b hG hs (by simp) hP hL
    (ospGram_diag p c r).1 (ospGram_diag p c r).2
  exact eq_neg_of_add_eq_zero_left (by rw [← h]; module)

/-- **For `r = b = 1`, `S^{1,5}_{a,1} = −a S^{1,6}_{a,1}`** vector by vector: the two components
of `S¹_{a−1,0}` are dependent. -/
theorem ospWordExpr_five_eq_of_one_one {a : ℂ} {s : HPoly A (p + p)}
    (hs : (hPolyDW 𝔊).IsOspCellVec 1 (a - 1) (1 - 1) s) (hA : a - 1 + 2 ≠ 0)
    (hP : (p : ℂ) - 1 + 2 ≠ 0) (hL : 2 * (p : ℂ) + a + 1 - 2 ≠ 0) :
    (hPolyDW 𝔊).ospWordExpr 5 a 1 1 s = -(a • (hPolyDW 𝔊).ospWordExpr 6 a 1 1 s) := by
  have h := ospWordExpr_five_six_comb_eq_zero b hG hs hA hP hL
    (ospGram_one_one p a).1 (ospGram_one_one p a).2
  exact eq_neg_of_add_eq_zero_left (by rw [← h]; module)

end Pair''

end Model

end ClassicalAnalysis
