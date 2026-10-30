/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicCommutant
public import CliffordAnalysis.Spherical.HilbertSumActions
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Projection

/-!
# The invariant right submodules of the spherical monogenics

[BDS10, §4] states that the spherical monogenics are irreducible under `Spin(m)`, for spinor
values. For `Cl_{0,n}`-valued `M_k`, a right `Cl_{0,n}`-module under `L(s) f(x) = s f(s̄ x s)`, this
file classifies the invariant right submodules, `n ≥ 3` and every `k`:

* `exists_idempotent_of_spin_invariant` — **an invariant right submodule `V` meets `M_k` in
  `{f ∈ M_k : c f = f}` for an idempotent `c = a + b e_N`**. The projection onto `V ∩ M_k` along its
  orthogonal complement for the sphere pairing `∫ [f̄ g]₀ dσ` (`monogenicSphereForm`, definite on
  `M_k`) commutes with every `L(s)`, which is unitary (`monogenicSphereForm_spinActionLinear`), and
  with right multiplication, whose adjoint is right multiplication by the conjugate
  (`sphereScalarInner_polynomialRightMul`); by `exists_eq_smul_of_commute_spinActionLinear`
  (`Spherical/MonogenicCommutant.lean`) it is left multiplication by some `a + b e_N`, and it is
  idempotent, which tested on `Ψ Z`, `Z` the zonal harmonic, makes `c² = c`.
* `idempotent_add_smul_euclideanPseudoscalar` — the idempotents `a + b e_N` are `0`, `1` and, when
  `e_N² = 1`, `(1 ± e_N)/2`.
* `eq_bot_or_eq_top_of_spin_invariant` — **`M_k` is irreducible for `n ≡ 1, 2 (mod 4)`**, where
  `e_N² = −1`: an invariant right submodule of `M_k` is `0` or `M_k`.
* `eq_bot_or_eq_top_or_eq_piece_of_spin_invariant` — for every `n ≥ 3`, an invariant right
  submodule of `M_k` is `0`, `M_k` or, when `e_N² = 1` (`n ≡ 0, 3 (mod 4)`), one of the pieces
  `p± M_k`, `p± = (1 ± e_N)/2`, which `Spherical/MonogenicInvariantSubmodule.lean` shows proper and
  nonzero; so the pieces are irreducible.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

/-- The sphere pairing `∫ [f̄ g]₀ dσ` on the spherical monogenics of degree `k`, as a real
bilinear form. -/
def monogenicSphereForm (n k : ℕ) :
    LinearMap.BilinForm ℝ (homogeneousMonogenicSubmodule n k) :=
  LinearMap.mk₂ ℝ (fun f g => sphereScalarInner (sphereRestrict n f) (sphereRestrict n g))
    (fun f₁ f₂ g => by
      rw [Submodule.coe_add, map_add, sphereScalarInner_add_left
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)])
    (fun c f g => by rw [Submodule.coe_smul, map_smul, sphereScalarInner_smul_left, smul_eq_mul])
    (fun f g₁ g₂ => by
      rw [Submodule.coe_add, map_add, sphereScalarInner_add_right
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)])
    (fun c f g => by rw [Submodule.coe_smul, map_smul, sphereScalarInner_smul_right, smul_eq_mul])

theorem monogenicSphereForm_apply (k : ℕ) (f g : homogeneousMonogenicSubmodule n k) :
    monogenicSphereForm n k f g = sphereScalarInner (sphereRestrict n f) (sphereRestrict n g) :=
  rfl

theorem monogenicSphereForm_comm (k : ℕ) (f g : homogeneousMonogenicSubmodule n k) :
    monogenicSphereForm n k f g = monogenicSphereForm n k g f :=
  sphereScalarInner_comm _ _

/-- **Definiteness**: `∫ [f̄ f]₀ dσ = 0` only for `f = 0`, `n ≥ 1`. -/
theorem eq_zero_of_monogenicSphereForm_self (hn : 0 < n) {k : ℕ}
    {f : homogeneousMonogenicSubmodule n k} (h : monogenicSphereForm n k f f = 0) : f = 0 := by
  rw [monogenicSphereForm_apply,
    sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict _)] at h
  exact Subtype.ext (eq_zero_of_sphereRestrict_eq_zero hn
    ((mem_homogeneousMonogenicSubmodule _).1 f.2).1 h)


/-- **`L(s)` is unitary for the sphere pairing on `M_k`.** -/
theorem monogenicSphereForm_spinActionLinear (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ}
    (f g : homogeneousMonogenicSubmodule n k) :
    sphereScalarInner (sphereRestrict n (spinActionLinear s f))
      (sphereRestrict n (spinActionLinear s g)) = monogenicSphereForm n k f g := by
  rw [sphereRestrict_spinActionLinear, sphereRestrict_spinActionLinear,
    sphereScalarInner_sphereSpinAction]
  rfl

/-- **Right multiplication by `a` has adjoint right multiplication by `ā`**:
`∫ [f̄ (g a)]₀ = ∫ [(f ā)‾ g]₀`, as `[x y]₀ = [y x]₀`. -/
theorem sphereScalarInner_polynomialRightMul (a : EuclideanCliffordAlgebra n)
    (f g : CliffordPolynomial n) :
    sphereScalarInner (sphereRestrict n f) (sphereRestrict n (polynomialRightMul a g)) =
      sphereScalarInner (sphereRestrict n (polynomialRightMul (cliffordConj a) f))
        (sphereRestrict n g) := by
  simp only [sphereScalarInner]
  congr 1
  funext ω
  rw [sphereRestrict_polynomialRightMul, sphereRestrict_polynomialRightMul, cliffordConj_mul,
    cliffordConj_cliffordConj, ← mul_assoc, cliffordScalarCoord_mul_comm, mul_assoc]

/-- **A subspace is complementary to its orthogonal** for a reflexive form definite on it. -/
theorem isCompl_orthogonal_of_definite {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) (h1 : B.IsRefl)
    (h2 : ∀ x ∈ W, B x x = 0 → x = 0) : IsCompl W (B.orthogonal W) := by
  apply LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate h1
  have key : ∀ x : W, (∀ y : W, B.restrict W x y = 0) → x = 0 := fun x hx =>
    Subtype.ext (h2 x x.2 (hx x))
  exact ⟨key, fun y hy => key y fun x => h1 _ _ (hy x)⟩

/-- The real submodule of `M_k` underlying a right submodule `V ⊆ M_k`. -/
def monogenicRestrictReal {k : ℕ}
    (V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)) :
    Submodule ℝ (homogeneousMonogenicSubmodule n k) :=
  (rightSubmoduleRestrictReal V).comap (homogeneousMonogenicSubmodule n k).subtype

/-- **The invariant right submodules of `M_k` are cut out by idempotents `a + b e_N`**, `n ≥ 3`:
for a right submodule `V ⊆ M_k` invariant under every `L(s)`, the projection onto `V` along its
orthogonal complement for `∫ [f̄ g]₀ dσ` commutes with the action and with right multiplication, so
by `exists_eq_smul_of_commute_spinActionLinear` it is left multiplication by some `c = a + b e_N`,
`c² = c`, and `V = {f ∈ M_k : c f = f}`. -/
theorem exists_idempotent_of_spin_invariant (hn : 3 ≤ n) {k : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    ∃ a b : ℝ,
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) *
          (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) =
        algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n ∧
      ∀ f ∈ homogeneousMonogenicSubmodule n k, (f ∈ V ↔
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) • f = f) := by
  classical
  have hn0 : 0 < n := by omega
  have hfin : FiniteDimensional ℝ (homogeneousMonogenicSubmodule n k) := inferInstance
  obtain ⟨B, hB⟩ : ∃ B : LinearMap.BilinForm ℝ (homogeneousMonogenicSubmodule n k),
      B = monogenicSphereForm n k := ⟨_, rfl⟩
  obtain ⟨V', hV'mem⟩ : ∃ V' : Submodule ℝ (homogeneousMonogenicSubmodule n k),
      ∀ f, f ∈ V' ↔ (f : CliffordPolynomial n) ∈ V := ⟨monogenicRestrictReal V, fun f => Iff.rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = LinearMap.BilinForm.orthogonal B V' := ⟨_, rfl⟩
  have hrefl : LinearMap.BilinForm.IsRefl B := fun x y h => by
    rw [hB] at h ⊢; rw [monogenicSphereForm_comm]; exact h
  have hc : IsCompl V' W := hW ▸ isCompl_orthogonal_of_definite
    (V := homogeneousMonogenicSubmodule n k) B V' hrefl
      fun x _ hx => eq_zero_of_monogenicSphereForm_self hn0 (hB ▸ hx)
  obtain ⟨P, hP⟩ : ∃ P : homogeneousMonogenicSubmodule n k →ₗ[ℝ] homogeneousMonogenicSubmodule n k,
      P = Submodule.projection (E := homogeneousMonogenicSubmodule n k) V' W hc := ⟨_, rfl⟩
  have hPv : ∀ v ∈ V', P v = v := fun v hv => by
    rw [hP]; exact Submodule.projection_apply_of_mem_left hc hv
  have hPw : ∀ w ∈ W, P w = 0 := fun w hw => by
    rw [hP]; exact (Submodule.projection_apply_eq_zero_iff hc).2 hw
  have hPmem : ∀ x, P x ∈ V' := fun x => by rw [hP]; exact Submodule.projection_apply_mem hc x
  have hsplit : ∀ x, ∃ w ∈ W, P x + w = x := fun x =>
    ⟨_, Submodule.projection_apply_mem hc.symm x, by
      rw [hP]; exact Submodule.projection_add_projection_eq_self hc x⟩
  have hPcomm : ∀ T : homogeneousMonogenicSubmodule n k →ₗ[ℝ] homogeneousMonogenicSubmodule n k,
      (∀ v ∈ V', T v ∈ V') → (∀ w ∈ W, T w ∈ W) → ∀ x, P (T x) = T (P x) := by
    intro T hTV hTW x
    obtain ⟨w, hw, hx⟩ := hsplit x
    conv_lhs => rw [← hx]
    rw [map_add, map_add, hPv _ (hTV _ (hPmem x)), hPw _ (hTW _ hw), add_zero]
  -- the actions on `M_k`
  have hLM : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ homogeneousMonogenicSubmodule n k,
      spinActionLinear s f ∈ homogeneousMonogenicSubmodule n k :=
    fun s f hf => spinActionLinear_mem_homogeneousMonogenicSubmodule s hf
  have hRM : ∀ a : EuclideanCliffordAlgebra n, ∀ f ∈ homogeneousMonogenicSubmodule n k,
      polynomialRightMul a f ∈ homogeneousMonogenicSubmodule n k := fun a f hf => by
    rw [← op_smul_eq_polynomialRightMul]
    exact (homogeneousMonogenicRightSubmodule n k).smul_mem (MulOpposite.op a) hf
  have hRV : ∀ a : EuclideanCliffordAlgebra n, ∀ f ∈ V, polynomialRightMul a f ∈ V :=
    fun a f hf => by
      rw [← op_smul_eq_polynomialRightMul]
      exact V.smul_mem (MulOpposite.op a) hf
  obtain ⟨Ls, hLs⟩ : ∃ Ls : spinGroup (euclideanQuadraticForm n) →
      homogeneousMonogenicSubmodule n k →ₗ[ℝ] homogeneousMonogenicSubmodule n k,
      ∀ s f, (Ls s f : CliffordPolynomial n) = spinActionLinear s f :=
    ⟨fun s => (spinActionLinear s).restrict (hLM s), fun s f => rfl⟩
  obtain ⟨Ra, hRa⟩ : ∃ Ra : EuclideanCliffordAlgebra n →
      homogeneousMonogenicSubmodule n k →ₗ[ℝ] homogeneousMonogenicSubmodule n k,
      ∀ a f, (Ra a f : CliffordPolynomial n) = polynomialRightMul a f :=
    ⟨fun a => (polynomialRightMul a).restrict (hRM a), fun a f => rfl⟩
  have hLsV : ∀ s, ∀ v ∈ V', Ls s v ∈ V' := fun s v hv => by
    rw [hV'mem, hLs]; exact hL s _ ((hV'mem v).1 hv)
  have hRaV : ∀ a, ∀ v ∈ V', Ra a v ∈ V' := fun a v hv => by
    rw [hV'mem, hRa]; exact hRV a _ ((hV'mem v).1 hv)
  have hLinv : ∀ s t : spinGroup (euclideanQuadraticForm n), s * t = 1 →
      ∀ f, spinActionLinear s (spinActionLinear t f) = f := fun s t hst f => by
    have h := LinearMap.congr_fun ((spinActionHom n).map_mul s t) f
    rw [hst, map_one] at h
    exact h.symm
  have hLsW : ∀ s, ∀ w ∈ W, Ls s w ∈ W := by
    intro s w hw
    rw [hW, LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro v hv
    have hv' : Ls s (Ls s⁻¹ v) = v := Subtype.ext (by
      rw [hLs, hLs]; exact hLinv s s⁻¹ (mul_inv_cancel s) v)
    have hu : ∀ x y, B (Ls s x) (Ls s y) = B x y := fun x y => by
      rw [hB, monogenicSphereForm_apply, hLs, hLs]
      exact monogenicSphereForm_spinActionLinear s x y
    rw [← hv', hu]
    exact hw _ (hLsV _ v hv)
  have hRaW : ∀ a, ∀ w ∈ W, Ra a w ∈ W := by
    intro a w hw
    rw [hW, LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro v hv
    have := hw _ (hRaV (cliffordConj a) v hv)
    rw [hB, monogenicSphereForm_apply] at this ⊢
    rw [hRa, sphereScalarInner_polynomialRightMul, ← hRa (cliffordConj a) v]
    exact this
  -- extend `P` to all Clifford polynomials
  obtain ⟨M', hMM'⟩ := Submodule.exists_isCompl (homogeneousMonogenicSubmodule n k)
  obtain ⟨C, hCval⟩ : ∃ C : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n,
      ∀ f (hf : f ∈ homogeneousMonogenicSubmodule n k),
        C f = (P ⟨f, hf⟩ : CliffordPolynomial n) :=
    ⟨(homogeneousMonogenicSubmodule n k).subtype ∘ₗ P ∘ₗ
        (homogeneousMonogenicSubmodule n k).projectionOnto M' hMM', fun f hf => by
      simp only [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hMM' hf,
        Submodule.subtype_apply]⟩
  obtain ⟨a, b, hab⟩ := exists_eq_smul_of_commute_spinActionLinear hn C
    (fun f hf => by rw [hCval f hf]; exact (P _).2)
    (fun s f hf => by
      rw [hCval _ (hLM s f hf), hCval f hf]
      have := hPcomm (Ls s) (hLsV s) (hLsW s) ⟨f, hf⟩
      have e : Ls s ⟨f, hf⟩ = ⟨spinActionLinear s f, hLM s f hf⟩ := Subtype.ext (hLs s _)
      rw [e] at this
      rw [this, hLs])
    (fun c f hf => by
      rw [hCval _ (hRM c f hf), hCval f hf]
      have := hPcomm (Ra c) (hRaV c) (hRaW c) ⟨f, hf⟩
      have e : Ra c ⟨f, hf⟩ = ⟨polynomialRightMul c f, hRM c f hf⟩ := Subtype.ext (hRa c _)
      rw [e] at this
      rw [this, hRa])
  obtain ⟨c, hc'⟩ : ∃ c,
      c = algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n := ⟨_, rfl⟩
  rw [← hc'] at hab
  have hPP : ∀ f ∈ homogeneousMonogenicSubmodule n k, c • (c • f) = c • f := fun f hf => by
    have h1 := hab f hf
    rw [hCval f hf] at h1
    have h2 := hab _ (P ⟨f, hf⟩).2
    rw [hCval _ (P ⟨f, hf⟩).2, show (⟨(P ⟨f, hf⟩ : CliffordPolynomial n), (P ⟨f, hf⟩).2⟩ :
      homogeneousMonogenicSubmodule n k) = P ⟨f, hf⟩ from rfl, hPv _ (hPmem _)] at h2
    rw [← h1, ← h2]
  refine ⟨a, b, ?_, fun f hf => ?_⟩ <;> rw [← hc']
  · -- `c² = c`, tested on the monogenic part of the zonal harmonic
    set E := euclideanPseudoscalar n
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, E * E = ε • (1 : EuclideanCliffordAlgebra n) :=
      ⟨_, euclideanPseudoscalar_mul_self n⟩
    have hd : c * c - c = algebraMap ℝ (EuclideanCliffordAlgebra n) (a * a + b * b * ε - a) +
        (2 * a * b - b) • E := by
      rw [hc', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hε]
      module
    obtain ⟨h₀, hh₀⟩ : ∃ h₀, h₀ = axisZonal n k ⟨0, by omega⟩ := ⟨_, rfl⟩
    have hmem : h₀ ∈ scalarHarmonicSubmodule n k := hh₀ ▸ axisZonal_mem (by omega) k _
    have hΨ : scalarMonogenicPart n k h₀ ∈ homogeneousMonogenicSubmodule n k := by
      simpa only [scalarMonogenicPartMul_apply, polynomialRightMul_one] using
        scalarMonogenicPartMul_mem hn0 1 hmem
    have hlr : ∀ (α β : ℝ), (algebraMap ℝ (EuclideanCliffordAlgebra n) α + β • E) •
        scalarMonogenicPart n k h₀ = scalarMonogenicPartMul n k
          (algebraMap ℝ (EuclideanCliffordAlgebra n) α + β • E) h₀ := fun α β => by
      rw [scalarMonogenicPartMul_apply, polynomialRightMul_add_smul_euclideanPseudoscalar,
        add_smul, smul_assoc, algebraMap_smul, euclideanPseudoscalar_smul_scalarMonogenicPart]
    have hsq : c * c = algebraMap ℝ (EuclideanCliffordAlgebra n) (a * a + b * b * ε) +
        (2 * a * b) • E := by
      rw [hc', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hε]
      module
    have h1 : polynomialRightMul (c * c) (scalarMonogenicPart n k h₀) =
        polynomialRightMul c (scalarMonogenicPart n k h₀) := by
      have h := hPP _ hΨ
      rw [← mul_smul, hsq, hlr, hc', hlr, scalarMonogenicPartMul_apply,
        scalarMonogenicPartMul_apply, ← hsq, ← hc'] at h
      exact h
    have hsub : ∀ x y : EuclideanCliffordAlgebra n, ∀ F : CliffordPolynomial n,
        polynomialRightMul (x - y) F = polynomialRightMul x F - polynomialRightMul y F := by
      intro x y F
      induction F using TensorProduct.inductionOn with
      | tmul u p =>
        change polynomialRightMul (x - y) (CliffordPolynomial.tmul u p) =
          polynomialRightMul x (CliffordPolynomial.tmul u p) -
            polynomialRightMul y (CliffordPolynomial.tmul u p)
        rw [polynomialRightMul_tmul, polynomialRightMul_tmul, polynomialRightMul_tmul, mul_sub]
        exact TensorProduct.sub_tmul _ _ _
      | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]; abel
    have hz : scalarMonogenicPartMul n k (c * c - c) h₀ = 0 := by
      rw [scalarMonogenicPartMul_apply, hsub, h1, sub_self]
    rw [hd] at hz
    rcases eq_zero_of_scalarMonogenicPartMul_eq_zero hn hz with h0 | ⟨hα, hβ⟩
    · exact absurd (hh₀ ▸ h0) (axisZonal_ne_zero k _)
    · have := hd
      rw [hα, hβ, map_zero, zero_smul, add_zero] at this
      exact sub_eq_zero.1 this
  · -- `V = {f ∈ M_k : c f = f}`
    rw [← hab f hf, hCval f hf]
    constructor
    · intro hfV
      rw [hPv _ ((hV'mem _).2 hfV)]
    · intro hPf
      have : (⟨f, hf⟩ : homogeneousMonogenicSubmodule n k) = P ⟨f, hf⟩ := Subtype.ext hPf.symm
      have hmem := hPmem ⟨f, hf⟩
      rw [← this, hV'mem] at hmem
      exact hmem


/-- The scalar and `e_N` coordinates of `a + b e_N`, `n ≥ 1`. -/
theorem eq_of_add_smul_euclideanPseudoscalar_eq (hn : n ≠ 0) {α β α' β' : ℝ}
    (h : algebraMap ℝ (EuclideanCliffordAlgebra n) α + β • euclideanPseudoscalar n =
      algebraMap ℝ (EuclideanCliffordAlgebra n) α' + β' • euclideanPseudoscalar n) :
    α = α' ∧ β = β' := by
  classical
  have hne : (∅ : Finset (Fin n)) ≠ Finset.univ := fun h =>
    (Finset.notMem_empty (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n)) (h ▸ Finset.mem_univ _)
  have hpN : euclideanPseudoscalar n = euclideanCliffordBasis n Finset.univ := by
    rw [euclideanCliffordBasis_eq_monomial]
  have h0 := congrArg (fun x => (euclideanCliffordBasis n).repr x ∅) h
  have hN := congrArg (fun x => (euclideanCliffordBasis n).repr x Finset.univ) h
  simp only [hpN, Algebra.algebraMap_eq_smul_one, ← euclideanCliffordBasis_empty, map_add,
    map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply,
    hne, Ne.symm hne, ↓reduceIte, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 hN
  exact ⟨h0, hN⟩

/-- **The idempotents `a + b e_N`**, `n ≥ 1`: `0`, `1`, and, when `e_N² = 1`, `(1 ± e_N)/2`. -/
theorem idempotent_add_smul_euclideanPseudoscalar (hn : n ≠ 0) {a b : ℝ}
    (h : (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) *
        (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) =
      algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • euclideanPseudoscalar n) :
    (b = 0 ∧ (a = 0 ∨ a = 1)) ∨
      (euclideanPseudoscalar n * euclideanPseudoscalar n = 1 ∧ a = 1 / 2 ∧
        (b = 1 / 2 ∨ b = -1 / 2)) := by
  set E := euclideanPseudoscalar n
  obtain ⟨ε, hε, hε2⟩ : ∃ ε : ℝ, E * E = ε • (1 : EuclideanCliffordAlgebra n) ∧ ε * ε = 1 :=
    ⟨_, euclideanPseudoscalar_mul_self n, by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]⟩
  have hsq : (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • E) *
      (algebraMap ℝ (EuclideanCliffordAlgebra n) a + b • E) =
        algebraMap ℝ (EuclideanCliffordAlgebra n) (a * a + b * b * ε) + (2 * a * b) • E := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hε]
    module
  rw [hsq] at h
  obtain ⟨h1, h2⟩ := eq_of_add_smul_euclideanPseudoscalar_eq hn h
  by_cases hb : b = 0
  · subst hb
    left
    refine ⟨rfl, ?_⟩
    have : a * (a - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · right
    have ha : a = 1 / 2 := by
      have : b * (2 * a - 1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hb
      · linarith
    subst ha
    have hbε : b * b * ε = 1 / 4 := by linarith
    have hε1 : ε = 1 := by
      rcases mul_self_eq_one_iff.1 hε2 with h | h
      · exact h
      · exfalso; rw [h] at hbε; nlinarith [mul_self_nonneg b]
    refine ⟨by rw [hε, hε1, one_smul], rfl, ?_⟩
    rw [hε1, mul_one] at hbε
    have : (b - 1 / 2) * (b + 1 / 2) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- **The spherical monogenics are irreducible** for `n ≡ 1, 2 (mod 4)`, `n ≥ 3`, where
`e_N² = −1`: a right `Cl_{0,n}`-submodule of `M_k` invariant under every `L(s)`, `s ∈ Spin(n)`, is
`0` or `M_k`. -/
theorem eq_bot_or_eq_top_of_spin_invariant (hn : 3 ≤ n) (hE : euclideanPseudoscalar n *
      euclideanPseudoscalar n = -1) {k : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n k)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = homogeneousMonogenicRightSubmodule n k := by
  obtain ⟨a, b, hidem, hV⟩ := exists_idempotent_of_spin_invariant hn hL
  rcases idempotent_add_smul_euclideanPseudoscalar (by omega) hidem with ⟨rfl, rfl | rfl⟩ | ⟨h1, -⟩
  · left
    refine (Submodule.eq_bot_iff V).2 fun f hf => ?_
    have := (hV f (hVM hf)).1 hf
    simpa using this.symm
  · right
    refine le_antisymm hVM fun f hf => (hV f hf).2 (by simp)
  · exfalso
    rw [hE] at h1
    have h2 := congrArg (fun x => (euclideanCliffordBasis n).repr x ∅) h1
    simp [← euclideanCliffordBasis_empty] at h2
    norm_num at h2


/-- **The invariant right submodules of `M_k`**, `n ≥ 3`: `0`, `M_k`, and, only when `e_N² = 1`
(`n ≡ 0, 3 (mod 4)`), the pieces `p± M_k = {f ∈ M_k : p± f = f}`, `p± = (1 ± e_N)/2`. -/
theorem eq_bot_or_eq_top_or_eq_piece_of_spin_invariant (hn : 3 ≤ n) {k : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n k)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = homogeneousMonogenicRightSubmodule n k ∨
      (euclideanPseudoscalar n * euclideanPseudoscalar n = 1 ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ f, f ∈ V ↔ f ∈ homogeneousMonogenicSubmodule n k ∧
          (algebraMap ℝ (EuclideanCliffordAlgebra n) (1 / 2) + (σ / 2) • euclideanPseudoscalar n) •
            f = f) := by
  obtain ⟨a, b, hidem, hV⟩ := exists_idempotent_of_spin_invariant hn hL
  rcases idempotent_add_smul_euclideanPseudoscalar (by omega) hidem with
    ⟨rfl, rfl | rfl⟩ | ⟨h1, rfl, hb⟩
  · left
    refine (Submodule.eq_bot_iff V).2 fun f hf => ?_
    have := (hV f (hVM hf)).1 hf
    simpa using this.symm
  · right; left
    refine le_antisymm hVM fun f hf => (hV f hf).2 (by simp)
  · right; right
    refine ⟨h1, 2 * b, by rcases hb with rfl | rfl <;> norm_num, fun f => ?_⟩
    rw [show 2 * b / 2 = b by ring]
    exact ⟨fun hf => ⟨hVM hf, (hV f (hVM hf)).1 hf⟩, fun ⟨hf, h⟩ => (hV f hf).2 h⟩

end CliffordAnalysis
