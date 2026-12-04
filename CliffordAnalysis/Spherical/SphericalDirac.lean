/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.LaplaceBeltramiSphere

/-!
# The spherical Dirac operator on the sphere

`Polynomial/Angular.lean` defines the angular Dirac operator `Γ = −X D − E` on Clifford-valued
polynomials. [DSS92, II.0.1.4, p. 139] introduces it as an operator on the sphere — `∂ₓ = ω(∂_r +
Γ/r)` with `Γ` acting on the angular coordinates only, the *spherical Dirac operator*. This file
shows that it is one: `(Γ P)|_S` depends only on `P|_S`, so `Γ` descends to the restrictions of
polynomials to `S^{n−1}`, as `Spherical/LaplaceBeltramiSphere.lean` does for `Δ_S`.

## Main results

* `polynomialAngular_polynomialRadiusPower` — `Γ` commutes with `|x|^{2j}`.
* `sphereRestrict_polynomialAngular_eq_of_sphereRestrict_eq` — **`Γ` is well defined on the
  sphere**: `P|_S = Q|_S` implies `(Γ P)|_S = (Γ Q)|_S`, for every `n`. Route as for `Δ_S`: `Γ`
  commutes with `|x|^{2j}`, which is `1` on the sphere, so `(Γ P)|_S = (Γ G)|_S` for the harmonic
  `G` with `G|_S = P|_S`, which `P|_S` determines.
* `sphereAngular`, `sphereAngular_rangeRestrict` — **the operator on restricted polynomials**,
  `Γ (P|_S) = (Γ P)|_S`.
* `sphereLaplaceBeltrami_eq_sphereAngular` — **`Δ_S = ((n − 2) − Γ) Γ` on the sphere**
  [DSS92, II.0.1.4, eq. (0.16), p. 140].
* `sphereAngular_rangeRestrict_polynomialPositionPower` — **the spherical monogenics are
  eigenfunctions**: `Γ (M|_S) = −k M|_S` and `Γ ((x M)|_S) = (k + n − 1) (x M)|_S` for `M`
  homogeneous monogenic of degree `k` [DSS92, II.1.12.1, Proposition 3 (i), p. 218].
* `iSup_eigenspace_sphereAngular` — for `0 < n`, **the eigenspaces of `Γ` span** the restricted
  polynomials, through the monogenic Fischer decomposition.
* `sphereInner_sphereAngular` — **`Γ` is symmetric** for `⟨f, g⟩_σ = ∫ f̄ g dσ` on restricted
  polynomials, for every `n`: on the spanning pieces `(xᵃ M_k)|_S`, those with different
  eigenvalues are orthogonal (`sphereInner_polynomialPositionPower_eq_zero_of_eigenvalue_ne`) —
  different degrees `k ≠ l`, or `M ⊥ x N` after `x² = −1` on the sphere.
* `eigenspace_sphereAngular_neg`, `eigenspace_sphereAngular_add` — **for `n ≥ 2` the eigenspaces
  are exactly `M_k|_S` (eigenvalue `−k`) and `(x M_k)|_S` (eigenvalue `k + n − 1`)**, the sphere
  form of [DSS92, II.1.12.1, Proposition 4, p. 220]: the eigenspaces of any operator are
  independent (`eigenspace_eq_of_iSup_eq_top`), the pieces of each eigenvalue span, and for
  `n ≥ 2` the values `−k ≤ 0 < l + n − 1` never meet.
* `polynomialAngular_spinActionLinear`, `sphereAngular_sphereSpinAction` — **`Γ` commutes with the
  `Spin` action** `L(s) f = s f(s̄ x s)`, on polynomials and on the sphere [DSS92, II.1.12.2, p. 221].
* `polynomialAngular_polynomialPosition`, `sphereAngular_rangeRestrict_polynomialPosition` —
  **`Γ x + x Γ = (n − 1) x`**, so on the sphere `Γ (ω F) = ω ((n − 1) − Γ) F`: multiplication by
  `ω` exchanges the eigenvalues `−k` and `k + n − 1`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `Γ` commutes with `|x|^{2j}`. -/
theorem polynomialAngular_polynomialRadiusPower (j : ℕ) (f : CliffordPolynomial n) :
    polynomialAngular (polynomialRadiusPower j f) = polynomialRadiusPower j (polynomialAngular f) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ,
        polynomialAngular_polynomialRadiusSq, ih]

/-- **`(Γ P)|_S = (Γ G)|_S`** for the harmonic `G = fischerHarmonicPart m P`. -/
theorem sphereRestrict_polynomialAngular_fischerHarmonicPart {m : ℕ}
    {P : CliffordPolynomial n} (hP : ∀ k, m < k → cliffordHomogeneousComponent k P = 0) :
    sphereRestrict n (polynomialAngular (fischerHarmonicPart m P)) =
      sphereRestrict n (polynomialAngular P) := by
  have h := map_eq_map_fischerHarmonicPart (sphereRestrict n ∘ₗ polynomialAngularLinearMap)
    (fun j Q => by
      simp only [LinearMap.comp_apply, polynomialAngularLinearMap_apply]
      rw [polynomialAngular_polynomialRadiusPower, sphereRestrict_polynomialRadiusPower]) hP
  simp only [LinearMap.comp_apply, polynomialAngularLinearMap_apply] at h
  exact h.symm

/-- **`Γ` is well defined on the sphere**: if `P|_S = Q|_S` then `(Γ P)|_S = (Γ Q)|_S`. No
hypothesis on `n`. -/
theorem sphereRestrict_polynomialAngular_eq_of_sphereRestrict_eq
    {P Q : CliffordPolynomial n} (h : sphereRestrict n P = sphereRestrict n Q) :
    sphereRestrict n (polynomialAngular P) = sphereRestrict n (polynomialAngular Q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim _ _
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  obtain ⟨m', hm'⟩ := exists_cliffordHomogeneousComponent_eq_zero Q
  rw [← sphereRestrict_polynomialAngular_fischerHarmonicPart hm,
    ← sphereRestrict_polynomialAngular_fischerHarmonicPart hm',
    eq_of_polynomialHarmonic_of_sphereRestrict_eq hn (polynomialHarmonic_fischerHarmonicPart hn m P)
      (polynomialHarmonic_fischerHarmonicPart hn m' Q)
      ((sphereRestrict_fischerHarmonicPart hm).trans
        (h.trans (sphereRestrict_fischerHarmonicPart hm').symm))]

/-- `P ↦ (Γ P)|_S` vanishes on the kernel of restriction. -/
theorem ker_sphereRestrict_le_ker_angular :
    LinearMap.ker (sphereRestrict n) ≤
      LinearMap.ker ((sphereRestrict n).rangeRestrict ∘ₗ polynomialAngularLinearMap) :=
  fun P hP => by
    rw [LinearMap.mem_ker] at hP ⊢
    apply Subtype.ext
    rw [LinearMap.comp_apply, LinearMap.codRestrict_apply, polynomialAngularLinearMap_apply,
      sphereRestrict_polynomialAngular_eq_of_sphereRestrict_eq (Q := 0)
        (by rw [hP, map_zero]), ← polynomialAngularLinearMap_apply, map_zero, map_zero,
      ZeroMemClass.coe_zero]

/-- **The spherical Dirac operator of `S^{n−1}` on the restrictions of Clifford polynomials**:
`Γ (P|_S) = (Γ P)|_S`, well defined by `sphereRestrict_polynomialAngular_eq_of_sphereRestrict_eq`. -/
def sphereAngular (n : ℕ) : Module.End ℝ (LinearMap.range (sphereRestrict n)) :=
  (LinearMap.ker (sphereRestrict n)).liftQ _ ker_sphereRestrict_le_ker_angular ∘ₗ
    (sphereRestrict n).quotKerEquivRange.symm.toLinearMap

/-- **The defining property**: `Γ (P|_S) = (Γ P)|_S`. -/
theorem sphereAngular_rangeRestrict (P : CliffordPolynomial n) :
    sphereAngular n ((sphereRestrict n).rangeRestrict P) =
      (sphereRestrict n).rangeRestrict (polynomialAngular P) := by
  have h : (sphereRestrict n).quotKerEquivRange.symm ((sphereRestrict n).rangeRestrict P) =
      Submodule.Quotient.mk P := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk _ _).symm
  rw [sphereAngular, LinearMap.comp_apply, LinearEquiv.coe_coe, h, Submodule.liftQ_apply,
    LinearMap.comp_apply, polynomialAngularLinearMap_apply]

/-- **`Δ_S = ((n − 2) − Γ) Γ` on the sphere** [DSS92, II.0.1.4, eq. (0.16), p. 140]. -/
theorem sphereLaplaceBeltrami_eq_sphereAngular :
    sphereLaplaceBeltrami n = ((n : ℝ) - 2) • sphereAngular n - sphereAngular n * sphereAngular n := by
  apply LinearMap.ext
  rintro ⟨F, P, rfl⟩
  have hF : (⟨sphereRestrict n P, P, rfl⟩ : LinearMap.range (sphereRestrict n)) =
      (sphereRestrict n).rangeRestrict P := rfl
  rw [hF, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
    sphereLaplaceBeltrami_rangeRestrict, sphereAngular_rangeRestrict, sphereAngular_rangeRestrict,
    polynomialLaplaceBeltrami_eq_angular, map_sub, map_smul]

/-- **The spherical monogenics are eigenfunctions of `Γ`**: `Γ (M|_S) = −k M|_S` for `M`
homogeneous monogenic of degree `k`, and `Γ ((x M)|_S) = (k + n − 1) (x M)|_S`
([DSS92, II.1.12.1, Proposition 3 (i), p. 218]). -/
theorem sphereAngular_rangeRestrict_polynomialPositionPower {k : ℕ} {M : CliffordPolynomial n}
    (hM : M ∈ homogeneousCliffordSubmodule n k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    sphereAngular n ((sphereRestrict n).rangeRestrict (polynomialPositionPower s M)) =
      (if Even s then -(k : ℝ) else (k + n : ℝ) - 1) •
        (sphereRestrict n).rangeRestrict (polynomialPositionPower s M) := by
  rw [sphereAngular_rangeRestrict, polynomialAngular_polynomialPositionPower hM hmono, map_smul]

/-- **The eigenspaces of `Γ` span the restricted polynomials**, `0 < n`: by the monogenic Fischer
decomposition each homogeneous component of `P` is `∑ₛ xˢ Mₛ`, and each `(xˢ Mₛ)|_S` is an
eigenvector ([DSS92, II.1.12.1, Propositions 3 and 4]). -/
theorem iSup_eigenspace_sphereAngular (hn : 0 < n) :
    ⨆ μ, Module.End.eigenspace (sphereAngular n) μ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨F, P, rfl⟩ -
  have hF : (⟨sphereRestrict n P, P, rfl⟩ : LinearMap.range (sphereRestrict n)) =
      (sphereRestrict n).rangeRestrict P := rfl
  rw [hF]
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  rw [← sum_range_cliffordHomogeneousComponent hm, map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  obtain ⟨M, hM⟩ := fischerAssembly_surjective hn
    (⟨cliffordHomogeneousComponent d P, cliffordHomogeneousComponent_mem d P⟩ :
      HomogeneousCliffordPolynomial n d)
  have hd : cliffordHomogeneousComponent d P = (fischerAssembly n d M).1 := by rw [hM]
  rw [hd, fischerAssembly_apply, map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  have hMs := (mem_homogeneousMonogenicSubmodule _).mp (M s).2
  exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.2
    (sphereAngular_rangeRestrict_polynomialPositionPower hMs.1 hMs.2 s))

/-! ### Symmetry -/

/-- On the sphere `x² = −1`: `(x^{s+2} P)|_S = −(x^s P)|_S`. -/
theorem sphereRestrict_polynomialPositionPower_add_two (s : ℕ) (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialPositionPower (s + 2) P) =
      -sphereRestrict n (polynomialPositionPower s P) := by
  rw [polynomialPositionPower_succ, polynomialPositionPower_succ,
    polynomialPosition_sq_eq_neg_radiusSq, map_neg, sphereRestrict_polynomialRadiusSq]

/-- `(x^{2j + r} P)|_S = (−1)^j (x^r P)|_S`. -/
theorem sphereRestrict_polynomialPositionPower_two_mul_add (j r : ℕ) (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialPositionPower (2 * j + r) P) =
      ((-1 : ℝ) ^ j) • sphereRestrict n (polynomialPositionPower r P) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) + r = (2 * j + r) + 2 by ring, sphereRestrict_polynomialPositionPower_add_two,
      ih, pow_succ, mul_neg_one, neg_smul]

/-- The eigenvalue of `Γ` on `xˢ M_k`: `−k` for `s` even, `k + n − 1` for `s` odd. -/
def sphereAngularEigenvalue (n k s : ℕ) : ℝ :=
  if Even s then -(k : ℝ) else (k + n : ℝ) - 1

/-- **Pieces with different `Γ`-eigenvalues are orthogonal on the sphere**: for `M ∈ M_k`,
`N ∈ M_l`, `⟨(xᵃ M)|_S, (xᵇ N)|_S⟩_σ = 0` unless the eigenvalues agree. -/
theorem sphereInner_polynomialPositionPower_eq_zero_of_eigenvalue_ne {k l a b : ℕ}
    {M N : CliffordPolynomial n} (hM : M ∈ homogeneousMonogenicSubmodule n k)
    (hN : N ∈ homogeneousMonogenicSubmodule n l)
    (h : sphereAngularEigenvalue n k a ≠ sphereAngularEigenvalue n l b) :
    sphereInner (sphereRestrict n (polynomialPositionPower a M))
      (sphereRestrict n (polynomialPositionPower b N)) = 0 := by
  rcases ne_or_eq k l with hkl | rfl
  · exact sphereInner_polynomialPositionPower_eq_zero_of_ne hM hN hkl a b
  obtain ⟨i, ra, hra, rfl⟩ : ∃ i r, r < 2 ∧ a = 2 * i + r := ⟨a / 2, a % 2, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod a 2).symm⟩
  obtain ⟨j, rb, hrb, rfl⟩ : ∃ j r, r < 2 ∧ b = 2 * j + r := ⟨b / 2, b % 2, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod b 2).symm⟩
  rw [sphereRestrict_polynomialPositionPower_two_mul_add, sphereRestrict_polynomialPositionPower_two_mul_add,
    sphereInner_smul_left, sphereInner_smul_right]
  have hne : ra ≠ rb := by
    rintro rfl
    apply h
    simp only [sphereAngularEigenvalue, Nat.even_add, Nat.even_mul, even_two, true_or, true_iff]
  have hz : sphereInner (sphereRestrict n (polynomialPositionPower ra M))
      (sphereRestrict n (polynomialPositionPower rb N)) = 0 := by
    interval_cases ra <;> interval_cases rb
    · exact absurd rfl hne
    · exact sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero hM hN
    · rw [← cliffordConj_sphereInner, show polynomialPositionPower 0 N = N from rfl,
        show polynomialPositionPower 1 M = polynomialPosition M from rfl,
        sphereInner_homogeneousMonogenic_polynomialPosition_eq_zero hN hM, map_zero]
    · exact absurd rfl hne
  rw [hz, smul_zero, smul_zero]

/-- The monogenic Fischer pieces `xˢ M` span the Clifford polynomials, `0 < n`. -/
theorem span_polynomialPositionPower_homogeneousMonogenic (hn : 0 < n) :
    Submodule.span ℝ {P : CliffordPolynomial n | ∃ k s M, M ∈ homogeneousMonogenicSubmodule n k ∧
      P = polynomialPositionPower s M} = ⊤ := by
  rw [eq_top_iff]
  intro P _
  obtain ⟨m, hm⟩ := exists_cliffordHomogeneousComponent_eq_zero P
  rw [← sum_range_cliffordHomogeneousComponent hm]
  refine Submodule.sum_mem _ fun d _ => ?_
  obtain ⟨M, hM⟩ := fischerAssembly_surjective hn
    (⟨cliffordHomogeneousComponent d P, cliffordHomogeneousComponent_mem d P⟩ :
      HomogeneousCliffordPolynomial n d)
  have hd : cliffordHomogeneousComponent d P = (fischerAssembly n d M).1 := by rw [hM]
  rw [hd, fischerAssembly_apply]
  exact Submodule.sum_mem _ fun s _ => Submodule.subset_span ⟨_, s, _, (M s).2, rfl⟩

/-- **`Γ` is symmetric for the sphere pairing** on restricted polynomials:
`⟨Γ F, G⟩_σ = ⟨F, Γ G⟩_σ`. No hypothesis on `n`. -/
theorem sphereInner_sphereAngular (F G : LinearMap.range (sphereRestrict n)) :
    sphereInner (sphereAngular n F : unitSphere n → EuclideanCliffordAlgebra n) G =
      sphereInner F (sphereAngular n G : unitSphere n → EuclideanCliffordAlgebra n) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [sphereInner_of_eq_zero hn, sphereInner_of_eq_zero hn]
  obtain ⟨P, rfl⟩ := LinearMap.surjective_rangeRestrict (sphereRestrict n) F
  obtain ⟨Q, rfl⟩ := LinearMap.surjective_rangeRestrict (sphereRestrict n) G
  rw [sphereAngular_rangeRestrict, sphereAngular_rangeRestrict]
  simp only [LinearMap.codRestrict_apply]
  have key : sphereInnerBilin n ∘ₗ polynomialAngularLinearMap =
      (sphereInnerBilin n).compl₂ polynomialAngularLinearMap := by
    refine LinearMap.ext_on (span_polynomialPositionPower_homogeneousMonogenic hn) ?_
    rintro _ ⟨k, a, M, hM, rfl⟩
    refine LinearMap.ext_on (span_polynomialPositionPower_homogeneousMonogenic hn) ?_
    rintro _ ⟨l, b, N, hN, rfl⟩
    have hM' := (mem_homogeneousMonogenicSubmodule _).mp hM
    have hN' := (mem_homogeneousMonogenicSubmodule _).mp hN
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, polynomialAngularLinearMap_apply,
      sphereInnerBilin, LinearMap.mk₂_apply, polynomialAngular_polynomialPositionPower hM'.1 hM'.2,
      polynomialAngular_polynomialPositionPower hN'.1 hN'.2, map_smul, LinearMap.smul_apply]
    by_cases he : sphereAngularEigenvalue n k a = sphereAngularEigenvalue n l b
    · simp only [sphereAngularEigenvalue] at he
      rw [he]
    · rw [sphereInner_polynomialPositionPower_eq_zero_of_eigenvalue_ne hM hN he, smul_zero, smul_zero]
  have := LinearMap.congr_fun₂ key P Q
  simpa only [LinearMap.comp_apply, LinearMap.compl₂_apply, polynomialAngularLinearMap_apply,
    sphereInnerBilin, LinearMap.mk₂_apply] using this

/-! ### The eigenspaces -/

/-- If submodules `W μ ≤ E_μ` of the eigenspaces of `T` together span, each eigenspace is its
`W μ`: the eigenspaces are independent. -/
theorem eigenspace_eq_of_iSup_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (W : ℝ → Submodule ℝ V) (hW : ∀ μ, W μ ≤ T.eigenspace μ)
    (htop : ⨆ μ, W μ = ⊤) (μ : ℝ) : T.eigenspace μ = W μ := by
  refine le_antisymm (fun v hv => ?_) (hW μ)
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp W v).1 (htop ▸ Submodule.mem_top)
  have hsplit : v = (f.erase μ).sum (fun _ x => x) + f μ := by
    rw [← hsum]
    conv_lhs => rw [← Finsupp.erase_add_single μ f]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hrest : (f.erase μ).sum (fun _ x => x) ∈ ⨆ j, ⨆ (_ : j ≠ μ), T.eigenspace j := by
    refine Submodule.finsuppSum_mem _ _ _ _ fun j hj => ?_
    have hjμ : j ≠ μ := fun h => by simp [h] at hj
    have hmem : (f.erase μ) j ∈ T.eigenspace j := by
      rw [Finsupp.erase_ne hjμ]; exact hW j (hf j)
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hjμ hmem)
  have hin : (f.erase μ).sum (fun _ x => x) ∈ T.eigenspace μ := by
    have : (f.erase μ).sum (fun _ x => x) = v - f μ := by rw [hsplit]; abel
    rw [this]
    exact Submodule.sub_mem _ hv (hW μ (hf μ))
  have h0 := Submodule.disjoint_def.1 ((iSupIndep_def.1 (Module.End.eigenspaces_iSupIndep T)) μ) _ hin
    hrest
  rw [hsplit, h0, zero_add]
  exact hf μ

/-- The span of the restricted pieces `(xˢ M_k)|_S` with `Γ`-eigenvalue `μ`. -/
def sphereAngularPieces (n : ℕ) (μ : ℝ) : Submodule ℝ (LinearMap.range (sphereRestrict n)) :=
  Submodule.span ℝ {F | ∃ k s M, M ∈ homogeneousMonogenicSubmodule n k ∧
    sphereAngularEigenvalue n k s = μ ∧ F = (sphereRestrict n).rangeRestrict (polynomialPositionPower s M)}

/-- Each piece is an eigenvector: `W_μ ≤ E_μ`. -/
theorem sphereAngularPieces_le_eigenspace (μ : ℝ) :
    sphereAngularPieces n μ ≤ Module.End.eigenspace (sphereAngular n) μ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, s, M, hM, rfl, rfl⟩
  have hM' := (mem_homogeneousMonogenicSubmodule _).mp hM
  exact Module.End.mem_eigenspace_iff.2 (sphereAngular_rangeRestrict_polynomialPositionPower hM'.1 hM'.2 s)

/-- The pieces span the restricted polynomials, `0 < n`. -/
theorem iSup_sphereAngularPieces (hn : 0 < n) : ⨆ μ, sphereAngularPieces n μ = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨F, P, rfl⟩ -
  have hF : (⟨sphereRestrict n P, P, rfl⟩ : LinearMap.range (sphereRestrict n)) =
      (sphereRestrict n).rangeRestrict P := rfl
  rw [hF]
  have hP : P ∈ Submodule.span ℝ {P : CliffordPolynomial n | ∃ k s M,
      M ∈ homogeneousMonogenicSubmodule n k ∧ P = polynomialPositionPower s M} := by
    rw [span_polynomialPositionPower_homogeneousMonogenic hn]; trivial
  clear hF
  induction hP using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, s, M, hM, rfl⟩ := hx
    exact Submodule.mem_iSup_of_mem (sphereAngularEigenvalue n k s)
      (Submodule.subset_span ⟨k, s, M, hM, rfl, rfl⟩)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- **The eigenspaces of `Γ` on the sphere are spanned by the pieces**, `0 < n`. -/
theorem eigenspace_sphereAngular_eq_sphereAngularPieces (hn : 0 < n) (μ : ℝ) :
    Module.End.eigenspace (sphereAngular n) μ = sphereAngularPieces n μ :=
  eigenspace_eq_of_iSup_eq_top _ _ sphereAngularPieces_le_eigenspace (iSup_sphereAngularPieces hn) μ

/-- `x² = −1` on the sphere, in the range of restriction. -/
theorem rangeRestrict_polynomialPositionPower_two_mul_add (j r : ℕ) (P : CliffordPolynomial n) :
    (sphereRestrict n).rangeRestrict (polynomialPositionPower (2 * j + r) P) =
      ((-1 : ℝ) ^ j) • (sphereRestrict n).rangeRestrict (polynomialPositionPower r P) :=
  Subtype.ext (sphereRestrict_polynomialPositionPower_two_mul_add j r P)

/-- **The eigenspace of `−k` is exactly `M_k|_S`**, `n ≥ 2` [DSS92, II.1.12.1, Proposition 4]. -/
theorem eigenspace_sphereAngular_neg (hn : 2 ≤ n) (k : ℕ) :
    Module.End.eigenspace (sphereAngular n) (-(k : ℝ)) =
      (homogeneousMonogenicSubmodule n k).map (sphereRestrict n).rangeRestrict := by
  rw [eigenspace_sphereAngular_eq_sphereAngularPieces (by omega)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun M hM => ?_)
  · rintro _ ⟨l, s, M, hM, he, rfl⟩
    obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ∧ s = 2 * j + r :=
      ⟨s / 2, s % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod s 2).symm⟩
    interval_cases r
    · have hl : l = k := by
        simp only [sphereAngularEigenvalue, add_zero, even_two, Even.mul_right, ↓reduceIte,
          neg_inj, Nat.cast_inj] at he
        exact he
      subst hl
      rw [rangeRestrict_polynomialPositionPower_two_mul_add]
      exact Submodule.smul_mem _ _ ⟨M, hM, rfl⟩
    · exfalso
      have hodd : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)
      simp only [sphereAngularEigenvalue, hodd, ↓reduceIte] at he
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  · exact Submodule.subset_span ⟨k, 0, M, hM, by simp [sphereAngularEigenvalue], rfl⟩

/-- **The eigenspace of `k + n − 1` is exactly `(x M_k)|_S`**, `n ≥ 2`
[DSS92, II.1.12.1, Proposition 4]. -/
theorem eigenspace_sphereAngular_add (hn : 2 ≤ n) (k : ℕ) :
    Module.End.eigenspace (sphereAngular n) ((k + n : ℝ) - 1) =
      ((homogeneousMonogenicSubmodule n k).map polynomialPositionLinearMap).map
        (sphereRestrict n).rangeRestrict := by
  rw [eigenspace_sphereAngular_eq_sphereAngularPieces (by omega)]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 ?_)
  · rintro _ ⟨l, s, M, hM, he, rfl⟩
    obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 2 ∧ s = 2 * j + r :=
      ⟨s / 2, s % 2, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod s 2).symm⟩
    interval_cases r
    · exfalso
      simp only [sphereAngularEigenvalue, add_zero, even_two, Even.mul_right, ↓reduceIte] at he
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · have hodd : ¬ Even (2 * j + 1) := Nat.not_even_iff_odd.2 (odd_two_mul_add_one j)
      have hl : l = k := by
        simp only [sphereAngularEigenvalue, hodd, ↓reduceIte] at he
        exact_mod_cast (by linarith : (l : ℝ) = k)
      subst hl
      rw [rangeRestrict_polynomialPositionPower_two_mul_add]
      exact Submodule.smul_mem _ _ ⟨_, ⟨M, hM, rfl⟩, rfl⟩
  · rintro _ ⟨M, hM, rfl⟩
    exact Submodule.subset_span ⟨k, 1, M, hM, by
      simp [sphereAngularEigenvalue], rfl⟩

/-! ### The `Spin` action -/

/-- **`[D, L(s)] = 0`** for `s ∈ Spin`. -/
theorem polynomialDirac_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialDirac (spinActionLinear s f) = spinActionLinear s (polynomialDirac f) :=
  polynomialDirac_spinSubst (pinGroup.star_mul_self_of_mem s.2.1) (spinMatrix_spec s) f

/-- **`Γ` commutes with the `Spin` action on polynomials**: [DSS92, II.1.12.2, p. 221] notes that
`2Γ = n − (XD − DX)` lies in the algebra generated by `X` and `D`, which commute with `L(s)`
(Proposition 1). -/
theorem polynomialAngular_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialAngular (spinActionLinear s f) = spinActionLinear s (polynomialAngular f) := by
  have h2 : (2 : ℝ) • polynomialAngular (spinActionLinear s f) =
      (2 : ℝ) • spinActionLinear s (polynomialAngular f) := by
    rw [polynomialAngular_two_smul]
    conv_rhs => rw [← map_smul, polynomialAngular_two_smul]
    rw [map_sub, map_sub, map_smul, polynomialDirac_spinActionLinear,
      polynomialPosition_spinActionLinear, polynomialPosition_spinActionLinear,
      polynomialDirac_spinActionLinear]
  exact smul_right_injective _ two_ne_zero h2

/-- The same, read on functions: if `F = P|_S` then `Γ F = (Γ P)|_S`. -/
theorem coe_sphereAngular_of_eq {F : LinearMap.range (sphereRestrict n)}
    {P : CliffordPolynomial n} (hF : (F : unitSphere n → EuclideanCliffordAlgebra n) =
      sphereRestrict n P) :
    (sphereAngular n F : unitSphere n → EuclideanCliffordAlgebra n) =
      sphereRestrict n (polynomialAngular P) := by
  rw [show F = (sphereRestrict n).rangeRestrict P from Subtype.ext hF, sphereAngular_rangeRestrict]
  rfl

/-- The `Spin` action preserves the restricted polynomials. -/
theorem sphereSpinAction_mem_range (s : spinGroup (euclideanQuadraticForm n))
    (F : LinearMap.range (sphereRestrict n)) :
    sphereSpinAction s (F : unitSphere n → EuclideanCliffordAlgebra n) ∈
      LinearMap.range (sphereRestrict n) := by
  obtain ⟨P, hP⟩ := F.2
  exact ⟨spinActionLinear s P, by rw [sphereRestrict_spinActionLinear, hP]⟩

/-- **`Γ` commutes with `Spin` on the sphere**: `Γ (L(s) F) = L(s) (Γ F)` for restricted
polynomials, `L(s) F(ω) = s F(s̄ ω s)`. -/
theorem sphereAngular_sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (F : LinearMap.range (sphereRestrict n)) :
    (sphereAngular n ⟨_, sphereSpinAction_mem_range s F⟩ :
        unitSphere n → EuclideanCliffordAlgebra n) =
      sphereSpinAction s (sphereAngular n F : unitSphere n → EuclideanCliffordAlgebra n) := by
  obtain ⟨P, hP⟩ := F.2
  rw [coe_sphereAngular_of_eq (P := spinActionLinear s P)
      (by rw [sphereRestrict_spinActionLinear, hP]),
    coe_sphereAngular_of_eq hP.symm, polynomialAngular_spinActionLinear,
    sphereRestrict_spinActionLinear]

/-! ### `Γ` and multiplication by `x` -/

/-- **`Γ x + x Γ = (n − 1) x`** on Clifford polynomials: from `D x + x D = −2E − n` and
`[E, x] = x`. -/
theorem polynomialAngular_polynomialPosition (f : CliffordPolynomial n) :
    polynomialAngular (polynomialPosition f) + polynomialPosition (polynomialAngular f) =
      ((n : ℝ) - 1) • polynomialPosition f := by
  have h1 := congrArg polynomialPositionLinearMap (polynomialDirac_polynomialPosition_anticomm f)
  have h2 := polynomialEuler_polynomialPosition f
  simp only [map_add, map_sub, map_neg, map_nsmul] at h1
  change polynomialPosition (polynomialDirac (polynomialPosition f)) +
      polynomialPosition (polynomialPosition (polynomialDirac f)) =
    -(2 • polynomialPosition (polynomialEuler f)) - n • polynomialPosition f at h1
  have hP : ∀ a b : CliffordPolynomial n,
      polynomialPosition (-a - b) = -polynomialPosition a - polynomialPosition b := fun a b => by
    change polynomialPositionLinearMap (-a - b) = _
    rw [map_sub, map_neg]; rfl
  rw [polynomialAngular, polynomialAngular, hP, h2]
  rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h1
  have h3 := eq_sub_of_add_eq h1
  rw [h3]
  push_cast
  module

/-- **`Γ (ω F) = ω ((n − 1) − Γ) F` on the sphere**, for restricted polynomials. -/
theorem sphereAngular_rangeRestrict_polynomialPosition (P : CliffordPolynomial n) :
    sphereAngular n ((sphereRestrict n).rangeRestrict (polynomialPosition P)) =
      ((n : ℝ) - 1) • (sphereRestrict n).rangeRestrict (polynomialPosition P) -
        (sphereRestrict n).rangeRestrict (polynomialPosition (polynomialAngular P)) := by
  rw [sphereAngular_rangeRestrict, ← map_smul, ← map_sub, ← polynomialAngular_polynomialPosition,
    add_sub_cancel_right]

end CliffordAnalysis
