/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Polynomial.Basic
public import CliffordAnalysis.Spherical.Dirichlet
public import CliffordAnalysis.Spherical.OmegaMultiplication
public import CliffordAnalysis.Spherical.SphericalDiracL2

/-!
# The eigenspaces of `Γ` on `L²(σ; Cl_{0,n})` and polynomials in `Γ`

`Spherical/SphericalDiracL2.lean` has the spherical Dirac operator `Γ` on `L²(σ; Cl_{0,n})` as the
diagonal operator with eigenvalue `−k` on `M_k` and `k + n − 1` on `ω M_k`, self-adjoint and
essentially self-adjoint on the restricted polynomials [DSS92, II.1.3, Theorem 1.3.5, p. 168].
This module proves the two theorems of [DSS92, II.1.3, p. 171] that follow it, with `n = m + 1`:

* **Theorem 1.3.6** — `M⁺(k; V)` and `M⁻(k; V)` are the only eigenspaces of `Γ`, for the
  eigenvalues `−k` and `k + m`; so `σ_p(Γ) = {−k, k + m : k ∈ ℕ}`.
* **Theorem 1.3.7** — for a real polynomial `p(λ) = ∑ⱼ aⱼ λʲ` of degree `d`, the operator
  `∑ⱼ aⱼ Γʲ` on `dom(Γᵈ)` is self-adjoint with pure point spectrum `{p(μ) : μ ∈ σ_p(Γ)}`.

The source obtains both from the spectral family of `Γ`; here they are statements about diagonal
operators along a Hilbert sum (`Analysis/DiagonalOperator.lean`), proved for any index type and
then read for `Γ`. `M⁻(k; V)` is `ω M_k` on the sphere (`mem_sphericalMonogenicPositionL2_iff`).

## Main results

* `diagonalOperator_eq_smul_iff_mem` — for a diagonal operator, if `λ = μⱼ` for exactly one `j`,
  the `λ`-eigenvectors are the elements of `Vⱼ`; `linearPMapPointSpectrum_diagonalOperator` —
  the point spectrum is `{μₖ : Vₖ ≠ 0}`.
* `mem_graph_diagonalOperator_eval_iff` — `T_{p∘μ}` is `∑ⱼ aⱼ T_μʲ` on `dom(T_μᵈ)`, graphs
  included: `(x, y)` is in its graph iff there are `x = c₀, c₁, …, c_d` with `T_μ cⱼ = cⱼ₊₁` and
  `y = ∑ⱼ aⱼ cⱼ`.
* `sphereAngularL2_eq_smul_iff` — **[DSS92, Theorem 1.3.6]**, `n ≥ 2`: for `f` in the domain,
  `Γ f = −k f ⟺ f ∈ M_k` and `Γ f = (k + n − 1) f ⟺ f ∈ ω M_k`;
  `exists_of_sphereAngularL2_eq_smul` — every eigenvector is in one of them;
  `linearPMapPointSpectrum_sphereAngularL2` — `σ_p(Γ) = {−k, k + n − 1 : k ∈ ℕ}`.
* `sphereAngularPolyL2` — `p(Γ)`; `mem_graph_sphereAngularPolyL2_iff` identifies it with
  `∑ⱼ aⱼ Γʲ` on `dom(Γᵈ)`, `isSelfAdjoint_sphereAngularPolyL2` — **[DSS92, Theorem 1.3.7]**, it is
  self-adjoint, `linearPMapPointSpectrum_sphereAngularPolyL2` — with point spectrum
  `p(σ_p(Γ))`, and `sphereAngularPolyL2_of_mem` — each piece of the Hilbert sum
  `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` is in an eigenspace, so the spectrum is pure point.

The source states Theorem 1.3.7 for `deg p ≥ 1`; here `p` is any real polynomial (for constant `p`
the operator is `a₀` on all of `L²`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Polynomial

open scoped LinearPMap

namespace CliffordAnalysis

/-- The point spectrum of an unbounded operator: the `λ` with `T x = λ x` for some `x ≠ 0` in the
domain. -/
def linearPMapPointSpectrum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗ.[ℝ] E) : Set ℝ :=
  {l | ∃ x : T.domain, (x : E) ≠ 0 ∧ T x = l • (x : E)}

/-- **Powers below the degree are bounded by a polynomial**: `|t|ʲ ≤ A |p(t)| + B` on `ℝ` for
`j ≤ deg p`. -/
theorem exists_abs_pow_le_abs_eval (p : ℝ[X]) {j : ℕ} (hj : j ≤ p.natDegree) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ t : ℝ, |t| ^ j ≤ A * |p.eval t| + B := by
  by_cases hp : p = 0
  · subst hp
    rw [natDegree_zero, Nat.le_zero] at hj
    subst hj
    exact ⟨0, 1, le_rfl, zero_le_one, fun t => by simp⟩
  have hdeg : (X ^ j : ℝ[X]).degree ≤ p.degree := by
    rw [degree_X_pow, degree_eq_natDegree hp]
    exact_mod_cast hj
  obtain ⟨C, hC⟩ := (isBigO_cobounded_of_degree_le hdeg).bound
  obtain ⟨R, -, hR⟩ := Filter.hasBasis_cobounded_norm.eventually_iff.1 hC
  refine ⟨max C 0, max R 0 ^ j, le_max_right _ _, by positivity, fun t => ?_⟩
  have hB : 0 ≤ max R 0 ^ j := by positivity
  by_cases ht : R ≤ ‖t‖
  · have h1 := hR ht
    simp only [eval_X_pow, norm_pow, Real.norm_eq_abs] at h1
    have h2 : C * |p.eval t| ≤ max C 0 * |p.eval t| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
    linarith
  · push Not at ht
    rw [Real.norm_eq_abs] at ht
    have h1 : |t| ^ j ≤ max R 0 ^ j :=
      pow_le_pow_left₀ (abs_nonneg _) (ht.le.trans (le_max_left _ _)) j
    have h2 : 0 ≤ max C 0 * |p.eval t| := by positivity
    linarith

section Diagonal

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : ι → Submodule ℝ E} [∀ k, (V k).HasOrthogonalProjection]
  (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ) (μ : ι → ℝ)

include hH in
/-- Vectors with the same projections onto every piece of a Hilbert sum are equal. -/
theorem eq_of_forall_starProjection_eq {u v : E}
    (h : ∀ k, (V k).starProjection u = (V k).starProjection v) : u = v := by
  have hu := hasSum_starProjection_of_isHilbertSum hH u
  simp_rw [h] at hu
  exact hu.unique (hasSum_starProjection_of_isHilbertSum hH v)

/-- **Eigenvectors of a diagonal operator**: `T x = λ x` iff `x` has no component on the pieces
with `μₖ ≠ λ`. -/
theorem diagonalOperator_eq_smul_iff (x : (diagonalOperator hH.OrthogonalFamily μ).domain)
    (l : ℝ) :
    diagonalOperator hH.OrthogonalFamily μ x = l • (x : E) ↔
      ∀ k, μ k ≠ l → (V k).starProjection (x : E) = 0 := by
  constructor
  · intro hx k hk
    have h := starProjection_diagonalOperator hH.OrthogonalFamily μ x k
    rw [hx, map_smul] at h
    have h' : (μ k - l) • (V k).starProjection (x : E) = 0 := by rw [sub_smul, ← h, sub_self]
    exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hk)
  · intro hx
    refine eq_of_forall_starProjection_eq hH fun k => ?_
    rw [starProjection_diagonalOperator, map_smul]
    by_cases hk : μ k = l
    · rw [hk]
    · rw [hx k hk, smul_zero, smul_zero]

/-- **The eigenspace of a simple eigenvalue is its piece**: if `λ = μⱼ` and `μₖ ≠ λ` for every
`k ≠ j`, then `T x = λ x` iff `x ∈ Vⱼ`. -/
theorem diagonalOperator_eq_smul_iff_mem {j : ι} {l : ℝ} (hj : μ j = l)
    (huniq : ∀ k, μ k = l → k = j) (x : (diagonalOperator hH.OrthogonalFamily μ).domain) :
    diagonalOperator hH.OrthogonalFamily μ x = l • (x : E) ↔ (x : E) ∈ V j := by
  constructor
  · intro hx
    have h0 := (diagonalOperator_eq_smul_iff hH μ x l).1 hx
    have hxj : (x : E) = (V j).starProjection (x : E) := by
      refine eq_of_forall_starProjection_eq hH fun k => ?_
      by_cases hk : k = j
      · subst hk
        exact (Submodule.starProjection_eq_self_iff.2
          (Submodule.starProjection_apply_mem _ _)).symm
      · rw [h0 k fun h => hk (huniq k h), starProjection_eq_zero_of_mem hH.OrthogonalFamily
          (Ne.symm hk) (Submodule.starProjection_apply_mem _ _)]
    rw [hxj]
    exact Submodule.starProjection_apply_mem _ _
  · intro hx
    have h := diagonalOperator_of_mem hH.OrthogonalFamily μ hx
    rw [← hj]
    exact h

/-- **The point spectrum of a diagonal operator** is `{μₖ : Vₖ ≠ 0}`. -/
theorem linearPMapPointSpectrum_diagonalOperator :
    linearPMapPointSpectrum (diagonalOperator hH.OrthogonalFamily μ) =
      {l | ∃ k, V k ≠ ⊥ ∧ μ k = l} := by
  ext l
  constructor
  · rintro ⟨x, hx0, hx⟩
    change ∃ k, V k ≠ ⊥ ∧ μ k = l
    by_contra hcon
    push Not at hcon
    refine hx0 (eq_of_forall_starProjection_eq hH fun k => ?_)
    rw [map_zero]
    by_cases hk : μ k = l
    · have hbot : V k = ⊥ := by
        by_contra hne
        exact hcon k hne hk
      rw [Submodule.eq_bot_iff] at hbot
      exact hbot _ (Submodule.starProjection_apply_mem (V k) (x : E))
    · exact (diagonalOperator_eq_smul_iff hH μ x l).1 hx k hk
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    exact ⟨⟨v, mem_diagonalDomain_of_mem hH.OrthogonalFamily μ hv⟩, hv0,
      diagonalOperator_of_mem hH.OrthogonalFamily μ hv⟩

include hH in
/-- The domain of `T_{p∘μ}` lies in that of `T_{μʲ}` for `j ≤ deg p`. -/
theorem mem_diagonalDomain_pow_of_eval (p : ℝ[X]) {j : ℕ} (hj : j ≤ p.natDegree) {x : E}
    (hx : x ∈ diagonalDomain V fun k => p.eval (μ k)) :
    x ∈ diagonalDomain V fun k => μ k ^ j := by
  obtain ⟨A, B, hA, hB, hAB⟩ := exists_abs_pow_le_abs_eval p hj
  refine mem_diagonalDomain_of_abs_le (fun k => μ k ^ j) hH hA le_rfl (c := B)
    (ν := fun k => p.eval (μ k)) (l := fun k => p.eval (μ k)) (fun k => ?_) hx hx
  rw [abs_pow, zero_mul, add_zero]
  exact hAB (μ k)

omit [CompleteSpace E] in
/-- `∑ⱼ aⱼ μʲ v = p(μ) v`. -/
theorem sum_coeff_smul_pow_smul (p : ℝ[X]) (t : ℝ) (v : E) :
    ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • t ^ j • v = p.eval t • v := by
  rw [eval_eq_sum_range, Finset.sum_smul]
  simp only [smul_smul]

/-- **`T_{p∘μ} = ∑ⱼ aⱼ T_μʲ` on `dom(T_μᵈ)`**, `d = deg p`: `(x, y)` lies in the graph of the
diagonal operator with eigenvalues `p(μₖ)` iff there are `c₀ = x, c₁, …, c_d` in the domain of
`T_μ`, but the last, with `T_μ cⱼ = cⱼ₊₁` (so `cⱼ = T_μʲ x`), and `y = ∑ⱼ aⱼ cⱼ`. -/
theorem mem_graph_diagonalOperator_eval_iff (p : ℝ[X]) {x y : E} :
    (x, y) ∈ (diagonalOperator hH.OrthogonalFamily fun k => p.eval (μ k)).graph ↔
      ∃ c : ℕ → E, c 0 = x ∧
        (∀ j < p.natDegree, (c j, c (j + 1)) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph) ∧
        y = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • c j := by
  rw [mem_graph_diagonalOperator_iff _ hH]
  constructor
  · rintro ⟨hx, hy⟩
    have hdom : ∀ j ≤ p.natDegree, x ∈ diagonalDomain V fun k => μ k ^ j :=
      fun j hj => mem_diagonalDomain_pow_of_eval hH μ p hj hx
    classical
    let c : ℕ → E := fun j => if h : x ∈ diagonalDomain V (fun k => μ k ^ j) then
      diagonalOperator hH.OrthogonalFamily (fun k => μ k ^ j) ⟨x, h⟩ else 0
    have hc : ∀ j ≤ p.natDegree, ∀ k,
        (V k).starProjection (c j) = μ k ^ j • (V k).starProjection x := by
      intro j hj k
      simp only [c, hdom j hj, ↓reduceDIte]
      exact starProjection_diagonalOperator hH.OrthogonalFamily _ ⟨x, hdom j hj⟩ k
    refine ⟨c, ?_, fun j hj => ?_, ?_⟩
    · refine eq_of_forall_starProjection_eq hH fun k => ?_
      rw [hc 0 (Nat.zero_le _) k, pow_zero, one_smul]
    · rw [mem_graph_diagonalOperator_iff _ hH]
      refine ⟨?_, fun k => ?_⟩
      · have h := hdom (j + 1) hj
        rw [mem_diagonalDomain] at h ⊢
        refine h.congr fun k => ?_
        rw [hc j hj.le k, smul_smul, ← pow_succ']
      · rw [hc (j + 1) hj k, hc j hj.le k, smul_smul, ← pow_succ']
    · refine eq_of_forall_starProjection_eq hH fun k => ?_
      rw [hy k, map_sum, ← sum_coeff_smul_pow_smul p (μ k)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_smul, hc j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) k]
  · rintro ⟨c, hc0, hc, rfl⟩
    have hpow : ∀ j ≤ p.natDegree, ∀ k,
        (V k).starProjection (c j) = μ k ^ j • (V k).starProjection x := by
      intro j
      induction j with
      | zero => intro _ k; rw [hc0, pow_zero, one_smul]
      | succ j ih =>
        intro hj k
        have h := ((mem_graph_diagonalOperator_iff _ hH).1 (hc j hj)).2 k
        rw [h, ih (Nat.le_of_succ_le hj) k, smul_smul, ← pow_succ']
    have hy : ∀ k, (V k).starProjection
        (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • c j) =
          p.eval (μ k) • (V k).starProjection x := by
      intro k
      rw [map_sum, ← sum_coeff_smul_pow_smul p (μ k)]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [map_smul, hpow j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) k]
    refine ⟨?_, hy⟩
    rw [mem_diagonalDomain]
    refine (hasSum_norm_sq_starProjection_of_isHilbertSum hH
      (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • c j)).summable.congr fun k => ?_
    rw [hy k]

end Diagonal

/-! ## The spherical Dirac operator -/

variable {n : ℕ}

/-- For `n ≥ 2` the eigenvalues `−k`, `k + n − 1` of `Γ` are pairwise distinct. -/
theorem sphericalDiracEigenvalue_injective (hn : 2 ≤ n) :
    Function.Injective (sphericalDiracEigenvalue n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rintro (k | k) (l | l) h <;> simp only [sphericalDiracEigenvalue] at h
  · rw [neg_inj, Nat.cast_inj] at h; rw [h]
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    linarith
  · have : (0 : ℝ) ≤ k := k.cast_nonneg
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    linarith
  · have h' : (k : ℝ) = l := by linarith
    rw [Nat.cast_inj] at h'; rw [h']

/-- `M_k ≠ 0` in `L²(σ; Cl_{0,n})` for `n ≥ 2`: a nonzero homogeneous monogenic does not vanish
on the sphere. -/
theorem sphericalMonogenicL2_ne_bot (hn : 2 ≤ n) (k : ℕ) : sphericalMonogenicL2 n k ≠ ⊥ := by
  obtain ⟨P, hP, hP0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (homogeneousMonogenicSubmodule_ne_bot hn k)
  intro hbot
  have hmem : sphereRestrictL2 n P ∈ sphericalMonogenicL2 n k := Submodule.mem_map_of_mem hP
  rw [hbot, Submodule.mem_bot] at hmem
  exact hP0 (eq_zero_of_sphereRestrict_eq_zero (by omega)
    ((mem_homogeneousMonogenicSubmodule P).1 hP).1
    (sphereRestrict_eq_zero_of_sphereRestrictL2_eq_zero hmem))

/-- `ω M_k ≠ 0` in `L²(σ; Cl_{0,n})` for `n ≥ 2`: it is the image of `M_k` under the unitary `Ω`. -/
theorem sphericalMonogenicPositionL2_ne_bot (hn : 2 ≤ n) (k : ℕ) :
    sphericalMonogenicPositionL2 n k ≠ ⊥ := by
  intro hbot
  refine sphericalMonogenicL2_ne_bot hn k (eq_bot_iff.2 fun f hf => ?_)
  have hmem : spherePositionL2 n f ∈ sphericalMonogenicPositionL2 n k := by
    rw [← map_spherePositionL2_sphericalMonogenicL2 k]
    exact Submodule.mem_map_of_mem hf
  rw [hbot, Submodule.mem_bot, LinearIsometryEquiv.map_eq_zero_iff] at hmem
  rw [Submodule.mem_bot]
  exact hmem

/-- Every piece `M_k`, `ω M_k` of the Hilbert sum is nonzero, `n ≥ 2`. -/
theorem sphericalDiracPiece_ne_bot (hn : 2 ≤ n) (i : ℕ ⊕ ℕ) : sphericalDiracPiece n i ≠ ⊥ := by
  rcases i with k | k
  · exact sphericalMonogenicL2_ne_bot hn k
  · exact sphericalMonogenicPositionL2_ne_bot hn k

/-- **The eigenspaces of `Γ`** [DSS92, II.1.3, Theorem 1.3.6, p. 171], `n ≥ 2`: for `f` in the
domain of `Γ` on `L²(σ; Cl_{0,n})`, `Γ f = −k f` iff `f ∈ M_k` (the inner spherical monogenics
`M⁺(k)`). -/
theorem sphereAngularL2_eq_neg_smul_iff (hn : 2 ≤ n) (k : ℕ) (f : (sphereAngularL2 n).domain) :
    sphereAngularL2 n f = -(k : ℝ) • (f : CliffordSphereL2 n) ↔
      (f : CliffordSphereL2 n) ∈ sphericalMonogenicL2 n k :=
  diagonalOperator_eq_smul_iff_mem sphericalDiracPiece_isHilbertSum _ (j := Sum.inl k) rfl
    (fun _ h => sphericalDiracEigenvalue_injective hn h) f

/-- **The eigenspaces of `Γ`** [DSS92, II.1.3, Theorem 1.3.6, p. 171], `n ≥ 2`: for `f` in the
domain, `Γ f = (k + n − 1) f` iff `f ∈ ω M_k` (the outer spherical monogenics `M⁻(k)` on the
sphere, `k + n − 1 = k + m`). -/
theorem sphereAngularL2_eq_smul_iff (hn : 2 ≤ n) (k : ℕ) (f : (sphereAngularL2 n).domain) :
    sphereAngularL2 n f = ((k + n : ℝ) - 1) • (f : CliffordSphereL2 n) ↔
      (f : CliffordSphereL2 n) ∈ sphericalMonogenicPositionL2 n k :=
  diagonalOperator_eq_smul_iff_mem sphericalDiracPiece_isHilbertSum _ (j := Sum.inr k) rfl
    (fun _ h => sphericalDiracEigenvalue_injective hn h) f

/-- **`M⁺(k)` and `M⁻(k)` are the only eigenspaces of `Γ`** [DSS92, II.1.3, Theorem 1.3.6,
p. 171], `n ≥ 2`: an eigenvector `Γ f = λ f`, `f ≠ 0`, has `λ = −k` and `f ∈ M_k`, or
`λ = k + n − 1` and `f ∈ ω M_k`, for some `k`. -/
theorem exists_of_sphereAngularL2_eq_smul (hn : 2 ≤ n) {l : ℝ} (f : (sphereAngularL2 n).domain)
    (hf : (f : CliffordSphereL2 n) ≠ 0) (h : sphereAngularL2 n f = l • (f : CliffordSphereL2 n)) :
    (∃ k : ℕ, l = -(k : ℝ) ∧ (f : CliffordSphereL2 n) ∈ sphericalMonogenicL2 n k) ∨
      ∃ k : ℕ, l = (k + n : ℝ) - 1 ∧
        (f : CliffordSphereL2 n) ∈ sphericalMonogenicPositionL2 n k := by
  have h0 := (diagonalOperator_eq_smul_iff sphericalDiracPiece_isHilbertSum _ f l).1 h
  obtain ⟨i, hi⟩ : ∃ i, sphericalDiracEigenvalue n i = l := by
    by_contra hcon
    push Not at hcon
    exact hf (eq_of_forall_starProjection_eq sphericalDiracPiece_isHilbertSum fun i => by
      rw [map_zero, h0 i (hcon i)])
  have hmem := (diagonalOperator_eq_smul_iff_mem sphericalDiracPiece_isHilbertSum _ hi
    (fun _ h' => sphericalDiracEigenvalue_injective hn (h'.trans hi.symm)) f).1 h
  rcases i with k | k
  · exact Or.inl ⟨k, hi.symm, hmem⟩
  · exact Or.inr ⟨k, hi.symm, hmem⟩

/-- **The point spectrum of `Γ`** [DSS92, II.1.3, p. 171], `n ≥ 2`:
`σ_p(Γ) = {−k, k + n − 1 : k ∈ ℕ}` (the source's `{−k, k + m}`). -/
theorem linearPMapPointSpectrum_sphereAngularL2 (hn : 2 ≤ n) :
    linearPMapPointSpectrum (sphereAngularL2 n) =
      {l | ∃ k : ℕ, l = -(k : ℝ) ∨ l = (k + n : ℝ) - 1} := by
  rw [sphereAngularL2, linearPMapPointSpectrum_diagonalOperator sphericalDiracPiece_isHilbertSum]
  ext l
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i | i, -, rfl⟩
    · exact ⟨i, Or.inl rfl⟩
    · exact ⟨i, Or.inr rfl⟩
  · rintro ⟨k, rfl | rfl⟩
    · exact ⟨Sum.inl k, sphericalDiracPiece_ne_bot hn _, rfl⟩
    · exact ⟨Sum.inr k, sphericalDiracPiece_ne_bot hn _, rfl⟩

/-- **A real polynomial in `Γ`**, `p(Γ) f = ∑ₖ (p(−k) P(k) f + p(k + n − 1) Q(k) f)`: the diagonal
operator along `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` with eigenvalues `p(−k)`, `p(k + n − 1)`. It is
`∑ⱼ aⱼ Γʲ` on `dom(Γᵈ)` (`mem_graph_sphereAngularPolyL2_iff`). -/
def sphereAngularPolyL2 (n : ℕ) (p : ℝ[X]) : CliffordSphereL2 n →ₗ.[ℝ] CliffordSphereL2 n :=
  diagonalOperator (sphericalDiracPiece_isHilbertSum (n := n)).OrthogonalFamily
    fun i => p.eval (sphericalDiracEigenvalue n i)

/-- **`p(Γ) = ∑ⱼ aⱼ Γʲ` with domain `dom(Γᵈ)`** [DSS92, II.1.3, p. 171], `d = deg p`:
`(f, g)` lies in the graph of `p(Γ)` iff there are `c₀ = f, c₁, …, c_d` with `Γ cⱼ = cⱼ₊₁` for
`j < d` and `g = ∑ⱼ aⱼ cⱼ`. -/
theorem mem_graph_sphereAngularPolyL2_iff (p : ℝ[X]) {f g : CliffordSphereL2 n} :
    (f, g) ∈ (sphereAngularPolyL2 n p).graph ↔
      ∃ c : ℕ → CliffordSphereL2 n, c 0 = f ∧
        (∀ j < p.natDegree, (c j, c (j + 1)) ∈ (sphereAngularL2 n).graph) ∧
        g = ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • c j :=
  mem_graph_diagonalOperator_eval_iff sphericalDiracPiece_isHilbertSum _ p

/-- **`∑ⱼ aⱼ Γʲ` is self-adjoint** on `L²(σ; Cl_{0,n})` [DSS92, II.1.3, Theorem 1.3.7, p. 171]. -/
theorem isSelfAdjoint_sphereAngularPolyL2 (p : ℝ[X]) : IsSelfAdjoint (sphereAngularPolyL2 n p) :=
  isSelfAdjoint_diagonalOperator _ sphericalDiracPiece_isHilbertSum

/-- `p(Γ)` acts on `M_k` by `p(−k)` and on `ω M_k` by `p(k + n − 1)`: every piece of the Hilbert
sum `L² = ⨁̂ M_k ⊕ ⨁̂ ω M_k` lies in an eigenspace, so the spectrum is pure point. -/
theorem sphereAngularPolyL2_of_mem (p : ℝ[X]) {i : ℕ ⊕ ℕ} {f : CliffordSphereL2 n}
    (hf : f ∈ sphericalDiracPiece n i) :
    sphereAngularPolyL2 n p ⟨f, mem_diagonalDomain_of_mem sphericalDiracPiece_orthogonalFamily
      _ hf⟩ = p.eval (sphericalDiracEigenvalue n i) • f :=
  diagonalOperator_of_mem _ _ hf

/-- **The point spectrum of `∑ⱼ aⱼ Γʲ`** [DSS92, II.1.3, Theorem 1.3.7, p. 171], `n ≥ 2`:
`σ_p(p(Γ)) = {p(μ) : μ ∈ σ_p(Γ)}`. -/
theorem linearPMapPointSpectrum_sphereAngularPolyL2 (hn : 2 ≤ n) (p : ℝ[X]) :
    linearPMapPointSpectrum (sphereAngularPolyL2 n p) =
      (fun t => p.eval t) '' linearPMapPointSpectrum (sphereAngularL2 n) := by
  rw [sphereAngularPolyL2, sphereAngularL2,
    linearPMapPointSpectrum_diagonalOperator sphericalDiracPiece_isHilbertSum,
    linearPMapPointSpectrum_diagonalOperator sphericalDiracPiece_isHilbertSum]
  ext l
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨i, -, rfl⟩
    exact ⟨_, ⟨i, sphericalDiracPiece_ne_bot hn i, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, -, rfl⟩, rfl⟩
    exact ⟨i, sphericalDiracPiece_ne_bot hn i, rfl⟩

end CliffordAnalysis
