/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Topology.Algebra.Module.LinearPMap
public import CliffordAnalysis.Analysis.Auxiliary

/-!
# Diagonal operators along an internal Hilbert sum

For a real Hilbert space `E = ⨁̂ₖ Vₖ`, an internal Hilbert sum of closed subspaces indexed by any
type, and real numbers `μₖ`, the operator `T x = ∑ₖ μₖ Pₖ x` (`Pₖ` the orthogonal projection onto `Vₖ`) on the domain
`{x | ∑ₖ ‖μₖ Pₖ x‖² < ∞}` is an unbounded operator in mathlib's sense (`LinearPMap`). It is
self-adjoint, hence closed, and it is the closure of each of its restrictions whose domain contains
every `Vₖ`. Free of Clifford analysis; the Laplace–Beltrami operator of the sphere is one
(`Spherical/LaplaceBeltramiL2.lean`).

## Main results

* `diagonalDomain`, `diagonalOperator` — the operator, with `T x = ∑ₖ μₖ Pₖ x`
  (`hasSum_diagonalOperator`), `Pⱼ T x = μⱼ Pⱼ x` (`starProjection_diagonalOperator`),
  `T v = μⱼ v` on `Vⱼ` (`diagonalOperator_of_mem`) and on finite sums of such
  (`diagonalOperator_finset_sum`).
* `isSelfAdjoint_diagonalOperator` — **`T` is self-adjoint**: symmetric by Parseval, and an element
  of the domain of `T†` has `Pⱼ T† y = μⱼ Pⱼ y`, so it lies in the domain of `T`.
* `closure_eq_diagonalOperator` — **every restriction of `T` whose domain contains each `Vₖ` has
  closure `T`**: `T` is closed, and the partial sums `∑_{k ∈ s} Pₖ x` approximate `(x, T x)` in
  the graph.
* `inner_diagonalOperator_self_nonpos` — `⟪T x, x⟫ ≤ 0` when every `μₖ ≤ 0`.
* `mem_graph_diagonalOperator_iff`, `mem_diagonalDomain_of_abs_le`,
  `mem_graph_diagonalOperator_mul_iff` — the graph projection by projection
  (`Pₖ y = μₖ Pₖ x`), domains under a bound `|μₖ| ≤ a |νₖ| + b |λₖ| + c`, and
  `T_ν T_μ = T_{νμ}` on the domain of `T_μ`.
* `mem_graph_diagonalOperator_map` — a unitary commuting with every `Pₖ` commutes with `T`;
  `mem_graph_diagonalOperator_map_equiv` — one permuting the `Vₖ` intertwines `T_ν` and `T_μ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped LinearPMap

namespace CliffordAnalysis

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {V : ι → Submodule ℝ E}
  [∀ k, (V k).HasOrthogonalProjection]

/-- The domain of the diagonal operator: the `x` with `∑ₖ ‖μₖ Pₖ x‖² < ∞`. -/
def diagonalDomain (V : ι → Submodule ℝ E) [∀ k, (V k).HasOrthogonalProjection] (μ : ι → ℝ) :
    Submodule ℝ E where
  carrier := {x | Summable fun k => ‖μ k • (V k).starProjection x‖ ^ 2}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) ((hx.add hy).mul_left 2)
    simp only [map_add, smul_add]
    set a := μ k • (V k).starProjection x
    set b := μ k • (V k).starProjection y
    calc ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  smul_mem' := by
    intro c x hx
    refine (hx.mul_left (‖c‖ ^ 2)).congr fun k => ?_
    simp only [map_smul, norm_smul, mul_pow]
    ring

theorem mem_diagonalDomain {μ : ι → ℝ} {x : E} :
    x ∈ diagonalDomain V μ ↔ Summable fun k => ‖μ k • (V k).starProjection x‖ ^ 2 :=
  Iff.rfl

variable [CompleteSpace E] (hV : OrthogonalFamily ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ)
  (μ : ι → ℝ)

include hV in
/-- On the domain, `∑ₖ μₖ Pₖ x` converges: its terms are orthogonal with summable squares. -/
theorem summable_diagonal {x : E} (hx : x ∈ diagonalDomain V μ) :
    Summable fun k => μ k • (V k).starProjection x := by
  have h := (hV.summable_iff_norm_sq_summable fun k =>
    (⟨μ k • (V k).starProjection x,
      Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _)⟩ : V k)).2 hx
  simpa using h

/-- **The diagonal operator** `T x = ∑ₖ μₖ Pₖ x` on `{x | ∑ₖ ‖μₖ Pₖ x‖² < ∞}`. -/
def diagonalOperator : E →ₗ.[ℝ] E where
  domain := diagonalDomain V μ
  toFun :=
    { toFun := fun x => ∑' k, μ k • (V k).starProjection (x : E)
      map_add' := fun x y => by
        simp only [Submodule.coe_add, map_add, smul_add]
        exact ((summable_diagonal hV μ x.2).hasSum.add (summable_diagonal hV μ y.2).hasSum).tsum_eq
      map_smul' := fun c x => by
        simp only [Submodule.coe_smul, map_smul, smul_comm (μ _) c, RingHom.id_apply]
        exact (summable_diagonal hV μ x.2).tsum_const_smul c }

theorem diagonalOperator_domain : (diagonalOperator hV μ).domain = diagonalDomain V μ :=
  rfl

/-- `T x = ∑ₖ μₖ Pₖ x`. -/
theorem hasSum_diagonalOperator (x : (diagonalOperator hV μ).domain) :
    HasSum (fun k => μ k • (V k).starProjection (x : E)) (diagonalOperator hV μ x) :=
  (summable_diagonal hV μ x.2).hasSum

/-- `Pⱼ T x = μⱼ Pⱼ x`. -/
theorem starProjection_diagonalOperator (x : (diagonalOperator hV μ).domain) (j : ι) :
    (V j).starProjection (diagonalOperator hV μ x) = μ j • (V j).starProjection (x : E) :=
  starProjection_eq_of_hasSum hV
    (fun _ => Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
    (hasSum_diagonalOperator hV μ x) j

omit [CompleteSpace E] in
include hV in
/-- `Pₖ v = 0` for `v ∈ Vⱼ`, `j ≠ k`. -/
theorem starProjection_eq_zero_of_mem {j k : ι} (hjk : j ≠ k) {v : E} (hv : v ∈ V j) :
    (V k).starProjection v = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 (hV.isOrtho hjk hv)

omit [CompleteSpace E] in
include hV in
/-- Each `Vⱼ` lies in the domain. -/
theorem mem_diagonalDomain_of_mem {j : ι} {v : E} (hv : v ∈ V j) : v ∈ diagonalDomain V μ := by
  refine summable_of_ne_finset_zero (s := {j}) fun k hk => ?_
  rw [Finset.mem_singleton] at hk
  rw [starProjection_eq_zero_of_mem hV (Ne.symm hk) hv, smul_zero, norm_zero,
    zero_pow two_ne_zero]

/-- **`Vⱼ` is an eigenspace**: `T v = μⱼ v` for `v ∈ Vⱼ`. -/
theorem diagonalOperator_of_mem {j : ι} {v : E} (hv : v ∈ V j) :
    diagonalOperator hV μ ⟨v, mem_diagonalDomain_of_mem hV μ hv⟩ = μ j • v := by
  refine (hasSum_diagonalOperator hV μ _).unique ?_
  have h : μ j • v = μ j • (V j).starProjection v := by
    rw [Submodule.starProjection_eq_self_iff.2 hv]
  rw [h]
  exact hasSum_single j fun k hk => by
    rw [starProjection_eq_zero_of_mem hV (Ne.symm hk) hv, smul_zero]

/-- **`T` on finite sums of eigenvectors**: `T (∑_{k ∈ s} vₖ) = ∑_{k ∈ s} μₖ vₖ` for `vₖ ∈ Vₖ`. -/
theorem diagonalOperator_finset_sum (s : Finset ι) {v : ι → E} (hv : ∀ k, v k ∈ V k)
    (h : ∑ k ∈ s, v k ∈ (diagonalOperator hV μ).domain) :
    diagonalOperator hV μ ⟨_, h⟩ = ∑ k ∈ s, μ k • v k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact LinearPMap.map_zero _
  | insert j s hj ih =>
    have h₁ : ∑ k ∈ s, v k ∈ (diagonalOperator hV μ).domain :=
      Submodule.sum_mem _ fun k _ => mem_diagonalDomain_of_mem hV μ (hv k)
    have hsplit : (⟨_, h⟩ : (diagonalOperator hV μ).domain) =
        ⟨v j, mem_diagonalDomain_of_mem hV μ (hv j)⟩ + ⟨_, h₁⟩ :=
      Subtype.ext (Finset.sum_insert hj)
    rw [hsplit, LinearPMap.map_add, ih h₁, diagonalOperator_of_mem hV μ (hv j),
      Finset.sum_insert hj]

variable (hH : IsHilbertSum ℝ (fun k => V k) fun k => (V k).subtypeₗᵢ)

include hH in
/-- The domain is dense: it contains the partial sums `∑_{k ∈ s} Pₖ x`. -/
theorem dense_diagonalDomain : Dense (diagonalDomain V μ : Set E) := fun x =>
  mem_closure_of_tendsto (hasSum_starProjection_of_isHilbertSum hH x)
    (Eventually.of_forall fun _ => Submodule.sum_mem _ fun _ _ =>
      mem_diagonalDomain_of_mem hH.OrthogonalFamily μ (Submodule.starProjection_apply_mem _ _))

/-- **`T` is symmetric**: `⟪T x, y⟫ = ∑ₖ μₖ ⟪Pₖ x, Pₖ y⟫ = ⟪x, T y⟫`. -/
theorem isFormalAdjoint_diagonalOperator :
    (diagonalOperator hH.OrthogonalFamily μ).IsFormalAdjoint (diagonalOperator hH.OrthogonalFamily μ) :=
  fun x y => by
    have h1 := hasSum_inner_starProjection_of_isHilbertSum hH (diagonalOperator hH.OrthogonalFamily μ x) y
    have h2 := hasSum_inner_starProjection_of_isHilbertSum hH (x : E)
      (diagonalOperator hH.OrthogonalFamily μ y)
    simp_rw [starProjection_diagonalOperator, real_inner_smul_left] at h1
    simp_rw [starProjection_diagonalOperator, real_inner_smul_right] at h2
    exact h1.unique h2

/-- **`T` is self-adjoint**, `T† = T`. -/
theorem isSelfAdjoint_diagonalOperator : IsSelfAdjoint (diagonalOperator hH.OrthogonalFamily μ) := by
  have hV := hH.OrthogonalFamily
  set T := diagonalOperator hH.OrthogonalFamily μ
  rw [LinearPMap.isSelfAdjoint_def]
  have hd : Dense (T.domain : Set E) := dense_diagonalDomain μ hH
  refine le_antisymm ?_ ((isFormalAdjoint_diagonalOperator μ hH).le_adjoint hd)
  have hadj := LinearPMap.adjoint_isFormalAdjoint hd
  have hproj : ∀ (y : T†.domain) j,
      (V j).starProjection (T† y) = μ j • (V j).starProjection (y : E) := by
    intro y j
    set d := (V j).starProjection (T† y) - μ j • (V j).starProjection (y : E)
    have hdV : d ∈ V j := sub_mem (Submodule.starProjection_apply_mem _ _)
      (Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _))
    have hperp : ∀ v ∈ V j, inner ℝ d v = 0 := fun v hv => by
      have h := hadj y ⟨v, mem_diagonalDomain_of_mem hV μ hv⟩
      simp only [T] at h
      rw [diagonalOperator_of_mem hV μ hv] at h
      have hPv : (V j).starProjection v = v := Submodule.starProjection_eq_self_iff.2 hv
      simp only [d, inner_sub_left, real_inner_smul_left]
      rw [Submodule.inner_starProjection_left_eq_right, hPv, h, real_inner_smul_right,
        Submodule.inner_starProjection_left_eq_right, hPv, sub_self]
    have := hperp d hdV
    rwa [inner_self_eq_zero, sub_eq_zero] at this
  refine ⟨fun y hy => ?_, fun y z hyz => ?_⟩
  · have h := (hasSum_norm_sq_starProjection_of_isHilbertSum hH (T† ⟨y, hy⟩)).summable
    simp_rw [hproj ⟨y, hy⟩] at h
    exact h
  · have h := hasSum_starProjection_of_isHilbertSum hH (T† y)
    simp_rw [hproj y, hyz] at h
    exact h.unique (hasSum_diagonalOperator hV μ z)

/-- `T` is closed. -/
theorem isClosed_diagonalOperator : (diagonalOperator hH.OrthogonalFamily μ).IsClosed :=
  (isSelfAdjoint_diagonalOperator μ hH).isClosed

/-- **`T` is the closure of each of its restrictions whose domain contains every `Vₖ`**: `S ≤ T`
with `Vₖ ⊆ dom S` for all `k` gives `S̄ = T` — a core of `T`. -/
theorem closure_eq_diagonalOperator {S : E →ₗ.[ℝ] E} (hST : S ≤ diagonalOperator hH.OrthogonalFamily μ)
    (hVS : ∀ k, V k ≤ S.domain) : S.closure = diagonalOperator hH.OrthogonalFamily μ := by
  have hV := hH.OrthogonalFamily
  set T := diagonalOperator hH.OrthogonalFamily μ
  have hTc : T.IsClosed := isClosed_diagonalOperator μ hH
  have hSc : S.IsClosable := hTc.isClosable.leIsClosable hST
  have hTT : T.closure = T := LinearPMap.eq_of_eq_graph (by
    rw [← hTc.isClosable.graph_closure_eq_closure_graph]
    exact IsClosed.submodule_topologicalClosure_eq hTc)
  refine le_antisymm ((hTc.isClosable.closure_mono hST).trans hTT.le) ?_
  rw [← LinearPMap.le_graph_iff, ← hSc.graph_closure_eq_closure_graph]
  rintro ⟨x, y⟩ hxy
  rw [LinearPMap.mem_graph_iff] at hxy
  obtain ⟨x', hx, hy⟩ := hxy
  simp only at hx hy
  subst hx hy
  have hsS : ∀ t : Finset ι, ∑ k ∈ t, (V k).starProjection (x' : E) ∈ S.domain := fun t =>
    Submodule.sum_mem _ fun k _ => hVS k (Submodule.starProjection_apply_mem _ _)
  have hval : ∀ t : Finset ι,
      S ⟨_, hsS t⟩ = ∑ k ∈ t, μ k • (V k).starProjection (x' : E) := fun t => by
    rw [hST.2 (y := ⟨_, hST.1 (hsS t)⟩) rfl]
    exact diagonalOperator_finset_sum hV μ _ (fun k => Submodule.starProjection_apply_mem _ _) _
  have hlim : Tendsto (fun t : Finset ι => (∑ k ∈ t, (V k).starProjection (x' : E),
      ∑ k ∈ t, μ k • (V k).starProjection (x' : E))) atTop (𝓝 ((x' : E), T x')) :=
    Filter.Tendsto.prodMk_nhds (hasSum_starProjection_of_isHilbertSum hH (x' : E))
      (hasSum_diagonalOperator hV μ x')
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun t => ?_)
  rw [SetLike.mem_coe, ← hval t]
  exact S.mem_graph ⟨_, hsS t⟩

/-- **`T` is nonpositive** when every `μₖ ≤ 0`: `⟪T x, x⟫ = ∑ₖ μₖ ‖Pₖ x‖² ≤ 0`. -/
theorem inner_diagonalOperator_self_nonpos (hμ : ∀ k, μ k ≤ 0)
    (x : (diagonalOperator hH.OrthogonalFamily μ).domain) :
    inner ℝ (diagonalOperator hH.OrthogonalFamily μ x) (x : E) ≤ 0 := by
  have h := hasSum_inner_starProjection_of_isHilbertSum hH (diagonalOperator hH.OrthogonalFamily μ x) x
  simp_rw [starProjection_diagonalOperator, real_inner_smul_left] at h
  refine h.nonpos fun k => mul_nonpos_of_nonpos_of_nonneg (hμ k) ?_
  exact real_inner_self_nonneg

/-- **The graph of `T`, projection by projection**: `(x, y)` lies in the graph iff `x` is in the
domain and `Pₖ y = μₖ Pₖ x` for every `k`. -/
theorem mem_graph_diagonalOperator_iff {x y : E} :
    (x, y) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph ↔
      x ∈ diagonalDomain V μ ∧ ∀ k, (V k).starProjection y = μ k • (V k).starProjection x := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨x', hx, hy⟩
    simp only at hx hy
    subst hx hy
    exact ⟨x'.2, starProjection_diagonalOperator hH.OrthogonalFamily μ x'⟩
  · rintro ⟨hx, hy⟩
    refine ⟨⟨x, hx⟩, rfl, ?_⟩
    have h := hasSum_starProjection_of_isHilbertSum hH y
    simp_rw [hy] at h
    exact (hasSum_diagonalOperator hH.OrthogonalFamily μ ⟨x, hx⟩).unique h

include hH in
/-- **Domains under a bound on the eigenvalues**: if `|μₖ| ≤ a |νₖ| + b |λₖ| + c` for all `k`, the
domains of `ν` and `λ` together lie in that of `μ`. -/
theorem mem_diagonalDomain_of_abs_le {ν l : ι → ℝ} {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hμ : ∀ k, |μ k| ≤ a * |ν k| + b * |l k| + c) {x : E}
    (hν : x ∈ diagonalDomain V ν) (hl : x ∈ diagonalDomain V l) : x ∈ diagonalDomain V μ := by
  have h0 := (hasSum_norm_sq_starProjection_of_isHilbertSum hH x).summable
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    (((hν.mul_left (3 * a ^ 2)).add (hl.mul_left (3 * b ^ 2))).add (h0.mul_left (3 * c ^ 2)))
  simp only [norm_smul, Real.norm_eq_abs, mul_pow]
  set p := ‖(V k).starProjection x‖ ^ 2
  have hp : 0 ≤ p := by positivity
  have h1 : |μ k| ^ 2 ≤ 3 * a ^ 2 * |ν k| ^ 2 + 3 * b ^ 2 * |l k| ^ 2 + 3 * c ^ 2 := by
    have h := hμ k
    have hμ0 : 0 ≤ |μ k| := abs_nonneg _
    have hA : 0 ≤ a * |ν k| := mul_nonneg ha (abs_nonneg _)
    have hB : 0 ≤ b * |l k| := mul_nonneg hb (abs_nonneg _)
    nlinarith [sq_nonneg (a * |ν k| - b * |l k|), sq_nonneg (a * |ν k| - c),
      sq_nonneg (b * |l k| - c)]
  nlinarith [mul_le_mul_of_nonneg_right h1 hp]

include hH in
/-- **Composition of diagonal operators**: `T_μ x` lies in the domain of `T_ν` iff `x` lies in that
of `T_{νμ}`, and then `T_ν T_μ x = T_{νμ} x` (for `x` in the domain of `T_μ`). -/
theorem mem_graph_diagonalOperator_mul_iff {ν : ι → ℝ} {x : E} (hx : x ∈ diagonalDomain V μ)
    {z : E} :
    (diagonalOperator hH.OrthogonalFamily μ ⟨x, hx⟩, z) ∈ (diagonalOperator hH.OrthogonalFamily ν).graph ↔
      (x, z) ∈ (diagonalOperator hH.OrthogonalFamily (ν * μ)).graph := by
  rw [mem_graph_diagonalOperator_iff ν hH, mem_graph_diagonalOperator_iff (ν * μ) hH]
  simp only [starProjection_diagonalOperator, smul_smul, Pi.mul_apply]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨?_, h2⟩ <;>
    · rw [mem_diagonalDomain] at h1 ⊢
      simpa [starProjection_diagonalOperator, smul_smul] using h1

include hH in
/-- **A unitary commuting with the projections commutes with `T`**: if `Pₖ U = U Pₖ` for every
`k`, then `U` maps the graph of `T` into itself, `T U x = U T x`. -/
theorem mem_graph_diagonalOperator_map (U : E ≃ₗᵢ[ℝ] E)
    (hU : ∀ k x, (V k).starProjection (U x) = U ((V k).starProjection x)) {x y : E}
    (h : (x, y) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph) :
    (U x, U y) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph := by
  rw [mem_graph_diagonalOperator_iff μ hH] at h ⊢
  obtain ⟨hx, hy⟩ := h
  refine ⟨?_, fun k => ?_⟩
  · rw [mem_diagonalDomain] at hx ⊢
    refine hx.congr fun k => ?_
    rw [hU, ← LinearIsometryEquiv.map_smul, LinearIsometryEquiv.norm_map]
  · rw [hU, hU, hy, LinearIsometryEquiv.map_smul]

include hH in
/-- **A unitary permuting the pieces intertwines diagonal operators**: if `U` maps `V k` onto
`V (σ k)`, `P_{σ k} U = U Pₖ`, and `μ (σ k) = νₖ`, then `U` maps the graph of `T_ν` into that of
`T_μ`, `T_μ U x = U T_ν x`. -/
theorem mem_graph_diagonalOperator_map_equiv (U : E ≃ₗᵢ[ℝ] E) (σ : ι ≃ ι) {ν : ι → ℝ}
    (hU : ∀ k x, (V (σ k)).starProjection (U x) = U ((V k).starProjection x))
    (hμ : ∀ k, μ (σ k) = ν k) {x y : E}
    (h : (x, y) ∈ (diagonalOperator hH.OrthogonalFamily ν).graph) :
    (U x, U y) ∈ (diagonalOperator hH.OrthogonalFamily μ).graph := by
  rw [mem_graph_diagonalOperator_iff ν hH] at h
  rw [mem_graph_diagonalOperator_iff μ hH]
  obtain ⟨hx, hy⟩ := h
  refine ⟨?_, fun j => ?_⟩
  · rw [mem_diagonalDomain] at hx ⊢
    rw [← σ.summable_iff]
    refine hx.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [hU, hμ, ← LinearIsometryEquiv.map_smul, LinearIsometryEquiv.norm_map]
  · obtain ⟨k, rfl⟩ := σ.surjective j
    rw [hU, hU, hy, hμ, LinearIsometryEquiv.map_smul]

end CliffordAnalysis
