/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionals

/-!
# The representatives of the zero functional and the dual of `M_k(Ω; A)`

[DB80, §§3–4, pp. 170–176], in the CK model, the paper's `k` written `k + 1`. For `K` compact in
an open `Ω`, the indicatrices `u ∈ M̃^{(k)}(∁K; A)` representing the zero functional on
`M_k(Ω; A)` form the left `A`-module `L(K)` of [DB80, Definition 3.1, p. 170]
(`ckFantappieZeroSet`), and the dual is read through `u ↦ T_u`.

## Main results

* `ckRightRegularAtInfinitySet_mono`, `zero_mem_ckRightRegularAtInfinitySet`,
  `add_mem_ckRightRegularAtInfinitySet`, `mul_left_mem_ckRightRegularAtInfinitySet` —
  `M̃^{(k)}(∁K; A)` is a left `A`-module, growing as `K` grows.
* `mem_ckFantappieZeroSet_iff_forall` — **one cutoff or every cutoff** [DB80, p. 170]: `u ∈ L(K)`
  iff `∫ u Dᵏ(f φ*) = 0` for every `φ* ∈ Φ(K)` and every `f`.
* `zero_mem_ckFantappieZeroSet`, `add_mem_ckFantappieZeroSet`, `mul_left_mem_ckFantappieZeroSet`
  — **`L(K)` is a submodule** [DB80, p. 170].
* `ckFantappiePairing_eq_iff_sub_mem_ckFantappieZeroSet` — **two indicatrices determine the same
  functional iff their difference is in `L(K)`** [DB80, p. 172].
* `ckFantappiePairing_rightLinear_bounded` — **[DB80, Proposition 3.2 and its Remark]** for
  `u ∈ M̃^{(k)}(∁K; A)`: `T_u` is right `A`-linear and bounded by `sup_Q |f|`, `K ⊆ Q ⊆ ω_φ`.
* `norm_ckFantappiePairing_le_of_le` — **the bound of §5** [DB80, p. 177]: for fixed `f` and `φ`,
  `|T_u f| ≤ C sup_{[φ] ∖ ω_φ} |u|`.
* `mem_ckFantappieZeroSet_of_tendstoLocallyUniformlyOn` — **`L(K)` is closed** in `M̃^{(k)}(∁K; A)`
  for the topology of uniform compact convergence [DB80, §4, pp. 172–173].
* `ckFantappieZeroSet_mono`, `mem_ckFantappieZeroSet_of_mem_of_subset` — `L(K) ⊆ L(K')` for
  `K ⊆ K'`, and `L(K') ∩ M̃^{(k)}(∁K; A) = L(K)`: the maps `ι_j` of [DB80, p. 173] are well
  defined and injective.
* `eq_sum_cliffordTrace_of_mul_right`, `exists_abs_cliffordTrace_apply_le`,
  `exists_norm_le_sum_abs_cliffordTrace` — **[DB80, Proposition 4.1], pp. 175–176**, the
  estimates: `θT = τ ∘ T` recovers `T = 2⁻ⁿ ∑_A θT(· e_A) ē_A`, `|θT(f)| ≤ C |T f|₀` and
  `|T f|₀ ≤ C ∑_A |θT(f e_A)|`.
* `ckFantappiePairing_eq_sum_ckBallFlux` — **[DB80, (3.2)], p. 169**, on a ball: `T_u` as the
  boundary integral `∫_{∂K₀} ∑ (−1)^{j+k+1} (u D^{k−j}) dσ Dʲf`, by Green's identity on the ball
  [DB79, Proposition 3.2] for `(1 − χ)u`, against the pairing written as an integral against `f`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "rev" => CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)

section Module

variable {k : ℕ} {K : Set (EuclideanPoint (n + 1))}

/-- `M̃^{(k)}(∁K; A) ⊆ M̃^{(k)}(∁K'; A)` for `K ⊆ K'`. -/
theorem ckRightRegularAtInfinitySet_mono {K' : Set (EuclideanPoint (n + 1))} (hKK' : K ⊆ K')
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) : u ∈ ckRightRegularAtInfinitySet k K'ᶜ := by
  rw [mem_ckRightRegularAtInfinitySet_iff] at hu ⊢
  obtain ⟨h1, h2, h3⟩ := hu
  have hs : K'ᶜ ⊆ Kᶜ := compl_subset_compl.2 hKK'
  refine ⟨h1.mono hs, h2.mono hs, fun T ⟨L, hL, hKL, hT⟩ => h3 T ⟨L, hL, ?_, hT⟩⟩
  rw [compl_compl] at hKL ⊢
  exact hKK'.trans hKL

theorem zero_mem_ckRightRegularAtInfinitySet (hK : IsCompact K) :
    (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) ∈
      ckRightRegularAtInfinitySet k Kᶜ := by
  have h := zero_mem_ckRegularAtInfinitySet (k := k) (Ω := Kᶜ) (by rwa [compl_compl])
  unfold ckRightRegularAtInfinitySet
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, map_zero]
  exact h

theorem add_mem_ckRightRegularAtInfinitySet (hK : IsCompact K)
    {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hv : v ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    (fun y => u y + v y) ∈ ckRightRegularAtInfinitySet k Kᶜ := by
  have h := add_mem_ckRegularAtInfinitySet hK.isClosed.isOpen_compl (by rwa [compl_compl]) hu hv
  unfold ckRightRegularAtInfinitySet
  simp only [Set.mem_ofPred_eq, map_add]
  exact h

theorem mul_left_mem_ckRightRegularAtInfinitySet (hK : IsCompact K)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (c : EuclideanCliffordAlgebra n) :
    (fun y => c * u y) ∈ ckRightRegularAtInfinitySet k Kᶜ := by
  have h := mul_const_mem_ckRegularAtInfinitySet hK.isClosed.isOpen_compl
    (by rwa [compl_compl]) hu (rev c)
  unfold ckRightRegularAtInfinitySet
  simpa [CliffordAlgebra.reverse.map_mul] using h

theorem sub_mem_ckRightRegularAtInfinitySet (hK : IsCompact K)
    {u v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hv : v ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    (fun y => u y - v y) ∈ ckRightRegularAtInfinitySet k Kᶜ := by
  have := add_mem_ckRightRegularAtInfinitySet hK hu
    (mul_left_mem_ckRightRegularAtInfinitySet hK hv (-1))
  simpa [sub_eq_add_neg] using this

end Module

/-! ## The representatives of the zero functional -/

section Zero

variable {k : ℕ} {K Ω : Set (EuclideanPoint (n + 1))}
  {u v f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {φ : EuclideanPoint (n + 1) → ℝ}

/-- **[DB80, Definition 3.1], p. 170**: `L(K)` (the source's `L_j` for `K = K_j`), the
`u ∈ M̃^{(k)}(∁K; A)` with `∫ u Dᵏ(f φ) = 0` for one `φ ∈ Φ(K)` and every `f ∈ M_k(Ω; A)`. -/
def ckFantappieZeroSet (k : ℕ) (K Ω : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {u | u ∈ ckRightRegularAtInfinitySet k Kᶜ ∧ ∃ φ ∈ fantappieCutoffs K Ω,
    ∀ f ∈ ckPolymonogenicSet k Ω, ckFantappiePairing k u φ f = 0}

/-- A cutoff of `Φ(K)` exists. -/
theorem exists_mem_fantappieCutoffs (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ φ, φ ∈ fantappieCutoffs K Ω := by
  obtain ⟨χ, hχ, hχc, hχΩ, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff hK hΩ hKΩ
  exact ⟨χ, hχ, hχc, hχΩ, W, hW, hKW, hχW⟩

private theorem pairing_hyps (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Kᶜ ∧
      EqOn (ckPointRightDirac^[k + 1] u) 0 Kᶜ := by
  rw [mem_ckRightRegularAtInfinitySet_iff] at hu
  exact ⟨hu.1, hu.2.1⟩

/-- **One cutoff or every cutoff** [DB80, p. 170]: `u ∈ L(K)` iff `u ∈ M̃^{(k)}(∁K; A)` and
`∫ u Dᵏ(f φ*) = 0` for every `φ* ∈ Φ(K)` and every `f ∈ M_k(Ω; A)`. -/
theorem mem_ckFantappieZeroSet_iff_forall (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    u ∈ ckFantappieZeroSet k K Ω ↔ u ∈ ckRightRegularAtInfinitySet k Kᶜ ∧
      ∀ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω,
        ckFantappiePairing k u φ f = 0 := by
  constructor
  · rintro ⟨hu, φ, hφ, h0⟩
    refine ⟨hu, fun φ' hφ' f hf => ?_⟩
    rw [ckFantappiePairing_eq_of_mem_fantappieCutoffs hK hΩ (pairing_hyps hu).1
      (pairing_hyps hu).2 hf hφ' hφ, h0 f hf]
  · rintro ⟨hu, h0⟩
    obtain ⟨φ, hφ⟩ := exists_mem_fantappieCutoffs hK hΩ hKΩ
    exact ⟨hu, φ, hφ, h0 φ hφ⟩

/-- `T_{u − v} = T_u − T_v`. -/
theorem ckFantappiePairing_sub_left (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContinuousOn (fun y => 𝔈 n (u y)) Kᶜ) (hv : ContinuousOn (fun y => 𝔈 n (v y)) Kᶜ)
    (hf : f ∈ ckPolymonogenicSet k Ω) (hφ : φ ∈ fantappieCutoffs K Ω) :
    ckFantappiePairing k (fun y => u y - v y) φ f =
      ckFantappiePairing k u φ f - ckFantappiePairing k v φ f := by
  unfold ckFantappiePairing
  rw [← integral_sub (integrable_ckFantappiePairing hK hΩ hu hf hφ)
    (integrable_ckFantappiePairing hK hΩ hv hf hφ)]
  simp only [sub_mul, map_sub]

/-- **Two indicatrices determine the same functional iff their difference is in `L(K)`**
[DB80, p. 172]. -/
theorem ckFantappiePairing_eq_iff_sub_mem_ckFantappieZeroSet (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ)
    (hv : v ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    (∀ φ ∈ fantappieCutoffs K Ω, ∀ f ∈ ckPolymonogenicSet k Ω,
      ckFantappiePairing k u φ f = ckFantappiePairing k v φ f) ↔
      (fun y => u y - v y) ∈ ckFantappieZeroSet k K Ω := by
  rw [mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ]
  have e := fun φ (hφ : φ ∈ fantappieCutoffs K Ω) f (hf : f ∈ ckPolymonogenicSet k Ω) =>
    ckFantappiePairing_sub_left hK hΩ (pairing_hyps hu).1.continuousOn
      (pairing_hyps hv).1.continuousOn hf hφ
  constructor
  · intro h
    exact ⟨sub_mem_ckRightRegularAtInfinitySet hK hu hv, fun φ hφ f hf => by
      rw [e φ hφ f hf, h φ hφ f hf, sub_self]⟩
  · rintro ⟨-, h⟩ φ hφ f hf
    exact sub_eq_zero.1 ((e φ hφ f hf).symm.trans (h φ hφ f hf))

theorem zero_mem_ckFantappieZeroSet (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) ∈ ckFantappieZeroSet k K Ω := by
  rw [mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ]
  exact ⟨zero_mem_ckRightRegularAtInfinitySet hK, fun φ _ f _ => by simp [ckFantappiePairing]⟩

theorem add_mem_ckFantappieZeroSet (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hu : u ∈ ckFantappieZeroSet k K Ω) (hv : v ∈ ckFantappieZeroSet k K Ω) :
    (fun y => u y + v y) ∈ ckFantappieZeroSet k K Ω := by
  rw [mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ] at hu hv ⊢
  refine ⟨add_mem_ckRightRegularAtInfinitySet hK hu.1 hv.1, fun φ hφ f hf => ?_⟩
  rw [ckFantappiePairing_add_left hK hΩ (pairing_hyps hu.1).1.continuousOn
    (pairing_hyps hv.1).1.continuousOn hf hφ, hu.2 φ hφ f hf, hv.2 φ hφ f hf, add_zero]

theorem mul_left_mem_ckFantappieZeroSet (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    (hu : u ∈ ckFantappieZeroSet k K Ω) (c : EuclideanCliffordAlgebra n) :
    (fun y => c * u y) ∈ ckFantappieZeroSet k K Ω := by
  rw [mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ] at hu ⊢
  refine ⟨mul_left_mem_ckRightRegularAtInfinitySet hK hu.1 c, fun φ hφ f hf => ?_⟩
  rw [ckFantappiePairing_mul_left hK hΩ (pairing_hyps hu.1).1.continuousOn hf hφ,
    hu.2 φ hφ f hf, map_zero]

/-- **[DB80, Proposition 3.2 and its Remark], pp. 168–169**: for `u ∈ M̃^{(k)}(∁K; A)`, `T_u` is
right `A`-linear on `M_k(Ω; A)` and bounded by `sup_Q |f|` for a compact `Q`, `K ⊆ Q ⊆ ω_φ`. -/
theorem ckFantappiePairing_rightLinear_bounded (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) (hφ : φ ∈ fantappieCutoffs K Ω)
    {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V) (hKV : K ⊆ V) (hφV : ∀ y ∈ V, φ y = 1) :
    (∀ f ∈ ckPolymonogenicSet k Ω, ∀ g ∈ ckPolymonogenicSet k Ω,
      ckFantappiePairing k u φ (fun y => f y + g y) =
        ckFantappiePairing k u φ f + ckFantappiePairing k u φ g) ∧
    (∀ f ∈ ckPolymonogenicSet k Ω, ∀ c, ckFantappiePairing k u φ (fun y => f y * c) =
      cliffordCoordMulRight c (ckFantappiePairing k u φ f)) ∧
    ∃ Q, IsCompact Q ∧ K ⊆ Q ∧ Q ⊆ V ∧ ∃ C, 0 ≤ C ∧ ∀ f ∈ ckPolymonogenicSet k Ω, ∀ M : ℝ,
      (∀ x ∈ Q, ‖𝔈 n (f x)‖ ≤ M) → ‖ckFantappiePairing k u φ f‖ ≤ C * M :=
  ⟨fun _ hf _ hg => ckFantappiePairing_add_right hK hΩ (pairing_hyps hu).1.continuousOn hf hg hφ,
    fun _ hf c => ckFantappiePairing_mul_right hK hΩ (pairing_hyps hu).1.continuousOn hf hφ c,
    exists_norm_ckFantappiePairing_le hK hΩ (pairing_hyps hu).1 (pairing_hyps hu).2 hφ hV hKV hφV⟩

/-- **The bound of §5** [DB80, p. 177]: for `f ∈ M_k(Ω; A)` and `φ ∈ Φ(K)` with `φ = 1` on the
open `V` there is `C ≥ 0` with `|T_u f| ≤ C sup_{[φ] ∖ V} |u|` for every `u`. -/
theorem norm_ckFantappiePairing_le_of_le (hΩ : IsOpen Ω) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hφV : ∀ y ∈ V, φ y = 1) :
    ∃ C, 0 ≤ C ∧ ∀ (u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) (M : ℝ),
      (∀ x ∈ tsupport φ \ V, ‖𝔈 n (u x)‖ ≤ M) → ‖ckFantappiePairing k u φ f‖ ≤ C * M := by
  obtain ⟨hF, -⟩ := contDiff_smul_of_mem_fantappieCutoffs hΩ hf.1 hφ
  set g := ckPointDirac^[k + 1] fun z => φ z • f z with hgdef
  have hg := continuous_coords_ckPointDirac_iterate (k + 1) hF
  have hgi : Integrable fun t => ‖𝔈 n (g t)‖ :=
    hg.norm.integrable_of_hasCompactSupport (HasCompactSupport.intro' hφ.2.1
      (isClosed_tsupport φ) fun t ht => by
        rw [ckPointDirac_iterate_eq_zero_of_notMem_tsupport (k + 1)

          (fun h' => ht (tsupport_smul_subset_left φ f h'))]
        simp)
  refine ⟨‖cliffordMulCoord n‖ * ∫ t, ‖𝔈 n (g t)‖, by positivity, fun u M hM => ?_⟩
  unfold ckFantappiePairing
  calc ‖∫ t, 𝔈 n (u t * g t)‖ ≤ ∫ t, ‖cliffordMulCoord n‖ * ‖𝔈 n (g t)‖ * M :=
        norm_integral_le_of_norm_le ((hgi.const_mul _).mul_const _) (.of_forall fun t => ?_)
    _ = _ := by rw [integral_mul_const, integral_const_mul]
  by_cases ht : t ∈ tsupport φ \ V
  · rw [← cliffordMulCoord_apply]
    calc _ ≤ ‖cliffordMulCoord n‖ * ‖𝔈 n (u t)‖ * ‖𝔈 n (g t)‖ :=
          (cliffordMulCoord n).le_opNorm₂ _ _
      _ ≤ ‖cliffordMulCoord n‖ * M * ‖𝔈 n (g t)‖ := by gcongr; exact hM t ht
      _ = _ := by ring
  · have hg0 : g t = 0 := by
      rcases not_and_or.1 ht with h | h
      · exact ckPointDirac_iterate_eq_zero_of_notMem_tsupport (k + 1)
          (fun h' => h (tsupport_smul_subset_left φ f h'))
      · rw [not_not] at h
        rw [hgdef, ckPointDirac_iterate_smul_eq_of_eqOn_one hV hφV h,
          hf.2 (mem_of_tsupport_subset_of_eq_one hφ.2.2.1 (hφV t h))]
        rfl
    simp [hg0]

/-- **`L(K)` is closed** in `M̃^{(k)}(∁K; A)` for the topology of uniform compact convergence
[DB80, §4, pp. 172–173]: a limit, uniformly on the compact subsets of `∁K`, of elements of `L(K)`,
lying in `M̃^{(k)}(∁K; A)`, is in `L(K)`. -/
theorem mem_ckFantappieZeroSet_of_tendstoLocallyUniformlyOn (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hKΩ : K ⊆ Ω) {U : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hU : ∀ s, U s ∈ ckFantappieZeroSet k K Ω) (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ)
    (hlim : TendstoLocallyUniformlyOn (fun s y => 𝔈 n (U s y)) (fun y => 𝔈 n (u y)) atTop Kᶜ) :
    u ∈ ckFantappieZeroSet k K Ω := by
  rw [mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ]
  refine ⟨hu, fun φ hφ f hf => ?_⟩
  obtain ⟨-, -, -, V, hV, hKV, hφV⟩ := id hφ
  obtain ⟨C, hC0, hC⟩ := norm_ckFantappiePairing_le_of_le hΩ hf hφ hV hφV
  have hZ : IsCompact (tsupport φ \ V) := hφ.2.1.isCompact.diff hV
  have hZK : tsupport φ \ V ⊆ Kᶜ := fun x hx hxK => hx.2 (hKV hxK)
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact hK.isClosed.isOpen_compl).1 hlim
    _ hZK hZ
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨s, hs⟩ := (Metric.tendstoUniformlyOn_iff.1 hunif (ε / (C + 1))
    (by positivity)).exists
  have hUs := (mem_ckFantappieZeroSet_iff_forall hK hΩ hKΩ).1 (hU s)
  have e := ckFantappiePairing_sub_left hK hΩ (pairing_hyps hu).1.continuousOn
    (pairing_hyps hUs.1).1.continuousOn hf hφ
  rw [hUs.2 φ hφ f hf, sub_zero] at e
  rw [← e, zero_add]
  refine (hC _ (ε / (C + 1)) fun x hx => ?_).trans ?_
  · rw [map_sub, ← dist_eq_norm]
    exact (hs x hx).le
  · rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith

/-- `L(K) ⊆ L(K')` for `K ⊆ K' ⊆ Ω` compact [DB80, p. 173]. -/
theorem ckFantappieZeroSet_mono {K' : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    (hK' : IsCompact K') (hΩ : IsOpen Ω) (hKK' : K ⊆ K') (hK'Ω : K' ⊆ Ω)
    (hu : u ∈ ckFantappieZeroSet k K Ω) : u ∈ ckFantappieZeroSet k K' Ω := by
  rw [mem_ckFantappieZeroSet_iff_forall hK hΩ (hKK'.trans hK'Ω)] at hu
  obtain ⟨φ, hφ⟩ := exists_mem_fantappieCutoffs hK' hΩ hK'Ω
  obtain ⟨h1, h2, h3, V, hV, hK'V, hφV⟩ := hφ
  exact ⟨ckRightRegularAtInfinitySet_mono hKK' hu.1, φ, ⟨h1, h2, h3, V, hV, hK'V, hφV⟩,
    hu.2 φ ⟨h1, h2, h3, V, hV, hKK'.trans hK'V, hφV⟩⟩

/-- **The maps `ι_j` are injective** [DB80, p. 173]: for `K ⊆ K'` compact in `Ω`, an element of
`M̃^{(k)}(∁K; A)` in `L(K')` is in `L(K)`. -/
theorem mem_ckFantappieZeroSet_of_mem_of_subset {K' : Set (EuclideanPoint (n + 1))}
    (hKK' : K ⊆ K') (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ)
    (hu' : u ∈ ckFantappieZeroSet k K' Ω) : u ∈ ckFantappieZeroSet k K Ω := by
  obtain ⟨-, φ, ⟨h1, h2, h3, V, hV, hK'V, hφV⟩, h0⟩ := hu'
  exact ⟨hu, φ, ⟨h1, h2, h3, V, hV, hKK'.trans hK'V, hφV⟩, h0⟩

end Zero

/-! ## Real and Clifford functionals: Proposition 4.1 -/

section Real

/-- `a = 2⁻ⁿ ∑_A τ(a e_A) ē_A`, the reconstruction of [BDS82, 2.8] with `e_A` on the right. -/
theorem eq_sum_cliffordTrace_mul_smul (a : EuclideanCliffordAlgebra n) :
    a = ∑ s, (((2 : ℝ) ^ n)⁻¹ * cliffordTrace n (a * euclideanCliffordMonomial n s)) •
      cliffordConj (euclideanCliffordMonomial n s) := by
  conv_lhs => rw [eq_sum_cliffordTrace_smul a]
  simp only [cliffordTrace_mul_comm a]

/-- **[DB80, Proposition 4.1], p. 175**, the inverse of `θ`: a right `A`-linear functional `T` on
`M_k(Ω; A)` is recovered from its real part `θ(T) = τ ∘ T`, `τ = 2ⁿ[·]₀`, as
`T(f) = 2⁻ⁿ ∑_A θ(T)(f e_A) ē_A` (the source's `T* = 2⁻ⁿ ∑_A e_A 𝓕(f ē_A)`). -/
theorem eq_sum_cliffordTrace_of_mul_right {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))}
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hT : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ c, T (fun y => f y * c) = T f * c)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω) :
    T f = ∑ s, (((2 : ℝ) ^ n)⁻¹ *
      cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n s)) •
        cliffordConj (euclideanCliffordMonomial n s) := by
  conv_lhs => rw [eq_sum_cliffordTrace_mul_smul (T f)]
  simp only [hT f hf]

/-- The trace is bounded in coordinates. -/
theorem exists_abs_cliffordTrace_le : ∃ C, 0 ≤ C ∧ ∀ a : EuclideanCliffordAlgebra n,
    |cliffordTrace n a| ≤ C * ‖𝔈 n a‖ := by
  set L := ((cliffordTrace n).comp (𝔈 n).symm.toLinearMap).toContinuousLinearMap
  refine ⟨‖L‖, norm_nonneg _, fun a => ?_⟩
  have h := L.le_opNorm (𝔈 n a)
  simpa [L, ← Real.norm_eq_abs] using h

/-- **[DB80, Proposition 4.1 (i)], p. 175**, the estimate: `|θ(T)(f)| ≤ C |T f|₀`, so
`p_B(θ T) ≤ C p_B(T)` for every bounded `B ⊆ M_k(Ω; A)`. -/
theorem exists_abs_cliffordTrace_apply_le : ∃ C, 0 ≤ C ∧
    ∀ (T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n) f,
      |cliffordTrace n (T f)| ≤ C * ‖𝔈 n (T f)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_cliffordTrace_le (n := n)
  exact ⟨C, hC0, fun T f => hC (T f)⟩

/-- **[DB80, Proposition 4.1 (ii)], pp. 175–176**, the estimate: for `T` right `A`-linear,
`|T f|₀ ≤ C ∑_A |θ(T)(f e_A)|`, so `p_B(T) ≤ C' p_{B*}(θ T)` with `B* = ⋃_A B e_A`. -/
theorem exists_norm_le_sum_abs_cliffordTrace {k : ℕ} {Ω : Set (EuclideanPoint (n + 1))} :
    ∃ C, 0 ≤ C ∧ ∀ (T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) →
      EuclideanCliffordAlgebra n),
      (∀ f ∈ ckPolymonogenicSet k Ω, ∀ c, T (fun y => f y * c) = T f * c) →
      ∀ f ∈ ckPolymonogenicSet k Ω, ‖𝔈 n (T f)‖ ≤
        C * ∑ s, |cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n s)| := by
  refine ⟨((2 : ℝ) ^ n)⁻¹ * ∑ s, ‖𝔈 n (cliffordConj (euclideanCliffordMonomial n s))‖,
    by positivity, fun T hT f hf => ?_⟩
  rw [eq_sum_cliffordTrace_of_mul_right hT hf, map_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_pow, abs_two]
  calc ((2 : ℝ) ^ n)⁻¹ * |cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n s)| *
        ‖𝔈 n (cliffordConj (euclideanCliffordMonomial n s))‖
      = ((2 : ℝ) ^ n)⁻¹ * (‖𝔈 n (cliffordConj (euclideanCliffordMonomial n s))‖ *
        |cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n s)|) := by ring
    _ ≤ _ := by
      gcongr
      exact Finset.single_le_sum (f := fun j => ‖𝔈 n (cliffordConj (euclideanCliffordMonomial n s))‖ *
        |cliffordTrace n (T fun y => f y * euclideanCliffordMonomial n j)|)
        (fun _ _ => by positivity) (Finset.mem_univ s)

end Real


/-! ## The pairing as a boundary integral: (3.2) -/

section Boundary

variable {k : ℕ} {K Ω : Set (EuclideanPoint (n + 1))}
  {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {φ : EuclideanPoint (n + 1) → ℝ}

private theorem ckPointRightDirac_iterate_congr' {j : ℕ}
    {g h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hgh : g =ᶠ[𝓝 x] h) : (ckPointRightDirac^[j] g) x = (ckPointRightDirac^[j] h) x := by
  suffices (ckPointRightDirac^[j] g) =ᶠ[𝓝 x] (ckPointRightDirac^[j] h) from this.self_of_nhds
  induction j with
  | zero => exact hgh
  | succ j ih =>
    simp only [Function.iterate_succ_apply']
    filter_upwards [ih.eventually_nhds] with y hy
    exact ckPointRightDirac_eq_of_eventuallyEq hy

private theorem sphere_point_notMem_euclideanBall (c : EuclideanPoint (n + 1)) {R : ℝ}
    (hR : 0 < R) (v : unitSphere (n + 1)) :
    c + R • euclideanSpaceEquiv (n + 1) v ∉ euclideanBall c R := by
  have e : c + R • euclideanSpaceEquiv (n + 1) v =
      euclideanSpaceEquiv (n + 1) ((euclideanSpaceEquiv (n + 1)).symm c + R • (v : _)) := by
    simp
  rw [e, mem_euclideanBall_iff, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos hR, norm_eq_of_mem_sphere v, mul_one]
  exact lt_irrefl R

/-- **[DB80, (3.2)], p. 169**, on a ball: for `K` inside the open ball `|t − c| < R` whose closure
lies in the open set `V` where `φ = 1`,
`T_u f = ∫_{|t − c| = R} ∑_{j ≤ k} (−1)^{j+k+1} (u D^{k−j}) dσ Dʲf`. -/
theorem ckFantappiePairing_eq_sum_ckBallFlux (hK : IsCompact K) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (u y)) Kᶜ)
    (huD : EqOn (ckPointRightDirac^[k + 1] u) 0 Kᶜ) (hf : f ∈ ckPolymonogenicSet k Ω)
    (hφ : φ ∈ fantappieCutoffs K Ω) {V : Set (EuclideanPoint (n + 1))} (hV : IsOpen V)
    (hφV : ∀ y ∈ V, φ y = 1) {c : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hKB : K ⊆ euclideanBall c R) (hBV : euclideanClosedBall c R ⊆ V) :
    ckFantappiePairing k u φ f = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (j + k + 1) •
      ckBallFlux c R (ckPointRightDirac^[k - j] u) (ckPointDirac^[j] f) := by
  have hBo : IsOpen (euclideanBall c R) := by
    have h := (isOpen_ball (x := (euclideanSpaceEquiv (n + 1)).symm c) (ε := R)).preimage
      (euclideanSpaceEquiv (n + 1)).symm.continuous
    convert h using 1
    ext y
    rw [mem_preimage, ← mem_euclideanBall_iff, ContinuousLinearEquiv.apply_symm_apply]
  have hBclosed : euclideanBall c R ⊆ euclideanClosedBall c R := fun y hy =>
    show euclideanNorm (y - c) ≤ R from le_of_lt (show euclideanNorm (y - c) < R from hy)
  obtain ⟨χ, hχ, -, hχB, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff hK hBo hKB
  have hVΩ : V ⊆ Ω := fun y hy => hφ.2.2.1 (subset_tsupport φ (by simp [hφV y hy]))
  rw [ckFantappiePairing_eq_integral_cutoff hK hΩ hu huD hf hφ hV hφV hχ
    ((hχB.trans hBclosed).trans hBV) hW hKW hχW]
  have hũ := contDiff_one_sub_smul hK hu hχ hW hKW hχW
  have hG := sum_ckBallFlux_eq_integral k hR hV hBV hũ.contDiffOn (hf.1.mono hVΩ)
  have h0 : ∫ y in euclideanBall c R, 𝔈 n ((1 - χ y) • u y *
      (ckPointDirac^[k + 1] f) y) = 0 := by
    refine (setIntegral_congr_fun (measurableSet_euclideanBall c R) fun y hy => ?_).trans
      (integral_zero _ _)
    simp [hf.2 (hVΩ (hBV (hBclosed hy)))]
  have h1 : ∫ y in euclideanBall c R, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) y *
      f y) = ∫ y, 𝔈 n ((ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) y * f y) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    rw [ckPointRightDirac_iterate_one_sub_smul_eq_zero huD hKW hχW fun h => hy (hχB h), zero_mul,
      map_zero]
  rw [h0, smul_zero, add_zero, h1] at hG
  have hflux : ∀ j ∈ Finset.range (k + 1),
      ckBallFlux c R (ckPointRightDirac^[k - j] fun y => (1 - χ y) • u y) (ckPointDirac^[j] f) =
        ckBallFlux c R (ckPointRightDirac^[k - j] u) (ckPointDirac^[j] f) := fun j _ => by
    unfold ckBallFlux
    refine integral_congr_ae (.of_forall fun v => ?_)
    have hy := sphere_point_notMem_euclideanBall c hR v
    have hyχ : c + R • euclideanSpaceEquiv (n + 1) v ∉ tsupport χ := fun h => hy (hχB h)
    dsimp only
    rw [ckPointRightDirac_iterate_congr' (h := u) (by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hyχ] with z hz
      simp [show χ z = 0 by simpa using hz])]
  rw [Finset.sum_congr rfl fun j hj => by rw [hflux j hj]] at hG
  rw [← hG, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← pow_add]
  congr 2
  ring

end Boundary


end CliffordAnalysis
