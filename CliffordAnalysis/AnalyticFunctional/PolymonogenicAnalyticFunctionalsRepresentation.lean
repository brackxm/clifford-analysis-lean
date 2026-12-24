/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsMeasure
public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsZero
public import CliffordAnalysis.AnalyticFunctional.PolymonogenicAnalyticFunctionalsSurjective

/-!
# Representations of the functionals on `M_k(Ω; A)`

[DB80, §§3–5], in the CK model, the paper's `k` written `k + 1`: a bounded right `A`-linear
functional on `M_k(Ω; A)` is integration against a smooth function with compact support in `Ω`,
and the point evaluations are a bounded family of indicatrices.

## Main results

* `contDiffOn_of_mem_ckRightRegularAtInfinitySet` — an indicatrix is smooth off `K`.
* `exists_smooth_hasCompactSupport_representation` — **a bounded functional is
  `T f = ∫ w(t) f(t) dt`**, `w` smooth with compact support in `Ω`: the measure of
  [DB80, Proposition 3.1] through its indicatrix `t_T` and the pairing written as an integral
  against `f`, `w = (−1)^{k+1} ((1 − χ) t_T) D^{k+1}`.
* `eqOn_zero_of_forall_ckFantappiePairing_eq_zero` — **`I` is injective** [DB80, Theorem 5.1,
  p. 178]: `f ∈ M_k(Ω; A)` with `T_u f = 0` for every indicatrix `u` vanishes in `Ω`.
* `exists_norm_ckPolyFundamentalSolution_sub_le_of_disjoint` — **the point evaluations are a bounded family**
  [DB80, p. 180]: `|E_k(a − x)| ≤ M` for `a ∈ K`, `x ∈ X`, `X ⊆ ∁K` compact.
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

/-- An element of `M̃^{(k)}(∁K; A)` is smooth off `K`, `n ≥ 1`. -/
theorem contDiffOn_of_mem_ckRightRegularAtInfinitySet (hn : 1 ≤ n) {k : ℕ}
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : u ∈ ckRightRegularAtInfinitySet k Kᶜ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (u y)) Kᶜ := by
  have h := contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hK.isClosed.isOpen_compl hu.1 hu.2.1
  exact contDiffOn_coords_reverse_iff.1 h

/-- **A bounded functional is integration against a smooth function with compact support**
[DB80, §3; the representation 1. quoted in [Som08]]: for `T` additive, right `A`-linear and
bounded by `C sup_K |f|` on `M_k(Ω; A)`, `K ⊆ Ω` compact, there is `w` smooth with compact support
in `Ω` with `T f = ∫ w(t) f(t) dt` for every `f ∈ M_k(Ω; A)`. -/
theorem exists_smooth_hasCompactSupport_representation (hn : 1 ≤ n) (k : ℕ)
    {K Ω : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω)
    {T : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → EuclideanCliffordAlgebra n}
    (hTadd : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ g ∈ ckPolymonogenicSet k Ω,
      T (fun x => f x + g x) = T f + T g)
    (hTmul : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ a, T (fun x => f x * a) = T f * a) {C : ℝ}
    (hC : ∀ f ∈ ckPolymonogenicSet k Ω, ∀ M : ℝ, (∀ x ∈ K, ‖𝔈 n (f x)‖ ≤ M) →
      ‖𝔈 n (T f)‖ ≤ C * M) :
    ∃ w : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiff ℝ ∞ (fun y => 𝔈 n (w y)) ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
        ∀ f ∈ ckPolymonogenicSet k Ω, 𝔈 n (T f) = ∫ t, 𝔈 n (w t * f t) := by
  obtain ⟨μp, μm, -, -, -, -, ht, hrep, -⟩ :=
    exists_ckMeasure_ckFantappiePairing_eq hn k hK hΩ hKΩ hTadd hTmul hC
  set u := ckMeasureIndicatrix k μp μm
  obtain ⟨φ, hφ⟩ := exists_mem_fantappieCutoffs hK hΩ hKΩ
  obtain ⟨-, -, -, V, hV, hKV, hφV⟩ := id hφ
  obtain ⟨χ, hχ, hχc, hχV, W, hW, hKW, hχW⟩ := exists_fantappie_cutoff hK hV hKV
  have hus := contDiffOn_of_mem_ckRightRegularAtInfinitySet hn hK ht
  have hu' := ht
  rw [mem_ckRightRegularAtInfinitySet_iff] at hu'
  have hVΩ : V ⊆ Ω := fun y hy => hφ.2.2.1 (subset_tsupport φ (by simp [hφV y hy]))
  set w := fun t => (-1 : ℝ) ^ (k + 1) •
    (ckPointRightDirac^[k + 1] fun y => (1 - χ y) • u y) t with hwdef
  have hw0 : ∀ t ∉ tsupport χ, w t = 0 := fun t htχ => by
    show (-1 : ℝ) ^ (k + 1) • _ = 0
    rw [ckPointRightDirac_iterate_one_sub_smul_eq_zero hu'.2.1 hKW hχW htχ, smul_zero]
  refine ⟨w, ?_, HasCompactSupport.intro' hχc (isClosed_tsupport χ) hw0,
    (closure_minimal (fun t ht' => by_contra fun h => (Function.mem_support.1 ht') (hw0 t h))
      (isClosed_tsupport χ)).trans (hχV.trans hVΩ), fun f hf => ?_⟩
  · refine contDiff_infty.2 fun m => ?_
    have h1 := contDiff_one_sub_smul (k := m + k) hK (hus.of_le (by exact_mod_cast le_top)) hχ hW
      hKW hχW
    have h2 := contDiffOn_ckPointRightDirac_iterate (m := m) (k + 1) isOpen_univ
      (by rw [show m + (k + 1) = m + k + 1 by omega]; exact h1.contDiffOn)
    simp only [hwdef, map_smul]
    exact (contDiffOn_univ.1 h2).const_smul _
  · rw [hrep φ hφ f hf, ckFantappiePairing_eq_integral_cutoff hK hΩ hu'.1 hu'.2.1 hf hφ hV hφV hχ
      hχV hW hKW hχW, ← integral_smul]
    simp [hwdef]

/-- **The point evaluations are a bounded family of indicatrices** [DB80, p. 180]: for `K` and
`X` compact, disjoint, `|E_k(a − x)| ≤ M` for all `a ∈ K` and `x ∈ X`. -/
theorem exists_norm_ckPolyFundamentalSolution_sub_le_of_disjoint (k : ℕ) {K X : Set (EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hX : IsCompact X) (hKX : Disjoint K X) :
    ∃ M, ∀ a ∈ K, ∀ x ∈ X, ‖𝔈 n (ckPolyFundamentalSolution n k (a - x))‖ ≤ M := by
  have hc : ContinuousOn (fun p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) =>
      ‖𝔈 n (ckPolyFundamentalSolution n k (p.1 - p.2))‖) (K ×ˢ X) :=
    ((contDiffOn_ckPolyFundamentalSolution k).continuousOn.comp (continuous_fst.sub
      continuous_snd).continuousOn fun p (hp : p ∈ K ×ˢ X) => sub_ne_zero.2 fun h =>
        hKX.ne_of_mem hp.1 hp.2 h).norm
  obtain ⟨M, hM⟩ := (hK.prod hX).exists_bound_of_continuousOn hc
  exact ⟨M, fun a ha x hx => (le_abs_self _).trans
    ((Real.norm_eq_abs _).symm ▸ hM (a, x) ⟨ha, hx⟩)⟩

theorem zero_mem_ckPolymonogenicSet (k : ℕ) (Ω : Set (EuclideanPoint (n + 1))) :
    (fun _ => 0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) ∈
      ckPolymonogenicSet k Ω :=
  ⟨by simpa using contDiffOn_const, fun y _ => by rw [ckPointDirac_iterate_zero_fun]; rfl⟩

/-- **`I` is injective** [DB80, Theorem 5.1, p. 178], `n ≥ 1`: if `T_u f = ∫ u Dᵏ(fφ) = 0` for every
indicatrix `u ∈ M̃^{(k)}(∁K; A)`, `K ⊆ Ω` compact, and every `φ ∈ Φ(K)`, then `f = 0` in `Ω`. -/
theorem eqOn_zero_of_forall_ckFantappiePairing_eq_zero (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    (h : ∀ K, IsCompact K → K ⊆ Ω → ∀ u ∈ ckRightRegularAtInfinitySet k Kᶜ,
      ∀ φ ∈ fantappieCutoffs K Ω, ckFantappiePairing k u φ f = 0) :
    EqOn f 0 Ω :=
  eqOn_of_forall_eq_ckFantappiePairing (𝕋 := fun _ => 0) hn k hΩ hf (zero_mem_ckPolymonogenicSet k Ω)
    (fun K hK hKΩ u hu φ hφ => (h K hK hKΩ u hu φ hφ).symm)
    (fun _ _ _ _ _ _ _ => by simp [ckFantappiePairing, ckPointDirac_iterate_zero_fun])

end CliffordAnalysis
