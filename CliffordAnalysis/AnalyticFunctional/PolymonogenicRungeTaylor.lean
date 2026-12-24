/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.PolymonogenicRungePoles

/-!
# The Taylor development and the polynomials `𝒫`

[DB80b, Remarks 1–2 and the remarks after Theorems 3.1–3.2, pp. 204–207], in the CK model, the
paper's `k` written `k + 1`.

## Main results

* `eventually_hasSum_ckFueterVSeries` — **[DB80b, Remark 1]**: near each `a ∈ Ω`, `f ∈ M_k(Ω; A)` is
  `∑_p ∑_{s ≤ min(p, k−1)} ∑_{(l)} ((x₀ − a₀)ˢ/s!) V_{l₁…l_{p−s}}(x − a)
  ∂^{p−s}Dˢf/∂x_{l₁}⋯∂x_{l_{p−s}}(a)`, the inner sum over the combinations `l₁ ≤ ⋯ ≤ l_{p−s}`
  and `V` with the factor `1/(p−s)!` of [DB78, §2.3] (`ckFueterV`); without it, as printed, the
  display is false (`not_forall_hasSum_ckFueterVSeries_printed`).
* `hasSum_ckFueterVSeries_of_univ` — **the development of `f ∈ M_k(ℝ^{m+1}; A)` in `0` holds in the
  whole of `ℝ^{m+1}`** [DB80b, Remark 1].
* `ckAxisMonomial_smul_ckFueterV_mem` — the polynomials `((x₀ − a₀)ˢ/s!) V_l(x − a)`, `s < k`, are in
  `M_k(ℝ^{m+1}; A)` [DB80b, Remark 1].
* `ckFueterPolySpan` — `𝒫 = sp_A 𝒬`, and `exists_norm_sub_lt_ckFueterPolySpan` — **[DB80b,
  Remark 2]**: for `K` compact with connected complement, `𝒫` is uniformly dense in `M_k(K; A)`.
* `exists_norm_sub_lt_ckFueterPolySpan_add_of_isOpen` and
  `exists_norm_sub_lt_ckFueterPolySpan_add_of_volume_eq_zero` — **the remarks after Theorems 3.1
  and 3.2**: `𝒫 ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)`, and uniformly dense in `C₀(K; A)` for `K` of
  Lebesgue measure zero.
* `ckAxisMonomial_smul_ckRungeX_eq` — **each function of `𝓡(0)` has a `(k)`-pole in `0`**
  [DB80b, p. 206]: `(x₀ˢ/s!) X_{l}(x) = (−1)ˢ ω_{m+1} ∂^{p−s}D^{k−1−s}E_k(−x)/∂x_{l₁}⋯∂x_{l_{p−s}}`.

## The argument

Each group of the development is a Taylor term: Fueter's formula with `V` for a homogeneous
`(k)`-monogenic polynomial ([DB78, Proposition 2.3, Corollary 1], `eq_sum_ckFueterV_ckPointDirac_iterate`)
applied to `Dᵖf(a)(h, …, h)` (`ckFueterVSeries_term_eq_taylor`). Locally `f` is analytic
([DB78, Theorem 2.2 (i)]); in all of `ℝ^{m+1}` the vector form `Φ f` is polyharmonic
(`ckVectorForm_polyharmonic`) and the Taylor series of a polyharmonic function converges on every
ball (`hasSum_iteratedFDeriv_of_smoothLaplacian_iterate`). For `𝒫` the convergence must be uniform
on compact sets: `f = ∑_{s ≤ k} (x₀ˢ/s!) f_s` with `f_s` entire monogenic (`exists_ckAlmansi`), whose
coordinates are harmonic, so their Taylor series converge normally on balls
(`exists_hasSum_homogeneousHarmonic_ball`, `exists_summable_norm_ckTaylor_le`); the partial sums of
`∑_s (x₀ˢ/s!) T_N[f_s]` are in `𝒫`. With Lemma 3.2 and Theorems 3.1–3.2 this gives the remarks.
The printed display is refuted on `f = z₁²`, `k = 1`: comparing the two developments along a ray,
`p! c_p = c_p` would make the quadratic term vanish.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## The development of [DB80b, Remark 1] -/

section Taylor

/-- **Each group of the development with `V` is a Taylor term**: for `f` left `(k)`-monogenic on
`U` open, analytic in coordinates, and `a ∈ U`,
`∑_{j < min(k, p+1)} ∑_{c ↗} (yʲ₀/j!) V_c(y) ∂_c Dʲf(a) = Dᵖf(a)(y, …, y)/p!`, the inner sum over the
nondecreasing `c`. -/
theorem ckFueterVSeries_term_eq_taylor {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k] f) 0 U) {a : EuclideanPoint (n + 1)} (ha : a ∈ U) (p : ℕ)
    (y : EuclideanPoint (n + 1)) :
    ∑ j ∈ Finset.range (min k (p + 1)),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - j) → Fin n => Monotone c),
        ckAxisMonomial j y • (ckFueterV c y * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[j] f) a) =
      (p.factorial : ℝ)⁻¹ • ckPointTaylorTerm f a p y := by
  symm
  have hT := eq_sum_ckFueterV_ckPointDirac_iterate (k := min k (p + 1)) (by omega)
    (contDiff_coords_ckPointTaylorTerm f a p) (ckHomogeneous_ckPointTaylorTerm f a p)
    (ckPointDirac_iterate_ckPointTaylorTerm_eq_zero hU hA hD ha p) y
  rw [hT, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjp : j ≤ p := by have := Finset.mem_range.1 hj; omega
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ckPointDirac_iterate_ckPointTaylorTerm hA ha j hjp,
    ckPartialWord_const_smul _ _ (contDiff_coords_ckPointTaylorTerm _ a _)]
  simp only
  rw [ckPartialWord_ckPointTaylorTerm (analyticOnNhd_coords_ckPointDirac_iterate hA j) ha]
  simp only [mul_smul_comm, smul_smul]
  congr 1
  have hfac := Nat.factorial_mul_descFactorial hjp
  have hn : (p.factorial : ℝ) ≠ 0 := by positivity
  have : ((p - j).factorial : ℝ) * (p.descFactorial j : ℝ) = p.factorial := by exact_mod_cast hfac
  rw [← this] at hn ⊢
  have h2 : (p.descFactorial j : ℝ) ≠ 0 := right_ne_zero_of_mul hn
  field_simp

/-- The groups of the development, read in coordinates. -/
private theorem hasSum_ckFueterVSeries_of_hasSum {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) U)
    (hD : EqOn (ckPointDirac^[k + 1] f) 0 U) {a : EuclideanPoint (n + 1)} (ha : a ∈ U)
    {x : EuclideanPoint (n + 1)}
    (hS : HasSum (fun p => (p.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) a (fun _ => x - a)) (𝔈 n (f x))) :
    HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
        ckAxisMonomial s (x - a) •
          (ckFueterV c (x - a) * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) a)))
      (𝔈 n (f x)) := by
  refine hS.congr_fun fun p => ?_
  rw [show min p k + 1 = min (k + 1) (p + 1) by omega,
    ckFueterVSeries_term_eq_taylor hU hA hD ha p (x - a), map_smul, ckPointTaylorTerm,
    LinearEquiv.apply_symm_apply]

/-- **[DB80b, Remark 1], p. 205**: for `f ∈ M_k(Ω; A)` and `a ∈ Ω`, near `a`,
`f(x) = ∑_p ∑_{s ≤ min(p, k−1)} ∑_{l₁ ≤ ⋯ ≤ l_{p−s}} ((x₀ − a₀)ˢ/s!) V_{l₁…l_{p−s}}(x − a)
∂^{p−s}Dˢf/∂x_{l₁}⋯∂x_{l_{p−s}}(a)`, `V` with its factor `1/(p−s)!` ([DB78, §2.3]), the series
converging in coordinates (the paper's `k` is `k + 1`). -/
theorem exists_isOpen_hasSum_ckFueterVSeries (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {k : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : f ∈ ckPolymonogenicSet k Ω) {a : EuclideanPoint (n + 1)} (ha : a ∈ Ω) :
    ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
      HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
          ckAxisMonomial s (x - a) •
            (ckFueterV c (x - a) * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) a)))
        (𝔈 n (f x)) := by
  have hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) Ω :=
    analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn hΩ
      (contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn hΩ hf.1 hf.2) hf.2
  obtain ⟨P, r, hP⟩ := hA a ha
  have hball : ∀ᶠ x in 𝓝 a, x - a ∈ Metric.eball (0 : EuclideanPoint (n + 1)) r := by
    have hc : Tendsto (fun x : EuclideanPoint (n + 1) => x - a) (𝓝 a) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto a
        (f := fun x : EuclideanPoint (n + 1) => x - a)
    exact hc (Metric.eball_mem_nhds _ hP.r_pos)
  obtain ⟨V, hVsub, hVo, haV⟩ := _root_.mem_nhds_iff.1 (hball.and (hΩ.mem_nhds ha))
  refine ⟨V, hVo, haV, fun x hx => (hVsub hx).2, fun x hx => ?_⟩
  have hS := hP.hasSum_iteratedFDeriv (hVsub hx).1
  rw [add_sub_cancel] at hS
  exact hasSum_ckFueterVSeries_of_hasSum hΩ hA hf.2 ha hS

/-- **The Taylor series of `f ∈ M_k(ℝ^{m+1}; A)` at `0` converges in all of `ℝ^{m+1}`**, `n ≥ 1`, in
coordinates: `Φ f` is polyharmonic, and the Taylor series of a polyharmonic function converges on
every ball. -/
theorem hasSum_iteratedFDeriv_of_mem_ckPolymonogenicSet_univ (hn : 1 ≤ n) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k univ)
    (x : EuclideanPoint (n + 1)) :
    HasSum (fun p => (p.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) 0 (fun _ => x)) (𝔈 n (f x)) := by
  have hsm := contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn isOpen_univ hf.1 hf.2
  obtain ⟨hFs, hFΔ⟩ := ckVectorForm_polyharmonic isOpen_univ hsm hf.2
  have hR : 0 < euclideanNorm x + 1 := by linarith [euclideanNorm_nonneg x]
  have hS := hasSum_iteratedFDeriv_of_smoothLaplacian_iterate (n := n + 1) (by omega) hR
    (hFs.mono (subset_univ _)) (fun y _ => hFΔ y (mem_univ y)) (lt_add_one _)
  have hcomp : (fun y => 𝔈 n (f y)) =
      (ckToVectorCoordInv n) ∘ cliffordCoordinates (ckVectorForm f) := funext fun y => by
    simp [cliffordCoordinates_apply, ckVectorForm, ckToVectorCoordInv_apply]
  have h := hS.mapL (ckToVectorCoordInv n)
  rw [show ckToVectorCoordInv n (cliffordCoordinates (ckVectorForm f) x) = 𝔈 n (f x) from
    congrFun hcomp.symm x] at h
  refine h.congr_fun fun p => ?_
  rw [hcomp, (ckToVectorCoordInv n).iteratedFDeriv_comp_left
    ((hFs.contDiffAt (isOpen_univ.mem_nhds (mem_univ 0))).of_le (by exact_mod_cast le_top))
    le_rfl]
  simp [map_smul]

/-- **[DB80b, Remark 1], p. 205**: the Taylor development in `0` of `f ∈ M_k(ℝ^{m+1}; A)` holds in
the whole of `ℝ^{m+1}`, `n ≥ 1`. -/
theorem hasSum_ckFueterVSeries_of_univ (hn : 1 ≤ n) {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k univ)
    (x : EuclideanPoint (n + 1)) :
    HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
        ckAxisMonomial s x • (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) 0)))
      (𝔈 n (f x)) := by
  have hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) univ :=
    analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn isOpen_univ
      (contDiffOn_of_ckPointDirac_iterate_eqOn_zero hn isOpen_univ hf.1 hf.2) hf.2
  have hS := hasSum_iteratedFDeriv_of_mem_ckPolymonogenicSet_univ hn hf x
  have hS' : HasSum (fun p => (p.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) 0 (fun _ => x - 0)) (𝔈 n (f x)) := by
    simp only [sub_zero]; exact hS
  have h := hasSum_ckFueterVSeries_of_hasSum isOpen_univ hA hf.2 (mem_univ 0) hS'
  simp only [sub_zero] at h
  exact h

/-- `∑_{distinguishable} z = q! V`. -/
private theorem sum_ckDistPerms_eq_factorial_smul_ckFueterV {q : ℕ} (c : Fin q → Fin n)
    (x : EuclideanPoint (n + 1)) :
    ∑ c' ∈ ckDistPerms c, ckFueterProduct c' x = (q.factorial : ℝ) • ckFueterV c x := by
  rw [ckFueterV, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- **[DB80b, Remark 1], p. 205, the display as printed is false**: with `V_{l₁…l_{p−s}}` the sum over
the distinguishable permutations of `z_{l₁} ⋯ z_{l_{p−s}}` without the factor `1/(p−s)!`, the
development fails already for `k = 1` and `f = V_{11} = z₁²/2` at `a = 0`: the printed terms are the
Taylor terms `Dᵖf(0)(x, …, x)` without `1/p!`, and along a ray the two power series in `t` can only
agree if the quadratic term vanishes. -/
theorem not_forall_hasSum_ckFueterVSeries_printed (hn : 1 ≤ n) :
    ¬ ∀ (Ω : Set (EuclideanPoint (n + 1))), IsOpen Ω → ∀ (k : ℕ)
      (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n), f ∈ ckPolymonogenicSet k Ω →
      ∀ a ∈ Ω, ∃ Ωa : Set (EuclideanPoint (n + 1)), IsOpen Ωa ∧ a ∈ Ωa ∧ Ωa ⊆ Ω ∧ ∀ x ∈ Ωa,
        HasSum (fun p => 𝔈 n (∑ s ∈ Finset.range (min p k + 1),
          ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
            ckAxisMonomial s (x - a) • ((∑ c' ∈ ckDistPerms c, ckFueterProduct c' (x - a)) *
              ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) a))) (𝔈 n (f x)) := by
  intro H
  set i₀ : Fin n := ⟨0, hn⟩
  set c₀ : Fin 2 → Fin n := fun _ => i₀
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := ckFueterV c₀
  have hsm : ContDiff ℝ ∞ (fun y => 𝔈 n (f y)) := contDiff_coords_ckFueterV c₀
  have hf : f ∈ ckPolymonogenicSet 0 univ :=
    ⟨hsm.contDiffOn.of_le (by exact_mod_cast le_top), fun y _ => ckPointDirac_ckFueterV c₀ y⟩
  obtain ⟨Ωa, hΩo, h0, -, hsum⟩ := H univ isOpen_univ 0 f hf 0 (mem_univ 0)
  have hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (f y)) univ :=
    analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero hn isOpen_univ hsm.contDiffOn hf.2
  -- the printed terms are the Taylor terms without `1/p!`
  have hprint : ∀ (x : EuclideanPoint (n + 1)) (p : ℕ),
      𝔈 n (∑ s ∈ Finset.range (min p 0 + 1),
        ∑ c ∈ Finset.univ.filter (fun c : Fin (p - s) → Fin n => Monotone c),
          ckAxisMonomial s (x - 0) • ((∑ c' ∈ ckDistPerms c, ckFueterProduct c' (x - 0)) *
            ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[s] f) 0)) =
        iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) 0 (fun _ => x) := by
    intro x p
    have h := ckFueterVSeries_term_eq_taylor isOpen_univ hA hf.2 (mem_univ 0) p x
    rw [show min (0 + 1) (p + 1) = 1 by omega, Finset.sum_range_one] at h
    rw [show min p 0 + 1 = 1 by omega, Finset.sum_range_one, sub_zero]
    have hc : ∀ c : Fin (p - 0) → Fin n, ckAxisMonomial 0 x •
        ((∑ c' ∈ ckDistPerms c, ckFueterProduct c' x) *
          ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[0] f) 0) =
        ((p - 0).factorial : ℝ) • (ckAxisMonomial 0 x •
          (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[0] f) 0)) := fun c => by
      rw [sum_ckDistPerms_eq_factorial_smul_ckFueterV, smul_mul_assoc, smul_comm]
    rw [Finset.sum_congr rfl fun c _ => hc c, ← Finset.smul_sum, h, smul_smul, Nat.sub_zero,
      mul_inv_cancel₀ (by positivity), one_smul, ckPointTaylorTerm, LinearEquiv.apply_symm_apply]
  -- along the ray through `e = e_{i₀+1}`
  set e : EuclideanPoint (n + 1) := standardBasisVector i₀.succ
  set w : EuclideanCliffordCoordinates n := 𝔈 n ((2 : ℝ)⁻¹ • (1 : EuclideanCliffordAlgebra n))
  have hDP : ckDistPerms c₀ = {c₀} := by
    ext c'
    simp only [ckDistPerms, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨σ, hσ⟩ => hσ ▸ rfl, fun h => ⟨1, h ▸ rfl⟩⟩
  have hFt : ∀ t : ℝ, 𝔈 n (f (t • e)) = t ^ 2 • w := fun t => by
    have hz : ckFueterZ i₀ (t • e) = t • (1 : EuclideanCliffordAlgebra n) := by
      simp [ckFueterZ, e, standardBasisVector, Fin.succ_ne_zero]
    simp only [w, f, ckFueterV, hDP, Finset.sum_singleton, ckFueterProduct, c₀, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one, hz, smul_mul_smul,
      smul_smul, map_smul]
    congr 1
    norm_num
    ring
  have hw : w ≠ 0 := (map_ne_zero_iff _ (𝔈 n).injective).2
    (smul_ne_zero (by norm_num) one_ne_zero)
  obtain ⟨A, hA'⟩ := Function.ne_iff.1 hw
  set τ : ℕ → ℝ := fun p => iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) 0 (fun _ => e) A
  have hray : ∀ᶠ t in 𝓝 (0 : ℝ), t • e ∈ Ωa := by
    have hc : Tendsto (fun t : ℝ => t • e) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_id.smul continuous_const).tendsto (0 : ℝ) (f := fun t : ℝ => t • e)
    exact hc (hΩo.mem_nhds h0)
  have hcorr : ∀ t : ℝ, HasSum (fun p => (p.factorial : ℝ)⁻¹ * τ p * t ^ p) (t ^ 2 * w A) :=
    fun t => by
      have h := Pi.hasSum.1 (hasSum_iteratedFDeriv_of_mem_ckPolymonogenicSet_univ hn hf (t • e)) A
      rw [hFt t] at h
      refine h.congr_fun fun p => ?_
      simp only [τ, iteratedFDeriv_apply_smul, Pi.smul_apply, smul_eq_mul]
      ring
  have h1 : τ = fun p => (p.factorial : ℝ)⁻¹ * τ p := by
    refine eq_of_eventually_hasSum_pow_mul ?_
    filter_upwards [hray] with t ht
    refine ⟨t ^ 2 * w A, ?_, hcorr t⟩
    have h := Pi.hasSum.1 (hsum (t • e) ht) A
    rw [hFt t] at h
    refine h.congr_fun fun p => ?_
    rw [hprint, iteratedFDeriv_apply_smul]
    simp only [τ, Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : (fun p => (p.factorial : ℝ)⁻¹ * τ p) = fun p => if p = 2 then w A else 0 := by
    refine eq_of_eventually_hasSum_pow_mul (.of_forall fun t => ⟨t ^ 2 * w A, hcorr t, ?_⟩)
    convert hasSum_ite_eq 2 (w A * t ^ 2) using 1
    · funext p
      split_ifs with hp <;> simp [hp]
    · ring
  have h12 := congrFun h1 2
  have h22 := congrFun h2 2
  simp only [Nat.factorial_two, ite_true] at h12 h22
  apply hA'
  rw [Pi.zero_apply, ← h22]
  norm_num at h12 ⊢
  linarith

/-- **The polynomials `((x₀ − a₀)ˢ/s!) V_{l₁…l_q}(x − a)` are in `M_k(ℝ^{m+1}; A)`** for `s < k`
[DB80b, Remark 1, p. 205] (the paper's `k` being `k + 1`). -/
theorem ckAxisMonomial_smul_ckFueterV_mem (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ}
    (c : Fin q → Fin n) (a : EuclideanPoint (n + 1)) :
    (fun x => ckAxisMonomial s (x - a) • ckFueterV c (x - a)) ∈ ckPolymonogenicSet k univ := by
  have h := ckAxisMonomial_smul_mem_ckPolymonogenicSet_univ hn hs
    ((contDiff_coords_ckFueterV c).contDiffOn.of_le (by exact_mod_cast le_top))
    (fun y _ => ckPointDirac_ckFueterV c y)
  refine ⟨(h.1.comp (contDiffOn_id.sub contDiffOn_const) fun _ _ => mem_univ _), fun x _ => ?_⟩
  rw [ckPointDirac_iterate_comp_sub (k + 1) (fun z => ckAxisMonomial s z • ckFueterV c z)]
  exact h.2 (mem_univ _)

end Taylor

/-! ## Normal convergence for monogenic functions -/

section Normal

/-- `∑ tᵖ dim H_p` converges for `0 ≤ t < 1`: `dim H_p = σ Z_p(η, η)` and the Poisson kernel. -/
theorem summable_pow_mul_finrank {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable fun p => t ^ p * (Module.finrank ℝ (sphericalHarmonicLp N p) : ℝ) := by
  obtain ⟨η, -⟩ := exists_eq_norm_smul_unitSphere (by omega) (0 : EuclideanSpace ℝ (Fin N))
  have hσ : 0 < (sphereMeasure N).real univ := sphereMeasure_real_univ_pos (by omega)
  have h := ((hasSum_pow_mul_zonalKernel hN η η (r := t) (by rwa [abs_of_nonneg ht0])).summable.mul_right
    ((sphereMeasure N).real univ))
  refine h.congr fun p => ?_
  rw [zonalKernel_self]
  field_simp

/-- **Cauchy's estimate for the Taylor series of a monogenic function**, CK, `n ≥ 1`: for `g` smooth
and monogenic on an open `U` containing `|w| ≤ R` and bounded by `M` on `|w| = R`, the Taylor series
at `0` converges to `g` on `|w| < R`, its `p`-th term bounded by `(|w|/R)ᵖ dim H_p M`. The coordinates
are harmonic, and their expansions in homogeneous harmonics
(`exists_hasSum_homogeneousHarmonic_ball`) are their Taylor series. -/
theorem hasSum_and_norm_le_ckTaylor (hn : 1 ≤ n)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ (fun y => 𝔈 n (g y)) U) (hD : EqOn (ckPointDirac g) 0 U)
    {R : ℝ} (hR : 0 < R) (hB : ∀ w, euclideanNorm w ≤ R → w ∈ U) {M : ℝ}
    (hM : ∀ w, euclideanNorm w = R → ‖𝔈 n (g w)‖ ≤ M) {w : EuclideanPoint (n + 1)}
    (hw : euclideanNorm w < R) :
    HasSum (fun p => (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) 0 (fun _ => w))
        (𝔈 n (g w)) ∧
      ∀ p, ‖(p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) 0 (fun _ => w)‖ ≤
        (euclideanNorm w / R) ^ p * (Module.finrank ℝ (sphericalHarmonicLp (n + 1) p) * M) := by
  set e := euclideanSpaceEquiv (n + 1)
  have hH := harmonicOnNhd_ckCoords_of_ckPointDirac hn hU (hg.of_le (by simp)) hD
  have hball : ∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) R, e z ∈ U := fun z hz =>
    hB _ (by rw [euclideanNorm_euclideanSpaceEquiv]; simpa using hz)
  have h0U : (0 : EuclideanPoint (n + 1)) ∈ U := hB 0 (by
    rw [show (0 : EuclideanPoint (n + 1)) = e 0 from (map_zero e).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR.le)
  have hgc : ContDiffAt ℝ ∞ (fun y => 𝔈 n (g y)) 0 := hg.contDiffAt (hU.mem_nhds h0U)
  have hwz : euclideanNorm w = ‖e.symm w‖ := (norm_euclideanSpaceEquiv_symm w).symm
  have hz : e.symm w ∈ ball (0 : EuclideanSpace ℝ (Fin (n + 1))) R := by
    rw [mem_ball_zero_iff, ← hwz]; exact hw
  have hM0 : 0 ≤ M := by
    set w₀ : EuclideanPoint (n + 1) := e (R • EuclideanSpace.single 0 1)
    refine (norm_nonneg _).trans (hM w₀ ?_)
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, PiLp.norm_single, norm_one,
      mul_one, Real.norm_of_nonneg hR.le]
  have hcoord : ∀ s : Finset (Fin n),
      HasSum (fun p => ((p.factorial : ℝ)⁻¹ •
        iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) 0 (fun _ => w)) s) (𝔈 n (g w) s) ∧
      ∀ p, |((p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) 0 (fun _ => w)) s| ≤
        (euclideanNorm w / R) ^ p * (Module.finrank ℝ (sphericalHarmonicLp (n + 1) p) * M) := by
    intro s
    set u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun z => 𝔈 n (g (e z)) s
    have hu : InnerProductSpace.HarmonicOnNhd u (ball 0 R) := fun z hz =>
      (hH z (hball z (ball_subset_closedBall hz))).comp_CLM (ContinuousLinearMap.proj s)
    have hc : ContinuousOn u (closedBall 0 R) :=
      (continuous_apply s).comp_continuousOn (hg.continuousOn.comp e.continuous.continuousOn hball)
    obtain ⟨P, hP, hsum, -, hcauchy⟩ := exists_hasSum_homogeneousHarmonic_ball (n := n + 1)
      (c := 0) (by omega) hR hc hu
    have htr : ∀ p, (p.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ p u 0 (fun _ => e.symm w - 0) =
        ((p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (g y)) 0 (fun _ => w)) s := by
      intro p
      have hr := e.iteratedFDerivWithin_comp_right (fun y => (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Finset (Fin n) => ℝ) s) (𝔈 n (g y))) uniqueDiffOn_univ (x := 0)
          (mem_univ _) p
      simp only [preimage_univ, iteratedFDerivWithin_univ, map_zero] at hr
      have hue : u = (fun y => (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Finset (Fin n) => ℝ) s) (𝔈 n (g y))) ∘ e := rfl
      rw [sub_zero, hue, hr]
      rw [show (fun y => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s)
          (𝔈 n (g y))) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s) ∘
            (fun y => 𝔈 n (g y)) from rfl,
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s).iteratedFDeriv_comp_left
          (hgc.of_le (by exact_mod_cast le_top)) le_rfl]
      simp [e]
    have hev := fun p => eval_eq_iteratedFDeriv_of_hasSum (n := n + 1) (by omega) isOpen_ball hu
      (mem_ball_self hR) hP hsum hz p
    refine ⟨?_, fun p => ?_⟩
    · have h := hsum _ hz
      simp only [u, ContinuousLinearEquiv.apply_symm_apply] at h
      exact h.congr_fun fun p => by rw [hev p, htr p]
    · have hb : ∀ z ∈ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R, |u z| ≤ M := fun z hz =>
        ((norm_le_pi_norm (𝔈 n (g (e z))) s).trans (hM _ (by
          rw [euclideanNorm_euclideanSpaceEquiv]; simpa using hz)))
      have h := hcauchy M hb p (e.symm w)
      rw [hev p, htr p, sub_zero, ← hwz] at h
      exact h
  refine ⟨Pi.hasSum.2 fun s => (hcoord s).1, fun p => ?_⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
  rw [Real.norm_eq_abs]
  exact (hcoord s).2 p

/-- **The Taylor series of an entire monogenic function converges normally on balls**, CK, `n ≥ 1`:
the terms `Dᵖf(0)(x, …, x)/p!` are bounded on `|x| ≤ ρ` by a summable sequence. -/
theorem exists_summable_norm_ckTaylor_le (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) univ) (hD : EqOn (ckPointDirac f) 0 univ) (ρ : ℝ) :
    ∃ C : ℕ → ℝ, Summable C ∧ ∀ p (x : EuclideanPoint (n + 1)), euclideanNorm x ≤ ρ →
      ‖(p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) 0 (fun _ => x)‖ ≤ C p := by
  set ρ' := max ρ 0
  set R := ρ' + 1
  have hR : 0 < R := by positivity
  set e := euclideanSpaceEquiv (n + 1)
  obtain ⟨M, hM⟩ := ((isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) R).image
    e.continuous).exists_bound_of_continuousOn (hf.continuousOn.mono (subset_univ _))
  have hM' : ∀ w, euclideanNorm w = R → ‖𝔈 n (f w)‖ ≤ M := fun w hw =>
    hM w ⟨e.symm w, by simpa [← norm_euclideanSpaceEquiv_symm] using hw, by simp⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' (e (R • EuclideanSpace.single 0 1)) (by
    rw [euclideanNorm_euclideanSpaceEquiv, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg hR.le]))
  refine ⟨fun p => (ρ' / R) ^ p * (Module.finrank ℝ (sphericalHarmonicLp (n + 1) p) * M),
    ?_, fun p x hx => ?_⟩
  · simpa only [mul_assoc] using (summable_pow_mul_finrank (N := n + 1) (by omega) (by positivity)
      ((div_lt_one hR).2 (lt_add_one _))).mul_right M
  · have hxρ : euclideanNorm x ≤ ρ' := hx.trans (le_max_left _ _)
    refine ((hasSum_and_norm_le_ckTaylor hn isOpen_univ hf hD hR (fun _ _ => mem_univ _) hM'
      (hxρ.trans_lt (lt_add_one _))).2 p).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg (euclideanNorm_nonneg x) hR.le)
      (div_le_div_of_nonneg_right hxρ hR.le) p) (by positivity)

/-- **The partial sums of the Taylor series of an entire monogenic function converge uniformly on
compact sets**, `n ≥ 1`. -/
theorem exists_norm_sub_sum_ckTaylor_lt (hn : 1 ≤ n)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) univ) (hD : EqOn (ckPointDirac f) 0 univ)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∃ N, ∀ x ∈ L, ‖𝔈 n (f x) - ∑ p ∈ Finset.range N, (p.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ p (fun y => 𝔈 n (f y)) 0 (fun _ => x)‖ < ε := by
  obtain ⟨ρ, hρ⟩ := hL.exists_bound_of_continuousOn
    (continuous_euclideanNorm (n := n + 1)).continuousOn
  obtain ⟨C, hC, hCb⟩ := exists_summable_norm_ckTaylor_le hn hf hD ρ
  have hf1 : f ∈ ckPolymonogenicSet 0 univ :=
    ⟨hf.of_le (by exact_mod_cast le_top), fun y hy => hD hy⟩
  obtain ⟨N, hN⟩ := ((_root_.tendsto_sum_nat_add C).eventually (gt_mem_nhds hε)).exists
  refine ⟨N, fun x hx => ?_⟩
  have hS := (hasSum_nat_add_iff' N).2
    (hasSum_iteratedFDeriv_of_mem_ckPolymonogenicSet_univ hn hf1 x)
  have hxρ : euclideanNorm x ≤ ρ := by
    have := hρ x hx
    rwa [Real.norm_of_nonneg (euclideanNorm_nonneg x)] at this
  exact ((hS.norm_le_of_bounded ((hC.comp_injective (add_left_injective N)).hasSum)
    fun p => hCb (p + N) x hxρ)).trans_lt hN

end Normal

/-! ## The polynomials `𝒫` -/

section Polys

/-- **`𝒬`** [DB80b, Remark 2, p. 205]: the polynomials `(x₀ˢ/s!) V_{l₁…l_q}(x)`, `s ≤ k` (the paper's
`0 ≤ s ≤ min(p, k − 1)`, `q = p − s`, its `k` being our `k + 1`). -/
def ckFueterPolys (k : ℕ) : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {h | ∃ s ≤ k, ∃ (q : ℕ) (c : Fin q → Fin n), h = fun x => ckAxisMonomial s x • ckFueterV c x}

/-- **`𝒫 = sp_A 𝒬`** [DB80b, Remark 2, p. 205]: the finite right `A`-linear combinations of
elements of `𝒬`. -/
def ckFueterPolySpan (k : ℕ) : Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {g | ∃ (N : ℕ) (h : Fin N → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (c : Fin N → EuclideanCliffordAlgebra n), (∀ i, h i ∈ ckFueterPolys k) ∧
      g = fun x => ∑ i, h i x * c i}

private theorem zero_mem_ckFueterPolySpan (k : ℕ) :
    (fun _ => 0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) ∈ ckFueterPolySpan k :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

private theorem add_mem_ckFueterPolySpan {k : ℕ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckFueterPolySpan k)
    (hg : g ∈ ckFueterPolySpan k) : (fun x => f x + g x) ∈ ckFueterPolySpan k := by
  obtain ⟨N₁, h₁, c₁, hh₁, rfl⟩ := hf
  obtain ⟨N₂, h₂, c₂, hh₂, rfl⟩ := hg
  refine ⟨N₁ + N₂, Fin.append h₁ h₂, Fin.append c₁ c₂, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using hh₁ i
    · simpa using hh₂ i
  · funext x
    rw [Fin.sum_univ_add]
    simp

private theorem mul_const_mem_ckFueterPolySpan {k : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckFueterPolySpan k)
    (a : EuclideanCliffordAlgebra n) : (fun x => f x * a) ∈ ckFueterPolySpan k := by
  obtain ⟨N, h, c, hh, rfl⟩ := hf
  exact ⟨N, h, fun i => c i * a, hh, funext fun x => by simp [Finset.sum_mul, mul_assoc]⟩

private theorem mem_ckFueterPolySpan_of_mem {k : ℕ} {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : h ∈ ckFueterPolys k) : h ∈ ckFueterPolySpan k :=
  ⟨1, fun _ => h, fun _ => 1, fun _ => hh, by simp⟩

private theorem sum_mem_ckFueterPolySpan {k : ℕ} {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ t, F i ∈ ckFueterPolySpan k) : (fun x => ∑ i ∈ t, F i x) ∈ ckFueterPolySpan k := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero_mem_ckFueterPolySpan k
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact add_mem_ckFueterPolySpan (hF i (Finset.mem_insert_self i t))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

/-- **The `p`-th Taylor term at `0` of a monogenic `F`, written with `V`**: for `F` smooth and
monogenic on an open `U ∋ 0`, `Dᵖ F(0)(x, …, x)/p! = ∑_{c ↗} V_c(x) ∂_c F(0)`, `n ≥ 1`. -/
theorem coords_sum_ckFueterV_mul (hn : 1 ≤ n) {F : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (h0 : (0 : EuclideanPoint (n + 1)) ∈ U)
    (hF : ContDiffOn ℝ ∞ (fun y => 𝔈 n (F y)) U) (hD : EqOn (ckPointDirac F) 0 U) (p : ℕ)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (∑ c ∈ Finset.univ.filter (fun c : Fin p → Fin n => Monotone c),
      ckFueterV c x * ckPartialWord (Fin.succ ∘ c) F 0) =
      (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (F y)) 0 (fun _ => x) := by
  have hA : AnalyticOnNhd ℝ (fun y => 𝔈 n (F y)) U :=
    analyticOnNhd_of_ckPointDirac_iterate_eqOn_zero (k := 1) hn hU hF hD
  have h := ckFueterVSeries_term_eq_taylor (k := 1) hU hA hD h0 p x
  rw [show min 1 (p + 1) = 1 by omega, Finset.sum_range_one] at h
  simp only [ckAxisMonomial, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
    Function.iterate_zero, id] at h
  rw [show ∑ c ∈ Finset.univ.filter (fun c : Fin p → Fin n => Monotone c),
      ckFueterV c x * ckPartialWord (Fin.succ ∘ c) F 0 =
    ∑ c ∈ Finset.univ.filter (fun c : Fin (p - 0) → Fin n => Monotone c),
      ckFueterV c x * ckPartialWord (Fin.succ ∘ c) F 0 from rfl, h, map_smul, ckPointTaylorTerm,
    LinearEquiv.apply_symm_apply]

/-- **Entire `(k)`-monogenic functions are uniform limits of elements of `𝒫` on compact sets**,
`n ≥ 1`: `f = ∑_{s ≤ k} (x₀ˢ/s!) f_s` with `f_s` entire monogenic (`exists_ckAlmansi`), and the
partial sums of the Taylor series of the `f_s`, uniformly convergent on compact sets, are
right `A`-linear combinations of the `V`. -/
theorem exists_norm_sub_lt_ckFueterPolySpan_of_univ (hn : 1 ≤ n) {k : ℕ}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hg : g ∈ ckPolymonogenicSet k univ)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ ckFueterPolySpan k, ∀ x ∈ L, ‖𝔈 n (g x) - 𝔈 n (P x)‖ < ε := by
  obtain ⟨F, hF, hgF⟩ := exists_ckAlmansi hn isOpen_univ k hg
  choose M hM using fun s : ℕ => hL.exists_bound_of_continuousOn
    (contDiff_ckAxisMonomial (n := n) s).continuous.continuousOn
  set B := ∑ s ∈ Finset.range (k + 1), (|M s| + 1)
  have hB : 0 < B := Finset.sum_pos (fun s _ => by positivity) Finset.nonempty_range_add_one
  choose N hN using fun s => exists_norm_sub_sum_ckTaylor_lt hn (hF s).1 (hF s).2 hL
    (div_pos hε hB)
  set T : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n := fun s x =>
    ∑ p ∈ Finset.range (N s), ∑ c ∈ Finset.univ.filter (fun c : Fin p → Fin n => Monotone c),
      ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (F s) 0
  have hT : ∀ s x, 𝔈 n (T s x) = ∑ p ∈ Finset.range (N s), (p.factorial : ℝ)⁻¹ •
      iteratedFDeriv ℝ p (fun y => 𝔈 n (F s y)) 0 (fun _ => x) := fun s x => by
    simp only [T, map_sum, coords_sum_ckFueterV_mul hn isOpen_univ (mem_univ 0) (hF s).1 (hF s).2]
  refine ⟨fun x => ∑ s ∈ Finset.range (k + 1), ckAxisMonomial s x • T s x, ?_, fun x hx => ?_⟩
  · refine sum_mem_ckFueterPolySpan _ fun s hs => ?_
    simp only [T, Finset.smul_sum]
    refine sum_mem_ckFueterPolySpan _ fun p _ => sum_mem_ckFueterPolySpan _ fun c _ => ?_
    simp only [← smul_mul_assoc]
    exact mul_const_mem_ckFueterPolySpan (mem_ckFueterPolySpan_of_mem
      ⟨s, Nat.lt_succ_iff.1 (Finset.mem_range.1 hs), _, c, rfl⟩) _
  · rw [hgF (mem_univ x), map_sum, map_sum, ← Finset.sum_sub_distrib]
    simp only [map_smul, ← smul_sub, hT]
    refine (norm_sum_le _ _).trans_lt ?_
    calc ∑ s ∈ Finset.range (k + 1), ‖ckAxisMonomial s x • (𝔈 n (F s x) -
          ∑ p ∈ Finset.range (N s), (p.factorial : ℝ)⁻¹ •
            iteratedFDeriv ℝ p (fun y => 𝔈 n (F s y)) 0 (fun _ => x))‖
        < ∑ s ∈ Finset.range (k + 1), (|M s| + 1) * (ε / B) := by
          refine Finset.sum_lt_sum_of_nonempty Finset.nonempty_range_add_one fun s _ => ?_
          rw [norm_smul]
          have h1 : ‖ckAxisMonomial s x‖ ≤ |M s| + 1 := (hM s x hx).trans (by
            linarith [le_abs_self (M s)])
          calc _ ≤ (|M s| + 1) * ‖𝔈 n (F s x) - ∑ p ∈ Finset.range (N s),
                (p.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ p (fun y => 𝔈 n (F s y)) 0
                  (fun _ => x)‖ := by gcongr
            _ < (|M s| + 1) * (ε / B) := by gcongr; exact hN s x hx
      _ = ε := by rw [← Finset.sum_mul, mul_div_cancel₀ _ hB.ne']

/-- **[DB80b, Remark 2], p. 205**: for `K ⊆ ℝ^{m+1}` compact with connected complement, `𝒫` is
uniformly dense in `M_k(K; A)`: Lemma 3.2 restated through the Taylor development. -/
theorem exists_norm_sub_lt_ckFueterPolySpan (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKc : IsPreconnected Kᶜ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicNhdSet k K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P ∈ ckFueterPolySpan k, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (P x)‖ < ε := by
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_lt_of_isPreconnected_compl hn k hK hKc hf (half_pos hε)
  obtain ⟨P, hP, hgP⟩ := exists_norm_sub_lt_ckFueterPolySpan_of_univ hn hg hK (half_pos hε)
  refine ⟨P, hP, fun x hx => ?_⟩
  calc ‖𝔈 n (f x) - 𝔈 n (P x)‖ ≤ ‖𝔈 n (f x) - 𝔈 n (g x)‖ + ‖𝔈 n (g x) - 𝔈 n (P x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hfg x hx) (hgP x hx)
    _ = ε := add_halves ε

/-- **`𝒫 ⊕ 𝓡*(P)`**: the sums of an element of `𝒫` and one of `𝓡*(P)`. -/
def ckFueterPolyApproximants (k : ℕ) (P : Set (EuclideanPoint (n + 1))) :
    Set (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :=
  {g | ∃ e ∈ ckFueterPolySpan k, ∃ r ∈ ckRungePoleSpan k P, g = fun x => e x + r x}

/-- From `M_k(ℝ^{m+1}; A) ⊕ 𝓡*(P)` to `𝒫 ⊕ 𝓡*(P)` on a compact set. -/
private theorem exists_ckFueterPolyApproximants_of_ckRungeApproximants (hn : 1 ≤ n) {k : ℕ}
    {P : Set (EuclideanPoint (n + 1))} {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : g ∈ ckRungeApproximants k P) {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ ckFueterPolyApproximants k P, ∀ x ∈ L, ‖𝔈 n (g x) - 𝔈 n (h x)‖ < ε := by
  obtain ⟨e, he, r, hr, rfl⟩ := hg
  obtain ⟨Q, hQ, heQ⟩ := exists_norm_sub_lt_ckFueterPolySpan_of_univ hn he hL hε
  refine ⟨fun x => Q x + r x, ⟨Q, hQ, r, hr, rfl⟩, fun x hx => ?_⟩
  simpa only [map_add, add_sub_add_right_eq_sub] using heQ x hx

/-- **[DB80b, Remark after Theorem 3.1], p. 207**: for `Ω` open and `α ⊆ ∁Ω` with a point in each
component of `∁Ω`, `𝒫 ⊕ 𝓡*(α)` is dense in `M_k(Ω; A)` for the topology of uniform compact
convergence. -/
theorem exists_norm_sub_lt_ckFueterPolyApproximants_of_isOpen (hn : 1 ≤ n) (k : ℕ)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {α : Set (EuclideanPoint (n + 1))}
    (hαΩ : α ⊆ Ωᶜ) (hα : ∀ p ∉ Ω, ∃ a ∈ α, a ∈ connectedComponentIn Ωᶜ p)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckPolymonogenicSet k Ω)
    {L : Set (EuclideanPoint (n + 1))} (hL : IsCompact L) (hLΩ : L ⊆ Ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckFueterPolyApproximants k α, ∀ x ∈ L, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_lt_ckRunge_of_isOpen hn k hΩ hαΩ hα hf hL hLΩ (half_pos hε)
  obtain ⟨h, hh, hgh⟩ := exists_ckFueterPolyApproximants_of_ckRungeApproximants hn hg hL
    (half_pos hε)
  refine ⟨h, hh, fun x hx => ?_⟩
  calc ‖𝔈 n (f x) - 𝔈 n (h x)‖ ≤ ‖𝔈 n (f x) - 𝔈 n (g x)‖ + ‖𝔈 n (g x) - 𝔈 n (h x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hfg x hx) (hgh x hx)
    _ = ε := add_halves ε

/-- **[DB80b, Remark after Theorem 3.2], p. 207**: for `K` compact of Lebesgue measure zero and
`a ⊆ ∁K` with a point in each bounded component of `∁K`, `𝒫 ⊕ 𝓡*(a)` is uniformly dense in
`C₀(K; A)`. -/
theorem exists_norm_sub_lt_ckFueterPolyApproximants_of_volume_eq_zero (hn : 1 ≤ n) (k : ℕ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hK0 : volume K = 0)
    {a : Set (EuclideanPoint (n + 1))} (haK : a ⊆ Kᶜ)
    (ha : ∀ b ∉ K, Bornology.IsBounded (connectedComponentIn Kᶜ b) →
      ∃ p ∈ a, p ∈ connectedComponentIn Kᶜ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContinuousOn (fun x => 𝔈 n (f x)) K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g ∈ ckFueterPolyApproximants k a, ∀ x ∈ K, ‖𝔈 n (f x) - 𝔈 n (g x)‖ < ε := by
  obtain ⟨g, hg, hfg⟩ := exists_norm_sub_lt_ckRunge_of_volume_eq_zero hn k hK hK0 haK ha hf
    (half_pos hε)
  obtain ⟨h, hh, hgh⟩ := exists_ckFueterPolyApproximants_of_ckRungeApproximants hn hg hK
    (half_pos hε)
  refine ⟨h, hh, fun x hx => ?_⟩
  calc ‖𝔈 n (f x) - 𝔈 n (h x)‖ ≤ ‖𝔈 n (f x) - 𝔈 n (g x)‖ + ‖𝔈 n (g x) - 𝔈 n (h x)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hfg x hx) (hgh x hx)
    _ = ε := add_halves ε

end Polys

/-! ## The `(k)`-poles -/

/-- **Each function of `𝓡(0)` has a `(k)`-pole in `0`** [DB80b, p. 206]: for `s ≤ k` (the paper's
`s ≤ k − 1`, its `k` being our `k + 1`) and `x ≠ 0`,
`(x₀ˢ/s!) X_{l₁…l_q}(x) = (−1)ˢ ω_{m+1} ∂^qD^{k−s}E_{k+1}/∂x_{l₁}⋯∂x_{l_q}(−x)`: a derivative of the
fundamental solution, from the display of p. 206 with `X(−x)`. -/
theorem ckAxisMonomial_smul_ckRungeX_eq (hn : 1 ≤ n) {k s : ℕ} (hs : s ≤ k) {q : ℕ}
    (l : Fin q → Fin n) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    ckAxisMonomial s x • ckRungeX l x = ((-1 : ℝ) ^ s * (sphereMeasure (n + 1)).real univ) •
      ckPartialWord (Fin.succ ∘ l) (ckPointDirac^[k - s] (ckPolyFundamentalSolution n k)) (-x) := by
  rw [ckPartialWord_succ_ckPointDirac_iterate_ckPolyFundamentalSolution hn (Nat.sub_le k s) l
    (neg_ne_zero.2 hx), neg_neg, show k - (k - s) = s by omega, ckAxisMonomial_neg, smul_smul,
    mul_smul, smul_smul]
  have hσ : (sphereMeasure (n + 1)).real univ ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  rw [mul_assoc, mul_inv_cancel₀ hσ, mul_one, smul_smul, ← mul_assoc, ← mul_pow]
  norm_num

end CliffordAnalysis
