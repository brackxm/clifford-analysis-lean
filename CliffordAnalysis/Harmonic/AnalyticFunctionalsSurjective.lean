/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Harmonic.AnalyticFunctionalsBidual
import CliffordAnalysis.Harmonic.AnalyticFunctionalsDerivatives
import CliffordAnalysis.Harmonic.Morera
import CliffordAnalysis.Harmonic.MonogenicSchwartz

/-!
# The bidual of the monogenic functions: `I` is onto, at the level of functions

The surjectivity of `I : f ↦ 𝕋_f` [BDS82, 23.2, pp. 182–183] and the two estimates of
Theorem 23.3 [BDS82, 23.3, pp. 183–184], in the model `ℝ^{n+1}` with `Cl_{0,n+1}`, `n + 1 ≥ 2`,
completing `Harmonic/AnalyticFunctionalsBidual.lean` (23.1, linearity and injectivity of `I`).
An analytic functional on the indicatrices of `Ω` — the source's
`𝕋 ∈ M̃*_(1)(ℝ^{m+1} ∖ Ω; A)` — is read at the level of functions: a map `𝕋` from functions to
coordinates, additive and left `A`-linear on the indicatrices off each compact `K ⊆ Ω`, with
`|⟨𝕋, u⟩| ≤ C sup_Q |u|` for some compact `Q` off `K` (`IsIndicatrixFunctional`), the bound that
continuity on the Fréchet module `M_(1)^j` with the seminorms `p̃_Q` [BDS82, 22.11, p. 177]
gives.

## Main results

* `IsFantappieIndicatrix` — the indicatrices off `K` [BDS82, 22.11, p. 176; 23.1, p. 181]:
  right monogenic of class `C¹` off `K` and vanishing at infinity; closed under sums and left
  multiplication by constants; `E(a − ·)` and `∂ᵢ E(a − ·)` are indicatrices off `K ∋ a`
  (`isFantappieIndicatrix_fundamentalSolution_sub`,
  `isFantappieIndicatrix_smoothPartial_fundamentalSolution_sub`, [BDS82, 22.6, p. 172]).
* `exists_sum_mul_fundamentalSolution_approx_of_tendsto` — **the density step**: an indicatrix
  off `K` is, uniformly on a compact `Q` off a neighbourhood `U` of `K`, a limit of left
  `A`-linear combinations `∑ₖ cₖ E(aₖ − ·)` with poles `aₖ ∈ U`: the representation formula
  outside a compact set [BDS82, 17.14, p. 149] and its Riemann sums
  (`exists_sum_fundamentalSolution_mul_approx_of_tendsto` for left monogenic functions), by
  reversion.
* `cliffordContDiffOn_smoothDirac_eq_zero_of_isIndicatrixFunctional` — **`f(a) = ⟨𝕋, E(a − ·)⟩`
  is monogenic** [BDS82, 23.2, p. 183]: of class `C¹` in `Ω` with `∂ᵢ f(a) = ⟨𝕋, ∂_{aᵢ}E(a − ·)⟩`,
  through a uniform Taylor estimate for `E` off `a`
  (`exists_forall_norm_fundamentalSolution_taylor_le`) and the decay of `dE` at infinity
  (`tendsto_fderiv_cliffordCoordinates_fundamentalSolution_cocompact`), and `D f = 0` since `𝕋`
  is left `A`-linear and `D_a E(a − x) = 0`.
* `eq_fantappiePairing_of_isIndicatrixFunctional` — **`𝕋 = 𝕋_f`** [BDS82, 23.2, p. 183]: if
  `⟨𝕋, E(a − ·)⟩ = f(a)` on `Ω` ((23.1)), then `⟨𝕋, u⟩ = ∫ u D(φ f)` for every indicatrix `u`.
* `exists_eq_fantappiePairing_of_isIndicatrixFunctional`, `eqOn_of_forall_eq_fantappiePairing` —
  **`I` is onto** [BDS82, 23.2, pp. 182–183]: every analytic functional on the indicatrices is
  `𝕋_f` for an `f` smooth and monogenic in `Ω`, unique in `Ω`.
* `exists_norm_fantappiePairing_le_mul_mul`,
  `forall_norm_fundamentalSolution_sub_le_and_eq_fantappiePairing` —
  **the estimates of Theorem 23.3** [BDS82, 23.3, pp. 183–184]: `|⟨𝕋_f, u⟩| ≤ C M N` for `|u| ≤ M`
  and `|f| ≤ N` on `supp φ ∖ V`, `C` depending on `φ` only (the continuity of `I`); and
  `p_K(f) = sup_{a ∈ K} |⟨𝕋_f, E(a − ·)⟩|` with `{E(a − ·) : a ∈ K}` bounded on every compact
  off `K` (the continuity of `I⁻¹`).

Deviations: the quotient modules `M_(1)^j`, their inductive limit and the duals are not built;
`𝕋` is a map on functions, linear and bounded on the indicatrices off each compact, so it need
not vanish on the representatives `L_(1)^j` of zero — that follows from `𝕋 = 𝕋_f`. Regularity
at infinity is read as `u → 0` at infinity. The source approximates `u ∈ [u]_k` by Theorem 18.20,
with derivatives `∂^p E(x − aᵢ)` and poles `aᵢ ∈ K_k`; here, without derivatives, by Riemann sums
of the Cauchy representation outside a compact set, with poles in a neighbourhood `K'` of `K`
inside `Ω` and the bound of `𝕋` off `K'`; so 18.20 with derivatives is not needed. Of
`∂^α f(a) = ⟨𝕋, [∂^α E(a − ·)]_j⟩` only `|α| ≤ 1` is proved; `f` is then smooth by the
regularity of monogenic functions of class `C¹` (`Harmonic/Morera.lean`). Theorem 23.3, a
topological isomorphism for the strong dual topology, is not formalized as such: no topologies
are built, and its two continuity statements are replaced by the two estimates above, proved
directly, not through the bornological and evaluable structure of `M_(r)(Ω; A)` and polars as in
the source. Norms are those of `EuclideanCliffordCoordinates (n + 1)` for the source's `|·|₀`.

Source note: [BDS82, 23.2, p. 183] calls each `h_s` "a right A-linear combination" of the
`∂^p E(x − aᵢ)`, as in 18.20 [BDS82, 18.20, p. 159] for `M̃_(r)`; for `h_s ∈ M̃_(1)`, a left
`A`-module (right monogenic functions), they are left `A`-linear combinations, the mirror image
of 18.20, as used here (`c E(a − ·)` is right monogenic, `E(a − ·) c` in general is not).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝒢" => cliffordCoordinates (fundamentalSolution (n + 1))

/-! ## Riemann sums of a function monogenic off a compact set -/

/-- **Cauchy kernels approximate a function monogenic off a compact set**: for `K ⊆ U` compact
in open, `Q` compact off `U`, and `f` monogenic of class `C¹` off `K` with `f → 0` at infinity,
`f` is, uniformly on `Q`, within `ε` of a finite sum `∑ₖ E(x − aₖ) cₖ` with all `aₖ ∈ U`: the
representation formula outside a compact set [BDS82, 17.14, p. 149] and its Riemann sums, as in
the proof of Runge's theorem outside a compact set [BDS82, 18.20, p. 159]. -/
theorem exists_sum_fundamentalSolution_mul_approx_of_tendsto (hn : 2 ≤ n + 1) {K U Q : Set 𝕏}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hQ : IsCompact Q) (hQU : Disjoint Q U)
    {f : 𝕏 → 𝔸} (hf : CliffordContDiffOn 1 f Kᶜ) (hD : EqOn (smoothDirac f) 0 Kᶜ)
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : ℕ → 𝕏) (c : ℕ → 𝔸), (∀ k < N, a k ∈ U) ∧ ∀ x ∈ Q,
      ‖cliffordCoordinates f x -
        𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (x - a k) * c k)‖ < ε := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  -- the cutoff `ψ = 1 − φ`
  obtain ⟨δ₁, hδ₁, -, φ, hφc, hφcpt, hφU, -, hφ1⟩ := exists_contDiff_cutoff hK hU hKU
  set H := tsupport φ
  have hH : IsCompact H := hφcpt.isCompact
  have hKH : K ⊆ H := fun y hy => subset_tsupport φ (by
    rw [Function.mem_support, hφ1 y (self_subset_thickening hδ₁ K hy)]; exact one_ne_zero)
  have hψc := (contDiff_const (c := (1 : ℝ))).sub hφc
  have hψ0 : ∀ y ∈ thickening δ₁ K, 1 - φ y = 0 := fun y hy => by rw [hφ1 y hy, sub_self]
  have hψ1 : ∀ y ∉ H, 1 - φ y = 1 := fun y hy => by
    rw [image_eq_zero_of_notMem_tsupport hy, sub_zero]
  have hψK : tsupport (fun y => 1 - φ y) ⊆ Kᶜ := fun y hy hyK => by
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
    filter_upwards [isOpen_thickening.mem_nhds (self_subset_thickening hδ₁ K hyK)] with z hz
      using hψ0 z hz
  -- `f` is smooth off `K`, and `ψ f` everywhere
  obtain ⟨hfs, -⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hKo).1
    (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hKo hf hD)
  have hψf : CliffordSmoothOn (fun y => (1 - φ y) • f y) univ := by
    rw [cliffordSmoothOn_iff]
    exact (contDiff_infty.2 fun m => contDiff_cliffordCoordinates_smul_of_tsupport_subset hψc
      hKo hψK (hfs.cliffordContDiffOn m)).contDiffOn
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : 𝕏 → ℭ,
      Ψ = cliffordCoordinates (smoothDirac fun y => (1 - φ y) • f y) := ⟨_, rfl⟩
  have hΨc : Continuous Ψ := by
    rw [hΨdef, ← continuousOn_univ]
    exact (cliffordSmoothOn_iff.1 (hψf.smoothDirac isOpen_univ)).continuousOn
  have hΨH : ∀ y ∉ H, Ψ y = 0 := fun y hy => by
    have hev : (fun y => (1 - φ y) • f y) =ᶠ[𝓝 y] f := by
      filter_upwards [hH.isClosed.isOpen_compl.mem_nhds hy] with z hz
      rw [hψ1 z hz, one_smul]
    rw [hΨdef, cliffordCoordinates_apply, smoothDirac_congr_of_eventuallyEq hev,
      hD (fun h => hy (hKH h)), Pi.zero_apply, map_zero]
  have hΨs : HasCompactSupport Ψ := HasCompactSupport.intro hH fun y hy => hΨH y hy
  -- `Q` is at a positive distance from `H ⊆ U`
  have hQH : Q ⊆ Hᶜ := fun y hy hyH => hQU.ne_of_mem hy (hφU hyH) rfl
  obtain ⟨δ, hδ, hδQ⟩ := hQ.exists_cthickening_subset_open hH.isClosed.isOpen_compl hQH
  have hΨQ : ∀ y ∈ thickening δ Q, Ψ y = 0 := fun y hy =>
    hΨH y (hδQ (thickening_subset_cthickening δ Q hy))
  -- the representation on `Q`
  have hrep : ∀ x ∈ Q, cliffordCoordinates f x =
      ∫ y, 𝕄 (cliffordCoordinates (fundamentalSolution (n + 1)) (x - y)) (Ψ y) := fun x hx => by
    rw [cliffordCoordinates_eq_integral_fundamentalSolution_mul_smoothDirac_of_isCompact hK hH
      isOpen_thickening (self_subset_thickening hδ₁ K) (hψc.of_le (by simp)) hψ0 hψ1 hf hD hlim
      (hQH hx)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [hΨdef, cliffordCoordinates_apply, cliffordMulCoord_apply]
  -- Riemann sums
  obtain ⟨N, a, c, -, haS, happ⟩ :=
    exists_sum_fundamentalSolution_mul_approx_of_integral hQ hδ hΨc hΨs hΨQ hε
  have haH : ∀ k < N, a k ∈ H := fun k hk =>
    closure_minimal (s := Function.support Ψ)
      (fun y hy => by_contra fun hy' => (Function.mem_support.1 hy) (hΨH y hy')) hH.isClosed
      (haS k hk)
  exact ⟨N, a, c, fun k hk => hφU (haH k hk), fun x hx => by rw [hrep x hx]; exact happ x hx⟩

/-- **Cauchy kernels approximate an indicatrix**, the right-hand version: for `K ⊆ U` compact in
open, `Q` compact off `U`, and `u` right monogenic of class `C¹` off `K` with `u → 0` at
infinity, `u` is, uniformly on `Q`, within `ε` of a finite sum `∑ₖ cₖ E(aₖ − x)` with all
`aₖ ∈ U` — the right `A`-linear combinations of the `E(aₖ − ·)` of [BDS82, 23.2, p. 183]; by
reversion from the left-hand case, `Ẽ = E` and `E(x − a) = −E(a − x)`. -/
theorem exists_sum_mul_fundamentalSolution_approx_of_tendsto (hn : 2 ≤ n + 1) {K U Q : Set 𝕏}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hQ : IsCompact Q) (hQU : Disjoint Q U)
    {u : 𝕏 → 𝔸} (hu : CliffordContDiffOn 1 u Kᶜ) (huD : ∀ t ∉ K, smoothRightDirac u t = 0)
    (hlim : Tendsto (cliffordCoordinates u) (cocompact _) (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (a : ℕ → 𝕏) (c : ℕ → 𝔸), (∀ k < N, a k ∈ U) ∧ ∀ x ∈ Q,
      ‖cliffordCoordinates u x -
        𝔈 (∑ k ∈ Finset.range N, c k * fundamentalSolution (n + 1) (a k - x))‖ < ε := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  set R := reverseCoordEquiv (n + 1)
  have hrev : ∀ z : 𝔸, R (𝔈 z) = 𝔈 (CliffordAlgebra.reverse z) := fun z => by
    show 𝔈 (CliffordAlgebra.reverse ((𝔈).symm (𝔈 z))) = _
    rw [LinearEquiv.symm_apply_apply]
  have hũ : CliffordContDiffOn 1 (smoothReverse u) Kᶜ := by
    unfold CliffordContDiffOn
    rw [cliffordCoordinates_smoothReverse]
    exact R.contDiff.comp_contDiffOn hu
  have hũD : EqOn (smoothDirac (smoothReverse u)) 0 Kᶜ := fun x hx => by
    have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothReverse u)) x :=
      (hũ.differentiableOn (by norm_num) x hx).differentiableAt (hKo.mem_nhds hx)
    have h := congrArg CliffordAlgebra.reverse (reverse_smoothDirac_apply hd)
    rw [smoothReverse_smoothReverse, huD x hx, CliffordAlgebra.reverse_reverse, map_zero] at h
    rw [h, Pi.zero_apply]
  have hũlim : Tendsto (cliffordCoordinates (smoothReverse u)) (cocompact _) (𝓝 0) := by
    rw [cliffordCoordinates_smoothReverse]
    simpa using (R.continuous.tendsto 0).comp hlim
  set CR := ‖(R : ℭ →L[ℝ] ℭ)‖
  obtain ⟨N, a, c, haU, happ⟩ := exists_sum_fundamentalSolution_mul_approx_of_tendsto hn hK hU
    hKU hQ hQU hũ hũD hũlim (ε := ε / (CR + 1)) (by positivity)
  refine ⟨N, a, fun k => -CliffordAlgebra.reverse (c k), haU, fun x hx => ?_⟩
  have hkey : cliffordCoordinates u x - 𝔈 (∑ k ∈ Finset.range N,
      -CliffordAlgebra.reverse (c k) * fundamentalSolution (n + 1) (a k - x)) =
      R (cliffordCoordinates (smoothReverse u) x -
        𝔈 (∑ k ∈ Finset.range N, fundamentalSolution (n + 1) (x - a k) * c k)) := by
    rw [map_sub, cliffordCoordinates_apply, cliffordCoordinates_apply, hrev, hrev]
    simp only [smoothReverse, CliffordAlgebra.reverse_reverse, map_sum,
      CliffordAlgebra.reverse.map_mul, reverse_fundamentalSolution,
      fundamentalSolution_sub_comm (a _) x, neg_mul_neg]
  rw [hkey]
  refine ((R : ℭ →L[ℝ] ℭ).le_opNorm _).trans_lt
    ((mul_le_mul_of_nonneg_left (happ x hx).le (norm_nonneg _)).trans_lt ?_)
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg (R : ℭ →L[ℝ] ℭ)]

/-! ## Indicatrices and functionals on them -/

/-- `D_r` is additive at a point where both summands are differentiable. -/
theorem smoothRightDirac_add_apply {u v : 𝕏 → 𝔸} {x : 𝕏}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    smoothRightDirac (fun y => u y + v y) x = smoothRightDirac u x + smoothRightDirac v x := by
  simp only [smoothRightDirac, smoothPartial_add_apply _ hu hv, add_mul, Finset.sum_add_distrib]

/-- **The indicatrices off `K`** [BDS82, 22.11, p. 176; 23.1, p. 181]: the `u` right monogenic
of class `C¹` off the compact `K` with `u → 0` at infinity, the source's
`M̃_(1)(ℝ^{m+1} ∖ K; A)` with regularity at infinity read as vanishing at infinity. -/
def IsFantappieIndicatrix (K : Set 𝕏) (u : 𝕏 → 𝔸) : Prop :=
  CliffordContDiffOn 1 u Kᶜ ∧ (∀ t ∉ K, smoothRightDirac u t = 0) ∧
    Tendsto (cliffordCoordinates u) (cocompact 𝕏) (𝓝 0)

/-- An indicatrix off `K` is one off any larger set. -/
theorem IsFantappieIndicatrix.mono {K K' : Set 𝕏} {u : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u)
    (hKK' : K ⊆ K') : IsFantappieIndicatrix K' u :=
  ⟨hu.1.mono (compl_subset_compl.2 hKK'), fun t ht => hu.2.1 t fun h => ht (hKK' h), hu.2.2⟩

/-- The indicatrices off `K` are closed under sums. -/
theorem IsFantappieIndicatrix.add {K : Set 𝕏} (hK : IsCompact K) {u v : 𝕏 → 𝔸}
    (hu : IsFantappieIndicatrix K u) (hv : IsFantappieIndicatrix K v) :
    IsFantappieIndicatrix K (fun y => u y + v y) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · unfold CliffordContDiffOn
    rw [cliffordCoordinates_add]
    exact ContDiffOn.add hu.1 hv.1
  · rw [smoothRightDirac_add_apply ((hu.1.differentiableOn (by norm_num) t ht).differentiableAt
      (hKo.mem_nhds ht)) ((hv.1.differentiableOn (by norm_num) t ht).differentiableAt
      (hKo.mem_nhds ht)), hu.2.1 t ht, hv.2.1 t ht, add_zero]
  · rw [cliffordCoordinates_add]
    exact (add_zero (0 : ℭ)) ▸ hu.2.2.add hv.2.2

/-- The indicatrices off `K` are closed under left multiplication by constants. -/
theorem IsFantappieIndicatrix.const_mul {K : Set 𝕏} (hK : IsCompact K) {u : 𝕏 → 𝔸}
    (hu : IsFantappieIndicatrix K u) (c : 𝔸) : IsFantappieIndicatrix K (fun y => c * u y) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hco : cliffordCoordinates (fun y => c * u y) =
      fun y => 𝕄 (𝔈 c) (cliffordCoordinates u y) := by
    funext y
    rw [cliffordCoordinates_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
  refine ⟨?_, fun t ht => ?_, ?_⟩
  · unfold CliffordContDiffOn
    rw [hco]
    exact (𝕄 (𝔈 c)).contDiff.comp_contDiffOn hu.1
  · rw [smoothRightDirac_const_mul_apply ((hu.1.differentiableOn (by norm_num) t
      ht).differentiableAt (hKo.mem_nhds ht)), hu.2.1 t ht, mul_zero]
  · rw [hco]
    exact (map_zero (𝕄 (𝔈 c))) ▸ ((𝕄 (𝔈 c)).continuous.tendsto 0).comp hu.2.2

/-- The indicatrices off `K` are closed under differences. -/
theorem IsFantappieIndicatrix.sub {K : Set 𝕏} (hK : IsCompact K) {u v : 𝕏 → 𝔸}
    (hu : IsFantappieIndicatrix K u) (hv : IsFantappieIndicatrix K v) :
    IsFantappieIndicatrix K (fun y => u y - v y) := by
  have h1 : (fun x => u x - v x) = fun x => u x + (-1 : 𝔸) * v x := by
    funext x; rw [neg_one_mul, sub_eq_add_neg]
  rw [h1]
  exact hu.add hK (hv.const_mul hK (-1))

/-- `0` is an indicatrix. -/
theorem isFantappieIndicatrix_zero (K : Set 𝕏) :
    IsFantappieIndicatrix K (fun _ => (0 : 𝔸)) := by
  have hco : cliffordCoordinates (fun _ : 𝕏 => (0 : 𝔸)) = fun _ => 0 := by
    funext y; rw [cliffordCoordinates_apply, map_zero]
  refine ⟨?_, fun t _ => ?_, ?_⟩
  · unfold CliffordContDiffOn; rw [hco]; exact contDiffOn_const
  · simp [smoothRightDirac, smoothPartial_const]
  · rw [hco]; exact tendsto_const_nhds

/-- **`E(a − ·)` is an indicatrix** off any compact `K ∋ a` [BDS82, 23.2, p. 182], `n + 1 ≥ 2`. -/
theorem isFantappieIndicatrix_fundamentalSolution_sub (hn : 2 ≤ n + 1) {K : Set 𝕏} {a : 𝕏}
    (ha : a ∈ K) : IsFantappieIndicatrix K (fun t => fundamentalSolution (n + 1) (a - t)) := by
  refine ⟨(cliffordContDiffOn_fundamentalSolution_sub a).mono fun t ht h => ht (h ▸ ha),
    fun t ht => smoothRightDirac_fundamentalSolution_sub fun h => ht (h ▸ ha), ?_⟩
  have hco : cliffordCoordinates (fun t => fundamentalSolution (n + 1) (a - t)) =
      cliffordCoordinates (fundamentalSolution (n + 1)) ∘ fun t => a - t := by
    funext t; simp [cliffordCoordinates_apply]
  rw [hco]
  exact (tendsto_cliffordCoordinates_fundamentalSolution_cocompact hn).comp
    (Homeomorph.subLeft a).isClosedEmbedding.tendsto_cocompact

/-- Finite sums `∑ₖ cₖ E(aₖ − ·)` with all `aₖ ∈ K` are indicatrices off `K`. -/
theorem isFantappieIndicatrix_sum (hn : 2 ≤ n + 1) {K : Set 𝕏} (hK : IsCompact K) (N : ℕ)
    {a : ℕ → 𝕏} (c : ℕ → 𝔸) (ha : ∀ k < N, a k ∈ K) :
    IsFantappieIndicatrix K
      (fun x => ∑ k ∈ Finset.range N, c k * fundamentalSolution (n + 1) (a k - x)) := by
  induction N with
  | zero => simpa using isFantappieIndicatrix_zero K
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun k hk => ha k (by omega)).add hK
      ((isFantappieIndicatrix_fundamentalSolution_sub hn (ha N (by omega))).const_mul hK (c N))

/-- **The analytic functionals on the indicatrices** of `Ω`, at the level of functions: a map
`𝕋` from functions to coordinates which is additive and left `A`-linear on the indicatrices off
each compact `K ⊆ Ω`, and continuous there in the sense of [BDS82, 22.11, pp. 176–177]: some
`Q` compact off `K` and `C ≥ 0` give `|⟨𝕋, u⟩| ≤ C sup_Q |u|`. -/
structure IsIndicatrixFunctional (Ω : Set 𝕏) (𝕋 : (𝕏 → 𝔸) → ℭ) : Prop where
  /-- `𝕋` is additive on the indicatrices off a compact `K ⊆ Ω`. -/
  map_add : ∀ K, IsCompact K → K ⊆ Ω → ∀ u v, IsFantappieIndicatrix K u →
    IsFantappieIndicatrix K v → 𝕋 (fun x => u x + v x) = 𝕋 u + 𝕋 v
  /-- `𝕋` is left `A`-linear on the indicatrices off a compact `K ⊆ Ω`. -/
  map_mul_left : ∀ K, IsCompact K → K ⊆ Ω → ∀ u, IsFantappieIndicatrix K u → ∀ c : 𝔸,
    𝕋 (fun x => c * u x) = 𝕄 (𝔈 c) (𝕋 u)
  /-- `𝕋` is bounded by a supremum over a compact set off `K`. -/
  bound : ∀ K, IsCompact K → K ⊆ Ω → ∃ Q, IsCompact Q ∧ Disjoint Q K ∧ ∃ C, 0 ≤ C ∧
    ∀ u, IsFantappieIndicatrix K u → ∀ M, (∀ x ∈ Q, ‖cliffordCoordinates u x‖ ≤ M) →
      ‖𝕋 u‖ ≤ C * M

/-- `𝕋 (u − v) = 𝕋 u − 𝕋 v` on the indicatrices off `K`. -/
theorem IsIndicatrixFunctional.map_sub {Ω : Set 𝕏} {𝕋 : (𝕏 → 𝔸) → ℭ}
    (h𝕋 : IsIndicatrixFunctional Ω 𝕋) {K : Set 𝕏} (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    {u v : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u) (hv : IsFantappieIndicatrix K v) :
    𝕋 (fun x => u x - v x) = 𝕋 u - 𝕋 v := by
  have h1 : (fun x => u x - v x) = fun x => u x + (-1 : 𝔸) * v x := by
    funext x; rw [neg_one_mul, sub_eq_add_neg]
  have h2 : 𝕄 (𝔈 (-1 : 𝔸)) (𝕋 v) = -𝕋 v := by
    rw [← (𝔈).apply_symm_apply (𝕋 v), cliffordMulCoord_apply, neg_one_mul, map_neg]
  rw [h1, h𝕋.map_add K hK hKΩ u _ hu (hv.const_mul hK (-1)), h𝕋.map_mul_left K hK hKΩ v hv,
    h2, sub_eq_add_neg]

/-- `𝕋 (∑ₖ cₖ E(aₖ − ·)) = ∑ₖ cₖ 𝕋(E(aₖ − ·))`, for `aₖ` in a compact `K ⊆ Ω`. -/
theorem IsIndicatrixFunctional.map_sum (hn : 2 ≤ n + 1) {Ω : Set 𝕏} {𝕋 : (𝕏 → 𝔸) → ℭ}
    (h𝕋 : IsIndicatrixFunctional Ω 𝕋) {K : Set 𝕏} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (N : ℕ)
    {a : ℕ → 𝕏} (c : ℕ → 𝔸) (ha : ∀ k < N, a k ∈ K) :
    𝕋 (fun x => ∑ k ∈ Finset.range N, c k * fundamentalSolution (n + 1) (a k - x)) =
      ∑ k ∈ Finset.range N, 𝕄 (𝔈 (c k)) (𝕋 fun x => fundamentalSolution (n + 1) (a k - x)) := by
  induction N with
  | zero => simpa using h𝕋.map_mul_left K hK hKΩ _ (isFantappieIndicatrix_zero K) 0
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    have ha' : ∀ k < N, a k ∈ K := fun k hk => ha k (by omega)
    have hE := isFantappieIndicatrix_fundamentalSolution_sub hn (ha N (by omega))
    rw [h𝕋.map_add K hK hKΩ _ _ (isFantappieIndicatrix_sum hn hK N c ha') (hE.const_mul hK _),
      ih ha', h𝕋.map_mul_left K hK hKΩ _ hE]

/-- **`T_{u₁ + u₂} = T_{u₁} + T_{u₂}`**, for `u₁, u₂` continuous off `K`. -/
theorem fantappiePairing_add {K Ω : Set 𝕏} (hK : IsCompact K) (hΩ : IsOpen Ω)
    {u₁ u₂ f : 𝕏 → 𝔸} (hu₁ : ContinuousOn (cliffordCoordinates u₁) Kᶜ)
    (hu₂ : ContinuousOn (cliffordCoordinates u₂) Kᶜ) (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) :
    fantappiePairing (fun y => u₁ y + u₂ y) φ f =
      fantappiePairing u₁ φ f + fantappiePairing u₂ φ f := by
  rw [fantappiePairing, fantappiePairing, fantappiePairing,
    ← integral_add (integrable_fantappiePairing hK hΩ hu₁ hf hDf hφ)
      (integrable_fantappiePairing hK hΩ hu₂ hf hDf hφ)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [cliffordCoordinates_apply]
  rw [add_mul, map_add]

/-- `T_{∑ₖ cₖ E(aₖ − ·)} f = ∑ₖ cₖ f(aₖ)`, for `aₖ ∈ K` and `φ ∈ Φ(K)`: by linearity and the
indicatrix `E(a − ·)` of the point evaluation [BDS82, 22.7, p. 173]. -/
theorem fantappiePairing_sum_eq (hn : 2 ≤ n + 1) {K Ω : Set 𝕏} (hK : IsCompact K)
    (hΩ : IsOpen Ω) {f : 𝕏 → 𝔸} (hf : CliffordContDiffOn 1 f Ω)
    (hDf : ∀ t ∈ Ω, smoothDirac f t = 0) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) (N : ℕ)
    {a : ℕ → 𝕏} (c : ℕ → 𝔸) (ha : ∀ k < N, a k ∈ K) :
    fantappiePairing (fun x => ∑ k ∈ Finset.range N, c k * fundamentalSolution (n + 1) (a k - x))
      φ f = ∑ k ∈ Finset.range N, 𝕄 (𝔈 (c k)) (cliffordCoordinates f (a k)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    rw [fantappiePairing]
    refine (integral_congr_ae (Eventually.of_forall fun t => ?_)).trans (integral_zero _ _)
    rw [cliffordCoordinates_apply, zero_mul, map_zero]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    have ha' : ∀ k < N, a k ∈ K := fun k hk => ha k (by omega)
    have hE := isFantappieIndicatrix_fundamentalSolution_sub hn (ha N (by omega))
    rw [fantappiePairing_add hK hΩ (isFantappieIndicatrix_sum hn hK N c ha').1.continuousOn
      (hE.const_mul hK (c N)).1.continuousOn hf hDf hφ, ih ha',
      fantappiePairing_mul_left hK hΩ hE.1.continuousOn hf hDf hφ,
      ← cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ hf hφ (ha N (by omega))]

/-! ## `𝕋 = 𝕋_f` -/

/-- **`𝕋 = 𝕋_f` once they agree on the `E(a − ·)`** [BDS82, 23.2, p. 183]: for `𝕋` an analytic
functional on the indicatrices of `Ω` open and `f` monogenic of class `C¹` in `Ω` with
`⟨𝕋, E(a − ·)⟩ = f(a)` for every `a ∈ Ω` — that is, `⟨𝕋_f − 𝕋, E(a − ·)⟩ = 0`, (23.1) — `𝕋` is
`𝕋_f`: `⟨𝕋, u⟩ = ∫ u D(φ f)` for every indicatrix `u` off a compact `K ⊆ Ω` and every
`φ ∈ Φ(K)`. As in the source, `u` is a uniform limit, off a neighbourhood `K'` of `K`, of right
`A`-linear combinations `h_s` of Cauchy kernels with poles in `K'`
(`exists_sum_mul_fundamentalSolution_approx_of_tendsto`), `⟨𝕋_f − 𝕋, h_s⟩ = 0`, and both
functionals pass to the limit. -/
theorem eq_fantappiePairing_of_isIndicatrixFunctional (hn : 2 ≤ n + 1) {Ω : Set 𝕏}
    (hΩ : IsOpen Ω) {𝕋 : (𝕏 → 𝔸) → ℭ} (h𝕋 : IsIndicatrixFunctional Ω 𝕋) {f : 𝕏 → 𝔸}
    (hf : CliffordContDiffOn 1 f Ω) (hDf : ∀ t ∈ Ω, smoothDirac f t = 0)
    (hfT : ∀ a ∈ Ω, 𝕋 (fun t => fundamentalSolution (n + 1) (a - t)) = cliffordCoordinates f a)
    {K : Set 𝕏} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {u : 𝕏 → 𝔸} (hu : IsFantappieIndicatrix K u)
    {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω) : 𝕋 u = fantappiePairing u φ f := by
  -- a compact neighbourhood `K'` of `K` in `Ω`
  obtain ⟨δ₀, hδ₀, hδ₀Ω⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  set K' := cthickening δ₀ K
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ K' := self_subset_cthickening K
  have hu' : IsFantappieIndicatrix K' u := hu.mono hKK'
  -- the bound of `𝕋` off `K'`, and a cutoff `φ' ∈ Φ(K')`
  obtain ⟨Q₁, hQ₁, hQ₁K', C, hC, hCb⟩ := h𝕋.bound K' hK' hδ₀Ω
  obtain ⟨δ₁, hδ₁, -, φ', hφ's, hφ'c, hφ'Ω, -, hφ'1⟩ := exists_contDiff_cutoff hK' hΩ hδ₀Ω
  have hφ' : φ' ∈ fantappieCutoffs K' Ω :=
    ⟨hφ's, hφ'c, hφ'Ω, thickening δ₁ K', isOpen_thickening, self_subset_thickening hδ₁ K', hφ'1⟩
  have hφ'K : φ' ∈ fantappieCutoffs K Ω :=
    ⟨hφ's, hφ'c, hφ'Ω, thickening δ₁ K', isOpen_thickening,
      hKK'.trans (self_subset_thickening hδ₁ K'), hφ'1⟩
  set Q₂ := tsupport φ' \ thickening δ₁ K'
  have hQ₂ : IsCompact Q₂ := hφ'c.isCompact.diff isOpen_thickening
  -- the approximants `s m`, within `1/(m + 1)` of `u` on `Q₁ ∪ Q₂`
  have hQU : Disjoint (Q₁ ∪ Q₂) (thickening δ₀ K) := by
    refine Disjoint.union_left (hQ₁K'.mono_right (thickening_subset_cthickening δ₀ K)) ?_
    exact (disjoint_sdiff_left.mono_right
      ((thickening_subset_cthickening δ₀ K).trans (self_subset_thickening hδ₁ K')))
  choose N a c haU happ using fun m : ℕ =>
    exists_sum_mul_fundamentalSolution_approx_of_tendsto hn hK isOpen_thickening
      (self_subset_thickening hδ₀ K) (hQ₁.union hQ₂) hQU hu.1 hu.2.1 hu.2.2
      (Nat.one_div_pos_of_nat (n := m))
  have haK' : ∀ m, ∀ k < N m, a m k ∈ K' := fun m k hk =>
    thickening_subset_cthickening δ₀ K (haU m k hk)
  set s : ℕ → 𝕏 → 𝔸 := fun m x =>
    ∑ k ∈ Finset.range (N m), c m k * fundamentalSolution (n + 1) (a m k - x)
  have hs : ∀ m, IsFantappieIndicatrix K' (s m) := fun m =>
    isFantappieIndicatrix_sum hn hK' (N m) (c m) (haK' m)
  -- `⟨𝕋, s m⟩ = ⟨𝕋_f, s m⟩`
  have hsT : ∀ m, 𝕋 (s m) = fantappiePairing (s m) φ' f := fun m => by
    rw [fantappiePairing_sum_eq hn hK' hΩ hf hDf hφ' (N m) (c m) (haK' m),
      h𝕋.map_sum hn hK' hδ₀Ω (N m) (c m) (haK' m)]
    exact Finset.sum_congr rfl fun k hk =>
      by rw [hfT _ (hδ₀Ω (haK' m k (Finset.mem_range.1 hk)))]
  have happ' : ∀ m, ∀ x ∈ Q₁ ∪ Q₂,
      ‖cliffordCoordinates u x - cliffordCoordinates (s m) x‖ < 1 / ((m : ℝ) + 1) :=
    fun m x hx => by rw [cliffordCoordinates_apply (s m)]; exact happ m x hx
  -- `⟨𝕋, s m⟩ → ⟨𝕋, u⟩`
  have hlim₁ : Tendsto (fun m => 𝕋 (s m)) atTop (𝓝 (𝕋 u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hC0 : Tendsto (fun m : ℕ => C * (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul C
    refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_) hC0
    rw [norm_sub_rev, ← h𝕋.map_sub hK' hδ₀Ω hu' (hs m)]
    refine hCb _ (hu'.sub hK' (hs m)) _ fun x hx => ?_
    rw [cliffordCoordinates_apply, map_sub]
    exact (happ' m x (Or.inl hx)).le
  -- `⟨𝕋_f, s m⟩ → ⟨𝕋_f, u⟩`
  have hlim₂ : Tendsto (fun m => fantappiePairing (s m) φ' f) atTop
      (𝓝 (fantappiePairing u φ' f)) := by
    refine tendsto_fantappiePairing_of_tendstoUniformlyOn hK' hΩ isOpen_thickening hf hDf hφ'
      hφ'1 hu'.1.continuousOn (fun m => (hs m).1.continuousOn)
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop m₀] with m hm x hx
    rw [dist_eq_norm]
    exact (happ' m x (Or.inr hx)).trans_le ((one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hm 1)).trans hm₀.le)
  rw [← fantappiePairing_eq_of_mem_fantappieCutoffs hK hΩ hu.1 hu.2.1 hf hDf hφ'K hφ]
  exact tendsto_nhds_unique (hlim₁.congr hsT) hlim₂

/-! ## The derivatives of `E` -/

/-- The coordinates of `E` are smooth off the origin. -/
theorem contDiffAt_cliffordCoordinates_fundamentalSolution {z : 𝕏} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ 𝒢 z := by
  have h : 𝒢 = fun z => (-((sphereMeasure (n + 1)).real univ)⁻¹) •
      cliffordCoordinates (cauchyKernel (n + 1)) z := by
    funext z; simp [cliffordCoordinates_apply, fundamentalSolution]
  rw [h]
  exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).const_smul _

/-- The derivative of the coordinates of `E` is continuous off the origin. -/
theorem continuousOn_fderiv_cliffordCoordinates_fundamentalSolution :
    ContinuousOn (fderiv ℝ 𝒢) {0}ᶜ :=
  ContDiffOn.continuousOn_fderiv_of_isOpen (n := ∞)
    (fun _ hz => (contDiffAt_cliffordCoordinates_fundamentalSolution hz).contDiffWithinAt)
    isOpen_compl_singleton (by exact_mod_cast le_top)

/-- `E` is homogeneous of degree `−n` on `ℝ^{n+1}`: `E(r y) = r^{−n} E(y)` for `r > 0`. -/
theorem cliffordCoordinates_fundamentalSolution_smul {r : ℝ} (hr : 0 < r) (y : 𝕏) :
    𝒢 (r • y) = r ^ (-(n : ℝ)) • 𝒢 y := by
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, fundamentalSolution,
    fundamentalSolution, cauchyKernel_smul hr, smul_comm, map_smul,
    show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring]

/-- So `r dE(r y) = r^{−n} dE(y)` for `r > 0` and `y ≠ 0`. -/
theorem smul_fderiv_cliffordCoordinates_fundamentalSolution_smul {r : ℝ} (hr : 0 < r) {y : 𝕏}
    (hy : y ≠ 0) : r • fderiv ℝ 𝒢 (r • y) = r ^ (-(n : ℝ)) • fderiv ℝ 𝒢 y := by
  have hry : r • y ≠ 0 := smul_ne_zero hr.ne' hy
  have h1 : HasFDerivAt (fun y => 𝒢 (r • y))
      ((fderiv ℝ 𝒢 (r • y)).comp (r • ContinuousLinearMap.id ℝ 𝕏)) y :=
    ((contDiffAt_cliffordCoordinates_fundamentalSolution hry).differentiableAt
      (by simp)).hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul r)
  have h2 : HasFDerivAt (fun y => 𝒢 (r • y)) (r ^ (-(n : ℝ)) • fderiv ℝ 𝒢 y) y := by
    have : (fun y => 𝒢 (r • y)) = fun y => r ^ (-(n : ℝ)) • 𝒢 y :=
      funext (cliffordCoordinates_fundamentalSolution_smul hr)
    rw [this]
    exact ((contDiffAt_cliffordCoordinates_fundamentalSolution hy).differentiableAt
      (by simp)).hasFDerivAt.const_smul (r ^ (-(n : ℝ)))
  rw [← h1.unique h2]
  ext v : 1
  simp

/-- **The derivatives of `E` vanish at infinity**: `|dE(z)| ≤ M |z|^{−(n+1)}` for `|z| ≥ 1`, by
homogeneity. -/
theorem tendsto_fderiv_cliffordCoordinates_fundamentalSolution_cocompact :
    Tendsto (fderiv ℝ 𝒢) (cocompact 𝕏) (𝓝 0) := by
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : 𝕏) 1).exists_bound_of_continuousOn
    (continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.mono fun _ hz =>
      ne_of_mem_sphere hz one_ne_zero)
  have hbound : ∀ z : 𝕏, 1 ≤ ‖z‖ → ‖fderiv ℝ 𝒢 z‖ ≤ M * ‖z‖ ^ (-((n : ℝ) + 1)) := by
    intro z hz
    have hr : 0 < ‖z‖ := by linarith
    have hy : ‖z‖⁻¹ • z ∈ sphere (0 : 𝕏) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    have hy0 : ‖z‖⁻¹ • z ≠ 0 := ne_of_mem_sphere hy one_ne_zero
    have hzy : ‖z‖ • ‖z‖⁻¹ • z = z := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have h := congrArg norm (smul_fderiv_cliffordCoordinates_fundamentalSolution_smul hr hy0)
    rw [hzy, norm_smul, norm_smul, Real.norm_of_nonneg hr.le,
      Real.norm_of_nonneg (by positivity)] at h
    have hp : ‖z‖ ^ (-((n : ℝ) + 1)) = ‖z‖ ^ (-(n : ℝ)) / ‖z‖ := by
      rw [show -((n : ℝ) + 1) = -(n : ℝ) - 1 by ring, Real.rpow_sub hr, Real.rpow_one]
    have hpos : 0 ≤ ‖z‖ ^ (-(n : ℝ)) := by positivity
    rw [hp, mul_div_assoc', le_div_iff₀ hr]
    nlinarith [hM _ hy, norm_nonneg (fderiv ℝ 𝒢 z)]
  refine squeeze_zero_norm' (a := fun z => M * ‖z‖ ^ (-((n : ℝ) + 1))) ?_ ?_
  · exact ((tendsto_norm_cocompact_atTop (E := 𝕏)).eventually (eventually_ge_atTop 1)).mono hbound
  · simpa using ((tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < n + 1)).comp
      (tendsto_norm_cocompact_atTop (E := 𝕏))).const_mul M

/-- `∂ᵢ E(b − ·)(t) = −dE(b − t) eᵢ`, for `t ≠ b`. -/
theorem cliffordCoordinates_smoothPartial_fundamentalSolution_sub {b t : 𝕏} (ht : t ≠ b)
    (i : Fin (n + 1)) :
    cliffordCoordinates (smoothPartial i fun s => fundamentalSolution (n + 1) (b - s)) t =
      -fderiv ℝ 𝒢 (b - t) (standardBasisVector i) := by
  have hbt : b - t ≠ 0 := sub_ne_zero.2 (Ne.symm ht)
  have hG := ((contDiffAt_cliffordCoordinates_fundamentalSolution hbt).differentiableAt
    (by simp)).hasFDerivAt
  have hco : (cliffordCoordinates fun s => fundamentalSolution (n + 1) (b - s)) =
      fun s => 𝒢 (b - s) := by
    funext s; simp [cliffordCoordinates_apply]
  have hcomp : HasFDerivAt (cliffordCoordinates fun s => fundamentalSolution (n + 1) (b - s))
      ((fderiv ℝ 𝒢 (b - t)).comp (-ContinuousLinearMap.id ℝ 𝕏)) t := by
    rw [hco]
    exact hG.comp t ((hasFDerivAt_id t).const_sub b)
  rw [cliffordCoordinates_smoothPartial_apply i _ t hcomp.differentiableAt, hcomp.fderiv]
  simp

/-- **`∂ᵢ E(b − ·)` is an indicatrix** off any compact `K ∋ b` [BDS82, 22.6, p. 172]: smooth and
right monogenic off `b`, and vanishing at infinity with `dE`. -/
theorem isFantappieIndicatrix_smoothPartial_fundamentalSolution_sub {K : Set 𝕏}
    (hK : IsCompact K) {b : 𝕏} (hb : b ∈ K) (i : Fin (n + 1)) :
    IsFantappieIndicatrix K (smoothPartial i fun s => fundamentalSolution (n + 1) (b - s)) := by
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hs := cliffordSmoothOn_fundamentalSolution_sub hK hb
  refine ⟨(hs.smoothPartial hKo i).cliffordContDiffOn 1,
    smoothRightDirac_smoothPartial_eq_zero hKo hs
      (fun t ht => smoothRightDirac_fundamentalSolution_sub fun h => ht (h ▸ hb)) i, ?_⟩
  have h1 : Tendsto (fun t => -fderiv ℝ 𝒢 (b - t) (standardBasisVector i)) (cocompact 𝕏)
      (𝓝 0) := by
    simpa using (((ContinuousLinearMap.apply ℝ ℭ (standardBasisVector i)).continuous.tendsto
      0).comp (tendsto_fderiv_cliffordCoordinates_fundamentalSolution_cocompact.comp
        (Homeomorph.subLeft b).isClosedEmbedding.tendsto_cocompact)).neg
  refine h1.congr' ?_
  filter_upwards [(isCompact_singleton (x := b)).compl_mem_cocompact] with t ht
  exact (cliffordCoordinates_smoothPartial_fundamentalSolution_sub ht i).symm

/-- `x ↦ E(b − x)` is left monogenic off `b`. -/
theorem smoothDirac_fundamentalSolution_sub {b t : 𝕏} (ht : t ≠ b) :
    smoothDirac (fun s => fundamentalSolution (n + 1) (b - s)) t = 0 := by
  have hEa : (fun s => fundamentalSolution (n + 1) (b - s)) = fun s =>
      cauchyKernel (n + 1) (s - b) *
        (((sphereMeasure (n + 1)).real univ)⁻¹ • (1 : 𝔸)) := by
    funext s
    rw [fundamentalSolution, ← neg_sub s b, cauchyKernel_neg, smul_neg, neg_smul, neg_neg,
      mul_smul_comm, mul_one]
  rw [hEa]
  exact smoothDirac_cauchyKernel_sub_mul b _ ht

/-- **A uniform first-order Taylor estimate for `E`** off a compact `Q ∌ b`: for every `ε > 0`
there is `δ > 0` with `|E(b + h − t) − E(b − t) − dE(b − t) h| ≤ ε |h|` and
`|dE(b + h − t) − dE(b − t)| ≤ ε` for `|h| < δ` and `t ∈ Q`: `dE` is uniformly continuous on a
compact annulus, and the mean value inequality. -/
theorem exists_forall_norm_fundamentalSolution_taylor_le {Q : Set 𝕏} (hQ : IsCompact Q) {b : 𝕏}
    (hb : b ∉ Q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ h : 𝕏, ‖h‖ < δ → ∀ t ∈ Q,
      ‖𝒢 (b + h - t) - 𝒢 (b - t) - fderiv ℝ 𝒢 (b - t) h‖ ≤ ε * ‖h‖ ∧
        ‖fderiv ℝ 𝒢 (b + h - t) - fderiv ℝ 𝒢 (b - t)‖ ≤ ε := by
  obtain ⟨d, hd, hdQ⟩ := Metric.isOpen_iff.1 hQ.isClosed.isOpen_compl b hb
  obtain ⟨R₀, hR₀⟩ := hQ.isBounded.subset_closedBall 0
  set A : Set 𝕏 := closedBall 0 (‖b‖ + d / 2 + R₀) \ ball 0 (d / 2)
  have hA : IsCompact A := (isCompact_closedBall _ _).diff isOpen_ball
  have hA0 : A ⊆ {0}ᶜ := fun z hz h0 =>
    hz.2 (by rw [mem_singleton_iff.1 h0]; exact mem_ball_self (half_pos hd))
  -- the points `c − t`, `c` near `b`, `t ∈ Q`, lie in `A`
  have hmem : ∀ c ∈ ball b (d / 2), ∀ t ∈ Q, c - t ∈ A := fun c hc t ht => by
    have hbt : d ≤ dist b t := by
      by_contra h'
      exact hdQ (mem_ball'.2 (not_le.1 h')) ht
    rw [mem_ball] at hc
    have htR : ‖t‖ ≤ R₀ := by simpa using hR₀ ht
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall, dist_zero_right]
      have := norm_le_norm_add_norm_sub' c b
      rw [← dist_eq_norm] at this
      linarith [norm_sub_le c t]
    · rw [mem_ball, dist_zero_right, not_lt, ← dist_eq_norm]
      have := dist_triangle b c t
      rw [dist_comm] at hc
      linarith
  obtain ⟨η, hη, hηA⟩ := Metric.uniformContinuousOn_iff.1
    (hA.uniformContinuousOn_of_continuous
      (continuousOn_fderiv_cliffordCoordinates_fundamentalSolution.mono hA0)) ε hε
  refine ⟨min η (d / 2), lt_min hη (half_pos hd), fun h hh t ht => ?_⟩
  have hbA : b - t ∈ A := hmem b (mem_ball_self (half_pos hd)) t ht
  have hzA : ∀ z ∈ ball (b - t) (min η (d / 2)), z ∈ A := fun z hz => by
    have hc : z + t ∈ ball b (d / 2) := by
      rw [mem_ball] at hz ⊢
      rw [show z + t = z - (b - t) + b by abel, dist_eq_norm, add_sub_cancel_right,
        ← dist_eq_norm]
      exact lt_of_lt_of_le hz (min_le_right _ _)
    simpa using hmem _ hc t ht
  -- the derivatives near `b − t`
  have hnear : ∀ z ∈ ball (b - t) (min η (d / 2)),
      ‖fderiv ℝ 𝒢 z - fderiv ℝ 𝒢 (b - t)‖ ≤ ε := fun z hz => by
    rw [← dist_eq_norm]
    exact (hηA z (hzA z hz) (b - t) hbA (lt_of_lt_of_le (mem_ball.1 hz) (min_le_left _ _))).le
  have hbht : b + h - t ∈ ball (b - t) (min η (d / 2)) := by
    rw [mem_ball, dist_eq_norm, show b + h - t - (b - t) = h by abel]
    exact hh
  refine ⟨?_, hnear _ hbht⟩
  -- the mean value inequality for `z ↦ E(z) − dE(b − t) z`
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z => 𝒢 z - fderiv ℝ 𝒢 (b - t) z)
    (f' := fun z => fderiv ℝ 𝒢 z - fderiv ℝ 𝒢 (b - t))
    (s := ball (b - t) (min η (d / 2))) (C := ε)
    (fun z hz => (((contDiffAt_cliffordCoordinates_fundamentalSolution
      (hA0 (hzA z hz))).differentiableAt (by simp)).hasFDerivAt.sub
        (fderiv ℝ 𝒢 (b - t)).hasFDerivAt).hasFDerivWithinAt)
    hnear (convex_ball _ _) (mem_ball_self (lt_min hη (half_pos hd))) hbht
  rw [show b + h - t - (b - t) = h by abel] at hmv
  calc ‖𝒢 (b + h - t) - 𝒢 (b - t) - fderiv ℝ 𝒢 (b - t) h‖
      = ‖𝒢 (b + h - t) - fderiv ℝ 𝒢 (b - t) (b + h - t) -
          (𝒢 (b - t) - fderiv ℝ 𝒢 (b - t) (b - t))‖ := by
        rw [show b + h - t = h + (b - t) by abel, map_add]
        congr 1
        abel
    _ ≤ ε * ‖h‖ := hmv

/-! ## The function `f(a) = ⟨𝕋, E(a − ·)⟩` -/

/-- Finite sums `∑ᵢ cᵢ wᵢ` of indicatrices off `K` are indicatrices off `K`. -/
theorem IsFantappieIndicatrix.finset_sum {ι : Type*} (s : Finset ι) {K : Set 𝕏}
    (hK : IsCompact K) {w : ι → 𝕏 → 𝔸} (c : ι → 𝔸)
    (hw : ∀ i ∈ s, IsFantappieIndicatrix K (w i)) :
    IsFantappieIndicatrix K (fun x => ∑ i ∈ s, c i * w i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFantappieIndicatrix_zero K
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact ((hw j (Finset.mem_insert_self j s)).const_mul hK (c j)).add hK
      (ih fun i hi => hw i (Finset.mem_insert_of_mem hi))

/-- `𝕋 (∑ᵢ cᵢ wᵢ) = ∑ᵢ cᵢ 𝕋 wᵢ` for indicatrices `wᵢ` off a compact `K ⊆ Ω`. -/
theorem IsIndicatrixFunctional.map_finset_sum {Ω : Set 𝕏} {𝕋 : (𝕏 → 𝔸) → ℭ}
    (h𝕋 : IsIndicatrixFunctional Ω 𝕋) {ι : Type*} (s : Finset ι) {K : Set 𝕏}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {w : ι → 𝕏 → 𝔸} (c : ι → 𝔸)
    (hw : ∀ i ∈ s, IsFantappieIndicatrix K (w i)) :
    𝕋 (fun x => ∑ i ∈ s, c i * w i x) = ∑ i ∈ s, 𝕄 (𝔈 (c i)) (𝕋 (w i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h𝕋.map_mul_left K hK hKΩ _ (isFantappieIndicatrix_zero K) 0
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    have hwj := hw j (Finset.mem_insert_self j s)
    have hws : ∀ i ∈ s, IsFantappieIndicatrix K (w i) := fun i hi =>
      hw i (Finset.mem_insert_of_mem hi)
    rw [h𝕋.map_add K hK hKΩ _ _ (hwj.const_mul hK (c j)) (IsFantappieIndicatrix.finset_sum s hK c
      hws), ih hws, h𝕋.map_mul_left K hK hKΩ _ hwj]

/-- `𝕄 (𝔈 r) v = r v` for a real `r`. -/
theorem cliffordMulCoord_algebraMap (r : ℝ) (v : ℭ) :
    𝕄 (𝔈 (algebraMap ℝ 𝔸 r)) v = r • v := by
  rw [← (𝔈).apply_symm_apply v, cliffordMulCoord_apply, ← Algebra.smul_def, map_smul]

/-- **`f(a) = ⟨𝕋, E(a − ·)⟩` is monogenic** [BDS82, 23.2, p. 183]: for `𝕋` an analytic functional
on the indicatrices of `Ω` open, `n + 1 ≥ 2`, the function `f(a) = ⟨𝕋, [E(a − ·)]⟩` is of class
`C¹` in `Ω` with `∂ᵢ f(a) = ⟨𝕋, ∂_{aᵢ} E(a − ·)⟩` — the source's "straightforward arguments",
here the uniform Taylor estimate `exists_forall_norm_fundamentalSolution_taylor_le` and the
bound of `𝕋` — and, `𝕋` being left `A`-linear, `D f(a) = ⟨𝕋, D_a E(a − ·)⟩ = 0`. -/
theorem cliffordContDiffOn_smoothDirac_eq_zero_of_isIndicatrixFunctional (hn : 2 ≤ n + 1)
    {Ω : Set 𝕏} (hΩ : IsOpen Ω) {𝕋 : (𝕏 → 𝔸) → ℭ} (h𝕋 : IsIndicatrixFunctional Ω 𝕋) :
    CliffordContDiffOn 1 (fun a => (𝔈).symm (𝕋 fun t => fundamentalSolution (n + 1) (a - t))) Ω ∧
      ∀ a ∈ Ω,
        smoothDirac (fun a => (𝔈).symm (𝕋 fun t => fundamentalSolution (n + 1) (a - t))) a = 0 := by
  set F : 𝕏 → ℭ := fun a => 𝕋 fun t => fundamentalSolution (n + 1) (a - t) with hFdef
  set f : 𝕏 → 𝔸 := fun a => (𝔈).symm (F a) with hfdef
  have hfF : cliffordCoordinates f = F := by
    funext a; rw [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
  -- the indicatrices `P i b = ∂_{bᵢ} E(b − ·)`
  set P : Fin (n + 1) → 𝕏 → 𝕏 → 𝔸 := fun i b t =>
    (-1 : 𝔸) * smoothPartial i (fun s => fundamentalSolution (n + 1) (b - s)) t with hPdef
  have hP : ∀ K : Set 𝕏, IsCompact K → ∀ b ∈ K, ∀ i, IsFantappieIndicatrix K (P i b) :=
    fun K hK b hb i =>
      (isFantappieIndicatrix_smoothPartial_fundamentalSolution_sub hK hb i).const_mul hK (-1)
  have hPc : ∀ i b t, t ≠ b →
      cliffordCoordinates (P i b) t = fderiv ℝ 𝒢 (b - t) (standardBasisVector i) :=
    fun i b t ht => by
      simp only [hPdef]
      rw [cliffordCoordinates_apply, neg_one_mul, map_neg, ← cliffordCoordinates_apply,
        cliffordCoordinates_smoothPartial_fundamentalSolution_sub ht, neg_neg]
  set L : 𝕏 → (𝕏 →L[ℝ] ℭ) := fun b =>
    ∑ i, (ContinuousLinearMap.proj i : 𝕏 →L[ℝ] ℝ).smulRight (𝕋 (P i b)) with hLdef
  have hLapp : ∀ b v, L b v = ∑ i, v i • 𝕋 (P i b) := fun b v => by
    simp [hLdef]
  -- the local estimates
  have hloc : ∀ b ∈ Ω, ∀ ε > 0, ∃ δ > 0, ∀ h : 𝕏, ‖h‖ < δ →
      ‖F (b + h) - F b - L b h‖ ≤ ε * ‖h‖ ∧ ‖L (b + h) - L b‖ ≤ ε := by
    intro b hb ε hε
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ b hb
    set K := closedBall b (r / 2)
    have hK : IsCompact K := isCompact_closedBall _ _
    have hKΩ : K ⊆ Ω := (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
    have hbK : b ∈ K := mem_closedBall_self (half_pos hr).le
    obtain ⟨Q, hQ, hQK, C, hC, hCb⟩ := h𝕋.bound K hK hKΩ
    have hbQ : b ∉ Q := fun h => hQK.ne_of_mem h hbK rfl
    have hε' : 0 < ε / ((C + 1) * (n + 2)) := by positivity
    obtain ⟨δ, hδ, hδb⟩ := exists_forall_norm_fundamentalSolution_taylor_le hQ hbQ hε'
    refine ⟨min δ (r / 2), lt_min hδ (half_pos hr), fun h hh => ?_⟩
    have hhδ : ‖h‖ < δ := lt_of_lt_of_le hh (min_le_left _ _)
    have hbhK : b + h ∈ K := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      exact (lt_of_lt_of_le hh (min_le_right _ _)).le
    have htb : ∀ t ∈ Q, t ≠ b := fun t ht h' => hbQ (h' ▸ ht)
    have hCε : C * (ε / ((C + 1) * (n + 2))) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos hε (show (0 : ℝ) < n + 1 by positivity)]
    have hEb := isFantappieIndicatrix_fundamentalSolution_sub hn hbK
    have hEbh := isFantappieIndicatrix_fundamentalSolution_sub hn hbhK
    refine ⟨?_, ?_⟩
    · -- `F (b + h) − F b − L b h = ⟨𝕋, w⟩`
      set w : 𝕏 → 𝔸 := fun t => (fundamentalSolution (n + 1) (b + h - t) -
        fundamentalSolution (n + 1) (b - t)) -
          ∑ i, algebraMap ℝ 𝔸 (h i) * P i b t with hwdef
      have hsum := IsFantappieIndicatrix.finset_sum Finset.univ hK (fun i => algebraMap ℝ 𝔸 (h i))
        (fun i _ => hP K hK b hbK i)
      have hw : 𝕋 w = F (b + h) - F b - L b h := by
        rw [hwdef, h𝕋.map_sub hK hKΩ (hEbh.sub hK hEb) hsum, h𝕋.map_sub hK hKΩ hEbh hEb,
          h𝕋.map_finset_sum Finset.univ hK hKΩ _ fun i _ => hP K hK b hbK i, hLapp]
        simp only [cliffordMulCoord_algebraMap, hFdef]
      rw [← hw]
      refine (hCb w ((hEbh.sub hK hEb).sub hK hsum) _ fun t ht => ?_).trans
        (by nlinarith [norm_nonneg h] : C * (ε / ((C + 1) * (n + 2)) * ‖h‖) ≤ ε * ‖h‖)
      have hcoord : cliffordCoordinates w t =
          𝒢 (b + h - t) - 𝒢 (b - t) - fderiv ℝ 𝒢 (b - t) h := by
        rw [cliffordCoordinates_apply, hwdef]
        simp only [map_sub, map_sum]
        congr 1
        conv_rhs => rw [← Finset.univ_sum_single h]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← cliffordMulCoord_apply, cliffordMulCoord_algebraMap, ← cliffordCoordinates_apply,
          hPc i b t (htb t ht), ← map_smul]
        congr 1
        ext j
        simp [standardBasisVector, Pi.single_apply]
      rw [hcoord]
      exact (hδb h hhδ t ht).1
    · -- `‖L (b + h) − L b‖ ≤ ε`
      refine ContinuousLinearMap.opNorm_le_bound _ hε.le fun v => ?_
      have hi : ∀ i, ‖𝕋 (P i (b + h)) - 𝕋 (P i b)‖ ≤ C * (ε / ((C + 1) * (n + 2))) := by
        intro i
        rw [← h𝕋.map_sub hK hKΩ (hP K hK _ hbhK i) (hP K hK b hbK i)]
        refine hCb _ ((hP K hK _ hbhK i).sub hK (hP K hK b hbK i)) _ fun t ht => ?_
        rw [cliffordCoordinates_apply, map_sub, ← cliffordCoordinates_apply,
          ← cliffordCoordinates_apply, hPc i _ t (hQK.ne_of_mem ht hbhK),
          hPc i b t (htb t ht), ← sub_apply]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        have hstd : ‖(standardBasisVector i : 𝕏)‖ ≤ 1 :=
          (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
            simp only [standardBasisVector, Pi.single_apply]; split_ifs <;> simp
        calc ‖fderiv ℝ 𝒢 (b + h - t) - fderiv ℝ 𝒢 (b - t)‖ * ‖(standardBasisVector i : 𝕏)‖
            ≤ (ε / ((C + 1) * (n + 2))) * 1 :=
              mul_le_mul (hδb h hhδ t ht).2 hstd (norm_nonneg _) hε'.le
          _ = ε / ((C + 1) * (n + 2)) := mul_one _
      have hnCε : ((n : ℝ) + 1) * (C * (ε / ((C + 1) * (n + 2)))) ≤ ε := by
        rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg (mul_nonneg hε.le hC) (Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          mul_nonneg hε.le hC, mul_nonneg hε.le (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [sub_apply, hLapp, hLapp, ← Finset.sum_sub_distrib]
      calc ‖∑ i, (v i • 𝕋 (P i (b + h)) - v i • 𝕋 (P i b))‖
          ≤ ∑ _i : Fin (n + 1), ‖v‖ * (C * (ε / ((C + 1) * (n + 2)))) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
            rw [← smul_sub, norm_smul]
            exact mul_le_mul (norm_le_pi_norm v i) (hi i) (norm_nonneg _) (norm_nonneg _)
        _ = ((n : ℝ) + 1) * (C * (ε / ((C + 1) * (n + 2)))) * ‖v‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hnCε (norm_nonneg v)
  -- `F` is differentiable with derivative `L`, which is continuous
  have hderiv : ∀ b ∈ Ω, HasFDerivAt F (L b) b := fun b hb => by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδb⟩ := hloc b hb ε hε
    filter_upwards [ball_mem_nhds (0 : 𝕏) hδ] with h hh
    rw [mem_ball_zero_iff] at hh
    exact (hδb h hh).1
  have hcont : ∀ b ∈ Ω, ContinuousAt L b := fun b hb => Metric.continuousAt_iff.2 fun ε hε => by
    obtain ⟨δ, hδ, hδb⟩ := hloc b hb (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    rw [dist_eq_norm] at hy ⊢
    have := (hδb (y - b) hy).2
    rw [add_sub_cancel] at this
    linarith
  have hF1 : ContDiffOn ℝ 1 F Ω := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp, contDiffOn_succ_iff_fderiv_of_isOpen hΩ]
    refine ⟨fun b hb => (hderiv b hb).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine contDiffOn_zero.2 fun b hb => ((hcont b hb).congr ?_).continuousWithinAt
    filter_upwards [hΩ.mem_nhds hb] with y hy
    exact (hderiv y hy).fderiv.symm
  refine ⟨by unfold CliffordContDiffOn; rw [hfF]; exact hF1, fun b hb => ?_⟩
  -- `D f(b) = ⟨𝕋, ∑ eᵢ ∂_{bᵢ} E(b − ·)⟩ = 0`
  apply (𝔈).injective
  rw [map_zero]
  have hpart : ∀ i, 𝔈 (smoothPartial i f b) = 𝕋 (P i b) := fun i => by
    rw [← cliffordCoordinates_apply, cliffordCoordinates_smoothPartial_apply i f b
      (by rw [hfF]; exact (hderiv b hb).differentiableAt), hfF, (hderiv b hb).fderiv, hLapp]
    simp [standardBasisVector, Pi.single_apply]
  have hbΩ : ({b} : Set 𝕏) ⊆ Ω := singleton_subset_iff.2 hb
  have hPb : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), IsFantappieIndicatrix {b} (P i b) :=
    fun i _ => hP {b} isCompact_singleton b (mem_singleton b) i
  obtain ⟨Q, hQ, hQb, C, hC, hCb⟩ := h𝕋.bound {b} isCompact_singleton hbΩ
  have h1 : 𝔈 (smoothDirac f b) = 𝕋 (fun t => ∑ i,
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i) * P i b t) := by
    rw [h𝕋.map_finset_sum Finset.univ isCompact_singleton hbΩ _ hPb]
    simp only [smoothDirac, map_sum, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hpart i, cliffordMulCoord_apply]
  rw [h1]
  have h0 := hCb _ (IsFantappieIndicatrix.finset_sum Finset.univ isCompact_singleton _ hPb) 0
    fun t ht => by
      have htb : t ≠ b := hQb.ne_of_mem ht (mem_singleton b)
      have hsum : ∑ i, CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (standardBasisVector i) * P i b t =
          -smoothDirac (fun s => fundamentalSolution (n + 1) (b - s)) t := by
        simp only [hPdef, smoothDirac, smul_eq_mul, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => by rw [neg_one_mul, mul_neg]
      rw [cliffordCoordinates_apply, hsum, smoothDirac_fundamentalSolution_sub htb, neg_zero,
        map_zero, norm_zero]
  simpa using h0

/-! ## `I` is onto -/

/-- **`I` is surjective** [BDS82, 23.2, pp. 182–183], at the level of functions: for `Ω` open,
`n + 1 ≥ 2`, and `𝕋` an analytic functional on the indicatrices of `Ω`, the function
`f(a) = ⟨𝕋, [E(a − ·)]⟩` is monogenic of class `C¹` in `Ω` and `𝕋 = 𝕋_f`: `⟨𝕋, u⟩ = ∫ u D(φ f)`
for every indicatrix `u` off a compact `K ⊆ Ω` and every `φ ∈ Φ(K)`. -/
theorem exists_eq_fantappiePairing_of_isIndicatrixFunctional (hn : 2 ≤ n + 1) {Ω : Set 𝕏}
    (hΩ : IsOpen Ω) {𝕋 : (𝕏 → 𝔸) → ℭ} (h𝕋 : IsIndicatrixFunctional Ω 𝕋) :
    ∃ f : 𝕏 → 𝔸, CliffordSmoothOn f Ω ∧ (∀ t ∈ Ω, smoothDirac f t = 0) ∧
      (∀ a ∈ Ω, cliffordCoordinates f a = 𝕋 fun t => fundamentalSolution (n + 1) (a - t)) ∧
      ∀ K, IsCompact K → K ⊆ Ω → ∀ u, IsFantappieIndicatrix K u →
        ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = fantappiePairing u φ f := by
  obtain ⟨hf, hDf⟩ := cliffordContDiffOn_smoothDirac_eq_zero_of_isIndicatrixFunctional hn hΩ h𝕋
  have hfs := ((smoothMonogenicOnNhd_iff_of_isOpen hΩ).1
    (smoothMonogenicOnNhd_of_cliffordContDiffOn_one hn hΩ hf fun t ht => hDf t ht)).1
  have hfT : ∀ a ∈ Ω, cliffordCoordinates
      (fun a => (𝔈).symm (𝕋 fun t => fundamentalSolution (n + 1) (a - t))) a =
        𝕋 fun t => fundamentalSolution (n + 1) (a - t) := fun a _ => by
    rw [cliffordCoordinates_apply, LinearEquiv.apply_symm_apply]
  exact ⟨_, hfs, hDf, hfT, fun K hK hKΩ u hu φ hφ =>
    eq_fantappiePairing_of_isIndicatrixFunctional hn hΩ h𝕋 hf hDf
      (fun a ha => (hfT a ha).symm) hK hKΩ hu hφ⟩

/-- **The `f` with `𝕋 = 𝕋_f` is unique in `Ω`** [BDS82, 23.2, p. 182]: two functions of class
`C¹` in `Ω` whose pairings with the indicatrices both give `𝕋` agree in `Ω`, already through the
`E(a − ·)`, `a ∈ Ω` (`eqOn_of_forall_fantappiePairing_fundamentalSolution_eq`). With
`exists_eq_fantappiePairing_of_isIndicatrixFunctional`, `f ↦ 𝕋_f` is a bijection onto the
analytic functionals on the indicatrices, up to equality in `Ω`. -/
theorem eqOn_of_forall_eq_fantappiePairing (hn : 2 ≤ n + 1) {Ω : Set 𝕏} (hΩ : IsOpen Ω)
    {𝕋 : (𝕏 → 𝔸) → ℭ} {f₁ f₂ : 𝕏 → 𝔸} (hf₁ : CliffordContDiffOn 1 f₁ Ω)
    (hf₂ : CliffordContDiffOn 1 f₂ Ω)
    (h₁ : ∀ K, IsCompact K → K ⊆ Ω → ∀ u, IsFantappieIndicatrix K u →
      ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = fantappiePairing u φ f₁)
    (h₂ : ∀ K, IsCompact K → K ⊆ Ω → ∀ u, IsFantappieIndicatrix K u →
      ∀ φ ∈ fantappieCutoffs K Ω, 𝕋 u = fantappiePairing u φ f₂) :
    EqOn f₁ f₂ Ω :=
  eqOn_of_forall_fantappiePairing_fundamentalSolution_eq hΩ hf₁ hf₂ fun a ha φ hφ => by
    have hE := isFantappieIndicatrix_fundamentalSolution_sub hn (mem_singleton a)
    rw [← h₁ {a} isCompact_singleton (singleton_subset_iff.2 ha) _ hE φ hφ,
      h₂ {a} isCompact_singleton (singleton_subset_iff.2 ha) _ hE φ hφ]

/-! ## Theorem 23.3: the two estimates -/

/-- **`I` is continuous** [BDS82, 23.3, pp. 183–184], the estimate behind it: for `K ⊆ Ω`
compact, `φ ∈ Φ(K)` equal to `1` on the open `V`, there is `C ≥ 0`, depending on `φ` only, with
`|⟨𝕋_f, u⟩| ≤ C M N` whenever `|u| ≤ M` and `|f| ≤ N` on the compact `supp φ ∖ V`. So on a set of
indicatrices bounded by `M` there, `p_B(I(f)) ≤ C M p_{supp φ ∖ V}(f)`; here
`C = ‖B‖² ∫ |D φ|`, `B` the Clifford product in coordinates. -/
theorem exists_norm_fantappiePairing_le_mul_mul {K Ω V : Set 𝕏} (hK : IsCompact K)
    (hΩ : IsOpen Ω) (hV : IsOpen V) {φ : 𝕏 → ℝ} (hφ : φ ∈ fantappieCutoffs K Ω)
    (hφV : ∀ y ∈ V, φ y = 1) :
    ∃ C, 0 ≤ C ∧ ∀ u : 𝕏 → 𝔸, ContinuousOn (cliffordCoordinates u) Kᶜ → ∀ M, 0 ≤ M →
      (∀ t ∈ tsupport φ, t ∉ V → ‖cliffordCoordinates u t‖ ≤ M) →
      ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → (∀ t ∈ Ω, smoothDirac f t = 0) → ∀ N, 0 ≤ N →
        (∀ t ∈ tsupport φ, t ∉ V → ‖cliffordCoordinates f t‖ ≤ N) →
          ‖fantappiePairing u φ f‖ ≤ C * M * N := by
  set Dφ : 𝕏 → 𝔸 := smoothDirac (fun z => φ z • (1 : 𝔸)) with hDφ
  have hI1 : Integrable (cliffordCoordinates Dφ) := by
    simpa only [one_mul] using integrable_mul_smoothDirac_cutoff hK hΩ
      (u := fun _ => (1 : 𝔸)) continuousOn_const hφ
  refine ⟨‖𝕄‖ * (‖𝕄‖ * ∫ t, ‖cliffordCoordinates Dφ t‖), by positivity,
    fun u hu M hM huM f hf hDf N hN hfN => ?_⟩
  rw [fantappiePairing_eq_integral_mul_smoothDirac_mul hΩ hf hDf hφ.1 hφ.2.2.1]
  have hint := integrable_mul_smoothDirac_cutoff hK hΩ hu hφ
  refine (norm_integral_mul_le hint (fun t ht => mul_smoothDirac_cutoff_eq_zero hV hφV u ht)
    fun t ht => hfN t ht.1 ht.2).trans ?_
  have hle : ∫ t, ‖cliffordCoordinates (fun y => u y * Dφ y) t‖ ≤
      ‖𝕄‖ * M * ∫ t, ‖cliffordCoordinates Dφ t‖ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun t => norm_nonneg _)
      (hI1.norm.const_mul _) (Eventually.of_forall fun t => ?_)
    dsimp only
    by_cases ht : t ∈ tsupport φ \ V
    · rw [cliffordCoordinates_mul_eq]
      refine ((𝕄).le_opNorm₂ _ _).trans ?_
      gcongr
      exact huM t ht.1 ht.2
    · rw [cliffordCoordinates_apply, mul_smoothDirac_cutoff_eq_zero hV hφV u ht, map_zero,
        norm_zero]
      positivity
  calc (‖𝕄‖ * ∫ t, ‖cliffordCoordinates (fun y => u y * Dφ y) t‖) * N
      ≤ (‖𝕄‖ * (‖𝕄‖ * M * ∫ t, ‖cliffordCoordinates Dφ t‖)) * N := by gcongr
    _ = ‖𝕄‖ * (‖𝕄‖ * ∫ t, ‖cliffordCoordinates Dφ t‖) * M * N := by ring

/-- **`I⁻¹` is continuous** [BDS82, 23.3, p. 184], the estimate behind it: for `K ⊆ Ω` compact,
the indicatrices `B_K = {E(a − ·) : a ∈ K}` form a bounded set — bounded on every compact `Q`
off `K` — and `p_K(f) = sup_{u ∈ B_K} |⟨𝕋_f, u⟩|`: `f(a) = ⟨𝕋_f, E(a − ·)⟩` for `a ∈ K` and
`φ ∈ Φ(K)` [BDS82, 22.7, p. 173]. So `p_K(I⁻¹(𝕋_f)) ≤ p_{B_K}(𝕋_f)`, the source's
`p_{K_j}(I⁻¹(𝕋_f)) ≤ C p_{J(B*)}(𝕋_f)` with `C = 1` and an explicit bounded set. -/
theorem forall_norm_fundamentalSolution_sub_le_and_eq_fantappiePairing {K Ω : Set 𝕏}
    (hK : IsCompact K) (hΩ : IsOpen Ω) :
    (∀ Q : Set 𝕏, IsCompact Q → Disjoint K Q → ∃ M, ∀ a ∈ K, ∀ t ∈ Q,
      ‖cliffordCoordinates (fun t => fundamentalSolution (n + 1) (a - t)) t‖ ≤ M) ∧
    ∀ f : 𝕏 → 𝔸, CliffordContDiffOn 1 f Ω → ∀ φ ∈ fantappieCutoffs K Ω, ∀ a ∈ K,
      cliffordCoordinates f a =
        fantappiePairing (fun t => fundamentalSolution (n + 1) (a - t)) φ f := by
  refine ⟨fun Q hQ hKQ => ?_, fun f hf φ hφ a ha =>
    cliffordCoordinates_eq_fantappiePairing_fundamentalSolution hΩ hf hφ ha⟩
  have hc : ContinuousOn (fun p : 𝕏 × 𝕏 => 𝒢 (p.1 - p.2)) (K ×ˢ Q) := fun p hp =>
    ((contDiffAt_cliffordCoordinates_fundamentalSolution (sub_ne_zero.2
      (hKQ.ne_of_mem hp.1 hp.2))).continuousAt.comp (f := fun q : 𝕏 × 𝕏 => q.1 - q.2)
        (continuous_fst.sub continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (hK.prod hQ).exists_bound_of_continuousOn hc
  exact ⟨M, fun a ha t ht => by simpa [cliffordCoordinates_apply] using hM (a, t) ⟨ha, ht⟩⟩

end CliffordAnalysis
