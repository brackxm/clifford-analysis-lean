/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphereAnalyticFunctionalsRepresentation
public import CliffordAnalysis.FunctionTheory.LaurentKernelEstimate
public import CliffordAnalysis.AnalyticFunctional.SphericalKernelGegenbauer

/-!
# The Laurent decomposition of the Cauchy transform of an analytic functional on the sphere

[BDS82, 28.6, (28.2), p. 217]: for a left analytic functional `T` on `S^m`,
`T̂ = ∑ₖ χ_{ℝ^{m+1} ∖ B̄(0,1)} Q_k T̂ − ∑ₖ χ_{B(0,1)} (−P_k T̂)`, with
`−P_k T̂(x) = ω_{m+1}⁻¹ C(k+m−1, k+1) ⟨T_ω, K_{k,m+1,ω}(x)⟩` and
`Q_k T̂(x) = ω_{m+1}⁻¹ C(k+m−1, k+1) ⟨T_ω, K_{k,m+1,x}(ω)/|x|^{m+k}⟩`. Here, in the model
`ℝ^{n+1}` with `Cl_{0,n+1}`, for the functionals of `AnalyticFunctional/SphereAnalyticFunctionals.lean`:

* `IsSphereAnalyticFunctional.map_finset_sum`, `IsSphereAnalyticFunctional.map_smul_germ` — `T` on
  finite sums of germs and real multiples;
* `IsSphereAnalyticFunctional.hasSum_of_norm_le_geometric` — **a series of germs with a uniform
  geometric bound on the annulus passes through `T`**: the partial sums converge uniformly on the
  compact set bounding `T`;
* `isSphereGerm_of_smoothRightMonogenicOnNhd`, `laurentKernelInner`,
  `smoothRightMonogenicOnNhd_laurentKernelInner` — the kernels `qₖ(x, ·)` and `qₖ(·, x)` as germs;
* `IsSphereAnalyticFunctional.hasSum_sphereCauchyTransform_of_lt_one` — **the inner part**: for
  `|x| < 1`, `T̂(x) = ∑ₖ σ⁻¹ ⟨T, qₖ(x, ·)⟩`, the `k`-th term an inner spherical monogenic of order
  `k` in `x` (`P_k T̂`), from the Taylor expansion `E(x − ω) = ∑ₖ σ⁻¹ qₖ(x, ω)`, `|x| < |ω|`
  (`hasSum_fundamentalSolution_sub_laurentKernel`) and the bound
  `|qₖ(x, ω)| ≤ C (|x|/(θ|ω|))ᵏ |ω|^{−n}` (`exists_norm_laurentKernel_le_of_two_le`);
* `IsSphereAnalyticFunctional.hasSum_sphereCauchyTransform_of_one_lt` — **the outer part**: for
  `|x| > 1`, `T̂(x) = ∑ₖ −σ⁻¹ ⟨T, qₖ(·, x)⟩`, from the Laurent expansion at infinity
  (`hasSum_fundamentalSolution_sub_laurentKernel_outer`);
* `IsSphereAnalyticFunctional.hasSum_sphereCauchyTransform_of_one_lt_cauchyKernelK` — the outer
  part with the source's kernels, `m = n ≥ 2`:
  `Q_k T̂(x) = σ⁻¹ C(k+m−1, k+1) |x|^{−(m+k)} ⟨T_ω, K_{k,m+1,x}(ω)⟩` (`cauchyKernelK`, through
  `laurentKernel_eq_cauchyKernelK`).

## Deviations from the source

The functional acts on germs (`IsSphereAnalyticFunctional`), so the inner kernel is the germ
`ω ↦ qₖ(x, ω) = −C(k+m−1, k+1) |ω|^{−(m+k)} K_{k,m+1,ω}(x)`, which on `S^m` is the source's
`−C(k+m−1, k+1) K_{k,m+1,ω}(x)`; the inner part is stated with `qₖ`, not rewritten through
`cauchyKernelK`. The normalization `σ = ω_{m+1}` is the area of `S^n` and `E` the library's
`fundamentalSolution`. The convergence is that of a series in `ℭ` at each point; the source's
characteristic functions express the two regions.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝕏" => EuclideanPoint (n + 1)
local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "ℭ" => EuclideanCliffordCoordinates (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- `T` on a finite sum of germs. -/
theorem IsSphereAnalyticFunctional.map_finset_sum {T : (𝕏 → 𝔸) → ℭ}
    (hT : IsSphereAnalyticFunctional T) {ε : ℝ} (hε : 0 < ε) {g : ℕ → 𝕏 → 𝔸}
    (hg : ∀ k, IsSphereGerm ε (g k)) (N : ℕ) :
    T (fun ω => ∑ k ∈ Finset.range N, g k ω) = ∑ k ∈ Finset.range N, T (g k) ∧
      IsSphereGerm ε (fun ω => ∑ k ∈ Finset.range N, g k ω) := by
  induction N with
  | zero =>
    have h0 : IsSphereGerm ε (fun _ : 𝕏 => (0 : 𝔸)) := by
      have := (hg 0).const_mul 0
      simpa using this
    refine ⟨?_, by simpa using h0⟩
    have := hT.map_mul_left ε hε _ (hg 0) 0
    simp only [zero_mul, map_zero, zero_apply] at this
    simpa using this
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ⟨by rw [hT.map_add ε hε _ _ ih.2 (hg N), ih.1], ih.2.add (hg N)⟩

/-- **A series of germs with a uniform geometric bound passes through `T`**: if germs `gₖ` of
width `ε` satisfy `|gₖ| ≤ M rᵏ` on the annulus, `r < 1`, and `∑ₖ gₖ = G` pointwise there, then
`∑ₖ ⟨T, gₖ⟩ = ⟨T, G⟩`. -/
theorem IsSphereAnalyticFunctional.hasSum_of_norm_le_geometric {T : (𝕏 → 𝔸) → ℭ}
    (hT : IsSphereAnalyticFunctional T) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {g : ℕ → 𝕏 → 𝔸}
    (hg : ∀ k, IsSphereGerm ε (g k)) {G : 𝕏 → 𝔸} (hG : IsSphereGerm ε G) {M r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hbd : ∀ k, ∀ ω ∈ sphereAnnulus n ε, ‖cliffordCoordinates (g k) ω‖ ≤ M * r ^ k)
    (hsum : ∀ ω ∈ sphereAnnulus n ε,
      HasSum (fun k => cliffordCoordinates (g k) ω) (cliffordCoordinates G ω)) :
    HasSum (fun k => T (g k)) (T G) := by
  obtain ⟨Q, -, hQA, C, hC0, hC⟩ := hT.bound ε hε hε1
  have hTg : ∀ k, ‖T (g k)‖ ≤ C * M * r ^ k := fun k => by
    rw [mul_assoc]
    exact hC _ (hg k) _ fun ω hω => hbd k ω (hQA hω)
  have hsumm : Summable fun k => ‖T (g k)‖ :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hTg
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (C * M))
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsumm]
  -- the tails on the annulus
  have htail : ∀ N, ∀ ω ∈ sphereAnnulus n ε,
      ‖cliffordCoordinates G ω - ∑ k ∈ Finset.range N, cliffordCoordinates (g k) ω‖ ≤
        M * r ^ N * (1 - r)⁻¹ := by
    intro N ω hω
    have h1 := (hasSum_nat_add_iff' N).2 (hsum ω hω)
    refine h1.norm_le_of_bounded ((hasSum_geometric_of_lt_one hr0 hr1).mul_left (M * r ^ N))
      fun k => ?_
    calc _ ≤ M * r ^ (k + N) := hbd (k + N) ω hω
      _ = M * r ^ N * r ^ k := by ring
  have hlim : Tendsto (fun N : ℕ => C * (M * r ^ N * (1 - r)⁻¹)) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (C * M * (1 - r)⁻¹)
    rw [mul_zero] at this
    refine this.congr fun N => ?_
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_) hlim
  obtain ⟨hTS, hSg⟩ := hT.map_finset_sum hε hg N
  rw [← hTS, norm_sub_rev, ← hT.map_sub_germ hε hG hSg]
  refine hC _ ?_ _ fun ω hω => ?_
  · have e : (fun y => G y - ∑ k ∈ Finset.range N, g k y) =
        fun y => G y + (-1 : 𝔸) * ∑ k ∈ Finset.range N, g k y := by
      funext y; rw [neg_one_mul, sub_eq_add_neg]
    rw [e]; exact hG.add (hSg.const_mul _)
  · have := htail N ω (hQA hω)
    simpa [cliffordCoordinates_apply, map_sub, map_sum] using this

/-- A function right monogenic off the origin is a germ of every width `ε < 1`. -/
theorem isSphereGerm_of_smoothRightMonogenicOnNhd {ε : ℝ} (hε1 : ε < 1) {φ : 𝕏 → 𝔸}
    (hφ : SmoothRightMonogenicOnNhd φ {0}ᶜ) : IsSphereGerm ε φ := by
  have hsub : sphereAnnulus n ε ⊆ {0}ᶜ := fun y hy h0 => by
    rw [mem_singleton_iff] at h0
    have := hy.1
    rw [h0, show euclideanNorm (0 : 𝕏) = 0 by simp [euclideanNorm, euclideanNormSq]] at this
    linarith
  obtain ⟨h1, h2⟩ := SmoothRightMonogenicOnNhd.cliffordContDiffOn_eqOn
    (isOpen_sphereAnnulus (n := n) ε) fun y hy => hφ y (hsub hy)
  exact ⟨h1, fun t ht => h2 ht⟩

/-- **The inner part of (28.2)** [BDS82, 28.6, (28.2), p. 217]: for `n + 1 ≥ 2` and `|x| < 1`,
`T̂(x) = ∑ₖ σ⁻¹ ⟨T, qₖ(x, ·)⟩`, `qₖ(x, ·)` the Laurent kernels (`laurentKernelFun`), the `k`-th
term an inner spherical monogenic of order `k` in `x` (the source's `P_k T̂`). -/
theorem IsSphereAnalyticFunctional.hasSum_sphereCauchyTransform_of_lt_one (hn : 2 ≤ n + 1)
    {T : (𝕏 → 𝔸) → ℭ} (hT : IsSphereAnalyticFunctional T) {x : 𝕏} (hx : euclideanNorm x < 1) :
    HasSum (fun k => ((sphereMeasure (n + 1)).real univ)⁻¹ •
        T (laurentKernelFun (n + 1) k ((𝔢).symm x)))
      (cliffordCoordinates (sphereCauchyTransform T) x) := by
  set σ := (sphereMeasure (n + 1)).real univ with hσdef
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  set u := (𝔢).symm x with hudef
  have hu : ‖u‖ = euclideanNorm x := norm_euclideanSpaceEquiv_symm x
  have hx0 : 0 ≤ euclideanNorm x := euclideanNorm_nonneg x
  set ε := (1 - euclideanNorm x) / 2 with hεdef
  have hε : 0 < ε := by rw [hεdef]; linarith
  have hε1 : ε < 1 := by rw [hεdef]; linarith
  set ρ₀ := 1 - ε with hρ₀def
  have hρ₀ : 0 < ρ₀ := by rw [hρ₀def]; linarith
  have huρ : ‖u‖ < ρ₀ := by rw [hu, hρ₀def, hεdef]; linarith
  -- the germs
  set g : ℕ → 𝕏 → 𝔸 := fun k ω => algebraMap ℝ 𝔸 σ⁻¹ * laurentKernelFun (n + 1) k u ω
    with hgdef
  have hL : ∀ k, IsSphereGerm ε (laurentKernelFun (n + 1) k u) := fun k =>
    isSphereGerm_of_smoothRightMonogenicOnNhd hε1
      (laurentKernelFun_smoothRightMonogenicOnNhd hn k u)
  have hg : ∀ k, IsSphereGerm ε (g k) := fun k => (hL k).const_mul _
  have hTg : ∀ k, T (g k) = σ⁻¹ • T (laurentKernelFun (n + 1) k u) := fun k => by
    rw [hgdef, hT.map_mul_left ε hε _ (hL k), cliffordMulCoord_algebraMap]
  have hxA : x ∉ sphereAnnulus n ε := fun h => by
    have := h.1; rw [hεdef] at this; linarith
  have hG := isSphereGerm_fundamentalSolution_sub (n := n) hxA
  -- the bound
  set θ := (‖u‖ / ρ₀ + 1) / 2 with hθdef
  have hur : ‖u‖ / ρ₀ < 1 := by rw [div_lt_one hρ₀]; exact huρ
  have hθ0 : 0 < θ := by rw [hθdef]; have := div_nonneg (norm_nonneg u) hρ₀.le; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  obtain ⟨Cq, hCq0, hCq⟩ := exists_norm_laurentKernel_le_of_two_le hn hθ0 hθ1
  set r := ‖u‖ / (θ * ρ₀) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one (by positivity)]
    have : ‖u‖ / ρ₀ < θ := by rw [hθdef]; linarith
    rwa [div_lt_iff₀ hρ₀] at this
  have hcoord : ∀ k, ∀ ω ∈ sphereAnnulus n ε, cliffordCoordinates (g k) ω =
      σ⁻¹ • laurentKernel (n + 1) k u ((𝔢).symm ω) := by
    intro k ω hω
    have hω0 : ω ≠ 0 := fun h => by
      have := hω.1
      rw [h, show euclideanNorm (0 : 𝕏) = 0 by simp [euclideanNorm, euclideanNormSq]] at this
      linarith
    simp [hgdef, laurentKernelFun, hω0, cliffordCoordinates_apply, Algebra.algebraMap_eq_smul_one]
  have hbd : ∀ k, ∀ ω ∈ sphereAnnulus n ε, ‖cliffordCoordinates (g k) ω‖ ≤
      (σ⁻¹ * Cq * ρ₀ ^ (1 - ((n + 1 : ℕ) : ℝ))) * r ^ k := by
    intro k ω hω
    have hωn : ‖(𝔢).symm ω‖ = euclideanNorm ω := norm_euclideanSpaceEquiv_symm ω
    have hωρ : ρ₀ ≤ euclideanNorm ω := by have := hω.1; rw [hρ₀def]; linarith
    have hω0 : (𝔢).symm ω ≠ 0 := fun h => by
      rw [← norm_eq_zero, hωn] at h; linarith
    rw [hcoord k ω hω, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hσ.le)]
    have h1 := hCq k u ((𝔢).symm ω) hω0
    rw [hωn] at h1
    have h2 : (‖u‖ / (θ * euclideanNorm ω)) ^ k ≤ r ^ k := by
      have hωpos : 0 < euclideanNorm ω := lt_of_lt_of_le hρ₀ hωρ
      refine pow_le_pow_left₀ (div_nonneg (norm_nonneg u) (by positivity)) ?_ k
      rw [hrdef]
      exact div_le_div_of_nonneg_left (norm_nonneg u) (by positivity)
        (mul_le_mul_of_nonneg_left hωρ hθ0.le)
    have h3 : euclideanNorm ω ^ (1 - ((n + 1 : ℕ) : ℝ)) ≤ ρ₀ ^ (1 - ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hρ₀ hωρ (by push_cast; linarith)
    calc σ⁻¹ * ‖laurentKernel (n + 1) k u ((𝔢).symm ω)‖
        ≤ σ⁻¹ * (Cq * (‖u‖ / (θ * euclideanNorm ω)) ^ k *
            euclideanNorm ω ^ (1 - ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hσ.le)
      _ ≤ σ⁻¹ * (Cq * r ^ k * ρ₀ ^ (1 - ((n + 1 : ℕ) : ℝ))) := by
          have h4 : 0 ≤ euclideanNorm ω ^ (1 - ((n + 1 : ℕ) : ℝ)) :=
            Real.rpow_nonneg (euclideanNorm_nonneg ω) _
          gcongr
      _ = σ⁻¹ * Cq * ρ₀ ^ (1 - ((n + 1 : ℕ) : ℝ)) * r ^ k := by ring
  -- the pointwise expansion
  have hsum : ∀ ω ∈ sphereAnnulus n ε, HasSum (fun k => cliffordCoordinates (g k) ω)
      (cliffordCoordinates (fun t => fundamentalSolution (n + 1) (x - t)) ω) := by
    intro ω hω
    have hxω : euclideanNorm x < euclideanNorm ω := by have := hω.1; rw [hεdef] at this; linarith
    have h := (hasSum_fundamentalSolution_sub_laurentKernel (n := n + 1) hn hxω).1.neg
    have e1 : cliffordCoordinates (fun t => fundamentalSolution (n + 1) (x - t)) ω =
        -𝔈 (fundamentalSolution (n + 1) (ω - x)) := by
      rw [cliffordCoordinates_apply, fundamentalSolution_sub_comm, map_neg]
    rw [e1]
    refine h.congr_fun fun k => ?_
    rw [hcoord k ω hω, neg_smul, neg_neg]
  have := hT.hasSum_of_norm_le_geometric hε hε1.le hg hG hr0 hr1 hbd hsum
  have hTG : T (fun t => fundamentalSolution (n + 1) (x - t)) =
      cliffordCoordinates (sphereCauchyTransform T) x := by
    simp [sphereCauchyTransform, cliffordCoordinates_apply]
  rw [← hTG]
  exact this.congr_fun fun k => (hTg k).symm

/-- `ω ↦ qₖ(ω, u)`, as a Clifford-valued function. -/
def laurentKernelInner (k : ℕ) (u : EuclideanSpace ℝ (Fin (n + 1))) (ω : 𝕏) : 𝔸 :=
  (𝔈).symm (laurentKernel (n + 1) k ((𝔢).symm ω) u)

/-- `ω ↦ qₖ(ω, u)` is right monogenic everywhere, `u ≠ 0`: it is an inner spherical monogenic
invariant under reversion (`laurentKernel_smoothRightMonogenic`). -/
theorem smoothRightMonogenicOnNhd_laurentKernelInner (hn : 2 ≤ n + 1) (k : ℕ)
    {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ≠ 0) :
    SmoothRightMonogenicOnNhd (laurentKernelInner k u) Set.univ := by
  obtain ⟨Q, -, hQu, -, hQr⟩ := laurentKernel_smoothRightMonogenic hn hu k
  have he : laurentKernelInner k u = cliffordPolynomialRealize (n + 1) Q := by
    funext ω
    apply (𝔈).injective
    rw [laurentKernelInner, LinearEquiv.apply_symm_apply, hQu]
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [he]
  exact hQr

/-- **The outer part of (28.2)** [BDS82, 28.6, (28.2), p. 217]: for `n + 1 ≥ 2` and `|x| > 1`,
`T̂(x) = ∑ₖ −σ⁻¹ ⟨T, qₖ(·, x)⟩`, the `k`-th term an outer spherical monogenic of order `k` in `x`
(the source's `Q_k T̂`). -/
theorem IsSphereAnalyticFunctional.hasSum_sphereCauchyTransform_of_one_lt (hn : 2 ≤ n + 1)
    {T : (𝕏 → 𝔸) → ℭ} (hT : IsSphereAnalyticFunctional T) {x : 𝕏} (hx : 1 < euclideanNorm x) :
    HasSum (fun k => (-((sphereMeasure (n + 1)).real univ)⁻¹) •
        T (laurentKernelInner k ((𝔢).symm x)))
      (cliffordCoordinates (sphereCauchyTransform T) x) := by
  set σ := (sphereMeasure (n + 1)).real univ with hσdef
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  set u := (𝔢).symm x with hudef
  have hu : ‖u‖ = euclideanNorm x := norm_euclideanSpaceEquiv_symm x
  have hu0 : u ≠ 0 := fun h => by rw [h, norm_zero] at hu; linarith
  set ε := min ((euclideanNorm x - 1) / 2) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hεx : 1 + ε < euclideanNorm x := by
    have := min_le_left ((euclideanNorm x - 1) / 2) (1 / 2); rw [← hεdef] at this; linarith
  set ρ₁ := 1 + ε with hρ₁def
  have hρ₁ : 0 < ρ₁ := by rw [hρ₁def]; linarith
  -- the germs
  set g : ℕ → 𝕏 → 𝔸 := fun k ω => algebraMap ℝ 𝔸 (-σ⁻¹) * laurentKernelInner k u ω with hgdef
  have hL : ∀ k, IsSphereGerm ε (laurentKernelInner k u) := fun k =>
    isSphereGerm_of_smoothRightMonogenicOnNhd hε1 fun y _ =>
      smoothRightMonogenicOnNhd_laurentKernelInner hn k hu0 y (mem_univ y)
  have hg : ∀ k, IsSphereGerm ε (g k) := fun k => (hL k).const_mul _
  have hTg : ∀ k, T (g k) = (-σ⁻¹) • T (laurentKernelInner k u) := fun k => by
    rw [hgdef, hT.map_mul_left ε hε _ (hL k), cliffordMulCoord_algebraMap]
  have hxA : x ∉ sphereAnnulus n ε := fun h => by have := h.2; linarith
  have hG := isSphereGerm_fundamentalSolution_sub (n := n) hxA
  -- the bound
  have hxpos : 0 < euclideanNorm x := by linarith
  set θ := (ρ₁ / euclideanNorm x + 1) / 2 with hθdef
  have hρx : ρ₁ / euclideanNorm x < 1 := by rw [div_lt_one hxpos]; exact hεx
  have hθ0 : 0 < θ := by rw [hθdef]; have := div_pos hρ₁ hxpos; linarith
  have hθ1 : θ < 1 := by rw [hθdef]; linarith
  obtain ⟨Cq, hCq0, hCq⟩ := exists_norm_laurentKernel_le_of_two_le hn hθ0 hθ1
  set r := ρ₁ / (θ * euclideanNorm x) with hrdef
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hrdef, div_lt_one (by positivity)]
    have : ρ₁ / euclideanNorm x < θ := by rw [hθdef]; linarith
    rwa [div_lt_iff₀ hxpos] at this
  have hcoord : ∀ k, ∀ ω : 𝕏, cliffordCoordinates (g k) ω =
      (-σ⁻¹) • laurentKernel (n + 1) k ((𝔢).symm ω) u := by
    intro k ω
    simp [hgdef, laurentKernelInner, cliffordCoordinates_apply, Algebra.algebraMap_eq_smul_one]
  have hbd : ∀ k, ∀ ω ∈ sphereAnnulus n ε, ‖cliffordCoordinates (g k) ω‖ ≤
      (σ⁻¹ * Cq * euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ))) * r ^ k := by
    intro k ω hω
    have hωn : ‖(𝔢).symm ω‖ = euclideanNorm ω := norm_euclideanSpaceEquiv_symm ω
    have hωρ : euclideanNorm ω ≤ ρ₁ := by have := hω.2; rw [hρ₁def]; linarith
    rw [hcoord k ω, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hσ.le)]
    have h1 := hCq k ((𝔢).symm ω) u hu0
    rw [hωn, hu] at h1
    have h2 : (euclideanNorm ω / (θ * euclideanNorm x)) ^ k ≤ r ^ k := by
      refine pow_le_pow_left₀ (div_nonneg (euclideanNorm_nonneg ω) (by positivity)) ?_ k
      rw [hrdef]
      exact div_le_div_of_nonneg_right hωρ (by positivity)
    have h4 : 0 ≤ euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ)) :=
      Real.rpow_nonneg (euclideanNorm_nonneg x) _
    calc σ⁻¹ * ‖laurentKernel (n + 1) k ((𝔢).symm ω) u‖
        ≤ σ⁻¹ * (Cq * (euclideanNorm ω / (θ * euclideanNorm x)) ^ k *
            euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hσ.le)
      _ ≤ σ⁻¹ * (Cq * r ^ k * euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ))) := by
          gcongr
      _ = σ⁻¹ * Cq * euclideanNorm x ^ (1 - ((n + 1 : ℕ) : ℝ)) * r ^ k := by ring
  -- the pointwise expansion
  have hsum : ∀ ω ∈ sphereAnnulus n ε, HasSum (fun k => cliffordCoordinates (g k) ω)
      (cliffordCoordinates (fun t => fundamentalSolution (n + 1) (x - t)) ω) := by
    intro ω hω
    have hωx : euclideanNorm ω < euclideanNorm x := by have := hω.2; linarith
    have h := (hasSum_fundamentalSolution_sub_laurentKernel_outer (n := n + 1) hn hωx).1.neg
    have e1 : cliffordCoordinates (fun t => fundamentalSolution (n + 1) (x - t)) ω =
        -𝔈 (fundamentalSolution (n + 1) (ω - x)) := by
      rw [cliffordCoordinates_apply, fundamentalSolution_sub_comm, map_neg]
    rw [e1]
    refine h.congr_fun fun k => ?_
    rw [hcoord k ω, neg_smul]
  have := hT.hasSum_of_norm_le_geometric hε hε1.le hg hG hr0 hr1 hbd hsum
  have hTG : T (fun t => fundamentalSolution (n + 1) (x - t)) =
      cliffordCoordinates (sphereCauchyTransform T) x := by
    simp [sphereCauchyTransform, cliffordCoordinates_apply]
  rw [← hTG]
  exact this.congr_fun fun k => (hTg k).symm


/-- `T (c φ) = c T φ` for real `c`. -/
theorem IsSphereAnalyticFunctional.map_smul_germ {T : (𝕏 → 𝔸) → ℭ}
    (hT : IsSphereAnalyticFunctional T) {ε : ℝ} (hε : 0 < ε) {φ : 𝕏 → 𝔸} (hφ : IsSphereGerm ε φ)
    (c : ℝ) : T (fun ω => c • φ ω) = c • T φ := by
  have e : (fun ω => c • φ ω) = fun ω => algebraMap ℝ 𝔸 c * φ ω := by
    funext ω; rw [Algebra.smul_def]
  rw [e, hT.map_mul_left ε hε φ hφ, cliffordMulCoord_algebraMap]

/-- **The outer part of (28.2) with the source's kernels** [BDS82, 28.6, (28.2), p. 217],
`m = n ≥ 2`: for `|x| > 1`, `T̂(x) = ∑ₖ Q_k T̂(x)`,
`Q_k T̂(x) = σ⁻¹ C(k+m−1, k+1) ⟨T_ω, K_{k,m+1,x}(ω)/|x|^{m+k}⟩` (`cauchyKernelK`). -/
theorem IsSphereAnalyticFunctional.hasSum_sphereCauchyTransform_of_one_lt_cauchyKernelK
    (hn : 2 ≤ n) {T : (𝕏 → 𝔸) → ℭ} (hT : IsSphereAnalyticFunctional T) {x : 𝕏}
    (hx : 1 < euclideanNorm x) :
    HasSum (fun k => (((sphereMeasure (n + 1)).real univ)⁻¹ * ((k + n - 1).choose (k + 1) : ℝ) *
        (euclideanNorm x ^ (n + k))⁻¹) • T (fun ω => cauchyKernelK n k x ω))
      (cliffordCoordinates (sphereCauchyTransform T) x) := by
  have h := hT.hasSum_sphereCauchyTransform_of_one_lt (by omega) hx
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0, show euclideanNorm (0 : 𝕏) = 0 by simp [euclideanNorm, euclideanNormSq]] at hx
    linarith
  have hxpos : 0 < euclideanNorm x := by linarith
  refine h.congr_fun fun k => ?_
  set b : ℝ := ((k + n - 1).choose (k + 1) : ℝ) with hbdef
  have hb : b ≠ 0 := by
    rw [hbdef]; exact_mod_cast (Nat.choose_pos (by omega)).ne'
  set c : ℝ := -(b * (euclideanNorm x ^ (n + k))⁻¹) with hcdef
  have hc : c ≠ 0 := by rw [hcdef]; exact neg_ne_zero.2 (mul_ne_zero hb (by positivity))
  have hLK : laurentKernelInner k ((𝔢).symm x) = fun ω => c • cauchyKernelK n k x ω := by
    funext ω
    apply (𝔈).injective
    rw [laurentKernelInner, LinearEquiv.apply_symm_apply,
      laurentKernel_eq_cauchyKernelK hn hx0 k ω, map_smul]
  -- `K_{k,x}` is a germ of any width `< 1`
  have hK : IsSphereGerm (1 / 2) (fun ω => cauchyKernelK n k x ω) := by
    have hL : IsSphereGerm (1 / 2) (laurentKernelInner k ((𝔢).symm x)) :=
      isSphereGerm_of_smoothRightMonogenicOnNhd (by norm_num) fun y _ =>
        smoothRightMonogenicOnNhd_laurentKernelInner (by omega) k
          (fun h => by
            have := norm_euclideanSpaceEquiv_symm x
            rw [h, norm_zero] at this; linarith) y (mem_univ y)
    have e : (fun ω => cauchyKernelK n k x ω) =
        fun ω => algebraMap ℝ 𝔸 c⁻¹ * laurentKernelInner k ((𝔢).symm x) ω := by
      funext ω
      rw [hLK, ← Algebra.smul_def, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e]; exact hL.const_mul _
  rw [hLK, hT.map_smul_germ (by norm_num) hK, smul_smul, hcdef]
  congr 1
  ring

end CliffordAnalysis
