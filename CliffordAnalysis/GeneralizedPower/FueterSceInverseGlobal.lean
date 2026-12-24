/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.FueterSceInverse
public import CliffordAnalysis.GeneralizedPower.InverseFueterKernel
public import ClassicalAnalysis.Calculus.SimplyConnectedPrimitive
public import ClassicalAnalysis.Calculus.ArctanBranches
public import ClassicalAnalysis.Topology.HalfAnnulus
public import CliffordAnalysis.GeneralizedPower.FueterSceAppellSeries

/-!
# The inverse Fueter–Sce theorem on general axially symmetric slice domains

For odd `n = 2m + 1` and an axially symmetric slice domain `Ω_D` (`D ⊆ ℂ` open, connected,
symmetric under conjugation, meeting `ℝ`), the Fueter–Sce map `τₙ = Δᵐ : SM(Ω_D) → AM(Ω_D)` is
**onto whenever `D⁺ = D ∩ {Im z > 0}` is simply connected, and not onto on `D = ℂ ∖ {±i}`**:

* `inverseVekuaSolvable_of_isSimplyConnected` — the plane part: for `m ≥ 1` and `D⁺` simply
  connected, every `A + ωB` solving the Vekua-type system on `D` has an intrinsic Fueter primitive
  on `D`;
* `exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_isSimplyConnected`,
  `exists_polyFueterSceTau_eq_of_isSimplyConnected`, `exists_polyFueterSceC_eq_of_isSimplyConnected`
  — `τₙ` and the polyanalytic maps `τ_{M+1}`, `C_{M+1}` of [DDG23b, Remark 7.17] are onto on such
  `Ω_D` (all `D` vertically convex towards `ℝ` among them); `exists_polyFueterSceTau_eq_annulus`,
  `exists_polyFueterSceC_eq_annulus` — so on annuli about a real point, which are not;
* `exists_not_smoothCKLaplacian_iterate_eq_of_ne_I` — on `D = ℂ ∖ {±i}`, `m ≥ 1`, the axially
  monogenic `τ(arctan) = Δᵐ S_C[arctan]` is no `Δᵐ f`, `f` slice monogenic: [DDG23b, Remark 7.17]
  as printed fails (`not_forall_exists_polyFueterSceTau_eq`, `not_forall_exists_polyFueterSceC_eq`),
  and, as a by-product, `{Im z > 0} ∖ {i}` is not simply connected
  (`not_isSimplyConnected_ne_I_inter_upper`).

## The argument

Local Fueter primitives exist near every point of `D`: off the axis on discs by [CPSS14,
Theorem 3] (`fueterMap_inverseFueter`), at the axis on discs, intrinsic, by the vertically convex
case. Two of them differ, on a connected open set of the upper half plane, by a real polynomial of
degree `≤ 2m − 1` ([CPSS14, Corollary 1], `fueterMap_eq_iff`). Hence their `2m`-th derivatives glue
to a holomorphic `H` on `D⁺`, and on a simply connected `D⁺` the `2m`-fold primitive of `H`
normalized at one point is a Fueter primitive near that point; the set where it is one is open and
closed in `D⁺` (identity theorem), so it is one on `D⁺`, and near each real point it differs from the
intrinsic local primitive by a real polynomial, hence extends across `ℝ` by reflection. The kernel
being real polynomials, the only obstruction is the period of the primitives about the holes of
`D⁺`: on `ℂ ∖ {±i}` the two branches of `arctan` (`ClassicalAnalysis/Calculus/ArctanBranches.lean`)
are intrinsic local primitives of `1/(1 + z²)` whose difference is `0` on `Re z > 0` and `π` on
`Re z < 0`; `Δᵐ` kills it, so `τ(arctan)` is well defined, but a slice monogenic `f` with
`Δᵐ f = τ(arctan)` would be `S_C[arctan]` plus one polynomial of degree `≤ 2m − 1` on both pieces
([DDG23b, Theorem 4.7]), which on the real axis cannot absorb the jump `π`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex ComplexConjugate Filter Topology Set Metric
open scoped Nat ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Fueter primitives on open sets of the upper half plane -/

section Primitives

variable {m : ℕ} {A B : (Fin 2 → ℝ) → ℝ}

/-- `F` is a Fueter primitive of `A + ωB` on the open set `V` of the upper half plane:
holomorphic on `V` with `Δᵐ S_C[F] = A + ωB` over `V`. -/
private def IsFueterPrimitiveOn (m : ℕ) (A B : (Fin 2 → ℝ) → ℝ) (F : ℂ → ℂ) (V : Set ℂ) :
    Prop :=
  DifferentiableOn ℂ F V ∧
    EqOn (fueterMap (2 * m + 1) 0 F 1)
      (radialAxialMul (2 * m + 1) A B (cliffordPolynomialRealize (2 * m + 1) 1))
      (radialAxialDomain (2 * m + 1) (planeToC ⁻¹' V))

private theorem IsFueterPrimitiveOn.mono {F : ℂ → ℂ} {V W : Set ℂ}
    (h : IsFueterPrimitiveOn m A B F V) (hWV : W ⊆ V) : IsFueterPrimitiveOn m A B F W :=
  ⟨h.1.mono hWV, h.2.mono fun _ hp => hWV hp⟩

private theorem one_ne_zero_cliffordPolynomial : (1 : CliffordPolynomial (2 * m + 1)) ≠ 0 :=
  fun h => by
    have h1 := cliffordPolynomialRealize_one (n := 2 * m + 1) 0
    rw [h, map_zero] at h1
    exact zero_ne_one h1

/-- **The kernel** ([CPSS14, Corollary 1]): two Fueter primitives on a connected open `V` of the
upper half plane differ by a real polynomial of degree `≤ 2m − 1`. -/
private theorem exists_aeval_of_isFueterPrimitiveOn (hm : 1 ≤ m) {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVp : ∀ z ∈ V, 0 < z.im) {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsFueterPrimitiveOn m A B F₁ V) (h₂ : IsFueterPrimitiveOn m A B F₂ V) :
    ∃ p : Polynomial ℝ, p.natDegree ≤ 2 * 0 + (2 * m + 1) - 2 ∧
      EqOn (fun z => F₁ z - F₂ z) (fun z => Polynomial.aeval z p) V :=
  (fueterMap_eq_iff one_mem_homogeneousMonogenicSubmodule one_ne_zero_cliffordPolynomial
    (by omega) hV hVc hVp h₁.1 h₂.1).1 (h₁.2.trans h₂.2.symm)

/-- A Fueter primitive plus a real polynomial of degree `≤ 2m − 1` is a Fueter primitive. -/
private theorem IsFueterPrimitiveOn.of_sub_eq (hm : 1 ≤ m) {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVp : ∀ z ∈ V, 0 < z.im) {F₁ F₂ : ℂ → ℂ}
    (h₂ : IsFueterPrimitiveOn m A B F₂ V) (hF₁ : DifferentiableOn ℂ F₁ V) {p : Polynomial ℝ}
    (hp : p.natDegree ≤ 2 * 0 + (2 * m + 1) - 2)
    (h : EqOn (fun z => F₁ z - F₂ z) (fun z => Polynomial.aeval z p) V) :
    IsFueterPrimitiveOn m A B F₁ V :=
  ⟨hF₁, ((fueterMap_eq_iff one_mem_homogeneousMonogenicSubmodule one_ne_zero_cliffordPolynomial
    (by omega) hV hVc hVp hF₁ h₂.1).2 ⟨p, hp, h⟩).trans h₂.2⟩

/-- A function equal to a Fueter primitive on a connected open `V` is one. -/
private theorem IsFueterPrimitiveOn.congr (hm : 1 ≤ m) {V : Set ℂ} (hV : IsOpen V)
    (hVc : IsPreconnected V) (hVp : ∀ z ∈ V, 0 < z.im) {F₁ F₂ : ℂ → ℂ}
    (h₂ : IsFueterPrimitiveOn m A B F₂ V) (h : EqOn F₁ F₂ V) : IsFueterPrimitiveOn m A B F₁ V :=
  h₂.of_sub_eq hm hV hVc hVp (h₂.1.congr h) (p := 0) (by simp) fun z hz => by simp [h hz]

variable {D : Set ℂ}

/-- **Local Fueter primitives off the axis** ([CPSS14, Theorem 3] on a square about `z`): every
point of `D` in the upper half plane has a disc on which `A + ωB` has a Fueter primitive. -/
private theorem exists_isFueterPrimitiveOn_ball (hm : 1 ≤ m) (hD : IsOpen D)
    (hAs : ContDiffOn ℝ ∞ A (planeToC ⁻¹' D)) (hBs : ContDiffOn ℝ ∞ B (planeToC ⁻¹' D))
    (hV : ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
      coordDeriv 0 A t - coordDeriv 1 B t = 2 * (m : ℝ) / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {z : ℂ} (hz : z ∈ D) (hz1 : 0 < z.im) :
    ∃ δ > 0, ball z δ ⊆ D ∩ {w | 0 < w.im} ∧ ∃ F, IsFueterPrimitiveOn m A B F (ball z δ) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD z hz
  set δ := min ε z.im / 4 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδε : 2 * δ < ε := by have := min_le_left ε z.im; linarith
  have hδt : δ < z.im := by have := min_le_right ε z.im; linarith
  set a := z.re - δ
  set b := z.re + δ
  set c := z.im - δ
  set d := z.im + δ
  have hc : 0 < c := by simp only [c]; linarith
  have hRV : closedRect a b c d ⊆ planeToC ⁻¹' D := fun t ht => by
    obtain ⟨h1, h2⟩ := ht
    simp only [mem_Icc, a, b, c, d] at h1 h2
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : |(planeToC t - z).re| ≤ δ := abs_le.2 ⟨by simp [planeToC]; linarith,
      by simp [planeToC]; linarith⟩
    have e2 : |(planeToC t - z).im| ≤ δ := abs_le.2 ⟨by simp [planeToC]; linarith,
      by simp [planeToC]; linarith⟩
    linarith
  have hU := isOpen_preimage_planeToC hD
  have hA1 : ContDiffOn ℝ 1 A (planeToC ⁻¹' D) := hAs.of_le (by simp)
  have hB1 : ContDiffOn ℝ 1 B (planeToC ⁻¹' D) := hBs.of_le (by simp)
  obtain ⟨α, β, hα, hβ, hsys⟩ := exists_inverseFueterCoeff_rect (a := a) (b := b) (c := c)
    (d := d) (by simp only [a, b]; linarith) (by simp only [c, d]; linarith) hRV
    hAs.continuousOn hBs.continuousOn (0 + m)
  obtain ⟨hhol, hFt⟩ := fueterMap_inverseFueter (k := 0) (M := m)
    one_mem_homogeneousMonogenicSubmodule (by omega) hc hU hRV hA1 hB1
    (fun t ht => by
      have ht1 : 0 < t 1 := lt_of_lt_of_le hc ht.2.1
      rw [(hV t (hRV ht) ht1).1]; push_cast; ring)
    (fun t ht => (hV t (hRV ht) (lt_of_lt_of_le hc ht.2.1)).2) hα hβ
    (fun x hx => (hsys x hx).1) (fun x hx => (hsys x hx).2.1) (fun x hx => (hsys x hx).2.2)
  have hsub : ball z δ ⊆ planeSet (openRect a b c d) := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have e1 := (Complex.abs_re_le_norm (w - z)).trans_lt hw
    have e2 := (Complex.abs_im_le_norm (w - z)).trans_lt hw
    rw [sub_re, abs_lt] at e1
    rw [sub_im, abs_lt] at e2
    refine ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioo, a, b, c,
      d] <;> constructor <;> linarith
  have hsub' : planeToC ⁻¹' ball z δ ⊆ openRect a b c d := fun t ht => by
    have := hsub ht
    rwa [← mem_preimage, preimage_planeSet] at this
  refine ⟨δ, hδ0, fun w hw => ⟨hball (ball_subset_ball (by linarith) hw), ?_⟩, _,
    hhol.mono hsub, hFt.mono fun _ hp => hsub' hp⟩
  rw [mem_ball, dist_eq_norm] at hw
  have e2 := (Complex.abs_im_le_norm (w - z)).trans_lt hw
  rw [sub_im, abs_lt] at e2
  show 0 < w.im
  linarith

/-- A disc about a real point is vertically convex towards `ℝ`. -/
private theorem ball_ofReal_vertical (x ε : ℝ) :
    ∀ z ∈ ball (x : ℂ) ε, ∀ s ∈ Icc (0 : ℝ) 1, ((z.re : ℂ) + (s * z.im : ℝ) * I) ∈ ball (x : ℂ) ε := by
  intro z hz s hs
  rw [mem_ball, dist_eq_norm] at hz ⊢
  refine lt_of_le_of_lt ?_ hz
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  have h1 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  simp only [sub_re, add_re, ofReal_re, mul_re, I_re, I_im, ofReal_im, sub_im, add_im, mul_im]
  nlinarith [sq_nonneg z.im]

private theorem conj_mem_ball_ofReal {x ε : ℝ} {z : ℂ} (hz : z ∈ ball (x : ℂ) ε) :
    conj z ∈ ball (x : ℂ) ε := by
  rw [mem_ball, ← Complex.conj_ofReal, Complex.dist_conj_conj]; exact hz

/-- **Local Fueter primitives at the axis** (the vertically convex case on a disc): every real
point of `D` has a disc in `D` with an intrinsic holomorphic `F` that is a Fueter primitive of
`A + ωB` on its upper half. -/
private theorem exists_isFueterPrimitiveOn_ball_ofReal (hD : IsOpen D)
    (hAs : ContDiffOn ℝ ∞ A (planeToC ⁻¹' D)) (hBs : ContDiffOn ℝ ∞ B (planeToC ⁻¹' D))
    (hA : ∀ t, A ![t 0, -t 1] = A t) (hB : ∀ t, B ![t 0, -t 1] = -B t)
    (hV : ∀ t ∈ planeToC ⁻¹' D, 0 < t 1 →
      coordDeriv 0 A t - coordDeriv 1 B t = 2 * (m : ℝ) / t 1 * B t ∧
        coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {x : ℝ} (hx : (x : ℂ) ∈ D) :
    ∃ ε > 0, ball (x : ℂ) ε ⊆ D ∧ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball (x : ℂ) ε) ∧
      (∀ z, F (conj z) = conj (F z)) ∧
        IsFueterPrimitiveOn m A B F (ball (x : ℂ) ε ∩ {w | 0 < w.im}) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hD _ hx
  have hpre : planeToC ⁻¹' ball (x : ℂ) ε ⊆ planeToC ⁻¹' D := fun _ ht => hball ht
  obtain ⟨F, hFd, hFi, hFv⟩ := inverseVekuaSolvable_of_vertical m isOpen_ball
    (convex_ball _ _).isPreconnected (fun z hz => conj_mem_ball_ofReal hz)
    (ball_ofReal_vertical x ε) (mem_ball_self hε) A B (hAs.mono hpre) (hBs.mono hpre) hA hB
    fun t ht ht1 => hV t (hpre ht) ht1
  refine ⟨ε, hε, hball, F, hFd, hFi, hFd.mono inter_subset_left, ?_⟩
  have hΞ : IsOpen (ball (x : ℂ) ε ∩ {w | 0 < w.im}) :=
    isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have h7 := fueterMap_eqOn (k := 0) (M := m) one_mem_homogeneousMonogenicSubmodule hΞ
    (fun z hz => hz.2) (hFd.mono inter_subset_left)
  refine h7.trans (radialAxialMul_congr (fun t ht => ?_) (fun t ht => ?_) _)
  · have h := (hFv t ht.1 (by simpa [planeToC] using ht.2)).1
    rw [zero_add, h]; field_simp
  · have h := (hFv t ht.1 (by simpa [planeToC] using ht.2)).2
    rw [zero_add, h]; field_simp

end Primitives

/-! ## The plane part on domains with simply connected upper half -/

private theorem iteratedDeriv_aeval (p : Polynomial ℝ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => Polynomial.aeval z p) =
      fun z => Polynomial.aeval z (Polynomial.derivative^[k] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [Polynomial.deriv_aeval, Function.iterate_succ_apply']

private theorem analyticOnNhd_aeval (p : Polynomial ℝ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => Polynomial.aeval z p) U :=
  fun z _ => (Polynomial.differentiable_aeval (q := p)).analyticAt z

/-- **The plane part of the inverse Fueter–Sce theorem on domains whose upper half is simply
connected**, weight `m ≥ 1`: for `D` open and symmetric with `D ∩ {Im z > 0}` simply connected,
the plane problem is solvable on `D`. The local Fueter primitives ([CPSS14, Theorem 3]) are unique
up to real polynomials of degree `≤ 2m − 1` ([CPSS14, Corollary 1]), so their `2m`-th derivatives
glue to a holomorphic `H` on `D⁺ = D ∩ {Im z > 0}`; `2m` primitives of `H` on the simply connected
`D⁺` (`exists_hasDerivAt_of_isSimplyConnected`), normalized at one point, give `F⁺` agreeing with a
local Fueter primitive near that point; the set where `F⁺` is a Fueter primitive is open and closed
in `D⁺` (identity theorem and [CPSS14, Corollary 1] again), hence all of it; near each real point
`F⁺` differs from the intrinsic local primitive of the vertically convex case by a real polynomial,
so it extends across `ℝ` by reflection. -/
theorem inverseVekuaSolvable_of_isSimplyConnected {m : ℕ} (hm : 1 ≤ m) {D : Set ℂ}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D)
    (hsc : IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im})) : InverseVekuaSolvable m D := by
  intro A B hAs hBs hA hB hV
  set Dp := D ∩ {z : ℂ | 0 < z.im} with hDp
  have hDpo : IsOpen Dp := hD.inter (isOpen_lt continuous_const continuous_im)
  have hDpc : IsPreconnected Dp := hsc.isPathConnected.isConnected.isPreconnected
  have hpos : ∀ z ∈ Dp, 0 < z.im := fun z hz => hz.2
  -- local Fueter primitives on discs of `D⁺`
  have hloc : ∀ z ∈ Dp, ∃ δ > 0, ball z δ ⊆ Dp ∧ ∃ F, IsFueterPrimitiveOn m A B F (ball z δ) :=
    fun z hz => exists_isFueterPrimitiveOn_ball hm hD hAs hBs hV hz.1 hz.2
  choose! δ hδ hδD F hF using hloc
  have hFa : ∀ z ∈ Dp, AnalyticOnNhd ℂ (F z) (ball z (δ z)) := fun z hz =>
    (hF z hz).1.analyticOnNhd isOpen_ball
  have hinter : ∀ z ∈ Dp, ∀ w ∈ Dp, IsOpen (ball z (δ z) ∩ ball w (δ w)) ∧
      IsPreconnected (ball z (δ z) ∩ ball w (δ w)) ∧
        ∀ u ∈ ball z (δ z) ∩ ball w (δ w), 0 < u.im := fun z hz w _ =>
    ⟨isOpen_ball.inter isOpen_ball, ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected,
      fun u hu => hpos u (hδD z hz hu.1)⟩
  -- the `2m`-th derivatives of the local primitives glue
  set H : ℂ → ℂ := fun w => iteratedDeriv (2 * m) (F w) w with hHdef
  have hHeq : ∀ z ∈ Dp, EqOn H (iteratedDeriv (2 * m) (F z)) (ball z (δ z)) := by
    intro z hz u hu
    have hu' : u ∈ Dp := hδD z hz hu
    obtain ⟨hWo, hWc, hWp⟩ := hinter u hu' z hz
    obtain ⟨p, hp, hpe⟩ := exists_aeval_of_isFueterPrimitiveOn hm hWo hWc hWp
      ((hF u hu').mono inter_subset_left) ((hF z hz).mono inter_subset_right)
    have hev : F u =ᶠ[𝓝 u] fun v => F z v + Polynomial.aeval v p := by
      filter_upwards [hWo.mem_nhds ⟨mem_ball_self (hδ u hu'), hu⟩] with v hv
      have := hpe hv
      simp only at this
      linear_combination this
    show iteratedDeriv (2 * m) (F u) u = iteratedDeriv (2 * m) (F z) u
    rw [(hev.iteratedDeriv (2 * m)).eq_of_nhds,
      iteratedDeriv_fun_add ((hFa z hz u hu).contDiffAt)
        ((analyticOnNhd_aeval p univ u (mem_univ _)).contDiffAt),
      iteratedDeriv_aeval, Polynomial.iterate_derivative_eq_zero (by omega)]
    simp
  have hHd : DifferentiableOn ℂ H Dp := by
    intro z hz
    have hev : H =ᶠ[𝓝 z] iteratedDeriv (2 * m) (F z) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self (hδ z hz))) (hHeq z hz)
    have hd : DifferentiableAt ℂ (iteratedDeriv (2 * m) (F z)) z := by
      rw [iteratedDeriv_eq_iterate]
      exact ((hFa z hz).iterated_deriv (2 * m) z (mem_ball_self (hδ z hz))).differentiableAt
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  -- `2m` primitives of `H`, normalized at `z₀`
  obtain ⟨z₀, hz₀⟩ := hsc.nonempty
  set V₀ := ball z₀ (δ z₀)
  have hV₀ : V₀ ⊆ Dp := hδD z₀ hz₀
  have hz₀V : z₀ ∈ V₀ := mem_ball_self (hδ z₀ hz₀)
  have hF₀a := hFa z₀ hz₀
  have hchain : ∀ k ≤ 2 * m, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G Dp ∧
      EqOn G (deriv^[2 * m - k] (F z₀)) V₀ := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨H, hHd, fun u hu => ?_⟩
      rw [hHeq z₀ hz₀ hu, iteratedDeriv_eq_iterate, Nat.sub_zero]
    | succ k ih =>
      obtain ⟨G, hGd, hGe⟩ := ih (by omega)
      obtain ⟨K, hK⟩ := exists_hasDerivAt_of_isSimplyConnected hDpo hsc hGd
      set j := 2 * m - (k + 1) with hjdef
      have hj : 2 * m - k = j + 1 := by omega
      set c := deriv^[j] (F z₀) z₀
      refine ⟨fun w => K w - K z₀ + c, fun w hw =>
        (((hK w hw).differentiableAt.sub_const _).add_const _).differentiableWithinAt, ?_⟩
      have hdj : ∀ w ∈ V₀, HasDerivAt (deriv^[j] (F z₀)) (deriv^[j + 1] (F z₀) w) w := by
        intro w hw
        rw [Function.iterate_succ_apply']
        exact ((hF₀a.iterated_deriv j) w hw).differentiableAt.hasDerivAt
      have hd : DifferentiableOn ℂ (fun w => K w - K z₀ + c - deriv^[j] (F z₀) w) V₀ :=
        fun w hw => ((((hK w (hV₀ hw)).differentiableAt.sub_const _).add_const _).sub
          (hdj w hw).differentiableAt).differentiableWithinAt
      have hder : EqOn (deriv fun w => K w - K z₀ + c - deriv^[j] (F z₀) w) 0 V₀ := by
        intro w hw
        rw [((((hK w (hV₀ hw)).sub_const (K z₀)).add_const c).fun_sub (hdj w hw)).deriv, hGe hw, hj]
        simp
      intro w hw
      have := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected hd hder hw
        hz₀V
      simp only [sub_self, zero_add, c] at this ⊢
      linear_combination this
  obtain ⟨Fp, hFpd, hFpe⟩ := hchain (2 * m) le_rfl
  rw [Nat.sub_self, Function.iterate_zero] at hFpe
  have hFp0 : IsFueterPrimitiveOn m A B Fp V₀ :=
    (hF z₀ hz₀).congr hm isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => hpos w (hV₀ hw)) hFpe
  -- the set where `F⁺` is a Fueter primitive is open and closed in `D⁺`
  have hkey : ∀ z ∈ Dp, ∀ z' ∈ Dp, ∀ w ∈ ball z (δ z) ∩ ball z' (δ z'),
      IsFueterPrimitiveOn m A B Fp (ball z (δ z)) →
        IsFueterPrimitiveOn m A B Fp (ball z' (δ z')) := by
    intro z hz z' hz' w hw h
    obtain ⟨hWo, hWc, hWp⟩ := hinter z hz z' hz'
    obtain ⟨p, hp, hpe⟩ := exists_aeval_of_isFueterPrimitiveOn hm hWo hWc hWp
      (h.mono inter_subset_left) ((hF z' hz').mono inter_subset_right)
    have hFpd' : DifferentiableOn ℂ Fp (ball z' (δ z')) := hFpd.mono (hδD z' hz')
    have hid : EqOn (fun v => Fp v - F z' v) (fun v => Polynomial.aeval v p) (ball z' (δ z')) :=
      ((hFpd'.analyticOnNhd isOpen_ball).sub (hFa z' hz')).eqOn_of_preconnected_of_eventuallyEq
        (analyticOnNhd_aeval p _) (convex_ball _ _).isPreconnected hw.2
        (Filter.eventually_of_mem (hWo.mem_nhds hw) hpe)
    exact (hF z' hz').of_sub_eq hm isOpen_ball (convex_ball _ _).isPreconnected
      (fun v hv => hpos v (hδD z' hz' hv)) hFpd' hp hid
  set u := {w | ∃ z ∈ Dp, w ∈ ball z (δ z) ∧ IsFueterPrimitiveOn m A B Fp (ball z (δ z))}
  set v := {w | ∃ z ∈ Dp, w ∈ ball z (δ z) ∧ ¬IsFueterPrimitiveOn m A B Fp (ball z (δ z))}
  have hu : IsOpen u := isOpen_iff_forall_mem_open.2 fun w ⟨z, hz, hw, h⟩ =>
    ⟨ball z (δ z), fun w' hw' => ⟨z, hz, hw', h⟩, isOpen_ball, hw⟩
  have hv : IsOpen v := isOpen_iff_forall_mem_open.2 fun w ⟨z, hz, hw, h⟩ =>
    ⟨ball z (δ z), fun w' hw' => ⟨z, hz, hw', h⟩, isOpen_ball, hw⟩
  have hdisj : Disjoint u v := Set.disjoint_left.2 fun w ⟨z, hz, hw, h⟩ ⟨z', hz', hw', h'⟩ =>
    h' (hkey z hz z' hz' w ⟨hw, hw'⟩ h)
  have hcover : Dp ⊆ u ∪ v := fun w hw => by
    by_cases h : IsFueterPrimitiveOn m A B Fp (ball w (δ w))
    · exact Or.inl ⟨w, hw, mem_ball_self (hδ w hw), h⟩
    · exact Or.inr ⟨w, hw, mem_ball_self (hδ w hw), h⟩
  have hDpu : Dp ⊆ u :=
    hDpc.subset_left_of_subset_union hu hv hdisj hcover ⟨z₀, hz₀, z₀, hz₀, hz₀V, hFp0⟩
  have hFpDp : IsFueterPrimitiveOn m A B Fp Dp := ⟨hFpd, fun q hq => by
    obtain ⟨z, _, hw, h⟩ := hDpu hq
    exact h.2 hw⟩
  -- at the axis: `F⁺` is an intrinsic local primitive plus a real polynomial
  have haxis : ∀ x : ℝ, (x : ℂ) ∈ D → ∃ ε > 0, ball (x : ℂ) ε ⊆ D ∧ ∃ Fx : ℂ → ℂ,
      DifferentiableOn ℂ Fx (ball (x : ℂ) ε) ∧ (∀ z, Fx (conj z) = conj (Fx z)) ∧
        EqOn Fp Fx (ball (x : ℂ) ε ∩ {w | 0 < w.im}) := by
    intro x hx
    obtain ⟨ε, hε, hεD, F₁, hF₁d, hF₁i, hF₁⟩ :=
      exists_isFueterPrimitiveOn_ball_ofReal (m := m) hD hAs hBs hA hB hV hx
    have hW : IsOpen (ball (x : ℂ) ε ∩ {w | 0 < w.im}) :=
      isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
    have hWc : IsPreconnected (ball (x : ℂ) ε ∩ {w | 0 < w.im}) :=
      ((convex_ball _ _).inter (convex_halfSpace_im_gt 0)).isPreconnected
    obtain ⟨p, -, hp⟩ := exists_aeval_of_isFueterPrimitiveOn hm hW hWc (fun z hz => hz.2)
      (hFpDp.mono fun w hw => ⟨hεD hw.1, hw.2⟩) hF₁
    refine ⟨ε, hε, hεD, fun z => F₁ z + Polynomial.aeval z p,
      hF₁d.add (Polynomial.differentiable_aeval (q := p)).differentiableOn,
      fun z => by simp only [hF₁i, Polynomial.aeval_conj, map_add], fun w hw => ?_⟩
    have := hp hw
    simp only at this ⊢
    linear_combination this
  choose! ε hε hεD Fx hFxd hFxi hFxe using haxis
  -- the global intrinsic primitive
  set Fg : ℂ → ℂ := fun z => if 0 < z.im then Fp z else if z.im < 0 then conj (Fp (conj z))
    else (((Fx z.re) (z.re : ℂ)).re : ℂ) with hFgdef
  have hFg_pos : ∀ {w : ℂ}, 0 < w.im → Fg w = Fp w := fun hw => by simp [Fg, hw]
  have hFg_neg : ∀ {w : ℂ}, w.im < 0 → Fg w = conj (Fp (conj w)) := fun hw => by
    simp [Fg, not_lt.2 hw.le, hw]
  have hFg_zero : ∀ {w : ℂ}, w.im = 0 → Fg w = (((Fx w.re) (w.re : ℂ)).re : ℂ) := fun hw => by
    simp [Fg, hw]
  have hFgi : ∀ z, Fg (conj z) = conj (Fg z) := by
    intro z
    rcases lt_trichotomy z.im 0 with h | h | h
    · rw [hFg_pos (by rw [conj_im]; linarith), hFg_neg h, conj_conj]
    · have hz : conj z = z := Complex.conj_eq_iff_im.2 h
      rw [hz, hFg_zero h, Complex.conj_ofReal]
    · rw [hFg_neg (by rw [conj_im]; linarith), hFg_pos h, conj_conj]
  -- near a real point `x`, `Fg` is the intrinsic local primitive at `x`
  have hFgx : ∀ x : ℝ, (x : ℂ) ∈ D → EqOn Fg (Fx x) (ball (x : ℂ) (ε x)) := by
    intro x hx w hw
    rcases lt_trichotomy w.im 0 with h | h | h
    · have hcw : conj w ∈ ball (x : ℂ) (ε x) ∩ {w | 0 < w.im} :=
        ⟨conj_mem_ball_ofReal hw, by show 0 < (conj w).im; rw [conj_im]; linarith⟩
      rw [hFg_neg h, hFxe x hx hcw, hFxi x hx, conj_conj]
    · set y := w.re
      have hwy : w = (y : ℂ) := Complex.ext (by simp [y]) (by simp [h])
      have hy : (y : ℂ) ∈ D := hεD x hx (hwy ▸ hw)
      have hyx : (y : ℂ) ∈ ball (x : ℂ) (ε x) := hwy ▸ hw
      have hyy : (y : ℂ) ∈ ball (y : ℂ) (ε y) := mem_ball_self (hε y hy)
      have hl : Tendsto (fun s : ℝ => (y : ℂ) + (s : ℂ) * I) (𝓝[>] 0) (𝓝 (y : ℂ)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds ?_
        have hc : Continuous fun s : ℝ => (y : ℂ) + (s : ℂ) * I := by fun_prop
        simpa using hc.tendsto 0
      have hev : (fun s : ℝ => Fx y ((y : ℂ) + (s : ℂ) * I)) =ᶠ[𝓝[>] 0]
          fun s => Fx x ((y : ℂ) + (s : ℂ) * I) := by
        filter_upwards [hl.eventually (isOpen_ball.mem_nhds hyx),
          hl.eventually (isOpen_ball.mem_nhds hyy), self_mem_nhdsWithin] with s h1 h2 hs
        have him : 0 < ((y : ℂ) + (s : ℂ) * I).im := by simpa using hs
        rw [← hFxe y hy ⟨h2, him⟩, hFxe x hx ⟨h1, him⟩]
      have hlim := tendsto_nhds_unique
        ((((hFxd y hy) _ hyy).continuousWithinAt.continuousAt
          (isOpen_ball.mem_nhds hyy)).tendsto.comp hl |>.congr' hev)
        ((((hFxd x hx) _ hyx).continuousWithinAt.continuousAt
          (isOpen_ball.mem_nhds hyx)).tendsto.comp hl)
      have hre : (Fx y (y : ℂ)).im = 0 :=
        im_eq_zero_of_intrinsic (D := univ) (fun z _ => hFxi y hy z) (mem_univ _)
      rw [hFg_zero h, hwy]
      apply Complex.ext
      · simp [hlim]
      · simp only [ofReal_im]; rw [← hlim, hre]
    · exact (hFg_pos h).trans (hFxe x hx ⟨hw, h⟩)
  have hFgd : DifferentiableOn ℂ Fg D := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hc : conj z ∈ Dp := ⟨hsymm z hz, by show 0 < (conj z).im; rw [conj_im]; linarith⟩
      have hd : DifferentiableAt ℂ Fp (conj z) := (hFpd _ hc).differentiableAt (hDpo.mem_nhds hc)
      have h2 : DifferentiableAt ℂ (conj ∘ Fp ∘ conj) z := by
        have := hd.hasDerivAt.conj_conj
        rw [conj_conj] at this
        exact this.differentiableAt
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds h] with w hw
      exact hFg_neg hw
    · set x := z.re
      have hzx : z = (x : ℂ) := Complex.ext (by simp [x]) (by simp [h])
      have hx : (x : ℂ) ∈ D := hzx ▸ hz
      have hzb : z ∈ ball (x : ℂ) (ε x) := hzx ▸ mem_ball_self (hε x hx)
      exact (((hFxd x hx) z hzb).differentiableAt (isOpen_ball.mem_nhds hzb)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hzb) (hFgx x hx))
    · have hzD : z ∈ Dp := ⟨hz, h⟩
      refine ((hFpd z hzD).differentiableAt (hDpo.mem_nhds hzD)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h] with w hw
      exact hFg_pos hw
  have hFgP : IsFueterPrimitiveOn m A B Fg Dp :=
    hFpDp.congr hm hDpo hDpc hpos fun w hw => hFg_pos hw.2
  refine ⟨Fg, hFgd, hFgi, fun t ht ht1 => ?_⟩
  have hΞ : ∀ t ∈ planeToC ⁻¹' Dp, 0 < t 1 := fun t ht => by simpa [planeToC] using ht.2
  have h7 := fueterMap_eqOn (k := 0) (M := m) one_mem_homogeneousMonogenicSubmodule hDpo hpos
    hFgP.1
  have hc := radialAxialMul_cancel one_mem_homogeneousMonogenicSubmodule
    one_ne_zero_cliffordPolynomial hΞ (h7.symm.trans hFgP.2)
    (show t ∈ planeToC ⁻¹' Dp from ⟨ht, by simpa [planeToC] using ht1⟩)
  rw [zero_add] at hc
  have hd2 : ((2 * m)‼ : ℝ) ≠ 0 := by positivity
  refine ⟨?_, ?_⟩ <;> field_simp
  · linarith [hc.1]
  · linarith [hc.2]

/-- The plane part is solvable on `D` when `m = 0` or `D ∩ {Im z > 0}` is simply connected. -/
theorem inverseVekuaSolvable_of_isSimplyConnected' {m : ℕ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hsc : m = 0 ∨ IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im})) :
    InverseVekuaSolvable m D := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact inverseVekuaSolvable_zero hD hsymm
  · exact inverseVekuaSolvable_of_isSimplyConnected hm hD hsymm (hsc.resolve_left hm.ne')

/-! ## The inverse Fueter–Sce theorem and [DDG23b, Remark 7.17] -/

/-- **The inverse Fueter–Sce theorem on axially symmetric slice domains with simply connected
upper half**, `n = 2m + 1`: for `D` open, preconnected, symmetric under conjugation and meeting
`ℝ`, with `D ∩ {Im z > 0}` simply connected (or `m = 0`), every monogenic
`g = ∑_S (a_S(x₀, |x|²) + x b_S(x₀, |x|²)) e_S` on `Ω_D` is `Δᵐ f` there for some `f` slice
monogenic on `Ω_D`: the Fueter–Sce map `τₙ = Δᵐ : SM(Ω_D) → AM(Ω_D)` is onto. This covers the
domains that are not vertically convex, e.g. annuli about a real point; the condition cannot be
dropped (`not_exists_smoothCKLaplacian_iterate_eq_arctan`). -/
theorem exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_isSimplyConnected (m : ℕ)
    {D : Set ℂ} (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) (hsc : m = 0 ∨ IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im}))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSliceMonogenicOn f (axialSliceDomain D) ∧
        EqOn (smoothCKLaplacian^[m] f) g (axialSliceDomain D) :=
  exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_solvable m hD hc hsymm hx₀
    (inverseVekuaSolvable_of_isSimplyConnected' hD hsymm hsc) hg hax

/-- **[DDG23b, Remark 7.17], p. 31**, on axially symmetric slice domains `Ω_D` with
`D ∩ {Im z > 0}` simply connected (or `n = 1`): `τ_{M+1}` is onto the axially monogenic
functions, `n = 2m + 1`. -/
theorem exists_polyFueterSceTau_eq_of_isSimplyConnected (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    (hsc : m = 0 ∨ IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im}))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain D))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) :=
  exists_polyFueterSceTau_eq_of_solvable m M hD hc hsymm hx₀
    (inverseVekuaSolvable_of_isSimplyConnected' hD hsymm hsc) hg hax

/-- **[DDG23b, Remark 7.17], p. 31**, on axially symmetric slice domains `Ω_D` with
`D ∩ {Im z > 0}` simply connected (or `n = 1`): `C_{M+1}` is onto the polyanalytic monogenic
functions `∑_{k≤M} x₀ᵏ gₖ`, `gₖ` axially monogenic, `n = 2m + 1`. -/
theorem exists_polyFueterSceC_eq_of_isSimplyConnected (m M : ℕ) {D : Set ℂ} (hD : IsOpen D)
    (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ} (hx₀ : (x₀ : ℂ) ∈ D)
    (hsc : m = 0 ∨ IsSimplyConnected (D ∩ {z : ℂ | 0 < z.im}))
    {gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D))
    {a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : ∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
      euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D)) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
        EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) :=
  exists_polyFueterSceC_eq_of_solvable m M hD hc hsymm hx₀
    (inverseVekuaSolvable_of_isSimplyConnected' hD hsymm hsc) hgs hax hg

/-! ## Annuli about a real point -/

private theorem annulus_facts {x₀ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂) :
    IsOpen {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} ∧
      IsPreconnected {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} ∧
      (∀ z ∈ {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂},
        conj z ∈ {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}) ∧
      ∃ x : ℝ, (x : ℂ) ∈ {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} := by
  have hc : Continuous fun z : ℂ => ‖z - x₀‖ := by fun_prop
  have hn : ∀ z : ℂ, ‖conj z - x₀‖ = ‖z - x₀‖ := fun z => by
    rw [show conj z - (x₀ : ℂ) = conj (z - x₀) by simp, Complex.norm_conj]
  obtain ⟨ρ, hρ1, hρ2⟩ := exists_between h12
  refine ⟨(isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const),
    isPreconnected_annulus x₀ r₁ r₂ hr₁, fun z hz => by simpa [hn] using hz, x₀ + ρ, ?_⟩
  have : ‖((x₀ + ρ : ℝ) : ℂ) - x₀‖ = ρ := by
    rw [Complex.ofReal_add, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg]
    linarith
  show r₁ < ‖((x₀ + ρ : ℝ) : ℂ) - x₀‖ ∧ ‖((x₀ + ρ : ℝ) : ℂ) - x₀‖ < r₂
  rw [this]
  exact ⟨hρ1, hρ2⟩

/-- **[DDG23b, Remark 7.17] on annuli about a real point**, `n = 2m + 1`: on
`Ω_D`, `D = {r₁ < |z − x₀| < r₂}`, `x₀ ∈ ℝ`, `0 ≤ r₁ < r₂` — not vertically convex towards `ℝ` for
`r₁ > 0`, but with simply connected upper half (`isSimplyConnected_annulus_inter_upper`) — every
axially monogenic `g` is `τ_{M+1}(f)` off the axis for some `f` slice polyanalytic of order
`M + 1`. -/
theorem exists_polyFueterSceTau_eq_annulus (m M : ℕ) {x₀ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂)
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : SmoothCKMonogenicOnNhd g (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}))
    {a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
      euclideanCliffordBasis (2 * m + 1) S)
      (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂})) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}) ∧
        EqOn (polyFueterSceTau M m f) g
          (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} ∩ {p | p.2 ≠ 0}) := by
  obtain ⟨hD, hc, hsymm, x, hx⟩ := annulus_facts (x₀ := x₀) hr₁ h12
  exact exists_polyFueterSceTau_eq_of_isSimplyConnected m M hD hc hsymm hx
    (Or.inr (isSimplyConnected_annulus_inter_upper hr₁ h12)) hg hax

/-- **[DDG23b, Remark 7.17] on annuli about a real point** for `C_{M+1}`, `n = 2m + 1`. -/
theorem exists_polyFueterSceC_eq_annulus (m M : ℕ) {x₀ r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h12 : r₁ < r₂)
    {gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hgs : ∀ k, SmoothCKMonogenicOnNhd (gs k)
      (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}))
    {a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ}
    (hax : ∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
      euclideanCliffordBasis (2 * m + 1) S)
      (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}))
    {g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hg : EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p)
      (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂})) :
    ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      IsSlicePolyanalyticOn M f (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}) ∧
        EqOn (polyFueterSceC {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂} M m f) g
          (axialSliceDomain {z : ℂ | r₁ < ‖z - x₀‖ ∧ ‖z - x₀‖ < r₂}) := by
  obtain ⟨hD, hc, hsymm, x, hx⟩ := annulus_facts (x₀ := x₀) hr₁ h12
  exact exists_polyFueterSceC_eq_of_isSimplyConnected m M hD hc hsymm hx
    (Or.inr (isSimplyConnected_annulus_inter_upper hr₁ h12)) hgs hax hg

/-! ## The counterexample: `τ(arctan)` on `ℂ ∖ {±i}` -/

section Counterexample

variable {m : ℕ}

/-- The iterated Laplacians of a slice monogenic function are smooth on `Ω_D`. -/
private theorem contDiffOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn {D : Set ℂ}
    (hD : IsOpen D) (hc : IsPreconnected D) (hsymm : ∀ z ∈ D, conj z ∈ D) {x₀ : ℝ}
    (hx₀ : (x₀ : ℂ) ∈ D) {f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f (axialSliceDomain D)) (j : ℕ) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j] f)) (axialSliceDomain D) := by
  set η₀ := firstUnitVector m
  have heq := eqOn_smoothCKLaplacian_iterate_sum_sliceComponent hD hc hsymm hx₀ hf η₀ j
  have hG : ∀ A, ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j]
      (smoothAxial (2 * m + 1) (holA (sliceComponent f η₀ A)) (holB (sliceComponent f η₀ A)))))
      (axialSliceDomain D) := fun A => by
    rw [axialSliceDomain_eq_axialDomain hsymm]
    exact contDiffOn_ckCoordinates_smoothCKLaplacian_iterate_holomorphic hD
      (differentiableOn_sliceComponent hsymm hf η₀ A) j
  have hsum : ContDiffOn ℝ ∞ (fun q => ∑ A, cliffordCoordMulRight
      (euclideanCliffordBasis (2 * m + 1) A) (ckCoordinates (smoothCKLaplacian^[j]
        (smoothAxial (2 * m + 1) (holA (sliceComponent f η₀ A))
          (holB (sliceComponent f η₀ A)))) q)) (axialSliceDomain D) :=
    ContDiffOn.sum fun A _ => (cliffordCoordMulRight _).contDiff.comp_contDiffOn (hG A)
  refine hsum.congr fun q hq => ?_
  simp only [ckCoordinates, heq hq, map_sum, cliffordCoordMulRight_eq,
    LinearEquiv.symm_apply_apply]

private theorem isSliceMonogenicOn_add' {Ω : Set (ℝ × EuclideanPoint (2 * m + 1))}
    {f g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf : IsSliceMonogenicOn f Ω) (hg : IsSliceMonogenicOn g Ω) :
    IsSliceMonogenicOn (fun p => f p + g p) Ω := by
  intro η z hz
  have hfun : sliceCoord (fun p => f p + g p) η = sliceCoord f η + sliceCoord g η := by
    funext w
    simp [sliceCoord, map_add]
  rw [hfun]
  exact (hf η z hz).add (hg η z hz)

private theorem isSliceMonogenicOn_smul_sliceExtension {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (hFd : DifferentiableOn ℂ F D) (r : ℝ) :
    IsSliceMonogenicOn (fun p => r • sliceExtension (n := 2 * m + 1) F p) (axialSliceDomain D) :=
  (isSliceMonogenicOn_sliceExtension_mul hD hsymm hF hFd (algebraMap ℝ _ r)).congr
    (isOpen_axialSliceDomain hD hsymm) fun p _ => by rw [Algebra.smul_def, Algebra.commutes]

private theorem smoothCKLaplacian_const' (c : EuclideanCliffordAlgebra (2 * m + 1)) :
    smoothCKLaplacian (fun _ : ℝ × EuclideanPoint (2 * m + 1) => c) = fun _ => 0 := by
  have ht : ∀ c' : EuclideanCliffordAlgebra (2 * m + 1),
      smoothCKTimeDerivative (fun _ : ℝ × EuclideanPoint (2 * m + 1) => c') = fun _ => 0 :=
    fun c' => by funext q; simp [smoothCKTimeDerivative]; rfl
  have hcoord : cliffordCoordinatesL2 (fun _ : EuclideanPoint (2 * m + 1) => c) =
      fun _ => euclideanCliffordCoordinateEquiv (2 * m + 1) c := rfl
  funext p
  simp only [smoothCKLaplacian, ht, smoothLaplacian, hcoord, InnerProductSpace.laplacian_const,
    Pi.zero_apply, map_zero, add_zero]

private theorem smoothCKLaplacian_iterate_zero' (j : ℕ) :
    smoothCKLaplacian^[j] (fun _ : ℝ × EuclideanPoint (2 * m + 1) => (0 : EuclideanCliffordAlgebra
      (2 * m + 1))) = fun _ => 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, smoothCKLaplacian_const']

private theorem smoothCKLaplacian_iterate_succ_const (c : EuclideanCliffordAlgebra (2 * m + 1))
    (j : ℕ) : smoothCKLaplacian^[j + 1] (fun _ : ℝ × EuclideanPoint (2 * m + 1) => c) =
      fun _ => 0 := by
  rw [Function.iterate_succ_apply, smoothCKLaplacian_const', smoothCKLaplacian_iterate_zero']

private theorem contDiffOn_smoothCKLaplacian_iterate_const (c : EuclideanCliffordAlgebra (2 * m + 1))
    (U : Set (ℝ × EuclideanPoint (2 * m + 1))) (j : ℕ) :
    ContDiffOn ℝ ∞ (ckCoordinates (smoothCKLaplacian^[j]
      (fun _ : ℝ × EuclideanPoint (2 * m + 1) => c))) U := by
  rcases j with _ | j
  · exact (contDiffOn_const (c := euclideanCliffordCoordinateEquiv (2 * m + 1) c)).congr
      fun _ _ => rfl
  · rw [smoothCKLaplacian_iterate_succ_const]
    exact (contDiffOn_const (c := euclideanCliffordCoordinateEquiv (2 * m + 1) 0)).congr
      fun _ _ => rfl

private theorem isSliceMonogenicOn_sliceExtension' {F : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (hFd : DifferentiableOn ℂ F D) :
    IsSliceMonogenicOn (sliceExtension (n := 2 * m + 1) F) (axialSliceDomain D) :=
  (isSliceMonogenicOn_sliceExtension_mul hD hsymm hF hFd 1).congr
    (isOpen_axialSliceDomain hD hsymm) fun _ _ => mul_one _

/-- `Δᵐ S_C[F]` in the closed form of Fueter–Sce on `Ω_D`. -/
private theorem eqOn_smoothCKLaplacian_iterate_sliceExtension {F : ℂ → ℂ} {D : Set ℂ}
    (hD : IsOpen D) (hsymm : ∀ z ∈ D, conj z ∈ D) (hF : ∀ z ∈ D, F (conj z) = conj (F z))
    (hFd : DifferentiableOn ℂ F D) :
    EqOn (smoothCKLaplacian^[m] (sliceExtension (n := 2 * m + 1) F))
      (smoothAxial (2 * m + 1) (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA F) q)
        (fun q => 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB F) q)) (axialSliceDomain D) := by
  intro p hp
  rw [smoothCKLaplacian_iterate_congr (isOpen_axialSliceDomain hD hsymm)
    (fun q hq => sliceExtension_eq_smoothAxial hF hq) m hp]
  exact eqOn_smoothCKLaplacian_iterate_holomorphic m hD hFd hF
    (by rwa [← axialSliceDomain_eq_axialDomain hsymm])

open Classical in
/-- The coefficient `A` of `τ(arctan)`, from the branch holomorphic at the point. -/
private def arctanFueterA (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  if q ∈ holDomain arctanDomain then 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA arctanBranch) q
  else 4 ^ m * m.factorial * axialRadialDeriv^[m] (holA arctanBranch') q

open Classical in
/-- The coefficient `B` of `τ(arctan)`. -/
private def arctanFueterB (m : ℕ) (q : ℝ × ℝ) : ℝ :=
  if q ∈ holDomain arctanDomain then 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB arctanBranch) q
  else 4 ^ m * m.factorial * axialRadialDeriv^[m] (holB arctanBranch') q

/-- **`τ(arctan) = Δᵐ S_C[arctan]`** on `Ω_{ℂ∖{±i}}`, `n = 2m + 1`: the arctangent has no
intrinsic branch there, but `Δᵐ` kills the constant by which its two branches differ. -/
private def arctanFueter (m : ℕ) :
    ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
  smoothAxial (2 * m + 1) (arctanFueterA m) (arctanFueterB m)

private theorem arctanDomain_symm : ∀ z ∈ arctanDomain, conj z ∈ arctanDomain :=
  fun _ => conj_mem_arctanDomain

private theorem arctanDomain'_symm : ∀ z ∈ arctanDomain', conj z ∈ arctanDomain' :=
  fun _ => conj_mem_arctanDomain'

private theorem one_mem_arctanDomain : ((1 : ℝ) : ℂ) ∈ arctanDomain :=
  (mem_arctanDomain_of_re_ne (by simp)).1

private theorem one_mem_arctanDomain' : ((1 : ℝ) : ℂ) ∈ arctanDomain' :=
  (mem_arctanDomain_of_re_ne (by simp)).2

private theorem mem_holDomain_of_mem {D : Set ℂ} (hsymm : ∀ z ∈ D, conj z ∈ D)
    {p : ℝ × EuclideanPoint (2 * m + 1)} :
    p ∈ axialSliceDomain D ↔ (p.1, euclideanNormSq p.2) ∈ holDomain D := by
  rw [axialSliceDomain_eq_axialDomain hsymm]; rfl

private theorem arctanFueter_eqOn₁ :
    EqOn (arctanFueter m) (smoothCKLaplacian^[m] (sliceExtension arctanBranch))
      (axialSliceDomain arctanDomain) := by
  intro p hp
  have hq := (mem_holDomain_of_mem arctanDomain_symm).1 hp
  rw [eqOn_smoothCKLaplacian_iterate_sliceExtension isOpen_arctanDomain arctanDomain_symm
    (fun _ hz => arctanBranch_conj hz) differentiableOn_arctanBranch hp]
  simp [arctanFueter, arctanFueterA, arctanFueterB, smoothAxial, hq]

private theorem fst_ne_zero_of_mem_arctanDomain {p : ℝ × EuclideanPoint (2 * m + 1)}
    (h1 : p ∈ axialSliceDomain arctanDomain) (h2 : p ∈ axialSliceDomain arctanDomain') :
    p.1 ≠ 0 := by
  intro h0
  have e1 : ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I).re = p.1 := by simp
  have e2 : ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I).im = euclideanNorm p.2 := by simp
  simp only [axialSliceDomain, arctanDomain, arctanDomain', mem_ofPred_eq] at h1 h2
  rw [e1, e2] at h1 h2
  simp only [h0, true_and, not_le] at h1 h2
  linarith

private theorem arctanBranch_sub_eq_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    arctanBranch z - arctanBranch' z = arctanBranch 1 - arctanBranch' 1 :=
  arctanBranch_sub_const (isOpen_lt continuous_const continuous_re) (convex_halfSpace_re_gt 0)
    (fun _ hw => mem_arctanDomain_of_re_ne (ne_of_gt hw)) (show (0 : ℝ) < (1 : ℂ).re by simp) hz

private theorem arctanBranch_sub_eq_of_re_neg {z : ℂ} (hz : z.re < 0) :
    arctanBranch z - arctanBranch' z = arctanBranch (-1) - arctanBranch' (-1) :=
  arctanBranch_sub_const (isOpen_lt continuous_re continuous_const) (convex_halfSpace_re_lt 0)
    (fun _ hw => mem_arctanDomain_of_re_ne (ne_of_lt hw)) (show (-1 : ℂ).re < 0 by simp) hz

private theorem im_arctanBranch_ofReal (x : ℝ) : (arctanBranch x).im = 0 :=
  im_eq_zero_of_intrinsic (fun _ hz => arctanBranch_conj hz) (D := arctanDomain)
    (fun h => by simp at h; exact absurd h.2 (by norm_num))

private theorem im_arctanBranch'_ofReal {x : ℝ} (hx : x ≠ 0) : (arctanBranch' x).im = 0 :=
  im_eq_zero_of_intrinsic (fun _ hz => arctanBranch'_conj hz) (D := arctanDomain')
    (mem_arctanDomain_of_re_ne (by simpa using hx)).2

private theorem sliceExtension_eq_add_ofReal {F G : ℂ → ℂ} {c : ℂ} (hc : c.im = 0)
    {p : ℝ × EuclideanPoint (2 * m + 1)}
    (h : F ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) =
      G ((p.1 : ℂ) + (euclideanNorm p.2 : ℂ) * I) + c) :
    sliceExtension F p = sliceExtension G p + algebraMap ℝ _ c.re := by
  simp only [sliceExtension, h, add_re, add_im, hc, add_zero, map_add]
  abel

private theorem smoothCKLaplacian_iterate_const_of_pos (hm : 1 ≤ m)
    (c : EuclideanCliffordAlgebra (2 * m + 1)) :
    smoothCKLaplacian^[m] (fun _ : ℝ × EuclideanPoint (2 * m + 1) => c) = fun _ => 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have h := smoothCKLaplacian_iterate_succ_const (m := m) c j
  rwa [← hj] at h

private theorem re_add_euclideanNorm_mul_I (q : ℝ × EuclideanPoint (2 * m + 1)) :
    ((q.1 : ℂ) + (euclideanNorm q.2 : ℂ) * I).re = q.1 := by simp

/-- On the overlap the two branches give the same `Δᵐ S_C[·]`: they differ by a real constant
near every point of it, which `Δᵐ` kills. -/
private theorem smoothCKLaplacian_iterate_arctanBranch_eq (hm : 1 ≤ m)
    {p : ℝ × EuclideanPoint (2 * m + 1)} (h1 : p ∈ axialSliceDomain arctanDomain)
    (h2 : p ∈ axialSliceDomain arctanDomain') :
    smoothCKLaplacian^[m] (sliceExtension arctanBranch) p =
      smoothCKLaplacian^[m] (sliceExtension arctanBranch') p := by
  have hside : ∃ O : Set (ℝ × EuclideanPoint (2 * m + 1)), IsOpen O ∧ p ∈ O ∧
      O ⊆ axialSliceDomain arctanDomain' ∧ ∃ c : ℂ, c.im = 0 ∧ ∀ q ∈ O,
        arctanBranch ((q.1 : ℂ) + (euclideanNorm q.2 : ℂ) * I) =
          arctanBranch' ((q.1 : ℂ) + (euclideanNorm q.2 : ℂ) * I) + c := by
    rcases lt_or_gt_of_ne (fst_ne_zero_of_mem_arctanDomain h1 h2) with h | h
    · refine ⟨{q | q.1 < 0}, isOpen_lt continuous_fst continuous_const, h, fun q hq => ?_,
        arctanBranch (-1) - arctanBranch' (-1), ?_, fun q hq => ?_⟩
      · exact (mem_arctanDomain_of_re_ne (by rw [re_add_euclideanNorm_mul_I]; exact ne_of_lt hq)).2
      · have e1 := im_arctanBranch_ofReal (-1)
        have e2 := im_arctanBranch'_ofReal (x := -1) (by norm_num)
        push_cast at e1 e2
        rw [sub_im, e1, e2, sub_zero]
      · have := arctanBranch_sub_eq_of_re_neg (z := (q.1 : ℂ) + (euclideanNorm q.2 : ℂ) * I)
          (by rw [re_add_euclideanNorm_mul_I]; exact hq)
        linear_combination this
    · refine ⟨{q | 0 < q.1}, isOpen_lt continuous_const continuous_fst, h, fun q hq => ?_,
        arctanBranch 1 - arctanBranch' 1, ?_, fun q hq => ?_⟩
      · exact (mem_arctanDomain_of_re_ne (by rw [re_add_euclideanNorm_mul_I]; exact ne_of_gt hq)).2
      · have e1 := im_arctanBranch_ofReal 1
        have e2 := im_arctanBranch'_ofReal (x := 1) (by norm_num)
        push_cast at e1 e2
        rw [sub_im, e1, e2, sub_zero]
      · have := arctanBranch_sub_eq_of_re_pos (z := (q.1 : ℂ) + (euclideanNorm q.2 : ℂ) * I)
          (by rw [re_add_euclideanNorm_mul_I]; exact hq)
        linear_combination this
  obtain ⟨O, hO, hpO, hO2, c, hc, hcO⟩ := hside
  have hS2 : IsSliceMonogenicOn (sliceExtension (n := 2 * m + 1) arctanBranch')
      (axialSliceDomain arctanDomain') :=
    isSliceMonogenicOn_sliceExtension' isOpen_arctanDomain' arctanDomain'_symm
      (fun _ hz => arctanBranch'_conj hz) differentiableOn_arctanBranch'
  rw [smoothCKLaplacian_iterate_congr hO (fun q hq => sliceExtension_eq_add_ofReal hc (hcO q hq))
      m hpO,
    smoothCKLaplacian_iterate_add_eqOn hO
      (fun i => (contDiffOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn isOpen_arctanDomain'
        isPreconnected_arctanDomain' arctanDomain'_symm one_mem_arctanDomain' hS2 i).mono hO2)
      (fun i => contDiffOn_smoothCKLaplacian_iterate_const _ _ i) m hpO,
    smoothCKLaplacian_iterate_const_of_pos hm]
  simp

private theorem arctanFueter_eqOn₂ (hm : 1 ≤ m) :
    EqOn (arctanFueter m) (smoothCKLaplacian^[m] (sliceExtension arctanBranch'))
      (axialSliceDomain arctanDomain') := by
  intro p hp
  by_cases h1 : p ∈ axialSliceDomain arctanDomain
  · rw [arctanFueter_eqOn₁ h1, smoothCKLaplacian_iterate_arctanBranch_eq hm h1 hp]
  · have hq : (p.1, euclideanNormSq p.2) ∉ holDomain arctanDomain := fun h =>
      h1 ((mem_holDomain_of_mem arctanDomain_symm).2 h)
    rw [eqOn_smoothCKLaplacian_iterate_sliceExtension isOpen_arctanDomain' arctanDomain'_symm
      (fun _ hz => arctanBranch'_conj hz) differentiableOn_arctanBranch' hp]
    simp [arctanFueter, arctanFueterA, arctanFueterB, smoothAxial, hq]

private theorem mem_arctanDomain_or {p : ℝ × EuclideanPoint (2 * m + 1)}
    (hp : p ∈ axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}) :
    p ∈ axialSliceDomain arctanDomain ∨ p ∈ axialSliceDomain arctanDomain' := by
  rw [← arctanDomain_union] at hp
  exact hp

private theorem axialSliceDomain_arctanDomain_subset {D' : Set ℂ}
    (h : D' ⊆ arctanDomain ∪ arctanDomain') :
    axialSliceDomain (n := 2 * m + 1) D' ⊆ axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I} :=
  fun p hp => by
    show _ ∈ {z : ℂ | z ≠ I ∧ z ≠ -I}
    rw [← arctanDomain_union]
    exact h hp

private theorem isSliceMonogenicOn_arctanBranch :
    IsSliceMonogenicOn (sliceExtension (n := 2 * m + 1) arctanBranch)
      (axialSliceDomain arctanDomain) :=
  isSliceMonogenicOn_sliceExtension' isOpen_arctanDomain arctanDomain_symm
    (fun _ hz => arctanBranch_conj hz) differentiableOn_arctanBranch

private theorem isSliceMonogenicOn_arctanBranch' :
    IsSliceMonogenicOn (sliceExtension (n := 2 * m + 1) arctanBranch')
      (axialSliceDomain arctanDomain') :=
  isSliceMonogenicOn_sliceExtension' isOpen_arctanDomain' arctanDomain'_symm
    (fun _ hz => arctanBranch'_conj hz) differentiableOn_arctanBranch'

/-- `τ(arctan)` is monogenic on `Ω_{ℂ∖{±i}}`. -/
private theorem smoothCKMonogenicOnNhd_arctanFueter (hm : 1 ≤ m) :
    SmoothCKMonogenicOnNhd (arctanFueter m) (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}) := by
  intro p hp
  rcases mem_arctanDomain_or hp with h | h
  · exact (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m
      isOpen_arctanDomain isPreconnected_arctanDomain arctanDomain_symm one_mem_arctanDomain
      isSliceMonogenicOn_arctanBranch p h).congr_of_eventuallyEq
      (arctanFueter_eqOn₁.symm.eventuallyEq_of_mem
        ((isOpen_axialSliceDomain isOpen_arctanDomain arctanDomain_symm).mem_nhds h))
  · exact (smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_of_isSliceMonogenicOn m
      isOpen_arctanDomain' isPreconnected_arctanDomain' arctanDomain'_symm one_mem_arctanDomain'
      isSliceMonogenicOn_arctanBranch' p h).congr_of_eventuallyEq
      ((arctanFueter_eqOn₂ hm).symm.eventuallyEq_of_mem
        ((isOpen_axialSliceDomain isOpen_arctanDomain' arctanDomain'_symm).mem_nhds h))

/-- `τ(arctan)` is axial, `∑_S (a_S + x b_S) e_S` with only `S = ∅`. -/
private theorem arctanFueter_eq_sum (p : ℝ × EuclideanPoint (2 * m + 1)) :
    arctanFueter m p = ∑ S, smoothAxial (2 * m + 1)
      ((fun S : Finset (Fin (2 * m + 1)) => if S = ∅ then arctanFueterA m else fun _ => 0) S)
      ((fun S : Finset (Fin (2 * m + 1)) => if S = ∅ then arctanFueterB m else fun _ => 0) S) p *
        euclideanCliffordBasis (2 * m + 1) S := by
  rw [Finset.sum_eq_single ∅ (fun S _ hS => by simp [hS, smoothAxial])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [arctanFueter, euclideanCliffordBasis_empty]

/-- A slice monogenic `f` with `Δᵐ f₀ = τ(arctan)` on a piece `Ω_{Dⱼ}` where `τ(arctan) = Δᵐ S_C[Fⱼ]`
is `Fⱼ` plus a polynomial on the axis ([DDG23b, Theorem 4.7]). -/
private theorem exists_axis_eq_of_smoothCKLaplacian_iterate_eq
    {f₀ : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    {Dj : Set ℂ} {Fj : ℂ → ℂ} (hD : IsOpen Dj) (hc : IsPreconnected Dj)
    (hs : ∀ z ∈ Dj, conj z ∈ Dj) (hx : ((1 : ℝ) : ℂ) ∈ Dj)
    (hF : ∀ z ∈ Dj, Fj (conj z) = conj (Fj z)) (hFd : DifferentiableOn ℂ Fj Dj)
    (hf₀ : IsSliceMonogenicOn f₀ (axialSliceDomain Dj))
    (hΔ : ∀ q ∈ axialSliceDomain Dj, q.2 ≠ 0 →
      smoothCKLaplacian^[m] f₀ q = smoothCKLaplacian^[m] (sliceExtension Fj) q) :
    ∃ α : ℕ → EuclideanCliffordAlgebra (2 * m + 1), ∀ x : ℝ, (x : ℂ) ∈ Dj →
      f₀ (x, 0) = algebraMap ℝ _ (Fj x).re +
        ∑ k ∈ Finset.range (2 * m), (algebraMap ℝ (EuclideanCliffordAlgebra (2 * m + 1)) x) ^ k * α k := by
  set ψ : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1) :=
    fun p => f₀ p + (-1 : ℝ) • sliceExtension Fj p
  have hN := isSliceMonogenicOn_smul_sliceExtension (m := m) hD hs hF hFd (-1)
  have hS := isSliceMonogenicOn_sliceExtension' (m := m) hD hs hF hFd
  have hψ : IsSliceMonogenicOn ψ (axialSliceDomain Dj) := isSliceMonogenicOn_add' hf₀ hN
  have hΩ := isOpen_axialSliceDomain (n := 2 * m + 1) hD hs
  have hoff : ∀ q ∈ axialSliceDomain Dj, q.2 ≠ 0 → smoothCKLaplacian^[m] ψ q = 0 := by
    intro q hq hq0
    rw [smoothCKLaplacian_iterate_add_eqOn hΩ
        (contDiffOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn hD hc hs hx hf₀)
        (contDiffOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn hD hc hs hx hN) m hq]
    beta_reduce
    rw [eqOn_smoothCKLaplacian_iterate_const_smul (F := sliceExtension Fj) hΩ
        (contDiffOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn hD hc hs hx hS 0) (-1) m hq,
      hΔ q hq hq0]
    simp
  have hzero : ∀ q ∈ axialSliceDomain Dj, smoothCKLaplacian^[m] ψ q = 0 := fun q hq =>
    eq_of_eqOn_ne_zero (G := fun _ => 0) hΩ
      (e := EuclideanSpace.single (0 : Fin (2 * m + 1)) (1 : ℝ)) (by simp) hq
      ((contDiffOn_smoothCKLaplacian_iterate_of_isSliceMonogenicOn hD hc hs hx hψ m).continuousOn
        |>.continuousAt (hΩ.mem_nhds hq)) continuousAt_const hoff
  obtain ⟨α, hα⟩ := (smoothCKLaplacian_iterate_eq_zero_iff m hD hc hs hx hψ).1 hzero
  refine ⟨α, fun x hx' => ?_⟩
  have hmem : ((x, 0) : ℝ × EuclideanPoint (2 * m + 1)) ∈ axialSliceDomain Dj := by
    show (x : ℂ) + (euclideanNorm (0 : EuclideanPoint (2 * m + 1)) : ℂ) * I ∈ Dj
    simpa [euclideanNorm, euclideanNormSq] using hx'
  have h := hα hmem
  have hpar : ckParavector ((x, 0) : ℝ × EuclideanPoint (2 * m + 1)) = algebraMap ℝ _ x := by
    simp [ckParavector]
  simp only [ψ, sliceExtension_ofReal, hpar, neg_one_smul] at h
  rw [← h]
  abel

/-- The scalar coordinate of `r + ∑ₖ xᵏ αₖ`. -/
private theorem coord_empty_add_sum (r x : ℝ) (α : ℕ → EuclideanCliffordAlgebra (2 * m + 1)) :
    euclideanCliffordCoordinateEquiv (2 * m + 1) (algebraMap ℝ _ r +
      ∑ k ∈ Finset.range (2 * m), (algebraMap ℝ (EuclideanCliffordAlgebra (2 * m + 1)) x) ^ k *
        α k) ∅ =
      r + ∑ k ∈ Finset.range (2 * m), euclideanCliffordCoordinateEquiv (2 * m + 1) (α k) ∅ * x ^ k := by
  have hk : ∀ k, euclideanCliffordCoordinateEquiv (2 * m + 1)
      ((algebraMap ℝ (EuclideanCliffordAlgebra (2 * m + 1)) x) ^ k * α k) ∅ =
        euclideanCliffordCoordinateEquiv (2 * m + 1) (α k) ∅ * x ^ k := fun k => by
    rw [← map_pow, ← Algebra.smul_def, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have h0 : euclideanCliffordCoordinateEquiv (2 * m + 1)
      (algebraMap ℝ (EuclideanCliffordAlgebra (2 * m + 1)) r) ∅ = r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, euclideanCliffordCoordinateEquiv_one,
      Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [map_add, map_sum, Pi.add_apply, Finset.sum_apply, h0]
  simp only [hk]

/-- **No slice monogenic function has `Δᵐ f = τ(arctan)`** on `Ω_{ℂ∖{±i}}`, `n = 2m + 1 ≥ 3`. Near
the right half of the axis `f` is `S_C[arctan]` plus a polynomial of degree `≤ 2m − 1`, near the
left half `S_C[arctan]` plus `π` plus such a polynomial ([DDG23b, Theorem 4.7] on the two
connected pieces `ℂ ∖ ±i[1, ∞)` and `ℂ ∖ i[−1, 1]`), and one polynomial cannot do both. -/
private theorem not_smoothCKLaplacian_iterate_eq_arctanFueter (hm : 1 ≤ m)
    {f₀ : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1)}
    (hf₀ : IsSliceMonogenicOn f₀ (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}))
    (hΔ : EqOn (smoothCKLaplacian^[m] f₀) (arctanFueter m)
      (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I} ∩ {p | p.2 ≠ 0})) : False := by
  obtain ⟨α₁, h₁⟩ := exists_axis_eq_of_smoothCKLaplacian_iterate_eq isOpen_arctanDomain
    isPreconnected_arctanDomain arctanDomain_symm one_mem_arctanDomain
    (fun _ hz => arctanBranch_conj hz) differentiableOn_arctanBranch
    (fun η z hz => hf₀ η z (axialSliceDomain_arctanDomain_subset subset_union_left hz))
    fun q hq hq0 => (hΔ ⟨axialSliceDomain_arctanDomain_subset subset_union_left hq, hq0⟩).trans
      (arctanFueter_eqOn₁ hq)
  obtain ⟨α₂, h₂⟩ := exists_axis_eq_of_smoothCKLaplacian_iterate_eq isOpen_arctanDomain'
    isPreconnected_arctanDomain' arctanDomain'_symm one_mem_arctanDomain'
    (fun _ hz => arctanBranch'_conj hz) differentiableOn_arctanBranch'
    (fun η z hz => hf₀ η z (axialSliceDomain_arctanDomain_subset subset_union_right hz))
    fun q hq hq0 => (hΔ ⟨axialSliceDomain_arctanDomain_subset subset_union_right hq, hq0⟩).trans
      (arctanFueter_eqOn₂ hm hq)
  set β : ℕ → ℝ := fun k => euclideanCliffordCoordinateEquiv (2 * m + 1) (α₁ k) ∅ -
    euclideanCliffordCoordinateEquiv (2 * m + 1) (α₂ k) ∅
  -- on `ℝ ∖ {0}`: `(arctan − arctan')(x) + ∑ βₖ xᵏ = 0`
  have hreal : ∀ x : ℝ, x ≠ 0 →
      (arctanBranch x - arctanBranch' x).re + ∑ k ∈ Finset.range (2 * m), β k * x ^ k = 0 := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_arctanDomain_of_re_ne (z := (x : ℂ)) (by simpa using hx)
    have e := congrArg (fun c => euclideanCliffordCoordinateEquiv (2 * m + 1) c ∅)
      ((h₁ x hx1).symm.trans (h₂ x hx2))
    simp only [coord_empty_add_sum] at e
    simp only [β, sub_re, sub_mul, Finset.sum_sub_distrib]
    linear_combination e
  set cp := (arctanBranch 1 - arctanBranch' 1).re
  set cn := (arctanBranch (-1) - arctanBranch' (-1)).re
  set P : Polynomial ℝ := Polynomial.C cp +
    ∑ k ∈ Finset.range (2 * m), Polynomial.C (β k) * Polynomial.X ^ k
  have hPeval : ∀ x, P.eval x = cp + ∑ k ∈ Finset.range (2 * m), β k * x ^ k := fun x => by
    simp [P, Polynomial.eval_finsetSum]
  have hP : P = 0 := by
    have hroot : Set.Ioi (0 : ℝ) ⊆ {x | P.IsRoot x} := fun x hx => by
      have hx' : (0 : ℝ) < x := hx
      show P.eval x = 0
      rw [hPeval, ← hreal x hx'.ne', arctanBranch_sub_eq_of_re_pos (by simpa using hx')]
    exact Polynomial.eq_zero_of_infinite_isRoot P ((Set.Ioi_infinite 0).mono hroot)
  have hneg := hreal (-1) (by norm_num)
  have hm1 := hPeval (-1)
  rw [hP, Polynomial.eval_zero] at hm1
  push_cast at hneg
  rw [arctanBranch_sub_eq_of_re_neg (by simp)] at hneg
  -- `cp − cn = 4 arctan 1 ≠ 0`
  have hdiff : cp - cn = 4 * (arctanBranch 1).re := by
    simp only [cp, cn, arctanBranch', inv_one, inv_neg, arctanBranch_neg_one, sub_re, neg_re,
      ofReal_re]
    ring
  have h1 : (arctanBranch 1).re ≠ 0 := fun h => arctanBranch_one_ne_zero
    (Complex.ext h (by simpa using im_arctanBranch_ofReal 1))
  have : cp - cn = 0 := by linarith
  exact h1 (by linarith)

/-- **[DDG23b, Remark 7.17] fails on `ℂ ∖ {±i}`**: for odd `n = 2m + 1 ≥ 3`, on the axially symmetric
slice domain `Ω_D`, `D = ℂ ∖ {i, −i}` (open, connected, symmetric, meeting `ℝ`; its upper half
`D ∩ {Im z > 0}` is the punctured half plane, not simply connected), the axially monogenic
`g = τ(arctan) = Δᵐ S_C[arctan]` — well defined although `arctan` has no intrinsic branch on `D`,
the two branches differing by the constant `π`, which `Δᵐ` kills — is not `Δᵐ f` for any `f`
slice monogenic on `Ω_D`, even off the axis. -/
theorem exists_not_smoothCKLaplacian_iterate_eq_of_ne_I (hm : 1 ≤ m) :
    ∃ g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
      SmoothCKMonogenicOnNhd g (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}) ∧
      (∃ a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ,
        EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
          euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I})) ∧
      ∀ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        IsSliceMonogenicOn f (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I}) →
          ¬EqOn (smoothCKLaplacian^[m] f) g
            (axialSliceDomain {z : ℂ | z ≠ I ∧ z ≠ -I} ∩ {p | p.2 ≠ 0}) :=
  ⟨arctanFueter m, smoothCKMonogenicOnNhd_arctanFueter hm, ⟨_, _, fun p _ => arctanFueter_eq_sum p⟩,
    fun _ hf hΔ => not_smoothCKLaplacian_iterate_eq_arctanFueter hm hf hΔ⟩

private theorem isOpen_ne_I : IsOpen {z : ℂ | z ≠ I ∧ z ≠ -I} := by
  rw [← arctanDomain_union]; exact isOpen_arctanDomain.union isOpen_arctanDomain'

private theorem isPreconnected_ne_I : IsPreconnected {z : ℂ | z ≠ I ∧ z ≠ -I} := by
  rw [← arctanDomain_union]
  exact IsPreconnected.union _ one_mem_arctanDomain one_mem_arctanDomain'
    isPreconnected_arctanDomain isPreconnected_arctanDomain'

private theorem symm_ne_I : ∀ z ∈ {z : ℂ | z ≠ I ∧ z ≠ -I}, conj z ∈ {z : ℂ | z ≠ I ∧ z ≠ -I} :=
  fun z hz => ⟨fun h => hz.2 (by rw [← conj_conj z, h, conj_I]),
    fun h => hz.1 (by rw [← conj_conj z, h, map_neg, conj_I, neg_neg])⟩

private theorem zero_mem_ne_I : ((0 : ℝ) : ℂ) ∈ {z : ℂ | z ≠ I ∧ z ≠ -I} :=
  ⟨fun h => by simpa using congrArg Complex.im h, fun h => by simpa using congrArg Complex.im h⟩

/-- **The punctured upper half plane `{Im z > 0} ∖ {i}` is not simply connected**, read off the
inverse Fueter–Sce theorem: if it were, `τ(arctan)` would have a slice monogenic Fueter–Sce
primitive on `Ω_{ℂ∖{±i}}` (`exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_isSimplyConnected`),
which it has not (`exists_not_smoothCKLaplacian_iterate_eq_of_ne_I`). -/
theorem not_isSimplyConnected_ne_I_inter_upper :
    ¬IsSimplyConnected ({z : ℂ | z ≠ I ∧ z ≠ -I} ∩ {z : ℂ | 0 < z.im}) := fun hsc => by
  obtain ⟨g, hg, ⟨a, b, hax⟩, hno⟩ := exists_not_smoothCKLaplacian_iterate_eq_of_ne_I (m := 1) le_rfl
  obtain ⟨f, hf, hΔ⟩ := exists_isSliceMonogenicOn_smoothCKLaplacian_iterate_eq_of_isSimplyConnected
    1 isOpen_ne_I isPreconnected_ne_I symm_ne_I zero_mem_ne_I (Or.inr hsc) hg hax
  exact hno f hf (hΔ.mono inter_subset_left)

/-- **[DDG23b, Remark 7.17] as printed fails for `τ_{M+1}`**: it is not true that on every axially
symmetric slice domain `Ω_D` every axially monogenic `g` is `τ_{M+1}(f)` for a slice polyanalytic
`f`; `n = 3`, `M = 0`, `D = ℂ ∖ {±i}`, `g = τ(arctan)` is a counterexample
(`exists_not_smoothCKLaplacian_iterate_eq_of_ne_I`). -/
theorem not_forall_exists_polyFueterSceTau_eq :
    ¬∀ (m M : ℕ) (D : Set ℂ), IsOpen D → IsPreconnected D → (∀ z ∈ D, conj z ∈ D) →
      ∀ x₀ : ℝ, (x₀ : ℂ) ∈ D →
      ∀ g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        SmoothCKMonogenicOnNhd g (axialSliceDomain D) →
      ∀ a b : Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ,
        EqOn g (fun p => ∑ S, smoothAxial (2 * m + 1) (a S) (b S) p *
          euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D) →
      ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
          EqOn (polyFueterSceTau M m f) g (axialSliceDomain D ∩ {p | p.2 ≠ 0}) := by
  intro h
  obtain ⟨g, hg, ⟨a, b, hax⟩, hno⟩ := exists_not_smoothCKLaplacian_iterate_eq_of_ne_I (m := 1) le_rfl
  obtain ⟨f, hf, hτ⟩ := h 1 0 _ isOpen_ne_I isPreconnected_ne_I symm_ne_I 0 zero_mem_ne_I g hg a b hax
  obtain ⟨fs, hfs, hfe⟩ := (isSlicePolyanalyticOn_iff (by norm_num) isOpen_ne_I isPreconnected_ne_I
    symm_ne_I zero_mem_ne_I).1 hf
  have hW : IsOpen (axialSliceDomain (n := 2 * 1 + 1) {z : ℂ | z ≠ I ∧ z ≠ -I} ∩ {p | p.2 ≠ 0}) :=
    (isOpen_axialSliceDomain isOpen_ne_I symm_ne_I).inter
      (isOpen_ne_fun continuous_snd continuous_const)
  refine hno (fs 0) (hfs 0) fun p hp => ?_
  rw [← hτ hp, polyFueterSceTau, Function.iterate_zero]
  exact smoothCKLaplacian_iterate_congr hW (fun q hq => by simp [hfe hq.1]) 1 hp

/-- **[DDG23b, Remark 7.17] as printed fails for `C_{M+1}`**: it is not true that on every axially
symmetric slice domain `Ω_D` every polyanalytic monogenic `g = ∑_{k≤M} x₀ᵏ gₖ` is `C_{M+1}(f)` for a
slice polyanalytic `f`; `n = 3`, `M = 0`, `D = ℂ ∖ {±i}`, `g = τ(arctan)` is a counterexample. -/
theorem not_forall_exists_polyFueterSceC_eq :
    ¬∀ (m M : ℕ) (D : Set ℂ), IsOpen D → IsPreconnected D → (∀ z ∈ D, conj z ∈ D) →
      ∀ x₀ : ℝ, (x₀ : ℂ) ∈ D →
      ∀ gs : Fin (M + 1) → ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        (∀ k, SmoothCKMonogenicOnNhd (gs k) (axialSliceDomain D)) →
      ∀ a b : Fin (M + 1) → Finset (Fin (2 * m + 1)) → ℝ × ℝ → ℝ,
        (∀ k, EqOn (gs k) (fun p => ∑ S, smoothAxial (2 * m + 1) (a k S) (b k S) p *
          euclideanCliffordBasis (2 * m + 1) S) (axialSliceDomain D)) →
      ∀ g : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        EqOn g (fun p => ∑ k : Fin (M + 1), p.1 ^ (k : ℕ) • gs k p) (axialSliceDomain D) →
      ∃ f : ℝ × EuclideanPoint (2 * m + 1) → EuclideanCliffordAlgebra (2 * m + 1),
        IsSlicePolyanalyticOn M f (axialSliceDomain D) ∧
          EqOn (polyFueterSceC D M m f) g (axialSliceDomain D) := by
  intro h
  obtain ⟨g, hg, ⟨a, b, hax⟩, hno⟩ := exists_not_smoothCKLaplacian_iterate_eq_of_ne_I (m := 1) le_rfl
  obtain ⟨f, hf, hC⟩ := h 1 0 _ isOpen_ne_I isPreconnected_ne_I symm_ne_I 0 zero_mem_ne_I
    (fun _ => g) (fun _ => hg) (fun _ => a) (fun _ => b) (fun _ => hax) g (fun p _ => by simp)
  obtain ⟨fs, hfs, hfe⟩ := (isSlicePolyanalyticOn_iff (by norm_num) isOpen_ne_I isPreconnected_ne_I
    symm_ne_I zero_mem_ne_I).1 hf
  refine hno (fs 0) (hfs 0) fun p hp => ?_
  rw [← hC hp.1, eqOn_polyFueterSceC isOpen_ne_I symm_ne_I hfs hfe hp.1]
  simp

end Counterexample

end CliffordAnalysis
