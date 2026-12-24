/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.PolarAxialMonogenic
public import ClassicalAnalysis.Calculus.PlanarVekua

/-!
# Axial functions in the radial variable `r = |x|`

[PS10] writes the axial functions of `ℝ^{m+1}` off the axis as `(u(x₀, r) + ω v(x₀, r)) Q(x)`,
`r = |x|`, `ω = x/r`, with `u`, `v` functions on an open set `Ξ` of the half plane
`{(t₁, t₂) : t₂ > 0}` (`radialAxialMul`); the library's axial functions are
`(a(x₀, |x|²) + x b(x₀, |x|²)) Q(x)` (`smoothAxialMul`).  They are the same functions, with
`a(t, s) = u(t, √s)` and `b(t, s) = v(t, √s)/√s` (`radialA`, `radialB`,
`radialAxialMul_eq_smoothAxialMul`), on `Ω̃ = {(x₀, x) : (x₀, |x|) ∈ Ξ}` (`radialAxialDomain`), the
`axialDomain` of the open set `{(t, s) : s > 0, (t, √s) ∈ Ξ}` (`radialDomain`).

The dictionary between the operators: for `u`, `v` smooth on `Ξ` and `t ∈ Ξ`,

* `(Δ_z + cD) u (t) = L_{1+c} a (t₁, t₂²)` (`planeRadialLaplacian_eq_axialRadialLaplacian`), and
* `(Δ_z + cD̄) v (t) = t₂ L_{3+c} b (t₁, t₂²)` (`planeRadialLaplacian'_eq_axialRadialLaplacian`),

`L_ν` the radial Laplacians of `Axial/FueterSce.lean`.  With the Laplacian of `ℝ^{m+1}` on
`(a + xb) Pₖ` being `(L_{m+2k} a + x L_{m+2k+2} b) Pₖ`, this is [PS10, (1)–(2)]: `Δ` acts on
`(u + ωv) Pₖ` as `Δ_z + (2k + m − 1) D` on `u` and `Δ_z + (2k + m − 1) D̄` on `v`
(`smoothCKLaplacian_iterate_radialAxialMul`).  The Vekua-type system
`∂ₜ₁u − ∂ₜ₂v = ((ν − 1)/t₂) v`, `∂ₜ₁v + ∂ₜ₂u = 0` is the axial Cauchy–Riemann system of weight `ν`
for `(a, b)` (`axialCauchyRiemannOn_radialA_radialB`), hence monogenicity of `(u + ωv) Pₖ` for
`ν = m + 2k` (`smoothCKMonogenicOnNhd_radialAxialMul`); with no system, `(∂₀ + ∂ₓ)[(u + ωv) Q] =
((∂ₜ₁u − ∂ₜ₂v − ((m + 2λ − 1)/t₂) v) + ω (∂ₜ₁v + ∂ₜ₂u)) Q` (`smoothCKDirac_radialAxialMul`, the
display of the proof of [PS11, Lemma 3]).

The chain rule is taken in the direction `t ↦ (t₁, t₂²)`, polynomial: on `Ξ`,
`u(t) = a(t₁, t₂²)` and `v(t) = t₂ b(t₁, t₂²)` (`sqPull`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## The coefficients -/

/-- The point `(t₁, t₂)` of the plane. -/
abbrev radialPlanePoint (t₁ t₂ : ℝ) : Fin 2 → ℝ := ![t₁, t₂]

private theorem radialPlanePoint_eta (t : Fin 2 → ℝ) : radialPlanePoint (t 0) (t 1) = t := by
  ext i; fin_cases i <;> rfl

/-- The open set `{(t, s) : s > 0, (t, √s) ∈ Ξ}` of the `(x₀, |x|²)`-plane. -/
def radialDomain (Ξ : Set (Fin 2 → ℝ)) : Set (ℝ × ℝ) :=
  {q | 0 < q.2 ∧ radialPlanePoint q.1 (Real.sqrt q.2) ∈ Ξ}

/-- `a(t, s) = u(t, √s)`. -/
def radialA (u : (Fin 2 → ℝ) → ℝ) (q : ℝ × ℝ) : ℝ := u (radialPlanePoint q.1 (Real.sqrt q.2))

/-- `b(t, s) = v(t, √s)/√s`. -/
def radialB (v : (Fin 2 → ℝ) → ℝ) (q : ℝ × ℝ) : ℝ :=
  v (radialPlanePoint q.1 (Real.sqrt q.2)) / Real.sqrt q.2

/-- The pull-back `g(t₁, t₂²)` of a coefficient. -/
def sqPull (g : ℝ × ℝ → ℝ) (t : Fin 2 → ℝ) : ℝ := g (t 0, t 1 ^ 2)

variable {Ξ : Set (Fin 2 → ℝ)}

private theorem contDiffOn_planePoint_sqrt {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (fun q : ℝ × ℝ => radialPlanePoint q.1 (Real.sqrt q.2)) {q | 0 < q.2} := by
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i
  · exact contDiff_fst.contDiffOn
  · exact fun q hq => ((Real.contDiffAt_sqrt (ne_of_gt hq)).comp q contDiffAt_snd).contDiffWithinAt

private theorem isOpen_radialDomain (hΞ : IsOpen Ξ) : IsOpen (radialDomain Ξ) :=
  (contDiffOn_planePoint_sqrt (k := 0)).continuousOn.isOpen_inter_preimage
    (isOpen_lt continuous_const continuous_snd) hΞ

theorem contDiffOn_radialA {k : WithTop ℕ∞} {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ k u Ξ) :
    ContDiffOn ℝ k (radialA u) (radialDomain Ξ) :=
  hu.comp (contDiffOn_planePoint_sqrt.mono fun _ hq => hq.1) fun _ hq => hq.2

theorem contDiffOn_radialB {k : WithTop ℕ∞} {v : (Fin 2 → ℝ) → ℝ} (hv : ContDiffOn ℝ k v Ξ) :
    ContDiffOn ℝ k (radialB v) (radialDomain Ξ) := by
  have hs : ContDiffOn ℝ k (fun q : ℝ × ℝ => Real.sqrt q.2) (radialDomain Ξ) := fun q hq =>
    ((Real.contDiffAt_sqrt (ne_of_gt hq.1)).comp q contDiffAt_snd).contDiffWithinAt
  exact (contDiffOn_radialA hv).div hs fun q hq => (Real.sqrt_pos.2 hq.1).ne'

/-- On the half plane, `(t₁, t₂²)` lies in `radialDomain Ξ`. -/
private theorem sq_mem_radialDomain (hpos : ∀ t ∈ Ξ, 0 < t 1) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    (t 0, t 1 ^ 2) ∈ radialDomain Ξ := by
  refine ⟨by positivity [hpos t ht], ?_⟩
  rw [Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta]
  exact ht

private theorem sqPull_radialA (hpos : ∀ t ∈ Ξ, 0 < t 1) {u : (Fin 2 → ℝ) → ℝ} :
    EqOn u (sqPull (radialA u)) Ξ := fun t ht => by
  simp only [sqPull, radialA, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta]

private theorem mul_sqPull_radialB (hpos : ∀ t ∈ Ξ, 0 < t 1) {v : (Fin 2 → ℝ) → ℝ} :
    EqOn v (fun t => 1 * t 1 * sqPull (radialB v) t) Ξ := fun t ht => by
  simp only [sqPull, radialB, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta]
  field_simp [(hpos t ht).ne']

/-! ## The chain rule for `t ↦ (t₁, t₂²)` -/

private theorem hasFDerivAt_sq (t : Fin 2 → ℝ) :
    HasFDerivAt (fun t : Fin 2 → ℝ => (t 0, t 1 ^ 2))
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).prod
        ((2 * t 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) t := by
  refine (hasFDerivAt_apply (𝕜 := ℝ) 0 t).prodMk ?_
  have h := (hasFDerivAt_apply (𝕜 := ℝ) 1 t).mul (hasFDerivAt_apply (𝕜 := ℝ) 1 t)
  convert h using 1
  · funext s; simp [sq]
  · rw [two_mul, add_smul]

private theorem coordDeriv_sqPull {g : ℝ × ℝ → ℝ} {t : Fin 2 → ℝ}
    (hg : DifferentiableAt ℝ g (t 0, t 1 ^ 2)) :
    coordDeriv 0 (sqPull g) t = axialTimeDeriv g (t 0, t 1 ^ 2) ∧
      coordDeriv 1 (sqPull g) t = 2 * t 1 * axialRadialDeriv g (t 0, t 1 ^ 2) := by
  have h := hg.hasFDerivAt.comp t (hasFDerivAt_sq t)
  have he : sqPull g = g ∘ fun t : Fin 2 → ℝ => (t 0, t 1 ^ 2) := rfl
  simp only [coordDeriv, he, h.fderiv, axialTimeDeriv, axialRadialDeriv]
  refine ⟨by simp, ?_⟩
  simp
  rw [show ((0 : ℝ), 2 * t 1) = (2 * t 1) • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, smul_eq_mul]

/-- The product rule for `t₂ f`. -/
private theorem coordDeriv_coord_mul (k : ℝ) {f : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ}
    (hf : DifferentiableAt ℝ f t) :
    coordDeriv 0 (fun s => k * s 1 * f s) t = k * t 1 * coordDeriv 0 f t ∧
      coordDeriv 1 (fun s => k * s 1 * f s) t = k * f t + k * t 1 * coordDeriv 1 f t := by
  have hc : HasFDerivAt (fun s : Fin 2 → ℝ => k * s 1)
      (k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) t :=
    (hasFDerivAt_apply (𝕜 := ℝ) 1 t).const_mul k
  have h : HasFDerivAt (fun s => k * s 1 * f s) _ t := hc.mul hf.hasFDerivAt
  simp only [coordDeriv]
  rw [h.fderiv]
  constructor
  · simp
  · simp; ring

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
include hΞ hpos

private theorem differentiableAt_sqPull {k : WithTop ℕ∞} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (radialDomain Ξ)) {t : Fin 2 → ℝ} (ht : t ∈ Ξ)
    (hk : 1 ≤ k := by simp) : DifferentiableAt ℝ g (t 0, t 1 ^ 2) :=
  (hg.contDiffAt ((isOpen_radialDomain hΞ).mem_nhds (sq_mem_radialDomain hpos ht))).differentiableAt
    (ne_of_gt (lt_of_lt_of_le zero_lt_one hk))

private theorem differentiableAt_sqPull' {k : WithTop ℕ∞} {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ k g (radialDomain Ξ)) {t : Fin 2 → ℝ} (ht : t ∈ Ξ)
    (hk : 1 ≤ k := by simp) : DifferentiableAt ℝ (sqPull g) t :=
  (differentiableAt_sqPull hΞ hpos hg ht hk).comp t (hasFDerivAt_sq t).differentiableAt

private theorem eqOn_coordDeriv_zero_sqPull {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (radialDomain Ξ)) :
    EqOn (coordDeriv 0 (sqPull g)) (sqPull (axialTimeDeriv g)) Ξ := fun _ ht =>
  (coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos hg ht)).1

private theorem eqOn_coordDeriv_one_sqPull {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (radialDomain Ξ)) :
    EqOn (coordDeriv 1 (sqPull g)) (fun t => 2 * t 1 * sqPull (axialRadialDeriv g) t) Ξ :=
  fun _ ht => (coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos hg ht)).2

/-- `Δ_z` of a pull-back: `Δ_z g(t₁, t₂²) = L₁ g (t₁, t₂²)`, and `D g(t₁, t₂²) = 2 ∂_s g`. -/
private theorem planarLaplacian_sqPull {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ 2 g (radialDomain Ξ))
    {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    planarLaplacian (sqPull g) t = axialRadialLaplacian 1 g (t 0, t 1 ^ 2) := by
  have hU := isOpen_radialDomain hΞ
  have hgt : ContDiffOn ℝ 1 (axialTimeDeriv g) (radialDomain Ξ) :=
    (hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hgs : ContDiffOn ℝ 1 (axialRadialDeriv g) (radialDomain Ξ) :=
    (hg.fderiv_of_isOpen hU (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hg1 : ContDiffOn ℝ 1 g (radialDomain Ξ) := hg.of_le (by norm_num)
  have e00 : coordDeriv 0 (coordDeriv 0 (sqPull g)) t =
      axialTimeDeriv (axialTimeDeriv g) (t 0, t 1 ^ 2) := by
    rw [coordDeriv_congr hΞ 0 (eqOn_coordDeriv_zero_sqPull hΞ hpos hg1) ht,
      eqOn_coordDeriv_zero_sqPull hΞ hpos hgt ht]
    rfl
  have e11 : coordDeriv 1 (coordDeriv 1 (sqPull g)) t = 2 * axialRadialDeriv g (t 0, t 1 ^ 2) +
      2 * t 1 * (2 * t 1 * axialRadialDeriv (axialRadialDeriv g) (t 0, t 1 ^ 2)) := by
    rw [coordDeriv_congr hΞ 1 (eqOn_coordDeriv_one_sqPull hΞ hpos hg1) ht,
      (coordDeriv_coord_mul 2 (differentiableAt_sqPull' hΞ hpos hgs ht)).2,
      eqOn_coordDeriv_one_sqPull hΞ hpos hgs ht]
    rfl
  rw [planarLaplacian, e00, e11, axialRadialLaplacian]
  ring

omit hpos in
/-- `Δ_z (t₂ W) = t₂ Δ_z W + 2 ∂ₜ₂ W` and `D̄ (t₂ W) = ∂ₜ₂ W` on `Ξ`, for `W` smooth on `Ξ`. -/
private theorem planarLaplacian_coord_mul (hpos : ∀ t ∈ Ξ, 0 < t 1) {W : (Fin 2 → ℝ) → ℝ}
    (hW : ContDiffOn ℝ 2 W Ξ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    planarLaplacian (fun s => 1 * s 1 * W s) t =
      t 1 * planarLaplacian W t + 2 * coordDeriv 1 W t ∧
    derivInvCoord 1 (fun s => 1 * s 1 * W s) t = coordDeriv 1 W t := by
  have hd : ∀ {w : (Fin 2 → ℝ) → ℝ}, ContDiffOn ℝ 1 w Ξ → ∀ {s}, s ∈ Ξ →
      DifferentiableAt ℝ w s := fun hw _ hs =>
    (hw.contDiffAt (hΞ.mem_nhds hs)).differentiableAt (by simp)
  have hW' : ContDiffOn ℝ 1 W Ξ := hW.of_le (by norm_num)
  have hW0 : ContDiffOn ℝ 1 (coordDeriv 0 W) Ξ :=
    (hW.fderiv_of_isOpen hΞ (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hW1 : ContDiffOn ℝ 1 (coordDeriv 1 W) Ξ :=
    (hW.fderiv_of_isOpen hΞ (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have hY0 : EqOn (coordDeriv 0 fun s => 1 * s 1 * W s)
      (fun s => 1 * s 1 * coordDeriv 0 W s) Ξ := fun s hs =>
    (coordDeriv_coord_mul 1 (hd hW' hs)).1
  have hY1 : EqOn (coordDeriv 1 fun s => 1 * s 1 * W s)
      (fun s => W s + 1 * s 1 * coordDeriv 1 W s) Ξ := fun s hs => by
    rw [(coordDeriv_coord_mul 1 (hd hW' hs)).2]; ring
  have hprod : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => 1 * s 1 * coordDeriv 1 W s) t :=
    ((differentiableAt_const _).mul (differentiableAt_apply 1 t)).mul (hd hW1 ht)
  have hsum : coordDeriv 1 (fun s => W s + 1 * s 1 * coordDeriv 1 W s) t =
      coordDeriv 1 W t + coordDeriv 1 (fun s => 1 * s 1 * coordDeriv 1 W s) t := by
    change fderiv ℝ (fun s => W s + 1 * s 1 * coordDeriv 1 W s) t (Pi.single 1 1) =
      fderiv ℝ W t (Pi.single 1 1) +
        fderiv ℝ (fun s => 1 * s 1 * coordDeriv 1 W s) t (Pi.single 1 1)
    rw [fderiv_fun_add (hd hW' ht) hprod]
    rfl
  refine ⟨?_, ?_⟩
  · simp only [planarLaplacian]
    rw [coordDeriv_congr hΞ 0 hY0 ht, (coordDeriv_coord_mul 1 (hd hW0 ht)).1,
      coordDeriv_congr hΞ 1 hY1 ht, hsum, (coordDeriv_coord_mul 1 (hd hW1 ht)).2]
    ring
  · refine coordDeriv_congr hΞ 1 (fun s hs => ?_) ht
    simp only
    field_simp [(hpos s hs).ne']

/-! ## The radial Laplacians -/

/-- **[PS10, (1)] in the coefficients**: `(Δ_z + cD) u (t) = L_{1+c} a (t₁, t₂²)` for
`a = radialA u`. -/
theorem planeRadialLaplacian_eq_axialRadialLaplacian {u : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ξ) (c : ℝ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    planeRadialLaplacian c u t = axialRadialLaplacian (1 + c) (radialA u) (t 0, t 1 ^ 2) := by
  have ha : ContDiffOn ℝ 2 (radialA u) _ := contDiffOn_radialA hu
  have hE := sqPull_radialA hpos (u := u)
  rw [planeRadialLaplacian_congr hΞ hE c ht]
  simp only [planeRadialLaplacian, Pi.add_apply, Pi.smul_apply, smul_eq_mul, invCoordDeriv,
    planarLaplacian_sqPull hΞ hpos ha ht,
    eqOn_coordDeriv_one_sqPull hΞ hpos (ha.of_le (by norm_num)) ht,
    axialRadialLaplacian, sqPull]
  field_simp [(hpos t ht).ne']
  ring

/-- **[PS10, (2)] in the coefficients**: `(Δ_z + cD̄) v (t) = t₂ L_{3+c} b (t₁, t₂²)` for
`b = radialB v`. -/
theorem planeRadialLaplacian'_eq_axialRadialLaplacian {v : (Fin 2 → ℝ) → ℝ}
    (hv : ContDiffOn ℝ 2 v Ξ) (c : ℝ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    planeRadialLaplacian' c v t =
      t 1 * axialRadialLaplacian (3 + c) (radialB v) (t 0, t 1 ^ 2) := by
  have hb : ContDiffOn ℝ 2 (radialB v) _ := contDiffOn_radialB hv
  have hW : ContDiffOn ℝ 2 (sqPull (radialB v)) Ξ :=
    hb.comp (((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).prodMk
      ((contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 1).pow 2)).contDiffOn)
      fun s hs => sq_mem_radialDomain hpos hs
  have hE := mul_sqPull_radialB hpos (v := v)
  obtain ⟨h1, h2⟩ := planarLaplacian_coord_mul hΞ hpos hW ht
  rw [planeRadialLaplacian'_congr hΞ hE c ht]
  simp only [planeRadialLaplacian', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h1, h2, planarLaplacian_sqPull hΞ hpos hb ht,
    eqOn_coordDeriv_one_sqPull hΞ hpos (hb.of_le (by norm_num)) ht]
  simp only [axialRadialLaplacian, sqPull]
  ring

/-- **The Vekua-type system is the axial Cauchy–Riemann system**: if `∂ₜ₁A − ∂ₜ₂B = ((ν − 1)/t₂) B`
and `∂ₜ₁B + ∂ₜ₂A = 0` on `Ξ`, then `(radialA A, radialB B)` has weight `ν` on `radialDomain Ξ`. -/
theorem axialCauchyRiemannOn_radialA_radialB {A B : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ ∞ A Ξ)
    (hB : ContDiffOn ℝ ∞ B Ξ) (ν : ℝ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (ν - 1) / t 1 * B t)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + coordDeriv 1 A t = 0) :
    AxialCauchyRiemannOn ν (radialA A) (radialB B) (radialDomain Ξ) := by
  have ha : ContDiffOn ℝ ∞ (radialA A) _ := contDiffOn_radialA hA
  have hb : ContDiffOn ℝ ∞ (radialB B) _ := contDiffOn_radialB hB
  have hEA := sqPull_radialA hpos (u := A)
  have hEB := mul_sqPull_radialB hpos (v := B)
  have key : ∀ q ∈ radialDomain Ξ, ∃ t ∈ Ξ, (t 0, t 1 ^ 2) = q := fun q hq =>
    ⟨radialPlanePoint q.1 (Real.sqrt q.2), hq.2, by simp [Real.sq_sqrt hq.1.le]⟩
  have hd := fun {s} (hs : s ∈ Ξ) => differentiableAt_sqPull' hΞ hpos hb hs
  refine ⟨fun q hq => ?_, fun q hq => ?_⟩
  · obtain ⟨t, ht, rfl⟩ := key q hq
    have e := h₁ t ht
    rw [coordDeriv_congr hΞ 0 hEA ht, coordDeriv_congr hΞ 1 hEB ht,
      (coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos ha ht)).1,
      (coordDeriv_coord_mul 1 (hd ht)).2, (coordDeriv_sqPull
        (differentiableAt_sqPull hΞ hpos hb ht)).2, hEB ht] at e
    simp only [sqPull] at e
    have h1 := (hpos t ht).ne'
    field_simp at e
    linear_combination e
  · obtain ⟨t, ht, rfl⟩ := key q hq
    have e := h₂ t ht
    rw [coordDeriv_congr hΞ 0 hEB ht, coordDeriv_congr hΞ 1 hEA ht,
      (coordDeriv_coord_mul 1 (hd ht)).1, (coordDeriv_sqPull
        (differentiableAt_sqPull hΞ hpos hb ht)).1, (coordDeriv_sqPull
        (differentiableAt_sqPull hΞ hpos ha ht)).2] at e
    have h1 := (hpos t ht).ne'
    have : t 1 * (axialTimeDeriv (radialB B) (t 0, t 1 ^ 2) +
        2 * axialRadialDeriv (radialA A) (t 0, t 1 ^ 2)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h1
    · linear_combination h

omit hΞ hpos

/-! ## The axial functions `(u + ωv) Q` -/

variable {m : ℕ}

/-- **The axial function** `(u(x₀, r) + ω v(x₀, r)) Q(x)`, `r = |x|`, `ω = x/r`, of [PS10]. -/
def radialAxialMul (m : ℕ) (u v : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (p : ℝ × EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (u (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) • (1 : EuclideanCliffordAlgebra m) +
    v (radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2))) •
      ((Real.sqrt (euclideanNormSq p.2))⁻¹ • CliffordAlgebra.ι (euclideanQuadraticForm m) p.2)) *
    Q p.2

/-- **The domain** `Ω̃ = {(x₀, x) : (x₀, |x|) ∈ Ξ}`. -/
def radialAxialDomain (m : ℕ) (Ξ : Set (Fin 2 → ℝ)) : Set (ℝ × EuclideanPoint m) :=
  {p | radialPlanePoint p.1 (Real.sqrt (euclideanNormSq p.2)) ∈ Ξ}

/-- `(u + ωv) Q` is `(a + xb) Q` with `a = radialA u`, `b = radialB v`. -/
theorem radialAxialMul_eq_smoothAxialMul (u v : (Fin 2 → ℝ) → ℝ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    radialAxialMul m u v Q = smoothAxialMul m (radialA u) (radialB v) Q := by
  funext p
  simp only [radialAxialMul, smoothAxialMul, smoothAxial, radialA, radialB, smul_smul,
    div_eq_mul_inv]

theorem radialAxialDomain_eq (hpos : ∀ t ∈ Ξ, 0 < t 1) :
    radialAxialDomain m Ξ = axialDomain m (radialDomain Ξ) := by
  ext p
  refine ⟨fun hp => ⟨?_, hp⟩, fun hp => hp.2⟩
  have := hpos _ hp
  simp only [radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_zero] at this
  exact Real.sqrt_pos.1 this

theorem isOpen_radialAxialDomain (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1) :
    IsOpen (radialAxialDomain m Ξ) := by
  rw [radialAxialDomain_eq hpos]
  exact isOpen_axialDomain (isOpen_radialDomain hΞ)

/-- `(u + ωv) Q` is `C^k` on `Ω̃` when `u`, `v` are `C^k` on `Ξ` and `Q` is smooth. -/
theorem contDiffOn_ckCoordinates_radialAxialMul (hpos : ∀ t ∈ Ξ, 0 < t 1)
    {k : ℕ∞} {u v : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ k u Ξ) (hv : ContDiffOn ℝ k v Ξ)
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m} (hQ : CliffordSmooth Q) :
    ContDiffOn ℝ k (ckCoordinates (radialAxialMul m u v Q)) (radialAxialDomain m Ξ) := by
  rw [radialAxialMul_eq_smoothAxialMul, radialAxialDomain_eq hpos]
  exact contDiffOn_ckCoordinates_smoothAxialMul (contDiffOn_radialA hu) (contDiffOn_radialB hv) hQ

/-- `(u + ωv) Q` on `Ω̃` only depends on `u`, `v` on `Ξ`. -/
theorem radialAxialMul_congr {u v u' v' : (Fin 2 → ℝ) → ℝ} (hu : EqOn u u' Ξ) (hv : EqOn v v' Ξ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EqOn (radialAxialMul m u v Q) (radialAxialMul m u' v' Q) (radialAxialDomain m Ξ) :=
  fun p hp => by simp only [radialAxialMul, hu hp, hv hp]

variable (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
include hΞ hpos

omit hΞ hpos in
private theorem radial_point {q : ℝ × ℝ} (hq : q ∈ radialDomain Ξ) :
    ∃ t ∈ Ξ, (t 0, t 1 ^ 2) = q :=
  ⟨radialPlanePoint q.1 (Real.sqrt q.2), hq.2, by simp [Real.sq_sqrt hq.1.le]⟩

/-- `L_{1+c}ⁿ a = radialA ((Δ_z + cD)ⁿ u)` on `radialDomain Ξ`. -/
private theorem axialRadialLaplacian_iterate_radialA {u : (Fin 2 → ℝ) → ℝ} (hu : ContDiffOn ℝ ∞ u Ξ)
    (c : ℝ) (n : ℕ) :
    EqOn ((axialRadialLaplacian (1 + c))^[n] (radialA u))
      (radialA ((planeRadialLaplacian c)^[n] u)) (radialDomain Ξ) := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    obtain ⟨t, ht, rfl⟩ := radial_point hq
    have hn := (contDiffOn_planeRadialLaplacian_iterate hΞ (fun s hs => (hpos s hs).ne') hu c n).1
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      axialRadialLaplacian_eqOn _ (isOpen_radialDomain hΞ) ih hq,
      ← planeRadialLaplacian_eq_axialRadialLaplacian hΞ hpos (hn.of_le (by simp)) c ht]
    simp only [radialA, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta]

/-- `L_{3+c}ⁿ b = radialB ((Δ_z + cD̄)ⁿ v)` on `radialDomain Ξ`. -/
private theorem axialRadialLaplacian_iterate_radialB {v : (Fin 2 → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ξ)
    (c : ℝ) (n : ℕ) :
    EqOn ((axialRadialLaplacian (3 + c))^[n] (radialB v))
      (radialB ((planeRadialLaplacian' c)^[n] v)) (radialDomain Ξ) := by
  induction n with
  | zero => intro q _; rfl
  | succ n ih =>
    intro q hq
    obtain ⟨t, ht, rfl⟩ := radial_point hq
    have hn := (contDiffOn_planeRadialLaplacian_iterate hΞ (fun s hs => (hpos s hs).ne') hv c n).2
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      axialRadialLaplacian_eqOn _ (isOpen_radialDomain hΞ) ih hq]
    have e := planeRadialLaplacian'_eq_axialRadialLaplacian hΞ hpos (hn.of_le (by simp)) c ht
    simp only [radialB, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta, e]
    field_simp [(hpos t ht).ne']

/-- **[PS10, (1)–(2)], iterated**: on `Ω̃`, `Δⁿ [(u + ωv) Q] = ((Δ_z + cD)ⁿ u + ω (Δ_z + cD̄)ⁿ v) Q`
with `c = m + 2λ − 1`, for `Q` smooth monogenic with `E Q = λ Q`. -/
theorem smoothCKLaplacian_iterate_radialAxialMul {lam : ℝ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ ∞ u Ξ) (hv : ContDiffOn ℝ ∞ v Ξ)
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) (n : ℕ) :
    EqOn (smoothCKLaplacian^[n] (radialAxialMul m u v Q))
      (radialAxialMul m ((planeRadialLaplacian (m + 2 * lam - 1))^[n] u)
        ((planeRadialLaplacian' (m + 2 * lam - 1))^[n] v) Q) (radialAxialDomain m Ξ) := by
  intro p hp
  rw [radialAxialDomain_eq hpos] at hp
  rw [radialAxialMul_eq_smoothAxialMul, radialAxialMul_eq_smoothAxialMul,
    smoothCKLaplacian_iterate_smoothAxialMul_eqOn (isOpen_radialDomain hΞ) (contDiffOn_radialA hu)
      (contDiffOn_radialB hv) hQ hE n hp]
  refine smoothAxialMul_congr_apply Q ?_ ?_
  · have e := axialRadialLaplacian_iterate_radialA hΞ hpos hu (m + 2 * lam - 1) n hp
    rwa [show (1 : ℝ) + (m + 2 * lam - 1) = m + 2 * lam by ring] at e
  · have e := axialRadialLaplacian_iterate_radialB hΞ hpos hv (m + 2 * lam - 1) n hp
    rwa [show (3 : ℝ) + (m + 2 * lam - 1) = m + 2 * lam + 2 by ring] at e

/-- **[PS10, (1)–(2)] for `C²` coefficients**: on `Ω̃`,
`Δ [(u + ωv) Q] = ((Δ_z + cD) u + ω (Δ_z + cD̄) v) Q` with `c = m + 2λ − 1`, for `u`, `v` of class
`C²` on `Ξ` and `Q` smooth monogenic with `E Q = λ Q`. -/
theorem smoothCKLaplacian_radialAxialMul_of_contDiffOn_two {lam : ℝ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 2 u Ξ) (hv : ContDiffOn ℝ 2 v Ξ)
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    EqOn (smoothCKLaplacian (radialAxialMul m u v Q))
      (radialAxialMul m (planeRadialLaplacian (m + 2 * lam - 1) u)
        (planeRadialLaplacian' (m + 2 * lam - 1) v) Q) (radialAxialDomain m Ξ) := by
  intro p hp
  rw [radialAxialDomain_eq hpos] at hp
  have hq : (p.1, euclideanNormSq p.2) ∈ radialDomain Ξ := hp
  obtain ⟨a', ha', haa'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn (k := 2)
    (contDiffOn_radialA hu) (isOpen_radialDomain hΞ) hq
  obtain ⟨b', hb', hbb'⟩ := exists_contDiff_eventuallyEq_of_contDiffOn (k := 2)
    (contDiffOn_radialB hv) (isOpen_radialDomain hΞ) hq
  rw [radialAxialMul_eq_smoothAxialMul, radialAxialMul_eq_smoothAxialMul,
    smoothCKLaplacian_congr_of_eventuallyEq (smoothAxialMul_eventuallyEq_of_eventuallyEq haa' hbb'),
    smoothCKLaplacian_smoothAxialMul ha' hb' hQ hE]
  obtain ⟨t, ht, htq⟩ := radial_point hq
  refine smoothAxialMul_congr_apply Q ?_ ?_
  · rw [← (axialRadialLaplacian_eventuallyEq _ haa').eq_of_nhds, ← htq,
      show (m : ℝ) + 2 * lam = 1 + (m + 2 * lam - 1) by ring,
      ← planeRadialLaplacian_eq_axialRadialLaplacian hΞ hpos hu _ ht]
    simp only [radialA, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta]
    congr 1; ring
  · rw [← (axialRadialLaplacian_eventuallyEq _ hbb').eq_of_nhds, ← htq,
      show (m : ℝ) + 2 * lam + 2 = 3 + (m + 2 * lam - 1) by ring]
    have e := planeRadialLaplacian'_eq_axialRadialLaplacian hΞ hpos hv (m + 2 * lam - 1) ht
    simp only [radialB, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta, e]
    field_simp [(hpos t ht).ne']

/-- **The Vekua-type system of weight `m + 2λ` gives monogenicity**: if
`∂ₜ₁A − ∂ₜ₂B = ((m + 2λ − 1)/t₂) B` and `∂ₜ₁B + ∂ₜ₂A = 0` on `Ξ`, then `(A + ωB) Q` is monogenic
on `Ω̃`, for `Q` smooth monogenic with `E Q = λ Q`. -/
theorem smoothCKMonogenicOnNhd_radialAxialMul {lam : ℝ} {A B : (Fin 2 → ℝ) → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ξ) (hB : ContDiffOn ℝ ∞ B Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 A t - coordDeriv 1 B t = (m + 2 * lam - 1) / t 1 * B t)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 B t + coordDeriv 1 A t = 0)
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    SmoothCKMonogenicOnNhd (radialAxialMul m A B Q) (radialAxialDomain m Ξ) := by
  rw [radialAxialMul_eq_smoothAxialMul, radialAxialDomain_eq hpos]
  exact smoothCKMonogenicOnNhd_smoothAxialMul
    (axialCauchyRiemannOn_radialA_radialB hΞ hpos hA hB _ (by simpa using h₁) h₂)
    (isOpen_radialDomain hΞ) (contDiffOn_radialA hA) (contDiffOn_radialB hB) hQ hE

/-- **The Cauchy–Riemann operator on `(u + ωv) Q`**, `u`, `v` of class `C¹`, no Vekua hypothesis: on
`Ω̃`,
`(∂₀ + ∂ₓ)[(u + ωv) Q] = ((∂ₜ₁u − ∂ₜ₂v − ((m + 2λ − 1)/t₂) v) + ω (∂ₜ₁v + ∂ₜ₂u)) Q`, for `Q`
smooth monogenic with `E Q = λ Q`. -/
theorem smoothCKDirac_radialAxialMul {lam : ℝ} {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ξ) (hv : ContDiffOn ℝ 1 v Ξ)
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m} (hQ : SmoothMonogenic Q)
    (hE : ∀ x, smoothEuler Q x = lam • Q x) :
    EqOn (smoothCKDirac (radialAxialMul m u v Q))
      (radialAxialMul m
        (fun t => coordDeriv 0 u t - coordDeriv 1 v t - (m + 2 * lam - 1) / t 1 * v t)
        (fun t => coordDeriv 0 v t + coordDeriv 1 u t) Q) (radialAxialDomain m Ξ) := by
  intro p hp
  have hp' : p ∈ axialDomain m (radialDomain Ξ) := by rwa [← radialAxialDomain_eq hpos]
  have ha := contDiffOn_radialA hu
  have hb := contDiffOn_radialB hv
  rw [radialAxialMul_eq_smoothAxialMul, radialAxialMul_eq_smoothAxialMul,
    smoothCKDirac_smoothAxialMul_of_contDiffOn (isOpen_radialDomain hΞ) ha hb hQ hE hp']
  obtain ⟨t, ht, htq⟩ := radial_point (hp' : (p.1, euclideanNormSq p.2) ∈ radialDomain Ξ)
  have h1 := (hpos t ht).ne'
  have da := coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos ha ht)
  have db := coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos hb ht)
  have dv := coordDeriv_coord_mul 1 (differentiableAt_sqPull' hΞ hpos hb ht)
  have c0u := coordDeriv_congr hΞ 0 (sqPull_radialA hpos (u := u)) ht
  have c1u := coordDeriv_congr hΞ 1 (sqPull_radialA hpos (u := u)) ht
  have c0v := coordDeriv_congr hΞ 0 (mul_sqPull_radialB hpos (v := v)) ht
  have c1v := coordDeriv_congr hΞ 1 (mul_sqPull_radialB hpos (v := v)) ht
  have sv := mul_sqPull_radialB hpos (v := v) ht
  refine smoothAxialMul_congr_apply Q ?_ ?_ <;> rw [← htq] <;>
    simp only [radialA, radialB, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta] <;>
    simp only [c0u, c1u, c0v, c1v, da.1, da.2, dv.1, dv.2, db.1, db.2, sv] <;>
    (try simp only [sqPull]) <;> field_simp
  ring

/-- **`∂₀` on `(u + ωv) Q`**: on `Ω̃`, `∂₀[(u + ωv) Q] = (∂ₜ₁u + ω ∂ₜ₁v) Q`. -/
theorem smoothCKTimeDerivative_radialAxialMul {u v : (Fin 2 → ℝ) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ξ) (hv : ContDiffOn ℝ 1 v Ξ)
    (Q : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EqOn (smoothCKTimeDerivative (radialAxialMul m u v Q))
      (radialAxialMul m (coordDeriv 0 u) (coordDeriv 0 v) Q) (radialAxialDomain m Ξ) := by
  intro p hp
  have hp' : p ∈ axialDomain m (radialDomain Ξ) := by rwa [← radialAxialDomain_eq hpos]
  have hq : (p.1, euclideanNormSq p.2) ∈ radialDomain Ξ := hp'
  have ha := contDiffOn_radialA hu
  have hb := contDiffOn_radialB hv
  obtain ⟨a', ha', haa'⟩ :=
    exists_contDiff_eventuallyEq_of_contDiffOn ha (isOpen_radialDomain hΞ) hq
  obtain ⟨b', hb', hbb'⟩ :=
    exists_contDiff_eventuallyEq_of_contDiffOn hb (isOpen_radialDomain hΞ) hq
  rw [radialAxialMul_eq_smoothAxialMul, radialAxialMul_eq_smoothAxialMul,
    smoothCKTimeDerivative_congr_of_eventuallyEq
      (smoothAxialMul_eventuallyEq_of_eventuallyEq haa' hbb'),
    smoothCKTimeDerivative_smoothAxialMul (ha'.differentiable (by simp))
      (hb'.differentiable (by simp))]
  obtain ⟨t, ht, htq⟩ := radial_point hq
  have da := coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos ha ht)
  have dv := coordDeriv_coord_mul 1 (differentiableAt_sqPull' hΞ hpos hb ht)
  have db := coordDeriv_sqPull (differentiableAt_sqPull hΞ hpos hb ht)
  have c0u := coordDeriv_congr hΞ 0 (sqPull_radialA hpos (u := u)) ht
  have c0v := coordDeriv_congr hΞ 0 (mul_sqPull_radialB hpos (v := v)) ht
  have h1 := (hpos t ht).ne'
  refine smoothAxialMul_congr_apply Q ?_ ?_
  · rw [← (axialTimeDeriv_eventuallyEq haa').eq_of_nhds, ← htq]
    simp only [radialA, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta, c0u, da.1]
  · rw [← (axialTimeDeriv_eventuallyEq hbb').eq_of_nhds, ← htq]
    simp only [radialB, Real.sqrt_sq (hpos t ht).le, radialPlanePoint_eta, c0v, dv.1, db.1]
    field_simp

end CliffordAnalysis
