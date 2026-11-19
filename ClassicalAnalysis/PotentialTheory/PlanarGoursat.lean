/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.PolyharmonicOperators
public import Mathlib.Analysis.Complex.Harmonic.Analytic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
public import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Biharmonic functions in the plane: Goursat, Almansi and the decompositions with `x` and `y`

For a real biharmonic `u` (`C⁴` with `Δ²u = 0`) on an open `Ω ⊆ ℂ` on which every holomorphic
function has a primitive — the property of simply connected regions that [BDDeSS12, (1)–(5)] use:

* `exists_differentiableOn_re_eq` — a harmonic function on `Ω` is the real part of a holomorphic
  one: a primitive of `∂ₓu − i∂ᵧu` (`HarmonicAt.differentiableAt_complex_partial`), adjusted by the
  locally constant `Re F − u`;
* `exists_eq_two_re_add` — **Goursat's representation** [BDDeSS12, (1), p. 1]
  `u = φ + φ̄ + z̄ψ + zψ̄ = 2 Re(φ + z̄ψ)`: for `Δu = Re G`, `ψ' = G/8` gives `Δ Re(z̄ψ) = 4 Re ψ'`;
* `exists_eq_add_re_mul_add_im_mul` — (2): `u = γ + xα + yβ`, `γ`, `α`, `β` harmonic, `α + iβ`
  holomorphic;
* `exists_eq_add_normSq_mul` — (3): `u = g₀ + (x² + y²)h₀`, `h₀ = Re H` with `(zH)' = G/4`
  (`dslope` of a primitive), `Δ(|z|²h₀) = 4(1 + E)h₀`;
* `exists_eq_add_re_mul`, `exists_eq_add_im_mul` — (4), (5): `u = g₁ + xh₁ = g₂ + yh₂`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology InnerProductSpace Laplacian Complex ComplexConjugate
open scoped ContDiff

namespace ClassicalAnalysis

variable {Ω : Set ℂ}

/-- The real part of a holomorphic function: its derivative is `v ↦ Re(v F')`. -/
theorem hasFDerivAt_re_comp {F : ℂ → ℂ} {z F' : ℂ} (hF : HasDerivAt F F' z) :
    HasFDerivAt (fun w => (F w).re)
      (reCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight F').restrictScalars ℝ)) z :=
  reCLM.hasFDerivAt.comp z (hF.hasFDerivAt.restrictScalars ℝ)

theorem fderiv_re_comp_apply {F : ℂ → ℂ} {z F' : ℂ} (hF : HasDerivAt F F' z) (v : ℂ) :
    fderiv ℝ (fun w => (F w).re) z v = (v * F').re := by
  rw [(hasFDerivAt_re_comp hF).fderiv]
  simp

theorem fderiv_im_comp_apply {F : ℂ → ℂ} {z F' : ℂ} (hF : HasDerivAt F F' z) (v : ℂ) :
    fderiv ℝ (fun w => (F w).im) z v = (v * F').im := by
  have h : HasFDerivAt (fun w => (F w).im)
      (imCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight F').restrictScalars ℝ)) z :=
    imCLM.hasFDerivAt.comp z (hF.hasFDerivAt.restrictScalars ℝ)
  rw [h.fderiv]
  simp

/-- A function holomorphic on an open set has harmonic real and imaginary parts there. -/
theorem harmonicOnNhd_re_of_differentiableOn (hΩ : IsOpen Ω) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F Ω) :
    HarmonicOnNhd (fun z => (F z).re) Ω ∧ HarmonicOnNhd (fun z => (F z).im) Ω :=
  ⟨fun z hz => (hF.analyticOnNhd hΩ z hz).harmonicAt_re,
    fun z hz => (hF.analyticOnNhd hΩ z hz).harmonicAt_im⟩

/-- **A harmonic function is the real part of a holomorphic one** on an open `Ω` where holomorphic
functions have primitives: a primitive `F₀` of `∂ₓu − i∂ᵧu` has `D(Re F₀) = Du`, so `Re F₀ − u` is
locally constant, and `F = F₀ − (Re F₀ − u)`. -/
theorem exists_differentiableOn_re_eq (hΩ : IsOpen Ω)
    (hprim : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (g z) z)
    {u : ℂ → ℝ} (hu : HarmonicOnNhd u Ω) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F Ω ∧ ∀ z ∈ Ω, (F z).re = u z := by
  set g : ℂ → ℂ := fun z => (fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ)
  obtain ⟨F₀, hF₀⟩ := hprim g fun z hz =>
    (HarmonicAt.differentiableAt_complex_partial (hu z hz)).differentiableWithinAt
  set c : ℂ → ℝ := fun z => (F₀ z).re - u z
  have hdu : ∀ z ∈ Ω, DifferentiableAt ℝ u z := fun z hz =>
    (hu z hz).1.differentiableAt (by norm_num)
  have hc0 : ∀ z ∈ Ω, fderiv ℝ c z = 0 := fun z hz => by
    have h1 : HasFDerivAt c (reCLM.comp (((ContinuousLinearMap.id ℂ ℂ).smulRight (g z)).restrictScalars ℝ)
        - fderiv ℝ u z) z := (hasFDerivAt_re_comp (hF₀ z hz)).sub (hdu z hz).hasFDerivAt
    rw [h1.fderiv]
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      apply Complex.ext <;> simp
    rw [hv, map_add, map_smul, map_smul]
    simp [g]
  have hcd : ∀ z ∈ Ω, DifferentiableAt ℝ c z := fun z hz =>
    ((hasFDerivAt_re_comp (hF₀ z hz)).differentiableAt).sub (hdu z hz)
  have hloc : ∀ z ∈ Ω, ∀ᶠ w in 𝓝 z, c w = c z := fun z hz => by
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩ z hz
    filter_upwards [Metric.ball_mem_nhds z hr] with w hw
    refine (convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun x hx => (hcd x (hrΩ hx)).differentiableWithinAt) (fun x hx => ?_) hw
      (Metric.mem_ball_self hr)
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hx, hc0 x (hrΩ hx)]
  refine ⟨fun z => F₀ z - (c z : ℂ), fun z hz => ?_, fun z hz => by simp [c]⟩
  have hev : (fun w => F₀ w - (c w : ℂ)) =ᶠ[𝓝 z] fun w => F₀ w - (c z : ℂ) := by
    filter_upwards [hloc z hz] with w hw
    rw [hw]
  exact ((hF₀ z hz).differentiableAt.sub_const _).congr_of_eventuallyEq hev |>.differentiableWithinAt

/-- `x = ⟨1, z⟩` and `y = ⟨i, z⟩`. -/
theorem re_eq_inner (z : ℂ) : z.re = inner ℝ (1 : ℂ) z := by
  simp [Complex.inner]

theorem im_eq_inner (z : ℂ) : z.im = inner ℝ I z := by
  simp [Complex.inner]

/-- `Δ Re(z̄ψ) = 4 Re ψ'` for `ψ` holomorphic: `Re(z̄ψ) = x Re ψ + y Im ψ`, `[Δ, x] = 2∂ₓ`,
`[Δ, y] = 2∂ᵧ` and `∂ₓ Re ψ = ∂ᵧ Im ψ = Re ψ'`. -/
theorem laplacian_re_conj_mul (hΩ : IsOpen Ω) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ Ω) {z : ℂ}
    (hz : z ∈ Ω) :
    Δ (fun w => (conj w * ψ w).re) z = 4 * (deriv ψ z).re := by
  obtain ⟨hre, him⟩ := harmonicOnNhd_re_of_differentiableOn hΩ hψ
  have hd : HasDerivAt ψ (deriv ψ z) z := (hψ.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
  have heq : (fun w => (conj w * ψ w).re) = (fun w => inner ℝ (1 : ℂ) w * (ψ w).re) +
      fun w => inner ℝ I w * (ψ w).im := by
    funext w; simp
  have h1 : ContDiffAt ℝ 2 (fun w => inner ℝ (1 : ℂ) w * (ψ w).re) z :=
    (innerSL ℝ (1 : ℂ)).contDiff.contDiffAt.mul (hre z hz).1
  have h2 : ContDiffAt ℝ 2 (fun w => inner ℝ I w * (ψ w).im) z :=
    (innerSL ℝ I).contDiff.contDiffAt.mul (him z hz).1
  rw [heq, h1.laplacian_add h2, laplacian_inner_mul _ (hre z hz).1,
    laplacian_inner_mul _ (him z hz).1, (hre z hz).2.self_of_nhds, (him z hz).2.self_of_nhds,
    fderiv_re_comp_apply hd, fderiv_im_comp_apply hd]
  simp only [Pi.zero_apply, mul_zero, zero_add, one_mul, I_re, I_im, zero_mul, one_mul,
    mul_im]
  ring

/-- Biharmonic: `Δu` is harmonic. -/
theorem harmonicOnNhd_laplacian_of_polyharmonicOn_two (hΩ : IsOpen Ω) {u : ℂ → ℝ}
    (hu : PolyharmonicOn 2 u Ω) : HarmonicOnNhd (Δ u) Ω :=
  (harmonicOnNhd_iff_polyharmonicOn_one hΩ).2 ⟨contDiffOn_laplacian_of_contDiffOn hΩ (k := 2)
    (by simpa using hu.1), fun y hy => by simpa using hu.2 y hy⟩

/-- A `C²` function with the Laplacian of a `C²` function `v` differs from `v` by a harmonic one. -/
theorem harmonicOnNhd_sub_of_laplacian_eq (hΩ : IsOpen Ω) {u v : ℂ → ℝ}
    (hu : ContDiffOn ℝ 2 u Ω) (hv : ContDiffOn ℝ 2 v Ω) (h : ∀ z ∈ Ω, Δ u z = Δ v z) :
    HarmonicOnNhd (u - v) Ω := fun z hz => by
  refine ⟨(hu.contDiffAt (hΩ.mem_nhds hz)).sub (hv.contDiffAt (hΩ.mem_nhds hz)), ?_⟩
  filter_upwards [hΩ.mem_nhds hz] with w hw
  rw [(hu.contDiffAt (hΩ.mem_nhds hw)).laplacian_sub (hv.contDiffAt (hΩ.mem_nhds hw)), h w hw,
    sub_self]
  rfl

/-- `Re ψ`, `Im ψ` and products with smooth functions are `C^k` on an open set. -/
theorem contDiffOn_re_of_differentiableOn (hΩ : IsOpen Ω) {ψ : ℂ → ℂ}
    (hψ : DifferentiableOn ℂ ψ Ω) : ContDiffOn ℝ ∞ (fun z => (ψ z).re) Ω ∧
      ContDiffOn ℝ ∞ (fun z => (ψ z).im) Ω := by
  have hs : ContDiffOn ℝ ∞ ψ Ω := fun z hz =>
    ((hψ.analyticOnNhd hΩ z hz).restrictScalars.contDiffAt).contDiffWithinAt
  exact ⟨(reCLM.contDiff.comp_contDiffOn hs), (imCLM.contDiff.comp_contDiffOn hs)⟩

/-- **Goursat's representation** [BDDeSS12, (1), p. 1]: a real biharmonic `u` on an open `Ω ⊆ ℂ`
where holomorphic functions have primitives is `u = φ + φ̄ + z̄ψ + zψ̄ = 2 Re(φ + z̄ψ)` with `φ`, `ψ`
holomorphic on `Ω`. -/
theorem exists_eq_two_re_add (hΩ : IsOpen Ω)
    (hprim : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (g z) z)
    {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ φ ψ : ℂ → ℂ, DifferentiableOn ℂ φ Ω ∧ DifferentiableOn ℂ ψ Ω ∧ ∀ z ∈ Ω,
      (u z : ℂ) = φ z + conj (φ z) + conj z * ψ z + z * conj (ψ z) ∧
        u z = 2 * (φ z + conj z * ψ z).re := by
  obtain ⟨G, hG, hGu⟩ := exists_differentiableOn_re_eq hΩ hprim
    (harmonicOnNhd_laplacian_of_polyharmonicOn_two hΩ hu)
  obtain ⟨ψ, hψ⟩ := hprim (fun z => G z / 8) fun z hz => (hG z hz).div_const 8
  have hψd : DifferentiableOn ℂ ψ Ω := fun z hz => (hψ z hz).differentiableAt.differentiableWithinAt
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.1.of_le (by norm_num)
  set w : ℂ → ℝ := fun z => 2 * (conj z * ψ z).re
  have hws : ContDiffOn ℝ ∞ w Ω := by
    obtain ⟨h1, h2⟩ := contDiffOn_re_of_differentiableOn hΩ hψd
    have : w = fun z => 2 * (z.re * (ψ z).re + z.im * (ψ z).im) := by
      funext z; simp [w]
    rw [this]
    exact contDiffOn_const.mul ((reCLM.contDiff.contDiffOn.mul h1).add
      (imCLM.contDiff.contDiffOn.mul h2))
  have hΔ : ∀ z ∈ Ω, Δ u z = Δ w z := fun z hz => by
    have h1 := laplacian_re_conj_mul hΩ hψd hz
    have h2 : Δ w z = 2 * Δ (fun w => (conj w * ψ w).re) z := by
      have := laplacian_smul (2 : ℝ) (f := fun w => (conj w * ψ w).re) (x := z)
        ((hws.contDiffAt (hΩ.mem_nhds hz)).of_le (by norm_cast) |>.const_smul (2⁻¹ : ℝ) |>.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v => by simp [w]))
      simpa [w, Pi.smul_def] using this
    rw [h2, h1, (hψ z hz).deriv, ← hGu z hz]
    simp only [div_re]
    norm_num
    ring
  obtain ⟨Φ, hΦ, hΦu⟩ := exists_differentiableOn_re_eq hΩ hprim
    (harmonicOnNhd_sub_of_laplacian_eq hΩ hu2 (hws.of_le (by norm_cast)) hΔ)
  refine ⟨fun z => Φ z / 2, ψ, hΦ.div_const 2, hψd, fun z hz => ?_⟩
  have hre : u z = 2 * (Φ z / 2 + conj z * ψ z).re := by
    have := hΦu z hz
    simp only [Pi.sub_apply, w] at this
    rw [add_re, Complex.div_ofNat_re]
    linarith
  refine ⟨?_, hre⟩
  rw [hre, show z * conj (ψ z) = conj (conj z * ψ z) by simp [map_mul], add_assoc (_ + _),
    Complex.add_conj, Complex.add_conj, add_re]
  push_cast
  ring

/-- **[BDDeSS12, (2), p. 2]**: `u = γ + xα + yβ` with `γ = 2 Re φ`, `α = 2 Re ψ`, `β = 2 Im ψ` harmonic
in `Ω`, `α` and `β` conjugate harmonic: `α + iβ = 2ψ` is holomorphic. -/
theorem exists_eq_add_re_mul_add_im_mul (hΩ : IsOpen Ω)
    (hprim : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (g z) z)
    {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ γ α β : ℂ → ℝ, HarmonicOnNhd γ Ω ∧ HarmonicOnNhd α Ω ∧ HarmonicOnNhd β Ω ∧
      DifferentiableOn ℂ (fun z => (α z : ℂ) + I * β z) Ω ∧
      ∀ z ∈ Ω, u z = γ z + z.re * α z + z.im * β z := by
  obtain ⟨φ, ψ, hφ, hψ, heq⟩ := exists_eq_two_re_add hΩ hprim hu
  obtain ⟨hφr, -⟩ := harmonicOnNhd_re_of_differentiableOn hΩ hφ
  obtain ⟨hψr, hψi⟩ := harmonicOnNhd_re_of_differentiableOn hΩ hψ
  refine ⟨fun z => 2 * (φ z).re, fun z => 2 * (ψ z).re, fun z => 2 * (ψ z).im,
    hφr.const_smul (c := (2 : ℝ)), hψr.const_smul (c := (2 : ℝ)), hψi.const_smul (c := (2 : ℝ)),
    ?_, fun z hz => ?_⟩
  · refine (hψ.const_mul 2).congr fun z _ => ?_
    apply Complex.ext <;> simp
  · rw [(heq z hz).2]
    simp only [add_re, mul_re, conj_re, conj_im]
    ring

/-- `Δ(|z|²h) = 4(h + Eh)` for `h` harmonic, `E h(z) = Dh(z)z`. -/
theorem laplacian_normSq_mul_of_harmonicAt {h : ℂ → ℝ} {z : ℂ} (hh : HarmonicAt h z) :
    Δ (fun w => ‖w‖ ^ 2 * h w) z = 4 * (h z + fderiv ℝ h z z) := by
  rw [laplacian_normSq_mul hh.1, hh.2.self_of_nhds, Complex.finrank_real_complex]
  simp only [Pi.zero_apply, mul_zero, zero_add, Nat.cast_ofNat]
  ring

/-- **[BDDeSS12, (3), p. 2]**: `u = g₀ + (x² + y²)h₀` with `g₀`, `h₀` harmonic in `Ω`: `h₀ = Re H` with
`zH = K − K(0)`, `K' = G/4`, `Re G = Δu`, so `4(1 + E)h₀ = Re((zH)')·4 = Δu`. -/
theorem exists_eq_add_normSq_mul (hΩ : IsOpen Ω)
    (hprim : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (g z) z)
    {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ g₀ h₀ : ℂ → ℝ, HarmonicOnNhd g₀ Ω ∧ HarmonicOnNhd h₀ Ω ∧
      ∀ z ∈ Ω, u z = g₀ z + (z.re ^ 2 + z.im ^ 2) * h₀ z := by
  obtain ⟨G, hG, hGu⟩ := exists_differentiableOn_re_eq hΩ hprim
    (harmonicOnNhd_laplacian_of_polyharmonicOn_two hΩ hu)
  obtain ⟨K, hK⟩ := hprim (fun z => G z / 4) fun z hz => (hG z hz).div_const 4
  set K₀ : ℂ → ℂ := fun z => K z - K 0
  have hK₀ : ∀ z ∈ Ω, HasDerivAt K₀ (G z / 4) z := fun z hz => (hK z hz).sub_const _
  have hK₀d : DifferentiableOn ℂ K₀ Ω := fun z hz => (hK₀ z hz).differentiableAt.differentiableWithinAt
  set H : ℂ → ℂ := dslope K₀ 0
  have hHd : DifferentiableOn ℂ H Ω := by
    by_cases h0 : (0 : ℂ) ∈ Ω
    · exact (Complex.differentiableOn_dslope (hΩ.mem_nhds h0)).2 hK₀d
    · exact (differentiableOn_dslope_of_notMem h0).2 hK₀d
  have hzH : ∀ z, z * H z = K₀ z := fun z => by
    have := sub_smul_dslope K₀ 0 z
    simpa [K₀] using this
  obtain ⟨hHr, -⟩ := harmonicOnNhd_re_of_differentiableOn hΩ hHd
  set h₀ : ℂ → ℝ := fun z => (H z).re
  -- `(1 + E)h₀ = Re(G)/4`
  have hE : ∀ z ∈ Ω, h₀ z + fderiv ℝ h₀ z z = (G z).re / 4 := fun z hz => by
    have hd : HasDerivAt H (deriv H z) z := (hHd.differentiableAt (hΩ.mem_nhds hz)).hasDerivAt
    have hprod : HasDerivAt (fun w => w * H w) (H z + z * deriv H z) z := by
      have := (hasDerivAt_id' z).mul hd
      rw [one_mul] at this
      exact this
    have hK' : HasDerivAt (fun w => w * H w) (G z / 4) z := by
      simpa [hzH] using hK₀ z hz
    have := hprod.unique hK'
    rw [fderiv_re_comp_apply hd]
    have h2 := congrArg Complex.re this
    simp only [add_re, div_re] at h2
    norm_num at h2
    simp only [h₀, mul_re]
    linarith
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.1.of_le (by norm_num)
  have hh₀s : ContDiffOn ℝ ∞ h₀ Ω := (contDiffOn_re_of_differentiableOn hΩ hHd).1
  have hvs : ContDiffOn ℝ 2 (fun w => ‖w‖ ^ 2 * h₀ w) Ω :=
    ((contDiff_norm_sq ℝ).contDiffOn.mul hh₀s).of_le (by norm_cast)
  have hΔ : ∀ z ∈ Ω, Δ u z = Δ (fun w => ‖w‖ ^ 2 * h₀ w) z := fun z hz => by
    rw [laplacian_normSq_mul_of_harmonicAt (hHr z hz), hE z hz, hGu z hz]
    ring
  refine ⟨u - fun w => ‖w‖ ^ 2 * h₀ w, h₀, harmonicOnNhd_sub_of_laplacian_eq hΩ hu2 hvs hΔ, hHr,
    fun z _ => ?_⟩
  simp only [Pi.sub_apply]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- **[BDDeSS12, (4), p. 2]**: `u = g₁ + xh₁` with `g₁`, `h₁` harmonic in `Ω`: `h₁ = Re H`, `H' = G/2`,
`Re G = Δu`, `Δ(xh₁) = 2∂ₓh₁ = Re G`. -/
theorem exists_eq_add_re_mul (hΩ : IsOpen Ω)
    (hprim : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (g z) z)
    {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ g₁ h₁ : ℂ → ℝ, HarmonicOnNhd g₁ Ω ∧ HarmonicOnNhd h₁ Ω ∧ ∀ z ∈ Ω, u z = g₁ z + z.re * h₁ z := by
  obtain ⟨G, hG, hGu⟩ := exists_differentiableOn_re_eq hΩ hprim
    (harmonicOnNhd_laplacian_of_polyharmonicOn_two hΩ hu)
  obtain ⟨H, hH⟩ := hprim (fun z => G z / 2) fun z hz => (hG z hz).div_const 2
  have hHd : DifferentiableOn ℂ H Ω := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  obtain ⟨hHr, -⟩ := harmonicOnNhd_re_of_differentiableOn hΩ hHd
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.1.of_le (by norm_num)
  have hvs : ContDiffOn ℝ 2 (fun w => inner ℝ (1 : ℂ) w * (H w).re) Ω :=
    ((innerSL ℝ (1 : ℂ)).contDiff.contDiffOn.mul
      (contDiffOn_re_of_differentiableOn hΩ hHd).1).of_le (by norm_cast)
  have hΔ : ∀ z ∈ Ω, Δ u z = Δ (fun w => inner ℝ (1 : ℂ) w * (H w).re) z := fun z hz => by
    rw [laplacian_inner_mul _ (hHr z hz).1, (hHr z hz).2.self_of_nhds, fderiv_re_comp_apply (hH z hz),
      ← hGu z hz]
    simp only [Pi.zero_apply, mul_zero, zero_add, one_mul, div_re]
    norm_num
    ring
  refine ⟨u - fun w => inner ℝ (1 : ℂ) w * (H w).re, fun z => (H z).re,
    harmonicOnNhd_sub_of_laplacian_eq hΩ hu2 hvs hΔ, hHr, fun z _ => ?_⟩
  simp

/-- **[BDDeSS12, (5), p. 2]**: `u = g₂ + yh₂` with `g₂`, `h₂` harmonic in `Ω`: `h₂ = Re H`, `H' = −iG/2`,
`Δ(yh₂) = 2∂ᵧh₂ = 2 Re(iH') = Re G`. -/
theorem exists_eq_add_im_mul (hΩ : IsOpen Ω)
    (hprim : ∀ g : ℂ → ℂ, DifferentiableOn ℂ g Ω → ∃ G : ℂ → ℂ, ∀ z ∈ Ω, HasDerivAt G (g z) z)
    {u : ℂ → ℝ} (hu : PolyharmonicOn 2 u Ω) :
    ∃ g₂ h₂ : ℂ → ℝ, HarmonicOnNhd g₂ Ω ∧ HarmonicOnNhd h₂ Ω ∧ ∀ z ∈ Ω, u z = g₂ z + z.im * h₂ z := by
  obtain ⟨G, hG, hGu⟩ := exists_differentiableOn_re_eq hΩ hprim
    (harmonicOnNhd_laplacian_of_polyharmonicOn_two hΩ hu)
  obtain ⟨H, hH⟩ := hprim (fun z => -I * G z / 2) fun z hz =>
    ((hG z hz).const_mul (-I)).div_const 2
  have hHd : DifferentiableOn ℂ H Ω := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  obtain ⟨hHr, -⟩ := harmonicOnNhd_re_of_differentiableOn hΩ hHd
  have hu2 : ContDiffOn ℝ 2 u Ω := hu.1.of_le (by norm_num)
  have hvs : ContDiffOn ℝ 2 (fun w => inner ℝ I w * (H w).re) Ω :=
    ((innerSL ℝ I).contDiff.contDiffOn.mul
      (contDiffOn_re_of_differentiableOn hΩ hHd).1).of_le (by norm_cast)
  have hΔ : ∀ z ∈ Ω, Δ u z = Δ (fun w => inner ℝ I w * (H w).re) z := fun z hz => by
    rw [laplacian_inner_mul _ (hHr z hz).1, (hHr z hz).2.self_of_nhds, fderiv_re_comp_apply (hH z hz),
      ← hGu z hz]
    simp only [Pi.zero_apply, mul_zero, zero_add, div_re, mul_re, neg_re, neg_im, I_re, I_im]
    norm_num
    ring
  refine ⟨u - fun w => inner ℝ I w * (H w).re, fun z => (H z).re,
    harmonicOnNhd_sub_of_laplacian_eq hΩ hu2 hvs hΔ, hHr, fun z _ => ?_⟩
  simp

end ClassicalAnalysis
