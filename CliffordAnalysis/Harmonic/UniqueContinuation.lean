/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Reflection
public import CliffordAnalysis.Harmonic.Analyticity
public import CliffordAnalysis.Harmonic.HarmonicConvergence

/-!
# Unique continuation from Cauchy data on a hyperplane

For `n ≥ 2`, a function harmonic on a connected open set `Ω` which vanishes, together with its
derivative `∂ᵥu` normal to a hyperplane `v^⊥`, on a ball `B` about a point of the hyperplane,
intersected with it, vanishes on `Ω` (`eqOn_zero_of_hyperplane`).

By the Schwarz reflection principle and the identity theorem a harmonic function on `B` vanishing on
`B ∩ v^⊥` is odd under the reflection `ρ` in `v^⊥` (`eq_neg_comp_hyperplaneReflection`).  So are
`u` and `∂ᵥu`; but `∂ᵥu` of an odd `u` is even, since `ρ v = −v`.  Hence `∂ᵥu = 0` on `B`, `u` is
constant along `v` there, so zero, and the identity theorem spreads this over `Ω`.

For a `C²` function with `D f = 0` vanishing on a piece of `{xⱼ = 0}`, the tangential derivatives
vanish there, so `eⱼ ∂ⱼ f = D f = 0` and, `eⱼ² = −1`, also `∂ⱼ f`: the coordinates have zero Cauchy
data, and `f` vanishes on `Ω` [BDS82, 10.7] (`eqOn_zero_of_hyperplane_of_smoothDirac`), and by
translation for any hyperplane `{xⱼ = c}` (`eqOn_zero_of_hyperplane_of_smoothDirac_at`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `ρ` maps a ball about a point of `v^⊥` onto itself. -/
theorem hyperplaneReflection_mem_ball {v x₀ y : 𝔼} (hx₀ : inner ℝ v x₀ = 0) {ε : ℝ}
    (hy : y ∈ ball x₀ ε) : hyperplaneReflection v y ∈ ball x₀ ε := by
  rw [mem_ball, ← hyperplaneReflection_eq_self hx₀, LinearIsometryEquiv.dist_map]
  exact hy

/-- A function harmonic on a ball about a point of `v^⊥` and vanishing on the ball's part of `v^⊥`
is odd under the reflection in `v^⊥`, `n ≥ 2`. -/
theorem eq_neg_comp_hyperplaneReflection (hn : 2 ≤ n) {v x₀ : 𝔼} (hv : v ≠ 0)
    (hx₀ : inner ℝ v x₀ = 0) {ε : ℝ} {u : 𝔼 → ℝ} (hu : HarmonicOnNhd u (ball x₀ ε))
    (h0 : ∀ y ∈ ball x₀ ε, inner ℝ v y = 0 → u y = 0) {y : 𝔼} (hy : y ∈ ball x₀ ε) :
    u (hyperplaneReflection v y) = -u y := by
  have hε : 0 < ε := pos_of_mem_ball hy
  have hũ := harmonicOnNhd_reflectionExtension hn isOpen_ball
    (fun z hz => hyperplaneReflection_mem_ball hx₀ hz) (hu.mono Set.inter_subset_left)
    (hu.continuousOn.mono Set.inter_subset_left) h0
  -- a point of the ball on the positive side
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set t : ℝ := ε / (2 * ‖v‖)
  have ht : 0 < t := by positivity
  set x₁ : 𝔼 := x₀ + t • v
  have hx₁ : x₁ ∈ ball x₀ ε := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    simp only [t]
    field_simp
    linarith
  have hx₁v : 0 < inner ℝ v x₁ := by
    simp only [x₁, inner_add_right, hx₀, inner_smul_right, real_inner_self_eq_norm_sq, zero_add]
    positivity
  have hS : IsOpen (ball x₀ ε ∩ {z : 𝔼 | 0 < inner ℝ v z}) :=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  have heq := eqOn_of_harmonicOnNhd_of_eventuallyEq hn isOpen_ball (convex_ball x₀ ε).isPreconnected
    hũ hu hx₁ (Filter.eventually_of_mem (hS.mem_nhds ⟨hx₁, hx₁v⟩) fun z hz =>
      reflectionExtension_of_pos hz.2)
  rw [← heq (hyperplaneReflection_mem_ball hx₀ hy), ← heq hy, reflectionExtension_reflection]

/-- **Unique continuation from Cauchy data on a hyperplane**, `n ≥ 2`: a function harmonic on a
connected open set `Ω`, vanishing with its normal derivative `∂ᵥu` on `B(x₀, ε) ∩ v^⊥`,
`x₀ ∈ v^⊥`, `B(x₀, ε) ⊆ Ω`, vanishes on `Ω`. -/
theorem eqOn_zero_of_hyperplane (hn : 2 ≤ n) {v x₀ : 𝔼} (hv : v ≠ 0) (hx₀ : inner ℝ v x₀ = 0)
    {Ω : Set 𝔼} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) {u : 𝔼 → ℝ} (hu : HarmonicOnNhd u Ω)
    {ε : ℝ} (hε : 0 < ε) (hB : ball x₀ ε ⊆ Ω)
    (h0 : ∀ y ∈ ball x₀ ε, inner ℝ v y = 0 → u y = 0)
    (h1 : ∀ y ∈ ball x₀ ε, inner ℝ v y = 0 → fderiv ℝ u y v = 0) : Set.EqOn u 0 Ω := by
  set B := ball x₀ ε
  set ρ := hyperplaneReflection v
  set w : 𝔼 → ℝ := fun y => fderiv ℝ u y v
  have huB : HarmonicOnNhd u B := hu.mono hB
  have hwB : HarmonicOnNhd w B := (harmonicOnNhd_fderiv_apply hn hu v).mono hB
  have hodd : ∀ y ∈ B, u (ρ y) = -u y := fun y hy =>
    eq_neg_comp_hyperplaneReflection hn hv hx₀ huB h0 hy
  have hwodd : ∀ y ∈ B, w (ρ y) = -w y := fun y hy =>
    eq_neg_comp_hyperplaneReflection hn hv hx₀ hwB h1 hy
  -- `∂ᵥu` of the odd `u` is even
  have hρv : ρ v = -v := Submodule.reflection_orthogonalComplement_singleton_eq_neg v
  have hweven : ∀ y ∈ B, w (ρ y) = w y := fun y hy => by
    have hev : u ∘ ρ =ᶠ[𝓝 y] fun z => -u z :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun z hz => hodd z hz
    have h1 := congrArg (fun L : 𝔼 →L[ℝ] ℝ => L v) hev.fderiv_eq
    have hc : fderiv ℝ (u ∘ ρ) y =
        (fderiv ℝ u (ρ y)).comp (ρ.toContinuousLinearEquiv : 𝔼 →L[ℝ] 𝔼) :=
      ρ.toContinuousLinearEquiv.comp_right_fderiv
    rw [hc, fderiv_fun_neg] at h1
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, hρv, map_neg,
      neg_apply, neg_inj] at h1
    exact h1
  have hw0 : ∀ y ∈ B, w y = 0 := fun y hy => by
    have := hwodd y hy
    rw [hweven y hy] at this
    linarith
  -- `u` is constant along `v` on `B`, and vanishes on `B ∩ v^⊥`
  have hvv : 0 < inner ℝ v v := real_inner_self_pos.2 hv
  have huB0 : ∀ y ∈ B, u y = 0 := by
    intro y hy
    set t : ℝ := inner ℝ v y / inner ℝ v v
    set p : 𝔼 := y - t • v
    have hpv : inner ℝ v p = 0 := by
      simp only [p, t, inner_sub_right, inner_smul_right]
      field_simp
      ring
    have hmem : ∀ s ∈ Set.uIcc 0 t, p + s • v ∈ B := fun s hs => by
      rw [mem_ball, dist_eq_norm]
      have hpx : inner ℝ (p - x₀) (s • v) = 0 := by
        rw [inner_smul_right, real_inner_comm, inner_sub_right, hpv, hx₀, sub_zero, mul_zero]
      have hyx : inner ℝ (p - x₀) (t • v) = 0 := by
        rw [inner_smul_right, real_inner_comm, inner_sub_right, hpv, hx₀, sub_zero, mul_zero]
      have h1 : ‖p + s • v - x₀‖ ^ 2 = ‖p - x₀‖ ^ 2 + ‖s • v‖ ^ 2 := by
        rw [show p + s • v - x₀ = (p - x₀) + s • v by abel, sq, sq, sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_real hpx
      have h2 : ‖y - x₀‖ ^ 2 = ‖p - x₀‖ ^ 2 + ‖t • v‖ ^ 2 := by
        rw [show y - x₀ = (p - x₀) + t • v by simp only [p]; abel, sq, sq, sq]
        exact norm_add_sq_eq_norm_sq_add_norm_sq_real hyx
      have hst : ‖s • v‖ ≤ ‖t • v‖ := by
        rw [norm_smul, norm_smul]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases Set.mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine abs_le.2 ⟨?_, ?_⟩ <;>
          linarith [le_abs_self t, neg_abs_le t, abs_nonneg t]
      have hy' : ‖y - x₀‖ < ε := by rw [← dist_eq_norm]; exact hy
      have : ‖p + s • v - x₀‖ ^ 2 < ε ^ 2 := by
        rw [h1]
        nlinarith [norm_nonneg (s • v), norm_nonneg (t • v), norm_nonneg (y - x₀)]
      exact lt_of_pow_lt_pow_left₀ 2 hε.le this
    have hderiv : ∀ s ∈ Set.uIcc 0 t,
        HasDerivWithinAt (fun s => u (p + s • v)) (w (p + s • v)) (Set.uIcc 0 t) s := by
      intro s hs
      have hd : DifferentiableAt ℝ u (p + s • v) :=
        (huB _ (hmem s hs)).1.differentiableAt (by norm_num)
      have hl : HasDerivAt (fun s : ℝ => p + s • v) v s := by
        simpa using ((hasDerivAt_id s).smul_const v).const_add p
      exact (hd.hasFDerivAt.comp_hasDerivAt s hl).hasDerivWithinAt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv
      (fun s hs => by rw [hw0 _ (hmem s hs), norm_zero]) (convex_uIcc 0 t)
      Set.left_mem_uIcc Set.right_mem_uIcc
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, zero_smul, add_zero] at hmvt
    have hpB : p ∈ B := by simpa using hmem 0 Set.left_mem_uIcc
    rw [show y = p + t • v by simp [p], hmvt, h0 p hpB hpv]
  -- the identity theorem
  have hx₀B : x₀ ∈ Ω := hB (mem_ball_self hε)
  exact eqOn_of_harmonicOnNhd_of_eventuallyEq hn hΩ hΩc hu (fun z _ => harmonicAt_const 0) hx₀B
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hε)) fun z hz => huB0 z hz)

/-- Left multiplication by `eⱼ` in coordinates is injective: `eⱼ² = −1`. -/
theorem cliffordCoordinateMulι_injective (j : Fin n) :
    Function.Injective (cliffordCoordinateMulι (n := n) j) := by
  have h : ∀ c, cliffordCoordinateMulι j (cliffordCoordinateMulι j c) = -c := fun c => by
    simp only [cliffordCoordinateMulι, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.mulLeft_apply,
      LinearEquiv.symm_apply_apply, ← mul_assoc, CliffordAlgebra.ι_sq_scalar,
      euclideanQuadraticForm_standardBasisVector, map_neg, map_one, neg_one_mul, map_neg,
      LinearEquiv.apply_symm_apply]
  intro a b hab
  have := congrArg (cliffordCoordinateMulι j) hab
  rwa [h, h, neg_inj] at this

/-- **A monogenic function vanishing on a piece of a coordinate hyperplane vanishes**
[BDS82, 10.7, p. 65], `n ≥ 2`: a `C²` function with `D f = 0` on a connected open set `Ω`, zero on
the part of `{xⱼ = 0}` in a ball `B(x₀, ε) ⊆ Ω` about a point of it, is zero on `Ω`.  Its
coordinates are harmonic and vanish there, and so do their derivatives along `eⱼ`, the tangential
ones vanishing and `eⱼ` being invertible in `D f = ∑ᵢ eᵢ ∂ᵢ f`. -/
theorem eqOn_zero_of_hyperplane_of_smoothDirac (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (j : Fin n) {x₀ : EuclideanPoint n} (hx₀ : x₀ j = 0)
    {ε : ℝ} (hε : 0 < ε) (hB : ∀ x, euclideanNorm (x - x₀) < ε → x ∈ Ω)
    (h0 : ∀ x, euclideanNorm (x - x₀) < ε → x j = 0 → f x = 0) : Set.EqOn f 0 Ω := by
  set e := euclideanSpaceEquiv n
  set v : 𝔼 := EuclideanSpace.single j 1
  set y₀ : 𝔼 := e.symm x₀
  have hinner : ∀ y : 𝔼, inner ℝ v y = e y j := fun y => by
    simp [v, EuclideanSpace.inner_single_left, e, euclideanSpaceEquiv]
  have hball : ∀ y : 𝔼, y ∈ ball y₀ ε ↔ euclideanNorm (e y - x₀) < ε := fun y => by
    rw [mem_ball, dist_eq_norm, ← euclideanNorm_euclideanSpaceEquiv, map_sub]
    simp [y₀, e]
  have hy₀ : inner ℝ v y₀ = 0 := by rw [hinner]; simpa [y₀] using hx₀
  have hΩ' : IsOpen (e ⁻¹' Ω) := hΩ.preimage e.continuous
  have hBΩ : ball y₀ ε ⊆ e ⁻¹' Ω := fun y hy => hB _ ((hball y).1 hy)
  have hH : HarmonicOnNhd (cliffordCoordinatesL2 f) (e ⁻¹' Ω) := hf.harmonicOnNhd hΩ hD
  have hF0 : ∀ y ∈ ball y₀ ε, inner ℝ v y = 0 → cliffordCoordinatesL2 f y = 0 := fun y hy hyv => by
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply]
    rw [h0 _ ((hball y).1 hy) (by rw [← hinner]; exact hyv), map_zero]
  have hsym : ∀ i, e.symm (standardBasisVector i) = EuclideanSpace.single i 1 := fun i =>
    e.injective (by simp [e, standardBasisVector])
  -- the derivative of the coordinates along `eⱼ` vanishes on the hyperplane
  have hF1 : ∀ y ∈ ball y₀ ε, inner ℝ v y = 0 → fderiv ℝ (cliffordCoordinatesL2 f) y v = 0 := by
    intro y hy hyv
    have hyΩ : e y ∈ Ω := hBΩ hy
    have hdF : DifferentiableAt ℝ (cliffordCoordinatesL2 f) y :=
      (hH y hyΩ).1.differentiableAt (by norm_num)
    have hdf : DifferentiableAt ℝ (cliffordCoordinates f) (e y) :=
      ((hf.differentiableOn (by norm_num)) _ hyΩ).differentiableAt (hΩ.mem_nhds hyΩ)
    have htan : ∀ i, i ≠ j → fderiv ℝ (cliffordCoordinatesL2 f) y (EuclideanSpace.single i 1) = 0 := by
      intro i hij
      set w : 𝔼 := EuclideanSpace.single i 1
      have hl : HasDerivAt (fun t : ℝ => y + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
      have hc : HasDerivAt (fun t : ℝ => cliffordCoordinatesL2 f (y + t • w))
          (fderiv ℝ (cliffordCoordinatesL2 f) y w) 0 := by
        have hdF' : HasFDerivAt (cliffordCoordinatesL2 f) (fderiv ℝ (cliffordCoordinatesL2 f) y)
            (y + (0 : ℝ) • w) := by simpa using hdF.hasFDerivAt
        exact hdF'.comp_hasDerivAt (0 : ℝ) hl
      have hev : (fun t : ℝ => cliffordCoordinatesL2 f (y + t • w)) =ᶠ[𝓝 0] fun _ => 0 := by
        have hcont : Continuous fun t : ℝ => y + t • w := by fun_prop
        have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), y + t • w ∈ ball y₀ ε :=
          hcont.continuousAt.preimage_mem_nhds (by simpa using isOpen_ball.mem_nhds hy)
        filter_upwards [hmem] with t ht
        refine hF0 _ ht ?_
        rw [inner_add_right, hyv, inner_smul_right]
        simp [v, w, EuclideanSpace.inner_single_left, hij.symm]
      exact hc.unique ((hasDerivAt_const (0 : ℝ) (0 : EuclideanCliffordCoordinates n)).congr_of_eventuallyEq hev)
    have hsum := euclideanCliffordCoordinateEquiv_smoothDirac hdf
    rw [hD hyΩ, Pi.zero_apply, map_zero, ContinuousLinearEquiv.symm_apply_apply,
      Finset.sum_eq_single j (fun i _ hij => by rw [hsym, htan i hij, map_zero])
        (by simp)] at hsum
    rw [hsym] at hsum
    exact cliffordCoordinateMulι_injective j (by rw [← hsum, map_zero])
  -- each coordinate vanishes
  have hΩc' : IsPreconnected (e ⁻¹' Ω) := e.toHomeomorph.isPreconnected_preimage.2 hΩc
  have hv0 : v ≠ 0 := by
    intro h
    have := congrArg (fun z : 𝔼 => z j) h
    simp [v] at this
  intro x hx
  have hcoord : ∀ s, cliffordCoordinatesL2 f (e.symm x) s = 0 := fun s => by
    set p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ) s
    have hus : HarmonicOnNhd (fun y => cliffordCoordinatesL2 f y s) (e ⁻¹' Ω) := hH.comp_CLM p
    refine eqOn_zero_of_hyperplane hn hv0 hy₀ hΩ' hΩc' hus hε hBΩ
      (fun y hy hyv => by simp [hF0 y hy hyv]) (fun y hy hyv => ?_) (by simpa using hx)
    have hdF : DifferentiableAt ℝ (cliffordCoordinatesL2 f) y :=
      (hH y (hBΩ hy)).1.differentiableAt (by norm_num)
    have hp := (p.hasFDerivAt.comp y hdF.hasFDerivAt).fderiv
    change fderiv ℝ (p ∘ cliffordCoordinatesL2 f) y v = 0
    rw [hp]
    simp [p, hF1 y hy hyv]
  have hfx : cliffordCoordinates f x = 0 := by
    funext s
    simpa [cliffordCoordinatesL2, e] using hcoord s
  simpa [cliffordCoordinates_apply] using hfx

/-- **A monogenic function vanishing on a piece of any coordinate hyperplane vanishes**
[BDS82, 10.7, p. 65], `n ≥ 2`: the hyperplane `{xⱼ = c}`, by translation to `{xⱼ = 0}`. -/
theorem eqOn_zero_of_hyperplane_of_smoothDirac_at (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hf : CliffordContDiffOn 2 f Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) (j : Fin n) (c : ℝ) {x₀ : EuclideanPoint n}
    (hx₀ : x₀ j = c) {ε : ℝ} (hε : 0 < ε) (hB : ∀ x, euclideanNorm (x - x₀) < ε → x ∈ Ω)
    (h0 : ∀ x, euclideanNorm (x - x₀) < ε → x j = c → f x = 0) : Set.EqOn f 0 Ω := by
  set a : EuclideanPoint n := Pi.single j c
  have haj : a j = c := by simp [a]
  set Ω' : Set (EuclideanPoint n) := (fun x => x + a) ⁻¹' Ω
  have hcont : Continuous fun x : EuclideanPoint n => x + a := continuous_id.add continuous_const
  have hmaps : Set.MapsTo (fun x => x + a) Ω' Ω := fun x hx => hx
  have hf' : CliffordContDiffOn 2 (fun x => f (x + a)) Ω' := by
    unfold CliffordContDiffOn at hf ⊢
    exact hf.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hD' : Set.EqOn (smoothDirac fun x => f (x + a)) 0 Ω' := fun x hx => by
    rw [smoothDirac_comp_add]; exact hD hx
  have hΩc' : IsPreconnected Ω' := by
    have : Ω' = (Homeomorph.addRight a).symm '' Ω := by
      ext x; simp [Ω', Homeomorph.addRight]
    rw [this]
    exact hΩc.image _ (Homeomorph.addRight a).symm.continuous.continuousOn
  have hshift : ∀ x : EuclideanPoint n, x + a - x₀ = x - (x₀ - a) := fun x => by abel
  have h := eqOn_zero_of_hyperplane_of_smoothDirac hn (hΩ.preimage hcont) hΩc' hf' hD' j
    (x₀ := x₀ - a) (by simp [haj, hx₀]) hε (fun x hx => hB (x + a) (by rw [hshift]; exact hx))
    (fun x hx hxj => h0 (x + a) (by rw [hshift]; exact hx) (by simp [hxj, haj]))
  intro x hx
  have := h (show x - a ∈ Ω' by simpa [Ω'] using hx)
  simpa using this

end CliffordAnalysis
