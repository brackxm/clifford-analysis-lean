/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.MonogenicLimitC1
public import CliffordAnalysis.Harmonic.DiracSolvability
public import CliffordAnalysis.Harmonic.PolyharmonicAlmansi

/-!
# Regularity of `(l)`-monogenic functions

On an open `Ω ⊆ ℝⁿ`, for `Cl_{0,n}`-valued functions and `D = ∑ eᵢ∂ᵢ`:

* `cliffordSmoothOn_of_smoothDirac_eqOn_zero` — a `C¹` function with `D f = 0` is smooth, `n ≥ 2`:
  the Weierstrass theorem for `C¹` monogenic functions (`Harmonic/MonogenicLimitC1.lean`) applied
  to the constant sequence.
* `cliffordSmoothOn_of_smoothDirac_eqOn` — a `C¹` solution of `D h = g` with `g` smooth is smooth,
  `n ≥ 1`.  For `n ≥ 2`, near each point `g` is cut off by a bump, `D h₀ = b g` is solved in smooth
  functions on `ℝⁿ` (`exists_smoothDirac_eq_of_cliffordSmoothOn`, [BDS82, 19.6]) and `h − h₀` is
  `C¹` and monogenic near the point; on `ℝ¹`, `D h = e₁h′` and `h′ = −e₁g`.
* `cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero` — **a `Cˡ` function with `Dˡ f = 0` is
  smooth**, `n ≥ 1`: downwards, `D^{l−j−1} f` is `C¹` with `D` of it smooth.
* `smoothLaplacian_iterate_eqOn_zero_of_smoothDirac_iterate`,
  `euclideanCliffordCoordinateEquiv_smoothLaplacian_iterate_eq_zero` — **[BCRS89, §2, p. 299]**:
  then `Δ^{[(l+1)/2]} f = 0`, componentwise, for every `n`: `f` is smooth and
  `Δᵐ = (−1)ᵐ D^{2m}` (`smoothLaplacian_iterate_eqOn`) with `2m ≥ l`; on `ℝ⁰`, `Δ = 0`.
* `smoothLaplacian_comp_linearMap_apply`, `smoothLaplacian_iterate_comp_linearMap_eqOn`,
  `smoothLaplacian_iterate_smoothDirac_eqOn` — `Δᵏ` commutes with linear maps of the coefficients
  and, on smooth functions, with `D`.
* `analyticOnNhd_cliffordCoordinates_of_smoothDirac_iterate` — **a smooth `f` with `Dᵐ f = 0` is
  real-analytic**, `n ≥ 2`: on a ball about each point, Almansi's decomposition
  `f = ∑_{j<m} xʲ gⱼ` with `gⱼ` monogenic ([MR02, Theorem 2.1], `exists_eq_sum_posPow`), and
  monogenic functions are analytic (`analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac`).

The CK form of these, [Bra76a, Theorem 1.1, Corollary 4.1, Theorem 9.1 (i)], is
`FunctionTheory/Polymonogenic/PolymonogenicCKRegularity.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {Ω : Set (EuclideanPoint n)}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ### `D` lowers the regularity by one -/

/-- `D f` is `Cᵐ` on `Ω` open where `f` is `C^{m+1}`. -/
theorem CliffordContDiffOn.smoothDirac_of_succ {m : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn (m + 1) f Ω) : CliffordContDiffOn m (smoothDirac f) Ω := by
  have hg : ContDiffOn ℝ (m + 1 : ℕ) (cliffordCoordinates f) Ω := hf
  have hd : ContDiffOn ℝ m (fderiv ℝ (cliffordCoordinates f)) Ω :=
    hg.fderiv_of_isOpen hΩ (by push_cast; exact le_rfl)
  have hs : ContDiffOn ℝ m (fun x => ∑ i, (cliffordCoordinateMulι i).comp
      (fderiv ℝ (cliffordCoordinates f) x) (Pi.single i 1)) Ω :=
    ContDiffOn.sum fun i _ =>
      (cliffordCoordinateMulι i).contDiff.comp_contDiffOn (hd.clm_apply contDiffOn_const)
  unfold CliffordContDiffOn
  exact hs.congr fun x hx => cliffordCoordinates_smoothDirac_apply
    ((hg.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp))

/-- `Dʲ f` is `Cᵐ` on `Ω` open where `f` is `C^{m+j}`. -/
theorem CliffordContDiffOn.smoothDirac_iterate_of_add {m : ℕ} (j : ℕ)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn (m + j) f Ω) : CliffordContDiffOn m (smoothDirac^[j] f) Ω := by
  induction j generalizing f with
  | zero => simpa using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact ih (CliffordContDiffOn.smoothDirac_of_succ (m := m + j) hΩ hf)

/-! ### `C¹` solutions of `D h = g` -/

/-- **A `C¹` function with `D f = 0` is smooth** on `Ω` open, `n ≥ 2`: the constant sequence in
the Weierstrass theorem for `C¹` monogenic functions. -/
theorem cliffordSmoothOn_of_smoothDirac_eqOn_zero (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn 1 f Ω)
    (hD : EqOn (smoothDirac f) 0 Ω) : CliffordSmoothOn f Ω :=
  ((smoothMonogenicOnNhd_iff_of_isOpen hΩ).1
    (smoothMonogenicOnNhd_of_tendstoLocallyUniformlyOn_C1 hn hΩ (F := fun _ => f)
      (fun _ => ⟨hf, hD⟩) (TendstoUniformlyOn.tendstoLocallyUniformlyOn fun _ hu =>
        Filter.Eventually.of_forall fun _ _ _ => refl_mem_uniformity hu))).1

/-- **A `C¹` solution of `D h = g` with `g` smooth is smooth** on `Ω` open, `n ≥ 2`.  Near each
point `x`, cut `g` off by a bump `b` equal to `1` near `x` and supported in `Ω`; `b g` is smooth
on `ℝⁿ`, so `D h₀ = b g` for some smooth `h₀` (`exists_smoothDirac_eq_of_cliffordSmoothOn`); near
`x`, `h − h₀` is `C¹` with `D(h − h₀) = 0`, hence smooth, and so is `h`. -/
theorem cliffordSmoothOn_of_smoothDirac_eqOn_of_two_le (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    {h g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hh : CliffordContDiffOn 1 h Ω)
    (hg : CliffordSmoothOn g Ω) (hD : EqOn (smoothDirac h) g Ω) : CliffordSmoothOn h Ω := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ]
  intro x hx
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hsupp : tsupport b ⊆ Ω := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by simp [b]; linarith)).trans hball
  have hG : CliffordSmoothOn (fun y => b y • g y) univ := by
    have hc : cliffordCoordinates (fun y => b y • g y) =
        fun y => b y • cliffordCoordinates g y := by
      funext y; simp [cliffordCoordinates_apply, map_smul]
    rw [cliffordSmoothOn_iff, hc, contDiffOn_univ, contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω
    · exact b.contDiff.contDiffAt.smul ((cliffordSmoothOn_iff.1 hg).contDiffAt (hΩ.mem_nhds hy))
    · have hy' : y ∉ tsupport b := fun h => hy (hsupp h)
      refine (contDiffAt_const (c := (0 : EuclideanCliffordCoordinates (m + 1)))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hy'] with z hz
      simp [hz]
  obtain ⟨h₀, hh₀, hD₀⟩ := exists_smoothDirac_eq_of_cliffordSmoothOn hn hG
  set V := Metric.ball x (ε / 4)
  have hVo : IsOpen V := Metric.isOpen_ball
  have hVΩ : V ⊆ Ω := (Metric.ball_subset_ball (by linarith)).trans hball
  have hb1 : ∀ y ∈ V, b y = 1 := fun y hy =>
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
  have hcu : cliffordCoordinates (fun y => h y + -h₀ y) =
      fun y => cliffordCoordinates h y + -cliffordCoordinates h₀ y := by
    funext y; simp [cliffordCoordinates_apply]
  have hu : CliffordContDiffOn 1 (fun y => h y + -h₀ y) V := by
    unfold CliffordContDiffOn
    rw [hcu]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates h) V from hh.mono hVΩ).add
      ((show ContDiffOn ℝ 1 (cliffordCoordinates h₀) univ from hh₀.cliffordContDiffOn 1).mono
        (subset_univ V)).neg
  have hDu : EqOn (smoothDirac (fun y => h y + -h₀ y)) 0 V := fun y hy => by
    have hdh : DifferentiableAt ℝ (cliffordCoordinates h) y := hh.differentiableAt hΩ (hVΩ hy)
    have hd₀ : DifferentiableAt ℝ (cliffordCoordinates h₀) y :=
      (hh₀.cliffordContDiffOn 1).differentiableAt isOpen_univ (mem_univ y)
    have hdn₀ : DifferentiableAt ℝ (cliffordCoordinates fun y => -h₀ y) y := by
      rw [show cliffordCoordinates (fun y => -h₀ y) = -cliffordCoordinates h₀ by
        funext y; simp [cliffordCoordinates_apply]]
      exact hd₀.neg
    rw [smoothDirac_add_apply hdh hdn₀, smoothDirac_neg_apply hd₀, hD (hVΩ hy), hD₀, hb1 y hy,
      one_smul, add_neg_cancel]
    rfl
  have hus := cliffordSmoothOn_of_smoothDirac_eqOn_zero hn hVo hu hDu
  have hhV : CliffordSmoothOn h V :=
    (hus.add (hh₀.mono (subset_univ V))).congr fun y _ => by simp
  exact hhV.cliffordSmoothAt hVo (Metric.mem_ball_self (by positivity))

/-- **In dimension one**, `D h = e₁ h′`: a `C¹` solution of `D h = g` with `g` smooth has
`h′ = −e₁ g` smooth, so is smooth. -/
theorem cliffordSmoothOn_of_smoothDirac_eqOn_one {Ω : Set (EuclideanPoint 1)} (hΩ : IsOpen Ω)
    {h g : EuclideanPoint 1 → EuclideanCliffordAlgebra 1} (hh : CliffordContDiffOn 1 h Ω)
    (hg : CliffordSmoothOn g Ω) (hD : EqOn (smoothDirac h) g Ω) : CliffordSmoothOn h Ω := by
  set e := CliffordAlgebra.ι (euclideanQuadraticForm 1) (standardBasisVector 0)
  set c : EuclideanPoint 1 → EuclideanCliffordCoordinates 1 :=
    cliffordCoordinates (fun z => -(e * g z))
  have hc : ContDiffOn ℝ ∞ c Ω := by
    have h := (cliffordSmoothOn_iff.1 hg)
    have hcc : c = fun z => cliffordCoordinateMap (-LinearMap.mulLeft ℝ e) (cliffordCoordinates g z) := by
      funext z; simp [c, cliffordCoordinates_apply]
    rw [hcc]
    exact (cliffordCoordinateMap _).contDiff.comp_contDiffOn h
  have hfd : EqOn (fderiv ℝ (cliffordCoordinates h))
      (fun y => ContinuousLinearMap.smulRightL ℝ _ _
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) (c y)) Ω := by
    intro y hy
    have hd := hh.differentiableAt hΩ hy
    have hpart : smoothPartial 0 h y = -(e * g y) := by
      have h1 : smoothDirac h y = e * smoothPartial 0 h y := by
        simp [smoothDirac, e]
      rw [← hD hy, h1, ← mul_assoc, show e * e = -1 from gen_mul_gen_self 0]
      simp
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = v 0 • standardBasisVector (0 : Fin 1) := by
      funext i; fin_cases i; simp [standardBasisVector]
    rw [hv, map_smul, ← cliffordCoordinates_smoothPartial_apply 0 h y hd, cliffordCoordinates_apply,
      hpart]
    simp [c, cliffordCoordinates_apply, standardBasisVector]
  rw [cliffordSmoothOn_iff, contDiffOn_infty_iff_fderiv_of_isOpen hΩ]
  exact ⟨(show ContDiffOn ℝ 1 (cliffordCoordinates h) Ω from hh).differentiableOn one_ne_zero,
    ((ContinuousLinearMap.smulRightL ℝ (Fin 1 → ℝ) (EuclideanCliffordCoordinates 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)).contDiff.comp_contDiffOn
        hc).congr fun y hy => hfd hy⟩

/-- **A `C¹` solution of `D h = g` with `g` smooth is smooth** on `Ω` open, `n ≥ 1`:
`cliffordSmoothOn_of_smoothDirac_eqOn_of_two_le`, and on `ℝ¹` `cliffordSmoothOn_of_smoothDirac_eqOn_one`. -/
theorem cliffordSmoothOn_of_smoothDirac_eqOn (hn : 1 ≤ n) (hΩ : IsOpen Ω)
    {h g : EuclideanPoint n → EuclideanCliffordAlgebra n} (hh : CliffordContDiffOn 1 h Ω)
    (hg : CliffordSmoothOn g Ω) (hD : EqOn (smoothDirac h) g Ω) : CliffordSmoothOn h Ω := by
  rcases (show n = 1 ∨ 2 ≤ n by omega) with rfl | hn2
  · exact cliffordSmoothOn_of_smoothDirac_eqOn_one hΩ hh hg hD
  · exact cliffordSmoothOn_of_smoothDirac_eqOn_of_two_le hn2 hΩ hh hg hD

/-- **Regularity of `(l)`-monogenic functions**, `n ≥ 1`: a `Cˡ` function with `Dˡ f = 0` on `Ω`
open is smooth there.  Downwards: `D^{l−j−1} f` is `C¹` with `D` of it `D^{l−j} f`, smooth by
induction. -/
theorem cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero (hn : 1 ≤ n) (hΩ : IsOpen Ω) {l : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn l f Ω)
    (hD : ∀ y ∈ Ω, (smoothDirac^[l] f) y = 0) : CliffordSmoothOn f Ω := by
  have key : ∀ j ≤ l, CliffordSmoothOn (smoothDirac^[l - j] f) Ω := by
    intro j
    induction j with
    | zero =>
      intro _
      exact (cliffordSmoothOn_const 0 Ω).congr fun y hy => by simpa using (hD y hy).symm
    | succ j ih =>
      intro hj
      have hreg : CliffordContDiffOn 1 (smoothDirac^[l - (j + 1)] f) Ω :=
        CliffordContDiffOn.smoothDirac_iterate_of_add _ hΩ
          (ContDiffOn.of_le hf (by exact_mod_cast (show 1 + (l - (j + 1)) ≤ l by omega)))
      refine cliffordSmoothOn_of_smoothDirac_eqOn hn hΩ hreg (ih (by omega)) fun y _ => ?_
      rw [← Function.iterate_succ_apply' smoothDirac, show (l - (j + 1)).succ = l - j by omega]
  simpa using key l le_rfl

/-! ### Polyharmonicity -/

/-- On `ℝ⁰` the Laplacian vanishes: every function there is constant. -/
theorem smoothLaplacian_zero_dim (f : EuclideanPoint 0 → EuclideanCliffordAlgebra 0) :
    smoothLaplacian f = 0 := by
  funext x
  have hc : cliffordCoordinatesL2 f = fun _ => cliffordCoordinatesL2 f 0 :=
    funext fun y => congrArg _ (Subsingleton.elim y 0)
  rw [smoothLaplacian, hc, InnerProductSpace.laplacian_const]
  simp

/-- **[BCRS89, §2]**: an `(l)`-monogenic function is polyharmonic, `Δ^{[(l+1)/2]} f = 0`: for
`n ≥ 1` it is smooth, and `Δᵐ = (−1)ᵐ D^{2m}` with `2m ≥ l`; on `ℝ⁰`, `Δ = 0`. -/
theorem smoothLaplacian_iterate_eqOn_zero_of_smoothDirac_iterate (hΩ : IsOpen Ω)
    {l : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn l f Ω)
    (hD : ∀ y ∈ Ω, (smoothDirac^[l] f) y = 0) :
    ∀ y ∈ Ω, (smoothLaplacian^[(l + 1) / 2] f) y = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro y hy
    rcases Nat.eq_zero_or_pos ((l + 1) / 2) with h0 | hpos
    · rw [h0]
      have hl : l = 0 := by omega
      subst hl
      exact hD y hy
    · obtain ⟨k, hk⟩ : ∃ k, (l + 1) / 2 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
      rw [hk, Function.iterate_succ_apply', smoothLaplacian_zero_dim]
      rfl
  have hs := cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero hn hΩ hf hD
  rw [smoothLaplacian_iterate_eqOn_zero_iff hΩ hs]
  intro y hy
  rw [show 2 * ((l + 1) / 2) = (2 * ((l + 1) / 2) - l) + l by omega, Function.iterate_add_apply]
  rw [smoothDirac_iterate_eqOn hΩ (G := 0) (fun z hz => hD z hz) _ hy,
    Function.iterate_fixed smoothDirac_zero]
  rfl

/-- The components of an `(l)`-monogenic function are polyharmonic [BCRS89, §2]:
`(Δ^{[(l+1)/2]} f)_A = 0`. -/
theorem euclideanCliffordCoordinateEquiv_smoothLaplacian_iterate_eq_zero (hΩ : IsOpen Ω) {l : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiffOn l f Ω)
    (hD : ∀ y ∈ Ω, (smoothDirac^[l] f) y = 0) (A : Finset (Fin n)) {x : EuclideanPoint n}
    (hx : x ∈ Ω) :
    euclideanCliffordCoordinateEquiv n ((smoothLaplacian^[(l + 1) / 2] f) x) A = 0 := by
  rw [smoothLaplacian_iterate_eqOn_zero_of_smoothDirac_iterate hΩ hf hD x hx, map_zero]
  rfl

/-! ### The Laplacian commutes with `D` and with coefficient maps -/

/-- `Δ` is smooth where `f` is, on an open set. -/
theorem CliffordSmoothOn.smoothLaplacian {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) :
    CliffordSmoothOn (CliffordAnalysis.smoothLaplacian f) Ω :=
  ((hf.smoothDirac hΩ).smoothDirac hΩ).neg.congr fun y hy => by
    show -CliffordAnalysis.smoothDirac (CliffordAnalysis.smoothDirac f) y = _
    rw [hf.smoothDirac_smoothDirac_eqOn hΩ hy, Pi.neg_apply, neg_neg]

/-- `Δᵏ` is smooth where `f` is, on an open set. -/
theorem CliffordSmoothOn.smoothLaplacian_iterate {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω) (k : ℕ) :
    CliffordSmoothOn (CliffordAnalysis.smoothLaplacian^[k] f) Ω := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.smoothLaplacian hΩ

/-- Iterates of `Δ` see only the values on an open set. -/
theorem smoothLaplacian_iterate_eqOn_of_eqOn (hΩ : IsOpen Ω)
    {F G : EuclideanPoint n → EuclideanCliffordAlgebra n} (h : EqOn F G Ω) (m : ℕ) :
    EqOn (smoothLaplacian^[m] F) (smoothLaplacian^[m] G) Ω := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    intro y hy
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact smoothLaplacian_congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hy) fun z hz => ih hz)

/-- **[BCRS89, §2, p. 299], as printed**: the components of an `(l)`-monogenic function are
`2[(l + 1)/2]`-harmonic, `Δ^{2[(l+1)/2]} f_A = 0` in `Ω` — true, and weaker than
`Δ^{[(l+1)/2]} f_A = 0` (`euclideanCliffordCoordinateEquiv_smoothLaplacian_iterate_eq_zero`), whose
further Laplacians vanish on the open `Ω`. -/
theorem euclideanCliffordCoordinateEquiv_smoothLaplacian_iterate_two_mul_eq_zero {l : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hΩ : IsOpen Ω)
    (hf : CliffordContDiffOn l f Ω) (hD : ∀ y ∈ Ω, (smoothDirac^[l] f) y = 0)
    (A : Finset (Fin n)) {x : EuclideanPoint n} (hx : x ∈ Ω) :
    euclideanCliffordCoordinateEquiv n ((smoothLaplacian^[2 * ((l + 1) / 2)] f) x) A = 0 := by
  have h0 := smoothLaplacian_iterate_eqOn_zero_of_smoothDirac_iterate hΩ hf hD
  have h := smoothLaplacian_iterate_eqOn_of_eqOn hΩ (G := 0) h0 ((l + 1) / 2) hx
  have hz : ∀ k, smoothLaplacian^[k] (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hcoord : cliffordCoordinatesL2 (0 : EuclideanPoint n → EuclideanCliffordAlgebra n) =
          fun _ => euclideanCliffordCoordinateEquiv n 0 := rfl
      funext y
      simp only [smoothLaplacian, hcoord, InnerProductSpace.laplacian_const, Pi.zero_apply,
        map_zero]
  rw [two_mul, Function.iterate_add_apply, h, hz]
  simp

/-- **`Δ(L ∘ F) = L ∘ ΔF`** for a linear map `L` of the coefficients, where `F` is `C²`. -/
theorem smoothLaplacian_comp_linearMap_apply
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} {x : EuclideanPoint n}
    (hF : ContDiffAt ℝ 2 (cliffordCoordinates F) x) :
    smoothLaplacian (fun y => L (F y)) x = L (smoothLaplacian F x) := by
  have hc : cliffordCoordinatesL2 (fun y => L (F y)) =
      cliffordCoordinateMap L ∘ cliffordCoordinatesL2 F := by
    funext y
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply]
  have h2 : ContDiffAt ℝ 2 (cliffordCoordinatesL2 F) ((euclideanSpaceEquiv n).symm x) := by
    rw [cliffordCoordinatesL2_eq_comp]
    refine ContDiffAt.comp _ ?_ (euclideanSpaceEquiv n).contDiff.contDiffAt
    simpa using hF
  apply (euclideanCliffordCoordinateEquiv n).injective
  simp only [smoothLaplacian, LinearEquiv.apply_symm_apply]
  rw [hc, h2.laplacian_CLM_comp_left, Function.comp_apply]
  have hL : ∀ v, cliffordCoordinateMap L v =
      euclideanCliffordCoordinateEquiv n (L ((euclideanCliffordCoordinateEquiv n).symm v)) := by
    intro v
    obtain ⟨a, rfl⟩ := (euclideanCliffordCoordinateEquiv n).surjective v
    rw [cliffordCoordinateMap_apply, LinearEquiv.symm_apply_apply]
  exact hL _

/-- **`Δᵏ(L ∘ F) = L ∘ ΔᵏF`** on `Ω` open, for `F` smooth on `Ω`. -/
theorem smoothLaplacian_iterate_comp_linearMap_eqOn
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) (hΩ : IsOpen Ω)
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : CliffordSmoothOn F Ω) (k : ℕ) :
    EqOn (smoothLaplacian^[k] fun y => L (F y)) (fun y => L ((smoothLaplacian^[k] F) y)) Ω := by
  induction k generalizing F with
  | zero => intro y _; rfl
  | succ k ih =>
    intro y hy
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : EqOn (smoothLaplacian fun y => L (F y)) (fun y => L (smoothLaplacian F y)) Ω :=
      fun z hz => smoothLaplacian_comp_linearMap_apply L
        ((cliffordSmoothOn_iff.1 hF).contDiffAt (hΩ.mem_nhds hz) |>.of_le (by simp))
    rw [smoothLaplacian_iterate_eqOn_of_eqOn hΩ h1 k hy]
    exact ih (hF.smoothLaplacian hΩ) hy

/-- **`Δᵏ D = D Δᵏ`** on `Ω` open, for `F` smooth on `Ω`: both are `(−1)ᵏ D^{2k+1}`. -/
theorem smoothLaplacian_iterate_smoothDirac_eqOn (hΩ : IsOpen Ω)
    {F : EuclideanPoint n → EuclideanCliffordAlgebra n} (hF : CliffordSmoothOn F Ω) (k : ℕ) :
    EqOn (smoothLaplacian^[k] (smoothDirac F)) (smoothDirac (smoothLaplacian^[k] F)) Ω := by
  intro y hy
  rw [smoothLaplacian_iterate_eqOn hΩ (hF.smoothDirac hΩ) k hy]
  have hev : smoothLaplacian^[k] F =ᶠ[𝓝 y] fun z => ((-1 : ℝ) ^ k) • (smoothDirac^[2 * k] F) z :=
    Filter.eventually_of_mem (hΩ.mem_nhds hy) (smoothLaplacian_iterate_eqOn hΩ hF k)
  have hd : DifferentiableAt ℝ (cliffordCoordinates (smoothDirac^[2 * k] F)) y :=
    ((hF.smoothDirac_iterate hΩ (2 * k)).cliffordContDiffOn 1).differentiableAt hΩ hy
  rw [smoothDirac_congr_of_eventuallyEq hev, smoothDirac_const_smul_apply hd,
    ← Function.iterate_succ_apply' smoothDirac, Function.iterate_succ_apply]

/-! ### Analyticity -/

/-- The coordinates of `y ↦ yʲ` are analytic. -/
theorem analyticAt_ι_pow (j : ℕ) (x : EuclideanPoint n) :
    AnalyticAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (ιₙ y ^ j)) x := by
  induction j with
  | zero => simpa using analyticAt_const
  | succ j ih =>
    have h : (fun y => euclideanCliffordCoordinateEquiv n (ιₙ y ^ (j + 1))) = fun y =>
        cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (ιₙ y ^ j)) (ckVectorCoordCLM n y) := by
      funext y; rw [ckVectorCoordCLM_apply, cliffordMulCoord_apply, pow_succ]
    rw [h]
    exact AnalyticAt.comp₂ (h := fun p => cliffordMulCoord n p.1 p.2)
      ((cliffordMulCoord n).analyticAt_bilinear _) ih ((ckVectorCoordCLM n).analyticAt x)

/-- **`(l)`-monogenic functions are real-analytic**, `n ≥ 2`, in coordinates: about a point of `Ω`,
on a ball, Almansi's decomposition `f = ∑ xʲ gⱼ` with `gⱼ` monogenic [MR02, Theorem 2.1]
(`exists_eq_sum_posPow`), and monogenic functions are analytic. -/
theorem analyticOnNhd_cliffordCoordinates_of_smoothDirac_iterate (hn : 2 ≤ n) (hΩ : IsOpen Ω)
    {m : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmoothOn f Ω)
    (hD : ∀ y ∈ Ω, (smoothDirac^[m] f) y = 0) : AnalyticOnNhd ℝ (cliffordCoordinates f) Ω := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  set B := Metric.ball (0 : EuclideanPoint n) r
  have hBo : IsOpen B := Metric.isOpen_ball
  have hBs : StarConvex ℝ 0 B := (convex_ball 0 r).starConvex (Metric.mem_ball_self hr)
  have hmem : ∀ y ∈ B, y + x ∈ Ω := fun y hy => hball (by
    simpa [B, Metric.mem_ball, dist_eq_norm] using hy)
  set g : EuclideanPoint n → EuclideanCliffordAlgebra n := fun y => f (y + x)
  have hgs : CliffordSmoothOn g B := by
    rw [cliffordSmoothOn_iff]
    exact (cliffordSmoothOn_iff.1 hf).comp (contDiff_id.add contDiff_const).contDiffOn
      fun y hy => hmem y hy
  have hit : ∀ j y, (smoothDirac^[j] g) y = (smoothDirac^[j] f) (y + x) := by
    intro j
    induction j with
    | zero => intro y; rfl
    | succ j ih =>
      intro y
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        show smoothDirac^[j] g = fun y => (smoothDirac^[j] f) (y + x) from funext ih,
        smoothDirac_comp_add]
  obtain ⟨G, hG, hgG⟩ := exists_eq_sum_posPow (by omega) hBo hBs m hgs fun y hy => by
    rw [hit]; exact hD _ (hmem y hy)
  have hGa : ∀ j < m, AnalyticAt ℝ (cliffordCoordinates (G j)) 0 := by
    intro j hj
    have h := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn hBo
      ((hG j hj).1.cliffordContDiffOn 2) fun y hy => (hG j hj).2 y hy
    have h0 : (euclideanSpaceEquiv n).symm 0 ∈ euclideanSpaceEquiv n ⁻¹' B := by
      simp [B, hr]
    have h' := (h _ h0).comp
      ((euclideanSpaceEquiv n).symm.toContinuousLinearMap.analyticAt 0)
    have h'' : AnalyticAt ℝ (fun x => euclideanCliffordCoordinateEquiv n (G j x)) 0 := by
      simpa [Function.comp_def, cliffordCoordinatesL2, cliffordCoordinates] using h'
    exact h''
  have hsum : AnalyticAt ℝ (fun y => euclideanCliffordCoordinateEquiv n
      (∑ j ∈ Finset.range m, posPow j (G j) y)) 0 := by
    simp only [map_sum]
    refine Finset.analyticAt_fun_sum _ fun j hj => ?_
    have h : (fun y => euclideanCliffordCoordinateEquiv n (posPow j (G j) y)) = fun y =>
        cliffordMulCoord n (euclideanCliffordCoordinateEquiv n (ιₙ y ^ j))
          (cliffordCoordinates (G j) y) := by
      funext y; rw [posPow, cliffordCoordinates_apply, cliffordMulCoord_apply]
    rw [h]
    exact AnalyticAt.comp₂ (h := fun p => cliffordMulCoord n p.1 p.2)
      ((cliffordMulCoord n).analyticAt_bilinear _) (analyticAt_ι_pow j 0)
      (hGa j (Finset.mem_range.1 hj))
  have hg0 : AnalyticAt ℝ (cliffordCoordinates g) 0 := by
    refine hsum.congr ?_
    filter_upwards [hBo.mem_nhds (Metric.mem_ball_self hr)] with y hy
    rw [cliffordCoordinates_apply, hgG y hy]
  have hsub : AnalyticAt ℝ (fun y : EuclideanPoint n => y - x) x :=
    analyticAt_id.sub analyticAt_const
  have h := hg0.comp_of_eq hsub (by simp)
  refine h.congr (Filter.Eventually.of_forall fun y => ?_)
  simp [g, cliffordCoordinates_apply]

end CliffordAnalysis
