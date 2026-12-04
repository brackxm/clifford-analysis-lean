/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.PolyharmonicAlmansi
public import CliffordAnalysis.Harmonic.RadialMeanValue
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# Locally uniform limits of polyharmonic and `(k)`-monogenic functions

**Weierstrass's theorem for `Dᵏ`** [Bra76b, Theorem 1.7, p. 140; BraHM, Theorem 4.1]: if smooth
functions with `Dᵏ fⱼ = 0` on an open `Ω ⊆ ℝᴺ`, `N ≥ 2`, converge locally uniformly, the limit is
smooth with `Dᵏ f = 0` (`smoothDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn`). [BraHM]
argues that the components solve the elliptic equation `Δᵏu = 0`, so that their derivatives
converge too; here that step is proved for polyharmonic functions
(`tendstoLocallyUniformlyOn_fderiv_of_polyharmonic`).

## The argument

* **A reproducing kernel.** There is a smooth radial `K(z) = Φ(|z|)` supported in `|z| ≤ R` with
  `∫ K = 1` and `∫ K(z)|z|^{2i} dz = 0` for `0 < i < m` (`exists_polyharmonicKernel`): a combination
  of `m` dilations `P_t(|z|)` of one bump, whose moments scale as `t^{N+2i}`, with coefficients from
  an invertible Vandermonde matrix in the `t²`.
* **Polyharmonic functions are reproduced** (`integral_radial_smul_eq_of_polyharmonic`): about each
  point, Almansi's theorem writes `u = ∑_{i<m} (−|y − x|²)ⁱ uᵢ` with `uᵢ` harmonic
  (`exists_eq_almansiSum`), each `uᵢ` has its mean value against the radial weight `Φ(s)s^{2i}`
  (`integral_radial_smul_eq_of_harmonicOnNhd`), and the moments leave `u₀(x) = u(x)`.
* **Limits.** Near a point, `uⱼ = K ⋆ Gⱼ` with `Gⱼ` the `uⱼ` cut off to a closed ball, so the limit
  is `K ⋆ G`, smooth, and `∂(uⱼ − u) = ∂K ⋆ (Gⱼ − G)` is bounded by `‖∂K‖₁ sup |Gⱼ − G|`.
* **`Dᵏ`.** `Dⁱfⱼ` is polyharmonic with `fⱼ`, and `D` is a fixed linear combination of first
  derivatives, so by induction `Dⁱfⱼ → Dⁱf` locally uniformly for every `i`; at `i = k` the limit
  is `0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff Convolution

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin N)

/-! ## A reproducing kernel for polyharmonic functions -/

/-- The bump profile `P_t(s) = S(1 − 2 (s/t)²)`, `S` the smooth transition: `1` near `0`,
`0` for `s ≥ t/√2`. -/
def polyharmonicBump (t s : ℝ) : ℝ := Real.smoothTransition (1 - 2 * (t⁻¹ * s) ^ 2)

theorem contDiff_polyharmonicBump (t : ℝ) : ContDiff ℝ ∞ (polyharmonicBump t) :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul contDiff_id).pow 2)))

theorem polyharmonicBump_eq_zero {t : ℝ} (ht : 0 < t) {s : ℝ} (hs : t ≤ s) :
    polyharmonicBump t s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have : 1 ≤ t⁻¹ * s := by rw [← div_eq_inv_mul, one_le_div ht]; exact hs
  nlinarith

theorem contDiff_polyharmonicBump_norm (t : ℝ) :
    ContDiff ℝ ∞ (fun z : 𝔼 => polyharmonicBump t ‖z‖) := by
  have h : (fun z : 𝔼 => polyharmonicBump t ‖z‖) =
      fun z => Real.smoothTransition (1 - 2 * t⁻¹ ^ 2 * ‖z‖ ^ 2) := by
    funext z; simp only [polyharmonicBump, mul_pow, mul_assoc]
  rw [h]
  exact Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_norm_sq ℝ)))

/-- A continuous function times `Φ(|z|)`, `Φ` vanishing on `[R, ∞)`, has compact support. -/
theorem hasCompactSupport_radial_mul {Φ : ℝ → ℝ} {R : ℝ} (hΦR : ∀ s, R ≤ s → Φ s = 0)
    (g : 𝔼 → ℝ) : HasCompactSupport (fun z : 𝔼 => Φ ‖z‖ * g z) := by
  refine (isCompact_closedBall (0 : 𝔼) R).of_isClosed_subset (isClosed_tsupport _) ?_
  refine closure_minimal (fun z hz => ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hz (show Φ ‖z‖ * g z = 0 by rw [hΦR _ (not_le.1 h).le, zero_mul])

/-- The moments `μᵢ(t) = ∫ P_t(|z|) |z|^{2i} dz`. -/
def polyharmonicBumpMoment (N : ℕ) (t : ℝ) (i : ℕ) : ℝ :=
  ∫ z : EuclideanSpace ℝ (Fin N), polyharmonicBump t ‖z‖ * (‖z‖ ^ 2) ^ i

/-- **The moments scale**: `μᵢ(t) = t^{N+2i} μᵢ(1)`. -/
theorem polyharmonicBumpMoment_eq {t : ℝ} (ht : 0 < t) (i : ℕ) :
    polyharmonicBumpMoment N t i = t ^ (N + 2 * i) * polyharmonicBumpMoment N 1 i := by
  have hpt : ∀ z : 𝔼, polyharmonicBump t ‖z‖ * (‖z‖ ^ 2) ^ i =
      t ^ (2 * i) * (polyharmonicBump 1 ‖t⁻¹ • z‖ * (‖t⁻¹ • z‖ ^ 2) ^ i) := by
    intro z
    have hn : ‖t⁻¹ • z‖ = t⁻¹ * ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht]
    have h1 : ((t⁻¹ * ‖z‖) ^ 2) ^ i * (t ^ 2) ^ i = (‖z‖ ^ 2) ^ i := by
      rw [← mul_pow]; congr 1; field_simp
    rw [hn, polyharmonicBump, polyharmonicBump, inv_one, one_mul, pow_mul, ← h1]
    ring
  rw [polyharmonicBumpMoment]
  simp_rw [hpt]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume
      (fun w : 𝔼 => polyharmonicBump 1 ‖w‖ * (‖w‖ ^ 2) ^ i) ht.le,
    finrank_euclideanSpace_fin, smul_eq_mul, polyharmonicBumpMoment, pow_add]
  ring

theorem polyharmonicBumpMoment_one_zero_pos : 0 < polyharmonicBumpMoment N 1 0 := by
  rw [polyharmonicBumpMoment]
  simp only [pow_zero, mul_one]
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    (contDiff_polyharmonicBump_norm 1).continuous ?_ (fun z => Real.smoothTransition.nonneg _) ?_
  · simpa using hasCompactSupport_radial_mul (R := 1)
      (fun s hs => polyharmonicBump_eq_zero one_pos hs) (fun _ => (1 : ℝ))
  · simp [polyharmonicBump, Real.smoothTransition.one]

/-- **A reproducing kernel for `Δᵐ`**: a smooth profile `Φ`, vanishing on `[R, ∞)`, with
`z ↦ Φ(|z|)` smooth, `∫ Φ(|z|) dz = 1` and `∫ Φ(|z|) |z|^{2i} dz = 0` for `0 < i < m`. -/
theorem exists_polyharmonicKernel (m : ℕ) {R : ℝ} (hR : 0 < R) :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ s, R ≤ s → Φ s = 0) ∧
      ContDiff ℝ ∞ (fun z : 𝔼 => Φ ‖z‖) ∧
      ∀ i < m, ∫ z : 𝔼, Φ ‖z‖ * (‖z‖ ^ 2) ^ i = if i = 0 then 1 else 0 := by
  set t : Fin m → ℝ := fun a => R * ((a : ℝ) + 1) / ((m : ℝ) + 1) with ht_def
  have htpos : ∀ a, 0 < t a := fun a => by positivity
  have htR : ∀ a, t a ≤ R := fun a => by
    simp only [ht_def]
    rw [mul_div_assoc]
    refine mul_le_of_le_one_right hR.le ((div_le_one (by positivity)).2 ?_)
    have := a.2
    have : ((a : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast this
    linarith
  have hinj : Function.Injective fun a => t a ^ 2 := by
    intro a b hab
    have h := (pow_left_inj₀ (htpos a).le (htpos b).le two_ne_zero).1 hab
    simp only [ht_def] at h
    have : ((a : ℕ) : ℝ) = (b : ℕ) := by
      field_simp at h
      nlinarith [hR]
    exact Fin.ext (by exact_mod_cast this)
  have hV : IsUnit (Matrix.vandermonde fun a => t a ^ 2) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact (Matrix.det_vandermonde_ne_zero_iff.2 hinj).isUnit
  obtain ⟨d, hd⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hV
    (fun i : Fin m => if (i : ℕ) = 0 then (1 : ℝ) else 0)
  set μ₀ := polyharmonicBumpMoment N 1 0
  have hμ₀ : 0 < μ₀ := polyharmonicBumpMoment_one_zero_pos
  set c : Fin m → ℝ := fun a => d a / (t a ^ N * μ₀)
  refine ⟨fun s => ∑ a, c a * polyharmonicBump (t a) s, ?_, fun s hs => ?_, ?_, fun i hi => ?_⟩
  · exact ContDiff.sum fun a _ => contDiff_const.mul (contDiff_polyharmonicBump _)
  · exact Finset.sum_eq_zero fun a _ => by
      rw [polyharmonicBump_eq_zero (htpos a) ((htR a).trans hs), mul_zero]
  · exact ContDiff.sum fun a _ => contDiff_const.mul (contDiff_polyharmonicBump_norm _)
  · have hint : ∀ a, Integrable (fun z : 𝔼 =>
        c a * (polyharmonicBump (t a) ‖z‖ * (‖z‖ ^ 2) ^ i)) := fun a =>
      (((contDiff_polyharmonicBump_norm (t a)).continuous.mul
        ((continuous_norm.pow 2).pow i)).integrable_of_hasCompactSupport
        (hasCompactSupport_radial_mul (fun s hs => polyharmonicBump_eq_zero (htpos a) hs) _)).const_mul _
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ fun a _ => hint a]
    simp_rw [integral_const_mul]
    have hterm : ∀ a, c a * polyharmonicBumpMoment N (t a) i =
        polyharmonicBumpMoment N 1 i / μ₀ * (d a * (t a ^ 2) ^ i) := fun a => by
      rw [polyharmonicBumpMoment_eq (htpos a), pow_add, pow_mul]
      have := (pow_pos (htpos a) N).ne'
      simp only [c]
      field_simp
    change ∑ a, c a * polyharmonicBumpMoment N (t a) i = _
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hdi := congrFun hd ⟨i, hi⟩
    simp only [Matrix.vecMul, dotProduct, Matrix.vandermonde_apply] at hdi
    rw [hdi]
    split_ifs with h0
    · subst h0; rw [mul_one]; exact div_self hμ₀.ne'
    · rw [mul_zero]

/-! ## Polyharmonic functions are reproduced by the kernel -/

local notation "𝔢" => euclideanSpaceEquiv N

/-- `Dʲ` commutes with translations. -/
theorem smoothDirac_iterate_comp_add (a : EuclideanPoint N)
    (f : EuclideanPoint N → EuclideanCliffordAlgebra N) (j : ℕ) :
    (smoothDirac^[j] fun y => f (y + a)) = fun x => (smoothDirac^[j] f) (x + a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    exact smoothDirac_comp_add a _ x

/-- **The mean value of a polyharmonic function against a reproducing kernel**, `N ≥ 2`: for `f`
smooth on an open `Ω` with `Δᵐ f = 0` there, a `C¹` profile `Φ` vanishing on `[R, ∞)` with
`∫ Φ(|z|) |z|^{2i} dz = δᵢ₀` for `i < m`, and the Euclidean ball `|y − x| < ρ`, `R < ρ`, inside `Ω`,
`∫ Φ(|y − x|) u(y) dy = u(x)` for the coordinates `u` of `f`. -/
theorem integral_radial_smul_eq_of_polyharmonic (hN : 2 ≤ N) {m : ℕ} {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {R : ℝ} (hR : 0 < R) (hΦR : ∀ s, R ≤ s → Φ s = 0)
    (hmom : ∀ i < m, ∫ z : 𝔼, Φ ‖z‖ * (‖z‖ ^ 2) ^ i = if i = 0 then 1 else 0)
    {Ω : Set (EuclideanPoint N)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint N → EuclideanCliffordAlgebra N} (hf : CliffordSmoothOn f Ω)
    (hΔ : ∀ y ∈ Ω, (smoothLaplacian^[m] f) y = 0) {x : 𝔼} {ρ : ℝ} (hRρ : R < ρ)
    (hball : ∀ y : 𝔼, ‖y - x‖ < ρ → 𝔢 y ∈ Ω) :
    ∫ y, Φ ‖y - x‖ • cliffordCoordinatesL2 f y = cliffordCoordinatesL2 f x := by
  set c := 𝔢 x
  set g : EuclideanPoint N → EuclideanCliffordAlgebra N := fun y => f (y + c) with hg_def
  set Ω₀ : Set (EuclideanPoint N) := (𝔢).symm ⁻¹' ball 0 ρ with hΩ₀_def
  have hΩ₀ : IsOpen Ω₀ := isOpen_ball.preimage (𝔢).symm.continuous
  have hρ : 0 < ρ := hR.trans hRρ
  have hstar : StarConvex ℝ 0 Ω₀ := by
    refine (Convex.linear_preimage (convex_ball (0 : 𝔼) ρ)
      ((𝔢).symm.toLinearEquiv.toLinearMap)).starConvex ?_
    simp [hρ]
  have hmaps : MapsTo (fun y => y + c) Ω₀ Ω := fun y hy => by
    have h := hball ((𝔢).symm y + x) (by rw [add_sub_cancel_right]; exact mem_ball_zero_iff.1 hy)
    have he : 𝔢 ((𝔢).symm y + x) = y + c := by simp [c]
    show y + c ∈ Ω
    rw [← he]; exact h
  have hgs : CliffordSmoothOn g Ω₀ := by
    have : cliffordCoordinates g = cliffordCoordinates f ∘ fun y => y + c := rfl
    unfold CliffordSmoothOn; rw [this]
    exact hf.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have hΔg : ∀ y ∈ Ω₀, (smoothLaplacian^[m] g) y = 0 := by
    refine (smoothLaplacian_iterate_eqOn_zero_iff hΩ₀ hgs m).2 fun y hy => ?_
    rw [hg_def, smoothDirac_iterate_comp_add]
    exact (smoothLaplacian_iterate_eqOn_zero_iff hΩ hf m).1 hΔ _ (hmaps hy)
  obtain ⟨u, hu, hgu⟩ := exists_eq_almansiSum (by omega) hΩ₀ hstar m hgs hΔg
  -- the coordinates of `g`, and of the Almansi components
  set U : ℕ → 𝔼 → EuclideanCliffordCoordinates N := fun i => cliffordCoordinatesL2 (u i)
  have hmem : ∀ z : 𝔼, ‖z‖ < ρ → 𝔢 z ∈ Ω₀ := fun z hz => by simpa [Ω₀] using hz
  have hgU : ∀ z : 𝔼, ‖z‖ < ρ →
      cliffordCoordinatesL2 g z = ∑ i ∈ Finset.range m, (-‖z‖ ^ 2) ^ i • U i z := by
    intro z hz
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, U]
    rw [hgu _ (hmem z hz), almansiSum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, ← sq_euclideanNorm, euclideanNorm_euclideanSpaceEquiv]
  have hfg : ∀ z : 𝔼, cliffordCoordinatesL2 f (x + z) = cliffordCoordinatesL2 g z := fun z => by
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, g, c, add_comm]
  have hball0 : closedBall (0 : 𝔼) R ⊆ ball 0 ρ := closedBall_subset_ball hRρ
  have hUc : ∀ i < m, ContinuousOn (U i) (closedBall 0 R) := fun i hi => by
    have h := ((hu i hi).1.continuousOn).comp (𝔢).continuous.continuousOn
      (fun z hz => hmem z (mem_ball_zero_iff.1 (hball0 hz)))
    exact h
  have hUh : ∀ i < m, InnerProductSpace.HarmonicOnNhd (U i) (ball 0 R) := fun i hi y hy =>
    harmonicAt_of_smoothLaplacian_eqOn_zero ((hu i hi).1.cliffordContDiffOn 2) hΩ₀ (hu i hi).2
      (hmem y (mem_ball_zero_iff.1 (ball_subset_ball hRρ.le hy)))
  set Φi : ℕ → ℝ → ℝ := fun i s => Φ s * (-s ^ 2) ^ i
  have hΦi : ∀ i, ContDiff ℝ 1 (Φi i) := fun i => hΦ.mul ((contDiff_id.pow 2).neg.pow i)
  have hΦiR : ∀ i, ∀ s, R ≤ s → Φi i s = 0 := fun i s hs => by simp [Φi, hΦR s hs]
  have hint : ∀ i ∈ Finset.range m, Integrable (fun z : 𝔼 => Φi i ‖z‖ • U i z) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    refine IntegrableOn.integrable_of_forall_notMem_eq_zero (s := closedBall 0 R) ?_ ?_
    · exact (((hΦi i).continuous.comp continuous_norm).continuousOn.smul (hUc i hi')).integrableOn_compact
        (isCompact_closedBall _ _)
    · intro z hz
      rw [mem_closedBall, dist_zero_right, not_le] at hz
      rw [hΦiR i _ hz.le, zero_smul]
  have hL : ∫ y, Φ ‖y - x‖ • cliffordCoordinatesL2 f y =
      ∫ z, ∑ i ∈ Finset.range m, Φi i ‖z‖ • U i z := by
    rw [← integral_add_left_eq_self _ x]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [add_sub_cancel_left, hfg]
    rcases lt_or_ge ‖z‖ ρ with hz | hz
    · rw [hgU z hz, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    · rw [hΦR _ (hRρ.le.trans hz), zero_smul]
      exact (Finset.sum_eq_zero fun i _ => by rw [hΦiR i _ (hRρ.le.trans hz), zero_smul]).symm
  rw [hL, integral_finsetSum _ hint, ← add_zero x, hfg, hgU 0 (by simpa using hρ)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hmean := integral_radial_smul_eq_of_harmonicOnNhd hN (hΦi i) (hΦiR i)
    (x := (0 : 𝔼)) (hUc i hi') (hUh i hi')
  simp only [sub_zero] at hmean
  rw [hmean]
  congr 1
  have hneg : ∫ z : 𝔼, Φi i ‖z‖ = (-1) ^ i * ∫ z : 𝔼, Φ ‖z‖ * (‖z‖ ^ 2) ^ i := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [Φi, neg_pow (‖z‖ ^ 2)]
    ring
  rw [hneg, hmom i hi']
  split_ifs with h0
  · subst h0; simp
  · simp [zero_pow h0]

/-! ## Limits of polyharmonic functions -/

section Convolution

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace F] in
/-- `‖(φ ⋆ A)(x) − (φ ⋆ B)(x)‖ ≤ ‖L‖ ‖φ‖₁ C` when `‖A − B‖ ≤ C` everywhere. -/
theorem norm_convolution_sub_le (L : E →L[ℝ] E' →L[ℝ] F) {φ : 𝔼 → E} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {A B : 𝔼 → E'} (hA : Integrable A) (hB : Integrable B) {C : ℝ}
    (hC : ∀ y, ‖A y - B y‖ ≤ C) (x : 𝔼) :
    ‖(φ ⋆[L] A) x - (φ ⋆[L] B) x‖ ≤ ‖L‖ * (∫ t, ‖φ t‖) * C := by
  have hA' := hφc.convolutionExists_left L hφ hA.locallyIntegrable x
  have hB' := hφc.convolutionExists_left L hφ hB.locallyIntegrable x
  rw [convolution_def, convolution_def, ← integral_sub hA' hB']
  have hint : Integrable fun t => ‖L‖ * ‖φ t‖ * C :=
    ((hφ.norm.integrable_of_hasCompactSupport hφc.norm).const_mul _).mul_const _
  refine (norm_integral_le_of_norm_le hint (Eventually.of_forall fun t => ?_)).trans_eq ?_
  · rw [← map_sub]
    exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_left (hC _) (by positivity))
  · rw [integral_mul_const, integral_const_mul]

omit [CompleteSpace F] in
/-- Convolution with a continuous compactly supported `φ` preserves uniform convergence of
integrable functions. -/
theorem tendstoUniformly_convolution (L : E →L[ℝ] E' →L[ℝ] F) {φ : 𝔼 → E} (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) {ι : Type*} {l : Filter ι} {G : ι → 𝔼 → E'} {g : 𝔼 → E'}
    (hG : ∀ᶠ j in l, Integrable (G j)) (hg : Integrable g) (hU : TendstoUniformly G g l) :
    TendstoUniformly (fun j => φ ⋆[L] G j) (φ ⋆[L] g) l := by
  refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
  set M := ‖L‖ * ∫ t, ‖φ t‖
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg L) (integral_nonneg fun _ => norm_nonneg _)
  filter_upwards [Metric.tendstoUniformly_iff.1 hU (δ / (M + 1)) (by positivity), hG]
    with j hj hGj x
  rw [dist_eq_norm]
  refine (norm_convolution_sub_le L hφ hφc hg hGj (C := δ / (M + 1))
    (fun y => by rw [← dist_eq_norm]; exact (hj y).le) x).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith

end Convolution

/-- The indicator of a set turns uniform convergence on the set into uniform convergence. -/
theorem tendstoUniformly_indicator {α β : Type*} [NormedAddCommGroup β] {ι : Type*}
    {l : Filter ι} {S : Set α} {G : ι → α → β} {g : α → β} (hU : TendstoUniformlyOn G g l S) :
    TendstoUniformly (fun j => S.indicator (G j)) (S.indicator g) l := by
  refine Metric.tendstoUniformly_iff.2 fun δ hδ => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU δ hδ] with j hj y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy, indicator_of_mem hy]; exact hj y hy
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, dist_self]; exact hδ

/-- The coordinates of a smooth function on `Ω`, read on `EuclideanSpace`, are smooth there. -/
theorem CliffordSmoothOn.contDiffOn_cliffordCoordinatesL2 {Ω : Set (EuclideanPoint N)}
    {f : EuclideanPoint N → EuclideanCliffordAlgebra N} (hf : CliffordSmoothOn f Ω) :
    ContDiffOn ℝ ∞ (cliffordCoordinatesL2 f) (𝔢 ⁻¹' Ω) :=
  hf.comp (𝔢).contDiff.contDiffOn fun _ hy => hy

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint N → EuclideanCliffordAlgebra N}
  {f : EuclideanPoint N → EuclideanCliffordAlgebra N} {Ω : Set (EuclideanPoint N)}

/-- **Locally, near each point**: a locally uniform limit of polyharmonic functions is smooth on a
ball about the point, and the derivatives converge uniformly there, `N ≥ 2`. -/
theorem exists_ball_tendstoUniformlyOn_fderiv_of_polyharmonic (hN : 2 ≤ N) {m : ℕ}
    (hΩ : IsOpen Ω)
    (hF : ∀ᶠ j in l, CliffordSmoothOn (F j) Ω ∧ ∀ y ∈ Ω, (smoothLaplacian^[m] (F j)) y = 0)
    (hlim : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (F j))
      (cliffordCoordinatesL2 f) l (𝔢 ⁻¹' Ω))
    {x₀ : 𝔼} (hx₀ : x₀ ∈ 𝔢 ⁻¹' Ω) :
    ∃ r > 0, ContDiffOn ℝ ∞ (cliffordCoordinatesL2 f) (ball x₀ r) ∧
      TendstoUniformlyOn (fun j => fderiv ℝ (cliffordCoordinatesL2 (F j)))
        (fderiv ℝ (cliffordCoordinatesL2 f)) l (ball x₀ r) := by
  set U := 𝔢 ⁻¹' Ω
  have hU : IsOpen U := hΩ.preimage (𝔢).continuous
  obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU x₀ hx₀
  set R := ε / 4 with hR4
  have hR : 0 < R := by positivity
  set S := closedBall x₀ (ε / 2)
  have hSU : S ⊆ U := (closedBall_subset_ball (by linarith)).trans hεU
  obtain ⟨Φ, hΦ, hΦR, hK, hmom⟩ := exists_polyharmonicKernel (N := N) m hR
  set K : 𝔼 → ℝ := fun z => Φ ‖z‖
  have hKc : HasCompactSupport K := by
    simpa [K] using hasCompactSupport_radial_mul (N := N) hΦR (fun _ => (1 : ℝ))
  set L := ContinuousLinearMap.lsmul ℝ ℝ (E := EuclideanCliffordCoordinates N)
  have hFc : ∀ᶠ j in l, ContinuousOn (cliffordCoordinatesL2 (F j)) U :=
    hF.mono fun _ hj => hj.1.contDiffOn_cliffordCoordinatesL2.continuousOn
  have hfc : ContinuousOn (cliffordCoordinatesL2 f) U := hlim.continuousOn hFc.frequently
  have hint : ∀ {g : 𝔼 → EuclideanCliffordCoordinates N}, ContinuousOn g U →
      Integrable (S.indicator g) := fun hg =>
    (integrable_indicator_iff measurableSet_closedBall).2
      ((hg.mono hSU).integrableOn_compact (isCompact_closedBall _ _))
  set G : ι → 𝔼 → EuclideanCliffordCoordinates N := fun j => S.indicator (cliffordCoordinatesL2 (F j))
  set g := S.indicator (cliffordCoordinatesL2 f)
  have hGi : ∀ᶠ j in l, Integrable (G j) := hFc.mono fun _ hj => hint hj
  have hgi : Integrable g := hint hfc
  have hGU : TendstoUniformly G g l := tendstoUniformly_indicator
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).1 hlim S hSU (isCompact_closedBall _ _))
  -- the approximants are reproduced near `x₀`
  have hrep : ∀ᶠ j in l, EqOn (K ⋆[L] G j) (cliffordCoordinatesL2 (F j)) (ball x₀ R) := by
    filter_upwards [hF] with j hj x hx
    rw [convolution_def]
    simp only [L, ContinuousLinearMap.lsmul_apply]
    have hcv : ∫ t, K t • G j (x - t) = ∫ s, K (x - s) • G j s := by
      rw [← integral_sub_left_eq_self (fun s => K (x - s) • G j s) volume x]
      simp only [sub_sub_cancel]
    rw [hcv]
    have hpt : ∀ s, K (x - s) • G j s = Φ ‖s - x‖ • cliffordCoordinatesL2 (F j) s := by
      intro s
      simp only [K, norm_sub_rev x s]
      by_cases hs : s ∈ S
      · simp only [G, indicator_of_mem hs]
      · rw [show G j s = 0 from indicator_of_notMem hs _]
        have hxs : R ≤ ‖s - x‖ := by
          rw [mem_closedBall, dist_eq_norm, not_le] at hs
          rw [mem_ball, dist_eq_norm] at hx
          have := norm_sub_le_norm_sub_add_norm_sub s x x₀
          rw [hR4] at hx ⊢
          linarith
        simp [hΦR _ hxs]
    simp_rw [hpt]
    refine integral_radial_smul_eq_of_polyharmonic hN (hΦ.of_le (by exact_mod_cast le_top)) hR
      hΦR hmom hΩ hj.1 hj.2 (ρ := ε / 2) (by rw [hR4]; linarith) fun y hy => hεU ?_
    rw [mem_ball, dist_eq_norm]
    rw [mem_ball, dist_eq_norm] at hx
    have := norm_sub_le_norm_sub_add_norm_sub y x x₀
    rw [hR4] at hx
    linarith
  -- so is the limit
  have hreplim : EqOn (K ⋆[L] g) (cliffordCoordinatesL2 f) (ball x₀ R) := fun x hx => by
    have h1 : Tendsto (fun j => (K ⋆[L] G j) x) l (𝓝 ((K ⋆[L] g) x)) :=
      (tendstoUniformly_convolution L hK.continuous hKc hGi hgi hGU).tendsto_at x
    have h2 : Tendsto (fun j => cliffordCoordinatesL2 (F j) x) l (𝓝 (cliffordCoordinatesL2 f x)) :=
      hlim.tendsto_at (hεU (ball_subset_ball (by rw [hR4]; linarith) hx))
    refine tendsto_nhds_unique (h1.congr' ?_) h2
    filter_upwards [hrep] with j hj
    exact hj hx
  refine ⟨R, hR, ?_, ?_⟩
  · exact ((hKc.contDiff_convolution_left L hK hgi.locallyIntegrable).contDiffOn).congr
      fun x hx => (hreplim hx).symm
  · have hK1 : ContDiff ℝ 1 K := hK.of_le (by exact_mod_cast le_top)
    have hfd : ∀ {G' : 𝔼 → EuclideanCliffordCoordinates N} {u : 𝔼 → EuclideanCliffordCoordinates N},
        Integrable G' → EqOn (K ⋆[L] G') u (ball x₀ R) → EqOn
          (fun x => (fderiv ℝ K ⋆[L.precompL 𝔼] G') x) (fderiv ℝ u) (ball x₀ R) := by
      intro G' u hG' hu x hx
      show (fderiv ℝ K ⋆[L.precompL 𝔼] G') x = _
      rw [← (hKc.hasFDerivAt_convolution_left L hK1 hG'.locallyIntegrable x).fderiv]
      refine Filter.EventuallyEq.fderiv_eq ?_
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hu hy
    refine ((tendstoUniformly_convolution (L.precompL 𝔼) (hK.continuous_fderiv (by simp))
      (hKc.fderiv (𝕜 := ℝ)) hGi hgi hGU).tendstoUniformlyOn.congr ?_).congr_right (hfd hgi hreplim)
    filter_upwards [hGi, hrep] with j hj1 hj2
    exact hfd hj1 hj2

/-- **A locally uniform limit of polyharmonic functions is smooth, and its derivatives are the
locally uniform limits of those of the approximants**, `N ≥ 2`: for smooth `Fⱼ` with `Δᵐ Fⱼ = 0`
on an open `Ω` whose coordinates converge locally uniformly to those of `f`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_polyharmonic (hN : 2 ≤ N) {m : ℕ} (hΩ : IsOpen Ω)
    (hF : ∀ᶠ j in l, CliffordSmoothOn (F j) Ω ∧ ∀ y ∈ Ω, (smoothLaplacian^[m] (F j)) y = 0)
    (hlim : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (F j))
      (cliffordCoordinatesL2 f) l (𝔢 ⁻¹' Ω)) :
    CliffordSmoothOn f Ω ∧
      TendstoLocallyUniformlyOn (fun j => fderiv ℝ (cliffordCoordinatesL2 (F j)))
        (fderiv ℝ (cliffordCoordinatesL2 f)) l (𝔢 ⁻¹' Ω) := by
  have hloc := fun x (hx : x ∈ 𝔢 ⁻¹' Ω) =>
    exists_ball_tendstoUniformlyOn_fderiv_of_polyharmonic hN hΩ hF hlim hx
  have hsm : ContDiffOn ℝ ∞ (cliffordCoordinatesL2 f) (𝔢 ⁻¹' Ω) :=
    contDiffOn_of_locally_contDiffOn fun x hx => by
      obtain ⟨r, hr, h1, -⟩ := hloc x hx
      exact ⟨ball x r, isOpen_ball, mem_ball_self hr, h1.mono inter_subset_right⟩
  refine ⟨?_, tendstoLocallyUniformlyOn_of_forall_exists_nhds fun x hx => ?_⟩
  · have h := hsm.comp (𝔢).symm.contDiff.contDiffOn (fun y hy => by simpa using hy)
    refine h.congr fun y _ => ?_
    simp [cliffordCoordinatesL2]
  · obtain ⟨r, hr, -, h2⟩ := hloc x hx
    exact ⟨ball x r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr), h2⟩

end Limits

/-! ## `(k)`-monogenic limits -/

/-- Locally uniform convergence survives an eventual change of the approximants on the set. -/
theorem TendstoLocallyUniformlyOn.congr_eventually {α β ι : Type*} [TopologicalSpace α]
    [UniformSpace β] {F G : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (hf : TendstoLocallyUniformlyOn F f p s) (hg : ∀ᶠ n in p, EqOn (F n) (G n) s) :
    TendstoLocallyUniformlyOn G f p s := by
  intro u hu x hx
  obtain ⟨t, ht, h⟩ := hf u hu x hx
  refine ⟨t ∩ s, inter_mem ht self_mem_nhdsWithin, ?_⟩
  filter_upwards [h, hg] with n h1 h2 y hy
  rw [← h2 hy.2]; exact h1 y hy.1

/-- If `h = 0` on an open `Ω`, so is every `Dʳ h`. -/
theorem smoothDirac_iterate_eqOn_zero_of_eqOn_zero {Ω : Set (EuclideanPoint N)} (hΩ : IsOpen Ω)
    {h : EuclideanPoint N → EuclideanCliffordAlgebra N} (h0 : ∀ y ∈ Ω, h y = 0) (r : ℕ) :
    ∀ y ∈ Ω, (smoothDirac^[r] h) y = 0 := by
  induction r with
  | zero => exact h0
  | succ r ih =>
    intro y hy
    rw [Function.iterate_succ_apply',
      smoothDirac_congr_of_eventuallyEq (g := 0)
        (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) ih), smoothDirac_zero, Pi.zero_apply]

/-- `D` in coordinates on `EuclideanSpace`: `𝔈(D h)(y) = Λ(Du(y))` for the coordinates `u` of a
function smooth near `y`, `Λ T = ∑ᵢ eᵢ T(eᵢ)`. -/
def diracOfFDeriv (N : ℕ) :
    (EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanCliffordCoordinates N) →L[ℝ]
      EuclideanCliffordCoordinates N :=
  ∑ i, (cliffordCoordinateMulι i).comp
    (ContinuousLinearMap.apply ℝ _ ((euclideanSpaceEquiv N).symm (standardBasisVector i)))

theorem cliffordCoordinatesL2_smoothDirac {Ω : Set (EuclideanPoint N)} (hΩ : IsOpen Ω)
    {h : EuclideanPoint N → EuclideanCliffordAlgebra N} (hh : CliffordSmoothOn h Ω) {y : 𝔼}
    (hy : y ∈ 𝔢 ⁻¹' Ω) :
    cliffordCoordinatesL2 (smoothDirac h) y =
      diracOfFDeriv N (fderiv ℝ (cliffordCoordinatesL2 h) y) := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates h) (𝔢 y) :=
    (hh.contDiffAt (hΩ.mem_nhds hy)).differentiableAt (by simp)
  have := euclideanCliffordCoordinateEquiv_smoothDirac hd
  simp only [ContinuousLinearEquiv.symm_apply_apply] at this
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, this, diracOfFDeriv,
    FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.apply_apply]

section KLimits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → EuclideanPoint N → EuclideanCliffordAlgebra N}
  {f : EuclideanPoint N → EuclideanCliffordAlgebra N} {Ω : Set (EuclideanPoint N)}

/-- **`D` passes to locally uniform limits of polyharmonic functions**, `N ≥ 2`. -/
theorem tendstoLocallyUniformlyOn_smoothDirac_of_polyharmonic (hN : 2 ≤ N) {m : ℕ}
    (hΩ : IsOpen Ω)
    (hF : ∀ᶠ j in l, CliffordSmoothOn (F j) Ω ∧ ∀ y ∈ Ω, (smoothLaplacian^[m] (F j)) y = 0)
    (hlim : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (F j))
      (cliffordCoordinatesL2 f) l (𝔢 ⁻¹' Ω)) :
    CliffordSmoothOn f Ω ∧
      TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (smoothDirac (F j)))
        (cliffordCoordinatesL2 (smoothDirac f)) l (𝔢 ⁻¹' Ω) := by
  obtain ⟨hf, hfd⟩ := tendstoLocallyUniformlyOn_fderiv_of_polyharmonic hN hΩ hF hlim
  refine ⟨hf, ?_⟩
  refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr_eventually
    ((diracOfFDeriv N).uniformContinuous.comp_tendstoLocallyUniformlyOn hfd) ?_)
    fun y hy => (cliffordCoordinatesL2_smoothDirac hΩ hf hy).symm
  filter_upwards [hF] with j hj y hy
  exact (cliffordCoordinatesL2_smoothDirac hΩ hj.1 hy).symm

/-- **Weierstrass's theorem for `Dᵏ`, with derivatives** [BraHM, Theorem 4.1, p. 6], `N ≥ 2`: if
smooth `Fⱼ` with `Dᵏ Fⱼ = 0` on an open `Ω` converge locally uniformly, coordinatewise, to `f`, then
every `Dⁱ f` is smooth and `Dⁱ Fⱼ → Dⁱ f` locally uniformly. -/
theorem tendstoLocallyUniformlyOn_smoothDirac_iterate (hN : 2 ≤ N) {k : ℕ} (hΩ : IsOpen Ω)
    (hF : ∀ᶠ j in l, CliffordSmoothOn (F j) Ω ∧ ∀ y ∈ Ω, (smoothDirac^[k] (F j)) y = 0)
    (hlim : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (F j))
      (cliffordCoordinatesL2 f) l (𝔢 ⁻¹' Ω)) (i : ℕ) :
    CliffordSmoothOn (smoothDirac^[i] f) Ω ∧
      TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (smoothDirac^[i] (F j)))
        (cliffordCoordinatesL2 (smoothDirac^[i] f)) l (𝔢 ⁻¹' Ω) := by
  -- every `Dⁱ Fⱼ` is polyharmonic of order `k`
  have hpoly : ∀ i, ∀ᶠ j in l, CliffordSmoothOn (smoothDirac^[i] (F j)) Ω ∧
      ∀ y ∈ Ω, (smoothLaplacian^[k] (smoothDirac^[i] (F j))) y = 0 := fun i => by
    filter_upwards [hF] with j hj
    have hs := hj.1.smoothDirac_iterate hΩ i
    refine ⟨hs, (smoothLaplacian_iterate_eqOn_zero_iff hΩ hs k).2 fun y hy => ?_⟩
    rw [← Function.iterate_add_apply, show 2 * k + i = (k + i) + k by ring,
      Function.iterate_add_apply]
    exact smoothDirac_iterate_eqOn_zero_of_eqOn_zero hΩ hj.2 _ y hy
  induction i with
  | zero => exact ⟨(tendstoLocallyUniformlyOn_smoothDirac_of_polyharmonic hN hΩ (hpoly 0) hlim).1,
      hlim⟩
  | succ i ih =>
    obtain ⟨-, h2⟩ := tendstoLocallyUniformlyOn_smoothDirac_of_polyharmonic hN hΩ (hpoly i) ih.2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']; exact ih.1.smoothDirac hΩ
    · simp only [Function.iterate_succ_apply']; exact h2

/-- **Weierstrass's theorem for `Dᵏ`** [Bra76b, Theorem 1.7, p. 140], `N ≥ 2`: a locally uniform
limit of smooth functions with `Dᵏ Fⱼ = 0` on an open `Ω` is smooth with `Dᵏ f = 0` there. -/
theorem smoothDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn (hN : 2 ≤ N) {k : ℕ}
    (hΩ : IsOpen Ω)
    (hF : ∀ᶠ j in l, CliffordSmoothOn (F j) Ω ∧ ∀ y ∈ Ω, (smoothDirac^[k] (F j)) y = 0)
    (hlim : TendstoLocallyUniformlyOn (fun j => cliffordCoordinatesL2 (F j))
      (cliffordCoordinatesL2 f) l (𝔢 ⁻¹' Ω)) :
    CliffordSmoothOn f Ω ∧ ∀ y ∈ Ω, (smoothDirac^[k] f) y = 0 := by
  refine ⟨(tendstoLocallyUniformlyOn_smoothDirac_iterate hN hΩ hF hlim 0).1, fun y hy => ?_⟩
  have h := (tendstoLocallyUniformlyOn_smoothDirac_iterate hN hΩ hF hlim k).2.tendsto_at
    (show (𝔢).symm y ∈ 𝔢 ⁻¹' Ω by simpa using hy)
  have h0 : Tendsto (fun j => cliffordCoordinatesL2 (smoothDirac^[k] (F j)) ((𝔢).symm y)) l
      (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [hF] with j hj
    simp [cliffordCoordinatesL2, cliffordCoordinates_apply, hj.2 y hy])
  have := tendsto_nhds_unique h h0
  simp only [cliffordCoordinatesL2, cliffordCoordinates_apply,
    ContinuousLinearEquiv.apply_symm_apply] at this
  exact (euclideanCliffordCoordinateEquiv N).injective (by rw [this, map_zero])

end KLimits

end CliffordAnalysis
