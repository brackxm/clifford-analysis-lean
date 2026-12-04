/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordLaguerreWavelet
public import ClassicalAnalysis.Fourier.PuncturedIntegrationByParts

/-!
# The Fourier transform of the Clifford–Laguerre wavelets

[BDeSS04, §4]: with `𝓕f(u) = ∫ e^{−i⟨x, u⟩} f(x) dx` (`cliffordHat`),

`𝓕(ψ_{l,m,α})(u) = (−i)ˡ uˡ 𝓕(e^{−|x|} |x|^{α+2l} P⁺)(u)`

(`cliffordHat_laguerreWaveletC`), for `m ≥ 2`, `α > −m`.  The wavelet is `(−∂)ˡ` of
`e^{−|x|}|x|^{α+2l} P⁺` off the origin, and each derivative passes to the frequency side as
`𝓕(∂f)(u) = i u 𝓕(f)(u)` (`cliffordHat_diracC_axialFunC`): the axial functions
`e^{−r} r^γ (p(r) P⁺ + q(r) P⁻)`, `γ > 1 − m`, are integrable with integrable derivatives and
`|x|⁻¹|f|` integrable, which is what integration by parts against the singularity at the origin
needs (`ClassicalAnalysis/Fourier/PuncturedIntegrationByParts.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real Set MeasureTheory Polynomial Complex Filter Topology Metric
open scoped RealInnerProductSpace

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- `|e^{−r} r^γ q(r)|` at `r = |x|` is integrable on `ℝᵐ` for `γ > −m`. -/
theorem integrable_norm_expRpowPoly_comp_norm (hm : 0 < m) {γ : ℝ} (hγ : -(m : ℝ) < γ) (q : ℂ[X]) :
    Integrable (fun x : E => ‖expRpowPoly γ q ‖x‖‖) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine (integrable_fun_norm_addHaar (μ := (volume : Measure E))
    (f := fun r => ‖expRpowPoly γ q r‖)).2 ?_
  rw [finrank_euclideanSpace_fin]
  have h := (integrableOn_expRpowPoly (γ := γ + (m - 1 : ℕ)) (by rw [Nat.cast_sub hm]; push_cast; linarith)
    q).norm
  refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
  have hr : 0 < r := hr
  rw [← pow_mul_expRpowPoly_eq_shift _ _ _ hr, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr, smul_eq_mul]

theorem differentiableAt_axialFunC {u v : ℝ → ℂ} {x : E} (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖)
    (hv : DifferentiableAt ℝ v ‖x‖) : DifferentiableAt ℝ (axialFunC m u v) x := by
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hN := (hasFDerivAt_norm_euclidean hx).differentiableAt
  have hfun : axialFunC m u v = fun y => ((u ‖y‖ + v ‖y‖) / 2) • cliffordC m 1 +
      (I * (u ‖y‖ - v ‖y‖) / (2 * ‖y‖)) • cliffordVecCL m y := by
    funext y; rw [axialFunC, axialC_eq]
  rw [hfun]
  have ha : DifferentiableAt ℝ (fun t : ℝ => (u t + v t) / 2) ‖x‖ := (hu.add hv).div_const 2
  have hb : DifferentiableAt ℝ (fun t : ℝ => I * (u t - v t) / (2 * t)) ‖x‖ :=
    ((hu.sub hv).const_mul I).div (by fun_prop)
      (by exact_mod_cast mul_ne_zero two_ne_zero hr.ne')
  exact ((ha.comp x hN).smul_const _).add ((hb.comp x hN).smul (cliffordVecCL m).differentiableAt)

/-- The hypotheses of integration by parts against the singularity, for the axial functions
`e^{−r} r^γ (p P⁺ + q P⁻)`, `γ > 1 − m`. -/
theorem axialFunC_expRpowPoly_ibp (hm : 2 ≤ m) {γ : ℝ} (hγ : 1 - (m : ℝ) < γ) (p q : ℂ[X]) (w : E) :
    (∀ x ≠ 0, DifferentiableAt ℝ (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)) x) ∧
      Integrable (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)) ∧
      Integrable (fun x => fderiv ℝ (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)) x w) ∧
      IntegrableOn (fun x => ‖x‖⁻¹ * ‖axialFunC m (expRpowPoly γ p) (expRpowPoly γ q) x‖) (ball 0 1) := by
  have hm0 : 0 < m := by omega
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : ∀ (s : ℂ[X]) {r : ℝ}, 0 < r → DifferentiableAt ℝ (expRpowPoly γ s) r :=
    fun s r hr => (hasDerivAt_expRpowPoly γ s hr).differentiableAt
  have hdiff : ∀ x ≠ 0, DifferentiableAt ℝ (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)) x :=
    fun x hx => differentiableAt_axialFunC hx (hd p (norm_pos_iff.2 hx)) (hd q (norm_pos_iff.2 hx))
  -- the radial bounds
  set G : E → ℝ := fun x => ‖expRpowPoly (γ - 1) (C (γ : ℂ) * p - X * p + X * derivative p) ‖x‖‖ +
    ‖expRpowPoly (γ - 1) (C (γ : ℂ) * q - X * q + X * derivative q) ‖x‖‖ +
    (‖expRpowPoly (γ - 1) p ‖x‖‖ + ‖expRpowPoly (γ - 1) q ‖x‖‖) with hG
  have iG : Integrable G :=
    (((integrable_norm_expRpowPoly_comp_norm hm0 (by linarith) _).add
      (integrable_norm_expRpowPoly_comp_norm hm0 (by linarith) _)).add
      ((integrable_norm_expRpowPoly_comp_norm hm0 (by linarith) _).add
        (integrable_norm_expRpowPoly_comp_norm hm0 (by linarith) _)))
  have hdiv : ∀ (s : ℂ[X]) {r : ℝ}, 0 < r → ‖expRpowPoly γ s r‖ / r = ‖expRpowPoly (γ - 1) s r‖ := by
    intro s r hr
    rw [expRpowPoly, expRpowPoly, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity), abs_of_pos (by positivity),
      Real.rpow_sub hr, Real.rpow_one]
    field_simp
  have hae : ∀ᵐ x : E, x ≠ 0 := CliffordAnalysis.ae_ne_zero hm0
  have hint : Integrable (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)) := by
    refine integrable_axialFunC hm0 ?_ ?_
    · have h := (integrableOn_expRpowPoly (γ := γ + (m - 1 : ℕ)) (by rw [Nat.cast_sub hm0]; push_cast; linarith) p)
      refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
      rw [← pow_mul_expRpowPoly_eq_shift _ _ _ hr, Complex.real_smul]; push_cast; rfl
    · have h := (integrableOn_expRpowPoly (γ := γ + (m - 1 : ℕ)) (by rw [Nat.cast_sub hm0]; push_cast; linarith) q)
      refine IntegrableOn.congr_fun h (fun r hr => ?_) measurableSet_Ioi
      rw [← pow_mul_expRpowPoly_eq_shift _ _ _ hr, Complex.real_smul]; push_cast; rfl
  refine ⟨hdiff, hint, ?_, ?_⟩
  · refine (iG.const_mul ‖w‖).mono' (measurable_fderiv_apply_const ℝ _ w).aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
    refine (norm_fderiv_axialFunC_le hx (hd p hr) (hd q hr) w).trans (le_of_eq ?_)
    rw [(hasDerivAt_expRpowPoly γ p hr).deriv, (hasDerivAt_expRpowPoly γ q hr).deriv, add_div, hdiv p hr,
      hdiv q hr]
  · refine Integrable.integrableOn (iG.mono' ?_ ?_)
    · exact (measurable_norm.inv.aestronglyMeasurable).mul hint.aestronglyMeasurable.norm
    · filter_upwards [hae] with x hx
      have hr : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), axialFunC]
      have hb := norm_axialC_le (m := m) (expRpowPoly γ p ‖x‖) (expRpowPoly γ q ‖x‖) x
      calc ‖x‖⁻¹ * ‖axialC m (expRpowPoly γ p ‖x‖) (expRpowPoly γ q ‖x‖) x‖
          ≤ ‖x‖⁻¹ * (‖expRpowPoly γ p ‖x‖‖ + ‖expRpowPoly γ q ‖x‖‖) := by gcongr
        _ = ‖expRpowPoly (γ - 1) p ‖x‖‖ + ‖expRpowPoly (γ - 1) q ‖x‖‖ := by
          rw [← hdiv p hr, ← hdiv q hr]; field_simp
        _ ≤ G x := by simp only [hG]; linarith [norm_nonneg (expRpowPoly (γ - 1)
            (C (γ : ℂ) * p - X * p + X * derivative p) ‖x‖), norm_nonneg (expRpowPoly (γ - 1)
            (C (γ : ℂ) * q - X * q + X * derivative q) ‖x‖)]

/-- **`𝓕(∂f) = iu 𝓕(f)`** for the axial functions `f = e^{−r} r^γ (p P⁺ + q P⁻)`, `γ > 1 − m`, `m ≥ 2`. -/
theorem cliffordHat_diracC_axialFunC (hm : 2 ≤ m) {γ : ℝ} (hγ : 1 - (m : ℝ) < γ) (p q : ℂ[X]) (u : E) :
    cliffordHat (diracC m (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q))) u =
      I • cliffordCoordMul (cliffordVecCL m u) (cliffordHat (axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)) u) := by
  have : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  set f := axialFunC m (expRpowPoly γ p) (expRpowPoly γ q)
  set φ : E → ℂ := fun x => Complex.exp (-(I * ⟪x, u⟫))
  have hφm : MemLp φ ⊤ := by
    refine memLp_top_of_bound (by fun_prop : Continuous φ).aestronglyMeasurable 1
      (Eventually.of_forall fun x => ?_)
    simp only [φ, Complex.norm_exp]; simp
  have hj : ∀ j : Fin m, ∫ x, φ x • fderiv ℝ f x (EuclideanSpace.single j 1) =
      (I * (u j : ℂ)) • cliffordHat f u := by
    intro j
    obtain ⟨hdiff, hint, hint', h0⟩ := axialFunC_expRpowPoly_ibp hm hγ p q (EuclideanSpace.single j 1)
    rw [integral_cexp_smul_fderiv _ u hdiff hint hint' h0, cliffordHat, EuclideanSpace.inner_single_left]
    simp [f]
  have hint' : ∀ j : Fin m, Integrable fun x => φ x • fderiv ℝ f x (EuclideanSpace.single j 1) :=
    fun j => (axialFunC_expRpowPoly_ibp hm hγ p q (EuclideanSpace.single j 1)).2.2.1.smul_of_top_right hφm
  have hpt : ∀ x, φ x • diracC m f x = ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j)
      (φ x • fderiv ℝ f x (EuclideanSpace.single j 1)) := fun x => by
    simp only [diracC, Finset.smul_sum, map_smul]
  rw [cliffordHat]
  rw [show (fun x => φ x • diracC m f x) = fun x => ∑ j : Fin m, cliffordMulC (euclideanCliffordGenerator j)
      (φ x • fderiv ℝ f x (EuclideanSpace.single j 1)) from funext hpt]
  rw [integral_finsetSum _ fun j _ => (cliffordMulC (euclideanCliffordGenerator j)).integrable_comp (hint' j)]
  simp_rw [ContinuousLinearMap.integral_comp_comm _ (hint' _), hj, map_smul]
  rw [cliffordVecCL_eq_sum, cliffordCoordMul_sum_left, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left, smul_smul]

theorem cliffordHat_neg (f : E → V) (u : E) : cliffordHat (-f) u = -cliffordHat f u := by
  simp [cliffordHat, integral_neg]

theorem cliffordHat_congr_ae {f g : E → V} (h : f =ᵐ[volume] g) (u : E) : cliffordHat f u = cliffordHat g u := by
  rw [cliffordHat, cliffordHat]
  exact integral_congr_ae (h.mono fun x hx => by simp only [hx])

/-- One step of the pairs in frequency space: `𝓕(U_{k+1}P⁺ + V_{k+1}P⁻) = −iu 𝓕(U_kP⁺ + V_kP⁻)` for
`α′ − 2k > 1 − m`, `m ≥ 2`. -/
theorem cliffordHat_axialFunC_laguerre_succ (hm : 2 ≤ m) (α' : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ)
    (hγ : 1 - (m : ℝ) < α' - 2 * k) (u : E) :
    cliffordHat (axialFunC m (laguerreAxialU m α' p₀ (k + 1)) (laguerreAxialV m α' p₀ (k + 1))) u =
      (-I) • cliffordCoordMul (cliffordVecCL m u)
        (cliffordHat (axialFunC m (laguerreAxialU m α' p₀ k) (laguerreAxialV m α' p₀ k)) u) := by
  have hae : axialFunC m (laguerreAxialU m α' p₀ (k + 1)) (laguerreAxialV m α' p₀ (k + 1)) =ᵐ[volume]
      -diracC m (axialFunC m (laguerreAxialU m α' p₀ k) (laguerreAxialV m α' p₀ k)) := by
    filter_upwards [CliffordAnalysis.ae_ne_zero (by omega : 0 < m)] with x hx
    exact (neg_diracC_axialFunC_laguerre α' p₀ k hx).symm
  rw [cliffordHat_congr_ae hae, cliffordHat_neg, laguerreAxialU_eq, laguerreAxialV_eq,
    cliffordHat_diracC_axialFunC hm hγ, ← laguerreAxialU_eq, ← laguerreAxialV_eq, neg_smul]

/-- The `k`-th pair in frequency space: `𝓕(U_kP⁺ + V_kP⁻) = (−i)ᵏ uᵏ 𝓕(U_0P⁺ + V_0P⁻)` while
`α′ − 2j > 1 − m` for `j < k`. -/
theorem cliffordHat_axialFunC_laguerre (hm : 2 ≤ m) (α' : ℝ) (p₀ : ℂ[X] × ℂ[X]) (k : ℕ)
    (hγ : 1 - (m : ℝ) < α' - 2 * k + 2) (u : E) :
    cliffordHat (axialFunC m (laguerreAxialU m α' p₀ k) (laguerreAxialV m α' p₀ k)) u =
      (-I) ^ k • cliffordCoordMul (vecPowC m u k)
        (cliffordHat (axialFunC m (laguerreAxialU m α' p₀ 0) (laguerreAxialV m α' p₀ 0)) u) := by
  induction k with
  | zero => simp [vecPowC, cliffordCoordMul_cliffordC_one_left]
  | succ k ih =>
    rw [cliffordHat_axialFunC_laguerre_succ hm α' p₀ k (by push_cast at hγ; linarith),
      ih (by push_cast at hγ; linarith), cliffordCoordMul_smul_right, smul_smul, vecPowC,
      cliffordCoordMul_assoc, pow_succ, mul_comm]

/-- **The Fourier transform of the Clifford–Laguerre wavelets** [BDeSS04, §4]: for `m ≥ 2` and
`α > −m`, `𝓕(ψ_{l,m,α})(u) = (−i)ˡ uˡ 𝓕(e^{−|x|} |x|^{α+2l} P⁺)(u)`. -/
theorem cliffordHat_laguerreWaveletC (hm : 2 ≤ m) (l : ℕ) {α : ℝ} (hα : -(m : ℝ) < α) (u : E) :
    cliffordHat (laguerreWaveletC m l α) u =
      (-I) ^ l • cliffordCoordMul (vecPowC m u l)
        (cliffordHat (fun x => ((Real.exp (-‖x‖) * ‖x‖ ^ (α + 2 * l) : ℝ) : ℂ) • heavisidePos m x) u) := by
  have hae : laguerreWaveletC m l α =ᵐ[volume]
      axialFunC m (laguerreAxialU m (α + 2 * l) (1, 0) l) (laguerreAxialV m (α + 2 * l) (1, 0) l) := by
    filter_upwards [CliffordAnalysis.ae_ne_zero (by omega : 0 < m)] with x hx
    exact laguerreWaveletC_eq_axialFunC l α hx
  rw [cliffordHat_congr_ae hae, cliffordHat_axialFunC_laguerre hm _ _ l (by linarith)]
  congr 3
  funext x
  exact laguerreSeedC_pos (α + 2 * l) x

/-! ## The Funk–Hecke constant -/

/-- **The printed Funk–Hecke theorem of [BDeSS04, §4] fails**: with the area `A_{m−1}` of `S^{m−1}` as
constant, `∫_{S^{m−1}} f(⟨ω, ξ⟩) dS(ω) = A_{m−1} ∫_{−1}^1 f(t)(1 − t²)^{(m−3)/2} dt` (degree `k = 0`)
fails at `m = 3`, `f = 1`: `4π ≠ 8π`. -/
theorem not_forall_funkHecke_printed :
    ¬ ∀ (f : ℝ → ℝ) (ξ : unitSphere 3),
      ∫ ω : unitSphere 3, f ⟪(ω : EuclideanSpace ℝ (Fin 3)), ξ⟫ ∂sphereMeasure 3 =
        sphereArea 3 * ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((3 : ℝ) - 3) / 2) := by
  intro h
  have h1 := h (fun _ => 1) ⟨EuclideanSpace.single 0 1, by simp⟩
  simp only [integral_const, smul_eq_mul, mul_one, sub_self, zero_div, Real.rpow_zero,
    intervalIntegral.integral_const, sub_neg_eq_add] at h1
  rw [show (sphereMeasure 3).real univ = sphereArea 3 from rfl, sphereArea_three] at h1
  nlinarith [Real.pi_pos]

end CliffordAnalysis
