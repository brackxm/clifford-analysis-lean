/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.HarmonicConvergence

/-!
# The gradient estimate and Liouville's theorem

For `n ≥ 2`, a function harmonic on `B(x, R)`, continuous on the closed ball and bounded there by
`M`, satisfies `|Du(x) v| ≤ n M |v| / R` (`abs_fderiv_apply_le_of_harmonicOnNhd`): near `x` it is the
Poisson integral of its values on the sphere (`fderiv_apply_eq_integral_of_harmonicOnNhd`), and at
the centre the gradient of the kernel is `n ω` (`poissonKernelGrad_zero`); if `u ≥ 0`, the mean value
gives `|Du(x) v| ≤ n u(x) |v| / R` (`abs_fderiv_apply_le_of_harmonicOnNhd_of_nonneg`).  Letting `R → ∞`, **a bounded harmonic function on `ℝⁿ` is constant**
(`eq_const_of_harmonicOnNhd_univ`, coordinatewise `eq_const_of_harmonicOnNhd_univ_pi`), and so is a
bounded `C²` function with `D f = 0` (`eq_const_of_smoothDirac_eq_zero`)
[DSS92, II.1.6.3, Theorem 2 (ii), p. 187], [BDS82, 12.3.11, p. 99]; with a limit at infinity it is
constant (`eq_const_of_smoothDirac_eq_zero_of_tendsto`), and `0` if the limit is
(`eq_zero_of_smoothDirac_eq_zero_of_tendsto`) [BDS82, 12.3.12, p. 99; 17.9, p. 147].  Boundedness
can be weakened to `u(y) = o(|y|)` at infinity (`eq_const_of_harmonicOnNhd_univ_of_isLittleO`),
also for monogenic functions (`eq_const_of_smoothDirac_eq_zero_of_isLittleO`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- At the centre, the gradient of the Poisson kernel is `n ω`. -/
theorem poissonKernelGrad_zero (ω : unitSphere n) :
    poissonKernelGrad n (ω : 𝔼) 0 = (n : ℝ) • (ω : 𝔼) := by
  have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
  simp [poissonKernelGrad, hω]

/-- A harmonic function on `B(x, R)`, continuous on `B̄(x, R)`, has
`Du(x) v = ∫ u(x + Rω) σ⁻¹ ⟨∇P(ω, 0), v/R⟩ dσ(ω)`, `n ≥ 2`: near `x` it is the Poisson integral of
its values on the sphere. -/
theorem fderiv_apply_eq_integral_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {x : 𝔼} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousOn u (closedBall x R)) (hu : HarmonicOnNhd u (ball x R)) (v : 𝔼) :
    fderiv ℝ u x v = ∫ ω, u (x + R • (ω : 𝔼)) *
      (((sphereMeasure n).real Set.univ)⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) 0) (R⁻¹ • v))
        ∂sphereMeasure n := by
  set g : unitSphere n → ℝ := fun ω => u (x + R • (ω : 𝔼))
  have hg : Continuous g := hc.comp_continuous (by fun_prop) (add_smul_mem_closedBall x hR.le)
  have hfd : fderiv ℝ u x v = fderiv ℝ (poissonIntegral n g) 0 (R⁻¹ • v) := by
    rw [← fderiv_poissonIntegral_ball_apply hg x R v]
    congr 1
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [ball_mem_nhds x hR] with y hy
    exact eq_poissonIntegral_ball_of_harmonicOnNhd hn hR hc hu hy
  rw [hfd, fderiv_poissonIntegral_apply hg (by simp) (R⁻¹ • v)]

/-- **The gradient estimate**: a harmonic function on `B(x, R)`, continuous on `B̄(x, R)` and
bounded there by `M`, has `|Du(x) v| ≤ n M |v| / R`, `n ≥ 2`. -/
theorem abs_fderiv_apply_le_of_harmonicOnNhd (hn : 2 ≤ n) {u : 𝔼 → ℝ} {x : 𝔼} {R M : ℝ}
    (hR : 0 < R) (hc : ContinuousOn u (closedBall x R)) (hu : HarmonicOnNhd u (ball x R))
    (hM : ∀ y ∈ closedBall x R, |u y| ≤ M) (v : 𝔼) :
    |fderiv ℝ u x v| ≤ n * M * ‖v‖ / R := by
  set g : unitSphere n → ℝ := fun ω => u (x + R • (ω : 𝔼))
  have hφ : ∀ ω : unitSphere n, x + R • (ω : 𝔼) ∈ closedBall x R :=
    add_smul_mem_closedBall x hR.le
  have hg : Continuous g := hc.comp_continuous (by fun_prop) hφ
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  rw [fderiv_apply_eq_integral_of_harmonicOnNhd hn hR hc hu v]
  have hbound : ∀ ω : unitSphere n, ‖g ω * (σ⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) 0)
      (R⁻¹ • v))‖ ≤ σ⁻¹ * (n * M * ‖v‖ / R) := fun ω => by
    have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
    rw [poissonKernelGrad_zero, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hσ)]
    have h1 := hM _ (hφ ω)
    have h2 : |inner ℝ ((n : ℝ) • (ω : 𝔼)) (R⁻¹ • v)| ≤ n * ‖v‖ / R := by
      refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, hω, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
        abs_of_pos hR, Nat.abs_cast]
      field_simp
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
    calc |g ω| * (σ⁻¹ * |inner ℝ ((n : ℝ) • (ω : 𝔼)) (R⁻¹ • v)|)
        ≤ M * (σ⁻¹ * (n * ‖v‖ / R)) := by
          gcongr
      _ = σ⁻¹ * (n * M * ‖v‖ / R) := by ring
  calc |∫ ω, g ω * (σ⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) 0) (R⁻¹ • v)) ∂sphereMeasure n|
      ≤ ∫ ω, σ⁻¹ * (n * M * ‖v‖ / R) ∂sphereMeasure n := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall hbound)
    _ = n * M * ‖v‖ / R := by
        rw [integral_const, smul_eq_mul]
        change σ * _ = _
        field_simp

/-- **The gradient estimate for nonnegative harmonic functions**: a harmonic function on `B(x, R)`,
continuous and nonnegative on `B̄(x, R)`, has `|Du(x) v| ≤ n u(x) |v| / R`, `n ≥ 2`: the kernel's
gradient at the centre is `n ω`, and the mean of `u` on the sphere is `u(x)`. -/
theorem abs_fderiv_apply_le_of_harmonicOnNhd_of_nonneg (hn : 2 ≤ n) {u : 𝔼 → ℝ} {x : 𝔼} {R : ℝ}
    (hR : 0 < R) (hc : ContinuousOn u (closedBall x R)) (hu : HarmonicOnNhd u (ball x R))
    (hpos : ∀ y ∈ closedBall x R, 0 ≤ u y) (v : 𝔼) :
    |fderiv ℝ u x v| ≤ n * u x * ‖v‖ / R := by
  set g : unitSphere n → ℝ := fun ω => u (x + R • (ω : 𝔼))
  have hφ : ∀ ω : unitSphere n, x + R • (ω : 𝔼) ∈ closedBall x R :=
    add_smul_mem_closedBall x hR.le
  have hg : Continuous g := hc.comp_continuous (by fun_prop) hφ
  set σ := (sphereMeasure n).real Set.univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (by omega)
  have hmean : u x = σ⁻¹ * ∫ ω, g ω ∂sphereMeasure n := by
    simpa [smul_eq_mul] using eq_inv_smul_integral_of_harmonicOnNhd hn hR hc hu
  rw [fderiv_apply_eq_integral_of_harmonicOnNhd hn hR hc hu v]
  have hbound : ∀ ω : unitSphere n, ‖g ω * (σ⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) 0)
      (R⁻¹ • v))‖ ≤ g ω * (σ⁻¹ * (n * ‖v‖ / R)) := fun ω => by
    have hω : ‖(ω : 𝔼)‖ = 1 := mem_unitSphere_iff.1 ω.2
    have hg0 : 0 ≤ g ω := hpos _ (hφ ω)
    rw [poissonKernelGrad_zero, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hσ),
      abs_of_nonneg hg0]
    have h2 : |inner ℝ ((n : ℝ) • (ω : 𝔼)) (R⁻¹ • v)| ≤ n * ‖v‖ / R := by
      refine (abs_real_inner_le_norm _ _).trans (le_of_eq ?_)
      rw [norm_smul, norm_smul, hω, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv,
        abs_of_pos hR, Nat.abs_cast]
      field_simp
    gcongr
  have hi : Integrable g (sphereMeasure n) := integrable_sphereMeasure_of_continuous hg
  calc |∫ ω, g ω * (σ⁻¹ * inner ℝ (poissonKernelGrad n (ω : 𝔼) 0) (R⁻¹ • v)) ∂sphereMeasure n|
      ≤ ∫ ω, g ω * (σ⁻¹ * (n * ‖v‖ / R)) ∂sphereMeasure n := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le (hi.mul_const _) (Eventually.of_forall hbound)
    _ = n * u x * ‖v‖ / R := by
        rw [integral_mul_const, hmean]
        field_simp

/-- **Liouville's theorem for harmonic functions**, `n ≥ 2`: a bounded harmonic function on `ℝⁿ`
is constant. -/
theorem eq_const_of_harmonicOnNhd_univ (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {M : ℝ} (hM : ∀ y, |u y| ≤ M) (x y : 𝔼) : u x = u y := by
  have hdiff : Differentiable ℝ u := fun z => (hu z trivial).1.differentiableAt (by norm_num)
  have hzero : ∀ z, fderiv ℝ u z = 0 := by
    intro z
    ext v
    rw [zero_apply]
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    set R : ℝ := (n * |M| * ‖v‖ + 1) / ε
    have hR : 0 < R := by positivity
    have h := abs_fderiv_apply_le_of_harmonicOnNhd (x := z) hn hR (hu.continuousOn.mono (Set.subset_univ _))
      (hu.mono (Set.subset_univ _)) (fun w _ => (hM w).trans (le_abs_self M)) v
    refine h.trans ?_
    rw [zero_add, div_le_iff₀ hR]
    simp only [R]
    rw [mul_div_assoc', le_div_iff₀ hε]
    nlinarith
  exact is_const_of_fderiv_eq_zero hdiff hzero x y

/-- `u = o(|y|^m)` at infinity and `u` continuous give `|u(y)| ≤ ε |y|^m + C` for each `ε > 0`:
the bound holds off a compact set, and `u` is bounded on it. -/
theorem exists_abs_le_add_of_isLittleO {u : 𝔼 → ℝ} (hcont : Continuous u) {m : ℕ}
    (ho : u =o[cocompact 𝔼] fun y => ‖y‖ ^ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ C, 0 ≤ C ∧ ∀ w, |u w| ≤ ε * ‖w‖ ^ m + C := by
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 (ho.bound hε)
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨|C|, abs_nonneg C, fun w => ?_⟩
  have hw0 : 0 ≤ ε * ‖w‖ ^ m := by positivity
  by_cases hw : w ∈ t
  · have := hC w hw
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C]
  · have := hts hw
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_pow, abs_norm] at this
    linarith [abs_nonneg C]

/-- **Liouville's theorem for sublinear growth**, `n ≥ 2`: a harmonic function on `ℝⁿ` with
`u(y) = o(|y|)` at infinity is constant.  Outside a compact set `|u(y)| ≤ ε|y|`, so
`|u| ≤ ε(|x| + R) + C` on `B̄(x, R)`, and the gradient estimate gives `|Du(x) v| ≤ n ε |v| + O(1/R)`. -/
theorem eq_const_of_harmonicOnNhd_univ_of_isLittleO (hn : 2 ≤ n) {u : 𝔼 → ℝ}
    (hu : HarmonicOnNhd u Set.univ) (ho : u =o[cocompact 𝔼] fun y => ‖y‖) (x y : 𝔼) :
    u x = u y := by
  have hcont : Continuous u := continuousOn_univ.1 hu.continuousOn
  have hbound : ∀ ε > 0, ∃ C, ∀ w, |u w| ≤ ε * ‖w‖ + C := fun ε hε => by
    obtain ⟨C, -, hC⟩ := exists_abs_le_add_of_isLittleO hcont (m := 1) (by simpa using ho) hε
    exact ⟨C, fun w => by simpa using hC w⟩
  have hdiff : Differentiable ℝ u := fun z => (hu z trivial).1.differentiableAt (by norm_num)
  have hzero : ∀ z, fderiv ℝ u z = 0 := by
    intro z
    ext v
    rw [zero_apply]
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun δ hδ => ?_)
    set A : ℝ := n * ‖v‖
    have hA : 0 ≤ A := by positivity
    set ε : ℝ := δ / (2 * (A + 1))
    have hε : 0 < ε := by positivity
    have hAε : A * ε ≤ δ / 2 := by
      have h1 : A * ε = δ / 2 * (A / (A + 1)) := by simp only [ε]; field_simp
      rw [h1]
      exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
    obtain ⟨C, hC⟩ := hbound ε hε
    set R : ℝ := 2 * (A * (ε * ‖z‖ + |C|) + 1) / δ
    have hR : 0 < R := by positivity
    have hδR : δ * R = 2 * (A * (ε * ‖z‖ + |C|) + 1) := by simp only [R]; field_simp
    have hM : ∀ w ∈ closedBall z R, |u w| ≤ ε * (‖z‖ + R) + C := fun w hw => by
      have : ‖w‖ ≤ ‖z‖ + R := by
        have := mem_closedBall.1 hw
        rw [dist_eq_norm] at this
        linarith [norm_le_norm_add_norm_sub' w z]
      nlinarith [hC w]
    have h := abs_fderiv_apply_le_of_harmonicOnNhd hn hR hcont.continuousOn
      (hu.mono (Set.subset_univ _)) hM v
    refine h.trans ?_
    rw [zero_add, div_le_iff₀ hR]
    have h1 : A * ε * R ≤ δ / 2 * R := mul_le_mul_of_nonneg_right hAε hR.le
    have h2 : A * C ≤ A * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) hA
    have h3 : 0 ≤ A * (ε * ‖z‖) := by positivity
    calc (n : ℝ) * (ε * (‖z‖ + R) + C) * ‖v‖ = A * (ε * ‖z‖) + A * ε * R + A * C := by
          simp only [A]; ring
      _ ≤ δ * R := by nlinarith
  exact is_const_of_fderiv_eq_zero hdiff hzero x y

/-- **Liouville's theorem**, for values in `ι → ℝ`, coordinatewise. -/
theorem eq_const_of_harmonicOnNhd_univ_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι] {u : 𝔼 → ι → ℝ}
    (hu : HarmonicOnNhd u Set.univ) {M : ℝ} (hM : ∀ y, ‖u y‖ ≤ M) (x y : 𝔼) : u x = u y :=
  funext fun i => eq_const_of_harmonicOnNhd_univ hn
    (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))
    (fun w => by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm (u w) i).trans (hM w)) x y

/-- **Liouville's theorem for monogenic functions** [DSS92, II.1.6.3, Theorem 2 (ii), p. 187],
[BDS82, 12.3.11, p. 99]: a bounded `C²` function on `ℝⁿ` with `D f = 0` is constant, `n ≥ 2`. -/
theorem eq_const_of_smoothDirac_eq_zero (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {M : ℝ} (hM : ∀ x, ‖cliffordCoordinates f x‖ ≤ M)
    (x y : EuclideanPoint n) : f x = f y := by
  have hH : HarmonicOnNhd (cliffordCoordinatesL2 f) Set.univ := fun z _ =>
    harmonicAt_of_cliffordContDiff hf hD z
  have h := eq_const_of_harmonicOnNhd_univ_pi hn hH (M := M) (fun z => hM _)
    ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm y)
  simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply,
    cliffordCoordinates_apply] at h
  exact (euclideanCliffordCoordinateEquiv n).injective h

/-- **An entire monogenic function with a limit at infinity is constant** [BDS82, 12.3.12, p. 99],
`n ≥ 2`: the limit bounds its coordinates off a compact set, continuity on it. -/
theorem eq_const_of_smoothDirac_eq_zero_of_tendsto (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) {c : EuclideanCliffordCoordinates n}
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 c)) (x y : EuclideanPoint n) :
    f x = f y := by
  have hcont : Continuous (cliffordCoordinates f) := hf.continuous
  obtain ⟨t, ht, hts⟩ := mem_cocompact.1 (hlim (ball_mem_nhds c one_pos))
  obtain ⟨C, hC⟩ := ht.exists_bound_of_continuousOn hcont.continuousOn
  refine eq_const_of_smoothDirac_eq_zero hn hf hD (M := max C (‖c‖ + 1)) (fun z => ?_) x y
  by_cases hz : z ∈ t
  · exact (hC z hz).trans (le_max_left _ _)
  · have hzc : dist (cliffordCoordinates f z) c < 1 := hts hz
    have := norm_le_norm_add_norm_sub' (cliffordCoordinates f z) c
    rw [← dist_eq_norm] at this
    exact le_max_of_le_right (by linarith)

/-- **The only entire monogenic function regular at infinity is zero** [BDS82, 17.9, p. 147],
`M̃(ℝ^{n+1}) = {0}`, `n + 1 ≥ 2`: a `C²` function on `ℝ^{n+1}` with `D f = 0` and `f → 0` at
infinity vanishes, by Liouville's theorem [BDS82, 12.3.12, p. 99]
(`eq_const_of_smoothDirac_eq_zero_of_tendsto`). -/
theorem eq_zero_of_smoothDirac_eq_zero_of_tendsto (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 0)) :
    f = 0 := by
  funext x
  have hc : cliffordCoordinates f = fun _ => cliffordCoordinates f x := funext fun y => by
    simp only [cliffordCoordinates_apply,
      eq_const_of_smoothDirac_eq_zero_of_tendsto hn hf hD hlim y x]
  have h0 : cliffordCoordinates f x = 0 := by
    rw [hc] at hlim
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  rw [cliffordCoordinates_apply] at h0
  exact (euclideanCliffordCoordinateEquiv (n + 1)).injective (by simpa using h0)

/-- **Liouville's theorem for sublinear growth**, for values in `ι → ℝ`, coordinatewise. -/
theorem eq_const_of_harmonicOnNhd_univ_of_isLittleO_pi (hn : 2 ≤ n) {ι : Type*} [Fintype ι]
    {u : 𝔼 → ι → ℝ} (hu : HarmonicOnNhd u Set.univ) (ho : u =o[cocompact 𝔼] fun y => ‖y‖)
    (x y : 𝔼) : u x = u y :=
  funext fun i => eq_const_of_harmonicOnNhd_univ_of_isLittleO hn
    (hu.comp_CLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i))
    ((Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w => by
      simpa using norm_le_pi_norm (u w) i)).trans_isLittleO ho) x y

/-- **Liouville's theorem for sublinear growth for monogenic functions**, `n ≥ 2`: a `C²` function
on `ℝⁿ` with `D f = 0` and `f(y) = o(|y|)` at infinity is constant. -/
theorem eq_const_of_smoothDirac_eq_zero_of_isLittleO (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (hD : smoothDirac f = 0) (ho : cliffordCoordinatesL2 f =o[cocompact _] fun y => ‖y‖)
    (x y : EuclideanPoint n) : f x = f y := by
  have hH : HarmonicOnNhd (cliffordCoordinatesL2 f) Set.univ := fun z _ =>
    harmonicAt_of_cliffordContDiff hf hD z
  have h := eq_const_of_harmonicOnNhd_univ_of_isLittleO_pi hn hH ho
    ((euclideanSpaceEquiv n).symm x) ((euclideanSpaceEquiv n).symm y)
  simp only [cliffordCoordinatesL2, ContinuousLinearEquiv.apply_symm_apply,
    cliffordCoordinates_apply] at h
  exact (euclideanCliffordCoordinateEquiv n).injective h

end CliffordAnalysis
