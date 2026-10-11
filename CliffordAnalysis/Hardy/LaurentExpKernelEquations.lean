/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.LaurentExpKernelEstimate
import CliffordAnalysis.Harmonic.DerivativeConvergence
import Mathlib.Analysis.Analytic.IteratedFDeriv

/-!
# The equations for `H(u, y)`

[BDS82, 15.8.4–15.8.5, pp. 134–135], `n ≥ 3`. For `H(u, y) = ∑ₖ qₖ(u, y)/k!` and
`G(u, y) = ∑ₖ qₖ(u, y)/(k + 1)! = ∫₀¹ H(s u, y) ds` (`laurentIntKernel`,
`laurentIntKernel_eq_integral`), the source's `(1/|u|) ∫₀^{|u|} H(r u/|u|, y) dr`,

`∂_{uᵢ} H(u, y) + ∂_{yᵢ} G(u, y) = 0`   (15.5)

for `y ≠ 0` and every direction (`fderiv_laurentExpKernel_add_fderiv_laurentIntKernel`), with
`H(0, y) = E(y)` (`laurentExpKernel_zero_left`). `G` is left and right monogenic in `u`
(`laurentSeries_inv_factorial_succ_monogenic`, `laurentSeries_inv_factorial_succ_smoothRightDirac`)
and left and right monogenic in `y ≠ 0` (`laurentIntKernelFun_smoothMonogenic`), and
`(1 − Γ_u) G = H` term by term (`succ_smul_inv_factorial_succ_smul`).

## The argument

Term by term, `D_u qₖ₊₁(u, y) = −D_y qₖ(u, y)` (`fderiv_laurentKernel_left_eq_neg`): with
`qₖ(u, y) = D^k E(y)(−u, …, −u)/k!`, the derivative of `u ↦ M(u, …, u)` for a symmetric
`(k + 1)`-linear `M` is `(k + 1) M(v, u, …, u)` (`hasFDerivAt_multilinear_diag`), the iterated
derivatives of the Cauchy kernel being symmetric as it is analytic off the origin
(`iteratedFDeriv_cauchyKernel_comp_perm`), while `D_y` of `D^k E(y)(−u, …, −u)` is
`D^{k+1} E(y)(v, −u, …, −u)`. The series are differentiated term by term through
Weierstrass' theorem for all derivatives: the partial sums, monogenic polynomials in `u` and outer
spherical monogenics in `y`,
converge locally uniformly (`tendsto_sum_fderiv_laurentKernel_left`,
`tendsto_sum_fderiv_laurentKernel_right`). The converse proposition of 15.8.4, that (15.5) and the
initial value determine `H`, is `Hardy/LaurentExpKernelUniqueness.lean`.

See the reference key in `references.md`.
-/

noncomputable section

open Filter Topology Metric Set
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ## The derivative of a symmetric multilinear map along the diagonal -/

section Diagonal

/-- `(Fin.cons v (fun _ => u)) ∘ swap 0 i = update (fun _ => u) i v`. -/
theorem cons_comp_swap {E : Type*} {k : ℕ} (u v : E) (i : Fin (k + 1)) :
    (Fin.cons v (fun _ : Fin k => u) : Fin (k + 1) → E) ∘ Equiv.swap 0 i =
      Function.update (fun _ => u) i v := by
  funext j
  simp only [Function.comp_apply, Function.update_apply]
  by_cases hji : j = i
  · subst hji; simp
  · simp only [hji, ite_false]
    by_cases hj0 : j = 0
    · subst hj0
      have hi0 : i ≠ 0 := Ne.symm hji
      rw [Equiv.swap_apply_left]
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.2 hi0
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne hj0 hji]
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.2 hj0
      simp

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **The derivative of `u ↦ M(u, …, u)`** for a symmetric `(k + 1)`-linear `M`:
`v ↦ (k + 1) M(v, u, …, u)`. -/
theorem hasFDerivAt_multilinear_diag {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) F)
    (hM : ∀ (w : Fin (k + 1) → E) (σ : Equiv.Perm (Fin (k + 1))), M (w ∘ σ) = M w) (u : E) :
    HasFDerivAt (fun u => M (fun _ => u))
      (((k : ℝ) + 1) • ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E) F (fun _ => u)).comp
        M.curryLeft)) u := by
  set δ : E →L[ℝ] (Fin (k + 1) → E) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ E
  have h := (M.hasFDerivAt (fun _ => u)).comp u δ.hasFDerivAt
  have hfun : (fun u => M (fun _ : Fin (k + 1) => u)) = ⇑M ∘ ⇑δ := by funext w; rfl
  rw [hfun]
  convert h using 1
  ext v
  rw [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  have hterm : ∀ i : Fin (k + 1), M (Function.update (fun _ => u) i (δ v i)) =
      M (Fin.cons v (fun _ : Fin k => u)) := fun i => by
    rw [← cons_comp_swap, hM]; rfl
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousMultilinearMap.apply_apply, ContinuousMultilinearMap.curryLeft_apply,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rfl

end Diagonal

/-! ## The derivatives of `qₖ(u, y)` -/

local notation "𝔈c" => cliffordCoordinatesL2 (cauchyKernel n)

/-- The Cauchy kernel is analytic off the origin, in coordinates, `n ≥ 2`. -/
theorem contDiffAt_omega_cauchyKernel (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    ContDiffAt ℝ ω (𝔈c) y := by
  have h := analyticOnNhd_cliffordCoordinatesL2_of_smoothDirac hn isOpen_compl_singleton
    cliffordContDiffOn_cauchyKernel eqOn_smoothDirac_cauchyKernel
  have hy' : y ∈ euclideanSpaceEquiv n ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) := by simpa using hy
  exact (h y hy').contDiffAt

/-- **The iterated derivatives of the Cauchy kernel are symmetric**, `n ≥ 2`, off the origin. -/
theorem iteratedFDeriv_cauchyKernel_comp_perm (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ)
    (w : Fin k → 𝔼) (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k (𝔈c) y (w ∘ σ) = iteratedFDeriv ℝ k (𝔈c) y w :=
  (contDiffAt_omega_cauchyKernel hn hy).iteratedFDeriv_comp_perm w σ

/-- `qₖ(u, y) = D^k E(y)(−u, …, −u)/k!`. -/
theorem laurentKernel_eq_iteratedFDeriv (k : ℕ) (u y : 𝔼) :
    laurentKernel n k u y = ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k (𝔈c) y (fun _ => -u) := by
  rw [laurentKernel, cliffordCoordinatesL2_cliffordTaylorTerm]

/-- **The derivative of `qₖ₊₁` in `u`**: `D_u qₖ₊₁(u, y) v = −D^{k+1} E(y)(v, −u, …, −u)/k!`. -/
theorem hasFDerivAt_laurentKernel_left (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    HasFDerivAt (fun u => laurentKernel n (k + 1) u y)
      (-((k.factorial : ℝ))⁻¹ • ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => 𝔼) _
        (fun _ => -u)).comp (iteratedFDeriv ℝ (k + 1) (𝔈c) y).curryLeft)) u := by
  set M := iteratedFDeriv ℝ (k + 1) (𝔈c) y
  have hd := hasFDerivAt_multilinear_diag M (iteratedFDeriv_cauchyKernel_comp_perm hn hy (k + 1))
    (-u)
  have hneg : HasFDerivAt (fun u : 𝔼 => -u) (-ContinuousLinearMap.id ℝ 𝔼) u :=
    (hasFDerivAt_id u).neg
  have h := (hd.comp u hneg).const_smul (((k + 1).factorial : ℝ))⁻¹
  have hfun : (fun u => laurentKernel n (k + 1) u y) =
      fun u => (((k + 1).factorial : ℝ))⁻¹ • M (fun _ => -u) := by
    funext u; rw [laurentKernel_eq_iteratedFDeriv]
  rw [hfun]
  convert h using 1
  · funext w; rfl
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_neg, neg_smul, smul_smul]
    congr 2
    rw [Nat.factorial_succ, Nat.cast_mul]
    push_cast
    field_simp

/-- **The derivative of `qₖ` in `y`**: `D_y qₖ(u, y) v = D^{k+1} E(y)(v, −u, …, −u)/k!`, `y ≠ 0`. -/
theorem hasFDerivAt_laurentKernel_right (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    HasFDerivAt (fun y => laurentKernel n k u y)
      (((k.factorial : ℝ))⁻¹ • ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => 𝔼) _
        (fun _ => -u)).comp (iteratedFDeriv ℝ (k + 1) (𝔈c) y).curryLeft)) y := by
  have hc : ContDiffAt ℝ ∞ (𝔈c) y :=
    (contDiffAt_omega_cauchyKernel hn hy).of_le le_top
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ k (𝔈c)) y :=
    (hc.iteratedFDeriv_right (i := k) (m := 1) (by exact_mod_cast le_top)).differentiableAt
      (by simp)
  have h := ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => 𝔼) _
    (fun _ => -u)).hasFDerivAt.comp
    y hd.hasFDerivAt).const_smul ((k.factorial : ℝ))⁻¹
  have hfun : (fun y => laurentKernel n k u y) =
      fun y => ((k.factorial : ℝ))⁻¹ • iteratedFDeriv ℝ k (𝔈c) y (fun _ => -u) := by
    funext y; rw [laurentKernel_eq_iteratedFDeriv]
  rw [hfun]
  convert h using 1
  · funext w; rfl
  · ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
      ContinuousMultilinearMap.curryLeft_apply, iteratedFDeriv_succ_apply_left, Fin.cons_zero,
      Fin.tail_cons]

/-- **The equations (15.5) term by term**: `D_u qₖ₊₁(u, y) = −D_y qₖ(u, y)`, `y ≠ 0`. -/
theorem fderiv_laurentKernel_left_eq_neg (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    fderiv ℝ (fun u => laurentKernel n (k + 1) u y) u =
      -fderiv ℝ (fun y => laurentKernel n k u y) y := by
  rw [(hasFDerivAt_laurentKernel_left hn hy k u).fderiv,
    (hasFDerivAt_laurentKernel_right hn hy k u).fderiv, neg_smul]

/-- `q₀(u, y) = E(y)` does not depend on `u`. -/
theorem fderiv_laurentKernel_zero_left (y u : 𝔼) :
    fderiv ℝ (fun u => laurentKernel n 0 u y) u = 0 := by
  have h : (fun u => laurentKernel n 0 u y) = fun _ => (𝔈c) y := by
    funext u; rw [laurentKernel_eq_iteratedFDeriv]; simp
  rw [h, fderiv_const_apply]

/-! ## Term-by-term differentiation -/

/-- `qₖ(·, y)` is differentiable. -/
theorem differentiableAt_laurentKernel_left (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    DifferentiableAt ℝ (fun u => laurentKernel n k u y) u := by
  rcases k with _ | k
  · have h : (fun u => laurentKernel n 0 u y) = fun _ => (𝔈c) y := by
      funext u; rw [laurentKernel_eq_iteratedFDeriv]; simp
    rw [h]; exact differentiableAt_const _
  · exact (hasFDerivAt_laurentKernel_left hn hy k u).differentiableAt

/-- **The derivatives of the partial sums of `H(·, y)` converge** to that of `H(·, y)`, `n ≥ 2`:
the partial sums are monogenic polynomials converging locally uniformly. -/
theorem tendsto_sum_fderiv_laurentKernel_left (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (u v : 𝔼)
    (s : Finset (Fin n)) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
        ((k.factorial : ℝ))⁻¹ * fderiv ℝ (fun u => laurentKernel n k u y) u v s) atTop
      (𝓝 (fderiv ℝ (fun u => laurentExpKernel n u y s) u v)) := by
  set e := euclideanSpaceEquiv n
  set c : ℕ → ℝ := fun k => ((k.factorial : ℝ))⁻¹
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set R := (‖u‖ + 1) / ‖y‖
  set Ω : Set (EuclideanPoint n) := e.symm ⁻¹' Metric.ball 0 (R * ‖y‖)
  have hΩ : IsOpen Ω := isOpen_ball.preimage e.symm.continuous
  have hΩe : e ⁻¹' Ω = Metric.ball 0 (R * ‖y‖) := by ext u; simp [Ω]
  have huΩ : u ∈ e ⁻¹' Ω := by
    rw [hΩe, mem_ball_zero_iff, div_mul_cancel₀ _ hy0.ne']; linarith
  choose Q hQ hQu using exists_laurentKernel_eq_realize hn hy
  set F : ℕ → EuclideanPoint n → EuclideanCliffordAlgebra n := fun N =>
    cliffordPolynomialRealize n (∑ k ∈ Finset.range N, c k • Q k)
  have hFc : ∀ N u, cliffordCoordinatesL2 (F N) u =
      ∑ k ∈ Finset.range N, c k • laurentKernel n k u y := fun N u => by
    simp only [F, hQu, cliffordCoordinatesL2, cliffordCoordinates, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply]
  have hFm : ∀ N, CliffordContDiffOn 2 (F N) Ω ∧ Set.EqOn (smoothDirac (F N)) 0 Ω := fun N => by
    have hP : PolynomialMonogenic (∑ k ∈ Finset.range N, c k • Q k) := by
      unfold PolynomialMonogenic
      rw [← polynomialDiracLinearMap_apply, map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [LinearMap.map_smul_of_tower, polynomialDiracLinearMap_apply,
        ((mem_homogeneousMonogenicSubmodule _).1 (hQ k)).2, smul_zero]
    obtain ⟨hs, hd⟩ := polynomialMonogenic_realize_smoothMonogenic hP
    exact ⟨(hs.cliffordContDiff 2).contDiffOn, fun x _ => by
      change smoothDirac (F N) x = 0
      rw [show F N = _ from rfl, hd]; rfl⟩
  have hc : ∀ r, 0 ≤ r → r < R → Summable fun k => |c k| * r ^ k := fun r _ _ => by
    simpa [c, abs_inv, div_eq_inv_mul] using Real.summable_pow_div_factorial r
  have hlim : TendstoLocallyUniformlyOn (fun N => cliffordCoordinatesL2 (F N))
      (cliffordCoordinatesL2 (laurentSeries n c y)) atTop (e ⁻¹' Ω) := by
    rw [hΩe, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
    intro K hKB hK
    obtain ⟨r', hr'1, hKr'⟩ := exists_lt_subset_ball hK.isClosed hKB
    rcases K.eq_empty_or_nonempty with hKe | ⟨u₀, hu₀⟩
    · rw [hKe]; exact tendstoUniformlyOn_empty
    have hr'0 : 0 ≤ r' := (norm_nonneg u₀).trans (mem_ball_zero_iff.1 (hKr' hu₀)).le
    have hR : 0 < R := by positivity
    obtain ⟨ρ, hρ1, hρ2⟩ := exists_between (show r' / R < ‖y‖ by rwa [div_lt_iff₀ hR, mul_comm])
    have hρ0 : 0 < ρ := (div_nonneg hr'0 hR.le).trans_lt hρ1
    obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hy hρ0 hρ2
    have hM0 : 0 ≤ M := (norm_nonneg _).trans ((hM 0 0).trans (by simp))
    have hr : r' / ρ < R := by rwa [div_lt_iff₀ hρ0, mul_comm, ← div_lt_iff₀ hR]
    have hU := tendstoUniformlyOn_tsum_nat ((hc _ (by positivity) hr).mul_left M)
      (s := closedBall (0 : 𝔼) r') (f := fun k u => c k • laurentKernel n k u y) fun k u hu => by
        rw [norm_smul, Real.norm_eq_abs]
        have hu' : ‖u‖ ≤ r' := by simpa using hu
        calc |c k| * ‖laurentKernel n k u y‖ ≤ |c k| * (M * (‖u‖ / ρ) ^ k) :=
              mul_le_mul_of_nonneg_left (hM k u) (abs_nonneg _)
          _ ≤ |c k| * (M * (r' / ρ) ^ k) := by gcongr
          _ = M * (|c k| * (r' / ρ) ^ k) := by ring
    refine (hU.mono (hKr'.trans ball_subset_closedBall)).congr ?_ |>.congr_right ?_
    · exact Eventually.of_forall fun N u _ => (hFc N u).symm
    · intro u _
      exact (cliffordCoordinatesL2_laurentSeries c y u).symm
  have hD := (tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac hn hΩ (l := atTop)
    (Eventually.of_forall hFm) hlim s [v]).tendsto_at huΩ
  simp only [iteratedDirDeriv, List.foldr_cons, List.foldr_nil] at hD
  have hH : (fun x => cliffordCoordinatesL2 (laurentSeries n c y) x s) =
      fun x => laurentExpKernel n x y s := by
    funext x; rw [cliffordCoordinatesL2_laurentSeries_inv_factorial]
  rw [hH] at hD
  refine hD.congr fun N => ?_
  have hfun : (fun x => cliffordCoordinatesL2 (F N) x s) =
      fun x => ∑ k ∈ Finset.range N, c k * laurentKernel n k x y s := by
    funext x; rw [hFc]; simp [Finset.sum_apply]
  have hcoord : ∀ k, HasFDerivAt (fun x => laurentKernel n k x y s)
      ((ContinuousLinearMap.proj s).comp (fderiv ℝ (fun u => laurentKernel n k u y) u)) u :=
    fun k => (hasFDerivAt_pi'.1 (differentiableAt_laurentKernel_left hn hy k u).hasFDerivAt) s
  have hsum := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ => (hcoord k).const_mul (c k)
  rw [hfun, hsum.fderiv]
  simp [c]

/-- **`G(u, y) = ∑ₖ qₖ(u, y)/(k + 1)!`** [BDS82, 15.8.4–15.8.5, pp. 134–135], in coordinates, the
function `(1/|u|) ∫₀^{|u|} H(r u/|u|, y) dr` of the equations (15.5). -/
def laurentIntKernel (n : ℕ) (u y : EuclideanSpace ℝ (Fin n)) : EuclideanCliffordCoordinates n :=
  ∑' k, (((k + 1).factorial : ℝ))⁻¹ • laurentKernel n k u y

/-- `qₖ(u, ·)` is differentiable off the origin. -/
theorem differentiableAt_laurentKernel_right (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (k : ℕ) (u : 𝔼) :
    DifferentiableAt ℝ (fun y => laurentKernel n k u y) y :=
  (hasFDerivAt_laurentKernel_right hn hy k u).differentiableAt

/-- The partial sums `∑_{k<N} qₖ(u, ·)/(k + 1)!` as Clifford-valued functions, `0` at the origin. -/
def laurentIntPartialFun (n N : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ∑ k ∈ Finset.range N, (((k + 1).factorial : ℝ))⁻¹ • laurentKernelFun n k u x

open Classical in
/-- `y ↦ G(u, y)` as a Clifford-valued function on `ℝⁿ ∖ {0}`, put `0` at the origin. -/
def laurentIntKernelFun (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => if x = 0 then 0 else
    (euclideanCliffordCoordinateEquiv n).symm
      (laurentIntKernel n u ((euclideanSpaceEquiv n).symm x))

/-- The partial sums are monogenic off the origin. -/
theorem laurentIntPartialFun_monogenic (hn : 2 ≤ n) (N : ℕ) (u : 𝔼) :
    CliffordContDiffOn 2 (laurentIntPartialFun n N u) {0}ᶜ ∧
      Set.EqOn (smoothDirac (laurentIntPartialFun n N u)) 0 {0}ᶜ := by
  set d : ℕ → ℝ := fun k => (((k + 1).factorial : ℝ))⁻¹
  have hΩ : IsOpen ({0}ᶜ : Set (EuclideanPoint n)) := isOpen_compl_singleton
  have hterm : ∀ k, CliffordContDiffOn 2 (fun x => d k • laurentKernelFun n k u x) {0}ᶜ ∧
      Set.EqOn (smoothDirac fun x => d k • laurentKernelFun n k u x) 0 {0}ᶜ := fun k => by
    obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1
      (isOuterSphericalMonogenic_laurentKernelFun hn k u).1
    have h2 := hs.cliffordContDiffOn 2
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : cliffordCoordinates (fun x => d k • laurentKernelFun n k u x) =
          d k • cliffordCoordinates (laurentKernelFun n k u) := by
        funext x; simp [cliffordCoordinates]
      unfold CliffordContDiffOn; rw [hc]; exact h2.const_smul (d k)
    · have hd : DifferentiableAt ℝ (cliffordCoordinates (laurentKernelFun n k u)) x :=
        ((h2.differentiableOn (by norm_num)) x hx).differentiableAt (hΩ.mem_nhds hx)
      rw [smoothDirac_const_smul_apply hd, hD hx]
      simp
  refine ⟨?_, fun x hx => ?_⟩
  · have hc : cliffordCoordinates (laurentIntPartialFun n N u) = fun x => ∑ k ∈ Finset.range N,
        cliffordCoordinates (fun x => d k • laurentKernelFun n k u x) x := by
      funext x; simp [laurentIntPartialFun, d, cliffordCoordinates, map_sum]
    unfold CliffordContDiffOn; rw [hc]
    exact ContDiffOn.sum fun k _ => (hterm k).1
  · rw [show laurentIntPartialFun n N u = fun x => ∑ k ∈ Finset.range N,
        d k • laurentKernelFun n k u x from rfl,
      smoothDirac_finset_sum_apply _ hΩ (fun k _ => ((hterm k).1).of_le (by norm_num)) hx]
    exact Finset.sum_eq_zero fun k _ => (hterm k).2 hx

/-- The partial sums converge locally uniformly off the origin, `n ≥ 3`. -/
theorem tendstoLocallyUniformlyOn_laurentIntPartialFun (hn : 3 ≤ n) (u : 𝔼) :
    TendstoLocallyUniformlyOn (fun N => cliffordCoordinatesL2 (laurentIntPartialFun n N u))
      (cliffordCoordinatesL2 (laurentIntKernelFun n u)) atTop
      (euclideanSpaceEquiv n ⁻¹' ({0}ᶜ : Set (EuclideanPoint n))) := by
  set e := euclideanSpaceEquiv n
  set d : ℕ → ℝ := fun k => (((k + 1).factorial : ℝ))⁻¹
  have hpre : e ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) = {y : 𝔼 | y ≠ 0} := by ext y; simp [e]
  rw [hpre, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ne]
  intro K hK0 hK
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · rw [hKe]; exact tendstoUniformlyOn_empty
  obtain ⟨y₀, hy₀K, hy₀⟩ := hK.exists_isMinOn hKne continuous_norm.continuousOn
  have hδ : 0 < ‖y₀‖ := norm_pos_iff.2 (hK0 hy₀K)
  obtain ⟨C, hC, hbound⟩ := exists_norm_laurentKernel_le_of_le_norm hn
  have hsum : Summable fun k : ℕ =>
      C * ‖y₀‖ ^ (1 - (n : ℝ)) * ((2 * ‖u‖ / ‖y₀‖) ^ k / k.factorial) :=
    (Real.summable_pow_div_factorial _).mul_left _
  have hU := tendstoUniformlyOn_tsum_nat hsum (s := K)
    (f := fun k y => d k • laurentKernel n k u y) fun k y hy => by
      refine le_trans ?_ (hbound k u y hδ (hy₀ hy))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k))
  refine hU.congr ?_ |>.congr_right ?_
  · refine Eventually.of_forall fun N y hy => ?_
    have hy' : e y ≠ 0 := by simpa [e] using hK0 hy
    simp [laurentIntPartialFun, cliffordCoordinatesL2, cliffordCoordinates, laurentKernelFun, hy',
      map_sum, e, d]
  · intro y hy
    have hy' : e y ≠ 0 := by simpa [e] using hK0 hy
    simp [cliffordCoordinatesL2, cliffordCoordinates, laurentIntKernelFun, hy', laurentIntKernel,
      e, d]

/-- **`G(u, ·)` is monogenic on `ℝⁿ ∖ {0}`** [BDS82, 15.8.5, p. 135], `n ≥ 3`: Weierstrass. -/
theorem laurentIntKernelFun_monogenic (hn : 3 ≤ n) (u : 𝔼) :
    CliffordContDiffOn 2 (laurentIntKernelFun n u) {0}ᶜ ∧
      Set.EqOn (smoothDirac (laurentIntKernelFun n u)) 0 {0}ᶜ :=
  smoothDirac_eqOn_zero_of_tendstoLocallyUniformlyOn (by omega) isOpen_compl_singleton
    (l := atTop) (Eventually.of_forall fun N => laurentIntPartialFun_monogenic (by omega) N u)
    (tendstoLocallyUniformlyOn_laurentIntPartialFun hn u)

/-- `cliffordCoordinatesL2 (laurentIntKernelFun n u) = G(u, ·)` off the origin. -/
theorem cliffordCoordinatesL2_laurentIntKernelFun_eventuallyEq (u : 𝔼) {y : 𝔼} (hy : y ≠ 0) :
    cliffordCoordinatesL2 (laurentIntKernelFun n u) =ᶠ[𝓝 y] fun x => laurentIntKernel n u x := by
  filter_upwards [isOpen_ne.mem_nhds hy] with x hx
  have hx' : euclideanSpaceEquiv n x ≠ 0 := by simpa using hx
  simp [cliffordCoordinatesL2, cliffordCoordinates, laurentIntKernelFun, hx']

/-- `G(u, ·)` is differentiable off the origin, `n ≥ 3`. -/
theorem differentiableAt_laurentIntKernel_right (hn : 3 ≤ n) (u : 𝔼) {y : 𝔼} (hy : y ≠ 0) :
    DifferentiableAt ℝ (fun y => laurentIntKernel n u y) y := by
  have hy' : euclideanSpaceEquiv n y ∈ ({0}ᶜ : Set (EuclideanPoint n)) := by simpa using hy
  have h := (((laurentIntKernelFun_monogenic hn u).1.differentiableOn (by norm_num))
    _ hy').differentiableAt (isOpen_compl_singleton.mem_nhds hy')
  have h2 : DifferentiableAt ℝ (cliffordCoordinatesL2 (laurentIntKernelFun n u)) y :=
    h.comp y (euclideanSpaceEquiv n).differentiableAt
  exact h2.congr_of_eventuallyEq (cliffordCoordinatesL2_laurentIntKernelFun_eventuallyEq u hy).symm

/-- **The derivatives of the partial sums of `G(u, ·)` converge** to that of `G(u, ·)` off the
origin, `n ≥ 3`. -/
theorem tendsto_sum_fderiv_laurentKernel_right (hn : 3 ≤ n) (u : 𝔼) {y : 𝔼} (hy : y ≠ 0) (v : 𝔼)
    (s : Finset (Fin n)) :
    Tendsto (fun N => ∑ k ∈ Finset.range N,
        (((k + 1).factorial : ℝ))⁻¹ * fderiv ℝ (fun y => laurentKernel n k u y) y v s) atTop
      (𝓝 (fderiv ℝ (fun y => laurentIntKernel n u y s) y v)) := by
  set e := euclideanSpaceEquiv n
  set d : ℕ → ℝ := fun k => (((k + 1).factorial : ℝ))⁻¹
  have hy' : y ∈ e ⁻¹' ({0}ᶜ : Set (EuclideanPoint n)) := by simpa [e] using hy
  have hD := (tendstoLocallyUniformlyOn_iteratedDirDeriv_smoothDirac (by omega)
    isOpen_compl_singleton (l := atTop)
    (Eventually.of_forall fun N => laurentIntPartialFun_monogenic (by omega) N u)
    (tendstoLocallyUniformlyOn_laurentIntPartialFun hn u) s [v]).tendsto_at hy'
  simp only [iteratedDirDeriv, List.foldr_cons, List.foldr_nil] at hD
  have hnear : ∀ᶠ x in 𝓝 y, x ≠ 0 := isOpen_ne.mem_nhds hy
  have hf : (fun x => cliffordCoordinatesL2 (laurentIntKernelFun n u) x s) =ᶠ[𝓝 y]
      fun x => laurentIntKernel n u x s :=
    (cliffordCoordinatesL2_laurentIntKernelFun_eventuallyEq u hy).mono fun x hx => by
      simp only [hx]
  rw [hf.fderiv_eq] at hD
  refine hD.congr fun N => ?_
  have hFN : (fun x => cliffordCoordinatesL2 (laurentIntPartialFun n N u) x s) =ᶠ[𝓝 y]
      fun x => ∑ k ∈ Finset.range N, d k * laurentKernel n k u x s := by
    filter_upwards [hnear] with x hx
    have hx' : e x ≠ 0 := by simpa [e] using hx
    simp [laurentIntPartialFun, cliffordCoordinatesL2, cliffordCoordinates, laurentKernelFun, hx',
      map_sum, e, Finset.sum_apply, d]
  have hcoord : ∀ k, HasFDerivAt (fun x => laurentKernel n k u x s)
      ((ContinuousLinearMap.proj s).comp (fderiv ℝ (fun y => laurentKernel n k u y) y)) y :=
    fun k => (hasFDerivAt_pi'.1
      (differentiableAt_laurentKernel_right (by omega) hy k u).hasFDerivAt) s
  have hsum := HasFDerivAt.fun_sum (u := Finset.range N) fun k _ => (hcoord k).const_mul (d k)
  rw [hFN.fderiv_eq, hsum.fderiv]
  simp [d]

/-! ## The equations (15.5) -/

/-- **The equations (15.5)** [BDS82, 15.8.4, p. 134], coordinatewise. -/
theorem fderiv_laurentExpKernel_add_fderiv_laurentIntKernel_apply (hn : 3 ≤ n) {u y : 𝔼}
    (hy : y ≠ 0) (v : 𝔼) (s : Finset (Fin n)) :
    fderiv ℝ (fun u => laurentExpKernel n u y s) u v +
      fderiv ℝ (fun y => laurentIntKernel n u y s) y v = 0 := by
  have hA := (tendsto_sum_fderiv_laurentKernel_left (by omega) hy u v s).comp
    (tendsto_add_atTop_nat 1)
  have hB := tendsto_sum_fderiv_laurentKernel_right hn u hy v s
  have hAB : (fun N => ∑ k ∈ Finset.range (N + 1),
      ((k.factorial : ℝ))⁻¹ * fderiv ℝ (fun u => laurentKernel n k u y) u v s) =
      fun N => -∑ k ∈ Finset.range N,
        (((k + 1).factorial : ℝ))⁻¹ * fderiv ℝ (fun y => laurentKernel n k u y) y v s := by
    funext N
    rw [Finset.sum_range_succ', fderiv_laurentKernel_zero_left, ← Finset.sum_neg_distrib]
    simp only [zero_apply, Pi.zero_apply, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [fderiv_laurentKernel_left_eq_neg (by omega) hy k u]
    simp
  have hA' : Tendsto (fun N => -∑ k ∈ Finset.range N,
      (((k + 1).factorial : ℝ))⁻¹ * fderiv ℝ (fun y => laurentKernel n k u y) y v s) atTop
      (𝓝 (fderiv ℝ (fun u => laurentExpKernel n u y s) u v)) := by
    rw [← hAB]; exact hA
  have h := tendsto_nhds_unique hA' hB.neg
  rw [h, neg_add_cancel]

/-- **The equations (15.5)** [BDS82, 15.8.4, p. 134], `n ≥ 3`, `y ≠ 0`:
`∂_{uᵢ} H(u, y) + ∂_{yᵢ} G(u, y) = 0`, along every `v`. -/
theorem fderiv_laurentExpKernel_add_fderiv_laurentIntKernel (hn : 3 ≤ n) {u y : 𝔼} (hy : y ≠ 0)
    (v : 𝔼) :
    fderiv ℝ (fun u => laurentExpKernel n u y) u v +
      fderiv ℝ (fun y => laurentIntKernel n u y) y v = 0 := by
  have hHd : DifferentiableAt ℝ (fun u => laurentExpKernel n u y) u := by
    have h := (laurentSeries_inv_factorial_monogenic (by omega) hy).1
    have hc : DifferentiableAt ℝ (cliffordCoordinates
        (laurentSeries n (fun k => ((k.factorial : ℝ))⁻¹) y)) (euclideanSpaceEquiv n u) :=
      ((h.differentiableOn (by norm_num)) _ (mem_univ _)).differentiableAt univ_mem
    have h2 := hc.comp u (euclideanSpaceEquiv n).differentiableAt
    have hfun : (cliffordCoordinates (laurentSeries n (fun k => ((k.factorial : ℝ))⁻¹) y)) ∘
        (euclideanSpaceEquiv n) = fun u => laurentExpKernel n u y := by
      funext u; exact cliffordCoordinatesL2_laurentSeries_inv_factorial y u
    rwa [hfun] at h2
  have hGd := differentiableAt_laurentIntKernel_right hn u hy
  funext s
  have h1 := ((hasFDerivAt_pi'.1 hHd.hasFDerivAt) s).fderiv
  have h2 := ((hasFDerivAt_pi'.1 hGd.hasFDerivAt) s).fderiv
  have h := fderiv_laurentExpKernel_add_fderiv_laurentIntKernel_apply hn (u := u) hy v s
  rw [h1, h2] at h
  simpa using h

/-- **`G(u, y) = ∫₀¹ H(s u, y) ds`** [BDS82, 15.8.4–15.8.5, pp. 134–135], `n ≥ 2`, `y ≠ 0`, the
source's `(1/|u|) ∫₀^{|u|} H(r u/|u|, y) dr`: `qₖ(s u, y) = sᵏ qₖ(u, y)` and
`∫₀¹ sᵏ ds = 1/(k + 1)`, termwise by dominated convergence. -/
theorem laurentIntKernel_eq_integral (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) (u : 𝔼) :
    laurentIntKernel n u y = ∫ s in (0 : ℝ)..1, laurentExpKernel n (s • u) y := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  obtain ⟨M, hM⟩ := exists_norm_laurentKernel_le hn hy (half_pos hy0) (half_lt_self hy0)
  set F : ℕ → ℝ → EuclideanCliffordCoordinates n := fun k s =>
    ((k.factorial : ℝ))⁻¹ • (s ^ k • laurentKernel n k u y)
  have hbs : Summable fun k : ℕ => ((k.factorial : ℝ))⁻¹ * ‖laurentKernel n k u y‖ := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      ((Real.summable_pow_div_factorial (‖u‖ / (‖y‖ / 2))).mul_left M)
    calc ((k.factorial : ℝ))⁻¹ * ‖laurentKernel n k u y‖
        ≤ ((k.factorial : ℝ))⁻¹ * (M * (‖u‖ / (‖y‖ / 2)) ^ k) :=
          mul_le_mul_of_nonneg_left (hM k u) (by positivity)
      _ = M * ((‖u‖ / (‖y‖ / 2)) ^ k / k.factorial) := by ring
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := MeasureTheory.volume)
    (a := 0) (b := 1) (F := F) (f := fun s => laurentExpKernel n (s • u) y)
    (fun k _ => ((k.factorial : ℝ))⁻¹ * ‖laurentKernel n k u y‖)
    (fun k => (show Continuous (F k) by simp only [F]; fun_prop).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun s hs => by
      have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := by simpa using hs
      simp only [F, norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, norm_pow]
      have h1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg s)
        (by rw [abs_of_pos hs'.1]; exact hs'.2)
      calc (k.factorial : ℝ)⁻¹ * (|s| ^ k * ‖laurentKernel n k u y‖)
          ≤ (k.factorial : ℝ)⁻¹ * (1 * ‖laurentKernel n k u y‖) := by gcongr
        _ = _ := by ring)
    (Eventually.of_forall fun _ _ => hbs)
    intervalIntegrable_const
    (Eventually.of_forall fun s _ => by
      have h := (summable_laurentKernel_div_factorial hn hy (s • u)).hasSum
      refine h.congr_fun fun k => ?_
      simp only [F, laurentKernel_smul hn hy])
  have hint : ∀ k, ∫ s in (0 : ℝ)..1, F k s =
      (((k + 1).factorial : ℝ))⁻¹ • laurentKernel n k u y := fun k => by
    have hpow : ∫ s in (0 : ℝ)..1, s ^ k = ((k : ℝ) + 1)⁻¹ := by
      rw [integral_pow]; simp
    simp only [F]
    rw [intervalIntegral.integral_smul, intervalIntegral.integral_smul_const, hpow, smul_smul,
      Nat.factorial_succ, Nat.cast_mul]
    congr 1
    push_cast
    field_simp
  simp only [hint] at h
  exact h.tsum_eq

/-- **`G(·, y)` is monogenic on `ℝⁿ`** [BDS82, 15.8.5, p. 135], `n ≥ 2`, `y ≠ 0`: the series with
`cₖ = 1/(k + 1)!`. -/
theorem laurentSeries_inv_factorial_succ_monogenic (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    CliffordContDiffOn 2 (laurentSeries n (fun k => (((k + 1).factorial : ℝ))⁻¹) y) Set.univ ∧
      Set.EqOn (smoothDirac (laurentSeries n (fun k => (((k + 1).factorial : ℝ))⁻¹) y)) 0
        Set.univ := by
  set e := euclideanSpaceEquiv n
  have hc : ∀ R : ℝ, ∀ r, 0 ≤ r → r < R →
      Summable fun k => |(((k + 1).factorial : ℝ))⁻¹| * r ^ k := fun R r hr _ => by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (Real.summable_pow_div_factorial r)
    rw [abs_inv, Nat.abs_cast, div_eq_inv_mul]
    gcongr
    omega
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hloc : ∀ x : EuclideanPoint n, ∃ R, x ∈ e.symm ⁻¹' Metric.ball 0 (R * ‖y‖) := fun x =>
    ⟨(‖e.symm x‖ + 1) / ‖y‖, by simp [div_mul_cancel₀ _ hy0.ne']⟩
  refine ⟨fun x _ => ?_, fun x _ => ?_⟩
  · obtain ⟨R, hR⟩ := hloc x
    exact ((laurentSeries_monogenic hn (hc R) hy).1.contDiffAt
      ((isOpen_ball.preimage e.symm.continuous).mem_nhds hR)).contDiffWithinAt
  · obtain ⟨R, hR⟩ := hloc x
    exact (laurentSeries_monogenic hn (hc R) hy).2 hR

/-- `G(u, y)` is the series with `cₖ = 1/(k + 1)!`. -/
theorem cliffordCoordinatesL2_laurentSeries_inv_factorial_succ (y u : 𝔼) :
    cliffordCoordinatesL2 (laurentSeries n (fun k => (((k + 1).factorial : ℝ))⁻¹) y) u =
      laurentIntKernel n u y :=
  cliffordCoordinatesL2_laurentSeries _ y u

/-- **`(1 − Γ_u) G = H` term by term** [BDS82, 15.8.5, p. 135]: `Γ_u qₖ = −k qₖ`, so the terms
`(1 + k) qₖ/(k + 1)!` of `(1 − Γ_u) G` are those `qₖ/k!` of `H`. -/
theorem succ_smul_inv_factorial_succ_smul (k : ℕ) (q : EuclideanCliffordCoordinates n) :
    ((k : ℝ) + 1) • ((((k + 1).factorial : ℝ))⁻¹ • q) = ((k.factorial : ℝ))⁻¹ • q := by
  rw [smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  push_cast
  field_simp

/-- **`G(·, y)` is right monogenic on `ℝⁿ`** [BDS82, 15.8.5, p. 135], `n ≥ 2`, `y ≠ 0`. -/
theorem laurentSeries_inv_factorial_succ_smoothRightDirac (hn : 2 ≤ n) {y : 𝔼} (hy : y ≠ 0) :
    Set.EqOn (smoothRightDirac (laurentSeries n (fun k => (((k + 1).factorial : ℝ))⁻¹) y)) 0
      Set.univ := by
  set e := euclideanSpaceEquiv n
  have hc : ∀ R : ℝ, ∀ r, 0 ≤ r → r < R →
      Summable fun k => |(((k + 1).factorial : ℝ))⁻¹| * r ^ k := fun R r hr _ => by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (Real.summable_pow_div_factorial r)
    rw [abs_inv, Nat.abs_cast, div_eq_inv_mul]
    gcongr
    omega
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  intro x _
  have hR : x ∈ e.symm ⁻¹' Metric.ball 0 ((‖e.symm x‖ + 1) / ‖y‖ * ‖y‖) := by
    simp [div_mul_cancel₀ _ hy0.ne']
  exact laurentSeries_smoothRightDirac hn (hc _) hy hR

/-! ## Right monogenicity of `G` in `y` -/

/-- `G(u, ·)` is reversion-invariant. -/
theorem smoothReverse_laurentIntKernelFun (u : 𝔼) :
    smoothReverse (laurentIntKernelFun n u) = laurentIntKernelFun n u := by
  funext x
  by_cases hx : x = 0
  · simp [smoothReverse, laurentIntKernelFun, hx]
  · apply (euclideanCliffordCoordinateEquiv n).injective
    have h := (reverseCoordEquiv n).map_tsum (L := SummationFilter.unconditional ℕ)
      (f := fun k => (((k + 1).factorial : ℝ))⁻¹ •
        laurentKernel n k u ((euclideanSpaceEquiv n).symm x))
    simp only [map_smul, reverseCoordEquiv_laurentKernel] at h
    have e1 : euclideanCliffordCoordinateEquiv n (smoothReverse (laurentIntKernelFun n u) x) =
        reverseCoordEquiv n (laurentIntKernel n u ((euclideanSpaceEquiv n).symm x)) := by
      simp only [smoothReverse, laurentIntKernelFun, hx, ↓reduceIte]; rfl
    rw [e1, laurentIntKernel, h]
    simp [laurentIntKernelFun, hx, laurentIntKernel]

/-- **`G(u, ·)` is left and right monogenic off the origin** [BDS82, 15.8.4, p. 134], `n ≥ 3`,
smooth: the reversion fixes every `qₖ(u, ·)`, so it fixes `G(u, ·)`, and right monogenicity is
left monogenicity of the reversion. -/
theorem laurentIntKernelFun_smoothMonogenic (hn : 3 ≤ n) (u : 𝔼) :
    SmoothMonogenicOnNhd (laurentIntKernelFun n u) {0}ᶜ ∧
      SmoothRightMonogenicOnNhd (laurentIntKernelFun n u) {0}ᶜ := by
  have hL := smoothMonogenicOnNhd_of_cliffordContDiffOn (by omega) isOpen_compl_singleton
    (laurentIntKernelFun_monogenic hn u).1 (laurentIntKernelFun_monogenic hn u).2
  refine ⟨hL, ?_⟩
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse,
    smoothReverse_laurentIntKernelFun]
  exact hL

end CliffordAnalysis
