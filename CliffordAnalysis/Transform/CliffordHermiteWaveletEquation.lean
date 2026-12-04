/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteWaveletProperties
public import CliffordAnalysis.Spherical.CauchyKernelSingularity

/-!
# The wavelet equation of the Clifford–Hermite wavelets

[BS00, §3.2]: the dilated translates `ψ_n^{√(2t), b}(x) = (2t)^{−m/4} ψ_n((x − b)/√(2t))` satisfy the
**wavelet differential equation**

`(∂_t − Δ_b − (m + 2n)/(4t)) ψ_n^{√(2t), b}(x) = 0`,

and, through `∂_b ψ_n^{a,b} = a^{−1} ψ_{n+1}^{a,b}`, its linearization into a first order system.

## The argument

The wavelets satisfy `(Δ + E + m + n) ψ_n = 0`, `E = ∑ xᵢ ∂ᵢ` the Euler operator
(`smoothLaplacian_add_smoothEuler_cliffordHermiteWavelet`): for `n = 0` by `Δ e^{−|x|²/2} =
(|x|² − m) e^{−|x|²/2}` and `E e^{−|x|²/2} = −|x|² e^{−|x|²/2}`, and the operators
`W_c = Δ + E + c` satisfy `∂ W_{c−1} = W_c ∂` on smooth functions, since `[E, ∂] = −∂` and `Δ` commutes
with `∂` (`smoothDirac_waveletOp`).  The `t`-derivative of `(2t)^{−m/4} ψ_n((x − b)/√(2t))` is
`(2t)^{−m/4} (−(m/(4t)) ψ_n − (1/(2t)) E ψ_n)` at `(x − b)/√(2t)` (the derivative along the ray is
the Euler operator), its `b`-Laplacian `(2t)^{−m/4} (1/(2t)) Δ ψ_n` there, and the difference is
`(m + 2n)/(4t)` times the wavelet.  The Laplacian is the library's `smoothLaplacian` and the
`t`-derivative is taken in the coordinates of `ℝ_{0,m}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## `(Δ + E + m + n) ψ_n = 0` -/

/-- `∂` is additive on smooth functions. -/
theorem smoothDirac_add_of_cliffordSmooth {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) (hg : CliffordSmooth g) :
    smoothDirac (fun x => f x + g x) = fun x => smoothDirac f x + smoothDirac g x := by
  funext x
  simp only [smoothDirac, smoothPartial_add _ hf hg, smul_add, Finset.sum_add_distrib]

theorem CliffordSmooth.smoothLaplacian' {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordSmooth f) : CliffordSmooth (smoothLaplacian f) := by
  have h := hf.smoothDirac.smoothDirac
  rw [smoothDirac_sq hf] at h
  have h2 := h.real_smul (-1)
  simp only [Pi.neg_apply, neg_smul, one_smul, neg_neg] at h2
  exact h2

/-- The operator `W_c f = Δ f + E f + c f`. -/
def waveletOp (c : ℝ) (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fun x => smoothLaplacian f x + smoothEuler f x + c • f x

theorem CliffordSmooth.waveletOp {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (c : ℝ) : CliffordSmooth (waveletOp c f) :=
  ((hf.smoothLaplacian').add hf.smoothEuler).add (hf.real_smul c)

/-- **`∂ W_{c−1} = W_c ∂`** on smooth functions. -/
theorem smoothDirac_waveletOp {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (c : ℝ) : smoothDirac (waveletOp (c - 1) f) = waveletOp c (smoothDirac f) := by
  unfold waveletOp
  rw [smoothDirac_add_of_cliffordSmooth ((hf.smoothLaplacian').add hf.smoothEuler) (hf.real_smul _),
    smoothDirac_add_of_cliffordSmooth hf.smoothLaplacian' hf.smoothEuler]
  funext x
  have h1 : smoothDirac (fun x => (c - 1) • f x) = (c - 1) • smoothDirac f := smoothDirac_real_smul (c - 1) f
  have h2 : smoothDirac (smoothLaplacian f) = smoothLaplacian (smoothDirac f) := by
    have e1 : smoothLaplacian f = fun y => -smoothDirac (smoothDirac f) y := by
      rw [smoothDirac_sq hf]; funext y; simp
    funext y
    rw [e1, smoothDirac_neg_apply (hf.smoothDirac.smoothDirac.differentiable_cliffordCoordinates y),
      smoothDirac_sq hf.smoothDirac]
    simp
  have h3 := smoothEuler_smoothDirac hf x
  rw [h1, h2, Pi.smul_apply, h3, sub_smul, one_smul, add_assoc]
  abel

/-- `W_m e^{−|x|²/2} = 0`. -/
theorem waveletOp_gaussian :
    waveletOp (m : ℝ) (fun y : EuclideanPoint m => Real.exp (-euclideanNormSq y / 2) • (1 : EuclideanCliffordAlgebra m)) = 0 := by
  set g : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => Real.exp (-euclideanNormSq y / 2) • 1
  have hg : CliffordSmooth g := cliffordSmooth_gaussian_smul_one_m
  funext x
  have hΔ : smoothLaplacian g x = ((euclideanNormSq x - m) * Real.exp (-euclideanNormSq x / 2)) • 1 := by
    have h := congrFun (smoothDirac_sq hg) x
    have h2 := iterate_smoothDirac_gaussian (m := m) 2 x
    rw [show smoothDirac^[2] g = smoothDirac (smoothDirac g) from rfl, h, (cliffordHermiteRadial_le_four x).2.2.2.1,
      smul_smul] at h2
    have h3 : smoothLaplacian g x = -((-smoothLaplacian g) x) := by simp
    rw [h3, h2, ← neg_smul]
    congr 1
    ring
  have hE : smoothEuler g x = (-(euclideanNormSq x) * Real.exp (-euclideanNormSq x / 2)) • 1 := by
    have hc : DifferentiableAt ℝ (cliffordCoordinates fun _ : EuclideanPoint m => (1 : EuclideanCliffordAlgebra m)) x :=
      differentiableAt_const _
    have hp : ∀ i, smoothPartial i g x = (-(x i) * Real.exp (-euclideanNormSq x / 2)) • 1 := fun i => by
      have h := smoothPartial_gaussian_smul i hc
      rw [smoothPartial_const, smul_zero, add_zero] at h
      exact h
    rw [smoothEuler]
    simp only [hp, smul_smul, ← Finset.sum_smul]
    congr 1
    rw [euclideanNormSq, Finset.sum_congr rfl (fun i _ => show x i * (-x i * Real.exp (-(∑ i, x i ^ 2) / 2)) =
      -(x i ^ 2) * Real.exp (-(∑ i, x i ^ 2) / 2) by ring), ← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [waveletOp, hΔ, hE, Pi.zero_apply, show g x = Real.exp (-euclideanNormSq x / 2) • 1 from rfl, smul_smul,
    ← add_smul, ← add_smul]
  rw [show ((euclideanNormSq x - m) * Real.exp (-euclideanNormSq x / 2) +
      -euclideanNormSq x * Real.exp (-euclideanNormSq x / 2) + m * Real.exp (-euclideanNormSq x / 2)) = 0 by ring,
    zero_smul]

theorem waveletOp_real_smul {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f) (c r : ℝ) :
    waveletOp c (r • f) = r • waveletOp c f := by
  funext x
  have hΔ : smoothLaplacian (r • f) = r • smoothLaplacian f := by
    have h1 := smoothDirac_sq (hf.real_smul r)
    have h2 := smoothDirac_sq hf
    have e : (fun x => r • f x) = r • f := rfl
    rw [e, smoothDirac_real_smul, smoothDirac_real_smul, h2] at h1
    rw [← neg_neg (smoothLaplacian (r • f)), ← h1, smul_neg, neg_neg]
  have hE : smoothEuler (r • f) x = r • smoothEuler f x := by
    simp only [smoothEuler, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smoothPartial_real_smul, smul_comm]
    rfl
  simp only [waveletOp, hΔ, hE, Pi.smul_apply, smul_add, smul_comm r c]

/-- **`(Δ + E + m + n) ψ_n = 0`**: `Δψ_n + Eψ_n = −(m + n) ψ_n`. -/
theorem smoothLaplacian_add_smoothEuler_cliffordHermiteWavelet (n : ℕ) (x : EuclideanPoint m) :
    smoothLaplacian (cliffordHermiteWavelet m n) x + smoothEuler (cliffordHermiteWavelet m n) x =
      (-((m : ℝ) + n)) • cliffordHermiteWavelet m n x := by
  set g : EuclideanPoint m → EuclideanCliffordAlgebra m := fun y => Real.exp (-euclideanNormSq y / 2) • 1
  have hg : CliffordSmooth g := cliffordSmooth_gaussian_smul_one_m
  have hind : ∀ k : ℕ, waveletOp ((m : ℝ) + k) (smoothDirac^[k] g) = 0 := by
    intro k
    induction k with
    | zero => simpa using waveletOp_gaussian
    | succ k ih =>
      rw [Function.iterate_succ_apply', ← smoothDirac_waveletOp (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate hg k)]
      push_cast
      rw [show (m : ℝ) + (k + 1) - 1 = m + k by ring, ih]
      funext y
      rw [show (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) = fun _ => 0 from rfl]
      simp [smoothDirac, smoothPartial_const]
  have h := congrFun (waveletOp_real_smul (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate hg n) ((m : ℝ) + n) ((-1) ^ n)) x
  rw [hind n, smul_zero, ← cliffordHermiteWavelet_eq_fun] at h
  rw [waveletOp] at h
  rw [neg_smul, ← sub_eq_zero, sub_neg_eq_add]
  exact h

/-! ## Chain rules in the translation and the dilation -/

theorem CliffordSmooth.comp_smul_sub {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : CliffordSmooth G)
    (c : ℝ) (x : EuclideanPoint m) : CliffordSmooth fun b => G (c • (x - b)) := by
  unfold CliffordSmooth at *
  exact hG.comp (by fun_prop)

theorem CliffordSmooth.comp_smul_sub' {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : CliffordSmooth G)
    (c : ℝ) (b : EuclideanPoint m) : CliffordSmooth fun x => G (c • (x - b)) := by
  unfold CliffordSmooth at *
  exact hG.comp (by fun_prop)

/-- `∂_b [G(c(x − b))] = −c (∂G)(c(x − b))`. -/
theorem smoothDirac_comp_smul_sub_right (G : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : ℝ)
    (x b : EuclideanPoint m) :
    smoothDirac (fun b' => G (c • (x - b'))) b = (-c) • smoothDirac G (c • (x - b)) := by
  have he : (fun b' => G (c • (x - b'))) = fun b' => (fun y => G (y + c • x)) ((-c) • b') := by
    funext b'; congr 1; rw [smul_sub, neg_smul]; abel
  rw [he, smoothDirac_comp_smul (fun y => G (y + c • x)) (-c) b, smoothDirac_comp_add,
    show (-c) • b + c • x = c • (x - b) by rw [smul_sub, neg_smul]; abel]

/-- `∂_x [G(c(x − b))] = c (∂G)(c(x − b))`. -/
theorem smoothDirac_comp_smul_sub_left (G : EuclideanPoint m → EuclideanCliffordAlgebra m) (c : ℝ)
    (x b : EuclideanPoint m) :
    smoothDirac (fun x' => G (c • (x' - b))) x = c • smoothDirac G (c • (x - b)) := by
  have he : (fun x' => G (c • (x' - b))) = fun x' => (fun y => G (y + -(c • b))) (c • x') := by
    funext x'; congr 1; rw [smul_sub, sub_eq_add_neg]
  rw [he, smoothDirac_comp_smul (fun y => G (y + -(c • b))) c x, smoothDirac_comp_add, smul_sub, sub_eq_add_neg]

/-- `Δ_b [G(c(x − b))] = c² (ΔG)(c(x − b))`. -/
theorem smoothLaplacian_comp_smul_sub_right {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) (c : ℝ) (x b : EuclideanPoint m) :
    smoothLaplacian (fun b' => G (c • (x - b'))) b = (c ^ 2) • smoothLaplacian G (c • (x - b)) := by
  have h1 := congrFun (smoothDirac_sq (hG.comp_smul_sub c x)) b
  have h2 : smoothDirac (fun b' => G (c • (x - b'))) = (-c) • fun b' => smoothDirac G (c • (x - b')) :=
    funext fun b' => smoothDirac_comp_smul_sub_right G c x b'
  rw [h2, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_comp_smul_sub_right, smul_smul,
    congrFun (smoothDirac_sq hG)] at h1
  have h3 : smoothLaplacian (fun b' => G (c • (x - b'))) b =
      -((-smoothLaplacian fun b' => G (c • (x - b'))) b) := by simp
  rw [h3, ← h1, Pi.neg_apply, smul_neg, neg_neg]
  congr 1
  ring

/-- `Δ_x [G(c(x − b))] = c² (ΔG)(c(x − b))`. -/
theorem smoothLaplacian_comp_smul_sub_left {G : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : CliffordSmooth G) (c : ℝ) (x b : EuclideanPoint m) :
    smoothLaplacian (fun x' => G (c • (x' - b))) x = (c ^ 2) • smoothLaplacian G (c • (x - b)) := by
  have h1 := congrFun (smoothDirac_sq (hG.comp_smul_sub' c b)) x
  have h2 : smoothDirac (fun x' => G (c • (x' - b))) = c • fun x' => smoothDirac G (c • (x' - b)) :=
    funext fun x' => smoothDirac_comp_smul_sub_left G c x' b
  rw [h2, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_comp_smul_sub_left, smul_smul,
    congrFun (smoothDirac_sq hG)] at h1
  have h3 : smoothLaplacian (fun x' => G (c • (x' - b))) x =
      -((-smoothLaplacian fun x' => G (c • (x' - b))) x) := by simp
  rw [h3, ← h1, Pi.neg_apply, smul_neg, neg_neg]
  congr 1
  ring

theorem smoothLaplacian_real_smul {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordSmooth f)
    (r : ℝ) : smoothLaplacian (r • f) = r • smoothLaplacian f := by
  have h1 := smoothDirac_sq (hf.real_smul r)
  have h2 := smoothDirac_sq hf
  have e : (fun x => r • f x) = r • f := rfl
  rw [e, smoothDirac_real_smul, smoothDirac_real_smul, h2] at h1
  rw [← neg_neg (smoothLaplacian (r • f)), ← h1, smul_neg, neg_neg]

/-! ## The `t`-derivative -/

/-- **The `t`-derivative of `(2t)^{−m/4} G((x − b)/√(2t))`**:
`(2t)^{−m/4} (−(m/(4t)) G − (1/(2t)) E G)` at `(x − b)/√(2t)`, in coordinates. -/
theorem hasDerivAt_dilate_sqrt {G : EuclideanPoint m → EuclideanCliffordAlgebra m} (hG : CliffordSmooth G)
    {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s : ℝ => 𝔈 (((2 * s) ^ (-(m : ℝ) / 4)) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b))))
      (𝔈 (((2 * t) ^ (-(m : ℝ) / 4)) • ((-((m : ℝ) / (4 * t))) • G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) +
        (-(1 / (2 * t))) • smoothEuler G (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b))))) t := by
  set y := x - b
  set F := cliffordCoordinates G
  have hF : Differentiable ℝ F := hG.differentiable_cliffordCoordinates
  have h2t : 0 < 2 * t := by positivity
  have hc : HasDerivAt (fun s : ℝ => (2 * s) ^ (-(m : ℝ) / 4))
      (2 * (-(m : ℝ) / 4) * (2 * t) ^ (-(m : ℝ) / 4 - 1)) t := by
    have := ((hasDerivAt_id t).const_mul 2).rpow_const (p := -(m : ℝ) / 4) (Or.inl h2t.ne')
    simpa using this
  have hs : HasDerivAt (fun s : ℝ => (2 * s) ^ (-(1 : ℝ) / 2))
      (2 * (-(1 : ℝ) / 2) * (2 * t) ^ (-(1 : ℝ) / 2 - 1)) t := by
    have := ((hasDerivAt_id t).const_mul 2).rpow_const (p := -(1 : ℝ) / 2) (Or.inl h2t.ne')
    simpa using this
  have hsy := hs.smul_const y
  have hFz := (hF (((2 * t) ^ (-(1 : ℝ) / 2)) • y)).hasFDerivAt.comp_hasDerivAt t hsy
  have hprod := hc.smul hFz
  have hpt : (fun s : ℝ => 𝔈 (((2 * s) ^ (-(m : ℝ) / 4)) • G (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b)))) =
      fun s => ((2 * s) ^ (-(m : ℝ) / 4)) • (F ∘ fun s => ((2 * s) ^ (-(1 : ℝ) / 2)) • y) s := by
    funext s; rw [map_smul]; rfl
  rw [hpt]
  convert hprod using 1
  set z := ((2 * t) ^ (-(1 : ℝ) / 2)) • y
  have hE : 𝔈 (smoothEuler G z) = fderiv ℝ F z z := cliffordCoordinates_smoothEuler_apply (hF z)
  have hy : y = ((2 * t) ^ ((1 : ℝ) / 2)) • z := by
    rw [smul_smul, ← Real.rpow_add h2t]; norm_num
  have hlin : fderiv ℝ F z ((2 * (-(1 : ℝ) / 2) * (2 * t) ^ (-(1 : ℝ) / 2 - 1)) • y) =
      (-(1 / (2 * t))) • fderiv ℝ F z z := by
    rw [hy, smul_smul, map_smul]
    congr 1
    rw [show (-(1 : ℝ) / 2 - 1) = -(1 : ℝ) - (1 : ℝ) / 2 by ring, Real.rpow_sub h2t, Real.rpow_neg_one]
    field_simp
  rw [hlin, ← hE, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul, add_comm]
  congr 1
  rw [Function.comp_apply]
  change _ = _ • 𝔈 (G z)
  congr 1
  rw [Real.rpow_sub h2t, Real.rpow_one]
  field_simp

/-- `ψ_n^{√(2t), b}(x) = (2t)^{−m/4} ψ_n((2t)^{−1/2}(x − b))`, `t > 0`. -/
theorem cliffordHermiteWaveletFamily_sqrt_eq (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    cliffordHermiteWaveletFamily n √(2 * t) b x =
      ((2 * t) ^ (-(m : ℝ) / 4)) • cliffordHermiteWavelet m n (((2 * t) ^ (-(1 : ℝ) / 2)) • (x - b)) := by
  have h2t : 0 ≤ 2 * t := by positivity
  rw [cliffordHermiteWaveletFamily, Real.sqrt_eq_rpow, ← Real.rpow_mul h2t, ← Real.rpow_neg_one,
    ← Real.rpow_mul h2t]
  congr 2 <;> ring_nf

/-- **The wavelet differential equation** [BS00, §3.2]:
`∂_t ψ_n^{√(2t), b}(x) = Δ_b ψ_n^{√(2t), b}(x) + (m + 2n)/(4t) ψ_n^{√(2t), b}(x)`, `t > 0`, the
`t`-derivative in the coordinates of `ℝ_{0,m}`. -/
theorem hasDerivAt_cliffordHermiteWaveletFamily_sqrt (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (𝔈 (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b +
        (((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteWaveletFamily n √(2 * t) b x)) t := by
  have hψ : CliffordSmooth (cliffordHermiteWavelet m n) := by
    rw [cliffordHermiteWavelet_eq_fun]
    exact (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate cliffordSmooth_gaussian_smul_one_m n).real_smul _
  have h := hasDerivAt_dilate_sqrt hψ ht b x
  have hev : (fun s => 𝔈 (cliffordHermiteWaveletFamily n √(2 * s) b x)) =ᶠ[nhds t]
      fun s => 𝔈 (((2 * s) ^ (-(m : ℝ) / 4)) • cliffordHermiteWavelet m n (((2 * s) ^ (-(1 : ℝ) / 2)) • (x - b))) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [cliffordHermiteWaveletFamily_sqrt_eq n hs]
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  set c := (2 * t) ^ (-(m : ℝ) / 4)
  set s0 := (2 * t) ^ (-(1 : ℝ) / 2)
  set z := s0 • (x - b)
  have hfam : (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) =
      c • fun b' => cliffordHermiteWavelet m n (s0 • (x - b')) :=
    funext fun b' => cliffordHermiteWaveletFamily_sqrt_eq n ht b' x
  have hΔ : smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b =
      c • ((s0 ^ 2) • smoothLaplacian (cliffordHermiteWavelet m n) z) := by
    rw [hfam, smoothLaplacian_real_smul (hψ.comp_smul_sub s0 x), Pi.smul_apply,
      smoothLaplacian_comp_smul_sub_right hψ]
  have hs0 : s0 ^ 2 = (2 * t)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_neg_one]
    norm_num
  have hid := smoothLaplacian_add_smoothEuler_cliffordHermiteWavelet (m := m) n z
  have hL : smoothLaplacian (cliffordHermiteWavelet m n) z =
      (-((m : ℝ) + n)) • cliffordHermiteWavelet m n z - smoothEuler (cliffordHermiteWavelet m n) z := by
    rw [← hid]; abel
  rw [hΔ, hs0, hL, cliffordHermiteWaveletFamily_sqrt_eq n ht]
  congr 1
  module

theorem cliffordSmooth_cliffordHermiteWavelet (n : ℕ) : CliffordSmooth (cliffordHermiteWavelet m n) := by
  rw [cliffordHermiteWavelet_eq_fun]
  exact (CliffordAnalysis.cliffordSmooth_smoothDirac_iterate cliffordSmooth_gaussian_smul_one_m n).real_smul _

/-- `∂ ψ_n = −ψ_{n+1}`. -/
theorem smoothDirac_cliffordHermiteWavelet (n : ℕ) :
    smoothDirac (cliffordHermiteWavelet m n) = -cliffordHermiteWavelet m (n + 1) := by
  rw [cliffordHermiteWavelet_eq_fun, cliffordHermiteWavelet_eq_fun, smoothDirac_real_smul,
    Function.iterate_succ_apply', pow_succ, mul_neg_one, neg_smul, neg_neg]

/-- **`Δ_x ψ_n^{a,b}(x) = Δ_b ψ_n^{a,b}(x)`**: both are `a^{−m/2} a^{−2} (Δψ_n)((x − b)/a)`. -/
theorem smoothLaplacian_cliffordHermiteWaveletFamily_left_eq_right (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    smoothLaplacian (fun x' => cliffordHermiteWaveletFamily n a b x') x =
      smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n a b' x) b := by
  have hψ := cliffordSmooth_cliffordHermiteWavelet (m := m) n
  have h1 : (fun x' => cliffordHermiteWaveletFamily n a b x') =
      (a ^ (-(m : ℝ) / 2)) • fun x' => cliffordHermiteWavelet m n (a⁻¹ • (x' - b)) := rfl
  have h2 : (fun b' => cliffordHermiteWaveletFamily n a b' x) =
      (a ^ (-(m : ℝ) / 2)) • fun b' => cliffordHermiteWavelet m n (a⁻¹ • (x - b')) := rfl
  rw [h1, h2, smoothLaplacian_real_smul (hψ.comp_smul_sub' _ b), smoothLaplacian_real_smul (hψ.comp_smul_sub _ x),
    Pi.smul_apply, Pi.smul_apply, smoothLaplacian_comp_smul_sub_left hψ, smoothLaplacian_comp_smul_sub_right hψ]

/-- **The first equation of the first order system** [BS00, §3.2]:
`∂_b ψ_n^{a,b}(x) = a^{−1} ψ_{n+1}^{a,b}(x)`, at `a = √(2t)` the source's
`∂_b ψ_n^{√(2t),b} − (2t)^{−1/2} ψ_{n+1}^{√(2t),b} = 0`. -/
theorem smoothDirac_cliffordHermiteWaveletFamily_right (n : ℕ) (a : ℝ) (b x : EuclideanPoint m) :
    smoothDirac (fun b' => cliffordHermiteWaveletFamily n a b' x) b = a⁻¹ • cliffordHermiteWaveletFamily (n + 1) a b x := by
  have h2 : (fun b' => cliffordHermiteWaveletFamily n a b' x) =
      (a ^ (-(m : ℝ) / 2)) • fun b' => cliffordHermiteWavelet m n (a⁻¹ • (x - b')) := rfl
  rw [h2, smoothDirac_real_smul, Pi.smul_apply, smoothDirac_comp_smul_sub_right, smoothDirac_cliffordHermiteWavelet,
    cliffordHermiteWaveletFamily, Pi.neg_apply, smul_neg, neg_smul, neg_neg, smul_comm]

/-- **The second equation of the first order system** [BS00, §3.2]:
`(∂_t − (m + 2n)/(4t)) ψ_n^{√(2t),b} + (2t)^{−1/2} ∂_b ψ_{n+1}^{√(2t),b} = 0`, `t > 0`. -/
theorem hasDerivAt_cliffordHermiteWaveletFamily_sqrt_system (n : ℕ) {t : ℝ} (ht : 0 < t) (b x : EuclideanPoint m) :
    HasDerivAt (fun s => 𝔈 (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (𝔈 ((((m : ℝ) + 2 * n) / (4 * t)) • cliffordHermiteWaveletFamily n √(2 * t) b x -
        (√(2 * t))⁻¹ • smoothDirac (fun b' => cliffordHermiteWaveletFamily (n + 1) √(2 * t) b' x) b)) t := by
  refine (hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x).congr_deriv ?_
  congr 1
  have hψ := cliffordSmooth_cliffordHermiteWavelet (m := m) n
  have hs : CliffordSmooth fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x :=
    (hψ.comp_smul_sub _ x).real_smul _
  have hD : smoothDirac (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) =
      (√(2 * t))⁻¹ • fun b' => cliffordHermiteWaveletFamily (n + 1) √(2 * t) b' x :=
    funext fun b' => smoothDirac_cliffordHermiteWaveletFamily_right n _ b' x
  have hL := congrFun (smoothDirac_sq hs) b
  rw [hD, smoothDirac_real_smul, Pi.smul_apply] at hL
  rw [show smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b =
    -((-smoothLaplacian fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) by simp, ← hL]
  abel

end CliffordAnalysis
