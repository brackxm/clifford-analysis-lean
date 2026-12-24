/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.ElementaryAnalysis
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Radial solutions of the Helmholtz equation near the origin

Clifford-free: a solution `(g, g')` of the radial Helmholtz equation `g'' + (N/r) g' + μ² g = 0` on
`(0, ∞)`, `N ≥ 2`, for which `r^N g'(r)` has a limit `c` at `0⁺`, is as singular as the radial
Laplace solution and no more: on `(0, 1]`,

* `|g(r)| ≤ C r^{1−N}`, from `|g'(r)| ≤ C r^{−N}` by comparison with `r^{1−N}/(N − 1)`
  (`exists_abs_radial_le`);
* `|r^N g'(r) − c| ≤ C r²`, since `(r^N g')' = −μ² r^N g = O(r)` (`exists_abs_radial_deriv_sub_le`).

Every solution of the radial equation on `(0, ∞)` is `C^∞` there (`contDiffOn_radial`).

So the kernel built from `g` differs from that of the Laplacian (`g' = −r^{−N}`, `c = −1`) by
`O(r^{1−N})`, one order less than the kernel itself: the weak singularity of [ABBDeSS12b, (7)–(8)].
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {N : ℕ} {μ c : ℝ} {g g' : ℝ → ℝ}

/-- `(r^N g')' = −μ² r^N g` on `(0, ∞)`. -/
private theorem hasDerivAt_pow_mul_radial
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r)
    {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s ^ N * g' s) (-(μ ^ 2 * (r ^ N * g r))) r := by
  have h := ((hasDerivAt_pow N r).mul (hd r hr).2)
  convert h using 1
  rcases N with _ | N
  · simp
  · rw [pow_succ]
    field_simp
    push_cast
    ring

/-- **`|g(r)| ≤ C r^{1−N}` on `(0, 1]`** for `N ≥ 2`, when `r^N g'(r)` has a limit at `0⁺`. -/
theorem exists_abs_radial_le (hN : 2 ≤ N)
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 c)) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 1, |g r| ≤ C * (r ^ (N - 1))⁻¹ := by
  have hc : ContinuousOn (fun r => r ^ N * g' r) (Ioi 0) := fun r hr =>
    ((continuous_pow N).continuousAt.mul (hd r hr).2.continuousAt).continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := exists_abs_le_of_tendsto_nhdsGT hlim' hc 1
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 1 ⟨one_pos, le_rfl⟩)
  have hN1 : (0 : ℝ) < (N - 1 : ℕ) := by exact_mod_cast (by omega : 0 < N - 1)
  set K := C₁ / ((N - 1 : ℕ) : ℝ) with hK
  have hK0 : 0 ≤ K := div_nonneg hC₁0 hN1.le
  -- `φ(s) = K s^{1−N}`, `φ'(s) = −C₁ s^{−N}`
  have hφ : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => K * (s ^ (N - 1))⁻¹) (-(C₁ * (s ^ N)⁻¹)) s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have h := ((hasDerivAt_pow (N - 1) s).inv (pow_ne_zero _ hs0.ne')).const_mul K
    convert h using 1
    have e : N = N - 1 + 1 := by omega
    rw [hK]
    conv_lhs => rw [e]
    field_simp
    have e2 : (s ^ (N - 1)) ^ 2 = s ^ (N - 1 + 1) * s ^ (N - 1 - 1) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [e2]; ring
  have hg' : ∀ s ∈ Ioc (0 : ℝ) 1, |g' s| ≤ C₁ * (s ^ N)⁻¹ := fun s hs => by
    have h := hC₁ s hs
    have hsN : 0 < s ^ N := pow_pos hs.1 N
    rw [abs_mul, abs_of_pos hsN] at h
    rw [le_mul_inv_iff₀ hsN, mul_comm]
    exact h
  have hcont : ∀ ε : ℝ, ε = 1 ∨ ε = -1 →
      ContinuousOn (fun s => g s + ε * (K * (s ^ (N - 1))⁻¹)) (Ioc 0 1) := fun ε _ s hs =>
    ((hd s hs.1).1.continuousAt.add (continuousAt_const.mul (hφ s hs.1).continuousAt))
      |>.continuousWithinAt
  have hderiv : ∀ ε : ℝ, ∀ s ∈ Ioi (0 : ℝ),
      HasDerivAt (fun s => g s + ε * (K * (s ^ (N - 1))⁻¹)) (g' s + ε * -(C₁ * (s ^ N)⁻¹)) s :=
    fun ε s hs => (hd s hs).1.add ((hφ s hs).const_mul ε)
  have hint : interior (Ioc (0 : ℝ) 1) = Ioo 0 1 := interior_Ioc
  -- `g + φ` is antitone, `g − φ` monotone on `(0, 1]`
  have hanti : AntitoneOn (fun s => g s + 1 * (K * (s ^ (N - 1))⁻¹)) (Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) (hcont 1 (.inl rfl)) ?_ ?_
    · rw [hint]; exact fun s hs => (hderiv 1 s hs.1).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro s hs
      rw [(hderiv 1 s hs.1).deriv]
      have := (abs_le.1 (hg' s ⟨hs.1, hs.2.le⟩)).2
      linarith
  have hmono : MonotoneOn (fun s => g s + -1 * (K * (s ^ (N - 1))⁻¹)) (Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) (hcont (-1) (.inr rfl)) ?_ ?_
    · rw [hint]; exact fun s hs => (hderiv (-1) s hs.1).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro s hs
      rw [(hderiv (-1) s hs.1).deriv]
      have := (abs_le.1 (hg' s ⟨hs.1, hs.2.le⟩)).1
      linarith
  refine ⟨|g 1| + K, by positivity, fun r hr => ?_⟩
  have h1 : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have a1 := hanti hr h1 hr.2
  have a2 := hmono hr h1 hr.2
  have hp : 0 < r ^ (N - 1) := pow_pos hr.1 _
  have hp1 : 1 ≤ (r ^ (N - 1))⁻¹ := one_le_inv₀ hp |>.2 (pow_le_one₀ hr.1.le hr.2)
  simp only [one_pow, inv_one, mul_one, one_mul, neg_one_mul] at a1 a2
  have hgabs : |g 1| * 1 ≤ |g 1| * (r ^ (N - 1))⁻¹ :=
    mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  rw [abs_le]
  constructor <;> nlinarith [abs_le.1 (le_refl |g 1|), neg_abs_le (g 1), le_abs_self (g 1)]

/-- **`|r^N g'(r) − c| ≤ C r²` on `(0, 1]`** for `N ≥ 2`, `c` the limit of `r^N g'(r)` at `0⁺`. -/
theorem exists_abs_radial_deriv_sub_le (hN : 2 ≤ N)
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 c)) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) 1, |r ^ N * g' r - c| ≤ C * r ^ 2 := by
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_radial_le hN hd hlim'
  refine ⟨μ ^ 2 * C₂, by positivity, fun r hr => ?_⟩
  -- `|(s^N g')'| ≤ μ² C₂ s ≤ μ² C₂ r` on `(0, r]`
  have hb : ∀ s ∈ Ioc (0 : ℝ) r, ‖-(μ ^ 2 * (s ^ N * g s))‖ ≤ μ ^ 2 * C₂ * r := fun s hs => by
    have hs1 : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hr.2⟩
    have h := hC₂ s hs1
    have hsN : s ^ N = s * s ^ (N - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hp : 0 < s ^ (N - 1) := pow_pos hs.1 _
    rw [norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg μ),
      abs_of_pos (pow_pos hs.1 N), hsN]
    have : s * s ^ (N - 1) * |g s| ≤ s * C₂ := by
      calc s * s ^ (N - 1) * |g s| ≤ s * s ^ (N - 1) * (C₂ * (s ^ (N - 1))⁻¹) :=
            mul_le_mul_of_nonneg_left h (by have := hs.1; positivity)
        _ = s * C₂ := by field_simp
    calc μ ^ 2 * (s * s ^ (N - 1) * |g s|) ≤ μ ^ 2 * (s * C₂) :=
          mul_le_mul_of_nonneg_left this (sq_nonneg μ)
      _ = μ ^ 2 * C₂ * s := by ring
      _ ≤ μ ^ 2 * C₂ * r := mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), |r ^ N * g' r - s ^ N * g' s| ≤ μ ^ 2 * C₂ * r * r := by
    filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
    have hmvt := (convex_Icc s r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => s ^ N * g' s) (f' := fun t => -(μ ^ 2 * (t ^ N * g t)))
      (C := μ ^ 2 * C₂ * r)
      (fun t (ht : t ∈ Icc s r) =>
        (hasDerivAt_pow_mul_radial hd (hs.1.trans_le ht.1)).hasDerivWithinAt)
      (fun t (ht : t ∈ Icc s r) => hb t ⟨hs.1.trans_le ht.1, ht.2⟩) (left_mem_Icc.2 hs.2.le)
      (right_mem_Icc.2 hs.2.le)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (sub_pos.2 hs.2)] at hmvt
    calc |r ^ N * g' r - s ^ N * g' s| ≤ μ ^ 2 * C₂ * r * (r - s) := hmvt
      _ ≤ μ ^ 2 * C₂ * r * r := by
        have : 0 ≤ μ ^ 2 * C₂ * r := by have := hr.1; positivity
        nlinarith [hs.1]
  have ht : Tendsto (fun s => |r ^ N * g' r - s ^ N * g' s|) (𝓝[>] 0) (𝓝 |r ^ N * g' r - c|) :=
    ((tendsto_const_nhds.sub hlim').abs)
  have := le_of_tendsto ht hev
  linarith [sq r]

/-- **The radial bounds on `(0, L]`**, any `L > 0`: `|g(r)| ≤ C r^{1−N}`, `|g'(r)| ≤ C r^{−N}` and
`|r^N g'(r) − c| ≤ C r²`, for `N ≥ 2` and `c` the limit of `r^N g'(r)` at `0⁺`. -/
theorem exists_radial_bounds_le (hN : 2 ≤ N)
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 c)) (L : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) L, |g r| ≤ C * (r ^ (N - 1))⁻¹ ∧ |g' r| ≤ C * (r ^ N)⁻¹ ∧
      |r ^ N * g' r - c| ≤ C * r ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_radial_le hN hd hlim'
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_radial_deriv_sub_le hN hd hlim'
  have hc : ContinuousOn (fun r => r ^ N * g' r) (Ioi 0) := fun r hr =>
    ((continuous_pow N).continuousAt.mul (hd r hr).2.continuousAt).continuousWithinAt
  obtain ⟨C₃, hC₃⟩ := exists_abs_le_of_tendsto_nhdsGT hlim' hc (max L 1)
  have hC₃0 : 0 ≤ C₃ := (abs_nonneg _).trans (hC₃ 1 ⟨one_pos, le_max_right _ _⟩)
  set L' := max L 1
  have hL' : 1 ≤ L' := le_max_right _ _
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := L')).exists_bound_of_continuousOn
    (f := g) fun r hr => ((hd r (show (0 : ℝ) < r by linarith [hr.1])).1.continuousAt
      |>.continuousWithinAt)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1 ⟨le_rfl, hL'⟩)
  have hLN : 1 ≤ L' ^ N := one_le_pow₀ hL'
  refine ⟨C₁ + C₂ + C₃ + |c| + M * L' ^ N, by positivity, fun r hr => ?_⟩
  have hr0 := hr.1
  have hrN : 0 < r ^ N := pow_pos hr0 N
  have hrN1 : 0 < r ^ (N - 1) := pow_pos hr0 _
  have hrL : r ≤ L' := hr.2.trans (le_max_left _ _)
  -- `|g'| ≤ C₃ r^{−N}` on `(0, L]`
  have hg' : |g' r| ≤ C₃ * (r ^ N)⁻¹ := by
    have h := hC₃ r ⟨hr0, hrL⟩
    rw [abs_mul, abs_of_pos hrN] at h
    rw [le_mul_inv_iff₀ hrN, mul_comm]
    exact h
  have hML : 0 ≤ M * L' ^ N := by positivity
  have hc0 := abs_nonneg c
  have i₁ : C₁ ≤ C₁ + C₂ + C₃ + |c| + M * L' ^ N := by linarith
  have i₂ : C₂ ≤ C₁ + C₂ + C₃ + |c| + M * L' ^ N := by linarith
  have i₃ : C₃ ≤ C₁ + C₂ + C₃ + |c| + M * L' ^ N := by linarith
  have i₄ : C₃ + |c| ≤ C₁ + C₂ + C₃ + |c| + M * L' ^ N := by linarith
  refine ⟨?_, hg'.trans (mul_le_mul_of_nonneg_right i₃ (by positivity)), ?_⟩
  · rcases le_or_gt r 1 with h1 | h1
    · exact (hC₁ r ⟨hr0, h1⟩).trans (mul_le_mul_of_nonneg_right i₁ (by positivity))
    · have hg : |g r| ≤ M := by simpa using hM r ⟨h1.le, hrL⟩
      rw [le_mul_inv_iff₀ hrN1]
      have : r ^ (N - 1) ≤ L' ^ N :=
        (pow_le_pow_left₀ hr0.le hrL _).trans (pow_le_pow_right₀ hL' (by omega))
      calc |g r| * r ^ (N - 1) ≤ M * L' ^ N :=
            mul_le_mul hg this hrN1.le hM0
        _ ≤ C₁ + C₂ + C₃ + |c| + M * L' ^ N := by linarith
  · rcases le_or_gt r 1 with h1 | h1
    · exact (hC₂ r ⟨hr0, h1⟩).trans (mul_le_mul_of_nonneg_right i₂ (sq_nonneg r))
    · have h := hC₃ r ⟨hr0, hrL⟩
      have hr2 : 1 ≤ r ^ 2 := one_le_pow₀ h1.le
      calc |r ^ N * g' r - c| ≤ C₃ + |c| := (abs_sub _ _).trans (add_le_add h le_rfl)
        _ ≤ (C₃ + |c|) * r ^ 2 := le_mul_of_one_le_right (by positivity) hr2
        _ ≤ _ := mul_le_mul_of_nonneg_right i₄ (sq_nonneg r)

/-- `t^{−N} ≤ 2^N r^{−N}` for `t ≥ r/2 > 0`. -/
private theorem inv_pow_le_of_half_le {r t : ℝ} (hr : 0 < r) (ht : r / 2 ≤ t) :
    (t ^ N)⁻¹ ≤ 2 ^ N * (r ^ N)⁻¹ := by
  have h1 : 0 < r / 2 := by positivity
  calc (t ^ N)⁻¹ ≤ ((r / 2) ^ N)⁻¹ := inv_anti₀ (pow_pos h1 N) (pow_le_pow_left₀ h1.le ht N)
    _ = 2 ^ N * (r ^ N)⁻¹ := by rw [div_pow]; field_simp

/-- **The Lipschitz bounds of the profile at scale `r`**: on `|s − r| ≤ r/2`, `0 < r ≤ L`,
`|g(s) − g(r)| ≤ C r^{−N} |s − r|` and, for `ψ(t) = (t^N g'(t) − c)/t^{N+1}`,
`|ψ(s) − ψ(r)| ≤ C r^{−N} |s − r|`, since `|g'|, |ψ'| = O(t^{−N})`. -/
theorem exists_abs_radial_sub_le (hN : 2 ≤ N)
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ N * g' r) (𝓝[>] 0) (𝓝 c)) (L : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ r ∈ Ioc (0 : ℝ) L, ∀ s, |s - r| ≤ r / 2 →
      |g s - g r| ≤ C * (r ^ N)⁻¹ * |s - r| ∧
      |(s ^ N * g' s - c) / s ^ (N + 1) - (r ^ N * g' r - c) / r ^ (N + 1)| ≤
        C * (r ^ N)⁻¹ * |s - r| := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_radial_bounds_le hN hd hlim' (2 * L)
  set K := 2 ^ N * ((μ ^ 2 + N + 2) * C₀)
  refine ⟨K, by positivity, fun r hr s hs => ?_⟩
  have hr0 := hr.1
  set I := Icc (r / 2) (3 * r / 2)
  have hI : ∀ t ∈ I, 0 < t ∧ t ∈ Ioc (0 : ℝ) (2 * L) := fun t ht =>
    have : 0 < t := by linarith [ht.1]
    ⟨this, this, by linarith [ht.2, hr.2]⟩
  have hsI : s ∈ I := ⟨by linarith [(abs_le.1 hs).1], by linarith [(abs_le.1 hs).2]⟩
  have hrI : r ∈ I := ⟨by linarith, by linarith⟩
  have hinv : ∀ t ∈ I, (t ^ N)⁻¹ ≤ 2 ^ N * (r ^ N)⁻¹ := fun t ht => inv_pow_le_of_half_le hr0 ht.1
  have hrN : 0 < (r ^ N)⁻¹ := by positivity
  have hK1 : 2 ^ N * C₀ ≤ K := by
    simp only [K]; gcongr; nlinarith [sq_nonneg μ, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  constructor
  · have hb : ∀ t ∈ I, ‖g' t‖ ≤ K * (r ^ N)⁻¹ := fun t ht => by
      rw [Real.norm_eq_abs]
      calc |g' t| ≤ C₀ * (t ^ N)⁻¹ := (hC₀ t (hI t ht).2).2.1
        _ ≤ C₀ * (2 ^ N * (r ^ N)⁻¹) := mul_le_mul_of_nonneg_left (hinv t ht) hC₀0
        _ ≤ K * (r ^ N)⁻¹ := by rw [← mul_assoc, mul_comm C₀]; gcongr
    have h := (convex_Icc (r / 2) (3 * r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (fun t ht => ((hd t (hI t ht).1).1).hasDerivWithinAt) hb hrI hsI
    simpa [Real.norm_eq_abs] using h
  · -- `ψ' = −μ² g/t − (N + 1)(t^N g' − c)/t^{N+2}`
    have hψ : ∀ t ∈ I, HasDerivAt (fun t => (t ^ N * g' t - c) / t ^ (N + 1))
        ((-(μ ^ 2 * (t ^ N * g t)) * t ^ (N + 1) - (t ^ N * g' t - c) *
          ((N + 1 : ℕ) * t ^ N)) / (t ^ (N + 1)) ^ 2) t := fun t ht => by
      have h1 := (hasDerivAt_pow_mul_radial hd (hI t ht).1).sub_const c
      have h2 := hasDerivAt_pow (N + 1) t
      simp only [Nat.add_sub_cancel] at h2
      exact h1.div h2 (pow_ne_zero _ (hI t ht).1.ne')
    have hb : ∀ t ∈ I, ‖(-(μ ^ 2 * (t ^ N * g t)) * t ^ (N + 1) - (t ^ N * g' t - c) *
        ((N + 1 : ℕ) * t ^ N)) / (t ^ (N + 1)) ^ 2‖ ≤ K * (r ^ N)⁻¹ := fun t ht => by
      obtain ⟨t0, ht'⟩ := hI t ht
      obtain ⟨b₁, -, b₃⟩ := hC₀ t ht'
      have htN : 0 < t ^ N := pow_pos t0 N
      have htN1 : 0 < t ^ (N - 1) := pow_pos t0 _
      have e : (-(μ ^ 2 * (t ^ N * g t)) * t ^ (N + 1) - (t ^ N * g' t - c) *
          ((N + 1 : ℕ) * t ^ N)) / (t ^ (N + 1)) ^ 2 =
          (-(μ ^ 2 * (g t * t ^ (N - 1))) - ((N + 1 : ℕ) : ℝ) * ((t ^ N * g' t - c) / t ^ 2)) *
            (t ^ N)⁻¹ := by
        set u := t ^ (N - 1) with hu
        have hu0 : u ≠ 0 := htN1.ne'
        have e1 : t ^ (N + 1) = t * (t * u) := by rw [hu, ← pow_succ', ← pow_succ']; congr 1; omega
        have e2 : t ^ N = t * u := by rw [hu, ← pow_succ']; congr 1; omega
        rw [e1, e2]; field_simp
      have a₁ : |g t * t ^ (N - 1)| ≤ C₀ := by
        rw [abs_mul, abs_of_pos htN1]; rwa [le_mul_inv_iff₀ htN1] at b₁
      have a₂ : |(t ^ N * g' t - c) / t ^ 2| ≤ C₀ := by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < t ^ 2), div_le_iff₀ (by positivity)]
        exact b₃
      rw [e, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.2 htN)]
      have a₃ : |-(μ ^ 2 * (g t * t ^ (N - 1))) - ((N + 1 : ℕ) : ℝ) *
          ((t ^ N * g' t - c) / t ^ 2)| ≤ (μ ^ 2 + N + 2) * C₀ := by
        have p₁ : |-(μ ^ 2 * (g t * t ^ (N - 1)))| ≤ μ ^ 2 * C₀ := by
          rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg μ)]
          exact mul_le_mul_of_nonneg_left a₁ (sq_nonneg μ)
        have p₂ : |((N + 1 : ℕ) : ℝ) * ((t ^ N * g' t - c) / t ^ 2)| ≤ ((N : ℝ) + 1) * C₀ := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          push_cast
          exact mul_le_mul_of_nonneg_left a₂ (by positivity)
        have := abs_sub (-(μ ^ 2 * (g t * t ^ (N - 1))))
          (((N + 1 : ℕ) : ℝ) * ((t ^ N * g' t - c) / t ^ 2))
        nlinarith
      calc |-(μ ^ 2 * (g t * t ^ (N - 1))) - ((N + 1 : ℕ) : ℝ) * ((t ^ N * g' t - c) / t ^ 2)| *
            (t ^ N)⁻¹ ≤ (μ ^ 2 + N + 2) * C₀ * (2 ^ N * (r ^ N)⁻¹) :=
            mul_le_mul a₃ (hinv t ht) (by positivity) (by positivity)
        _ = K * (r ^ N)⁻¹ := by ring
    have h := (convex_Icc (r / 2) (3 * r / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hψ t ht).hasDerivWithinAt) hb hrI hsI
    simpa [Real.norm_eq_abs] using h

/-- **Solutions of the radial equation are `C^∞` on `(0, ∞)`**: `g' = (g)'` and
`(g')' = −(N/r)g' − μ²g` raise the order of both by one at each step. -/
theorem contDiffOn_radial
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(N / r) * g' r - μ ^ 2 * g r) r) :
    ContDiffOn ℝ ∞ g (Ioi 0) ∧ ContDiffOn ℝ ∞ g' (Ioi 0) := by
  have key : ∀ m : ℕ, ContDiffOn ℝ m g (Ioi 0) ∧ ContDiffOn ℝ m g' (Ioi 0) := by
    intro m
    induction m with
    | zero =>
      exact ⟨contDiffOn_zero.2 fun r hr => (hd r hr).1.continuousAt.continuousWithinAt,
        contDiffOn_zero.2 fun r hr => (hd r hr).2.continuousAt.continuousWithinAt⟩
    | succ m ih =>
      have hinv : ContDiffOn ℝ m (fun r : ℝ => (N : ℝ) / r) (Ioi 0) :=
        contDiffOn_const.div contDiffOn_id fun r hr => ne_of_gt hr
      have h2 : ContDiffOn ℝ m (fun r => -(N / r) * g' r - μ ^ 2 * g r) (Ioi 0) :=
        (hinv.neg.mul ih.2).sub (contDiffOn_const.mul ih.1)
      push_cast
      constructor
      · rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun r hr => (hd r hr).1.differentiableAt.differentiableWithinAt, by simp,
          ih.2.congr fun r hr => (hd r hr).1.deriv⟩
      · rw [contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
        refine ⟨fun r hr => (hd r hr).2.differentiableAt.differentiableWithinAt, by simp,
          h2.congr fun r hr => (hd r hr).2.deriv⟩
  exact ⟨contDiffOn_infty.2 fun m => (key m).1, contDiffOn_infty.2 fun m => (key m).2⟩

end ClassicalAnalysis
