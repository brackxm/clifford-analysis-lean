/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceEigenPompeiu
public import ClassicalAnalysis.ODE.RadialOrigin

/-!
# The weak singularity of the kernel of `D − μ`

For `g` a solution of the radial Helmholtz equation `g'' + (n/r) g' + μ² g = 0` on `(0, ∞)` with
`rⁿ g'(r) → −1`, the kernel `K(z) = (g'(r)/r) z − μ g(r)` (`eigenKernel`) differs from minus the
Cauchy kernel `z/|z|^{n+1}` by `O(|z|^{1−n})` near the origin, `n ≥ 2`
(`exists_norm_eigenKernel_add_cauchyKernel_le`): one order less singular than either, from
`|g(r)| ≤ C r^{1−n}` and `|rⁿ g'(r) + 1| ≤ C r²` (`ClassicalAnalysis/ODE/RadialOrigin.lean`). This is
the part of the asymptotics [ABBDeSS12b, (7)–(8)] that the theory of the weakly singular part uses.
Away from the origin the kernel is `C^∞` (`contDiffOn_cliffordCoordinates_eigenKernel`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology ClassicalAnalysis
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {μ : ℝ} {g g' : ℝ → ℝ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝕏" => EuclideanPoint (n + 1)
local notation "ℜ" => EuclideanCliffordAlgebra (n + 1)

/-- **The weak singularity of `K`**: `|K(z) + z/|z|^{n+1}| ≤ C |z|^{1−n}` for `0 < |z| ≤ 1`, `n ≥ 2`,
when `g` solves the radial equation with `rⁿ g'(r) → −1`. -/
theorem exists_norm_eigenKernel_add_cauchyKernel_le (hn : 2 ≤ n)
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1))) :
    ∃ C, ∀ z : 𝕏, z ≠ 0 → euclideanNorm z ≤ 1 →
      ‖𝔈 (eigenKernel μ g g' z + cauchyKernel (n + 1) z)‖ ≤ C * (euclideanNorm z ^ (n - 1))⁻¹ := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_abs_radial_le hn hd hlim'
  obtain ⟨C₂, hC₂0, hC₂⟩ := exists_abs_radial_deriv_sub_le hn hd hlim'
  set A := ‖cliffordVectorCoord (n + 1)‖
  set B := ‖𝔈 (1 : ℜ)‖
  refine ⟨A * C₂ + |μ| * B * C₁, fun z hz hz1 => ?_⟩
  set r := euclideanNorm z with hr
  have hr0 : 0 < r := euclideanNorm_pos_of_ne_zero hz
  have hrn : 0 < r ^ (n - 1) := pow_pos hr0 _
  have hz' : ‖cliffordVectorCoord (n + 1) z‖ ≤ A * r :=
    ((cliffordVectorCoord (n + 1)).le_opNorm z).trans
      (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm z) (norm_nonneg _))
  have hck : cauchyKernel (n + 1) z = (r ^ (n + 1))⁻¹ • ιₙ z := by
    rw [cauchyKernel_eq_smul_ι, ← sq_euclideanNorm, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul (euclideanNorm_nonneg z), ← Real.rpow_natCast r (n + 1),
      ← Real.rpow_neg (euclideanNorm_nonneg z)]
    congr 2
    push_cast
    ring
  have e : eigenKernel μ g g' z + cauchyKernel (n + 1) z =
      ((r ^ n * g' r - -1) / r ^ (n + 1)) • ιₙ z - (μ * g r) • 1 := by
    rw [eigenKernel_eq, hck, sub_add_eq_add_sub, ← add_smul, ← hr]
    congr 2
    field_simp
    ring
  rw [e, map_sub, map_smul, map_smul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
    abs_of_pos (pow_pos hr0 _), ← cliffordVectorCoord_apply]
  have hp : r ^ (n + 1) = r ^ 2 * r ^ (n - 1) := by rw [← pow_add]; congr 1; omega
  have t1 : |r ^ n * g' r - -1| / r ^ (n + 1) * ‖cliffordVectorCoord (n + 1) z‖ ≤
      A * C₂ * (r ^ (n - 1))⁻¹ := by
    have hh := hC₂ r ⟨hr0, hz1⟩
    calc |r ^ n * g' r - -1| / r ^ (n + 1) * ‖cliffordVectorCoord (n + 1) z‖
        ≤ C₂ * r ^ 2 / r ^ (n + 1) * (A * r) := by gcongr
      _ = A * C₂ * r * (r ^ (n - 1))⁻¹ := by rw [hp]; field_simp
      _ ≤ A * C₂ * 1 * (r ^ (n - 1))⁻¹ := by gcongr
      _ = A * C₂ * (r ^ (n - 1))⁻¹ := by ring
  have t2 : |μ * g r| * B ≤ |μ| * B * C₁ * (r ^ (n - 1))⁻¹ := by
    have hh := hC₁ r ⟨hr0, hz1⟩
    rw [abs_mul]
    calc |μ| * |g r| * B ≤ |μ| * (C₁ * (r ^ (n - 1))⁻¹) * B := by gcongr
      _ = |μ| * B * C₁ * (r ^ (n - 1))⁻¹ := by ring
  linarith

/-- `K(z) + z/|z|^{n+1} = ψ(|z|) z − μ g(|z|)` with `ψ(r) = (rⁿ g'(r) + 1)/r^{n+1}`. -/
private theorem eigenKernel_add_cauchyKernel_eq {z : 𝕏} (hz : z ≠ 0) :
    eigenKernel μ g g' z + cauchyKernel (n + 1) z =
      ((euclideanNorm z ^ n * g' (euclideanNorm z) - -1) / euclideanNorm z ^ (n + 1)) • ιₙ z -
        (μ * g (euclideanNorm z)) • 1 := by
  set r := euclideanNorm z with hr
  have hr0 : 0 < r := euclideanNorm_pos_of_ne_zero hz
  have hck : cauchyKernel (n + 1) z = (r ^ (n + 1))⁻¹ • ιₙ z := by
    rw [cauchyKernel_eq_smul_ι, ← sq_euclideanNorm, ← Real.rpow_natCast r 2,
      ← Real.rpow_mul (euclideanNorm_nonneg z), ← Real.rpow_natCast r (n + 1),
      ← Real.rpow_neg (euclideanNorm_nonneg z)]
    congr 2
    push_cast
    ring
  rw [eigenKernel_eq, hck, sub_add_eq_add_sub, ← add_smul, ← hr]
  congr 2
  field_simp
  ring

/-- **The kernel of `D − μ` minus the Cauchy kernel at scale `|z|`**, `n ≥ 2`, `0 < |z| ≤ L`:
`|K(z) + z/|z|^{n+1}| ≤ C|z|^{1−n}` and, for `|z − z'| ≤ |z|/2`, the Lipschitz bound
`|(K + z/|z|^{n+1})(z) − (K + z/|z|^{n+1})(z')| ≤ C|z − z'||z|^{−n}`, one order below the kernel's
own: through `ψ(r) = (rⁿ g'(r) + 1)/r^{n+1}` and `g`, both Lipschitz with constant `O(r^{−n})` at
scale `r` (`ClassicalAnalysis.exists_abs_radial_sub_le`). -/
theorem exists_norm_eigenKernel_add_cauchyKernel_sub_le (hn : 2 ≤ n)
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r)
    (hlim' : Tendsto (fun r => r ^ n * g' r) (𝓝[>] 0) (𝓝 (-1))) (L : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ z z' : 𝕏, z ≠ 0 → euclideanNorm z ≤ L →
      euclideanNorm (z - z') ≤ euclideanNorm z / 2 →
      ‖𝔈 (eigenKernel μ g g' z + cauchyKernel (n + 1) z)‖ ≤ C * (euclideanNorm z ^ (n - 1))⁻¹ ∧
      ‖𝔈 ((eigenKernel μ g g' z + cauchyKernel (n + 1) z) -
          (eigenKernel μ g g' z' + cauchyKernel (n + 1) z'))‖ ≤
        C * euclideanNorm (z - z') * (euclideanNorm z ^ n)⁻¹ := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_radial_bounds_le hn hd hlim' L
  obtain ⟨K, hK0, hK⟩ := exists_abs_radial_sub_le hn hd hlim' L
  set A := ‖cliffordVectorCoord (n + 1)‖
  set B := ‖𝔈 (1 : ℜ)‖
  have hA : 0 ≤ A := norm_nonneg _
  have hB : 0 ≤ B := norm_nonneg _
  have hι : ∀ v : 𝕏, ‖𝔈 (ιₙ v)‖ ≤ A * euclideanNorm v := fun v => by
    rw [← cliffordVectorCoord_apply]
    exact ((cliffordVectorCoord (n + 1)).le_opNorm v).trans
      (mul_le_mul_of_nonneg_left (norm_le_euclideanNorm v) hA)
  refine ⟨A * C₀ * |L| + |μ| * B * C₀ + 2 * A * K * |L| + A * C₀ * |L| + |μ| * B * K,
    by positivity, fun z z' hz hzL hzz => ?_⟩
  set r := euclideanNorm z with hr
  set d := euclideanNorm (z - z') with hdd
  have hr0 : 0 < r := euclideanNorm_pos_of_ne_zero hz
  have hrL : r ≤ |L| := hzL.trans (le_abs_self L)
  have hd0 : 0 ≤ d := euclideanNorm_nonneg _
  have hrn : 0 < r ^ n := pow_pos hr0 n
  have hrn1 : 0 < r ^ (n - 1) := pow_pos hr0 _
  have hrn' : (r ^ (n - 1))⁻¹ = r * (r ^ n)⁻¹ := by
    have : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    rw [this]; field_simp
  obtain ⟨b₁, -, b₃⟩ := hC₀ r ⟨hr0, hzL⟩
  set ψ : ℝ → ℝ := fun t => (t ^ n * g' t - -1) / t ^ (n + 1)
  have hψr : |ψ r| ≤ C₀ * (r ^ (n - 1))⁻¹ := by
    have hp : r ^ (n + 1) = r ^ 2 * r ^ (n - 1) := by rw [← pow_add]; congr 1; omega
    simp only [ψ]
    rw [abs_div, abs_of_pos (pow_pos hr0 _), div_le_iff₀ (pow_pos hr0 _), hp]
    calc |r ^ n * g' r - -1| ≤ C₀ * r ^ 2 := b₃
      _ = C₀ * (r ^ (n - 1))⁻¹ * (r ^ 2 * r ^ (n - 1)) := by field_simp
  have hgr : |μ * g r| ≤ |μ| * C₀ * (r ^ (n - 1))⁻¹ := by
    rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left b₁ (abs_nonneg μ)
  have hBnd : ‖𝔈 (eigenKernel μ g g' z + cauchyKernel (n + 1) z)‖ ≤
      (A * C₀ * |L| + |μ| * B * C₀) * (r ^ (n - 1))⁻¹ := by
    rw [eigenKernel_add_cauchyKernel_eq hz, map_sub, map_smul, map_smul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    have t1 : |ψ r| * ‖𝔈 (ιₙ z)‖ ≤ A * C₀ * |L| * (r ^ (n - 1))⁻¹ := by
      calc |ψ r| * ‖𝔈 (ιₙ z)‖ ≤ C₀ * (r ^ (n - 1))⁻¹ * (A * |L|) :=
            mul_le_mul hψr ((hι z).trans (mul_le_mul_of_nonneg_left hrL hA)) (norm_nonneg _)
              (by positivity)
        _ = _ := by ring
    have t2 : |μ * g r| * B ≤ |μ| * B * C₀ * (r ^ (n - 1))⁻¹ := by
      calc |μ * g r| * B ≤ |μ| * C₀ * (r ^ (n - 1))⁻¹ * B := mul_le_mul_of_nonneg_right hgr hB
        _ = _ := by ring
    have := add_le_add t1 t2
    simp only [ψ] at this ⊢
    linarith
  have hCle : A * C₀ * |L| + |μ| * B * C₀ ≤
      A * C₀ * |L| + |μ| * B * C₀ + 2 * A * K * |L| + A * C₀ * |L| + |μ| * B * K := by
    have : 0 ≤ 2 * A * K * |L| + A * C₀ * |L| + |μ| * B * K := by positivity
    linarith
  refine ⟨hBnd.trans (mul_le_mul_of_nonneg_right hCle (by positivity)), ?_⟩
  -- the Lipschitz bound
  set r' := euclideanNorm z' with hr'
  have hrr : |r' - r| ≤ d := by
    have h1 := euclideanNorm_add_le (z - z') z'
    have h2 := euclideanNorm_add_le (z' - z) z
    rw [sub_add_cancel] at h1 h2
    have e : euclideanNorm (z' - z) = d := by rw [← euclideanNorm_neg, neg_sub]
    rw [abs_le]; constructor <;> linarith
  have hrr2 : |r' - r| ≤ r / 2 := hrr.trans hzz
  have hz' : z' ≠ 0 := by
    rintro rfl
    rw [sub_zero] at hdd
    linarith
  have hr'3 : r' ≤ 3 * |L| := by linarith [(abs_le.1 hrr2).2]
  obtain ⟨l₁, l₂⟩ := hK r ⟨hr0, hzL⟩ r' hrr2
  rw [eigenKernel_add_cauchyKernel_eq hz, eigenKernel_add_cauchyKernel_eq hz', ← hr, ← hr']
  have e : (ψ r • ιₙ z - (μ * g r) • (1 : ℜ)) - (ψ r' • ιₙ z' - (μ * g r') • 1) =
      ψ r • ιₙ (z - z') - (ψ r' - ψ r) • ιₙ z' + (μ * (g r' - g r)) • 1 := by
    rw [map_sub, smul_sub, sub_smul, mul_sub, sub_smul]; abel
  simp only [ψ] at e
  rw [e, map_add, map_sub, map_smul, map_smul, map_smul]
  have hinv : 0 ≤ (r ^ n)⁻¹ := by positivity
  have hdr : |r' - r| * (r ^ n)⁻¹ ≤ d * (r ^ n)⁻¹ := mul_le_mul_of_nonneg_right hrr hinv
  have t1 : ‖ψ r • 𝔈 (ιₙ (z - z'))‖ ≤ A * C₀ * |L| * d * (r ^ n)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |ψ r| * ‖𝔈 (ιₙ (z - z'))‖ ≤ C₀ * (r * (r ^ n)⁻¹) * (A * d) :=
          mul_le_mul (by rw [← hrn']; exact hψr) (hι _) (norm_nonneg _) (by positivity)
      _ = A * C₀ * r * d * (r ^ n)⁻¹ := by ring
      _ ≤ A * C₀ * |L| * d * (r ^ n)⁻¹ := by gcongr
  have t2 : ‖(ψ r' - ψ r) • 𝔈 (ιₙ z')‖ ≤ 2 * A * K * |L| * d * (r ^ n)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hr'2 : r' ≤ 2 * |L| := by linarith [(abs_le.1 hrr2).2]
    calc |ψ r' - ψ r| * ‖𝔈 (ιₙ z')‖ ≤ K * (r ^ n)⁻¹ * |r' - r| * (A * (2 * |L|)) :=
          mul_le_mul l₂ ((hι z').trans (mul_le_mul_of_nonneg_left hr'2 hA)) (norm_nonneg _)
            (by positivity)
      _ = 2 * A * K * |L| * (|r' - r| * (r ^ n)⁻¹) := by ring
      _ ≤ 2 * A * K * |L| * (d * (r ^ n)⁻¹) := by gcongr
      _ = _ := by ring
  have t3 : ‖(μ * (g r' - g r)) • 𝔈 (1 : ℜ)‖ ≤ |μ| * B * K * d * (r ^ n)⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |μ| * |g r' - g r| * B ≤ |μ| * (K * (r ^ n)⁻¹ * |r' - r|) * B := by gcongr
      _ = |μ| * B * K * (|r' - r| * (r ^ n)⁻¹) := by ring
      _ ≤ |μ| * B * K * (d * (r ^ n)⁻¹) := by gcongr
      _ = _ := by ring
  have hsum := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add t1 t2)) t3)
  refine hsum.trans ?_
  have : 0 ≤ (A * C₀ * |L| + |μ| * B * C₀) * d * (r ^ n)⁻¹ := by positivity
  nlinarith

/-- **The kernel of `D − μ` is `C^∞` off the origin** when `g` solves the radial equation on
`(0, ∞)` (`contDiffOn_radial`). -/
theorem contDiffOn_cliffordCoordinates_eigenKernel
    (hd : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r ∧ HasDerivAt g' (-(n / r) * g' r - μ ^ 2 * g r) r) :
    ContDiffOn ℝ ∞ (cliffordCoordinates (eigenKernel (n := n) μ g g'))
      {y : EuclideanPoint (n + 1) | y ≠ 0} := by
  obtain ⟨hgc, hg'c⟩ := contDiffOn_radial hd
  have hmaps : MapsTo euclideanNorm {y : EuclideanPoint (n + 1) | y ≠ 0} (Ioi 0) :=
    fun y hy => euclideanNorm_pos_of_ne_zero hy
  have hN : ContDiffOn ℝ ∞ euclideanNorm {y : EuclideanPoint (n + 1) | y ≠ 0} :=
    fun y hy => (contDiffAt_euclideanNorm hy).contDiffWithinAt
  have hcc : cliffordCoordinates (eigenKernel μ g g') = fun y =>
      ∑ o, eigenKernelCoef μ g g' o y • euclideanCliffordCoordinateEquiv (n + 1) (eigenKernelBasis o) := by
    funext y
    simp [cliffordCoordinates_apply, eigenKernel, map_sum, map_smul]
  rw [hcc]
  refine ContDiffOn.sum fun o _ => ContDiffOn.smul_const ?_ _
  cases o with
  | none => exact ((hgc.comp hN hmaps).const_smul μ).neg
  | some j =>
    refine ((hg'c.comp hN hmaps).div hN fun y hy => (euclideanNorm_pos_of_ne_zero hy).ne').mul ?_
    exact (contDiff_apply ℝ (fun _ => ℝ) j).contDiffOn

end CliffordAnalysis
