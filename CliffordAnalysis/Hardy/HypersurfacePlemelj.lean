/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceCauchy
public import CliffordAnalysis.Hardy.DiracEigenBessel
public import ClassicalAnalysis.SmoothDomain.SurfaceBounds
public import CliffordAnalysis.Euclidean.InnerOuter
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Plemelj–Sokhotzki formulas and the double-layer potential on a smooth hypersurface

[BDeS08, §§3–4]. For a smooth domain `Ω⁺ = {ρ < 0}` of `ℝ^{n+1}` (`ClassicalAnalysis.SmoothDomain`)
with surface measure `σ`, outward normal `ν` and the Cauchy integral
`C[u](x) = ∫_{∂Ω} E(ζ − x) ν(ζ) u(ζ) dσ(ζ)` of `CliffordAnalysis/Hardy/HypersurfaceCauchy.lean`
(all limits are read in the coordinates `euclideanCliffordCoordinateEquiv`; densities `u` are
defined on `EuclideanSpace ℝ (Fin (n + 1))` and `ν`-Hölder on `∂Ω` in coordinates, `0 < ν ≤ 1`,
`HolderOnWith L ν`: the statements `…_of_holderOnWith`; the released Lipschitz statements are their
case `ν = 1`, through `holderOnWith_one`; the double-layer section stays Lipschitz):

* **kernels of Calderón type** (`IsBoundaryKernel`): `‖K(x, ζ)‖ ≤ A ‖ζ − x‖^{1−m}` and
  `‖K(x, ζ) − K(y, ζ)‖ ≤ A ‖x − y‖ ‖ζ − y‖^{−m}` for `2‖x − y‖ ≤ ‖ζ − y‖`; for a `ν`-Hölder
  density the integrand is `O(‖ζ − η‖^{ν+1−m})` and the subtracted integral
  `G(x, η) = ∫ K(x, ζ)(u(ζ) − u(η)) dσ` is absolutely convergent at the
  boundary pairs (`η ∈ ∂Ω` with `‖ζ − η‖ ≤ 2‖ζ − x‖` on `∂Ω`, e.g. `η` a nearest point of `x`),
  bounded, and continuous at the diagonal with modulus `O(t^ν(1 + log(1/t)))`
  (`tendsto_boundaryKernelDiff_of_holderOnWith`); the Cauchy kernel
  `E(ζ − x) ν(ζ)` (`isBoundaryKernel_hypersurfaceCauchyKernel`, from the difference estimate for
  `z/|z|^m`, `norm_inv_norm_pow_smul_sub_le`) and the Gauss kernel
  `k(x, ζ) = ⟪ζ − x, ν(ζ)⟫/|ζ − x|^m` (`isBoundaryKernel_gaussKernel`) are of this type;
* **the truncated Cauchy integral of `1`** (`hypersurfaceCauchyTrunc`): for every centre `x`, on
  or off `∂Ω`, and every `r > 0`, `∫_{|ζ − x| > r} E(ζ − x) ν dσ = c` with `0 ≤ c ≤ 1`, `c`
  between the sphere fractions of the directions whose segments `{x + tω : r < t < 2r}` lie in or
  meet `Ω⁺` (`exists_hypersurfaceCauchyTrunc_one_eq`): the Clifford–Stokes theorem for the
  cut-off kernel `ψ(|y − x|²) E(y − x)` (`boundaryFlux_cutoffCauchyKernel`), whose right Dirac
  derivative is radial and nonnegative, polar coordinates (`truncVolume_mem`) and `ψ ↓ 1_{(r,∞)}`;
* **the principal value of `1` is `½`** at `ξ ∈ ∂Ω` (`tendsto_hypersurfaceCauchyTrunc_one`), the
  sphere fraction lying between the half spheres `{⟪ω, ν(ξ)⟫ < ∓3κε}` (`exists_inner_normal_cone`,
  `sphereMeasure_real_inner_neg`, `tendsto_sphereMeasure_band`);
* **the Hilbert transform** `H[u](ξ) = u(ξ) + 2∫ E(ζ − ξ) ν (u(ζ) − u(ξ)) dσ`
  (`hypersurfaceHilbert`) is the principal value `2 lim_{ε→0+} ∫_{|ζ−ξ|>ε} E(ζ − ξ) ν u dσ`
  (`tendsto_two_smul_hypersurfaceCauchyTrunc`), the truncations are bounded by `C(‖u‖_∞ + Lip u)`
  uniformly in `ξ` and `ε` (`exists_norm_hypersurfaceCauchyTrunc_le`), and `H[u]` is continuous
  on `∂Ω` (`continuousOn_coord_hypersurfaceHilbert`); `H[1] = 1` (`hypersurfaceHilbert_one`);
* **the Plemelj–Sokhotzki formulas** (3.1)–(3.2): `C[u](x) → ±½u(ξ) + ½H[u](ξ)` as `x → ξ` in
  `Ω^±`, unrestricted approach (`tendsto_hypersurfaceCauchy_domainInner`,
  `tendsto_hypersurfaceCauchy_domainOuter`); the extensions `C^±[u]` are continuous on
  `closure Ω^±` (`continuousOn_hypersurfaceCauchyInnerExt`, `…OuterExt`), and
  `‖C[u](x)‖ ≤ C(‖u‖_∞ + Lip u)` off `∂Ω` (`exists_norm_coord_hypersurfaceCauchy_le`);
* **§4, the double-layer potential**: the splitting (4.1) of `E(ζ − x) ν(ζ)` into the scalar
  `k(x, ζ)` and the bivector `((x − ζ) ∧ ν(ζ))/|ζ − x|^m` (`fundamentalSolution_mul_cliffordNormal`,
  `coord_hypersurfaceCauchy_eq_split`), `∇_ζ |ζ − x|^{2−m} = −(m − 2)(ζ − x)/|ζ − x|^m`
  (`hasGradientAt_norm_sub_rpow`), (4.2)–(4.4) (`integral_vectorOuter_normal_eq_zero`,
  `integral_inner_gradient_norm_sub_rpow_normal`), (4.5)–(4.6)
  (`tendsto_setIntegral_vectorOuter_normal`,
  `integral_inner_gradient_norm_sub_rpow_normal_of_mem_boundary`); the double-layer potential
  `W[u](x) = ∫ ∂_ν|ζ − x|^{2−m} u dσ` (`doubleLayer`, `coord_doubleLayer_eq_integral_gradient`) is
  harmonic off `∂Ω` (`harmonicOnNhd_coord_doubleLayer`), its direct value is continuous on `∂Ω`
  (`continuousOn_coord_doubleLayer`), it jumps by `∓½(m − 2)σ(Sⁿ)u(ξ)` across `∂Ω`
  (`tendsto_doubleLayer_inner`, `tendsto_doubleLayer_outer`), and the principal value of the
  bivector part gives `H[u] = −(1/(m − 2))(2/σ(Sⁿ)) W̃ + (2/σ(Sⁿ)) PV ∫ ((ξ − ζ) ∧ ν) u/|ξ − ζ|^m`
  (`tendsto_bivector_hypersurfaceHilbert`).

The area of the unit sphere is `σ(Sⁿ) = (sphereMeasure (n + 1)).real univ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The kernel `z ↦ z/|z|^m` -/

section RieszKernel

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- `‖(‖z‖^m)⁻¹ z‖ = ‖z‖^{1−m}`-type bound: `‖(‖z‖^m)⁻¹ • z‖ ≤ ‖z‖ / ‖z‖^m`. -/
theorem norm_inv_norm_pow_smul (m : ℕ) (z : X) :
    ‖(‖z‖ ^ m)⁻¹ • z‖ = ‖z‖ / ‖z‖ ^ m := by
  rw [norm_smul, norm_inv, norm_pow, norm_norm, div_eq_inv_mul]

/-- **The difference estimate for `z ↦ z/|z|^m`**: for `b ≠ 0` and `2‖a − b‖ ≤ ‖b‖`,
`‖a/‖a‖^m − b/‖b‖^m‖ ≤ (2^m + m 6^m) ‖a − b‖ / ‖b‖^m`. -/
theorem norm_inv_norm_pow_smul_sub_le (m : ℕ) {a b : X} (hb : b ≠ 0)
    (hab : 2 * ‖a - b‖ ≤ ‖b‖) :
    ‖(‖a‖ ^ m)⁻¹ • a - (‖b‖ ^ m)⁻¹ • b‖ ≤ (2 ^ m + m * 6 ^ m) * ‖a - b‖ / ‖b‖ ^ m := by
  set β := ‖b‖
  set α := ‖a‖
  set d := ‖a - b‖
  have hβ : 0 < β := norm_pos_iff.2 hb
  have hd : 0 ≤ d := norm_nonneg _
  have hαβ : |α - β| ≤ d := abs_norm_sub_norm_le a b
  have hα1 : β / 2 ≤ α := by
    have := (abs_le.1 hαβ).1
    linarith
  have hα2 : α ≤ 3 * β / 2 := by
    have := (abs_le.1 hαβ).2
    linarith
  have hα : 0 < α := by linarith
  have hsplit : (α ^ m)⁻¹ • a - (β ^ m)⁻¹ • b =
      (α ^ m)⁻¹ • (a - b) + ((α ^ m)⁻¹ - (β ^ m)⁻¹) • b := by
    rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hβm : 0 < β ^ m := pow_pos hβ m
  have hαm : 0 < α ^ m := pow_pos hα m
  have h1 : (α ^ m)⁻¹ ≤ 2 ^ m / β ^ m := by
    rw [inv_le_comm₀ hαm (by positivity), inv_div]
    calc β ^ m / 2 ^ m = (β / 2) ^ m := by rw [div_pow]
      _ ≤ α ^ m := pow_le_pow_left₀ (by positivity) hα1 m
  have h2 : |β ^ m - α ^ m| ≤ d * m * (3 * β / 2) ^ (m - 1) := by
    calc |β ^ m - α ^ m| ≤ |β - α| * m * max |β| |α| ^ (m - 1) := abs_pow_sub_pow_le _ _ _
      _ ≤ d * m * (3 * β / 2) ^ (m - 1) := by
          rw [abs_sub_comm, abs_of_pos hα, abs_of_pos hβ]
          gcongr
          exact max_le (by linarith) hα2
  have hkey : |β ^ m - α ^ m| * β ≤ d * m * (3 ^ m * β ^ m) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    have hpow : (3 * β / 2) ^ (m - 1) * β ≤ 3 ^ m * β ^ m := by
      have : (3 * β / 2) ^ (m - 1) ≤ 3 ^ (m - 1) * β ^ (m - 1) := by
        rw [← mul_pow]; gcongr; linarith
      calc (3 * β / 2) ^ (m - 1) * β ≤ 3 ^ (m - 1) * β ^ (m - 1) * β := by gcongr
        _ = 3 ^ (m - 1) * β ^ m := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hm]
        _ ≤ 3 ^ m * β ^ m := by
            gcongr
            · norm_num
            · omega
    calc |β ^ m - α ^ m| * β ≤ d * m * (3 * β / 2) ^ (m - 1) * β := by gcongr
      _ = d * m * ((3 * β / 2) ^ (m - 1) * β) := by ring
      _ ≤ d * m * (3 ^ m * β ^ m) := by gcongr
  have h3 : |(α ^ m)⁻¹ - (β ^ m)⁻¹| * β ≤ m * 6 ^ m * d / β ^ m := by
    calc |(α ^ m)⁻¹ - (β ^ m)⁻¹| * β = (|β ^ m - α ^ m| * β) / (α ^ m * β ^ m) := by
          rw [inv_sub_inv hαm.ne' hβm.ne', abs_div, abs_of_pos (mul_pos hαm hβm)]; ring
      _ ≤ (d * m * (3 ^ m * β ^ m)) / (α ^ m * β ^ m) := by gcongr
      _ = d * m * 3 ^ m * (α ^ m)⁻¹ := by field_simp
      _ ≤ d * m * 3 ^ m * (2 ^ m / β ^ m) := by gcongr
      _ = m * 6 ^ m * d / β ^ m := by
          rw [show (6 : ℝ) ^ m = 2 ^ m * 3 ^ m by rw [← mul_pow]; norm_num]; ring
  calc ‖(α ^ m)⁻¹ • (a - b) + ((α ^ m)⁻¹ - (β ^ m)⁻¹) • b‖
      ≤ ‖(α ^ m)⁻¹ • (a - b)‖ + ‖((α ^ m)⁻¹ - (β ^ m)⁻¹) • b‖ := norm_add_le _ _
    _ = (α ^ m)⁻¹ * d + |(α ^ m)⁻¹ - (β ^ m)⁻¹| * β := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hαm)]
    _ ≤ 2 ^ m / β ^ m * d + m * 6 ^ m * d / β ^ m := by gcongr
    _ = (2 ^ m + m * 6 ^ m) * d / β ^ m := by ring

end RieszKernel

/-! ## Kernels of Calderón type on the boundary -/

section BoundaryKernel

variable {m : ℕ} (D : SmoothDomain m)

variable {W V Y : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **A kernel of Calderón type on the boundary**: `K(x, ζ)` measurable in `ζ`, with
`‖K(x, ζ)‖ ≤ A ‖ζ − x‖^{1−m}` and the Hölder-type estimate
`‖K(x, ζ) − K(y, ζ)‖ ≤ A ‖x − y‖ ‖ζ − y‖^{−m}` for `2 ‖x − y‖ ≤ ‖ζ − y‖`.  The Cauchy kernel
`E(ζ − x) ν(ζ)` and its scalar part are of this type (`isBoundaryKernel_hypersurfaceCauchyKernel`,
`isBoundaryKernel_gaussKernel`). -/
structure IsBoundaryKernel (K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → W) (A : ℝ) :
    Prop where
  nonneg : 0 ≤ A
  aestronglyMeasurable : ∀ x, AEStronglyMeasurable (K x) D.surfaceMeasure
  norm_le : ∀ x ζ, ζ ≠ x → ‖K x ζ‖ ≤ A * ‖ζ - x‖ ^ (1 - (m : ℝ))
  norm_sub_le : ∀ x y ζ, 2 * ‖x - y‖ ≤ ‖ζ - y‖ →
    ‖K x ζ - K y ζ‖ ≤ A * ‖x - y‖ * ‖ζ - y‖ ^ (-(m : ℝ))

/-- The pairs `(x, η)`, `η ∈ ∂Ω`, with `‖ζ − η‖ ≤ 2 ‖ζ − x‖` for every `ζ ∈ ∂Ω`: `(ξ, ξ)` for
`ξ ∈ ∂Ω`, and `(x, x*)` for a nearest boundary point `x*` of `x`. -/
def boundaryPairs : Set (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
  {p | p.2 ∈ D.boundary ∧ ∀ ζ ∈ D.boundary, ‖ζ - p.2‖ ≤ 2 * ‖ζ - p.1‖}

/-- The subtracted integral `G(x, η) = ∫_{∂Ω} B(K(x, ζ)) (f(ζ) − f(η)) dσ(ζ)`. -/
def boundaryKernelDiff (B : W →L[ℝ] V →L[ℝ] Y)
    (K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → W) (f : EuclideanSpace ℝ (Fin m) → V)
    (x η : EuclideanSpace ℝ (Fin m)) : Y :=
  ∫ ζ, B (K x ζ) (f ζ - f η) ∂D.surfaceMeasure

variable {D}

/-- `(ξ, ξ)` is a boundary pair for `ξ ∈ ∂Ω`. -/
theorem mk_self_mem_boundaryPairs {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ D.boundary) :
    (ξ, ξ) ∈ boundaryPairs D :=
  ⟨hξ, fun ζ _ => by linarith [norm_nonneg (ζ - ξ)]⟩

/-- `(x, x*)` is a boundary pair for a nearest boundary point `x*`. -/
theorem mk_mem_boundaryPairs_of_infDist {x η : EuclideanSpace ℝ (Fin m)} (hη : η ∈ D.boundary)
    (hd : ∀ ζ ∈ D.boundary, ‖x - η‖ ≤ ‖x - ζ‖) : (x, η) ∈ boundaryPairs D := by
  refine ⟨hη, fun ζ hζ => ?_⟩
  have h1 := hd ζ hζ
  have h2 : ‖ζ - η‖ ≤ ‖ζ - x‖ + ‖x - η‖ := by
    rw [← sub_add_sub_cancel ζ x η]; exact norm_add_le _ _
  rw [norm_sub_rev x ζ] at h1
  dsimp only
  linarith

variable {K : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → W} {A : ℝ}
  {B : W →L[ℝ] V →L[ℝ] Y} {f : EuclideanSpace ℝ (Fin m) → V} {L ν : ℝ≥0}

/-- `‖ζ − x‖^{1−m} ≤ 2^{m−1} ‖ζ − η‖^{1−m}` when `‖ζ − η‖ ≤ 2 ‖ζ − x‖`, `ζ ≠ η`. -/
theorem rpow_one_sub_le_of_le_two_mul {m : ℕ} (hm : 1 ≤ m) {a b : ℝ} (ha : 0 < a)
    (hab : a ≤ 2 * b) : b ^ (1 - (m : ℝ)) ≤ 2 ^ ((m : ℝ) - 1) * a ^ (1 - (m : ℝ)) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 : b ^ (1 - (m : ℝ)) ≤ (a / 2) ^ (1 - (m : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  rw [Real.div_rpow ha.le (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
    neg_sub] at h1
  linarith [mul_comm (a ^ (1 - (m : ℝ))) (2 ^ ((m : ℝ) - 1))]

/-- The exponent of the Hölder estimates at `ν = 1`: `m − 1 − 1 = m − 2`. -/
private theorem sub_one_sub_coe_one (m : ℕ) : (m : ℝ) - 1 - ((1 : ℝ≥0) : ℝ) = (m : ℝ) - 2 := by
  push_cast; ring

/-- The pointwise bound of the subtracted integrand at a boundary pair, for a `ν`-Hölder density:
`‖B(K(x, ζ))(f(ζ) − f(η))‖ ≤ ‖B‖ A 2^{m−1} L ‖ζ − η‖^{ν+1−m}`. -/
theorem norm_kernel_apply_sub_le_of_holderOnWith (hm : 1 ≤ m) (hK : IsBoundaryKernel D K A)
    (hf : HolderOnWith L ν f D.boundary) {x η : EuclideanSpace ℝ (Fin m)}
    (hp : (x, η) ∈ boundaryPairs D)
    {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary) :
    ‖B (K x ζ) (f ζ - f η)‖ ≤
      ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L * ‖ζ - η‖ ^ (-((m : ℝ) - 1 - ν)) := by
  have hA := hK.nonneg
  rcases eq_or_ne ζ η with rfl | hζη
  · simp only [sub_self, map_zero, norm_zero]; positivity
  have hpos : 0 < ‖ζ - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hζη)
  have h2 := hp.2 ζ hζ
  have hζx : ζ ≠ x := by
    rintro rfl; simp only [sub_self, norm_zero, mul_zero] at h2; linarith
  have hK1 := hK.norm_le x ζ hζx
  have hr := rpow_one_sub_le_of_le_two_mul hm hpos h2
  have hfl : ‖f ζ - f η‖ ≤ L * ‖ζ - η‖ ^ (ν : ℝ) := by
    simpa [dist_eq_norm] using hf.dist_le hζ hp.1
  have hexp : ‖ζ - η‖ ^ (1 - (m : ℝ)) * ‖ζ - η‖ ^ (ν : ℝ) =
      ‖ζ - η‖ ^ (-((m : ℝ) - 1 - ν)) := by
    rw [← Real.rpow_add hpos]; ring_nf
  calc ‖B (K x ζ) (f ζ - f η)‖ ≤ ‖B‖ * ‖K x ζ‖ * ‖f ζ - f η‖ := B.le_opNorm₂ _ _
    _ ≤ ‖B‖ * (A * (2 ^ ((m : ℝ) - 1) * ‖ζ - η‖ ^ (1 - (m : ℝ)))) *
          (L * ‖ζ - η‖ ^ (ν : ℝ)) := by
        gcongr
        exact hK1.trans (mul_le_mul_of_nonneg_left hr hA)
    _ = ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L * (‖ζ - η‖ ^ (1 - (m : ℝ)) * ‖ζ - η‖ ^ (ν : ℝ)) := by
        ring
    _ = _ := by rw [hexp]

/-- The pointwise bound of the subtracted integrand at a boundary pair:
`‖B(K(x, ζ))(f(ζ) − f(η))‖ ≤ ‖B‖ A 2^{m−1} L ‖ζ − η‖^{2−m}`. -/
theorem norm_kernel_apply_sub_le (hm : 1 ≤ m) (hK : IsBoundaryKernel D K A)
    (hf : LipschitzOnWith L f D.boundary) {x η : EuclideanSpace ℝ (Fin m)}
    (hp : (x, η) ∈ boundaryPairs D)
    {ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ∈ D.boundary) :
    ‖B (K x ζ) (f ζ - f η)‖ ≤
      ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L * ‖ζ - η‖ ^ (-((m : ℝ) - 2)) := by
  simpa only [sub_one_sub_coe_one] using
    norm_kernel_apply_sub_le_of_holderOnWith hm hK (holderOnWith_one.2 hf) (B := B) hp hζ

/-- The subtracted integrand is integrable at a boundary pair, for a `ν`-Hölder density,
`0 < ν ≤ 1`. -/
theorem integrable_kernel_apply_sub_of_holderOnWith (hm : 2 ≤ m) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hK : IsBoundaryKernel D K A) (hf : HolderOnWith L ν f D.boundary)
    {x η : EuclideanSpace ℝ (Fin m)} (hp : (x, η) ∈ boundaryPairs D) :
    Integrable (fun ζ => B (K x ζ) (f ζ - f η)) D.surfaceMeasure := by
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) ≤ 1 := hν1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C, -, hC⟩ := D.exists_integral_rpow_neg_le (by omega) (α := (m : ℝ) - 1 - ν)
    (by linarith) (by linarith)
  refine Integrable.mono' ((hC η).1.const_mul (‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L)) ?_ ?_
  · exact B.aestronglyMeasurable_comp₂ (hK.aestronglyMeasurable x)
      (SmoothDomain.aestronglyMeasurable_of_continuousOn
        ((hf.continuousOn hν).sub continuousOn_const))
  · filter_upwards [D.ae_mem_boundary] with ζ hζ
    exact norm_kernel_apply_sub_le_of_holderOnWith (by omega) hK hf hp hζ

/-- The subtracted integrand is integrable at a boundary pair. -/
theorem integrable_kernel_apply_sub (hm : 2 ≤ m) (hK : IsBoundaryKernel D K A)
    (hf : LipschitzOnWith L f D.boundary) {x η : EuclideanSpace ℝ (Fin m)}
    (hp : (x, η) ∈ boundaryPairs D) :
    Integrable (fun ζ => B (K x ζ) (f ζ - f η)) D.surfaceMeasure :=
  integrable_kernel_apply_sub_of_holderOnWith hm one_pos le_rfl hK (holderOnWith_one.2 hf) hp

/-- **The subtracted integral is bounded** at boundary pairs, for a `ν`-Hölder density:
`‖G(x, η)‖ ≤ ‖B‖ A 2^{m−1} L C`, `C` a bound for `∫ ‖ζ − x‖^{ν+1−m} dσ(ζ)`. -/
theorem norm_boundaryKernelDiff_le_of_holderOnWith (hm : 2 ≤ m) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hK : IsBoundaryKernel D K A) (hf : HolderOnWith L ν f D.boundary) {C : ℝ}
    (hC : ∀ x, ∫ ζ, ‖ζ - x‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure ≤ C)
    {x η : EuclideanSpace ℝ (Fin m)} (hp : (x, η) ∈ boundaryPairs D) :
    ‖boundaryKernelDiff D B K f x η‖ ≤ ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L * C := by
  have hA := hK.nonneg
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) ≤ 1 := hν1
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨C', -, hC'⟩ := D.exists_integral_rpow_neg_le (by omega) (α := (m : ℝ) - 1 - ν)
    (by linarith) (by linarith)
  refine (norm_integral_le_of_norm_le ((hC' η).1.const_mul (‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L))
    ?_).trans ?_
  · filter_upwards [D.ae_mem_boundary] with ζ hζ
    exact norm_kernel_apply_sub_le_of_holderOnWith (by omega) hK hf hp hζ
  · rw [integral_const_mul]
    gcongr
    exact hC η

/-- **The subtracted integral is bounded** at boundary pairs:
`‖G(x, η)‖ ≤ ‖B‖ A 2^{m−1} L C`, `C` a bound for `∫ ‖ζ − x‖^{2−m} dσ(ζ)`. -/
theorem norm_boundaryKernelDiff_le (hm : 2 ≤ m) (hK : IsBoundaryKernel D K A)
    (hf : LipschitzOnWith L f D.boundary) {C : ℝ}
    (hC : ∀ x, ∫ ζ, ‖ζ - x‖ ^ (-((m : ℝ) - 2)) ∂D.surfaceMeasure ≤ C)
    {x η : EuclideanSpace ℝ (Fin m)} (hp : (x, η) ∈ boundaryPairs D) :
    ‖boundaryKernelDiff D B K f x η‖ ≤ ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L * C :=
  norm_boundaryKernelDiff_le_of_holderOnWith hm one_pos le_rfl hK (holderOnWith_one.2 hf)
    (by simpa only [sub_one_sub_coe_one] using hC) hp

/-- `t (1 + log (1/(4t))) → 0` as `t → 0`. -/
theorem tendsto_mul_one_add_log_one_div :
    Tendsto (fun t : ℝ => t * (1 + Real.log (1 / (4 * t)))) (𝓝 0) (𝓝 0) := by
  have h : (fun t : ℝ => t * (1 + Real.log (1 / (4 * t)))) =
      fun t => t - t * Real.log t - t * Real.log 4 := by
    funext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · rw [one_div, Real.log_inv, Real.log_mul (by norm_num) ht]; ring
  rw [h]
  have hc : Continuous fun t : ℝ => t - t * Real.log t - t * Real.log 4 :=
    (continuous_id.sub Real.continuous_mul_log).sub (continuous_id.mul continuous_const)
  simpa using hc.tendsto 0

/-- `t^ν (1 + log (1/(4t))) → 0` as `t → 0`, `t ≥ 0`, `ν > 0`. -/
theorem tendsto_rpow_mul_one_add_log_one_div {ν : ℝ} (hν : 0 < ν) :
    Tendsto (fun t : ℝ => t ^ ν * (1 + Real.log (1 / (4 * t)))) (𝓝[≥] 0) (𝓝 0) := by
  have hI : Ici (0 : ℝ) = Ioi 0 ∪ {0} := by
    ext t; simp [le_iff_lt_or_eq, eq_comm]
  rw [hI, nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have h1 := tendsto_log_mul_rpow_nhdsGT_zero hν
    have h2 : Tendsto (fun t : ℝ => t ^ ν) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hν.ne'] using
        ((Real.continuous_rpow_const hν.le).tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 := (h2.mul_const (1 - Real.log 4)).sub h1
    rw [zero_mul, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ne_of_gt ht
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) ht']; ring
  · rw [tendsto_pure_left]
    intro s hs
    simpa [Real.zero_rpow hν.ne'] using mem_of_mem_nhds hs

/-- **Continuity of the subtracted integral at the diagonal**, for a `ν`-Hölder density,
`0 < ν ≤ 1`: for `ξ ∈ ∂Ω`, `G(x, η) → G(ξ, ξ)` as `(x, η) → (ξ, ξ)` through boundary pairs.  The
integral is split at the ball `B(ξ, 4t)`, `t = ‖x − ξ‖ + ‖η − ξ‖`: inside both integrands are
`O(‖ζ − ·‖^{ν+1−m})`, giving `O(t^ν)`; outside the kernel estimate gives
`O(t^ν ‖ζ − ξ‖^{1−m})` (through `t ‖ζ − ξ‖^{ν−1} ≤ t^ν`), giving `O(t^ν (1 + log (1/t)))`. -/
theorem tendsto_boundaryKernelDiff_of_holderOnWith (hm : 2 ≤ m) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hK : IsBoundaryKernel D K A) (hf : HolderOnWith L ν f D.boundary)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      boundaryKernelDiff D B K f p.1 p.2) (𝓝[boundaryPairs D] (ξ, ξ))
      (𝓝 (boundaryKernelDiff D B K f ξ ξ)) := by
  have hA := hK.nonneg
  have hm0 : 0 < m := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) ≤ 1 := hν1
  obtain ⟨C₁, hC₁0, hC₁⟩ := D.exists_setIntegral_ball_rpow_neg_le hm0 (α := (m : ℝ) - 1 - ν)
    (by linarith) (by linarith)
  obtain ⟨C₂, hC₂0, hC₂⟩ := D.exists_setIntegral_compl_ball_rpow_one_sub_le hm0
  set c₁ := ‖B‖ * A * 2 ^ ((m : ℝ) - 1) * L
  set c₂ := ‖B‖ * A * L * (1 + 2 ^ ((m : ℝ) - 1))
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  set φ : ℝ → ℝ := fun t => c₁ * C₁ * ((5 * t) ^ (ν : ℝ) + (4 * t) ^ (ν : ℝ)) +
    c₂ * C₂ * (t ^ (ν : ℝ) * (1 + Real.log (1 / (4 * t))))
  have hexp1 : (m : ℝ) - 1 - ((m : ℝ) - 1 - ν) = ν := by ring
  -- the main estimate
  have hmain : ∀ x η, (x, η) ∈ boundaryPairs D → 0 < ‖x - ξ‖ + ‖η - ξ‖ →
      ‖x - ξ‖ + ‖η - ξ‖ ≤ 1 / 4 →
      ‖boundaryKernelDiff D B K f x η - boundaryKernelDiff D B K f ξ ξ‖ ≤
        φ (‖x - ξ‖ + ‖η - ξ‖) := by
    intro x η hp ht ht4
    set t := ‖x - ξ‖ + ‖η - ξ‖
    have hxt : ‖x - ξ‖ ≤ t := le_add_of_nonneg_right (norm_nonneg _)
    have hηt : ‖η - ξ‖ ≤ t := le_add_of_nonneg_left (norm_nonneg _)
    set R := 4 * t
    have hR : 0 < R := by positivity
    have hR1 : R ≤ 1 := by linarith
    set F₁ := fun ζ => B (K x ζ) (f ζ - f η)
    set F₀ := fun ζ => B (K ξ ζ) (f ζ - f ξ)
    have hF₁ : Integrable F₁ D.surfaceMeasure :=
      integrable_kernel_apply_sub_of_holderOnWith hm hν hν1 hK hf hp
    have hF₀ : Integrable F₀ D.surfaceMeasure :=
      integrable_kernel_apply_sub_of_holderOnWith hm hν hν1 hK hf (mk_self_mem_boundaryPairs hξ)
    have hsplit : boundaryKernelDiff D B K f x η - boundaryKernelDiff D B K f ξ ξ =
        (∫ ζ in ball ξ R, (F₁ ζ - F₀ ζ) ∂D.surfaceMeasure) +
          ∫ ζ in (ball ξ R)ᶜ, (F₁ ζ - F₀ ζ) ∂D.surfaceMeasure := by
      rw [integral_add_compl (f := fun ζ => F₁ ζ - F₀ ζ) measurableSet_ball (hF₁.sub hF₀),
        integral_sub hF₁ hF₀]
      rfl
    rw [hsplit]
    -- inside the ball
    set g₁ := fun ζ : EuclideanSpace ℝ (Fin m) => c₁ * ‖ζ - η‖ ^ (-((m : ℝ) - 1 - ν))
    set g₂ := fun ζ : EuclideanSpace ℝ (Fin m) => c₁ * ‖ζ - ξ‖ ^ (-((m : ℝ) - 1 - ν))
    have hsub : ball ξ R ⊆ ball η (5 * t) := by
      intro ζ hζ
      rw [mem_ball, dist_eq_norm] at hζ ⊢
      calc ‖ζ - η‖ ≤ ‖ζ - ξ‖ + ‖η - ξ‖ := by
            rw [← sub_sub_sub_cancel_right ζ η ξ]; exact norm_sub_le _ _
        _ < 5 * t := by linarith
    have hg₁ : IntegrableOn g₁ (ball ξ R) D.surfaceMeasure :=
      ((hC₁ η (5 * t) (by positivity)).1.mono_set hsub).const_mul c₁
    have hg₂ : IntegrableOn g₂ (ball ξ R) D.surfaceMeasure :=
      (hC₁ ξ R hR).1.const_mul c₁
    have hin : ‖∫ ζ in ball ξ R, (F₁ ζ - F₀ ζ) ∂D.surfaceMeasure‖ ≤
        c₁ * C₁ * ((5 * t) ^ (ν : ℝ) + (4 * t) ^ (ν : ℝ)) := by
      refine (norm_integral_le_of_norm_le (hg₁.add hg₂) ?_).trans ?_
      · refine (ae_restrict_of_ae D.ae_mem_boundary).mono fun ζ hζ => ?_
        exact (norm_sub_le _ _).trans (add_le_add
          (norm_kernel_apply_sub_le_of_holderOnWith (by omega) hK hf hp hζ)
          (norm_kernel_apply_sub_le_of_holderOnWith (by omega) hK hf
            (mk_self_mem_boundaryPairs hξ) hζ))
      · simp only [Pi.add_apply]
        rw [integral_add hg₁ hg₂, integral_const_mul, integral_const_mul]
        have h1 : ∫ ζ in ball ξ R, ‖ζ - η‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure ≤
            C₁ * (5 * t) ^ (ν : ℝ) := by
          refine (setIntegral_mono_set (hC₁ η (5 * t) (by positivity)).1
            (Eventually.of_forall fun ζ => by positivity) (Eventually.of_forall hsub)).trans ?_
          have := (hC₁ η (5 * t) (by positivity)).2
          rwa [hexp1] at this
        have h2 : ∫ ζ in ball ξ R, ‖ζ - ξ‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure ≤
            C₁ * (4 * t) ^ (ν : ℝ) := by
          have := (hC₁ ξ R hR).2
          rwa [hexp1] at this
        calc c₁ * ∫ ζ in ball ξ R, ‖ζ - η‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure +
              c₁ * ∫ ζ in ball ξ R, ‖ζ - ξ‖ ^ (-((m : ℝ) - 1 - ν)) ∂D.surfaceMeasure
            ≤ c₁ * (C₁ * (5 * t) ^ (ν : ℝ)) + c₁ * (C₁ * (4 * t) ^ (ν : ℝ)) := by gcongr
          _ = c₁ * C₁ * ((5 * t) ^ (ν : ℝ) + (4 * t) ^ (ν : ℝ)) := by ring
    -- outside the ball
    have hout : ‖∫ ζ in (ball ξ R)ᶜ, (F₁ ζ - F₀ ζ) ∂D.surfaceMeasure‖ ≤
        c₂ * C₂ * (t ^ (ν : ℝ) * (1 + Real.log (1 / (4 * t)))) := by
      have hI := hC₂ ξ R hR hR1
      refine (norm_integral_le_of_norm_le (hI.1.const_mul (c₂ * t ^ (ν : ℝ))) ?_).trans ?_
      · refine ((ae_restrict_mem measurableSet_ball.compl).and
          (ae_restrict_of_ae D.ae_mem_boundary)).mono fun ζ ⟨hζR, hζ⟩ => ?_
        have hζR' : R ≤ ‖ζ - ξ‖ := by simpa [mem_ball, dist_eq_norm] using hζR
        have hpos : 0 < ‖ζ - ξ‖ := hR.trans_le hζR'
        have hdecomp : F₁ ζ - F₀ ζ =
            B (K x ζ - K ξ ζ) (f ζ - f ξ) + B (K x ζ) (f ξ - f η) := by
          simp only [F₁, F₀, map_sub, sub_apply]; abel
        rw [hdecomp]
        have hfl1 : ‖f ζ - f ξ‖ ≤ L * ‖ζ - ξ‖ ^ (ν : ℝ) := by
          simpa [dist_eq_norm] using hf.dist_le hζ hξ
        have hfl2 : ‖f ξ - f η‖ ≤ L * t ^ (ν : ℝ) := by
          have := hf.dist_le hξ hp.1
          rw [dist_eq_norm, dist_eq_norm, norm_sub_rev ξ η] at this
          exact this.trans (by gcongr)
        have hK2 := hK.norm_sub_le x ξ ζ (by linarith)
        have hζx2 : ‖ζ - ξ‖ ≤ 2 * ‖ζ - x‖ := by
          have : ‖ζ - ξ‖ ≤ ‖ζ - x‖ + ‖x - ξ‖ := by
            rw [← sub_add_sub_cancel ζ x ξ]; exact norm_add_le _ _
          linarith
        have hζx : ζ ≠ x := by
          rintro rfl; simp only [sub_self, norm_zero, mul_zero] at hζx2; linarith
        have hK1 := hK.norm_le x ζ hζx
        have hr := rpow_one_sub_le_of_le_two_mul (m := m) (by omega) hpos hζx2
        have hexp : ‖ζ - ξ‖ ^ (-(m : ℝ)) * ‖ζ - ξ‖ ^ (ν : ℝ) =
            ‖ζ - ξ‖ ^ ((ν : ℝ) - 1) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) := by
          rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]; ring_nf
        have htν : t * ‖ζ - ξ‖ ^ ((ν : ℝ) - 1) ≤ t ^ (ν : ℝ) := by
          have h1 : ‖ζ - ξ‖ ^ ((ν : ℝ) - 1) ≤ t ^ ((ν : ℝ) - 1) :=
            Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
          have h2 : t * t ^ ((ν : ℝ) - 1) = t ^ (ν : ℝ) := by
            rw [← Real.rpow_one_add' ht.le (by linarith)]; ring_nf
          calc t * ‖ζ - ξ‖ ^ ((ν : ℝ) - 1) ≤ t * t ^ ((ν : ℝ) - 1) := by gcongr
            _ = _ := h2
        calc ‖B (K x ζ - K ξ ζ) (f ζ - f ξ) + B (K x ζ) (f ξ - f η)‖
            ≤ ‖B‖ * ‖K x ζ - K ξ ζ‖ * ‖f ζ - f ξ‖ + ‖B‖ * ‖K x ζ‖ * ‖f ξ - f η‖ :=
              (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
          _ ≤ ‖B‖ * (A * t * ‖ζ - ξ‖ ^ (-(m : ℝ))) * (L * ‖ζ - ξ‖ ^ (ν : ℝ)) +
                ‖B‖ * (A * (2 ^ ((m : ℝ) - 1) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)))) *
                  (L * t ^ (ν : ℝ)) := by
              gcongr
              · exact hK2.trans (by gcongr)
              · exact hK1.trans (mul_le_mul_of_nonneg_left hr hA)
          _ = ‖B‖ * A * L * (t * (‖ζ - ξ‖ ^ (-(m : ℝ)) * ‖ζ - ξ‖ ^ (ν : ℝ))) +
                ‖B‖ * A * L * t ^ (ν : ℝ) * 2 ^ ((m : ℝ) - 1) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) := by
              ring
          _ = ‖B‖ * A * L * (t * ‖ζ - ξ‖ ^ ((ν : ℝ) - 1)) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) +
                ‖B‖ * A * L * t ^ (ν : ℝ) * 2 ^ ((m : ℝ) - 1) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) := by
              rw [hexp]; ring
          _ ≤ ‖B‖ * A * L * t ^ (ν : ℝ) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) +
                ‖B‖ * A * L * t ^ (ν : ℝ) * 2 ^ ((m : ℝ) - 1) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) := by
              gcongr
          _ = c₂ * t ^ (ν : ℝ) * ‖ζ - ξ‖ ^ (1 - (m : ℝ)) := by ring
      · rw [integral_const_mul]
        calc c₂ * t ^ (ν : ℝ) * ∫ ζ in (ball ξ R)ᶜ, ‖ζ - ξ‖ ^ (1 - (m : ℝ)) ∂D.surfaceMeasure
            ≤ c₂ * t ^ (ν : ℝ) * (C₂ * (1 + Real.log (1 / R))) := by gcongr; exact hI.2
          _ = c₂ * C₂ * (t ^ (ν : ℝ) * (1 + Real.log (1 / (4 * t)))) := by ring
    calc _ ≤ ‖∫ ζ in ball ξ R, (F₁ ζ - F₀ ζ) ∂D.surfaceMeasure‖ +
          ‖∫ ζ in (ball ξ R)ᶜ, (F₁ ζ - F₀ ζ) ∂D.surfaceMeasure‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hin hout
  -- the squeeze
  have hz : (0 : ℝ) ^ (ν : ℝ) = 0 := Real.zero_rpow hν'.ne'
  have hφ0 : φ 0 = 0 := by simp [φ, hz]
  have hφc : Tendsto φ (𝓝[≥] 0) (𝓝 0) := by
    have hp1 : Tendsto (fun t : ℝ => (5 * t) ^ (ν : ℝ) + (4 * t) ^ (ν : ℝ)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun t : ℝ => (5 * t) ^ (ν : ℝ) + (4 * t) ^ (ν : ℝ) :=
        ((Real.continuous_rpow_const hν'.le).comp (continuous_const.mul continuous_id)).add
          ((Real.continuous_rpow_const hν'.le).comp (continuous_const.mul continuous_id))
      simpa [hz] using hc.tendsto 0
    have := ((tendsto_const_nhds (x := c₁ * C₁)).mul (hp1.mono_left nhdsWithin_le_nhds)).add
      ((tendsto_const_nhds (x := c₂ * C₂)).mul (tendsto_rpow_mul_one_add_log_one_div hν'))
    simpa only [mul_zero, add_zero] using this
  set τ := fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
    ‖p.1 - ξ‖ + ‖p.2 - ξ‖
  have hτ : Continuous τ := by fun_prop
  have hτ0 : τ (ξ, ξ) = 0 := by simp [τ]
  have hτlim : Tendsto τ (𝓝 (ξ, ξ)) (𝓝 0) := hτ0 ▸ hτ.tendsto _
  have hτlim' : Tendsto τ (𝓝 (ξ, ξ)) (𝓝[≥] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτlim, Eventually.of_forall fun p =>
      add_nonneg (norm_nonneg _) (norm_nonneg _)⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_nhdsWithin_of_tendsto_nhds (hφc.comp hτlim'))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (hτlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)))] with p hp hpτ
  rcases (add_nonneg (norm_nonneg (p.1 - ξ)) (norm_nonneg (p.2 - ξ))).eq_or_lt with h0 | h0
  · have h12 := (add_eq_zero_iff_of_nonneg (norm_nonneg _) (norm_nonneg _)).1 h0.symm
    have h1 : p.1 = ξ := sub_eq_zero.1 (norm_eq_zero.1 h12.1)
    have h2 : p.2 = ξ := sub_eq_zero.1 (norm_eq_zero.1 h12.2)
    simp only [Function.comp_apply, τ, h1, h2, sub_self, norm_zero, add_zero, hφ0, le_refl]
  · exact hmain p.1 p.2 hp h0 hpτ.le

/-- **Continuity of the subtracted integral at the diagonal**: for `ξ ∈ ∂Ω`,
`G(x, η) → G(ξ, ξ)` as `(x, η) → (ξ, ξ)` through boundary pairs (the Lipschitz case `ν = 1` of
`tendsto_boundaryKernelDiff_of_holderOnWith`). -/
theorem tendsto_boundaryKernelDiff (hm : 2 ≤ m) (hK : IsBoundaryKernel D K A)
    (hf : LipschitzOnWith L f D.boundary) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m) =>
      boundaryKernelDiff D B K f p.1 p.2) (𝓝[boundaryPairs D] (ξ, ξ))
      (𝓝 (boundaryKernelDiff D B K f ξ ξ)) :=
  tendsto_boundaryKernelDiff_of_holderOnWith hm one_pos le_rfl hK (holderOnWith_one.2 hf) hξ

/-- The set `{ζ : ε < ‖ζ − ξ‖}` is measurable. -/
theorem measurableSet_lt_norm_sub (ξ : EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    MeasurableSet {ζ : EuclideanSpace ℝ (Fin m) | ε < ‖ζ - ξ‖} :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet

/-- **Truncations of an integrable function converge**: `∫_{‖ζ − ξ‖ > ε} g dσ → ∫ g dσ` as
`ε → 0+` (`m ≥ 2`: points are `σ`-null). -/
theorem tendsto_setIntegral_lt_norm_sub (hm : 2 ≤ m) {g : EuclideanSpace ℝ (Fin m) → Y}
    (hg : Integrable g D.surfaceMeasure) (ξ : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun ε => ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, g ζ ∂D.surfaceMeasure) (𝓝[>] 0)
      (𝓝 (∫ ζ, g ζ ∂D.surfaceMeasure)) := by
  simp_rw [← integral_indicator (measurableSet_lt_norm_sub ξ _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun ζ => ‖g ζ‖)
    (Eventually.of_forall fun ε => hg.aestronglyMeasurable.indicator
      (measurableSet_lt_norm_sub ξ ε))
    (Eventually.of_forall fun ε => Eventually.of_forall fun ζ => norm_indicator_le_norm_self _ _)
    hg.norm ?_
  have hae : ∀ᵐ ζ ∂D.surfaceMeasure, ζ ≠ ξ :=
    measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hm ξ)
  filter_upwards [hae] with ζ hζ
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 hζ)))]
    with ε hε
  exact (indicator_of_mem (s := {ζ | ε < ‖ζ - ξ‖}) hε g).symm

/-- **The truncated subtracted integrals converge**, for a `ν`-Hölder density, `0 < ν ≤ 1`: for
`ξ ∈ ∂Ω`, `∫_{‖ζ − ξ‖ > ε} B(K(ξ, ζ))(f(ζ) − f(ξ)) dσ → G(ξ, ξ)` as `ε → 0+`. -/
theorem tendsto_setIntegral_kernel_apply_sub_of_holderOnWith (hm : 2 ≤ m) (hν : 0 < ν)
    (hν1 : ν ≤ 1) (hK : IsBoundaryKernel D K A) (hf : HolderOnWith L ν f D.boundary)
    {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ζ - f ξ) ∂D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 (boundaryKernelDiff D B K f ξ ξ)) :=
  tendsto_setIntegral_lt_norm_sub hm
    (integrable_kernel_apply_sub_of_holderOnWith hm hν hν1 hK hf (B := B)
      (mk_self_mem_boundaryPairs hξ)) ξ

/-- **The truncated subtracted integrals converge**: for `ξ ∈ ∂Ω`,
`∫_{‖ζ − ξ‖ > ε} B(K(ξ, ζ))(f(ζ) − f(ξ)) dσ → G(ξ, ξ)` as `ε → 0+`. -/
theorem tendsto_setIntegral_kernel_apply_sub (hm : 2 ≤ m) (hK : IsBoundaryKernel D K A)
    (hf : LipschitzOnWith L f D.boundary) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ζ - f ξ) ∂D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 (boundaryKernelDiff D B K f ξ ξ)) :=
  tendsto_setIntegral_kernel_apply_sub_of_holderOnWith hm one_pos le_rfl hK
    (holderOnWith_one.2 hf) hξ

omit [NormedSpace ℝ W] in
/-- A kernel of Calderón type is integrable on `{‖ζ − ξ‖ > ε}`, `ε > 0`. -/
theorem integrableOn_lt_norm_sub (hm : 1 ≤ m) (hK : IsBoundaryKernel D K A)
    (ξ : EuclideanSpace ℝ (Fin m)) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (K ξ) {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure := by
  refine Integrable.mono' (integrable_const (A * ε ^ (1 - (m : ℝ))))
    (hK.aestronglyMeasurable ξ).restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt_norm_sub ξ ε)] with ζ hζ
  have hζ' : ε < ‖ζ - ξ‖ := hζ
  have hne : ζ ≠ ξ := fun h => by rw [h, sub_self, norm_zero] at hζ'; linarith
  refine (hK.norm_le ξ ζ hne).trans (mul_le_mul_of_nonneg_left ?_ hK.nonneg)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact Real.rpow_le_rpow_of_nonpos hε hζ'.le (by linarith)

/-- **Splitting off the constant**, for a `ν`-Hölder density, `0 < ν ≤ 1`:
`∫_{‖ζ − ξ‖ > ε} B(K)(f) = ∫_{‖ζ − ξ‖ > ε} B(K)(f − f(ξ)) + B(∫_{‖ζ − ξ‖ > ε} K)(f(ξ))`. -/
theorem setIntegral_kernel_apply_eq_of_holderOnWith [CompleteSpace W] [CompleteSpace Y]
    (hm : 2 ≤ m) (hν : 0 < ν) (hν1 : ν ≤ 1) (hK : IsBoundaryKernel D K A)
    (hf : HolderOnWith L ν f D.boundary) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ D.boundary) {ε : ℝ} (hε : 0 < ε) :
    ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ζ) ∂D.surfaceMeasure =
      (∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ζ - f ξ) ∂D.surfaceMeasure) +
        B (∫ ζ in {ζ | ε < ‖ζ - ξ‖}, K ξ ζ ∂D.surfaceMeasure) (f ξ) := by
  have h1 := (integrable_kernel_apply_sub_of_holderOnWith hm hν hν1 hK hf (B := B)
    (mk_self_mem_boundaryPairs hξ)).integrableOn (s := {ζ | ε < ‖ζ - ξ‖})
  have h2 : IntegrableOn (fun ζ => B (K ξ ζ) (f ξ)) {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure :=
    (B.flip (f ξ)).integrable_comp (integrableOn_lt_norm_sub (by omega) hK ξ hε)
  have h3 : B (∫ ζ in {ζ | ε < ‖ζ - ξ‖}, K ξ ζ ∂D.surfaceMeasure) (f ξ) =
      ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ξ) ∂D.surfaceMeasure :=
    ((B.flip (f ξ)).integral_comp_comm (integrableOn_lt_norm_sub (by omega) hK ξ hε)).symm
  rw [h3, ← integral_add h1 h2]
  refine setIntegral_congr_fun (measurableSet_lt_norm_sub ξ ε) fun ζ _ => ?_
  simp [map_sub]

/-- **Splitting off the constant**: `∫_{‖ζ − ξ‖ > ε} B(K)(f) = ∫_{‖ζ − ξ‖ > ε} B(K)(f − f(ξ)) +
B(∫_{‖ζ − ξ‖ > ε} K)(f(ξ))`. -/
theorem setIntegral_kernel_apply_eq [CompleteSpace W] [CompleteSpace Y] (hm : 2 ≤ m)
    (hK : IsBoundaryKernel D K A)
    (hf : LipschitzOnWith L f D.boundary) {ξ : EuclideanSpace ℝ (Fin m)}
    (hξ : ξ ∈ D.boundary) {ε : ℝ} (hε : 0 < ε) :
    ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ζ) ∂D.surfaceMeasure =
      (∫ ζ in {ζ | ε < ‖ζ - ξ‖}, B (K ξ ζ) (f ζ - f ξ) ∂D.surfaceMeasure) +
        B (∫ ζ in {ζ | ε < ‖ζ - ξ‖}, K ξ ζ ∂D.surfaceMeasure) (f ξ) :=
  setIntegral_kernel_apply_eq_of_holderOnWith hm one_pos le_rfl hK (holderOnWith_one.2 hf) hξ hε

end BoundaryKernel

/-! ## The Cauchy kernel is of Calderón type -/

section CauchyKernelEstimates

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- **The fundamental solution through the kernel `z/‖z‖^{n+1}`**:
`E(z) = −σ(Sⁿ)⁻¹ z/‖z‖^{n+1}` in coordinates, `z` read in `EuclideanSpace`. -/
theorem coord_fundamentalSolution_euclideanSpaceEquiv (z : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1)
        (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) z)) =
      (-((sphereMeasure (n + 1)).real univ)⁻¹) • cliffordVectorCoord (n + 1)
        (euclideanSpaceEquiv (n + 1) ((‖z‖ ^ (n + 1))⁻¹ • z)) := by
  have hN : euclideanNormSq (euclideanSpaceEquiv (n + 1) z) = ‖z‖ ^ 2 := by
    rw [← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  have hpow : (‖z‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = (‖z‖ ^ (n + 1))⁻¹ := by
    rw [← Real.rpow_natCast_mul (norm_nonneg z), show ((2 : ℕ) : ℝ) * (-((n + 1 : ℕ) : ℝ) / 2) =
      -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
  rw [fundamentalSolution, cauchyKernel_eq_smul_ι, hN, hpow, map_smul, map_smul, map_smul,
    cliffordVectorCoord_apply]
  simp only [map_smul]

/-- The constant of the fundamental solution: `‖E(z)‖ ≤ c_E ‖z‖/‖z‖^{n+1}` in coordinates. -/
def fundamentalSolutionConst (n : ℕ) : ℝ :=
  ((sphereMeasure (n + 1)).real univ)⁻¹ * ‖cliffordVectorCoord (n + 1)‖ *
    ‖(euclideanSpaceEquiv (n + 1) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanPoint (n + 1))‖

/-- `c_E ≥ 0`. -/
theorem fundamentalSolutionConst_nonneg (n : ℕ) : 0 ≤ fundamentalSolutionConst n := by
  unfold fundamentalSolutionConst
  have := sphereMeasure_real_univ_pos (n := n + 1) (Nat.succ_pos n)
  positivity

/-- `‖E(a) − E(b)‖ ≤ c_E ‖a/‖a‖^{n+1} − b/‖b‖^{n+1}‖`, and `‖E(z)‖ ≤ c_E ‖z‖/‖z‖^{n+1}`. -/
theorem norm_coord_fundamentalSolution_sub_le (a b : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖euclideanCliffordCoordinateEquiv (n + 1)
        (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) a)) -
      euclideanCliffordCoordinateEquiv (n + 1)
        (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) b))‖ ≤
      fundamentalSolutionConst n * ‖(‖a‖ ^ (n + 1))⁻¹ • a - (‖b‖ ^ (n + 1))⁻¹ • b‖ := by
  have hσ := sphereMeasure_real_univ_pos (n := n + 1) (Nat.succ_pos n)
  rw [coord_fundamentalSolution_euclideanSpaceEquiv, coord_fundamentalSolution_euclideanSpaceEquiv,
    ← smul_sub, ← map_sub, ← map_sub, norm_smul, norm_neg, norm_inv, Real.norm_eq_abs,
    abs_of_pos hσ, fundamentalSolutionConst, mul_assoc, mul_assoc]
  gcongr
  refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
  gcongr
  exact (euclideanSpaceEquiv (n + 1) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanPoint (n + 1)).le_opNorm _

/-- `‖E(z)‖ ≤ c_E ‖z‖/‖z‖^{n+1}` in coordinates. -/
theorem norm_coord_fundamentalSolution_le (z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖euclideanCliffordCoordinateEquiv (n + 1)
        (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) z))‖ ≤
      fundamentalSolutionConst n * (‖z‖ / ‖z‖ ^ (n + 1)) := by
  have h := norm_coord_fundamentalSolution_sub_le z 0
  simp only [map_zero, norm_zero, smul_zero, sub_zero] at h
  have h0 : fundamentalSolution (n + 1) 0 = 0 := by
    simp [fundamentalSolution, cauchyKernel_eq_smul_ι]
  rw [h0, map_zero, sub_zero, norm_inv_norm_pow_smul] at h
  exact h

/-- The Clifford normal in coordinates is bounded: `‖ν(ζ)‖ ≤ c_ν`. -/
def normalCoordConst (n : ℕ) : ℝ :=
  ‖cliffordVectorCoord (n + 1)‖ *
    ‖(euclideanSpaceEquiv (n + 1) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanPoint (n + 1))‖

/-- `‖ν(ζ)‖ ≤ c_ν` in coordinates. -/
theorem norm_cliffordVectorCoord_normal_le (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖cliffordVectorCoord (n + 1) (euclideanSpaceEquiv (n + 1) (D.normal ζ))‖ ≤
      normalCoordConst n := by
  refine ((cliffordVectorCoord (n + 1)).le_opNorm _).trans ?_
  rw [normalCoordConst]
  gcongr
  refine ((euclideanSpaceEquiv (n + 1) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanPoint (n + 1)).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (D.norm_normal_le ζ)

/-- The constant of the Cauchy kernel as a kernel of Calderón type. -/
def cauchyKernelConst (n : ℕ) : ℝ :=
  ‖cliffordMulCoord (n + 1)‖ * fundamentalSolutionConst n * normalCoordConst n *
    (2 ^ (n + 1) + (n + 1 : ℕ) * 6 ^ (n + 1))

/-- The Calderón constant of the Cauchy kernel is nonnegative. -/
theorem cauchyKernelConst_nonneg (n : ℕ) : 0 ≤ cauchyKernelConst n := by
  unfold cauchyKernelConst normalCoordConst
  have := fundamentalSolutionConst_nonneg n
  positivity

/-- `‖z‖/‖z‖^m = ‖z‖^{1−m}` and `1/‖z‖^m = ‖z‖^{−m}` for `z ≠ 0`. -/
theorem norm_div_norm_pow_eq_rpow {X : Type*} [NormedAddCommGroup X] (k : ℕ) {z : X}
    (hz : z ≠ 0) : ‖z‖ / ‖z‖ ^ k = ‖z‖ ^ (1 - (k : ℝ)) := by
  rw [Real.rpow_sub (norm_pos_iff.2 hz), Real.rpow_one, Real.rpow_natCast]

/-- `(‖z‖^k)⁻¹ = ‖z‖^{−k}`. -/
theorem inv_norm_pow_eq_rpow {X : Type*} [NormedAddCommGroup X] (k : ℕ) (z : X) :
    (‖z‖ ^ k)⁻¹ = ‖z‖ ^ (-(k : ℝ)) := by
  rw [Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]

/-- The Cauchy kernel is measurable in `ζ`. -/
theorem aestronglyMeasurable_hypersurfaceCauchyKernel (x : EuclideanPoint (n + 1))
    (μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :
    AEStronglyMeasurable (hypersurfaceCauchyKernel D x) μ := by
  unfold hypersurfaceCauchyKernel
  have hν : Measurable D.normal :=
    (D.continuous_gradient.measurable.norm.inv).smul D.continuous_gradient.measurable
  have h1 : Measurable fun ζ : EuclideanSpace ℝ (Fin (n + 1)) =>
      euclideanCliffordCoordinateEquiv (n + 1)
        (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ - x)) :=
    measurable_cliffordCoordinates_fundamentalSolution.comp
      (((euclideanSpaceEquiv (n + 1)).continuous.measurable).sub_const x)
  have h2 : Measurable fun ζ : EuclideanSpace ℝ (Fin (n + 1)) =>
      cliffordVectorCoord (n + 1) (euclideanSpaceEquiv (n + 1) (D.normal ζ)) :=
    ((cliffordVectorCoord (n + 1)).continuous.measurable.comp
      (euclideanSpaceEquiv (n + 1)).continuous.measurable).comp hν
  exact (cliffordMulCoord (n + 1)).aestronglyMeasurable_comp₂ h1.aestronglyMeasurable
    h2.aestronglyMeasurable

/-- **The Cauchy kernel `E(ζ − x) ν(ζ)` is of Calderón type**, with points read in
`EuclideanSpace`. -/
theorem isBoundaryKernel_hypersurfaceCauchyKernel :
    IsBoundaryKernel D (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
      (cauchyKernelConst n) := by
  have hc0 := fundamentalSolutionConst_nonneg n
  have hcν : 0 ≤ normalCoordConst n := by unfold normalCoordConst; positivity
  have hone : (1 : ℝ) ≤ 2 ^ (n + 1) + (n + 1 : ℕ) * 6 ^ (n + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ (n + 1 : ℕ) * 6 ^ (n + 1) := by positivity
    linarith
  have hsub : ∀ x ζ : EuclideanSpace ℝ (Fin (n + 1)),
      euclideanSpaceEquiv (n + 1) ζ - euclideanSpaceEquiv (n + 1) x =
        euclideanSpaceEquiv (n + 1) (ζ - x) := fun x ζ => (map_sub _ _ _).symm
  refine ⟨cauchyKernelConst_nonneg n, fun x =>
    aestronglyMeasurable_hypersurfaceCauchyKernel D _ _, fun x ζ hζx => ?_,
    fun x y ζ hxy => ?_⟩
  · have hz : ζ - x ≠ 0 := sub_ne_zero.2 hζx
    simp only [hypersurfaceCauchyKernel, hsub]
    refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
    rw [← norm_div_norm_pow_eq_rpow (n + 1) hz]
    have hE := norm_coord_fundamentalSolution_le (ζ - x)
    have hν := norm_cliffordVectorCoord_normal_le D ζ
    have hq : 0 ≤ ‖ζ - x‖ / ‖ζ - x‖ ^ (n + 1) := by positivity
    calc ‖cliffordMulCoord (n + 1)‖ * ‖euclideanCliffordCoordinateEquiv (n + 1)
          (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) (ζ - x)))‖ *
          ‖cliffordVectorCoord (n + 1) (euclideanSpaceEquiv (n + 1) (D.normal ζ))‖
        ≤ ‖cliffordMulCoord (n + 1)‖ * (fundamentalSolutionConst n *
            (‖ζ - x‖ / ‖ζ - x‖ ^ (n + 1))) * normalCoordConst n := by gcongr
      _ = ‖cliffordMulCoord (n + 1)‖ * fundamentalSolutionConst n * normalCoordConst n * 1 *
            (‖ζ - x‖ / ‖ζ - x‖ ^ (n + 1)) := by ring
      _ ≤ cauchyKernelConst n * (‖ζ - x‖ / ‖ζ - x‖ ^ (n + 1)) := by
          unfold cauchyKernelConst; gcongr
  · rcases eq_or_ne ζ y with rfl | hζy
    · have : x = ζ := by
        rw [sub_self, norm_zero] at hxy
        exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (x - ζ)]))
      subst this; simp
    have hb : ζ - y ≠ 0 := sub_ne_zero.2 hζy
    simp only [hypersurfaceCauchyKernel, hsub]
    rw [← sub_apply, ← (cliffordMulCoord (n + 1)).map_sub]
    refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
    have hab : (ζ - x) - (ζ - y) = y - x := by abel
    have hF := norm_inv_norm_pow_smul_sub_le (n + 1) hb
      (a := ζ - x) (by rw [hab, norm_sub_rev]; exact hxy)
    rw [hab, norm_sub_rev y x] at hF
    have hE := (norm_coord_fundamentalSolution_sub_le (ζ - x) (ζ - y)).trans
      (mul_le_mul_of_nonneg_left hF hc0)
    have hν := norm_cliffordVectorCoord_normal_le D ζ
    rw [← inv_norm_pow_eq_rpow]
    calc ‖cliffordMulCoord (n + 1)‖ * ‖euclideanCliffordCoordinateEquiv (n + 1)
          (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) (ζ - x))) -
          euclideanCliffordCoordinateEquiv (n + 1)
            (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) (ζ - y)))‖ *
          ‖cliffordVectorCoord (n + 1) (euclideanSpaceEquiv (n + 1) (D.normal ζ))‖
        ≤ ‖cliffordMulCoord (n + 1)‖ * (fundamentalSolutionConst n *
            ((2 ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * 6 ^ (n + 1)) * ‖x - y‖ / ‖ζ - y‖ ^ (n + 1))) *
            normalCoordConst n := by gcongr
      _ = cauchyKernelConst n * ‖x - y‖ * (‖ζ - y‖ ^ (n + 1))⁻¹ := by
          unfold cauchyKernelConst; ring

end CauchyKernelEstimates

/-! ## A radial cut-off and its profile -/

section Cutoff

/-- The cut-off `ψ(s) = 1 − χ((s − r²)/δ − 1)` in the variable `s = |y|²`: `0` for `s ≤ r²`,
`1` for `s ≥ r² + δ`, nondecreasing. -/
def truncCutoff (r δ s : ℝ) : ℝ := 1 - chi ((s - r ^ 2) / δ - 1)

variable {r δ : ℝ}

/-- `ψ` is smooth. -/
theorem contDiff_truncCutoff : ContDiff ℝ ∞ (truncCutoff r δ) :=
  contDiff_const.sub (contDiff_chi.comp ((contDiff_id.sub contDiff_const).div_const _ |>.sub
    contDiff_const))

/-- `ψ` is differentiable. -/
theorem differentiable_truncCutoff : Differentiable ℝ (truncCutoff r δ) :=
  contDiff_truncCutoff.differentiable (by simp)

/-- `ψ′` is continuous. -/
theorem continuous_deriv_truncCutoff : Continuous (deriv (truncCutoff r δ)) :=
  contDiff_truncCutoff.continuous_deriv (by simp)

/-- `ψ(s) = 0` for `s ≤ r²`. -/
theorem truncCutoff_of_le (hδ : 0 < δ) {s : ℝ} (hs : s ≤ r ^ 2) : truncCutoff r δ s = 0 := by
  rw [truncCutoff, chi_of_le, sub_self]
  have : (s - r ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  linarith

/-- `ψ(s) = 1` for `s ≥ r² + δ`. -/
theorem truncCutoff_of_ge (hδ : 0 < δ) {s : ℝ} (hs : r ^ 2 + δ ≤ s) : truncCutoff r δ s = 1 := by
  rw [truncCutoff, chi_of_nonneg, sub_zero]
  rw [sub_nonneg, le_div_iff₀ hδ]; linarith

/-- `0 ≤ ψ ≤ 1`. -/
theorem truncCutoff_mem_Icc (s : ℝ) : truncCutoff r δ s ∈ Icc (0 : ℝ) 1 := by
  have := chi_mem_Icc ((s - r ^ 2) / δ - 1)
  constructor <;> simp only [truncCutoff] <;> linarith [this.1, this.2]

/-- The derivative of `ψ`. -/
theorem hasDerivAt_truncCutoff (s : ℝ) :
    HasDerivAt (truncCutoff r δ) (-(deriv chi ((s - r ^ 2) / δ - 1) * (1 / δ))) s := by
  have h1 : HasDerivAt (fun s => (s - r ^ 2) / δ - 1) (1 / δ) s := by
    have := ((hasDerivAt_id s).sub_const (r ^ 2)).div_const δ
    simpa using this.sub_const 1
  have h2 := ((contDiff_chi.differentiable (by simp)) _).hasDerivAt.comp s h1
  exact h2.const_sub 1

/-- `ψ′(s) = −χ′((s − r²)/δ − 1)/δ`. -/
theorem deriv_truncCutoff (s : ℝ) :
    deriv (truncCutoff r δ) s = -(deriv chi ((s - r ^ 2) / δ - 1) * (1 / δ)) :=
  (hasDerivAt_truncCutoff s).deriv

/-- `ψ` is nondecreasing: `ψ′ ≥ 0`. -/
theorem deriv_truncCutoff_nonneg (hδ : 0 < δ) (s : ℝ) : 0 ≤ deriv (truncCutoff r δ) s := by
  rw [deriv_truncCutoff]
  have := deriv_chi_nonpos ((s - r ^ 2) / δ - 1)
  have : 0 < 1 / δ := by positivity
  nlinarith

/-- `ψ′` vanishes off `(r², r² + δ)`. -/
theorem deriv_truncCutoff_eq_zero (hδ : 0 < δ) {s : ℝ} (hs : s ∉ Ioo (r ^ 2) (r ^ 2 + δ)) :
    deriv (truncCutoff r δ) s = 0 := by
  rw [deriv_truncCutoff, deriv_chi_eq_zero_of_notMem_Ioo, zero_mul, neg_zero]
  intro h
  refine hs ⟨?_, ?_⟩
  · have := h.1
    have : 0 < (s - r ^ 2) / δ := by linarith
    have := (div_pos_iff_of_pos_right hδ).1 this
    linarith
  · have := h.2
    have : (s - r ^ 2) / δ < 1 := by linarith
    rw [div_lt_one hδ] at this
    linarith

/-- The radial profile `Φ(s) = 2 ψ′(s) s^{−(n+1)/2} s` of the right Dirac derivative of the cut-off
Cauchy kernel. -/
def truncProfile (n : ℕ) (r δ s : ℝ) : ℝ :=
  2 * deriv (truncCutoff r δ) s * (s ^ (-((n + 1 : ℕ) : ℝ) / 2) * s)

/-- `Φ` vanishes off `(r², r² + δ)`. -/
theorem truncProfile_eq_zero (hδ : 0 < δ) (n : ℕ) {s : ℝ} (hs : s ∉ Ioo (r ^ 2) (r ^ 2 + δ)) :
    truncProfile n r δ s = 0 := by
  rw [truncProfile, deriv_truncCutoff_eq_zero hδ hs]; ring

/-- `Φ ≥ 0` on `[0, ∞)`. -/
theorem truncProfile_nonneg (hδ : 0 < δ) (n : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ truncProfile n r δ s := by
  have := deriv_truncCutoff_nonneg (r := r) hδ s
  unfold truncProfile
  positivity

/-- `Φ` is continuous (it vanishes near `s ≤ 0`). -/
theorem continuous_truncProfile (hr : 0 < r) (hδ : 0 < δ) (n : ℕ) :
    Continuous (truncProfile n r δ) := by
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_or_ge 0 s with hs | hs
  · exact ((continuous_const.mul continuous_deriv_truncCutoff).continuousAt).mul
      ((Real.continuousAt_rpow_const _ _ (Or.inl hs.ne')).mul continuousAt_id)
  · have hev : truncProfile n r δ =ᶠ[𝓝 s] fun _ => 0 := by
      filter_upwards [gt_mem_nhds (show s < r ^ 2 by nlinarith)] with t ht
      exact truncProfile_eq_zero hδ n fun h => by linarith [h.1]
    exact (continuousAt_const).congr hev.symm

/-- `t^n Φ(t²) = 2 ψ′(t²) t` for `t > 0`. -/
theorem pow_mul_truncProfile_sq (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ n * truncProfile n r δ (t ^ 2) = 2 * deriv (truncCutoff r δ) (t ^ 2) * t := by
  have hpow : (t ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = (t ^ (n + 1))⁻¹ := by
    rw [← Real.rpow_natCast_mul ht.le, show ((2 : ℕ) : ℝ) * (-((n + 1 : ℕ) : ℝ) / 2) =
      -((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg ht.le, Real.rpow_natCast]
  rw [truncProfile, hpow]
  field_simp
  ring

/-- `t ↦ 2 ψ′(t²) t` is integrable. -/
theorem integrable_deriv_truncCutoff (hδ : 0 < δ) :
    Integrable fun t : ℝ => 2 * deriv (truncCutoff r δ) (t ^ 2) * t := by
  have hq : Continuous fun t : ℝ => 2 * deriv (truncCutoff r δ) (t ^ 2) * t :=
    (continuous_const.mul (continuous_deriv_truncCutoff.comp (continuous_pow 2))).mul
      continuous_id
  refine hq.integrable_of_hasCompactSupport (HasCompactSupport.intro
    (isCompact_closedBall (0 : ℝ) (Real.sqrt (r ^ 2 + δ))) fun t ht => ?_)
  rw [mem_closedBall, dist_zero_right, not_le, Real.norm_eq_abs] at ht
  have : r ^ 2 + δ ≤ t ^ 2 := by
    have h0 : 0 ≤ Real.sqrt (r ^ 2 + δ) := Real.sqrt_nonneg _
    have := Real.sq_sqrt (show 0 ≤ r ^ 2 + δ by positivity)
    nlinarith [sq_abs t, abs_nonneg t]
  rw [deriv_truncCutoff_eq_zero hδ fun h => by linarith [h.2]]; ring

/-- `∫_0^∞ 2 ψ′(t²) t dt = 1`. -/
theorem integral_Ioi_truncCutoff (hr : 0 < r) (hδ : 0 < δ) :
    ∫ t in Ioi (0 : ℝ), 2 * deriv (truncCutoff r δ) (t ^ 2) * t = 1 := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t => truncCutoff r δ (t ^ 2))
    (m := 1) (a := 0)
    ((differentiable_truncCutoff.continuous.comp (continuous_pow 2)).continuousWithinAt)
    (fun t _ => by
      have h2 : HasDerivAt (fun t => truncCutoff r δ (t ^ 2))
          (deriv (truncCutoff r δ) (t ^ 2) * (2 * t)) t := by
        have := (differentiable_truncCutoff (r := r) (δ := δ) (t ^ 2)).hasDerivAt.comp t
          ((hasDerivAt_pow 2 t).congr_deriv (by norm_num : ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t))
        exact this
      exact h2.congr_deriv (by ring))
    (integrable_deriv_truncCutoff hδ).integrableOn
    (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop (Real.sqrt (r ^ 2 + δ))] with t ht
      have h0 : 0 ≤ Real.sqrt (r ^ 2 + δ) := Real.sqrt_nonneg _
      have := Real.sq_sqrt (show 0 ≤ r ^ 2 + δ by positivity)
      exact (truncCutoff_of_ge hδ (by nlinarith)).symm))
  rw [h, truncCutoff_of_le hδ (by simp; positivity), sub_zero]

end Cutoff

/-! ## The cut-off Cauchy kernel -/

section CutoffKernel

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- The cut-off Cauchy kernel `y ↦ ψ(|y − x|²) K(y − x)`, `K(z) = z/|z|^{n+1}`: smooth, vanishing
near `x`, equal to `K(y − x)` for `|y − x|² ≥ r² + δ`. -/
def cutoffCauchyKernel (x : EuclideanPoint (n + 1)) (r δ : ℝ) (y : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  truncCutoff r δ (euclideanNormSq (y - x)) • cauchyKernel (n + 1) (y - x)

variable {r δ : ℝ}

/-- The cut-off Cauchy kernel is of class `C¹` everywhere. -/
theorem cliffordContDiffOn_cutoffCauchyKernel (x : EuclideanPoint (n + 1)) (hr : 0 < r)
    (hδ : 0 < δ) : CliffordContDiffOn 1 (cutoffCauchyKernel x r δ) univ := by
  unfold CliffordContDiffOn
  have hc : cliffordCoordinates (cutoffCauchyKernel x r δ) = fun y =>
      truncCutoff r δ (euclideanNormSq (y - x)) •
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x)) y := by
    funext y; simp [cliffordCoordinates_apply, cutoffCauchyKernel, map_smul]
  rw [hc, contDiffOn_univ, contDiff_iff_contDiffAt]
  intro y
  rcases eq_or_ne y x with rfl | hy
  · have h0 := contDiffAt_const (𝕜 := ℝ) (n := 1) (x := y)
      (c := (0 : EuclideanCliffordCoordinates (n + 1)))
    refine h0.congr_of_eventuallyEq ?_
    have hopen : IsOpen {z : EuclideanPoint (n + 1) | euclideanNormSq (z - y) < r ^ 2} :=
      isOpen_lt ((contDiff_euclideanNormSq (k := 0)).continuous.comp
        (continuous_id.sub continuous_const)) continuous_const
    filter_upwards [hopen.mem_nhds (by simp [euclideanNormSq]; positivity)] with z hz
    rw [truncCutoff_of_le hδ hz.le, zero_smul]
  · have h1 : ContDiffAt ℝ 1 (fun z => truncCutoff r δ (euclideanNormSq (z - x))) y :=
      ((contDiff_truncCutoff.comp (contDiff_euclideanNormSq.comp
        (contDiff_id.sub contDiff_const))).of_le (by simp)).contDiffAt
    have h2 : ContDiffAt ℝ 1 (cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x))) y :=
      (show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).contDiffAt
        (isOpen_compl_singleton.mem_nhds hy)
    exact h1.smul h2

/-- `K(z) z = −|z|^{1−n}`-type identity: `K(z) ι(z) = −(|z|²)^{−(n+1)/2} |z|²`. -/
theorem cauchyKernel_mul_ι (z : EuclideanPoint (n + 1)) :
    cauchyKernel (n + 1) z * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z =
      (-(euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2) * euclideanNormSq z)) •
        (1 : EuclideanCliffordAlgebra (n + 1)) := by
  rw [cauchyKernel_eq_smul_ι, smul_mul_assoc, ι_mul_ι_self, smul_smul]
  congr 1; ring

/-- **The right Dirac derivative of the cut-off kernel** off `x`:
`(ψ(|y − x|²) K(y − x)) ∂ = −Φ(|y − x|²)`, `Φ` the profile `truncProfile`. -/
theorem smoothRightDirac_cutoffCauchyKernel {x y : EuclideanPoint (n + 1)} (hy : y ≠ x) :
    smoothRightDirac (cutoffCauchyKernel x r δ) y =
      (-truncProfile n r δ (euclideanNormSq (y - x))) • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  set G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun z =>
    truncCutoff r δ (euclideanNormSq z) • cauchyKernel (n + 1) z
  have hg : cutoffCauchyKernel x r δ = fun y => G (y + -x) := by
    funext y; simp [cutoffCauchyKernel, G, sub_eq_add_neg]
  rw [hg, smoothRightDirac_comp_add, ← sub_eq_add_neg]
  set z := y - x
  have hz : z ≠ 0 := sub_ne_zero.2 hy
  have hKd : DifferentiableAt ℝ (cliffordCoordinates (cauchyKernel (n + 1))) z :=
    ((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).differentiableAt (by simp))
  have hK0 : smoothRightDirac (cauchyKernel (n + 1)) z = 0 := by
    have := smoothRightDirac_cauchyKernel_sub (n := n) 0 (show z ∈ ({0}ᶜ : Set _) from hz)
    simpa using this
  have hsum : smoothRightDirac G z =
      (2 * deriv (truncCutoff r δ) (euclideanNormSq z)) •
          (cauchyKernel (n + 1) z * CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) z) +
        truncCutoff r δ (euclideanNormSq z) • smoothRightDirac (cauchyKernel (n + 1)) z := by
    simp only [smoothRightDirac, G, smoothPartial_radial_smul_apply
      (differentiable_truncCutoff _) hKd, add_mul, Finset.sum_add_distrib, Finset.smul_sum]
    congr 1
    rw [ι_eq_sum_smul_generator, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1; ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc]
  rw [hsum, hK0, smul_zero, add_zero, cauchyKernel_mul_ι, smul_smul, truncProfile]
  congr 1; ring

/-- **The flux of the cut-off kernel through `∂Ω`** is a volume integral of the profile:
`∫_{∂Ω} ψ K(ζ − x) ν dσ = −(∫_{Ω⁺} Φ(|y − x|²) dy) · 1`. -/
theorem boundaryFlux_cutoffCauchyKernel (x : EuclideanPoint (n + 1)) (hr : 0 < r) (hδ : 0 < δ) :
    boundaryFlux D (cutoffCauchyKernel x r δ) (fun _ => 1) =
      (-∫ y in domainInner D, truncProfile n r δ (euclideanNormSq (y - x))) •
        euclideanCliffordCoordinateEquiv (n + 1) 1 := by
  rw [boundaryFlux_eq_integral_inner D isOpen_univ (subset_univ _)
    (cliffordContDiffOn_cutoffCauchyKernel x hr hδ)
    (by unfold CliffordContDiffOn; exact contDiffOn_const), ← integral_neg,
    ← integral_smul_const]
  refine setIntegral_congr_ae (isOpen_domainInner D).measurableSet ?_
  have hae : ∀ᵐ y ∂(volume : Measure (EuclideanPoint (n + 1))), y ≠ x :=
    measure_eq_zero_iff_ae_notMem.1 (measure_singleton x)
  filter_upwards [hae] with y hy _
  rw [cliffordCoordinates_apply, smoothDirac_const, Pi.zero_apply, mul_zero, add_zero, mul_one,
    smoothRightDirac_cutoffCauchyKernel hy, map_smul]

/-- The volume integral `∫_{Ω⁺} Φ(|y − x|²) dy` of the profile. -/
def truncVolume (x : EuclideanPoint (n + 1)) (r δ : ℝ) : ℝ :=
  ∫ y in domainInner D, truncProfile n r δ (euclideanNormSq (y - x))

/-- **The profile integral as a fraction of the sphere**: in polar coordinates about `x`,
`∫_{Ω⁺} Φ(|y − x|²) dy = ∫_{Sⁿ} ∫_0^∞ 1_{Ω⁺}(x + tw) 2ψ′(t²) t dt dσ(w)`, the inner integral lying
in `[0, 1]`, equal to `1` when the ray segment `{x + tw : r < t, t² < r² + δ}` lies in `Ω⁺` and `0`
when it misses `Ω⁺`.  Hence the volume integral lies between `σ(S₁)` and `σ(S₂)` for sets of
directions `S₁` (segments inside) and `S₂ ⊇` (segments meeting `Ω⁺`), and in `[0, σ(Sⁿ)]`. -/
theorem truncVolume_mem (x : EuclideanSpace ℝ (Fin (n + 1))) (hr : 0 < r) (hδ : 0 < δ)
    {S₁ S₂ : Set (unitSphere (n + 1))} (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂)
    (h₁ : ∀ w ∈ S₁, ∀ t, r < t → t ^ 2 < r ^ 2 + δ → x + t • (w : EuclideanSpace ℝ (Fin (n + 1)))
      ∈ D.inner)
    (h₂ : ∀ w : unitSphere (n + 1), ∀ t, r < t → t ^ 2 < r ^ 2 + δ →
      x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner → w ∈ S₂) :
    (sphereMeasure (n + 1)).real S₁ ≤ truncVolume D (euclideanSpaceEquiv (n + 1) x) r δ ∧
      truncVolume D (euclideanSpaceEquiv (n + 1) x) r δ ≤ (sphereMeasure (n + 1)).real S₂ ∧
      0 ≤ truncVolume D (euclideanSpaceEquiv (n + 1) x) r δ ∧
      truncVolume D (euclideanSpaceEquiv (n + 1) x) r δ ≤ (sphereMeasure (n + 1)).real univ := by
  set x' := euclideanSpaceEquiv (n + 1) x
  set S := domainInner D
  have hSm : MeasurableSet S := (isOpen_domainInner D).measurableSet
  set Φ : EuclideanPoint (n + 1) → ℝ := fun z => truncProfile n r δ (euclideanNormSq z)
  have hΦc : Continuous Φ :=
    (continuous_truncProfile hr hδ n).comp (contDiff_euclideanNormSq (k := 0)).continuous
  have hΦs : HasCompactSupport Φ := by
    refine HasCompactSupport.intro ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1)))
      (Real.sqrt (r ^ 2 + δ))).image (euclideanSpaceEquiv (n + 1)).continuous) fun z hz => ?_
    have hz' : Real.sqrt (r ^ 2 + δ) < ‖(euclideanSpaceEquiv (n + 1)).symm z‖ := by
      by_contra h
      exact hz ⟨_, by simpa [mem_closedBall, dist_zero_right] using h,
        ContinuousLinearEquiv.apply_symm_apply _ _⟩
    have hN := norm_sq_euclideanSpaceEquiv_symm z
    have h0 : 0 ≤ Real.sqrt (r ^ 2 + δ) := Real.sqrt_nonneg _
    have := Real.sq_sqrt (show 0 ≤ r ^ 2 + δ by positivity)
    exact truncProfile_eq_zero hδ n fun h => by nlinarith [h.2]
  set F : EuclideanPoint (n + 1) → ℝ := ((fun z => z + x') ⁻¹' S).indicator Φ
  have hFm : MeasurableSet ((fun z => z + x') ⁻¹' S) :=
    hSm.preimage (measurable_id.add_const x')
  have hF : Integrable F := (hΦc.integrable_of_hasCompactSupport hΦs).indicator hFm
  have hIF : truncVolume D x' r δ = ∫ z, F z := by
    rw [truncVolume, ← integral_indicator hSm,
      ← integral_add_right_eq_self (μ := volume) _ x']
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show S.indicator _ (z + x') = ((fun z => z + x') ⁻¹' S).indicator Φ z
    by_cases hz : z + x' ∈ S
    · rw [indicator_of_mem hz, indicator_of_mem (show z ∈ (fun z => z + x') ⁻¹' S from hz)]
      simp [Φ]
    · rw [indicator_of_notMem hz, indicator_of_notMem (show z ∉ (fun z => z + x') ⁻¹' S from hz)]
  -- the radial integrals
  set q : ℝ → ℝ := fun t => 2 * deriv (truncCutoff r δ) (t ^ 2) * t
  have hq0 : ∀ t, 0 ≤ t → 0 ≤ q t := fun t ht => by
    have := deriv_truncCutoff_nonneg (r := r) hδ (t ^ 2)
    simp only [q]; positivity
  have hqi : IntegrableOn q (Ioi 0) := (integrable_deriv_truncCutoff hδ).integrableOn
  have hq1 : ∫ t in Ioi (0 : ℝ), q t = 1 := integral_Ioi_truncCutoff hr hδ
  have hqsupp : ∀ t, 0 < t → q t ≠ 0 → r < t ∧ t ^ 2 < r ^ 2 + δ := by
    intro t ht hqt
    have hd : deriv (truncCutoff r δ) (t ^ 2) ≠ 0 := fun h => hqt (by simp [q, h])
    by_contra hc
    refine hd (deriv_truncCutoff_eq_zero hδ fun h => hc ⟨?_, h.2⟩)
    nlinarith [h.1]
  set J : unitSphere (n + 1) → ℝ := fun w => ∫ t in Ioi (0 : ℝ),
    {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner}.indicator q t
  have hFJ : ∀ w : unitSphere (n + 1), ∫ t in Ioi (0 : ℝ),
      t ^ (n + 1 - 1) • F (t • euclideanSpaceEquiv (n + 1) w) = J w := by
    intro w
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    have hN : euclideanNormSq (t • euclideanSpaceEquiv (n + 1) (w : EuclideanSpace ℝ (Fin (n + 1))))
        = t ^ 2 := by
      rw [euclideanNormSq_smul]
      have := sum_sq_euclideanSpaceEquiv w
      simp only [euclideanNormSq] at this ⊢
      rw [this, mul_one]
    have hmem : t • euclideanSpaceEquiv (n + 1) (w : EuclideanSpace ℝ (Fin (n + 1))) + x' ∈ S ↔
        x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner := by
      simp only [S, domainInner, mem_preimage, x', map_add, map_smul,
        ContinuousLinearEquiv.symm_apply_apply, add_comm]
    simp only [Nat.add_sub_cancel, smul_eq_mul, F]
    by_cases h : x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner
    · rw [indicator_of_mem (show _ ∈ (fun z => z + x') ⁻¹' S from hmem.2 h),
        indicator_of_mem (show t ∈ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner}
          from h)]
      simp only [Φ, hN, q]
      exact pow_mul_truncProfile_sq n ht'
    · rw [indicator_of_notMem (show _ ∉ (fun z => z + x') ⁻¹' S from fun h' => h (hmem.1 h')),
        indicator_of_notMem (show t ∉ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈
          D.inner} from h), mul_zero]
  have hpolar : truncVolume D x' r δ = ∫ w, J w ∂sphereMeasure (n + 1) := by
    rw [hIF, integral_eq_integral_unitSphere_integral_Ioi (Nat.succ_pos n) hF]
    exact integral_congr_ae (Eventually.of_forall hFJ)
  have hJi : Integrable J (sphereMeasure (n + 1)) := by
    have h := ((integrable_iff_integrable_unitSphere_prod (Nat.succ_pos n)).1 hF).integral_prod_left
    refine h.congr (Eventually.of_forall fun w => ?_)
    exact (integral_volumeIoiPow _ fun t => F (t • euclideanSpaceEquiv (n + 1) w)).trans (hFJ w)
  have hJ0 : ∀ w, 0 ≤ J w := fun w =>
    setIntegral_nonneg measurableSet_Ioi fun t ht => by
      by_cases h : t ∈ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner}
      · rw [indicator_of_mem h]; exact hq0 t (le_of_lt ht)
      · rw [indicator_of_notMem h]
  have hJ1 : ∀ w, J w ≤ 1 := fun w => by
    rw [← hq1]
    refine integral_mono_of_nonneg ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_) hqi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_)
    · by_cases h : t ∈ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner}
      · rw [indicator_of_mem h]; exact hq0 t (le_of_lt ht)
      · rw [indicator_of_notMem h]; exact le_rfl
    · by_cases h : t ∈ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner}
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]; exact hq0 t (le_of_lt ht)
  have hJS₁ : ∀ w ∈ S₁, J w = 1 := fun w hw => by
    rw [← hq1]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    by_cases hqt : q t = 0
    · simp [hqt]
    · obtain ⟨h1, h2⟩ := hqsupp t ht hqt
      rw [indicator_of_mem (show t ∈ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈
        D.inner} from h₁ w hw t h1 h2)]
  have hJS₂ : ∀ w ∉ S₂, J w = 0 := fun w hw => by
    refine (setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_).trans (integral_zero _ _)
    by_cases hqt : q t = 0
    · simp [hqt]
    · obtain ⟨h1, h2⟩ := hqsupp t ht hqt
      exact indicator_of_notMem (show t ∉ {t : ℝ | x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈
        D.inner} from fun h => hw (h₂ w t h1 h2 h)) _
  rw [hpolar]
  refine ⟨?_, ?_, integral_nonneg hJ0, ?_⟩
  · rw [← integral_indicator_one hS₁]
    refine integral_mono ((integrable_const 1).indicator hS₁) hJi fun w => ?_
    by_cases hw : w ∈ S₁
    · rw [indicator_of_mem hw, Pi.one_apply, hJS₁ w hw]
    · rw [indicator_of_notMem hw]; exact hJ0 w
  · rw [← integral_indicator_one hS₂]
    refine integral_mono hJi ((integrable_const 1).indicator hS₂) fun w => ?_
    by_cases hw : w ∈ S₂
    · rw [indicator_of_mem hw, Pi.one_apply]; exact hJ1 w
    · rw [indicator_of_notMem hw, hJS₂ w hw]
  · rw [← integral_indicator_one MeasurableSet.univ]
    refine integral_mono hJi ((integrable_const 1).indicator MeasurableSet.univ) fun w => ?_
    rw [indicator_of_mem (mem_univ w), Pi.one_apply]; exact hJ1 w

end CutoffKernel

/-! ## The truncated Cauchy integral of `1` -/

section TruncatedCauchy

/-- **The truncated Cauchy integral** `∫_{‖ζ − x‖ > ε} E(ζ − x) ν(ζ) f(ζ) dσ(ζ)`, the centre `x`
read in `EuclideanSpace` (on or off the boundary). -/
def hypersurfaceCauchyTrunc {m : ℕ} (D : SmoothDomain m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (x : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm (∫ ζ in {ζ | ε < ‖ζ - x‖},
    euclideanCliffordCoordinateEquiv m (fundamentalSolution m (euclideanSpaceEquiv m ζ -
      euclideanSpaceEquiv m x) * cliffordNormal D ζ * f ζ) ∂D.surfaceMeasure)

/-- The truncated Cauchy integral in coordinates. -/
theorem coord_hypersurfaceCauchyTrunc {m : ℕ} (D : SmoothDomain m)
    (f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (x : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) : euclideanCliffordCoordinateEquiv m (hypersurfaceCauchyTrunc D f x ε) =
      ∫ ζ in {ζ | ε < ‖ζ - x‖}, euclideanCliffordCoordinateEquiv m (fundamentalSolution m
        (euclideanSpaceEquiv m ζ - euclideanSpaceEquiv m x) * cliffordNormal D ζ * f ζ)
        ∂D.surfaceMeasure := by
  simp [hypersurfaceCauchyTrunc]

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- The Cauchy kernel is `E(ζ − x) ν(ζ)` in coordinates. -/
theorem hypersurfaceCauchyKernel_eq (x : EuclideanPoint (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    hypersurfaceCauchyKernel D x ζ = euclideanCliffordCoordinateEquiv (n + 1)
      (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ - x) * cliffordNormal D ζ) := by
  rw [hypersurfaceCauchyKernel, cliffordVectorCoord_apply, cliffordMulCoord_apply, cliffordNormal]

/-- The integrand of a Cauchy integral through the kernel. -/
theorem coord_fundamentalSolution_mul_mul (x : EuclideanPoint (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1))) (a : EuclideanCliffordAlgebra (n + 1)) :
    euclideanCliffordCoordinateEquiv (n + 1)
        (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ - x) * cliffordNormal D ζ * a) =
      cliffordMulCoord (n + 1) (hypersurfaceCauchyKernel D x ζ)
        (euclideanCliffordCoordinateEquiv (n + 1) a) := by
  rw [hypersurfaceCauchyKernel_eq, cliffordMulCoord_apply]

/-- The truncated Cauchy integral through the kernel. -/
theorem coord_hypersurfaceCauchyTrunc_eq
    (f : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) :
    euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D f x ε) =
      ∫ ζ in {ζ | ε < ‖ζ - x‖}, cliffordMulCoord (n + 1)
        (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (euclideanCliffordCoordinateEquiv (n + 1) (f ζ)) ∂D.surfaceMeasure := by
  rw [coord_hypersurfaceCauchyTrunc]
  exact setIntegral_congr_fun (measurableSet_lt_norm_sub x ε) fun ζ _ =>
    coord_fundamentalSolution_mul_mul D _ ζ _

/-- **The truncated Cauchy integral of `1` is a fraction of the sphere**: for every centre `x`
(on or off `∂Ω`) and radius `r > 0`, `∫_{‖ζ − x‖ > r} E(ζ − x) ν(ζ) dσ(ζ) = c` is a real scalar
with `σ(S₁)/σ(Sⁿ) ≤ c ≤ σ(S₂)/σ(Sⁿ)` and `0 ≤ c ≤ 1`, whenever the directions in `S₁` have the
segment `{x + tω : r < t < 2r}` in `Ω⁺` and `S₂` contains the directions whose segment meets
`Ω⁺`.  By the Clifford–Stokes theorem on `Ω⁺` for the cut-off kernel `ψ(|y − x|²) E(y − x)`,
whose right Dirac derivative is the radial profile `σ(Sⁿ)⁻¹ Φ(|y − x|²) ≥ 0`, and polar
coordinates; the cut-offs `ψ` decrease to `1_{|y − x| > r}`. -/
theorem exists_hypersurfaceCauchyTrunc_one_eq (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) {S₁ S₂ : Set (unitSphere (n + 1))} (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂)
    (h₁ : ∀ w ∈ S₁, ∀ t, r < t → t < 2 * r →
      x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner)
    (h₂ : ∀ w : unitSphere (n + 1), ∀ t, r < t → t < 2 * r →
      x + t • (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ D.inner → w ∈ S₂) :
    ∃ c : ℝ, hypersurfaceCauchyTrunc D (fun _ => 1) x r = c • 1 ∧
      (sphereMeasure (n + 1)).real S₁ / (sphereMeasure (n + 1)).real univ ≤ c ∧
      c ≤ (sphereMeasure (n + 1)).real S₂ / (sphereMeasure (n + 1)).real univ ∧ 0 ≤ c ∧ c ≤ 1 := by
  set a := (sphereMeasure (n + 1)).real univ
  have ha : 0 < a := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  set x' := euclideanSpaceEquiv (n + 1) x
  set δ : ℕ → ℝ := fun k => r ^ 2 / (k + 1)
  have hδ : ∀ k, 0 < δ k := fun k => by positivity
  have hδr : ∀ k, δ k ≤ r ^ 2 := fun k => div_le_self (by positivity) (by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    linarith)
  have htwo : ∀ k t, r < t → t ^ 2 < r ^ 2 + δ k → t < 2 * r := fun k t ht ht2 => by
    nlinarith [hδr k]
  set lo := max ((sphereMeasure (n + 1)).real S₁ / a) 0
  set hi := min ((sphereMeasure (n + 1)).real S₂ / a) 1
  -- the cut-off fluxes
  set Fk : ℕ → EuclideanCliffordCoordinates (n + 1) := fun k =>
    boundaryFlux D (fun y => (-a⁻¹) • cutoffCauchyKernel x' r (δ k) y) (fun _ => 1)
  have hFk : ∀ k, Fk k = (a⁻¹ * truncVolume D x' r (δ k)) •
      euclideanCliffordCoordinateEquiv (n + 1) 1 := fun k => by
    simp only [Fk]
    rw [boundaryFlux_smul_left, boundaryFlux_cutoffCauchyKernel D x' hr (hδ k), smul_smul]
    congr 1
    rw [truncVolume]; ring
  have hmem : ∀ k, a⁻¹ * truncVolume D x' r (δ k) ∈ Icc lo hi := fun k => by
    obtain ⟨h1, h2, h3, h4⟩ := truncVolume_mem D x hr (hδ k) hS₁ hS₂
      (fun w hw t ht ht2 => h₁ w hw t ht (htwo k t ht ht2))
      (fun w t ht ht2 => h₂ w t ht (htwo k t ht ht2))
    have hai : 0 < a⁻¹ := inv_pos.2 ha
    refine ⟨max_le ?_ (by positivity), le_min ?_ ?_⟩
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h1 hai.le
    · rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left h2 hai.le
    · calc a⁻¹ * truncVolume D x' r (δ k) ≤ a⁻¹ * a := mul_le_mul_of_nonneg_left h4 hai.le
        _ = 1 := inv_mul_cancel₀ ha.ne'
  -- the limit
  set H : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1) := fun ζ =>
    hypersurfaceCauchyKernel D x' ζ
  have hNζ : ∀ ζ, euclideanNormSq (euclideanSpaceEquiv (n + 1) ζ - x') = ‖ζ - x‖ ^ 2 := by
    intro ζ
    rw [← map_sub, ← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  have hFk' : ∀ k, Fk k = ∫ ζ, truncCutoff r (δ k) (‖ζ - x‖ ^ 2) • H ζ ∂D.surfaceMeasure := by
    intro k
    refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
    simp only [H, cutoffCauchyKernel, hNζ, mul_one, hypersurfaceCauchyKernel_eq]
    simp only [fundamentalSolution, smul_mul_assoc, map_smul]
    exact smul_comm _ _ _
  have hT : euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D (fun _ => 1) x r) =
      ∫ ζ, {ζ | r < ‖ζ - x‖}.indicator H ζ ∂D.surfaceMeasure := by
    rw [integral_indicator (measurableSet_lt_norm_sub x r), coord_hypersurfaceCauchyTrunc]
    refine setIntegral_congr_fun (measurableSet_lt_norm_sub x r) fun ζ _ => ?_
    simp only [H, mul_one, hypersurfaceCauchyKernel_eq]
    rfl
  obtain ⟨A, hK⟩ : ∃ A, IsBoundaryKernel D
      (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ) A :=
    ⟨_, isBoundaryKernel_hypersurfaceCauchyKernel D⟩
  have hlim : Tendsto Fk atTop
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1)
        (hypersurfaceCauchyTrunc D (fun _ => 1) x r))) := by
    rw [hT]
    rw [show Fk = fun k => ∫ ζ, truncCutoff r (δ k) (‖ζ - x‖ ^ 2) • H ζ ∂D.surfaceMeasure
      from funext hFk']
    refine tendsto_integral_of_dominated_convergence (fun _ => A * r ^ (1 - ((n + 1 : ℕ) : ℝ)))
      (fun k => ?_) (integrable_const _) (fun k => Eventually.of_forall fun ζ => ?_)
      (Eventually.of_forall fun ζ => ?_)
    · exact ((differentiable_truncCutoff.continuous.comp
        ((continuous_id.sub continuous_const).norm.pow 2)).aestronglyMeasurable).smul
        (hK.aestronglyMeasurable x)
    · rw [norm_smul]
      rcases le_or_gt ‖ζ - x‖ r with hζ | hζ
      · rw [truncCutoff_of_le (hδ k) (by nlinarith [norm_nonneg (ζ - x)]), norm_zero, zero_mul]
        exact mul_nonneg hK.nonneg (by positivity)
      · have hne : ζ ≠ x := fun h => by rw [h, sub_self, norm_zero] at hζ; linarith
        have h1 := hK.norm_le x ζ hne
        have h2 : ‖ζ - x‖ ^ (1 - ((n + 1 : ℕ) : ℝ)) ≤ r ^ (1 - ((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hr hζ.le (by push_cast; linarith)
        have h3 := truncCutoff_mem_Icc (r := r) (δ := δ k) (‖ζ - x‖ ^ 2)
        rw [Real.norm_eq_abs, abs_of_nonneg h3.1]
        calc truncCutoff r (δ k) (‖ζ - x‖ ^ 2) * ‖H ζ‖ ≤ 1 * (A * r ^ (1 - ((n + 1 : ℕ) : ℝ))) :=
              mul_le_mul h3.2 (h1.trans (mul_le_mul_of_nonneg_left h2 hK.nonneg))
                (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    · by_cases hζ : r < ‖ζ - x‖
      · rw [indicator_of_mem (show ζ ∈ {ζ | r < ‖ζ - x‖} from hζ)]
        refine tendsto_const_nhds.congr' ?_
        have hpos : 0 < ‖ζ - x‖ ^ 2 - r ^ 2 := by nlinarith
        obtain ⟨k₀, hk₀⟩ := exists_nat_gt (r ^ 2 / (‖ζ - x‖ ^ 2 - r ^ 2))
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have : δ k ≤ ‖ζ - x‖ ^ 2 - r ^ 2 := by
          simp only [δ]
          rw [div_le_iff₀ (by positivity)]
          rw [div_lt_iff₀ hpos] at hk₀
          have : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        rw [truncCutoff_of_ge (hδ k) (by linarith), one_smul]
      · rw [indicator_of_notMem (show ζ ∉ {ζ | r < ‖ζ - x‖} from hζ)]
        refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
        show (0 : EuclideanCliffordCoordinates (n + 1)) = truncCutoff r (δ k) (‖ζ - x‖ ^ 2) • H ζ
        rw [truncCutoff_of_le (hδ k) (pow_le_pow_left₀ (norm_nonneg _) (not_lt.1 hζ) 2),
          zero_smul]
  -- closedness of the admissible values
  have hZ : IsClosed ((fun c : ℝ => c • euclideanCliffordCoordinateEquiv (n + 1) 1) '' Icc lo hi) :=
    (isCompact_Icc.image (continuous_id.smul continuous_const)).isClosed
  obtain ⟨c, hc, hcT⟩ := hZ.mem_of_tendsto hlim (Eventually.of_forall fun k =>
    ⟨_, hmem k, (hFk k).symm⟩)
  refine ⟨c, ?_, le_of_max_le_left hc.1, (hc.2.trans (min_le_left _ _)),
    le_of_max_le_right hc.1, hc.2.trans (min_le_right _ _)⟩
  apply (euclideanCliffordCoordinateEquiv (n + 1)).injective
  rw [← hcT, map_smul]

/-- **The truncated Cauchy integral of `1` is uniformly bounded**: for every centre `x` and every
`r > 0`, `∫_{‖ζ − x‖ > r} E(ζ − x) ν(ζ) dσ(ζ) = c` with `0 ≤ c ≤ 1`. -/
theorem exists_hypersurfaceCauchyTrunc_one_mem_Icc (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) : ∃ c ∈ Icc (0 : ℝ) 1, hypersurfaceCauchyTrunc D (fun _ => 1) x r = c • 1 := by
  obtain ⟨c, hc, -, -, h0, h1⟩ := exists_hypersurfaceCauchyTrunc_one_eq D x hr
    (S₁ := ∅) (S₂ := univ) MeasurableSet.empty MeasurableSet.univ (fun w hw => hw.elim)
    (fun w _ _ _ _ => mem_univ w)
  exact ⟨c, ⟨h0, h1⟩, hc⟩

/-- `‖∫_{‖ζ − x‖ > r} E(ζ − x) ν(ζ) dσ(ζ)‖ ≤ ‖1‖` in coordinates. -/
theorem norm_coord_hypersurfaceCauchyTrunc_one_le (x : EuclideanSpace ℝ (Fin (n + 1))) {r : ℝ}
    (hr : 0 < r) :
    ‖euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D (fun _ => 1) x r)‖ ≤
      ‖euclideanCliffordCoordinateEquiv (n + 1) 1‖ := by
  obtain ⟨c, hc, h⟩ := exists_hypersurfaceCauchyTrunc_one_mem_Icc D x hr
  rw [h, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc.1]
  exact mul_le_of_le_one_left (norm_nonneg _) hc.2

end TruncatedCauchy

/-! ## Half spheres -/

section HalfSphere

open scoped Pointwise

variable {n : ℕ}

/-- `ω ↦ ⟪ω, v⟫` is measurable on the sphere. -/
theorem measurable_inner_unitSphere (v : EuclideanSpace ℝ (Fin (n + 1))) :
    Measurable fun w : unitSphere (n + 1) => ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ :=
  (continuous_subtype_val.inner continuous_const).measurable

/-- The equator `{⟪ω, v⟫ = 0}` is null for the sphere measure, `v ≠ 0`. -/
theorem sphereMeasure_inner_eq_zero {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    sphereMeasure (n + 1) {w | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ = 0} = 0 := by
  rw [sphereMeasure_apply (measurableSet_eq_fun (measurable_inner_unitSphere v) measurable_const)]
  have hker : LinearMap.ker (innerₗ (EuclideanSpace ℝ (Fin (n + 1))) v) ≠ ⊤ := by
    intro h
    have : v ∈ LinearMap.ker (innerₗ (EuclideanSpace ℝ (Fin (n + 1))) v) := h ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, innerₗ_apply_apply, inner_self_eq_zero] at this
    exact hv this
  refine mul_eq_zero_of_right _ (measure_mono_null ?_ (Measure.addHaar_submodule volume _ hker))
  rintro z ⟨t, -, y, ⟨w, hw, rfl⟩, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₗ_apply_apply]
  rw [real_inner_smul_right, real_inner_comm, show ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ = 0
    from hw, mul_zero]

/-- The two open half spheres have equal measure. -/
theorem sphereMeasure_inner_pos_eq (v : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereMeasure (n + 1) {w | 0 < ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ} =
      sphereMeasure (n + 1) {w | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 0} := by
  rw [sphereMeasure_apply (measurableSet_lt measurable_const (measurable_inner_unitSphere v)),
    sphereMeasure_apply (measurableSet_lt (measurable_inner_unitSphere v) measurable_const)]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' {w : unitSphere (n + 1) |
        0 < ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ} : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      (-1 : ℝ) • (Ioo (0 : ℝ) 1 • ((↑) '' {w : unitSphere (n + 1) |
        ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 0} :
          Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    ext z
    simp only [Set.mem_smul, Set.mem_smul_set, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht, y, ⟨w, hw, rfl⟩, rfl⟩
      refine ⟨t • -(w : EuclideanSpace ℝ (Fin (n + 1))), ⟨t, ht, _,
        ⟨⟨-(w : EuclideanSpace ℝ (Fin (n + 1))), by simp⟩, ?_, rfl⟩, rfl⟩, ?_⟩
      · simp only [inner_neg_left, Left.neg_neg_iff]; exact hw
      · simp
    · rintro ⟨y, ⟨t, ht, y', ⟨w, hw, rfl⟩, rfl⟩, rfl⟩
      refine ⟨t, ht, _, ⟨⟨-(w : EuclideanSpace ℝ (Fin (n + 1))), by simp⟩, ?_, rfl⟩, ?_⟩
      · simp only [inner_neg_left, Left.neg_pos_iff]; exact hw
      · simp
  rw [hset, Measure.addHaar_smul]
  simp

/-- **The open half sphere `{⟪ω, v⟫ < 0}` has half the measure of the sphere**, `v ≠ 0`. -/
theorem sphereMeasure_real_inner_neg {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    (sphereMeasure (n + 1)).real {w | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 0} =
      (sphereMeasure (n + 1)).real univ / 2 := by
  set f := fun w : unitSphere (n + 1) => ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ
  have hf := measurable_inner_unitSphere v
  have hN : MeasurableSet {w | f w < 0} := measurableSet_lt hf measurable_const
  have hZ : MeasurableSet {w | f w = 0} := measurableSet_eq_fun hf measurable_const
  have hP : MeasurableSet {w | 0 < f w} := measurableSet_lt measurable_const hf
  have hU : (univ : Set (unitSphere (n + 1))) =
      {w | f w < 0} ∪ ({w | f w = 0} ∪ {w | 0 < f w}) := by
    ext w; simp only [mem_univ, mem_union, mem_ofPred_eq, true_iff]
    rcases lt_trichotomy (f w) 0 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint {w | f w = 0} {w | 0 < f w} :=
    Set.disjoint_left.2 fun w h1 h2 => by simp only [mem_ofPred_eq] at h1 h2; linarith
  have hd2 : Disjoint {w | f w < 0} ({w | f w = 0} ∪ {w | 0 < f w}) := by
    refine Set.disjoint_left.2 fun w h1 h2 => ?_
    simp only [mem_ofPred_eq, mem_union] at h1 h2
    rcases h2 with h2 | h2 <;> linarith
  have hsum : (sphereMeasure (n + 1)).real univ = (sphereMeasure (n + 1)).real {w | f w < 0} +
      ((sphereMeasure (n + 1)).real {w | f w = 0} +
        (sphereMeasure (n + 1)).real {w | 0 < f w}) := by
    rw [hU, measureReal_union hd2 (hZ.union hP), measureReal_union hd1 hP]
  have h0 : (sphereMeasure (n + 1)).real {w | f w = 0} = 0 := by
    rw [measureReal_def, sphereMeasure_inner_eq_zero hv, ENNReal.toReal_zero]
  have hPN : (sphereMeasure (n + 1)).real {w | 0 < f w} =
      (sphereMeasure (n + 1)).real {w | f w < 0} := by
    rw [measureReal_def, measureReal_def, sphereMeasure_inner_pos_eq]
  rw [hsum, h0, hPN]; ring

/-- **The bands `{|⟪ω, v⟫| < t}` shrink to a null set**: their measure tends to `0` as `t → 0+`. -/
theorem tendsto_sphereMeasure_band {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    Tendsto (fun t => (sphereMeasure (n + 1)).real
      {w | |⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ| < t}) (𝓝[>] 0) (𝓝 0) := by
  set f := fun w : unitSphere (n + 1) => ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ
  have hf := measurable_inner_unitSphere v
  have h := tendsto_measure_biInter_gt (μ := sphereMeasure (n + 1)) (a := (0 : ℝ))
    (s := fun t => {w | |f w| < t})
    (fun t _ =>
      (measurableSet_lt (continuous_abs.measurable.comp hf) measurable_const).nullMeasurableSet)
    (fun i j _ hij w hw => lt_of_lt_of_le hw hij) ⟨1, one_pos, measure_ne_top _ _⟩
  have hI : (⋂ t > (0 : ℝ), {w | |f w| < t}) = {w | f w = 0} := by
    ext w
    simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro hw
      by_contra hne
      have := hw (|f w|) (abs_pos.2 hne)
      exact lt_irrefl _ this
    · intro hw t ht; rw [hw, abs_zero]; exact ht
  rw [hI, sphereMeasure_inner_eq_zero hv] at h
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  simpa [Function.comp_def, measureReal_def] using this

end HalfSphere

/-! ## The principal value of `1` -/

section PrincipalValueOne

variable {m : ℕ} (D : SmoothDomain m)

/-- **The boundary lies between two cones**: there is `κ > 0` with, for `ξ ∈ ∂Ω`, a unit vector
`ω` and `0 < t ≤ 1`: `ξ + tω ∈ Ω⁺` when `⟪ω, ν(ξ)⟫ < −κt`, and `⟪ω, ν(ξ)⟫ < κt` when
`ξ + tω ∈ Ω⁺` (the second-order Taylor bound of `ρ` and `‖∇ρ‖ ≥ c` on `∂Ω`). -/
theorem exists_inner_normal_cone : ∃ κ, 0 < κ ∧ ∀ ξ ∈ D.boundary,
    ∀ w : EuclideanSpace ℝ (Fin m), ‖w‖ = 1 → ∀ t : ℝ, 0 < t → t ≤ 1 →
      (⟪w, D.normal ξ⟫_ℝ < -(κ * t) → ξ + t • w ∈ D.inner) ∧
      (ξ + t • w ∈ D.inner → ⟪w, D.normal ξ⟫_ℝ < κ * t) := by
  obtain ⟨L, hL, htay⟩ := D.exists_taylor_at_boundary
  obtain ⟨δ, hδ, -, c, hc, hcol⟩ := D.exists_collar
  refine ⟨L / c, by positivity, fun ξ hξ w hw t ht ht1 => ?_⟩
  have hg : c ≤ ‖gradient D.ρ ξ‖ := D.le_norm_gradient_of_mem_boundary hδ hcol hξ
  set g := ‖gradient D.ρ ξ‖
  have hg0 : 0 < g := hc.trans_le hg
  have hyξ : ‖ξ + t • w - ξ‖ = t := by
    rw [add_sub_cancel_left, norm_smul, hw, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  have hT := htay ξ hξ (ξ + t • w) (by rw [hyξ]; exact ht1)
  rw [hyξ, add_sub_cancel_left] at hT
  have hin : ⟪gradient D.ρ ξ, t • w⟫_ℝ = t * g * ⟪w, D.normal ξ⟫_ℝ := by
    rw [D.gradient_eq_norm_smul_normal ξ, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm]; ring
  rw [hin] at hT
  have hT1 := (abs_le.1 hT).1
  have hT2 := (abs_le.1 hT).2
  set s := ⟪w, D.normal ξ⟫_ℝ
  have hgc : g * (L / c) ≥ L := by
    rw [mul_div_assoc', ge_iff_le, le_div_iff₀ hc]; nlinarith
  constructor
  · intro hs
    show D.ρ (ξ + t • w) < 0
    have : g * s < -(L * t) := by
      calc g * s < g * (-(L / c * t)) := mul_lt_mul_of_pos_left hs hg0
        _ = -(g * (L / c) * t) := by ring
        _ ≤ -(L * t) := by nlinarith
    nlinarith
  · intro hy
    have hy' : D.ρ (ξ + t • w) < 0 := hy
    by_contra hs
    push Not at hs
    have : L * t ≤ g * s := by
      calc L * t ≤ g * (L / c) * t := by nlinarith
        _ = g * (L / c * t) := by ring
        _ ≤ g * s := mul_le_mul_of_nonneg_left hs hg0.le
    nlinarith

end PrincipalValueOne

section PrincipalValueOneClifford

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- **The principal value of `1` is `½`**: for `ξ ∈ ∂Ω`,
`∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν(ζ) dσ(ζ) → ½` as `ε → 0+` (in coordinates).  The truncated integral
is the fraction of the directions `ω` with `ξ + tω ∈ Ω⁺`, `ε < t < 2ε`
(`exists_hypersurfaceCauchyTrunc_one_eq`), which lies between the half spheres
`{⟪ω, ν(ξ)⟫ < ∓3κε}` up to a band of vanishing measure (`exists_inner_normal_cone`,
`sphereMeasure_real_inner_neg`, `tendsto_sphereMeasure_band`). -/
theorem tendsto_hypersurfaceCauchyTrunc_one {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε)) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) ((2 : ℝ)⁻¹ • 1))) := by
  obtain ⟨κ, hκ, hcone⟩ := exists_inner_normal_cone D
  set v := D.normal ξ
  have hv1 : ‖v‖ = 1 := D.norm_normal_of_mem_boundary hξ
  have hv : v ≠ 0 := fun h => by rw [h, norm_zero] at hv1; exact zero_ne_one hv1
  set a := (sphereMeasure (n + 1)).real univ
  have ha : 0 < a := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  set e := euclideanCliffordCoordinateEquiv (n + 1) 1
  set band := fun t : ℝ => (sphereMeasure (n + 1)).real
    {w : unitSphere (n + 1) | |⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ| < t}
  have hband : Tendsto (fun ε => band (3 * κ * ε) / a * ‖e‖) (𝓝[>] 0) (𝓝 0) := by
    have h3 : Tendsto (fun ε : ℝ => 3 * κ * ε) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have := ((show Continuous fun ε : ℝ => 3 * κ * ε by fun_prop).tendsto
          (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact mul_pos (by positivity) hε
    have := (((tendsto_sphereMeasure_band hv).comp h3).div_const a).mul_const ‖e‖
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hband
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with ε hε hε2
  have hε0 : 0 < ε := hε
  set S₁ := {w : unitSphere (n + 1) | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < -(2 * κ * ε)}
  set S₂ := {w : unitSphere (n + 1) | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 2 * κ * ε}
  have hf := measurable_inner_unitSphere v
  have hS₁ : MeasurableSet S₁ := measurableSet_lt hf measurable_const
  have hS₂ : MeasurableSet S₂ := measurableSet_lt hf measurable_const
  have hw1 : ∀ w : unitSphere (n + 1), ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ = 1 :=
    fun w => mem_sphere_zero_iff_norm.1 w.2
  obtain ⟨c, hcT, hc1, hc2, -, -⟩ := exists_hypersurfaceCauchyTrunc_one_eq D ξ hε0 hS₁ hS₂
    (fun w hw t ht ht2 => (hcone ξ hξ w (hw1 w) t (hε0.trans ht) (by linarith)).1
      (lt_of_lt_of_le hw (by nlinarith)))
    (fun w t ht ht2 hin => lt_trans ((hcone ξ hξ w (hw1 w) t (hε0.trans ht) (by linarith)).2 hin)
      (by nlinarith))
  set B := {w : unitSphere (n + 1) | |⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ| < 3 * κ * ε}
  set N := {w : unitSphere (n + 1) | ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 0}
  have hN : (sphereMeasure (n + 1)).real N = a / 2 := sphereMeasure_real_inner_neg hv
  have hlow : a / 2 ≤ (sphereMeasure (n + 1)).real S₁ + band (3 * κ * ε) := by
    rw [← hN]
    refine (measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le S₁ B)
    by_cases h : w ∈ S₁
    · exact Or.inl h
    · refine Or.inr ?_
      have hw' : ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 0 := hw
      have h' : -(2 * κ * ε) ≤ ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ := not_lt.1 h
      show |⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ| < 3 * κ * ε
      rw [abs_lt]; constructor <;> nlinarith
  have hup : (sphereMeasure (n + 1)).real S₂ ≤ a / 2 + band (3 * κ * ε) := by
    rw [← hN]
    refine (measureReal_mono (fun w hw => ?_) (measure_ne_top _ _)).trans
      (measureReal_union_le N B)
    by_cases h : w ∈ N
    · exact Or.inl h
    · refine Or.inr ?_
      have hw' : ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ < 2 * κ * ε := hw
      have h' : 0 ≤ ⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ := not_lt.1 h
      show |⟪(w : EuclideanSpace ℝ (Fin (n + 1))), v⟫_ℝ| < 3 * κ * ε
      rw [abs_lt]; constructor <;> nlinarith
  have hcabs : |c - 2⁻¹| ≤ band (3 * κ * ε) / a := by
    have hc1' := (div_le_iff₀ ha).1 hc1
    have hc2' := (le_div_iff₀ ha).1 hc2
    have hb : band (3 * κ * ε) / a * a = band (3 * κ * ε) := div_mul_cancel₀ _ ha.ne'
    have k1 : (2⁻¹ - band (3 * κ * ε) / a) * a ≤ c * a := by
      rw [sub_mul, hb]; linarith
    have k2 : c * a ≤ (2⁻¹ + band (3 * κ * ε) / a) * a := by
      rw [add_mul, hb]; linarith
    have k1' := le_of_mul_le_mul_right k1 ha
    have k2' := le_of_mul_le_mul_right k2 ha
    rw [abs_le]; constructor <;> linarith
  rw [hcT, map_smul, map_smul, ← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hcabs (norm_nonneg _)

end PrincipalValueOneClifford

/-! ## The Hilbert transform and the Plemelj–Sokhotzki formulas -/

section Plemelj

/-- **The Hilbert transform on `∂Ω`**, by its absolutely convergent form:
`H[u](ξ) = u(ξ) + 2 ∫_{∂Ω} E(ζ − ξ) ν(ζ) (u(ζ) − u(ξ)) dσ(ζ)`; for `u` Hölder on `∂Ω` it is the
principal value `2 lim_{ε→0+} ∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν(ζ) u(ζ) dσ(ζ)`
(`tendsto_two_smul_hypersurfaceCauchyTrunc_of_holderOnWith`). -/
def hypersurfaceHilbert {m : ℕ} (D : SmoothDomain m)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (ξ : EuclideanSpace ℝ (Fin m)) :
    EuclideanCliffordAlgebra m :=
  u ξ + (2 : ℝ) • (euclideanCliffordCoordinateEquiv m).symm (∫ ζ,
    euclideanCliffordCoordinateEquiv m (fundamentalSolution m (euclideanSpaceEquiv m ζ -
      euclideanSpaceEquiv m ξ) * cliffordNormal D ζ * (u ζ - u ξ)) ∂D.surfaceMeasure)

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- `a · 1 = a` in coordinates. -/
theorem cliffordMulCoord_one_right (a : EuclideanCliffordCoordinates (n + 1)) :
    cliffordMulCoord (n + 1) a (euclideanCliffordCoordinateEquiv (n + 1) 1) = a := by
  rw [← (euclideanCliffordCoordinateEquiv (n + 1)).apply_symm_apply a, cliffordMulCoord_apply,
    mul_one]

/-- `1 · a = a` in coordinates. -/
theorem cliffordMulCoord_one_left (a : EuclideanCliffordCoordinates (n + 1)) :
    cliffordMulCoord (n + 1) (euclideanCliffordCoordinateEquiv (n + 1) 1) a = a := by
  rw [← (euclideanCliffordCoordinateEquiv (n + 1)).apply_symm_apply a, cliffordMulCoord_apply,
    one_mul]

/-- The Hilbert transform in coordinates: `H[u](ξ) = u(ξ) + 2 G(ξ, ξ)`. -/
theorem coord_hypersurfaceHilbert
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ) =
      euclideanCliffordCoordinateEquiv (n + 1) (u ξ) + (2 : ℝ) • boundaryKernelDiff D
        (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ := by
  rw [hypersurfaceHilbert, map_add, map_smul, LinearEquiv.apply_symm_apply, boundaryKernelDiff]
  congr 2
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [coord_fundamentalSolution_mul_mul, map_sub]

/-- Every point has a nearest boundary point. -/
theorem exists_nearest_mem_boundary (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∃ η ∈ D.boundary, ∀ ζ ∈ D.boundary, ‖x - η‖ ≤ ‖x - ζ‖ := by
  obtain ⟨η, hη, hmin⟩ := D.isCompact_boundary.exists_isMinOn (D.boundary_nonempty n.succ_pos)
    (continuous_const.sub continuous_id).norm.continuousOn
  exact ⟨η, hη, fun ζ hζ => hmin hζ⟩

/-- `x ↦ (x, x*)` for nearest boundary points `x*` tends to `(ξ, ξ)` through boundary pairs. -/
theorem tendsto_nearest_boundaryPairs {P : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1))}
    (hP : ∀ x, P x ∈ D.boundary) (hPmin : ∀ x, ∀ ζ ∈ D.boundary, ‖x - P x‖ ≤ ‖x - ζ‖)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => (x, P x)) (𝓝 ξ) (𝓝[boundaryPairs D] (ξ, ξ)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (Eventually.of_forall fun x => mk_mem_boundaryPairs_of_infDist (hP x) (hPmin x))
  refine tendsto_id.prodMk_nhds ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_)
    (show Tendsto (fun x => 2 * ‖x - ξ‖) (𝓝 ξ) (𝓝 0) by
      have h : Continuous fun x : EuclideanSpace ℝ (Fin (n + 1)) => 2 * ‖x - ξ‖ := by fun_prop
      simpa using h.tendsto ξ)
  have h1 := hPmin x ξ hξ
  calc ‖P x - ξ‖ ≤ ‖P x - x‖ + ‖x - ξ‖ := by
        rw [← sub_add_sub_cancel (P x) x ξ]; exact norm_add_le _ _
    _ ≤ 2 * ‖x - ξ‖ := by rw [norm_sub_rev]; linarith

variable {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L ν : ℝ≥0}

/-- The kernel `E(ζ − x) ν(ζ)` is `σ`-integrable for `x` off the boundary. -/
theorem integrable_hypersurfaceCauchyKernel {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    Integrable (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x)) D.surfaceMeasure := by
  have h := (continuousOn_hypersurfaceCauchyKernel D).comp
    (continuous_const.prodMk continuous_id).continuousOn
    (fun ζ hζ => ⟨fun h' => hx ((mem_domainBoundary_euclideanSpaceEquiv D).1 h'), hζ⟩)
    (f := fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => (euclideanSpaceEquiv (n + 1) x, ζ))
  exact D.integrable_of_continuousOn
    (g := hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x)) h

/-- **The Cauchy integral off the boundary, with the constant split off**: for `x ∉ ∂Ω` and
`(x, η)` a boundary pair, `C[u](x) = G(x, η) + C[1](x) u(η)` in coordinates.
For `u` `ν`-Hölder on `∂Ω` in coordinates, `0 < ν ≤ 1`. -/
theorem coord_hypersurfaceCauchy_eq_add_of_holderOnWith (hn : 2 ≤ n + 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {x η : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ D.boundary) (hp : (x, η) ∈ boundaryPairs D) :
    cliffordCoordinates (hypersurfaceCauchy D u) (euclideanSpaceEquiv (n + 1) x) =
      boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x η +
      cliffordMulCoord (n + 1) (cliffordCoordinates (hypersurfaceCauchy D fun _ => 1)
        (euclideanSpaceEquiv (n + 1) x)) (euclideanCliffordCoordinateEquiv (n + 1) (u η)) := by
  have hK := integrable_hypersurfaceCauchyKernel D hx
  have h1 : Integrable (fun ζ => cliffordMulCoord (n + 1)
      (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
      (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) -
        euclideanCliffordCoordinateEquiv (n + 1) (u η))) D.surfaceMeasure :=
    integrable_kernel_apply_sub_of_holderOnWith hn hν hν1
      (isBoundaryKernel_hypersurfaceCauchyKernel D)
      hu (B := cliffordMulCoord (n + 1)) hp
  have h2 : Integrable (fun ζ => cliffordMulCoord (n + 1)
      (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
      (euclideanCliffordCoordinateEquiv (n + 1) (u η))) D.surfaceMeasure :=
    ((cliffordMulCoord (n + 1)).flip
      (euclideanCliffordCoordinateEquiv (n + 1) (u η))).integrable_comp hK
  have e1 := cliffordCoordinates_hypersurfaceCauchy_eq D u (euclideanSpaceEquiv (n + 1) x)
  have e2 := cliffordCoordinates_hypersurfaceCauchy_eq D (fun _ => 1)
    (euclideanSpaceEquiv (n + 1) x)
  simp only [cliffordMulCoord_one_right] at e2
  have h3 : cliffordMulCoord (n + 1)
      (∫ ζ, hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ
      ∂D.surfaceMeasure) (euclideanCliffordCoordinateEquiv (n + 1) (u η)) =
      ∫ ζ, cliffordMulCoord (n + 1) (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (euclideanCliffordCoordinateEquiv (n + 1) (u η)) ∂D.surfaceMeasure :=
    (((cliffordMulCoord (n + 1)).flip
      (euclideanCliffordCoordinateEquiv (n + 1) (u η))).integral_comp_comm hK).symm
  rw [e1, e2, boundaryKernelDiff, h3, ← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  dsimp only
  rw [← map_add, sub_add_cancel]

/-- **The Cauchy integral off the boundary, with the constant split off**: for `x ∉ ∂Ω` and
`(x, η)` a boundary pair, `C[u](x) = G(x, η) + C[1](x) u(η)` in coordinates.
The case `ν = 1` of `coord_hypersurfaceCauchy_eq_add_of_holderOnWith`. -/
theorem coord_hypersurfaceCauchy_eq_add (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {x η : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ D.boundary) (hp : (x, η) ∈ boundaryPairs D) :
    cliffordCoordinates (hypersurfaceCauchy D u) (euclideanSpaceEquiv (n + 1) x) =
      boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x η +
      cliffordMulCoord (n + 1) (cliffordCoordinates (hypersurfaceCauchy D fun _ => 1)
        (euclideanSpaceEquiv (n + 1) x)) (euclideanCliffordCoordinateEquiv (n + 1) (u η)) :=
  coord_hypersurfaceCauchy_eq_add_of_holderOnWith D hn one_pos le_rfl (holderOnWith_one.2 hu) hx hp

/-- `C[1] = 1` on `Ω⁺` in coordinates. -/
theorem coord_hypersurfaceCauchy_one_of_mem_inner {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ D.inner) :
    cliffordCoordinates (hypersurfaceCauchy D fun _ => 1) (euclideanSpaceEquiv (n + 1) x) =
      euclideanCliffordCoordinateEquiv (n + 1) 1 := by
  rw [cliffordCoordinates_apply, hypersurfaceCauchy_one_of_mem_domainInner D
    (by simpa [domainInner] using hx)]

/-- `C[1] = 0` on `Ω⁻` in coordinates. -/
theorem coord_hypersurfaceCauchy_one_of_mem_outer {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ D.outer) :
    cliffordCoordinates (hypersurfaceCauchy D fun _ => 1) (euclideanSpaceEquiv (n + 1) x) = 0 := by
  rw [cliffordCoordinates_apply, hypersurfaceCauchy_one_of_mem_domainOuter D
    (by simpa [domainOuter] using hx), map_zero]

/-- **The principal value of the Hilbert transform exists**: for `u` `ν`-Hölder on `∂Ω` (`0 < ν ≤
1`) (in
coordinates) and `ξ ∈ ∂Ω`, `2 ∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν(ζ) u(ζ) dσ(ζ) → H[u](ξ)` as `ε → 0+`. -/
theorem tendsto_two_smul_hypersurfaceCauchyTrunc_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceCauchyTrunc D u ξ ε)) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ))) := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (2 : ℝ) • euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceCauchyTrunc D u ξ ε) = (2 : ℝ) • ((∫ ζ in {ζ | ε < ‖ζ - ξ‖},
        cliffordMulCoord (n + 1) (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) ξ) ζ)
          (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) -
            euclideanCliffordCoordinateEquiv (n + 1) (u ξ)) ∂D.surfaceMeasure) +
        cliffordMulCoord (n + 1) (euclideanCliffordCoordinateEquiv (n + 1)
          (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε))
          (euclideanCliffordCoordinateEquiv (n + 1) (u ξ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [coord_hypersurfaceCauchyTrunc_eq, coord_hypersurfaceCauchyTrunc_eq,
      setIntegral_kernel_apply_eq_of_holderOnWith hn hν hν1 hK hu hξ hε]
    simp only [cliffordMulCoord_one_right]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have h1 := tendsto_setIntegral_kernel_apply_sub_of_holderOnWith hn hν hν1 hK hu hξ
    (B := cliffordMulCoord (n + 1))
  have h2 := (((cliffordMulCoord (n + 1)).flip (euclideanCliffordCoordinateEquiv (n + 1) (u ξ))
    ).continuous.tendsto _).comp (tendsto_hypersurfaceCauchyTrunc_one D hξ)
  have h3 := (h1.add h2).const_smul (2 : ℝ)
  have hval : euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ) =
      (2 : ℝ) • (boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ +
        ((cliffordMulCoord (n + 1)).flip (euclideanCliffordCoordinateEquiv (n + 1) (u ξ)))
          (euclideanCliffordCoordinateEquiv (n + 1) ((2 : ℝ)⁻¹ • 1))) := by
    rw [coord_hypersurfaceHilbert, ContinuousLinearMap.flip_apply, map_smul,
      ContinuousLinearMap.map_smul, smul_apply, cliffordMulCoord_one_left,
      smul_add, smul_smul]
    norm_num
    exact add_comm _ _
  rw [hval]
  exact h3

/-- **The principal value of the Hilbert transform exists**: for `u` Lipschitz on `∂Ω` (in
coordinates) and `ξ ∈ ∂Ω`, `2 ∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν(ζ) u(ζ) dσ(ζ) → H[u](ξ)` as `ε → 0+`.
The case `ν = 1` of `tendsto_two_smul_hypersurfaceCauchyTrunc_of_holderOnWith`. -/
theorem tendsto_two_smul_hypersurfaceCauchyTrunc (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 : ℝ) • euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceCauchyTrunc D u ξ ε)) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ))) :=
  tendsto_two_smul_hypersurfaceCauchyTrunc_of_holderOnWith D hn one_pos le_rfl
    (holderOnWith_one.2 hu) hξ

/-- **The truncated Cauchy integrals are uniformly bounded**: there is `C` depending only on the
domain with `‖∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν(ζ) u(ζ) dσ(ζ)‖ ≤ C (M + L)` for every `ξ ∈ ∂Ω`, `ε > 0`
and every `u` with `‖u‖ ≤ M` and `ν`-Hölder constant `L` on `∂Ω` (in coordinates). -/
theorem exists_norm_hypersurfaceCauchyTrunc_le_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C, 0 ≤ C ∧
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) (L : ℝ≥0) (M : ℝ),
      HolderOnWith L ν (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary →
      (∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv (n + 1) (u ζ)‖ ≤ M) →
      ∀ ξ ∈ D.boundary, ∀ ε, 0 < ε →
        ‖euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D u ξ ε)‖ ≤
          C * (M + L) := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  have hn' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) ≤ 1 := hν1
  obtain ⟨Ci, hCi0, hCi⟩ := D.exists_integral_rpow_neg_le (Nat.succ_pos n)
    (α := ((n + 1 : ℕ) : ℝ) - 1 - ν) (by linarith) (by linarith)
  set M₀ := ‖cliffordMulCoord (n + 1)‖
  set c₁ := M₀ * cauchyKernelConst n * 2 ^ (((n + 1 : ℕ) : ℝ) - 1) * Ci
  set c₂ := M₀ * ‖euclideanCliffordCoordinateEquiv (n + 1) 1‖
  have hc₁ : 0 ≤ c₁ := by have := cauchyKernelConst_nonneg n; positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, fun u L M hu hM ξ hξ ε hε => ?_⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ξ hξ)
  have hT1 : euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε) =
      ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) ξ) ζ
        ∂D.surfaceMeasure := by
    rw [coord_hypersurfaceCauchyTrunc_eq]
    simp only [cliffordMulCoord_one_right]
  rw [coord_hypersurfaceCauchyTrunc_eq,
    setIntegral_kernel_apply_eq_of_holderOnWith hn hν hν1 hK hu hξ hε, ← hT1]
  have hint := integrable_kernel_apply_sub_of_holderOnWith hn hν hν1 hK hu
    (B := cliffordMulCoord (n + 1))
    (mk_self_mem_boundaryPairs hξ)
  have hA : ‖∫ ζ in {ζ | ε < ‖ζ - ξ‖}, cliffordMulCoord (n + 1)
      (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) ξ) ζ)
      (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) -
        euclideanCliffordCoordinateEquiv (n + 1) (u ξ)) ∂D.surfaceMeasure‖ ≤ c₁ * L := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (setIntegral_le_integral hint.norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans ?_
    have hb : ∀ᵐ ζ ∂D.surfaceMeasure, ‖cliffordMulCoord (n + 1)
        (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) ξ) ζ)
        (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) -
          euclideanCliffordCoordinateEquiv (n + 1) (u ξ))‖ ≤
        M₀ * cauchyKernelConst n * 2 ^ (((n + 1 : ℕ) : ℝ) - 1) * L *
          ‖ζ - ξ‖ ^ (-(((n + 1 : ℕ) : ℝ) - 1 - ν)) := by
      filter_upwards [D.ae_mem_boundary] with ζ hζ
      exact norm_kernel_apply_sub_le_of_holderOnWith (by omega) hK hu
        (mk_self_mem_boundaryPairs hξ) hζ
    refine (integral_mono_ae hint.norm ((hCi ξ).1.const_mul _) hb).trans ?_
    rw [integral_const_mul]
    calc M₀ * cauchyKernelConst n * 2 ^ (((n + 1 : ℕ) : ℝ) - 1) * L *
          ∫ ζ, ‖ζ - ξ‖ ^ (-(((n + 1 : ℕ) : ℝ) - 1 - ν)) ∂D.surfaceMeasure
        ≤ M₀ * cauchyKernelConst n * 2 ^ (((n + 1 : ℕ) : ℝ) - 1) * L * Ci := by
          have := cauchyKernelConst_nonneg n
          gcongr; exact (hCi ξ).2
      _ = c₁ * L := by ring
  have hB : ‖cliffordMulCoord (n + 1) (euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε))
      (euclideanCliffordCoordinateEquiv (n + 1) (u ξ))‖ ≤ c₂ * M := by
    refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
    calc M₀ * ‖euclideanCliffordCoordinateEquiv (n + 1)
          (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε)‖ *
          ‖euclideanCliffordCoordinateEquiv (n + 1) (u ξ)‖
        ≤ M₀ * ‖euclideanCliffordCoordinateEquiv (n + 1) 1‖ * M := by
          gcongr
          · exact norm_coord_hypersurfaceCauchyTrunc_one_le D ξ hε
          · exact hM ξ hξ
      _ = c₂ * M := rfl
  calc _ ≤ c₁ * L + c₂ * M := (norm_add_le _ _).trans (add_le_add hA hB)
    _ ≤ max c₁ c₂ * L + max c₁ c₂ * M := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = max c₁ c₂ * (M + L) := by ring

/-- **The truncated Cauchy integrals are uniformly bounded**: there is `C` depending only on the
domain with `‖∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν(ζ) u(ζ) dσ(ζ)‖ ≤ C (M + L)` for every `ξ ∈ ∂Ω`, `ε > 0`
and every `u` with `‖u‖ ≤ M` and Lipschitz constant `L` on `∂Ω` (in coordinates).
The case `ν = 1` of `exists_norm_hypersurfaceCauchyTrunc_le_of_holderOnWith`. -/
theorem exists_norm_hypersurfaceCauchyTrunc_le (hn : 2 ≤ n + 1) : ∃ C, 0 ≤ C ∧
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) (L : ℝ≥0) (M : ℝ),
      LipschitzOnWith L (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary →
      (∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv (n + 1) (u ζ)‖ ≤ M) →
      ∀ ξ ∈ D.boundary, ∀ ε, 0 < ε →
        ‖euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D u ξ ε)‖ ≤
          C * (M + L) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_hypersurfaceCauchyTrunc_le_of_holderOnWith D hn one_pos le_rfl
  exact ⟨C, hC0, fun u L M hu => hC u L M (holderOnWith_one.2 hu)⟩

/-- `C⁺[u](ξ) = ½u(ξ) + ½H[u](ξ) = u(ξ) + G(ξ, ξ)` in coordinates. -/
theorem coord_half_add_half_hypersurfaceHilbert (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1)
        ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ) =
      euclideanCliffordCoordinateEquiv (n + 1) (u ξ) + boundaryKernelDiff D
        (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ := by
  rw [map_add, map_smul, map_smul, coord_hypersurfaceHilbert, smul_add, smul_smul]
  norm_num
  rw [← add_assoc, ← add_smul]
  norm_num

/-- `C⁻[u](ξ) = −½u(ξ) + ½H[u](ξ) = G(ξ, ξ)` in coordinates. -/
theorem coord_neg_half_add_half_hypersurfaceHilbert (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1)
        (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ) =
      boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ := by
  rw [map_add, map_neg, map_smul, map_smul, coord_hypersurfaceHilbert, smul_add, smul_smul]
  norm_num

/-- The nearest-point decomposition near a boundary point: `x ↦ u(x*) + G(x, x*)` tends to
`u(ξ) + G(ξ, ξ)` and `x ↦ G(x, x*)` to `G(ξ, ξ)` as `x → ξ`.
For `u` `ν`-Hölder on `∂Ω` in coordinates, `0 < ν ≤ 1`. -/
theorem tendsto_nearest_decomposition_of_holderOnWith (hn : 2 ≤ n + 1) (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hP : ∀ x, P x ∈ D.boundary) (hPmin : ∀ x, ∀ ζ ∈ D.boundary, ‖x - P x‖ ≤ ‖x - ζ‖)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x (P x)) (𝓝 ξ)
      (𝓝 (boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ)) ∧
    Tendsto (fun x => euclideanCliffordCoordinateEquiv (n + 1) (u (P x))) (𝓝 ξ)
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) (u ξ))) := by
  have hQ := tendsto_nearest_boundaryPairs D hP hPmin hξ
  have h1 := (tendsto_boundaryKernelDiff_of_holderOnWith (B := cliffordMulCoord (n + 1)) hn hν hν1
    (isBoundaryKernel_hypersurfaceCauchyKernel D) hu hξ)
  have h2 := h1.comp hQ
  have hP' : Tendsto P (𝓝 ξ) (𝓝[D.boundary] ξ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hP⟩
    have h3 := (continuous_snd.tendsto (ξ, ξ)).comp (hQ.mono_right nhdsWithin_le_nhds)
    exact h3
  exact ⟨h2, ((hu.continuousOn hν) ξ hξ).tendsto.comp hP'⟩

/-- The nearest-point decomposition near a boundary point: `x ↦ u(x*) + G(x, x*)` tends to
`u(ξ) + G(ξ, ξ)` and `x ↦ G(x, x*)` to `G(ξ, ξ)` as `x → ξ`.
The case `ν = 1` of `tendsto_nearest_decomposition_of_holderOnWith`. -/
theorem tendsto_nearest_decomposition (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {P : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hP : ∀ x, P x ∈ D.boundary) (hPmin : ∀ x, ∀ ζ ∈ D.boundary, ‖x - P x‖ ≤ ‖x - ζ‖)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x (P x)) (𝓝 ξ)
      (𝓝 (boundaryKernelDiff D (cliffordMulCoord (n + 1))
        (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ)) ∧
    Tendsto (fun x => euclideanCliffordCoordinateEquiv (n + 1) (u (P x))) (𝓝 ξ)
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) (u ξ))) :=
  tendsto_nearest_decomposition_of_holderOnWith D hn one_pos le_rfl
    (holderOnWith_one.2 hu) hP hPmin hξ

/-- `𝔢⁻¹ y → ξ` as `y → 𝔢 ξ` within any set. -/
theorem tendsto_euclideanSpaceEquiv_symm_nhdsWithin (s : Set (EuclideanPoint (n + 1)))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    Tendsto (euclideanSpaceEquiv (n + 1)).symm (𝓝[s] (euclideanSpaceEquiv (n + 1) ξ)) (𝓝 ξ) := by
  have := ((euclideanSpaceEquiv (n + 1)).symm.continuous.tendsto
    (euclideanSpaceEquiv (n + 1) ξ)).mono_left (nhdsWithin_le_nhds (s := s))
  rwa [ContinuousLinearEquiv.symm_apply_apply] at this

/-- **The Plemelj–Sokhotzki formula from inside** (3.1): for `u` `ν`-Hölder on `∂Ω` (`0 < ν ≤ 1`)
(coordinates)
and `ξ ∈ ∂Ω`, `C[u](x) → ½u(ξ) + ½H[u](ξ)` as `x → ξ` in `Ω⁺` (unrestricted approach;
in coordinates). -/
theorem tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u))
      (𝓝[domainInner D] (euclideanSpaceEquiv (n + 1) ξ))
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1)
        ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := by
  choose P hP hPmin using exists_nearest_mem_boundary D
  obtain ⟨hG, hf⟩ := tendsto_nearest_decomposition_of_holderOnWith D hn hν hν1 hu hP hPmin hξ
  rw [coord_half_add_half_hypersurfaceHilbert]
  refine ((hf.add hG).comp (tendsto_euclideanSpaceEquiv_symm_nhdsWithin _ ξ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  set x := (euclideanSpaceEquiv (n + 1)).symm y
  have hx : x ∈ D.inner := hy
  have hxb : x ∉ D.boundary := fun h => by
    have h1 : D.ρ x < 0 := hx
    have h2 : D.ρ x = 0 := h
    linarith
  have h := coord_hypersurfaceCauchy_eq_add_of_holderOnWith D hn hν hν1 hu hxb
    (mk_mem_boundaryPairs_of_infDist (hP x) (hPmin x))
  rw [coord_hypersurfaceCauchy_one_of_mem_inner D hx, cliffordMulCoord_one_left,
    ContinuousLinearEquiv.apply_symm_apply] at h
  rw [Function.comp_apply, h]
  exact add_comm _ _

/-- **The Plemelj–Sokhotzki formula from inside** (3.1): for `u` Lipschitz on `∂Ω` (coordinates)
and `ξ ∈ ∂Ω`, `C[u](x) → ½u(ξ) + ½H[u](ξ)` as `x → ξ` in `Ω⁺` (unrestricted approach;
in coordinates).
The case `ν = 1` of `tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith`. -/
theorem tendsto_hypersurfaceCauchy_domainInner (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u))
      (𝓝[domainInner D] (euclideanSpaceEquiv (n + 1) ξ))
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1)
        ((2 : ℝ)⁻¹ • u ξ + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) :=
  tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith D hn one_pos le_rfl
    (holderOnWith_one.2 hu) hξ

/-- **The Plemelj–Sokhotzki formula from outside** (3.2): `C[u](x) → −½u(ξ) + ½H[u](ξ)` as
`x → ξ` in `Ω⁻`.
For `u` `ν`-Hölder on `∂Ω` in coordinates, `0 < ν ≤ 1`. -/
theorem tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u))
      (𝓝[domainOuter D] (euclideanSpaceEquiv (n + 1) ξ))
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1)
        (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := by
  choose P hP hPmin using exists_nearest_mem_boundary D
  obtain ⟨hG, -⟩ := tendsto_nearest_decomposition_of_holderOnWith D hn hν hν1 hu hP hPmin hξ
  rw [coord_neg_half_add_half_hypersurfaceHilbert]
  refine (hG.comp (tendsto_euclideanSpaceEquiv_symm_nhdsWithin _ ξ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  set x := (euclideanSpaceEquiv (n + 1)).symm y
  have hx : x ∈ D.outer := hy
  have hxb : x ∉ D.boundary := fun h => by
    have h1 : 0 < D.ρ x := hx
    have h2 : D.ρ x = 0 := h
    linarith
  have h := coord_hypersurfaceCauchy_eq_add_of_holderOnWith D hn hν hν1 hu hxb
    (mk_mem_boundaryPairs_of_infDist (hP x) (hPmin x))
  rw [coord_hypersurfaceCauchy_one_of_mem_outer D hx, map_zero,
    zero_apply, add_zero, ContinuousLinearEquiv.apply_symm_apply] at h
  rw [Function.comp_apply, h]

/-- **The Plemelj–Sokhotzki formula from outside** (3.2): `C[u](x) → −½u(ξ) + ½H[u](ξ)` as
`x → ξ` in `Ω⁻`.
The case `ν = 1` of `tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith`. -/
theorem tendsto_hypersurfaceCauchy_domainOuter (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (cliffordCoordinates (hypersurfaceCauchy D u))
      (𝓝[domainOuter D] (euclideanSpaceEquiv (n + 1) ξ))
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1)
        (-((2 : ℝ)⁻¹ • u ξ) + (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) :=
  tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith D hn one_pos le_rfl
    (holderOnWith_one.2 hu) hξ

/-- **The Hilbert transform of a `ν`-Hölder density (`0 < ν ≤ 1`) is continuous on `∂Ω`** (in
coordinates). -/
theorem continuousOn_coord_hypersurfaceHilbert_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (fun ξ => euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ))
      D.boundary := by
  intro ξ hξ
  simp only [ContinuousWithinAt, coord_hypersurfaceHilbert]
  have hdiag : Tendsto (fun η : EuclideanSpace ℝ (Fin (n + 1)) => (η, η)) (𝓝[D.boundary] ξ)
      (𝓝[boundaryPairs D] (ξ, ξ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.prodMk continuous_id).tendsto ξ).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun η hη => mk_self_mem_boundaryPairs hη)
  exact ((hu.continuousOn hν) ξ hξ).tendsto.add (((tendsto_boundaryKernelDiff_of_holderOnWith
    (B := cliffordMulCoord (n + 1)) hn hν hν1 (isBoundaryKernel_hypersurfaceCauchyKernel D) hu
    hξ).comp hdiag).const_smul (2 : ℝ))

/-- **The Hilbert transform of a Lipschitz density is continuous on `∂Ω`** (in coordinates).
The case `ν = 1` of `continuousOn_coord_hypersurfaceHilbert_of_holderOnWith`. -/
theorem continuousOn_coord_hypersurfaceHilbert (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (fun ξ => euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ))
      D.boundary :=
  continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn one_pos le_rfl (holderOnWith_one.2 hu)

/-- The Cauchy integral of a `ν`-Hölder density (`0 < ν ≤ 1`) is continuous off the boundary
(coordinates). -/
theorem continuousOn_coord_hypersurfaceCauchy_of_holderOnWith (hn : 2 ≤ n + 1) (hν : 0 < ν)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchy D u)) (domainBoundary D)ᶜ := by
  have h := smoothMonogenicOnNhd_hypersurfaceCauchy D hn
    (D.integrable_of_continuousOn (hu.continuousOn hν))
  exact ((smoothMonogenicOnNhd_iff_of_isOpen (isClosed_domainBoundary D).isOpen_compl).1
    h).1.continuousOn

/-- The Cauchy integral of a Lipschitz density is continuous off the boundary (coordinates).
The case `ν = 1` of `continuousOn_coord_hypersurfaceCauchy_of_holderOnWith`. -/
theorem continuousOn_coord_hypersurfaceCauchy (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchy D u)) (domainBoundary D)ᶜ :=
  continuousOn_coord_hypersurfaceCauchy_of_holderOnWith D hn one_pos (holderOnWith_one.2 hu)

/-- `closure Ω⁺ = Ω⁺ ∪ ∂Ω`. -/
theorem closure_domainInner_eq_union :
    closure (domainInner D) = domainInner D ∪ domainBoundary D := by
  rw [closure_domainInner]
  ext y
  simp only [mem_preimage, mem_ofPred_eq, mem_union, domainInner, domainBoundary,
    SmoothDomain.inner, SmoothDomain.boundary]
  exact le_iff_lt_or_eq

/-- `closure Ω⁻ = Ω⁻ ∪ ∂Ω`. -/
theorem closure_domainOuter_eq_union :
    closure (domainOuter D) = domainOuter D ∪ domainBoundary D := by
  rw [closure_domainOuter]
  ext y
  simp only [mem_preimage, mem_ofPred_eq, mem_union, domainOuter, domainBoundary,
    SmoothDomain.outer, SmoothDomain.boundary]
  rw [le_iff_lt_or_eq, eq_comm]

end Plemelj

/-! ## The Cauchy transforms as continuous extensions -/

section CauchyExtension

open Classical in
/-- The interior extension `C⁺[u]`: `C[u]` in `Ω⁺` (and off `∂Ω`), `½u + ½H[u]` on `∂Ω`. -/
def hypersurfaceCauchyInnerExt {m : ℕ} (D : SmoothDomain m)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (y : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  if (euclideanSpaceEquiv m).symm y ∈ D.boundary then
    (2 : ℝ)⁻¹ • u ((euclideanSpaceEquiv m).symm y) +
      (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ((euclideanSpaceEquiv m).symm y)
  else hypersurfaceCauchy D u y

open Classical in
/-- The exterior extension `C⁻[u]`: `C[u]` in `Ω⁻` (and off `∂Ω`), `−½u + ½H[u]` on `∂Ω`. -/
def hypersurfaceCauchyOuterExt {m : ℕ} (D : SmoothDomain m)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (y : EuclideanPoint m) :
    EuclideanCliffordAlgebra m :=
  if (euclideanSpaceEquiv m).symm y ∈ D.boundary then
    -((2 : ℝ)⁻¹ • u ((euclideanSpaceEquiv m).symm y)) +
      (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ((euclideanSpaceEquiv m).symm y)
  else hypersurfaceCauchy D u y

variable {n : ℕ} (D : SmoothDomain (n + 1))
variable {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L ν : ℝ≥0}

/-- **`C⁺[u]` is continuous on `closure Ω⁺`** (in coordinates), for `u` `ν`-Hölder on `∂Ω` (`0 < ν
≤ 1`). -/
theorem continuousOn_hypersurfaceCauchyInnerExt_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyInnerExt D u))
      (closure (domainInner D)) := by
  have hC := continuousOn_coord_hypersurfaceCauchy_of_holderOnWith D hn hν hu
  have hoff : ∀ y, y ∉ domainBoundary D →
      cliffordCoordinates (hypersurfaceCauchyInnerExt D u) y =
        cliffordCoordinates (hypersurfaceCauchy D u) y := fun y hy => by
    have hy' : (euclideanSpaceEquiv (n + 1)).symm y ∉ D.boundary := hy
    simp [cliffordCoordinates_apply, hypersurfaceCauchyInnerExt, hy']
  have hon : ∀ y, y ∈ domainBoundary D →
      cliffordCoordinates (hypersurfaceCauchyInnerExt D u) y =
        euclideanCliffordCoordinateEquiv (n + 1)
          ((2 : ℝ)⁻¹ • u ((euclideanSpaceEquiv (n + 1)).symm y) +
            (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ((euclideanSpaceEquiv (n + 1)).symm y)) :=
    fun y hy => by
      have hy' : (euclideanSpaceEquiv (n + 1)).symm y ∈ D.boundary := hy
      rw [cliffordCoordinates_apply, hypersurfaceCauchyInnerExt,
        ite_eq_left_of_eq_true _ _ (eq_true hy')]
  rw [closure_domainInner_eq_union]
  rintro y (hy | hy)
  · have hyb : y ∉ domainBoundary D := fun h => by
      have h1 : D.ρ _ < 0 := hy
      have h2 : D.ρ _ = 0 := h
      linarith
    have hopen := (isClosed_domainBoundary D).isOpen_compl
    refine (((hC y hyb).continuousAt (hopen.mem_nhds hyb)).congr ?_).continuousWithinAt
    filter_upwards [hopen.mem_nhds hyb] with z hz
    exact (hoff z hz).symm
  · set ξ := (euclideanSpaceEquiv (n + 1)).symm y
    have hξ : ξ ∈ D.boundary := hy
    have hyξ : y = euclideanSpaceEquiv (n + 1) ξ :=
      (ContinuousLinearEquiv.apply_symm_apply _ _).symm
    refine ContinuousWithinAt.union ?_ ?_
    · rw [ContinuousWithinAt, hon y hy, hyξ]
      refine (tendsto_hypersurfaceCauchy_domainInner_of_holderOnWith D hn hν hν1 hu hξ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine (hoff z fun h => ?_).symm
      have h1 : D.ρ _ < 0 := hz
      have h2 : D.ρ _ = 0 := h
      linarith
    · have hH := continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn hν hν1 hu
      have hf := (hu.continuousOn hν)
      have hmaps : MapsTo (euclideanSpaceEquiv (n + 1)).symm (domainBoundary D) D.boundary :=
        fun z hz => hz
      have hcont : ContinuousOn (fun z => euclideanCliffordCoordinateEquiv (n + 1)
          ((2 : ℝ)⁻¹ • u ((euclideanSpaceEquiv (n + 1)).symm z) +
            (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ((euclideanSpaceEquiv (n + 1)).symm z)))
          (domainBoundary D) := by
        simp only [map_add, map_smul]
        exact ((hf.comp (euclideanSpaceEquiv (n + 1)).symm.continuous.continuousOn hmaps).const_smul
          (2 : ℝ)⁻¹).add ((hH.comp (euclideanSpaceEquiv (n + 1)).symm.continuous.continuousOn
            hmaps).const_smul (2 : ℝ)⁻¹)
      exact (hcont y hy).congr (fun z hz => hon z hz) (hon y hy)

/-- **`C⁺[u]` is continuous on `closure Ω⁺`** (in coordinates), for `u` Lipschitz on `∂Ω`.
The case `ν = 1` of `continuousOn_hypersurfaceCauchyInnerExt_of_holderOnWith`. -/
theorem continuousOn_hypersurfaceCauchyInnerExt (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyInnerExt D u))
      (closure (domainInner D)) :=
  continuousOn_hypersurfaceCauchyInnerExt_of_holderOnWith D hn one_pos le_rfl
    (holderOnWith_one.2 hu)

/-- **`C⁻[u]` is continuous on `closure Ω⁻`** (in coordinates), for `u` `ν`-Hölder on `∂Ω` (`0 < ν
≤ 1`). -/
theorem continuousOn_hypersurfaceCauchyOuterExt_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hu : HolderOnWith L ν
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyOuterExt D u))
      (closure (domainOuter D)) := by
  have hC := continuousOn_coord_hypersurfaceCauchy_of_holderOnWith D hn hν hu
  have hoff : ∀ y, y ∉ domainBoundary D →
      cliffordCoordinates (hypersurfaceCauchyOuterExt D u) y =
        cliffordCoordinates (hypersurfaceCauchy D u) y := fun y hy => by
    have hy' : (euclideanSpaceEquiv (n + 1)).symm y ∉ D.boundary := hy
    simp [cliffordCoordinates_apply, hypersurfaceCauchyOuterExt, hy']
  have hon : ∀ y, y ∈ domainBoundary D →
      cliffordCoordinates (hypersurfaceCauchyOuterExt D u) y =
        euclideanCliffordCoordinateEquiv (n + 1)
          (-((2 : ℝ)⁻¹ • u ((euclideanSpaceEquiv (n + 1)).symm y)) +
            (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ((euclideanSpaceEquiv (n + 1)).symm y)) :=
    fun y hy => by
      have hy' : (euclideanSpaceEquiv (n + 1)).symm y ∈ D.boundary := hy
      rw [cliffordCoordinates_apply, hypersurfaceCauchyOuterExt,
        ite_eq_left_of_eq_true _ _ (eq_true hy')]
  rw [closure_domainOuter_eq_union]
  rintro y (hy | hy)
  · have hyb : y ∉ domainBoundary D := fun h => by
      have h1 : 0 < D.ρ _ := hy
      have h2 : D.ρ _ = 0 := h
      linarith
    have hopen := (isClosed_domainBoundary D).isOpen_compl
    refine (((hC y hyb).continuousAt (hopen.mem_nhds hyb)).congr ?_).continuousWithinAt
    filter_upwards [hopen.mem_nhds hyb] with z hz
    exact (hoff z hz).symm
  · set ξ := (euclideanSpaceEquiv (n + 1)).symm y
    have hξ : ξ ∈ D.boundary := hy
    have hyξ : y = euclideanSpaceEquiv (n + 1) ξ :=
      (ContinuousLinearEquiv.apply_symm_apply _ _).symm
    refine ContinuousWithinAt.union ?_ ?_
    · rw [ContinuousWithinAt, hon y hy, hyξ]
      refine (tendsto_hypersurfaceCauchy_domainOuter_of_holderOnWith D hn hν hν1 hu hξ).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      refine (hoff z fun h => ?_).symm
      have h1 : 0 < D.ρ _ := hz
      have h2 : D.ρ _ = 0 := h
      linarith
    · have hH := continuousOn_coord_hypersurfaceHilbert_of_holderOnWith D hn hν hν1 hu
      have hf := (hu.continuousOn hν)
      have hmaps : MapsTo (euclideanSpaceEquiv (n + 1)).symm (domainBoundary D) D.boundary :=
        fun z hz => hz
      have hcont : ContinuousOn (fun z => euclideanCliffordCoordinateEquiv (n + 1)
          (-((2 : ℝ)⁻¹ • u ((euclideanSpaceEquiv (n + 1)).symm z)) +
            (2 : ℝ)⁻¹ • hypersurfaceHilbert D u ((euclideanSpaceEquiv (n + 1)).symm z)))
          (domainBoundary D) := by
        simp only [map_add, map_neg, map_smul]
        exact (((hf.comp (euclideanSpaceEquiv (n + 1)).symm.continuous.continuousOn
          hmaps).const_smul (2 : ℝ)⁻¹).neg).add ((hH.comp
            (euclideanSpaceEquiv (n + 1)).symm.continuous.continuousOn hmaps).const_smul (2 : ℝ)⁻¹)
      exact (hcont y hy).congr (fun z hz => hon z hz) (hon y hy)

/-- **`C⁻[u]` is continuous on `closure Ω⁻`** (in coordinates), for `u` Lipschitz on `∂Ω`.
The case `ν = 1` of `continuousOn_hypersurfaceCauchyOuterExt_of_holderOnWith`. -/
theorem continuousOn_hypersurfaceCauchyOuterExt (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (cliffordCoordinates (hypersurfaceCauchyOuterExt D u))
      (closure (domainOuter D)) :=
  continuousOn_hypersurfaceCauchyOuterExt_of_holderOnWith D hn one_pos le_rfl
    (holderOnWith_one.2 hu)

/-- **The Cauchy integral is uniformly bounded off the boundary**: there is `C` depending only on
the domain with `‖C[u](x)‖ ≤ C (M + L)` for every `x ∉ ∂Ω` and every `u` with `‖u‖ ≤ M` and
`ν`-Hölder constant `L` on `∂Ω` (in coordinates). -/
theorem exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith (hn : 2 ≤ n + 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1) :
    ∃ C, 0 ≤ C ∧
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) (L : ℝ≥0) (M : ℝ),
      HolderOnWith L ν (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary →
      (∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv (n + 1) (u ζ)‖ ≤ M) →
      ∀ y, y ∉ domainBoundary D →
        ‖cliffordCoordinates (hypersurfaceCauchy D u) y‖ ≤ C * (M + L) := by
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  have hn' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  have hν' : (0 : ℝ) < ν := hν
  have hν1' : (ν : ℝ) ≤ 1 := hν1
  obtain ⟨Ci, hCi0, hCi⟩ := D.exists_integral_rpow_neg_le (Nat.succ_pos n)
    (α := ((n + 1 : ℕ) : ℝ) - 1 - ν) (by linarith) (by linarith)
  set M₀ := ‖cliffordMulCoord (n + 1)‖
  set c₁ := M₀ * cauchyKernelConst n * 2 ^ (((n + 1 : ℕ) : ℝ) - 1) * Ci
  set c₂ := M₀ * ‖euclideanCliffordCoordinateEquiv (n + 1) 1‖
  have hc₁ : 0 ≤ c₁ := by have := cauchyKernelConst_nonneg n; positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  choose P hP hPmin using exists_nearest_mem_boundary D
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, fun u L M hu hM y hy => ?_⟩
  set x := (euclideanSpaceEquiv (n + 1)).symm y
  have hxb : x ∉ D.boundary := hy
  have hp := mk_mem_boundaryPairs_of_infDist (hP x) (hPmin x)
  have h := coord_hypersurfaceCauchy_eq_add_of_holderOnWith D hn hν hν1 hu hxb hp
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  have hA := norm_boundaryKernelDiff_le_of_holderOnWith hn hν hν1 hK hu
    (B := cliffordMulCoord (n + 1))
    (fun x => (hCi x).2) hp
  have hC1 : ‖cliffordCoordinates (hypersurfaceCauchy D fun _ => 1)
      (euclideanSpaceEquiv (n + 1) x)‖ ≤ ‖euclideanCliffordCoordinateEquiv (n + 1) 1‖ := by
    rcases lt_trichotomy (D.ρ x) 0 with h1 | h1 | h1
    · rw [coord_hypersurfaceCauchy_one_of_mem_inner D h1]
    · exact absurd h1 hxb
    · rw [coord_hypersurfaceCauchy_one_of_mem_outer D h1, norm_zero]; exact norm_nonneg _
  have hB : ‖cliffordMulCoord (n + 1) (cliffordCoordinates (hypersurfaceCauchy D fun _ => 1)
      (euclideanSpaceEquiv (n + 1) x)) (euclideanCliffordCoordinateEquiv (n + 1) (u (P x)))‖ ≤
      c₂ * M := by
    refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
    calc _ ≤ M₀ * ‖euclideanCliffordCoordinateEquiv (n + 1) 1‖ * M := by
          gcongr
          exact hM _ (hP x)
      _ = c₂ * M := rfl
  have hA' : ‖boundaryKernelDiff D (cliffordMulCoord (n + 1))
      (fun x ζ => hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x) ζ)
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x (P x)‖ ≤ c₁ * L := by
    refine hA.trans (le_of_eq ?_)
    simp only [c₁, M₀]; ring
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ (hP x))
  calc _ ≤ c₁ * L + c₂ * M := (norm_add_le _ _).trans (add_le_add hA' hB)
    _ ≤ max c₁ c₂ * L + max c₁ c₂ * M :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) L.2)
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hM0)
    _ = max c₁ c₂ * (M + L) := by ring

/-- **The Cauchy integral is uniformly bounded off the boundary**: there is `C` depending only on
the domain with `‖C[u](x)‖ ≤ C (M + L)` for every `x ∉ ∂Ω` and every `u` with `‖u‖ ≤ M` and
Lipschitz constant `L` on `∂Ω` (in coordinates).
The case `ν = 1` of `exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith`. -/
theorem exists_norm_coord_hypersurfaceCauchy_le (hn : 2 ≤ n + 1) : ∃ C, 0 ≤ C ∧
    ∀ (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)) (L : ℝ≥0) (M : ℝ),
      LipschitzOnWith L (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary →
      (∀ ζ ∈ D.boundary, ‖euclideanCliffordCoordinateEquiv (n + 1) (u ζ)‖ ≤ M) →
      ∀ y, y ∉ domainBoundary D →
        ‖cliffordCoordinates (hypersurfaceCauchy D u) y‖ ≤ C * (M + L) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_coord_hypersurfaceCauchy_le_of_holderOnWith D hn one_pos le_rfl
  exact ⟨C, hC0, fun u L M hu => hC u L M (holderOnWith_one.2 hu)⟩

end CauchyExtension

/-! ## The scalar and bivector parts of the Cauchy kernel -/

section KernelSplit

/-- The gradient `∇_ζ ‖ζ − x‖^{2−m} = −(m − 2) ‖ζ − x‖^{−m} (ζ − x)`, `ζ ≠ x`. -/
theorem hasGradientAt_norm_sub_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : ℕ) {x ζ : E} (hζ : ζ ≠ x) :
    HasGradientAt (fun y => ‖y - x‖ ^ (2 - (m : ℝ)))
      ((-((m : ℝ) - 2) * ‖ζ - x‖ ^ (-(m : ℝ))) • (ζ - x)) ζ := by
  have hz : 0 < ‖ζ - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hζ)
  set p : ℝ := (2 - (m : ℝ)) / 2
  have hfun : (fun y => ‖y - x‖ ^ (2 - (m : ℝ))) = fun y => (‖y - x‖ ^ 2) ^ p := by
    funext y
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1; simp only [p]; push_cast; ring
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y => ‖y - x‖ ^ 2) (2 • (innerSL ℝ (ζ - x)).comp
      (ContinuousLinearMap.id ℝ E)) ζ := ((hasFDerivAt_id ζ).sub_const x).norm_sq
  have h2 := h1.rpow_const (p := p) (Or.inl (by positivity))
  convert h2 using 1
  ext w
  simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    real_inner_smul_left, smul_eq_mul, nsmul_eq_mul]
  have hpow : (‖ζ - x‖ ^ 2) ^ (p - 1) = ‖ζ - x‖ ^ (-(m : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1; simp only [p]; push_cast; ring
  rw [hpow]
  simp only [p]
  push_cast
  ring

/-- The scalar coordinate of `1` is `1`. -/
theorem coord_one_empty (m : ℕ) :
    euclideanCliffordCoordinateEquiv m 1 ∅ = 1 := by
  rw [← euclideanCliffordBasis_empty, euclideanCliffordCoordinateEquiv_basis_apply]; simp

/-- A bivector has vanishing scalar coordinate. -/
theorem coord_empty_eq_zero_of_mem_euclideanGrade_two {m : ℕ} {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m 2) : euclideanCliffordCoordinateEquiv m a ∅ = 0 := by
  by_contra h
  have := (mem_euclideanGrade_iff a).1 ha ∅ h
  simp at this

/-- `u ∧ v` has vanishing scalar coordinate. -/
theorem coord_vectorOuter_ι_empty {m : ℕ} (u v : Fin m → ℝ) :
    euclideanCliffordCoordinateEquiv m
      (vectorOuter u (CliffordAlgebra.ι (euclideanQuadraticForm m) v)) ∅ = 0 :=
  coord_empty_eq_zero_of_mem_euclideanGrade_two
    (vectorOuter_mem_euclideanGrade u
      (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ v))

/-- **The Gauss kernel** `k(x, ζ) = ⟪ζ − x, ν(ζ)⟫ / ‖ζ − x‖^m`, the scalar part
`(ζ̄ − x̄) ∘ ν(ζ) / |ζ − x|^m` of the Cauchy kernel; `∂_ν |ζ − x|^{2−m} = −(m − 2) k(x, ζ)`. -/
def gaussKernel {m : ℕ} (D : SmoothDomain m) (x ζ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ⟪ζ - x, D.normal ζ⟫_ℝ * ‖ζ - x‖ ^ (-(m : ℝ))

/-- `∂_ν |ζ − x|^{2−m} = −(m − 2) k(x, ζ)` for `ζ ≠ x`. -/
theorem inner_gradient_norm_sub_rpow_normal {m : ℕ} (D : SmoothDomain m)
    {x ζ : EuclideanSpace ℝ (Fin m)} (hζ : ζ ≠ x) :
    ⟪gradient (fun y => ‖y - x‖ ^ (2 - (m : ℝ))) ζ, D.normal ζ⟫_ℝ =
      -((m : ℝ) - 2) * gaussKernel D x ζ := by
  rw [(hasGradientAt_norm_sub_rpow m hζ).gradient, real_inner_smul_left, gaussKernel]
  ring

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- **The splitting (4.1) of the Cauchy kernel**: for vectors, `E(ζ − x) ν(ζ)` is the scalar
`σ(Sⁿ)⁻¹ k(x, ζ)` plus the bivector `σ(Sⁿ)⁻¹ ((x − ζ) ∧ ν(ζ)) / ‖ζ − x‖^{n+1}`. -/
theorem fundamentalSolution_mul_cliffordNormal (x ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ - euclideanSpaceEquiv (n + 1) x) *
        cliffordNormal D ζ =
      (((sphereMeasure (n + 1)).real univ)⁻¹ * gaussKernel D x ζ) • 1 +
        (((sphereMeasure (n + 1)).real univ)⁻¹ * ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ))) •
          vectorOuter (euclideanSpaceEquiv (n + 1) (x - ζ)) (cliffordNormal D ζ) := by
  have hN : euclideanNormSq (euclideanSpaceEquiv (n + 1) (ζ - x)) = ‖ζ - x‖ ^ 2 := by
    rw [← norm_sq_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]
  have hpow : (‖ζ - x‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2) = ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hxz : euclideanSpaceEquiv (n + 1) (x - ζ) = -euclideanSpaceEquiv (n + 1) (ζ - x) := by
    rw [← map_neg, neg_sub]
  have hinner : -∑ i, euclideanSpaceEquiv (n + 1) (x - ζ) i *
      euclideanSpaceEquiv (n + 1) (D.normal ζ) i = ⟪ζ - x, D.normal ζ⟫_ℝ := by
    rw [hxz, PiLp.inner_apply]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [euclideanSpaceEquiv, mul_comm]
  have hι : CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
        (euclideanSpaceEquiv (n + 1) (ζ - x)) *
      CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
        (euclideanSpaceEquiv (n + 1) (D.normal ζ)) =
      -(CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (euclideanSpaceEquiv (n + 1) (x - ζ)) *
        CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
          (euclideanSpaceEquiv (n + 1) (D.normal ζ))) := by
    rw [hxz, map_neg, neg_mul, neg_neg]
  rw [← map_sub, fundamentalSolution, cauchyKernel_eq_smul_ι, hN, hpow, cliffordNormal,
    smul_smul, smul_mul_assoc, hι, smul_neg, ← neg_smul, ← vectorInner_add_vectorOuter,
    vectorInner_ι, hinner, smul_add, smul_smul, gaussKernel]
  congr 2 <;> ring

/-- The bivector part `((x − ζ) ∧ ν(ζ)) / ‖ζ − x‖^{n+1}` of the Cauchy kernel (`x − ζ` is the
vector of `ζ̄ − x̄`). -/
def cauchyBivectorKernel (x ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanCliffordAlgebra (n + 1) :=
  ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ)) •
    vectorOuter (euclideanSpaceEquiv (n + 1) (x - ζ)) (cliffordNormal D ζ)

/-- `E(ζ − x) ν(ζ) = σ(Sⁿ)⁻¹ (k(x, ζ) + bivector part)`. -/
theorem fundamentalSolution_mul_cliffordNormal_eq (x ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ - euclideanSpaceEquiv (n + 1) x) *
        cliffordNormal D ζ =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • (gaussKernel D x ζ • (1 : EuclideanCliffordAlgebra
        (n + 1)) + cauchyBivectorKernel D x ζ) := by
  rw [fundamentalSolution_mul_cliffordNormal, cauchyBivectorKernel, smul_add, smul_smul,
    smul_smul]

/-- The bivector part has vanishing scalar coordinate, also after a right multiplication by a
scalar. -/
theorem coord_cauchyBivectorKernel_mul_smul_one_empty (x ζ : EuclideanSpace ℝ (Fin (n + 1)))
    (c : ℝ) : euclideanCliffordCoordinateEquiv (n + 1)
      (cauchyBivectorKernel D x ζ * (c • 1)) ∅ = 0 := by
  rw [mul_smul_comm, mul_one, cauchyBivectorKernel, smul_smul, map_smul, Pi.smul_apply,
    cliffordNormal, coord_vectorOuter_ι_empty, smul_zero]

/-- The Gauss kernel is measurable in `ζ`. -/
theorem measurable_gaussKernel (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Measurable (gaussKernel D x) := by
  have hν : Measurable D.normal :=
    (D.continuous_gradient.measurable.norm.inv).smul D.continuous_gradient.measurable
  exact (Measurable.inner (measurable_id.sub_const x) hν).mul
    ((measurable_id.sub_const x).norm.pow_const _)

/-- `k(x, ζ) = ⟪(ζ − x)/‖ζ − x‖^{n+1}, ν(ζ)⟫`. -/
theorem gaussKernel_eq_inner (x ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    gaussKernel D x ζ = ⟪(‖ζ - x‖ ^ (n + 1))⁻¹ • (ζ - x), D.normal ζ⟫_ℝ := by
  rw [gaussKernel, real_inner_smul_left, inv_norm_pow_eq_rpow, mul_comm]

/-- **The Gauss kernel is of Calderón type.** -/
theorem isBoundaryKernel_gaussKernel :
    IsBoundaryKernel D (gaussKernel D) (2 ^ (n + 1) + (n + 1 : ℕ) * 6 ^ (n + 1)) := by
  have hone : (1 : ℝ) ≤ 2 ^ (n + 1) + (n + 1 : ℕ) * 6 ^ (n + 1) := by
    have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ (n + 1 : ℕ) * 6 ^ (n + 1) := by positivity
    linarith
  refine ⟨by positivity, fun x => (measurable_gaussKernel D x).aestronglyMeasurable,
    fun x ζ hζx => ?_, fun x y ζ hxy => ?_⟩
  · have hz : ζ - x ≠ 0 := sub_ne_zero.2 hζx
    rw [Real.norm_eq_abs, gaussKernel_eq_inner, ← norm_div_norm_pow_eq_rpow (n + 1) hz,
      ← norm_inv_norm_pow_smul]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖(‖ζ - x‖ ^ (n + 1))⁻¹ • (ζ - x)‖ * ‖D.normal ζ‖ ≤
          ‖(‖ζ - x‖ ^ (n + 1))⁻¹ • (ζ - x)‖ * 1 :=
        mul_le_mul_of_nonneg_left (D.norm_normal_le ζ) (norm_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact le_mul_of_one_le_left (norm_nonneg _) hone
  · rcases eq_or_ne ζ y with rfl | hζy
    · have : x = ζ := by
        rw [sub_self, norm_zero] at hxy
        exact sub_eq_zero.1 (norm_eq_zero.1 (by linarith [norm_nonneg (x - ζ)]))
      subst this; simp
    have hb : ζ - y ≠ 0 := sub_ne_zero.2 hζy
    have hab : (ζ - x) - (ζ - y) = y - x := by abel
    have hF := norm_inv_norm_pow_smul_sub_le (n + 1) hb
      (a := ζ - x) (by rw [hab, norm_sub_rev]; exact hxy)
    rw [hab, norm_sub_rev y x] at hF
    rw [Real.norm_eq_abs, gaussKernel_eq_inner, gaussKernel_eq_inner, ← inner_sub_left,
      ← inv_norm_pow_eq_rpow]
    refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (D.norm_normal_le ζ)).trans ?_
    refine hF.trans (le_of_eq ?_)
    rw [div_eq_mul_inv]

/-- **The Gauss kernel on the boundary is weakly singular**: `|k(ξ, ζ)| ≤ C ‖ζ − ξ‖^{2−(n+1)}`
for `ξ, ζ ∈ ∂Ω`, `ζ ≠ ξ` (the boundary is curved at most quadratically). -/
theorem exists_abs_gaussKernel_le : ∃ C, 0 < C ∧ ∀ ξ ∈ D.boundary, ∀ ζ ∈ D.boundary, ζ ≠ ξ →
    |gaussKernel D ξ ζ| ≤ C * ‖ζ - ξ‖ ^ (-(((n + 1 : ℕ) : ℝ) - 2)) := by
  obtain ⟨C, hC, h⟩ := D.exists_abs_inner_normal_le
  refine ⟨C, hC, fun ξ hξ ζ hζ hne => ?_⟩
  have hpos : 0 < ‖ζ - ξ‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := h ξ hξ ζ hζ
  rw [real_inner_comm, ← neg_sub, inner_neg_left, abs_neg, norm_neg] at h1
  rw [gaussKernel, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖ζ - ξ‖ ^ (-((n + 1 : ℕ) : ℝ)))]
  calc |⟪ζ - ξ, D.normal ζ⟫_ℝ| * ‖ζ - ξ‖ ^ (-((n + 1 : ℕ) : ℝ)) ≤
        C * ‖ζ - ξ‖ ^ 2 * ‖ζ - ξ‖ ^ (-((n + 1 : ℕ) : ℝ)) := by gcongr
    _ = C * ‖ζ - ξ‖ ^ (-(((n + 1 : ℕ) : ℝ) - 2)) := by
        rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hpos]
        congr 2; push_cast; ring

/-- The Gauss kernel at a boundary point is `σ`-integrable, `n + 1 ≥ 2`. -/
theorem integrable_gaussKernel (hn : 2 ≤ n + 1) {ξ : EuclideanSpace ℝ (Fin (n + 1))}
    (hξ : ξ ∈ D.boundary) : Integrable (gaussKernel D ξ) D.surfaceMeasure := by
  obtain ⟨C, hC, h⟩ := exists_abs_gaussKernel_le D
  have hn' : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨Ci, -, hCi⟩ := D.exists_integral_rpow_neg_le (Nat.succ_pos n)
    (α := ((n + 1 : ℕ) : ℝ) - 2) (by linarith) (by linarith)
  refine Integrable.mono' ((hCi ξ).1.const_mul C)
    (measurable_gaussKernel D ξ).aestronglyMeasurable ?_
  have hae : ∀ᵐ ζ ∂D.surfaceMeasure, ζ ≠ ξ :=
    measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hn ξ)
  filter_upwards [D.ae_mem_boundary, hae] with ζ hζ hne
  rw [Real.norm_eq_abs]
  exact h ξ hξ ζ hζ hne

/-- The Gauss kernel is continuous on the boundary for `x` off the boundary. -/
theorem continuousOn_gaussKernel {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ D.boundary) :
    ContinuousOn (gaussKernel D x) D.boundary := by
  show ContinuousOn (fun ζ => ⟪ζ - x, D.normal ζ⟫_ℝ * ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ))) D.boundary
  have hν : ContinuousOn D.normal D.boundary :=
    D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero _ hζ
  have h1 : Continuous fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => ζ - x := by fun_prop
  refine (h1.continuousOn.inner hν).mul ?_
  intro ζ hζ
  have hne : ‖ζ - x‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hx (h ▸ hζ))
  have h2 : ContinuousAt (fun t : ℝ => t ^ (-((n + 1 : ℕ) : ℝ))) ‖ζ - x‖ :=
    Real.continuousAt_rpow_const _ _ (Or.inl hne)
  exact (ContinuousAt.comp (f := fun ζ => ‖ζ - x‖) h2 h1.norm.continuousAt).continuousWithinAt

end KernelSplit

/-! ## The splitting of the Cauchy integral and Gauss's integral -/

section GaussIntegral

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- The integrand of a Cauchy integral, split: `E(ζ − x) ν(ζ) c = σ(Sⁿ)⁻¹ (k(x, ζ) c + b(x, ζ) c)`
in coordinates, `b` the bivector part. -/
theorem coord_fundamentalSolution_mul_mul_eq (x ζ : EuclideanSpace ℝ (Fin (n + 1)))
    (c : EuclideanCliffordAlgebra (n + 1)) :
    euclideanCliffordCoordinateEquiv (n + 1) (fundamentalSolution (n + 1)
      (euclideanSpaceEquiv (n + 1) ζ - euclideanSpaceEquiv (n + 1) x) * cliffordNormal D ζ * c) =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • (gaussKernel D x ζ •
        euclideanCliffordCoordinateEquiv (n + 1) c +
        euclideanCliffordCoordinateEquiv (n + 1) (cauchyBivectorKernel D x ζ * c)) := by
  rw [fundamentalSolution_mul_cliffordNormal_eq, smul_mul_assoc, add_mul, smul_mul_assoc,
    one_mul, map_smul, map_add, map_smul]

/-- `(∫ F)_A = ∫ F_A`. -/
theorem integral_coord_apply {F : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordCoordinates (n + 1)} (hF : Integrable F D.surfaceMeasure)
    (A : Finset (Fin (n + 1))) :
    (∫ ζ, F ζ ∂D.surfaceMeasure) A = ∫ ζ, F ζ A ∂D.surfaceMeasure :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) A).integral_comp_comm
    hF).symm

/-- The integrand `E(ζ − x) ν(ζ) u(ζ)` is integrable for `x` off the boundary. -/
theorem integrable_coord_fundamentalSolution_mul_mul {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    Integrable (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (fundamentalSolution (n + 1)
      (euclideanSpaceEquiv (n + 1) ζ - euclideanSpaceEquiv (n + 1) x) * cliffordNormal D ζ * u ζ))
      D.surfaceMeasure := by
  have hK : ContinuousOn (hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) x))
      D.boundary :=
    (continuousOn_hypersurfaceCauchyKernel D).comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun ζ hζ => ⟨fun h' => hx ((mem_domainBoundary_euclideanSpaceEquiv D).1 h'), hζ⟩)
      (f := fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => (euclideanSpaceEquiv (n + 1) x, ζ))
  have hc : ContinuousOn (fun ζ => cliffordMulCoord (n + 1) (hypersurfaceCauchyKernel D
      (euclideanSpaceEquiv (n + 1) x) ζ) (euclideanCliffordCoordinateEquiv (n + 1) (u ζ)))
      D.boundary :=
    ((cliffordMulCoord (n + 1)).continuous.comp_continuousOn hK).clm_apply hu
  have h := D.integrable_of_continuousOn hc
  refine h.congr (Eventually.of_forall fun ζ => ?_)
  exact (coord_fundamentalSolution_mul_mul D _ ζ _).symm

/-- **The splitting (4.1) of the Cauchy integral** into the double-layer part and the bivector
part: `C[u](x) = σ(Sⁿ)⁻¹ ∫ k(x, ζ) u(ζ) dσ + σ(Sⁿ)⁻¹ ∫ ((x − ζ) ∧ ν(ζ)) u(ζ)/‖ζ − x‖^{n+1} dσ`
for `x ∉ ∂Ω` and `u` continuous on `∂Ω` (in coordinates). -/
theorem coord_hypersurfaceCauchy_eq_split {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    cliffordCoordinates (hypersurfaceCauchy D u) (euclideanSpaceEquiv (n + 1) x) =
      ((sphereMeasure (n + 1)).real univ)⁻¹ • ((∫ ζ, gaussKernel D x ζ •
        euclideanCliffordCoordinateEquiv (n + 1) (u ζ) ∂D.surfaceMeasure) +
        ∫ ζ, euclideanCliffordCoordinateEquiv (n + 1) (cauchyBivectorKernel D x ζ * u ζ)
          ∂D.surfaceMeasure) := by
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hE := integrable_coord_fundamentalSolution_mul_mul D hx hu
  have h1 : Integrable (fun ζ => gaussKernel D x ζ •
      euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.surfaceMeasure :=
    D.integrable_of_continuousOn ((continuousOn_gaussKernel D hx).smul hu)
  have h2 : Integrable (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
      (cauchyBivectorKernel D x ζ * u ζ)) D.surfaceMeasure := by
    refine ((hE.smul a).sub h1).congr (Eventually.of_forall fun ζ => ?_)
    have haa : a * ((sphereMeasure (n + 1)).real univ)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [Pi.sub_apply, Pi.smul_apply, coord_fundamentalSolution_mul_mul_eq, smul_smul, haa]
    module
  rw [cliffordCoordinates_hypersurfaceCauchy, ← integral_add h1 h2, ← integral_smul]
  exact integral_congr_ae (Eventually.of_forall fun ζ =>
    coord_fundamentalSolution_mul_mul_eq D x ζ _)

/-- The scalar coordinate of the bivector integrand vanishes. -/
theorem integral_coord_cauchyBivectorKernel_empty (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ ζ, euclideanCliffordCoordinateEquiv (n + 1) (cauchyBivectorKernel D x ζ * 1) ∅
      ∂D.surfaceMeasure = 0 := by
  refine (integral_congr_ae (Eventually.of_forall fun ζ => ?_)).trans (integral_zero _ _)
  have := coord_cauchyBivectorKernel_mul_smul_one_empty D x ζ 1
  rwa [one_smul] at this

open Classical in
/-- **Gauss's integral and the vanishing of the bivector integral off the boundary** (4.2)–(4.4):
for `x ∉ ∂Ω`, `∫ k(x, ζ) dσ = σ(Sⁿ)` in `Ω⁺`, `0` in `Ω⁻`, and
`∫ ((x − ζ) ∧ ν(ζ))/‖ζ − x‖^{n+1} dσ = 0`. -/
theorem integral_gaussKernel_and_bivector {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    ∫ ζ, gaussKernel D x ζ ∂D.surfaceMeasure =
        (if x ∈ D.inner then (sphereMeasure (n + 1)).real univ else 0) ∧
      ∫ ζ, euclideanCliffordCoordinateEquiv (n + 1) (cauchyBivectorKernel D x ζ)
        ∂D.surfaceMeasure = 0 := by
  classical
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hsplit := coord_hypersurfaceCauchy_eq_split D hx (u := fun _ => 1) continuousOn_const
  have hgi : Integrable (gaussKernel D x) D.surfaceMeasure :=
    D.integrable_of_continuousOn (continuousOn_gaussKernel D hx)
  have hbi : Integrable (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
      (cauchyBivectorKernel D x ζ * 1)) D.surfaceMeasure := by
    have h1 : Integrable (fun ζ => gaussKernel D x ζ •
        euclideanCliffordCoordinateEquiv (n + 1) (1 : EuclideanCliffordAlgebra (n + 1)))
        D.surfaceMeasure := hgi.smul_const _
    refine (((integrable_coord_fundamentalSolution_mul_mul D hx (u := fun _ => 1)
      continuousOn_const).smul a).sub h1).congr (Eventually.of_forall fun ζ => ?_)
    have haa : a * ((sphereMeasure (n + 1)).real univ)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [Pi.sub_apply, Pi.smul_apply, coord_fundamentalSolution_mul_mul_eq, smul_smul, haa]
    module
  rw [integral_smul_const] at hsplit
  set V := ∫ ζ, euclideanCliffordCoordinateEquiv (n + 1) (cauchyBivectorKernel D x ζ * 1)
    ∂D.surfaceMeasure
  have hV0 : V ∅ = 0 := by
    simp only [V]
    rw [integral_coord_apply D hbi]; exact integral_coord_cauchyBivectorKernel_empty D x
  have hC : cliffordCoordinates (hypersurfaceCauchy D fun _ => 1) (euclideanSpaceEquiv (n + 1) x)
      = (if x ∈ D.inner then (1 : ℝ) else 0) • euclideanCliffordCoordinateEquiv (n + 1) 1 := by
    split_ifs with h
    · rw [one_smul, coord_hypersurfaceCauchy_one_of_mem_inner D h]
    · have hout : x ∈ D.outer := by
        have h1 : ¬ D.ρ x < 0 := h
        have h2 : D.ρ x ≠ 0 := hx
        show 0 < D.ρ x
        rcases lt_or_gt_of_ne h2 with h3 | h3
        · exact absurd h3 h1
        · exact h3
      rw [zero_smul, coord_hypersurfaceCauchy_one_of_mem_outer D hout]
  rw [hC] at hsplit
  have hcoord := congrFun hsplit ∅
  simp only [Pi.smul_apply, Pi.add_apply, coord_one_empty, smul_eq_mul, mul_one, hV0,
    add_zero] at hcoord
  have hgauss : ∫ ζ, gaussKernel D x ζ ∂D.surfaceMeasure = (if x ∈ D.inner then a else 0) := by
    by_cases h : x ∈ D.inner
    · simp only [h, ite_true] at hcoord ⊢
      have := congrArg (fun t => a * t) hcoord
      simp only [a] at this ⊢
      rw [mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul] at this
      exact this.symm
    · simp only [h, ite_false] at hcoord ⊢
      have := mul_eq_zero.1 hcoord.symm
      exact this.resolve_left (inv_ne_zero ha)
  refine ⟨hgauss, ?_⟩
  have hV : V = 0 := by
    have h2 : (if x ∈ D.inner then (1 : ℝ) else 0) • euclideanCliffordCoordinateEquiv (n + 1) 1 =
        a⁻¹ • ((if x ∈ D.inner then a else 0) • euclideanCliffordCoordinateEquiv (n + 1) 1 +
          V) := by
      rw [← hgauss]; exact hsplit
    rw [smul_add, smul_smul] at h2
    have h3 : a⁻¹ * (if x ∈ D.inner then a else 0) = (if x ∈ D.inner then (1 : ℝ) else 0) := by
      split_ifs
      · exact inv_mul_cancel₀ ha
      · exact mul_zero _
    rw [h3, left_eq_add, smul_eq_zero] at h2
    exact h2.resolve_left (inv_ne_zero ha)
  simpa [V] using hV

open Classical in
/-- **Gauss's integral (4.3)–(4.4)**: `∫_{∂Ω} ∂_ν |ζ − x|^{2−(n+1)} dσ(ζ) = −(n − 1) σ(Sⁿ)` for
`x ∈ Ω⁺` and `0` for `x ∈ Ω⁻`. -/
theorem integral_inner_gradient_norm_sub_rpow_normal {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    ∫ ζ, ⟪gradient (fun y => ‖y - x‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ
        ∂D.surfaceMeasure =
      if x ∈ D.inner then -(((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ
      else 0 := by
  classical
  have h := (integral_gaussKernel_and_bivector D hx).1
  have heq : ∫ ζ, ⟪gradient (fun y => ‖y - x‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ
      ∂D.surfaceMeasure =
        ∫ ζ, -(((n + 1 : ℕ) : ℝ) - 2) * gaussKernel D x ζ ∂D.surfaceMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    exact inner_gradient_norm_sub_rpow_normal D fun h => hx (h ▸ hζ)
  rw [heq, integral_const_mul, h]
  split_ifs <;> ring

/-- `(−v) ∧ a = −(v ∧ a)`. -/
theorem vectorOuter_neg {m : ℕ} (v : Fin m → ℝ) (a : EuclideanCliffordAlgebra m) :
    vectorOuter (-v) a = -vectorOuter v a := by
  simp only [vectorOuter, map_neg, neg_mul, mul_neg, ← neg_add, smul_neg]

/-- **(4.2)**: `∫_{∂Ω} ((ζ − x) ∧ ν(ζ))/|ζ − x|^{n+1} dσ(ζ) = 0` for `x ∉ ∂Ω` (coordinates). -/
theorem integral_vectorOuter_normal_eq_zero {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∉ D.boundary) :
    ∫ ζ, ‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ)) • euclideanCliffordCoordinateEquiv (n + 1)
      (vectorOuter (euclideanSpaceEquiv (n + 1) (ζ - x)) (cliffordNormal D ζ)) ∂D.surfaceMeasure
      = 0 := by
  have h := (integral_gaussKernel_and_bivector D hx).2
  rw [← neg_eq_zero, ← integral_neg, ← h]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  show -(‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ)) • euclideanCliffordCoordinateEquiv (n + 1)
      (vectorOuter (euclideanSpaceEquiv (n + 1) (ζ - x)) (cliffordNormal D ζ))) =
    euclideanCliffordCoordinateEquiv (n + 1) (‖ζ - x‖ ^ (-((n + 1 : ℕ) : ℝ)) •
      vectorOuter (euclideanSpaceEquiv (n + 1) (x - ζ)) (cliffordNormal D ζ))
  rw [map_smul, ← smul_neg, ← map_neg, ← vectorOuter_neg, ← map_neg, neg_sub]

end GaussIntegral

/-! ## Gauss's integral at a boundary point and the principal value of the bivector part -/

section GaussBoundary

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- `(∫ F dμ)_A = ∫ F_A dμ` for any measure. -/
theorem integral_apply_coord {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1)}
    (hF : Integrable F μ) (A : Finset (Fin (n + 1))) :
    (∫ ζ, F ζ ∂μ) A = ∫ ζ, F ζ A ∂μ :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) A).integral_comp_comm
    hF).symm

/-- A function bounded on `∂Ω ∩ {‖ζ − ξ‖ > ε}` is integrable there. -/
theorem integrableOn_lt_norm_sub_of_bound {Y : Type*} [NormedAddCommGroup Y]
    {g : EuclideanSpace ℝ (Fin (n + 1)) → Y} (hg : AEStronglyMeasurable g D.surfaceMeasure)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) (ε : ℝ) {C : ℝ}
    (hC : ∀ ζ ∈ D.boundary, ε < ‖ζ - ξ‖ → ‖g ζ‖ ≤ C) :
    IntegrableOn g {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure := by
  refine Integrable.mono' (integrable_const C) hg.restrict ?_
  filter_upwards [ae_restrict_mem (measurableSet_lt_norm_sub ξ ε),
    ae_restrict_of_ae D.ae_mem_boundary] with ζ hζ hb
  exact hC ζ hb hζ

/-- **The truncated splitting at a boundary point**: for `ξ ∈ ∂Ω`, `ε > 0` and `u` continuous on
`∂Ω`, `∫_{‖ζ − ξ‖ > ε} E(ζ − ξ) ν u dσ = σ(Sⁿ)⁻¹ (∫_{‖ζ − ξ‖ > ε} k(ξ, ζ) u dσ +
∫_{‖ζ − ξ‖ > ε} b(ξ, ζ) u dσ)` (coordinates), with both truncated integrands integrable. -/
theorem coord_hypersurfaceCauchyTrunc_eq_split {u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun ζ => gaussKernel D ξ ζ • euclideanCliffordCoordinateEquiv (n + 1) (u ζ))
        {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure ∧
      IntegrableOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
        (cauchyBivectorKernel D ξ ζ * u ζ)) {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure ∧
      euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceCauchyTrunc D u ξ ε) =
        ((sphereMeasure (n + 1)).real univ)⁻¹ • ((∫ ζ in {ζ | ε < ‖ζ - ξ‖}, gaussKernel D ξ ζ •
          euclideanCliffordCoordinateEquiv (n + 1) (u ζ) ∂D.surfaceMeasure) +
          ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, euclideanCliffordCoordinateEquiv (n + 1)
            (cauchyBivectorKernel D ξ ζ * u ζ) ∂D.surfaceMeasure) := by
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  obtain ⟨Mu, hMu⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hu
  have hK := isBoundaryKernel_hypersurfaceCauchyKernel D
  have hG := isBoundaryKernel_gaussKernel D
  have hum := SmoothDomain.aestronglyMeasurable_of_continuousOn hu
  have hne : ∀ ζ, ε < ‖ζ - ξ‖ → ζ ≠ ξ := fun ζ h h' => by
    rw [h', sub_self, norm_zero] at h; linarith
  have hpow : ∀ ζ, ε < ‖ζ - ξ‖ → ‖ζ - ξ‖ ^ (1 - ((n + 1 : ℕ) : ℝ)) ≤
      ε ^ (1 - ((n + 1 : ℕ) : ℝ)) := fun ζ h =>
    Real.rpow_le_rpow_of_nonpos hε h.le (by push_cast; linarith)
  have hE : IntegrableOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
      (fundamentalSolution (n + 1) (euclideanSpaceEquiv (n + 1) ζ - euclideanSpaceEquiv (n + 1) ξ) *
        cliffordNormal D ζ * u ζ)) {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure := by
    refine integrableOn_lt_norm_sub_of_bound D ?_ ξ ε
      (C := ‖cliffordMulCoord (n + 1)‖ * (cauchyKernelConst n * ε ^ (1 - ((n + 1 : ℕ) : ℝ))) * Mu)
      fun ζ hζ hζε => ?_
    · refine ((cliffordMulCoord (n + 1)).aestronglyMeasurable_comp₂
        (aestronglyMeasurable_hypersurfaceCauchyKernel D (euclideanSpaceEquiv (n + 1) ξ) _)
        hum).congr
        (Eventually.of_forall fun ζ => ?_)
      exact (coord_fundamentalSolution_mul_mul D _ ζ _).symm
    · rw [coord_fundamentalSolution_mul_mul]
      refine ((cliffordMulCoord (n + 1)).le_opNorm₂ _ _).trans ?_
      have hK' := (hK.norm_le ξ ζ (hne ζ hζε)).trans
        (mul_le_mul_of_nonneg_left (hpow ζ hζε) hK.nonneg)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hK' (norm_nonneg (cliffordMulCoord (n + 1))))
        (hMu ζ hζ) (norm_nonneg _)
        (mul_nonneg (norm_nonneg (cliffordMulCoord (n + 1))) ((norm_nonneg _).trans hK'))
  have h1 : IntegrableOn (fun ζ => gaussKernel D ξ ζ •
      euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure := by
    refine integrableOn_lt_norm_sub_of_bound D
      ((measurable_gaussKernel D ξ).aestronglyMeasurable.smul hum) ξ ε
      (C := (2 ^ (n + 1) + (n + 1 : ℕ) * 6 ^ (n + 1)) * ε ^ (1 - ((n + 1 : ℕ) : ℝ)) * Mu)
      fun ζ hζ hζε => ?_
    show ‖gaussKernel D ξ ζ • euclideanCliffordCoordinateEquiv (n + 1) (u ζ)‖ ≤ _
    rw [norm_smul]
    have hG' := (hG.norm_le ξ ζ (hne ζ hζε)).trans
      (mul_le_mul_of_nonneg_left (hpow ζ hζε) hG.nonneg)
    exact mul_le_mul hG' (hMu ζ hζ) (norm_nonneg _) ((norm_nonneg _).trans hG')
  have h2 : IntegrableOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
      (cauchyBivectorKernel D ξ ζ * u ζ)) {ζ | ε < ‖ζ - ξ‖} D.surfaceMeasure := by
    refine ((hE.smul a).sub h1).congr (Eventually.of_forall fun ζ => ?_)
    have haa : a * ((sphereMeasure (n + 1)).real univ)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [Pi.sub_apply, Pi.smul_apply, coord_fundamentalSolution_mul_mul_eq, smul_smul, haa]
    module
  refine ⟨h1, h2, ?_⟩
  rw [coord_hypersurfaceCauchyTrunc, ← integral_add h1 h2, ← integral_smul]
  exact setIntegral_congr_fun (measurableSet_lt_norm_sub ξ ε) fun ζ _ =>
    coord_fundamentalSolution_mul_mul_eq D ξ ζ _

/-- **Gauss's integral at a boundary point (4.6)**, `k` form: `∫_{∂Ω} k(ξ, ζ) dσ(ζ) = σ(Sⁿ)/2`
for `ξ ∈ ∂Ω`, `n + 1 ≥ 2` — the scalar part of the principal value `½` of `C[1]`. -/
theorem integral_gaussKernel_of_mem_boundary (hn : 2 ≤ n + 1)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, gaussKernel D ξ ζ ∂D.surfaceMeasure = (sphereMeasure (n + 1)).real univ / 2 := by
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hlim1 := ((continuous_apply (∅ : Finset (Fin (n + 1)))).tendsto _).comp
    (tendsto_hypersurfaceCauchyTrunc_one D hξ)
  have hlim2 := ((tendsto_setIntegral_lt_norm_sub hn (integrable_gaussKernel D hn hξ) ξ).const_mul
    a⁻¹)
  have heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), (euclideanCliffordCoordinateEquiv (n + 1)
      (hypersurfaceCauchyTrunc D (fun _ => 1) ξ ε)) ∅ =
      a⁻¹ * ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, gaussKernel D ξ ζ ∂D.surfaceMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨h1, h2, h3⟩ := coord_hypersurfaceCauchyTrunc_eq_split D (u := fun _ => 1)
      continuousOn_const ξ hε
    rw [h3, Pi.smul_apply, Pi.add_apply, integral_apply_coord h1, integral_apply_coord h2]
    have h0 : ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, euclideanCliffordCoordinateEquiv (n + 1)
        (cauchyBivectorKernel D ξ ζ) ∅ ∂D.surfaceMeasure = 0 := by
      refine (integral_congr_ae (Eventually.of_forall fun ζ => ?_)).trans (integral_zero _ _)
      have := coord_cauchyBivectorKernel_mul_smul_one_empty D ξ ζ 1
      rwa [one_smul, mul_one] at this
    simp only [Pi.smul_apply, coord_one_empty, smul_eq_mul, mul_one, h0, add_zero]
    rfl
  have hval := tendsto_nhds_unique (hlim1.congr' heq) hlim2
  rw [map_smul, Pi.smul_apply, coord_one_empty, smul_eq_mul, mul_one] at hval
  field_simp at hval ⊢
  linarith

/-- **Gauss's integral at a boundary point (4.6)**:
`∫_{∂Ω} ∂_ν |ζ − ξ|^{2−(n+1)} dσ(ζ) = −½ (n − 1) σ(Sⁿ)` for `ξ ∈ ∂Ω`. -/
theorem integral_inner_gradient_norm_sub_rpow_normal_of_mem_boundary (hn : 2 ≤ n + 1)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, ⟪gradient (fun y => ‖y - ξ‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ
        ∂D.surfaceMeasure =
      -(2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) := by
  have heq : ∫ ζ, ⟪gradient (fun y => ‖y - ξ‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ
      ∂D.surfaceMeasure =
        ∫ ζ, -(((n + 1 : ℕ) : ℝ) - 2) * gaussKernel D ξ ζ ∂D.surfaceMeasure := by
    refine integral_congr_ae ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hn ξ)] with ζ hζ
    exact inner_gradient_norm_sub_rpow_normal D hζ
  rw [heq, integral_const_mul, integral_gaussKernel_of_mem_boundary D hn hξ]
  ring

/-- **The principal value of the bivector part of `C[1]` vanishes (4.5)**: for `ξ ∈ ∂Ω`,
`∫_{‖ζ − ξ‖ > ε} ((ζ − ξ) ∧ ν(ζ))/‖ζ − ξ‖^{n+1} dσ(ζ) → 0` as `ε → 0+` (coordinates). -/
theorem tendsto_setIntegral_vectorOuter_normal (hn : 2 ≤ n + 1)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, ‖ζ - ξ‖ ^ (-((n + 1 : ℕ) : ℝ)) •
      euclideanCliffordCoordinateEquiv (n + 1)
        (vectorOuter (euclideanSpaceEquiv (n + 1) (ζ - ξ)) (cliffordNormal D ζ)) ∂D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hlim1 := (tendsto_hypersurfaceCauchyTrunc_one D hξ).const_smul a
  have hlim2 := (tendsto_setIntegral_lt_norm_sub hn (integrable_gaussKernel D hn hξ) ξ).smul_const
    (euclideanCliffordCoordinateEquiv (n + 1) 1)
  have hlim := hlim2.sub hlim1
  rw [integral_gaussKernel_of_mem_boundary D hn hξ, map_smul, smul_smul,
    show a / 2 = a * 2⁻¹ by ring, sub_self] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨h1, h2, h3⟩ := coord_hypersurfaceCauchyTrunc_eq_split D (u := fun _ => 1)
    continuousOn_const ξ hε
  rw [h3, smul_smul, mul_inv_cancel₀ ha, one_smul, ← integral_smul_const]
  rw [show (∫ ζ in {ζ | ε < ‖ζ - ξ‖}, gaussKernel D ξ ζ • euclideanCliffordCoordinateEquiv
    (n + 1) (1 : EuclideanCliffordAlgebra (n + 1)) ∂D.surfaceMeasure) = ∫ ζ in {ζ | ε < ‖ζ - ξ‖},
      gaussKernel D ξ ζ • euclideanCliffordCoordinateEquiv (n + 1) 1 ∂D.surfaceMeasure from rfl,
    sub_add_cancel_left, ← integral_neg]
  refine setIntegral_congr_fun (measurableSet_lt_norm_sub ξ ε) fun ζ _ => ?_
  show -euclideanCliffordCoordinateEquiv (n + 1) (‖ζ - ξ‖ ^ (-((n + 1 : ℕ) : ℝ)) •
      vectorOuter (euclideanSpaceEquiv (n + 1) (ξ - ζ)) (cliffordNormal D ζ) * 1) = _
  rw [mul_one, map_smul, ← smul_neg, ← map_neg, ← vectorOuter_neg, ← map_neg, neg_sub]

end GaussBoundary

/-! ## The double-layer potential -/

section DoubleLayer

/-- **The double-layer potential** `W[u](x) = ∫_{∂Ω} ∂_ν(|ζ − x|^{2−m}) u(ζ) dσ(ζ)
= −(m − 2) ∫_{∂Ω} k(x, ζ) u(ζ) dσ(ζ)`, `k` the Gauss kernel; at `ξ ∈ ∂Ω` it is the direct
value `W̃(ξ)` (`coord_doubleLayer_eq_integral_gradient`). -/
def doubleLayer {m : ℕ} (D : SmoothDomain m)
    (u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m) (x : EuclideanSpace ℝ (Fin m)) :
    EuclideanCliffordAlgebra m :=
  (euclideanCliffordCoordinateEquiv m).symm (∫ ζ, (-((m : ℝ) - 2) * gaussKernel D x ζ) •
    euclideanCliffordCoordinateEquiv m (u ζ) ∂D.surfaceMeasure)

variable {n : ℕ} (D : SmoothDomain (n + 1))
variable {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)} {L : ℝ≥0}

/-- The double-layer potential in coordinates: `W[u](x) = −(m − 2) ∫ k(x, ζ) u(ζ) dσ`. -/
theorem coord_doubleLayer (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x) =
      (-(((n + 1 : ℕ) : ℝ) - 2)) • ∫ ζ, gaussKernel D x ζ •
        euclideanCliffordCoordinateEquiv (n + 1) (u ζ) ∂D.surfaceMeasure := by
  rw [doubleLayer, LinearEquiv.apply_symm_apply, ← integral_smul]
  simp only [smul_smul]

/-- **The double-layer potential as the integral of the normal derivative**:
`W[u](x) = ∫_{∂Ω} ⟪∇_ζ |ζ − x|^{2−(n+1)}, ν(ζ)⟫ u(ζ) dσ(ζ)` for every `x` (on `∂Ω` the point
`ζ = x` is `σ`-null), `n + 1 ≥ 2`. -/
theorem coord_doubleLayer_eq_integral_gradient (hn : 2 ≤ n + 1)
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x) =
      ∫ ζ, ⟪gradient (fun y => ‖y - x‖ ^ (2 - ((n + 1 : ℕ) : ℝ))) ζ, D.normal ζ⟫_ℝ •
        euclideanCliffordCoordinateEquiv (n + 1) (u ζ) ∂D.surfaceMeasure := by
  rw [doubleLayer, LinearEquiv.apply_symm_apply]
  refine integral_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (D.surfaceMeasure_singleton hn x)] with ζ hζ
  rw [inner_gradient_norm_sub_rpow_normal D hζ]

/-- The scalar multiplication as a continuous bilinear map. -/
abbrev scalarMulCoord (n : ℕ) : ℝ →L[ℝ] EuclideanCliffordCoordinates (n + 1) →L[ℝ]
    EuclideanCliffordCoordinates (n + 1) :=
  ContinuousLinearMap.lsmul ℝ ℝ

/-- The Gauss integral with the constant split off at a boundary pair `(x, η)`, `x ∉ ∂Ω`:
`∫ k(x, ζ) u(ζ) dσ = G(x, η) + (∫ k(x, ζ) dσ) u(η)`. -/
theorem integral_gaussKernel_smul_eq_add (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {x η : EuclideanSpace ℝ (Fin (n + 1))} (hgi : Integrable (gaussKernel D x) D.surfaceMeasure)
    (hp : (x, η) ∈ boundaryPairs D) :
    ∫ ζ, gaussKernel D x ζ • euclideanCliffordCoordinateEquiv (n + 1) (u ζ) ∂D.surfaceMeasure =
      boundaryKernelDiff D (scalarMulCoord n) (gaussKernel D)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x η +
      (∫ ζ, gaussKernel D x ζ ∂D.surfaceMeasure) •
        euclideanCliffordCoordinateEquiv (n + 1) (u η) := by
  have h1 : Integrable (fun ζ => scalarMulCoord n (gaussKernel D x ζ)
      (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) -
        euclideanCliffordCoordinateEquiv (n + 1) (u η))) D.surfaceMeasure :=
    integrable_kernel_apply_sub hn (isBoundaryKernel_gaussKernel D) hu hp
  have h2 : Integrable (fun ζ => gaussKernel D x ζ •
      euclideanCliffordCoordinateEquiv (n + 1) (u η)) D.surfaceMeasure := hgi.smul_const _
  rw [boundaryKernelDiff, ← integral_smul_const, ← integral_add h1 h2]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [ContinuousLinearMap.lsmul_apply, smul_sub, sub_add_cancel]

/-- At a boundary point: `∫ k(ξ, ζ) u(ζ) dσ = G(ξ, ξ) + (σ(Sⁿ)/2) u(ξ)`. -/
theorem integral_gaussKernel_smul_eq_add_of_mem_boundary (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    ∫ ζ, gaussKernel D ξ ζ • euclideanCliffordCoordinateEquiv (n + 1) (u ζ) ∂D.surfaceMeasure =
      boundaryKernelDiff D (scalarMulCoord n) (gaussKernel D)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ +
      ((sphereMeasure (n + 1)).real univ / 2) • euclideanCliffordCoordinateEquiv (n + 1) (u ξ) := by
  rw [integral_gaussKernel_smul_eq_add D hn hu (integrable_gaussKernel D hn hξ)
    (mk_self_mem_boundaryPairs hξ), integral_gaussKernel_of_mem_boundary D hn hξ]

/-- `W̃(ξ) = −(m − 2) (G(ξ, ξ) + (σ(Sⁿ)/2) u(ξ))` in coordinates. -/
theorem coord_doubleLayer_of_mem_boundary (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ) =
      (-(((n + 1 : ℕ) : ℝ) - 2)) • (boundaryKernelDiff D (scalarMulCoord n) (gaussKernel D)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ +
      ((sphereMeasure (n + 1)).real univ / 2) •
        euclideanCliffordCoordinateEquiv (n + 1) (u ξ)) := by
  rw [coord_doubleLayer, integral_gaussKernel_smul_eq_add_of_mem_boundary D hn hu hξ]

/-- **The direct value of the double-layer potential is continuous on `∂Ω`** (coordinates), for
`u` Lipschitz on `∂Ω`. -/
theorem continuousOn_coord_doubleLayer (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    ContinuousOn (fun ξ => euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ))
      D.boundary := by
  intro ξ hξ
  have hdiag : Tendsto (fun η : EuclideanSpace ℝ (Fin (n + 1)) => (η, η)) (𝓝[D.boundary] ξ)
      (𝓝[boundaryPairs D] (ξ, ξ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_id.prodMk continuous_id).tendsto ξ).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun η hη => mk_self_mem_boundaryPairs hη)
  have hG := (tendsto_boundaryKernelDiff (B := scalarMulCoord n) hn
    (isBoundaryKernel_gaussKernel D) hu hξ).comp hdiag
  have h := ((hG.add ((hu.continuousOn ξ hξ).tendsto.const_smul
    ((sphereMeasure (n + 1)).real univ / 2))).const_smul (-(((n + 1 : ℕ) : ℝ) - 2)))
  rw [ContinuousWithinAt, coord_doubleLayer_of_mem_boundary D hn hu hξ]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (coord_doubleLayer_of_mem_boundary D hn hu hη).symm

/-- The nearest-point decomposition of the double-layer potential off the boundary:
`W[u](x) = −(m − 2) (G(x, x*) + (∫ k(x, ·) dσ) u(x*))`. -/
theorem coord_doubleLayer_eq_nearest (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {x η : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ D.boundary)
    (hp : (x, η) ∈ boundaryPairs D) :
    euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x) =
      (-(((n + 1 : ℕ) : ℝ) - 2)) • (boundaryKernelDiff D (scalarMulCoord n) (gaussKernel D)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) x η +
      (∫ ζ, gaussKernel D x ζ ∂D.surfaceMeasure) •
        euclideanCliffordCoordinateEquiv (n + 1) (u η)) := by
  rw [coord_doubleLayer, integral_gaussKernel_smul_eq_add D hn hu
    (D.integrable_of_continuousOn (continuousOn_gaussKernel D hx)) hp]

/-- **The jump relation of the double-layer potential from inside**: for `u` Lipschitz on `∂Ω`
and `ξ ∈ ∂Ω`, `W[u](x) → −½(m − 2) σ(Sⁿ) u(ξ) + W̃(ξ)` as `x → ξ` in `Ω⁺` (coordinates). -/
theorem tendsto_doubleLayer_inner (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x))
      (𝓝[D.inner] ξ) (𝓝 ((-(2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ)) •
        euclideanCliffordCoordinateEquiv (n + 1) (u ξ) +
        euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ))) := by
  choose P hP hPmin using exists_nearest_mem_boundary D
  have hG := ((tendsto_boundaryKernelDiff (B := scalarMulCoord n) hn
    (isBoundaryKernel_gaussKernel D) hu hξ).comp
    (tendsto_nearest_boundaryPairs D hP hPmin hξ)).mono_left (nhdsWithin_le_nhds (s := D.inner))
  have hf := (tendsto_nearest_decomposition D hn hu hP hPmin hξ).2.mono_left
    (nhdsWithin_le_nhds (s := D.inner))
  have h := (hG.add (hf.const_smul ((sphereMeasure (n + 1)).real univ))).const_smul
    (-(((n + 1 : ℕ) : ℝ) - 2))
  have hval : (-(2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ)) •
        euclideanCliffordCoordinateEquiv (n + 1) (u ξ) +
        euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ) =
      (-(((n + 1 : ℕ) : ℝ) - 2)) • (boundaryKernelDiff D (scalarMulCoord n) (gaussKernel D)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ +
        (sphereMeasure (n + 1)).real univ • euclideanCliffordCoordinateEquiv (n + 1) (u ξ)) := by
    rw [coord_doubleLayer_of_mem_boundary D hn hu hξ]
    module
  rw [hval]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxb : x ∉ D.boundary := fun h => by
    have h1 : D.ρ x < 0 := hx
    have h2 : D.ρ x = 0 := h
    linarith
  have hg := (integral_gaussKernel_and_bivector D hxb).1
  simp only [hx, ↓reduceIte] at hg
  rw [Function.comp_apply, coord_doubleLayer_eq_nearest D hn hu hxb
    (mk_mem_boundaryPairs_of_infDist (hP x) (hPmin x)), hg]

/-- **The jump relation of the double-layer potential from outside**:
`W[u](x) → ½(m − 2) σ(Sⁿ) u(ξ) + W̃(ξ)` as `x → ξ` in `Ω⁻` (coordinates). -/
theorem tendsto_doubleLayer_outer (hn : 2 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun x => euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x))
      (𝓝[D.outer] ξ) (𝓝 ((2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) •
        euclideanCliffordCoordinateEquiv (n + 1) (u ξ) +
        euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ))) := by
  choose P hP hPmin using exists_nearest_mem_boundary D
  have hG := ((tendsto_boundaryKernelDiff (B := scalarMulCoord n) hn
    (isBoundaryKernel_gaussKernel D) hu hξ).comp
    (tendsto_nearest_boundaryPairs D hP hPmin hξ)).mono_left (nhdsWithin_le_nhds (s := D.outer))
  have h := hG.const_smul (-(((n + 1 : ℕ) : ℝ) - 2))
  have hval : (2⁻¹ * (((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) •
        euclideanCliffordCoordinateEquiv (n + 1) (u ξ) +
        euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ) =
      (-(((n + 1 : ℕ) : ℝ) - 2)) • boundaryKernelDiff D (scalarMulCoord n) (gaussKernel D)
        (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) ξ ξ := by
    rw [coord_doubleLayer_of_mem_boundary D hn hu hξ]
    module
  rw [hval]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hxb : x ∉ D.boundary := fun h => by
    have h1 : 0 < D.ρ x := hx
    have h2 : D.ρ x = 0 := h
    linarith
  have hxi : x ∉ D.inner := fun h => by
    have h1 : 0 < D.ρ x := hx
    have h2 : D.ρ x < 0 := h
    linarith
  have hg := (integral_gaussKernel_and_bivector D hxb).1
  simp only [hxi, ↓reduceIte] at hg
  rw [Function.comp_apply, coord_doubleLayer_eq_nearest D hn hu hxb
    (mk_mem_boundaryPairs_of_infDist (hP x) (hPmin x)), hg, zero_smul, add_zero]

/-- `H[1] = 1`. -/
theorem hypersurfaceHilbert_one (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    hypersurfaceHilbert D (fun _ => 1) ξ = 1 := by
  simp [hypersurfaceHilbert]

/-- **The Hilbert transform as scalar plus bivector part**: for `n + 1 ≥ 3`, `u` Lipschitz on
`∂Ω` and `ξ ∈ ∂Ω`, the principal value of the bivector part exists and
`(2/σ(Sⁿ)) PV ∫ ((ξ − ζ) ∧ ν(ζ)) u(ζ)/|ξ − ζ|^{n+1} dσ = H[u](ξ) + (2/σ(Sⁿ))/(n − 1) W̃(ξ)`,
i.e. `H[u] = −(1/(m − 2))(2/a_m) W̃ + (2/a_m) PV ∫ ((ξ − ζ) ∧ ν) u/|ξ − ζ|^m` (coordinates). -/
theorem tendsto_bivector_hypersurfaceHilbert (hn : 3 ≤ n + 1) (hu : LipschitzOnWith L
      (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {ξ : EuclideanSpace ℝ (Fin (n + 1))} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => (2 * ((sphereMeasure (n + 1)).real univ)⁻¹) •
      ∫ ζ in {ζ | ε < ‖ζ - ξ‖}, euclideanCliffordCoordinateEquiv (n + 1)
        (cauchyBivectorKernel D ξ ζ * u ζ) ∂D.surfaceMeasure) (𝓝[>] 0)
      (𝓝 (euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ) +
        (2 * ((sphereMeasure (n + 1)).real univ)⁻¹ / (((n + 1 : ℕ) : ℝ) - 2)) •
          euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ))) := by
  have hn2 : 2 ≤ n + 1 := by omega
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hm2 : (((n + 1 : ℕ) : ℝ) - 2) ≠ 0 := by
    have : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨Mu, hMu⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hu.continuousOn
  have hI1 : Integrable (fun ζ => gaussKernel D ξ ζ •
      euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.surfaceMeasure :=
    (integrable_gaussKernel D hn2 hξ).smul_bdd Mu
      (SmoothDomain.aestronglyMeasurable_of_continuousOn hu.continuousOn)
      ((D.ae_mem_boundary).mono fun ζ hζ => hMu ζ hζ)
  have hlimH := tendsto_two_smul_hypersurfaceCauchyTrunc D hn2 hu hξ
  have hlim1 := (tendsto_setIntegral_lt_norm_sub hn2 hI1 ξ).const_smul (2 * a⁻¹)
  have h := hlimH.sub hlim1
  have hval : euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ) -
      (2 * a⁻¹) • ∫ ζ, gaussKernel D ξ ζ • euclideanCliffordCoordinateEquiv (n + 1) (u ζ)
        ∂D.surfaceMeasure =
      euclideanCliffordCoordinateEquiv (n + 1) (hypersurfaceHilbert D u ξ) +
        (2 * a⁻¹ / (((n + 1 : ℕ) : ℝ) - 2)) •
          euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u ξ) := by
    rw [coord_doubleLayer, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    field_simp
  rw [hval] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨-, -, h3⟩ := coord_hypersurfaceCauchyTrunc_eq_split D hu.continuousOn ξ hε
  rw [h3, smul_smul, smul_add]
  abel

end DoubleLayer

/-! ## The double-layer potential is harmonic off the boundary -/

section DoubleLayerHarmonic

/-- A finite sum of functions harmonic at `x` is harmonic at `x`. -/
theorem harmonicAt_finset_sum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} (s : Finset ι)
    {f : ι → E → F} {x : E} (h : ∀ i ∈ s, HarmonicAt (f i) x) :
    HarmonicAt (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfun : (fun y => ∑ i ∈ insert a s, f i y) = f a + fun y => ∑ i ∈ s, f i y := by
      funext y; rw [Finset.sum_insert ha]; rfl
    rw [hfun]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {n : ℕ} (D : SmoothDomain (n + 1))

/-- A coordinate of the double-layer potential is a multiple of the scalar part of a Cauchy
integral: `W[u](x)_A = −(m − 2) σ(Sⁿ) C[u_A](x)_∅` for `x ∉ ∂Ω`. -/
theorem coord_doubleLayer_apply_eq {u : EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∉ D.boundary) (A : Finset (Fin (n + 1))) :
    euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x) A =
      (-(((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ) *
        cliffordCoordinatesL2 (hypersurfaceCauchy D fun ζ =>
          euclideanCliffordCoordinateEquiv (n + 1) (u ζ) A • (1 : EuclideanCliffordAlgebra (n + 1)))
          x ∅ := by
  set a := (sphereMeasure (n + 1)).real univ
  have ha : a ≠ 0 := (sphereMeasure_real_univ_pos (Nat.succ_pos n)).ne'
  have hrA : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
      (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) A • (1 : EuclideanCliffordAlgebra (n + 1))))
      D.boundary := by
    simp only [map_smul]
    exact ((continuous_apply A).comp_continuousOn hu).smul continuousOn_const
  have hI : Integrable (fun ζ => gaussKernel D x ζ • euclideanCliffordCoordinateEquiv (n + 1) (u ζ))
      D.surfaceMeasure :=
    D.integrable_of_continuousOn ((continuousOn_gaussKernel D hx).smul hu)
  have hIA : Integrable (fun ζ => gaussKernel D x ζ • euclideanCliffordCoordinateEquiv (n + 1)
      (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) A • (1 : EuclideanCliffordAlgebra (n + 1))))
      D.surfaceMeasure :=
    D.integrable_of_continuousOn ((continuousOn_gaussKernel D hx).smul hrA)
  have hBA : Integrable (fun ζ => euclideanCliffordCoordinateEquiv (n + 1)
      (cauchyBivectorKernel D x ζ * (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) A •
        (1 : EuclideanCliffordAlgebra (n + 1))))) D.surfaceMeasure := by
    have hE := integrable_coord_fundamentalSolution_mul_mul D hx hrA
    refine ((hE.smul a).sub hIA).congr (Eventually.of_forall fun ζ => ?_)
    have haa : a * ((sphereMeasure (n + 1)).real univ)⁻¹ = 1 := mul_inv_cancel₀ ha
    simp only [Pi.sub_apply, Pi.smul_apply, coord_fundamentalSolution_mul_mul_eq, smul_smul, haa]
    module
  rw [cliffordCoordinatesL2, coord_hypersurfaceCauchy_eq_split D hx hrA, coord_doubleLayer,
    Pi.smul_apply, Pi.smul_apply, Pi.add_apply, integral_apply_coord hI, integral_apply_coord hIA,
    integral_apply_coord hBA]
  have h0 : ∫ ζ, euclideanCliffordCoordinateEquiv (n + 1) (cauchyBivectorKernel D x ζ *
      (euclideanCliffordCoordinateEquiv (n + 1) (u ζ) A • (1 : EuclideanCliffordAlgebra (n + 1))))
      ∅ ∂D.surfaceMeasure = 0 :=
    (integral_congr_ae (Eventually.of_forall fun ζ =>
      coord_cauchyBivectorKernel_mul_smul_one_empty D x ζ _)).trans (integral_zero _ _)
  rw [h0, add_zero]
  simp only [Pi.smul_apply, map_smul, coord_one_empty, smul_eq_mul, mul_one]
  have hadef : (sphereMeasure (n + 1)).real univ = a := rfl
  rw [hadef]
  field_simp

/-- **The double-layer potential is harmonic off the boundary** (in coordinates), `n + 1 ≥ 2`,
for `u` continuous on `∂Ω`: each coordinate is a multiple of the scalar part of a Cauchy integral,
which is monogenic off `∂Ω`. -/
theorem harmonicOnNhd_coord_doubleLayer (hn : 2 ≤ n + 1)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (u ζ)) D.boundary) :
    HarmonicOnNhd (fun x => euclideanCliffordCoordinateEquiv (n + 1) (doubleLayer D u x))
      D.boundaryᶜ := by
  intro x hx
  set c := -(((n + 1 : ℕ) : ℝ) - 2) * (sphereMeasure (n + 1)).real univ
  set r : Finset (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordAlgebra (n + 1) := fun A ζ =>
    euclideanCliffordCoordinateEquiv (n + 1) (u ζ) A • (1 : EuclideanCliffordAlgebra (n + 1))
  set LA : Finset (Fin (n + 1)) → EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1) := fun A =>
    (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (n + 1)) => ℝ) ∅).smulRight
      (Pi.single A 1)
  have hopen : IsOpen D.boundaryᶜ := D.isClosed_boundary.isOpen_compl
  have hharm : ∀ A, HarmonicAt (fun y => LA A (cliffordCoordinatesL2 (hypersurfaceCauchy D (r A))
      y)) x := by
    intro A
    have hrA : ContinuousOn (fun ζ => euclideanCliffordCoordinateEquiv (n + 1) (r A ζ))
        D.boundary := by
      simp only [r, map_smul]
      exact ((continuous_apply A).comp_continuousOn hu).smul continuousOn_const
    have hm := smoothMonogenicOnNhd_hypersurfaceCauchy D hn
      (D.integrable_of_continuousOn hrA)
    have hx' : euclideanSpaceEquiv (n + 1) x ∈ (domainBoundary D)ᶜ := fun h =>
      hx ((mem_domainBoundary_euclideanSpaceEquiv D).1 h)
    exact (hm.harmonicAt (isClosed_domainBoundary D).isOpen_compl hx').comp_CLM (LA A)
  have hsum := harmonicAt_finset_sum Finset.univ fun A _ => hharm A
  refine (harmonicAt_congr_nhds ?_).2 hsum
  filter_upwards [hopen.mem_nhds hx] with y hy
  funext B
  rw [Finset.sum_apply, Finset.sum_eq_single B]
  · simp only [LA, r, ContinuousLinearMap.smulRight_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.smul_apply, Pi.single_eq_same, mul_one]
    exact coord_doubleLayer_apply_eq D hu hy B
  · intro A _ hAB
    simp [LA, ContinuousLinearMap.smulRight_apply, Ne.symm hAB]
  · intro h; exact absurd (Finset.mem_univ B) h

end DoubleLayerHarmonic

end CliffordAnalysis
