/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenHardyModes
public import CliffordAnalysis.FunctionTheory.CKSzegoModule

/-!
# The Hilbert module `H²_λ(B_m(1))` and its reproducing kernel

[BVAbv, Theorems 2.2 and 2.3 (i)], for real `λ`:

* **`H²_λ` is a right `ℝ_m`-module** (`IsDiracEigenHardy.add`, `IsDiracEigenHardy.mul_const`):
  sums and right multiples of `C¹` eigenfunctions are ones, and their sphere norms stay bounded,
  so they lie in `H²_λ` (`isDiracEigenHardy_of_bound`); for `m = 0` the sphere is empty.
* **`(f, g) = lim_{r → 1} ∫ \overline{f(rω)} g(rω) dS(ω)` exists**
  (`IsDiracEigenHardy.exists_tendsto_ballSphereInner`): the traces converge in `L²(S^{m−1})`
  (`Hardy/DiracEigenHardyModes.lean`), and the Clifford-valued pairing of `L²(S^{m−1})` is
  continuous.
* **Completeness** (`exists_tendsto_diracEigenHardyNorm`, `m = n + 1 ≥ 2`): the traces of
  `f ∈ H²_λ` are bounded by `C ‖f‖` (`exists_norm_hardySlice_le`: near `1` by the boundary value,
  on `|x| ≤ 1/2` by [BVAbv, Corollary 2.1]), so a Cauchy sequence of `H²_λ` is Cauchy in `WL₂` of
  every ball `|x| < R < 1` (`diracEigenNorm_ball_le`), whose limits ([BSVA, Theorem 1.3]) glue to a
  `C¹` eigenfunction `f`, the pointwise limit; the traces of `f − F_s`, limits of those of
  `F_i − F_s` on each sphere, are bounded by `C ε`.
* **The reproducing kernel** (`exists_diracEigenHardyKernel`, `m ≥ 2`): the functions of `H²_λ`
  vanishing off the ball form a real Hilbert space `DiracEigenHardySpace` for `τ (f, g)`, `(f, g)`
  is a Clifford inner product on it (`DiracEigenHardySpace.isCliffordInner`), and the Riesz
  theorem of `Polynomial/CliffordHilbertModule.lean` represents the evaluation `f ↦ \overline{f(t)}`,
  bounded by [BVAbv, Theorem 2.1], as for [DB78] in `FunctionTheory/CKSzegoModule.lean`.

The paper proves the completeness through Theorem 2.1 and the Aronszajn–Bergman theorem, and takes
2.2 to be classical; the convergence of the sphere products and the bound of the traces by the norm
rest here on `Hardy/DiracEigenHardyModes.lean`.  The paper's own statements:
`Literature/BrackxVanAcker1993BoundaryValues.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Sums and right multiples -/

section General

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

theorem differentiableAt_of_contDiffOn_ball {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ContDiffOn ℝ 1 (fun x => 𝔈 m (f x)) {x | euclideanNormSq x < 1})
    {x : EuclideanPoint m} (hx : euclideanNormSq x < 1) :
    DifferentiableAt ℝ (cliffordCoordinates f) x :=
  (hf.differentiableOn one_ne_zero).differentiableAt
    ((isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const).mem_nhds hx)

/-- A sum of eigenfunctions is one, `C¹` where they are. -/
theorem eigen_add_aux {μ : ℝ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf1 : ContDiffOn ℝ 1 (fun x => 𝔈 m (f x)) {x | euclideanNormSq x < 1})
    (hf2 : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1})
    (hg1 : ContDiffOn ℝ 1 (fun x => 𝔈 m (g x)) {x | euclideanNormSq x < 1})
    (hg2 : EqOn (smoothDirac g) (fun x => μ • g x) {x | euclideanNormSq x < 1}) :
    ContDiffOn ℝ 1 (fun x => 𝔈 m (f x + g x)) {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac fun x => f x + g x) (fun x => μ • (f x + g x))
        {x | euclideanNormSq x < 1} := by
  refine ⟨by simpa [map_add] using hf1.add hg1, fun x hx => ?_⟩
  rw [smoothDirac_add_apply (differentiableAt_of_contDiffOn_ball hf1 hx)
    (differentiableAt_of_contDiffOn_ball hg1 hx), hf2 hx, hg2 hx]
  simp only [smul_add]

/-- A right multiple of an eigenfunction is one, `C¹` where it is. -/
theorem eigen_mul_const_aux {μ : ℝ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf1 : ContDiffOn ℝ 1 (fun x => 𝔈 m (f x)) {x | euclideanNormSq x < 1})
    (hf2 : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1})
    (a : EuclideanCliffordAlgebra m) :
    ContDiffOn ℝ 1 (fun x => 𝔈 m (f x * a)) {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac fun x => f x * a) (fun x => μ • (f x * a)) {x | euclideanNormSq x < 1} := by
  have hcoord : (fun y => 𝔈 m (f y * a)) = fun y => ckMulRightCoord a (𝔈 m (f y)) :=
    funext fun y => (ckMulRightCoord_apply a (f y)).symm
  refine ⟨by rw [hcoord]; exact (ckMulRightCoord a).contDiff.comp_contDiffOn hf1,
    fun x hx => ?_⟩
  rw [smoothDirac_mul_const_apply (differentiableAt_of_contDiffOn_ball hf1 hx), hf2 hx,
    smul_mul_assoc]

/-- A difference of eigenfunctions is one. -/
theorem eigen_sub_aux {μ : ℝ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf1 : ContDiffOn ℝ 1 (fun x => 𝔈 m (f x)) {x | euclideanNormSq x < 1})
    (hf2 : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1})
    (hg1 : ContDiffOn ℝ 1 (fun x => 𝔈 m (g x)) {x | euclideanNormSq x < 1})
    (hg2 : EqOn (smoothDirac g) (fun x => μ • g x) {x | euclideanNormSq x < 1}) :
    ContDiffOn ℝ 1 (fun x => 𝔈 m (f x - g x)) {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac fun x => f x - g x) (fun x => μ • (f x - g x))
        {x | euclideanNormSq x < 1} := by
  obtain ⟨h1, h2⟩ := eigen_mul_const_aux hg1 hg2 (-1)
  obtain ⟨h3, h4⟩ := eigen_add_aux hf1 hf2 h1 h2
  simp only [mul_neg_one, ← sub_eq_add_neg] at h3 h4
  exact ⟨h3, h4⟩

theorem IsDiracEigenHardy.add_aux {μ : ℝ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    ContDiffOn ℝ 1 (fun x => 𝔈 m (f x + g x)) {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac fun x => f x + g x) (fun x => μ • (f x + g x))
        {x | euclideanNormSq x < 1} :=
  eigen_add_aux hf.1 hf.2.1 hg.1 hg.2.1

theorem IsDiracEigenHardy.mul_const_aux {μ : ℝ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (a : EuclideanCliffordAlgebra m) :
    ContDiffOn ℝ 1 (fun x => 𝔈 m (f x * a)) {x | euclideanNormSq x < 1} ∧
      EqOn (smoothDirac fun x => f x * a) (fun x => μ • (f x * a)) {x | euclideanNormSq x < 1} :=
  eigen_mul_const_aux hf.1 hf.2.1 a

/-- `|x a|₀ ≤ L |x|₀` for a fixed `a`. -/
theorem exists_norm_ofCl_mul_le (a : EuclideanCliffordAlgebra m) :
    ∃ L : ℝ, ∀ x : EuclideanCliffordAlgebra m,
      ‖CliffordSelf.ofCl (x * a)‖ ≤ L * ‖CliffordSelf.ofCl x‖ := by
  set T : CliffordSelf m →L[ℝ] CliffordSelf m :=
    (cliffordSelfCoordEquiv m : EuclideanCliffordCoordinates m →L[ℝ] CliffordSelf m) ∘L
      ckMulRightCoord a ∘L
      ((cliffordSelfCoordEquiv m).symm : CliffordSelf m →L[ℝ] EuclideanCliffordCoordinates m)
  refine ⟨‖T‖, fun x => ?_⟩
  have := T.le_opNorm (CliffordSelf.ofCl x)
  convert this using 2
  simp [T, ofCl_eq_cliffordSelfCoordEquiv, ckMulRightCoord_apply]

end General

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

theorem hardySlice_add {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {r : ℝ}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (r • 𝔢 u)) :
    hardySlice (fun x => f x + g x) r = hardySlice f r + hardySlice g r := by
  have h : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates (fun x => f x + g x) (r • 𝔢 u) :=
    (hf.add hg).congr fun u => by simp [map_add]
  rw [hardySlice_of_continuous h, hardySlice_of_continuous hf, hardySlice_of_continuous hg,
    sphereDataL2, sphereDataL2, sphereDataL2, ← map_add]
  congr 1
  ext u T
  simp [map_add]

theorem hardySlice_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {r : ℝ}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u)) (c : ℝ) :
    hardySlice (fun x => c • f x) r = c • hardySlice f r := by
  have h : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates (fun x => c • f x) (r • 𝔢 u) :=
    (hf.const_smul c).congr fun u => by simp [map_smul]
  rw [hardySlice_of_continuous h, hardySlice_of_continuous hf, sphereDataL2, sphereDataL2,
    ← map_smul]
  congr 1
  ext u T
  simp [map_smul]

theorem integrable_sq_norm_ofCl_trace
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {r : ℝ}
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u)) :
    Integrable (fun u : unitSphere (n + 1) => ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ ^ 2)
      (sphereMeasure (n + 1)) := by
  have hc : Continuous fun u : unitSphere (n + 1) => ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ ^ 2 := by
    simp_rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact (((cliffordSelfCoordEquiv (n + 1)).continuous.comp hf).norm).pow 2
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- `H²_λ` is closed under sums, `ℝ^{n+1}`. -/
theorem IsDiracEigenHardy.add_succ {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    IsDiracEigenHardy μ (fun x => f x + g x) := by
  obtain ⟨Cf, hCf⟩ := hf.exists_bound
  obtain ⟨Cg, hCg⟩ := hg.exists_bound
  obtain ⟨h1, h2⟩ := hf.add_aux hg
  refine isDiracEigenHardy_of_bound h1 h2 (C := Cf + Cg) fun r hr => ?_
  rw [hardySlice_add (continuous_trace_of_continuousOn hf.1.continuousOn hr.1 hr.2)
    (continuous_trace_of_continuousOn hg.1.continuousOn hr.1 hr.2)]
  exact (norm_add_le _ _).trans (add_le_add (hCf r hr) (hCg r hr))

/-- `H²_λ` is closed under right multiplication, `ℝ^{n+1}`. -/
theorem IsDiracEigenHardy.mul_const_succ {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenHardy μ f) (a : EuclideanCliffordAlgebra (n + 1)) :
    IsDiracEigenHardy μ (fun x => f x * a) := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨L, hL⟩ := exists_norm_ofCl_mul_le a
  obtain ⟨h1, h2⟩ := hf.mul_const_aux a
  refine isDiracEigenHardy_of_bound h1 h2 (C := |L| * C) fun r hr => ?_
  have hc := continuous_trace_of_continuousOn hf.1.continuousOn hr.1 hr.2
  have hca := continuous_trace_of_continuousOn h1.continuousOn hr.1 hr.2
  have hle : ballSphereNormSq (fun x => f x * a) r ≤ L ^ 2 * ballSphereNormSq f r := by
    rw [ballSphereNormSq, ballSphereNormSq, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun u => by positivity)
      ((integrable_sq_norm_ofCl_trace hc).const_mul _) (.of_forall fun u => ?_)
    have h := hL (f (r • 𝔢 u))
    have h0 := norm_nonneg (CliffordSelf.ofCl (f (r • 𝔢 u) * a))
    calc ‖CliffordSelf.ofCl (f (r • 𝔢 u) * a)‖ ^ 2
        ≤ (|L| * ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖) ^ 2 :=
          pow_le_pow_left₀ h0 (h.trans (mul_le_mul_of_nonneg_right (le_abs_self L)
            (norm_nonneg _))) 2
      _ = L ^ 2 * ‖CliffordSelf.ofCl (f (r • 𝔢 u))‖ ^ 2 := by rw [mul_pow, sq_abs]
  rw [ballSphereNormSq_eq hca, ballSphereNormSq_eq hc] at hle
  have hle' : ‖hardySlice (fun x => f x * a) r‖ ^ 2 ≤ (|L| * ‖hardySlice f r‖) ^ 2 := by
    rw [mul_pow, sq_abs]
    have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
    nlinarith
  have hCr := hC r hr
  calc ‖hardySlice (fun x => f x * a) r‖ ≤ |L| * ‖hardySlice f r‖ :=
        (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle'
    _ ≤ |L| * C := mul_le_mul_of_nonneg_left hCr (abs_nonneg L)

/-- `(f_r, g_r)` converges in coordinates for `f, g ∈ H²_λ`, `ℝ^{n+1}`: the traces converge in
`L²(S^n)`, and the Clifford-valued pairing of `L²(S^n)` is continuous. -/
theorem IsDiracEigenHardy.tendsto_ballSphereInner_succ {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    ∃ F G : CliffordSphereL2 (n + 1), Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F) ∧
      Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 G) ∧
      Tendsto (fun r => 𝔈 (ballSphereInner f g r)) (𝓝[<] 1)
        (𝓝 (𝔈 (cliffordSphereInnerL2 F G))) := by
  obtain ⟨F, hF⟩ := hf.exists_tendsto_hardySlice
  obtain ⟨G, hG⟩ := hg.exists_tendsto_hardySlice
  refine ⟨F, G, hF, hG, ?_⟩
  have h := (continuous_cliffordSphereInnerL2.tendsto (F, G)).comp (hF.prodMk_nhds hG)
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
  simp only [Function.comp_apply]
  rw [ballSphereInner_eq (continuous_trace_of_continuousOn hf.1.continuousOn hr.1.le hr.2)
    (continuous_trace_of_continuousOn hg.1.continuousOn hr.1.le hr.2)]

section General

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

theorem ballSphereNormSq_zero (f : EuclideanPoint 0 → EuclideanCliffordAlgebra 0) (r : ℝ) :
    ballSphereNormSq f r = 0 :=
  integral_of_isEmpty

/-- **[BVAbv, Theorem 2.2 (i)]**: `H²_λ(B_m(1))` is closed under sums. -/
theorem IsDiracEigenHardy.add {μ : ℝ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    IsDiracEigenHardy μ (fun x => f x + g x) := by
  cases m with
  | zero =>
    obtain ⟨h1, h2⟩ := hf.add_aux hg
    exact ⟨h1, h2, 0, tendsto_const_nhds.congr fun r => (ballSphereNormSq_zero _ r).symm⟩
  | succ n => exact hf.add_succ hg

/-- **[BVAbv, Theorem 2.2 (i)]**: `H²_λ(B_m(1))` is closed under right multiplication. -/
theorem IsDiracEigenHardy.mul_const {μ : ℝ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (a : EuclideanCliffordAlgebra m) :
    IsDiracEigenHardy μ (fun x => f x * a) := by
  cases m with
  | zero =>
    obtain ⟨h1, h2⟩ := hf.mul_const_aux a
    exact ⟨h1, h2, 0, tendsto_const_nhds.congr fun r => (ballSphereNormSq_zero _ r).symm⟩
  | succ n => exact hf.mul_const_succ a

/-- **[BVAbv, Theorem 2.2 (ii)]**: `(f, g) = lim_{r → 1} ∫ \overline{f(rω)} g(rω) dS(ω)` exists for
`f, g ∈ H²_λ(B_m(1))`, in coordinates. -/
theorem IsDiracEigenHardy.exists_tendsto_ballSphereInner {μ : ℝ}
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    ∃ c, Tendsto (fun r => 𝔈 m (ballSphereInner f g r)) (𝓝[<] 1) (𝓝 c) := by
  cases m with
  | zero =>
    refine ⟨𝔈 0 ((𝔈 0).symm 0), ?_⟩
    simp only [ballSphereInner, integral_of_isEmpty]
    exact tendsto_const_nhds
  | succ n =>
    obtain ⟨F, G, -, -, h⟩ := hf.tendsto_ballSphereInner_succ hg
    exact ⟨_, h⟩

theorem IsDiracEigenHardy.sub {μ : ℝ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) :
    IsDiracEigenHardy μ (fun x => f x - g x) := by
  have e : (fun x => f x - g x) = fun x => f x + g x * (-1) :=
    funext fun x => by rw [mul_neg_one, sub_eq_add_neg]
  rw [e]
  exact hf.add (hg.mul_const (-1))

theorem diracEigenHardyNorm_nonneg (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    0 ≤ diracEigenHardyNorm f :=
  Real.sqrt_nonneg _

/-- `‖f‖ ≤ K` when `‖f_r‖² ≤ K²` near `1`. -/
theorem diracEigenHardyNorm_le {μ : ℝ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : IsDiracEigenHardy μ f) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ r in 𝓝[<] (1 : ℝ), ballSphereNormSq f r ≤ K ^ 2) : diracEigenHardyNorm f ≤ K := by
  obtain ⟨L, hL⟩ := hf.2.2
  rw [diracEigenHardyNorm, hL.limUnder_eq]
  exact Real.sqrt_le_iff.2 ⟨hK, le_of_tendsto hL h⟩

end General

/-! ## Completeness -/

section Complete

theorem IsDiracEigenHardy.continuousOn {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f) :
    ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1} :=
  hf.1.continuousOn

/-- `‖f‖ = 2^{(n+1)/2} ‖G‖` for the limit `G` of the traces in `L²(S^n)`. -/
theorem diracEigenHardyNorm_eq_of_tendsto
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1})
    {G : CliffordSphereL2 (n + 1)} (hG : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 G)) :
    diracEigenHardyNorm f = √(2 ^ (n + 1)) * ‖G‖ := by
  have hlim : Tendsto (ballSphereNormSq f) (𝓝[<] 1) (𝓝 (2 ^ (n + 1) * ‖G‖ ^ 2)) := by
    refine ((hG.norm.pow 2).const_mul _).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
    exact (ballSphereNormSq_eq (continuous_trace_of_continuousOn hfc hr.1.le hr.2)).symm
  rw [diracEigenHardyNorm, hlim.limUnder_eq, Real.sqrt_mul (by positivity),
    Real.sqrt_sq (norm_nonneg _)]

/-- `𝔈 a = J⁻¹(a)`, `J` the coordinate equivalence of `CliffordSelf`. -/
theorem coord_eq_symm_ofCl (a : EuclideanCliffordAlgebra (n + 1)) :
    𝔈 a = (cliffordSelfCoordEquiv (n + 1)).symm (CliffordSelf.ofCl a) := by
  rw [ofCl_eq_cliffordSelfCoordEquiv, ContinuousLinearEquiv.symm_apply_apply]

/-- **The traces are bounded by the norm**: `‖f(r ·)‖ ≤ C ‖f‖` on `[0, 1)` for all `f ∈ H²_λ`,
`n ≥ 1`: near `1` by the boundary value (`norm_sq_hardySlice_le`), on `|x| ≤ 1/2` by the point
bound of [BVAbv, Corollary 2.1]. -/
theorem exists_norm_hardySlice_le (hn : 1 ≤ n) (μ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsDiracEigenHardy μ f → ∀ r ∈ Ico (0 : ℝ) 1,
        ‖hardySlice f r‖ ≤ C * diracEigenHardyNorm f := by
  obtain ⟨C₁, hC₁⟩ := exists_norm_le_diracEigenHardyNorm hn μ (s := 1 / 2) (by norm_num)
    (by norm_num)
  set c := Real.exp (4 * ((n + ⌈(2 + |μ|) ^ 2⌉₊ : ℕ) : ℝ)) with hc
  set L' := ‖((cliffordSelfCoordEquiv (n + 1)).symm :
    CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1))‖ with hL'
  set A := ‖sphereContinuousL2 (n + 1)‖ with hA
  refine ⟨max (√c / √(2 ^ (n + 1))) (A * L' * |C₁|), le_max_of_le_left (by positivity),
    fun f hf r hr => ?_⟩
  have hH0 := diracEigenHardyNorm_nonneg f
  obtain ⟨G, hG⟩ := hf.exists_tendsto_hardySlice
  have hnorm := diracEigenHardyNorm_eq_of_tendsto hf.continuousOn hG
  by_cases hr2 : 1 / 2 ≤ r
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hH0)
    have h := norm_sq_hardySlice_le hf.1 hf.2.1 hG ⟨hr2, hr.2⟩
    have h' : ‖hardySlice f r‖ ≤ √c * ‖G‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (hardySlice f r)), ← Real.sqrt_sq (norm_nonneg G),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt h
    rw [hnorm]
    have h2 : 0 < √(2 ^ (n + 1) : ℝ) := Real.sqrt_pos.2 (by positivity)
    calc ‖hardySlice f r‖ ≤ √c * ‖G‖ := h'
      _ = √c / √(2 ^ (n + 1)) * (√(2 ^ (n + 1)) * ‖G‖) := by field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) hH0)
    have hc' := continuous_trace_of_continuousOn hf.continuousOn hr.1 hr.2
    rw [hardySlice_of_continuous hc']
    have hM : ∀ u : unitSphere (n + 1), ‖cliffordCoordinates f (r • 𝔢 u)‖ ≤
        L' * (|C₁| * diracEigenHardyNorm f) := fun u => by
      rw [cliffordCoordinates_apply, coord_eq_symm_ofCl]
      have hL'0 : 0 ≤ L' := norm_nonneg ((cliffordSelfCoordEquiv (n + 1)).symm :
        CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1))
      refine (((cliffordSelfCoordEquiv (n + 1)).symm :
        CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1)).le_opNorm
          (CliffordSelf.ofCl (f (r • 𝔢 u)))).trans (mul_le_mul_of_nonneg_left ?_ hL'0)
      refine (hC₁ f hf (r • 𝔢 u) ?_).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hH0)
      rw [euclideanNorm_smul_euclideanSpaceEquiv hr.1]
      linarith
    calc ‖sphereDataL2 hc'‖ ≤ A * (L' * (|C₁| * diracEigenHardyNorm f)) :=
          norm_sphereDataL2_le hc' (by positivity) hM
      _ = A * L' * |C₁| * diracEigenHardyNorm f := by ring

/-- An element of `H²_λ` lies in `WL₂` of each ball `|x| < R`, `R < 1`. -/
theorem IsDiracEigenHardy.isDiracEigenL2_ball {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf1 : ContDiffOn ℝ 1 (fun x => 𝔈 (f x)) {x | euclideanNormSq x < 1})
    (hf2 : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {R : ℝ}
    (hR : R < 1) : IsDiracEigenL2 μ (euclideanBall 0 R) f := by
  have hsub : euclideanClosedBall (0 : EuclideanPoint (n + 1)) R ⊆ {x | euclideanNormSq x < 1} :=
    fun x hx => euclideanNormSq_lt_one_of_le hR (by simpa [euclideanClosedBall] using hx)
  have hsub' : euclideanBall (0 : EuclideanPoint (n + 1)) R ⊆ {x | euclideanNormSq x < 1} :=
    (euclideanBall_subset_euclideanClosedBall _ _).trans hsub
  refine ⟨hf1.mono hsub', hf2.mono hsub', ?_⟩
  have hc : ContinuousOn (fun x => ‖CliffordSelf.ofCl (f x)‖ ^ 2)
      (euclideanClosedBall (0 : EuclideanPoint (n + 1)) R) := by
    simp_rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact (((cliffordSelfCoordEquiv (n + 1)).continuous.comp_continuousOn
      (hf1.continuousOn.mono hsub)).norm).pow 2
  exact (hc.integrableOn_compact (isCompact_euclideanClosedBall _ _)).mono_set
    (euclideanBall_subset_euclideanClosedBall _ _)

/-- `‖f‖_{L²(|x| < R)} ≤ 2^{(n+1)/2} C` when the traces of `f` are bounded by `C`. -/
theorem diracEigenNorm_ball_le {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf1 : ContDiffOn ℝ 1 (fun x => 𝔈 (f x)) {x | euclideanNormSq x < 1})
    (hf2 : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {R : ℝ}
    (hR0 : 0 < R) (hR : R < 1) {C : ℝ} (hC : ∀ r ∈ Ico (0 : ℝ) 1, ‖hardySlice f r‖ ≤ C) :
    diracEigenNorm (euclideanBall 0 R) f ≤ √(2 ^ (n + 1)) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, one_pos⟩)
  have hL2 := IsDiracEigenHardy.isDiracEigenL2_ball hf1 hf2 hR
  rw [diracEigenNorm, ← Real.sqrt_sq (by positivity : 0 ≤ √(2 ^ (n + 1) : ℝ) * C),
    mul_pow, Real.sq_sqrt (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [setIntegral_euclideanBall_of_integrableOn (by omega : 0 < n + 1) hL2.2.2]
  calc ∫ ρ in Ioo 0 R, ρ ^ (n + 1 - 1) •
        ∫ u, ‖CliffordSelf.ofCl (f (0 + ρ • 𝔢 u))‖ ^ 2 ∂sphereMeasure (n + 1)
      ≤ ∫ ρ in Ioo 0 R, 2 ^ (n + 1) * C ^ 2 := by
        refine integral_mono_of_nonneg (ae_restrict_of_forall_mem measurableSet_Ioo
          fun ρ hρ => smul_nonneg (pow_nonneg hρ.1.le _)
            (integral_nonneg fun _ => sq_nonneg _)) (integrable_const _)
          (ae_restrict_of_forall_mem measurableSet_Ioo fun ρ hρ => ?_)
        have hρ1 : ρ ∈ Ico (0 : ℝ) 1 := ⟨hρ.1.le, hρ.2.trans hR⟩
        have hb := ballSphereNormSq_eq
          (continuous_trace_of_continuousOn hf1.continuousOn hρ1.1 hρ1.2)
        simp only [zero_add, smul_eq_mul]
        rw [show (∫ u, ‖CliffordSelf.ofCl (f (ρ • 𝔢 u))‖ ^ 2 ∂sphereMeasure (n + 1)) =
          ballSphereNormSq f ρ from rfl, hb, Nat.add_sub_cancel]
        have hp : ρ ^ n ≤ 1 := pow_le_one₀ hρ.1.le hρ1.2.le
        have hs : ‖hardySlice f ρ‖ ^ 2 ≤ C ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hC ρ hρ1) 2
        have h0 : 0 ≤ 2 ^ (n + 1) * ‖hardySlice f ρ‖ ^ 2 := by positivity
        calc ρ ^ n * (2 ^ (n + 1) * ‖hardySlice f ρ‖ ^ 2)
            ≤ 1 * (2 ^ (n + 1) * ‖hardySlice f ρ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hp h0
          _ ≤ 2 ^ (n + 1) * C ^ 2 := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ = R * (2 ^ (n + 1) * C ^ 2) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le hR0.le, sub_zero, smul_eq_mul]
    _ ≤ 2 ^ (n + 1) * C ^ 2 := by
        have : 0 ≤ 2 ^ (n + 1) * C ^ 2 := by positivity
        nlinarith

theorem euclideanNorm_lt_one_of_normSq {x : EuclideanPoint (n + 1)} (hx : euclideanNormSq x < 1) :
    euclideanNorm x < 1 := by
  rw [euclideanNorm, Real.sqrt_lt' one_pos]
  simpa using hx

/-- **Completeness of `H²_λ`** ([BVAbv, Theorem 2.3 (i)]), `n ≥ 1`: a Cauchy sequence of `H²_λ`
converges in `H²_λ`.  Its traces are uniformly bounded by the norm (`exists_norm_hardySlice_le`),
so it is Cauchy in `WL₂(|x| < R)` for every `R < 1` (`diracEigenNorm_ball_le`), with limits there
([BSVA, Theorem 1.3], `exists_tendsto_diracEigenNorm`) that agree with the pointwise limit `f`
([BSVA, Theorem 1.2]); `f` is a `C¹` eigenfunction, and the traces of `f − F_s`, the limits of
those of `F_i − F_s`, are bounded by `C ε`. -/
theorem exists_tendsto_diracEigenHardyNorm (hn : 1 ≤ n) {μ : ℝ}
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : ∀ i, IsDiracEigenHardy μ (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenHardyNorm (fun x => F r x - F s x) < ε) :
    ∃ f, IsDiracEigenHardy μ f ∧
      Tendsto (fun i => diracEigenHardyNorm (fun x => f x - F i x)) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hCb⟩ := exists_norm_hardySlice_le hn μ
  set B : Set (EuclideanPoint (n + 1)) := {x | euclideanNormSq x < 1} with hB
  set L' := ‖((cliffordSelfCoordEquiv (n + 1)).symm :
    CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1))‖ with hL'
  have hL'0 : 0 ≤ L' := norm_nonneg ((cliffordSelfCoordEquiv (n + 1)).symm :
    CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1))
  set A := ‖sphereContinuousL2 (n + 1)‖ with hA
  have hA0 : 0 ≤ A := norm_nonneg (sphereContinuousL2 (n + 1))
  have hsubH : ∀ i j, IsDiracEigenHardy μ (fun x => F i x - F j x) := fun i j =>
    (hF i).sub (hF j)
  -- Bergman limits on the balls `|x| < R`
  have hBerg : ∀ R ∈ Ioo (0 : ℝ) 1, ∃ g, IsDiracEigenL2 μ (euclideanBall 0 R) g ∧
      Tendsto (fun i => diracEigenNorm (euclideanBall 0 R) (fun x => g x - F i x)) atTop
        (𝓝 0) := by
    intro R hR
    refine exists_tendsto_diracEigenNorm (by omega) (isOpen_euclideanBall 0 R)
      (fun i => IsDiracEigenHardy.isDiracEigenL2_ball (hF i).1 (hF i).2.1 hR.2) fun ε hε => ?_
    set K := √(2 ^ (n + 1) : ℝ) * C + 1 with hK
    have hK0 : 0 < K := by positivity
    obtain ⟨N, hN⟩ := hC (ε / K) (by positivity)
    refine ⟨N, fun r hr s hs => ?_⟩
    have h1 := diracEigenNorm_ball_le (hsubH r s).1 (hsubH r s).2.1 hR.1 hR.2
      (hCb _ (hsubH r s))
    have hH0 := diracEigenHardyNorm_nonneg (fun x => F r x - F s x)
    have hs2 := Real.sqrt_nonneg (2 ^ (n + 1) : ℝ)
    calc _ ≤ √(2 ^ (n + 1)) * (C * diracEigenHardyNorm (fun x => F r x - F s x)) := h1
      _ ≤ K * diracEigenHardyNorm (fun x => F r x - F s x) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by linarith) hH0
      _ < K * (ε / K) := mul_lt_mul_of_pos_left (hN r hr s hs) hK0
      _ = ε := by field_simp
  choose! g hgL2 hgT using hBerg
  -- uniform convergence on the closed balls `|x| ≤ r < R`
  have hunif : ∀ R ∈ Ioo (0 : ℝ) 1, ∀ r, r < R → ∃ C', ∀ i, ∀ t, euclideanNorm t ≤ r →
      ‖𝔈 (g R t) - 𝔈 (F i t)‖ ≤ C' * diracEigenNorm (euclideanBall 0 R)
        (fun x => g R x - F i x) := by
    intro R hR r hrR
    have hsub : euclideanClosedBall (0 : EuclideanPoint (n + 1)) r ⊆ euclideanBall 0 R :=
      fun x hx => lt_of_le_of_lt hx hrR
    obtain ⟨C', hC'⟩ := exists_norm_le_diracEigenNorm (n := n + 1) (by omega)
      (isOpen_euclideanBall 0 R) μ (isCompact_euclideanClosedBall 0 r) hsub
    refine ⟨L' * C', fun i t ht => ?_⟩
    have hdiff : IsDiracEigenL2 μ (euclideanBall 0 R) (fun x => g R x - F i x) := by
      have h := (hgL2 R hR).add (isOpen_euclideanBall 0 R)
        ((IsDiracEigenHardy.isDiracEigenL2_ball (hF i).1 (hF i).2.1 hR.2).mul_const
          (isOpen_euclideanBall 0 R) (-1))
      simpa only [mul_neg_one, ← sub_eq_add_neg] using h
    have hb := hC' _ hdiff t (show euclideanNorm (t - 0) ≤ r by rwa [sub_zero])
    rw [← map_sub, coord_eq_symm_ofCl, mul_assoc]
    exact (((cliffordSelfCoordEquiv (n + 1)).symm :
      CliffordSelf (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hb hL'0)
  -- the pointwise limit
  set f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun t =>
    (𝔈).symm (limUnder atTop fun i => 𝔈 (F i t)) with hfdef
  have hfg : ∀ R ∈ Ioo (0 : ℝ) 1, ∀ t ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R,
      f t = g R t := by
    intro R hR t ht
    have htR : euclideanNorm t < R := by simpa [euclideanBall] using ht
    obtain ⟨C', hC'⟩ := hunif R hR (euclideanNorm t) htR
    have hT : Tendsto (fun i => 𝔈 (F i t)) atTop (𝓝 (𝔈 (g R t))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_)
        (by simpa using (hgT R hR).const_mul C')
      rw [norm_sub_rev]
      exact hC' i t le_rfl
    simp only [hfdef, hT.limUnder_eq, LinearEquiv.symm_apply_apply]
  have hball : ∀ x ∈ B, (euclideanNorm x + 1) / 2 ∈ Ioo (0 : ℝ) 1 ∧
      x ∈ euclideanBall (0 : EuclideanPoint (n + 1)) ((euclideanNorm x + 1) / 2) := by
    intro x hx
    have h1 := euclideanNorm_lt_one_of_normSq hx
    have h0 := euclideanNorm_nonneg x
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    show euclideanNorm (x - 0) < _
    rw [sub_zero]
    linarith
  have hf1 : ContDiffOn ℝ 1 (fun x => 𝔈 (f x)) B := by
    refine contDiffOn_of_locally_contDiffOn fun x hx => ?_
    obtain ⟨hR, hxR⟩ := hball x hx
    refine ⟨_, isOpen_euclideanBall 0 _, hxR, ?_⟩
    exact ((hgL2 _ hR).1.mono inter_subset_right).congr fun y hy => by
      rw [hfg _ hR y hy.2]
  have hf2 : EqOn (smoothDirac f) (fun x => μ • f x) B := by
    intro x hx
    obtain ⟨hR, hxR⟩ := hball x hx
    have hev : f =ᶠ[𝓝 x] g _ := Filter.eventually_of_mem
      ((isOpen_euclideanBall 0 _).mem_nhds hxR) fun y hy => hfg _ hR y hy
    rw [smoothDirac_congr_of_eventuallyEq hev, (hgL2 _ hR).2.1 hxR]
    simp only [hfg _ hR x hxR]
  have hfc : ContinuousOn (cliffordCoordinates f) B := hf1.continuousOn
  -- the traces of `f − F_s`
  have key : ∀ ε > 0, ∃ N, ∀ s ≥ N, IsDiracEigenHardy μ (fun x => f x - F s x) ∧
      diracEigenHardyNorm (fun x => f x - F s x) ≤ √(2 ^ (n + 1)) * (C * ε) := by
    intro ε hε
    obtain ⟨N, hN⟩ := hC ε hε
    refine ⟨N, fun s hs => ?_⟩
    obtain ⟨hs1, hs2⟩ := eigen_sub_aux hf1 hf2 (hF s).1 (hF s).2.1
    have hbd : ∀ r ∈ Ico (0 : ℝ) 1, ‖hardySlice (fun x => f x - F s x) r‖ ≤ C * ε := by
      intro r hr
      set R := (r + 1) / 2 with hRdef
      have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have hrR : r < R := by linarith [hr.2]
      obtain ⟨C', hC'⟩ := hunif R hR r hrR
      have hci : ∀ i, Continuous fun u : unitSphere (n + 1) =>
          cliffordCoordinates (fun x => f x - F i x) (r • 𝔢 u) := fun i =>
        continuous_trace_of_continuousOn
          (eigen_sub_aux hf1 hf2 (hF i).1 (hF i).2.1).1.continuousOn hr.1 hr.2
      have hcis : ∀ i, Continuous fun u : unitSphere (n + 1) =>
          cliffordCoordinates (fun x => F i x - F s x) (r • 𝔢 u) := fun i =>
        continuous_trace_of_continuousOn (hsubH i s).1.continuousOn hr.1 hr.2
      have hle : ∀ i ≥ N, ‖hardySlice (fun x => f x - F s x) r‖ ≤
          A * (|C'| * diracEigenNorm (euclideanBall 0 R) (fun x => g R x - F i x)) + C * ε := by
        intro i hi
        have e : (fun x => f x - F s x) = fun x => (f x - F i x) + (F i x - F s x) :=
          funext fun x => by abel
        rw [e, hardySlice_add (hci i) (hcis i)]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [hardySlice_of_continuous (hci i)]
          have hdn := diracEigenNorm (euclideanBall 0 R) (fun x => g R x - F i x)
          refine norm_sphereDataL2_le (hci i) (by
            have := Real.sqrt_nonneg (∫ x in euclideanBall (0 : EuclideanPoint (n + 1)) R,
              ‖CliffordSelf.ofCl (g R x - F i x)‖ ^ 2)
            exact mul_nonneg (abs_nonneg _) this) fun u => ?_
          have hu : r • 𝔢 u ∈ euclideanBall (0 : EuclideanPoint (n + 1)) R := by
            show euclideanNorm (r • 𝔢 u - 0) < R
            rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hr.1]
            exact hrR
          rw [cliffordCoordinates_apply, map_sub, hfg R hR _ hu]
          refine (hC' i (r • 𝔢 u) ?_).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
            (Real.sqrt_nonneg _))
          rw [euclideanNorm_smul_euclideanSpaceEquiv hr.1]
        · exact (hCb _ (hsubH i s) r hr).trans
            (mul_le_mul_of_nonneg_left (hN i hi s hs).le hC0)
      have hlim : Tendsto (fun i => A * (|C'| * diracEigenNorm (euclideanBall 0 R)
          (fun x => g R x - F i x)) + C * ε) atTop (𝓝 (C * ε)) := by
        simpa using (((hgT R hR).const_mul |C'|).const_mul A).add_const (C * ε)
      exact ge_of_tendsto hlim (eventually_atTop.2 ⟨N, hle⟩)
    have hH := isDiracEigenHardy_of_bound hs1 hs2 hbd
    refine ⟨hH, diracEigenHardyNorm_le hH (by positivity) ?_⟩
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr
    rw [ballSphereNormSq_eq (continuous_trace_of_continuousOn hs1.continuousOn hr.1.le hr.2),
      mul_pow, Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hbd r ⟨hr.1.le, hr.2⟩) 2)
      (by positivity)
  obtain ⟨N₁, hN₁⟩ := key 1 one_pos
  have hfH : IsDiracEigenHardy μ f := by
    have h := (hN₁ N₁ le_rfl).1.add (hF N₁)
    simpa only [sub_add_cancel] using h
  refine ⟨f, hfH, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  set K := √(2 ^ (n + 1) : ℝ) * C + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨N, hN⟩ := key (ε / (2 * K)) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (diracEigenHardyNorm_nonneg _)]
  have hs2 := Real.sqrt_nonneg (2 ^ (n + 1) : ℝ)
  calc diracEigenHardyNorm (fun x => f x - F s x) ≤ √(2 ^ (n + 1)) * (C * (ε / (2 * K))) :=
        (hN s hs).2
    _ ≤ K * (ε / (2 * K)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = ε / 2 := by field_simp
    _ < ε := by linarith

end Complete

/-! ## The sphere products `(f_r, g_r)` -/

section SpherePairing

variable {r : ℝ} {f f' g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}

theorem coord_ballSphereInner (f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (r : ℝ) : 𝔈 (ballSphereInner f g r) =
      ∫ u, 𝔈 (cliffordConj (f (r • 𝔢 u)) * g (r • 𝔢 u)) ∂sphereMeasure (n + 1) :=
  LinearEquiv.apply_symm_apply _ _

theorem integrable_trace_conj_mul
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (r • 𝔢 u)) :
    Integrable (fun u : unitSphere (n + 1) => 𝔈 (cliffordConj (f (r • 𝔢 u)) * g (r • 𝔢 u)))
      (sphereMeasure (n + 1)) :=
  (continuousOn_univ.1 (continuousOn_coord_mul (s := univ)
    (continuousOn_coord_conj hf.continuousOn) hg.continuousOn)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem ballSphereInner_add_left
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (hf' : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f' (r • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (r • 𝔢 u)) :
    𝔈 (ballSphereInner (fun x => f x + f' x) g r) =
      𝔈 (ballSphereInner f g r) + 𝔈 (ballSphereInner f' g r) := by
  rw [coord_ballSphereInner, coord_ballSphereInner, coord_ballSphereInner,
    ← integral_add (integrable_trace_conj_mul hf hg) (integrable_trace_conj_mul hf' hg)]
  congr 1
  funext u
  rw [map_add, add_mul, map_add]

theorem ballSphereInner_smul_left (c : ℝ) :
    𝔈 (ballSphereInner (fun x => c • f x) g r) = c • 𝔈 (ballSphereInner f g r) := by
  rw [coord_ballSphereInner, coord_ballSphereInner, ← integral_smul]
  congr 1
  funext u
  rw [map_smul, smul_mul_assoc, map_smul]

theorem ballSphereInner_mul_conj_left (a : EuclideanCliffordAlgebra (n + 1))
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (r • 𝔢 u)) :
    𝔈 (ballSphereInner (fun x => f x * cliffordConj a) g r) =
      cliffordMulCoord (n + 1) (𝔈 a) (𝔈 (ballSphereInner f g r)) := by
  rw [coord_ballSphereInner, coord_ballSphereInner,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_trace_conj_mul hf hg)]
  congr 1
  funext u
  rw [cliffordMulCoord_apply, cliffordConj_mul, cliffordConj_cliffordConj, mul_assoc]

theorem ballSphereInner_comm
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (hg : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (r • 𝔢 u)) :
    𝔈 (ballSphereInner g f r) = cliffordConjCoord (n + 1) (𝔈 (ballSphereInner f g r)) := by
  rw [coord_ballSphereInner, coord_ballSphereInner,
    ← ContinuousLinearMap.integral_comp_comm _ (integrable_trace_conj_mul hf hg)]
  congr 1
  funext u
  rw [cliffordConjCoord_apply, cliffordConj_mul, cliffordConj_cliffordConj]

/-- `τ(a) = 2^{n+1} [a]₀`. -/
theorem cliffordTrace_eq_scalar (a : EuclideanCliffordAlgebra (n + 1)) :
    cliffordTrace (n + 1) a = 2 ^ (n + 1) * cliffordScalarCoord (n + 1) a := by
  have h := cliffordTrace_mul_eq_cliffordInnerZero a 1
  rw [mul_one] at h
  rw [h, cliffordInnerZero, cliffordConj_cliffordConj, one_mul]

/-- `τ (f_r, f_r) = ‖f_r‖²`. -/
theorem cliffordTrace_ballSphereInner_self
    (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u)) :
    cliffordTrace (n + 1) (ballSphereInner f f r) = ballSphereNormSq f r := by
  rw [cliffordTrace_eq_scalar, ballSphereInner_eq hf hf, cliffordScalarCoord_cliffordSphereInnerL2,
    real_inner_self_eq_norm_sq, ballSphereNormSq_eq hf]

theorem mem_ball_of_mem_Ico {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) (u : unitSphere (n + 1)) :
    r • 𝔢 u ∈ {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1} :=
  euclideanNormSq_lt_one_of_le hr.2 (euclideanNorm_smul_euclideanSpaceEquiv hr.1 u).le

theorem ballSphereInner_congr_left (hr : r ∈ Ico (0 : ℝ) 1)
    (h : EqOn f f' {x | euclideanNormSq x < 1}) :
    ballSphereInner f g r = ballSphereInner f' g r := by
  unfold ballSphereInner
  congr 2
  funext u
  rw [h (mem_ball_of_mem_Ico hr u)]

theorem ballSphereInner_congr_right (hr : r ∈ Ico (0 : ℝ) 1)
    (h : EqOn f f' {x | euclideanNormSq x < 1}) :
    ballSphereInner g f r = ballSphereInner g f' r := by
  unfold ballSphereInner
  congr 2
  funext u
  rw [h (mem_ball_of_mem_Ico hr u)]

theorem ballSphereNormSq_congr (hr : r ∈ Ico (0 : ℝ) 1)
    (h : EqOn f f' {x | euclideanNormSq x < 1}) :
    ballSphereNormSq f r = ballSphereNormSq f' r := by
  unfold ballSphereNormSq
  congr 1
  funext u
  rw [h (mem_ball_of_mem_Ico hr u)]

end SpherePairing

theorem eventually_Ico_nhdsLT : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ico (0 : ℝ) 1 :=
  Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) Ioo_subset_Ico_self

theorem IsDiracEigenHardy.congr {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f)
    (h : EqOn f g {x | euclideanNormSq x < 1}) : IsDiracEigenHardy μ g := by
  have hB : IsOpen {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1} :=
    isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  obtain ⟨L, hL⟩ := hf.2.2
  refine ⟨hf.1.congr fun x hx => by rw [h hx], fun x hx => ?_, L, hL.congr' ?_⟩
  · rw [← smoothDirac_congr_of_eventuallyEq (Filter.eventually_of_mem (hB.mem_nhds hx)
      fun y hy => h hy), hf.2.1 hx]
    simp only [h hx]
  · filter_upwards [eventually_Ico_nhdsLT] with r hr
    exact ballSphereNormSq_congr hr h

theorem diracEigenHardyNorm_congr {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h : EqOn f g {x | euclideanNormSq x < 1}) : diracEigenHardyNorm f = diracEigenHardyNorm g := by
  unfold diracEigenHardyNorm limUnder
  congr 2
  exact Filter.map_congr (eventually_Ico_nhdsLT.mono fun r hr => ballSphereNormSq_congr hr h)

theorem isDiracEigenHardy_zero (μ : ℝ) :
    IsDiracEigenHardy μ (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1))) := by
  refine ⟨by simpa using contDiffOn_const, fun x _ => ?_, 0, ?_⟩
  · have h : smoothDirac (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1)))
        x = 0 := by
      have h0 : (fun _ : Finset (Fin (n + 1)) => (0 : ℝ)) = 0 := rfl
      simp [smoothDirac, smoothPartial, h0]
    simp [h]
  · refine tendsto_const_nhds.congr fun r => ?_
    simp [ballSphereNormSq, show CliffordSelf.ofCl (0 : EuclideanCliffordAlgebra (n + 1)) = 0
      from rfl]

/-! ## `H²_λ(B(1))` as a Hilbert module -/

/-- `H²_λ(B(1))`, its elements vanishing off the unit ball. -/
def diracEigenHardySubmodule (μ : ℝ) :
    Submodule ℝ (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) where
  carrier := {f | IsDiracEigenHardy μ f ∧ ∀ x, ¬ euclideanNormSq x < 1 → f x = 0}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨isDiracEigenHardy_zero μ, fun _ _ => rfl⟩
  smul_mem' c f hf := by
    refine ⟨?_, fun x hx => by simp [hf.2 x hx]⟩
    have e : (fun x => f x * algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) c) = c • f :=
      funext fun x => by rw [Pi.smul_apply, Algebra.smul_def, Algebra.commutes]
    rw [← e]
    exact hf.1.mul_const _

variable (n) in
/-- **`H²_λ(B(1))`** [BVAbv, Definition 2.1], as a type. -/
def DiracEigenHardySpace (μ : ℝ) : Type := diracEigenHardySubmodule (n := n) μ

namespace DiracEigenHardySpace

variable {μ : ℝ}

instance : AddCommGroup (DiracEigenHardySpace n μ) :=
  inferInstanceAs (AddCommGroup (diracEigenHardySubmodule μ))

instance : Module ℝ (DiracEigenHardySpace n μ) :=
  inferInstanceAs (Module ℝ (diracEigenHardySubmodule μ))

/-- The function of an element. -/
def val (f : DiracEigenHardySpace n μ) : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  Subtype.val (show diracEigenHardySubmodule μ from f)

theorem val_mem (f : DiracEigenHardySpace n μ) : IsDiracEigenHardy μ f.val :=
  (show diracEigenHardySubmodule μ from f).2.1

theorem val_eq_zero (f : DiracEigenHardySpace n μ) {x : EuclideanPoint (n + 1)}
    (hx : ¬ euclideanNormSq x < 1) : f.val x = 0 :=
  (show diracEigenHardySubmodule μ from f).2.2 x hx

theorem val_injective : Function.Injective (val : DiracEigenHardySpace n μ → _) :=
  fun f g h => Subtype.val_injective (a₁ := (show diracEigenHardySubmodule μ from f))
    (a₂ := (show diracEigenHardySubmodule μ from g)) h

theorem val_add (f g : DiracEigenHardySpace n μ) : (f + g).val = fun x => f.val x + g.val x := rfl

theorem val_sub (f g : DiracEigenHardySpace n μ) : (f - g).val = fun x => f.val x - g.val x := rfl

theorem val_smul (c : ℝ) (f : DiracEigenHardySpace n μ) : (c • f).val = fun x => c • f.val x :=
  rfl

/-- The element of a function of `H²_λ` vanishing off the unit ball. -/
def mk (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (hf : IsDiracEigenHardy μ f)
    (h0 : ∀ x, ¬ euclideanNormSq x < 1 → f x = 0) : DiracEigenHardySpace n μ :=
  show diracEigenHardySubmodule μ from ⟨f, hf, h0⟩

theorem val_mk (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hf : IsDiracEigenHardy μ f) (h0 : ∀ x, ¬ euclideanNormSq x < 1 → f x = 0) :
    (mk f hf h0).val = f := rfl

/-- The element agreeing with a function of `H²_λ` in the unit ball. -/
def ofFun (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hf : IsDiracEigenHardy μ f) : DiracEigenHardySpace n μ :=
  mk ({x | euclideanNormSq x < 1}.indicator f)
    (hf.congr fun _ hx => (indicator_of_mem hx f).symm) fun _ hx =>
      indicator_of_notMem (s := {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1}) hx f

theorem ofFun_eqOn (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hf : IsDiracEigenHardy μ f) : EqOn (ofFun f hf).val f {x | euclideanNormSq x < 1} :=
  fun x hx => by
    show {x : EuclideanPoint (n + 1) | euclideanNormSq x < 1}.indicator f x = f x
    exact indicator_of_mem hx f

/-- **The left `ℝ_m`-action `a · f = f ā`**. -/
instance : SMul (EuclideanCliffordAlgebra (n + 1)) (DiracEigenHardySpace n μ) :=
  ⟨fun a f => mk (fun x => f.val x * cliffordConj a) (f.val_mem.mul_const _)
    fun x hx => by simp [f.val_eq_zero hx]⟩

theorem val_cliffordSmul (a : EuclideanCliffordAlgebra (n + 1)) (f : DiracEigenHardySpace n μ) :
    (a • f).val = fun x => f.val x * cliffordConj a := rfl

instance : Module (EuclideanCliffordAlgebra (n + 1)) (DiracEigenHardySpace n μ) where
  one_smul f := val_injective (by rw [val_cliffordSmul, cliffordConj_one]; simp)
  mul_smul a b f := val_injective (by
    simp only [val_cliffordSmul, cliffordConj_mul, mul_assoc])
  smul_zero a := val_injective (by
    rw [val_cliffordSmul]; funext x; exact zero_mul _)
  smul_add a f g := val_injective (by
    simp only [val_cliffordSmul, val_add, add_mul])
  add_smul a b f := val_injective (by
    simp only [val_cliffordSmul, val_add, map_add, mul_add])
  zero_smul f := val_injective (by
    simp only [val_cliffordSmul, map_zero, mul_zero]; rfl)

instance : IsScalarTower ℝ (EuclideanCliffordAlgebra (n + 1)) (DiracEigenHardySpace n μ) where
  smul_assoc c a f := val_injective (by
    simp only [val_cliffordSmul, val_smul, map_smul]
    funext x
    rw [mul_smul_comm])

theorem continuous_trace (f : DiracEigenHardySpace n μ) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f.val (r • 𝔢 u) :=
  continuous_trace_of_continuousOn f.val_mem.continuousOn hr.1 hr.2

/-- **`(f, g) = lim_{r → 1} (f_r, g_r)`**, in coordinates [BVAbv, Theorem 2.2 (ii)]. -/
def hardyInner (f g : DiracEigenHardySpace n μ) : EuclideanCliffordCoordinates (n + 1) :=
  limUnder (𝓝[<] 1) fun r => 𝔈 (ballSphereInner f.val g.val r)

theorem tendsto_hardyInner (f g : DiracEigenHardySpace n μ) :
    Tendsto (fun r => 𝔈 (ballSphereInner f.val g.val r)) (𝓝[<] 1) (𝓝 (hardyInner f g)) :=
  tendsto_nhds_limUnder (f.val_mem.exists_tendsto_ballSphereInner g.val_mem)

theorem hardyInner_add_left (f f' g : DiracEigenHardySpace n μ) :
    hardyInner (f + f') g = hardyInner f g + hardyInner f' g :=
  tendsto_nhds_unique (tendsto_hardyInner _ _) <|
    ((tendsto_hardyInner f g).add (tendsto_hardyInner f' g)).congr' <|
      eventually_Ico_nhdsLT.mono fun _ hr => (ballSphereInner_add_left (f.continuous_trace hr)
        (f'.continuous_trace hr) (g.continuous_trace hr)).symm

theorem hardyInner_smul_left (c : ℝ) (f g : DiracEigenHardySpace n μ) :
    hardyInner (c • f) g = c • hardyInner f g :=
  tendsto_nhds_unique (tendsto_hardyInner _ _) <|
    ((tendsto_hardyInner f g).const_smul c).congr' <| Eventually.of_forall
      fun _ => (ballSphereInner_smul_left c).symm

theorem hardyInner_cliffordSmul_left (a : EuclideanCliffordAlgebra (n + 1))
    (f g : DiracEigenHardySpace n μ) :
    hardyInner (a • f) g = cliffordMulCoord (n + 1) (𝔈 a) (hardyInner f g) :=
  tendsto_nhds_unique (tendsto_hardyInner _ _) <|
    (((cliffordMulCoord (n + 1) (𝔈 a)).continuous.tendsto _).comp (tendsto_hardyInner f g)).congr' <|
      eventually_Ico_nhdsLT.mono fun _ hr => (ballSphereInner_mul_conj_left a
        (f.continuous_trace hr) (g.continuous_trace hr)).symm

theorem hardyInner_comm (f g : DiracEigenHardySpace n μ) :
    hardyInner g f = cliffordConjCoord (n + 1) (hardyInner f g) :=
  tendsto_nhds_unique (tendsto_hardyInner _ _) <|
    (((cliffordConjCoord (n + 1)).continuous.tendsto _).comp (tendsto_hardyInner f g)).congr' <|
      eventually_Ico_nhdsLT.mono fun _ hr => (ballSphereInner_comm (f.continuous_trace hr)
        (g.continuous_trace hr)).symm

theorem cliffordTrace_hardyInner_self (f : DiracEigenHardySpace n μ) :
    cliffordTrace (n + 1) ((𝔈).symm (hardyInner f f)) = diracEigenHardyNorm f.val ^ 2 := by
  obtain ⟨L, hL⟩ := f.val_mem.2.2
  have hc : Continuous fun v : EuclideanCliffordCoordinates (n + 1) =>
      cliffordTrace (n + 1) ((𝔈).symm v) :=
    LinearMap.continuous_of_finiteDimensional ((cliffordTrace (n + 1)).comp (𝔈).symm.toLinearMap)
  have h1 := (hc.tendsto _).comp (tendsto_hardyInner f f)
  have hL0 : 0 ≤ L := ge_of_tendsto hL (Eventually.of_forall fun r =>
    integral_nonneg fun _ => sq_nonneg _)
  rw [diracEigenHardyNorm, hL.limUnder_eq, Real.sq_sqrt hL0]
  refine tendsto_nhds_unique h1 (hL.congr' ?_)
  filter_upwards [eventually_Ico_nhdsLT] with r hr
  simp only [Function.comp_apply, LinearEquiv.symm_apply_apply]
  exact (cliffordTrace_ballSphereInner_self (f.continuous_trace hr)).symm

variable [hn : Fact (1 ≤ n)]

/-- `τ (f, g)`, a real inner product (`n ≥ 1`). -/
instance instCore : InnerProductSpace.Core ℝ (DiracEigenHardySpace n μ) where
  inner f g := cliffordTrace (n + 1) ((𝔈).symm (hardyInner f g))
  conj_inner_symm f g := by
    simp only [starRingEnd_apply, star_trivial]
    rw [hardyInner_comm f g]
    have e : (𝔈).symm (cliffordConjCoord (n + 1) (hardyInner f g)) =
        cliffordConj ((𝔈).symm (hardyInner f g)) := by
      conv_lhs => rw [← LinearEquiv.apply_symm_apply 𝔈 (hardyInner f g)]
      rw [cliffordConjCoord_apply, LinearEquiv.symm_apply_apply]
    rw [e, cliffordTrace_cliffordConj]
  re_inner_nonneg f := by
    simp only [RCLike.re_to_real]
    rw [cliffordTrace_hardyInner_self]
    positivity
  add_left f f' g := by
    rw [hardyInner_add_left, map_add, map_add]
  smul_left f g c := by
    simp only [starRingEnd_apply, star_trivial]
    rw [hardyInner_smul_left, map_smul, map_smul, smul_eq_mul]
  definite f h := by
    have h1 : diracEigenHardyNorm f.val = 0 := by
      have h2 : cliffordTrace (n + 1) ((𝔈).symm (hardyInner f f)) = 0 := h
      rw [cliffordTrace_hardyInner_self] at h2
      exact pow_eq_zero_iff two_ne_zero |>.1 h2
    refine val_injective (funext fun x => ?_)
    by_cases hx : euclideanNormSq x < 1
    · obtain ⟨C, hC⟩ := exists_norm_le_diracEigenHardyNorm_of_mem_ball
        (show 2 ≤ n + 1 by have := hn.out; omega) μ hx
      have := hC f.val f.val_mem
      rw [h1, mul_zero] at this
      exact norm_le_zero_iff.1 this
    · exact f.val_eq_zero hx

instance : NormedAddCommGroup (DiracEigenHardySpace n μ) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

instance : InnerProductSpace ℝ (DiracEigenHardySpace n μ) := InnerProductSpace.ofCore _

theorem inner_eq (f g : DiracEigenHardySpace n μ) :
    inner ℝ f g = cliffordTrace (n + 1) ((𝔈).symm (hardyInner f g)) := rfl

theorem norm_eq (f : DiracEigenHardySpace n μ) : ‖f‖ = diracEigenHardyNorm f.val := by
  rw [norm_eq_sqrt_real_inner, inner_eq, cliffordTrace_hardyInner_self,
    Real.sqrt_sq (diracEigenHardyNorm_nonneg _)]

/-- **[BVAbv, Theorem 2.3 (i)]**: `H²_λ(B(1))` is complete. -/
instance : CompleteSpace (DiracEigenHardySpace n μ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨f, hf, hlim⟩ := exists_tendsto_diracEigenHardyNorm hn.out
    (F := fun i => (u i).val) (fun i => (u i).val_mem) fun ε hε => by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hu ε hε
      refine ⟨N, fun r hr s hs => ?_⟩
      have := hN r hr s hs
      rwa [dist_eq_norm, norm_eq, val_sub] at this
  refine ⟨ofFun f hf, tendsto_iff_norm_sub_tendsto_zero.2 (hlim.congr fun i => ?_)⟩
  rw [norm_sub_rev, norm_eq, val_sub]
  exact diracEigenHardyNorm_congr fun x hx => by rw [ofFun_eqOn f hf hx]

/-- **`(f, g)`**, `ℝ_m`-valued, left-linear for `a · f = f ā`. -/
def cliffordInner (f g : DiracEigenHardySpace n μ) : EuclideanCliffordAlgebra (n + 1) :=
  (𝔈).symm (hardyInner f g)

/-- **`H²_λ(B(1))` is a Hilbert `ℝ_m`-module** [BVAbv, Theorem 2.3 (i)]. -/
theorem isCliffordInner : IsCliffordInner (cliffordInner (n := n) (μ := μ)) where
  add_left f f' g := by simp only [cliffordInner, hardyInner_add_left, map_add]
  smul_left a f g := by
    simp only [cliffordInner, hardyInner_cliffordSmul_left]
    conv_lhs => rw [← LinearEquiv.apply_symm_apply 𝔈 (hardyInner f g)]
    rw [cliffordMulCoord_apply, LinearEquiv.symm_apply_apply]
  trace_eq_inner f g := rfl

omit hn in
theorem cliffordInner_comm (f g : DiracEigenHardySpace n μ) :
    cliffordInner g f = cliffordConj (cliffordInner f g) := by
  simp only [cliffordInner, hardyInner_comm f g]
  conv_lhs => rw [← LinearEquiv.apply_symm_apply 𝔈 (hardyInner f g)]
  rw [cliffordConjCoord_apply, LinearEquiv.symm_apply_apply]

/-- Evaluation at `t ∈ B(1)`, bounded by [BVAbv, Theorem 2.1]. -/
def evalCLM (t : EuclideanPoint (n + 1)) (ht : euclideanNormSq t < 1) :
    DiracEigenHardySpace n μ →L[ℝ] CliffordSelf (n + 1) :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => CliffordSelf.ofCl (f.val t)
      map_add' := fun f g => by rw [val_add]; rfl
      map_smul' := fun c f => by rw [val_smul, RingHom.id_apply]; rfl }
    (by
      obtain ⟨C, hC⟩ := exists_norm_le_diracEigenHardyNorm_of_mem_ball
        (show 2 ≤ n + 1 by have := hn.out; omega) μ ht
      exact ⟨C, fun f => by rw [norm_eq]; exact hC f.val f.val_mem⟩)

/-- `f ↦ \overline{f(t)}`, left `ℝ_m`-linear for `a · f = f ā`. -/
def evalConj (t : EuclideanPoint (n + 1)) :
    DiracEigenHardySpace n μ →ₗ[EuclideanCliffordAlgebra (n + 1)] EuclideanCliffordAlgebra (n + 1) where
  toFun f := cliffordConj (f.val t)
  map_add' f g := by rw [val_add]; exact map_add _ _ _
  map_smul' a f := by
    rw [val_cliffordSmul, RingHom.id_apply, smul_eq_mul]
    show cliffordConj (f.val t * cliffordConj a) = a * cliffordConj (f.val t)
    rw [cliffordConj_mul, cliffordConj_cliffordConj]

theorem continuous_traceFunctional_evalConj (t : EuclideanPoint (n + 1))
    (ht : euclideanNormSq t < 1) :
    Continuous (traceFunctional ∅ (evalConj (n := n) (μ := μ) t)) := by
  have h : (traceFunctional ∅ (evalConj (n := n) (μ := μ) t) : DiracEigenHardySpace n μ → ℝ) =
      fun f => cliffordSelfTrace (cliffordSelfConj (n + 1) (evalCLM (n := n) (μ := μ) t ht f)) :=
    funext fun f => by
      rw [traceFunctional_apply, euclideanCliffordMonomial_empty, one_mul]
      rfl
  rw [h]
  exact cliffordSelfTrace.continuous.comp ((cliffordSelfConj (n + 1)).continuous.comp
    (evalCLM (n := n) (μ := μ) t ht).continuous)

/-- **The reproducing element** [BVAbv, Theorem 2.3 (i)]: some `g_t` with `f(t) = (g_t, f)`. -/
theorem exists_reproducing (t : EuclideanPoint (n + 1)) (ht : euclideanNormSq t < 1) :
    ∃ g : DiracEigenHardySpace n μ, ∀ f : DiracEigenHardySpace n μ, f.val t = cliffordInner g f := by
  obtain ⟨g, hg⟩ := exists_eq_cliffordInner (isCliffordInner (n := n) (μ := μ))
    (evalConj t) (continuous_traceFunctional_evalConj t ht)
  refine ⟨g, fun f => ?_⟩
  have h := hg f
  rw [cliffordInner_comm f g, ← h]
  exact (cliffordConj_cliffordConj _).symm

end DiracEigenHardySpace

/-- **[BVAbv, Theorem 2.3 (i)]**, `ℝ^{n+1}`, `n ≥ 1`: `H²_λ(B(1))` is a Hilbert module with
reproducing kernel: `K(·, t) ∈ H²_λ` and `f(t) = (K(·, t), f) = lim_{r → 1} (K(·, t)_r, f_r)`. -/
theorem exists_diracEigenHardyKernel_succ (hn : 1 ≤ n) (μ : ℝ) :
    ∃ K : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ t, euclideanNormSq t < 1 → IsDiracEigenHardy μ (fun x => K x t)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenHardy μ f →
        ∀ t, euclideanNormSq t < 1 →
          Tendsto (fun r => 𝔈 (ballSphereInner (fun x => K x t) f r)) (𝓝[<] 1) (𝓝 (𝔈 (f t))) := by
  have : Fact (1 ≤ n) := ⟨hn⟩
  classical
  choose! g hg using fun t (ht : euclideanNormSq t < 1) =>
    DiracEigenHardySpace.exists_reproducing (n := n) (μ := μ) t ht
  refine ⟨fun x t => (g t).val x, fun t _ => (g t).val_mem, fun f hf t ht => ?_⟩
  set F := DiracEigenHardySpace.ofFun f hf
  have h := DiracEigenHardySpace.tendsto_hardyInner (g t) F
  have hFt : F.val t = f t := DiracEigenHardySpace.ofFun_eqOn f hf ht
  have hval : 𝔈 (f t) = DiracEigenHardySpace.hardyInner (g t) F := by
    rw [← hFt, hg t ht F, DiracEigenHardySpace.cliffordInner, LinearEquiv.apply_symm_apply]
  rw [hval]
  refine h.congr' (eventually_Ico_nhdsLT.mono fun r hr => ?_)
  exact congrArg _ (ballSphereInner_congr_right hr (DiracEigenHardySpace.ofFun_eqOn f hf))

/-- **[BVAbv, Theorem 2.3 (i)]**, `m ≥ 2`: `H²_λ(B_m(1))` is a Hilbert module with reproducing
kernel. -/
theorem exists_diracEigenHardyKernel {m : ℕ} (hm : 2 ≤ m) (μ : ℝ) :
    ∃ K : EuclideanPoint m → EuclideanPoint m → EuclideanCliffordAlgebra m,
      (∀ t, euclideanNormSq t < 1 → IsDiracEigenHardy μ (fun x => K x t)) ∧
      ∀ f : EuclideanPoint m → EuclideanCliffordAlgebra m, IsDiracEigenHardy μ f →
        ∀ t, euclideanNormSq t < 1 →
          Tendsto (fun r => euclideanCliffordCoordinateEquiv m (ballSphereInner (fun x => K x t) f r))
            (𝓝[<] 1) (𝓝 (euclideanCliffordCoordinateEquiv m (f t))) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  exact exists_diracEigenHardyKernel_succ (by omega) μ

end CliffordAnalysis
