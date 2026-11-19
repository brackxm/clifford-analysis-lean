/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HermiteTransformBenchmarkClifford
public import CliffordAnalysis.Spherical.QuaternionHermite

/-!
# Benchmarking the quaternionic Hermite filter function

[BDeSSqh, §7] tests the `ℍ`-Hermite filter function of order one,
`D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²} = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}`,
`x = x e₁ + y e₂ + z e₁₂` a pure quaternion, on the benchmark signals of [BDeSS03, §9]; its
coefficients `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dV(x)` are pure quaternions
`… e₁ + … e₂ + … e₁₂`, with `e₁, e₂, e₁₂ = i, j, k = pureQuaternionUnit 0, 1, 2`.  This file restates
`ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean` with values in `ℍ`: the vectors of `ℝ³` are
sent to the pure quaternions by the continuous linear map `euclideanPureQuaternion`, which
commutes with the integrals, so each `ℍ`-coefficient is the image of the vector one; it is also
the image of the Clifford one of `CliffordAnalysis/Spherical/HermiteTransformBenchmarkClifford.lean`
under `quaternionCornerHom`.

## Main results

* `quaternionHermite_one`: `H_1(x) = x`;
* `quaternionBenchmarkFilter`, `quaternionBenchmarkFilter_eq_hermite`,
  `quaternionHermiteFilter_one` (the filter `quaternionHermiteFilter σ 1` is `D_1^σ` with the
  constant `γ_1`), `quaternionBenchmarkFilter_eq_quaternionCornerHom`;
* `quaternionBenchmarkCoefficient`, `quaternionBenchmarkCoefficient_eq`,
  `quaternionHermiteCoeff_one` (for a real signal the coefficient of order one of
  `quaternionHermiteCoeff` is `∫ L(x) D_1^σ(p − x) dV(x)`);
* the infinite rod: `quaternionInfiniteRodCoefficient_eq`, `_eq_zero`,
  `tendsto_pow_smul_quaternionInfiniteRodCoefficient`;
* the thin plate: `quaternionThinPlateCoefficient_eq`, `_eq_zero`,
  `tendsto_quaternionThinPlateCoefficient`;
* the semi-infinite rod: `quaternionSemiInfiniteRodCoefficient_eq`, `_axis`,
  `isMaxOn_quaternionSemiInfiniteRodCoefficient_axis`,
  `tendsto_quaternionSemiInfiniteRodCoefficient_atBot`, `_sub_atTop`, `_imI_atTop`;
* the finite rod: `quaternionFiniteRodCoefficient_eq`, `_axis`,
  `tendsto_quaternionFiniteRodCoefficient_atTop`, `_atBot`, the printed extrema refuted
  (`not_isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis_printed`) and corrected
  (`isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis`);
* each `ℍ`-coefficient is the image of the Clifford one
  (`quaternionInfiniteRodCoefficient_eq_quaternionCornerHom` and its siblings).

## Reading of the source

As in [BDeSS03, §9] (see `ClassicalAnalysis/HermiteTransform/HermiteTransformBenchmark.lean`): the delta signals
are paired with `x ↦ D_1^σ(p − x)` as line and plane integrals, the limits are taken along
`comap` filters that make them uniform in the remaining coordinates, "perpendicular to the
`x`-axis" for `p_1 → +∞` is read as `R_1^σ(p) − L_1^σ(p) → 0`, and the extrema of a coefficient
on the `x`-axis are those of its `e₁`-component `imI`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Real MeasureTheory Filter Set Topology ClassicalAnalysis

namespace CliffordAnalysis

variable {σ : ℝ}

local notation "𝔢" => euclideanSpaceEquiv 3
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ## Pure quaternions -/

/-- The vectors of `ℝ³` as pure quaternions, `v ↦ v₁ e₁ + v₂ e₂ + v₃ e₁₂`. -/
def euclideanPureQuaternion : ℝ³ →L[ℝ] Quaternion ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => pureQuaternion (𝔢 v)
      map_add' := fun v w => by rw [map_add, pureQuaternion_add]
      map_smul' := fun c v => by rw [map_smul, pureQuaternion_smul]; rfl }

/-- `e_i ↦ uᵢ`: `e₁, e₂, e₃ ↦ i, j, k`. -/
theorem euclideanPureQuaternion_single (i : Fin 3) :
    euclideanPureQuaternion (EuclideanSpace.single i 1) = pureQuaternionUnit i :=
  rfl

/-- The `e₁`-component of `v` as a pure quaternion is `v₁`. -/
theorem euclideanPureQuaternion_imI (v : ℝ³) : (euclideanPureQuaternion v).imI = v 0 :=
  rfl

/-- `φ(ι v) = v` as a pure quaternion. -/
theorem quaternionCornerHom_ι_euclideanSpaceEquiv (v : ℝ³) :
    quaternionCornerHom (CliffordAlgebra.ι (euclideanQuadraticForm 3) (𝔢 v)) =
      euclideanPureQuaternion v :=
  quaternionCornerHom_ι_eq_pureQuaternion _

/-- A limit `0` of `ℝ³`-valued coefficients along `comap g l` gives the limit `0` of their pure
quaternions along `comap (g ∘ 𝔢⁻¹) l`. -/
theorem tendsto_euclideanPureQuaternion_comp {F : ℝ³ → ℝ³} {g : ℝ³ → ℝ} {l : Filter ℝ}
    (h : Tendsto F (comap g l) (𝓝 0)) :
    Tendsto (fun p : EuclideanPoint 3 => euclideanPureQuaternion (F ((𝔢).symm p)))
      (comap (fun p => g ((𝔢).symm p)) l) (𝓝 0) := by
  have hQ := euclideanPureQuaternion.continuous.tendsto 0
  rw [map_zero] at hQ
  rw [← Function.comp_def g, ← comap_comap]
  exact hQ.comp (h.comp tendsto_comap)

/-! ## The filter function and the coefficients -/

/-- `H_1(x) = x`. -/
theorem quaternionHermite_one (x : EuclideanPoint 3) :
    quaternionHermite 1 x = pureQuaternion x := by
  simp [quaternionHermite, hermiteRadial, hermiteCoeff_self]

/-- The filter function `D_1^σ(x) = 4/(σ³γ_1) (−x/σ) e^{−|x|²/σ²}` of [BDeSSqh, §7] with the
pure quaternion `x`, `γ_1` a parameter `γ`. -/
def quaternionBenchmarkFilter (σ γ : ℝ) (x : EuclideanPoint 3) : Quaternion ℝ :=
  (4 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) • -(σ⁻¹ • pureQuaternion x)

/-- **[BDeSSqh, §7]**: `D_1^σ(x) = 2^{3/2}/(σ³γ_1) H_1(−√2 x/σ) e^{−|x|²/σ²}`. -/
theorem quaternionBenchmarkFilter_eq_hermite (σ γ : ℝ) (x : EuclideanPoint 3) :
    (2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2)) •
        quaternionHermite 1 (-((√2 / σ) • x)) = quaternionBenchmarkFilter σ γ x := by
  have h : (2 : ℝ) ^ ((3 : ℝ) / 2) * √2 = 4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num)]; norm_num
  rw [quaternionHermite_one, pureQuaternion_neg, pureQuaternion_smul, quaternionBenchmarkFilter]
  simp only [smul_smul, smul_neg]
  congr 2
  rw [show 2 ^ ((3 : ℝ) / 2) / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2) * (√2 / σ) =
    2 ^ ((3 : ℝ) / 2) * √2 / (σ ^ 3 * γ) * rexp (-euclideanNormSq x / σ ^ 2) * σ⁻¹ by ring, h]

/-- The filter function `quaternionHermiteFilter σ 1` of [BDeSSqh, §4.2] is `D_1^σ` with the
constant `γ_1 = cliffordHermiteTransformConst 3 1 0`. -/
theorem quaternionHermiteFilter_one (σ : ℝ) (x : EuclideanPoint 3) :
    quaternionHermiteFilter σ 1 x =
      quaternionBenchmarkFilter σ (cliffordHermiteTransformConst 3 1 0) x := by
  rw [← quaternionBenchmarkFilter_eq_hermite, quaternionHermiteFilter, cliffordHermiteWindow,
    euclideanNormSq_neg, ← Real.exp_nat_mul]
  congr 3
  field_simp
  ring

/-- The `ℍ` filter function is the image of the Clifford one under `quaternionCornerHom`. -/
theorem quaternionBenchmarkFilter_eq_quaternionCornerHom (σ γ : ℝ) (x : EuclideanPoint 3) :
    quaternionBenchmarkFilter σ γ x = quaternionCornerHom (cliffordBenchmarkFilter σ γ x) := by
  rw [cliffordBenchmarkFilter, map_smul, map_neg, map_smul, quaternionCornerHom_ι_eq_pureQuaternion]
  rfl

/-- The `ℍ` filter function is the pure quaternion of the vector one. -/
theorem quaternionBenchmarkFilter_eq_euclideanPureQuaternion (σ γ : ℝ) (x : EuclideanPoint 3) :
    quaternionBenchmarkFilter σ γ x =
      euclideanPureQuaternion (benchmarkFilter σ γ ((𝔢).symm x)) := by
  rw [benchmarkFilter, norm_sq_euclideanSpaceEquiv_symm, map_smul, map_neg, map_smul]
  rfl

/-- The `ℍ`-Hermite coefficients `L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dV(x)` of a real signal `L`
[BDeSSqh, §7]. -/
def quaternionBenchmarkCoefficient (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ) (p : EuclideanPoint 3) :
    Quaternion ℝ :=
  ∫ x, L x • quaternionBenchmarkFilter σ γ (p - x)

/-- **[BDeSSqh, §7]**: `L_1^σ(p) = 4/(σ³γ_1) ∫ L(x) (x − p)/σ e^{−|x−p|²/σ²} dV(x)`. -/
theorem quaternionBenchmarkCoefficient_eq (σ γ : ℝ) (L : EuclideanPoint 3 → ℝ)
    (p : EuclideanPoint 3) :
    quaternionBenchmarkCoefficient σ γ L p =
      (4 / (σ ^ 3 * γ)) • ∫ x, (L x * rexp (-euclideanNormSq (x - p) / σ ^ 2)) •
        (σ⁻¹ • pureQuaternion (x - p)) := by
  rw [quaternionBenchmarkCoefficient, ← integral_smul]
  congr 1; funext x
  rw [quaternionBenchmarkFilter, ← neg_sub x p, euclideanNormSq_neg, pureQuaternion_neg]
  module

/-- For a real signal, the `ℍ`-Hermite coefficient of order one of [BDeSSqh, §4.2] is
`L_1^σ(p) = ∫ L(x) D_1^σ(p − x) dV(x)` with `γ_1 = cliffordHermiteTransformConst 3 1 0`. -/
theorem quaternionHermiteCoeff_one (σ : ℝ) (L : EuclideanPoint 3 → ℝ) (p : EuclideanPoint 3) :
    quaternionHermiteCoeff σ (fun x => (L x : Quaternion ℝ)) 1 p =
      quaternionBenchmarkCoefficient σ (cliffordHermiteTransformConst 3 1 0) L p := by
  rw [quaternionHermiteCoeff, quaternionBenchmarkCoefficient, ← integral_smul]
  congr 1; funext x
  have h1 : -((√2 / σ) • (p - x)) = (√2 / σ) • (x - p) := by rw [← smul_neg, neg_sub]
  rw [← quaternionHermiteFilter_one, quaternionHermiteFilter, h1, neg_sub,
    Quaternion.coe_mul_eq_smul]
  simp only [smul_smul]
  congr 1
  ring

/-! ## The infinite rod -/

/-- The `ℍ`-Hermite coefficients of the infinite rod `δ(y)δ(z)` [BDeSSqh, §7]: the line integral
`∫_ℝ D_1^σ(p − t e₁) dt`. -/
def quaternionInfiniteRodCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : Quaternion ℝ :=
  ∫ t : ℝ, quaternionBenchmarkFilter σ γ (p - t • standardBasisVector 0)

/-- The `ℍ`-coefficients of the infinite rod are the pure quaternions of the vector ones. -/
theorem quaternionInfiniteRodCoefficient_eq_euclideanPureQuaternion (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionInfiniteRodCoefficient σ γ p =
      euclideanPureQuaternion (infiniteRodCoefficient σ γ ((𝔢).symm p)) := by
  simp_rw [quaternionInfiniteRodCoefficient, quaternionBenchmarkFilter_eq_euclideanPureQuaternion,
    euclideanSpaceEquiv_symm_sub_smul]
  exact euclideanPureQuaternion.integral_comp_comm (integrable_benchmarkFilter_line hσ γ _)

/-- The `ℍ`-coefficients of the infinite rod are the images of the Clifford ones. -/
theorem quaternionInfiniteRodCoefficient_eq_quaternionCornerHom (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionInfiniteRodCoefficient σ γ p =
      quaternionCornerHom (cliffordInfiniteRodCoefficient σ γ p) := by
  rw [cliffordInfiniteRodCoefficient_eq_ι hσ, quaternionCornerHom_ι_euclideanSpaceEquiv,
    quaternionInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**: the infinite rod,
`L_1^σ(p) = −4√π/(σ³γ_1) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e₂ + p_3e₁₂)`. -/
theorem quaternionInfiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionInfiniteRodCoefficient σ γ p =
      (-(4 * √π / (σ ^ 3 * γ)) * rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
        (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) := by
  rw [quaternionInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ, infiniteRodCoefficient_eq hσ]
  simp only [map_smul, map_add, euclideanPureQuaternion_single]
  rfl

/-- **[BDeSSqh, §7]**: the infinite rod's coefficients vanish at the sampling points on the
`x`-axis. -/
theorem quaternionInfiniteRodCoefficient_eq_zero (hσ : 0 < σ) (γ : ℝ) {p : EuclideanPoint 3}
    (h₂ : p 1 = 0) (h₃ : p 2 = 0) : quaternionInfiniteRodCoefficient σ γ p = 0 := by
  rw [quaternionInfiniteRodCoefficient_eq hσ, h₂, h₃]; simp

/-- **[BDeSSqh, §7]**, rapid decay of the infinite rod's coefficients:
`(p_2² + p_3²)^k L_1^σ(p) → 0` as `p_2² + p_3² → ∞`, uniformly in `p_1`, for every `k`. -/
theorem tendsto_pow_smul_quaternionInfiniteRodCoefficient (hσ : 0 < σ) (γ : ℝ) (k : ℕ) :
    Tendsto (fun p : EuclideanPoint 3 =>
        (p 1 ^ 2 + p 2 ^ 2) ^ k • quaternionInfiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanPoint 3 => p 1 ^ 2 + p 2 ^ 2) atTop) (𝓝 0) := by
  refine (tendsto_euclideanPureQuaternion_comp
    (tendsto_pow_smul_infiniteRodCoefficient hσ γ k)).congr fun p => ?_
  rw [map_smul, quaternionInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ]
  rfl

/-! ## The thin plate -/

/-- The `ℍ`-Hermite coefficients of the thin plate `δ(z)` [BDeSSqh, §7]: the plane integral
`∫_{ℝ²} D_1^σ(p − s e₁ − t e₂) ds dt`. -/
def quaternionThinPlateCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : Quaternion ℝ :=
  ∫ st : ℝ × ℝ, quaternionBenchmarkFilter σ γ
    (p - (st.1 • standardBasisVector 0 + st.2 • standardBasisVector 1))

/-- The `ℍ`-coefficients of the thin plate are the pure quaternions of the vector ones. -/
theorem quaternionThinPlateCoefficient_eq_euclideanPureQuaternion (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionThinPlateCoefficient σ γ p =
      euclideanPureQuaternion (thinPlateCoefficient σ γ ((𝔢).symm p)) := by
  have h : ∀ st : ℝ × ℝ,
      (𝔢).symm (p - (st.1 • standardBasisVector 0 + st.2 • standardBasisVector 1)) =
      (𝔢).symm p - (st.1 • EuclideanSpace.single 0 1 + st.2 • EuclideanSpace.single 1 1) :=
    fun st => by rw [map_sub, map_add, map_smul, map_smul]; rfl
  simp_rw [quaternionThinPlateCoefficient, quaternionBenchmarkFilter_eq_euclideanPureQuaternion, h]
  exact euclideanPureQuaternion.integral_comp_comm (integrable_benchmarkFilter_plane hσ γ _)

/-- The `ℍ`-coefficients of the thin plate are the images of the Clifford ones. -/
theorem quaternionThinPlateCoefficient_eq_quaternionCornerHom (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionThinPlateCoefficient σ γ p =
      quaternionCornerHom (cliffordThinPlateCoefficient σ γ p) := by
  rw [cliffordThinPlateCoefficient_eq_ι hσ, quaternionCornerHom_ι_euclideanSpaceEquiv,
    quaternionThinPlateCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**: the thin plate, `F_1^σ(p) = −4π/(σ²γ_1) e^{−p_3²/σ²} p_3 e₁₂`. -/
theorem quaternionThinPlateCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionThinPlateCoefficient σ γ p =
      (-(4 * π / (σ ^ 2 * γ)) * rexp (-p 2 ^ 2 / σ ^ 2) * p 2) • pureQuaternionUnit 2 := by
  rw [quaternionThinPlateCoefficient_eq_euclideanPureQuaternion hσ, thinPlateCoefficient_eq hσ]
  simp only [map_smul, euclideanPureQuaternion_single]
  rfl

/-- **[BDeSSqh, §7]**: the thin plate's coefficients vanish at the sampling points of the
`(x, y)`-plane. -/
theorem quaternionThinPlateCoefficient_eq_zero (hσ : 0 < σ) (γ : ℝ) {p : EuclideanPoint 3}
    (h : p 2 = 0) : quaternionThinPlateCoefficient σ γ p = 0 := by
  rw [quaternionThinPlateCoefficient_eq hσ, h]; simp

/-- **[BDeSSqh, §7]**: `F_1^σ(p) → 0` as `p_3 → ±∞`, uniformly in `(p_1, p_2)`. -/
theorem tendsto_quaternionThinPlateCoefficient (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionThinPlateCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => |p 2|) atTop) (𝓝 0) := by
  refine (tendsto_euclideanPureQuaternion_comp (tendsto_thinPlateCoefficient hσ γ)).congr
    fun p => ?_
  rw [quaternionThinPlateCoefficient_eq_euclideanPureQuaternion hσ]

/-! ## The semi-infinite rod -/

/-- The `ℍ`-Hermite coefficients of the semi-infinite rod `δ(y)δ(z)Y(x)` [BDeSSqh, §7]:
`∫_0^∞ D_1^σ(p − t e₁) dt`. -/
def quaternionSemiInfiniteRodCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : Quaternion ℝ :=
  ∫ t in Ioi (0 : ℝ), quaternionBenchmarkFilter σ γ (p - t • standardBasisVector 0)

/-- The `ℍ`-coefficients of the semi-infinite rod are the pure quaternions of the vector ones. -/
theorem quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionSemiInfiniteRodCoefficient σ γ p =
      euclideanPureQuaternion (semiInfiniteRodCoefficient σ γ ((𝔢).symm p)) := by
  simp_rw [quaternionSemiInfiniteRodCoefficient,
    quaternionBenchmarkFilter_eq_euclideanPureQuaternion, euclideanSpaceEquiv_symm_sub_smul]
  exact euclideanPureQuaternion.integral_comp_comm
    (integrable_benchmarkFilter_line hσ γ _).integrableOn

/-- The `ℍ`-coefficients of the semi-infinite rod are the images of the Clifford ones. -/
theorem quaternionSemiInfiniteRodCoefficient_eq_quaternionCornerHom (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionSemiInfiniteRodCoefficient σ γ p =
      quaternionCornerHom (cliffordSemiInfiniteRodCoefficient σ γ p) := by
  rw [cliffordSemiInfiniteRodCoefficient_eq_ι hσ, quaternionCornerHom_ι_euclideanSpaceEquiv,
    quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**: the semi-infinite rod, `R_1^σ(p) = e₁ (2/(σ²γ_1) e^{−|p|²/σ²})
− 2√π/(σ³γ_1) (1 + erf(p_1/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²} (p_2e₂ + p_3e₁₂)`. -/
theorem quaternionSemiInfiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionSemiInfiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-euclideanNormSq p / σ ^ 2)) • pureQuaternionUnit 0 -
        (2 * √π / (σ ^ 3 * γ) * (1 + erf (p 0 / σ)) * rexp (-p 1 ^ 2 / σ ^ 2) *
          rexp (-p 2 ^ 2 / σ ^ 2)) • (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) := by
  rw [quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ,
    semiInfiniteRodCoefficient_eq hσ, norm_sq_euclideanSpaceEquiv_symm]
  simp only [map_sub, map_smul, map_add, euclideanPureQuaternion_single]
  rfl

/-- **[BDeSSqh, §7]**: on the `x`-axis, `R_1^σ(p_1e₁) = e₁ (2/(σ²γ_1) e^{−p_1²/σ²})`. -/
theorem quaternionSemiInfiniteRodCoefficient_axis (hσ : 0 < σ) (γ t : ℝ) :
    quaternionSemiInfiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * rexp (-t ^ 2 / σ ^ 2)) • pureQuaternionUnit 0 := by
  rw [quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ, map_smul,
    show (𝔢).symm (standardBasisVector 0) = EuclideanSpace.single 0 1 from rfl,
    semiInfiniteRodCoefficient_axis hσ, map_smul, euclideanPureQuaternion_single]

/-- The `e₁`-component of `R_1^σ(t e₁)` is that of the vector coefficient. -/
theorem quaternionSemiInfiniteRodCoefficient_axis_imI (hσ : 0 < σ) (γ t : ℝ) :
    (quaternionSemiInfiniteRodCoefficient σ γ (t • standardBasisVector 0)).imI =
      semiInfiniteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0 := by
  rw [quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ,
    euclideanPureQuaternion_imI, map_smul]
  rfl

/-- **[BDeSSqh, §7]**: "These coefficients have an extreme value at the origin": on the axis the
`e₁`-component of `R_1^σ` has its maximum at the origin (`γ_1 > 0`). -/
theorem isMaxOn_quaternionSemiInfiniteRodCoefficient_axis {γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    IsMaxOn (fun t : ℝ => (quaternionSemiInfiniteRodCoefficient σ γ
      (t • standardBasisVector 0)).imI) univ 0 := by
  simp_rw [quaternionSemiInfiniteRodCoefficient_axis_imI hσ]
  exact isMaxOn_semiInfiniteRodCoefficient_axis hσ hγ

/-- **[BDeSSqh, §7]**: `R_1^σ(p) → 0` as `p_1 → −∞`, uniformly in `(p_2, p_3)`. -/
theorem tendsto_quaternionSemiInfiniteRodCoefficient_atBot (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionSemiInfiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atBot) (𝓝 0) := by
  refine (tendsto_euclideanPureQuaternion_comp
    (tendsto_semiInfiniteRodCoefficient_atBot hσ γ)).congr fun p => ?_
  rw [quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**, perpendicular for `p_1 → +∞`: `R_1^σ(p)` approaches the coefficient
`L_1^σ(p)` of the infinite rod, which has no `e₁`-component, uniformly in `(p_2, p_3)`. -/
theorem tendsto_quaternionSemiInfiniteRodCoefficient_sub_atTop (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => quaternionSemiInfiniteRodCoefficient σ γ p -
        quaternionInfiniteRodCoefficient σ γ p)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) := by
  refine (tendsto_euclideanPureQuaternion_comp
    (tendsto_semiInfiniteRodCoefficient_sub_atTop hσ γ)).congr fun p => ?_
  rw [quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ,
    quaternionInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ, map_sub]

/-- The infinite rod's `ℍ`-coefficients have no `e₁`-component. -/
theorem quaternionInfiniteRodCoefficient_imI (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    (quaternionInfiniteRodCoefficient σ γ p).imI = 0 := by
  rw [quaternionInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ, euclideanPureQuaternion_imI,
    infiniteRodCoefficient_apply_zero hσ]

/-- **[BDeSSqh, §7]**: the `e₁`-component of `R_1^σ(p)` tends to `0` as `p_1 → +∞`, uniformly
in `(p_2, p_3)`. -/
theorem tendsto_quaternionSemiInfiniteRodCoefficient_imI_atTop (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (fun p => (quaternionSemiInfiniteRodCoefficient σ γ p).imI)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) := by
  rw [show (fun p : EuclideanPoint 3 => p 0) = (fun p : ℝ³ => p 0) ∘ (𝔢).symm from rfl,
    ← comap_comap]
  refine ((tendsto_semiInfiniteRodCoefficient_apply_zero_atTop hσ γ).comp tendsto_comap).congr
    fun p => ?_
  rw [Function.comp_apply, quaternionSemiInfiniteRodCoefficient_eq_euclideanPureQuaternion hσ,
    euclideanPureQuaternion_imI]

/-! ## The finite rod -/

/-- The `ℍ`-Hermite coefficients of the finite rod `δ(y)δ(z)χ_{[−1,1]}(x)` [BDeSSqh, §7]:
`∫_{−1}^1 D_1^σ(p − t e₁) dt`. -/
def quaternionFiniteRodCoefficient (σ γ : ℝ) (p : EuclideanPoint 3) : Quaternion ℝ :=
  ∫ t in Icc (-1 : ℝ) 1, quaternionBenchmarkFilter σ γ (p - t • standardBasisVector 0)

/-- The `ℍ`-coefficients of the finite rod are the pure quaternions of the vector ones. -/
theorem quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionFiniteRodCoefficient σ γ p =
      euclideanPureQuaternion (finiteRodCoefficient σ γ ((𝔢).symm p)) := by
  simp_rw [quaternionFiniteRodCoefficient, quaternionBenchmarkFilter_eq_euclideanPureQuaternion,
    euclideanSpaceEquiv_symm_sub_smul]
  exact euclideanPureQuaternion.integral_comp_comm
    (integrable_benchmarkFilter_line hσ γ _).integrableOn

/-- The `ℍ`-coefficients of the finite rod are the images of the Clifford ones. -/
theorem quaternionFiniteRodCoefficient_eq_quaternionCornerHom (hσ : 0 < σ) (γ : ℝ)
    (p : EuclideanPoint 3) :
    quaternionFiniteRodCoefficient σ γ p =
      quaternionCornerHom (cliffordFiniteRodCoefficient σ γ p) := by
  rw [cliffordFiniteRodCoefficient_eq_ι hσ, quaternionCornerHom_ι_euclideanSpaceEquiv,
    quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**: the finite rod, `T_1^σ(p) = e₁ 2/(σ²γ_1) e^{−(p_2²+p_3²)/σ²}
(e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²}) − (p_2e₂ + p_3e₁₂) 2√π/(σ³γ_1)
(erf((1+p_1)/σ) − erf((p_1−1)/σ)) e^{−p_2²/σ²} e^{−p_3²/σ²}`. -/
theorem quaternionFiniteRodCoefficient_eq (hσ : 0 < σ) (γ : ℝ) (p : EuclideanPoint 3) :
    quaternionFiniteRodCoefficient σ γ p =
      (2 / (σ ^ 2 * γ) * rexp (-(p 1 ^ 2 + p 2 ^ 2) / σ ^ 2) *
          (rexp (-(1 + p 0) ^ 2 / σ ^ 2) - rexp (-(1 - p 0) ^ 2 / σ ^ 2))) • pureQuaternionUnit 0 -
        (2 * √π / (σ ^ 3 * γ) * (erf ((1 + p 0) / σ) - erf ((p 0 - 1) / σ)) *
          rexp (-p 1 ^ 2 / σ ^ 2) * rexp (-p 2 ^ 2 / σ ^ 2)) •
          (p 1 • pureQuaternionUnit 1 + p 2 • pureQuaternionUnit 2) := by
  rw [quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion hσ, finiteRodCoefficient_eq hσ,
    show p 0 - 1 = -1 + p 0 by ring]
  simp only [map_sub, map_smul, map_add, euclideanPureQuaternion_single]
  rfl

/-- **[BDeSSqh, §7]**: `T_1^σ(p) → 0` as `p_1 → +∞`, uniformly in `(p_2, p_3)`. -/
theorem tendsto_quaternionFiniteRodCoefficient_atTop (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionFiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atTop) (𝓝 0) := by
  refine (tendsto_euclideanPureQuaternion_comp
    (tendsto_finiteRodCoefficient_atTop hσ γ)).congr fun p => ?_
  rw [quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**: `T_1^σ(p) → 0` as `p_1 → −∞`, uniformly in `(p_2, p_3)`. -/
theorem tendsto_quaternionFiniteRodCoefficient_atBot (hσ : 0 < σ) (γ : ℝ) :
    Tendsto (quaternionFiniteRodCoefficient σ γ)
      (comap (fun p : EuclideanPoint 3 => p 0) atBot) (𝓝 0) := by
  refine (tendsto_euclideanPureQuaternion_comp
    (tendsto_finiteRodCoefficient_atBot hσ γ)).congr fun p => ?_
  rw [quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion hσ]

/-- **[BDeSSqh, §7]**: on the `x`-axis,
`T_1^σ(p_1e₁) = e₁ 2/(σ²γ_1) (e^{−(1+p_1)²/σ²} − e^{−(1−p_1)²/σ²})`. -/
theorem quaternionFiniteRodCoefficient_axis (hσ : 0 < σ) (γ t : ℝ) :
    quaternionFiniteRodCoefficient σ γ (t • standardBasisVector 0) =
      (2 / (σ ^ 2 * γ) * (rexp (-(1 + t) ^ 2 / σ ^ 2) - rexp (-(1 - t) ^ 2 / σ ^ 2))) •
        pureQuaternionUnit 0 := by
  rw [quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion hσ, map_smul,
    show (𝔢).symm (standardBasisVector 0) = EuclideanSpace.single 0 1 from rfl,
    finiteRodCoefficient_axis hσ, map_smul, euclideanPureQuaternion_single]

/-- The `e₁`-component of `T_1^σ(t e₁)` is that of the vector coefficient. -/
theorem quaternionFiniteRodCoefficient_axis_imI (hσ : 0 < σ) (γ t : ℝ) :
    (quaternionFiniteRodCoefficient σ γ (t • standardBasisVector 0)).imI =
      finiteRodCoefficient σ γ (t • EuclideanSpace.single 0 1) 0 := by
  rw [quaternionFiniteRodCoefficient_eq_euclideanPureQuaternion hσ,
    euclideanPureQuaternion_imI, map_smul]
  rfl

/-- **[BDeSSqh, §7], p. 17, refuted**: "They achieve a maximum value for `p_1 = 1` and a minimum
value for `p_1 = −1`" fails for the `e₁`-component, for every `σ > 0`, `γ_1 > 0`. -/
theorem not_isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis_printed {γ : ℝ} (hσ : 0 < σ)
    (hγ : 0 < γ) :
    ¬ (IsMaxOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ 1 ∧
      IsMinOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (-1)) := by
  simp_rw [quaternionFiniteRodCoefficient_axis_imI hσ]
  exact not_isMaxOn_isMinOn_finiteRodCoefficient_axis_printed hσ hγ

/-- **Corrected [BDeSSqh, §7]**: the `e₁`-component of `T_1^σ(p_1e₁)` has its maximum at
`p_1 = −(1 + s*)`, just left of `−1`, and its minimum at `p_1 = 1 + s*`, `s* > 0` the root of
`s e^{−s²/σ²} = (2+s) e^{−(2+s)²/σ²}`. -/
theorem isMaxOn_isMinOn_quaternionFiniteRodCoefficient_axis {γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    {s : ℝ} (hs0 : 0 < s) (hs : s * rexp (-s ^ 2 / σ ^ 2) = (2 + s) * rexp (-(2 + s) ^ 2 / σ ^ 2)) :
    IsMaxOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (-(1 + s)) ∧
      IsMinOn (fun t : ℝ => (quaternionFiniteRodCoefficient σ γ
        (t • standardBasisVector 0)).imI) univ (1 + s) := by
  simp_rw [quaternionFiniteRodCoefficient_axis_imI hσ]
  exact isMaxOn_isMinOn_finiteRodCoefficient_axis hσ hγ hs0 hs

end CliffordAnalysis
