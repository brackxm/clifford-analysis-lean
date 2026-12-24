/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.HalfSpace.PoissonKernel
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Covering.DensityTheorem

/-!
# Non-tangential limits of the half-space Poisson integral

For `f ∈ Lᵖ(ℝⁿ)`, `1 ≤ p < ∞`, with values in a real Banach space, the Poisson integral
`u(x, z) = ∫ P_z(x − y) f(y) dy` tends to `f(x₀)` as `(x, z) → (x₀, 0)` inside every cone
`|x − x₀| < αz`, for almost every `x₀`
(`ae_tendsto_integral_halfSpacePoisson_nontangential`). The normalization `∫ P_z = 1` enters as
a hypothesis.

## The argument

* **The kernel**: `P_z(v) ≤ c_n 2^{(n+1)/2} z/(z + |v|)^{n+1}` (`halfSpacePoisson_le`), since
  `(z + |v|)² ≤ 2(z² + |v|²)`; in the cone, `z + |y − x₀| ≤ (1 + α)(z + |x − y|)`, so
  `P_z(x − y) ≤ c_n 2^{(n+1)/2}(1 + α)^{n+1} z/(z + |y − x₀|)^{n+1}`
  (`halfSpacePoisson_le_cone`).
* **Integrability**: `z/(z + d)^{n+1} ≤ z min(z, 1)^{−n−1}(1 + d)^{−n−1}`
  (`div_add_pow_le_mul_inv_one_add_pow`) and `(1 + |·|)^{−n−1}` is integrable
  (`integrable_inv_one_add_norm_pow`);
  a bounded integrable function times an `Lᵖ` function is integrable, from `t ≤ 1 + tᵖ`
  (`Integrable.smul_of_memLp`; at `p = 2` `Integrable.smul_of_memLp_two`), which applies to the
  weight `(1 + |y − x₀|)^{−n−1}` and to `P_z(x − ·)`.
* **Dyadic balls**: `z/(z + d)^{k+1} ≤ 2^{k+1} ∑ⱼ 2^{−j} (2^j z)^{−k} 1_{d < 2^j z}`
  (`div_add_pow_le_tsum`), so for `g ≥ 0` integrable whose averages over `B(x₀, r)` tend to `0`,
  `∫ z/(z + |y − x₀|)^{n+1} g(y) dy → 0` as `z → 0⁺` (`tendsto_integral_div_add_pow_mul`).
* **Lebesgue points**: for `g = |f − f(x₀)|` the kernel integral splits into `B(x₀, 1)`, where
  the previous step applies, and its complement, where the kernel is at most
  `2^{n+1} z (1 + |y − x₀|)^{−n−1}` (`tendsto_integral_div_add_pow_mul_norm_sub`); almost every
  point is a Lebesgue point (`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`).

Clifford-free; `CliffordAnalysis/Hardy/PoissonConeLimit.lean` uses `div_add_pow_le_tsum` for the ball.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## The kernel -/

/-- **An even power under the Poisson exponent**: `(t²)^{(n+1)/2} = t^{n+1}` for `t ≥ 0`. -/
theorem sq_rpow_succ_div_two {t : ℝ} (ht : 0 ≤ t) :
    (t ^ 2) ^ (((n : ℝ) + 1) / 2) = t ^ (n + 1) := by
  rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht,
    show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast]

/-- **The Poisson kernel is nonnegative** for `z ≥ 0`. -/
theorem halfSpacePoisson_nonneg {z : ℝ} (hz : 0 ≤ z) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ halfSpacePoisson n z v := by
  unfold halfSpacePoisson
  have : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **The Poisson kernel against the radial kernel**:
`P_z(v) ≤ c_n 2^{(n+1)/2} z/(z + |v|)^{n+1}` for `z > 0`. -/
theorem halfSpacePoisson_le {z : ℝ} (hz : 0 < z) (v : EuclideanSpace ℝ (Fin n)) :
    halfSpacePoisson n z v ≤ Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
      2 ^ (((n : ℝ) + 1) / 2) * (z / (z + ‖v‖) ^ (n + 1)) := by
  unfold halfSpacePoisson
  set p : ℝ := ((n : ℝ) + 1) / 2
  set c : ℝ := Real.Gamma p / Real.pi ^ p
  have hc : 0 ≤ c := by
    have : 0 < Real.Gamma p := Real.Gamma_pos_of_pos (by positivity)
    positivity
  set d := ‖v‖
  have hd : 0 ≤ d := norm_nonneg v
  have hQ : 0 < z ^ 2 + d ^ 2 := by positivity
  have hQp : 0 < (z ^ 2 + d ^ 2) ^ p := Real.rpow_pos_of_pos hQ p
  have h2p : 0 < (2 : ℝ) ^ p := Real.rpow_pos_of_pos two_pos p
  have hkey : (z + d) ^ (n + 1) ≤ 2 ^ p * (z ^ 2 + d ^ 2) ^ p := by
    rw [← sq_rpow_succ_div_two (n := n) (by positivity : 0 ≤ z + d),
      ← Real.mul_rpow two_pos.le hQ.le]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (z - d)]) (by positivity)
  calc c * z / (z ^ 2 + d ^ 2) ^ p = c * 2 ^ p * (z / (2 ^ p * (z ^ 2 + d ^ 2) ^ p)) := by
        field_simp
    _ ≤ c * 2 ^ p * (z / (z + d) ^ (n + 1)) := by gcongr

/-- **The Poisson kernel in a cone**: for `z > 0` and `|x − x₀| ≤ αz`,
`P_z(x − y) ≤ c_n 2^{(n+1)/2} (1 + α)^{n+1} z/(z + |y − x₀|)^{n+1}`. -/
theorem halfSpacePoisson_le_cone {z α : ℝ} (hz : 0 < z) (hα : 0 ≤ α)
    {x x₀ : EuclideanSpace ℝ (Fin n)} (hx : ‖x - x₀‖ ≤ α * z) (y : EuclideanSpace ℝ (Fin n)) :
    halfSpacePoisson n z (x - y) ≤ Real.Gamma (((n : ℝ) + 1) / 2) /
      Real.pi ^ (((n : ℝ) + 1) / 2) * 2 ^ (((n : ℝ) + 1) / 2) * (1 + α) ^ (n + 1) *
        (z / (z + ‖y - x₀‖) ^ (n + 1)) := by
  refine (halfSpacePoisson_le hz (x - y)).trans ?_
  have hc : 0 ≤ Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
      2 ^ (((n : ℝ) + 1) / 2) := by
    have : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  rw [mul_assoc _ ((1 + α) ^ (n + 1))]
  refine mul_le_mul_of_nonneg_left ?_ hc
  have htri : ‖y - x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ := by
    rw [norm_sub_rev x y]; exact norm_sub_le_norm_sub_add_norm_sub y x x₀
  have ha := norm_nonneg (x - y)
  have hle : z + ‖y - x₀‖ ≤ (1 + α) * (z + ‖x - y‖) := by nlinarith
  calc z / (z + ‖x - y‖) ^ (n + 1)
      = (1 + α) ^ (n + 1) * (z / ((1 + α) * (z + ‖x - y‖)) ^ (n + 1)) := by
        rw [mul_pow]; field_simp
    _ ≤ (1 + α) ^ (n + 1) * (z / (z + ‖y - x₀‖) ^ (n + 1)) := by
        gcongr

/-! ## Integrability -/

/-- **The radial kernel against `(1 + d)^{−n−1}`**: `z/(z + d)^{n+1} ≤
z min(z, 1)^{−n−1} (1 + d)^{−n−1}` for `z > 0`, `d ≥ 0`. -/
theorem div_add_pow_le_mul_inv_one_add_pow {z d : ℝ} (hz : 0 < z) (hd : 0 ≤ d) :
    z / (z + d) ^ (n + 1) ≤ z * ((min z 1) ^ (n + 1))⁻¹ * ((1 + d) ^ (n + 1))⁻¹ := by
  have hm : 0 < min z 1 := lt_min hz one_pos
  have hle : min z 1 * (1 + d) ≤ z + d := by
    have h1 := min_le_left z 1
    have h2 := min_le_right z 1
    nlinarith
  calc z / (z + d) ^ (n + 1) ≤ z / (min z 1 * (1 + d)) ^ (n + 1) := by gcongr
    _ = z * ((min z 1) ^ (n + 1))⁻¹ * ((1 + d) ^ (n + 1))⁻¹ := by
        rw [mul_pow]; field_simp

/-- **The radial kernel is bounded**: `z/(z + d)^{n+1} ≤ z^{−n}` for `z > 0`, `d ≥ 0`. -/
theorem div_add_pow_le_inv_pow {z d : ℝ} (hz : 0 < z) (hd : 0 ≤ d) :
    z / (z + d) ^ (n + 1) ≤ (z ^ n)⁻¹ := by
  calc z / (z + d) ^ (n + 1) ≤ z / z ^ (n + 1) := by gcongr; linarith
    _ = (z ^ n)⁻¹ := by rw [pow_succ]; field_simp

/-- **`(1 + |y − a|)^{−n−1}` is integrable** on `ℝⁿ`. -/
theorem integrable_inv_one_add_norm_pow (a : EuclideanSpace ℝ (Fin n)) :
    Integrable fun y : EuclideanSpace ℝ (Fin n) => ((1 + ‖y - a‖) ^ (n + 1))⁻¹ := by
  have h := integrable_one_add_norm (E := EuclideanSpace ℝ (Fin n)) (μ := volume)
    (r := ((n + 1 : ℕ) : ℝ)) (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  refine (h.comp_sub_right a).congr (Eventually.of_forall fun y => ?_)
  simp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

/-- **A bounded integrable function times an `Lᵖ` function is integrable**, `1 ≤ p < ∞`: if
`|φ| ≤ C` and `φ ∈ L¹`, `f ∈ Lᵖ`, then `φ f ∈ L¹`, since `|φ| |f| ≤ |φ| + C |f|ᵖ`. -/
theorem Integrable.smul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : α → ℝ} {f : α → F}
    (hφ : Integrable φ μ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) {p : ENNReal} (hp : 1 ≤ p) (hpt : p ≠ ⊤)
    (hf : MemLp f p μ) : Integrable (fun y => φ y • f y) μ := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le one_pos hp).ne'
  have hpr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hpt hp
  have hfp : Integrable (fun y => ‖f y‖ ^ p.toReal) μ := hf.integrable_norm_rpow hp0 hpt
  refine Integrable.mono' (hφ.abs.add (hfp.const_mul C)) (hφ.1.smul hf.aestronglyMeasurable)
    (Eventually.of_forall fun y => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  show |φ y| * ‖f y‖ ≤ |φ y| + C * ‖f y‖ ^ p.toReal
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC y)
  rcases le_total ‖f y‖ 1 with h | h
  · have h1 : |φ y| * ‖f y‖ ≤ |φ y| := mul_le_of_le_one_right (abs_nonneg _) h
    have h2 : 0 ≤ C * ‖f y‖ ^ p.toReal := mul_nonneg hC0 (Real.rpow_nonneg (norm_nonneg _) _)
    linarith
  · have h1 : ‖f y‖ ≤ ‖f y‖ ^ p.toReal := by
      simpa using Real.rpow_le_rpow_of_exponent_le h hpr
    have h2 : |φ y| * ‖f y‖ ≤ C * ‖f y‖ ^ p.toReal :=
      mul_le_mul (hC y) h1 (norm_nonneg _) hC0
    linarith [abs_nonneg (φ y)]

/-- **A bounded integrable function times an `L²` function is integrable**: if `|φ| ≤ C` and
`φ ∈ L¹`, `f ∈ L²`, then `φ f ∈ L¹`, since `|φ| |f| ≤ |φ| + C |f|²`. -/
theorem Integrable.smul_of_memLp_two {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : α → ℝ} {f : α → F}
    (hφ : Integrable φ μ) {C : ℝ} (hC : ∀ y, |φ y| ≤ C) (hf : MemLp f 2 μ) :
    Integrable (fun y => φ y • f y) μ :=
  Integrable.smul_of_memLp hφ hC one_le_two ENNReal.ofNat_ne_top hf

/-- **The weighted distance to a value is integrable**: `(1 + |y − a|)^{−n−1} |f(y) − c|` is
integrable for `f ∈ Lᵖ`, `1 ≤ p < ∞`. -/
theorem integrable_inv_one_add_norm_pow_mul_norm_sub {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {p : ENNReal} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hf : MemLp f p)
    (a : EuclideanSpace ℝ (Fin n)) (c : F) :
    Integrable fun y => ((1 + ‖y - a‖) ^ (n + 1))⁻¹ * ‖f y - c‖ := by
  have hφ := integrable_inv_one_add_norm_pow (n := n) a
  have hbd : ∀ y : EuclideanSpace ℝ (Fin n), |((1 + ‖y - a‖) ^ (n + 1))⁻¹| ≤ 1 := fun y => by
    rw [abs_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg (y - a)]))
  have h1 : Integrable fun y => ((1 + ‖y - a‖) ^ (n + 1))⁻¹ * ‖f y‖ :=
    Integrable.smul_of_memLp hφ hbd hp hpt hf.norm
  refine Integrable.mono' (h1.add (hφ.mul_const ‖c‖))
    (hφ.1.mul (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have : 0 ≤ ((1 + ‖y - a‖) ^ (n + 1))⁻¹ := by positivity
  calc ((1 + ‖y - a‖) ^ (n + 1))⁻¹ * ‖f y - c‖ ≤ ((1 + ‖y - a‖) ^ (n + 1))⁻¹ * (‖f y‖ + ‖c‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) this
    _ = _ := by simp only [Pi.add_apply]; ring

/-- **The radial kernel against a distance is integrable**: `z/(z + |y − x₀|)^{n+1} |f(y) − c|`
is integrable for `f ∈ Lᵖ`, `1 ≤ p < ∞`, `z > 0`. -/
theorem integrable_div_add_pow_mul_norm_sub {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {p : ENNReal} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hf : MemLp f p)
    {z : ℝ} (hz : 0 < z)
    (x₀ : EuclideanSpace ℝ (Fin n)) (c : F) :
    Integrable fun y => z / (z + ‖y - x₀‖) ^ (n + 1) * ‖f y - c‖ := by
  refine Integrable.mono' ((integrable_inv_one_add_norm_pow_mul_norm_sub hp hpt hf x₀ c).const_mul
    (z * ((min z 1) ^ (n + 1))⁻¹))
    ((by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) =>
      z / (z + ‖y - x₀‖) ^ (n + 1)).aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  calc z / (z + ‖y - x₀‖) ^ (n + 1) * ‖f y - c‖
      ≤ z * ((min z 1) ^ (n + 1))⁻¹ * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ * ‖f y - c‖ := by
        gcongr; exact div_add_pow_le_mul_inv_one_add_pow hz (norm_nonneg _)
    _ = _ := by ring

/-! ## Dyadic balls -/

/-- **The kernel by dyadic balls**:
`ρ/(ρ + d)^{k+1} ≤ 2^{k+1} ∑ⱼ 2^{−j} (2^j ρ)^{−k} 1_{d < 2^j ρ}`. -/
theorem div_add_pow_le_tsum (k : ℕ) {ρ d : ℝ} (hρ : 0 < ρ) (hd : 0 ≤ d) :
    Summable (fun j : ℕ => (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ *
      (Iio (2 ^ j * ρ)).indicator 1 d) ∧
    ρ / (ρ + d) ^ (k + 1) ≤ 2 ^ (k + 1) * ∑' j : ℕ, (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ *
      (Iio (2 ^ j * ρ)).indicator 1 d := by
  set T : ℕ → ℝ := fun j => (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * (Iio (2 ^ j * ρ)).indicator 1 d
  have hT0 : ∀ j, 0 ≤ T j := fun j => by
    simp only [T]; refine mul_nonneg (by positivity) ?_
    by_cases h : d ∈ Iio (2 ^ j * ρ) <;> simp [h]
  have hTle : ∀ j, T j ≤ (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ := fun j => by
    simp only [T]
    have h1 : ((2 ^ j * ρ) ^ k)⁻¹ ≤ (ρ ^ k)⁻¹ := by
      gcongr
      exact le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
    have h2 : (Iio (2 ^ j * ρ)).indicator (1 : ℝ → ℝ) d ≤ 1 := by
      by_cases h : d ∈ Iio (2 ^ j * ρ) <;> simp [h]
    calc (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * (Iio (2 ^ j * ρ)).indicator 1 d
        ≤ (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ k)⁻¹ * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ j * (ρ ^ k)⁻¹ := by rw [mul_one]; gcongr
  have hsum : Summable T :=
    Summable.of_nonneg_of_le hT0 hTle ((summable_geometric_two).mul_right _)
  refine ⟨hsum, ?_⟩
  have hρk : 0 < ρ ^ k := pow_pos hρ k
  by_cases hdρ : d < ρ
  · have hT : T 0 = (ρ ^ k)⁻¹ := by
      simp [T, show d ∈ Iio ρ from hdρ]
    calc ρ / (ρ + d) ^ (k + 1) ≤ ρ / ρ ^ (k + 1) := by
          gcongr; linarith
      _ = (ρ ^ k)⁻¹ := by rw [pow_succ]; field_simp
      _ ≤ 2 ^ (k + 1) * (ρ ^ k)⁻¹ :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = 2 ^ (k + 1) * T 0 := by rw [hT]
      _ ≤ 2 ^ (k + 1) * ∑' j, T j := by gcongr; exact hsum.le_tsum 0 fun j _ => hT0 j
  · push Not at hdρ
    obtain ⟨N, hN1, hN2⟩ := exists_nat_pow_near (show 1 ≤ d / ρ by rwa [le_div_iff₀ hρ, one_mul])
      (by norm_num : (1 : ℝ) < 2)
    have hdN : d < 2 ^ (N + 1) * ρ := by rwa [div_lt_iff₀ hρ] at hN2
    have hNd : 2 ^ N * ρ ≤ d := by rwa [le_div_iff₀ hρ] at hN1
    have hT : T (N + 1) = (1 / 2 : ℝ) ^ (N + 1) * ((2 ^ (N + 1) * ρ) ^ k)⁻¹ := by
      simp [T, show d ∈ Iio (2 ^ (N + 1) * ρ) from hdN]
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    calc ρ / (ρ + d) ^ (k + 1) ≤ ρ / (2 ^ N * ρ) ^ (k + 1) := by
          gcongr; linarith
      _ = 2 ^ (k + 1) * ((1 / 2 : ℝ) ^ (N + 1) * ((2 ^ (N + 1) * ρ) ^ k)⁻¹) := by
          have h : ((1 : ℝ) / 2) ^ N * 2 ^ N = 1 := by rw [← mul_pow]; norm_num
          field_simp
          linear_combination (-(ρ * ρ ^ k * 2 ^ (N * k) * 2 ^ k)) * h
      _ = 2 ^ (k + 1) * T (N + 1) := by rw [hT]
      _ ≤ 2 ^ (k + 1) * ∑' j, T j := by gcongr; exact hsum.le_tsum (N + 1) fun j _ => hT0 j

/-- **The radial kernel at a Lebesgue point**: for `g ≥ 0` integrable on `ℝⁿ` whose averages over
the closed balls `B(x₀, r)` tend to `0` as `r → 0⁺`, `∫ z/(z + |y − x₀|)^{n+1} g(y) dy → 0` as
`z → 0⁺`. -/
theorem tendsto_integral_div_add_pow_mul {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg0 : ∀ y, 0 ≤ g y)
    (hg : Integrable g) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hA : Tendsto (fun r : ℝ => ⨍ y in closedBall x₀ r, g y) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z : ℝ => ∫ y, z / (z + ‖y - x₀‖) ^ (n + 1) * g y) (𝓝[>] 0) (𝓝 0) := by
  set A : ℝ → ℝ := fun r => ⨍ y in closedBall x₀ r, g y
  set ω : ℝ := (volume : Measure (EuclideanSpace ℝ (Fin n))).real (ball 0 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set s : ℝ → ℝ := fun t => (t ^ n)⁻¹ * ∫ y in ball x₀ t, g y
  have hA0 : ∀ t, 0 ≤ A t := fun t => by
    simp only [A, setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg)
      (setIntegral_nonneg measurableSet_closedBall fun u _ => hg0 u)
  have hs0 : ∀ t, 0 < t → 0 ≤ s t := fun t ht =>
    mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun u _ => hg0 u)
  have hsle : ∀ t, 0 < t → s t ≤ ω * A t := fun t ht => by
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin n))).real (closedBall x₀ t) =
        t ^ n * ω := by
      rw [Measure.addHaar_real_closedBall volume x₀ ht.le, finrank_euclideanSpace_fin]
    have hI : ∫ y in closedBall x₀ t, g y = t ^ n * ω * A t := by
      simp only [A, setAverage_eq, smul_eq_mul, hvol]
      field_simp
    calc s t ≤ (t ^ n)⁻¹ * ∫ y in closedBall x₀ t, g y := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set hg.integrableOn (Eventually.of_forall hg0)
            ball_subset_closedBall.eventuallySubset
      _ = ω * A t := by rw [hI]; field_simp
  have hslim : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun t ht => hs0 t ht)
      (eventually_nhdsWithin_of_forall fun t ht => hsle t ht) ?_
    simpa using hA.const_mul ω
  -- a uniform bound for `s`
  obtain ⟨t₀, ht₀, hA1⟩ : ∃ t₀ > 0, ∀ t ∈ Ioo 0 t₀, A t < 1 := by
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hA.eventually (gt_mem_nhds one_pos))
    exact ⟨u, hu, fun t ht => hsub ht⟩
  set M := max ω ((t₀ ^ n)⁻¹ * ∫ y, g y)
  have hsM : ∀ t, 0 < t → s t ≤ M := fun t ht => by
    by_cases htt : t < t₀
    · exact (hsle t ht).trans ((mul_le_of_le_one_right hω.le (hA1 t ⟨ht, htt⟩).le).trans
        (le_max_left _ _))
    · push Not at htt
      refine le_trans ?_ (le_max_right _ _)
      simp only [s]
      exact mul_le_mul (inv_anti₀ (pow_pos ht₀ n) (pow_le_pow_left₀ ht₀.le htt n))
        (setIntegral_le_integral hg (Eventually.of_forall hg0))
        (setIntegral_nonneg measurableSet_ball fun u _ => hg0 u) (by positivity)
  -- the series
  set T : ℝ → ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun ρ j u =>
    (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ n)⁻¹ * (Iio (2 ^ j * ρ)).indicator 1 ‖u - x₀‖
  have hT0 : ∀ ρ, 0 < ρ → ∀ j u, 0 ≤ T ρ j u := fun ρ hρ j u => by
    simp only [T]
    refine mul_nonneg (by positivity) ?_
    by_cases h : ‖u - x₀‖ ∈ Iio (2 ^ j * ρ) <;> simp [h]
  have hTle : ∀ ρ, 0 < ρ → ∀ j u, T ρ j u ≤ (1 / 2 : ℝ) ^ j * (ρ ^ n)⁻¹ := fun ρ hρ j u => by
    simp only [T]
    have h1 : ((2 ^ j * ρ) ^ n)⁻¹ ≤ (ρ ^ n)⁻¹ := by
      gcongr
      exact le_mul_of_one_le_left hρ.le (one_le_pow₀ (by norm_num))
    have h2 : (Iio (2 ^ j * ρ)).indicator (1 : ℝ → ℝ) ‖u - x₀‖ ≤ 1 := by
      by_cases h : ‖u - x₀‖ ∈ Iio (2 ^ j * ρ) <;> simp [h]
    calc (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ n)⁻¹ * (Iio (2 ^ j * ρ)).indicator 1 ‖u - x₀‖
        ≤ (1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ n)⁻¹ * 1 := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ j * (ρ ^ n)⁻¹ := by rw [mul_one]; gcongr
  have hTmeas : ∀ ρ j, Measurable (T ρ j) := fun ρ j =>
    measurable_const.mul
      (((measurable_const : Measurable (1 : ℝ → ℝ)).indicator measurableSet_Iio).comp
        (by fun_prop))
  have hTsum : ∀ ρ, 0 < ρ → ∀ u, Summable fun j => T ρ j u := fun ρ hρ u =>
    (div_add_pow_le_tsum n hρ (norm_nonneg (u - x₀))).1
  have hTint : ∀ ρ j, ∫ u, T ρ j u * g u = (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ) := fun ρ j => by
    have : (fun u => T ρ j u * g u) = fun u => ((1 / 2 : ℝ) ^ j * ((2 ^ j * ρ) ^ n)⁻¹) *
        (ball x₀ (2 ^ j * ρ)).indicator g u := by
      funext u
      simp only [T]
      by_cases h : ‖u - x₀‖ < 2 ^ j * ρ
      · rw [indicator_of_mem (show _ ∈ Iio (2 ^ j * ρ) from h),
          indicator_of_mem (show u ∈ ball x₀ (2 ^ j * ρ) by rwa [mem_ball, dist_eq_norm]),
          Pi.one_apply, mul_one]
      · rw [indicator_of_notMem (show _ ∉ Iio (2 ^ j * ρ) from h),
          indicator_of_notMem (show u ∉ ball x₀ (2 ^ j * ρ) by rwa [mem_ball, dist_eq_norm])]
        simp
    rw [this, integral_const_mul, integral_indicator measurableSet_ball]
    simp only [s]; ring
  -- the bound by the series, for each `ρ > 0`
  have hbound : ∀ ρ, 0 < ρ → ∫ u, ρ / (ρ + ‖u - x₀‖) ^ (n + 1) * g u ≤
      2 ^ (n + 1) * ∑' j, (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ) := fun ρ hρ => by
    have hφmeas : Measurable fun u => ∑' j, T ρ j u :=
      measurable_of_tendsto_metrizable (f := fun N u => ∑ j ∈ Finset.range N, T ρ j u)
        (fun N => Finset.measurable_sum _ fun j _ => hTmeas ρ j)
        (tendsto_pi_nhds.2 fun u => (hTsum ρ hρ u).hasSum.tendsto_sum_nat)
    have hφle : ∀ u, ‖∑' j, T ρ j u‖ ≤ 2 * (ρ ^ n)⁻¹ := fun u => by
      rw [Real.norm_of_nonneg (tsum_nonneg fun j => hT0 ρ hρ j u)]
      calc ∑' j, T ρ j u ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j * (ρ ^ n)⁻¹ :=
            (hTsum ρ hρ u).tsum_le_tsum (fun j => hTle ρ hρ j u)
              ((summable_geometric_two).mul_right _)
        _ = 2 * (ρ ^ n)⁻¹ := by rw [tsum_mul_right, tsum_geometric_two]
    have hFint : ∀ j, Integrable (fun u => T ρ j u * g u) := fun j =>
      hg.bdd_mul (hTmeas ρ j).aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_of_nonneg (hT0 ρ hρ j u)]; exact hTle ρ hρ j u)
    have hFsum : Summable fun j => ∫ u, ‖T ρ j u * g u‖ := by
      refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun u => norm_nonneg _)
        (fun j => ?_) ((summable_geometric_two).mul_right M)
      rw [show (fun u => ‖T ρ j u * g u‖) = fun u => T ρ j u * g u from
        funext fun u => Real.norm_of_nonneg (mul_nonneg (hT0 ρ hρ j u) (hg0 u)), hTint]
      exact mul_le_mul_of_nonneg_left (hsM _ (by positivity)) (by positivity)
    have htsum := integral_tsum_of_summable_integral_norm hFint hFsum
    simp only [hTint] at htsum
    rw [htsum, ← integral_const_mul]
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun u => mul_nonneg (by positivity) (hg0 u))
      ((hg.bdd_mul hφmeas.aestronglyMeasurable (Eventually.of_forall hφle)).const_mul (2 ^ (n + 1))
        |>.congr (Eventually.of_forall fun u => by simp only [tsum_mul_right]))
      (Eventually.of_forall fun u => ?_)
    have h := (div_add_pow_le_tsum n hρ (norm_nonneg (u - x₀))).2
    simp only [tsum_mul_right]
    calc ρ / (ρ + ‖u - x₀‖) ^ (n + 1) * g u
        ≤ 2 ^ (n + 1) * (∑' j, T ρ j u) * g u := mul_le_mul_of_nonneg_right h (hg0 u)
      _ = 2 ^ (n + 1) * ((∑' j, T ρ j u) * g u) := by ring
  -- the series tends to `0`
  have hser : Tendsto (fun ρ => ∑' j, (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝[>] (0 : ℝ))
      (f := fun ρ j => (1 / 2 : ℝ) ^ j * s (2 ^ j * ρ)) (g := fun _ => 0)
      ((summable_geometric_two).mul_right M) (fun j => ?_)
      (eventually_nhdsWithin_of_forall fun ρ hρ j => ?_)
    · simpa using h
    · have h2 : Tendsto (fun ρ : ℝ => 2 ^ j * ρ) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul ((2 : ℝ) ^ j) :
            Tendsto (fun ρ : ℝ => 2 ^ j * ρ) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) => by
            show 0 < 2 ^ j * ρ; positivity)
      simpa using (hslim.comp h2).const_mul ((1 / 2 : ℝ) ^ j)
    · have hρ' : (0 : ℝ) < ρ := hρ
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hs0 _ (by positivity)))]
      exact mul_le_mul_of_nonneg_left (hsM _ (by positivity)) (by positivity)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun ρ (hρ : 0 < ρ) =>
    integral_nonneg fun u => mul_nonneg (by positivity) (hg0 u))
    (eventually_nhdsWithin_of_forall fun ρ hρ => hbound ρ hρ) ?_
  simpa using hser.const_mul (2 ^ (n + 1))

/-- **The radial kernel at a Lebesgue point of an `Lᵖ` function**: for `f ∈ Lᵖ(ℝⁿ)`,
`1 ≤ p < ∞`, and `x₀` with
`⨍_{B(x₀, r)} |f − f(x₀)| → 0` as `r → 0⁺`, `∫ z/(z + |y − x₀|)^{n+1} |f(y) − f(x₀)| dy → 0` as
`z → 0⁺`. -/
theorem tendsto_integral_div_add_pow_mul_norm_sub {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin n) → F} {p : ENNReal} (hp : 1 ≤ p) (hpt : p ≠ ⊤) (hf : MemLp f p)
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hA : Tendsto (fun r : ℝ => ⨍ y in closedBall x₀ r, ‖f y - f x₀‖) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun z : ℝ => ∫ y, z / (z + ‖y - x₀‖) ^ (n + 1) * ‖f y - f x₀‖) (𝓝[>] 0)
      (𝓝 0) := by
  have hgm : AEStronglyMeasurable fun y => ‖f y - f x₀‖ :=
    (hf.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have hw := integrable_inv_one_add_norm_pow_mul_norm_sub hp hpt hf x₀ (f x₀)
  set I := ∫ y, ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ * ‖f y - f x₀‖
  set g₁ := (ball x₀ 1).indicator fun y => ‖f y - f x₀‖
  have hg₁0 : ∀ y, 0 ≤ g₁ y := fun y => indicator_nonneg (fun y _ => norm_nonneg _) y
  have hg₁ : Integrable g₁ := by
    refine Integrable.mono' (hw.const_mul (2 ^ (n + 1))) (hgm.indicator measurableSet_ball)
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (hg₁0 y)]
    show (ball x₀ 1).indicator (fun y => ‖f y - f x₀‖) y ≤ _
    by_cases hy : y ∈ ball x₀ 1
    · rw [indicator_of_mem hy]
      rw [mem_ball, dist_eq_norm] at hy
      have h1 : (1 + ‖y - x₀‖) ^ (n + 1) ≤ 2 ^ (n + 1) := by
        gcongr; linarith
      have h2 : 0 < (1 + ‖y - x₀‖) ^ (n + 1) := by positivity
      calc ‖f y - f x₀‖ = 2 ^ (n + 1) * ((2 ^ (n + 1))⁻¹ * ‖f y - f x₀‖) := by field_simp
        _ ≤ 2 ^ (n + 1) * (((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ * ‖f y - f x₀‖) := by
            gcongr
    · rw [indicator_of_notMem hy]
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
  have hA₁ : Tendsto (fun r : ℝ => ⨍ y in closedBall x₀ r, g₁ y) (𝓝[>] 0) (𝓝 0) := by
    refine hA.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with r hr
    simp only [setAverage_eq]
    congr 1
    exact setIntegral_congr_fun measurableSet_closedBall fun y hy =>
      (indicator_of_mem (closedBall_subset_ball hr.2 hy) (fun y => ‖f y - f x₀‖)).symm
  have hlim₁ := tendsto_integral_div_add_pow_mul hg₁0 hg₁ hA₁
  have hlim₂ : Tendsto (fun z : ℝ => z * 2 ^ (n + 1) * I) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℝ => z * 2 ^ (n + 1) * I) (𝓝 0) (𝓝 (0 * 2 ^ (n + 1) * I)) :=
      (tendsto_id.mul_const _).mul_const _
    rw [zero_mul, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) =>
    integral_nonneg fun y => mul_nonneg (by positivity) (norm_nonneg _)) ?_
    (by simpa using hlim₁.add hlim₂)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from one_pos)] with z hz
  obtain ⟨hz0, hz1⟩ := hz
  have hk₁ : Integrable fun y => z / (z + ‖y - x₀‖) ^ (n + 1) * g₁ y :=
    hg₁.bdd_mul (by fun_prop : Measurable fun y : EuclideanSpace ℝ (Fin n) =>
        z / (z + ‖y - x₀‖) ^ (n + 1)).aestronglyMeasurable
      (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (by positivity)]; exact div_add_pow_le_inv_pow hz0 (norm_nonneg _))
  show _ ≤ (∫ y, z / (z + ‖y - x₀‖) ^ (n + 1) * g₁ y) + z * 2 ^ (n + 1) * I
  rw [← integral_const_mul, ← integral_add hk₁ (hw.const_mul _)]
  refine integral_mono_of_nonneg
    (Eventually.of_forall fun y => mul_nonneg (by positivity) (norm_nonneg _))
    (hk₁.add (hw.const_mul _)) (Eventually.of_forall fun y => ?_)
  have hp : 0 ≤ z * 2 ^ (n + 1) * (((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ * ‖f y - f x₀‖) :=
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (norm_nonneg _))
  by_cases hy : y ∈ ball x₀ 1
  · simp only [g₁, indicator_of_mem hy]
    linarith
  · simp only [g₁, indicator_of_notMem hy, mul_zero, zero_add]
    rw [mem_ball, dist_eq_norm, not_lt] at hy
    have hk : z / (z + ‖y - x₀‖) ^ (n + 1) ≤ z * 2 ^ (n + 1) * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ := by
      have hd : 0 < ‖y - x₀‖ := by linarith
      calc z / (z + ‖y - x₀‖) ^ (n + 1) ≤ z / ‖y - x₀‖ ^ (n + 1) := by gcongr; linarith
        _ = z * 2 ^ (n + 1) * ((2 * ‖y - x₀‖) ^ (n + 1))⁻¹ := by rw [mul_pow]; field_simp
        _ ≤ z * 2 ^ (n + 1) * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ := by gcongr; linarith
    calc z / (z + ‖y - x₀‖) ^ (n + 1) * ‖f y - f x₀‖
        ≤ z * 2 ^ (n + 1) * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ * ‖f y - f x₀‖ :=
          mul_le_mul_of_nonneg_right hk (norm_nonneg _)
      _ = _ := by ring

/-! ## Non-tangential limits -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **Non-tangential limits of the Poisson integral**: for `f ∈ Lᵖ(ℝⁿ)`, `1 ≤ p < ∞`, and a
Poisson kernel of
integral `1`, for almost every `x₀` and every aperture `α > 0`,
`∫ P_z(x − y) f(y) dy → f(x₀)` as `(x, z) → (x₀, 0)` inside the cone `|x − x₀| < αz`, `z > 0`. -/
theorem ae_tendsto_integral_halfSpacePoisson_nontangential {f : EuclideanSpace ℝ (Fin n) → F}
    {p : ENNReal} (hf : MemLp f p) (hp : 1 ≤ p := by norm_num) (hpt : p ≠ ⊤ := by norm_num) :
    ∀ᵐ x₀, ∀ α, 0 < α → Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ =>
        ∫ y, halfSpacePoisson n p.2 (p.1 - y) • f y)
      (𝓝[{p | 0 < p.2 ∧ ‖p.1 - x₀‖ < α * p.2}] (x₀, 0)) (𝓝 (f x₀)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub (μ := volume)
    (hf.locallyIntegrable hp) 1] with x₀ hx₀ α hα
  have hA : Tendsto (fun r : ℝ => ⨍ y in closedBall x₀ r, ‖f y - f x₀‖) (𝓝[>] 0) (𝓝 0) :=
    hx₀ (fun _ => x₀) id tendsto_id (eventually_nhdsWithin_of_forall fun r (hr : 0 < r) => by
      simp [hr.le])
  have hB := tendsto_integral_div_add_pow_mul_norm_sub hp hpt hf hA
  set K : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
    2 ^ (((n : ℝ) + 1) / 2) * (1 + α) ^ (n + 1)
  have hsnd : Tendsto Prod.snd (𝓝[{p : EuclideanSpace ℝ (Fin n) × ℝ |
      0 < p.2 ∧ ‖p.1 - x₀‖ < α * p.2}] (x₀, 0)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto (x₀, (0 : ℝ))).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun p hp => hp.1⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun p hp => ?_) (by simpa using (hB.comp hsnd).const_mul K)
  obtain ⟨x, z⟩ := p
  obtain ⟨hz, hx⟩ := hp
  simp only at hz hx ⊢
  have hPi : Integrable fun y => halfSpacePoisson n z (x - y) :=
    (integrable_halfSpacePoisson hz).comp_sub_left x
  have hPf : Integrable fun y => halfSpacePoisson n z (x - y) • f y := by
    refine Integrable.smul_of_memLp hPi (C := Real.Gamma (((n : ℝ) + 1) / 2) /
      Real.pi ^ (((n : ℝ) + 1) / 2) * 2 ^ (((n : ℝ) + 1) / 2) * (z ^ n)⁻¹) (fun y => ?_) hp hpt hf
    rw [abs_of_nonneg (halfSpacePoisson_nonneg hz.le _)]
    refine (halfSpacePoisson_le hz _).trans ?_
    have : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    gcongr
    exact div_add_pow_le_inv_pow hz (norm_nonneg _)
  have h1' : ∫ y, halfSpacePoisson n z (x - y) = 1 := by
    rw [integral_sub_left_eq_self (halfSpacePoisson n z) volume x]
    exact integral_halfSpacePoisson hz
  have hdiff : (∫ y, halfSpacePoisson n z (x - y) • f y) - f x₀ =
      ∫ y, halfSpacePoisson n z (x - y) • (f y - f x₀) := by
    simp_rw [smul_sub]
    rw [integral_sub hPf (hPi.smul_const _), integral_smul_const, h1', one_smul]
  rw [hdiff, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun y => norm_nonneg _)
    ((integrable_div_add_pow_mul_norm_sub hp hpt hf hz x₀ (f x₀)).const_mul K)
    (Eventually.of_forall fun y => ?_))
  simp only
  rw [norm_smul, Real.norm_of_nonneg (halfSpacePoisson_nonneg hz.le _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (halfSpacePoisson_le_cone hz hα.le hx.le y) (norm_nonneg _)

/-- **The Poisson integral of a bounded function tends to its value at a point of continuity**,
from every direction: for `f` bounded and measurable, continuous at `x₀`,
`∫ P_z(x − y) f(y) dy → f(x₀)` as `(x, z) → (x₀, 0)`, `z > 0`. Near `x₀` the continuity, away from
it `P_z(x − y) ≤ C z (1 + |y − x₀|)^{−n−1}` for `|x − x₀|` small. -/
theorem tendsto_integral_halfSpacePoisson_of_continuousAt {f : EuclideanSpace ℝ (Fin n) → F}
    (hfm : AEStronglyMeasurable f) {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hc : ContinuousAt f x₀) :
    Tendsto (fun p : EuclideanSpace ℝ (Fin n) × ℝ => ∫ y, halfSpacePoisson n p.2 (p.1 - y) • f y)
      (𝓝[{p | 0 < p.2}] (x₀, 0)) (𝓝 (f x₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 hc (ε / 2) (half_pos hε)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x₀)
  set c : ℝ := Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 1) / 2) *
    2 ^ (((n : ℝ) + 1) / 2)
  have hc0 : 0 ≤ c := by
    have : 0 < Real.Gamma (((n : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  set K : ℝ := c * 2 ^ (n + 1) * ((1 + δ) / δ) ^ (n + 1) * (2 * M)
  have hK : 0 ≤ K := by positivity
  set I : ℝ := ∫ y, ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹
  have hI : 0 ≤ I := integral_nonneg fun y => by positivity
  set A : ℝ := K * I + 1
  have hA : 0 < A := by positivity
  have hr : 0 < min (δ / 2) (ε / (2 * A)) := lt_min (half_pos hδ) (by positivity)
  filter_upwards [inter_mem_nhdsWithin {p : EuclideanSpace ℝ (Fin n) × ℝ | 0 < p.2}
    (Metric.ball_mem_nhds ((x₀, 0) : EuclideanSpace ℝ (Fin n) × ℝ) hr), self_mem_nhdsWithin]
    with p hp hp0
  obtain ⟨x, z⟩ := p
  have hz : 0 < z := hp0
  have hd := hp.2
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, Real.dist_eq, sub_zero,
    abs_of_pos hz] at hd
  obtain ⟨hx, hzr⟩ := hd
  have hx2 : ‖x - x₀‖ < δ / 2 := hx.trans_le (min_le_left _ _)
  have hzA : z < ε / (2 * A) := hzr.trans_le (min_le_right _ _)
  simp only
  have hPi : Integrable fun y => halfSpacePoisson n z (x - y) :=
    (integrable_halfSpacePoisson hz).comp_sub_left x
  have hPf : Integrable fun y => halfSpacePoisson n z (x - y) • f y :=
    hPi.smul_of_top_left (memLp_top_of_bound hfm M (Eventually.of_forall hM))
  have h1' : ∫ y, halfSpacePoisson n z (x - y) = 1 := by
    rw [integral_sub_left_eq_self (halfSpacePoisson n z) volume x]
    exact integral_halfSpacePoisson hz
  have hdiff : (∫ y, halfSpacePoisson n z (x - y) • f y) - f x₀ =
      ∫ y, halfSpacePoisson n z (x - y) • (f y - f x₀) := by
    simp_rw [smul_sub]
    rw [integral_sub hPf (hPi.smul_const _), integral_smul_const, h1', one_smul]
  have hw := integrable_inv_one_add_norm_pow (n := n) x₀
  -- the pointwise bound
  have hpt : ∀ y, ‖halfSpacePoisson n z (x - y) • (f y - f x₀)‖ ≤
      ε / 2 * halfSpacePoisson n z (x - y) + z * K * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ := by
    intro y
    have hP0 := halfSpacePoisson_nonneg hz.le (x - y)
    rw [norm_smul, Real.norm_of_nonneg hP0]
    have hfy : ‖f y - f x₀‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [hM y, hM x₀])
    by_cases hy : ‖y - x₀‖ < δ
    · have h1 : ‖f y - f x₀‖ ≤ ε / 2 := by
        have := hδf (by rwa [dist_eq_norm]); rw [dist_eq_norm] at this; exact this.le
      have h2 : 0 ≤ z * K * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 hP0]
    · push Not at hy
      set d := ‖y - x₀‖
      have hd0 : 0 < d := lt_of_lt_of_le hδ hy
      have hxy : d / 2 ≤ ‖x - y‖ := by
        have := norm_sub_norm_le (y - x₀) (x - x₀)
        rw [show y - x₀ - (x - x₀) = -(x - y) by abel, norm_neg] at this
        linarith
      have hP : halfSpacePoisson n z (x - y) ≤ c * (z / (d / 2) ^ (n + 1)) := by
        refine (halfSpacePoisson_le hz (x - y)).trans ?_
        gcongr
        linarith
      have hratio : (d / 2) ^ (n + 1) * (2 ^ (n + 1) * ((1 + δ) / δ) ^ (n + 1)) ≥
          (1 + d) ^ (n + 1) := by
        rw [← mul_pow, ← mul_pow]
        gcongr
        rw [div_mul_eq_mul_div, mul_div_assoc]
        have : (1 + d) ≤ d * ((1 + δ) / δ) := by
          rw [mul_div_assoc', le_div_iff₀ hδ]; nlinarith
        nlinarith
      have hpos : 0 < (1 + d) ^ (n + 1) := by positivity
      have hk : z / (d / 2) ^ (n + 1) ≤
          z * (2 ^ (n + 1) * ((1 + δ) / δ) ^ (n + 1)) * ((1 + d) ^ (n + 1))⁻¹ := by
        have hD : 0 < (d / 2) ^ (n + 1) := by positivity
        have h1 : 1 ≤ (d / 2) ^ (n + 1) * (2 ^ (n + 1) * ((1 + δ) / δ) ^ (n + 1)) *
            ((1 + d) ^ (n + 1))⁻¹ := by
          rw [le_mul_inv_iff₀ hpos, one_mul]; exact hratio
        rw [div_le_iff₀ hD]
        calc z = z * 1 := (mul_one z).symm
          _ ≤ z * ((d / 2) ^ (n + 1) * (2 ^ (n + 1) * ((1 + δ) / δ) ^ (n + 1)) *
              ((1 + d) ^ (n + 1))⁻¹) := mul_le_mul_of_nonneg_left h1 hz.le
          _ = _ := by ring
      have h3 : halfSpacePoisson n z (x - y) * ‖f y - f x₀‖ ≤
          c * (z * (2 ^ (n + 1) * ((1 + δ) / δ) ^ (n + 1)) * ((1 + d) ^ (n + 1))⁻¹) * (2 * M) :=
        mul_le_mul (hP.trans (mul_le_mul_of_nonneg_left hk hc0)) hfy (norm_nonneg _)
          (by positivity)
      have h4 : 0 ≤ ε / 2 * halfSpacePoisson n z (x - y) := by positivity
      calc _ ≤ _ := h3
        _ = z * K * ((1 + d) ^ (n + 1))⁻¹ := by simp only [K]; ring
        _ ≤ _ := le_add_of_nonneg_left h4
  rw [dist_eq_norm, hdiff]
  calc ‖∫ y, halfSpacePoisson n z (x - y) • (f y - f x₀)‖
      ≤ ∫ y, (ε / 2 * halfSpacePoisson n z (x - y) + z * K * ((1 + ‖y - x₀‖) ^ (n + 1))⁻¹) :=
        (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
          (Eventually.of_forall fun y => norm_nonneg _)
          ((hPi.const_mul _).add (hw.const_mul _)) (Eventually.of_forall hpt))
    _ = ε / 2 + z * K * I := by
        rw [integral_add (hPi.const_mul _) (hw.const_mul _), integral_const_mul,
          integral_const_mul, h1', mul_one]
    _ < ε := by
        have : z * K * I ≤ z * A := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hz.le
        have h5 : z * A < ε / 2 := by
          rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have := (lt_div_iff₀ (by positivity : 0 < 2 * A)).1 hzA
          linarith
        linarith

end ClassicalAnalysis
