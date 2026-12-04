/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteHeat
public import ClassicalAnalysis.Fourier.PolynomialMoments

/-!
# The combined continuous wavelet transform

[BS00, §3.3]: the wavelets `Ψ_n(θ, x) = e^{inθ} ψ_n(x)` on `[0, 2π[ × ℝᵐ`, in the coordinates `ℂ_m`:

* `hasDerivAt_exp_smul_cliffordHermiteWaveletFamily` — `(∂_t − Δ_b) e^{inθ} ψ_n^{√(2t), b} =
  (1/(4t)) (m − 2i∂_θ) e^{inθ} ψ_n^{√(2t), b}`;
* `summable_exp_smul_cliffordHermiteWavelet` — the generating series at `x₀ = e^{iθ}`,
  `∑ₙ e^{inθ}/n! ψ_n(x) = ψ₀(x) + ∑_{n ≥ 1} Ψ_n(θ, x)/n!`, convergent;
* `hasDerivAt_combinedWavelet` — `(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) Ψ_n^{√(2t), b, c} = 0`;
* `combinedCWT`, `combinedCWT_eq` — the transform `𝒯_n g(a, b, c) = ∫∫ (Ψ_n^{a,b,c})† g` and its
  second form; `combinedCWT_eq_exp_smul` — `𝒯_n g(a, b, c) = e^{inc} T_n[∫ e^{−inθ} g(θ, ·) dθ](a, b)`;
  `combinedCWT_exp_mul` — `𝒯_n` annihilates `e^{ikθ} φ(x)` for `k ≠ n`;
* `integral_smul_cliffordHermiteWaveletC` — `∫ q(x) ψ_n(x) dx = 0` for every real polynomial `q` of
  degree `< n` (by parts, `ψ_n = (−1)ⁿ ∂ⁿ e^{−|x|²/2}`); hence `cliffordWaveletTransform_polyBelow`,
  `combinedCWT_polyBelow` — `T_n` and `𝒯_n` annihilate `q(x) c` and `φ(θ) q(x) c`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real
open scoped LineDeriv

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-- `cliffordC` through the coordinates, a continuous linear map. -/
def cliffordCOfCoords (m : ℕ) : EuclideanCliffordCoordinates m →L[ℝ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap ((cliffordC m).comp (euclideanCliffordCoordinateEquiv m).symm.toLinearMap)

theorem cliffordCOfCoords_apply (a : EuclideanCliffordAlgebra m) :
    cliffordCOfCoords m (𝔈 a) = cliffordC m a := by
  simp [cliffordCOfCoords]

theorem hasDerivAt_cliffordC {F : ℝ → EuclideanCliffordAlgebra m} {F' : EuclideanCliffordAlgebra m} {t : ℝ}
    (h : HasDerivAt (fun s => 𝔈 (F s)) (𝔈 F') t) : HasDerivAt (fun s => cliffordC m (F s)) (cliffordC m F') t := by
  have := (cliffordCOfCoords m).hasFDerivAt.comp_hasDerivAt t h
  simpa [Function.comp_def, cliffordCOfCoords_apply] using this

/-- **[BS00, §3.3]**: `∂_θ e^{inθ} X = in e^{inθ} X`. -/
theorem hasDerivAt_exp_smul (n : ℕ) (X : CliffordCoordVec m) (θ : ℝ) :
    HasDerivAt (fun θ' : ℝ => Complex.exp (n * θ' * Complex.I) • X)
      ((n * Complex.I) • (Complex.exp (n * θ * Complex.I) • X)) θ := by
  have h : HasDerivAt (fun θ' : ℝ => Complex.exp (n * θ' * Complex.I)) (Complex.exp (n * θ * Complex.I) * (n * Complex.I)) θ := by
    have := ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ)).mul_const Complex.I |>.cexp
    simpa using this
  have := h.smul_const X
  rw [smul_smul, mul_comm]
  exact this

/-- **[BS00, §3.3]**: `(∂_t − Δ_b) e^{inθ} ψ_n^{√(2t), b}(x) = (1/(4t)) (m − 2i∂_θ) (e^{inθ} ψ_n^{√(2t), b}(x))`,
`t > 0`, with `∂_θ (e^{inθ} X) = in e^{inθ} X` (`hasDerivAt_exp_smul`); `Δ_b` acts on the real
wavelet, the factor `e^{inθ}` not depending on `b`. -/
theorem hasDerivAt_exp_smul_cliffordHermiteWaveletFamily (n : ℕ) (θ : ℝ) {t : ℝ} (ht : 0 < t)
    (b x : EuclideanPoint m) :
    HasDerivAt (fun s => Complex.exp (n * θ * Complex.I) • cliffordC m (cliffordHermiteWaveletFamily n √(2 * s) b x))
      (Complex.exp (n * θ * Complex.I) •
          cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) +
        ((1 / (4 * t) : ℝ) : ℂ) • ((m : ℂ) • (Complex.exp (n * θ * Complex.I) •
            cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x)) -
          (2 * Complex.I) • ((n * Complex.I) • (Complex.exp (n * θ * Complex.I) •
            cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x))))) t := by
  have h := (hasDerivAt_cliffordC (hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x)).const_smul
    (Complex.exp (n * θ * Complex.I))
  refine h.congr_deriv ?_
  rw [map_add, map_smul, smul_add, smul_comm (Complex.exp _) ((((m : ℝ) + 2 * n) / (4 * t) : ℝ))]
  congr 1
  rw [← Complex.coe_smul, smul_smul]
  simp only [smul_smul, ← sub_smul]
  congr 1
  push_cast
  field_simp
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-! ## The generating series at `x₀ = e^{iθ}` -/

/-- **[BS00, §3.3]**: the generating series `∑ₙ x₀ⁿ/n! ψ_n(x)` converges at `x₀ = e^{iθ}`, and
`∑ₙ e^{inθ}/n! ψ_n(x) = ψ₀(x) + ∑_{n ≥ 1} Ψ_n(θ, x)/n!`, `Ψ_n(θ, x) = e^{inθ} ψ_n(x)`. -/
theorem summable_exp_smul_cliffordHermiteWavelet (hm : 1 ≤ m) (θ : ℝ) (x : EuclideanPoint m) :
    Summable (fun n : ℕ => ((Complex.exp (θ * Complex.I)) ^ n / n.factorial) •
        cliffordC m (cliffordHermiteWavelet m n x)) ∧
      ∑' n : ℕ, ((Complex.exp (θ * Complex.I)) ^ n / n.factorial) • cliffordC m (cliffordHermiteWavelet m n x) =
        cliffordC m (cliffordHermiteWavelet m 0 x) + ∑' n : ℕ, (1 / (n + 1).factorial : ℂ) •
          (Complex.exp ((n + 1 : ℕ) * θ * Complex.I) • cliffordC m (cliffordHermiteWavelet m (n + 1) x)) := by
  have h2 := hasSum_hermiteGenerating_cliffordHermiteWavelet hm (2, x)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    (Metric.isBounded_range_of_tendsto_cofinite h2.summable.tendsto_cofinite_zero)
  set L := cliffordCOfCoords m
  have hb : ∀ n : ℕ, ‖((Complex.exp (θ * Complex.I)) ^ n / n.factorial) • cliffordC m (cliffordHermiteWavelet m n x)‖ ≤
      ‖L‖ * C * (1 / 2) ^ n := fun n => by
    have hCn := hC _ ⟨n, rfl⟩
    simp only at hCn
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at hCn
    rw [norm_smul, norm_div, norm_pow, Complex.norm_exp_ofReal_mul_I, one_pow, Complex.norm_natCast,
      ← cliffordCOfCoords_apply]
    have hL := L.le_opNorm (𝔈 (cliffordHermiteWavelet m n x))
    have hpow : (0 : ℝ) < 2 ^ n := by positivity
    have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    calc 1 / (n.factorial : ℝ) * ‖L (𝔈 (cliffordHermiteWavelet m n x))‖
        ≤ 1 / n.factorial * (‖L‖ * ‖𝔈 (cliffordHermiteWavelet m n x)‖) := by gcongr
      _ = ‖L‖ * (2 ^ n / n.factorial * ‖𝔈 (cliffordHermiteWavelet m n x)‖) * (1 / 2) ^ n := by
        rw [div_pow, one_pow]
        field_simp
      _ ≤ ‖L‖ * C * (1 / 2) ^ n := by gcongr
  have hs : Summable (fun n : ℕ => ((Complex.exp (θ * Complex.I)) ^ n / n.factorial) •
      cliffordC m (cliffordHermiteWavelet m n x)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (‖L‖ * C)) hb
  refine ⟨hs, ?_⟩
  rw [hs.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  congr 1
  refine tsum_congr fun n => ?_
  rw [smul_smul, ← Complex.exp_nat_mul]
  congr 2
  push_cast; ring_nf

/-! ## The wavelets `Ψ_n^{a,b,c}` -/

/-- `Ψ_n^{√(2t), b, c}(θ, x) = e^{in(θ − c)} ψ_n^{√(2t), b}(x)`. -/
def combinedWavelet (n : ℕ) (t : ℝ) (b : EuclideanPoint m) (c θ : ℝ) (x : EuclideanPoint m) : CliffordCoordVec m :=
  Complex.exp (n * (θ - c) * Complex.I) • cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x)

/-- `∂_c Ψ_n^{√(2t), b, c} = −in Ψ_n^{√(2t), b, c}`. -/
theorem hasDerivAt_combinedWavelet_c (n : ℕ) (t : ℝ) (b : EuclideanPoint m) (c θ : ℝ) (x : EuclideanPoint m) :
    HasDerivAt (fun c' => combinedWavelet n t b c' θ x) ((-(n * Complex.I)) • combinedWavelet n t b c θ x) c := by
  have h0 : HasDerivAt (fun c' : ℝ => (c' : ℂ)) 1 c := by
    simpa using (hasDerivAt_id c).ofReal_comp
  have h : HasDerivAt (fun c' : ℝ => Complex.exp (n * (θ - c') * Complex.I))
      (Complex.exp (n * (θ - c) * Complex.I) * (-(n * Complex.I))) c := by
    have := (((h0.const_sub (θ : ℂ)).const_mul (n : ℂ)).mul_const Complex.I).cexp
    refine this.congr_deriv ?_
    ring
  have := h.smul_const (cliffordC m (cliffordHermiteWaveletFamily n √(2 * t) b x))
  unfold combinedWavelet
  rw [smul_smul, mul_comm (-(↑n * Complex.I))]
  exact this

/-- **The differential equation of the combined wavelets** [BS00, §3.3]:
`(∂_t − Δ_b − (i/(2t)) ∂_c − m/(4t)) Ψ_n^{√(2t), b, c}(θ, x) = 0`, `t > 0`, with
`∂_c Ψ = −in Ψ` (`hasDerivAt_combinedWavelet_c`) and `Δ_b` on the real wavelet. -/
theorem hasDerivAt_combinedWavelet (n : ℕ) {t : ℝ} (ht : 0 < t) (b : EuclideanPoint m) (c θ : ℝ)
    (x : EuclideanPoint m) :
    HasDerivAt (fun s => combinedWavelet n s b c θ x)
      (Complex.exp (n * (θ - c) * Complex.I) •
          cliffordC m (smoothLaplacian (fun b' => cliffordHermiteWaveletFamily n √(2 * t) b' x) b) +
        (Complex.I / (2 * t)) • ((-(n * Complex.I)) • combinedWavelet n t b c θ x) +
        ((m : ℂ) / (4 * t)) • combinedWavelet n t b c θ x) t := by
  have h := (hasDerivAt_cliffordC (hasDerivAt_cliffordHermiteWaveletFamily_sqrt n ht b x)).const_smul
    (Complex.exp (n * (θ - c) * Complex.I))
  refine h.congr_deriv ?_
  rw [map_add, map_smul, smul_add, add_assoc, combinedWavelet, smul_smul, ← add_smul]
  congr 1
  rw [smul_comm (Complex.exp _) ((((m : ℝ) + 2 * n) / (4 * t) : ℝ)), ← Complex.coe_smul]
  congr 1
  push_cast
  field_simp
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-! ## The combined transform `𝒯_n` -/

section CombinedTransform

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- **The combined continuous wavelet transform** of [BS00, §3.3],
`𝒯_n g(a, b, c) = ∫₀^{2π} ∫_{ℝᵐ} (Ψ_n^{a,b,c}(θ, x))† g(θ, x) dx dθ`,
`Ψ_n^{a,b,c}(θ, x) = e^{in(θ − c)} ψ_n^{a,b}(x)`, for signals `g` on `[0, 2π[ × ℝᵐ`. -/
def combinedCWT (n : ℕ) (g : ℝ → E → V) (a : ℝ) (b : E) (c : ℝ) : V :=
  ∫ θ in (0 : ℝ)..(2 * π), ∫ x, cliffordPairingC m
    (Complex.exp (n * (θ - c) * Complex.I) • cliffordWaveletFamily (cliffordHermiteWaveletC m n) a b x) (g θ x)

theorem conj_exp_mul_I (r : ℝ) : (starRingEnd ℂ) (Complex.exp (r * Complex.I)) = Complex.exp (-(r * Complex.I)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]

/-- **The second form** [BS00, §3.3]:
`𝒯_n g(a, b, c) = ∫₀^{2π} e^{−in(θ − c)} (∫_{ℝᵐ} (ψ_n^{a,b}(x))† g(θ, x) dx) dθ`. -/
theorem combinedCWT_eq (n : ℕ) (g : ℝ → E → V) (a : ℝ) (b : E) (c : ℝ) :
    combinedCWT n g a b c = ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (-(n * (θ - c) * Complex.I)) •
      cliffordWaveletTransform (cliffordHermiteWaveletC m n) (g θ) a b := by
  rw [combinedCWT]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  rw [cliffordWaveletTransform, ← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  rw [cliffordPairingC_smul_left, show (n : ℂ) * (θ - c) * Complex.I = ((n * (θ - c) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, conj_exp_mul_I]

/-- **The combined transform filters out the frequencies `k ≠ n`** [BS00, §3.3]: for integers
`k ≠ n`, `𝒯_n [e^{ikθ} φ(x)] = 0`. -/
theorem combinedCWT_exp_mul {n : ℕ} {k : ℤ} (hk : k ≠ n) (φ : E → V) (a : ℝ) (b : E) (c : ℝ) :
    combinedCWT n (fun θ x => Complex.exp (k * θ * Complex.I) • φ x) a b c = 0 := by
  rw [combinedCWT_eq]
  simp only [cliffordWaveletTransform_const_smul, smul_smul]
  rw [intervalIntegral.integral_smul_const]
  have hkn : ((k - n : ℤ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast sub_ne_zero.2 hk) Complex.I_ne_zero
  have hpt : ∀ θ : ℝ, Complex.exp (-(n * (θ - c) * Complex.I)) * Complex.exp (k * θ * Complex.I) =
      Complex.exp (n * c * Complex.I) * Complex.exp (((k - n : ℤ) : ℂ) * Complex.I * θ) := fun θ => by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hkn]
  have h2 : Complex.exp (((k - n : ℤ) : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ)) = 1 := by
    rw [show ((k - n : ℤ) : ℂ) * Complex.I * ((2 * π : ℝ) : ℂ) = (k - n : ℤ) * (2 * π * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h2]
  simp

/-- **`𝒯_n g(a, b, c) = e^{inc} T_n[∫₀^{2π} e^{−inθ} g(θ, ·) dθ](a, b)`** [BS00, §3.3]: the combined
transform is the Clifford–Hermite transform of the `n`-th Fourier coefficient, for `g` integrable on
`[0, 2π] × ℝᵐ`. -/
theorem combinedCWT_eq_exp_smul (n : ℕ) {g : ℝ → E → V}
    (hg : Integrable (Function.uncurry g) ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume))
    (a : ℝ) (b : E) (c : ℝ) :
    combinedCWT n g a b c = Complex.exp (n * c * Complex.I) • cliffordWaveletTransform (cliffordHermiteWaveletC m n)
      (fun x => ∫ θ in (0 : ℝ)..(2 * π), Complex.exp (-(n * θ * Complex.I)) • g θ x) a b := by
  have h2π : (0 : ℝ) ≤ 2 * π := by positivity
  set ψ := cliffordHermiteWaveletC m n
  set fam := cliffordWaveletFamily ψ a b
  have hfam : Continuous fam := by
    change Continuous fun x : E => (a ^ (-(m : ℝ) / 2)) • ψ (a⁻¹ • (x - b))
    exact (continuous_const (y := (a ^ (-(m : ℝ) / 2) : ℝ))).smul
      (ψ.continuous.comp ((continuous_id.sub continuous_const).const_smul (a⁻¹ : ℝ)))
  set M := ‖(a ^ (-(m : ℝ) / 2) : ℝ)‖ * (SchwartzMap.seminorm ℂ 0 0) ψ
  have hM : ∀ x, ‖fam x‖ ≤ M := fun x => by
    rw [show fam x = (a ^ (-(m : ℝ) / 2) : ℝ) • ψ (a⁻¹ • (x - b)) from rfl, norm_smul]
    exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ ψ _) (norm_nonneg _)
  have he : ∀ θ : ℝ, ‖Complex.exp (-(n * (θ - c) * Complex.I))‖ = 1 := fun θ => by
    rw [show -(n * (θ - c) * Complex.I) = ((-(n * (θ - c)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have he' : ∀ θ : ℝ, ‖Complex.exp (-(n * θ * Complex.I))‖ = 1 := fun θ => by
    rw [show -(n * θ * Complex.I) = ((-(n * θ)) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hg1 : AEStronglyMeasurable (fun p : ℝ × E => g p.1 p.2)
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) := hg.1
  have hfam1 : AEStronglyMeasurable (fun p : ℝ × E => fam p.2)
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) := (hfam.comp continuous_snd).aestronglyMeasurable
  have hP : AEStronglyMeasurable (fun p : ℝ × E => cliffordPairingC m (fam p.2) (g p.1 p.2))
      ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) :=
    Continuous.comp_aestronglyMeasurable (g := fun q : V × V => cliffordPairingC m q.1 q.2)
      (f := fun p : ℝ × E => (fam p.2, g p.1 p.2)) continuous_cliffordPairingC (hfam1.prodMk hg1)
  have hF : Integrable (Function.uncurry fun (θ : ℝ) (x : E) => Complex.exp (-(n * (θ - c) * Complex.I)) •
      cliffordPairingC m (fam x) (g θ x)) ((volume.restrict (Set.Ioc 0 (2 * π))).prod volume) := by
    refine (hg.norm.const_mul (2 ^ m * M)).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine AEStronglyMeasurable.smul ((by fun_prop : Continuous fun p : ℝ × E =>
        Complex.exp (-(n * (p.1 - c) * Complex.I))).aestronglyMeasurable) ?_
      exact hP
    · simp only [Function.uncurry, norm_smul, he, one_mul]
      calc _ ≤ 2 ^ m * ‖fam p.2‖ * ‖g p.1 p.2‖ := norm_cliffordPairingC_le _ _
        _ ≤ 2 ^ m * M * ‖g p.1 p.2‖ := by gcongr; exact hM _
  rw [combinedCWT_eq, intervalIntegral.integral_of_le h2π, cliffordWaveletTransform, ← integral_smul]
  have hswap := integral_integral_swap hF
  rw [show (∫ θ in Set.Ioc 0 (2 * π), Complex.exp (-(n * (θ - c) * Complex.I)) •
      cliffordWaveletTransform ψ (g θ) a b) = ∫ θ in Set.Ioc 0 (2 * π), ∫ x,
        Complex.exp (-(n * (θ - c) * Complex.I)) • cliffordPairingC m (fam x) (g θ x) from
      setIntegral_congr_fun measurableSet_Ioc fun θ _ => by rw [cliffordWaveletTransform, ← integral_smul],
    hswap]
  refine integral_congr_ae ?_
  filter_upwards [hg.prod_left_ae] with x hx
  rw [intervalIntegral.integral_of_le h2π]
  have hx0 : Integrable (fun θ : ℝ => g θ x) (volume.restrict (Set.Ioc 0 (2 * π))) := hx
  have hx' : Integrable (fun θ : ℝ => Complex.exp (-(n * θ * Complex.I)) • g θ x)
      (volume.restrict (Set.Ioc 0 (2 * π))) :=
    hx0.norm.mono' (((by fun_prop : Continuous fun θ : ℝ =>
      Complex.exp (-(n * θ * Complex.I))).aestronglyMeasurable).smul hx0.1)
      (Filter.Eventually.of_forall fun θ => by
        change ‖Complex.exp (-(n * θ * Complex.I)) • g θ x‖ ≤ ‖g θ x‖
        rw [norm_smul, he', one_mul])
  rw [← ContinuousLinearMap.integral_comp_comm _ hx', ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
  simp only [map_smul, smul_smul]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  ring

/-! ## The polynomial behaviour filtered out -/

/-- `∂h(x) = ∑ⱼ eⱼ ∂ⱼh(x)` on `𝓢(ℝᵐ; ℂ_m)`. -/
theorem schwartzDirac_apply (h : CliffordSchwartz m) (x : E) :
    (schwartzDiracWeyl m).dirac h x =
      ∑ j, cliffordMulC (euclideanCliffordGenerator j) ((∂_{unitVec j} h) x) := by
  rw [DiracWeylSystem.dirac, LinearMap.sum_apply, sum_apply]
  rfl

/-- **The vanishing polynomial moments of `∂ⁿ g`**: `∫ q(x) ∂ⁿg(x) dx = 0` for `q` of degree `< n`. -/
theorem integral_smul_dirac_pow {n : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m n) (g : CliffordSchwartz m) :
    ∫ x, q x • (((schwartzDiracWeyl m).dirac ^ n) g) x = 0 := by
  induction n generalizing q with
  | zero =>
    rw [polyBelow_zero, Submodule.mem_bot] at hq
    simp [hq]
  | succ n ih =>
    set h := ((schwartzDiracWeyl m).dirac ^ n) g
    have hpow : ((schwartzDiracWeyl m).dirac ^ (n + 1)) g = (schwartzDiracWeyl m).dirac h := by
      rw [pow_succ', mul_apply_eq_comp]
    have hj : ∀ j : Fin m, ∫ x, q x • (∂_{unitVec j} h) x = 0 := fun j => by
      obtain ⟨q', hq', hd⟩ := exists_hasLineDerivAt_of_mem_polyBelow (unitVec j) hq
      rw [integral_smul_lineDerivOp_eq_neg hq hq' hd, ih hq', neg_zero]
    have hint : ∀ j : Fin m, Integrable fun x =>
        cliffordMulC (euclideanCliffordGenerator j) (q x • (∂_{unitVec j} h) x) := fun j =>
      (cliffordMulC (euclideanCliffordGenerator j)).integrable_comp
        (integrable_smul_of_mem_polyBelow hq (∂_{unitVec j} h))
    simp only [hpow, schwartzDirac_apply, Finset.smul_sum,
      ← ContinuousLinearMap.map_smul_of_tower (cliffordMulC _)]
    rw [integral_finsetSum _ fun j _ => hint j]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_smul_of_mem_polyBelow hq _), hj, map_zero]

/-- **The vanishing polynomial moments of the Clifford–Hermite wavelets** [BS00, §§2.4, 3.3]:
`∫ q(x) ψ_n(x) dx = 0` for every real polynomial `q` of degree `< n`. -/
theorem integral_smul_cliffordHermiteWaveletC {n : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m n) :
    ∫ x, q x • cliffordHermiteWaveletC m n x = 0 := by
  simp only [cliffordHermiteWaveletC, genCliffordHermiteWaveletSchwartz, smul_apply]
  simp only [smul_comm (q _) ((-1 : ℂ) ^ n * ((√2 ^ 0 : ℝ) : ℂ)⁻¹)]
  rw [integral_smul, integral_smul_dirac_pow hq, smul_zero]

/-- **`T_n` filters out the polynomial behaviour up to order `n − 1`** [BS00, §3.3]:
`T_n[q c](a, b) = 0` for every real polynomial `q` of degree `< n` and `c ∈ ℂ_m`. -/
theorem cliffordWaveletTransform_polyBelow {n : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m n) (c : V) {a : ℝ}
    (ha : 0 < a) (b : E) :
    cliffordWaveletTransform (cliffordHermiteWaveletC m n) (fun x => q x • c) a b = 0 := by
  set ψ := cliffordHermiteWaveletC m n
  set L : V →L[ℝ] V := ((cliffordCoordMulL m).flip c).restrictScalars ℝ ∘L (cliffordDaggerCLE m : V →L[ℝ] V)
  have hL : ∀ u, L u = cliffordPairingC m u c := fun u => rfl
  set q' : E → ℝ := fun y => a ^ (-(m : ℝ) / 2) * q (b + a • y)
  have hq' : q' ∈ polyBelow m n := (polyBelow m n).smul_mem (a ^ (-(m : ℝ) / 2)) (comp_affine_mem_polyBelow a b hq)
  have hF : ∀ y, cliffordPairingC m (cliffordWaveletFamily ψ a b (b + a • y)) (q (b + a • y) • c) =
      L (q' y • ψ y) := fun y => by
    rw [cliffordWaveletFamily, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
      (cliffordPairingC m ((a ^ (-(m : ℝ) / 2)) • ψ y)).map_smul_of_tower, ← hL, ← map_smul, smul_smul, mul_comm]
  have h0 : ∫ y, cliffordPairingC m (cliffordWaveletFamily ψ a b (b + a • y)) (q (b + a • y) • c) = 0 := by
    simp only [hF]
    rw [ContinuousLinearMap.integral_comp_comm _ (integrable_smul_of_mem_polyBelow hq' ψ),
      integral_smul_cliffordHermiteWaveletC hq', map_zero]
  have hs := Measure.integral_comp_smul (μ := volume)
    (fun y => cliffordPairingC m (cliffordWaveletFamily ψ a b (b + y)) (q (b + y) • c)) a
  rw [h0, finrank_euclideanSpace_fin] at hs
  rw [cliffordWaveletTransform, ← MeasureTheory.integral_add_left_eq_self (μ := (volume : Measure E))
    (f := fun x => cliffordPairingC m (cliffordWaveletFamily ψ a b x) (q x • c)) b]
  have ha' : |(a ^ m)⁻¹| ≠ 0 := abs_ne_zero.2 (inv_ne_zero (pow_ne_zero _ ha.ne'))
  exact (smul_eq_zero.1 hs.symm).resolve_left ha'

/-- **`𝒯_n` filters out the polynomial behaviour in `x` up to order `n − 1`** [BS00, §3.3]:
`𝒯_n[φ(θ) q(x) c] = 0` for every real polynomial `q` of degree `< n`. -/
theorem combinedCWT_polyBelow {n : ℕ} {q : E → ℝ} (hq : q ∈ polyBelow m n) (c : V) (φ : ℝ → ℂ) {a : ℝ}
    (ha : 0 < a) (b : E) (c' : ℝ) :
    combinedCWT n (fun θ x => φ θ • (q x • c)) a b c' = 0 := by
  rw [combinedCWT_eq]
  simp only [cliffordWaveletTransform_const_smul, cliffordWaveletTransform_polyBelow hq c ha, smul_zero,
    intervalIntegral.integral_zero]

end CombinedTransform

end CliffordAnalysis
