/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Harmonic.Morera
public import CliffordAnalysis.Harmonic.LaurentKernel
public import CliffordAnalysis.Distribution.FundamentalSolution
public import Mathlib.MeasureTheory.Integral.PeakFunction

/-!
# The Cauchy integral formula on a box

**The Cauchy–Pompeiu formula** [BDS82, 9.5, p. 53] on a box, for `f` of class `C¹` near `[a, b]` and
`x` inside it, `f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y) − ∫_{[a, b]} E(y − x) D f(y) dy`
(`cliffordCoordinates_eq_boxFluxMul_fundamentalSolution_sub`), and `0` for `x` outside
(`boxFluxMul_fundamentalSolution_sub_of_notMem`); so **the Cauchy integral formula**
[BDS82, 9.6, p. 54] for `f` monogenic,

`f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y)`, `E(z) = −z/(σ(S^{n−1}) |z|ⁿ)`

(`boxFluxMul_fundamentalSolution_sub`; unnormalized, `boxFluxMul_cauchyKernel_sub`), and so, by
Morera's theorem, for `f` only continuous with vanishing flux through every box [BDS82, 10.3,
pp. 62–63] (`boxFluxMul_fundamentalSolution_sub_of_boxFlux_eq_zero`), `n ≥ 2`. Between two boxes
`[c, d] ⊆ [a, b]`, for `f` monogenic near `[a, b]` minus the interior of `[c, d]`,
`f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y) − ∫_{∂[c, d]} E(y − x) dσ_y f(y)`
(`cliffordCoordinates_eq_boxFluxMul_sub_boxFluxMul`), through a smooth cutoff `boxCutoff`, and
Cauchy's theorem `∫_{∂[a, b]} g dσ f = ∫_{∂[c, d]} g dσ f` between them [BDS82, 9.3, p. 52]
(`boxFluxMul_eq_boxFluxMul_of_between`), and around finitely many disjoint boxes, the residue theorem
in flux form [BDS82, 12.4.3, p. 102] (`boxFluxMul_eq_sum_boxFluxMul`); Morera's theorem for right
monogenic functions, `∫_{∂I} f dσ = 0` (`smoothRightMonogenicOnNhd_of_boxFluxMul_eq_zero`), and
Painlevé's (`smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_hyperplane`); the derivatives
by the differentiated kernel, `∂ᵥ f(x) = σ⁻¹ ∫_{∂[a, b]} (∂ᵥ K)(y − x) dσ_y f(y)`
(`fderiv_cliffordCoordinates_eq_boxFluxMul`, `hasFDerivAt_boxFluxMul_cauchyKernel_sub`); and
outside a box, for `f` with limit `A` at infinity, `f(x) = A − ∫_{∂[c, d]} E(y − x) dσ_y f(y)`
[BDS82, 9.8, p. 55] (`cliffordCoordinates_eq_sub_boxFluxMul_of_tendsto`), the flux through the
growing cubes `[−L, L]ⁿ` tending to `A`.

## The argument

No small cube is cut out around `x`. The regularized kernel `E_ε(z) = z/(|z|² + ε²)^{n/2}` is
smooth, with `E_ε D = −n ε² (|z|² + ε²)^{−n/2−1}` (`Distribution/FundamentalSolution.lean`), so
Stokes' theorem on the box (`boxFluxMul_eq_integral`) gives
`∫_{∂[a, b]} E_ε(y − x) dσ_y f(y) = −∫_{[a, b]} n ε² (|y − x|² + ε²)^{−n/2−1} f(y) dy +
∫_{[a, b]} E_ε(y − x) D f(y) dy`; the last term tends to its value at `ε = 0` by dominated convergence,
`|E_ε| ≤ |E|` and `E` being locally integrable.
The right side is an approximate identity of mass `σ(S^{n−1})` (`integral_cauchyMollifier`,
`regularizedDirac_eq_cauchyMollifier`, `tendsto_norm_pow_mul_cauchyMollifier`) and tends to
`−σ(S^{n−1}) f(x)` (mathlib's `tendsto_integral_comp_smul_smul_of_integrable'`); the left side is
continuous in `ε` up to `ε = 0`, every face missing `x`
(`continuous_integral_face_regularizedCauchyKernel`). The limit argument holds for any open set with
compact closure on which Stokes' theorem holds (`cauchyPompeiu_of_stokes`); the box is the open box
`∏ (aᵢ, bᵢ)`, a.e. equal to `[a, b]`, and the ball (`Harmonic/CauchyBall.lean`) is another instance.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- `D_r` commutes with translations. -/
theorem smoothRightDirac_comp_add (a : EuclideanPoint n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothRightDirac (fun y => f (y + a)) x = smoothRightDirac f (x + a) := by
  simp only [smoothRightDirac, smoothPartial]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext s
  have hupd : ∀ t : ℝ, Function.update x i t + a = Function.update (x + a) i (t + a i) := fun t => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [hupd]
  rw [deriv_comp_add_const (f := fun t => euclideanCliffordCoordinateEquiv n
    (f (Function.update (x + a) i t)) s)]
  rfl

/-- The flux `∫_{∂[a, b]} g dσ f` depends only on the values of `f` on the boundary of the box. -/
theorem boxFluxMul_congr_boundary {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h : ∀ y ∈ Icc a b, (∃ i, y i = a i ∨ y i = b i) → f₁ y = f₂ y) :
    boxFluxMul a b g f₁ = boxFluxMul a b g f₂ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    simp only [cliffordCoordinates_apply,
      h _ (insertNth_mem_Icc i ⟨hab i, le_rfl⟩ hw) ⟨i, Or.inr (by simp)⟩]
  · refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    simp only [cliffordCoordinates_apply,
      h _ (insertNth_mem_Icc i ⟨le_rfl, hab i⟩ hw) ⟨i, Or.inl (by simp)⟩]

/-- The flux `∫_{∂[a, b]} g dσ f` depends only on the values of `f` on the box. -/
theorem boxFluxMul_congr {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h : EqOn f₁ f₂ (Icc a b)) : boxFluxMul a b g f₁ = boxFluxMul a b g f₂ :=
  boxFluxMul_congr_boundary hab fun _ hy _ => h hy

/-- The flux `∫_{∂[a, b]} g dσ f` is real linear in `g`. -/
theorem boxFluxMul_smul_left (a b : EuclideanPoint (n + 1)) (r : ℝ)
    (g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    boxFluxMul a b (fun y => r • g y) f = r • boxFluxMul a b g f := by
  simp only [boxFluxMul, Finset.smul_sum, smul_sub, ← integral_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [cliffordCoordinates_apply]

/-- `|z|² ≥ zᵢ²`. -/
theorem sq_le_euclideanNormSq (z : EuclideanPoint n) (i : Fin n) : z i ^ 2 ≤ euclideanNormSq z :=
  Finset.single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem euclideanNormSq_sub_comm (y z : EuclideanPoint n) :
    euclideanNormSq (y - z) = euclideanNormSq (z - y) := by
  simp only [euclideanNormSq, Pi.sub_apply]
  exact Finset.sum_congr rfl fun j _ => by ring

local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "ιv" i => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1)) (standardBasisVector i)

/-- On a face `xᵢ = c` missing the point `x`, the regularized kernel `E_ε(· − x)` is jointly
continuous in `ε` and the point, `ε = 0` included. -/
theorem continuous_cliffordCoordinates_regularizedCauchyKernel_face {x : EuclideanPoint (n + 1)}
    (i : Fin (n + 1)) {c : ℝ} (hc : c ≠ x i) :
    Continuous fun p : ℝ × (Fin n → ℝ) =>
      𝔈 (regularizedCauchyKernel (n + 1) p.1 (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x)) := by
  have hz : Continuous fun p : ℝ × (Fin n → ℝ) => (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x) := by
    fun_prop
  have hN : Continuous fun z : EuclideanPoint (n + 1) => euclideanNormSq z := by
    simp only [euclideanNormSq]; fun_prop
  have hpos : ∀ p : ℝ × (Fin n → ℝ),
      euclideanNormSq (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x) + p.1 ^ 2 ≠ 0 := fun p => by
    have h1 := sq_le_euclideanNormSq (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x) i
    simp only [Pi.sub_apply, Fin.insertNth_apply_same] at h1
    have h2 : 0 < (c - x i) ^ 2 := by positivity [sub_ne_zero.2 hc]
    have := sq_nonneg p.1
    linarith
  have heq : (fun p : ℝ × (Fin n → ℝ) =>
      𝔈 (regularizedCauchyKernel (n + 1) p.1 (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x))) =
      fun p => ∑ j, regularizedCauchyKernelCoeff (n + 1) p.1 j
        (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x) • 𝔈 (ιv j) := by
    funext p; simp [regularizedCauchyKernel, map_sum, map_smul]
  rw [heq]
  refine continuous_finsetSum _ fun j _ => ?_
  have hcoef : Continuous fun p : ℝ × (Fin n → ℝ) => regularizedCauchyKernelCoeff (n + 1) p.1 j
      (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x) :=
    ((continuous_apply j).comp hz).mul
      (((hN.comp hz).add (continuous_fst.pow 2)).rpow_const fun p => Or.inl (hpos p))
  exact hcoef.smul continuous_const

/-- A face integral of `E_ε(· − x) eᵢ f` is continuous in `ε`, `ε = 0` included, for a face missing
`x` and `f` continuous. -/
theorem continuous_integral_face_regularizedCauchyKernel {x : EuclideanPoint (n + 1)}
    (i : Fin (n + 1)) {c : ℝ} (hc : c ≠ x i) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous (cliffordCoordinates f)) (α β : Fin n → ℝ) :
    Continuous fun ε : ℝ => ∫ w in Icc α β, cliffordCoordinates
      (fun y => regularizedCauchyKernel (n + 1) ε (y - x) * (ιv i) * f y) (i.insertNth c w) := by
  refine continuous_parametric_integral_of_continuous ?_ isCompact_Icc
  have heq : Function.uncurry (fun (ε : ℝ) (w : Fin n → ℝ) => cliffordCoordinates
      (fun y => regularizedCauchyKernel (n + 1) ε (y - x) * (ιv i) * f y) (i.insertNth c w)) =
      fun p : ℝ × (Fin n → ℝ) => 𝕄 (𝕄 (𝔈 (regularizedCauchyKernel (n + 1) p.1
        (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x))) (𝔈 (ιv i)))
        (cliffordCoordinates f (Fin.insertNth (α := fun _ => ℝ) i c p.2)) := by
    funext p; rcases p with ⟨ε, w⟩
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
  rw [heq]
  have hK := continuous_cliffordCoordinates_regularizedCauchyKernel_face (x := x) i hc
  have h1 : Continuous fun p : ℝ × (Fin n → ℝ) => 𝕄 (𝔈 (regularizedCauchyKernel (n + 1) p.1
      (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x))) := (𝕄).continuous.comp hK
  have h2 : Continuous fun p : ℝ × (Fin n → ℝ) => 𝕄 (𝔈 (regularizedCauchyKernel (n + 1) p.1
      (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x))) (𝔈 (ιv i)) := h1.clm_apply continuous_const
  have h3 : Continuous fun p : ℝ × (Fin n → ℝ) => 𝕄 (𝕄 (𝔈 (regularizedCauchyKernel (n + 1) p.1
      (Fin.insertNth (α := fun _ => ℝ) i c p.2 - x))) (𝔈 (ιv i))) := (𝕄).continuous.comp h2
  have h4 : Continuous fun p : ℝ × (Fin n → ℝ) =>
      cliffordCoordinates f (Fin.insertNth (α := fun _ => ℝ) i c p.2) := hf.comp (by fun_prop)
  exact h3.clm_apply h4

/-- The approximate identity at scale `ε = c⁻¹`: `n ε² (|z|² + ε²)^{−n/2−1} = cⁿ m(c (−z))`, `m` the
profile `cauchyMollifier`. -/
theorem regularizedDirac_eq_cauchyMollifier {c : ℝ} (hc : 0 < c) (z : EuclideanPoint n) :
    (n : ℝ) * (c⁻¹) ^ 2 * (euclideanNormSq z + (c⁻¹) ^ 2) ^ (-(n : ℝ) / 2 - 1) =
      c ^ n * cauchyMollifier n (c • -z) := by
  have hN := euclideanNormSq_nonneg z
  rw [cauchyMollifier, euclideanNormSq_smul, show euclideanNormSq (-z) = euclideanNormSq z by
    simp [euclideanNormSq]]
  rw [show c ^ 2 * euclideanNormSq z + 1 = c ^ 2 * (euclideanNormSq z + (c⁻¹) ^ 2) by
    field_simp, Real.mul_rpow (by positivity) (by positivity)]
  have hscale : c ^ n * (c ^ 2) ^ (-(n : ℝ) / 2 - 1) = (c⁻¹) ^ 2 := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le, ← Real.rpow_natCast c n,
      ← Real.rpow_add hc, inv_pow, ← Real.rpow_natCast c 2, ← Real.rpow_neg hc.le]
    congr 1
    push_cast; ring
  linear_combination (-(n : ℝ) * (euclideanNormSq z + (c⁻¹) ^ 2) ^ (-(n : ℝ) / 2 - 1)) * hscale

/-- The profile decays faster than `|z|⁻ⁿ`. -/
theorem tendsto_norm_pow_mul_cauchyMollifier :
    Tendsto (fun z : EuclideanPoint n => ‖z‖ ^ n * cauchyMollifier n z) (Bornology.cobounded _)
      (𝓝 0) := by
  have hlim : Tendsto (fun z : EuclideanPoint n => (n : ℝ) / ‖z‖ ^ 2) (Bornology.cobounded _)
      (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
  refine squeeze_zero' (Eventually.of_forall fun z => mul_nonneg (by positivity)
    (cauchyMollifier_nonneg z)) ?_ hlim
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 0)] with z hz
  have hsq := sq_norm_le_euclideanNormSq z
  have h1 : (euclideanNormSq z + 1) ^ (-(n : ℝ) / 2 - 1) ≤ (‖z‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have h2 : ‖z‖ ^ n * (‖z‖ ^ 2) ^ (-(n : ℝ) / 2 - 1) = (‖z‖ ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul hz.le, ← Real.rpow_natCast ‖z‖ n,
      ← Real.rpow_add hz, ← Real.rpow_neg_one, ← Real.rpow_mul hz.le]
    congr 1
    push_cast; ring
  calc ‖z‖ ^ n * cauchyMollifier n z
      = n * (‖z‖ ^ n * (euclideanNormSq z + 1) ^ (-(n : ℝ) / 2 - 1)) := by
        rw [cauchyMollifier]; ring
    _ ≤ n * (‖z‖ ^ n * (‖z‖ ^ 2) ^ (-(n : ℝ) / 2 - 1)) := by gcongr
    _ = n / ‖z‖ ^ 2 := by rw [h2, div_eq_mul_inv]

/-- `|E_ε| ≤ |E|`: the regularized Cauchy kernel is dominated by the Cauchy kernel. -/
theorem norm_cliffordCoordinates_regularizedCauchyKernel_le (ε : ℝ) (z : EuclideanPoint n) :
    ‖cliffordCoordinates (regularizedCauchyKernel n ε) z‖ ≤
      ‖cliffordCoordinates (cauchyKernel n) z‖ := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [cliffordCoordinates_apply, regularizedCauchyKernel_eq_smul, cauchyKernel_eq_smul_ι]
  have hρ : 0 < euclideanNormSq z :=
    lt_of_le_of_ne (euclideanNormSq_nonneg z) (euclideanNormSq_ne_zero hz).symm
  rw [cliffordCoordinates_apply, cliffordCoordinates_apply, regularizedCauchyKernel_eq_smul,
    cauchyKernel_eq_smul_ι, map_smul, map_smul, norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos
    (by positivity) _), abs_of_pos (Real.rpow_pos_of_pos hρ _)]
  exact Real.rpow_le_rpow_of_nonpos hρ (le_add_of_nonneg_right (sq_nonneg ε))
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ)); linarith)

/-- `E_ε → E` pointwise as `ε → 0`, at the origin included (both vanish there). -/
theorem tendsto_cliffordCoordinates_regularizedCauchyKernel (z : EuclideanPoint n) :
    Tendsto (fun ε => cliffordCoordinates (regularizedCauchyKernel n ε) z) (𝓝 0)
      (𝓝 (cliffordCoordinates (cauchyKernel n) z)) := by
  simp only [cliffordCoordinates_apply, regularizedCauchyKernel_eq_smul, cauchyKernel_eq_smul_ι,
    map_smul]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  have hρ : 0 < euclideanNormSq z :=
    lt_of_le_of_ne (euclideanNormSq_nonneg z) (euclideanNormSq_ne_zero hz).symm
  have h1 : Tendsto (fun ε : ℝ => euclideanNormSq z + ε ^ 2) (𝓝 0) (𝓝 (euclideanNormSq z)) := by
    simpa using ((continuous_pow 2).tendsto (0 : ℝ)).const_add (euclideanNormSq z)
  exact (h1.rpow_const (Or.inl hρ.ne')).smul_const _

/-- The approximate identity of mass `σ(S^{n−1})`:
`∫ cⁿ m(c (x − y)) g(y) dy → σ(S^{n−1}) g(x)` as `c → ∞`, `g` integrable, continuous at `x`, Banach. -/
theorem tendsto_integral_cauchyMollifier_smul {x : EuclideanPoint (n + 1)} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {g : EuclideanPoint (n + 1) → F}
    (hg : Integrable g) (hgx : ContinuousAt g x) :
    Tendsto (fun c : ℝ => ∫ y, (c ^ (n + 1) * cauchyMollifier (n + 1) (c • (x - y))) • g y)
      atTop (𝓝 ((sphereMeasure (n + 1)).real univ • g x)) := by
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hφ1 : ∫ z, σ⁻¹ * cauchyMollifier (n + 1) z = 1 := by
    rw [integral_const_mul, integral_cauchyMollifier (Nat.succ_pos n), inv_mul_cancel₀ hσ.ne']
  have hdec : Tendsto (fun z : EuclideanPoint (n + 1) =>
      ‖z‖ ^ Module.finrank ℝ (EuclideanPoint (n + 1)) * (σ⁻¹ * cauchyMollifier (n + 1) z))
      (Bornology.cobounded _) (𝓝 0) := by
    rw [Module.finrank_fin_fun]
    have := (tendsto_norm_pow_mul_cauchyMollifier (n := n + 1)).const_mul σ⁻¹
    rw [mul_zero] at this
    exact this.congr fun z => by ring
  have h := tendsto_integral_comp_smul_smul_of_integrable' (μ := volume)
    (φ := fun z => σ⁻¹ * cauchyMollifier (n + 1) z)
    (fun z => mul_nonneg (inv_nonneg.2 hσ.le) (cauchyMollifier_nonneg z)) hφ1 hdec hg hgx
  rw [Module.finrank_fin_fun] at h
  refine (h.const_smul σ).congr fun c => ?_
  rw [← integral_smul]
  congr 1
  funext y
  rw [smul_smul]
  congr 1
  field_simp

/-- The volume term of the Cauchy–Pompeiu formula, by dominated convergence:
`∫_S E_ε(y − x) h(y) dy → ∫_S E(y − x) h(y) dy` as `ε → 0⁺`, for `h` continuous and bounded on a
measurable `S` on which `|E(· − x)|` is integrable. -/
theorem tendsto_setIntegral_regularizedCauchyKernel_mul {x : EuclideanPoint (n + 1)}
    {S : Set (EuclideanPoint (n + 1))} (hS : MeasurableSet S)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hc : ContinuousOn (cliffordCoordinates h) S) {B : ℝ}
    (hB : ∀ y ∈ S, ‖cliffordCoordinates h y‖ ≤ B)
    (hKint : IntegrableOn (fun y => ‖cliffordCoordinates (cauchyKernel (n + 1)) (y - x)‖) S) :
    Tendsto (fun ε => ∫ y in S, cliffordCoordinates
        (fun y => regularizedCauchyKernel (n + 1) ε (y - x) * h y) y) (𝓝[>] 0)
      (𝓝 (∫ y in S, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * h y) y)) := by
  have hεK : ∀ ε y, cliffordCoordinates (fun y => regularizedCauchyKernel (n + 1) ε (y - x) * h y) y =
      𝕄 (cliffordCoordinates (regularizedCauchyKernel (n + 1) ε) (y - x))
        (cliffordCoordinates h y) := fun ε y => by
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
  have h0 : ∀ y, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * h y) y =
      𝕄 (cliffordCoordinates (cauchyKernel (n + 1)) (y - x)) (cliffordCoordinates h y) := fun y => by
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
  simp only [hεK, h0]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖𝕄‖ * ‖cliffordCoordinates (cauchyKernel (n + 1)) (y - x)‖ * B) ?_ ?_
    ((hKint.const_mul ‖𝕄‖).mul_const B) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine ContinuousOn.aestronglyMeasurable ?_ hS
    refine ((𝕄).continuous.comp_continuousOn ?_).clm_apply hc
    exact ((cliffordSmooth_regularizedCauchyKernel hε.ne').continuous.comp
      (continuous_id.sub continuous_const)).continuousOn
  · refine Eventually.of_forall fun ε => (ae_restrict_iff' hS).2
      (Eventually.of_forall fun y hy => ?_)
    refine ((𝕄).le_opNorm₂ _ _).trans ?_
    gcongr
    · exact norm_cliffordCoordinates_regularizedCauchyKernel_le ε _
    · exact hB y hy
  · refine Eventually.of_forall fun y => ?_
    have hc : Continuous fun u : EuclideanCliffordCoordinates (n + 1) =>
        𝕄 u (cliffordCoordinates h y) := (𝕄).continuous.clm_apply continuous_const
    exact ((hc.tendsto _).comp
      (tendsto_cliffordCoordinates_regularizedCauchyKernel (y - x))).mono_left nhdsWithin_le_nhds

/-- **The Cauchy–Pompeiu formula from Stokes' theorem**, unnormalized: if a flux functional `Φ` satisfies
Stokes' theorem `Φ(g) = ∫_Ω ((g D) f + g (D f))` for every `g` of class `C¹` on `U`, and is continuous
along the regularized kernels `E_ε(· − x)`, `ε = 0` included, then
`Φ(K(· − x)) = −σ(S^n) f(x) + ∫_Ω K(y − x) D f(y) dy`, `K(z) = z/|z|^{n+1}`, for `x ∈ Ω`. Here `Ω` is open with
`Ω ⊆ C ⊆ U`, `C` compact, and `f` of class `C¹` on the open `U`: the argument of
the box (`boxFluxMul_cauchyKernel_sub_eq`) and the ball (`Harmonic/CauchyBall.lean`) are instances. -/
theorem cauchyPompeiu_of_stokes {Ω C U : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hC : IsCompact C) (hΩC : Ω ⊆ C) (hU : IsOpen U) (hsub : C ⊆ U) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f U)
    (Φ : (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) → EuclideanCliffordCoordinates (n + 1))
    (hStokes : ∀ g, CliffordContDiffOn 1 g U →
      Φ g = ∫ y in Ω, cliffordCoordinates (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y) y)
    (hcont : Continuous fun ε => Φ (fun y => regularizedCauchyKernel (n + 1) ε (y - x))) :
    Φ (fun y => cauchyKernel (n + 1) (y - x)) =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in Ω, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hxI : x ∈ C := hΩC hx
  have hB := hC
  have hBo := hΩC
  have hBm := hΩ.measurableSet
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  set K : ℝ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun ε y =>
    regularizedCauchyKernel (n + 1) ε (y - x)
  have hK0 : K 0 = fun y => cauchyKernel (n + 1) (y - x) := by
    funext y
    simp [K, regularizedCauchyKernel, cauchyKernel, regularizedCauchyKernelCoeff, cauchyKernelCoeff]
  -- for `ε > 0`, Stokes
  set g := (Ω).indicator (cliffordCoordinates f)
  have hN : Continuous fun z : EuclideanPoint (n + 1) => euclideanNormSq z := by
    simp only [euclideanNormSq]; fun_prop
  have hDc : ContinuousOn (cliffordCoordinates (smoothDirac f)) U :=
    continuousOn_cliffordCoordinates_smoothDirac hU hf
  have heq : ∀ s : ℝ, 0 < s → Φ (K s⁻¹) =
      -(∫ y, (s ^ (n + 1) * cauchyMollifier (n + 1) (s • (x - y))) • g y) +
        ∫ y in Ω, cliffordCoordinates (fun y => K s⁻¹ y * smoothDirac f y) y := by
    intro s hs
    have hε : s⁻¹ ≠ 0 := inv_ne_zero hs.ne'
    have hKs : ContDiff ℝ ∞ (cliffordCoordinates (regularizedCauchyKernel (n + 1) s⁻¹)) :=
      cliffordSmooth_regularizedCauchyKernel hε
    have hK1 : CliffordContDiffOn 1 (K s⁻¹) U := by
      unfold CliffordContDiffOn
      have : cliffordCoordinates (K s⁻¹) =
          cliffordCoordinates (regularizedCauchyKernel (n + 1) s⁻¹) ∘ fun y => y - x := rfl
      rw [this]
      exact ((hKs.comp (contDiff_id.sub contDiff_const)).of_le (by simp)).contDiffOn
    set δ : EuclideanPoint (n + 1) → ℝ := fun y => ((n + 1 : ℕ) : ℝ) * (s⁻¹) ^ 2 *
      (euclideanNormSq (y - x) + (s⁻¹) ^ 2) ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1)
    have hRd : ∀ y, smoothRightDirac (K s⁻¹) y =
        -algebraMap ℝ (EuclideanCliffordAlgebra (n + 1)) (δ y) := by
      intro y
      have : K s⁻¹ = fun y => regularizedCauchyKernel (n + 1) s⁻¹ (y + -x) := by
        funext y; simp [K, sub_eq_add_neg]
      rw [this, smoothRightDirac_comp_add, smoothRightDirac_regularizedCauchyKernel hε,
        ← sub_eq_add_neg]
    have hRf : ∀ y, cliffordCoordinates (fun y => smoothRightDirac (K s⁻¹) y * f y) y =
        -(δ y • cliffordCoordinates f y) := fun y => by
      simp [cliffordCoordinates_apply, hRd, Algebra.algebraMap_eq_smul_one]
    have hδc : Continuous δ := continuous_const.mul
      (((hN.comp (continuous_id.sub continuous_const)).add continuous_const).rpow_const
        fun y => Or.inl (add_pos_of_nonneg_of_pos (euclideanNormSq_nonneg _)
          (pow_pos (inv_pos.2 hs) 2)).ne')
    have h1 : IntegrableOn (fun y => cliffordCoordinates
        (fun y => smoothRightDirac (K s⁻¹) y * f y) y) (Ω) :=
      ((((hδc.continuousOn.smul (hfc.mono hsub))).neg).integrableOn_compact hB).mono_set hBo
        |>.congr_fun (fun y _ => (hRf y).symm) hBm
    have h2 : IntegrableOn (fun y => cliffordCoordinates (fun y => K s⁻¹ y * smoothDirac f y) y)
        (Ω) := by
      have hc2 : ContinuousOn (fun y => 𝕄 (cliffordCoordinates (K s⁻¹) y)
          (cliffordCoordinates (smoothDirac f) y)) (C) :=
        ((𝕄).continuous.comp_continuousOn
          (hKs.continuous.comp (continuous_id.sub continuous_const)).continuousOn).clm_apply
          (hDc.mono hsub)
      exact ((hc2.integrableOn_compact hB).mono_set hBo).congr_fun (fun y _ => by
        simp [cliffordCoordinates_apply, cliffordMulCoord_apply]) hBm
    rw [hStokes _ hK1]
    rw [setIntegral_congr_fun hBm (g := fun y =>
      cliffordCoordinates (fun y => smoothRightDirac (K s⁻¹) y * f y) y +
        cliffordCoordinates (fun y => K s⁻¹ y * smoothDirac f y) y) fun y _ => by
      simp [cliffordCoordinates_apply]]
    rw [integral_add h1 h2, add_left_inj, ← integral_indicator hBm, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ Ω
    · simp only [indicator_of_mem hy, g]
      rw [hRf]
      simp only [δ]
      rw [regularizedDirac_eq_cauchyMollifier hs, neg_sub]
    · simp [indicator_of_notMem hy, g]
  -- the approximate identity
  have hpeak : Tendsto (fun s : ℝ => ∫ y, (s ^ (n + 1) * cauchyMollifier (n + 1) (s • (x - y))) • g y)
      atTop (𝓝 (σ • cliffordCoordinates f x)) := by
    have hg : Integrable g :=
      (((hfc.mono hsub).integrableOn_compact hB).mono_set hBo).integrable_indicator hBm
    have hgx : ContinuousAt g x :=
      (hfc.continuousAt (hU.mem_nhds (hsub hxI))).congr
        (by filter_upwards [hΩ.mem_nhds hx] with y hy; simp [g, indicator_of_mem hy])
    rw [← show g x = cliffordCoordinates f x from indicator_of_mem hx _]
    exact tendsto_integral_cauchyMollifier_smul hg hgx
  -- the volume term, by dominated convergence
  set T0 := ∫ y in Ω,
    cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y
  obtain ⟨B, hBd⟩ := hB.exists_bound_of_continuousOn (hDc.mono hsub)
  have hKint : IntegrableOn (fun y => ‖cliffordCoordinates (cauchyKernel (n + 1)) (y - x)‖) Ω := by
    have hC' : IsCompact ((fun y => y - x) '' C) := hC.image (continuous_id.sub continuous_const)
    have hloc := (locallyIntegrable_cliffordCoordinates_cauchyKernel (n := n + 1)).integrableOn_isCompact hC'
    have := ((measurePreserving_sub_right volume x).integrableOn_comp_preimage
      (measurableEmbedding_subRight x)).2 hloc
    exact (this.mono_set (hΩC.trans (subset_preimage_image _ _))).norm
  have hTε : Tendsto (fun ε => ∫ y in Ω, cliffordCoordinates
      (fun y => K ε y * smoothDirac f y) y) (𝓝[>] 0) (𝓝 T0) :=
    tendsto_setIntegral_regularizedCauchyKernel_mul hBm ((hDc.mono hsub).mono hBo)
      (fun y hy => hBd y (hBo hy)) hKint
  have hT : Tendsto (fun s : ℝ => ∫ y in Ω, cliffordCoordinates
      (fun y => K s⁻¹ y * smoothDirac f y) y) atTop (𝓝 T0) :=
    hTε.comp tendsto_inv_atTop_nhdsGT_zero
  -- the two limits
  have hL : Tendsto (fun s : ℝ => Φ (K s⁻¹)) atTop
      (𝓝 (Φ (fun y => cauchyKernel (n + 1) (y - x)))) := by
    rw [← hK0]
    exact (hcont.tendsto 0).comp tendsto_inv_atTop_zero
  have hRl : Tendsto (fun s : ℝ => Φ (K s⁻¹)) atTop
      (𝓝 (-(σ • cliffordCoordinates f x) + T0)) :=
    (hpeak.neg.add hT).congr' ((eventually_gt_atTop 0).mono fun s hs => (heq s hs).symm)
  exact tendsto_nhds_unique hL hRl

/-- The Cauchy–Pompeiu formula on a box, unnormalized: `∫_{∂[a, b]} K(y − x) dσ_y f(y) =
−σ(S^{n−1}) f(x) + ∫_{[a, b]} K(y − x) D f(y) dy`, `K(z) = z/|z|ⁿ`, for `x` inside the box and `f` of
class `C¹` near it. -/
theorem boxFluxMul_cauchyKernel_sub_eq {a b x : EuclideanPoint (n + 1)} (hax : ∀ i, a i < x i)
    (hxb : ∀ i, x i < b i) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    boxFluxMul a b (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) +
        ∫ y in Icc a b, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hab : a ≤ b := fun i => ((hax i).trans (hxb i)).le
  set Ω := Set.pi univ fun i => Ioo (a i) (b i)
  have hΩ : IsOpen Ω := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have hΩC : Ω ⊆ Icc a b := fun y hy =>
    ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
  have hx : x ∈ Ω := fun i _ => ⟨hax i, hxb i⟩
  have hae : Ω =ᵐ[volume] Icc a b := by
    rw [volume_pi]; exact Measure.univ_pi_Ioo_ae_eq_Icc
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  -- a continuous extension of `f` from the box
  set p : EuclideanPoint (n + 1) → EuclideanPoint (n + 1) := fun y j => max (a j) (min (y j) (b j))
  have hpI : ∀ y, p y ∈ Icc a b := fun y =>
    ⟨fun j => le_max_left _ _, fun j => max_le (hab j) (min_le_right _ _)⟩
  have hpid : ∀ y ∈ Icc a b, p y = y := fun y hy => by
    funext j; simp only [p]; rw [min_eq_left (hy.2 j), max_eq_right (hy.1 j)]
  have hpc : Continuous p :=
    continuous_pi fun j => continuous_const.max ((continuous_apply j).min continuous_const)
  set f' := fun y => f (p y)
  have hf'c : Continuous (cliffordCoordinates f') := (hfc.mono hsub).comp_continuous hpc hpI
  have hff' : EqOn f' f (Icc a b) := fun y hy => by simp only [f', hpid y hy]
  -- the flux is continuous in `ε`, `ε = 0` included
  have hcont : Continuous fun ε =>
      boxFluxMul a b (fun y => regularizedCauchyKernel (n + 1) ε (y - x)) f := by
    refine Continuous.congr ?_ fun ε => boxFluxMul_congr hab hff'
    unfold boxFluxMul
    exact continuous_finsetSum _ fun i _ =>
      (continuous_integral_face_regularizedCauchyKernel i (hxb i).ne' hf'c _ _).sub
        (continuous_integral_face_regularizedCauchyKernel i (hax i).ne hf'c _ _)
  rw [← setIntegral_congr_set hae]
  exact cauchyPompeiu_of_stokes hΩ isCompact_Icc hΩC hU hsub hx hf (fun g => boxFluxMul a b g f)
    (fun g hg => (boxFluxMul_eq_integral hab hU hsub hg hf).trans (setIntegral_congr_set hae).symm)
    hcont

/-- The kernel `E(y − x) = −σ⁻¹ K(y − x)` comes out of an integral against `g`. -/
theorem integral_fundamentalSolution_sub_mul (μ : Measure (EuclideanPoint (n + 1)))
    (x : EuclideanPoint (n + 1)) (g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ∫ y, cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * g y) y ∂μ =
      (-((sphereMeasure (n + 1)).real univ)⁻¹) •
        ∫ y, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * g y) y ∂μ := by
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [cliffordCoordinates_apply, fundamentalSolution]

/-- **The Cauchy–Pompeiu formula on a box** [BDS82, 9.5, p. 53]:
`f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y) − ∫_{[a, b]} E(y − x) D f(y) dy` for `x` inside the box and `f`
of class `C¹` near it, `E = −x/(σ(S^{n−1}) |x|ⁿ)` the fundamental solution. -/
theorem cliffordCoordinates_eq_boxFluxMul_fundamentalSolution_sub {a b x : EuclideanPoint (n + 1)}
    (hax : ∀ i, a i < x i) (hxb : ∀ i, x i < b i)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : CliffordContDiffOn 1 f U) :
    cliffordCoordinates f x = boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in Icc a b,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [boxFluxMul_smul_left, boxFluxMul_cauchyKernel_sub_eq hax hxb hU hsub hf, smul_add,
    smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul, add_sub_cancel_right]

/-- The Cauchy integral formula on a box, unnormalized:
`∫_{∂[a, b]} (y − x)/|y − x|ⁿ dσ_y f(y) = −σ(S^{n−1}) f(x)` for `x` inside the box and `f` monogenic
of class `C¹` near it. -/
theorem boxFluxMul_cauchyKernel_sub {a b x : EuclideanPoint (n + 1)} (hax : ∀ i, a i < x i)
    (hxb : ∀ i, x i < b i) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) :
    boxFluxMul a b (fun y => cauchyKernel (n + 1) (y - x)) f =
      -((sphereMeasure (n + 1)).real univ • cliffordCoordinates f x) := by
  rw [boxFluxMul_cauchyKernel_sub_eq hax hxb hU hsub hf, setIntegral_congr_fun measurableSet_Icc
    (g := fun _ => 0) fun y hy => by simp [cliffordCoordinates_apply, hD (hsub hy)]]
  simp

/-- **The Cauchy integral formula on a box** [BDS82, 9.6, p. 54]: `f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y)`
for `x` inside the box and `f` monogenic of class `C¹` near it, `E = −x/(σ(S^{n−1}) |x|ⁿ)` the
fundamental solution. -/
theorem boxFluxMul_fundamentalSolution_sub {a b x : EuclideanPoint (n + 1)} (hax : ∀ i, a i < x i)
    (hxb : ∀ i, x i < b i) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) :
    boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  have hσ : 0 < (sphereMeasure (n + 1)).real univ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have h : (fun y => fundamentalSolution (n + 1) (y - x)) =
      fun y => (-((sphereMeasure (n + 1)).real univ)⁻¹) • cauchyKernel (n + 1) (y - x) := by
    funext y; rfl
  rw [h, boxFluxMul_smul_left, boxFluxMul_cauchyKernel_sub hax hxb hU hsub hf hD, smul_neg, neg_smul,
    neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]

/-- **The Cauchy integral formula on a box under Morera's hypotheses** [BDS82, 10.3, pp. 62–63],
`n ≥ 2`: for `f` continuous on an open `U` with vanishing flux through every box in `U`,
`f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y)` for every box `[a, b] ⊆ U` and `x` inside it. -/
theorem boxFluxMul_fundamentalSolution_sub_of_boxFlux_eq_zero (hn : 2 ≤ n + 1)
    {a b x : EuclideanPoint (n + 1)} (hax : ∀ i, a i < x i) (hxb : ∀ i, x i < b i)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : Icc a b ⊆ U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ a b, a ≤ b → Icc a b ⊆ U → boxFlux a b (cliffordCoordinates f) = 0) :
    boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f = cliffordCoordinates f x := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
    (smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU hf hflux)
  exact boxFluxMul_fundamentalSolution_sub hax hxb hU hsub (hs.cliffordContDiffOn 1) hD

/-- The Cauchy kernel `y ↦ K(y − x)` is of class `C¹` and right monogenic off `x`. -/
theorem cliffordContDiffOn_cauchyKernel_sub (x : EuclideanPoint (n + 1)) :
    CliffordContDiffOn 1 (fun y => cauchyKernel (n + 1) (y - x)) {x}ᶜ := by
  unfold CliffordContDiffOn
  have : cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x)) =
      cliffordCoordinates (cauchyKernel (n + 1)) ∘ fun y => y - x := rfl
  rw [this]
  exact fun y hy => (((cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel
    (sub_ne_zero.2 hy))).comp y (contDiffAt_id.sub contDiffAt_const)).of_le
    (by simp)).contDiffWithinAt

theorem smoothRightDirac_cauchyKernel_sub (x : EuclideanPoint (n + 1)) :
    EqOn (smoothRightDirac fun y => cauchyKernel (n + 1) (y - x)) 0 {x}ᶜ := fun y hy => by
  have : (fun y => cauchyKernel (n + 1) (y - x)) = fun y => cauchyKernel (n + 1) (y + -x) := by
    funext y; rw [sub_eq_add_neg]
  rw [this, smoothRightDirac_comp_add, ← sub_eq_add_neg]
  exact (smoothRightMonogenicOnNhd_cauchyKernel (y - x) (sub_ne_zero.2 hy)).2

/-- `y ↦ E(y − x)` is of class `C¹` off `x`. -/
theorem cliffordContDiffOn_fundamentalSolution_sub_const (x : EuclideanPoint (n + 1)) :
    CliffordContDiffOn 1 (fun y => fundamentalSolution (n + 1) (y - x)) {x}ᶜ := by
  unfold CliffordContDiffOn
  have h : cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x)) =
      (-((sphereMeasure (n + 1)).real univ)⁻¹) •
        cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x)) := by
    funext y; simp [cliffordCoordinates_apply, fundamentalSolution]
  rw [h]
  exact (show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).const_smul
    (-((sphereMeasure (n + 1)).real univ)⁻¹)

/-- Outside the box, unnormalized: `∫_{∂[a, b]} K(y − x) dσ_y f(y) = ∫_{[a, b]} K(y − x) D f(y) dy`,
`K(z) = z/|z|ⁿ`, for `x ∉ [a, b]` and `f` of class `C¹` near the box. -/
theorem boxFluxMul_cauchyKernel_sub_of_notMem {a b x : EuclideanPoint (n + 1)} (hab : a ≤ b)
    (hx : x ∉ Icc a b) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    boxFluxMul a b (fun y => cauchyKernel (n + 1) (y - x)) f =
      ∫ y in Icc a b, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * smoothDirac f y) y := by
  have hsubV : Icc a b ⊆ U ∩ {x}ᶜ := fun y hy => ⟨hsub hy, fun h => hx (h ▸ hy)⟩
  rw [boxFluxMul_eq_integral hab (hU.inter isOpen_compl_singleton) hsubV
    ((show ContDiffOn ℝ 1 _ _ from cliffordContDiffOn_cauchyKernel_sub x).mono inter_subset_right)
    ((show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).mono inter_subset_left)]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  simp [cliffordCoordinates_apply, smoothRightDirac_cauchyKernel_sub x (hsubV hy).2]

/-- **The Cauchy–Pompeiu formula outside the box** [BDS82, 9.5, p. 53]:
`∫_{∂[a, b]} E(y − x) dσ_y f(y) − ∫_{[a, b]} E(y − x) D f(y) dy = 0` for `x ∉ [a, b]` and `f` of class
`C¹` near the box. -/
theorem boxFluxMul_fundamentalSolution_sub_of_notMem {a b x : EuclideanPoint (n + 1)} (hab : a ≤ b)
    (hx : x ∉ Icc a b) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : CliffordContDiffOn 1 f U) :
    boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f -
      ∫ y in Icc a b,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f y) y = 0 := by
  rw [integral_fundamentalSolution_sub_mul]
  unfold fundamentalSolution
  rw [boxFluxMul_smul_left, boxFluxMul_cauchyKernel_sub_of_notMem hab hx hU hsub hf, sub_self]

/-- **Right monogenic weights under Morera's hypotheses** [BDS82, 10.2, p. 60], `n ≥ 2`: for `f`
continuous on an open `U` with vanishing flux through every box in `U`, `∫_{∂[a, b]} h dσ f = 0` for
every box `[a, b] ⊆ U` and `h` right monogenic of class `C¹` on `U`. -/
theorem boxFluxMul_eq_zero_of_boxFlux_eq_zero (hn : 2 ≤ n + 1) {a b : EuclideanPoint (n + 1)}
    (hab : a ≤ b) {h f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hh : CliffordContDiffOn 1 h U) (hDh : EqOn (smoothRightDirac h) 0 U)
    (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ a b, a ≤ b → Icc a b ⊆ U → boxFlux a b (cliffordCoordinates f) = 0) :
    boxFluxMul a b h f = 0 := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1
    (smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU hf hflux)
  exact boxFluxMul_eq_zero hab hU hsub hh (hs.cliffordContDiffOn 1) hDh hD

/-! ## Between two boxes -/

/-- A smooth cutoff for the box `[c, d]`: `0` at depth `δ` inside it, `1` off its interior. -/
def boxCutoff (c d : EuclideanPoint n) (δ : ℝ) (y : EuclideanPoint n) : ℝ :=
  1 - ∏ i, (Real.smoothTransition ((y i - c i) / δ) * Real.smoothTransition ((d i - y i) / δ))

theorem contDiff_boxCutoff (c d : EuclideanPoint n) (δ : ℝ) :
    ContDiff ℝ ∞ (boxCutoff c d δ) :=
  contDiff_const.sub (contDiff_prod fun i _ =>
    (Real.smoothTransition.contDiff.comp (((contDiff_apply ℝ (fun _ => ℝ) i).sub contDiff_const).div_const δ)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_apply ℝ (fun _ => ℝ) i)).div_const δ)))

theorem boxCutoff_eq_zero {c d y : EuclideanPoint n} {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ i, c i + δ ≤ y i ∧ y i ≤ d i - δ) : boxCutoff c d δ y = 0 := by
  rw [boxCutoff, sub_eq_zero, eq_comm]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [le_div_iff₀ hδ]; linarith [(hy i).2]
  · rw [le_div_iff₀ hδ]; linarith [(hy i).1]

theorem boxCutoff_eq_one {c d y : EuclideanPoint n} {δ : ℝ} (hδ : 0 < δ)
    (hy : y ∉ univ.pi fun i => Ioo (c i) (d i)) : boxCutoff c d δ y = 1 := by
  simp only [Set.mem_pi, mem_univ, forall_const, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  rw [boxCutoff, sub_eq_self]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases le_or_gt (y i) (c i) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
      zero_mul]
  · have : d i ≤ y i := by
      by_contra h'; exact hi ⟨h, lt_of_not_ge h'⟩
    rw [Real.smoothTransition.zero_of_nonpos (x := (d i - y i) / δ)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_zero]

/-- A smooth cutoff `χ` vanishing on an open `V` makes `χ h` of class `C¹` on `U ∪ V` for `h` of
class `C¹` on an open `U`. -/
theorem CliffordContDiffOn.cutoff_smul {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U V : Set (EuclideanPoint n)} (hh : CliffordContDiffOn 1 h U) {χ : EuclideanPoint n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hU : IsOpen U) (hV : IsOpen V) (hχ0 : ∀ y ∈ V, χ y = 0) :
    CliffordContDiffOn 1 (fun y => χ y • h y) (U ∪ V) := by
  unfold CliffordContDiffOn
  have hcc : cliffordCoordinates (fun y => χ y • h y) = fun y => χ y • cliffordCoordinates h y := by
    funext y; simp [cliffordCoordinates_apply]
  rw [hcc]
  rintro y (hyU | hyV)
  · exact ((hχ.contDiffAt.of_le (by simp)).smul
      ((show ContDiffOn ℝ 1 (cliffordCoordinates h) U from hh).contDiffAt
        (hU.mem_nhds hyU))).contDiffWithinAt
  · have hev : (fun y => χ y • cliffordCoordinates h y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hV.mem_nhds hyV] with z hz
      simp [hχ0 z hz]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt

/-- Where a cutoff `χ` is `1` near `y`, the Stokes integrand of `χ g` and `χ f` vanishes at `y` for
`g` right and `f` left monogenic at `y`. -/
theorem cliffordCoordinates_stokesIntegrand_cutoff_eq_zero {χ : EuclideanPoint n → ℝ}
    {g f : EuclideanPoint n → EuclideanCliffordAlgebra n} {y : EuclideanPoint n}
    (hχ : ∀ᶠ z in 𝓝 y, χ z = 1) (hDg : smoothRightDirac g y = 0) (hDf : smoothDirac f y = 0) :
    cliffordCoordinates (fun y => smoothRightDirac (fun y => χ y • g y) y * (χ y • f y) +
      (χ y • g y) * smoothDirac (fun y => χ y • f y) y) y = 0 := by
  have hev_g : (fun y => χ y • g y) =ᶠ[𝓝 y] g := hχ.mono fun z hz => by simp [hz]
  have hev_f : (fun y => χ y • f y) =ᶠ[𝓝 y] f := hχ.mono fun z hz => by simp [hz]
  have h1 : smoothRightDirac (fun y => χ y • g y) y = 0 := by
    simp only [smoothRightDirac] at hDg ⊢
    rw [← hDg]
    simp only [smoothPartial_congr_of_eventuallyEq _ hev_g]
  have h2 : smoothDirac (fun y => χ y • f y) y = 0 := by
    rw [smoothDirac_congr_of_eventuallyEq hev_f, hDf]
  simp [cliffordCoordinates_apply, h1, h2]

/-- A smooth cutoff between two boxes: `χ = 1` off the interior of `[c, d]`, and `χ h` is `C¹` near
`[a, b]` for every `h` of class `C¹` on a neighbourhood `U` of `[a, b]` minus the interior of `[c, d]`. -/
theorem exists_boxCutoff_between {a b c d : EuclideanPoint (n + 1)} (hac : a ≤ c) (hdb : d ≤ b)
    (hcd : c ≤ d) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : Icc a b \ univ.pi (fun i => Ioo (c i) (d i)) ⊆ U) :
    ∃ χ : EuclideanPoint (n + 1) → ℝ, ∃ W : Set (EuclideanPoint (n + 1)), ContDiff ℝ ∞ χ ∧
      (∀ y ∉ univ.pi (fun i => Ioo (c i) (d i)), χ y = 1) ∧ IsOpen W ∧ Icc a b ⊆ W ∧
      ∀ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), CliffordContDiffOn 1 h U →
        CliffordContDiffOn 1 (fun y => χ y • h y) W := by
  set O := univ.pi fun i => Ioo (c i) (d i) with hOdef
  have hOo : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  -- a margin of `U` inside `[c, d]`
  have hKU : Icc c d \ O ⊆ U := fun y hy =>
    hsub ⟨⟨fun i => (hac i).trans (hy.1.1 i), fun i => (hy.1.2 i).trans (hdb i)⟩, hy.2⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_Icc.diff hOo).exists_cthickening_subset_open hU hKU
  set δ' := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hδδ : δ' ≤ δ := half_le_self hδ.le
  set O' := univ.pi fun i => Ioo (c i + δ') (d i - δ')
  have hO'o : IsOpen O' := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hIU : Icc a b \ O' ⊆ U := by
    rintro y ⟨hyI, hyO'⟩
    by_cases hyO : y ∈ O
    · simp only [O', Set.mem_pi, mem_univ, forall_const, not_forall, mem_Ioo, not_and_or,
        not_lt] at hyO'
      obtain ⟨i, hi⟩ := hyO'
      have hyi := hyO i trivial
      refine hthick (mem_cthickening_of_dist_le y
        (Function.update y i (if y i ≤ c i + δ' then c i else d i)) δ (Icc c d \ O) ⟨⟨fun j => ?_,
          fun j => ?_⟩, fun hz => ?_⟩ ((dist_pi_le_iff hδ.le).2 fun j => ?_))
      · rcases eq_or_ne j i with rfl | hj
        · split_ifs <;> simp [hcd j]
        · simpa [Function.update_of_ne hj] using (hyO j trivial).1.le
      · rcases eq_or_ne j i with rfl | hj
        · split_ifs <;> simp [hcd j]
        · simpa [Function.update_of_ne hj] using (hyO j trivial).2.le
      · have := hz i trivial
        split_ifs at this <;> simp at this
      · rcases eq_or_ne j i with rfl | hj
        · rw [Real.dist_eq]
          split_ifs with h
          · simp only [Function.update_self]
            rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2, hδδ]
          · simp only [Function.update_self]
            have : d j - δ' ≤ y j := by rcases hi with h' | h' <;> [exact absurd h' h; exact h']
            rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2, hδδ]
        · simp [Function.update_of_ne hj, hδ.le]
    · exact hsub ⟨hyI, hyO⟩
  -- the cutoff
  set χ := boxCutoff c d δ'
  set W := U ∪ O'
  have hW : IsOpen W := hU.union hO'o
  have hIW : Icc a b ⊆ W := fun y hy => by
    by_cases h : y ∈ O'
    · exact Or.inr h
    · exact Or.inl (hIU ⟨hy, h⟩)
  have hχ1 : ∀ y ∉ O, χ y = 1 := fun y hy => boxCutoff_eq_one hδ' hy
  have hχ0 : ∀ y ∈ O', χ y = 0 := fun y hy =>
    boxCutoff_eq_zero hδ' fun i => ⟨(hy i trivial).1.le, (hy i trivial).2.le⟩
  exact ⟨χ, W, contDiff_boxCutoff c d δ', hχ1, hW, hIW, fun h hh =>
    hh.cutoff_smul (contDiff_boxCutoff c d δ') hU hO'o hχ0⟩

/-- **The Cauchy integral formula between two boxes** [BDS82, 9.6, p. 54]:
`f(x) = ∫_{∂[a, b]} E(y − x) dσ_y f(y) − ∫_{∂[c, d]} E(y − x) dσ_y f(y)` for `[c, d] ⊆ [a, b]`, `f`
monogenic of class `C¹` near `[a, b]` minus the interior of `[c, d]`, and `x` inside `[a, b]`, off `[c, d]`. -/
theorem cliffordCoordinates_eq_boxFluxMul_sub_boxFluxMul {a b c d x : EuclideanPoint (n + 1)}
    (hac : a ≤ c) (hdb : d ≤ b) (hcd : c ≤ d) (hax : ∀ i, a i < x i) (hxb : ∀ i, x i < b i)
    (hxJ : x ∉ Icc c d) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : Icc a b \ univ.pi (fun i => Ioo (c i) (d i)) ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) :
    cliffordCoordinates f x = boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f -
      boxFluxMul c d (fun y => fundamentalSolution (n + 1) (y - x)) f := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  set O := univ.pi fun i => Ioo (c i) (d i) with hOdef
  have hOo : IsOpen O := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hOJ : O ⊆ Icc c d := fun y hy => ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
  obtain ⟨χ, W, -, hχ1, hW, hIW, hmul⟩ := exists_boxCutoff_between hac hdb hcd hU hsub
  set f' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => χ y • f y
  have hf' : CliffordContDiffOn 1 f' W := hmul f hf
  have hDf' : ∀ y ∈ Icc a b, y ∉ Icc c d → smoothDirac f' y = 0 := by
    intro y hyI hyJ
    have hev : f' =ᶠ[𝓝 y] f := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hyJ] with z hz
      simp [f', hχ1 z fun hzO => hz (hOJ hzO)]
    rw [smoothDirac_congr_of_eventuallyEq hev]
    exact hD (hsub ⟨hyI, fun hyO => hyJ (hOJ hyO)⟩)
  -- Cauchy–Pompeiu inside `[a, b]` and outside `[c, d]`
  have h1 := cliffordCoordinates_eq_boxFluxMul_fundamentalSolution_sub hax hxb hW hIW hf'
  have h2 := boxFluxMul_fundamentalSolution_sub_of_notMem hcd hxJ hW
    ((Icc_subset_Icc hac hdb).trans hIW) hf'
  have h3 : ∫ y in Icc a b,
      cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f' y) y =
      ∫ y in Icc c d,
        cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - x) * smoothDirac f' y) y :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc hac hdb)
      fun y hy => by simp [cliffordCoordinates_apply, hDf' y hy.1 hy.2]
  have hbI : boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f' =
      boxFluxMul a b (fun y => fundamentalSolution (n + 1) (y - x)) f :=
    boxFluxMul_congr_boundary hab fun y _ ⟨i, hi⟩ => by
      have : y ∉ O := fun hyO => by
        have := hyO i trivial
        rcases hi with h | h <;> rw [h] at this
        · linarith [this.1, hac i]
        · linarith [this.2, hdb i]
      simp [f', hχ1 y this]
  have hbJ : boxFluxMul c d (fun y => fundamentalSolution (n + 1) (y - x)) f' =
      boxFluxMul c d (fun y => fundamentalSolution (n + 1) (y - x)) f :=
    boxFluxMul_congr_boundary hcd fun y _ ⟨i, hi⟩ => by
      have : y ∉ O := fun hyO => by
        have := hyO i trivial
        rcases hi with h | h <;> rw [h] at this
        · exact lt_irrefl _ this.1
        · exact lt_irrefl _ this.2
      simp [f', hχ1 y this]
  have hx' : cliffordCoordinates f' x = cliffordCoordinates f x := by
    simp [f', cliffordCoordinates_apply, hχ1 x fun hxO => hxJ (hOJ hxO)]
  rw [sub_eq_zero] at h2
  rw [← hx', h1, h3, ← h2, hbI, hbJ]

/-- The flux `∫_{∂[a, b]} g dσ f` depends only on `g` and `f` on the boundary of the box. -/
theorem boxFluxMul_congr_boundary₂ {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g₁ g₂ f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (h : ∀ y ∈ Icc a b, (∃ i, y i = a i ∨ y i = b i) → g₁ y = g₂ y ∧ f₁ y = f₂ y) :
    boxFluxMul a b g₁ f₁ = boxFluxMul a b g₂ f₂ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  · refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    obtain ⟨h1, h2⟩ := h _ (insertNth_mem_Icc i ⟨hab i, le_rfl⟩ hw) ⟨i, Or.inr (by simp)⟩
    simp only [cliffordCoordinates_apply, h1, h2]
  · refine setIntegral_congr_fun measurableSet_Icc fun w hw => ?_
    obtain ⟨h1, h2⟩ := h _ (insertNth_mem_Icc i ⟨le_rfl, hab i⟩ hw) ⟨i, Or.inl (by simp)⟩
    simp only [cliffordCoordinates_apply, h1, h2]

/-- **Cauchy's theorem between two boxes** [BDS82, 9.3, p. 52]: `∫_{∂[a, b]} g dσ f = ∫_{∂[c, d]} g dσ f`
for `[c, d] ⊆ [a, b]`, `g` right and `f` left monogenic of class `C¹` near `[a, b]` minus the interior of
`[c, d]`. -/
theorem boxFluxMul_eq_boxFluxMul_of_between {a b c d : EuclideanPoint (n + 1)} (hac : a ≤ c)
    (hdb : d ≤ b) (hcd : c ≤ d) {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : Icc a b \ univ.pi (fun i => Ioo (c i) (d i)) ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) (hDg : EqOn (smoothRightDirac g) 0 U)
    (hDf : EqOn (smoothDirac f) 0 U) :
    boxFluxMul a b g f = boxFluxMul c d g f := by
  have hab : a ≤ b := hac.trans (hcd.trans hdb)
  obtain ⟨χ, W, -, hχ1, hW, hIW, hmul⟩ := exists_boxCutoff_between hac hdb hcd hU hsub
  set O := univ.pi fun i => Ioo (c i) (d i)
  have hOJ : O ⊆ Icc c d := fun y hy => ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
  set g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => χ y • g y
  set f' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => χ y • f y
  have hg' := hmul g hg
  have hf' := hmul f hf
  have hJW : Icc c d ⊆ W := (Icc_subset_Icc hac hdb).trans hIW
  have hzero : ∀ y ∈ Icc a b, y ∉ Icc c d → cliffordCoordinates
      (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y = 0 := by
    intro y hyI hyJ
    have hyU : y ∈ U := hsub ⟨hyI, fun hyO => hyJ (hOJ hyO)⟩
    refine cliffordCoordinates_stokesIntegrand_cutoff_eq_zero ?_ (hDg hyU) (hDf hyU)
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hyJ] with z hz
    exact hχ1 z fun hzO => hz (hOJ hzO)
  have hbd : ∀ {p q : EuclideanPoint (n + 1)}, p ≤ c → d ≤ q → ∀ y ∈ Icc p q,
      (∃ i, y i = p i ∨ y i = q i) → g y = g' y ∧ f y = f' y := by
    intro p q hp hq y _ ⟨i, hi⟩
    have : y ∉ O := fun hyO => by
      have := hyO i trivial
      rcases hi with h | h <;> rw [h] at this
      · linarith [this.1, hp i]
      · linarith [this.2, hq i]
    simp [g', f', hχ1 y this]
  calc boxFluxMul a b g f = boxFluxMul a b g' f' := boxFluxMul_congr_boundary₂ hab (hbd hac hdb)
    _ = ∫ y in Icc a b, cliffordCoordinates
          (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y :=
        boxFluxMul_eq_integral hab hW hIW hg' hf'
    _ = ∫ y in Icc c d, cliffordCoordinates
          (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y) y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc (Icc_subset_Icc hac hdb)
          fun y hy => hzero y hy.1 hy.2
    _ = boxFluxMul c d g' f' := (boxFluxMul_eq_integral hcd hW hJW hg' hf').symm
    _ = boxFluxMul c d g f := (boxFluxMul_congr_boundary₂ hcd (hbd le_rfl le_rfl)).symm

/-- The integrand `(g D) f + g (D f)` of Stokes' theorem is continuous where `g` and `f` are `C¹`. -/
theorem continuousOn_stokesIntegrand {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    ContinuousOn (cliffordCoordinates
      (fun y => smoothRightDirac g y * f y + g y * smoothDirac f y)) U := by
  have hG : ContDiffOn ℝ 1 (cliffordCoordinates g) U := hg
  have hF : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hG' := hG.continuousOn_fderiv_of_isOpen hU le_rfl
  have hDf := continuousOn_cliffordCoordinates_smoothDirac hU hf
  set S : EuclideanPoint (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun x =>
    (∑ i, 𝕄 (fderiv ℝ (cliffordCoordinates g) x (Pi.single i 1)) (𝔈 (ιv i)))
  have hS : ∀ x ∈ U, S x = cliffordCoordinates (smoothRightDirac g) x := fun x hx => by
    have hd := ((hG.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
    simp only [S, cliffordCoordinates_apply, smoothRightDirac, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i g x hd,
      cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hSc : ContinuousOn S U := continuousOn_finsetSum _ fun i _ => by
    have h1 : ContinuousOn (fun x => fderiv ℝ (cliffordCoordinates g) x (Pi.single i 1)) U :=
      hG'.clm_apply continuousOn_const
    exact ((𝕄).continuous.comp_continuousOn h1).clm_apply continuousOn_const
  have hR : ContinuousOn (cliffordCoordinates (smoothRightDirac g)) U :=
    hSc.congr fun x hx => (hS x hx).symm
  have h1 : ContinuousOn (fun y => 𝕄 (cliffordCoordinates (smoothRightDirac g) y)
      (cliffordCoordinates f y)) U := ((𝕄).continuous.comp_continuousOn hR).clm_apply hF.continuousOn
  have h2 : ContinuousOn (fun y => 𝕄 (cliffordCoordinates g y)
      (cliffordCoordinates (smoothDirac f) y)) U :=
    ((𝕄).continuous.comp_continuousOn hG.continuousOn).clm_apply hDf
  exact (h1.add h2).congr fun y _ => by
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply, map_add]

/-- **Cauchy's theorem around finitely many boxes** [BDS82, 12.4.3, p. 102], in flux form:
`∫_{∂[a, b]} g dσ f = ∑ⱼ ∫_{∂Jⱼ} g dσ f` for pairwise disjoint boxes `Jⱼ = [cⱼ, dⱼ] ⊆ [a, b]`, `g` right
and `f` left monogenic of class `C¹` near `[a, b]` minus their interiors: the residues at isolated
singularities add up. -/
theorem boxFluxMul_eq_sum_boxFluxMul {k : ℕ} {a b : EuclideanPoint (n + 1)}
    {c d : Fin k → EuclideanPoint (n + 1)} (hab : a ≤ b) (hac : ∀ j, a ≤ c j) (hdb : ∀ j, d j ≤ b)
    (hcd : ∀ j, c j ≤ d j) (hdisj : Pairwise fun j l => Disjoint (Icc (c j) (d j)) (Icc (c l) (d l)))
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : Icc a b \ ⋃ j, univ.pi (fun i => Ioo (c j i) (d j i)) ⊆ U)
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U)
    (hDg : EqOn (smoothRightDirac g) 0 U) (hDf : EqOn (smoothDirac f) 0 U) :
    boxFluxMul a b g f = ∑ j, boxFluxMul (c j) (d j) g f := by
  set O : Fin k → Set (EuclideanPoint (n + 1)) := fun j => univ.pi fun i => Ioo (c j i) (d j i)
  have hOo : ∀ j, IsOpen (O j) := fun j => isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hOJ : ∀ j, O j ⊆ Icc (c j) (d j) := fun j y hy =>
    ⟨fun i => (hy i trivial).1.le, fun i => (hy i trivial).2.le⟩
  have hJI : ∀ j, Icc (c j) (d j) ⊆ Icc a b := fun j => Icc_subset_Icc (hac j) (hdb j)
  have hnotO : ∀ j l, ∀ y ∈ Icc (c j) (d j), y ∉ O j → y ∉ O l := fun j l y hy hyj hyl => by
    rcases eq_or_ne j l with rfl | hjl
    · exact hyj hyl
    · exact Set.disjoint_left.1 (hdisj hjl) hy (hOJ l hyl)
  -- a common margin of `U` inside the boxes
  have hKU : (⋃ j, Icc (c j) (d j) \ O j) ⊆ U := by
    intro y hy
    obtain ⟨j, hy⟩ := mem_iUnion.1 hy
    exact hsub ⟨hJI j hy.1, fun h => by
      obtain ⟨l, hl⟩ := mem_iUnion.1 h
      exact hnotO j l y hy.1 hy.2 hl⟩
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_iUnion fun j => isCompact_Icc.diff (hOo j)).exists_cthickening_subset_open hU hKU
  set δ' := δ / 2
  have hδ' : 0 < δ' := half_pos hδ
  have hδδ : δ' ≤ δ := half_le_self hδ.le
  set O' : Fin k → Set (EuclideanPoint (n + 1)) := fun j =>
    univ.pi fun i => Ioo (c j i + δ') (d j i - δ')
  have hO'o : ∀ j, IsOpen (O' j) := fun j => isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  have hmargin : ∀ j, ∀ y ∈ O j, y ∉ O' j → y ∈ U := by
    intro j y hyO hyO'
    simp only [O', Set.mem_pi, mem_univ, forall_const, not_forall, mem_Ioo, not_and_or,
      not_lt] at hyO'
    obtain ⟨i, hi⟩ := hyO'
    have hyi := hyO i trivial
    refine hthick (mem_cthickening_of_dist_le y
      (Function.update y i (if y i ≤ c j i + δ' then c j i else d j i)) δ _
      (mem_iUnion.2 ⟨j, ⟨⟨fun l => ?_, fun l => ?_⟩, fun hz => ?_⟩⟩)
      ((dist_pi_le_iff hδ.le).2 fun l => ?_))
    · rcases eq_or_ne l i with rfl | hl
      · split_ifs <;> simp [hcd j l]
      · simpa [Function.update_of_ne hl] using (hyO l trivial).1.le
    · rcases eq_or_ne l i with rfl | hl
      · split_ifs <;> simp [hcd j l]
      · simpa [Function.update_of_ne hl] using (hyO l trivial).2.le
    · have := hz i trivial
      split_ifs at this <;> simp at this
    · rcases eq_or_ne l i with rfl | hl
      · rw [Real.dist_eq]
        split_ifs with h
        · simp only [Function.update_self]
          rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2, hδδ]
        · simp only [Function.update_self]
          have : d j l - δ' ≤ y l := by rcases hi with h' | h' <;> [exact absurd h' h; exact h']
          rw [abs_le]; constructor <;> linarith [hyi.1, hyi.2, hδδ]
      · simp [Function.update_of_ne hl, hδ.le]
  -- the cutoff
  set χ : EuclideanPoint (n + 1) → ℝ := fun y => ∏ j, boxCutoff (c j) (d j) δ' y
  have hχs : ContDiff ℝ ∞ χ := contDiff_prod fun j _ => contDiff_boxCutoff _ _ _
  have hχ1 : ∀ y, (∀ j, y ∉ O j) → χ y = 1 := fun y hy =>
    Finset.prod_eq_one fun j _ => boxCutoff_eq_one hδ' (hy j)
  have hχ0 : ∀ j, ∀ y ∈ O' j, χ y = 0 := fun j y hy =>
    Finset.prod_eq_zero (Finset.mem_univ j)
      (boxCutoff_eq_zero hδ' fun i => ⟨(hy i trivial).1.le, (hy i trivial).2.le⟩)
  set W := U ∪ ⋃ j, O' j
  have hW : IsOpen W := hU.union (isOpen_iUnion hO'o)
  have hIW : Icc a b ⊆ W := by
    intro y hy
    by_cases h' : ∃ j, y ∈ O' j
    · obtain ⟨j, hj⟩ := h'
      exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)
    push Not at h'
    by_cases h : ∃ j, y ∈ O j
    · obtain ⟨j, hj⟩ := h
      exact Or.inl (hmargin j y hj (h' j))
    push Not at h
    exact Or.inl (hsub ⟨hy, fun hy' => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
      exact h j hj⟩)
  have hmul : ∀ h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      CliffordContDiffOn 1 h U → CliffordContDiffOn 1 (fun y => χ y • h y) W := fun h hh =>
    hh.cutoff_smul hχs hU (isOpen_iUnion hO'o) fun y hy => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact hχ0 j y hj
  set g' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => χ y • g y
  set f' : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun y => χ y • f y
  have hg' := hmul g hg
  have hf' := hmul f hf
  set F := cliffordCoordinates (fun y => smoothRightDirac g' y * f' y + g' y * smoothDirac f' y)
  have hFc : ContinuousOn F W := continuousOn_stokesIntegrand hW hg' hf'
  have hJclosed : IsClosed (⋃ j, Icc (c j) (d j)) := isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have hzero : ∀ y ∈ Icc a b, y ∉ ⋃ j, Icc (c j) (d j) → F y = 0 := by
    intro y hyI hyJ
    have hyU : y ∈ U := hsub ⟨hyI, fun hyO => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hyO
      exact hyJ (mem_iUnion.2 ⟨j, hOJ j hj⟩)⟩
    refine cliffordCoordinates_stokesIntegrand_cutoff_eq_zero ?_ (hDg hyU) (hDf hyU)
    filter_upwards [hJclosed.isOpen_compl.mem_nhds hyJ] with z hz
    exact hχ1 z fun j hzO => hz (mem_iUnion.2 ⟨j, hOJ j hzO⟩)
  have hbI : ∀ y ∈ Icc a b, (∃ i, y i = a i ∨ y i = b i) → g y = g' y ∧ f y = f' y := by
    intro y _ ⟨i, hi⟩
    have : ∀ j, y ∉ O j := fun j hyO => by
      have := hyO i trivial
      rcases hi with h | h <;> rw [h] at this
      · linarith [this.1, hac j i]
      · linarith [this.2, hdb j i]
    simp [g', f', hχ1 y this]
  have hbJ : ∀ j, ∀ y ∈ Icc (c j) (d j), (∃ i, y i = c j i ∨ y i = d j i) →
      g y = g' y ∧ f y = f' y := by
    intro j y hy ⟨i, hi⟩
    have hyj : y ∉ O j := fun hyO => by
      have := hyO i trivial
      rcases hi with h | h <;> rw [h] at this
      · exact lt_irrefl _ this.1
      · exact lt_irrefl _ this.2
    simp [g', f', hχ1 y fun l => hnotO j l y hy hyj]
  have hdisj' : Pairwise (Function.onFun Disjoint fun j => Icc (c j) (d j)) := hdisj
  calc boxFluxMul a b g f = boxFluxMul a b g' f' := boxFluxMul_congr_boundary₂ hab hbI
    _ = ∫ y in Icc a b, F y := boxFluxMul_eq_integral hab hW hIW hg' hf'
    _ = ∫ y in ⋃ j, Icc (c j) (d j), F y :=
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
          (iUnion_subset hJI) fun y hy => hzero y hy.1 hy.2
    _ = ∑ j, ∫ y in Icc (c j) (d j), F y :=
        integral_iUnion_fintype (fun _ => measurableSet_Icc) hdisj' fun j =>
          (hFc.mono ((hJI j).trans hIW)).integrableOn_compact isCompact_Icc
    _ = ∑ j, boxFluxMul (c j) (d j) g' f' := Finset.sum_congr rfl fun j _ =>
        (boxFluxMul_eq_integral (hcd j) hW ((hJI j).trans hIW) hg' hf').symm
    _ = ∑ j, boxFluxMul (c j) (d j) g f := Finset.sum_congr rfl fun j _ =>
        (boxFluxMul_congr_boundary₂ (hcd j) (hbJ j)).symm

/-! ## Outside a box -/

/-- A point of a face of `[a, b]` lies on its boundary. -/
theorem insertNth_mem_boundary {a b : EuclideanPoint (n + 1)} (hab : a ≤ b) (i : Fin (n + 1))
    {c : ℝ} (hc : c = a i ∨ c = b i) {w : Fin n → ℝ} (hw : w ∈ Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :
    i.insertNth c w ∈ Icc a b \ univ.pi fun j => Ioo (a j) (b j) := by
  refine ⟨insertNth_mem_Icc i (by rcases hc with rfl | rfl <;> exact ⟨by simp [hab i], by simp [hab i]⟩)
    hw, fun h => ?_⟩
  have := h i trivial
  simp only [Fin.insertNth_apply_same] at this
  rcases hc with rfl | rfl
  · exact lt_irrefl _ this.1
  · exact lt_irrefl _ this.2

/-- A face integrand is integrable when `g` and `f` are continuous on the boundary of the box. -/
theorem integrableOn_face_mul {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)))
    (hf : ContinuousOn (cliffordCoordinates f) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)))
    (i : Fin (n + 1)) {c : ℝ} (hc : c = a i ∨ c = b i) :
    IntegrableOn (fun w => cliffordCoordinates (fun y => g y * (ιv i) * f y) (i.insertNth c w))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
  have hins : Continuous fun w : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c w := by fun_prop
  have hmaps : MapsTo (fun w : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c w)
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)) :=
    fun w hw => insertNth_mem_boundary hab i hc hw
  have hG : ContinuousOn (fun w => cliffordCoordinates g (i.insertNth c w))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := hg.comp hins.continuousOn hmaps
  have hF : ContinuousOn (fun w => cliffordCoordinates f (i.insertNth c w))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := hf.comp hins.continuousOn hmaps
  have h1a : ContinuousOn (fun w => 𝕄 (cliffordCoordinates g (i.insertNth c w)))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := (𝕄).continuous.comp_continuousOn hG
  have h1b : ContinuousOn (fun w => 𝕄 (cliffordCoordinates g (i.insertNth c w)) (𝔈 (ιv i)))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := h1a.clm_apply continuousOn_const
  have h1c : ContinuousOn (fun w => 𝕄 (𝕄 (cliffordCoordinates g (i.insertNth c w)) (𝔈 (ιv i))))
      (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := (𝕄).continuous.comp_continuousOn h1b
  have h1 : ContinuousOn (fun w => 𝕄 (𝕄 (cliffordCoordinates g (i.insertNth c w)) (𝔈 (ιv i)))
      (cliffordCoordinates f (i.insertNth c w))) (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
    h1c.clm_apply hF
  exact (h1.integrableOn_compact isCompact_Icc).congr_fun (fun w _ => by
    simp [cliffordCoordinates_apply, cliffordMulCoord_apply]) measurableSet_Icc

/-- The flux `∫_{∂[a, b]} g dσ f` is additive in `f`, for `g`, `f₁`, `f₂` continuous on the boundary. -/
theorem boxFluxMul_sub_right {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f₁ f₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : ContinuousOn (cliffordCoordinates g) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)))
    (hf₁ : ContinuousOn (cliffordCoordinates f₁) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)))
    (hf₂ : ContinuousOn (cliffordCoordinates f₂) (Icc a b \ univ.pi fun j => Ioo (a j) (b j))) :
    boxFluxMul a b g (fun y => f₁ y - f₂ y) = boxFluxMul a b g f₁ - boxFluxMul a b g f₂ := by
  simp only [boxFluxMul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : ∀ c, (fun w => cliffordCoordinates (fun y => g y * (ιv i) * (f₁ y - f₂ y))
      (i.insertNth c w)) = fun w => cliffordCoordinates (fun y => g y * (ιv i) * f₁ y)
        (i.insertNth c w) - cliffordCoordinates (fun y => g y * (ιv i) * f₂ y) (i.insertNth c w) :=
    fun c => by funext w; simp [cliffordCoordinates_apply, mul_sub]
  rw [e, e, integral_sub (integrableOn_face_mul hab hg hf₁ i (Or.inr rfl))
    (integrableOn_face_mul hab hg hf₂ i (Or.inr rfl)),
    integral_sub (integrableOn_face_mul hab hg hf₁ i (Or.inl rfl))
    (integrableOn_face_mul hab hg hf₂ i (Or.inl rfl))]
  abel

/-- A bound for the flux through the faces. -/
theorem norm_boxFluxMul_le {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {g f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {M : ℝ}
    (hM : ∀ i, ∀ y ∈ Icc a b \ univ.pi (fun j => Ioo (a j) (b j)),
      ‖cliffordCoordinates (fun y => g y * (ιv i) * f y) y‖ ≤ M) :
    ‖boxFluxMul a b g f‖ ≤
      ∑ i : Fin (n + 1), 2 * (M * volume.real (Icc (a ∘ i.succAbove) (b ∘ i.succAbove))) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sub_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add
    (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun w hw =>
      hM i _ (insertNth_mem_boundary hab i (Or.inr rfl) hw))
    (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top fun w hw =>
      hM i _ (insertNth_mem_boundary hab i (Or.inl rfl) hw))

/-- `D (f − A) = D f` for a constant `A`. -/
theorem smoothDirac_sub_const (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (A : EuclideanCliffordAlgebra n) : smoothDirac (fun y => f y - A) = smoothDirac f := by
  funext x
  simp only [smoothDirac, smoothPartial, map_sub, Pi.sub_apply, deriv_sub_const]

/-- **The Cauchy integral formula outside a box** [BDS82, 9.8, p. 55]: for `f` monogenic of class `C¹`
off the interior of `[c, d]` with limit `A` at infinity, `f(x) = A − ∫_{∂[c, d]} E(y − x) dσ_y f(y)` for
`x` off `[c, d]`. -/
theorem cliffordCoordinates_eq_sub_boxFluxMul_of_tendsto {c d x : EuclideanPoint (n + 1)}
    (hcd : c ≤ d) (hxJ : x ∉ Icc c d) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    (hsub : (univ.pi fun i => Ioo (c i) (d i))ᶜ ⊆ U) (hf : CliffordContDiffOn 1 f U)
    (hD : EqOn (smoothDirac f) 0 U) {A : EuclideanCliffordAlgebra (n + 1)}
    (hlim : Tendsto (cliffordCoordinates f) (cocompact _) (𝓝 (𝔈 A))) :
    cliffordCoordinates f x =
      𝔈 A - boxFluxMul c d (fun y => fundamentalSolution (n + 1) (y - x)) f := by
  set E := fun y => fundamentalSolution (n + 1) (y - x)
  set f₀ := fun y => f y - A
  have hcc₀ : cliffordCoordinates f₀ = fun y => cliffordCoordinates f y - 𝔈 A := by
    funext y; simp [f₀, cliffordCoordinates_apply]
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hf₀ : CliffordContDiffOn 1 f₀ U := by
    unfold CliffordContDiffOn
    rw [hcc₀]
    exact (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).sub contDiffOn_const
  have hD₀ : EqOn (smoothDirac f₀) 0 U := by
    rw [show smoothDirac f₀ = smoothDirac f from smoothDirac_sub_const f A]; exact hD
  have hcoord : ∀ (z : EuclideanPoint (n + 1)) i, |z i| ≤ ‖z‖ := fun z i => by
    simpa [Real.norm_eq_abs] using norm_le_pi_norm z i
  obtain ⟨R, hRdef⟩ : ∃ R, R = ‖c‖ + ‖d‖ + ‖x‖ + 1 := ⟨_, rfl⟩
  have hann : ∀ L, R < L → cliffordCoordinates f₀ x =
      boxFluxMul (fun _ => -L) (fun _ => L) E f₀ - boxFluxMul c d E f₀ := by
    intro L hL
    have hc := fun i => abs_le.1 (hcoord c i)
    have hd := fun i => abs_le.1 (hcoord d i)
    have hx := fun i => abs_le.1 (hcoord x i)
    have := norm_nonneg c; have := norm_nonneg d; have := norm_nonneg x
    exact cliffordCoordinates_eq_boxFluxMul_sub_boxFluxMul (fun i => by linarith [(hc i).1])
      (fun i => by linarith [(hd i).2]) hcd (fun i => by linarith [(hx i).1])
      (fun i => by linarith [(hx i).2]) hxJ hU (fun y hy => hsub hy.2) hf₀ hD₀
  -- the flux through `∂[−L, L]ⁿ` tends to `0`
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = (sphereMeasure (n + 1)).real univ := ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ sphereMeasure_real_univ_pos (Nat.succ_pos n)
  obtain ⟨CE, hCE0, hCE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le (n + 1)
  obtain ⟨Cι, hCι0, hCι⟩ : ∃ C, 0 ≤ C ∧ ∀ i : Fin (n + 1), ‖𝔈 (ιv i)‖ ≤ C :=
    ⟨∑ i : Fin (n + 1), ‖𝔈 (ιv i)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i =>
      Finset.single_le_sum (f := fun i : Fin (n + 1) => ‖𝔈 (ιv i)‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)⟩
  obtain ⟨P, hP0, hPdef⟩ : ∃ P, 0 ≤ P ∧ P = ‖𝕄‖ * ‖𝕄‖ * Cι * (σ⁻¹ * CE) :=
    ⟨_, by positivity, rfl⟩
  have hEK : ∀ y, cliffordCoordinates E y =
      (-σ⁻¹) • cliffordCoordinates (cauchyKernel (n + 1)) (y - x) := fun y => by
    simp [E, cliffordCoordinates_apply, fundamentalSolution, hσdef]
  have hto : Tendsto (fun L => boxFluxMul (fun _ => -L) (fun _ => L) E f₀) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hηdef⟩ : ∃ η, 0 < η ∧ η = ε / (2 * (((n + 1 : ℕ) : ℝ) * 2 * P * 4 ^ n + 1)) :=
      ⟨_, by positivity, rfl⟩
    obtain ⟨t, ht, hts⟩ := Filter.mem_cocompact.1 (hlim.eventually (Metric.ball_mem_nhds _ hη))
    obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
    refine ⟨max (2 * R) (r + 1), fun L hL => ?_⟩
    have hL1 : 2 * R ≤ L := (le_max_left _ _).trans hL
    have hL2 : r + 1 ≤ L := (le_max_right _ _).trans hL
    have hR1 : 1 ≤ R := by rw [hRdef]; linarith [norm_nonneg c, norm_nonneg d, norm_nonneg x]
    have hL0 : 0 < L := by linarith
    have hab : (fun _ : Fin (n + 1) => -L) ≤ fun _ => L := fun _ => by linarith
    rw [dist_zero_right]
    have hbound : ∀ i, ∀ y ∈ Icc (fun _ => -L) (fun _ => L) \ univ.pi (fun j => Ioo (-L) L),
        ‖cliffordCoordinates (fun y => E y * (ιv i) * f₀ y) y‖ ≤
          P * (L / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) * η := by
      intro i y hy
      have hyL : L ≤ ‖y‖ := by
        have hy2 := hy.2
        simp only [Set.mem_pi, mem_univ, forall_const, not_forall, mem_Ioo, not_and_or,
          not_lt] at hy2
        obtain ⟨j, hj⟩ := hy2
        have h1 := abs_le.1 (hcoord y j)
        rcases hj with hj | hj
        · have := hy.1.1 j; linarith [h1.1]
        · have := hy.1.2 j; linarith [h1.2]
      have hdist : L / 2 ≤ euclideanNorm (y - x) := by
        have h1 : ‖y‖ - ‖x‖ ≤ ‖y - x‖ := norm_sub_norm_le y x
        have h2 : ‖y - x‖ ≤ euclideanNorm (y - x) := by
          rw [euclideanNorm, ← Real.sqrt_sq (norm_nonneg (y - x))]
          exact Real.sqrt_le_sqrt (sq_norm_le_euclideanNormSq _)
        have : ‖x‖ ≤ R := by rw [hRdef]; linarith [norm_nonneg c, norm_nonneg d]
        linarith
      have hEy : ‖cliffordCoordinates E y‖ ≤ σ⁻¹ * CE * (L / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) := by
        rw [hEK, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.2 hσ.le), mul_assoc]
        refine mul_le_mul_of_nonneg_left ((hCE _).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hdist (by push_cast; linarith)) hCE0))
          (inv_nonneg.2 hσ.le)
      have hfy : ‖cliffordCoordinates f₀ y‖ ≤ η := by
        rw [hcc₀]
        have hyt : y ∉ t := fun hyt => by
          have := hr hyt
          rw [mem_closedBall, dist_zero_right] at this
          linarith
        exact (mem_ball_iff_norm.1 (hts hyt)).le
      have heq : cliffordCoordinates (fun y => E y * (ιv i) * f₀ y) y =
          𝕄 (𝕄 (cliffordCoordinates E y) (𝔈 (ιv i))) (cliffordCoordinates f₀ y) := by
        simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
      rw [heq]
      have hm1 := (𝕄 (𝕄 (cliffordCoordinates E y) (𝔈 (ιv i)))).le_opNorm (cliffordCoordinates f₀ y)
      have hm2 := (𝕄).le_opNorm (𝕄 (cliffordCoordinates E y) (𝔈 (ιv i)))
      have hm3 := (𝕄).le_opNorm₂ (cliffordCoordinates E y) (𝔈 (ιv i))
      have hι := hCι i
      have hE0 := norm_nonneg (cliffordCoordinates E y)
      have hM0 := norm_nonneg 𝕄
      have hf0 := norm_nonneg (cliffordCoordinates f₀ y)
      have hmid := norm_nonneg (𝕄 (𝕄 (cliffordCoordinates E y) (𝔈 (ιv i))))
      have hmid2 := norm_nonneg (𝕄 (cliffordCoordinates E y) (𝔈 (ιv i)))
      have hι0 := norm_nonneg (𝔈 (ιv i))
      calc _ ≤ ‖𝕄 (𝕄 (cliffordCoordinates E y) (𝔈 (ιv i)))‖ * ‖cliffordCoordinates f₀ y‖ := hm1
        _ ≤ (‖𝕄‖ * (‖𝕄‖ * ‖cliffordCoordinates E y‖ * ‖𝔈 (ιv i)‖)) * η := by
            apply mul_le_mul _ hfy hf0 (by positivity)
            exact hm2.trans (mul_le_mul_of_nonneg_left hm3 hM0)
        _ ≤ (‖𝕄‖ * (‖𝕄‖ * (σ⁻¹ * CE * (L / 2) ^ (1 - ((n + 1 : ℕ) : ℝ))) * Cι)) * η := by
            gcongr
        _ = P * (L / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) * η := by rw [hPdef]; ring
    refine (norm_boxFluxMul_le hab hbound).trans_lt ?_
    have hvol : ∀ i : Fin (n + 1), volume.real (Icc ((fun _ : Fin (n + 1) => -L) ∘ i.succAbove)
        ((fun _ : Fin (n + 1) => L) ∘ i.succAbove)) = (2 * L) ^ n := fun i => by
      rw [measureReal_def, Real.volume_Icc_pi_toReal (fun _ => by simp only [Function.comp_apply]; linarith)]
      simp only [Function.comp_apply, sub_neg_eq_add, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    simp only [hvol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hscale : (L / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) * (2 * L) ^ n = 4 ^ n := by
      rw [show (1 : ℝ) - ((n + 1 : ℕ) : ℝ) = -(n : ℝ) by push_cast; ring,
        Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_inv_mul,
        div_eq_iff (by positivity), ← mul_pow]
      congr 1; ring
    obtain ⟨Q, hQdef⟩ : ∃ Q, Q = (L / 2) ^ (1 - ((n + 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
    rw [← hQdef] at hscale ⊢
    have hfinal : ((n + 1 : ℕ) : ℝ) * (2 * (P * Q * η * (2 * L) ^ n)) =
        (((n + 1 : ℕ) : ℝ) * 2 * P * 4 ^ n) * η := by
      rw [← hscale]; ring
    rw [show (↑(n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) by rfl, hfinal, hηdef, mul_div_assoc',
      div_lt_iff₀ (by positivity)]
    have : 0 ≤ ((n + 1 : ℕ) : ℝ) * 2 * P * 4 ^ n := by positivity
    nlinarith
  -- the flux through `∂[c, d]`
  have hev : ∀ᶠ L in atTop, boxFluxMul (fun _ => -L) (fun _ => L) E f₀ =
      cliffordCoordinates f₀ x + boxFluxMul c d E f₀ :=
    (eventually_gt_atTop R).mono fun L hL => by rw [hann L hL]; abel
  have h0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun L h => h.symm)) hto
  set O := univ.pi fun i => Ioo (c i) (d i)
  have hEc : ContinuousOn (cliffordCoordinates E) (Icc c d \ O) :=
    (show ContDiffOn ℝ 1 _ _ from
      cliffordContDiffOn_fundamentalSolution_sub_const x).continuousOn.mono
        fun y hy h => hxJ (h ▸ hy.1)
  have hsplit := boxFluxMul_sub_right hcd hEc (hfc.mono fun y hy => hsub hy.2)
    (continuousOn_const (c := 𝔈 A))
  have hA : boxFluxMul c d E (fun _ => A) = 0 := by
    have h := boxFluxMul_fundamentalSolution_sub_of_notMem hcd hxJ isOpen_univ (subset_univ _)
      (f := fun _ => A) (by unfold CliffordContDiffOn; exact contDiffOn_const)
    have hDc : smoothDirac (fun _ : EuclideanPoint (n + 1) => A) = 0 := by
      funext y; simp [smoothDirac, smoothPartial_const]
    rw [hDc] at h
    simpa using h
  rw [show (fun y => f y - A) = f₀ from rfl, hA, sub_zero] at hsplit
  have hx₀ : cliffordCoordinates f₀ x = cliffordCoordinates f x - 𝔈 A := by rw [hcc₀]
  rw [hsplit, hx₀] at h0
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← h0]
  abel

/-! ## Right monogenic functions -/

theorem cliffordCoordinates_smoothReverse (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (smoothReverse f) = reverseCoordEquiv n ∘ cliffordCoordinates f := by
  funext y
  simp [reverseCoordEquiv, smoothReverse, cliffordCoordinates_apply]
  rfl

/-- `f` continuous on `U` has its reverse continuous on `U`. -/
theorem continuousOn_cliffordCoordinates_smoothReverse
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hf : ContinuousOn (cliffordCoordinates f) U) :
    ContinuousOn (cliffordCoordinates (smoothReverse f)) U := by
  rw [cliffordCoordinates_smoothReverse]
  exact (reverseCoordEquiv n).continuous.comp_continuousOn hf

/-- `f` of class `C^k` on `U` has its reverse of class `C^k` on `U`. -/
theorem CliffordContDiffOn.smoothReverse {k : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint n)}
    (hf : CliffordContDiffOn k f U) :
    CliffordContDiffOn k (CliffordAnalysis.smoothReverse f) U := by
  unfold CliffordContDiffOn
  rw [cliffordCoordinates_smoothReverse]
  exact (reverseCoordEquiv n).contDiff.comp_contDiffOn hf

/-- Reversion turns the flux `∫_{∂[a, b]} f dσ` into `∫_{∂[a, b]} dσ f̃`, `f̃` the reverse of `f`. -/
theorem boxFlux_smoothReverse {a b : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) (Icc a b)) :
    boxFlux a b (cliffordCoordinates (smoothReverse f)) =
      reverseCoordEquiv (n + 1) (boxFluxMul a b f fun _ => 1) := by
  have hR : ContinuousOn (cliffordCoordinates (smoothReverse f)) (Icc a b) :=
    continuousOn_cliffordCoordinates_smoothReverse hf
  simp only [boxFlux, boxFluxMul, map_sum, map_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (cliffordCoordinateMulι i).integral_comp_comm (integrableOn_face hR i ⟨hab i, le_rfl⟩),
    ← (cliffordCoordinateMulι i).integral_comp_comm (integrableOn_face hR i ⟨le_rfl, hab i⟩)]
  rw [← (reverseCoordEquiv (n + 1)).integral_comp_comm,
    ← (reverseCoordEquiv (n + 1)).integral_comp_comm]
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun w => ?_) <;>
    simp [reverseCoordEquiv, cliffordCoordinateMulι, cliffordCoordinates_apply, smoothReverse] <;>
    exact ((CliffordAlgebra.reverse.map_mul _ _).trans (by rw [CliffordAlgebra.reverse_ι])).symm

/-- **Morera's theorem for right monogenic functions** [BDS82, 10.4, p. 63], `n ≥ 2`: `f` continuous on
an open `U` with `∫_{∂I} f dσ = 0` for every box `I ⊆ U` is right monogenic there. -/
theorem smoothRightMonogenicOnNhd_of_boxFluxMul_eq_zero (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hflux : ∀ a b, a ≤ b → Icc a b ⊆ U → boxFluxMul a b f (fun _ => 1) = 0) :
    SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse]
  refine smoothMonogenicOnNhd_of_boxFlux_eq_zero hn hU
    (continuousOn_cliffordCoordinates_smoothReverse hf) fun a b hab hsub => ?_
  rw [boxFlux_smoothReverse hab (hf.mono hsub), hflux a b hab hsub, map_zero]

/-- **Painlevé's theorem for right monogenic functions** [BDS82, 10.6, p. 64], `n ≥ 2`: a function
continuous on an open `U` and right monogenic off the hyperplane `xₖ = c` is right monogenic on `U`. -/
theorem smoothRightMonogenicOnNhd_of_smoothRightMonogenicOnNhd_diff_hyperplane (hn : 2 ≤ n + 1)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (k : Fin (n + 1)) (c : ℝ) (hf : ContinuousOn (cliffordCoordinates f) U)
    (hm : SmoothRightMonogenicOnNhd f (U \ {x | x k = c})) :
    SmoothRightMonogenicOnNhd f U := by
  rw [smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse] at hm ⊢
  exact smoothMonogenicOnNhd_of_smoothMonogenicOnNhd_diff_hyperplane hn hU k c
    (continuousOn_cliffordCoordinates_smoothReverse hf) hm

/-! ## Cauchy's formula for the derivatives -/

/-- The linear map `h ↦ h eᵢ f(y)` in coordinates. -/
def faceMulCoord (i : Fin (n + 1)) (F : EuclideanCliffordCoordinates (n + 1)) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  ((𝕄).flip F).comp ((𝕄).flip (𝔈 (ιv i)))

theorem faceMulCoord_apply (i : Fin (n + 1)) (F h : EuclideanCliffordCoordinates (n + 1)) :
    faceMulCoord i F h = 𝕄 (𝕄 h (𝔈 (ιv i))) F := rfl

theorem continuous_faceMulCoord (i : Fin (n + 1)) : Continuous (faceMulCoord (n := n) i) :=
  ((𝕄).flip.continuous).clm_comp continuous_const


/-- **Differentiation under a face integral of the Cauchy kernel**: for a face `xᵢ = c` missing `x₀`
and `f` continuous on the boundary of the box, `x ↦ ∫_face K(y − x) eᵢ f(y)` is differentiable at `x₀`,
with the derivative of the kernel under the integral. -/
theorem hasFDerivAt_integral_face_cauchyKernel {a b x₀ : EuclideanPoint (n + 1)} (hab : a ≤ b)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)))
    (i : Fin (n + 1)) {c : ℝ} (hc : c = a i ∨ c = b i) (hcx : c ≠ x₀ i) :
    HasFDerivAt (fun x => ∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), cliffordCoordinates
        (fun y => cauchyKernel (n + 1) (y - x) * (ιv i) * f y) (i.insertNth c w))
      (∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (faceMulCoord i (cliffordCoordinates f (i.insertNth c w))).comp
          ((fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (i.insertNth c w - x₀)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))) x₀ := by
  obtain ⟨G, hGdef⟩ : ∃ G, G = cliffordCoordinates (cauchyKernel (n + 1)) := ⟨_, rfl⟩
  rw [← hGdef]
  set face := Icc (a ∘ i.succAbove) (b ∘ i.succAbove)
  have hy : Continuous fun w : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c w := by fun_prop
  have hyB : MapsTo (fun w : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c w) face (Icc a b \ univ.pi fun j => Ioo (a j) (b j)) :=
    fun w hw => insertNth_mem_boundary hab i hc hw
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz => by
    rw [hGdef]; exact (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  set ε := |c - x₀ i| / 2 with hεdef
  have hε : 0 < ε := by have := abs_pos.2 (sub_ne_zero.2 hcx); positivity
  have hne : ∀ x ∈ closedBall x₀ ε, ∀ w, (Fin.insertNth (α := fun _ => ℝ) i c w) - x ≠ 0 := fun x hx w h => by
    have h1 := congrFun h i
    simp only [Pi.sub_apply, Fin.insertNth_apply_same, Pi.zero_apply] at h1
    have h2 := (dist_le_pi_dist x x₀ i).trans (mem_closedBall.1 hx)
    rw [Real.dist_eq, show x i = c by linarith, hεdef] at h2
    have := abs_pos.2 (sub_ne_zero.2 hcx)
    linarith
  set F' : EuclideanPoint (n + 1) → (Fin n → ℝ) →
      EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) := fun x w =>
    (faceMulCoord i (cliffordCoordinates f ((Fin.insertNth (α := fun _ => ℝ) i c w)))).comp
      ((fderiv ℝ G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))
  have hfy : ContinuousOn (fun w => cliffordCoordinates f ((Fin.insertNth (α := fun _ => ℝ) i c w))) face := hf.comp hy.continuousOn hyB
  have hF'c : ContinuousOn (fun p : EuclideanPoint (n + 1) × (Fin n → ℝ) => F' p.1 p.2)
      (closedBall x₀ ε ×ˢ face) := by
    have h1 : ContinuousOn (fun p : EuclideanPoint (n + 1) × (Fin n → ℝ) =>
        faceMulCoord i (cliffordCoordinates f ((Fin.insertNth (α := fun _ => ℝ) i c p.2)))) (closedBall x₀ ε ×ˢ face) :=
      (continuous_faceMulCoord i).comp_continuousOn (hfy.comp continuous_snd.continuousOn
        fun p hp => hp.2)
    have h2 : ContinuousOn (fun p : EuclideanPoint (n + 1) × (Fin n → ℝ) =>
        fderiv ℝ G ((Fin.insertNth (α := fun _ => ℝ) i c p.2) - p.1)) (closedBall x₀ ε ×ˢ face) :=
      hG'.comp ((hy.comp continuous_snd).sub continuous_fst).continuousOn
        fun p hp => hne p.1 hp.1 p.2
    exact h1.clm_comp (h2.clm_comp continuousOn_const)
  obtain ⟨B, hB⟩ := ((isCompact_closedBall x₀ ε).prod isCompact_Icc).exists_bound_of_continuousOn hF'c
  have hrep : ∀ x w, cliffordCoordinates (fun y => cauchyKernel (n + 1) (y - x) * (ιv i) * f y)
      (i.insertNth c w) = faceMulCoord i (cliffordCoordinates f ((Fin.insertNth (α := fun _ => ℝ) i c w))) (G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x)) := fun x w => by
    simp [faceMulCoord_apply, hGdef, cliffordCoordinates_apply, cliffordMulCoord_apply]
  have hFc : ∀ x ∈ closedBall x₀ ε, ContinuousOn (fun w => cliffordCoordinates
      (fun y => cauchyKernel (n + 1) (y - x) * (ιv i) * f y) (i.insertNth c w)) face := by
    intro x hx
    have h1 : ContinuousOn (fun w => G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x)) face :=
      hG.continuousOn.comp (hy.sub continuous_const).continuousOn fun w _ => hne x hx w
    exact (((continuous_faceMulCoord i).comp_continuousOn hfy).clm_apply h1).congr
      fun w _ => hrep x w
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := fun _ => B)
    (F' := F') (ball_mem_nhds x₀ hε) ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [ball_mem_nhds x₀ hε] with x hx
    exact (hFc x (ball_subset_closedBall hx)).aestronglyMeasurable measurableSet_Icc
  · exact (hFc x₀ (mem_closedBall_self hε.le)).integrableOn_compact isCompact_Icc
  · exact (hF'c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun w hw => ⟨mem_closedBall_self hε.le, hw⟩).aestronglyMeasurable measurableSet_Icc
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun w hw x hx => ?_)
    exact hB (x, w) ⟨ball_subset_closedBall hx, hw⟩
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun w _ x hx => ?_)
    have hz := hne x (ball_subset_closedBall hx) w
    have hd : HasFDerivAt G (fderiv ℝ G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x)) ((Fin.insertNth (α := fun _ => ℝ) i c w) - x) :=
      ((hG.contDiffAt (isOpen_compl_singleton.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hsub : HasFDerivAt (fun x' : EuclideanPoint (n + 1) => (Fin.insertNth (α := fun _ => ℝ) i c w) - x')
        (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))) x := (hasFDerivAt_id x).const_sub ((Fin.insertNth (α := fun _ => ℝ) i c w))
    have hGc : HasFDerivAt (fun x' => G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x'))
        ((fderiv ℝ G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))) x :=
      hd.comp x hsub
    obtain ⟨L, hL⟩ : ∃ L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1),
        L = faceMulCoord i (cliffordCoordinates f (Fin.insertNth (α := fun _ => ℝ) i c w)) := ⟨_, rfl⟩
    have hcomp : HasFDerivAt (fun x' => L (G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x')))
        (L.comp ((fderiv ℝ G ((Fin.insertNth (α := fun _ => ℝ) i c w) - x)).comp
          (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))) x :=
      L.hasFDerivAt.comp x hGc
    subst hL
    exact hcomp.congr_of_eventuallyEq (Eventually.of_forall fun x' => hrep x' w)

/-- **Differentiation under the Cauchy integral on a box**: for `x₀` inside the box and `f` continuous
on its boundary, `x ↦ ∫_{∂[a, b]} K(y − x) dσ_y f(y)` is differentiable at `x₀`, the kernel
differentiated under the integral. -/
theorem hasFDerivAt_boxFluxMul_cauchyKernel_sub {a b x₀ : EuclideanPoint (n + 1)}
    (hax : ∀ i, a i < x₀ i) (hxb : ∀ i, x₀ i < b i)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContinuousOn (cliffordCoordinates f) (Icc a b \ univ.pi fun j => Ioo (a j) (b j))) :
    HasFDerivAt (fun x => boxFluxMul a b (fun y => cauchyKernel (n + 1) (y - x)) f)
      (∑ i : Fin (n + 1),
        ((∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (faceMulCoord i (cliffordCoordinates f (i.insertNth (b i) w))).comp
            ((fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (i.insertNth (b i) w - x₀)).comp
              (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))) -
        ∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
          (faceMulCoord i (cliffordCoordinates f (i.insertNth (a i) w))).comp
            ((fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (i.insertNth (a i) w - x₀)).comp
              (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))))) x₀ := by
  have hab : a ≤ b := fun i => ((hax i).trans (hxb i)).le
  simp only [boxFluxMul]
  exact HasFDerivAt.fun_sum fun i _ =>
    (hasFDerivAt_integral_face_cauchyKernel hab hf i (Or.inr rfl) (hxb i).ne').sub
      (hasFDerivAt_integral_face_cauchyKernel hab hf i (Or.inl rfl) (hax i).ne)

/-- **Cauchy's formula for the derivatives on a box**: for `f` monogenic of class `C¹` near `[a, b]` and
`x₀` inside, `∂ᵥ f(x₀) = σ(S^{n−1})⁻¹ ∫_{∂[a, b]} (∂ᵥ K)(y − x₀) dσ_y f(y)`, `K(z) = z/|z|ⁿ`, in
coordinates. -/
theorem fderiv_cliffordCoordinates_eq_boxFluxMul {a b x₀ : EuclideanPoint (n + 1)}
    (hax : ∀ i, a i < x₀ i) (hxb : ∀ i, x₀ i < b i)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : Icc a b ⊆ U)
    (hf : CliffordContDiffOn 1 f U) (hD : EqOn (smoothDirac f) 0 U) (v : EuclideanPoint (n + 1)) :
    fderiv ℝ (cliffordCoordinates f) x₀ v = ((sphereMeasure (n + 1)).real univ)⁻¹ •
      boxFluxMul a b (fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm
        (fderiv ℝ (cliffordCoordinates (cauchyKernel (n + 1))) (y - x₀) v)) f := by
  have hab : a ≤ b := fun i => ((hax i).trans (hxb i)).le
  set σ := (sphereMeasure (n + 1)).real univ
  have hσ : 0 < σ := sphereMeasure_real_univ_pos (Nat.succ_pos n)
  have hfc : ContinuousOn (cliffordCoordinates f) U :=
    (show ContDiffOn ℝ 1 (cliffordCoordinates f) U from hf).continuousOn
  have hfb : ContinuousOn (cliffordCoordinates f) (Icc a b \ univ.pi fun j => Ioo (a j) (b j)) :=
    hfc.mono fun y hy => hsub hy.1
  set O := univ.pi fun j => Ioo (a j) (b j)
  have hO : O ∈ 𝓝 x₀ := (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo).mem_nhds
    fun i _ => ⟨hax i, hxb i⟩
  have hev : cliffordCoordinates f =ᶠ[𝓝 x₀] fun x =>
      (-σ⁻¹) • boxFluxMul a b (fun y => cauchyKernel (n + 1) (y - x)) f := by
    filter_upwards [hO] with x hx
    rw [boxFluxMul_cauchyKernel_sub (fun i => (hx i trivial).1) (fun i => (hx i trivial).2) hU hsub
      hf hD, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hσ.ne', one_smul]
  have hder := ((hasFDerivAt_boxFluxMul_cauchyKernel_sub hax hxb hfb).const_smul (-σ⁻¹)).congr_of_eventuallyEq hev
  rw [hder.fderiv]
  -- evaluate the integrals of linear maps at `v`
  set G := cliffordCoordinates (cauchyKernel (n + 1))
  have hG : ContDiffOn ℝ ∞ G {0}ᶜ := fun z hz =>
    (cliffordSmoothAt_iff.1 (cliffordSmoothAt_cauchyKernel hz)).contDiffWithinAt
  have hG' : ContinuousOn (fderiv ℝ G) {0}ᶜ :=
    hG.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have hint : ∀ i : Fin (n + 1), ∀ c, (c = a i ∨ c = b i) → c ≠ x₀ i →
      IntegrableOn (fun w => (faceMulCoord i (cliffordCoordinates f (i.insertNth c w))).comp
        ((fderiv ℝ G (i.insertNth c w - x₀)).comp (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1)))))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) := by
    intro i c hc hcx
    have hy : Continuous fun w : Fin n → ℝ => Fin.insertNth (α := fun _ => ℝ) i c w := by fun_prop
    have h1 : ContinuousOn (fun w => faceMulCoord i (cliffordCoordinates f (i.insertNth c w)))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      (continuous_faceMulCoord i).comp_continuousOn (hfb.comp hy.continuousOn
        fun w hw => insertNth_mem_boundary hab i hc hw)
    have h2 : ContinuousOn (fun w => fderiv ℝ G (Fin.insertNth (α := fun _ => ℝ) i c w - x₀))
        (Icc (a ∘ i.succAbove) (b ∘ i.succAbove)) :=
      hG'.comp (hy.sub continuous_const).continuousOn fun w _ h => by
        have := congrFun h i
        simp only [Pi.sub_apply, Fin.insertNth_apply_same, Pi.zero_apply] at this
        exact hcx (by linarith)
    exact (h1.clm_comp (h2.clm_comp continuousOn_const)).integrableOn_compact isCompact_Icc
  simp only [smul_apply, sum_apply, sub_apply]
  rw [boxFluxMul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hA : ∀ c, (c = a i ∨ c = b i) → c ≠ x₀ i →
      (∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove),
        (faceMulCoord i (cliffordCoordinates f (i.insertNth c w))).comp
          ((fderiv ℝ G (i.insertNth c w - x₀)).comp
            (-ContinuousLinearMap.id ℝ (EuclideanPoint (n + 1))))) v =
      -∫ w in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), cliffordCoordinates
        (fun y => (euclideanCliffordCoordinateEquiv (n + 1)).symm (fderiv ℝ G (y - x₀) v) * (ιv i) * f y)
        (i.insertNth c w) := by
    intro c hc hcx
    rw [ContinuousLinearMap.integral_apply (hint i c hc hcx), ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, faceMulCoord_apply, cliffordCoordinates_apply]
    rw [← cliffordMulCoord_apply, ← cliffordMulCoord_apply, LinearEquiv.apply_symm_apply]
  rw [hA _ (Or.inr rfl) (hxb i).ne', hA _ (Or.inl rfl) (hax i).ne, neg_sub_neg, neg_smul, ← smul_neg,
    neg_sub]

end CliffordAnalysis
