/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.Laplace
public import CliffordAnalysis.Transform.FourierDecay

/-!
# The orientation operators of the generalized Laplace transform

[BDS82, 31.16, pp. 263–264]. The orientation operator

`Ωφ(t) = |t|⁻¹ ∑ⱼ tⱼ φ(S₁ ⋯ Sⱼ₋₁ t)`   (`orientationOp`),

`Sⱼ` the reflection in `tⱼ`, squares to the identity off the origin
(`orientationOp_orientationOp`), so `P₊ = ½(1 − Ω)` and `P₋ = ½(1 + Ω)` (`orientationUpper`,
`orientationLower`) are complementary projections: `P₊ + P₋ = 1`, `P₊² = P₊`, `P₋² = P₋`,
`P₊P₋ = P₋P₊ = 0`. They split the generalized Laplace transform of `Transform/Laplace.lean`
by orientation: for `φ` continuous with compact support away from `0`,

`L₊P₊ = L₊`, `L₋P₊ = 0`, `L₊P₋ = 0`, `L₋P₋ = L₋`   (`cliffordLaplaceUpper_orientationUpper`, …),

so with `F = L₊ − L₋` the Laplace transforms are Fourier transforms of the oriented parts,
`L₊φ = F(P₊φ)` and `L₋φ = −F(P₋φ)` (`cliffordLaplaceUpper_eq_cliffordFourier`,
`cliffordLaplaceLower_eq_neg_cliffordFourier`), and `Fφ = F(P₊φ) + F(P₋φ)` is the source's
`Lφ = LP₊φ + LP₋φ`. In one variable `Ωφ(t) = sgn(t) φ(t)`: `P₋` restricts to `t > 0` and `P₊` to
`t < 0` (`orientationLower_one`, `orientationUpper_one`), as the source notes.

Read on the boundary, the Laplace transforms are Fourier transforms on `ℝⁿ` of damped oriented
parts:

`L₊φ(x₀, x) = F(e^{−|t| x₀} P₊φ)(x)`,   `L₋φ(x₀, x) = −F(e^{|t| x₀} P₋φ)(x)`,

`Fφ(x₀, x) = F(e^{−|t| x₀} P₊φ + e^{|t| x₀} P₋φ)(x)`
(`cliffordLaplaceUpper_eq_boundaryFourier`, `cliffordLaplaceLower_eq_neg_boundaryFourier`,
`cliffordFourier_eq_boundaryFourier`); for `n = 1`, with `P₊` the restriction to `t < 0`,
`L₊φ(x₀, x) = ∫_{t<0} e^{t x₀} exp(t x e₁) φ(t) dt`, a one-sided Laplace transform.

## The argument

`Ω²φ(t) = |t|⁻² ∑ᵢⱼ tᵢ tⱼ σᵢⱼ φ(S_{<i} S_{<j} t)`, `σᵢⱼ = −1` for `i < j` and `1` otherwise: the
terms `(i, j)` and `(j, i)` cancel and the diagonal is `|t|² φ(t)`. For the exponential product
`K(t, x) = ∏ exp(tⱼxⱼeⱼ)`, `D K(t, x) = −∑ⱼ tⱼ K(S_{<j} t, x)` (`smoothDirac_cliffordExpBoundary`),
so the kernels of 15.4 are `E₂ = e^{−|t| x₀} P₊K` and `E₁ = −e^{|t| x₀} P₋K`
(`cliffordExpUpper_eq`, `cliffordExpLower_eq`), whence `ΩE₂ = −E₂` and `ΩE₁ = E₁`. `Ω` is
self-adjoint for `∫ G(t) φ(t) dt` (`integral_orientationOp_comm`), by the change of variables
`t ↦ S_{<j} t` in the `j`-th term, so `∫ E₂ Ωφ = −∫ E₂ φ` and `∫ E₁ Ωφ = ∫ E₁ φ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝔢 " k:max => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k)

/-- The reflection `S₁ ⋯ Sⱼ₋₁` in the coordinates before `j`. -/
abbrev reflectBefore (j : Fin n) (t : EuclideanPoint n) : EuclideanPoint n :=
  coordReflect (Finset.univ.filter (· < j)) t

/-- `|t| = (∑ tᵢ²)^{1/2}`. -/
abbrev euclideanAbs (t : EuclideanPoint n) : ℝ := √(∑ i, t i ^ 2)

theorem reflectBefore_apply_self (j : Fin n) (t : EuclideanPoint n) :
    reflectBefore j t j = t j := by
  simp [reflectBefore, coordReflect]

theorem reflectBefore_apply (i j : Fin n) (t : EuclideanPoint n) :
    reflectBefore j t i = if i < j then -t i else t i := by
  simp [reflectBefore, coordReflect]

theorem sum_sq_reflectBefore (j : Fin n) (t : EuclideanPoint n) :
    ∑ i, reflectBefore j t i ^ 2 = ∑ i, t i ^ 2 := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [reflectBefore_apply]; split_ifs <;> ring

theorem euclideanAbs_reflectBefore (j : Fin n) (t : EuclideanPoint n) :
    euclideanAbs (reflectBefore j t) = euclideanAbs t := by
  simp only [euclideanAbs, sum_sq_reflectBefore]

theorem euclideanAbs_ne_zero {t : EuclideanPoint n} (ht : t ≠ 0) : euclideanAbs t ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
  have : 0 < ∑ i, t i ^ 2 :=
    lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hi)))
      (Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i))
  exact (Real.sqrt_pos.2 this).ne'

theorem euclideanAbs_sq (t : EuclideanPoint n) : euclideanAbs t ^ 2 = ∑ i, t i ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (t i))

/-- The sup norm of `ℝⁿ` is at most the Euclidean one. -/
theorem norm_le_euclideanAbs (t : EuclideanPoint n) : ‖t‖ ≤ euclideanAbs t :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s => by
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun s => t s ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ s))

/-! ## The orientation operator -/

section Operator

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **The orientation operator** `Ωφ(t) = |t|⁻¹ ∑ⱼ tⱼ φ(S₁ ⋯ Sⱼ₋₁ t)` [BDS82, 31.16, p. 263]. -/
def orientationOp (u : EuclideanPoint n → V) (t : EuclideanPoint n) : V :=
  (euclideanAbs t)⁻¹ • ∑ j, t j • u (reflectBefore j t)

theorem orientationOp_add (u v : EuclideanPoint n → V) :
    orientationOp (u + v) = orientationOp u + orientationOp v := by
  funext t; simp [orientationOp, smul_add, Finset.sum_add_distrib]

theorem orientationOp_smul (c : ℝ) (u : EuclideanPoint n → V) :
    orientationOp (c • u) = c • orientationOp u := by
  funext t
  simp only [orientationOp, Pi.smul_apply, smul_comm (t _) c, ← Finset.smul_sum, smul_comm _ c]

theorem orientationOp_sub (u v : EuclideanPoint n → V) :
    orientationOp (u - v) = orientationOp u - orientationOp v := by
  funext t; simp [orientationOp, smul_sub, Finset.sum_sub_distrib]

/-- `S_{<i} S_{<j}` is symmetric in `i`, `j`, and the identity for `i = j`. -/
theorem reflectBefore_reflectBefore (i j : Fin n) (t : EuclideanPoint n) :
    reflectBefore i (reflectBefore j t) = reflectBefore j (reflectBefore i t) := by
  simp only [reflectBefore, coordReflect_coordReflect, symmDiff_comm]

theorem reflectBefore_reflectBefore_self (j : Fin n) (t : EuclideanPoint n) :
    reflectBefore j (reflectBefore j t) = t := coordReflect_involutive _ t

/-- **`Ω² = 1`** off the origin [BDS82, 31.16, p. 263]: in
`Ω²φ(t) = |t|⁻² ∑ᵢⱼ tᵢ tⱼ σᵢⱼ φ(S_{<i} S_{<j} t)`, `σᵢⱼ = −1` for `i < j`, the terms `(i, j)` and
`(j, i)` cancel and the diagonal gives `|t|² φ(t)`. -/
theorem orientationOp_orientationOp (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationOp (orientationOp u) t = u t := by
  have hr := euclideanAbs_ne_zero ht
  set a : Fin n → Fin n → V := fun j i =>
    (t j * reflectBefore j t i) • u (reflectBefore i (reflectBefore j t)) with ha
  have hexp : orientationOp (orientationOp u) t = ((euclideanAbs t)⁻¹ * (euclideanAbs t)⁻¹) •
      ∑ j, ∑ i, a j i := by
    simp only [orientationOp, euclideanAbs_reflectBefore, Finset.smul_sum, smul_smul, a]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ring
  have hpair : ∀ i j, a j i + a i j = if i = j then (2 * t i ^ 2) • u t else 0 := by
    intro i j
    simp only [a, reflectBefore_apply, reflectBefore_reflectBefore i j]
    split_ifs with h1 h2 h3 h3 h2 h3 h3
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · exact absurd (h1.trans h2) (lt_irrefl _)
    · subst h3; exact absurd h1 (lt_irrefl _)
    · rw [← add_smul]; convert zero_smul ℝ _ using 2; ring
    · subst h3; exact absurd h2 (lt_irrefl _)
    · rw [← add_smul]; convert zero_smul ℝ _ using 2; ring
    · subst h3; rw [reflectBefore_reflectBefore_self, ← add_smul]; ring_nf
    · exact absurd (lt_or_gt_of_ne h3) (by rintro (h | h) <;> [exact h1 h; exact h2 h])
  have hsum : (2 : ℝ) • ∑ j, ∑ i, a j i = (2 * ∑ i, t i ^ 2) • u t := by
    rw [two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, hpair, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      ← Finset.sum_smul, ← Finset.mul_sum]
  have hS : ∑ j, ∑ i, a j i = (∑ i, t i ^ 2) • u t := by
    have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
    have := congrArg (fun v => (1 / 2 : ℝ) • v) hsum
    simp only [smul_smul] at this
    rwa [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul,
      show (1 / 2 : ℝ) * (2 * ∑ i, t i ^ 2) = ∑ i, t i ^ 2 by ring] at this
  rw [hexp, hS, smul_smul, ← euclideanAbs_sq, ← mul_inv, ← pow_two,
    inv_mul_cancel₀ (pow_ne_zero 2 hr),
    one_smul]

/-- **The orientation projections** `P₊φ = ½(φ − Ωφ)`, `P₋φ = ½(φ + Ωφ)` [BDS82, 31.16, p. 263]. -/
def orientationUpper (u : EuclideanPoint n → V) : EuclideanPoint n → V :=
  (1 / 2 : ℝ) • (u - orientationOp u)

/-- `P₋φ = ½(φ + Ωφ)`. -/
def orientationLower (u : EuclideanPoint n → V) : EuclideanPoint n → V :=
  (1 / 2 : ℝ) • (u + orientationOp u)

/-- `P₊ + P₋ = 1`. -/
theorem orientationUpper_add_orientationLower (u : EuclideanPoint n → V) :
    orientationUpper u + orientationLower u = u := by
  funext t
  simp only [orientationUpper, orientationLower, Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  module

/-- `Ω P₊ = −P₊` off the origin. -/
theorem orientationOp_orientationUpper (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationOp (orientationUpper u) t = -orientationUpper u t := by
  simp only [orientationUpper, orientationOp_smul, orientationOp_sub, Pi.smul_apply, Pi.sub_apply,
    orientationOp_orientationOp u ht]
  module

/-- `Ω P₋ = P₋` off the origin. -/
theorem orientationOp_orientationLower (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationOp (orientationLower u) t = orientationLower u t := by
  simp only [orientationLower, orientationOp_smul, orientationOp_add, Pi.smul_apply, Pi.add_apply,
    orientationOp_orientationOp u ht]
  module

/-- **`P₊² = P₊`, `P₋² = P₋`, `P₊P₋ = P₋P₊ = 0`** off the origin [BDS82, 31.16, p. 263]. -/
theorem orientationUpper_orientationUpper (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationUpper (orientationUpper u) t = orientationUpper u t := by
  have h := orientationOp_orientationUpper u ht
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply] at h ⊢
  rw [h]; module

theorem orientationLower_orientationLower (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationLower (orientationLower u) t = orientationLower u t := by
  have h := orientationOp_orientationLower u ht
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply] at h ⊢
  rw [h]; module

theorem orientationLower_orientationUpper (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationLower (orientationUpper u) t = 0 := by
  have h := orientationOp_orientationUpper u ht
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply] at h ⊢
  rw [h]; module

theorem orientationUpper_orientationLower (u : EuclideanPoint n → V) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationUpper (orientationLower u) t = 0 := by
  have h := orientationOp_orientationLower u ht
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply] at h ⊢
  rw [h]; module

end Operator

/-- **In one variable `P₋` restricts to `t > 0` and `P₊` to `t < 0`** [BDS82, 31.16, p. 264]: there
`Ωφ(t) = sgn(t) φ(t)`. -/
theorem orientationLower_one {V : Type*} [AddCommGroup V] [Module ℝ V] (u : EuclideanPoint 1 → V)
    {t : EuclideanPoint 1} (ht : t ≠ 0) :
    orientationLower u t = if 0 < t 0 then u t else 0 := by
  have ht0 : t 0 ≠ 0 := fun h => ht (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  have hR : reflectBefore 0 t = t := by
    funext i; rw [Subsingleton.elim i 0, reflectBefore_apply_self]
  have hΩ : orientationOp u t = ((|t 0|)⁻¹ * t 0) • u t := by
    simp only [orientationOp, euclideanAbs, Fin.sum_univ_one, hR, Real.sqrt_sq_eq_abs, smul_smul]
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply, hΩ]
  split_ifs with h
  · rw [abs_of_pos h, inv_mul_cancel₀ ht0, one_smul]; module
  · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 h) ht0), inv_neg, neg_mul, inv_mul_cancel₀ ht0,
      neg_one_smul]
    module

theorem orientationUpper_one {V : Type*} [AddCommGroup V] [Module ℝ V] (u : EuclideanPoint 1 → V)
    {t : EuclideanPoint 1} (ht : t ≠ 0) :
    orientationUpper u t = if t 0 < 0 then u t else 0 := by
  have h := congrFun (orientationUpper_add_orientationLower u) t
  rw [Pi.add_apply, orientationLower_one u ht] at h
  have ht0 : t 0 ≠ 0 := fun h => ht (funext fun i => by rw [Subsingleton.elim i 0, h]; rfl)
  by_cases h1 : t 0 < 0
  · have h2 : ¬0 < t 0 := not_lt.2 h1.le
    simp only [h1, h2, ↓reduceIte, add_zero] at h ⊢
    exact h
  · have h2 : 0 < t 0 := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm ht0)
    simp only [h1, h2, ↓reduceIte] at h ⊢
    simpa using h

/-! ## The exponential kernels -/

/-- `D K(t, x) = −∑ⱼ tⱼ K(S₁ ⋯ Sⱼ₋₁ t, x)` for the exponential product `K(t, x) = ∏ exp(tⱼxⱼeⱼ)`. -/
theorem smoothDirac_cliffordExpBoundary (t x : EuclideanPoint n) :
    smoothDirac (cliffordExpBoundary t) x =
      -∑ j, t j • cliffordExpBoundary (reflectBefore j t) x := by
  simp only [smoothDirac, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordExpBoundary, smoothPartial_cliffordExpProduct_of_mem t (List.pairwise_lt_finRange n)
    (List.mem_finRange j) x, smul_eq_mul, mul_smul_comm, ← mul_assoc,
    gen_mul_gen_self, cliffordExpBoundary, ← cliffordExpProduct_coordReflect_comm]
  simp

/-- **The upper kernel** `E₂(t, x) = e^{−|t| x₀} P₊K(t, x)`: `B = ½(K + D K/|t|) = ½(K − ΩK)`. -/
theorem cliffordExpUpper_eq (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpUpper t p = Real.exp (-(euclideanAbs t * p.1)) •
      orientationUpper (fun s => cliffordExpBoundary s p.2) t := by
  rw [cliffordExpUpper, orientationUpper, Pi.smul_apply, Pi.sub_apply, orientationOp,
    smoothDirac_cliffordExpBoundary, smul_neg, sub_eq_add_neg]

/-- **The lower kernel** `E₁(t, x) = −e^{|t| x₀} P₋K(t, x)`. -/
theorem cliffordExpLower_eq (t : EuclideanPoint n) (p : ℝ × EuclideanPoint n) :
    cliffordExpLower t p = -(Real.exp (euclideanAbs t * p.1) •
      orientationLower (fun s => cliffordExpBoundary s p.2) t) := by
  rw [cliffordExpLower, orientationLower, Pi.smul_apply, Pi.add_apply, orientationOp,
    smoothDirac_cliffordExpBoundary, smul_neg, sub_neg_eq_add, neg_smul, smul_neg]

/-- `Ω` commutes with radial factors. -/
theorem orientationOp_radial_smul {V : Type*} [AddCommGroup V] [Module ℝ V] (c : ℝ → ℝ)
    (g : EuclideanPoint n → V) (t : EuclideanPoint n) :
    orientationOp (fun s => c (euclideanAbs s) • g s) t =
      c (euclideanAbs t) • orientationOp g t := by
  simp only [orientationOp, euclideanAbs_reflectBefore, Finset.smul_sum, smul_comm (c _)]

/-- **`ΩE₂ = −E₂`** off the origin. -/
theorem orientationOp_cliffordExpUpper (p : ℝ × EuclideanPoint n) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationOp (fun s => cliffordExpUpper s p) t = -cliffordExpUpper t p := by
  simp_rw [cliffordExpUpper_eq]
  rw [orientationOp_radial_smul (fun r => Real.exp (-(r * p.1))),
    orientationOp_orientationUpper _ ht, smul_neg]

/-- **`ΩE₁ = E₁`** off the origin. -/
theorem orientationOp_cliffordExpLower (p : ℝ × EuclideanPoint n) {t : EuclideanPoint n}
    (ht : t ≠ 0) : orientationOp (fun s => cliffordExpLower s p) t = cliffordExpLower t p := by
  simp_rw [cliffordExpLower_eq]
  have h := orientationOp_radial_smul (fun r => -Real.exp (r * p.1))
    (orientationLower fun s => cliffordExpBoundary s p.2) t
  simp only [neg_smul] at h
  rw [h, orientationOp_orientationLower _ ht]

/-! ## Changing variables by a reflection -/

theorem continuous_coordReflect (s : Finset (Fin n)) : Continuous (coordReflect s) := by
  refine continuous_pi fun j => ?_
  simp only [coordReflect]
  split_ifs
  · exact (continuous_apply j).neg
  · exact continuous_apply j

theorem measurePreserving_coordReflect (s : Finset (Fin n)) :
    MeasurePreserving (coordReflect s) volume volume := by
  have h := measurePreserving_pi (fun _ : Fin n => (volume : Measure ℝ))
    (fun _ => (volume : Measure ℝ))
    (f := fun j => if j ∈ s then (Neg.neg : ℝ → ℝ) else id) fun j => by
      split_ifs
      · exact Measure.measurePreserving_neg volume
      · exact MeasurePreserving.id volume
  convert h using 1
  funext x j; simp only [coordReflect]; split_ifs <;> rfl

/-- `∫ g(S t) dt = ∫ g(t) dt` for a coordinate reflection `S`. -/
theorem integral_comp_coordReflect {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (s : Finset (Fin n)) (g : EuclideanPoint n → W) :
    ∫ t, g (coordReflect s t) = ∫ t, g t := by
  have he : MeasurableEmbedding (coordReflect (n := n) s) :=
    (Homeomorph.mk (Function.Involutive.toPerm _ (coordReflect_involutive s))
      (continuous_coordReflect s)
      (continuous_coordReflect s)).measurableEmbedding
  exact (measurePreserving_coordReflect s).integral_comp he g

/-- A function continuous off the origin and vanishing outside a closed set that avoids the origin
is continuous. -/
theorem continuous_of_continuousOn_ne_zero {W : Type*} [TopologicalSpace W] [Zero W]
    {f : EuclideanPoint n → W} (hf : ContinuousOn f {t | t ≠ 0}) {K : Set (EuclideanPoint n)}
    (hK : IsClosed K) (h0 : (0 : EuclideanPoint n) ∉ K) (hz : ∀ t ∉ K, f t = 0) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  by_cases ht : t = 0
  · subst ht
    have hnhds : Kᶜ ∈ 𝓝 (0 : EuclideanPoint n) := hK.isOpen_compl.mem_nhds h0
    refine (continuousAt_const (y := (0 : W))).congr ?_
    filter_upwards [hnhds] with s hs
    rw [hz s hs]
  · exact hf.continuousAt (isOpen_ne.mem_nhds ht)

/-- A function continuous off the origin, vanishing outside a compact set that avoids the origin,
is integrable. -/
theorem integrable_of_continuousOn_ne_zero {W : Type*} [NormedAddCommGroup W]
    {f : EuclideanPoint n → W} (hf : ContinuousOn f {t | t ≠ 0}) {K : Set (EuclideanPoint n)}
    (hK : IsCompact K) (h0 : (0 : EuclideanPoint n) ∉ K) (hz : ∀ t ∉ K, f t = 0) :
    Integrable f :=
  (continuous_of_continuousOn_ne_zero hf hK.isClosed h0 hz).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hK hz)

theorem continuousOn_euclideanAbs_inv :
    ContinuousOn (fun t : EuclideanPoint n => (euclideanAbs t)⁻¹) {t | t ≠ 0} := by
  refine ContinuousOn.inv₀ ?_ fun t ht => euclideanAbs_ne_zero ht
  exact (Real.continuous_sqrt.comp (by fun_prop)).continuousOn

theorem reflectBefore_ne_zero {j : Fin n} {t : EuclideanPoint n} (ht : t ≠ 0) :
    reflectBefore j t ≠ 0 := fun h => ht (by
  rw [← reflectBefore_reflectBefore_self j t, h]; funext i; simp [reflectBefore, coordReflect])

/-- **`Ω` is self-adjoint term by term**: `∫ G(t) Ωv(t) dt = ∫ ΩG(t) v(t) dt` once the `j`-th
terms of both sides are integrable, by `t ↦ S₁ ⋯ Sⱼ₋₁ t` in the `j`-th term. -/
theorem integral_orientationOp_comm_of_integrable_terms
    {G : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {v : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hl : ∀ j : Fin n, Integrable fun t =>
      ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G t)) (v (reflectBefore j t)))
    (hr : ∀ j : Fin n, Integrable fun t =>
      ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G (reflectBefore j t))) (v t)) :
    ∫ t, 𝕄 (𝔈 (G t)) (orientationOp v t) = ∫ t, 𝕄 (𝔈 (orientationOp G t)) (v t) := by
  have hL : ∀ t, 𝕄 (𝔈 (G t)) (orientationOp v t) =
      ∑ j, ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G t)) (v (reflectBefore j t)) := fun t => by
    simp only [orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul]
  have hR : ∀ t, 𝕄 (𝔈 (orientationOp G t)) (v t) =
      ∑ j, ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G (reflectBefore j t))) (v t) := fun t => by
    simp only [orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply]
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun j _ => hl j,
    integral_finsetSum _ fun j _ => hr j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_comp_coordReflect (Finset.univ.filter (· < j))]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [show coordReflect (Finset.univ.filter (· < j)) t = reflectBefore j t from rfl,
    euclideanAbs_reflectBefore, reflectBefore_apply_self, reflectBefore_reflectBefore_self]

/-! ## Duality -/

section Duality

variable {G : EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hG : ContinuousOn (fun t : EuclideanPoint n => euclideanCliffordCoordinateEquiv n (G t))
    {t | t ≠ 0})
  {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : Continuous v)
  (hvc : HasCompactSupport v) (h0 : (0 : EuclideanPoint n) ∉ tsupport v)
include hG hv hvc h0

theorem integrable_orientation_left (j : Fin n) :
    Integrable fun t => ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G t)) (v (reflectBefore j t)) := by
  refine integrable_of_continuousOn_ne_zero (K := reflectBefore j '' tsupport v) ?_
    (hvc.isCompact.image (continuous_coordReflect _)) ?_ ?_
  · refine (continuousOn_euclideanAbs_inv.mul (continuous_apply j).continuousOn).smul ?_
    exact ((𝕄).continuous.comp_continuousOn hG).clm_apply
      (hv.comp (continuous_coordReflect _)).continuousOn
  · rintro ⟨s, hs, hs0⟩
    refine h0 ?_
    rwa [← reflectBefore_reflectBefore_self j s, hs0, show reflectBefore j 0 = 0 by
      funext i; simp [reflectBefore, coordReflect]] at hs
  · intro t ht
    have : v (reflectBefore j t) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
      ht ⟨_, h, reflectBefore_reflectBefore_self j t⟩
    rw [this, map_zero, smul_zero]

theorem integrable_orientation_right (j : Fin n) :
    Integrable fun t => ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G (reflectBefore j t))) (v t) := by
  refine integrable_of_continuousOn_ne_zero (K := tsupport v) ?_ hvc.isCompact h0 ?_
  · refine (continuousOn_euclideanAbs_inv.mul (continuous_apply j).continuousOn).smul ?_
    have hG' : ContinuousOn (fun t => 𝔈 (G (reflectBefore j t))) {t | t ≠ 0} :=
      hG.comp (continuous_coordReflect _).continuousOn fun t ht => reflectBefore_ne_zero ht
    exact ((𝕄).continuous.comp_continuousOn hG').clm_apply hv.continuousOn
  · intro t ht
    rw [image_eq_zero_of_notMem_tsupport ht, map_zero, smul_zero]

/-- **`Ω` is self-adjoint**: `∫ G(t) Ωv(t) dt = ∫ ΩG(t) v(t) dt`, by `t ↦ S₁ ⋯ Sⱼ₋₁ t` in the
`j`-th term (`integral_orientationOp_comm_of_integrable_terms`). -/
theorem integral_orientationOp_comm :
    ∫ t, 𝕄 (𝔈 (G t)) (orientationOp v t) = ∫ t, 𝕄 (𝔈 (orientationOp G t)) (v t) :=
  integral_orientationOp_comm_of_integrable_terms (integrable_orientation_left hG hv hvc h0)
    (integrable_orientation_right hG hv hvc h0)

end Duality

/-! ## Regularity of the oriented parts -/

section Regularity

variable {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
  (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
include hu huc h0

omit hu in
/-- The reflected supports `⋃ⱼ S₁ ⋯ Sⱼ₋₁ (supp φ)`. -/
theorem orientationOp_support :
    IsCompact (⋃ j, reflectBefore j '' tsupport u) ∧
      (0 : EuclideanPoint n) ∉ (⋃ j, reflectBefore j '' tsupport u) ∧
      ∀ t ∉ (⋃ j, reflectBefore j '' tsupport u), orientationOp u t = 0 := by
  refine ⟨isCompact_iUnion fun j => huc.isCompact.image (continuous_coordReflect _), ?_, ?_⟩
  · simp only [mem_iUnion, mem_image, not_exists, not_and]
    intro j s hs hs0
    refine h0 ?_
    rwa [← reflectBefore_reflectBefore_self j s, hs0, show reflectBefore j 0 = 0 by
      funext i; simp [reflectBefore, coordReflect]] at hs
  · intro t ht
    simp only [mem_iUnion, mem_image, not_exists, not_and] at ht
    simp only [orientationOp]
    rw [Finset.sum_eq_zero fun j _ => ?_, smul_zero]
    rw [image_eq_zero_of_notMem_tsupport fun h => ht j _ h (reflectBefore_reflectBefore_self j t),
      smul_zero]

omit huc h0 in
theorem continuousOn_orientationOp : ContinuousOn (orientationOp u) {t | t ≠ 0} := by
  refine continuousOn_euclideanAbs_inv.smul (continuousOn_finsetSum _ fun j _ => ?_)
  exact (continuous_apply j).continuousOn.smul (hu.comp (continuous_coordReflect _)).continuousOn

/-- **The oriented parts of a test function away from the origin are again such.** -/
theorem orientationUpper_props :
    Continuous (orientationUpper u) ∧ HasCompactSupport (orientationUpper u) ∧
      (0 : EuclideanPoint n) ∉ tsupport (orientationUpper u) := by
  obtain ⟨hK, hK0, hKz⟩ := orientationOp_support huc h0
  set K := tsupport u ∪ ⋃ j, reflectBefore j '' tsupport u
  have hKc : IsCompact K := huc.isCompact.union hK
  have hz : ∀ t ∉ K, orientationUpper u t = 0 := fun t ht => by
    simp only [K, mem_union, not_or] at ht
    simp [orientationUpper, image_eq_zero_of_notMem_tsupport ht.1, hKz t ht.2]
  have hK0' : (0 : EuclideanPoint n) ∉ K := by simp [K, h0, hK0]
  have hc : ContinuousOn (orientationUpper u) {t | t ≠ 0} :=
    (hu.continuousOn.sub (continuousOn_orientationOp hu)).const_smul _
  refine ⟨continuous_of_continuousOn_ne_zero hc hKc.isClosed hK0' hz,
    HasCompactSupport.intro hKc hz, fun h => hK0' ?_⟩
  exact closure_minimal (fun t ht => by_contra fun h' => (Function.mem_support.1 ht) (hz t h'))
    hKc.isClosed h

theorem orientationLower_props :
    Continuous (orientationLower u) ∧ HasCompactSupport (orientationLower u) ∧
      (0 : EuclideanPoint n) ∉ tsupport (orientationLower u) := by
  obtain ⟨hK, hK0, hKz⟩ := orientationOp_support huc h0
  set K := tsupport u ∪ ⋃ j, reflectBefore j '' tsupport u
  have hKc : IsCompact K := huc.isCompact.union hK
  have hz : ∀ t ∉ K, orientationLower u t = 0 := fun t ht => by
    simp only [K, mem_union, not_or] at ht
    simp [orientationLower, image_eq_zero_of_notMem_tsupport ht.1, hKz t ht.2]
  have hK0' : (0 : EuclideanPoint n) ∉ K := by simp [K, h0, hK0]
  have hc : ContinuousOn (orientationLower u) {t | t ≠ 0} :=
    (hu.continuousOn.add (continuousOn_orientationOp hu)).const_smul _
  refine ⟨continuous_of_continuousOn_ne_zero hc hKc.isClosed hK0' hz,
    HasCompactSupport.intro hKc hz, fun h => hK0' ?_⟩
  exact closure_minimal (fun t ht => by_contra fun h' => (Function.mem_support.1 ht) (hz t h'))
    hKc.isClosed h

/-! ## Kernels that `Ω` multiplies by a constant -/

variable {G : EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hG : ContinuousOn (fun t : EuclideanPoint n => euclideanCliffordCoordinateEquiv n (G t))
    {t | t ≠ 0})
  {c : ℝ} (hΩG : ∀ t, t ≠ 0 → orientationOp G t = c • G t)
include hG hΩG

omit hΩG in
theorem integrable_kernel_mul :
    Integrable fun t => 𝕄 (𝔈 (G t)) (u t) :=
  integrable_of_continuousOn_ne_zero (((𝕄).continuous.comp_continuousOn hG).clm_apply
    hu.continuousOn) huc.isCompact h0 fun t ht => by
      rw [image_eq_zero_of_notMem_tsupport ht, map_zero]

omit hΩG in
theorem integrable_kernel_mul_orientationOp :
    Integrable fun t => 𝕄 (𝔈 (G t)) (orientationOp u t) := by
  obtain ⟨hK, hK0, hKz⟩ := orientationOp_support huc h0
  exact integrable_of_continuousOn_ne_zero (((𝕄).continuous.comp_continuousOn hG).clm_apply
    (continuousOn_orientationOp hu)) hK hK0 fun t ht => by rw [hKz t ht, map_zero]

/-- `∫ G Ωφ = c ∫ G φ` when `ΩG = c G`. -/
theorem integral_kernel_mul_orientationOp :
    ∫ t, 𝕄 (𝔈 (G t)) (orientationOp u t) = c • ∫ t, 𝕄 (𝔈 (G t)) (u t) := by
  rw [integral_orientationOp_comm hG hu huc h0, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  by_cases ht : t = 0
  · subst ht
    simp only
    rw [image_eq_zero_of_notMem_tsupport h0, map_zero, map_zero, smul_zero]
  · simp only
    rw [hΩG t ht]
    simp [map_smul]

/-- `∫ G P₊φ = ½(1 − c) ∫ G φ`. -/
theorem integral_kernel_mul_orientationUpper :
    ∫ t, 𝕄 (𝔈 (G t)) (orientationUpper u t) = ((1 - c) / 2) • ∫ t, 𝕄 (𝔈 (G t)) (u t) := by
  have h : ∀ t, 𝕄 (𝔈 (G t)) (orientationUpper u t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (u t) - 𝕄 (𝔈 (G t)) (orientationOp u t)) := fun t => by
    simp [orientationUpper, map_sub, map_smul]
  simp_rw [h]
  rw [integral_smul, integral_sub (integrable_kernel_mul hu huc h0 hG)
    (integrable_kernel_mul_orientationOp hu huc h0 hG),
    integral_kernel_mul_orientationOp hu huc h0 hG hΩG]
  module

/-- `∫ G P₋φ = ½(1 + c) ∫ G φ`. -/
theorem integral_kernel_mul_orientationLower :
    ∫ t, 𝕄 (𝔈 (G t)) (orientationLower u t) = ((1 + c) / 2) • ∫ t, 𝕄 (𝔈 (G t)) (u t) := by
  have h : ∀ t, 𝕄 (𝔈 (G t)) (orientationLower u t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (u t) + 𝕄 (𝔈 (G t)) (orientationOp u t)) := fun t => by
    simp [orientationLower, map_add, map_smul]
  simp_rw [h]
  rw [integral_smul, integral_add (integrable_kernel_mul hu huc h0 hG)
    (integrable_kernel_mul_orientationOp hu huc h0 hG),
    integral_kernel_mul_orientationOp hu huc h0 hG hΩG]
  module

end Regularity

/-! ## The Laplace transforms of the oriented parts -/

theorem continuousOn_cliffordExpUpper_left (p : ℝ × EuclideanPoint n) :
    ContinuousOn (fun t : EuclideanPoint n => euclideanCliffordCoordinateEquiv n
      (cliffordExpUpper t p)) {t | t ≠ 0} := by
  have h := contDiffOn_cliffordExpUpper.continuousOn.comp
    (Continuous.continuousOn (by fun_prop : Continuous fun t : EuclideanPoint n => (p, t)))
    (fun t ht => ⟨mem_univ _, ht⟩)
  exact h

theorem continuousOn_cliffordExpLower_left (p : ℝ × EuclideanPoint n) :
    ContinuousOn (fun t : EuclideanPoint n => euclideanCliffordCoordinateEquiv n
      (cliffordExpLower t p)) {t | t ≠ 0} := by
  have h := contDiffOn_cliffordExpLower.continuousOn.comp
    (Continuous.continuousOn (by fun_prop : Continuous fun t : EuclideanPoint n => (p, t)))
    (fun t ht => ⟨mem_univ _, ht⟩)
  exact h

section Laplace

variable {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
  (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
  (p : ℝ × EuclideanPoint n)
include hu huc h0

/-- **`L₊P₊ = L₊`** [BDS82, 31.16, p. 263]. -/
theorem cliffordLaplaceUpper_orientationUpper :
    cliffordLaplaceUpper (orientationUpper u) p = cliffordLaplaceUpper u p := by
  simp only [cliffordLaplaceUpper]
  rw [integral_kernel_mul_orientationUpper hu huc h0 (continuousOn_cliffordExpUpper_left p)
    (c := -1) fun t ht => by rw [orientationOp_cliffordExpUpper p ht, neg_one_smul]]
  norm_num

/-- **`L₊P₋ = 0`** [BDS82, 31.16, p. 263]. -/
theorem cliffordLaplaceUpper_orientationLower :
    cliffordLaplaceUpper (orientationLower u) p = 0 := by
  simp only [cliffordLaplaceUpper]
  rw [integral_kernel_mul_orientationLower hu huc h0 (continuousOn_cliffordExpUpper_left p)
    (c := -1) fun t ht => by rw [orientationOp_cliffordExpUpper p ht, neg_one_smul]]
  norm_num

/-- **`L₋P₊ = 0`** [BDS82, 31.16, p. 263]. -/
theorem cliffordLaplaceLower_orientationUpper :
    cliffordLaplaceLower (orientationUpper u) p = 0 := by
  simp only [cliffordLaplaceLower]
  rw [integral_kernel_mul_orientationUpper hu huc h0 (continuousOn_cliffordExpLower_left p)
    (c := 1) fun t ht => by rw [orientationOp_cliffordExpLower p ht, one_smul]]
  norm_num

/-- **`L₋P₋ = L₋`** [BDS82, 31.16, p. 263]. -/
theorem cliffordLaplaceLower_orientationLower :
    cliffordLaplaceLower (orientationLower u) p = cliffordLaplaceLower u p := by
  simp only [cliffordLaplaceLower]
  rw [integral_kernel_mul_orientationLower hu huc h0 (continuousOn_cliffordExpLower_left p)
    (c := 1) fun t ht => by rw [orientationOp_cliffordExpLower p ht, one_smul]]
  norm_num

/-- **The Laplace transforms are Fourier transforms of the oriented parts**:
`L₊φ = F(P₊φ)` and `L₋φ = −F(P₋φ)`, by `F = L₊ − L₋` [BDS82, 31.4, 31.16]. -/
theorem cliffordLaplaceUpper_eq_cliffordFourier :
    cliffordLaplaceUpper u p = cliffordFourier (orientationUpper u) p := by
  obtain ⟨hc, hcs, hc0⟩ := orientationUpper_props hu huc h0
  rw [cliffordFourier_eq_sub hc hcs hc0, cliffordLaplaceUpper_orientationUpper hu huc h0,
    cliffordLaplaceLower_orientationUpper hu huc h0, sub_zero]

theorem cliffordLaplaceLower_eq_neg_cliffordFourier :
    cliffordLaplaceLower u p = -cliffordFourier (orientationLower u) p := by
  obtain ⟨hc, hcs, hc0⟩ := orientationLower_props hu huc h0
  rw [cliffordFourier_eq_sub hc hcs hc0, cliffordLaplaceUpper_orientationLower hu huc h0,
    cliffordLaplaceLower_orientationLower hu huc h0, zero_sub, neg_neg]

end Laplace

/-! ## The Laplace transform as a damped boundary Fourier transform -/

section Damped

variable {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
  (huc : HasCompactSupport u) (h0 : (0 : EuclideanPoint n) ∉ tsupport u)
  (p : ℝ × EuclideanPoint n)
include hu huc h0

/-- `∫ e(|t|) (½(K + cΩK))(t, x) φ(t) dt = ∫ e(|t|) K(t, x) ½(φ + cΩφ)(t) dt` for a radial weight
`e` and `c ∈ ℝ`; `P₊` is `c = −1`, `P₋` is `c = 1`. -/
theorem integral_radial_smul_orientation_kernel {e : ℝ → ℝ} (he : Continuous e) (c : ℝ) :
    ∫ t, 𝕄 (𝔈 (e (euclideanAbs t) • ((1 / 2 : ℝ) • ((fun s => cliffordExpBoundary s p.2) +
      c • orientationOp (fun s => cliffordExpBoundary s p.2))) t)) (u t) =
        ∫ t, 𝕄 (𝔈 (e (euclideanAbs t) • cliffordExpBoundary t p.2))
          (((1 / 2 : ℝ) • (u + c • orientationOp u)) t) := by
  set G : EuclideanPoint n → EuclideanCliffordAlgebra n :=
    fun t => e (euclideanAbs t) • cliffordExpBoundary t p.2
  have hGc : Continuous fun t => 𝔈 (G t) := by
    have h1 : Continuous fun t : EuclideanPoint n => e (euclideanAbs t) :=
      he.comp (Real.continuous_sqrt.comp (by fun_prop))
    simp only [G, map_smul]
    exact h1.smul ((continuous_cliffordExpBoundary_left p.2))
  have hG : ContinuousOn (fun t : EuclideanPoint n => euclideanCliffordCoordinateEquiv n (G t))
      {t | t ≠ 0} := hGc.continuousOn
  have hΩG : ∀ t, orientationOp G t = e (euclideanAbs t) •
      orientationOp (fun s => cliffordExpBoundary s p.2) t := fun t =>
    orientationOp_radial_smul e _ t
  have hint1 : Integrable fun t => 𝕄 (𝔈 (G t)) (u t) :=
    integrable_of_continuousOn_ne_zero (((𝕄).continuous.comp hGc).clm_apply hu).continuousOn
      huc.isCompact h0 fun t ht => by rw [image_eq_zero_of_notMem_tsupport ht, map_zero]
  have hint2 : Integrable fun t => 𝕄 (𝔈 (orientationOp G t)) (u t) := by
    have := integrable_orientation_right hG hu huc h0
    have hs := integrable_finsetSum Finset.univ fun j _ => this j
    refine hs.congr (Eventually.of_forall fun t => ?_)
    simp only [Finset.sum_apply, orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul,
      FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply]
  have hint3 : Integrable fun t => 𝕄 (𝔈 (G t)) (orientationOp u t) :=
    integrable_kernel_mul_orientationOp hu huc h0 hG
  have hL : ∀ t, 𝕄 (𝔈 (e (euclideanAbs t) • ((1 / 2 : ℝ) • ((fun s => cliffordExpBoundary s p.2) +
      c • orientationOp (fun s => cliffordExpBoundary s p.2))) t)) (u t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (u t) + c • 𝕄 (𝔈 (orientationOp G t)) (u t)) := fun t => by
    rw [hΩG]
    simp only [G, Pi.smul_apply, Pi.add_apply, smul_add, map_add, map_smul, FunLike.coe_add,
      FunLike.coe_smul]
    simp [smul_smul, mul_comm, mul_left_comm, mul_assoc]
  have hR : ∀ t, 𝕄 (𝔈 (G t)) (((1 / 2 : ℝ) • (u + c • orientationOp u)) t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (u t) + c • 𝕄 (𝔈 (G t)) (orientationOp u t)) := fun t => by
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, map_smul (𝕄 (𝔈 (G t))), map_add,
      map_smul (𝕄 (𝔈 (G t)))]
  have hint2' : Integrable fun t => c • 𝕄 (𝔈 (orientationOp G t)) (u t) := hint2.smul c
  have hint3' : Integrable fun t => c • 𝕄 (𝔈 (G t)) (orientationOp u t) := hint3.smul c
  rw [integral_congr_ae (Eventually.of_forall hL), integral_congr_ae (Eventually.of_forall hR),
    integral_smul, integral_smul, integral_add hint1 hint2',
    integral_add hint1 hint3', integral_smul, integral_smul,
    integral_orientationOp_comm hG hu huc h0]

/-- `∫ e(|t|) (P₊K)(t, x) φ(t) dt = ∫ e(|t|) K(t, x) P₊φ(t) dt` for a radial weight `e`. -/
theorem integral_radial_orientationUpper_kernel {e : ℝ → ℝ} (he : Continuous e) :
    ∫ t, 𝕄 (𝔈 (e (euclideanAbs t) • orientationUpper (fun s => cliffordExpBoundary s p.2) t))
      (u t) =
        ∫ t, 𝕄 (𝔈 (e (euclideanAbs t) • cliffordExpBoundary t p.2)) (orientationUpper u t) := by
  simpa only [orientationUpper, neg_one_smul, ← sub_eq_add_neg] using
    integral_radial_smul_orientation_kernel hu huc h0 p he (-1)

/-- **The upper Laplace transform is the boundary Fourier transform of the damped upper part**
[BDS82, 31.1–31.2, 31.16]: `L₊φ(x₀, x) = F(e^{−|t| x₀} P₊φ)(x)`, `F` on `ℝⁿ`. -/
theorem cliffordLaplaceUpper_eq_boundaryFourier :
    𝔈 (cliffordLaplaceUpper u p) =
      boundaryFourier (fun t => Real.exp (-(euclideanAbs t * p.1)) • orientationUpper u t) p.2 := by
  simp only [cliffordLaplaceUpper, LinearEquiv.apply_symm_apply, cliffordExpUpper_eq]
  rw [integral_radial_orientationUpper_kernel hu huc h0 p (e := fun r => Real.exp (-(r * p.1)))
    (by fun_prop), boundaryFourier]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply]

/-- `∫ e(|t|) (P₋K)(t, x) φ(t) dt = ∫ e(|t|) K(t, x) P₋φ(t) dt` for a radial weight `e`. -/
theorem integral_radial_orientationLower_kernel {e : ℝ → ℝ} (he : Continuous e) :
    ∫ t, 𝕄 (𝔈 (e (euclideanAbs t) • orientationLower (fun s => cliffordExpBoundary s p.2) t))
      (u t) =
        ∫ t, 𝕄 (𝔈 (e (euclideanAbs t) • cliffordExpBoundary t p.2)) (orientationLower u t) := by
  simpa only [orientationLower, one_smul] using
    integral_radial_smul_orientation_kernel hu huc h0 p he 1

/-- **The lower Laplace transform is minus the boundary Fourier transform of the damped lower
part** [BDS82, 31.1–31.2, 31.16]: `L₋φ(x₀, x) = −F(e^{|t| x₀} P₋φ)(x)`. -/
theorem cliffordLaplaceLower_eq_neg_boundaryFourier :
    𝔈 (cliffordLaplaceLower u p) =
      -boundaryFourier (fun t => Real.exp (euclideanAbs t * p.1) • orientationLower u t) p.2 := by
  simp only [cliffordLaplaceLower, LinearEquiv.apply_symm_apply, cliffordExpLower_eq]
  have h := integral_radial_orientationLower_kernel hu huc h0 p (e := fun r => Real.exp (r * p.1))
    (by fun_prop)
  rw [boundaryFourier, ← integral_neg]
  have hn : ∀ t, 𝕄 (𝔈 (-(Real.exp (euclideanAbs t * p.1) •
      orientationLower (fun s => cliffordExpBoundary s p.2) t))) (u t) =
      -𝕄 (𝔈 (Real.exp (euclideanAbs t * p.1) •
        orientationLower (fun s => cliffordExpBoundary s p.2) t)) (u t) := fun t => by
    simp only [map_neg, FunLike.coe_neg, Pi.neg_apply]
  rw [integral_congr_ae (Eventually.of_forall hn), integral_neg, h, integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply]

/-- **The generalized Fourier transform through the damped oriented parts**:
`Fφ(x₀, x) = F(e^{−|t| x₀} P₊φ + e^{|t| x₀} P₋φ)(x)`, `F` on the right the transform on `ℝⁿ`;
for `n = 1` the two parts are the Laplace transforms over `t < 0` and `t > 0`. -/
theorem cliffordFourier_eq_boundaryFourier :
    𝔈 (cliffordFourier u p) = boundaryFourier (fun t =>
      Real.exp (-(euclideanAbs t * p.1)) • orientationUpper u t +
        Real.exp (euclideanAbs t * p.1) • orientationLower u t) p.2 := by
  obtain ⟨hcU, hsU, h0U⟩ := orientationUpper_props hu huc h0
  obtain ⟨hcL, hsL, h0L⟩ := orientationLower_props hu huc h0
  have hw : ∀ c : ℝ, Continuous fun t : EuclideanPoint n => Real.exp (euclideanAbs t * c) :=
    fun c => by fun_prop
  have hiU : Integrable fun t => 𝕄 (𝔈 (cliffordExpBoundary t p.2))
      (Real.exp (-(euclideanAbs t * p.1)) • orientationUpper u t) :=
    integrable_boundaryFourier_integrand
      ((((hw (-p.1)).congr fun t => by ring_nf).smul hcU).integrable_of_hasCompactSupport
        (hsU.smul_left)) p.2
  have hiL : Integrable fun t => 𝕄 (𝔈 (cliffordExpBoundary t p.2))
      (Real.exp (euclideanAbs t * p.1) • orientationLower u t) :=
    integrable_boundaryFourier_integrand
      (((hw p.1).smul hcL).integrable_of_hasCompactSupport hsL.smul_left) p.2
  rw [cliffordFourier_eq_sub hu huc h0, map_sub, cliffordLaplaceUpper_eq_boundaryFourier hu huc h0,
    cliffordLaplaceLower_eq_neg_boundaryFourier hu huc h0, sub_neg_eq_add, boundaryFourier,
    boundaryFourier, boundaryFourier, ← integral_add hiU hiL]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [map_add]

end Damped

end CliffordAnalysis
