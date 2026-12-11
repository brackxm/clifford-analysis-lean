/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.PoissonCauchyKernel
public import ClassicalAnalysis.PotentialTheory.ConjugatePoissonKernel
public import CliffordAnalysis.FunctionTheory.RadialConjugate

/-!
# The conjugate Poisson kernel of the unit ball

[BVA93, §4]: the conjugate Poisson kernel of the unit ball `B_m`, in the normalization of
`Hardy/PoissonCauchyKernel.lean` (`P(x, y) = (1 − |x|²)/|x − y|ᵐ`, without `1/ω_{m−1}`),

`Q(x, y) = m ∫₀¹ (1 − |x|²s²)/|sx − y|^{m+2} s^{m−2} ds  x ∧ y`

(`ballConjPoisson`), with `x ∧ y = ½(xy − yx)` (`cliffordOuter`). It is bivector-valued
(`ballConjPoisson_mem_euclideanGrade`), as the paper observes, and [BVA93, §6] gives it in closed
form (`ballConjPoisson_eq`),

`Q(x, y) = [2/|y − x|ᵐ − ((m − 2)/|x|^{m−1}) F_m(|x|, ⟨ξ, y⟩)] x ∧ y`,   `ξ = x/|x|`,

with `F_m` the primitive of `r^{m−2}/A^{m/2}` vanishing at `0`: with `|sx − y|² = A(rs, t)`
(`euclideanNormSq_smul_sub_eq_conjPoissonA`) and `ρ = rs`, the coefficient is
`r^{1−m} m ∫₀ʳ (1 − ρ²)ρ^{m−2}/A^{m/2+1} dρ` (`integral_conjPoissonKernel_eq`).

The paper's own statements: `Literature/BrackxVanAcker1993ConjugatePoisson.lean`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- The conjugate Poisson kernel of the unit ball,
`Q(x, y) = m ∫₀¹ (1 − |x|²s²)/|sx − y|^{m+2} s^{m−2} ds  x ∧ y`. -/
def ballConjPoisson (x y : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  ((m : ℝ) * ∫ s in (0 : ℝ)..1, (1 - euclideanNormSq x * s ^ 2) /
      euclideanNorm (s • x - y) ^ (m + 2) * s ^ (m - 2)) •
    cliffordOuter (ιₘ x) (ιₘ y)

/-- **[BVA93, §4]**: `Q(x, y)` is a bivector. -/
theorem ballConjPoisson_mem_euclideanGrade (x y : EuclideanPoint m) :
    ballConjPoisson x y ∈ euclideanGrade m 2 :=
  Submodule.smul_mem _ _ (cliffordOuter_mem_euclideanGrade (p := 1) (q := 1)
    (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ x)
    (range_ι_eq_euclideanGrade_one ▸ LinearMap.mem_range_self _ y))

/-- `|sx − y|² = A(rs, t)` for `|y| = 1`, `r = |x|`, `rt = ⟨x, y⟩`. -/
theorem euclideanNormSq_smul_sub_eq_conjPoissonA {x y : EuclideanPoint m}
    (hy : euclideanNormSq y = 1) {r t : ℝ} (hr : r ^ 2 = euclideanNormSq x) (hrt : ∑ i, x i * y i = r * t) (s : ℝ) :
    euclideanNormSq (s • x - y) = conjPoissonA (r * s) t := by
  have h : euclideanNormSq (s • x - y) =
      s ^ 2 * euclideanNormSq x - 2 * s * ∑ i, x i * y i + euclideanNormSq y := by
    simp only [euclideanNormSq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h, hy, ← hr, hrt, conjPoissonA]
  ring

/-- **[BVA93, §6]**: the conjugate Poisson kernel in closed form,
`Q_m(x, y) = [2/|y − x|ᵐ − ((m − 2)/|x|^{m−1}) F_m(|x|, ⟨ξ, y⟩)] x ∧ y`, `ξ = x/|x|`. -/
theorem ballConjPoisson_eq (hm : 2 ≤ m) {x y : EuclideanPoint m} (hx : x ≠ 0)
    (hx1 : euclideanNormSq x < 1) (hy : euclideanNormSq y = 1) :
    ballConjPoisson x y =
      (2 / euclideanNorm (y - x) ^ m - ((m : ℝ) - 2) / euclideanNorm x ^ (m - 1) *
        conjPoissonPrimitive m (euclideanNorm x) ((∑ i, x i * y i) / euclideanNorm x)) •
      cliffordOuter (ιₘ x) (ιₘ y) := by
  rw [ballConjPoisson]
  congr 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  set r := euclideanNorm x with hrdef
  have hx2 : 0 < euclideanNormSq x := by
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i))
  have hrr : r ^ 2 = euclideanNormSq x := sq_euclideanNorm x
  have hr : 0 < r := Real.sqrt_pos.2 hx2
  have hr1 : r < 1 := by rw [hrdef, euclideanNorm, Real.sqrt_lt' one_pos]; simpa using hx1
  set t := (∑ i, x i * y i) / r with htdef
  have hrt : ∑ i, x i * y i = r * t := by rw [htdef]; field_simp
  have ht : |t| ≤ 1 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have : (r * t) ^ 2 ≤ r ^ 2 := by
      rw [← hrt]; calc _ ≤ _ := hcs
        _ = r ^ 2 := by rw [hrr]; simp [euclideanNormSq] at hy ⊢; rw [hy, mul_one]
    rw [mul_pow] at this
    exact (sq_le_one_iff_abs_le_one t).1 (le_of_mul_le_mul_left (by linarith)
      (by positivity : 0 < r ^ 2))
  have hsq := euclideanNormSq_smul_sub_eq_conjPoissonA hy hrr hrt
  have hApos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < conjPoissonA (r * s) t := fun s hs => by
    rw [Set.uIcc_of_le zero_le_one] at hs
    exact conjPoissonA_pos_of_le ht (by nlinarith [hs.1]) (by nlinarith [hs.2])
  have hpow : ∀ (z : EuclideanPoint (n + 2)) (k : ℕ),
      euclideanNorm z ^ k = euclideanNormSq z ^ ((k : ℝ) / 2) := fun z k => by
    have h0 : 0 ≤ euclideanNormSq z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
    rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
    ring_nf
  -- the substitution `ρ = rs`
  have hsub : (∫ s in (0 : ℝ)..1, (1 - euclideanNormSq x * s ^ 2) /
      euclideanNorm (s • x - y) ^ (n + 2 + 2) * s ^ (n + 2 - 2)) =
      r⁻¹ * (r⁻¹ ^ n * ∫ ρ in (0 : ℝ)..r, (1 - ρ ^ 2) * ρ ^ n /
        conjPoissonA ρ t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1)) := by
    have h1 : (∫ s in (0 : ℝ)..1, (1 - euclideanNormSq x * s ^ 2) /
        euclideanNorm (s • x - y) ^ (n + 2 + 2) * s ^ (n + 2 - 2)) =
        ∫ s in (0 : ℝ)..1, r⁻¹ ^ n * ((1 - (r * s) ^ 2) * (r * s) ^ n /
          conjPoissonA (r * s) t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1)) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [hpow, hsq, Nat.add_sub_cancel, ← hrr]
      have : (((n + 2 + 2 : ℕ) : ℝ) / 2) = ((n + 2 : ℕ) : ℝ) / 2 + 1 := by push_cast; ring
      have hA := (Real.rpow_pos_of_pos (hApos s hs) (((n + 2 : ℕ) : ℝ) / 2 + 1)).ne'
      have hrn : r ^ n ≠ 0 := pow_ne_zero _ hr.ne'
      rw [this, mul_pow r s n, inv_pow]
      generalize conjPoissonA (r * s) t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1) = A at hA ⊢
      field_simp
    rw [h1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun ρ => (1 - ρ ^ 2) * ρ ^ n /
        conjPoissonA ρ t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1)) hr.ne', mul_zero, mul_one, smul_eq_mul]
    ring
  have hyx : euclideanNorm (y - x) ^ (n + 2) = conjPoissonA r t ^ (((n + 2 : ℕ) : ℝ) / 2) := by
    rw [hpow, euclideanNormSq_sub_comm, show x - y = (1 : ℝ) • x - y by rw [one_smul], hsq,
      mul_one]
  have key := integral_conjPoissonKernel_eq (n := n) ht hr.le hr1
  rw [hsub, hyx, show n + 2 - 1 = n + 1 by omega]
  have hAr : 0 < conjPoissonA r t ^ (((n + 2 : ℕ) : ℝ) / 2) :=
    Real.rpow_pos_of_pos (conjPoissonA_pos_of_le ht hr.le hr1) _
  have hrn : r ^ (n + 1) ≠ 0 := pow_ne_zero _ hr.ne'
  calc ((n + 2 : ℕ) : ℝ) * (r⁻¹ * (r⁻¹ ^ n * ∫ ρ in (0 : ℝ)..r, (1 - ρ ^ 2) * ρ ^ n /
        conjPoissonA ρ t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1)))
      = (r ^ (n + 1))⁻¹ * (((n + 2 : ℕ) : ℝ) * ∫ ρ in (0 : ℝ)..r, (1 - ρ ^ 2) * ρ ^ n /
        conjPoissonA ρ t ^ (((n + 2 : ℕ) : ℝ) / 2 + 1)) := by
        rw [pow_succ, mul_inv, inv_pow]; ring
    _ = _ := by
        rw [key]
        field_simp
        push_cast
        ring

/-! ## `P + Q` is monogenic in the ball -/

section Monogenic

open scoped ContDiff
open InnerProductSpace Laplacian Set

local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝔢" => euclideanSpaceEquiv m

/-- The Poisson kernel `(1 − |z|²)/|z − y|ᵐ` read in the inner-product model. -/
theorem poisson_eq_poissonKernelFun (y z : EuclideanPoint m) :
    (1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m =
      poissonKernelFun (m : ℝ) ((𝔢).symm y) ((𝔢).symm z) := by
  have h2 : euclideanNorm (z - y) = ‖(𝔢).symm z - (𝔢).symm y‖ := by
    rw [← euclideanNorm_euclideanSpaceEquiv, map_sub, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  rw [poissonKernelFun, ← norm_sq_euclideanSpaceEquiv_symm, h2, div_eq_mul_inv]
  congr 1
  have ha := norm_nonneg ((𝔢).symm z - (𝔢).symm y)
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha, show ((2 : ℕ) : ℝ) * (-(m : ℝ) / 2) = -m by
    push_cast; ring, Real.rpow_neg ha, Real.rpow_natCast]

/-- The Poisson kernel is `C^∞` off its pole. -/
theorem contDiffOn_poissonKernelFun {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (d : ℝ) (w₀ : E) : ContDiffOn ℝ ∞ (poissonKernelFun d w₀) {x | x ≠ w₀} := fun _ hx =>
  ((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).mul
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.rpow_const_of_ne
      (norm_sub_sq_pos hx).ne')).contDiffWithinAt

/-- **The gradient of a real function read in the inner-product model**. -/
theorem coordGradient_comp_symm {q : EuclideanSpace ℝ (Fin m) → ℝ}
    {G : EuclideanSpace ℝ (Fin m)} {z : EuclideanPoint m}
    (hq : HasFDerivAt q (innerSL ℝ G) ((𝔢).symm z)) :
    coordGradient (fun y => q ((𝔢).symm y)) z = 𝔢 G := by
  have h := hq.comp z ((𝔢).symm.hasFDerivAt)
  funext i
  simp only [coordGradient, Function.comp_def] at h ⊢
  rw [h.fderiv]
  have hs : (𝔢).symm (standardBasisVector i) = EuclideanSpace.single i 1 := by
    rw [standardBasisVector, ← euclideanSpaceEquiv_single, ContinuousLinearEquiv.symm_apply_apply]
  simp [hs, EuclideanSpace.inner_single_right]

/-- The unit ball is star-shaped with respect to `0`. -/
theorem smul_mem_unitBall {x : EuclideanPoint m} (hx : euclideanNormSq x < 1) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : euclideanNormSq (s • x) < 1 := by
  have h0 : 0 ≤ euclideanNormSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hsq : euclideanNormSq (s • x) = s ^ 2 * euclideanNormSq x := by
    simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [hsq]
  have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  nlinarith [mul_le_mul_of_nonneg_right hs2 h0]

/-- The Poisson kernel `(1 − |z|²)/|z − y|ᵐ` is `C^∞` in the unit ball, `|y| = 1`. -/
theorem contDiffOn_poisson {y : EuclideanPoint m} (hy : euclideanNormSq y = 1) :
    ContDiffOn ℝ ∞ (fun z => (1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)
      {x | euclideanNormSq x < 1} := by
  have hne : ∀ z ∈ {x : EuclideanPoint m | euclideanNormSq x < 1}, (𝔢).symm z ≠ (𝔢).symm y :=
    fun z hz h => by
      have : z = y := (𝔢).symm.injective h
      have hz' : euclideanNormSq z < 1 := hz
      rw [this, hy] at hz'
      exact lt_irrefl _ hz'
  have h := (contDiffOn_poissonKernelFun (m : ℝ) ((𝔢).symm y)).comp (𝔢).symm.contDiff.contDiffOn
    fun z hz => hne z hz
  refine h.congr fun z _ => ?_
  exact poisson_eq_poissonKernelFun y z

/-- **[BVA93, §4]**: `Q_m(x, y)` is the radial conjugate `x ∧ ∫₀¹ s^{m−2} ∇ₓP_m(sx, y) ds` of the
Poisson kernel, `|x| < 1`, `|y| = 1`. -/
theorem cliffordOuter_radialConjugateField_poisson {y : EuclideanPoint m}
    (hy : euclideanNormSq y = 1) {x : EuclideanPoint m} (hx : euclideanNormSq x < 1) :
    cliffordOuter (ιₘ x) (ιₘ (radialConjugateField m
      (coordGradient fun z => (1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m) x)) =
      ballConjPoisson x y := by
  set B : Set (EuclideanPoint m) := {x | euclideanNormSq x < 1}
  set w₀ := (𝔢).symm y
  have hw₀ : ‖w₀‖ = 1 := by
    have h := (norm_sq_euclideanSpaceEquiv_symm y).symm
    rw [hy] at h
    nlinarith [norm_nonneg w₀]
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hsq : ∀ (s : ℝ) (x : EuclideanPoint m), euclideanNormSq (s • x) = s ^ 2 * euclideanNormSq x :=
    fun s x => by simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hstar : ∀ x ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ B := fun x hx s hs => by
    show euclideanNormSq (s • x) < 1
    have hx' : euclideanNormSq x < 1 := hx
    have h0 : 0 ≤ euclideanNormSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    rw [hsq]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [mul_le_mul_of_nonneg_right hs2 h0]
  have hne : ∀ z ∈ B, (𝔢).symm z ≠ w₀ := fun z hz h => by
    have : z = y := (𝔢).symm.injective h
    have hz' : euclideanNormSq z < 1 := hz
    rw [this, hy] at hz'
    exact lt_irrefl _ hz'
  set p : EuclideanPoint m → ℝ := fun z => poissonKernelFun (m : ℝ) w₀ ((𝔢).symm z)
  have hp : ContDiffOn ℝ ∞ p B :=
    (contDiffOn_poissonKernelFun (m : ℝ) w₀).comp (𝔢).symm.contDiff.contDiffOn fun z hz => hne z hz
  have hpe : (fun z => (1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m) = p :=
    funext fun z => poisson_eq_poissonKernelFun y z
  rw [hpe]
  -- the conjugate is `Q_m`
  set Ψ : EuclideanPoint m →ₗ[ℝ] EuclideanCliffordAlgebra m := cliffordOuter (ιₘ x) ∘ₗ ιₘ
  set O := cliffordOuter (ιₘ x) (ιₘ y)
  have hΨx : Ψ x = 0 := by
    simp only [Ψ, LinearMap.comp_apply, cliffordOuter_ι_ι, sub_self, smul_zero]
  have hgrad : ∀ z ∈ B, coordGradient p z =
      (-2 * (‖(𝔢).symm z - w₀‖ ^ 2) ^ (-(m : ℝ) / 2)) • z +
        (-(m : ℝ) * (1 - ‖(𝔢).symm z‖ ^ 2) * (‖(𝔢).symm z - w₀‖ ^ 2) ^ (-(m : ℝ) / 2 - 1)) •
          (z - y) := fun z hz => by
    rw [coordGradient_comp_symm (hasFDerivAt_poissonKernelFun (m : ℝ) (hne z hz)), poissonKernelGrad,
      map_add, map_smul, map_smul, map_sub, ContinuousLinearEquiv.apply_symm_apply,
      ContinuousLinearEquiv.apply_symm_apply]
  set c : ℝ → ℝ := fun s => s ^ (m - 2) * ((m : ℝ) * (1 - ‖(𝔢).symm (s • x)‖ ^ 2) *
    (‖(𝔢).symm (s • x) - w₀‖ ^ 2) ^ (-(m : ℝ) / 2 - 1))
  have hpt : ∀ s ∈ uIcc (0 : ℝ) 1, Ψ (s ^ (m - 2) • coordGradient p (s • x)) = c s • O := by
    intro s hs
    rw [uIcc_of_le zero_le_one] at hs
    rw [hgrad _ (hstar x hx s hs)]
    simp only [Ψ.map_smul, Ψ.map_add, Ψ.map_sub, hΨx, smul_zero, zero_add, zero_sub, smul_neg]
    simp only [c, O, Ψ, LinearMap.comp_apply, smul_smul]
    rw [← neg_smul]
    congr 1
    ring
  -- the coefficients agree
  have hcoef : ∫ s in (0 : ℝ)..1, c s = (m : ℝ) * ∫ s in (0 : ℝ)..1,
      (1 - euclideanNormSq x * s ^ 2) / euclideanNorm (s • x - y) ^ (m + 2) * s ^ (m - 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    have h1 : ‖(𝔢).symm (s • x)‖ ^ 2 = s ^ 2 * euclideanNormSq x := by
      rw [norm_sq_euclideanSpaceEquiv_symm, hsq]
    have h2 : ‖(𝔢).symm (s • x) - w₀‖ ^ 2 = euclideanNormSq (s • x - y) := by
      rw [← norm_sq_euclideanSpaceEquiv_symm, map_sub]
    have hq0 : 0 ≤ euclideanNormSq (s • x - y) :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have h3 : euclideanNorm (s • x - y) ^ (m + 2) =
        euclideanNormSq (s • x - y) ^ (((m : ℝ) + 2) / 2) := by
      rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq0]
      push_cast; ring_nf
    have h4 : euclideanNormSq (s • x - y) ^ (-(m : ℝ) / 2 - 1) =
        (euclideanNormSq (s • x - y) ^ (((m : ℝ) + 2) / 2))⁻¹ := by
      rw [← Real.rpow_neg hq0]; ring_nf
    simp only [c]
    rw [h1, h2, h4, h3]
    ring
  -- the integral passes through `Ψ`
  have hcont : ContinuousOn (fun s : ℝ => s ^ (m - 2) • coordGradient p (s • x)) (uIcc 0 1) :=
    (continuousOn_id.pow _).smul (((contDiffOn_coordGradient hB hp).continuousOn).comp
      (by fun_prop) fun s hs => hstar x hx s (by rwa [uIcc_of_le zero_le_one] at hs))
  set Lc := LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ Ψ)
  apply (𝔈).injective
  change Lc (radialConjugateField m (coordGradient p) x) = 𝔈 (ballConjPoisson x y)
  rw [radialConjugateField, ← Lc.intervalIntegral_comp_comm hcont.intervalIntegrable,
    intervalIntegral.integral_congr (g := fun s => c s • 𝔈 O) fun s hs => by
      show 𝔈 (Ψ (s ^ (m - 2) • coordGradient p (s • x))) = c s • 𝔈 O
      rw [hpt s hs, map_smul],
    intervalIntegral.integral_smul_const, hcoef, ballConjPoisson, map_smul]


/-- **[BVA93, §4], p. 8**: `Q_m` is a conjugate Poisson kernel: for `|y| = 1`,
`x ↦ P_m(x, y) + Q_m(x, y)` is monogenic in the unit ball, `m ≥ 2`.  `Q_m` is the radial conjugate
`x ∧ ∫₀¹ s^{m−2} ∇ₓP_m(sx, y) ds` of the harmonic `P_m(·, y)`
(`smoothMonogenicOnNhd_add_radialConjugate`). -/
theorem smoothMonogenicOnNhd_poisson_add_ballConjPoisson (hm : 2 ≤ m) {y : EuclideanPoint m}
    (hy : euclideanNormSq y = 1) :
    SmoothMonogenicOnNhd
      (fun x => 𝔞 ((1 - euclideanNormSq x) / euclideanNorm (x - y) ^ m) + ballConjPoisson x y)
      {x | euclideanNormSq x < 1} := by
  set B : Set (EuclideanPoint m) := {x | euclideanNormSq x < 1}
  set w₀ := (𝔢).symm y
  have hw₀ : ‖w₀‖ = 1 := by
    have h := (norm_sq_euclideanSpaceEquiv_symm y).symm
    rw [hy] at h
    nlinarith [norm_nonneg w₀]
  have hB : IsOpen B := isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
  have hsq : ∀ (s : ℝ) (x : EuclideanPoint m), euclideanNormSq (s • x) = s ^ 2 * euclideanNormSq x :=
    fun s x => by simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have hstar : ∀ x ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, s • x ∈ B := fun x hx s hs => by
    show euclideanNormSq (s • x) < 1
    have hx' : euclideanNormSq x < 1 := hx
    have h0 : 0 ≤ euclideanNormSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    rw [hsq]
    have hs2 : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
    nlinarith [mul_le_mul_of_nonneg_right hs2 h0]
  have hne : ∀ z ∈ B, (𝔢).symm z ≠ w₀ := fun z hz h => by
    have : z = y := (𝔢).symm.injective h
    have hz' : euclideanNormSq z < 1 := hz
    rw [this, hy] at hz'
    exact lt_irrefl _ hz'
  set p : EuclideanPoint m → ℝ := fun z => poissonKernelFun (m : ℝ) w₀ ((𝔢).symm z)
  have hp : ContDiffOn ℝ ∞ p B :=
    (contDiffOn_poissonKernelFun (m : ℝ) w₀).comp (𝔢).symm.contDiff.contDiffOn fun z hz => hne z hz
  have hfin : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℕ) : ℝ) = m := by simp
  have hΔ : ∀ z ∈ B, smoothLaplacian (fun y => 𝔞 (p y)) z = 0 := by
    intro z hz
    have hq : ContDiffAt ℝ 2 (poissonKernelFun (m : ℝ) w₀) ((𝔢).symm z) :=
      ((contDiffOn_poissonKernelFun (m : ℝ) w₀).contDiffAt (isOpen_ne.mem_nhds (hne z hz))).of_le
        (by simp)
    rw [smoothLaplacian_algebraMap_comp_symm hq]
    have h := laplacian_poissonKernelFun_eq_zero hw₀ (hne z hz)
    rw [hfin] at h
    rw [h, map_zero]
  have hmono := smoothMonogenicOnNhd_add_radialConjugate hm hB hstar hp hΔ
  refine (smoothMonogenicOnNhd_congr hB fun x hx => ?_).1 hmono
  have hx' : euclideanNormSq x < 1 := hx
  simp only [p]
  rw [← poisson_eq_poissonKernelFun]
  congr 1
  rw [← cliffordOuter_radialConjugateField_poisson hy hx]
  congr 4
  exact funext fun z => (poisson_eq_poissonKernelFun y z).symm
end Monogenic

end CliffordAnalysis
