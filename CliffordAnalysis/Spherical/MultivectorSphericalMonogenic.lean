/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalHarmonicPrincipalValue
public import CliffordAnalysis.Euclidean.BivectorLie
public import CliffordAnalysis.Smooth.MultivectorDirac

/-!
# Multivector spherical monogenics, their spherical means and the distribution `W_{λ,p}`

[BDKD05]. Let `P_p = ∑ₖ Pₖbₖ` be homogeneous of degree `p`, left and right monogenic
(`IsCliffordMonogenicHomogeneous`), with `s`-vector constants `bₖ ∈ C^s`, so that `P_p` is
`s`-vector valued; for an `s`-vector `a`, `∑ᵢ eᵢ a eᵢ = (−1)^{s+1}(m − 2s)a`
(`sum_gen_mul_mul_gen_of_mem_euclideanGrade`), the constant `c` of the library's results on
`IsCliffordMonogenicHomogeneous`. Here:

* `smoothPartial_mem_euclideanGrade`, `smoothDiracInner`, `smoothDiracOuter`,
  `smoothDiracInner_add_smoothDiracOuter` — `∂F = ∂ • F + ∂ ∧ F`, `∂^∓F = [∂F]_{s∓1}` for an
  `s`-vector valued `F` [BDKD05, §3] (in `Smooth/MultivectorDirac.lean`);
* `IsCliffordMonogenicHomogeneous.smoothDirac_vectorInner_position`, `…_vectorOuter_position`,
  `smoothDirac_inner_outer_vectorInner_position`, `…_vectorOuter_position` —
  **[BDKD05, Proposition 3.10]**:
  `∂^−(x • P_p) = 0`, `∂^+(x • P_p) = −(p + s)P_p`, `∂^−(x ∧ P_p) = −(p − s + m)P_p`,
  `∂^+(x ∧ P_p) = 0`; `position_mul_add_neg_one_pow_mul_position` and
  `mul_ι_eq_vectorInner_add_vectorOuter` — `xP_p ± (−1)^sP_px = 2x ∧ P_p`, `2x • P_p` and
  `P_px = (−1)^{s−1}x • P_p + (−1)^s x ∧ P_p`, the relations behind its proof and
  [BDKD05, Corollary 3.11];
* `cliffordLaplaceBeltrami`, `cliffordLaplaceBeltrami_of_homogeneous` — `Δ* = r²Δ − E² − (m − 2)E`
  on Clifford-valued functions (`Δ = −∂²`), `Δ*F = r²ΔF − d(d + m − 2)F` for `F` homogeneous of
  degree `d`; with it the four Laplace–Beltrami formulas of [BDKD05, Proposition 3.8];
* `IsCliffordMonogenicHomogeneous.smoothDirac_sphere`, `.smoothRightDirac_sphere` —
  `∂P_p(ω) = −(p/r)ωP_p(ω)` and `P_p(ω)∂ = −(p/r)P_p(ω)ω` [BDKD05, Proposition 3.8];
* `mul_sum_sphereIntegralRadial_coordDeriv_smul`, … — **[BDKD05, Proposition 5.2]** for a
  Clifford-valued `f = ∑ₐ fₐcₐ`, from the scalar [BDS04, Proposition 3.1];
* `mul_sandwichMean_dirac_left`, `mul_sandwichMean_dirac_right` — **[BDKD05, Proposition 5.7]**:
  `rΣ²_p[∂φ] = (−r∂_r + 2p − p_e + 1)Σ¹_p[φ] + cΣ³_p[φ]` and
  `rΣ²_p[φ∂] = (−r∂_r + 2p − p_e + 1)Σ³_p[φ] + cΣ¹_p[φ]`, from the flux identity and
  `∂(xP_px) = −(m + 2p + 2)P_px − cxP_p`, `(xP_px)∂ = −(m + 2p + 2)xP_p − cP_px`;
* `leftDirac_cliffordSphericalW`, `rightDirac_cliffordSphericalW` — **`∂W_{λ,p} =
  −(λ + m + 2p)V_{λ−1,p} − cU_{λ−1,p}` and `W_{λ,p}∂ = −(λ + m + 2p)U_{λ−1,p} − cV_{λ−1,p}`**
  for every real `λ`, minus the pole term; `dirac_cliffordSphericalW_of_ne`,
  `dirac_cliffordSphericalW_at_odd` — **[BDKD05, Propositions 9.1–9.3]**: no pole term unless
  `λ + m − 1 + p_e = −2l − 1`, and there the term `−a_m/((2K + 1)! C(K + 1)) ∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) bₖeⱼ`,
  `K = ⌊p/2⌋ + l`, the opposite of the printed sign;
* `not_forall_sphericalDiracOmega_mul_position_printed`,
  `not_forall_rightDirac_cliffordSphericalU_printed`, `…_at_even_printed`, `…_at_odd_printed`,
  `not_forall_leftDirac_cliffordSphericalW_at_odd_printed` — the printed forms of
  [BDKD05, Propositions 3.8, 8.2, 8.3, 9.3 (ii)] fail, at `m = 3` for `P = (x₀, −x₁, 0)`
  (`gradientSaddleSpace`), as a vector or with the bivector constants `e_Neₖ`
  (`pseudoscalarGenerator`), against the test functions `saddleTestFunctionOdd`,
  `saddleTestFunctionEven`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝐞" => euclideanCliffordGenerator
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## `s`-vectors -/

/-- The reversion on an `s`-vector is `(−1)^{s(s−1)/2}`. -/
theorem reverse_eq_neg_one_pow_smul_of_mem_euclideanGrade {s : ℕ}
    {a : EuclideanCliffordAlgebra m} (ha : a ∈ euclideanGrade m s) :
    CliffordAlgebra.reverse a = ((-1 : ℝ) ^ (s * (s - 1) / 2)) • a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial, reverse_euclideanCliffordMonomial,
      show A.card = s from hA]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

/-- `∂^∓(cF) = c∂^∓F`. -/
theorem smoothDiracInner_smul {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) (c : ℝ) :
    smoothDiracInner (fun y => c • F y) x = c • smoothDiracInner F x ∧
      smoothDiracOuter (fun y => c • F y) x = c • smoothDiracOuter F x := by
  have h : ∀ j, smoothPartial j (fun y => c • F y) x = c • smoothPartial j F x := fun j => by
    have := smoothPartial_smul_add_smul_apply j hF hF c 0
    simpa using this
  simp only [smoothDiracInner, smoothDiracOuter, h, vectorInner_smul, vectorOuter_smul,
    Finset.smul_sum]
  exact ⟨trivial, trivial⟩

/-! ## [BDKD05, Proposition 3.10] -/

namespace IsCliffordMonogenicHomogeneous

variable {p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

omit hP in
/-- `(−1)^s(−1)^{s+1} = −1`. -/
theorem neg_one_pow_mul_neg_one_pow_succ (s : ℕ) : (-1 : ℝ) ^ s * (-1) ^ (s + 1) = -1 := by
  rw [← pow_add, show s + (s + 1) = 2 * s + 1 by ring, pow_succ, pow_mul]; simp

/-- **`∂(x • P_p) = −(p + s)P_p`** [BDKD05, p. 9]: `x • P_p = ½(xP_p − (−1)^sP_px)`. -/
theorem smoothDirac_vectorInner_position (hb : ∀ k, b k ∈ euclideanGrade m s)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => vectorInner y (∑ k, P k y • b k)) x =
      (-((p : ℝ) + s)) • ∑ k, P k x • b k := by
  have hfun : (fun y => vectorInner y (∑ k, P k y • b k)) = fun y =>
      (2⁻¹ : ℝ) • (ιₘ y * ∑ k, P k y • b k) +
        (-(2⁻¹ : ℝ) * (-1) ^ s) • ((∑ k, P k y • b k) * ιₘ y) :=
    funext fun y => vectorInner_eq_of_mem_euclideanGrade y (sum_smul_mem_euclideanGrade hb _)
  rw [hfun, smoothDirac_smul_add_smul_apply (hP.differentiableAt_position_mul x)
    (hP.differentiableAt_mul_position x), hP.smoothDirac_position_mul_vector x,
    hP.smoothDirac_mul_position (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  linear_combination (-(2⁻¹ : ℝ) * ((m : ℝ) - 2 * s)) * neg_one_pow_mul_neg_one_pow_succ s

/-- **`∂(x ∧ P_p) = −(p − s + m)P_p`** [BDKD05, p. 9]: `x ∧ P_p = ½(xP_p + (−1)^sP_px)`. -/
theorem smoothDirac_vectorOuter_position (hb : ∀ k, b k ∈ euclideanGrade m s)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => vectorOuter y (∑ k, P k y • b k)) x =
      (-((p : ℝ) - s + m)) • ∑ k, P k x • b k := by
  have hfun : (fun y => vectorOuter y (∑ k, P k y • b k)) = fun y =>
      (2⁻¹ : ℝ) • (ιₘ y * ∑ k, P k y • b k) +
        ((2⁻¹ : ℝ) * (-1) ^ s) • ((∑ k, P k y • b k) * ιₘ y) :=
    funext fun y => vectorOuter_eq_of_mem_euclideanGrade y (sum_smul_mem_euclideanGrade hb _)
  rw [hfun, smoothDirac_smul_add_smul_apply (hP.differentiableAt_position_mul x)
    (hP.differentiableAt_mul_position x), hP.smoothDirac_position_mul_vector x,
    hP.smoothDirac_mul_position (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade (hb k)) x,
    smul_smul, smul_smul, ← add_smul]
  congr 1
  linear_combination ((2⁻¹ : ℝ) * ((m : ℝ) - 2 * s)) * neg_one_pow_mul_neg_one_pow_succ s

omit hP in
/-- The `(s − 1)`-vector `x • P_p`, coordinatewise: `∑ᵢₖ xᵢPₖ eᵢ · bₖ`. -/
theorem vectorInner_position_eq_sum (y : EuclideanPoint m) :
    vectorInner y (∑ k, P k y • b k) =
      ∑ ik : Fin m × ι, (y ik.1 * P ik.2 y) • vectorInner (standardBasisVector ik.1) (b ik.2) := by
  rw [vectorInner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vectorInner, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, ← Finset.sum_sub_distrib, ← smul_sub, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun k _ => by congr 1; ring

omit hP in
/-- The `(s + 1)`-vector `x ∧ P_p`, coordinatewise. -/
theorem vectorOuter_position_eq_sum (y : EuclideanPoint m) :
    vectorOuter y (∑ k, P k y • b k) =
      ∑ ik : Fin m × ι, (y ik.1 * P ik.2 y) • vectorOuter (standardBasisVector ik.1) (b ik.2) := by
  rw [vectorOuter_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vectorOuter, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, ← Finset.sum_add_distrib, ← smul_add, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun k _ => by congr 1; ring

theorem differentiableAt_vectorInner_position (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => vectorInner y (∑ k, P k y • b k)) x := by
  simp only [vectorInner_position_eq_sum]
  exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun ik =>
    (differentiableAt_apply ik.1 x).mul (hP.differentiable ik.2 x)

theorem differentiableAt_vectorOuter_position (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates fun y => vectorOuter y (∑ k, P k y • b k)) x := by
  simp only [vectorOuter_position_eq_sum]
  exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun ik =>
    (differentiableAt_apply ik.1 x).mul (hP.differentiable ik.2 x)

/-- **[BDKD05, Proposition 3.10 (i), (ii)]**: `∂^−(x • P_p) = 0` and `∂^+(x • P_p) = −(p + s)P_p`,
`s ≥ 1`. -/
theorem smoothDirac_inner_outer_vectorInner_position (hs : 1 ≤ s)
    (hb : ∀ k, b k ∈ euclideanGrade m s) (x : EuclideanPoint m) :
    smoothDiracInner (fun y => vectorInner y (∑ k, P k y • b k)) x = 0 ∧
      smoothDiracOuter (fun y => vectorInner y (∑ k, P k y • b k)) x =
        (-((p : ℝ) + s)) • ∑ k, P k x • b k := by
  have hG : ∀ y, vectorInner y (∑ k, P k y • b k) ∈ euclideanGrade m (s - 1) := fun y =>
    vectorInner_mem_euclideanGrade y (sum_smul_mem_euclideanGrade hb _)
  have hin := smoothDiracInner_mem_euclideanGrade hG x
  have hout := smoothDiracOuter_mem_euclideanGrade hG x
  rw [Nat.sub_add_cancel hs] at hout
  have hsum := smoothDiracInner_add_smoothDiracOuter
    (fun y => vectorInner y (∑ k, P k y • b k)) x
  rw [hP.smoothDirac_vectorInner_position hb x] at hsum
  have h0 : smoothDiracInner (fun y => vectorInner y (∑ k, P k y • b k)) x = 0 := by
    refine eq_zero_of_mem_euclideanGrade_of_mem (p := s - 1 - 1) (q := s) (by omega) hin ?_
    rw [eq_sub_of_add_eq hsum]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (sum_smul_mem_euclideanGrade hb _)) hout
  refine ⟨h0, ?_⟩
  rw [h0, zero_add] at hsum
  exact hsum

/-- **[BDKD05, Proposition 3.10 (iii), (iv)]**: `∂^−(x ∧ P_p) = −(p − s + m)P_p` and
`∂^+(x ∧ P_p) = 0`. -/
theorem smoothDirac_inner_outer_vectorOuter_position (hb : ∀ k, b k ∈ euclideanGrade m s)
    (x : EuclideanPoint m) :
    smoothDiracInner (fun y => vectorOuter y (∑ k, P k y • b k)) x =
        (-((p : ℝ) - s + m)) • ∑ k, P k x • b k ∧
      smoothDiracOuter (fun y => vectorOuter y (∑ k, P k y • b k)) x = 0 := by
  have hG : ∀ y, vectorOuter y (∑ k, P k y • b k) ∈ euclideanGrade m (s + 1) := fun y =>
    vectorOuter_mem_euclideanGrade y (sum_smul_mem_euclideanGrade hb _)
  have hin := smoothDiracInner_mem_euclideanGrade hG x
  have hout := smoothDiracOuter_mem_euclideanGrade hG x
  rw [Nat.add_sub_cancel] at hin
  have hsum := smoothDiracInner_add_smoothDiracOuter
    (fun y => vectorOuter y (∑ k, P k y • b k)) x
  rw [hP.smoothDirac_vectorOuter_position hb x] at hsum
  have h0 : smoothDiracOuter (fun y => vectorOuter y (∑ k, P k y • b k)) x = 0 := by
    refine eq_zero_of_mem_euclideanGrade_of_mem (p := s + 1 + 1) (q := s) (by omega) hout ?_
    rw [eq_sub_of_add_eq' hsum]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (sum_smul_mem_euclideanGrade hb _)) hin
  refine ⟨?_, h0⟩
  rw [h0, add_zero] at hsum
  exact hsum

omit hP in
/-- **`xP_p + (−1)^sP_px = 2x ∧ P_p` and `xP_p + (−1)^{s+1}P_px = 2x • P_p`** [BDKD05,
Corollary 3.11 (iii), (iv)]. -/
theorem position_mul_add_neg_one_pow_mul_position (hb : ∀ k, b k ∈ euclideanGrade m s)
    (y : EuclideanPoint m) :
    ιₘ y * (∑ k, P k y • b k) + ((-1 : ℝ) ^ s) • ((∑ k, P k y • b k) * ιₘ y) =
        (2 : ℝ) • vectorOuter y (∑ k, P k y • b k) ∧
      ιₘ y * (∑ k, P k y • b k) + ((-1 : ℝ) ^ (s + 1)) • ((∑ k, P k y • b k) * ιₘ y) =
        (2 : ℝ) • vectorInner y (∑ k, P k y • b k) := by
  rw [vectorOuter_eq_of_mem_euclideanGrade y (sum_smul_mem_euclideanGrade hb _),
    vectorInner_eq_of_mem_euclideanGrade y (sum_smul_mem_euclideanGrade hb _), pow_succ]
  constructor <;> module

end IsCliffordMonogenicHomogeneous

/-! ## The Laplace–Beltrami operator on Clifford-valued functions -/

/-- **`Δ* = r²Δ − E² − (m − 2)E`** on Clifford-valued functions, `Δ = −∂²`: the reading of
`Δ = ∂_r² + ((m − 1)/r)∂_r + Δ*/r²` [BDS04, §2], applied at a point of the unit sphere to a
homogeneous extension of a function on the sphere. -/
def cliffordLaplaceBeltrami (F : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  euclideanNorm x ^ 2 • (-smoothDirac (smoothDirac F) x) - smoothEuler (smoothEuler F) x -
    ((m : ℝ) - 2) • smoothEuler F x

/-- **`Δ*F = r²ΔF − d(d + m − 2)F`** for `F` homogeneous of degree `d`. -/
theorem cliffordLaplaceBeltrami_of_homogeneous {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {d : ℝ} (hF : ∀ y, DifferentiableAt ℝ (cliffordCoordinates F) y)
    (hhom : ∀ y (t : ℝ), 0 < t → F (t • y) = t ^ d • F y) (x : EuclideanPoint m) :
    cliffordLaplaceBeltrami F x =
      euclideanNorm x ^ 2 • (-smoothDirac (smoothDirac F) x) - (d * (d + m - 2)) • F x := by
  have hE : smoothEuler F = fun y => d • F y :=
    funext fun y => smoothEuler_eq_smul_of_homogeneous (hhom y) (hF y)
  have hEE : smoothEuler (fun y => d • F y) x = d • smoothEuler F x := by
    simp only [smoothEuler]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := smoothPartial_smul_add_smul_apply i (hF x) (hF x) d 0
    simp only [zero_smul, add_zero] at this
    rw [this, smul_comm]
  rw [cliffordLaplaceBeltrami, hE, hEE, hE, smul_smul]
  module

/-! ## `∂P_p(ω)`, `P_p(ω)∂` and `Δ*` on the spherical monogenics: [BDKD05, Proposition 3.8] -/

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- `P_p(y/|y|) = (|y|²)^{−p/2}P_p(y)`. -/
theorem sphere_eq_rpow_smul (y : EuclideanPoint m) :
    ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k =
      euclideanNormSq y ^ (-(p : ℝ) / 2) • ∑ k, P k y • b k := by
  rcases eq_or_ne y 0 with rfl | hy
  · rcases Nat.eq_zero_or_pos p with hp | hp
    · subst hp; simp
    · have h0 : ∀ k, P k 0 = 0 := fun k => by
        have := hP.homogeneous k 0 0
        rwa [zero_smul, zero_pow hp.ne', zero_mul] at this
      simp [h0]
  · have hρ : 0 < euclideanNormSq y :=
      lt_of_le_of_ne (euclideanNormSq_nonneg y) (Ne.symm (euclideanNormSq_ne_zero hy))
    simp only [hP.homogeneous, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, Real.inv_rpow (by positivity),
      ← Real.rpow_mul hρ.le, ← Real.rpow_neg hρ.le]
    congr 1
    ring_nf

/-- **`∂P_p(ω) = −(p/r)ωP_p(ω)`** at `x = rω ≠ 0` [BDKD05, Proposition 3.8]. -/
theorem smoothDirac_sphere {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothDirac (fun y => ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k) x =
      (-(p : ℝ) / euclideanNorm x) • (ιₘ ((euclideanNorm x)⁻¹ • x) *
        ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  have hr : 0 < euclideanNorm x := Real.sqrt_pos.2 hρ
  rw [show (fun y => ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k) =
      fun y => euclideanNormSq y ^ (-(p : ℝ) / 2) • ∑ k, P k y • b k from
      funext hP.sphere_eq_rpow_smul,
    smoothDirac_rpow_smul_apply hx (hP.differentiableAt_vector x), congrFun hP.left x,
    Pi.zero_apply, smul_zero, add_zero, hP.sphere_eq_rpow_smul, map_smul, smul_mul_smul_comm,
    smul_smul]
  congr 1
  have hsq : euclideanNormSq x = euclideanNorm x ^ 2 := by
    rw [euclideanNorm, Real.sq_sqrt (euclideanNormSq_nonneg x)]
  rw [Real.rpow_sub_one hρ.ne', hsq]
  field_simp

/-- **`P_p(ω)∂ = −(p/r)P_p(ω)ω`** at `x = rω ≠ 0` [BDKD05, Proposition 3.8]. -/
theorem smoothRightDirac_sphere {x : EuclideanPoint m} (hx : x ≠ 0) :
    smoothRightDirac (fun y => ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k) x =
      (-(p : ℝ) / euclideanNorm x) • ((∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k) *
        ιₘ ((euclideanNorm x)⁻¹ • x)) := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  have hr : 0 < euclideanNorm x := Real.sqrt_pos.2 hρ
  rw [show (fun y => ∑ k, P k ((euclideanNorm y)⁻¹ • y) • b k) =
      fun y => euclideanNormSq y ^ (-(p : ℝ) / 2) • ∑ k, P k y • b k from
      funext hP.sphere_eq_rpow_smul,
    smoothRightDirac_rpow_smul_apply hx (hP.differentiableAt_vector x), congrFun hP.right x,
    Pi.zero_apply, smul_zero, add_zero, hP.sphere_eq_rpow_smul, map_smul, smul_mul_smul_comm,
    smul_smul]
  congr 1
  have hsq : euclideanNormSq x = euclideanNorm x ^ 2 := by
    rw [euclideanNorm, Real.sq_sqrt (euclideanNormSq_nonneg x)]
  rw [Real.rpow_sub_one hρ.ne', hsq]
  field_simp

/-- **`Δ*P_p = −p(p + m − 2)P_p`, `Δ*(ωP_p) = −(p + 1)(m + p − 1)ωP_p`,
`Δ*(P_pω) = −(p + 1)(m + p − 1)P_pω` and `Δ*(ωP_pω) = 2cP_p − (m + p)(p + 2)ωP_pω`** on the unit
sphere, where `∑ᵢ eᵢbₖeᵢ = cbₖ` [BDKD05, Proposition 3.8]: `Δ*` on the homogeneous extensions
`P_p`, `xP_p`, `P_px`, `xP_px` of degrees `p`, `p + 1`, `p + 1`, `p + 2`. -/
theorem cliffordLaplaceBeltrami_sphere {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    {x : EuclideanPoint m} (hx : euclideanNorm x = 1) :
    cliffordLaplaceBeltrami (fun y => ∑ k, P k y • b k) x =
        (-((p : ℝ) * (p + m - 2))) • ∑ k, P k x • b k ∧
      cliffordLaplaceBeltrami (fun y => ιₘ y * ∑ k, P k y • b k) x =
        (-((p + 1 : ℝ) * (m + p - 1))) • (ιₘ x * ∑ k, P k x • b k) ∧
      cliffordLaplaceBeltrami (fun y => (∑ k, P k y • b k) * ιₘ y) x =
        (-((p + 1 : ℝ) * (m + p - 1))) • ((∑ k, P k x • b k) * ιₘ x) ∧
      cliffordLaplaceBeltrami (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) x =
        (2 * c) • ∑ k, P k x • b k -
          (((m : ℝ) + p) * (p + 2)) • (ιₘ x * (∑ k, P k x • b k) * ιₘ x) := by
  obtain ⟨h0, h1, h2⟩ := hP.neg_smoothDirac_smoothDirac_eq_zero hc x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cliffordLaplaceBeltrami_of_homogeneous hP.differentiableAt_vector
      (fun y t ht => hP.vector_homogeneous y t ht), h0, hx]
    simp only [smul_zero, zero_sub, ← neg_smul]
  · rw [cliffordLaplaceBeltrami_of_homogeneous hP.differentiableAt_position_mul
      (fun y t ht => hP.position_mul_homogeneous y t ht), h1, hx]
    simp only [smul_zero, zero_sub, ← neg_smul]
    congr 1; ring
  · rw [cliffordLaplaceBeltrami_of_homogeneous hP.differentiableAt_mul_position
      (fun y t ht => hP.mul_position_homogeneous y t ht), h2, hx]
    simp only [smul_zero, zero_sub, ← neg_smul]
    congr 1; ring
  · rw [cliffordLaplaceBeltrami_of_homogeneous hP.differentiableAt_position_mul_mul_position
      (fun y t ht => hP.position_mul_mul_position_homogeneous y t ht),
      hP.neg_smoothDirac_smoothDirac_position_mul_mul_position hc x, hx, one_pow, one_smul]
    congr 2; ring

end IsCliffordMonogenicHomogeneous

/-! ## `xP_px` in coordinates -/

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

omit hP in
theorem position_mul_mul_position_eq_sum (y : EuclideanPoint m) :
    ιₘ y * (∑ k, P k y • b k) * ιₘ y =
      ∑ i, ∑ k, ∑ l, (y i * P k y * y l) • (𝐞 i * b k * 𝐞 l) := by
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  rw [ι_eq_sum_smul_generator]
  simp only [hgen, Finset.mul_sum, Finset.sum_mul, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  rw [Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  rw [Finset.sum_comm]

theorem smoothPartial_position_mul_mul_position (j : Fin m) (x : EuclideanPoint m) :
    smoothPartial j (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) x =
      ∑ i, ∑ k, ∑ l, coordDeriv j (fun y => y i * P k y * y l) x • (𝐞 i * b k * 𝐞 l) := by
  have hfun : (fun y => ιₘ y * (∑ k, P k y • b k) * ιₘ y) = fun y =>
      ∑ a : Fin m × ι × Fin m, (y a.1 * P a.2.1 y * y a.2.2) • (𝐞 a.1 * b a.2.1 * 𝐞 a.2.2) := by
    funext y
    rw [position_mul_mul_position_eq_sum, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
  rw [hfun, smoothPartial_sum_smul_apply j x _ _ _ fun a => hasDerivAt_update_coordDeriv
    ((hP.contDiff_sandwich a.1 a.2.1 a.2.2).differentiable (by simp)) x j]
  simp only [Fintype.sum_prod_type]


omit hP in
/-- `−a(F x)x − c xF(x)` in coordinates. -/
theorem smul_mul_position_sub_smul_position_mul_eq_sum (a c : ℝ) (x : EuclideanPoint m) :
    a • ((∑ k, P k x • b k) * ιₘ x) - c • (ιₘ x * ∑ k, P k x • b k) =
      ∑ i, ∑ k, (x i * P k x) • (a • (b k * 𝐞 i) - c • (𝐞 i * b k)) := by
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  rw [ι_eq_sum_smul_generator]
  simp only [hgen, Finset.mul_sum, Finset.sum_mul, smul_mul_smul_comm, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun k i => c • ((x i * P k x) • (𝐞 i * b k))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (P k x)]
  module

/-- `∂(xP_px) = −(m + 2p + 2)P_px − cxP_p` in coordinates:
`∑ⱼᵢₖₗ ∂ⱼ(xᵢPₖxₗ) eⱼeᵢbₖeₗ = ∑ᵢₖ xᵢPₖ (−(m + 2p + 2)bₖeᵢ − ceᵢbₖ)`. -/
theorem dirac_sandwich_coord {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    ∑ j, ∑ i, ∑ k, ∑ l, coordDeriv j (fun y => y i * P k y * y l) x •
        (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      ∑ i, ∑ k, (x i * P k x) • (-((m : ℝ) + 2 * p + 2) • (b k * 𝐞 i) - c • (𝐞 i * b k)) := by
  rw [← smul_mul_position_sub_smul_position_mul_eq_sum,
    ← hP.smoothDirac_position_mul_mul_position hc x]
  simp only [smoothDirac, smul_eq_mul]
  simp_rw [hP.smoothPartial_position_mul_mul_position]
  simp only [Finset.mul_sum, mul_smul_comm]
  rfl

/-- `(xP_px)∂ = −(m + 2p + 2)xP_p − cP_px` in coordinates:
`∑ⱼᵢₖₗ ∂ⱼ(xᵢPₖxₗ) eᵢbₖeₗeⱼ = ∑ᵢₖ xᵢPₖ (−(m + 2p + 2)eᵢbₖ − cbₖeᵢ)`. -/
theorem rightDirac_sandwich_coord {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    ∑ j, ∑ i, ∑ k, ∑ l, coordDeriv j (fun y => y i * P k y * y l) x •
        (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      ∑ i, ∑ k, (x i * P k x) • (-((m : ℝ) + 2 * p + 2) • (𝐞 i * b k) - c • (b k * 𝐞 i)) := by
  have h := hP.smoothRightDirac_position_mul_mul_position hc x
  have e : -((m : ℝ) + 2 * p + 2) • (ιₘ x * ∑ k, P k x • b k) - c • ((∑ k, P k x • b k) * ιₘ x) =
      ∑ i, ∑ k, (x i * P k x) • (-((m : ℝ) + 2 * p + 2) • (𝐞 i * b k) - c • (b k * 𝐞 i)) := by
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Finset.mul_sum, Finset.sum_mul, smul_mul_smul_comm, Finset.smul_sum]
    rw [Finset.sum_comm (f := fun k i => -((m : ℝ) + 2 * p + 2) • ((x i * P k x) • (𝐞 i * b k))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_comm (P k x)]
    module
  rw [← e, ← h]
  simp only [smoothRightDirac]
  simp_rw [hP.smoothPartial_position_mul_mul_position]
  simp only [Finset.sum_mul, smul_mul_assoc]
  rfl

end IsCliffordMonogenicHomogeneous

/-- `∑ⱼ vⱼ eⱼX = vX`. -/
theorem sum_smul_generator_mul_eq (v : EuclideanPoint m) (X : EuclideanCliffordAlgebra m) :
    ∑ j, v j • (𝐞 j * X) = ιₘ v * X := by
  rw [ι_eq_sum_smul_generator, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => (smul_mul_assoc _ _ _).symm

/-- `∑ⱼ vⱼ Xeⱼ = Xv`. -/
theorem sum_smul_mul_generator_eq (v : EuclideanPoint m) (X : EuclideanCliffordAlgebra m) :
    ∑ j, v j • (X * 𝐞 j) = X * ιₘ v := by
  rw [ι_eq_sum_smul_generator, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (mul_smul_comm _ _ _).symm

/-- **On the sphere `ω(ωPω) = −Pω`**, coordinatewise:
`∑ⱼᵢₖₗ ωⱼωᵢcₖωₗ eⱼeᵢbₖeₗ = −∑ₗₖ ωₗcₖ bₖeₗ`. -/
theorem sum_sandwich_left_sphere {ι : Type*} [Fintype ι] (u : unitSphere m) (c : ι → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) :
    ∑ j, ∑ i, ∑ k, ∑ l, ((euclideanSpaceEquiv m u) j * ((euclideanSpaceEquiv m u) i * c k *
        (euclideanSpaceEquiv m u) l)) • (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      ∑ l, ∑ k, ((euclideanSpaceEquiv m u) l * c k) • (-(b k * 𝐞 l)) := by
  set v := euclideanSpaceEquiv m u
  have hX := IsCliffordMonogenicHomogeneous.position_mul_mul_position_eq_sum
    (P := fun k (_ : EuclideanPoint m) => c k) (b := b) v
  have hsq : ιₘ v * ιₘ v = -1 := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, euclideanNorm_unitSphere]; simp
  calc ∑ j, ∑ i, ∑ k, ∑ l, (v j * (v i * c k * v l)) • (𝐞 j * (𝐞 i * b k * 𝐞 l))
      = ∑ j, v j • (𝐞 j * ∑ i, ∑ k, ∑ l, (v i * c k * v l) • (𝐞 i * b k * 𝐞 l)) := by
        simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
    _ = -((∑ k, c k • b k) * ιₘ v) := by
        rw [← hX, sum_smul_generator_mul_eq, ← mul_assoc, ← mul_assoc, hsq, neg_one_mul,
          neg_mul]
    _ = ∑ l, ∑ k, (v l * c k) • (-(b k * 𝐞 l)) := by
        rw [← sum_smul_mul_generator_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [smul_mul_assoc, smul_neg, smul_smul, mul_comm]

/-- **On the sphere `(ωPω)ω = −ωP`**, coordinatewise:
`∑ⱼᵢₖₗ ωⱼωᵢcₖωₗ eᵢbₖeₗeⱼ = −∑ᵢₖ ωᵢcₖ eᵢbₖ`. -/
theorem sum_sandwich_right_sphere {ι : Type*} [Fintype ι] (u : unitSphere m) (c : ι → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) :
    ∑ j, ∑ i, ∑ k, ∑ l, ((euclideanSpaceEquiv m u) j * ((euclideanSpaceEquiv m u) i * c k *
        (euclideanSpaceEquiv m u) l)) • (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      ∑ i, ∑ k, ((euclideanSpaceEquiv m u) i * c k) • (-(𝐞 i * b k)) := by
  set v := euclideanSpaceEquiv m u
  have hX := IsCliffordMonogenicHomogeneous.position_mul_mul_position_eq_sum
    (P := fun k (_ : EuclideanPoint m) => c k) (b := b) v
  have hsq : ιₘ v * ιₘ v = -1 := by
    rw [ι_mul_ι_self_eq_neg_sq_euclideanNorm, euclideanNorm_unitSphere]; simp
  calc ∑ j, ∑ i, ∑ k, ∑ l, (v j * (v i * c k * v l)) • (𝐞 i * b k * 𝐞 l * 𝐞 j)
      = ∑ j, v j • ((∑ i, ∑ k, ∑ l, (v i * c k * v l) • (𝐞 i * b k * 𝐞 l)) * 𝐞 j) := by
        simp only [Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul]
    _ = -(ιₘ v * ∑ k, c k • b k) := by
        rw [← hX, sum_smul_mul_generator_eq, mul_assoc, hsq, mul_neg_one]
    _ = ∑ i, ∑ k, (v i * c k) • (-(𝐞 i * b k)) := by
        rw [← sum_smul_generator_mul_eq, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_smul_comm, smul_neg, smul_smul]


/-! ## [BDKD05, Proposition 5.7] -/

section Means

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **[BDKD05, Proposition 5.7 (ii)]**, times `a_m`: for `r > 0`,
`r a_mΣ²_p[φ∂] = −r∂_r(a_mΣ³_p[φ]) + (2p − p_e + 1) a_mΣ³_p[φ] + c a_mΣ¹_p[φ]`, with
`a_mΣ²_p[φ∂] = rᵉ∫ ∂φ(rω) ωP_p(ω)ω dσ = ∑ⱼᵢₖₗ rᵉM_{xᵢPₖxₗ}[∂ⱼφ] eⱼeᵢbₖeₗ`, where
`∑ᵢ eᵢbₖeᵢ = cbₖ`; `2p − p_e = p + e`. -/
theorem mul_sandwichMean_dirac_left (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ) {r : ℝ}
    (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) •
        (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      -r • ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ t) r • (b k * 𝐞 i) +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ) + 1) • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) • (b k * 𝐞 i) +
        c • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) • (𝐞 i * b k) := by
  have hcont4 : ∀ a : Fin m × Fin m × ι × Fin m, Continuous
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2)) := fun a =>
    (continuous_apply _).mul (hP.contDiff_sandwich _ _ _).continuous
  have hsph : ∀ u : unitSphere m, ∑ a : Fin m × Fin m × ι × Fin m,
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
        (euclideanSpaceEquiv m u) • (𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2)) =
      ∑ a : Fin m × ι, (fun x : EuclideanPoint m => x a.1 * P a.2 x) (euclideanSpaceEquiv m u) •
        (-(b a.2 * 𝐞 a.1)) := fun u => by
    simp only [Fintype.sum_prod_type]
    exact sum_sandwich_left_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b
  have hG := sum_mean_smul_congr hφ.continuous (p % 2) r
    (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
    (fun a => 𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2)) (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(b a.2 * 𝐞 a.1)) hcont4
    (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
  have hG' := sum_deriv_mean_smul_congr hφ (p % 2) r
    (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
    (fun a => 𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2)) (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(b a.2 * 𝐞 a.1)) hcont4
    (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
  simp only [Fintype.sum_prod_type] at hG hG'
  have hH : ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x * x l)) φ r) •
        (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      ∑ i, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
        (-((m : ℝ) + 2 * p + 2) • (b k * 𝐞 i) - c • (𝐞 i * b k)) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun a : Fin m × Fin m × ι × Fin m => coordDeriv a.1 (fun x => x a.2.1 * P a.2.2.1 x *
        x a.2.2.2)) (fun a => 𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2))
      (fun a : Fin m × ι => fun x => x a.1 * P a.2 x)
      (fun a => -((m : ℝ) + 2 * p + 2) • (b a.2 * 𝐞 a.1) - c • (𝐞 a.1 * b a.2))
      (fun a => (contDiff_coordDeriv (hP.contDiff_sandwich _ _ _) _).continuous)
      (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.dirac_sandwich_coord hc _)
    simpa only [Fintype.sum_prod_type] using this
  have hpt : ∀ (j i : Fin m) (k : ι) (l : Fin m), r * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ t) r +
        (((p + 2 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) * (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) -
        r ^ (p % 2) *
          sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x * x l)) φ r :=
    fun j i k l => mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ
      (hP.contDiff_sandwich i k l) (hP.sandwich_homogeneous i k l) j (p % 2) hr
  have e1 : r • ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) •
        (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      r • (∑ j, ∑ i, ∑ k, ∑ l, deriv (fun t => t ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ t) r •
          (𝐞 j * (𝐞 i * b k * 𝐞 l))) +
      (((p + 2 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) • (∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) •
          (𝐞 j * (𝐞 i * b k * 𝐞 l))) -
      ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x * x l)) φ r) •
        (𝐞 j * (𝐞 i * b k * 𝐞 l)) := by
    simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [e1, hG, hG', hH]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast
  module

/-- **[BDKD05, Proposition 5.7 (i)]**, times `a_m`: for `r > 0`,
`r a_mΣ²_p[∂φ] = −r∂_r(a_mΣ¹_p[φ]) + (2p − p_e + 1) a_mΣ¹_p[φ] + c a_mΣ³_p[φ]`, with
`a_mΣ²_p[∂φ] = rᵉ∫ ωP_p(ω)ω ∂φ(rω) dσ = ∑ⱼᵢₖₗ rᵉM_{xᵢPₖxₗ}[∂ⱼφ] eᵢbₖeₗeⱼ`. -/
theorem mul_sandwichMean_dirac_right (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ) {r : ℝ}
    (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) •
        (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      -r • ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ t) r • (𝐞 i * b k) +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ) + 1) • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) • (𝐞 i * b k) +
        c • ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) • (b k * 𝐞 i) := by
  have hcont4 : ∀ a : Fin m × Fin m × ι × Fin m, Continuous
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2)) := fun a =>
    (continuous_apply _).mul (hP.contDiff_sandwich _ _ _).continuous
  have hsph : ∀ u : unitSphere m, ∑ a : Fin m × Fin m × ι × Fin m,
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
        (euclideanSpaceEquiv m u) • (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1) =
      ∑ a : Fin m × ι, (fun x : EuclideanPoint m => x a.1 * P a.2 x) (euclideanSpaceEquiv m u) •
        (-(𝐞 a.1 * b a.2)) := fun u => by
    simp only [Fintype.sum_prod_type]
    exact sum_sandwich_right_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b
  have hG := sum_mean_smul_congr hφ.continuous (p % 2) r
    (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
    (fun a => 𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1) (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(𝐞 a.1 * b a.2)) hcont4
    (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
  have hG' := sum_deriv_mean_smul_congr hφ (p % 2) r
    (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
    (fun a => 𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1) (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(𝐞 a.1 * b a.2)) hcont4
    (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
  simp only [Fintype.sum_prod_type] at hG hG'
  have hH : ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x * x l)) φ r) •
        (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      ∑ i, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
        (-((m : ℝ) + 2 * p + 2) • (𝐞 i * b k) - c • (b k * 𝐞 i)) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun a : Fin m × Fin m × ι × Fin m => coordDeriv a.1 (fun x => x a.2.1 * P a.2.2.1 x *
        x a.2.2.2)) (fun a => 𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1)
      (fun a : Fin m × ι => fun x => x a.1 * P a.2 x)
      (fun a => -((m : ℝ) + 2 * p + 2) • (𝐞 a.1 * b a.2) - c • (b a.2 * 𝐞 a.1))
      (fun a => (contDiff_coordDeriv (hP.contDiff_sandwich _ _ _) _).continuous)
      (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.rightDirac_sandwich_coord hc _)
    simpa only [Fintype.sum_prod_type] using this
  have hpt : ∀ (j i : Fin m) (k : ι) (l : Fin m), r * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ t) r +
        (((p + 2 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) * (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) -
        r ^ (p % 2) *
          sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x * x l)) φ r :=
    fun j i k l => mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ
      (hP.contDiff_sandwich i k l) (hP.sandwich_homogeneous i k l) j (p % 2) hr
  have e1 : r • ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x l) (coordDeriv j φ) r) •
        (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      r • (∑ j, ∑ i, ∑ k, ∑ l, deriv (fun t => t ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ t) r •
          (𝐞 i * b k * 𝐞 l * 𝐞 j)) +
      (((p + 2 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) • (∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) •
          (𝐞 i * b k * 𝐞 l * 𝐞 j)) -
      ∑ j, ∑ i, ∑ k, ∑ l, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x * x l)) φ r) •
        (𝐞 i * b k * 𝐞 l * 𝐞 j) := by
    simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [e1, hG, hG', hH]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  push_cast
  module

end Means


/-! ## The Dirac operator on `W_{λ,p}`: [BDKD05, Propositions 9.1–9.3] -/

section DiracW

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- `∂W_{λ,p}`, one coordinate quadruple at a time: for `ν = λ + m − 1 + p_e`, `ν + N > −1`,
`−⟨Fp r^ν, rᵉM_{xᵢPₖxₗ}[∂ⱼφ]⟩ = (λ − 2)⟨Fp r^{ν−1}, rᵉM_{xⱼxᵢPₖxₗ}[φ]⟩ +
⟨Fp r^{ν−1}, rᵉM_{∂ⱼ(xᵢPₖxₗ)}[φ]⟩ +` pole term. -/
theorem neg_weightedFinitePart_coordDeriv_sandwich (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (s : ℝ) {N : ℕ} (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) (j i : Fin m) (k : ι)
    (l : Fin m) :
    -weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
        (fun x => x i * P k x * x l) (coordDeriv j φ) =
      (s - 2) * weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun x => x j * (x i * P k x * x l)) φ +
        weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (coordDeriv j (fun x => x i * P k x * x l)) φ +
        finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) *
            sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) := by
  have h := neg_weightedFinitePart_coordDeriv hm hφ hcs (hP.contDiff_sandwich i k l)
    (hP.sandwich_homogeneous i k l) j (p % 2) hN
  have e1 : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) -
      (((p + 2 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) = s - 2 := by
    have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p; push_cast at this ⊢; linarith
  have e2 : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) - 1 = s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) := by
    ring
  rw [e1, e2] at h
  rw [h, finitePartPoleTerm]

/-- **`∂W_{λ,p} = −(λ + m + 2p)V_{λ−1,p} − cU_{λ−1,p}` minus the pole term**, for every real `λ`
[BDKD05, Propositions 9.1–9.3]: with `ν = λ + m − 1 + p_e`, `ν + N > −1` and `∑ᵢ eᵢbₖeᵢ = cbₖ`,
`⟨∂W_{λ,p}, φ⟩ = −(λ + m + 2p)⟨V_{λ−1,p}, φ⟩ − c⟨U_{λ−1,p}, φ⟩ − ∑ₗₖ cₗₖ bₖeₗ`, `cₗₖ` the pole term
of `rᵉM_{xₗPₖ}[φ]`. -/
theorem leftDirac_cliffordSphericalW (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    leftDiracFunctional (cliffordSphericalW m p P b s) φ =
      (-(s + m + 2 * p)) • cliffordSphericalV m p P b (s - 1) φ -
        c • cliffordSphericalU m p P b (s - 1) φ -
        ∑ i, ∑ k, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
          (b k * 𝐞 i) := by
  have hcont4 : ∀ a : Fin m × Fin m × ι × Fin m, Continuous
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2)) := fun a =>
    (continuous_apply _).mul (hP.contDiff_sandwich _ _ _).continuous
  have hsph : ∀ u : unitSphere m, ∑ a : Fin m × Fin m × ι × Fin m,
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
        (euclideanSpaceEquiv m u) • (𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2)) =
      ∑ a : Fin m × ι, (fun x : EuclideanPoint m => x a.1 * P a.2 x) (euclideanSpaceEquiv m u) •
        (-(b a.2 * 𝐞 a.1)) := fun u => by
    simp only [Fintype.sum_prod_type]
    exact sum_sandwich_left_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b
  have hS1 : ∀ ν', ∑ j, ∑ i, ∑ k, ∑ l, weightedFinitePart m (p % 2) ν'
      (fun x => x j * (x i * P k x * x l)) φ • (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      ∑ i, ∑ k, weightedFinitePart m (p % 2) ν' (fun x => x i * P k x) φ • (-(b k * 𝐞 i)) :=
    fun ν' => by
      have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
        (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
        (fun a => 𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2))
        (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(b a.2 * 𝐞 a.1)) hcont4
        (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
      simpa only [Fintype.sum_prod_type] using this
  have hS2 : ∀ ν', ∑ j, ∑ i, ∑ k, ∑ l, weightedFinitePart m (p % 2) ν'
      (coordDeriv j (fun x => x i * P k x * x l)) φ • (𝐞 j * (𝐞 i * b k * 𝐞 l)) =
      ∑ i, ∑ k, weightedFinitePart m (p % 2) ν' (fun x => x i * P k x) φ •
        (-((m : ℝ) + 2 * p + 2) • (b k * 𝐞 i) - c • (𝐞 i * b k)) := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun a : Fin m × Fin m × ι × Fin m => coordDeriv a.1 (fun x => x a.2.1 * P a.2.2.1 x *
        x a.2.2.2)) (fun a => 𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2))
      (fun a : Fin m × ι => fun x => x a.1 * P a.2 x)
      (fun a => -((m : ℝ) + 2 * p + 2) • (b a.2 * 𝐞 a.1) - c • (𝐞 a.1 * b a.2))
      (fun a => (contDiff_coordDeriv (hP.contDiff_sandwich _ _ _) _).continuous)
      (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.dirac_sandwich_coord hc _)
    simpa only [Fintype.sum_prod_type] using this
  have hS3 : ∀ ν, ∑ j, ∑ i, ∑ k, ∑ l, finitePartPoleTerm N ν
      (fun r => r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) •
      (𝐞 j * (𝐞 i * b k * 𝐞 l)) = ∑ i, ∑ k, finitePartPoleTerm N ν
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
        (-(b k * 𝐞 i)) := fun ν => by
    have := sum_finitePartPoleTerm_smul_congr hφ (p % 2) N ν
      (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
      (fun a => 𝐞 a.1 * (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2))
      (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(b a.2 * 𝐞 a.1)) hcont4
      (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
    simpa only [Fintype.sum_prod_type] using this
  simp only [leftDiracFunctional, cliffordSphericalW, Finset.mul_sum, mul_smul_comm,
    ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_sandwich hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
  rw [hS1, hS2, hS3]
  simp only [cliffordSphericalU, cliffordSphericalV, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  module

/-- **`W_{λ,p}∂ = −(λ + m + 2p)U_{λ−1,p} − cV_{λ−1,p}` minus the pole term**, for every real `λ`
[BDKD05, Propositions 9.1–9.3, "changing the rôles of `U_{λ,p}` and `V_{λ,p}`"]. -/
theorem rightDirac_cliffordSphericalW (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    rightDiracFunctional (cliffordSphericalW m p P b s) φ =
      (-(s + m + 2 * p)) • cliffordSphericalU m p P b (s - 1) φ -
        c • cliffordSphericalV m p P b (s - 1) φ -
        ∑ i, ∑ k, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
          (𝐞 i * b k) := by
  have hcont4 : ∀ a : Fin m × Fin m × ι × Fin m, Continuous
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2)) := fun a =>
    (continuous_apply _).mul (hP.contDiff_sandwich _ _ _).continuous
  have hsph : ∀ u : unitSphere m, ∑ a : Fin m × Fin m × ι × Fin m,
      (fun x : EuclideanPoint m => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
        (euclideanSpaceEquiv m u) • (𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1) =
      ∑ a : Fin m × ι, (fun x : EuclideanPoint m => x a.1 * P a.2 x) (euclideanSpaceEquiv m u) •
        (-(𝐞 a.1 * b a.2)) := fun u => by
    simp only [Fintype.sum_prod_type]
    exact sum_sandwich_right_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b
  have hS1 : ∀ ν', ∑ j, ∑ i, ∑ k, ∑ l, weightedFinitePart m (p % 2) ν'
      (fun x => x j * (x i * P k x * x l)) φ • (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      ∑ i, ∑ k, weightedFinitePart m (p % 2) ν' (fun x => x i * P k x) φ • (-(𝐞 i * b k)) :=
    fun ν' => by
      have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
        (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
        (fun a => 𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1)
        (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(𝐞 a.1 * b a.2)) hcont4
        (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
      simpa only [Fintype.sum_prod_type] using this
  have hS2 : ∀ ν', ∑ j, ∑ i, ∑ k, ∑ l, weightedFinitePart m (p % 2) ν'
      (coordDeriv j (fun x => x i * P k x * x l)) φ • (𝐞 i * b k * 𝐞 l * 𝐞 j) =
      ∑ i, ∑ k, weightedFinitePart m (p % 2) ν' (fun x => x i * P k x) φ •
        (-((m : ℝ) + 2 * p + 2) • (𝐞 i * b k) - c • (b k * 𝐞 i)) := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun a : Fin m × Fin m × ι × Fin m => coordDeriv a.1 (fun x => x a.2.1 * P a.2.2.1 x *
        x a.2.2.2)) (fun a => 𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1)
      (fun a : Fin m × ι => fun x => x a.1 * P a.2 x)
      (fun a => -((m : ℝ) + 2 * p + 2) • (𝐞 a.1 * b a.2) - c • (b a.2 * 𝐞 a.1))
      (fun a => (contDiff_coordDeriv (hP.contDiff_sandwich _ _ _) _).continuous)
      (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.rightDirac_sandwich_coord hc _)
    simpa only [Fintype.sum_prod_type] using this
  have hS3 : ∀ ν, ∑ j, ∑ i, ∑ k, ∑ l, finitePartPoleTerm N ν
      (fun r => r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x * x l)) φ r) •
      (𝐞 i * b k * 𝐞 l * 𝐞 j) = ∑ i, ∑ k, finitePartPoleTerm N ν
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x) φ r) •
        (-(𝐞 i * b k)) := fun ν => by
    have := sum_finitePartPoleTerm_smul_congr hφ (p % 2) N ν
      (fun a : Fin m × Fin m × ι × Fin m => fun x => x a.1 * (x a.2.1 * P a.2.2.1 x * x a.2.2.2))
      (fun a => 𝐞 a.2.1 * b a.2.2.1 * 𝐞 a.2.2.2 * 𝐞 a.1)
      (fun a : Fin m × ι => fun x => x a.1 * P a.2 x) (fun a => -(𝐞 a.1 * b a.2)) hcont4
      (fun a => (hP.contDiff_coord_mul a.1 a.2).continuous) hsph
    simpa only [Fintype.sum_prod_type] using this
  simp only [rightDiracFunctional, cliffordSphericalW, Finset.sum_mul, smul_mul_assoc,
    ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_sandwich hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
  rw [hS1, hS2, hS3]
  simp only [cliffordSphericalU, cliffordSphericalV, Finset.smul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  module

/-- **[BDKD05, Propositions 9.1, 9.2, 9.3 (i)]**: `∂W_{λ,p} = −(λ + m + 2p)V_{λ−1,p} −
cU_{λ−1,p}` and `W_{λ,p}∂ = −(λ + m + 2p)U_{λ−1,p} − cV_{λ−1,p}` whenever `ν = λ + m − 1 + p_e`
is no negative odd integer: the pole term of the odd `rᵉM_{xₗPₖ}[φ]` vanishes. -/
theorem dirac_cliffordSphericalW_of_ne (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, Odd n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalW m p P b s) φ =
        (-(s + m + 2 * p)) • cliffordSphericalV m p P b (s - 1) φ -
          c • cliffordSphericalU m p P b (s - 1) φ ∧
      rightDiracFunctional (cliffordSphericalW m p P b s) φ =
        (-(s + m + 2 * p)) • cliffordSphericalU m p P b (s - 1) φ -
          c • cliffordSphericalV m p P b (s - 1) φ := by
  constructor
  · rw [leftDirac_cliffordSphericalW hm hP hc hφ hcs s (lt_add_floor_neg_add_one _)]
    simp only [pole_coordMean_eq_zero hP hφ hν, zero_smul, Finset.sum_const_zero, sub_zero]
  · rw [rightDirac_cliffordSphericalW hm hP hc hφ hcs s (lt_add_floor_neg_add_one _)]
    simp only [pole_coordMean_eq_zero hP hφ hν, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **[BDKD05, Proposition 9.3 (ii)]**: at `λ = −m − p_e − 2l`,
`∂W_{λ,p} = −(2p − p_e − 2l)V_{λ−1,p} − cU_{λ−1,p} −
a_m/((2K + 1)! C(K + 1)) ∑ₗₖ ∂ₗΔ^K(Pₖφ)(0) bₖeₗ`, `K = ⌊p/2⌋ + l`, and the same for `W_{λ,p}∂`
with `U`, `V` exchanged and `eₗbₖ`; the δ-term is `−a_m(−1)^{K+1}/((2K + 1)! C(K + 1))
P_p(∂^{2K+1}δ)`, the opposite of the printed sign. -/
theorem dirac_cliffordSphericalW_at_odd (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          c • cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ∑ j, ∑ k, ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
            ((2 * (p / 2 + l) + 1).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
            (b k * 𝐞 j) ∧
      rightDiracFunctional (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          c • cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ∑ j, ∑ k, ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
            ((2 * (p / 2 + l) + 1).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
            (𝐞 j * b k) := by
  have hν : -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) =
      -((2 * l + 1 : ℕ) : ℝ) := by push_cast; ring
  have hN : -1 < -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) +
      ((2 * l + 1 : ℕ) : ℝ) := by rw [hν]; push_cast; linarith
  have hpole : ∀ (j : Fin m) (k : ι), finitePartPoleTerm (2 * l + 1)
      (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) =
      (sphereMeasure m).real univ *
        coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
        ((2 * (p / 2 + l) + 1).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
            (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) := fun j k => by
    rw [hν, finitePartPoleTerm_neg_nat le_rfl, hP.iteratedDeriv_coordMean_odd hm hφ j k l,
      show l + p / 2 = p / 2 + l by ring, div_div]
    ring_nf
  have hcoef : -(-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m + 2 * p) =
      -(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) := by ring
  constructor
  · rw [leftDirac_cliffordSphericalW hm hP hc hφ hcs _ hN, hcoef]
    simp only [hpole]
  · rw [rightDirac_cliffordSphericalW hm hP hc hφ hcs _ hN, hcoef]
    simp only [hpole]

end DiracW


/-! ## [BDKD05, Proposition 5.2]: the means of `∂f` and `∂_ωf` for a Clifford-valued `f` -/

section CliffordMeans

variable {κ : Type*} [Fintype κ] {f : κ → EuclideanPoint m → ℝ}

/-- **`Σ⁰[∂f] = (∂_r + (m − 1)/r)Σ¹[f]`** [BDKD05, Proposition 5.2] for `f = ∑ₐ fₐcₐ`, times
`a_m r`, `r > 0`: `∂f = ∑ⱼₐ ∂ⱼfₐ eⱼcₐ`, `ωf = ∑ⱼₐ ωⱼfₐ eⱼcₐ`. -/
theorem mul_sum_sphereIntegralRadial_coordDeriv_smul (hm : 0 < m)
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (c : κ → EuclideanCliffordAlgebra m) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ a, sphereIntegralRadial m (coordDeriv j (f a)) r • (𝐞 j * c a) =
      r • ∑ j, ∑ a, deriv (sphereIntegralRadialCoord m j (f a)) r • (𝐞 j * c a) +
        ((m : ℝ) - 1) • ∑ j, ∑ a, sphereIntegralRadialCoord m j (f a) r • (𝐞 j * c a) := by
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [mul_sphereIntegralRadial_coordDeriv hm (hf a) j hr]

/-- A symmetric coefficient family against `eᵢeⱼcₐ`: `∑ᵢⱼₐ hᵃᵢⱼ eᵢeⱼcₐ = −∑ₐ (∑ᵢ hᵃᵢᵢ) cₐ`. -/
theorem sum_sum_sum_smul_generator_mul_mul_of_symm (h : κ → Fin m → Fin m → ℝ)
    (hs : ∀ a i j, h a i j = h a j i) (c : κ → EuclideanCliffordAlgebra m) :
    ∑ i, ∑ j, ∑ a, h a i j • (𝐞 i * 𝐞 j * c a) = ∑ a, (-∑ i, h a i i) • c a := by
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrArg (· * c a) (sum_sum_smul_generator_mul_of_symm (h a) (hs a))
  simpa only [Finset.sum_mul, smul_mul_assoc, one_mul] using this

/-- **`Σ¹[∂f] = −∂_rΣ⁰[f]`** [BDKD05, Proposition 5.2] for `f = ∑ₐ fₐcₐ`, times `a_m r`:
`∑ᵢⱼₐ ∫ωᵢ∂ⱼfₐ eᵢeⱼcₐ = −∂_r∑ₐ ∫fₐ cₐ`, the scalar part of `ω∂` giving `−∂_r` and its bivector
part vanishing. -/
theorem mul_sum_sphereIntegralRadialCoord_coordDeriv_smul (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (c : κ → EuclideanCliffordAlgebra m) (r : ℝ) :
    r • ∑ i, ∑ j, ∑ a, sphereIntegralRadialCoord m i (coordDeriv j (f a)) r • (𝐞 i * 𝐞 j * c a) =
      -r • ∑ a, deriv (sphereIntegralRadial m (f a)) r • c a := by
  rw [sum_sum_sum_smul_generator_mul_mul_of_symm
    (fun a i j => sphereIntegralRadialCoord m i (coordDeriv j (f a)) r)
    (fun a i j => sphereIntegralRadialCoord_coordDeriv_comm (hf a) j i r)]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have := mul_sum_sphereIntegralRadialCoord_coordDeriv (hf a) r
  linear_combination -this

/-- **`Σ⁰[∂_ωf] = (m − 1)Σ¹[f]`** [BDKD05, Proposition 5.2] for `f = ∑ₐ fₐcₐ`, times `a_m`,
`r > 0`: `∂_ωf = ∑ⱼₐ (∂_ωfₐ)ⱼ eⱼcₐ`. -/
theorem sum_sphereIntegralRadial_angularDeriv_smul (hm : 0 < m)
    (hf : ∀ a, ContDiff ℝ ∞ (f a)) (c : κ → EuclideanCliffordAlgebra m) {r : ℝ} (hr : 0 < r) :
    ∑ j, ∑ a, sphereIntegralRadial m (angularDeriv m j (f a)) r • (𝐞 j * c a) =
      ((m : ℝ) - 1) • ∑ j, ∑ a, sphereIntegralRadialCoord m j (f a) r • (𝐞 j * c a) := by
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  rw [sphereIntegralRadial_angularDeriv hm (hf a) j hr]

/-- **`Σ¹[∂_ωf] = 0`** [BDKD05, Proposition 5.2] for `f = ∑ₐ fₐcₐ`, times `a_m`, `r > 0`. -/
theorem sum_sphereIntegralRadialCoord_angularDeriv_smul (hf : ∀ a, ContDiff ℝ ∞ (f a))
    (c : κ → EuclideanCliffordAlgebra m) {r : ℝ} (hr : 0 < r) :
    ∑ i, ∑ j, ∑ a, sphereIntegralRadialCoord m i (angularDeriv m j (f a)) r •
      (𝐞 i * 𝐞 j * c a) = 0 := by
  rw [sum_sum_sum_smul_generator_mul_mul_of_symm
    (fun a i j => sphereIntegralRadialCoord m i (angularDeriv m j (f a)) r)
    (fun a i j => sphereIntegralRadialCoord_angularDeriv_comm (hf a) i j hr)]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [sum_sphereIntegralRadialCoord_angularDeriv (hf a) hr, neg_zero, zero_smul]

end CliffordMeans


/-! ## [BDKD05, Corollary 3.11]: `S_{p+1}^{(s+1)}` and `T_{p+1}^{(s−1)}` -/

namespace IsCliffordMonogenicHomogeneous

variable {p s : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

omit hP in
/-- `x ∧ P_p` and `x • P_p` are homogeneous of degree `p + 1`. -/
theorem vectorInner_vectorOuter_position_homogeneous (t : ℝ) (y : EuclideanPoint m)
    (hPh : ∀ k (t : ℝ) x, P k (t • x) = t ^ p * P k x) :
    vectorInner (t • y) (∑ k, P k (t • y) • b k) =
        t ^ (p + 1) • vectorInner y (∑ k, P k y • b k) ∧
      vectorOuter (t • y) (∑ k, P k (t • y) • b k) =
        t ^ (p + 1) • vectorOuter y (∑ k, P k y • b k) := by
  simp only [vectorInner_position_eq_sum, vectorOuter_position_eq_sum]
  simp only [hPh, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
  constructor <;>
  · refine Finset.sum_congr rfl fun ik _ => ?_
    rw [pow_succ]
    congr 1
    ring

/-- **[BDKD05, Corollary 3.11 (i)]**: `S_{p+1}^{(s+1)} = −x ∧ P_p/(p − s + m)` is an
`(s + 1)`-vector valued harmonic homogeneous polynomial of degree `p + 1` with
`∂^−S_{p+1} = P_p`, `∂^+S_{p+1} = 0` and `∂S_{p+1} = P_p`; `p − s + m ≠ 0`. -/
theorem smul_vectorOuter_position_properties (hb : ∀ k, b k ∈ euclideanGrade m s)
    (hκ : (p : ℝ) - s + m ≠ 0)
    (x : EuclideanPoint m) :
    (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x ∈
        euclideanGrade m (s + 1) ∧
      (∀ (t : ℝ) (y : EuclideanPoint m),
        (-((p : ℝ) - s + m)⁻¹) • vectorOuter (t • y) (∑ k, P k (t • y) • b k) =
          t ^ (p + 1) • ((-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k))) ∧
      -smoothDirac (smoothDirac
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k))) x = 0 ∧
      smoothDiracInner
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k ∧
      smoothDiracOuter
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x = 0 ∧
      smoothDirac
        (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k := by
  have hD : ∀ y, smoothDirac
      (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) y =
      ∑ k, P k y • b k := fun y => by
    rw [smoothDirac_const_smul_apply (hP.differentiableAt_vectorOuter_position y),
      hP.smoothDirac_vectorOuter_position hb y, smul_smul]
    rw [show -((p : ℝ) - s + m)⁻¹ * -((p : ℝ) - s + m) = 1 by field_simp, one_smul]
  obtain ⟨hi, ho⟩ := hP.smoothDirac_inner_outer_vectorOuter_position hb x
  obtain ⟨hi', ho'⟩ := smoothDiracInner_smul (hP.differentiableAt_vectorOuter_position x)
    (-((p : ℝ) - s + m)⁻¹)
  refine ⟨Submodule.smul_mem _ _ (vectorOuter_mem_euclideanGrade x
      (sum_smul_mem_euclideanGrade hb _)), fun t y => ?_, ?_, ?_, ?_, hD x⟩
  · rw [(vectorInner_vectorOuter_position_homogeneous t y hP.homogeneous).2, smul_comm]
  · rw [show smoothDirac (fun y => (-((p : ℝ) - s + m)⁻¹) • vectorOuter y (∑ k, P k y • b k)) =
      fun y => ∑ k, P k y • b k from funext hD, hP.left]
    simp
  · rw [hi', hi, smul_smul]
    rw [show -((p : ℝ) - s + m)⁻¹ * -((p : ℝ) - s + m) = 1 by field_simp, one_smul]
  · rw [ho', ho, smul_zero]

@[deprecated (since := "2026-11-18")] alias corollary_outer := smul_vectorOuter_position_properties

/-- **[BDKD05, Corollary 3.11 (ii)]**: `T_{p+1}^{(s−1)} = −x • P_p/(p + s)` is an
`(s − 1)`-vector valued harmonic homogeneous polynomial of degree `p + 1` with
`∂^−T_{p+1} = 0`, `∂^+T_{p+1} = P_p` and `∂T_{p+1} = P_p`; `s ≥ 1`. -/
theorem smul_vectorInner_position_properties (hs : 1 ≤ s) (hb : ∀ k, b k ∈ euclideanGrade m s)
    (x : EuclideanPoint m) :
    (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x ∈
        euclideanGrade m (s - 1) ∧
      (∀ (t : ℝ) (y : EuclideanPoint m),
        (-((p : ℝ) + s)⁻¹) • vectorInner (t • y) (∑ k, P k (t • y) • b k) =
          t ^ (p + 1) • ((-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k))) ∧
      -smoothDirac (smoothDirac
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k))) x = 0 ∧
      smoothDiracInner
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x = 0 ∧
      smoothDiracOuter
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k ∧
      smoothDirac
        (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) x =
          ∑ k, P k x • b k := by
  have hκ : (p : ℝ) + s ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    positivity
  have hD : ∀ y, smoothDirac
      (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) y =
      ∑ k, P k y • b k := fun y => by
    rw [smoothDirac_const_smul_apply (hP.differentiableAt_vectorInner_position y),
      hP.smoothDirac_vectorInner_position hb y, smul_smul]
    rw [show -((p : ℝ) + s)⁻¹ * -((p : ℝ) + s) = 1 by field_simp, one_smul]
  obtain ⟨hi, ho⟩ := hP.smoothDirac_inner_outer_vectorInner_position hs hb x
  obtain ⟨hi', ho'⟩ := smoothDiracInner_smul (hP.differentiableAt_vectorInner_position x)
    (-((p : ℝ) + s)⁻¹)
  refine ⟨Submodule.smul_mem _ _ (vectorInner_mem_euclideanGrade x
      (sum_smul_mem_euclideanGrade hb _)), fun t y => ?_, ?_, ?_, ?_, hD x⟩
  · rw [(vectorInner_vectorOuter_position_homogeneous t y hP.homogeneous).1, smul_comm]
  · rw [show smoothDirac (fun y => (-((p : ℝ) + s)⁻¹) • vectorInner y (∑ k, P k y • b k)) =
      fun y => ∑ k, P k y • b k from funext hD, hP.left]
    simp
  · rw [hi', hi, smul_zero]
  · rw [ho', ho, smul_smul]
    rw [show -((p : ℝ) + s)⁻¹ * -((p : ℝ) + s) = 1 by field_simp, one_smul]

@[deprecated (since := "2026-11-18")] alias corollary_inner := smul_vectorInner_position_properties

/-- **`r^pP_p(ω) = P_p(x)`** at `x = rω ≠ 0` [BDKD05, p. 7]. -/
theorem rpow_smul_sphere {x : EuclideanPoint m} (hx : x ≠ 0) :
    euclideanNorm x ^ p • ∑ k, P k ((euclideanNorm x)⁻¹ • x) • b k = ∑ k, P k x • b k := by
  have hρ : 0 < euclideanNormSq x :=
    lt_of_le_of_ne (euclideanNormSq_nonneg x) (Ne.symm (euclideanNormSq_ne_zero hx))
  have hr : 0 < euclideanNorm x := Real.sqrt_pos.2 hρ
  simp only [hP.homogeneous, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hr.ne', one_pow, one_mul]

end IsCliffordMonogenicHomogeneous


/-! ## [BDKD05, Propositions 9.2, 9.3 (i)] in the source's parametrization; `x ∧ y` -/

section DiracWEven

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **[BDKD05, Propositions 9.2, 9.3 (i)]**: at `λ = −m − p_e − 2l + 1`,
`∂W_{λ,p} = −(2p − p_e − 2l + 1)V_{λ−1,p} − cU_{λ−1,p}` and
`W_{λ,p}∂ = −(2p − p_e − 2l + 1)U_{λ−1,p} − cV_{λ−1,p}`. -/
theorem dirac_cliffordSphericalW_at_even (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          c • cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ ∧
      rightDiracFunctional
        (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          c • cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ := by
  have hν : ∀ n : ℕ, Odd n →
      -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n := by
    intro n hn h
    obtain ⟨a, rfl⟩ := hn
    have : (2 * (l : ℤ) : ℤ) = 2 * a + 1 := by
      have h' : (2 * l : ℝ) = ((2 * a + 1 : ℕ) : ℝ) := by push_cast at h ⊢; linarith
      exact_mod_cast h'
    omega
  obtain ⟨h1, h2⟩ := dirac_cliffordSphericalW_of_ne hm hP hc hφ hcs hν
  have hs : -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 - 1 =
      -m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l := by ring
  have hco : -(-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 + m + 2 * p) =
      -(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1) := by ring
  rw [hs, hco] at h1 h2
  exact ⟨h1, h2⟩

end DiracWEven

/-- **`x ∧ y = ∑_{i<j} eᵢⱼ(xᵢyⱼ − xⱼyᵢ) = ½(xy − yx)`** [BDKD05, §2]. -/
theorem sum_sum_ite_smul_monomial_eq_wedgeBivector (x y : Fin m → ℝ) :
    ∑ i, ∑ j, (if i < j then (x i * y j - x j * y i) else 0) •
        euclideanCliffordMonomial m {i, j} =
      (2⁻¹ : ℝ) • (ιₘ x * ιₘ y - ιₘ y * ιₘ x) := by
  rw [← wedgeBivector, wedgeBivector_eq_sum]
  have hw : ∀ i j, wedgeBivector (standardBasisVector (n := m) i) (standardBasisVector j) =
      (if i < j then (1 : ℝ) else 0) • euclideanCliffordMonomial m {i, j} -
        (if j < i then (1 : ℝ) else 0) • euclideanCliffordMonomial m {j, i} := fun i j => by
    rcases lt_trichotomy i j with h | rfl | h
    · rw [wedgeBivector_standardBasisVector_of_lt h]; simp [h, lt_asymm h]
    · rw [wedgeBivector_self]; simp
    · rw [wedgeBivector_swap, wedgeBivector_standardBasisVector_of_lt h]; simp [h, lt_asymm h]
  simp only [hw, smul_sub, smul_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => (x i * y j * if j < i then (1 : ℝ) else 0) •
    euclideanCliffordMonomial m {j, i}), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [sub_smul]

/-! ### Witnesses for the printed forms of [BDKD05] -/

section Errata

/-- `∂((x₀² − x₁²)/2) = (x₀, −x₁, 0)` on `ℝ³`. -/
def gradientSaddleSpace : Fin 3 → EuclideanPoint 3 → ℝ :=
  ![fun x => x 0, fun x => -x 1, fun _ => 0]

theorem coordDeriv_gradientSaddleSpace (i k : Fin 3) (x : EuclideanPoint 3) :
    coordDeriv i (gradientSaddleSpace k) x =
      if k = 0 ∧ i = 0 then 1 else if k = 1 ∧ i = 1 then -1 else 0 := by
  fin_cases k
  · simp [gradientSaddleSpace, coordDeriv_apply_coord]
  · have : coordDeriv i (fun y : EuclideanPoint 3 => -y 1) x = -(if i = 1 then 1 else 0) := by
      rw [← coordDeriv_apply_coord i 1 x, coordDeriv, coordDeriv, fderiv_fun_neg]; rfl
    simp only [gradientSaddleSpace, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero, this]
    split_ifs <;> simp_all
  · simp [gradientSaddleSpace, coordDeriv]

/-- **`(x₀, −x₁, 0)` is a vector-valued homogeneous monogenic of degree `1`** on `ℝ³`. -/
theorem isVectorMonogenicHomogeneous_gradientSaddleSpace :
    IsVectorMonogenicHomogeneous 1 gradientSaddleSpace := by
  have hP : ∀ k, Differentiable ℝ (gradientSaddleSpace k) := fun k => by
    fin_cases k
    · exact differentiable_apply 0
    · exact (differentiable_apply 1).neg
    · exact differentiable_const _
  refine ⟨fun k => ?_, fun k t x => ?_, ?_, ?_⟩
  · fin_cases k
    · exact contDiff_apply ℝ (fun _ => ℝ) 0
    · exact (contDiff_apply ℝ (fun _ => ℝ) 1).neg
    · exact contDiff_const
  · fin_cases k <;> simp [gradientSaddleSpace]
  · funext x
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    simp only [smoothDirac, Pi.zero_apply, hgen]
    simp only [smoothPartial_vector hP, coordDeriv_gradientSaddleSpace]
    simp [Fin.sum_univ_three]
  · funext x
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    simp only [smoothRightDirac, Pi.zero_apply, hgen]
    simp only [smoothPartial_vector hP, coordDeriv_gradientSaddleSpace]
    simp [Fin.sum_univ_three]


/-- The bivectors `e_N eₖ` of `Cl_{0,3}`, `e_N = e₀e₁e₂`. -/
def pseudoscalarGenerator (k : Fin 3) : EuclideanCliffordAlgebra 3 :=
  euclideanPseudoscalar 3 * 𝐞 k

theorem pseudoscalarGenerator_mem_euclideanGrade (k : Fin 3) :
    pseudoscalarGenerator k ∈ euclideanGrade 3 2 := by
  unfold pseudoscalarGenerator euclideanPseudoscalar
  rw [show 𝐞 k = CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector k) from rfl,
    euclideanCliffordMonomial_mul_gen, symmDiff_singleton_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  refine Submodule.smul_mem _ _ ?_
  have h := euclideanCliffordMonomial_mem_euclideanGrade (n := 3) (Finset.univ.erase k)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin] at h

/-- `e_Neₖ` is invertible: `(e_Neₖ)(eₖe_N) = −1`. -/
theorem pseudoscalarGenerator_ne_zero (k : Fin 3) : pseudoscalarGenerator k ≠ 0 := by
  intro h
  have h1 : pseudoscalarGenerator k * (𝐞 k * euclideanPseudoscalar 3) = -1 := by
    rw [pseudoscalarGenerator, mul_assoc, ← mul_assoc (𝐞 k), euclideanCliffordGenerator_sq,
      neg_one_mul, mul_neg, euclideanPseudoscalar_mul_self_of_mod_four_eq_three (by norm_num)]
  rw [h, zero_mul] at h1
  exact one_ne_zero (neg_eq_zero.1 h1.symm)

/-- **The `2`-vector valued `(x₀, −x₁, 0) e_N = x₀e_Ne₀ − x₁e_Ne₁`** is a homogeneous monogenic of
degree `1` on `ℝ³`: `e_N` is central. -/
theorem isCliffordMonogenicHomogeneous_pseudoscalarGenerator :
    IsCliffordMonogenicHomogeneous 1 gradientSaddleSpace pseudoscalarGenerator := by
  have hQ := isVectorMonogenicHomogeneous_gradientSaddleSpace
  have hfun : (fun x => ∑ k, gradientSaddleSpace k x • pseudoscalarGenerator k) =
      fun x => euclideanPseudoscalar 3 * ∑ k, gradientSaddleSpace k x • 𝐞 k := by
    funext x
    simp only [pseudoscalarGenerator, Finset.mul_sum, mul_smul_comm]
  have hpart : ∀ i x, smoothPartial i
      (fun x => euclideanPseudoscalar 3 * ∑ k, gradientSaddleSpace k x • 𝐞 k) x =
      euclideanPseudoscalar 3 * smoothPartial i (fun x => ∑ k, gradientSaddleSpace k x • 𝐞 k) x :=
    fun i x => smoothPartial_comp_linearMap_apply i (LinearMap.mulLeft ℝ _)
      (hQ.differentiableAt_vector x)
  have hcen : ∀ z : EuclideanCliffordAlgebra 3, z * euclideanPseudoscalar 3 =
      euclideanPseudoscalar 3 * z := fun z =>
    Subalgebra.mem_center_iff.1 (euclideanPseudoscalar_mem_center ⟨1, rfl⟩) z
  refine ⟨hQ.contDiff, hQ.homogeneous, ?_, ?_⟩
  · rw [hfun]
    funext x
    have h0 := congrFun hQ.left x
    have hc' : ∀ (i : Fin 3) (X : EuclideanCliffordAlgebra 3),
        CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i) *
          (euclideanPseudoscalar 3 * X) = euclideanPseudoscalar 3 *
          (CliffordAlgebra.ι (euclideanQuadraticForm 3) (standardBasisVector i) * X) :=
      fun i X => by rw [← mul_assoc, hcen, mul_assoc]
    simp only [smoothDirac, smul_eq_mul, Pi.zero_apply] at h0 ⊢
    simp only [hpart, hc', ← Finset.mul_sum, h0, mul_zero]
  · rw [hfun]
    funext x
    have h0 := congrFun hQ.right x
    simp only [smoothRightDirac, Pi.zero_apply] at h0 ⊢
    simp only [hpart, mul_assoc, ← Finset.mul_sum, h0, mul_zero]

/-- **The printed `∂_ω(P_p^{(s)}(ω)ω) = (−1)^{s+1}(m − 2)P_p^{(s)}(ω) − (p + 1)ωP_p^{(s)}(ω)ω`
[BDKD05, Proposition 3.8] fails**: at `m = 3`, `s = 2`, `p = 1`, `P = x₀e_Ne₀ − x₁e_Ne₁` and
`ω = e₀` the correct constant is `(−1)^{s+1}(m − 2s) = 1` against the printed `−1`, and
`P(e₀) = e_Ne₀ ≠ 0`. -/
theorem exists_sphericalDiracOmega_mul_position_ne_printed :
    sphericalDiracOmega (fun y => (∑ k, gradientSaddleSpace k y • pseudoscalarGenerator k) *
        CliffordAlgebra.ι (euclideanQuadraticForm 3) y) (Pi.single 0 1) ≠
      ((-1 : ℝ) ^ (2 + 1) * (((3 : ℕ) : ℝ) - 2)) •
          ∑ k, gradientSaddleSpace k (Pi.single 0 1) • pseudoscalarGenerator k -
        (((1 : ℕ) : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm 3) (Pi.single 0 1) *
          (∑ k, gradientSaddleSpace k (Pi.single 0 1) • pseudoscalarGenerator k) *
          CliffordAlgebra.ι (euclideanQuadraticForm 3) (Pi.single 0 1)) := by
  intro h
  rw [(isCliffordMonogenicHomogeneous_pseudoscalarGenerator.sphericalDiracOmega_mul_position
    (fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade
      (pseudoscalarGenerator_mem_euclideanGrade k)) (Pi.single 0 1)).1] at h
  have hval : ∑ k, gradientSaddleSpace k (Pi.single 0 1) • pseudoscalarGenerator k =
      pseudoscalarGenerator 0 := by
    simp [Fin.sum_univ_three, gradientSaddleSpace]
  rw [hval] at h
  have := sub_eq_zero.2 (sub_left_injective h)
  rw [← sub_smul] at this
  norm_num at this
  exact pseudoscalarGenerator_ne_zero 0 this

/-- A continuous function, nonnegative on the sphere and positive at one point, has positive
sphere integral. -/
theorem integral_sphere_pos {m : ℕ} {g : EuclideanPoint m → ℝ} (hg : Continuous g)
    (h0 : ∀ u : unitSphere m, 0 ≤ g (euclideanSpaceEquiv m u)) (u₀ : unitSphere m)
    (hu₀ : 0 < g (euclideanSpaceEquiv m u₀)) :
    0 < ∫ u, g (euclideanSpaceEquiv m u) ∂sphereMeasure m := by
  have hc : Continuous fun u : unitSphere m => g (euclideanSpaceEquiv m u) :=
    hg.comp ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val)
  rw [integral_pos_iff_support_of_nonneg h0 (integrable_sphereMeasure_of_continuous hc)]
  exact (hc.isOpen_support).measure_pos (sphereMeasure m) ⟨u₀, ne_of_gt hu₀⟩

/-- The point `e₀` of the unit sphere of `ℝ³`. -/
def unitSphereThreeZero : unitSphere 3 := ⟨EuclideanSpace.single 0 1, by simp⟩

theorem euclideanSpaceEquiv_unitSphereThreeZero (i : Fin 3) :
    euclideanSpaceEquiv 3 unitSphereThreeZero i = if i = 0 then 1 else 0 := by
  show euclideanSpaceEquiv 3 (EuclideanSpace.single 0 1) i = _
  rw [euclideanSpaceEquiv_single, Pi.single_apply]

/-- The bump `ψ` on the real line: smooth, `0 ≤ ψ ≤ 1`, `ψ = 1` on `[−1, 1]`, `0` off `(−2, 2)`. -/
def bumpOneTwo : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `ψ(|y|²)` vanishes for `|y|_∞ > 2`. -/
theorem bumpOneTwo_euclideanNormSq_eq_zero {m : ℕ} {y : EuclideanPoint m}
    (hy : y ∉ Metric.closedBall (0 : EuclideanPoint m) 2) : bumpOneTwo (euclideanNormSq y) = 0 := by
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
  obtain ⟨i, hi⟩ : ∃ i, 2 < ‖y i‖ := by
    by_contra h
    push Not at h
    exact absurd ((pi_norm_le_iff_of_nonneg (by norm_num)).2 h) (not_le.2 hy)
  have hsq : 4 < euclideanNormSq y := by
    have h1 : y i ^ 2 ≤ euclideanNormSq y :=
      Finset.single_le_sum (f := fun j => y j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [Real.norm_eq_abs] at hi
    nlinarith [abs_nonneg (y i), sq_abs (y i)]
  refine bumpOneTwo.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
  show (2 : ℝ) ≤ _
  linarith

/-- The test function `φ_o(y) = y₀|y|²ψ(|y|²)`. -/
def saddleTestFunctionOdd (y : EuclideanPoint 3) : ℝ :=
  y 0 * euclideanNormSq y * bumpOneTwo (euclideanNormSq y)

theorem contDiff_saddleTestFunctionOdd : ContDiff ℝ ∞ saddleTestFunctionOdd :=
  ((contDiff_apply ℝ (fun _ => ℝ) 0).mul contDiff_euclideanNormSq).mul
    (bumpOneTwo.contDiff.comp contDiff_euclideanNormSq)

theorem hasCompactSupport_saddleTestFunctionOdd : HasCompactSupport saddleTestFunctionOdd :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun y hy => by
    rw [saddleTestFunctionOdd, bumpOneTwo_euclideanNormSq_eq_zero hy, mul_zero]

/-- On the sphere, `φ_o(rω) = r³ω₀ψ(r²)`. -/
theorem saddleTestFunctionOdd_smul (u : unitSphere 3) (r : ℝ) :
    saddleTestFunctionOdd (r • euclideanSpaceEquiv 3 u) =
      r ^ 3 * bumpOneTwo (r ^ 2) * euclideanSpaceEquiv 3 u 0 := by
  have h1 : euclideanNormSq (euclideanSpaceEquiv 3 u) = 1 := sum_sq_euclideanSpaceEquiv u
  rw [saddleTestFunctionOdd, euclideanNormSq_smul, h1, mul_one, Pi.smul_apply, smul_eq_mul]
  ring

/-- `∫ ω₀² dσ > 0` on `S²`. -/
theorem integral_sphere_sq_zero_pos :
    0 < ∫ u, euclideanSpaceEquiv 3 u 0 * euclideanSpaceEquiv 3 u 0 ∂sphereMeasure 3 :=
  integral_sphere_pos (g := fun x => x 0 * x 0) (by fun_prop) (fun u => mul_self_nonneg _)
    unitSphereThreeZero (by rw [euclideanSpaceEquiv_unitSphereThreeZero]; norm_num)

/-- For `1 ≤ n ≤ 4`, `⟨Fp r₊^{−n}, r M_{x₀}[φ_o]⟩ = ∫ ω₀² dσ ∫₀^∞ r^{4−n}ψ(r²) dr > 0`. -/
theorem weightedFinitePart_gradientSaddleSpace_saddleTestFunctionOdd_pos {n : ℕ} (hn : 1 ≤ n)
    (hn4 : n ≤ 4) :
    0 < weightedFinitePart 3 1 (-(n : ℝ)) (gradientSaddleSpace 0) saddleTestFunctionOdd := by
  set J := ∫ u, euclideanSpaceEquiv 3 u 0 * euclideanSpaceEquiv 3 u 0 ∂sphereMeasure 3 with hJ
  have hM : ∀ r, sphereIntegralRadialWeight 3 (gradientSaddleSpace 0) saddleTestFunctionOdd r =
      r ^ 3 * bumpOneTwo (r ^ 2) * J := fun r => by
    rw [sphereIntegralRadialWeight, hJ, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [gradientSaddleSpace, Matrix.cons_val_zero, saddleTestFunctionOdd_smul]
    ring
  have hg : ContDiff ℝ ∞ (fun r : ℝ => r ^ (4 - n) * bumpOneTwo (r ^ 2) * J) :=
    ((contDiff_id.pow _).mul (bumpOneTwo.contDiff.comp (contDiff_id.pow 2))).mul contDiff_const
  have hgc : HasCompactSupport (fun r : ℝ => r ^ (4 - n) * bumpOneTwo (r ^ 2) * J) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) 2) fun r hr => ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at hr
    have : bumpOneTwo (r ^ 2) = 0 := bumpOneTwo.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg r)]
      show (2 : ℝ) ≤ r ^ 2
      nlinarith [abs_nonneg r, sq_abs r])
    rw [this, mul_zero, zero_mul]
  have hfun : (fun r => r ^ 1 * sphereIntegralRadialWeight 3 (gradientSaddleSpace 0)
      saddleTestFunctionOdd r) = fun r => r ^ n * (r ^ (4 - n) * bumpOneTwo (r ^ 2) * J) := funext fun r => by
    rw [hM, show r ^ n * (r ^ (4 - n) * bumpOneTwo (r ^ 2) * J) =
      r ^ (n + (4 - n)) * bumpOneTwo (r ^ 2) * J by ring, Nat.add_sub_cancel' hn4]
    ring
  have hpm := pseudofunction_pow_mul hg 0 n
  rw [zero_add] at hpm
  rw [weightedFinitePart, hfun, finitePartPow_neg_natCast (by omega), hpm,
    pseudofunction_zero hg.continuous hgc]
  have hJpos : 0 < J := integral_sphere_sq_zero_pos
  have hint : IntegrableOn (fun r : ℝ => r ^ (4 - n) * bumpOneTwo (r ^ 2) * J) (Ioi 0) :=
    (hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioi
    fun r (hr : r ∈ Ioi (0 : ℝ)) => (show (0 : ℝ) ≤ r ^ (4 - n) * bumpOneTwo (r ^ 2) * J from
      mul_nonneg (mul_nonneg (pow_nonneg (le_of_lt hr) _) bumpOneTwo.nonneg) hJpos.le)) hint]
  refine lt_of_lt_of_le (by simp : (0 : ENNReal) < volume (Ioo (0 : ℝ) 1)) (measure_mono ?_)
  intro r hr
  refine ⟨?_, hr.1⟩
  have h1 : bumpOneTwo (r ^ 2) = 1 := bumpOneTwo.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg r)]
    show r ^ 2 ≤ 1
    nlinarith [hr.1, hr.2])
  simp only [Function.mem_support, h1, mul_one]
  exact mul_ne_zero (pow_ne_zero _ hr.1.ne') hJpos.ne'

/-- **`T_{−n−2,1} ≠ 0`** on `ℝ³` for `P = (x₀, −x₁, 0)` and `φ_o`, `1 ≤ n ≤ 4`: its `e₀`
coordinate is `⟨Fp r₊^{−n}, rM_{x₀}[φ_o]⟩ > 0`. -/
theorem cliffordSphericalT_gradientSaddleSpace_ne_zero {n : ℕ} (hn : 1 ≤ n) (hn4 : n ≤ 4) :
    cliffordSphericalT 3 1 gradientSaddleSpace 𝐞 (-(n : ℝ) - 2) saddleTestFunctionOdd ≠ 0 := by
  intro h
  have h0 := congrFun (eq_zero_of_sum_smul_generator_eq_zero h) 0
  have hexp : -(n : ℝ) - 2 + ((3 : ℕ) : ℝ) - 1 + ((2 * (1 / 2) : ℕ) : ℝ) = -(n : ℝ) := by
    push_cast; ring
  simp only [hexp, Pi.zero_apply, Nat.one_mod] at h0
  exact (weightedFinitePart_gradientSaddleSpace_saddleTestFunctionOdd_pos hn hn4).ne' h0

/-- The test function `φ_e(y) = (y₀² − y₁²)ψ(|y|²)`. -/
def saddleTestFunctionEven (y : EuclideanPoint 3) : ℝ :=
  (y 0 ^ 2 - y 1 ^ 2) * bumpOneTwo (euclideanNormSq y)

theorem contDiff_saddleTestFunctionEven : ContDiff ℝ ∞ saddleTestFunctionEven :=
  (((contDiff_apply ℝ (fun _ => ℝ) 0).pow 2).sub ((contDiff_apply ℝ (fun _ => ℝ) 1).pow 2)).mul
    (bumpOneTwo.contDiff.comp contDiff_euclideanNormSq)

theorem hasCompactSupport_saddleTestFunctionEven : HasCompactSupport saddleTestFunctionEven :=
  HasCompactSupport.intro (isCompact_closedBall 0 2) fun y hy => by
    rw [saddleTestFunctionEven, bumpOneTwo_euclideanNormSq_eq_zero hy, mul_zero]

/-- On the sphere, `φ_e(rω) = r²ψ(r²)(ω₀² − ω₁²)`. -/
theorem saddleTestFunctionEven_smul (u : unitSphere 3) (r : ℝ) :
    saddleTestFunctionEven (r • euclideanSpaceEquiv 3 u) =
      r ^ 2 * bumpOneTwo (r ^ 2) * (euclideanSpaceEquiv 3 u 0 ^ 2 - euclideanSpaceEquiv 3 u 1 ^ 2) := by
  have h1 : euclideanNormSq (euclideanSpaceEquiv 3 u) = 1 := sum_sq_euclideanSpaceEquiv u
  rw [saddleTestFunctionEven, euclideanNormSq_smul, h1, mul_one, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    smul_eq_mul]
  ring

/-- The third Taylor coefficient of `rM_{xₖPₖ}[φ_e]` at `0` is `∫ ωₖPₖ(ω)(ω₀² − ω₁²) dσ`. -/
theorem iteratedDeriv_coordMean_saddleTestFunctionEven (k : Fin 3) :
    iteratedDeriv (2 * 1 + 1) (fun r => r ^ (1 % 2) *
        sphereIntegralRadialWeight 3 (fun x => x k * gradientSaddleSpace k x) saddleTestFunctionEven r) 0 /
        ((2 * 1 + 1).factorial : ℝ) =
      ∫ u, euclideanSpaceEquiv 3 u k * gradientSaddleSpace k (euclideanSpaceEquiv 3 u) *
        (euclideanSpaceEquiv 3 u 0 ^ 2 - euclideanSpaceEquiv 3 u 1 ^ 2) ∂sphereMeasure 3 := by
  set I := ∫ u, euclideanSpaceEquiv 3 u k * gradientSaddleSpace k (euclideanSpaceEquiv 3 u) *
    (euclideanSpaceEquiv 3 u 0 ^ 2 - euclideanSpaceEquiv 3 u 1 ^ 2) ∂sphereMeasure 3 with hI
  have hfun : (fun r => r ^ (1 % 2) *
      sphereIntegralRadialWeight 3 (fun x => x k * gradientSaddleSpace k x) saddleTestFunctionEven r) =
      fun r => r ^ 3 * (bumpOneTwo (r ^ 2) * I) := funext fun r => by
    rw [sphereIntegralRadialWeight, hI, ← integral_const_mul, ← integral_const_mul,
      ← integral_const_mul]
    congr 1
    funext u
    rw [saddleTestFunctionEven_smul]
    norm_num
    ring
  have hg : ContDiff ℝ ∞ (fun r : ℝ => bumpOneTwo (r ^ 2) * I) :=
    (bumpOneTwo.contDiff.comp (contDiff_id.pow 2)).mul contDiff_const
  have h := iteratedDeriv_pow_mul_zero_div hg 3 0
  rw [zero_add] at h
  rw [hfun, show 2 * 1 + 1 = 3 by norm_num, h]
  have h1 : bumpOneTwo (0 : ℝ) = 1 := bumpOneTwo.one_of_mem_closedBall
    (Metric.mem_closedBall_self bumpOneTwo.rIn_pos.le)
  simp [h1]

/-- `∑ₖ ∫ ωₖPₖ(ω)(ω₀² − ω₁²) dσ = ∫ (ω₀² − ω₁²)² dσ > 0` for `P = (x₀, −x₁, 0)`. -/
theorem sum_integral_saddleTestFunctionEven_pos :
    0 < ∑ k : Fin 3, ∫ u, euclideanSpaceEquiv 3 u k * gradientSaddleSpace k (euclideanSpaceEquiv 3 u) *
      (euclideanSpaceEquiv 3 u 0 ^ 2 - euclideanSpaceEquiv 3 u 1 ^ 2) ∂sphereMeasure 3 := by
  have hint : ∀ k : Fin 3, Integrable (fun u : unitSphere 3 => euclideanSpaceEquiv 3 u k *
      gradientSaddleSpace k (euclideanSpaceEquiv 3 u) *
        (euclideanSpaceEquiv 3 u 0 ^ 2 - euclideanSpaceEquiv 3 u 1 ^ 2)) (sphereMeasure 3) := by
    intro k
    refine integrable_sphereMeasure_of_continuous ?_
    have hc : Continuous (gradientSaddleSpace k) :=
      (isVectorMonogenicHomogeneous_gradientSaddleSpace.contDiff k).continuous
    have he : Continuous (fun u : unitSphere 3 => euclideanSpaceEquiv 3 (u : EuclideanSpace ℝ (Fin 3))) :=
      (euclideanSpaceEquiv 3).continuous.comp continuous_subtype_val
    exact ((((continuous_apply k).comp he).mul (hc.comp he)).mul
      ((((continuous_apply 0).comp he).pow 2).sub (((continuous_apply 1).comp he).pow 2)))
  rw [← integral_finsetSum _ fun k _ => hint k]
  refine integral_sphere_pos (g := fun x => (x 0 ^ 2 - x 1 ^ 2) ^ 2) (by fun_prop)
    (fun u => sq_nonneg _) unitSphereThreeZero (by
      simp only [euclideanSpaceEquiv_unitSphereThreeZero]; norm_num) |>.trans_eq ?_
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [Fin.sum_univ_three, gradientSaddleSpace, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  ring

theorem euclideanNorm_single_zero_three : euclideanNorm (Pi.single 0 1 : EuclideanPoint 3) = 1 := by
  rw [euclideanNorm, euclideanNormSq]
  simp [Fin.sum_univ_three]

/-- **[BDKD05, Proposition 3.8] as printed fails**: `∂_ω(P_p^{(s)}(ω)ω) =
(−1)^{s+1}(m − 2)P_p^{(s)}(ω) − (p + 1)ωP_p^{(s)}(ω)ω`, false at `m = 3`, `s = 2`, `p = 1`
(`exists_sphericalDiracOmega_mul_position_ne_printed`). -/
theorem not_forall_sphericalDiracOmega_mul_position_printed :
    ¬ ∀ (m p s : ℕ) (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ x : EuclideanPoint m,
      euclideanNorm x = 1 →
      sphericalDiracOmega (fun y => (∑ k, P k y • b k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
        ((-1 : ℝ) ^ (s + 1) * ((m : ℝ) - 2)) • ∑ k, P k x • b k -
          ((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) *
            CliffordAlgebra.ι (euclideanQuadraticForm m) x) := fun h =>
  exists_sphericalDiracOmega_mul_position_ne_printed (h 3 1 2 (Fin 3) gradientSaddleSpace
    pseudoscalarGenerator pseudoscalarGenerator_mem_euclideanGrade
    isCliffordMonogenicHomogeneous_pseudoscalarGenerator le_rfl _ euclideanNorm_single_zero_three)

/-- `∑ᵢ eᵢeₖeᵢ = (−1)^{1+1}(3 − 2)eₖ` in `Cl_{0,3}`. -/
theorem sum_generator_mul_mul_generator_three :
    ∀ k : Fin 3, ∑ i, 𝐞 i * 𝐞 k * 𝐞 i = ((-1 : ℝ) ^ (1 + 1) * (((3 : ℕ) : ℝ) - 2 * (1 : ℕ))) • 𝐞 k :=
  fun k => sum_gen_mul_mul_gen_of_mem_euclideanGrade
    (by rw [← range_ι_eq_euclideanGrade_one]; exact ⟨_, rfl⟩)

/-- **[BDKD05, Proposition 8.2] as printed fails**: with `(−1)^s(m − 2s)T` for the
`(−1)^{s+1}(m − 2s)T` of Proposition 8.1; false at `m = 3`, `s = 1`, `p = 1`,
`P = (x₀, −x₁, 0)`, `φ = φ_o`, where `T_{−3,1}φ_o ≠ 0`. -/
theorem not_forall_rightDirac_cliffordSphericalU_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      rightDiracFunctional (cliffordSphericalU m p P b (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) + 1)) φ =
        ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ)) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) •
            cliffordSphericalW m p P b (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ)) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + 1)).factorial *
              (2 ^ (2 * (p / 2 + 1)) * (p / 2 + 1).factorial / (2 * (p / 2 + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) := by
  intro h
  have hQ := isVectorMonogenicHomogeneous_gradientSaddleSpace
  have hgrade : ∀ k : Fin 3, 𝐞 k ∈ euclideanGrade 3 1 := fun k => by
    rw [← range_ι_eq_euclideanGrade_one]; exact ⟨_, rfl⟩
  have h1 := h 3 1 1 (by norm_num) (Fin 3) gradientSaddleSpace 𝐞 hgrade hQ le_rfl saddleTestFunctionOdd
    contDiff_saddleTestFunctionOdd hasCompactSupport_saddleTestFunctionOdd
  have h2 := (dirac_cliffordSphericalUV_W_at_even (m := 3) (by norm_num) hQ
    sum_generator_mul_mul_generator_three contDiff_saddleTestFunctionOdd
    hasCompactSupport_saddleTestFunctionOdd 0).1
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero] at h2
  rw [h2] at h1
  have h3 := sub_left_injective (add_right_cancel h1)
  rw [← sub_eq_zero, ← sub_smul] at h3
  norm_num at h3
  refine cliffordSphericalT_gradientSaddleSpace_ne_zero (n := 1) le_rfl (by norm_num) ?_
  rw [show -((1 : ℕ) : ℝ) - 2 = -3 by norm_num]
  exact h3


/-- **[BDKD05, Proposition 8.3 (i)] as printed fails**: with `(−1)^s(m − 2s)T`; false at `m = 3`,
`s = 1`, `p = 1`, `l = 1`, `P = (x₀, −x₁, 0)`, `φ = φ_o`, where `T_{−5,1}φ_o ≠ 0`. -/
theorem not_forall_rightDirac_cliffordSphericalU_at_even_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ, 1 ≤ l →
      rightDiracFunctional
          (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (euclideanCliffordGenerator i * b k * euclideanCliffordGenerator j) := by
  intro h
  have hQ := isVectorMonogenicHomogeneous_gradientSaddleSpace
  have hgrade : ∀ k : Fin 3, 𝐞 k ∈ euclideanGrade 3 1 := fun k => by
    rw [← range_ι_eq_euclideanGrade_one]; exact ⟨_, rfl⟩
  have h1 := h 3 1 1 (by norm_num) (Fin 3) gradientSaddleSpace 𝐞 hgrade hQ le_rfl saddleTestFunctionOdd
    contDiff_saddleTestFunctionOdd hasCompactSupport_saddleTestFunctionOdd 1 le_rfl
  rw [(dirac_cliffordSphericalUV_W_at_even (m := 3) (by norm_num) hQ
    sum_generator_mul_mul_generator_three contDiff_saddleTestFunctionOdd
    hasCompactSupport_saddleTestFunctionOdd 1).1] at h1
  have h3 := sub_left_injective (add_right_cancel h1)
  rw [← sub_eq_zero, ← sub_smul] at h3
  norm_num at h3
  refine cliffordSphericalT_gradientSaddleSpace_ne_zero (n := 3) (by norm_num) (by norm_num) ?_
  rw [show -((3 : ℕ) : ℝ) - 2 = -5 by norm_num]
  exact h3

/-- **[BDKD05, Proposition 8.3 (ii)] as printed fails**: with `(−1)^s(m − 2s)T`; false at
`m = 3`, `s = 1`, `p = 1`, `l = 0`, `P = (x₀, −x₁, 0)`, `φ = φ_o`, where `T_{−4,1}φ_o ≠ 0`. -/
theorem not_forall_rightDirac_cliffordSphericalU_at_odd_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ,
      rightDiracFunctional (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ := by
  intro h
  have hQ := isVectorMonogenicHomogeneous_gradientSaddleSpace
  have hgrade : ∀ k : Fin 3, 𝐞 k ∈ euclideanGrade 3 1 := fun k => by
    rw [← range_ι_eq_euclideanGrade_one]; exact ⟨_, rfl⟩
  have h1 := h 3 1 1 (by norm_num) (Fin 3) gradientSaddleSpace 𝐞 hgrade hQ le_rfl saddleTestFunctionOdd
    contDiff_saddleTestFunctionOdd hasCompactSupport_saddleTestFunctionOdd 0
  rw [(dirac_cliffordSphericalUV_W_at_odd (m := 3) (by norm_num) hQ
    sum_generator_mul_mul_generator_three contDiff_saddleTestFunctionOdd
    hasCompactSupport_saddleTestFunctionOdd 0).1] at h1
  have h3 := sub_left_injective h1
  rw [← sub_eq_zero, ← sub_smul] at h3
  norm_num at h3
  refine cliffordSphericalT_gradientSaddleSpace_ne_zero (n := 2) (by norm_num) (by norm_num) ?_
  rw [show -((2 : ℕ) : ℝ) - 2 = -4 by norm_num]
  exact h3

/-- **[BDKD05, Proposition 9.3 (ii)] as printed fails**: with `+a_m(−1)^{K+1}/((2K + 1)! C(K + 1))
P_p(∂^{2K+1}δ)`, written out as `+∑ⱼₖ (a_m/((2K + 1)! C(K + 1)))∂ⱼΔ^K(Pₖφ)(0) bₖeⱼ`, for the
`−` of `dirac_cliffordSphericalW_at_odd`; false at `m = 3`, `s = 1`, `p = 1`, `l = 1`,
`P = (x₀, −x₁, 0)`, `φ = φ_e`, where the scalar part of the δ-term is
`−∫(ω₀² − ω₁²)² dσ ≠ 0`. -/
theorem not_forall_leftDirac_cliffordSphericalW_at_odd_printed :
    ¬ ∀ (m p s : ℕ), 0 < m → ∀ (ι : Type) [Fintype ι] (P : ι → EuclideanPoint m → ℝ)
      (b : ι → EuclideanCliffordAlgebra m), (∀ k, b k ∈ euclideanGrade m s) →
      IsCliffordMonogenicHomogeneous p P b → 1 ≤ p → ∀ φ : EuclideanPoint m → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ l : ℕ,
      leftDiracFunctional (cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-(2 * (p : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) •
            cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
          ((-1 : ℝ) ^ s * ((m : ℝ) - 2 * s)) •
            cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
          ∑ j, ∑ k, ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
            ((2 * (p / 2 + l) + 1).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
            (b k * euclideanCliffordGenerator j) := by
  intro h
  have hQ := isVectorMonogenicHomogeneous_gradientSaddleSpace
  have hgrade : ∀ k : Fin 3, 𝐞 k ∈ euclideanGrade 3 1 := fun k => by
    rw [← range_ι_eq_euclideanGrade_one]; exact ⟨_, rfl⟩
  have h1 := h 3 1 1 (by norm_num) (Fin 3) gradientSaddleSpace 𝐞 hgrade hQ le_rfl saddleTestFunctionEven
    contDiff_saddleTestFunctionEven hasCompactSupport_saddleTestFunctionEven 1
  rw [(dirac_cliffordSphericalW_at_odd (m := 3) (by norm_num) hQ
    sum_generator_mul_mul_generator_three contDiff_saddleTestFunctionEven
    hasCompactSupport_saddleTestFunctionEven 1).1] at h1
  have key : ∀ (A U S : EuclideanCliffordAlgebra 3) (c c' : ℝ), c + c' = 0 →
      A - c • U - S = A + c' • U + S → S = 0 := by
    intro A U S c c' hc h
    have h2 : (2 : ℝ) • S = -((A - c • U - S) - (A + c' • U + S)) - (c + c') • U := by module
    rw [sub_eq_zero.2 h, hc, neg_zero, zero_smul, sub_zero] at h2
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hS := key _ _ _ _ _ (by norm_num) h1
  have hscal := congrArg (cliffordScalarCoord 3) hS
  simp only [map_sum, map_smul, cliffordScalarCoord_euclideanCliffordGenerator_mul, smul_eq_mul,
    mul_ite, mul_neg, mul_one, mul_zero, map_zero] at hscal
  have hpos := sum_integral_saddleTestFunctionEven_pos
  simp only [← iteratedDeriv_coordMean_saddleTestFunctionEven,
    hQ.iteratedDeriv_coordMean_odd (by norm_num) contDiff_saddleTestFunctionEven] at hpos
  simp only [Fin.sum_univ_three] at hpos hscal
  norm_num at hpos hscal
  simp only [div_div, mul_comm (6 : ℝ)] at hpos hscal
  linarith
end Errata

end CliffordAnalysis
