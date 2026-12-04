/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.SphericalMonogenicPrincipalValue

/-!
# The distributions `W_{λ,p}`: the symmetric spherical mean `Σ²_p` and `U_{λ,p}∂ = ∂V_{λ,p}`

[BDS03, §§4–5]. For a vector-valued homogeneous monogenic `P_p = ∑ₖ Pₖeₖ`
(`IsVectorMonogenicHomogeneous`), `μ = λ + m − 1`, `p_e = 2⌊p/2⌋` and `e = p − p_e`, the
generalized spherical mean `Σ²_p[φ] = (rᵉ/a_m)∫ ωP_p(ω)ω φ(rω) dσ` and the distribution
`⟨W_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ²_p[φ]⟩` complete the families `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}`
of [BDS04, §9] (`Spherical/SphericalMonogenicDistributions.lean`), the signum `ω` now on both
sides: `ωP_p(ω)ω = ∑ᵢₖⱼ ωᵢPₖ(ω)ωⱼ eᵢeₖeⱼ`, assembled from the real finite parts
`weightedFinitePart` (`sphericalMonogenicW`).

Most results are stated for `IsCliffordMonogenicHomogeneous p P b`, `P_p = ∑ₖ Pₖbₖ` with
constants `bₖ` satisfying `∑ᵢ eᵢbₖeᵢ = c bₖ`, which [BDKD05] uses for `s`-vector constants,
`c = (−1)^{s+1}(m − 2s)` (`Spherical/MultivectorSphericalMonogenic.lean`); the vector case is
`bₖ = eₖ`, `c = m − 2`.

* `sum_smul_generator_sandwich` — `aba = |a|²b − 2⟨a, b⟩a` for vectors, so that
  `sphericalMonogenicW_eq_sum_smul_generator`: `W_{λ,p}` is vector valued [BDS03, §5];
* `IsCliffordMonogenicHomogeneous.sandwichMean_taylor` — **[BDS03, Proposition 4.1]**: `Σ²_p[φ]` is
  even in `r`, its odd derivatives vanish at `0`, and
  `∂_r^{2l}Σ²_p[φ](0) = (2l)!/((2K)! C(K)) Δ^K(xP_pxφ)(0)`, `K = k + l + 1`, `k = ⌊p/2⌋`;
* `mul_sandwichMean_rightDirac`, `mul_sandwichMean_leftDirac` — **[BDS03, Proposition 4.2]**:
  `rΣ¹_p[∂φ] = rΣ³_p[φ∂] = (r∂_r + m + p_e)Σ²_p[φ] − (m − 2)Σ⁰_p[φ]`, from the flux identity of
  `ClassicalAnalysis/RadialDistribution/WeightedSphereMean.lean` and `(xP_p)∂ = ∂(P_px) = (m − 2)P_p`;
* `rightDirac_cliffordSphericalU`, `leftDirac_cliffordSphericalV` — **`U_{λ,p}∂ = ∂V_{λ,p} =
  (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}`** for every real `λ`, plus the pole term of the derivative
  rule of `Fp r₊^ν` at `ν = λ + m − 1 + p_e`; `dirac_cliffordSphericalUV_W_of_ne`,
  `dirac_cliffordSphericalUV_W_at_even`, `dirac_cliffordSphericalUV_W_at_odd` — **[BDS03,
  Propositions 5.1–5.3]**: no pole term off `ν ∈ {0, −2, −4, …}`, and at `ν = −2l` the term
  `a_m/((2K)! C(K)) xP_px Δ^Kδ`, `K = k + l + 1`;
* `cliffordSphericalW_eq_integral` — for `λ + p > −m`, `W_{λ,p}` is the locally integrable
  function `r^{λ+p}ωP_p(ω)ω`; `rightDirac_sphericalMonogenicU_neg_self` — [BDS03, Example 1];
* `IsVectorMonogenicHomogeneous.sum_integral_sphere_sandwich_eq_zero` — `∫ ωP_p(ω)ω dσ = 0` for
  `p ≥ 1`, from `(m + p)∫ωP_pω = (m − 2)∫P_p`; `tendsto_dual_sphericalMonogenicW_principalValue`
  — **`W_{−m−p,p} = Pv ωP_p(ω)ω/r^m`** [BDS03, §6], read through every linear functional.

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

/-! ## The sandwich `aba` of two vectors -/

/-- `(∑ aᵢeᵢ)(∑ bₖeₖ) + (∑ bₖeₖ)(∑ aᵢeᵢ) = −2⟨a, b⟩`. -/
theorem sum_smul_generator_mul_add_mul (a b : Fin m → ℝ) :
    (∑ i, a i • 𝐞 i) * (∑ k, b k • 𝐞 k) + (∑ k, b k • 𝐞 k) * (∑ i, a i • 𝐞 i) =
      (-2 * ∑ k, a k * b k) • (1 : EuclideanCliffordAlgebra m) := by
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_add, generator_mul_sum_add_sum_mul, smul_smul]
  rw [← Finset.sum_smul, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The sandwich of two vectors is a vector**: `aba = |a|²b − 2⟨a, b⟩a`. -/
theorem sum_smul_generator_sandwich (a b : Fin m → ℝ) :
    (∑ i, a i • 𝐞 i) * (∑ k, b k • 𝐞 k) * (∑ j, a j • 𝐞 j) =
      ∑ j, ((∑ i, a i ^ 2) * b j - 2 * (∑ k, a k * b k) * a j) • 𝐞 j := by
  have h1 := sum_smul_generator_mul_add_mul a b
  have h2 := sum_smul_generator_mul_self (m := m) a
  have e : (∑ i, a i • 𝐞 i) * (∑ k, b k • 𝐞 k) * (∑ j, a j • 𝐞 j) =
      ((∑ i, a i • 𝐞 i) * (∑ k, b k • 𝐞 k) + (∑ k, b k • 𝐞 k) * (∑ i, a i • 𝐞 i)) *
        (∑ j, a j • 𝐞 j) - (∑ k, b k • 𝐞 k) * ((∑ i, a i • 𝐞 i) * (∑ j, a j • 𝐞 j)) := by
    noncomm_ring
  rw [e, h1, h2]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, Finset.smul_sum, smul_smul,
    ← Finset.sum_sub_distrib, ← sub_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

/-- The triple sum `∑ᵢₖⱼ aᵢbₖaⱼ eᵢeₖeⱼ` is the product `aba`. -/
theorem sum_sum_sum_smul_generator_sandwich (a b : Fin m → ℝ) :
    ∑ i, ∑ k, ∑ j, (a i * b k * a j) • (𝐞 i * 𝐞 k * 𝐞 j) =
      (∑ i, a i • 𝐞 i) * (∑ k, b k • 𝐞 k) * (∑ j, a j • 𝐞 j) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm]

/-- For `|ω| = 1`, `ωcω = c − 2⟨ω, c⟩ω`, coordinatewise. -/
theorem sum_sum_sum_smul_generator_sandwich_of_sum_sq {a : Fin m → ℝ} (ha : ∑ i, a i ^ 2 = 1)
    (c : Fin m → ℝ) :
    ∑ i, ∑ k, ∑ j, (a i * c k * a j) • (𝐞 i * 𝐞 k * 𝐞 j) =
      ∑ j, (c j - 2 * (∑ k, a k * c k) * a j) • 𝐞 j := by
  rw [sum_sum_sum_smul_generator_sandwich, sum_smul_generator_sandwich]
  simp only [ha, one_mul]

/-! ## The distribution `W_{λ,p}` -/

variable (m) in
/-- **`⟨W_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ²_p[φ]⟩`** [BDS03, §5], `μ = λ + m − 1`,
`p_e = 2⌊p/2⌋`, `Σ²_p` the mean of `rᵉωP_p(ω)ωφ(rω)` [BDS03, §4]:
`∑ᵢₖⱼ ⟨Fp r₊^{μ+p_e}, rᵉ∫ ωᵢPₖ(ω)ωⱼφ(rω) dσ⟩ eᵢbₖeⱼ` for `P_p = ∑ₖ Pₖbₖ` ([BDKD05, §4]). -/
def cliffordSphericalW {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (s : ℝ) (φ : EuclideanPoint m → ℝ) :
    EuclideanCliffordAlgebra m :=
  ∑ i, ∑ k, ∑ j, weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun x => x i * P k x * x j) φ • (𝐞 i * b k * 𝐞 j)

variable (m) in
/-- **`W_{λ,p}`** [BDS03, §5] for a vector-valued `P_p = ∑ₖ Pₖeₖ`. -/
abbrev sphericalMonogenicW (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  cliffordSphericalW m p P 𝐞 s φ

section W

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

theorem IsCliffordMonogenicHomogeneous.contDiff_sandwich (hP : IsCliffordMonogenicHomogeneous p P b)
    (i : Fin m) (k : ι) (j : Fin m) : ContDiff ℝ ∞ (fun x : EuclideanPoint m => x i * P k x * x j) :=
  ((contDiff_apply ℝ (fun _ => ℝ) i).mul (hP.contDiff k)).mul (contDiff_apply ℝ (fun _ => ℝ) j)

theorem IsCliffordMonogenicHomogeneous.sandwich_homogeneous (hP : IsCliffordMonogenicHomogeneous p P b)
    (i : Fin m) (k : ι) (j : Fin m) : ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      (t • x) i * P k (t • x) * (t • x) j = t ^ (p + 2) * (x i * P k x * x j) := fun t _ x => by
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hP.homogeneous]
  ring

theorem IsCliffordMonogenicHomogeneous.sandwich_neg (hP : IsCliffordMonogenicHomogeneous p P b)
    (i : Fin m) (k : ι) (j : Fin m) (x : EuclideanPoint m) :
    (-x) i * P k (-x) * (-x) j = (-1) ^ p * (x i * P k x * x j) := by
  rw [Pi.neg_apply, Pi.neg_apply, hP.neg]
  ring

end W

section WVector

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {φ : EuclideanPoint m → ℝ}

/-- **`W_{λ,p}` is vector valued** [BDS03, §5]: by `ωP_p(ω)ω = P_p(ω) − 2⟨ω, P_p(ω)⟩ω`,
`⟨W_{λ,p}, φ⟩ = ∑ⱼ (⟨Fp, rᵉM_{Pⱼ}[φ]⟩ − 2⟨Fp, rᵉM_{xⱼ⟨x, P⟩}[φ]⟩) eⱼ`. -/
theorem sphericalMonogenicW_eq_sum_smul_generator (hP : IsVectorMonogenicHomogeneous p P)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) :
    sphericalMonogenicW m p P s φ = ∑ j,
      (weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P j) φ -
        2 * weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun x => x j * ∑ k, x k * P k x) φ) • 𝐞 j := by
  set ν := s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)
  have hcont : ∀ j, Continuous (fun x : EuclideanPoint m => x j * ∑ k, x k * P k x) := fun j =>
    (continuous_apply j).mul (continuous_finsetSum _ fun k _ =>
      (continuous_apply k).mul (hP.contDiff k).continuous)
  have h := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν
    (fun ikj : Fin m × Fin m × Fin m => fun x => x ikj.1 * P ikj.2.1 x * x ikj.2.2)
    (fun ikj => 𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2)
    (fun jb : Fin m × Bool => if jb.2 then P jb.1 else fun x => x jb.1 * ∑ k, x k * P k x)
    (fun jb => if jb.2 then 𝐞 jb.1 else (-2 : ℝ) • 𝐞 jb.1)
    (fun ikj => (hP.contDiff_sandwich _ _ _).continuous)
    (fun jb => by cases jb.2 <;> simp [hcont, (hP.contDiff _).continuous])
    (fun u => by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      rw [sum_sum_sum_smul_generator_sandwich_of_sum_sq (sum_sq_euclideanSpaceEquiv u)
        (fun k => P k (euclideanSpaceEquiv m u))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← add_smul]
      congr 1
      ring)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  rw [sphericalMonogenicW, cliffordSphericalW, h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  ring

end WVector

/-! ## `(xP_p)∂ = ∂(P_px) = (m − 2)P_p` in coordinates -/

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **`(xP_p)∂ = (m − 2)P_p`** [BDS03, §2], coordinatewise: `∑ⱼᵢₖ ∂ⱼ(xᵢPₖ) eᵢeₖeⱼ`. -/
theorem position_mul_rightDirac_coord {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    ∑ j, ∑ i, ∑ k, coordDeriv j (fun y => y i * P k y) x • (𝐞 i * b k * 𝐞 j) =
      ∑ k, P k x • (c • b k) := by
  classical
  simp only [coordDeriv_coord_mul (hP.contDiff _), add_smul, Finset.sum_add_distrib]
  have h1 : ∑ j, ∑ i, ∑ k, ((if i = j then (1 : ℝ) else 0) * P k x) • (𝐞 i * b k * 𝐞 j) =
      ∑ k, P k x • (c • b k) := by
    have : ∀ j, ∑ i, ∑ k, ((if i = j then (1 : ℝ) else 0) * P k x) • (𝐞 i * b k * 𝐞 j) =
        𝐞 j * (∑ k, P k x • b k) * 𝐞 j := fun j => by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
          smul_mul_assoc]
      · intro i _ hij
        simp [hij]
      · simp
    rw [Finset.sum_congr rfl fun j _ => this j, sum_generator_mul_sum_mul_generator hc]
    simp only [Finset.smul_sum, smul_comm c]
  have h2 : ∑ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • (𝐞 i * b k * 𝐞 j) = 0 := by
    have : ∀ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • (𝐞 i * b k * 𝐞 j) =
        (∑ i, x i • 𝐞 i) * ((∑ k, coordDeriv j (P k) x • b k) * 𝐞 j) := fun j => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    simp only [this, ← Finset.mul_sum]
    have hD : ∑ j, (∑ k, coordDeriv j (P k) x • b k) * 𝐞 j = 0 := by
      rw [← hP.right_coord x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _
    rw [hD, mul_zero]
  rw [h1, h2, add_zero]

/-- **`∂(P_px) = (m − 2)P_p`** [BDS03, §2], coordinatewise: `∑ⱼᵢₖ ∂ⱼ(xᵢPₖ) eⱼeₖeᵢ`. -/
theorem mul_position_leftDirac_coord {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    ∑ j, ∑ i, ∑ k, coordDeriv j (fun y => y i * P k y) x • (𝐞 j * b k * 𝐞 i) =
      ∑ k, P k x • (c • b k) := by
  classical
  simp only [coordDeriv_coord_mul (hP.contDiff _), add_smul, Finset.sum_add_distrib]
  have h1 : ∑ j, ∑ i, ∑ k, ((if i = j then (1 : ℝ) else 0) * P k x) • (𝐞 j * b k * 𝐞 i) =
      ∑ k, P k x • (c • b k) := by
    have : ∀ j, ∑ i, ∑ k, ((if i = j then (1 : ℝ) else 0) * P k x) • (𝐞 j * b k * 𝐞 i) =
        𝐞 j * (∑ k, P k x • b k) * 𝐞 j := fun j => by
      rw [Finset.sum_eq_single j]
      · simp only [↓reduceIte, one_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
          smul_mul_assoc]
      · intro i _ hij
        simp [hij]
      · simp
    rw [Finset.sum_congr rfl fun j _ => this j, sum_generator_mul_sum_mul_generator hc]
    simp only [Finset.smul_sum, smul_comm c]
  have h2 : ∑ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • (𝐞 j * b k * 𝐞 i) = 0 := by
    have : ∀ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • (𝐞 j * b k * 𝐞 i) =
        (𝐞 j * ∑ k, coordDeriv j (P k) x • b k) * ∑ i, x i • 𝐞 i := fun j => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm (x i)]
    simp only [this, ← Finset.sum_mul]
    have hD : ∑ j, 𝐞 j * ∑ k, coordDeriv j (P k) x • b k = 0 := by
      rw [← hP.left_coord x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
    rw [hD, zero_mul]
  rw [h1, h2, add_zero]

end IsCliffordMonogenicHomogeneous

/-! ## The mean `Σ²_p[φ]`: [BDS03, Propositions 4.1, 4.2] -/

section Means

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- `rᵉM_{xᵢPₖxⱼ}[φ]`, a coordinate of `a_mΣ²_p[φ]`, is even. -/
theorem IsCliffordMonogenicHomogeneous.sandwichMean_neg (hP : IsCliffordMonogenicHomogeneous p P b)
    (i : Fin m) (k : ι) (j : Fin m) (r : ℝ) :
    (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ (-r) =
      (-1) ^ 0 * (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) := by
  rw [sphereIntegralRadialWeight_neg (d := p) (hP.sandwich_neg i k j), neg_pow]
  have : ((-1 : ℝ) ^ (p % 2)) * (-1) ^ p = 1 := by
    rw [← pow_add]
    have : Even (p % 2 + p) := Nat.even_iff.2 (by omega)
    exact this.neg_one_pow
  linear_combination
    (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) * this

/-- **The even Taylor coefficients of `a_mΣ²_p[φ]`**: for `K = l + ⌊p/2⌋ + 1`,
`(rᵉM_{xᵢPₖxⱼ}[φ])^{(2l)}(0)/(2l)! = a_m Δ^K(xᵢPₖxⱼφ)(0)/((2K)! C(K))`. -/
theorem IsCliffordMonogenicHomogeneous.iteratedDeriv_sandwichMean_even (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (i : Fin m) (k : ι) (j : Fin m) (l : ℕ) :
    iteratedDeriv (2 * l)
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) 0 /
        ((2 * l).factorial : ℝ) =
      (sphereMeasure m).real univ *
          (hessianTrace^[l + p / 2 + 1] (fun x => x i * P k x * x j * φ x)) 0 /
        (2 ^ (2 * (l + p / 2 + 1)) * (l + p / 2 + 1).factorial / (2 * (l + p / 2 + 1)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 + 1 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2 + 1)).factorial : ℝ) := by
  have hF : ContDiff ℝ ∞
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) :=
    contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_sandwich i k j).continuous hφ _
  have hψ : ContDiff ℝ ∞ (fun x => x i * P k x * x j * φ x) :=
    (hP.contDiff_sandwich i k j).mul hφ
  have heq : EqOn (sphereIntegralRadial m (fun x => x i * P k x * x j * φ x))
      (fun r => r ^ (2 * (p / 2) + 2) * (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r)) (Ioi 0) := fun r hr => by
    have h := sphereIntegralRadial_mul_eq (φ := φ) (w := fun x => x i * P k x * x j) (q := p + 2)
      (hP.sandwich_homogeneous i k j) hr
    show _ = r ^ (2 * (p / 2) + 2) * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r)
    rw [h, ← mul_assoc, ← pow_add]
    congr 2
    omega
  have h := iteratedDeriv_zero_div_of_eqOn_pow_mul (contDiff_sphereIntegralRadial hψ) hF heq
    (2 * l)
  rw [← h, show 2 * l + (2 * (p / 2) + 2) = 2 * (l + p / 2 + 1) by ring,
    iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm hψ (l + p / 2 + 1)]

/-- **[BDS03, Proposition 4.1]** in coordinates, times `a_m`: `rᵉM_{xᵢPₖxⱼ}[φ]` is even, its odd
derivatives vanish at `0`, and its derivative of order `2l` at `0` is
`(2l)!/((2K)! C(K)) a_m Δ^K(xᵢPₖxⱼφ)(0)`, `K = ⌊p/2⌋ + l + 1`. -/
theorem IsCliffordMonogenicHomogeneous.sandwichMean_taylor (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (i : Fin m) (k : ι) (j : Fin m) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) 0 =
        0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l + 1)).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial / (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) := by
  refine ⟨fun r => by simpa using hP.sandwichMean_neg (φ := φ) i k j r, fun n hn =>
    iteratedDeriv_zero_eq_zero_of_parity
      (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_sandwich i k j).continuous hφ _)
      (hP.sandwichMean_neg i k j) (by simpa using hn), fun l => ?_⟩
  have h := hP.iteratedDeriv_sandwichMean_even hm hφ i k j l
  rw [show l + p / 2 + 1 = p / 2 + l + 1 by ring] at h
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hf] at h
  rw [h]
  ring

/-- **[BDS03, Proposition 4.2]**, first formula, times `a_m`: for `r > 0`,
`r a_mΣ¹_p[∂φ] = r ∂_r(a_mΣ²_p[φ]) + (m + p_e) a_mΣ²_p[φ] − (m − 2) a_mΣ⁰_p[φ]`, with
`a_mΣ¹_p[∂φ] = rᵉ∫ ωP_p(ω) ∂φ(rω) dσ = ∑ⱼᵢₖ rᵉM_{xᵢPₖ}[∂ⱼφ] eᵢeₖeⱼ`. -/
theorem mul_sandwichMean_rightDirac (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (𝐞 i * b k * 𝐞 j) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r • (𝐞 i * b k * 𝐞 j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) • (𝐞 i * b k * 𝐞 j) -
        c • ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k := by
  have hpt : ∀ j i k, r * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) * (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) -
        r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r :=
    fun j i k => by
      have h := mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ
        (hP.contDiff_coord_mul i k) (hP.coord_mul_homogeneous i k) j (p % 2) hr
      rw [show (fun x : EuclideanPoint m => x j * (x i * P k x)) =
        fun x => x i * P k x * x j from funext fun x => by ring] at h
      rw [h, show ((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ) = m + ((2 * (p / 2) : ℕ) : ℝ) by
        have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p; push_cast at this ⊢; linarith]
  have hH : ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
        (𝐞 i * b k * 𝐞 j) =
      ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (c • b k) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.2.1 * b jik.2.2 * 𝐞 jik.1) P (fun k => c • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.position_mul_rightDirac_coord hc _)
    simpa only [Fintype.sum_prod_type] using this
  have e1 : r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (𝐞 i * b k * 𝐞 j) =
      r • (∑ j, ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r • (𝐞 i * b k * 𝐞 j)) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • (∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) • (𝐞 i * b k * 𝐞 j)) -
        ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
          (𝐞 i * b k * 𝐞 j) := by
    simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [e1, hH, sum_sum_sum_comm_jik (fun i k j => deriv (fun t => t ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r • (𝐞 i * b k * 𝐞 j)),
    sum_sum_sum_comm_jik (fun i k j => (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) • (𝐞 i * b k * 𝐞 j)),
    Finset.smul_sum (s := Finset.univ) (r := c)]
  simp only [smul_comm c]

/-- **[BDS03, Proposition 4.2]**, second formula, times `a_m`: for `r > 0`,
`r a_mΣ³_p[φ∂] = r ∂_r(a_mΣ²_p[φ]) + (m + p_e) a_mΣ²_p[φ] − (m − 2) a_mΣ⁰_p[φ]`, with
`a_mΣ³_p[φ∂] = rᵉ∫ ∂φ(rω) P_p(ω)ω dσ = ∑ⱼᵢₖ rᵉM_{xᵢPₖ}[∂ⱼφ] eⱼeₖeᵢ`. -/
theorem mul_sandwichMean_leftDirac (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (𝐞 j * b k * 𝐞 i) =
      r • ∑ i, ∑ k, ∑ j, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r • (𝐞 i * b k * 𝐞 j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) • (𝐞 i * b k * 𝐞 j) -
        c • ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k := by
  have hpt : ∀ j i k, r * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x * x i) φ t) r +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) * (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x * x i) φ r) -
        r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r :=
    fun j i k => by
      have h := mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ
        (hP.contDiff_coord_mul i k) (hP.coord_mul_homogeneous i k) j (p % 2) hr
      rw [show (fun x : EuclideanPoint m => x j * (x i * P k x)) =
        fun x => x j * P k x * x i from funext fun x => by ring] at h
      rw [h, show ((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ) = m + ((2 * (p / 2) : ℕ) : ℝ) by
        have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p; push_cast at this ⊢; linarith]
  have hH : ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
        (𝐞 j * b k * 𝐞 i) =
      ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (c • b k) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * b jik.2.2 * 𝐞 jik.2.1) P (fun k => c • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.mul_position_leftDirac_coord hc _)
    simpa only [Fintype.sum_prod_type] using this
  have e1 : r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (𝐞 j * b k * 𝐞 i) =
      r • (∑ j, ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x * x i) φ t) r • (𝐞 j * b k * 𝐞 i)) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ)) • (∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x * x i) φ r) • (𝐞 j * b k * 𝐞 i)) -
        ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
          (𝐞 j * b k * 𝐞 i) := by
    simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [e1, hH, sum_sum_sum_comm_jki (fun i k j => deriv (fun t => t ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ t) r • (𝐞 i * b k * 𝐞 j)),
    sum_sum_sum_comm_jki (fun i k j => (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) • (𝐞 i * b k * 𝐞 j)),
    Finset.smul_sum (s := Finset.univ) (r := c)]
  simp only [smul_comm c]

end Means

/-! ## `U_{λ,p}∂ = ∂V_{λ,p}`: [BDS03, Propositions 5.1–5.3] -/

section Dirac

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **`U_{λ,p}∂ = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}` plus the pole term** [BDS03,
Propositions 5.1–5.3], for every real `λ`: with `ν = λ + m − 1 + p_e` and `ν + N > −1`,
`⟨U_{λ,p}∂, φ⟩ = (λ − 1)⟨W_{λ−1,p}, φ⟩ + (m − 2)⟨T_{λ−1,p}, φ⟩ + ∑ᵢₖⱼ cᵢₖⱼ eᵢeₖeⱼ`, `cᵢₖⱼ` the
pole term of `rᵉM_{xᵢPₖxⱼ}[φ]`. -/
theorem rightDirac_cliffordSphericalU (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    rightDiracFunctional (cliffordSphericalU m p P b s) φ =
      (s - 1) • cliffordSphericalW m p P b (s - 1) φ +
        c • cliffordSphericalT m p P b (s - 1) φ +
        ∑ i, ∑ k, ∑ j, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (𝐞 i * b k * 𝐞 j) := by
  have hw : ∀ (i : Fin m) (k : ι) (j : Fin m), (fun x : EuclideanPoint m => x j * (x i * P k x)) =
      fun x => x i * P k x * x j := fun i k j => funext fun x => by ring
  have hS2 : ∀ ν', ∑ j, ∑ i, ∑ k, weightedFinitePart m (p % 2) ν'
      (coordDeriv j (fun x => x i * P k x)) φ • (𝐞 i * b k * 𝐞 j) =
      c • ∑ k, weightedFinitePart m (p % 2) ν' (P k) φ • b k := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.2.1 * b jik.2.2 * 𝐞 jik.1) P (fun k => c • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.position_mul_rightDirac_coord hc _)
    simp only [Fintype.sum_prod_type] at this
    rw [this, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  simp only [rightDiracFunctional, cliffordSphericalU, Finset.sum_mul, smul_mul_assoc,
    ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_coord_mul hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, hw]
  rw [hS2, sum_sum_sum_comm_jik (fun i k j => ((s - 1) * weightedFinitePart m (p % 2)
      (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (fun x => x i * P k x * x j) φ) •
        (𝐞 i * b k * 𝐞 j)),
    sum_sum_sum_comm_jik (fun i k j => finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
      (𝐞 i * b k * 𝐞 j))]
  simp only [cliffordSphericalW, cliffordSphericalT, Finset.smul_sum, smul_smul]

/-- **`∂V_{λ,p} = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}` plus the pole term** [BDS03,
Propositions 5.1–5.3]: the same as `U_{λ,p}∂`. -/
theorem leftDirac_cliffordSphericalV (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    leftDiracFunctional (cliffordSphericalV m p P b s) φ =
      (s - 1) • cliffordSphericalW m p P b (s - 1) φ +
        c • cliffordSphericalT m p P b (s - 1) φ +
        ∑ i, ∑ k, ∑ j, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
          (𝐞 i * b k * 𝐞 j) := by
  have hw : ∀ (i : Fin m) (k : ι) (j : Fin m), (fun x : EuclideanPoint m => x j * (x i * P k x)) =
      fun x => x j * P k x * x i := fun i k j => funext fun x => by ring
  have hS2 : ∀ ν', ∑ j, ∑ i, ∑ k, weightedFinitePart m (p % 2) ν'
      (coordDeriv j (fun x => x i * P k x)) φ • (𝐞 j * b k * 𝐞 i) =
      c • ∑ k, weightedFinitePart m (p % 2) ν' (P k) φ • b k := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * b jik.2.2 * 𝐞 jik.2.1) P (fun k => c • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.mul_position_leftDirac_coord hc _)
    simp only [Fintype.sum_prod_type] at this
    rw [this, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _
  simp only [leftDiracFunctional, cliffordSphericalV, Finset.mul_sum, mul_smul_comm,
    ← Finset.sum_neg_distrib, ← neg_smul, ← mul_assoc]
  simp only [neg_weightedFinitePart_coordDeriv_coord_mul hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, hw]
  rw [hS2, sum_sum_sum_comm_jki (fun i k j => ((s - 1) * weightedFinitePart m (p % 2)
      (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (fun x => x i * P k x * x j) φ) •
        (𝐞 i * b k * 𝐞 j)),
    sum_sum_sum_comm_jki (fun i k j => finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) •
      (𝐞 i * b k * 𝐞 j))]
  simp only [cliffordSphericalW, cliffordSphericalT, Finset.smul_sum, smul_smul]

/-- The pole term of `rᵉM_{xᵢPₖxⱼ}[φ]` vanishes unless `ν = −2l` with `l ≥ 1`, or `ν = 0` with
`p` even: the odd derivatives vanish by parity, and `rᵉM_{xᵢPₖxⱼ}[φ]` vanishes at `0` for odd
`p`. -/
theorem IsCliffordMonogenicHomogeneous.pole_sandwichMean_eq_zero
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) {ν : ℝ}
    (hν : ∀ n : ℕ, Even n → (0 < n ∨ p % 2 = 0) → ν ≠ -n) (N : ℕ) (i : Fin m) (k : ι) (j : Fin m) :
    finitePartPoleTerm N ν
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) =
        0 := by
  refine finitePartPoleTerm_eq_zero fun n hn => ?_
  rcases Nat.even_or_odd n with he | ho
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      have hp : p % 2 ≠ 0 := fun h => hν 0 he (Or.inr h) (by simpa using hn)
      have h1 : p % 2 = 1 := by omega
      simp [h1]
    · exact absurd (by linarith) (hν n he (Or.inl hpos))
  · exact iteratedDeriv_zero_eq_zero_of_parity
      (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_sandwich i k j).continuous hφ _)
      (hP.sandwichMean_neg i k j) (by simpa using ho)

/-- **[BDS03, Proposition 5.1]**: `U_{λ,p}∂ = ∂V_{λ,p} = (λ − 1)W_{λ−1,p} + (m − 2)T_{λ−1,p}`
whenever `ν = λ + m − 1 + p_e` is no negative even integer and, for even `p`, not `0`. -/
theorem dirac_cliffordSphericalUV_W_of_ne (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, Even n → (0 < n ∨ p % 2 = 0) → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    rightDiracFunctional (cliffordSphericalU m p P b s) φ =
        (s - 1) • cliffordSphericalW m p P b (s - 1) φ +
          c • cliffordSphericalT m p P b (s - 1) φ ∧
      leftDiracFunctional (cliffordSphericalV m p P b s) φ =
        (s - 1) • cliffordSphericalW m p P b (s - 1) φ +
          c • cliffordSphericalT m p P b (s - 1) φ := by
  constructor
  · rw [rightDirac_cliffordSphericalU hm hP hc hφ hcs s (lt_add_floor_neg_add_one _)]
    simp only [hP.pole_sandwichMean_eq_zero hφ hν, zero_smul, Finset.sum_const_zero, add_zero]
  · rw [leftDirac_cliffordSphericalV hm hP hc hφ hcs s (lt_add_floor_neg_add_one _)]
    simp only [hP.pole_sandwichMean_eq_zero hφ hν, zero_smul, Finset.sum_const_zero, add_zero]

/-- **[BDS03, Propositions 5.2, 5.3 (i), (iii)]**: at `λ = −m − p_e − 2l + 1`, `l ≥ 0`,
`U_{λ,p}∂ = ∂V_{λ,p} = (m − 2)T_{λ−1,p} − (m + p_e + 2l)W_{λ−1,p} +
a_m/((2K)! C(K)) xP_px Δ^Kδ`, `K = ⌊p/2⌋ + l + 1`, the last term applied to `φ` written out as
`∑ᵢₖⱼ Δ^K(xᵢPₖxⱼφ)(0) eᵢeₖeⱼ`. -/
theorem dirac_cliffordSphericalUV_W_at_even (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    rightDiracFunctional
        (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        c • cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (𝐞 i * b k * 𝐞 j) ∧
      leftDiracFunctional
        (cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1)) φ =
        c • cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ +
          ∑ i, ∑ k, ∑ j, ((sphereMeasure m).real univ /
            ((2 * (p / 2 + l + 1)).factorial *
              (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
                (2 * (p / 2 + l + 1)).factorial *
                (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
            (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0) •
            (𝐞 i * b k * 𝐞 j) := by
  have hν : -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) =
      -((2 * l : ℕ) : ℝ) := by push_cast; ring
  have hN : -1 < -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 + m - 1 +
      ((2 * (p / 2) : ℕ) : ℝ) + ((2 * l : ℕ) : ℝ) := by rw [hν]; push_cast; linarith
  have hs : -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 - 1 =
      -m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l := by ring
  have hpole : ∀ i k j, finitePartPoleTerm (2 * l)
      (-(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) =
      (sphereMeasure m).real univ / ((2 * (p / 2 + l + 1)).factorial *
        (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial / (2 * (p / 2 + l + 1)).factorial *
          (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
        (hessianTrace^[p / 2 + l + 1] (fun x => x i * P k x * x j * φ x)) 0 := fun i k j => by
    rw [hν, finitePartPoleTerm_neg_nat le_rfl, hP.iteratedDeriv_sandwichMean_even hm hφ i k j l,
      show l + p / 2 + 1 = p / 2 + l + 1 by ring, div_div]
    ring
  constructor
  · rw [rightDirac_cliffordSphericalU hm hP hc hφ hcs _ hN]
    simp only [hpole]
    rw [hs]
    module
  · rw [leftDirac_cliffordSphericalV hm hP hc hφ hcs _ hN]
    simp only [hpole]
    rw [hs]
    module

/-- **[BDS03, Proposition 5.3 (ii), (iv)]**: at `λ = −m − p_e − 2l`, `l ≥ 0`,
`U_{λ,p}∂ = ∂V_{λ,p} = (m − 2)T_{λ−1,p} − (m + p_e + 2l + 1)W_{λ−1,p}`. -/
theorem dirac_cliffordSphericalUV_W_at_odd (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b) {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    rightDiracFunctional (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        c •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ ∧
      leftDiracFunctional (cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        c •
            cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ -
          ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l + 1) •
            cliffordSphericalW m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ := by
  have hν : ∀ n : ℕ, Even n → (0 < n ∨ p % 2 = 0) →
      -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n := by
    intro n hn _ h
    obtain ⟨a, rfl⟩ := hn
    have : (2 * (l : ℤ) + 1 : ℤ) = a + a := by
      have h' : (2 * l + 1 : ℝ) = (a + a : ℕ) := by push_cast at h ⊢; linarith
      exact_mod_cast h'
    omega
  obtain ⟨h1, h2⟩ := dirac_cliffordSphericalUV_W_of_ne hm hP hc hφ hcs hν
  constructor
  · rw [h1]
    module
  · rw [h2]
    module

end Dirac

/-! ## Above the poles, [BDS03, Example 1], and the principal value -/

section Examples

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} {φ : EuclideanPoint m → ℝ}

/-- **`Σ²_p[φ]` is vector valued** [BDS03, §4]: `a_mΣ²_p[φ](r) = ∑ⱼ (rᵉM_{Pⱼ}[φ](r) −
2rᵉM_{xⱼ⟨x, P⟩}[φ](r)) eⱼ`, by `ωP_p(ω)ω = P_p(ω) − 2⟨ω, P_p(ω)⟩ω`. -/
theorem sandwichMean_eq_sum_smul_generator (hP : IsVectorMonogenicHomogeneous p P)
    (hφ : Continuous φ) (r : ℝ) :
    ∑ i, ∑ k, ∑ j, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x * x j) φ r) • (𝐞 i * 𝐞 k * 𝐞 j) =
      ∑ j, (r ^ (p % 2) * sphereIntegralRadialWeight m (P j) φ r -
        2 * (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * ∑ k, x k * P k x) φ r)) •
          𝐞 j := by
  have hcont : ∀ j, Continuous (fun x : EuclideanPoint m => x j * ∑ k, x k * P k x) := fun j =>
    (continuous_apply j).mul (continuous_finsetSum _ fun k _ =>
      (continuous_apply k).mul (hP.contDiff k).continuous)
  have h := sum_mean_smul_congr hφ (p % 2) r
    (fun ikj : Fin m × Fin m × Fin m => fun x => x ikj.1 * P ikj.2.1 x * x ikj.2.2)
    (fun ikj => 𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2)
    (fun jb : Fin m × Bool => if jb.2 then P jb.1 else fun x => x jb.1 * ∑ k, x k * P k x)
    (fun jb => if jb.2 then 𝐞 jb.1 else (-2 : ℝ) • 𝐞 jb.1)
    (fun ikj => (hP.contDiff_sandwich _ _ _).continuous)
    (fun jb => by cases jb.2 <;> simp [hcont, (hP.contDiff _).continuous])
    (fun u => by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
      rw [sum_sum_sum_smul_generator_sandwich_of_sum_sq (sum_sq_euclideanSpaceEquiv u)
        (fun k => P k (euclideanSpaceEquiv m u))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← add_smul]
      congr 1
      ring)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, ← add_smul]
  congr 1
  ring

/-- **`W_{λ,p}` is the locally integrable function `r^{λ+p}ωP_p(ω)ω`** for `λ + p > −m`:
`⟨W_{λ,p}, φ⟩ = ∑ᵢₖⱼ ∫ |y|^{λ+p} ωᵢPₖ(ω)ωⱼ φ(y) dy eᵢeₖeⱼ`, `ω = y/|y|`. -/
theorem cliffordSphericalW_eq_integral {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} (hs : -(m : ℝ) < s + p) :
    cliffordSphericalW m p P b s φ = ∑ i, ∑ k, ∑ j, (∫ y, euclideanNorm y ^ (s + p) *
      (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * ((euclideanNorm y)⁻¹ • y) j *
        φ y)) • (𝐞 i * b k * 𝐞 j) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun j _ => ?_
  rw [weightedFinitePart_eq_integral hm (hP.contDiff_sandwich i k j).continuous hφ hcs (p % 2)
    (by have := cliffordSpherical_exponent_add_mod s p m; linarith),
    cliffordSpherical_exponent_add_mod]

/-- **[BDS03, §1]**: at `λ = −p` the distributions are the inner and outer spherical monogenics,
`T_{−p,p} = P_p(ω)`, `U_{−p,p} = ωP_p(ω)`, `V_{−p,p} = P_p(ω)ω`, `ω = y/|y|`. -/
theorem sphericalMonogenic_neg_self_eq_integral (hm : 0 < m)
    (hP : IsVectorMonogenicHomogeneous p P) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicT m p P (-p) φ =
        ∑ k, (∫ y, P k ((euclideanNorm y)⁻¹ • y) * φ y) • 𝐞 k ∧
      sphericalMonogenicU m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) • (𝐞 i * 𝐞 k) ∧
      sphericalMonogenicV m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) • (𝐞 k * 𝐞 i) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  simp only [sphericalMonogenicT, sphericalMonogenicU, sphericalMonogenicV]
  refine ⟨cliffordSphericalT_neg_self hm hP hφ hcs, ?_, ?_⟩
  · rw [cliffordSphericalU_eq_integral hm hP hφ hcs (by rw [neg_add_cancel]; linarith)]
    simp
  · rw [cliffordSphericalV_eq_integral hm hP hφ hcs (by rw [neg_add_cancel]; linarith)]
    simp

/-- **[BDS03, Example 1]**, `m ≥ 2`: `U_{−p,p} = ωP_p(ω)`, `T_{−p−1,p} = P_p(ω)/r`,
`W_{−p−1,p} = ωP_p(ω)ω/r`, and `U_{−p,p}∂ = ∂V_{−p,p} = (m − 2)P_p(ω)/r − (p + 1)ωP_p(ω)ω/r`:
Proposition 5.1 at `λ = −p`, `λ + m − 1 + p_e = m − 1 − e`. -/
theorem rightDirac_sphericalMonogenicU_neg_self (hm : 2 ≤ m) (hP : IsVectorMonogenicHomogeneous p P)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    sphericalMonogenicU m p P (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) • (𝐞 i * 𝐞 k) ∧
      sphericalMonogenicT m p P (-p - 1) φ = ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • 𝐞 k ∧
      sphericalMonogenicW m p P (-p - 1) φ = ∑ i, ∑ k, ∑ j, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) *
          ((euclideanNorm y)⁻¹ • y) j * φ y)) • (𝐞 i * 𝐞 k * 𝐞 j) ∧
      rightDiracFunctional (sphericalMonogenicU m p P (-p)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-p - 1) φ -
          ((p : ℝ) + 1) • sphericalMonogenicW m p P (-p - 1) φ ∧
      leftDiracFunctional (sphericalMonogenicV m p P (-p)) φ =
        ((m : ℝ) - 2) • sphericalMonogenicT m p P (-p - 1) φ -
          ((p : ℝ) + 1) • sphericalMonogenicW m p P (-p - 1) φ := by
  have hm0 : 0 < m := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hν : ∀ n : ℕ, Even n → (0 < n ∨ p % 2 = 0) →
      -(p : ℝ) + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n := fun n _ hc h => by
    have h1 := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
    have h4 : (n : ℝ) + m = 1 + ((p % 2 : ℕ) : ℝ) := by linarith
    have h5 : n + m = 1 + p % 2 := by exact_mod_cast h4
    omega
  obtain ⟨h1, h2⟩ := dirac_cliffordSphericalUV_W_of_ne hm0 hP
    sum_euclideanCliffordGenerator_sandwich hφ hcs hν
  simp only [sphericalMonogenicT, sphericalMonogenicU, sphericalMonogenicW]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cliffordSphericalU_eq_integral hm0 hP hφ hcs (by rw [neg_add_cancel]; linarith)]
    simp
  · rw [cliffordSphericalT_eq_integral hm0 hP hφ hcs (by linarith)]
    simp only [show -(p : ℝ) - 1 + p = -1 by ring]
  · rw [cliffordSphericalW_eq_integral hm0 hP hφ hcs (by linarith)]
    simp only [show -(p : ℝ) - 1 + p = -1 by ring]
  · rw [h1]
    module
  · rw [h2]
    module

/-- `(p + m)∫ ωᵢPₖ(ω)ωⱼ dσ = ∫ ∂ⱼ(xᵢPₖ)(ω) dσ`, the flux identity at `φ = 1`. -/
theorem IsVectorMonogenicHomogeneous.integral_sphere_coordDeriv_coord_mul (hm : 0 < m)
    (hP : IsVectorMonogenicHomogeneous p P) (i k j : Fin m) :
    ∫ u, coordDeriv j (fun x => x i * P k x) (euclideanSpaceEquiv m u) ∂sphereMeasure m =
      ((p : ℝ) + m) * ∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) j ∂sphereMeasure m := by
  have h := sphereIntegralRadialWeight_coordDeriv hm (φ := fun _ => (1 : ℝ)) contDiff_const
    (hP.contDiff_coord_mul i k) (hP.coord_mul_homogeneous i k) j one_pos
  have hc : ∀ w : EuclideanPoint m → ℝ, sphereIntegralRadialWeight m w (fun _ => 1) =
      fun _ => ∫ u, w (euclideanSpaceEquiv m u) ∂sphereMeasure m := fun w => by
    funext r; simp [sphereIntegralRadialWeight]
  have hd : coordDeriv j (fun _ : EuclideanPoint m => (1 : ℝ)) = fun _ => 0 := by
    funext y; simp [coordDeriv]
  have h0 : sphereIntegralRadialWeight m (fun x => x i * P k x) (fun _ => (0 : ℝ)) 1 = 0 := by
    simp [sphereIntegralRadialWeight]
  rw [hd, h0] at h
  simp only [hc, deriv_const, mul_zero, add_zero, zero_add] at h
  rw [h]
  push_cast
  congr 1
  · ring
  · congr 1
    funext u
    ring

/-- `(m + p)∫ ωP_p(ω)ω dσ = (m − 2)∫ P_p(ω) dσ`, assembled. -/
theorem IsVectorMonogenicHomogeneous.sum_integral_sphere_sandwich (hm : 0 < m)
    (hP : IsVectorMonogenicHomogeneous p P) :
    ((m : ℝ) + p) • ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i *
        P k (euclideanSpaceEquiv m u) * (euclideanSpaceEquiv m u) j ∂sphereMeasure m) •
        (𝐞 i * 𝐞 k * 𝐞 j) =
      ((m : ℝ) - 2) • ∑ k, (∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m) • 𝐞 k := by
  have h := sum_mean_smul_congr (φ := fun _ => (1 : ℝ)) continuous_const 0 1
    (fun jik : Fin m × Fin m × Fin m => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
    (fun jik => 𝐞 jik.2.1 * 𝐞 jik.2.2 * 𝐞 jik.1) P (fun k => ((m : ℝ) - 2) • 𝐞 k)
    (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
    (fun k => (hP.contDiff k).continuous) (fun u => by
      simp only [Fintype.sum_prod_type]
      exact hP.position_mul_rightDirac_coord sum_euclideanCliffordGenerator_sandwich _)
  simp only [Fintype.sum_prod_type, sphereIntegralRadialWeight, pow_zero, one_mul,
    mul_one] at h
  have e1 : ∑ j, ∑ i, ∑ k, (∫ u, coordDeriv j (fun x => x i * P k x) (euclideanSpaceEquiv m u)
      ∂sphereMeasure m) • (𝐞 i * 𝐞 k * 𝐞 j) =
      ((m : ℝ) + p) • ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i *
        P k (euclideanSpaceEquiv m u) * (euclideanSpaceEquiv m u) j ∂sphereMeasure m) •
        (𝐞 i * 𝐞 k * 𝐞 j) := by
    rw [sum_sum_sum_comm_jik (fun i k j => (∫ u, coordDeriv j (fun x => x i * P k x)
      (euclideanSpaceEquiv m u) ∂sphereMeasure m) • (𝐞 i * 𝐞 k * 𝐞 j)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hP.integral_sphere_coordDeriv_coord_mul hm i k j, smul_smul]
    congr 1
    ring
  rw [← e1, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

/-- **`∫_{S^{m−1}} ωP_p(ω)ω dσ = 0`** for `p ≥ 1` [BDS03, §6], assembled. -/
theorem IsVectorMonogenicHomogeneous.sum_integral_sphere_sandwich_eq_zero (hp : 1 ≤ p)
    (hP : IsVectorMonogenicHomogeneous p P) :
    ∑ i, ∑ k, ∑ j, (∫ u, (euclideanSpaceEquiv m u) i * P k (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) j ∂sphereMeasure m) • (𝐞 i * 𝐞 k * 𝐞 j) = 0 := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; simp
  have h := hP.sum_integral_sphere_sandwich hm
  simp only [hP.integral_sphere_eq_zero linearIndependent_euclideanCliffordGenerator hp, zero_smul, Finset.sum_const_zero, smul_zero] at h
  have hc : ((m : ℝ) + p) ≠ 0 := by positivity
  exact (smul_eq_zero.1 h).resolve_left hc

/-- **`W_{−m−p,p} = Pv ωP_p(ω)ω/r^m`** [BDS03, §6], `p ≥ 1`, read through every linear
functional: `ℓ⟨W_{−m−p,p}, φ⟩ = lim_{ε→0⁺} ∫_{|x|>ε} ℓ(ωP_p(ω)ω) φ(x)/|x|^m dV(x)`. -/
theorem tendsto_dual_sphericalMonogenicW_principalValue (hp : 1 ≤ p) (hm : 0 < m)
    (hP : IsVectorMonogenicHomogeneous p P) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) *
          (ℓ (ιₘ ((euclideanNorm y)⁻¹ • y) * (∑ k, P k ((euclideanNorm y)⁻¹ • y) • 𝐞 k) *
            ιₘ ((euclideanNorm y)⁻¹ • y)) * φ y))
      (𝓝[>] 0) (𝓝 (ℓ (sphericalMonogenicW m p P (-(m : ℝ) - p) φ))) := by
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  have hpt : ∀ y : EuclideanPoint m, ιₘ y * (∑ k, P k y • 𝐞 k) * ιₘ y =
      ∑ ikj : Fin m × Fin m × Fin m, (y ikj.1 * P ikj.2.1 y * y ikj.2.2) •
        (𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2) := fun y => by
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type]
    exact (sum_sum_sum_smul_generator_sandwich (fun i => y i) (fun k => P k y)).symm
  have hcw : ∀ ikj : Fin m × Fin m × Fin m,
      Continuous (fun x : EuclideanPoint m => x ikj.1 * P ikj.2.1 x * x ikj.2.2) := fun _ =>
    (hP.contDiff_sandwich _ _ _).continuous
  have hw : Continuous (fun y => ℓ (∑ ikj : Fin m × Fin m × Fin m,
      (y ikj.1 * P ikj.2.1 y * y ikj.2.2) • (𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2))) := by
    simp only [map_sum, map_smul]
    exact continuous_finsetSum _ fun ikj _ => (hcw ikj).smul continuous_const
  have hdual := dual_sum_weightedFinitePart_smul hφ hcs (p % 2)
    (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun (ikj : Fin m × Fin m × Fin m) x => x ikj.1 * P ikj.2.1 x * x ikj.2.2)
    (fun (ikj : Fin m × Fin m × Fin m) => 𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2) hcw ℓ
  have hW : sphericalMonogenicW m p P (-(m : ℝ) - p) φ = ∑ ikj : Fin m × Fin m × Fin m,
      weightedFinitePart m (p % 2) (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
        (fun x => x ikj.1 * P ikj.2.1 x * x ikj.2.2) φ • (𝐞 ikj.1 * 𝐞 ikj.2.1 * 𝐞 ikj.2.2) := by
    simp only [sphericalMonogenicW, cliffordSphericalW, Fintype.sum_prod_type]
  simp only [hpt]
  rw [hW, hdual, weightedFinitePart_eq_zero_add hw hφ hcs, principalValue_weightedExponent]
  refine tendsto_setIntegral_weight_div_rpow_neg hm hw hφ hcs ?_
  rw [sphereIntegralRadialWeight_zero]
  have hint : ∀ ikj : Fin m × Fin m × Fin m, Integrable (fun u : unitSphere m =>
      (euclideanSpaceEquiv m u) ikj.1 * P ikj.2.1 (euclideanSpaceEquiv m u) *
        (euclideanSpaceEquiv m u) ikj.2.2) (sphereMeasure m) := fun ikj =>
    integrable_sphereMeasure_of_continuous ((hcw ikj).comp
      ((euclideanSpaceEquiv m).continuous.comp continuous_subtype_val))
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [integral_finsetSum _ fun ikj _ => (hint ikj).mul_const _]
  simp only [integral_mul_const]
  have h0 := congrArg ℓ (hP.sum_integral_sphere_sandwich_eq_zero hp)
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h0
  simp only [Fintype.sum_prod_type]
  rw [h0, zero_mul]

end Examples

end CliffordAnalysis
