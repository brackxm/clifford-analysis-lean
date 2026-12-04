/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.WeightedSphereMean
public import CliffordAnalysis.Polynomial.HarmonicScalarPart
public import CliffordAnalysis.Spherical.DiracSpherical
public import CliffordAnalysis.Euclidean.InnerOuter
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# The distributions `T_{λ,p}`, `U_{λ,p}`, `V_{λ,p}` and the Dirac operator

[BDS04, §§7–11]. Let `P_p = ∑ₖ Pₖ eₖ` be a vector-valued homogeneous polynomial of degree `p`,
left and right monogenic (`IsVectorMonogenicHomogeneous`), `μ = λ + m − 1`, `p_e = 2⌊p/2⌋` the
even part of `p` and `e = p − p_e`. For a test function `φ` [BDS04, §9]

`⟨T_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁰_p[φ]⟩`, `⟨U_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ¹_p[φ]⟩`,
`⟨V_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ³_p[φ]⟩`,

with `a_mΣ⁰_p[φ] = rᵉ∫ P_p(ω)φ(rω) dσ`, `a_mΣ¹_p[φ] = rᵉ∫ ωP_p(ω)φ(rω) dσ` and
`a_mΣ³_p[φ] = rᵉ∫ P_p(ω)ωφ(rω) dσ` [BDS04, §8]: Clifford-valued, `ωP_p(ω) = ∑ᵢₖ ωᵢPₖ(ω) eᵢeₖ`,
`P_p(ω)ω = ∑ᵢₖ ωᵢPₖ(ω) eₖeᵢ`, and so assembled from the real finite parts
`weightedFinitePart` (`sphericalMonogenicT`, `sphericalMonogenicU`, `sphericalMonogenicV`). The
finite part is that of `ClassicalAnalysis/DistributionTheory/MonomialPseudofunction.lean`, for every real `λ`: the
pseudofunction at the poles, as in [BDS04, §1]. The Dirac operator acts on a Clifford-valued
functional `F` of real test functions from the left by `⟨∂F, φ⟩ = −∑ⱼ eⱼ⟨F, ∂ⱼφ⟩` and from the
right by `⟨F∂, φ⟩ = −∑ⱼ ⟨F, ∂ⱼφ⟩eⱼ` (`leftDiracFunctional`, `rightDiracFunctional`).

Most results are stated for `IsCliffordMonogenicHomogeneous p P b`, `P_p = ∑ₖ Pₖbₖ` with
constants `bₖ` satisfying `∑ᵢ eᵢbₖeᵢ = c bₖ`, which [BDKD05] uses for `s`-vector constants,
`c = (−1)^{s+1}(m − 2s)` (`Spherical/MultivectorSphericalMonogenic.lean`); the vector case is
`bₖ = eₖ`, `c = m − 2`.

* `IsVectorMonogenicHomogeneous.dirac_position_mul`, `.position_mul_rightDirac`,
  `.smoothDirac_mul_position`, `.euler`, `.hessianTrace_eq_zero` — [BDS04, §7]:
  `∂(xP_p) = (P_px)∂ = −(m + 2p)P_p`, `∂(P_px) = (m − 2)P_p`, `∑ⱼ xⱼ∂ⱼPₖ = pPₖ`, `ΔPₖ = 0`;
* `IsVectorMonogenicHomogeneous.smoothDirac_position_mul_mul_position` — **[BDS04, Lemma 7.1]**,
  `∂(xP_px) = −(m + 2p + 2)P_px − (m − 2)xP_p`;
* `IsVectorMonogenicHomogeneous.position_mul_smoothAngular_mul_position` — **[BDS04, Lemma 7.2]**
  as its proof concludes, `∂_ω(P_p(ω)ω) = −(p + 1)ωP_p(ω)ω + (m − 2)P_p(ω)`, `∂_ω = ωΓ`; the
  printed `−(p + 1)ωP_p(ω) + (m − 2)P_p(ω)` fails (`exists_position_mul_smoothAngular_ne_printed`);
* `IsVectorMonogenicHomogeneous.integral_sphere_eq_zero`, `.mean_zero` — [BDS04, Remark 8.3];
* `IsCliffordMonogenicHomogeneous.mean_taylor`, `.coordMean_taylor` — [BDS04, Propositions 8.1,
  8.4], the parities and the Taylor coefficients of the means at `r = 0`;
* `mul_mean_dirac_left`, `mul_mean_dirac_right`, `mul_mean_coord_dirac_left`,
  `mul_mean_coord_dirac_right` — [BDS04, Propositions 8.7, 8.8];
* `leftDirac_cliffordSphericalT`, `rightDirac_cliffordSphericalT`,
  `leftDirac_cliffordSphericalU`, `rightDirac_cliffordSphericalV` — **the four Dirac rules for
  every real `λ`**, `∂T_{λ,p} = λU_{λ−1,p}`, `T_{λ,p}∂ = λV_{λ−1,p}`,
  `∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}`, each with the pole term of the derivative
  rule of `Fp r₊^ν` at `ν = λ + m − 1 + p_e = −n`;
* `dirac_cliffordSpherical_of_ne`, `dirac_cliffordSphericalT_at_even`,
  `dirac_cliffordSphericalT_at_odd`, `dirac_cliffordSphericalUV_at_even`,
  `dirac_cliffordSphericalUV_at_odd` — **the cases of [BDS04, Propositions 10.1, 10.3, 10.5,
  11.1, 11.4, 11.5]**: no pole term off the integers; for `T` only at `ν = −2l − 1`, carried by
  `∂^{2k+2l+1}δ` (`∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eⱼeₖ`, `K = k + l`); for `U`, `V` only at `ν = −2l`, carried
  by `P_pΔ^{k+l}δ`;
* `cliffordSphericalT_eq_integral`, `cliffordSphericalU_eq_integral`,
  `cliffordSphericalV_eq_integral` — for `λ + p > −m` the distributions are the locally
  integrable functions `r^{λ+p}P_p(ω)`, `r^{λ+p}ωP_p(ω)`, `r^{λ+p}P_p(ω)ω` [BDS04, Examples 10.2,
  11.2, 11.3, Remark 10.4]; `tendsto_cliffordSphericalT_principalValue` — `T_{−m−p,p} =
  Pv P_p(ω)/r^m` [BDS04, Example 9.1];
* `exists_dirac_sphericalMonogenicT_ne_printed` — the printed sign of [BDS04, Remark 10.4],
  `∂(P_{2k+1}(ω)/r^{m−2}) = −(m + 2k − 1)a_mE_mP_{2k+1}(ω)` with `E_m = x̄/(a_m|x|^m)`, fails.

The coordinate identities are those of `ClassicalAnalysis/RadialDistribution/WeightedSphereMean.lean`; the Clifford ones are
`(∑ xⱼeⱼ)² = −|x|²`, `∂P_p = P_p∂ = 0` and the ones above, assembled by
`sum_weightedFinitePart_smul_congr`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Clifford identities -/

/-- `(∑ aᵢeᵢ)(∑ aᵢeᵢ) = −(∑ aᵢ²)`. -/
theorem sum_smul_generator_mul_self (a : Fin m → ℝ) :
    (∑ i, a i • euclideanCliffordGenerator i) * (∑ i, a i • euclideanCliffordGenerator i) =
      (-∑ i, a i ^ 2) • (1 : EuclideanCliffordAlgebra m) := by
  have h := ι_eq_sum_smul_generator a
  simp only [euclideanCliffordGenerator]
  rw [← h, CliffordAlgebra.ι_sq_scalar, euclideanQuadraticForm_eq_neg_sum,
    Algebra.algebraMap_eq_smul_one]

/-- `eⱼ(∑ aᵢeᵢ) + (∑ aᵢeᵢ)eⱼ = −2aⱼ`. -/
theorem generator_mul_sum_add_sum_mul (a : Fin m → ℝ) (j : Fin m) :
    euclideanCliffordGenerator j * (∑ i, a i • euclideanCliffordGenerator i) +
      (∑ i, a i • euclideanCliffordGenerator i) * euclideanCliffordGenerator j =
      (-2 * a j) • (1 : EuclideanCliffordAlgebra m) := by
  classical
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  have : ∀ i, euclideanCliffordGenerator j * (a i • euclideanCliffordGenerator i) +
      a i • euclideanCliffordGenerator i * euclideanCliffordGenerator j =
      a i • (euclideanCliffordGenerator j * euclideanCliffordGenerator i +
        euclideanCliffordGenerator i * euclideanCliffordGenerator j) := fun i => by
    rw [mul_smul_comm, smul_mul_assoc, smul_add]
  simp only [this, euclideanCliffordGenerator_anticommutator]
  rw [Finset.sum_eq_single j]
  · simp only [ite_true]
    rw [show (-2 : EuclideanCliffordAlgebra m) = (-2 : ℝ) • (1 : EuclideanCliffordAlgebra m) by
      rw [neg_smul, neg_inj, two_smul, one_add_one_eq_two], smul_smul]
    ring_nf
  · intro i _ hij
    simp [Ne.symm hij]
  · simp

/-! ## Homogeneous monogenic polynomials in a family of constants -/

/-- **`P_p = ∑ₖ Pₖ bₖ` is a homogeneous monogenic of degree `p`** in the constants `bₖ` of
`Cl_{0,m}` [BDS04, §7], [BDKD05, §3]: the coordinates are smooth, homogeneous of degree `p`
(`Pₖ(tx) = tᵖPₖ(x)` for every real `t`, as for a homogeneous polynomial), and `P_p` is left and
right monogenic, `∂P_p = P_p∂ = 0`. With `bₖ = eₖ` it is vector valued
(`IsVectorMonogenicHomogeneous`), with `b_A = e_A`, `#A = s`, it is `s`-vector valued. -/
structure IsCliffordMonogenicHomogeneous {ι : Type*} [Fintype ι] (p : ℕ)
    (P : ι → EuclideanPoint m → ℝ) (b : ι → EuclideanCliffordAlgebra m) : Prop where
  contDiff : ∀ k, ContDiff ℝ ∞ (P k)
  homogeneous : ∀ k (t : ℝ) x, P k (t • x) = t ^ p * P k x
  left : smoothDirac (fun x => ∑ k, P k x • b k) = 0
  right : smoothRightDirac (fun x => ∑ k, P k x • b k) = 0

/-- **`P_p = ∑ₖ Pₖ eₖ` is a vector-valued homogeneous monogenic of degree `p`** [BDS04, §7]. -/
abbrev IsVectorMonogenicHomogeneous (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) : Prop :=
  IsCliffordMonogenicHomogeneous p P euclideanCliffordGenerator

/-- The line derivative of a differentiable function in the direction `eᵢ` is `∂ᵢ`. -/
theorem hasDerivAt_update_coordDeriv {f : EuclideanPoint m → ℝ} (hf : Differentiable ℝ f)
    (x : EuclideanPoint m) (i : Fin m) :
    HasDerivAt (fun t : ℝ => f (Function.update x i t)) (coordDeriv i f x) (x i) := by
  classical
  have h := (hf (Function.update x i (x i))).hasFDerivAt.comp_hasDerivAt (x i)
    (hasDerivAt_update x i (x i))
  rw [Function.update_eq_self] at h
  exact h

theorem smoothPartial_vector {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m}
    (hP : ∀ k, Differentiable ℝ (P k)) (i : Fin m) (x : EuclideanPoint m) :
    smoothPartial i (fun y => ∑ k, P k y • b k) x = ∑ k, coordDeriv i (P k) x • b k :=
  smoothPartial_sum_smul_apply i x P _ _ fun k => hasDerivAt_update_coordDeriv (hP k) x i

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

theorem differentiable (k : ι) : Differentiable ℝ (P k) :=
  (hP.contDiff k).differentiable (by simp)

/-- `∂P_p = ∑ⱼₖ ∂ⱼPₖ eⱼeₖ = 0`. -/
theorem left_coord (x : EuclideanPoint m) :
    ∑ j, ∑ k, coordDeriv j (P k) x • (euclideanCliffordGenerator j * b k)
      = 0 := by
  have h := congrFun hP.left x
  simp only [smoothDirac, Pi.zero_apply, smoothPartial_vector hP.differentiable] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_smul_comm]
  rfl

/-- `P_p∂ = ∑ⱼₖ ∂ⱼPₖ eₖeⱼ = 0`. -/
theorem right_coord (x : EuclideanPoint m) :
    ∑ j, ∑ k, coordDeriv j (P k) x • (b k * euclideanCliffordGenerator j)
      = 0 := by
  have h := congrFun hP.right x
  simp only [smoothRightDirac, Pi.zero_apply, smoothPartial_vector hP.differentiable] at h
  rw [← h]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc]
  rfl

theorem homogeneous_pos (k : ι) : ∀ t : ℝ, 0 < t → ∀ x, P k (t • x) = t ^ p * P k x :=
  fun t _ x => hP.homogeneous k t x

/-- **Euler's identity** `∑ⱼ xⱼ∂ⱼPₖ = pPₖ`. -/
theorem euler (k : ι) (x : EuclideanPoint m) :
    ∑ j, x j * coordDeriv j (P k) x = p * P k x := by
  have hfun : (fun t : ℝ => P k (t • x)) = fun t => t ^ p * P k x :=
    funext fun t => hP.homogeneous k t x
  have h1 : HasDerivAt (fun t : ℝ => P k (t • x)) (fderiv ℝ (P k) x x) 1 := by
    have := (hP.differentiable k ((1 : ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ)
      ((hasDerivAt_id (1 : ℝ)).smul_const x)
    simp only [one_smul, id] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => t ^ p * P k x) (p * P k x) 1 := by
    simpa using (hasDerivAt_pow p (1 : ℝ)).mul_const (P k x)
  rw [hfun] at h1
  rw [← h1.unique h2, fderiv_apply_eq_sum_coordDeriv]

/-- **The odd parity of `ωᵢPₖ`**: `(xᵢPₖ)(−x) = (−1)^{p+1}(xᵢPₖ)(x)`. -/
theorem coord_mul_neg (i : Fin m) (k : ι) (x : EuclideanPoint m) :
    (-x) i * P k (-x) = (-1) ^ (p + 1) * (x i * P k x) := by
  have := hP.homogeneous k (-1) x
  rw [neg_one_smul] at this
  rw [this, Pi.neg_apply, pow_succ]
  ring

theorem neg (k : ι) (x : EuclideanPoint m) : P k (-x) = (-1) ^ p * P k x := by
  have := hP.homogeneous k (-1) x
  rwa [neg_one_smul] at this

end IsCliffordMonogenicHomogeneous

/-! ## The distributions -/

variable (m) in
/-- **`⟨T_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ⁰_p[φ]⟩`** [BDS04, §9], [BDKD05, §4], `μ = λ + m − 1`,
`p_e = 2⌊p/2⌋`, for `P_p = ∑ₖ Pₖbₖ`: `∑ₖ ⟨Fp r₊^{μ+p_e}, rᵉ∫ Pₖ(ω)φ(rω) dσ⟩ bₖ`, `e = p − p_e`. -/
def cliffordSphericalT {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (s : ℝ) (φ : EuclideanPoint m → ℝ) :
    EuclideanCliffordAlgebra m :=
  ∑ k, weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ • b k

variable (m) in
/-- **`⟨U_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ¹_p[φ]⟩`** [BDS04, §9], [BDKD05, §4], `Σ¹_p` the mean
of `rᵉωP_p(ω)φ(rω)`: `∑ᵢₖ ⟨Fp r₊^{μ+p_e}, rᵉ∫ ωᵢPₖ(ω)φ(rω) dσ⟩ eᵢbₖ`. -/
def cliffordSphericalU {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (s : ℝ) (φ : EuclideanPoint m → ℝ) :
    EuclideanCliffordAlgebra m :=
  ∑ i, ∑ k, weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun x => x i * P k x) φ • (euclideanCliffordGenerator i * b k)

variable (m) in
/-- **`⟨V_{λ,p}, φ⟩ = a_m⟨Fp r₊^{μ+p_e}, Σ³_p[φ]⟩`** [BDS04, §9], [BDKD05, §4], `Σ³_p` the mean
of `rᵉP_p(ω)ωφ(rω)`: `∑ᵢₖ ⟨Fp r₊^{μ+p_e}, rᵉ∫ ωᵢPₖ(ω)φ(rω) dσ⟩ bₖeᵢ`. -/
def cliffordSphericalV {ι : Type*} [Fintype ι] (p : ℕ) (P : ι → EuclideanPoint m → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) (s : ℝ) (φ : EuclideanPoint m → ℝ) :
    EuclideanCliffordAlgebra m :=
  ∑ i, ∑ k, weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
    (fun x => x i * P k x) φ • (b k * euclideanCliffordGenerator i)

variable (m) in
/-- **`T_{λ,p}`** [BDS04, §9] for a vector-valued `P_p = ∑ₖ Pₖeₖ`. -/
abbrev sphericalMonogenicT (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  cliffordSphericalT m p P euclideanCliffordGenerator s φ

variable (m) in
/-- **`U_{λ,p}`** [BDS04, §9] for a vector-valued `P_p`. -/
abbrev sphericalMonogenicU (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  cliffordSphericalU m p P euclideanCliffordGenerator s φ

variable (m) in
/-- **`V_{λ,p}`** [BDS04, §9] for a vector-valued `P_p`. -/
abbrev sphericalMonogenicV (p : ℕ) (P : Fin m → EuclideanPoint m → ℝ) (s : ℝ)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  cliffordSphericalV m p P euclideanCliffordGenerator s φ

/-- **The Dirac operator from the left** on a Clifford-valued functional of real test functions:
`⟨∂F, φ⟩ = −∑ⱼ eⱼ⟨F, ∂ⱼφ⟩`. -/
def leftDiracFunctional (F : (EuclideanPoint m → ℝ) → EuclideanCliffordAlgebra m)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  -∑ j, euclideanCliffordGenerator j * F (coordDeriv j φ)

/-- **The Dirac operator from the right**: `⟨F∂, φ⟩ = −∑ⱼ ⟨F, ∂ⱼφ⟩eⱼ`. -/
def rightDiracFunctional (F : (EuclideanPoint m → ℝ) → EuclideanCliffordAlgebra m)
    (φ : EuclideanPoint m → ℝ) : EuclideanCliffordAlgebra m :=
  -∑ j, F (coordDeriv j φ) * euclideanCliffordGenerator j

/-! ## The Dirac operator on `T_{λ,p}` -/

section T

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- `∂T_{λ,p}`, one coordinate pair at a time: for `ν = λ + m − 1 + p_e` and `ν + N > −1`,
`−⟨Fp r^ν, rᵉM_{Pₖ}[∂ⱼφ]⟩ = λ⟨Fp r^{ν−1}, rᵉM_{xⱼPₖ}[φ]⟩ + ⟨Fp r^{ν−1}, rᵉM_{∂ⱼPₖ}[φ]⟩ +`
pole term. -/
theorem neg_weightedFinitePart_coordDeriv_vector (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (s : ℝ) {N : ℕ} (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) (j : Fin m) (k : ι) :
    -weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) (coordDeriv j φ) =
      s * weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun x => x j * P k x) φ +
        weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (coordDeriv j (P k)) φ +
        finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) := by
  have h := neg_weightedFinitePart_coordDeriv hm hφ hcs (hP.contDiff k) (hP.homogeneous_pos k) j
    (p % 2) hN
  have e1 : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) - ((p : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) = s := by
    rw [← natCast_two_mul_div_two_add_mod_two (R := ℝ) p]; ring
  have e2 : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) - 1 = s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) := by
    ring
  rw [e1, e2] at h
  rw [h, finitePartPoleTerm]

/-- **`∂T_{λ,p} = λU_{λ−1,p}` plus the pole term** [BDS04, Propositions 10.1, 10.3, 10.5], for
every real `λ`: with `ν = λ + m − 1 + p_e` and `ν + N > −1`,
`⟨∂T_{λ,p}, φ⟩ = λ⟨U_{λ−1,p}, φ⟩ + ∑ⱼₖ cⱼₖ eⱼeₖ`, `cⱼₖ` the pole term of
`rᵉM_{xⱼPₖ}[φ]`. -/
theorem leftDirac_cliffordSphericalT (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    leftDiracFunctional (cliffordSphericalT m p P b s) φ =
      s • cliffordSphericalU m p P b (s - 1) φ +
        ∑ j, ∑ k, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) •
          (euclideanCliffordGenerator j * b k) := by
  have hzero : ∑ j, ∑ k, weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      (coordDeriv j (P k)) φ •
      (euclideanCliffordGenerator j * b k) = 0 := by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2)
      (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (fun jk : Fin m × ι => coordDeriv jk.1 (P jk.2))
      (fun jk => euclideanCliffordGenerator jk.1 * b jk.2)
      (fun _ : Empty => 0) (fun _ => 0)
      (fun jk => (contDiff_coordDeriv (hP.contDiff jk.2) jk.1).continuous)
      (fun _ => continuous_const) (fun u => by
        simp only [Fintype.sum_prod_type, Finset.univ_eq_empty, Finset.sum_empty]
        exact hP.left_coord _)
    simpa [Fintype.sum_prod_type] using this
  simp only [leftDiracFunctional, cliffordSphericalT, cliffordSphericalU, Finset.mul_sum,
    mul_smul_comm, ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_vector hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [hzero, add_zero]

/-- **`T_{λ,p}∂ = λV_{λ−1,p}` plus the pole term** [BDS04, Propositions 10.1, 10.3, 10.5, "and
similar formulae for `T_{λ,p}∂`"]: `⟨T_{λ,p}∂, φ⟩ = λ⟨V_{λ−1,p}, φ⟩ + ∑ⱼₖ cⱼₖ eₖeⱼ`. -/
theorem rightDirac_cliffordSphericalT (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    rightDiracFunctional (cliffordSphericalT m p P b s) φ =
      s • cliffordSphericalV m p P b (s - 1) φ +
        ∑ j, ∑ k, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) •
          (b k * euclideanCliffordGenerator j) := by
  have hzero : ∑ j, ∑ k, weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
      (coordDeriv j (P k)) φ •
      (b k * euclideanCliffordGenerator j) = 0 := by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2)
      (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (fun jk : Fin m × ι => coordDeriv jk.1 (P jk.2))
      (fun jk => b jk.2 * euclideanCliffordGenerator jk.1)
      (fun _ : Empty => 0) (fun _ => 0)
      (fun jk => (contDiff_coordDeriv (hP.contDiff jk.2) jk.1).continuous)
      (fun _ => continuous_const) (fun u => by
        simp only [Fintype.sum_prod_type, Finset.univ_eq_empty, Finset.sum_empty]
        exact hP.right_coord _)
    simpa [Fintype.sum_prod_type] using this
  simp only [rightDiracFunctional, cliffordSphericalT, cliffordSphericalV, Finset.sum_mul,
    smul_mul_assoc, ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_vector hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_smul]
  rw [hzero, add_zero]

end T

/-! ## Products of vectors -/

local notation "𝐞" => euclideanCliffordGenerator

theorem sum_sum_sum_smul_generator_mul_left {ι : Type*} [Fintype ι] (a v : Fin m → ℝ) (c : ι → ℝ)
    (b : ι → EuclideanCliffordAlgebra m) :
    ∑ j, ∑ i, ∑ k, (a j * (v i * c k)) • (𝐞 j * (𝐞 i * b k)) =
      (∑ j, a j • 𝐞 j) * ((∑ i, v i • 𝐞 i) * (∑ k, c k • b k)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm, smul_mul_smul_comm]

theorem sum_sum_sum_smul_generator_mul_right {ι : Type*} [Fintype ι] (a v : Fin m → ℝ)
    (c : ι → ℝ) (b : ι → EuclideanCliffordAlgebra m) :
    ∑ j, ∑ i, ∑ k, (a j * (v i * c k)) • ((b k * 𝐞 i) * 𝐞 j) =
      ((∑ k, c k • b k) * (∑ i, v i • 𝐞 i)) * (∑ j, a j • 𝐞 j) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun i _ => ?_
  congr 1
  ring

/-- On the sphere, `ω ω P(ω) = −P(ω)`, coordinatewise. -/
theorem sum_sum_sum_smul_generator_mul_left_sphere {ι : Type*} [Fintype ι] (u : unitSphere m)
    (c : ι → ℝ) (b : ι → EuclideanCliffordAlgebra m) :
    ∑ j, ∑ i, ∑ k, ((u : EuclideanSpace ℝ (Fin m)) j * ((u : EuclideanSpace ℝ (Fin m)) i *
      c k)) • (𝐞 j * (𝐞 i * b k)) = ∑ k, c k • (-b k) := by
  rw [sum_sum_sum_smul_generator_mul_left, ← mul_assoc, sum_smul_generator_mul_self]
  have : ∑ i, (u : EuclideanSpace ℝ (Fin m)) i ^ 2 = 1 := sum_sq_euclideanSpaceEquiv u
  rw [this, neg_smul, one_smul, neg_one_mul]
  simp only [smul_neg, Finset.sum_neg_distrib]

/-- On the sphere, `P(ω) ω ω = −P(ω)`, coordinatewise. -/
theorem sum_sum_sum_smul_generator_mul_right_sphere {ι : Type*} [Fintype ι] (u : unitSphere m)
    (c : ι → ℝ) (b : ι → EuclideanCliffordAlgebra m) :
    ∑ j, ∑ i, ∑ k, ((u : EuclideanSpace ℝ (Fin m)) j * ((u : EuclideanSpace ℝ (Fin m)) i *
      c k)) • ((b k * 𝐞 i) * 𝐞 j) = ∑ k, c k • (-b k) := by
  rw [sum_sum_sum_smul_generator_mul_right, mul_assoc, sum_smul_generator_mul_self]
  have : ∑ i, (u : EuclideanSpace ℝ (Fin m)) i ^ 2 = 1 := sum_sq_euclideanSpaceEquiv u
  rw [this, neg_smul, one_smul, mul_neg_one]
  simp only [smul_neg, Finset.sum_neg_distrib]

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **`∂(xP_p) = −(m + 2p)P_p`** [BDS04, §7], coordinatewise. -/
theorem dirac_position_mul (x : EuclideanPoint m) :
    ∑ j, ∑ i, ∑ k, coordDeriv j (fun y => y i * P k y) x • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, P k x • (-((m : ℝ) + 2 * p) • b k) := by
  classical
  simp only [coordDeriv_coord_mul (hP.contDiff _), add_smul, Finset.sum_add_distrib]
  -- the `δᵢⱼ` part
  have h1 : ∑ j, ∑ i, ∑ k, ((if i = j then 1 else 0) * P k x) • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, P k x • (-(m : ℝ) • b k) := by
    have : ∀ j, ∑ i, ∑ k, ((if i = j then (1 : ℝ) else 0) * P k x) • (𝐞 j * (𝐞 i * b k)) =
        ∑ k, P k x • (-b k) := fun j => by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [↓reduceIte, one_mul]
        rw [← mul_assoc, euclideanCliffordGenerator_sq, neg_one_mul]
      · intro i _ hij
        simp [hij]
      · simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, neg_smul]
  -- the derivative part
  have h2 : ∑ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, P k x • (-(2 * (p : ℝ)) • b k) := by
    have hrow : ∀ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • (𝐞 j * (𝐞 i * b k)) =
        (𝐞 j * ∑ i, x i • 𝐞 i) * ∑ k, coordDeriv j (P k) x • b k := fun j => by
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [mul_comm (x i)]
    simp only [hrow]
    have hanti : ∀ j, 𝐞 j * (∑ i, x i • 𝐞 i) =
        -((∑ i, x i • 𝐞 i) * 𝐞 j) + (-2 * x j) • (1 : EuclideanCliffordAlgebra m) := fun j => by
      rw [← generator_mul_sum_add_sum_mul]; abel
    simp only [hanti, add_mul, neg_mul, one_mul, smul_mul_assoc, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
    have hD : ∑ j, 𝐞 j * ∑ k, coordDeriv j (P k) x • b k = 0 := by
      rw [← hP.left_coord x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_smul_comm _ _ _
    rw [hD, mul_zero, neg_zero, zero_add]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    have e : ∑ i, -(2 * x i) * coordDeriv i (P k) x = -(2 * (p * P k x)) := by
      rw [← hP.euler k x, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    congr 1
    simp only [← neg_mul] at e ⊢
    rw [e]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add, ← add_smul]
  congr 2
  ring

/-- **`(P_px)∂ = −(m + 2p)P_p`** [BDS04, §7], coordinatewise. -/
theorem position_mul_rightDirac (x : EuclideanPoint m) :
    ∑ j, ∑ i, ∑ k, coordDeriv j (fun y => y i * P k y) x • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, P k x • (-((m : ℝ) + 2 * p) • b k) := by
  classical
  simp only [coordDeriv_coord_mul (hP.contDiff _), add_smul, Finset.sum_add_distrib]
  have h1 : ∑ j, ∑ i, ∑ k, ((if i = j then 1 else 0) * P k x) • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, P k x • (-(m : ℝ) • b k) := by
    have : ∀ j, ∑ i, ∑ k, ((if i = j then (1 : ℝ) else 0) * P k x) • ((b k * 𝐞 i) * 𝐞 j) =
        ∑ k, P k x • (-b k) := fun j => by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun k _ => ?_
        simp only [↓reduceIte, one_mul]
        rw [mul_assoc, euclideanCliffordGenerator_sq, mul_neg_one]
      · intro i _ hij
        simp [hij]
      · simp
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_neg, neg_smul]
  have h2 : ∑ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, P k x • (-(2 * (p : ℝ)) • b k) := by
    have hrow : ∀ j, ∑ i, ∑ k, (x i * coordDeriv j (P k) x) • ((b k * 𝐞 i) * 𝐞 j) =
        (∑ k, coordDeriv j (P k) x • b k) * ((∑ i, x i • 𝐞 i) * 𝐞 j) := fun j => by
      rw [Finset.sum_mul (s := Finset.univ) (f := fun i => x i • 𝐞 i), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, mul_comm (x i)]
    simp only [hrow]
    have hanti : ∀ j, (∑ i, x i • 𝐞 i) * 𝐞 j =
        -(𝐞 j * (∑ i, x i • 𝐞 i)) + (-2 * x j) • (1 : EuclideanCliffordAlgebra m) := fun j => by
      rw [← generator_mul_sum_add_sum_mul]; abel
    simp only [hanti, mul_add, mul_neg, mul_smul_comm, mul_one, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← mul_assoc, ← Finset.sum_mul]
    have hD : ∑ j, (∑ k, coordDeriv j (P k) x • b k) * 𝐞 j = 0 := by
      rw [← hP.right_coord x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => smul_mul_assoc _ _ _
    rw [hD, zero_mul, neg_zero, zero_add]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    have e : ∑ i, -(2 * x i) * coordDeriv i (P k) x = -(2 * (p * P k x)) := by
      rw [← hP.euler k x, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    congr 1
    simp only [← neg_mul] at e ⊢
    rw [e]
    ring
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← smul_add, ← add_smul]
  congr 2
  ring

end IsCliffordMonogenicHomogeneous

/-! ## The Dirac operator on `U_{λ,p}` and `V_{λ,p}` -/

/-- **The Clifford assembly of the pole terms**. -/
theorem sum_finitePartPoleTerm_smul_congr {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ι κ : Type*} [Fintype ι] [Fintype κ] {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (e N : ℕ) (ν : ℝ)
    (w : ι → EuclideanPoint m → ℝ) (c : ι → V) (w' : κ → EuclideanPoint m → ℝ) (c' : κ → V)
    (hw : ∀ i, Continuous (w i)) (hw' : ∀ k, Continuous (w' k))
    (h : ∀ u : unitSphere m, ∑ i, w i (euclideanSpaceEquiv m u) • c i =
      ∑ k, w' k (euclideanSpaceEquiv m u) • c' k) :
    ∑ i, finitePartPoleTerm N ν (fun r => r ^ e * sphereIntegralRadialWeight m (w i) φ r) • c i =
      ∑ k, finitePartPoleTerm N ν (fun r => r ^ e * sphereIntegralRadialWeight m (w' k) φ r) •
        c' k :=
  sum_smul_eq_sum_smul_of_sphere
    (fun u => finitePartPoleTerm N ν (fun r => r ^ e * sphereIntegralRadialWeight m u φ r))
    (fun a b ha hb => by
      have : (fun r => r ^ e * sphereIntegralRadialWeight m (a + b) φ r) =
          fun r => r ^ e * sphereIntegralRadialWeight m a φ r +
            r ^ e * sphereIntegralRadialWeight m b φ r := funext fun r => by
        rw [sphereIntegralRadialWeight_add ha hb hφ.continuous, mul_add]
      simp only [this]
      exact finitePartPoleTerm_add (contDiff_pow_mul_sphereIntegralRadialWeight ha hφ e)
        (contDiff_pow_mul_sphereIntegralRadialWeight hb hφ e) N ν)
    (fun a b hb => by
      have : (fun r => r ^ e * sphereIntegralRadialWeight m (a • b) φ r) =
          fun r => a * (r ^ e * sphereIntegralRadialWeight m b φ r) := funext fun r => by
        rw [sphereIntegralRadialWeight_smul]; ring
      simp only [this]
      exact finitePartPoleTerm_const_mul (contDiff_pow_mul_sphereIntegralRadialWeight hb hφ e) a
        N ν)
    (fun a b hab => by simp only [sphereIntegralRadialWeight_congr hab])
    w c w' c' hw hw' h

section UV

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

theorem IsCliffordMonogenicHomogeneous.coord_mul_homogeneous
    (hP : IsCliffordMonogenicHomogeneous p P b) (i : Fin m) (k : ι) :
    ∀ t : ℝ, 0 < t → ∀ x : EuclideanPoint m,
      (t • x) i * P k (t • x) = t ^ (p + 1) * (x i * P k x) := fun t _ x => by
  rw [Pi.smul_apply, smul_eq_mul, hP.homogeneous, pow_succ]
  ring

theorem IsCliffordMonogenicHomogeneous.contDiff_coord_mul
    (hP : IsCliffordMonogenicHomogeneous p P b) (i : Fin m) (k : ι) :
    ContDiff ℝ ∞ (fun x : EuclideanPoint m => x i * P k x) :=
  (contDiff_apply ℝ (fun _ => ℝ) i).mul (hP.contDiff k)

/-- `∂U_{λ,p}`, one coordinate triple at a time. -/
theorem neg_weightedFinitePart_coordDeriv_coord_mul (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (s : ℝ) {N : ℕ} (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) (j i : Fin m) (k : ι) :
    -weightedFinitePart m (p % 2) (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (fun x => x i * P k x)
        (coordDeriv j φ) =
      (s - 1) * weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun x => x j * (x i * P k x)) φ +
        weightedFinitePart m (p % 2) (s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (coordDeriv j (fun x => x i * P k x)) φ +
        finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r)
          := by
  have h := neg_weightedFinitePart_coordDeriv hm hφ hcs (hP.contDiff_coord_mul i k)
    (hP.coord_mul_homogeneous i k) j (p % 2) hN
  have e1 : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) -
      (((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) = s - 1 := by
    have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p; push_cast at this ⊢; linarith
  have e2 : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) - 1 = s - 1 + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) := by
    ring
  rw [e1, e2] at h
  rw [h, finitePartPoleTerm]

/-- **`∂U_{λ,p} = −(λ + m − 1 + 2p)T_{λ−1,p}` minus the pole term** [BDS04, Propositions 11.1,
11.4, 11.5], for every real `λ`: with `ν = λ + m − 1 + p_e` and `ν + N > −1`,
`⟨∂U_{λ,p}, φ⟩ = −(λ + m − 1 + 2p)⟨T_{λ−1,p}, φ⟩ − ∑ₖ cₖ eₖ`, `cₖ` the pole term of
`rᵉM_{Pₖ}[φ]`. -/
theorem leftDirac_cliffordSphericalU (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    leftDiracFunctional (cliffordSphericalU m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ -
        ∑ k, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
          b k := by
  have hcont3 : ∀ jik : Fin m × Fin m × ι, Continuous
      (fun x : EuclideanPoint m => x jik.1 * (x jik.2.1 * P jik.2.2 x)) := fun jik =>
    (continuous_apply _).mul (hP.contDiff_coord_mul _ _).continuous
  have hS1 : ∀ ν', ∑ j, ∑ i, ∑ k, weightedFinitePart m (p % 2) ν'
      (fun x => x j * (x i * P k x)) φ • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, weightedFinitePart m (p % 2) ν' (P k) φ • (-b k) := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * (𝐞 jik.2.1 * b jik.2.2)) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_left_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  have hS2 : ∀ ν', ∑ j, ∑ i, ∑ k, weightedFinitePart m (p % 2) ν'
      (coordDeriv j (fun x => x i * P k x)) φ • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, weightedFinitePart m (p % 2) ν' (P k) φ • (-((m : ℝ) + 2 * p) • b k) := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * (𝐞 jik.2.1 * b jik.2.2)) P (fun k => -((m : ℝ) + 2 * p) • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.dirac_position_mul _)
    simpa only [Fintype.sum_prod_type] using this
  have hS3 : ∀ ν, ∑ j, ∑ i, ∑ k, finitePartPoleTerm N ν
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) •
      (𝐞 j * (𝐞 i * b k)) = ∑ k, finitePartPoleTerm N ν
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (-b k) := fun ν => by
    have := sum_finitePartPoleTerm_smul_congr hφ (p % 2) N ν
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * (𝐞 jik.2.1 * b jik.2.2)) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_left_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  simp only [leftDiracFunctional, cliffordSphericalU, cliffordSphericalT, Finset.mul_sum,
    mul_smul_comm, ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_coord_mul hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
  rw [hS1, hS2, hS3]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

/-- **`V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}` minus the pole term** [BDS04, Propositions 11.1,
11.4, 11.5]: the same as `∂U_{λ,p}`. -/
theorem rightDirac_cliffordSphericalV (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℝ) {N : ℕ}
    (hN : -1 < s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + N) :
    rightDiracFunctional (cliffordSphericalV m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ -
        ∑ k, finitePartPoleTerm N (s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ))
          (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) •
          b k := by
  have hcont3 : ∀ jik : Fin m × Fin m × ι, Continuous
      (fun x : EuclideanPoint m => x jik.1 * (x jik.2.1 * P jik.2.2 x)) := fun jik =>
    (continuous_apply _).mul (hP.contDiff_coord_mul _ _).continuous
  have hS1 : ∀ ν', ∑ j, ∑ i, ∑ k, weightedFinitePart m (p % 2) ν'
      (fun x => x j * (x i * P k x)) φ • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, weightedFinitePart m (p % 2) ν' (P k) φ • (-b k) := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => (b jik.2.2 * 𝐞 jik.2.1) * 𝐞 jik.1) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_right_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  have hS2 : ∀ ν', ∑ j, ∑ i, ∑ k, weightedFinitePart m (p % 2) ν'
      (coordDeriv j (fun x => x i * P k x)) φ • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, weightedFinitePart m (p % 2) ν' (P k) φ • (-((m : ℝ) + 2 * p) • b k) := fun ν' => by
    have := sum_weightedFinitePart_smul_congr hφ hcs (p % 2) ν'
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => (b jik.2.2 * 𝐞 jik.2.1) * 𝐞 jik.1) P (fun k => -((m : ℝ) + 2 * p) • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.position_mul_rightDirac _)
    simpa only [Fintype.sum_prod_type] using this
  have hS3 : ∀ ν, ∑ j, ∑ i, ∑ k, finitePartPoleTerm N ν
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) •
      ((b k * 𝐞 i) * 𝐞 j) = ∑ k, finitePartPoleTerm N ν
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (-b k) := fun ν => by
    have := sum_finitePartPoleTerm_smul_congr hφ (p % 2) N ν
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => (b jik.2.2 * 𝐞 jik.2.1) * 𝐞 jik.1) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_right_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  simp only [rightDiracFunctional, cliffordSphericalV, cliffordSphericalT, Finset.sum_mul,
    smul_mul_assoc, ← Finset.sum_neg_distrib, ← neg_smul]
  simp only [neg_weightedFinitePart_coordDeriv_coord_mul hm hP hφ hcs s hN, add_smul,
    Finset.sum_add_distrib, ← smul_smul, ← Finset.smul_sum]
  rw [hS1, hS2, hS3]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  module

end UV

/-! ## Parities and Taylor coefficients of the means -/

section Taylor

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **The Taylor coefficients of `rᵉM_w[φ]` at `0`**, for `w` smooth and homogeneous of degree
`q ≥ e`: `(rᵉM_w[φ])^{(n)}(0)/n! = M[wφ]^{(n+q−e)}(0)/(n + q − e)!`, the mean of `wφ` being
`r^{q−e}·rᵉM_w[φ]`. -/
theorem iteratedDeriv_pow_mul_sphereIntegralRadialWeight_div {q e : ℕ} (he : e ≤ q)
    {w : EuclideanPoint m → ℝ} (hw : ContDiff ℝ ∞ w)
    (hh : ∀ t : ℝ, 0 < t → ∀ x, w (t • x) = t ^ q * w x) (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    iteratedDeriv n (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) 0 /
        (n.factorial : ℝ) =
      iteratedDeriv (n + (q - e)) (sphereIntegralRadial m (fun x => w x * φ x)) 0 /
        ((n + (q - e)).factorial : ℝ) := by
  have hF : ContDiff ℝ ∞ (fun r => r ^ e * sphereIntegralRadialWeight m w φ r) :=
    contDiff_pow_mul_sphereIntegralRadialWeight hw.continuous hφ _
  have heq : EqOn (sphereIntegralRadial m (fun x => w x * φ x))
      (fun r => r ^ (q - e) * (r ^ e * sphereIntegralRadialWeight m w φ r)) (Ioi 0) :=
    fun r hr => by
      show _ = r ^ (q - e) * (r ^ e * sphereIntegralRadialWeight m w φ r)
      rw [sphereIntegralRadial_mul_eq hh hr, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]
  exact (iteratedDeriv_zero_div_of_eqOn_pow_mul (contDiff_sphereIntegralRadial (hw.mul hφ)) hF
    heq n).symm

/-- `a_mΣ¹_p[φ]` in coordinates, `rᵉM_{xⱼPₖ}[φ]`, is odd. -/
theorem IsCliffordMonogenicHomogeneous.coordMean_neg (hP : IsCliffordMonogenicHomogeneous p P b)
    (j : Fin m) (k : ι) (r : ℝ) :
    (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ (-r) =
      (-1) ^ 1 * (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) := by
  rw [sphereIntegralRadialWeight_neg (d := p + 1) (hP.coord_mul_neg j k), neg_pow]
  have : ((-1 : ℝ) ^ (p % 2)) * (-1) ^ (p + 1) = -1 := by
    rw [← pow_add]
    have : Odd (p % 2 + (p + 1)) := Nat.odd_iff.2 (by omega)
    exact this.neg_one_pow
  linear_combination (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) * this

/-- `a_mΣ⁰_p[φ]` in coordinates, `rᵉM_{Pₖ}[φ]`, is even. -/
theorem IsCliffordMonogenicHomogeneous.mean_neg (hP : IsCliffordMonogenicHomogeneous p P b)
    (k : ι) (r : ℝ) :
    (-r) ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ (-r) =
      (-1) ^ 0 * (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) := by
  rw [sphereIntegralRadialWeight_neg (d := p) (hP.neg k), neg_pow]
  have : ((-1 : ℝ) ^ (p % 2)) * (-1) ^ p = 1 := by
    rw [← pow_add]
    have : Even (p % 2 + p) := Nat.even_iff.2 (by omega)
    exact this.neg_one_pow
  linear_combination (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) * this

/-- **The odd Taylor coefficients of `a_mΣ¹_p[φ]`**: for `K = l + ⌊p/2⌋`,
`(rᵉM_{xⱼPₖ}[φ])^{(2l+1)}(0)/(2l + 1)! = a_m ∂ⱼΔ^K(Pₖφ)(0)/((2K + 1)! C(K + 1))`. -/
theorem IsCliffordMonogenicHomogeneous.iteratedDeriv_coordMean_odd (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (k : ι) (l : ℕ) :
    iteratedDeriv (2 * l + 1)
        (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 /
        ((2 * l + 1).factorial : ℝ) =
      (sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
        (2 ^ (2 * (l + p / 2 + 1)) * (l + p / 2 + 1).factorial / (2 * (l + p / 2 + 1)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 + 1 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2) + 1).factorial : ℝ) := by
  have hG : ContDiff ℝ ∞
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) :=
    contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_coord_mul j k).continuous hφ _
  have hψ : ContDiff ℝ ∞ (fun x => P k x * φ x) := (hP.contDiff k).mul hφ
  have heq : EqOn (sphereIntegralRadialCoord m j (fun x => P k x * φ x))
      (fun r => r ^ (2 * (p / 2)) * (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)) (Ioi 0) := fun r hr => by
    show _ = r ^ (2 * (p / 2)) * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)
    rw [sphereIntegralRadialCoord_mul_eq (hP.homogeneous_pos k) j hr, ← mul_assoc, ← pow_add,
      Nat.div_add_mod]
  have h := iteratedDeriv_zero_div_of_eqOn_pow_mul (contDiff_sphereIntegralRadialCoord hψ j) hG
    heq (2 * l + 1)
  rw [← h, show 2 * l + 1 + 2 * (p / 2) = 2 * (l + p / 2) + 1 by ring,
    ((sphereIntegralRadialCoord_odd_taylor hm hψ j).2.2 (l + p / 2))]
  push_cast
  ring_nf

/-- **The even Taylor coefficients of `a_mΣ⁰_p[φ]`**: for `K = l + ⌊p/2⌋`,
`(rᵉM_{Pₖ}[φ])^{(2l)}(0)/(2l)! = a_m Δ^K(Pₖφ)(0)/((2K)! C(K))`. -/
theorem IsCliffordMonogenicHomogeneous.iteratedDeriv_mean_even (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (k : ι) (l : ℕ) :
    iteratedDeriv (2 * l) (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 /
        ((2 * l).factorial : ℝ) =
      (sphereMeasure m).real univ * (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
        (2 ^ (2 * (l + p / 2)) * (l + p / 2).factorial / (2 * (l + p / 2)).factorial *
          (Real.Gamma (m / 2 + (l + p / 2 : ℕ)) / Real.Gamma (m / 2))) /
        ((2 * (l + p / 2)).factorial : ℝ) := by
  have h := iteratedDeriv_pow_mul_sphereIntegralRadialWeight_div (Nat.mod_le p 2)
    (hP.contDiff k) (hP.homogeneous_pos k) hφ (2 * l)
  rw [h, show p - p % 2 = 2 * (p / 2) by omega, show 2 * l + 2 * (p / 2) = 2 * (l + p / 2) by ring,
    iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm ((hP.contDiff k).mul hφ) (l + p / 2)]

end Taylor

/-! ## The four cases of [BDS04, §§10–11] -/

section Cases

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

theorem pole_coordMean_eq_zero (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ)
    {ν : ℝ} (hν : ∀ n : ℕ, Odd n → ν ≠ -n) (N : ℕ) (j : Fin m) (k : ι) :
    finitePartPoleTerm N ν
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) = 0 := by
  refine finitePartPoleTerm_eq_zero fun i hi => ?_
  refine iteratedDeriv_zero_eq_zero_of_parity
    (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_coord_mul j k).continuous hφ _)
    (hP.coordMean_neg j k) ?_
  rcases Nat.even_or_odd i with hi' | hi'
  · exact hi'.add_one
  · exact absurd (by linarith) (hν i hi')

theorem pole_mean_eq_zero (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ)
    {ν : ℝ} (hν : ∀ n : ℕ, Even n → ν ≠ -n) (N : ℕ) (k : ι) :
    finitePartPoleTerm N ν (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) = 0 := by
  refine finitePartPoleTerm_eq_zero fun i hi => ?_
  refine iteratedDeriv_zero_eq_zero_of_parity
    (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff k).continuous hφ _)
    (hP.mean_neg k) ?_
  rcases Nat.even_or_odd i with hi' | hi'
  · exact absurd (by linarith) (hν i hi')
  · simpa using hi'

/-- **`∂T_{λ,p} = λU_{λ−1,p}`** [BDS04, Propositions 10.1, 10.3, 10.5 (i), (iii)] whenever
`λ + m − 1 + p_e` is no negative odd integer. -/
theorem leftDirac_cliffordSphericalT_eq (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, Odd n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalT m p P b s) φ =
      s • cliffordSphericalU m p P b (s - 1) φ := by
  rw [leftDirac_cliffordSphericalT hm hP hφ hcs s (lt_add_floor_neg_add_one _)]
  simp only [pole_coordMean_eq_zero hP hφ hν, zero_smul, Finset.sum_const_zero, add_zero]

/-- **`T_{λ,p}∂ = λV_{λ−1,p}`** [BDS04, Propositions 10.1, 10.3, 10.5] whenever
`λ + m − 1 + p_e` is no negative odd integer. -/
theorem rightDirac_cliffordSphericalT_eq (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, Odd n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    rightDiracFunctional (cliffordSphericalT m p P b s) φ =
      s • cliffordSphericalV m p P b (s - 1) φ := by
  rw [rightDirac_cliffordSphericalT hm hP hφ hcs s (lt_add_floor_neg_add_one _)]
  simp only [pole_coordMean_eq_zero hP hφ hν, zero_smul, Finset.sum_const_zero, add_zero]

/-- **`∂T_{λ,p}` at `λ + m − 1 + p_e = −2l − 1`** [BDS04, Proposition 10.5 (ii), (iv)]:
`∂T_{λ,p} = λU_{λ−1,p} + a_m/((2K + 1)! C(K + 1)) ∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eⱼeₖ`, `K = l + ⌊p/2⌋`. -/
theorem leftDirac_cliffordSphericalT_eq_add (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} (l : ℕ)
    (hν : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) = -((2 * l + 1 : ℕ) : ℝ)) :
    leftDiracFunctional (cliffordSphericalT m p P b s) φ =
      s • cliffordSphericalU m p P b (s - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
          (2 ^ (2 * (l + p / 2 + 1)) * (l + p / 2 + 1).factorial / (2 * (l + p / 2 + 1)).factorial *
            (Real.Gamma (m / 2 + (l + p / 2 + 1 : ℕ)) / Real.Gamma (m / 2))) /
          ((2 * (l + p / 2) + 1).factorial : ℝ)) •
          (euclideanCliffordGenerator j * b k) := by
  rw [leftDirac_cliffordSphericalT hm hP hφ hcs s (N := 2 * l + 1)
    (by rw [hν]; push_cast; linarith),
    hν]
  simp only [finitePartPoleTerm_neg_nat le_rfl, hP.iteratedDeriv_coordMean_odd hm hφ]

/-- **`T_{λ,p}∂` at `λ + m − 1 + p_e = −2l − 1`** [BDS04, Proposition 10.5, "similar formulae for
`T_{λ,p}∂`"]: `T_{λ,p}∂ = λV_{λ−1,p} + a_m/((2K + 1)! C(K + 1)) ∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eₖeⱼ`. -/
theorem rightDirac_cliffordSphericalT_eq_add (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {s : ℝ} (l : ℕ) (hν : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) = -((2 * l + 1 : ℕ) : ℝ)) :
    rightDiracFunctional (cliffordSphericalT m p P b s) φ =
      s • cliffordSphericalV m p P b (s - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
          (2 ^ (2 * (l + p / 2 + 1)) * (l + p / 2 + 1).factorial / (2 * (l + p / 2 + 1)).factorial *
            (Real.Gamma (m / 2 + (l + p / 2 + 1 : ℕ)) / Real.Gamma (m / 2))) /
          ((2 * (l + p / 2) + 1).factorial : ℝ)) •
          (b k * euclideanCliffordGenerator j) := by
  rw [rightDirac_cliffordSphericalT hm hP hφ hcs s (N := 2 * l + 1)
    (by rw [hν]; push_cast; linarith), hν]
  simp only [finitePartPoleTerm_neg_nat le_rfl, hP.iteratedDeriv_coordMean_odd hm hφ]

/-- **`∂U_{λ,p} = −(λ + m − 1 + 2p)T_{λ−1,p}`** [BDS04, Propositions 11.1, 11.5] whenever
`λ + m − 1 + p_e` is no non-positive even integer. -/
theorem leftDirac_cliffordSphericalU_eq (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, Even n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalU m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ := by
  rw [leftDirac_cliffordSphericalU hm hP hφ hcs s (lt_add_floor_neg_add_one _)]
  simp only [pole_mean_eq_zero hP hφ hν, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **`V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}`** [BDS04, Propositions 11.1, 11.5] whenever
`λ + m − 1 + p_e` is no non-positive even integer. -/
theorem rightDirac_cliffordSphericalV_eq (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, Even n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    rightDiracFunctional (cliffordSphericalV m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ := by
  rw [rightDirac_cliffordSphericalV hm hP hφ hcs s (lt_add_floor_neg_add_one _)]
  simp only [pole_mean_eq_zero hP hφ hν, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **`∂U_{λ,p}` at `λ + m − 1 + p_e = −2l`** [BDS04, Propositions 11.4, 11.5]:
`∂U_{λ,p} = −(λ + m − 1 + 2p)T_{λ−1,p} − a_m/((2K)! C(K)) ∑ₖ Δ^K(Pₖφ)(0) eₖ`,
`K = l + ⌊p/2⌋`. -/
theorem leftDirac_cliffordSphericalU_eq_sub (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} (l : ℕ)
    (hν : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) = -((2 * l : ℕ) : ℝ)) :
    leftDiracFunctional (cliffordSphericalU m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ -
        ∑ k, ((sphereMeasure m).real univ * (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
          (2 ^ (2 * (l + p / 2)) * (l + p / 2).factorial / (2 * (l + p / 2)).factorial *
            (Real.Gamma (m / 2 + (l + p / 2 : ℕ)) / Real.Gamma (m / 2))) /
          ((2 * (l + p / 2)).factorial : ℝ)) • b k := by
  rw [leftDirac_cliffordSphericalU hm hP hφ hcs s (N := 2 * l) (by rw [hν]; push_cast; linarith),
    hν]
  simp only [finitePartPoleTerm_neg_nat le_rfl, hP.iteratedDeriv_mean_even hm hφ]

/-- **`V_{λ,p}∂` at `λ + m − 1 + p_e = −2l`** [BDS04, Propositions 11.4, 11.5]: the same as
`∂U_{λ,p}`. -/
theorem rightDirac_cliffordSphericalV_eq_sub (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {s : ℝ} (l : ℕ) (hν : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) = -((2 * l : ℕ) : ℝ)) :
    rightDiracFunctional (cliffordSphericalV m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ -
        ∑ k, ((sphereMeasure m).real univ * (hessianTrace^[l + p / 2] (fun x => P k x * φ x)) 0 /
          (2 ^ (2 * (l + p / 2)) * (l + p / 2).factorial / (2 * (l + p / 2)).factorial *
            (Real.Gamma (m / 2 + (l + p / 2 : ℕ)) / Real.Gamma (m / 2))) /
          ((2 * (l + p / 2)).factorial : ℝ)) • b k := by
  rw [rightDirac_cliffordSphericalV hm hP hφ hcs s (N := 2 * l)
    (by rw [hν]; push_cast; linarith), hν]
  simp only [finitePartPoleTerm_neg_nat le_rfl, hP.iteratedDeriv_mean_even hm hφ]

end Cases

/-! ## The coordinates are harmonic; Remark 8.3 -/

/-- A finite combination of constant vectors vanishing is read off coordinatewise:
`∑ₖ aₖeₖ = 0` forces `a = 0`. -/
theorem eq_zero_of_sum_smul_generator_eq_zero {a : Fin m → ℝ}
    (h : ∑ k, a k • euclideanCliffordGenerator k = 0) : a = 0 := by
  apply ι_euclidean_injective
  rw [map_zero, ι_eq_sum_smul_generator]
  exact h

/-- The generators `eₖ` are linearly independent. -/
theorem linearIndependent_euclideanCliffordGenerator :
    LinearIndependent ℝ (euclideanCliffordGenerator : Fin m → EuclideanCliffordAlgebra m) :=
  Fintype.linearIndependent_iff.2 fun _ h => congrFun (eq_zero_of_sum_smul_generator_eq_zero h)

/-- `∑ᵢⱼ hᵢⱼ eᵢeⱼ = −∑ᵢ hᵢᵢ` for a symmetric `h`. -/
theorem sum_sum_smul_generator_mul_of_symm (h : Fin m → Fin m → ℝ) (hs : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j, h i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j) =
      (-∑ i, h i i) • (1 : EuclideanCliffordAlgebra m) := by
  have h2 : (2 : ℝ) • ∑ i, ∑ j, h i j • (euclideanCliffordGenerator i *
      euclideanCliffordGenerator j) =
      (2 : ℝ) • ((-∑ i, h i i) • (1 : EuclideanCliffordAlgebra m)) := by
    rw [two_smul]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib]
    have : ∀ i j, h i j • (euclideanCliffordGenerator i * euclideanCliffordGenerator j) +
        h j i • (euclideanCliffordGenerator j * euclideanCliffordGenerator i) =
        (if i = j then (-2 * h i i) else 0) • (1 : EuclideanCliffordAlgebra m) := fun i j => by
      rw [hs j i, ← smul_add, euclideanCliffordGenerator_anticommutator]
      split_ifs with hij
      · subst hij
        rw [show (-2 : EuclideanCliffordAlgebra m) = (-2 : ℝ) • (1 : EuclideanCliffordAlgebra m) by
          rw [neg_smul, neg_inj, two_smul, one_add_one_eq_two], smul_smul]
        ring_nf
      · simp
    simp only [this, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.sum_smul]
    rw [smul_smul, ← Finset.mul_sum]
    congr 1
    ring
  exact smul_right_injective _ two_ne_zero h2

/-- **A spherical harmonic of degree `q ≥ 1` has mean zero** [BDS04, Remark 8.3], [Horváth]:
`∫_{S^{m−1}} w(ω) dσ = 0` for `w` smooth, homogeneous of degree `q` and harmonic — the
orthogonality of the spherical harmonics with the constants. -/
theorem integral_sphere_eq_zero_of_harmonic {q : ℕ} {w : EuclideanPoint m → ℝ}
    (hw : ContDiff ℝ ∞ w) (hh : ∀ (t : ℝ) x, w (t • x) = t ^ q * w x)
    (hΔ : hessianTrace w = 0) (hq : 1 ≤ q) :
    ∫ u, w (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 := by
  set I := ∫ u, w (euclideanSpaceEquiv m u) ∂sphereMeasure m
  have hS : ∀ r, sphereIntegralRadial m w r = r ^ q * I := fun r => by
    rw [sphereIntegralRadial, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => hh r _)
  rcases Nat.even_or_odd q with ⟨K, hK⟩ | hodd
  · -- `q = 2K`, `K ≥ 1`: the `2K`-th Taylor coefficient is `a_m Δ^K w(0)/C(K) = 0`
    have hK1 : 1 ≤ K := by omega
    have hsm : ContDiff ℝ ∞ (sphereIntegralRadial m w) := contDiff_sphereIntegralRadial hw
    have heq : EqOn (sphereIntegralRadial m w) (fun r => r ^ (2 * K) * (fun _ => I) r)
        (Ioi 0) := fun r _ => by rw [hS, hK, two_mul]
    have h1 := iteratedDeriv_zero_div_of_eqOn_pow_mul hsm contDiff_const heq 0
    rcases Nat.eq_zero_or_pos m with h0 | hm
    · subst h0
      have : IsEmpty (unitSphere 0) := ⟨fun u => by
        have h := mem_unitSphere_iff.1 u.2
        rw [Subsingleton.elim (u : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
        exact zero_ne_one h⟩
      exact integral_of_isEmpty
    rw [zero_add, iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm hw] at h1
    have hzero : (hessianTrace^[K] w) = 0 := by
      obtain ⟨K', rfl⟩ := Nat.exists_eq_add_of_le hK1
      rw [add_comm, Function.iterate_add_apply, Function.iterate_one, hΔ]
      have h00 : hessianTrace (0 : EuclideanPoint m → ℝ) = 0 := by
        funext y; simp [hessianTrace]
      have hz0 : ∀ j : ℕ, hessianTrace^[j] (0 : EuclideanPoint m → ℝ) = 0 := fun j => by
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply, h00, ih]
      exact hz0 K'
    rw [hzero] at h1
    simpa using h1.symm
  · -- `q` odd: `w(−ω) = −w(ω)`
    have h1 := sphereIntegralRadial_neg w 1
    rw [hS, hS, hodd.neg_one_pow, one_pow] at h1
    linarith

namespace IsCliffordMonogenicHomogeneous

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **The coordinates of a homogeneous monogenic are harmonic**: `ΔPₖ = 0`, from
`∂²P_p = −ΔP_p`, for linearly independent constants `bₖ`. -/
theorem hessianTrace_eq_zero (hb : LinearIndependent ℝ b) (k : ι) : hessianTrace (P k) = 0 := by
  -- differentiate `∑ⱼₖ ∂ⱼPₖ eⱼeₖ = 0` in `xᵢ`
  have hd : ∀ i x, ∑ j, ∑ k, coordDeriv i (coordDeriv j (P k)) x •
      (euclideanCliffordGenerator j * b k) = 0 := by
    intro i x
    refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun f => ?_
    have hfun : (fun y => ∑ j, ∑ k, f (euclideanCliffordGenerator j *
        b k) * coordDeriv j (P k) y) = fun _ => 0 := funext fun y => by
      have := congrArg f (hP.left_coord y)
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    have h0 := congrFun (congrArg (coordDeriv i) hfun) x
    have hc : ∀ (j : Fin m) (k : ι), ContDiff ℝ ∞ (coordDeriv j (P k)) := fun j k =>
      contDiff_coordDeriv (hP.contDiff k) j
    rw [coordDeriv_sum (fun j => ContDiff.sum fun k _ => contDiff_const.mul (hc j k))] at h0
    simp only [coordDeriv_sum (fun k => contDiff_const.mul (hc _ k))] at h0
    have hconst : ∀ j k, coordDeriv i (fun y => f (euclideanCliffordGenerator j *
        b k) * coordDeriv j (P k) y) x =
        f (euclideanCliffordGenerator j * b k) *
          coordDeriv i (coordDeriv j (P k)) x := fun j k => by
      have := congrFun (coordDeriv_add_const_mul (f := fun _ => (0 : ℝ)) contDiff_const (hc j k)
        (f (euclideanCliffordGenerator j * b k)) i) x
      simpa [coordDeriv] using this
    simp only [hconst] at h0
    have hz : coordDeriv i (fun _ : EuclideanPoint m => (0 : ℝ)) x = 0 := by simp [coordDeriv]
    rw [hz] at h0
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
  funext x
  -- contract with `eᵢ` on the left
  have hsum : ∑ k, (-hessianTrace (P k) x) • b k = 0 := by
    have : ∑ i, euclideanCliffordGenerator i * ∑ j, ∑ k, coordDeriv i (coordDeriv j (P k)) x •
        (euclideanCliffordGenerator j * b k) = 0 := by
      simp [hd]
    rw [← this]
    simp only [Finset.mul_sum, mul_smul_comm]
    have hrw : ∀ k, (-hessianTrace (P k) x) • b k =
        (∑ i, ∑ j, coordDeriv i (coordDeriv j (P k)) x •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator j)) *
          b k := fun k => by
      rw [sum_sum_smul_generator_mul_of_symm _ fun i j => by
        rw [coordDeriv_comm (hP.contDiff k)], smul_mul_assoc, one_mul,
        hessianTrace_eq_sum_coordDeriv (hP.contDiff k)]
    simp only [hrw, Finset.sum_mul, smul_mul_assoc, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
  have := Fintype.linearIndependent_iff.1 hb _ hsum k
  simpa using this

/-- **[BDS04, Remark 8.3]**: `∫_{S^{m−1}} Pₖ(ω) dσ = 0` for `p ≥ 1`, `P_p` being a spherical
harmonic. -/
theorem integral_sphere_eq_zero (hb : LinearIndependent ℝ b) (hp : 1 ≤ p) (k : ι) :
    ∫ u, P k (euclideanSpaceEquiv m u) ∂sphereMeasure m = 0 :=
  integral_sphere_eq_zero_of_harmonic (hP.contDiff k) (hP.homogeneous k)
    (hP.hessianTrace_eq_zero hb k) hp

/-- **[BDS04, Remark 8.3]**: `Σ⁰_p[φ](0) = 0` for `p ≥ 1`. -/
theorem mean_zero (hb : LinearIndependent ℝ b) (hp : 1 ≤ p) (φ : EuclideanPoint m → ℝ) (k : ι) :
    sphereIntegralRadialWeight m (P k) φ 0 = 0 := by
  simp only [sphereIntegralRadialWeight, zero_smul]
  rw [integral_mul_const, hP.integral_sphere_eq_zero hb hp k, zero_mul]

end IsCliffordMonogenicHomogeneous

/-! ## The spherical means and the Dirac operator: [BDS04, Propositions 8.7, 8.8] -/

section Means

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **[BDS04, Proposition 8.7 (i), (ii)]**, times `a_m r`: for `r > 0`,
`r a_mΣ⁰_p[φ∂] = r ∂_r(a_mΣ¹_p[φ]) + (m + p_e − 1) a_mΣ¹_p[φ]`, with
`a_mΣ⁰_p[φ∂] = rᵉ∫ ∂φ(rω) P_p(ω) dσ = ∑ⱼₖ rᵉM_{Pₖ}[∂ⱼφ] eⱼeₖ` and
`a_mΣ¹_p[φ] = ∑ⱼₖ rᵉM_{xⱼPₖ}[φ] eⱼeₖ`. -/
theorem mul_mean_dirac_left (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) •
        (𝐞 j * b k) =
      r • ∑ j, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r • (𝐞 j * b k) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) • ∑ j, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) • (𝐞 j * b k) := by
  have hzero : ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (P k)) φ r) •
      (𝐞 j * b k) = 0 := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jk : Fin m × ι => coordDeriv jk.1 (P jk.2)) (fun jk => 𝐞 jk.1 * b jk.2)
      (fun _ : Empty => 0) (fun _ => 0)
      (fun jk => (contDiff_coordDeriv (hP.contDiff jk.2) jk.1).continuous)
      (fun _ => continuous_const) (fun u => by
        simp only [Fintype.sum_prod_type, Finset.univ_eq_empty, Finset.sum_empty]
        exact hP.left_coord _)
    simpa [Fintype.sum_prod_type] using this
  have hpt : ∀ j k, r * (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) *
          (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) -
        r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (P k)) φ r := fun j k => by
    rw [mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ (hP.contDiff k)
      (hP.homogeneous_pos k) j (p % 2) hr, show (p : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ) =
        m + ((2 * (p / 2) : ℕ) : ℝ) - 1 by
          linarith [natCast_two_mul_div_two_add_mod_two (R := ℝ) p]]
  simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hzero, sub_zero]

/-- **[BDS04, Proposition 8.7 (iii), (iv)]**, times `a_m r`: for `r > 0`,
`r a_mΣ⁰_p[∂φ] = r ∂_r(a_mΣ³_p[φ]) + (m + p_e − 1) a_mΣ³_p[φ]`, with
`a_mΣ⁰_p[∂φ] = rᵉ∫ P_p(ω) ∂φ(rω) dσ = ∑ⱼₖ rᵉM_{Pₖ}[∂ⱼφ] eₖeⱼ` and
`a_mΣ³_p[φ] = ∑ⱼₖ rᵉM_{xⱼPₖ}[φ] eₖeⱼ`. -/
theorem mul_mean_dirac_right (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) •
        (b k * 𝐞 j) =
      r • ∑ j, ∑ k, deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r • (b k * 𝐞 j) +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) • ∑ j, ∑ k, (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) • (b k * 𝐞 j) := by
  have hzero : ∑ j, ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (P k)) φ r) •
      (b k * 𝐞 j) = 0 := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jk : Fin m × ι => coordDeriv jk.1 (P jk.2)) (fun jk => b jk.2 * 𝐞 jk.1)
      (fun _ : Empty => 0) (fun _ => 0)
      (fun jk => (contDiff_coordDeriv (hP.contDiff jk.2) jk.1).continuous)
      (fun _ => continuous_const) (fun u => by
        simp only [Fintype.sum_prod_type, Finset.univ_eq_empty, Finset.sum_empty]
        exact hP.right_coord _)
    simpa [Fintype.sum_prod_type] using this
  have hpt : ∀ j k, r * (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ t) r +
        ((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 1) *
          (r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) -
        r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (P k)) φ r := fun j k => by
    rw [mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ (hP.contDiff k)
      (hP.homogeneous_pos k) j (p % 2) hr, show (p : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ) =
        m + ((2 * (p / 2) : ℕ) : ℝ) - 1 by
          linarith [natCast_two_mul_div_two_add_mod_two (R := ℝ) p]]
  simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hzero, sub_zero]

/-- **[BDS04, Proposition 8.8 (i), (ii)]**, times `a_m`: for `r > 0`,
`r a_mΣ¹_p[φ∂] = (−r∂_r + p + e)(a_mΣ⁰_p[φ])`, `p + e = 2k` for `p = 2k` and `2k + 2` for
`p = 2k + 1`, with `a_mΣ¹_p[φ∂] = rᵉ∫ ∂φ(rω) ωP_p(ω) dσ = ∑ⱼᵢₖ rᵉM_{xᵢPₖ}[∂ⱼφ] eⱼeᵢeₖ`. -/
theorem mul_mean_coord_dirac_left (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (𝐞 j * (𝐞 i * b k)) =
      -r • ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r • b k +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k := by
  have hcont3 : ∀ jik : Fin m × Fin m × ι, Continuous
      (fun x : EuclideanPoint m => x jik.1 * (x jik.2.1 * P jik.2.2 x)) := fun jik =>
    (continuous_apply _).mul (hP.contDiff_coord_mul _ _).continuous
  have hG : ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (-b k) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * (𝐞 jik.2.1 * b jik.2.2)) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_left_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  have hG' : ∑ j, ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ t) r • (𝐞 j * (𝐞 i * b k)) =
      ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r • (-b k) := by
    have := sum_deriv_mean_smul_congr hφ (p % 2) r
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * (𝐞 jik.2.1 * b jik.2.2)) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_left_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  have hH : ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
        (𝐞 j * (𝐞 i * b k)) =
      ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (-((m : ℝ) + 2 * p) • b k) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => 𝐞 jik.1 * (𝐞 jik.2.1 * b jik.2.2)) P (fun k => -((m : ℝ) + 2 * p) • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.dirac_position_mul _)
    simpa only [Fintype.sum_prod_type] using this
  have hpt : ∀ j i k, r * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ t) r +
        (((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) * (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) -
        r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r :=
    fun j i k => mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ
      (hP.contDiff_coord_mul i k) (hP.coord_mul_homogeneous i k) j (p % 2) hr
  have e1 : r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        (𝐞 j * (𝐞 i * b k)) =
      r • (∑ j, ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ t) r • (𝐞 j * (𝐞 i * b k))) +
      (((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) • (∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) • (𝐞 j * (𝐞 i * b k))) -
      ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
        (𝐞 j * (𝐞 i * b k)) := by
    simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [e1, hG, hG', hH]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  module

end Means

/-! ## Above the poles, and the principal value: [BDS04, Examples 9.1, 10.2, 11.2, 11.3,
Remark 10.4] -/

section Examples

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- The exponent of the locally integrable function: `λ + m − 1 + p_e + e − m + 1 = λ + p`. -/
theorem cliffordSpherical_exponent_add_mod (s : ℝ) (p m : ℕ) :
    s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + ((p % 2 : ℕ) : ℝ) - m + 1 = s + p := by
  have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
  linarith

/-- **`T_{λ,p}` is the locally integrable function `r^{λ+p}P_p(ω)`** for `λ + p > −m`:
`⟨T_{λ,p}, φ⟩ = ∑ₖ ∫ |y|^{λ+p} Pₖ(y/|y|) φ(y) dy eₖ`. -/
theorem cliffordSphericalT_eq_integral (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} (hs : -(m : ℝ) < s + p) :
    cliffordSphericalT m p P b s φ = ∑ k, (∫ y, euclideanNorm y ^ (s + p) *
      (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • b k := by
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [weightedFinitePart_eq_integral hm (hP.contDiff k).continuous hφ hcs (p % 2)
    (by have := cliffordSpherical_exponent_add_mod s p m; linarith),
    cliffordSpherical_exponent_add_mod]

/-- **`U_{λ,p}` is the locally integrable function `r^{λ+p}ωP_p(ω)`** for `λ + p > −m`. -/
theorem cliffordSphericalU_eq_integral (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} (hs : -(m : ℝ) < s + p) :
    cliffordSphericalU m p P b s φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (s + p) *
      (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) • (𝐞 i * b k) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [weightedFinitePart_eq_integral hm (hP.contDiff_coord_mul i k).continuous hφ hcs (p % 2)
    (by have := cliffordSpherical_exponent_add_mod s p m; linarith),
    cliffordSpherical_exponent_add_mod]

/-- **`V_{λ,p}` is the locally integrable function `r^{λ+p}P_p(ω)ω`** for `λ + p > −m`. -/
theorem cliffordSphericalV_eq_integral (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} (hs : -(m : ℝ) < s + p) :
    cliffordSphericalV m p P b s φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (s + p) *
      (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) • (b k * 𝐞 i) := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [weightedFinitePart_eq_integral hm (hP.contDiff_coord_mul i k).continuous hφ hcs (p % 2)
    (by have := cliffordSpherical_exponent_add_mod s p m; linarith),
    cliffordSpherical_exponent_add_mod]

theorem pole_mean_zero (hp : 1 ≤ p) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hb : LinearIndependent ℝ b) (N : ℕ) (ν : ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hν : ∀ n : ℕ, Even n → 0 < n → ν ≠ -n) (k : ι) :
    finitePartPoleTerm N ν (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) = 0 := by
  refine finitePartPoleTerm_eq_zero fun i hi => ?_
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    simp [hP.mean_zero hb hp]
  · refine iteratedDeriv_zero_eq_zero_of_parity
      (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff k).continuous hφ _)
      (hP.mean_neg k) ?_
    rcases Nat.even_or_odd i with hi' | hi'
    · exact absurd (by linarith) (hν i hi' h0)
    · simpa using hi'

/-- **`∂U_{λ,p} = −(λ + m − 1 + 2p)T_{λ−1,p}`** for `p ≥ 1` whenever `λ + m − 1 + p_e` is no
negative even integer: at `λ + m − 1 + p_e = 0` the pole term `Σ⁰_p[φ](0)` vanishes
[BDS04, Remark 8.3]. -/
theorem leftDirac_cliffordSphericalU_eq_of_one_le (hp : 1 ≤ p) (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {s : ℝ} (hν : ∀ n : ℕ, Even n → 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    leftDiracFunctional (cliffordSphericalU m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ := by
  rw [leftDirac_cliffordSphericalU hm hP hφ hcs s (lt_add_floor_neg_add_one _)]
  simp only [pole_mean_zero hp hP hb _ _ hφ hν, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **`V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}`** for `p ≥ 1` whenever `λ + m − 1 + p_e` is no
negative even integer. -/
theorem rightDirac_cliffordSphericalV_eq_of_one_le (hp : 1 ≤ p) (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {s : ℝ} (hν : ∀ n : ℕ, Even n → 0 < n → s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    rightDiracFunctional (cliffordSphericalV m p P b s) φ =
      (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ := by
  rw [rightDirac_cliffordSphericalV hm hP hφ hcs s (lt_add_floor_neg_add_one _)]
  simp only [pole_mean_zero hp hP hb _ _ hφ hν, zero_smul, Finset.sum_const_zero, sub_zero]

/-- **`T_{−m−p,p} = Pv P_p(ω)/r^m`** [BDS04, Example 9.1], `p ≥ 1`: each coordinate of
`⟨T_{−m−p,p}, φ⟩` is `lim_{ε→0⁺} ∫_{|x|>ε} Pₖ(ω) φ(x)/|x|^m dV(x)`. -/
theorem tendsto_cliffordSphericalT_principalValue (hp : 1 ≤ p) (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (k : ι) :
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ)) * (P k ((euclideanNorm y)⁻¹ • y) * φ y))
      (𝓝[>] 0) (𝓝 (weightedFinitePart m (p % 2)
        (-(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ)) (P k) φ)) := by
  rw [weightedFinitePart_eq_zero_add (hP.contDiff k).continuous hφ hcs,
    show -(m : ℝ) - p + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) + ((p % 2 : ℕ) : ℝ) = -1 by
      have := natCast_two_mul_div_two_add_mod_two (R := ℝ) p; linarith]
  exact tendsto_setIntegral_weight_div_rpow_neg hm (hP.contDiff k).continuous hφ hcs
    (hP.mean_zero hb hp φ k)

end Examples

/-! ## The cases by the parity of the pole -/

section Parity

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

theorem ne_neg_nat_of_even {ν : ℝ} {n : ℕ} (hn : Even n) (hν : ν = -n) :
    ∀ n' : ℕ, Odd n' → ν ≠ -n' := fun n' hn' h => by
  have : (n : ℝ) = n' := by linarith
  have := Nat.cast_injective this
  subst this
  exact Nat.not_even_iff_odd.2 hn' hn

theorem ne_neg_nat_of_odd {ν : ℝ} {n : ℕ} (hn : Odd n) (hν : ν = -n) :
    ∀ n' : ℕ, Even n' → ν ≠ -n' := fun n' hn' h => by
  have : (n : ℝ) = n' := by linarith
  have := Nat.cast_injective this
  subst this
  exact Nat.not_even_iff_odd.2 hn hn'

/-- `∂T_{λ,p} = λU_{λ−1,p}` and `T_{λ,p}∂ = λV_{λ−1,p}` at `λ + m − 1 + p_e = −n`, `n` even
[BDS04, Propositions 10.3, 10.5 (i), (iii)]. -/
theorem dirac_cliffordSphericalT_of_even (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} {n : ℕ} (hn : Even n)
    (hν : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) = -n) :
    leftDiracFunctional (cliffordSphericalT m p P b s) φ =
        s • cliffordSphericalU m p P b (s - 1) φ ∧
      rightDiracFunctional (cliffordSphericalT m p P b s) φ =
        s • cliffordSphericalV m p P b (s - 1) φ :=
  ⟨leftDirac_cliffordSphericalT_eq hm hP hφ hcs (ne_neg_nat_of_even hn hν),
    rightDirac_cliffordSphericalT_eq hm hP hφ hcs (ne_neg_nat_of_even hn hν)⟩

/-- `∂U_{λ,p} = V_{λ,p}∂ = −(λ + m − 1 + 2p)T_{λ−1,p}` at `λ + m − 1 + p_e = −n`, `n` odd
[BDS04, Proposition 11.5]. -/
theorem dirac_cliffordSphericalUV_of_odd (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ} {n : ℕ} (hn : Odd n)
    (hν : s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) = -n) :
    leftDiracFunctional (cliffordSphericalU m p P b s) φ =
        (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ ∧
      rightDiracFunctional (cliffordSphericalV m p P b s) φ =
        (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ :=
  ⟨leftDirac_cliffordSphericalU_eq hm hP hφ hcs (ne_neg_nat_of_odd hn hν),
    rightDirac_cliffordSphericalV_eq hm hP hφ hcs (ne_neg_nat_of_odd hn hν)⟩

/-- Off the poles, `λ + m − 1 + p_e ∉ {0, −1, −2, …}` [BDS04, Propositions 10.1, 11.1]: all four
rules. -/
theorem dirac_cliffordSpherical_of_ne (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hν : ∀ n : ℕ, s + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n) :
    (leftDiracFunctional (cliffordSphericalT m p P b s) φ =
        s • cliffordSphericalU m p P b (s - 1) φ ∧
      rightDiracFunctional (cliffordSphericalT m p P b s) φ =
        s • cliffordSphericalV m p P b (s - 1) φ) ∧
    (leftDiracFunctional (cliffordSphericalU m p P b s) φ =
        (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ ∧
      rightDiracFunctional (cliffordSphericalV m p P b s) φ =
        (-(s + m - 1 + 2 * p)) • cliffordSphericalT m p P b (s - 1) φ) :=
  ⟨⟨leftDirac_cliffordSphericalT_eq hm hP hφ hcs fun n _ => hν n,
    rightDirac_cliffordSphericalT_eq hm hP hφ hcs fun n _ => hν n⟩,
    ⟨leftDirac_cliffordSphericalU_eq hm hP hφ hcs fun n _ => hν n,
    rightDirac_cliffordSphericalV_eq hm hP hφ hcs fun n _ => hν n⟩⟩

end Parity

/-! ## [BDS04, Propositions 8.1, 8.4, 8.8 (iii)–(iv)], Examples 10.2, 11.2, 11.3 -/

section More

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **[BDS04, Proposition 8.1]** in coordinates, times `a_m`: `rᵉM_{Pₖ}[φ]` is even, its odd
derivatives vanish at `0`, and its derivative of order `2l` at `0` is
`(2l)!/((2K)! C(K)) a_m Δ^K(Pₖφ)(0)`, `K = l + ⌊p/2⌋`. -/
theorem IsCliffordMonogenicHomogeneous.mean_taylor (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (k : ι) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ (-r) =
      r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) ∧
    (∀ n : ℕ, Odd n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) 0 =
        (2 * l).factorial / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ * (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) := by
  refine ⟨fun r => by simpa using hP.mean_neg (φ := φ) k r, fun n hn =>
    iteratedDeriv_zero_eq_zero_of_parity
      (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff k).continuous hφ _)
      (hP.mean_neg k) (by simpa using hn), fun l => ?_⟩
  have h := hP.iteratedDeriv_mean_even hm hφ k l
  rw [add_comm l] at h
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hf] at h
  rw [h]
  ring

/-- **[BDS04, Proposition 8.4]** in coordinates, times `a_m`: `rᵉM_{xⱼPₖ}[φ]` is odd, its even
derivatives vanish at `0`, and its derivative of order `2l + 1` at `0` is
`(2l + 1)!/((2K + 1)! C(K + 1)) a_m ∂ⱼΔ^K(Pₖφ)(0)`, `K = l + ⌊p/2⌋`. -/
theorem IsCliffordMonogenicHomogeneous.coordMean_taylor (hm : 0 < m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (k : ι) :
    (∀ r, (-r) ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ (-r) =
      -(r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r)) ∧
    (∀ n : ℕ, Even n → iteratedDeriv n
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 = 0) ∧
    ∀ l : ℕ, iteratedDeriv (2 * l + 1)
      (fun r => r ^ (p % 2) * sphereIntegralRadialWeight m (fun x => x j * P k x) φ r) 0 =
        (2 * l + 1).factorial / ((2 * (p / 2 + l) + 1).factorial *
          (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
            (2 * (p / 2 + l + 1)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2)))) *
          ((sphereMeasure m).real univ *
            coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) := by
  refine ⟨fun r => by simpa using hP.coordMean_neg (φ := φ) j k r, fun n hn =>
    iteratedDeriv_zero_eq_zero_of_parity
      (contDiff_pow_mul_sphereIntegralRadialWeight (hP.contDiff_coord_mul j k).continuous hφ _)
      (hP.coordMean_neg j k) hn.add_one, fun l => ?_⟩
  have h := hP.iteratedDeriv_coordMean_odd hm hφ j k l
  rw [add_comm l] at h
  have hf : ((2 * l + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_iff hf] at h
  rw [h]
  ring

/-- **[BDS04, Proposition 8.8 (iii), (iv)]**, times `a_m`: for `r > 0`,
`r a_mΣ³_p[∂φ] = (−r∂_r + p + e)(a_mΣ⁰_p[φ])`, with
`a_mΣ³_p[∂φ] = rᵉ∫ P_p(ω) ω ∂φ(rω) dσ = ∑ⱼᵢₖ rᵉM_{xᵢPₖ}[∂ⱼφ] eₖeᵢeⱼ`. -/
theorem mul_mean_coord_dirac_right (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        ((b k * 𝐞 i) * 𝐞 j) =
      -r • ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r • b k +
        ((p : ℝ) + ((p % 2 : ℕ) : ℝ)) •
          ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • b k := by
  have hcont3 : ∀ jik : Fin m × Fin m × ι, Continuous
      (fun x : EuclideanPoint m => x jik.1 * (x jik.2.1 * P jik.2.2 x)) := fun jik =>
    (continuous_apply _).mul (hP.contDiff_coord_mul _ _).continuous
  have hG : ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (-b k) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => (b jik.2.2 * 𝐞 jik.2.1) * 𝐞 jik.1) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_right_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  have hG' : ∑ j, ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ t) r • ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, deriv (fun t => t ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ t) r • (-b k) := by
    have := sum_deriv_mean_smul_congr hφ (p % 2) r
      (fun jik : Fin m × Fin m × ι => fun x => x jik.1 * (x jik.2.1 * P jik.2.2 x))
      (fun jik => (b jik.2.2 * 𝐞 jik.2.1) * 𝐞 jik.1) P (fun k => -b k) hcont3
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type, euclideanSpaceEquiv_apply_coord]
        exact sum_sum_sum_smul_generator_mul_right_sphere u (fun k => P k (euclideanSpaceEquiv m u)) b)
    simpa only [Fintype.sum_prod_type] using this
  have hH : ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
      sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
        ((b k * 𝐞 i) * 𝐞 j) =
      ∑ k, (r ^ (p % 2) * sphereIntegralRadialWeight m (P k) φ r) • (-((m : ℝ) + 2 * p) • b k) := by
    have := sum_mean_smul_congr hφ.continuous (p % 2) r
      (fun jik : Fin m × Fin m × ι => coordDeriv jik.1 (fun x => x jik.2.1 * P jik.2.2 x))
      (fun jik => (b jik.2.2 * 𝐞 jik.2.1) * 𝐞 jik.1) P (fun k => -((m : ℝ) + 2 * p) • b k)
      (fun jik => (contDiff_coordDeriv (hP.contDiff_coord_mul _ _) _).continuous)
      (fun k => (hP.contDiff k).continuous) (fun u => by
        simp only [Fintype.sum_prod_type]
        exact hP.position_mul_rightDirac _)
    simpa only [Fintype.sum_prod_type] using this
  have hpt : ∀ j i k, r * (r ^ (p % 2) *
      sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) =
      r * deriv (fun t => t ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ t) r +
        (((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) * (r ^ (p % 2) *
          sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) -
        r ^ (p % 2) * sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r :=
    fun j i k => mul_pow_mul_sphereIntegralRadialWeight_coordDeriv hm hφ
      (hP.contDiff_coord_mul i k) (hP.coord_mul_homogeneous i k) j (p % 2) hr
  have e1 : r • ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x i * P k x) (coordDeriv j φ) r) •
        ((b k * 𝐞 i) * 𝐞 j) =
      r • (∑ j, ∑ i, ∑ k, deriv (fun t => t ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ t) r • ((b k * 𝐞 i) * 𝐞 j)) +
      (((p + 1 : ℕ) : ℝ) + m - 1 - ((p % 2 : ℕ) : ℝ)) • (∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (fun x => x j * (x i * P k x)) φ r) • ((b k * 𝐞 i) * 𝐞 j)) -
      ∑ j, ∑ i, ∑ k, (r ^ (p % 2) *
        sphereIntegralRadialWeight m (coordDeriv j (fun x => x i * P k x)) φ r) •
        ((b k * 𝐞 i) * 𝐞 j) := by
    simp only [Finset.smul_sum, smul_smul, hpt, sub_smul, add_smul, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
  rw [e1, hG, hG', hH]
  simp only [Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  module

/-- **[BDS04, Example 10.2]**: `T_{−p,p}` is the function `P_p(ω)`. -/
theorem cliffordSphericalT_neg_self (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    cliffordSphericalT m p P b (-p) φ =
      ∑ k, (∫ y, P k ((euclideanNorm y)⁻¹ • y) * φ y) • b k := by
  rw [cliffordSphericalT_eq_integral hm hP hφ hcs (by simp; positivity)]
  simp

/-- **[BDS04, Example 10.2]**: `U_{−p−1,p}` is the function `ωP_p(ω)/r`, `m ≥ 2`. -/
theorem cliffordSphericalU_neg_self_sub_one (hm : 2 ≤ m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    cliffordSphericalU m p P b (-p - 1) φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
      (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) • (𝐞 i * b k) := by
  rw [cliffordSphericalU_eq_integral (by omega) hP hφ hcs
    (by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith)]
  simp only [show -(p : ℝ) - 1 + p = -1 by ring]

/-- **[BDS04, Example 10.2]**: `V_{−p−1,p}` is the function `P_p(ω)ω/r`, `m ≥ 2`. -/
theorem cliffordSphericalV_neg_self_sub_one (hm : 2 ≤ m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    cliffordSphericalV m p P b (-p - 1) φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
      (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) • (b k * 𝐞 i) := by
  rw [cliffordSphericalV_eq_integral (by omega) hP hφ hcs
    (by have : (2 : ℝ) ≤ m := by exact_mod_cast hm
        linarith)]
  simp only [show -(p : ℝ) - 1 + p = -1 by ring]

/-- **[BDS04, Example 10.2]**: `∂T_{−p,p} = −pU_{−p−1,p}` and `T_{−p,p}∂ = −pV_{−p−1,p}`,
`m ≥ 2`: `∂P_p(ω) = −(p/r)ωP_p(ω)`, `P_p(ω)∂ = −(p/r)P_p(ω)ω`. -/
theorem dirac_cliffordSphericalT_neg_self (hm : 2 ≤ m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    leftDiracFunctional (cliffordSphericalT m p P b (-p)) φ =
        (-(p : ℝ)) • cliffordSphericalU m p P b (-p - 1) φ ∧
      rightDiracFunctional (cliffordSphericalT m p P b (-p)) φ =
        (-(p : ℝ)) • cliffordSphericalV m p P b (-p - 1) φ := by
  have hν : ∀ n : ℕ, Odd n → -(p : ℝ) + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n := fun n hn h => by
    have h1 := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
    have h2 : ((p % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt p two_pos)
    have h3 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn.pos
    linarith
  exact ⟨leftDirac_cliffordSphericalT_eq (by omega) hP hφ hcs hν,
    rightDirac_cliffordSphericalT_eq (by omega) hP hφ hcs hν⟩

end More

/-! ## The four cases at the integers, in the source's parametrization -/

section Integers

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **[BDS04, Propositions 10.3, 10.5 (i), (iii)]**: at `λ = −m + 1 − p_e − 2l`,
`∂T_{λ,p} = −(m + p_e + 2l − 1)U_{−m−p_e−2l,p}` and the same with `T_{λ,p}∂`, `V`. -/
theorem dirac_cliffordSphericalT_at_even (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (cliffordSphericalT m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l - 1)) •
          cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ ∧
      rightDiracFunctional
        (cliffordSphericalT m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l - 1)) •
          cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ := by
  have h := dirac_cliffordSphericalT_of_even hm hP hφ hcs (n := 2 * l) (even_two_mul l)
    (s := -m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) (by push_cast; ring)
  rw [show (-(m : ℝ) + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) - 1 =
    -m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l by ring] at h
  convert h using 3 <;> ring

/-- **[BDS04, Proposition 10.5 (ii), (iv)]**: at `λ = −m − p_e − 2l`,
`∂T_{λ,p} = −(m + p_e + 2l)U_{−m−p_e−2l−1,p} + a_m/((2K + 1)! C(K + 1)) ∑ⱼₖ ∂ⱼΔ^K(Pₖφ)(0) eⱼeₖ`,
`K = ⌊p/2⌋ + l`, and the same with `T_{λ,p}∂`, `V` and `eₖeⱼ`. -/
theorem dirac_cliffordSphericalT_at_odd (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l)) •
          cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
          ((2 * (p / 2 + l) + 1).factorial *
            (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
              (2 * (p / 2 + l + 1)).factorial *
              (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
          (euclideanCliffordGenerator j * b k) ∧
      rightDiracFunctional
        (cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        (-((m : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 2 * l)) •
          cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ +
        ∑ j, ∑ k, ((sphereMeasure m).real univ *
          coordDeriv j (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0 /
          ((2 * (p / 2 + l) + 1).factorial *
            (2 ^ (2 * (p / 2 + l + 1)) * (p / 2 + l + 1).factorial /
              (2 * (p / 2 + l + 1)).factorial *
              (Real.Gamma (m / 2 + (p / 2 + l + 1 : ℕ)) / Real.Gamma (m / 2))))) •
          (b k * euclideanCliffordGenerator j) := by
  have hν : -(m : ℝ) - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) =
      -((2 * l + 1 : ℕ) : ℝ) := by push_cast; ring
  have h1 := leftDirac_cliffordSphericalT_eq_add hm hP hφ hcs l hν
  have h2 := rightDirac_cliffordSphericalT_eq_add hm hP hφ hcs l hν
  have hK : l + p / 2 = p / 2 + l := add_comm _ _
  rw [hK] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    congr 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [div_div]
      ring_nf
  · rw [h2]
    congr 1
    · congr 1; ring
    · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [div_div]
      ring_nf

/-- **[BDS04, Propositions 11.4, 11.5]**: at `λ = −m + 1 − p_e − 2l`,
`∂U_{λ,p} = V_{λ,p}∂ = (2l + p_e − 2p)T_{−m−p_e−2l,p} − a_m/((2K)! C(K)) ∑ₖ Δ^K(Pₖφ)(0) eₖ`,
`K = ⌊p/2⌋ + l`, the last term `−a_m/((2K)! C(K)) P_p Δ^Kδ`. -/
theorem dirac_cliffordSphericalUV_at_even (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional
        (cliffordSphericalU m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) • b k ∧
      rightDiracFunctional
        (cliffordSphericalV m p P b (-m + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) φ -
        ∑ k, ((sphereMeasure m).real univ / ((2 * (p / 2 + l)).factorial *
          (2 ^ (2 * (p / 2 + l)) * (p / 2 + l).factorial / (2 * (p / 2 + l)).factorial *
            (Real.Gamma (m / 2 + (p / 2 + l : ℕ)) / Real.Gamma (m / 2)))) *
          (hessianTrace^[p / 2 + l] (fun x => P k x * φ x)) 0) • b k := by
  have hν : -(m : ℝ) + 1 - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) =
      -((2 * l : ℕ) : ℝ) := by push_cast; ring
  have h1 := leftDirac_cliffordSphericalU_eq_sub hm hP hφ hcs l hν
  have h2 := rightDirac_cliffordSphericalV_eq_sub hm hP hφ hcs l hν
  have hK : l + p / 2 = p / 2 + l := add_comm _ _
  rw [hK] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    congr 1
    · congr 1
      · ring
      · congr 1; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [div_div]
      ring_nf
  · rw [h2]
    congr 1
    · congr 1
      · ring
      · congr 1; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [div_div]
      ring_nf

/-- **[BDS04, Proposition 11.5]**: at `λ = −m − p_e − 2l`,
`∂U_{λ,p} = V_{λ,p}∂ = (2l + p_e + 1 − 2p)T_{−m−p_e−2l−1,p}`. -/
theorem dirac_cliffordSphericalUV_at_odd (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    leftDiracFunctional (cliffordSphericalU m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 1 - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ ∧
      rightDiracFunctional
        (cliffordSphericalV m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l)) φ =
        ((2 * l : ℝ) + ((2 * (p / 2) : ℕ) : ℝ) + 1 - 2 * p) •
          cliffordSphericalT m p P b (-m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l - 1) φ := by
  have h := dirac_cliffordSphericalUV_of_odd hm hP hφ hcs (n := 2 * l + 1) (odd_two_mul_add_one l)
    (s := -m - ((2 * (p / 2) : ℕ) : ℝ) - 2 * l) (by push_cast; ring)
  convert h using 3 <;> ring

end Integers

/-! ## [BDS04, Examples 11.2, 11.3] -/

section Examples11

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m} {φ : EuclideanPoint m → ℝ}

/-- **[BDS04, Example 11.2]**: `U_{1,p} = r^{p+1}ωP_p(ω)`, `T_{0,p} = r^pP_p(ω)`, and
`∂U_{1,p} = V_{1,p}∂ = −(m + 2p)T_{0,p}`. -/
theorem cliffordSpherical_example_one (hm : 0 < m) (hP : IsCliffordMonogenicHomogeneous p P b)
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    cliffordSphericalU m p P b 1 φ = ∑ i, ∑ k, (∫ y, euclideanNorm y ^ ((p : ℝ) + 1) *
        (((euclideanNorm y)⁻¹ • y) i * P k ((euclideanNorm y)⁻¹ • y) * φ y)) • (𝐞 i * b k) ∧
      cliffordSphericalT m p P b 0 φ = ∑ k, (∫ y, euclideanNorm y ^ (p : ℝ) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • b k ∧
      leftDiracFunctional (cliffordSphericalU m p P b 1) φ =
        (-((m : ℝ) + 2 * p)) • cliffordSphericalT m p P b 0 φ ∧
      rightDiracFunctional (cliffordSphericalV m p P b 1) φ =
        (-((m : ℝ) + 2 * p)) • cliffordSphericalT m p P b 0 φ := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hν : ∀ n : ℕ, Even n → (1 : ℝ) + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n := fun n _ h => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    have : (0 : ℝ) ≤ ((2 * (p / 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cliffordSphericalU_eq_integral hm hP hφ hcs
      (by linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)])]
    simp only [add_comm (1 : ℝ)]
  · rw [cliffordSphericalT_eq_integral hm hP hφ hcs
      (by linarith [(p.cast_nonneg : (0 : ℝ) ≤ p)])]
    simp only [zero_add]
  · rw [leftDirac_cliffordSphericalU_eq hm hP hφ hcs hν, sub_self]
    congr 1
    ring
  · rw [rightDirac_cliffordSphericalV_eq hm hP hφ hcs hν, sub_self]
    congr 1
    ring

/-- **[BDS04, Example 11.3]**, `p ≥ 1`, `m ≥ 2`: `U_{−p,p} = ωP_p(ω)`, `V_{−p,p} = P_p(ω)ω`,
`T_{−p−1,p} = P_p(ω)/r`, and `∂U_{−p,p} = V_{−p,p}∂ = −(m + p − 1)T_{−p−1,p}`, i.e.
`∂(ωP_p(ω)) = (P_p(ω)ω)∂ = −(m + p − 1)P_p(ω)/r`. -/
theorem cliffordSpherical_example_outer (hp : 1 ≤ p) (hm : 2 ≤ m)
    (hP : IsCliffordMonogenicHomogeneous p P b) (hb : LinearIndependent ℝ b) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    cliffordSphericalU m p P b (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) • (𝐞 i * b k) ∧
      cliffordSphericalV m p P b (-p) φ = ∑ i, ∑ k, (∫ y, ((euclideanNorm y)⁻¹ • y) i *
        P k ((euclideanNorm y)⁻¹ • y) * φ y) • (b k * 𝐞 i) ∧
      cliffordSphericalT m p P b (-p - 1) φ = ∑ k, (∫ y, euclideanNorm y ^ (-1 : ℝ) *
        (P k ((euclideanNorm y)⁻¹ • y) * φ y)) • b k ∧
      leftDiracFunctional (cliffordSphericalU m p P b (-p)) φ =
        (-((m : ℝ) + p - 1)) • cliffordSphericalT m p P b (-p - 1) φ ∧
      rightDiracFunctional (cliffordSphericalV m p P b (-p)) φ =
        (-((m : ℝ) + p - 1)) • cliffordSphericalT m p P b (-p - 1) φ := by
  have hm0 : 0 < m := by omega
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hν : ∀ n : ℕ, Even n → 0 < n → -(p : ℝ) + m - 1 + ((2 * (p / 2) : ℕ) : ℝ) ≠ -n :=
    fun n _ hn h => by
      have h1 := natCast_two_mul_div_two_add_mod_two (R := ℝ) p
      have h2 : ((p % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (Nat.mod_lt p two_pos)
      have h4 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [cliffordSphericalU_eq_integral hm0 hP hφ hcs (by rw [neg_add_cancel]; linarith)]
    simp
  · rw [cliffordSphericalV_eq_integral hm0 hP hφ hcs (by rw [neg_add_cancel]; linarith)]
    simp
  · rw [cliffordSphericalT_eq_integral hm0 hP hφ hcs (by linarith)]
    simp only [show -(p : ℝ) - 1 + p = -1 by ring]
  · rw [leftDirac_cliffordSphericalU_eq_of_one_le hp hm0 hP hb hφ hcs hν]
    congr 1
    ring
  · rw [rightDirac_cliffordSphericalV_eq_of_one_le hp hm0 hP hb hφ hcs hν]
    congr 1
    ring

end Examples11

/-! ## [BDS04, Lemma 7.1] -/

section Lemma71

variable {p : ℕ} {ι : Type*} [Fintype ι] {P : ι → EuclideanPoint m → ℝ}
    {b : ι → EuclideanCliffordAlgebra m}

theorem differentiableAt_cliffordCoordinates_sum_smul {ι : Type*} [Fintype ι]
    (g : ι → EuclideanPoint m → ℝ) (c : ι → EuclideanCliffordAlgebra m) {x : EuclideanPoint m}
    (hg : ∀ a, DifferentiableAt ℝ (g a) x) :
    DifferentiableAt ℝ (cliffordCoordinates (fun y => ∑ a, g a y • c a)) x := by
  have : cliffordCoordinates (fun y => ∑ a, g a y • c a) =
      fun y => ∑ a, g a y • euclideanCliffordCoordinateEquiv m (c a) := funext fun y => by
    simp [cliffordCoordinates, map_sum, map_smul]
  rw [this]
  exact DifferentiableAt.fun_sum fun a _ => (hg a).smul_const _

/-- `∑ᵢ eᵢ (∑ₖ aₖbₖ) eᵢ = c ∑ₖ aₖbₖ` when `∑ᵢ eᵢ bₖ eᵢ = c bₖ` for every `k`. -/
theorem sum_generator_mul_sum_mul_generator {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (a : ι → ℝ) :
    ∑ i, 𝐞 i * (∑ k, a k • b k) * 𝐞 i = c • ∑ k, a k • b k := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.smul_sum, hc, smul_comm]

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- `E(Fx) = (EF)x + Fx` wherever `F` is differentiable. -/
theorem smoothEuler_mul_position {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothEuler (fun y => F y * ιₘ y) x = smoothEuler F x * ιₘ x + F x * ιₘ x := by
  have hι := differentiableAt_cliffordCoordinates_linearMap ιₘ x
  simp only [smoothEuler, smoothPartial_mul_apply _ hF hι, smoothPartial_linearMap _ ιₘ x,
    smul_add, Finset.sum_add_distrib, Finset.sum_mul, smul_mul_assoc]
  congr 1
  rw [ι_eq_sum_smul_generator x, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (mul_smul_comm _ _ _).symm

/-- `(Fx)∂ = −(F∂)x − 2EF − mF`, the right form of `∂(xF) + x∂F = −2EF − mF`. -/
theorem smoothRightDirac_mul_position_add
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) :
    smoothRightDirac (fun y => F y * ιₘ y) x + smoothRightDirac F x * ιₘ x =
      -((2 : ℝ) • smoothEuler F x) - (m : ℝ) • F x := by
  have hι := differentiableAt_cliffordCoordinates_linearMap ιₘ x
  have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
    fun i => rfl
  have hpart : ∀ i, smoothPartial i (fun y => F y * ιₘ y) x =
      smoothPartial i F x * ιₘ x + F x * 𝐞 i := fun i => by
    rw [smoothPartial_mul_apply i hF hι, smoothPartial_linearMap i ιₘ x, hgen]
  have hanti : ∀ i, ιₘ x * 𝐞 i = -(𝐞 i * ιₘ x) + (-2 * x i) • (1 : EuclideanCliffordAlgebra m) :=
    fun i => by
      have := generator_mul_sum_add_sum_mul (fun j => x j) i
      have hx : ιₘ x = ∑ j, x j • 𝐞 j := ι_eq_sum_smul_generator x
      rw [hx, ← this]; abel
  have key : ∀ i, (smoothPartial i F x * ιₘ x + F x * 𝐞 i) * 𝐞 i =
      -(smoothPartial i F x * 𝐞 i * ιₘ x) + (-2 * x i) • smoothPartial i F x - F x := fun i => by
    rw [add_mul, mul_assoc, hanti, mul_assoc, euclideanCliffordGenerator_sq]
    simp only [mul_add, mul_neg, mul_smul_comm, mul_one, ← mul_assoc]
    abel
  simp only [smoothRightDirac, hgen, hpart, key, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hE : smoothEuler F x = ∑ i, x i • smoothPartial i F x := rfl
  rw [hE, ← Finset.sum_mul, ← Nat.cast_smul_eq_nsmul ℝ, Finset.smul_sum]
  have : ∑ i, (-2 * x i) • smoothPartial i F x = ∑ i, (-2 : ℝ) • (x i • smoothPartial i F x) :=
    Finset.sum_congr rfl fun i _ => by rw [smul_smul]
  rw [this, ← Finset.smul_sum]
  simp only [← Finset.smul_sum]
  module

/-- **[BDKD05, Lemma 3.4]**, first formula: `∂(Fx) = (∂F)x + cF` at a point where
`∑ᵢ eᵢ F(x) eᵢ = cF(x)`; for an `s`-vector `F`, `c = (−1)^{s+1}(m − 2s)`
(`sum_gen_mul_mul_gen_of_mem_euclideanGrade`). -/
theorem smoothDirac_mul_position_eq {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} {c : ℝ} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x)
    (hc : ∑ i, 𝐞 i * F x * 𝐞 i = c • F x) :
    smoothDirac (fun y => F y * ιₘ y) x = smoothDirac F x * ιₘ x + c • F x := by
  have hι := differentiableAt_cliffordCoordinates_linearMap ιₘ x
  simp only [smoothDirac, smoothPartial_mul_apply _ hF hι, smoothPartial_linearMap _ ιₘ x,
    mul_add, Finset.sum_add_distrib, Finset.sum_mul, smul_eq_mul, ← mul_assoc]
  rw [← hc]
  rfl

/-- **[BDKD05, Lemma 3.4]**, second formula: `(xF)∂ = x(F∂) + cF` where
`∑ᵢ eᵢ F(x) eᵢ = cF(x)`. -/
theorem smoothRightDirac_position_mul_eq {F : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} {c : ℝ} (hF : DifferentiableAt ℝ (cliffordCoordinates F) x)
    (hc : ∑ i, 𝐞 i * F x * 𝐞 i = c • F x) :
    smoothRightDirac (fun y => ιₘ y * F y) x = ιₘ x * smoothRightDirac F x + c • F x := by
  have hι := differentiableAt_cliffordCoordinates_linearMap ιₘ x
  simp only [smoothRightDirac, smoothPartial_mul_apply _ hι hF, smoothPartial_linearMap _ ιₘ x,
    add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  rw [← hc, add_comm]
  simp only [mul_assoc]
  rfl

/-- **[BDKD05, Lemma 3.6]**, first formula: `∂(xFx) = −(m + 2)Fx − 2(EF)x − x(∂F)x − c xF`, i.e.
`−(m + 2E + 2)Fx − x(∂F)x + (−1)^s(m − 2s)xF` for an `s`-vector `F`, where
`∑ᵢ eᵢ F(x) eᵢ = cF(x)`. -/
theorem smoothDirac_position_mul_mul_position_eq
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} {c : ℝ}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) (hc : ∑ i, 𝐞 i * F x * 𝐞 i = c • F x) :
    smoothDirac (fun y => ιₘ y * F y * ιₘ y) x =
      -((m : ℝ) + 2) • (F x * ιₘ x) - (2 : ℝ) • (smoothEuler F x * ιₘ x) -
        ιₘ x * smoothDirac F x * ιₘ x - c • (ιₘ x * F x) := by
  have hι := differentiableAt_cliffordCoordinates_linearMap ιₘ x
  have hFx : DifferentiableAt ℝ (cliffordCoordinates fun y => F y * ιₘ y) x :=
    differentiableAt_cliffordCoordinates_mul hF hι
  have h := smoothDirac_smoothPosition_add hFx
  have hfun : (fun y => ιₘ y * F y * ιₘ y) = smoothPosition (fun y => F y * ιₘ y) := by
    funext y; simp only [smoothPosition, mul_assoc]
  rw [smoothEuler_mul_position hF, smoothDirac_mul_position_eq hF hc] at h
  rw [hfun, eq_sub_of_add_eq h]
  simp only [mul_add, mul_smul_comm, smul_add, ← mul_assoc]
  module

/-- **[BDKD05, Lemma 3.6]**, second formula:
`(xFx)∂ = −(m + 2)xF − 2x(EF) − x(F∂)x − c Fx` where `∑ᵢ eᵢ F(x) eᵢ = cF(x)`. -/
theorem smoothRightDirac_position_mul_mul_position_eq
    {F : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m} {c : ℝ}
    (hF : DifferentiableAt ℝ (cliffordCoordinates F) x) (hc : ∑ i, 𝐞 i * F x * 𝐞 i = c • F x) :
    smoothRightDirac (fun y => ιₘ y * F y * ιₘ y) x =
      -((m : ℝ) + 2) • (ιₘ x * F x) - (2 : ℝ) • (ιₘ x * smoothEuler F x) -
        ιₘ x * smoothRightDirac F x * ιₘ x - c • (F x * ιₘ x) := by
  have hι := differentiableAt_cliffordCoordinates_linearMap ιₘ x
  have hxF : DifferentiableAt ℝ (cliffordCoordinates fun y => ιₘ y * F y) x :=
    differentiableAt_cliffordCoordinates_mul hι hF
  have h := smoothRightDirac_mul_position_add hxF
  have hE : smoothEuler (fun y => ιₘ y * F y) x = ιₘ x * F x + ιₘ x * smoothEuler F x :=
    smoothEuler_smoothPosition hF
  rw [hE, smoothRightDirac_position_mul_eq hF hc] at h
  rw [eq_sub_of_add_eq h]
  simp only [add_mul, smul_mul_assoc, smul_add, mul_assoc]
  module

namespace IsCliffordMonogenicHomogeneous

variable (hP : IsCliffordMonogenicHomogeneous p P b)
include hP

/-- **`∂(P_p(x)x) = cP_p(x)`** where `∑ᵢ eᵢbₖeᵢ = cbₖ` [BDS04, §7], [BDKD05, Proposition 3.1
(ii)]: `c = m − 2` for vectors, `(−1)^{s+1}(m − 2s)` for `s`-vectors. -/
theorem smoothDirac_mul_position {c : ℝ} (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k)
    (x : EuclideanPoint m) :
    smoothDirac (fun y => (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      c • ∑ k, P k x • b k := by
  have hPv : DifferentiableAt ℝ (cliffordCoordinates (fun y => ∑ k, P k y • b k)) x :=
    differentiableAt_cliffordCoordinates_sum_smul P b fun k => hP.differentiable k x
  rw [smoothDirac_mul_position_eq hPv (sum_generator_mul_sum_mul_generator hc _),
    congrFun hP.left x, Pi.zero_apply, zero_mul, zero_add]

/-- `P_p(x)x` has differentiable coordinates. -/
theorem differentiableAt_mul_position (x : EuclideanPoint m) :
    DifferentiableAt ℝ (cliffordCoordinates
      (fun y => (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y)) x := by
  have hFsum : (fun y => (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) =
      fun y => ∑ kl : ι × Fin m, (P kl.1 y * y kl.2) • (b kl.1 * 𝐞 kl.2) := by
    funext y
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    rw [ι_eq_sum_smul_generator]
    simp only [hgen, Fintype.sum_prod_type, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [hFsum]
  exact differentiableAt_cliffordCoordinates_sum_smul _ _ fun kl =>
    (hP.differentiable kl.1 x).mul (differentiableAt_apply kl.2 x)

/-- `P_p(x)x` is homogeneous of degree `p + 1`. -/
theorem mul_position_homogeneous (x : EuclideanPoint m) (t : ℝ) (ht : 0 < t) :
    (∑ k, P k (t • x) • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) (t • x) =
      t ^ ((p : ℝ) + 1) •
        ((∑ k, P k x • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) x) := by
  simp only [map_smul, hP.homogeneous, mul_smul_comm, ← smul_smul, ← Finset.smul_sum,
    smul_mul_assoc]
  rw [smul_smul]
  congr 1
  rw [Real.rpow_add ht, Real.rpow_one, Real.rpow_natCast]
  ring

/-- **[BDS04, Lemma 7.1]**, [BDKD05, Proposition 3.1 (iii)]: `∂(xP_p(x)x) =
−(m + 2p + 2)P_p(x)x − c xP_p(x)` where `∑ᵢ eᵢbₖeᵢ = cbₖ`: `−(m − 2)xP_p` for vectors,
`(−1)^s(m − 2s)xP_p` for `s`-vectors. -/
theorem smoothDirac_position_mul_mul_position {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) (x : EuclideanPoint m) :
    smoothDirac (fun y => CliffordAlgebra.ι (euclideanQuadraticForm m) y *
        (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -((m : ℝ) + 2 * p + 2) • ((∑ k, P k x • b k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) -
        c • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * ∑ k, P k x • b k) := by
  have hPv : DifferentiableAt ℝ (cliffordCoordinates (fun y => ∑ k, P k y • b k)) x :=
    differentiableAt_cliffordCoordinates_sum_smul P b fun k => hP.differentiable k x
  rw [smoothDirac_position_mul_mul_position_eq hPv (sum_generator_mul_sum_mul_generator hc _),
    congrFun hP.left x, smoothEuler_eq_smul_of_homogeneous (lam := (p : ℝ))
      (fun t _ => by simp only [hP.homogeneous, Real.rpow_natCast, Finset.smul_sum, smul_smul])
      hPv]
  simp only [Pi.zero_apply, mul_zero, zero_mul, sub_zero, smul_mul_assoc]
  module

/-- **[BDS04, Lemma 7.2]**: `∂_ω(P_p(ω)ω) = −(p + 1)ωP_p(ω)ω + cP_p(ω)` on the unit sphere, where
`∑ᵢ eᵢbₖeᵢ = cbₖ`, with `∂_ω = ωΓ_ω` (`Γ_ω = −ω∂_ω`, [BDS04, §2]) and `Γ` the angular operator
`Γf = −xDf − Ef` (`smoothAngular`) acting on the homogeneous extension `P_p(x)x` of `P_p(ω)ω`. -/
theorem position_mul_smoothAngular_mul_position {c : ℝ}
    (hc : ∀ k, ∑ i, 𝐞 i * b k * 𝐞 i = c • b k) {x : EuclideanPoint m}
    (hx : euclideanNorm x = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm m) x * smoothAngular
        (fun y => (∑ k, P k y • b k) * CliffordAlgebra.ι (euclideanQuadraticForm m) y) x =
      -((p : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm m) x * (∑ k, P k x • b k) *
          CliffordAlgebra.ι (euclideanQuadraticForm m) x) +
        c • ∑ k, P k x • b k := by
  rw [smoothAngular, smoothEuler_eq_smul_of_homogeneous (hP.mul_position_homogeneous x)
    (hP.differentiableAt_mul_position x), hP.smoothDirac_mul_position hc x, mul_sub, mul_neg,
    ← mul_assoc, ι_mul_ι_self_eq_neg_sq_euclideanNorm, hx]
  simp only [mul_smul_comm, neg_smul, one_pow, one_smul, neg_one_mul, ← mul_assoc]
  module

end IsCliffordMonogenicHomogeneous

end Lemma71

/-! ## The printed sign of [BDS04, Remark 10.4] -/

section Erratum

/-- The gradient `P = (x₁, x₀)` of the harmonic `x₀x₁` on `ℝ²`, a vector-valued homogeneous
monogenic of degree `1`. -/
def gradientProductPlane : Fin 2 → EuclideanPoint 2 → ℝ := ![fun x => x 1, fun x => x 0]

/-- `∂ᵢxⱼ = δᵢⱼ`. -/
theorem coordDeriv_apply_coord {n : ℕ} (i j : Fin n) (x : EuclideanPoint n) :
    coordDeriv i (fun y : EuclideanPoint n => y j) x = if i = j then 1 else 0 := by
  rw [coordDeriv, (hasFDerivAt_apply j x).fderiv]
  simp [Pi.single_apply, eq_comm]

theorem isVectorMonogenicHomogeneous_gradientProductPlane :
    IsVectorMonogenicHomogeneous 1 gradientProductPlane := by
  have hP : ∀ k, Differentiable ℝ (gradientProductPlane k) := fun k => by
    fin_cases k
    · exact differentiable_apply 1
    · exact differentiable_apply 0
  have hd : ∀ i k x, coordDeriv i (gradientProductPlane k) x =
      if i = (if k = 0 then 1 else 0) then 1 else 0 := fun i k x => by
    fin_cases k <;> simp [gradientProductPlane, coordDeriv_apply_coord]
  have hanti := euclideanCliffordGenerator_anticommute (n := 2) (i := 0) (j := 1) (by decide)
  refine ⟨fun k => ?_, fun k t x => ?_, ?_, ?_⟩
  · fin_cases k
    · exact contDiff_apply ℝ (fun _ => ℝ) 1
    · exact contDiff_apply ℝ (fun _ => ℝ) 0
  · fin_cases k <;> simp [gradientProductPlane]
  · funext x
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    simp only [smoothDirac, Pi.zero_apply, hgen]
    simp only [smoothPartial_vector hP]
    simp [hd, Fin.sum_univ_two, hanti]
  · funext x
    have hgen : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm 2) (standardBasisVector i) = 𝐞 i :=
      fun i => rfl
    simp only [smoothRightDirac, Pi.zero_apply, hgen]
    simp only [smoothPartial_vector hP]
    simp [hd, Fin.sum_univ_two, add_comm (𝐞 1 * 𝐞 0), hanti]

/-- **The printed form of [BDS04, Remark 10.4] fails**: with `E_m(x) = x̄/(a_m|x|^m)` of [BDS04,
§2], `a_mE_m(x)P_{2k+1}(ω) = −ωP_{2k+1}(ω)/r^{m−1} = −U_{−m−2k,2k+1}`, so the printed
`∂(P_{2k+1}(ω)/r^{m−2}) = −(m + 2k − 1)a_mE_m(x)P_{2k+1}(ω)` says
`∂T_{−m−2k+1,2k+1} = (m + 2k − 1)U_{−m−2k,2k+1}`, while Proposition 10.3 gives
`−(m + 2k − 1)U_{−m−2k,2k+1}`; at `m = 2`, `k = 0`, `P = (x₁, x₀)` and a bump about `(3, 3)` the
scalar part of `U_{−2,1}` is `−2∫ ω₀ω₁ φ/|x| < 0`. -/
theorem exists_dirac_sphericalMonogenicT_ne_printed :
    ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      leftDiracFunctional (sphericalMonogenicT 2 1 gradientProductPlane (-1)) φ ≠
        (-1 : ℝ) • ∑ i, ∑ k, (∫ y, -(y i / euclideanNorm y ^ (2 : ℕ)) *
          (gradientProductPlane k ((euclideanNorm y)⁻¹ • y) * φ y)) •
          (euclideanCliffordGenerator i * euclideanCliffordGenerator k) := by
  have hP := isVectorMonogenicHomogeneous_gradientProductPlane
  set c : EuclideanPoint 2 := ![3, 3]
  let b : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun h => ?_⟩
  -- `∂T_{−1,1} = −U_{−2,1}`
  have hT := (dirac_cliffordSphericalT_at_even (m := 2) two_pos hP b.contDiff
    b.hasCompactSupport 0).1
  have e1 : (-((2 : ℕ) : ℝ) + 1 - ((2 * (1 / 2) : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) = -1 := by norm_num
  have e2 : (-((2 : ℕ) : ℝ) - ((2 * (1 / 2) : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) = -2 := by norm_num
  have e3 : (-(((2 : ℕ) : ℝ) + ((2 * (1 / 2) : ℕ) : ℝ) + 2 * ((0 : ℕ) : ℝ) - 1)) = -1 := by
    norm_num
  rw [e1, e2, e3, neg_one_smul] at hT
  -- `U_{−2,1}` as an integral
  have hU := cliffordSphericalU_eq_integral (m := 2) two_pos hP b.contDiff b.hasCompactSupport
    (s := -2) (by norm_num)
  rw [show (-2 : ℝ) + ((1 : ℕ) : ℝ) = -1 by norm_num] at hU
  -- the printed right side is `U_{−2,1}`
  have hpt : ∀ (i k : Fin 2) (y : EuclideanPoint 2),
      -(y i / euclideanNorm y ^ (2 : ℕ)) *
        (gradientProductPlane k ((euclideanNorm y)⁻¹ • y) * b y) =
        -(euclideanNorm y ^ (-1 : ℝ) * (((euclideanNorm y)⁻¹ • y) i *
          gradientProductPlane k ((euclideanNorm y)⁻¹ • y) * b y)) := fun i k y => by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (euclideanNormSq y)) with h0 | hpos
    · change 0 = euclideanNorm y at h0
      rw [← h0]; simp
    · change 0 < euclideanNorm y at hpos
      rw [Real.rpow_neg_one, Pi.smul_apply, smul_eq_mul]
      field_simp
  simp only [hpt, integral_neg, neg_smul, Finset.sum_neg_distrib, smul_neg, neg_neg,
    one_smul] at h
  rw [hT, ← hU] at h
  -- so `U = −U`, against its scalar part
  have hU0 : cliffordSphericalU 2 1 gradientProductPlane 𝐞 (-2) b = 0 := by
    have h2 : (2 : ℝ) • cliffordSphericalU 2 1 gradientProductPlane 𝐞 (-2) b = 0 := by
      rw [two_smul]; nth_rewrite 1 [← h]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hscal := congrArg (cliffordScalarCoord 2) hU0
  rw [hU, map_zero] at hscal
  simp only [map_add, map_smul, cliffordScalarCoord_euclideanCliffordGenerator_mul,
    Fin.sum_univ_two, Fin.isValue, ↓reduceIte, smul_eq_mul, mul_neg, mul_one, mul_zero,
    add_zero, zero_add, one_ne_zero, zero_ne_one] at hscal
  -- the two diagonal integrals are positive
  have hball : ∀ y ∈ Metric.ball c 2, 1 < y 0 ∧ 1 < y 1 := by
    intro y hy
    have h0 := (norm_le_pi_norm (y - c) 0).trans_lt
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy)
    have h1 := (norm_le_pi_norm (y - c) 1).trans_lt
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy)
    simp only [Pi.sub_apply, Real.norm_eq_abs, c] at h0 h1
    norm_num at h0 h1
    constructor <;> linarith [(abs_lt.1 h0).1, (abs_lt.1 h1).1]
  have hpos : ∀ k : Fin 2, 0 < ∫ y, euclideanNorm y ^ (-1 : ℝ) *
      (((euclideanNorm y)⁻¹ • y) k * gradientProductPlane k ((euclideanNorm y)⁻¹ • y) * b y) :=
      fun k => by
    have hval : ∀ y, euclideanNorm y ^ (-1 : ℝ) * (((euclideanNorm y)⁻¹ • y) k *
        gradientProductPlane k ((euclideanNorm y)⁻¹ • y) * b y) =
        euclideanNorm y ^ (-1 : ℝ) * ((euclideanNorm y)⁻¹ * (euclideanNorm y)⁻¹) *
          (y 0 * y 1) * b y := fun y => by
      fin_cases k <;>
        simp only [gradientProductPlane, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;> ring
    simp only [hval]
    have hnn : ∀ y, 0 ≤ euclideanNorm y ^ (-1 : ℝ) * ((euclideanNorm y)⁻¹ * (euclideanNorm y)⁻¹) *
        (y 0 * y 1) * b y := by
      intro y
      by_cases hy : y ∈ Metric.ball c 2
      · have := hball y hy
        have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
        have := b.nonneg (x := y)
        have : 0 ≤ y 0 * y 1 := by nlinarith
        positivity
      · rw [← b.support_eq] at hy
        simp [Function.notMem_support.1 hy]
    have hint0 := integrable_euclideanNorm_rpow_mul (m := 2) two_pos b.contDiff b.hasCompactSupport
      (s := -1) (by norm_num)
    rw [integral_pos_iff_support_of_nonneg hnn]
    · refine lt_of_lt_of_le (Metric.measure_ball_pos volume c two_pos)
        (measure_mono fun y (hy : y ∈ Metric.ball c 2) => ?_)
      have h1 := hball y hy
      have hb : 0 < b y := b.pos_of_mem_ball hy
      have hn : 0 < euclideanNorm y :=
        lt_of_lt_of_le (by linarith) ((le_abs_self _).trans (abs_apply_le_euclideanNorm y 0))
      have : 0 < y 0 * y 1 := by nlinarith
      exact (by positivity : 0 < euclideanNorm y ^ (-1 : ℝ) *
        ((euclideanNorm y)⁻¹ * (euclideanNorm y)⁻¹) * (y 0 * y 1) * b y).ne'
    · refine hint0.mono ?_ (Eventually.of_forall fun y => ?_)
      · refine (((continuous_euclideanNorm.measurable.pow_const _).mul
          ((continuous_euclideanNorm.measurable.inv).mul
            continuous_euclideanNorm.measurable.inv)).mul
          ((measurable_pi_apply 0).mul (measurable_pi_apply 1))).mul
          (b.contDiff (n := 0)).continuous.measurable |>.aestronglyMeasurable
      · have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
        have ha0 := abs_apply_le_euclideanNorm y 0
        have ha1 := abs_apply_le_euclideanNorm y 1
        rw [show euclideanNorm y ^ (-1 : ℝ) * ((euclideanNorm y)⁻¹ * (euclideanNorm y)⁻¹) *
          (y 0 * y 1) * b y = euclideanNorm y ^ (-1 : ℝ) * b y *
            ((y 0 / euclideanNorm y) * (y 1 / euclideanNorm y)) by ring, norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div, abs_of_nonneg h0]
        calc |y 0| / euclideanNorm y * (|y 1| / euclideanNorm y) ≤ 1 * 1 :=
              mul_le_mul (div_le_one_of_le₀ ha0 h0) (div_le_one_of_le₀ ha1 h0) (by positivity)
                zero_le_one
          _ = 1 := one_mul 1
  have h0 := hpos 0
  have h1 := hpos 1
  simp only [smul_eq_mul, Pi.smul_apply] at h0 h1 hscal
  linarith

end Erratum

/-! ## The printed form of [BDS04, Lemma 7.2] -/

section Erratum72

theorem euclideanCliffordGenerator_one_ne_mul :
    euclideanCliffordGenerator (n := 2) 1 ≠
      euclideanCliffordGenerator 0 * euclideanCliffordGenerator 1 := by
  intro h
  have h2 := congrArg (· * euclideanCliffordGenerator (n := 2) 1) h
  simp only [mul_assoc, euclideanCliffordGenerator_sq, mul_neg, mul_one] at h2
  have h3 : euclideanCliffordGenerator (n := 2) 0 = 1 := by
    have := congrArg Neg.neg h2
    simpa using this.symm
  have h4 := congrArg (cliffordScalarCoord 2) h3
  rw [cliffordScalarCoord_euclideanCliffordGenerator, cliffordScalarCoord_one] at h4
  exact zero_ne_one h4

/-- **The printed statement of [BDS04, Lemma 7.2] fails**: it reads
`∂_ω(P_p(ω)ω) = −(p + 1)ωP_p(ω) + (m − 2)P_p(ω)`, where its proof (and the list before it) end
with `−(p + 1)ωP_p(ω)ω + (m − 2)P_p(ω)` (`position_mul_smoothAngular_mul_position`); at `m = 2`,
`P = (x₁, x₀)`, `ω = e₀` the two sides are `−2e₁` and `−2e₀e₁`. -/
theorem exists_position_mul_smoothAngular_ne_printed :
    ∃ x : EuclideanPoint 2, euclideanNorm x = 1 ∧
      CliffordAlgebra.ι (euclideanQuadraticForm 2) x * smoothAngular
          (fun y => (∑ k, gradientProductPlane k y • euclideanCliffordGenerator k) *
            CliffordAlgebra.ι (euclideanQuadraticForm 2) y) x ≠
        -(((1 : ℕ) : ℝ) + 1) • (CliffordAlgebra.ι (euclideanQuadraticForm 2) x *
          ∑ k, gradientProductPlane k x • euclideanCliffordGenerator k) +
        (((2 : ℕ) : ℝ) - 2) • ∑ k, gradientProductPlane k x • euclideanCliffordGenerator k := by
  refine ⟨Pi.single 0 1, ?_, fun h => ?_⟩
  · rw [euclideanNorm, euclideanNormSq]
    simp [Fin.sum_univ_two]
  rw [isVectorMonogenicHomogeneous_gradientProductPlane.position_mul_smoothAngular_mul_position
    sum_euclideanCliffordGenerator_sandwich (by rw [euclideanNorm, euclideanNormSq]; simp [Fin.sum_univ_two])] at h
  have hgen : CliffordAlgebra.ι (euclideanQuadraticForm 2) (Pi.single 0 1) =
      euclideanCliffordGenerator 0 := rfl
  have hPv : ∑ k, gradientProductPlane k (Pi.single 0 1) • euclideanCliffordGenerator k =
      euclideanCliffordGenerator (n := 2) 1 := by
    simp [Fin.sum_univ_two, gradientProductPlane]
  rw [hgen, hPv] at h
  have h010 : euclideanCliffordGenerator (n := 2) 0 * euclideanCliffordGenerator 1 *
      euclideanCliffordGenerator 0 = euclideanCliffordGenerator 1 := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_right (euclideanCliffordGenerator_anticommute
      (show (0 : Fin 2) ≠ 1 by decide)), mul_neg, ← mul_assoc, euclideanCliffordGenerator_sq,
      neg_one_mul, neg_neg]
  rw [h010] at h
  norm_num at h
  exact euclideanCliffordGenerator_one_ne_mul (smul_right_injective _ (by norm_num : (-2 : ℝ) ≠ 0)
    (by simpa using h))

end Erratum72

end CliffordAnalysis
