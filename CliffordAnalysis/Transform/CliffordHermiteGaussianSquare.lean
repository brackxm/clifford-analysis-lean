/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CKGeneratedPolynomial
public import CliffordAnalysis.CKSmooth.PyramidCKExtension
public import CliffordAnalysis.GeneralizedPower.ContinuationHomogeneous

/-!
# The Clifford–Hermite polynomials of `D₊ = 2x − ∂ₓ` and the CK extension of `exp(−|x|²) Pₖ`

[DBPS14, pp. 3–4] works with the weight `exp(−|x|²)` instead of the `exp(−|x|²/2)` of [DSS92]:
`D₊ = 2x − ∂ₓ`, `H_{n,m}(Pₖ) = D₊ⁿ Pₖ` (`cliffordHermiteTwo`), and

`CK[exp(−|x|²) Pₖ](x₀, x) = exp(−|x|²) ∑ₙ x₀ⁿ/n! H_{n,m}(Pₖ)(x)`   [DBPS14, (4)].

The two normalizations are dilations of each other. Here:

* `SmoothCKMonogenicOnNhd.comp_smul` — `p ↦ F(c p)` is monogenic where `F` is, at `c p` (from the
  pointwise `SmoothCKMonogenicAt.comp_smul`);
* `IsNormalCKExtension` — `F` is a CK extension of `g` on an `x₀`-normal neighbourhood `U` of `Ω`
  (monogenic on `U`, `F(0, x) = g(x)` on `Ω`), with its uniqueness `IsNormalCKExtension.eqOn`;
* `cliffordHermiteTwo_eq_vecPolyAct` — `H_{n,m}(Pₖ) = H_{n,m,k}(x) Pₖ` with `H_{n,m,k}` a real
  polynomial of degree at most `n` in the vector variable (`hermiteTwoVector`) [DBPS14, p. 3];
* `realize_cliffordHermiteTwo_eq` — `√2ᵏ H_{n,m}(Pₖ)(x) = √2ⁿ Hₙ(Pₖ)(√2 x)`, `Hₙ` of [DSS92]
  (`cliffordHermite`);
* `realize_cliffordHermiteTwo_two_mul`, `realize_cliffordHermiteTwo_two_mul_add_one` —
  **[DBPS14, (2)]**: `H_{2n,m,k}(x) = 2^{2n} n! L_n^{(k+m/2−1)}(|x|²)`,
  `H_{2n+1,m,k}(x) = 2^{2n+1} n! x L_n^{(k+m/2)}(|x|²)`;
* `ckGaussianSquareExtension` — the CK extension of `exp(−|x|²) Pₖ` on `ℝ^{m+1}`, monogenic
  (`smoothCKMonogenicOnNhd_ckGaussianSquareExtension`), with its restriction
  (`ckGaussianSquareExtension_zero_fst`) and **[DBPS14, (4)]** (`hasSum_ckGaussianSquareExtension`),
  the series converging at every point.

## The argument

`D₊ = √2 S (x − ∂ₓ) S⁻¹` for the dilation `S f(x) = f(√2 x)`, which is the induction of
`realize_cliffordHermiteTwo_eq` (`smoothDirac_comp_affine_apply`); the Laguerre form and the
generating function are those of [DSS92] (`CKSmooth/HermiteGenerating.lean`) at `√2 x`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset Polynomial
open scoped ContDiff Nat

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m

/-! ## Dilations of monogenic functions -/

/-- **Dilations preserve monogenicity on a neighbourhood.** -/
theorem SmoothCKMonogenicOnNhd.comp_smul {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {U : Set (ℝ × EuclideanPoint m)} (hF : SmoothCKMonogenicOnNhd F U) (c : ℝ) :
    SmoothCKMonogenicOnNhd (fun q => F (c • q)) ((fun q => c • q) ⁻¹' U) :=
  fun _ hp => (hF _ hp).comp_smul c

/-! ## CK extensions on `x₀`-normal neighbourhoods -/

/-- **`F` is a CK extension of `g`** on the `x₀`-normal neighbourhood `U` of `Ω ⊆ ℝᵐ`: monogenic
on `U`, with `F(0, x) = g(x)` on `Ω` ([DBPS14, (1)]; [BDS82, 14.2–14.4]). -/
def IsNormalCKExtension (F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m)
    (g : EuclideanPoint m → EuclideanCliffordAlgebra m) (Ω : Set (EuclideanPoint m))
    (U : Set (ℝ × EuclideanPoint m)) : Prop :=
  IsX0NormalNhd Ω U ∧ SmoothCKMonogenicOnNhd F U ∧ ∀ x ∈ Ω, F (0, x) = g x

/-- **The CK extension is unique**: two CK extensions of `g` on `x₀`-normal neighbourhoods of `Ω`
agree on their intersection, `m ≥ 1`. -/
theorem IsNormalCKExtension.eqOn (hm : m ≠ 0)
    {F₁ F₂ : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    {U₁ U₂ : Set (ℝ × EuclideanPoint m)} (h₁ : IsNormalCKExtension F₁ g Ω U₁)
    (h₂ : IsNormalCKExtension F₂ g Ω U₂) : EqOn F₁ F₂ (U₁ ∩ U₂) :=
  IsX0NormalNhd.eqOn_inter hm h₁.1 h₂.1 h₁.2.1 h₂.2.1 h₁.2.2 h₂.2.2

/-- A CK extension of `g` scaled by `c` is a CK extension of `c g`. -/
theorem IsNormalCKExtension.smul {F : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} {Ω : Set (EuclideanPoint m)}
    {U : Set (ℝ × EuclideanPoint m)} (h : IsNormalCKExtension F g Ω U) (c : ℝ) :
    IsNormalCKExtension (fun p => c • F p) (fun x => c • g x) Ω U :=
  ⟨h.1, h.2.1.const_smul h.1.1 c, fun x hx => by simp only [h.2.2 x hx]⟩

/-- `univ × Ω` is an `x₀`-normal neighbourhood of `Ω`, `Ω` open. -/
theorem isX0NormalNhd_univ_prod {Ω : Set (EuclideanPoint m)} (hΩ : IsOpen Ω) :
    IsX0NormalNhd Ω (univ ×ˢ Ω) :=
  isX0NormalNhd_iff.2 ⟨isOpen_univ.prod hΩ, fun x hx => ⟨trivial, hx⟩, fun p hp =>
    ⟨hp.2, by simpa [hp.2] using isPreconnected_univ⟩⟩

/-! ## The polynomials `H_{n,m}(Pₖ) = (2x − ∂ₓ)ⁿ Pₖ` -/

/-- **The operator `D₊ = 2x − ∂ₓ`** of [DBPS14, p. 3]. -/
def cliffordHermiteTwoStep (m : ℕ) : CliffordPolynomial m →ₗ[ℝ] CliffordPolynomial m :=
  (2 : ℝ) • polynomialPositionLinearMap - polynomialDiracLinearMap

theorem cliffordHermiteTwoStep_apply (f : CliffordPolynomial m) :
    cliffordHermiteTwoStep m f = (2 : ℝ) • polynomialPosition f - polynomialDirac f := by
  simp only [cliffordHermiteTwoStep, LinearMap.sub_apply, LinearMap.smul_apply,
    polynomialDiracLinearMap_apply]
  rfl

/-- **The Clifford–Hermite polynomials** `H_{n,m}(f) = D₊ⁿ f`, `D₊ = 2x − ∂ₓ` [DBPS14, p. 3]. -/
def cliffordHermiteTwo (s : ℕ) (f : CliffordPolynomial m) : CliffordPolynomial m :=
  (cliffordHermiteTwoStep m)^[s] f

@[simp]
theorem cliffordHermiteTwo_zero (f : CliffordPolynomial m) : cliffordHermiteTwo 0 f = f := rfl

/-- `H_{n+1,m}(f) = 2x H_{n,m}(f) − ∂ₓ H_{n,m}(f)`. -/
theorem cliffordHermiteTwo_succ (s : ℕ) (f : CliffordPolynomial m) :
    cliffordHermiteTwo (s + 1) f =
      (2 : ℝ) • polynomialPosition (cliffordHermiteTwo s f) -
        polynomialDirac (cliffordHermiteTwo s f) := by
  rw [cliffordHermiteTwo, Function.iterate_succ_apply', cliffordHermiteTwoStep_apply]
  rfl

/-- The real polynomials `H_{n,m,k}` in the vector variable: `H₀ = 1`,
`H_{n+1} = 2X Hₙ − D_μ Hₙ`, `μ = m + 2k` (`vectorDirac`). -/
def hermiteTwoVector (μ : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | s + 1 => C 2 * X * hermiteTwoVector μ s - vectorDirac μ (hermiteTwoVector μ s)

theorem natDegree_hermiteTwoVector_le (μ : ℝ) : ∀ s : ℕ, (hermiteTwoVector μ s).natDegree ≤ s
  | 0 => by simp [hermiteTwoVector]
  | s + 1 => by
    have ih := natDegree_hermiteTwoVector_le μ s
    rw [hermiteTwoVector]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_mul_le).trans ?_
      have : (C (2 : ℝ) * X).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans (by simp)
      omega
    · refine natDegree_le_iff_coeff_eq_zero.2 fun j hj => ?_
      rw [coeff_vectorDirac, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, neg_zero]

/-- **[DBPS14, p. 3]**: `H_{n,m}(Pₖ) = H_{n,m,k}(x) Pₖ` with `H_{n,m,k}` a real polynomial of
degree at most `n` in the vector variable. -/
theorem cliffordHermiteTwo_eq_vecPolyAct {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    cliffordHermiteTwo s M = vecPolyAct (hermiteTwoVector ((m : ℝ) + 2 * k) s) M := by
  induction s with
  | zero => simp [hermiteTwoVector, vecPolyAct_one]
  | succ s ih =>
    rw [cliffordHermiteTwo_succ, ih, polynomialDirac_vecPolyAct hM hmono, hermiteTwoVector,
      vecPolyAct_sub, mul_assoc, vecPolyAct_C_mul, vecPolyAct_X_mul]

/-- **[DBPS14, p. 3]**, as an existence statement: `H_{n,m}(Pₖ) = g(x) Pₖ` for a real polynomial `g`
of degree at most `n`. -/
theorem cliffordHermiteTwo_eq_aeval {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (hmono : PolynomialMonogenic M) (s : ℕ) :
    ∃ g : ℝ[X], g.natDegree ≤ s ∧ cliffordHermiteTwo s M = vecPolyAct g M :=
  ⟨_, natDegree_hermiteTwoVector_le _ s, cliffordHermiteTwo_eq_vecPolyAct hM hmono s⟩

/-! ## The dilation `x ↦ √2 x` -/

private theorem sqrt_two_pos : (0 : ℝ) < √2 := by positivity

private theorem sqrt_two_mul_self : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)

/-- `√2ᵏ H_{n,m}(Pₖ)(x) = √2ⁿ Hₙ(Pₖ)(√2 x)`, `Hₙ = (x − ∂ₓ)ⁿ` the Clifford–Hermite polynomials
of [DSS92]. -/
theorem realize_cliffordHermiteTwo_eq {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousCliffordSubmodule m k) (s : ℕ) (x : EuclideanPoint m) :
    (√2 ^ k) • cliffordPolynomialRealize m (cliffordHermiteTwo s M) x =
      (√2 ^ s) • cliffordPolynomialRealize m (cliffordHermite s M) (√2 • x) := by
  have hk : (√2 ^ k : ℝ) ≠ 0 := pow_ne_zero _ sqrt_two_pos.ne'
  suffices h : ∀ s, cliffordPolynomialRealize m (cliffordHermiteTwo s M) =
      fun x => ((√2 ^ k)⁻¹ * √2 ^ s) • cliffordPolynomialRealize m (cliffordHermite s M) (√2 • x) by
    rw [h s, smul_smul, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  intro s
  induction s with
  | zero =>
    funext x
    rw [cliffordHermiteTwo_zero, cliffordHermite_zero,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hM, pow_zero, mul_one, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  | succ s ih =>
    funext x
    set c : ℝ := (√2 ^ k)⁻¹ * √2 ^ s
    have hD : cliffordPolynomialRealize m (polynomialDirac (cliffordHermiteTwo s M)) x =
        (c * √2) • cliffordPolynomialRealize m (polynomialDirac (cliffordHermite s M)) (√2 • x) := by
      rw [← smoothDirac_cliffordPolynomialRealize, ih,
        ← smoothDirac_cliffordPolynomialRealize]
      have hd := (cliffordPolynomialRealize_smooth (cliffordHermite s M)).differentiable
        (by simp) (0 + √2 • x)
      have h1 := smoothDirac_comp_affine_apply
        (f := cliffordPolynomialRealize m (cliffordHermite s M)) (x := x) 0 √2 hd
      simp only [zero_add] at h1
      have h2 : smoothDirac (fun y => c • cliffordPolynomialRealize m (cliffordHermite s M) (√2 • y)) x =
          c • smoothDirac (fun y => cliffordPolynomialRealize m (cliffordHermite s M) (√2 • y)) x := by
        have hd' : DifferentiableAt ℝ (cliffordCoordinates
            fun y => cliffordPolynomialRealize m (cliffordHermite s M) (√2 • y)) x := by
          have := (cliffordPolynomialRealize_smooth (cliffordHermite s M)).differentiable (by simp)
          exact (this (√2 • x)).comp x (differentiableAt_id.const_smul √2)
        exact smoothDirac_const_smul_apply hd' c
      rw [h2, h1, smul_smul]
    rw [cliffordHermiteTwo_succ, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
      cliffordPolynomialRealize_polynomialPosition, smoothPosition, ih, hD, cliffordHermite_succ,
      map_sub, Pi.sub_apply, cliffordPolynomialRealize_polynomialPosition, smoothPosition,
      pow_succ, map_smul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul, smul_smul]
    congr 2
    · linear_combination (-((√2 ^ k)⁻¹ * √2 ^ s)) * sqrt_two_mul_self
    · ring

/-- **[DBPS14, (2)], even polynomials**: `H_{2n,m}(Pₖ) = 2^{2n} n! L_n^{(k+m/2−1)}(|x|²) Pₖ`. -/
theorem realize_cliffordHermiteTwo_two_mul {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermiteTwo (2 * n) M) x =
      (2 ^ (2 * n) * n.factorial * (generalizedLaguerre (k + m / 2 - 1) n).eval
        (euclideanNormSq x)) • cliffordPolynomialRealize m M x := by
  have hMh := ((mem_homogeneousMonogenicSubmodule M).1 hM).1
  have hk : (√2 ^ k : ℝ) ≠ 0 := pow_ne_zero _ sqrt_two_pos.ne'
  have h := realize_cliffordHermiteTwo_eq hMh (2 * n) x
  rw [cliffordPolynomialRealize_cliffordHermite_two_mul hM,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hMh, euclideanNormSq_smul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    smul_smul, smul_smul] at h
  have e2 : √2 ^ (2 * n) = (2 : ℝ) ^ n := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
  rw [← smul_right_injective _ hk |>.eq_iff, h, smul_smul]
  congr 1
  rw [e2, two_mul, pow_add]
  ring

/-- **[DBPS14, (2)], odd polynomials**: `H_{2n+1,m}(Pₖ) = 2^{2n+1} n! x L_n^{(k+m/2)}(|x|²) Pₖ`. -/
theorem realize_cliffordHermiteTwo_two_mul_add_one {k : ℕ} {M : CliffordPolynomial m}
    (hM : M ∈ homogeneousMonogenicSubmodule m k) (n : ℕ) (x : EuclideanPoint m) :
    cliffordPolynomialRealize m (cliffordHermiteTwo (2 * n + 1) M) x =
      (2 ^ (2 * n + 1) * n.factorial * (generalizedLaguerre (k + m / 2) n).eval
        (euclideanNormSq x)) • (ιₘ x * cliffordPolynomialRealize m M x) := by
  have hMh := ((mem_homogeneousMonogenicSubmodule M).1 hM).1
  have hk : (√2 ^ k : ℝ) ≠ 0 := pow_ne_zero _ sqrt_two_pos.ne'
  have h := realize_cliffordHermiteTwo_eq hMh (2 * n + 1) x
  rw [cliffordPolynomialRealize_cliffordHermite_two_mul_add_one hM,
    cliffordPolynomialRealize_smul_of_mem_homogeneous hMh, euclideanNormSq_smul,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0),
    map_smul, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul] at h
  have e3 : √2 ^ (2 * n + 1) * √2 = (2 : ℝ) ^ (n + 1) := by
    rw [pow_succ, mul_assoc, sqrt_two_mul_self, pow_mul, Real.sq_sqrt (by norm_num), pow_succ]
  rw [← smul_right_injective _ hk |>.eq_iff, h, smul_smul]
  congr 1
  linear_combination (2 ^ n * (n.factorial : ℝ) * (generalizedLaguerre (k + m / 2) n).eval
    (euclideanNormSq x) * √2 ^ k) * e3

/-! ## The CK extension of `exp(−|x|²) Pₖ` -/

/-- **The CK extension of `exp(−|x|²) Pₖ`** on `ℝ^{m+1}`: `√2^{−k} CK[exp(−|x|²/2) Pₖ](√2 x)`
(`hermiteGeneratingSeries`, [DSS92, III.2.5]). -/
def ckGaussianSquareExtension (m k : ℕ) (P : CliffordPolynomial m) :
    ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m :=
  fun p => (√2 ^ k)⁻¹ • hermiteGeneratingSeries m k 0 P (√2 • p)

/-- The CK extension of `exp(−|x|²) Pₖ` is monogenic on `ℝ^{m+1}`, `m ≥ 1`. -/
theorem smoothCKMonogenicOnNhd_ckGaussianSquareExtension (hm : 1 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (ckGaussianSquareExtension m k P) univ := by
  have h := (smoothCKMonogenicOnNhd_hermiteGeneratingSeries hm hP 0).comp_smul √2
  rw [preimage_univ] at h
  exact h.const_smul isOpen_univ (√2 ^ k)⁻¹

/-- `CK[exp(−|x|²) Pₖ](0, x) = exp(−|x|²) Pₖ(x)`. -/
theorem ckGaussianSquareExtension_zero_fst (hm : 1 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (x : EuclideanPoint m) :
    ckGaussianSquareExtension m k P (0, x) =
      Real.exp (-euclideanNormSq x) • cliffordPolynomialRealize m P x := by
  have hMh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hk : (√2 ^ k : ℝ) ≠ 0 := pow_ne_zero _ sqrt_two_pos.ne'
  rw [ckGaussianSquareExtension, Prod.smul_mk, smul_zero,
    hermiteGeneratingSeries_zero_zero_fst hm hP, cliffordPolynomialRealize_smul_of_mem_homogeneous hMh,
    smul_smul, smul_smul, gaussian, euclideanNormSq_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  field_simp

/-- **The CK extension** of `exp(−|x|²) Pₖ` on the `x₀`-normal neighbourhood `ℝ^{m+1}` of `ℝᵐ`. -/
theorem isNormalCKExtension_ckGaussianSquareExtension (hm : 1 ≤ m) {k : ℕ}
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    IsNormalCKExtension (ckGaussianSquareExtension m k P)
      (fun x => Real.exp (-euclideanNormSq x) • cliffordPolynomialRealize m P x) univ univ :=
  ⟨by simpa using isX0NormalNhd_univ_prod (m := m) isOpen_univ,
    smoothCKMonogenicOnNhd_ckGaussianSquareExtension hm hP,
    fun x _ => ckGaussianSquareExtension_zero_fst hm hP x⟩

/-- **[DBPS14, (4)]**: `CK[exp(−|x|²) Pₖ](x₀, x) = exp(−|x|²) ∑ₙ x₀ⁿ/n! H_{n,m}(Pₖ)(x)`, the series
converging at every point, `m ≥ 1`. -/
theorem hasSum_ckGaussianSquareExtension (hm : 1 ≤ m) {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (p : ℝ × EuclideanPoint m) :
    HasSum (fun n => (p.1 ^ n / n.factorial) • 𝔈 (Real.exp (-euclideanNormSq p.2) •
        cliffordPolynomialRealize m (cliffordHermiteTwo n P) p.2))
      (𝔈 (ckGaussianSquareExtension m k P p)) := by
  have hMh := ((mem_homogeneousMonogenicSubmodule P).1 hP).1
  have hk : (√2 ^ k : ℝ) ≠ 0 := pow_ne_zero _ sqrt_two_pos.ne'
  have h := (hasSum_hermiteGenerating hm hP (√2 • p)).const_smul (√2 ^ k)⁻¹
  rw [ckGaussianSquareExtension, map_smul]
  refine h.congr_fun fun n => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have e := realize_cliffordHermiteTwo_eq hMh n p.2
  have e' : cliffordPolynomialRealize m (cliffordHermite n P) (√2 • p.2) =
      ((√2 ^ n)⁻¹ * √2 ^ k) • cliffordPolynomialRealize m (cliffordHermiteTwo n P) p.2 := by
    rw [← smul_smul, e, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ sqrt_two_pos.ne'), one_smul]
  rw [e']
  simp only [map_smul, smul_smul]
  congr 1
  rw [gaussian, euclideanNormSq_smul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mul_pow]
  field_simp

end CliffordAnalysis
