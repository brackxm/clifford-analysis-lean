/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.DiracEigenSzego
public import CliffordAnalysis.Spherical.SphericalDiracSpectrum
public import ClassicalAnalysis.Operator.DiagonalOperatorLimit

/-!
# The Sobolev–Hardy modules `W_n^λ(B_m(1))`

[BVAbv, §3, pp. 6–7], for real `λ` (written `μ`) and `m = n + 1 ≥ 2`, the Sobolev order written
`p` (the paper's `n`): the eigenfunctions `∂ₓ g = λ g` in the unit ball with
`lim_{r→1} ‖((m − 1)/2 − Γ)^p g_r‖_{L²} < ∞` (`IsDiracEigenSobolevHardy`, Definition 3.1).

`Γ` is the self-adjoint spherical Dirac operator on `L²(S^{m−1}; ℝ_m)`, the diagonal operator with
eigenvalue `−k` on `M_k` and `k + m − 1` on `ω M_k` (`Spherical/SphericalDiracL2.lean`), which
on traces of smooth functions is `Γ` (`mem_graph_sphereAngularL2_of_cliffordSmooth`); so
`A = ((m − 1)/2 − Γ)^p` (`sobolevHardyOp`, through `sphereAngularPolyL2`) is diagonal with
`c_k^p` on `M_k` and `(−c_k)^p` on `ω M_k`, `c_k = k + (m − 1)/2` (`sobolevHardyWeight`), and its
domain is `∑_k c_k^{2p} (‖P(k) F‖² + ‖Q(k) F‖²) < ∞` (`mem_sobolevHardyDomain_iff`).

## Main results

* `hardySlice_mem_sobolevHardyDomain` — the traces `g_r`, `0 < r < 1`, of every `C¹`
  eigenfunction lie in the domain of `A`: on `|x| = r` the energy of the `k`-th mode is
  `(u_k(r)² + v_k(r)²) ‖P_k‖²`, and `u_k(r)² + v_k(r)² ≤ C (r/s)^{2k} (u_k(s)² + v_k(s)²)` for
  `k` large (`exists_eigenRadial_bound`).
* `isDiracEigenSobolevHardy_iff` — **`g ∈ W_p` iff `g ∈ H²_λ` and its boundary value `G` lies in
  the domain of `A`**; then `A g_r → A G` in `L²` (`IsDiracEigenSobolevHardy.tendsto`): the
  energies of the modes `k ≥ (2 + |λ|)²` grow to their limits (`monotoneOn_modeEnergy`), which
  dominates the convergence over the modes (`tendsto_diagonalApply_of_dominated`).
* `diracEigenSobolevNorm`, `diracEigenSobolevNorm_eq`, `hasSum_sq_diracEigenSobolevNorm` — the
  norm `‖g‖_{W_p} = lim_r ‖A g_r‖ = ‖A G‖` (in the Clifford norm of `ℝ_m`, as `diracEigenHardyNorm`),
  and `‖g‖²_{W_p} = 2^m ∑_k c_k^{2p} D_k ‖P_k‖²` in the coefficients `P_k` of the Bessel expansion,
  `D_k = u_k(1)² + v_k(1)²`.

The paper's own statements: `Literature/BrackxVanAcker1993BoundaryValues.lean`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Polynomial
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## The operator `((m − 1)/2 − Γ)^p` -/

/-- The polynomial `((m − 1)/2 − X)^p`, `m = n + 1`. -/
def sobolevHardyPoly (n p : ℕ) : ℝ[X] := (C ((n : ℝ) / 2) - X) ^ p

/-- **`((m − 1)/2 − Γ)^p`** on `L²(S^{m−1}; ℝ_m)`, `m = n + 1`, `Γ` the spherical Dirac operator
(`sphereAngularPolyL2`). -/
def sobolevHardyOp (n p : ℕ) : CliffordSphereL2 (n + 1) →ₗ.[ℝ] CliffordSphereL2 (n + 1) :=
  sphereAngularPolyL2 (n + 1) (sobolevHardyPoly n p)

/-- The eigenvalues of `((m − 1)/2 − Γ)^p` on the pieces `M_k`, `ω M_k`. -/
def sobolevHardyEigen (n p : ℕ) (i : ℕ ⊕ ℕ) : ℝ :=
  (sobolevHardyPoly n p).eval (sphericalDiracEigenvalue (n + 1) i)

/-- `c_k = k + (m − 1)/2`, `m = n + 1`. -/
def sobolevHardyWeight (n k : ℕ) : ℝ := k + (n : ℝ) / 2

theorem sobolevHardyWeight_pos (hn : 1 ≤ n) (k : ℕ) : 0 < sobolevHardyWeight n k := by
  unfold sobolevHardyWeight
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

theorem half_le_sobolevHardyWeight (k : ℕ) : (n : ℝ) / 2 ≤ sobolevHardyWeight n k := by
  unfold sobolevHardyWeight
  linarith [Nat.cast_nonneg (α := ℝ) k]

/-- `((m − 1)/2 − Γ)^p = c_k^p` on `M_k`. -/
theorem sobolevHardyEigen_inl (p k : ℕ) :
    sobolevHardyEigen n p (.inl k) = sobolevHardyWeight n k ^ p := by
  simp only [sobolevHardyEigen, sobolevHardyPoly, sphericalDiracEigenvalue, sobolevHardyWeight,
    eval_pow, eval_sub, eval_C, eval_X]
  ring

/-- `((m − 1)/2 − Γ)^p = (−c_k)^p` on `ω M_k`. -/
theorem sobolevHardyEigen_inr (p k : ℕ) :
    sobolevHardyEigen n p (.inr k) = (-sobolevHardyWeight n k) ^ p := by
  simp only [sobolevHardyEigen, sobolevHardyPoly, sphericalDiracEigenvalue, sobolevHardyWeight,
    eval_pow, eval_sub, eval_C, eval_X]
  push_cast
  ring

theorem sobolevHardyEigen_inl_sq (p k : ℕ) :
    sobolevHardyEigen n p (.inl k) ^ 2 = sobolevHardyWeight n k ^ (2 * p) := by
  rw [sobolevHardyEigen_inl, ← pow_mul, mul_comm]

theorem sobolevHardyEigen_inr_sq (p k : ℕ) :
    sobolevHardyEigen n p (.inr k) ^ 2 = sobolevHardyWeight n k ^ (2 * p) := by
  rw [sobolevHardyEigen_inr, ← pow_mul, mul_comm p 2, pow_mul, neg_sq, ← pow_mul]

/-- `((m − 1)/2 − Γ)^p F` on the domain, `0` off it. -/
def sobolevHardyApply (n p : ℕ) (F : CliffordSphereL2 (n + 1)) : CliffordSphereL2 (n + 1) :=
  diagonalApply sphericalDiracPiece_isHilbertSum (sobolevHardyEigen n p) F

/-- The domain of `((m − 1)/2 − Γ)^p`. -/
abbrev sobolevHardyDomain (n p : ℕ) : Submodule ℝ (CliffordSphereL2 (n + 1)) :=
  diagonalDomain (sphericalDiracPiece (n + 1)) (sobolevHardyEigen n p)

theorem sobolevHardyOp_domain (p : ℕ) : (sobolevHardyOp n p).domain = sobolevHardyDomain n p :=
  rfl

theorem sobolevHardyApply_of_mem {p : ℕ} {F : CliffordSphereL2 (n + 1)}
    (h : F ∈ (sobolevHardyOp n p).domain) : sobolevHardyApply n p F = sobolevHardyOp n p ⟨F, h⟩ :=
  diagonalApply_of_mem _ _ h

theorem starProjection_sphericalDiracPiece_inl {N : ℕ} (k : ℕ) :
    (sphericalDiracPiece N (.inl k)).starProjection = sphericalMonogenicProjection N k :=
  rfl

theorem starProjection_sphericalDiracPiece_inr {N : ℕ} (k : ℕ) :
    (sphericalDiracPiece N (.inr k)).starProjection = sphericalMonogenicPositionProjection N k :=
  rfl

/-- **The domain of `((m − 1)/2 − Γ)^p`**: `∑_k c_k^{2p} (‖P(k) F‖² + ‖Q(k) F‖²) < ∞`. -/
theorem mem_sobolevHardyDomain_iff (p : ℕ) (F : CliffordSphereL2 (n + 1)) :
    F ∈ sobolevHardyDomain n p ↔ Summable fun k => sobolevHardyWeight n k ^ (2 * p) *
      (‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2) := by
  set g : ℕ ⊕ ℕ → ℝ := fun i =>
    ‖sobolevHardyEigen n p i • (sphericalDiracPiece (n + 1) i).starProjection F‖ ^ 2 with hg
  have hl : ∀ k, g (.inl k) = sobolevHardyWeight n k ^ (2 * p) *
      ‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 := fun k => by
    simp only [hg]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sobolevHardyEigen_inl_sq]
    rfl
  have hr : ∀ k, g (.inr k) = sobolevHardyWeight n k ^ (2 * p) *
      ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2 := fun k => by
    simp only [hg]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sobolevHardyEigen_inr_sq]
    rfl
  have hw : ∀ k, 0 ≤ sobolevHardyWeight n k ^ (2 * p) := fun k => by
    rw [pow_mul]; positivity
  change Summable g ↔ _
  constructor
  · intro h
    have h1 := h.comp_injective Sum.inl_injective
    have h2 := h.comp_injective Sum.inr_injective
    refine (h1.add h2).congr fun k => ?_
    simp only [Function.comp_apply, hl, hr]
    ring
  · intro h
    refine Summable.sum g ?_ ?_
    · refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) h
      simp only [Function.comp_apply, hl]
      nlinarith [hw k, sq_nonneg ‖sphericalMonogenicPositionProjection (n + 1) k F‖]
    · refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => ?_) h
      simp only [Function.comp_apply, hr]
      nlinarith [hw k, sq_nonneg ‖sphericalMonogenicProjection (n + 1) k F‖]

/-- `P(k) A F = c_k^p P(k) F` and `Q(k) A F = (−c_k)^p Q(k) F` on the domain. -/
theorem projection_sobolevHardyApply {p : ℕ} {F : CliffordSphereL2 (n + 1)}
    (hF : F ∈ sobolevHardyDomain n p) (k : ℕ) :
    sphericalMonogenicProjection (n + 1) k (sobolevHardyApply n p F) =
        sobolevHardyWeight n k ^ p • sphericalMonogenicProjection (n + 1) k F ∧
      sphericalMonogenicPositionProjection (n + 1) k (sobolevHardyApply n p F) =
        (-sobolevHardyWeight n k) ^ p • sphericalMonogenicPositionProjection (n + 1) k F := by
  rw [sobolevHardyApply, diagonalApply_of_mem _ _ hF]
  have h1 := starProjection_diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (sobolevHardyEigen n p) ⟨F, hF⟩ (.inl k)
  have h2 := starProjection_diagonalOperator sphericalDiracPiece_isHilbertSum.OrthogonalFamily
    (sobolevHardyEigen n p) ⟨F, hF⟩ (.inr k)
  rw [sobolevHardyEigen_inl] at h1
  rw [sobolevHardyEigen_inr] at h2
  exact ⟨h1, h2⟩

/-- **`‖A F‖² = ∑_k c_k^{2p} (‖P(k) F‖² + ‖Q(k) F‖²)`** on the domain. -/
theorem hasSum_norm_sq_sobolevHardyApply {p : ℕ} {F : CliffordSphereL2 (n + 1)}
    (hF : F ∈ sobolevHardyDomain n p) :
    HasSum (fun k => sobolevHardyWeight n k ^ (2 * p) *
      (‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2)) (‖sobolevHardyApply n p F‖ ^ 2) := by
  refine (hasSum_norm_sq_sphericalMonogenicProjection_add (sobolevHardyApply n p F)).congr_fun
    fun k => ?_
  obtain ⟨h1, h2⟩ := projection_sobolevHardyApply hF k
  rw [h1, h2, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, ← pow_mul, ← pow_mul, neg_pow, (Even.neg_one_pow ⟨p, by ring⟩ : (-1 : ℝ) ^ (p * 2) = 1),
    one_mul, mul_comm p 2]
  ring

/-- `((m − 1)/2)^p ‖F‖ ≤ ‖A F‖`: every `c_k ≥ (m − 1)/2`. -/
theorem norm_le_sobolevHardyApply {p : ℕ} {F : CliffordSphereL2 (n + 1)}
    (hF : F ∈ sobolevHardyDomain n p) :
    ((n : ℝ) / 2) ^ p * ‖F‖ ≤ ‖sobolevHardyApply n p F‖ := by
  have h0 : (0 : ℝ) ≤ (n : ℝ) / 2 := by positivity
  have hle : (((n : ℝ) / 2) ^ p * ‖F‖) ^ 2 ≤ ‖sobolevHardyApply n p F‖ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm p 2]
    refine hasSum_le (fun k => ?_) ((hasSum_norm_sq_sphericalMonogenicProjection_add F).mul_left _)
      (hasSum_norm_sq_sobolevHardyApply hF)
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact pow_le_pow_left₀ h0 (half_le_sobolevHardyWeight k) _
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hle

/-- `‖A F‖ ≤ ‖A G‖` when every mode of `F` is dominated by that of `G`. -/
theorem mem_sobolevHardyDomain_of_le {p : ℕ} {F G : CliffordSphereL2 (n + 1)}
    (hG : G ∈ sobolevHardyDomain n p) {C : ℝ}
    (hle : ∀ k, ‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2 ≤
      C * (‖sphericalMonogenicProjection (n + 1) k G‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k G‖ ^ 2)) :
    F ∈ sobolevHardyDomain n p := by
  rw [mem_sobolevHardyDomain_iff] at hG ⊢
  refine Summable.of_nonneg_of_le (fun k => by rw [pow_mul]; positivity) (fun k => ?_)
    (hG.mul_left C)
  have hw : 0 ≤ sobolevHardyWeight n k ^ (2 * p) := by rw [pow_mul]; positivity
  calc sobolevHardyWeight n k ^ (2 * p) * (‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2)
      ≤ sobolevHardyWeight n k ^ (2 * p) * (C * (‖sphericalMonogenicProjection (n + 1) k G‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k G‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hle k) hw
    _ = _ := by ring

/-! ## The traces of eigenfunctions lie in the domain -/

/-- **The radial factors decay like `r^k`**: for `k` large, `0 ≤ r ≤ 1`, `0 < s ≤ 1`,
`u_k(r)² + v_k(r)² ≤ 4 (9/4 + λ²) ((r/s)²)^k (u_k(s)² + v_k(s)²)`
(`exists_eigenRadial_bound`: `Γ(ν_k + 1) α_k ∈ [1/2, 3/2]`, `Γ(ν_k + 1) |β_k| ≤ |λ|`). -/
theorem exists_modeRadial_ratio_bound (n : ℕ) (μ : ℝ) : ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ r s : ℝ,
    0 ≤ r → r ≤ 1 → 0 < s → s ≤ 1 →
    modeRadialU n μ k r ^ 2 + modeRadialV n μ k r ^ 2 ≤
      4 * (9 / 4 + μ ^ 2) * ((r / s) ^ 2) ^ k *
        (modeRadialU n μ k s ^ 2 + modeRadialV n μ k s ^ 2) := by
  obtain ⟨k₀, hk₀⟩ := exists_eigenRadial_bound n μ
  refine ⟨k₀, fun k hk r s hr0 hr1 hs0 hs1 => ?_⟩
  obtain ⟨-, ha, hb⟩ := hk₀ k hk (r ^ 2) ⟨by positivity, by nlinarith⟩
  obtain ⟨ha', -, -⟩ := hk₀ k hk (s ^ 2) ⟨by positivity, by nlinarith⟩
  set G := Real.Gamma (besselOrder n k + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])
  set a := eigenRadialA n μ k (r ^ 2)
  set b := eigenRadialB n μ k (r ^ 2)
  set a' := eigenRadialA n μ k (s ^ 2)
  set R := r ^ k
  set S := s ^ k
  have hS : 0 < S := pow_pos hs0 k
  have hR0 : 0 ≤ R := pow_nonneg hr0 k
  have hRS : ((r / s) ^ 2) ^ k = (R / S) ^ 2 := by
    simp only [R, S]
    rw [← pow_mul, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm k 2]
  have hu : modeRadialU n μ k r = R * a := rfl
  have hv : modeRadialV n μ k r = -(R * r * b) := by simp only [modeRadialV, R, b, pow_succ]
  have hus : modeRadialU n μ k s = S * a' := rfl
  have h1 : (G * a) ^ 2 ≤ 9 / 4 := by
    have : |G * a| ≤ 3 / 2 := by rw [abs_mul, abs_of_pos hG]; exact ha
    nlinarith [abs_nonneg (G * a), sq_abs (G * a)]
  have h2 : (G * b) ^ 2 ≤ μ ^ 2 := by
    have : |G * b| ≤ |μ| := by rw [abs_mul, abs_of_pos hG]; exact hb
    nlinarith [abs_nonneg (G * b), sq_abs (G * b), sq_abs μ]
  have h3 : 1 / 4 ≤ (G * a') ^ 2 := by nlinarith
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hL : G ^ 2 * (modeRadialU n μ k r ^ 2 + modeRadialV n μ k r ^ 2) ≤
      R ^ 2 * (9 / 4 + μ ^ 2) := by
    rw [hu, hv]
    have e : G ^ 2 * ((R * a) ^ 2 + (-(R * r * b)) ^ 2) =
        R ^ 2 * ((G * a) ^ 2 + r ^ 2 * (G * b) ^ 2) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    nlinarith [sq_nonneg (G * b)]
  have hRgt : R ^ 2 * (9 / 4 + μ ^ 2) ≤ G ^ 2 * (4 * (9 / 4 + μ ^ 2) * (R / S) ^ 2 *
      (modeRadialU n μ k s ^ 2 + modeRadialV n μ k s ^ 2)) := by
    rw [hus]
    have e : G ^ 2 * (4 * (9 / 4 + μ ^ 2) * (R / S) ^ 2 * ((S * a') ^ 2 +
        modeRadialV n μ k s ^ 2)) = 4 * (9 / 4 + μ ^ 2) * R ^ 2 * ((G * a') ^ 2 +
          G ^ 2 * modeRadialV n μ k s ^ 2 / S ^ 2) := by
      field_simp
    rw [e]
    have h4 : 0 ≤ G ^ 2 * modeRadialV n μ k s ^ 2 / S ^ 2 := by positivity
    have h5 : 0 ≤ (9 / 4 + μ ^ 2) * R ^ 2 := by positivity
    nlinarith
  rw [hRS]
  exact le_of_mul_le_mul_left (hL.trans hRgt) (pow_pos hG 2)

/-- On `|x| = R` the energy of the `k`-th mode is `(u_k(R)² + v_k(R)²) ‖P_k‖²`. -/
theorem modeEnergy_eq_of_projection {μ : ℝ} {F : CliffordSphereL2 (n + 1)} {k : ℕ} {R : ℝ}
    {Pk : CliffordPolynomial (n + 1)}
    (h1 : sphericalMonogenicProjection (n + 1) k F =
      modeRadialU n μ k R • sphereRestrictL2 (n + 1) Pk)
    (h2 : sphericalMonogenicPositionProjection (n + 1) k F =
      modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition Pk)) :
    ‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2 =
      (modeRadialU n μ k R ^ 2 + modeRadialV n μ k R ^ 2) * ‖sphereRestrictL2 (n + 1) Pk‖ ^ 2 := by
  rw [h1, h2, norm_smul, norm_smul, norm_sphereRestrictL2_polynomialPosition, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- `c_k ≤ (1 + (m − 1)/2)(k + 1)`. -/
theorem sobolevHardyWeight_le (k : ℕ) :
    sobolevHardyWeight n k ≤ (1 + (n : ℝ) / 2) * ((k : ℝ) + 1) := by
  unfold sobolevHardyWeight
  have : (0 : ℝ) ≤ k * (n / 2) := by positivity
  nlinarith

/-- **The traces of an eigenfunction lie in the domain of `((m − 1)/2 − Γ)^p`**, `m = n + 1 ≥ 2`,
`0 < r < 1`: with `s = (1 + r)/2`, the energy of the `k`-th mode on `|x| = r` is at most
`C ((r/s)²)^k` times that on `|x| = s`, which is at most `‖g_s‖²`, and
`∑_k c_k^{2p} ((r/s)²)^k < ∞`. -/
theorem hardySlice_mem_sobolevHardyDomain (hn : 1 ≤ n) (p : ℕ) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1}) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) : hardySlice f r ∈ sobolevHardyDomain n p := by
  obtain ⟨P, -, hproj, -⟩ := exists_diracEigenMode_expansion hn hf hD
  obtain ⟨k₀, hk₀⟩ := exists_modeRadial_ratio_bound n μ
  set s := (1 + r) / 2 with hs
  have hs0 : 0 < s := by rw [hs]; linarith [hr.1]
  have hs1 : s < 1 := by rw [hs]; linarith [hr.2]
  have hrs : r < s := by rw [hs]; linarith [hr.2]
  set ρ := (r / s) ^ 2 with hρ
  have hρ0 : 0 ≤ ρ := sq_nonneg _
  have hρ1 : ρ < 1 := by
    rw [hρ]
    have h0 : 0 ≤ r / s := div_nonneg hr.1.le hs0.le
    have h1 : r / s < 1 := (div_lt_one hs0).2 hrs
    nlinarith
  set E : ℝ → ℕ → ℝ := fun R k => ‖sphericalMonogenicProjection (n + 1) k (hardySlice f R)‖ ^ 2 +
    ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R)‖ ^ 2 with hE
  have hEeq : ∀ R ∈ Ioo (0 : ℝ) 1, ∀ k, E R k = (modeRadialU n μ k R ^ 2 +
      modeRadialV n μ k R ^ 2) * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2 := fun R hR k =>
    modeEnergy_eq_of_projection (hproj k R hR).1 (hproj k R hR).2
  have hEs : ∀ k, E s k ≤ ‖hardySlice f s‖ ^ 2 := fun k =>
    le_hasSum (hasSum_norm_sq_sphericalMonogenicProjection_add (hardySlice f s)) k
      fun j _ => by positivity
  set B := 4 * (9 / 4 + μ ^ 2) * (1 + (n : ℝ) / 2) ^ (2 * p) * ‖hardySlice f s‖ ^ 2
  rw [mem_sobolevHardyDomain_iff]
  refine Summable.of_norm_bounded_eventually
    ((summable_succ_pow_mul_pow (2 * p) hρ0 hρ1).mul_left B) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop k₀] with k hk
  have hw0 : 0 ≤ sobolevHardyWeight n k :=
    (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2).trans (half_le_sobolevHardyWeight k)
  have hwk : sobolevHardyWeight n k ^ (2 * p) ≤
      (1 + (n : ℝ) / 2) ^ (2 * p) * ((k : ℝ) + 1) ^ (2 * p) := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hw0 (sobolevHardyWeight_le k) _
  have hratio := hk₀ k hk r s hr.1.le hr.2.le hs0 hs1.le
  have hEr : E r k ≤ 4 * (9 / 4 + μ ^ 2) * ρ ^ k * E s k := by
    rw [hEeq r hr k, hEeq s ⟨hs0, hs1⟩ k]
    have := mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖sphereRestrictL2 (n + 1) (P k)‖)
    linarith
  have hE0 : 0 ≤ E r k := by positivity
  rw [Real.norm_of_nonneg (by positivity)]
  have hc : 0 ≤ 4 * (9 / 4 + μ ^ 2) * ρ ^ k := by positivity
  calc sobolevHardyWeight n k ^ (2 * p) * E r k
      ≤ ((1 + (n : ℝ) / 2) ^ (2 * p) * ((k : ℝ) + 1) ^ (2 * p)) *
          (4 * (9 / 4 + μ ^ 2) * ρ ^ k * ‖hardySlice f s‖ ^ 2) :=
        mul_le_mul hwk (hEr.trans (mul_le_mul_of_nonneg_left (hEs k) hc)) hE0 (by positivity)
    _ = B * (((k : ℝ) + 1) ^ (2 * p) * ρ ^ k) := by ring

/-- **The modes of `k ≥ (2 + |λ|)²` grow to their limits**: for `D f = λ f` in the ball with
`f(r ·) → F` in `L²`, `‖P(k) f_r‖² + ‖Q(k) f_r‖² ≤ ‖P(k) F‖² + ‖Q(k) F‖²` on `[0, 1)`. -/
theorem modeEnergy_hardySlice_le {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : CliffordContDiffOn 1 f {x | euclideanNormSq x < 1})
    (hD : EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1})
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) {k : ℕ}
    (hk : (2 + |μ|) ^ 2 ≤ k) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2 ≤
      ‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2 := by
  have hlim : Tendsto (fun r => ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
      ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2) (𝓝[<] 1)
      (𝓝 (‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2)) :=
    ((((sphericalMonogenicProjection (n + 1) k).continuous.tendsto F).comp hF).norm.pow 2).add
      ((((sphericalMonogenicPositionProjection (n + 1) k).continuous.tendsto F).comp hF).norm.pow 2)
  have hmono := monotoneOn_modeEnergy hf hD hk
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2] with r' hr'
  exact hmono hr ⟨hr.1.trans hr'.1.le, hr'.2⟩ hr'.1.le

/-- Traces bounded near `1` are bounded on `[0, 1)`: before, by the supremum of `f` on a closed
ball. -/
theorem exists_bound_hardySlice_of_eventually
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1}) {M : ℝ}
    (hM : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖hardySlice f r‖ ≤ M) :
    ∃ C, ∀ r ∈ Ico (0 : ℝ) 1, ‖hardySlice f r‖ ≤ C := by
  obtain ⟨r1, hr1, hr1'⟩ : ∃ r1 ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r1 1, ‖hardySlice f r‖ ≤ M := by
    obtain ⟨l, hl, hlI⟩ :=
      (mem_nhdsLT_iff_exists_Ioo_subset' (show (0 : ℝ) < 1 from one_pos)).1 hM
    exact ⟨max l (1 / 2), ⟨by positivity, max_lt hl (by norm_num)⟩,
      fun r hr => hlI ⟨(le_max_left _ _).trans_lt hr.1, hr.2⟩⟩
  obtain ⟨K, hK⟩ := (isCompact_euclideanClosedBall (0 : EuclideanPoint (n + 1)) r1).exists_bound_of_continuousOn
    (hfc.mono fun x hx => euclideanNormSq_lt_one_of_le hr1.2 (by simpa [euclideanClosedBall] using hx))
  refine ⟨max M (‖sphereContinuousL2 (n + 1)‖ * max K 0), fun r hr => ?_⟩
  have hc := continuous_trace_of_continuousOn hfc hr.1 hr.2
  by_cases hrr : r ≤ r1
  · refine le_max_of_le_right ?_
    rw [hardySlice_of_continuous hc]
    refine norm_sphereDataL2_le hc (le_max_right _ _) fun u => (hK _ ?_).trans (le_max_left _ _)
    show euclideanNorm (r • 𝔢 u - 0) ≤ r1
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hr.1]
    exact hrr
  · exact le_max_of_le_left (hr1' r ⟨not_le.1 hrr, hr.2⟩)

/-! ## Definition 3.1 -/

/-- `((m − 1)/2 − Γ)^p g_r`, the operator of `sobolevHardyOp` applied to the trace
`g_r = g(r ·)` (`hardySlice`); the traces of eigenfunctions are in its domain for `0 < r < 1`
(`hardySlice_mem_sobolevHardyDomain`). -/
def diracEigenSobolevSlice (p : ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (r : ℝ) : CliffordSphereL2 (n + 1) :=
  sobolevHardyApply n p (hardySlice f r)

/-- **`W_p^λ(B_m(1))`** [BVAbv, Definition 3.1], `m = n + 1`: `g` is `C¹` in the unit ball,
`∂ₓ g = λ g` there, and `lim_{r→1} ‖((m − 1)/2 − Γ)^p g_r‖_{L²}` exists. -/
def IsDiracEigenSobolevHardy (p : ℕ) (μ : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) : Prop :=
  ContDiffOn ℝ 1 (fun x => 𝔈 (f x)) {x | euclideanNormSq x < 1} ∧
    EqOn (smoothDirac f) (fun x => μ • f x) {x | euclideanNormSq x < 1} ∧
    ∃ L, Tendsto (fun r => ‖diracEigenSobolevSlice p f r‖) (𝓝[<] 1) (𝓝 L)

/-- **`A g_r → A G` for `g ∈ H²_λ` with boundary value `G` in the domain**: dominated convergence
over the pieces `M_k`, `ω M_k`, with `‖P(k) g_r‖² ≤ ‖g_r‖² ≤ C²` for `k < (2 + |λ|)²` and
`‖P(k) g_r‖² + ‖Q(k) g_r‖² ≤ ‖P(k) G‖² + ‖Q(k) G‖²` after (`modeEnergy_hardySlice_le`). -/
theorem IsDiracEigenHardy.tendsto_diracEigenSobolevSlice {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f)
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F))
    (hFd : F ∈ sobolevHardyDomain n p) :
    Tendsto (diracEigenSobolevSlice p f) (𝓝[<] 1) (𝓝 (sobolevHardyApply n p F)) := by
  classical
  obtain ⟨C, hC⟩ := hf.exists_bound
  set k0 := ⌈(2 + |μ|) ^ 2⌉₊
  set w : ℕ → ℝ := fun k => sobolevHardyWeight n k ^ (2 * p)
  have hw0 : ∀ k, 0 ≤ w k := fun k => by simp only [w]; rw [pow_mul]; positivity
  set eF : ℕ → ℝ := fun k => ‖sphericalMonogenicProjection (n + 1) k F‖ ^ 2 +
    ‖sphericalMonogenicPositionProjection (n + 1) k F‖ ^ 2
  set g : ℕ → ℝ := fun k => if k < k0 then w k * C ^ 2 else w k * eF k
  have hg : Summable g := by
    refine ((mem_sobolevHardyDomain_iff p F).1 hFd).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop k0] with k hk
    simp only [g, show ¬ k < k0 by omega, ↓reduceIte, w, eF]
  have hb : Summable (Sum.elim g g) := Summable.sum _ hg hg
  have hle : ∀ᶠ r in 𝓝[<] (1 : ℝ), ∀ i, ‖sobolevHardyEigen n p i •
      (sphericalDiracPiece (n + 1) i).starProjection (hardySlice f r)‖ ^ 2 ≤ Sum.elim g g i := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 from one_pos)] with r hr i
    have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1.le, hr.2⟩
    have hpar := hasSum_norm_sq_sphericalMonogenicProjection_add (hardySlice f r)
    have hEk : ∀ k, ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2 ≤ C ^ 2 := fun k =>
      (le_hasSum hpar k fun j _ => by positivity).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hC r hr') 2)
    have hmode : ∀ k, k0 ≤ k → ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖ ^ 2 +
        ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖ ^ 2 ≤ eF k :=
      fun k hk => modeEnergy_hardySlice_le hf.1 hf.2.1 hF
        ((Nat.le_ceil _).trans (by exact_mod_cast hk)) hr'
    rcases i with k | k
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sobolevHardyEigen_inl_sq,
        starProjection_sphericalDiracPiece_inl]
      simp only [Sum.elim_inl, g]
      have h0 := sq_nonneg ‖sphericalMonogenicPositionProjection (n + 1) k (hardySlice f r)‖
      split_ifs with hk
      · exact mul_le_mul_of_nonneg_left (by linarith [hEk k]) (hw0 k)
      · exact mul_le_mul_of_nonneg_left (by linarith [hmode k (by omega)]) (hw0 k)
    · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sobolevHardyEigen_inr_sq,
        starProjection_sphericalDiracPiece_inr]
      simp only [Sum.elim_inr, g]
      have h0 := sq_nonneg ‖sphericalMonogenicProjection (n + 1) k (hardySlice f r)‖
      split_ifs with hk
      · exact mul_le_mul_of_nonneg_left (by linarith [hEk k]) (hw0 k)
      · exact mul_le_mul_of_nonneg_left (by linarith [hmode k (by omega)]) (hw0 k)
  exact (tendsto_diagonalApply_of_dominated sphericalDiracPiece_isHilbertSum _ hF hb hle).2.2

/-- **`W_p^λ` through the boundary values**, `m = n + 1 ≥ 2`: `g ∈ W_p^λ` iff `g ∈ H²_λ` and its
boundary value lies in the domain of `((m − 1)/2 − Γ)^p`.  Forward: the traces lie in the domain
(`hardySlice_mem_sobolevHardyDomain`), `((m − 1)/2)^p ‖g_r‖ ≤ ‖A g_r‖` bounds them, and the
domain is closed under such limits (`mem_diagonalDomain_of_tendsto`). -/
theorem isDiracEigenSobolevHardy_iff (hn : 1 ≤ n) (p : ℕ) (μ : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    IsDiracEigenSobolevHardy p μ f ↔ IsDiracEigenHardy μ f ∧
      ∃ F, Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F) ∧ F ∈ sobolevHardyDomain n p := by
  constructor
  · rintro ⟨h1, h2, L, hL⟩
    have hev : ∀ᶠ r in 𝓝[<] (1 : ℝ), r ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    have hdom : ∀ᶠ r in 𝓝[<] (1 : ℝ), hardySlice f r ∈ sobolevHardyDomain n p :=
      hev.mono fun r hr => hardySlice_mem_sobolevHardyDomain hn p h1 h2 hr
    have hbd : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖diracEigenSobolevSlice p f r‖ ≤ L + 1 :=
      hL.eventually (Iic_mem_nhds (by linarith))
    have hc : (0 : ℝ) < ((n : ℝ) / 2) ^ p := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      positivity
    have hbd' : ∀ᶠ r in 𝓝[<] (1 : ℝ), ‖hardySlice f r‖ ≤ (L + 1) / ((n : ℝ) / 2) ^ p := by
      filter_upwards [hdom, hbd] with r hr hrL
      rw [le_div_iff₀ hc, mul_comm]
      exact (norm_le_sobolevHardyApply hr).trans hrL
    obtain ⟨C, hC⟩ := exists_bound_hardySlice_of_eventually h1.continuousOn hbd'
    have hH := isDiracEigenHardy_of_bound h1 h2 hC
    obtain ⟨F, hF⟩ := hH.exists_tendsto_hardySlice
    obtain ⟨hFd, -⟩ := mem_diagonalDomain_of_tendsto sphericalDiracPiece_isHilbertSum _ hF hdom hbd
    exact ⟨hH, F, hF, hFd⟩
  · rintro ⟨hH, F, hF, hFd⟩
    exact ⟨hH.1, hH.2.1, _, (hH.tendsto_diracEigenSobolevSlice hF hFd).norm⟩

/-- An element of `W_p^λ` lies in `H²_λ`, its boundary value in the domain of `A`, and
`A g_r → A G`. -/
theorem IsDiracEigenSobolevHardy.tendsto (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) {F : CliffordSphereL2 (n + 1)}
    (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) :
    IsDiracEigenHardy μ f ∧ F ∈ sobolevHardyDomain n p ∧
      Tendsto (diracEigenSobolevSlice p f) (𝓝[<] 1) (𝓝 (sobolevHardyApply n p F)) := by
  obtain ⟨hH, F', hF', hFd⟩ := (isDiracEigenSobolevHardy_iff hn p μ f).1 hf
  obtain rfl := tendsto_nhds_unique hF' hF
  exact ⟨hH, hFd, hH.tendsto_diracEigenSobolevSlice hF' hFd⟩

theorem IsDiracEigenSobolevHardy.isDiracEigenHardy (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) : IsDiracEigenHardy μ f :=
  ((isDiracEigenSobolevHardy_iff hn p μ f).1 hf).1

/-! ## The norm -/

/-- The norm `‖g‖_{W_p} = lim_{r→1} ‖((m − 1)/2 − Γ)^p g_r‖`, in the Clifford norm of `ℝ_m` as
`diracEigenHardyNorm` (`∫ |·|² dS = 2^m ‖·‖²_{L²}`, `ballSphereNormSq_eq`). -/
def diracEigenSobolevNorm (p : ℕ) (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    ℝ :=
  √(limUnder (𝓝[<] (1 : ℝ)) fun r => 2 ^ (n + 1) * ‖diracEigenSobolevSlice p f r‖ ^ 2)

/-- `‖g‖_{W_p} = 2^{m/2} ‖A G‖` for the boundary value `G`. -/
theorem diracEigenSobolevNorm_eq (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) {F : CliffordSphereL2 (n + 1)}
    (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) :
    diracEigenSobolevNorm p f = √(2 ^ (n + 1)) * ‖sobolevHardyApply n p F‖ := by
  obtain ⟨-, -, h⟩ := hf.tendsto hn hF
  rw [diracEigenSobolevNorm, ((h.norm.pow 2).const_mul (2 ^ (n + 1))).limUnder_eq,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- **`‖·‖_{H²}` is weaker than `‖·‖_{W_p}`**: `((m − 1)/2)^p ‖g‖_{H²} ≤ ‖g‖_{W_p}`. -/
theorem diracEigenHardyNorm_le_diracEigenSobolevNorm (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) :
    ((n : ℝ) / 2) ^ p * diracEigenHardyNorm f ≤ diracEigenSobolevNorm p f := by
  have hH := hf.isDiracEigenHardy hn
  obtain ⟨F, hF⟩ := hH.exists_tendsto_hardySlice
  obtain ⟨-, hFd, -⟩ := hf.tendsto hn hF
  rw [diracEigenSobolevNorm_eq hn hf hF, diracEigenHardyNorm_eq_of_tendsto hH.1.continuousOn hF]
  have := norm_le_sobolevHardyApply hFd
  have h0 : 0 ≤ √(2 ^ (n + 1) : ℝ) := Real.sqrt_nonneg _
  calc ((n : ℝ) / 2) ^ p * (√(2 ^ (n + 1)) * ‖F‖) =
        √(2 ^ (n + 1)) * (((n : ℝ) / 2) ^ p * ‖F‖) := by ring
    _ ≤ √(2 ^ (n + 1)) * ‖sobolevHardyApply n p F‖ := mul_le_mul_of_nonneg_left this h0

/-- **The norm in the coefficients of the Bessel expansion** [BVAbv, §3, p. 6]: for `g ∈ W_p^λ`
with expansion `g = ∑_k [α_k − x β_k] P_k` (`exists_diracEigenMode_expansion`),
`‖g‖²_{W_p} = 2^m ∑_k c_k^{2p} D_k ‖P_k‖²`, `D_k = u_k(1)² + v_k(1)²`
(`diracEigenSzegoDenom`). -/
theorem hasSum_sq_diracEigenSobolevNorm (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) {P : ℕ → CliffordPolynomial (n + 1)}
    (hproj : ∀ k, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k))) :
    HasSum (fun k => 2 ^ (n + 1) * (sobolevHardyWeight n k ^ (2 * p) *
      diracEigenSzegoDenom n μ k * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2))
      (diracEigenSobolevNorm p f ^ 2) := by
  obtain ⟨F, hF⟩ := (hf.isDiracEigenHardy hn).exists_tendsto_hardySlice
  obtain ⟨-, hFd, -⟩ := hf.tendsto hn hF
  have hb := projection_boundary_of_expansion hF hproj
  rw [diracEigenSobolevNorm_eq hn hf hF, mul_pow, Real.sq_sqrt (by positivity)]
  refine ((hasSum_norm_sq_sobolevHardyApply hFd).mul_left (2 ^ (n + 1))).congr_fun fun k => ?_
  rw [modeEnergy_eq_of_projection (hb k).1 (hb k).2, diracEigenSzegoDenom]
  ring

/-! ## `W_0 = H²`, the module structure and the inner product -/

/-- **`W_0^λ = H²_λ`** [BVAbv, §3, p. 6]: `((m − 1)/2 − Γ)^0` is the identity, defined on all of
`L²`. -/
theorem isDiracEigenSobolevHardy_zero_iff (hn : 1 ≤ n) (μ : ℝ)
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) :
    IsDiracEigenSobolevHardy 0 μ f ↔ IsDiracEigenHardy μ f := by
  rw [isDiracEigenSobolevHardy_iff hn]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨F, hF⟩ := h.exists_tendsto_hardySlice
  refine ⟨F, hF, ?_⟩
  rw [mem_sobolevHardyDomain_iff]
  simpa using (hasSum_norm_sq_sphericalMonogenicProjection_add F).summable

/-- Right multiplication by `e_T` on the traces. -/
theorem hardySlice_mul_monomial {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    {r : ℝ} (hf : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (r • 𝔢 u))
    (T : Finset (Fin (n + 1)))
    (hfT : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates (fun x => f x * euclideanCliffordMonomial (n + 1) T) (r • 𝔢 u)) :
    hardySlice (fun x => f x * euclideanCliffordMonomial (n + 1) T) r =
      sphereMulRightL2 (monomialUnitary T) (hardySlice f r) := by
  rw [hardySlice_of_continuous hfT, hardySlice_of_continuous hf, sphereDataL2, sphereDataL2]
  symm
  refine sphereTransformL2_sphereContinuousL2 _ _ fun v => ?_
  rw [orthogonalSphereHomeomorph_one]
  change cliffordEuclideanCoord (n + 1) (f (r • 𝔢 v) * euclideanCliffordMonomial (n + 1) T) =
    cliffordMulRightIsometry (monomialUnitary T) (cliffordEuclideanCoord (n + 1) (f (r • 𝔢 v)))
  rw [cliffordMulRightIsometry_cliffordEuclideanCoord]
  rfl

/-- Right multiplication by `a = ∑_T a_T e_T` on the traces. -/
theorem hardySlice_mul_const {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : ContinuousOn (cliffordCoordinates f) {x | euclideanNormSq x < 1})
    (a : EuclideanCliffordAlgebra (n + 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    hardySlice (fun x => f x * a) r =
      ∑ T, 𝔈 a T • sphereMulRightL2 (monomialUnitary T) (hardySlice f r) := by
  have hc : ∀ b : EuclideanCliffordAlgebra (n + 1), ContinuousOn
      (cliffordCoordinates fun x => f x * b) {x | euclideanNormSq x < 1} := fun b => by
    have e : cliffordCoordinates (fun x => f x * b) =
        fun x => cliffordCoordMulRight b (cliffordCoordinates f x) :=
      funext fun x => (cliffordCoordMulRight_apply b (f x)).symm
    rw [e]
    exact (cliffordCoordMulRight b).continuous.comp_continuousOn hfc
  have hT : ∀ T, Continuous fun u : unitSphere (n + 1) => cliffordCoordinates
      (fun x => f x * euclideanCliffordMonomial (n + 1) T) (r • 𝔢 u) := fun T =>
    continuous_trace_of_continuousOn (hc _) hr.1 hr.2
  have h0 := continuous_trace_of_continuousOn hfc hr.1 hr.2
  have ha := continuous_trace_of_continuousOn (hc a) hr.1 hr.2
  simp_rw [← hardySlice_mul_monomial h0 _ (hT _)]
  simp only [hardySlice_of_continuous (hT _), hardySlice_of_continuous ha, sphereDataL2,
    ← map_smul, ← map_sum]
  congr 1
  ext u : 1
  simp only [ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
    Finset.sum_apply, Pi.smul_apply, cliffordCoordinates_apply]
  conv_lhs => rw [← sum_coord_smul_euclideanCliffordMonomial a, Finset.mul_sum]
  simp only [mul_smul_comm, map_sum, map_smul]

/-- Right multiplication by a unitary constant keeps the domain of `A`. -/
theorem sphereMulRightL2_mem_sobolevHardyDomain {p : ℕ} (u : unitary (EuclideanCliffordAlgebra (n + 1)))
    {F : CliffordSphereL2 (n + 1)} (hF : F ∈ sobolevHardyDomain n p) :
    sphereMulRightL2 u F ∈ sobolevHardyDomain n p := by
  refine mem_sobolevHardyDomain_of_le hF (C := 1) fun k => ?_
  rw [sphericalMonogenicProjection_sphereMulRightL2,
    sphericalMonogenicPositionProjection_sphereMulRightL2, LinearIsometryEquiv.norm_map,
    LinearIsometryEquiv.norm_map, one_mul]

/-- **[BVAbv, §3, p. 6]**: `W_p^λ` is closed under sums. -/
theorem IsDiracEigenSobolevHardy.add (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (hg : IsDiracEigenSobolevHardy p μ g) :
    IsDiracEigenSobolevHardy p μ (fun x => f x + g x) := by
  obtain ⟨hHf, F, hF, hFd⟩ := (isDiracEigenSobolevHardy_iff hn p μ f).1 hf
  obtain ⟨hHg, G, hG, hGd⟩ := (isDiracEigenSobolevHardy_iff hn p μ g).1 hg
  refine (isDiracEigenSobolevHardy_iff hn p μ _).2 ⟨hHf.add hHg, F + G, ?_, add_mem hFd hGd⟩
  refine (hF.add hG).congr' ?_
  filter_upwards [eventually_Ico_nhdsLT] with r hr
  exact (hardySlice_add (continuous_trace_of_continuousOn hHf.1.continuousOn hr.1 hr.2)
    (continuous_trace_of_continuousOn hHg.1.continuousOn hr.1 hr.2)).symm

/-- **[BVAbv, §3, p. 6]**: `W_p^λ` is closed under right multiplication by `ℝ_m`. -/
theorem IsDiracEigenSobolevHardy.mul_const (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (a : EuclideanCliffordAlgebra (n + 1)) :
    IsDiracEigenSobolevHardy p μ (fun x => f x * a) := by
  obtain ⟨hHf, F, hF, hFd⟩ := (isDiracEigenSobolevHardy_iff hn p μ f).1 hf
  refine (isDiracEigenSobolevHardy_iff hn p μ _).2 ⟨hHf.mul_const a,
    ∑ T, 𝔈 a T • sphereMulRightL2 (monomialUnitary T) F, ?_,
    Submodule.sum_mem _ fun T _ => Submodule.smul_mem _ _
      (sphereMulRightL2_mem_sobolevHardyDomain _ hFd)⟩
  refine (tendsto_finsetSum _ fun T _ =>
    (((sphereMulRightL2 (monomialUnitary T)).continuous.tendsto F).comp hF).const_smul _).congr' ?_
  filter_upwards [eventually_Ico_nhdsLT] with r hr
  exact (hardySlice_mul_const hHf.1.continuousOn a hr).symm

theorem IsDiracEigenSobolevHardy.sub (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (hg : IsDiracEigenSobolevHardy p μ g) :
    IsDiracEigenSobolevHardy p μ (fun x => f x - g x) := by
  have e : (fun x => f x - g x) = fun x => f x + g x * (-1) :=
    funext fun x => by rw [mul_neg_one, sub_eq_add_neg]
  rw [e]
  exact hf.add hn (hg.mul_const hn (-1))

/-- The boundary value of `f − g` is `F − G`. -/
theorem tendsto_hardySlice_sub {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenHardy μ f) (hg : IsDiracEigenHardy μ g) {F G : CliffordSphereL2 (n + 1)}
    (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) (hG : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 G)) :
    Tendsto (hardySlice fun x => f x - g x) (𝓝[<] 1) (𝓝 (F - G)) := by
  refine (hF.sub hG).congr' ?_
  filter_upwards [eventually_Ico_nhdsLT] with r hr
  have h1 := continuous_trace_of_continuousOn hf.1.continuousOn hr.1 hr.2
  have h2 := continuous_trace_of_continuousOn hg.1.continuousOn hr.1 hr.2
  have h : Continuous fun u : unitSphere (n + 1) =>
      cliffordCoordinates (fun x => f x - g x) (r • 𝔢 u) :=
    (h1.sub h2).congr fun u => by simp [map_sub]
  rw [hardySlice_of_continuous h, hardySlice_of_continuous h1, hardySlice_of_continuous h2,
    sphereDataL2, sphereDataL2, sphereDataL2, ← map_sub]
  congr 1
  ext u T
  simp [map_sub]

/-- **[BVAbv, §3, p. 6]**: the inner product
`(f, g) = lim_{r→1} ∫ \overline{((m − 1)/2 − Γ)^p f_r} ((m − 1)/2 − Γ)^p g_r dS` exists, the
Clifford-valued pairing of `L²(S^{m−1})` (`cliffordSphereInnerL2`) read in coordinates; it is the
pairing of `A F` and `A G` for the boundary values. -/
theorem IsDiracEigenSobolevHardy.tendsto_inner (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (hg : IsDiracEigenSobolevHardy p μ g)
    {F G : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F))
    (hG : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 G)) :
    Tendsto (fun r => 𝔈 (cliffordSphereInnerL2 (diracEigenSobolevSlice p f r)
      (diracEigenSobolevSlice p g r))) (𝓝[<] 1)
      (𝓝 (𝔈 (cliffordSphereInnerL2 (sobolevHardyApply n p F) (sobolevHardyApply n p G)))) := by
  have h := (continuous_cliffordSphereInnerL2 (n := n + 1)).tendsto
    (sobolevHardyApply n p F, sobolevHardyApply n p G)
  have hprod : Tendsto (fun r => (diracEigenSobolevSlice p f r, diracEigenSobolevSlice p g r))
      (𝓝[<] 1) (𝓝 (sobolevHardyApply n p F, sobolevHardyApply n p G)) :=
    ((hf.tendsto hn hF).2.2).prodMk_nhds (hg.tendsto hn hG).2.2
  have h2 := h.comp hprod
  simp only [Function.comp_def] at h2
  exact h2

/-! ## Point evaluation and completeness -/

/-- **Point evaluation is continuous on `W_p^λ`** [BVAbv, §3, p. 6], `m ≥ 2`: for `t` in the ball
there is `C(t)` with `|f(t)| ≤ C(t) ‖f‖_{W_p}`, by [BVAbv, Theorem 2.1] and
`((m − 1)/2)^p ‖f‖_{H²} ≤ ‖f‖_{W_p}`. -/
theorem exists_norm_le_diracEigenSobolevNorm (hn : 1 ≤ n) (p : ℕ) (μ : ℝ)
    {K : Set (EuclideanPoint (n + 1))} (hK : IsCompact K) (hKB : K ⊆ {x | euclideanNormSq x < 1}) :
    ∃ C : ℝ, ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsDiracEigenSobolevHardy p μ f →
        ∀ t ∈ K, ‖CliffordSelf.ofCl (f t)‖ ≤ C * diracEigenSobolevNorm p f := by
  obtain ⟨C, hC⟩ := exists_norm_le_diracEigenHardyNorm_of_isCompact (by omega) μ hK hKB
  have hc : (0 : ℝ) < ((n : ℝ) / 2) ^ p := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  refine ⟨max C 0 / ((n : ℝ) / 2) ^ p, fun f hf t ht => ?_⟩
  have h1 := hC f (hf.isDiracEigenHardy hn) t ht
  have h2 := diracEigenHardyNorm_le_diracEigenSobolevNorm hn hf
  have h0 := diracEigenHardyNorm_nonneg f
  calc ‖CliffordSelf.ofCl (f t)‖ ≤ max C 0 * diracEigenHardyNorm f :=
        h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0)
    _ ≤ max C 0 * (diracEigenSobolevNorm p f / ((n : ℝ) / 2) ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)
        rw [le_div_iff₀ hc, mul_comm]; exact h2
    _ = max C 0 / ((n : ℝ) / 2) ^ p * diracEigenSobolevNorm p f := by ring

/-- **Completeness of `W_p^λ`** (Hilbert module, [BVAbv, Theorem 3.1 (i)]), `m ≥ 2`: a Cauchy
sequence of `W_p^λ` is Cauchy in `H²_λ` (`diracEigenHardyNorm_le_diracEigenSobolevNorm`), so it
converges there (`exists_tendsto_diracEigenHardyNorm`) and its boundary values `G_i → G` in `L²`;
`A G_i` is Cauchy, and `A` is closed (`isClosed_diagonalOperator`), so `G` lies in the domain and
`A G_i → A G`: the weighted `ℓ²` of the mode coefficients is complete. -/
theorem exists_tendsto_diracEigenSobolevNorm (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hF : ∀ i, IsDiracEigenSobolevHardy p μ (F i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenSobolevNorm p (fun x => F r x - F s x) < ε) :
    ∃ f, IsDiracEigenSobolevHardy p μ f ∧
      Tendsto (fun i => diracEigenSobolevNorm p (fun x => f x - F i x)) atTop (𝓝 0) := by
  have hc : (0 : ℝ) < ((n : ℝ) / 2) ^ p := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  have hs : (0 : ℝ) < √(2 ^ (n + 1)) := Real.sqrt_pos.2 (by positivity)
  have hH : ∀ i, IsDiracEigenHardy μ (F i) := fun i => (hF i).isDiracEigenHardy hn
  -- Cauchy in `H²_λ`
  obtain ⟨f, hfH, hfl⟩ := exists_tendsto_diracEigenHardyNorm hn hH fun ε hε => by
    obtain ⟨N, hN⟩ := hC (((n : ℝ) / 2) ^ p * ε) (mul_pos hc hε)
    refine ⟨N, fun r hr s hs' => ?_⟩
    have h := diracEigenHardyNorm_le_diracEigenSobolevNorm hn ((hF r).sub hn (hF s))
    have := (h.trans_lt (hN r hr s hs'))
    exact lt_of_mul_lt_mul_left this hc.le
  -- the boundary values
  choose G hG using fun i => (hH i).exists_tendsto_hardySlice
  obtain ⟨G₀, hG₀⟩ := hfH.exists_tendsto_hardySlice
  have hGd : ∀ i, G i ∈ sobolevHardyDomain n p := fun i => ((hF i).tendsto hn (hG i)).2.1
  have hnormH : ∀ i, diracEigenHardyNorm (fun x => f x - F i x) = √(2 ^ (n + 1)) * ‖G₀ - G i‖ :=
    fun i => diracEigenHardyNorm_eq_of_tendsto (hfH.sub (hH i)).1.continuousOn
      (tendsto_hardySlice_sub hfH (hH i) hG₀ (hG i))
  have hGlim : Tendsto G atTop (𝓝 G₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h := hfl.const_mul (√(2 ^ (n + 1)))⁻¹
    rw [mul_zero] at h
    refine h.congr fun i => ?_
    rw [hnormH i, ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul, norm_sub_rev]
  -- `A G_i` is Cauchy
  have hnormW : ∀ i j, diracEigenSobolevNorm p (fun x => F i x - F j x) =
      √(2 ^ (n + 1)) * ‖sobolevHardyApply n p (G i) - sobolevHardyApply n p (G j)‖ := fun i j => by
    rw [diracEigenSobolevNorm_eq hn ((hF i).sub hn (hF j)) (tendsto_hardySlice_sub (hH i) (hH j)
      (hG i) (hG j))]
    simp only [sobolevHardyApply]
    rw [diagonalApply_sub _ _ (hGd i) (hGd j)]
  have hcau : CauchySeq fun i => sobolevHardyApply n p (G i) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := hC (√(2 ^ (n + 1)) * ε) (mul_pos hs hε)
    refine ⟨N, fun i hi => ?_⟩
    have h := hN i hi N le_rfl
    rw [hnormW, mul_lt_mul_iff_right₀ hs] at h
    rwa [dist_eq_norm]
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete hcau
  -- closedness of `A`
  have hgraph : (G₀, Y) ∈ (sobolevHardyOp n p).graph := by
    have hcl' : (sobolevHardyOp n p).IsClosed :=
      isClosed_diagonalOperator _ sphericalDiracPiece_isHilbertSum
    have hcl : _root_.IsClosed ((sobolevHardyOp n p).graph : Set (CliffordSphereL2 (n + 1) ×
      CliffordSphereL2 (n + 1))) := hcl'
    refine hcl.mem_of_tendsto (hGlim.prodMk_nhds hY) (Eventually.of_forall fun i => ?_)
    rw [SetLike.mem_coe, LinearPMap.mem_graph_iff]
    exact ⟨⟨G i, hGd i⟩, rfl, (sobolevHardyApply_of_mem (hGd i)).symm⟩
  obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
  simp only at hy1 hy2
  have hG₀d : G₀ ∈ sobolevHardyDomain n p := hy1 ▸ y.2
  have hAY : sobolevHardyApply n p G₀ = Y := by
    rw [sobolevHardyApply_of_mem hG₀d, ← hy2]
    congr 1
    exact Subtype.ext hy1.symm
  have hfW : IsDiracEigenSobolevHardy p μ f :=
    (isDiracEigenSobolevHardy_iff hn p μ f).2 ⟨hfH, G₀, hG₀, hG₀d⟩
  refine ⟨f, hfW, ?_⟩
  have h := ((hY.const_sub Y).norm.const_mul (√(2 ^ (n + 1))))
  simp only [sub_self, norm_zero, mul_zero] at h
  refine h.congr fun i => ?_
  rw [diracEigenSobolevNorm_eq hn (hfW.sub hn (hF i)) (tendsto_hardySlice_sub hfH (hH i) hG₀ (hG i)),
    ← hAY]
  simp only [sobolevHardyApply]
  rw [diagonalApply_sub _ _ hG₀d (hGd i)]

/-- `k + ((n + 1) − 1)/2 = c_k`, the paper's `k + (m − 1)/2`. -/
theorem natCast_add_half_eq_sobolevHardyWeight (k : ℕ) :
    (k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2 = sobolevHardyWeight n k := by
  rw [sobolevHardyWeight]; push_cast; ring

/-- **The norm in the paper's form** [BVAbv, §3, p. 6]:
`‖g‖²_{W_p} = 2^m ∑_k (k + (m − 1)/2)^{2p} D_k ‖P_k‖²`. -/
theorem hasSum_sq_diracEigenSobolevNorm_printed (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) {P : ℕ → CliffordPolynomial (n + 1)}
    (hproj : ∀ k, ∀ R ∈ Ioo (0 : ℝ) 1,
      sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
          modeRadialU n μ k R • sphereRestrictL2 (n + 1) (P k) ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
          modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition (P k))) :
    HasSum (fun k : ℕ => 2 ^ (n + 1) * (((k : ℝ) + (((n + 1 : ℕ) : ℝ) - 1) / 2) ^ (2 * p) *
      diracEigenSzegoDenom n μ k * ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2))
      (diracEigenSobolevNorm p f ^ 2) := by
  simp only [natCast_add_half_eq_sobolevHardyWeight]
  exact hasSum_sq_diracEigenSobolevNorm hn hf hproj

/-- `‖g‖_{H²} ≤ ((m − 1)/2)^{−p} ‖g‖_{W_p}`. -/
theorem diracEigenHardyNorm_le_mul_diracEigenSobolevNorm (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) :
    diracEigenHardyNorm f ≤ (((n : ℝ) / 2) ^ p)⁻¹ * diracEigenSobolevNorm p f := by
  have hc : (0 : ℝ) < ((n : ℝ) / 2) ^ p := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact diracEigenHardyNorm_le_diracEigenSobolevNorm hn hf

/-- **[BVAbv, §3, p. 6]**: the inner product of `W_p^λ` exists. -/
theorem IsDiracEigenSobolevHardy.exists_tendsto_inner (hn : 1 ≤ n) {p : ℕ} {μ : ℝ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : IsDiracEigenSobolevHardy p μ f) (hg : IsDiracEigenSobolevHardy p μ g) :
    ∃ c, Tendsto (fun r => 𝔈 (cliffordSphereInnerL2 (diracEigenSobolevSlice p f r)
      (diracEigenSobolevSlice p g r))) (𝓝[<] 1) (𝓝 c) := by
  obtain ⟨F, hF⟩ := (hf.isDiracEigenHardy hn).exists_tendsto_hardySlice
  obtain ⟨G, hG⟩ := (hg.isDiracEigenHardy hn).exists_tendsto_hardySlice
  exact ⟨_, hf.tendsto_inner hn hg hF hG⟩

end CliffordAnalysis
