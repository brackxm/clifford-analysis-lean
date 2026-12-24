/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceCauchy
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicCauchy
public import CliffordAnalysis.Hardy.DiracEigenHardyModes

/-!
# Twisted Dirac operators: Stokes, Cauchy–Pompeiu and the sphere limits

[ABBDeSS12c, §§3–5]. For a real matrix `M` on `ℝ^{n+1}` the twisted objects of the paper are
`c_b^M = ∑ₐ M_{ab} eₐ` (`twistGen`), the twisted vector `X_M(v) = ∑ₐ (Mv)ₐ eₐ` (`twistVec`), the
twisted Dirac operators `∂_M f = ∑_b c_b^M ∂_b f`, `f ∂_M = ∑_b (∂_b f) c_b^M` (`twistDirac`,
`twistRightDirac`), the twisted normal `ν_M = X_M(ν)` (`twistNormal`) and the twisted fundamental
solution `E_M(x) = −X_M(x)/(a_{n+1} |x|^{n+1})` (`twistFund`); for `M = M_r` these are the paper's
`X_r`, `∂_{X_r}`, `n_r` and `E_r`. This file proves, for real-Clifford-valued functions:

* the kernel identities off the origin: `E_M ∂_M = ∂_M E_M = 0` for `MᵀM = 1`, and
  `E_M ∂_N + E_N ∂_M = ∂_N E_M + ∂_M E_N = 0` for `MᵀN + NᵀM = 0` (`twistRightDirac_twistFund_self`,
  `twistDirac_twistFund_self`, `twistRightDirac_twistFund_add`, `twistDirac_twistFund_add`), from
  `∂_b E_M` (`smoothPartial_twistFund`);
* **the twisted Stokes theorem** `∫_{∂Γ} g ν_N f dS = ∫_Γ ((g ∂_N) f + g (∂_N f)) dV` for any
  matrix `N` (`twistFlux_eq_integral_inner`), and on `Γ` with a small ball `B(Y, ε)` removed, the
  functions only `C¹` off `Y` (`twistFlux_sub_twistSphereFlux_eq_integral`), from the divergence
  theorem for operator fields with a hole (`integral_inner_sdiff_ball_ballDiv`);
* **the sphere limits**: `lim_{ε→0} ∫_{∂B(Y,ε)} E_M(x − Y) ν_N(x) h(x) dS = C_{MN} h(Y)` and
  `lim_{ε→0} ∫_{∂B(0,ε)} φ ν_N E_M dS = C_{NM} φ(0)` with the constant
  `C_{MN} = −(1/(n+1)) ∑_b c_b^M c_b^N` (`sphereConst`), `C_{MM} = 1` for `MᵀM = 1` and
  `C_{MN} + C_{NM} = 0` for `MᵀN + NᵀM = 0`, from the second moments of the sphere;
* **the twisted Borel–Pompeiu formula**: for `Y ∈ Γ⁺`,
  `lim_{ε→0} ∫_{Γ∖B(Y,ε)} [E_M ∂_N](x − Y) h(x) dV =
    ∫_{∂Γ} E_M ν_N h dS − C_{MN} h(Y) − ∫_Γ E_M ∂_N h dV` (`tendsto_twistBP_inner`), and for
  `Y ∈ Γ⁻` the Stokes identity (`twistBP_outer`); hence the twisted Cauchy–Pompeiu formulae
  (`twistCP_inner`, `twistCP_outer`) and the mixed formulae `T_{MN} + T_{NM} = 0`
  (`twistMixed_inner`, `twistMixed_outer`), `T_{MN} = ∫_{∂Γ} E_M ν_N h − ∫_Γ E_M ∂_N h`;
* **the distributional identities**: for a test function `φ`, `−∫ (∂_M φ) E_M = φ(0)` and
  `∫ (∂_N φ) E_M + ∫ (∂_M φ) E_N = 0` (`integral_twistDirac_mul_twistFund_self`,
  `integral_twistDirac_mul_twistFund_add`), i.e. `∂_M E_M = δ`, `∂_N E_M + ∂_M E_N = 0`;
* the potential `E_M = ∂_M Φ` off the origin, `Φ = 1/((n − 1) a_{n+1} |x|^{n−1})`
  (`twistFund_eq_twistDirac_potential`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Metric ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (n + 1)
local notation "𝔼" => EuclideanPoint (n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "𝕄" => cliffordMulCoord (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝕄at" => Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ

/-! ## The twisted objects -/

section Objects

/-- **`c_b^M = ∑ₐ M_{ab} eₐ`**, the image of `e_b` under `M`. -/
def twistGen (M : 𝕄at) (b : Fin (n + 1)) : 𝔸 := ι (fun a => M a b)

/-- **The twisted vector** `X_M(v) = ∑ₐ (Mv)ₐ eₐ`. -/
def twistVec (M : 𝕄at) (v : Fin (n + 1) → ℝ) : 𝔸 := ι (M.mulVec v)

/-- **The twisted Dirac operator** `∂_M f = ∑_b c_b^M ∂_b f`. -/
def twistDirac (M : 𝕄at) (f : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  ∑ b, twistGen M b * smoothPartial b f x

/-- **The twisted right Dirac operator** `f ∂_M = ∑_b (∂_b f) c_b^M`. -/
def twistRightDirac (M : 𝕄at) (f : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  ∑ b, smoothPartial b f x * twistGen M b

/-- **The twisted normal** `ν_M = X_M(ν)` on the boundary of a smooth domain. -/
def twistNormal (D : SmoothDomain (n + 1)) (M : 𝕄at) (ζ : EuclideanSpace ℝ (Fin (n + 1))) : 𝔸 :=
  twistVec M (𝔢 (D.normal ζ))

/-- The coordinates of the twisted normal are continuous on the boundary. -/
theorem continuousOn_coord_twistNormal (D : SmoothDomain (n + 1)) (M : 𝕄at) :
    ContinuousOn (fun ζ => 𝔈 (twistNormal D M ζ)) D.boundary := by
  have h : ContinuousOn (fun ζ => D.normal ζ) D.boundary :=
    D.continuousOn_normal.mono fun ζ hζ => D.gradient_ne_zero ζ hζ
  have hL : Continuous fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
      cliffordVectorCoord (n + 1) (M.mulVec (𝔢 v)) :=
    (cliffordVectorCoord _).continuous.comp
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).continuous.comp (𝔢).continuous)
  refine (hL.comp_continuousOn h).congr fun ζ _ => ?_
  simp [twistNormal, twistVec, cliffordVectorCoord_apply]

/-- **The twisted fundamental solution** `E_M(x) = −X_M(x)/(a_{n+1} |x|^{n+1})`, `a_{n+1}` the
area of the unit sphere. -/
def twistFund (M : 𝕄at) (x : 𝔼) : 𝔸 :=
  ∑ b, (-(sphereArea (n + 1))⁻¹ * cauchyKernelCoeff (n + 1) b x) • twistGen M b

/-- **The sphere constant** `C_{MN} = −(1/(n+1)) ∑_b c_b^M c_b^N`. -/
def sphereConst (M N : 𝕄at) : 𝔸 := (-((n : ℝ) + 1)⁻¹) • ∑ b, twistGen M b * twistGen N b

/-- `X_M = ∑_b v_b e_b^M`, the twisted vector as a sum of the twisted generators. -/
theorem twistVec_eq_sum (M : 𝕄at) (v : Fin (n + 1) → ℝ) :
    twistVec M v = ∑ b, v b • twistGen M b := by
  unfold twistVec twistGen
  have : M.mulVec v = ∑ b, v b • (fun a => M a b) := by
    funext a; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [this, map_sum]
  simp only [map_smul]

/-- The twisted fundamental solution, `E_M(x) = −X_M(x) / (σ_{n+1} |x|^{n+1})`. -/
theorem twistFund_eq (M : 𝕄at) (x : 𝔼) :
    twistFund M x = (-(sphereArea (n + 1))⁻¹ * euclideanNormSq x ^ (-((n + 1 : ℕ) : ℝ) / 2)) •
      twistVec M x := by
  rw [twistVec_eq_sum, Finset.smul_sum, twistFund]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, cauchyKernelCoeff]
  ring_nf

/-- `c_a^M c_b^N + c_b^N c_a^M = −2 (MᵀN)_{ab}`. -/
private theorem twistGen_mul_add (M N : 𝕄at) (a b : Fin (n + 1)) :
    twistGen M a * twistGen N b + twistGen N b * twistGen M a =
      algebraMap ℝ 𝔸 (-2 * (M.transpose * N) a b) := by
  rw [twistGen, twistGen, ι_mul_ι_add_ι_mul_ι, Matrix.mul_apply']
  rfl

/-- `X_M(v) X_N(v) + X_N(v) X_M(v) = −2 ⟨Mv, Nv⟩`. -/
theorem twistVec_mul_add (M N : 𝕄at) (v : Fin (n + 1) → ℝ) :
    twistVec M v * twistVec N v + twistVec N v * twistVec M v =
      algebraMap ℝ 𝔸 (-2 * dotProduct (M.mulVec v) (N.mulVec v)) := by
  rw [twistVec, twistVec, ι_mul_ι_add_ι_mul_ι]

private theorem dotProduct_mulVec_mulVec (M N : 𝕄at) (v : Fin (n + 1) → ℝ) :
    dotProduct (M.mulVec v) (N.mulVec v) = dotProduct v ((M.transpose * N).mulVec v) := by
  symm
  conv_lhs => rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- For `MᵀN + NᵀM = 0`, `⟨Mv, Nv⟩ = 0`. -/
theorem dotProduct_mulVec_eq_zero {M N : 𝕄at} (h : M.transpose * N + N.transpose * M = 0)
    (v : Fin (n + 1) → ℝ) : dotProduct (M.mulVec v) (N.mulVec v) = 0 := by
  have h1 := dotProduct_mulVec_mulVec M N v
  have h2 := dotProduct_mulVec_mulVec N M v
  rw [dotProduct_comm] at h2
  have h3 : dotProduct v ((M.transpose * N).mulVec v) + dotProduct v ((N.transpose * M).mulVec v)
      = 0 := by
    rw [← dotProduct_add, ← Matrix.add_mulVec, h, Matrix.zero_mulVec, dotProduct_zero]
  linarith

/-- For `MᵀM = 1`, `⟨Mv, Mv⟩ = |v|²`. -/
private theorem dotProduct_mulVec_self {M : 𝕄at} (h : M.transpose * M = 1) (v : Fin (n + 1) → ℝ) :
    dotProduct (M.mulVec v) (M.mulVec v) = euclideanNormSq v := by
  rw [dotProduct_mulVec_mulVec, h, Matrix.one_mulVec, euclideanNormSq]
  simp [dotProduct, sq]

/-- `X_M(v)² = −|v|²` for `MᵀM = 1`. -/
theorem twistVec_mul_self {M : 𝕄at} (h : M.transpose * M = 1) (v : Fin (n + 1) → ℝ) :
    twistVec M v * twistVec M v = algebraMap ℝ 𝔸 (-euclideanNormSq v) := by
  have h2 := twistVec_mul_add M M v
  rw [dotProduct_mulVec_self h] at h2
  calc twistVec M v * twistVec M v = (1 / 2 : ℝ) • (twistVec M v * twistVec M v +
      twistVec M v * twistVec M v) := by rw [← two_smul ℝ, smul_smul]; norm_num
    _ = _ := by rw [h2, Algebra.smul_def, ← map_mul]; congr 1; ring

/-- **`X_M X_N + X_N X_M = 0`** for `MᵀN + NᵀM = 0`. -/
theorem twistVec_anticomm {M N : 𝕄at} (h : M.transpose * N + N.transpose * M = 0)
    (v : Fin (n + 1) → ℝ) : twistVec M v * twistVec N v + twistVec N v * twistVec M v = 0 := by
  rw [twistVec_mul_add, dotProduct_mulVec_eq_zero h, mul_zero, map_zero]

/-- `∑_b c_b^M c_b^N + c_b^N c_b^M = −2 tr(MᵀN)`. -/
private theorem sum_twistGen_mul_add (M N : 𝕄at) :
    ∑ b, (twistGen M b * twistGen N b + twistGen N b * twistGen M b) =
      algebraMap ℝ 𝔸 (-2 * (M.transpose * N).trace) := by
  simp only [twistGen_mul_add, ← map_sum, Matrix.trace, Matrix.diag, Finset.mul_sum]

private theorem trace_eq_zero_of_add {M N : 𝕄at} (h : M.transpose * N + N.transpose * M = 0) :
    (M.transpose * N).trace = 0 := by
  have h1 : (N.transpose * M).trace = (M.transpose * N).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  have h2 := congrArg Matrix.trace h
  rw [Matrix.trace_add, h1, Matrix.trace_zero] at h2
  linarith

/-- `Γ(K) = ∑_{a,b} K_{ab} eₐ e_b`, linear in the matrix `K`. -/
def gammaLin : 𝕄at →ₗ[ℝ] 𝔸 where
  toFun K := ∑ a, ∑ b, K a b • (ι (standardBasisVector a) * ι (standardBasisVector b))
  map_add' K L := by simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c K := by simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum,
    RingHom.id_apply]

private theorem gammaLin_apply (K : 𝕄at) :
    gammaLin K = ∑ a, ∑ b, K a b • (ι (standardBasisVector a) * ι (standardBasisVector b)) := rfl

/-- `∑_b c_b^M c_b^N = Γ(M Nᵀ)`. -/
private theorem sum_twistGen_mul_eq_gammaLin (M N : 𝕄at) :
    ∑ b, twistGen M b * twistGen N b = gammaLin (M * N.transpose) := by
  have hg : ∀ (P : 𝕄at) b, twistGen P b = ∑ a, P a b • ι (standardBasisVector a) := fun P b => by
    rw [twistGen, ι_eq_sum_smul_generator]
  simp only [hg, Finset.sum_mul_sum, smul_mul_smul_comm, gammaLin_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]

/-- The sphere constant `C_{MN}` through `gammaLin (M Nᵀ)`. -/
theorem sphereConst_eq_gammaLin (M N : 𝕄at) :
    sphereConst M N = (-((n : ℝ) + 1)⁻¹) • gammaLin (M * N.transpose) := by
  rw [sphereConst, sum_twistGen_mul_eq_gammaLin]

/-- **`C_{MM} = 1`** for `MᵀM = 1`. -/
theorem sphereConst_self {M : 𝕄at} (h : M.transpose * M = 1) : sphereConst M M = 1 := by
  have h2 := sum_twistGen_mul_add M M
  rw [h, Matrix.trace_one, Fintype.card_fin] at h2
  have h3 : ∑ b, twistGen M b * twistGen M b = algebraMap ℝ 𝔸 (-((n : ℝ) + 1)) := by
    calc ∑ b, twistGen M b * twistGen M b = (1 / 2 : ℝ) • ∑ b, (twistGen M b * twistGen M b +
        twistGen M b * twistGen M b) := by
          rw [Finset.sum_add_distrib, ← two_smul ℝ, smul_smul]; norm_num
      _ = _ := by rw [h2, Algebra.smul_def, ← map_mul]; congr 1; push_cast; ring
  rw [sphereConst, h3, Algebra.algebraMap_eq_smul_one, smul_smul]
  have : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp
  simp

/-- **`C_{MN} + C_{NM} = 0`** for `MᵀN + NᵀM = 0`. -/
private theorem sphereConst_add {M N : 𝕄at} (h : M.transpose * N + N.transpose * M = 0) :
    sphereConst M N + sphereConst N M = 0 := by
  rw [sphereConst, sphereConst, ← smul_add, ← Finset.sum_add_distrib, sum_twistGen_mul_add,
    trace_eq_zero_of_add h]
  simp

end Objects

/-! ## The kernel identities off the origin -/

section Kernel

/-- `∑_b c_b^M c_b^M = −(n + 1)` for `MᵀM = 1`. -/
private theorem sum_twistGen_mul_self {M : 𝕄at} (h : M.transpose * M = 1) :
    ∑ b, twistGen M b * twistGen M b = algebraMap ℝ 𝔸 (-((n : ℝ) + 1)) := by
  have h2 := sum_twistGen_mul_add M M
  rw [h, Matrix.trace_one, Fintype.card_fin] at h2
  calc ∑ b, twistGen M b * twistGen M b = (1 / 2 : ℝ) • ∑ b, (twistGen M b * twistGen M b +
      twistGen M b * twistGen M b) := by
        rw [Finset.sum_add_distrib, ← two_smul ℝ, smul_smul]; norm_num
    _ = _ := by rw [h2, Algebra.smul_def, ← map_mul]; congr 1; push_cast; ring

/-- `Γ(1) = −(n + 1)`. -/
theorem gammaLin_one : gammaLin (1 : 𝕄at) = algebraMap ℝ 𝔸 (-((n : ℝ) + 1)) := by
  have h := sum_twistGen_mul_eq_gammaLin (1 : 𝕄at) 1
  rw [Matrix.transpose_one, mul_one] at h
  rw [← h, sum_twistGen_mul_self (by simp)]

/-- **`∂_i E_M`** off the origin: `∂_i E_M(z) = −a⁻¹ ∑_b (δ_{ib} ρ^p + 2p z_i z_b ρ^{p−1}) c_b^M`,
`ρ = |z|²`, `p = −(n+1)/2`. -/
theorem smoothPartial_twistFund (M : 𝕄at) {z : 𝔼} (hz : z ≠ 0) (i : Fin (n + 1)) :
    smoothPartial i (twistFund M) z = ∑ b, (-(sphereArea (n + 1))⁻¹ *
      (standardBasisVector i b * euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2) +
        z b * (2 * z i * (-((n + 1 : ℕ) : ℝ) / 2) *
          euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1)))) • twistGen M b :=
  smoothPartial_sum_smul_apply i z
    (fun b y => -(sphereArea (n + 1))⁻¹ * cauchyKernelCoeff (n + 1) b y) _ (twistGen M)
    (fun b => (hasDerivAt_cauchyKernelCoeff_update hz i b).const_mul _)

private theorem twistVec_mul_twistVec (M N : 𝕄at) (z : 𝔼) :
    twistVec M z * twistVec N z = ∑ i, ∑ b, (z b * z i) • (twistGen M b * twistGen N i) := by
  rw [twistVec_eq_sum, twistVec_eq_sum, Finset.sum_mul_sum, Finset.sum_comm]
  simp only [smul_mul_smul_comm]

private theorem sum_twistGen_mul_eq (M N : 𝕄at) :
    ∑ b, twistGen M b * twistGen N b =
      ∑ i, ∑ b, standardBasisVector i b • (twistGen M b * twistGen N i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [standardBasisVector, Pi.single_apply, ite_smul]

/-- **`E_M ∂_N`** off the origin: `−a⁻¹(ρ^p ∑_b c_b^M c_b^N + 2p ρ^{p−1} X_M(z) X_N(z))`. -/
private theorem twistRightDirac_twistFund (M N : 𝕄at) {z : 𝔼} (hz : z ≠ 0) :
    twistRightDirac N (twistFund M) z = (-(sphereArea (n + 1))⁻¹) •
      (euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2) • ∑ b, twistGen M b * twistGen N b +
        (2 * (-((n + 1 : ℕ) : ℝ) / 2) * euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1)) •
          (twistVec M z * twistVec N z)) := by
  rw [twistRightDirac, twistVec_mul_twistVec, sum_twistGen_mul_eq]
  simp only [smoothPartial_twistFund M hz, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum,
    smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

/-- **`∂_N E_M`** off the origin: `−a⁻¹(ρ^p ∑_b c_b^N c_b^M + 2p ρ^{p−1} X_N(z) X_M(z))`. -/
private theorem twistDirac_twistFund (M N : 𝕄at) {z : 𝔼} (hz : z ≠ 0) :
    twistDirac N (twistFund M) z = (-(sphereArea (n + 1))⁻¹) •
      (euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2) • ∑ b, twistGen N b * twistGen M b +
        (2 * (-((n + 1 : ℕ) : ℝ) / 2) * euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1)) •
          (twistVec N z * twistVec M z)) := by
  have e1 : twistVec N z * twistVec M z =
      ∑ i, ∑ b, (z b * z i) • (twistGen N i * twistGen M b) := by
    rw [twistVec_eq_sum, twistVec_eq_sum, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, mul_comm]
  have e2 : ∑ b, twistGen N b * twistGen M b =
      ∑ i, ∑ b, standardBasisVector i b • (twistGen N i * twistGen M b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [standardBasisVector, Pi.single_apply, ite_smul]
  rw [twistDirac, e1, e2]
  simp only [smoothPartial_twistFund M hz, Finset.mul_sum, mul_smul_comm, Finset.smul_sum,
    smul_smul, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

private theorem rpow_combination {z : 𝔼} (hz : z ≠ 0) :
    euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2) * (-((n : ℝ) + 1)) +
      2 * (-((n + 1 : ℕ) : ℝ) / 2) * euclideanNormSq z ^ (-((n + 1 : ℕ) : ℝ) / 2 - 1) *
        (-euclideanNormSq z) = 0 := by
  have hρ : euclideanNormSq z ≠ 0 := euclideanNormSq_ne_zero hz
  rw [Real.rpow_sub_one hρ]
  field_simp
  push_cast
  ring

/-- **`E_M ∂_M = 0`** off the origin, for `MᵀM = 1`. -/
theorem twistRightDirac_twistFund_self {M : 𝕄at} (h : M.transpose * M = 1) {z : 𝔼} (hz : z ≠ 0) :
    twistRightDirac M (twistFund M) z = 0 := by
  rw [twistRightDirac_twistFund M M hz, sum_twistGen_mul_self h, twistVec_mul_self h,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
    ← add_smul, rpow_combination hz, zero_smul, smul_zero]

/-- **`∂_M E_M = 0`** off the origin, for `MᵀM = 1`. -/
theorem twistDirac_twistFund_self {M : 𝕄at} (h : M.transpose * M = 1) {z : 𝔼} (hz : z ≠ 0) :
    twistDirac M (twistFund M) z = 0 := by
  rw [twistDirac_twistFund M M hz, sum_twistGen_mul_self h, twistVec_mul_self h,
    Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul,
    ← add_smul, rpow_combination hz, zero_smul, smul_zero]

/-- **`E_M ∂_N + E_N ∂_M = 0`** off the origin, for `MᵀN + NᵀM = 0`. -/
theorem twistRightDirac_twistFund_add {M N : 𝕄at} (h : M.transpose * N + N.transpose * M = 0)
    {z : 𝔼} (hz : z ≠ 0) :
    twistRightDirac N (twistFund M) z + twistRightDirac M (twistFund N) z = 0 := by
  rw [twistRightDirac_twistFund M N hz, twistRightDirac_twistFund N M hz, ← smul_add,
    add_add_add_comm, ← smul_add, ← smul_add, ← Finset.sum_add_distrib, sum_twistGen_mul_add,
    trace_eq_zero_of_add h, twistVec_mul_add, dotProduct_mulVec_eq_zero h]
  simp

/-- **`∂_N E_M + ∂_M E_N = 0`** off the origin, for `MᵀN + NᵀM = 0`. -/
theorem twistDirac_twistFund_add {M N : 𝕄at} (h : M.transpose * N + N.transpose * M = 0)
    {z : 𝔼} (hz : z ≠ 0) :
    twistDirac N (twistFund M) z + twistDirac M (twistFund N) z = 0 := by
  have h' : N.transpose * M + M.transpose * N = 0 := (add_comm _ _).trans h
  rw [twistDirac_twistFund M N hz, twistDirac_twistFund N M hz, ← smul_add,
    add_add_add_comm, ← smul_add, ← smul_add, ← Finset.sum_add_distrib, sum_twistGen_mul_add,
    trace_eq_zero_of_add h', twistVec_mul_add, dotProduct_mulVec_eq_zero h']
  simp

end Kernel

/-! ## The divergence theorem on a domain with a hole -/

section Hole

variable {m : ℕ} (D : SmoothDomain m) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [CompleteSpace V]

/-- **The divergence theorem on `Ω⁺` with a ball removed**: for `F` of class `C¹` off `z₀` near
`{ρ ≤ 0}` and `B̄(z₀, ε) ⊆ Ω⁺`,
`∫_{Ω⁺ ∖ B(z₀, ε)} div F = ∫ F(ζ) ν(ζ) dσ − ε^{m−1} ∫ F(z₀ + εω) ω dσ(ω)`: the divergence theorem
on `Ω⁺` and on the ball for `(1 − χ) F`, `χ` a bump equal to `1` near `z₀`. -/
theorem integral_inner_sdiff_ball_ballDiv (hm : 0 < m)
    {F : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] V}
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsOpen U) (hsub : {x | D.ρ x ≤ 0} ⊆ U)
    {z₀ : EuclideanSpace ℝ (Fin m)} (hF : ContDiffOn ℝ 1 F (U \ {z₀})) {ε : ℝ} (hε : 0 < ε)
    (hz : closedBall z₀ ε ⊆ D.inner) :
    ∫ x in D.inner \ ball z₀ ε, ballDiv F x =
      ∫ ζ, F ζ (D.normal ζ) ∂D.surfaceMeasure - sphereFlux (fun y => F (z₀ + y)) ε := by
  let χ : ContDiffBump z₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  set G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] V :=
    fun x => (1 - χ x) • F x
  have hFG : ∀ x, ε / 2 < dist x z₀ → G =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const) |>.mem_nhds hx]
      with y hy
    have h0 : χ y = 0 := χ.zero_of_le_dist (show ε / 2 ≤ dist y z₀ from le_of_lt hy)
    simp only [G, h0, sub_zero, one_smul]
  have hG : ContDiffOn ℝ 1 G U := by
    intro x hx
    by_cases hx0 : x ∈ ball z₀ (ε / 4)
    · have hev : G =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isOpen_ball.mem_nhds hx0] with y hy
        simp only [G, χ.one_of_mem_closedBall (ball_subset_closedBall hy), sub_self, zero_smul]
      exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
    · have hxz : x ≠ z₀ := fun h => hx0 (h ▸ mem_ball_self (by positivity))
      have hxU : U \ {z₀} ∈ 𝓝 x := (hU.sdiff isClosed_singleton).mem_nhds ⟨hx, hxz⟩
      exact ((contDiffAt_const.sub χ.contDiffAt).smul (hF.contDiffAt hxU)).contDiffWithinAt
  have hin : D.inner ⊆ {x | D.ρ x ≤ 0} := fun x (hx : D.ρ x < 0) => le_of_lt hx
  have hzU : closedBall z₀ ε ⊆ U := hz.trans (hin.trans hsub)
  have h1 := integral_inner_ballDiv D hU hsub hG
  have h2 := integral_ball_ballDiv_center hm hU hG z₀ hε hzU
  have hint : IntegrableOn (ballDiv G) D.inner :=
    (((continuousOn_ballDiv hU hG).mono hsub).integrableOn_compact (D.isCompact_le zero_le_one)
      ).mono_set hin
  have hsub' : ball z₀ ε ⊆ D.inner := ball_subset_closedBall.trans hz
  have heq : ∫ x in D.inner \ ball z₀ ε, ballDiv F x = ∫ x in D.inner \ ball z₀ ε, ballDiv G x := by
    refine setIntegral_congr_fun (D.isOpen_inner.measurableSet.diff measurableSet_ball)
      fun x hx => ?_
    have hd : ε / 2 < dist x z₀ := by
      have := hx.2; rw [mem_ball, not_lt] at this; linarith
    simp only [ballDiv, (hFG x hd).fderiv_eq]
  rw [heq, setIntegral_sdiff measurableSet_ball hint hsub', h1, h2]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [D.ae_mem_boundary] with ζ hζ
    have hd : ε / 2 < dist ζ z₀ := by
      have hnot : ζ ∉ closedBall z₀ ε := fun h => by
        have h' : D.ρ ζ < 0 := hz h
        have h'' : D.ρ ζ = 0 := hζ
        linarith
      rw [mem_closedBall, not_le] at hnot
      linarith
    have h0 : χ ζ = 0 := χ.zero_of_le_dist (show ε / 2 ≤ _ from hd.le)
    simp only [G, h0, sub_zero, one_smul]
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    have hd : ε / 2 < dist (z₀ + ε • (u : EuclideanSpace ℝ (Fin m))) z₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hε.le,
        norm_coe_unitSphere, mul_one]
      linarith
    have h0 : χ (z₀ + ε • (u : EuclideanSpace ℝ (Fin m))) = 0 :=
      χ.zero_of_le_dist (show ε / 2 ≤ _ from hd.le)
    simp only [G, h0, sub_zero, one_smul]

end Hole

/-! ## The twisted Stokes theorem -/

section Stokes

/-- `v ↦ N v` on `EuclideanSpace`, read in the coordinates `EuclideanPoint`. -/
def twistCLM (N : 𝕄at) : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (𝔢).symm.toContinuousLinearMap.comp
    ((LinearMap.toContinuousLinearMap (Matrix.toLin' N)).comp (𝔢).toContinuousLinearMap)

private theorem euclideanSpaceEquiv_twistCLM (N : 𝕄at) (v : EuclideanSpace ℝ (Fin (n + 1))) :
    𝔢 (twistCLM N v) = N.mulVec (𝔢 v) := by
  simp [twistCLM, Matrix.toLin'_apply]

/-- Precomposition with `twistCLM N` on operator fields. -/
def twistPrecomp (N : 𝕄at) :
    (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1)) :=
  (ContinuousLinearMap.compL ℝ _ _ _).flip (twistCLM N)

private theorem twistPrecomp_apply (N : 𝕄at)
    (L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1))
    (v : EuclideanSpace ℝ (Fin (n + 1))) : twistPrecomp N L v = L (twistCLM N v) := rfl

/-- The twisted field `v ↦ g(y) X_N(v) f(y)`, in coordinates. -/
def twistField (N : 𝕄at) (g f : 𝔼 → 𝔸) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  twistPrecomp N (mulFieldBilin n (cliffordCoordinates g (𝔢 y)) (cliffordCoordinates f (𝔢 y)))

private theorem twistField_apply (N : 𝕄at) (g f : 𝔼 → 𝔸) (y v : EuclideanSpace ℝ (Fin (n + 1))) :
    twistField N g f y v = 𝔈 (g (𝔢 y) * twistVec N (𝔢 v) * f (𝔢 y)) := by
  simp [twistField, twistPrecomp_apply, mulFieldBilin_apply, euclideanSpaceEquiv_twistCLM,
    twistVec, cliffordVectorCoord_apply, cliffordMulCoord_apply]

private theorem twistVec_single (N : 𝕄at) (i : Fin (n + 1)) :
    twistVec N (𝔢 (EuclideanSpace.single i 1)) = twistGen N i := by
  rw [twistVec, twistGen, euclideanSpaceEquiv_single]
  congr 1
  funext a
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- **The divergence of the twisted field** `v ↦ g X_N(v) f` is `(g ∂_N) f + g (∂_N f)`. -/
private theorem ballDiv_twistField (N : 𝕄at) {g f : 𝔼 → 𝔸} {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) (𝔢 y))
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) (𝔢 y)) :
    ballDiv (twistField N g f) y =
      cliffordCoordinates (fun x => twistRightDirac N g x * f x + g x * twistDirac N f x)
        (𝔢 y) := by
  have he : HasFDerivAt (fun y => 𝔢 y) (𝔢).toContinuousLinearMap y :=
    (𝔢).toContinuousLinearMap.hasFDerivAt
  have hG := hg.hasFDerivAt.comp y he
  have hF := hf.hasFDerivAt.comp y he
  have h : HasFDerivAt (fun y => mulFieldBilin n (cliffordCoordinates g (𝔢 y))
      (cliffordCoordinates f (𝔢 y))) _ y := (mulFieldBilin n).hasFDerivAt_of_bilinear hG hF
  have h' : HasFDerivAt (twistField N g f) _ y := (twistPrecomp N).hasFDerivAt.comp y h
  rw [ballDiv, h'.fderiv]
  have h1 : ∀ i, fderiv ℝ (cliffordCoordinates f) (𝔢 y) (Pi.single i 1) =
      𝔈 (smoothPartial i f (𝔢 y)) := fun i => by
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i f _ hf,
      cliffordCoordinates_apply]
  have h2 : ∀ i, fderiv ℝ (cliffordCoordinates g) (𝔢 y) (Pi.single i 1) =
      𝔈 (smoothPartial i g (𝔢 y)) := fun i => by
    rw [← standardBasisVector, ← cliffordCoordinates_smoothPartial_apply i g _ hg,
      cliffordCoordinates_apply]
  simp only [ContinuousLinearMap.comp_apply, twistPrecomp_apply, add_apply,
    ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearEquiv.coe_coe, euclideanSpaceEquiv_single,
    h1, h2, mulFieldBilin_apply, cliffordVectorCoord_apply]
  have h3 : ∀ i, CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
      (𝔢 (twistCLM N (EuclideanSpace.single i 1))) = twistGen N i := fun i => by
    rw [euclideanSpaceEquiv_twistCLM]; exact twistVec_single N i
  simp only [h3, cliffordCoordinates_apply, cliffordMulCoord_apply, ← map_add, ← map_sum]
  congr 1
  simp only [twistRightDirac, twistDirac, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib, mul_assoc]
  exact add_comm _ _

private theorem contDiffOn_twistField (N : 𝕄at) {g f : 𝔼 → 𝔸} {U : Set 𝔼}
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    ContDiffOn ℝ 1 (twistField N g f) (𝔢 ⁻¹' U) :=
  (twistPrecomp N).contDiff.comp_contDiffOn (contDiffOn_mulFieldBilin_comp hg hf)

variable (D : SmoothDomain (n + 1))

/-- **The twisted Clifford–Stokes theorem** for any real matrix `N`:
`∫_{∂Γ} g ν_N f dS = ∫_Γ ((g ∂_N) f + g (∂_N f)) dV` for `g`, `f` of class `C¹` near
`closure Γ⁺`. -/
theorem twistFlux_eq_integral_inner (N : 𝕄at) {g f : 𝔼 → 𝔸} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (g (𝔢 ζ) * twistNormal D N ζ * f (𝔢 ζ)) ∂D.surfaceMeasure =
      ∫ x in domainInner D, 𝔈 (twistRightDirac N g x * f x + g x * twistDirac N f x) := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hsub' : {x | D.ρ x ≤ 0} ⊆ 𝔢 ⁻¹' U := fun x hx => hsub (by
    rw [closure_domainInner]; simpa using hx)
  have h := integral_inner_ballDiv D hU' hsub' (contDiffOn_twistField N hg hf)
  simp only [twistField_apply] at h
  unfold twistNormal
  rw [← h]
  refine (setIntegral_congr_fun D.isOpen_inner.measurableSet fun x hx => ?_).trans
    (setIntegral_euclideanSpaceEquiv _ D.inner)
  have hx' : 𝔢 x ∈ U := hsub' (le_of_lt (show D.ρ x < 0 from hx))
  exact ballDiv_twistField N
    (((show ContDiffOn ℝ 1 _ U from hg).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)
    (((show ContDiffOn ℝ 1 _ U from hf).contDiffAt (hU.mem_nhds hx')).differentiableAt one_ne_zero)

/-- **The twisted flux through the sphere** `∫_{|x − c| = R} g ν_N f dS =
R^n ∫_{Sⁿ} g(c + Rω) X_N(ω) f(c + Rω) dσ(ω)`, `ν` the outward normal of the ball, in
coordinates. -/
def twistSphereFlux (c : 𝔼) (R : ℝ) (N : 𝕄at) (g f : 𝔼 → 𝔸) :
    EuclideanCliffordCoordinates (n + 1) :=
  ∫ u, R ^ n • 𝔈 (g (c + R • 𝔢 u) * twistVec N (𝔢 u) * f (c + R • 𝔢 u)) ∂sphereMeasure (n + 1)

/-- **The twisted Stokes theorem on `Γ⁺ ∖ B(Y, ε)`**, `g`, `f` of class `C¹` off `Y`:
`∫_{∂Γ} g ν_N f dS − ∫_{∂B(Y,ε)} g ν_N f dS = ∫_{Γ ∖ B(Y, ε)} ((g ∂_N) f + g (∂_N f)) dV`. -/
theorem twistFlux_sub_twistSphereFlux_eq_integral (N : 𝕄at) {g f : 𝔼 → 𝔸} {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {Y : 𝔼} {ε : ℝ} (hε : 0 < ε)
    (hY : euclideanClosedBall Y ε ⊆ domainInner D) (hg : CliffordContDiffOn 1 g (U \ {Y}))
    (hf : CliffordContDiffOn 1 f (U \ {Y})) :
    ∫ ζ, 𝔈 (g (𝔢 ζ) * twistNormal D N ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
        twistSphereFlux Y ε N g f =
      ∫ x in domainInner D \ euclideanBall Y ε,
        𝔈 (twistRightDirac N g x * f x + g x * twistDirac N f x) := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hsub' : {x | D.ρ x ≤ 0} ⊆ 𝔢 ⁻¹' U := fun x hx => hsub (by
    rw [closure_domainInner]; simpa using hx)
  have hpre : 𝔢 ⁻¹' (U \ {Y}) = 𝔢 ⁻¹' U \ {(𝔢).symm Y} := by
    ext x; simp [ContinuousLinearEquiv.eq_symm_apply]
  have hF := contDiffOn_twistField N hg hf
  rw [hpre] at hF
  have hz : closedBall ((𝔢).symm Y) ε ⊆ D.inner := fun x hx => by
    have := hY (mem_euclideanClosedBall_iff.2 hx)
    simpa [domainInner] using this
  have h := integral_inner_sdiff_ball_ballDiv D (Nat.succ_pos n) hU' hsub' hF hε hz
  simp only [twistField_apply] at h
  have hvol : ∫ x in D.inner \ ball ((𝔢).symm Y) ε, ballDiv (twistField N g f) x =
      ∫ x in (𝔢).symm ⁻¹' (D.inner \ ball ((𝔢).symm Y) ε),
        𝔈 (twistRightDirac N g x * f x + g x * twistDirac N f x) := by
    refine (setIntegral_congr_fun (D.isOpen_inner.measurableSet.diff measurableSet_ball)
      fun x hx => ?_).trans (setIntegral_euclideanSpaceEquiv _ _)
    · have hxU : 𝔢 x ∈ U \ {Y} := by
        refine ⟨hsub' (le_of_lt (show D.ρ x < 0 from hx.1)), fun h => hx.2 ?_⟩
        rw [← h]; simp [hε]
      have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
      exact ballDiv_twistField N
        (((show ContDiffOn ℝ 1 _ _ from hg).contDiffAt (hUY.mem_nhds hxU)).differentiableAt
          one_ne_zero)
        (((show ContDiffOn ℝ 1 _ _ from hf).contDiffAt (hUY.mem_nhds hxU)).differentiableAt
          one_ne_zero)
  have hset : (𝔢).symm ⁻¹' (D.inner \ ball ((𝔢).symm Y) ε) =
      domainInner D \ euclideanBall Y ε := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff, domainInner]
    rw [← mem_euclideanBall_iff (c := Y), ContinuousLinearEquiv.apply_symm_apply]
  rw [hset] at hvol
  rw [← hvol, h, twistSphereFlux, sphereFlux, Nat.add_sub_cancel]
  unfold twistNormal
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [twistField_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

end Stokes

/-! ## The sphere limits -/

section Sphere

private theorem twistVec_smul (M : 𝕄at) (r : ℝ) (v : Fin (n + 1) → ℝ) :
    twistVec M (r • v) = r • twistVec M v := by
  rw [twistVec, twistVec, Matrix.mulVec_smul, map_smul]

/-- On the sphere of radius `ε`, `ε^n E_M(εω) = −a⁻¹ X_M(ω)`. -/
private theorem twistFund_smul_sphere (M : 𝕄at) {ε : ℝ} (hε : 0 < ε) (u : unitSphere (n + 1)) :
    ε ^ n • twistFund M (ε • 𝔢 u) = (-(sphereArea (n + 1))⁻¹) • twistVec M (𝔢 u) := by
  rw [twistFund_eq, euclideanNormSq_rpow_neg_natCast_div_two,
    euclideanNorm_smul_euclideanSpaceEquiv hε.le, twistVec_smul, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- **A sphere integral of a function continuous at the centre**: for a bilinear `L`, a continuous
`A` on the sphere and `h` continuous near `Y`,
`∫ L(A(ω), h(Y + εω)) dσ(ω) → ∫ L(A(ω), h(Y)) dσ(ω)` as `ε → 0⁺`. -/
private theorem tendsto_sphere_integral_bilin
    (L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1))
    {A : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1)} (hA : Continuous A)
    {h : 𝔼 → 𝔸} {U : Set 𝔼} (hU : IsOpen U) {Y : 𝔼} (hYU : Y ∈ U)
    (hh : ContinuousOn (cliffordCoordinates h) U) :
    Tendsto (fun ε : ℝ => ∫ u, L (A u) (cliffordCoordinates h (Y + ε • 𝔢 u)) ∂sphereMeasure (n + 1))
      (𝓝[>] 0) (𝓝 (∫ u, L (A u) (cliffordCoordinates h Y) ∂sphereMeasure (n + 1))) := by
  obtain ⟨ρ, hρ, hball⟩ := exists_euclideanClosedBall_subset hU hYU
  obtain ⟨C, hC⟩ := (isCompact_euclideanClosedBall Y ρ).exists_bound_of_continuousOn
    (hh.mono hball)
  have hmem : ∀ ε : ℝ, 0 < ε → ε < ρ → ∀ u : unitSphere (n + 1),
      Y + ε • 𝔢 u ∈ euclideanClosedBall Y ρ := fun ε hε hερ u => by
    change euclideanNorm _ ≤ ρ
    rw [add_sub_cancel_left, euclideanNorm_smul_euclideanSpaceEquiv hε.le]
    exact hερ.le
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 ρ := Ioo_mem_nhdsGT hρ
  have hcont : ∀ ε ∈ Ioo (0 : ℝ) ρ,
      Continuous fun u : unitSphere (n + 1) => L (A u) (cliffordCoordinates h (Y + ε • 𝔢 u)) := by
    intro ε hε
    have hp : Continuous fun u : unitSphere (n + 1) => Y + ε • 𝔢 u := by fun_prop
    have hH := hh.comp_continuous hp fun u => hball (hmem ε hε.1 hε.2 u)
    exact (L.continuous.comp hA).clm_apply hH
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖L‖ * ‖A u‖ * C) ?_ ?_ ?_ ?_
  · filter_upwards [hev] with ε hε
    exact (hcont ε hε).aestronglyMeasurable
  · filter_upwards [hev] with ε hε
    refine Eventually.of_forall fun u => ?_
    refine (L.le_opNorm₂ _ _).trans ?_
    gcongr
    exact hC _ (hmem ε hε.1 hε.2 u)
  · exact integrable_sphereMeasure_of_continuous ((continuous_const.mul hA.norm).mul
      continuous_const)
  · refine Eventually.of_forall fun u => ?_
    have h0 : ContinuousAt (cliffordCoordinates h) Y := hh.continuousAt (hU.mem_nhds hYU)
    have hp : Tendsto (fun ε : ℝ => Y + ε • 𝔢 u) (𝓝 0) (𝓝 Y) := by
      have : Continuous fun ε : ℝ => Y + ε • 𝔢 u := by fun_prop
      simpa using this.tendsto 0
    exact ((L (A u)).continuous.tendsto _).comp ((h0.tendsto.comp hp).mono_left
      nhdsWithin_le_nhds)

/-- `∫_{Sⁿ} −a⁻¹ X_M(ω) X_N(ω) dσ(ω) = C_{MN}`, by the second moments
`∫ ω_b ω_c dσ = δ_{bc} a/(n+1)`. -/
private theorem integral_sphere_twistVec_mul (M N : 𝕄at) :
    ∫ u, 𝔈 ((-(sphereArea (n + 1))⁻¹) • (twistVec M (𝔢 u) * twistVec N (𝔢 u)))
      ∂sphereMeasure (n + 1) = 𝔈 (sphereConst M N) := by
  have ha : sphereArea (n + 1) ≠ 0 := (sphereArea_pos (Nat.succ_pos n)).ne'
  have e : ∀ u : unitSphere (n + 1),
      𝔈 ((-(sphereArea (n + 1))⁻¹) • (twistVec M (𝔢 u) * twistVec N (𝔢 u))) =
        ∑ b, ∑ c, ((u : EuclideanSpace ℝ (Fin (n + 1))) b * (u : EuclideanSpace ℝ (Fin (n + 1))) c)
          • ((-(sphereArea (n + 1))⁻¹) • 𝔈 (twistGen M b * twistGen N c)) := fun u => by
    rw [twistVec_eq_sum, twistVec_eq_sum, Finset.sum_mul_sum]
    simp only [smul_mul_smul_comm, Finset.smul_sum, map_sum, map_smul,
      euclideanSpaceEquiv_apply_coord]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [smul_comm]
  have hint : ∀ b c : Fin (n + 1), Integrable (fun u : unitSphere (n + 1) =>
      ((u : EuclideanSpace ℝ (Fin (n + 1))) b * (u : EuclideanSpace ℝ (Fin (n + 1))) c) •
        ((-(sphereArea (n + 1))⁻¹) • 𝔈 (twistGen M b * twistGen N c))) (sphereMeasure (n + 1)) :=
    fun b c => (integrable_sphereMeasure_of_continuous (by fun_prop)).smul_const _
  rw [integral_congr_ae (Eventually.of_forall e), integral_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => hint b c]
  simp only [integral_finsetSum _ fun c _ => hint _ c, integral_smul_const,
    integral_sphere_coord_mul_coord (Nat.succ_pos n), ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [sphereConst, map_smul, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul]
  congr 1
  push_cast
  field_simp

/-- **The sphere limit with the kernel on the left**:
`∫_{∂B(Y,ε)} E_M(x − Y) ν_N(x) h(x) dS(x) → C_{MN} h(Y)` as `ε → 0⁺`, for `h` continuous near
`Y`. -/
theorem tendsto_twistSphereFlux_twistFund_left (M N : 𝕄at) {h : 𝔼 → 𝔸} {U : Set 𝔼}
    (hU : IsOpen U) {Y : 𝔼} (hYU : Y ∈ U) (hh : ContinuousOn (cliffordCoordinates h) U) :
    Tendsto (fun ε => twistSphereFlux Y ε N (fun x => twistFund M (x - Y)) h) (𝓝[>] 0)
      (𝓝 (𝔈 (sphereConst M N * h Y))) := by
  set A : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun u =>
    𝔈 ((-(sphereArea (n + 1))⁻¹) • (twistVec M (𝔢 u) * twistVec N (𝔢 u)))
  have hA : Continuous A := by
    simp only [A, twistVec_eq_sum, Finset.sum_mul_sum, smul_mul_smul_comm, map_smul, map_sum,
      euclideanSpaceEquiv_apply_coord]
    fun_prop
  have hT := tendsto_sphere_integral_bilin 𝕄 hA hU hYU hh
  have hlim : ∫ u, 𝕄 (A u) (cliffordCoordinates h Y) ∂sphereMeasure (n + 1) =
      𝔈 (sphereConst M N * h Y) := by
    rw [← cliffordMulCoord_apply, ← integral_sphere_twistVec_mul M N]
    exact ((𝕄).flip (cliffordCoordinates h Y)).integral_comp_comm
      (integrable_sphereMeasure_of_continuous hA)
  rw [hlim] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [twistSphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [A, cliffordCoordinates_apply, cliffordMulCoord_apply]
  conv_rhs => rw [add_sub_cancel_left, ← map_smul, ← smul_mul_assoc, ← smul_mul_assoc,
    twistFund_smul_sphere M hε u]
  simp only [smul_mul_assoc, mul_assoc]

/-- **The sphere limit with the kernel on the right**:
`∫_{∂B(Y,ε)} h(x) ν_N(x) E_M(x − Y) dS(x) → h(Y) C_{NM}` as `ε → 0⁺`, for `h` continuous near
`Y`. -/
private theorem tendsto_twistSphereFlux_twistFund_right (M N : 𝕄at) {h : 𝔼 → 𝔸} {U : Set 𝔼}
    (hU : IsOpen U) {Y : 𝔼} (hYU : Y ∈ U) (hh : ContinuousOn (cliffordCoordinates h) U) :
    Tendsto (fun ε => twistSphereFlux Y ε N h (fun x => twistFund M (x - Y))) (𝓝[>] 0)
      (𝓝 (𝔈 (h Y * sphereConst N M))) := by
  set A : unitSphere (n + 1) → EuclideanCliffordCoordinates (n + 1) := fun u =>
    𝔈 ((-(sphereArea (n + 1))⁻¹) • (twistVec N (𝔢 u) * twistVec M (𝔢 u)))
  have hA : Continuous A := by
    simp only [A, twistVec_eq_sum, Finset.sum_mul_sum, smul_mul_smul_comm, map_smul, map_sum,
      euclideanSpaceEquiv_apply_coord]
    fun_prop
  have hT := tendsto_sphere_integral_bilin (𝕄).flip hA hU hYU hh
  have hlim : ∫ u, (𝕄).flip (A u) (cliffordCoordinates h Y) ∂sphereMeasure (n + 1) =
      𝔈 (h Y * sphereConst N M) := by
    simp only [ContinuousLinearMap.flip_apply, cliffordCoordinates_apply]
    rw [← cliffordMulCoord_apply, ← integral_sphere_twistVec_mul N M]
    exact ((𝕄) (cliffordCoordinates h Y)).integral_comp_comm
      (integrable_sphereMeasure_of_continuous hA)
  rw [hlim] at hT
  refine hT.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [twistSphereFlux]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [A, ContinuousLinearMap.flip_apply, cliffordCoordinates_apply, cliffordMulCoord_apply]
  conv_rhs => rw [add_sub_cancel_left, ← map_smul, ← mul_smul_comm, mul_assoc,
    twistFund_smul_sphere M hε u]
  simp only [mul_smul_comm]

end Sphere

/-! ## Regularity of the twisted kernels -/

section Regularity

/-- `E_M = −½ ∑_b (E e_b c_b^M + e_b E c_b^M)`, from `E e_b + e_b E = 2 a⁻¹ x_b |x|^{−n−1}`. -/
private theorem twistFund_eq_fundamentalSolution (M : 𝕄at) (z : 𝔼) :
    twistFund M z = ∑ b, (-(1 / 2 : ℝ)) • (fundamentalSolution (n + 1) z *
      (ι (standardBasisVector b) * twistGen M b) +
        ι (standardBasisVector b) * (fundamentalSolution (n + 1) z * twistGen M b)) := by
  have key : ∀ b, fundamentalSolution (n + 1) z * ι (standardBasisVector b) +
      ι (standardBasisVector b) * fundamentalSolution (n + 1) z =
        (2 * ((sphereMeasure (n + 1)).real univ)⁻¹ * cauchyKernelCoeff (n + 1) b z) • (1 : 𝔸) :=
    fun b => by
    simp only [fundamentalSolution, cauchyKernel, Finset.smul_sum, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add,
      ι_mul_ι_add_ι_mul_ι]
    have hd : ∀ j, dotProduct (standardBasisVector (n := n + 1) j) (standardBasisVector b) =
        if j = b then 1 else 0 := fun j => by
      simp [standardBasisVector, dotProduct, Pi.single_apply, eq_comm]
    simp only [hd, Algebra.algebraMap_eq_smul_one, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, smul_smul]
    congr 1
    ring
  rw [twistFund]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul, key, smul_mul_assoc, one_mul, smul_smul]
  congr 1
  ring

/-- The linear map `𝔈 E ↦ 𝔈 E_M` of `twistFund_eq_fundamentalSolution`. -/
def twistFundCLM (M : 𝕄at) :
    EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
  ∑ b, (-(1 / 2 : ℝ)) • ((𝕄).flip (𝔈 (ι (standardBasisVector b) * twistGen M b)) +
    ((𝕄) (𝔈 (ι (standardBasisVector b)))).comp ((𝕄).flip (𝔈 (twistGen M b))))

/-- The coordinates of `E_M` are the image of those of `E` under `twistFundCLM M`. -/
theorem cliffordCoordinates_twistFund (M : 𝕄at) (z : 𝔼) :
    𝔈 (twistFund M z) = twistFundCLM M (𝔈 (fundamentalSolution (n + 1) z)) := by
  rw [twistFund_eq_fundamentalSolution, twistFundCLM]
  simp [map_sum, map_smul, cliffordMulCoord_apply]

/-- `x ↦ E_M(x − Y)` is of class `C¹` off `Y`. -/
theorem cliffordContDiffOn_twistFund_sub (M : 𝕄at) (Y : 𝔼) :
    CliffordContDiffOn 1 (fun x => twistFund M (x - Y)) {Y}ᶜ := by
  unfold CliffordContDiffOn
  have h : cliffordCoordinates (fun x => twistFund M (x - Y)) =
      fun x => twistFundCLM M
        (cliffordCoordinates (fun y => fundamentalSolution (n + 1) (y - Y)) x) := by
    funext x; simp [cliffordCoordinates_apply, cliffordCoordinates_twistFund]
  rw [h]
  exact (twistFundCLM M).contDiff.comp_contDiffOn
    (cliffordContDiffOn_fundamentalSolution_sub_const Y)

/-- `x ↦ E_M(x − Y) F(x)` is integrable on a compact set where `F` is continuous. -/
theorem integrableOn_twistFund_sub_mul (M : 𝕄at) {Y : 𝔼} {F : 𝔼 → 𝔸} {K : Set 𝔼}
    (hK : IsCompact K) (hF : ContinuousOn (cliffordCoordinates F) K) :
    IntegrableOn (fun x => 𝔈 (twistFund M (x - Y) * F x)) K := by
  have e : ∀ x, 𝔈 (twistFund M (x - Y) * F x) = ∑ b, (-(1 / 2 : ℝ)) •
      (𝔈 (fundamentalSolution (n + 1) (x - Y) *
        (ι (standardBasisVector b) * twistGen M b * F x)) +
        𝕄 (𝔈 (ι (standardBasisVector b))) (𝔈 (fundamentalSolution (n + 1) (x - Y) *
          (twistGen M b * F x)))) := fun x => by
    rw [twistFund_eq_fundamentalSolution, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_mul_assoc, map_smul, add_mul, map_add, cliffordMulCoord_apply]
    simp only [mul_assoc]
  have hc : ∀ c : 𝔸, ContinuousOn (cliffordCoordinates fun x => c * F x) K := fun c =>
    (((𝕄) (𝔈 c)).continuous.comp_continuousOn hF).congr fun x _ => by
      simp [cliffordCoordinates_apply, cliffordMulCoord_apply]
  simp only [e]
  refine integrable_finsetSum _ fun b _ => ?_
  have h1 := integrableOn_fundamentalSolution_sub_mul (x := Y) hK
    (hc (ι (standardBasisVector b) * twistGen M b))
  have h2 := ((𝕄) (𝔈 (ι (standardBasisVector b)))).integrable_comp
      (integrableOn_fundamentalSolution_sub_mul (x := Y) hK (hc (twistGen M b)))
  exact (h1.add h2).smul (-(1 / 2 : ℝ))

private theorem integrableOn_bilin {K : Set 𝔼} (hK : IsCompact K)
    (L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      EuclideanCliffordCoordinates (n + 1))
    {Φ G : 𝔼 → EuclideanCliffordCoordinates (n + 1)} (hΦ : IntegrableOn Φ K)
    (hG : ContinuousOn G K) : IntegrableOn (fun x => L (G x) (Φ x)) K := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hG
  have hmeas := L.aestronglyMeasurable_comp₂ (hG.aestronglyMeasurable hK.measurableSet)
    hΦ.aestronglyMeasurable
  refine Integrable.mono' (hΦ.norm.const_mul (‖L‖ * C)) hmeas ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  refine (L.le_opNorm₂ _ _).trans ?_
  gcongr
  exact hC y hy

/-- `x ↦ F(x) E_M(x − Y)` is integrable on a compact set where `F` is continuous. -/
private theorem integrableOn_mul_twistFund_sub (M : 𝕄at) {Y : 𝔼} {F : 𝔼 → 𝔸} {K : Set 𝔼}
    (hK : IsCompact K) (hF : ContinuousOn (cliffordCoordinates F) K) :
    IntegrableOn (fun x => 𝔈 (F x * twistFund M (x - Y))) K := by
  have hE := integrableOn_fundamentalSolution_sub_mul (x := Y) (g := fun _ => (1 : 𝔸)) hK
    continuousOn_const
  simp only [mul_one, cliffordCoordinates_apply] at hE
  have h := integrableOn_bilin hK 𝕄 ((twistFundCLM M).integrable_comp hE) hF
  refine h.congr_fun (fun x _ => ?_) hK.measurableSet
  simp only [cliffordCoordinates_apply, ← cliffordCoordinates_twistFund,
    cliffordMulCoord_apply]

private theorem continuousOn_coord_smoothPartial {f : 𝔼 → 𝔸} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) (i : Fin (n + 1)) :
    ContinuousOn (fun x => 𝔈 (smoothPartial i f x)) U := by
  have hg : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hd := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (hd.clm_apply continuousOn_const).congr fun x hx =>
    cliffordCoordinates_smoothPartial_apply i f x
      ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)

/-- `∂_N f` is continuous where `f` is of class `C¹`. -/
theorem continuousOn_coord_twistDirac (N : 𝕄at) {f : 𝔼 → 𝔸} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun x => 𝔈 (twistDirac N f x)) U := by
  simp only [twistDirac, map_sum]
  exact continuousOn_finsetSum _ fun b _ =>
    continuousOn_coord_mul continuousOn_const (continuousOn_coord_smoothPartial hU hf b)

/-- `f ∂_N` is continuous where `f` is of class `C¹`. -/
theorem continuousOn_coord_twistRightDirac (N : 𝕄at) {f : 𝔼 → 𝔸} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun x => 𝔈 (twistRightDirac N f x)) U := by
  simp only [twistRightDirac, map_sum]
  exact continuousOn_finsetSum _ fun b _ =>
    continuousOn_coord_mul (continuousOn_coord_smoothPartial hU hf b) continuousOn_const

private theorem smoothPartial_real_smul' (c : ℝ) (f : 𝔼 → 𝔸) (i : Fin (n + 1)) (x : 𝔼) :
    smoothPartial i (fun y => c • f y) x = c • smoothPartial i f x := by
  apply (𝔈).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, map_smul]
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field']

/-- The right twisted Dirac operator is `ℝ`-homogeneous. -/
theorem twistRightDirac_real_smul (N : 𝕄at) (c : ℝ) (f : 𝔼 → 𝔸) (x : 𝔼) :
    twistRightDirac N (fun y => c • f y) x = c • twistRightDirac N f x := by
  simp only [twistRightDirac, smoothPartial_real_smul', smul_mul_assoc, Finset.smul_sum]

/-- The twisted Dirac operator is `ℝ`-homogeneous. -/
theorem twistDirac_real_smul (N : 𝕄at) (c : ℝ) (f : 𝔼 → 𝔸) (x : 𝔼) :
    twistDirac N (fun y => c • f y) x = c • twistDirac N f x := by
  simp only [twistDirac, smoothPartial_real_smul', mul_smul_comm, Finset.smul_sum]

/-- The right twisted Dirac operator commutes with translations. -/
theorem twistRightDirac_comp_sub (N : 𝕄at) (f : 𝔼 → 𝔸) (Y x : 𝔼) :
    twistRightDirac N (fun y => f (y - Y)) x = twistRightDirac N f (x - Y) := by
  simp only [twistRightDirac, smoothPartial_comp_sub_const]

/-- The twisted Dirac operator commutes with translations. -/
theorem twistDirac_comp_sub (N : 𝕄at) (f : 𝔼 → 𝔸) (Y x : 𝔼) :
    twistDirac N (fun y => f (y - Y)) x = twistDirac N f (x - Y) := by
  simp only [twistDirac, smoothPartial_comp_sub_const]

end Regularity

/-! ## The twisted Borel–Pompeiu formula -/

section BorelPompeiu

variable (D : SmoothDomain (n + 1))

/-- **Removing a shrinking ball**: `∫_{A ∖ B(Y, ε)} Φ → ∫_A Φ` as `ε → 0⁺` for `Φ` integrable on
`A`. -/
theorem tendsto_setIntegral_sdiff_euclideanBall {A : Set 𝔼}
    {Φ : 𝔼 → EuclideanCliffordCoordinates (n + 1)}
    (hΦ : IntegrableOn Φ A) (Y : 𝔼) :
    Tendsto (fun ε => ∫ x in A \ euclideanBall Y ε, Φ x) (𝓝[>] 0) (𝓝 (∫ x in A, Φ x)) := by
  have e : ∀ ε, ∫ x in A \ euclideanBall Y ε, Φ x = ∫ x in A, (euclideanBall Y ε)ᶜ.indicator Φ x :=
    fun ε => by
      rw [setIntegral_indicator (measurableSet_euclideanBall Y ε).compl, sdiff_eq]
  simp only [e]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖Φ x‖) ?_ ?_ hΦ.norm ?_
  · exact Eventually.of_forall fun ε =>
      (hΦ.indicator (measurableSet_euclideanBall Y ε).compl).aestronglyMeasurable
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun x => by
      rw [indicator]; split_ifs <;> simp
  · have hY : ∀ᵐ x ∂(volume.restrict A), x ≠ Y :=
      ae_restrict_of_ae (ae_iff.2 (by simp [measure_singleton]))
    filter_upwards [hY] with x hx
    have hpos : 0 < euclideanNorm (x - Y) := by
      rw [← norm_euclideanSpaceEquiv_symm]
      exact norm_pos_iff.2 (by simpa [sub_eq_zero] using hx)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    rw [indicator_of_mem]
    exact fun h => absurd (show euclideanNorm (x - Y) < ε from h) (not_lt.2 hε.2.le)

private theorem self_mem_euclideanBall {Y : 𝔼} {ε : ℝ} (hε : 0 < ε) : Y ∈ euclideanBall Y ε := by
  change euclideanNorm (Y - Y) < ε
  simp [euclideanNorm, euclideanNormSq, hε]

private theorem combine {V : Type*} [AddCommGroup V] {a b c d e f : V}
    (h1 : (a - c - e) + (b - d - f) = 0) (h2 : c + d = 0) : (a - e) + (b - f) = 0 := by
  have := congrArg₂ (· + ·) h1 h2
  simp only [add_zero] at this
  rw [← this]
  abel

private theorem eventually_closedBall_subset {Y : 𝔼} (hY : Y ∈ domainInner D) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ euclideanClosedBall Y ε ⊆ domainInner D := by
  obtain ⟨ρ, hρ, hball⟩ := exists_euclideanClosedBall_subset (isOpen_domainInner D) hY
  filter_upwards [Ioo_mem_nhdsGT hρ] with ε hε
  exact ⟨hε.1, fun x hx => hball (le_trans (show euclideanNorm (x - Y) ≤ ε from hx) hε.2.le)⟩

private theorem isCompact_closure_sdiff {Y : 𝔼} {ε : ℝ} :
    IsCompact (closure (domainInner D) \ euclideanBall Y ε) :=
  (isCompact_closure_domainInner D).diff (isOpen_euclideanBall Y ε)

/-- **The twisted Borel–Pompeiu formula on `Γ⁺`**: for `Y ∈ Γ⁺` and `h` of class `C¹` near
`closure Γ⁺`, `∫_{Γ ∖ B(Y, ε)} [E_M ∂_N](x − Y) h(x) dV` tends, as `ε → 0⁺`, to
`∫_{∂Γ} E_M(x − Y) ν_N(x) h(x) dS − C_{MN} h(Y) − ∫_Γ E_M(x − Y) ∂_N h(x) dV`. -/
theorem tendsto_twistBP_inner (M N : 𝕄at) {Y : 𝔼} (hY : Y ∈ domainInner D) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → 𝔸}
    (hh : CliffordContDiffOn 1 h U) :
    Tendsto (fun ε => ∫ x in domainInner D \ euclideanBall Y ε,
        𝔈 (twistRightDirac N (fun y => twistFund M (y - Y)) x * h x)) (𝓝[>] 0)
      (𝓝 (∫ ζ, 𝔈 (twistFund M (𝔢 ζ - Y) * twistNormal D N ζ * h (𝔢 ζ)) ∂D.surfaceMeasure -
        𝔈 (sphereConst M N * h Y) -
          ∫ x in domainInner D, 𝔈 (twistFund M (x - Y) * twistDirac N h x))) := by
  have hYU : Y ∈ U := hsub (subset_closure hY)
  have hK : CliffordContDiffOn 1 (fun x => twistFund M (x - Y)) (U \ {Y}) :=
    (cliffordContDiffOn_twistFund_sub M Y).mono fun x hx => hx.2
  have hh' : CliffordContDiffOn 1 h (U \ {Y}) := hh.mono sdiff_subset
  have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
  have hvolint : IntegrableOn (fun x => 𝔈 (twistFund M (x - Y) * twistDirac N h x))
      (domainInner D) :=
    (integrableOn_twistFund_sub_mul M (isCompact_closure_domainInner D)
      ((continuousOn_coord_twistDirac N hU hh).mono hsub)).mono_set subset_closure
  have hS := tendsto_twistSphereFlux_twistFund_left M N hU hYU hh.continuousOn
  have hV := tendsto_setIntegral_sdiff_euclideanBall hvolint Y
  refine ((tendsto_const_nhds.sub hS).sub hV).congr' ?_
  filter_upwards [eventually_closedBall_subset D hY] with ε ⟨hε, hball⟩
  have hstokes := twistFlux_sub_twistSphereFlux_eq_integral D N hU hsub hε hball hK hh'
  have hint1 : IntegrableOn (fun x => 𝔈 (twistRightDirac N (fun y => twistFund M (y - Y)) x * h x))
      (domainInner D \ euclideanBall Y ε) := by
    refine (ContinuousOn.integrableOn_compact (isCompact_closure_sdiff D) ?_).mono_set
      (sdiff_subset_sdiff_left subset_closure)
    refine continuousOn_coord_mul ((continuousOn_coord_twistRightDirac N hUY hK).mono ?_)
      (hh.continuousOn.mono fun x hx => hsub hx.1)
    intro x hx
    refine ⟨hsub hx.1, fun h => hx.2 ?_⟩
    rw [h]; exact self_mem_euclideanBall hε
  have hint2 := hvolint.mono_set (sdiff_subset (t := euclideanBall Y ε))
  simp only [map_add] at hstokes
  rw [integral_add hint1 hint2] at hstokes
  rw [hstokes]
  abel

/-- **The twisted Stokes identity for `Y ∈ Γ⁻`**: `∫_{∂Γ} E_M ν_N h dS − ∫_Γ E_M ∂_N h dV =
∫_Γ [E_M ∂_N](x − Y) h(x) dV`. -/
theorem twistBP_outer (M N : 𝕄at) {Y : 𝔼} (hY : Y ∈ domainOuter D) {U : Set 𝔼}
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → 𝔸}
    (hh : CliffordContDiffOn 1 h U) :
    ∫ ζ, 𝔈 (twistFund M (𝔢 ζ - Y) * twistNormal D N ζ * h (𝔢 ζ)) ∂D.surfaceMeasure -
        ∫ x in domainInner D, 𝔈 (twistFund M (x - Y) * twistDirac N h x) =
      ∫ x in domainInner D, 𝔈 (twistRightDirac N (fun y => twistFund M (y - Y)) x * h x) := by
  have hsubY : closure (domainInner D) ⊆ U \ {Y} := fun x hx =>
    ⟨hsub hx, fun h => notMem_closure_domainInner_of_mem_domainOuter D hY (h ▸ hx)⟩
  have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
  have hK : CliffordContDiffOn 1 (fun x => twistFund M (x - Y)) (U \ {Y}) :=
    (cliffordContDiffOn_twistFund_sub M Y).mono fun x hx => hx.2
  have hstokes := twistFlux_eq_integral_inner D N hUY hsubY hK (hh.mono sdiff_subset)
  have hint1 : IntegrableOn (fun x => 𝔈 (twistRightDirac N (fun y => twistFund M (y - Y)) x * h x))
      (domainInner D) :=
    (ContinuousOn.integrableOn_compact (isCompact_closure_domainInner D)
      ((continuousOn_coord_mul (continuousOn_coord_twistRightDirac N hUY hK)
        (hh.continuousOn.mono sdiff_subset)).mono hsubY)).mono_set subset_closure
  have hint2 : IntegrableOn (fun x => 𝔈 (twistFund M (x - Y) * twistDirac N h x))
      (domainInner D) :=
    (integrableOn_twistFund_sub_mul M (isCompact_closure_domainInner D)
      ((continuousOn_coord_twistDirac N hU hh).mono hsub)).mono_set subset_closure
  simp only [map_add] at hstokes
  rw [integral_add hint1 hint2] at hstokes
  rw [hstokes]
  abel

/-- `T_{MN}(Y) = ∫_{∂Γ} E_M(x − Y) ν_N h dS − ∫_Γ E_M(x − Y) ∂_N h dV`, in coordinates. -/
def twistBP (M N : 𝕄at) (h : 𝔼 → 𝔸) (Y : 𝔼) : EuclideanCliffordCoordinates (n + 1) :=
  ∫ ζ, 𝔈 (twistFund M (𝔢 ζ - Y) * twistNormal D N ζ * h (𝔢 ζ)) ∂D.surfaceMeasure -
    ∫ x in domainInner D, 𝔈 (twistFund M (x - Y) * twistDirac N h x)

private theorem integral_twistRightDirac_eq_zero_inner {M : 𝕄at} (hM : M.transpose * M = 1)
    {Y : 𝔼} (h : 𝔼 → 𝔸) (ε : ℝ) (hε : 0 < ε) :
    ∫ x in domainInner D \ euclideanBall Y ε,
      𝔈 (twistRightDirac M (fun y => twistFund M (y - Y)) x * h x) = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hxY : x - Y ≠ 0 := fun h0 => hx.2 (by
    rw [sub_eq_zero.1 h0]; exact self_mem_euclideanBall hε)
  rw [twistRightDirac_comp_sub, twistRightDirac_twistFund_self hM hxY, zero_mul, map_zero]

/-- **The twisted Cauchy–Pompeiu formula on `Γ⁺`**: for `MᵀM = 1`, `Y ∈ Γ⁺` and `h` of class `C¹`
near `closure Γ⁺`, `∫_{∂Γ} E_M(x − Y) ν_M h dS − ∫_Γ E_M(x − Y) ∂_M h dV = h(Y)`. -/
theorem twistCP_inner {M : 𝕄at} (hM : M.transpose * M = 1) {Y : 𝔼} (hY : Y ∈ domainInner D)
    {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → 𝔸}
    (hh : CliffordContDiffOn 1 h U) : twistBP D M M h Y = 𝔈 (h Y) := by
  have hT := tendsto_twistBP_inner D M M hY hU hsub hh
  have h0 : Tendsto (fun ε => ∫ x in domainInner D \ euclideanBall Y ε,
      𝔈 (twistRightDirac M (fun y => twistFund M (y - Y)) x * h x)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact (integral_twistRightDirac_eq_zero_inner D hM h ε hε).symm)
  have := tendsto_nhds_unique hT h0
  rw [sphereConst_self hM, one_mul] at this
  rw [twistBP]
  rw [sub_right_comm, sub_eq_zero] at this
  exact this

/-- **The twisted Cauchy–Pompeiu formula on `Γ⁻`**: for `MᵀM = 1` and `Y ∈ Γ⁻`,
`∫_{∂Γ} E_M(x − Y) ν_M h dS − ∫_Γ E_M(x − Y) ∂_M h dV = 0`. -/
theorem twistCP_outer {M : 𝕄at} (hM : M.transpose * M = 1) {Y : 𝔼} (hY : Y ∈ domainOuter D)
    {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {h : 𝔼 → 𝔸}
    (hh : CliffordContDiffOn 1 h U) : twistBP D M M h Y = 0 := by
  rw [twistBP, twistBP_outer D M M hY hU hsub hh]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hxY : x - Y ≠ 0 := fun h0 => notMem_closure_domainInner_of_mem_domainOuter D hY
    (sub_eq_zero.1 h0 ▸ subset_closure hx)
  rw [twistRightDirac_comp_sub, twistRightDirac_twistFund_self hM hxY, zero_mul, map_zero]

/-- **The mixed formula on `Γ⁺`**: for `MᵀN + NᵀM = 0` and `Y ∈ Γ⁺`, `T_{MN}(Y) + T_{NM}(Y) = 0`. -/
theorem twistMixed_inner {M N : 𝕄at} (hMN : M.transpose * N + N.transpose * M = 0) {Y : 𝔼}
    (hY : Y ∈ domainInner D) {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {h : 𝔼 → 𝔸} (hh : CliffordContDiffOn 1 h U) :
    twistBP D M N h Y + twistBP D N M h Y = 0 := by
  have hT := (tendsto_twistBP_inner D M N hY hU hsub hh).add
    (tendsto_twistBP_inner D N M hY hU hsub hh)
  have hYU : Y ∈ U := hsub (subset_closure hY)
  have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
  have h0 : Tendsto (fun ε => (∫ x in domainInner D \ euclideanBall Y ε,
      𝔈 (twistRightDirac N (fun y => twistFund M (y - Y)) x * h x)) +
      ∫ x in domainInner D \ euclideanBall Y ε,
        𝔈 (twistRightDirac M (fun y => twistFund N (y - Y)) x * h x)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_closedBall_subset D hY] with ε ⟨hε, _⟩
    have hint : ∀ P Q : 𝕄at, IntegrableOn
        (fun x => 𝔈 (twistRightDirac Q (fun y => twistFund P (y - Y)) x * h x))
        (domainInner D \ euclideanBall Y ε) := fun P Q => by
      refine (ContinuousOn.integrableOn_compact (isCompact_closure_sdiff D) ?_).mono_set
        (sdiff_subset_sdiff_left subset_closure)
      refine continuousOn_coord_mul ((continuousOn_coord_twistRightDirac Q hUY
        ((cliffordContDiffOn_twistFund_sub P Y).mono fun x hx => hx.2)).mono ?_)
        (hh.continuousOn.mono fun x hx => hsub hx.1)
      intro x hx
      refine ⟨hsub hx.1, fun h => hx.2 ?_⟩
      rw [h]; exact self_mem_euclideanBall hε
    rw [← integral_add (hint M N) (hint N M)]
    symm
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hxY : x - Y ≠ 0 := fun h0 => hx.2 (by
      rw [sub_eq_zero.1 h0]; exact self_mem_euclideanBall hε)
    rw [← map_add, ← add_mul, twistRightDirac_comp_sub, twistRightDirac_comp_sub,
      twistRightDirac_twistFund_add hMN hxY, zero_mul, map_zero]
  have := tendsto_nhds_unique hT h0
  have hc : 𝔈 (sphereConst M N * h Y) + 𝔈 (sphereConst N M * h Y) = 0 := by
    rw [← map_add, ← add_mul, sphereConst_add hMN, zero_mul, map_zero]
  rw [twistBP, twistBP]
  exact combine this hc

/-- **The mixed formula on `Γ⁻`**: for `MᵀN + NᵀM = 0` and `Y ∈ Γ⁻`, `T_{MN}(Y) + T_{NM}(Y) = 0`. -/
theorem twistMixed_outer {M N : 𝕄at} (hMN : M.transpose * N + N.transpose * M = 0) {Y : 𝔼}
    (hY : Y ∈ domainOuter D) {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {h : 𝔼 → 𝔸} (hh : CliffordContDiffOn 1 h U) :
    twistBP D M N h Y + twistBP D N M h Y = 0 := by
  have hsubY : closure (domainInner D) ⊆ U \ {Y} := fun x hx =>
    ⟨hsub hx, fun h => notMem_closure_domainInner_of_mem_domainOuter D hY (h ▸ hx)⟩
  have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
  have hint : ∀ P Q : 𝕄at, IntegrableOn
      (fun x => 𝔈 (twistRightDirac Q (fun y => twistFund P (y - Y)) x * h x)) (domainInner D) :=
    fun P Q => (ContinuousOn.integrableOn_compact (isCompact_closure_domainInner D)
      ((continuousOn_coord_mul (continuousOn_coord_twistRightDirac Q hUY
        ((cliffordContDiffOn_twistFund_sub P Y).mono fun x hx => hx.2))
        (hh.continuousOn.mono sdiff_subset)).mono hsubY)).mono_set subset_closure
  rw [twistBP, twistBP, twistBP_outer D M N hY hU hsub hh, twistBP_outer D N M hY hU hsub hh,
    ← integral_add (hint M N) (hint N M)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
  have hxY : x - Y ≠ 0 := fun h0 => notMem_closure_domainInner_of_mem_domainOuter D hY
    (sub_eq_zero.1 h0 ▸ subset_closure hx)
  rw [← map_add, ← add_mul, twistRightDirac_comp_sub, twistRightDirac_comp_sub,
    twistRightDirac_twistFund_add hMN hxY, zero_mul, map_zero]

end BorelPompeiu

/-! ## The untwisted case `M = 1` -/

section One

private theorem twistGen_one (b : Fin (n + 1)) : twistGen 1 b = ι (standardBasisVector b) := by
  rw [twistGen]
  congr 1
  funext a
  simp [Matrix.one_apply, standardBasisVector, Pi.single_apply, eq_comm]

/-- `∂_1 = ∂_X`, the Dirac operator. -/
theorem twistDirac_one (f : 𝔼 → 𝔸) (x : 𝔼) : twistDirac 1 f x = smoothDirac f x := by
  unfold twistDirac smoothDirac
  simp only [twistGen_one, smul_eq_mul]

/-- `E_1 = E`, the fundamental solution of the Dirac operator. -/
theorem twistFund_one (z : 𝔼) : twistFund 1 z = fundamentalSolution (n + 1) z := by
  simp only [twistFund, fundamentalSolution, cauchyKernel, twistGen_one, Finset.smul_sum,
    smul_smul]

/-- `ν_1 = ν`, the Clifford normal. -/
private theorem twistNormal_one (D : SmoothDomain (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    twistNormal D 1 ζ = cliffordNormal D ζ := by
  rw [twistNormal, twistVec, Matrix.one_mulVec, cliffordNormal]

end One

/-! ## Test functions and the distributional identities -/

section Distribution

/-- `∂_b (φ 1) = (∂_b φ) 1` for a real function `φ`. -/
theorem smoothPartial_real_smul_one (φ : 𝔼 → ℝ) (b : Fin (n + 1)) (x : 𝔼) :
    smoothPartial b (fun y => φ y • (1 : 𝔸)) x =
      deriv (fun t : ℝ => φ (Function.update x b t)) (x b) • (1 : 𝔸) := by
  apply (𝔈).injective
  simp only [smoothPartial, LinearEquiv.apply_symm_apply, map_smul]
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  exact deriv_mul_const_field (𝔈 1 s)

/-- For a real function `φ`, `∂_N φ = φ ∂_N = ∑_b (∂_b φ) c_b^N`. -/
theorem twistDirac_smul_one (N : 𝕄at) (φ : 𝔼 → ℝ) (x : 𝔼) :
    twistDirac N (fun y => φ y • (1 : 𝔸)) x = twistRightDirac N (fun y => φ y • (1 : 𝔸)) x := by
  simp only [twistDirac, twistRightDirac, smoothPartial_real_smul_one, mul_smul_comm,
    smul_mul_assoc,
    mul_one, one_mul]

private theorem cliffordContDiff_smul_one {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) :
    CliffordContDiffOn 1 (fun y => φ y • (1 : 𝔸)) univ := by
  unfold CliffordContDiffOn
  have : cliffordCoordinates (fun y => φ y • (1 : 𝔸)) = fun y => φ y • 𝔈 1 := by
    funext y; simp [cliffordCoordinates_apply]
  rw [this]
  exact (hφ.smul contDiff_const).contDiffOn

/-- **The twisted Stokes theorem on a ball with a hole** `B(0, R) ∖ B(Y, ε)`. -/
private theorem twistSphereFlux_sub_twistSphereFlux_eq_integral (N : 𝕄at) {g f : 𝔼 → 𝔸} {U : Set 𝔼}
    (hU : IsOpen U) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) (hball : euclideanClosedBall 0 R ⊆ U)
    {Y : 𝔼} (hY : euclideanClosedBall Y ε ⊆ euclideanBall 0 R)
    (hg : CliffordContDiffOn 1 g (U \ {Y})) (hf : CliffordContDiffOn 1 f (U \ {Y})) :
    twistSphereFlux 0 R N g f - twistSphereFlux Y ε N g f =
      ∫ x in euclideanBall 0 R \ euclideanBall Y ε,
        𝔈 (twistRightDirac N g x * f x + g x * twistDirac N f x) := by
  have hU' : IsOpen (𝔢 ⁻¹' U) := hU.preimage (𝔢).continuous
  have hpre : 𝔢 ⁻¹' (U \ {Y}) = 𝔢 ⁻¹' U \ {(𝔢).symm Y} := by
    ext x; simp [ContinuousLinearEquiv.eq_symm_apply]
  have hF := contDiffOn_twistField N hg hf
  rw [hpre] at hF
  have hball' : closedBall ((𝔢).symm 0) R ⊆ 𝔢 ⁻¹' U := fun x hx =>
    hball (mem_euclideanClosedBall_iff.2 hx)
  have hz : closedBall ((𝔢).symm Y) ε ⊆ ball ((𝔢).symm 0) R := fun x hx =>
    mem_euclideanBall_iff.1 (hY (mem_euclideanClosedBall_iff.2 hx))
  have h := integral_ball_sdiff_ball_ballDiv (Nat.succ_pos n) hU' hF hR hε hball' hz
  have hvol : ∫ x in ball ((𝔢).symm 0) R \ ball ((𝔢).symm Y) ε, ballDiv (twistField N g f) x =
      ∫ x in (𝔢).symm ⁻¹' (ball ((𝔢).symm 0) R \ ball ((𝔢).symm Y) ε),
        𝔈 (twistRightDirac N g x * f x + g x * twistDirac N f x) := by
    refine (setIntegral_congr_fun (measurableSet_ball.diff measurableSet_ball)
      fun x hx => ?_).trans (setIntegral_euclideanSpaceEquiv _ _)
    · have hxU : 𝔢 x ∈ U \ {Y} := by
        refine ⟨hball' (ball_subset_closedBall hx.1), fun h => hx.2 ?_⟩
        rw [← mem_euclideanBall_iff, h]
        exact self_mem_euclideanBall hε
      have hUY : IsOpen (U \ {Y}) := hU.sdiff isClosed_singleton
      exact ballDiv_twistField N
        (((show ContDiffOn ℝ 1 _ _ from hg).contDiffAt (hUY.mem_nhds hxU)).differentiableAt
          one_ne_zero)
        (((show ContDiffOn ℝ 1 _ _ from hf).contDiffAt (hUY.mem_nhds hxU)).differentiableAt
          one_ne_zero)
  have hset : (𝔢).symm ⁻¹' (ball ((𝔢).symm 0) R \ ball ((𝔢).symm Y) ε) =
      euclideanBall 0 R \ euclideanBall Y ε := by
    ext x
    simp only [Set.mem_preimage, Set.mem_sdiff]
    rw [← mem_euclideanBall_iff (c := Y), ← mem_euclideanBall_iff (c := 0),
      ContinuousLinearEquiv.apply_symm_apply]
  rw [hset] at hvol
  rw [← hvol, h, twistSphereFlux, twistSphereFlux, sphereFlux, sphereFlux, Nat.succ_sub_one]
  congr 1 <;> refine integral_congr_ae (Eventually.of_forall fun u => ?_) <;>
    simp only [twistField_apply, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
      map_zero]

private theorem twistSphereFlux_eq_zero {N : 𝕄at} {φ : 𝔼 → ℝ} {R : ℝ} (hR : 0 < R)
    (hsupp : tsupport φ ⊆ euclideanBall 0 R) (f : 𝔼 → 𝔸) :
    twistSphereFlux 0 R N (fun y => φ y • (1 : 𝔸)) f = 0 := by
  rw [twistSphereFlux]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun u => ?_)
  have h0 : φ (R • 𝔢 u) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hsupp h
    change euclideanNorm (R • 𝔢 u - 0) < R at this
    rw [sub_zero, euclideanNorm_smul_euclideanSpaceEquiv hR.le] at this
    exact lt_irrefl _ this
  simp only [zero_add, h0, zero_smul, zero_mul, map_zero, smul_zero, Pi.zero_apply]

private theorem exists_tsupport_subset {φ : 𝔼 → ℝ} (hcs : HasCompactSupport φ) :
    ∃ R, 0 < R ∧ tsupport φ ⊆ euclideanBall 0 R := by
  obtain ⟨C, hC⟩ := (hcs.isCompact.image continuous_euclideanNorm).isBounded.bddAbove
  refine ⟨max C 0 + 1, by positivity, fun x hx => ?_⟩
  have : euclideanNorm x ≤ C := hC ⟨x, hx, rfl⟩
  change euclideanNorm (x - 0) < _
  rw [sub_zero]
  linarith [le_max_left C 0]

/-- **The distributional twisted Dirac operator of `E_M`**, the limit form: for a test function
`φ` and `R` with `supp φ ⊆ B(0, R)`, as `ε → 0⁺`,
`∫_{B(0,R) ∖ B(0,ε)} ((∂_N φ) E_M + φ ∂_N E_M) → −φ(0) C_{NM}`. -/
private theorem tendsto_twistDirac_testFunction (M N : 𝕄at) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) {R : ℝ}
    (hR : 0 < R) (hsupp : tsupport φ ⊆ euclideanBall 0 R) :
    Tendsto (fun ε => ∫ x in euclideanBall 0 R \ euclideanBall 0 ε,
        𝔈 (twistDirac N (fun y => φ y • (1 : 𝔸)) x * twistFund M x +
          φ x • twistDirac N (twistFund M) x)) (𝓝[>] 0)
      (𝓝 (-𝔈 (φ 0 • sphereConst N M))) := by
  have hS := tendsto_twistSphereFlux_twistFund_right M N isOpen_univ (mem_univ (0 : 𝔼))
    (h := fun y => φ y • (1 : 𝔸)) (cliffordContDiff_smul_one hφ).continuousOn
  simp only [sub_zero, smul_mul_assoc, one_mul] at hS
  refine hS.neg.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  have hY : euclideanClosedBall (0 : 𝔼) ε ⊆ euclideanBall 0 R := fun x hx =>
    lt_of_le_of_lt (show euclideanNorm (x - 0) ≤ ε from hx) hε.2
  have hK : CliffordContDiffOn 1 (fun x => twistFund M (x - 0)) (univ \ {0}) :=
    (cliffordContDiffOn_twistFund_sub M 0).mono fun x hx => hx.2
  have h := twistSphereFlux_sub_twistSphereFlux_eq_integral N isOpen_univ hR hε.1
    (subset_univ _) hY ((cliffordContDiff_smul_one hφ).mono sdiff_subset) hK
  rw [twistSphereFlux_eq_zero hR hsupp, zero_sub] at h
  simp only [sub_zero] at h
  rw [h]
  refine setIntegral_congr_fun ((measurableSet_euclideanBall 0 R).diff
    (measurableSet_euclideanBall 0 ε)) fun x _ => ?_
  rw [twistDirac_smul_one, smul_mul_assoc, one_mul]

private theorem integral_eq_setIntegral_ball {φ : 𝔼 → ℝ} {R : ℝ}
    (hsupp : tsupport φ ⊆ euclideanBall 0 R) (F : 𝔼 → EuclideanCliffordCoordinates (n + 1))
    (hF : ∀ x, φ x = 0 → (∀ b, deriv (fun t : ℝ => φ (Function.update x b t)) (x b) = 0) →
      F x = 0) :
    ∫ x, F x = ∫ x in euclideanBall 0 R, F x := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hx' : x ∉ tsupport φ := fun h => hx (hsupp h)
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
  refine hF x (image_eq_zero_of_notMem_tsupport hx') fun b => ?_
  have hline : Tendsto (fun t : ℝ => Function.update x b t) (𝓝 (x b)) (𝓝 x) := by
    have : Continuous fun t : ℝ => Function.update x b t := continuous_const.update b continuous_id
    simpa [Function.update_eq_self] using this.tendsto (x b)
  have h2 : (fun t : ℝ => φ (Function.update x b t)) =ᶠ[𝓝 (x b)] fun _ => 0 :=
    hline.eventually hev
  rw [h2.deriv_eq, deriv_const]

private theorem integrable_testFunction (M N : 𝕄at) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (R : ℝ) :
    IntegrableOn (fun x => 𝔈 (twistDirac N (fun y => φ y • (1 : 𝔸)) x * twistFund M x))
      (euclideanBall 0 R) := by
  have h := integrableOn_mul_twistFund_sub M (Y := 0) (isCompact_euclideanClosedBall 0 R)
    ((continuousOn_coord_twistDirac N isOpen_univ (cliffordContDiff_smul_one hφ)).mono
      (subset_univ _)) (F := fun x => twistDirac N (fun y => φ y • (1 : 𝔸)) x)
  simp only [sub_zero] at h
  exact h.mono_set (euclideanBall_subset_euclideanClosedBall 0 R)

private theorem integral_testFunction_eq (M N : 𝕄at) {φ : 𝔼 → ℝ} {R : ℝ}
    (hsupp : tsupport φ ⊆ euclideanBall 0 R) :
    ∫ x, 𝔈 (twistDirac N (fun y => φ y • (1 : 𝔸)) x * twistFund M x) =
      ∫ x in euclideanBall 0 R, 𝔈 (twistDirac N (fun y => φ y • (1 : 𝔸)) x * twistFund M x) :=
  integral_eq_setIntegral_ball hsupp _ fun x _ hd => by
    simp [twistDirac, smoothPartial_real_smul_one, hd]

/-- The pairing `x ↦ (∂_N φ)(x) E_M(x)` of a test function is integrable. -/
theorem integrable_twistDirac_testFunction_mul_twistFund (M N : 𝕄at) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    Integrable (fun x => 𝔈 (twistDirac N (fun y => φ y • (1 : 𝔸)) x * twistFund M x)) := by
  obtain ⟨R, -, hsupp⟩ := exists_tsupport_subset hcs
  refine (integrable_testFunction M N hφ R).integrable_of_forall_notMem_eq_zero fun x hx => ?_
  have hx' : x ∉ tsupport φ := fun h => hx (hsupp h)
  have hev : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx'
  have hd : ∀ b, deriv (fun t : ℝ => φ (Function.update x b t)) (x b) = 0 := fun b => by
    have hline : Tendsto (fun t : ℝ => Function.update x b t) (𝓝 (x b)) (𝓝 x) := by
      have : Continuous fun t : ℝ => Function.update x b t :=
        continuous_const.update b continuous_id
      simpa [Function.update_eq_self] using this.tendsto (x b)
    have h2 : (fun t : ℝ => φ (Function.update x b t)) =ᶠ[𝓝 (x b)] fun _ => 0 :=
      hline.eventually hev
    rw [h2.deriv_eq, deriv_const]
  simp [twistDirac, smoothPartial_real_smul_one, hd]

/-- **`∂_M E_M = δ`**: for `MᵀM = 1` and a test function `φ` (of class `C¹` with compact
support), `−∫ (∂_M φ)(x) E_M(x) dx = φ(0)`. -/
theorem integral_twistDirac_mul_twistFund_self {M : 𝕄at} (hM : M.transpose * M = 1)
    {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ) (hcs : HasCompactSupport φ) :
    -∫ x, 𝔈 (twistDirac M (fun y => φ y • (1 : 𝔸)) x * twistFund M x) = 𝔈 (φ 0 • (1 : 𝔸)) := by
  obtain ⟨R, hR, hsupp⟩ := exists_tsupport_subset hcs
  have hT := tendsto_twistDirac_testFunction M M hφ hR hsupp
  rw [sphereConst_self hM] at hT
  have hV := tendsto_setIntegral_sdiff_euclideanBall (integrable_testFunction M M hφ R) 0
  have hT' : Tendsto (fun ε => ∫ x in euclideanBall 0 R \ euclideanBall 0 ε,
      𝔈 (twistDirac M (fun y => φ y • (1 : 𝔸)) x * twistFund M x)) (𝓝[>] 0)
        (𝓝 (-𝔈 (φ 0 • (1 : 𝔸)))) := by
    refine hT.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    refine setIntegral_congr_fun ((measurableSet_euclideanBall 0 R).diff
      (measurableSet_euclideanBall 0 ε)) fun x hx => ?_
    have hx0 : x ≠ 0 := fun h => hx.2 (h ▸ self_mem_euclideanBall hε)
    simp only [twistDirac_twistFund_self hM hx0, smul_zero, add_zero]
  rw [integral_testFunction_eq M M hsupp, tendsto_nhds_unique hV hT', neg_neg]

/-- **`∂_N E_M + ∂_M E_N = 0`** in the distributional sense: for `MᵀN + NᵀM = 0` and a test
function `φ`, `∫ (∂_N φ) E_M + ∫ (∂_M φ) E_N = 0`. -/
theorem integral_twistDirac_mul_twistFund_add {M N : 𝕄at}
    (hMN : M.transpose * N + N.transpose * M = 0) {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) :
    (∫ x, 𝔈 (twistDirac N (fun y => φ y • (1 : 𝔸)) x * twistFund M x)) +
      ∫ x, 𝔈 (twistDirac M (fun y => φ y • (1 : 𝔸)) x * twistFund N x) = 0 := by
  obtain ⟨R, hR, hsupp⟩ := exists_tsupport_subset hcs
  have hT := (tendsto_twistDirac_testFunction M N hφ hR hsupp).add
    (tendsto_twistDirac_testFunction N M hφ hR hsupp)
  have hc : -𝔈 (φ 0 • sphereConst N M) + -𝔈 (φ 0 • sphereConst M N) = 0 := by
    rw [← neg_add, ← map_add, ← smul_add, add_comm (sphereConst N M) (sphereConst M N),
      sphereConst_add hMN, smul_zero, map_zero, neg_zero]
  rw [hc] at hT
  have hV := (tendsto_setIntegral_sdiff_euclideanBall (integrable_testFunction M N hφ R) 0).add
    (tendsto_setIntegral_sdiff_euclideanBall (integrable_testFunction N M hφ R) 0)
  rw [integral_testFunction_eq M N hsupp, integral_testFunction_eq N M hsupp]
  refine tendsto_nhds_unique hV (hT.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  have hint : ∀ P Q : 𝕄at, IntegrableOn (fun x => 𝔈 (φ x • twistDirac Q (twistFund P) x))
      (euclideanBall 0 R \ euclideanBall 0 ε) := fun P Q => by
    refine (ContinuousOn.integrableOn_compact (isCompact_euclideanClosedBall 0 R |>.diff
      (isOpen_euclideanBall 0 ε)) ?_).mono_set
      (sdiff_subset_sdiff_left (euclideanBall_subset_euclideanClosedBall 0 R))
    have hK : CliffordContDiffOn 1 (twistFund P) {0}ᶜ := by
      have := cliffordContDiffOn_twistFund_sub P 0
      simpa only [sub_zero] using this
    have hc := continuousOn_coord_twistDirac Q isOpen_compl_singleton hK
    simp only [map_smul]
    refine (hφ.continuous.continuousOn.smul hc).mono fun x hx h0 => hx.2 ?_
    rw [mem_singleton_iff.1 h0]
    exact self_mem_euclideanBall hε.1
  have hint' : ∀ P Q : 𝕄at, IntegrableOn
      (fun x => 𝔈 (twistDirac Q (fun y => φ y • (1 : 𝔸)) x * twistFund P x))
      (euclideanBall 0 R \ euclideanBall 0 ε) := fun P Q =>
    (integrable_testFunction P Q hφ R).mono_set sdiff_subset
  simp only [map_add]
  rw [integral_add (hint' M N) (hint M N), integral_add (hint' N M) (hint N M)]
  have h0 : (∫ x in euclideanBall 0 R \ euclideanBall 0 ε,
      𝔈 (φ x • twistDirac N (twistFund M) x)) +
      ∫ x in euclideanBall 0 R \ euclideanBall 0 ε, 𝔈 (φ x • twistDirac M (twistFund N) x) = 0 := by
    rw [← integral_add (hint M N) (hint N M)]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hx0 : x ≠ 0 := fun h => hx.2 (h ▸ self_mem_euclideanBall hε.1)
    rw [← map_add, ← smul_add, twistDirac_twistFund_add hMN hx0, smul_zero, map_zero]
  rw [add_add_add_comm, h0, add_zero]

end Distribution

/-! ## The potential -/

section Potential

/-- **The potential** `Φ(x) = 1/((n − 1) a_{n+1} |x|^{n−1})`, the fundamental solution of `−Δ`. -/
def twistPotential (x : 𝔼) : ℝ :=
  (((n : ℝ) - 1) * sphereArea (n + 1))⁻¹ * euclideanNormSq x ^ (-((n : ℝ) - 1) / 2)

/-- **(5)**: `E_M = ∂_M Φ` off the origin, for `n ≥ 2`. -/
theorem twistDirac_twistPotential (hn : 2 ≤ n) (M : 𝕄at) {x : 𝔼} (hx : x ≠ 0) :
    twistDirac M (fun y => twistPotential y • (1 : 𝔸)) x = twistFund M x := by
  have hρ : euclideanNormSq x ≠ 0 := euclideanNormSq_ne_zero hx
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have ha : sphereArea (n + 1) ≠ 0 := (sphereArea_pos (Nat.succ_pos n)).ne'
  have hd : ∀ b, HasDerivAt (fun t : ℝ => twistPotential (Function.update x b t))
      (-(sphereArea (n + 1))⁻¹ * cauchyKernelCoeff (n + 1) b x) (x b) := fun b => by
    have h1 := ((hasDerivAt_euclideanNormSq_update x b).rpow_const
      (p := -((n : ℝ) - 1) / 2) (Or.inl (by rw [Function.update_eq_self]; exact hρ))).const_mul
      (((n : ℝ) - 1) * sphereArea (n + 1))⁻¹
    refine h1.congr_deriv ?_
    rw [Function.update_eq_self, cauchyKernelCoeff,
      show -((n + 1 : ℕ) : ℝ) / 2 = -((n : ℝ) - 1) / 2 - 1 by push_cast; ring]
    field_simp
  simp only [twistDirac, smoothPartial_real_smul_one, (hd _).deriv, mul_smul_comm, mul_one,
    twistFund]

/-- **(6)**, pointwise: off the origin, `∂_M ∂_N Φ + ∂_N ∂_M Φ = ∂_M E_N + ∂_N E_M = 0` for
`MᵀN + NᵀM = 0`, `n ≥ 2`. -/
theorem twistDirac_twistDirac_twistPotential_add (hn : 2 ≤ n) {M N : 𝕄at}
    (hMN : M.transpose * N + N.transpose * M = 0) {x : 𝔼} (hx : x ≠ 0) :
    twistDirac M (twistDirac N fun y => twistPotential y • (1 : 𝔸)) x +
        twistDirac N (twistDirac M fun y => twistPotential y • (1 : 𝔸)) x =
      twistDirac M (twistFund N) x + twistDirac N (twistFund M) x ∧
    twistDirac M (twistFund N) x + twistDirac N (twistFund M) x = 0 := by
  have hev : ∀ P : 𝕄at, (twistDirac P fun y => twistPotential y • (1 : 𝔸)) =ᶠ[𝓝 x]
      twistFund P := fun P => by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact twistDirac_twistPotential hn P hy
  refine ⟨?_, ?_⟩
  · simp only [twistDirac, smoothPartial_congr_of_eventuallyEq _ (hev N),
      smoothPartial_congr_of_eventuallyEq _ (hev M)]
  · exact (add_comm _ _).trans (twistDirac_twistFund_add hMN hx)

end Potential

end CliffordAnalysis
