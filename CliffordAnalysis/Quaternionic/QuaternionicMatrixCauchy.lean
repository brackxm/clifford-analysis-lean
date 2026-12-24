/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicTransforms

/-!
# The matrix Cauchy transform in quaternionic Hermitean Clifford analysis

[ABBDeSS13, §§2–3]. On `ℝ^{4n}` (`EuclideanPoint (4 * n + 4)`), for a smooth domain `Γ⁺` and
circulant matrices of `ℍ_{4n}`-valued densities on `∂Γ` with first column `G` (`G c`, continuous
parts, `QCont`):

* **The Q-Hermitean Cauchy transform (5)** `C[G](Y) = ∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X)`
  (`qCauchyMat`) is the circulant matrix of the printed column `∑_c A_{a−c}[g_c]` of p. 9, with
  `A₀ = ¼(C₀₀ + C₁₁ + C₂₂ + C₃₃)`, `A₁ = ¼(C₀₀ − C₂₂ + j(C₁₃ + C₃₁))`,
  `A₂ = ¼(C₀₀ − C₁₁ + C₂₂ − C₃₃)`, `A₃ = ¼(C₀₀ − C₂₂ − j(C₁₃ + C₃₁))` (`qCauchyCoeff`,
  `qCauchyCol`; `qCauchyMat_eq`), and for `G₀ = (g, 0, 0, 0)` the circulant matrix of
  `A_a[g]` (`qCauchyMat_diag`);
* **`C[G]` is Q-Hermitean monogenic off `∂Γ`** (`isQMonogenicAt_qCauchyCol`, from Lemma 1 and a
  finite sign table checked by `decide`) **and vanishes at infinity**
  (`tendsto_qCauchyCol_cocompact`) [ABBDeSS13, p. 9]; `C_{M,N}[g]` is differentiable off `∂Γ`
  (`differentiableAt_qCoord_qTwistCauchy`);
* **(7)–(10)**: `C[G₀]` is diagonal iff `C₀₀ g = C₂₂ g`, `C₁₃ g = −C₃₁ g`,
  `2 C₀₀ g = C₁₁ g + C₃₃ g` (`qCauchyCol_diag_eq_zero_iff`), and then its diagonal entry is
  `C₂₂ g = C₀₀ g = ½(C₁₁ g + C₃₃ g)` (`qCauchyCol_diag_zero_eq`);
* **[ABBDeSS13, p. 10]**: if (7)–(9) hold off `∂Γ`, then `C₀₀ g` is q-Hermitean monogenic there
  (`isQHMonogenicAt_qTwistCauchy_zero_zero`), through `∂_{Y₁} C₀₀ g = ∂_{Y₁} C₃₃ g =
  ∂_{Y₃} C₁₃ g = ∂_{Y₃} C₃₁ g = 0` and `∂_{Y₃} C₀₀ g = ∂_{Y₃} C₁₁ g = 0`
  (`qDiracX_qTwistCauchy_of_diag`);
* **[ABBDeSS13, Theorem 1], second half** `𝓔𝒟ᵀ = δ` (`sum_pairing_qKernel_qRightDiracZ`), from
  `𝒟ᵀ𝓔 = δ` of [ABBDeSS12c] by reversion.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct Quaternion

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (4 * n + 4))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n

/-! ## The sign tables -/

section Algebra

/-- The printed column as a table: `qComb T k = ¼ ∑_{r,s} K_k(r, s) u_{r⊕s} T_{rs}`. -/
def combTab : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0], ![0, 1, 0, 0]],
    ![![1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, -1]],
    ![![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, -1, 0], ![0, -1, 0, 0]]]

/-- The printed column through its table `combTab`. -/
theorem qComb_eq_tab (T : Fin 4 → Fin 4 → ℍ𝔸) (k : Fin 4) :
    qComb T k = (1 / 4 : ℝ) • ∑ r, ∑ s, combTab k r s • (qu (qMulIdx r s) * T r s) := by
  fin_cases k <;> simp [qComb, combTab, Fin.sum_univ_four, qMulIdx, mul_add, -zsmul_eq_mul] <;>
    module

private theorem coeff_tab : ∀ a e r q : Fin 4,
    (∑ d, qSignBar (a - d) r * qSign (e - d) q) * qMulSign r q = 4 * combTab (a - e) r q := by
  decide

/-- The algebra behind the printed column of `C[G]` [ABBDeSS13, p. 9]:
`(1/16) ∑_d ∑_{r,q} σ(a − d, r) ε(e − d, q) u_r u_q T_{rq} = A_{a−e}[T]`. -/
private theorem sum_qKernel_qNormalZ_comb (T : Fin 4 → Fin 4 → ℍ𝔸) (a e : Fin 4) :
    ∑ d, (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar (a - d) r * qSign (e - d) q) •
      (qu r * qu q * T r q) = qComb T (a - e) := by
  have e1 : ∀ r q, ∑ d, (qSignBar (a - d) r * qSign (e - d) q) • (qu r * qu q * T r q) =
      (4 : ℤ) • (combTab (a - e) r q • (qu (qMulIdx r q) * T r q)) := fun r q => by
    rw [← Finset.sum_smul, quatUnitsQ.u_mul_u, smul_mul_assoc, smul_smul, coeff_tab, mul_smul]
  rw [← Finset.smul_sum, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun r _ => Finset.sum_comm]
  simp only [e1, ← Finset.smul_sum]
  rw [qComb_eq_tab, ← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  norm_num

end Algebra

/-! ## The Q-Hermitean Cauchy transform -/

section Transform

variable (D : SmoothDomain (4 * n + 4))

/-- **The Q-Hermitean Cauchy transform** [ABBDeSS13, (5)], p. 9, of the circulant matrix with
first column `G`: `C[G](Y) = ∫_{∂Γ} 𝓔(Z − V) 𝒩ᵀ(Z) G(X) dS(X)`, `𝓔 = circ(𝓔_s(· − Y))`,
`𝒩 = circ(𝒩_s)`. -/
def qCauchyMat (G : Fin 4 → 𝔼₂ → ℍ𝔸) (Y : 𝔼) : Matrix (Fin 4) (Fin 4) ℍ𝔸 :=
  qIntMat D.surfaceMeasure (fun ζ => circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
    (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => G c ζ))

variable {D}

/-- The pieces `E_r(X − Y) n_q g` of the Cauchy integrals are integrable off `∂Γ`. -/
theorem QInt.cauchy_piece {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) (r q : Fin 4) :
    QInt D.surfaceMeasure (fun ζ => qE r (𝔢 ζ - Y) * qNormal D q ζ * g ζ) := fun w => by
  simp only [qE, qNormal, Algebra.TensorProduct.tmul_mul_tmul, mul_one, qPart_tmul_one_mul]
  exact D.integrable_of_continuousOn (continuousOn_coord_mul (continuousOn_coord_mul
    (continuousOn_coord_twistFund_trace D (𝐌 r) hY) (continuousOn_coord_twistNormal D (𝐌 q)))
    (hg w))

/-- **[ABBDeSS13, p. 9]**: `C[G] = circ(∑_c A_{a−c}[g_c])`, the entry `(a, b)` being
`∑_c A_{a−b−c}[g_c]` with the printed column `A` of `C_{r,s}` (`qCauchyCoeff`). -/
theorem qCauchyMat_eq {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    qCauchyMat D G Y = circ4 (fun a => qCauchyCol D G a Y) := by
  ext a b
  have hpt : ∀ ζ, (circ4 (fun s => qKernel s (𝔢 ζ - Y)) *
      (circ4 (fun s => qNormalZ D s ζ)).transpose * circ4 (fun c => G c ζ)) a b =
        ∑ e, ∑ d, (1 / 16 : ℝ) • ∑ r, ∑ q, (qSignBar (a - d) r * qSign (e - d) q) •
          (qu r * qu q * (qE r (𝔢 ζ - Y) * qNormal D q ζ * G (e - b) ζ)) := fun ζ => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, circ4, Finset.sum_mul]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ =>
      qKernel_mul_qNormalZ_mul D _ _ _ _ _
  have hQ : ∀ e r q, QInt D.surfaceMeasure
      (fun ζ => qE r (𝔢 ζ - Y) * qNormal D q ζ * G (e - b) ζ) := fun e r q =>
    QInt.cauchy_piece (hG _) hY r q
  simp only [qCauchyMat, qIntMat, hpt]
  rw [qInt_finset_sum _ fun e _ => QInt.sum _ fun d _ => QInt.expand (hQ e)
    (fun r q => qSignBar (a - d) r * qSign (e - d) q)]
  simp only [circ4, qCauchyCol, qCauchyCoeff]
  refine Fintype.sum_equiv (Equiv.subRight b) _ _ fun e => ?_
  rw [qInt_finset_sum _ fun d _ => QInt.expand (hQ e)
    (fun r q => qSignBar (a - d) r * qSign (e - d) q)]
  simp only [qInt_expand (hQ e), ← qTwistCauchy_eq_qInt]
  rw [sum_qKernel_qNormalZ_comb, Equiv.subRight_apply, sub_sub_sub_cancel_right]

private theorem qTwistCauchy_zero (M N : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ) (Y : 𝔼) :
    qTwistCauchy D M N 0 Y = 0 := by
  simp [qTwistCauchy, twistCauchy]

private theorem qCauchyCoeff_zero (k : Fin 4) (Y : 𝔼) : qCauchyCoeff D k 0 Y = 0 := by
  fin_cases k <;> simp [qCauchyCoeff, qComb, qTwistCauchy_zero]

/-- The first column of `C[G₀]`, `G₀ = (g, 0, 0, 0)`, is the printed column `A_a[g]`. -/
private theorem qCauchyCol_diag (g : 𝔼₂ → ℍ𝔸) (a : Fin 4) (Y : 𝔼) :
    qCauchyCol D (fun c => if c = 0 then g else 0) a Y = qCauchyCoeff D a g Y := by
  rw [qCauchyCol, Finset.sum_eq_single 0 (fun c _ hc => by simp [hc, qCauchyCoeff_zero])
    (by simp)]
  simp

/-- **[ABBDeSS13, p. 9]**: `C[G₀] = circ(A_a[g])` for `G₀ = (g, 0, 0, 0)`. -/
theorem qCauchyMat_diag {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    qCauchyMat D (fun c => if c = 0 then g else 0) Y = circ4 (fun a => qCauchyCoeff D a g Y) := by
  have hG : ∀ c : Fin 4, QCont D (if c = 0 then g else 0) := fun c => by
    split_ifs
    · exact hg
    · intro w
      simp only [Pi.zero_apply, map_zero]
      exact continuousOn_const
  rw [qCauchyMat_eq hG hY]
  simp only [qCauchyCol_diag]

end Transform

/-! ## Differentiation of `ℍ_{4n}`-valued functions -/

section Derivative

private theorem qPart_qCoordEquiv_symm (v : Fin 4 → EuclideanCliffordCoordinates (4 * n + 4))
    (w : Fin 4) : qPart w (qCoordEquiv.symm v) = (𝔈).symm (v w) := by
  show qPart w (∑ w', (𝔈).symm (v w') ⊗ₜ qb w') = _
  rw [qPart_sum_tmul]

private theorem smoothPartial_qPart {f : 𝔼 → ℍ𝔸} {Y : 𝔼}
    (hf : DifferentiableAt ℝ (fun y => qCoord (f y)) Y) (w : Fin 4) (b : Fin (4 * n + 4)) :
    smoothPartial b (fun y => qPart w (f y)) Y =
      qPart w (qCoordEquiv.symm (fderiv ℝ (fun y => qCoord (f y)) Y (standardBasisVector b))) := by
  rw [qPart_qCoordEquiv_symm]
  have hw : HasFDerivAt (fun y => qCoord (f y) w)
      ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin 4 => EuclideanCliffordCoordinates (4 * n + 4)) w).comp
        (fderiv ℝ (fun y => qCoord (f y)) Y)) Y :=
    (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 4 => EuclideanCliffordCoordinates (4 * n + 4)) w).hasFDerivAt.comp Y
      hf.hasFDerivAt
  have hc : cliffordCoordinates (fun y => qPart w (f y)) = fun y => qCoord (f y) w := by
    funext y
    rw [cliffordCoordinates_apply]
    rfl
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, ← cliffordCoordinates_apply,
    cliffordCoordinates_smoothPartial_apply b _ Y (by rw [hc]; exact hw.differentiableAt), hc,
    hw.fderiv]
  rfl

private theorem qDiracX_eq_fderiv (q : Fin 4) {f : 𝔼 → ℍ𝔸} {Y : 𝔼}
    (hf : DifferentiableAt ℝ (fun y => qCoord (f y)) Y) :
    qDiracX q f Y = ∑ b, (twistGen (𝐌 q) b ⊗ₜ (1 : ℍ[ℝ])) *
      qCoordEquiv.symm (fderiv ℝ (fun y => qCoord (f y)) Y (standardBasisVector b)) := by
  apply qext
  intro w
  rw [qDiracX, qPart_sum_tmul]
  simp only [twistDirac, map_sum, qPart_tmul_one_mul, smoothPartial_qPart hf]

/-- `∂_{X_q}` commutes with real-linear maps of `ℍ_{4n}` commuting with `ℝ_{0,4n}`. -/
theorem qDiracX_map (q : Fin 4) (L : ℍ𝔸 →ₗ[ℝ] ℍ𝔸)
    (hL : ∀ (a : 𝔸) (x : ℍ𝔸), L ((a ⊗ₜ (1 : ℍ[ℝ])) * x) = (a ⊗ₜ (1 : ℍ[ℝ])) * L x)
    {f : 𝔼 → ℍ𝔸} {Y : 𝔼} (hf : DifferentiableAt ℝ (fun y => qCoord (f y)) Y) :
    DifferentiableAt ℝ (fun y => qCoord (L (f y))) Y ∧
      qDiracX q (fun y => L (f y)) Y = L (qDiracX q f Y) := by
  set L' : (Fin 4 → EuclideanCliffordCoordinates (4 * n + 4)) →L[ℝ]
      (Fin 4 → EuclideanCliffordCoordinates (4 * n + 4)) :=
    LinearMap.toContinuousLinearMap (qCoordEquiv.toLinearMap ∘ₗ L ∘ₗ qCoordEquiv.symm.toLinearMap)
  have hL' : ∀ v, qCoordEquiv.symm (L' v) = L (qCoordEquiv.symm v) := fun v => by
    simp [L']
  have hc : (fun y => qCoord (L (f y))) = fun y => L' (qCoord (f y)) := by
    funext y
    simp only [L', LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply]
    show qCoordEquiv (L (f y)) = qCoordEquiv (L (qCoordEquiv.symm (qCoordEquiv (f y))))
    rw [LinearEquiv.symm_apply_apply]
  have hd : DifferentiableAt ℝ (fun y => qCoord (L (f y))) Y := by
    rw [hc]; exact L'.differentiableAt.comp Y hf
  refine ⟨hd, ?_⟩
  rw [qDiracX_eq_fderiv q hd, qDiracX_eq_fderiv q hf, hc, map_sum]
  have hfd : fderiv ℝ (fun y => L' (qCoord (f y))) Y =
      L'.comp (fderiv ℝ (fun y => qCoord (f y)) Y) :=
    (L'.hasFDerivAt.comp Y hf.hasFDerivAt).fderiv
  simp only [hfd, ContinuousLinearMap.comp_apply, hL', hL]

/-- `∂_{X_q}` is additive on functions differentiable at the point. -/
theorem qDiracX_sum (q : Fin 4) {ι : Type*} [Fintype ι] {f : ι → 𝔼 → ℍ𝔸} {Y : 𝔼}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => qCoord (f i y)) Y) :
    DifferentiableAt ℝ (fun y => qCoord (∑ i, f i y)) Y ∧
      qDiracX q (fun y => ∑ i, f i y) Y = ∑ i, qDiracX q (f i) Y := by
  have hc : (fun y => qCoord (∑ i, f i y)) = fun y => ∑ i, qCoord (f i y) :=
    funext fun y => qCoord_sum _ _
  have hd : DifferentiableAt ℝ (fun y => qCoord (∑ i, f i y)) Y := by
    rw [hc]; exact DifferentiableAt.fun_sum fun i _ => hf i
  refine ⟨hd, ?_⟩
  rw [qDiracX_eq_fderiv q hd, hc, fderiv_fun_sum fun i _ => hf i]
  simp only [qDiracX_eq_fderiv q (hf _), sum_apply, map_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- `∂_{X_p} ∑_i κ_i u_{j_i} f_i = ∑_i κ_i u_{j_i} ∂_{X_p} f_i` for `f_i` differentiable. -/
private theorem qDiracX_sum_zsmul_qu (p : Fin 4) {ι : Type*} [Fintype ι] (κ : ι → ℤ)
    (j : ι → Fin 4) {f : ι → 𝔼 → ℍ𝔸} {Y : 𝔼}
    (hf : ∀ i, DifferentiableAt ℝ (fun y => qCoord (f i y)) Y) :
    DifferentiableAt ℝ (fun y => qCoord (∑ i, κ i • (qu (j i) * f i y))) Y ∧
      qDiracX p (fun y => ∑ i, κ i • (qu (j i) * f i y)) Y =
        ∑ i, κ i • (qu (j i) * qDiracX p (f i) Y) := by
  set L : ι → ℍ𝔸 →ₗ[ℝ] ℍ𝔸 := fun i => (κ i : ℝ) • LinearMap.mulLeft ℝ (qu (j i))
  have hLe : ∀ i x, L i x = κ i • (qu (j i) * x) := fun i x => by
    simp [L, Int.cast_smul_eq_zsmul]
  have hL : ∀ i (a : 𝔸) (x : ℍ𝔸), L i ((a ⊗ₜ (1 : ℍ[ℝ])) * x) = (a ⊗ₜ (1 : ℍ[ℝ])) * L i x :=
    fun i a x => by
      simp only [L, LinearMap.smul_apply, LinearMap.mulLeft_apply, ← mul_assoc, qu_commute,
        mul_smul_comm]
  simp only [← hLe]
  have h := qDiracX_sum p (f := fun i y => L i (f i y)) fun i => (qDiracX_map p _ (hL i) (hf i)).1
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact Finset.sum_congr rfl fun i _ => (qDiracX_map p _ (hL i) (hf i)).2

/-- `∂_{X_q}(c f) = c ∂_{X_q} f`. -/
private theorem qDiracX_smul (q : Fin 4) (c : ℝ) (f : 𝔼 → ℍ𝔸) (Y : 𝔼) :
    qDiracX q (fun y => c • f y) Y = c • qDiracX q f Y := by
  simp only [qDiracX, map_smul, twistDirac_real_smul, Finset.smul_sum, TensorProduct.smul_tmul']

/-- `∂_{X_q} f(Y)` only depends on `f` near `Y`. -/
theorem qDiracX_congr (q : Fin 4) {f g : 𝔼 → ℍ𝔸} {Y : 𝔼} (h : f =ᶠ[𝓝 Y] g) :
    qDiracX q f Y = qDiracX q g Y := by
  have e : ∀ w b, smoothPartial b (fun y => qPart w (f y)) Y =
      smoothPartial b (fun y => qPart w (g y)) Y := fun w b =>
    smoothPartial_congr_of_eventuallyEq b (h.mono fun y hy => by simp only [hy])
  simp only [qDiracX, twistDirac, e]

variable {D : SmoothDomain (4 * n + 4)}

/-- **`C_{M,N}[g]` is differentiable off `∂Γ`**, on the parts. -/
theorem differentiableAt_qCoord_qTwistCauchy (M N : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ)
    {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (fun y => qCoord (qTwistCauchy D M N g y)) Y := by
  rw [differentiableAt_pi]
  intro w
  have h := ((contDiffOn_coord_twistCauchy (D := D) M N (hg w)).contDiffAt
    ((isClosed_domainBoundary D).isOpen_compl.mem_nhds hY)).differentiableAt (by simp)
  convert h using 1
  funext y
  simp only [qCoord, qPart_qTwistCauchy, cliffordCoordinates_apply]

end Derivative

/-! ## `C[G]` is Q-Hermitean monogenic and vanishes at infinity -/

section Monogenic

private theorem qMulSign_mul_self : ∀ r s : Fin 4, qMulSign r s * qMulSign r s = 1 := by decide

private theorem mono_tab : ∀ a b p r s : Fin 4,
    (∑ e, qSign (e - a) p * combTab (e - b) r s * qMulSign r s) * qMulSign p r =
      (∑ e, qSign (e - a) r * combTab (e - b) p s * qMulSign p s) * qMulSign r p := by
  decide

/-- The sign table behind the Q-Hermitean monogenicity of `C[G]` [ABBDeSS13, p. 9]: for `X`
with `X_{rrs} = 0` and `X_{prs} + X_{rps} = 0` (Lemma 1),
`∑_e ∑_{p,r,s} ε(e − a, p) K_{e−b}(r, s) u_p u_{r⊕s} X_{prs} = 0`. -/
private theorem sum_qDiracZ_col_eq_zero (X : Fin 4 → Fin 4 → Fin 4 → ℍ𝔸)
    (hd : ∀ r s, X r r s = 0) (hX : ∀ p r s, X p r s + X r p s = 0) (a b : Fin 4) :
    ∑ e, ∑ p, ∑ r, ∑ s, (qSign (e - a) p * combTab (e - b) r s) •
      (qu p * (qu (qMulIdx r s) * X p r s)) = 0 := by
  have hu : ∀ p r s, qu (m := 4 * n + 4) p * (qu (qMulIdx r s) * X p r s) =
      qMulSign r s • (qu p * qu r * (qu s * X p r s)) := fun p r s => by
    have h' : qu (m := 4 * n + 4) (qMulIdx r s) = qMulSign r s • (qu r * qu s) := by
      rw [(quatUnitsQ (m := 4 * n + 4)).u_mul_u r s, smul_smul, qMulSign_mul_self, one_smul]
    rw [h', smul_mul_assoc, mul_smul_comm]
    simp only [mul_assoc]
  have key : ∀ s, ∑ p, ∑ r, ∑ e, (qSign (e - a) p * combTab (e - b) r s) •
      (qu p * (qu (qMulIdx r s) * X p r s)) = 0 := fun s => by
    simp only [hu, smul_smul, ← Finset.sum_smul]
    have h := (quatUnitsQ (m := 4 * n + 4)).sum_sum_zsmul_u_mul
      (fun p r => ∑ e, qSign (e - a) p * combTab (e - b) r s * qMulSign r s)
      (fun p r => qu s * X p r s) 0 (fun r => by simp [hd])
      (fun r q _ => by rw [eq_neg_of_add_eq_zero_right (hX r q s)]; exact mul_neg (qu s) (X r q s))
      (fun p r => mono_tab a b p r s)
    rw [smul_zero] at h
    exact h
  refine (Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  refine (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans ?_
  refine (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_comm).trans ?_
  exact Finset.sum_eq_zero fun s _ => key s

variable {D : SmoothDomain (4 * n + 4)}

/-- The first column of `C[G]` through the table `combTab`. -/
theorem qCauchyCol_eq_sum (G : Fin 4 → 𝔼₂ → ℍ𝔸) (k : Fin 4) (y : 𝔼) :
    qCauchyCol D G k y = (1 / 4 : ℝ) • ∑ x : Fin 4 × Fin 4 × Fin 4,
      combTab (k - x.1) x.2.1 x.2.2 • (qu (qMulIdx x.2.1 x.2.2) *
        qTwistCauchy D (𝐌 x.2.1) (𝐌 x.2.2) (G x.1) y) := by
  simp only [qCauchyCol, qCauchyCoeff, qComb_eq_tab, ← Finset.smul_sum, Fintype.sum_prod_type]

private theorem qDiracX_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) (p k : Fin 4) :
    qDiracX p (qCauchyCol D G k) Y = (1 / 4 : ℝ) • ∑ c, ∑ r, ∑ s, combTab (k - c) r s •
      (qu (qMulIdx r s) * qDiracX p (qTwistCauchy D (𝐌 r) (𝐌 s) (G c)) Y) := by
  have e : qCauchyCol D G k = fun y => (1 / 4 : ℝ) • ∑ x : Fin 4 × Fin 4 × Fin 4,
      combTab (k - x.1) x.2.1 x.2.2 • (qu (qMulIdx x.2.1 x.2.2) *
        qTwistCauchy D (𝐌 x.2.1) (𝐌 x.2.2) (G x.1) y) := funext (qCauchyCol_eq_sum G k)
  have h := (qDiracX_sum_zsmul_qu p (fun x : Fin 4 × Fin 4 × Fin 4 => combTab (k - x.1) x.2.1 x.2.2)
    (fun x => qMulIdx x.2.1 x.2.2) (f := fun x => qTwistCauchy D (𝐌 x.2.1) (𝐌 x.2.2) (G x.1))
    fun x => differentiableAt_qCoord_qTwistCauchy _ _ (hG x.1) hY).2
  rw [e, qDiracX_smul, h]
  simp only [Fintype.sum_prod_type]

/-- **`C[G]` is Q-Hermitean monogenic off `∂Γ`** [ABBDeSS13, p. 9]: the first column
`∑_c A_{a−c}[g_c]` of `C[G]` satisfies `𝒟ᵀ C[G] = O` (Definition 3), from Lemma 1. -/
theorem isQMonogenicAt_qCauchyCol {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c)) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) : IsQMonogenicAt (qCauchyCol D G) Y := by
  unfold IsQMonogenicAt
  ext a b
  simp only [qDiracMatT, Matrix.zero_apply, qDiracZ, qDiracX_qCauchyCol hG hY]
  have e : ∀ e, (1 / 16 : ℝ) • ∑ p, qSign (e - a) p • (qu p * ((1 / 4 : ℝ) • ∑ c, ∑ r, ∑ s,
      combTab (e - b - c) r s • (qu (qMulIdx r s) *
        qDiracX p (qTwistCauchy D (𝐌 r) (𝐌 s) (G c)) Y))) =
      ∑ p, ∑ c, (1 / 64 : ℝ) • ∑ r, ∑ s, (qSign (e - a) p * combTab (e - (b + c)) r s) •
        (qu p * (qu (qMulIdx r s) * qDiracX p (qTwistCauchy D (𝐌 r) (𝐌 s) (G c)) Y)) :=
    fun e => by
      simp only [Finset.mul_sum, Finset.smul_sum, mul_smul_comm, sub_sub]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [mul_smul]
      module
  simp only [e]
  refine (Finset.sum_congr rfl fun e _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun c _ => ?_
  simp only [← Finset.smul_sum]
  rw [sum_qDiracZ_col_eq_zero (fun p r s => qDiracX p (qTwistCauchy D (𝐌 r) (𝐌 s) (G c)) Y)
    (fun r s => qDiracX_qTwistCauchy_self r s (hG c) hY)
    (fun p r s => qDiracX_qTwistCauchy_add p r s (hG c) hY) a (b + c), smul_zero]

/-- `qCoord` commutes with integer multiples. -/
theorem qCoord_zsmul (k : ℤ) (x : ℍ𝔸) : qCoord (k • x) = k • qCoord x :=
  map_zsmul qCoordEquiv k x

/-- `qCoord 0 = 0`. -/
theorem qCoord_zero : qCoord (0 : ℍ𝔸) = 0 := map_zero qCoordEquiv

/-- **`C[G]` vanishes at infinity** [ABBDeSS13, p. 9]: the entries of the first column of `C[G]`
tend to `0` (in coordinates) as `|Y| → ∞`. -/
theorem tendsto_qCauchyCol_cocompact {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QCont D (G c))
    (a : Fin 4) : Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (cocompact 𝔼) (𝓝 0) := by
  have hC : ∀ c r s, Tendsto (fun Y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) (G c) Y))
      (cocompact 𝔼) (𝓝 (qCoord 0)) := fun c r s => by
    rw [qCoord_zero]
    refine tendsto_pi_nhds.2 fun w => ?_
    have h := tendsto_twistCauchy_cocompact (quatSpin_spec r) (quatStructure_transpose_mul_self n r)
      (by omega) (𝐌 s) (hG c w)
    convert h using 1
    funext Y
    simp only [qCoord, qPart_qTwistCauchy, cliffordCoordinates_apply]
  have hT : ∀ x : Fin 4 × Fin 4 × Fin 4, Tendsto (fun Y => qCoord (qu (qMulIdx x.2.1 x.2.2) *
      qTwistCauchy D (𝐌 x.2.1) (𝐌 x.2.2) (G x.1) Y)) (cocompact 𝔼) (𝓝 0) := fun x => by
    have h := tendsto_qCoord_map (LinearMap.mulLeft ℝ (qu (qMulIdx x.2.1 x.2.2)))
      (hC x.1 x.2.1 x.2.2)
    simpa only [LinearMap.mulLeft_apply, mul_zero, qCoord_zero] using h
  have h := (tendsto_finsetSum Finset.univ fun x _ =>
    (hT x).const_smul (combTab (a - x.1) x.2.1 x.2.2)).const_smul (1 / 4 : ℝ)
  simp only [smul_zero, Finset.sum_const_zero] at h
  refine h.congr fun Y => ?_
  rw [qCauchyCol_eq_sum, qCoord_smul, qCoord_sum]
  simp only [qCoord_zsmul]

end Monogenic

/-! ## The diagonal case (7)–(10) -/

section Diagonal

variable {D : SmoothDomain (4 * n + 4)}

private theorem qComb_zero (T : Fin 4 → Fin 4 → ℍ𝔸) :
    qComb T 0 = (1 / 4 : ℝ) • (T 0 0 + T 1 1 + T 2 2 + T 3 3) := rfl

private theorem qComb_one (T : Fin 4 → Fin 4 → ℍ𝔸) :
    qComb T 1 = (1 / 4 : ℝ) • (T 0 0 - T 2 2 + qu 2 * (T 1 3 + T 3 1)) := rfl

private theorem qComb_two (T : Fin 4 → Fin 4 → ℍ𝔸) :
    qComb T 2 = (1 / 4 : ℝ) • (T 0 0 - T 1 1 + T 2 2 - T 3 3) := rfl

private theorem qComb_three (T : Fin 4 → Fin 4 → ℍ𝔸) :
    qComb T 3 = (1 / 4 : ℝ) • (T 0 0 - T 2 2 - qu 2 * (T 1 3 + T 3 1)) := rfl

private theorem eq_zero_of_qu_two_mul {x : ℍ𝔸} (h : qu 2 * x = 0) : x = 0 := by
  have h2 : (qu 2 * qu 2 : ℍ𝔸) = -1 := (quatUnitsQ (m := 4 * n + 4)).qj_sq
  have h3 : qu 2 * qu 2 * x = -x := by rw [h2]; exact neg_one_mul x
  calc x = -(qu 2 * (qu 2 * x)) := by rw [← mul_assoc, h3, neg_neg]
    _ = 0 := by rw [h, mul_zero, neg_zero]

/-- **[ABBDeSS13, (7)–(9)]**: `C[G₀]` is diagonal (the entries `1, 2, 3` of its first column
vanish) iff `C₀₀ g = C₂₂ g`, `C₁₃ g = −C₃₁ g` and `2 C₀₀ g = C₁₁ g + C₃₃ g`. -/
theorem qCauchyCol_diag_eq_zero_iff (g : 𝔼₂ → ℍ𝔸) (Y : 𝔼) :
    (qCauchyCol D (fun c => if c = 0 then g else 0) 1 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 2 Y = 0 ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 3 Y = 0) ↔
    (qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y ∧
      (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
        qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) := by
  simp only [qCauchyCol_diag, qCauchyCoeff, qComb_one, qComb_two, qComb_three]
  generalize qTwistCauchy D (𝐌 0) (𝐌 0) g Y = a
  generalize qTwistCauchy D (𝐌 1) (𝐌 1) g Y = b
  generalize qTwistCauchy D (𝐌 2) (𝐌 2) g Y = c
  generalize qTwistCauchy D (𝐌 3) (𝐌 3) g Y = d
  generalize qTwistCauchy D (𝐌 1) (𝐌 3) g Y = x
  generalize qTwistCauchy D (𝐌 3) (𝐌 1) g Y = y
  have h4 : (1 / 4 : ℝ) ≠ 0 := by norm_num
  simp only [smul_eq_zero, h4, false_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hac : a = c := by
      have : (2 : ℝ) • (a - c) = 0 := by
        rw [two_smul]
        calc a - c + (a - c) = (a - c + qu 2 * (x + y)) + (a - c - qu 2 * (x + y)) := by abel
          _ = 0 := by rw [h1, h3, add_zero]
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)
    have hxy : x + y = 0 := by
      apply eq_zero_of_qu_two_mul
      rw [hac, sub_self, zero_add] at h1
      exact h1
    refine ⟨hac, eq_neg_of_add_eq_zero_left hxy, ?_⟩
    rw [two_smul]
    calc a + a = a - b + c - d + (b + d) := by rw [hac]; abel
      _ = b + d := by rw [h2, zero_add]
  · rintro ⟨hac, hxy, h9⟩
    rw [hxy, neg_add_cancel, mul_zero, ← hac]
    refine ⟨by simp, ?_, by simp⟩
    rw [two_smul] at h9
    calc a - b + a - d = a + a - (b + d) := by abel
      _ = 0 := by rw [h9, sub_self]

/-- **[ABBDeSS13, (10)]**: under (7)–(9), the diagonal entry of `C[G₀]` is
`C₂₂ g = C₀₀ g = ½(C₁₁ g + C₃₃ g)`. -/
theorem qCauchyCol_diag_zero_eq {g : 𝔼₂ → ℍ𝔸} {Y : 𝔼}
    (h7 : qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h9 : (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = qTwistCauchy D (𝐌 0) (𝐌 0) g Y ∧
      qCauchyCol D (fun c => if c = 0 then g else 0) 0 Y = (1 / 2 : ℝ) •
        (qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) := by
  simp only [qCauchyCol_diag, qCauchyCoeff, qComb_zero]
  generalize qTwistCauchy D (𝐌 0) (𝐌 0) g Y = a at h7 h9 ⊢
  generalize qTwistCauchy D (𝐌 1) (𝐌 1) g Y = b at h7 h9 ⊢
  generalize qTwistCauchy D (𝐌 2) (𝐌 2) g Y = c at h7 h9 ⊢
  generalize qTwistCauchy D (𝐌 3) (𝐌 3) g Y = d at h7 h9 ⊢
  subst h7
  have e : (1 / 4 : ℝ) • (a + b + a + d) = a := by
    rw [show a + b + a + d = (2 : ℝ) • a + (b + d) by rw [two_smul]; abel, ← h9]
    module
  refine ⟨e, e, ?_⟩
  rw [e, ← h9, smul_smul]
  norm_num

private theorem qDiracX_add (q : Fin 4) {f g : 𝔼 → ℍ𝔸} {Y : 𝔼}
    (hf : DifferentiableAt ℝ (fun y => qCoord (f y)) Y)
    (hg : DifferentiableAt ℝ (fun y => qCoord (g y)) Y) :
    qDiracX q (fun y => f y + g y) Y = qDiracX q f Y + qDiracX q g Y := by
  have h := (qDiracX_sum q (f := ![f, g]) fun i => by fin_cases i; exacts [hf, hg]).2
  simpa [Fin.sum_univ_two] using h

private theorem qDiracX_neg (q : Fin 4) (f : 𝔼 → ℍ𝔸) (Y : 𝔼) :
    qDiracX q (fun y => -f y) Y = -qDiracX q f Y := by
  have e : (fun y => -f y) = fun y => (-1 : ℝ) • f y :=
    funext fun y => (neg_one_smul ℝ (f y)).symm
  rw [e, qDiracX_smul]
  exact neg_one_smul ℝ (qDiracX q f Y)

/-- **[ABBDeSS13, p. 10]**: if (7)–(9) hold off `∂Γ`, then off `∂Γ`
`∂_{Y₁} C₀₀ g = ∂_{Y₁} C₃₃ g = ∂_{Y₃} C₁₃ g = ∂_{Y₃} C₃₁ g = 0`,
`∂_{Y₃} C₀₀ g = ∂_{Y₃} C₁₁ g = 0`, and `∂_{Y₀} C₀₀ g = ∂_{Y₂} C₀₀ g = 0`. -/
theorem qDiracX_qTwistCauchy_of_diag {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g)
    (h7 : ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h8 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    qDiracX 1 (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y = 0 ∧
      qDiracX 1 (qTwistCauchy D (𝐌 3) (𝐌 3) g) Y = 0 ∧
      qDiracX 3 (qTwistCauchy D (𝐌 1) (𝐌 3) g) Y = 0 ∧
      qDiracX 3 (qTwistCauchy D (𝐌 3) (𝐌 1) g) Y = 0 ∧
      qDiracX 3 (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y = 0 ∧
      qDiracX 3 (qTwistCauchy D (𝐌 1) (𝐌 1) g) Y = 0 ∧
      qDiracX 0 (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y = 0 ∧
      qDiracX 2 (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y = 0 := by
  have hev : ∀ᶠ y in 𝓝 Y, y ∉ domainBoundary D :=
    (isClosed_domainBoundary D).isOpen_compl.mem_nhds hY
  have hd : ∀ r s, DifferentiableAt ℝ (fun y => qCoord (qTwistCauchy D (𝐌 r) (𝐌 s) g y)) Y :=
    fun r s => differentiableAt_qCoord_qTwistCauchy _ _ hg hY
  have hself : ∀ r s, qDiracX r (qTwistCauchy D (𝐌 r) (𝐌 s) g) Y = 0 := fun r s =>
    qDiracX_qTwistCauchy_self r s hg hY
  -- `∂_{Y₃} C₁₃ = −∂_{Y₃} C₃₁ = 0`, from (8)
  have h13 : qDiracX 3 (qTwistCauchy D (𝐌 1) (𝐌 3) g) Y = 0 := by
    rw [qDiracX_congr 3 (g := fun y => -qTwistCauchy D (𝐌 3) (𝐌 1) g y)
      (hev.mono fun y hy => h8 y hy), qDiracX_neg, hself, neg_zero]
  -- `∂_{Y₁} C₃₁ = −∂_{Y₁} C₁₃ = 0`, from (8)
  have h31 : qDiracX 1 (qTwistCauchy D (𝐌 3) (𝐌 1) g) Y = 0 := by
    rw [qDiracX_congr 1 (g := fun y => -qTwistCauchy D (𝐌 1) (𝐌 3) g y)
      (hev.mono fun y hy => by simp only [h8 y hy, neg_neg]), qDiracX_neg, hself, neg_zero]
  -- Lemma 1 (ii): `∂_{Y₁} C₃₃ = −∂_{Y₃} C₁₃`, `∂_{Y₃} C₁₁ = −∂_{Y₁} C₃₁`
  have h33 : qDiracX 1 (qTwistCauchy D (𝐌 3) (𝐌 3) g) Y = 0 := by
    have h := qDiracX_qTwistCauchy_add 1 3 3 hg hY
    rwa [h13, add_zero] at h
  have h11 : qDiracX 3 (qTwistCauchy D (𝐌 1) (𝐌 1) g) Y = 0 := by
    have h := qDiracX_qTwistCauchy_add 3 1 1 hg hY
    rwa [h31, add_zero] at h
  -- (9): `2 ∂ C₀₀ = ∂ C₁₁ + ∂ C₃₃`
  have h2 : ∀ q, (2 : ℝ) • qDiracX q (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y =
      qDiracX q (qTwistCauchy D (𝐌 1) (𝐌 1) g) Y + qDiracX q (qTwistCauchy D (𝐌 3) (𝐌 3) g) Y :=
    fun q => by
      rw [← qDiracX_smul, ← qDiracX_add q (hd 1 1) (hd 3 3)]
      exact qDiracX_congr q (hev.mono fun y hy => h9 y hy)
  have hz : ∀ {x : ℍ𝔸}, (2 : ℝ) • x = 0 → x = 0 := fun h =>
    (smul_eq_zero.1 h).resolve_left two_ne_zero
  refine ⟨hz ?_, h33, h13, hself 3 1, hz ?_, h11, hself 0 0, ?_⟩
  · rw [h2, hself, h33, add_zero]
  · rw [h2, h11, hself, add_zero]
  · rw [qDiracX_congr 2 (g := qTwistCauchy D (𝐌 2) (𝐌 2) g) (hev.mono fun y hy => h7 y hy),
      hself]

/-- **[ABBDeSS13, p. 10]**: if (7)–(9) hold off `∂Γ`, then `C₀₀ g` is q-Hermitean monogenic
off `∂Γ` (Definition 2). -/
theorem isQHMonogenicAt_qTwistCauchy_zero_zero {g : 𝔼₂ → ℍ𝔸} (hg : QCont D g)
    (h7 : ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 2) (𝐌 2) g Y)
    (h8 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    IsQHMonogenicAt (qTwistCauchy D (𝐌 0) (𝐌 0) g) Y := by
  obtain ⟨h1, -, -, -, h3, -, h0, h2⟩ := qDiracX_qTwistCauchy_of_diag hg h7 h8 h9 hY
  refine isQHMonogenicAt_iff.2 fun r => ?_
  fin_cases r
  exacts [h0, h1, h2, h3]

end Diagonal

/-! ## `𝓔𝒟ᵀ = δ` -/

section Distribution

private theorem qsmul_neg' (c : ℝ) (x : ℍ𝔸) : c • -x = -(c • x) := smul_neg c x

private theorem qzsmul_neg' (c : ℤ) (x : ℍ𝔸) : c • -x = -(c • x) := smul_neg c x

/-- `a(−x) = −(ax)` in `ℍ_{4n}`, stated for the instances of `ℍ𝔸` (mathlib's `mul_neg` does not
rewrite through them). -/
theorem qmul_neg' (a x : ℍ𝔸) : a * -x = -(a * x) := mul_neg a x

private theorem qsum_neg' (f : Fin 4 → ℍ𝔸) : ∑ i, -f i = -∑ i, f i :=
  Finset.sum_neg_distrib f

private theorem qRightDiracX_smul_one (q : Fin 4) (φ : 𝔼 → ℝ) (x : 𝔼) :
    qRightDiracX q (fun y => φ y • (1 : ℍ𝔸)) x =
      twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x ⊗ₜ (1 : ℍ[ℝ]) := by
  have e : ∀ w y, qPart w (φ y • (1 : ℍ𝔸)) = qCoordL w 1 • (φ y • (1 : 𝔸)) := fun w y => by
    rw [map_smul, Algebra.TensorProduct.one_def, qPart_tmul, smul_comm]
  simp only [qRightDiracX, e, twistRightDirac_real_smul, ← twistDirac_smul_one,
    TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, sum_qCoordL_smul_qb]

private theorem qKernel_mul_qRightDiracZ_smul_one (s' s : Fin 4) (φ : 𝔼 → ℝ) (x : 𝔼) :
    qKernel s' x * qRightDiracZ s (fun y => φ y • (1 : ℍ𝔸)) x = (1 / 16 : ℝ) • ∑ r, ∑ q,
      (qSignBar s' r * qSign s q) • (qu r * qu q *
        ((twistFund (𝐌 r) x * twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x) ⊗ₜ (1 : ℍ[ℝ]))) := by
  simp only [qKernel, qRightDiracZ, qRightDiracX_smul_one, ← qu_commute, qE]
  rw [sum_qu_mul_sum_qu]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

private theorem reverse_twistFund (M : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ) (x : 𝔼) :
    CliffordAlgebra.reverse (twistFund M x) = twistFund M x := by
  simp [twistFund, twistGen, CliffordAlgebra.reverse_ι]

private theorem reverse_twistDirac_smul_one (N : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ)
    (φ : 𝔼 → ℝ) (x : 𝔼) :
    CliffordAlgebra.reverse (twistDirac N (fun y => φ y • (1 : 𝔸)) x) =
      twistDirac N (fun y => φ y • (1 : 𝔸)) x := by
  simp [twistDirac, smoothPartial_real_smul_one, twistGen, CliffordAlgebra.reverse_ι]

private theorem coord_twistFund_mul_twistDirac (r q : Fin 4) (φ : 𝔼 → ℝ) (x : 𝔼) :
    𝔈 (twistFund (𝐌 r) x * twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x) =
      reverseCoordEquiv (4 * n + 4)
        (𝔈 (twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x)) := by
  rw [reverseCoordEquiv_euclideanCliffordCoordinateEquiv, CliffordAlgebra.reverse.map_mul,
    reverse_twistFund, reverse_twistDirac_smul_one]

/-- **[ABBDeSS13, Theorem 1] (`𝓔𝒟ᵀ = δ`)**, p. 6: for a real test function `φ` (of class `C¹`
with compact support), `∑_c ⟨𝓔_{a−c} ∂_{Z_{b−c}}, φ⟩ = δ_{ab} φ(0)`, the pairing
`⟨𝓔_s ∂_{Z_{s'}}, φ⟩ = −∫ 𝓔_s(X) (φ ∂_{Z_{s'}})(X) dV(X)`; with
`sum_pairing_qDiracZ_qKernel` (`𝒟ᵀ𝓔 = δ`) the whole of Theorem 1. -/
theorem sum_pairing_qKernel_qRightDiracZ {φ : 𝔼 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) (a b : Fin 4) :
    ∑ c, -qInt volume (fun x => qKernel (a - c) x * qRightDiracZ (b - c)
      (fun y => φ y • (1 : ℍ𝔸)) x) = if a = b then φ 0 • (1 : ℍ𝔸) else 0 := by
  set J : Fin 4 → Fin 4 → EuclideanCliffordCoordinates (4 * n + 4) := fun r q =>
    ∫ x, 𝔈 (twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x * twistFund (𝐌 r) x) with hJ
  have hint : ∀ r q, Integrable (fun x => 𝔈 (twistFund (𝐌 r) x *
      twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x)) := fun r q => by
    simp only [coord_twistFund_mul_twistDirac]
    exact (reverseCoordEquiv (4 * n + 4)).toContinuousLinearMap.integrable_comp
      (integrable_twistDirac_testFunction_mul_twistFund (𝐌 r) (𝐌 q) hφ hcs)
  have hQ : ∀ r q, QInt volume (fun x => (twistFund (𝐌 r) x *
      twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x) ⊗ₜ (1 : ℍ[ℝ])) := fun r q => by
    have := QInt.of_sum_tmul (μ := volume) (ι := Unit) (A := fun _ x =>
      twistFund (𝐌 r) x * twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x) (fun _ => 1)
      fun _ => hint r q
    simpa using this
  set T : Fin 4 → Fin 4 → ℍ𝔸 := fun r q =>
    -qInt volume (fun x => (twistFund (𝐌 r) x *
      twistDirac (𝐌 q) (fun y => φ y • (1 : 𝔸)) x) ⊗ₜ (1 : ℍ[ℝ])) with hTdef
  have hT : ∀ r q, T r q =
      (𝔈).symm (-reverseCoordEquiv (4 * n + 4) (J r q)) ⊗ₜ (1 : ℍ[ℝ]) := fun r q => by
    simp only [hTdef]
    rw [qInt_tmul_one _ (hint r q), ← TensorProduct.neg_tmul, rInt]
    congr 1
    rw [← map_neg, hJ, ← (reverseCoordEquiv (4 * n + 4)).integral_comp_comm]
    simp only [← coord_twistFund_mul_twistDirac]
  have hd : ∀ r, T r r = φ 0 • (1 : ℍ𝔸) := fun r => by
    rw [hT, ← map_neg, hJ]
    simp only
    rw [integral_twistDirac_mul_twistFund_self (quatStructure_transpose_mul_self n r) hφ hcs,
      reverseCoordEquiv_euclideanCliffordCoordinateEquiv, LinearEquiv.symm_apply_apply, map_smul,
      CliffordAlgebra.reverse.map_one, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul']
  have hTs : ∀ r q, r ≠ q → T q r = -T r q := fun r q hrq => by
    rw [hT, hT, ← TensorProduct.neg_tmul]
    congr 1
    have h := integral_twistDirac_mul_twistFund_add (quatStructure_transpose_mul_add n hrq) hφ hcs
    have h' : J q r = -J r q := by
      simp only [hJ]
      exact eq_neg_of_add_eq_zero_right h
    simp only [h', map_neg, neg_neg]
  have hpat := quatUnitsQ.sum_patA T (φ 0 • (1 : ℍ𝔸)) hd hTs a b
  have e : ∀ c, -qInt volume (fun x => qKernel (a - c) x * qRightDiracZ (b - c)
      (fun y => φ y • (1 : ℍ𝔸)) x) = (1 / 16 : ℝ) • ∑ r, ∑ q,
        (qSignBar (a - c) r * qSign (b - c) q) • (qu r * qu q * T r q) := fun c => by
    simp only [qKernel_mul_qRightDiracZ_smul_one]
    rw [qInt_expand (fun r q => hQ r q), ← qsmul_neg']
    congr 1
    simp only [hTdef, ← qsum_neg', ← qzsmul_neg', ← qmul_neg']
  simp only [e, ← Finset.smul_sum]
  rw [hpat]
  split_ifs
  · rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
    norm_num
  · simp

end Distribution

/-! ## Definition 3 on the first column -/

/-- **[ABBDeSS13, Definition 3 and (3)], p. 7**: `𝒟ᵀG = O` for the circulant `G = circ(g)` iff its
first column vanishes, `∑_c ∂_{Z_{c−a}} g_c = 0` for `a = 0, …, 3` (the printed system). -/
theorem isQMonogenicAt_iff_column {g : Fin 4 → 𝔼 → ℍ𝔸} {x : 𝔼} :
    IsQMonogenicAt g x ↔ ∀ a, ∑ c, qDiracZ (c - a) (g c) x = 0 := by
  constructor
  · intro h a
    have := congrFun (congrFun h a) 0
    simpa [qDiracMatT] using this
  · intro h
    funext a b
    have e : ∑ c, qDiracZ (c - a) (g (c - b)) x = ∑ c, qDiracZ (c - (a - b)) (g c) x :=
      (Equiv.subRight b).sum_comp (fun c => qDiracZ (c - (a - b)) (g c) x) |>.symm.trans
        (by simp [sub_sub_sub_cancel_right]) |>.symm
    simpa [qDiracMatT, e] using h (a - b)

end CliffordAnalysis
