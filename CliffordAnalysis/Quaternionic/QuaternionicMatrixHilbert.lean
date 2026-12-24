/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Quaternionic.QuaternionicTransforms
public import ClassicalAnalysis.Operator.CirculantQuaternionInvolution

/-!
# The Q-Hermitean Cauchy and Hilbert transforms of circulant matrix functions

[ABBDeSS13, §§3–4]. On `ℝ^{4n}` (`EuclideanPoint (4 * n + 4)`), for a smooth domain `Γ⁺` with
boundary `∂Γ` and a circulant matrix function with first column `G = (G₀, G₁, G₂, G₃)` of
`ℍ_{4n}`-valued densities, the Q-Hermitean Cauchy integral `C[G]` and Hilbert transform `H[G]` are
the circulant matrices with first columns `qCauchyCol D G` and `qHilbertCol D G` (the printed
column `qComb` of the `C_{r,s}`, resp. `H_{r,s}`, [ABBDeSS13, p. 9 and (11)]):

* **[ABBDeSS13, Theorem 3]**, p. 12: for `ν`-Hölder entries, `0 < ν ≤ 1`, the continuous limit
  values `C^±[G](U) = ½(H[G](U) ± G(U))`, `U ∈ ∂Γ` (`tendsto_qCauchyCol_domainInner`,
  `tendsto_qCauchyCol_domainOuter`), from Lemma 2 entry by entry: the printed combination of the
  densities `−n_r n_s g` is `(g, 0, 0, 0)` on `∂Γ`; **[ABBDeSS13, Corollary 2]**, p. 12, the case
  `G₀ = circ(g, 0, 0, 0)` (`tendsto_qCauchyCol_diag_domainInner`,
  `tendsto_qCauchyCol_diag_domainOuter`);
* **[ABBDeSS13, Corollary 1]**, p. 12: under (8) `C_{1,3} g = −C_{3,1} g` and (9)
  `2C_{0,0} g = C_{1,1} g + C_{3,3} g` off `∂Γ`, `C_{0,0} g = C_{1,1} g = C_{3,3} g` off `∂Γ`
  (`qTwistCauchy_eq_of_diag`): on each part `C₀₀ − C₁₁` is `∂_{X₃}`-monogenic off `∂Γ` (Lemma 1),
  vanishes at infinity and has no jump across `∂Γ`, so it vanishes by removability
  (`eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue_rot`); likewise `C₀₀ − C₃₃` with
  `∂_{X₁}`;
* **[ABBDeSS13, Theorem 4 (i)]**, p. 13: `H` is additive and real homogeneous on Hölder columns
  (`qHilbertCol_add`, `qHilbertCol_smul`) and bounded on `C^{0,ν}(Γ)`, `0 < ν < 1`: parts
  `ν`-Hölder with constant `L` and bounded by `M` go to parts `ν`-Hölder with constant `C(M + L)`
  and bounded by `C(M + L)` (`exists_holderBound_qHilbertCol`, from Privalov's theorem for each
  `H_{r,s}`);
* **[ABBDeSS13, Theorem 4 (ii)]**, p. 13: `H² = I` on `C^{0,ν}(Γ)`, `0 < ν < 1`
  (`qHilbertCol_qHilbertCol`). The proof here replaces the paper's appeal to the Q-Hermitean
  Cauchy formula by the Fourier diagonalization of the circulant structure: on the real vector
  space `C^{0,ν}(Γ)` (`QHolderDensity`, the densities with `ν`-Hölder parts vanishing off `∂Γ`),
  `H` is the circulant operator (`jCircOp`) over the left multiplication by `j` (`qHolderJ`) of the
  Fourier operators `H_{P_m,P_m}` (`qFourierHilbert`, `qHilbertMatOp`, `qHilbertMatOp_apply`),
  with `H_{P₁,P₁} = ½(H₁₁ + H₃₃ − (H₁₃ + H₃₁))` and `H_{P₃,P₃} = ½(H₁₁ + H₃₃ + (H₁₃ + H₃₁))` on
  `∂Γ` (the Cauchy integrals are bilinear in the matrices and both sides are boundary values from
  inside); each `H_{P_m,P_m}` is an involution commuting with `j`
  (`qHilbertMatOp_comp_self`);
* **the projections** `P = ½(I + H)`, `Q = ½(I − H)`, p. 13: `P G = C⁺[G]`, `−Q G = C⁻[G]` on `∂Γ`
  (`involutionPlus_qHilbertMatOp_apply`, `involutionMinus_qHilbertMatOp_apply`), `P + Q = I`,
  `P − Q = H`, `P² = P`, `Q² = Q`, `PQ = QP = O` (`qHilbertMatOp_projections`) and
  `C^{0,ν}(Γ) = P C^{0,ν}(Γ) ⊕ Q C^{0,ν}(Γ)` (`isCompl_range_involutionPlus_qHilbertMatOp`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => EuclideanCliffordAlgebra (4 * n + 4)
local notation "ℍ𝔸" => QAlg (4 * n + 4)
local notation "𝔼" => EuclideanPoint (4 * n + 4)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (4 * n + 4))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (4 * n + 4)
local notation "𝔢" => euclideanSpaceEquiv (4 * n + 4)
local notation "𝐌" => quatStructure n
local notation "𝕄at" => Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ

/-! ## Algebraic and topological helpers -/

section Helpers

variable {m : ℕ}

/-- The parts of `j λ`: `(j λ)₀ = −λ₂`, `(j λ)₁ = λ₃`, `(j λ)₂ = λ₀`, `(j λ)₃ = −λ₁`. -/
private theorem qPart_qu_two_mul (x : QAlg m) (w : Fin 4) :
    qPart w (qu 2 * x) = ![-qPart 2 x, qPart 3 x, qPart 0 x, -qPart 1 x] w := by
  conv_lhs => rw [eq_sum_qPart x]
  simp only [qu_eq, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_sum,
    qPart_tmul, qb_mul_qb, map_zsmul, qCoordL_qb]
  fin_cases w <;> simp [Fin.sum_univ_four, qMulSign, qMulIdx]

/-- `j (j λ) = −λ`. -/
private theorem qu_two_mul_qu_two_mul (x : QAlg m) : qu 2 * (qu 2 * x) = -x := by
  rw [← mul_assoc, show qu (m := m) 2 * qu 2 = -1 from (quatUnitsQ (m := m)).qj_sq]
  exact neg_one_mul x

variable {ι : Type*} {l : Filter ι} {F F' : ι → QAlg m} {x x' : QAlg m}

private theorem tendsto_qCoord_add (h : Tendsto (fun i => qCoord (F i)) l (𝓝 (qCoord x)))
    (h' : Tendsto (fun i => qCoord (F' i)) l (𝓝 (qCoord x'))) :
    Tendsto (fun i => qCoord (F i + F' i)) l (𝓝 (qCoord (x + x'))) := by
  simp only [qCoord_add]
  exact h.add h'

private theorem tendsto_qCoord_sub (h : Tendsto (fun i => qCoord (F i)) l (𝓝 (qCoord x)))
    (h' : Tendsto (fun i => qCoord (F' i)) l (𝓝 (qCoord x'))) :
    Tendsto (fun i => qCoord (F i - F' i)) l (𝓝 (qCoord (x - x'))) := by
  simp only [qCoord_sub]
  exact h.sub h'

private theorem tendsto_qCoord_smul' (c : ℝ)
    (h : Tendsto (fun i => qCoord (F i)) l (𝓝 (qCoord x))) :
    Tendsto (fun i => qCoord (c • F i)) l (𝓝 (qCoord (c • x))) := by
  simp only [qCoord_smul]
  exact h.const_smul c

private theorem tendsto_qCoord_qu_mul (h : Tendsto (fun i => qCoord (F i)) l (𝓝 (qCoord x))) :
    Tendsto (fun i => qCoord (qu 2 * F i)) l (𝓝 (qCoord (qu 2 * x))) :=
  tendsto_qCoord_map (LinearMap.mulLeft ℝ (qu 2)) h

end Helpers

/-! ## The printed combination -/

section Comb

private theorem qComb_add (T T' : Fin 4 → Fin 4 → ℍ𝔸) (k : Fin 4) :
    qComb (fun r s => T r s + T' r s) k = qComb T k + qComb T' k := by
  fin_cases k <;> simp only [qComb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, mul_add] <;> module

private theorem qComb_smul (c : ℝ) (T : Fin 4 → Fin 4 → ℍ𝔸) (k : Fin 4) :
    qComb (fun r s => c • T r s) k = c • qComb T k := by
  fin_cases k <;> simp only [qComb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val, ← smul_add, mul_smul_comm] <;> module

private theorem qComb_neg (T : Fin 4 → Fin 4 → ℍ𝔸) (k : Fin 4) :
    qComb (fun r s => -T r s) k = -qComb T k := by
  calc qComb (fun r s => -T r s) k = qComb (fun r s => (-1 : ℝ) • T r s) k := by
        congr 1
    _ = (-1 : ℝ) • qComb T k := qComb_smul _ _ _
    _ = -qComb T k := neg_one_smul ℝ (qComb T k)

private theorem tendsto_qComb {ι : Type*} {l : Filter ι} {F : ι → Fin 4 → Fin 4 → ℍ𝔸}
    {L : Fin 4 → Fin 4 → ℍ𝔸} (h : ∀ r s, Tendsto (fun i => qCoord (F i r s)) l (𝓝 (qCoord (L r s))))
    (k : Fin 4) : Tendsto (fun i => qCoord (qComb (F i) k)) l (𝓝 (qCoord (qComb L k))) := by
  fin_cases k <;> simp only [qComb, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
  · exact tendsto_qCoord_smul' _ (tendsto_qCoord_add (tendsto_qCoord_add
      (tendsto_qCoord_add (h 0 0) (h 1 1)) (h 2 2)) (h 3 3))
  · exact tendsto_qCoord_smul' _ (tendsto_qCoord_add (tendsto_qCoord_sub (h 0 0) (h 2 2))
      (tendsto_qCoord_qu_mul (tendsto_qCoord_add (h 1 3) (h 3 1))))
  · exact tendsto_qCoord_smul' _ (tendsto_qCoord_sub (tendsto_qCoord_add
      (tendsto_qCoord_sub (h 0 0) (h 1 1)) (h 2 2)) (h 3 3))
  · exact tendsto_qCoord_smul' _ (tendsto_qCoord_sub (tendsto_qCoord_sub (h 0 0) (h 2 2))
      (tendsto_qCoord_qu_mul (tendsto_qCoord_add (h 1 3) (h 3 1))))

variable {D : SmoothDomain (4 * n + 4)}

private theorem qTwistDensity_self {P : 𝕄at} (hP : P.transpose * P = 1) (g : 𝔼₂ → ℍ𝔸) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : qTwistDensity D P P g ξ = g ξ :=
  qext fun w => by rw [qPart_qTwistDensity, twistDensity_self hP _ hξ]

/-- The printed combination of the densities `−n_r n_s g` is `(g, 0, 0, 0)` on `∂Γ`. -/
private theorem qComb_qTwistDensity (g : 𝔼₂ → ℍ𝔸) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) (k : Fin 4) :
    qComb (fun r s => qTwistDensity D (𝐌 r) (𝐌 s) g ξ) k = if k = 0 then g ξ else 0 := by
  have hd : ∀ r, qTwistDensity D (𝐌 r) (𝐌 r) g ξ = g ξ := fun r =>
    qTwistDensity_self (quatStructure_transpose_mul_self n r) g hξ
  have h13 : qTwistDensity D (𝐌 1) (𝐌 3) g ξ + qTwistDensity D (𝐌 3) (𝐌 1) g ξ = 0 := by
    simpa using qTwistDensity_add_qTwistDensity (D := D) 1 3 g hξ
  fin_cases k <;> simp [qComb, hd, h13]
  module

end Comb

/-! ## [ABBDeSS13, Theorem 3 and Corollary 2] -/

section Theorem3

variable {D : SmoothDomain (4 * n + 4)}

private theorem qHolder_zero (ν : ℝ≥0) : QHolder D ν (0 : 𝔼₂ → ℍ𝔸) :=
  fun _ => ⟨0, fun x _ y _ => by simp⟩

variable {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
include hν hν1

private theorem tendsto_qCauchyCoeff_domainInner (k : Fin 4) {h : 𝔼₂ → ℍ𝔸} (hh : QHolder D ν h)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCoeff D k h Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • qHilbertCoeff D k h ξ +
        (2 : ℝ)⁻¹ • (if k = 0 then h ξ else 0)))) := by
  have := tendsto_qComb (F := fun Y r s => qTwistCauchy D (𝐌 r) (𝐌 s) h Y)
    (fun r s => tendsto_qTwistCauchy_domainInner (quatSpin_spec r)
      (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hh hξ) k
  rw [qComb_add, qComb_smul, qComb_smul, qComb_qTwistDensity h hξ] at this
  convert this using 3
  · rfl
  · exact add_comm _ _

private theorem tendsto_qCauchyCoeff_domainOuter (k : Fin 4) {h : 𝔼₂ → ℍ𝔸} (hh : QHolder D ν h)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCoeff D k h Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • qHilbertCoeff D k h ξ -
        (2 : ℝ)⁻¹ • (if k = 0 then h ξ else 0)))) := by
  have := tendsto_qComb (F := fun Y r s => qTwistCauchy D (𝐌 r) (𝐌 s) h Y)
    (fun r s => tendsto_qTwistCauchy_domainOuter (quatSpin_spec r)
      (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hh hξ) k
  rw [qComb_add, qComb_neg, qComb_smul, qComb_smul, qComb_qTwistDensity h hξ] at this
  convert this using 3
  · rfl
  · rw [sub_eq_add_neg]
    exact add_comm _ _

/-- **[ABBDeSS13, Theorem 3], from inside**, p. 12: for a circulant matrix function `G` with
`ν`-Hölder entries (first column `G`), `0 < ν ≤ 1`, the Q-Hermitean Cauchy integral has the
continuous interior limit values `C⁺[G](U) = ½(H[G](U) + G(U))`, `U ∈ ∂Γ`. -/
theorem tendsto_qCauchyCol_domainInner {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c))
    (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ + G a ξ)))) := by
  have h := tendsto_finsetSum Finset.univ fun c _ =>
    tendsto_qCauchyCoeff_domainInner hν hν1 (a - c) (hG c) hξ
  simp only [← qCoord_sum] at h
  convert h using 3
  · rfl
  · rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← smul_add]
    simp [qHilbertCol, sub_eq_zero]

/-- **[ABBDeSS13, Theorem 3], from outside**, p. 12: `C⁻[G](U) = ½(H[G](U) − G(U))`,
`U ∈ ∂Γ`. -/
theorem tendsto_qCauchyCol_domainOuter {G : Fin 4 → 𝔼₂ → ℍ𝔸} (hG : ∀ c, QHolder D ν (G c))
    (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D G a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D G a ξ - G a ξ)))) := by
  have h := tendsto_finsetSum Finset.univ fun c _ =>
    tendsto_qCauchyCoeff_domainOuter hν hν1 (a - c) (hG c) hξ
  simp only [← qCoord_sum] at h
  convert h using 3
  · rfl
  · rw [Finset.sum_sub_distrib, ← Finset.smul_sum, ← Finset.smul_sum, ← smul_sub]
    simp [qHilbertCol, sub_eq_zero]

/-- **[ABBDeSS13, Corollary 2], from inside**, p. 12: for `g` `ν`-Hölder, `0 < ν ≤ 1`, the
Q-Hermitean Cauchy transform of `G₀ = circ(g, 0, 0, 0)` has the interior limit values
`C⁺[G₀](U) = ½(H[G₀](U) + G₀(U))`. -/
theorem tendsto_qCauchyCol_diag_domainInner {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) (a : Fin 4)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D ![g, 0, 0, 0] a Y)) (𝓝[domainInner D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D ![g, 0, 0, 0] a ξ + ![g, 0, 0, 0] a ξ)))) :=
  tendsto_qCauchyCol_domainInner hν hν1
    (fun c => by fin_cases c <;> simp [hg, qHolder_zero]) a hξ

/-- **[ABBDeSS13, Corollary 2], from outside**, p. 12:
`C⁻[G₀](U) = ½(H[G₀](U) − G₀(U))`. -/
theorem tendsto_qCauchyCol_diag_domainOuter {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) (a : Fin 4)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    Tendsto (fun Y => qCoord (qCauchyCol D ![g, 0, 0, 0] a Y)) (𝓝[domainOuter D] (𝔢 ξ))
      (𝓝 (qCoord ((2 : ℝ)⁻¹ • (qHilbertCol D ![g, 0, 0, 0] a ξ - ![g, 0, 0, 0] a ξ)))) :=
  tendsto_qCauchyCol_domainOuter hν hν1
    (fun c => by fin_cases c <;> simp [hg, qHolder_zero]) a hξ

end Theorem3

/-! ## [ABBDeSS13, Corollary 1] -/

section Corollary1

variable {D : SmoothDomain (4 * n + 4)}

/-- `∂_M f(x)` only depends on `f` near `x`. -/
theorem twistDirac_congr_nhds (M : 𝕄at) {f f' : 𝔼 → 𝔸} {x : 𝔼} (h : f =ᶠ[𝓝 x] f') :
    twistDirac M f x = twistDirac M f' x := by
  simp only [twistDirac, smoothPartial_congr_of_eventuallyEq _ h]

/-- `∂_M` is additive on functions differentiable at the point. -/
theorem twistDirac_add_apply (M : 𝕄at) {f f' : 𝔼 → 𝔸} {x : 𝔼}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hf' : DifferentiableAt ℝ (cliffordCoordinates f') x) :
    twistDirac M (fun y => f y + f' y) x = twistDirac M f x + twistDirac M f' x := by
  simp only [twistDirac, smoothPartial_add_apply _ hf hf', mul_add, Finset.sum_add_distrib]

/-- The coordinates of a difference. -/
private theorem cliffordCoordinates_sub' (f f' : 𝔼 → 𝔸) :
    cliffordCoordinates (fun y => f y - f' y) =
      fun y => cliffordCoordinates f y - cliffordCoordinates f' y := by
  funext y
  simp [cliffordCoordinates_apply]

/-- `∂_M` is subtractive on functions differentiable at the point. -/
theorem twistDirac_sub_apply (M : 𝕄at) {f f' : 𝔼 → 𝔸} {x : 𝔼}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hf' : DifferentiableAt ℝ (cliffordCoordinates f') x) :
    twistDirac M (fun y => f y - f' y) x = twistDirac M f x - twistDirac M f' x := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates fun y => f y - f' y) x := by
    rw [cliffordCoordinates_sub']
    exact hf.sub hf'
  rw [eq_sub_iff_add_eq, ← twistDirac_add_apply M hd hf']
  simp only [sub_add_cancel]

private theorem differentiableAt_coord_twistCauchy (M N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    DifferentiableAt ℝ (cliffordCoordinates (twistCauchy D M N u)) Y :=
  ((contDiffOn_coord_twistCauchy M N hu).contDiffAt
    ((isClosed_domainBoundary D).isOpen_compl.mem_nhds hY)).differentiableAt (by simp)

/-- The derivative computation of [ABBDeSS13, §3 and proof of Corollary 1]: under (8) and (9),
`∂_{X_p}(C₀₀ − C_{qq}) = 0` off `∂Γ`, `{p, q} = {1, 3}`. -/
private theorem twistDirac_twistCauchy_sub_eq_zero {p q : Fin 4} (hpq : p ≠ q) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary)
    (h8 : ∀ Y ∉ domainBoundary D,
      twistCauchy D (𝐌 p) (𝐌 q) u Y = -twistCauchy D (𝐌 q) (𝐌 p) u Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • twistCauchy D (𝐌 0) (𝐌 0) u Y =
      twistCauchy D (𝐌 p) (𝐌 p) u Y + twistCauchy D (𝐌 q) (𝐌 q) u Y)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    twistDirac (𝐌 p) (fun y => twistCauchy D (𝐌 0) (𝐌 0) u y - twistCauchy D (𝐌 q) (𝐌 q) u y)
      Y = 0 := by
  have hO : (domainBoundary D)ᶜ ∈ 𝓝 Y := (isClosed_domainBoundary D).isOpen_compl.mem_nhds hY
  have hd := fun r s => differentiableAt_coord_twistCauchy (D := D) (𝐌 r) (𝐌 s) hu hY
  have hself := fun r s => twistDirac_twistCauchy_self (D := D)
    (quatStructure_transpose_mul_self n r) (𝐌 s) hu hY
  -- `∂_q C_{pq} = −∂_q C_{qp} = 0`
  have h2 : twistDirac (𝐌 q) (twistCauchy D (𝐌 p) (𝐌 q) u) Y = 0 := by
    have e : twistCauchy D (𝐌 p) (𝐌 q) u =ᶠ[𝓝 Y]
        fun y => (-1 : ℝ) • twistCauchy D (𝐌 q) (𝐌 p) u y := by
      filter_upwards [hO] with y hy
      rw [h8 y hy, neg_one_smul]
    rw [twistDirac_congr_nhds _ e, twistDirac_real_smul, hself, smul_zero]
  -- `∂_p C_{qq} = −∂_q C_{pq} = 0`
  have h3 : twistDirac (𝐌 p) (twistCauchy D (𝐌 q) (𝐌 q) u) Y = 0 := by
    have := twistDirac_twistCauchy_add (D := D)
      (quatStructure_transpose_mul_add (n := n) hpq.symm) (𝐌 q) hu hY
    rwa [h2, add_zero] at this
  -- `2 ∂_p C₀₀ = ∂_p C_{pp} + ∂_p C_{qq} = 0`
  have h5 : twistDirac (𝐌 p) (twistCauchy D (𝐌 0) (𝐌 0) u) Y = 0 := by
    have e : (fun y => (2 : ℝ) • twistCauchy D (𝐌 0) (𝐌 0) u y) =ᶠ[𝓝 Y]
        fun y => twistCauchy D (𝐌 p) (𝐌 p) u y + twistCauchy D (𝐌 q) (𝐌 q) u y := by
      filter_upwards [hO] with y hy
      exact h9 y hy
    have := twistDirac_congr_nhds (𝐌 p) e
    rw [twistDirac_real_smul, twistDirac_add_apply _ (hd p p) (hd q q), hself, h3,
      add_zero] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [twistDirac_sub_apply _ (hd 0 0) (hd q q), h5, h3, sub_zero]

end Corollary1

section Corollary1Proof

variable {D : SmoothDomain (4 * n + 4)}

private theorem hasInnerBoundaryValue_sub {F F' : 𝔼 → 𝔸} {h h' : HypersurfaceL2 D}
    (hF : ContinuousOn (cliffordCoordinates F) (domainInner D))
    (hF' : ContinuousOn (cliffordCoordinates F') (domainInner D))
    (hh : HasInnerBoundaryValue D F h) (hh' : HasInnerBoundaryValue D F' h') :
    HasInnerBoundaryValue D (fun x => F x - F' x) (h - h') := by
  refine (hh.sub hh').congr' ?_
  filter_upwards [eventually_memLp_innerTrace hF, eventually_memLp_innerTrace hF'] with t ht ht'
  rw [← boundaryL2_sub ht ht']
  rfl

private theorem hasOuterBoundaryValue_sub {F F' : 𝔼 → 𝔸} {h h' : HypersurfaceL2 D}
    (hF : ContinuousOn (cliffordCoordinates F) (domainOuter D))
    (hF' : ContinuousOn (cliffordCoordinates F') (domainOuter D))
    (hh : HasOuterBoundaryValue D F h) (hh' : HasOuterBoundaryValue D F' h') :
    HasOuterBoundaryValue D (fun x => F x - F' x) (h - h') := by
  refine (hh.sub hh').congr' ?_
  filter_upwards [eventually_memLp_outerTrace hF, eventually_memLp_outerTrace hF'] with t ht ht'
  rw [← boundaryL2_sub ht ht']
  rfl

/-- `H_{P,N}[u]` is continuous on `∂Γ` for a `ν`-Hölder `u`, `0 < ν ≤ 1`. -/
private theorem continuousOn_coord_twistHilbert {P : 𝕄at}
    {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
    (hs : ∀ v : Fin (4 * n + 4) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
    {ν L : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1) (N : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) :
    ContinuousOn (fun ξ => 𝔈 (twistHilbert D P N u ξ)) D.boundary := by
  obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) P N hν hν1 hu
  have hH := continuousOn_coord_hypersurfaceHilbert_of_holderOnWith (D := D) (by omega) hν hν1
    (holderOnWith_spinAd (star s) hL')
  refine ((spinAdCoord s).continuous.comp_continuousOn hH).congr fun ξ _ => ?_
  simp only [Function.comp_apply, spinAdCoord_apply, twistHilbert_eq_rotHilbert hs, rotHilbert]

/-- [ABBDeSS13, proof of Corollary 1] on one part: `C₀₀ − C_{qq}` is `∂_{X_p}`-monogenic off
`∂Γ`, vanishes at infinity and has no jump across `∂Γ`, so it vanishes. -/
private theorem twistCauchy_eq_of_diag {ν L : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1) {p q : Fin 4}
    (hpq : p ≠ q) {u : 𝔼₂ → 𝔸} (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary)
    (h8 : ∀ Y ∉ domainBoundary D,
      twistCauchy D (𝐌 p) (𝐌 q) u Y = -twistCauchy D (𝐌 q) (𝐌 p) u Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • twistCauchy D (𝐌 0) (𝐌 0) u Y =
      twistCauchy D (𝐌 p) (𝐌 p) u Y + twistCauchy D (𝐌 q) (𝐌 q) u Y)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    twistCauchy D (𝐌 0) (𝐌 0) u Y = twistCauchy D (𝐌 q) (𝐌 q) u Y := by
  have hc := hu.continuousOn hν
  have hO := (isClosed_domainBoundary D).isOpen_compl
  have hin : domainInner D ⊆ (domainBoundary D)ᶜ := fun x hx =>
    notMem_domainBoundary_of_mem_domainInner D hx
  have hout : domainOuter D ⊆ (domainBoundary D)ᶜ := fun x hx =>
    notMem_domainBoundary_of_mem_domainOuter D hx
  have hsm := fun r => contDiffOn_coord_twistCauchy (D := D) (𝐌 r) (𝐌 r) hc
  have hF := (hsm 0).sub (hsm q)
  rw [← cliffordCoordinates_sub'] at hF
  have hD : ∀ x ∈ (domainBoundary D)ᶜ, twistDirac (𝐌 p)
      (fun y => twistCauchy D (𝐌 0) (𝐌 0) u y - twistCauchy D (𝐌 q) (𝐌 q) u y) x = 0 :=
    fun x hx => twistDirac_twistCauchy_sub_eq_zero hpq hc h8 h9 hx
  have hmi := smoothMonogenicOnNhd_spinAd_of_twistDirac (quatSpin_spec p) (isOpen_domainInner D)
    (hF.mono hin) fun x hx => hD x (hin hx)
  have hmo := smoothMonogenicOnNhd_spinAd_of_twistDirac (quatSpin_spec p) (isOpen_domainOuter D)
    (hF.mono hout) fun x hx => hD x (hout hx)
  have hP := fun r => quatStructure_transpose_mul_self n r
  have hl := (tendsto_twistCauchy_cocompact (quatSpin_spec 0) (hP 0) (by omega) (𝐌 0) hc).sub
    (tendsto_twistCauchy_cocompact (quatSpin_spec q) (hP q) (by omega) (𝐌 q) hc)
  rw [sub_zero] at hl
  have hFl : Tendsto (cliffordCoordinates
      fun y => twistCauchy D (𝐌 0) (𝐌 0) u y - twistCauchy D (𝐌 q) (𝐌 q) u y)
      (cocompact _) (𝓝 0) := by
    rw [cliffordCoordinates_sub']
    exact hl
  have hi := hasInnerBoundaryValue_sub ((hsm 0).continuousOn.mono hin)
    ((hsm q).continuousOn.mono hin)
    (hasInnerBoundaryValue_twistCauchy (quatSpin_spec 0) (hP 0) (by omega) hν hν1 (𝐌 0) hu)
    (hasInnerBoundaryValue_twistCauchy (quatSpin_spec q) (hP q) (by omega) hν hν1 (𝐌 q) hu)
  have ho := hasOuterBoundaryValue_sub ((hsm 0).continuousOn.mono hout)
    ((hsm q).continuousOn.mono hout)
    (hasOuterBoundaryValue_twistCauchy (quatSpin_spec 0) (hP 0) (by omega) hν hν1 (𝐌 0) hu)
    (hasOuterBoundaryValue_twistCauchy (quatSpin_spec q) (hP q) (by omega) hν hν1 (𝐌 q) hu)
  have hw : ∀ r, ContinuousOn (fun ξ => 𝔈 (twistDensity D (𝐌 r) (𝐌 r) u ξ)) D.boundary :=
    fun r => by
      obtain ⟨L', hL'⟩ := exists_holderOnWith_twistDensity (D := D) (𝐌 r) (𝐌 r) hν hν1 hu
      exact hL'.continuousOn hν
  have hH : ∀ r, ContinuousOn (fun ξ => 𝔈 (twistHilbert D (𝐌 r) (𝐌 r) u ξ)) D.boundary :=
    fun r => continuousOn_coord_twistHilbert (quatSpin_spec r) hν hν1 (𝐌 r) hu
  have mi : ∀ r, MemLp (fun ξ => cliffordEuclideanCoord (4 * n + 4)
      ((2 : ℝ)⁻¹ • twistDensity D (𝐌 r) (𝐌 r) u ξ + (2 : ℝ)⁻¹ • twistHilbert D (𝐌 r) (𝐌 r) u ξ))
      2 D.surfaceMeasure := fun r => memLp_of_continuousOn
    ((((hw r).const_smul (2 : ℝ)⁻¹).add ((hH r).const_smul (2 : ℝ)⁻¹)).congr fun ξ _ => by
      simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply])
  have mo : ∀ r, MemLp (fun ξ => cliffordEuclideanCoord (4 * n + 4)
      (-((2 : ℝ)⁻¹ • twistDensity D (𝐌 r) (𝐌 r) u ξ) +
        (2 : ℝ)⁻¹ • twistHilbert D (𝐌 r) (𝐌 r) u ξ)) 2 D.surfaceMeasure := fun r =>
    memLp_of_continuousOn
      ((((hw r).const_smul (2 : ℝ)⁻¹).neg.add ((hH r).const_smul (2 : ℝ)⁻¹)).congr fun ξ _ => by
        simp only [map_add, map_neg, map_smul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply])
  have hio : boundaryL2 D (fun ξ => (2 : ℝ)⁻¹ • twistDensity D (𝐌 0) (𝐌 0) u ξ +
        (2 : ℝ)⁻¹ • twistHilbert D (𝐌 0) (𝐌 0) u ξ) -
      boundaryL2 D (fun ξ => (2 : ℝ)⁻¹ • twistDensity D (𝐌 q) (𝐌 q) u ξ +
        (2 : ℝ)⁻¹ • twistHilbert D (𝐌 q) (𝐌 q) u ξ) =
      boundaryL2 D (fun ξ => -((2 : ℝ)⁻¹ • twistDensity D (𝐌 0) (𝐌 0) u ξ) +
        (2 : ℝ)⁻¹ • twistHilbert D (𝐌 0) (𝐌 0) u ξ) -
      boundaryL2 D (fun ξ => -((2 : ℝ)⁻¹ • twistDensity D (𝐌 q) (𝐌 q) u ξ) +
        (2 : ℝ)⁻¹ • twistHilbert D (𝐌 q) (𝐌 q) u ξ) := by
    rw [← boundaryL2_sub (mi 0) (mi q), ← boundaryL2_sub (mo 0) (mo q)]
    refine boundaryL2_congr fun ζ hζ => ?_
    simp only [twistDensity_self (hP _) _ hζ]
    module
  rw [← hio] at ho
  exact sub_eq_zero.1 (eq_zero_of_hasInnerBoundaryValue_of_hasOuterBoundaryValue_rot
    (quatSpin n p) hmi hmo hFl hi ho hY)

/-- **[ABBDeSS13, Corollary 1]**, p. 12: if `g` is `ν`-Hölder on `∂Γ` (`0 < ν ≤ 1`) and
`C_{1,3} g = −C_{3,1} g` (8) and `2 C_{0,0} g = C_{1,1} g + C_{3,3} g` (9) off `∂Γ`, then
`C_{0,0} g = C_{1,1} g = C_{3,3} g` off `∂Γ`: the diagonal matrix `C[G₀] = circ(C₀₀ g, 0, 0, 0)`
of (10) may be replaced by `circ(C_{r,r} g, 0, 0, 0)`, `r = 1, 3` (for `r = 2` this is (7)).
The paper's proof: `C₀₀ g − C₁₁ g` is `∂_{X₃}`-monogenic off `∂Γ` (Lemma 1), vanishes at infinity
and has no jump across `∂Γ` (Lemma 3), hence vanishes. Condition (7) `C₀₀ g = C₂₂ g` is not
needed for this. -/
theorem qTwistCauchy_eq_of_diag {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → ℍ𝔸}
    (hg : QHolder D ν g)
    (h8 : ∀ Y ∉ domainBoundary D,
      qTwistCauchy D (𝐌 1) (𝐌 3) g Y = -qTwistCauchy D (𝐌 3) (𝐌 1) g Y)
    (h9 : ∀ Y ∉ domainBoundary D, (2 : ℝ) • qTwistCauchy D (𝐌 0) (𝐌 0) g Y =
      qTwistCauchy D (𝐌 1) (𝐌 1) g Y + qTwistCauchy D (𝐌 3) (𝐌 3) g Y) :
    (∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 1) (𝐌 1) g Y) ∧
      ∀ Y ∉ domainBoundary D, qTwistCauchy D (𝐌 0) (𝐌 0) g Y = qTwistCauchy D (𝐌 3) (𝐌 3) g Y := by
  have r8 : ∀ w, ∀ Y ∉ domainBoundary D, twistCauchy D (𝐌 1) (𝐌 3) (fun ζ => qPart w (g ζ)) Y =
      -twistCauchy D (𝐌 3) (𝐌 1) (fun ζ => qPart w (g ζ)) Y := fun w Y hY => by
    have := congrArg (qPart w) (h8 Y hY)
    rwa [map_neg, qPart_qTwistCauchy, qPart_qTwistCauchy] at this
  have r9 : ∀ w, ∀ Y ∉ domainBoundary D,
      (2 : ℝ) • twistCauchy D (𝐌 0) (𝐌 0) (fun ζ => qPart w (g ζ)) Y =
        twistCauchy D (𝐌 1) (𝐌 1) (fun ζ => qPart w (g ζ)) Y +
          twistCauchy D (𝐌 3) (𝐌 3) (fun ζ => qPart w (g ζ)) Y := fun w Y hY => by
    have := congrArg (qPart w) (h9 Y hY)
    rwa [map_smul, map_add, qPart_qTwistCauchy, qPart_qTwistCauchy, qPart_qTwistCauchy] at this
  refine ⟨fun Y hY => qext fun w => ?_, fun Y hY => qext fun w => ?_⟩
  · obtain ⟨L, hL⟩ := hg w
    rw [qPart_qTwistCauchy, qPart_qTwistCauchy]
    refine twistCauchy_eq_of_diag hν hν1 (p := 3) (by decide) hL (fun Y hY => ?_)
      (fun Y hY => (r9 w Y hY).trans (add_comm _ _)) hY
    rw [r8 w Y hY, neg_neg]
  · obtain ⟨L, hL⟩ := hg w
    rw [qPart_qTwistCauchy, qPart_qTwistCauchy]
    exact twistCauchy_eq_of_diag hν hν1 (p := 1) (by decide) hL (r8 w) (r9 w) hY

end Corollary1Proof

/-! ## The Fourier operators `H_{P_m, P_m}` -/

section Fourier

variable {D : SmoothDomain (4 * n + 4)}

private theorem twistCauchy_smul_add_smul (c d : ℝ) (A B : 𝕄at) {u : 𝔼₂ → 𝔸}
    (hu : ContinuousOn (fun ζ => 𝔈 (u ζ)) D.boundary) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    twistCauchy D (c • (A + d • B)) (c • (A + d • B)) u Y = (c * c) • (twistCauchy D A A u Y +
      d • twistCauchy D A B u Y + d • twistCauchy D B A u Y + (d * d) • twistCauchy D B B u Y) := by
  simp only [twistCauchy_smul_left, twistCauchy_smul_right, twistCauchy_add_left _ _ _ hu hY,
    twistCauchy_add_right _ _ _ hu hY]
  module

private theorem qTwistCauchy_smul_add_smul (c d : ℝ) (A B : 𝕄at) {g : 𝔼₂ → ℍ𝔸}
    (hg : QCont D g) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    qTwistCauchy D (c • (A + d • B)) (c • (A + d • B)) g Y = (c * c) • (qTwistCauchy D A A g Y +
      d • qTwistCauchy D A B g Y + d • qTwistCauchy D B A g Y + (d * d) • qTwistCauchy D B B g Y) :=
  qext fun w => by
    simp only [map_add, map_smul, qPart_qTwistCauchy]
    exact twistCauchy_smul_add_smul c d A B (hg w) hY

private theorem neBot_nhdsWithin_domainInner {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    (𝓝[domainInner D] (𝔢 ξ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.1 (domainBoundary_subset_closure_domainInner D
    ((mem_domainBoundary_euclideanSpaceEquiv D).2 hξ))

/-- `H_{P,P} = ½(H₁₁ + H₃₃ + d(H₁₃ + H₃₁))` on `∂Γ` for `P = (M₁ + d M₃)/√2`, `d² = 1`: the Cauchy
integrals are bilinear in the matrices and both sides are the boundary values from inside. -/
private theorem qTwistHilbert_qP_eq {m : Fin 4} (d : ℝ) (hd : d * d = 1)
    (hm : qP n m = (Real.sqrt 2)⁻¹ • (𝐌 1 + d • 𝐌 3)) {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qTwistHilbert D (qP n m) (qP n m) g ξ = (1 / 2 : ℝ) • (qTwistHilbert D (𝐌 1) (𝐌 1) g ξ +
      qTwistHilbert D (𝐌 3) (𝐌 3) g ξ +
        d • (qTwistHilbert D (𝐌 1) (𝐌 3) g ξ + qTwistHilbert D (𝐌 3) (𝐌 1) g ξ)) := by
  have hP := qP_transpose_mul_self (n := n) m
  have h1 := tendsto_qTwistCauchy_domainInner (qPSpin_spec m) hP hν hν1 (qP n m) hg hξ
  have hrs := fun r s => tendsto_qTwistCauchy_domainInner (quatSpin_spec r)
    (quatStructure_transpose_mul_self n r) hν hν1 (𝐌 s) hg hξ
  have h2 := tendsto_qCoord_smul' (1 / 2 : ℝ) (tendsto_qCoord_add (tendsto_qCoord_add
    (tendsto_qCoord_add (hrs 1 1) (tendsto_qCoord_smul' d (hrs 1 3)))
    (tendsto_qCoord_smul' d (hrs 3 1))) (tendsto_qCoord_smul' (d * d) (hrs 3 3)))
  have hs2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have e : ∀ᶠ Y in 𝓝[domainInner D] (𝔢 ξ), qCoord (qTwistCauchy D (qP n m) (qP n m) g Y) =
      qCoord ((1 / 2 : ℝ) • (qTwistCauchy D (𝐌 1) (𝐌 1) g Y + d • qTwistCauchy D (𝐌 1) (𝐌 3) g Y +
        d • qTwistCauchy D (𝐌 3) (𝐌 1) g Y + (d * d) • qTwistCauchy D (𝐌 3) (𝐌 3) g Y)) :=
    eventually_nhdsWithin_of_forall fun Y hY => by
      rw [hm, qTwistCauchy_smul_add_smul _ _ _ _ (hg.qCont hν)
        (notMem_domainBoundary_of_mem_domainInner D hY), hs2]
  have := neBot_nhdsWithin_domainInner (D := D) hξ
  have h := qCoord_injective (tendsto_nhds_unique (h1.congr' e) h2)
  have h13 : qTwistDensity D (𝐌 1) (𝐌 3) g ξ + qTwistDensity D (𝐌 3) (𝐌 1) g ξ = 0 := by
    simpa using qTwistDensity_add_qTwistDensity (D := D) 1 3 g hξ
  rw [qTwistDensity_self hP g hξ, qTwistDensity_self (quatStructure_transpose_mul_self n 1) g hξ,
    qTwistDensity_self (quatStructure_transpose_mul_self n 3) g hξ, hd, one_smul] at h
  linear_combination (norm := module) (2 : ℝ) • h + (d / 2) • h13

/-- `H_{P₁,P₁} = ½(H₁₁ + H₃₃ − (H₁₃ + H₃₁))` on `∂Γ`, `P₁ = (M₁ − M₃)/√2`. -/
private theorem qTwistHilbert_qP_one {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → ℍ𝔸}
    (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qTwistHilbert D (qP n 1) (qP n 1) g ξ = (1 / 2 : ℝ) • (qTwistHilbert D (𝐌 1) (𝐌 1) g ξ +
      qTwistHilbert D (𝐌 3) (𝐌 3) g ξ -
        (qTwistHilbert D (𝐌 1) (𝐌 3) g ξ + qTwistHilbert D (𝐌 3) (𝐌 1) g ξ)) := by
  have hm : qP n 1 = (Real.sqrt 2)⁻¹ • (𝐌 1 + (-1 : ℝ) • 𝐌 3) := by
    rw [neg_one_smul, ← sub_eq_add_neg]
    rfl
  rw [qTwistHilbert_qP_eq (-1) (by norm_num) hm hν hν1 hg hξ]
  module

/-- `H_{P₃,P₃} = ½(H₁₁ + H₃₃ + (H₁₃ + H₃₁))` on `∂Γ`, `P₃ = (M₁ + M₃)/√2`. -/
private theorem qTwistHilbert_qP_three {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → ℍ𝔸}
    (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qTwistHilbert D (qP n 3) (qP n 3) g ξ = (1 / 2 : ℝ) • (qTwistHilbert D (𝐌 1) (𝐌 1) g ξ +
      qTwistHilbert D (𝐌 3) (𝐌 3) g ξ +
        (qTwistHilbert D (𝐌 1) (𝐌 3) g ξ + qTwistHilbert D (𝐌 3) (𝐌 1) g ξ)) := by
  have hm : qP n 3 = (Real.sqrt 2)⁻¹ • (𝐌 1 + (1 : ℝ) • 𝐌 3) := by
    rw [one_smul]
    rfl
  rw [qTwistHilbert_qP_eq 1 (by norm_num) hm hν hν1 hg hξ, one_smul]

end Fourier

/-! ## The module of Hölder densities -/

section HolderSpace

private theorem holderOnWith_add' {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    {C C' r : ℝ≥0} {f f' : X → E} {s : Set X} (hf : HolderOnWith C r f s)
    (hf' : HolderOnWith C' r f' s) : HolderOnWith (C + C') r (fun x => f x + f' x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    calc dist (f x + f' x) (f y + f' y) ≤ dist (f x) (f y) + dist (f' x) (f' y) :=
          dist_add_add_le _ _ _ _
      _ ≤ C * dist x y ^ (r : ℝ) + C' * dist x y ^ (r : ℝ) :=
          add_le_add (hf.dist_le hx hy) (hf'.dist_le hx hy)
      _ = ((C + C' : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

private theorem holderOnWith_sub' {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    {C C' r : ℝ≥0} {f f' : X → E} {s : Set X} (hf : HolderOnWith C r f s)
    (hf' : HolderOnWith C' r f' s) : HolderOnWith (C + C') r (fun x => f x - f' x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    calc dist (f x - f' x) (f y - f' y) ≤ dist (f x) (f y) + dist (f' x) (f' y) :=
          dist_sub_sub_le _ _ _ _
      _ ≤ C * dist x y ^ (r : ℝ) + C' * dist x y ^ (r : ℝ) :=
          add_le_add (hf.dist_le hx hy) (hf'.dist_le hx hy)
      _ = ((C + C' : ℝ≥0) : ℝ) * dist x y ^ (r : ℝ) := by push_cast; ring

private theorem holderOnWith_smul' {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (c : ℝ) {C r : ℝ≥0} {f : X → E} {s : Set X}
    (hf : HolderOnWith C r f s) : HolderOnWith (‖c‖₊ * C) r (fun x => c • f x) s :=
  holderOnWith_of_dist_le fun x hx y hy => by
    rw [dist_smul₀, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.dist_le hx hy) (norm_nonneg _)

private theorem holderOnWith_congr' {X E : Type*} [PseudoMetricSpace X] [PseudoMetricSpace E]
    {C r : ℝ≥0} {f f' : X → E} {s : Set X} (hf : HolderOnWith C r f s)
    (h : ∀ x ∈ s, f' x = f x) : HolderOnWith C r f' s := fun x hx y hy => by
  rw [h x hx, h y hy]
  exact hf x hx y hy

variable {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0}

/-- `ν`-Hölder parts are stable under sums. -/
theorem QHolder.add {f f' : 𝔼₂ → ℍ𝔸} (hf : QHolder D ν f) (hf' : QHolder D ν f') :
    QHolder D ν (f + f') := fun w => by
  obtain ⟨L, hL⟩ := hf w
  obtain ⟨L', hL'⟩ := hf' w
  exact ⟨_, holderOnWith_congr' (holderOnWith_add' hL hL') fun ζ _ => by
    simp only [Pi.add_apply, map_add]⟩

/-- `ν`-Hölder parts are stable under real multiples. -/
theorem QHolder.smul (c : ℝ) {f : 𝔼₂ → ℍ𝔸} (hf : QHolder D ν f) :
    QHolder D ν (c • f) := fun w => by
  obtain ⟨L, hL⟩ := hf w
  exact ⟨_, holderOnWith_congr' (holderOnWith_smul' c hL) fun ζ _ => by
    simp only [Pi.smul_apply, map_smul]⟩

/-- `QHolder` only sees the values on `∂Γ`. -/
theorem QHolder.congr {f f' : 𝔼₂ → ℍ𝔸} (hf : QHolder D ν f)
    (h : ∀ ζ ∈ D.boundary, f' ζ = f ζ) : QHolder D ν f' := fun w => by
  obtain ⟨L, hL⟩ := hf w
  exact ⟨L, holderOnWith_congr' hL fun ζ hζ => by rw [h ζ hζ]⟩

/-- `ν`-Hölder parts are stable under the left multiplication by `j`. -/
theorem QHolder.qu_mul {f : 𝔼₂ → ℍ𝔸} (hf : QHolder D ν f) :
    QHolder D ν (fun ζ => qu 2 * f ζ) := fun w => by
  have key : ∀ v (c : ℝ), (∀ x : ℍ𝔸, qPart w (qu 2 * x) = c • qPart v x) →
      ∃ L, HolderOnWith L ν (fun ζ => 𝔈 (qPart w (qu 2 * f ζ))) D.boundary := fun v c hc => by
    obtain ⟨L, hL⟩ := hf v
    exact ⟨_, holderOnWith_congr' (holderOnWith_smul' c hL) fun ζ _ => by
      rw [hc, map_smul]⟩
  fin_cases w
  · exact key 2 (-1) fun x => by rw [qPart_qu_two_mul, neg_one_smul]; rfl
  · exact key 3 1 fun x => by rw [qPart_qu_two_mul, one_smul]; rfl
  · exact key 0 1 fun x => by rw [qPart_qu_two_mul, one_smul]; rfl
  · exact key 1 (-1) fun x => by rw [qPart_qu_two_mul, neg_one_smul]; rfl

/-- **Privalov's theorem on the parts**: `H_{P,N}` preserves `ν`-Hölder parts, `0 < ν < 1`. -/
theorem QHolder.qTwistHilbert {P : 𝕄at} {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
    (hs : ∀ v : Fin (4 * n + 4) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
    (N : 𝕄at) (hν : 0 < ν) (hν1 : ν < 1) {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) :
    QHolder D ν (qTwistHilbert D P N g) := fun w => by
  obtain ⟨L, hL⟩ := hg w
  obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (hL.continuousOn hν)
  obtain ⟨C, hC⟩ := exists_holderBound_twistHilbert (D := D) hs (by omega) N hν hν1
  exact ⟨_, holderOnWith_congr' (hC _ L (max M 0) (le_max_right _ _) hL
    fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)).1 fun ξ _ => by rw [qPart_qTwistHilbert]⟩

/-- `H_{M,N}[u](U)`, `U ∈ ∂Γ`, depends only on the values of `u` on `∂Γ`. -/
private theorem twistHilbert_congr {M N : 𝕄at} {u v : 𝔼₂ → 𝔸}
    (h : ∀ ζ ∈ D.boundary, u ζ = v ζ) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    twistHilbert D M N u ξ = twistHilbert D M N v ξ := by
  have hw : ∀ ζ ∈ D.boundary, twistDensity D M N u ζ = twistDensity D M N v ζ := fun ζ hζ => by
    rw [twistDensity, twistDensity, h ζ hζ]
  rw [twistHilbert, twistHilbert, hw ξ hξ]
  congr 3
  refine integral_congr_ae ?_
  filter_upwards [D.ae_mem_boundary] with ζ hζ
  rw [hw ζ hζ]

/-- `H_{M,N}[g](U)`, `U ∈ ∂Γ`, depends only on the values of `g` on `∂Γ`. -/
private theorem qTwistHilbert_congr {M N : 𝕄at} {g g' : 𝔼₂ → ℍ𝔸}
    (h : ∀ ζ ∈ D.boundary, g ζ = g' ζ) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qTwistHilbert D M N g ξ = qTwistHilbert D M N g' ξ :=
  qext fun w => by
    rw [qPart_qTwistHilbert, qPart_qTwistHilbert]
    exact twistHilbert_congr (fun ζ hζ => by rw [h ζ hζ]) hξ

/-- `H_{P,N}` is additive on `ν`-Hölder densities, on `∂Γ`. -/
theorem qTwistHilbert_add {P : 𝕄at}
    {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
    (hs : ∀ v : Fin (4 * n + 4) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
    (N : 𝕄at) (hν : 0 < ν) (hν1 : ν ≤ 1) {g g' : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g)
    (hg' : QHolder D ν g') {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qTwistHilbert D P N (g + g') ξ = qTwistHilbert D P N g ξ + qTwistHilbert D P N g' ξ :=
  qext fun w => by
    obtain ⟨L, hL⟩ := hg w
    obtain ⟨L', hL'⟩ := hg' w
    simp only [map_add, qPart_qTwistHilbert, Pi.add_apply]
    exact twistHilbert_add hs (by omega) hν hν1 N hL hL' hξ

/-- `H_{M,N}` is real homogeneous. -/
theorem qTwistHilbert_smul (M N : 𝕄at) (c : ℝ) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) :
    qTwistHilbert D M N (c • g) ξ = c • qTwistHilbert D M N g ξ :=
  qext fun w => by
    simp only [map_smul, qPart_qTwistHilbert, Pi.smul_apply]
    exact twistHilbert_smul N c _ ξ

private theorem twistHilbert_neg (M N : 𝕄at) (u : 𝔼₂ → 𝔸) (ξ : 𝔼₂) :
    twistHilbert D M N (fun ζ => -u ζ) ξ = -twistHilbert D M N u ξ := by
  have := twistHilbert_smul (D := D) (P := M) N (-1) u ξ
  simpa only [neg_one_smul] using this

/-- `H_{M,N}` commutes with the left multiplication by `j` (it acts on the parts). -/
private theorem qTwistHilbert_qu_mul (M N : 𝕄at) (g : 𝔼₂ → ℍ𝔸) (ξ : 𝔼₂) :
    qTwistHilbert D M N (fun ζ => qu 2 * g ζ) ξ = qu 2 * qTwistHilbert D M N g ξ :=
  qext fun w => by
    rw [qPart_qTwistHilbert, qPart_qu_two_mul]
    simp only [qPart_qu_two_mul]
    fin_cases w <;> simp [twistHilbert_neg, qPart_qTwistHilbert]

/-- `ν`-Hölder parts are stable under differences. -/
theorem QHolder.sub {f f' : 𝔼₂ → ℍ𝔸} (hf : QHolder D ν f) (hf' : QHolder D ν f') :
    QHolder D ν (f - f') := fun w => by
  obtain ⟨L, hL⟩ := hf w
  obtain ⟨L', hL'⟩ := hf' w
  exact ⟨_, holderOnWith_congr' (holderOnWith_sub' hL hL') fun ζ _ => by
    simp only [Pi.sub_apply, map_sub]⟩

/-- `ν`-Hölder parts are stable under negation. -/
theorem QHolder.neg {f : 𝔼₂ → ℍ𝔸} (hf : QHolder D ν f) : QHolder D ν (-f) := fun w => by
  obtain ⟨L, hL⟩ := hf w
  exact ⟨_, holderOnWith_congr' (holderOnWith_smul' (-1) hL) fun ζ _ => by
    simp only [Pi.neg_apply, map_neg, neg_one_smul]⟩

end HolderSpace

/-! ## The matrix Hilbert transform on Hölder columns: [ABBDeSS13, Theorem 4 (ii)] -/

/-- **`C^{0,ν}(Γ)`** of [ABBDeSS13, §4]: the densities with `ν`-Hölder parts on `∂Γ` (`QHolder`),
normalized to vanish off `∂Γ`; a real vector space. -/
structure QHolderDensity (D : SmoothDomain (4 * n + 4)) (ν : ℝ≥0) where
  /-- The density. -/
  toFun : EuclideanSpace ℝ (Fin (4 * n + 4)) → QAlg (4 * n + 4)
  /-- Its parts are `ν`-Hölder on `∂Γ`. -/
  qHolder : QHolder D ν toFun
  /-- It vanishes off `∂Γ`. -/
  eq_zero : ∀ ζ ∉ D.boundary, toFun ζ = 0

namespace QHolderDensity

variable {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0}

instance : CoeFun (QHolderDensity D ν)
    (fun _ => EuclideanSpace ℝ (Fin (4 * n + 4)) → QAlg (4 * n + 4)) :=
  ⟨QHolderDensity.toFun⟩

theorem coe_injective : Function.Injective
    (fun g : QHolderDensity D ν => (g : EuclideanSpace ℝ (Fin (4 * n + 4)) → QAlg (4 * n + 4))) :=
  fun g g' h => by
    cases g
    cases g'
    congr

@[ext] theorem ext {g g' : QHolderDensity D ν} (h : ∀ ζ, g ζ = g' ζ) : g = g' :=
  coe_injective (funext h)

/-- The density `D.boundary.indicator g` of a `g` with `ν`-Hölder parts. -/
def ofQHolder {g : EuclideanSpace ℝ (Fin (4 * n + 4)) → QAlg (4 * n + 4)} (hg : QHolder D ν g) :
    QHolderDensity D ν :=
  ⟨D.boundary.indicator g, hg.congr fun _ hζ => indicator_of_mem hζ _,
    fun _ hζ => indicator_of_notMem hζ _⟩

instance : Zero (QHolderDensity D ν) :=
  ⟨⟨0, fun _ => ⟨0, fun x _ y _ => by simp⟩, fun _ _ => rfl⟩⟩

instance : Add (QHolderDensity D ν) :=
  ⟨fun g g' => ⟨g + g', g.qHolder.add g'.qHolder, fun ζ hζ => by
    simp only [Pi.add_apply, g.eq_zero ζ hζ, g'.eq_zero ζ hζ, add_zero]⟩⟩

instance : Neg (QHolderDensity D ν) :=
  ⟨fun g => ⟨-g, g.qHolder.neg, fun ζ hζ => by simp only [Pi.neg_apply, g.eq_zero ζ hζ, neg_zero]⟩⟩

instance : Sub (QHolderDensity D ν) :=
  ⟨fun g g' => ⟨g - g', g.qHolder.sub g'.qHolder, fun ζ hζ => by
    simp only [Pi.sub_apply, g.eq_zero ζ hζ, g'.eq_zero ζ hζ, sub_zero]⟩⟩

instance : SMul ℝ (QHolderDensity D ν) :=
  ⟨fun c g => ⟨c • g, g.qHolder.smul c, fun ζ hζ => by
    simp only [Pi.smul_apply, g.eq_zero ζ hζ, smul_zero]⟩⟩

instance : SMul ℕ (QHolderDensity D ν) :=
  ⟨fun k g => ⟨k • g, by rw [← Nat.cast_smul_eq_nsmul ℝ]; exact g.qHolder.smul _,
    fun ζ hζ => by simp only [Pi.smul_apply, g.eq_zero ζ hζ, smul_zero]⟩⟩

instance : SMul ℤ (QHolderDensity D ν) :=
  ⟨fun k g => ⟨k • g, by rw [← Int.cast_smul_eq_zsmul ℝ]; exact g.qHolder.smul _,
    fun ζ hζ => by simp only [Pi.smul_apply, g.eq_zero ζ hζ, smul_zero]⟩⟩

@[simp] theorem coe_zero : ⇑(0 : QHolderDensity D ν) = 0 := rfl

@[simp] theorem coe_add (g g' : QHolderDensity D ν) : ⇑(g + g') = ⇑g + ⇑g' := rfl

@[simp] theorem coe_neg (g : QHolderDensity D ν) : ⇑(-g) = -⇑g := rfl

@[simp] theorem coe_sub (g g' : QHolderDensity D ν) : ⇑(g - g') = ⇑g - ⇑g' := rfl

@[simp] theorem coe_smul (c : ℝ) (g : QHolderDensity D ν) : ⇑(c • g) = c • ⇑g := rfl

instance : AddCommGroup (QHolderDensity D ν) :=
  coe_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

variable (D ν) in
/-- The functions of `C^{0,ν}(Γ)`, as an additive map. -/
def coeAddHom : QHolderDensity D ν →+ (EuclideanSpace ℝ (Fin (4 * n + 4)) → QAlg (4 * n + 4)) where
  toFun g := g
  map_zero' := rfl
  map_add' _ _ := rfl

instance : Module ℝ (QHolderDensity D ν) :=
  coe_injective.module ℝ (coeAddHom D ν) fun _ _ => rfl

theorem coe_sum {ι : Type*} (s : Finset ι) (g : ι → QHolderDensity D ν) :
    ⇑(∑ i ∈ s, g i) = ∑ i ∈ s, ⇑(g i) :=
  map_sum (coeAddHom D ν) g s

theorem apply_eq_zero (g : QHolderDensity D ν) {ξ : 𝔼₂} (hξ : ξ ∉ D.boundary) : g ξ = 0 :=
  g.eq_zero ξ hξ

private theorem ofQHolder_apply {g : 𝔼₂ → ℍ𝔸} (hg : QHolder D ν g) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    ofQHolder hg ξ = g ξ :=
  indicator_of_mem hξ _

end QHolderDensity

section Operators

variable (D : SmoothDomain (4 * n + 4)) {ν : ℝ≥0}

/-- **The transform `H_{P,N}` on `C^{0,ν}(Γ)`**, `0 < ν < 1`, `s` a spin lift of `P`: the values
on `∂Γ` of `H_{P,N}[g]`, extended by `0`; well defined by Privalov's theorem. -/
def qHilbertOp {P : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ}
    {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
    (hs : ∀ v : Fin (4 * n + 4) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
    (N : Matrix (Fin (4 * n + 4)) (Fin (4 * n + 4)) ℝ) (hν : 0 < ν) (hν1 : ν < 1) :
    QHolderDensity D ν →ₗ[ℝ] QHolderDensity D ν where
  toFun g := QHolderDensity.ofQHolder (g.qHolder.qTwistHilbert hs N hν hν1)
  map_add' g g' := QHolderDensity.ext fun ξ => by
    by_cases hξ : ξ ∈ D.boundary
    · simp only [QHolderDensity.coe_add, Pi.add_apply, QHolderDensity.ofQHolder_apply _ hξ]
      exact qTwistHilbert_add hs N hν hν1.le g.qHolder g'.qHolder hξ
    · rw [QHolderDensity.apply_eq_zero _ hξ, QHolderDensity.apply_eq_zero _ hξ]
  map_smul' c g := QHolderDensity.ext fun ξ => by
    by_cases hξ : ξ ∈ D.boundary
    · simp only [QHolderDensity.coe_smul, Pi.smul_apply, QHolderDensity.ofQHolder_apply _ hξ,
        RingHom.id_apply]
      exact qTwistHilbert_smul P N c g ξ
    · rw [QHolderDensity.apply_eq_zero _ hξ, QHolderDensity.apply_eq_zero _ hξ]

end Operators

section MatOp

variable (D : SmoothDomain (4 * n + 4)) {ν : ℝ≥0}

variable (ν) in
/-- The left multiplication by `j` on `C^{0,ν}(Γ)`. -/
def qHolderJ : QHolderDensity D ν →ₗ[ℝ] QHolderDensity D ν where
  toFun g := ⟨fun ζ => qu 2 * g ζ, g.qHolder.qu_mul, fun ζ hζ => by
    rw [g.apply_eq_zero hζ]
    exact map_zero (LinearMap.mulLeft ℝ (qu (m := 4 * n + 4) 2))⟩
  map_add' g g' := QHolderDensity.ext fun ζ =>
    map_add (LinearMap.mulLeft ℝ (qu (m := 4 * n + 4) 2)) (g ζ) (g' ζ)
  map_smul' c g := QHolderDensity.ext fun ζ =>
    map_smul (LinearMap.mulLeft ℝ (qu (m := 4 * n + 4) 2)) c (g ζ)

/-- **The Fourier operators** `T_m = H_{P_m,P_m}` on `C^{0,ν}(Γ)`, `P_m` the Fourier matrices
(`qP`). -/
def qFourierHilbert (hν : 0 < ν) (hν1 : ν < 1) (m : Fin 4) :
    QHolderDensity D ν →ₗ[ℝ] QHolderDensity D ν :=
  qHilbertOp D (qPSpin_spec m) (qP n m) hν hν1

/-- **The Q-Hermitean Hilbert transform `H` on `C^{0,ν}(Γ)`** [ABBDeSS13, (11)], `0 < ν < 1`,
acting on the first columns of circulant matrices: the circulant operator (`jCircOp`) over `j` of
the Fourier operators `H_{P_m,P_m}` (`qHilbertMatOp_apply`: its values are `qHilbertCol`). -/
def qHilbertMatOp (hν : 0 < ν) (hν1 : ν < 1) :
    (Fin 4 → QHolderDensity D ν) →ₗ[ℝ] (Fin 4 → QHolderDensity D ν) :=
  jCircOp (qHolderJ D ν) (qFourierHilbert D hν hν1)

variable {D}

private theorem qHilbertOp_apply {P : 𝕄at} {s : spinGroup (euclideanQuadraticForm (4 * n + 4))}
    (hs : ∀ v : Fin (4 * n + 4) → ℝ,
      spinAd s (CliffordAlgebra.ι (euclideanQuadraticForm (4 * n + 4)) v) = twistVec P v)
    (N : 𝕄at) (hν : 0 < ν) (hν1 : ν < 1) (g : QHolderDensity D ν) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) : qHilbertOp D hs N hν hν1 g ξ = qTwistHilbert D P N g ξ :=
  QHolderDensity.ofQHolder_apply (g.qHolder.qTwistHilbert hs N hν hν1) hξ

private theorem qHolderJ_apply (g : QHolderDensity D ν) (ζ : 𝔼₂) :
    qHolderJ D ν g ζ = qu 2 * g ζ := rfl

private theorem qHolderJ_comp_self : qHolderJ D ν ∘ₗ qHolderJ D ν = -1 :=
  LinearMap.ext fun g => QHolderDensity.ext fun ζ => qu_two_mul_qu_two_mul (g ζ)

private theorem qHolderJ_comm (hν : 0 < ν) (hν1 : ν < 1) (m : Fin 4) :
    qHolderJ D ν ∘ₗ qFourierHilbert D hν hν1 m = qFourierHilbert D hν hν1 m ∘ₗ qHolderJ D ν :=
  LinearMap.ext fun g => QHolderDensity.ext fun ξ => by
    simp only [LinearMap.comp_apply, qHolderJ_apply, qFourierHilbert]
    by_cases hξ : ξ ∈ D.boundary
    · rw [qHilbertOp_apply _ _ _ _ _ hξ, qHilbertOp_apply _ _ _ _ _ hξ]
      exact (qTwistHilbert_qu_mul _ _ _ ξ).symm
    · rw [QHolderDensity.apply_eq_zero _ hξ, QHolderDensity.apply_eq_zero _ hξ]
      exact map_zero (LinearMap.mulLeft ℝ (qu (m := 4 * n + 4) 2))

private theorem qFourierHilbert_comp_self (hν : 0 < ν) (hν1 : ν < 1) (m : Fin 4) :
    qFourierHilbert D hν hν1 m ∘ₗ qFourierHilbert D hν hν1 m = 1 :=
  LinearMap.ext fun g => QHolderDensity.ext fun ξ => by
    simp only [LinearMap.comp_apply, one_apply_eq_self, qFourierHilbert]
    by_cases hξ : ξ ∈ D.boundary
    · rw [qHilbertOp_apply _ _ _ _ _ hξ]
      refine qext fun w => ?_
      obtain ⟨L, hL⟩ := g.qHolder w
      rw [qPart_qTwistHilbert, twistHilbert_congr (fun ζ hζ => by
        rw [qHilbertOp_apply _ _ _ _ _ hζ, qPart_qTwistHilbert]) hξ]
      exact twistHilbert_twistHilbert (qPSpin_spec m) (qP_transpose_mul_self m) (by omega) hν hν1
        hL hξ
    · rw [QHolderDensity.apply_eq_zero _ hξ, QHolderDensity.apply_eq_zero _ hξ]

/-- **[ABBDeSS13, Theorem 4 (ii)] on `C^{0,ν}(Γ)`**, p. 13: `H² = I`, `0 < ν < 1`. Each Fourier
operator `H_{P_m,P_m}` is an involution (Privalov and `H_s² = 1`) commuting with `j`, so their
circulant operator is one (`jCircOp_comp_self_eq_one`). -/
theorem qHilbertMatOp_comp_self (hν : 0 < ν) (hν1 : ν < 1) :
    qHilbertMatOp D hν hν1 ∘ₗ qHilbertMatOp D hν hν1 = 1 :=
  jCircOp_comp_self_eq_one qHolderJ_comp_self (qHolderJ_comm hν hν1)
    (qFourierHilbert_comp_self hν hν1)

end MatOp

section Identification

variable {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0}

private theorem qHilbertCol_congr {G G' : Fin 4 → 𝔼₂ → ℍ𝔸}
    (h : ∀ c, ∀ ζ ∈ D.boundary, G c ζ = G' c ζ) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qHilbertCol D G a ξ = qHilbertCol D G' a ξ := by
  unfold qHilbertCol
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold qHilbertCoeff
  rw [show (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ) =
    fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) (G' c) ξ from
      funext fun r => funext fun s => qTwistHilbert_congr (h c) hξ]

/-- **The values of `H` on `C^{0,ν}(Γ)` are the printed column** [ABBDeSS13, (11)]: on `∂Γ`,
`(H G)_a = qHilbertCol D G a`. The Fourier operators are `T₀ = H₀₀`, `T₂ = H₂₂` and
`T_{1,3} = H_{P,P} = ½(H₁₁ + H₃₃ ∓ (H₁₃ + H₃₁))` for `P = (M₁ ∓ M₃)/√2` (the Cauchy integrals are
bilinear in the matrices; both sides are their boundary values from inside), so
`jCircCoeff_eq_printed` gives the circulant column of (11). -/
theorem qHilbertMatOp_apply (hν : 0 < ν) (hν1 : ν < 1) (G : Fin 4 → QHolderDensity D ν)
    (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qHilbertMatOp D hν hν1 G a ξ = qHilbertCol D (fun c => G c) a ξ := by
  set H : Fin 4 → Fin 4 → QHolderDensity D ν →ₗ[ℝ] QHolderDensity D ν :=
    fun r s => qHilbertOp D (quatSpin_spec r) (𝐌 s) hν hν1
  have hHa : ∀ r s g, ∀ ζ ∈ D.boundary, H r s g ζ = qTwistHilbert D (𝐌 r) (𝐌 s) g ζ :=
    fun r s g ζ hζ => qHilbertOp_apply _ _ _ _ _ hζ
  have h0 : qFourierHilbert D hν hν1 0 = H 0 0 := rfl
  have h2 : qFourierHilbert D hν hν1 2 = H 2 2 := rfl
  have h1 : qFourierHilbert D hν hν1 1 = (1 / 2 : ℝ) • (H 1 1 + H 3 3 - (H 1 3 + H 3 1)) :=
    LinearMap.ext fun g => QHolderDensity.ext fun ζ => by
      by_cases hζ : ζ ∈ D.boundary
      · simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
          QHolderDensity.coe_smul, QHolderDensity.coe_add, QHolderDensity.coe_sub,
          Pi.smul_apply, Pi.add_apply, Pi.sub_apply, hHa _ _ _ _ hζ, qFourierHilbert,
          qHilbertOp_apply _ _ _ _ _ hζ]
        exact qTwistHilbert_qP_one hν hν1.le g.qHolder hζ
      · rw [QHolderDensity.apply_eq_zero _ hζ, QHolderDensity.apply_eq_zero _ hζ]
  have h3 : qFourierHilbert D hν hν1 3 = (1 / 2 : ℝ) • (H 1 1 + H 3 3 + (H 1 3 + H 3 1)) :=
    LinearMap.ext fun g => QHolderDensity.ext fun ζ => by
      by_cases hζ : ζ ∈ D.boundary
      · simp only [LinearMap.smul_apply, LinearMap.add_apply, QHolderDensity.coe_smul,
          QHolderDensity.coe_add, Pi.smul_apply, Pi.add_apply, hHa _ _ _ _ hζ, qFourierHilbert,
          qHilbertOp_apply _ _ _ _ _ hζ]
        exact qTwistHilbert_qP_three hν hν1.le g.qHolder hζ
      · rw [QHolderDensity.apply_eq_zero _ hζ, QHolderDensity.apply_eq_zero _ hζ]
  rw [qHilbertMatOp, jCircOp_apply, jCircCoeff_eq_printed _ h0 h2 h1 h3, QHolderDensity.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hm : ∀ x y : ℍ𝔸, quatUnitsQ.qj * (x + y) = quatUnitsQ.qj * x + quatUnitsQ.qj * y :=
    fun x y => map_add (LinearMap.mulLeft ℝ (qu (m := 4 * n + 4) 2)) x y
  generalize a - c = k
  fin_cases k <;>
    simp [qHilbertCoeff, qComb, hHa _ _ _ _ hξ, qHolderJ_apply] <;> simp only [hm, smul_add]

/-- **[ABBDeSS13, Theorem 4 (ii)]**, p. 13: **`H² = I`** for circulant matrix functions with
`ν`-Hölder entries, `0 < ν < 1`: `H[H[G]] = G` on `∂Γ`. -/
theorem qHilbertCol_qHilbertCol (hν : 0 < ν) (hν1 : ν < 1) {G : Fin 4 → 𝔼₂ → ℍ𝔸}
    (hG : ∀ c, QHolder D ν (G c)) (a : Fin 4) {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    qHilbertCol D (qHilbertCol D G) a ξ = G a ξ := by
  set G' : Fin 4 → QHolderDensity D ν := fun c => QHolderDensity.ofQHolder (hG c)
  have e1 : ∀ c, ∀ ζ ∈ D.boundary, qHilbertCol D G c ζ = qHilbertMatOp D hν hν1 G' c ζ :=
    fun c ζ hζ => by
      rw [qHilbertMatOp_apply hν hν1 G' c hζ]
      exact qHilbertCol_congr (fun c ζ hζ => (QHolderDensity.ofQHolder_apply _ hζ).symm) c hζ
  rw [qHilbertCol_congr e1 a hξ, ← qHilbertMatOp_apply hν hν1 _ a hξ, ← LinearMap.comp_apply,
    qHilbertMatOp_comp_self, one_apply_eq_self]
  exact QHolderDensity.ofQHolder_apply _ hξ

end Identification

/-! ## The projections `P` and `Q` -/

section Projections

variable {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0} (hν : 0 < ν) (hν1 : ν < 1)

/-- **The Hardy projection `P = ½(I + H)`** on `C^{0,ν}(Γ)` [ABBDeSS13, p. 13]: by Theorem 3,
`P G` is the interior boundary value `C⁺[G]` of the Q-Hermitean Cauchy integral
(`tendsto_qCauchyCol_domainInner`). -/
theorem involutionPlus_qHilbertMatOp_apply (G : Fin 4 → QHolderDensity D ν) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    involutionPlus (qHilbertMatOp D hν hν1) G a ξ =
      (2 : ℝ)⁻¹ • (qHilbertCol D (fun c => G c) a ξ + G a ξ) := by
  simp only [involutionPlus, LinearMap.smul_apply, LinearMap.add_apply, one_apply_eq_self,
    Pi.smul_apply, Pi.add_apply, QHolderDensity.coe_smul, QHolderDensity.coe_add,
    qHilbertMatOp_apply hν hν1 G a hξ]
  module

/-- **The projection `Q = ½(I − H)`** on `C^{0,ν}(Γ)` [ABBDeSS13, p. 13]: by Theorem 3, `−Q G`
is the exterior boundary value `C⁻[G]` (`tendsto_qCauchyCol_domainOuter`). -/
theorem involutionMinus_qHilbertMatOp_apply (G : Fin 4 → QHolderDensity D ν) (a : Fin 4)
    {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    involutionMinus (qHilbertMatOp D hν hν1) G a ξ =
      (2 : ℝ)⁻¹ • (G a ξ - qHilbertCol D (fun c => G c) a ξ) := by
  simp only [involutionMinus, LinearMap.smul_apply, LinearMap.sub_apply, one_apply_eq_self,
    Pi.smul_apply, Pi.sub_apply, QHolderDensity.coe_smul, QHolderDensity.coe_sub,
    qHilbertMatOp_apply hν hν1 G a hξ]
  module

/-- **[ABBDeSS13, p. 13]**: `P + Q = I`, `P − Q = H`, `P² = P`, `Q² = Q`, `PQ = QP = O` on
`C^{0,ν}(Γ)`, `0 < ν < 1`, for `P = ½(I + H)`, `Q = ½(I − H)`. -/
theorem qHilbertMatOp_projections :
    involutionPlus (qHilbertMatOp D hν hν1) + involutionMinus (qHilbertMatOp D hν hν1) = 1 ∧
      involutionPlus (qHilbertMatOp D hν hν1) - involutionMinus (qHilbertMatOp D hν hν1) =
        qHilbertMatOp D hν hν1 ∧
      involutionPlus (qHilbertMatOp D hν hν1) ∘ₗ involutionPlus (qHilbertMatOp D hν hν1) =
        involutionPlus (qHilbertMatOp D hν hν1) ∧
      involutionMinus (qHilbertMatOp D hν hν1) ∘ₗ involutionMinus (qHilbertMatOp D hν hν1) =
        involutionMinus (qHilbertMatOp D hν hν1) ∧
      involutionPlus (qHilbertMatOp D hν hν1) ∘ₗ involutionMinus (qHilbertMatOp D hν hν1) = 0 ∧
      involutionMinus (qHilbertMatOp D hν hν1) ∘ₗ involutionPlus (qHilbertMatOp D hν hν1) = 0 :=
  have hH := qHilbertMatOp_comp_self (D := D) hν hν1
  ⟨involutionPlus_add_involutionMinus _, involutionPlus_sub_involutionMinus _,
    involutionPlus_comp_self hH, involutionMinus_comp_self hH,
    involutionPlus_comp_involutionMinus hH, involutionMinus_comp_involutionPlus hH⟩

/-- **The direct sum decomposition** [ABBDeSS13, p. 13]:
`C^{0,ν}(Γ) = P C^{0,ν}(Γ) ⊕ Q C^{0,ν}(Γ)`, `0 < ν < 1`. -/
theorem isCompl_range_involutionPlus_qHilbertMatOp :
    IsCompl (LinearMap.range (involutionPlus (qHilbertMatOp D hν hν1)))
      (LinearMap.range (involutionMinus (qHilbertMatOp D hν hν1))) :=
  isCompl_range_involutionPlus_involutionMinus (qHilbertMatOp_comp_self hν hν1)

end Projections

/-! ## [ABBDeSS13, Theorem 4 (i)]: `H` is a bounded linear operator on `C^{0,ν}(Γ)` -/

section Bounded

variable {D : SmoothDomain (4 * n + 4)} {ν : ℝ≥0}

/-- **`H` is additive on `ν`-Hölder columns** [ABBDeSS13, Theorem 4 (i)], on `∂Γ`. -/
theorem qHilbertCol_add (hν : 0 < ν) (hν1 : ν ≤ 1) {G G' : Fin 4 → 𝔼₂ → ℍ𝔸}
    (hG : ∀ c, QHolder D ν (G c)) (hG' : ∀ c, QHolder D ν (G' c)) (a : Fin 4) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    qHilbertCol D (G + G') a ξ = qHilbertCol D G a ξ + qHilbertCol D G' a ξ := by
  unfold qHilbertCol
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold qHilbertCoeff
  rw [← qComb_add, show (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) ((G + G') c) ξ) =
    fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) (G c) ξ + qTwistHilbert D (𝐌 r) (𝐌 s) (G' c) ξ from
      funext fun r => funext fun s =>
        qTwistHilbert_add (quatSpin_spec r) (𝐌 s) hν hν1 (hG c) (hG' c) hξ]

/-- **`H` is real homogeneous** [ABBDeSS13, Theorem 4 (i)]. -/
theorem qHilbertCol_smul (c : ℝ) (G : Fin 4 → 𝔼₂ → ℍ𝔸) (a : Fin 4) (ξ : 𝔼₂) :
    qHilbertCol D (c • G) a ξ = c • qHilbertCol D G a ξ := by
  unfold qHilbertCol
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold qHilbertCoeff
  rw [← qComb_smul, show (fun r s => qTwistHilbert D (𝐌 r) (𝐌 s) ((c • G) b) ξ) =
    fun r s => c • qTwistHilbert D (𝐌 r) (𝐌 s) (G b) ξ from
      funext fun r => funext fun s => qTwistHilbert_smul _ _ c (G b) ξ]

/-- `F` has `ν`-Hölder parts with constant `K` bounded by `K` on `∂Γ`. -/
private def QBound (D : SmoothDomain (4 * n + 4)) (ν : ℝ≥0) (K : ℝ) (F : 𝔼₂ → ℍ𝔸) : Prop :=
  ∀ w, HolderOnWith K.toNNReal ν (fun ξ => 𝔈 (qPart w (F ξ))) D.boundary ∧
    ∀ ξ ∈ D.boundary, ‖𝔈 (qPart w (F ξ))‖ ≤ K

private theorem QBound.mono {K K' : ℝ} {F : 𝔼₂ → ℍ𝔸} (hF : QBound D ν K F) (h : K ≤ K') :
    QBound D ν K' F := fun w =>
  ⟨(hF w).1.mono_const (Real.toNNReal_le_toNNReal h), fun ξ hξ => ((hF w).2 ξ hξ).trans h⟩

private theorem QBound.add {K K' : ℝ} {F F' : 𝔼₂ → ℍ𝔸} (hF : QBound D ν K F)
    (hF' : QBound D ν K' F') (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    QBound D ν (K + K') (fun ξ => F ξ + F' ξ) := fun w =>
  ⟨by
    rw [Real.toNNReal_add hK hK']
    exact holderOnWith_congr' (holderOnWith_add' (hF w).1 (hF' w).1) fun ξ _ => by
      simp only [map_add],
  fun ξ hξ => by
    rw [map_add, map_add]
    exact (norm_add_le _ _).trans (add_le_add ((hF w).2 ξ hξ) ((hF' w).2 ξ hξ))⟩

private theorem QBound.sub {K K' : ℝ} {F F' : 𝔼₂ → ℍ𝔸} (hF : QBound D ν K F)
    (hF' : QBound D ν K' F') (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    QBound D ν (K + K') (fun ξ => F ξ - F' ξ) := fun w =>
  ⟨by
    rw [Real.toNNReal_add hK hK']
    exact holderOnWith_congr' (holderOnWith_sub' (hF w).1 (hF' w).1) fun ξ _ => by
      simp only [map_sub],
  fun ξ hξ => by
    rw [map_sub, map_sub]
    exact (norm_sub_le _ _).trans (add_le_add ((hF w).2 ξ hξ) ((hF' w).2 ξ hξ))⟩

private theorem QBound.smul {K : ℝ} {F : 𝔼₂ → ℍ𝔸} (hF : QBound D ν K F) (c : ℝ) :
    QBound D ν (|c| * K) (fun ξ => c • F ξ) := fun w =>
  ⟨by
    have e : (|c| * K).toNNReal = ‖c‖₊ * K.toNNReal := by
      rw [Real.toNNReal_mul (abs_nonneg c)]
      congr 1
      ext
      simp
    rw [e]
    exact holderOnWith_congr' (holderOnWith_smul' c (hF w).1) fun ξ _ => by
      simp only [map_smul],
  fun ξ hξ => by
    rw [map_smul, map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hF w).2 ξ hξ) (abs_nonneg c)⟩

private theorem QBound.qu_mul {K : ℝ} {F : 𝔼₂ → ℍ𝔸} (hF : QBound D ν K F) :
    QBound D ν K (fun ξ => qu 2 * F ξ) := fun w => by
  have key : ∀ v (c : ℝ), |c| = 1 → (∀ x : ℍ𝔸, qPart w (qu 2 * x) = c • qPart v x) →
      HolderOnWith K.toNNReal ν (fun ξ => 𝔈 (qPart w (qu 2 * F ξ))) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (qPart w (qu 2 * F ξ))‖ ≤ K := fun v c hc hx => by
    refine ⟨holderOnWith_of_dist_le fun x hx' y hy => ?_, fun ξ hξ => ?_⟩
    · rw [hx, hx, map_smul, map_smul, dist_smul₀, Real.norm_eq_abs, hc, one_mul]
      exact (hF v).1.dist_le hx' hy
    · rw [hx, map_smul, norm_smul, Real.norm_eq_abs, hc, one_mul]
      exact (hF v).2 ξ hξ
  fin_cases w
  · exact key 2 (-1) (by norm_num) fun x => by rw [qPart_qu_two_mul, neg_one_smul]; rfl
  · exact key 3 1 (by norm_num) fun x => by rw [qPart_qu_two_mul, one_smul]; rfl
  · exact key 0 1 (by norm_num) fun x => by rw [qPart_qu_two_mul, one_smul]; rfl
  · exact key 1 (-1) (by norm_num) fun x => by rw [qPart_qu_two_mul, neg_one_smul]; rfl

private theorem QBound.qComb {K : ℝ} {T : Fin 4 → Fin 4 → 𝔼₂ → ℍ𝔸}
    (hT : ∀ r s, QBound D ν K (T r s)) (hK : 0 ≤ K) (k : Fin 4) :
    QBound D ν K (fun ξ => qComb (fun r s => T r s ξ) k) := by
  have hq : |(1 / 4 : ℝ)| * (K + K + (K + K)) = K := by
    rw [abs_of_pos (by norm_num)]
    ring
  have h2 : 0 ≤ K + K := by positivity
  fin_cases k
  · refine ((((((hT 0 0).add (hT 1 1) hK hK).add (hT 2 2) h2 hK).add (hT 3 3)
      (by positivity) hK).smul (1 / 4 : ℝ)).mono ?_)
    rw [← hq]
    apply le_of_eq
    ring
  · refine ((((hT 0 0).sub (hT 2 2) hK hK).add ((hT 1 3).add (hT 3 1) hK hK).qu_mul h2
      h2).smul (1 / 4 : ℝ)).mono (le_of_eq hq)
  · refine ((((((hT 0 0).sub (hT 1 1) hK hK).add (hT 2 2) h2 hK).sub (hT 3 3)
      (by positivity) hK).smul (1 / 4 : ℝ)).mono ?_)
    rw [← hq]
    apply le_of_eq
    ring
  · refine ((((hT 0 0).sub (hT 2 2) hK hK).sub ((hT 1 3).add (hT 3 1) hK hK).qu_mul h2
      h2).smul (1 / 4 : ℝ)).mono (le_of_eq hq)

/-- **[ABBDeSS13, Theorem 4 (i)]**, p. 13: **`H` is bounded on `C^{0,ν}(Γ)`**, `0 < ν < 1`: there
is `C` such that for every circulant matrix function whose entries have parts `ν`-Hölder with
constant `L` and bounded by `M` on `∂Γ`, the entries of `H[G]` have parts `ν`-Hölder with
constant `C(M + L)` and bounded by `C(M + L)` (from Privalov's theorem for each `H_{r,s}`,
`exists_holderBound_twistHilbert`). -/
theorem exists_holderBound_qHilbertCol (hν : 0 < ν) (hν1 : ν < 1) :
    ∃ C : ℝ≥0, ∀ (G : Fin 4 → 𝔼₂ → ℍ𝔸) (L : ℝ≥0) (M : ℝ), 0 ≤ M →
      (∀ c w, HolderOnWith L ν (fun ζ => 𝔈 (qPart w (G c ζ))) D.boundary) →
      (∀ c w, ∀ ζ ∈ D.boundary, ‖𝔈 (qPart w (G c ζ))‖ ≤ M) →
      ∀ a w, HolderOnWith (C * (M.toNNReal + L)) ν
          (fun ξ => 𝔈 (qPart w (qHilbertCol D G a ξ))) D.boundary ∧
        ∀ ξ ∈ D.boundary, ‖𝔈 (qPart w (qHilbertCol D G a ξ))‖ ≤ C * (M + L) := by
  choose C hC using fun r s : Fin 4 =>
    exists_holderBound_twistHilbert (D := D) (quatSpin_spec r) (by omega) (𝐌 s) hν hν1
  set Cm : ℝ≥0 := ∑ r, ∑ s, C r s
  have hCm : ∀ r s, C r s ≤ Cm := fun r s =>
    (Finset.single_le_sum (f := fun s => C r s) (fun _ _ => by positivity)
      (Finset.mem_univ s)).trans
      (Finset.single_le_sum (f := fun r => ∑ s, C r s) (fun _ _ => by positivity)
        (Finset.mem_univ r))
  refine ⟨4 * Cm, fun G L M hM hL hB a w => ?_⟩
  have hK : 0 ≤ (Cm : ℝ) * (M + L) := by positivity
  have hKe : ((Cm : ℝ) * (M + L)).toNNReal = Cm * (M.toNNReal + L) := by
    rw [show (Cm : ℝ) * (M + L) = ((Cm * (M.toNNReal + L) : ℝ≥0) : ℝ) by
      push_cast [Real.coe_toNNReal _ hM]; ring, Real.toNNReal_coe]
  have hT : ∀ c r s, QBound D ν (Cm * (M + L)) (qTwistHilbert D (𝐌 r) (𝐌 s) (G c)) :=
    fun c r s w => by
      obtain ⟨h1, h2⟩ := hC r s (fun ζ => qPart w (G c ζ)) L M hM (hL c w) (hB c w)
      refine ⟨holderOnWith_congr' (h1.mono_const ?_) fun ξ _ => by rw [qPart_qTwistHilbert],
        fun ξ hξ => ?_⟩
      · rw [hKe]
        exact mul_le_mul_left (hCm r s) _
      · rw [qPart_qTwistHilbert]
        exact (h2 ξ hξ).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 (hCm r s))
          (by positivity))
  have hc : ∀ c k, QBound D ν (Cm * (M + L)) (fun ξ => qHilbertCoeff D k (G c) ξ) :=
    fun c k => QBound.qComb (hT c) hK k
  have hs : QBound D ν ((Cm * (M + L) + Cm * (M + L)) + Cm * (M + L) + Cm * (M + L))
      (fun ξ => qHilbertCol D G a ξ) := by
    simp only [qHilbertCol, Fin.sum_univ_four]
    exact (((hc 0 (a - 0)).add (hc 1 (a - 1)) hK hK).add (hc 2 (a - 2)) (by positivity)
      hK).add (hc 3 (a - 3)) (by positivity) hK
  have e : (Cm : ℝ) * (M + L) + Cm * (M + L) + Cm * (M + L) + Cm * (M + L) =
      ((4 * Cm : ℝ≥0) : ℝ) * (M + L) := by
    push_cast
    ring
  rw [e] at hs
  obtain ⟨h1, h2⟩ := hs w
  refine ⟨h1.mono_const (le_of_eq ?_), h2⟩
  rw [show ((4 * Cm : ℝ≥0) : ℝ) * (M + L) = ((4 * Cm * (M.toNNReal + L) : ℝ≥0) : ℝ) by
    push_cast [Real.coe_toNNReal _ hM]; ring, Real.toNNReal_coe, mul_assoc]

end Bounded

end CliffordAnalysis
