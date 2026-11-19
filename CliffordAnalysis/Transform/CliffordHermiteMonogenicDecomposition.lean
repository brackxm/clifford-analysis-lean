/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHermiteMonogenicOperators
public import CliffordAnalysis.Spherical.LieSphereMonogenic

/-!
# The CHM-decomposition of `eⱼ`, `x`, `∂`, `xⱼ`, `∂ⱼ`

[BDeSS06b, §5].  On the span `𝓜` of the Clifford–Hermite functions
(`Transform/CliffordHermiteMonogenicOperators.lean`), with the relations of
`ClassicalAnalysis/DiracWeyl/DiracWeylLadder.lean`:

* `cliffordGenM_mem_two` — for `m = 2`, `eⱼ ∈ χ⁻_{−2,2}`;
* `tauM`, `deltaM` — `τⱼ`, `δⱼ` on `𝓜`; `tauM_mem`, `deltaM_mem` — **Lemma 1**;
  `gammaShiftM_piece` — `m − 2 − 2Γ` acts on `𝓜_{s,k}` by `m − 2 + 2k` (`s` even) and `−(m + 2k)`
  (`s` odd); `isUnit_gammaShiftM` — it is invertible for `m > 2`; `gammaShiftInvM_mem` — its
  inverse is in `χ⁺_{0,0}`; `cliffordGenM_eq` — **`eⱼ = E⁰ⱼ + E¹ⱼ`**, `E⁰ⱼ ∈ χ⁺_{0,0}`,
  `E¹ⱼ ∈ χ⁻_{−2,2}`; `cliffordGenZeroM_mapsTo`, `cliffordGenOneM_mapsTo` — their action on the
  `𝓜_{s,k}`;
* `posM_not_mem`, `diracM_not_mem` — `x` and `∂` are neither CH-monogenic nor CH-anti-monogenic;
  `posSubDiracM_mem`, `posAddDiracM_mem` — **Lemma 3**; `posM_diracM_decomposition` —
  `x = X⁰ + X¹`, `∂ = D⁰ + D¹`;
* `chMonogenic_two_zero_mapsTo`, `chMonogenic_zero_two_mapsTo`, `chMonogenic_neg_two_zero_mapsTo`,
  `chMonogenic_zero_neg_two_mapsTo`, `chAntiMonogenic_zero_two_mapsTo`,
  `chAntiMonogenic_neg_two_zero_mapsTo` — the action on the `𝓜_{s,k}` of the degrees met in §5,
  `m > 2`;
* `coordM_eq`, `coordPart0_mem`–`coordPart5_mem` — `xⱼ = x⁰ⱼ + ⋯ + x⁵ⱼ` with their degrees;
  `derivM_eq`, `derivPart0_mem`–`derivPart5_mem` — the same for `∂ⱼ`, where
  `∂²ⱼ, ∂³ⱼ, ∂⁵ⱼ` are `x²ⱼ, x³ⱼ, x⁵ⱼ` (`derivPart2_eq_coordPart2`, …).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open SchwartzMap

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## `eⱼ` -/

/-- `eⱼ` on `𝓜`, `m ≥ 1`. -/
def cliffordGenM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm (G_mem_cliffordDiffOps j)

/-- **For `m = 2`, `eⱼ ∈ χ⁻_{−2,2}`**. -/
theorem cliffordGenM_mem_two (j : Fin 2) : cliffordGenM two_pos j ∈ chAntiMonogenic 2 (-2) 2 := by
  have h := isAntiLadder_diffRestrict two_pos (G_mem_cliffordDiffOps j)
    ((schwartzDiracWeyl 2).isAntiLadder_G_of_anticomm j ((schwartzDiracWeyl 2).gamma_anticomm_G_two j))
  rw [Nat.cast_ofNat] at h
  rw [chAntiMonogenic, Set.mem_ofPred_eq]
  exact h

theorem tau_mem_cliffordDiffOps (j : Fin m) : (schwartzDiracWeyl m).tau j ∈ cliffordDiffOps m :=
  neg_mem (add_mem (mul_mem gamma_mem_cliffordDiffOps (G_mem_cliffordDiffOps j))
    (mul_mem (G_mem_cliffordDiffOps j) (add_mem (sub_mem gamma_mem_cliffordDiffOps
      (Subalgebra.natCast_mem _ m)) (Subalgebra.natCast_mem _ 2))))

theorem delta_mem_cliffordDiffOps (j : Fin m) : (schwartzDiracWeyl m).delta j ∈ cliffordDiffOps m :=
  sub_mem (mul_mem gamma_mem_cliffordDiffOps (G_mem_cliffordDiffOps j))
    (mul_mem (G_mem_cliffordDiffOps j) gamma_mem_cliffordDiffOps)

theorem gammaShift_mem_cliffordDiffOps :
    (m : Module.End ℂ (CliffordSchwartz m)) - 2 - 2 * (schwartzDiracWeyl m).gamma ∈ cliffordDiffOps m :=
  sub_mem (sub_mem (Subalgebra.natCast_mem _ m) (Subalgebra.natCast_mem _ 2))
    (mul_mem (Subalgebra.natCast_mem _ 2) gamma_mem_cliffordDiffOps)

/-- `τⱼ = −(Γ eⱼ + eⱼ(Γ − m + 2))` on `𝓜`. -/
def tauM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm (tau_mem_cliffordDiffOps j)

/-- `δⱼ = Γ eⱼ − eⱼ Γ` on `𝓜`. -/
def deltaM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm (delta_mem_cliffordDiffOps j)

/-- `m − 2 − 2Γ` on `𝓜`. -/
def gammaShiftM (hm : 0 < m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm gammaShift_mem_cliffordDiffOps

/-- **Lemma 1: `τⱼ ∈ χ⁺_{0,0}`**. -/
theorem tauM_mem (hm : 0 < m) (j : Fin m) : tauM hm j ∈ chMonogenic m 0 0 :=
  isLadder_diffRestrict hm _ ((schwartzDiracWeyl m).isLadder_tau j)

/-- **Lemma 1: `δⱼ ∈ χ⁻_{−2,2}`**. -/
theorem deltaM_mem (hm : 0 < m) (j : Fin m) : deltaM hm j ∈ chAntiMonogenic m (-2) 2 :=
  isAntiLadder_diffRestrict hm _ ((schwartzDiracWeyl m).isAntiLadder_delta j)

/-- `m − 2 − 2Γ ∈ χ⁺_{0,0}`. -/
theorem gammaShiftM_mem (hm : 0 < m) : gammaShiftM hm ∈ chMonogenic m 0 0 :=
  isLadder_diffRestrict hm _ (schwartzDiracWeyl m).isLadder_gammaShift

/-- **`τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`** on `𝓜`. -/
theorem tauM_add_deltaM (hm : 0 < m) (j : Fin m) :
    tauM hm j + deltaM hm j = cliffordGenM hm j * gammaShiftM hm :=
  LinearMap.ext fun f => Subtype.ext <| congrArg (fun L : Module.End ℂ (CliffordSchwartz m) => L f)
    ((schwartzDiracWeyl m).tau_add_delta j)

variable (m) in
/-- The eigenvalue of `m − 2 − 2Γ` on `𝓜_{s,k}`: `m − 2 + 2k` for even `s`, `−(m + 2k)` for odd
`s`. -/
def chGammaShiftEigen (i : ℕ × ℕ) : ℂ :=
  if Even i.1 then (m : ℂ) - 2 + 2 * i.2 else -((m : ℂ) + 2 * i.2)

/-- **`m − 2 − 2Γ` has eigenvalue `2k + m − 2` on `𝓜_{s,k}` for even `s` and `−(m + 2k)` for odd
`s`**. -/
theorem gammaShiftM_piece (hm : 0 < m) (i : ℕ × ℕ) (f : cliffordHermiteSpan m)
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m i) :
    gammaShiftM hm f = chGammaShiftEigen m i • f := by
  refine Subtype.ext ?_
  change ((m : Module.End ℂ (CliffordSchwartz m)) - 2 - 2 * (schwartzDiracWeyl m).gamma) f = _
  rw [LinearMap.sub_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    gamma_piece (s := i.1) (k := i.2) hf, map_smul, Submodule.coe_smul]
  simp only [natCast_apply_eq_smul, Module.End.ofNat_apply, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [chGammaShiftEigen, cliffordHermiteGammaEigenvalue]
  split_ifs with hs
  · push_cast; module
  · push_cast; module

theorem chGammaShiftEigen_ne_zero (hm : 2 < m) (i : ℕ × ℕ) : chGammaShiftEigen m i ≠ 0 := by
  unfold chGammaShiftEigen
  split_ifs
  · exact_mod_cast (show ((m : ℤ) - 2 + 2 * i.2 : ℤ) ≠ 0 by omega) ∘ by
      intro h; exact_mod_cast h
  · exact_mod_cast (show (-((m : ℤ) + 2 * i.2) : ℤ) ≠ 0 by omega) ∘ by
      intro h; exact_mod_cast h

/-- **`m − 2 − 2Γ` is invertible on `𝓜` for `m > 2`**. -/
theorem isUnit_gammaShiftM (hm : 2 < m) : IsUnit (gammaShiftM (Nat.zero_lt_of_lt hm)) :=
  (isJointEigenDecomposition (Nat.zero_lt_of_lt hm)).isUnit_of_eigen (chGammaShiftEigen m)
    (chGammaShiftEigen_ne_zero hm) fun i f hf => gammaShiftM_piece _ i f hf

/-- `(m − 2 − 2Γ)⁻¹` on `𝓜`. -/
def gammaShiftInvM (hm : 0 < m) : Module.End ℂ (cliffordHermiteSpan m) := Ring.inverse (gammaShiftM hm)

/-- **`(m − 2 − 2Γ)⁻¹ ∈ χ⁺_{0,0}`**. -/
theorem gammaShiftInvM_mem (hm : 2 < m) : gammaShiftInvM (Nat.zero_lt_of_lt hm) ∈ chMonogenic m 0 0 :=
  IsLadder.ringInverse (gammaShiftM_mem _) (isUnit_gammaShiftM hm)

/-- `E⁰ⱼ = τⱼ(m − 2 − 2Γ)⁻¹`. -/
def cliffordGenZeroM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  tauM hm j * gammaShiftInvM hm

/-- `E¹ⱼ = δⱼ(m − 2 − 2Γ)⁻¹`. -/
def cliffordGenOneM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  deltaM hm j * gammaShiftInvM hm

/-- **`E⁰ⱼ ∈ χ⁺_{0,0}`**, `m > 2`. -/
theorem cliffordGenZeroM_mem (hm : 2 < m) (j : Fin m) :
    cliffordGenZeroM (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 0 := by
  have := (tauM_mem (Nat.zero_lt_of_lt hm) j).mul (gammaShiftInvM_mem hm)
  rw [add_zero] at this
  exact this

/-- **`E¹ⱼ ∈ χ⁻_{−2,2}`**, `m > 2`. -/
theorem cliffordGenOneM_mem (hm : 2 < m) (j : Fin m) :
    cliffordGenOneM (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 2 := by
  have := (deltaM_mem (Nat.zero_lt_of_lt hm) j).mul_isLadder (gammaShiftInvM_mem hm)
  rw [add_zero, zero_add] at this
  exact this

/-- **`eⱼ = (τⱼ + δⱼ)(m − 2 − 2Γ)⁻¹ = E⁰ⱼ + E¹ⱼ`**, `m > 2`. -/
theorem cliffordGenM_eq (hm : 2 < m) (j : Fin m) :
    cliffordGenM (Nat.zero_lt_of_lt hm) j =
        (tauM (Nat.zero_lt_of_lt hm) j + deltaM (Nat.zero_lt_of_lt hm) j) * gammaShiftInvM (Nat.zero_lt_of_lt hm) ∧
      cliffordGenM (Nat.zero_lt_of_lt hm) j = cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j := by
  have h1 : cliffordGenM (Nat.zero_lt_of_lt hm) j =
      (tauM (Nat.zero_lt_of_lt hm) j + deltaM (Nat.zero_lt_of_lt hm) j) * gammaShiftInvM (Nat.zero_lt_of_lt hm) := by
    rw [tauM_add_deltaM, gammaShiftInvM, mul_assoc, Ring.mul_inverse_cancel _ (isUnit_gammaShiftM hm),
      mul_one]
  exact ⟨h1, by rw [h1, add_mul]; rfl⟩

/-- **The action of `E⁰ⱼ`**: `E⁰ⱼ 𝓜_{s,k} ⊂ 𝓜_{s,k}`, `m > 2`. -/
theorem cliffordGenZeroM_mapsTo (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k) := by
  have hA : cliffordGenZeroM (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m ((0 : ℤ) : ℂ) ((0 : ℤ) : ℂ) := by
    simpa using cliffordGenZeroM_mem hm j
  have := chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA hf (t₁ := s) (t₂ := k) fun i e1 e2 => by
    unfold chConst at e1 e2; split_ifs at e1 e2 <;> omega
  rwa [cliffordHermiteSpanPieceZ_natCast] at this

/-- **The action of `E¹ⱼ`**, `m > 2`: `𝓜_{s,k} → 𝓜_{s+1,k−1}` for even `s` and `k ≥ 1`, `0` for even
`s` and `k = 0`, `𝓜_{s−1,k+1}` for odd `s`. -/
theorem cliffordGenOneM_mapsTo (hm : 2 < m) (j : Fin m) {s k : ℕ} {f : cliffordHermiteSpan m}
    (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k)) :
    (Even s → 1 ≤ k → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s + 1) (k - 1)) ∧
    (Even s → k = 0 → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) = 0) ∧
    (Odd s → (cliffordGenOneM (Nat.zero_lt_of_lt hm) j f : CliffordSchwartz m) ∈
      cliffordHermiteSpanPieceZ m (s - 1) (k + 1)) := by
  have hB : cliffordGenOneM (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m ((-2 : ℤ) : ℂ) ((2 : ℤ) : ℂ) := by
    simpa using cliffordGenOneM_mem hm j
  refine ⟨fun hs hk => chAntiMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hB hf fun i e1 e2 => ?_,
    fun hs hk => chAntiMonogenic_eq_zero (Nat.zero_lt_of_lt hm) hB hf fun i e1 e2 => ?_,
    fun hs => chAntiMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hB hf fun i e1 e2 => ?_⟩
  all_goals
    first
    | have hs' := Nat.even_iff.1 hs
    | have hs' := Nat.odd_iff.1 hs
    unfold chConst at e1 e2
    split_ifs at e1 e2 <;> omega

/-! ## `x` and `∂` -/

/-- `x` on `𝓜`. -/
def posM (hm : 0 < m) : Module.End ℂ (cliffordHermiteSpan m) := diffRestrict hm pos_mem_cliffordDiffOps

/-- `∂` on `𝓜`. -/
def diracM (hm : 0 < m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm dirac_mem_cliffordDiffOps

/-- **Lemma 3: `x + ∂ ∈ χ⁻_{−2,0}`**. -/
theorem posAddDiracM_mem (hm : 0 < m) : posM hm + diracM hm ∈ chAntiMonogenic m (-2) 0 :=
  isAntiLadder_diffRestrict hm (add_mem pos_mem_cliffordDiffOps dirac_mem_cliffordDiffOps)
    (schwartzDiracWeyl m).isAntiLadder_pos_add_dirac

/-- **Lemma 3: `x − ∂ ∈ χ⁻_{0,2}`**. -/
theorem posSubDiracM_mem (hm : 0 < m) : posM hm - diracM hm ∈ chAntiMonogenic m 0 2 :=
  isAntiLadder_diffRestrict hm (sub_mem pos_mem_cliffordDiffOps dirac_mem_cliffordDiffOps)
    (schwartzDiracWeyl m).isAntiLadder_pos_sub_dirac

/-- `X⁰ = ½(x − ∂)`. -/
def posZeroM (hm : 0 < m) : Module.End ℂ (cliffordHermiteSpan m) := (1 / 2 : ℂ) • (posM hm - diracM hm)

/-- `X¹ = ½(x + ∂)`. -/
def posOneM (hm : 0 < m) : Module.End ℂ (cliffordHermiteSpan m) := (1 / 2 : ℂ) • (posM hm + diracM hm)

/-- **`x = X⁰ + X¹` and `∂ = D⁰ + D¹`, `D⁰ = −½(x − ∂) = −X⁰`, `D¹ = ½(x + ∂) = X¹`, with
`X⁰, −X⁰ ∈ χ⁻_{0,2}` and `X¹ ∈ χ⁻_{−2,0}`**. -/
theorem posM_diracM_decomposition (hm : 0 < m) :
    posM hm = posZeroM hm + posOneM hm ∧ diracM hm = -posZeroM hm + posOneM hm ∧
      posZeroM hm ∈ chAntiMonogenic m 0 2 ∧ posOneM hm ∈ chAntiMonogenic m (-2) 0 ∧
      -posZeroM hm ∈ chAntiMonogenic m 0 2 := by
  refine ⟨by rw [posZeroM, posOneM]; module, by rw [posZeroM, posOneM]; module,
    (posSubDiracM_mem hm).smul _, (posAddDiracM_mem hm).smul _, ?_⟩
  rw [← neg_one_smul ℂ]
  exact ((posSubDiracM_mem hm).smul _).smul _

/-! ### `x` and `∂` are neither CH-monogenic nor CH-anti-monogenic -/

theorem cliffordHermiteFunction_zero_one :
    cliffordHermiteFunction m 0 1 = gaussianC m := by
  rw [cliffordHermiteFunction, cliffordHermite_zero, Algebra.TensorProduct.one_def,
    show (1 : EuclideanCliffordAlgebra m) ⊗ₜ[ℝ] (1 : MvPolynomial (Fin m) ℝ) =
      CliffordPolynomial.tmul 1 1 from rfl, gaussPoly_tmul, schwartzCliffordOp_one,
    ← MvPolynomial.C_1, polyOp_C]
  simp

theorem gaussianC_ne_zero : gaussianC m ≠ 0 := by
  intro h
  have := congrArg (fun g : CliffordSchwartz m => g 0) h
  simp only [gaussianC_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, neg_zero, zero_div, Real.exp_zero, one_smul, zero_apply] at this
  exact one_ne_zero (cliffordC_injective (this.trans (map_zero _).symm))

theorem positionPowerDiracConstant_zero_one : positionPowerDiracConstant m 0 1 = m := by
  simp [positionPowerDiracConstant]

theorem positionPowerDiracConstant_zero_two : positionPowerDiracConstant m 0 2 = 2 := by
  simp [positionPowerDiracConstant]

theorem cliffordHermiteFunction_one_relations (hm : 0 < m) :
    let φ := fun s => cliffordHermiteFunction m s (1 : CliffordPolynomial m)
    ((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (φ 1) =
        -(((√2 * m : ℝ) : ℂ) • φ 0) ∧
      ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (φ 1) = -((√2 : ℂ) • φ 2) ∧
      (schwartzDiracWeyl m).opOne (φ 0) = 0 ∧
      (schwartzDiracWeyl m).opOne (φ 2) = (2 : ℂ) • φ 2 ∧ φ 0 ≠ 0 ∧ φ 2 ≠ 0 := by
  intro φ
  have h1 := (mem_homogeneousMonogenicSubmodule _).1 (one_mem_homogeneousMonogenicSubmodule (n := m))
  have hφ1 := dirac_add_pos_cliffordHermiteFunction_succ h1.1 h1.2 0
  have hφ2 := dirac_add_pos_cliffordHermiteFunction_succ h1.1 h1.2 1
  rw [positionPowerDiracConstant_zero_one] at hφ1
  rw [show (0 + 1 + 1 : ℕ) = 2 from rfl, positionPowerDiracConstant_zero_two] at hφ2
  have h0 : φ 0 ≠ 0 := by
    simp only [φ]; rw [cliffordHermiteFunction_zero_one]; exact gaussianC_ne_zero
  have hm' : ((√2 * m : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √2 * m := mul_pos (Real.sqrt_pos.2 two_pos) (by exact_mod_cast hm)
    exact_mod_cast this.ne'
  have h1' : φ 1 ≠ 0 := by
    intro h
    simp only [φ] at h hφ1
    rw [h, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at hφ1
    exact hφ1.elim hm' h0
  refine ⟨hφ1, dirac_sub_pos_cliffordHermiteFunction 1 1, ?_, ?_, h0, ?_⟩
  · have := opOne_cliffordHermiteFunction h1.1 h1.2 0
    simp only [φ, this]; simp [positionPowerDiracConstant]
  · have := opOne_cliffordHermiteFunction h1.1 h1.2 2
    simp only [φ, this, positionPowerDiracConstant_zero_two]; norm_num
  · intro h
    simp only [φ] at h hφ2
    rw [h, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at hφ2
    refine hφ2.elim (fun e => ?_) h1'
    have : (0 : ℝ) < √2 * 2 := mul_pos (Real.sqrt_pos.2 two_pos) two_pos
    exact this.ne' (by exact_mod_cast e)

/-- An operator mapping `𝓜_{1,0}` into one piece is neither `x` nor `∂` on `φ_{1,1}`. -/
theorem not_mapsTo_piece (hm : 0 < m) {T : Module.End ℂ (CliffordSchwartz m)} (σ : ℂ) (hσ : σ ≠ 0)
    (hT : T (cliffordHermiteFunction m 1 1) = (2 : ℂ)⁻¹ •
      (((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m 1 1) +
        σ • ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m 1 1)))
    (s' k' : ℕ) : T (cliffordHermiteFunction m 1 1) ∉ cliffordHermiteSpanPiece m (s', k') := by
  intro hmem
  obtain ⟨hφ1, hφ1', hO0, hO2, h0, h2⟩ := cliffordHermiteFunction_one_relations hm
  have he := opOne_piece hmem
  rw [hT, hφ1, hφ1'] at he
  have key : (2 : ℂ)⁻¹ • (-(((√2 * m : ℝ) : ℂ) • cliffordHermiteFunction m 0 1) +
      σ • -((√2 : ℂ) • cliffordHermiteFunction m 2 1)) =
      ((2 : ℂ)⁻¹ * -((√2 * m : ℝ) : ℂ)) • cliffordHermiteFunction m 0 1 +
        ((2 : ℂ)⁻¹ * (σ * -(√2 : ℂ))) • cliffordHermiteFunction m 2 1 := by module
  rw [key] at he
  refine apply_smul_add_smul_ne_smul_of_eigen_zero_two hO0 hO2 h0 h2 ?_ ?_ _ he
  · have : (0 : ℝ) < √2 * m := mul_pos (Real.sqrt_pos.2 two_pos) (by exact_mod_cast hm)
    have : ((√2 * m : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this.ne'
    simpa using this
  · have : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
    simp [hσ, this]

theorem cliffordHermiteFunction_one_mem :
    cliffordHermiteFunction m 1 1 ∈ cliffordHermiteSpan m ∧
      cliffordHermiteFunction m 1 1 ∈ cliffordHermiteSpanPiece m (1, 0) :=
  ⟨cliffordHermiteFunction_mem_span one_mem_homogeneousMonogenicSubmodule,
    cliffordHermiteFunction_mem_piece one_mem_homogeneousMonogenicSubmodule⟩

/-- An endomorphism of `𝓜` acting as `T` on `φ_{1,1}` lies in no `χ^±_{λ,κ}` when
`T φ_{1,1} = ½((∂ + x) + σ(∂ − x)) φ_{1,1}`, `σ ≠ 0`. -/
theorem not_mem_chMonogenic_of (hm : 0 < m) {A : Module.End ℂ (cliffordHermiteSpan m)}
    {T : Module.End ℂ (CliffordSchwartz m)} (σ : ℂ) (hσ : σ ≠ 0)
    (hT : T (cliffordHermiteFunction m 1 1) = (2 : ℂ)⁻¹ •
      (((schwartzDiracWeyl m).dirac + (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m 1 1) +
        σ • ((schwartzDiracWeyl m).dirac - (schwartzDiracWeyl m).pos) (cliffordHermiteFunction m 1 1)))
    (hA : ∀ f : cliffordHermiteSpan m, (A f : CliffordSchwartz m) = T f) (a b : ℂ) :
    A ∉ chMonogenic m a b ∧ A ∉ chAntiMonogenic m a b := by
  obtain ⟨hmem, hpiece⟩ := cliffordHermiteFunction_one_mem (m := m)
  constructor
  · intro hA'
    obtain ⟨s', k', h⟩ := exists_chMonogenic_mapsTo hm 1 0 a b
    have := h A hA' ⟨_, hmem⟩ hpiece
    rw [hA] at this
    exact not_mapsTo_piece hm σ hσ hT s' k' this
  · intro hA'
    obtain ⟨s', k', h⟩ := exists_chAntiMonogenic_mapsTo hm 1 0 a b
    have := h A hA' ⟨_, hmem⟩ hpiece
    rw [hA] at this
    exact not_mapsTo_piece hm σ hσ hT s' k' this

/-- **`x` is neither CH-monogenic nor CH-anti-monogenic**, `m ≥ 1`. -/
theorem posM_not_mem (hm : 0 < m) (a b : ℂ) :
    posM hm ∉ chMonogenic m a b ∧ posM hm ∉ chAntiMonogenic m a b :=
  not_mem_chMonogenic_of hm (-1) (by norm_num) (by
    rw [neg_one_smul, ← sub_eq_add_neg, ← LinearMap.sub_apply]
    simp only [add_sub_sub_cancel]
    rw [← two_smul ℂ, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])
    (fun _ => rfl) a b

/-- **`∂` is neither CH-monogenic nor CH-anti-monogenic**, `m ≥ 1`. -/
theorem diracM_not_mem (hm : 0 < m) (a b : ℂ) :
    diracM hm ∉ chMonogenic m a b ∧ diracM hm ∉ chAntiMonogenic m a b :=
  not_mem_chMonogenic_of hm 1 one_ne_zero (by
    rw [one_smul, ← LinearMap.add_apply]
    simp only [add_add_sub_cancel]
    rw [← two_smul ℂ, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul])
    (fun _ => rfl) a b

/-! ## The action tables of the degrees met in §5 -/

theorem mem_chMonogenic_of_eq {A : Module.End ℂ (cliffordHermiteSpan m)} {a b a' b' : ℂ}
    (h : A ∈ chMonogenic m a b) (ha : a = a') (hb : b = b') : A ∈ chMonogenic m a' b' :=
  ha ▸ hb ▸ h

theorem mem_chAntiMonogenic_of_eq {A : Module.End ℂ (cliffordHermiteSpan m)} {a b a' b' : ℂ}
    (h : A ∈ chAntiMonogenic m a b) (ha : a = a') (hb : b = b') : A ∈ chAntiMonogenic m a' b' :=
  ha ▸ hb ▸ h

section Tables

variable (hm : 2 < m) {A : Module.End ℂ (cliffordHermiteSpan m)} {s k : ℕ}
  {f : cliffordHermiteSpan m} (hf : (f : CliffordSchwartz m) ∈ cliffordHermiteSpanPiece m (s, k))
include hm hf

/-- `A ∈ χ⁺_{2,0}`, `m > 2`: `𝓜_{s,k} → 𝓜_{s+2,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even, `k = 0`),
`𝓜_{s,k+1}` (`s` odd). -/
theorem chMonogenic_two_zero_mapsTo (hA : A ∈ chMonogenic m 2 0) :
    (Even s → 1 ≤ k → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m (s + 2) (k - 1)) ∧
    (Even s → k = 0 → (A f : CliffordSchwartz m) = 0) ∧
    (Odd s → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m s (k + 1)) := by
  have hA' : A ∈ chMonogenic m ((2 : ℤ) : ℂ) ((0 : ℤ) : ℂ) := mem_chMonogenic_of_eq hA (by simp) (by simp)
  refine ⟨fun hs hk => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs hk => chMonogenic_eq_zero (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_⟩
  all_goals
    first
    | have hs' := Nat.even_iff.1 hs
    | have hs' := Nat.odd_iff.1 hs
    unfold chConst at e1 e2
    split_ifs at e1 e2 <;> omega

/-- `A ∈ χ⁺_{0,2}`, `m > 2`: `𝓜_{s,k} → 𝓜_{s,k+1}` (`s` even), `𝓜_{s+2,k−1}` (`s` odd, `k ≥ 1`),
`0` (`s` odd, `k = 0`). -/
theorem chMonogenic_zero_two_mapsTo (hA : A ∈ chMonogenic m 0 2) :
    (Even s → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m s (k + 1)) ∧
    (Odd s → 1 ≤ k → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m (s + 2) (k - 1)) ∧
    (Odd s → k = 0 → (A f : CliffordSchwartz m) = 0) := by
  have hA' : A ∈ chMonogenic m ((0 : ℤ) : ℂ) ((2 : ℤ) : ℂ) := mem_chMonogenic_of_eq hA (by simp) (by simp)
  refine ⟨fun hs => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs hk => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs hk => chMonogenic_eq_zero (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_⟩
  all_goals
    first
    | have hs' := Nat.even_iff.1 hs
    | have hs' := Nat.odd_iff.1 hs
    unfold chConst at e1 e2
    split_ifs at e1 e2 <;> omega

/-- `A ∈ χ⁺_{−2,0}`, `m > 2`: `𝓜_{s,k} → 𝓜_{s−2,k+1}` (`s` even), `𝓜_{s,k−1}` (`s` odd, `k ≥ 1`),
`0` (`s` odd, `k = 0`). -/
theorem chMonogenic_neg_two_zero_mapsTo (hA : A ∈ chMonogenic m (-2) 0) :
    (Even s → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m (s - 2) (k + 1)) ∧
    (Odd s → 1 ≤ k → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m s (k - 1)) ∧
    (Odd s → k = 0 → (A f : CliffordSchwartz m) = 0) := by
  have hA' : A ∈ chMonogenic m ((-2 : ℤ) : ℂ) ((0 : ℤ) : ℂ) :=
    mem_chMonogenic_of_eq hA (by simp) (by simp)
  refine ⟨fun hs => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs hk => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs hk => chMonogenic_eq_zero (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_⟩
  all_goals
    first
    | have hs' := Nat.even_iff.1 hs
    | have hs' := Nat.odd_iff.1 hs
    unfold chConst at e1 e2
    split_ifs at e1 e2 <;> omega

/-- `A ∈ χ⁺_{0,−2}`, `m > 2`: `𝓜_{s,k} → 𝓜_{s,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even, `k = 0`),
`𝓜_{s−2,k+1}` (`s` odd). -/
theorem chMonogenic_zero_neg_two_mapsTo (hA : A ∈ chMonogenic m 0 (-2)) :
    (Even s → 1 ≤ k → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m s (k - 1)) ∧
    (Even s → k = 0 → (A f : CliffordSchwartz m) = 0) ∧
    (Odd s → (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m (s - 2) (k + 1)) := by
  have hA' : A ∈ chMonogenic m ((0 : ℤ) : ℂ) ((-2 : ℤ) : ℂ) :=
    mem_chMonogenic_of_eq hA (by simp) (by simp)
  refine ⟨fun hs hk => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs hk => chMonogenic_eq_zero (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_,
    fun hs => chMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hA' hf fun i e1 e2 => ?_⟩
  all_goals
    first
    | have hs' := Nat.even_iff.1 hs
    | have hs' := Nat.odd_iff.1 hs
    unfold chConst at e1 e2
    split_ifs at e1 e2 <;> omega

/-- `B ∈ χ⁻_{0,2}`, `m > 2`: `𝓜_{s,k} → 𝓜_{s+1,k}`. -/
theorem chAntiMonogenic_zero_two_mapsTo (hB : A ∈ chAntiMonogenic m 0 2) :
    (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m (s + 1) k := by
  have hB' : A ∈ chAntiMonogenic m ((0 : ℤ) : ℂ) ((2 : ℤ) : ℂ) :=
    mem_chAntiMonogenic_of_eq hB (by simp) (by simp)
  refine chAntiMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hB' hf fun i e1 e2 => ?_
  unfold chConst at e1 e2
  split_ifs at e1 e2 <;> omega

/-- `B ∈ χ⁻_{−2,0}`, `m > 2`: `𝓜_{s,k} → 𝓜_{s−1,k}`. -/
theorem chAntiMonogenic_neg_two_zero_mapsTo (hB : A ∈ chAntiMonogenic m (-2) 0) :
    (A f : CliffordSchwartz m) ∈ cliffordHermiteSpanPieceZ m (s - 1) k := by
  have hB' : A ∈ chAntiMonogenic m ((-2 : ℤ) : ℂ) ((0 : ℤ) : ℂ) :=
    mem_chAntiMonogenic_of_eq hB (by simp) (by simp)
  refine chAntiMonogenic_mem_pieceZ (Nat.zero_lt_of_lt hm) hB' hf fun i e1 e2 => ?_
  unfold chConst at e1 e2
  split_ifs at e1 e2 <;> omega

end Tables

/-! ## `xⱼ` and `∂ⱼ` -/

/-- `xⱼ` on `𝓜`. -/
def coordM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm (X_mem_cliffordDiffOps j)

/-- `∂ⱼ` on `𝓜`. -/
def derivM (hm : 0 < m) (j : Fin m) : Module.End ℂ (cliffordHermiteSpan m) :=
  diffRestrict hm (D_mem_cliffordDiffOps j)

/-- **`xⱼ = −½(x eⱼ + eⱼ x)`** on `𝓜`. -/
theorem coordM_eq_half (hm : 0 < m) (j : Fin m) :
    coordM hm j = -((1 / 2 : ℂ) • (posM hm * cliffordGenM hm j + cliffordGenM hm j * posM hm)) :=
  LinearMap.ext fun f => Subtype.ext <| congrArg (fun L : Module.End ℂ (CliffordSchwartz m) => L f)
    ((schwartzDiracWeyl m).X_eq_pos_G j)

/-- **`∂ⱼ = −½(∂ eⱼ + eⱼ ∂)`** on `𝓜`. -/
theorem derivM_eq_half (hm : 0 < m) (j : Fin m) :
    derivM hm j = -((1 / 2 : ℂ) • (diracM hm * cliffordGenM hm j + cliffordGenM hm j * diracM hm)) :=
  LinearMap.ext fun f => Subtype.ext <| congrArg (fun L : Module.End ℂ (CliffordSchwartz m) => L f)
    ((schwartzDiracWeyl m).D_eq_dirac_G j)

section Parts

variable (hm : 0 < m) (j : Fin m)

/-- `x⁰ⱼ = −½ X⁰E¹ⱼ`. -/
def coordPart0 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (posZeroM hm * cliffordGenOneM hm j)
/-- `x¹ⱼ = −½ E¹ⱼX⁰`. -/
def coordPart1 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (cliffordGenOneM hm j * posZeroM hm)
/-- `x²ⱼ = −½ E¹ⱼX¹`. -/
def coordPart2 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (cliffordGenOneM hm j * posOneM hm)
/-- `x³ⱼ = −½ X¹E¹ⱼ`. -/
def coordPart3 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (posOneM hm * cliffordGenOneM hm j)
/-- `x⁴ⱼ = −½(X⁰E⁰ⱼ + E⁰ⱼX⁰)`. -/
def coordPart4 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (posZeroM hm * cliffordGenZeroM hm j + cliffordGenZeroM hm j * posZeroM hm)
/-- `x⁵ⱼ = −½(X¹E⁰ⱼ + E⁰ⱼX¹)`. -/
def coordPart5 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (posOneM hm * cliffordGenZeroM hm j + cliffordGenZeroM hm j * posOneM hm)

/-- `∂⁰ⱼ = −½ D⁰E¹ⱼ`, `D⁰ = −X⁰`. -/
def derivPart0 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (-posZeroM hm * cliffordGenOneM hm j)
/-- `∂¹ⱼ = −½ E¹ⱼD⁰`. -/
def derivPart1 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (cliffordGenOneM hm j * -posZeroM hm)
/-- `∂²ⱼ = −½ E¹ⱼD¹`, `D¹ = X¹`. -/
def derivPart2 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (cliffordGenOneM hm j * posOneM hm)
/-- `∂³ⱼ = −½ D¹E¹ⱼ`. -/
def derivPart3 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (posOneM hm * cliffordGenOneM hm j)
/-- `∂⁴ⱼ = −½(D⁰E⁰ⱼ + E⁰ⱼD⁰)`. -/
def derivPart4 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (-posZeroM hm * cliffordGenZeroM hm j + cliffordGenZeroM hm j * -posZeroM hm)
/-- `∂⁵ⱼ = −½(D¹E⁰ⱼ + E⁰ⱼD¹)`. -/
def derivPart5 : Module.End ℂ (cliffordHermiteSpan m) :=
  (-(1 / 2) : ℂ) • (posOneM hm * cliffordGenZeroM hm j + cliffordGenZeroM hm j * posOneM hm)

theorem derivPart2_eq_coordPart2 : derivPart2 hm j = coordPart2 hm j := rfl

theorem derivPart3_eq_coordPart3 : derivPart3 hm j = coordPart3 hm j := rfl

theorem derivPart5_eq_coordPart5 : derivPart5 hm j = coordPart5 hm j := rfl

end Parts

/-- **`xⱼ = −½((X⁰ + X¹)(E⁰ⱼ + E¹ⱼ) + (E⁰ⱼ + E¹ⱼ)(X⁰ + X¹)) = x⁰ⱼ + ⋯ + x⁵ⱼ`**, `m > 2`. -/
theorem coordM_eq (hm : 2 < m) (j : Fin m) :
    coordM (Nat.zero_lt_of_lt hm) j = -((1 / 2 : ℂ) •
        ((posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)) *
            (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) +
          (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) *
            (posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)))) ∧
      coordM (Nat.zero_lt_of_lt hm) j = coordPart0 (Nat.zero_lt_of_lt hm) j + coordPart1 (Nat.zero_lt_of_lt hm) j +
        coordPart2 (Nat.zero_lt_of_lt hm) j + coordPart3 (Nat.zero_lt_of_lt hm) j + coordPart4 (Nat.zero_lt_of_lt hm) j +
          coordPart5 (Nat.zero_lt_of_lt hm) j := by
  have h1 : coordM (Nat.zero_lt_of_lt hm) j = -((1 / 2 : ℂ) •
        ((posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)) *
            (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) +
          (cliffordGenZeroM (Nat.zero_lt_of_lt hm) j + cliffordGenOneM (Nat.zero_lt_of_lt hm) j) *
            (posZeroM (Nat.zero_lt_of_lt hm) + posOneM (Nat.zero_lt_of_lt hm)))) := by
    rw [coordM_eq_half, ← (cliffordGenM_eq hm j).2, ← (posM_diracM_decomposition _).1]
  refine ⟨h1, ?_⟩
  rw [h1]
  simp only [coordPart0, coordPart1, coordPart2, coordPart3, coordPart4, coordPart5, add_mul,
    mul_add]
  module

/-- **`∂ⱼ = −½((D⁰ + D¹)(E⁰ⱼ + E¹ⱼ) + (E⁰ⱼ + E¹ⱼ)(D⁰ + D¹)) = ∂⁰ⱼ + ⋯ + ∂⁵ⱼ`**, `m > 2`. -/
theorem derivM_eq (hm : 2 < m) (j : Fin m) :
    derivM (Nat.zero_lt_of_lt hm) j = derivPart0 (Nat.zero_lt_of_lt hm) j + derivPart1 (Nat.zero_lt_of_lt hm) j +
      derivPart2 (Nat.zero_lt_of_lt hm) j + derivPart3 (Nat.zero_lt_of_lt hm) j + derivPart4 (Nat.zero_lt_of_lt hm) j +
        derivPart5 (Nat.zero_lt_of_lt hm) j := by
  rw [derivM_eq_half, (cliffordGenM_eq hm j).2, (posM_diracM_decomposition _).2.1]
  simp only [derivPart0, derivPart1, derivPart2, derivPart3, derivPart4, derivPart5, add_mul,
    mul_add]
  module

section Degrees

variable (hm : 2 < m) (j : Fin m)
include hm

theorem coordPart0_mem : coordPart0 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 2 0 :=
  mem_chMonogenic_of_eq ((((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.1).mul
    (cliffordGenOneM_mem hm j)).smul _) (by norm_num) (by norm_num)

theorem coordPart1_mem : coordPart1 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 2 :=
  mem_chMonogenic_of_eq (((cliffordGenOneM_mem hm j).mul
    ((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.1)).smul _) (by norm_num) (by norm_num)

theorem coordPart2_mem : coordPart2 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m (-2) 0 :=
  mem_chMonogenic_of_eq (((cliffordGenOneM_mem hm j).mul
    ((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.1)).smul _) (by norm_num) (by norm_num)

theorem coordPart3_mem : coordPart3 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 (-2) :=
  mem_chMonogenic_of_eq ((((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.1).mul
    (cliffordGenOneM_mem hm j)).smul _) (by norm_num) (by norm_num)

theorem coordPart4_mem : coordPart4 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m 0 2 :=
  mem_chAntiMonogenic_of_eq (((((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.1).mul_isLadder
    (cliffordGenZeroM_mem hm j)).add (mem_chAntiMonogenic_of_eq
      ((cliffordGenZeroM_mem hm j).mul_isAntiLadder ((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.1))
      (by norm_num) (by norm_num))).smul _) (by norm_num) (by norm_num)

theorem coordPart5_mem : coordPart5 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 0 :=
  mem_chAntiMonogenic_of_eq (((((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.1).mul_isLadder
    (cliffordGenZeroM_mem hm j)).add (mem_chAntiMonogenic_of_eq
      ((cliffordGenZeroM_mem hm j).mul_isAntiLadder ((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.1))
      (by norm_num) (by norm_num))).smul _) (by norm_num) (by norm_num)

theorem derivPart0_mem : derivPart0 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 2 0 :=
  mem_chMonogenic_of_eq ((((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.2).mul
    (cliffordGenOneM_mem hm j)).smul _) (by norm_num) (by norm_num)

theorem derivPart1_mem : derivPart1 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 2 :=
  mem_chMonogenic_of_eq (((cliffordGenOneM_mem hm j).mul
    ((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.2)).smul _) (by norm_num) (by norm_num)

theorem derivPart2_mem : derivPart2 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m (-2) 0 :=
  coordPart2_mem hm j

theorem derivPart3_mem : derivPart3 (Nat.zero_lt_of_lt hm) j ∈ chMonogenic m 0 (-2) :=
  coordPart3_mem hm j

theorem derivPart4_mem : derivPart4 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m 0 2 :=
  mem_chAntiMonogenic_of_eq (((((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.2).mul_isLadder
    (cliffordGenZeroM_mem hm j)).add (mem_chAntiMonogenic_of_eq
      ((cliffordGenZeroM_mem hm j).mul_isAntiLadder ((posM_diracM_decomposition (Nat.zero_lt_of_lt hm)).2.2.2.2))
      (by norm_num) (by norm_num))).smul _) (by norm_num) (by norm_num)

theorem derivPart5_mem : derivPart5 (Nat.zero_lt_of_lt hm) j ∈ chAntiMonogenic m (-2) 0 :=
  coordPart5_mem hm j

end Degrees

end CliffordAnalysis
