/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.PolynomialCliffordHermiteMonogenic

/-!
# The PCHM-decompositions of `eⱼ`, `∂ⱼ`, `x` and `xⱼ`

[BDeSS06c, §5].  On the real Clifford polynomials, with the PCH-monogenic and PCH-anti-monogenic
operators `φ^±_{λ,κ}` of `Spherical/PolynomialCliffordHermiteMonogenic.lean` (`∂² + E`, `Γ`):

* `cliffordGenPoly`, `coordPoly`, `partialPoly` — `eⱼ`, `xⱼ`, `∂ⱼ`;
  `pchOperator_comm_cliffordGenPoly`, `angular_anticomm_cliffordGenPoly_two`,
  `cliffordGenPoly_two_mem` — for `m = 2`, `[∂² + E, eⱼ] = 0`, `Γeⱼ = −eⱼΓ`, `eⱼ ∈ φ⁻_{0,−1}`;
* `pchTau`, `pchDelta` — `τⱼ = −(Γeⱼ + eⱼ(Γ − m + 2))`, `δⱼ = [Γ, eⱼ]`; `pchTau_mem`,
  `pchDelta_mem` — **Lemma 5.1**: `τⱼ ∈ φ⁺_{0,0}`, `δⱼ ∈ φ⁻_{0,−1}`; `pchTau_add_pchDelta` —
  `τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`;
* `pchGammaShift` — `m − 2 − 2Γ`; `pchGammaShift_piece` — its eigenvalues `2k + m − 2` (`s` even)
  and `−(2k + m)` (`s` odd) on `H_{s,k}`; `isUnit_pchGammaShift` — invertible for `m > 2`;
  `pchGammaShift_mem`, `pchGammaShiftInv_mem` — it and its inverse lie in `φ⁺_{0,0}`;
* `pchGenZero`, `pchGenOne` — `E⁰ⱼ = τⱼ(m − 2 − 2Γ)⁻¹`, `E¹ⱼ = δⱼ(m − 2 − 2Γ)⁻¹`;
  `cliffordGenPoly_eq` — `eⱼ = (τⱼ + δⱼ)(m − 2 − 2Γ)⁻¹ = E⁰ⱼ + E¹ⱼ`, `m > 2`; `pchGenZero_mem`,
  `pchGenOne_mem` — `E⁰ⱼ ∈ φ⁺_{0,0}`, `E¹ⱼ ∈ φ⁻_{0,−1}`; `pchGenZero_mapsTo`, `pchGenOne_mapsTo` —
  `E⁰ⱼ : H_{s,k} → H_{s,k}`, `E¹ⱼ : H_{s,k} → H_{s+1,k−1}` (`s` even, `k ≥ 1`), `0` (`s` even,
  `k = 0`), `H_{s−1,k+1}` (`s` odd);
* `partialPoly_eq_dirac` — `∂ⱼ = −½(∂eⱼ + eⱼ∂)`; `pchPartialZero`, `pchPartialOne`, `pchPartialTwo`
  — `∂⁰ⱼ = −½∂E¹ⱼ ∈ φ⁺_{−1,1}`, `∂¹ⱼ = −½(∂E⁰ⱼ + E⁰ⱼ∂) ∈ φ⁻_{−1,0}`, `∂²ⱼ = −½E¹ⱼ∂ ∈ φ⁺_{−1,−1}`;
  `partialPoly_eq` — `∂ⱼ = ∂⁰ⱼ + ∂¹ⱼ + ∂²ⱼ`, `m > 2`;
* `polynomialPosition_eq_cliffordHermiteStep_add` — `x = γ + ∂`, `γ = x − ∂ ∈ φ⁻_{1,0}` (Lemma 5.2,
  `cliffordHermiteStep_mem_pchAntiMonogenic`);
  `coordPoly_eq_position` — `xⱼ = −½(xeⱼ + eⱼx)`; `pchCoordZero`, `pchCoordOne`, `pchCoordTwo` —
  `−½γE¹ⱼ ∈ φ⁺_{1,1}`, `−½(γE⁰ⱼ + E⁰ⱼγ) ∈ φ⁻_{1,0}`, `−½E¹ⱼγ ∈ φ⁺_{1,−1}`; `coordPoly_eq` —
  `xⱼ` is their sum with `∂ⱼ`'s three parts, `m > 2`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔼" m => Module.End ℝ (CliffordPolynomial m)

/-! ## `eⱼ` -/

variable (m) in
/-- **`eⱼ`**, the left multiplication by the generator `eⱼ`. -/
abbrev cliffordGenPoly (k : Fin m) : 𝔼 m := (polynomialDiracWeyl m).G k

variable (m) in
/-- **`xⱼ`**, the multiplication by the coordinate `xⱼ`. -/
abbrev coordPoly (k : Fin m) : 𝔼 m := (polynomialDiracWeyl m).X k

variable (m) in
/-- **`∂ⱼ`**, the partial derivative. -/
abbrev partialPoly (k : Fin m) : 𝔼 m := (polynomialDiracWeyl m).D k

/-- **`[∂² + E, eⱼ] = 0`.** -/
theorem pchOperator_comm_cliffordGenPoly (k : Fin m) :
    pchOperator m * cliffordGenPoly m k - cliffordGenPoly m k * pchOperator m = 0 :=
  sub_eq_zero.2 ((polynomialDiracWeyl m).G_commute_diracSqEuler k).symm.eq

/-- **For `m = 2`, `Γeⱼ = −eⱼΓ`.** -/
theorem angular_anticomm_cliffordGenPoly_two (k : Fin 2) :
    polynomialAngularLinearMap * cliffordGenPoly 2 k =
      -(cliffordGenPoly 2 k * polynomialAngularLinearMap) := by
  rw [← polynomialDiracWeyl_gamma]
  exact (polynomialDiracWeyl 2).gamma_anticomm_G_two k

/-- **For `m = 2`, `eⱼ ∈ φ⁻_{0,−1}`.** -/
theorem cliffordGenPoly_two_mem (k : Fin 2) : cliffordGenPoly 2 k ∈ pchAntiMonogenic 2 0 (-1) := by
  have := (polynomialDiracWeyl 2).isReflectedLadder_G_of_anticomm (𝕜 := ℝ) k
    ((polynomialDiracWeyl 2).gamma_anticomm_G_two k) rfl
  rwa [polynomialDiracWeyl_gamma] at this

variable (m) in
/-- **`τⱼ = −(Γeⱼ + eⱼ(Γ − m + 2))`.** -/
abbrev pchTau (k : Fin m) : 𝔼 m := (polynomialDiracWeyl m).tau k

variable (m) in
/-- **`δⱼ = [Γ, eⱼ]`.** -/
abbrev pchDelta (k : Fin m) : 𝔼 m := (polynomialDiracWeyl m).delta k

theorem pchTau_eq (k : Fin m) :
    pchTau m k = -(polynomialAngularLinearMap * cliffordGenPoly m k +
      cliffordGenPoly m k * (polynomialAngularLinearMap - (m : 𝔼 m) + 2)) := by
  rw [pchTau, DiracWeylSystem.tau, polynomialDiracWeyl_gamma]

theorem pchDelta_eq (k : Fin m) :
    pchDelta m k = polynomialAngularLinearMap * cliffordGenPoly m k -
      cliffordGenPoly m k * polynomialAngularLinearMap := by
  rw [pchDelta, DiracWeylSystem.delta, polynomialDiracWeyl_gamma]

/-- **Lemma 5.1: `τⱼ ∈ φ⁺_{0,0}`.** -/
theorem pchTau_mem (k : Fin m) : pchTau m k ∈ pchMonogenic m 0 0 := by
  have := (polynomialDiracWeyl m).isLadder_tau_diracSqEuler (𝕜 := ℝ) k
  rwa [polynomialDiracWeyl_gamma] at this

/-- **Lemma 5.1: `δⱼ ∈ φ⁻_{0,−1}`.** -/
theorem pchDelta_mem (k : Fin m) : pchDelta m k ∈ pchAntiMonogenic m 0 (-1) := by
  have := (polynomialDiracWeyl m).isReflectedLadder_delta (𝕜 := ℝ) k
  rwa [polynomialDiracWeyl_gamma] at this

variable (m) in
/-- **`m − 2 − 2Γ`.** -/
def pchGammaShift : 𝔼 m := (m : 𝔼 m) - 2 - 2 * polynomialAngularLinearMap

/-- **`τⱼ + δⱼ = eⱼ(m − 2 − 2Γ)`.** -/
theorem pchTau_add_pchDelta (k : Fin m) :
    pchTau m k + pchDelta m k = cliffordGenPoly m k * pchGammaShift m := by
  rw [pchGammaShift, ← polynomialDiracWeyl_gamma]
  exact (polynomialDiracWeyl m).tau_add_delta k

/-- **`m − 2 − 2Γ ∈ φ⁺_{0,0}`.** -/
theorem pchGammaShift_mem : pchGammaShift m ∈ pchMonogenic m 0 0 := by
  have := (polynomialDiracWeyl m).isLadder_gammaShift_diracSqEuler (𝕜 := ℝ)
  rwa [polynomialDiracWeyl_gamma] at this

variable (m) in
/-- The eigenvalue of `m − 2 − 2Γ` on `H_{s,k}`: `2k + m − 2` for even `s`, `−(2k + m)` for odd
`s`. -/
def pchGammaShiftEigen (i : ℕ × ℕ) : ℝ :=
  if Even i.1 then 2 * (i.2 : ℝ) + m - 2 else -(2 * (i.2 : ℝ) + m)

/-- **`m − 2 − 2Γ` has eigenvalue `2k + m − 2` on `H_{s,k}` for even `s` and `−(2k + m)` for odd
`s`.** -/
theorem pchGammaShift_piece {i : ℕ × ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m i) : pchGammaShift m f = pchGammaShiftEigen m i • f := by
  obtain ⟨P, hP, rfl⟩ := hf
  change pchGammaShift m (cliffordHermite i.1 P) = _
  rw [pchGammaShift, LinearMap.sub_apply, LinearMap.sub_apply, Module.End.mul_apply,
    (cliffordHermite_eigen hP i.1).2, map_smul]
  simp only [Module.End.natCast_apply, Module.End.ofNat_apply, ← Nat.cast_smul_eq_nsmul ℝ]
  rw [pchGammaShiftEigen]
  change _ = _ • cliffordHermite i.1 P
  split_ifs <;> module

theorem pchGammaShiftEigen_ne_zero (hm : 2 < m) (i : ℕ × ℕ) : pchGammaShiftEigen m i ≠ 0 := by
  unfold pchGammaShiftEigen
  have hm' : (2 : ℝ) < m := by exact_mod_cast hm
  have hk : (0 : ℝ) ≤ i.2 := Nat.cast_nonneg _
  split_ifs
  · intro h; linarith
  · intro h; linarith

/-- **`m − 2 − 2Γ` is invertible for `m > 2`**: its eigenvalues are never zero. -/
theorem isUnit_pchGammaShift (hm : 2 < m) : IsUnit (pchGammaShift m) :=
  (isJointEigenDecomposition_cliffordHermitePoly (Nat.zero_lt_of_lt hm)).isUnit_of_eigen
    (pchGammaShiftEigen m) (pchGammaShiftEigen_ne_zero hm) fun _ _ hf => pchGammaShift_piece hf

variable (m) in
/-- `(m − 2 − 2Γ)⁻¹`. -/
def pchGammaShiftInv : 𝔼 m := Ring.inverse (pchGammaShift m)

/-- **`(m − 2 − 2Γ)⁻¹ ∈ φ⁺_{0,0}`** (`0` when `m − 2 − 2Γ` is not invertible). -/
theorem pchGammaShiftInv_mem : pchGammaShiftInv m ∈ pchMonogenic m 0 0 := by
  by_cases h : IsUnit (pchGammaShift m)
  · exact IsLadder.ringInverse (𝕜 := ℝ) (O₁ := pchOperator m) (O₂ := polynomialAngularLinearMap)
      pchGammaShift_mem h
  · rw [pchGammaShiftInv, Ring.inverse_non_unit _ h]
    exact (isLadder_zero : IsLadder (pchOperator m) polynomialAngularLinearMap 0 (0 : ℝ) 0)

variable (m) in
/-- **`E⁰ⱼ = τⱼ(m − 2 − 2Γ)⁻¹`.** -/
def pchGenZero (k : Fin m) : 𝔼 m := pchTau m k * pchGammaShiftInv m

variable (m) in
/-- **`E¹ⱼ = δⱼ(m − 2 − 2Γ)⁻¹`.** -/
def pchGenOne (k : Fin m) : 𝔼 m := pchDelta m k * pchGammaShiftInv m

/-- **`E⁰ⱼ ∈ φ⁺_{0,0}`.** -/
theorem pchGenZero_mem (k : Fin m) : pchGenZero m k ∈ pchMonogenic m 0 0 := by
  have := (pchMonogenic_mul (pchTau_mem k) (pchGammaShiftInv_mem (m := m))).1
  rwa [add_zero] at this

/-- **`E¹ⱼ ∈ φ⁻_{0,−1}`.** -/
theorem pchGenOne_mem (k : Fin m) : pchGenOne m k ∈ pchAntiMonogenic m 0 (-1) := by
  have := (pchMonogenic_mul_pchAntiMonogenic (pchGammaShiftInv_mem (m := m)) (pchDelta_mem k)).2
  rwa [add_zero, sub_zero] at this

/-- **`eⱼ = (τⱼ + δⱼ)(m − 2 − 2Γ)⁻¹ = E⁰ⱼ + E¹ⱼ`**, `m > 2`. -/
theorem cliffordGenPoly_eq (hm : 2 < m) (k : Fin m) :
    cliffordGenPoly m k = (pchTau m k + pchDelta m k) * pchGammaShiftInv m ∧
      cliffordGenPoly m k = pchGenZero m k + pchGenOne m k := by
  have h1 : cliffordGenPoly m k = (pchTau m k + pchDelta m k) * pchGammaShiftInv m := by
    rw [pchTau_add_pchDelta, pchGammaShiftInv, mul_assoc,
      Ring.mul_inverse_cancel _ (isUnit_pchGammaShift hm), mul_one]
  exact ⟨h1, by rw [h1, add_mul]; rfl⟩

/-- **The action of `E⁰ⱼ`**: `E⁰ⱼ H_{s,k} ⊂ H_{s,k}`, `m ≥ 1`. -/
theorem pchGenZero_mapsTo (hm : 0 < m) (k : Fin m) {s t : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m (s, t)) :
    pchGenZero m k f ∈ cliffordHermitePolyPiece m (s, t) := by
  have hA : pchGenZero m k ∈ pchMonogenic m ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) := by
    simpa using pchGenZero_mem k
  refine mem_of_mem_iSup_of_imp (fun j hj => cliffordFischerEigen_injective hm (Prod.ext ?_ ?_))
    (pchMonogenic_mem_iSup hm hA hf)
  · have := hj.1; push_cast at this; exact_mod_cast this.trans (add_zero _)
  · have := hj.2; push_cast at this; exact_mod_cast this.trans (add_zero _)

/-- **The action of `E¹ⱼ`**, `m > 2`: `H_{s,k} → H_{s+1,k−1}` for even `s` and `k ≥ 1`, `0` for even
`s` and `k = 0`, `H_{s−1,k+1}` for odd `s`. -/
theorem pchGenOne_mapsTo (hm : 2 < m) (k : Fin m) {s t : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m (s, t)) :
    (Even s → 1 ≤ t → pchGenOne m k f ∈ cliffordHermitePolyPiece m (s + 1, t - 1)) ∧
    (Even s → t = 0 → pchGenOne m k f = 0) ∧
    (Odd s → pchGenOne m k f ∈ cliffordHermitePolyPiece m (s - 1, t + 1)) := by
  have h := pchAntiMonogenic_mem_iSup (Nat.zero_lt_of_lt hm) (pchGenOne_mem k) hf
  -- the conditions on `j` as integer equations
  have key : ∀ j : ℕ × ℕ, ((((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m (s, t)).1 : ℤ) + 0 ∧
      (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((m : ℝ) - 1) - ((cliffordFischerEigen m (s, t)).2 : ℤ) + (-1)) →
      (cliffordFischerEigen m j).1 = (cliffordFischerEigen m (s, t)).1 ∧
        (cliffordFischerEigen m j).2 = (m : ℤ) - 2 - (cliffordFischerEigen m (s, t)).2 := by
    intro j hj
    refine ⟨by exact_mod_cast hj.1.trans (add_zero _), ?_⟩
    have : (((cliffordFischerEigen m j).2 : ℤ) : ℝ) =
        (((m : ℤ) - 2 - (cliffordFischerEigen m (s, t)).2 : ℤ) : ℝ) := by
      rw [hj.2]; push_cast; ring
    exact_mod_cast this
  refine ⟨fun hs ht => mem_of_mem_iSup_of_imp (fun j hj => ?_) h,
    fun hs ht => eq_zero_of_mem_iSup_of_not (fun j hj => ?_) h,
    fun hs => mem_of_mem_iSup_of_imp (fun j hj => ?_) h⟩
  · obtain ⟨e1, e2⟩ := key j hj
    have hs' := Nat.even_iff.1 hs
    obtain ⟨j1, j2⟩ := j
    simp only [cliffordFischerEigen, hs', ite_true] at e1 e2
    split_ifs at e2 with hj1
    · omega
    · simp only [Prod.mk.injEq]; omega
  · obtain ⟨e1, e2⟩ := key j hj
    have hs' := Nat.even_iff.1 hs
    obtain ⟨j1, j2⟩ := j
    simp only [cliffordFischerEigen, hs', ite_true, ht] at e1 e2
    split_ifs at e2 with hj1 <;> omega
  · obtain ⟨e1, e2⟩ := key j hj
    have hs' : ¬ s % 2 = 0 := fun h0 => (Nat.not_even_iff_odd.2 hs) (Nat.even_iff.2 h0)
    obtain ⟨j1, j2⟩ := j
    simp only [cliffordFischerEigen, hs', ite_false] at e1 e2
    split_ifs at e2 with hj1
    · simp only [Prod.mk.injEq]; omega
    · omega

/-! ## `∂ⱼ` -/

/-- **`∂ⱼ = −½(∂eⱼ + eⱼ∂)`.** -/
theorem partialPoly_eq_dirac (k : Fin m) :
    partialPoly m k = -(1 / 2 : ℝ) • (polynomialDiracLinearMap * cliffordGenPoly m k +
      cliffordGenPoly m k * polynomialDiracLinearMap) := by
  rw [← polynomialDiracWeyl_dirac, (polynomialDiracWeyl m).dirac_mul_G_add_G_mul_dirac k, two_mul]
  module

variable (m) in
/-- **`∂⁰ⱼ = −½∂E¹ⱼ`.** -/
def pchPartialZero (k : Fin m) : 𝔼 m := -(1 / 2 : ℝ) • (polynomialDiracLinearMap * pchGenOne m k)

variable (m) in
/-- **`∂¹ⱼ = −½(∂E⁰ⱼ + E⁰ⱼ∂)`.** -/
def pchPartialOne (k : Fin m) : 𝔼 m :=
  -(1 / 2 : ℝ) • (polynomialDiracLinearMap * pchGenZero m k +
    pchGenZero m k * polynomialDiracLinearMap)

variable (m) in
/-- **`∂²ⱼ = −½E¹ⱼ∂`.** -/
def pchPartialTwo (k : Fin m) : 𝔼 m := -(1 / 2 : ℝ) • (pchGenOne m k * polynomialDiracLinearMap)

/-- **`∂⁰ⱼ ∈ φ⁺_{−1,1}`.** -/
theorem pchPartialZero_mem (k : Fin m) : pchPartialZero m k ∈ pchMonogenic m (-1) 1 := by
  have := (pchAntiMonogenic_mul (polynomialDirac_mem_pchAntiMonogenic (m := m))
    (pchGenOne_mem k)).1
  rw [add_zero, zero_sub, neg_neg] at this
  exact IsLadder.smul _ this

/-- **`∂¹ⱼ ∈ φ⁻_{−1,0}`.** -/
theorem pchPartialOne_mem (k : Fin m) : pchPartialOne m k ∈ pchAntiMonogenic m (-1) 0 := by
  have h := pchMonogenic_mul_pchAntiMonogenic (pchGenZero_mem k)
    (polynomialDirac_mem_pchAntiMonogenic (m := m))
  rw [zero_add, add_zero, sub_zero] at h
  exact IsReflectedLadder.smul _ (IsReflectedLadder.add h.2 h.1)

/-- **`∂²ⱼ ∈ φ⁺_{−1,−1}`.** -/
theorem pchPartialTwo_mem (k : Fin m) : pchPartialTwo m k ∈ pchMonogenic m (-1) (-1) := by
  have := (pchAntiMonogenic_mul (polynomialDirac_mem_pchAntiMonogenic (m := m))
    (pchGenOne_mem k)).2
  rw [add_zero, sub_zero] at this
  exact IsLadder.smul _ this

/-- **The PCHM-decomposition of `∂ⱼ`**: `∂ⱼ = −½(∂(E⁰ⱼ + E¹ⱼ) + (E⁰ⱼ + E¹ⱼ)∂) = ∂⁰ⱼ + ∂¹ⱼ + ∂²ⱼ`,
`m > 2`. -/
theorem partialPoly_eq (hm : 2 < m) (k : Fin m) :
    partialPoly m k = -(1 / 2 : ℝ) • (polynomialDiracLinearMap * (pchGenZero m k + pchGenOne m k) +
      (pchGenZero m k + pchGenOne m k) * polynomialDiracLinearMap) ∧
    partialPoly m k = pchPartialZero m k + pchPartialOne m k + pchPartialTwo m k := by
  have h1 := partialPoly_eq_dirac k
  rw [(cliffordGenPoly_eq hm k).2] at h1
  refine ⟨h1, ?_⟩
  rw [h1, pchPartialZero, pchPartialOne, pchPartialTwo, mul_add, add_mul]
  module

/-! ## `x` and `xⱼ` -/

/-- **`x = γ + ∂`**, `γ = x − ∂`. -/
theorem polynomialPosition_eq_cliffordHermiteStep_add :
    polynomialPositionLinearMap = cliffordHermiteStep m + (polynomialDiracLinearMap : 𝔼 m) :=
  (sub_add_cancel (polynomialPositionLinearMap : 𝔼 m) polynomialDiracLinearMap).symm

/-- **`xⱼ = −½(xeⱼ + eⱼx)`.** -/
theorem coordPoly_eq_position (k : Fin m) :
    coordPoly m k = -(1 / 2 : ℝ) • (polynomialPositionLinearMap * cliffordGenPoly m k +
      cliffordGenPoly m k * polynomialPositionLinearMap) := by
  rw [← polynomialDiracWeyl_pos, (polynomialDiracWeyl m).pos_mul_G_add_G_mul_pos k, two_mul]
  module

variable (m) in
/-- `−½γE¹ⱼ`. -/
def pchCoordZero (k : Fin m) : 𝔼 m := -(1 / 2 : ℝ) • (cliffordHermiteStep m * pchGenOne m k)

variable (m) in
/-- `−½(γE⁰ⱼ + E⁰ⱼγ)`. -/
def pchCoordOne (k : Fin m) : 𝔼 m :=
  -(1 / 2 : ℝ) • (cliffordHermiteStep m * pchGenZero m k + pchGenZero m k * cliffordHermiteStep m)

variable (m) in
/-- `−½E¹ⱼγ`. -/
def pchCoordTwo (k : Fin m) : 𝔼 m := -(1 / 2 : ℝ) • (pchGenOne m k * cliffordHermiteStep m)

/-- **`−½γE¹ⱼ ∈ φ⁺_{1,1}`.** -/
theorem pchCoordZero_mem (k : Fin m) : pchCoordZero m k ∈ pchMonogenic m 1 1 := by
  have := (pchAntiMonogenic_mul (cliffordHermiteStep_mem_pchAntiMonogenic (m := m))
    (pchGenOne_mem k)).1
  rw [add_zero, zero_sub, neg_neg] at this
  exact IsLadder.smul _ this

/-- **`−½(γE⁰ⱼ + E⁰ⱼγ) ∈ φ⁻_{1,0}`.** -/
theorem pchCoordOne_mem (k : Fin m) : pchCoordOne m k ∈ pchAntiMonogenic m 1 0 := by
  have h := pchMonogenic_mul_pchAntiMonogenic (pchGenZero_mem k)
    (cliffordHermiteStep_mem_pchAntiMonogenic (m := m))
  rw [zero_add, add_zero, sub_zero] at h
  exact IsReflectedLadder.smul _ (IsReflectedLadder.add h.2 h.1)

/-- **`−½E¹ⱼγ ∈ φ⁺_{1,−1}`.** -/
theorem pchCoordTwo_mem (k : Fin m) : pchCoordTwo m k ∈ pchMonogenic m 1 (-1) := by
  have := (pchAntiMonogenic_mul (cliffordHermiteStep_mem_pchAntiMonogenic (m := m))
    (pchGenOne_mem k)).2
  rw [add_zero, sub_zero] at this
  exact IsLadder.smul _ this

/-- **The PCHM-decomposition of `xⱼ`**, from those of `eⱼ` and `x`:
`xⱼ = −½(xeⱼ + eⱼx) = −½γE¹ⱼ − ½(γE⁰ⱼ + E⁰ⱼγ) − ½E¹ⱼγ + ∂⁰ⱼ + ∂¹ⱼ + ∂²ⱼ`, `m > 2`. -/
theorem coordPoly_eq (hm : 2 < m) (k : Fin m) :
    coordPoly m k = pchCoordZero m k + pchCoordOne m k + pchCoordTwo m k +
      (pchPartialZero m k + pchPartialOne m k + pchPartialTwo m k) := by
  rw [coordPoly_eq_position, polynomialPosition_eq_cliffordHermiteStep_add,
    (cliffordGenPoly_eq hm k).2, pchCoordZero, pchCoordOne,
    pchCoordTwo, pchPartialZero, pchPartialOne, pchPartialTwo]
  simp only [mul_add, add_mul]
  module

end CliffordAnalysis
