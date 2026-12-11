/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermiteOrthogonality
public import CliffordAnalysis.Hermitian.HalfSpaceHilbert

/-!
# The Hermitean Clifford–Heaviside functions and the transform `H̃` on `L²(ℝ^{2n}; ℂ_{2n})`

[BDeSDeSS08b, §2]: on the `ℂ_{2n}`-valued functions of `L²(ℝ^{2n})` (`Lp (CliffordCoordVec (n + n)) 2`),
with `U = ∑ₐ uₐ eₐ` and `U| = ∑ⱼ (eⱼ vⱼ − e_{n+j} uⱼ)` in frequency space (`hermU`, `hermUJ`, the
vector `U|` of `jRotVec`), and the Hermitean variable `w = ∑ⱼ 𝔣ⱼ wⱼ`, `wⱼ = uⱼ + i vⱼ`
(`(complexEucGens (n + n)).hvec (zAt U)`):

* `U = w − w†`, `U| = −i(w + w†)` (`hermU_eq`, `hermUJ_eq`), `w² = (w†)² = 0`,
  `w w† + w† w = |U|²` (`hvec_mul_self`, `hvecDagger_mul_self`, `hvec_mul_hvecDagger_add_zAt`);
* `Ψ_h^+ = w†w/|w|²`, `Ψ_h^− = w w†/|w|²` (`psiPlus`, `psiMinus`), with `Ψ_h^± = ½(1 ± iU|U/|U|²)`
  (`psiPlus_eq`, `psiMinus_eq`) and the properties of [BDeSDeSS08b, Lemma 2.2]: `Ψ_h^+ + Ψ_h^− = 1`,
  `(Ψ_h^±)† = Ψ_h^±`, `Ψ_h^+Ψ_h^− = Ψ_h^−Ψ_h^+ = 0`, `(Ψ_h^±)² = Ψ_h^±` (`psi_properties`);
* the Hilbert transforms `H_X`, `H_X|` as the Fourier multipliers with the symbols `iU/|U|`,
  `iU|/|U|` (`hilbertXC`, `hilbertXJC`): two anticommuting self-adjoint involutions
  (`anticommInvolutions_hilbertXC`), so `H̃ = iH_XH_X| = −iH_X|H_X` (`kOp`) and
  `ℙ_h^± = ½(1 ± H̃)` have the properties of `ClassicalAnalysis/Operator/AnticommutingInvolutions.lean`;
  `H̃` has the symbol `iU|U/|U|²` (`hTildeC_eq`) and `ℙ_h^±` the symbols `Ψ_h^±` (`pPlus_hTildeC_eq`,
  `pMinus_hTildeC_eq`);
* the `ℂ_{2n}`-valued inner product `⟨f, g⟩ = ∫ f†g` is preserved by `H̃`
  (`integral_cliffordPairingC_hTildeC`) and `ℙ_h^±` are self-adjoint for it
  (`integral_cliffordPairingC_pPlus`, `integral_cliffordPairingC_pMinus`);
* a Schwartz function whose spectrum is killed by `Ψ_h^+` (`Ψ_h^−`) is killed by `ℙ_h^+` (`ℙ_h^−`)
  (`pPlus_hTildeC_toLp_eq_zero`, `pMinus_hTildeC_toLp_eq_zero`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory TensorProduct ClassicalAnalysis ClassicalAnalysis.AnticommInvolutions FourierTransform
open scoped ComplexInnerProductSpace SchwartzMap

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)
local notation "𝒜" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)
local notation "L2" => Lp (CliffordCoordVec (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))

/-! ## The algebra of the Hermitean variables -/

/-- `∑ⱼ |zⱼ(ξ)|² = |ξ|²`. -/
theorem sum_zAt_mul_conj (ξ : 𝔼) : ∑ j, zAt ξ j * starRingEnd ℂ (zAt ξ j) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add]
  simp only [Real.norm_eq_abs, sq_abs]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [zAt, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring_nf
  rw [Complex.I_sq]
  ring

namespace HermHeaviside

variable {R : Type*} [Ring R] [Algebra ℂ R] (S : CliffordGens R (n + n))

theorem hvec_mul_self (z : Fin n → ℂ) : S.hvec z * S.hvec z = 0 :=
  (S.mul_hvec z z z).1.2.2

private theorem hvecDagger_mul_self (z : Fin n → ℂ) : S.hvecDagger z * S.hvecDagger z = 0 :=
  (S.mul_hvec z z z).2.1.2.2

private theorem hvec_mul_hvecDagger_add (z : Fin n → ℂ) :
    S.hvec z * S.hvecDagger z + S.hvecDagger z * S.hvec z =
      (∑ j, z j * starRingEnd ℂ (z j)) • (1 : R) :=
  (S.mul_hvec z z z).2.2.2.2

/-- `∑ₐ uₐ eₐ = w − w†`, `wⱼ = u_j + i u_{n+j}`. -/
private theorem vecG_ofReal_eq (ξ : 𝔼) :
    S.vecG (fun a => (ξ a : ℂ)) = S.hvec (zAt ξ) - S.hvecDagger (zAt ξ) := by
  rw [CliffordGens.vecG, Fin.sum_univ_add, CliffordGens.hvec, CliffordGens.hvecDagger,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.G_castAdd_eq, S.G_natAdd_eq]
  simp only [zAt, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, smul_sub, smul_add, smul_smul,
    add_smul]
  module

/-- `∑ⱼ (eⱼ u_{n+j} − e_{n+j} uⱼ) = −i(w + w†)`. -/
private theorem vecG_jRotVec_eq (ξ : 𝔼) :
    S.vecG (fun a => (jRotVec ξ a : ℂ)) = (-Complex.I) • (S.hvec (zAt ξ) + S.hvecDagger (zAt ξ)) := by
  rw [CliffordGens.vecG, Fin.sum_univ_add, CliffordGens.hvec, CliffordGens.hvecDagger,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [S.G_castAdd_eq, S.G_natAdd_eq]
  simp only [jRotVec, PiLp.toLp_apply, Fin.addCases_left, Fin.addCases_right, zAt, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg, smul_sub, smul_add, smul_smul, add_smul,
    neg_smul, smul_neg, neg_mul]
  ring_nf
  rw [Complex.I_sq]
  module

/-- `iU|U = w†w − w w†`. -/
private theorem I_smul_vecG_mul_vecG (ξ : 𝔼) :
    Complex.I • (S.vecG (fun a => (jRotVec ξ a : ℂ)) * S.vecG (fun a => (ξ a : ℂ))) =
      S.hvecDagger (zAt ξ) * S.hvec (zAt ξ) - S.hvec (zAt ξ) * S.hvecDagger (zAt ξ) := by
  rw [vecG_ofReal_eq S ξ, vecG_jRotVec_eq S ξ, smul_mul_assoc, smul_smul]
  simp only [add_mul, mul_sub, hvec_mul_self, hvecDagger_mul_self]
  rw [show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul]
  abel

private theorem vecG_mul_vecG_jRotVec (ξ : 𝔼) :
    S.vecG (fun a => (ξ a : ℂ)) * S.vecG (fun a => (jRotVec ξ a : ℂ)) =
      -(S.vecG (fun a => (jRotVec ξ a : ℂ)) * S.vecG (fun a => (ξ a : ℂ))) := by
  rw [vecG_ofReal_eq S ξ, vecG_jRotVec_eq S ξ]
  simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_add, add_mul, mul_sub, hvec_mul_self,
    hvecDagger_mul_self]
  module

/-- `Ψ⁺ = w†w/|U|²`. -/
def psiP (ξ : 𝔼) : R := (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) • (S.hvecDagger (zAt ξ) * S.hvec (zAt ξ))

/-- `Ψ⁻ = w w†/|U|²`. -/
def psiM (ξ : 𝔼) : R := (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) • (S.hvec (zAt ξ) * S.hvecDagger (zAt ξ))

variable {S} in
private theorem hvec_sum_eq {ξ : 𝔼} :
    S.hvec (zAt ξ) * S.hvecDagger (zAt ξ) + S.hvecDagger (zAt ξ) * S.hvec (zAt ξ) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : R) := by
  rw [hvec_mul_hvecDagger_add, sum_zAt_mul_conj]

private theorem psiP_add_psiM {ξ : 𝔼} (hξ : ξ ≠ 0) : psiP S ξ + psiM S ξ = 1 := by
  have h0 : (‖ξ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  rw [psiP, psiM, ← smul_add, add_comm (S.hvecDagger _ * _), hvec_sum_eq, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ h0, Complex.ofReal_one, one_smul]

private theorem psiP_mul_psiM (ξ : 𝔼) : psiP S ξ * psiM S ξ = 0 := by
  rw [psiP, psiM, smul_mul_smul_comm, mul_assoc, ← mul_assoc (S.hvec _) (S.hvec _), hvec_mul_self,
    zero_mul, mul_zero, smul_zero]

private theorem psiM_mul_psiP (ξ : 𝔼) : psiM S ξ * psiP S ξ = 0 := by
  rw [psiP, psiM, smul_mul_smul_comm, mul_assoc, ← mul_assoc (S.hvecDagger _) (S.hvecDagger _),
    hvecDagger_mul_self, zero_mul, mul_zero, smul_zero]

private theorem psiP_mul_self {ξ : 𝔼} (hξ : ξ ≠ 0) : psiP S ξ * psiP S ξ = psiP S ξ := by
  have h := congrArg (fun x => psiP S ξ * x) (psiP_add_psiM S hξ)
  simp only [mul_add, psiP_mul_psiM, add_zero, mul_one] at h
  exact h

private theorem psiM_mul_self {ξ : 𝔼} (hξ : ξ ≠ 0) : psiM S ξ * psiM S ξ = psiM S ξ := by
  have h := congrArg (fun x => psiM S ξ * x) (psiP_add_psiM S hξ)
  simp only [mul_add, psiM_mul_psiP, zero_add, mul_one] at h
  exact h

/-- `Ψ^± = ½(1 ± iU|U/|U|²)`. -/
theorem psiP_eq {ξ : 𝔼} (hξ : ξ ≠ 0) :
    psiP S ξ = (1 / 2 : ℂ) • (1 + (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) •
      (Complex.I • (S.vecG (fun a => (jRotVec ξ a : ℂ)) * S.vecG (fun a => (ξ a : ℂ))))) := by
  have h := psiP_add_psiM S hξ
  simp only [psiP, psiM] at h ⊢
  rw [I_smul_vecG_mul_vecG, ← h]
  module

theorem psiM_eq {ξ : 𝔼} (hξ : ξ ≠ 0) :
    psiM S ξ = (1 / 2 : ℂ) • (1 - (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) •
      (Complex.I • (S.vecG (fun a => (jRotVec ξ a : ℂ)) * S.vecG (fun a => (ξ a : ℂ))))) := by
  have h := psiP_add_psiM S hξ
  simp only [psiP, psiM] at h ⊢
  rw [I_smul_vecG_mul_vecG, ← h]
  module

theorem psiP_mul_hvec (ξ : 𝔼) : psiP S ξ * S.hvec (zAt ξ) = 0 := by
  rw [psiP, smul_mul_assoc, mul_assoc, hvec_mul_self, mul_zero, smul_zero]

theorem psiM_mul_hvecDagger (ξ : 𝔼) : psiM S ξ * S.hvecDagger (zAt ξ) = 0 := by
  rw [psiM, smul_mul_assoc, mul_assoc, hvecDagger_mul_self, mul_zero, smul_zero]

theorem psiM_mul_hvecDagger_mul_hvec (ξ : 𝔼) :
    psiM S ξ * (S.hvecDagger (zAt ξ) * S.hvec (zAt ξ)) = 0 := by
  rw [← mul_assoc, psiM_mul_hvecDagger, zero_mul]

theorem psiP_mul_hvec_mul_hvecDagger (ξ : 𝔼) :
    psiP S ξ * (S.hvec (zAt ξ) * S.hvecDagger (zAt ξ)) = 0 := by
  rw [← mul_assoc, psiP_mul_hvec, zero_mul]

theorem hvec_zAt_smul (c : ℝ) (ξ : 𝔼) : S.hvec (zAt (c • ξ)) = (c : ℂ) • S.hvec (zAt ξ) := by
  simp only [CliffordGens.hvec, Finset.smul_sum, smul_smul, zAt, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem hvecDagger_zAt_smul (c : ℝ) (ξ : 𝔼) :
    S.hvecDagger (zAt (c • ξ)) = (c : ℂ) • S.hvecDagger (zAt ξ) := by
  simp only [CliffordGens.hvecDagger, Finset.smul_sum, smul_smul, zAt, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, map_add, map_mul, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

end HermHeaviside

open HermHeaviside

/-- **`w w† + w† w = |U|²`**. -/
theorem hvec_mul_hvecDagger_add_zAt (ξ : 𝔼) :
    (𝔈).hvec (zAt ξ) * (𝔈).hvecDagger (zAt ξ) + (𝔈).hvecDagger (zAt ξ) * (𝔈).hvec (zAt ξ) =
      ((‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : 𝒜) := by
  rw [hvec_mul_hvecDagger_add, sum_zAt_mul_conj]

/-- The vector `U = ∑ₐ uₐ eₐ` of `ℂ_{2n}`. -/
def hermU (ξ : 𝔼) : 𝒜 := (𝔈).vecG fun a => (ξ a : ℂ)

/-- The vector `U| = ∑ⱼ (eⱼ vⱼ − e_{n+j} uⱼ)` of `ℂ_{2n}`. -/
def hermUJ (ξ : 𝔼) : 𝒜 := (𝔈).vecG fun a => (jRotVec ξ a : ℂ)

/-- **`U = w − w†`**. -/
theorem hermU_eq (ξ : 𝔼) : hermU ξ = (𝔈).hvec (zAt ξ) - (𝔈).hvecDagger (zAt ξ) :=
  vecG_ofReal_eq _ ξ

/-- **`U| = −i(w + w†)`**. -/
theorem hermUJ_eq (ξ : 𝔼) : hermUJ ξ = (-Complex.I) • ((𝔈).hvec (zAt ξ) + (𝔈).hvecDagger (zAt ξ)) :=
  vecG_jRotVec_eq _ ξ

/-! ## `ℂ_m` acting on `ℂ^{2^m}` as operators -/

section Operators

variable {m : ℕ}

/-- **`coordOf λ† = (coordOf λ)†`**. -/
private theorem coordOf_complexCliffordConj (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    coordOf (complexCliffordConj m lam) = cliffordDagger m (coordOf lam) := by
  induction lam using TensorProduct.inductionOn with
  | tmul c b =>
    rw [complexCliffordConj_tmul, coordOf_tmul, coordOf_tmul, cliffordDagger_smul, cliffordDagger_cliffordC]
  | add u v hu hv =>
    rw [map_add, show coordOf (complexCliffordConj m u + complexCliffordConj m v) =
      coordOfLinear (complexCliffordConj m u + complexCliffordConj m v) from rfl, map_add,
      show coordOf (u + v) = coordOfLinear (u + v) from rfl, map_add, map_add]
    exact congrArg₂ (· + ·) hu hv

/-- **`⟪λx, y⟫ = ⟪x, λ†y⟫`** in `ℂ^{2^m}`. -/
private theorem inner_cliffordMulCC (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (x y : CliffordCoordVec m) :
    ⟪cliffordMulCC lam x, y⟫ = ⟪x, cliffordMulCC (complexCliffordConj m lam) y⟫ := by
  induction lam using TensorProduct.inductionOn with
  | tmul c b =>
    rw [cliffordMulCC_tmul, complexCliffordConj_tmul, cliffordMulCC_tmul, inner_smul_left,
      inner_smul_right, inner_cliffordMulC]
  | add u v hu hv =>
    rw [map_add, LinearMap.add_apply, inner_add_left, hu, hv, map_add, map_add, LinearMap.add_apply,
      inner_add_right]

/-- Left multiplication by `λ ∈ ℂ_m` as a continuous linear map of `ℂ^{2^m}`. -/
def symL (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : CliffordCoordVec m →L[ℂ] CliffordCoordVec m :=
  LinearMap.toContinuousLinearMap (cliffordMulCC lam)

theorem symL_apply (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (v : CliffordCoordVec m) :
    symL lam v = cliffordMulCC lam v := rfl

private theorem symL_mul (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : symL (a * b) = symL a * symL b :=
  ContinuousLinearMap.ext fun v => by rw [symL_apply, map_mul]; rfl

private theorem symL_add (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : symL (a + b) = symL a + symL b :=
  ContinuousLinearMap.ext fun v => by rw [symL_apply, map_add]; rfl

private theorem symL_sub (a b : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : symL (a - b) = symL a - symL b :=
  ContinuousLinearMap.ext fun v => by rw [symL_apply, map_sub]; rfl

private theorem symL_smul (c : ℂ) (a : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : symL (c • a) = c • symL a :=
  ContinuousLinearMap.ext fun v => by rw [symL_apply, map_smul]; rfl

private theorem symL_one : symL (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) = 1 :=
  ContinuousLinearMap.ext fun v => by rw [symL_apply, map_one]; rfl

private theorem symL_zero : symL (0 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) = 0 :=
  ContinuousLinearMap.ext fun v => by rw [symL_apply, map_zero]; rfl

private theorem symL_sum {ι : Type*} (s : Finset ι) (a : ι → ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    symL (∑ i ∈ s, a i) = ∑ i ∈ s, symL (a i) :=
  ContinuousLinearMap.ext fun v => by
    simp only [symL_apply, map_sum, LinearMap.sum_apply, FunLike.coe_sum, Finset.sum_apply]

/-- **The adjoint of `λ·` is `λ†·`**. -/
private theorem adjoint_symL (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    ContinuousLinearMap.adjoint (symL lam) = symL (complexCliffordConj m lam) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun x y => ?_).symm
  rw [symL_apply, symL_apply, inner_cliffordMulCC, complexCliffordConj_complexCliffordConj]

/-- Left multiplications commute with right multiplications. -/
theorem symL_cliffordMulRightCC (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (μ v : CliffordCoordVec m) :
    symL lam (cliffordMulRightCC μ v) = cliffordMulRightCC μ (symL lam v) := by
  induction lam using TensorProduct.inductionOn with
  | tmul c b =>
    rw [symL_apply, symL_apply, cliffordMulCC_tmul, cliffordMulCC_tmul, map_smul]
    congr 1
    exact DFunLike.congr_fun (cliffordMulC_comm_cliffordMulRightCC b μ) v
  | add u v' hu hv => rw [symL_add, add_apply, hu, hv,
      add_apply, map_add]

end Operators

/-! ## The Hermitean Clifford–Heaviside functions of `ℂ_{2n}` -/

/-- **`Ψ_h^+ = w†w/|w|²`** [BDeSDeSS08b, §5]. -/
def psiPlus (ξ : 𝔼) : 𝒜 := psiP 𝔈 ξ

/-- **`Ψ_h^− = w w†/|w|²`**. -/
def psiMinus (ξ : 𝔼) : 𝒜 := psiM 𝔈 ξ

private theorem complexCliffordConj_hvec (z : Fin n → ℂ) :
    complexCliffordConj (n + n) ((𝔈).hvec z) = (𝔈).hvecDagger z := by
  apply coordOf_injective
  rw [coordOf_complexCliffordConj, cliffordDagger_coordOf_hvec]

private theorem complexCliffordConj_hvecDagger (z : Fin n → ℂ) :
    complexCliffordConj (n + n) ((𝔈).hvecDagger z) = (𝔈).hvec z := by
  rw [← complexCliffordConj_hvec, complexCliffordConj_complexCliffordConj]

private theorem complexCliffordConj_psiPlus (ξ : 𝔼) : complexCliffordConj (n + n) (psiPlus ξ) = psiPlus ξ := by
  rw [psiPlus, psiP, complexCliffordConj_complex_smul, complexCliffordConj_mul, complexCliffordConj_hvec,
    complexCliffordConj_hvecDagger, Complex.conj_ofReal]

private theorem complexCliffordConj_psiMinus (ξ : 𝔼) :
    complexCliffordConj (n + n) (psiMinus ξ) = psiMinus ξ := by
  rw [psiMinus, psiM, complexCliffordConj_complex_smul, complexCliffordConj_mul, complexCliffordConj_hvec,
    complexCliffordConj_hvecDagger, Complex.conj_ofReal]

/-- **[BDeSDeSS08b, Lemma 2.2]**: `Ψ_h^+ + Ψ_h^− = 1`, `(Ψ_h^±)† = Ψ_h^±`, `Ψ_h^+Ψ_h^− = Ψ_h^−Ψ_h^+ = 0`,
`(Ψ_h^±)² = Ψ_h^±`, off the origin. -/
theorem psi_properties {ξ : 𝔼} (hξ : ξ ≠ 0) :
    psiPlus ξ + psiMinus ξ = 1 ∧
      (complexCliffordConj (n + n) (psiPlus ξ) = psiPlus ξ ∧
        complexCliffordConj (n + n) (psiMinus ξ) = psiMinus ξ) ∧
      (psiPlus ξ * psiMinus ξ = 0 ∧ psiMinus ξ * psiPlus ξ = 0) ∧
      (psiPlus ξ * psiPlus ξ = psiPlus ξ ∧ psiMinus ξ * psiMinus ξ = psiMinus ξ) :=
  ⟨psiP_add_psiM _ hξ, ⟨complexCliffordConj_psiPlus ξ, complexCliffordConj_psiMinus ξ⟩,
    ⟨psiP_mul_psiM _ ξ, psiM_mul_psiP _ ξ⟩, ⟨psiP_mul_self _ hξ, psiM_mul_self _ hξ⟩⟩

/-! ## The Hilbert transforms `H_X`, `H_X|` and `H̃` on `L²(ℝ^{2n}; ℂ_{2n})` -/

private theorem complexCliffordConj_vecG_ofReal {m : ℕ} (u : Fin m → ℝ) :
    complexCliffordConj m ((complexEucGens m).vecG fun a => (u a : ℂ)) =
      -((complexEucGens m).vecG fun a => (u a : ℂ)) := by
  simp only [CliffordGens.vecG, map_sum, complexCliffordConj_complex_smul, Complex.conj_ofReal, ← Finset.sum_neg_distrib,
    ← smul_neg]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (complexEucGens m).G a = (1 : ℂ) ⊗ₜ euclideanCliffordGenerator a from rfl,
    complexCliffordConj_one_tmul_generator]

/-- The symbol `iU/|U|` of `H_X`. -/
def hilbertXSymbolC (ξ : 𝔼) : V →L[ℂ] V := symL ((Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) • hermU ξ)

/-- The symbol `iU|/|U|` of `H_X|`. -/
def hilbertXJSymbolC (ξ : 𝔼) : V →L[ℂ] V := symL ((Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) • hermUJ ξ)

private theorem symbol_eq_sum (v : 𝔼) (ξ : 𝔼) :
    symL ((Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) • (𝔈).vecG (fun a => (v a : ℂ))) =
      ∑ a, (Complex.I * ((v a * ‖ξ‖⁻¹ : ℝ) : ℂ)) • symL ((𝔈).G a) := by
  rw [CliffordGens.vecG, Finset.smul_sum, symL_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [smul_smul, symL_smul]
  congr 1
  push_cast
  ring

private theorem isL2Symbol_of_coord {v : 𝔼 → 𝔼} (hv : ∀ a, Continuous fun ξ => v ξ a)
    (hb : ∀ ξ, ‖v ξ‖ ≤ ‖ξ‖) :
    IsL2Symbol (fun ξ : 𝔼 => symL ((Complex.I * ((‖ξ‖⁻¹ : ℝ) : ℂ)) • (𝔈).vecG (fun a => (v ξ a : ℂ)))) := by
  simp_rw [symbol_eq_sum]
  refine IsL2Symbol.sum _ fun a _ => IsL2Symbol.smul_const ?_ (C := 1) (fun ξ => ?_) _
  · exact (measurable_const.mul (Complex.measurable_ofReal.comp
      ((hv a).measurable.mul measurable_norm.inv))).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · rw [← div_eq_mul_inv, div_le_one (norm_pos_iff.2 hξ)]
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (v ξ) a).trans (hb ξ)
      
private theorem continuous_jRotVec_apply (a : Fin (n + n)) : Continuous fun ξ : 𝔼 => jRotVec ξ a := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
    simp only [jRotVec, PiLp.toLp_apply, Fin.addCases_left, Fin.addCases_right] <;> fun_prop

private theorem isL2Symbol_hilbertXSymbolC : IsL2Symbol (hilbertXSymbolC (n := n)) :=
  isL2Symbol_of_coord (v := id) (fun a => by fun_prop) (fun _ => le_rfl)

private theorem isL2Symbol_hilbertXJSymbolC : IsL2Symbol (hilbertXJSymbolC (n := n)) :=
  isL2Symbol_of_coord (v := jRotVec) continuous_jRotVec_apply (fun ξ => (norm_jRotVec ξ).le)

variable (n) in
/-- **The Hilbert transform `H_X`** on `L²(ℝ^{2n}; ℂ_{2n})`, the Fourier multiplier `iU/|U|`. -/
def hilbertXC : L2 →L[ℂ] L2 := opFourierMultiplierL2 (hilbertXSymbolC (n := n))

variable (n) in
/-- **The Hilbert transform `H_X|`** on `L²(ℝ^{2n}; ℂ_{2n})`, the Fourier multiplier `iU|/|U|`. -/
def hilbertXJC : L2 →L[ℂ] L2 := opFourierMultiplierL2 (hilbertXJSymbolC (n := n))

private theorem smul_mul_smul_self_of_sq {x : 𝒜} {r : ℝ} (hr : r ≠ 0) (hx : x * x = -(((r ^ 2 : ℝ) : ℂ) • (1 : 𝒜))) :
    ((Complex.I * ((r⁻¹ : ℝ) : ℂ)) • x) * ((Complex.I * ((r⁻¹ : ℝ) : ℂ)) • x) = 1 := by
  rw [smul_mul_smul_comm, hx, smul_neg, smul_smul, ← neg_smul]
  convert one_smul ℂ (1 : 𝒜) using 2
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem hermU_mul_self (ξ : 𝔼) : hermU ξ * hermU ξ = -(((‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : 𝒜)) := by
  rw [← hvec_mul_hvecDagger_add_zAt, hermU_eq]
  simp only [sub_mul, mul_sub, hvec_mul_self, hvecDagger_mul_self]
  abel

private theorem hermUJ_mul_self (ξ : 𝔼) : hermUJ ξ * hermUJ ξ = -(((‖ξ‖ ^ 2 : ℝ) : ℂ) • (1 : 𝒜)) := by
  rw [← hvec_mul_hvecDagger_add_zAt, hermUJ_eq, smul_mul_smul_comm]
  simp only [add_mul, mul_add, hvec_mul_self, hvecDagger_mul_self, zero_add, add_zero]
  rw [show -Complex.I * -Complex.I = -1 by rw [neg_mul_neg, Complex.I_mul_I], neg_one_smul,
    add_comm ((𝔈).hvecDagger _ * _)]

/-- **`X` and `X|` are orthogonal**: `U U| = −U| U`. -/
private theorem hermU_mul_hermUJ (ξ : 𝔼) : hermU ξ * hermUJ ξ = -(hermUJ ξ * hermU ξ) :=
  vecG_mul_vecG_jRotVec _ ξ

private theorem complexCliffordConj_symbol (x : 𝒜) (hx : complexCliffordConj (n + n) x = -x) (r : ℝ) :
    complexCliffordConj (n + n) ((Complex.I * ((r : ℝ) : ℂ)) • x) = (Complex.I * ((r : ℝ) : ℂ)) • x := by
  rw [complexCliffordConj_complex_smul, hx, map_mul, Complex.conj_I, Complex.conj_ofReal, smul_neg, ← neg_smul,
    neg_mul, neg_neg]

private theorem adjoint_hilbertXSymbolC (ξ : 𝔼) :
    ContinuousLinearMap.adjoint (hilbertXSymbolC ξ) = hilbertXSymbolC ξ := by
  rw [hilbertXSymbolC, adjoint_symL, complexCliffordConj_symbol (hermU ξ) (complexCliffordConj_vecG_ofReal _)]

private theorem adjoint_hilbertXJSymbolC (ξ : 𝔼) :
    ContinuousLinearMap.adjoint (hilbertXJSymbolC ξ) = hilbertXJSymbolC ξ := by
  rw [hilbertXJSymbolC, adjoint_symL,
    complexCliffordConj_symbol (hermUJ ξ) (complexCliffordConj_vecG_ofReal _)]

/-- **`H_X`, `H_X|` are anticommuting self-adjoint involutions** [BDeSDeSS08b, §2]: `H_X H_X| = −H_X| H_X`
from `U U| = −U| U`. -/
theorem anticommInvolutions_hilbertXC (hn : 0 < n) : AnticommInvolutions (hilbertXC n) (hilbertXJC n) where
  U_U f := by
    rw [hilbertXC, opFourierMultiplierL2_comp isL2Symbol_hilbertXSymbolC isL2Symbol_hilbertXSymbolC]
    refine opFourierMultiplierL2_one_of_ae (isL2Symbol_hilbertXSymbolC.mul isL2Symbol_hilbertXSymbolC) ?_ f
    filter_upwards [ae_ne_zero (m := n + n) (by omega)] with ξ hξ
    rw [hilbertXSymbolC, ← symL_mul, smul_mul_smul_self_of_sq (norm_ne_zero_iff.2 hξ) (hermU_mul_self ξ),
      symL_one]
  V_V f := by
    rw [hilbertXJC, opFourierMultiplierL2_comp isL2Symbol_hilbertXJSymbolC isL2Symbol_hilbertXJSymbolC]
    refine opFourierMultiplierL2_one_of_ae (isL2Symbol_hilbertXJSymbolC.mul isL2Symbol_hilbertXJSymbolC) ?_ f
    filter_upwards [ae_ne_zero (m := n + n) (by omega)] with ξ hξ
    rw [hilbertXJSymbolC, ← symL_mul, smul_mul_smul_self_of_sq (norm_ne_zero_iff.2 hξ) (hermUJ_mul_self ξ),
      symL_one]
  U_V f := by
    rw [hilbertXC, hilbertXJC, opFourierMultiplierL2_comp isL2Symbol_hilbertXSymbolC isL2Symbol_hilbertXJSymbolC,
      opFourierMultiplierL2_comp isL2Symbol_hilbertXJSymbolC isL2Symbol_hilbertXSymbolC,
      ← neg_one_smul ℂ (opFourierMultiplierL2 _ f),
      ← opFourierMultiplierL2_smul _ (isL2Symbol_hilbertXJSymbolC.mul isL2Symbol_hilbertXSymbolC)]
    refine congrArg (fun σ => opFourierMultiplierL2 σ f) (funext fun ξ => ?_)
    rw [hilbertXSymbolC, hilbertXJSymbolC, ← symL_mul, ← symL_mul, ← symL_smul, smul_mul_smul_comm,
      smul_mul_smul_comm, hermU_mul_hermUJ, smul_neg, neg_one_smul]
  inner_U f g := by
    rw [hilbertXC, inner_opFourierMultiplierL2 isL2Symbol_hilbertXSymbolC]
    simp_rw [adjoint_hilbertXSymbolC]
  inner_V f g := by
    rw [hilbertXJC, inner_opFourierMultiplierL2 isL2Symbol_hilbertXJSymbolC]
    simp_rw [adjoint_hilbertXJSymbolC]

variable (n) in
/-- **The new Hilbert transform `H̃ = iH_X H_X| = −iH_X| H_X`** on `L²(ℝ^{2n}; ℂ_{2n})`. -/
def hTildeC : L2 →L[ℂ] L2 := kOp (hilbertXC n) (hilbertXJC n)

/-- The symbol `iU|U/|U|²` of `H̃`. -/
def hTildeSymbolC (ξ : 𝔼) : V →L[ℂ] V :=
  symL ((Complex.I * (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) • (hermUJ ξ * hermU ξ))

theorem hTildeSymbolC_eq (ξ : 𝔼) :
    Complex.I • (hilbertXSymbolC ξ * hilbertXJSymbolC ξ) = hTildeSymbolC ξ := by
  rw [hilbertXSymbolC, hilbertXJSymbolC, hTildeSymbolC, ← symL_mul, ← symL_smul, smul_mul_smul_comm,
    hermU_mul_hermUJ, smul_neg, smul_neg, smul_smul, ← neg_smul]
  congr 2
  push_cast
  rw [← inv_pow]
  linear_combination (-Complex.I * ((‖ξ‖ : ℂ)⁻¹) ^ 2) * Complex.I_sq

private theorem isL2Symbol_hTildeSymbolC : IsL2Symbol (hTildeSymbolC (n := n)) := by
  have h := (isL2Symbol_hilbertXSymbolC (n := n)).mul isL2Symbol_hilbertXJSymbolC |>.const_smul Complex.I
  simp_rw [hTildeSymbolC_eq] at h
  exact h

/-- **The Fourier spectrum of `H̃`**: `𝓕[H̃ f] = i U|U/|U|² 𝓕[f]`. -/
theorem hTildeC_eq (f : L2) : hTildeC n f = opFourierMultiplierL2 hTildeSymbolC f := by
  rw [hTildeC, kOp_apply, hilbertXC, hilbertXJC,
    opFourierMultiplierL2_comp isL2Symbol_hilbertXSymbolC isL2Symbol_hilbertXJSymbolC,
    ← opFourierMultiplierL2_smul _ (isL2Symbol_hilbertXSymbolC.mul isL2Symbol_hilbertXJSymbolC)]
  simp_rw [hTildeSymbolC_eq]

/-- `½(1 ± iU|U/|U|²) = Ψ_h^±` off the origin. -/
private theorem symL_psiPlus {ξ : 𝔼} (hξ : ξ ≠ 0) :
    symL (psiPlus ξ) = (1 / 2 : ℂ) • (1 + hTildeSymbolC ξ) := by
  rw [psiPlus, psiP_eq _ hξ, symL_smul, symL_add, symL_one, hTildeSymbolC, smul_smul, mul_comm]
  rfl

private theorem symL_psiMinus {ξ : 𝔼} (hξ : ξ ≠ 0) :
    symL (psiMinus ξ) = (1 / 2 : ℂ) • (1 - hTildeSymbolC ξ) := by
  rw [psiMinus, psiM_eq _ hξ, symL_smul, symL_sub, symL_one, hTildeSymbolC, smul_smul, mul_comm]
  rfl

private theorem pPlus_hTildeC_eq_multiplier (f : L2) :
    pPlus (hTildeC n) f = opFourierMultiplierL2 (fun ξ => (1 / 2 : ℂ) • (1 + hTildeSymbolC ξ)) f := by
  rw [opFourierMultiplierL2_smul _ ((IsL2Symbol.const 1).add isL2Symbol_hTildeSymbolC),
    opFourierMultiplierL2_add (IsL2Symbol.const 1) isL2Symbol_hTildeSymbolC, opFourierMultiplierL2_const,
    ptwL2_one, ← hTildeC_eq, pPlus_apply]

private theorem opFourierMultiplierL2_sub' {σ τ : 𝔼 → V →L[ℂ] V} (hσ : IsL2Symbol σ) (hτ : IsL2Symbol τ) (g : L2) :
    opFourierMultiplierL2 (fun ξ => σ ξ - τ ξ) g = opFourierMultiplierL2 σ g - opFourierMultiplierL2 τ g := by
  have h := opFourierMultiplierL2_add (hσ.sub hτ) hτ g
  simp only [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

private theorem pMinus_hTildeC_eq_multiplier (f : L2) :
    pMinus (hTildeC n) f = opFourierMultiplierL2 (fun ξ => (1 / 2 : ℂ) • (1 - hTildeSymbolC ξ)) f := by
  have hs : (fun ξ : 𝔼 => (1 / 2 : ℂ) • (1 - hTildeSymbolC ξ)) =
      fun ξ => 1 - (1 / 2 : ℂ) • (1 + hTildeSymbolC ξ) := funext fun ξ => by module
  rw [hs, opFourierMultiplierL2_sub' (IsL2Symbol.const 1)
      (((IsL2Symbol.const 1).add isL2Symbol_hTildeSymbolC).const_smul _), ← pPlus_hTildeC_eq_multiplier,
    opFourierMultiplierL2_const, ptwL2_one, pMinus_apply, pPlus_apply]
  module

private theorem isL2Symbol_psiPlusMul : IsL2Symbol (fun ξ : 𝔼 => (1 / 2 : ℂ) • (1 + hTildeSymbolC (n := n) ξ)) :=
  ((IsL2Symbol.const 1).add isL2Symbol_hTildeSymbolC).const_smul _

private theorem isL2Symbol_psiMinusMul : IsL2Symbol (fun ξ : 𝔼 => (1 / 2 : ℂ) • (1 - hTildeSymbolC (n := n) ξ)) :=
  ((IsL2Symbol.const 1).sub isL2Symbol_hTildeSymbolC).const_smul _

/-- **The decomposition in frequency space**: `𝓕[ℙ_h^+ g] = Ψ_h^+ 𝓕[g]`. -/
theorem fourier_pPlus_hTildeC (hn : 0 < n) (g : L2) :
    ((𝓕 (pPlus (hTildeC n) g) : L2) : 𝔼 → V) =ᵐ[volume] fun ξ => symL (psiPlus ξ) ((𝓕 g : L2) ξ) := by
  rw [pPlus_hTildeC_eq_multiplier, fourier_opFourierMultiplierL2]
  filter_upwards [coeFn_opSymbolMulL2 isL2Symbol_psiPlusMul (𝓕 g), ae_ne_zero (m := n + n) (by omega)]
    with ξ h hξ
  rw [h, symL_psiPlus hξ]

/-- `𝓕[ℙ_h^− g] = Ψ_h^− 𝓕[g]`. -/
theorem fourier_pMinus_hTildeC (hn : 0 < n) (g : L2) :
    ((𝓕 (pMinus (hTildeC n) g) : L2) : 𝔼 → V) =ᵐ[volume] fun ξ => symL (psiMinus ξ) ((𝓕 g : L2) ξ) := by
  rw [pMinus_hTildeC_eq_multiplier, fourier_opFourierMultiplierL2]
  filter_upwards [coeFn_opSymbolMulL2 isL2Symbol_psiMinusMul (𝓕 g), ae_ne_zero (m := n + n) (by omega)]
    with ξ h hξ
  rw [h, symL_psiMinus hξ]

private theorem eq_zero_of_fourier_ae_eq_zero {g : L2} (h : ((𝓕 g : L2) : 𝔼 → V) =ᵐ[volume] 0) : g = 0 := by
  have h0 : 𝓕 g = 0 := by
    refine Lp.ext ?_
    filter_upwards [h, Lp.coeFn_zero V 2 (volume : Measure 𝔼)] with ξ h1 h2
    rw [h1, h2]
  have := congrArg (fun u : L2 => 𝓕⁻ u) h0
  simpa [fourierInv_fourier_eq] using this

/-- **A Schwartz signal whose spectrum `Ψ_h^+` kills is in `ℋ⁻`**: `ℙ_h^+ u = 0`. -/
theorem pPlus_hTildeC_toLp_eq_zero (hn : 0 < n) {u : 𝓢(𝔼, V)}
    (hu : ∀ ξ : 𝔼, ξ ≠ 0 → symL (psiPlus ξ) (𝓕 u ξ) = 0) : pPlus (hTildeC n) (u.toLp 2) = 0 := by
  have h3 : ((𝓕 (u.toLp 2) : L2) : 𝔼 → V) =ᵐ[volume] ⇑(𝓕 u : 𝓢(𝔼, V)) := by
    rw [SchwartzMap.toLp_fourier_eq]; exact (𝓕 u).coeFn_toLp 2 _
  refine eq_zero_of_fourier_ae_eq_zero ?_
  filter_upwards [fourier_pPlus_hTildeC hn (u.toLp 2), ae_ne_zero (m := n + n) (by omega), h3]
    with ξ h1 hξ h2
  rw [h1, h2, hu ξ hξ, Pi.zero_apply]

/-- **A Schwartz signal whose spectrum `Ψ_h^−` kills is in `ℋ⁺`**: `ℙ_h^− u = 0`. -/
theorem pMinus_hTildeC_toLp_eq_zero (hn : 0 < n) {u : 𝓢(𝔼, V)}
    (hu : ∀ ξ : 𝔼, ξ ≠ 0 → symL (psiMinus ξ) (𝓕 u ξ) = 0) : pMinus (hTildeC n) (u.toLp 2) = 0 := by
  have h3 : ((𝓕 (u.toLp 2) : L2) : 𝔼 → V) =ᵐ[volume] ⇑(𝓕 u : 𝓢(𝔼, V)) := by
    rw [SchwartzMap.toLp_fourier_eq]; exact (𝓕 u).coeFn_toLp 2 _
  refine eq_zero_of_fourier_ae_eq_zero ?_
  filter_upwards [fourier_pMinus_hTildeC hn (u.toLp 2), ae_ne_zero (m := n + n) (by omega), h3]
    with ξ h1 hξ h2
  rw [h1, h2, hu ξ hξ, Pi.zero_apply]

/-! ## The `ℂ_{2n}`-valued inner product -/

private theorem opFourierMultiplierL2_ptwL2_comm {σ : 𝔼 → V →L[ℂ] V} (hσ : IsL2Symbol σ) {L : V →L[ℂ] V}
    (hL : ∀ ξ, σ ξ * L = L * σ ξ) (g : L2) :
    opFourierMultiplierL2 σ (ptwL2 L g) = ptwL2 L (opFourierMultiplierL2 σ g) := by
  rw [← opFourierMultiplierL2_const L g, ← opFourierMultiplierL2_const L,
    opFourierMultiplierL2_comp hσ (IsL2Symbol.const L), opFourierMultiplierL2_comp (IsL2Symbol.const L) hσ]
  simp_rw [hL]

private theorem symL_mul_cliffordMulRightCC (lam : 𝒜) (μ : V) :
    symL lam * cliffordMulRightCC μ = cliffordMulRightCC μ * symL lam :=
  ContinuousLinearMap.ext fun v => symL_cliffordMulRightCC lam μ v

private theorem mulUnitLp_eq (B : Finset (Fin (n + n))) (g : L2) :
    mulUnitLp B g = ptwL2 (cliffordMulRightCC (cliffordUnit B)) g := rfl

private theorem hilbertXC_mulUnitLp (B : Finset (Fin (n + n))) (g : L2) :
    hilbertXC n (mulUnitLp B g) = mulUnitLp B (hilbertXC n g) := by
  rw [mulUnitLp_eq, mulUnitLp_eq, hilbertXC, opFourierMultiplierL2_ptwL2_comm isL2Symbol_hilbertXSymbolC]
  exact fun ξ => symL_mul_cliffordMulRightCC _ _

private theorem hilbertXJC_mulUnitLp (B : Finset (Fin (n + n))) (g : L2) :
    hilbertXJC n (mulUnitLp B g) = mulUnitLp B (hilbertXJC n g) := by
  rw [mulUnitLp_eq, mulUnitLp_eq, hilbertXJC, opFourierMultiplierL2_ptwL2_comm isL2Symbol_hilbertXJSymbolC]
  exact fun ξ => symL_mul_cliffordMulRightCC _ _

private theorem mulUnitLp_smul (B : Finset (Fin (n + n))) (c : ℂ) (g : L2) :
    mulUnitLp B (c • g) = c • mulUnitLp B g := by
  rw [mulUnitLp_eq, mulUnitLp_eq, map_smul]

private theorem mulUnitLp_add (B : Finset (Fin (n + n))) (f g : L2) :
    mulUnitLp B (f + g) = mulUnitLp B f + mulUnitLp B g := by
  rw [mulUnitLp_eq, mulUnitLp_eq, mulUnitLp_eq, map_add]

private theorem hTildeC_mulUnitLp (B : Finset (Fin (n + n))) (g : L2) :
    hTildeC n (mulUnitLp B g) = mulUnitLp B (hTildeC n g) := by
  rw [hTildeC, kOp_apply, kOp_apply, hilbertXJC_mulUnitLp, hilbertXC_mulUnitLp, mulUnitLp_smul]

private theorem pPlus_hTildeC_mulUnitLp (B : Finset (Fin (n + n))) (g : L2) :
    pPlus (hTildeC n) (mulUnitLp B g) = mulUnitLp B (pPlus (hTildeC n) g) := by
  rw [pPlus_apply, pPlus_apply, hTildeC_mulUnitLp, mulUnitLp_smul, mulUnitLp_add]

private theorem pMinus_hTildeC_mulUnitLp (B : Finset (Fin (n + n))) (g : L2) :
    pMinus (hTildeC n) (mulUnitLp B g) = mulUnitLp B (pMinus (hTildeC n) g) := by
  rw [pMinus_apply, pMinus_apply, hTildeC_mulUnitLp, mulUnitLp_smul, mulUnitLp_eq, mulUnitLp_eq,
    mulUnitLp_eq, map_sub]

/-- An operator commuting with the right multiplications and preserving `⟪·, ·⟫` preserves the
`ℂ_{2n}`-valued inner product `∫ f†g`. -/
private theorem integral_cliffordPairingC_of_inner {T S : L2 →L[ℂ] L2}
    (hT : ∀ B g, T (mulUnitLp B g) = mulUnitLp B (T g)) (h : ∀ f g, ⟪T f, g⟫ = ⟪f, S g⟫) (f g : L2) :
    ∫ x, cliffordPairingC (n + n) ((T f : 𝔼 → V) x) ((g : 𝔼 → V) x) =
      ∫ x, cliffordPairingC (n + n) ((f : 𝔼 → V) x) ((S g : 𝔼 → V) x) := by
  rw [(integral_cliffordPairingC_eq_sum_inner _ _).2, (integral_cliffordPairingC_eq_sum_inner _ _).2]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← hT, h]

theorem inner_pPlus_hTildeC (hn : 0 < n) (f g : L2) :
    ⟪pPlus (hTildeC n) f, g⟫ = ⟪f, pPlus (hTildeC n) g⟫ := by
  have h := anticommInvolutions_hilbertXC hn
  rw [pPlus_apply, pPlus_apply, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    hTildeC, h.inner_kOp]
  congr 1
  rw [map_div₀, map_one, map_ofNat]

theorem inner_pMinus_hTildeC (hn : 0 < n) (f g : L2) :
    ⟪pMinus (hTildeC n) f, g⟫ = ⟪f, pMinus (hTildeC n) g⟫ := by
  have h := anticommInvolutions_hilbertXC hn
  rw [pMinus_apply, pMinus_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    hTildeC, h.inner_kOp]
  congr 1
  rw [map_div₀, map_one, map_ofNat]

/-- **`H̃` preserves the `ℂ_{2n}`-valued inner product**: `∫ (H̃f)† H̃g = ∫ f†g`. -/
theorem integral_cliffordPairingC_hTildeC (hn : 0 < n) (f g : L2) :
    ∫ x, cliffordPairingC (n + n) ((hTildeC n f : 𝔼 → V) x) ((hTildeC n g : 𝔼 → V) x) =
      ∫ x, cliffordPairingC (n + n) ((f : 𝔼 → V) x) ((g : 𝔼 → V) x) := by
  have h := anticommInvolutions_hilbertXC hn
  rw [integral_cliffordPairingC_of_inner hTildeC_mulUnitLp h.inner_kOp, hTildeC, h.kOp_kOp]

/-- **`ℙ_h^±` are self-adjoint for the `ℂ_{2n}`-valued inner product**. -/
theorem integral_cliffordPairingC_pPlus (hn : 0 < n) (f g : L2) :
    ∫ x, cliffordPairingC (n + n) ((pPlus (hTildeC n) f : 𝔼 → V) x) ((g : 𝔼 → V) x) =
      ∫ x, cliffordPairingC (n + n) ((f : 𝔼 → V) x) ((pPlus (hTildeC n) g : 𝔼 → V) x) :=
  integral_cliffordPairingC_of_inner pPlus_hTildeC_mulUnitLp (inner_pPlus_hTildeC hn) f g

theorem integral_cliffordPairingC_pMinus (hn : 0 < n) (f g : L2) :
    ∫ x, cliffordPairingC (n + n) ((pMinus (hTildeC n) f : 𝔼 → V) x) ((g : 𝔼 → V) x) =
      ∫ x, cliffordPairingC (n + n) ((f : 𝔼 → V) x) ((pMinus (hTildeC n) g : 𝔼 → V) x) :=
  integral_cliffordPairingC_of_inner pMinus_hTildeC_mulUnitLp (inner_pMinus_hTildeC hn) f g

/-- **`H̃` is self-adjoint**, `(H̃)^{adj} = H̃`. -/
theorem adjoint_hTildeC (hn : 0 < n) : ContinuousLinearMap.adjoint (hTildeC n) = hTildeC n :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 (anticommInvolutions_hilbertXC hn).inner_kOp).symm

/-- **`(H̃)² = 𝕀`**. -/
theorem hTildeC_mul_self (hn : 0 < n) : hTildeC n * hTildeC n = 1 :=
  ContinuousLinearMap.ext fun f => (anticommInvolutions_hilbertXC hn).kOp_kOp f

end CliffordAnalysis
