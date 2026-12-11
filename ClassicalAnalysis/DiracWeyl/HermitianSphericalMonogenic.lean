/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianIntertwining

/-!
# Hermitean spherical monogenics in a Dirac–Weyl system

A Dirac–Weyl system on `ℝ^{n+n}` over a complex algebra `R` acting on a complex vector space `M`
(the functions of a realization). An `h`-spherical monogenic of degree `(k, l)` is a `ψ ∈ M` with
`E_z ψ = k ψ`, `E_{z†} ψ = l ψ`, `∂_z ψ = 0 = ∂_z† ψ` (`IsHSphericalMonogenic`), the eigenvalue form of
[BDeSS08b, §4.1, Definition 3]; a refined one also has `β ψ = j ψ` (`IsRefinedHSphericalMonogenic`).
Then [BDeSS08b, §§4–5]:

* `IsHSphericalMonogenic.hGamma` — `Γ_z ψ = −k ψ`, `Γ_{z†} ψ = −l ψ` (Lemma 16);
* `hGamma_hNormSq_vacuum` — `Γ_z [|z|²] = 2 z ∧ z†`, `Γ_{z†} [|z|²] = −2 z ∧ z†`, `E_z [|z|²] = |z|²`,
  `E_{z†} [|z|²] = |z|²` (Lemma 18), the function `|z|²` being `|z|²` applied to the constant `1`;
* `euler_eq_hEuler_add`, `gamma_eq_hGamma_add`, `twistedGamma_eq` — `E_X = E_z + E_{z†}`,
  `Γ_X = Γ_z + Γ_{z†} − 2(z ∂_z† + z† ∂_z)`, `Γ_{X|} = Γ_z + Γ_{z†} + 2(z ∂_z† + z† ∂_z)`, with the
  angular Euler operators `X| · ∂_X = i(E_z − E_{z†})`, `X · ∂_{X|} = −i(E_z − E_{z†})` and their wedge
  parts; their eigenvalues on `h`-spherical monogenics (Lemmas 19–21);
* the actions on the four types `A = |z|^{2p} ψ`, `B = |z|^{2p} z ψ`, `C = |z|^{2p} z† ψ`,
  `D = |z|^{2p} (z ∧ z†) ψ` (Propositions 12–15), Corollary 5 and Theorems 5–7.

Here `z ∧ ∂_z† = z ∂_z†` and `z† ∧ ∂_z = z† ∂_z`, since `z · ∂_z† = 0 = z† · ∂_z`.

For [BDeSS05c, Theorem 5.7]: `z(z ∧ z†) = −½|z|²z`, `z†(z ∧ z†) = ½|z|²z†`, so `z D(p) = −½B(p + 1)`,
`z† D(p) = ½C(p + 1)`, and `D(p)` is an eigenvector of neither `Γ_z` nor `Γ_{z†}` when `B(p + 1)`,
`C(p + 1)` are nonzero (`IsRefinedHSphericalMonogenic.typeD_hGamma_ne`, `…_hGammaDagger_ne`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

set_option linter.unusedSectionVars false

/-! ## Dot and wedge products of operator vectors -/

/-- The vector `∑ᵢ eᵢ aᵢ` of operator coefficients `a`. -/
private def vecOf (a : Fin (n + n) → R) : R := ∑ i, S.G i * a i

/-- The dot product `a · b = −∑ᵢ aᵢ bᵢ` of operator vectors, `eᵢ · eⱼ = −δᵢⱼ`. -/
def vecDot (a b : Fin (n + n) → R) : R := -∑ i, a i * b i

/-- The wedge product `a ∧ b = ∑ᵢⱼ (eᵢ ∧ eⱼ) aᵢ bⱼ` of operator vectors. -/
def vecWedge (a b : Fin (n + n) → R) : R :=
  ∑ i, ∑ j, ((1 / 2 : ℂ) • (S.G i * S.G j - S.G j * S.G i)) * (a i * b j)

/-- **`a b = a · b + a ∧ b`** for operator vectors whose coefficients commute with the `eᵢ`. -/
private theorem vecOf_mul_vecOf {a b : Fin (n + n) → R} (ha : ∀ i, S.CommG (a i)) :
    S.vecOf a * S.vecOf b = vecDot a b + S.vecWedge a b := by
  have hG : ∀ i j, S.G i * S.G j * (a i * b j) = (if i = j then -(a i * b j) else 0) +
      ((1 / 2 : ℂ) • (S.G i * S.G j - S.G j * S.G i)) * (a i * b j) := by
    intro i j
    split_ifs with h
    · subst h; rw [S.G_sq, sub_self, smul_zero, zero_mul, add_zero, neg_one_mul]
    · rw [S.G_anticomm i j h, zero_add]
      simp only [smul_mul_assoc, sub_mul, neg_mul]
      module
  have hc : ∀ i j, S.G i * a i * (S.G j * b j) = S.G i * S.G j * (a i * b j) := by
    intro i j
    rw [mul_assoc, ← mul_assoc (a i), ← ha i j, mul_assoc, mul_assoc]
  simp only [vecOf, vecDot, vecWedge, sum_mul, mul_sum]
  rw [sum_comm, sum_congr rfl fun i _ => sum_congr rfl fun j _ => (hc i j).trans (hG i j)]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, sum_neg_distrib]

/-- The coefficients `(y, −x)` of the twisted vector `X|`. -/
def twPosC : Fin (n + n) → R :=
  Fin.append (fun j => S.X (Fin.natAdd n j)) (fun j => -S.X (Fin.castAdd n j))

/-- The coefficients `(∂_y, −∂_x)` of the twisted Dirac operator `∂_{X|}`. -/
def twDirC : Fin (n + n) → R :=
  Fin.append (fun j => S.D (Fin.natAdd n j)) (fun j => -S.D (Fin.castAdd n j))

omit [Algebra ℂ R] in
private theorem commG_twPosC (i : Fin (n + n)) : S.CommG (S.twPosC i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [twPosC, Fin.append_left, Fin.append_right]
  · exact S.commG_X _
  · exact fun k => by rw [mul_neg, neg_mul, S.commG_X _ k]

omit [Algebra ℂ R] in
private theorem commG_twDirC (i : Fin (n + n)) : S.CommG (S.twDirC i) := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
    simp only [twDirC, Fin.append_left, Fin.append_right]
  · exact S.commG_D _
  · exact fun k => by rw [mul_neg, neg_mul, S.commG_D _ k]

omit [Algebra ℂ R] in
private theorem pos_eq_vecOf : S.pos = S.vecOf S.X := rfl

omit [Algebra ℂ R] in
private theorem dirac_eq_vecOf : S.dirac = S.vecOf S.D := rfl

omit [Algebra ℂ R] in
private theorem twistedPos_eq_vecOf : S.twistedPos = S.vecOf S.twPosC := by
  rw [twistedPos, vecOf, Fin.sum_univ_add, ← sum_add_distrib]
  simp only [twPosC, Fin.append_left, Fin.append_right, mul_neg, sub_eq_add_neg]

omit [Algebra ℂ R] in
private theorem twistedDirac_eq_vecOf : S.twistedDirac = S.vecOf S.twDirC := by
  rw [twistedDirac, vecOf, Fin.sum_univ_add, ← sum_add_distrib]
  simp only [twDirC, Fin.append_left, Fin.append_right, mul_neg, sub_eq_add_neg]

/-- The angular Dirac operator `Γ_{X|} = −X| ∧ ∂_{X|}` of the twisted vector. -/
def twistedGamma : R := -S.vecWedge S.twPosC S.twDirC

/-- The angular Euler operator `X| · ∂_X`. -/
def angularEuler : R := vecDot S.twPosC S.D

/-- The operator `X · ∂_{X|}`. -/
def angularEulerTw : R := vecDot S.X S.twDirC

/-! ## The Euclidean operators in Hermitean terms [BDeSS08b, §4.1] -/

/-- Normal-orders and closes an equality whose scalars involve `i`. -/
macro (name := hermNormalI) "herm_normal_I" : tactic =>
  `(tactic| (simp only [ClassicalAnalysis.DiracWeylSystem.hGamma_eq,
    ClassicalAnalysis.DiracWeylSystem.hGammaDagger_eq, ClassicalAnalysis.DiracWeylSystem.hWedge,
    ← nsmul_one, mul_add, add_mul, mul_sub, sub_mul, mul_neg,
    neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, one_mul, mul_one, mul_zero, zero_mul,
    smul_add, smul_sub, smul_neg, smul_smul, smul_zero, neg_neg] <;> herm_scalars))

/-- **`E_X = E_z + E_{z†}`**. -/
theorem euler_eq_hEuler_add : S.euler = S.hEuler + S.hEulerDagger := by
  rw [WeylSystem.euler, Fin.sum_univ_add, hEuler, hEulerDagger, ← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [zCoord, zcCoord, dz, dzc, add_mul, sub_mul, mul_add, mul_sub, smul_mul_assoc,
    mul_smul_comm, smul_add, smul_sub, smul_smul]
  herm_scalars

omit [Algebra ℂ R] in
/-- **`E_{X|} = −X| · ∂_{X|} = E_X`**. -/
theorem vecDot_twPosC_twDirC : -vecDot S.twPosC S.twDirC = S.euler := by
  rw [vecDot, neg_neg, WeylSystem.euler, Fin.sum_univ_add, Fin.sum_univ_add, add_comm]
  simp only [twPosC, twDirC, Fin.append_left, Fin.append_right, neg_mul_neg]

/-- **`Γ_X = Γ_z + Γ_{z†} − 2(z ∂_z† + z† ∂_z)`**, `z ∧ ∂_z† = z ∂_z†`, `z† ∧ ∂_z = z† ∂_z`. -/
theorem gamma_eq_hGamma_add :
    S.gamma = S.hGamma + S.hGammaDagger -
      (2 : ℂ) • (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) := by
  rw [S.gamma_eq_neg_pos_mul_dirac_sub_euler, S.pos_eq, S.dirac_eq, S.euler_eq_hEuler_add]
  herm_normal

/-- **`Γ_X = −X ∧ ∂_X`**. -/
private theorem gamma_eq_neg_vecWedge : S.gamma = -S.vecWedge S.X S.D := by
  have h := S.vecOf_mul_vecOf (a := S.X) (b := S.D) S.commG_X
  rw [← pos_eq_vecOf, ← dirac_eq_vecOf, pos_mul_dirac, vecDot, WeylSystem.euler,
    sub_eq_add_neg] at h
  rw [← add_left_cancel h, neg_neg]

/-- **`Γ_{X|} = Γ_z + Γ_{z†} + 2(z ∂_z† + z† ∂_z)`**. -/
theorem twistedGamma_eq :
    S.twistedGamma = S.hGamma + S.hGammaDagger +
      (2 : ℂ) • (S.hz * S.hDiracDagger + S.hzDagger * S.hDirac) := by
  have h := S.vecOf_mul_vecOf (a := S.twPosC) (b := S.twDirC) S.commG_twPosC
  have h2 : S.twistedGamma = -(S.twistedPos * S.twistedDirac) + vecDot S.twPosC S.twDirC := by
    rw [twistedGamma, twistedPos_eq_vecOf, twistedDirac_eq_vecOf, h]; abel
  rw [h2, ← neg_neg (vecDot _ _), vecDot_twPosC_twDirC, S.euler_eq_hEuler_add,
    S.twistedPos_eq, S.twistedDirac_eq]
  herm_normal_I

/-- **`½(Γ_X + Γ_{X|}) = Γ_z + Γ_{z†}`**. -/
theorem gamma_add_twistedGamma :
    (1 / 2 : ℂ) • (S.gamma + S.twistedGamma) = S.hGamma + S.hGammaDagger := by
  rw [S.gamma_eq_hGamma_add, S.twistedGamma_eq]; module

/-- **`X| · ∂_X = i (E_z − E_{z†})`**. -/
private theorem angularEuler_eq : S.angularEuler = Complex.I • (S.hEuler - S.hEulerDagger) := by
  rw [angularEuler, vecDot, Fin.sum_univ_add, hEuler, hEulerDagger, ← sum_sub_distrib, smul_sum,
    ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [twPosC, Fin.append_left, Fin.append_right, zCoord, zcCoord, dz, dzc, add_mul,
    sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul,
    neg_mul]
  herm_scalars

/-- **`X · ∂_{X|} = −i (E_z − E_{z†})`**. -/
private theorem angularEulerTw_eq : S.angularEulerTw = (-Complex.I) • (S.hEuler - S.hEulerDagger) := by
  rw [angularEulerTw, vecDot, Fin.sum_univ_add, hEuler, hEulerDagger, ← sum_sub_distrib, smul_sum,
    ← sum_add_distrib, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [twDirC, Fin.append_left, Fin.append_right, zCoord, zcCoord, dz, dzc, add_mul,
    sub_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul,
    mul_neg]
  herm_scalars

/-- **`X| ∧ ∂_X = i[(Γ_z − Γ_{z†}) − 2(z ∂_z† − z† ∂_z)]`**. -/
private theorem vecWedge_twPosC_D :
    S.vecWedge S.twPosC S.D = Complex.I • ((S.hGamma - S.hGammaDagger) -
      (2 : ℂ) • (S.hz * S.hDiracDagger - S.hzDagger * S.hDirac)) := by
  have h := S.vecOf_mul_vecOf (a := S.twPosC) (b := S.D) S.commG_twPosC
  have h2 : S.vecWedge S.twPosC S.D = S.twistedPos * S.dirac - S.angularEuler := by
    rw [angularEuler, twistedPos_eq_vecOf, dirac_eq_vecOf, h]; abel
  rw [h2, S.angularEuler_eq, S.twistedPos_eq, S.dirac_eq]
  herm_normal_I

/-- **`X ∧ ∂_{X|} = −i[(Γ_z − Γ_{z†}) + 2(z ∂_z† − z† ∂_z)]`**. -/
private theorem vecWedge_X_twDirC :
    S.vecWedge S.X S.twDirC = (-Complex.I) • ((S.hGamma - S.hGammaDagger) +
      (2 : ℂ) • (S.hz * S.hDiracDagger - S.hzDagger * S.hDirac)) := by
  have h := S.vecOf_mul_vecOf (a := S.X) (b := S.twDirC) S.commG_X
  have h2 : S.vecWedge S.X S.twDirC = S.pos * S.twistedDirac - S.angularEulerTw := by
    rw [angularEulerTw, pos_eq_vecOf, twistedDirac_eq_vecOf, h]; abel
  rw [h2, S.angularEulerTw_eq, S.pos_eq, S.twistedDirac_eq]
  herm_normal_I

/-! ## Commuting through `|z|^{2p}` -/

private theorem mul_pow_succ_of_comm {a N c : R} (h1 : a * N = N * a + c) (h2 : c * N = N * c) (p : ℕ) :
    a * N ^ (p + 1) = N ^ (p + 1) * a + ((p : ℂ) + 1) • (N ^ p * c) := by
  induction p with
  | zero => simp [h1]
  | succ p ih =>
    rw [pow_succ N (p + 1), ← mul_assoc, ih, add_mul, mul_assoc, h1, smul_mul_assoc, mul_assoc, h2,
      ← mul_assoc (N ^ p), ← pow_succ, mul_add, ← mul_assoc, ← pow_succ]
    push_cast
    module

private theorem hWedge_commute_hNormSq : S.hWedge * S.hNormSq = S.hNormSq * S.hWedge := by
  herm_normal

/-- `E_z |z|^{2p} = |z|^{2p} (E_z + p)`. -/
private theorem hEuler_mul_pow (p : ℕ) :
    S.hEuler * S.hNormSq ^ p = S.hNormSq ^ p * S.hEuler + (p : ℂ) • S.hNormSq ^ p := by
  rcases p with _ | p
  · simp
  · rw [mul_pow_succ_of_comm S.nf_hEuler_hNormSq (Commute.refl _).eq, ← pow_succ]
    push_cast; rfl

/-- `E_{z†} |z|^{2p} = |z|^{2p} (E_{z†} + p)`. -/
private theorem hEulerDagger_mul_pow (p : ℕ) :
    S.hEulerDagger * S.hNormSq ^ p = S.hNormSq ^ p * S.hEulerDagger + (p : ℂ) • S.hNormSq ^ p := by
  rcases p with _ | p
  · simp
  · rw [mul_pow_succ_of_comm S.nf_hEulerDagger_hNormSq (Commute.refl _).eq, ← pow_succ]
    push_cast; rfl

/-- `Γ_z |z|^{2p} = |z|^{2p} Γ_z + 2p |z|^{2p−2} (z ∧ z†)`. -/
private theorem hGamma_mul_pow (p : ℕ) :
    S.hGamma * S.hNormSq ^ p =
      S.hNormSq ^ p * S.hGamma + (2 * p : ℂ) • (S.hNormSq ^ (p - 1) * S.hWedge) := by
  rcases p with _ | p
  · simp
  · rw [mul_pow_succ_of_comm (S.intertwining_hNormSq).2.2.2.1
      (by rw [smul_mul_assoc, mul_smul_comm, S.hWedge_commute_hNormSq]), Nat.add_sub_cancel,
      mul_smul_comm, smul_smul]
    push_cast; ring_nf

/-- `Γ_{z†} |z|^{2p} = |z|^{2p} Γ_{z†} − 2p |z|^{2p−2} (z ∧ z†)`. -/
private theorem hGammaDagger_mul_pow (p : ℕ) :
    S.hGammaDagger * S.hNormSq ^ p =
      S.hNormSq ^ p * S.hGammaDagger - (2 * p : ℂ) • (S.hNormSq ^ (p - 1) * S.hWedge) := by
  rcases p with _ | p
  · simp
  · rw [mul_pow_succ_of_comm ((S.intertwining_hNormSq).2.2.2.2.1.trans (sub_eq_add_neg _ _))
      (by rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, S.hWedge_commute_hNormSq]),
      Nat.add_sub_cancel, mul_neg, smul_neg, mul_smul_comm, smul_smul, sub_eq_add_neg]
    push_cast; ring_nf

/-! ## Operators acting on a module -/

section Module

variable {M : Type*} [AddCommGroup M] [Module ℂ M] [Module R M] [IsScalarTower ℂ R M]

private theorem smul_comm_complex (a : R) (c : ℂ) (v : M) : a • (c • v) = c • (a • v) := by
  rw [← smul_one_smul R c v, ← mul_smul, mul_smul_comm, mul_one, smul_assoc]

/-- **`h`-monogenicity** [BDeSS08b, §3.1, Definition 1]: `∂_X g = 0 = ∂_{X|} g` iff
`∂_z g = 0 = ∂_z† g`, by `∂_X = 2(∂_z† − ∂_z)` and `∂_{X|} = −2i(∂_z† + ∂_z)`. -/
theorem dirac_twistedDirac_eq_zero_iff (g : M) :
    S.dirac • g = 0 ∧ S.twistedDirac • g = 0 ↔ S.hDirac • g = 0 ∧ S.hDiracDagger • g = 0 := by
  rw [S.dirac_eq, S.twistedDirac_eq, smul_assoc, smul_assoc, sub_smul, add_smul]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (smul_eq_zero.1 h1).resolve_left two_ne_zero
    have h2' := (smul_eq_zero.1 h2).resolve_left (by simp)
    generalize S.hDiracDagger • g = a at h1' h2' ⊢
    generalize S.hDirac • g = b at h1' h2' ⊢
    constructor
    · rw [show b = (1 / 2 : ℂ) • ((a + b) - (a - b)) by module, h1', h2', sub_zero, smul_zero]
    · rw [show a = (1 / 2 : ℂ) • ((a + b) + (a - b)) by module, h1', h2', add_zero, smul_zero]
  · rintro ⟨h1, h2⟩
    rw [h1, h2, sub_zero, add_zero, smul_zero, smul_zero]
    exact ⟨rfl, rfl⟩

/-- **An `h`-spherical monogenic of degree `(k, l)`**: `E_z ψ = k ψ`, `E_{z†} ψ = l ψ`, `∂_z ψ = 0`,
`∂_z† ψ = 0` [BDeSS08b, §4.1, Definition 3, with Lemma 15 for the homogeneity]. -/
structure IsHSphericalMonogenic (ψ : M) (k l : ℕ) : Prop where
  euler : S.hEuler • ψ = (k : ℂ) • ψ
  eulerDagger : S.hEulerDagger • ψ = (l : ℂ) • ψ
  dirac : S.hDirac • ψ = 0
  diracDagger : S.hDiracDagger • ψ = 0

/-- **A refined `h`-spherical monogenic**: also `β ψ = j ψ` [BDeSS08b, §4.3]. -/
structure IsRefinedHSphericalMonogenic (ψ : M) (k l j : ℕ) : Prop
    extends S.IsHSphericalMonogenic ψ k l where
  spin : S.spinEuler • ψ = (j : ℂ) • ψ

variable {S}

/-- **`Γ_z ψ = −k ψ`** [BDeSS08b, §4.1, Lemma 16]. -/
theorem IsHSphericalMonogenic.hGamma {ψ : M} {k l : ℕ} (h : S.IsHSphericalMonogenic ψ k l) :
    S.hGamma • ψ = (-(k : ℂ)) • ψ := by
  rw [S.hGamma_eq, sub_smul, smul_assoc, ← smul_smul, h.dirac, smul_zero, smul_zero, h.euler, neg_smul,
    zero_sub]

/-- **`Γ_{z†} ψ = −l ψ`** [BDeSS08b, §4.1, Lemma 16]. -/
theorem IsHSphericalMonogenic.hGammaDagger {ψ : M} {k l : ℕ} (h : S.IsHSphericalMonogenic ψ k l) :
    S.hGammaDagger • ψ = (-(l : ℂ)) • ψ := by
  rw [S.hGammaDagger_eq, sub_smul, smul_assoc, ← smul_smul, h.diracDagger, smul_zero, smul_zero,
    h.eulerDagger, neg_smul, zero_sub]

/-- `a (c v) = c (a v)` for `a ∈ R`, `c ∈ ℂ`, with `R` fixed by `h`. -/
theorem IsHSphericalMonogenic.smul_comm {ψ : M} {k l : ℕ} (_h : S.IsHSphericalMonogenic ψ k l)
    (a : R) (c : ℂ) (v : M) : a • (c • v) = c • (a • v) :=
  smul_comm_complex a c v

/-- The action `a v`, kept opaque to `module`. -/
private def opAct (a : R) (v : M) : M := a • v

omit [IsScalarTower ℂ R M] in
/-- `a v = opAct a v`, with `R` fixed by `h`. -/
private theorem IsHSphericalMonogenic.smul_eq_opAct {ψ : M} {k l : ℕ} (_h : S.IsHSphericalMonogenic ψ k l)
    (a : R) (v : M) : a • v = opAct a v :=
  rfl

/-- Evaluates operator words on a (refined) `h`-spherical monogenic `h`. -/
macro "herm_eval " h:ident : tactic =>
  `(tactic| ((try simp only [← smul_smul, add_smul, sub_smul, neg_smul, smul_add, smul_sub, smul_neg,
    smul_assoc, one_smul, zero_smul, smul_zero, ($h).smul_comm, ($h).euler, ($h).eulerDagger, ($h).dirac, ($h).diracDagger, ($h).hGamma,
    ($h).hGammaDagger, add_mul, sub_mul, mul_add, mul_sub, one_mul, mul_one]) <;>
    (try simp only [($h).smul_eq_opAct]) <;> module))

/-- **Lemma 16**: `(Γ_z + Γ_{z†}) ψ = −(k + l) ψ`. -/
theorem IsHSphericalMonogenic.hGamma_add {ψ : M} {k l : ℕ} (h : S.IsHSphericalMonogenic ψ k l) :
    (S.hGamma + S.hGammaDagger) • ψ = (-((k : ℂ) + l)) • ψ := by
  herm_eval h

/-- **`Γ_z [|z|²] = 2 z ∧ z†`, `Γ_{z†} [|z|²] = −2 z ∧ z†`, `(Γ_z + Γ_{z†}) [|z|²] = 0`,
`E_z [|z|²] = |z|² = E_{z†} [|z|²]`** [BDeSS08b, §4.1, Lemma 18], the function `|z|²` being
`|z|² ω` for the constant `ω = 1`, an `h`-spherical monogenic of degree `(0, 0)`. -/
theorem hGamma_hNormSq_vacuum {ω : M} (h : S.IsHSphericalMonogenic ω 0 0) :
    S.hGamma • (S.hNormSq • ω) = (2 : ℂ) • (S.hWedge • ω) ∧
    S.hGammaDagger • (S.hNormSq • ω) = (-2 : ℂ) • (S.hWedge • ω) ∧
    (S.hGamma + S.hGammaDagger) • (S.hNormSq • ω) = 0 ∧
    S.hEuler • (S.hNormSq • ω) = S.hNormSq • ω ∧
    S.hEulerDagger • (S.hNormSq • ω) = S.hNormSq • ω ∧
    (S.hEuler - S.hEulerDagger) • (S.hNormSq • ω) = 0 := by
  obtain ⟨-, -, -, h4, -, h6, -, -, -⟩ := S.intertwining_hNormSq
  have h1 := (S.intertwining_hNormSq).1
  have h5 := (S.intertwining_hNormSq).2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_smul, h4]; herm_eval h
  · rw [smul_smul, h5]; herm_eval h
  · rw [smul_smul, h6]; herm_eval h
  · rw [smul_smul, h1]; herm_eval h
  · rw [smul_smul, S.nf_hEulerDagger_hNormSq]; herm_eval h
  · rw [smul_smul, sub_mul, h1, S.nf_hEulerDagger_hNormSq]; herm_eval h

/-- **[BDeSS08b, §4.1, Lemma 19]**: on an `h`-spherical monogenic of degree `(k, l)`,
`Γ_X ψ = Γ_{X|} ψ = ½(Γ_X + Γ_{X|}) ψ = (Γ_z + Γ_{z†}) ψ = −(k + l) ψ` and `E_X ψ = (k + l) ψ`. -/
theorem IsHSphericalMonogenic.gamma {ψ : M} {k l : ℕ} (h : S.IsHSphericalMonogenic ψ k l) :
    S.gamma • ψ = (-((k : ℂ) + l)) • ψ ∧
    S.twistedGamma • ψ = (-((k : ℂ) + l)) • ψ ∧
    ((1 / 2 : ℂ) • (S.gamma + S.twistedGamma)) • ψ = (S.hGamma + S.hGammaDagger) • ψ ∧
    (S.hGamma + S.hGammaDagger) • ψ = (-((k : ℂ) + l)) • ψ ∧
    S.euler • ψ = ((k : ℂ) + l) • ψ := by
  refine ⟨?_, ?_, by rw [S.gamma_add_twistedGamma], h.hGamma_add, ?_⟩
  · rw [S.gamma_eq_hGamma_add]; herm_eval h
  · rw [S.twistedGamma_eq]; herm_eval h
  · rw [S.euler_eq_hEuler_add]; herm_eval h

/-- **[BDeSS08b, §4.1, Lemma 20]**: `(X| · ∂_X) ψ = i(k − l) ψ`, `(X| ∧ ∂_X) ψ = −i(k − l) ψ`. -/
theorem IsHSphericalMonogenic.angularEuler {ψ : M} {k l : ℕ} (h : S.IsHSphericalMonogenic ψ k l) :
    S.angularEuler • ψ = (Complex.I * ((k : ℂ) - l)) • ψ ∧
    S.vecWedge S.twPosC S.D • ψ = (-(Complex.I * ((k : ℂ) - l))) • ψ := by
  refine ⟨?_, ?_⟩
  · rw [S.angularEuler_eq]; herm_eval h
  · rw [S.vecWedge_twPosC_D]; herm_eval h

/-- **[BDeSS08b, §4.1, Lemma 21]**: `(X · ∂_{X|}) ψ = −i(k − l) ψ`, `(X ∧ ∂_{X|}) ψ = i(k − l) ψ`. -/
theorem IsHSphericalMonogenic.angularEulerTw {ψ : M} {k l : ℕ}
    (h : S.IsHSphericalMonogenic ψ k l) :
    S.angularEulerTw • ψ = (-(Complex.I * ((k : ℂ) - l))) • ψ ∧
    S.vecWedge S.X S.twDirC • ψ = (Complex.I * ((k : ℂ) - l)) • ψ := by
  refine ⟨?_, ?_⟩
  · rw [S.angularEulerTw_eq]; herm_eval h
  · rw [S.vecWedge_X_twDirC]; herm_eval h

/-- Evaluates operator words on a refined `h`-spherical monogenic `h`. -/
macro "herm_evalr " h:ident : tactic =>
  `(tactic| ((try simp only [← smul_smul, add_smul, sub_smul, neg_smul, smul_add, smul_sub, smul_neg,
    smul_assoc, one_smul, zero_smul, smul_zero, ($h).smul_comm, ($h).euler, ($h).eulerDagger,
    ($h).dirac, ($h).diracDagger, ($h).spin, ($h).hGamma, ($h).hGammaDagger, add_mul, sub_mul,
    mul_add, mul_sub, one_mul, mul_one]) <;>
    (try simp only [($h).smul_eq_opAct]) <;> module))

/-- Gathers each term as one operator applied to `ψ`, normal-orders it and evaluates it on the
refined `h`-spherical monogenic `h`. -/
macro "herm_eval_nf " h:ident : tactic =>
  `(tactic| ((try simp only [smul_smul, smul_add, smul_sub, smul_neg]) <;>
    (try simp only [← smul_assoc, smul_eq_mul]) <;> (try simp only [smul_smul]) <;>
    (try herm_nf) <;> herm_evalr $h))

variable (S) in
/-- **Type `A`**: `A(p, k, l, j) = |z|^{2p} ψ` [BDeSS08b, §5]. -/
def typeA (p : ℕ) (ψ : M) : M := S.hNormSq ^ p • ψ

variable (S) in
/-- **Type `B`**: `B(p, k, l, j) = |z|^{2p} z ψ`. -/
def typeB (p : ℕ) (ψ : M) : M := S.hNormSq ^ p • (S.hz • ψ)

variable (S) in
/-- **Type `C`**: `C(p, k, l, j) = |z|^{2p} z† ψ`. -/
def typeC (p : ℕ) (ψ : M) : M := S.hNormSq ^ p • (S.hzDagger • ψ)

variable (S) in
/-- **Type `D`**: `D(p, k, l, j) = |z|^{2p} (z ∧ z†) ψ`. -/
def typeD (p : ℕ) (ψ : M) : M := S.hNormSq ^ p • (S.hWedge • ψ)

variable (S) in
omit [Module ℂ M] [IsScalarTower ℂ R M] in
private theorem smul_pow_of_commute {a : R} (ha : a * S.hNormSq = S.hNormSq * a) (p : ℕ) (v : M) :
    a • (S.hNormSq ^ p • v) = S.hNormSq ^ p • (a • v) := by
  rw [smul_smul, (Commute.pow_right ha p).eq, ← smul_smul]

variable (S) in
private theorem hEuler_smul_pow (p : ℕ) (v : M) : S.hEuler • (S.hNormSq ^ p • v) =
    S.hNormSq ^ p • (S.hEuler • v) + (p : ℂ) • (S.hNormSq ^ p • v) := by
  rw [smul_smul, S.hEuler_mul_pow, add_smul, ← smul_smul, smul_assoc]

variable (S) in
private theorem hEulerDagger_smul_pow (p : ℕ) (v : M) : S.hEulerDagger • (S.hNormSq ^ p • v) =
    S.hNormSq ^ p • (S.hEulerDagger • v) + (p : ℂ) • (S.hNormSq ^ p • v) := by
  rw [smul_smul, S.hEulerDagger_mul_pow, add_smul, ← smul_smul, smul_assoc]

variable (S) in
private theorem hGamma_smul_pow (p : ℕ) (v : M) : S.hGamma • (S.hNormSq ^ p • v) =
    S.hNormSq ^ p • (S.hGamma • v) + (2 * p : ℂ) • (S.hNormSq ^ (p - 1) • (S.hWedge • v)) := by
  rw [smul_smul, S.hGamma_mul_pow, add_smul, ← smul_smul, smul_assoc, smul_smul (S.hNormSq ^ (p - 1)),
    ← smul_smul (2 : ℂ) (p : ℂ)]

variable (S) in
private theorem hGammaDagger_smul_pow (p : ℕ) (v : M) : S.hGammaDagger • (S.hNormSq ^ p • v) =
    S.hNormSq ^ p • (S.hGammaDagger • v) - (2 * p : ℂ) • (S.hNormSq ^ (p - 1) • (S.hWedge • v)) := by
  rw [smul_smul, S.hGammaDagger_mul_pow, sub_smul, ← smul_smul, smul_assoc,
    smul_smul (S.hNormSq ^ (p - 1)), ← smul_smul (2 : ℂ) (p : ℂ)]

theorem spinEuler_commute_hNormSq : S.spinEuler * S.hNormSq = S.hNormSq * S.spinEuler := by
  herm_normal

private theorem hz_hDiracDagger_commute_hNormSq :
    S.hz * S.hDiracDagger * S.hNormSq = S.hNormSq * (S.hz * S.hDiracDagger) := by
  herm_normal

private theorem hzDagger_hDirac_commute_hNormSq :
    S.hzDagger * S.hDirac * S.hNormSq = S.hNormSq * (S.hzDagger * S.hDirac) := by
  herm_normal

/-- Moves `E_z`, `E_{z†}`, `β`, `Γ_z`, `Γ_{z†}`, `z ∂_z†`, `z† ∂_z` past `|z|^{2p}`. -/
macro (name := hermPow) "herm_pow" : tactic =>
  `(tactic| (simp only [add_smul, sub_smul, ClassicalAnalysis.DiracWeylSystem.hEuler_smul_pow,
    ClassicalAnalysis.DiracWeylSystem.hEulerDagger_smul_pow,
    ClassicalAnalysis.DiracWeylSystem.hGamma_smul_pow,
    ClassicalAnalysis.DiracWeylSystem.hGammaDagger_smul_pow,
    ClassicalAnalysis.DiracWeylSystem.smul_pow_of_commute _
      (ClassicalAnalysis.DiracWeylSystem.spinEuler_commute_hNormSq),
    ClassicalAnalysis.DiracWeylSystem.smul_pow_of_commute _
      (ClassicalAnalysis.DiracWeylSystem.hz_hDiracDagger_commute_hNormSq),
    ClassicalAnalysis.DiracWeylSystem.smul_pow_of_commute _
      (ClassicalAnalysis.DiracWeylSystem.hzDagger_hDirac_commute_hNormSq)]))

/-- **Action on type `A`** [BDeSS08b, §5, Proposition 12], items (i)–(viii). -/
theorem IsRefinedHSphericalMonogenic.typeA_action {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    S.hEuler • S.typeA p ψ = ((p : ℂ) + k) • S.typeA p ψ ∧
    S.hEulerDagger • S.typeA p ψ = ((p : ℂ) + l) • S.typeA p ψ ∧
    S.spinEuler • S.typeA p ψ = (j : ℂ) • S.typeA p ψ ∧
    S.hGamma • S.typeA p ψ = (-(k : ℂ)) • S.typeA p ψ +
      (2 * p : ℂ) • (S.hNormSq ^ (p - 1) • (S.hWedge • ψ)) ∧
    S.hGammaDagger • S.typeA p ψ = (-(l : ℂ)) • S.typeA p ψ -
      (2 * p : ℂ) • (S.hNormSq ^ (p - 1) • (S.hWedge • ψ)) ∧
    (S.hGamma + S.hGammaDagger) • S.typeA p ψ = (-((k : ℂ) + l)) • S.typeA p ψ ∧
    (S.hz * S.hDiracDagger) • S.typeA p ψ = 0 ∧
    (S.hzDagger * S.hDirac) • S.typeA p ψ = 0 := by
  simp only [typeA]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_pow <;> herm_eval_nf h

/-- Proves an action identity on a type: moves the operator past `|z|^{2p}` (splitting `p`), then
normal-orders and evaluates. -/
macro "herm_type " h:ident p:ident : tactic =>
  `(tactic| (rcases $p:ident with _ | _ <;>
    (try simp only [ClassicalAnalysis.DiracWeylSystem.typeA, ClassicalAnalysis.DiracWeylSystem.typeB,
      ClassicalAnalysis.DiracWeylSystem.typeC, ClassicalAnalysis.DiracWeylSystem.typeD]) <;>
    (try herm_pow) <;> (try simp only [Nat.add_sub_cancel, pow_succ, pow_zero]) <;>
    herm_eval_nf $h))

/-- **Action on type `B`** [BDeSS08b, §5, Proposition 13], items (i)–(viii). Items (iv) and (v)
are `Γ_z B = (k + 2j + p − 1) B` and `Γ_{z†} B = −(l + p) B`, printed `(2j + k) B` and
`−(l + 1) B`, which hold for `p = 1` only. -/
theorem IsRefinedHSphericalMonogenic.typeB_action {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    S.hEuler • S.typeB p ψ = ((p : ℂ) + k + 1) • S.typeB p ψ ∧
    S.hEulerDagger • S.typeB p ψ = ((p : ℂ) + l) • S.typeB p ψ ∧
    S.spinEuler • S.typeB p ψ = ((j : ℂ) - 1) • S.typeB p ψ ∧
    S.hGamma • S.typeB p ψ = ((k : ℂ) + 2 * j + p - 1) • S.typeB p ψ ∧
    S.hGammaDagger • S.typeB p ψ = (-((l : ℂ) + p)) • S.typeB p ψ ∧
    (S.hGamma + S.hGammaDagger) • S.typeB p ψ = (2 * (j : ℂ) + k - l - 1) • S.typeB p ψ ∧
    (S.hz * S.hDiracDagger) • S.typeB p ψ = 0 ∧
    (S.hzDagger * S.hDirac) • S.typeB p ψ = ((j : ℂ) + k) • S.typeC p ψ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_type h p

/-- **Action on type `C`** [BDeSS08b, §5, Proposition 14], items (i)–(viii). Items (iv) and (v)
are `Γ_z C = −(k + p) C` and `Γ_{z†} C = (2n − 2j + l + p − 1) C`, printed `−(k + 1) C` and
`(2n − 2j + l) C`, which hold for `p = 1` only. -/
theorem IsRefinedHSphericalMonogenic.typeC_action {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    S.hEuler • S.typeC p ψ = ((p : ℂ) + k) • S.typeC p ψ ∧
    S.hEulerDagger • S.typeC p ψ = ((p : ℂ) + l + 1) • S.typeC p ψ ∧
    S.spinEuler • S.typeC p ψ = ((j : ℂ) + 1) • S.typeC p ψ ∧
    S.hGamma • S.typeC p ψ = (-((k : ℂ) + p)) • S.typeC p ψ ∧
    S.hGammaDagger • S.typeC p ψ = (2 * (n : ℂ) - 2 * j + l + p - 1) • S.typeC p ψ ∧
    (S.hGamma + S.hGammaDagger) • S.typeC p ψ =
      (2 * (n : ℂ) - 2 * j - k + l - 1) • S.typeC p ψ ∧
    (S.hz * S.hDiracDagger) • S.typeC p ψ = ((n : ℂ) - j + l) • S.typeB p ψ ∧
    (S.hzDagger * S.hDirac) • S.typeC p ψ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_type h p

/-- **Action on type `D`** [BDeSS08b, §5, Proposition 15], items (i)–(viii), with
`|z|^{2p+2} ψ = A(p + 1, k, l, j)`. -/
theorem IsRefinedHSphericalMonogenic.typeD_action {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    S.hEuler • S.typeD p ψ = ((p : ℂ) + k + 1) • S.typeD p ψ ∧
    S.hEulerDagger • S.typeD p ψ = ((p : ℂ) + l + 1) • S.typeD p ψ ∧
    S.spinEuler • S.typeD p ψ = (j : ℂ) • S.typeD p ψ ∧
    S.hGamma • S.typeD p ψ = ((k : ℂ) + 2 * j) • S.typeD p ψ +
      ((k : ℂ) + j + ((p : ℂ) + 1) / 2) • S.typeA (p + 1) ψ ∧
    S.hGammaDagger • S.typeD p ψ = ((l : ℂ) - 2 * j + 2 * n) • S.typeD p ψ +
      (-(l : ℂ) + j - n - ((p : ℂ) + 1) / 2) • S.typeA (p + 1) ψ ∧
    (S.hGamma + S.hGammaDagger) • S.typeD p ψ = ((k : ℂ) + l + 2 * n) • S.typeD p ψ +
      ((k : ℂ) - l - n + 2 * j) • S.typeA (p + 1) ψ ∧
    (S.hz * S.hDiracDagger) • S.typeD p ψ = 0 ∧
    (S.hzDagger * S.hDirac) • S.typeD p ψ = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> herm_type h p

/-- **[BDeSS08b, §5, Corollary 5]**: `z ∂_z† z† ∂_z B = (j + k)(n − j + l) B` and
`z† ∂_z z ∂_z† C = (j + k)(n − j + l) C`. -/
theorem IsRefinedHSphericalMonogenic.typeB_typeC_eigen {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) (p : ℕ) :
    (S.hz * S.hDiracDagger * (S.hzDagger * S.hDirac)) • S.typeB p ψ =
      (((j : ℂ) + k) * ((n : ℂ) - j + l)) • S.typeB p ψ ∧
    (S.hzDagger * S.hDirac * (S.hz * S.hDiracDagger)) • S.typeC p ψ =
      (((j : ℂ) + k) * ((n : ℂ) - j + l)) • S.typeC p ψ := by
  obtain ⟨-, -, -, -, -, -, hB7, hB8⟩ := h.typeB_action p
  obtain ⟨-, -, -, -, -, -, hC7, hC8⟩ := h.typeC_action p
  constructor
  · rw [← smul_smul, hB8, smul_comm_complex, hC7, smul_smul, mul_comm]
  · rw [← smul_smul, hC7, smul_comm_complex, hB8, smul_smul, mul_comm]

/-- **[BDeSS08b, §5, Theorem 5]**: the numbers `(p, k, l, j)` of a nonzero `A(p, k, l, j)` are
combinations of its eigenvalues `a, b, c, d` for `E_z`, `E_{z†}`, `β`, `Γ_z + Γ_{z†}`. -/
theorem IsRefinedHSphericalMonogenic.typeA_numbers {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hA : S.typeA p ψ ≠ 0) {a b c d : ℂ}
    (ha : S.hEuler • S.typeA p ψ = a • S.typeA p ψ)
    (hb : S.hEulerDagger • S.typeA p ψ = b • S.typeA p ψ)
    (hc : S.spinEuler • S.typeA p ψ = c • S.typeA p ψ)
    (hd : (S.hGamma + S.hGammaDagger) • S.typeA p ψ = d • S.typeA p ψ) :
    (p : ℂ) = (a + b + d) / 2 ∧ (k : ℂ) = (a - b - d) / 2 ∧ (l : ℂ) = (b - a - d) / 2 ∧
      (j : ℂ) = c := by
  obtain ⟨h1, h2, h3, -, -, h6, -, -⟩ := h.typeA_action p
  have e1 := smul_left_injective ℂ hA (ha.symm.trans h1)
  have e2 := smul_left_injective ℂ hA (hb.symm.trans h2)
  have e3 := smul_left_injective ℂ hA (hc.symm.trans h3)
  have e4 := smul_left_injective ℂ hA (hd.symm.trans h6)
  refine ⟨?_, ?_, ?_, e3.symm⟩
  · linear_combination (-1 / 2 : ℂ) * e1 + (-1 / 2 : ℂ) * e2 + (-1 / 2 : ℂ) * e4
  · linear_combination (-1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 + (1 / 2 : ℂ) * e4
  · linear_combination (1 / 2 : ℂ) * e1 + (-1 / 2 : ℂ) * e2 + (1 / 2 : ℂ) * e4

/-- **[BDeSS08b, §5, Theorem 6]**, corrected: on a nonzero `B(p, k, l, j)` the eigenvalues
`a, b, c, d, e` of `E_z`, `E_{z†}`, `β`, `Γ_z`, `Γ_{z†}` give `j = c + 1`, `p + k = a − 1`,
`p + l = b`, while `d = a + 2c` and `e = −b` carry nothing more: `(p, k, l)` is determined only up to
`(p + 1, k − 1, l − 1)`. Printed: all four numbers determined. -/
theorem IsRefinedHSphericalMonogenic.typeB_numbers {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hB : S.typeB p ψ ≠ 0) {a b c d e : ℂ}
    (ha : S.hEuler • S.typeB p ψ = a • S.typeB p ψ)
    (hb : S.hEulerDagger • S.typeB p ψ = b • S.typeB p ψ)
    (hc : S.spinEuler • S.typeB p ψ = c • S.typeB p ψ)
    (hd : S.hGamma • S.typeB p ψ = d • S.typeB p ψ)
    (he : S.hGammaDagger • S.typeB p ψ = e • S.typeB p ψ) :
    (j : ℂ) = c + 1 ∧ (p : ℂ) + k = a - 1 ∧ (p : ℂ) + l = b ∧ d = a + 2 * c ∧ e = -b := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ := h.typeB_action p
  have e1 := smul_left_injective ℂ hB (ha.symm.trans h1)
  have e2 := smul_left_injective ℂ hB (hb.symm.trans h2)
  have e3 := smul_left_injective ℂ hB (hc.symm.trans h3)
  have e4 := smul_left_injective ℂ hB (hd.symm.trans h4)
  have e5 := smul_left_injective ℂ hB (he.symm.trans h5)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e3
  · linear_combination -e1
  · linear_combination -e2
  · linear_combination e4 - e1 - 2 * e3
  · linear_combination e5 + e2

/-- **[BDeSS08b, §5, Theorem 6]** for type `C`, corrected: on a nonzero `C(p, k, l, j)` the
eigenvalues give `j = c − 1`, `p + k = a`, `p + l = b − 1`, while `d = −a` and `e = 2n − 2c + b`. -/
theorem IsRefinedHSphericalMonogenic.typeC_numbers {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hC : S.typeC p ψ ≠ 0) {a b c d e : ℂ}
    (ha : S.hEuler • S.typeC p ψ = a • S.typeC p ψ)
    (hb : S.hEulerDagger • S.typeC p ψ = b • S.typeC p ψ)
    (hc : S.spinEuler • S.typeC p ψ = c • S.typeC p ψ)
    (hd : S.hGamma • S.typeC p ψ = d • S.typeC p ψ)
    (he : S.hGammaDagger • S.typeC p ψ = e • S.typeC p ψ) :
    (j : ℂ) = c - 1 ∧ (p : ℂ) + k = a ∧ (p : ℂ) + l = b - 1 ∧ d = -a ∧ e = 2 * n - 2 * c + b := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, -⟩ := h.typeC_action p
  have e1 := smul_left_injective ℂ hC (ha.symm.trans h1)
  have e2 := smul_left_injective ℂ hC (hb.symm.trans h2)
  have e3 := smul_left_injective ℂ hC (hc.symm.trans h3)
  have e4 := smul_left_injective ℂ hC (hd.symm.trans h4)
  have e5 := smul_left_injective ℂ hC (he.symm.trans h5)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linear_combination -e3
  · linear_combination -e1
  · linear_combination -e2
  · linear_combination e4 + e1
  · linear_combination e5 + 2 * e3 - e2

/-- **[BDeSS08b, §5, Theorem 7]**: `D(p, k, l, j)` is an eigenvector of `E_z`, `E_{z†}`, `β`,
`z ∂_z†`, `z† ∂_z` with eigenvalues `p + k + 1`, `p + l + 1`, `j`, `0`, `0`, which see `(p, k, l)`
only through `p + k`, `p + l`; when `D` and `A(p + 1)` are linearly independent, the coefficients
`d₁, d₂` of `(Γ_z + Γ_{z†}) D = d₁ D + d₂ A(p + 1)` with the eigenvalues `a, b, c` of `E_z`,
`E_{z†}`, `β` give `k = (a − b + d₁ − 2n)/2`, `l = (b − a + d₁ − 2n)/2`, `p = a − 1 − k`, `j = c`. -/
theorem IsRefinedHSphericalMonogenic.typeD_numbers {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ}
    (hind : LinearIndependent ℂ ![S.typeD p ψ, S.typeA (p + 1) ψ]) {a b c d₁ d₂ : ℂ}
    (ha : S.hEuler • S.typeD p ψ = a • S.typeD p ψ)
    (hb : S.hEulerDagger • S.typeD p ψ = b • S.typeD p ψ)
    (hc : S.spinEuler • S.typeD p ψ = c • S.typeD p ψ)
    (hd : (S.hGamma + S.hGammaDagger) • S.typeD p ψ = d₁ • S.typeD p ψ + d₂ • S.typeA (p + 1) ψ) :
    (S.hz * S.hDiracDagger) • S.typeD p ψ = 0 ∧ (S.hzDagger * S.hDirac) • S.typeD p ψ = 0 ∧
    (k : ℂ) = (a - b + d₁ - 2 * n) / 2 ∧ (l : ℂ) = (b - a + d₁ - 2 * n) / 2 ∧
    (p : ℂ) = a - 1 - k ∧ (j : ℂ) = c := by
  obtain ⟨h1, h2, h3, -, -, h6, h7, h8⟩ := h.typeD_action p
  have hD : S.typeD p ψ ≠ 0 := by simpa using hind.ne_zero 0
  have e1 := smul_left_injective ℂ hD (ha.symm.trans h1)
  have e2 := smul_left_injective ℂ hD (hb.symm.trans h2)
  have e3 := smul_left_injective ℂ hD (hc.symm.trans h3)
  have h0 : (d₁ - ((k : ℂ) + l + 2 * n)) • S.typeD p ψ +
      (d₂ - ((k : ℂ) - l - n + 2 * j)) • S.typeA (p + 1) ψ = 0 := by
    have := hd.symm.trans h6
    rw [sub_smul, sub_smul, sub_add_sub_comm, this]
    abel
  have e4 := sub_eq_zero.1 ((LinearIndependent.pair_iff.1 hind) _ _ h0).1
  refine ⟨h7, h8, ?_, ?_, ?_, e3.symm⟩
  · linear_combination (-1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2 + (-1 / 2 : ℂ) * e4
  · linear_combination (1 / 2 : ℂ) * e1 + (-1 / 2 : ℂ) * e2 + (-1 / 2 : ℂ) * e4
  · linear_combination -e1

/-! ### Type `D` is not an eigenvector of `Γ_z`, `Γ_{z†}` -/

variable (S) in
/-- `z (z ∧ z†) = −½ |z|² z`. -/
theorem hz_mul_hWedge : S.hz * S.hWedge = (-(1 / 2 : ℂ)) • (S.hNormSq * S.hz) := by
  have hw : S.hzDagger * S.hz = S.hNormSq - S.hz * S.hzDagger := by
    rw [← S.hz_mul_hzDagger_add]; abel
  rw [hWedge, mul_smul_comm, mul_sub, ← mul_assoc, S.hz_mul_hz, zero_mul, hw, mul_sub,
    ← mul_assoc S.hz S.hz, S.hz_mul_hz, zero_mul, sub_zero, S.hz_mul_hNormSq]
  module

variable (S) in
/-- `z† (z ∧ z†) = ½ |z|² z†`. -/
private theorem hzDagger_mul_hWedge : S.hzDagger * S.hWedge = (1 / 2 : ℂ) • (S.hNormSq * S.hzDagger) := by
  have hw : S.hz * S.hzDagger = S.hNormSq - S.hzDagger * S.hz := by
    rw [← S.hz_mul_hzDagger_add]; abel
  rw [hWedge, mul_smul_comm, mul_sub, hw, mul_sub, ← mul_assoc S.hzDagger S.hzDagger,
    S.hzDagger_mul_hzDagger, zero_mul]
  simp only [sub_zero]
  rw [S.hzDagger_mul_hNormSq]

variable (S) in
/-- `z D(p) = −½ B(p + 1)`. -/
theorem hz_smul_typeD (p : ℕ) (ψ : M) :
    S.hz • S.typeD p ψ = (-(1 / 2 : ℂ)) • S.typeB (p + 1) ψ := by
  rw [typeD, typeB, S.smul_pow_of_commute S.hz_mul_hNormSq, ← mul_smul S.hz S.hWedge, S.hz_mul_hWedge,
    smul_assoc, mul_smul, pow_succ, mul_smul, smul_comm_complex]

variable (S) in
/-- `z† D(p) = ½ C(p + 1)`. -/
private theorem hzDagger_smul_typeD (p : ℕ) (ψ : M) :
    S.hzDagger • S.typeD p ψ = (1 / 2 : ℂ) • S.typeC (p + 1) ψ := by
  rw [typeD, typeC, S.smul_pow_of_commute S.hzDagger_mul_hNormSq, ← mul_smul S.hzDagger S.hWedge,
    S.hzDagger_mul_hWedge, smul_assoc, mul_smul, pow_succ, mul_smul, smul_comm_complex]

variable (S) in
omit [Module ℂ M] [IsScalarTower ℂ R M] in
/-- `z A(p) = B(p)`. -/
private theorem hz_smul_typeA (p : ℕ) (ψ : M) : S.hz • S.typeA p ψ = S.typeB p ψ := by
  rw [typeA, typeB, S.smul_pow_of_commute S.hz_mul_hNormSq]

variable (S) in
omit [Module ℂ M] [IsScalarTower ℂ R M] in
/-- `z† A(p) = C(p)`. -/
private theorem hzDagger_smul_typeA (p : ℕ) (ψ : M) : S.hzDagger • S.typeA p ψ = S.typeC p ψ := by
  rw [typeA, typeC, S.smul_pow_of_commute S.hzDagger_mul_hNormSq]

/-- If `K A(p + 1) = c D(p)` with `B(p + 1) ≠ 0` and `C(p + 1) ≠ 0` then `K = 0`: `z` and `z†` take
`D(p)` to `−½ B(p + 1)` and `½ C(p + 1)`. -/
private theorem eq_zero_of_typeA_eq_smul_typeD {ψ : M} {p : ℕ} (hB : S.typeB (p + 1) ψ ≠ 0)
    (hC : S.typeC (p + 1) ψ ≠ 0) {K c : ℂ} (h : K • S.typeA (p + 1) ψ = c • S.typeD p ψ) :
    K = 0 := by
  have h1 := congrArg (S.hz • ·) h
  have h2 := congrArg (S.hzDagger • ·) h
  simp only [smul_comm_complex, S.hz_smul_typeA, S.hz_smul_typeD, S.hzDagger_smul_typeA,
    S.hzDagger_smul_typeD, smul_smul] at h1 h2
  have e1 := smul_left_injective ℂ hB h1
  have e2 := smul_left_injective ℂ hC h2
  linear_combination (1 / 2 : ℂ) * e1 + (1 / 2 : ℂ) * e2

/-- **`D(p, k, l, j)` is not an eigenvector of `Γ_z`** when `B(p + 1)` and `C(p + 1)` are nonzero
[BDeSS05c, Theorem 5.7]: `Γ_z D = (k + 2j) D + (k + j + (p + 1)/2) A(p + 1)` with
`k + j + (p + 1)/2 ≠ 0`. -/
theorem IsRefinedHSphericalMonogenic.typeD_hGamma_ne {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hB : S.typeB (p + 1) ψ ≠ 0)
    (hC : S.typeC (p + 1) ψ ≠ 0) (c : ℂ) : S.hGamma • S.typeD p ψ ≠ c • S.typeD p ψ := by
  intro hc
  have hK := S.eq_zero_of_typeA_eq_smul_typeD hB hC (K := (k : ℂ) + j + ((p : ℂ) + 1) / 2)
    (c := c - ((k : ℂ) + 2 * j)) (by rw [sub_smul c, ← hc, (h.typeD_action p).2.2.2.1]; abel)
  have : ((2 * k + 2 * j + p + 1 : ℕ) : ℂ) = 0 := by push_cast; linear_combination 2 * hK
  exact absurd (Nat.cast_eq_zero.1 this) (by omega)

/-- **`D(p, k, l, j)` is not an eigenvector of `Γ_{z†}`** when `B(p + 1)`, `C(p + 1)` are nonzero
and `−l + j − n − (p + 1)/2 ≠ 0` [BDeSS05c, Theorem 5.7]. -/
theorem IsRefinedHSphericalMonogenic.typeD_hGammaDagger_ne {ψ : M} {k l j : ℕ}
    (h : S.IsRefinedHSphericalMonogenic ψ k l j) {p : ℕ} (hB : S.typeB (p + 1) ψ ≠ 0)
    (hC : S.typeC (p + 1) ψ ≠ 0) (hK : -(l : ℂ) + j - n - ((p : ℂ) + 1) / 2 ≠ 0) (c : ℂ) :
    S.hGammaDagger • S.typeD p ψ ≠ c • S.typeD p ψ := by
  intro hc
  exact hK (S.eq_zero_of_typeA_eq_smul_typeD hB hC (c := c - ((l : ℂ) - 2 * j + 2 * n))
    (by rw [sub_smul c, ← hc, (h.typeD_action p).2.2.2.2.1]; abel))

/-- `D(p) = 0` gives `B(p + 1) = 0`. -/
theorem typeB_succ_eq_zero_of_typeD {ψ : M} {p : ℕ} (h : S.typeD p ψ = 0) :
    S.typeB (p + 1) ψ = 0 := by
  have := S.hz_smul_typeD p ψ
  rw [h, smul_zero] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (by norm_num)

/-! ### Lemmas 24–25: cancelling `|z|²` -/

variable (S) in
/-- `z z† z z† = |z|² z z†`. -/
private theorem hz_hzDagger_mul_self :
    S.hz * S.hzDagger * (S.hz * S.hzDagger) = S.hNormSq * (S.hz * S.hzDagger) := by
  have hw : S.hzDagger * S.hz = S.hNormSq - S.hz * S.hzDagger := by
    rw [← S.hz_mul_hzDagger_add]; abel
  rw [show S.hz * S.hzDagger * (S.hz * S.hzDagger) = S.hz * (S.hzDagger * S.hz) * S.hzDagger by
    simp only [mul_assoc], hw, mul_sub, sub_mul, ← mul_assoc, S.hz_mul_hz]
  simp only [zero_mul, sub_zero]
  rw [S.hz_mul_hNormSq, mul_assoc]

variable (S) in
/-- `z† z z† z = |z|² z† z`. -/
private theorem hzDagger_hz_mul_self :
    S.hzDagger * S.hz * (S.hzDagger * S.hz) = S.hNormSq * (S.hzDagger * S.hz) := by
  have hw : S.hz * S.hzDagger = S.hNormSq - S.hzDagger * S.hz := by
    rw [← S.hz_mul_hzDagger_add]; abel
  rw [show S.hzDagger * S.hz * (S.hzDagger * S.hz) = S.hzDagger * (S.hz * S.hzDagger) * S.hz by
    simp only [mul_assoc], hw, mul_sub, sub_mul, ← mul_assoc, S.hzDagger_mul_hzDagger]
  simp only [zero_mul, sub_zero]
  rw [S.hzDagger_mul_hNormSq, mul_assoc]

variable (S) in
/-- `(z z†)^{p+1} = |z|^{2p} z z†`. -/
theorem hz_hzDagger_pow_succ (p : ℕ) :
    (S.hz * S.hzDagger) ^ (p + 1) = S.hNormSq ^ p * (S.hz * S.hzDagger) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ih, mul_assoc, S.hz_hzDagger_mul_self, ← mul_assoc, ← pow_succ]

variable (S) in
/-- `(z† z)^{p+1} = |z|^{2p} z† z`. -/
theorem hzDagger_hz_pow_succ (p : ℕ) :
    (S.hzDagger * S.hz) ^ (p + 1) = S.hNormSq ^ p * (S.hzDagger * S.hz) := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ih, mul_assoc, S.hzDagger_hz_mul_self, ← mul_assoc, ← pow_succ]

omit [Module ℂ M] [IsScalarTower ℂ R M] in
private theorem hNormSq_pow_injective (hN : ∀ v : M, S.hNormSq • v = 0 → v = 0) (p : ℕ) {v : M}
    (h : S.hNormSq ^ p • v = 0) : v = 0 := by
  induction p generalizing v with
  | zero => simpa using h
  | succ p ih => exact hN v (ih (by rw [← mul_smul, ← pow_succ]; exact h))

omit [Module ℂ M] [IsScalarTower ℂ R M] in
/-- From `z z† P + z† z Q = 0`: `|z|² z† P = 0` and `|z|² z Q = 0`. -/
private theorem eq_zero_of_hz_hzDagger_add (hN : ∀ v : M, S.hNormSq • v = 0 → v = 0) {P Q : M}
    (h : (S.hz * S.hzDagger) • P + (S.hzDagger * S.hz) • Q = 0) :
    S.hzDagger • P = 0 ∧ S.hz • Q = 0 := by
  constructor
  · refine hN _ ?_
    have := congrArg (S.hzDagger • ·) h
    simp only [smul_add, smul_zero, ← mul_smul, ← mul_assoc, S.hzDagger_mul_hzDagger, zero_mul,
      zero_smul, add_zero] at this
    rw [show S.hzDagger * S.hz * S.hzDagger = S.hNormSq * S.hzDagger by
      rw [show S.hzDagger * S.hz = S.hNormSq - S.hz * S.hzDagger by
        rw [← S.hz_mul_hzDagger_add]; abel, sub_mul, mul_assoc, S.hzDagger_mul_hzDagger, mul_zero,
        sub_zero], mul_smul] at this
    exact this
  · refine hN _ ?_
    have := congrArg (S.hz • ·) h
    simp only [smul_add, smul_zero, ← mul_smul, ← mul_assoc, S.hz_mul_hz, zero_mul,
      zero_smul, zero_add] at this
    rw [show S.hz * S.hzDagger * S.hz = S.hNormSq * S.hz by
      rw [show S.hz * S.hzDagger = S.hNormSq - S.hzDagger * S.hz by
        rw [← S.hz_mul_hzDagger_add]; abel, sub_mul, mul_assoc, S.hz_mul_hz, mul_zero,
        sub_zero], mul_smul] at this
    exact this

omit [Module ℂ M] [IsScalarTower ℂ R M] in
/-- **[BDeSS08b, Lemma 24]**: for `p ≥ 1`, `(z z†)ᵖ P + (z† z)ᵖ Q = 0` gives `z† P = 0` and
`z Q = 0`, when `|z|²` is injective. -/
theorem eq_zero_of_hz_hzDagger_pow_add (hN : ∀ v : M, S.hNormSq • v = 0 → v = 0) {P Q : M}
    (p : ℕ) (h : (S.hz * S.hzDagger) ^ (p + 1) • P + (S.hzDagger * S.hz) ^ (p + 1) • Q = 0) :
    S.hzDagger • P = 0 ∧ S.hz • Q = 0 := by
  rw [S.hz_hzDagger_pow_succ, S.hzDagger_hz_pow_succ, mul_smul (S.hNormSq ^ p),
    mul_smul (S.hNormSq ^ p), ← smul_add] at h
  exact eq_zero_of_hz_hzDagger_add hN (hNormSq_pow_injective hN p h)

omit [Module ℂ M] [IsScalarTower ℂ R M] in
/-- **[BDeSS08b, Lemma 25]**: `z†(z z†)ᵖ P + z (z† z)ᵖ Q = 0` gives `z† P = 0` and `z Q = 0`,
when `|z|²` is injective. -/
theorem eq_zero_of_hzDagger_hz_hzDagger_pow_add (hN : ∀ v : M, S.hNormSq • v = 0 → v = 0)
    {P Q : M} (p : ℕ)
    (h : (S.hzDagger * (S.hz * S.hzDagger) ^ p) • P + (S.hz * (S.hzDagger * S.hz) ^ p) • Q = 0) :
    S.hzDagger • P = 0 ∧ S.hz • Q = 0 := by
  have h1 := congrArg (S.hz • ·) h
  have h2 := congrArg (S.hzDagger • ·) h
  simp only [smul_add, smul_zero, ← mul_smul, ← mul_assoc, S.hz_mul_hz,
    S.hzDagger_mul_hzDagger, zero_mul, zero_smul, add_zero, zero_add] at h1 h2
  rw [← pow_succ', S.hz_hzDagger_pow_succ, mul_smul] at h1
  rw [← pow_succ', S.hzDagger_hz_pow_succ, mul_smul] at h2
  have hP := (eq_zero_of_hz_hzDagger_add (P := P) (Q := 0) hN
    (by rw [hNormSq_pow_injective hN p h1, smul_zero, zero_add])).1
  have hQ := (eq_zero_of_hz_hzDagger_add (P := 0) (Q := Q) hN
    (by rw [hNormSq_pow_injective hN p h2, smul_zero, add_zero])).2
  exact ⟨hP, hQ⟩

end Module

end DiracWeylSystem

end ClassicalAnalysis
