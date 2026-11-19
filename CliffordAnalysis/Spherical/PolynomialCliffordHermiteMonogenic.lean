/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.MonogenicOperatorDecomposition
public import CliffordAnalysis.Spherical.HermiteCompleteness
public import ClassicalAnalysis.DiracWeyl.DiracWeylEulerLadder

/-!
# Polynomial Clifford–Hermite-monogenic operators

[BDeSS06c, §§3–4].  On the real Clifford polynomials `𝒫`, the partial derivatives `∂ⱼ`, the
coordinates `xⱼ` and the left multiplications `eⱼ` form a Dirac–Weyl system
(`polynomialDiracWeyl`, `ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`), whose `∂`, `x`, `E`, `Γ` are
the library's `polynomialDirac`, `polynomialPosition`, `polynomialEuler`, `polynomialAngular`
(`polynomialDiracWeyl_dirac`, `polynomialDiracWeyl_pos`, `polynomialDiracWeyl_euler`,
`polynomialDiracWeyl_gamma`).

* `polynomialAngular_commute_laplacian_euler` — `Γ` commutes with `Δ` and `E`;
  `cliffordFischerInner_cliffordFischerPiece_eq_zero` (`Spherical/MonogenicOperatorDecomposition.lean`)
  — the pieces `M_{s,k} = xˢ M⁺_ℓ(k)` are pairwise Fischer-orthogonal;
* `cliffordHermitePolyPiece` — `H_{s,k} = H_{s,m,k} M⁺_ℓ(k) = (x − ∂)ˢ M⁺_ℓ(k)`;
  `iSup_cliffordHermitePolyPiece` — `𝒫 = ∑_{s,k} H_{s,k}`, `m ≥ 1`;
* `angular_cliffordHermite`, `pchOperator_cliffordHermite` — **Proposition 3.1**:
  `Γ(H_{s,m,k} P_k) = ψ_{s,k} H_{s,m,k} P_k` with `ψ_{s,k} = −k` (`s` even), `m − 1 + k` (`s` odd),
  and `(∂² + E)(H_{s,m,k} P_k) = (s + k) H_{s,m,k} P_k`;
* `pchOperator_commute_angular` — **Proposition 3.2**, `[∂² + E, Γ] = 0`;
* `isJointEigenDecomposition_cliffordHermitePoly` — `𝒫 = ⨁ H_{s,k}`, the `H_{s,k}` the joint
  eigenspaces of `∂² + E` and `Γ` with distinct eigenvalues, `m ≥ 1`;
  `isInternal_cliffordHermitePolyPiece` — the basis property, by a proof that does not pass through
  the Clifford–Hermite functions, as the second proof `isInternal_cliffordHermitePolyPiece_of_jointEigen`
  (`IndependentProofs/CliffordHermitePolynomialBasis.lean`) does;
* `pchMonogenic`, `pchAntiMonogenic` — **`φ⁺_{λ,κ}`, `φ⁻_{λ,κ}`** (Definition 4.1), the ladders
  and reflected ladders (`ClassicalAnalysis/Operator/ReflectedLadderOperators.lean`) of `∂² + E`, `Γ`,
  `c = m − 1`;
* `pchOperator_mem_pchMonogenic`, `polynomialAngular_mem_pchMonogenic`,
  `polynomialAngular_mul_position`, `polynomialAngular_mul_dirac`,
  `polynomialDirac_mem_pchAntiMonogenic`, `polynomialPosition_not_mem_pch` — **Remark 4.1**, the
  last through `[∂² + E, x] = x − 2∂` (`pchOperator_comm_position`);
  `cliffordHermiteStep_mem_pchAntiMonogenic` — **Lemma 5.2**, `x − ∂ ∈ φ⁻_{1,0}`;
* `pchMonogenic_mul`, `pchAntiMonogenic_mul`, `pchMonogenic_mul_pchAntiMonogenic` —
  **Proposition 4.1**;
* `pchMonogenic_mem_iSup`, `pchAntiMonogenic_mem_iSup`, `exists_pch_mapsTo` —
  **Proposition 4.2**;
* `exists_pchm_decomposition` — **Theorem 4.1**, the PCHM-decomposition.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The Dirac–Weyl system of the Clifford polynomials -/

variable (m) in
/-- **`∂ⱼ`, `xⱼ`, `eⱼ` on the Clifford polynomials** as a Dirac–Weyl system. -/
def polynomialDiracWeyl : DiracWeylSystem (Module.End ℝ (CliffordPolynomial m)) m where
  D i := (polynomialPartialDerivative i).restrictScalars ℝ
  X i := (polynomialCoordinateMultiplication i).restrictScalars ℝ
  G i := leftCliffordMulRealLinear (euclideanCliffordGenerator i)
  D_comm i j := LinearMap.ext fun f => polynomialPartialDerivative_comm_apply i j f
  X_comm i j := LinearMap.ext fun f => polynomialCoordinateMultiplication_comm_apply i j f
  D_X i j := LinearMap.ext fun f => by
    rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp]
    change polynomialPartialDerivative i (polynomialCoordinateMultiplication j f) = _
    rw [polynomialPartialDerivative_coordinateMultiplication_apply]
    split_ifs <;> simp
  G_D i j := LinearMap.ext fun f => ((polynomialPartialDerivative j).map_smul _ f).symm
  G_X i j := LinearMap.ext fun f => ((polynomialCoordinateMultiplication j).map_smul _ f).symm
  G_sq i := LinearMap.ext fun f => by
    change euclideanCliffordGenerator i • euclideanCliffordGenerator i • f = -f
    rw [smul_smul, euclideanCliffordGenerator_sq, neg_smul, one_smul]
  G_anticomm i j h := LinearMap.ext fun f => by
    change euclideanCliffordGenerator i • euclideanCliffordGenerator j • f =
      -(euclideanCliffordGenerator j • euclideanCliffordGenerator i • f)
    rw [smul_smul, smul_smul, ← neg_smul,
      eq_neg_of_add_eq_zero_left (euclideanCliffordGenerator_anticommute h)]

theorem polynomialDiracWeyl_G_apply (i : Fin m) (f : CliffordPolynomial m) :
    (polynomialDiracWeyl m).G i f = euclideanCliffordGenerator i • f := rfl

theorem polynomialDiracWeyl_X_apply (i : Fin m) (f : CliffordPolynomial m) :
    (polynomialDiracWeyl m).X i f = polynomialCoordinateMultiplication i f := rfl

theorem polynomialDiracWeyl_D_apply (i : Fin m) (f : CliffordPolynomial m) :
    (polynomialDiracWeyl m).D i f = polynomialPartialDerivative i f := rfl

/-- The system's `∂ = ∑ eᵢ∂ᵢ` is the Dirac operator. -/
theorem polynomialDiracWeyl_dirac : (polynomialDiracWeyl m).dirac = polynomialDiracLinearMap :=
  rfl

/-- The system's `x = ∑ eᵢxᵢ` is the position operator. -/
theorem polynomialDiracWeyl_pos : (polynomialDiracWeyl m).pos = polynomialPositionLinearMap :=
  rfl

/-- The system's `E = ∑ xᵢ∂ᵢ` is the Euler operator. -/
theorem polynomialDiracWeyl_euler : (polynomialDiracWeyl m).euler = polynomialEulerRealEnd m :=
  LinearMap.ext fun f => by
    change (∑ i, (polynomialDiracWeyl m).X i * (polynomialDiracWeyl m).D i) f = polynomialEuler f
    rw [polynomialEuler_eq_sum, LinearMap.sum_apply]
    rfl

/-- The system's `Γ = −∑_{i<j} eᵢeⱼ(xᵢ∂ⱼ − xⱼ∂ᵢ)` is the angular Dirac operator `Γ = −x∂ − E`. -/
theorem polynomialDiracWeyl_gamma : (polynomialDiracWeyl m).gamma = polynomialAngularLinearMap := by
  rw [DiracWeylSystem.gamma_eq_neg_pos_mul_dirac_sub_euler, polynomialDiracWeyl_euler]
  refine LinearMap.ext fun f => ?_
  rw [polynomialAngularLinearMap_apply, polynomialAngular, LinearMap.sub_apply, LinearMap.neg_apply,
    mul_apply_eq_comp, polynomialDiracWeyl_pos, polynomialDiracWeyl_dirac,
    polynomialDiracLinearMap_apply]
  rfl

/-- `x − ∂` is the Clifford–Hermite step. -/
theorem polynomialDiracWeyl_pos_sub_dirac :
    (polynomialDiracWeyl m).pos - (polynomialDiracWeyl m).dirac = cliffordHermiteStep m :=
  rfl

/-- **`Γ` commutes with the Laplacian `Δ = ∑ ∂ⱼ²` and with `E`.** -/
theorem polynomialAngular_commute_laplacian_euler :
    Commute polynomialAngularLinearMap (polynomialDiracWeyl m).laplacian ∧
      Commute polynomialAngularLinearMap (polynomialEulerRealEnd m) := by
  rw [← polynomialDiracWeyl_gamma, ← polynomialDiracWeyl_euler]
  exact ⟨(polynomialDiracWeyl m).gamma_commute_laplacian,
    (polynomialDiracWeyl m).gamma_commute_euler⟩

/-! ## `∂² + E` and the spaces `H_{s,k}` -/

variable (m) in
/-- **`∂² + E`** on the Clifford polynomials. -/
abbrev pchOperator : Module.End ℝ (CliffordPolynomial m) := (polynomialDiracWeyl m).diracSqEuler

theorem pchOperator_apply (f : CliffordPolynomial m) :
    pchOperator m f = polynomialDirac (polynomialDirac f) + polynomialEuler f := by
  change ((polynomialDiracWeyl m).dirac * (polynomialDiracWeyl m).dirac +
    (polynomialDiracWeyl m).euler) f = _
  rw [polynomialDiracWeyl_euler, polynomialDiracWeyl_dirac, LinearMap.add_apply,
    mul_apply_eq_comp, polynomialDiracLinearMap_apply, polynomialDiracLinearMap_apply]
  rfl

/-- **Proposition 3.2: `[∂² + E, Γ] = 0`.** -/
theorem pchOperator_commute_angular :
    pchOperator m * polynomialAngularLinearMap = polynomialAngularLinearMap * pchOperator m := by
  rw [← polynomialDiracWeyl_gamma]
  exact (polynomialDiracWeyl m).diracSqEuler_commute_gamma.eq

variable (m) in
/-- **`H_{s,k} = {H_{s,m,k} P : P ∈ M⁺_ℓ(k)}`**, `H_{s,m,k} P = (x − ∂)ˢ P`. -/
def cliffordHermitePolyPiece (i : ℕ × ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  (homogeneousMonogenicSubmodule m i.2).map (cliffordHermiteStep m ^ i.1)

theorem cliffordHermite_mem_cliffordHermitePolyPiece {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordHermite s P ∈ cliffordHermitePolyPiece m (s, k) :=
  ⟨P, hP, rfl⟩

/-- **`𝒫 = ∑_{s,k} H_{s,k}`**, `m ≥ 1`. -/
theorem iSup_cliffordHermitePolyPiece (hm : 0 < m) : ⨆ i, cliffordHermitePolyPiece m i = ⊤ := by
  rw [eq_top_iff, ← span_cliffordHermiteSet hm, Submodule.span_le]
  rintro _ ⟨s, k, M, hM, rfl⟩
  exact Submodule.mem_iSup_of_mem (s, k) (cliffordHermite_mem_cliffordHermitePolyPiece hM)

/-- The eigenvalue `ψ_{s,k}` of `Γ` on `H_{s,k}`: `−k` for even `s`, `m − 1 + k` for odd `s`. -/
theorem cliffordFischerEigen_snd_cast (i : ℕ × ℕ) :
    (((cliffordFischerEigen m i).2 : ℤ) : ℝ) = if Even i.1 then -(i.2 : ℝ) else (m : ℝ) - 1 + i.2 := by
  unfold cliffordFischerEigen
  by_cases hs : Even i.1
  · simp [Nat.even_iff.1 hs, hs]
  · simp [show ¬ i.1 % 2 = 0 from fun h => hs (Nat.even_iff.2 h), hs]

/-- The step `x − ∂` acts on the joint eigenvalues by `(c, ψ) ↦ (c + 1, m − 1 − ψ)`. -/
theorem cliffordHermiteStep_eigen {v : CliffordPolynomial m} {c ψ : ℝ}
    (h₁ : pchOperator m v = c • v) (h₂ : polynomialAngularLinearMap v = ψ • v) :
    pchOperator m (cliffordHermiteStep m v) = (c + 1) • cliffordHermiteStep m v ∧
      polynomialAngularLinearMap (cliffordHermiteStep m v) =
        ((m : ℝ) - 1 - ψ) • cliffordHermiteStep m v := by
  constructor
  · have := congrArg (fun L : Module.End ℝ (CliffordPolynomial m) => L v)
      (polynomialDiracWeyl m).diracSqEuler_mul_pos_sub_dirac
    rw [polynomialDiracWeyl_pos_sub_dirac] at this
    simp only [mul_apply_eq_comp, LinearMap.add_apply] at this
    rw [this, h₁, map_smul, add_smul, one_smul]
  · have := congrArg (fun L : Module.End ℝ (CliffordPolynomial m) => L v)
      (polynomialDiracWeyl m).gamma_mul_pos_sub_dirac
    rw [polynomialDiracWeyl_pos_sub_dirac, polynomialDiracWeyl_gamma] at this
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, natCast_apply_eq_smul,
      one_apply_eq_self] at this
    rw [this, h₂, map_sub, map_sub, map_nsmul, map_smul, ← Nat.cast_smul_eq_nsmul ℝ]
    module

/-- **Proposition 3.1**, jointly: `(∂² + E)(H_{s,m,k} P_k) = (s + k) H_{s,m,k} P_k` and
`Γ(H_{s,m,k} P_k) = ψ_{s,k} H_{s,m,k} P_k`. -/
theorem cliffordHermite_eigen {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    pchOperator m (cliffordHermite s P) = ((s + k : ℕ) : ℝ) • cliffordHermite s P ∧
      polynomialAngularLinearMap (cliffordHermite s P) =
        (if Even s then -(k : ℝ) else (m : ℝ) - 1 + k) • cliffordHermite s P := by
  have hP' := (mem_homogeneousMonogenicSubmodule _).1 hP
  induction s with
  | zero =>
    simp only [cliffordHermite_zero, zero_add, Even.zero, ite_true]
    refine ⟨?_, ?_⟩
    · rw [pchOperator_apply, hP'.2, polynomialEuler_eq_nsmul_of_mem_homogeneous hP'.1]
      have h0 : polynomialDirac (0 : CliffordPolynomial m) = 0 := by
        rw [← polynomialDiracLinearMap_apply, map_zero]
      rw [h0, zero_add, Nat.cast_smul_eq_nsmul]
    · rw [polynomialAngularLinearMap_apply, polynomialAngular_of_homogeneous_monogenic hP'.1 hP'.2]
  | succ s ih =>
    have hs : cliffordHermite (s + 1) P = cliffordHermiteStep m (cliffordHermite s P) := by
      rw [cliffordHermite, pow_succ', mul_apply_eq_comp]; rfl
    obtain ⟨h1, h2⟩ := cliffordHermiteStep_eigen ih.1 ih.2
    rw [hs]
    refine ⟨by rw [h1]; push_cast; ring_nf, ?_⟩
    rw [h2]
    congr 1
    by_cases he : Even s
    · simp only [he, ite_true, show ¬ Even (s + 1) from Nat.not_even_iff_odd.2 he.add_one,
        ite_false]; ring
    · simp only [he, ite_false, show Even (s + 1) from (Nat.not_even_iff_odd.1 he).add_one,
        ite_true]; ring

/-- **Proposition 3.1 (i)**: `Γ(H_{s,m,k} P_k) = ψ_{s,k} H_{s,m,k} P_k`, `ψ_{s,k} = −k` for even
`s`, `m − 1 + k` for odd `s`. -/
theorem angular_cliffordHermite {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    polynomialAngular (cliffordHermite s P) =
      (if Even s then -(k : ℝ) else (m : ℝ) - 1 + k) • cliffordHermite s P :=
  (polynomialAngularLinearMap_apply _).symm.trans (cliffordHermite_eigen hP s).2

/-- **Proposition 3.1 (ii)**: `(∂² + E)(H_{s,m,k} P_k) = (s + k) H_{s,m,k} P_k`. -/
theorem pchOperator_cliffordHermite {k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite s P)) +
        polynomialEuler (cliffordHermite s P) =
      ((s + k : ℕ) : ℝ) • cliffordHermite s P := by
  rw [← pchOperator_apply]; exact (cliffordHermite_eigen hP s).1

/-- **The `H_{s,k}` are the joint eigenspaces of `∂² + E` (eigenvalue `s + k`) and `Γ` (`ψ_{s,k}`),
with distinct eigenvalues, and `𝒫 = ⨁ H_{s,k}`**, `m ≥ 1`. -/
theorem isJointEigenDecomposition_cliffordHermitePoly (hm : 0 < m) :
    IsJointEigenDecomposition (pchOperator m) polynomialAngularLinearMap
      (cliffordHermitePolyPiece m) (cliffordFischerEigen m) where
  comm := pchOperator_commute_angular
  top := iSup_cliffordHermitePolyPiece hm
  eigen₁ i v hv := by
    obtain ⟨P, hP, rfl⟩ := hv
    change pchOperator m (cliffordHermite i.1 P) = _
    rw [(cliffordHermite_eigen hP i.1).1, cliffordFischerEigen]
    push_cast; rfl
  eigen₂ i v hv := by
    obtain ⟨P, hP, rfl⟩ := hv
    change polynomialAngularLinearMap (cliffordHermite i.1 P) = _
    rw [(cliffordHermite_eigen hP i.1).2, cliffordFischerEigen_snd_cast]
    rfl
  inj := cliffordFischerEigen_injective hm

/-- **The `H_{s,m,k} P`, `P ∈ M⁺_ℓ(k)`, form a basis of `𝒫`**: `𝒫 = ⨁ H_{s,k}`, `m ≥ 1`. -/
theorem isInternal_cliffordHermitePolyPiece (hm : 0 < m) :
    DirectSum.IsInternal (cliffordHermitePolyPiece m) :=
  (isJointEigenDecomposition_cliffordHermitePoly hm).isInternal

/-! ## PCH-monogenic and PCH-anti-monogenic operators -/

variable (m) in
/-- **`φ⁺_{λ,κ}`**: `[∂² + E, A] = λA` and `[Γ, A] = κA`. -/
def pchMonogenic (a b : ℝ) : Set (Module.End ℝ (CliffordPolynomial m)) :=
  {A | IsLadder (pchOperator m) polynomialAngularLinearMap A a b}

variable (m) in
/-- **`φ⁻_{λ,κ}`**: `[∂² + E, B] = λB` and `ΓB = B(m − 1 − Γ) + κB`. -/
def pchAntiMonogenic (a b : ℝ) : Set (Module.End ℝ (CliffordPolynomial m)) :=
  {B | IsReflectedLadder (pchOperator m) polynomialAngularLinearMap ((m : ℝ) - 1) B a b}

theorem mem_pchMonogenic {A : Module.End ℝ (CliffordPolynomial m)} {a b : ℝ} :
    A ∈ pchMonogenic m a b ↔ pchOperator m * A - A * pchOperator m = a • A ∧
      polynomialAngularLinearMap * A - A * polynomialAngularLinearMap = b • A :=
  Iff.rfl

theorem mem_pchAntiMonogenic {B : Module.End ℝ (CliffordPolynomial m)} {a b : ℝ} :
    B ∈ pchAntiMonogenic m a b ↔ pchOperator m * B - B * pchOperator m = a • B ∧
      polynomialAngularLinearMap * B =
        B * ((m : Module.End ℝ (CliffordPolynomial m)) - 1 - polynomialAngularLinearMap) +
          b • B := by
  change IsReflectedLadder _ _ _ B a b ↔ _
  rw [IsReflectedLadder, map_sub, map_natCast, map_one]

/-- **Remark 4.1: `∂² + E ∈ φ⁺_{0,0}`.** -/
theorem pchOperator_mem_pchMonogenic : pchOperator m ∈ pchMonogenic m 0 0 := by
  have := (polynomialDiracWeyl m).isLadder_diracSqEuler (𝕜 := ℝ)
  rwa [polynomialDiracWeyl_gamma] at this

/-- **Remark 4.1: `Γ ∈ φ⁺_{0,0}`.** -/
theorem polynomialAngular_mem_pchMonogenic :
    polynomialAngularLinearMap ∈ pchMonogenic m 0 0 := by
  have := (polynomialDiracWeyl m).isLadder_gamma (𝕜 := ℝ)
  rwa [polynomialDiracWeyl_gamma] at this

/-- **Remark 4.1: `Γx = x(m − 1 − Γ)`.** -/
theorem polynomialAngular_mul_position :
    polynomialAngularLinearMap * polynomialPositionLinearMap = polynomialPositionLinearMap *
      ((m : Module.End ℝ (CliffordPolynomial m)) - 1 - polynomialAngularLinearMap) := by
  have := (polynomialDiracWeyl m).gamma_mul_pos
  rwa [polynomialDiracWeyl_gamma, polynomialDiracWeyl_pos] at this

/-- **Remark 4.1: `Γ∂ = ∂(m − 1 − Γ)`.** -/
theorem polynomialAngular_mul_dirac :
    polynomialAngularLinearMap * polynomialDiracLinearMap = polynomialDiracLinearMap *
      ((m : Module.End ℝ (CliffordPolynomial m)) - 1 - polynomialAngularLinearMap) := by
  have := (polynomialDiracWeyl m).gamma_mul_dirac
  rwa [polynomialDiracWeyl_gamma, polynomialDiracWeyl_dirac] at this

/-- **Remark 4.1: `∂ ∈ φ⁻_{−1,0}`.** -/
theorem polynomialDirac_mem_pchAntiMonogenic :
    polynomialDiracLinearMap ∈ pchAntiMonogenic m (-1) 0 := by
  have := (polynomialDiracWeyl m).isReflectedLadder_dirac (𝕜 := ℝ)
  rwa [polynomialDiracWeyl_gamma, polynomialDiracWeyl_dirac] at this

/-- **Lemma 5.2: `γ = x − ∂ ∈ φ⁻_{1,0}`.** -/
theorem cliffordHermiteStep_mem_pchAntiMonogenic :
    cliffordHermiteStep m ∈ pchAntiMonogenic m 1 0 := by
  have := (polynomialDiracWeyl m).isReflectedLadder_pos_sub_dirac (𝕜 := ℝ)
  rwa [polynomialDiracWeyl_gamma, polynomialDiracWeyl_pos_sub_dirac] at this

/-- `[∂² + E, x] = x − 2∂`. -/
theorem pchOperator_comm_position :
    pchOperator m * polynomialPositionLinearMap - polynomialPositionLinearMap * pchOperator m =
      polynomialPositionLinearMap - 2 * polynomialDiracLinearMap := by
  have := (polynomialDiracWeyl m).diracSqEuler_mul_pos
  rw [polynomialDiracWeyl_pos, polynomialDiracWeyl_dirac] at this
  rw [this]; abel

/-- `[∂² + E, x] ≠ λx` for every `λ`, `m ≥ 1`. -/
theorem pchOperator_comm_position_ne (hm : 0 < m) (a : ℝ) :
    pchOperator m * polynomialPositionLinearMap - polynomialPositionLinearMap * pchOperator m ≠
      a • polynomialPositionLinearMap := by
  rw [pchOperator_comm_position]
  intro h
  set one : CliffordPolynomial m := CliffordPolynomial.ofClifford 1
  have hone : one ≠ 0 := fun h0 => by
    have := congrFun (congrArg (cliffordPolynomialRealize m) h0) 0
    simp [one, CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul] at this
  have hD1 : polynomialDirac one = 0 := polynomialDirac_ofClifford 1
  have hDx : polynomialDirac (polynomialPosition one) = -(m • one) := by
    have := polynomialDirac_polynomialPosition_of_homogeneous_monogenic
      (CliffordPolynomial.ofClifford_mem_degree_zero (n := m) 1) hD1
    simpa using this
  have hx1 : polynomialPosition one ≠ 0 := fun h0 => by
    have h00 : polynomialDirac (0 : CliffordPolynomial m) = 0 := by
      rw [← polynomialDiracLinearMap_apply, map_zero]
    rw [h0, h00, eq_comm, neg_eq_zero, ← Nat.cast_smul_eq_nsmul ℝ, smul_eq_zero] at hDx
    rcases hDx with hDx | hDx
    · norm_cast at hDx; omega
    · exact hone hDx
  have e1 := congrArg (fun L : Module.End ℝ (CliffordPolynomial m) => L one) h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    Module.End.ofNat_apply, polynomialDiracLinearMap_apply, hD1, smul_zero, sub_zero] at e1
  change polynomialPosition one = a • polynomialPosition one at e1
  have ha : a = 1 := by
    have : (1 - a) • polynomialPosition one = 0 := by linear_combination (norm := module) e1
    rcases smul_eq_zero.1 this with e | e
    · linarith
    · exact absurd e hx1
  subst ha
  have e2 := congrArg (fun L : Module.End ℝ (CliffordPolynomial m) => L (polynomialPosition one)) h
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
    Module.End.ofNat_apply, polynomialDiracLinearMap_apply, hDx] at e2
  have e3 : ((2 * m : ℕ) : ℝ) • one = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℝ] at e2
    linear_combination (norm := module) e2
  rcases smul_eq_zero.1 e3 with e | e
  · norm_cast at e; omega
  · exact hone e

/-- **Remark 4.1: the multiplication operator `x` is neither PCH-monogenic nor
PCH-anti-monogenic**, `m ≥ 1`. -/
theorem polynomialPosition_not_mem_pch (hm : 0 < m) (a b : ℝ) :
    polynomialPositionLinearMap ∉ pchMonogenic m a b ∧
      polynomialPositionLinearMap ∉ pchAntiMonogenic m a b :=
  ⟨fun h => pchOperator_comm_position_ne hm a h.1, fun h => pchOperator_comm_position_ne hm a h.1⟩

/-- **Proposition 4.1 (i)**: `A ∈ φ⁺_{λ,κ}`, `B ∈ φ⁺_{λ',κ'}` give `AB, BA ∈ φ⁺_{λ+λ',κ+κ'}`. -/
theorem pchMonogenic_mul {A B : Module.End ℝ (CliffordPolynomial m)} {a b c d : ℝ}
    (hA : A ∈ pchMonogenic m a b) (hB : B ∈ pchMonogenic m c d) :
    A * B ∈ pchMonogenic m (a + c) (b + d) ∧ B * A ∈ pchMonogenic m (a + c) (b + d) := by
  refine ⟨IsLadder.mul hA hB, ?_⟩
  have := IsLadder.mul hB hA
  rwa [add_comm c, add_comm d] at this

/-- **Proposition 4.1 (ii)**: `A ∈ φ⁻_{λ,κ}`, `B ∈ φ⁻_{λ',κ'}` give `AB ∈ φ⁺_{λ+λ',κ−κ'}` and
`BA ∈ φ⁺_{λ+λ',κ'−κ}`. -/
theorem pchAntiMonogenic_mul {A B : Module.End ℝ (CliffordPolynomial m)} {a b c d : ℝ}
    (hA : A ∈ pchAntiMonogenic m a b) (hB : B ∈ pchAntiMonogenic m c d) :
    A * B ∈ pchMonogenic m (a + c) (b - d) ∧ B * A ∈ pchMonogenic m (a + c) (d - b) := by
  refine ⟨IsReflectedLadder.mul hA hB, ?_⟩
  have := IsReflectedLadder.mul hB hA
  rwa [add_comm c] at this

/-- **Proposition 4.1 (iii)**: `A ∈ φ⁺_{λ,κ}`, `B ∈ φ⁻_{λ',κ'}` give `AB ∈ φ⁻_{λ+λ',κ+κ'}` and
`BA ∈ φ⁻_{λ+λ',κ'−κ}`. -/
theorem pchMonogenic_mul_pchAntiMonogenic {A B : Module.End ℝ (CliffordPolynomial m)}
    {a b c d : ℝ} (hA : A ∈ pchMonogenic m a b) (hB : B ∈ pchAntiMonogenic m c d) :
    A * B ∈ pchAntiMonogenic m (a + c) (b + d) ∧ B * A ∈ pchAntiMonogenic m (a + c) (d - b) :=
  ⟨IsLadder.mul_isReflectedLadder hA hB, IsReflectedLadder.mul_isLadder hB hA⟩

/-! ## The action on the `H_{s,k}` and the decomposition -/

/-- **A PCH-monogenic operator of degree `(λ, κ)` maps `H_{s,k}` into the sum of the `H_{s',k'}` of
joint eigenvalue `(s + k + λ, ψ_{s,k} + κ)`**, `m ≥ 1`. -/
theorem pchMonogenic_mem_iSup (hm : 0 < m) {a b : ℝ} {A : Module.End ℝ (CliffordPolynomial m)}
    (hA : A ∈ pchMonogenic m a b) {i : ℕ × ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ cliffordHermitePolyPiece m i) :
    A f ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m i).1 : ℤ) + a ∧
      (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((cliffordFischerEigen m i).2 : ℤ) + b),
        cliffordHermitePolyPiece m j :=
  (isJointEigenDecomposition_cliffordHermitePoly hm).isLadder_mem_iSup hA hf

/-- **A PCH-anti-monogenic operator of degree `(λ, κ)` maps `H_{s,k}` into the sum of the
`H_{s',k'}` of joint eigenvalue `(s + k + λ, m − 1 − ψ_{s,k} + κ)`**, `m ≥ 1`. -/
theorem pchAntiMonogenic_mem_iSup (hm : 0 < m) {a b : ℝ}
    {B : Module.End ℝ (CliffordPolynomial m)} (hB : B ∈ pchAntiMonogenic m a b) {i : ℕ × ℕ}
    {f : CliffordPolynomial m} (hf : f ∈ cliffordHermitePolyPiece m i) :
    B f ∈ ⨆ (j) (_ : (((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m i).1 : ℤ) + a ∧
      (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((m : ℝ) - 1) - ((cliffordFischerEigen m i).2 : ℤ) + b),
        cliffordHermitePolyPiece m j :=
  (isJointEigenDecomposition_cliffordHermitePoly hm).isReflectedLadder_mem_iSup hB hf

/-- **Proposition 4.2**: for `A ∈ φ^±_{λ,κ}` and `f ∈ H_{s,k}`, `Af ∈ H_{s',k'}` for `s'`, `k'`
depending on `s`, `k`, `λ`, `κ` and `m` only, `m ≥ 1`. -/
theorem exists_pch_mapsTo (hm : 0 < m) (s k : ℕ) (a b : ℝ) :
    (∃ s' k' : ℕ, ∀ A ∈ pchMonogenic m a b, ∀ f ∈ cliffordHermitePolyPiece m (s, k),
      A f ∈ cliffordHermitePolyPiece m (s', k')) ∧
    (∃ s' k' : ℕ, ∀ B ∈ pchAntiMonogenic m a b, ∀ f ∈ cliffordHermitePolyPiece m (s, k),
      B f ∈ cliffordHermitePolyPiece m (s', k')) := by
  constructor
  · obtain ⟨j₀, hj₀⟩ := exists_iSup_le_of_unique (cliffordHermitePolyPiece m) (p := fun j =>
      (((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m (s, k)).1 : ℤ) + a ∧
        (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((cliffordFischerEigen m (s, k)).2 : ℤ) + b) fun j j' hj hj' =>
      cliffordFischerEigen_injective hm (Prod.ext (by exact_mod_cast hj.1.trans hj'.1.symm)
        (by exact_mod_cast hj.2.trans hj'.2.symm))
    exact ⟨j₀.1, j₀.2, fun A hA f hf => hj₀ (pchMonogenic_mem_iSup hm hA hf)⟩
  · obtain ⟨j₀, hj₀⟩ := exists_iSup_le_of_unique (cliffordHermitePolyPiece m) (p := fun j =>
      (((cliffordFischerEigen m j).1 : ℤ) : ℝ) = ((cliffordFischerEigen m (s, k)).1 : ℤ) + a ∧
        (((cliffordFischerEigen m j).2 : ℤ) : ℝ) = ((m : ℝ) - 1) - ((cliffordFischerEigen m (s, k)).2 : ℤ) + b)
      fun j j' hj hj' =>
      cliffordFischerEigen_injective hm (Prod.ext (by exact_mod_cast hj.1.trans hj'.1.symm)
        (by exact_mod_cast hj.2.trans hj'.2.symm))
    exact ⟨j₀.1, j₀.2, fun B hB f hf => hj₀ (pchAntiMonogenic_mem_iSup hm hB hf)⟩

/-- **Theorem 4.1: every Clifford polynomial operator admits a PCHM-decomposition**
`A = ∑_{λ,κ} (A⁺_{λ,κ} + A⁻_{λ,κ})`, `A^±_{λ,κ} ∈ φ^±_{λ,κ}`, a finite sum on every `f`, `m ≥ 1`. -/
theorem exists_pchm_decomposition (hm : 0 < m) (A : Module.End ℝ (CliffordPolynomial m)) :
    ∃ Ap Am : ℤ × ℤ → Module.End ℝ (CliffordPolynomial m),
      (∀ p : ℤ × ℤ, Ap p ∈ pchMonogenic m p.1 p.2 ∧ Am p ∈ pchAntiMonogenic m p.1 p.2) ∧
      ∀ f, (Function.support fun p => Ap p f + Am p f).Finite ∧ A f = ∑ᶠ p, (Ap p f + Am p f) := by
  obtain ⟨Ap, hAp, hsum⟩ :=
    (isJointEigenDecomposition_cliffordHermitePoly hm).exists_ladder_decomposition A
  exact ⟨Ap, fun _ => 0,
    fun p => ⟨hAp p, show IsReflectedLadder _ _ _ _ _ _ from isReflectedLadder_zero⟩,
    fun f => by simpa using hsum f⟩

end CliffordAnalysis
