/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MultivectorSzegoL2
public import ClassicalAnalysis.Operator.AnticommutingInvolutions

/-!
# The pair of Hilbert transforms `H_X`, `H_X|` on `L²(ℝ^{2n}; ℂ_{2n+1})`

[BDKDeSDeSS07]: on `L² = L²(ℝ^{2n}; ℂ_{2n+1})` (`Hardy/MultivectorHilbertL2.lean`, `m = n + n`, the
coordinates `(x₁, …, xₙ, y₁, …, yₙ)`), next to the Hilbert transform `H_X = ē₀H` of the Clifford
vector `X̲` (`hilbertXL2`, `H²(ℝ^{2n}) = {H_X f = f}`, `euclideanHardyL2_eq`), the Hilbert transform
of the second Clifford vector `X̲| = ∑ⱼ (eⱼyⱼ − e_{n+j}xⱼ)`:

* `jRotVec`, `jRotSpatial` — `(x, y) ↦ (y, −x)`, an isometry orthogonal to the identity
  (`norm_jRotVec`, `sum_spatialVec_mul_jRotVec`);
* `hilbertJL2 n = ∑ⱼ (X̲|-coefficient of xⱼ)‾ Rⱼ`, of symbol `σ_H(ξ|)` (`hilbertJL2_eq`), and
  `hilbertXJL2 n = ē₀H|`, the paper's `H_X|`;
* **`H_X`, `H_X|` are anticommuting self-adjoint involutions** (`anticommInvolutions_hilbertX`): the
  symbols `(i/|ξ|)ξ̲`, `(i/|ξ|)ξ̲|` anticommute since `ξ ⊥ ξ|` (`hilbertSymbol_anticomm`), and `ē₀`
  anticommutes with both (`hilbertXL2_conjGenZeroL2`, `hilbertXJL2_conjGenZeroL2`); so the algebra
  of `ClassicalAnalysis/Operator/AnticommutingInvolutions.lean` applies to `K = iH_XH_X|`,
  `H_Z = ½(H_X + iH_X|)`, `H_{Z†} = −½(H_X − iH_X|)`;
* **the Fourier symbol of `K`**: `iσ_H(ξ)σ_H(ξ|) = i ξ̲|ξ̲/|ξ|²` off the origin (`kOp_hilbertX_eq`,
  `kSymbol_eq`);
* `cauchyPlusL2_eq` — the non-tangential boundary value `C⁺ = ½(1 + H_X)` of the Cauchy integral.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ComplexInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

local notation "L2" => Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))

local notation "Cl" => EuclideanCliffordAlgebra (n + n + 1)

/-- **`X ↦ X|`** on coordinates: `(x, y) ↦ (y, −x)`, `X| = ∑ⱼ (eⱼyⱼ − e_{n+j}xⱼ)`. -/
def jRotVec (ξ : EuclideanSpace ℝ (Fin (n + n))) : EuclideanSpace ℝ (Fin (n + n)) :=
  WithLp.toLp 2 (Fin.addCases (fun j => ξ (Fin.natAdd n j)) (fun j => -ξ (Fin.castAdd n j)))

/-- The same on the vectors of `ℝ^{1+2n}`, `e₀` sent to `0`. -/
def jRotSpatial (n : ℕ) : (Fin (n + n + 1) → ℝ) →ₗ[ℝ] (Fin (n + n + 1) → ℝ) where
  toFun v i := Fin.cases 0 (Fin.addCases (fun j => v (Fin.natAdd n j).succ)
    (fun j => -v (Fin.castAdd n j).succ)) i
  map_add' u v := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;>
        simp only [Fin.cases_succ, Fin.addCases_left, Fin.addCases_right, Pi.add_apply]
      ring
  map_smul' c v := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;>
        simp only [Fin.cases_succ, Fin.addCases_left, Fin.addCases_right, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
      ring

private theorem jRotSpatial_zero (v : Fin (n + n + 1) → ℝ) : jRotSpatial n v 0 = 0 := rfl

theorem jRotSpatial_spatialVec (ξ : 𝔼) : jRotSpatial n (spatialVec ξ) = spatialVec (jRotVec ξ) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · rw [jRotSpatial_zero, spatialVec_zero]
  · rw [spatialVec_succ]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) k <;>
      simp only [jRotSpatial, jRotVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ,
        Fin.addCases_left, Fin.addCases_right, spatialVec_succ]

theorem castAdd_succ_ne_natAdd_succ (j l : Fin n) :
    (Fin.castAdd n j).succ ≠ (Fin.natAdd n l).succ := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_natAdd] at this
  omega

/-- `J(eⱼ) = −e_{n+j}`. -/
theorem jRotSpatial_castAdd (j : Fin n) :
    jRotSpatial n (standardBasisVector (Fin.castAdd n j).succ) =
      -standardBasisVector (Fin.natAdd n j).succ := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [jRotSpatial_zero, standardBasisVector, (Fin.succ_ne_zero _).symm]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;>
      simp only [jRotSpatial, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ, Fin.addCases_left,
        Fin.addCases_right, Pi.neg_apply, standardBasisVector, Pi.single_apply, Fin.succ_inj] <;>
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega

/-- `J(e_{n+j}) = eⱼ`. -/
theorem jRotSpatial_natAdd (j : Fin n) :
    jRotSpatial n (standardBasisVector (Fin.natAdd n j).succ) =
      standardBasisVector (Fin.castAdd n j).succ := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [jRotSpatial_zero, standardBasisVector, (Fin.succ_ne_zero _).symm]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k <;>
      simp only [jRotSpatial, LinearMap.coe_mk, AddHom.coe_mk, Fin.cases_succ, Fin.addCases_left,
        Fin.addCases_right, standardBasisVector, Pi.single_apply, Fin.succ_inj] <;>
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem norm_jRotVec (ξ : 𝔼) : ‖jRotVec ξ‖ = ‖ξ‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_add, Fin.sum_univ_add, add_comm]
  simp only [jRotVec, Fin.addCases_left, Fin.addCases_right, Real.norm_eq_abs, sq_abs, neg_sq]

theorem sum_spatialVec_mul_jRotVec (ξ : 𝔼) :
    ∑ i, spatialVec ξ i * spatialVec (jRotVec ξ) i = 0 := by
  rw [Fin.sum_univ_succ, spatialVec_zero, zero_mul, zero_add]
  simp only [spatialVec_succ]
  rw [Fin.sum_univ_add]
  simp only [jRotVec, Fin.addCases_left, Fin.addCases_right, mul_neg, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring

/-- `K(v) = (J v)·`, the left multiplication by the rotated vector. -/
def jLmul (n : ℕ) :
    (Fin (n + n + 1) → ℝ) →ₗ[ℝ] Module.End ℝ (EuclideanCliffordAlgebra (n + n + 1)) :=
  lmulι (n + n) ∘ₗ jRotSpatial n

/-- **The Hilbert transform `H|`** for `X|`, `H| = ∑ⱼ (X|-coefficient of xⱼ)‾ Rⱼ`. -/
def hilbertJL2 (n : ℕ) :
    Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) →L[ℂ]
      Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) :=
  ∑ j : Fin (n + n), cliffordL2 (n + n) (jLmul n (-standardBasisVector j.succ)) * rieszL2 (n + n) j

private theorem hilbertJSymbol_eq (ξ : 𝔼) :
    hilbertScalar ξ • cliffordLift (n + n) (jLmul n (spatialVec ξ)) =
      hilbertSymbol (n + n) (jRotVec ξ) := by
  simp only [jLmul, LinearMap.comp_apply, jRotSpatial_spatialVec, hilbertSymbol, hilbertScalar,
    norm_jRotVec]

theorem hilbertJL2_eq (g : L2) :
    hilbertJL2 n g = opFourierMultiplierL2 (fun ξ => hilbertSymbol (n + n) (jRotVec ξ)) g := by
  rw [hilbertJL2, opFourierMultiplierL2_rieszSum]
  simp_rw [hilbertJSymbol_eq]

theorem hilbertJL2_eq' (g : L2) : hilbertJL2 n g = opFourierMultiplierL2
    (fun ξ : 𝔼 => hilbertScalar ξ • cliffordLift (n + n) (jLmul n (spatialVec ξ))) g :=
  opFourierMultiplierL2_rieszSum _ g

theorem isL2Symbol_hilbertJ : IsL2Symbol (fun ξ : 𝔼 => hilbertSymbol (n + n) (jRotVec ξ)) := by
  have := isL2Symbol_rieszSum (m := n + n) (jLmul n)
  simp_rw [hilbertJSymbol_eq] at this
  exact this

theorem lmulι_anticomm {u v : Fin (n + n + 1) → ℝ} (h : ∑ i, u i * v i = 0) :
    lmulι (n + n) u * lmulι (n + n) v + lmulι (n + n) v * lmulι (n + n) u = 0 := by
  have e : lmulι (n + n) u * lmulι (n + n) v + lmulι (n + n) v * lmulι (n + n) u =
      lmulι (n + n) (u + v) * lmulι (n + n) (u + v) - lmulι (n + n) u * lmulι (n + n) u -
        lmulι (n + n) v * lmulι (n + n) v := by rw [map_add]; noncomm_ring
  have hs : (-∑ i, (u + v) i ^ 2) - (-∑ i, u i ^ 2) - (-∑ i, v i ^ 2) = 0 := by
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib]
    rw [show ∑ i, 2 * u i * v i = 2 * ∑ i, u i * v i by rw [Finset.mul_sum]; simp [mul_assoc], h]
    ring
  rw [e, lmulι_mul_self, lmulι_mul_self, lmulι_mul_self]
  rw [show (-∑ i, (u + v) i ^ 2) = (-∑ i, u i ^ 2) + (-∑ i, v i ^ 2) by linarith]
  module

theorem hilbertSymbol_anticomm (ξ : 𝔼) (w : CliffordC (n + n)) :
    hilbertSymbol (n + n) ξ (hilbertSymbol (n + n) (jRotVec ξ) w) +
      hilbertSymbol (n + n) (jRotVec ξ) (hilbertSymbol (n + n) ξ w) = 0 := by
  simp only [hilbertSymbol, hilbertScalar, norm_jRotVec, FunLike.coe_smul, Pi.smul_apply, map_smul,
    smul_smul, cliffordLift_cliffordLift, ← smul_add]
  rw [← add_apply, ← map_add, ← jRotSpatial_spatialVec, lmulι_anticomm, map_zero,
    zero_apply, smul_zero]
  rw [jRotSpatial_spatialVec]; exact sum_spatialVec_mul_jRotVec ξ

theorem hilbertL2_hilbertJL2_add (g : L2) :
    hilbertL2 (n + n) (hilbertJL2 n g) + hilbertJL2 n (hilbertL2 (n + n) g) = 0 := by
  rw [hilbertJL2_eq, hilbertJL2_eq, hilbertL2_eq, hilbertL2_eq,
    opFourierMultiplierL2_comp isL2Symbol_hilbertSymbol isL2Symbol_hilbertJ,
    opFourierMultiplierL2_comp isL2Symbol_hilbertJ isL2Symbol_hilbertSymbol,
    ← opFourierMultiplierL2_add (isL2Symbol_hilbertSymbol.mul isL2Symbol_hilbertJ)
      (isL2Symbol_hilbertJ.mul isL2Symbol_hilbertSymbol)]
  refine opFourierMultiplierL2_zero_of_ae ((isL2Symbol_hilbertSymbol.mul isL2Symbol_hilbertJ).add
    (isL2Symbol_hilbertJ.mul isL2Symbol_hilbertSymbol)) (Filter.Eventually.of_forall fun ξ => ?_) g
  ext w : 1
  exact hilbertSymbol_anticomm ξ w

theorem jRotVec_ne_zero {ξ : 𝔼} (hξ : ξ ≠ 0) : jRotVec ξ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_jRotVec]; exact norm_ne_zero_iff.2 hξ

theorem hilbertJL2_hilbertJL2 (hn : 0 < n) (g : L2) : hilbertJL2 n (hilbertJL2 n g) = g := by
  rw [hilbertJL2_eq, hilbertJL2_eq,
    opFourierMultiplierL2_comp isL2Symbol_hilbertJ isL2Symbol_hilbertJ]
  refine opFourierMultiplierL2_one_of_ae (isL2Symbol_hilbertJ.mul isL2Symbol_hilbertJ) ?_ g
  filter_upwards [ae_ne_zero (m := n + n) (by omega)] with ξ hξ
  ext w : 1
  exact hilbertSymbol_hilbertSymbol (jRotVec_ne_zero hξ) w

theorem inner_hilbertJL2 (f g : L2) : ⟪hilbertJL2 n f, g⟫ = ⟪f, hilbertJL2 n g⟫ := by
  rw [hilbertJL2_eq, hilbertJL2_eq, inner_opFourierMultiplierL2 isL2Symbol_hilbertJ]
  simp_rw [adjoint_hilbertSymbol]

private theorem conjGenZeroL2_hilbertJL2 (g : L2) :
    cliffordL2 (n + n) (conjGenZeroOp (n + n)) (hilbertJL2 n g) =
      -hilbertJL2 n (cliffordL2 (n + n) (conjGenZeroOp (n + n)) g) := by
  rw [hilbertJL2_eq', hilbertJL2_eq']
  exact cliffordL2_opFourierMultiplierL2_neg (K := jLmul n) (fun u _ => by
    simp only [jLmul, LinearMap.comp_apply]
    exact conjGenZeroOp_mul_lmulι (jRotSpatial_zero u)) g

private theorem hilbertJL2_conjGenZeroL2 (g : L2) :
    hilbertJL2 n (cliffordL2 (n + n) (conjGenZeroOp (n + n)) g) =
      -cliffordL2 (n + n) (conjGenZeroOp (n + n)) (hilbertJL2 n g) := by
  rw [conjGenZeroL2_hilbertJL2, neg_neg]

/-- **`H_X = ē₀H`**, the paper's Hilbert transform (`ē₀H f = f` on `H²(ℝ^{2n})`). -/
def hilbertXL2 (n : ℕ) :
    Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) →L[ℂ]
      Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) :=
  cliffordL2 (n + n) (conjGenZeroOp (n + n)) * hilbertL2 (n + n)

/-- **`H_X| = ē₀H|`**. -/
def hilbertXJL2 (n : ℕ) :
    Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) →L[ℂ]
      Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))) :=
  cliffordL2 (n + n) (conjGenZeroOp (n + n)) * hilbertJL2 n

theorem hilbertXL2_apply (g : L2) :
    hilbertXL2 n g = cliffordL2 (n + n) (conjGenZeroOp (n + n)) (hilbertL2 (n + n) g) := rfl

theorem hilbertXJL2_apply (g : L2) :
    hilbertXJL2 n g = cliffordL2 (n + n) (conjGenZeroOp (n + n)) (hilbertJL2 n g) := rfl

private theorem hilbertXL2_hilbertXJL2 (f : L2) :
    hilbertXL2 n (hilbertXJL2 n f) = hilbertL2 (n + n) (hilbertJL2 n f) := by
  simp only [hilbertXL2_apply, hilbertXJL2_apply, hilbertL2_conjGenZeroL2, map_neg,
    conjGenZeroL2_conjGenZeroL2, neg_neg]

private theorem hilbertXJL2_hilbertXL2 (f : L2) :
    hilbertXJL2 n (hilbertXL2 n f) = hilbertJL2 n (hilbertL2 (n + n) f) := by
  simp only [hilbertXL2_apply, hilbertXJL2_apply, hilbertJL2_conjGenZeroL2, map_neg,
    conjGenZeroL2_conjGenZeroL2, neg_neg]

private theorem inner_hilbertXJL2 (f g : L2) : ⟪hilbertXJL2 n f, g⟫ = ⟪f, hilbertXJL2 n g⟫ := by
  have e := inner_conjGenZeroL2 (m := n + n) (hilbertJL2 n f) g
  rw [inner_hilbertJL2, hilbertJL2_conjGenZeroL2, inner_neg_right, neg_neg] at e
  exact e

/-- **`H_X`, `H_X|` are anticommuting self-adjoint involutions** (Proposition 3.1, Lemma 5.1). -/
theorem anticommInvolutions_hilbertX (hn : 0 < n) :
    AnticommInvolutions (hilbertXL2 n) (hilbertXJL2 n) where
  U_U f := by
    rw [hilbertXL2_apply, hilbertXL2_apply, hilbertL2_conjGenZeroL2, map_neg,
      conjGenZeroL2_conjGenZeroL2, neg_neg, hilbertL2_hilbertL2 (by omega)]
  V_V f := by
    rw [hilbertXJL2_apply, hilbertXJL2_apply, hilbertJL2_conjGenZeroL2, map_neg,
      conjGenZeroL2_conjGenZeroL2, neg_neg, hilbertJL2_hilbertJL2 hn]
  U_V f := by
    rw [hilbertXL2_hilbertXJL2, hilbertXJL2_hilbertXL2]
    exact eq_neg_of_add_eq_zero_left (hilbertL2_hilbertJL2_add f)
  inner_U f g := inner_conjGenZeroL2_hilbertL2 f g
  inner_V f g := inner_hilbertXJL2 f g

/-- **`H²(ℝ^{2n}) = {H_X f = f}`** (Proposition 3.2). -/
theorem euclideanHardyL2_eq : euclideanHardyL2 (n + n) = eigenSpace (hilbertXL2 n) 1 := by
  ext g; rw [mem_euclideanHardyL2, mem_eigenSpace, one_smul]; rfl

/-- **`C⁺ = ½(1 + H_X)`**, the non-tangential boundary value of the Cauchy integral. -/
theorem cauchyPlusL2_eq (g : L2) : cauchyPlusL2 (n + n) g = pPlus (hilbertXL2 n) g := by
  rw [cauchyPlusL2_apply, pPlus_apply, hilbertXL2_apply]; norm_num

/-- `ē₀` anticommutes with `H_X` and `H_X|`. -/
theorem hilbertXL2_conjGenZeroL2 (g : L2) :
    hilbertXL2 n (cliffordL2 (n + n) (conjGenZeroOp (n + n)) g) =
      -cliffordL2 (n + n) (conjGenZeroOp (n + n)) (hilbertXL2 n g) := by
  rw [hilbertXL2_apply, hilbertXL2_apply, hilbertL2_conjGenZeroL2, map_neg]

theorem hilbertXJL2_conjGenZeroL2 (g : L2) :
    hilbertXJL2 n (cliffordL2 (n + n) (conjGenZeroOp (n + n)) g) =
      -cliffordL2 (n + n) (conjGenZeroOp (n + n)) (hilbertXJL2 n g) := by
  rw [hilbertXJL2_apply, hilbertXJL2_apply, hilbertJL2_conjGenZeroL2, map_neg]

/-- **The Fourier symbol of `K`**: `K = iH_XH_X|` is the multiplier `iσ_H(ξ)σ_H(ξ|)`, and off the
origin `iσ_H(ξ)σ_H(ξ|) = i ξ̲|ξ̲/|ξ|²`. -/
theorem kOp_hilbertX_eq (g : L2) :
    kOp (hilbertXL2 n) (hilbertXJL2 n) g = opFourierMultiplierL2
      (fun ξ => Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ))) g := by
  rw [kOp_apply, hilbertXL2_hilbertXJL2, hilbertJL2_eq, hilbertL2_eq,
    opFourierMultiplierL2_comp isL2Symbol_hilbertSymbol isL2Symbol_hilbertJ,
    ← opFourierMultiplierL2_smul _ (isL2Symbol_hilbertSymbol.mul isL2Symbol_hilbertJ)]

theorem kSymbol_eq {ξ : 𝔼} (hξ : ξ ≠ 0) (w : CliffordC (n + n)) :
    (Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ))) w =
      (Complex.I * (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) • cliffordLift (n + n)
        (lmulι (n + n) (spatialVec (jRotVec ξ)) * lmulι (n + n) (spatialVec ξ)) w := by
  have ha := lmulι_anticomm (u := spatialVec ξ) (v := spatialVec (jRotVec ξ))
    (sum_spatialVec_mul_jRotVec ξ)
  simp only [hilbertSymbol, hilbertScalar, norm_jRotVec, smul_apply,
    mul_apply_eq_comp, map_smul, smul_smul, cliffordLift_cliffordLift]
  rw [eq_neg_of_add_eq_zero_left ha, map_neg, neg_apply, smul_neg, ← neg_smul]
  congr 1
  have : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ)
  push_cast
  field_simp
  rw [Complex.I_sq]; ring

/-- `H²(ℝ^{2n})`, `H|²(ℝ^{2n})` and their complements through `H_X`, `H_X|`. -/
theorem hardyX_iff (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (f ∈ euclideanHardyL2 (n + n) ↔ hilbertXL2 n f = f) ∧
      (f ∈ (euclideanHardyL2 (n + n))ᗮ ↔ hilbertXL2 n f = -f) ∧
      (f ∈ (eigenSpace (hilbertXJL2 n) 1)ᗮ ↔ hilbertXJL2 n f = -f) ∧
      pPlus (hilbertXL2 n) (hilbertXL2 n f) = pPlus (hilbertXL2 n) f := by
  have h := anticommInvolutions_hilbertX hn
  rw [euclideanHardyL2_eq, mem_eigenSpace, one_smul, mem_orthogonal_eigenSpace_one h.U_U h.inner_U]
  exact ⟨Iff.rfl, Iff.rfl, mem_orthogonal_eigenSpace_one h.V_V h.inner_V,
    by simp only [pPlus_apply, h.U_U, add_comm]⟩

/-- `K²`, `(K²)^⊥`, `H²`, `H|²` and their complements through `K`. -/
theorem kOp_hilbertX_iff (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    let U := hilbertXL2 n; let V := hilbertXJL2 n
    (f ∈ rangeOp (pPlus (kOp U V)) ↔ kOp U V f = f) ∧
      (f ∈ rangeOp (pMinus (kOp U V)) ↔ kOp U V f = -f) ∧
      (f ∈ euclideanHardyL2 (n + n) ↔ kOp U V f = -(Complex.I • V f)) ∧
      (f ∈ (euclideanHardyL2 (n + n))ᗮ ↔ kOp U V f = Complex.I • V f) ∧
      (f ∈ eigenSpace V 1 ↔ kOp U V f = Complex.I • U f) ∧
      (f ∈ (eigenSpace V 1)ᗮ ↔ kOp U V f = -(Complex.I • U f)) := by
  have h := anticommInvolutions_hilbertX hn
  simp only [euclideanHardyL2_eq, mem_eigenSpace, one_smul,
    mem_orthogonal_eigenSpace_one h.U_U h.inner_U, mem_orthogonal_eigenSpace_one h.V_V h.inner_V,
    AnticommInvolutions.mem_rangeOp_pPlus_iff h.kOp_kOp,
    AnticommInvolutions.mem_rangeOp_pMinus_iff h.kOp_kOp, h.kOp_eq_iff_U, h.kOp_eq_iff_U_neg,
    h.kOp_eq_iff_V, h.kOp_eq_iff_V_neg, and_self]

/-- `H_X`, `H_X|`: norm preserving, involutive, self-adjoint, unitary. -/
theorem hilbertX_basic (hn : 0 < n)
    (f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (‖hilbertXL2 n f‖ = ‖f‖ ∧ ‖hilbertXJL2 n f‖ = ‖f‖) ∧
      (hilbertXL2 n (hilbertXL2 n f) = f ∧ hilbertXJL2 n (hilbertXJL2 n f) = f) ∧
      (⟪hilbertXL2 n f, g⟫ = ⟪f, hilbertXL2 n g⟫ ∧ ⟪hilbertXJL2 n f, g⟫ = ⟪f, hilbertXJL2 n g⟫) ∧
      ⟪hilbertXL2 n f, hilbertXL2 n g⟫ = ⟪f, g⟫ ∧ ⟪hilbertXJL2 n f, hilbertXJL2 n g⟫ = ⟪f, g⟫ :=
  have h := anticommInvolutions_hilbertX hn
  ⟨⟨AnticommInvolutions.norm_of_inner h.inner_U_U f,
    AnticommInvolutions.norm_of_inner h.inner_V_V f⟩,
    ⟨h.U_U f, h.V_V f⟩,
    ⟨h.inner_U f g, h.inner_V f g⟩, h.inner_U_U f g, h.inner_V_V f g⟩

end CliffordAnalysis
