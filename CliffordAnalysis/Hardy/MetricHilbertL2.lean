/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.MetricHilbertTransform
public import ClassicalAnalysis.Fourier.MetricRieszPrincipalValue
public import CliffordAnalysis.Spherical.HarmonicSphericalMeans

/-!
# The anisotropic Hilbert transform on `L²`

[BDKD07b, §4], (P3)–(P5): the Clifford-valued `L²(ℝᵐ)` is `CliffordFrameL2 m`, the `ℓ²`-sum over the
frame `ε_A` of `L²(ℝᵐ; ℂ)` (`ℝᵐ = EuclideanSpace ℝ (Fin m)`), its inner product the scalar part of
`∫ f̄ g` (`cliffordScalarCoord_cliffordConj_mul`). Left multiplication by `a ∈ Cl_{0,m+1}` acts by
the real matrix `𝔈(a ε_B)_A` (`cliffordMulL2`), with adjoint the multiplication by `ā`
(`inner_cliffordMulL2`), and a scalar operator acts componentwise (`liftL2`). Then

`𝓗_g = ∑ₖ (−√det G̃ ē⁰ e_{k+1}) ⊗ Rₖ`  (`metricHilbertL2`),

`Rₖ` the metric Riesz transforms of `ClassicalAnalysis/Fourier/MetricRieszL2.lean`:

* `metricHilbertL2_sq` — **(P4)** `𝓗_g² = g⁰⁰ det G̃/det G` and `g⁰⁰ det G̃/det G = 1`;
* `inner_metricHilbertL2` — **(P5)** `𝓗_g* = 𝓗_g`;
* `metricHilbertSymbol_eq` — **the Fourier symbol** `F_g[H_g](x̲) = √(det G̃/det G) i x̲/|x̲|`;
* `norm_metricHilbertL2_le` — **(P3)** `𝓗_g` is bounded.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Matrix ClassicalAnalysis MeasureTheory
open scoped ComplexInnerProductSpace TensorProduct ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (m + 1)

local notation "L²" => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

variable (m) in
/-- **The Clifford-valued `L²(ℝᵐ)`**, in the frame `ε_A` of `Cl_{0,m+1}`. -/
abbrev CliffordFrameL2 :=
  PiLp 2 (fun _ : Finset (Fin (m + 1)) => Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))

/-- The matrix of left multiplication by `a` in the frame: `𝔈(a ε_B)_A`. -/
def cliffordMulCoeff (a : EuclideanCliffordAlgebra (m + 1)) (A B : Finset (Fin (m + 1))) : ℝ :=
  𝔈 (a * euclideanCliffordMonomial (m + 1) B) A

variable (m) in
/-- **Left multiplication by `a`** on `CliffordFrameL2 m`. -/
def cliffordMulL2 (a : EuclideanCliffordAlgebra (m + 1)) :
    CliffordFrameL2 m →L[ℂ] CliffordFrameL2 m :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun A => ∑ B, ((cliffordMulCoeff a A B : ℝ) : ℂ) • PiLp.proj 2 _ B

theorem cliffordMulL2_apply (a : EuclideanCliffordAlgebra (m + 1)) (F : CliffordFrameL2 m)
    (A : Finset (Fin (m + 1))) :
    (cliffordMulL2 m a F).ofLp A = ∑ B, ((cliffordMulCoeff a A B : ℝ) : ℂ) • F.ofLp B := by
  simp [cliffordMulL2]

variable (m) in
/-- **A scalar operator acting componentwise** on `CliffordFrameL2 m`. -/
def liftL2 (T : L² →L[ℂ] L²) : CliffordFrameL2 m →L[ℂ] CliffordFrameL2 m :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun A => T ∘L PiLp.proj 2 _ A

theorem liftL2_apply (T : L² →L[ℂ] L²) (F : CliffordFrameL2 m) (A : Finset (Fin (m + 1))) :
    (liftL2 m T F).ofLp A = T (F.ofLp A) := by
  simp [liftL2]

theorem coords_monomial (A : Finset (Fin (m + 1))) :
    𝔈 (euclideanCliffordMonomial (m + 1) A) = Pi.single A 1 := by
  ext B
  rw [← euclideanCliffordBasis_eq_monomial, euclideanCliffordCoordinateEquiv_basis_apply]
  simp [Pi.single_apply, eq_comm]

/-- The coefficients multiply: `∑_B (a)_{AB} (b)_{BC} = (ab)_{AC}`. -/
theorem sum_cliffordMulCoeff_mul (a b : EuclideanCliffordAlgebra (m + 1))
    (A C : Finset (Fin (m + 1))) :
    ∑ B, cliffordMulCoeff a A B * cliffordMulCoeff b B C = cliffordMulCoeff (a * b) A C := by
  simp only [cliffordMulCoeff]
  rw [mul_assoc, coords_mul_eq_sum a (b * euclideanCliffordMonomial (m + 1) C), Finset.sum_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The coefficients of `ā` are the transpose: `(ā)_{AB} = (a)_{BA}`. -/
theorem cliffordMulCoeff_cliffordConj (a : EuclideanCliffordAlgebra (m + 1))
    (A B : Finset (Fin (m + 1))) :
    cliffordMulCoeff (cliffordConj a) A B = cliffordMulCoeff a B A := by
  have h : ∀ x : EuclideanCliffordAlgebra (m + 1), ∀ C,
      𝔈 x C =
        cliffordScalarCoord (m + 1) (cliffordConj (euclideanCliffordMonomial (m + 1) C) * x) :=
    fun x C => by
      rw [cliffordScalarCoord_cliffordConj_mul]
      change 𝔈 x C = ∑ S, 𝔈 (euclideanCliffordMonomial (m + 1) C) S * 𝔈 x S
      rw [coords_monomial]
      simp [Pi.single_apply]
  rw [cliffordMulCoeff, cliffordMulCoeff, h, h, ← mul_assoc, ← cliffordConj_mul,
    cliffordScalarCoord_cliffordConj_mul, cliffordScalarCoord_cliffordConj_mul]
  exact Finset.sum_congr rfl fun S _ => mul_comm _ _

theorem cliffordMulL2_comp (a b : EuclideanCliffordAlgebra (m + 1)) (F : CliffordFrameL2 m) :
    cliffordMulL2 m a (cliffordMulL2 m b F) = cliffordMulL2 m (a * b) F := by
  ext A : 1
  simp only [cliffordMulL2_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [← Finset.sum_smul, ← sum_cliffordMulCoeff_mul]
  push_cast
  rfl

theorem liftL2_cliffordMulL2 (T : L² →L[ℂ] L²) (a : EuclideanCliffordAlgebra (m + 1))
    (F : CliffordFrameL2 m) :
    liftL2 m T (cliffordMulL2 m a F) = cliffordMulL2 m a (liftL2 m T F) := by
  ext A : 1
  simp only [liftL2_apply, cliffordMulL2_apply, map_sum, map_smul]

theorem liftL2_comp (T S : L² →L[ℂ] L²) (F : CliffordFrameL2 m) :
    liftL2 m T (liftL2 m S F) = liftL2 m (T ∘L S) F := by
  ext A : 1
  simp [liftL2_apply]

theorem cliffordMulL2_add (a b : EuclideanCliffordAlgebra (m + 1)) (F : CliffordFrameL2 m) :
    cliffordMulL2 m (a + b) F = cliffordMulL2 m a F + cliffordMulL2 m b F := by
  ext A : 1
  simp only [cliffordMulL2_apply, WithLp.ofLp_add, Pi.add_apply, cliffordMulCoeff, add_mul,
    map_add, ← Finset.sum_add_distrib, Complex.ofReal_add, add_smul]

theorem cliffordMulL2_smul (c : ℝ) (a : EuclideanCliffordAlgebra (m + 1)) (F : CliffordFrameL2 m) :
    cliffordMulL2 m (c • a) F = (c : ℂ) • cliffordMulL2 m a F := by
  ext A : 1
  simp only [cliffordMulL2_apply, WithLp.ofLp_smul, Pi.smul_apply, cliffordMulCoeff, smul_mul_assoc,
    map_smul, Finset.smul_sum, smul_smul, smul_eq_mul, Complex.ofReal_mul]

theorem cliffordMulL2_one (F : CliffordFrameL2 m) : cliffordMulL2 m 1 F = F := by
  ext A : 1
  simp only [cliffordMulL2_apply, cliffordMulCoeff, one_mul, coords_monomial, Pi.single_apply]
  simp only [apply_ite, Complex.ofReal_one, Complex.ofReal_zero]
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem cliffordMulL2_algebraMap (c : ℝ) (F : CliffordFrameL2 m) :
    cliffordMulL2 m (algebraMap ℝ _ c) F = (c : ℂ) • F := by
  rw [Algebra.algebraMap_eq_smul_one, cliffordMulL2_smul, cliffordMulL2_one]

/-- **The adjoint of left multiplication** is left multiplication by the conjugate. -/
theorem inner_cliffordMulL2 (a : EuclideanCliffordAlgebra (m + 1)) (F F' : CliffordFrameL2 m) :
    ⟪cliffordMulL2 m a F, F'⟫ = ⟪F, cliffordMulL2 m (cliffordConj a) F'⟫ := by
  simp only [PiLp.inner_apply, cliffordMulL2_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  rw [cliffordMulCoeff_cliffordConj]

theorem inner_liftL2 {T T' : L² →L[ℂ] L²} (h : ∀ f g, ⟪T f, g⟫ = ⟪f, T' g⟫)
    (F F' : CliffordFrameL2 m) :
    ⟪liftL2 m T F, F'⟫ = ⟪F, liftL2 m T' F'⟫ := by
  simp only [PiLp.inner_apply, liftL2_apply, h]

/-! ## The operator -/

/-- The coefficient `aₖ = −√det G̃ ē⁰ e_{k+1}` of `Rₖ` in `𝓗_g`. -/
def metricHilbertCoeff (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k : Fin m) :
    EuclideanCliffordAlgebra (m + 1) :=
  -√Gt.det • (cliffordConj (metricDualBasis Gt 0) * metricBasis Gt k.succ)

/-- **The anisotropic Hilbert transform on `L²`** `𝓗_g = ∑ₖ aₖ ⊗ Rₖ`, `Rₖ` the metric Riesz
transforms of `G`: the Fourier multiplier with symbol `ē⁰ F[H_g]`. -/
def metricHilbertL2 (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    CliffordFrameL2 m →L[ℂ] CliffordFrameL2 m :=
  ∑ k : Fin m, (cliffordMulL2 m (metricHilbertCoeff Gt k)).comp
    (liftL2 m (metricRieszL2 (spatialBlock Gt) k))

theorem metricHilbertL2_apply (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (F : CliffordFrameL2 m) :
    metricHilbertL2 Gt F = ∑ k : Fin m, cliffordMulL2 m (metricHilbertCoeff Gt k)
      (liftL2 m (metricRieszL2 (spatialBlock Gt) k) F) := by
  simp [metricHilbertL2]

/-- `ē⁰` anticommutes with `e_{k+1}`. -/
theorem cliffordConj_metricDualBasis_zero_mul_basis {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (k : Fin m) :
    cliffordConj (metricDualBasis Gt 0) * metricBasis Gt k.succ =
      -(metricBasis Gt k.succ * cliffordConj (metricDualBasis Gt 0)) := by
  have h := metricBasis_mul_dualBasis_add hG k.succ 0
  simp only [Fin.succ_ne_zero, ite_false, mul_zero, map_zero] at h
  rw [metricDualBasis, cliffordConj_metricVector, ← metricDualBasis, neg_mul, mul_neg, neg_neg]
  exact (eq_neg_of_add_eq_zero_left h).symm

/-- **`aₖaₗ + aₗaₖ = −2 g⁰⁰ det G̃ gₖₗ`**. -/
theorem metricHilbertCoeff_mul_add {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (k l : Fin m) :
    metricHilbertCoeff Gt k * metricHilbertCoeff Gt l + metricHilbertCoeff Gt l *
      metricHilbertCoeff Gt k =
      algebraMap ℝ _ (-2 * (Gt⁻¹ 0 0 * Gt.det * spatialBlock Gt k l)) := by
  have hc : cliffordConj (metricDualBasis Gt 0) * cliffordConj (metricDualBasis Gt 0) =
      algebraMap ℝ _ (-Gt⁻¹ 0 0) := by
    rw [metricDualBasis, cliffordConj_metricVector, neg_mul_neg, metricVector_mul_self hG,
      metricSq, ← metricInner, metricInner_dual_dual hG]
  have hab : ∀ a b : Fin m, cliffordConj (metricDualBasis Gt 0) * metricBasis Gt a.succ *
      (cliffordConj (metricDualBasis Gt 0) * metricBasis Gt b.succ) =
      algebraMap ℝ _ (Gt⁻¹ 0 0) * (metricBasis Gt a.succ * metricBasis Gt b.succ) := by
    intro a b
    rw [mul_assoc, ← mul_assoc (metricBasis Gt a.succ), ← neg_neg (metricBasis Gt a.succ *
      cliffordConj (metricDualBasis Gt 0)), ← cliffordConj_metricDualBasis_zero_mul_basis hG a,
      neg_mul, mul_assoc, mul_neg, ← mul_assoc, hc, map_neg, neg_mul, neg_neg]
  have hsp : spatialBlock Gt k l = Gt k.succ l.succ := rfl
  rw [metricHilbertCoeff, metricHilbertCoeff, smul_mul_smul_comm, smul_mul_smul_comm, hab, hab,
    ← smul_add, ← mul_add, metricBasis_mul_add hG, hsp, ← map_mul, neg_mul_neg,
    Real.mul_self_sqrt hG.det_pos.le, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, smul_smul]
  congr 1
  ring

/-- `āₖ = −aₖ`. -/
theorem cliffordConj_metricHilbertCoeff {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (k : Fin m) :
    cliffordConj (metricHilbertCoeff Gt k) = -metricHilbertCoeff Gt k := by
  rw [metricHilbertCoeff, map_smul, cliffordConj_mul, cliffordConj_cliffordConj, metricBasis,
    cliffordConj_metricVector, ← metricBasis, cliffordConj_metricDualBasis_zero_mul_basis hG,
    neg_mul, smul_neg]
  congr 1
  rw [metricDualBasis, cliffordConj_metricVector, ← metricDualBasis, mul_neg, neg_neg]

/-- **(P4) `𝓗_g² = g⁰⁰ (det G̃/det G)`** [BDKD07b, §4], `m ≥ 1`. -/
theorem metricHilbertL2_sq (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) (F : CliffordFrameL2 m) :
    metricHilbertL2 Gt (metricHilbertL2 Gt F) =
      ((Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) : ℝ) : ℂ) • F := by
  have hGs := posDef_spatialBlock hG
  obtain ⟨-, -, hcomm, hsum⟩ := metricRieszL2_properties hm hGs
  set R := metricRieszL2 (spatialBlock Gt)
  set a := metricHilbertCoeff Gt
  set X : Fin m → Fin m → CliffordFrameL2 m := fun k l => liftL2 m (R k) (liftL2 m (R l) F)
  have hX : ∀ k l, X k l = X l k := fun k l => by
    ext A : 1
    simp only [X, liftL2_apply]
    exact hcomm k l _
  have hexp : metricHilbertL2 Gt (metricHilbertL2 Gt F) =
      ∑ k, ∑ l, cliffordMulL2 m (a k * a l) (X k l) := by
    rw [metricHilbertL2_apply, metricHilbertL2_apply]
    simp only [map_sum, liftL2_cliffordMulL2, cliffordMulL2_comp, X]
    rfl
  have h2 : ∑ k, ∑ l, cliffordMulL2 m (a k * a l) (X k l) +
      ∑ k, ∑ l, cliffordMulL2 m (a k * a l) (X k l) =
      ∑ k, ∑ l, ((-2 * (Gt⁻¹ 0 0 * Gt.det * spatialBlock Gt k l) : ℝ) : ℂ) • X k l := by
    conv_lhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hX l k, ← cliffordMulL2_add, metricHilbertCoeff_mul_add hG, cliffordMulL2_algebraMap]
  have hsumX : ∑ k, ∑ l, ((spatialBlock Gt k l : ℝ) : ℂ) • X k l =
      ((-((spatialBlock Gt).det)⁻¹ : ℝ) : ℂ) • F := by
    ext A : 1
    simp only [X, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      liftL2_apply]
    rw [hsum]
    push_cast
    rfl
  have hval : ∑ k, ∑ l, ((-2 * (Gt⁻¹ 0 0 * Gt.det * spatialBlock Gt k l) : ℝ) : ℂ) • X k l =
      (2 : ℂ) • ((Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) : ℝ) : ℂ) • F := by
    have : ∀ k l, ((-2 * (Gt⁻¹ 0 0 * Gt.det * spatialBlock Gt k l) : ℝ) : ℂ) • X k l =
        ((-2 * (Gt⁻¹ 0 0 * Gt.det)) : ℂ) • (((spatialBlock Gt k l : ℝ) : ℂ) • X k l) :=
      fun k l => by rw [smul_smul]; push_cast; ring_nf
    have hd := (posDef_spatialBlock hG).det_pos.ne'
    calc ∑ k, ∑ l, ((-2 * (Gt⁻¹ 0 0 * Gt.det * spatialBlock Gt k l) : ℝ) : ℂ) • X k l
        = ∑ k, ∑ l,
          ((-2 * (Gt⁻¹ 0 0 * Gt.det)) : ℂ) • (((spatialBlock Gt k l : ℝ) : ℂ) • X k l) := by
          simp only [this]
      _ = ((-2 * (Gt⁻¹ 0 0 * Gt.det)) : ℂ) • ∑ k, ∑ l, ((spatialBlock Gt k l : ℝ) : ℂ) • X k l := by
          simp only [Finset.smul_sum]
      _ = _ := by
          rw [hsumX, smul_smul, smul_smul]
          congr 1
          push_cast
          field_simp
  rw [hexp]
  have h3 := h2.trans hval
  rw [← two_smul ℂ] at h3
  exact smul_right_injective _ two_ne_zero h3

/-- `g⁰⁰ det G̃/det G = 1`: (P4) is `𝓗_g² = 1`. -/
theorem inv_zero_zero_mul_det_div {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef) :
    Gt⁻¹ 0 0 * (Gt.det / (spatialBlock Gt).det) = 1 := by
  rw [inv_zero_zero_eq]
  have h1 := hG.det_pos.ne'
  have h2 := (posDef_spatialBlock hG).det_pos.ne'
  field_simp

/-- **(P5) `𝓗_g* = 𝓗_g`** [BDKD07b, §4]. -/
theorem inner_metricHilbertL2 {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hm : 0 < m)
    (hG : Gt.PosDef) (F F' : CliffordFrameL2 m) :
    ⟪metricHilbertL2 Gt F, F'⟫ = ⟪F, metricHilbertL2 Gt F'⟫ := by
  obtain ⟨-, hskew, -, -⟩ := metricRieszL2_properties hm (posDef_spatialBlock hG)
  rw [metricHilbertL2_apply, metricHilbertL2_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_cliffordMulL2, cliffordConj_metricHilbertCoeff hG,
    inner_liftL2 (T' := -metricRieszL2 (spatialBlock Gt) k) (fun f g => by
      rw [hskew, _root_.neg_apply, inner_neg_right])]
  congr 1
  ext A : 1
  simp only [cliffordMulL2_apply, liftL2_apply, _root_.neg_apply, cliffordMulCoeff, neg_mul,
    map_neg, Pi.neg_apply, Complex.ofReal_neg, neg_smul, map_sum, map_smul,
    Finset.sum_neg_distrib, smul_neg, neg_neg]

/-- **(P3) `𝓗_g` is bounded on `L²`** [BDKD07b, §4]. -/
theorem norm_metricHilbertL2_le (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (F : CliffordFrameL2 m) :
    ‖metricHilbertL2 Gt F‖ ≤ ‖metricHilbertL2 Gt‖ * ‖F‖ :=
  (metricHilbertL2 Gt).le_opNorm F

/-- **The unitary normalization** `𝓗̃_g = √(det G/(g⁰⁰ det G̃)) 𝓗_g` [BDKD07b, §4]:
`⟨𝓗̃_g F, 𝓗̃_g F'⟩ = ⟨F, F'⟩` and `𝓗̃_g² = 1`, `m ≥ 1`. -/
theorem metricHilbertL2_unitary (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) :
    (∀ F F' : CliffordFrameL2 m,
      ⟪((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt F,
        ((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt F'⟫ =
        ⟪F, F'⟫) ∧
      ∀ F : CliffordFrameL2 m,
        ((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt
          (((√((spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det)) : ℝ) : ℂ) • metricHilbertL2 Gt F) =
            F := by
  have h1 := inv_zero_zero_mul_det_div hG
  have hc : (spatialBlock Gt).det / (Gt⁻¹ 0 0 * Gt.det) = 1 := by
    have h2 := (posDef_spatialBlock hG).det_pos.ne'
    have h3 := hG.det_pos.ne'
    have h4 : Gt⁻¹ 0 0 * Gt.det = (spatialBlock Gt).det := by
      rw [inv_zero_zero_eq]
      field_simp
    rw [h4, div_self h2]
  simp only [hc, Real.sqrt_one, Complex.ofReal_one, one_smul]
  refine ⟨fun F F' => ?_, fun F => ?_⟩
  · rw [inner_metricHilbertL2 hm hG, metricHilbertL2_sq hm hG, h1, Complex.ofReal_one, one_smul]
  · rw [metricHilbertL2_sq hm hG, h1, Complex.ofReal_one, one_smul]

/-! ## The Fourier symbol -/

/-- **The Fourier symbol of `H_g`** in `ℂ ⊗ Cl_{0,m+1}`,
`F[H_g](η) = ∑ₖ τₖ(η) ⊗ (−√det G̃ e_{k+1})`:
`𝓗_g` is the Fourier multiplier `ē⁰ F[H_g]`. -/
def metricHilbertSymbol (Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (η : EuclideanSpace ℝ (Fin m)) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (m + 1) :=
  ∑ k : Fin m, metricRieszSymbol (spatialBlock Gt) k η ⊗ₜ[ℝ] (-√Gt.det • metricBasis Gt k.succ)

/-- **The Fourier symbol** [BDKD07b, §4, (4)]: `F_g[H_g](x̲) = F[H_g](Gx̲) =
√(det G̃/det G) i x̲/|x̲|` (both sides `0` at `x̲ = 0`). -/
theorem metricHilbertSymbol_eq {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hG : Gt.PosDef)
    (x : EuclideanPoint m) :
    metricHilbertSymbol Gt (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
      (√(Gt.det / (spatialBlock Gt).det) / √(metricSq (spatialBlock Gt) x)) •
        (Complex.I ⊗ₜ[ℝ] metricVector Gt (Fin.cons 0 x)) := by
  have hGs := posDef_spatialBlock hG
  have hU : IsUnit (spatialBlock Gt).det := hGs.isUnit.map Matrix.detMonoidHom
  have hS : metricSq (spatialBlock Gt)⁻¹ (spatialBlock Gt *ᵥ x) = metricSq (spatialBlock Gt) x := by
    rw [metricSq, mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec, metricSq, dotProduct_comm]
  have hv : (spatialBlock Gt)⁻¹ *ᵥ (spatialBlock Gt *ᵥ x) = x := by
    rw [mulVec_mulVec, nonsing_inv_mul _ hU, one_mulVec]
  have hτ : ∀ k, metricRieszSymbol (spatialBlock Gt) k (WithLp.toLp 2 (spatialBlock Gt *ᵥ x)) =
      (-(x k / (√(spatialBlock Gt).det * √(metricSq (spatialBlock Gt) x))) : ℝ) • Complex.I := by
    intro k
    rw [metricRieszSymbol, WithLp.ofLp_toLp, hv, hS, Complex.real_smul]
    push_cast
    ring
  rw [metricHilbertSymbol, metricVector_cons_zero, TensorProduct.tmul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hτ]
  simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
  congr 1
  have hd := (Real.sqrt_pos.2 hGs.det_pos).ne'
  rw [Real.sqrt_div' _ hGs.det_pos.le]
  by_cases hs : √(metricSq (spatialBlock Gt) x) = 0
  · simp [hs]
  · field_simp

/-! ## `𝓗_g` on test functions is the principal value transform -/

theorem contDiff_coord {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ ∞ fun y => 𝔈 (f y)) (A : Finset (Fin (m + 1))) :
    ContDiff ℝ ∞ fun y => 𝔈 (f y) A :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin (m + 1)) => ℝ) A).contDiff.comp hf

theorem hasCompactSupport_coord {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hfc : HasCompactSupport fun y => 𝔈 (f y)) (A : Finset (Fin (m + 1))) :
    HasCompactSupport fun y => 𝔈 (f y) A :=
  hfc.comp_left (g := fun v : EuclideanCliffordCoordinates (m + 1) => v A) rfl

/-- A Clifford-valued test function `f` as an element of `CliffordFrameL2 m`, its frame components
`fₐ(y) = 𝔈(f(y))_A` on `ℝᵐ = EuclideanSpace ℝ (Fin m)`. -/
def cliffordTestL2 {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ ∞ fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y)) :
    CliffordFrameL2 m :=
  WithLp.toLp 2 fun A => (testSchwartz (contDiff_coord hf A) (hasCompactSupport_coord hfc A)).toLp 2

/-- **`𝓗_g` on `L²` extends the principal value transform** [BDKD07b, §4], `m ≥ 1`: for a
Clifford-valued test function `f`, each frame component of `𝓗_g f` is almost everywhere that of
`𝓗_g[f] = ē⁰ (H_g ∗ f)`. -/
theorem metricHilbertL2_cliffordTestL2 (hm : 0 < m) {Gt : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hG : Gt.PosDef) {f : EuclideanPoint m → EuclideanCliffordAlgebra (m + 1)}
    (hf : ContDiff ℝ ∞ fun y => 𝔈 (f y)) (hfc : HasCompactSupport fun y => 𝔈 (f y))
    (A : Finset (Fin (m + 1))) :
    ((metricHilbertL2 Gt (cliffordTestL2 hf hfc)).ofLp A : EuclideanSpace ℝ (Fin m) → ℂ)
      =ᵐ[volume] fun y =>
        ((𝔈 (metricHilbertTransform Gt f (euclideanSpaceEquiv m y)) A : ℝ) : ℂ) := by
  have hGs := posDef_spatialBlock hG
  set c : ℝ := 2 / sphereArea (m + 1)
  have hR : ∀ k B, (metricRieszL2 (spatialBlock Gt) k ((cliffordTestL2 hf hfc).ofLp B) :
      EuclideanSpace ℝ (Fin m) → ℂ) =ᵐ[volume] fun y => ((c * metricConjPoissonLimit
        (spatialBlock Gt) k (fun u => 𝔈 (f (euclideanSpaceEquiv m y - u)) B) : ℝ) : ℂ) :=
    fun k B => metricRieszL2_testSchwartz hm hGs k (contDiff_coord hf B)
      (hasCompactSupport_coord hfc B)
  have hall : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), ∀ k B,
      (metricRieszL2 (spatialBlock Gt) k ((cliffordTestL2 hf hfc).ofLp B) :
        EuclideanSpace ℝ (Fin m) → ℂ) y = ((c * metricConjPoissonLimit (spatialBlock Gt) k
          (fun u => 𝔈 (f (euclideanSpaceEquiv m y - u)) B) : ℝ) : ℂ) := by
    rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro B; exact hR k B
  set F := cliffordTestL2 hf hfc
  have hval : (metricHilbertL2 Gt F).ofLp A = ∑ k : Fin m, ∑ B,
      ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) •
        metricRieszL2 (spatialBlock Gt) k (F.ofLp B) := by
    rw [metricHilbertL2_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [cliffordMulL2_apply, liftL2_apply]
  rw [hval]
  have hsum := Lp.coeFn_finsetSum (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) (p := 2)
    Finset.univ fun k : Fin m => ∑ B, ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) •
      metricRieszL2 (spatialBlock Gt) k (F.ofLp B)
  have hsum2 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), ∀ k : Fin m,
      ((∑ B, ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) •
        metricRieszL2 (spatialBlock Gt) k (F.ofLp B) : L²) : EuclideanSpace ℝ (Fin m) → ℂ) y =
        ∑ B, ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) *
          (metricRieszL2 (spatialBlock Gt) k (F.ofLp B) : EuclideanSpace ℝ (Fin m) → ℂ) y := by
    rw [ae_all_iff]
    intro k
    have h1 := Lp.coeFn_finsetSum (μ := (volume : Measure (EuclideanSpace ℝ (Fin m)))) (p := 2)
      Finset.univ fun B => ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) •
        metricRieszL2 (spatialBlock Gt) k (F.ofLp B)
    have h2 : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin m))), ∀ B,
        ((((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) •
          metricRieszL2 (spatialBlock Gt) k (F.ofLp B) : L²) : EuclideanSpace ℝ (Fin m) → ℂ) y =
          ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ) *
            (metricRieszL2 (spatialBlock Gt) k (F.ofLp B) : EuclideanSpace ℝ (Fin m) → ℂ) y := by
      rw [ae_all_iff]
      intro B
      filter_upwards [Lp.coeFn_smul ((cliffordMulCoeff (metricHilbertCoeff Gt k) A B : ℝ) : ℂ)
        (metricRieszL2 (spatialBlock Gt) k (F.ofLp B))] with y hy
      rw [hy, Pi.smul_apply, smul_eq_mul]
    filter_upwards [h1, h2] with y hy1 hy2
    rw [hy1, Finset.sum_apply]
    exact Finset.sum_congr rfl fun B _ => hy2 B
  filter_upwards [hsum, hsum2, hall] with y hy1 hy2 hy3
  rw [hy1, Finset.sum_apply]
  simp only [hy2, hy3]
  -- the principal value side
  set x := euclideanSpaceEquiv m y
  obtain ⟨-, hconv⟩ := tendsto_metricHilbertConv hG (hf.of_le (by simp)) hfc x
  have hX : metricHilbertConv Gt f x = ∑ p : Fin m × Finset (Fin (m + 1)),
      (√Gt.det * -c * metricConjPoissonLimit (spatialBlock Gt) p.1
        (fun z => 𝔈 (f (x - z)) p.2)) •
          (metricBasis Gt p.1.succ * euclideanCliffordMonomial (m + 1) p.2) := by
    apply (euclideanCliffordCoordinateEquiv (m + 1)).injective
    rw [hconv, map_sum]
    simp only [map_smul]
    rfl
  rw [metricHilbertTransform, hX, Finset.mul_sum, map_sum, Finset.sum_apply,
    Fintype.sum_prod_type, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul, cliffordMulCoeff, metricHilbertCoeff,
    smul_mul_assoc, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
  push_cast
  ring

end CliffordAnalysis
