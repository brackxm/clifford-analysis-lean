/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Real and quaternionic structures on complex vector spaces

[DSS92, I.4.1–I.4.2, pp. 90–95]. On a complex vector space `V` an antilinear `J`
(`J(v + w) = J v + J w`, `J(cv) = c̄ J v`) with `J² = 1` is a **real structure**, with `J² = −1` a
**quaternionic structure**:

* `realPart`, `imagPart`, `isCompl_realPart_imagPart`, `finrank_realPart` — a real structure splits
  `V`, as a real space, into `Re V = {Jv = v}` and `Im V = {Jv = −v} = i Re V` [DSS92, I.4.1.2], and
  `dim_ℝ Re V = dim_ℂ V`; `isRealStructure_star` — conjugation on `ℂ^ι`, the complexification of `ℝ^ι`;
* `realPartComplexifyEquiv`, `complexTensorEquivProd` — a real structure exhibits `V` as the
  complexification `ℂ ⊗_ℝ Re V`, and the complexification of a real `W` is, as a real space, `W ⊕ W`
  [DSS92, I.4.1.4, (4.2)]; with the conjugate space `V*` (`ConjSpace`), **(4.1)**
  `(V_ℝ)_ℂ ≅ V ⊕ V*` by `z ⊗ v ↦ (zv, (z̄v)*)` (`realifyComplexifyEquiv`);
* `quaternionicBasis`, `quaternionicHom` — for a quaternionic structure the operators `i`, `j = J`,
  `k = ij` satisfy `i² = j² = −1`, `ij = −ji` [DSS92, I.4.1.3], so `V` is a vector space over `ℍ`;
  `even_finrank_of_isQuaternionicStructure` — hence `dim_ℂ V = 2 dim_ℍ V` is even;
* `exists_realEquiv_conj_intertwining`, `eq_zero_of_conj_intertwining` — the source's example
  [DSS92, I.4.2.1, pp. 94–95]: `ℂ` acting on `ℂ` by `a v` and by `ā v` gives equivalent real modules,
  through `v ↦ v̄`, but no nonzero complex intertwiner;
* `exists_eq_smul_one_of_commute_irreducible` — **Schur's lemma** [DSS92, I.4.2.1, p. 95]: an operator commuting
  with a family acting irreducibly on a finite-dimensional complex space is a scalar.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Module Quaternion TensorProduct

namespace CliffordAnalysis

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- An **antilinear** map: `J(v + w) = J v + J w`, `J(cv) = c̄ J v`. -/
structure IsAntilinear (J : V → V) : Prop where
  map_add : ∀ v w, J (v + w) = J v + J w
  map_smul : ∀ (c : ℂ) v, J (c • v) = star c • J v

/-- A **real structure**: an antilinear involution [DSS92, I.4.1.2, p. 91]. -/
structure IsRealStructure (J : V → V) : Prop extends IsAntilinear J where
  involutive : ∀ v, J (J v) = v

/-- A **quaternionic structure**: antilinear with `J² = −1` [DSS92, I.4.1.3, p. 92]. -/
structure IsQuaternionicStructure (J : V → V) : Prop extends IsAntilinear J where
  square : ∀ v, J (J v) = -v

namespace IsAntilinear

variable {J : V → V} (hJ : IsAntilinear J)
include hJ

theorem map_zero : J 0 = 0 := by
  have h := hJ.map_add 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem map_real_smul (r : ℝ) (v : V) : J (r • v) = r • J v := by
  rw [← Complex.coe_smul, hJ.map_smul, Complex.star_def, Complex.conj_ofReal, Complex.coe_smul]

theorem map_neg (v : V) : J (-v) = -J v := by
  rw [← neg_one_smul ℝ v, hJ.map_real_smul, neg_one_smul]

/-- An antilinear map as a real-linear map. -/
def toRealLinear : V →ₗ[ℝ] V where
  toFun := J
  map_add' := hJ.map_add
  map_smul' := hJ.map_real_smul

@[simp] theorem toRealLinear_apply (v : V) : hJ.toRealLinear v = J v := rfl

end IsAntilinear

/-! ## Real structures -/

/-- `Re V = {v : J v = v}`. -/
def realPart {J : V → V} (hJ : IsAntilinear J) : Submodule ℝ V :=
  LinearMap.ker (hJ.toRealLinear - LinearMap.id)

/-- `Im V = {v : J v = −v}`. -/
def imagPart {J : V → V} (hJ : IsAntilinear J) : Submodule ℝ V :=
  LinearMap.ker (hJ.toRealLinear + LinearMap.id)

variable {J : V → V}

theorem mem_realPart (hJ : IsAntilinear J) (v : V) : v ∈ realPart hJ ↔ J v = v := by
  simp [realPart, sub_eq_zero]

theorem mem_imagPart (hJ : IsAntilinear J) (v : V) : v ∈ imagPart hJ ↔ J v = -v := by
  simp [imagPart, add_eq_zero_iff_eq_neg]

/-- `Im V = i Re V`. -/
theorem I_smul_mem_imagPart_iff (hJ : IsAntilinear J) (v : V) :
    Complex.I • v ∈ imagPart hJ ↔ v ∈ realPart hJ := by
  rw [mem_imagPart, mem_realPart, hJ.map_smul, Complex.star_def, Complex.conj_I, neg_smul]
  constructor
  · intro h
    have := congrArg (fun w => (-Complex.I) • w) h
    simpa [smul_smul] using this
  · intro h; rw [h]

/-- **`V = Re V ⊕ Im V`** as a real space [DSS92, I.4.1.2, p. 91]. -/
theorem isCompl_realPart_imagPart (hJ : IsRealStructure J) :
    IsCompl (realPart hJ.toIsAntilinear) (imagPart hJ.toIsAntilinear) := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro v h1 h2'
    rw [mem_realPart] at h1
    rw [mem_imagPart, h1] at h2'
    have h3 : (2 : ℝ) • v = 0 := by
      rw [two_smul]; nth_rewrite 2 [h2']; exact add_neg_cancel v
    exact (smul_eq_zero.1 h3).resolve_left h2
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hv : v = (2 : ℝ)⁻¹ • (v + J v) + (2 : ℝ)⁻¹ • (v - J v) := by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ v, smul_smul, inv_mul_cancel₀ h2, one_smul]
    rw [hv]
    refine Submodule.add_mem_sup ?_ ?_
    · rw [mem_realPart, hJ.map_real_smul, hJ.map_add, hJ.involutive, add_comm]
    · rw [mem_imagPart, hJ.map_real_smul, sub_eq_add_neg, hJ.map_add, hJ.map_neg, hJ.involutive,
        ← smul_neg, neg_add, neg_neg, add_comm]

/-- Multiplication by `i`, a real isomorphism `Re V ≃ Im V`. -/
def realPartEquivImagPart (hJ : IsAntilinear J) : realPart hJ ≃ₗ[ℝ] imagPart hJ where
  toFun v := ⟨Complex.I • (v : V), (I_smul_mem_imagPart_iff hJ v).2 v.2⟩
  invFun w := ⟨(-Complex.I) • (w : V), by
    rw [← I_smul_mem_imagPart_iff, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    exact w.2⟩
  map_add' v w := by ext; simp [smul_add]
  map_smul' r v := by ext; simp [smul_comm (Complex.I) r]
  left_inv v := by ext; simp [smul_smul]
  right_inv w := by ext; simp [smul_smul]

/-- **`dim_ℝ Re V = dim_ℂ V`**: `Re V` is a real form of `V`. -/
theorem finrank_realPart [FiniteDimensional ℂ V] (hJ : IsRealStructure J) :
    finrank ℝ (realPart hJ.toIsAntilinear) = finrank ℂ V := by
  have hc := Submodule.finrank_add_eq_of_isCompl (isCompl_realPart_imagPart hJ)
  rw [← (realPartEquivImagPart hJ.toIsAntilinear).finrank_eq, finrank_real_of_complex] at hc
  omega

/-- Conjugation on `ℂ^ι` is a real structure, the real part the real vectors. -/
theorem isRealStructure_star (ι : Type*) : IsRealStructure (V := ι → ℂ) star where
  map_add v w := star_add v w
  map_smul c v := by funext i; simp
  involutive v := star_star v

/-! ## Complexification -/

/-- **(4.2)** [DSS92, I.4.1.4, p. 93]: the complexification of a real space, as a real space, is
`W ⊕ W`. -/
def complexTensorEquivProd (W : Type*) [AddCommGroup W] [Module ℝ W] :
    ℂ ⊗[ℝ] W ≃ₗ[ℝ] W × W :=
  (TensorProduct.congr Complex.equivRealProdLm (LinearEquiv.refl ℝ W)).trans
    ((TensorProduct.prodLeft ℝ ℝ ℝ ℝ W).trans
      (LinearEquiv.prodCongr (TensorProduct.lid ℝ W) (TensorProduct.lid ℝ W)))

/-- `z ⊗ v ↦ z v` on the real part, complex linear. -/
def realPartComplexify (hJ : IsAntilinear J) : ℂ ⊗[ℝ] realPart hJ →ₗ[ℂ] V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z => (LinearMap.restrictScalars ℝ (LinearMap.lsmul ℂ V z)).comp (realPart hJ).subtype
      map_add' := fun z w => by ext v; simp
      map_smul' := fun c z => by ext v; simp [mul_smul] }

theorem realPartComplexify_tmul (hJ : IsAntilinear J) (z : ℂ) (v : realPart hJ) :
    realPartComplexify hJ (z ⊗ₜ v) = z • (v : V) := rfl

/-- **A real structure exhibits `V` as the complexification of `Re V`** [DSS92, I.4.1.2, p. 91]:
`ℂ ⊗_ℝ Re V ≃ V`, `z ⊗ v ↦ z v`, for `V` finite-dimensional. -/
theorem bijective_realPartComplexify [FiniteDimensional ℂ V] (hJ : IsRealStructure J) :
    Function.Bijective (realPartComplexify hJ.toIsAntilinear) := by
  have hsurj : Function.Surjective (realPartComplexify hJ.toIsAntilinear) := by
    intro v
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
      ((isCompl_realPart_imagPart hJ).codisjoint.eq_top ▸ Submodule.mem_top (x := v))
    have hb' : (-Complex.I) • b ∈ realPart hJ.toIsAntilinear := by
      rw [← I_smul_mem_imagPart_iff, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
      exact hb
    refine ⟨1 ⊗ₜ ⟨a, ha⟩ + Complex.I ⊗ₜ ⟨(-Complex.I) • b, hb'⟩, ?_⟩
    rw [map_add, realPartComplexify_tmul, realPartComplexify_tmul]
    simp [smul_smul]
  have hfr : finrank ℂ (ℂ ⊗[ℝ] realPart hJ.toIsAntilinear) = finrank ℂ V := by
    rw [Module.finrank_baseChange, finrank_realPart hJ]
  have : FiniteDimensional ℝ (realPart hJ.toIsAntilinear) := by
    have : FiniteDimensional ℝ V := Module.Finite.trans ℂ V
    exact FiniteDimensional.finiteDimensional_submodule _
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).2 hsurj, hsurj⟩

/-- `ℂ ⊗_ℝ Re V ≃ₗ[ℂ] V` for a real structure on a finite-dimensional `V`. -/
def realPartComplexifyEquiv [FiniteDimensional ℂ V] (hJ : IsRealStructure J) :
    ℂ ⊗[ℝ] realPart hJ.toIsAntilinear ≃ₗ[ℂ] V :=
  LinearEquiv.ofBijective _ (bijective_realPartComplexify hJ)

/-! ## The conjugate space -/

/-- **The conjugate space** `V*` [DSS92, I.4.1.1, p. 90]: `V` with `λ v* = (λ̄ v)*`. -/
def ConjSpace (V : Type*) := V

namespace ConjSpace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

instance : AddCommGroup (ConjSpace V) := inferInstanceAs (AddCommGroup V)

instance : Module ℂ (ConjSpace V) :=
  Module.compHom (R := ℂ) (M := V) (starRingEnd ℂ)

/-- The `*`-map `V → V*`, antilinear. -/
def star : V ≃+ ConjSpace V := AddEquiv.refl V

theorem smul_star (c : ℂ) (v : V) : c • star v = star ((starRingEnd ℂ) c • v) := rfl

end ConjSpace

/-- `z ⊗ v ↦ (zv, (z̄ v)*)`, complex linear. -/
def realifyComplexify : ℂ ⊗[ℝ] V →ₗ[ℂ] V × ConjSpace V :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun z =>
        { toFun := fun v => (z • v, ConjSpace.star ((starRingEnd ℂ) z • v))
          map_add' := fun v w => by simp [smul_add]
          map_smul' := fun r v => by
            ext
            · simp [smul_comm z r]
            · change ConjSpace.star (V := V) ((starRingEnd ℂ) z • (r • v)) =
                (r : ℂ) • ConjSpace.star (V := V) ((starRingEnd ℂ) z • v)
              rw [ConjSpace.smul_star, Complex.conj_ofReal, smul_comm ((r : ℂ)), Complex.coe_smul] }
      map_add' := fun z w => by ext v <;> simp [add_smul]
      map_smul' := fun c z => by
        ext v
        · simp [mul_smul]
        · simp [mul_smul]; rfl }

theorem realifyComplexify_tmul (z : ℂ) (v : V) :
    realifyComplexify (z ⊗ₜ v) = (z • v, ConjSpace.star ((starRingEnd ℂ) z • v)) := rfl

/-- The inverse `(a, b*) ↦ 1 ⊗ ½(a + b) + i ⊗ ½(−i)(a − b)`. -/
def realifyComplexifyInv (p : V × ConjSpace V) : ℂ ⊗[ℝ] V :=
  (1 : ℂ) ⊗ₜ ((1 / 2 : ℝ) • (p.1 + ConjSpace.star.symm p.2)) +
    Complex.I ⊗ₜ ((1 / 2 : ℝ) • ((-Complex.I) • (p.1 - ConjSpace.star.symm p.2)))

theorem realifyComplexifyInv_add (p q : V × ConjSpace V) :
    realifyComplexifyInv (p + q) = realifyComplexifyInv p + realifyComplexifyInv q := by
  simp only [realifyComplexifyInv, Prod.fst_add, Prod.snd_add, map_add]
  rw [show p.1 + q.1 + (ConjSpace.star.symm p.2 + ConjSpace.star.symm q.2) =
      (p.1 + ConjSpace.star.symm p.2) + (q.1 + ConjSpace.star.symm q.2) by abel,
    show p.1 + q.1 - (ConjSpace.star.symm p.2 + ConjSpace.star.symm q.2) =
      (p.1 - ConjSpace.star.symm p.2) + (q.1 - ConjSpace.star.symm q.2) by abel]
  simp only [smul_add, TensorProduct.tmul_add]
  abel

/-- **(4.1)** [DSS92, I.4.1.4, p. 93]: `(V_ℝ)_ℂ ≅ V ⊕ V*`, by `z ⊗ v ↦ (zv, (z̄v)*)`. -/
theorem bijective_realifyComplexify :
    Function.Bijective (realifyComplexify (V := V)) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨realifyComplexifyInv, fun t => ?_, fun p => ?_⟩
  · induction t using TensorProduct.inductionOn with
    | tmul z v =>
      rw [realifyComplexify_tmul, realifyComplexifyInv]
      simp only [AddEquiv.symm_apply_apply]
      have h1 : (1 / 2 : ℝ) • (z • v + (starRingEnd ℂ) z • v) = z.re • v := by
        rw [← add_smul, ← Complex.coe_smul, smul_smul, ← Complex.coe_smul, Complex.add_conj]
        congr 1; push_cast; ring
      have h2 : (1 / 2 : ℝ) • ((-Complex.I) • (z • v - (starRingEnd ℂ) z • v)) = z.im • v := by
        rw [← sub_smul, smul_smul, ← Complex.coe_smul, smul_smul, ← Complex.coe_smul, Complex.sub_conj]
        congr 1; push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [h1, h2, TensorProduct.tmul_smul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      congr 1
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    | add x y hx hy => rw [map_add, realifyComplexifyInv_add, hx, hy]
  · obtain ⟨a, b⟩ := p
    set b' : V := ConjSpace.star.symm b
    have hb : b = ConjSpace.star b' := (AddEquiv.apply_symm_apply _ b).symm
    simp only [realifyComplexifyInv, map_add, realifyComplexify_tmul, map_one, one_smul,
      Complex.conj_I]
    have hI : Complex.I • ((1 / 2 : ℝ) • ((-Complex.I) • (a - b'))) = (1 / 2 : ℝ) • (a - b') := by
      rw [smul_comm, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    have hI' : (-Complex.I) • ((1 / 2 : ℝ) • ((-Complex.I) • (a - b'))) =
        -((1 / 2 : ℝ) • (a - b')) := by
      rw [smul_comm, smul_smul, neg_mul_neg, Complex.I_mul_I, neg_one_smul, smul_neg]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add]
      rw [hI, ← smul_add]
      rw [show a + b' + (a - b') = (2 : ℝ) • a by rw [two_smul]; abel, smul_smul]
      norm_num
    · simp only [Prod.snd_add]
      rw [hI', ← map_add, hb, ← smul_neg, ← smul_add]
      congr 1
      rw [AddEquiv.symm_apply_apply,
        show a + b' + -(a - b') = (2 : ℝ) • b' by rw [two_smul]; abel, smul_smul]
      norm_num

/-- **(4.1)** as a complex linear equivalence, `(V_ℝ)_ℂ ≃ V × V*`. -/
def realifyComplexifyEquiv : ℂ ⊗[ℝ] V ≃ₗ[ℂ] V × ConjSpace V :=
  LinearEquiv.ofBijective realifyComplexify bijective_realifyComplexify

/-! ## Quaternionic structures -/

/-- Multiplication by `i`, as a real-linear operator. -/
def complexIOperator (V : Type*) [AddCommGroup V] [Module ℂ V] : V →ₗ[ℝ] V where
  toFun v := Complex.I • v
  map_add' v w := smul_add _ v w
  map_smul' r v := smul_comm Complex.I r v

/-- **The quaternionic units** [DSS92, I.4.1.3, p. 92]: `i v = iv`, `j = J`, `k = ij`, with
`i² = j² = −1` and `ij = −ji`, a quaternion basis of `End_ℝ V`. -/
def quaternionicBasis (hJ : IsQuaternionicStructure J) :
    QuaternionAlgebra.Basis (Module.End ℝ V) (-1 : ℝ) 0 (-1) where
  i := complexIOperator V
  j := hJ.toRealLinear
  k := complexIOperator V * hJ.toRealLinear
  i_mul_i := by
    ext v
    simp [complexIOperator, smul_smul]
  j_mul_j := by
    ext v
    simp [hJ.square]
  i_mul_j := rfl
  j_mul_i := by
    ext v
    simp [complexIOperator, hJ.map_smul]

/-- `ℍ` acting on `V` through a quaternionic structure. -/
def quaternionicHom (hJ : IsQuaternionicStructure J) : ℍ[ℝ] →ₐ[ℝ] Module.End ℝ V :=
  (quaternionicBasis hJ).liftHom

/-- **A quaternionic structure makes `V` a vector space over `ℍ`, so `dim_ℂ V = 2 dim_ℍ V` is
even** [DSS92, I.4.1.3, p. 92]. -/
theorem even_finrank_of_isQuaternionicStructure (hJ : IsQuaternionicStructure J) :
    Even (finrank ℂ V) := by
  let _ : Module ℍ[ℝ] V := Module.compHom V (quaternionicHom hJ).toRingHom
  have : IsScalarTower ℝ ℍ[ℝ] V := ⟨fun r q v => by
    change (quaternionicHom hJ) (r • q) v = r • (quaternionicHom hJ) q v
    rw [map_smul]; rfl⟩
  have h := Module.finrank_mul_finrank ℝ ℍ[ℝ] V
  rw [Quaternion.finrank_eq_four, finrank_real_of_complex] at h
  exact ⟨finrank ℍ[ℝ] V, by omega⟩

/-! ## Real versus complex equivalence -/

/-- The source's example [DSS92, I.4.2.1, pp. 94–95], `ℂ` acting on `ℂ` by `a v` and by `ā v`: the
real modules are equivalent, through `v ↦ v̄`. -/
theorem exists_realEquiv_conj_intertwining :
    ∃ F : ℂ ≃ₗ[ℝ] ℂ, ∀ a v : ℂ, F (a * v) = (starRingEnd ℂ) a * F v :=
  ⟨Complex.conjAe.toLinearEquiv, fun a v => by simp⟩

/-- … but there is no nonzero complex intertwiner: `F(iv) = iF(v)` and `F(iv) = −iF(v)`. -/
theorem eq_zero_of_conj_intertwining (F : ℂ →ₗ[ℂ] ℂ)
    (hF : ∀ a v : ℂ, F (a * v) = (starRingEnd ℂ) a * F v) : F = 0 := by
  refine LinearMap.ext fun v => ?_
  have h1 := hF Complex.I v
  rw [← smul_eq_mul, map_smul, smul_eq_mul, Complex.conj_I] at h1
  have h2 : (2 * Complex.I) * F v = 0 := by linear_combination h1
  simpa [Complex.I_ne_zero] using h2

/-! ## Schur's lemma -/

/-- **Schur's lemma** [DSS92, I.4.2.1, p. 95]: on a finite-dimensional complex space, an operator
commuting with a family acting irreducibly is a scalar. -/
theorem exists_eq_smul_one_of_commute_irreducible [FiniteDimensional ℂ V] [Nontrivial V]
    (𝒜 : Set (Module.End ℂ V))
    (hirr : ∀ W : Submodule ℂ V, (∀ T ∈ 𝒜, ∀ w ∈ W, T w ∈ W) → W = ⊥ ∨ W = ⊤)
    (C : Module.End ℂ V) (hC : ∀ T ∈ 𝒜, Commute C T) : ∃ c : ℂ, C = c • 1 := by
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue C
  refine ⟨c, ?_⟩
  set W := Module.End.eigenspace C c
  have hinv : ∀ T ∈ 𝒜, ∀ w ∈ W, T w ∈ W := by
    intro T hT w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [← Module.End.mul_apply, (hC T hT).eq, Module.End.mul_apply, hw, map_smul]
  rcases hirr W hinv with h | h
  · exact absurd h hc
  · ext v
    have hv : v ∈ W := h ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hv
    simp [hv]

end CliffordAnalysis
