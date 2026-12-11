/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SpinorValued

/-!
# The complex structure extended to `ℂ_{2n}`

[BBDeSESS07, §§5–6]: the complex structure `J (x, y) = (y, −x)` of `ℝ^{2n}` (`jVec`), `J eⱼ =
−e_{n+j}`, `J e_{n+j} = eⱼ`, keeps the quadratic form, so it extends to an algebra automorphism `𝒥`
of `Cl_{0,2n}` (`cliffordJ`, `CliffordAlgebra.map`) and, complex-linearly, of `ℂ_{2n}`
(`complexJ`), with `𝒥² = ·̃` the main involution (`complexJ_complexJ`). It multiplies `𝔣ⱼ` by `−i`
and `𝔣ⱼ†` by `i` (`complexJ_witt`, `complexJ_wittDagger`), so fixes `I` (`complexJ_hermIdem`).

Acting pointwise on smooth functions (`smoothJ`), it carries `∂_X` to `∂_{X|}` and `∂_{X|}` to `−∂_X`
(`smoothJ_dirac`, `smoothJ_twistedDirac`), so `F` is `∂_X`-monogenic iff `𝒥[F]` is
`∂_{X|}`-monogenic (`dirac_eq_zero_iff_twistedDirac_smoothJ`), and with the pointwise complex
conjugation `F ↦ F̄` (`smoothConjCC`, which commutes with `∂_X` and `∂_{X|}`, the `eₐ` being real) an
`F` is `h`-monogenic iff `Re F`, `Im F`, `𝒥[Re F]`, `𝒥[Im F]` are all `∂_X`-monogenic
(`hMonogenic_iff_re_im`).

For `G` with values in `ℂ_n` (`cliffordN`), `𝒥[e_A] I = i^{|A|} e_A I` for `A ⊆ {1, …, n}`
(`complexJ_monomial_mul_hermIdem`, by induction on `A`: `e_{n+j} I = −i eⱼ I`), so
`𝒥[G I] = ∑ₖ iᵏ [G]ₖ I` (`complexJ_mul_hermIdem`), the `(G₀ + iG₁ − G₂ − iG₃) I` of the source,
`G_j` the part of `G` of degrees `≡ j mod 4` (`smoothJ_mulRight_hermIdem`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis ClassicalAnalysis.CliffordGens

open scoped TensorProduct


namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)
local notation "𝔈" => complexEucGens (n + n)

/-! ## `𝒥` on `ℂ_{2n}` -/

/-- `J (x, y) = (y, −x)` on coordinates. -/
def jFun (v : Fin (n + n) → ℝ) : Fin (n + n) → ℝ :=
  Fin.append (fun j => v (Fin.natAdd n j)) (fun j => -v (Fin.castAdd n j))

theorem jFun_castAdd (v : Fin (n + n) → ℝ) (j : Fin n) :
    jFun v (Fin.castAdd n j) = v (Fin.natAdd n j) := by
  rw [jFun, Fin.append_left]

theorem jFun_natAdd (v : Fin (n + n) → ℝ) (j : Fin n) :
    jFun v (Fin.natAdd n j) = -v (Fin.castAdd n j) := by
  rw [jFun, Fin.append_right]

variable (n) in
/-- **The complex structure `J (x, y) = (y, −x)`** of `ℝ^{2n}`. -/
def jVec : (Fin (n + n) → ℝ) →ₗ[ℝ] (Fin (n + n) → ℝ) where
  toFun := jFun
  map_add' v w := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp only [jFun_castAdd, jFun_natAdd, Pi.add_apply, neg_add]
  map_smul' c v := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp only [jFun_castAdd, jFun_natAdd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_neg]

private theorem jVec_castAdd (v : Fin (n + n) → ℝ) (j : Fin n) :
    jVec n v (Fin.castAdd n j) = v (Fin.natAdd n j) := jFun_castAdd v j

private theorem jVec_natAdd (v : Fin (n + n) → ℝ) (j : Fin n) :
    jVec n v (Fin.natAdd n j) = -v (Fin.castAdd n j) := jFun_natAdd v j

private theorem jVec_jVec (v : Fin (n + n) → ℝ) : jVec n (jVec n v) = -v := by
  funext a
  refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
    simp only [jVec_castAdd, jVec_natAdd, Pi.neg_apply]

theorem euclideanQuadraticForm_jVec (v : Fin (n + n) → ℝ) :
    euclideanQuadraticForm (n + n) (jVec n v) = euclideanQuadraticForm (n + n) v := by
  rw [euclideanQuadraticForm_eq_neg_sum, euclideanQuadraticForm_eq_neg_sum, Fin.sum_univ_add,
    Fin.sum_univ_add]
  simp only [jVec_castAdd, jVec_natAdd, neg_sq]
  ring

variable (n) in
/-- `J` as an isometry of the quadratic form. -/
def jIsometry : (euclideanQuadraticForm (n + n)).Isometry (euclideanQuadraticForm (n + n)) where
  toLinearMap := jVec n
  map_app' := euclideanQuadraticForm_jVec

theorem jIsometry_apply (v : Fin (n + n) → ℝ) : jIsometry n v = jVec n v := rfl

variable (n) in
/-- **`𝒥` on `Cl_{0,2n}`**: the algebra automorphism extending `J`. -/
def cliffordJ : EuclideanCliffordAlgebra (n + n) →ₐ[ℝ] EuclideanCliffordAlgebra (n + n) :=
  CliffordAlgebra.map (jIsometry n)

variable (n) in
/-- **[BBDeSESS07, Definition 5.1]: `𝒥` on `ℂ_{2n}`**, `𝒥[1] = 1`, `𝒥[eⱼ] = −e_{n+j}`,
`𝒥[e_{n+j}] = eⱼ`, multiplicative and complex-linear. -/
def complexJ : 𝔸 →ₐ[ℂ] 𝔸 := Algebra.TensorProduct.map (AlgHom.id ℂ ℂ) (cliffordJ n)

private theorem complexJ_tmul (c : ℂ) (b : EuclideanCliffordAlgebra (n + n)) :
    complexJ n (c ⊗ₜ b) = c ⊗ₜ cliffordJ n b := rfl

theorem standardBasisVector_castAdd_jVec (j : Fin n) :
    jVec n (standardBasisVector (Fin.castAdd n j)) = -standardBasisVector (Fin.natAdd n j) := by
  funext a
  have := j.isLt
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · have := k.isLt
    rw [jVec_castAdd]
    simp only [standardBasisVector, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
      Pi.neg_apply]
    split_ifs <;> first | omega | norm_num
  · have := k.isLt
    rw [jVec_natAdd]
    simp only [standardBasisVector, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd,
      Pi.neg_apply]
    split_ifs <;> first | omega | norm_num

theorem standardBasisVector_natAdd_jVec (j : Fin n) :
    jVec n (standardBasisVector (Fin.natAdd n j)) = standardBasisVector (Fin.castAdd n j) := by
  funext a
  have := j.isLt
  refine Fin.addCases (fun k => ?_) (fun k => ?_) a
  · have := k.isLt
    rw [jVec_castAdd]
    simp only [standardBasisVector, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | norm_num
  · have := k.isLt
    rw [jVec_natAdd]
    simp only [standardBasisVector, Pi.single_apply, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
    split_ifs <;> first | omega | norm_num

/-- `𝒥[eⱼ] = −e_{n+j}`. -/
theorem cliffordJ_generator_castAdd (j : Fin n) :
    cliffordJ n (euclideanCliffordGenerator (Fin.castAdd n j)) =
      -euclideanCliffordGenerator (Fin.natAdd n j) := by
  rw [euclideanCliffordGenerator, cliffordJ, CliffordAlgebra.map_apply_ι, jIsometry_apply,
    standardBasisVector_castAdd_jVec, map_neg]; rfl

/-- `𝒥[e_{n+j}] = eⱼ`. -/
theorem cliffordJ_generator_natAdd (j : Fin n) :
    cliffordJ n (euclideanCliffordGenerator (Fin.natAdd n j)) =
      euclideanCliffordGenerator (Fin.castAdd n j) := by
  rw [euclideanCliffordGenerator, cliffordJ, CliffordAlgebra.map_apply_ι, jIsometry_apply,
    standardBasisVector_natAdd_jVec]; rfl

theorem complexJ_G_castAdd (j : Fin n) :
    complexJ n ((𝔈).G (Fin.castAdd n j)) = -(𝔈).G (Fin.natAdd n j) := by
  change complexJ n ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd n j)) =
    -((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd n j))
  rw [complexJ_tmul, euclideanCliffordGenerator, cliffordJ, CliffordAlgebra.map_apply_ι,
    jIsometry_apply, standardBasisVector_castAdd_jVec, map_neg, TensorProduct.tmul_neg]
  rfl

theorem complexJ_G_natAdd (j : Fin n) :
    complexJ n ((𝔈).G (Fin.natAdd n j)) = (𝔈).G (Fin.castAdd n j) := by
  change complexJ n ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.natAdd n j)) =
    (1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd n j)
  rw [complexJ_tmul, euclideanCliffordGenerator, cliffordJ, CliffordAlgebra.map_apply_ι,
    jIsometry_apply, standardBasisVector_natAdd_jVec]
  rfl

/-- **`𝒥² = ·̃`**, the main involution. -/
theorem complexJ_complexJ (x : 𝔸) : complexJ n (complexJ n x) = complexInvolute (n + n) x := by
  have h : (cliffordJ n).comp (cliffordJ n) = CliffordAlgebra.involute := by
    apply CliffordAlgebra.hom_ext
    refine LinearMap.ext fun v => ?_
    simp [cliffordJ, jIsometry_apply, jVec_jVec]
  induction x using TensorProduct.inductionOn with
  | tmul c b =>
    rw [complexJ_tmul, complexJ_tmul, complexInvolute_tmul, ← AlgHom.comp_apply, h]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

private theorem complexJ_injective : Function.Injective (complexJ n) := fun x y h => by
  apply complexInvolute_injective
  rw [← complexJ_complexJ, ← complexJ_complexJ, h]

theorem complexJ_witt (j : Fin n) : complexJ n ((𝔈).witt j) = (-Complex.I) • (𝔈).witt j := by
  rw [(𝔈).witt_eq, map_smul, map_sub, map_smul, complexJ_G_castAdd, complexJ_G_natAdd]
  match_scalars <;> simp [Complex.ext_iff]

theorem complexJ_wittDagger (j : Fin n) :
    complexJ n ((𝔈).wittDagger j) = Complex.I • (𝔈).wittDagger j := by
  rw [(𝔈).wittDagger_eq, map_neg, map_smul, map_add, map_smul, complexJ_G_castAdd,
    complexJ_G_natAdd]
  match_scalars <;> simp [Complex.ext_iff]

/-- **`𝒥[I] = I`**: `𝒥[𝔣ⱼ𝔣ⱼ†] = (−i𝔣ⱼ)(i𝔣ⱼ†) = 𝔣ⱼ𝔣ⱼ†`. -/
theorem complexJ_hermIdem : complexJ n (𝔈).hermIdem = (𝔈).hermIdem := by
  have h : ∀ j, complexJ n ((𝔈).wittIdem j) = (𝔈).wittIdem j := fun j => by
    rw [CliffordGens.wittIdem, map_mul, complexJ_witt, complexJ_wittDagger, smul_mul_smul_comm]
    simp
  rw [CliffordGens.hermIdem, map_list_prod, List.map_ofFn]
  congr 1
  exact List.ofFn_inj.mpr (funext h)

/-! ## `𝒥` on smooth functions -/

variable (n) in
/-- **`𝒥` acting pointwise** on smooth functions, `𝒥[F](X) = 𝒥[F(X)]`. -/
def smoothJ : Module.End ℂ (cliffordSmoothFun (n + n)) := smoothPointwiseCC (complexJ n).toLinearMap

private theorem smoothPointwiseCC_smoothCliffordOpCC {m : ℕ}
    (T : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m →ₐ[ℂ] ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)
    (lam : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) (g : cliffordSmoothFun m) :
    smoothPointwiseCC T.toLinearMap (smoothCliffordOpCC lam g) =
      smoothCliffordOpCC (T lam) (smoothPointwiseCC T.toLinearMap g) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [smoothPointwiseCC_apply, smoothCliffordOpCC_apply, smoothCliffordOpCC_apply,
      smoothPointwiseCC_apply]
    set w := (coordEquiv m).symm (g ξ)
    have hw : g ξ = coordOf w := (coordOf_coordEquiv_symm _).symm
    rw [hw, cliffordMulCC_coordOf, coordEquiv_symm_coordOf, cliffordMulCC_coordOf,
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul]

private theorem smoothJ_G (a : Fin (n + n)) (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((smoothDiracWeylC (n + n)).G a g) =
      smoothCliffordOpCC (complexJ n ((𝔈).G a)) (smoothJ n g) := by
  rw [← smoothCliffordOpCC_gen, smoothJ, smoothPointwiseCC_smoothCliffordOpCC]

private theorem smoothJ_D (a : Fin (n + n)) (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((smoothDiracWeylC (n + n)).D a g) = (smoothDiracWeylC (n + n)).D a (smoothJ n g) :=
  (D_smoothPointwiseCC _ a g).symm

/-- **`𝒥[∂_X F] = ∂_{X|} 𝒥[F]`** [BBDeSESS07, proof of Proposition 5.2]. -/
theorem smoothJ_dirac (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((smoothDiracWeylC (n + n)).dirac g) =
      (smoothDiracWeylC (n + n)).twistedDirac (smoothJ n g) := by
  rw [DiracWeylSystem.dirac, LinearMap.sum_apply, map_sum, Fin.sum_univ_add]
  simp only [DiracWeylSystem.twistedDirac, LinearMap.sum_apply, mul_apply_eq_comp,
    LinearMap.sub_apply, smoothJ_G, smoothJ_D, complexJ_G_castAdd, complexJ_G_natAdd, map_neg,
    smoothCliffordOpCC_gen, LinearMap.neg_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  abel

/-- **`𝒥[∂_{X|} F] = −∂_X 𝒥[F]`** [BBDeSESS07, proof of Proposition 5.2]. -/
private theorem smoothJ_twistedDirac (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((smoothDiracWeylC (n + n)).twistedDirac g) =
      -(smoothDiracWeylC (n + n)).dirac (smoothJ n g) := by
  rw [DiracWeylSystem.twistedDirac, LinearMap.sum_apply, map_sum]
  simp only [DiracWeylSystem.dirac, LinearMap.sum_apply, Fin.sum_univ_add, mul_apply_eq_comp,
    LinearMap.sub_apply, LinearMap.add_apply, smoothJ_G, smoothJ_D, complexJ_G_castAdd, complexJ_G_natAdd, map_neg,
    smoothCliffordOpCC_gen, LinearMap.neg_apply, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    map_sub, neg_add_rev]
  abel

private theorem smoothJ_injective : Function.Injective (smoothJ n) := fun g h hgh =>
  cliffordSmoothFun.ext fun ξ => by
    have := congrArg (fun f : cliffordSmoothFun (n + n) => f ξ) hgh
    simp only [smoothJ, smoothPointwiseCC_apply, AlgHom.toLinearMap_apply] at this
    have := complexJ_injective (coordOf_injective this)
    simpa using congrArg (coordEquiv (n + n)) this

/-- **[BBDeSESS07, Proposition 5.2]**: `F` is `∂_X`-monogenic iff `𝒥[F]` is `∂_{X|}`-monogenic, and
`∂_{X|}`-monogenic iff `𝒥[F]` is `∂_X`-monogenic. -/
theorem dirac_eq_zero_iff_twistedDirac_smoothJ (g : cliffordSmoothFun (n + n)) :
    ((smoothDiracWeylC (n + n)).dirac g = 0 ↔
        (smoothDiracWeylC (n + n)).twistedDirac (smoothJ n g) = 0) ∧
      ((smoothDiracWeylC (n + n)).twistedDirac g = 0 ↔
        (smoothDiracWeylC (n + n)).dirac (smoothJ n g) = 0) := by
  refine ⟨⟨fun h => by rw [← smoothJ_dirac, h, map_zero],
    fun h => smoothJ_injective (by rw [smoothJ_dirac, h, map_zero])⟩,
    ⟨fun h => by rw [← neg_eq_zero, ← smoothJ_twistedDirac, h, map_zero],
    fun h => smoothJ_injective (by rw [smoothJ_twistedDirac, h, neg_zero, map_zero])⟩⟩

/-! ## Real and imaginary parts -/

variable (n) in
/-- The complex conjugation `c ⊗ b ↦ c̄ ⊗ b` of `ℂ_{2n}`, a real algebra map. -/
def complexConjCl : 𝔸 →ₐ[ℝ] 𝔸 :=
  Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ _)

private theorem complexConjCl_tmul (c : ℂ) (b : EuclideanCliffordAlgebra (n + n)) :
    complexConjCl n (c ⊗ₜ b) = starRingEnd ℂ c ⊗ₜ b := rfl

private theorem complexConjCl_smul (c : ℂ) (x : 𝔸) :
    complexConjCl n (c • x) = starRingEnd ℂ c • complexConjCl n x := by
  induction x using TensorProduct.inductionOn with
  | tmul d b =>
    rw [TensorProduct.smul_tmul', complexConjCl_tmul, complexConjCl_tmul, smul_eq_mul, map_mul,
      TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

private theorem complexConjCl_G (a : Fin (n + n)) : complexConjCl n ((𝔈).G a) = (𝔈).G a := by
  simp [complexEucGens, complexConjCl_tmul]

variable (n) in
/-- The pointwise conjugation as a real-linear map of the coordinate space. -/
def conjCoordLin : CliffordCoordVec (n + n) →ₗ[ℝ] CliffordCoordVec (n + n) :=
  ((coordEquiv (n + n)).toLinearMap.restrictScalars ℝ) ∘ₗ (complexConjCl n).toLinearMap ∘ₗ
    ((coordEquiv (n + n)).symm.toLinearMap.restrictScalars ℝ)

variable (n) in
/-- **`F ↦ F̄`**, the pointwise complex conjugation of smooth functions. -/
def smoothConjCC (g : cliffordSmoothFun (n + n)) : cliffordSmoothFun (n + n) :=
  ⟨fun ξ => conjCoordLin n (g ξ), mem_cliffordSmoothFun.2 <|
    (LinearMap.toContinuousLinearMap (conjCoordLin n)).contDiff.comp
      (cliffordSmoothFun.contDiff g)⟩

private theorem smoothConjCC_apply (g : cliffordSmoothFun (n + n)) (ξ : EuclideanSpace ℝ (Fin (n + n))) :
    smoothConjCC n g ξ = coordOf (complexConjCl n ((coordEquiv (n + n)).symm (g ξ))) := rfl

private theorem smoothConjCC_add (g h : cliffordSmoothFun (n + n)) :
    smoothConjCC n (g + h) = smoothConjCC n g + smoothConjCC n h :=
  cliffordSmoothFun.ext fun ξ => by simp [smoothConjCC]

private theorem smoothConjCC_smul (c : ℂ) (g : cliffordSmoothFun (n + n)) :
    smoothConjCC n (c • g) = starRingEnd ℂ c • smoothConjCC n g :=
  cliffordSmoothFun.ext fun ξ => by
    simp only [smoothConjCC_apply, Submodule.coe_smul, Pi.smul_apply, map_smul,
      complexConjCl_smul, coordOf_smul]

private theorem smoothConjCC_D (a : Fin (n + n)) (g : cliffordSmoothFun (n + n)) :
    smoothConjCC n ((smoothDiracWeylC (n + n)).D a g) = (smoothDiracWeylC (n + n)).D a (smoothConjCC n g) :=
  cliffordSmoothFun.ext fun ξ => by
    set L := LinearMap.toContinuousLinearMap (conjCoordLin n)
    change L ((smoothDiracWeylC (n + n)).D a g ξ) = fderiv ℝ (⇑L ∘ ⇑g) ξ (unitVec a)
    rw [smoothDiracWeylC_D_apply, (L.hasFDerivAt.comp ξ (cliffordSmoothFun.hasFDerivAt g ξ)).fderiv]
    rfl

private theorem smoothConjCC_G (a : Fin (n + n)) (g : cliffordSmoothFun (n + n)) :
    smoothConjCC n ((smoothDiracWeylC (n + n)).G a g) = (smoothDiracWeylC (n + n)).G a (smoothConjCC n g) :=
  cliffordSmoothFun.ext fun ξ => by
    rw [← smoothCliffordOpCC_gen, smoothConjCC_apply, smoothCliffordOpCC_apply,
      smoothCliffordOpCC_apply, smoothConjCC_apply]
    set w := (coordEquiv (n + n)).symm (g ξ)
    have hw : g ξ = coordOf w := (coordOf_coordEquiv_symm _).symm
    rw [hw, cliffordMulCC_coordOf, coordEquiv_symm_coordOf, cliffordMulCC_coordOf, map_mul,
      complexConjCl_G]

private theorem smoothConjCC_dirac (g : cliffordSmoothFun (n + n)) :
    smoothConjCC n ((smoothDiracWeylC (n + n)).dirac g) =
      (smoothDiracWeylC (n + n)).dirac (smoothConjCC n g) := by
  have hsum : ∀ (s : Finset (Fin (n + n))) (f : Fin (n + n) → cliffordSmoothFun (n + n)),
      smoothConjCC n (∑ a ∈ s, f a) = ∑ a ∈ s, smoothConjCC n (f a) := fun s f => by
    induction s using Finset.induction_on with
    | empty => exact cliffordSmoothFun.ext fun ξ => by simp [smoothConjCC]
    | insert a s ha ih => rw [Finset.sum_insert ha, smoothConjCC_add, ih, Finset.sum_insert ha]
  simp only [DiracWeylSystem.dirac, LinearMap.sum_apply, mul_apply_eq_comp, hsum, smoothConjCC_G,
    smoothConjCC_D]

private theorem smoothConjCC_twistedDirac (g : cliffordSmoothFun (n + n)) :
    smoothConjCC n ((smoothDiracWeylC (n + n)).twistedDirac g) =
      (smoothDiracWeylC (n + n)).twistedDirac (smoothConjCC n g) := by
  have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → cliffordSmoothFun (n + n)),
      smoothConjCC n (∑ a ∈ s, f a) = ∑ a ∈ s, smoothConjCC n (f a) := fun s f => by
    induction s using Finset.induction_on with
    | empty => exact cliffordSmoothFun.ext fun ξ => by simp [smoothConjCC]
    | insert a s ha ih => rw [Finset.sum_insert ha, smoothConjCC_add, ih, Finset.sum_insert ha]
  have hsub : ∀ g h : cliffordSmoothFun (n + n),
      smoothConjCC n (g - h) = smoothConjCC n g - smoothConjCC n h := fun g h =>
    cliffordSmoothFun.ext fun ξ => by simp [smoothConjCC]
  simp only [DiracWeylSystem.twistedDirac, LinearMap.sum_apply, LinearMap.sub_apply,
    mul_apply_eq_comp, hsum, hsub, smoothConjCC_G, smoothConjCC_D]

variable (n) in
/-- `Re F = ½(F + F̄)`. -/
def smoothRe (g : cliffordSmoothFun (n + n)) : cliffordSmoothFun (n + n) :=
  (1 / 2 : ℂ) • (g + smoothConjCC n g)

variable (n) in
/-- `Im F = (F − F̄)/(2i)`. -/
def smoothIm (g : cliffordSmoothFun (n + n)) : cliffordSmoothFun (n + n) :=
  (1 / (2 * Complex.I)) • (g - smoothConjCC n g)

private theorem smoothRe_add_I_smul_smoothIm (g : cliffordSmoothFun (n + n)) :
    smoothRe n g + Complex.I • smoothIm n g = g := by
  rw [smoothRe, smoothIm, smul_smul]
  have : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by field_simp
  rw [this]; module

/-- **[BBDeSESS07, Theorem 5.3]**: `F` is `h`-monogenic iff `Re F`, `Im F`, `𝒥[Re F]` and
`𝒥[Im F]` are all `∂_X`-monogenic. -/
theorem hMonogenic_iff_re_im (g : cliffordSmoothFun (n + n)) :
    (smoothDiracWeylC (n + n)).dirac g = 0 ∧ (smoothDiracWeylC (n + n)).twistedDirac g = 0 ↔
      (smoothDiracWeylC (n + n)).dirac (smoothRe n g) = 0 ∧
        (smoothDiracWeylC (n + n)).dirac (smoothIm n g) = 0 ∧
        (smoothDiracWeylC (n + n)).dirac (smoothJ n (smoothRe n g)) = 0 ∧
        (smoothDiracWeylC (n + n)).dirac (smoothJ n (smoothIm n g)) = 0 := by
  rw [← (dirac_eq_zero_iff_twistedDirac_smoothJ (smoothRe n g)).2,
    ← (dirac_eq_zero_iff_twistedDirac_smoothJ (smoothIm n g)).2]
  constructor
  · rintro ⟨h₁, h₂⟩
    have h₁' : (smoothDiracWeylC (n + n)).dirac (smoothConjCC n g) = 0 := by
      rw [← smoothConjCC_dirac, h₁]; exact cliffordSmoothFun.ext fun ξ => by simp [smoothConjCC]
    have h₂' : (smoothDiracWeylC (n + n)).twistedDirac (smoothConjCC n g) = 0 := by
      rw [← smoothConjCC_twistedDirac, h₂]
      exact cliffordSmoothFun.ext fun ξ => by simp [smoothConjCC]
    simp only [smoothRe, smoothIm, map_smul, map_add, map_sub, h₁, h₂, h₁', h₂', add_zero,
      sub_zero, smul_zero, and_self]
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    rw [← smoothRe_add_I_smul_smoothIm g, map_add, map_smul, map_add, map_smul, h₁, h₂, h₃, h₄]
    simp

/-! ## `ℂ_n`-valued functions -/

/-- The step of the induction below, in any algebra generated by anticommuting square roots of
`−1`. -/
private theorem neg_G_natAdd_mul_mul_hermIdem {R : Type*} [Ring R] [Algebra ℂ R] (S : CliffordGens R (n + n))
    {α : R →ₐ[ℂ] R} (hα : ∀ a, α (S.G a) = -S.G a) {x : R} (hx : x ∈ S.lowerAlg) (j : Fin n) (k : ℕ)
    (hinv : α x = ((-1 : ℂ) ^ k) • x)
    (hcomm : x * S.G (Fin.castAdd n j) = ((-1 : ℂ) ^ k) • (S.G (Fin.castAdd n j) * x)) :
    -S.G (Fin.natAdd n j) * (x * S.hermIdem) = Complex.I • (S.G (Fin.castAdd n j) * x * S.hermIdem) := by
  rw [neg_mul, ← mul_assoc, S.G_natAdd_mul_of_mem_lowerAlg hα j hx, mul_assoc,
    S.G_natAdd_mul_hermIdem, hinv, mul_smul_comm, smul_mul_assoc, ← mul_assoc, hcomm,
    smul_mul_assoc, smul_smul, smul_smul, ← neg_smul]
  congr 1
  rw [mul_assoc, ← mul_pow]; norm_num

theorem complexJ_monomial_mul_hermIdem {s : Finset (Fin (n + n))} (hs : ∀ a ∈ s, (a : ℕ) < n) :
    complexJ n ((1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s) * (𝔈).hermIdem =
      Complex.I ^ s.card • ((1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s * (𝔈).hermIdem) := by
  induction s using Finset.induction_on_min with
  | empty =>
    rw [euclideanCliffordMonomial_empty, ← Algebra.TensorProduct.one_def, map_one]
    simp
  | insert a s ha ih =>
    have ha' : a ∉ s := fun h => lt_irrefl a (ha a h)
    have hs' : ∀ x ∈ s, (x : ℕ) < n := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have haj : a = Fin.castAdd n ⟨a, hs a (Finset.mem_insert_self a s)⟩ := Fin.ext rfl
    set j : Fin n := ⟨a, hs a (Finset.mem_insert_self a s)⟩
    have hsplit : (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) (insert a s) =
        (𝔈).G (Fin.castAdd n j) * (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s := by
      rw [euclideanCliffordMonomial_insert_of_lt ha ha', ← haj]
      simp [complexEucGens, euclideanCliffordGenerator, Algebra.TensorProduct.tmul_mul_tmul]
    have hmem : (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s ∈ (𝔈).lowerAlg :=
      tmul_monomial_mem_cliffordN hs'
    have hinv : complexInvolute (n + n) ((1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s) =
        ((-1 : ℂ) ^ s.card) • (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s := by
      rw [complexInvolute_tmul, involute_euclideanCliffordMonomial, TensorProduct.tmul_smul,
        complexClifford_real_smul]
      push_cast; rfl
    have hcomm : (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s * (𝔈).G (Fin.castAdd n j) =
        ((-1 : ℂ) ^ s.card) • ((𝔈).G (Fin.castAdd n j) * (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s) := by
      have h := gen_mul_euclideanCliffordMonomial_eq (Fin.castAdd n j) s
      rw [← haj, Finset.erase_eq_of_notMem ha'] at h
      change (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s * (1 : ℂ) ⊗ₜ euclideanCliffordGenerator
          (Fin.castAdd n j) = _ • ((1 : ℂ) ⊗ₜ euclideanCliffordGenerator (Fin.castAdd n j) *
          (1 : ℂ) ⊗ₜ euclideanCliffordMonomial (n + n) s)
      rw [← haj, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      simp only [euclideanCliffordGenerator] at h ⊢
      rw [h, TensorProduct.tmul_smul, complexClifford_real_smul, smul_smul]
      rw [show ((-1 : ℂ) ^ s.card * (((-1 : ℝ) ^ s.card : ℝ) : ℂ)) = 1 by
        push_cast; rw [← mul_pow]; norm_num, one_smul]
    have key := neg_G_natAdd_mul_mul_hermIdem 𝔈 (α := complexInvolute (n + n)) complexInvolute_G
      hmem j s.card hinv hcomm
    rw [hsplit, map_mul, complexJ_G_castAdd, mul_assoc, ih hs', mul_smul_comm, key, smul_smul,
      Finset.card_insert_of_notMem ha', pow_succ]

/-- **`𝒥[G I] = ∑ₖ iᵏ [G]ₖ I`** for `G ∈ ℂ_n`. -/
private theorem complexJ_mul_hermIdem {x : 𝔸} (hx : x ∈ cliffordN n) :
    complexJ n (x * (𝔈).hermIdem) =
      ∑ k ∈ Finset.range (n + n + 1), Complex.I ^ k • (complexGradeProj (n + n) k x * (𝔈).hermIdem) := by
  rw [map_mul, complexJ_hermIdem]
  rw [mem_cliffordN_iff] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, hs, rfl⟩ := hy
    rw [complexJ_monomial_mul_hermIdem hs]
    have hcard : s.card < n + n + 1 := by
      have := card_le_of_forall_lt hs
      omega
    rw [Finset.sum_eq_single_of_mem s.card (Finset.mem_range.mpr hcard)]
    · rw [complexGradeProj_tmul, gradeProj_of_mem (euclideanCliffordMonomial_mem_euclideanGrade s)]
    · intro k _ hk
      rw [complexGradeProj_tmul, gradeProj_of_mem_of_ne
        (euclideanCliffordMonomial_mem_euclideanGrade s) (Ne.symm hk), TensorProduct.tmul_zero,
        zero_mul, smul_zero]
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, add_mul, hy, hz, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_add, add_mul, smul_add]
  | smul c y _ hy =>
    rw [map_smul, smul_mul_assoc, hy, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_mul_assoc, smul_comm]

/-- Grouping `∑ₖ iᵏ πₖ x` by `k mod 4`, in any complex algebra. -/
private theorem sum_I_pow_smul_mul_eq {R : Type*} [Ring R] [Algebra ℂ R] (π : ℕ → R →ₗ[ℂ] R) (N : ℕ)
    (x y : R) :
    ∑ k ∈ Finset.range N, Complex.I ^ k • (π k x * y) =
      ((∑ k ∈ (Finset.range N).filter (fun k => k % 4 = 0), π k) x +
        Complex.I • (∑ k ∈ (Finset.range N).filter (fun k => k % 4 = 1), π k) x -
        (∑ k ∈ (Finset.range N).filter (fun k => k % 4 = 2), π k) x -
        Complex.I • (∑ k ∈ (Finset.range N).filter (fun k => k % 4 = 3), π k) x) * y := by
  simp only [LinearMap.sum_apply, Finset.sum_filter, Finset.smul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : Complex.I ^ k = Complex.I ^ (k % 4) := by
    conv_lhs => rw [← Nat.div_add_mod k 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases h4 with h | h | h | h <;> simp [hk, h, pow_succ, Complex.I_mul_I]

variable (n) in
/-- `[·]_{≡ j mod 4}`, the part of degrees `≡ j mod 4`. -/
def complexGradeMod4 (j : ℕ) : 𝔸 →ₗ[ℂ] 𝔸 :=
  ∑ k ∈ (Finset.range (n + n + 1)).filter (fun k => k % 4 = j), complexGradeProj (n + n) k

variable (n) in
/-- `G_j`, the part of `G` of degrees `≡ j mod 4`. -/
def smoothGradeMod4 (j : ℕ) : Module.End ℂ (cliffordSmoothFun (n + n)) :=
  smoothPointwiseCC (complexGradeMod4 n j)

/-- **`𝒥[G I] = (G₀ + iG₁ − G₂ − iG₃) I`** for `G` with values in `ℂ_n` [BBDeSESS07, §6]. -/
theorem smoothJ_mulRight_hermIdem {g : cliffordSmoothFun (n + n)}
    (hg : ∀ ξ, ∃ a ∈ cliffordN n, g ξ = coordOf a) :
    smoothJ n (smoothMulRightCC (𝔈).hermIdem g) = smoothMulRightCC (𝔈).hermIdem
      (smoothGradeMod4 n 0 g + Complex.I • smoothGradeMod4 n 1 g - smoothGradeMod4 n 2 g -
        Complex.I • smoothGradeMod4 n 3 g) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  obtain ⟨a, ha, hga⟩ := hg ξ
  have hpt : ∀ j, smoothGradeMod4 n j g ξ = coordEquiv (n + n) (complexGradeMod4 n j a) := fun j => by
    rw [smoothGradeMod4, smoothPointwiseCC_apply, hga, coordEquiv_symm_coordOf, coordEquiv_apply]
  have hsum : (smoothGradeMod4 n 0 g + Complex.I • smoothGradeMod4 n 1 g - smoothGradeMod4 n 2 g -
      Complex.I • smoothGradeMod4 n 3 g) ξ = coordEquiv (n + n) (complexGradeMod4 n 0 a +
        Complex.I • complexGradeMod4 n 1 a - complexGradeMod4 n 2 a - Complex.I • complexGradeMod4 n 3 a) := by
    simp only [Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, hpt, map_add, map_sub, map_smul]
  rw [smoothMulRightCC, smoothPointwiseCC_apply, hsum, LinearEquiv.symm_apply_apply]
  simp only [smoothJ, smoothPointwiseCC_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply, hga, coordEquiv_symm_coordOf, complexJ_mul_hermIdem ha]
  rw [sum_I_pow_smul_mul_eq]
  rfl

end CliffordAnalysis
