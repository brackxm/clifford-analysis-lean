/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsMiddle
public import CliffordAnalysis.FunctionTheory.DiracSolvabilityOpen
public import CliffordAnalysis.Harmonic.StarLikeAlmansi
public import CliffordAnalysis.Spherical.SpinorFormsCauchySmooth

/-!
# The complex of monogenic forms on an open set

[DSS92, IV.4, Lemma 4.3, Theorems 4.2 and 4.4, pp. 378–379] on a domain `Ω ⊆ ℝ^m`, `m ≥ 2`, as
the source states them: the forms with coefficients in `C^∞(Ω; Cl_{0,m})`, the classes of functions
smooth on `Ω` (`Smooth/SpinorForms/SpinorFormsLocal.lean`). The Dirac operator is onto `C^∞(Ω; Cl_{0,m})`
([BDS82, 19.2, p. 161], `exists_smoothDirac_eqOn_of_cliffordSmoothOn`), so the abstract results of
`Euclidean/SpinorForms/SpinorFormsSurjective.lean` and `Euclidean/SpinorForms/SpinorFormsMiddle.lean` hold on `Ω`: `d″` is
onto, and the inclusion of the monogenic complex into the de Rham complex induces an isomorphism
on homology. On a star-shaped `Ω` the de Rham homology vanishes in positive degrees by the
Poincaré lemma, here with the radial homotopy of `Harmonic/SpinorForms/SpinorFormsPoincare.lean` carried to
`Ω`, so the monogenic complex is exact there; on a connected `Ω` its closed `0`-forms are the
constants.

* `euclideanDirac_smoothPartialOn_mk`, `euclideanDirac_smoothPartialOn_surjective` — `∂_x` on
  classes, and onto.
* `exists_isFormPiece_formDerivComp_eq_on` — **Lemma 4.3 on `Ω`**;
  `exists_formDerivDoublePrime_eq_on` — **Theorem 4.2 on `Ω`**;
  `exists_isMonogenicForm_sub_formDeriv_of_closed_on`, `exists_isMonogenicForm_formDeriv_eq_on` —
  **Theorem 4.4 on `Ω`**, onto and one-to-one, for both `M` and `M̃`.
* `rayIntegral_eqOn_of_eqOn`, `smoothOnRayIntegral`, `smoothOnCoordMul`,
  `CliffordSmoothOn.coord_smul` — the ray integral `J_p` and `f ↦ x_i f` on `C^∞(Ω; Cl_{0,m})`,
  `Ω` star-shaped about `0`.
* `smoothPartialOn_smoothOnCoordMul`, `formContractWith_formDeriv_add_eq_on` — **Cartan's formula
  on `Ω`**, `ι_X d + d ι_X = E + k`; `smoothPartialOn_smoothOnRayIntegral`,
  `formDeriv_smoothOnRayIntegral` — `d J_p = J_{p+2} d`.
* `exists_formDeriv_eq_of_formDeriv_eq_zero_on` — **the Poincaré lemma on a star-shaped open set**.
* `exists_isMonogenicForm_formDeriv_eq_of_closed_on` — **the monogenic complex on a star-shaped
  open set is exact in positive degrees**.
* `exists_eqOn_const_of_smoothPartial_eqOn_zero`, `formDeriv_zeroForm_mk_eq_zero_iff`,
  `isMonogenicForm_closed_zeroForm_mk_iff` — **degree `0` on a connected open set**: the closed
  monogenic `0`-forms are the constants.

## Deviations from the source

The source identifies the homology of the de Rham complex with `H^k(Ω, S)` by de Rham's theorem;
that identification is not formalized, and the vanishing is proved only for star-shaped `Ω`
(about `0`; a translation moves the centre). `m = n + 1 ≥ 2`, the dimensions in which the library
solves `∂_x f = g` on open sets.

See the reference key in `references.md`.
-/

@[expose] public section

open Finset
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ} {Ω : Set (EuclideanPoint (n + 1))}

/-! ### `∂_x` is onto `C^∞(Ω; Cl_{0,m})` -/

/-- The Dirac operator of the class of `f` is the class of `smoothDirac f`. -/
theorem euclideanDirac_smoothPartialOn_mk (hΩ : IsOpen Ω) (f : smoothOnSubmodule Ω) :
    euclideanDirac (smoothPartialOn hΩ) (Submodule.Quotient.mk f : SmoothFunctionsOn Ω) =
      Submodule.Quotient.mk ⟨smoothDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)),
        CliffordSmoothOn.smoothDirac (Ω := Ω) f.2 hΩ⟩ := by
  rw [euclideanDirac_eq_sum]
  simp only [smoothPartialOn_mk]
  simp only [← Submodule.Quotient.mk_smul]
  simp only [← Submodule.mkQ_apply]
  rw [← map_sum, Submodule.mkQ_apply, Submodule.mkQ_apply, mk_eq_mk_iff]
  intro x _
  simp [smoothDirac, Finset.sum_apply]

/-- **`∂_x` is onto `C^∞(Ω; Cl_{0,m})`** for every open `Ω ⊆ ℝ^m`, `m ≥ 2` ([BDS82, 19.2, p. 161]): the
fact the source invokes for Theorem 4.4 on a domain. -/
theorem euclideanDirac_smoothPartialOn_surjective (hn : 2 ≤ n + 1) (hΩ : IsOpen Ω) :
    Function.Surjective (euclideanDirac (smoothPartialOn hΩ)) := by
  intro g
  induction g using Submodule.Quotient.induction_on with | H g =>
  obtain ⟨f, hf, hfg⟩ := exists_smoothDirac_eqOn_of_cliffordSmoothOn hn hΩ g.2
  refine ⟨Submodule.Quotient.mk ⟨f, hf⟩, ?_⟩
  rw [euclideanDirac_smoothPartialOn_mk, mk_eq_mk_iff]
  exact hfg

/-- **Lemma 4.3 on an open set** ([DSS92, IV.4, Lemma 4.3, p. 378]): `d^{(j)} : ℰ^{k,j}(Ω) →
ℰ^{k+1,j}(Ω)` is onto for `j ≤ k`, `k + j + 1 ≤ m`, `m ≥ 2`. -/
theorem exists_isFormPiece_formDerivComp_eq_on (hn : 2 ≤ n + 1) (hΩ : IsOpen Ω) {k j : ℕ}
    (hjk : j ≤ k) (hkm : k + j + 1 ≤ n + 1) {w : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω}
    (hw : IsFormPiece (k + 1) j w) :
    ∃ p, IsFormPiece k j p ∧ formDerivComp (smoothPartialOn hΩ) k j p = w :=
  exists_isFormPiece_formDerivComp_eq _ (smoothPartialOn_comm hΩ)
    (euclideanDirac_smoothPartialOn_surjective hn hΩ) hjk hkm hw

/-- **Theorem 4.2 on an open set** ([DSS92, IV.4, Theorem 4.2, p. 378]): `d″ : ℰ^k(Ω) → ℰ^{(k+1)″}(Ω)`
is onto, `m ≥ 2`, for both `M` and `M̃`. -/
theorem exists_formDerivDoublePrime_eq_on (hn : 2 ≤ n + 1) (hΩ : IsOpen Ω) (b : Bool) {k : ℕ}
    {w : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω}
    (hw : IsPieceSum (k + 1) (doublePrimePieces (n + 1) b (k + 1)) w) :
    ∃ τ, IsHomogeneousForm k τ ∧ formDerivDoublePrime (smoothPartialOn hΩ) b k τ = w :=
  exists_formDerivDoublePrime_eq_all _ (smoothPartialOn_comm hΩ)
    (euclideanDirac_smoothPartialOn_surjective hn hΩ) b hw

/-- **Theorem 4.4 on an open set, onto** ([DSS92, IV.4, Theorem 4.4, p. 379]): a closed `(k + 1)`-form
on `Ω` is a monogenic one plus an exact one. -/
theorem exists_isMonogenicForm_sub_formDeriv_of_closed_on (hn : 2 ≤ n + 1) (hΩ : IsOpen Ω)
    (b : Bool) {k : ℕ} {η : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω}
    (hη : IsHomogeneousForm (k + 1) η) (hdη : formDeriv (smoothPartialOn hΩ) η = 0) :
    ∃ τ, IsHomogeneousForm k τ ∧
      IsMonogenicForm (smoothPartialOn hΩ) b (k + 1) (η - formDeriv (smoothPartialOn hΩ) τ) :=
  exists_isMonogenicForm_sub_formDeriv_of_closed_all _ (smoothPartialOn_comm hΩ)
    (euclideanDirac_smoothPartialOn_surjective hn hΩ) b hη hdη

/-- **Theorem 4.4 on an open set, one-to-one** ([DSS92, IV.4, Theorem 4.4, p. 379]): a monogenic
`(k + 1)`-form on `Ω` that is `d` of a `k`-form is `d` of a monogenic `k`-form. -/
theorem exists_isMonogenicForm_formDeriv_eq_on (hn : 2 ≤ n + 1) (hΩ : IsOpen Ω) (b : Bool)
    {k : ℕ} {β τ : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω}
    (hβ : IsMonogenicForm (smoothPartialOn hΩ) b (k + 1) β) (hτ : IsHomogeneousForm k τ)
    (hdτ : formDeriv (smoothPartialOn hΩ) τ = β) :
    ∃ μ, IsMonogenicForm (smoothPartialOn hΩ) b k μ ∧ formDeriv (smoothPartialOn hΩ) μ = β :=
  exists_isMonogenicForm_formDeriv_eq_all _ (by omega) (smoothPartialOn_comm hΩ)
    (euclideanDirac_smoothPartialOn_surjective hn hΩ) b hβ hτ hdτ

/-! ### The Poincaré lemma on a star-shaped open set -/

theorem rayIntegral_eqOn_of_eqOn (hΩs : StarConvex ℝ 0 Ω)
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (h : Set.EqOn f g Ω)
    (p : ℕ) : Set.EqOn (rayIntegral p f) (rayIntegral p g) Ω := by
  intro x hx
  unfold rayIntegral
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hu0 : (0 : ℝ) ≤ (u : ℝ) ^ 2 := by positivity
  have hu1 : (u : ℝ) ^ 2 ≤ 1 := by
    have h0 := u.2.1
    have h1 := u.2.2
    nlinarith
  simp only [cliffordCoordinates_apply, h (hΩs.smul_mem hx hu0 hu1)]

/-- The class of `J_p f`, `J_p f(x) = ∫₀¹ 2u^p f(u² x) du`, on a star-shaped open `Ω`. -/
noncomputable def smoothOnRayIntegralFun (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω) (p : ℕ)
    (u : SmoothFunctionsOn Ω) : SmoothFunctionsOn Ω :=
  Quotient.liftOn' u (fun f => Submodule.Quotient.mk
      ⟨rayIntegral p f, CliffordSmoothOn.rayIntegral hΩo hΩs (Ω := Ω) f.2 p⟩)
    fun f g h => by
      rw [mk_eq_mk_iff]
      exact rayIntegral_eqOn_of_eqOn hΩs (eqOn_of_quotientRel h) p

/-- **The ray integral on `C^∞(Ω; Cl_{0,m})`**, an additive map, `Ω` star-shaped about `0`. -/
noncomputable def smoothOnRayIntegral (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω) (p : ℕ) :
    SmoothFunctionsOn Ω →+ SmoothFunctionsOn Ω :=
  AddMonoidHom.mk' (smoothOnRayIntegralFun hΩo hΩs p) fun u v => by
    induction u using Submodule.Quotient.induction_on with | H f =>
    induction v using Submodule.Quotient.induction_on with | H g =>
    rw [← Submodule.Quotient.mk_add]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add, mk_eq_mk_iff]
    intro x hx
    have h := rayIntegral_smul_add hΩs (show CliffordSmoothOn _ Ω from f.2).continuousOn
      (show CliffordSmoothOn _ Ω from g.2).continuousOn 1 p hx
    simp only [one_smul] at h
    exact h

theorem smoothOnRayIntegral_mk (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω) (p : ℕ)
    (f : smoothOnSubmodule Ω) :
    smoothOnRayIntegral hΩo hΩs p (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨rayIntegral p f, CliffordSmoothOn.rayIntegral hΩo hΩs (Ω := Ω) f.2 p⟩ :=
  rfl

theorem CliffordSmoothOn.coord_smul (i : Fin (n + 1))
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : CliffordSmoothOn g Ω) :
    CliffordSmoothOn (fun y => y i • g y) Ω := by
  rw [cliffordSmoothOn_iff] at hg ⊢
  have h : cliffordCoordinates (fun y => y i • g y) = fun y => y i • cliffordCoordinates g y := by
    funext y
    simp [cliffordCoordinates_apply, map_smul]
  rw [h]
  exact (contDiff_apply ℝ (fun _ => ℝ) i).contDiffOn.smul hg

/-- The class of `x_i f`. -/
def smoothOnCoordMulFun (i : Fin (n + 1)) (u : SmoothFunctionsOn Ω) : SmoothFunctionsOn Ω :=
  Quotient.liftOn' u (fun f => Submodule.Quotient.mk
      ⟨fun y => y i • (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) y,
        CliffordSmoothOn.coord_smul i (Ω := Ω) f.2⟩)
    fun f g h => by
      rw [mk_eq_mk_iff]
      intro x hx
      simp only [eqOn_of_quotientRel h hx]

/-- **`f ↦ x_i f` on `C^∞(Ω; Cl_{0,m})`**. -/
def smoothOnCoordMul (i : Fin (n + 1)) : SmoothFunctionsOn Ω →+ SmoothFunctionsOn Ω :=
  AddMonoidHom.mk' (smoothOnCoordMulFun i) fun u v => by
    induction u using Submodule.Quotient.induction_on with | H f =>
    induction v using Submodule.Quotient.induction_on with | H g =>
    rw [← Submodule.Quotient.mk_add]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
    rw [← Submodule.Quotient.mk_add, mk_eq_mk_iff]
    intro x _
    simp [smul_add]

theorem smoothOnCoordMul_mk (i : Fin (n + 1)) (f : smoothOnSubmodule Ω) :
    smoothOnCoordMul i (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨fun y => y i •
          (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) y,
        CliffordSmoothOn.coord_smul i (Ω := Ω) f.2⟩ :=
  rfl

theorem differentiableAt_of_mem_smoothOnSubmodule (hΩo : IsOpen Ω) (f : smoothOnSubmodule Ω)
    {x : EuclideanPoint (n + 1)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (cliffordCoordinates
      (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))) x :=
  ((show CliffordSmoothOn _ Ω from f.2).contDiffAt (hΩo.mem_nhds hx)).differentiableAt (by simp)

/-- `∂_i (x_j f) = x_j ∂_i f` for `i ≠ j`. -/
theorem smoothPartialOn_smoothOnCoordMul (hΩo : IsOpen Ω) {i j : Fin (n + 1)} (hij : i ≠ j)
    (u : SmoothFunctionsOn Ω) :
    smoothPartialOn hΩo i (smoothOnCoordMul j u) = smoothOnCoordMul j (smoothPartialOn hΩo i u) := by
  induction u using Submodule.Quotient.induction_on with | H f =>
  rw [smoothOnCoordMul_mk, smoothPartialOn_mk, smoothPartialOn_mk, smoothOnCoordMul_mk,
    mk_eq_mk_iff]
  intro x hx
  change smoothPartial i (fun y => y j •
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) y) x = _
  rw [smoothPartial_coord_smul_apply j i (differentiableAt_of_mem_smoothOnSubmodule hΩo f hx)]
  simp [standardBasisVector, hij.symm]

/-- **Cartan's formula on `Ω`** `ι_X d + d ι_X = E + k`: on the coefficient of `dx_A`, the class
of `E v_A + |A| v_A`. -/
theorem formContractWith_formDeriv_add_eq_on (hΩo : IsOpen Ω)
    (V : Finset (Fin (n + 1)) → smoothOnSubmodule Ω) (A : Finset (Fin (n + 1)))
    {W : smoothOnSubmodule Ω}
    (hW : Set.EqOn (W : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1))
      (fun x => smoothEuler (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x +
        (A.card : ℝ) • (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x) Ω) :
    formContractWith smoothOnCoordMul
        (formDeriv (smoothPartialOn hΩo) fun B => Submodule.Quotient.mk (V B)) A +
      formDeriv (smoothPartialOn hΩo)
        (formContractWith smoothOnCoordMul fun B => Submodule.Quotient.mk (V B)) A =
      Submodule.Quotient.mk W := by
  rw [formDeriv_eq_formWedgeWith, formContractWith_formWedgeWith_add _ _ (fun i j hij u => by
    change smoothPartialOn hΩo i (smoothOnCoordMul j u) = smoothOnCoordMul j (smoothPartialOn hΩo i u)
    exact smoothPartialOn_smoothOnCoordMul hΩo hij u)]
  simp only [LinearMap.toAddMonoidHom_coe, smoothPartialOn_mk, smoothOnCoordMul_mk]
  simp only [← Submodule.mkQ_apply]
  rw [← map_sum, ← map_sum, ← map_add, Submodule.mkQ_apply, Submodule.mkQ_apply, mk_eq_mk_iff]
  intro x hx
  rw [hW hx]
  have hd := differentiableAt_of_mem_smoothOnSubmodule hΩo (V A) hx
  simp only [Submodule.coe_add, Submodule.coe_sum, Pi.add_apply, Finset.sum_apply]
  have hX : ∀ c, smoothPartial c (fun y => y c •
      (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) y) x =
      (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x +
        x c • smoothPartial c (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x :=
    fun c => by
      rw [smoothPartial_coord_smul_apply c c hd]
      simp [standardBasisVector]
  change ∑ j ∈ univ \ A, x j • smoothPartial j
      (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x +
    ∑ i ∈ A, smoothPartial i (fun y => y i •
      (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) y) x = _
  simp only [hX, sum_add_distrib, smoothEuler]
  rw [← sum_sdiff (subset_univ A) (f := fun i => x i • smoothPartial i
    (V A : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x), sum_const,
    ← Nat.cast_smul_eq_nsmul ℝ]
  abel

/-- `∂_i J_p = J_{p+2} ∂_i` on `Ω`. -/
theorem smoothPartialOn_smoothOnRayIntegral (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω) (p : ℕ)
    (i : Fin (n + 1)) (u : SmoothFunctionsOn Ω) :
    smoothPartialOn hΩo i (smoothOnRayIntegral hΩo hΩs p u) =
      smoothOnRayIntegral hΩo hΩs (p + 2) (smoothPartialOn hΩo i u) := by
  induction u using Submodule.Quotient.induction_on with | H f =>
  rw [smoothOnRayIntegral_mk, smoothPartialOn_mk, smoothPartialOn_mk, smoothOnRayIntegral_mk,
    mk_eq_mk_iff]
  intro x hx
  exact smoothPartial_rayIntegral hΩo hΩs (Ω := Ω) f.2 p i hx

/-- `d J_p = J_{p+2} d` on `Ω`. -/
theorem formDeriv_smoothOnRayIntegral (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω) (p : ℕ)
    (v : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω) :
    formDeriv (smoothPartialOn hΩo) (fun A => smoothOnRayIntegral hΩo hΩs p (v A)) =
      fun B => smoothOnRayIntegral hΩo hΩs (p + 2) (formDeriv (smoothPartialOn hΩo) v B) := by
  funext B
  rw [formDeriv, formDeriv, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_formSign_smul, smoothPartialOn_smoothOnRayIntegral]

theorem rayIntegral_zero (p : ℕ) :
    rayIntegral p (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) = 0 := by
  funext x
  simp [rayIntegral, cliffordCoordinates_apply]

/-- **The Poincaré lemma on a star-shaped open set**: for `Ω` open and star-shaped about `0`, a
closed `k`-form on `Ω`, `k ≥ 1`, is `d τ` for the `(k − 1)`-form `τ = ι_X ∫₀¹ t^{k−1} w(t x) dt`. -/
theorem exists_formDeriv_eq_of_formDeriv_eq_zero_on (hΩo : IsOpen Ω) (hΩs : StarConvex ℝ 0 Ω)
    {k : ℕ} (hk : 1 ≤ k) {w : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω}
    (hw : IsHomogeneousForm k w) (hdw : formDeriv (smoothPartialOn hΩo) w = 0) :
    ∃ τ, IsHomogeneousForm (k - 1) τ ∧ formDeriv (smoothPartialOn hΩo) τ = w := by
  classical
  obtain ⟨V, hV⟩ : ∃ V : Finset (Fin (n + 1)) → smoothOnSubmodule Ω,
      ∀ A, Submodule.Quotient.mk (V A) = w A ∧ (A.card ≠ k → V A = 0) := by
    refine ⟨fun A => if A.card = k then (Submodule.Quotient.mk_surjective _ (w A)).choose else 0,
      fun A => ⟨?_, fun hA => by simp [hA]⟩⟩
    by_cases hA : A.card = k
    · simp only [hA, ↓reduceIte]
      exact (Submodule.Quotient.mk_surjective _ (w A)).choose_spec
    · simp only [hA, ↓reduceIte, Submodule.Quotient.mk_zero]
      exact (hw A hA).symm
  have hwV : w = fun A => Submodule.Quotient.mk (V A) := funext fun A => (hV A).1.symm
  obtain ⟨JV, hJV⟩ : ∃ JV : Finset (Fin (n + 1)) → smoothOnSubmodule Ω, JV = fun A =>
      ⟨rayIntegral (2 * k - 1) (V A), CliffordSmoothOn.rayIntegral hΩo hΩs (Ω := Ω) (V A).2 _⟩ :=
    ⟨_, rfl⟩
  have hJw : (fun A => smoothOnRayIntegral hΩo hΩs (2 * k - 1) (w A)) =
      fun A => Submodule.Quotient.mk (JV A) := by
    rw [hwV, hJV]
    rfl
  have hJh : IsHomogeneousForm k fun A => smoothOnRayIntegral hΩo hΩs (2 * k - 1) (w A) :=
    fun A hA => by
      change smoothOnRayIntegral hΩo hΩs (2 * k - 1) (w A) = 0
      rw [hw A hA, map_zero]
  have hdJ : formDeriv (smoothPartialOn hΩo)
      (fun A => smoothOnRayIntegral hΩo hΩs (2 * k - 1) (w A)) = 0 := by
    rw [formDeriv_smoothOnRayIntegral, hdw]
    funext B
    simp only [Pi.zero_apply, map_zero]
  refine ⟨formContractWith smoothOnCoordMul
    (fun A => smoothOnRayIntegral hΩo hΩs (2 * k - 1) (w A)), fun A hA => ?_, ?_⟩
  · refine sum_eq_zero fun i hi => ?_
    rw [hJh _ (by rw [card_insert_of_notMem (mem_sdiff.1 hi).2]; omega), map_zero, smul_zero]
  · funext A
    have hC := formContractWith_formDeriv_add_eq_on hΩo JV A (W := V A) (fun x hx => by
      rw [hJV]
      by_cases hA : A.card = k
      · have h := smul_rayIntegral_add_smoothEuler hΩo hΩs (Ω := Ω) (V A).2 (2 * k - 1) hx
        rw [show (((2 * k - 1 : ℕ) : ℝ) + 1) / 2 = k by
          rw [Nat.cast_sub (by omega)]; push_cast; ring] at h
        simp only [hA]
        exact h.symm.trans (add_comm _ _)
      · simp only [(hV A).2 hA, ZeroMemClass.coe_zero, rayIntegral_zero, Pi.zero_apply, smul_zero,
          add_zero]
        simp only [smoothEuler]
        refine (sum_eq_zero fun i _ => ?_).symm
        rw [show smoothPartial i (0 : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x = 0
          from congrFun (smoothPartial_const (n := n + 1) i 0) x, smul_zero])
    rw [← hJw, hdJ] at hC
    have h0 : formContractWith smoothOnCoordMul
        (0 : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω) A = 0 :=
      sum_eq_zero fun _ _ => by rw [Pi.zero_apply, map_zero, smul_zero]
    rw [h0, zero_add] at hC
    rw [hC, (hV A).1]

/-- **The complex of monogenic forms on a star-shaped open set is exact in positive degrees**
([DSS92, IV.4, Theorem 4.4, p. 379], with `H^{k+1}(Ω, S) = 0` by the Poincaré lemma): for `Ω` open
and star-shaped about `0` in `ℝ^m`, `m ≥ 2`, a closed monogenic `(k + 1)`-form on `Ω` is `d` of a
monogenic `k`-form, for both `M` and `M̃`. -/
theorem exists_isMonogenicForm_formDeriv_eq_of_closed_on (hn : 2 ≤ n + 1) (hΩo : IsOpen Ω)
    (hΩs : StarConvex ℝ 0 Ω) (b : Bool) {k : ℕ} {β : Finset (Fin (n + 1)) → SmoothFunctionsOn Ω}
    (hβ : IsMonogenicForm (smoothPartialOn hΩo) b (k + 1) β)
    (hdβ : formDeriv (smoothPartialOn hΩo) β = 0) :
    ∃ μ, IsMonogenicForm (smoothPartialOn hΩo) b k μ ∧ formDeriv (smoothPartialOn hΩo) μ = β := by
  obtain ⟨τ, hτ, hdτ⟩ := exists_formDeriv_eq_of_formDeriv_eq_zero_on hΩo hΩs (k := k + 1)
    (by omega) hβ.1.isHomogeneousForm hdβ
  rw [Nat.add_sub_cancel] at hτ
  exact exists_isMonogenicForm_formDeriv_eq_on hn hΩo b hβ hτ hdτ

/-! ### Degree `0` on a connected open set -/

/-- A function smooth on a connected open set whose coordinate derivatives vanish there is constant
there. -/
theorem exists_eqOn_const_of_smoothPartial_eqOn_zero (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : CliffordSmoothOn f Ω)
    (h : ∀ i, Set.EqOn (smoothPartial i f) 0 Ω) :
    ∃ c : EuclideanCliffordAlgebra (n + 1), Set.EqOn f (fun _ => c) Ω := by
  have hd : DifferentiableOn ℝ (cliffordCoordinates f) Ω :=
    (show ContDiffOn ℝ ∞ (cliffordCoordinates f) Ω from hf).differentiableOn (by simp)
  have hz : Set.EqOn (fderiv ℝ (cliffordCoordinates f)) 0 Ω := by
    intro z hz
    have hdz := hd.differentiableAt (hΩo.mem_nhds hz)
    ext1 v
    have hv : v = ∑ i, v i • standardBasisVector i := by
      funext j
      simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum]
    refine sum_eq_zero fun i _ => ?_
    rw [map_smul, ← cliffordCoordinates_smoothPartial_apply i f z hdz, cliffordCoordinates_apply,
      h i hz, Pi.zero_apply, map_zero, smul_zero]
  obtain ⟨a, ha⟩ := hΩo.exists_is_const_of_fderiv_eq_zero hΩc hd hz
  refine ⟨(euclideanCliffordCoordinateEquiv (n + 1)).symm a, fun x hx => ?_⟩
  rw [← ha x hx, cliffordCoordinates_apply, LinearEquiv.symm_apply_apply]

/-- **The closed `0`-forms on a connected open set are the constants**. -/
theorem formDeriv_zeroForm_mk_eq_zero_iff (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω)
    (f : smoothOnSubmodule Ω) :
    formDeriv (smoothPartialOn hΩo) (zeroForm (Submodule.Quotient.mk f : SmoothFunctionsOn Ω)) = 0 ↔
      ∃ c : EuclideanCliffordAlgebra (n + 1),
        Set.EqOn (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (fun _ => c) Ω := by
  constructor
  · intro h
    refine exists_eqOn_const_of_smoothPartial_eqOn_zero hΩo hΩc f.2 fun i => ?_
    have h1 := congrFun h {i}
    rw [formDeriv_zeroForm_singleton, Pi.zero_apply, smoothPartialOn_mk, mk_eq_zero_iff] at h1
    exact h1
  · rintro ⟨c, hc⟩
    funext B
    refine sum_eq_zero fun i _ => ?_
    by_cases hB : B.erase i = ∅
    · have hD : smoothPartialOn hΩo i (Submodule.Quotient.mk f : SmoothFunctionsOn Ω) = 0 := by
        rw [smoothPartialOn_mk, mk_eq_zero_iff]
        intro x hx
        change smoothPartial i (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) x = 0
        rw [smoothPartial_eqOn_of_eqOn hΩo hc i hx]
        exact congrFun (smoothPartial_const (n := n + 1) i c) x
      simp only [zeroForm, hB, ↓reduceIte, hD, smul_zero]
    · simp only [zeroForm, hB, ↓reduceIte, map_zero, smul_zero]

/-- **Degree `0` of the complex of monogenic forms on a connected open set** ([DSS92, IV.4,
Theorem 4.4, p. 379]): for either middle splitting, the class of `f` is a closed monogenic `0`-form
exactly when `f` is constant on `Ω`. -/
theorem isMonogenicForm_closed_zeroForm_mk_iff (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) (b : Bool)
    (f : smoothOnSubmodule Ω) :
    (IsMonogenicForm (smoothPartialOn hΩo) b 0
        (zeroForm (Submodule.Quotient.mk f : SmoothFunctionsOn Ω)) ∧
      formDeriv (smoothPartialOn hΩo) (zeroForm (Submodule.Quotient.mk f : SmoothFunctionsOn Ω)) =
        0) ↔
      ∃ c : EuclideanCliffordAlgebra (n + 1),
        Set.EqOn (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)) (fun _ => c) Ω := by
  rw [← formDeriv_zeroForm_mk_eq_zero_iff hΩo hΩc]
  have hw : IsHomogeneousForm 0
      (zeroForm (m := n + 1) (Submodule.Quotient.mk f : SmoothFunctionsOn Ω)) :=
    fun A hA => by simp only [zeroForm, card_eq_zero.not.1 hA, ↓reduceIte]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine isMonogenicForm_of_formDeriv_zero _ (by omega) hw ?_
  rw [h]
  exact isMonogenicForm_zero _ b 1

end CliffordAnalysis
