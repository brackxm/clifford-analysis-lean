/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.CliffordHermiteFunctions
public import CliffordAnalysis.Spherical.HermiteNorm
public import CliffordAnalysis.Spherical.HermiteCompleteness

/-!
# The Clifford–Hermite functions as an orthogonal basis of `L²(ℝᵐ; ℂ_m)`

The generalized Clifford–Hermite functions `φ_{s,P}(x) = e^{−|x|²/2} H_{s,m,k}(√2 x) P(√2 x)` of
`Spherical/CliffordHermiteFunctions.lean`, `P` an inner spherical monogenic of degree `k`:

* `cliffordIntegral_cliffordConj_mul_gaussPolyReal` — **the Clifford-valued pairing**
  `∫ \overline{e^{−|x|²/2} R(√2 x)} e^{−|x|²/2} R'(√2 x) dx = 2^{−m/2} ⟨R, R'⟩`, `⟨·,·⟩` the Gaussian
  pairing `hermiteInner` of `Smooth/HermiteOrthogonality.lean`; so, by the orthogonality and the
  norms of `Smooth/HermiteOrthogonality.lean` and `Spherical/HermiteNorm.lean`,
  `cliffordIntegral_cliffordConj_mul_cliffordHermite_eq` —
  `∫ φ̄_{s,P} φ_{t,Q} = δ_{st} δ_{kl} γ_{s,k} 2^{−m/2} ∫_{S^{m−1}} P̄ Q dσ` with
  `γ_{s,k} = 2^{s+k+m/2−1} ⌊s/2⌋! Γ(⌈s/2⌉ + k + m/2)` (`cliffordHermiteGamma`);
  `eq_smul_cliffordIntegral_cliffordConj_mul_sum` — the coefficients of a finite sum
  `f = ∑ φ_{sᵢ,Pᵢ} aᵢ` with sphere-orthonormal `Pᵢ`, `aⱼ = (2^{m/2}/γ) ∫ φ̄_{sⱼ,Pⱼ} f`;
* `inner_toLp_gaussPoly` — the complex `L²` inner product is its scalar part;
* `cliffordHermitePiece`, `cliffordHermitePiece_orthogonalFamily` — the finite-dimensional complex
  spans `𝒱_{s,k} = span_ℂ {φ_{s,P} : P ∈ M_k}` are pairwise orthogonal;
* `cliffordHermitePiece_isHilbertSum` — **`L²(ℝᵐ; ℂ_m) = ⨁̂_{s,k} 𝒱_{s,k}`**, `m ≥ 1`: a function
  orthogonal to every `φ_{s,P}` is orthogonal to every `e^{−|x|²/2} Q(√2 x)`, the `H_s(M_k)` spanning
  the Clifford polynomials (`span_cliffordHermiteSet`), and vanishes by the density of the
  polynomials in `L²(e^{−|u|²/2} du)` (`ClassicalAnalysis/Gaussian/GaussianDensity.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap Real LineDeriv
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## The real Clifford-valued pairing -/

variable (m) in
/-- `x ↦ e^{−|x|²/2} R(√2 x)` as a real Clifford-valued function on `ℝᵐ`. -/
def gaussPolyReal (R : CliffordPolynomial m) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  Real.exp (-euclideanNormSq x / 2) • cliffordPolynomialRealize m R (√2 • x)

theorem gaussianTerm_sqrt_two_smul (R R' : CliffordPolynomial m) (x : EuclideanPoint m) :
    gaussianTerm 1 R 1 R' (√2 • x) =
      euclideanCliffordCoordinateEquiv m (cliffordConj (gaussPolyReal m R x) * gaussPolyReal m R' x) := by
  simp only [gaussianTerm, gaussPolyReal, gaussian, map_one, one_smul, mul_one, map_smul,
    smul_mul_assoc, mul_smul_comm, smul_smul, euclideanNormSq_smul, Real.sq_sqrt zero_le_two]
  congr 2
  rw [← Real.exp_add]; ring_nf

/-- **`∫ \overline{e^{−|x|²/2} R(√2 x)} e^{−|x|²/2} R'(√2 x) dx = 2^{−m/2} ⟨R, R'⟩`**. -/
theorem cliffordIntegral_cliffordConj_mul_gaussPolyReal (R R' : CliffordPolynomial m) :
    cliffordIntegral (fun x => cliffordConj (gaussPolyReal m R x) * gaussPolyReal m R' x) =
      ((2 : ℝ) ^ (-(m : ℝ) / 2)) • hermiteInner R R' := by
  rw [cliffordIntegral, hermiteInner_eq, ← map_smul]
  congr 1
  simp_rw [← gaussianTerm_sqrt_two_smul]
  rw [Measure.integral_comp_smul volume (gaussianTerm 1 R 1 R') √2, Module.finrank_fin_fun]
  congr 1
  rw [abs_of_pos (by positivity), ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
    ← Real.rpow_neg zero_le_two]
  ring_nf

theorem integrable_gaussPolyReal (R R' : CliffordPolynomial m) :
    Integrable fun x => euclideanCliffordCoordinateEquiv m
      (cliffordConj (gaussPolyReal m R x) * gaussPolyReal m R' x) := by
  simp_rw [← gaussianTerm_sqrt_two_smul]
  exact (integrable_gaussianTerm 1 R 1 R').comp_smul (Real.sqrt_pos.2 two_pos).ne'

/-- `e^{−|x|²/2} R(√2 x)` in `ℂ_m` is `gaussPoly`. -/
theorem gaussPoly_apply_eq_cliffordC (R : CliffordPolynomial m) (x : EuclideanSpace ℝ (Fin m)) :
    gaussPoly m R x = cliffordC m (gaussPolyReal m R (WithLp.ofLp x)) := by
  rw [gaussPoly_apply, gaussPolyReal, map_smul]
  congr 2
  · rw [EuclideanSpace.norm_sq_eq]
    simp [euclideanNormSq, Real.norm_eq_abs, sq_abs]

/-- **The `L²` inner product is the scalar part of the Clifford-valued pairing**:
`⟪e^{−|x|²/2} R(√2 x), e^{−|x|²/2} R'(√2 x)⟫ = [∫ \overline{…} …]₀`. -/
theorem inner_toLp_gaussPoly (R R' : CliffordPolynomial m) :
    inner ℂ ((gaussPoly m R).toLp 2) ((gaussPoly m R').toLp 2) =
      ((cliffordScalarCoord m (cliffordIntegral fun x =>
        cliffordConj (gaussPolyReal m R x) * gaussPolyReal m R' x) : ℝ) : ℂ) := by
  rw [SchwartzMap.inner_toL2_toL2_eq (gaussPoly m R) (gaussPoly m R') volume]
  simp_rw [gaussPoly_apply_eq_cliffordC, inner_cliffordC]
  rw [integral_complex_ofReal]
  congr 1
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin m)).integral_comp'
    (fun y : EuclideanPoint m =>
      cliffordScalarCoord m (cliffordConj (gaussPolyReal m R y) * gaussPolyReal m R' y))
  have hc : ∀ x : EuclideanSpace ℝ (Fin m),
      (MeasurableEquiv.toLp 2 (Fin m → ℝ)).symm x = WithLp.ofLp x := fun _ => rfl
  simp only [hc] at hmp
  rw [hmp]
  have h := (scalarCoordL m).integral_comp_comm (integrable_gaussPolyReal R R')
  simp only [scalarCoordL_apply] at h
  rw [h, cliffordIntegral]
  simp [scalarCoordL]

/-- **The Clifford-valued orthogonality of the `φ_{s,P}`**:
`∫ \overline{φ_{s,P}} φ_{t,Q} = 2^{−m/2} ⟨H_s P, H_t Q⟩`, the real Clifford-valued functions on `ℝᵐ`. -/
theorem cliffordIntegral_cliffordConj_mul_cliffordHermite (s t : ℕ) (P Q : CliffordPolynomial m) :
    cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite s P) x) *
        gaussPolyReal m (cliffordHermite t Q) x) =
      ((2 : ℝ) ^ (-(m : ℝ) / 2)) • hermiteInner (cliffordHermite s P) (cliffordHermite t Q) :=
  cliffordIntegral_cliffordConj_mul_gaussPolyReal _ _

variable (m) in
/-- `γ_{s,k} = 2^{s+k+m/2−1} ⌊s/2⌋! Γ(⌈s/2⌉ + k + m/2)`, the norm constant of [DSS92, III.1.2.3,
Theorem 6] (`Spherical/HermiteNorm.lean`). -/
def cliffordHermiteGamma (s k : ℕ) : ℝ :=
  2 ^ ((s : ℝ) + k + m / 2 - 1) * (s / 2).factorial * Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + m / 2))

theorem cliffordHermiteGamma_pos (hm : 0 < m) (s k : ℕ) : 0 < cliffordHermiteGamma m s k := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cliffordHermiteGamma
  have h1 : (0 : ℝ) < 2 ^ ((s : ℝ) + k + m / 2 - 1) := Real.rpow_pos_of_pos two_pos _
  have h2 : (0 : ℝ) < (s / 2).factorial := by exact_mod_cast Nat.factorial_pos _
  have h3 : 0 < Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + m / 2)) :=
    Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- **The orthogonality relation (1)**: for `P ∈ M_k`, `Q ∈ M_l`,
`∫ \overline{φ_{s,P}} φ_{t,Q} = 2^{−m/2} γ_{s,k} δ_{st} δ_{kl} ∫_{S^{m−1}} P̄ Q dσ`. -/
theorem cliffordIntegral_cliffordConj_mul_cliffordHermite_eq (hm : 0 < m) {k l : ℕ}
    {P Q : CliffordPolynomial m} (hP : P ∈ homogeneousCliffordSubmodule m k)
    (hPm : PolynomialMonogenic P) (hQ : Q ∈ homogeneousCliffordSubmodule m l)
    (hQm : PolynomialMonogenic Q) (s t : ℕ) :
    cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite s P) x) *
        gaussPolyReal m (cliffordHermite t Q) x) =
      if s = t ∧ k = l then
        ((2 : ℝ) ^ (-(m : ℝ) / 2) * cliffordHermiteGamma m s k) •
          sphereInner (sphereRestrict m P) (sphereRestrict m Q)
      else 0 := by
  rw [cliffordIntegral_cliffordConj_mul_cliffordHermite]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [hermiteInner_cliffordHermite_eq_smul_sphereInner hm hP hQ hQm, smul_smul]
    rfl
  · rw [hermiteInner_cliffordHermite_eq_zero hP hPm hQ hQm (by tauto), smul_zero]

/-- **The coefficients (3)**: for `f = ∑ᵢ φ_{sᵢ,Pᵢ} aᵢ` a finite sum, the `Pᵢ` orthonormal for
`∫_{S^{m−1}} P̄ Q dσ` within each `(s, k)`, `aⱼ = (2^{m/2}/γ_{sⱼ,kⱼ}) ∫ \overline{φ_{sⱼ,Pⱼ}} f`. -/
theorem eq_smul_cliffordIntegral_cliffordConj_mul_sum (hm : 0 < m) {ι : Type*} [DecidableEq ι]
    (I : Finset ι) {s k : ι → ℕ} {P : ι → CliffordPolynomial m}
    (hP : ∀ i, P i ∈ homogeneousCliffordSubmodule m (k i)) (hPm : ∀ i, PolynomialMonogenic (P i))
    (hON : ∀ i j, s i = s j → k i = k j →
      sphereInner (sphereRestrict m (P i)) (sphereRestrict m (P j)) = if i = j then 1 else 0)
    (a : ι → EuclideanCliffordAlgebra m) {j : ι} (hj : j ∈ I) :
    a j = ((2 : ℝ) ^ ((m : ℝ) / 2) / cliffordHermiteGamma m (s j) (k j)) •
      cliffordIntegral (fun x => cliffordConj (gaussPolyReal m (cliffordHermite (s j) (P j)) x) *
        ∑ i ∈ I, gaussPolyReal m (cliffordHermite (s i) (P i)) x * a i) := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [cliffordIntegral_finsetSum I fun i _ =>
    integrable_cliffordCoord_mul_const (integrable_gaussPolyReal _ _) _]
  simp_rw [cliffordIntegral_mul_const (integrable_gaussPolyReal _ _),
    cliffordIntegral_cliffordConj_mul_cliffordHermite_eq hm (hP j) (hPm j) (hP _) (hPm _)]
  rw [Finset.sum_eq_single j (fun i _ hij => by
      split_ifs with h
      · rw [hON j i h.1 h.2, ite_eq_right (Ne.symm hij), smul_zero, zero_mul]
      · rw [zero_mul]) (fun h => absurd hj h),
    ite_eq_left ⟨rfl, rfl⟩, hON j j rfl rfl, ite_eq_left rfl, smul_mul_assoc, one_mul, smul_smul]
  have hγ := (cliffordHermiteGamma_pos hm (s j) (k j)).ne'
  rw [show (2 : ℝ) ^ ((m : ℝ) / 2) / cliffordHermiteGamma m (s j) (k j) *
      ((2 : ℝ) ^ (-(m : ℝ) / 2) * cliffordHermiteGamma m (s j) (k j)) = 1 by
    rw [neg_div, Real.rpow_neg (by norm_num)]
    field_simp, one_smul]

/-! ## The complex `L²` space and its pieces -/

variable (m) in
/-- `L²(ℝᵐ; ℂ_m)`. -/
abbrev ComplexCliffordL2 := Lp (CliffordCoordVec m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))

variable (m) in
/-- `P ↦ φ_{s,P}` into `L²(ℝᵐ; ℂ_m)`. -/
def cliffordHermiteFunctionL2 (s : ℕ) : CliffordPolynomial m →ₗ[ℝ] ComplexCliffordL2 m :=
  (toLpCLM ℝ (E := EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) 2 volume).toLinearMap ∘ₗ
    gaussPoly m ∘ₗ cliffordHermiteStep m ^ s

theorem cliffordHermiteFunctionL2_apply (s : ℕ) (P : CliffordPolynomial m) :
    cliffordHermiteFunctionL2 m s P = (cliffordHermiteFunction m s P).toLp 2 := rfl

/-- `⟪φ_{s,P}, φ_{t,Q}⟫_{L²} = 2^{−m/2} [⟨H_s P, H_t Q⟩]₀`. -/
theorem inner_cliffordHermiteFunctionL2 (s t : ℕ) (P Q : CliffordPolynomial m) :
    inner ℂ (cliffordHermiteFunctionL2 m s P) (cliffordHermiteFunctionL2 m t Q) =
      (((2 : ℝ) ^ (-(m : ℝ) / 2) *
        cliffordScalarCoord m (hermiteInner (cliffordHermite s P) (cliffordHermite t Q)) : ℝ) : ℂ) := by
  rw [cliffordHermiteFunctionL2_apply, cliffordHermiteFunctionL2_apply, cliffordHermiteFunction,
    cliffordHermiteFunction, inner_toLp_gaussPoly, cliffordIntegral_cliffordConj_mul_gaussPolyReal,
    map_smul, smul_eq_mul]

variable (m) in
/-- **The piece `𝒱_{s,k} = span_ℂ {φ_{s,P} : P ∈ M_k}`** of `L²(ℝᵐ; ℂ_m)`. -/
def cliffordHermitePiece (i : ℕ × ℕ) : Submodule ℂ (ComplexCliffordL2 m) :=
  Submodule.span ℂ (cliffordHermiteFunctionL2 m i.1 '' (homogeneousMonogenicSubmodule m i.2 : Set _))

instance (i : ℕ × ℕ) : FiniteDimensional ℂ (cliffordHermitePiece m i) := by
  set b := Module.finBasis ℝ (homogeneousMonogenicSubmodule m i.2)
  have hle : cliffordHermitePiece m i ≤
      Submodule.span ℂ (Set.range fun j => cliffordHermiteFunctionL2 m i.1 (b j)) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨P, hP, rfl⟩
    have hPe : P = ∑ j, b.repr ⟨P, hP⟩ j • (b j : CliffordPolynomial m) := by
      have h := congrArg Subtype.val (b.sum_repr ⟨P, hP⟩)
      rw [Submodule.coe_sum] at h
      exact h.symm
    rw [SetLike.mem_coe, hPe, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have := FiniteDimensional.span_of_finite ℂ
    (Set.finite_range fun j => cliffordHermiteFunctionL2 m i.1 (b j))
  exact Submodule.finiteDimensional_of_le hle

theorem cliffordHermiteFunctionL2_mem_piece {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    cliffordHermiteFunctionL2 m s P ∈ cliffordHermitePiece m (s, k) :=
  Submodule.subset_span ⟨P, hP, rfl⟩

/-- **The pieces are pairwise orthogonal.** -/
theorem cliffordHermitePiece_orthogonalFamily :
    OrthogonalFamily ℂ (fun i => cliffordHermitePiece m i)
      fun i => (cliffordHermitePiece m i).subtypeₗᵢ := by
  refine orthogonalFamily_iff_pairwise.2 fun i j hij => Submodule.isOrtho_span.2 ?_
  rintro _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  have hP' := (mem_homogeneousMonogenicSubmodule _).mp hP
  have hQ' := (mem_homogeneousMonogenicSubmodule _).mp hQ
  have hne : i.1 ≠ j.1 ∨ i.2 ≠ j.2 := not_and_or.1 fun h => hij (Prod.ext h.1 h.2)
  rw [inner_cliffordHermiteFunctionL2, hermiteInner_cliffordHermite_eq_zero hP'.1 hP'.2 hQ'.1 hQ'.2 hne,
    map_zero, mul_zero, Complex.ofReal_zero]

/-! ## Completeness -/

/-- `e^{−|x|²/2} p(√2 x) e_A`, in coordinates. -/
theorem gaussPoly_tmul_basis_apply (A : Finset (Fin m)) (p : MvPolynomial (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    gaussPoly m (CliffordPolynomial.tmul (euclideanCliffordBasis m A) p) x =
      ((MvPolynomial.eval (fun j => √2 * x j) p * Real.exp (-(‖x‖ ^ 2) / 2) : ℝ) : ℂ) •
        EuclideanSpace.single A 1 := by
  rw [gaussPoly_apply, cliffordPolynomialRealize_tmul, map_smul, smul_smul]
  have h : cliffordC m (euclideanCliffordBasis m A) = EuclideanSpace.single A 1 := by
    ext B
    rw [cliffordC_basis, PiLp.single_apply]
    simp [eq_comm]
  rw [h, ← Complex.coe_smul, mul_comm]

/-- An element of `L²(ℝᵐ; ℂ_m)` orthogonal to every `e^{−|x|²/2} Q(√2 x)` vanishes. -/
theorem eq_zero_of_inner_toLp_gaussPoly {u : ComplexCliffordL2 m}
    (h : ∀ Q : CliffordPolynomial m, inner ℂ ((gaussPoly m Q).toLp 2) u = 0) : u = 0 := by
  have hA : ∀ A : Finset (Fin m), (fun x => (u : EuclideanSpace ℝ (Fin m) → CliffordCoordVec m) x A)
      =ᵐ[volume] 0 := by
    intro A
    refine ae_eq_zero_of_integral_eval_sqrt_two_mul_gaussian_complex
      ((EuclideanSpace.proj A : CliffordCoordVec m →L[ℂ] ℂ).comp_memLp' (Lp.memLp u)) fun p => ?_
    have h0 := h (CliffordPolynomial.tmul (euclideanCliffordBasis m A) p)
    rw [MeasureTheory.L2.inner_def] at h0
    rw [← h0]
    refine integral_congr_ae ?_
    filter_upwards [SchwartzMap.coeFn_toLp (gaussPoly m (CliffordPolynomial.tmul
      (euclideanCliffordBasis m A) p)) 2 volume] with x hx
    rw [hx, gaussPoly_tmul_basis_apply, inner_smul_left, EuclideanSpace.inner_single_left,
      Complex.conj_ofReal, map_one, one_mul]
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 hA, Lp.coeFn_zero (CliffordCoordVec m) 2
    (volume : Measure (EuclideanSpace ℝ (Fin m)))] with x hx h0
  rw [h0]
  ext A
  exact hx A

/-- **The `φ_{s,P}` are complete**: an element of `L²(ℝᵐ; ℂ_m)` orthogonal to every `φ_{s,P}`,
`P ∈ M_k`, vanishes, `m ≥ 1`. -/
theorem eq_zero_of_inner_cliffordHermiteFunctionL2 (hm : 0 < m) {u : ComplexCliffordL2 m}
    (h : ∀ s k, ∀ P ∈ homogeneousMonogenicSubmodule m k,
      inner ℂ (cliffordHermiteFunctionL2 m s P) u = 0) : u = 0 := by
  refine eq_zero_of_inner_toLp_gaussPoly fun Q => ?_
  set L := (toLpCLM ℝ (E := EuclideanSpace ℝ (Fin m)) (CliffordCoordVec m) 2 volume).toLinearMap ∘ₗ
    gaussPoly m
  let Λ : CliffordPolynomial m →ₗ[ℝ] ℂ :=
    { toFun := fun Q => inner ℂ (L Q) u
      map_add' := fun a b => by rw [map_add, inner_add_left]
      map_smul' := fun r a => by
        rw [map_smul, RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]
        simp [Complex.real_smul] }
  have hspan : Submodule.span ℝ (cliffordHermiteSet m) ≤ LinearMap.ker Λ :=
    Submodule.span_le.2 fun _ ⟨s, k, M, hM, hMeq⟩ => by
      subst hMeq
      exact h s k M hM
  exact hspan (by rw [span_cliffordHermiteSet hm]; trivial)

/-- **`L²(ℝᵐ; ℂ_m) = ⨁̂_{s,k} 𝒱_{s,k}`**, `m ≥ 1`: the generalized Clifford–Hermite functions form an
orthogonal basis of `L²(ℝᵐ; ℂ_m)`. -/
theorem cliffordHermitePiece_isHilbertSum (hm : 0 < m) :
    IsHilbertSum ℂ (fun i => cliffordHermitePiece m i)
      fun i => (cliffordHermitePiece m i).subtypeₗᵢ := by
  refine IsHilbertSum.mkInternal _ cliffordHermitePiece_orthogonalFamily ?_
  have hbot : (⨆ i, cliffordHermitePiece m i)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    refine eq_zero_of_inner_cliffordHermiteFunctionL2 hm fun s k P hP => ?_
    exact (Submodule.mem_orthogonal _ _).1 hu _
      (Submodule.mem_iSup_of_mem (s, k) (cliffordHermiteFunctionL2_mem_piece hP))
  rw [← Submodule.orthogonal_orthogonal_eq_closure, hbot, Submodule.bot_orthogonal_eq_top]

/-! ## Formal adjoints on `𝓢(ℝᵐ; ℂ_m)` for the `L²` pairing -/

/-- `B` is the formal adjoint of `A` for the `L²` pairing of Schwartz functions:
`⟪A f, g⟫ = ⟪f, B g⟫`. -/
def IsSchwartzAdjoint (A B : Module.End ℂ (CliffordSchwartz m)) : Prop :=
  ∀ f g : CliffordSchwartz m, inner ℂ ((A f).toLp 2) (g.toLp 2) = inner ℂ (f.toLp 2) ((B g).toLp 2)

namespace IsSchwartzAdjoint

theorem mul {A A' B B' : Module.End ℂ (CliffordSchwartz m)} (hA : IsSchwartzAdjoint A A')
    (hB : IsSchwartzAdjoint B B') : IsSchwartzAdjoint (A * B) (B' * A') := fun f g => by
  rw [mul_apply_eq_comp, hA, hB, mul_apply_eq_comp]

theorem sub {A A' B B' : Module.End ℂ (CliffordSchwartz m)} (hA : IsSchwartzAdjoint A A')
    (hB : IsSchwartzAdjoint B B') : IsSchwartzAdjoint (A - B) (A' - B') := fun f g => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, toLp_two_sub, toLp_two_sub, inner_sub_left,
    inner_sub_right, hA, hB]

theorem neg {A A' : Module.End ℂ (CliffordSchwartz m)} (hA : IsSchwartzAdjoint A A') :
    IsSchwartzAdjoint (-A) (-A') := fun f g => by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, toLp_two_neg, toLp_two_neg, inner_neg_left,
    inner_neg_right, hA]

theorem sum {ι : Type*} (s : Finset ι) {A A' : ι → Module.End ℂ (CliffordSchwartz m)}
    (h : ∀ i ∈ s, IsSchwartzAdjoint (A i) (A' i)) :
    IsSchwartzAdjoint (∑ i ∈ s, A i) (∑ i ∈ s, A' i) := fun f g => by
  rw [LinearMap.sum_apply, LinearMap.sum_apply, toLp_two_sum, toLp_two_sum, sum_inner, inner_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi f g

end IsSchwartzAdjoint

/-- `∂ⱼ† = −∂ⱼ`. -/
theorem isSchwartzAdjoint_derivOp (j : Fin m) :
    IsSchwartzAdjoint ((schwartzDiracWeyl m).D j) (-(schwartzDiracWeyl m).D j) := fun f g => by
  rw [LinearMap.neg_apply, SchwartzMap.inner_toL2_toL2_eq _ _ volume,
    SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  change ∫ x, inner ℂ ((∂_{unitVec j} f) x) (g x) = ∫ x, inner ℂ (f x) ((-∂_{unitVec j} g) x)
  simp only [neg_apply, inner_neg_right, integral_neg]
  rw [integral_inner_lineDerivOp_right, neg_neg]

/-- `xⱼ† = xⱼ`. -/
theorem isSchwartzAdjoint_coordOp (j : Fin m) :
    IsSchwartzAdjoint ((schwartzDiracWeyl m).X j) ((schwartzDiracWeyl m).X j) := fun f g => by
  rw [SchwartzMap.inner_toL2_toL2_eq _ _ volume, SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change inner ℂ (schwartzCoordOp j f x) (g x) = inner ℂ (f x) (schwartzCoordOp j g x)
  rw [schwartzCoordOp_apply, schwartzCoordOp_apply, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]

/-- `b† = b̄` for the left multiplications. -/
theorem isSchwartzAdjoint_cliffordOp (b : EuclideanCliffordAlgebra m) :
    IsSchwartzAdjoint (schwartzCliffordOp b) (schwartzCliffordOp (cliffordConj b)) := fun f g => by
  rw [SchwartzMap.inner_toL2_toL2_eq _ _ volume, SchwartzMap.inner_toL2_toL2_eq _ _ volume]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [schwartzCliffordOp_apply, inner_cliffordMulC]

/-- **`Γ` is formally symmetric** for the `L²` pairing of Schwartz functions. -/
theorem isSchwartzAdjoint_gamma :
    IsSchwartzAdjoint (schwartzDiracWeyl m).gamma (schwartzDiracWeyl m).gamma := by
  refine (IsSchwartzAdjoint.sum _ fun i _ => IsSchwartzAdjoint.sum _ fun j hj => ?_).neg
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
  have hG : ∀ l, IsSchwartzAdjoint ((schwartzDiracWeyl m).G l) (-(schwartzDiracWeyl m).G l) :=
    fun l => by
    have h := isSchwartzAdjoint_cliffordOp (m := m) (euclideanCliffordGenerator l)
    rwa [euclideanCliffordGenerator, cliffordConj_ι, ← euclideanCliffordGenerator,
      schwartzCliffordOp_neg] at h
  have hX := isSchwartzAdjoint_coordOp (m := m)
  have hD := isSchwartzAdjoint_derivOp (m := m)
  set S := schwartzDiracWeyl m
  have h := ((hG i).mul (hG j)).mul (((hX i).mul (hD j)).sub ((hX j).mul (hD i)))
  convert h using 1
  have h1 : S.D j * S.X i = S.X i * S.D j := S.D_X_of_ne hij.symm
  have h2 : S.D i * S.X j = S.X j * S.D i := S.D_X_of_ne hij
  have hGG : S.G j * S.G i = -(S.G i * S.G j) := S.G_anticomm j i hij.symm
  have hc : ∀ (A : Module.End ℂ (CliffordSchwartz m)), (∀ l, S.G l * A = A * S.G l) →
      S.G i * S.G j * A = A * (S.G i * S.G j) := fun A hA => by
    rw [mul_assoc, hA j, ← mul_assoc, hA i, mul_assoc]
  have hL : ∀ l, S.G l * (S.X i * S.D j - S.X j * S.D i) =
      (S.X i * S.D j - S.X j * S.D i) * S.G l := fun l => by
    simp only [mul_sub, sub_mul, ← mul_assoc, S.G_X]
    simp only [mul_assoc, S.G_D]
  rw [hc _ hL]
  simp only [neg_mul, mul_neg, neg_neg, sub_mul, h1, h2, hGG]
  noncomm_ring

end CliffordAnalysis
