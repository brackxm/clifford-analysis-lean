/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.SpinorMonogenicLowDimension
public import CliffordAnalysis.Spherical.MonogenicInvariantClassification

/-!
# The spinor-valued spherical monogenics are irreducible under `Pin(n)`

[Bra10, p. 2]: each term `X^p M_k(ℝ^m; S)` of the Fischer decomposition (2) of the spinor-valued
polynomials is an irreducible `Pin(m)`-module, `S = ℂ_m I` the spinor space, `I` a primitive
idempotent of `ℂ_m = ℂ ⊗ Cl_{0,m}`.  Here, for `n ≥ 3` (the cases `n = 1, 2` are
`Spherical/SpinorMonogenicLowDimension.lean`):

* `exists_eq_of_spin_invariant_complex` — **the invariant complex right submodules of
  `M_k(ℂ_n)`**: a complex subspace `W` invariant under every `L(s)`, `s ∈ Spin(n)`, and every
  right multiplication by `Cl_{0,n}` meets `M_k(ℂ_n)` in `{f ∈ M_k(ℂ_n) : α f + β e_N f = f}` for
  some `α, β ∈ ℂ`.  The projection onto `W` along its orthogonal complement for the real part of the
  Hermitian sphere pairing (`complexifyBilinForm` of `polynomialSphereForm`) is complex-linear and
  commutes with the action and with right multiplication; its real and imaginary parts on real
  arguments are left multiplications by `a + b e_N` (`exists_eq_smul_of_commute_spinActionLinear`,
  `Spherical/MonogenicCommutant.lean`).
* `spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_three_le` — **`M_k(S)` is an irreducible
  `Pin(n)`-module**, `n ≥ 3`: a complex subspace of `M_k(S)` invariant under every `L(s) f(x) = s f(s̄ x s)`,
  `s ∈ Pin(n)`, is `0` or `M_k(S)`, for an idempotent `I` with `I ℂ_n I = ℂ I` (primitivity).
  Its right `ℂ_n`-span `W` falls under the classification, and `W I` is back in the subspace, since
  `I c I ∈ ℂ I`.  For `n` odd, `e_N` is central and `α + β e_N` acts on `M_k(S)` as the scalar
  `z` with `I (α + β e_N) I = z I`; for `n` even, `e_N` anticommutes with `L(e₀)`, which forces `β = 0`.
  `spinorMonogenic_eq_bot_or_eq_of_pin_invariant` — the same for every `n ≥ 1`, with
  `spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_le_two` for `n = 1, 2`.
* `spinorPositionMonogenic_eq_bot_or_eq_of_pin_invariant` — **the same for each
  `X^p M_k(S)`**, `n ≥ 1`, as `X^p` commutes with the action.
* `exists_primitive_idempotent` — `ℂ_n` has a primitive idempotent for every `n`, through
  `ℂ_{2m} ≅ ℂ(2^m)` and `ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)`.
* `spinorFischer_irreducible_pieces` — **[Bra10, (2)] in full**, `n ≥ 1`: the spinor-valued
  polynomials of degree `d` are the internal direct sum of the `X^s M_{d−s}(S)`, each an
  irreducible `Pin(n)`-module, nonzero exactly when `n ≥ 2` or `s = d`.

## Deviations from the source

The source names no restriction on `m`.  The commutant theorem of the library needs `n ≥ 3`; the
cases `n = 1, 2` go through evaluation at `e₀` instead.  For `n = 1` the pieces `X^s M_{d−s}(S)`,
`s < d`, are zero (`spinorMonogenicSubmodule_one_eq_bot`), irreducible only in the trivial sense;
the source does not say so.  The case `n = 0` is left out.  The spinor space is the left ideal `ℂ_n I` inside `ℂ_n`, the
spinor-valued polynomials the `ℂ_n`-valued ones with `f I = f`
(`Polynomial/SpinorFischer.lean`); primitivity of `I` enters as the hypothesis
`∀ c, ∃ z, I c I = z I`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra TensorProduct ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The sphere pairing `∫ [f̄ g]₀ dσ` on all Clifford polynomials, as a real bilinear form. -/
def polynomialSphereForm (n : ℕ) : LinearMap.BilinForm ℝ (CliffordPolynomial n) :=
  LinearMap.mk₂ ℝ (fun f g => sphereScalarInner (sphereRestrict n f) (sphereRestrict n g))
    (fun f₁ f₂ g => by
      rw [map_add, sphereScalarInner_add_left
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)])
    (fun c f g => by rw [map_smul, sphereScalarInner_smul_left, smul_eq_mul])
    (fun f g₁ g₂ => by
      rw [map_add, sphereScalarInner_add_right
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)
        (continuous_sphereCoordinates_sphereRestrict _)])
    (fun c f g => by rw [map_smul, sphereScalarInner_smul_right, smul_eq_mul])

theorem polynomialSphereForm_apply (f g : CliffordPolynomial n) :
    polynomialSphereForm n f g = sphereScalarInner (sphereRestrict n f) (sphereRestrict n g) :=
  rfl

/-- Left multiplication by `e_N` on `ℂ_n`-valued polynomials. -/
def complexPseudoscalarMul (n : ℕ) :
    ComplexCliffordPolynomial n →ₗ[ℂ] ComplexCliffordPolynomial n :=
  (leftCliffordMulRealLinear (euclideanPseudoscalar n)).baseChange ℂ

/-- **The invariant complex right submodules of `M_k(ℂ_n)`**, `n ≥ 3`: a complex subspace `W`
invariant under every `L(s)`, `s ∈ Spin(n)`, and every right multiplication by `Cl_{0,n}` meets
`M_k(ℂ_n)` in `{f ∈ M_k(ℂ_n) : α f + β e_N f = f}` for some `α, β ∈ ℂ`. -/
theorem exists_eq_of_spin_invariant_complex (hn : 3 ≤ n) {k : ℕ}
    {W : Submodule ℂ (ComplexCliffordPolynomial n)}
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ W,
      (spinActionLinear s).baseChange ℂ f ∈ W)
    (hR : ∀ a : EuclideanCliffordAlgebra n, ∀ f ∈ W, (polynomialRightMul a).baseChange ℂ f ∈ W) :
    ∃ α β : ℂ, ∀ f ∈ complexMonogenicSubmodule n k,
      (f ∈ W ↔ α • f + β • complexPseudoscalarMul n f = f) := by
  classical
  have hn0 : 0 < n := by omega
  set M := homogeneousMonogenicSubmodule n k with hMdef
  set E : Submodule ℝ (ComplexCliffordPolynomial n) :=
    (complexMonogenicSubmodule n k).restrictScalars ℝ with hEdef
  have : FiniteDimensional ℝ E := finiteDimensional_complexifySubmodule M
  have hmemE : ∀ x : ComplexCliffordPolynomial n, x ∈ E ↔ complexifyRe x ∈ M ∧ complexifyIm x ∈ M :=
    fun x => Iff.rfl
  -- the real form on `E`
  set S := polynomialSphereForm n
  set B : LinearMap.BilinForm ℝ E := (complexifyBilinForm S).restrict E with hBdef
  have hBapply : ∀ x y : E, B x y = S (complexifyRe (x : ComplexCliffordPolynomial n))
      (complexifyRe (y : ComplexCliffordPolynomial n)) +
      S (complexifyIm (x : ComplexCliffordPolynomial n))
        (complexifyIm (y : ComplexCliffordPolynomial n)) := fun x y => rfl
  have hrefl : LinearMap.BilinForm.IsRefl B := fun x y h => by
    rw [hBapply] at h ⊢
    rw [polynomialSphereForm_apply, polynomialSphereForm_apply] at h ⊢
    rw [sphereScalarInner_comm, sphereScalarInner_comm (sphereRestrict n (complexifyIm _))]
    exact h
  have hreal0 : ∀ f ∈ M, S f f = 0 → f = 0 := fun f hf h => by
    rw [polynomialSphereForm_apply,
      sphereScalarInner_self_eq_zero_iff (continuous_sphereCoordinates_sphereRestrict _)] at h
    exact eq_zero_of_sphereRestrict_eq_zero hn0 ((mem_homogeneousMonogenicSubmodule _).1 hf).1 h
  have hdef : ∀ x : E, B x x = 0 → x = 0 := fun x hx => by
    rw [hBapply] at hx
    have h1 := sphereScalarInner_self_nonneg (sphereRestrict n (complexifyRe (x : _)))
    have h2 := sphereScalarInner_self_nonneg (sphereRestrict n (complexifyIm (x : _)))
    rw [polynomialSphereForm_apply, polynomialSphereForm_apply] at hx
    have hre := hreal0 _ x.2.1 (by rw [polynomialSphereForm_apply]; linarith)
    have him := hreal0 _ x.2.2 (by rw [polynomialSphereForm_apply]; linarith)
    exact Subtype.ext (eq_zero_of_complexifyRe_of_complexifyIm hre him)
  -- the projection onto `W`
  obtain ⟨V', hV'mem⟩ : ∃ V' : Submodule ℝ E,
      ∀ x : E, x ∈ V' ↔ (x : ComplexCliffordPolynomial n) ∈ W :=
    ⟨(W.restrictScalars ℝ).comap E.subtype, fun x => Iff.rfl⟩
  obtain ⟨Wp, hWp⟩ : ∃ Wp, Wp = LinearMap.BilinForm.orthogonal B V' := ⟨_, rfl⟩
  have hc : IsCompl V' Wp := hWp ▸ isCompl_orthogonal_of_definite B V' hrefl
    fun x _ hx => hdef x hx
  obtain ⟨P, hP⟩ : ∃ P : E →ₗ[ℝ] E, P = Submodule.projection (E := E) V' Wp hc := ⟨_, rfl⟩
  have hPv : ∀ v ∈ V', P v = v := fun v hv => by
    rw [hP]; exact Submodule.projection_apply_of_mem_left hc hv
  have hPw : ∀ w ∈ Wp, P w = 0 := fun w hw => by
    rw [hP]; exact (Submodule.projection_apply_eq_zero_iff hc).2 hw
  have hPmem : ∀ x, P x ∈ V' := fun x => by rw [hP]; exact Submodule.projection_apply_mem hc x
  have hsplit : ∀ x, ∃ w ∈ Wp, P x + w = x := fun x =>
    ⟨_, Submodule.projection_apply_mem hc.symm x, by
      rw [hP]; exact Submodule.projection_add_projection_eq_self hc x⟩
  have hPcomm : ∀ T : E →ₗ[ℝ] E, (∀ v ∈ V', T v ∈ V') → (∀ w ∈ Wp, T w ∈ Wp) →
      ∀ x, P (T x) = T (P x) := by
    intro T hTV hTW x
    obtain ⟨w, hw, hx⟩ := hsplit x
    conv_lhs => rw [← hx]
    rw [map_add, map_add, hPv _ (hTV _ (hPmem x)), hPw _ (hTW _ hw), add_zero]
  -- the operators on `E`
  have hLE : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ x ∈ E,
      ((spinActionLinear s).baseChange ℂ).restrictScalars ℝ x ∈ E := fun s x hx =>
    ⟨by rw [LinearMap.restrictScalars_apply, complexifyRe_baseChange]
        exact spinActionLinear_mem_homogeneousMonogenicSubmodule s hx.1,
      by rw [LinearMap.restrictScalars_apply, complexifyIm_baseChange]
         exact spinActionLinear_mem_homogeneousMonogenicSubmodule s hx.2⟩
  have hRE : ∀ a : EuclideanCliffordAlgebra n, ∀ x ∈ E,
      ((polynomialRightMul a).baseChange ℂ).restrictScalars ℝ x ∈ E := fun a x hx =>
    ⟨by rw [LinearMap.restrictScalars_apply, complexifyRe_baseChange]
        exact polynomialRightMul_mem_homogeneousMonogenicSubmodule a hx.1,
      by rw [LinearMap.restrictScalars_apply, complexifyIm_baseChange]
         exact polynomialRightMul_mem_homogeneousMonogenicSubmodule a hx.2⟩
  have hJE : ∀ x ∈ E, (Complex.I • LinearMap.id : ComplexCliffordPolynomial n →ₗ[ℂ] _).restrictScalars ℝ x ∈ E :=
    fun x hx => (complexMonogenicSubmodule n k).smul_mem Complex.I hx
  set Ls := fun s => (((spinActionLinear s).baseChange ℂ).restrictScalars ℝ).restrict (hLE s)
  set Ra := fun a => (((polynomialRightMul a).baseChange ℂ).restrictScalars ℝ).restrict (hRE a)
  set J := ((Complex.I • LinearMap.id : ComplexCliffordPolynomial n →ₗ[ℂ] _).restrictScalars ℝ).restrict
    hJE
  have hLsapp : ∀ s (x : E), ((Ls s x : E) : ComplexCliffordPolynomial n) =
      (spinActionLinear s).baseChange ℂ x := fun s x => rfl
  have hRaapp : ∀ a (x : E), ((Ra a x : E) : ComplexCliffordPolynomial n) =
      (polynomialRightMul a).baseChange ℂ x := fun a x => rfl
  have hJapp : ∀ x : E, ((J x : E) : ComplexCliffordPolynomial n) = Complex.I • (x : _) :=
    fun x => rfl
  have hLsV : ∀ s, ∀ v ∈ V', Ls s v ∈ V' := fun s v hv => by
    rw [hV'mem, hLsapp]; exact hL s _ ((hV'mem v).1 hv)
  have hRaV : ∀ a, ∀ v ∈ V', Ra a v ∈ V' := fun a v hv => by
    rw [hV'mem, hRaapp]; exact hR a _ ((hV'mem v).1 hv)
  have hJV : ∀ v ∈ V', J v ∈ V' := fun v hv => by
    rw [hV'mem, hJapp]; exact W.smul_mem _ ((hV'mem v).1 hv)
  -- invariance of the form
  have hSL : ∀ (s : spinGroup (euclideanQuadraticForm n)) (f g : CliffordPolynomial n),
      S (spinActionLinear s f) (spinActionLinear s g) = S f g := fun s f g => by
    rw [polynomialSphereForm_apply, polynomialSphereForm_apply, sphereRestrict_spinActionLinear,
      sphereRestrict_spinActionLinear, sphereScalarInner_sphereSpinAction]
  have hBL : ∀ s (x y : E), B (Ls s x) (Ls s y) = B x y := fun s x y => by
    rw [hBapply, hBapply, hLsapp, hLsapp, complexifyRe_baseChange, complexifyRe_baseChange,
      complexifyIm_baseChange, complexifyIm_baseChange, hSL, hSL]
  have hBR : ∀ a (x y : E), B x (Ra a y) = B (Ra (cliffordConj a) x) y := fun a x y => by
    rw [hBapply, hBapply, hRaapp, hRaapp, complexifyRe_baseChange, complexifyRe_baseChange,
      complexifyIm_baseChange, complexifyIm_baseChange, polynomialSphereForm_apply,
      polynomialSphereForm_apply, polynomialSphereForm_apply, polynomialSphereForm_apply,
      sphereScalarInner_polynomialRightMul, sphereScalarInner_polynomialRightMul]
  have hBJ : ∀ x y : E, B (J x) (J y) = B x y := fun x y => by
    rw [hBapply, hBapply, hJapp, hJapp]
    exact complexifyBilinForm_I_smul S _ _
  have hLinv : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ x : E, Ls s (Ls s⁻¹ x) = x :=
    fun s x => Subtype.ext (by
      rw [hLsapp, hLsapp]
      refine complexify_ext ?_ ?_ <;>
      · simp only [complexifyRe_baseChange, complexifyIm_baseChange]
        have h := LinearMap.congr_fun ((spinActionHom n).map_mul s s⁻¹)
        simp only [mul_inv_cancel, map_one] at h
        exact (h _).symm)
  have hLsW : ∀ s, ∀ w ∈ Wp, Ls s w ∈ Wp := by
    intro s w hw
    rw [hWp, LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro v hv
    have hv' := hLinv s v
    change B v (Ls s w) = 0
    rw [← hv', hBL]
    exact hw _ (hLsV _ v hv)
  have hRaW : ∀ a, ∀ w ∈ Wp, Ra a w ∈ Wp := by
    intro a w hw
    rw [hWp, LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro v hv
    change B v (Ra a w) = 0
    rw [hBR]
    exact hw _ (hRaV _ v hv)
  have hJJ : ∀ x : E, J (J x) = -x := fun x => Subtype.ext (by
    rw [hJapp, hJapp, smul_smul, Complex.I_mul_I, neg_one_smul, Submodule.coe_neg])
  have hJW : ∀ w ∈ Wp, J w ∈ Wp := by
    intro w hw
    rw [hWp, LinearMap.BilinForm.mem_orthogonal_iff] at hw ⊢
    intro v hv
    change B v (J w) = 0
    have hv' : J (-(J v)) = v := by rw [map_neg, hJJ, neg_neg]
    rw [← hv', hBJ]
    exact hw _ (by rw [map_neg] at *; exact V'.neg_mem (hJV v hv))
  -- extend `P` to all `ℂ_n`-valued polynomials
  obtain ⟨E', hEE'⟩ := Submodule.exists_isCompl E
  obtain ⟨C, hCval⟩ : ∃ C : ComplexCliffordPolynomial n →ₗ[ℝ] ComplexCliffordPolynomial n,
      ∀ x (hx : x ∈ E), C x = (P ⟨x, hx⟩ : ComplexCliffordPolynomial n) :=
    ⟨E.subtype ∘ₗ P ∘ₗ E.projectionOnto E' hEE', fun x hx => by
      simp only [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hEE' hx,
        Submodule.subtype_apply]⟩
  have hCE : ∀ x ∈ E, C x ∈ E := fun x hx => by rw [hCval x hx]; exact (P _).2
  have hCJ : ∀ x ∈ E, C (Complex.I • x) = Complex.I • C x := fun x hx => by
    rw [hCval _ ((complexMonogenicSubmodule n k).smul_mem Complex.I hx), hCval x hx]
    have := hPcomm J hJV hJW ⟨x, hx⟩
    exact congrArg Subtype.val this
  have hCL : ∀ s, ∀ x ∈ E, C ((spinActionLinear s).baseChange ℂ x) =
      (spinActionLinear s).baseChange ℂ (C x) := fun s x hx => by
    have hm : (spinActionLinear s).baseChange ℂ x ∈ E := hLE s x hx
    rw [hCval _ hm, hCval x hx]
    have := hPcomm (Ls s) (hLsV s) (hLsW s) ⟨x, hx⟩
    exact congrArg Subtype.val this
  have hCR : ∀ a, ∀ x ∈ E, C ((polynomialRightMul a).baseChange ℂ x) =
      (polynomialRightMul a).baseChange ℂ (C x) := fun a x hx => by
    have hm : (polynomialRightMul a).baseChange ℂ x ∈ E := hRE a x hx
    rw [hCval _ hm, hCval x hx]
    have := hPcomm (Ra a) (hRaV a) (hRaW a) ⟨x, hx⟩
    exact congrArg Subtype.val this
  -- its real and imaginary parts on real arguments
  have h1E : ∀ f ∈ M, (1 : ℂ) ⊗ₜ[ℝ] f ∈ E := fun f hf => tmul_mem_complexifySubmodule 1 hf
  set C₁ : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
    complexifyRe ∘ₗ C ∘ₗ TensorProduct.mk ℝ ℂ (CliffordPolynomial n) 1
  set C₂ : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
    complexifyIm ∘ₗ C ∘ₗ TensorProduct.mk ℝ ℂ (CliffordPolynomial n) 1
  have hC₁ : ∀ f, C₁ f = complexifyRe (C ((1 : ℂ) ⊗ₜ[ℝ] f)) := fun f => rfl
  have hC₂ : ∀ f, C₂ f = complexifyIm (C ((1 : ℂ) ⊗ₜ[ℝ] f)) := fun f => rfl
  obtain ⟨a₁, b₁, hab₁⟩ := exists_eq_smul_of_commute_spinActionLinear hn C₁
    (fun f hf => by rw [hC₁]; exact (hCE _ (h1E f hf)).1)
    (fun s f hf => by
      rw [hC₁, hC₁, show (1 : ℂ) ⊗ₜ[ℝ] spinActionLinear s f =
        (spinActionLinear s).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] f) from rfl, hCL s _ (h1E f hf),
        complexifyRe_baseChange])
    (fun a f hf => by
      rw [hC₁, hC₁, show (1 : ℂ) ⊗ₜ[ℝ] polynomialRightMul a f =
        (polynomialRightMul a).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] f) from rfl, hCR a _ (h1E f hf),
        complexifyRe_baseChange])
  obtain ⟨a₂, b₂, hab₂⟩ := exists_eq_smul_of_commute_spinActionLinear hn C₂
    (fun f hf => by rw [hC₂]; exact (hCE _ (h1E f hf)).2)
    (fun s f hf => by
      rw [hC₂, hC₂, show (1 : ℂ) ⊗ₜ[ℝ] spinActionLinear s f =
        (spinActionLinear s).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] f) from rfl, hCL s _ (h1E f hf),
        complexifyIm_baseChange])
    (fun a f hf => by
      rw [hC₂, hC₂, show (1 : ℂ) ⊗ₜ[ℝ] polynomialRightMul a f =
        (polynomialRightMul a).baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] f) from rfl, hCR a _ (h1E f hf),
        complexifyIm_baseChange])
  set α : ℂ := ⟨a₁, a₂⟩
  set β : ℂ := ⟨b₁, b₂⟩
  have hCreal : ∀ f ∈ M, C ((1 : ℂ) ⊗ₜ[ℝ] f) =
      α • ((1 : ℂ) ⊗ₜ[ℝ] f) + β • complexPseudoscalarMul n ((1 : ℂ) ⊗ₜ[ℝ] f) := by
    intro f hf
    have hre := hab₁ f hf
    have him := hab₂ f hf
    rw [hC₁] at hre
    rw [hC₂] at him
    refine complexify_ext ?_ ?_
    · rw [hre, map_add, complexifyRe_smul, complexifyRe_smul, complexPseudoscalarMul,
        complexifyRe_baseChange, complexifyIm_baseChange]
      simp [α, β, add_smul, smul_assoc, leftCliffordMulRealLinear, Algebra.algebraMap_eq_smul_one]
    · rw [him, map_add, complexifyIm_smul, complexifyIm_smul, complexPseudoscalarMul,
        complexifyRe_baseChange, complexifyIm_baseChange]
      simp [α, β, add_smul, smul_assoc, leftCliffordMulRealLinear, Algebra.algebraMap_eq_smul_one]
  have hCx : ∀ x ∈ E, C x = α • x + β • complexPseudoscalarMul n x := by
    intro x hx
    have hx' := one_tmul_add_I_smul_complexify x
    have hI : Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] complexifyIm x) ∈ E :=
      (complexMonogenicSubmodule n k).smul_mem _ (h1E _ hx.2)
    conv_lhs => rw [← hx']
    rw [map_add, hCJ _ (h1E _ hx.2), hCreal _ hx.1, hCreal _ hx.2]
    conv_rhs => rw [← hx']
    simp only [map_add, map_smul, smul_add, smul_comm Complex.I α, smul_comm Complex.I β]
    abel
  refine ⟨α, β, fun f hf => ?_⟩
  rw [← hCx f hf, hCval f hf]
  constructor
  · intro hfW
    rw [hPv _ ((hV'mem ⟨f, hf⟩).2 hfW)]
  · intro hPf
    have : (⟨f, hf⟩ : E) = P ⟨f, hf⟩ := Subtype.ext hPf.symm
    have hmem := hPmem ⟨f, hf⟩
    rw [← this, hV'mem] at hmem
    exact hmem

/-! ### `e_N` on complex Clifford polynomials -/

/-- Left multiplication by `e_N` is injective, `e_N² = ±1`. -/
theorem eq_zero_of_euclideanPseudoscalar_smul_eq_zero {f : CliffordPolynomial n}
    (h : euclideanPseudoscalar n • f = 0) : f = 0 := by
  have h2 : euclideanPseudoscalar n • euclideanPseudoscalar n • f = 0 := by rw [h, smul_zero]
  rw [← mul_smul, euclideanPseudoscalar_mul_self, smul_assoc, one_smul] at h2
  exact (smul_eq_zero.1 h2).resolve_left (pow_ne_zero _ (by norm_num))

@[simp]
theorem complexifyRe_complexPseudoscalarMul (f : ComplexCliffordPolynomial n) :
    complexifyRe (complexPseudoscalarMul n f) = euclideanPseudoscalar n • complexifyRe f :=
  complexifyRe_baseChange _ f

@[simp]
theorem complexifyIm_complexPseudoscalarMul (f : ComplexCliffordPolynomial n) :
    complexifyIm (complexPseudoscalarMul n f) = euclideanPseudoscalar n • complexifyIm f :=
  complexifyIm_baseChange _ f

/-- Left multiplication by `e_N` is injective on `ℂ_n`-valued polynomials. -/
theorem eq_zero_of_complexPseudoscalarMul_eq_zero {f : ComplexCliffordPolynomial n}
    (h : complexPseudoscalarMul n f = 0) : f = 0 := by
  refine eq_zero_of_complexifyRe_of_complexifyIm
    (eq_zero_of_euclideanPseudoscalar_smul_eq_zero ?_)
    (eq_zero_of_euclideanPseudoscalar_smul_eq_zero ?_)
  · rw [← complexifyRe_complexPseudoscalarMul, h, map_zero]
  · rw [← complexifyIm_complexPseudoscalarMul, h, map_zero]

/-- For `n` even, `e_N` anticommutes with the complexified `L(eᵢ)`. -/
theorem complexPseudoscalarMul_pinGen_of_even (hn : Even n) (i : Fin n)
    (f : ComplexCliffordPolynomial n) :
    complexPseudoscalarMul n ((pinActionLinear (pinGen i)).baseChange ℂ f) =
      -(pinActionLinear (pinGen i)).baseChange ℂ (complexPseudoscalarMul n f) := by
  refine complexify_ext ?_ ?_ <;>
    simp only [complexifyRe_complexPseudoscalarMul, complexifyIm_complexPseudoscalarMul,
      complexifyRe_baseChange, complexifyIm_baseChange, map_neg,
      pinActionLinear_gen_pseudoscalar_of_even hn, neg_neg]

/-- For `n` odd, `e_N` is central, so left and right multiplication by it agree. -/
theorem euclideanPseudoscalar_smul_eq_polynomialRightMul (hn : Odd n) (f : CliffordPolynomial n) :
    euclideanPseudoscalar n • f = polynomialRightMul (euclideanPseudoscalar n) f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
    rw [TensorProduct.smul_tmul', smul_eq_mul,
      ← (Subalgebra.mem_center_iff.1 (euclideanPseudoscalar_mem_center hn) b)]
    rfl
  | add f g hf hg => rw [smul_add, hf, hg, map_add]

/-- For `n` odd, `e_N f = f (1 ⊗ e_N)` on `ℂ_n`-valued polynomials. -/
theorem complexPseudoscalarMul_eq_complexRightMul (hn : Odd n) (f : ComplexCliffordPolynomial n) :
    complexPseudoscalarMul n f = complexRightMul n ((1 : ℂ) ⊗ₜ[ℝ] euclideanPseudoscalar n) f := by
  rw [complexRightMul_one_tmul]
  refine complexify_ext ?_ ?_
  · rw [complexifyRe_complexPseudoscalarMul, complexifyRe_baseChange,
      euclideanPseudoscalar_smul_eq_polynomialRightMul hn]
  · rw [complexifyIm_complexPseudoscalarMul, complexifyIm_baseChange,
      euclideanPseudoscalar_smul_eq_polynomialRightMul hn]

/-- For `n` odd, `1 ⊗ e_N` is central in `ℂ_n`. -/
theorem commute_one_tmul_euclideanPseudoscalar (hn : Odd n)
    (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) :
    Commute ((1 : ℂ) ⊗ₜ[ℝ] euclideanPseudoscalar n) x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    change (1 ⊗ₜ[ℝ] euclideanPseudoscalar n) * (z ⊗ₜ[ℝ] a) = (z ⊗ₜ[ℝ] a) * (1 ⊗ₜ[ℝ] _)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      (Subalgebra.mem_center_iff.1 (euclideanPseudoscalar_mem_center hn) a)]
  | add x y hx hy => exact hx.add_right hy

/-! ### Irreducibility of `M_k(S)` -/

/-- **[Bra10, p. 2]: the spinor-valued spherical monogenics `M_k(S)` form an irreducible
`Pin(n)`-module**, `n ≥ 3`: for an idempotent `I` with `I ℂ_n I = ℂ I` (a primitive idempotent,
`S = ℂ_n I`), a complex subspace of `M_k(S)` invariant under every `L(s) f(x) = s f(s̄ x s)`,
`s ∈ Pin(n)`, is `0` or `M_k(S)`. -/
theorem spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_three_le (hn : 3 ≤ n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, ∃ z : ℂ, I * c * I = z • I) {k : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial n)} (hV : V ≤ spinorMonogenicSubmodule I k)
    (hL : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V,
      (pinActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = spinorMonogenicSubmodule I k := by
  classical
  -- the right `ℂ_n`-span of `V`
  set W : Submodule ℂ (ComplexCliffordPolynomial n) :=
    ⨆ a : EuclideanCliffordAlgebra n, V.map ((polynomialRightMul a).baseChange ℂ) with hWdef
  have hRmem : ∀ a, ∀ v ∈ V, (polynomialRightMul a).baseChange ℂ v ∈ W := fun a v hv =>
    Submodule.mem_iSup_of_mem a (Submodule.mem_map_of_mem hv)
  have hWind : ∀ (p : ComplexCliffordPolynomial n → Prop), p 0 →
      (∀ x y, p x → p y → p (x + y)) →
      (∀ a, ∀ v ∈ V, p ((polynomialRightMul a).baseChange ℂ v)) → ∀ w ∈ W, p w := by
    intro p h0 hadd hgen w hw
    refine Submodule.iSup_induction _ (motive := p) hw (fun a x hx => ?_) h0 hadd
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.1 hx
    exact hgen a v hv
  have hR1 : ∀ v : ComplexCliffordPolynomial n,
      (polynomialRightMul (1 : EuclideanCliffordAlgebra n)).baseChange ℂ v = v := fun v => by
    refine complexify_ext ?_ ?_ <;>
      simp only [complexifyRe_baseChange, complexifyIm_baseChange, polynomialRightMul_one]
  have hVW : V ≤ W := fun v hv => hR1 v ▸ hRmem 1 v hv
  have hWP : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ w ∈ W,
      (pinActionLinear s).baseChange ℂ w ∈ W := fun s =>
    hWind _ (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy) fun a v hv => by
        have h := complexRightMul_pinActionLinear s ((1 : ℂ) ⊗ₜ[ℝ] a) v
        rw [complexRightMul_one_tmul, complexRightMul_one_tmul] at h
        rw [← h]
        exact hRmem a _ (hL s v hv)
  have hWR : ∀ b : EuclideanCliffordAlgebra n, ∀ w ∈ W,
      (polynomialRightMul b).baseChange ℂ w ∈ W := fun b =>
    hWind _ (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy) fun a v hv => by
        have h : (polynomialRightMul b).baseChange ℂ ((polynomialRightMul a).baseChange ℂ v) =
            (polynomialRightMul (a * b)).baseChange ℂ v := by
          refine complexify_ext ?_ ?_ <;>
            simp only [complexifyRe_baseChange, complexifyIm_baseChange, polynomialRightMul_mul]
        rw [h]
        exact hRmem _ v hv
  have hWS : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ w ∈ W,
      (spinActionLinear s).baseChange ℂ w ∈ W := fun s w hw => by
    rw [← pinActionLinear_toPin]; exact hWP _ w hw
  -- `W I ⊆ V`, by primitivity
  have hspin : ∀ v ∈ V, complexRightMul n I v = v := fun v hv =>
    mem_spinorPolynomialSubmodule.1 (hV hv).2
  have hcorner : ∀ w ∈ W, complexRightMul n I w ∈ V :=
    hWind _ (by rw [map_zero]; exact zero_mem _) (fun x y hx hy => by
      rw [map_add]; exact add_mem hx hy) fun a v hv => by
        obtain ⟨z, hz⟩ := hprim ((1 : ℂ) ⊗ₜ[ℝ] a)
        have key : complexRightMul n ((1 : ℂ) ⊗ₜ[ℝ] a * I) v = z • v := by
          conv_lhs => rw [← hspin v hv]
          rw [← complexRightMul_mul, ← mul_assoc, hz, complexRightMul_smul, hspin v hv]
        rw [← complexRightMul_one_tmul, ← complexRightMul_mul, key]
        exact V.smul_mem z hv
  obtain ⟨α, β, hαβ⟩ := exists_eq_of_spin_invariant_complex hn (k := k) hWS hWR
  -- the two conclusions
  have htop : (∀ v ∈ spinorMonogenicSubmodule I k, v ∈ W) →
      V = spinorMonogenicSubmodule I k := fun h => le_antisymm hV fun v hv => by
    have := hcorner v (h v hv)
    rwa [mem_spinorPolynomialSubmodule.1 hv.2] at this
  have hbot : (∀ v ∈ V, v = 0) → V = ⊥ := fun h => (Submodule.eq_bot_iff V).2 h
  have hVM : ∀ v ∈ V, v ∈ complexMonogenicSubmodule n k := fun v hv => (hV hv).1
  rcases Nat.even_or_odd n with he | ho
  · -- `n` even: `β = 0`
    by_cases hβ : β = 0
    · subst hβ
      by_cases hα : α = 1
      · subst hα
        exact Or.inr (htop fun v hv => (hαβ v hv.1).2 (by rw [zero_smul, add_zero, one_smul]))
      · refine Or.inl (hbot fun v hv => ?_)
        have h := (hαβ v (hVM v hv)).1 (hVW hv)
        rw [zero_smul, add_zero] at h
        have h' : (α - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
        exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hα)
    · refine Or.inl (hbot fun f hf => ?_)
      set e : pinGroup (euclideanQuadraticForm n) := pinGen ⟨0, by omega⟩
      set Lc := (pinActionLinear e).baseChange ℂ
      have hfW := hVW hf
      have hfM := hVM f hf
      have h1 := (hαβ f hfM).1 hfW
      have h2 := (hαβ _ (pinActionLinear_baseChange_mem_complexMonogenicSubmodule e hfM)).1
        (hWP e f hfW)
      rw [complexPseudoscalarMul_pinGen_of_even he, smul_neg, ← map_smul, ← map_smul,
        ← map_neg, ← map_add] at h2
      have h3 := congrArg ((pinActionLinear e⁻¹).baseChange ℂ) h2
      rw [pinActionLinear_baseChange_inv_apply, pinActionLinear_baseChange_inv_apply] at h3
      have h4 : (2 * β) • complexPseudoscalarMul n f = 0 := by
        have : α • f + β • complexPseudoscalarMul n f -
            (α • f + -(β • complexPseudoscalarMul n f)) = 0 := by rw [h1, h3, sub_self]
        rw [← this]
        module
      rcases smul_eq_zero.1 h4 with h | h
      · exact absurd ((mul_eq_zero.1 h).resolve_left two_ne_zero) hβ
      · exact eq_zero_of_complexPseudoscalarMul_eq_zero h
  · -- `n` odd: `α + β e_N` acts on `M_k(S)` as a scalar
    set c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n :=
      α • (1 : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n) + β • ((1 : ℂ) ⊗ₜ[ℝ] euclideanPseudoscalar n)
    obtain ⟨z, hz⟩ := hprim c
    have hcI : I * c = z • I := by
      have hcomm : c * I = I * c := by
        simp only [c, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
          (commute_one_tmul_euclideanPseudoscalar ho I).eq]
      rw [← hz, mul_assoc, hcomm, ← mul_assoc, hI]
    have hscalar : ∀ v ∈ spinorMonogenicSubmodule I k,
        α • v + β • complexPseudoscalarMul n v = z • v := fun v hv => by
      have hvI := mem_spinorPolynomialSubmodule.1 hv.2
      have hc : α • v + β • complexPseudoscalarMul n v = complexRightMul n c v := by
        rw [complexPseudoscalarMul_eq_complexRightMul ho, map_add, LinearMap.add_apply,
          complexRightMul_smul, complexRightMul_smul, complexRightMul_one]
      rw [hc]
      conv_lhs => rw [← hvI]
      rw [← complexRightMul_mul, hcI, complexRightMul_smul, hvI]
    by_cases hz1 : z = 1
    · subst hz1
      exact Or.inr (htop fun v hv => (hαβ v hv.1).2 (by rw [hscalar v hv, one_smul]))
    · refine Or.inl (hbot fun v hv => ?_)
      have h := (hαβ v (hVM v hv)).1 (hVW hv)
      rw [hscalar v (hV hv)] at h
      have h' : (z - 1) • v = 0 := by rw [sub_smul, h, one_smul, sub_self]
      exact (smul_eq_zero.1 h').resolve_left (sub_ne_zero.2 hz1)

/-- **[Bra10, p. 2]: `M_k(S)` is an irreducible `Pin(n)`-module for every `n ≥ 1`**, `I` an
idempotent with `I ℂ_n I = ℂ I`: `spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_three_le` for
`n ≥ 3`, `spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_le_two` for `n = 1, 2`. -/
theorem spinorMonogenic_eq_bot_or_eq_of_pin_invariant (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, ∃ z : ℂ, I * c * I = z • I) {k : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial n)} (hV : V ≤ spinorMonogenicSubmodule I k)
    (hL : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V,
      (pinActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = spinorMonogenicSubmodule I k := by
  by_cases h3 : 3 ≤ n
  · exact spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_three_le h3 hI hprim hV hL
  · exact spinorMonogenic_eq_bot_or_eq_of_pin_invariant_of_le_two hn (by omega) hprim hV hL

/-- **[Bra10, p. 2]: each piece `X^p M_k(S)` of the spinor Fischer decomposition is an
irreducible `Pin(n)`-module**, `n ≥ 1`, `I` a primitive idempotent: a complex subspace of
`X^p M_k(S)` invariant under every `L(s)`, `s ∈ Pin(n)`, is `0` or `X^p M_k(S)`.  The pieces of
`spinorFischer_internal_directSum` are `X^s M_{d−s}(S)`. -/
theorem spinorPositionMonogenic_eq_bot_or_eq_of_pin_invariant (hn : 0 < n)
    {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n} (hI : I * I = I)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, ∃ z : ℂ, I * c * I = z • I) {k p : ℕ}
    {V : Submodule ℂ (ComplexCliffordPolynomial n)}
    (hV : V ≤ (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower n p))
    (hL : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V,
      (pinActionLinear s).baseChange ℂ f ∈ V) :
    V = ⊥ ∨ V = (spinorMonogenicSubmodule I k).map (complexPolynomialPositionPower n p) := by
  set V' := spinorMonogenicSubmodule I k ⊓ V.comap (complexPolynomialPositionPower n p)
  have hV'L : ∀ s : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V',
      (pinActionLinear s).baseChange ℂ f ∈ V' := fun s f hf =>
    ⟨pinActionLinear_baseChange_mem_spinorMonogenicSubmodule s hf.1, by
      change complexPolynomialPositionPower n p _ ∈ V
      rw [pinActionLinear_baseChange_complexPolynomialPositionPower]
      exact hL s _ hf.2⟩
  rcases spinorMonogenic_eq_bot_or_eq_of_pin_invariant hn hI hprim inf_le_left hV'L with h | h
  · refine Or.inl ((Submodule.eq_bot_iff V).2 fun v hv => ?_)
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 (hV hv)
    have hfV' : f ∈ V' := ⟨hf, hv⟩
    rw [(Submodule.eq_bot_iff _).1 h f hfV', map_zero]
  · refine Or.inr (le_antisymm hV fun v hv => ?_)
    obtain ⟨f, hf, rfl⟩ := Submodule.mem_map.1 hv
    exact (h.ge hf).2

/-! ### Primitive idempotents and the conclusion -/

/-- **`ℂ_n` has a primitive idempotent** for every `n`: a nonzero `I = I²` with `I ℂ_n I = ℂ I`,
the preimage of the matrix unit `E₀₀` under `ℂ_{2m} ≅ ℂ(2^m)` (`complexCliffordEquiv`), resp. of
`(E₀₀, 0)` under `ℂ_{2m+1} ≅ ℂ(2^m) × ℂ(2^m)` (`complexCliffordOddEquiv`). -/
theorem exists_primitive_idempotent (n : ℕ) :
    ∃ I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, I * I = I ∧ I ≠ 0 ∧
      ∀ c, ∃ z : ℂ, I * c * I = z • I := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · set e := complexCliffordEquiv m
    set i₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
    set E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ := Matrix.single i₀ i₀ 1
    refine ⟨e.symm E, ?_, fun h => ?_, fun c => ⟨e c i₀ i₀, e.injective ?_⟩⟩
    · rw [← map_mul, Matrix.single_mul_single_same, mul_one]
    · have h1 := congrFun (congrFun (congrArg e h) i₀) i₀
      simp [E] at h1
    · rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, map_smul, AlgEquiv.apply_symm_apply,
        Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul, mul_one]
  · set e := complexCliffordOddEquiv m
    set i₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
    set E : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ × Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ :=
      (Matrix.single i₀ i₀ 1, 0)
    refine ⟨e.symm E, ?_, fun h => ?_, fun c => ⟨(e c).1 i₀ i₀, e.injective ?_⟩⟩
    · rw [← map_mul]
      congr 1
      exact Prod.ext (by simp [E]) (by simp [E])
    · have h1 := congrFun (congrFun (congrArg (fun x => (e x).1) h) i₀) i₀
      simp [E] at h1
    · rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, map_smul, AlgEquiv.apply_symm_apply]
      refine Prod.ext ?_ ?_
      · change Matrix.single i₀ i₀ 1 * (e c).1 * Matrix.single i₀ i₀ 1 =
          (e c).1 i₀ i₀ • Matrix.single i₀ i₀ (1 : ℂ)
        rw [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul,
          mul_one]
      · change (0 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ) * (e c).2 * 0 = (e c).1 i₀ i₀ • 0
        rw [mul_zero, smul_zero]

/-- **[Bra10, (2)] with its representation-theoretic reading**, `n ≥ 1`: for a primitive
idempotent `I` of `ℂ_n` (which exists, `exists_primitive_idempotent`) and spinor space
`S = ℂ_n I`, the degree-`d` spinor-valued polynomials are the internal direct sum of the pieces
`X^s M_{d−s}(S)`, each an irreducible `Pin(n)`-module, nonzero exactly when `n ≥ 2` or `s = d`
(for `n = 1` only the constants `X^d M_0(S)` survive). -/
theorem spinorFischer_irreducible_pieces (hn : 0 < n) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n}
    (hI : I * I = I) (hI0 : I ≠ 0)
    (hprim : ∀ c : ℂ ⊗[ℝ] EuclideanCliffordAlgebra n, ∃ z : ℂ, I * c * I = z • I) (d : ℕ) :
    (iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d) ∧
    ∀ s : Fin (d + 1), (spinorPositionMonogenicPiece I d s ≠ ⊥ ↔ 2 ≤ n ∨ (s : ℕ) = d) ∧
      ∀ V : Submodule ℂ (ComplexCliffordPolynomial n), V ≤ spinorPositionMonogenicPiece I d s →
        (∀ g : pinGroup (euclideanQuadraticForm n), ∀ f ∈ V,
          (pinActionLinear g).baseChange ℂ f ∈ V) →
        V = ⊥ ∨ V = spinorPositionMonogenicPiece I d s :=
  ⟨spinorFischer_internal_directSum hn hI d, fun s =>
    ⟨(spinorMonogenicPositionPower_ne_bot_iff hn hI hI0 _ _).trans
        (or_congr_right ⟨fun h => by have := s.2; omega, fun h => by omega⟩),
      fun _ hV hL => spinorPositionMonogenic_eq_bot_or_eq_of_pin_invariant hn hI hprim hV hL⟩⟩

end CliffordAnalysis
