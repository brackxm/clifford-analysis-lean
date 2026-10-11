/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Spherical.MonogenicIrreducibility
import CliffordAnalysis.Euclidean.Ideals

/-!
# Invariant right submodules of `M_k`: `n ≡ 0 (mod 4)`, scalar parts, degree `0`

`Spherical/MonogenicIrreducibility.lean` proves that a `Spin(n)`-invariant right
`Cl_{0,n}`-submodule `V ⊆ M_k` containing `Ψ h = ((k + n − 2) − Γ) h` for one nonzero real
harmonic `h` is all of `M_k`, and that for `n ≡ 3 (mod 4)` the central idempotents `(1 ± e_N)/2`
split `M_k`.  [BDS10, §4] states, without proof, that the spinor-valued `M_k(ℝ^m; S)` are
irreducible under `L(s) P(X) = s P(ŝ⁻¹ X s)`, `s ∈ Pin(m)`.  This file proves:

* `exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_zero` — **for `n ≡ 0 (mod 4)` the
  `Spin(n)`-invariant right submodules do not reduce to `0` and `M_k` either**: `e_N² = 1`,
  `p± = (1 ± e_N)/2` commute with the even subalgebra, hence with `Spin(n)`
  (`euclideanPseudoscalar_evenIdempotents`, [DSS92, I.1.9.1 (2)₂, p. 68]), and left
  multiplication by `p₊` maps `M_k` into itself (`D(p₊ f) = p₋ D f`,
  `half_one_add_smul_euclideanPseudoscalar_smul_mem`), commuting with `L(s)` and with right
  multiplication; so `p₊ M_k = {f ∈ M_k : p₋ f = 0}` is a nonzero proper invariant right
  submodule.  With `Spherical/MonogenicIrreducibility.lean`, "every nonzero invariant right
  submodule is `M_k`" can hold at most for `n ≡ 1, 2 (mod 4)`.  A vector `ω ∈ Pin(n)` has
  `ω p₊ = p₋ ω`, so the splitting is not invariant under the source's `Pin(m)`.
* `exists_mem_cliffordPolynomialCoordinate_empty_eq` — **the scalar parts of a nonzero invariant
  right submodule fill `H_k`**, `n ≥ 3`: every real harmonic `h` of degree `k` is `[f]₀` for some
  `f ∈ V`, since `[L(s) f s̄]₀ = [f]₀ ∘ A_s` (the scalar part is a trace) and `[f ē_T]₀ = f_T`.
* `exists_eq_smul_of_specialOrthogonal_commute` — **Schur's lemma for `H_k`, of real type**,
  `n ≥ 3`: a linear map of `H_k` commuting with `SO(n)` is a real multiple of the identity; the
  zonal harmonic `Z_ω`, mapped to a multiple of itself, gives the eigenvalue, and the eigenspace
  is all of `H_k` by `eq_top_of_specialOrthogonal_invariant`.
* `eq_bot_or_eq_homogeneousMonogenicRightSubmodule_zero_of_mod_four_eq_one`,
  `homogeneousMonogenicRightSubmodule_zero_cases_of_mod_four_eq_three` — **degree `0`, odd `n`**:
  the invariant right submodules of `M₀ = Cl_{0,n}` (the constants) are `0` and `M₀` for
  `n ≡ 1 (mod 4)`, and `0`, `M₀`, `M₀ (1 ± e_N)/2` for `n ≡ 3 (mod 4)`.  The constants of `V`
  form a right ideal stable under left multiplication by `Spin(n)`, hence by the even subalgebra,
  spanned by the `eᵢ eⱼ ∈ Spin(n)` (`mul_mem_of_mem_even`), and by the central odd `e_N`: a
  two-sided ideal (`constantIdeal`), classified in `Euclidean/Ideals.lean` [DSS92, I.1.9.2,
  p. 68].  For `n ≡ 1 (mod 4)` this is the `k = 0` case of "a nonzero `V` contains some `Ψ h`".

## What is not here

The step from a nonzero invariant right submodule `V` to some `Ψ h ∈ V`: the scalar parts of `V`
are all of `H_k`, but an `f ∈ V` with `[f]₀ = h` need not be `Ψ h / (k + n − 2)`.  What is
missing is the commutant, that every `Spin`-equivariant map `H_k → M_k`,
`T(h(s̄ · s)) = s T(h)(s̄ · s) s̄`, is `h ↦ Ψ h (a + b e_N)`; Schur's lemma pins down its
scalar and `e_N` coordinates (`Spherical/MonogenicEquivariant.lean`), not the others.  Hence, for `k ≥ 1`, irreducibility for
`n ≡ 1, 2 (mod 4)` and the irreducibility of the pieces `p± M_k` for `n ≡ 0, 3 (mod 4)` are open
here, and for `k = 0` the even `n`; so are the spinor-valued `M_k(S)`, the reflections of
`Pin(n)`, and `n ≤ 2` (outside `k = 0`).

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## Left multiplication by `(1 ± e_N)/2` for even `n` -/

/-- **Left multiplication through the Dirac operator**: if `eᵢ a = b eᵢ` for every generator, then
`D(a f) = b D f`. -/
theorem polynomialDirac_smul_of_gen_mul {a b : EuclideanCliffordAlgebra n}
    (h : ∀ i : Fin n, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * a =
      b * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
    (f : CliffordPolynomial n) : polynomialDirac (a • f) = b • polynomialDirac f := by
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_smul, h i, mul_smul]

/-- For even `n`, `eᵢ (1 + ε e_N)/2 = (1 − ε e_N)/2 eᵢ`, since `eᵢ` anticommutes with `e_N`. -/
theorem gen_mul_half_one_add_smul_euclideanPseudoscalar (hn : Even n) (ε : ℝ) (i : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        ((1 / 2 : ℝ) • (1 + ε • euclideanPseudoscalar n)) =
      ((1 / 2 : ℝ) • (1 + (-ε) • euclideanPseudoscalar n)) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  have h := ι_mul_euclideanPseudoscalar_of_even hn (standardBasisVector i)
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, h]
  module

/-- `L(s)` commutes with left multiplication by an `a` commuting with `s`. -/
theorem spinActionLinear_smul_of_commute (s : spinGroup (euclideanQuadraticForm n))
    {a : EuclideanCliffordAlgebra n} (ha : Commute (s : EuclideanCliffordAlgebra n) a)
    (f : CliffordPolynomial n) :
    spinActionLinear s (a • f) = a • spinActionLinear s f := by
  rw [spinActionLinear_apply, spinActionLinear_apply, map_smul, smul_smul, ha.eq, mul_smul]

/-- For even `n`, every `s ∈ Spin(n)` commutes with `(1 + ε e_N)/2`. -/
theorem commute_spinGroup_half_one_add_smul_euclideanPseudoscalar (hn : Even n)
    (s : spinGroup (euclideanQuadraticForm n)) (ε : ℝ) :
    Commute (s : EuclideanCliffordAlgebra n) ((1 / 2 : ℝ) • (1 + ε • euclideanPseudoscalar n)) :=
  ((Commute.one_right _).add_right
    ((commute_euclideanPseudoscalar_of_mem_even hn (spinGroup.mem_even s.2)).symm.smul_right
      ε)).smul_right _

/-- For even `n`, left multiplication by `(1 + ε e_N)/2` maps `M_k` into itself:
`D((1 + ε e_N)/2 · f) = (1 − ε e_N)/2 · D f`. -/
theorem half_one_add_smul_euclideanPseudoscalar_smul_mem (hn : Even n) (ε : ℝ) {k : ℕ}
    {f : CliffordPolynomial n} (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    ((1 / 2 : ℝ) • (1 + ε • euclideanPseudoscalar n)) • f ∈
      homogeneousMonogenicSubmodule n k := by
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule f).1 hf
  refine (mem_homogeneousMonogenicSubmodule _).2
    ⟨(homogeneousCliffordSubmodule n k).smul_mem _ hhom, ?_⟩
  unfold PolynomialMonogenic at hmono ⊢
  rw [polynomialDirac_smul_of_gen_mul
    (gen_mul_half_one_add_smul_euclideanPseudoscalar hn ε) f, hmono, smul_zero]

/-- Restriction to the sphere intertwines left multiplication by a constant. -/
theorem sphereRestrict_smul_clifford (a : EuclideanCliffordAlgebra n) (P : CliffordPolynomial n)
    (u : unitSphere n) : sphereRestrict n (a • P) u = a * sphereRestrict n P u := by
  rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_clifford_smul,
    Pi.smul_apply, smul_eq_mul]

/-- **For `n ≡ 0 (mod 4)`, `M_k` is reducible as a `Spin(n)`-invariant right `Cl_{0,n}`-module.**
There `e_N² = 1` and `p± = (1 ± e_N)/2` are idempotents commuting with the even subalgebra
(`euclideanPseudoscalar_evenIdempotents`, [DSS92, I.1.9.1 (2)₂, p. 68]), so they commute with
`Spin(n)`; they are not central in `Cl_{0,n}`, but left multiplication by them maps `M_k` into
itself, `D(p₊ f) = p₋ D f`, and commutes with `L(s)` and with right multiplication.  Hence
`{f ∈ M_k : p₋ f = 0} = p₊ M_k` is an invariant right submodule, nonzero and not all of `M_k`:
the left counterpart of `exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_three`.  The
`Pin(m)` of [BDS10, §4] does not preserve it: a vector `ω` has `ω p₊ = p₋ ω`. -/
theorem exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_zero (hn : n % 4 = 0)
    (hn0 : n ≠ 0) (k : ℕ) :
    ∃ V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n),
      V ≤ homogeneousMonogenicRightSubmodule n k ∧
      (∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) ∧
      V ≠ ⊥ ∧ V ≠ homogeneousMonogenicRightSubmodule n k := by
  have hn3 : 3 ≤ n := by omega
  have hnpos : 0 < n := by omega
  have he : Even n := ⟨2 * (n / 4), by omega⟩
  have h2 := euclideanPseudoscalar_mul_self_of_mod_four_eq_zero hn
  set p : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 + (1 : ℝ) • euclideanPseudoscalar n)
    with hp
  set q : EuclideanCliffordAlgebra n := (1 / 2 : ℝ) • (1 + (-1 : ℝ) • euclideanPseudoscalar n)
    with hq
  have hqp : q * p = 0 := by
    simp only [hp, hq, smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h2]
    module
  have hp0 : p ≠ 0 := half_one_add_smul_euclideanPseudoscalar_ne_zero hnpos 1
  have hq0 : q ≠ 0 := half_one_add_smul_euclideanPseudoscalar_ne_zero hnpos (-1)
  let V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) :=
    { carrier := {f | f ∈ homogeneousMonogenicSubmodule n k ∧ q • f = 0}
      add_mem' := fun hf hg => ⟨Submodule.add_mem _ hf.1 hg.1, by rw [smul_add, hf.2, hg.2,
        add_zero]⟩
      zero_mem' := ⟨Submodule.zero_mem _, smul_zero _⟩
      smul_mem' := fun a f hf => ⟨(homogeneousMonogenicRightSubmodule n k).smul_mem a hf.1, by
        change q • polynomialRightMul a.unop f = 0
        rw [← polynomialRightMul_smul, hf.2, map_zero]⟩ }
  have hη : (EuclideanSpace.single (⟨0, hnpos⟩ : Fin n) (1 : ℝ)) ∈ unitSphere n :=
    mem_unitSphere_iff.2 (by simp)
  set η : unitSphere n := ⟨_, hη⟩
  obtain ⟨M, hM, hMK⟩ := exists_sphericalMonogenicKernel_eq hnpos k η
  set c : ℝ := (Module.finrank ℝ (homogeneousMonogenicSubmodule n k) : ℝ) /
    (2 ^ n * (sphereMeasure n).real Set.univ) with hcdef
  have hc : c ≠ 0 := fun hc0 => sphericalMonogenicKernel_self_ne_zero hn3 k η (by
    rw [sphericalMonogenicKernel_self hn3, ← hcdef, hc0, zero_smul])
  have hLx : ∀ x : EuclideanCliffordAlgebra n, x ≠ 0 → x • M ≠ 0 :=
    fun x hx h0 => by
      have h := congrFun (congrArg (sphereRestrict n) h0) η
      rw [sphereRestrict_smul_clifford, ← hMK, sphericalMonogenicKernel_self hn3, ← hcdef,
        map_zero, Pi.zero_apply, mul_smul_comm, mul_one] at h
      exact hx ((smul_eq_zero.1 h).resolve_left hc)
  refine ⟨V, fun f hf => hf.1, fun s f hf =>
    ⟨spinActionLinear_mem_homogeneousMonogenicSubmodule s hf.1, by
      rw [← spinActionLinear_smul_of_commute s
        (commute_spinGroup_half_one_add_smul_euclideanPseudoscalar he s (-1)), hf.2,
        map_zero]⟩, ?_, ?_⟩
  · intro hbot
    have hmem : p • M ∈ V :=
      ⟨half_one_add_smul_euclideanPseudoscalar_smul_mem he 1 hM, by rw [smul_smul, hqp, zero_smul]⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hLx p hp0 hmem
  · intro htop
    have hmem : M ∈ V := by
      rw [htop]
      exact hM
    exact hLx q hq0 hmem.2

/-! ## The scalar parts of an invariant right submodule fill `H_k` -/

/-- The `e_∅`-coordinate of a coefficient is its scalar part. -/
theorem euclideanCliffordCoordinateEquiv_empty (a : EuclideanCliffordAlgebra n) :
    euclideanCliffordCoordinateEquiv n a ∅ = cliffordScalarCoord n a :=
  rfl

/-- **The scalar coordinate of `L(s) f s̄` is the rotated scalar coordinate of `f`**:
`[s f(s̄ x s) s̄]₀ = [f(s̄ x s)]₀`, the scalar part being a trace
(`cliffordScalarCoord_mul_comm`). -/
theorem cliffordPolynomialCoordinate_spinConj_empty (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    cliffordPolynomialCoordinate n
        (polynomialRightMul (star (s : EuclideanCliffordAlgebra n)) (spinActionLinear s f)) ∅ =
      scalarOrthogonalAction (spinOrthogonal s)⁻¹ (cliffordPolynomialCoordinate n f ∅) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
    rw [spinActionLinear_apply]
    change cliffordPolynomialCoordinate n (polynomialRightMul _
      ((s : EuclideanCliffordAlgebra n) • cliffordLinearSubst _ (CliffordPolynomial.tmul b p))) ∅ =
        _
    rw [cliffordLinearSubst_tmul]
    change cliffordPolynomialCoordinate n (polynomialRightMul _
      ((s : EuclideanCliffordAlgebra n) • (b ⊗ₜ[ℝ] _))) ∅ = _
    rw [TensorProduct.smul_tmul', smul_eq_mul]
    change cliffordPolynomialCoordinate n (polynomialRightMul _
      (CliffordPolynomial.tmul ((s : EuclideanCliffordAlgebra n) * b) _)) ∅ = _
    rw [polynomialRightMul_tmul]
    change cliffordPolynomialCoordinate n (_ ⊗ₜ[ℝ] _) ∅ =
      scalarOrthogonalAction _ (cliffordPolynomialCoordinate n (b ⊗ₜ[ℝ] p) ∅)
    rw [cliffordPolynomialCoordinate_tmul, cliffordPolynomialCoordinate_tmul, map_smul,
      euclideanCliffordCoordinateEquiv_empty, euclideanCliffordCoordinateEquiv_empty,
      cliffordScalarCoord_mul_comm, ← mul_assoc, spinGroup.coe_star_mul_self,
      one_mul, scalarOrthogonalAction_apply, inv_inv, orthogonalMatrix_spinOrthogonal]
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]

/-- The scalar coordinate of `f ē_T` is the `e_T`-coordinate of `f`. -/
theorem cliffordPolynomialCoordinate_polynomialRightMul_cliffordConj_empty
    (T : Finset (Fin n)) (f : CliffordPolynomial n) :
    cliffordPolynomialCoordinate n
        (polynomialRightMul (cliffordConj (euclideanCliffordMonomial n T)) f) ∅ =
      cliffordPolynomialCoordinate n f T := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
    change cliffordPolynomialCoordinate n (polynomialRightMul _ (CliffordPolynomial.tmul b p)) ∅ =
      _
    rw [polynomialRightMul_tmul]
    change cliffordPolynomialCoordinate n (_ ⊗ₜ[ℝ] _) ∅ =
      cliffordPolynomialCoordinate n (b ⊗ₜ[ℝ] p) T
    rw [cliffordPolynomialCoordinate_tmul, cliffordPolynomialCoordinate_tmul,
      euclideanCliffordCoordinateEquiv_empty, cliffordScalarCoord_mul_comm,
      euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord]
  | add f g hf hg => simp only [map_add, Pi.add_apply, hf, hg]

/-- **The scalar parts of a nonzero invariant right submodule of `M_k` are all of `H_k`**,
`n ≥ 3`: if `V ⊆ M_k` is a nonzero right `Cl_{0,n}`-submodule invariant under every `L(s)`,
`s ∈ Spin(n)` [DSS92, II.1.11.1, p. 208], every real harmonic `h` of degree `k` is the scalar
part `[f]₀` of some `f ∈ V`.  The scalar parts form a subspace of `H_k` invariant under `SO(n)`,
since `[L(s) f s̄]₀ = [f]₀ ∘ A_s` (`cliffordPolynomialCoordinate_spinConj_empty`) and
`L(s) f s̄ ∈ V`, and nonzero, since `[f ē_T]₀ = f_T` (the coordinates of a nonzero `f`); so it is
`H_k` (`eq_top_of_specialOrthogonal_invariant`). -/
theorem exists_mem_cliffordPolynomialCoordinate_empty_eq (hn : 3 ≤ n) {k : ℕ}
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n k)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V)
    (hV0 : V ≠ ⊥) {h : MvPolynomial (Fin n) ℝ} (hh : h ∈ scalarHarmonicSubmodule n k) :
    ∃ f ∈ V, cliffordPolynomialCoordinate n f ∅ = h := by
  have hn0 : 0 < n := by omega
  set c : CliffordPolynomial n →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
    (LinearMap.proj ∅).comp (cliffordPolynomialCoordinate n) with hc
  set Up : Submodule ℝ (MvPolynomial (Fin n) ℝ) := (rightSubmoduleRestrictReal V).map c
  have hUpH : Up ≤ scalarHarmonicSubmodule n k := by
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule f).1 (hVM hf)
    exact (mem_scalarHarmonicSubmodule _).2 ⟨isHomogeneous_cliffordPolynomialCoordinate hMh ∅,
      PolynomialHarmonic.scalarHarmonic_cliffordPolynomialCoordinate
        (PolynomialMonogenic.polynomialHarmonic f hMm) ∅⟩
  set U : Submodule ℝ (sphericalHarmonicLp n k) :=
    (Up.map (sphereRestrictLp n)).comap (sphericalHarmonicLp n k).subtype
  have hU : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f ∈ U, sphericalHarmonicOrthogonal k A f ∈ U := by
    intro A hA f hf
    obtain ⟨p, ⟨g, hg, rfl⟩, hpf⟩ := hf
    obtain ⟨s, hs⟩ := exists_spinOrthogonal_eq A⁻¹ (det_inv_orthogonal_eq_one hA)
    have hAs : A = (spinOrthogonal s)⁻¹ := by rw [hs, inv_inv]
    refine ⟨scalarOrthogonalAction A (c g),
      ⟨polynomialRightMul (star (s : EuclideanCliffordAlgebra n)) (spinActionLinear s g),
        V.smul_mem (MulOpposite.op (star (s : EuclideanCliffordAlgebra n))) (hL s g hg), ?_⟩, ?_⟩
    · rw [hAs]
      exact cliffordPolynomialCoordinate_spinConj_empty s g
    · change _ = sphereOrthogonalLp A (f : Lp ℝ 2 (sphereMeasure n))
      rw [show (f : Lp ℝ 2 (sphereMeasure n)) = sphereRestrictLp n (c g) from hpf.symm,
        sphereOrthogonalLp_sphereRestrictLp]
  have hU0 : U ≠ ⊥ := by
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
    obtain ⟨T, hT⟩ : ∃ T, cliffordPolynomialCoordinate n f T ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hf0 (cliffordPolynomialCoordinate_injective n (by rw [map_zero]; exact funext hall))
    set g := polynomialRightMul (cliffordConj (euclideanCliffordMonomial n T)) f
    have hgV : g ∈ V := V.smul_mem (MulOpposite.op _) hf
    have hcg : c g = cliffordPolynomialCoordinate n f T :=
      cliffordPolynomialCoordinate_polynomialRightMul_cliffordConj_empty T f
    have hgH : c g ∈ scalarHarmonicSubmodule n k := hUpH ⟨g, hgV, rfl⟩
    intro hbot
    have hmem : (⟨sphereRestrictLp n (c g), c g, hgH, rfl⟩ : sphericalHarmonicLp n k) ∈ U :=
      ⟨c g, ⟨g, hgV, rfl⟩, rfl⟩
    rw [hbot, Submodule.mem_bot] at hmem
    exact hT (hcg ▸ eq_of_sphereRestrictLp_eq hn0 hgH (Submodule.zero_mem _)
      (by rw [map_zero]; exact congrArg Subtype.val hmem))
  have hUtop := eq_top_of_specialOrthogonal_invariant hn U hU hU0
  have hmem : (⟨sphereRestrictLp n h, h, hh, rfl⟩ : sphericalHarmonicLp n k) ∈ U := by
    rw [hUtop]
    exact Submodule.mem_top
  obtain ⟨p, ⟨f, hf, rfl⟩, hpq⟩ := hmem
  exact ⟨f, hf, eq_of_sphereRestrictLp_eq hn0 (hUpH ⟨f, hf, rfl⟩) hh hpq⟩

/-! ## Schur's lemma for `H_k` under `SO(n)` -/

/-- The action of `O(n)` on `H_k` commutes with real scalars. -/
theorem sphericalHarmonicOrthogonal_smul (k : ℕ) (A : Matrix.orthogonalGroup (Fin n) ℝ) (t : ℝ)
    (f : sphericalHarmonicLp n k) :
    sphericalHarmonicOrthogonal k A (t • f) = t • sphericalHarmonicOrthogonal k A f :=
  Subtype.ext (map_smul (sphereOrthogonalLp A) t (f : Lp ℝ 2 (sphereMeasure n)))

/-- **Schur's lemma for the spherical harmonics, of real type**: for `n ≥ 3`, a linear map
`E : H_k → H_k` commuting with every rotation of determinant `1` is a real multiple of the
identity.  `E Z_ω` is invariant under the rotations fixing `ω`, hence a multiple `t Z_ω` of the
zonal harmonic (`eq_gegenbauerPolynomial_of_invariant`, through
`invariant_of_det_one_invariant`); then `ker (E − t)` is a nonzero `SO(n)`-invariant subspace,
all of `H_k` (`eq_top_of_specialOrthogonal_invariant`).  Irreducibility alone would allow a
commutant `ℂ` or `ℍ`; the zonal harmonic rules them out. -/
theorem exists_eq_smul_of_specialOrthogonal_commute (hn : 3 ≤ n) {k : ℕ}
    (E : sphericalHarmonicLp n k →ₗ[ℝ] sphericalHarmonicLp n k)
    (hE : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f, E (sphericalHarmonicOrthogonal k A f) = sphericalHarmonicOrthogonal k A (E f)) :
    ∃ t : ℝ, ∀ f, E f = t • f := by
  have hn0 : 0 < n := by omega
  have hω : (EuclideanSpace.single (⟨0, hn0⟩ : Fin n) (1 : ℝ)) ∈ unitSphere n :=
    mem_unitSphere_iff.2 (by simp)
  set ω : unitSphere n := ⟨_, hω⟩
  by_cases hZ0 : zonalHarmonic n k ω = 0
  · refine ⟨0, fun f => ?_⟩
    have hall : ∀ g : sphericalHarmonicLp n k, g = 0 := fun g =>
      eq_zero_of_sphericalHarmonicEval_eq_zero fun η => by
        have hη : ‖zonalHarmonic n k η‖ ^ 2 = 0 := by
          rw [← zonalKernel_self_eq_norm_sq, zonalKernel_self_eq k η ω,
            zonalKernel_self_eq_norm_sq, hZ0, norm_zero]
          norm_num
        rw [← inner_zonalHarmonic, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hη),
          inner_zero_left]
    rw [hall (E f), zero_smul]
  set P : ℝ → ℝ := fun t => (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval t /
    (gegenbauerPolynomial (((n : ℝ) - 2) / 2) k).eval 1
  have hP : ∀ Y ∈ sphericalHarmonicSubmodule n k,
      (∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
        orthogonalSphereHomeomorph A ω = ω → ∀ ζ, Y (orthogonalSphereHomeomorph A ζ) = Y ζ) →
      ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := fun Y hY hinv ζ => by
    rw [eq_gegenbauerPolynomial_of_invariant hn hY ω
      (invariant_of_det_one_invariant hn hinv) ζ]
  set Y : unitSphere n → ℝ := fun ζ => sphericalHarmonicEval n k ζ (E (zonalHarmonic n k ω))
  have hY : ∀ ζ, Y ζ = Y ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := by
    refine hP Y ?_ fun A hA hAω ζ => ?_
    · obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k (E (zonalHarmonic n k ω))
      exact ⟨p, hp, funext fun ζ => (hpY ζ).symm⟩
    · have hstab : orthogonalSphereHomeomorph A⁻¹ ω = ω := by
        conv_lhs => rw [← hAω]
        rw [← orthogonalSphereHomeomorph_mul, inv_mul_cancel, orthogonalSphereHomeomorph_one]
      have h1 : sphericalHarmonicOrthogonal k A⁻¹ (E (zonalHarmonic n k ω)) =
          E (zonalHarmonic n k ω) := by
        rw [← hE _ (det_inv_orthogonal_eq_one hA), sphericalHarmonicOrthogonal_zonalHarmonic,
          hstab]
      simp only [Y]
      conv_rhs => rw [← h1]
      rw [sphericalHarmonicEval_sphericalHarmonicOrthogonal, inv_inv]
  set Z : unitSphere n → ℝ := fun ζ => zonalKernel n k ω ζ
  have hZ : ∀ ζ, Z ζ = Z ω * P (inner ℝ (ζ : EuclideanSpace ℝ (Fin n)) ω) := by
    refine hP Z ?_ fun A _ hA ζ => ?_
    · obtain ⟨p, hp, hpY⟩ := exists_sphericalHarmonicEval_eq k (zonalHarmonic n k ω)
      exact ⟨p, hp, funext fun ζ => (hpY ζ).symm⟩
    · simp only [Z]
      conv_lhs => rw [← hA]
      exact zonalKernel_orthogonalSphereHomeomorph k A ω ζ
  have hZω : Z ω ≠ 0 := by
    simp only [Z]
    rw [zonalKernel_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 hZ0)
  set t : ℝ := Y ω / Z ω
  have hEZ : E (zonalHarmonic n k ω) = t • zonalHarmonic n k ω := by
    rw [← sub_eq_zero]
    refine eq_zero_of_sphericalHarmonicEval_eq_zero fun ζ => ?_
    rw [map_sub, map_smul, smul_eq_mul]
    change Y ζ - t * Z ζ = 0
    rw [hY ζ, hZ ζ]
    simp only [t]
    field_simp
    ring
  set K : Submodule ℝ (sphericalHarmonicLp n k) := LinearMap.ker (E - t • LinearMap.id)
  have hK : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ, (A : Matrix (Fin n) (Fin n) ℝ).det = 1 →
      ∀ f ∈ K, sphericalHarmonicOrthogonal k A f ∈ K := fun A hA f hf => by
    have hf' : E f = t • f := by
      have := LinearMap.mem_ker.1 hf
      rwa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hE A hA,
      hf', sphericalHarmonicOrthogonal_smul, sub_self]
  have hK0 : K ≠ ⊥ := fun hbot => by
    have hmem : zonalHarmonic n k ω ∈ K := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hEZ,
        sub_self]
    rw [hbot, Submodule.mem_bot] at hmem
    exact hZ0 hmem
  have hKtop := eq_top_of_specialOrthogonal_invariant hn K hK hK0
  refine ⟨t, fun f => ?_⟩
  have hf : f ∈ K := by
    rw [hKtop]
    exact Submodule.mem_top
  have := LinearMap.mem_ker.1 hf
  rwa [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at this

/-! ## Degree `0` and odd `n`: the invariant right ideals -/

/-- A homogeneous Clifford polynomial of degree `0` is a constant `a ⊗ 1`. -/
theorem exists_eq_ofClifford_of_mem_homogeneous_zero {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n 0) :
    ∃ a : EuclideanCliffordAlgebra n, f = CliffordPolynomial.ofClifford a := by
  have hC : ∀ T, cliffordPolynomialCoordinate n f T =
      MvPolynomial.C ((cliffordPolynomialCoordinate n f T).coeff 0) := fun T =>
    MvPolynomial.totalDegree_eq_zero_iff_eq_C.1
      (Nat.le_zero.1 (isHomogeneous_cliffordPolynomialCoordinate hf T).totalDegree_le)
  refine ⟨∑ T, (cliffordPolynomialCoordinate n f T).coeff 0 •
    euclideanCliffordBasis n T, ?_⟩
  conv_lhs => rw [← sum_tmul_cliffordPolynomialCoordinate f]
  rw [CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun T _ => ?_
  conv_lhs => rw [hC T]
  rw [MvPolynomial.C_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul']

/-- `a ↦ a ⊗ 1` is injective: evaluate at `0`. -/
theorem ofClifford_injective : Function.Injective (CliffordPolynomial.ofClifford (n := n)) :=
  fun a b h => by
    have := congrFun (congrArg (cliffordPolynomialRealize n) h) 0
    simpa [CliffordPolynomial.ofClifford, cliffordPolynomialRealize_tmul] using this

/-- `L(s)(a ⊗ 1) = (s a) ⊗ 1`. -/
theorem spinActionLinear_ofClifford (s : spinGroup (euclideanQuadraticForm n))
    (a : EuclideanCliffordAlgebra n) :
    spinActionLinear s (CliffordPolynomial.ofClifford a) =
      CliffordPolynomial.ofClifford ((s : EuclideanCliffordAlgebra n) * a) := by
  rw [spinActionLinear_apply, CliffordPolynomial.ofClifford, cliffordLinearSubst_tmul, map_one,
    CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, CliffordPolynomial.tmul,
    TensorProduct.smul_tmul', smul_eq_mul]

/-- `(a ⊗ 1) b = (a b) ⊗ 1`. -/
theorem polynomialRightMul_ofClifford (a b : EuclideanCliffordAlgebra n) :
    polynomialRightMul b (CliffordPolynomial.ofClifford a) =
      CliffordPolynomial.ofClifford (a * b) :=
  polynomialRightMul_tmul b a 1

/-- **A real subspace of `Cl_{0,n}` stable under left multiplication by `Spin(n)` is stable under
the even subalgebra**: `ι u ι v = ∑ᵢⱼ uᵢ vⱼ eᵢ eⱼ`, and `eᵢ eⱼ ∈ Spin(n)`. -/
theorem mul_mem_of_mem_even {I : Submodule ℝ (EuclideanCliffordAlgebra n)}
    (hS : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ a ∈ I,
      (s : EuclideanCliffordAlgebra n) * a ∈ I)
    {x : EuclideanCliffordAlgebra n} (hx : x ∈ CliffordAlgebra.evenOdd (euclideanQuadraticForm n) 0)
    {a : EuclideanCliffordAlgebra n} (ha : a ∈ I) : x * a ∈ I := by
  have hunit : ∀ i : Fin n, ∑ k, standardBasisVector i k ^ 2 = 1 := fun i => by
    rw [Fintype.sum_eq_single i fun k hk => by simp [standardBasisVector, hk]]
    simp [standardBasisVector]
  have hv : ∀ v : Fin n → ℝ, v = ∑ i, v i • standardBasisVector i := fun v => by
    funext j
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  induction x, hx using CliffordAlgebra.even_induction generalizing a with
  | algebraMap r =>
    rw [← Algebra.smul_def]
    exact I.smul_mem r ha
  | add x y _ _ hx hy => rw [add_mul]; exact I.add_mem (hx ha) (hy ha)
  | ι_mul_ι_mul u v x _ hx =>
    have hxa := hx ha
    rw [mul_assoc, hv u, hv v]
    simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, Finset.mul_sum,
      mul_smul_comm]
    refine Submodule.sum_mem _ fun j _ => I.smul_mem _ (Submodule.sum_mem _ fun i _ => ?_)
    refine I.smul_mem _ ?_
    have := hS ⟨_, ι_mul_ι_mem_spinGroup (hunit i) (hunit j)⟩ _ hxa
    simpa only [mul_assoc] using this

/-- **For odd `n`, a right ideal stable under left multiplication by `Spin(n)` is two-sided**:
`e_N` is central and odd, so `ι v = ±(ι v e_N) e_N` with `ι v e_N` even. -/
theorem mul_mem_of_spin_mul_mem_of_odd (hn : Odd n) {I : Submodule ℝ (EuclideanCliffordAlgebra n)}
    (hR : ∀ a ∈ I, ∀ b : EuclideanCliffordAlgebra n, a * b ∈ I)
    (hS : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ a ∈ I,
      (s : EuclideanCliffordAlgebra n) * a ∈ I)
    (x : EuclideanCliffordAlgebra n) {a : EuclideanCliffordAlgebra n} (ha : a ∈ I) :
    x * a ∈ I := by
  have hc : ∀ y, euclideanPseudoscalar n * y = y * euclideanPseudoscalar n := fun y =>
    (Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center hn) y).symm
  set c : ℝ := (-1 : ℝ) ^ (n * (n + 1) / 2)
  have hc2 : c * c = 1 := by
    simp only [c, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hsq := euclideanPseudoscalar_mul_self n
  induction x using CliffordAlgebra.induction generalizing a with
  | algebraMap r =>
    rw [← Algebra.smul_def]
    exact I.smul_mem r ha
  | ι v =>
    have hev : CliffordAlgebra.ι (euclideanQuadraticForm n) v * euclideanPseudoscalar n ∈
        CliffordAlgebra.evenOdd (euclideanQuadraticForm n) 0 := by
      have h := SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ v)
        (euclideanPseudoscalar_mem_evenOdd (n := n))
      have h0 : (1 : ZMod 2) + (n : ZMod 2) = 0 := by
        obtain ⟨m, rfl⟩ := hn
        push_cast
        rw [show (1 : ZMod 2) + (2 * m + 1) = 2 * (m + 1) by ring,
          show (2 : ZMod 2) = 0 from rfl, zero_mul]
      rwa [h0] at h
    have h1 : euclideanPseudoscalar n * a ∈ I := by
      rw [hc]
      exact hR a ha _
    have h2 := I.smul_mem c (mul_mem_of_mem_even hS hev h1)
    have h3 : c • (CliffordAlgebra.ι (euclideanQuadraticForm n) v * euclideanPseudoscalar n *
        (euclideanPseudoscalar n * a)) = CliffordAlgebra.ι (euclideanQuadraticForm n) v * a := by
      rw [mul_assoc, ← mul_assoc (euclideanPseudoscalar n), hsq, smul_mul_assoc, one_mul,
        mul_smul_comm, smul_smul, hc2, one_smul]
    rwa [h3] at h2
  | mul x y hx hy => rw [mul_assoc]; exact hx (hy ha)
  | add x y hx hy => rw [add_mul]; exact I.add_mem (hx ha) (hy ha)

/-- The constants `a` with `a ⊗ 1 ∈ V`, for a right submodule `V`: a real subspace of
`Cl_{0,n}`. -/
def constantCoefficients
    (V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)) :
    Submodule ℝ (EuclideanCliffordAlgebra n) :=
  (rightSubmoduleRestrictReal V).comap
    ((TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ)).flip 1)

/-- Membership in `constantCoefficients`, by definition. -/
theorem mem_constantCoefficients
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    {a : EuclideanCliffordAlgebra n} :
    a ∈ constantCoefficients V ↔ CliffordPolynomial.ofClifford a ∈ V :=
  Iff.rfl

/-- **For odd `n`, the constants of an invariant right submodule form a two-sided ideal**:
right multiplication is `(a ⊗ 1) b = (a b) ⊗ 1`, the `Spin` action is `L(s)(a ⊗ 1) = (s a) ⊗ 1`,
and `mul_mem_of_spin_mul_mem_of_odd`. -/
def constantIdeal (hn : Odd n)
    (V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n))
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    TwoSidedIdeal (EuclideanCliffordAlgebra n) :=
  have hR : ∀ a ∈ constantCoefficients V, ∀ b, a * b ∈ constantCoefficients V := fun a ha b => by
    rw [mem_constantCoefficients, ← polynomialRightMul_ofClifford]
    exact V.smul_mem (MulOpposite.op b) ha
  have hS : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ a ∈ constantCoefficients V,
      (s : EuclideanCliffordAlgebra n) * a ∈ constantCoefficients V := fun s a ha => by
    rw [mem_constantCoefficients, ← spinActionLinear_ofClifford]
    exact hL s _ ha
  TwoSidedIdeal.mk' (constantCoefficients V) (constantCoefficients V).zero_mem
    (constantCoefficients V).add_mem (constantCoefficients V).neg_mem
    (fun hy => mul_mem_of_spin_mul_mem_of_odd hn hR hS _ hy) (fun hx => hR _ hx _)

/-- Membership in `constantIdeal`, by definition. -/
theorem mem_constantIdeal (hn : Odd n)
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    {hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V}
    {a : EuclideanCliffordAlgebra n} :
    a ∈ constantIdeal hn V hL ↔ CliffordPolynomial.ofClifford a ∈ V := by
  rw [constantIdeal, TwoSidedIdeal.mem_mk']
  rfl

/-- The constants are monogenic: `a ⊗ 1 ∈ M₀`. -/
theorem ofClifford_mem_homogeneousMonogenicSubmodule_zero (a : EuclideanCliffordAlgebra n) :
    CliffordPolynomial.ofClifford a ∈ homogeneousMonogenicSubmodule n 0 := by
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨?_, polynomialDirac_ofClifford a⟩
  have h := (homogeneousCliffordSubmodule n 0).smul_mem a
    (CliffordPolynomial.ofMvPolynomial_mem_homogeneous (MvPolynomial.isHomogeneous_one _ _))
  rwa [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one] at h

/-- `M₀` is the constants, and membership in an invariant right submodule `V ⊆ M₀`, for odd `n`,
is membership of the constant in `constantIdeal`. -/
theorem mem_iff_of_le_homogeneousMonogenicRightSubmodule_zero (hn : Odd n)
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n 0)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V)
    (f : CliffordPolynomial n) :
    f ∈ V ↔ f ∈ homogeneousMonogenicRightSubmodule n 0 ∧
      ∀ a, f = CliffordPolynomial.ofClifford a → a ∈ constantIdeal hn V hL := by
  constructor
  · rintro hf
    exact ⟨hVM hf, fun a ha => (mem_constantIdeal hn).2 (ha ▸ hf)⟩
  · rintro ⟨hf, hI⟩
    obtain ⟨a, rfl⟩ := exists_eq_ofClifford_of_mem_homogeneous_zero
      ((mem_homogeneousMonogenicSubmodule _).1 hf).1
    exact (mem_constantIdeal hn).1 (hI a rfl)

/-- **`M₀` is an irreducible `Spin(n)`-invariant right `Cl_{0,n}`-module for `n ≡ 1 (mod 4)`**:
the case `k = 0` of the irreducibility in [BDS10, §4, eq. (6)], for `Cl_{0,n}`-valued `M_k`.  A
nonzero invariant right submodule `V ⊆ M₀` contains `Ψ 1 = (n − 2) · 1`, hence is `M₀`.  The
constants `a` with `a ⊗ 1 ∈ V` form a right ideal stable under left multiplication by
`Spin(n)`, so by the even subalgebra (spanned by the `eᵢ eⱼ ∈ Spin(n)`) and by the central odd
`e_N` (`constantIdeal`); a two-sided ideal of the simple `Cl_{0,n}`
(`isSimpleRing_of_mod_four_eq_one`, [DSS92, I.1.9.2 (2)₁, p. 68]) is `0` or everything. -/
theorem eq_bot_or_eq_homogeneousMonogenicRightSubmodule_zero_of_mod_four_eq_one
    (hn : n % 4 = 1) {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n 0)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = homogeneousMonogenicRightSubmodule n 0 := by
  have hodd : Odd n := ⟨n / 4 * 2, by omega⟩
  have := isSimpleRing_of_mod_four_eq_one hn
  rcases eq_bot_or_eq_top (constantIdeal hodd V hL) with hI | hI
  · left
    refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    obtain ⟨a, rfl⟩ := exists_eq_ofClifford_of_mem_homogeneous_zero
      ((mem_homogeneousMonogenicSubmodule _).1 (hVM hf)).1
    have ha : a ∈ constantIdeal hodd V hL := (mem_constantIdeal hodd).2 hf
    rw [hI, TwoSidedIdeal.mem_bot] at ha
    rw [ha, CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, TensorProduct.zero_tmul]
  · right
    ext f
    rw [mem_iff_of_le_homogeneousMonogenicRightSubmodule_zero hodd hVM hL, hI]
    simp only [TwoSidedIdeal.mem_top, implies_true, and_true]

/-- **The invariant right submodules of `M₀` for `n ≡ 3 (mod 4)`**: `0`, `M₀`, and the two
pieces `{f ∈ M₀ : f e_N = ± f} = M₀ (1 ± e_N)/2` of
`exists_spin_invariant_rightSubmodule_ne_of_mod_four_eq_three`.  The constants form a two-sided
ideal (`constantIdeal`), and the two-sided ideals of `Cl_{0,n}` are `0`, `Cl_{0,n}` and the
eigenspaces of the central `e_N` (`twoSidedIdeal_cases_of_mod_four_eq_three`,
[DSS92, I.1.9.2 (2)₂, p. 68]). -/
theorem homogeneousMonogenicRightSubmodule_zero_cases_of_mod_four_eq_three (hn : n % 4 = 3)
    {V : Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)}
    (hVM : V ≤ homogeneousMonogenicRightSubmodule n 0)
    (hL : ∀ s : spinGroup (euclideanQuadraticForm n), ∀ f ∈ V, spinActionLinear s f ∈ V) :
    V = ⊥ ∨ V = homogeneousMonogenicRightSubmodule n 0 ∨
      (∀ f, f ∈ V ↔ f ∈ homogeneousMonogenicRightSubmodule n 0 ∧
        polynomialRightMul (euclideanPseudoscalar n) f = f) ∨
      (∀ f, f ∈ V ↔ f ∈ homogeneousMonogenicRightSubmodule n 0 ∧
        polynomialRightMul (euclideanPseudoscalar n) f = -f) := by
  have hodd : Odd n := ⟨n / 4 * 2 + 1, by omega⟩
  have hc : ∀ y, euclideanPseudoscalar n * y = y * euclideanPseudoscalar n := fun y =>
    (Subalgebra.mem_center_iff.mp (euclideanPseudoscalar_mem_center hodd) y).symm
  have hiff := mem_iff_of_le_homogeneousMonogenicRightSubmodule_zero hodd hVM hL
  have heig : ∀ ε : ℝ, (∀ x, x ∈ constantIdeal hodd V hL ↔ euclideanPseudoscalar n * x = ε • x) →
      ∀ f, f ∈ V ↔ f ∈ homogeneousMonogenicRightSubmodule n 0 ∧
        polynomialRightMul (euclideanPseudoscalar n) f = ε • f := fun ε hI f => by
    rw [hiff]
    refine and_congr_right fun hf => ?_
    obtain ⟨a, rfl⟩ := exists_eq_ofClifford_of_mem_homogeneous_zero
      ((mem_homogeneousMonogenicSubmodule _).1 hf).1
    have hsm : ε • CliffordPolynomial.ofClifford a = CliffordPolynomial.ofClifford (ε • a) := by
      rw [CliffordPolynomial.ofClifford, CliffordPolynomial.ofClifford, CliffordPolynomial.tmul,
        CliffordPolynomial.tmul, TensorProduct.smul_tmul']
    rw [polynomialRightMul_ofClifford, hsm, ofClifford_injective.eq_iff, ← hc]
    constructor
    · intro h
      exact (hI a).1 (h a rfl)
    · intro h b hb
      rw [ofClifford_injective hb] at h
      exact (hI b).2 h
  rcases twoSidedIdeal_cases_of_mod_four_eq_three hn (constantIdeal hodd V hL) with
    hI | hI | hI | hI
  · left
    refine (Submodule.eq_bot_iff _).2 fun f hf => ?_
    obtain ⟨a, rfl⟩ := exists_eq_ofClifford_of_mem_homogeneous_zero
      ((mem_homogeneousMonogenicSubmodule _).1 (hVM hf)).1
    have ha : a ∈ constantIdeal hodd V hL := (mem_constantIdeal hodd).2 hf
    rw [hI, TwoSidedIdeal.mem_bot] at ha
    rw [ha, CliffordPolynomial.ofClifford, CliffordPolynomial.tmul, TensorProduct.zero_tmul]
  · right; left
    ext f
    rw [hiff, hI]
    simp only [TwoSidedIdeal.mem_top, implies_true, and_true]
  · right; right; left
    intro f
    rw [heig 1 (fun x => by rw [hI, one_smul]) f, one_smul]
  · right; right; right
    intro f
    have h : (-1 : ℝ) • f = -f := neg_one_smul ℝ f
    rw [heig (-1) (fun x => by rw [hI, neg_one_smul]) f, h]

end CliffordAnalysis
