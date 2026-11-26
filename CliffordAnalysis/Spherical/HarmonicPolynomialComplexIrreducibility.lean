/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HarmonicPolynomialIrreducibility
public import CliffordAnalysis.Spherical.HarmonicPolynomialInequivalence
public import CliffordAnalysis.Spherical.MonogenicEquivariant
public import ClassicalAnalysis.PotentialTheory.HarmonicComplexification
public import ClassicalAnalysis.PotentialTheory.HarmonicDirectSum
public import ClassicalAnalysis.PotentialTheory.HermitianFischer

/-!
# The complex harmonics `H_k(ℂ)` and the layers `|x|^{2p} H_k(ℂ)` are irreducible under `O(n)`

`O(n)` acts on complex polynomials by the complexified linear substitution
`p ↦ p(Ax)` (`complexLinearSubst`, the substitution `scalarLinearSubst` of the real theory with
the matrix entries read in `ℂ`).  A complex subspace of `H_k(ℂ)` invariant under every
`A ∈ O(n)` is `0` or `H_k(ℂ)` (`eq_bot_or_eq_harmonicSubmodule_of_orthogonal_invariant_complex`),
and so is one of `|x|^{2p} H_k(ℂ)` (`eq_bot_or_eq_harmonicLayer_of_orthogonal_invariant`): each
term of the decomposition `ℂ[x] = ⨁_{k,p} |x|^{2p} H_k(ℂ)` [Bra10, (1)] is an irreducible
`O(n)`-module; for `n ≥ 2` it is nonzero (`ClassicalAnalysis.harmonicLayer_ne_bot`), while for
`n = 1` and `k ≥ 2`, `H_k = 0`.  For `k ≠ l` an equivariant complex linear map
`H_k(ℂ) → H_l(ℂ)` is zero (`eq_zero_of_orthogonal_equivariant_complex`, [BDS10, (4)]): the
`H_k(ℂ)` are mutually inequivalent.

## The argument

From the real theorem (`eq_bot_or_eq_scalarHarmonicSubmodule_of_orthogonal_invariant`): for
`V ≤ H_k(ℂ)` invariant and nonzero, the real parts `Re V` and the real points `V ∩ H_k(ℝ)` are
invariant subspaces of `H_k(ℝ)`, so `Re V = H_k(ℝ)`.  If `V ∩ H_k(ℝ) = H_k(ℝ)`, then
`V = H_k(ℝ) + i H_k(ℝ) = H_k(ℂ)`.  Otherwise `V ∩ H_k(ℝ) = 0`, `Re` is injective on `V`, and
`V = {a + i T a}` for an `O(n)`-equivariant real `T` with `T² = −1`.  No such `T` exists
(`scalarHarmonicSubmodule_eq_bot_of_complexStructure`): for `n ≥ 3` Schur's lemma makes `T` a
real scalar (`exists_eq_smul_of_scalarOrthogonal_commute`); for `n = 2` and `k ≥ 1`,
`dim H_k(ℝ²) = 2` and the reflection `σ = diag(1, −1)` has the eigenvectors `Re (x₀ + i x₁)^k`
(eigenvalue `1`) and `Im (x₀ + i x₁)^k` (eigenvalue `−1`); `T` preserves the `1`-eigenspace,
so `a`, `T a`, `Im (x₀ + i x₁)^k` would be three independent vectors.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### The complexified action -/

/-- The linear substitution `xⱼ ↦ ∑ₖ Aⱼₖ xₖ` on complex polynomials, for a real matrix `A`. -/
def complexLinearSubst (A : Fin n → Fin n → ℝ) :
    MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval fun j => ∑ k, C ((A j k : ℝ) : ℂ) * X k

/-- The substitution on a variable. -/
theorem complexLinearSubst_X (A : Fin n → Fin n → ℝ) (j : Fin n) :
    complexLinearSubst A (X j) = ∑ k, C ((A j k : ℝ) : ℂ) * X k := by
  simp [complexLinearSubst]

/-- The complexified substitution extends the real one. -/
theorem complexLinearSubst_polyOfReal (A : Fin n → Fin n → ℝ) (a : MvPolynomial (Fin n) ℝ) :
    complexLinearSubst A (polyOfReal a) = polyOfReal (scalarLinearSubst A a) := by
  simp only [polyOfReal_apply]
  induction a using MvPolynomial.induction_on with
  | C r => simp [complexLinearSubst]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, ih, map_X, complexLinearSubst_X, scalarLinearSubst_X, map_sum, map_C]
    rfl

/-- The real part commutes with the substitution. -/
theorem polyRe_complexLinearSubst (A : Fin n → Fin n → ℝ) (p : MvPolynomial (Fin n) ℂ) :
    polyRe (complexLinearSubst A p) = scalarLinearSubst A (polyRe p) := by
  conv_lhs => rw [← polyOfReal_polyRe_add_I_smul p]
  rw [map_add, map_smul, complexLinearSubst_polyOfReal, complexLinearSubst_polyOfReal,
    polyRe_polyOfReal_add_I_smul]

/-- The imaginary part commutes with the substitution. -/
theorem polyIm_complexLinearSubst (A : Fin n → Fin n → ℝ) (p : MvPolynomial (Fin n) ℂ) :
    polyIm (complexLinearSubst A p) = scalarLinearSubst A (polyIm p) := by
  conv_lhs => rw [← polyOfReal_polyRe_add_I_smul p]
  rw [map_add, map_smul, complexLinearSubst_polyOfReal, complexLinearSubst_polyOfReal,
    polyIm_polyOfReal_add_I_smul]

/-- An orthogonal substitution maps `H_k(ℂ)` to itself. -/
theorem complexLinearSubst_mem_harmonicSubmodule (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ}
    {p : MvPolynomial (Fin n) ℂ} (hp : p ∈ harmonicSubmodule ℂ n k) :
    complexLinearSubst (orthogonalMatrix A) p ∈ harmonicSubmodule ℂ n k := by
  have h : ∀ q : MvPolynomial (Fin n) ℝ, q ∈ harmonicSubmodule ℝ n k →
      scalarLinearSubst (orthogonalMatrix A) q ∈ harmonicSubmodule ℝ n k := fun q hq => by
    have := scalarOrthogonalAction_mem_scalarHarmonicSubmodule A⁻¹ hq
    rwa [scalarOrthogonalAction_apply, inv_inv] at this
  rw [mem_harmonicSubmodule_iff_polyRe_polyIm] at hp ⊢
  rw [polyRe_complexLinearSubst, polyIm_complexLinearSubst]
  exact ⟨h _ hp.1, h _ hp.2⟩

/-- An orthogonal substitution fixes `|x|²`. -/
theorem complexLinearSubst_polyRadiusSq (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    complexLinearSubst (orthogonalMatrix A) (polyRadiusSq ℂ n) = polyRadiusSq ℂ n := by
  have h : polyRadiusSq ℂ n = polyOfReal (polyRadiusSq ℝ n) := by
    simp [polyRadiusSq, polyOfReal_apply, map_sum]
  rw [h, complexLinearSubst_polyOfReal]
  exact congrArg polyOfReal (scalarLinearSubst_scalarRadiusSq A)

/-! ### No `O(n)`-equivariant complex structure on `H_k(ℝ)` -/

/-- The reflection `diag(1, −1)` of the plane. -/
def planeReflection : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨Matrix.diagonal ![1, -1], by
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp⟩

/-- The reflection `diag(1, −1)` maps `x₀ + i x₁` to `x₀ − i x₁`. -/
theorem complexLinearSubst_planeReflection_isotropicLinearForm :
    complexLinearSubst (orthogonalMatrix planeReflection) (isotropicLinearForm le_rfl) =
      map (starRingEnd ℂ) (isotropicLinearForm le_rfl) := by
  simp [isotropicLinearForm, Fin.sum_univ_two, planeReflection, orthogonalMatrix,
    Matrix.diagonal_apply, complexLinearSubst]

/-- For `k ≥ 1`, `(x₀ − i x₁)^k` is not `ε (x₀ + i x₁)^k` for any `ε`: compare `∂₀` and `∂₁`. -/
theorem map_conj_isotropicLinearForm_pow_ne {k : ℕ} (hk : 0 < k) (ε : ℂ) :
    map (starRingEnd ℂ) (isotropicLinearForm le_rfl ^ k) ≠
      C ε * isotropicLinearForm le_rfl ^ k := by
  intro h
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [map_pow] at h
  set ℓ := isotropicLinearForm (n := 2) le_rfl
  set g := map (starRingEnd ℂ) ℓ
  have hg0 : pderiv 0 g = 1 := by simp [g, ℓ, isotropicLinearForm]
  have hg1 : pderiv 1 g = C (-Complex.I) := by simp [g, ℓ, isotropicLinearForm]
  have hl0 : pderiv 0 ℓ = 1 := by simp [ℓ, isotropicLinearForm]
  have hl1 : pderiv 1 ℓ = C Complex.I := by simp [ℓ, isotropicLinearForm]
  have h0 := congrArg (pderiv 0) h
  have h1 := congrArg (pderiv 1) h
  simp only [Derivation.leibniz_pow, Derivation.leibniz, pderiv_C, hg0, hg1, hl0, hl1,
    smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, mul_zero, add_zero] at h0 h1
  have h2 : ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) * g ^ k * C (2 * Complex.I) = 0 := by
    rw [map_mul, map_ofNat]
    rw [map_neg] at h1
    linear_combination (C Complex.I) * h0 - h1
  have hg : g ≠ 0 := fun h => by simp [h] at hg0
  have hc : (C (2 * Complex.I) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    rw [Ne, C_eq_zero]
    simp
  have hk' : ((k + 1 : ℕ) : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
    rw [← map_natCast C, Ne, C_eq_zero]
    exact_mod_cast k.succ_ne_zero
  exact mul_ne_zero (mul_ne_zero hk' (pow_ne_zero _ hg)) hc h2

/-- **No `O(n)`-equivariant complex structure on `H_k(ℝ)`**, `n ≥ 2`, `k ≥ 1`: a real-linear `q`
mapping `H_k` to itself, with `q² = −1` there and commuting there with every orthogonal
substitution, exists only if `H_k = 0` (and, for `n = 2`, not at all). -/
theorem scalarHarmonicSubmodule_eq_bot_of_complexStructure (hn : 2 ≤ n) {k : ℕ} (hk : 0 < k)
    (q : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ)
    (hq : ∀ p ∈ scalarHarmonicSubmodule n k, q p ∈ scalarHarmonicSubmodule n k)
    (hsq : ∀ p ∈ scalarHarmonicSubmodule n k, q (q p) = -p)
    (hcomm : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ), ∀ p ∈ scalarHarmonicSubmodule n k,
      q (scalarLinearSubst (orthogonalMatrix A) p) = scalarLinearSubst (orthogonalMatrix A) (q p)) :
    scalarHarmonicSubmodule n k = ⊥ := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · obtain rfl : n = 2 := by omega
    exfalso
    set ℓ := isotropicLinearForm (n := 2) le_rfl
    have hf : ℓ ^ k ∈ harmonicSubmodule ℂ 2 k := isotropicLinearForm_pow_mem_harmonicSubmodule _ k
    set a := polyRe (ℓ ^ k)
    set b := polyIm (ℓ ^ k)
    have ha : a ∈ scalarHarmonicSubmodule 2 k := polyRe_mem_harmonicSubmodule hf
    have hb : b ∈ scalarHarmonicSubmodule 2 k := polyIm_mem_harmonicSubmodule hf
    set S := scalarLinearSubst (orthogonalMatrix planeReflection)
    have hcf : complexLinearSubst (orthogonalMatrix planeReflection) (ℓ ^ k) =
        map (starRingEnd ℂ) (ℓ ^ k) := by
      rw [map_pow, map_pow, complexLinearSubst_planeReflection_isotropicLinearForm]
    have hSa : S a = a := by
      rw [← polyRe_complexLinearSubst, hcf, polyRe_map_conj]
    have hSb : S b = -b := by
      rw [← polyIm_complexLinearSubst, hcf, polyIm_map_conj]
    have hfab : polyOfReal a + Complex.I • polyOfReal b = ℓ ^ k :=
      polyOfReal_polyRe_add_I_smul _
    have hreal : ∀ c : MvPolynomial (Fin 2) ℝ,
        map (starRingEnd ℂ) (polyOfReal c) = polyOfReal c := fun c =>
      map_starRingEnd_map_algebraMap c
    have ha0 : a ≠ 0 := by
      intro h0
      refine map_conj_isotropicLinearForm_pow_ne hk (-1) ?_
      rw [← hfab, h0, map_zero, zero_add, smul_eq_C_mul, map_mul, map_C, hreal,
        Complex.conj_I, map_neg, map_neg, map_one]
      ring
    have hb0 : b ≠ 0 := by
      intro h0
      refine map_conj_isotropicLinearForm_pow_ne hk 1 ?_
      rw [← hfab, h0, map_zero, smul_zero, add_zero, hreal, map_one, one_mul]
    have hqa : S (q a) = q a := by rw [← hcomm _ a ha, hSa]
    have hli : LinearIndependent ℝ ![a, q a, b] := by
      refine Fintype.linearIndependent_iff.mpr fun g hg => ?_
      rw [Fin.sum_univ_three] at hg
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons] at hg
      have hgS := congrArg S hg
      simp only [map_add, map_smul, hSa, hqa, hSb, map_zero] at hgS
      have h2 : (2 * g 2) • b = 0 := by linear_combination (norm := module) hg - hgS
      have hg2 : g 2 = 0 := by
        have := (smul_eq_zero.mp h2).resolve_right hb0
        linarith
      rw [hg2, zero_smul, add_zero] at hg
      have hgq := congrArg q hg
      simp only [map_add, map_smul, hsq a ha, map_zero] at hgq
      have h3 : (g 0 * g 0 + g 1 * g 1) • a = 0 := by
        linear_combination (norm := module) g 0 • hg - g 1 • hgq
      have h4 := (smul_eq_zero.mp h3).resolve_right ha0
      have hg0 : g 0 = 0 := by nlinarith [mul_self_nonneg (g 0), mul_self_nonneg (g 1)]
      have hg1 : g 1 = 0 := by nlinarith [mul_self_nonneg (g 0), mul_self_nonneg (g 1)]
      intro i
      fin_cases i
      · exact hg0
      · exact hg1
      · exact hg2
    have hspan : Submodule.span ℝ (Set.range ![a, q a, b]) ≤ scalarHarmonicSubmodule 2 k := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact ha
      · exact hq a ha
      · exact hb
    have h3 := finrank_span_eq_card hli
    have h4 := Submodule.finrank_mono hspan
    have h5 := finrank_harmonicSubmodule_two_le (𝕜 := ℝ) k
    simp only [Fintype.card_fin] at h3
    rw [scalarHarmonicSubmodule_eq_harmonicSubmodule] at h4
    omega
  · obtain ⟨t, ht⟩ := exists_eq_smul_of_scalarOrthogonal_commute h3 q hq fun s p hp => by
      rw [scalarOrthogonalAction_apply, scalarOrthogonalAction_apply]
      exact hcomm _ p hp
    refine (Submodule.eq_bot_iff _).mpr fun p hp => ?_
    have h1 := hsq p hp
    rw [ht p hp, map_smul, ht p hp, smul_smul] at h1
    have h2 : (t * t + 1) • p = 0 := by rw [add_smul, h1, one_smul, neg_add_cancel]
    exact (smul_eq_zero.mp h2).resolve_left (ne_of_gt (by nlinarith [mul_self_nonneg t]))

/-! ### Irreducibility -/

/-- **`H_k(ℂ)` is irreducible under `O(n)`**, every `n`: a complex subspace of the complex
harmonics of degree `k` invariant under every `p ↦ p(Ax)`, `A ∈ O(n)`, is `0` or `H_k(ℂ)`. -/
theorem eq_bot_or_eq_harmonicSubmodule_of_orthogonal_invariant_complex {k : ℕ}
    (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) (hV : V ≤ harmonicSubmodule ℂ n k)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicSubmodule ℂ n k := by
  by_cases hsmall : k = 0 ∨ n ≤ 1
  · exact submodule_eq_bot_or_eq_of_finrank_le_one hV (finrank_harmonicSubmodule_le_one hsmall)
  have hn : 2 ≤ n := by omega
  have hk : 0 < k := by omega
  by_cases hV0 : V = ⊥
  · exact Or.inl hV0
  set H := scalarHarmonicSubmodule n k
  have hSH : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) a, a ∈ H →
      scalarLinearSubst (orthogonalMatrix A) a ∈ H := fun A a ha => by
    have := scalarOrthogonalAction_mem_scalarHarmonicSubmodule A⁻¹ ha
    rwa [scalarOrthogonalAction_apply, inv_inv] at this
  -- the real parts of `V`
  set U₁ := (V.restrictScalars ℝ).map polyRe
  have hU₁H : U₁ ≤ H := by
    rintro _ ⟨v, hv, rfl⟩
    exact polyRe_mem_harmonicSubmodule (hV hv)
  have hIV : ∀ v ∈ V, (-Complex.I) • v ∈ V := fun v hv => V.smul_mem _ hv
  have hU₁ : U₁ = H := by
    rcases eq_bot_or_eq_scalarHarmonicSubmodule_of_orthogonal_invariant U₁ hU₁H
        (fun A _ ⟨v, hv, hpv⟩ => ⟨_, hA A v hv, by
          rw [← hpv]
          exact polyRe_complexLinearSubst _ v⟩) with h | h
    · refine absurd ((Submodule.eq_bot_iff V).mpr fun v hv => ?_) hV0
      have hre : polyRe v = 0 := (Submodule.eq_bot_iff U₁).mp h _ ⟨v, hv, rfl⟩
      have him : polyIm v = 0 := by
        have := (Submodule.eq_bot_iff U₁).mp h _ ⟨_, hIV v hv, rfl⟩
        simpa using this
      exact eq_of_polyRe_eq_of_polyIm_eq (by simpa using hre) (by simpa using him)
    · exact h
  -- the real points of `V`
  set U₀ := (V.restrictScalars ℝ).comap polyOfReal
  have hU₀H : U₀ ≤ H := fun a ha =>
    polyOfReal_mem_harmonicSubmodule_iff.mp (hV (show polyOfReal a ∈ V from ha))
  rcases eq_bot_or_eq_scalarHarmonicSubmodule_of_orthogonal_invariant U₀ hU₀H
      (fun A a (ha : polyOfReal a ∈ V) => show polyOfReal _ ∈ V by
        rw [← complexLinearSubst_polyOfReal]
        exact hA A _ ha) with h0 | h0
  · -- `V` is the graph of a complex structure on `H_k(ℝ)`: impossible
    exfalso
    have hinj : ∀ v ∈ V, polyRe v = 0 → v = 0 := by
      intro v hv hre
      have hv' : Complex.I • polyOfReal (polyIm v) = v := by
        simpa [hre] using polyOfReal_polyRe_add_I_smul v
      have hmem : polyOfReal (polyIm v) ∈ V := by
        have := hIV v hv
        rwa [← hv', smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at this
      have him : polyIm v = 0 := (Submodule.eq_bot_iff U₀).mp h0 _ hmem
      exact eq_of_polyRe_eq_of_polyIm_eq (by simpa using hre) (by simpa using him)
    set ReV : V.restrictScalars ℝ →ₗ[ℝ] H :=
      (polyRe ∘ₗ (V.restrictScalars ℝ).subtype).codRestrict H fun v => hU₁H ⟨v, v.2, rfl⟩
    have hbij : Function.Bijective ReV := by
      refine ⟨(injective_iff_map_eq_zero ReV).mpr fun v hv => Subtype.ext (hinj v v.2 ?_), ?_⟩
      · exact congrArg Subtype.val hv
      · rintro ⟨a, ha⟩
        rw [← hU₁] at ha
        obtain ⟨v, hv, rfl⟩ := ha
        exact ⟨⟨v, hv⟩, rfl⟩
    set e := LinearEquiv.ofBijective ReV hbij
    set ImV : V.restrictScalars ℝ →ₗ[ℝ] H :=
      (polyIm ∘ₗ (V.restrictScalars ℝ).subtype).codRestrict H fun v =>
        polyIm_mem_harmonicSubmodule (hV v.2)
    obtain ⟨Cpl, hCpl⟩ := Submodule.exists_isCompl H
    set q : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
      H.subtype ∘ₗ ImV ∘ₗ e.symm.toLinearMap ∘ₗ Submodule.projectionOnto H Cpl hCpl
    have key : ∀ v ∈ V, q (polyRe v) = polyIm v := by
      intro v hv
      have hre : polyRe v ∈ H := hU₁H ⟨v, hv, rfl⟩
      have he : e.symm ⟨polyRe v, hre⟩ = ⟨v, hv⟩ := e.symm_apply_eq.mpr rfl
      have hp := Submodule.projectionOnto_apply_left hCpl ⟨_, hre⟩
      simp only [q, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [hp, he]
      rfl
    have hexists : ∀ a ∈ H, ∃ v ∈ V, polyRe v = a := fun a ha => by
      rw [← hU₁] at ha
      obtain ⟨v, hv, rfl⟩ := ha
      exact ⟨v, hv, rfl⟩
    refine (Submodule.eq_bot_iff H).not.mpr ?_ (scalarHarmonicSubmodule_eq_bot_of_complexStructure
      hn hk q ?_ ?_ ?_)
    · intro hall
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
      have hre : polyRe v = 0 := hall _ (hU₁H ⟨v, hv, rfl⟩)
      exact hv0 (hinj v hv hre)
    · intro a ha
      obtain ⟨v, hv, rfl⟩ := hexists a ha
      rw [key v hv]
      exact polyIm_mem_harmonicSubmodule (hV hv)
    · intro a ha
      obtain ⟨v, hv, rfl⟩ := hexists a ha
      have h1 : polyIm v = polyRe ((-Complex.I) • v) := by simp
      rw [key v hv, h1, key _ (hIV v hv)]
      simp
    · intro A a ha
      obtain ⟨v, hv, rfl⟩ := hexists a ha
      rw [← polyRe_complexLinearSubst, key _ (hA A v hv), key v hv, polyIm_complexLinearSubst]
  · -- `V` contains the real harmonics, hence all of `H_k(ℂ)`
    refine Or.inr (le_antisymm hV fun p hp => ?_)
    rw [mem_harmonicSubmodule_iff_polyRe_polyIm] at hp
    have h1 : polyOfReal (polyRe p) ∈ V := show polyRe p ∈ U₀ from h0 ▸ hp.1
    have h2 : polyOfReal (polyIm p) ∈ V := show polyIm p ∈ U₀ from h0 ▸ hp.2
    rw [← polyOfReal_polyRe_add_I_smul p]
    exact add_mem h1 (V.smul_mem _ h2)

/-- **Each layer `|x|^{2p} H_k(ℂ)` is irreducible under `O(n)`** [Bra10, (1)]: a complex
subspace of it invariant under every `p ↦ p(Ax)`, `A ∈ O(n)`, is `0` or the whole layer.  By
`ClassicalAnalysis.harmonicLayer_ne_bot` the layer is nonzero for `n ≥ 2`. -/
theorem eq_bot_or_eq_harmonicLayer_of_orthogonal_invariant (i : ℕ × ℕ)
    (V : Submodule ℂ (MvPolynomial (Fin n) ℂ)) (hV : V ≤ harmonicLayer ℂ n i)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ V →
      complexLinearSubst (orthogonalMatrix A) p ∈ V) :
    V = ⊥ ∨ V = harmonicLayer ℂ n i := by
  set R := polyRadiusSq ℂ n ^ i.2
  have hR : ∀ A : Matrix.orthogonalGroup (Fin n) ℝ,
      complexLinearSubst (orthogonalMatrix A) R = R := fun A => by
    rw [map_pow, complexLinearSubst_polyRadiusSq]
  set V' := V.comap (LinearMap.mulLeft ℂ R) ⊓ harmonicSubmodule ℂ n i.1
  have hV' := eq_bot_or_eq_harmonicSubmodule_of_orthogonal_invariant_complex V' inf_le_right
    fun A h ⟨h1, h2⟩ => ⟨show R * _ ∈ V by
      rw [← hR A, ← map_mul]
      exact hA A _ h1, complexLinearSubst_mem_harmonicSubmodule A h2⟩
  rcases hV' with h | h
  · refine Or.inl ((Submodule.eq_bot_iff V).mpr fun v hv => ?_)
    obtain ⟨g, hg, rfl⟩ := hV hv
    have : g ∈ V' := ⟨hv, hg⟩
    rw [h, Submodule.mem_bot] at this
    rw [this, map_zero]
  · refine Or.inr (le_antisymm hV ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact (h ▸ hg : g ∈ V').1

/-- **The `H_k(ℂ)` are mutually inequivalent under `O(n)`** [BDS10, (4)]: for `k ≠ l`, a complex
linear map from `H_k(ℂ)` to `H_l(ℂ)` commuting with every `p ↦ p(Ax)`, `A ∈ O(n)`, is zero.  Its
real and imaginary parts on the real harmonics are real equivariant maps `H_k(ℝ) → H_l(ℝ)`,
which vanish (`eq_zero_of_orthogonal_equivariant`). -/
theorem eq_zero_of_orthogonal_equivariant_complex {k l : ℕ} (hkl : k ≠ l)
    (T : MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ)
    (hT : ∀ p ∈ harmonicSubmodule ℂ n k, T p ∈ harmonicSubmodule ℂ n l)
    (hA : ∀ (A : Matrix.orthogonalGroup (Fin n) ℝ) p, p ∈ harmonicSubmodule ℂ n k →
      T (complexLinearSubst (orthogonalMatrix A) p) = complexLinearSubst (orthogonalMatrix A) (T p)) :
    ∀ p ∈ harmonicSubmodule ℂ n k, T p = 0 := by
  -- the real and imaginary parts of `T` on real polynomials
  have hpart : ∀ P : MvPolynomial (Fin n) ℂ →ₗ[ℝ] MvPolynomial (Fin n) ℝ,
      (∀ A q, P (complexLinearSubst (orthogonalMatrix A) q) =
        scalarLinearSubst (orthogonalMatrix A) (P q)) →
      (∀ q ∈ harmonicSubmodule ℂ n l, P q ∈ scalarHarmonicSubmodule n l) →
      ∀ a ∈ scalarHarmonicSubmodule n k, P (T (polyOfReal a)) = 0 := fun P hP hPH =>
    eq_zero_of_orthogonal_equivariant (T := P ∘ₗ (T.restrictScalars ℝ) ∘ₗ polyOfReal) hkl
      (fun a ha => hPH _ (hT _ (polyOfReal_mem_harmonicSubmodule_iff.mpr ha)))
      fun A a ha => by
        simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars]
        rw [← complexLinearSubst_polyOfReal, hA A _ (polyOfReal_mem_harmonicSubmodule_iff.mpr ha),
          hP]
  have hreal : ∀ a ∈ scalarHarmonicSubmodule n k, T (polyOfReal a) = 0 := fun a ha => by
    have h1 := hpart polyRe (fun A => polyRe_complexLinearSubst _) (fun _ h => polyRe_mem_harmonicSubmodule h)
      a ha
    have h2 := hpart polyIm (fun A => polyIm_complexLinearSubst _) (fun _ h => polyIm_mem_harmonicSubmodule h)
      a ha
    exact eq_of_polyRe_eq_of_polyIm_eq (by rw [h1, map_zero]) (by rw [h2, map_zero])
  intro p hp
  rw [mem_harmonicSubmodule_iff_polyRe_polyIm] at hp
  rw [← polyOfReal_polyRe_add_I_smul p, map_add, map_smul, hreal _ hp.1, hreal _ hp.2, smul_zero,
    add_zero]

end CliffordAnalysis
