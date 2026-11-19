/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.RieszBasis
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Delanghe's basis algorithm for the solid harmonics

[Del07, §2, pp. 1051–1053]: for `n ≥ 1`, `∂₀` maps the solid harmonics `H(ℝ^{n+1}; k + 1)` onto
`H(ℝ^{n+1}; k)` (`solidHarmonicTimeDerivative_surjective`) with kernel the `x₀`-free ones, the
harmonics `H(ℝⁿ; k + 1)` in the spatial variables (`pderiv_none_eq_zero_iff`,
`range_spatialHarmonicInclusion`). Hence the algorithm of [Del07, p. 1053]: from a basis `U` of
`H(ℝ^{n+1}; k)`, any lifts `Ũ` with `∂₀ Ũ_p = U_p`, and a basis `W` of `H(ℝⁿ; k + 1)`, the union
`Ũ ∪ W` is a basis of `H(ℝ^{n+1}; k + 1)` (`solidHarmonicLiftBasis`), and
`N(n + 1; k + 1) = N(n + 1; k) + N(n; k + 1)` (`finrank_solidHarmonicSubmodule_succ`).

## The argument

The lift is the source's (2.3), `H̃ = ∫₀^{x₀} U(t, x) dt − h̃(x)` with `Δₓ h̃ = ∂₀ U(0, x)`, which is
the potential of [BDS02, Theorem 1] already built in `CK/ConjugatePotential.lean`
(`exists_harmonic_pderiv_none_eq_conjugatePotential`); its homogeneous part of degree `k + 1` is
the solid harmonic (`exists_pderiv_none_eq_of_mem_solidHarmonicSubmodule`). The source's `h̃` is
`x²u′`, a particular right inverse of `Δₓ`; any one serves. A polynomial with `∂₀ H = 0` has a
coefficient formula forcing `x₀ ∉ vars H`, so it is a renamed spatial polynomial
(`exists_rename_some_eq_of_pderiv_none_eq_zero`), harmonic exactly when the spatial one is
(`rename_some_mem_solidHarmonicSubmodule_iff`). The basis is then linear algebra:
`Ũ` is independent because `∂₀ Ũ = U` is, `W` because renaming is injective, their spans meet
in `0` because `∂₀` kills `W`, and every `H` is `∑ cₚ Ũₚ` plus an element of the kernel.

The source proves Lemma 2.1 by induction on the dimension, with this lift in the inductive step;
here the surjectivity of `Δₓ` (`Scalar/LaplacianSurjective.lean`) replaces the induction.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open MvPolynomial

variable {n : ℕ}

/-- **[Del07, Lemma 2.1 and (2.3)]**: for `n ≥ 1`, every solid harmonic `U` of degree `k` is `∂₀ H̃`
for a solid harmonic `H̃` of degree `k + 1`: the homogeneous part of the potential
`∫₀^{x₀} U − h` (`exists_harmonic_pderiv_none_eq_conjugatePotential`). -/
theorem exists_pderiv_none_eq_of_mem_solidHarmonicSubmodule (hn : 1 ≤ n) {k : ℕ}
    {U : MvPolynomial (Option (Fin n)) ℝ} (hU : U ∈ solidHarmonicSubmodule n k) :
    ∃ H ∈ solidHarmonicSubmodule n (k + 1), pderiv none H = U := by
  obtain ⟨hUk, hUΔ⟩ := mem_solidHarmonicSubmodule.mp hU
  obtain ⟨h, hΔ, hd, -⟩ := exists_harmonic_pderiv_none_eq_conjugatePotential hn hUΔ
  refine ⟨homogeneousComponent (k + 1) h, mem_solidHarmonicSubmodule.mpr
    ⟨homogeneousComponent_isHomogeneous _ _, sum_pderiv_pderiv_homogeneousComponent hΔ _⟩, ?_⟩
  rw [pderiv_homogeneousComponent_succ, hd, homogeneousComponent_eq_self hUk]

/-- A polynomial with `∂₀ H = 0` does not involve `x₀`. -/
theorem exists_rename_some_eq_of_pderiv_none_eq_zero {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : pderiv none H = 0) : ∃ h : MvPolynomial (Fin n) ℝ, rename some h = H := by
  refine exists_rename_eq_of_vars_subset_range H some (Option.some_injective _) ?_
  intro v hv
  rcases v with _ | j
  · exfalso
    obtain ⟨d, hd, hnone⟩ := (mem_vars_iff_mem_support none).mp hv
    have hle : Finsupp.single none 1 ≤ d := by
      rw [Finsupp.single_le_iff]
      exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hnone)
    have hc := coeff_pderiv (i := none) H (d - Finsupp.single none 1)
    rw [hH, tsub_add_cancel_of_le hle] at hc
    have : ((d none - 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.mp hd) (by simpa [this, eq_comm] using hc)
  · exact ⟨j, rfl⟩

/-- The `x₀`-free solid harmonics are the harmonics in the spatial variables. -/
theorem rename_some_mem_solidHarmonicSubmodule_iff {d : ℕ} {h : MvPolynomial (Fin n) ℝ} :
    rename some h ∈ solidHarmonicSubmodule n d ↔ h ∈ scalarHarmonicSubmodule n d := by
  have hinj : Function.Injective (some : Fin n → Option (Fin n)) := Option.some_injective _
  rw [mem_solidHarmonicSubmodule, mem_scalarHarmonicSubmodule, IsHomogeneous.rename_isHomogeneous_iff hinj,
    ScalarHarmonic, Fintype.sum_option, pderiv_none_rename_some, map_zero, zero_add,
    sum_pderiv_some_rename_some, ← map_zero (rename (R := ℝ) (some : Fin n → Option (Fin n))),
    (rename_injective _ hinj).eq_iff]

/-- **The kernel of `∂₀` on the solid harmonics** of degree `d` is the harmonics of degree `d` in
the spatial variables [Del07, p. 1053]. -/
theorem pderiv_none_eq_zero_iff {d : ℕ} {H : MvPolynomial (Option (Fin n)) ℝ}
    (hH : H ∈ solidHarmonicSubmodule n d) :
    pderiv none H = 0 ↔ ∃ h ∈ scalarHarmonicSubmodule n d, rename some h = H := by
  constructor
  · intro h0
    obtain ⟨h, rfl⟩ := exists_rename_some_eq_of_pderiv_none_eq_zero h0
    exact ⟨h, rename_some_mem_solidHarmonicSubmodule_iff.mp hH, rfl⟩
  · rintro ⟨h, -, rfl⟩
    exact pderiv_none_rename_some h

/-- A coordinate derivative maps the solid harmonics of degree `d + 1` to those of degree `d`. -/
theorem pderiv_mem_solidHarmonicSubmodule {d : ℕ} (v : Option (Fin n))
    {H : MvPolynomial (Option (Fin n)) ℝ} (hH : H ∈ solidHarmonicSubmodule n (d + 1)) :
    pderiv v H ∈ solidHarmonicSubmodule n d := by
  obtain ⟨hhom, hΔ⟩ := mem_solidHarmonicSubmodule.mp hH
  refine mem_solidHarmonicSubmodule.mpr ⟨by simpa using hhom.pderiv (i := v), ?_⟩
  have : ∑ w, pderiv w (pderiv w (pderiv v H)) = pderiv v (∑ w, pderiv w (pderiv w H)) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun w _ => by
      rw [mvPolynomial_pderiv_comm w v, mvPolynomial_pderiv_comm w v]
  rw [this, hΔ, map_zero]

/-- `∂₀` from the solid harmonics of degree `d + 1` to those of degree `d`. -/
def solidHarmonicTimeDerivative (n d : ℕ) :
    solidHarmonicSubmodule n (d + 1) →ₗ[ℝ] solidHarmonicSubmodule n d :=
  (pderiv none).toLinearMap.restrict fun _ hH => pderiv_mem_solidHarmonicSubmodule none hH

@[simp]
theorem coe_solidHarmonicTimeDerivative {d : ℕ} (H : solidHarmonicSubmodule n (d + 1)) :
    (solidHarmonicTimeDerivative n d H : MvPolynomial (Option (Fin n)) ℝ) = pderiv none H := rfl

/-- The spatial harmonics of degree `d`, as `x₀`-free solid harmonics. -/
def spatialHarmonicInclusion (n d : ℕ) :
    scalarHarmonicSubmodule n d →ₗ[ℝ] solidHarmonicSubmodule n d :=
  (rename (R := ℝ) (some : Fin n → Option (Fin n))).toLinearMap.restrict fun _ hh =>
    rename_some_mem_solidHarmonicSubmodule_iff.mpr hh

@[simp]
theorem coe_spatialHarmonicInclusion {d : ℕ} (h : scalarHarmonicSubmodule n d) :
    (spatialHarmonicInclusion n d h : MvPolynomial (Option (Fin n)) ℝ) = rename some h := rfl

theorem spatialHarmonicInclusion_injective (d : ℕ) :
    Function.Injective (spatialHarmonicInclusion n d) := fun _ _ hh =>
  Subtype.ext (rename_injective _ (Option.some_injective _) (congrArg Subtype.val hh))

theorem range_spatialHarmonicInclusion (d : ℕ) :
    LinearMap.range (spatialHarmonicInclusion n (d + 1)) =
      LinearMap.ker (solidHarmonicTimeDerivative n d) := by
  ext ⟨H, hH⟩
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨h, hh⟩
    rw [← hh]
    exact Subtype.ext (pderiv_none_rename_some _)
  · intro h0
    obtain ⟨h, hh, rfl⟩ := (pderiv_none_eq_zero_iff hH).mp (congrArg Subtype.val h0)
    exact ⟨⟨h, hh⟩, rfl⟩

/-- **The basis algorithm of [Del07, §2, p. 1053]**: if `U` is a basis of the solid harmonics of
degree `k`, `Ũ` solid harmonics of degree `k + 1` with `∂₀ Ũ_p = U_p`, and `W` a basis of the
harmonics of degree `k + 1` in the spatial variables, then `Ũ ∪ W` is a basis of the solid
harmonics of degree `k + 1`. -/
def solidHarmonicLiftBasis {ι κ : Type*} {k : ℕ} (U : Module.Basis ι ℝ (solidHarmonicSubmodule n k))
    (Ũ : ι → solidHarmonicSubmodule n (k + 1))
    (hŨ : ∀ i, solidHarmonicTimeDerivative n k (Ũ i) = U i)
    (W : Module.Basis κ ℝ (scalarHarmonicSubmodule n (k + 1))) :
    Module.Basis (ι ⊕ κ) ℝ (solidHarmonicSubmodule n (k + 1)) :=
  have hcomp : solidHarmonicTimeDerivative n k ∘ₗ Finsupp.linearCombination ℝ Ũ =
      Finsupp.linearCombination ℝ U := by
    ext i
    simp [hŨ]
  Module.Basis.mk (v := Sum.elim Ũ (spatialHarmonicInclusion n (k + 1) ∘ W))
    (by
      refine LinearIndependent.sum_type ?_ ?_ ?_
      · exact LinearIndependent.of_comp (solidHarmonicTimeDerivative n k)
          (by simpa [Function.comp_def, hŨ] using U.linearIndependent)
      · exact W.linearIndependent.map' _
          (LinearMap.ker_eq_bot.mpr (spatialHarmonicInclusion_injective _))
      · rw [Submodule.disjoint_def]
        intro x hx hx'
        rw [← Finsupp.range_linearCombination] at hx hx'
        obtain ⟨c, rfl⟩ := hx
        obtain ⟨c', hc'⟩ := hx'
        have hker : ∀ y ∈ LinearMap.range (spatialHarmonicInclusion n (k + 1)),
            solidHarmonicTimeDerivative n k y = 0 := fun y hy => by
          rwa [range_spatialHarmonicInclusion, LinearMap.mem_ker] at hy
        have h0 : Finsupp.linearCombination ℝ U c = 0 := by
          rw [← hcomp, LinearMap.comp_apply, ← hc']
          refine hker _ ?_
          rw [Finsupp.linearCombination_apply]
          exact Submodule.finsuppSum_mem _ _ _ _ fun j _ => Submodule.smul_mem _ _ ⟨W j, rfl⟩
        rw [(linearIndependent_iff.mp U.linearIndependent) c h0, map_zero])
    (by
      have hspan : ∀ i, Ũ i ∈ Submodule.span ℝ (Set.range (Sum.elim Ũ
          (spatialHarmonicInclusion n (k + 1) ∘ W))) := fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩
      have hspan' : LinearMap.range (spatialHarmonicInclusion n (k + 1)) ≤
          Submodule.span ℝ (Set.range (Sum.elim Ũ (spatialHarmonicInclusion n (k + 1) ∘ W))) := by
        rw [LinearMap.range_eq_map, ← W.span_eq, Submodule.map_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨Sum.inr j, rfl⟩
      intro x _
      obtain ⟨c, hc⟩ : ∃ c, c = U.repr (solidHarmonicTimeDerivative n k x) := ⟨_, rfl⟩
      have hy : x - Finsupp.linearCombination ℝ Ũ c ∈ LinearMap.range (spatialHarmonicInclusion n (k + 1)) := by
        rw [range_spatialHarmonicInclusion, LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply,
          hcomp, hc, U.linearCombination_repr, sub_self]
      rw [← sub_add_cancel x (Finsupp.linearCombination ℝ Ũ c)]
      refine Submodule.add_mem _ (hspan' hy) ?_
      rw [Finsupp.linearCombination_apply]
      exact Submodule.finsuppSum_mem _ _ _ _ fun i _ => Submodule.smul_mem _ _ (hspan i))

theorem solidHarmonicLiftBasis_apply {ι κ : Type*} {k : ℕ}
    (U : Module.Basis ι ℝ (solidHarmonicSubmodule n k)) (Ũ : ι → solidHarmonicSubmodule n (k + 1))
    (hŨ : ∀ i, solidHarmonicTimeDerivative n k (Ũ i) = U i)
    (W : Module.Basis κ ℝ (scalarHarmonicSubmodule n (k + 1))) (i : ι ⊕ κ) :
    solidHarmonicLiftBasis U Ũ hŨ W i = Sum.elim Ũ (spatialHarmonicInclusion n (k + 1) ∘ W) i := by
  rw [solidHarmonicLiftBasis, Module.Basis.mk_apply]

/-- **The basis algorithm of [Del07, p. 1053], its second half**: `D̄ₓ`, an isomorphism from the
solid harmonics of degree `k + 1` onto the paravector-valued monogenics of degree `k` (Lemma 2.1),
maps the basis `Ũ ∪ W` to a basis `D̄ₓ(Ũ ∪ W)` of the monogenics. -/
def paravectorMonogenicLiftBasis {ι κ : Type*} {k : ℕ}
    (U : Module.Basis ι ℝ (solidHarmonicSubmodule n k))
    (Ũ : ι → solidHarmonicSubmodule n (k + 1))
    (hŨ : ∀ i, solidHarmonicTimeDerivative n k (Ũ i) = U i)
    (W : Module.Basis κ ℝ (scalarHarmonicSubmodule n (k + 1))) :
    Module.Basis (ι ⊕ κ) ℝ (paravectorMonogenicSubmodule n k) :=
  (solidHarmonicLiftBasis U Ũ hŨ W).map (solidHarmonicEquivParavectorMonogenic n k)

theorem paravectorMonogenicLiftBasis_apply {ι κ : Type*} {k : ℕ}
    (U : Module.Basis ι ℝ (solidHarmonicSubmodule n k)) (Ũ : ι → solidHarmonicSubmodule n (k + 1))
    (hŨ : ∀ i, solidHarmonicTimeDerivative n k (Ũ i) = U i)
    (W : Module.Basis κ ℝ (scalarHarmonicSubmodule n (k + 1))) (i : ι ⊕ κ) :
    (paravectorMonogenicLiftBasis U Ũ hŨ W i : CKPolynomial n) =
      ckConjugateDirac (CKPolynomial.ofMvPolynomial
        (Sum.elim (fun p => (Ũ p : MvPolynomial (Option (Fin n)) ℝ))
          (fun q => rename some (W q : MvPolynomial (Fin n) ℝ)) i)) := by
  rw [paravectorMonogenicLiftBasis, Module.Basis.map_apply,
    solidHarmonicEquivParavectorMonogenic_apply, solidHarmonicLiftBasis_apply]
  rcases i with p | q <;> rfl

/-- The solid harmonics of each degree are finite-dimensional. -/
instance (d : ℕ) : Module.Finite ℝ (solidHarmonicSubmodule n d) :=
  Module.Finite.equiv (((renameEquiv ℝ (ckVariableEquiv n)).toLinearEquiv.submoduleMap
    (solidHarmonicSubmodule n d)).trans (LinearEquiv.ofEq _ _ (map_solidHarmonicSubmodule d))).symm

/-- For `n ≥ 1`, `∂₀` maps the solid harmonics of degree `k + 1` onto those of degree `k`. -/
theorem solidHarmonicTimeDerivative_surjective (hn : 1 ≤ n) (k : ℕ) :
    Function.Surjective (solidHarmonicTimeDerivative n k) := fun U => by
  obtain ⟨H, hH, hd⟩ := exists_pderiv_none_eq_of_mem_solidHarmonicSubmodule hn U.2
  exact ⟨⟨H, hH⟩, Subtype.ext hd⟩

/-- **The dimension count behind the algorithm** [Del07, (2.1)]: for `n ≥ 1`,
`N(n + 1; k + 1) = N(n + 1; k) + N(n; k + 1)`. -/
theorem finrank_solidHarmonicSubmodule_succ (hn : 1 ≤ n) (k : ℕ) :
    Module.finrank ℝ (solidHarmonicSubmodule n (k + 1)) =
      Module.finrank ℝ (solidHarmonicSubmodule n k) +
        Module.finrank ℝ (scalarHarmonicSubmodule n (k + 1)) := by
  obtain ⟨Ũ, hŨ⟩ : ∃ Ũ : Fin (Module.finrank ℝ (solidHarmonicSubmodule n k)) →
      solidHarmonicSubmodule n (k + 1), ∀ i, solidHarmonicTimeDerivative n k (Ũ i) =
        Module.finBasis ℝ (solidHarmonicSubmodule n k) i :=
    ⟨fun i => (solidHarmonicTimeDerivative_surjective hn k _).choose,
      fun i => (solidHarmonicTimeDerivative_surjective hn k _).choose_spec⟩
  rw [Module.finrank_eq_card_basis (solidHarmonicLiftBasis (Module.finBasis ℝ _) Ũ hŨ
    (Module.finBasis ℝ (scalarHarmonicSubmodule n (k + 1)))), Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]


/-- **`Δ(|x|² ·)` is injective**, `n ≥ 1`: `Δ(|x|²q) = 0` forces `q = 0`, as
`⟨|x|²q, |x|²q⟩ = ⟨q, Δ(|x|²q)⟩` and the Fischer form is definite. -/
theorem eq_zero_of_scalarLaplacian_scalarRadiusSq_mul (hn : 0 < n) {q : MvPolynomial (Fin n) ℝ}
    (h : scalarLaplacian (scalarRadiusSq n * q) = 0) : q = 0 := by
  have h0 : scalarRadiusSq n * q = 0 := by
    rw [← fischerInner_self_eq_zero_iff, fischerInner_scalarRadiusSq_mul, h,
      fischerInner_zero_right]
  refine (mul_eq_zero.mp h0).resolve_left fun hr => ?_
  have he := congrArg (eval fun _ : Fin n => (1 : ℝ)) hr
  simp [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq] at he
  omega

@[deprecated (since := "2026-11-18")]
alias eq_zero_of_scalarLaplacian_scalarRadiusSquared_mul :=
  eq_zero_of_scalarLaplacian_scalarRadiusSq_mul

/-- **A right inverse of `Δ` in `|x|²P_d`**, `n ≥ 1`: every homogeneous `f` of degree `d` is
`Δ(|x|²u)` for a homogeneous `u` of degree `d`, `u = ∑ⱼ cⱼ⁻¹|x|^{2j}Hⱼ` from the harmonic Fischer
decomposition `f = ∑ⱼ |x|^{2j}Hⱼ`, `cⱼ = 2(j + 1)(2(d − 2j) + n + 2j)`. -/
theorem exists_isHomogeneous_scalarLaplacian_scalarRadiusSq_mul_eq (hn : 0 < n) {d : ℕ}
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    ∃ u : MvPolynomial (Fin n) ℝ, u.IsHomogeneous d ∧
      scalarLaplacian (scalarRadiusSq n * u) = f := by
  obtain ⟨H, hH, rfl⟩ := exists_scalarHarmonicFischer_decomposition hn hf
  set c : ℕ → ℝ := fun j => ((2 * (j + 1) * (2 * (d - 2 * j) + n + 2 * j) : ℕ) : ℝ) with hc
  have hc0 : ∀ j, c j ≠ 0 := fun j => by
    simp only [hc]
    exact_mod_cast (by positivity : 2 * (j + 1) * (2 * (d - 2 * j) + n + 2 * j) ≠ 0)
  have hr : (scalarRadiusSq n).IsHomogeneous 2 :=
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2
  refine ⟨∑ j ∈ Finset.range (d / 2 + 1), (c j)⁻¹ • (scalarRadiusSq n ^ j * H j), ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun j hj => ?_
    have hjd : 2 * j ≤ d := by have := Finset.mem_range.mp hj; omega
    have h := (hr.pow j).mul (hH j hj).1
    rw [show 2 * j + (d - 2 * j) = d by omega] at h
    rw [smul_eq_C_mul]
    exact h.C_mul _
  · rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_smul_comm, map_smul, ← mul_assoc, ← pow_succ',
      scalarLaplacian_scalarRadiusSq_pow_succ_mul j
        ((mem_scalarHarmonicSubmodule _).mpr (hH j hj)),
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (hc0 j), one_smul]

@[deprecated (since := "2026-11-18")]
alias exists_isHomogeneous_scalarLaplacian_scalarRadiusSquared_mul_eq :=
  exists_isHomogeneous_scalarLaplacian_scalarRadiusSq_mul_eq

/-- **The correction of [Del07, (2.3)], p. 1052**, `n ≥ 1`: for a solid harmonic `U` of degree `k`
there is exactly one homogeneous `u′` of degree `k − 1` in the spatial variables with
`Δₓ(x²u′) = ∂₀U(0, x)`, `x² = −|x|²`: `∂₀U(0, x)` is homogeneous of degree `k − 1`, and `Δ(|x|² ·)`
is onto and injective there. -/
theorem existsUnique_scalarLaplacian_neg_mul_eq_pderiv_none (hn : 1 ≤ n) {k : ℕ}
    {U : MvPolynomial (Option (Fin n)) ℝ} (hU : U ∈ solidHarmonicSubmodule n k) :
    ∃! u : MvPolynomial (Fin n) ℝ, u.IsHomogeneous (k - 1) ∧
      scalarLaplacian (-(∑ j, X j ^ 2) * u) =
        aeval (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X)
          (pderiv none U) := by
  set f := aeval (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X)
    (pderiv none U) with hf
  have hfh : f.IsHomogeneous (k - 1) := by
    have h := ((mem_solidHarmonicSubmodule.mp hU).1.pderiv (i := none)).aeval
      (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X) (n := 1)
      (fun v => by cases v <;> simp [isHomogeneous_zero, isHomogeneous_X])
    rwa [one_mul] at h
  obtain ⟨u, hu, hΔ⟩ := exists_isHomogeneous_scalarLaplacian_scalarRadiusSq_mul_eq
    (by omega) hfh
  refine ⟨-u, ⟨hu.neg, ?_⟩, ?_⟩
  · rw [neg_mul_neg]
    exact hΔ
  · rintro v ⟨-, hv⟩
    change scalarLaplacian (-(scalarRadiusSq n) * v) = f at hv
    have h0 : scalarLaplacian (scalarRadiusSq n * (-v - u)) = 0 := by
      rw [show scalarRadiusSq n * (-v - u) =
        -(scalarRadiusSq n) * v - scalarRadiusSq n * u by ring, map_sub, hv, hΔ, sub_self]
    have := eq_zero_of_scalarLaplacian_scalarRadiusSq_mul (by omega) h0
    linear_combination -this

/-- Along `x₀`, a polynomial has the derivative `∂₀`:
`(d/dt) p(t, x) = ∂₀p(t, x)`. -/
theorem hasDerivAt_eval_update_none (p : MvPolynomial (Option (Fin n)) ℝ)
    (y : Option (Fin n) → ℝ) (t : ℝ) :
    HasDerivAt (fun s => eval (Function.update y none s) p)
      (eval (Function.update y none t) (pderiv none p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p v hp =>
    have hX : HasDerivAt (fun s => Function.update y none s v)
        (if v = none then 1 else 0) t := by
      rcases v with _ | j
      · have e : (fun s => Function.update y none s none) = fun s => s := funext fun s => by simp
        simp only [e, ↓reduceIte]
        exact hasDerivAt_id' t
      · have e : (fun s => Function.update y none s (some j)) = fun _ => y (some j) :=
          funext fun s => by simp
        simp only [e, reduceCtorEq, ↓reduceIte]
        exact hasDerivAt_const t (y (some j))
    convert HasDerivAt.mul hp hX using 1
    · funext s
      simp
    · rcases v with _ | j <;> simp [Derivation.leibniz, pderiv_X] <;> ring

/-- `∫₀^{x₀}` vanishes at `x₀ = 0`. -/
theorem eval_update_none_zero_timePrimitive (p : MvPolynomial (Option (Fin n)) ℝ)
    (y : Option (Fin n) → ℝ) : eval (Function.update y none 0) (timePrimitive n p) = 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [timePrimitive_monomial, eval_monomial]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (i := none) ?_ ?_)
    · simp
    · simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

/-- **`timePrimitive` is the integral**: `(∫₀^{x₀} p)(y) = ∫₀^{y₀} p(t, y) dt`. -/
theorem eval_timePrimitive (p : MvPolynomial (Option (Fin n)) ℝ) (y : Option (Fin n) → ℝ) :
    eval y (timePrimitive n p) = ∫ t in (0 : ℝ)..y none, eval (Function.update y none t) p := by
  have hd := fun t => hasDerivAt_eval_update_none (timePrimitive n p) y t
  simp only [pderiv_none_timePrimitive] at hd
  have hc : Continuous fun t => eval (Function.update y none t) p :=
    continuous_iff_continuousAt.2 fun t => (hasDerivAt_eval_update_none p y t).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _),
    eval_update_none_zero_timePrimitive, sub_zero, Function.update_eq_self]

/-- `∫₀^{x₀}` raises the degree by one. -/
theorem isHomogeneous_timePrimitive {k : ℕ} {p : MvPolynomial (Option (Fin n)) ℝ}
    (hp : p.IsHomogeneous k) : (timePrimitive n p).IsHomogeneous (k + 1) := by
  rw [p.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [timePrimitive_monomial]
  refine isHomogeneous_monomial _ ?_
  rw [map_add, Finsupp.degree_single, Finsupp.degree_apply,
    ← hp.degree_eq_sum_deg_support hs]

/-- **The lift of [Del07, (2.3)], p. 1052**: for a solid harmonic `U` of degree `k` and the
correction `u′` (`existsUnique_scalarLaplacian_neg_mul_eq_pderiv_none`),
`H̃(x₀, x) = ∫₀^{x₀} U(t, x) dt − x²u′(x)` is a solid harmonic of degree `k + 1` with `∂₀H̃ = U`:
`ΔH̃ = ∫₀^{x₀} ΔU = 0` once `Δₓ(x²u′) = ∂₀U(0, x)`. -/
theorem exists_solidHarmonic_eq_timePrimitive_sub {k : ℕ} {U : MvPolynomial (Option (Fin n)) ℝ}
    (hU : U ∈ solidHarmonicSubmodule n k) {u : MvPolynomial (Fin n) ℝ}
    (hu : u.IsHomogeneous (k - 1))
    (hΔ : scalarLaplacian (-(∑ j, X j ^ 2) * u) =
      aeval (fun v : Option (Fin n) => Option.elim v (0 : MvPolynomial (Fin n) ℝ) X)
        (pderiv none U)) :
    ∃ H ∈ solidHarmonicSubmodule n (k + 1),
      (∀ y : Option (Fin n) → ℝ, eval y H =
        (∫ t in (0 : ℝ)..y none, eval (Function.update y none t) U) -
          eval (fun j => y (some j)) (-(∑ j, X j ^ 2) * u)) ∧
      pderiv none H = U := by
  obtain ⟨hUk, hUΔ⟩ := mem_solidHarmonicSubmodule.mp hU
  set w : MvPolynomial (Fin n) ℝ := -(∑ j, X j ^ 2) * u with hw
  change scalarLaplacian w = timeRestriction n (pderiv none U) at hΔ
  set H := timePrimitive n U - rename some w with hH
  have hpd : pderiv none H = U := by
    rw [hH, map_sub, pderiv_none_timePrimitive, pderiv_none_rename_some, sub_zero]
  -- `w` is homogeneous of degree `k + 1`, and `0` at `k = 0`
  have hwk : w.IsHomogeneous (k + 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hU0 : pderiv none U = 0 := by
        rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hUk
        rw [hUk, pderiv_C]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [hw, isHomogeneous_zero]
      · have h0 : scalarLaplacian (scalarRadiusSq n * u) = 0 := by
          have := hΔ
          rw [hU0, map_zero, hw, neg_mul, map_neg, neg_eq_zero] at this
          exact this
        rw [hw, eq_zero_of_scalarLaplacian_scalarRadiusSq_mul hn h0, mul_zero]
        exact isHomogeneous_zero _ _ _
    · have hr : (-(∑ j : Fin n, X j ^ 2 : MvPolynomial (Fin n) ℝ)).IsHomogeneous 2 :=
        (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_X_pow i 2).neg
      have h := hr.mul hu
      rwa [show 2 + (k - 1) = k + 1 by omega] at h
  have hlap : ∑ v, pderiv v (pderiv v H) = 0 := by
    have e2 : ∑ i : Fin n, pderiv (some i) (pderiv (some i) H) =
        timePrimitive n (∑ i : Fin n, pderiv (some i) (pderiv (some i) U)) -
          rename some (scalarLaplacian w) := by
      simp only [hH, map_sub, Finset.sum_sub_distrib, pderiv_some_timePrimitive,
        sum_pderiv_some_rename_some, map_sum]
    have hT := congrArg (timePrimitive n) hUΔ
    rw [Fintype.sum_option, map_add, map_zero] at hT
    rw [Fintype.sum_option, hpd, e2, hΔ, rename_timeRestriction]
    linear_combination hT
  refine ⟨H, mem_solidHarmonicSubmodule.mpr ⟨(isHomogeneous_timePrimitive hUk).sub hwk.rename_isHomogeneous,
    hlap⟩, fun y => ?_, hpd⟩
  rw [hH, map_sub, eval_timePrimitive, eval_rename]
  rfl

end CliffordAnalysis
