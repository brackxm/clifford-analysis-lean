/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CK.ConjugatePotential
public import CliffordAnalysis.CK.RieszBasis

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

end CliffordAnalysis
