/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial
public import Mathlib.Analysis.Complex.Basic

/-!
# All polynomials as a direct sum of the layers `|x|^{2p} H_k`

Over `𝕜 = ℝ` or `ℂ`, the whole polynomial space is the internal direct sum

`𝕜[x₁, …, xₙ] = ⨁_{k, p} |x|^{2p} H_k`,

indexed by `(k, p) : ℕ × ℕ` (`harmonicLayer 𝕜 n (k, p)`): the layers are pairwise orthogonal
for the Hermitian Fischer form (different total degrees `k + 2p` by homogeneity, equal total
degree by `hermFischer_polyRadiusSq_pow_mul_eq_zero`), and every homogeneous component expands
in them (`exists_harmonic_expansion`).  This is [Bra10, (1)].

Over `ℂ` and for `n ≥ 2` every layer is nonzero: `(x₀ + i x₁)^k` is harmonic, since the linear
form `x₀ + i x₁` is isotropic (`polyLaplacian_pow_eq_zero_of_isotropic`).  For `n = 1` and
`k ≥ 2`, `H_k = 0`.

## Main results

* `iSupIndep_harmonicLayer`, `iSup_harmonicLayer`, `isInternal_harmonicLayer`: the direct sum;
  `harmonicLayer_degree`: degree by degree, `P_d = ⨁_{j ≤ ⌊d/2⌋} |x|^{2j} H_{d−2j}`.
* `polyLaplacian_pow_eq_zero_of_isotropic`: `Δ(ℓ^k) = 0` for a linear form `ℓ` with
  `∑ₐ (∂ₐℓ)² = 0`.
* `isotropicLinearForm_pow_mem_harmonicSubmodule`, `harmonicSubmodule_ne_bot`,
  `harmonicLayer_ne_bot`: over `ℂ`, `n ≥ 2`, `(x₀ + i x₁)^k ∈ H_k`, `H_k ≠ 0` and
  `|x|^{2p} H_k ≠ 0`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

variable {𝕜 : Type*} {n : ℕ}

/-! ### Isotropic linear forms -/

section CommRing

variable [CommRing 𝕜]

/-- **Powers of an isotropic linear form are harmonic**: if `ℓ` is homogeneous of degree one and
`∑ₐ (∂ₐℓ)² = 0`, then `Δ(ℓ^k) = 0`. -/
theorem polyLaplacian_pow_eq_zero_of_isotropic {ℓ : MvPolynomial (Fin n) 𝕜}
    (hℓ : ℓ.IsHomogeneous 1) (hiso : ∑ a, pderiv a ℓ * pderiv a ℓ = 0) (k : ℕ) :
    polyLaplacian 𝕜 n (ℓ ^ k) = 0 := by
  have hconst : ∀ a, pderiv a (pderiv a ℓ) = 0 := fun a =>
    pderiv_eq_zero_of_isHomogeneous_zero (hℓ.pderiv (i := a)) a
  have hterm : ∀ a, pderiv a (pderiv a (ℓ ^ k)) =
      ((k * (k - 1) : ℕ) : MvPolynomial (Fin n) 𝕜) * ℓ ^ (k - 2) *
        (pderiv a ℓ * pderiv a ℓ) := by
    intro a
    simp only [Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Derivation.leibniz,
      hconst, zero_add, Derivation.map_natCast, mul_zero]
    rw [Nat.sub_sub, show 1 + 1 = 2 from rfl]
    push_cast
    ring
  rw [polyLaplacian_apply, Finset.sum_congr rfl fun a _ => hterm a, ← Finset.mul_sum, hiso,
    mul_zero]

end CommRing

/-! ### The layers -/

section RCLike

variable [RCLike 𝕜]

variable (𝕜 n) in
/-- The layer `|x|^{2p} H_k` of index `(k, p)`. -/
def harmonicLayer (i : ℕ × ℕ) : Submodule 𝕜 (MvPolynomial (Fin n) 𝕜) :=
  (harmonicSubmodule 𝕜 n i.1).map (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n ^ i.2))

/-- Membership in a layer; true by `Iff.rfl`. -/
theorem mem_harmonicLayer {i : ℕ × ℕ} {p : MvPolynomial (Fin n) 𝕜} :
    p ∈ harmonicLayer 𝕜 n i ↔ ∃ h ∈ harmonicSubmodule 𝕜 n i.1, polyRadiusSq 𝕜 n ^ i.2 * h = p :=
  Iff.rfl

/-- The layer `(k, p)` lies in degree `k + 2p`. -/
theorem harmonicLayer_le_homogeneousSubmodule (i : ℕ × ℕ) :
    harmonicLayer 𝕜 n i ≤ homogeneousSubmodule (Fin n) 𝕜 (i.1 + 2 * i.2) := by
  rintro _ ⟨h, hh, rfl⟩
  exact (mem_homogeneousSubmodule _ _).mpr
    (polyRadiusSq_pow_mul_isHomogeneous _ (mem_harmonicSubmodule.mp hh).1)

/-- Distinct layers are orthogonal for the Hermitian Fischer form. -/
theorem hermFischer_eq_zero_of_mem_harmonicLayer {i j : ℕ × ℕ} (hij : i ≠ j)
    {u w : MvPolynomial (Fin n) 𝕜} (hu : u ∈ harmonicLayer 𝕜 n i)
    (hw : w ∈ harmonicLayer 𝕜 n j) : hermFischer u w = 0 := by
  by_cases hdeg : i.1 + 2 * i.2 = j.1 + 2 * j.2
  · obtain ⟨h, hh, rfl⟩ := hu
    obtain ⟨h', hh', rfl⟩ := hw
    have h2 : j.2 ≠ i.2 := fun h2 => hij (Prod.ext (by omega) h2.symm)
    exact hermFischer_polyRadiusSq_pow_mul_eq_zero hh hh' h2
  · exact weightedFischer_eq_zero_of_isHomogeneous _
      ((mem_homogeneousSubmodule _ _).mp (harmonicLayer_le_homogeneousSubmodule i hu))
      ((mem_homogeneousSubmodule _ _).mp (harmonicLayer_le_homogeneousSubmodule j hw)) hdeg

/-- **The layers are independent.** -/
theorem iSupIndep_harmonicLayer : iSupIndep (harmonicLayer 𝕜 n) :=
  iSupIndep_of_orthogonal (hermFischerForm 𝕜 n) (fun v h => (hermFischer_self_eq_zero_iff v).mp h)
    _ fun _ _ hij _ hu _ hw => hermFischer_eq_zero_of_mem_harmonicLayer hij hu hw

/-- **The layers span**: every polynomial is a finite sum of elements of the layers. -/
theorem iSup_harmonicLayer : ⨆ i, harmonicLayer 𝕜 n i = ⊤ := by
  refine eq_top_iff.mpr fun P _ => ?_
  rw [← sum_homogeneousComponent P]
  refine Submodule.sum_mem _ fun d _ => ?_
  obtain ⟨H, hH, hsum⟩ := exists_harmonic_expansion (homogeneousComponent_mem d P)
  rw [hsum]
  exact Submodule.sum_mem _ fun j hj =>
    Submodule.mem_iSup_of_mem ((d - 2 * j, j) : ℕ × ℕ) ⟨H j, hH j hj, rfl⟩

/-- **`𝕜[x] = ⨁_{k,p} |x|^{2p} H_k`** [Bra10, (1)], as an internal direct sum. -/
theorem isInternal_harmonicLayer : DirectSum.IsInternal (harmonicLayer 𝕜 n) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_harmonicLayer, iSup_harmonicLayer⟩

/-- **`P_d = ⨁_{j ≤ ⌊d/2⌋} |x|^{2j} H_{d−2j}`**, degree by degree [BDS10, §3]: the layers
`(d − 2j, j)` are independent and span the homogeneous polynomials of degree `d`. Over `ℝ` and for
`n > 0` this is `ClassicalAnalysis.scalarFischer_internal_directSum`
(`CliffordAnalysis/Scalar/FischerDirectSum.lean`), whose pieces `radialHarmonicPiece n d j` are
`harmonicLayer ℝ n (d − 2j, j)` (`scalarHarmonicSubmodule_eq_harmonicSubmodule`). -/
theorem harmonicLayer_degree (d : ℕ) :
    iSupIndep (fun j : Fin (d / 2 + 1) => harmonicLayer 𝕜 n (d - 2 * (j : ℕ), (j : ℕ))) ∧
      ⨆ j : Fin (d / 2 + 1), harmonicLayer 𝕜 n (d - 2 * (j : ℕ), (j : ℕ)) =
        homogeneousSubmodule (Fin n) 𝕜 d := by
  refine ⟨iSupIndep_harmonicLayer.comp (f := fun j : Fin (d / 2 + 1) =>
      ((d - 2 * (j : ℕ), (j : ℕ)) : ℕ × ℕ)) fun a b h => Fin.ext (congrArg Prod.snd h),
    le_antisymm (iSup_le fun j => ?_) fun p hp => ?_⟩
  · have hj : d - 2 * (j : ℕ) + 2 * (j : ℕ) = d := by have := j.2; omega
    simpa [hj] using harmonicLayer_le_homogeneousSubmodule (𝕜 := 𝕜) (n := n)
      ((d - 2 * (j : ℕ), (j : ℕ)) : ℕ × ℕ)
  · obtain ⟨H, hH, rfl⟩ := exists_harmonic_expansion hp
    exact Submodule.sum_mem _ fun j hj => Submodule.mem_iSup_of_mem
      (⟨j, Finset.mem_range.mp hj⟩ : Fin (d / 2 + 1)) ⟨H j, hH j hj, rfl⟩

/-- In the plane, `dim H_k ≤ 2`. -/
theorem finrank_harmonicSubmodule_two_le (k : ℕ) :
    Module.finrank 𝕜 (harmonicSubmodule 𝕜 2 k) ≤ 2 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [harmonicSubmodule_eq_of_lt_two hk, finrank_homogeneousSubmodule]
    interval_cases k <;> simp
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := finrank_harmonicSubmodule_add_two (𝕜 := 𝕜) (n := 2) (by norm_num) j
    rw [finrank_homogeneousSubmodule, finrank_homogeneousSubmodule,
      show 2 + j - 1 = j + 1 by omega, show 2 + (j + 2) - 1 = j + 2 + 1 by omega,
      Nat.choose_succ_self_right, Nat.choose_succ_self_right] at h
    omega

end RCLike

/-! ### Nonzero layers over `ℂ` -/

/-- The isotropic linear form `x₀ + i x₁` on `ℂⁿ`, `n ≥ 2`. -/
def isotropicLinearForm (hn : 2 ≤ n) : MvPolynomial (Fin n) ℂ :=
  X ⟨0, by omega⟩ + C Complex.I * X ⟨1, hn⟩

/-- `x₀ + i x₁` is homogeneous of degree one. -/
theorem isHomogeneous_isotropicLinearForm (hn : 2 ≤ n) :
    (isotropicLinearForm hn).IsHomogeneous 1 := by
  have h := (isHomogeneous_C (Fin n) Complex.I).mul (isHomogeneous_X ℂ (⟨1, hn⟩ : Fin n))
  exact (isHomogeneous_X ℂ _).add (by simpa using h)

/-- The derivatives of `x₀ + i x₁` are the constants `1`, `i`, `0`. -/
theorem pderiv_isotropicLinearForm (hn : 2 ≤ n) (a : Fin n) :
    pderiv a (isotropicLinearForm hn) =
      C ((if a = ⟨0, by omega⟩ then 1 else 0) + if a = ⟨1, hn⟩ then Complex.I else 0) := by
  simp only [isotropicLinearForm, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
  by_cases h0 : a = ⟨0, by omega⟩ <;> by_cases h1 : a = ⟨1, hn⟩ <;>
    simp [h0, h1, Fin.ext_iff]

/-- `x₀ + i x₁` is isotropic: `∑ₐ (∂ₐℓ)² = 1 + i² = 0`. -/
theorem isotropicLinearForm_isotropic (hn : 2 ≤ n) :
    ∑ a, pderiv a (isotropicLinearForm hn) * pderiv a (isotropicLinearForm hn) = 0 := by
  simp only [pderiv_isotropicLinearForm, ← map_mul, ← map_sum]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  rw [← C_0]
  congr 1
  simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    one_mul, mul_one]
  simp [Finset.sum_ite_eq', h01, Ne.symm h01, Complex.I_mul_I]

/-- `x₀ + i x₁ ≠ 0`. -/
theorem isotropicLinearForm_ne_zero (hn : 2 ≤ n) : isotropicLinearForm hn ≠ 0 := by
  intro h
  have := congrArg (pderiv ⟨0, by omega⟩) h
  rw [pderiv_isotropicLinearForm, map_zero] at this
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, hn⟩ := by simp [Fin.ext_iff]
  simp [h01] at this

/-- **`(x₀ + i x₁)^k` is a harmonic polynomial of degree `k`** on `ℂⁿ`, `n ≥ 2`. -/
theorem isotropicLinearForm_pow_mem_harmonicSubmodule (hn : 2 ≤ n) (k : ℕ) :
    isotropicLinearForm hn ^ k ∈ harmonicSubmodule ℂ n k :=
  mem_harmonicSubmodule.mpr ⟨by simpa using (isHomogeneous_isotropicLinearForm hn).pow k,
    polyLaplacian_pow_eq_zero_of_isotropic (isHomogeneous_isotropicLinearForm hn)
      (isotropicLinearForm_isotropic hn) k⟩

/-- **`H_k ≠ 0`** on `ℂⁿ`, `n ≥ 2`. (For `n = 1` and `k ≥ 2`, `H_k = 0`.) -/
theorem harmonicSubmodule_ne_bot (hn : 2 ≤ n) (k : ℕ) : harmonicSubmodule ℂ n k ≠ ⊥ :=
  fun h => pow_ne_zero k (isotropicLinearForm_ne_zero hn)
    ((Submodule.mem_bot ℂ).mp (h ▸ isotropicLinearForm_pow_mem_harmonicSubmodule hn k))

/-- **Every layer `|x|^{2p} H_k` is nonzero** on `ℂⁿ`, `n ≥ 2`. -/
theorem harmonicLayer_ne_bot (hn : 2 ≤ n) (i : ℕ × ℕ) : harmonicLayer ℂ n i ≠ ⊥ := by
  intro h
  have hmem : polyRadiusSq ℂ n ^ i.2 * isotropicLinearForm hn ^ i.1 ∈ harmonicLayer ℂ n i :=
    ⟨_, isotropicLinearForm_pow_mem_harmonicSubmodule hn i.1, rfl⟩
  rw [h, Submodule.mem_bot] at hmem
  exact mul_ne_zero (pow_ne_zero _ (polyRadiusSq_ne_zero (by omega)))
    (pow_ne_zero _ (isotropicLinearForm_ne_zero hn)) hmem

end ClassicalAnalysis
