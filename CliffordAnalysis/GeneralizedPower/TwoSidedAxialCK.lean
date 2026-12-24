/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialPolynomial

/-!
# Homogeneous two-sided monogenic polynomials in `ℝ^{m+1}`

[PSS17b, §2, pp. 8–10], for CK polynomials (`CKPolynomial m`, the variables `x₀, x₁, …, xₘ`);
`F` is two-sided monogenic when `ckDirac F = 0` and `ckRightDirac F = 0`.

* `ckRightDirac_ckExtension`, `ckRightDirac_ckExtension_eq_zero_iff` — **Remark 2**: the CK
  extension of `g` is two-sided monogenic exactly when `∂ₓ g = g ∂ₓ`
  (`(∂ₓ₀ + ∂ₓ)ʳ CK[g] = CK[g ∂ₓ − ∂ₓ g]`); `eq_ckExtension_of_twoSided` — a two-sided monogenic
  polynomial is the CK extension of its restriction, which satisfies `∂ₓ g = g ∂ₓ`;
* `exists_eq_ckExtension_twoSidedAxialSum` — **Theorem 3**: a homogeneous two-sided monogenic CK
  polynomial of degree `k` is `CK[S_k + ∑_{n odd} |x|ⁿ⁻¹(x S_{k−n} + S_{k−n} x) +
  ∑_{n ≥ 2 even} ∑_ℓ (λ_{n,ℓ}|x|ⁿ[S_{k−n}]_ℓ + |x|ⁿ⁻² x [S_{k−n}]_ℓ x)]` with
  `S_n ∈ M_l(n) ∩ M_r(n)`, `λ_{n,ℓ} = −(2k + m − n − μ_ℓ)/n`;
* `mem_span_twoSidedAxialCK` — **Corollary 1**: every such polynomial is a finite sum of the CK
  extensions of the polynomials (17) (`twoSidedAxialCK m`), the family including `n = 0` of the
  first kind as `CK[Pₖ,ₗ] = Pₖ,ₗ`; `ckDirac_of_mem_twoSidedAxialCK`,
  `ckRightDirac_of_mem_twoSidedAxialCK` — each of them is two-sided monogenic;
* `polyGradeProj_eq_self_iff` — `[P]_ℓ = P` exactly when `P` takes `ℓ`-vector values.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### Remark 2 -/

private theorem ckExtension_sub (f g : CliffordPolynomial m) :
    ckExtension (f - g) = ckExtension f - ckExtension g := by
  simpa only [ckExtensionRealLinearMap_apply] using
    map_sub (ckExtensionRealLinearMap (n := m)) f g

private theorem ckExtension_sum {ι : Type*} (s : Finset ι) (f : ι → CliffordPolynomial m) :
    ckExtension (∑ i ∈ s, f i) = ∑ i ∈ s, ckExtension (f i) := by
  simpa only [ckExtensionRealLinearMap_apply] using
    map_sum (ckExtensionRealLinearMap (n := m)) f s

/-- **[PSS17b, Remark 2, p. 8]**: `CK[g] (∂ₓ₀ + ∂ₓ) = CK[g ∂ₓ − ∂ₓ g]`. -/
theorem ckRightDirac_ckExtension (g : CliffordPolynomial m) :
    ckRightDirac (ckExtension g) = ckExtension (polynomialRightDirac g - polynomialDirac g) := by
  rw [ckRightDirac, ckTimeDerivative_ckExtension, ckExtension_sub, polynomialRightDirac_eq_sum,
    ckExtension_sum]
  simp only [ckSpatialPartialDerivative_ckExtension, ← ckExtension_ckRightMul]
  abel

/-- **[PSS17b, Remark 2, p. 8]**: `CK[g]` is two-sided monogenic exactly when `∂ₓ g = g ∂ₓ`. -/
theorem ckRightDirac_ckExtension_eq_zero_iff (g : CliffordPolynomial m) :
    ckRightDirac (ckExtension g) = 0 ↔ polynomialDirac g = polynomialRightDirac g := by
  rw [ckRightDirac_ckExtension]
  constructor
  · intro h
    have := congrArg ckBoundaryEval h
    rw [ckBoundaryEval_ckExtension, map_zero, sub_eq_zero] at this
    exact this.symm
  · intro h
    rw [h, sub_self, ckExtension_zero]

/-- **[PSS17b, Remark 2, p. 8]**: a two-sided monogenic CK polynomial is the CK extension of its
restriction `g` to `x₀ = 0`, and `∂ₓ g = g ∂ₓ`. -/
theorem eq_ckExtension_of_twoSided {F : CKPolynomial m} (hF : ckDirac F = 0)
    (hFr : ckRightDirac F = 0) :
    F = ckExtension (ckBoundaryEval F) ∧
      polynomialDirac (ckBoundaryEval F) = polynomialRightDirac (ckBoundaryEval F) := by
  have e := ckExtension_unique (ckBoundaryEval F) F hF rfl
  refine ⟨e, (ckRightDirac_ckExtension_eq_zero_iff _).1 ?_⟩
  rw [← e]
  exact hFr

/-! ### Theorem 3 -/

/-- **[PSS17b, Theorem 3, p. 8]**: for `m ≥ 1`, a homogeneous two-sided monogenic CK polynomial
`M` of degree `k` is `CK[twoSidedAxialSum m k S]` for some `S_n ∈ M_l(n) ∩ M_r(n)`, `n ≤ k`. -/
theorem exists_eq_ckExtension_twoSidedAxialSum (hm : 0 < m) {k : ℕ} {M : CKPolynomial m}
    (hMk : M ∈ homogeneousCKSubmodule m k) (hM : ckDirac M = 0) (hMr : ckRightDirac M = 0) :
    ∃ S : ℕ → CliffordPolynomial m,
      (∀ n ≤ k, S n ∈ homogeneousTwoSidedMonogenicSubmodule m n) ∧
        M = ckExtension (twoSidedAxialSum m k S) := by
  obtain ⟨e, hL⟩ := eq_ckExtension_of_twoSided hM hMr
  obtain ⟨S, hS, hg⟩ := exists_eq_twoSidedAxialSum hm (ckBoundaryEval_mem_homogeneous hMk) hL
  exact ⟨S, hS, e.trans (congrArg ckExtension hg)⟩

/-! ### Corollary 1 -/

/-- `[P]_ℓ = P` exactly when `P` takes `ℓ`-vector values. -/
theorem polyGradeProj_eq_self_iff {l : ℕ} {P : CliffordPolynomial m} :
    polyGradeProj m l P = P ↔ ∀ x, cliffordPolynomialRealize m P x ∈ euclideanGrade m l := by
  constructor
  · intro h x
    exact cliffordPolynomialRealize_mem_euclideanGrade (h ▸ polyGradeProj_mem l P) x
  · intro h
    apply cliffordPolynomialRealize_injective m
    funext x
    rw [polyGradeProj, cliffordPolynomialRealize_polyCoeffMap_apply, gradeProj_of_mem (h x)]

/-- **The axial two-sided monogenic polynomials (17)** [PSS17b, Corollary 1, p. 10]: the CK
extensions of `twoSidedAxialPolynomials m` — `CK[Pₖ,ₗ]`,
`CK[αₙ,ₗ |x|²ⁿ Pₖ,ₗ + |x|²ⁿ⁻² x Pₖ,ₗ x]` (`n ≥ 1`) and `CK[|x|²ⁿ (x Pₖ,ₗ + Pₖ,ₗ x)]`. -/
def twoSidedAxialCK (m : ℕ) : Set (CKPolynomial m) :=
  ckExtension '' twoSidedAxialPolynomials m

/-- **[PSS17b, Corollary 1, p. 10]**: for `m ≥ 1`, every homogeneous two-sided monogenic CK
polynomial is a finite sum of the polynomials (17). -/
theorem mem_span_twoSidedAxialCK (hm : 0 < m) {k : ℕ} {M : CKPolynomial m}
    (hMk : M ∈ homogeneousCKSubmodule m k) (hM : ckDirac M = 0) (hMr : ckRightDirac M = 0) :
    M ∈ Submodule.span ℝ (twoSidedAxialCK m) := by
  obtain ⟨S, hS, rfl⟩ := exists_eq_ckExtension_twoSidedAxialSum hm hMk hM hMr
  have h := Submodule.mem_map_of_mem (f := (ckExtensionRealLinearMap (n := m)))
    (twoSidedAxialSum_mem_span hS)
  rw [Submodule.map_span, ckExtensionRealLinearMap_apply] at h
  convert h using 2
  ext F
  simp only [twoSidedAxialCK, Set.mem_image, ckExtensionRealLinearMap_apply]

/-- The polynomials (17) satisfy `∂ₓ g = g ∂ₓ`. -/
theorem polynomialDirac_of_mem_twoSidedAxialPolynomials {g : CliffordPolynomial m}
    (hg : g ∈ twoSidedAxialPolynomials m) : polynomialDirac g = polynomialRightDirac g := by
  obtain ⟨d, l, P, hP, hl, rfl | ⟨n, hn, rfl⟩ | ⟨n, rfl⟩⟩ := hg
  · have h := (mem_homogeneousTwoSidedMonogenicSubmodule _).1
      (mem_homogeneousTwoSidedMonogenicSubmodule_of_mem_hodgeDeRham (mem_hodgeDeRhamSubmodule_iff_monogenic_grade.2 ⟨hP, hl⟩))
    exact h.2.1.trans h.2.2.symm
  · exact polynomialDirac_twoSidedAxialEven hP hl hn
  · exact polynomialDirac_twoSidedAxialOdd hP hl n

/-- **The polynomials (17) are left monogenic** [PSS17b, Corollary 1, p. 10]. -/
theorem ckDirac_of_mem_twoSidedAxialCK {F : CKPolynomial m} (hF : F ∈ twoSidedAxialCK m) :
    ckDirac F = 0 := by
  obtain ⟨g, -, rfl⟩ := hF
  exact ckDirac_ckExtension g

/-- **The polynomials (17) are right monogenic** [PSS17b, Corollary 1, p. 10], by Remark 2. -/
theorem ckRightDirac_of_mem_twoSidedAxialCK {F : CKPolynomial m} (hF : F ∈ twoSidedAxialCK m) :
    ckRightDirac F = 0 := by
  obtain ⟨g, hg, rfl⟩ := hF
  exact (ckRightDirac_ckExtension_eq_zero_iff g).2
    (polynomialDirac_of_mem_twoSidedAxialPolynomials hg)

end CliffordAnalysis
