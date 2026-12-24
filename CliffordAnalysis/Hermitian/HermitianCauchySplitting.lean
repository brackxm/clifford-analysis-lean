/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.IntegralRepresentation
public import ClassicalAnalysis.DiracWeyl.HermitianSqueeze

/-!
# The splitting of the Hermitean Cauchy integral formula by spinor degree

[BDeSLS20, §3, pp. 7–10] (F. Brackx, H. De Schepper, R. Lávička, V. Souček, *The Cauchy integral
formula in Hermitian, quaternionic and osp(4|2) Clifford analysis*). On a smooth domain `Γ⁺` of
`ℝ^{2n}` (`D : SmoothDomain (n + 1 + n + 1)`, the paper's `n` being `n + 1`), with the Hermitean
Cauchy integral of [BDKDeSPS09] (`Hermitian/MatrixCauchy.lean`, `Hermitian/HermitianStokes.lean`)
and the spin-Euler element `β = Σⱼ𝔣ⱼ†𝔣ⱼ` of `ℂ_{2n}` (`CliffordGens.spinElt`), whose eigenvalue
acting on the left is the spinor degree:

* **the commutators with `β`** (pp. 8–9): `βZ = Zβ − Z`, `βZ† = Z†β + Z†`, the same for `𝓔`, `𝓔†`
  (`spinElt_mul_hermKernel`, `spinElt_mul_hermKernelDagger`) and `βdσ_Z = dσ_Zβ + dσ_Z`,
  `βdσ_{Z†} = dσ_{Z†}β − dσ_{Z†}`; so `𝓔dσ_Z` and `𝓔†dσ_{Z†}` commute with `β`, while
  `β𝓔dσ_{Z†} = 𝓔dσ_{Z†}β − 2𝓔dσ_{Z†}` and `β𝓔†dσ_Z = 𝓔†dσ_Zβ + 2𝓔†dσ_Z`: on values of degree `r`
  the integrands of (12) keep the degree, those of (15) and (16) have the degrees `r − 2`, `r + 2`
  (`spinElt_mul_hermKernel_hermSurface_mul_of_eigen` and its three siblings);
* **`∂_Z` raises and `∂_{Z†}` lowers the degree by one** (p. 8): `∂_Z = ½Σₖ Z†(eₖ)∂ₖ` and
  `∂_{Z†} = ½Σₖ Z(eₖ)∂ₖ` (`hDiracZ_eq_sum`, `hDiracZDagger_eq_sum`), so
  `∂_Z(βg) = (β − 1)∂_Z g` and `∂_{Z†}(βg) = (β + 1)∂_{Z†}g` (`hDiracZ_spinElt_mul`,
  `hDiracZDagger_spinElt_mul`); left multiplication by `β` preserves h-monogenicity
  (`hMonogenic_spinElt_mul`); for a function of degree `r` monogenicity and h-monogenicity coincide
  (`cDirac_eq_zero_iff_of_eigen`);
* **Proposition 1** (p. 9): for `g` h-monogenic in `Γ⁺` and `C¹` near `closure Γ⁺`, the Cauchy
  formula (12) (`hermCauchy_split`) and the two separate identities (15)
  `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} g = 0` (`hIntegral_hermKernel_hermSurfaceDagger_eq_zero`) and (16)
  `∫_{∂Γ} 𝓔†(X − Y) dσ_Z g = 0` (`hIntegral_hermKernelDagger_hermSurface_eq_zero`), for `Y` in
  `Γ⁺` and in `Γ⁻`; the proof is the paper's degree argument in the form: the second entry
  `−A(g) + B(g) = 0` of the Hermitean Cauchy formula, `A`, `B` the integrals of (15), (16), holds
  for `g` and for `βg`, and `A(βg) = (β + 2)A(g)`, `B(βg) = (β − 2)B(g)`;
* **Lemma 1** (p. 13): (12), (15), (16) for `g = 1` (`hermCauchy_one`);
* **Example 1** (p. 16), (23)–(24): for `g = F 𝔣₁† ⋯ 𝔣ₙ† I`, `F` holomorphic, `dσ_Z g = 0` and
  (12), (15) become `(−1)^{n(n+1)/2}(2i)ⁿ g(Y) = −∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} g` and
  `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} g = 0` (`hermCauchy_topSpinor`).

Departures from the paper:

* the paper's spinor-valued `g` is any `ℂ_{2n}`-valued `g` here (Remark 3 of the paper says this is
  without loss of generality); the homogeneous parts `𝕊_r` are replaced by the eigenspaces of left
  multiplication by `β`, and Proposition 1 is proved without decomposing `g` into homogeneous parts;
  "degree `r`" of a value `a` is `βa = ra`;
* normalizations: the library's `dσ_Z = −¼(−1)^{n(n+1)/2}(2i)ⁿ(ν − iν|) dS` and
  `dσ_{Z†} = −¼(−1)^{n(n+1)/2}(2i)ⁿ(ν + iν|) dS` ([BDKDeSPS09]) are constant multiples of the
  paper's `dσ_z = (−i)ⁿ2^{n−1}π⁻[dσ_X]` and `dσ_{z†}`, with the opposite relative sign of
  `dσ_{z†}`; the paper's `(1/(−2i)ⁿ)∫(E dσ_z + E† dσ_{z†})` is `(1/c)∫(𝓔dσ_Z − 𝓔†dσ_{Z†})` with
  `c = (−1)^{n(n+1)/2}(2i)ⁿ` (`hermConst`); the kernel is evaluated at `X − Y` (`𝓔(Z − V)` of
  [BDKDeSPS09]) with `X` on `∂Γ`, `Y` the interior point;
* in the library `∂_X = 2(∂_{Z†} − ∂_Z)` (`cDirac_eq_zero_and_iff`), the paper's p. 8 has
  `∂ = 2(∂_z − ∂_{z†})`; the raising operator is the library's `∂_Z` (coefficients in the span of
  the `𝔣ⱼ†`) as for the paper's `∂_z`;
* p. 10: the kernel `K = ∂_Z𝓔 = −∂_{Z†}𝓔†` off the origin is defined and the second equality
  proved (`hermKernelK`, `hermKernelK_eq`); its closed form and the identities
  `∫ K dσ_z g = 0 = ∫ K dσ_{z†} g` (differentiation of (12) under the integral sign) are in
  `Hermitian/HermitianCauchyKernelK.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝔖" => complexEucGens (n + 1 + (n + 1))
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1 + n + 1))
local notation "𝛃" => CliffordGens.spinElt (complexEucGens (n + 1 + (n + 1)))

/-! ## The commutators with `β` -/

/-- **`βZ = Zβ − Z`**: `Z = Σⱼ zⱼ𝔣ⱼ` lowers the spinor degree by one. -/
theorem spinElt_mul_hermZ (x : 𝔼) : 𝛃 * hermZ x = hermZ x * 𝛃 - hermZ x := by
  rw [hermZ_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    CliffordGens.spinElt_mul_witt, smul_sub, Finset.sum_sub_distrib]

/-- **`βZ† = Z†β + Z†`**: `Z† = Σⱼ zⱼᶜ𝔣ⱼ†` raises the spinor degree by one. -/
private theorem spinElt_mul_hermZDagger (x : 𝔼) :
    𝛃 * hermZDagger x = hermZDagger x * 𝛃 + hermZDagger x := by
  rw [hermZDagger_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    CliffordGens.spinElt_mul_wittDagger, smul_add, Finset.sum_add_distrib]

/-- **`[β, 𝓔] = −𝓔`** [BDeSLS20, p. 8]. -/
theorem spinElt_mul_hermKernel (x : 𝔼) : 𝛃 * hermKernel x = hermKernel x * 𝛃 - hermKernel x := by
  rw [hermKernel_eq, mul_smul_comm, smul_mul_assoc, spinElt_mul_hermZ, smul_sub]

/-- **`[β, 𝓔†] = 𝓔†`** [BDeSLS20, p. 8]. -/
theorem spinElt_mul_hermKernelDagger (x : 𝔼) :
    𝛃 * hermKernelDagger x = hermKernelDagger x * 𝛃 + hermKernelDagger x := by
  rw [hermKernelDagger_eq, mul_smul_comm, smul_mul_assoc, spinElt_mul_hermZDagger, smul_add]

/-- **`dσ_Z = ½(−1)^{n(n+1)/2}(2i)ⁿ Z†(ν) dS`**. -/
private theorem hermSurface_eq_smul_hermZDagger (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurface D ζ = (hermConst n / 2) • hermZDagger (𝔢 (D.normal ζ)) := by
  rw [hermSurface, rotNormal, spinAd_sJSpin, cliffordNormal, hermZDagger, smul_smul]
  change (_ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ι (𝔢 (D.normal ζ)) -
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι (𝔢 (D.normal ζ))))) = _
  congr 1; ring

/-- **`dσ_{Z†} = −½(−1)^{n(n+1)/2}(2i)ⁿ Z(ν) dS`**. -/
private theorem hermSurfaceDagger_eq_smul_hermZ (D : SmoothDomain (n + 1 + n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    hermSurfaceDagger D ζ = (-(hermConst n / 2)) • hermZ (𝔢 (D.normal ζ)) := by
  rw [hermSurfaceDagger, rotNormal, spinAd_sJSpin, cliffordNormal, hermZ, smul_smul]
  change (_ : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] ι (𝔢 (D.normal ζ)) +
    Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] cliffordJ (n + 1) (ι (𝔢 (D.normal ζ))))) = _
  congr 1; ring

variable (D : SmoothDomain (n + 1 + n + 1))

/-- **`[β, dσ_Z] = dσ_Z`** [BDeSLS20, p. 8]. -/
theorem spinElt_mul_hermSurface (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * hermSurface D ζ = hermSurface D ζ * 𝛃 + hermSurface D ζ := by
  rw [hermSurface_eq_smul_hermZDagger, mul_smul_comm, smul_mul_assoc, spinElt_mul_hermZDagger,
    smul_add]

/-- **`[β, dσ_{Z†}] = −dσ_{Z†}`** [BDeSLS20, p. 8]. -/
theorem spinElt_mul_hermSurfaceDagger (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * hermSurfaceDagger D ζ = hermSurfaceDagger D ζ * 𝛃 - hermSurfaceDagger D ζ := by
  rw [hermSurfaceDagger_eq_smul_hermZ, mul_smul_comm, smul_mul_assoc, spinElt_mul_hermZ, smul_sub]

/-- **`𝓔 dσ_Z` commutes with `β`** (degree `0`). -/
private theorem spinElt_mul_hermKernel_mul_hermSurface (x : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernel x * hermSurface D ζ) = hermKernel x * hermSurface D ζ * 𝛃 := by
  rw [← mul_assoc, spinElt_mul_hermKernel, sub_mul, mul_assoc, spinElt_mul_hermSurface]
  simp only [mul_add, mul_assoc]; abel

/-- **`𝓔† dσ_{Z†}` commutes with `β`** (degree `0`). -/
private theorem spinElt_mul_hermKernelDagger_mul_hermSurfaceDagger (x : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernelDagger x * hermSurfaceDagger D ζ) =
      hermKernelDagger x * hermSurfaceDagger D ζ * 𝛃 := by
  rw [← mul_assoc, spinElt_mul_hermKernelDagger, add_mul, mul_assoc, spinElt_mul_hermSurfaceDagger]
  simp only [mul_sub, mul_assoc]; abel

/-- **`β 𝓔 dσ_{Z†} = 𝓔 dσ_{Z†} β − 2𝓔 dσ_{Z†}`** (degree `−2`). -/
theorem spinElt_mul_hermKernel_mul_hermSurfaceDagger (x : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernel x * hermSurfaceDagger D ζ) =
      hermKernel x * hermSurfaceDagger D ζ * 𝛃 -
        (2 : ℂ) • (hermKernel x * hermSurfaceDagger D ζ) := by
  rw [← mul_assoc, spinElt_mul_hermKernel, sub_mul, mul_assoc, spinElt_mul_hermSurfaceDagger,
    two_smul]
  simp only [mul_sub, mul_assoc]; abel

/-- **`β 𝓔† dσ_Z = 𝓔† dσ_Z β + 2𝓔† dσ_Z`** (degree `+2`). -/
theorem spinElt_mul_hermKernelDagger_mul_hermSurface (x : 𝔼)
    (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernelDagger x * hermSurface D ζ) =
      hermKernelDagger x * hermSurface D ζ * 𝛃 +
        (2 : ℂ) • (hermKernelDagger x * hermSurface D ζ) := by
  rw [← mul_assoc, spinElt_mul_hermKernelDagger, add_mul, mul_assoc, spinElt_mul_hermSurface,
    two_smul]
  simp only [mul_add, mul_assoc]; abel

/-- **The degrees of the four products** [BDeSLS20, pp. 8–9]: `𝓔 dσ_Z` and `𝓔† dσ_{Z†}` commute
with `β`, `𝓔 dσ_{Z†}` lowers and `𝓔† dσ_Z` raises the degree by two. -/
theorem spinElt_mul_hermKernel_products (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernel x * hermSurface D ζ) = hermKernel x * hermSurface D ζ * 𝛃 ∧
      𝛃 * (hermKernelDagger x * hermSurfaceDagger D ζ) =
        hermKernelDagger x * hermSurfaceDagger D ζ * 𝛃 ∧
      𝛃 * (hermKernel x * hermSurfaceDagger D ζ) =
        hermKernel x * hermSurfaceDagger D ζ * 𝛃 - (2 : ℂ) • (hermKernel x * hermSurfaceDagger D ζ) ∧
      𝛃 * (hermKernelDagger x * hermSurface D ζ) =
        hermKernelDagger x * hermSurface D ζ * 𝛃 + (2 : ℂ) • (hermKernelDagger x * hermSurface D ζ) :=
  ⟨spinElt_mul_hermKernel_mul_hermSurface D x ζ,
    spinElt_mul_hermKernelDagger_mul_hermSurfaceDagger D x ζ,
    spinElt_mul_hermKernel_mul_hermSurfaceDagger D x ζ, spinElt_mul_hermKernelDagger_mul_hermSurface D x ζ⟩

/-! ### The degrees of the integrands ([BDeSLS20, pp. 8–9]) -/

section Degree


/-- **`𝓔 dσ_Z g` keeps the degree `r` of `g`** [BDeSLS20, p. 9]. -/
theorem spinElt_mul_hermKernel_hermSurface_mul_of_eigen {a : 𝔸} {r : ℂ}
    (ha : 𝛃 * a = r • a) (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernel x * hermSurface D ζ * a) = r • (hermKernel x * hermSurface D ζ * a) := by
  rw [← mul_assoc, spinElt_mul_hermKernel_mul_hermSurface, mul_assoc, ha, mul_smul_comm]

/-- **`𝓔† dσ_{Z†} g` keeps the degree `r` of `g`** [BDeSLS20, p. 9]. -/
private theorem spinElt_mul_hermKernelDagger_hermSurfaceDagger_mul_of_eigen {a : 𝔸} {r : ℂ}
    (ha : 𝛃 * a = r • a) (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernelDagger x * hermSurfaceDagger D ζ * a) =
      r • (hermKernelDagger x * hermSurfaceDagger D ζ * a) := by
  rw [← mul_assoc, spinElt_mul_hermKernelDagger_mul_hermSurfaceDagger, mul_assoc, ha, mul_smul_comm]

/-- **`𝓔 dσ_{Z†} g` has the degree `r − 2`** [BDeSLS20, p. 9]. -/
private theorem spinElt_mul_hermKernel_hermSurfaceDagger_mul_of_eigen {a : 𝔸} {r : ℂ}
    (ha : 𝛃 * a = r • a) (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernel x * hermSurfaceDagger D ζ * a) =
      (r - 2) • (hermKernel x * hermSurfaceDagger D ζ * a) := by
  rw [← mul_assoc, spinElt_mul_hermKernel_mul_hermSurfaceDagger, sub_mul, mul_assoc, ha,
    mul_smul_comm, smul_mul_assoc, sub_smul]

/-- **`𝓔† dσ_Z g` has the degree `r + 2`** [BDeSLS20, p. 9]. -/
private theorem spinElt_mul_hermKernelDagger_hermSurface_mul_of_eigen {a : 𝔸} {r : ℂ}
    (ha : 𝛃 * a = r • a) (x : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) :
    𝛃 * (hermKernelDagger x * hermSurface D ζ * a) =
      (r + 2) • (hermKernelDagger x * hermSurface D ζ * a) := by
  rw [← mul_assoc, spinElt_mul_hermKernelDagger_mul_hermSurface, add_mul, mul_assoc, ha,
    mul_smul_comm, smul_mul_assoc, add_smul]

end Degree

/-! ## `∂_Z`, `∂_{Z†}` through the partial derivatives -/

/-- **The partial derivative `∂ₖ g = ∂ₖ Re g + i ∂ₖ Im g`** of a `ℂ_{2n}`-valued function. -/
def cPartial (k : Fin (n + 1 + n + 1)) (g : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  cplx (smoothPartial k (reF g) x) (smoothPartial k (imF g) x)

/-- **`∂_X g = Σₖ eₖ ∂ₖ g`**. -/
private theorem cDirac_eq_sum (g : 𝔼 → 𝔸) (x : 𝔼) :
    cDirac g x = ∑ k, (1 : ℂ) ⊗ₜ ι (standardBasisVector k) * cPartial k g x := by
  refine complexify_ext ?_ ?_
  · simp only [cDirac, cPartial, complexifyRe_cplx, smoothDirac, map_sum, complexifyRe_one_tmul_mul,
      smul_eq_mul]
  · simp only [cDirac, cPartial, complexifyIm_cplx, smoothDirac, map_sum, complexifyIm_one_tmul_mul,
      smul_eq_mul]

/-- **`∂_{X|} g = Σₖ 𝒥[eₖ] ∂ₖ g`** where the parts of `g` are differentiable. -/
private theorem cDiracJ_eq_sum {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    cDiracJ g x =
      ∑ k, (1 : ℂ) ⊗ₜ cliffordJ (n + 1) (ι (standardBasisVector k)) * cPartial k g x := by
  refine complexify_ext ?_ ?_
  · simp only [cDiracJ, cPartial, complexifyRe_cplx, rotDirac_sJSpin_eq_sum hg.1, map_sum,
      complexifyRe_one_tmul_mul]
  · simp only [cDiracJ, cPartial, complexifyIm_cplx, rotDirac_sJSpin_eq_sum hg.2, map_sum,
      complexifyIm_one_tmul_mul]

private theorem oneTmul_ι_eq (v : 𝔼) : (1 : ℂ) ⊗ₜ ι v = hermZ v - hermZDagger v := by
  rw [hermZ, hermZDagger]; module

private theorem I_smul_oneTmul_J_eq (v : 𝔼) :
    Complex.I • ((1 : ℂ) ⊗ₜ cliffordJ (n + 1) (ι v)) = hermZ v + hermZDagger v := by
  rw [hermZ, hermZDagger]; module

/-- **`∂_Z = ½ Σₖ Z†(eₖ) ∂ₖ`**: the coefficients lie in the span of the `𝔣ⱼ†`. -/
theorem hDiracZ_eq_sum {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    hDiracZ g x = (1 / 2 : ℂ) • ∑ k, hermZDagger (standardBasisVector k) * cPartial k g x := by
  have e : Complex.I • cDiracJ g x =
      ∑ k, (hermZ (standardBasisVector k) * cPartial k g x +
        hermZDagger (standardBasisVector k) * cPartial k g x) := by
    rw [cDiracJ_eq_sum hg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_mul_assoc, I_smul_oneTmul_J_eq, add_mul]
  rw [hDiracZ, smul_sub, e, cDirac_eq_sum]
  simp only [oneTmul_ι_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  module

/-- **`∂_{Z†} = ½ Σₖ Z(eₖ) ∂ₖ`**: the coefficients lie in the span of the `𝔣ⱼ`. -/
theorem hDiracZDagger_eq_sum {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    hDiracZDagger g x = (1 / 2 : ℂ) • ∑ k, hermZ (standardBasisVector k) * cPartial k g x := by
  have e : Complex.I • cDiracJ g x =
      ∑ k, (hermZ (standardBasisVector k) * cPartial k g x +
        hermZDagger (standardBasisVector k) * cPartial k g x) := by
    rw [cDiracJ_eq_sum hg, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← smul_mul_assoc, I_smul_oneTmul_J_eq, add_mul]
  rw [hDiracZDagger, smul_add, e, cDirac_eq_sum]
  simp only [oneTmul_ι_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  module

/-! ### Left multiplication by a constant -/

/-- **The real part of a product** `Re(ca) = Re c Re a − Im c Im a` in `ℂ_{2n}`. -/
theorem complexifyRe_mul (c a : 𝔸) :
    complexifyRe (c * a) = complexifyRe c * complexifyRe a - complexifyIm c * complexifyIm a := by
  conv_lhs => rw [← cplx_re_im c]
  rw [cplx, add_mul, smul_mul_assoc, map_add, complexifyRe_one_tmul_mul, complexifyRe_I_smul,
    complexifyIm_one_tmul_mul, sub_eq_add_neg]

/-- **The imaginary part of a product** `Im(ca) = Re c Im a + Im c Re a` in `ℂ_{2n}`. -/
theorem complexifyIm_mul (c a : 𝔸) :
    complexifyIm (c * a) = complexifyRe c * complexifyIm a + complexifyIm c * complexifyRe a := by
  conv_lhs => rw [← cplx_re_im c]
  rw [cplx, add_mul, smul_mul_assoc, map_add, complexifyIm_one_tmul_mul, complexifyIm_I_smul,
    complexifyRe_one_tmul_mul]

private theorem coords_mul_add (p q : ℛ) (u v : 𝔼 → ℛ) :
    cliffordCoordinates (fun y => p * u y + q * v y) = fun y =>
      coordLinearCLM (LinearMap.mulLeft ℝ p) (cliffordCoordinates u y) +
        coordLinearCLM (LinearMap.mulLeft ℝ q) (cliffordCoordinates v y) := by
  funext y; simp [coordLinearCLM, cliffordCoordinates_apply]

private theorem smoothPartial_mul_add {u v : 𝔼 → ℛ} {x : 𝔼}
    (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) (p q : ℛ) (k : Fin (n + 1 + n + 1)) :
    smoothPartial k (fun y => p * u y + q * v y) x =
      p * smoothPartial k u x + q * smoothPartial k v x := by
  have hu' : DifferentiableAt ℝ (cliffordCoordinates fun y => LinearMap.mulLeft ℝ p (u y)) x := by
    rw [cliffordCoordinates_linearMap_comp]; exact (coordLinearCLM _).differentiableAt.comp x hu
  have hv' : DifferentiableAt ℝ (cliffordCoordinates fun y => LinearMap.mulLeft ℝ q (v y)) x := by
    rw [cliffordCoordinates_linearMap_comp]; exact (coordLinearCLM _).differentiableAt.comp x hv
  have h := smoothPartial_add_apply k hu' hv'
  rw [smoothPartial_linearMap_apply k _ hu, smoothPartial_linearMap_apply k _ hv] at h
  simpa only [LinearMap.mulLeft_apply] using h

/-- The real part of `c g`, from those of `c` and `g`. -/
theorem reF_mul_left (c : 𝔸) (g : 𝔼 → 𝔸) :
    reF (fun y => c * g y) = fun y => complexifyRe c * reF g y + (-complexifyIm c) * imF g y := by
  funext y; simp only [reF, imF, complexifyRe_mul, neg_mul, sub_eq_add_neg]

/-- The imaginary part of `c g`, from those of `c` and `g`. -/
theorem imF_mul_left (c : 𝔸) (g : 𝔼 → 𝔸) :
    imF (fun y => c * g y) = fun y => complexifyRe c * imF g y + complexifyIm c * reF g y := by
  funext y; simp only [reF, imF, complexifyIm_mul]

/-- The parts of `c g` are differentiable where those of `g` are. -/
theorem PartsDifferentiableAt.mul_left {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x)
    (c : 𝔸) : PartsDifferentiableAt (fun y => c * g y) x := by
  refine ⟨?_, ?_⟩
  · rw [reF_mul_left, coords_mul_add]
    exact ((coordLinearCLM _).differentiableAt.comp x hg.1).add
      ((coordLinearCLM _).differentiableAt.comp x hg.2)
  · rw [imF_mul_left, coords_mul_add]
    exact ((coordLinearCLM _).differentiableAt.comp x hg.2).add
      ((coordLinearCLM _).differentiableAt.comp x hg.1)

/-- The parts of `c g` are of class `C¹` where those of `g` are. -/
theorem PartsContDiffOn.mul_left {g : 𝔼 → 𝔸} {U : Set 𝔼} (hg : PartsContDiffOn g U) (c : 𝔸) :
    PartsContDiffOn (fun y => c * g y) U := by
  refine ⟨?_, ?_⟩
  · unfold CliffordContDiffOn
    rw [reF_mul_left, coords_mul_add]
    exact ((coordLinearCLM _).contDiff.comp_contDiffOn hg.re).add
      ((coordLinearCLM _).contDiff.comp_contDiffOn hg.im)
  · unfold CliffordContDiffOn
    rw [imF_mul_left, coords_mul_add]
    exact ((coordLinearCLM _).contDiff.comp_contDiffOn hg.im).add
      ((coordLinearCLM _).contDiff.comp_contDiffOn hg.re)

/-- **`∂ₖ(c g) = c ∂ₖ g`** for a constant `c`. -/
private theorem cPartial_mul_left {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) (c : 𝔸)
    (k : Fin (n + 1 + n + 1)) : cPartial k (fun y => c * g y) x = c * cPartial k g x := by
  rw [cPartial, reF_mul_left, imF_mul_left, smoothPartial_mul_add hg.1 hg.2,
    smoothPartial_mul_add hg.2 hg.1, cPartial]
  refine complexify_ext ?_ ?_
  · rw [complexifyRe_cplx, complexifyRe_mul, complexifyRe_cplx, complexifyIm_cplx, neg_mul,
      sub_eq_add_neg]
  · rw [complexifyIm_cplx, complexifyIm_mul, complexifyRe_cplx, complexifyIm_cplx]

/-! ### `β` against `∂_Z`, `∂_{Z†}` -/

/-- **`∂_Z(βg) = (β − 1)∂_Z g`** [BDeSLS20, p. 8]: `∂_Z` raises the spinor degree by one. -/
theorem hDiracZ_spinElt_mul {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    hDiracZ (fun y => 𝛃 * g y) x = 𝛃 * hDiracZ g x - hDiracZ g x := by
  rw [hDiracZ_eq_sum (hg.mul_left _), hDiracZ_eq_sum hg]
  have e : ∀ k, hermZDagger (standardBasisVector k) * cPartial k (fun y => 𝛃 * g y) x =
      𝛃 * (hermZDagger (standardBasisVector k) * cPartial k g x) -
        hermZDagger (standardBasisVector k) * cPartial k g x := fun k => by
    rw [cPartial_mul_left hg, ← mul_assoc, ← mul_assoc, spinElt_mul_hermZDagger]
    simp only [add_mul, mul_assoc]; abel
  simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_smul_comm, smul_sub]

/-- **`∂_{Z†}(βg) = (β + 1)∂_{Z†} g`** [BDeSLS20, p. 8]: `∂_{Z†}` lowers the spinor degree by
one. -/
theorem hDiracZDagger_spinElt_mul {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) :
    hDiracZDagger (fun y => 𝛃 * g y) x = 𝛃 * hDiracZDagger g x + hDiracZDagger g x := by
  rw [hDiracZDagger_eq_sum (hg.mul_left _), hDiracZDagger_eq_sum hg]
  have e : ∀ k, hermZ (standardBasisVector k) * cPartial k (fun y => 𝛃 * g y) x =
      𝛃 * (hermZ (standardBasisVector k) * cPartial k g x) +
        hermZ (standardBasisVector k) * cPartial k g x := fun k => by
    rw [cPartial_mul_left hg, ← mul_assoc, ← mul_assoc, spinElt_mul_hermZ]
    simp only [sub_mul, mul_assoc]; abel
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, mul_smul_comm, smul_add]

/-- **Left multiplication by `β` preserves h-monogenicity** at a point. -/
theorem hMonogenic_spinElt_mul {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x)
    (h : cDirac g x = 0 ∧ cDiracJ g x = 0) :
    cDirac (fun y => 𝛃 * g y) x = 0 ∧ cDiracJ (fun y => 𝛃 * g y) x = 0 := by
  obtain ⟨h1, h2⟩ := (cDirac_eq_zero_and_iff g x).1 h
  refine (cDirac_eq_zero_and_iff _ x).2 ⟨?_, ?_⟩
  · rw [hDiracZ_spinElt_mul hg, h1, mul_zero, sub_zero]
  · rw [hDiracZDagger_spinElt_mul hg, h2, mul_zero, add_zero]

/-- `∂_Z` and `∂_{Z†}` of `r g`. -/
private theorem hDirac_smul {g : 𝔼 → 𝔸} {x : 𝔼} (hg : PartsDifferentiableAt g x) (r : ℂ) :
    hDiracZ (fun y => r • g y) x = r • hDiracZ g x ∧
      hDiracZDagger (fun y => r • g y) x = r • hDiracZDagger g x := by
  have e : (fun y => r • g y) = fun y => (r • (1 : 𝔸)) * g y := funext fun y => by
    rw [smul_one_mul]
  rw [e, hDiracZ_eq_sum (hg.mul_left _), hDiracZDagger_eq_sum (hg.mul_left _), hDiracZ_eq_sum hg,
    hDiracZDagger_eq_sum hg]
  simp only [cPartial_mul_left hg]
  simp only [smul_one_mul, mul_smul_comm, ← Finset.smul_sum]
  exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩

/-- **`∂_Z` raises, `∂_{Z†}` lowers the degree** [BDeSLS20, p. 8]: for `βF = rF` near `x`,
`β ∂_Z F = (r + 1) ∂_Z F` and `β ∂_{Z†} F = (r − 1) ∂_{Z†} F`. -/
private theorem spinElt_mul_hDirac_of_eigen {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) {r : ℂ}
    (hr : ∀ y, 𝛃 * F y = r • F y) :
    𝛃 * hDiracZ F x = (r + 1) • hDiracZ F x ∧
      𝛃 * hDiracZDagger F x = (r - 1) • hDiracZDagger F x := by
  have e : (fun y => 𝛃 * F y) = fun y => r • F y := funext hr
  have h1 := hDiracZ_spinElt_mul hF
  have h2 := hDiracZDagger_spinElt_mul hF
  rw [e, (hDirac_smul hF r).1] at h1
  rw [e, (hDirac_smul hF r).2] at h2
  constructor
  · rw [add_smul, one_smul, h1]; abel
  · rw [sub_smul, one_smul, h2]; abel

/-- **For a function of degree `r`, monogenicity and h-monogenicity coincide** [BDeSLS20, p. 8]:
`∂_X F = 2(∂_{Z†}F − ∂_Z F) = 0` with `∂_Z F` of degree `r + 1` and `∂_{Z†}F` of degree `r − 1`
forces both to vanish. -/
theorem cDirac_eq_zero_iff_of_eigen {F : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x) {r : ℂ}
    (hr : ∀ y, 𝛃 * F y = r • F y) :
    cDirac F x = 0 ↔ (cDirac F x = 0 ∧ cDiracJ F x = 0) := by
  refine ⟨fun h => (cDirac_eq_zero_and_iff F x).2 ?_, fun h => h.1⟩
  obtain ⟨e1, e2⟩ := spinElt_mul_hDirac_of_eigen hF hr
  have hA : hDiracZDagger F x = hDiracZ F x := by
    have e : cDirac F x = (2 : ℂ) • (hDiracZDagger F x - hDiracZ F x) := by
      simp only [hDiracZ, hDiracZDagger]; module
    rw [h, eq_comm, smul_eq_zero] at e
    exact (sub_eq_zero.1 (e.resolve_left two_ne_zero))
  rw [hA] at e2
  have h2 : (2 : ℂ) • hDiracZ F x = 0 := by
    rw [show (2 : ℂ) • hDiracZ F x = (r + 1) • hDiracZ F x - (r - 1) • hDiracZ F x by module,
      ← e1, ← e2, sub_self]
  have h0 : hDiracZ F x = 0 := (smul_eq_zero.1 h2).resolve_left two_ne_zero
  exact ⟨h0, hA.trans h0⟩

/-! ## Integrals commute with left multiplication by a constant -/

section Integral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

private theorem cliffordMulCoord_symm (p : ℛ) (v : EuclideanCliffordCoordinates (n + 1 + n + 1)) :
    (𝔈).symm (cliffordMulCoord _ (𝔈 p) v) = p * (𝔈).symm v := by
  rw [← (𝔈).apply_symm_apply v, cliffordMulCoord_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- `c F` is integrable with `F`. -/
theorem CInt.mul_left (c : 𝔸) {F : α → 𝔸} (hF : CInt μ F) : CInt μ (fun a => c * F a) :=
  ⟨(((cliffordMulCoord _ (𝔈 (complexifyRe c))).integrable_comp hF.1).sub
      ((cliffordMulCoord _ (𝔈 (complexifyIm c))).integrable_comp hF.2)).congr
      (Eventually.of_forall fun a => by
        simp only [reF, imF, complexifyRe_mul, map_sub, cliffordMulCoord_apply, Pi.sub_apply]),
    (((cliffordMulCoord _ (𝔈 (complexifyRe c))).integrable_comp hF.2).add
      ((cliffordMulCoord _ (𝔈 (complexifyIm c))).integrable_comp hF.1)).congr
      (Eventually.of_forall fun a => by
        simp only [reF, imF, complexifyIm_mul, map_add, cliffordMulCoord_apply, Pi.add_apply])⟩

/-- **`∫ c F = c ∫ F`** for a constant `c ∈ ℂ_{2n}`. -/
theorem cInt_mul_left (c : 𝔸) {F : α → 𝔸} (hF : CInt μ F) :
    cInt μ (fun a => c * F a) = c * cInt μ F := by
  set A := ∫ a, 𝔈 (reF F a) ∂μ
  set B := ∫ a, 𝔈 (imF F a) ∂μ
  have h1 : ∫ a, 𝔈 (reF (fun a => c * F a) a) ∂μ =
      cliffordMulCoord _ (𝔈 (complexifyRe c)) A - cliffordMulCoord _ (𝔈 (complexifyIm c)) B := by
    have e : (fun a => 𝔈 (reF (fun a => c * F a) a)) = fun a =>
        cliffordMulCoord _ (𝔈 (complexifyRe c)) (𝔈 (reF F a)) -
          cliffordMulCoord _ (𝔈 (complexifyIm c)) (𝔈 (imF F a)) := funext fun a => by
      simp only [reF, imF, complexifyRe_mul, map_sub, cliffordMulCoord_apply]
    rw [e, integral_sub ((cliffordMulCoord _ _).integrable_comp hF.1)
      ((cliffordMulCoord _ _).integrable_comp hF.2),
      ContinuousLinearMap.integral_comp_comm _ hF.1, ContinuousLinearMap.integral_comp_comm _ hF.2]
  have h2 : ∫ a, 𝔈 (imF (fun a => c * F a) a) ∂μ =
      cliffordMulCoord _ (𝔈 (complexifyRe c)) B + cliffordMulCoord _ (𝔈 (complexifyIm c)) A := by
    have e : (fun a => 𝔈 (imF (fun a => c * F a) a)) = fun a =>
        cliffordMulCoord _ (𝔈 (complexifyRe c)) (𝔈 (imF F a)) +
          cliffordMulCoord _ (𝔈 (complexifyIm c)) (𝔈 (reF F a)) := funext fun a => by
      simp only [reF, imF, complexifyIm_mul, map_add, cliffordMulCoord_apply]
    rw [e, integral_add ((cliffordMulCoord _ _).integrable_comp hF.2)
      ((cliffordMulCoord _ _).integrable_comp hF.1),
      ContinuousLinearMap.integral_comp_comm _ hF.2, ContinuousLinearMap.integral_comp_comm _ hF.1]
  rw [cInt, cInt, h1, h2]
  refine complexify_ext ?_ ?_
  · rw [complexifyRe_cplx, complexifyRe_mul, complexifyRe_cplx, complexifyIm_cplx, map_sub,
      cliffordMulCoord_symm, cliffordMulCoord_symm]
  · rw [complexifyIm_cplx, complexifyIm_mul, complexifyRe_cplx, complexifyIm_cplx, map_add,
      cliffordMulCoord_symm, cliffordMulCoord_symm]

end Integral

/-! ## Proposition 1 -/

variable {D}

/-- The kernel `X ↦ 𝓔(X − Y)` is continuous on `∂Γ` for `Y ∉ ∂Γ`. -/
theorem cCont_hermKernel_trace {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    CCont D.boundary (fun ζ => hermKernel (𝔢 ζ - Y)) := by
  have hE := continuousOn_coord_fundamentalSolution_trace (D := D) hY
  exact ((CCont.real hE).add ((CCont.real (continuousOn_coord_spinAd (sJSpin n) hE)).smul
    Complex.I)).neg.congr fun _ _ => rfl

/-- The kernel `X ↦ 𝓔†(X − Y)` is continuous on `∂Γ` for `Y ∉ ∂Γ`. -/
theorem cCont_hermKernelDagger_trace {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    CCont D.boundary (fun ζ => hermKernelDagger (𝔢 ζ - Y)) := by
  have hE := continuousOn_coord_fundamentalSolution_trace (D := D) hY
  exact ((CCont.real hE).sub ((CCont.real (continuousOn_coord_spinAd (sJSpin n) hE)).smul
    Complex.I)).congr fun _ _ => rfl

private theorem cInt_trace {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    {K S : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸} (hK : CCont D.boundary K)
    (hS : CCont D.boundary S) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt D.surfaceMeasure (fun ζ => K ζ * S ζ * g (𝔢 ζ)) :=
  CCont.cInt_surface ((hK.mul hS).mul (hg.cCont_trace hsub))

/-- The second entry of `∫_{∂Γ} 𝓔(X − Y) dΣ G₀` is `−∫ 𝓔 dσ_{Z†} g + ∫ 𝓔† dσ_Z g`. -/
private theorem matrixCauchy_snd_eq {U : Set 𝔼} {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    (matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y).2 =
      -hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) +
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) := by
  have hA := cInt_trace hsub (cCont_hermKernel_trace hY) (cCont_hermSurfaceDagger (D := D)) hg
  have hB := cInt_trace hsub (cCont_hermKernelDagger_trace hY) (cCont_hermSurface (D := D)) hg
  have e : (fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g (𝔢 ζ), 0)).2) = fun ζ =>
        -(hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) +
          hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ) := funext fun ζ => by
    simp only [circMul, mul_zero, add_zero, zero_add, mul_neg_tmul, neg_mul_tmul, add_mul,
      sub_eq_add_neg]
  rw [matrixCauchy]
  dsimp only
  rw [e, hIntegral_eq_cInt, cInt_add hA.neg hB, cInt_neg]
  rfl

/-- The first entry of `∫_{∂Γ} 𝓔(X − Y) dΣ G₀` is `∫ 𝓔 dσ_Z g − ∫ 𝓔† dσ_{Z†} g`. -/
private theorem matrixCauchy_fst_eq {U : Set 𝔼} {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    (matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y).1 =
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) -
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) := by
  have hA := cInt_trace hsub (cCont_hermKernel_trace hY) (cCont_hermSurface (D := D)) hg
  have hB := cInt_trace hsub (cCont_hermKernelDagger_trace hY) (cCont_hermSurfaceDagger (D := D)) hg
  have e : (fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g (𝔢 ζ), 0)).1) = fun ζ =>
        hermKernel (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ) -
          hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ) := funext fun ζ => by
    simp only [circMul, mul_zero, add_zero, zero_add, mul_neg_tmul, neg_mul_tmul, add_mul,
      sub_eq_add_neg]
  rw [matrixCauchy]
  dsimp only
  rw [e, hIntegral_eq_cInt, cInt_sub hA hB]
  rfl

private theorem notMem_domainBoundary_of_or {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) :
    Y ∉ domainBoundary D :=
  hY.elim (notMem_domainBoundary_of_mem_domainInner D) (notMem_domainBoundary_of_mem_domainOuter D)

open Classical in
/-- **[BDeSLS20, (12)], p. 9 (Proposition 1, the Hermitean Cauchy integral formula)**: for `g`
h-monogenic in `Γ⁺` and of class `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(X − Y) dσ_Z g − ∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} g` is `(−1)^{n(n+1)/2}(2i)ⁿ g(Y)` in `Γ⁺` and
`0` in `Γ⁻` (the first entry of [BDKDeSPS09, Theorem 4.5]). -/
theorem hermCauchy_split {U : Set 𝔼} {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) -
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) =
      if Y ∈ domainInner D then hermConst n • g Y else 0 := by
  rw [← matrixCauchy_fst_eq (notMem_domainBoundary_of_or hY) hsub hg,
    matrixCauchy_eq_of_hMonogenic hY hU hsub hg hmon]
  split_ifs <;> rfl

/-- The second entry of the Hermitean Cauchy formula: `∫ 𝓔 dσ_{Z†} g = ∫ 𝓔† dσ_Z g`. -/
private theorem hIntegral_eq_of_hMonogenic {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    -hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) +
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 := by
  rw [← matrixCauchy_snd_eq (notMem_domainBoundary_of_or hY) hsub hg,
    matrixCauchy_eq_of_hMonogenic hY hU hsub hg hmon]
  split_ifs <;> rfl

/-- **[BDeSLS20, (15)–(16)], p. 9 (Proposition 1)**: for `g` h-monogenic in `Γ⁺` and of class
`C¹` near `closure Γ⁺`, and `Y ∈ Γ⁺ ∪ Γ⁻`, `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} g = 0` and
`∫_{∂Γ} 𝓔†(X − Y) dσ_Z g = 0`, separately (their difference is the second entry of
[BDKDeSPS09, Theorem 4.5]). -/
theorem hIntegral_hermKernel_hermSurfaceDagger_eq_zero_and {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 := by
  have hbY := notMem_domainBoundary_of_or hY
  have hA := cInt_trace hsub (cCont_hermKernel_trace hbY) (cCont_hermSurfaceDagger (D := D)) hg
  have hB := cInt_trace hsub (cCont_hermKernelDagger_trace hbY) (cCont_hermSurface (D := D)) hg
  have h0 := hIntegral_eq_of_hMonogenic hY hU hsub hg hmon
  have hβ := hIntegral_eq_of_hMonogenic hY hU hsub (hg.mul_left 𝛃) fun x hx =>
    hMonogenic_spinElt_mul (hg.partsDifferentiableAt hU (hsub (subset_closure hx))) (hmon x hx)
  have eA : (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * (𝛃 * g (𝔢 ζ))) = fun ζ =>
      𝛃 * (hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) +
        (2 : ℂ) • (hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) := funext fun ζ => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc 𝛃,
      eq_add_of_sub_eq (spinElt_mul_hermKernel_mul_hermSurfaceDagger D _ ζ).symm, add_mul,
      smul_mul_assoc, mul_assoc]
  have eB : (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * (𝛃 * g (𝔢 ζ))) = fun ζ =>
      𝛃 * (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) -
        (2 : ℂ) • (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) := funext fun ζ => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc 𝛃,
      eq_sub_of_add_eq (spinElt_mul_hermKernelDagger_mul_hermSurface D _ ζ).symm, sub_mul,
      smul_mul_assoc, mul_assoc]
  simp only [eA, eB] at hβ
  rw [hIntegral_eq_cInt, cInt_add (hA.mul_left _) (hA.smul _), cInt_mul_left _ hA,
    cInt_smul _ hA, hIntegral_eq_cInt, cInt_sub (hB.mul_left _) (hB.smul _), cInt_mul_left _ hB,
    cInt_smul _ hB] at hβ
  rw [hIntegral_eq_cInt, hIntegral_eq_cInt] at h0 ⊢
  set a := cInt D.surfaceMeasure (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ))
  set b := cInt D.surfaceMeasure
    (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ))
  have hb : b = a := by rw [← sub_eq_zero, ← h0]; abel
  rw [hb] at hβ
  have h4 : (4 : ℂ) • a = 0 := by
    rw [← neg_eq_zero, ← hβ]; module
  have ha : a = 0 := (smul_eq_zero.1 h4).resolve_left (by norm_num)
  exact ⟨ha, hb.trans ha⟩

/-- **[BDeSLS20, (15)], p. 9**: `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} g = 0` for `g` h-monogenic,
`Y ∈ Γ⁺ ∪ Γ⁻`. -/
theorem hIntegral_hermKernel_hermSurfaceDagger_eq_zero {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 :=
  (hIntegral_hermKernel_hermSurfaceDagger_eq_zero_and hY hU hsub hg hmon).1

/-- **[BDeSLS20, (16)], p. 9**: `∫_{∂Γ} 𝓔†(X − Y) dσ_Z g = 0` for `g` h-monogenic,
`Y ∈ Γ⁺ ∪ Γ⁻`. -/
theorem hIntegral_hermKernelDagger_hermSurface_eq_zero {U : Set 𝔼} {Y : 𝔼}
    (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * g (𝔢 ζ)) = 0 :=
  (hIntegral_hermKernel_hermSurfaceDagger_eq_zero_and hY hU hsub hg hmon).2

/-! ## The kernel `K` of p. 10 -/

/-- **The kernel `K = ∂_Z 𝓔`** of [BDeSLS20, p. 10] (the paper's `K(v − z) = −∂_z E(v − z)`, `∂_z`
acting on the interior point `z`). -/
def hermKernelK (w : 𝔼) : 𝔸 := hDiracZ hermKernel w

/-- **[BDeSLS20, p. 10]**: `K = ∂_Z 𝓔 = −∂_{Z†} 𝓔†` off the origin, by the H-monogenicity of the
matrix `[[𝓔, 𝓔†], [𝓔†, 𝓔]]` ([BDKDeS08, §4]). -/
theorem hermKernelK_eq {w : 𝔼} (hw : w ≠ 0) : hermKernelK w = -hDiracZDagger hermKernelDagger w :=
  eq_neg_of_add_eq_zero_left (isHMonogenicAt_hermKernel hw).1

/-! ## Lemma 1: the case `g = 1` -/

/-- **[BDeSLS20, Lemma 1], p. 13**: for `Y ∈ Γ⁺`,
(i) `∫_{∂Γ} 𝓔(X − Y) dσ_Z − ∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} = (−1)^{n(n+1)/2}(2i)ⁿ`,
(ii) `∫_{∂Γ} 𝓔†(X − Y) dσ_Z = 0`, (iii) `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} = 0`. -/
theorem hermCauchy_one {Y : 𝔼} (hY : Y ∈ domainInner D) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ) -
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ) =
      hermConst n • (1 : 𝔸) ∧
      hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ) = 0 ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ) = 0 := by
  have hY' : Y ∈ domainInner D ∨ Y ∈ domainOuter D := Or.inl hY
  have hg := partsContDiffOn_const (U := univ) (1 : 𝔸)
  have hm : ∀ x ∈ domainInner D, cDirac (fun _ : 𝔼 => (1 : 𝔸)) x = 0 ∧
      cDiracJ (fun _ : 𝔼 => (1 : 𝔸)) x = 0 := fun x _ => hMonogenic_const 1 x
  have h1 := hermCauchy_split hY' isOpen_univ (subset_univ _) hg hm
  have h2 := hIntegral_hermKernel_hermSurfaceDagger_eq_zero_and hY' isOpen_univ (subset_univ _) hg
    hm
  simp only [mul_one, hY, ↓reduceIte] at h1 h2
  exact ⟨h1, h2.2, h2.1⟩

/-! ## Example 1: `g = F 𝔣₁† ⋯ 𝔣ₙ† I` with `F` holomorphic -/

/-- **[BDeSLS20, Example 1, (23)–(24)], p. 16**: for `F` holomorphic in `Γ⁺` and of class `C¹`
near `closure Γ⁺`, `g = F 𝔣₁† ⋯ 𝔣ₙ† I` satisfies `dσ_Z g = 0`, so that for `Y ∈ Γ⁺` the Cauchy
formula (12) becomes (23) `(−1)^{n(n+1)/2}(2i)ⁿ g(Y) = −∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} g` and (15)
becomes (24) `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} g = 0`. -/
theorem hermCauchy_topSpinor {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0)
    {Y : 𝔼} (hY : Y ∈ domainInner D) :
    (∀ ζ, hermSurface D ζ * (φ (𝔢 ζ) • topSpinor n) = 0) ∧
      hermConst n • (φ Y • topSpinor n) =
        -hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
          (φ (𝔢 ζ) • topSpinor n)) ∧
      hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
        (φ (𝔢 ζ) • topSpinor n)) = 0 := by
  have hY' : Y ∈ domainInner D ∨ Y ∈ domainOuter D := Or.inl hY
  have hg := partsContDiffOn_smul_const hφ (topSpinor n)
  have hm : ∀ x ∈ domainInner D, cDirac (fun y => φ y • topSpinor n) x = 0 ∧
      cDiracJ (fun y => φ y • topSpinor n) x = 0 := fun x hx =>
    (hMonogenic_smul_topSpinor_iff ((hφ.differentiableOn one_ne_zero x
      (hsub (subset_closure hx))).differentiableAt (hU.mem_nhds (hsub (subset_closure hx))))).2
        (hhol x hx)
  have hz : ∀ ζ, hermSurface D ζ * (φ (𝔢 ζ) • topSpinor n) = 0 := fun ζ => by
    rw [mul_smul_comm, hermSurface_mul_topSpinor, smul_zero]
  have h3 := hIntegral_hermKernel_hermSurfaceDagger_eq_zero (g := fun y => φ y • topSpinor n) hY'
    hU hsub hg hm
  have h1 := hermCauchy_split (g := fun y => φ y • topSpinor n) hY' hU hsub hg hm
  beta_reduce at h1 h3
  refine ⟨hz, ?_, h3⟩
  simp only [hY, ↓reduceIte] at h1
  have e : hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ *
      (φ (𝔢 ζ) • topSpinor n)) = 0 := by
    simp only [mul_assoc, hz, mul_zero]
    rw [hIntegral_eq_cInt]
    exact cInt_eq_zero_of_ae (Eventually.of_forall fun _ => rfl)
  rw [e, zero_sub] at h1
  exact h1.symm

end CliffordAnalysis
