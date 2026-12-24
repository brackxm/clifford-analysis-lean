/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HelmholtzPompeiu
public import ClassicalAnalysis.SpecialFunctions.HelmholtzOutgoing

/-!
# The outgoing Helmholtz kernel: Borel–Pompeiu, Teodorescu inversion and Cauchy formula

The paper's kernel [ABBDeSS12b, §4, pp. 9–10] is built on the outgoing fundamental solution
`θ_k` (the Hankel function `H^{(1)}_0`), whose radial profile is complex. Its normalized form
`g = g_re + i g_im` in `ℝ^{2n}` (`ClassicalAnalysis.helmRadialOut`, `SpecialFunctions/HelmholtzOutgoing.lean`)
has a real part `g_re` with the singular specification `IsHelmProfile` of
`Hermitian/HelmholtzPompeiu.lean` and a regular imaginary part `g_im`: `r^{2n−1} g_im` and
`r^{2n−1} g_im'` tend to `0` at the origin. The formulae of `Hermitian/HelmholtzPompeiu.lean`
hold for every profile with the singular specification, so for `g_re` and for `g_re + g_im`;
the kernels are linear in the profile, and the formulae for `g_im` are their differences.

* **The profiles** (`helmProfileRe`, `helmProfileIm`, `helmProfileReIm`): `g_re` and
  `g_re + g_im` have the singular specification (`isHelmProfile_helmProfileRe`,
  `isHelmProfile_helmProfileReIm`); the kernels of `g_im` are the differences
  (`helmKernelOf_im`, `helmKernelStarOf_im`).
* **The regular imaginary part**: its Borel–Pompeiu formula has no point term, in `Ω⁺` and in
  `Ω⁻` (`helmCauchyPompeiuOf_im`), and `𝒟^𝒦 T_im[G₁₂] = 0` in `Ω` and off `closure Ω`
  (`helmMatTeodOf_im_spec`).
* **The complex outgoing kernel** `E_k = 1 ⊗ E_re + i ⊗ E_im` (`helmFundOut`),
  `𝓔_K = −(E_k + iE|_k)`, `𝓔*_K = E_k − iE|_k` (`helmKernelOut`, `helmKernelStarOut`,
  `helmKernelOut_eq`, `helmKernelStarOut_eq`), with its Cauchy integral `C^K_Γ`
  (`helmMatrixCauchyOut`) and Teodorescu transform `T^K_Ω` (`helmMatTeodOut`):
  **Proposition 1** (`helmCauchyPompeiuOut_inner`, `helmCauchyPompeiuOut_outer`),
  **Proposition 2** (`helmMatrixCauchyOut_eq_of_isHelmholtzHMonogenicAt`,
  `helmMatrixCauchyOut_eq_zero_of_isHelmholtzHMonogenicAt`) and **Proposition 3**
  (`helmMatTeodOut_spec`) for the outgoing kernel, `k ≠ 0`.

See the reference key in `references.md`.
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
local notation "𝕊" => spinGroup (euclideanQuadraticForm (n + 1 + n + 1))
local notation "σₕ" => MeasureTheory.Measure.real (sphereMeasure (n + 1 + n + 1)) univ

/-! ## The profiles -/

variable (n) in
/-- **The real part** `(g_re, g_re')` of the normalized outgoing profile in `ℝ^{2n}`. -/
def helmProfileRe (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun r => (helmRadialOut (n + 1 + n) k r).re, fun r => (helmRadialOutDeriv (n + 1 + n) k r).re)

variable (n) in
/-- **The imaginary part** `(g_im, g_im')` of the normalized outgoing profile in `ℝ^{2n}`. -/
def helmProfileIm (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun r => (helmRadialOut (n + 1 + n) k r).im, fun r => (helmRadialOutDeriv (n + 1 + n) k r).im)

variable (n) in
/-- `(g_re + g_im, g_re' + g_im')`. -/
def helmProfileReIm (k : ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun r => (helmProfileRe n k).1 r + (helmProfileIm n k).1 r,
    fun r => (helmProfileRe n k).2 r + (helmProfileIm n k).2 r)

/-- **`g_re` has the singular specification.** -/
theorem isHelmProfile_helmProfileRe {k : ℝ} (hk : k ≠ 0) :
    IsHelmProfile n k (helmProfileRe n k) :=
  helmRadialOut_re_spec (n + 1 + n) (by omega) hk

/-- **`g_re + g_im` has the singular specification**: `g_im` is regular. -/
theorem isHelmProfile_helmProfileReIm {k : ℝ} (hk : k ≠ 0) :
    IsHelmProfile n k (helmProfileReIm n k) := by
  obtain ⟨hd, h1, h2⟩ := helmRadialOut_re_spec (n + 1 + n) (by omega) hk
  obtain ⟨hd', h1', h2'⟩ := helmRadialOut_im_spec (n + 1 + n) (by omega) hk
  refine ⟨fun r hr => ⟨(hd r hr).1.add (hd' r hr).1, ?_⟩, ?_, ?_⟩
  · refine ((hd r hr).2.add (hd' r hr).2).congr_deriv ?_
    simp only [helmProfileReIm, helmProfileRe, helmProfileIm]
    ring
  · simpa [helmProfileReIm, helmProfileRe, helmProfileIm, mul_add] using h1.add h1'
  · simpa [helmProfileReIm, helmProfileRe, helmProfileIm, mul_add] using h2.add h2'

private theorem helmProfileIm_eq (k : ℝ) :
    helmProfileIm n k = (fun r => (helmProfileReIm n k).1 r - (helmProfileRe n k).1 r,
      fun r => (helmProfileReIm n k).2 r - (helmProfileRe n k).2 r) := by
  simp only [helmProfileReIm, add_sub_cancel_left]

/-- **The kernels of `g_im` are the differences**: `E_im = E_{re+im} − E_re`. -/
theorem helmFundOf_im (k : ℝ) (x : 𝔼) :
    helmFundOf n k (helmProfileIm n k) x =
      helmFundOf n k (helmProfileReIm n k) x - helmFundOf n k (helmProfileRe n k) x := by
  rw [helmProfileIm_eq]
  simp only [helmFundOf]
  rw [eigenKernel_sub_profile, smul_sub]

theorem helmKernelOf_im (k : ℝ) (x : 𝔼) :
    helmKernelOf n k (helmProfileIm n k) x =
      helmKernelOf n k (helmProfileReIm n k) x - helmKernelOf n k (helmProfileRe n k) x := by
  simp only [helmKernelOf, helmFundOf_im, map_sub, TensorProduct.tmul_sub, smul_sub]
  abel

theorem helmKernelStarOf_im (k : ℝ) (x : 𝔼) :
    helmKernelStarOf n k (helmProfileIm n k) x =
      helmKernelStarOf n k (helmProfileReIm n k) x - helmKernelStarOf n k (helmProfileRe n k) x := by
  simp only [helmKernelStarOf, helmFundOf_im, map_sub, TensorProduct.tmul_sub, smul_sub]
  abel

/-! ## The complex outgoing kernel -/

variable (n) in
/-- **The outgoing `E_k = 1 ⊗ E_re + i ⊗ E_im`**, `E_k = −(∂_X − k)θ_k` for the outgoing
fundamental solution `θ_k` [ABBDeSS12b, §4, p. 9]. -/
def helmFundOut (k : ℝ) (x : 𝔼) : 𝔸 :=
  (1 : ℂ) ⊗ₜ helmFundOf n k (helmProfileRe n k) x + Complex.I ⊗ₜ helmFundOf n k (helmProfileIm n k) x

variable (n) in
/-- `E|_k = s_J E_k s̄_J` for the outgoing `E_k`, on the second factor. -/
def helmFundOutJ (k : ℝ) (x : 𝔼) : 𝔸 :=
  (1 : ℂ) ⊗ₜ spinAd (sJSpin n) (helmFundOf n k (helmProfileRe n k) x) +
    Complex.I ⊗ₜ spinAd (sJSpin n) (helmFundOf n k (helmProfileIm n k) x)

variable (n) in
/-- **The outgoing kernel `𝓔_K`** [ABBDeSS12b, §4, p. 10]: the kernel of the real part plus `i`
times that of the imaginary part (`helmKernelOut_eq`: `𝓔_K = −(E_k + iE|_k)`). -/
def helmKernelOut (k : ℝ) (x : 𝔼) : 𝔸 :=
  helmKernelOf n k (helmProfileRe n k) x + Complex.I • helmKernelOf n k (helmProfileIm n k) x

variable (n) in
/-- **The outgoing `𝓔*_K`** (`helmKernelStarOut_eq`: `𝓔*_K = E_k − iE|_k`). -/
def helmKernelStarOut (k : ℝ) (x : 𝔼) : 𝔸 :=
  helmKernelStarOf n k (helmProfileRe n k) x +
    Complex.I • helmKernelStarOf n k (helmProfileIm n k) x

private theorem I_tmul (a : ℛ) : Complex.I ⊗ₜ[ℝ] a = Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] a) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- **`𝓔_K = −(E_k + iE|_k)`** for the outgoing `E_k`. -/
theorem helmKernelOut_eq (k : ℝ) (x : 𝔼) :
    helmKernelOut n k x = -(helmFundOut n k x + Complex.I • helmFundOutJ n k x) := by
  simp only [helmKernelOut, helmKernelOf, helmFundOut, helmFundOutJ, I_tmul]
  module

/-- **`𝓔*_K = E_k − iE|_k`** for the outgoing `E_k`. -/
theorem helmKernelStarOut_eq (k : ℝ) (x : 𝔼) :
    helmKernelStarOut n k x = helmFundOut n k x - Complex.I • helmFundOutJ n k x := by
  simp only [helmKernelStarOut, helmKernelStarOf, helmFundOut, helmFundOutJ, I_tmul]
  module

/-! ## Linear combinations of kernels -/

section Combination

variable (D : SmoothDomain (n + 1 + n + 1)) {U : Set (EuclideanPoint (n + 1 + n + 1))} (k : ℝ)

theorem circMul_smul_add (c d : ℂ) (a b z : 𝔸 × 𝔸) :
    circMul (c • a + d • b) z = c • circMul a z + d • circMul b z := by
  simp only [circMul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, add_mul,
    smul_mul_assoc, Prod.smul_mk, Prod.mk_add_mk, smul_add]
  congr 1 <;> abel

private theorem cInt_smul_add {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : α → 𝔸}
    (hA : CInt μ A) (hB : CInt μ B) (c d : ℂ) :
    cInt μ (fun a => c • A a + d • B a) = c • cInt μ A + d • cInt μ B := by
  rw [cInt_add (hA.smul c) (hB.smul d), cInt_smul c hA, cInt_smul d hB]

/-- **The Borel–Pompeiu difference of a combination of kernels**: for a kernel pair `(K, K*)`
that is `c` times that of a profile `p` plus `d` times that of a profile `q`, both with the
singular specification, `C^K_Γ[G₁₂] + T^K_Ω[𝒟^𝒦 G₁₂]` is the same combination. -/
private theorem helmCauchyPompeiu_comb {p q : (ℝ → ℝ) × (ℝ → ℝ)} (hp : IsHelmProfile n k p)
    (hq : IsHelmProfile n k q) (c d : ℂ) {K K' : 𝔼 → 𝔸}
    (hK : ∀ x, K x = c • helmKernelOf n k p x + d • helmKernelOf n k q x)
    (hK' : ∀ x, K' x = c • helmKernelStarOf n k p x + d • helmKernelStarOf n k q x)
    {Y : 𝔼} (hY : Y ∉ domainBoundary D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U) :
    (hIntegral D fun ζ => (circMul (circMul (-K (Y - 𝔢 ζ), -K' (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).1,
      hIntegral D fun ζ => (circMul (circMul (-K (Y - 𝔢 ζ), -K' (Y - 𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).2) -
      (hVolW D (fun x => (circMul (-K (Y - x), -K' (Y - x)) (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-K (Y - x), -K' (Y - x)) (helmDiracRow n k g₁ g₂ x)).2)) =
    c • (helmMatrixCauchyOf n D k p (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOf n k p (Y - x), -helmKernelStarOf n k p (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2))) +
    d • (helmMatrixCauchyOf n D k q (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOf n k q (Y - x), -helmKernelStarOf n k q (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOf n k q (Y - x), -helmKernelStarOf n k q (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2))) := by
  obtain ⟨a₁, a₂⟩ := cInt_helmMatrixIntegrandOf D k hp hY hsub hg₁ hg₂
  obtain ⟨b₁, b₂⟩ := cInt_helmMatrixIntegrandOf D k hq hY hsub hg₁ hg₂
  obtain ⟨v₁, v₂⟩ := cInt_helmVolIntegrandOf D k hp Y hU hsub hg₁ hg₂
  obtain ⟨w₁, w₂⟩ := cInt_helmVolIntegrandOf D k hq Y hU hsub hg₁ hg₂
  have hpair : ∀ z, ((-K z, -K' z) : 𝔸 × 𝔸) =
      c • (-helmKernelOf n k p z, -helmKernelStarOf n k p z) +
        d • (-helmKernelOf n k q z, -helmKernelStarOf n k q z) := fun z => by
    rw [hK, hK', Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_neg, smul_neg, smul_neg,
      smul_neg, neg_add, neg_add]
  simp only [hpair, circMul_smul_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [hIntegral_eq_cInt, hVolW, hVol, helmMatrixCauchyOf] at a₁ a₂ b₁ b₂ ⊢
  rw [cInt_smul_add a₁ b₁, cInt_smul_add a₂ b₂, cInt_smul_add v₁ w₁, cInt_smul_add v₂ w₂]
  ext <;> simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd] <;> module

end Combination

/-! ## The regular imaginary part -/

section Imaginary

variable (D : SmoothDomain (n + 1 + n + 1)) {U : Set (EuclideanPoint (n + 1 + n + 1))} {k : ℝ}

/-- **The Borel–Pompeiu formula of the regular imaginary part** has no point term: for
`Y ∈ Ω⁺ ∪ Ω⁻`, `C^K_Γ[G₁₂](Y) + T^K_Ω[𝒟^𝒦 G₁₂](Y) = 0` for the kernel of `g_im`. -/
theorem helmCauchyPompeiuOf_im (hk : k ≠ 0) {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchyOf n D k (helmProfileIm n k) (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOf n k (helmProfileIm n k) (Y - x),
          -helmKernelStarOf n k (helmProfileIm n k) (Y - x)) (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOf n k (helmProfileIm n k) (Y - x),
          -helmKernelStarOf n k (helmProfileIm n k) (Y - x)) (helmDiracRow n k g₁ g₂ x)).2)) =
      0 := by
  have hre := isHelmProfile_helmProfileRe (n := n) hk
  have hri := isHelmProfile_helmProfileReIm (n := n) hk
  have h := helmCauchyPompeiu_comb D k hri hre 1 (-1) (K := helmKernelOf n k (helmProfileIm n k))
    (K' := helmKernelStarOf n k (helmProfileIm n k)) (fun x => by
    rw [helmKernelOf_im]; module) (fun x => by rw [helmKernelStarOf_im]; module)
    (hY.elim (notMem_domainBoundary_of_mem_domainInner D) (notMem_domainBoundary_of_mem_domainOuter D))
    hU hsub hg₁ hg₂
  refine h.trans ?_
  rcases hY with hY' | hY'
  · rw [helmCauchyPompeiuOf_inner D k hri hY' hU hsub hg₁ hg₂,
      helmCauchyPompeiuOf_inner D k hre hY' hU hsub hg₁ hg₂]
    module
  · rw [helmCauchyPompeiuOf_outer D k hri hY' hU hsub hg₁ hg₂,
      helmCauchyPompeiuOf_outer D k hre hY' hU hsub hg₁ hg₂]
    module

end Imaginary

/-! ## Propositions 1 and 2 for the outgoing kernel -/

section Outgoing

variable (D : SmoothDomain (n + 1 + n + 1)) {U : Set (EuclideanPoint (n + 1 + n + 1))} (k : ℝ)

variable (n) in
/-- **The outgoing Helmholtz Hermitean Cauchy integral**
`C^K_Γ[G₁₂](Y) = ∫_{∂Γ} −𝓔_K(V − Z) dΣ G₁₂(X)` [ABBDeSS12b, §4, p. 11] for the outgoing kernel,
by its first row. -/
def helmMatrixCauchyOut (g₁ g₂ : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) (Y : 𝔼) : 𝔸 × 𝔸 :=
  (hIntegral D fun ζ => (circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ),
      -helmKernelStarOut n k (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).1,
    hIntegral D fun ζ => (circMul (circMul (-helmKernelOut n k (Y - 𝔢 ζ),
      -helmKernelStarOut n k (Y - 𝔢 ζ)) (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ ζ, g₂ ζ)).2)

variable {k}

/-- **[ABBDeSS12b, Proposition 1] (Borel–Pompeiu) for the outgoing kernel, `Y ∈ Ω⁺`**: for `g₁`,
`g₂` of class `C¹` near `closure Ω⁺`, `C^K_Γ[G₁₂](Y) + T^K_Ω[𝒟^𝒦 G₁₂](Y) =
(−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, on first rows. -/
theorem helmCauchyPompeiuOut_inner (hk : k ≠ 0) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  refine (helmCauchyPompeiu_comb D k (isHelmProfile_helmProfileRe (n := n) hk)
    (isHelmProfile_helmProfileReIm (n := n) hk) (1 - Complex.I) Complex.I
    (K := helmKernelOut n k) (K' := helmKernelStarOut n k)
    (fun x => by rw [helmKernelOut, helmKernelOf_im]; module)
    (fun x => by rw [helmKernelStarOut, helmKernelStarOf_im]; module)
    (notMem_domainBoundary_of_mem_domainInner D hY) hU hsub hg₁ hg₂).trans ?_
  rw [helmCauchyPompeiuOf_inner D k (isHelmProfile_helmProfileRe hk) hY hU hsub hg₁ hg₂,
    helmCauchyPompeiuOf_inner D k (isHelmProfile_helmProfileReIm hk) hY hU hsub hg₁ hg₂]
  module

/-- **[ABBDeSS12b, Proposition 1] for the outgoing kernel, `Y ∈ Ω⁻`**: the same sum is `0`. -/
theorem helmCauchyPompeiuOut_outer (hk : k ≠ 0) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).1),
        hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
          (helmDiracRow n k g₁ g₂ x)).2)) = 0 := by
  refine (helmCauchyPompeiu_comb D k (isHelmProfile_helmProfileRe (n := n) hk)
    (isHelmProfile_helmProfileReIm (n := n) hk) (1 - Complex.I) Complex.I
    (K := helmKernelOut n k) (K' := helmKernelStarOut n k)
    (fun x => by rw [helmKernelOut, helmKernelOf_im]; module)
    (fun x => by rw [helmKernelStarOut, helmKernelStarOf_im]; module)
    (notMem_domainBoundary_of_mem_domainOuter D hY) hU hsub hg₁ hg₂).trans ?_
  rw [helmCauchyPompeiuOf_outer D k (isHelmProfile_helmProfileRe hk) hY hU hsub hg₁ hg₂,
    helmCauchyPompeiuOf_outer D k (isHelmProfile_helmProfileReIm hk) hY hU hsub hg₁ hg₂]
  module

private theorem hVolW_helmVolOut_eq_zero {Y : 𝔼} {g₁ g₂ : 𝔼 → 𝔸}
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    (hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
        (helmDiracRow n k g₁ g₂ x)).1),
      hVolW D (fun x => (circMul (-helmKernelOut n k (Y - x), -helmKernelStarOut n k (Y - x))
        (helmDiracRow n k g₁ g₂ x)).2)) = 0 := by
  have hrow : ∀ x ∈ domainInner D, helmDiracRow n k g₁ g₂ x = 0 := fun x hx => by
    have h := hmon x hx
    simp only [IsHelmholtzHMonogenicAt] at h
    simp [helmDiracRow, h.1, h.2]
  rw [Prod.mk_eq_zero]
  constructor <;> exact hVolW_eq_zero (D := D) fun x hx => by simp [hrow x hx, circMul]

/-- **[ABBDeSS12b, Proposition 2] (Cauchy formula) for the outgoing kernel, `Y ∈ Ω⁺`**: for
`G₁₂` of class `C¹` near `closure Ω⁺` and Helmholtz H-monogenic in `Ω⁺`,
`C^K_Γ[G₁₂](Y) = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`. -/
theorem helmMatrixCauchyOut_eq_of_isHelmholtzHMonogenicAt (hk : k ≠ 0) {Y : 𝔼}
    (hY : Y ∈ domainInner D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := helmCauchyPompeiuOut_inner D hk hY hU hsub hg₁ hg₂
  rwa [hVolW_helmVolOut_eq_zero D hmon, sub_zero] at h

/-- **[ABBDeSS12b, Proposition 2] for the outgoing kernel, `Y ∈ Ω⁻`**: `C^K_Γ[G₁₂](Y) = 0`. -/
theorem helmMatrixCauchyOut_eq_zero_of_isHelmholtzHMonogenicAt (hk : k ≠ 0) {Y : 𝔼}
    (hY : Y ∈ domainOuter D) (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHelmholtzHMonogenicAt k g₁ g₂ x) :
    helmMatrixCauchyOut n D k (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y = 0 := by
  have h := helmCauchyPompeiuOut_outer D hk hY hU hsub hg₁ hg₂
  rwa [hVolW_helmVolOut_eq_zero D hmon, sub_zero] at h

end Outgoing

/-! ## Proposition 3 for the outgoing kernel -/

section Teodorescu

variable {k : ℝ}

private theorem helmEuclidTeodOf_im (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {f : 𝔼 → ℛ} (hf : ContinuousOn (cliffordCoordinates f) Ω)
    {M : ℝ} (hfM : ∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M) (Y : 𝔼) :
    helmEuclidTeodOf n k (helmProfileIm n k) Ω f Y =
      helmEuclidTeodOf n k (helmProfileReIm n k) Ω f Y -
        helmEuclidTeodOf n k (helmProfileRe n k) Ω f Y := by
  obtain ⟨hd₁, hl₁', hl₁⟩ := isHelmProfile_helmProfileReIm (n := n) hk
  obtain ⟨hd₂, hl₂', hl₂⟩ := isHelmProfile_helmProfileRe (n := n) hk
  rw [helmProfileIm_eq]
  simp only [helmEuclidTeodOf]
  rw [eigenTransform_sub_profile hd₁ hl₁' hl₁ hd₂ hl₂' hl₂ hΩ hΩL (u := fun y => σₕ⁻¹ • f y) ?_
    (M := |σₕ⁻¹| * M) ?_, map_sub]
  · exact (hf.const_smul σₕ⁻¹).congr fun y _ => by simp [cliffordCoordinates_apply, map_smul]
  · intro y hy
    rw [map_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfM y hy) (abs_nonneg _)

private theorem helmEuclidTeodRotOf_im (hk : k ≠ 0) (s : 𝕊) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {f : 𝔼 → ℛ} (hf : ContinuousOn (cliffordCoordinates f) Ω)
    {M : ℝ} (hfM : ∀ y ∈ Ω, ‖𝔈 (f y)‖ ≤ M) (Y : 𝔼) :
    helmEuclidTeodRotOf n k (helmProfileIm n k) s Ω f Y =
      helmEuclidTeodRotOf n k (helmProfileReIm n k) s Ω f Y -
        helmEuclidTeodRotOf n k (helmProfileRe n k) s Ω f Y := by
  simp only [helmEuclidTeodRotOf]
  rw [helmEuclidTeodOf_im hk hΩ hΩL (f := fun y => spinAd (star s) (f y)) ?_
    (M := ‖(spinAdCoord (star s)).toContinuousLinearMap‖ * M) ?_, map_sub]
  · rw [cliffordCoordinates_spinAd]
    exact (spinAdCoord (star s)).continuous.comp_continuousOn hf
  · intro y hy
    rw [← spinAdCoord_apply]
    exact ((spinAdCoord (star s)).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hfM y hy) (norm_nonneg _))

private theorem helmTeodCOf_im (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω) {M : ℝ}
    (huM : PartsBoundedOn u Ω M) (Y : 𝔼) :
    helmTeodCOf n k (helmProfileIm n k) Ω u Y =
      helmTeodCOf n k (helmProfileReIm n k) Ω u Y - helmTeodCOf n k (helmProfileRe n k) Ω u Y := by
  simp only [helmTeodCOf]
  rw [helmEuclidTeodOf_im hk hΩ hΩL hu.re.continuousOn (fun y hy => (huM y hy).1),
    helmEuclidTeodOf_im hk hΩ hΩL hu.im.continuousOn (fun y hy => (huM y hy).2), cplx_sub_cplx]

private theorem helmTeodCJOf_im (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {u : 𝔼 → 𝔸} (hu : PartsContDiffOn u Ω) {M : ℝ}
    (huM : PartsBoundedOn u Ω M) (Y : 𝔼) :
    helmTeodCJOf n k (helmProfileIm n k) Ω u Y =
      helmTeodCJOf n k (helmProfileReIm n k) Ω u Y - helmTeodCJOf n k (helmProfileRe n k) Ω u Y := by
  simp only [helmTeodCJOf]
  rw [helmEuclidTeodRotOf_im hk _ hΩ hΩL hu.re.continuousOn (fun y hy => (huM y hy).1),
    helmEuclidTeodRotOf_im hk _ hΩ hΩL hu.im.continuousOn (fun y hy => (huM y hy).2),
    cplx_sub_cplx]

/-- **The Teodorescu transform of the regular imaginary part is the difference**:
`T_im = T_{re+im} − T_re` on bounded `C¹` data on a bounded open `Ω`. -/
theorem helmMatTeodOf_im (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) :
    helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂ =
      (fun x => (helmMatTeodOf n k (helmProfileReIm n k) Ω g₁ g₂).1 x -
          (helmMatTeodOf n k (helmProfileRe n k) Ω g₁ g₂).1 x,
        fun x => (helmMatTeodOf n k (helmProfileReIm n k) Ω g₁ g₂).2 x -
          (helmMatTeodOf n k (helmProfileRe n k) Ω g₁ g₂).2 x) := by
  simp only [helmMatTeodOf, helmTeod₁Of, helmTeod₂Of, helmTeodCOf_im hk hΩ hΩL hg₁ hM₁,
    helmTeodCOf_im hk hΩ hΩL hg₂ hM₂, helmTeodCJOf_im hk hΩ hΩL hg₁ hM₁,
    helmTeodCJOf_im hk hΩ hΩL hg₂ hM₂]
  congr 1 <;> funext x <;> module

private theorem helmDiracRow_smul_add {F₁ F₂ G₁ G₂ : 𝔼 → 𝔸} {x : 𝔼}
    (hF₁ : PartsDifferentiableAt F₁ x) (hF₂ : PartsDifferentiableAt F₂ x)
    (hG₁ : PartsDifferentiableAt G₁ x) (hG₂ : PartsDifferentiableAt G₂ x) (c d : ℂ) :
    helmDiracRow n k (fun y => c • F₁ y + d • G₁ y) (fun y => c • F₂ y + d • G₂ y) x =
      c • helmDiracRow n k F₁ F₂ x + d • helmDiracRow n k G₁ G₂ x := by
  simp only [helmDiracRow, hDiracZ, hDiracZDagger, cDirac_smul_add hF₁ hG₁,
    cDiracJ_smul_add hF₁ hG₁, cDirac_smul_add hF₂ hG₂, cDiracJ_smul_add hF₂ hG₂, Prod.smul_mk,
    Prod.mk_add_mk]
  congr 1 <;> module

private theorem helmMatTeodOf_im_aux (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼} (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    PartsDifferentiableAt (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).1 x ∧
      PartsDifferentiableAt (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).2 x ∧
      helmDiracRow n k (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).1
        (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).2 x = 0 := by
  have hri := isHelmProfile_helmProfileReIm (n := n) hk
  have hre := isHelmProfile_helmProfileRe (n := n) hk
  obtain ⟨d₁, d₂⟩ := partsDifferentiableAt_helmMatTeodOf k hri hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx
  obtain ⟨e₁, e₂⟩ := partsDifferentiableAt_helmMatTeodOf k hre hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx
  have h := helmDiracRow_smul_add (k := k) d₁ d₂ e₁ e₂ 1 (-1)
  have h₁ := d₁.smul_add e₁ 1 (-1)
  have h₂ := d₂.smul_add e₂ 1 (-1)
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at h h₁ h₂
  rw [helmMatTeodOf_im hk hΩ hΩL hg₁ hg₂ hM₁ hM₂]
  refine ⟨h₁, h₂, ?_⟩
  rw [h, helmMatTeodOf_spec k hri hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx,
    helmMatTeodOf_spec k hre hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx, sub_self]

/-- **`𝒟^𝒦 T_im[G₁₂] = 0`** for the regular imaginary part, in `Ω` and off `closure Ω`. -/
theorem helmMatTeodOf_im_spec (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼} (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    helmDiracRow n k (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).1
      (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).2 x = 0 :=
  (helmMatTeodOf_im_aux hk hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx).2.2

variable (n k) in
/-- **The outgoing Helmholtz matrix Teodorescu transform** `T^K_Ω[G₁₂]` [ABBDeSS12b, §4, p. 11]
for the outgoing kernel, on first rows: `T_re + i T_im`, the transform with the kernel
`𝓔_K = 𝓔_re + i 𝓔_im`. -/
def helmMatTeodOut (Ω : Set 𝔼) (g₁ g₂ : 𝔼 → 𝔸) : (𝔼 → 𝔸) × (𝔼 → 𝔸) :=
  (fun x => (helmMatTeodOf n k (helmProfileRe n k) Ω g₁ g₂).1 x +
      Complex.I • (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).1 x,
    fun x => (helmMatTeodOf n k (helmProfileRe n k) Ω g₁ g₂).2 x +
      Complex.I • (helmMatTeodOf n k (helmProfileIm n k) Ω g₁ g₂).2 x)

/-- **[ABBDeSS12b, Proposition 3] for the outgoing kernel**: for `G₁₂` of class `C¹` on a bounded
open `Ω` and bounded there, `𝒟^𝒦 T^K_Ω[G₁₂] = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂` in `Ω` and `0` off
`closure Ω`, on first rows. -/
theorem helmMatTeodOut_spec (hk : k ≠ 0) {Ω : Set 𝔼} (hΩ : IsOpen Ω) {L : ℝ}
    (hΩL : ∀ y ∈ Ω, euclideanNorm y ≤ L) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ Ω)
    (hg₂ : PartsContDiffOn g₂ Ω) {M : ℝ} (hM₁ : PartsBoundedOn g₁ Ω M)
    (hM₂ : PartsBoundedOn g₂ Ω M) {x : 𝔼} (hx : x ∈ Ω ∨ x ∉ closure Ω) :
    helmDiracRow n k (helmMatTeodOut n k Ω g₁ g₂).1 (helmMatTeodOut n k Ω g₁ g₂).2 x =
      (hermConst n • Ω.indicator g₁ x, hermConst n • Ω.indicator g₂ x) := by
  have hre := isHelmProfile_helmProfileRe (n := n) hk
  obtain ⟨e₁, e₂⟩ := partsDifferentiableAt_helmMatTeodOf k hre hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx
  obtain ⟨d₁, d₂, h0⟩ := helmMatTeodOf_im_aux hk hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx
  have h := helmDiracRow_smul_add (k := k) e₁ e₂ d₁ d₂ 1 Complex.I
  simp only [one_smul] at h
  rw [helmMatTeodOut, h, h0, helmMatTeodOf_spec k hre hΩ hΩL hg₁ hg₂ hM₁ hM₂ hx, smul_zero,
    add_zero]

end Teodorescu

end CliffordAnalysis
