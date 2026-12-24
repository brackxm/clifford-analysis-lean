/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.HermitianHardyCauchy
public import CliffordAnalysis.Hermitian.HermitianCauchySplitting
public import CliffordAnalysis.Hermitian.HolderMatrixCauchy

/-!
# The Hermitean Hilbert transform through the split Cauchy kernels

[BDeSLS20, §4, pp. 13–17] (F. Brackx, H. De Schepper, R. Lávička, V. Souček, *The Cauchy integral
formula in Hermitian, quaternionic and osp(4|2) Clifford analysis*). On a smooth domain `Γ⁺` of
`ℝ^{2n}` (`D : SmoothDomain (n + 1 + n + 1)`, the paper's `n` being `n + 1`), with the Hermitean
kernels `𝓔`, `𝓔†`, the surface elements `dσ_Z`, `dσ_{Z†}` of [BDKDeSPS09]
(`Hermitian/MatrixCauchy.lean`) and `c = (−1)^{n(n+1)/2}(2i)ⁿ` (`hermConst`); the principal values
`Pv ∫_{∂Γ}` at `Ξ ∈ ∂Γ` are the limits as `ε → 0+` of the integrals over `∂Γ ∩ {‖X − Ξ‖ > ε}`
(`hTrunc`), convergence of `ℂ_{2n}`-valued functions being that of the coordinates of both parts
(`TendstoC`), and `H`, `H|` are the Hilbert transform and its twisted companion on both parts
(`cplxHilbert`, `cplxTwistedHilbert`, `Hermitian/HolderMatrixCauchy.lean`):

* **Proposition 3, last claim** (p. 13): every `h ∈ 𝐇²(∂Γ)` (`hHardyBoundary`) satisfies the
  stronger (15) and (16), `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} h = 0 = ∫_{∂Γ} 𝓔†(X − Y) dσ_Z h` for
  `Y ∈ Γ⁺ ∪ Γ⁻` (`hIntegral_hermKernel_hermSurfaceDagger_eq_zero_of_mem_hHardyBoundary`), by the
  degree argument of Proposition 1 in place of the paper's homogeneous components: left
  multiplication by `β` maps `𝐇²(Γ⁺)` into itself with the boundary values, hence `𝐇²(∂Γ)` into
  itself, and (20) for `h` and `βh` forces both integrals to vanish;
* **the principal values of the two entries** (pointwise [BDKDeS08, (4.4)]): the entries of
  `𝓔 dΣ` only involve `E ν` and `E| ν|` (`hermKernel_hermSurface_entries`), so for a `ν`-Hölder
  density `g`, `Pv ∫ (𝓔 dσ_Z − 𝓔† dσ_{Z†}) g = ¼c (H[g] + H|[g])` and
  `Pv ∫ (𝓔† dσ_Z − 𝓔 dσ_{Z†}) g = ¼c (H|[g] − H[g])` (`tendstoC_hTrunc_hermCauchy_fst`,
  `tendstoC_hTrunc_hermCauchy_snd`, from `Pv ∫ E ν g = ½H[g]`, `Pv ∫ E| ν| g = ½H|[g]`:
  `tendstoC_hTrunc_kernelNormal`, `tendstoC_hTrunc_rotKernelNormal`);
* **Lemma 2** (p. 13): `(1/c) Pv ∫ (𝓔 dσ_Z − 𝓔† dσ_{Z†}) = ½`, `Pv ∫ 𝓔† dσ_Z = 0`,
  `Pv ∫ 𝓔 dσ_{Z†} = 0` (`tendstoC_hTrunc_hermLemma2`): `H[a] = a = H|[a]` for constants
  (`cplxHilbert_const`, in particular `H[1] = 1`), and the last two separately by the degree
  argument of Proposition 1 (`β 𝓔 dσ_{Z†} = 𝓔 dσ_{Z†} β − 2𝓔 dσ_{Z†}`,
  `β 𝓔† dσ_Z = 𝓔† dσ_Z β + 2𝓔† dσ_Z` on the truncations, against the constant densities `1` and
  `β`);
* **Lemma 3** (p. 14): for a `ν`-Hölder `h` satisfying (17), i.e. the second entry of its Hermitean
  Cauchy integral vanishing in `Γ⁺`, `H[h] = H|[h]` on `∂Γ`
  (`cplxHilbert_eq_cplxTwistedHilbert_of_condition17`, from the interior boundary value
  `P⁺[h, 0]` of `tendstoC_matrixCauchy_domainInner`), equivalently
  `Pv ∫ (𝓔† dσ_Z − 𝓔 dσ_{Z†}) h = 0` (`tendstoC_hTrunc_hermLemma3`);
* **Proposition 4** (p. 14): under (17), `H[h](Ξ) = (2/c) Pv ∫ (𝓔 dσ_Z − 𝓔† dσ_{Z†}) h`
  (`tendstoC_hTrunc_hermProposition4`); the constants satisfy (20) (`matrixCauchy_const_snd`), and
  `H[1] = 1` is `cplxHilbert_const`;
* **Example 1** (pp. 16–17): for `g` h-monogenic in `Γ⁺` and `C¹` near `closure Γ⁺`,
  `H[g|∂Γ] = g|∂Γ = H|[g|∂Γ]` (`cplxHilbert_of_hMonogenic`); for `f = F 𝔣₁† ⋯ 𝔣ₙ† I`, `F`
  holomorphic, the function (25) `−(1/c) ∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} hⁿ` is `f` in `Γ⁺` and `0` in
  `Γ⁻`, and `H[hⁿ] = hⁿ` (`hermExample1`).

Departures from the paper:

* densities are `ν`-Hölder on `∂Γ` (`0 < ν ≤ 1`, on the coordinates of both parts) where the paper
  says "smooth"; Example 1 assumes `F` of class `C¹` near `closure Γ⁺` (its trace is then
  Lipschitz on `∂Γ`); densities are `ℂ_{2n}`-valued, not only spinor-valued (Remark 3);
* the library's `dσ_{Z†}` has the opposite relative sign of the paper's `dσ_{z†}` and both carry
  the normalisation `−¼c(ν ± iν|)` (see `Hermitian/HermitianCauchySplitting.lean`): the paper's
  `(1/(−2i)ⁿ) Pv ∫ (E dσ_z + E† dσ_{z†})` is `(1/c) Pv ∫ (𝓔 dσ_Z − 𝓔† dσ_{Z†})`, its condition
  (17)/(20) integrand `E dσ_{z†} h + E† dσ_z h` is `𝓔† dσ_Z h − 𝓔 dσ_{Z†} h`, and the
  `(1/(−2i)ⁿ) ∫ E† dσ_{z†}` of (25) is `−(1/c) ∫ 𝓔† dσ_{Z†}`; the kernels are evaluated at
  `X − Ξ`, `X` on `∂Γ` ([BDKDeSPS09]'s `𝓔(Z − V)`);
* in Proposition 3 the integrals are taken against the representative `hermRep h` of the `L²`
  class `h`, the kernels being continuous on `∂Γ` for `Y ∉ ∂Γ`;
* Lemma 3 is stated through `H[h] = H|[h]` and the vanishing principal value of the second entry,
  obtained from the boundary value of the Hermitean Cauchy integral rather than from Lemma 1, 2 and
  the paper's subtraction of `h(Ξ)`; Proposition 4 then needs only (17).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct NNReal ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)
local notation "𝔼₂" => EuclideanSpace ℝ (Fin (n + 1 + n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1 + n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1 + n + 1)
local notation "𝛃" => CliffordGens.spinElt (complexEucGens (n + 1 + (n + 1)))

/-! ## Convergence of `ℂ_{2n}`-valued functions -/

section TendstoC

variable {α : Type*} {l : Filter α}

/-- A constant converges to itself. -/
private theorem tendstoC_const (v : 𝔸) : TendstoC (fun _ : α => v) l v :=
  ⟨tendsto_const_nhds, tendsto_const_nhds⟩

/-- Limits of `ℂ_{2n}`-valued functions are unique. -/
theorem TendstoC.unique [l.NeBot] {F : α → 𝔸} {v w : 𝔸} (hv : TendstoC F l v)
    (hw : TendstoC F l w) : v = w :=
  complexify_ext ((𝔈).injective (tendsto_nhds_unique hv.1 hw.1))
    ((𝔈).injective (tendsto_nhds_unique hv.2 hw.2))

/-- Differences of convergent `ℂ_{2n}`-valued functions converge. -/
theorem TendstoC.sub {F G : α → 𝔸} {v w : 𝔸} (hF : TendstoC F l v) (hG : TendstoC G l w) :
    TendstoC (fun Y => F Y - G Y) l (v - w) := by
  simpa only [← sub_eq_add_neg] using hF.add hG.neg

/-- **Left multiplication by a constant** preserves convergence. -/
theorem TendstoC.mul_left {F : α → 𝔸} {v : 𝔸} (hF : TendstoC F l v) (c : 𝔸) :
    TendstoC (fun Y => c * F Y) l (c * v) := by
  have e₁ : ∀ x : 𝔸, 𝔈 (complexifyRe (c * x)) =
      cliffordMulCoord _ (𝔈 (complexifyRe c)) (𝔈 (complexifyRe x)) -
        cliffordMulCoord _ (𝔈 (complexifyIm c)) (𝔈 (complexifyIm x)) := fun x => by
    rw [complexifyRe_mul, map_sub, cliffordMulCoord_apply, cliffordMulCoord_apply]
  have e₂ : ∀ x : 𝔸, 𝔈 (complexifyIm (c * x)) =
      cliffordMulCoord _ (𝔈 (complexifyRe c)) (𝔈 (complexifyIm x)) +
        cliffordMulCoord _ (𝔈 (complexifyIm c)) (𝔈 (complexifyRe x)) := fun x => by
    rw [complexifyIm_mul, map_add, cliffordMulCoord_apply, cliffordMulCoord_apply]
  refine ⟨?_, ?_⟩
  · simp only [e₁]
    exact (((cliffordMulCoord _ _).continuous.tendsto _).comp hF.1).sub
      (((cliffordMulCoord _ _).continuous.tendsto _).comp hF.2)
  · simp only [e₂]
    exact (((cliffordMulCoord _ _).continuous.tendsto _).comp hF.2).add
      (((cliffordMulCoord _ _).continuous.tendsto _).comp hF.1)

end TendstoC

/-! ## Truncated boundary integrals -/

variable {D : SmoothDomain (n + 1 + n + 1)}

variable (D) in
/-- **The truncated boundary integral** `∫_{∂Γ, ‖ζ − ξ‖ > ε} F dS` of a `ℂ_{2n}`-valued function;
the principal values `Pv ∫_{∂Γ}` of [BDeSLS20, §4] are its limits as `ε → 0+`. -/
def hTrunc (F : 𝔼₂ → 𝔸) (ξ : 𝔼₂) (ε : ℝ) : 𝔸 :=
  cInt (D.surfaceMeasure.restrict {ζ : 𝔼₂ | ε < ‖ζ - ξ‖}) F

section Trunc



private theorem cInt_hTrunc {ξ : 𝔼₂} {ε : ℝ} {F : 𝔼₂ → 𝔸}
    (hF : CCont (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}) F) :
    CInt (D.surfaceMeasure.restrict {ζ : 𝔼₂ | ε < ‖ζ - ξ‖}) F := by
  have hK : IsCompact (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}) :=
    D.isCompact_boundary.inter_right (isClosed_le continuous_const (by fun_prop))
  have h := hF.cInt (μ := D.surfaceMeasure) hK
  have hle : D.surfaceMeasure.restrict {ζ : 𝔼₂ | ε < ‖ζ - ξ‖} ≤
      D.surfaceMeasure.restrict (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}) :=
    Measure.restrict_mono_ae (D.ae_mem_boundary.mono fun ζ hζ (hs : ε < ‖ζ - ξ‖) =>
      (⟨hζ, le_of_lt hs⟩ : ζ ∈ D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}))
  exact ⟨h.1.mono_measure hle, h.2.mono_measure hle⟩

private theorem continuousOn_coord_fundamentalSolution_trunc {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun ζ => 𝔈 (fundamentalSolution (n + 1 + n + 1) (𝔢 ζ - 𝔢 ξ)))
      (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}) :=
  (continuousOn_fundamentalSolution_sub (𝔢 ξ)).comp (𝔢).continuous.continuousOn fun ζ hζ h => by
    have h2 : ε ≤ ‖ζ - ξ‖ := hζ.2
    rw [(𝔢).injective h, sub_self, norm_zero] at h2
    linarith

private theorem cCont_hermKernel_trunc {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    CCont (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}) (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ)) := by
  have hE := continuousOn_coord_fundamentalSolution_trunc (D := D) (ξ := ξ) hε
  exact ((CCont.real hE).add ((CCont.real (continuousOn_coord_spinAd (sJSpin n) hE)).smul
    Complex.I)).neg.congr fun _ _ => rfl

private theorem cCont_hermKernelDagger_trunc {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    CCont (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}) (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ)) := by
  have hE := continuousOn_coord_fundamentalSolution_trunc (D := D) (ξ := ξ) hε
  exact ((CCont.real hE).sub ((CCont.real (continuousOn_coord_spinAd (sJSpin n) hE)).smul
    Complex.I)).congr fun _ _ => rfl

private theorem cCont_tmul_mul {S : Set 𝔼₂} {a b : 𝔼₂ → ℛ}
    (ha : ContinuousOn (fun ζ => 𝔈 (a ζ)) S) (hb : ContinuousOn (fun ζ => 𝔈 (b ζ)) S) :
    CCont S (fun ζ => (1 : ℂ) ⊗ₜ[ℝ] (a ζ * b ζ)) :=
  ((CCont.real ha).mul (CCont.real hb)).congr fun ζ _ => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem cCont_kernelNormal_trunc {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    CCont (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖})
      (fun ζ => (1 : ℂ) ⊗ₜ[ℝ] (fundamentalSolution _ (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ)) :=
  cCont_tmul_mul (continuousOn_coord_fundamentalSolution_trunc hε)
    ((continuousOn_coord_cliffordNormal D).mono inter_subset_left)

private theorem cCont_rotKernelNormal_trunc {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    CCont (D.boundary ∩ {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖})
      (fun ζ => (1 : ℂ) ⊗ₜ[ℝ] (rotFundamentalSolution (sJSpin n) (𝔢 ζ - 𝔢 ξ) *
        rotNormal D (sJSpin n) ζ)) :=
  cCont_tmul_mul (continuousOn_coord_spinAd (sJSpin n)
      (continuousOn_coord_fundamentalSolution_trunc hε))
    (continuousOn_coord_spinAd (sJSpin n)
      ((continuousOn_coord_cliffordNormal D).mono inter_subset_left))

/-- The entries of `𝓔 dΣ` in any complex algebra, with `𝓔 = −(e + ij)`, `𝓔† = e − ij`,
`dσ = k(ν − iν')`, `dσ† = k(ν + iν')`. -/
private theorem entries_aux {R : Type*} [Ring R] [Algebra ℂ R] (e j ν ν' a : R) (k : ℂ) :
    -(e + Complex.I • j) * (k • (ν - Complex.I • ν')) * a -
        (e - Complex.I • j) * (k • (ν + Complex.I • ν')) * a =
      (-2 * k) • (e * ν * a + j * ν' * a) ∧
    (e - Complex.I • j) * (k • (ν - Complex.I • ν')) * a -
        -(e + Complex.I • j) * (k • (ν + Complex.I • ν')) * a =
      (-2 * k) • (j * ν' * a - e * ν * a) := by
  simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul,
    smul_add, smul_sub, smul_smul, neg_add, mul_assoc]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring_nf

/-- **The entries of `𝓔 dΣ` on a density** ([BDKDeS08, (4.4)] pointwise): with `w = X − Ξ`,
`𝓔 dσ_Z a − 𝓔† dσ_{Z†} a = ½c (E ν a + E| ν| a)` and
`𝓔† dσ_Z a − 𝓔 dσ_{Z†} a = ½c (E| ν| a − E ν a)`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`. -/
theorem hermKernel_hermSurface_entries (w : 𝔼) (ζ : 𝔼₂) (a : 𝔸) :
    hermKernel w * hermSurface D ζ * a - hermKernelDagger w * hermSurfaceDagger D ζ * a =
        (hermConst n / 2) • ((1 : ℂ) ⊗ₜ (fundamentalSolution _ w * cliffordNormal D ζ) * a +
          (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) w * rotNormal D (sJSpin n) ζ) * a) ∧
      hermKernelDagger w * hermSurface D ζ * a - hermKernel w * hermSurfaceDagger D ζ * a =
        (hermConst n / 2) •
          ((1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) w * rotNormal D (sJSpin n) ζ) * a -
            (1 : ℂ) ⊗ₜ (fundamentalSolution _ w * cliffordNormal D ζ) * a) := by
  have he : (1 : ℂ) ⊗ₜ[ℝ] (fundamentalSolution _ w * cliffordNormal D ζ) =
      (1 : ℂ) ⊗ₜ[ℝ] fundamentalSolution _ w * (1 : ℂ) ⊗ₜ[ℝ] cliffordNormal D ζ := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hj : (1 : ℂ) ⊗ₜ[ℝ] (rotFundamentalSolution (sJSpin n) w * rotNormal D (sJSpin n) ζ) =
      (1 : ℂ) ⊗ₜ[ℝ] rotFundamentalSolution (sJSpin n) w *
        (1 : ℂ) ⊗ₜ[ℝ] rotNormal D (sJSpin n) ζ := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  have hc : -2 * (-(1 / 4 : ℂ) * hermConst n) = hermConst n / 2 := by ring
  have h := entries_aux ((1 : ℂ) ⊗ₜ[ℝ] fundamentalSolution _ w)
    ((1 : ℂ) ⊗ₜ[ℝ] rotFundamentalSolution (sJSpin n) w) ((1 : ℂ) ⊗ₜ[ℝ] cliffordNormal D ζ)
    ((1 : ℂ) ⊗ₜ[ℝ] rotNormal D (sJSpin n) ζ) a (-(1 / 4 : ℂ) * hermConst n)
  rw [hc] at h
  rw [he, hj]
  exact h

/-- The truncated integral of `E ν g` is the truncated Cauchy integral, on both parts. -/
private theorem hTrunc_kernelNormal (g : 𝔼₂ → 𝔸) (ξ : 𝔼₂) (ε : ℝ) :
    hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ) *
        g ζ) ξ ε =
      cplx (hypersurfaceCauchyTrunc D (reF g) ξ ε) (hypersurfaceCauchyTrunc D (imF g) ξ ε) := by
  rw [hTrunc, cInt_one_tmul_mul]
  rfl

/-- The truncated integral of `E| ν| g` is the truncated twisted Cauchy integral. -/
private theorem hTrunc_rotKernelNormal (g : 𝔼₂ → 𝔸) (ξ : 𝔼₂) (ε : ℝ) :
    hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - 𝔢 ξ) *
        rotNormal D (sJSpin n) ζ) * g ζ) ξ ε =
      cplx (rotCauchyTrunc D (sJSpin n) (reF g) ξ ε)
        (rotCauchyTrunc D (sJSpin n) (imF g) ξ ε) := by
  rw [hTrunc, cInt_one_tmul_mul]
  rfl

end Trunc

/-! ## Principal values of Hölder densities -/

section PrincipalValue

variable {L ν : ℝ≥0}

private theorem tendsto_coord_hypersurfaceCauchyTrunc {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {u : 𝔼₂ → ℛ}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => 𝔈 (hypersurfaceCauchyTrunc D u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • hypersurfaceHilbert D u ξ))) := by
  have h := (tendsto_two_smul_hypersurfaceCauchyTrunc_of_holderOnWith D (by omega) hν hν1 hu
    hξ).const_smul (2 : ℝ)⁻¹
  rw [map_smul]
  refine h.congr fun ε => ?_
  rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private theorem rotCauchyTrunc_eq' (u : 𝔼₂ → ℛ) (ξ : 𝔼₂) (ε : ℝ) :
    rotCauchyTrunc D (sJSpin n) u ξ ε =
      spinAd (sJSpin n)
        (hypersurfaceCauchyTrunc D (fun ζ => spinAd (star (sJSpin n)) (u ζ)) ξ ε) := by
  rw [rotCauchyTrunc, hypersurfaceCauchyTrunc]
  simp_rw [rotKernel_eq, ← spinAdCoord_apply]
  rw [(spinAdCoord _).integral_comp_comm]
  simp [spinAdCoord]

private theorem tendsto_coord_rotCauchyTrunc {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {u : 𝔼₂ → ℛ}
    (hu : HolderOnWith L ν (fun ζ => 𝔈 (u ζ)) D.boundary) (hξ : ξ ∈ D.boundary) :
    Tendsto (fun ε => 𝔈 (rotCauchyTrunc D (sJSpin n) u ξ ε)) (𝓝[>] 0)
      (𝓝 (𝔈 ((2 : ℝ)⁻¹ • rotHilbert D (sJSpin n) u ξ))) := by
  have e₁ : ∀ ε, 𝔈 (rotCauchyTrunc D (sJSpin n) u ξ ε) = spinAdCoord (sJSpin n)
      (𝔈 (hypersurfaceCauchyTrunc D (fun ζ => spinAd (star (sJSpin n)) (u ζ)) ξ ε)) := fun ε => by
    rw [spinAdCoord_apply, rotCauchyTrunc_eq']
  have e₂ : 𝔈 ((2 : ℝ)⁻¹ • rotHilbert D (sJSpin n) u ξ) = spinAdCoord (sJSpin n)
      (𝔈 ((2 : ℝ)⁻¹ • hypersurfaceHilbert D (fun ζ => spinAd (star (sJSpin n)) (u ζ)) ξ)) := by
    simp only [spinAdCoord_apply, rotHilbert, map_smul]
  simp only [e₁, e₂]
  exact ((spinAdCoord (sJSpin n)).continuous.tendsto _).comp
    (tendsto_coord_hypersurfaceCauchyTrunc hν hν1 (holderOnWith_spinAd (star (sJSpin n)) hu) hξ)

private theorem two_inv_smul_cplx (A B : ℛ) :
    (2 : ℂ)⁻¹ • cplx A B = cplx ((2 : ℝ)⁻¹ • A) ((2 : ℝ)⁻¹ • B) := by
  have h : (2 : ℂ)⁻¹ = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  refine complexify_ext ?_ ?_ <;>
    simp only [h, complexifyRe_smul, complexifyIm_smul, Complex.ofReal_re, Complex.ofReal_im,
      complexifyRe_cplx, complexifyIm_cplx, zero_smul, sub_zero, add_zero]

/-- **`Pv ∫ E ν g = ½ H[g]`**: the truncated integrals of `E(X − Ξ) ν g` converge to `½ H[g](Ξ)`
for a `ν`-Hölder density. -/
theorem tendstoC_hTrunc_kernelNormal {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - 𝔢 ξ) *
        cliffordNormal D ζ) * g ζ) ξ ε) (𝓝[>] 0) ((2 : ℂ)⁻¹ • cplxHilbert D g ξ) := by
  simp only [hTrunc_kernelNormal, cplxHilbert, two_inv_smul_cplx]
  exact tendstoC_cplx (tendsto_coord_hypersurfaceCauchyTrunc hν hν1 hr hξ)
    (tendsto_coord_hypersurfaceCauchyTrunc hν hν1 hi hξ)

/-- **`Pv ∫ E| ν| g = ½ H|[g]`** for a `ν`-Hölder density. -/
theorem tendstoC_hTrunc_rotKernelNormal {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n)
        (𝔢 ζ - 𝔢 ξ) * rotNormal D (sJSpin n) ζ) * g ζ) ξ ε) (𝓝[>] 0)
      ((2 : ℂ)⁻¹ • cplxTwistedHilbert D g ξ) := by
  simp only [hTrunc_rotKernelNormal, cplxTwistedHilbert, two_inv_smul_cplx]
  exact tendstoC_cplx (tendsto_coord_rotCauchyTrunc hν hν1 hr hξ)
    (tendsto_coord_rotCauchyTrunc hν hν1 hi hξ)

private theorem cCont_of_holder (hν : 0 < ν) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) : CCont D.boundary g :=
  ⟨hr.continuousOn hν, hi.continuousOn hν⟩

/-- The two truncated entries of the Hermitean Cauchy integral through `E ν g` and `E| ν| g`. -/
private theorem hTrunc_entries {ξ : 𝔼₂} {g : 𝔼₂ → 𝔸} (hg : CCont D.boundary g) {ε : ℝ}
    (hε : 0 < ε) :
    hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * g ζ) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * g ζ) ξ ε =
      (hermConst n / 2) • (hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - 𝔢 ξ) *
          cliffordNormal D ζ) * g ζ) ξ ε +
        hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - 𝔢 ξ) *
          rotNormal D (sJSpin n) ζ) * g ζ) ξ ε) ∧
    hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * g ζ) ξ ε -
        hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * g ζ) ξ ε =
      (hermConst n / 2) • (hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n)
          (𝔢 ζ - 𝔢 ξ) * rotNormal D (sJSpin n) ζ) * g ζ) ξ ε -
        hTrunc D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - 𝔢 ξ) *
          cliffordNormal D ζ) * g ζ) ξ ε) := by
  have hgK := hg.mono (inter_subset_left (t := {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}))
  have cS := (cCont_hermSurface (D := D)).mono (inter_subset_left (t := {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}))
  have cSd := (cCont_hermSurfaceDagger (D := D)).mono
    (inter_subset_left (t := {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}))
  have i₁ := cInt_hTrunc (((cCont_hermKernel_trunc (D := D) hε).mul cS).mul hgK)
  have i₂ := cInt_hTrunc (((cCont_hermKernelDagger_trunc (D := D) hε).mul cSd).mul hgK)
  have i₃ := cInt_hTrunc (((cCont_hermKernel_trunc (D := D) hε).mul cSd).mul hgK)
  have i₄ := cInt_hTrunc (((cCont_hermKernelDagger_trunc (D := D) hε).mul cS).mul hgK)
  have iP := cInt_hTrunc ((cCont_kernelNormal_trunc (D := D) hε).mul hgK)
  have iQ := cInt_hTrunc ((cCont_rotKernelNormal_trunc (D := D) hε).mul hgK)
  constructor
  · simp only [hTrunc]
    rw [← cInt_sub i₁ i₂, ← cInt_add iP iQ, ← cInt_smul _ (iP.add iQ)]
    exact cInt_congr fun ζ => (hermKernel_hermSurface_entries _ ζ (g ζ)).1
  · simp only [hTrunc]
    rw [← cInt_sub i₄ i₃, ← cInt_sub iQ iP, ← cInt_smul _ (iQ.sub iP)]
    exact cInt_congr fun ζ => (hermKernel_hermSurface_entries _ ζ (g ζ)).2

/-- **The principal value of the first entry** of the Hermitean Cauchy integral at `Ξ ∈ ∂Γ`, for a
`ν`-Hölder density `g`: `Pv ∫_{∂Γ} (𝓔 dσ_Z − 𝓔† dσ_{Z†}) g = ¼c (H[g](Ξ) + H|[g](Ξ))`. -/
theorem tendstoC_hTrunc_hermCauchy_fst {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * g ζ) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * g ζ) ξ ε)
      (𝓝[>] 0) ((hermConst n / 4) • (cplxHilbert D g ξ + cplxTwistedHilbert D g ξ)) := by
  have h := ((tendstoC_hTrunc_kernelNormal hν hν1 hr hi hξ).add
    (tendstoC_hTrunc_rotKernelNormal hν hν1 hr hi hξ)).const_smul (hermConst n / 2)
  have e : (hermConst n / 4) • (cplxHilbert D g ξ + cplxTwistedHilbert D g ξ) =
      (hermConst n / 2) • ((2 : ℂ)⁻¹ • cplxHilbert D g ξ +
        (2 : ℂ)⁻¹ • cplxTwistedHilbert D g ξ) := by module
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ((hTrunc_entries (cCont_of_holder hν hr hi) hε).1).symm

/-- **The principal value of the second entry** of the Hermitean Cauchy integral at `Ξ ∈ ∂Γ`:
`Pv ∫_{∂Γ} (𝓔† dσ_Z − 𝓔 dσ_{Z†}) g = ¼c (H|[g](Ξ) − H[g](Ξ))`. -/
theorem tendstoC_hTrunc_hermCauchy_snd {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {g : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF g ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF g ζ)) D.boundary) (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * g ζ)
        ξ ε - hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * g ζ) ξ ε)
      (𝓝[>] 0) ((hermConst n / 4) • (cplxTwistedHilbert D g ξ - cplxHilbert D g ξ)) := by
  have h := ((tendstoC_hTrunc_rotKernelNormal hν hν1 hr hi hξ).sub
    (tendstoC_hTrunc_kernelNormal hν hν1 hr hi hξ)).const_smul (hermConst n / 2)
  have e : (hermConst n / 4) • (cplxTwistedHilbert D g ξ - cplxHilbert D g ξ) =
      (hermConst n / 2) • ((2 : ℂ)⁻¹ • cplxTwistedHilbert D g ξ -
        (2 : ℂ)⁻¹ • cplxHilbert D g ξ) := by module
  rw [e]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ((hTrunc_entries (cCont_of_holder hν hr hi) hε).2).symm

end PrincipalValue

/-! ## Lemma 2: the principal values of the kernels -/

section Lemma2



private theorem holderOnWith_const_coord (a : 𝔸) :
    HolderOnWith 0 1 (fun ζ => 𝔈 (reF (fun _ : 𝔼₂ => a) ζ)) D.boundary ∧
      HolderOnWith 0 1 (fun ζ => 𝔈 (imF (fun _ : 𝔼₂ => a) ζ)) D.boundary :=
  ⟨fun _ _ _ _ => by simp [reF], fun _ _ _ _ => by simp [imF]⟩

variable (D) in
/-- **`H[a] = a` and `H|[a] = a`** for a constant density `a ∈ ℂ_{2n}`; in particular the
well-known `H[1] = 1` of [BDeSLS20, p. 14]. -/
theorem cplxHilbert_const (a : 𝔸) (ξ : 𝔼₂) :
    cplxHilbert D (fun _ => a) ξ = a ∧ cplxTwistedHilbert D (fun _ => a) ξ = a := by
  have hH : ∀ b : ℛ, hypersurfaceHilbert D (fun _ => b) ξ = b := fun b => by
    simp [hypersurfaceHilbert]
  constructor
  · change cplx (hypersurfaceHilbert D (fun _ => complexifyRe a) ξ)
      (hypersurfaceHilbert D (fun _ => complexifyIm a) ξ) = a
    rw [hH, hH, cplx_re_im]
  · change cplx (rotHilbert D (sJSpin n) (fun _ => complexifyRe a) ξ)
      (rotHilbert D (sJSpin n) (fun _ => complexifyIm a) ξ) = a
    rw [rotHilbert, rotHilbert, hH, hH, spinAd_spinAd_star, spinAd_spinAd_star, cplx_re_im]

private theorem tendstoC_hTrunc_fst_const {ξ : 𝔼₂} (a : 𝔸) (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * a) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * a) ξ ε)
      (𝓝[>] 0) ((hermConst n / 2) • a) := by
  have h := tendstoC_hTrunc_hermCauchy_fst (D := D) one_pos le_rfl
    (holderOnWith_const_coord (D := D) a).1 (holderOnWith_const_coord (D := D) a).2 hξ
  rw [(cplxHilbert_const D a ξ).1, (cplxHilbert_const D a ξ).2] at h
  have e : (hermConst n / 4) • (a + a) = (hermConst n / 2) • a := by module
  rwa [e] at h

private theorem tendstoC_hTrunc_snd_const {ξ : 𝔼₂} (a : 𝔸) (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * a)
        ξ ε - hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * a) ξ ε)
      (𝓝[>] 0) 0 := by
  have h := tendstoC_hTrunc_hermCauchy_snd (D := D) one_pos le_rfl
    (holderOnWith_const_coord (D := D) a).1 (holderOnWith_const_coord (D := D) a).2 hξ
  rwa [(cplxHilbert_const D a ξ).1, (cplxHilbert_const D a ξ).2, sub_self, smul_zero] at h

/-- The truncated integral of `𝓔 dσ_{Z†}` against the constant `β`: `∫ 𝓔 dσ_{Z†} β =
β ∫ 𝓔 dσ_{Z†} + 2 ∫ 𝓔 dσ_{Z†}`. -/
private theorem hTrunc_hermKernel_hermSurfaceDagger_spinElt {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * 𝛃) ξ ε =
      𝛃 * hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε +
        (2 : ℂ) • hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε := by
  have i := cInt_hTrunc ((cCont_hermKernel_trunc (D := D) (ξ := ξ) hε).mul
    ((cCont_hermSurfaceDagger (D := D)).mono (inter_subset_left (t := {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}))))
  simp only [hTrunc]
  rw [← cInt_mul_left _ i, ← cInt_smul _ i, ← cInt_add (i.mul_left _) (i.smul _)]
  exact cInt_congr fun ζ => by
    rw [spinElt_mul_hermKernel_mul_hermSurfaceDagger]; abel

/-- `∫ 𝓔† dσ_Z β = β ∫ 𝓔† dσ_Z − 2 ∫ 𝓔† dσ_Z` on the truncations. -/
private theorem hTrunc_hermKernelDagger_hermSurface_spinElt {ξ : 𝔼₂} {ε : ℝ} (hε : 0 < ε) :
    hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * 𝛃) ξ ε =
      𝛃 * hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε -
        (2 : ℂ) • hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε := by
  have i := cInt_hTrunc ((cCont_hermKernelDagger_trunc (D := D) (ξ := ξ) hε).mul
    ((cCont_hermSurface (D := D)).mono (inter_subset_left (t := {ζ : 𝔼₂ | ε ≤ ‖ζ - ξ‖}))))
  simp only [hTrunc]
  rw [← cInt_mul_left _ i, ← cInt_smul _ i, ← cInt_sub (i.mul_left _) (i.smul _)]
  exact cInt_congr fun ζ => by
    rw [spinElt_mul_hermKernelDagger_mul_hermSurface]; abel

/-- **[BDeSLS20, Lemma 2], p. 13**: at a boundary point `Ξ ∈ ∂Γ`, with
`c = (−1)^{n(n+1)/2}(2i)ⁿ`,
(i) `(1/c) Pv ∫_{∂Γ} (𝓔(X − Ξ) dσ_Z − 𝓔†(X − Ξ) dσ_{Z†}) = ½`,
(ii) `Pv ∫_{∂Γ} 𝓔†(X − Ξ) dσ_Z = 0`, (iii) `Pv ∫_{∂Γ} 𝓔(X − Ξ) dσ_{Z†} = 0`, the principal values
being the limits of the integrals over `∂Γ ∩ {‖X − Ξ‖ > ε}` as `ε → 0+`. (i) and the difference of
(ii) and (iii) are `H[1] = 1 = H|[1]`; (ii) and (iii) separately follow by the degree argument:
`β A_ε = A_ε β − 2A_ε` and `β B_ε = B_ε β + 2B_ε` for the truncations `A_ε`, `B_ε` of (iii), (ii),
so `2(A_ε + B_ε) = β(B_ε − A_ε) − (B_ε β − A_ε β)` tends to `0` with `B_ε − A_ε` (the
truncated integrals of `(𝓔† dσ_Z − 𝓔 dσ_{Z†})` against the constants `1` and `β`). -/
theorem tendstoC_hTrunc_hermLemma2 {ξ : 𝔼₂} (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε)
      (𝓝[>] 0) ((hermConst n / 2) • (1 : 𝔸)) ∧
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε)
      (𝓝[>] 0) 0 ∧
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε)
      (𝓝[>] 0) 0 := by
  have h1 := tendstoC_hTrunc_fst_const (D := D) 1 hξ
  have s1 := tendstoC_hTrunc_snd_const (D := D) 1 hξ
  have sβ := tendstoC_hTrunc_snd_const (D := D) 𝛃 hξ
  simp only [mul_one] at h1 s1
  set a := fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ) ξ ε
  set b := fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ) ξ ε
  have hsum : TendstoC (fun ε => a ε + b ε) (𝓝[>] 0) 0 := by
    have h := ((s1.mul_left 𝛃).sub sβ).const_smul (2 : ℂ)⁻¹
    rw [mul_zero, sub_zero, smul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [hTrunc_hermKernel_hermSurfaceDagger_spinElt hε,
      hTrunc_hermKernelDagger_hermSurface_spinElt hε]
    simp only [a, b, mul_sub]
    module
  have hz : (2 : ℂ)⁻¹ • ((0 : 𝔸) - 0) = 0 := by simp
  have hz' : (2 : ℂ)⁻¹ • ((0 : 𝔸) + 0) = 0 := by simp
  refine ⟨h1, ?_, ?_⟩
  · have h := (hsum.add s1).const_smul (2 : ℂ)⁻¹
    rw [hz'] at h
    refine h.congr' (Eventually.of_forall fun ε => ?_)
    simp only [a, b]
    module
  · have h := (hsum.sub s1).const_smul (2 : ℂ)⁻¹
    rw [hz] at h
    refine h.congr' (Eventually.of_forall fun ε => ?_)
    simp only [a, b]
    module

end Lemma2

/-! ## Lemma 3 and Proposition 4 -/

section Lemma3

variable {L ν : ℝ≥0}

/-- **[BDeSLS20, Lemma 3], p. 14, as `H[h] = H|[h]`**: for a `ν`-Hölder density `h` satisfying
(17), the vanishing in `Γ⁺` of the second entry of its Hermitean Cauchy integral, the Hilbert
transform and its twisted companion agree on `∂Γ`: the second entry of the interior boundary value
`P⁺[h, 0]` is `¼c(H|[h] − H[h])`, and it is the limit of `0`. -/
theorem cplxHilbert_eq_cplxTwistedHilbert_of_condition17 {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1)
    {h : 𝔼₂ → 𝔸} (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF h ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF h ζ)) D.boundary)
    (h17 : ∀ Y ∈ domainInner D, (matrixCauchy D h (fun _ => 0) Y).2 = 0)
    (hξ : ξ ∈ D.boundary) : cplxHilbert D h ξ = cplxTwistedHilbert D h ξ := by
  have hp : IsHolderPair D L ν h (fun _ => 0) :=
    ⟨hr, hi, fun _ _ _ _ => by simp [reF], fun _ _ _ _ => by simp [imF]⟩
  have hξb : 𝔢 ξ ∈ domainBoundary D := (mem_domainBoundary_euclideanSpaceEquiv D).2 hξ
  have : (𝓝[domainInner D] (𝔢 ξ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (domainBoundary_subset_closure_domainInner D hξb)
  have h1 := (tendstoC_matrixCauchy_domainInner hν hν1 hp hξ).2
  have h2 : TendstoC (fun Y => (matrixCauchy D h (fun _ => 0) Y).2)
      (𝓝[domainInner D] (𝔢 ξ)) 0 := by
    refine (tendstoC_const 0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Y hY
    exact (h17 Y hY).symm
  have h3 := h1.unique h2
  simp only [matCauchyPlus, sub_zero, add_zero] at h3
  have e : (hermConst n / 2) • (-((2 : ℂ)⁻¹ • (h ξ + cplxHilbert D h ξ)) +
      (2 : ℂ)⁻¹ • (h ξ + cplxTwistedHilbert D h ξ)) =
        (hermConst n / 4) • (cplxTwistedHilbert D h ξ - cplxHilbert D h ξ) := by module
  rw [e, smul_eq_zero, sub_eq_zero] at h3
  exact (h3.resolve_left (div_ne_zero hermConst_ne_zero (by norm_num))).symm

/-- **[BDeSLS20, Lemma 3], p. 14**: for a `ν`-Hölder density `h` satisfying (17), at every
`Ξ ∈ ∂Γ`, `Pv ∫_{∂Γ} (𝓔†(X − Ξ) dσ_Z h − 𝓔(X − Ξ) dσ_{Z†} h) = 0` (the paper's
`Pv ∫ (E dσ_{z†} + E† dσ_z) h = 0`, with the library's relative sign of `dσ_{Z†}`). -/
theorem tendstoC_hTrunc_hermLemma3 {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {h : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF h ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF h ζ)) D.boundary)
    (h17 : ∀ Y ∈ domainInner D, (matrixCauchy D h (fun _ => 0) Y).2 = 0)
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * h ζ)
        ξ ε - hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * h ζ) ξ ε)
      (𝓝[>] 0) 0 := by
  have h1 := tendstoC_hTrunc_hermCauchy_snd hν hν1 hr hi hξ
  rwa [cplxHilbert_eq_cplxTwistedHilbert_of_condition17 hν hν1 hr hi h17 hξ, sub_self,
    smul_zero] at h1

/-- **[BDeSLS20, Proposition 4], p. 14**: for a `ν`-Hölder density `h` satisfying (17) (in
particular (20)), the Hilbert transform at `Ξ ∈ ∂Γ` is
`H[h](Ξ) = (2/c) Pv ∫_{∂Γ} (𝓔(X − Ξ) dσ_Z h − 𝓔†(X − Ξ) dσ_{Z†} h)`, i.e. the principal value
tends to `½c H[h](Ξ)`, `c = (−1)^{n(n+1)/2}(2i)ⁿ`. -/
theorem tendstoC_hTrunc_hermProposition4 {ξ : 𝔼₂} (hν : 0 < ν) (hν1 : ν ≤ 1) {h : 𝔼₂ → 𝔸}
    (hr : HolderOnWith L ν (fun ζ => 𝔈 (reF h ζ)) D.boundary)
    (hi : HolderOnWith L ν (fun ζ => 𝔈 (imF h ζ)) D.boundary)
    (h17 : ∀ Y ∈ domainInner D, (matrixCauchy D h (fun _ => 0) Y).2 = 0)
    (hξ : ξ ∈ D.boundary) :
    TendstoC (fun ε => hTrunc D (fun ζ => hermKernel (𝔢 ζ - 𝔢 ξ) * hermSurface D ζ * h ζ) ξ ε -
        hTrunc D (fun ζ => hermKernelDagger (𝔢 ζ - 𝔢 ξ) * hermSurfaceDagger D ζ * h ζ) ξ ε)
      (𝓝[>] 0) ((hermConst n / 2) • cplxHilbert D h ξ) := by
  have h1 := tendstoC_hTrunc_hermCauchy_fst hν hν1 hr hi hξ
  rw [← cplxHilbert_eq_cplxTwistedHilbert_of_condition17 hν hν1 hr hi h17 hξ] at h1
  have e : (hermConst n / 4) • (cplxHilbert D h ξ + cplxHilbert D h ξ) =
      (hermConst n / 2) • cplxHilbert D h ξ := by module
  rwa [e] at h1

/-- **[BDeSLS20, p. 14], the constants satisfy (20)**: for a constant density `a`, the second entry
of the Hermitean Cauchy integral vanishes off `∂Γ` (Lemma 1 (ii), (iii)); with
`cplxHilbert_const` and Proposition 4 this is the check `H[1] = 1`. -/
theorem matrixCauchy_const_snd {a : 𝔸} {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D) :
    (matrixCauchy D (fun _ => a) (fun _ => 0) Y).2 = 0 := by
  have h := matrixCauchy_eq_of_hMonogenic (g := fun _ => a) hY isOpen_univ (subset_univ _)
    (partsContDiffOn_const a) fun x _ => hMonogenic_const a x
  rw [h]
  split_ifs <;> rfl

end Lemma3

/-! ## Proposition 3: (15) and (16) on `𝐇²(∂Γ)` -/

section Proposition3

local notation "𝔽" => EuclideanSpace ℝ (Finset (Fin (n + 1 + n + 1)))
local notation "κ" => cliffordEuclideanCoord (n + 1 + n + 1)

/-- Left multiplication by `a ∈ ℝ_{0,2n}` in the Euclidean coordinates. -/
private def coordMul (a : ℛ) : 𝔽 →L[ℝ] 𝔽 :=
  LinearMap.toContinuousLinearMap
    ((κ : ℛ →ₗ[ℝ] 𝔽) ∘ₗ LinearMap.mulLeft ℝ a ∘ₗ ((κ).symm : 𝔽 →ₗ[ℝ] ℛ))

private theorem coordMul_apply (a : ℛ) (v : 𝔽) : coordMul a v = κ (a * (κ).symm v) := rfl

/-- Left multiplication by `a ∈ ℝ_{0,2n}` on `L²(∂Γ)`. -/
private def mulL2 (a : ℛ) : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D :=
  ContinuousLinearMap.compLpL (p := 2) (μ := D.surfaceMeasure) (coordMul a)

private theorem mulL2_ae (a : ℛ) (f : HypersurfaceL2 D) :
    mulL2 a f =ᵐ[D.surfaceMeasure] fun ζ => κ (a * (κ).symm (f ζ)) :=
  (coordMul a).coeFn_compLpL f

/-- Left multiplication by `c ∈ ℂ_{2n}` on `L²(∂Γ; ℂ_{2n})`, on both parts. -/
private def hermMulL2 (c : 𝔸) (h : HermL2 D) : HermL2 D :=
  WithLp.toLp 2 (mulL2 (complexifyRe c) (pairOf h).1 + mulL2 (-complexifyIm c) (pairOf h).2,
    mulL2 (complexifyRe c) (pairOf h).2 + mulL2 (complexifyIm c) (pairOf h).1)

private theorem continuous_hermMulL2 (c : 𝔸) : Continuous (hermMulL2 (D := D) c) := by
  have h₁ : Continuous fun h : HermL2 D => (pairOf h).1 :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp _ _ _)
  have h₂ : Continuous fun h : HermL2 D => (pairOf h).2 :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp _ _ _)
  exact (WithLp.prod_continuous_toLp _ _ _).comp
    ((((mulL2 _).continuous.comp h₁).add ((mulL2 _).continuous.comp h₂)).prodMk
      (((mulL2 _).continuous.comp h₂).add ((mulL2 _).continuous.comp h₁)))

private theorem hermRep_hermMulL2 (c : 𝔸) (h : HermL2 D) :
    hermRep (hermMulL2 c h) =ᵐ[D.surfaceMeasure] fun ζ => c * hermRep h ζ := by
  filter_upwards [Lp.coeFn_add (mulL2 (complexifyRe c) (pairOf h).1)
      (mulL2 (-complexifyIm c) (pairOf h).2),
    Lp.coeFn_add (mulL2 (complexifyRe c) (pairOf h).2) (mulL2 (complexifyIm c) (pairOf h).1),
    mulL2_ae (complexifyRe c) (pairOf h).1, mulL2_ae (-complexifyIm c) (pairOf h).2,
    mulL2_ae (complexifyRe c) (pairOf h).2, mulL2_ae (complexifyIm c) (pairOf h).1]
    with ζ e₁ e₂ e₃ e₄ e₅ e₆
  simp only [hermRep, hermMulL2, pairOf, WithLp.ofLp_toLp] at e₁ e₂ ⊢
  rw [e₁, e₂, Pi.add_apply, Pi.add_apply, e₃, e₄, e₅, e₆]
  refine complexify_ext ?_ ?_ <;>
    simp only [map_add, LinearEquiv.symm_apply_apply, complexifyRe_cplx, complexifyIm_cplx,
      complexifyRe_mul, complexifyIm_mul, neg_mul, sub_eq_add_neg]

private theorem hasInnerBoundaryValue_mul_add {U V : 𝔼 → ℛ} {u v : HypersurfaceL2 D}
    (hU' : ContinuousOn (cliffordCoordinates U) (domainInner D))
    (hV' : ContinuousOn (cliffordCoordinates V) (domainInner D))
    (hU : HasInnerBoundaryValue D U u) (hV : HasInnerBoundaryValue D V v) (p q : ℛ) :
    HasInnerBoundaryValue D (fun x => p * U x + q * V x) (mulL2 p u + mulL2 q v) := by
  refine ((((mulL2 p).continuous.tendsto u).comp hU).add
    (((mulL2 q).continuous.tendsto v).comp hV)).congr' ?_
  filter_upwards [eventually_memLp_innerTrace hU', eventually_memLp_innerTrace hV'] with t h₁ h₂
  have h₃ : MemLp (fun ξ => κ (innerTrace D (fun x => p * U x + q * V x) t ξ)) 2
      D.surfaceMeasure :=
    (((coordMul p).comp_memLp' h₁).add ((coordMul q).comp_memLp' h₂)).ae_eq
      (Eventually.of_forall fun ξ => by
        simp only [Function.comp_apply, Pi.add_apply, coordMul_apply,
          LinearEquiv.symm_apply_apply, innerTrace, map_add])
  show mulL2 p (boundaryL2 D (innerTrace D U t)) + mulL2 q (boundaryL2 D (innerTrace D V t)) = _
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_add (mulL2 p (boundaryL2 D (innerTrace D U t)))
      (mulL2 q (boundaryL2 D (innerTrace D V t))),
    mulL2_ae p (boundaryL2 D (innerTrace D U t)), mulL2_ae q (boundaryL2 D (innerTrace D V t)),
    boundaryL2_ae_eq h₁, boundaryL2_ae_eq h₂, boundaryL2_ae_eq h₃] with ξ e₁ e₂ e₃ e₄ e₅ e₆
  rw [e₁, Pi.add_apply, e₂, e₃, e₄, e₅, e₆]
  simp only [LinearEquiv.symm_apply_apply, innerTrace, map_add]

private theorem cliffordCoordinates_mul_add (p q : ℛ) (U V : 𝔼 → ℛ) :
    cliffordCoordinates (fun x => p * U x + q * V x) = fun x =>
      cliffordMulCoord _ (𝔈 p) (cliffordCoordinates U x) +
        cliffordMulCoord _ (𝔈 q) (cliffordCoordinates V x) :=
  funext fun x => by simp only [cliffordCoordinates_apply, cliffordMulCoord_apply, map_add]

/-- Left multiplication by `β` maps `𝐇²(Γ⁺)` into itself, with the boundary values. -/
private theorem spinElt_mul_mem_hHardyDomain {F : 𝔼 → 𝔸} (hF : F ∈ hHardyDomain D)
    {g : HermL2 D} (hg : HasInnerBoundaryValueC F g) :
    (fun x => 𝛃 * F x) ∈ hHardyDomain D ∧
      HasInnerBoundaryValueC (fun x => 𝛃 * F x) (hermMulL2 𝛃 g) := by
  obtain ⟨⟨h₁, h₂⟩, hmon, -⟩ := hF
  have s₁ : ContDiffOn ℝ ∞ (cliffordCoordinates (reF F)) (domainInner D) := h₁
  have s₂ : ContDiffOn ℝ ∞ (cliffordCoordinates (imF F)) (domainInner D) := h₂
  have hsm : PartsSmoothOn (fun x => 𝛃 * F x) (domainInner D) := by
    refine ⟨?_, ?_⟩
    · show ContDiffOn ℝ _ _ _
      rw [reF_mul_left, cliffordCoordinates_mul_add]
      exact ((cliffordMulCoord _ (𝔈 (complexifyRe 𝛃))).contDiff.comp_contDiffOn s₁).add
        ((cliffordMulCoord _ (𝔈 (-complexifyIm 𝛃))).contDiff.comp_contDiffOn s₂)
    · show ContDiffOn ℝ _ _ _
      rw [imF_mul_left, cliffordCoordinates_mul_add]
      exact ((cliffordMulCoord _ (𝔈 (complexifyRe 𝛃))).contDiff.comp_contDiffOn s₂).add
        ((cliffordMulCoord _ (𝔈 (complexifyIm 𝛃))).contDiff.comp_contDiffOn s₁)
  have hbv : HasInnerBoundaryValueC (fun x => 𝛃 * F x) (hermMulL2 𝛃 g) := by
    refine ⟨?_, ?_⟩
    · rw [reF_mul_left]
      exact hasInnerBoundaryValue_mul_add s₁.continuousOn s₂.continuousOn hg.1 hg.2 _ _
    · rw [imF_mul_left]
      exact hasInnerBoundaryValue_mul_add s₂.continuousOn s₁.continuousOn hg.2 hg.1 _ _
  refine ⟨⟨hsm, fun x hx => hMonogenic_spinElt_mul ?_ (hmon x hx), _, hbv⟩, hbv⟩
  have hn := (isOpen_domainInner D).mem_nhds hx
  exact ⟨(s₁.differentiableOn (by simp) x hx).differentiableAt hn,
    (s₂.differentiableOn (by simp) x hx).differentiableAt hn⟩

private theorem mem_hHardyBoundary_hermMulL2 {h : HermL2 D} (hh : h ∈ hHardyBoundary D) :
    hermMulL2 𝛃 h ∈ hHardyBoundary D := by
  refine map_mem_closure (continuous_hermMulL2 𝛃) hh ?_
  rintro g ⟨F, hF, hg⟩
  exact ⟨fun x => 𝛃 * F x, (spinElt_mul_mem_hHardyDomain hF hg).1,
    (spinElt_mul_mem_hHardyDomain hF hg).2⟩

/-- A kernel continuous on `∂Γ` against an `L²` density is integrable. -/
private theorem cInt_mul_hermRep {K : 𝔼₂ → 𝔸} (hK : CCont D.boundary K) (g : HermL2 D) :
    CInt D.surfaceMeasure (fun ζ => K ζ * hermRep g ζ) := by
  have hb : ∀ {W : 𝔼₂ → ℛ}, ContinuousOn (fun ζ => 𝔈 (W ζ)) D.boundary →
      ∀ f : HypersurfaceL2 D,
        Integrable (fun ζ => leftMulL2 (n := n + 1 + n) (𝔈 (W ζ)) (f ζ)) D.surfaceMeasure := by
    intro W hW f
    have hc : ContinuousOn (fun ζ => leftMulL2 (n := n + 1 + n) (𝔈 (W ζ))) D.boundary :=
      (leftMulL2 (n := n + 1 + n)).continuous.comp_continuousOn hW
    obtain ⟨M, hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
    have hm : AEStronglyMeasurable (fun ζ => leftMulL2 (n := n + 1 + n) (𝔈 (W ζ)))
        D.surfaceMeasure := by
      have := hc.aestronglyMeasurable (μ := D.surfaceMeasure)
        D.isCompact_boundary.isClosed.measurableSet
      rwa [Measure.restrict_eq_self_of_ae_mem D.ae_mem_boundary] at this
    exact integrable_clm_apply_of_memLp hm (D.ae_mem_boundary.mono fun ζ hζ => hM ζ hζ)
      (Lp.memLp f)
  refine ⟨((hb hK.1 (pairOf g).1).sub (hb hK.2 (pairOf g).2)).congr
    (Eventually.of_forall fun ζ => ?_), ((hb hK.1 (pairOf g).2).add
      (hb hK.2 (pairOf g).1)).congr (Eventually.of_forall fun ζ => ?_)⟩ <;>
    simp only [Pi.sub_apply, Pi.add_apply, reF, imF, hermRep, complexifyRe_mul, complexifyIm_mul,
      complexifyRe_cplx, complexifyIm_cplx, map_sub, map_add, ← cliffordMulCoord_apply,
      coord_cliffordEuclideanCoord_symm, leftMulL2_apply]

/-- The second entry of the Hermitean Cauchy transform of an `L²` density:
`g₂ = −∫ 𝓔 dσ_{Z†} h + ∫ 𝓔† dσ_Z h`. -/
private theorem hermCauchyTransform_snd_eq_hIntegral (g : HermL2 D) {Y : 𝔼}
    (hY : Y ∉ domainBoundary D) :
    (hermCauchyTransform D g Y).2 =
      -hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep g ζ) +
        hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep g ζ) := by
  have hA := cInt_mul_hermRep ((cCont_hermKernel_trace hY).mul (cCont_hermSurfaceDagger (D := D))) g
  have hB := cInt_mul_hermRep ((cCont_hermKernelDagger_trace hY).mul (cCont_hermSurface (D := D))) g
  have h0 : hermRep (0 : HermL2 D) =ᵐ[D.surfaceMeasure] fun _ => 0 := by
    filter_upwards [Lp.coeFn_zero (E := 𝔽) (p := 2) (μ := D.surfaceMeasure)] with ζ hζ
    simp only [hermRep, pairOf, WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, hζ,
      Pi.zero_apply, map_zero]
    exact cplx_eq_zero_iff.2 ⟨rfl, rfl⟩
  have e : (fun ζ => (circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (hermRep g ζ, hermRep (0 : HermL2 D) ζ)).2)
        =ᵐ[D.surfaceMeasure] fun ζ =>
          -(hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep g ζ) +
            hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep g ζ := by
    filter_upwards [h0] with ζ hζ
    rw [hζ]
    simp only [circMul, mul_zero, add_zero, zero_add, mul_neg_tmul, neg_mul_tmul, add_mul]
  rw [hermCauchyTransform, matrixCauchyL2, matrixCauchy]
  dsimp only [pairOf, WithLp.ofLp_toLp]
  rw [hIntegral_congr_ae e, hIntegral_eq_cInt, cInt_add hA.neg hB, cInt_neg]
  rfl

/-- **[BDeSLS20, Proposition 3, last claim], p. 13**: every `h ∈ 𝐇²(∂Γ)` satisfies the stronger
conditions (15) and (16), `∫_{∂Γ} 𝓔(X − Y) dσ_{Z†} h = 0` and `∫_{∂Γ} 𝓔†(X − Y) dσ_Z h = 0` for
`Y ∈ Γ⁺ ∪ Γ⁻`. The degree argument of Proposition 1: `𝐇²(∂Γ)` is stable under left multiplication
by `β` (so is `𝐇²(Γ⁺)`, and boundary values and the `L²` closure follow), (20) holds for `h` and
`βh` (`hermCauchyTransform_snd_eq_zero_of_mem_hHardyBoundary`), and
`A(βh) = (β + 2) A(h)`, `B(βh) = (β − 2) B(h)` for the integrals `A`, `B` of (15), (16). -/
theorem hIntegral_hermKernel_hermSurfaceDagger_eq_zero_of_mem_hHardyBoundary {h : HermL2 D}
    (hh : h ∈ hHardyBoundary D) {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep h ζ) = 0 ∧
      hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep h ζ) = 0 := by
  have hA := cInt_mul_hermRep ((cCont_hermKernel_trace hY).mul (cCont_hermSurfaceDagger (D := D))) h
  have hB := cInt_mul_hermRep ((cCont_hermKernelDagger_trace hY).mul (cCont_hermSurface (D := D))) h
  have h0 := hermCauchyTransform_snd_eq_zero_of_mem_hHardyBoundary hh hY
  have hβ := hermCauchyTransform_snd_eq_zero_of_mem_hHardyBoundary
    (mem_hHardyBoundary_hermMulL2 hh) hY
  rw [hermCauchyTransform_snd_eq_hIntegral _ hY] at h0 hβ
  have eA : hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
      hermRep (hermMulL2 𝛃 h) ζ) = hIntegral D (fun ζ =>
        𝛃 * (hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep h ζ) +
          (2 : ℂ) • (hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep h ζ)) := by
    refine hIntegral_congr_ae ((hermRep_hermMulL2 𝛃 h).mono fun ζ hζ => ?_)
    dsimp only
    rw [hζ, ← mul_assoc, ← mul_assoc, mul_assoc 𝛃,
      eq_add_of_sub_eq (spinElt_mul_hermKernel_mul_hermSurfaceDagger D _ ζ).symm, add_mul,
      smul_mul_assoc, mul_assoc]
  have eB : hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ *
      hermRep (hermMulL2 𝛃 h) ζ) = hIntegral D (fun ζ =>
        𝛃 * (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep h ζ) -
          (2 : ℂ) • (hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep h ζ)) := by
    refine hIntegral_congr_ae ((hermRep_hermMulL2 𝛃 h).mono fun ζ hζ => ?_)
    dsimp only
    rw [hζ, ← mul_assoc, ← mul_assoc, mul_assoc 𝛃,
      eq_sub_of_add_eq (spinElt_mul_hermKernelDagger_mul_hermSurface D _ ζ).symm, sub_mul,
      smul_mul_assoc, mul_assoc]
  rw [eA, eB, hIntegral_eq_cInt, cInt_add (hA.mul_left _) (hA.smul _), cInt_mul_left _ hA,
    cInt_smul _ hA, hIntegral_eq_cInt, cInt_sub (hB.mul_left _) (hB.smul _), cInt_mul_left _ hB,
    cInt_smul _ hB] at hβ
  rw [hIntegral_eq_cInt, hIntegral_eq_cInt] at h0 ⊢
  set a := cInt D.surfaceMeasure
    (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurfaceDagger D ζ * hermRep h ζ)
  set b := cInt D.surfaceMeasure
    (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurface D ζ * hermRep h ζ)
  have hb : b = a := by rw [← sub_eq_zero, ← h0]; abel
  rw [hb] at hβ
  have h4 : (4 : ℂ) • a = 0 := by
    rw [← neg_eq_zero, ← hβ]; module
  have ha : a = 0 := (smul_eq_zero.1 h4).resolve_left (by norm_num)
  exact ⟨ha, hb.trans ha⟩

end Proposition3

/-! ## Example 1: the Hilbert transform of boundary values of h-monogenic functions -/

section Example1

/-- **`H[h] = h = H|[h]` for the boundary values of an h-monogenic function** [BDeSLS20, p. 17]:
for `g` h-monogenic in `Γ⁺` and of class `C¹` near `closure Γ⁺`, both `H` and `H|` reproduce its
trace on `∂Γ` (`H[g] = g` part by part from the Euclidean case; `H|[g] = H[g]` by Lemma 3, the
condition (17) being the second entry of the Hermitean Cauchy formula). -/
theorem cplxHilbert_of_hMonogenic {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U)
    (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) {ξ : 𝔼₂}
    (hξ : ξ ∈ D.boundary) :
    cplxHilbert D (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) ∧
      cplxTwistedHilbert D (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) := by
  have hmon' : ∀ x ∈ domainInner D, smoothDirac (reF g) x = 0 ∧ smoothDirac (imF g) x = 0 :=
    fun x hx => cplx_eq_zero_iff.1 (hmon x hx).1
  have hre := hypersurfaceHilbert_of_monogenic_inner (D := D) (by omega) hU hsub hg.re
    (fun x hx => (hmon' x hx).1) hξ
  have him := hypersurfaceHilbert_of_monogenic_inner (D := D) (by omega) hU hsub hg.im
    (fun x hx => (hmon' x hx).2) hξ
  have h1 : cplxHilbert D (fun ζ => g (𝔢 ζ)) ξ = g (𝔢 ξ) := by
    change cplx (hypersurfaceHilbert D (fun ζ => reF g (𝔢 ζ)) ξ)
      (hypersurfaceHilbert D (fun ζ => imF g (𝔢 ζ)) ξ) = _
    rw [hre, him]
    exact cplx_re_im _
  have hbU : domainBoundary D ⊆ U := (domainBoundary_subset_closure_domainInner D).trans hsub
  obtain ⟨L₁, hL₁⟩ := mem_lipschitzSubmodule_of_cliffordContDiffOn hU hbU hg.re
  obtain ⟨L₂, hL₂⟩ := mem_lipschitzSubmodule_of_cliffordContDiffOn hU hbU hg.im
  have hr : HolderOnWith (max L₁ L₂) 1 (fun ζ => 𝔈 (reF (fun ζ => g (𝔢 ζ)) ζ)) D.boundary :=
    holderOnWith_one.2 (hL₁.weaken (le_max_left _ _))
  have hi : HolderOnWith (max L₁ L₂) 1 (fun ζ => 𝔈 (imF (fun ζ => g (𝔢 ζ)) ζ)) D.boundary :=
    holderOnWith_one.2 (hL₂.weaken (le_max_right _ _))
  have h17 : ∀ Y ∈ domainInner D, (matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y).2 = 0 :=
    fun Y hY => by rw [matrixCauchy_eq_of_hMonogenic (Or.inl hY) hU hsub hg hmon]; simp [hY]
  exact ⟨h1, (cplxHilbert_eq_cplxTwistedHilbert_of_condition17 one_pos le_rfl hr hi h17
    hξ).symm.trans h1⟩

private theorem hMonogenic_smul_topSpinor {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U)
    (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) :
    ∀ x ∈ domainInner D, cDirac (fun y => φ y • topSpinor n) x = 0 ∧
      cDiracJ (fun y => φ y • topSpinor n) x = 0 := fun x hx =>
  (hMonogenic_smul_topSpinor_iff ((hφ.differentiableOn one_ne_zero x
    (hsub (subset_closure hx))).differentiableAt (hU.mem_nhds (hsub (subset_closure hx))))).2
      (hhol x hx)

/-- **[BDeSLS20, Example 1, (25)], pp. 16–17**: for `F` holomorphic in `Γ⁺` and of class `C¹`
near `closure Γ⁺`, `f = F 𝔣₁† ⋯ 𝔣ₙ† I` and its trace `hⁿ = f|∂Γ`, the function
`g(Y) = −(1/c) ∫_{∂Γ} 𝓔†(X − Y) dσ_{Z†} hⁿ` (the paper's `(1/(−2i)ⁿ) ∫ E† dσ_{z†} hⁿ`, library
normalisation `c = (−1)^{n(n+1)/2}(2i)ⁿ`) equals `f` in `Γ⁺` and vanishes in `Γ⁻`, and
`H[hⁿ] = hⁿ` (and `H|[hⁿ] = hⁿ`) on `∂Γ`. -/
theorem hermExample1 {U : Set 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {φ : 𝔼 → ℂ} (hφ : ContDiffOn ℝ 1 φ U) (hhol : ∀ x ∈ domainInner D, ∀ j, dzbar n φ x j = 0) :
    (∀ Y ∈ domainInner D, -(hermConst n)⁻¹ • hIntegral D (fun ζ =>
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * (φ (𝔢 ζ) • topSpinor n)) =
        φ Y • topSpinor n) ∧
      (∀ Y ∈ domainOuter D, hIntegral D (fun ζ =>
        hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ * (φ (𝔢 ζ) • topSpinor n)) = 0) ∧
      ∀ ξ ∈ D.boundary,
        cplxHilbert D (fun ζ => φ (𝔢 ζ) • topSpinor n) ξ = φ (𝔢 ξ) • topSpinor n ∧
          cplxTwistedHilbert D (fun ζ => φ (𝔢 ζ) • topSpinor n) ξ = φ (𝔢 ξ) • topSpinor n := by
  have hg := partsContDiffOn_smul_const hφ (topSpinor n)
  have hm := hMonogenic_smul_topSpinor (D := D) hU hsub hφ hhol
  refine ⟨fun Y hY => ?_, fun Y hY => ?_, fun ξ hξ => cplxHilbert_of_hMonogenic hU hsub hg hm hξ⟩
  · have h := (hermCauchy_topSpinor hU hsub hφ hhol hY).2.1
    have hI : hIntegral D (fun ζ => hermKernelDagger (𝔢 ζ - Y) * hermSurfaceDagger D ζ *
        (φ (𝔢 ζ) • topSpinor n)) = -(hermConst n • φ Y • topSpinor n) := by rw [h, neg_neg]
    rw [hI, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hermConst_ne_zero, one_smul]
  · have hYi : Y ∉ domainInner D := fun h => by
      rw [mem_domainOuter_iff] at hY
      rw [mem_domainInner_iff] at h
      linarith
    have h1 := hermCauchy_split (g := fun y => φ y • topSpinor n) (Or.inr hY) hU hsub hg hm
    beta_reduce at h1
    simp only [hYi, ↓reduceIte] at h1
    have e : hIntegral D (fun ζ => hermKernel (𝔢 ζ - Y) * hermSurface D ζ *
        (φ (𝔢 ζ) • topSpinor n)) = 0 := by
      simp only [mul_assoc, mul_smul_comm, hermSurface_mul_topSpinor, smul_zero, mul_zero]
      rw [hIntegral_eq_cInt]
      exact cInt_eq_zero_of_ae (Eventually.of_forall fun _ => rfl)
    rw [e, zero_sub, neg_eq_zero] at h1
    exact h1

end Example1

end CliffordAnalysis
