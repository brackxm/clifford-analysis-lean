/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.HyperplaneRadonKernels
public import CliffordAnalysis.Spherical.GeneralizedHilbertSobolev
public import CliffordAnalysis.Hardy.HilbertDiracBoundary
public import ClassicalAnalysis.DistributionTheory.PrincipalValueInverse

/-!
# The Radon transform of the Clifford–Hilbert transforms

[BDKD07, §5]. The Radon transform of `ClassicalAnalysis/Fourier/HyperplaneRadon.lean` on Clifford-valued
functions: in the coordinates `e_A` (`cliffordRadon`, linear in the sense of [BDKD07, (5.1)],
`cliffordRadon_eq_sum`), and, for the convolution of a Clifford-valued tempered distribution `A`
with `f = ∑_J f_J e_J`, `f_J` complex Schwartz functions, read through every `ℓ`:
`ℓ((A ∗ f)(x)) = ∑_{I,J} ℓ(e_Ie_J)(A_I ∗ f_J)(x)` (`cliffordConvolveAt`).

* `cliffordRadon_eq_sum`, `cliffordRadon_add_smul`, `cliffordRadon_comp_add` — [BDKD07, (5.1)],
  the real linearity and Lemma 5.2 (i); `radonTransform_cliffordConvolution` — Lemma 5.2 (iii);
* `exists_schwartz_cliffordConvolveAt`, `radonTransform_cliffordConvolveAt`,
  `fourier_radonTransform_cliffordConvolveAt` — for `F[A] = cℓ(S)` and `F[f_J]` with compact support
  off the origin, `R[ℓ(A ∗ f)](n, s) = ∑_J F⁻¹[q ↦ c ℓ(S(qn)e_J) F[f_J](qn)](s)`; the three cases
  `…_of_even`, `…_of_odd`, `…_of_odd_pow` for `S = |ξ|^{−k}R(ξ)`, `R` homogeneous of degree `d`;
* `radonTransform_cliffordConvolveAt_hilbertFamily` — **[BDKD07, Proposition 5.3]**,
  `R[𝓗f](n, s) = i n 𝓗_{u→s}[R[f](n, u)](s)` (`ē₀` dropped, as in [BDKD05bb]'s CK reading);
* `IsCliffordMonogenicHomogeneous.radonTransform_cliffordConvolveAt_tStar`, `…_uStar`, `…_vStar`,
  `IsVectorMonogenicHomogeneous.radonTransform_cliffordConvolveAt_wStar` — **[BDKD07,
  Proposition 5.4]**, with the Fourier transform of `W_{−m−p,p}` as a function
  (`isFunctionDist_fourier_wStar_kernel`);
* `IsCliffordMonogenicHomogeneous.radonTransform_cliffordConvolveAt_hilbertPFamily` — **[BDKD07,
  Proposition 5.5]**, with (5.10), (5.11) and (5.13) (`radonTransform_polyDeriv`);
* `cliffordRadon_hilbertKernel` — **[BDKD07, (5.7)]**: `R[H](n, u) = n̄ (1/π)(1/u)`, `u ≠ 0`; (5.6) and
  (5.8) (`cliffordRadon_hilbertKernel_eq_gegenbauer`,
  `tendsto_cliffordRadon_hilbertKernel_principalValue`);
* `integral_planeWave_mul_temperedConvolve_hilbertFamily`, `hilbertSymbol_smul`, `smul_eq_iff_wedge`,
  `sign_eq_neg_vecAt_mul_vecAt`, `sign_smul_vecAt_eq` — **[BDKD07, Example 6.1]**.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module Real
open scoped ContDiff SchwartzMap FourierTransform InnerProductSpace LineDeriv

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin m)
local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝐛" => euclideanCliffordBasis m

/-! ## The Radon transform of Clifford-valued functions -/

variable (m) in
/-- **The Radon transform of a Clifford-valued function**, in the coordinates `e_A`:
`R[f](n, s) = ∫_{⟨x, n⟩ = s} f`. -/
def cliffordRadon (n : 𝔼) (f : 𝔼 → EuclideanCliffordAlgebra m) (s : ℝ) :
    EuclideanCliffordAlgebra m :=
  (𝔈).symm (radonTransform n (fun x => 𝔈 (f x)) s)

/-- **[BDKD07, (5.1)]**: `R[∑_A e_Af_A](n, s) = ∑_A e_A R[f_A](n, s)`, for integrable sections. -/
theorem cliffordRadon_eq_sum {n : 𝔼} {f : 𝔼 → EuclideanCliffordAlgebra m} {s : ℝ}
    (hf : Integrable fun y : (ℝ ∙ n)ᗮ => 𝔈 (f (s • n + y))) :
    cliffordRadon m n f s = ∑ A, radonTransform n (fun x => 𝔈 (f x) A) s • 𝐛 A := by
  rw [cliffordRadon, ← (𝐛).sum_repr ((𝔈).symm _)]
  refine Finset.sum_congr rfl fun A _ => ?_
  change 𝔈 ((𝔈).symm _) A • _ = _
  rw [LinearEquiv.apply_symm_apply, radonTransform, radonTransform]
  congr 1
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin m) => ℝ) A).integral_comp_comm
    hf).symm

/-- **The real linearity of `R`** [BDKD07, §5]: `R[af + bg] = aR[f] + bR[g]`. -/
theorem cliffordRadon_add_smul {n : 𝔼} {f g : 𝔼 → EuclideanCliffordAlgebra m} {s : ℝ}
    (hf : Integrable fun y : (ℝ ∙ n)ᗮ => 𝔈 (f (s • n + y)))
    (hg : Integrable fun y : (ℝ ∙ n)ᗮ => 𝔈 (g (s • n + y))) (a b : ℝ) :
    cliffordRadon m n (fun x => a • f x + b • g x) s =
      a • cliffordRadon m n f s + b • cliffordRadon m n g s := by
  simp only [cliffordRadon, radonTransform, map_add, map_smul]
  have h := integral_add (hf.smul a) (hg.smul b)
  simp only [Pi.smul_apply, integral_smul] at h
  rw [h, map_add, map_smul, map_smul]

/-- **Translation** [BDKD07, Lemma 5.2 (i)]: `R[f(· + t)](n, s) = R[f](n, s + ⟨t, n⟩)`. -/
theorem cliffordRadon_comp_add {n : 𝔼} (hn : ‖n‖ = 1) (f : 𝔼 → EuclideanCliffordAlgebra m)
    (t : 𝔼) (s : ℝ) :
    cliffordRadon m n (fun x => f (x + t)) s = cliffordRadon m n f (s + ⟪t, n⟫_ℝ) := by
  rw [cliffordRadon, radonTransform_comp_add hn (fun x => 𝔈 (f x)), cliffordRadon]

open scoped Convolution in
/-- **The convolution rule** [BDKD07, Lemma 5.2 (iii)] for Clifford-valued Schwartz functions
`f₁ = ∑_I u_I e_I`, `f₂ = ∑_J v_J e_J`, read through `ℓ`: `ℓ(f₁ ∗ f₂) = ∑_{I,J} ℓ(e_Ie_J) u_I ∗ v_J`
and `R[f₁ ∗ f₂](n, s) = (R[f₁](n, ·) ∗ R[f₂](n, ·))(s)`. -/
theorem radonTransform_cliffordConvolution {n : 𝔼} (hn : ‖n‖ = 1)
    (u v : Finset (Fin m) → 𝓢(𝔼, ℂ)) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (fun x => ∑ I : Finset (Fin m) × Finset (Fin m), (ℓ (𝐛 I.1 * 𝐛 I.2) : ℂ) *
        (⇑(u I.1) ⋆[ContinuousLinearMap.mul ℂ ℂ] ⇑(v I.2)) x) s =
      ∑ I : Finset (Fin m) × Finset (Fin m), (ℓ (𝐛 I.1 * 𝐛 I.2) : ℂ) *
        (radonTransform n (u I.1) ⋆[ContinuousLinearMap.mul ℂ ℂ] radonTransform n (v I.2)) s := by
  have e : (fun x => ∑ I : Finset (Fin m) × Finset (Fin m), (ℓ (𝐛 I.1 * 𝐛 I.2) : ℂ) *
      (⇑(u I.1) ⋆[ContinuousLinearMap.mul ℂ ℂ] ⇑(v I.2)) x) =
      ⇑(∑ I : Finset (Fin m) × Finset (Fin m), (ℓ (𝐛 I.1 * 𝐛 I.2) : ℂ) •
        SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) (u I.1) (v I.2) : 𝓢(𝔼, ℂ)) :=
    funext fun x => by simp [sum_apply, SchwartzMap.convolution_apply]
  rw [e, ← radonSchwartz_apply hn, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_smul, smul_apply, smul_eq_mul, radonSchwartz_apply hn, ← radonTransform_convolution hn]
  congr 1
  congr 1
  funext x
  exact SchwartzMap.convolution_apply _ _ _ x

/-! ## Clifford-valued convolutions read through `ℓ` -/

variable (m) in
/-- **`ℓ((A ∗ f)(x))`** for a Clifford-valued tempered distribution `A`, read through every `ℓ`, and
`f = ∑_J f_J e_J` with Schwartz coordinates `f_J`: `∑_{I,J} ℓ(e_Ie_J)(A_I ∗ f_J)(x)`,
`A_I = A(e_I^*)`, the pointwise form of `IsCliffordConvolution`. -/
def cliffordConvolveAt (A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ))
    (u : Finset (Fin m) → 𝓢(𝔼, ℂ)) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (x : 𝔼) : ℂ :=
  ∑ I : Finset (Fin m) × Finset (Fin m),
    (ℓ (𝐛 I.1 * 𝐛 I.2) : ℂ) * temperedConvolve (A ((𝐛).coord I.1)) (u I.2) x

/-- `ℓ(xe_J) = ∑_I x_I ℓ(e_Ie_J)`. -/
theorem dual_mul_basis_eq_sum (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m))
    (x : EuclideanCliffordAlgebra m) (J : Finset (Fin m)) :
    ℓ (x * 𝐛 J) = ∑ I, (𝐛).coord I x * ℓ (𝐛 I * 𝐛 J) := by
  conv_lhs => rw [← (𝐛).sum_repr x]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, Basis.coord_apply]

/-- **`ℓ(A ∗ f)` is a sum of Schwartz functions** `g_J` with `F[g_J] = cℓ(S e_J) F[f_J]`, for
`F[A] = cℓ(S)` with `ℓ(S)` smooth off the origin and `F[f_J]` with compact support off the origin. -/
theorem exists_schwartz_cliffordConvolveAt
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ)} {c : ℂ}
    {S : 𝔼 → EuclideanCliffordAlgebra m}
    (hS : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      ContDiffOn ℝ ∞ (fun ξ => ℓ (S ξ)) {0}ᶜ)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ (S ξ) : ℂ))
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ∃ g : Finset (Fin m) → 𝓢(𝔼, ℂ), cliffordConvolveAt m A u ℓ = (fun x => ∑ J, g J x) ∧
      ∀ J ξ, 𝓕 (g J) ξ = c * (ℓ (S ξ * 𝐛 J) : ℂ) * 𝓕 (u J) ξ := by
  set K : Finset (Fin m) → 𝓢'(𝔼, ℂ) := fun J => ∑ I, (ℓ (𝐛 I * 𝐛 J) : ℂ) • A ((𝐛).coord I)
  have hK : ∀ J, IsFunctionDist (𝓕 (K J)) fun ξ => c * (ℓ (S ξ * 𝐛 J) : ℂ) := fun J => by
    have h := IsFunctionDist.sum Finset.univ
      (fun I _ => (hA ((𝐛).coord I)).smul (ℓ (𝐛 I * 𝐛 J) : ℂ))
    simp only [K, FourierTransform.fourier_sum, FourierTransform.fourier_smul]
    refine h.congr_ae (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [dual_mul_basis_eq_sum ℓ (S ξ) J]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    ring
  have hKσ : ∀ J, ContDiffOn ℝ ∞ (fun ξ => c * (ℓ (S ξ * 𝐛 J) : ℂ)) {0}ᶜ := fun J =>
    contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (hS (ℓ ∘ₗ LinearMap.mulRight ℝ (𝐛 J))))
  choose g hg hgF using fun J => exists_schwartz_temperedConvolve (hK J) (hKσ J) (hu J) (hu0 J)
  refine ⟨g, funext fun x => ?_, hgF⟩
  simp only [cliffordConvolveAt, hg, K, temperedConvolve_sum, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- **The Radon transform of a Clifford convolution** [BDKD07, proofs of Propositions 5.3–5.5]:
for `F[A] = cℓ(S)` with `ℓ(S)` smooth off the origin, and `F[f_J]` with compact support off the
origin, `R[ℓ(A ∗ f)](n, s) = ∑_J F⁻¹[q ↦ c ℓ(S(qn)e_J) F[f_J](qn)](s)`. -/
theorem radonTransform_cliffordConvolveAt {n : 𝔼} (hn : ‖n‖ = 1)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ)} {c : ℂ}
    {S : 𝔼 → EuclideanCliffordAlgebra m}
    (hS : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      ContDiffOn ℝ ∞ (fun ξ => ℓ (S ξ)) {0}ᶜ)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ (S ξ) : ℂ))
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m A u ℓ) s =
      ∑ J, 𝓕⁻ (fun q : ℝ => c * (ℓ (S (q • n) * 𝐛 J) : ℂ) * 𝓕 (u J) (q • n)) s := by
  obtain ⟨g, e, hgF⟩ := exists_schwartz_cliffordConvolveAt hS hA hu hu0 ℓ
  rw [e, radonTransform_sum hn]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [radonTransform_eq_fourierInv hn]
  exact congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => hgF J _)

/-- **The central slice of a Clifford convolution** [BDKD07, Proof 1 of Proposition 5.3, proofs of
Propositions 5.4–5.5, (5.10)]: `F_{s→q}[R[ℓ(A ∗ f)](n, s)](q) = ∑_J c ℓ(S(qn)e_J) F[f_J](qn)`. -/
theorem fourier_radonTransform_cliffordConvolveAt {n : 𝔼} (hn : ‖n‖ = 1)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ)} {c : ℂ}
    {S : 𝔼 → EuclideanCliffordAlgebra m}
    (hS : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m),
      ContDiffOn ℝ ∞ (fun ξ => ℓ (S ξ)) {0}ᶜ)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ (S ξ) : ℂ))
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (q : ℝ) :
    𝓕 (radonTransform n (cliffordConvolveAt m A u ℓ)) q =
      ∑ J, c * (ℓ (S (q • n) * 𝐛 J) : ℂ) * 𝓕 (u J) (q • n) := by
  obtain ⟨g, e, hgF⟩ := exists_schwartz_cliffordConvolveAt hS hA hu hu0 ℓ
  have e2 : (fun x => ∑ J, g J x) = ⇑(∑ J, g J) := funext fun x => by rw [sum_apply]
  rw [e, e2, ← coe_radonSchwartz hn, ← SchwartzMap.fourier_coe, fourier_radonSchwartz,
    FourierTransform.fourier_sum, sum_apply]
  exact Finset.sum_congr rfl fun J _ => hgF J _

/-! ## Symbols `|ξ|^{−k}R(ξ)`, `R` homogeneous -/

/-- `ℓ(|ξ|^{−k}R(ξ))` is smooth off the origin for `ℓ(R)` smooth. -/
theorem contDiffOn_dual_inv_norm_pow_smul {R : 𝔼 → EuclideanCliffordAlgebra m}
    (hR : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m), ContDiff ℝ ∞ fun ξ => ℓ (R ξ))
    (k : ℕ) (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiffOn ℝ ∞ (fun ξ => ℓ ((‖ξ‖ ^ k)⁻¹ • R ξ)) {0}ᶜ := fun ξ hξ => by
  simp only [map_smul, smul_eq_mul]
  exact ((((contDiffAt_norm ℝ hξ).pow k).inv (pow_ne_zero k (norm_ne_zero_iff.2 hξ))).mul
    (hR ℓ).contDiffAt).contDiffWithinAt

/-- `|qn|^{−k}R(qn) = |q|^{−k}q^d R(n)` for `R` homogeneous of degree `d`, `|n| = 1`. -/
theorem inv_norm_pow_smul_smul {n : 𝔼} (hn : ‖n‖ = 1) {R : 𝔼 → EuclideanCliffordAlgebra m}
    {d : ℕ} (hRh : ∀ (t : ℝ) ξ, R (t • ξ) = t ^ d • R ξ) (k : ℕ) (q : ℝ) :
    (‖q • n‖ ^ k)⁻¹ • R (q • n) = ((|q| ^ k)⁻¹ * q ^ d) • R n := by
  rw [hRh, smul_smul, norm_smul, hn, mul_one, Real.norm_eq_abs]

/-- **The even case** [BDKD07, Proposition 5.4]: for `F[A] = cℓ(|ξ|^{−d}R(ξ))`, `R` homogeneous of
even degree `d`, `R[ℓ(A ∗ f)](n, s) = c ∑_J ℓ(R(n)e_J) R[f_J](n, s)`, i.e. `c R(n) R[f](n, s)`. -/
theorem radonTransform_cliffordConvolveAt_of_even {n : 𝔼} (hn : ‖n‖ = 1)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ)} {c : ℂ} {d : ℕ}
    {R : 𝔼 → EuclideanCliffordAlgebra m}
    (hR : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m), ContDiff ℝ ∞ fun ξ => ℓ (R ξ))
    (hRh : ∀ (t : ℝ) ξ, R (t • ξ) = t ^ d • R ξ) (hd : Even d)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ ((‖ξ‖ ^ d)⁻¹ • R ξ) : ℂ))
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m A u ℓ) s =
      c * ∑ J, (ℓ (R n * 𝐛 J) : ℂ) * radonTransform n (u J) s := by
  rw [radonTransform_cliffordConvolveAt hn (contDiffOn_dual_inv_norm_pow_smul hR d) hA hu hu0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [radonTransform_eq_fourierInv hn, ← mul_assoc, ← fourierInv_const_mul]
  refine congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => ?_)
  rcases eq_or_ne q 0 with rfl | hq
  · simp [fourier_zero_of_notMem (hu0 J)]
  · rw [inv_norm_pow_smul_smul hn hRh, ← hd.pow_abs q, inv_mul_cancel₀ (pow_ne_zero _
      (abs_ne_zero.2 hq)), one_smul]

/-- `|q|^{−d}q^d = sgn q` for odd `d`, `q ≠ 0`. -/
theorem inv_abs_pow_mul_pow_of_odd {d : ℕ} (hd : Odd d) {q : ℝ} (hq : q ≠ 0) :
    (|q| ^ d)⁻¹ * q ^ d = q / |q| := by
  obtain ⟨j, rfl⟩ := hd
  have ha : |q| ≠ 0 := abs_ne_zero.2 hq
  rw [pow_succ, pow_succ, pow_mul, pow_mul, sq_abs]
  field_simp

/-- **The odd case** [BDKD07, Propositions 5.3–5.4]: for `F[A] = cℓ(|ξ|^{−d}R(ξ))`, `R` homogeneous
of odd degree `d`, `R[ℓ(A ∗ f)](n, s) = c ∑_J ℓ(R(n)e_J) 𝓗_{u→s}[R[f_J](n, u)](s)`, i.e.
`c R(n) 𝓗_{u→s}[R[f](n, u)](s)`, `𝓗 = i (1/π) Pv(1/u) ∗`. -/
theorem radonTransform_cliffordConvolveAt_of_odd {n : 𝔼} (hn : ‖n‖ = 1)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ)} {c : ℂ} {d : ℕ}
    {R : 𝔼 → EuclideanCliffordAlgebra m}
    (hR : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m), ContDiff ℝ ∞ fun ξ => ℓ (R ξ))
    (hRh : ∀ (t : ℝ) ξ, R (t • ξ) = t ^ d • R ξ) (hd : Odd d)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ)) fun ξ => c * (ℓ ((‖ξ‖ ^ d)⁻¹ • R ξ) : ℂ))
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m A u ℓ) s =
      c * ∑ J, (ℓ (R n * 𝐛 J) : ℂ) * (Complex.I * temperedConvolve
        (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) (radonSchwartz n hn (u J)) s) := by
  rw [radonTransform_cliffordConvolveAt hn (contDiffOn_dual_inv_norm_pow_smul hR d) hA hu hu0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [lineHilbert_eq_fourierInv, ← mul_assoc, ← fourierInv_const_mul]
  refine congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => ?_)
  rw [fourier_radonSchwartz]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [fourier_zero_of_notMem (hu0 J)]
  · rw [inv_norm_pow_smul_smul hn hRh, inv_abs_pow_mul_pow_of_odd hd hq, smul_mul_assoc,
      map_smul, smul_eq_mul]
    push_cast
    ring

/-- **The odd case of degree `p`** [BDKD07, Proposition 5.5]: for
`F[A] = c(2πi)ᵖ ℓ(|ξ|^{−1}R(ξ))`, `R` homogeneous of degree `p + 1`,
`R[ℓ(A ∗ f)](n, s) = c ∑_J ℓ(R(n)e_J) ∂ₛᵖ 𝓗_{u→s}[R[f_J](n, u)](s)`. -/
theorem radonTransform_cliffordConvolveAt_of_odd_pow {n : 𝔼} (hn : ‖n‖ = 1)
    {A : Module.Dual ℝ (EuclideanCliffordAlgebra m) → 𝓢'(𝔼, ℂ)} {c : ℂ} {p : ℕ}
    {R : 𝔼 → EuclideanCliffordAlgebra m}
    (hR : ∀ ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m), ContDiff ℝ ∞ fun ξ => ℓ (R ξ))
    (hRh : ∀ (t : ℝ) ξ, R (t • ξ) = t ^ (p + 1) • R ξ)
    (hA : ∀ ℓ, IsFunctionDist (𝓕 (A ℓ))
      fun ξ => c * (2 * π * Complex.I) ^ p * (ℓ ((‖ξ‖ ^ 1)⁻¹ • R ξ) : ℂ))
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m A u ℓ) s =
      c * ∑ J, (ℓ (R n * 𝐛 J) : ℂ) * iteratedDeriv p (fun t => Complex.I * temperedConvolve
        (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) (radonSchwartz n hn (u J)) t) s := by
  rw [radonTransform_cliffordConvolveAt hn (contDiffOn_dual_inv_norm_pow_smul hR 1) hA hu hu0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  obtain ⟨hc, h0⟩ := fourier_radonSchwartz_support hn (hu J) (hu0 J)
  rw [iteratedDeriv_lineHilbert_eq_fourierInv hc h0, ← mul_assoc, ← fourierInv_const_mul]
  refine congrArg (fun g : ℝ → ℂ => 𝓕⁻ g s) (funext fun q => ?_)
  rw [fourier_radonSchwartz]
  rcases eq_or_ne q 0 with rfl | hq
  · simp [fourier_zero_of_notMem (hu0 J)]
  · rw [inv_norm_pow_smul_smul hn hRh, smul_mul_assoc, map_smul, smul_eq_mul]
    have ha : |q| ≠ 0 := abs_ne_zero.2 hq
    push_cast
    field_simp
    ring

/-! ## The Hilbert transform and its generalizations -/

local notation "𝓗₁" => fun (g : 𝓢(ℝ, ℂ)) (t : ℝ) =>
  Complex.I * temperedConvolve (((1 / π : ℝ) : ℂ) • uStar ℝ 1 (-1)) g t

theorem contDiff_dual_vecAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ fun ξ : 𝔼 => ℓ (vecAt m ξ) :=
  (LinearMap.toContinuousLinearMap (ℓ ∘ₗ (CliffordAlgebra.ι (euclideanQuadraticForm m)) ∘ₗ
    (euclideanSpaceEquiv m).toLinearMap)).contDiff

theorem cpow_norm_neg_natCast (ξ : 𝔼) (d : ℕ) :
    (‖ξ‖ : ℂ) ^ (-(d : ℂ)) = (((‖ξ‖ ^ d)⁻¹ : ℝ) : ℂ) := by
  rw [Complex.cpow_neg, Complex.cpow_natCast]
  push_cast
  rfl

/-- `F[H] = iℓ(|ξ|^{−1}ξ)`, in the form of `radonTransform_cliffordConvolveAt_of_odd`. -/
theorem isFunctionDist_fourier_hilbertFamily_smul (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (hilbertFamily m ℓ))
      fun ξ => Complex.I * (ℓ ((‖ξ‖ ^ 1)⁻¹ • vecAt m ξ) : ℂ) :=
  (isFunctionDist_fourier_hilbertFamily_unitVecAt hm ℓ).congr_ae (.of_forall fun ξ => by
    simp [unitVecAt])

/-- **[BDKD07, Proposition 5.3, (5.3)]**: `R[𝓗[f]](n, s) = i n 𝓗_{u→s}[R[f](n, u)](s)`, read
through `ℓ`, for `F[f_J]` with compact support off the origin. -/
theorem radonTransform_cliffordConvolveAt_hilbertFamily (hm : 0 < m) {n : 𝔼} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m (hilbertFamily m) u ℓ) s =
      Complex.I * ∑ J, (ℓ (vecAt m n * 𝐛 J) : ℂ) * 𝓗₁ (radonSchwartz n hn (u J)) s := by
  refine radonTransform_cliffordConvolveAt_of_odd hn contDiff_dual_vecAt
    (fun t ξ => vecAt_homogeneous t ξ) odd_one (isFunctionDist_fourier_hilbertFamily_smul hm) hu
    hu0 ℓ s

/-! ## The Radon transform of the Hilbert kernel -/

/-- The Hilbert kernel `H(x) = (2/a_{m+1}) x̄/|x|^{m+1}` on `𝔼`, in coordinates. -/
theorem coords_hilbertKernel_euclideanSpaceEquiv (x : 𝔼) :
    𝔈 (hilbertKernel m (euclideanSpaceEquiv m x)) =
      ((ckVectorCoordCLM m).comp (euclideanSpaceEquiv m).toContinuousLinearMap)
        ((-(2 / (sphereMeasure (m + 1)).real univ)) •
          ((‖x‖ ^ 2) ^ (-((m : ℝ) + 1) / 2) • x)) := by
  rw [hilbertKernel, map_smul, coords_ckCauchyKernel_zero, map_smul, map_smul,
    ContinuousLinearMap.comp_apply]
  simp only [ckNormSq, ContinuousLinearEquiv.coe_coe, ← sq_euclideanNorm,
    euclideanNorm_euclideanSpaceEquiv]
  rw [smul_neg, neg_smul]
  norm_num

/-- `2/a_{m+1} · π^{(m−1)/2}/Γ((m + 1)/2) = 1/π`. -/
theorem two_div_sphereMeasure_mul_rieszConst (m : ℕ) :
    2 / (sphereMeasure (m + 1)).real univ *
        (π ^ (((m : ℝ) - 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2)) = π⁻¹ := by
  rw [two_div_sphereMeasure_succ]
  have hG : Real.Gamma (((m : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hπ : π ^ (((m : ℝ) + 1) / 2) = π ^ (((m : ℝ) - 1) / 2) * π := by
    rw [← Real.rpow_add_one pi_pos.ne']; congr 1; ring
  have hπ0 : π ^ (((m : ℝ) - 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  rw [hπ]
  field_simp

/-- **[BDKD07, (5.7)]**: `R[H](n, u) = n̄ (1/π)(1/u)` for `u ≠ 0`, `m ≥ 2`: the hyperplane section of
the Hilbert kernel is integrable off the origin, and its Radon transform is that of the Riesz
kernel. -/
theorem cliffordRadon_hilbertKernel (hm : 2 ≤ m) {n : 𝔼} (hn : ‖n‖ = 1) {u : ℝ} (hu : u ≠ 0) :
    cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u =
      (π * u)⁻¹ • -vecAt m n := by
  set L := (ckVectorCoordCLM m).comp (euclideanSpaceEquiv m).toContinuousLinearMap
  set c := -(2 / (sphereMeasure (m + 1)).real univ)
  have hd : 2 ≤ finrank ℝ 𝔼 := by rwa [finrank_euclideanSpace_fin]
  have hint : Integrable fun y : (ℝ ∙ n)ᗮ => c • ((‖u • n + (y : 𝔼)‖ ^ 2) ^
      (-((m : ℝ) + 1) / 2) • (u • n + (y : 𝔼))) := by
    refine (Integrable.smul c (integrable_vectorRieszKernel_slice (V := 𝔼) hn hu)).congr
      (Eventually.of_forall fun y => ?_)
    simp only [Pi.smul_apply, finrank_euclideanSpace_fin]
  rw [cliffordRadon, radonTransform]
  simp only [coords_hilbertKernel_euclideanSpaceEquiv]
  rw [L.integral_comp_comm hint, integral_smul]
  have h := radonTransform_vectorRieszKernel (V := 𝔼) hd hn hu
  rw [radonTransform, finrank_euclideanSpace_fin] at h
  rw [h, smul_smul, map_smul]
  apply (𝔈).injective
  rw [LinearEquiv.apply_symm_apply, map_smul, map_neg]
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ckVectorCoordCLM_apply,
    vecAt]
  rw [smul_neg, ← neg_smul]
  congr 1
  have h2 := two_div_sphereMeasure_mul_rieszConst m
  have h3 : 2 / (sphereMeasure (m + 1)).real univ *
      (π ^ (((m : ℝ) - 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2) / u) = (π * u)⁻¹ := by
    rw [div_eq_mul_inv _ u, ← mul_assoc, h2, mul_inv]
  simp only [c]
  linear_combination (-1 : ℝ) * h3

/-- **[BDKD07, (5.6)]**, `m ≥ 3`: `R[H](n, u) = (2/a_{m+1}) a_{m−1} n̄/C₁^ν(1)
∫_{|u|}^∞ r^{−2}C₁^ν(u/r)(1 − u²/r²)^{ν−1/2} dr`, `ν = (m − 2)/2`, `u ≠ 0`, Deans' formula (5.4) for
the radial part `r^{−m}` and the spherical harmonic `ω̄` of degree `1`. -/
theorem cliffordRadon_hilbertKernel_eq_gegenbauer (hm : 3 ≤ m) {n : 𝔼} (hn : ‖n‖ = 1) {u : ℝ}
    (hu : u ≠ 0) :
    cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u =
      (2 / (sphereMeasure (m + 1)).real univ * (sphereMeasure (m - 1)).real univ /
          (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval 1 *
        ∫ r in Ioi |u|, (r ^ 2)⁻¹ * (gegenbauerPolynomial (((m : ℝ) - 2) / 2) 1).eval (u / r) *
          (1 - u ^ 2 / r ^ 2) ^ (((m : ℝ) - 2) / 2 - 1 / 2)) • -vecAt m n := by
  rw [cliffordRadon_hilbertKernel (by omega) hn hu, integral_Ioi_gegenbauer_one (by omega) hu,
    gegenbauerPolynomial_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, mul_one]
  congr 1
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  rw [show k + 3 - 1 = (k + 1) + 1 by omega, two_div_sphereMeasure_succ, sphereMeasure_succ_eq]
  push_cast
  have hG : Real.Gamma (((k : ℝ) + 1 + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hG' : Real.Gamma (((k : ℝ) + 3 + 1) / 2) = ((k : ℝ) + 2) / 2 *
      Real.Gamma (((k : ℝ) + 1 + 1) / 2) := by
    rw [show ((k : ℝ) + 3 + 1) / 2 = ((k : ℝ) + 1 + 1) / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    ring
  have hπ : π ^ (((k : ℝ) + 3 + 1) / 2) = π ^ (((k : ℝ) + 1 + 1) / 2) * π := by
    rw [← Real.rpow_add_one pi_pos.ne']; congr 1; ring
  have hπ0 : π ^ (((k : ℝ) + 1 + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  rw [hG', hπ]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring_nf
  have h3 : (2 + (k : ℝ) * 3 + (k : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp
  ring

/-- **[BDKD07, (5.8)]**: `R[H](n, u) = n̄ (1/π) Pv(1/u)` as a distribution in `u`, `m ≥ 2`: against a
real test function `φ`, `(∫_{−∞}^{−ε} + ∫_ε^∞) R[H](n, u) φ(u) du → n̄ (1/π) ⟨Pv 1/u, φ⟩`,
`⟨Pv 1/u, φ⟩ = ∫₀^∞ (φ(u) − φ(−u))/u du`, read through `ℓ`. -/
theorem tendsto_cliffordRadon_hilbertKernel_principalValue (hm : 2 ≤ m) {n : 𝔼} (hn : ‖n‖ = 1)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun ε : ℝ => (∫ u in Iic (-ε),
        ℓ (cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u) * φ u) +
        ∫ u in Ioi ε,
          ℓ (cliffordRadon m n (fun x => hilbertKernel m (euclideanSpaceEquiv m x)) u) * φ u)
      (𝓝[>] 0) (𝓝 (ℓ (-vecAt m n) * (1 / π) * ∫ u in Ioi 0, (φ u - φ (-u)) / u)) := by
  have h := ((tendsto_principalValue_inv hφ hc).1).const_mul (ℓ (-vecAt m n) * (1 / π))
  refine h.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) => ?_)
  have e : ∀ u : ℝ, u ≠ 0 → ℓ (cliffordRadon m n (fun x => hilbertKernel m
      (euclideanSpaceEquiv m x)) u) * φ u = ℓ (-vecAt m n) * (1 / π) * (φ u / u) := fun u hu => by
    rw [cliffordRadon_hilbertKernel hm hn hu, map_smul, smul_eq_mul, mul_inv]
    field_simp
  symm
  beta_reduce
  rw [setIntegral_congr_fun measurableSet_Iic fun u (hu : u ≤ -ε) => e u (by linarith),
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : ε < u) => e u (by linarith),
    integral_const_mul, integral_const_mul, mul_add]

/-! ## [BDKD07, Example 6.1]: the plane wave `exp(2πi⟨a, x⟩)` -/

/-- **[BDKD07, Example 6.1, (6.4) and the closing formula of its first part]**:
`𝓗[f] = i(a/|a|) f` for `f(x) = exp(2πi⟨a, x⟩)`, `a ≠ 0`, as distributions: against every test
function `φ` whose Fourier transform has compact support off the origin,
`⟨f, 𝓗ᵗφ⟩ = ⟨i(a/|a|)f, φ⟩`, `𝓗ᵗφ = −H ∗ φ` the transpose (the kernel is odd), read through `ℓ`. -/
theorem integral_planeWave_mul_temperedConvolve_hilbertFamily (hm : 0 < m) (a : 𝔼)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : 𝓢(𝔼, ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(𝔼, ℂ))) (hφ0 : (0 : 𝔼) ∉ tsupport ⇑(𝓕 φ : 𝓢(𝔼, ℂ))) :
    -∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) *
        temperedConvolve (hilbertFamily m ℓ) φ x =
      ∫ x, Complex.I * (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) *
        Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x := by
  obtain ⟨g, hg, hgF⟩ := exists_schwartz_temperedConvolve
    (isFunctionDist_fourier_hilbertFamily_smul hm ℓ)
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_dual_inv_norm_pow_smul contDiff_dual_vecAt 1 ℓ))) hφc hφ0
  have e1 : ∀ h : 𝔼 → ℂ, ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * h x = 𝓕⁻ h a :=
    fun h => by
      rw [Real.fourierInv_eq']
      congr 1; funext x; rw [smul_eq_mul, real_inner_comm]
  rw [← hg, e1, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe, hgF]
  rw [show (∫ x, Complex.I * (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) *
      Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x) = Complex.I *
        (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) * ∫ x, Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * φ x by
      rw [← integral_const_mul]; congr 1; funext x; ring,
    e1, Real.fourierInv_eq_fourier_neg, ← SchwartzMap.fourier_coe]
  simp only [norm_neg, vecAt, map_neg, smul_neg, map_smul, pow_one, smul_eq_mul]
  push_cast
  ring

private theorem integrable_exp_inner_mul (a : 𝔼) {g : 𝔼 → ℂ} (hg : Integrable g) :
    Integrable fun x => Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I) * g x :=
  hg.bdd_mul (by fun_prop) (Eventually.of_forall fun x => by
    rw [Complex.norm_exp_ofReal_mul_I])

/-- **[BDKD10, (73), (74)]**: `H[cos⟨a, x⟩] = −(a/|a|) sin⟨a, x⟩` and
`H[sin⟨a, x⟩] = (a/|a|) cos⟨a, x⟩`, read through `ℓ` as in
`integral_planeWave_mul_temperedConvolve_hilbertFamily`, `⟨a, x⟩` standing for `2π⟨a, x⟩`. -/
theorem integral_cos_sin_mul_temperedConvolve_hilbertFamily (hm : 0 < m) (a : 𝔼)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) {φ : 𝓢(𝔼, ℂ)}
    (hφc : HasCompactSupport ⇑(𝓕 φ : 𝓢(𝔼, ℂ))) (hφ0 : (0 : 𝔼) ∉ tsupport ⇑(𝓕 φ : 𝓢(𝔼, ℂ))) :
    -∫ x, Complex.cos ↑(2 * π * ⟪a, x⟫_ℝ) * temperedConvolve (hilbertFamily m ℓ) φ x =
        ∫ x, -(ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) * Complex.sin ↑(2 * π * ⟪a, x⟫_ℝ) * φ x ∧
      -∫ x, Complex.sin ↑(2 * π * ⟪a, x⟫_ℝ) * temperedConvolve (hilbertFamily m ℓ) φ x =
        ∫ x, (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ) * Complex.cos ↑(2 * π * ⟪a, x⟫_ℝ) * φ x := by
  obtain ⟨g, hg, -⟩ := exists_schwartz_temperedConvolve
    (isFunctionDist_fourier_hilbertFamily_smul hm ℓ)
    (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_dual_inv_norm_pow_smul contDiff_dual_vecAt 1 ℓ))) hφc hφ0
  have h1 := integral_planeWave_mul_temperedConvolve_hilbertFamily hm a ℓ hφc hφ0
  have h2 := integral_planeWave_mul_temperedConvolve_hilbertFamily hm (-a) ℓ hφc hφ0
  set c : ℂ := (ℓ (vecAt m (‖a‖⁻¹ • a)) : ℂ)
  have hc : (ℓ (vecAt m (‖-a‖⁻¹ • -a)) : ℂ) = -c := by
    rw [norm_neg, smul_neg, show vecAt m (-(‖a‖⁻¹ • a)) = -vecAt m (‖a‖⁻¹ • a) by
      rw [show -(‖a‖⁻¹ • a) = (-1 : ℝ) • (‖a‖⁻¹ • a) by simp, vecAt_smul, neg_one_smul],
      map_neg, Complex.ofReal_neg]
  set Ep : 𝔼 → ℂ := fun x => Complex.exp (↑(2 * π * ⟪a, x⟫_ℝ) * Complex.I)
  set Em : 𝔼 → ℂ := fun x => Complex.exp (↑(2 * π * ⟪-a, x⟫_ℝ) * Complex.I)
  have hK : temperedConvolve (hilbertFamily m ℓ) φ = ⇑g := hg.symm
  simp only [hK, hc] at h1 h2 ⊢
  have iEpg := integrable_exp_inner_mul a g.integrable
  have iEmg := integrable_exp_inner_mul (-a) g.integrable
  have iEpφ := integrable_exp_inner_mul a φ.integrable
  have iEmφ := integrable_exp_inner_mul (-a) φ.integrable
  have hcos : ∀ x : 𝔼, Complex.cos ↑(2 * π * ⟪a, x⟫_ℝ) = (Ep x + Em x) / 2 := fun x => by
    simp only [Ep, Em, Complex.cos, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]
  have hsin : ∀ x : 𝔼, Complex.sin ↑(2 * π * ⟪a, x⟫_ℝ) = (Em x - Ep x) * Complex.I / 2 :=
    fun x => by
      simp only [Ep, Em, Complex.sin, inner_neg_left, mul_neg, Complex.ofReal_neg, neg_mul]
  have A : ∀ h : 𝔼 → ℂ, Integrable (fun x => Ep x * h x) → Integrable (fun x => Em x * h x) →
      ∀ u v : ℂ, ∫ x, (u * Ep x + v * Em x) * h x =
        u * (∫ x, Ep x * h x) + v * ∫ x, Em x * h x := fun h ip im u v => by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (ip.const_mul u)
      (im.const_mul v)]
    congr 1; funext x; ring
  have h1' : -∫ x, Ep x * g x = Complex.I * c * ∫ x, Ep x * φ x := by
    rw [← integral_const_mul]; refine h1.trans ?_; congr 1; funext x; ring
  have h2' : -∫ x, Em x * g x = -(Complex.I * c) * ∫ x, Em x * φ x := by
    rw [← integral_const_mul]; refine h2.trans ?_; congr 1; funext x; ring
  constructor
  · have l : ∫ x, Complex.cos ↑(2 * π * ⟪a, x⟫_ℝ) * g x =
        ∫ x, ((1 / 2 : ℂ) * Ep x + (1 / 2 : ℂ) * Em x) * g x := by
      congr 1; funext x; rw [hcos]; ring
    have r : ∫ x, -c * Complex.sin ↑(2 * π * ⟪a, x⟫_ℝ) * φ x =
        ∫ x, ((c * Complex.I / 2) * Ep x + (-(c * Complex.I) / 2) * Em x) * φ x := by
      congr 1; funext x; rw [hsin]; ring
    rw [l, r, A _ iEpg iEmg, A _ iEpφ iEmφ]
    linear_combination (1 / 2 : ℂ) * h1' + (1 / 2 : ℂ) * h2'
  · have l : ∫ x, Complex.sin ↑(2 * π * ⟪a, x⟫_ℝ) * g x =
        ∫ x, ((-Complex.I / 2) * Ep x + (Complex.I / 2) * Em x) * g x := by
      congr 1; funext x; rw [hsin]; ring
    have r : ∫ x, c * Complex.cos ↑(2 * π * ⟪a, x⟫_ℝ) * φ x =
        ∫ x, ((c / 2) * Ep x + (c / 2) * Em x) * φ x := by
      congr 1; funext x; rw [hcos]; ring
    rw [l, r, A _ iEpg iEmg, A _ iEpφ iEmφ]
    linear_combination (-Complex.I / 2) * h1' + (Complex.I / 2) * h2' +
      (-(c / 2) * ((∫ x, Ep x * φ x) + ∫ x, Em x * φ x)) * Complex.I_sq

/-- **[BDKD07, Example 6.1, (6.5)]**: on the line `ℝn`, the symbol `iω` of `𝓗` is `i n sgn(v)`,
read through `ℓ`. -/
theorem hilbertSymbol_smul {n : 𝔼} (hn : ‖n‖ = 1) (v : ℝ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    Complex.I * ((‖v • n‖ : ℂ) ^ (-1 : ℂ) * (ℓ (vecAt m (v • n)) : ℂ)) =
      Complex.I * ((v / |v| : ℝ) : ℂ) * (ℓ (vecAt m n) : ℂ) := by
  rw [Complex.cpow_neg_one, norm_smul, hn, mul_one, Real.norm_eq_abs, vecAt_smul, map_smul,
    smul_eq_mul]
  push_cast
  ring

/-- `⟨x, y⟩` in the library's coordinates. -/
theorem dotProduct_euclideanSpaceEquiv (x y : 𝔼) :
    euclideanSpaceEquiv m x ⬝ᵥ euclideanSpaceEquiv m y = ⟪x, y⟫_ℝ := by
  simp [PiLp.inner_apply, dotProduct, euclideanSpaceEquiv_apply_coord, mul_comm]

/-- `ab + ba = −2⟨a, b⟩` for `a, b ∈ 𝔼`. -/
theorem vecAt_mul_vecAt_add (a b : 𝔼) :
    vecAt m a * vecAt m b + vecAt m b * vecAt m a = algebraMap ℝ _ (-2 * ⟪a, b⟫_ℝ) := by
  rw [vecAt, vecAt, ι_mul_ι_add_ι_mul_ι, dotProduct_euclideanSpaceEquiv]

/-- **[BDKD07, Example 6.1, after (6.5)]**: `vn − a = 0` iff `v = ⟨a, n⟩` and `a ∧ n = 0`,
`a ∧ n = ½(an − na)`, for a unit vector `n`. -/
theorem smul_eq_iff_wedge {n : 𝔼} (hn : ‖n‖ = 1) (a : 𝔼) (v : ℝ) :
    v • n = a ↔ v = ⟪a, n⟫_ℝ ∧ (1 / 2 : ℝ) • (vecAt m a * vecAt m n - vecAt m n * vecAt m a) = 0 := by
  constructor
  · rintro rfl
    refine ⟨by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring, ?_⟩
    rw [vecAt_smul, smul_mul_assoc, mul_smul_comm, sub_self, smul_zero]
  · rintro ⟨rfl, h⟩
    have hc : vecAt m a * vecAt m n = vecAt m n * vecAt m a := by
      have := (smul_eq_zero.1 h).resolve_left (by norm_num)
      exact sub_eq_zero.1 this
    have h2 := vecAt_mul_vecAt_add a n
    rw [← hc, ← two_smul ℝ] at h2
    have h3 : vecAt m a * vecAt m n = algebraMap ℝ _ (-⟪a, n⟫_ℝ) := by
      have := congrArg (fun z => (1 / 2 : ℝ) • z) h2
      simp only [smul_smul, Algebra.algebraMap_eq_smul_one] at this ⊢
      rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at this
      rw [this]; congr 1; ring
    have h4 : vecAt m a * vecAt m n * vecAt m n = -vecAt m a := by
      rw [mul_assoc, vecAt_mul_vecAt, hn]; simp
    rw [h3, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h4
    apply (euclideanSpaceEquiv m).injective
    apply ι_euclidean_injective
    change vecAt m (⟪a, n⟫_ℝ • n) = vecAt m a
    rw [vecAt_smul]
    rw [neg_smul] at h4
    exact neg_inj.1 h4

/-- **[BDKD07, Example 6.1, (6.6)]**: for `a = vn`, `v ≠ 0`, `|n| = 1`,
`sgn(v) = sgn⟨a, n⟩ = ⟨a, n⟩/|⟨a, n⟩| = −n a/|a|`. -/
theorem sign_eq_neg_vecAt_mul_vecAt {n : 𝔼} (hn : ‖n‖ = 1) (v : ℝ) :
    v / |v| = ⟪v • n, n⟫_ℝ / |⟪v • n, n⟫_ℝ| ∧
      (v / |v|) • (1 : EuclideanCliffordAlgebra m) =
        -(‖v • n‖⁻¹ • (vecAt m n * vecAt m (v • n))) := by
  have hnn : ⟪v • n, n⟫_ℝ = v := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hn]; ring
  refine ⟨by rw [hnn], ?_⟩
  rw [vecAt_smul, mul_smul_comm, vecAt_mul_vecAt, hn, norm_smul, hn, mul_one, Real.norm_eq_abs,
    smul_smul, smul_smul]
  have key : ∀ c : ℝ, c = -(v / |v|) → (v / |v|) • (1 : EuclideanCliffordAlgebra m) = -(c • 1) :=
    fun c hc => by rw [hc, neg_smul, neg_neg]
  exact key _ (by ring)

/-- **[BDKD07, Example 6.1, the closing formula]**: for `a = vn`, `v ≠ 0`, `|n| = 1`,
`n sgn(v) = a/|a|`, so that `i n sgn(v) δ(vn − a) = i (a/|a|) δ(y − a)`. -/
theorem sign_smul_vecAt_eq {n : 𝔼} (hn : ‖n‖ = 1) {v : ℝ} (hv : v ≠ 0) :
    (v / |v|) • vecAt m n = vecAt m (‖v • n‖⁻¹ • (v • n)) := by
  rw [norm_smul, hn, mul_one, Real.norm_eq_abs, vecAt_smul, vecAt_smul, smul_smul]
  congr 1
  field_simp

/-- **[BDKD07, Proof 1 of Proposition 5.3]**: `F_{s→q}[R[𝓗[f]](n, s)](q) = F[𝓗f](qn) =
i n sgn(q) F[f](qn)`, read through `ℓ`. -/
theorem fourier_radonTransform_cliffordConvolveAt_hilbertFamily (hm : 0 < m) {n : 𝔼}
    (hn : ‖n‖ = 1) {u : Finset (Fin m) → 𝓢(𝔼, ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (q : ℝ) :
    𝓕 (radonTransform n (cliffordConvolveAt m (hilbertFamily m) u ℓ)) q =
      Complex.I * ((q / |q| : ℝ) : ℂ) * ∑ J, (ℓ (vecAt m n * 𝐛 J) : ℂ) * 𝓕 (u J) (q • n) := by
  rw [fourier_radonTransform_cliffordConvolveAt hn
    (contDiffOn_dual_inv_norm_pow_smul contDiff_dual_vecAt 1)
    (isFunctionDist_fourier_hilbertFamily_smul hm) hu hu0 ℓ q, Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [inv_norm_pow_smul_smul hn (fun t ξ => vecAt_homogeneous t ξ), smul_mul_assoc, map_smul,
    smul_eq_mul]
  push_cast
  ring

namespace IsCliffordMonogenicHomogeneous

variable {ι : Type*} [Fintype ι] {p : ℕ} {P : ι → EuclideanPoint m → ℝ}
  {b : ι → EuclideanCliffordAlgebra m} (hP : IsCliffordMonogenicHomogeneous p P b)
  (hb : LinearIndependent ℝ b)
include hP hb

theorem contDiff_dual_polyAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ fun ξ : 𝔼 => ℓ (polyAt m P b ξ) :=
  (hP.isSolidHarmonic_weightT hb ℓ).contDiff

theorem contDiff_dual_vecAt_mul_polyAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ fun ξ : 𝔼 => ℓ (vecAt m ξ * polyAt m P b ξ) :=
  by
    convert (hP.isSolidHarmonic_weightU hb ℓ).contDiff using 1
    funext ξ
    simp only [Function.comp_apply, weightU_eq_dual, polyAt, vecAt]

theorem contDiff_dual_polyAt_mul_vecAt (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ fun ξ : 𝔼 => ℓ (polyAt m P b ξ * vecAt m ξ) :=
  by
    convert (hP.isSolidHarmonic_weightV hb ℓ).contDiff using 1
    funext ξ
    simp only [Function.comp_apply, weightV_eq_dual, polyAt, vecAt]

/-- **[BDKD07, Proposition 5.4], `T`**: for `T_{−m−p,p} = Γ(p/2)/π^{p/2} T*_{−m−p,p} = Pv P_p(ω)/r^m`,
`R[T_{−m−p,p} ∗ f](n, s) = i^{−p}π^{m/2}Γ(p/2)/Γ((m + p)/2) P_p(n) R[f](n, s)` for even `p`, with
`𝓗_{u→s}[R[f](n, u)](s)` for odd `p`, read through `ℓ`. -/
theorem radonTransform_cliffordConvolveAt_tStar (hm : 0 < m) {n : 𝔼} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / π ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalTStarDual m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * 𝐛 J) : ℂ) * radonTransform n (u J) s) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / π ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalTStarDual m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ p * ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * 𝐛 J) : ℂ) * 𝓗₁ (radonSchwartz n hn (u J)) s) := by
  have hA : ∀ ℓ, IsFunctionDist (𝓕 (((Real.Gamma ((p : ℝ) / 2) / π ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
      sphericalTStarDual m p P b ℓ (-m - p))) fun ξ => (-Complex.I) ^ p *
        ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) / Real.Gamma (((m : ℝ) + p) / 2) : ℝ) : ℂ) *
          (ℓ ((‖ξ‖ ^ p)⁻¹ • polyAt m P b ξ) : ℂ) := fun ℓ => by
    have hs : (-(m : ℂ) - p).re < -(p : ℝ) := by
      have : (0 : ℝ) < m := by exact_mod_cast hm
      simp; linarith
    rw [FourierTransform.fourier_smul]
    refine ((hP.isFunctionDist_fourier_tStar hb hm ℓ hs).smul _).congr_ae
      (Eventually.of_forall fun ξ => ?_)
    beta_reduce
    rw [show -(-(m : ℂ) - p) - m - 2 * p = -(p : ℂ) by ring,
      show -(-(m : ℂ) - p) - m = ((p : ℝ) : ℂ) by push_cast; ring, cpow_norm_neg_natCast,
      map_smul, smul_eq_mul]
    rw [← gamma_div_pi_mul_radialNormalizer]
    push_cast
    ring
  exact ⟨fun h => radonTransform_cliffordConvolveAt_of_even hn (hP.contDiff_dual_polyAt hb)
      hP.polyAt_smul h hA hu hu0 ℓ s,
    fun h => radonTransform_cliffordConvolveAt_of_odd hn (hP.contDiff_dual_polyAt hb)
      hP.polyAt_smul h hA hu hu0 ℓ s⟩

omit hb in
theorem polyAt_mul_vecAt_smul (t : ℝ) (ξ : 𝔼) :
    polyAt m P b (t • ξ) * vecAt m (t • ξ) = t ^ (p + 1) • (polyAt m P b ξ * vecAt m ξ) := by
  rw [vecAt_smul, hP.polyAt_smul, smul_mul_smul_comm, pow_succ]

theorem isFunctionDist_fourier_uStar_kernel (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (((Real.Gamma (((p : ℝ) + 1) / 2) / π ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
      sphericalUStarCoord m p P b ℓ (-m - p))) fun ξ => (-Complex.I) ^ (p + 1) *
        ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          (ℓ ((‖ξ‖ ^ (p + 1))⁻¹ • (vecAt m ξ * polyAt m P b ξ)) : ℂ) := by
  have hs : (-(m : ℂ) - p).re < -(p : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simp; linarith
  rw [FourierTransform.fourier_smul]
  refine ((hP.isFunctionDist_fourier_uStar hb hm ℓ hs).smul _).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [show -(-(m : ℂ) - p) - m - 2 * p - 1 = -((p + 1 : ℕ) : ℂ) by push_cast; ring,
    show -(-(m : ℂ) - p) - m + 1 = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    cpow_norm_neg_natCast, map_smul, smul_eq_mul,
    show ((m : ℝ) + p + 1) / 2 = ((m : ℝ) + ((p : ℝ) + 1)) / 2 by ring,
    ← gamma_div_pi_mul_radialNormalizer]
  push_cast
  ring

theorem isFunctionDist_fourier_vStar_kernel (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (((Real.Gamma (((p : ℝ) + 1) / 2) / π ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
      sphericalVStarCoord m p P b ℓ (-m - p))) fun ξ => (-Complex.I) ^ (p + 1) *
        ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          (ℓ ((‖ξ‖ ^ (p + 1))⁻¹ • (polyAt m P b ξ * vecAt m ξ)) : ℂ) := by
  have hs : (-(m : ℂ) - p).re < -(p : ℝ) := by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simp; linarith
  rw [FourierTransform.fourier_smul]
  refine ((hP.isFunctionDist_fourier_vStar hb hm ℓ hs).smul _).congr_ae
    (Eventually.of_forall fun ξ => ?_)
  beta_reduce
  rw [show -(-(m : ℂ) - p) - m - 2 * p - 1 = -((p + 1 : ℕ) : ℂ) by push_cast; ring,
    show -(-(m : ℂ) - p) - m + 1 = (((p : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
    cpow_norm_neg_natCast, map_smul, smul_eq_mul,
    show ((m : ℝ) + p + 1) / 2 = ((m : ℝ) + ((p : ℝ) + 1)) / 2 by ring,
    ← gamma_div_pi_mul_radialNormalizer]
  push_cast
  ring

/-- **[BDKD07, Proposition 5.4], `U`**: for `U_{−m−p,p} = Γ((p + 1)/2)/π^{(p+1)/2} U*_{−m−p,p} =
Pv ωP_p(ω)/r^m`, `R[U_{−m−p,p} ∗ f](n, s) = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) nP_p(n)
𝓗_{u→s}[R[f](n, u)](s)` for even `p`, with `R[f](n, s)` for odd `p`, read through `ℓ`. -/
theorem radonTransform_cliffordConvolveAt_uStar (hm : 0 < m) {n : 𝔼} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / π ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalUStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (vecAt m n * polyAt m P b n * 𝐛 J) : ℂ) * 𝓗₁ (radonSchwartz n hn (u J)) s) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / π ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalUStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (vecAt m n * polyAt m P b n * 𝐛 J) : ℂ) * radonTransform n (u J) s) :=
  ⟨fun h => radonTransform_cliffordConvolveAt_of_odd hn (hP.contDiff_dual_vecAt_mul_polyAt hb)
      hP.vecAt_mul_polyAt_smul h.add_one (hP.isFunctionDist_fourier_uStar_kernel hb hm) hu hu0 ℓ s,
    fun h => radonTransform_cliffordConvolveAt_of_even hn (hP.contDiff_dual_vecAt_mul_polyAt hb)
      hP.vecAt_mul_polyAt_smul h.add_one (hP.isFunctionDist_fourier_uStar_kernel hb hm) hu hu0 ℓ
        s⟩

/-- **[BDKD07, Proposition 5.4], `V`**: for `V_{−m−p,p} = Γ((p + 1)/2)/π^{(p+1)/2} V*_{−m−p,p} =
Pv P_p(ω)ω/r^m`, `R[V_{−m−p,p} ∗ f](n, s) = i^{−p−1}π^{m/2}Γ((p + 1)/2)/Γ((m + p + 1)/2) P_p(n)n
𝓗_{u→s}[R[f](n, u)](s)` for even `p`, with `R[f](n, s)` for odd `p`, read through `ℓ`. -/
theorem radonTransform_cliffordConvolveAt_vStar (hm : 0 < m) {n : 𝔼} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / π ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalVStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * vecAt m n * 𝐛 J) : ℂ) * 𝓗₁ (radonSchwartz n hn (u J)) s) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma (((p : ℝ) + 1) / 2) / π ^ (((p : ℝ) + 1) / 2) : ℝ) : ℂ) •
          sphericalVStarCoord m p P b ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 1) * ((π ^ ((m : ℝ) / 2) * Real.Gamma (((p : ℝ) + 1) / 2) /
          Real.Gamma (((m : ℝ) + p + 1) / 2) : ℝ) : ℂ) *
          ∑ J, (ℓ (polyAt m P b n * vecAt m n * 𝐛 J) : ℂ) * radonTransform n (u J) s) :=
  ⟨fun h => radonTransform_cliffordConvolveAt_of_odd hn (hP.contDiff_dual_polyAt_mul_vecAt hb)
      hP.polyAt_mul_vecAt_smul h.add_one (hP.isFunctionDist_fourier_vStar_kernel hb hm) hu
        hu0 ℓ s,
    fun h => radonTransform_cliffordConvolveAt_of_even hn (hP.contDiff_dual_polyAt_mul_vecAt hb)
      hP.polyAt_mul_vecAt_smul h.add_one (hP.isFunctionDist_fourier_vStar_kernel hb hm) hu
        hu0 ℓ s⟩

/-- **[BDKD07, Proposition 5.5, (5.9)]**: `R[𝓗_p[f]](n, s) = i n P_p(n) ∂ₛᵖ 𝓗_{u→s}[R[f](n, u)](s)`,
`𝓗_p[f] = H_p ∗ f` (`ē₀` dropped), read through `ℓ`. -/
theorem radonTransform_cliffordConvolveAt_hilbertPFamily (hm : 0 < m) {n : 𝔼} (hn : ‖n‖ = 1)
    {u : Finset (Fin m) → 𝓢(𝔼, ℂ)} (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (cliffordConvolveAt m (hilbertPFamily m p P b) u ℓ) s =
      Complex.I * ∑ J, (ℓ (vecAt m n * polyAt m P b n * 𝐛 J) : ℂ) *
        iteratedDeriv p (𝓗₁ (radonSchwartz n hn (u J))) s :=
  radonTransform_cliffordConvolveAt_of_odd_pow hn (hP.contDiff_dual_vecAt_mul_polyAt hb)
    hP.vecAt_mul_polyAt_smul (fun ℓ => (hP.isFunctionDist_fourier_hilbertPFamily_symbol hb hm
      ℓ).congr_ae (Eventually.of_forall fun ξ => by simp [hilbertPSymbol])) hu hu0 ℓ s

/-- **[BDKD07, (5.10)]**: `F_{s→q}[R[𝓗_p[f]](n, s)](q) = F[H_p](qn) F[f](qn)`,
`F[H_p] = i(2πi)ᵖ U_{0,p}`, `U_{0,p}(ξ) = ωP_p(ξ)` (`hilbertPSymbol`), read through `ℓ`. -/
theorem fourier_radonTransform_cliffordConvolveAt_hilbertPFamily (hm : 0 < m) {n : 𝔼}
    (hn : ‖n‖ = 1) {u : Finset (Fin m) → 𝓢(𝔼, ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (q : ℝ) :
    𝓕 (radonTransform n (cliffordConvolveAt m (hilbertPFamily m p P b) u ℓ)) q =
      ∑ J, Complex.I * (2 * π * Complex.I) ^ p *
        (ℓ (hilbertPSymbol m P b (q • n) * 𝐛 J) : ℂ) * 𝓕 (u J) (q • n) :=
  fourier_radonTransform_cliffordConvolveAt hn (fun ℓ => (contDiffOn_dual_inv_norm_pow_smul
    (hP.contDiff_dual_vecAt_mul_polyAt hb) 1 ℓ).congr fun ξ _ => by simp [hilbertPSymbol])
    (hP.isFunctionDist_fourier_hilbertPFamily_symbol hb hm) hu hu0 ℓ q

omit hb in
/-- **[BDKD07, (5.11)]**: `U_{0,p}(qn) = nP_p(n) qᵖ sgn(q)`, `|n| = 1`. -/
theorem hilbertPSymbol_smul {n : 𝔼} (hn : ‖n‖ = 1) (q : ℝ) :
    hilbertPSymbol m P b (q • n) = (q ^ p * (q / |q|)) • (vecAt m n * polyAt m P b n) := by
  have h := inv_norm_pow_smul_smul (R := fun ξ => vecAt m ξ * polyAt m P b ξ) hn
    hP.vecAt_mul_polyAt_smul 1 q
  rw [pow_one, pow_one] at h
  rw [hilbertPSymbol, h]
  congr 1
  ring

omit hb in
/-- **[BDKD07, (5.13)]**: `R[P_p(∂)f](n, u) = P_p(n) ∂ᵤᵖ R[f](n, u)`, read through `ℓ`:
`ℓ(P_p(∂)f) = ∑_{k,A} ℓ(bₖe_A) Pₖ(∂)f_A`, `Pₖ(∂)f_A = g_{k,A}` the Schwartz function with
`F[g_{k,A}] = (2πi)ᵖ Pₖ F[f_A]`. -/
theorem radonTransform_polyDeriv {n : 𝔼} (hn : ‖n‖ = 1) {u : Finset (Fin m) → 𝓢(𝔼, ℂ)}
    {g : ι → Finset (Fin m) → 𝓢(𝔼, ℂ)}
    (hg : ∀ k A ξ, 𝓕 (g k A) ξ = (2 * π * Complex.I) ^ p * (P k (euclideanSpaceEquiv m ξ) : ℂ) *
      𝓕 (u A) ξ)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    radonTransform n (fun x => ∑ k, ∑ A, (ℓ (b k * 𝐛 A) : ℂ) * g k A x) s =
      ∑ A, (ℓ (polyAt m P b n * 𝐛 A) : ℂ) * iteratedDeriv p (radonTransform n (u A)) s := by
  have e : (fun x => ∑ k, ∑ A, (ℓ (b k * 𝐛 A) : ℂ) * g k A x) =
      ⇑(∑ k, ∑ A, (ℓ (b k * 𝐛 A) : ℂ) • g k A : 𝓢(𝔼, ℂ)) := funext fun x => by simp [sum_apply]
  rw [e, ← radonSchwartz_apply hn, map_sum]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, radonSchwartz_apply hn]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => ?_
  have hR : ∀ k, radonTransform n (g k A) s =
      (P k (euclideanSpaceEquiv m n) : ℂ) * iteratedDeriv p (radonTransform n (u A)) s := fun k =>
    radonTransform_eq_iteratedDeriv hn (hg k A) (fun q => by
      rw [map_smul, hP.homogeneous]; push_cast; ring) s
  simp only [hR, polyAt, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
  rw [Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by push_cast; ring

end IsCliffordMonogenicHomogeneous

namespace IsVectorMonogenicHomogeneous

variable {p : ℕ} {P : Fin m → EuclideanPoint m → ℝ} (hP : IsVectorMonogenicHomogeneous p P)
include hP

local notation "𝐠" => euclideanCliffordGenerator

variable (m p P) in
/-- The numerator `(m − 2)|ξ|²P_p(ξ) − p ξP_p(ξ)ξ` of the symbol of `W_{−m−p,p}`, homogeneous of
degree `p + 2`. -/
def wSymbolNumerator (ξ : 𝔼) : EuclideanCliffordAlgebra m :=
  ((m : ℝ) - 2) • (‖ξ‖ ^ 2 • polyAt m P 𝐠 ξ) - (p : ℝ) • (vecAt m ξ * polyAt m P 𝐠 ξ * vecAt m ξ)

omit hP in
theorem wSymbolNumerator_smul (hP : IsVectorMonogenicHomogeneous p P) (t : ℝ) (ξ : 𝔼) :
    wSymbolNumerator m p P (t • ξ) = t ^ (p + 2) • wSymbolNumerator m p P ξ := by
  simp only [wSymbolNumerator, hP.polyAt_smul, vecAt_smul, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, smul_mul_smul_comm, smul_sub, smul_smul]
  congr 2 <;> ring

theorem contDiff_dual_wSymbolNumerator (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    ContDiff ℝ ∞ fun ξ : 𝔼 => ℓ (wSymbolNumerator m p P ξ) := by
  have hH := (hP.isSolidHarmonic_harmonicPartW hm ℓ).contDiff
  have hT := (hP.isSolidHarmonic_weightT ℓ).contDiff
  have e : (fun ξ : 𝔼 => ℓ (wSymbolNumerator m p P ξ)) = fun ξ =>
      ((m : ℝ) - 2) * (‖ξ‖ ^ 2 * (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) ξ) - (p : ℝ) *
        ((harmonicPartW p P ℓ ∘ euclideanSpaceEquiv m) ξ + ((m : ℝ) - 2) / ((m : ℝ) + 2 * p) *
          (‖ξ‖ ^ 2 * (weightT P 𝐠 ℓ ∘ euclideanSpaceEquiv m) ξ)) := funext fun ξ => by
    simp only [wSymbolNumerator, map_sub, map_smul, smul_eq_mul, Function.comp_apply,
      harmonicPartW, weightW, weightT, polyAt, vecAt, ← sq_euclideanNorm,
      euclideanNorm_euclideanSpaceEquiv]
    ring
  rw [e]
  have hN : ContDiff ℝ ∞ fun ξ : 𝔼 => ‖ξ‖ ^ 2 := contDiff_norm_sq ℝ
  exact (contDiff_const.mul (hN.mul hT)).sub
    (contDiff_const.mul (hH.add (contDiff_const.mul (hN.mul hT))))

/-- **`F[W_{−m−p,p}]` as a function** [BDKD06b, Theorem 4.3] at `λ = −m − p`:
`W_{−m−p,p} = Γ(p/2)/π^{p/2} W*_{−m−p,p}` has the symbol
`i^{−p}π^{m/2}Γ(p/2)/((m + p)Γ((m + p)/2)) |ξ|^{−p−2}((m − 2)|ξ|²P_p(ξ) − pξP_p(ξ)ξ)`. -/
theorem isFunctionDist_fourier_wStar_kernel (hm : 0 < m)
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) :
    IsFunctionDist (𝓕 (((Real.Gamma ((p : ℝ) / 2) / π ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
      sphericalWStarCoord m p P ℓ (-m - p))) fun ξ => (-Complex.I) ^ p *
        ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
          (ℓ ((‖ξ‖ ^ (p + 2))⁻¹ • wSymbolNumerator m p P ξ) : ℂ) := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hs0 : (-(m : ℂ) - p) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  rw [FourierTransform.fourier_smul, hP.fourier_sphericalWStarCoord hm ℓ hs0,
    show -(-(m : ℂ) - p) - m - 2 * p = -(p : ℂ) by ring,
    show -(m : ℂ) - p + m + 2 * p = p by ring]
  have hT := (hP.isSolidHarmonic_weightT ℓ).isFunctionDist_solidHarmonicTStar (s := -(p : ℂ))
    (by simp only [finrank_euclideanSpace_fin, Complex.neg_re, Complex.natCast_re]; linarith)
  have hW := hP.isFunctionDist_sphericalWStarCoord hm ℓ (s := -(p : ℂ))
    (by simp only [Complex.neg_re, Complex.natCast_re]; linarith)
  have e : ∀ A B : 𝓢'(𝔼, ℂ), ((m : ℂ) - 2) • A - (p : ℂ) • B =
      ((m : ℂ) - 2) • A + (-(p : ℂ)) • B := fun A B => by
    rw [sub_eq_add_neg]; congr 1; exact (neg_smul _ _).symm
  rw [e]
  refine ((((hT.smul ((m : ℂ) - 2)).add (hW.smul (-(p : ℂ)))).smul _).smul _).congr_ae ?_
  filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with ξ hξ
  have hξ' : ‖ξ‖ ≠ 0 := norm_ne_zero_iff.2 hξ
  simp only [Function.comp_apply, weightT, wSymbolNumerator,
    map_smul, map_sub, smul_eq_mul, polyAt, vecAt]
  rw [show -(p : ℂ) + 2 * p = ((p : ℝ) : ℂ) by push_cast; ring,
    show -(p : ℂ) - 2 = -((p + 2 : ℕ) : ℂ) by push_cast; ring, cpow_norm_neg_natCast,
    cpow_norm_neg_natCast]
  have hG := gamma_div_pi_mul_radialNormalizer (m := m) (p : ℝ)
  have hI : (-Complex.I) ^ (p + 2) = -(-Complex.I) ^ p := by rw [pow_add]; simp
  have hmp : ((m : ℂ) + p) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < m + p).ne'
  have hmp' : ((m : ℝ) + p) ≠ 0 := by positivity
  rw [hI]
  push_cast at hG ⊢
  generalize (ℓ (∑ k, P k ((euclideanSpaceEquiv m) ξ) • 𝐠 k)) = A
  generalize (ℓ ((CliffordAlgebra.ι (euclideanQuadraticForm m)) ((euclideanSpaceEquiv m) ξ) *
    (∑ k, P k ((euclideanSpaceEquiv m) ξ) • 𝐠 k) *
      (CliffordAlgebra.ι (euclideanQuadraticForm m)) ((euclideanSpaceEquiv m) ξ))) = B
  have ht : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast hξ'
  have hpow : ((‖ξ‖ : ℂ) ^ p)⁻¹ = (‖ξ‖ : ℂ) ^ 2 * ((‖ξ‖ : ℂ) ^ (p + 2))⁻¹ := by
    rw [pow_add]; field_simp
  have hinv : (-(m : ℂ) - p)⁻¹ = -((m : ℂ) + p)⁻¹ := by
    rw [show -(m : ℂ) - p = -((m : ℂ) + p) by ring, inv_neg]
  rw [hpow, hinv, div_mul_eq_div_div_swap]
  linear_combination ((-Complex.I) ^ p * ((m : ℂ) + p)⁻¹ * (((‖ξ‖ : ℂ) ^ (p + 2))⁻¹ *
    (((m : ℂ) - 2) * ((‖ξ‖ : ℂ) ^ 2 * A) - p * B))) * hG

/-- **[BDKD07, Proposition 5.4], `W`**: for `W_{−m−p,p} = Γ(p/2)/π^{p/2} W*_{−m−p,p} =
Pv ωP_p(ω)ω/r^m`, `p ≥ 1`, `R[W_{−m−p,p} ∗ f](n, s) = i^{−p−2}π^{m/2}pΓ(p/2)/((m + p)Γ((m + p)/2))
(nP_p(n)n − (m − 2)/p P_p(n)) R[f](n, s)` for even `p`, with `𝓗_{u→s}[R[f](n, u)](s)` for odd `p`
(where [BDKD07] prints `ωP_p(ω)ω − (m − 2)/p P_p(ω)`), read through `ℓ`. -/
theorem radonTransform_cliffordConvolveAt_wStar (hm : 0 < m) (hp : 1 ≤ p) {n : 𝔼}
    (hn : ‖n‖ = 1) {u : Finset (Fin m) → 𝓢(𝔼, ℂ)}
    (hu : ∀ J, HasCompactSupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (hu0 : ∀ J, (0 : 𝔼) ∉ tsupport ⇑(𝓕 (u J) : 𝓢(𝔼, ℂ)))
    (ℓ : Module.Dual ℝ (EuclideanCliffordAlgebra m)) (s : ℝ) :
    (Even p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / π ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalWStarCoord m p P ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 2) * ((π ^ ((m : ℝ) / 2) * (p * Real.Gamma ((p : ℝ) / 2)) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
          ∑ J, (ℓ ((vecAt m n * polyAt m P 𝐠 n * vecAt m n -
            (((m : ℝ) - 2) / p) • polyAt m P 𝐠 n) * 𝐛 J) : ℂ) * radonTransform n (u J) s) ∧
    (Odd p → radonTransform n (cliffordConvolveAt m (fun ℓ =>
        ((Real.Gamma ((p : ℝ) / 2) / π ^ ((p : ℝ) / 2) : ℝ) : ℂ) •
          sphericalWStarCoord m p P ℓ (-m - p)) u ℓ) s =
        (-Complex.I) ^ (p + 2) * ((π ^ ((m : ℝ) / 2) * (p * Real.Gamma ((p : ℝ) / 2)) /
          (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
          ∑ J, (ℓ ((vecAt m n * polyAt m P 𝐠 n * vecAt m n -
            (((m : ℝ) - 2) / p) • polyAt m P 𝐠 n) * 𝐛 J) : ℂ) *
            𝓗₁ (radonSchwartz n hn (u J)) s) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hRn : wSymbolNumerator m p P n = (-(p : ℝ)) • (vecAt m n * polyAt m P 𝐠 n * vecAt m n -
      (((m : ℝ) - 2) / p) • polyAt m P 𝐠 n) := by
    rw [wSymbolNumerator, hn, one_pow, one_smul, smul_sub, smul_smul,
      show -(p : ℝ) * (((m : ℝ) - 2) / p) = -((m : ℝ) - 2) by field_simp]
    module
  have hc : ∀ x : ℂ, (-Complex.I) ^ p *
      ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) * ((-(p : ℝ) : ℂ) * x) =
      (-Complex.I) ^ (p + 2) * ((π ^ ((m : ℝ) / 2) * (p * Real.Gamma ((p : ℝ) / 2)) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) * x := fun x => by
    rw [pow_add, neg_sq, Complex.I_sq]
    push_cast
    ring
  have hsum : ∀ g : Finset (Fin m) → ℂ, (-Complex.I) ^ p *
      ((π ^ ((m : ℝ) / 2) * Real.Gamma ((p : ℝ) / 2) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ∑ J, (ℓ (wSymbolNumerator m p P n * 𝐛 J) : ℂ) * g J =
      (-Complex.I) ^ (p + 2) * ((π ^ ((m : ℝ) / 2) * (p * Real.Gamma ((p : ℝ) / 2)) /
        (((m : ℝ) + p) * Real.Gamma (((m : ℝ) + p) / 2)) : ℝ) : ℂ) *
        ∑ J, (ℓ ((vecAt m n * polyAt m P 𝐠 n * vecAt m n -
          (((m : ℝ) - 2) / p) • polyAt m P 𝐠 n) * 𝐛 J) : ℂ) * g J := fun g => by
    rw [← hc, Finset.mul_sum]
    simp only [hRn, smul_mul_assoc, map_smul, smul_eq_mul, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    push_cast
    ring
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← hsum]
    exact radonTransform_cliffordConvolveAt_of_even hn (hP.contDiff_dual_wSymbolNumerator hm)
      hP.wSymbolNumerator_smul (h.add (by norm_num)) (hP.isFunctionDist_fourier_wStar_kernel hm)
      hu hu0 ℓ s
  · rw [← hsum]
    exact radonTransform_cliffordConvolveAt_of_odd hn (hP.contDiff_dual_wSymbolNumerator hm)
      hP.wSymbolNumerator_smul (h.add_even (by norm_num)) (hP.isFunctionDist_fourier_wStar_kernel hm)
      hu hu0 ℓ s

end IsVectorMonogenicHomogeneous

end CliffordAnalysis
