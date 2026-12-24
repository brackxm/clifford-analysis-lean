/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.MatrixCauchyMonogenic
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicCauchy

/-!
# The Hermitean Clifford–Stokes theorems and the Hermitean Cauchy–Pompeiu formula

[BDKDeSPS09, §§3–4]. On a smooth domain `Γ⁺` of `ℝ^{2n}` (`D : SmoothDomain (n + 1 + n + 1)`, the
paper's `n` being `n + 1`), for `ℂ_{2n}`-valued functions `f`, `g` (`ℂ ⊗ ℝ_{0,2n}`, through their
real and imaginary parts):

* `cInt` — the integral of a `ℂ_{2n}`-valued function against a measure, on both parts; `hVol` —
  the integral over `Γ⁺` against `dV(X)` (Lebesgue measure), `hVolW` — against
  `dW(Z, Z†) = (−1)^{n(n+1)/2}(2i)ⁿ dV(X)` (`Hermitian/SurfaceForms.lean`, `hermVolForm_eq`);
* `cRightDirac`, `cRightDiracJ` — `f ∂_X`, `f ∂_{X|}`, and `hRightDiracZ`, `hRightDiracZDagger` —
  `f ∂_Z = −¼(f∂_X − i f∂_{X|})`, `f ∂_{Z†} = ¼(f∂_X + i f∂_{X|})`;
* **the Clifford–Stokes theorem** for `ℂ_{2n}`-valued functions (`cStokes`),
  `∫_{∂Γ} f dσ_X g = ∫_Γ ((f∂_X)g + f(∂_X g)) dV`, and its rotation by `s_J` (`cStokesJ`, with
  `dσ_{X|} = ν| dS`); the Clifford–Cauchy theorems (`cCauchy`, `cCauchyJ`);
* **the Hermitean Clifford–Stokes theorems** (`hermStokes`, `hermStokesDagger`):
  `∫_{∂Γ} f dσ_Z g = ∫_Γ ((f∂_Z)g + f(∂_Z g)) dW` and
  `∫_{∂Γ} f (−dσ_{Z†}) g = ∫_Γ ((f∂_{Z†})g + f(∂_{Z†} g)) dW`; the Hermitean Clifford–Cauchy
  theorems (`hermCauchy`, `hermCauchyDagger`);
* **the matrix Stokes theorem** (`matrixStokes`): for circulant matrices `F`, `G`,
  `∫_{∂Γ} F dΣ G = ∫_Γ [(F D)G + F(D G)] dW`;
* **the Hermitean Cauchy–Pompeiu formula** (`hermCauchyPompeiu_inner`,
  `hermCauchyPompeiu_outer`): `∫_{∂Γ} 𝓔(Z − V) dΣ G − ∫_Γ 𝓔(Z − V)[D G] dW` is
  `(−1)^{n(n+1)/2}(2i)ⁿ G(Y)` in `Γ⁺` and `O` in `Γ⁻`, from the Cauchy–Pompeiu formulae for
  `∂_X` and, rotated by `s_J`, for `∂_{X|}`; the Hermitean Cauchy integral formulae follow
  (`matrixCauchy_eq_of_isHMonogenicAt_inner`, `_outer`).

Continuity and integrability of `ℂ_{2n}`-valued functions are read on both parts (`CCont`, `CInt`).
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

/-! ## Products of `ℂ_{2n}`-valued functions on their parts -/

/-- `(a + ib)(c + id) = (ac − bd) + i(ad + bc)`. -/
theorem cplx_mul (a b c d : ℛ) : cplx a b * cplx c d = cplx (a * c - b * d) (a * d + b * c) := by
  simp only [cplx, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, smul_smul, Complex.I_mul_I,
    TensorProduct.tmul_sub, TensorProduct.tmul_add, smul_add, neg_smul, one_smul]
  abel

/-- `−a b = −(a b)` in `ℂ_{2n}`, stated with the negation of `ℂ ⊗ ℝ_{0,2n}` found by instance search. -/
theorem neg_mul_tmul (a b : 𝔸) : -a * b = -(a * b) := neg_mul a b

private theorem neg_neg_tmul (a : 𝔸) : -(-a) = a := neg_neg a

theorem one_tmul_eq_cplx (a : ℛ) : (1 : ℂ) ⊗ₜ[ℝ] a = cplx a 0 := by simp [cplx]

theorem eq_cplx (x : 𝔸) : x = cplx (complexifyRe x) (complexifyIm x) := (cplx_re_im x).symm

theorem smul_cplx (z : ℂ) (a b : ℛ) :
    z • cplx a b = cplx (z.re • a - z.im • b) (z.re • b + z.im • a) := by
  refine complexify_ext ?_ ?_ <;>
    simp only [complexifyRe_smul, complexifyIm_smul, complexifyRe_cplx, complexifyIm_cplx]

/-! ## Integrals and continuity of `ℂ_{2n}`-valued functions -/

section Integral

variable {α : Type*} [MeasurableSpace α]

/-- **The integral of a `ℂ_{2n}`-valued function**, on its real and imaginary parts. -/
def cInt (μ : Measure α) (F : α → 𝔸) : 𝔸 :=
  cplx ((𝔈).symm (∫ a, 𝔈 (reF F a) ∂μ)) ((𝔈).symm (∫ a, 𝔈 (imF F a) ∂μ))

/-- Both parts of a `ℂ_{2n}`-valued function are integrable. -/
def CInt (μ : Measure α) (F : α → 𝔸) : Prop :=
  Integrable (fun a => 𝔈 (reF F a)) μ ∧ Integrable (fun a => 𝔈 (imF F a)) μ

variable {μ : Measure α}

theorem cInt_cplx (A B : α → ℛ) :
    cInt μ (fun a => cplx (A a) (B a)) =
      cplx ((𝔈).symm (∫ a, 𝔈 (A a) ∂μ)) ((𝔈).symm (∫ a, 𝔈 (B a) ∂μ)) := by
  simp [cInt, reF, imF]

theorem cInt_congr {F G : α → 𝔸} (h : ∀ a, F a = G a) : cInt μ F = cInt μ G := by
  rw [funext h]

theorem cInt_add {F G : α → 𝔸} (hF : CInt μ F) (hG : CInt μ G) :
    cInt μ (fun a => F a + G a) = cInt μ F + cInt μ G := by
  have h1 : (fun a => 𝔈 (reF (fun a => F a + G a) a)) = fun a => 𝔈 (reF F a) + 𝔈 (reF G a) :=
    funext fun a => by simp [reF]
  have h2 : (fun a => 𝔈 (imF (fun a => F a + G a) a)) = fun a => 𝔈 (imF F a) + 𝔈 (imF G a) :=
    funext fun a => by simp [imF]
  rw [cInt, cInt, cInt, h1, h2, integral_add hF.1 hG.1, integral_add hF.2 hG.2, map_add, map_add,
    cplx_add_cplx]

theorem cInt_sub {F G : α → 𝔸} (hF : CInt μ F) (hG : CInt μ G) :
    cInt μ (fun a => F a - G a) = cInt μ F - cInt μ G := by
  have h1 : (fun a => 𝔈 (reF (fun a => F a - G a) a)) = fun a => 𝔈 (reF F a) - 𝔈 (reF G a) :=
    funext fun a => by simp [reF]
  have h2 : (fun a => 𝔈 (imF (fun a => F a - G a) a)) = fun a => 𝔈 (imF F a) - 𝔈 (imF G a) :=
    funext fun a => by simp [imF]
  rw [cInt, cInt, cInt, h1, h2, integral_sub hF.1 hG.1, integral_sub hF.2 hG.2, map_sub, map_sub,
    cplx_sub_cplx]

theorem cInt_smul (z : ℂ) {F : α → 𝔸} (hF : CInt μ F) :
    cInt μ (fun a => z • F a) = z • cInt μ F := by
  have h1 : (fun a => 𝔈 (reF (fun a => z • F a) a)) =
      fun a => z.re • 𝔈 (reF F a) - z.im • 𝔈 (imF F a) :=
    funext fun a => by simp [reF, imF, complexifyRe_smul]
  have h2 : (fun a => 𝔈 (imF (fun a => z • F a) a)) =
      fun a => z.re • 𝔈 (imF F a) + z.im • 𝔈 (reF F a) :=
    funext fun a => by simp [reF, imF, complexifyIm_smul]
  have i1 : Integrable (fun a => z.re • 𝔈 (reF F a)) μ := hF.1.smul z.re
  have i2 : Integrable (fun a => z.im • 𝔈 (imF F a)) μ := hF.2.smul z.im
  have i3 : Integrable (fun a => z.re • 𝔈 (imF F a)) μ := hF.2.smul z.re
  have i4 : Integrable (fun a => z.im • 𝔈 (reF F a)) μ := hF.1.smul z.im
  rw [cInt, cInt, h1, h2, integral_sub i1 i2, integral_add i3 i4, integral_smul, integral_smul,
    integral_smul, integral_smul, map_sub, map_add, map_smul, map_smul, map_smul, map_smul,
    smul_cplx]

theorem cInt_neg {F : α → 𝔸} : cInt μ (fun a => -F a) = -cInt μ F := by
  have h1 : (fun a => 𝔈 (reF (fun a => -F a) a)) = fun a => -𝔈 (reF F a) :=
    funext fun a => by simp [reF]
  have h2 : (fun a => 𝔈 (imF (fun a => -F a) a)) = fun a => -𝔈 (imF F a) :=
    funext fun a => by simp [imF]
  rw [cInt, cInt, h1, h2, integral_neg, integral_neg, map_neg, map_neg, neg_cplx]

theorem CInt.add {F G : α → 𝔸} (hF : CInt μ F) (hG : CInt μ G) : CInt μ (fun a => F a + G a) :=
  ⟨(hF.1.add hG.1).congr (Eventually.of_forall fun a => by simp [reF]),
    (hF.2.add hG.2).congr (Eventually.of_forall fun a => by simp [imF])⟩

theorem CInt.sub {F G : α → 𝔸} (hF : CInt μ F) (hG : CInt μ G) : CInt μ (fun a => F a - G a) :=
  ⟨(hF.1.sub hG.1).congr (Eventually.of_forall fun a => by simp [reF]),
    (hF.2.sub hG.2).congr (Eventually.of_forall fun a => by simp [imF])⟩

theorem CInt.neg {F : α → 𝔸} (hF : CInt μ F) : CInt μ (fun a => -F a) :=
  ⟨hF.1.neg.congr (Eventually.of_forall fun a => by simp [reF]),
    hF.2.neg.congr (Eventually.of_forall fun a => by simp [imF])⟩

theorem CInt.smul (z : ℂ) {F : α → 𝔸} (hF : CInt μ F) : CInt μ (fun a => z • F a) :=
  ⟨((hF.1.smul z.re).sub (hF.2.smul z.im)).congr (Eventually.of_forall fun a => by
      simp [reF, imF, complexifyRe_smul]),
    ((hF.2.smul z.re).add (hF.1.smul z.im)).congr (Eventually.of_forall fun a => by
      simp [reF, imF, complexifyIm_smul])⟩

theorem CInt.congr {F G : α → 𝔸} (hF : CInt μ F) (h : ∀ a, F a = G a) : CInt μ G := by
  rwa [← funext h]

/-- Integrability of both parts on a set passes to its subsets. -/
theorem CInt.mono_set {F : α → 𝔸} {s t : Set α} (hF : CInt (μ.restrict t) F) (h : s ⊆ t) :
    CInt (μ.restrict s) F :=
  ⟨IntegrableOn.mono_set hF.1 h, IntegrableOn.mono_set hF.2 h⟩

theorem cInt_eq_zero_of_ae {F : α → 𝔸} (h : ∀ᵐ a ∂μ, F a = 0) : cInt μ F = 0 := by
  have h1 : ∫ a, 𝔈 (reF F a) ∂μ = 0 := integral_eq_zero_of_ae (h.mono fun a ha => by simp [reF, ha])
  have h2 : ∫ a, 𝔈 (imF F a) ∂μ = 0 := integral_eq_zero_of_ae (h.mono fun a ha => by simp [imF, ha])
  simp [cInt, h1, h2, cplx]

end Integral

section Continuity

variable {α : Type*} [TopologicalSpace α]

/-- Both parts of a `ℂ_{2n}`-valued function are continuous on `S`. -/
def CCont (S : Set α) (F : α → 𝔸) : Prop :=
  ContinuousOn (fun a => 𝔈 (reF F a)) S ∧ ContinuousOn (fun a => 𝔈 (imF F a)) S

variable {S : Set α}

private theorem CCont.of_cplx {a b : α → ℛ} (ha : ContinuousOn (fun x => 𝔈 (a x)) S)
    (hb : ContinuousOn (fun x => 𝔈 (b x)) S) : CCont S (fun x => cplx (a x) (b x)) := by
  simpa [CCont, reF, imF] using ⟨ha, hb⟩

theorem CCont.real {a : α → ℛ} (ha : ContinuousOn (fun x => 𝔈 (a x)) S) :
    CCont S (fun x => (1 : ℂ) ⊗ₜ[ℝ] a x) := by
  simp only [one_tmul_eq_cplx]; exact CCont.of_cplx ha (by simpa using continuousOn_const)

theorem CCont.add {F G : α → 𝔸} (hF : CCont S F) (hG : CCont S G) : CCont S (fun a => F a + G a) :=
  ⟨(hF.1.add hG.1).congr fun a _ => by simp [reF], (hF.2.add hG.2).congr fun a _ => by simp [imF]⟩

theorem CCont.sub {F G : α → 𝔸} (hF : CCont S F) (hG : CCont S G) : CCont S (fun a => F a - G a) :=
  ⟨(hF.1.sub hG.1).congr fun a _ => by simp [reF], (hF.2.sub hG.2).congr fun a _ => by simp [imF]⟩

theorem CCont.neg {F : α → 𝔸} (hF : CCont S F) : CCont S (fun a => -F a) :=
  ⟨hF.1.neg.congr fun a _ => by simp [reF], hF.2.neg.congr fun a _ => by simp [imF]⟩

theorem CCont.smul (z : ℂ) {F : α → 𝔸} (hF : CCont S F) : CCont S (fun a => z • F a) :=
  ⟨((hF.1.const_smul z.re).sub (hF.2.const_smul z.im)).congr fun a _ => by
      simp [reF, imF, complexifyRe_smul],
    ((hF.2.const_smul z.re).add (hF.1.const_smul z.im)).congr fun a _ => by
      simp [reF, imF, complexifyIm_smul]⟩

theorem CCont.mul {F G : α → 𝔸} (hF : CCont S F) (hG : CCont S G) : CCont S (fun a => F a * G a) := by
  have e : ∀ a, F a * G a = cplx (complexifyRe (F a) * complexifyRe (G a) -
      complexifyIm (F a) * complexifyIm (G a)) (complexifyRe (F a) * complexifyIm (G a) +
        complexifyIm (F a) * complexifyRe (G a)) := fun a => by
    rw [eq_cplx (F a), eq_cplx (G a), cplx_mul]; simp
  simp only [e]
  refine CCont.of_cplx ?_ ?_ <;> simp only [map_sub, map_add]
  · exact (continuousOn_coord_mul hF.1 hG.1).sub (continuousOn_coord_mul hF.2 hG.2)
  · exact (continuousOn_coord_mul hF.1 hG.2).add (continuousOn_coord_mul hF.2 hG.1)

theorem CCont.mono {F : α → 𝔸} {T : Set α} (hF : CCont S F) (h : T ⊆ S) : CCont T F :=
  ⟨hF.1.mono h, hF.2.mono h⟩

theorem CCont.congr {F G : α → 𝔸} (hF : CCont S F) (h : ∀ a ∈ S, F a = G a) : CCont S G :=
  ⟨hF.1.congr fun a ha => by simp [reF, h a ha], hF.2.congr fun a ha => by simp [imF, h a ha]⟩

theorem CCont.cInt [MeasurableSpace α] [OpensMeasurableSpace α] [T2Space α] {μ : Measure α}
    [IsFiniteMeasureOnCompacts μ] {F : α → 𝔸} {K : Set α} (hK : IsCompact K) (hF : CCont K F) :
    CInt (μ.restrict K) F :=
  ⟨hF.1.integrableOn_compact hK, hF.2.integrableOn_compact hK⟩

end Continuity

/-! ## The Clifford–Stokes theorems for `ℂ_{2n}`-valued functions -/

/-- The rotated right Dirac operator `f ∂_s = s[(s̄ f s)∂]s̄`. -/
def rotRightDirac (s : 𝕊) (f : 𝔼 → ℛ) (x : 𝔼) : ℛ :=
  spinAd s (smoothRightDirac (fun y => spinAd (star s) (f y)) x)

/-- **`f ∂_X` on `ℂ_{2n}`-valued functions**, on both parts. -/
def cRightDirac (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  cplx (smoothRightDirac (reF F) x) (smoothRightDirac (imF F) x)

/-- **`f ∂_{X|}`**: the right Dirac operator rotated by `s_J`, on both parts. -/
def cRightDiracJ (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  cplx (rotRightDirac (sJSpin n) (reF F) x) (rotRightDirac (sJSpin n) (imF F) x)

/-- **`f ∂_Z = −¼(f∂_X − i f∂_{X|})`**. -/
def hRightDiracZ (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  (-(1 / 4 : ℂ)) • (cRightDirac F x - Complex.I • cRightDiracJ F x)

/-- **`f ∂_{Z†} = ¼(f∂_X + i f∂_{X|})`**. -/
def hRightDiracZDagger (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  (1 / 4 : ℂ) • (cRightDirac F x + Complex.I • cRightDiracJ F x)

/-- Both parts of a `ℂ_{2n}`-valued function are of class `C¹` on `U`. -/
structure PartsContDiffOn (F : 𝔼 → 𝔸) (U : Set 𝔼) : Prop where
  re : CliffordContDiffOn 1 (reF F) U
  im : CliffordContDiffOn 1 (imF F) U

variable (D : SmoothDomain (n + 1 + n + 1))

/-- **`∫_Γ F dV(X)`**, Lebesgue measure on `Γ⁺`. -/
def hVol (F : 𝔼 → 𝔸) : 𝔸 := cInt (volume.restrict (domainInner D)) F

/-- **`∫_Γ F dW(Z, Z†)`**: by (3.4), `dW(Z, Z†) = (−1)^{n(n+1)/2}(2i)ⁿ dV(X)` (`hermVolForm_eq`,
`hermSurfConst_eq_hermVolConst`). -/
def hVolW (F : 𝔼 → 𝔸) : 𝔸 := hermConst n • hVol D F

theorem hIntegral_eq_cInt (F : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸) :
    hIntegral D F = cInt D.surfaceMeasure F := rfl

variable {D}

/-! ### Real-valued facts -/

theorem continuousOn_coord_spinAd (s : 𝕊) {α : Type*} [TopologicalSpace α] {S : Set α}
    {a : α → ℛ} (ha : ContinuousOn (fun x => 𝔈 (a x)) S) :
    ContinuousOn (fun x => 𝔈 (spinAd s (a x))) S :=
  ((spinAdCoord s).continuous.comp_continuousOn ha).congr fun _ _ => (spinAdCoord_apply s _).symm

theorem continuousOn_coord_smoothRightDirac {f : 𝔼 → ℛ} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun x => 𝔈 (smoothRightDirac f x)) U := by
  have hg : ContDiffOn ℝ 1 (cliffordCoordinates f) U := hf
  have hd := hg.continuousOn_fderiv_of_isOpen hU le_rfl
  have hp : ∀ i, ContinuousOn (fun x => 𝔈 (smoothPartial i f x)) U := fun i =>
    (hd.clm_apply continuousOn_const).congr fun x hx =>
      cliffordCoordinates_smoothPartial_apply i f x
        ((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero)
  have e : (fun x => 𝔈 (smoothRightDirac f x)) = fun x => ∑ i, 𝔈 (smoothPartial i f x *
      CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)) := by
    funext x; simp [smoothRightDirac, map_sum]
  rw [e]
  exact continuousOn_finsetSum _ fun i _ => continuousOn_coord_mul (hp i) continuousOn_const

theorem continuousOn_coord_smoothDirac {f : 𝔼 → ℛ} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun x => 𝔈 (smoothDirac f x)) U :=
  continuousOn_cliffordCoordinates_smoothDirac hU hf

theorem continuousOn_coord_rotDirac (s : 𝕊) {f : 𝔼 → ℛ} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun x => 𝔈 (rotDirac s f x)) U :=
  continuousOn_coord_spinAd s (continuousOn_coord_smoothDirac hU (cliffordContDiffOn_spinAd _ hf))

theorem continuousOn_coord_rotRightDirac (s : 𝕊) {f : 𝔼 → ℛ} {U : Set 𝔼} (hU : IsOpen U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun x => 𝔈 (rotRightDirac s f x)) U :=
  continuousOn_coord_spinAd s
    (continuousOn_coord_smoothRightDirac hU (cliffordContDiffOn_spinAd _ hf))

theorem continuousOn_coord_trace {f : 𝔼 → ℛ} {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U)
    (hf : CliffordContDiffOn 1 f U) : ContinuousOn (fun ζ => 𝔈 (f (𝔢 ζ))) D.boundary :=
  hf.continuousOn.comp (𝔢).continuous.continuousOn fun _ hζ =>
    hsub (domainBoundary_subset_closure_domainInner D
      ((mem_domainBoundary_euclideanSpaceEquiv D).2 hζ))

private theorem integrableOn_domainInner_of_continuousOn
    {f : 𝔼 → EuclideanCliffordCoordinates (n + 1 + n + 1)}
    {U : Set 𝔼} (hsub : closure (domainInner D) ⊆ U) (hf : ContinuousOn f U) :
    IntegrableOn f (domainInner D) :=
  ((hf.mono hsub).integrableOn_compact (isCompact_closure_domainInner D)).mono_set subset_closure

/-- The rotated Clifford–Stokes theorem on `Γ⁺`: `∫_{∂Γ} g ν_s f dS = ∫_{Γ⁺} ((g ∂_s) f + g (∂_s f))`. -/
private theorem rotStokes (s : 𝕊) {g f : 𝔼 → ℛ} {U : Set 𝔼} (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (g (𝔢 ζ) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure =
      ∫ x in domainInner D, 𝔈 (rotRightDirac s g x * f x + g x * rotDirac s f x) := by
  have h := congrArg (spinAdCoord s) (boundaryFlux_eq_integral_inner D hU hsub
    (cliffordContDiffOn_spinAd (star s) hg) (cliffordContDiffOn_spinAd (star s) hf))
  rw [boundaryFlux, ← ContinuousLinearEquiv.integral_comp_comm,
    ← ContinuousLinearEquiv.integral_comp_comm] at h
  simp only [spinAdCoord_apply, cliffordCoordinates_apply, spinAd_mul, spinAd_spinAd_star,
    (spinAd s).map_add] at h
  exact h

/-! ### The splitting into parts -/

/-- **A real Stokes identity gives the `ℂ_{2n}`-valued one**, on the parts. -/
private theorem cStokes_of_real {N : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ}
    {L R : (𝔼 → ℛ) → 𝔼 → ℛ} {P : (𝔼 → ℛ) → Prop}
    (hS : ∀ g f, P g → P f → ∫ ζ, 𝔈 (g (𝔢 ζ) * N ζ * f (𝔢 ζ)) ∂D.surfaceMeasure =
      ∫ x in domainInner D, 𝔈 (L g x * f x + g x * R f x))
    (hIs : ∀ g f, P g → P f → Integrable (fun ζ => 𝔈 (g (𝔢 ζ) * N ζ * f (𝔢 ζ))) D.surfaceMeasure)
    (hIv : ∀ g f, P g → P f →
      IntegrableOn (fun x => 𝔈 (L g x * f x + g x * R f x)) (domainInner D))
    {f g : 𝔼 → 𝔸} (hf₁ : P (reF f)) (hf₂ : P (imF f)) (hg₁ : P (reF g)) (hg₂ : P (imF g)) :
    cInt D.surfaceMeasure (fun ζ => f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ N ζ) * g (𝔢 ζ)) =
      hVol D (fun x => cplx (L (reF f) x) (L (imF f) x) * g x +
        f x * cplx (R (reF g) x) (R (imF g) x)) := by
  have e1 : ∀ ζ, f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ N ζ) * g (𝔢 ζ) =
      cplx (reF f (𝔢 ζ) * N ζ * reF g (𝔢 ζ) - imF f (𝔢 ζ) * N ζ * imF g (𝔢 ζ))
        (reF f (𝔢 ζ) * N ζ * imF g (𝔢 ζ) + imF f (𝔢 ζ) * N ζ * reF g (𝔢 ζ)) := fun ζ => by
    rw [eq_cplx (f _), eq_cplx (g _), one_tmul_eq_cplx, cplx_mul]
    simp only [mul_zero, sub_zero, zero_add, cplx_mul, reF, imF]
  have e2 : ∀ x, cplx (L (reF f) x) (L (imF f) x) * g x + f x * cplx (R (reF g) x) (R (imF g) x) =
      cplx ((L (reF f) x * reF g x + reF f x * R (reF g) x) -
          (L (imF f) x * imF g x + imF f x * R (imF g) x))
        ((L (reF f) x * imF g x + reF f x * R (imF g) x) +
          (L (imF f) x * reF g x + imF f x * R (reF g) x)) := fun x => by
    rw [eq_cplx (g x), eq_cplx (f x), cplx_mul, cplx_mul, cplx_add_cplx]
    simp only [reF, imF]
    congr 1 <;> abel
  rw [cInt_congr e1, cInt_cplx, hVol, cInt_congr e2, cInt_cplx]
  simp only [map_sub, map_add]
  simp only [map_add] at hS hIv
  rw [integral_sub (hIs _ _ hf₁ hg₁) (hIs _ _ hf₂ hg₂), integral_add (hIs _ _ hf₁ hg₂)
    (hIs _ _ hf₂ hg₁), integral_sub (hIv _ _ hf₁ hg₁) (hIv _ _ hf₂ hg₂),
    integral_add (hIv _ _ hf₁ hg₂) (hIv _ _ hf₂ hg₁), hS _ _ hf₁ hg₁, hS _ _ hf₂ hg₂,
    hS _ _ hf₁ hg₂, hS _ _ hf₂ hg₁]

variable {U : Set (EuclideanPoint (n + 1 + n + 1))}

private theorem integrable_flux (hsub : closure (domainInner D) ⊆ U) {g f : 𝔼 → ℛ}
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    Integrable (fun ζ => 𝔈 (g (𝔢 ζ) * cliffordNormal D ζ * f (𝔢 ζ))) D.surfaceMeasure :=
  D.integrable_of_continuousOn (continuousOn_coord_mul (continuousOn_coord_mul
    (continuousOn_coord_trace hsub hg) (continuousOn_coord_cliffordNormal D))
      (continuousOn_coord_trace hsub hf))

/-- The Clifford–Stokes integrand `(g∂)f + g(∂f)` of functions of class `C¹` on an open `U` is
integrable on every compact `K ⊆ U`. -/
theorem integrableOn_stokes_of_isCompact {K : Set 𝔼} (hKc : IsCompact K) (hU : IsOpen U)
    (hK : K ⊆ U) {g f : 𝔼 → ℛ} (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    IntegrableOn (fun x => 𝔈 (smoothRightDirac g x * f x + g x * smoothDirac f x)) K := by
  refine ContinuousOn.integrableOn_compact hKc (ContinuousOn.mono ?_ hK)
  simp only [map_add]
  exact (continuousOn_coord_mul (continuousOn_coord_smoothRightDirac hU hg) hf.continuousOn).add
    (continuousOn_coord_mul hg.continuousOn (continuousOn_coord_smoothDirac hU hf))

private theorem integrable_rotFlux (s : 𝕊) (hsub : closure (domainInner D) ⊆ U) {g f : 𝔼 → ℛ}
    (hg : CliffordContDiffOn 1 g U) (hf : CliffordContDiffOn 1 f U) :
    Integrable (fun ζ => 𝔈 (g (𝔢 ζ) * rotNormal D s ζ * f (𝔢 ζ))) D.surfaceMeasure :=
  D.integrable_of_continuousOn (continuousOn_coord_mul (continuousOn_coord_mul
    (continuousOn_coord_trace hsub hg) (continuousOn_coord_spinAd s
      (continuousOn_coord_cliffordNormal D))) (continuousOn_coord_trace hsub hf))

/-- The rotated Clifford–Stokes integrand `(g∂_s)f + g(∂_s f)` of functions of class `C¹` on an
open `U` is integrable on every compact `K ⊆ U`. -/
theorem integrableOn_rotStokes_of_isCompact (s : 𝕊) {K : Set 𝔼} (hKc : IsCompact K)
    (hU : IsOpen U) (hK : K ⊆ U) {g f : 𝔼 → ℛ} (hg : CliffordContDiffOn 1 g U)
    (hf : CliffordContDiffOn 1 f U) :
    IntegrableOn (fun x => 𝔈 (rotRightDirac s g x * f x + g x * rotDirac s f x)) K := by
  refine ContinuousOn.integrableOn_compact hKc (ContinuousOn.mono ?_ hK)
  simp only [map_add]
  exact (continuousOn_coord_mul (continuousOn_coord_rotRightDirac s hU hg) hf.continuousOn).add
    (continuousOn_coord_mul hg.continuousOn (continuousOn_coord_rotDirac s hU hf))

/-- **[BDKDeSPS09, Theorem 3.1] (Clifford–Stokes)**: for `f`, `g` of class `C¹` near
`closure Γ⁺`, `∫_{∂Γ} f dσ_X g = ∫_Γ ((f∂_X)g + f(∂_X g)) dV`, `dσ_X = ν dS`. -/
theorem cStokes (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ cliffordNormal D ζ) * g (𝔢 ζ)) =
      hVol D (fun x => cRightDirac f x * g x + f x * cDirac g x) :=
  cStokes_of_real (N := cliffordNormal D) (L := smoothRightDirac) (R := smoothDirac)
    (P := fun u => CliffordContDiffOn 1 u U)
    (fun _ _ hg hf => boundaryFlux_eq_integral_inner D hU hsub hg hf)
    (fun _ _ hg hf => integrable_flux hsub hg hf) (fun _ _ hg hf => (integrableOn_stokes_of_isCompact (isCompact_closure_domainInner D) hU
      hsub hg hf).mono_set subset_closure)
    hf.re hf.im hg.re hg.im

/-- **[BDKDeSPS09, Corollary 3.1]**: `∫_{∂Γ} f dσ_{X|} g = ∫_Γ ((f∂_{X|})g + f(∂_{X|} g)) dV`,
`dσ_{X|} = ν| dS`, the rotation by `s_J` of Theorem 3.1. -/
theorem cStokesJ (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) =
      hVol D (fun x => cRightDiracJ f x * g x + f x * cDiracJ g x) :=
  cStokes_of_real (N := rotNormal D (sJSpin n)) (L := rotRightDirac (sJSpin n))
    (R := rotDirac (sJSpin n)) (P := fun u => CliffordContDiffOn 1 u U)
    (fun _ _ hg hf => rotStokes _ hU hsub hg hf)
    (fun _ _ hg hf => integrable_rotFlux _ hsub hg hf)
    (fun _ _ hg hf => (integrableOn_rotStokes_of_isCompact _ (isCompact_closure_domainInner D) hU
      hsub hg hf).mono_set subset_closure) hf.re hf.im hg.re hg.im

/-! ### Continuity and integrability of the integrands -/

theorem PartsContDiffOn.cCont {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) : CCont U F :=
  ⟨hF.re.continuousOn, hF.im.continuousOn⟩

theorem PartsContDiffOn.cCont_trace (hsub : closure (domainInner D) ⊆ U) {F : 𝔼 → 𝔸}
    (hF : PartsContDiffOn F U) : CCont D.boundary (fun ζ => F (𝔢 ζ)) := by
  have h1 := continuousOn_coord_trace hsub hF.re
  have h2 := continuousOn_coord_trace hsub hF.im
  exact ⟨h1, h2⟩

theorem cCont_cRightDirac (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (cRightDirac F) :=
  CCont.of_cplx (continuousOn_coord_smoothRightDirac hU hF.re)
    (continuousOn_coord_smoothRightDirac hU hF.im)

theorem cCont_cRightDiracJ (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (cRightDiracJ F) :=
  CCont.of_cplx (continuousOn_coord_rotRightDirac _ hU hF.re)
    (continuousOn_coord_rotRightDirac _ hU hF.im)

theorem cCont_cDirac (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (cDirac F) :=
  CCont.of_cplx (continuousOn_coord_smoothDirac hU hF.re) (continuousOn_coord_smoothDirac hU hF.im)

theorem cCont_cDiracJ (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (cDiracJ F) :=
  CCont.of_cplx (continuousOn_coord_rotDirac _ hU hF.re) (continuousOn_coord_rotDirac _ hU hF.im)

private theorem cCont_normal : CCont D.boundary (fun ζ => (1 : ℂ) ⊗ₜ[ℝ] cliffordNormal D ζ) :=
  CCont.real (continuousOn_coord_cliffordNormal D)

private theorem cCont_rotNormal : CCont D.boundary (fun ζ => (1 : ℂ) ⊗ₜ[ℝ] rotNormal D (sJSpin n) ζ) :=
  CCont.real (continuousOn_coord_spinAd _ (continuousOn_coord_cliffordNormal D))

theorem CCont.cInt_surface {F : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸}
    (hF : CCont D.boundary F) : CInt D.surfaceMeasure F :=
  ⟨D.integrable_of_continuousOn hF.1, D.integrable_of_continuousOn hF.2⟩

private theorem CCont.cInt_inner (hsub : closure (domainInner D) ⊆ U) {F : 𝔼 → 𝔸} (hF : CCont U F) :
    CInt (volume.restrict (domainInner D)) F :=
  ⟨integrableOn_domainInner_of_continuousOn hsub hF.1,
    integrableOn_domainInner_of_continuousOn hsub hF.2⟩

theorem hVolW_add {F G : 𝔼 → 𝔸} (hF : CInt (volume.restrict (domainInner D)) F)
    (hG : CInt (volume.restrict (domainInner D)) G) :
    hVolW D (fun x => F x + G x) = hVolW D F + hVolW D G := by
  rw [hVolW, hVolW, hVolW, hVol, cInt_add hF hG, smul_add]; rfl

theorem hVolW_eq_zero {F : 𝔼 → 𝔸} (h : ∀ x ∈ domainInner D, F x = 0) : hVolW D F = 0 := by
  rw [hVolW, hVol, cInt_eq_zero_of_ae ((ae_restrict_iff' (isOpen_domainInner D).measurableSet).2
    (Eventually.of_forall h)), smul_zero]

/-! ### The Clifford–Cauchy theorems -/

theorem partsContDiffOn_const (a : 𝔸) : PartsContDiffOn (fun _ => a) U :=
  ⟨contDiffOn_const (c := 𝔈 (complexifyRe a)), contDiffOn_const (c := 𝔈 (complexifyIm a))⟩

private theorem smoothRightDirac_const (a : ℛ) (x : 𝔼) : smoothRightDirac (fun _ : 𝔼 => a) x = 0 := by
  simp [smoothRightDirac, smoothPartial_const]

theorem cRightDirac_const (a : 𝔸) (x : 𝔼) : cRightDirac (fun _ => a) x = 0 := by
  rw [cRightDirac, cplx_eq_zero_iff]
  exact ⟨smoothRightDirac_const _ x, smoothRightDirac_const _ x⟩

theorem cRightDiracJ_const (a : 𝔸) (x : 𝔼) : cRightDiracJ (fun _ => a) x = 0 := by
  have h : ∀ b : ℛ, rotRightDirac (sJSpin n) (fun _ => b) x = 0 := fun b => by
    simp only [rotRightDirac, smoothRightDirac_const, map_zero]
  rw [cRightDiracJ, cplx_eq_zero_iff]
  exact ⟨h _, h _⟩

/-- **[BDKDeSPS09, Theorem 3.2] (Clifford–Cauchy)**: `∫_{∂Γ} dσ_X g = 0` for `g` of class `C¹`
near `closure Γ⁺` and `∂_X`-monogenic in `Γ⁺`. -/
theorem cCauchy (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, cDirac g x = 0) :
    hIntegral D (fun ζ => ((1 : ℂ) ⊗ₜ cliffordNormal D ζ) * g (𝔢 ζ)) = 0 := by
  have h := cStokes hU hsub (partsContDiffOn_const 1) hg
  simp only [one_mul, cRightDirac_const, zero_mul, zero_add] at h
  rw [h, hVol, cInt_eq_zero_of_ae ((ae_restrict_iff' (isOpen_domainInner D).measurableSet).2
    (Eventually.of_forall hmon))]

/-- **[BDKDeSPS09, Corollary 3.1], second statement**: `∫_{∂Γ} dσ_{X|} g = 0` for `g`
`∂_{X|}`-monogenic in `Γ⁺`. -/
theorem cCauchyJ (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, cDiracJ g x = 0) :
    hIntegral D (fun ζ => ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) = 0 := by
  have h := cStokesJ hU hsub (partsContDiffOn_const 1) hg
  simp only [one_mul, cRightDiracJ_const, zero_mul, zero_add] at h
  rw [h, hVol, cInt_eq_zero_of_ae ((ae_restrict_iff' (isOpen_domainInner D).measurableSet).2
    (Eventually.of_forall hmon))]

/-! ### The Hermitean Clifford–Stokes and Clifford–Cauchy theorems -/

/-- Both parts of `dσ_Z` are continuous on `∂Γ`. -/
theorem cCont_hermSurface : CCont D.boundary (hermSurface D) :=
  (CCont.smul _ (cCont_normal.sub (CCont.smul Complex.I cCont_rotNormal))).congr fun _ _ => rfl

/-- Both parts of `dσ_{Z†}` are continuous on `∂Γ`. -/
theorem cCont_hermSurfaceDagger : CCont D.boundary (hermSurfaceDagger D) :=
  (CCont.smul _ (cCont_normal.add (CCont.smul Complex.I cCont_rotNormal))).congr fun _ _ => rfl

private theorem cCont_hRightDiracZ (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (hRightDiracZ F) :=
  (CCont.smul _ ((cCont_cRightDirac hU hF).sub (CCont.smul Complex.I (cCont_cRightDiracJ hU hF)))).congr
    fun _ _ => rfl

private theorem cCont_hRightDiracZDagger (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (hRightDiracZDagger F) :=
  (CCont.smul _ ((cCont_cRightDirac hU hF).add (CCont.smul Complex.I (cCont_cRightDiracJ hU hF)))).congr
    fun _ _ => rfl

theorem cCont_hDiracZ (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (hDiracZ F) :=
  (CCont.smul _ ((cCont_cDirac hU hF).sub (CCont.smul Complex.I (cCont_cDiracJ hU hF)))).congr
    fun _ _ => rfl

theorem cCont_hDiracZDagger (hU : IsOpen U) {F : 𝔼 → 𝔸} (hF : PartsContDiffOn F U) :
    CCont U (hDiracZDagger F) :=
  (CCont.smul _ ((cCont_cDirac hU hF).add (CCont.smul Complex.I (cCont_cDiracJ hU hF)))).congr
    fun _ _ => rfl

private theorem cInt_flux (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U)
    (hg : PartsContDiffOn g U) {N : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → 𝔸}
    (hN : CCont D.boundary N) : CInt D.surfaceMeasure (fun ζ => f (𝔢 ζ) * N ζ * g (𝔢 ζ)) :=
  CCont.cInt_surface (((hf.cCont_trace hsub).mul hN).mul (hg.cCont_trace hsub))

/-- **[BDKDeSPS09, Theorem 3.3], first formula (Hermitean Clifford–Stokes)**:
`∫_{∂Γ} f dσ_Z g = ∫_Γ ((f∂_Z)g + f(∂_Z g)) dW(Z, Z†)`, by (3.2) and (3.4). -/
theorem hermStokes (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * hermSurface D ζ * g (𝔢 ζ)) =
      hVolW D (fun x => hRightDiracZ f x * g x + f x * hDiracZ g x) := by
  set c : ℂ := -(1 / 4 : ℂ) * hermConst n
  have e : ∀ ζ, f (𝔢 ζ) * hermSurface D ζ * g (𝔢 ζ) =
      c • (f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ cliffordNormal D ζ) * g (𝔢 ζ)) -
        (c * Complex.I) • (f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) :=
    fun ζ => by
      simp only [hermSurface, c, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, smul_sub,
        smul_smul]
  have hA := cInt_flux hsub hf hg cCont_normal
  have hB := cInt_flux hsub hf hg cCont_rotNormal
  have hA' := ((cCont_cRightDirac hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDirac hU hg))).cInt_inner hsub
  have hB' := ((cCont_cRightDiracJ hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDiracJ hU hg))).cInt_inner hsub
  have e' : ∀ x, hRightDiracZ f x * g x + f x * hDiracZ g x =
      (-(1 / 4 : ℂ)) • (cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • (cRightDiracJ f x * g x + f x * cDiracJ g x) := fun x => by
    simp only [hRightDiracZ, hDiracZ, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, smul_sub,
      smul_add, smul_smul]
    module
  have hR : hVol D (fun x => hRightDiracZ f x * g x + f x * hDiracZ g x) =
      (-(1 / 4 : ℂ)) • hVol D (fun x => cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • hVol D (fun x => cRightDiracJ f x * g x + f x * cDiracJ g x) := by
    rw [hVol, cInt_congr e', cInt_add (hA'.smul _) (hB'.smul _), cInt_smul _ hA',
      cInt_smul _ hB']
    rfl
  rw [hIntegral_eq_cInt, cInt_congr e, cInt_sub (hA.smul _) (hB.smul _), cInt_smul _ hA,
    cInt_smul _ hB, ← hIntegral_eq_cInt, ← hIntegral_eq_cInt, cStokes hU hsub hf hg,
    cStokesJ hU hsub hf hg, hVolW, hR]
  simp only [c, smul_add, smul_smul]
  module

/-- **[BDKDeSPS09, Theorem 3.3], second formula**:
`∫_{∂Γ} f (−dσ_{Z†}) g = ∫_Γ ((f∂_{Z†})g + f(∂_{Z†} g)) dW(Z, Z†)`, by (3.3) and (3.4). -/
theorem hermStokesDagger (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => f (𝔢 ζ) * -hermSurfaceDagger D ζ * g (𝔢 ζ)) =
      hVolW D (fun x => hRightDiracZDagger f x * g x + f x * hDiracZDagger g x) := by
  set c : ℂ := -(1 / 4 : ℂ) * hermConst n
  have e : ∀ ζ, f (𝔢 ζ) * -hermSurfaceDagger D ζ * g (𝔢 ζ) =
      (-c) • (f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ cliffordNormal D ζ) * g (𝔢 ζ)) +
        (-(c * Complex.I)) • (f (𝔢 ζ) * ((1 : ℂ) ⊗ₜ rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) :=
    fun ζ => by
      simp only [hermSurfaceDagger, c, neg_mul, mul_smul_comm, smul_mul_assoc, mul_add,
        add_mul, smul_add, smul_smul, neg_smul, neg_add, neg_neg]
  have hA := cInt_flux hsub hf hg cCont_normal
  have hB := cInt_flux hsub hf hg cCont_rotNormal
  have hA' := ((cCont_cRightDirac hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDirac hU hg))).cInt_inner hsub
  have hB' := ((cCont_cRightDiracJ hU hf).mul hg.cCont |>.add
    (hf.cCont.mul (cCont_cDiracJ hU hg))).cInt_inner hsub
  have e' : ∀ x, hRightDiracZDagger f x * g x + f x * hDiracZDagger g x =
      (1 / 4 : ℂ) • (cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • (cRightDiracJ f x * g x + f x * cDiracJ g x) := fun x => by
    simp only [hRightDiracZDagger, hDiracZDagger, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      smul_add, smul_smul]
    module
  have hR : hVol D (fun x => hRightDiracZDagger f x * g x + f x * hDiracZDagger g x) =
      (1 / 4 : ℂ) • hVol D (fun x => cRightDirac f x * g x + f x * cDirac g x) +
        (Complex.I / 4) • hVol D (fun x => cRightDiracJ f x * g x + f x * cDiracJ g x) := by
    rw [hVol, cInt_congr e', cInt_add (hA'.smul _) (hB'.smul _), cInt_smul _ hA',
      cInt_smul _ hB']
    rfl
  rw [hIntegral_eq_cInt, cInt_congr e, cInt_add (hA.smul _) (hB.smul _), cInt_smul _ hA,
    cInt_smul _ hB, ← hIntegral_eq_cInt, ← hIntegral_eq_cInt, cStokes hU hsub hf hg,
    cStokesJ hU hsub hf hg, hVolW, hR]
  simp only [c, smul_add, smul_smul]
  module

private theorem hRightDiracZ_const (a : 𝔸) (x : 𝔼) : hRightDiracZ (fun _ => a) x = 0 := by
  simp [hRightDiracZ, cRightDirac_const, cRightDiracJ_const]

private theorem hRightDiracZDagger_const (a : 𝔸) (x : 𝔼) : hRightDiracZDagger (fun _ => a) x = 0 := by
  simp [hRightDiracZDagger, cRightDirac_const, cRightDiracJ_const]

/-- **[BDKDeSPS09, Theorem 3.4] (Hermitean Clifford–Cauchy)**: for `g` h-monogenic in `Γ⁺`
(`∂_X g = 0 = ∂_{X|} g`) and of class `C¹` near `closure Γ⁺`, `∫_{∂Γ} dσ_Z g = 0` and
`∫_{∂Γ} dσ_{Z†} g = 0`. -/
theorem hermCauchy (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    hIntegral D (fun ζ => hermSurface D ζ * g (𝔢 ζ)) = 0 ∧
      hIntegral D (fun ζ => hermSurfaceDagger D ζ * g (𝔢 ζ)) = 0 := by
  have h1 := hermStokes hU hsub (partsContDiffOn_const 1) hg
  have h2 := hermStokesDagger hU hsub (partsContDiffOn_const 1) hg
  simp only [one_mul, hRightDiracZ_const, hRightDiracZDagger_const, zero_mul, zero_add] at h1 h2
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact hVolW_eq_zero fun x hx => by simp [hDiracZ, (hmon x hx).1, (hmon x hx).2]
  · have h3 : (fun ζ => hermSurfaceDagger D ζ * g (𝔢 ζ)) =
        fun ζ => -(-hermSurfaceDagger D ζ * g (𝔢 ζ)) :=
      funext fun ζ => by rw [neg_mul_tmul, neg_neg_tmul]
    rw [h3, hIntegral_eq_cInt, cInt_neg, ← hIntegral_eq_cInt, h2,
      hVolW_eq_zero fun x hx => by simp [hDiracZDagger, (hmon x hx).1, (hmon x hx).2], neg_zero]

/-! ## The matrix Stokes theorem -/

private theorem hVolW_congr {F G : 𝔼 → 𝔸} (h : ∀ x, F x = G x) : hVolW D F = hVolW D G := by
  rw [funext h]

private theorem cInt_add4 {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B C E : α → 𝔸}
    (hA : CInt μ A) (hB : CInt μ B) (hC : CInt μ C) (hE : CInt μ E) :
    cInt μ (fun a => (A a + B a) + (C a + E a)) = (cInt μ A + cInt μ B) + (cInt μ C + cInt μ E) := by
  rw [cInt_add (hA.add hB) (hC.add hE), cInt_add hA hB, cInt_add hC hE]

private theorem hVolW_add4 {A B C E : 𝔼 → 𝔸} (hA : CInt (volume.restrict (domainInner D)) A)
    (hB : CInt (volume.restrict (domainInner D)) B) (hC : CInt (volume.restrict (domainInner D)) C)
    (hE : CInt (volume.restrict (domainInner D)) E) :
    hVolW D (fun a => (A a + B a) + (C a + E a)) =
      (hVolW D A + hVolW D B) + (hVolW D C + hVolW D E) := by
  rw [hVolW, hVol, cInt_add4 hA hB hC hE]
  simp only [hVolW, hVol, smul_add]

private theorem cInt_hermStokes_vol (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f g : 𝔼 → 𝔸}
    (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    CInt (volume.restrict (domainInner D)) (fun x => hRightDiracZ f x * g x + f x * hDiracZ g x) :=
  (((cCont_hRightDiracZ hU hf).mul hg.cCont).add (hf.cCont.mul (cCont_hDiracZ hU hg))).cInt_inner
    hsub

private theorem cInt_hermStokesDagger_vol (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) :
    CInt (volume.restrict (domainInner D))
      (fun x => hRightDiracZDagger f x * g x + f x * hDiracZDagger g x) :=
  (((cCont_hRightDiracZDagger hU hf).mul hg.cCont).add
    (hf.cCont.mul (cCont_hDiracZDagger hU hg))).cInt_inner hsub

/-- **[BDKDeSPS09, Theorem 4.2] (matrix Stokes)**: for circulant matrices `F = [[f₁, f₂], [f₂, f₁]]`,
`G = [[g₁, g₂], [g₂, g₁]]` of `C¹` functions and `dΣ = [[dσ_Z, −dσ_{Z†}], [−dσ_{Z†}, dσ_Z]]`,
`∫_{∂Γ} F dΣ G = ∫_Γ [(F D_{(Z,Z†)})G + F(D_{(Z,Z†)}G)] dW(Z, Z†)`, on first rows, with
`F D_{(Z,Z†)} = [[f₁∂_Z + f₂∂_{Z†}, f₁∂_{Z†} + f₂∂_Z], …]`. -/
theorem matrixStokes (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {f₁ f₂ g₁ g₂ : 𝔼 → 𝔸}
    (hf₁ : PartsContDiffOn f₁ U) (hf₂ : PartsContDiffOn f₂ U) (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    (hIntegral D (fun ζ => (circMul (circMul (f₁ (𝔢 ζ), f₂ (𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).1),
      hIntegral D (fun ζ => (circMul (circMul (f₁ (𝔢 ζ), f₂ (𝔢 ζ))
        (hermSurface D ζ, -hermSurfaceDagger D ζ)) (g₁ (𝔢 ζ), g₂ (𝔢 ζ))).2)) =
    (hVolW D (fun x => (circMul (hRightDiracZ f₁ x + hRightDiracZDagger f₂ x,
        hRightDiracZDagger f₁ x + hRightDiracZ f₂ x) (g₁ x, g₂ x) +
          circMul (f₁ x, f₂ x) (hDiracZ g₁ x + hDiracZDagger g₂ x,
            hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
      hVolW D (fun x => (circMul (hRightDiracZ f₁ x + hRightDiracZDagger f₂ x,
        hRightDiracZDagger f₁ x + hRightDiracZ f₂ x) (g₁ x, g₂ x) +
          circMul (f₁ x, f₂ x) (hDiracZ g₁ x + hDiracZDagger g₂ x,
            hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) := by
  have hS := fun {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) =>
    cInt_flux hsub hf hg cCont_hermSurface
  have hT := fun {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) =>
    cInt_flux hsub hf hg cCont_hermSurfaceDagger.neg
  have VS := fun {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) =>
    cInt_hermStokes_vol hU hsub hf hg
  have VT := fun {f g : 𝔼 → 𝔸} (hf : PartsContDiffOn f U) (hg : PartsContDiffOn g U) =>
    cInt_hermStokesDagger_vol hU hsub hf hg
  rw [Prod.mk.injEq]
  constructor
  · rw [hIntegral_eq_cInt, cInt_congr (fun ζ => show _ =
      (f₁ (𝔢 ζ) * hermSurface D ζ * g₁ (𝔢 ζ) + f₂ (𝔢 ζ) * hermSurface D ζ * g₂ (𝔢 ζ)) +
        (f₂ (𝔢 ζ) * -hermSurfaceDagger D ζ * g₁ (𝔢 ζ) +
          f₁ (𝔢 ζ) * -hermSurfaceDagger D ζ * g₂ (𝔢 ζ)) by simp only [circMul, add_mul]; abel),
      cInt_add4 (hS hf₁ hg₁) (hS hf₂ hg₂) (hT hf₂ hg₁) (hT hf₁ hg₂), ← hIntegral_eq_cInt,
      ← hIntegral_eq_cInt, ← hIntegral_eq_cInt, ← hIntegral_eq_cInt, hermStokes hU hsub hf₁ hg₁,
      hermStokes hU hsub hf₂ hg₂, hermStokesDagger hU hsub hf₂ hg₁,
      hermStokesDagger hU hsub hf₁ hg₂, ← hVolW_add4 (VS hf₁ hg₁) (VS hf₂ hg₂) (VT hf₂ hg₁)
        (VT hf₁ hg₂)]
    exact hVolW_congr fun x => by simp only [circMul, Prod.fst_add, add_mul, mul_add]; abel
  · rw [hIntegral_eq_cInt, cInt_congr (fun ζ => show _ =
      (f₁ (𝔢 ζ) * hermSurface D ζ * g₂ (𝔢 ζ) + f₂ (𝔢 ζ) * hermSurface D ζ * g₁ (𝔢 ζ)) +
        (f₂ (𝔢 ζ) * -hermSurfaceDagger D ζ * g₂ (𝔢 ζ) +
          f₁ (𝔢 ζ) * -hermSurfaceDagger D ζ * g₁ (𝔢 ζ)) by simp only [circMul, add_mul]; abel),
      cInt_add4 (hS hf₁ hg₂) (hS hf₂ hg₁) (hT hf₂ hg₂) (hT hf₁ hg₁), ← hIntegral_eq_cInt,
      ← hIntegral_eq_cInt, ← hIntegral_eq_cInt, ← hIntegral_eq_cInt, hermStokes hU hsub hf₁ hg₂,
      hermStokes hU hsub hf₂ hg₁, hermStokesDagger hU hsub hf₂ hg₂,
      hermStokesDagger hU hsub hf₁ hg₁, ← hVolW_add4 (VS hf₁ hg₂) (VS hf₂ hg₁) (VT hf₂ hg₂)
        (VT hf₁ hg₁)]
    exact hVolW_congr fun x => by simp only [circMul, Prod.snd_add, add_mul, mul_add]; abel

/-! ## The Hermitean Cauchy–Pompeiu formula -/

/-! ### The Cauchy–Pompeiu formulae for `∂_X` and `∂_{X|}` on `ℂ_{2n}`-valued functions -/

private theorem realCP_inner {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (fundamentalSolution _ (x - Y) * smoothDirac f x) = 𝔈 (f Y) :=
  (cliffordCoordinates_eq_boundaryFlux_fundamentalSolution_sub D hY hU hsub hf).symm

private theorem realCP_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (fundamentalSolution _ (x - Y) * smoothDirac f x) = 0 :=
  boundaryFlux_fundamentalSolution_sub_sub_of_mem_domainOuter D hY hU hsub hf

private theorem rotCP_of {Y : 𝔼} (s : 𝕊) {f : 𝔼 → ℛ} {c : EuclideanCliffordCoordinates (n + 1 + n + 1)}
    (h : ∫ ζ, 𝔈 (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ *
        spinAd (star s) (f (𝔢 ζ))) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (fundamentalSolution _ (x - Y) *
        smoothDirac (fun y => spinAd (star s) (f y)) x) = c) :
    ∫ ζ, 𝔈 (rotFundamentalSolution s (𝔢 ζ - Y) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) =
        spinAdCoord s c := by
  rw [← h, map_sub, ← ContinuousLinearEquiv.integral_comp_comm,
    ← ContinuousLinearEquiv.integral_comp_comm]
  simp only [spinAdCoord_apply, spinAd_mul, spinAd_spinAd_star]
  rfl

private theorem rotCP_inner (s : 𝕊) {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (rotFundamentalSolution s (𝔢 ζ - Y) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = 𝔈 (f Y) := by
  have h := realCP_inner hY hU hsub (cliffordContDiffOn_spinAd (star s) hf)
  beta_reduce at h
  rw [rotCP_of s h, spinAdCoord_apply, spinAd_spinAd_star]

private theorem rotCP_outer (s : 𝕊) {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    ∫ ζ, 𝔈 (rotFundamentalSolution s (𝔢 ζ - Y) * rotNormal D s ζ * f (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (rotFundamentalSolution s (x - Y) * rotDirac s f x) = 0 := by
  have h := realCP_outer hY hU hsub (cliffordContDiffOn_spinAd (star s) hf)
  beta_reduce at h
  rw [rotCP_of s h, map_zero]

theorem one_tmul_mul_eq_cplx (a : ℛ) (x : 𝔸) :
    (1 : ℂ) ⊗ₜ[ℝ] a * x = cplx (a * complexifyRe x) (a * complexifyIm x) := by
  rw [eq_cplx x, one_tmul_eq_cplx, cplx_mul]
  simp only [zero_mul, sub_zero, add_zero, complexifyRe_cplx, complexifyIm_cplx]

/-- **The Cauchy–Pompeiu formula on `ℂ_{2n}`-valued functions**, from that of the parts: the
boundary integral minus the volume integral is `c g(Y)` (`c = 1` in `Γ⁺`, `c = 0` in `Γ⁻`). -/
theorem cCP_of {K : EuclideanSpace ℝ (Fin (n + 1 + n + 1)) → ℛ} {L : 𝔼 → ℛ}
    {P : (𝔼 → ℛ) → 𝔼 → ℛ} {g : 𝔼 → 𝔸} {a b : EuclideanCliffordCoordinates (n + 1 + n + 1)}
    (h₁ : ∫ ζ, 𝔈 (K ζ * reF g (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (L x * P (reF g) x) = a)
    (h₂ : ∫ ζ, 𝔈 (K ζ * imF g (𝔢 ζ)) ∂D.surfaceMeasure -
      ∫ x in domainInner D, 𝔈 (L x * P (imF g) x) = b) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ K ζ * g (𝔢 ζ)) -
      hVol D (fun x => (1 : ℂ) ⊗ₜ L x * cplx (P (reF g) x) (P (imF g) x)) =
        cplx ((𝔈).symm a) ((𝔈).symm b) := by
  rw [hIntegral_eq_cInt, cInt_congr fun ζ => one_tmul_mul_eq_cplx _ _, cInt_cplx, hVol,
    cInt_congr fun x => one_tmul_mul_eq_cplx _ _, cInt_cplx, cplx_sub_cplx, ← map_sub, ← map_sub]
  simp only [complexifyRe_cplx, complexifyIm_cplx]
  rw [← h₁, ← h₂]
  rfl

theorem cCP_inner {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) *
        g (𝔢 ζ)) - hVol D (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) =
      g Y := by
  have h := cCP_of (P := smoothDirac) (realCP_inner hY hU hsub hg.re)
    (realCP_inner hY hU hsub hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.trans (cplx_re_im _)

private theorem cCP_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) *
        g (𝔢 ζ)) - hVol D (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) = 0 := by
  have h := cCP_of (P := smoothDirac) (realCP_outer hY hU hsub hg.re)
    (realCP_outer hY hU hsub hg.im)
  rw [map_zero] at h
  exact h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩)

theorem cCPJ_inner {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) *
        rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) -
      hVol D (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) =
      g Y := by
  have h := cCP_of (P := rotDirac (sJSpin n)) (rotCP_inner _ hY hU hsub hg.re)
    (rotCP_inner _ hY hU hsub hg.im)
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.trans (cplx_re_im _)

private theorem cCPJ_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) *
        rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) -
      hVol D (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) = 0 := by
  have h := cCP_of (P := rotDirac (sJSpin n)) (rotCP_outer _ hY hU hsub hg.re)
    (rotCP_outer _ hY hU hsub hg.im)
  rw [map_zero] at h
  exact h.trans (cplx_eq_zero_iff.2 ⟨rfl, rfl⟩)

/-! ### Integrability of the kernels -/

theorem continuousOn_coord_fundamentalSolution_trace {Y : 𝔼} (hY : Y ∉ domainBoundary D) :
    ContinuousOn (fun ζ => 𝔈 (fundamentalSolution (n + 1 + n + 1) (𝔢 ζ - Y))) D.boundary :=
  (continuousOn_fundamentalSolution_sub Y).comp (𝔢).continuous.continuousOn fun _ hζ h =>
    hY (h ▸ (mem_domainBoundary_euclideanSpaceEquiv D).2 hζ)

theorem cInt_kernel_surface {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) *
      cliffordNormal D ζ) * g (𝔢 ζ)) :=
  CCont.cInt_surface ((CCont.real (continuousOn_coord_mul
    (continuousOn_coord_fundamentalSolution_trace hY) (continuousOn_coord_cliffordNormal D))).mul
      (hg.cCont_trace hsub))

theorem cInt_kernelJ_surface {Y : 𝔼} (hY : Y ∉ domainBoundary D)
    (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt D.surfaceMeasure (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) *
      rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) :=
  CCont.cInt_surface ((CCont.real (continuousOn_coord_mul
    (continuousOn_coord_spinAd _ (continuousOn_coord_fundamentalSolution_trace hY))
      (continuousOn_coord_spinAd _ (continuousOn_coord_cliffordNormal D)))).mul
        (hg.cCont_trace hsub))

/-- The Cauchy kernel times a function continuous on `U` is integrable on every compact `K ⊆ U`. -/
theorem integrableOn_kernel_mul_of_isCompact {K : Set 𝔼} (hKc : IsCompact K) (hK : K ⊆ U) {Y : 𝔼}
    {f : 𝔼 → ℛ} (hf : ContinuousOn (fun x => 𝔈 (f x)) U) :
    IntegrableOn (fun x => 𝔈 (fundamentalSolution (n + 1 + n + 1) (x - Y) * f x)) K :=
  integrableOn_fundamentalSolution_sub_mul (x := Y) hKc (hf.mono hK)

theorem integrableOn_kernel_mul {Y : 𝔼} (hsub : closure (domainInner D) ⊆ U) {f : 𝔼 → ℛ}
    (hf : ContinuousOn (fun x => 𝔈 (f x)) U) :
    IntegrableOn (fun x => 𝔈 (fundamentalSolution (n + 1 + n + 1) (x - Y) * f x))
      (domainInner D) :=
  (integrableOn_kernel_mul_of_isCompact (isCompact_closure_domainInner D) hsub hf).mono_set
    subset_closure

theorem cInt_cplx_of {α : Type*} [MeasurableSpace α] {μ : Measure α} {A B : α → ℛ}
    (hA : Integrable (fun a => 𝔈 (A a)) μ) (hB : Integrable (fun a => 𝔈 (B a)) μ) :
    CInt μ (fun a => cplx (A a) (B a)) := by
  simpa [CInt, reF, imF] using ⟨hA, hB⟩

/-- `∫_K E(X − Y) ∂_X g dV` exists for `g` of class `C¹` on an open `U ⊇ K`, `K` compact. -/
theorem cInt_kernel_vol_of_isCompact {K : Set 𝔼} (hKc : IsCompact K) (hU : IsOpen U) (hK : K ⊆ U)
    {Y : 𝔼} {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict K) (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) :=
  (cInt_cplx_of (integrableOn_kernel_mul_of_isCompact hKc hK (continuousOn_coord_smoothDirac hU hg.re))
    (integrableOn_kernel_mul_of_isCompact hKc hK (continuousOn_coord_smoothDirac hU hg.im))).congr
      fun x => by rw [one_tmul_mul_eq_cplx, cDirac, complexifyRe_cplx, complexifyIm_cplx]

/-- The rotated Cauchy kernel times `∂_{X|} f` is integrable on every compact `K ⊆ U` for `f` of
class `C¹` on an open `U`. -/
theorem integrableOn_kernelJ_mul_of_isCompact {K : Set 𝔼} (hKc : IsCompact K) (hU : IsOpen U)
    (hK : K ⊆ U) {Y : 𝔼} {f : 𝔼 → ℛ} (hf : CliffordContDiffOn 1 f U) :
    IntegrableOn
      (fun x => 𝔈 (rotFundamentalSolution (sJSpin n) (x - Y) * rotDirac (sJSpin n) f x)) K := by
  refine ((spinAdCoord (sJSpin n)).toContinuousLinearMap.integrable_comp
    (integrableOn_kernel_mul_of_isCompact (Y := Y) hKc hK (continuousOn_coord_smoothDirac hU
      (cliffordContDiffOn_spinAd (star (sJSpin n)) hf)))).congr (Eventually.of_forall fun x => ?_)
  simp only [ContinuousLinearEquiv.coe_coe, spinAdCoord_apply, spinAd_mul]
  rfl

/-- `∫_K E|(X − Y) ∂_{X|} g dV` exists for `g` of class `C¹` on an open `U ⊇ K`, `K` compact. -/
theorem cInt_kernelJ_vol_of_isCompact {K : Set 𝔼} (hKc : IsCompact K) (hU : IsOpen U) (hK : K ⊆ U)
    {Y : 𝔼} {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict K)
      (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) :=
  (cInt_cplx_of (integrableOn_kernelJ_mul_of_isCompact hKc hU hK hg.re)
    (integrableOn_kernelJ_mul_of_isCompact hKc hU hK hg.im)).congr fun x => by
      rw [one_tmul_mul_eq_cplx, cDiracJ, complexifyRe_cplx, complexifyIm_cplx]

private theorem cInt_kernel_vol {Y : 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict (domainInner D))
      (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) :=
  (cInt_kernel_vol_of_isCompact (isCompact_closure_domainInner D) hU hsub hg).mono_set
    subset_closure

private theorem cInt_kernelJ_vol {Y : 𝔼} (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U)
    {g : 𝔼 → 𝔸} (hg : PartsContDiffOn g U) :
    CInt (volume.restrict (domainInner D))
      (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) :=
  (cInt_kernelJ_vol_of_isCompact (isCompact_closure_domainInner D) hU hsub hg).mono_set
    subset_closure

/-! ### The kernel identities -/

/-- The boundary integrand of the Hermitean Cauchy integral through `E ν` and `E| ν|`
([BDKDeS08, (4.4)], `hermKernel_entry`). -/
theorem matrixIntegrand_eq' (Y : 𝔼) (ζ : EuclideanSpace ℝ (Fin (n + 1 + n + 1))) (a b : 𝔸) :
    circMul (circMul (hermKernel (𝔢 ζ - Y), hermKernelDagger (𝔢 ζ - Y))
      (hermSurface D ζ, -hermSurfaceDagger D ζ)) (a, b) =
      ((hermConst n / 2) • (((1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) * a -
          (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) * b) +
        ((1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) * a +
          (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) * b)),
       (hermConst n / 2) • (-((1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) * a -
          (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) * b) +
        ((1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) * a +
          (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) * rotNormal D (sJSpin n) ζ) * b))) := by
  rw [hermKernel, hermKernelDagger, hermSurface, hermSurfaceDagger, hermKernel_entry]
  have hc : (-2 * (-(1 / 4 : ℂ) * hermConst n)) = hermConst n / 2 := by ring
  rw [hc, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_sub, mul_add]

/-- **The volume integrand**: in any complex algebra, with `𝓔 = −(e + ij)`, `𝓔† = e − ij` and the
first row `(∂_Z g₁ + ∂_{Z†} g₂, ∂_{Z†} g₁ + ∂_Z g₂)` of `D_{(Z,Z†)} G`, `∂_Z = −¼(∂_X − i∂_{X|})`,
`∂_{Z†} = ¼(∂_X + i∂_{X|})`, the first row of `𝓔 D_{(Z,Z†)} G` is
`½(e∂_X(g₁ − g₂) + j∂_{X|}(g₁ + g₂), −e∂_X(g₁ − g₂) + j∂_{X|}(g₁ + g₂))`. -/
theorem hermKernel_vol_entry {R : Type*} [Ring R] [Algebra ℂ R] (e j D₁ J₁ D₂ J₂ : R) :
    circMul (-(e + Complex.I • j), e - Complex.I • j)
      ((-(1 / 4 : ℂ)) • (D₁ - Complex.I • J₁) + (1 / 4 : ℂ) • (D₂ + Complex.I • J₂),
        (1 / 4 : ℂ) • (D₁ + Complex.I • J₁) + (-(1 / 4 : ℂ)) • (D₂ - Complex.I • J₂)) =
      ((1 / 2 : ℂ) • ((e * D₁ - e * D₂) + (j * J₁ + j * J₂)),
        (1 / 2 : ℂ) • (-(e * D₁ - e * D₂) + (j * J₁ + j * J₂))) := by
  simp only [circMul, Prod.mk.injEq, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc,
    mul_smul_comm, neg_mul, smul_add, smul_sub, smul_neg, smul_smul, neg_add, neg_sub]
  constructor <;> match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem hermVolIntegrand_eq (Y : 𝔼) (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) :
    circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
      (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x) =
      ((1 / 2 : ℂ) • (((1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g₁ x -
          (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g₂ x) +
        ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g₁ x +
          (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g₂ x)),
       (1 / 2 : ℂ) • (-((1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g₁ x -
          (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g₂ x) +
        ((1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g₁ x +
          (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g₂ x))) := by
  rw [hermKernel, hermKernelDagger, hDiracZ, hDiracZ, hDiracZDagger, hDiracZDagger,
    hermKernel_vol_entry]

/-! ### Theorem 4.3 -/

private theorem hermCauchyPompeiu_core {Y : 𝔼} (hY : Y ∉ domainBoundary D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) {c : ℂ}
    (hc : ∀ {g : 𝔼 → 𝔸}, PartsContDiffOn g U →
      hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (fundamentalSolution _ (𝔢 ζ - Y) * cliffordNormal D ζ) *
        g (𝔢 ζ)) - hVol D (fun x => (1 : ℂ) ⊗ₜ fundamentalSolution _ (x - Y) * cDirac g x) =
          c • g Y ∧
      hIntegral D (fun ζ => (1 : ℂ) ⊗ₜ (rotFundamentalSolution (sJSpin n) (𝔢 ζ - Y) *
        rotNormal D (sJSpin n) ζ) * g (𝔢 ζ)) -
          hVol D (fun x => (1 : ℂ) ⊗ₜ rotFundamentalSolution (sJSpin n) (x - Y) * cDiracJ g x) =
            c • g Y) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • c • g₁ Y, hermConst n • c • g₂ Y) := by
  obtain ⟨h₁, h₃⟩ := hc hg₁
  obtain ⟨h₂, h₄⟩ := hc hg₂
  have sA₁ := cInt_kernel_surface hY hsub hg₁
  have sA₂ := cInt_kernel_surface hY hsub hg₂
  have sB₁ := cInt_kernelJ_surface hY hsub hg₁
  have sB₂ := cInt_kernelJ_surface hY hsub hg₂
  have vA₁ := cInt_kernel_vol (Y := Y) hU hsub hg₁
  have vA₂ := cInt_kernel_vol (Y := Y) hU hsub hg₂
  have vB₁ := cInt_kernelJ_vol (Y := Y) hU hsub hg₁
  have vB₂ := cInt_kernelJ_vol (Y := Y) hU hsub hg₂
  simp only [matrixCauchy, matrixIntegrand_eq', hermVolIntegrand_eq, Prod.mk_sub_mk,
    Prod.mk.injEq]
  simp only [hVolW, hVol, hIntegral_eq_cInt] at h₁ h₂ h₃ h₄ ⊢
  rw [cInt_smul _ ((sA₁.sub sA₂).add (sB₁.add sB₂)), cInt_add (sA₁.sub sA₂) (sB₁.add sB₂),
    cInt_sub sA₁ sA₂, cInt_add sB₁ sB₂, cInt_smul _ ((sA₁.sub sA₂).neg.add (sB₁.add sB₂)),
    cInt_add (sA₁.sub sA₂).neg (sB₁.add sB₂), cInt_neg, cInt_sub sA₁ sA₂, cInt_add sB₁ sB₂,
    cInt_smul _ ((vA₁.sub vA₂).add (vB₁.add vB₂)), cInt_add (vA₁.sub vA₂) (vB₁.add vB₂),
    cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂, cInt_smul _ ((vA₁.sub vA₂).neg.add (vB₁.add vB₂)),
    cInt_add (vA₁.sub vA₂).neg (vB₁.add vB₂), cInt_neg, cInt_sub vA₁ vA₂, cInt_add vB₁ vB₂]
  constructor
  · linear_combination (norm := module) (hermConst n / 2) • h₁ - (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄
  · linear_combination (norm := module) -(hermConst n / 2) • h₁ + (hermConst n / 2) • h₂ +
      (hermConst n / 2) • h₃ + (hermConst n / 2) • h₄

/-- **[BDKDeSPS09, Theorem 4.3] (Hermitean Cauchy–Pompeiu formula), `Y ∈ Γ⁺`**: for `g₁`, `g₂` of
class `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂(X) − ∫_Γ 𝓔(Z − V)[D_{(Z,Z†)} G₁₂(X)] dW(Z, Z†) =
(−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)`, on first rows. -/
theorem hermCauchyPompeiu_inner {Y : 𝔼} (hY : Y ∈ domainInner D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) =
      (hermConst n • g₁ Y, hermConst n • g₂ Y) := by
  have h := hermCauchyPompeiu_core (notMem_domainBoundary_of_mem_domainInner D hY) hU hsub hg₁ hg₂
    (c := 1) fun hg => by
      exact ⟨(cCP_inner hY hU hsub hg).trans (one_smul ℂ _).symm,
        (cCPJ_inner hY hU hsub hg).trans (one_smul ℂ _).symm⟩
  simpa only [one_smul] using h

/-- **[BDKDeSPS09, Theorem 4.3], `Y ∈ Γ⁻`**: the same difference is `O`. -/
theorem hermCauchyPompeiu_outer {Y : 𝔼} (hY : Y ∈ domainOuter D) (hU : IsOpen U)
    (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸} (hg₁ : PartsContDiffOn g₁ U)
    (hg₂ : PartsContDiffOn g₂ U) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y -
      (hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).1),
        hVolW D (fun x => (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
          (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x)).2)) = 0 := by
  have h := hermCauchyPompeiu_core (notMem_domainBoundary_of_mem_domainOuter D hY) hU hsub hg₁ hg₂
    (c := 0) fun hg => by
      exact ⟨(cCP_outer hY hU hsub hg).trans (zero_smul ℂ _).symm,
        (cCPJ_outer hY hU hsub hg).trans (zero_smul ℂ _).symm⟩
  simpa only [zero_smul, smul_zero, Prod.mk_zero_zero] using h

/-! ### Theorems 4.4 and 4.5 -/

private theorem hermVolIntegrand_eq_zero {g₁ g₂ : 𝔼 → 𝔸} {x Y : 𝔼} (h : IsHMonogenicAt g₁ g₂ x) :
    circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
      (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x) = 0 := by
  rw [h.1, h.2]; simp [circMul]

open Classical in
/-- **[BDKDeSPS09, Theorem 4.4] (Hermitean Cauchy integral formula I)**: for `G₁₂` H-monogenic in
`Γ⁺` and of class `C¹` near `closure Γ⁺`, `∫_{∂Γ} 𝓔(Z − V) dΣ G₁₂ = (−1)^{n(n+1)/2}(2i)ⁿ G₁₂(Y)` in
`Γ⁺` and `O` in `Γ⁻`; here from Theorem 4.3, the volume term vanishing. -/
theorem matrixCauchy_eq_of_isHMonogenicAt {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g₁ g₂ : 𝔼 → 𝔸}
    (hg₁ : PartsContDiffOn g₁ U) (hg₂ : PartsContDiffOn g₂ U)
    (hmon : ∀ x ∈ domainInner D, IsHMonogenicAt g₁ g₂ x) :
    matrixCauchy D (fun ζ => g₁ (𝔢 ζ)) (fun ζ => g₂ (𝔢 ζ)) Y =
      if Y ∈ domainInner D then (hermConst n • g₁ Y, hermConst n • g₂ Y) else 0 := by
  have h0 : ∀ i : Fin 2, hVolW D (fun x => (fun p : 𝔸 × 𝔸 => if i = 0 then p.1 else p.2)
      (circMul (hermKernel (x - Y), hermKernelDagger (x - Y))
        (hDiracZ g₁ x + hDiracZDagger g₂ x, hDiracZDagger g₁ x + hDiracZ g₂ x))) = 0 := fun i =>
    hVolW_eq_zero fun x hx => by rw [hermVolIntegrand_eq_zero (hmon x hx)]; split_ifs <;> rfl
  have e1 := h0 0
  have e2 := h0 1
  simp only [Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one] at e1 e2
  split_ifs with hYi
  · have h := hermCauchyPompeiu_inner hYi hU hsub hg₁ hg₂
    rwa [e1, e2, Prod.mk_zero_zero, sub_zero] at h
  · have h := hermCauchyPompeiu_outer (hY.resolve_left hYi) hU hsub hg₁ hg₂
    rwa [e1, e2, Prod.mk_zero_zero, sub_zero] at h

theorem cDirac_zero (x : 𝔼) : cDirac (0 : 𝔼 → 𝔸) x = 0 := by
  rw [cDirac, cplx_eq_zero_iff]
  exact ⟨congrFun (smoothDirac_const (0 : ℛ)) x, congrFun (smoothDirac_const (0 : ℛ)) x⟩

theorem cDiracJ_zero (x : 𝔼) : cDiracJ (0 : 𝔼 → 𝔸) x = 0 := by
  have h : rotDirac (sJSpin n) (fun _ => (0 : ℛ)) x = 0 := by
    simp only [rotDirac, map_zero, smoothDirac_const, Pi.zero_apply]
  rw [cDiracJ, cplx_eq_zero_iff]
  exact ⟨h, h⟩

open Classical in
/-- **[BDKDeSPS09, Theorem 4.5, (4.11)] (Hermitean Cauchy integral formula II)**: for `g`
h-monogenic in `Γ⁺` (`∂_X g = 0 = ∂_{X|} g`) and of class `C¹` near `closure Γ⁺`,
`∫_{∂Γ} 𝓔(Z − V) dΣ G₀ = (−1)^{n(n+1)/2}(2i)ⁿ G₀(Y)` in `Γ⁺`, `O` in `Γ⁻`, `G₀ = diag(g, g)`. -/
theorem matrixCauchy_eq_of_hMonogenic {Y : 𝔼} (hY : Y ∈ domainInner D ∨ Y ∈ domainOuter D)
    (hU : IsOpen U) (hsub : closure (domainInner D) ⊆ U) {g : 𝔼 → 𝔸}
    (hg : PartsContDiffOn g U) (hmon : ∀ x ∈ domainInner D, cDirac g x = 0 ∧ cDiracJ g x = 0) :
    matrixCauchy D (fun ζ => g (𝔢 ζ)) (fun _ => 0) Y =
      if Y ∈ domainInner D then (hermConst n • g Y, 0) else 0 := by
  have h := matrixCauchy_eq_of_isHMonogenicAt (g₂ := 0) hY hU hsub hg (partsContDiffOn_const 0)
    fun x hx => by
      simp only [IsHMonogenicAt, hDiracZ, hDiracZDagger, cDirac_zero, cDiracJ_zero,
        (hmon x hx).1, (hmon x hx).2, smul_zero, sub_zero, add_zero, and_self]
  simpa only [Pi.zero_apply, smul_zero] using h

end CliffordAnalysis
