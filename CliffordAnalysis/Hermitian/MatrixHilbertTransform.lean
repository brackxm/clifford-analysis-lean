/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceRotated
public import CliffordAnalysis.Hardy.HypersurfaceHarmonicHardy
public import CliffordAnalysis.Hermitian.ComplexStructureSpin
public import CliffordAnalysis.FunctionTheory.SphericalConjugatePotential
public import ClassicalAnalysis.Algebra.Complexification
public import CliffordAnalysis.Hardy.SzegoDiagonals.Geometry.ShapeBridge

/-!
# The matrix Hilbert transform of Hermitean Clifford analysis

[BDKDeS08, §§4–5]. On a smooth domain `Γ⁺` of `ℝ^{2n}` (`D : SmoothDomain (n + 1 + n + 1)`, the
paper's `n` being `n + 1 ≥ 1`):

* **the twisted objects** are the rotations by the spin element `s_J` of the complex structure
  (`sJSpin`): `s_J a s̄_J = 𝒥[a]` (`spinAd_sJSpin`), so the rotated Dirac operator, fundamental
  solution, normal, Cauchy integral and Hilbert transform of `Hardy/HypersurfaceRotated.lean` are
  `∂_{X|}`, `E|`, `ν|`, `C|`, `H|`;
* **`ℂ_{2n}`-valued functions** `g = Re g + i Im g` (`cplx`, through `complexifyRe`, `complexifyIm`);
  `∂_X`, `∂_{X|}` act on both parts (`cDirac`, `cDiracJ`), and `∂_Z = −¼(∂_X − i∂_{X|})`,
  `∂_{Z†} = ¼(∂_X + i∂_{X|})` (`hDiracZ`, `hDiracZDagger`);
* **H-monogenicity** of a circulant matrix function `[[g₁, g₂], [g₂, g₁]]` (`IsHMonogenicAt`), the
  system `∂_Z g₁ + ∂_{Z†} g₂ = 0 = ∂_{Z†} g₁ + ∂_Z g₂`, is the pair of equations
  `∂_X[g₁ − g₂] = 0`, `∂_{X|}[g₁ + g₂] = 0` (`isHMonogenicAt_iff`);
* **`L²(∂Γ; ℂ_{2n})`** as pairs `(Re g, Im g)` (`HermL2`), with complex multiples (`hsmul`) and the
  `ℂ_{2n}`-valued inner product `⟨f, g⟩ = ∫ f† g dS` (`hermL2Inner`); the circulant matrices
  (`HermMatL2`) with the `(ℂ_{2n})^{2×2}`-valued inner product (`matInner`), which is an inner
  product (`matInner_add_smul_right`, `eq_zero_of_forall_matInner_eq_zero`, `matInner_comm`);
* **the Hermitean Hilbert transform** `𝐇 = ½[[H + H|, −H + H|], [−H + H|, H + H|]]` with the
  matrical normal `𝐕` (`matrixHilbertData`): bounded and complex-linear, `𝐇² = 𝐈`, `𝐕² = −𝐈`,
  `𝐇* = 𝐕𝐇𝐕` for the real and for the matrix inner product (`matInner_matrixHilbert_left`);
  the Hardy space `H²(∂Γ)` (the closure of the boundary values of the H-monogenic matrix functions
  of `H²(Γ⁺)`, `matrixHardyBoundary`) is `{𝐇G = G}` (`mem_matrixHardyBoundary_iff`), and
  `L²(∂Γ) = H²(∂Γ) ⊕⊥ 𝐕H²(∂Γ)` (`isCompl_matrixHardyBoundary`, `isOrtho_matrixHardyBoundary`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis
open scoped TensorProduct RealInnerProductSpace

namespace CliffordAnalysis

variable {n : ℕ}

local notation "ℛ" => EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝔼" => EuclideanPoint (n + 1 + n + 1)

/-! ## The twisted objects -/

variable (n) in
/-- **The spin element `s_J` of the complex structure** as an element of `Spin(2n)`. -/
def sJSpin : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)) :=
  ⟨sJ (n + 1), sJ_mem_spinGroup (n := n + 1)⟩

/-- **`s_J a s̄_J = 𝒥[a]`**: the rotation by `s_J` is the complex structure. -/
theorem spinAd_sJSpin (a : ℛ) : spinAd (sJSpin n) a = cliffordJ (n + 1) a :=
  (cliffordJ_eq_conj (n := n + 1) a).symm

/-! ## `ℂ_{2n}`-valued functions -/

/-- `g = a + i b`. -/
def cplx (a b : ℛ) : 𝔸 := (1 : ℂ) ⊗ₜ a + Complex.I • ((1 : ℂ) ⊗ₜ b)

@[simp] theorem complexifyRe_cplx (a b : ℛ) : complexifyRe (cplx a b) = a := by
  simp [cplx, complexifyRe_tmul]

@[simp] theorem complexifyIm_cplx (a b : ℛ) : complexifyIm (cplx a b) = b := by
  simp [cplx, complexifyIm_tmul]

theorem cplx_re_im (x : 𝔸) : cplx (complexifyRe x) (complexifyIm x) = x :=
  one_tmul_add_I_smul_complexify x

theorem cplx_eq_zero_iff {a b : ℛ} : cplx a b = 0 ↔ a = 0 ∧ b = 0 :=
  ⟨fun h => ⟨by simpa using congrArg complexifyRe h, by simpa using congrArg complexifyIm h⟩,
    fun ⟨ha, hb⟩ => by simp [cplx, ha, hb]⟩

/-- The real part of a `ℂ_{2n}`-valued function. -/
def reF {α : Type*} (F : α → 𝔸) : α → ℛ := fun x => complexifyRe (F x)

/-- The imaginary part of a `ℂ_{2n}`-valued function. -/
def imF {α : Type*} (F : α → 𝔸) : α → ℛ := fun x => complexifyIm (F x)

/-- **`∂_X` on `ℂ_{2n}`-valued functions**, on the real and imaginary parts. -/
def cDirac (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := cplx (smoothDirac (reF F) x) (smoothDirac (imF F) x)

/-- **`∂_{X|}` on `ℂ_{2n}`-valued functions**: the Dirac operator rotated by `s_J`. -/
def cDiracJ (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 :=
  cplx (rotDirac (sJSpin n) (reF F) x) (rotDirac (sJSpin n) (imF F) x)

theorem reF_cDirac (F : 𝔼 → 𝔸) : reF (cDirac F) = smoothDirac (reF F) :=
  funext fun x => by simp [reF, cDirac]

theorem imF_cDirac (F : 𝔼 → 𝔸) : imF (cDirac F) = smoothDirac (imF F) :=
  funext fun x => by simp [imF, cDirac]

theorem reF_cDiracJ (F : 𝔼 → 𝔸) : reF (cDiracJ F) = rotDirac (sJSpin n) (reF F) :=
  funext fun x => by simp [reF, cDiracJ]

theorem imF_cDiracJ (F : 𝔼 → 𝔸) : imF (cDiracJ F) = rotDirac (sJSpin n) (imF F) :=
  funext fun x => by simp [imF, cDiracJ]

/-- **`∂_Z = −¼(∂_X − i ∂_{X|})`**. -/
def hDiracZ (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := (-(1 / 4 : ℂ)) • (cDirac F x - Complex.I • cDiracJ F x)

/-- **`∂_{Z†} = ¼(∂_X + i ∂_{X|})`**. -/
def hDiracZDagger (F : 𝔼 → 𝔸) (x : 𝔼) : 𝔸 := (1 / 4 : ℂ) • (cDirac F x + Complex.I • cDiracJ F x)

/-- **H-monogenicity at a point** [BDKDeS08, Definition 4.1]: `D_{(Z,Z†)} G = O` for the circulant
matrix `[[g₁, g₂], [g₂, g₁]]`, i.e. `∂_Z g₁ + ∂_{Z†} g₂ = 0` and `∂_{Z†} g₁ + ∂_Z g₂ = 0`. -/
def IsHMonogenicAt (g₁ g₂ : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  hDiracZ g₁ x + hDiracZDagger g₂ x = 0 ∧ hDiracZDagger g₁ x + hDiracZ g₂ x = 0

/-- The parts of a `ℂ_{2n}`-valued function are differentiable at `x`. -/
def PartsDifferentiableAt (F : 𝔼 → 𝔸) (x : 𝔼) : Prop :=
  DifferentiableAt ℝ (cliffordCoordinates (reF F)) x ∧
    DifferentiableAt ℝ (cliffordCoordinates (imF F)) x

theorem cliffordCoordinates_spinAd (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    (f : 𝔼 → ℛ) :
    cliffordCoordinates (fun y => spinAd s (f y)) = fun y => spinAdCoord s (cliffordCoordinates f y) :=
  funext fun y => by rw [cliffordCoordinates_apply, cliffordCoordinates_apply, spinAdCoord_apply]

private theorem rotDirac_add_apply (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    {u v : 𝔼 → ℛ} {x : 𝔼} (hu : DifferentiableAt ℝ (cliffordCoordinates u) x)
    (hv : DifferentiableAt ℝ (cliffordCoordinates v) x) :
    rotDirac s (fun y => u y + v y) x = rotDirac s u x + rotDirac s v x := by
  have hu' : DifferentiableAt ℝ (cliffordCoordinates fun y => spinAd (star s) (u y)) x := by
    rw [cliffordCoordinates_spinAd]; exact (spinAdCoord (star s)).differentiableAt.comp x hu
  have hv' : DifferentiableAt ℝ (cliffordCoordinates fun y => spinAd (star s) (v y)) x := by
    rw [cliffordCoordinates_spinAd]; exact (spinAdCoord (star s)).differentiableAt.comp x hv
  simp only [rotDirac, map_add]
  rw [smoothDirac_add_apply hu' hv', map_add]

theorem reF_add (F G : 𝔼 → 𝔸) : reF (F + G) = fun y => reF F y + reF G y := by
  funext y; simp [reF]

theorem imF_add (F G : 𝔼 → 𝔸) : imF (F + G) = fun y => imF F y + imF G y := by
  funext y; simp [imF]

theorem reF_sub (F G : 𝔼 → 𝔸) : reF (F - G) = fun y => reF F y - reF G y := by
  funext y; simp [reF]

theorem imF_sub (F G : 𝔼 → 𝔸) : imF (F - G) = fun y => imF F y - imF G y := by
  funext y; simp [imF]

private theorem cDirac_sub_apply {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) : cDirac (F - G) x = cDirac F x - cDirac G x := by
  rw [cDirac, reF_sub, imF_sub, smoothDirac_sub_apply hF.1 hG.1, smoothDirac_sub_apply hF.2 hG.2]
  refine complexify_ext ?_ ?_ <;> simp [cDirac]

private theorem cDiracJ_add_apply {F G : 𝔼 → 𝔸} {x : 𝔼} (hF : PartsDifferentiableAt F x)
    (hG : PartsDifferentiableAt G x) : cDiracJ (F + G) x = cDiracJ F x + cDiracJ G x := by
  rw [cDiracJ, reF_add, imF_add, rotDirac_add_apply _ hF.1 hG.1, rotDirac_add_apply _ hF.2 hG.2]
  refine complexify_ext ?_ ?_ <;> simp [cDiracJ]

/-- **H-monogenicity is `∂_X[g₁ − g₂] = 0` and `∂_{X|}[g₁ + g₂] = 0`** [BDKDeS08, §4, p. 11]. -/
theorem isHMonogenicAt_iff {g₁ g₂ : 𝔼 → 𝔸} {x : 𝔼} (h₁ : PartsDifferentiableAt g₁ x)
    (h₂ : PartsDifferentiableAt g₂ x) :
    IsHMonogenicAt g₁ g₂ x ↔ cDirac (g₁ - g₂) x = 0 ∧ cDiracJ (g₁ + g₂) x = 0 := by
  rw [cDirac_sub_apply h₁ h₂, cDiracJ_add_apply h₁ h₂, IsHMonogenicAt]
  set a := cDirac g₁ x
  set b := cDirac g₂ x
  set p := cDiracJ g₁ x
  set q := cDiracJ g₂ x
  have e1 : hDiracZ g₁ x + hDiracZDagger g₂ x =
      (-(1 / 4 : ℂ)) • (a - b) + (Complex.I / 4) • (p + q) := by
    simp only [hDiracZ, hDiracZDagger, a, b, p, q]; module
  have e2 : hDiracZDagger g₁ x + hDiracZ g₂ x = (1 / 4 : ℂ) • (a - b) + (Complex.I / 4) • (p + q) := by
    simp only [hDiracZ, hDiracZDagger, a, b, p, q]; module
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    have hd : (1 / 2 : ℂ) • (a - b) = 0 := by
      rw [show (1 / 2 : ℂ) • (a - b) = ((1 / 4 : ℂ) • (a - b) + (Complex.I / 4) • (p + q)) -
        ((-(1 / 4 : ℂ)) • (a - b) + (Complex.I / 4) • (p + q)) by module, h1, h2, sub_zero]
    have hs : (Complex.I / 2) • (p + q) = 0 := by
      rw [show (Complex.I / 2) • (p + q) = ((1 / 4 : ℂ) • (a - b) + (Complex.I / 4) • (p + q)) +
        ((-(1 / 4 : ℂ)) • (a - b) + (Complex.I / 4) • (p + q)) by module, h1, h2, add_zero]
    exact ⟨(smul_eq_zero.1 hd).resolve_left (by norm_num),
      (smul_eq_zero.1 hs).resolve_left (by simp [Complex.I_ne_zero])⟩
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

/-! ## `L²(∂Γ; ℂ_{2n})` and the circulant matrices -/

section L2

variable (D : SmoothDomain (n + 1 + n + 1))

/-- **`L²(∂Γ; ℂ_{2n})`**, as pairs `(Re g, Im g)` of `L²(∂Γ; ℝ_{0,2n})`. -/
abbrev HermL2 := WithLp 2 (HypersurfaceL2 D × HypersurfaceL2 D)

/-- **The circulant matrices `[[g₁, g₂], [g₂, g₁]]` over `L²(∂Γ; ℂ_{2n})`**, by their first row. -/
abbrev HermMatL2 := WithLp 2 (HermL2 D × HermL2 D)

variable {D}

/-- **Complex multiples** in `L²(∂Γ; ℂ_{2n})`: `(c (a + i b)) = (Re c a − Im c b) + i(Im c a + Re c b)`. -/
def hsmul (c : ℂ) (f : HermL2 D) : HermL2 D :=
  WithLp.toLp 2 (c.re • (pairOf f).1 - c.im • (pairOf f).2, c.im • (pairOf f).1 + c.re • (pairOf f).2)

/-- Complex multiples of circulant matrices, entrywise. -/
def msmul (c : ℂ) (G : HermMatL2 D) : HermMatL2 D :=
  WithLp.toLp 2 (hsmul c (pairOf G).1, hsmul c (pairOf G).2)

/-- **The `ℂ_{2n}`-valued inner product** `⟨f, g⟩ = ∫_{∂Γ} f† g dS` of `L²(∂Γ; ℂ_{2n})`: for
`f = a + i b`, `g = c + i d`, `⟨a, c⟩ + ⟨b, d⟩ + i(⟨a, d⟩ − ⟨b, c⟩)` with the Clifford inner
product `⟨a, c⟩ = ∫ ā c dS`. -/
def hermL2Inner (f g : HermL2 D) : 𝔸 :=
  cplx (cliffordInnerL2 D (pairOf f).1 (pairOf g).1 + cliffordInnerL2 D (pairOf f).2 (pairOf g).2)
    (cliffordInnerL2 D (pairOf f).1 (pairOf g).2 - cliffordInnerL2 D (pairOf f).2 (pairOf g).1)

theorem cliffordInnerL2_smul_left (c : ℝ) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (c • f) g = c • cliffordInnerL2 D f g := by
  rw [cliffordInnerL2_comm, SzegoDiagonals.ExistingShapeBridge.cliffordInnerL2_smul_right, map_smul, ← cliffordInnerL2_comm]

private theorem cliffordInnerL2_sub_right (f g h : HypersurfaceL2 D) :
    cliffordInnerL2 D f (g - h) = cliffordInnerL2 D f g - cliffordInnerL2 D f h := by
  rw [sub_eq_add_neg, cliffordInnerL2_add_right, cliffordInnerL2_neg_right, ← sub_eq_add_neg]

private theorem cliffordInnerL2_sub_left (f g h : HypersurfaceL2 D) :
    cliffordInnerL2 D (f - g) h = cliffordInnerL2 D f h - cliffordInnerL2 D g h := by
  rw [sub_eq_add_neg, cliffordInnerL2_add_left, cliffordInnerL2_neg_left, ← sub_eq_add_neg]

variable (D) in
/-- `⟨·, ·⟩` as a real-bilinear map. -/
def hermL2Innerₗ : HermL2 D →ₗ[ℝ] HermL2 D →ₗ[ℝ] 𝔸 :=
  LinearMap.mk₂ ℝ hermL2Inner
    (fun f f' g => complexify_ext (by simp [hermL2Inner, cliffordInnerL2_add_left]; abel)
      (by simp [hermL2Inner, cliffordInnerL2_add_left]; abel))
    (fun c f g => complexify_ext (by simp [hermL2Inner, cliffordInnerL2_smul_left, smul_add])
      (by simp [hermL2Inner, cliffordInnerL2_smul_left, smul_sub]))
    (fun f g g' => complexify_ext (by simp [hermL2Inner, cliffordInnerL2_add_right]; abel)
      (by simp [hermL2Inner, cliffordInnerL2_add_right]; abel))
    (fun c f g => complexify_ext (by simp [hermL2Inner, SzegoDiagonals.ExistingShapeBridge.cliffordInnerL2_smul_right, smul_add])
      (by simp [hermL2Inner, SzegoDiagonals.ExistingShapeBridge.cliffordInnerL2_smul_right, smul_sub]))

private theorem hermL2Innerₗ_apply (f g : HermL2 D) : hermL2Innerₗ D f g = hermL2Inner f g := rfl

/-- **The `(ℂ_{2n})^{2×2}`-valued inner product** of circulant matrices, by its first row:
`(⟨f₁, g₁⟩ + ⟨f₂, g₂⟩, ⟨f₁, g₂⟩ + ⟨f₂, g₁⟩)`. -/
def matInner (F G : HermMatL2 D) : 𝔸 × 𝔸 := circPair (hermL2Innerₗ D) (pairOf F) (pairOf G)

/-- `⟨f, c g⟩ = c ⟨f, g⟩`. -/
private theorem hermL2Inner_hsmul_right (c : ℂ) (f g : HermL2 D) :
    hermL2Inner f (hsmul c g) = c • hermL2Inner f g := by
  refine complexify_ext ?_ ?_ <;>
    simp [hermL2Inner, hsmul, complexifyRe_smul, complexifyIm_smul, cliffordInnerL2_sub_right,
      cliffordInnerL2_add_right, SzegoDiagonals.ExistingShapeBridge.cliffordInnerL2_smul_right] <;> module

/-- **[BDKDeS08, Lemma 5.1 (i)]**: `⟨F, λG + K⟩ = λ⟨F, G⟩ + ⟨F, K⟩`. -/
theorem matInner_add_smul_right (c : ℂ) (F G K : HermMatL2 D) :
    matInner F (msmul c G + K) = c • matInner F G + matInner F K := by
  simp only [matInner, circPair, msmul, WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add,
    hermL2Innerₗ_apply, hermL2Inner_hsmul_right, Prod.smul_mk, smul_add,
    Prod.mk_add_mk]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> abel

/-- The real part of `⟨f, f⟩` has the scalar part `‖f‖²`. -/
private theorem cliffordScalarCoord_complexifyRe_hermL2Inner (f g : HermL2 D) :
    cliffordScalarCoord _ (complexifyRe (hermL2Inner f g)) = ⟪f, g⟫ := by
  rw [hermL2Inner, complexifyRe_cplx, map_add, cliffordScalarCoord_cliffordInnerL2,
    cliffordScalarCoord_cliffordInnerL2, WithLp.prod_inner_apply]

/-- **[BDKDeS08, Lemma 5.1 (ii)]**: if `⟨F, G⟩ = O` for all `F`, then `G = O`. -/
theorem eq_zero_of_forall_matInner_eq_zero {G : HermMatL2 D} (h : ∀ F, matInner F G = 0) :
    G = 0 := by
  have h0 := congrArg (fun p : 𝔸 × 𝔸 => cliffordScalarCoord _ (complexifyRe p.1)) (h G)
  simp only [matInner, circPair, hermL2Innerₗ_apply, map_add,
    cliffordScalarCoord_complexifyRe_hermL2Inner, Prod.fst_zero, map_zero] at h0
  rw [← WithLp.prod_inner_apply] at h0
  exact inner_self_eq_zero.1 h0

private theorem complexifyRe_complexCliffordConj (x : 𝔸) :
    complexifyRe (complexCliffordConj _ x) = cliffordConj (complexifyRe x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z a => simp [complexCliffordConj_tmul, complexifyRe_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

private theorem complexifyIm_complexCliffordConj (x : 𝔸) :
    complexifyIm (complexCliffordConj _ x) = -cliffordConj (complexifyIm x) := by
  induction x using TensorProduct.inductionOn with
  | tmul z a => simp [complexCliffordConj_tmul, complexifyIm_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]

/-- `⟨g, f⟩ = ⟨f, g⟩†`. -/
private theorem hermL2Inner_comm (f g : HermL2 D) :
    hermL2Inner g f = complexCliffordConj _ (hermL2Inner f g) := by
  refine complexify_ext ?_ ?_
  · rw [complexifyRe_complexCliffordConj]
    simp only [hermL2Inner, complexifyRe_cplx]
    rw [cliffordInnerL2_comm (pairOf f).1 (pairOf g).1,
      cliffordInnerL2_comm (pairOf f).2 (pairOf g).2, map_add]
  · rw [complexifyIm_complexCliffordConj]
    simp only [hermL2Inner, complexifyIm_cplx]
    rw [cliffordInnerL2_comm (pairOf f).2 (pairOf g).1,
      cliffordInnerL2_comm (pairOf f).1 (pairOf g).2, map_sub, neg_sub]

/-- **[BDKDeS08, Lemma 5.1 (iii)]**: `⟨F, G⟩† = ⟨G, F⟩`, the Hermitean conjugation of circulant
matrices being entrywise. -/
theorem matInner_comm (F G : HermMatL2 D) :
    Prod.map (complexCliffordConj _) (complexCliffordConj _) (matInner F G) = matInner G F := by
  simp only [matInner, circPair, hermL2Innerₗ_apply, Prod.map, map_add, ← hermL2Inner_comm]
  refine Prod.ext ?_ ?_ <;> dsimp only
  abel

/-! ### The Hermitean Hilbert transform -/

theorem two_le_dim : 2 ≤ n + 1 + n + 1 := by omega

variable (D) in
/-- **`H` on `L²(∂Γ; ℂ_{2n})`**: the Hilbert transform on the real and the imaginary part. -/
def hermHilbertData : HilbertInvolutionData (HermL2 D) :=
  (hypersurfaceHilbertData D two_le_dim).circ (hypersurfaceHilbertData D two_le_dim)

variable (D) in
/-- **`H|` on `L²(∂Γ; ℂ_{2n})`**: the associated (twisted) Hilbert transform on both parts. -/
def hermTwistedHilbertData : HilbertInvolutionData (HermL2 D) :=
  (rotHilbertData D (sJSpin n) two_le_dim).circ (rotHilbertData D (sJSpin n) two_le_dim)

variable (D) in
/-- **The Hermitean Hilbert transform** [BDKDeS08, §5]
`𝐇 = ½[[H + H|, −H + H|], [−H + H|, H + H|]]` on the circulant matrices of `L²(∂Γ; ℂ_{2n})`, with
the matrical outward unit normal `𝐕 = ½[[ν + ν|, −ν + ν|], [−ν + ν|, ν + ν|]]`. -/
def matrixHilbertData : HilbertInvolutionData (HermMatL2 D) :=
  (hermHilbertData D).circ (hermTwistedHilbertData D)

/-- `𝐇` in the printed form, on the first row `(g₁, g₂)`. -/
theorem matrixHilbert_eq (G : HermMatL2 D) :
    pairOf ((matrixHilbertData D).H G) =
      ((1 / 2 : ℝ) • (((hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).1 +
          (-(hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).2),
        (1 / 2 : ℝ) • ((-(hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).1 +
          ((hermHilbertData D).H + (hermTwistedHilbertData D).H) (pairOf G).2)) := by
  rw [matrixHilbertData, HilbertInvolutionData.circ_H, circL_apply, circApply_eq]
  rfl

/-- `𝐕` in the printed form. -/
private theorem matrixNormal_eq (G : HermMatL2 D) :
    pairOf ((matrixHilbertData D).ν G) =
      ((1 / 2 : ℝ) • (((hermHilbertData D).ν + (hermTwistedHilbertData D).ν) (pairOf G).1 +
          (-(hermHilbertData D).ν + (hermTwistedHilbertData D).ν) (pairOf G).2),
        (1 / 2 : ℝ) • ((-(hermHilbertData D).ν + (hermTwistedHilbertData D).ν) (pairOf G).1 +
          ((hermHilbertData D).ν + (hermTwistedHilbertData D).ν) (pairOf G).2)) := by
  rw [matrixHilbertData, HilbertInvolutionData.circ_ν, circL_apply, circApply_eq]
  rfl

theorem hsmul_sub (c : ℂ) (f g : HermL2 D) : hsmul c (f - g) = hsmul c f - hsmul c g := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [hsmul, pairOf] <;> module

theorem hsmul_add (c : ℂ) (f g : HermL2 D) : hsmul c (f + g) = hsmul c f + hsmul c g := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [hsmul, pairOf] <;> module

theorem hsmul_smul (c : ℂ) (r : ℝ) (f : HermL2 D) : hsmul c (r • f) = r • hsmul c f := by
  refine circL_ext (Prod.ext ?_ ?_) <;> simp [hsmul, pairOf] <;> module

theorem hsmul_neg (c : ℂ) (f : HermL2 D) : hsmul c (-f) = -hsmul c f := by
  rw [← neg_one_smul ℝ f, hsmul_smul, neg_one_smul]

/-- The complexified operators are complex-linear. -/
private theorem circL_self_hsmul (T : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D) (c : ℂ) (f : HermL2 D) :
    circL T T (hsmul c f) = hsmul c (circL T T f) := by
  refine circL_ext ?_
  rw [circL_self_apply]
  simp only [hsmul, pairOf, WithLp.ofLp_toLp, circL_self_apply, map_sub, map_add, map_smul]

private theorem circL_msmul {A A' : HermL2 D →L[ℝ] HermL2 D} (hA : ∀ c f, A (hsmul c f) = hsmul c (A f))
    (hA' : ∀ c f, A' (hsmul c f) = hsmul c (A' f)) (c : ℂ) (G : HermMatL2 D) :
    circL A A' (msmul c G) = msmul c (circL A A' G) := by
  refine circL_ext ?_
  simp only [circL_apply, msmul, pairOf, WithLp.ofLp_toLp, circApply]
  simp only [← hsmul_sub, ← hsmul_add, ContinuousLinearMap.coe_coe, hA, hA', ← hsmul_neg,
    ← hsmul_smul]

/-- **[BDKDeS08, Theorem 5.1 P(1)]**: `𝐇` is complex-linear (and bounded, being a continuous
linear map). -/
theorem matrixHilbert_msmul (c : ℂ) (G : HermMatL2 D) :
    (matrixHilbertData D).H (msmul c G) = msmul c ((matrixHilbertData D).H G) :=
  circL_msmul (fun c f => circL_self_hsmul _ c f) (fun c f => circL_self_hsmul _ c f) c G

/-- The Clifford inner product is carried by `s (·) s̄`: `⟨s f s̄, s g s̄⟩ = s ⟨f, g⟩ s̄`. -/
private theorem cliffordInnerL2_spinAdL2 (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1)))
    (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (spinAdL2 D s f) (spinAdL2 D s g) = spinAd s (cliffordInnerL2 D f g) := by
  have hs : ∀ v, spinAd s ((cliffordEuclideanCoord _).symm v) =
      (cliffordEuclideanCoord _).symm (spinConjIsometry s v) := fun v => by
    obtain ⟨a, rfl⟩ := (cliffordEuclideanCoord _).surjective v
    rw [spinConjIsometry_eq, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  rw [cliffordInnerL2, cliffordInnerL2, hs]
  congr 1
  refine Eq.trans ?_ ((spinConjIsometry s).toContinuousLinearEquiv.integral_comp_comm
    (μ := D.surfaceMeasure) _)
  refine integral_congr_ae ?_
  filter_upwards [spinAdL2_ae_eq s f, spinAdL2_ae_eq s g] with ζ h1 h2
  rw [h1, h2]
  obtain ⟨a, ha⟩ := (cliffordEuclideanCoord _).surjective (f ζ)
  obtain ⟨b, hb⟩ := (cliffordEuclideanCoord _).surjective (g ζ)
  simp only [← ha, ← hb, LinearEquiv.symm_apply_apply, cliffordConjE2_apply, cliffordMulE2_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, spinConjIsometry_eq]
  congr 1
  rw [cliffordConj_eq_star, cliffordConj_eq_star, spinAd_apply, spinAd_apply, spinAd_apply,
    star_mul, star_mul, star_star]
  calc (s : ℛ) * (star a * star (s : ℛ)) * ((s : ℛ) * b * star (s : ℛ)) =
      (s : ℛ) * star a * (star (s : ℛ) * s) * b * star (s : ℛ) := by simp only [mul_assoc]
    _ = _ := by rw [spinGroup.star_mul_self_of_mem s.2, mul_one]; simp only [mul_assoc]

/-- **`H* = ν H ν` for the Clifford inner product**: `⟨H a, b⟩ = ⟨a, ν H ν b⟩`. -/
private theorem cliffordInnerL2_hilbert_left (a b : HypersurfaceL2 D) :
    cliffordInnerL2 D ((hypersurfaceHilbertData D two_le_dim).H a) b =
      cliffordInnerL2 D a ((hypersurfaceHilbertData D two_le_dim).ν
        ((hypersurfaceHilbertData D two_le_dim).H ((hypersurfaceHilbertData D two_le_dim).ν b))) := by
  show cliffordInnerL2 D (hypersurfaceHilbertL2 D two_le_dim a) b = _
  rw [cliffordInnerL2_apply_left_of_comm (hypersurfaceHilbertL2 D two_le_dim)
    (fun T f => (mulRightMonomialL2_hypersurfaceHilbertL2 two_le_dim T f).symm),
    adjoint_hypersurfaceHilbertL2]
  rfl

/-- **`H|* = ν| H| ν|` for the Clifford inner product**. -/
theorem cliffordInnerL2_twistedHilbert_left (a b : HypersurfaceL2 D) :
    cliffordInnerL2 D ((rotHilbertData D (sJSpin n) two_le_dim).H a) b =
      cliffordInnerL2 D a ((rotHilbertData D (sJSpin n) two_le_dim).ν
        ((rotHilbertData D (sJSpin n) two_le_dim).H
          ((rotHilbertData D (sJSpin n) two_le_dim).ν b))) := by
  set s := sJSpin n
  have e : ∀ x, spinAdL2 D s (spinAdL2 D (star s) x) = x := fun x => by
    rw [← spinAdL2_symm, LinearIsometryEquiv.apply_symm_apply]
  simp only [rotHilbertData, HilbertInvolutionData.conj_H_apply, HilbertInvolutionData.conj_ν_apply,
    spinAdL2_symm]
  conv_lhs => rw [← e b]
  conv_rhs => rw [← e a]
  rw [cliffordInnerL2_spinAdL2, cliffordInnerL2_spinAdL2, cliffordInnerL2_hilbert_left]
  simp only [← spinAdL2_symm, LinearIsometryEquiv.symm_apply_apply]

/-- Entrywise adjoints on `L²(∂Γ; ℂ_{2n})`. -/
private theorem hermL2Inner_circL_self_left {T A B C : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D}
    (h : ∀ a b, cliffordInnerL2 D (T a) b = cliffordInnerL2 D a (A (B (C b)))) (f g : HermL2 D) :
    hermL2Inner (circL T T f) g = hermL2Inner f (circL A A (circL B B (circL C C g))) := by
  simp only [hermL2Inner, circL_self_apply, h]

private theorem hermL2Inner_hermHilbert_left (f g : HermL2 D) :
    hermL2Inner ((hermHilbertData D).H f) g = hermL2Inner f
      (((hermHilbertData D).ν ∘L (hermHilbertData D).H ∘L (hermHilbertData D).ν) g) := by
  exact hermL2Inner_circL_self_left (fun a b => cliffordInnerL2_hilbert_left a b) f g

set_option maxRecDepth 8000 in
private theorem hermL2Inner_hermTwistedHilbert_left (f g : HermL2 D) :
    hermL2Inner ((hermTwistedHilbertData D).H f) g = hermL2Inner f
      (((hermTwistedHilbertData D).ν ∘L (hermTwistedHilbertData D).H ∘L
        (hermTwistedHilbertData D).ν) g) := by
  exact hermL2Inner_circL_self_left (T := (rotHilbertData D (sJSpin n) two_le_dim).H)
    (A := (rotHilbertData D (sJSpin n) two_le_dim).ν) (B := (rotHilbertData D (sJSpin n) two_le_dim).H)
    (C := (rotHilbertData D (sJSpin n) two_le_dim).ν)
    (fun a b => cliffordInnerL2_twistedHilbert_left a b) f g

/-- **[BDKDeS08, Theorem 5.1 P(3)] for the matrix inner product**: `⟨𝐇F, G⟩ = ⟨F, 𝐕𝐇𝐕G⟩`. -/
theorem matInner_matrixHilbert_left (F G : HermMatL2 D) :
    matInner ((matrixHilbertData D).H F) G =
      matInner F ((matrixHilbertData D).ν ((matrixHilbertData D).H ((matrixHilbertData D).ν G))) := by
  have e : (matrixHilbertData D).ν ((matrixHilbertData D).H ((matrixHilbertData D).ν G)) =
      circL ((hermHilbertData D).ν ∘L (hermHilbertData D).H ∘L (hermHilbertData D).ν)
        ((hermTwistedHilbertData D).ν ∘L (hermTwistedHilbertData D).H ∘L
          (hermTwistedHilbertData D).ν) G := by
    simp only [matrixHilbertData, HilbertInvolutionData.circ_H, HilbertInvolutionData.circ_ν]
    rw [← circL_comp, ← circL_comp]
    rfl
  rw [e, matInner, matInner, matrixHilbertData, HilbertInvolutionData.circ_H, circL_apply,
    circL_apply]
  exact circPair_circApply_left (hermL2Innerₗ D) (fun f g => hermL2Inner_hermHilbert_left f g)
    (fun f g => hermL2Inner_hermTwistedHilbert_left f g) _ _

/-! ### The Hardy space -/

/-- `F` has the interior normal boundary value `g ∈ L²(∂Γ; ℂ_{2n})`: both parts do. -/
def HasInnerBoundaryValueC (F : 𝔼 → 𝔸) (g : HermL2 D) : Prop :=
  HasInnerBoundaryValue D (reF F) (pairOf g).1 ∧ HasInnerBoundaryValue D (imF F) (pairOf g).2

/-- The parts of `F` are smooth on `Ω`. -/
def PartsSmoothOn (F : 𝔼 → 𝔸) (Ω : Set 𝔼) : Prop :=
  CliffordSmoothOn (reF F) Ω ∧ CliffordSmoothOn (imF F) Ω

variable (D) in
/-- **The Hardy space `H²(Γ⁺)`** [BDKDeS08, §5]: the circulant matrix functions
`[[f₁, f₂], [f₂, f₁]]`, smooth and H-monogenic in `Γ⁺`, whose entries have (normal) boundary
values in `L²(∂Γ; ℂ_{2n})`. -/
def matrixHardyDomain : Set ((𝔼 → 𝔸) × (𝔼 → 𝔸)) :=
  {F | PartsSmoothOn F.1 (domainInner D) ∧ PartsSmoothOn F.2 (domainInner D) ∧
    (∀ x ∈ domainInner D, IsHMonogenicAt F.1 F.2 x) ∧
    ∃ G : HermMatL2 D, HasInnerBoundaryValueC F.1 (pairOf G).1 ∧
      HasInnerBoundaryValueC F.2 (pairOf G).2}

variable (D) in
/-- **The Hardy space `H²(∂Γ)`**: the `L²`-closure of the boundary values of `H²(Γ⁺)`. -/
def matrixHardyBoundary : Set (HermMatL2 D) :=
  closure {G | ∃ F ∈ matrixHardyDomain D, HasInnerBoundaryValueC F.1 (pairOf G).1 ∧
    HasInnerBoundaryValueC F.2 (pairOf G).2}

private theorem cliffordSmoothOn_spinAd (s : spinGroup (euclideanQuadraticForm (n + 1 + n + 1))) {f : 𝔼 → ℛ}
    {Ω : Set 𝔼} (h : CliffordSmoothOn f Ω) : CliffordSmoothOn (fun y => spinAd s (f y)) Ω := by
  unfold CliffordSmoothOn at *
  rw [cliffordCoordinates_spinAd]
  exact (spinAdCoord s).contDiff.comp_contDiffOn h

private theorem cliffordSmoothOn_half_add {f g : 𝔼 → ℛ} {Ω : Set 𝔼} (hf : CliffordSmoothOn f Ω)
    (hg : CliffordSmoothOn g Ω) (c : ℝ) : CliffordSmoothOn (fun y => c • (f y + g y)) Ω := by
  unfold CliffordSmoothOn at *
  have e : cliffordCoordinates (fun y => c • (f y + g y)) =
      fun y => c • (cliffordCoordinates f y + cliffordCoordinates g y) := funext fun y => by
    simp [cliffordCoordinates_apply]
  rw [e]
  exact (hf.add hg).const_smul c

private theorem cliffordSmoothOn_sub' {f g : 𝔼 → ℛ} {Ω : Set 𝔼} (hf : CliffordSmoothOn f Ω)
    (hg : CliffordSmoothOn g Ω) : CliffordSmoothOn (f - g) Ω := by
  unfold CliffordSmoothOn at *
  have e : cliffordCoordinates (f - g) = fun y => cliffordCoordinates f y - cliffordCoordinates g y :=
    funext fun y => by simp [cliffordCoordinates_apply]
  rw [e]
  exact hf.sub hg

private theorem cliffordSmoothOn_add' {f g : 𝔼 → ℛ} {Ω : Set 𝔼} (hf : CliffordSmoothOn f Ω)
    (hg : CliffordSmoothOn g Ω) : CliffordSmoothOn (f + g) Ω := by
  unfold CliffordSmoothOn at *
  have e : cliffordCoordinates (f + g) = fun y => cliffordCoordinates f y + cliffordCoordinates g y :=
    funext fun y => by simp [cliffordCoordinates_apply]
  rw [e]
  exact hf.add hg

/-- A smooth monogenic function in `Γ⁺` with an `L²` boundary value: the value lies in `H₂(∂Γ)`. -/
private theorem mem_hardyPlus_of_monogenic {U : 𝔼 → ℛ} (hs : CliffordSmoothOn U (domainInner D))
    (hD : ∀ x ∈ domainInner D, smoothDirac U x = 0) {h : HypersurfaceL2 D}
    (hb : HasInnerBoundaryValue D U h) : h ∈ (hypersurfaceHilbertData D two_le_dim).hardyPlus := by
  rw [← hardyPlusBoundary_eq two_le_dim, ← SetLike.mem_coe,
    ← setOf_hasInnerBoundaryValue_hardyDomainInner two_le_dim]
  exact ⟨U, ⟨(smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).2 ⟨hs, fun x hx => hD x hx⟩,
    h, hb⟩, hb⟩

/-- A smooth `∂_{X|}`-monogenic function in `Γ⁺` with an `L²` boundary value: the value lies in
`H|₂(∂Γ)`. -/
private theorem mem_twistedHardyPlus_of_monogenic {W : 𝔼 → ℛ} (hs : CliffordSmoothOn W (domainInner D))
    (hD : ∀ x ∈ domainInner D, rotDirac (sJSpin n) W x = 0) {h : HypersurfaceL2 D}
    (hb : HasInnerBoundaryValue D W h) :
    h ∈ (rotHilbertData D (sJSpin n) two_le_dim).hardyPlus := by
  rw [← SetLike.mem_coe, ← setOf_hasInnerBoundaryValue_rotHardyDomainInner (sJSpin n) two_le_dim]
  refine ⟨W, ?_, hb⟩
  rw [mem_rotHardyDomainInner]
  refine ⟨(smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).2
    ⟨cliffordSmoothOn_spinAd _ hs, fun x hx => ?_⟩, _, hb.spinAd (star (sJSpin n))⟩
  have := congrArg (spinAd (star (sJSpin n))) (hD x hx)
  rwa [rotDirac, spinAd_star_spinAd, map_zero] at this

private theorem exists_of_mem_hardyPlus {h : HypersurfaceL2 D}
    (hh : h ∈ (hypersurfaceHilbertData D two_le_dim).hardyPlus) :
    ∃ U : 𝔼 → ℛ, CliffordSmoothOn U (domainInner D) ∧
      (∀ x ∈ domainInner D, smoothDirac U x = 0) ∧ HasInnerBoundaryValue D U h := by
  rw [← hardyPlusBoundary_eq two_le_dim, ← SetLike.mem_coe,
    ← setOf_hasInnerBoundaryValue_hardyDomainInner two_le_dim] at hh
  obtain ⟨U, ⟨hU, -⟩, hb⟩ := hh
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hU
  exact ⟨U, hs, fun x hx => hD hx, hb⟩

private theorem exists_of_mem_twistedHardyPlus {h : HypersurfaceL2 D}
    (hh : h ∈ (rotHilbertData D (sJSpin n) two_le_dim).hardyPlus) :
    ∃ W : 𝔼 → ℛ, CliffordSmoothOn W (domainInner D) ∧
      (∀ x ∈ domainInner D, rotDirac (sJSpin n) W x = 0) ∧ HasInnerBoundaryValue D W h := by
  rw [← SetLike.mem_coe, ← setOf_hasInnerBoundaryValue_rotHardyDomainInner (sJSpin n) two_le_dim] at hh
  obtain ⟨W, hW, hb⟩ := hh
  rw [mem_rotHardyDomainInner] at hW
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen (isOpen_domainInner D)).1 hW.1
  refine ⟨W, ?_, fun x hx => ?_, hb⟩
  · have := cliffordSmoothOn_spinAd (sJSpin n) hs
    simpa only [spinAd_spinAd_star] using this
  · rw [rotDirac, hD hx, Pi.zero_apply, map_zero]

/-- Membership in the Hardy space of `𝐇` in terms of the four real parts. -/
private theorem mem_matrixHilbert_hardyPlus_iff {G : HermMatL2 D} :
    G ∈ (matrixHilbertData D).hardyPlus ↔
      (pairOf (pairOf G).1).1 - (pairOf (pairOf G).2).1 ∈ (hypersurfaceHilbertData D two_le_dim).hardyPlus ∧
      (pairOf (pairOf G).1).2 - (pairOf (pairOf G).2).2 ∈ (hypersurfaceHilbertData D two_le_dim).hardyPlus ∧
      (pairOf (pairOf G).1).1 + (pairOf (pairOf G).2).1 ∈
        (rotHilbertData D (sJSpin n) two_le_dim).hardyPlus ∧
      (pairOf (pairOf G).1).2 + (pairOf (pairOf G).2).2 ∈
        (rotHilbertData D (sJSpin n) two_le_dim).hardyPlus := by
  rw [matrixHilbertData, HilbertInvolutionData.mem_circ_hardyPlus_iff,
    ← HilbertInvolutionData.mem_hardyPlus_iff, ← HilbertInvolutionData.mem_hardyPlus_iff,
    hermHilbertData, HilbertInvolutionData.mem_circ_self_hardyPlus_iff, hermTwistedHilbertData,
    HilbertInvolutionData.mem_circ_self_hardyPlus_iff]
  simp only [pairOf, WithLp.ofLp_sub, WithLp.ofLp_add, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
    Prod.snd_add, and_assoc]

theorem reF_cplx_fun (a b : 𝔼 → ℛ) : reF (fun y => cplx (a y) (b y)) = a :=
  funext fun _ => complexifyRe_cplx _ _

theorem imF_cplx_fun (a b : 𝔼 → ℛ) : imF (fun y => cplx (a y) (b y)) = b :=
  funext fun _ => complexifyIm_cplx _ _

theorem cplx_sub_cplx (a b c d : ℛ) : cplx a b - cplx c d = cplx (a - c) (b - d) := by
  simp only [cplx, TensorProduct.tmul_sub, smul_sub]
  abel

theorem neg_cplx (a b : ℛ) : -cplx a b = cplx (-a) (-b) := by
  simp only [cplx, TensorProduct.tmul_neg, smul_neg, neg_add]

theorem cplx_add_cplx (a b c d : ℛ) : cplx a b + cplx c d = cplx (a + c) (b + d) := by
  simp only [cplx, TensorProduct.tmul_add, smul_add]
  abel

private theorem isHMonogenicAt_of_parts {U₁ U₂ W₁ W₂ : 𝔼 → ℛ} (hU₁ : CliffordSmoothOn U₁ (domainInner D))
    (hU₂ : CliffordSmoothOn U₂ (domainInner D)) (hW₁ : CliffordSmoothOn W₁ (domainInner D))
    (hW₂ : CliffordSmoothOn W₂ (domainInner D)) {x : 𝔼} (hx : x ∈ domainInner D)
    (h1 : smoothDirac U₁ x = 0) (h2 : smoothDirac U₂ x = 0) (h3 : rotDirac (sJSpin n) W₁ x = 0)
    (h4 : rotDirac (sJSpin n) W₂ x = 0) :
    IsHMonogenicAt (fun y => cplx ((1 / 2 : ℝ) • (U₁ y + W₁ y)) ((1 / 2 : ℝ) • (U₂ y + W₂ y)))
      (fun y => cplx ((1 / 2 : ℝ) • (W₁ y + -U₁ y)) ((1 / 2 : ℝ) • (W₂ y + -U₂ y))) x := by
  have hΩ := isOpen_domainInner D
  have d1 : PartsDifferentiableAt
      (fun y => cplx ((1 / 2 : ℝ) • (U₁ y + W₁ y)) ((1 / 2 : ℝ) • (U₂ y + W₂ y))) x :=
    ⟨by rw [reF_cplx_fun]; exact (cliffordSmoothOn_half_add hU₁ hW₁ _).differentiableAt hΩ hx,
      by rw [imF_cplx_fun]; exact (cliffordSmoothOn_half_add hU₂ hW₂ _).differentiableAt hΩ hx⟩
  have d2 : PartsDifferentiableAt
      (fun y => cplx ((1 / 2 : ℝ) • (W₁ y + -U₁ y)) ((1 / 2 : ℝ) • (W₂ y + -U₂ y))) x :=
    ⟨by rw [reF_cplx_fun]; exact (cliffordSmoothOn_half_add hW₁ hU₁.neg _).differentiableAt hΩ hx,
      by rw [imF_cplx_fun]; exact (cliffordSmoothOn_half_add hW₂ hU₂.neg _).differentiableAt hΩ hx⟩
  refine (isHMonogenicAt_iff d1 d2).2 ⟨?_, ?_⟩
  · have e : (fun y => cplx ((1 / 2 : ℝ) • (U₁ y + W₁ y)) ((1 / 2 : ℝ) • (U₂ y + W₂ y))) -
        (fun y => cplx ((1 / 2 : ℝ) • (W₁ y + -U₁ y)) ((1 / 2 : ℝ) • (W₂ y + -U₂ y))) =
        fun y => cplx (U₁ y) (U₂ y) := funext fun y => by
      rw [Pi.sub_apply, cplx_sub_cplx]
      congr 1 <;> module
    rw [e, cDirac, reF_cplx_fun, imF_cplx_fun, h1, h2, cplx_eq_zero_iff]
    exact ⟨rfl, rfl⟩
  · have e : (fun y => cplx ((1 / 2 : ℝ) • (U₁ y + W₁ y)) ((1 / 2 : ℝ) • (U₂ y + W₂ y))) +
        (fun y => cplx ((1 / 2 : ℝ) • (W₁ y + -U₁ y)) ((1 / 2 : ℝ) • (W₂ y + -U₂ y))) =
        fun y => cplx (W₁ y) (W₂ y) := funext fun y => by
      rw [Pi.add_apply, cplx_add_cplx]
      congr 1 <;> module
    rw [e, cDiracJ, reF_cplx_fun, imF_cplx_fun, h3, h4, cplx_eq_zero_iff]
    exact ⟨rfl, rfl⟩

private theorem hasInnerBoundaryValue_half_add {A B : 𝔼 → ℛ} {a b : HypersurfaceL2 D}
    (hA : CliffordSmoothOn A (domainInner D)) (hB : CliffordSmoothOn B (domainInner D))
    (ha : HasInnerBoundaryValue D A a) (hb : HasInnerBoundaryValue D B b) :
    HasInnerBoundaryValue D (fun y => (1 / 2 : ℝ) • (A y + B y)) ((1 / 2 : ℝ) • (a + b)) :=
  HasInnerBoundaryValue.const_smul_of_continuousOn (cliffordSmoothOn_add' hA hB).continuousOn
    (HasInnerBoundaryValue.add_of_continuousOn hA.continuousOn hB.continuousOn ha hb) (1 / 2)

private theorem boundaryValues_of_parts {G : HermMatL2 D} {U₁ U₂ W₁ W₂ : 𝔼 → ℛ}
    (hU₁ : CliffordSmoothOn U₁ (domainInner D)) (hU₂ : CliffordSmoothOn U₂ (domainInner D))
    (hW₁ : CliffordSmoothOn W₁ (domainInner D)) (hW₂ : CliffordSmoothOn W₂ (domainInner D))
    (bU₁ : HasInnerBoundaryValue D U₁ ((pairOf (pairOf G).1).1 - (pairOf (pairOf G).2).1))
    (bU₂ : HasInnerBoundaryValue D U₂ ((pairOf (pairOf G).1).2 - (pairOf (pairOf G).2).2))
    (bW₁ : HasInnerBoundaryValue D W₁ ((pairOf (pairOf G).1).1 + (pairOf (pairOf G).2).1))
    (bW₂ : HasInnerBoundaryValue D W₂ ((pairOf (pairOf G).1).2 + (pairOf (pairOf G).2).2)) :
    HasInnerBoundaryValueC (fun y => cplx ((1 / 2 : ℝ) • (U₁ y + W₁ y)) ((1 / 2 : ℝ) • (U₂ y + W₂ y)))
      (pairOf G).1 ∧
    HasInnerBoundaryValueC (fun y => cplx ((1 / 2 : ℝ) • (W₁ y + -U₁ y)) ((1 / 2 : ℝ) • (W₂ y + -U₂ y)))
      (pairOf G).2 := by
  have n1 : HasInnerBoundaryValue D (fun y => -U₁ y)
      ((-1 : ℝ) • ((pairOf (pairOf G).1).1 - (pairOf (pairOf G).2).1)) :=
    HasInnerBoundaryValue.congr (HasInnerBoundaryValue.const_smul_of_continuousOn hU₁.continuousOn bU₁ (-1))
      fun _ _ => by simp
  have n2 : HasInnerBoundaryValue D (fun y => -U₂ y)
      ((-1 : ℝ) • ((pairOf (pairOf G).1).2 - (pairOf (pairOf G).2).2)) :=
    HasInnerBoundaryValue.congr (HasInnerBoundaryValue.const_smul_of_continuousOn hU₂.continuousOn bU₂ (-1))
      fun _ _ => by simp
  unfold HasInnerBoundaryValueC
  rw [reF_cplx_fun, imF_cplx_fun, reF_cplx_fun, imF_cplx_fun]
  set a := (pairOf (pairOf G).1).1
  set b := (pairOf (pairOf G).1).2
  set c := (pairOf (pairOf G).2).1
  set d := (pairOf (pairOf G).2).2
  have e1 : a = (1 / 2 : ℝ) • ((a - c) + (a + c)) := by module
  have e2 : b = (1 / 2 : ℝ) • ((b - d) + (b + d)) := by module
  have e3 : c = (1 / 2 : ℝ) • ((a + c) + (-1 : ℝ) • (a - c)) := by module
  have e4 : d = (1 / 2 : ℝ) • ((b + d) + (-1 : ℝ) • (b - d)) := by module
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [e1]; exact hasInnerBoundaryValue_half_add hU₁ hW₁ bU₁ bW₁
  · rw [e2]; exact hasInnerBoundaryValue_half_add hU₂ hW₂ bU₂ bW₂
  · rw [e3]; exact hasInnerBoundaryValue_half_add hW₁ hU₁.neg bW₁ n1
  · rw [e4]; exact hasInnerBoundaryValue_half_add hW₂ hU₂.neg bW₂ n2

/-- **The boundary values of `H²(Γ⁺)` are exactly the `+1` eigenspace of `𝐇`**. -/
theorem setOf_matrixHardy_eq :
    {G : HermMatL2 D | ∃ F ∈ matrixHardyDomain D, HasInnerBoundaryValueC F.1 (pairOf G).1 ∧
      HasInnerBoundaryValueC F.2 (pairOf G).2} =
      ((matrixHilbertData D).hardyPlus : Set (HermMatL2 D)) := by
  have hΩ := isOpen_domainInner D
  ext G
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  rw [mem_matrixHilbert_hardyPlus_iff]
  constructor
  · rintro ⟨F, ⟨⟨h1r, h1i⟩, ⟨h2r, h2i⟩, hmon, -⟩, ⟨b1r, b1i⟩, ⟨b2r, b2i⟩⟩
    have hsys : ∀ x ∈ domainInner D, cDirac (F.1 - F.2) x = 0 ∧ cDiracJ (F.1 + F.2) x = 0 :=
      fun x hx => (isHMonogenicAt_iff ⟨h1r.differentiableAt hΩ hx, h1i.differentiableAt hΩ hx⟩
        ⟨h2r.differentiableAt hΩ hx, h2i.differentiableAt hΩ hx⟩).1 (hmon x hx)
    refine ⟨mem_hardyPlus_of_monogenic (cliffordSmoothOn_sub' h1r h2r) (fun x hx => ?_)
        (HasInnerBoundaryValue.sub_of_continuousOn h1r.continuousOn h2r.continuousOn b1r b2r),
      mem_hardyPlus_of_monogenic (cliffordSmoothOn_sub' h1i h2i) (fun x hx => ?_)
        (HasInnerBoundaryValue.sub_of_continuousOn h1i.continuousOn h2i.continuousOn b1i b2i),
      mem_twistedHardyPlus_of_monogenic (cliffordSmoothOn_add' h1r h2r) (fun x hx => ?_)
        (HasInnerBoundaryValue.add_of_continuousOn h1r.continuousOn h2r.continuousOn b1r b2r),
      mem_twistedHardyPlus_of_monogenic (cliffordSmoothOn_add' h1i h2i) (fun x hx => ?_)
        (HasInnerBoundaryValue.add_of_continuousOn h1i.continuousOn h2i.continuousOn b1i b2i)⟩
    · have := (hsys x hx).1
      rw [cDirac, cplx_eq_zero_iff, reF_sub] at this
      exact this.1
    · have := (hsys x hx).1
      rw [cDirac, cplx_eq_zero_iff, imF_sub] at this
      exact this.2
    · have := (hsys x hx).2
      rw [cDiracJ, cplx_eq_zero_iff, reF_add] at this
      exact this.1
    · have := (hsys x hx).2
      rw [cDiracJ, cplx_eq_zero_iff, imF_add] at this
      exact this.2
  · rintro ⟨hu1, hu2, hw1, hw2⟩
    obtain ⟨U₁, hU₁, hDU₁, bU₁⟩ := exists_of_mem_hardyPlus hu1
    obtain ⟨U₂, hU₂, hDU₂, bU₂⟩ := exists_of_mem_hardyPlus hu2
    obtain ⟨W₁, hW₁, hDW₁, bW₁⟩ := exists_of_mem_twistedHardyPlus hw1
    obtain ⟨W₂, hW₂, hDW₂, bW₂⟩ := exists_of_mem_twistedHardyPlus hw2
    refine ⟨((fun y => cplx ((1 / 2 : ℝ) • (U₁ y + W₁ y)) ((1 / 2 : ℝ) • (U₂ y + W₂ y))),
      (fun y => cplx ((1 / 2 : ℝ) • (W₁ y + -U₁ y)) ((1 / 2 : ℝ) • (W₂ y + -U₂ y)))),
      ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, fun x hx => ?_, G, ?_⟩, ?_⟩
    · rw [reF_cplx_fun]; exact cliffordSmoothOn_half_add hU₁ hW₁ _
    · rw [imF_cplx_fun]; exact cliffordSmoothOn_half_add hU₂ hW₂ _
    · rw [reF_cplx_fun]; exact cliffordSmoothOn_half_add hW₁ hU₁.neg _
    · rw [imF_cplx_fun]; exact cliffordSmoothOn_half_add hW₂ hU₂.neg _
    · exact isHMonogenicAt_of_parts hU₁ hU₂ hW₁ hW₂ hx (hDU₁ x hx) (hDU₂ x hx) (hDW₁ x hx)
        (hDW₂ x hx)
    all_goals exact boundaryValues_of_parts hU₁ hU₂ hW₁ hW₂ bU₁ bU₂ bW₁ bW₂

/-- **[BDKDeS08, Theorem 5.1 P(4)]**: `G ∈ H²(∂Γ)` iff `𝐇 G = G`. -/
theorem mem_matrixHardyBoundary_iff {G : HermMatL2 D} :
    G ∈ matrixHardyBoundary D ↔ (matrixHilbertData D).H G = G := by
  rw [matrixHardyBoundary, setOf_matrixHardy_eq,
    (matrixHilbertData D).isClosed_hardyPlus.closure_eq, SetLike.mem_coe,
    HilbertInvolutionData.mem_hardyPlus_iff]

/-- `H²(∂Γ)` is the `+1` eigenspace of `𝐇`. -/
theorem matrixHardyBoundary_eq :
    matrixHardyBoundary D = ((matrixHilbertData D).hardyPlus : Set (HermMatL2 D)) := by
  rw [matrixHardyBoundary, setOf_matrixHardy_eq, (matrixHilbertData D).isClosed_hardyPlus.closure_eq]

end L2

end CliffordAnalysis
