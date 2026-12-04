/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKKernelDerivatives
public import CliffordAnalysis.FunctionTheory.CK.CKTaylorFueter
public import CliffordAnalysis.FunctionTheory.CK.CKBiregularExtension

/-!
# Metric and biregular convexity of domains of biregularity

[BPdom, §2.2]: for `f` biregular in `Ω ⊆ ℝ^{n+1} × ℝ^{n+1}`, `n ≥ 1`,

* the partial derivatives `∂_{x_j} f`, `∂_{y_j} f` are biregular in `Ω`
  (`isCKBiregular_ckBiPartialLeft`, `isCKBiregular_ckBiPartialRight`): `D_x` and `·D_y` are read off
  the first derivative, and the second derivative is symmetric; hence so are the mixed derivatives
  `∂_{x(l)} ∂_{y(h)} f` (`ckBiDeriv`, `isCKBiregular_ckBiDeriv`);
* **the Taylor series about `(x*, y*)`** with the paper's coefficients,
  `P_{r,s} f(x, y) = (1/(r! s!)) ∑_{(l), (h)} ξ_{(l)}(x − x*) ∂_{x(l)} ∂_{y(h)} f(x*, y*) η_{(h)}(y − y*)`
  (`ckBiTaylorTerm`), sums over words, the products `ξ_{(l)} = ξ_{l₁} ⋯ ξ_{l_r}` of Fueter's
  variables: it is the library's Taylor series about `(x*, y*)` (`ckBiTaylorTerm_eq_biTerm`), so
  its terms are biregular in `ℝ^{n+1} × ℝ^{n+1}` and it sums to `f` in every bi-ball about
  `(x*, y*)` in `Ω`;
* **[BPdom, Proposition 2.8]**: for `K ⊆ Ω` compact and `(x*, y*) ∈ K̂_Ω`, the series converges
  normally in `B(x*, δ_Ω(K)/(n(n+3))) × B(y*, δ_Ω(K)/(n(n+3)))`
  (`exists_summable_ckBiTaylorTerm_le`): as in the paper, `|∂_{x(l)} ∂_{y(h)} f(x*, y*)|₀ ≤
  sup_K |∂_{x(l)} ∂_{y(h)} f|₀` since the derivative is biregular, Cauchy's estimates
  (`norm_ofCl_ckPartialWord_le_of_ckPointDirac`) bound it on `K` by `C(n, r) C(n, s) R^{−r−s} M`,
  `M = sup |f|₀` on the compact `⋃_{z ∈ K} B̄(z, R) × B̄(z, R)`, `R < δ_Ω(K)`, and Lemma 2.4 sums the
  series;
* **[BPdom, Theorem 2.9]**: every domain of biregularity is metrically convex w.r.t. `δ_Ω`
  (`IsCKDomainOfBiregularity.isCKMetricallyConvex`), the Taylor series about `(x*, y*)` summed
  in `U₁` by Weierstrass's theorem for biregular functions;
* the hypercomplex variables `ξ_l(x, y) = x_l e₀ − x₀ e_l`, `η_h(x, y) = y_h e₀ − y₀ e_h` are
  biregular (`isCKBiregular_ckFueterZ_fst`, `isCKBiregular_ckFueterZ_snd`); **[BPdom,
  Proposition 2.6 (ii)]**: a hull with respect to a family containing them is bounded
  (`isBounded_familyConvexHull_of_ckFueterZ`), `2^{n/2} (x₀² + x_l²)^{1/2} = |ξ_l|₀`;
* **[BPdom, Theorem 2.14]**: the strong continuity principle implies the biregular convexity
  (`IsCKStrongContinuityPrinciple.isCKBiregularlyConvex`): with `S = {z_ν}`, `T = K`,
  `c_{m,k} δ_Ω(K) ≤ δ_Ω(z_ν) → 0` along a sequence of `K̂_Ω` tending to `∂Ω`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv

/-! ## Translates and partial derivatives of biregular functions -/

/-- **Translates of biregular functions are biregular.** -/
theorem IsCKBiregular.comp_add {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    IsCKBiregular {w | z₀ + w ∈ Ω} fun w => f (z₀ + w) := by
  have hA := analyticOnNhd_of_isCKBiregular hΩ hf
  have hs : ContDiffOn ℝ 1 (fun w => 𝔈 n (f (z₀ + w))) {w | z₀ + w ∈ Ω} :=
    (hA.contDiffOn hΩ.uniqueDiffOn (n := 1)).comp (contDiff_const.add contDiff_id).contDiffOn
      fun w hw => hw
  refine isCKBiregular_of_contDiffOn hs (fun p hp => ?_) fun p hp => ?_
  · apply (𝔈 n).injective
    rw [coords_ckPointDirac, map_zero]
    have h1 : (fun u => 𝔈 n (f (z₀ + (u, p.2)))) = fun u => 𝔈 n (f (z₀.1 + u, z₀.2 + p.2)) :=
      rfl
    rw [h1, fderiv_comp_add_left (f := fun u => 𝔈 n (f (u, z₀.2 + p.2))), ← coords_ckPointDirac]
    have := hf.2.2.1 (z₀ + p) hp
    rw [show (z₀ + p).1 = z₀.1 + p.1 from rfl, show (z₀ + p).2 = z₀.2 + p.2 from rfl] at this
    rw [this, map_zero]
  · apply (𝔈 n).injective
    rw [coords_ckPointRightDirac, map_zero]
    have h1 : (fun v => 𝔈 n (f (z₀ + (p.1, v)))) = fun v => 𝔈 n (f (z₀.1 + p.1, z₀.2 + v)) :=
      rfl
    rw [h1, fderiv_comp_add_left (f := fun v => 𝔈 n (f (z₀.1 + p.1, v))), ← coords_ckPointRightDirac]
    have := hf.2.2.2 (z₀ + p) hp
    rw [show (z₀ + p).1 = z₀.1 + p.1 from rfl, show (z₀ + p).2 = z₀.2 + p.2 from rfl] at this
    rw [this, map_zero]

/-- **`∂_{x_j} f`**: the partial derivative in the left variable. -/
def ckBiPartialLeft (j : Fin (n + 1))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartial j (fun u => f (u, z.2)) z.1

/-- **`∂_{y_j} f`**: the partial derivative in the right variable. -/
def ckBiPartialRight (j : Fin (n + 1))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ckPartial j (fun v => f (z.1, v)) z.2

/-- An operator read off the first derivative and vanishing on `Ω` vanishes on the derivative in
any fixed direction, by the symmetry of the second derivative. -/
theorem apply_fderiv_fderiv_apply_eq_zero {P V V' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {Ω : Set P} (hΩ : IsOpen Ω) {F : P → V} (hF : ContDiffOn ℝ ∞ F Ω) (T : (P →L[ℝ] V) →L[ℝ] V')
    (hT : ∀ w ∈ Ω, T (fderiv ℝ F w) = 0) (v₀ : P) {z : P} (hz : z ∈ Ω) :
    T (fderiv ℝ (fun w => fderiv ℝ F w v₀) z) = 0 := by
  have hc : ContDiffAt ℝ ∞ F z := hF.contDiffAt (hΩ.mem_nhds hz)
  have hd2 : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hsymm : ∀ v w, fderiv ℝ (fderiv ℝ F) z v w = fderiv ℝ (fderiv ℝ F) z w v :=
    (hc.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ∞)).isSymmSndFDerivAt (by simp)
  have hΨ : fderiv ℝ (fun w => T (fderiv ℝ F w)) z = 0 := by
    have hev : (fun w => T (fderiv ℝ F w)) =ᶠ[𝓝 z] fun _ => 0 :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hz) hT
    rw [hev.fderiv_eq]; exact fderiv_const_apply 0
  have h1 : fderiv ℝ (fun w => T (fderiv ℝ F w)) z = T.comp (fderiv ℝ (fderiv ℝ F) z) :=
    (T.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
  have h2 : fderiv ℝ (fun w => fderiv ℝ F w v₀) z = fderiv ℝ (fderiv ℝ F) z v₀ := by
    ext v
    rw [fderiv_clm_apply hd2 (differentiableAt_const v₀)]
    simp [hsymm v v₀]
  rw [h2]
  have := congrArg (fun L => L v₀) (h1.symm.trans hΨ)
  simpa using this

/-- The coordinates of `∂_{x_j} f` near a point of `Ω`. -/
theorem coords_ckBiPartialLeft_eq {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hd : ∀ w ∈ Ω, DifferentiableAt ℝ (fun p => 𝔈 n (f p)) w) (j : Fin (n + 1)) :
    ∀ w ∈ Ω, 𝔈 n (ckBiPartialLeft j f w) =
      fderiv ℝ (fun p => 𝔈 n (f p)) w (ContinuousLinearMap.inl ℝ _ _ (standardBasisVector j)) := by
  intro w hw
  rw [ckBiPartialLeft, coords_ckPartial, fderiv_slice_left (p := w) (hd w hw)]
  rfl

theorem coords_ckBiPartialRight_eq {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hd : ∀ w ∈ Ω, DifferentiableAt ℝ (fun p => 𝔈 n (f p)) w) (j : Fin (n + 1)) :
    ∀ w ∈ Ω, 𝔈 n (ckBiPartialRight j f w) =
      fderiv ℝ (fun p => 𝔈 n (f p)) w (ContinuousLinearMap.inr ℝ _ _ (standardBasisVector j)) := by
  intro w hw
  rw [ckBiPartialRight, coords_ckPartial, fderiv_slice_right (p := w) (hd w hw)]
  rfl

/-- A function whose coordinates are, on the open `Ω`, the derivative of the coordinates of a
biregular `f` in a fixed direction `v₀` is biregular in `Ω`. -/
theorem isCKBiregular_of_coords_eq_fderiv
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f g : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (v₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1))
    (hg : ∀ w ∈ Ω, 𝔈 n (g w) = fderiv ℝ (fun p => 𝔈 n (f p)) w v₀) : IsCKBiregular Ω g := by
  set F := fun p => 𝔈 n (f p) with hFdef
  have hF : ContDiffOn ℝ ∞ F Ω := (analyticOnNhd_of_isCKBiregular hΩ hf).contDiffOn hΩ.uniqueDiffOn
  have hG : ContDiffOn ℝ ∞ (fun w => fderiv ℝ F w v₀) Ω :=
    ((hF.fderiv_of_isOpen hΩ (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hGg : ContDiffOn ℝ ∞ (fun w => 𝔈 n (g w)) Ω := hG.congr hg
  have hev : ∀ w ∈ Ω, (fun p => 𝔈 n (g p)) =ᶠ[𝓝 w] fun p => fderiv ℝ F p v₀ := fun w hw =>
    Filter.eventuallyEq_of_mem (hΩ.mem_nhds hw) hg
  refine isCKBiregular_of_contDiffOn (hGg.of_le (by simp)) (fun p hp => ?_) fun p hp => ?_
  · apply (𝔈 n).injective
    have hdg : DifferentiableAt ℝ (fun w => 𝔈 n (g w)) p :=
      (hGg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    rw [coords_ckPointDirac_slice (x := p.1) (y := p.2) hdg, (hev p hp).fderiv_eq, map_zero]
    refine apply_fderiv_fderiv_apply_eq_zero hΩ hF _ (fun w hw => ?_) v₀ hp
    have hdw : DifferentiableAt ℝ F w := (hF.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    rw [← coords_ckPointDirac_slice (x := w.1) (y := w.2) hdw, hf.2.2.1 w hw, map_zero]
  · apply (𝔈 n).injective
    have hdg : DifferentiableAt ℝ (fun w => 𝔈 n (g w)) p :=
      (hGg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)
    rw [coords_ckPointRightDirac_slice (x := p.1) (y := p.2) hdg, (hev p hp).fderiv_eq, map_zero]
    refine apply_fderiv_fderiv_apply_eq_zero hΩ hF _ (fun w hw => ?_) v₀ hp
    have hdw : DifferentiableAt ℝ F w := (hF.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    rw [← coords_ckPointRightDirac_slice (x := w.1) (y := w.2) hdw, hf.2.2.2 w hw, map_zero]

/-- **`∂_{x_j} f` is biregular** in `Ω` for `f` biregular in `Ω`. -/
theorem isCKBiregular_ckBiPartialLeft
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (j : Fin (n + 1)) : IsCKBiregular Ω (ckBiPartialLeft j f) :=
  isCKBiregular_of_coords_eq_fderiv hΩ hf _ (coords_ckBiPartialLeft_eq (fun w hw =>
    ((analyticOnNhd_of_isCKBiregular hΩ hf) w hw).differentiableAt) j)

/-- **`∂_{y_j} f` is biregular** in `Ω` for `f` biregular in `Ω`. -/
theorem isCKBiregular_ckBiPartialRight
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) (j : Fin (n + 1)) : IsCKBiregular Ω (ckBiPartialRight j f) :=
  isCKBiregular_of_coords_eq_fderiv hΩ hf _ (coords_ckBiPartialRight_eq (fun w hw =>
    ((analyticOnNhd_of_isCKBiregular hΩ hf) w hw).differentiableAt) j)

/-- Iterated `∂_x` along a word, the head first. -/
def ckBiPartialLeftWord : {r : ℕ} → (Fin r → Fin (n + 1)) →
    (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) →
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n
  | 0, _, f => f
  | _ + 1, w, f => ckBiPartialLeftWord (Fin.tail w) (ckBiPartialLeft (w 0) f)

/-- Iterated `∂_y` along a word, the head first. -/
def ckBiPartialRightWord : {r : ℕ} → (Fin r → Fin (n + 1)) →
    (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) →
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n
  | 0, _, f => f
  | _ + 1, w, f => ckBiPartialRightWord (Fin.tail w) (ckBiPartialRight (w 0) f)

theorem ckBiPartialLeftWord_apply {r : ℕ} (w : Fin r → Fin (n + 1))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x y : EuclideanPoint (n + 1)) :
    ckBiPartialLeftWord w f (x, y) = ckPartialWord w (fun u => f (u, y)) x := by
  induction r generalizing f x with
  | zero => rfl
  | succ r ih =>
    change ckBiPartialLeftWord (Fin.tail w) (ckBiPartialLeft (w 0) f) (x, y) =
      ckPartialWord (Fin.tail w) (ckPartial (w 0) fun u => f (u, y)) x
    rw [ih]
    rfl

theorem ckBiPartialRightWord_apply {r : ℕ} (w : Fin r → Fin (n + 1))
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x y : EuclideanPoint (n + 1)) :
    ckBiPartialRightWord w f (x, y) = ckPartialWord w (fun v => f (x, v)) y := by
  induction r generalizing f y with
  | zero => rfl
  | succ r ih =>
    change ckBiPartialRightWord (Fin.tail w) (ckBiPartialRight (w 0) f) (x, y) =
      ckPartialWord (Fin.tail w) (ckPartial (w 0) fun v => f (x, v)) y
    rw [ih]
    rfl

theorem isCKBiregular_ckBiPartialLeftWord
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    (w : Fin r → Fin (n + 1)) :
    ∀ {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      IsCKBiregular Ω f → IsCKBiregular Ω (ckBiPartialLeftWord w f) := by
  induction r with
  | zero => exact fun hf => hf
  | succ r ih => exact fun hf => ih (Fin.tail w) (isCKBiregular_ckBiPartialLeft hΩ hf (w 0))

theorem isCKBiregular_ckBiPartialRightWord
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    (w : Fin r → Fin (n + 1)) :
    ∀ {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      IsCKBiregular Ω f → IsCKBiregular Ω (ckBiPartialRightWord w f) := by
  induction r with
  | zero => exact fun hf => hf
  | succ r ih => exact fun hf => ih (Fin.tail w) (isCKBiregular_ckBiPartialRight hΩ hf (w 0))

/-- **The mixed derivative `∂_{x(l)} ∂_{y(h)} f`** along words `l ∈ {1, …, m}^r`,
`h ∈ {1, …, k}^s`: the derivatives in `x` first, then those in `y`. -/
def ckBiDeriv {r s : ℕ} (l : Fin r → Fin n) (h : Fin s → Fin n)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  ckBiPartialRightWord (Fin.succ ∘ h) (ckBiPartialLeftWord (Fin.succ ∘ l) f)

theorem isCKBiregular_ckBiDeriv
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {r s : ℕ} (l : Fin r → Fin n) (h : Fin s → Fin n) :
    IsCKBiregular Ω (ckBiDeriv l h f) :=
  isCKBiregular_ckBiPartialRightWord hΩ _ (isCKBiregular_ckBiPartialLeftWord hΩ _ hf)

theorem ckBiDeriv_apply {r s : ℕ} (l : Fin r → Fin n) (h : Fin s → Fin n)
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x y : EuclideanPoint (n + 1)) :
    ckBiDeriv l h f (x, y) =
      ckPartialWord (Fin.succ ∘ h) (fun v => ckPartialWord (Fin.succ ∘ l) (fun u => f (u, v)) x) y := by
  rw [ckBiDeriv, ckBiPartialRightWord_apply]
  congr 1
  funext v
  exact ckBiPartialLeftWord_apply _ f x v

/-! ## The iterated partials as iterated derivatives -/

/-- `∂_w G(x) = DʳG(x)(e_{w₁}, …, e_{w_r})` for `G` analytic near `x` in coordinates. -/
theorem coords_ckPartialWord_eq_iteratedFDeriv {U : Set (EuclideanPoint (n + 1))} {r : ℕ}
    (w : Fin r → Fin (n + 1)) :
    ∀ {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
      AnalyticOnNhd ℝ (fun y => 𝔈 n (G y)) U → ∀ x ∈ U,
        𝔈 n (ckPartialWord w G x) = iteratedFDeriv ℝ r (fun y => 𝔈 n (G y)) x
          (fun i => standardBasisVector (w i)) := by
  induction r with
  | zero => intro G _ x _; simp [ckPartialWord, iteratedFDeriv_zero_apply]
  | succ r ih =>
    intro G hG x hx
    change 𝔈 n (ckPartialWord (Fin.tail w) (ckPartial (w 0) G) x) = _
    rw [ih (Fin.tail w) (analyticOnNhd_coords_ckPartial hG (w 0)) x hx]
    have hfun : (fun y => 𝔈 n (ckPartial (w 0) G y)) =
        fun y => fderiv ℝ (fun y => 𝔈 n (G y)) y (standardBasisVector (w 0)) :=
      funext fun y => coords_ckPartial _ _ _
    have hc : ContDiffAt ℝ ω (fun y => 𝔈 n (G y)) x := (hG x hx).contDiffAt
    rw [hfun, iteratedFDeriv_fderiv_apply_coords hc r]
    set v : Fin (r + 1) → EuclideanPoint (n + 1) := fun i => standardBasisVector (w i)
    have hv : v = Fin.cons (standardBasisVector (w 0)) (fun i => standardBasisVector (Fin.tail w i)) :=
      (Fin.cons_self_tail v).symm
    have hrot : (Fin.cons (standardBasisVector (w 0)) (fun i => standardBasisVector (Fin.tail w i)) :
        Fin (r + 1) → EuclideanPoint (n + 1)) ∘ finRotate (r + 1) =
        Fin.snoc (fun i => standardBasisVector (Fin.tail w i)) (standardBasisVector (w 0)) :=
      (Fin.snoc_eq_cons_rotate _ _).symm
    rw [hv, ← hc.iteratedFDeriv_comp_perm _ (finRotate (r + 1)), hrot,
      iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

/-- **The coefficient of the two-block Taylor series of a translate of `f` is the mixed
derivative**: `(∂^h_y ∂^l_x f)(z₀)`, in coordinates. -/
theorem blockTaylorCoeff_inl {U : Set (EuclideanPoint (n + 1))}
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : AnalyticOnNhd ℝ (fun y => 𝔈 n (G y)) U) {c : EuclideanPoint (n + 1)} (hc : c ∈ U)
    {k : ℕ} (s : Fin k → Fin n) :
    blockTaylorCoeff s (fun x₁ => (𝔈 n (G (c + x₁)), 𝔈 n 0)) =
      (𝔈 n (ckPartialWord (Fin.succ ∘ s) G c), 𝔈 n 0) := by
  have hfun : (fun x₁ => (𝔈 n (G (c + x₁)), 𝔈 n 0)) = ContinuousLinearMap.inl ℝ _
      (EuclideanCliffordCoordinates n) ∘ fun x₁ => 𝔈 n (G (c + x₁)) := by
    funext x₁; simp
  have hA : ContDiffAt ℝ k (fun x₁ => 𝔈 n (G (c + x₁))) 0 := by
    have h1 : AnalyticAt ℝ (fun y => 𝔈 n (G y)) (c + 0) := by rw [add_zero]; exact hG c hc
    exact (h1.comp_of_eq (analyticAt_const.add analyticAt_id) rfl).contDiffAt
  have key := (ContinuousLinearMap.inl ℝ (EuclideanCliffordCoordinates n)
    (EuclideanCliffordCoordinates n)).iteratedFDeriv_comp_left hA le_rfl
  rw [blockTaylorCoeff, hfun, key,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    iteratedFDeriv_comp_add_left (f := fun y => 𝔈 n (G y)) k c 0, add_zero,
    ← coords_ckPartialWord_eq_iteratedFDeriv _ hG c hc]
  simp only [ContinuousLinearMap.inl_apply, map_zero]
  rfl

theorem sepTaylorCoeff_biSep_comp_add
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} (hz₀ : z₀ ∈ Ω)
    {r s : ℕ} (l : Fin r → Fin n) (h : Fin s → Fin n) :
    sepTaylorCoeff l h (biSep fun w => f (z₀ + w)) = (𝔈 n (ckBiDeriv l h f z₀), 𝔈 n 0) := by
  obtain ⟨x₀, y₀⟩ := z₀
  have hev : (fun x₂ => blockTaylorCoeff l fun x₁ => biSep (fun w => f ((x₀, y₀) + w)) (x₁, x₂)) =ᶠ[𝓝 0]
      fun x₂ => (𝔈 n (ckBiPartialLeftWord (Fin.succ ∘ l) f (x₀, y₀ + x₂)), 𝔈 n 0) := by
    have hopen : IsOpen {x₂ : EuclideanPoint (n + 1) | (x₀, y₀ + x₂) ∈ Ω} :=
      hΩ.preimage (continuous_const.prodMk (continuous_const.add continuous_id))
    filter_upwards [hopen.mem_nhds (by simpa using hz₀)] with x₂ hx₂
    rw [ckBiPartialLeftWord_apply]
    have := blockTaylorCoeff_inl (U := {u | (u, y₀ + x₂) ∈ Ω}) (G := fun u => f (u, y₀ + x₂))
      ((analyticOnNhd_of_isCKBiregular hΩ hf).comp
        (fun u _ => analyticAt_id.prod analyticAt_const) fun u hu => hu) (c := x₀) hx₂ l
    simpa [biSep] using this
  rw [sepTaylorCoeff, blockTaylorCoeff, (hev.iteratedFDeriv ℝ s).eq_of_nhds]
  have hD := isCKBiregular_ckBiPartialLeftWord hΩ (Fin.succ ∘ l) hf
  have := blockTaylorCoeff_inl (U := {v | (x₀, v) ∈ Ω})
    (G := fun v => ckBiPartialLeftWord (Fin.succ ∘ l) f (x₀, v))
    ((analyticOnNhd_of_isCKBiregular hΩ hD).comp
      (fun v _ => analyticAt_const.prod analyticAt_id) fun v hv => hv) (c := y₀)
    hz₀ h
  refine Eq.trans this ?_
  rw [ckBiDeriv, ckBiPartialRightWord_apply]

/-! ## The actions of the Fueter polynomials -/

theorem biLeft_one : biLeft n 1 = 1 := by
  have := biLeft_algebraMap (n := n) 1
  rwa [map_one, one_smul] at this

theorem biRight_one : biRight n 1 = 1 := by
  have := biRight_algebraMap (n := n) 1
  rwa [map_one, one_smul] at this

theorem biLeftAction_blockFueterVariable (p : Fin n) (x : EuclideanPoint (n + 1)) :
    biLeftAction n (blockFueterVariable p x) = biLeft n (ckFueterZ p x) := by
  rw [blockFueterVariable, map_add, AlgHom.commutes, map_smul, map_mul, biLeftAction_ι,
    biLeftAction_ι, ckParavectorPoint_standardBasisVector_zero,
    ckParavectorPoint_standardBasisVector_succ, biLeft_one, mul_one, ← mul_assoc,
    biTwist_mul_biTwist, ckFueterZ, map_sub, map_smul, map_smul, biLeft_one]
  exact LinearMap.ext fun v => by simp [sub_eq_add_neg, Algebra.algebraMap_eq_smul_one]

theorem biRightAction_blockFueterVariable (p : Fin n) (x : EuclideanPoint (n + 1)) :
    biRightAction n (blockFueterVariable p x) = biRight n (ckFueterZ p x) := by
  rw [blockFueterVariable, map_add, AlgHom.commutes, map_smul, map_mul, biRightAction_ι,
    biRightAction_ι, ckParavectorPoint_standardBasisVector_zero,
    ckParavectorPoint_standardBasisVector_succ, biRight_one, mul_one, ← mul_assoc,
    biTwist_mul_biTwist, ckFueterZ, map_sub, map_smul, map_smul, biRight_one]
  exact LinearMap.ext fun v => by simp [sub_eq_add_neg, Algebra.algebraMap_eq_smul_one]

theorem biLeftAction_blockFueterWord {k : ℕ} (s : Fin k → Fin n) (x : EuclideanPoint (n + 1)) :
    biLeftAction n (blockFueterWord s x) = biLeft n (ckFueterProduct s x) := by
  induction k with
  | zero => simp [ckFueterProduct, biLeft_one]
  | succ k ih =>
    rw [← Fin.cons_self_tail s, blockFueterWord_cons, ckFueterProduct_cons, map_mul,
      biLeftAction_blockFueterVariable, ih, biLeft_mul]

theorem ckFueterProduct_cons_comp_rev {k : ℕ} (p : Fin n) (t : Fin k → Fin n)
    (x : EuclideanPoint (n + 1)) :
    ckFueterProduct ((Fin.cons p t : Fin (k + 1) → Fin n) ∘ Fin.rev) x =
      ckFueterProduct (t ∘ Fin.rev) x * ckFueterZ p x := by
  rw [ckFueterProduct, ckFueterProduct, List.ofFn_succ_last, List.prod_append]
  simp [Fin.rev_castSucc, Fin.rev_last]

theorem biRightAction_blockFueterWord {k : ℕ} (s : Fin k → Fin n) (x : EuclideanPoint (n + 1)) :
    biRightAction n (blockFueterWord s x) = biRight n (ckFueterProduct (s ∘ Fin.rev) x) := by
  induction k with
  | zero => simp [ckFueterProduct, biRight_one]
  | succ k ih =>
    rw [← Fin.cons_self_tail s, blockFueterWord_cons, map_mul,
      biRightAction_blockFueterVariable, ih, biRight_mul, ckFueterProduct_cons_comp_rev]

/-- **The mean of the ordered products** `ξ_{l∘σ}` over the permutations `σ`: the Fueter
polynomial of the word `l` [DSS92, II.3.3], `ν₁! ⋯ ν_m!` times the paper's `V_{(l)_r}`. -/
def ckFueterMean {r : ℕ} (l : Fin r → Fin n) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ((r.factorial : ℕ) : ℝ)⁻¹ • ∑ σ : Equiv.Perm (Fin r), ckFueterProduct (l ∘ σ) x

theorem biLeftAction_blockFueterPolynomial {k : ℕ} (s : Fin k → Fin n)
    (x : EuclideanPoint (n + 1)) :
    biLeftAction n (blockFueterPolynomial s x) = biLeft n (ckFueterMean s x) := by
  rw [blockFueterPolynomial, ckFueterMean, map_smul, map_smul, map_sum, map_sum]
  simp only [biLeftAction_blockFueterWord]

theorem biRightAction_blockFueterPolynomial {k : ℕ} (s : Fin k → Fin n)
    (x : EuclideanPoint (n + 1)) :
    biRightAction n (blockFueterPolynomial s x) = biRight n (ckFueterMean s x) := by
  rw [blockFueterPolynomial, ckFueterMean, map_smul, map_smul, map_sum, map_sum]
  simp only [biRightAction_blockFueterWord]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight Fin.revPerm) _ _ fun σ => ?_
  rfl

/-! ## The Taylor series about a point -/

/-- **The Taylor series of `f` about `z₀ = (x*, y*)`** [BPdom, §1.2, p. 3, and proof of
Proposition 2.8, p. 6]: `P_{r,s} f(x, y) = (1/(r! s!)) ∑_{l, h} V_l(x − x*) ∂_{x(l)} ∂_{y(h)} f(x*, y*)
V_h(y − y*)`, the sums over the words `l ∈ {1, …, m}^r`, `h ∈ {1, …, k}^s`, `V_l` the mean of the
products of Fueter's variables over the rearrangements of `l` (`ckFueterMean`). -/
def ckBiTaylorTerm (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (p : ℕ × ℕ)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ • ∑ l : Fin p.1 → Fin n, ∑ h : Fin p.2 → Fin n,
    ckFueterMean l (z.1 - z₀.1) * (ckBiDeriv l h f z₀ * ckFueterMean h (z.2 - z₀.2))

/-- **The Taylor series about `z₀` is the library's**: on a bi-ball `B(0, c) × B(0, c)` of
`Ω − z₀`, `P_{r,s} f(z) = (P_{r,s} f(z₀ + ·))(z − z₀)`, the terms of `CKBiregularSeries`. -/
theorem ckBiTaylorTerm_eq_biTerm (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {c : ℝ}
    (hc : 0 < c) (hball : euclideanBall 0 c ×ˢ euclideanBall 0 c ⊆ {w | z₀ + w ∈ Ω})
    (p : ℕ × ℕ) (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) :
    ckBiTaylorTerm f z₀ p z = biTerm (c / 2) (c / 2) (fun w => f (z₀ + w)) p (z - z₀) := by
  have hΩ' : IsOpen {w | z₀ + w ∈ Ω} := hΩ.preimage (continuous_const.add continuous_id)
  have hg := hf.comp_add hΩ z₀
  have hz₀ : z₀ ∈ Ω := by
    have h0 : (0 : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ∈
        euclideanBall 0 c ×ˢ euclideanBall 0 c := by
      simp [euclideanBall, euclideanNorm, euclideanNormSq, hc]
    simpa using hball h0
  have hS := isSeparatelyMonogenicPairOn_mono (isSeparatelyMonogenicPairOn_biSep hΩ' hg) hball
  have hC : ContinuousOn (biSep fun w => f (z₀ + w)) (euclideanBall 0 c ×ˢ euclideanBall 0 c) :=
    (continuousOn_biSep ((analyticOnNhd_of_isCKBiregular hΩ' hg).continuousOn)).mono hball
  rw [biTerm, sepTaylorTerm_eq_sum_blockFueterPolynomial_sepTaylorCoeff (by omega) (by omega)
    (biLeftAction n) (biRightAction n) hc hc hS hC]
  apply (𝔈 n).injective
  rw [LinearEquiv.apply_symm_apply, ckBiTaylorTerm, Prod.smul_fst, map_smul]
  congr 1
  rw [map_sum, Prod.fst_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_sum, Prod.fst_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sepTaylorCoeff_biSep_comp_add hΩ hf hz₀, biRightAction_blockFueterPolynomial,
    biLeftAction_blockFueterPolynomial, biRight_apply, biLeft_apply]
  rfl

/-! ## Proposition 2.8 -/

/-- Constants are biregular. -/
theorem isCKBiregular_const (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (c : EuclideanCliffordAlgebra n) : IsCKBiregular Ω fun _ => c := by
  have hp : ∀ (j : Fin (n + 1)) (x : EuclideanPoint (n + 1)),
      ckPartial j (fun _ : EuclideanPoint (n + 1) => c) x = 0 := fun j x => by
    simp [ckPartial]
  refine ⟨fun _ => contDiffOn_const, fun _ => contDiffOn_const, fun p _ => ?_, fun p _ => ?_⟩
  · simp [ckPointDirac, hp]
  · simp [ckPointRightDirac, hp]

theorem norm_ofCl_ckFueterProduct_mul {d : ℕ} (s : Fin d → Fin n) (x : EuclideanPoint (n + 1))
    (b : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl (ckFueterProduct s x * b)‖ =
      (∏ i, Real.sqrt (x 0 ^ 2 + x (s i).succ ^ 2)) * ‖CliffordSelf.ofCl b‖ := by
  induction d with
  | zero => simp [ckFueterProduct]
  | succ d ih =>
    rw [← Fin.cons_self_tail s, ckFueterProduct_cons, mul_assoc,
      ← ckParavectorPoint_ckFueterZPoint, norm_ofCl_ckParavectorPoint_mul, ih,
      euclideanNorm_ckFueterZPoint, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

theorem norm_ofCl_mul_ckFueterProduct {d : ℕ} (s : Fin d → Fin n) (x : EuclideanPoint (n + 1)) :
    ∀ b : EuclideanCliffordAlgebra n, ‖CliffordSelf.ofCl (b * ckFueterProduct s x)‖ =
      ‖CliffordSelf.ofCl b‖ * ∏ i, Real.sqrt (x 0 ^ 2 + x (s i).succ ^ 2) := by
  induction d with
  | zero => intro b; simp [ckFueterProduct]
  | succ d ih =>
    intro b
    rw [← Fin.cons_self_tail s, ckFueterProduct_cons, ← mul_assoc, ih,
      ← ckParavectorPoint_ckFueterZPoint, norm_ofCl_mul_ckParavectorPoint,
      euclideanNorm_ckFueterZPoint, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

theorem prod_sqrt_le_euclideanNorm_pow {d : ℕ} (s : Fin d → Fin n) (x : EuclideanPoint (n + 1)) :
    ∏ i, Real.sqrt (x 0 ^ 2 + x (s i).succ ^ 2) ≤ euclideanNorm x ^ d := by
  calc ∏ i, Real.sqrt (x 0 ^ 2 + x (s i).succ ^ 2) ≤ ∏ _i : Fin d, euclideanNorm x :=
        Finset.prod_le_prod₀ (fun i _ => Real.sqrt_nonneg _) fun i _ =>
          (le_ckFueterSupNorm x (s i)).trans (ckFueterSupNorm_le_euclideanNorm x)
    _ = euclideanNorm x ^ d := by simp

theorem norm_ofCl_ckFueterMean_mul_le {r : ℕ} (l : Fin r → Fin n) (x : EuclideanPoint (n + 1))
    (b : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl (ckFueterMean l x * b)‖ ≤ euclideanNorm x ^ r * ‖CliffordSelf.ofCl b‖ := by
  rw [ckFueterMean, smul_mul_assoc, Finset.sum_mul, ← ckOfClLE_apply, map_smul, map_sum,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hfac : (0 : ℝ) < ((r.factorial : ℕ) : ℝ) := by positivity
  calc ((r.factorial : ℕ) : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin r), ckOfClLE n (ckFueterProduct (l ∘ σ) x * b)‖
      ≤ ((r.factorial : ℕ) : ℝ)⁻¹ *
          ∑ _σ : Equiv.Perm (Fin r), euclideanNorm x ^ r * ‖CliffordSelf.ofCl b‖ := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [ckOfClLE_apply, norm_ofCl_ckFueterProduct_mul]
        exact mul_le_mul_of_nonneg_right (prod_sqrt_le_euclideanNorm_pow _ x) (norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp

theorem norm_ofCl_mul_ckFueterMean_le {r : ℕ} (l : Fin r → Fin n) (x : EuclideanPoint (n + 1))
    (b : EuclideanCliffordAlgebra n) :
    ‖CliffordSelf.ofCl (b * ckFueterMean l x)‖ ≤ ‖CliffordSelf.ofCl b‖ * euclideanNorm x ^ r := by
  rw [ckFueterMean, mul_smul_comm, Finset.mul_sum, ← ckOfClLE_apply, map_smul, map_sum,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hfac : (0 : ℝ) < ((r.factorial : ℕ) : ℝ) := by positivity
  calc ((r.factorial : ℕ) : ℝ)⁻¹ * ‖∑ σ : Equiv.Perm (Fin r), ckOfClLE n (b * ckFueterProduct (l ∘ σ) x)‖
      ≤ ((r.factorial : ℕ) : ℝ)⁻¹ *
          ∑ _σ : Equiv.Perm (Fin r), ‖CliffordSelf.ofCl b‖ * euclideanNorm x ^ r := by
        gcongr
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
        rw [ckOfClLE_apply, norm_ofCl_mul_ckFueterProduct]
        exact mul_le_mul_of_nonneg_left (prod_sqrt_le_euclideanNorm_pow _ x) (norm_nonneg _)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- The terms of the Taylor series about `z₀` from a bound on the coefficients. -/
theorem norm_ofCl_ckBiTaylorTerm_le
    (f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) (p : ℕ × ℕ)
    (z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) {B : ℝ}
    (hB : ∀ (l : Fin p.1 → Fin n) (h : Fin p.2 → Fin n),
      ‖CliffordSelf.ofCl (ckBiDeriv l h f z₀)‖ ≤ B) :
    ‖CliffordSelf.ofCl (ckBiTaylorTerm f z₀ p z)‖ ≤
      ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ p.1 * (n : ℝ) ^ p.2) *
        (euclideanNorm (z.1 - z₀.1) ^ p.1 * euclideanNorm (z.2 - z₀.2) ^ p.2 * B) := by
  rw [ckBiTaylorTerm, ← ckOfClLE_apply, map_smul, norm_smul, Real.norm_of_nonneg (by positivity),
    mul_assoc]
  gcongr
  have hterm : ∀ (l : Fin p.1 → Fin n) (h : Fin p.2 → Fin n),
      ‖ckOfClLE n (ckFueterMean l (z.1 - z₀.1) * (ckBiDeriv l h f z₀ *
        ckFueterMean h (z.2 - z₀.2)))‖ ≤
        euclideanNorm (z.1 - z₀.1) ^ p.1 * euclideanNorm (z.2 - z₀.2) ^ p.2 * B := by
    intro l h
    rw [ckOfClLE_apply]
    refine (norm_ofCl_ckFueterMean_mul_le l _ _).trans ?_
    have h1 := norm_ofCl_mul_ckFueterMean_le h (z.2 - z₀.2) (ckBiDeriv l h f z₀)
    have h2 := hB l h
    have hx := euclideanNorm_nonneg (z.1 - z₀.1)
    have hy := euclideanNorm_nonneg (z.2 - z₀.2)
    calc euclideanNorm (z.1 - z₀.1) ^ p.1 *
          ‖CliffordSelf.ofCl (ckBiDeriv l h f z₀ * ckFueterMean h (z.2 - z₀.2))‖
        ≤ euclideanNorm (z.1 - z₀.1) ^ p.1 * (B * euclideanNorm (z.2 - z₀.2) ^ p.2) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ = _ := by ring
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ l : Fin p.1 → Fin n, ‖∑ h : Fin p.2 → Fin n, ckOfClLE n (ckFueterMean l (z.1 - z₀.1) *
        (ckBiDeriv l h f z₀ * ckFueterMean h (z.2 - z₀.2)))‖
      ≤ ∑ _l : Fin p.1 → Fin n, ∑ _h : Fin p.2 → Fin n,
          euclideanNorm (z.1 - z₀.1) ^ p.1 * euclideanNorm (z.2 - z₀.2) ^ p.2 * B := by
        refine Finset.sum_le_sum fun l _ => ?_
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => hterm l h)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

/-- **Cauchy's estimates for the mixed derivatives**: if `|f|₀ ≤ M` on
`B̄(x', R) × B̄(y', R) ⊆ Ω`, then `|∂_{x(l)} ∂_{y(h)} f(x', y')|₀ ≤ C(n, r) C(n, s) R^{−r−s} M`. -/
theorem norm_ofCl_ckBiDeriv_le {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {x' y' : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hball : euclideanClosedBall x' R ×ˢ euclideanClosedBall y' R ⊆ Ω) {M : ℝ}
    (hM : ∀ z ∈ euclideanClosedBall x' R ×ˢ euclideanClosedBall y' R,
      ‖CliffordSelf.ofCl (f z)‖ ≤ M) {r s : ℕ} (l : Fin r → Fin n) (h : Fin s → Fin n) :
    ‖CliffordSelf.ofCl (ckBiDeriv l h f (x', y'))‖ ≤
      kernelDerivConstant n s * (R ^ s)⁻¹ * (kernelDerivConstant n r * (R ^ r)⁻¹ * M) := by
  have hD := isCKBiregular_ckBiPartialLeftWord hΩ (Fin.succ ∘ l) hf
  rw [ckBiDeriv, ckBiPartialRightWord_apply]
  have hx' : x' ∈ euclideanClosedBall x' R := by
    show euclideanNorm (x' - x') ≤ R
    rw [sub_self]; simpa [euclideanNorm, euclideanNormSq] using hR.le
  refine norm_ofCl_ckPartialWord_le_of_ckPointRightDirac hR (isOpen_slice_right hΩ x')
    (fun v hv => hball ⟨hx', hv⟩) (hD.2.1 x') (fun v hv => hD.2.2.2 (x', v) hv)
    (fun v hv => ?_) _
  rw [ckBiPartialLeftWord_apply]
  have hv' : v ∈ euclideanClosedBall y' R := le_of_eq hv
  refine norm_ofCl_ckPartialWord_le_of_ckPointDirac hR (isOpen_slice_left hΩ v)
    (fun u hu => hball ⟨hu, hv'⟩) (hf.1 v) (fun u hu => hf.2.2.1 (u, v) hu)
    (fun u hu => hM (u, v) ⟨le_of_eq hu, hv'⟩) _

/-- Choosing the radii in Proposition 2.8. -/
theorem exists_radii_of_lt {c ρ₀ : ℝ} (hc : 0 < c) (hρ₀ : 0 ≤ ρ₀) {D : ENNReal} (hD : 0 < D)
    (h : ENNReal.ofReal ρ₀ < ENNReal.ofReal c * D) :
    ∃ R R' : ℝ, 0 < R ∧ R < R' ∧ ρ₀ < c * R ∧ ENNReal.ofReal R' ≤ D := by
  rcases eq_or_ne D ⊤ with hDt | hDt
  · refine ⟨ρ₀ / c + 1, ρ₀ / c + 2, by positivity, by linarith, ?_, by rw [hDt]; exact le_top⟩
    rw [mul_add, mul_div_cancel₀ _ hc.ne']; linarith
  · set d := D.toReal
    have hd : 0 < d := ENNReal.toReal_pos hD.ne' hDt
    have hDd : D = ENNReal.ofReal d := (ENNReal.ofReal_toReal hDt).symm
    rw [hDd, ← ENNReal.ofReal_mul hc.le, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at h
    have h' : ρ₀ / c < d := by rwa [div_lt_iff₀ hc, mul_comm]
    refine ⟨(ρ₀ / c + d) / 2, ((ρ₀ / c + d) / 2 + d) / 2, by positivity, by linarith, ?_, ?_⟩
    · have : ρ₀ = c * (ρ₀ / c) := by field_simp
      nlinarith
    · rw [hDd]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **[BPdom, Proposition 2.8], p. 6**: for `f` biregular in `Ω`, `K ⊆ Ω` compact and
`(x*, y*) ∈ K̂_Ω`, the Taylor series of `f` about `(x*, y*)` converges normally in
`B(x*, δ_{Ω,m}(K)) × B(y*, δ_{Ω,k}(K))`, `δ_{Ω,m}(K) = δ_Ω(K)/(m(m+3))`: on each compact `L` there,
its terms have a summable bound. -/
theorem exists_summable_ckBiTaylorTerm_le (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)}
    (hz₀ : z₀ ∈ ckBiregularHull Ω K) {L : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    (hL : IsCompact L)
    (hLB : ∀ z ∈ L, ENNReal.ofReal (euclideanNorm (z.1 - z₀.1)) <
        ENNReal.ofReal (1 / ((n : ℝ) * (n + 3))) * biBallDistSet Ω K ∧
      ENNReal.ofReal (euclideanNorm (z.2 - z₀.2)) <
        ENNReal.ofReal (1 / ((n : ℝ) * (n + 3))) * biBallDistSet Ω K) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧ ∀ p, ∀ z ∈ L,
      ‖CliffordSelf.ofCl (ckBiTaylorTerm f z₀ p z)‖ ≤ M p := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set c : ℝ := 1 / ((n : ℝ) * (n + 3)) with hcdef
  have hc : 0 < c := by positivity
  -- `K` is not empty
  have hKne : K.Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have h1 := hz₀.2 _ ⟨fun _ => 1, isCKBiregular_const Ω 1, rfl⟩
    simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot, le_bot_iff] at h1
    have h1' : ‖CliffordSelf.ofCl (1 : EuclideanCliffordAlgebra n)‖ = 0 := by simpa using h1
    have h2 := norm_ofCl_one (n := n)
    rw [h1'] at h2
    exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2)).ne h2
  -- `δ_Ω(K) > 0`
  have hDpos : 0 < biBallDistSet Ω K := by
    obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hKne (continuous_biBallDist Ω).continuousOn
    refine lt_of_lt_of_le (biBallDist_pos hΩ (hKΩ hq)) (le_iInf₂ fun z hz => hmin hz)
  -- the radius of `L`
  obtain ⟨ρ₀, hρ₀, hρ₀L, hρ₀lt⟩ : ∃ ρ₀ : ℝ, 0 ≤ ρ₀ ∧
      (∀ z ∈ L, euclideanNorm (z.1 - z₀.1) ≤ ρ₀ ∧ euclideanNorm (z.2 - z₀.2) ≤ ρ₀) ∧
      ENNReal.ofReal ρ₀ < ENNReal.ofReal c * biBallDistSet Ω K := by
    rcases L.eq_empty_or_nonempty with he | hne
    · refine ⟨0, le_rfl, by simp [he], ?_⟩
      rw [ENNReal.ofReal_zero]
      exact ENNReal.mul_pos (by simpa using hc) hDpos.ne'
    obtain ⟨zm, hzm, hmax⟩ := hL.exists_isMaxOn hne
      ((continuous_euclideanNorm.comp (continuous_fst.sub continuous_const)).max
        (continuous_euclideanNorm.comp (continuous_snd.sub continuous_const))).continuousOn
    refine ⟨max (euclideanNorm (zm.1 - z₀.1)) (euclideanNorm (zm.2 - z₀.2)),
      le_max_of_le_left (euclideanNorm_nonneg _), fun z hz => ?_, ?_⟩
    · have := hmax hz
      exact ⟨(le_max_left _ _).trans this, (le_max_right _ _).trans this⟩
    · rcases le_total (euclideanNorm (zm.1 - z₀.1)) (euclideanNorm (zm.2 - z₀.2)) with h | h
      · rw [max_eq_right h]; exact (hLB zm hzm).2
      · rw [max_eq_left h]; exact (hLB zm hzm).1
  obtain ⟨R, R', hR, hRR', hρR, hR'⟩ := exists_radii_of_lt hc hρ₀ hDpos hρ₀lt
  -- the bi-balls about the points of `K`
  have hballK : ∀ q ∈ K, euclideanClosedBall q.1 R ×ˢ euclideanClosedBall q.2 R ⊆ Ω := by
    intro q hq
    have hq' : ENNReal.ofReal R' ≤ biBallDist Ω q :=
      hR'.trans (iInf₂_le (f := fun z (_ : z ∈ K) => biBallDist Ω z) q hq)
    refine Subset.trans ?_ (biBall_subset_iff_le_biBallDist.2 hq')
    exact fun z hz => ⟨lt_of_le_of_lt hz.1 hRR', lt_of_le_of_lt hz.2 hRR'⟩
  set KR := (fun pq : (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) ×
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)) => pq.1 + pq.2) ''
    (K ×ˢ (euclideanClosedBall 0 R ×ˢ euclideanClosedBall 0 R)) with hKR
  have hKRc : IsCompact KR := (hK.prod (isCompact_closedBiBall
    ((0 : EuclideanPoint (n + 1)), (0 : EuclideanPoint (n + 1))) R)).image (by fun_prop)
  have hmemKR : ∀ q ∈ K, ∀ z ∈ euclideanClosedBall q.1 R ×ˢ euclideanClosedBall q.2 R,
      z ∈ KR := by
    intro q hq z hz
    refine ⟨(q, z - q), ⟨hq, ?_, ?_⟩, by simp⟩
    · show euclideanNorm (z.1 - q.1 - 0) ≤ R; rw [sub_zero]; exact hz.1
    · show euclideanNorm (z.2 - q.2 - 0) ≤ R; rw [sub_zero]; exact hz.2
  have hKRΩ : KR ⊆ Ω := by
    rintro _ ⟨⟨q, w⟩, ⟨hq, hw⟩, rfl⟩
    refine hballK q hq ⟨?_, ?_⟩
    · show euclideanNorm (q.1 + w.1 - q.1) ≤ R
      rw [add_sub_cancel_left]; simpa [euclideanClosedBall] using hw.1
    · show euclideanNorm (q.2 + w.2 - q.2) ≤ R
      rw [add_sub_cancel_left]; simpa [euclideanClosedBall] using hw.2
  obtain ⟨M₀, hM₀⟩ := hKRc.exists_bound_of_continuousOn
    ((continuousOn_ofCl_of_isCKBiregular hΩ hf).mono hKRΩ)
  set M := max M₀ 0
  -- the coefficients at `z₀`
  have hcoef : ∀ (r s : ℕ) (l : Fin r → Fin n) (h : Fin s → Fin n),
      ‖CliffordSelf.ofCl (ckBiDeriv l h f z₀)‖ ≤
        kernelDerivConstant n s * (R ^ s)⁻¹ * (kernelDerivConstant n r * (R ^ r)⁻¹ * M) := by
    intro r s l h
    set B := kernelDerivConstant n s * (R ^ s)⁻¹ * (kernelDerivConstant n r * (R ^ r)⁻¹ * M)
    have hBK : ∀ q ∈ K, ‖CliffordSelf.ofCl (ckBiDeriv l h f q)‖ ≤ B := by
      intro q hq
      obtain ⟨x', y'⟩ := q
      exact norm_ofCl_ckBiDeriv_le hΩ hf hR (hballK _ hq)
        (fun z hz => (hM₀ z (hmemKR _ hq z hz)).trans (le_max_left _ _))
        l h
    have hB0 : 0 ≤ B := by
      have := kernelDerivConstant_pos n s; have := kernelDerivConstant_pos n r
      positivity
    have h1 := hz₀.2 _ ⟨ckBiDeriv l h f, isCKBiregular_ckBiDeriv hΩ hf l h, rfl⟩
    set B' : NNReal := ⟨B, hB0⟩
    have h2 : (⨆ q ∈ K, (‖CliffordSelf.ofCl (ckBiDeriv l h f q)‖₊ : ENNReal)) ≤ (B' : ENNReal) :=
      iSup₂_le fun q hq => by
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
        exact hBK q hq
    have h3 := h1.trans h2
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h3
    exact h3
  -- the bound
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = (ρ₀ + c * R) / 2 := ⟨_, rfl⟩
  have hρ : 0 < ρ := by rw [hρdef]; positivity
  have hρ₀ρ : ρ₀ ≤ ρ := by rw [hρdef]; linarith
  have ht : ρ / R < 1 / ((n : ℝ) * ((n : ℝ) + 3)) := by
    rw [div_lt_iff₀ hR, ← hcdef, hρdef]
    linarith
  have hs := summable_kernelDerivConstant_series hn (div_pos hρ hR) ht
  have hs0 : ∀ r : ℕ, 0 ≤ kernelDerivConstant n r * ((n : ℝ) ^ r / r.factorial) * (ρ / R) ^ r :=
    fun r => by have := kernelDerivConstant_pos n r; positivity
  refine ⟨fun p => (kernelDerivConstant n p.1 * ((n : ℝ) ^ p.1 / p.1.factorial) * (ρ / R) ^ p.1) *
    (kernelDerivConstant n p.2 * ((n : ℝ) ^ p.2 / p.2.factorial) * (ρ / R) ^ p.2) * M,
    ((hs.mul_of_nonneg hs hs0 hs0).mul_right M), fun p z hz => ?_⟩
  refine (norm_ofCl_ckBiTaylorTerm_le f z₀ p z (hcoef p.1 p.2)).trans ?_
  have hz1 := (hρ₀L z hz).1
  have hz2 := (hρ₀L z hz).2
  have hM0 : 0 ≤ M := le_max_right _ _
  have hC1 := kernelDerivConstant_pos n p.1
  have hC2 := kernelDerivConstant_pos n p.2
  calc ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ p.1 * (n : ℝ) ^ p.2) *
        (euclideanNorm (z.1 - z₀.1) ^ p.1 * euclideanNorm (z.2 - z₀.2) ^ p.2 *
          (kernelDerivConstant n p.2 * (R ^ p.2)⁻¹ * (kernelDerivConstant n p.1 * (R ^ p.1)⁻¹ * M)))
      ≤ ((p.1.factorial * p.2.factorial : ℕ) : ℝ)⁻¹ * ((n : ℝ) ^ p.1 * (n : ℝ) ^ p.2) *
        (ρ ^ p.1 * ρ ^ p.2 *
          (kernelDerivConstant n p.2 * (R ^ p.2)⁻¹ * (kernelDerivConstant n p.1 * (R ^ p.1)⁻¹ * M))) := by
        gcongr
        · exact hz1.trans hρ₀ρ
        · exact hz2.trans hρ₀ρ
    _ = _ := by
        push_cast
        rw [div_pow, div_pow]
        field_simp

/-! ## Theorem 2.9 -/

/-- The Taylor terms about `z₀ ∈ Ω` are biregular in `ℝ^{n+1} × ℝ^{n+1}` and sum to `f` in each
bi-ball `B(z₀, c) ⊆ Ω`. -/
theorem isCKBiregular_ckBiTaylorTerm_and_hasSum (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) {z₀ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1)} {c : ℝ}
    (hc : 0 < c) (hball : biBall z₀ c ⊆ Ω) :
    (∀ p, IsCKBiregular univ (ckBiTaylorTerm f z₀ p)) ∧
      ∀ z ∈ biBall z₀ c, HasSum (fun p => 𝔈 n (ckBiTaylorTerm f z₀ p z)) (𝔈 n (f z)) := by
  have hΩ' : IsOpen {w | z₀ + w ∈ Ω} := hΩ.preimage (continuous_const.add continuous_id)
  have hg := hf.comp_add hΩ z₀
  have hgc : ContinuousOn (fun w => 𝔈 n (f (z₀ + w))) {w | z₀ + w ∈ Ω} :=
    (analyticOnNhd_of_isCKBiregular hΩ' hg).continuousOn
  have hb : euclideanBall 0 c ×ˢ euclideanBall 0 c ⊆ {w | z₀ + w ∈ Ω} := by
    intro w hw
    refine hball ⟨?_, ?_⟩
    · show euclideanNorm (z₀.1 + w.1 - z₀.1) < c
      rw [add_sub_cancel_left]; simpa [euclideanBall] using hw.1
    · show euclideanNorm (z₀.2 + w.2 - z₀.2) < c
      rw [add_sub_cancel_left]; simpa [euclideanBall] using hw.2
  have heq : ∀ p, ckBiTaylorTerm f z₀ p =
      fun z => biTerm (c / 2) (c / 2) (fun w => f (z₀ + w)) p (-z₀ + z) := fun p => funext fun z => by
    rw [ckBiTaylorTerm_eq_biTerm hn hΩ hf hc hb, sub_eq_neg_add]
  refine ⟨fun p => ?_, fun z hz => ?_⟩
  · have := (isCKBiregular_biTerm hn hΩ' hg hgc hc hc hb p).comp_add isOpen_univ (-z₀)
    rw [heq p]
    simpa using this
  · have h := hasSum_biTerm hn hΩ' hg hgc hc hc hb hb (z := z - z₀) hz.1 hz.2
    simp only [add_sub_cancel] at h
    convert h using 2 with p
    rw [heq p, sub_eq_neg_add]

/-- **[BPdom, Theorem 2.9], p. 7**: every domain of biregularity is metrically convex w.r.t.
`δ_Ω`: otherwise some `(x*, y*) ∈ K̂_Ω` has `δ_Ω(x*, y*) < c_{m,k} δ_Ω(K)`, and with
`U₁ = B(x*, c_{m,k} δ_Ω(K)) × B(y*, c_{m,k} δ_Ω(K))`, `U₂ = B(x*, δ_Ω(x*, y*)) × B(y*, δ_Ω(x*, y*))`,
the Taylor series about `(x*, y*)` of each biregular `f` (Proposition 2.8) is biregular in `U₁` and
coincides with `f` on `U₂`. -/
theorem IsCKDomainOfBiregularity.isCKMetricallyConvex
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKDomainOfBiregularity Ω) : IsCKMetricallyConvex Ω := by
  intro K hKΩ hK
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ckMetricConstant]
  have hcm : ckMetricConstant n = 1 / ((n : ℝ) * (n + 3)) := min_self _
  set X := ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω K with hX
  by_contra hlt
  push Not at hlt
  obtain ⟨z₀, hz₀, hz₀lt⟩ : ∃ z₀ ∈ ckBiregularHull Ω K, biBallDist Ω z₀ < X := by
    simpa [biBallDistSet, iInf_lt_iff] using hlt
  have hz₀Ω : z₀ ∈ Ω := hz₀.1
  have hΩne : Ω ≠ univ := by
    rintro rfl
    have : biBallDist univ z₀ = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      rcases eq_zero_or_pos r with h0 | hr
      · simp [h0]
      · have := biBall_subset_iff_le_biBallDist.1 (subset_univ (biBall z₀ (r : ℝ)))
        simpa using this
    rw [this] at hz₀lt
    exact not_top_lt hz₀lt
  set d := (biBallDist Ω z₀).toReal with hd
  have hdtop : biBallDist Ω z₀ ≠ ⊤ := (biBallDist_lt_top hΩne z₀).ne
  have hd0 : 0 < d := ENNReal.toReal_pos (biBallDist_pos hΩ hz₀Ω).ne' hdtop
  have hU₂ : biBall z₀ d ⊆ Ω := biBall_toReal_biBallDist_subset hΩne z₀
  -- the radius of `U₁`
  obtain ⟨e, hde, he⟩ : ∃ e : ℝ, d < e ∧ ∀ r : ℝ, 0 ≤ r → r < e → ENNReal.ofReal r < X := by
    rcases eq_or_ne X ⊤ with hXt | hXt
    · exact ⟨d + 1, by linarith, fun r _ _ => by rw [hXt]; exact ENNReal.ofReal_lt_top⟩
    · refine ⟨X.toReal, ?_, fun r hr hre => ?_⟩
      · rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg hd0.le, ENNReal.ofReal_toReal hXt,
          hd, ENNReal.ofReal_toReal hdtop]
        exact hz₀lt
      · rw [← ENNReal.ofReal_toReal hXt]
        exact ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr |>.2 hre
  have he0 : 0 < e := hd0.trans hde
  have hU₁ : ¬ biBall z₀ e ⊆ Ω := fun hsub => by
    have h1 := biBall_subset_iff_le_biBallDist.1 hsub
    rw [← ENNReal.ofReal_toReal hdtop, ← hd] at h1
    exact absurd ((ENNReal.ofReal_le_ofReal_iff hd0.le).1 h1) (not_le.2 hde)
  refine h ⟨biBall z₀ e, biBall z₀ d, isOpen_biBall _ _,
    (convex_biBall _ _).isConnected ⟨z₀, mem_biBall_self he0⟩, isOpen_biBall _ _,
    (convex_biBall _ _).isConnected ⟨z₀, mem_biBall_self hd0⟩,
    fun p hp => ⟨hU₂ hp, biBall_subset_biBall hde.le hp⟩,
    fun heq => hU₁ (heq ▸ inter_subset_left), fun f hf => ?_⟩
  -- the Taylor series about `z₀`
  obtain ⟨hT, hsum⟩ := isCKBiregular_ckBiTaylorTerm_and_hasSum hn hΩ hf hd0 hU₂
  set E := Nat.pairEquiv.symm
  set T : ℕ → EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun i => ckBiTaylorTerm f z₀ (E i)
  have hUC : ∀ L ⊆ biBall z₀ e, IsCompact L → UniformCauchySeqOn
      (fun N p => 𝔈 n (∑ i ∈ Finset.range N, T i p)) atTop L := by
    intro L hL hLc
    have hcl : ∀ z ∈ L, ENNReal.ofReal (euclideanNorm (z.1 - z₀.1)) <
        ENNReal.ofReal (1 / ((n : ℝ) * (n + 3))) * biBallDistSet Ω K ∧
        ENNReal.ofReal (euclideanNorm (z.2 - z₀.2)) <
          ENNReal.ofReal (1 / ((n : ℝ) * (n + 3))) * biBallDistSet Ω K := fun z hz => by
      rw [← hcm]
      exact ⟨he _ (euclideanNorm_nonneg _) (hL hz).1, he _ (euclideanNorm_nonneg _) (hL hz).2⟩
    obtain ⟨M, hM, hMb⟩ := exists_summable_ckBiTaylorTerm_le hn hΩ hf hK hKΩ hz₀ hLc hcl
    have hT := tendstoUniformlyOn_tsum_nat (f := fun i p => 𝔈 n (T i p)) (s := L)
      ((E.summable_iff (f := M)).2 hM) fun i p hp =>
        (norm_coords_le_norm_ofCl _).trans (hMb (E i) p hp)
    simpa only [map_sum] using hT.uniformCauchySeqOn
  obtain ⟨F, hF, hlim⟩ := exists_isCKBiregular_tendstoLocallyUniformlyOn hn (isOpen_biBall z₀ e)
    (F := fun N p => ∑ i ∈ Finset.range N, T i p)
    (fun N => isCKBiregular_finset_sum (isOpen_biBall z₀ e) _ fun i _ =>
      (hT (E i)).mono (subset_univ _)) hUC
  refine ⟨F, hF, fun p hp => ?_⟩
  have h1 := hlim.tendsto_at (biBall_subset_biBall hde.le hp)
  have h2 : HasSum (fun i => 𝔈 n (T i p)) (𝔈 n (f p)) :=
    (E.hasSum_iff (f := fun q => 𝔈 n (ckBiTaylorTerm f z₀ q p))).2 (hsum p hp)
  have h3 := h2.tendsto_sum_nat
  simp only [← map_sum] at h3
  exact (𝔈 n).injective (tendsto_nhds_unique h1 h3)

/-! ## The hypercomplex variables, Proposition 2.6 (ii) and Theorem 2.14 -/

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-- `ξ_l = x_l e₀ − x₀ e_l` as a linear map. -/
def ckFueterZLinear (l : Fin n) : EuclideanPoint (n + 1) →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (LinearMap.proj l.succ).smulRight (1 : EuclideanCliffordAlgebra n) -
    (LinearMap.proj 0).smulRight (ιₙ (standardBasisVector l))

theorem ckFueterZLinear_apply (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ckFueterZLinear l x = ckFueterZ l x := rfl

theorem ckPartial_ckFueterZ (l : Fin n) (j : Fin (n + 1)) (x : EuclideanPoint (n + 1)) :
    ckPartial j (ckFueterZ l) x = ckFueterZ l (standardBasisVector j) := by
  set L := LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ ckFueterZLinear l)
  have hfun : (fun y => 𝔈 n (ckFueterZ l y)) = L := funext fun y => rfl
  rw [ckPartial, hfun, L.fderiv]
  simp [L, ckFueterZLinear_apply]

/-- **`ξ_l` is left monogenic** in `x`. -/
theorem ckPointDirac_ckFueterZ (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ckPointDirac (ckFueterZ l) x = 0 := by
  classical
  simp only [ckPointDirac, ckPartial_ckFueterZ, ckFueterZ, standardBasisVector]
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [Fin.succ_ne_zero, hk.symm])
    (by simp)]
  simp [Fin.succ_ne_zero]

/-- **`η_h` is right monogenic** in `y`. -/
theorem ckPointRightDirac_ckFueterZ (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (ckFueterZ l) x = 0 := by
  classical
  simp only [ckPointRightDirac, ckPartial_ckFueterZ, ckFueterZ, standardBasisVector]
  rw [Finset.sum_eq_single l (fun k _ hk => by simp [Fin.succ_ne_zero, hk.symm])
    (by simp)]
  simp [Fin.succ_ne_zero]

theorem contDiff_coords_ckFueterZ (l : Fin n) :
    ContDiff ℝ ∞ (fun y : EuclideanPoint (n + 1) => 𝔈 n (ckFueterZ l y)) :=
  (LinearMap.toContinuousLinearMap ((𝔈 n).toLinearMap ∘ₗ ckFueterZLinear l)).contDiff

/-- **The hypercomplex variable `ξ_l(x, y) = x_l e₀ − x₀ e_l` is biregular** [BPdom, p. 5]. -/
theorem isCKBiregular_ckFueterZ_fst (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (l : Fin n) : IsCKBiregular Ω fun z => ckFueterZ l z.1 := by
  refine ⟨fun y => (contDiff_coords_ckFueterZ l).contDiffOn.of_le (by simp),
    fun x => (contDiffOn_const (c := 𝔈 n (ckFueterZ l x))).congr fun y _ => rfl,
    fun p _ => ckPointDirac_ckFueterZ l p.1,
    fun p _ => ?_⟩
  exact (isCKBiregular_const Ω (ckFueterZ l p.1)).2.2.2 p (by trivial)

/-- **The hypercomplex variable `η_h(x, y) = y_h e₀ − y₀ e_h` is biregular** [BPdom, p. 5]. -/
theorem isCKBiregular_ckFueterZ_snd (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)))
    (l : Fin n) : IsCKBiregular Ω fun z => ckFueterZ l z.2 := by
  refine ⟨fun y => (contDiffOn_const (c := 𝔈 n (ckFueterZ l y))).congr fun x _ => rfl,
    fun x => (contDiff_coords_ckFueterZ l).contDiffOn.of_le (by simp), fun p _ => ?_,
    fun p _ => ckPointRightDirac_ckFueterZ l p.2⟩
  exact (isCKBiregular_const Ω (ckFueterZ l p.2)).2.2.1 p (by trivial)

/-- The coordinates of `x` are bounded by `|ξ_l(x)|₀`: `2^{n/2} |xᵢ| ≤ sup_l |ξ_l(x)|₀`, `n ≥ 1`. -/
theorem abs_apply_le_of_norm_ofCl_ckFueterZ_le (hn : 1 ≤ n) {x : EuclideanPoint (n + 1)}
    {A : ℝ} (hA : ∀ l : Fin n, ‖CliffordSelf.ofCl (ckFueterZ l x)‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A)
    (i : Fin (n + 1)) : |x i| ≤ A := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hl : ∀ l : Fin n, Real.sqrt (x 0 ^ 2 + x l.succ ^ 2) ≤ A := fun l => by
    have := hA l
    rw [← ckParavectorPoint_ckFueterZPoint, norm_ofCl_ckParavectorPoint,
      euclideanNorm_ckFueterZPoint] at this
    exact le_of_mul_le_mul_left this h2
  refine Fin.cases ?_ (fun l => ?_) i
  · have := hl ⟨0, hn⟩
    refine le_trans ?_ this
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x (Fin.succ ⟨0, hn⟩))])
  · refine le_trans ?_ (hl l)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (x 0)])

/-- **[BPdom, Proposition 2.6 (ii)], p. 5**: if `F` contains the hypercomplex variables `ξᵢ`,
`ηⱼ`, then `K̂(F)` is bounded for `K` compact, `n ≥ 1`. -/
theorem isBounded_familyConvexHull_of_ckFueterZ (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))}
    {F : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)}
    (hξ : ∀ l : Fin n, (fun z => ckFueterZ l z.1) ∈ F)
    (hη : ∀ l : Fin n, (fun z => ckFueterZ l z.2) ∈ F)
    {K : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hK : IsCompact K) :
    Bornology.IsBounded (familyConvexHull Ω ((fun f p => CliffordSelf.ofCl (f p)) '' F) K) := by
  obtain ⟨A₀, hA₀⟩ := hK.exists_bound_of_continuousOn
    ((continuous_euclideanNorm.comp continuous_fst).max
      (continuous_euclideanNorm.comp continuous_snd)).continuousOn
  set A := max A₀ 0
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  have hKb : ∀ q ∈ K, ∀ l : Fin n,
      ‖CliffordSelf.ofCl (ckFueterZ l q.1)‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A ∧
        ‖CliffordSelf.ofCl (ckFueterZ l q.2)‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A := by
    intro q hq l
    have hq' : max (euclideanNorm q.1) (euclideanNorm q.2) ≤ A₀ := by
      have := hA₀ q hq
      simp only [Function.comp_apply] at this
      rwa [Real.norm_of_nonneg (le_max_of_le_left (euclideanNorm_nonneg _))] at this
    rw [← ckParavectorPoint_ckFueterZPoint, ← ckParavectorPoint_ckFueterZPoint,
      norm_ofCl_ckParavectorPoint, norm_ofCl_ckParavectorPoint, euclideanNorm_ckFueterZPoint,
      euclideanNorm_ckFueterZPoint]
    refine ⟨mul_le_mul_of_nonneg_left ?_ h2, mul_le_mul_of_nonneg_left ?_ h2⟩
    · refine ((le_ckFueterSupNorm _ l).trans (ckFueterSupNorm_le_euclideanNorm _)).trans ?_
      exact ((le_max_left _ _).trans hq').trans (le_max_left _ _)
    · refine ((le_ckFueterSupNorm _ l).trans (ckFueterSupNorm_le_euclideanNorm _)).trans ?_
      exact ((le_max_right _ _).trans hq').trans (le_max_left _ _)
  have hhull : ∀ z ∈ familyConvexHull Ω ((fun f p => CliffordSelf.ofCl (f p)) '' F) K,
      ∀ l : Fin n, ‖CliffordSelf.ofCl (ckFueterZ l z.1)‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A ∧
        ‖CliffordSelf.ofCl (ckFueterZ l z.2)‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A := by
    intro z hz l
    have hB0 : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A := mul_nonneg h2 (le_max_right _ _)
    have key : ∀ φ : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → CliffordSelf n,
        φ ∈ (fun f p => CliffordSelf.ofCl (f p)) '' F →
          (∀ q ∈ K, ‖φ q‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A) →
            ‖φ z‖ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * A := by
      intro φ hφ hφK
      set B : NNReal := ⟨_, hB0⟩
      have h1 := hz.2 φ hφ
      have h3 : (⨆ q ∈ K, (‖φ q‖₊ : ENNReal)) ≤ (B : ENNReal) := iSup₂_le fun q hq => by
        rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]; exact hφK q hq
      have h4 := h1.trans h3
      rwa [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm] at h4
    exact ⟨key (fun p => CliffordSelf.ofCl (ckFueterZ l p.1)) ⟨_, hξ l, rfl⟩
        fun q hq => (hKb q hq l).1,
      key (fun p => CliffordSelf.ofCl (ckFueterZ l p.2)) ⟨_, hη l, rfl⟩
        fun q hq => (hKb q hq l).2⟩
  refine isBounded_iff_forall_norm_le.2 ⟨A, fun z hz => ?_⟩
  refine norm_prod_le_iff.2 ⟨(pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_,
    (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_⟩
  · rw [Real.norm_eq_abs]
    exact abs_apply_le_of_norm_ofCl_ckFueterZ_le hn (fun l => (hhull z hz l).1) i
  · rw [Real.norm_eq_abs]
    exact abs_apply_le_of_norm_ofCl_ckFueterZ_le hn (fun l => (hhull z hz l).2) i

/-- The biregular hull of the empty set is empty: `1` is biregular. -/
theorem ckBiregularHull_empty (Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))) :
    ckBiregularHull Ω ∅ = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun z hz => ?_
  have h1 := hz.2 _ ⟨fun _ => 1, isCKBiregular_const Ω 1, rfl⟩
  simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot, le_bot_iff] at h1
  have h1' : ‖CliffordSelf.ofCl (1 : EuclideanCliffordAlgebra n)‖ = 0 := by simpa using h1
  have h2 := norm_ofCl_one (n := n)
  rw [h1'] at h2
  exact (by positivity : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) / 2)).ne h2

/-- **[BPdom, Theorem 2.14], p. 8**, `n ≥ 1`: a domain which satisfies the strong continuity
principle w.r.t. `δ_Ω` is biregularly convex: `K̂_Ω` is bounded and relatively closed in `Ω`, and a
sequence of `K̂_Ω` tending to a boundary point `q` would give, with `S_ν = {z_ν}`, `T_ν = K`,
`0 < c_{m,k} δ_Ω(K) ≤ δ_Ω(z_ν) → δ_Ω(q) = 0`. -/
theorem IsCKStrongContinuityPrinciple.isCKBiregularlyConvex (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (h : IsCKStrongContinuityPrinciple Ω) : IsCKBiregularlyConvex Ω := by
  intro K hKΩ hK
  set H := ckBiregularHull Ω K with hH
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [hH, ckBiregularHull_empty]; exact isCompact_empty
  have hbdd : Bornology.IsBounded H :=
    isBounded_familyConvexHull_of_ckFueterZ hn (fun l => isCKBiregular_ckFueterZ_fst Ω l)
      (fun l => isCKBiregular_ckFueterZ_snd Ω l) hK
  have hrel : ∀ q ∈ Ω, q ∈ closure H → q ∈ H := fun q hq hcl =>
    familyConvexHull_of_mem_closure hΩ (fun φ hφ => by
      obtain ⟨f, hf, rfl⟩ := hφ
      exact continuousOn_ofCl_of_isCKBiregular hΩ hf) hq hcl
  have hclc : IsCompact (closure H) := hbdd.isCompact_closure
  suffices hcl : closure H ⊆ H from
    hclc.of_isClosed_subset (isClosed_of_closure_subset hcl) subset_closure
  intro q hq
  by_cases hqΩ : q ∈ Ω
  · exact hrel q hqΩ hq
  exfalso
  -- `δ_Ω(K) > 0`
  have hDpos : 0 < biBallDistSet Ω K := by
    obtain ⟨q', hq', hmin⟩ := hK.exists_isMinOn hKne (continuous_biBallDist Ω).continuousOn
    exact lt_of_lt_of_le (biBallDist_pos hΩ (hKΩ hq')) (le_iInf₂ fun z hz => hmin hz)
  have hcpos : 0 < ckMetricConstant n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [ckMetricConstant, min_self]; positivity
  obtain ⟨u, huH, hu⟩ := mem_closure_iff_seq_limit.1 hq
  have hscp : ∀ ν, ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω K ≤
      biBallDist Ω (u ν) := by
    intro ν
    have huΩ : u ν ∈ Ω := (huH ν).1
    have := h {u ν} K (singleton_subset_iff.2 huΩ) hKΩ (fun f hf => ?_)
      ⟨insert (u ν) K, hK.insert _, insert_subset huΩ hKΩ, by simp⟩
    · simpa [biBallDistSet] using this
    · refine le_antisymm (iSup₂_mono' fun p hp => ⟨p, Or.inr hp, le_rfl⟩) (iSup₂_le ?_)
      rintro p (rfl | hp)
      · exact (huH ν).2 _ ⟨f, hf, rfl⟩
      · exact le_iSup₂ (f := fun p (_ : p ∈ K) => (‖CliffordSelf.ofCl (f p)‖₊ : ENNReal)) p hp
  have hlim : Tendsto (fun ν => biBallDist Ω (u ν)) atTop (𝓝 0) := by
    have h0 : biBallDist Ω q = 0 := by
      have := biBallDist_le_of_notMem (z := q) hqΩ
      simpa [euclideanNorm, euclideanNormSq] using this
    rw [← h0]
    exact ((continuous_biBallDist Ω).tendsto q).comp hu
  have hle : ENNReal.ofReal (ckMetricConstant n) * biBallDistSet Ω K ≤ 0 :=
    ge_of_tendsto' hlim hscp
  rw [nonpos_iff_eq_zero, mul_eq_zero] at hle
  rcases hle with h0 | h0
  · exact (ENNReal.ofReal_pos.2 hcpos).ne' h0
  · exact hDpos.ne' h0

end CliffordAnalysis
