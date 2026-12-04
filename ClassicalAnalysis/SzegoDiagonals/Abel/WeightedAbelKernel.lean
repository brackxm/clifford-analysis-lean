/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
SPDX-License-Identifier: Apache-2.0
-/

module

public import ClassicalAnalysis.SzegoDiagonals.Variation.ReproducingDifferentiation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

/-!
# Radial Euler words

The radial Euler shift `r f'(r) + c f(r)` of a function of the radius and its finite
words, their smoothness, linearity and action on the monomials `rᵈ`, and the ambient
versions on `ℝ × Q` that commute with freezing the second variable. These are the
Clifford-free part of the weighted Abel kernels of the Szegő diagonal companion; the
identification of the weighted Abel operators is in
`CliffordAnalysis.Hardy.SzegoDiagonals.Abel.WeightedAbelKernel`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace ClassicalAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel

/-- The open interval `(0, 1)` of interior Abel radii. -/
abbrev U := Set.Ioo (0 : ℝ) 1

section RadialWords

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The radial Euler shift `r f'(r) + c f(r)` of a function of the radius `r`. -/
def radialShift (c : ℝ) (f : ℝ → E) (r : ℝ) : E :=
  r • deriv f r + c • f r

/-- Head is the outermost radial Euler shift. -/
def radialWord : List ℝ → (ℝ → E) → ℝ → E
  | [], f => f
  | c::w, f => radialShift c (radialWord w f)

theorem smooth_radialShift {O : Set ℝ} (hO : IsOpen O) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f O) (c : ℝ) :
    ContDiffOn ℝ ∞ (radialShift c f) O :=
  (contDiffOn_id.smul (hf.deriv_of_isOpen hO (by simp))).add (hf.const_smul c)

theorem smooth_radialWord {O : Set ℝ} (hO : IsOpen O) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f O) (w : List ℝ) :
    ContDiffOn ℝ ∞ (radialWord w f) O := by
  induction w with
  | nil => exact hf
  | cons c w ih => exact smooth_radialShift hO ih c

theorem radialWord_zero (w : List ℝ) :
    radialWord w (fun _ : ℝ => (0 : E)) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons c w ih => funext r; simp [radialWord,radialShift,ih]

theorem radialWord_congr_on {O : Set ℝ} (hO : IsOpen O) {f g : ℝ → E}
    (h : EqOn f g O) (w : List ℝ) : EqOn (radialWord w f) (radialWord w g) O := by
  induction w with
  | nil => exact h
  | cons c w ih =>
      intro r hr
      have he : radialWord w f =ᶠ[𝓝 r] radialWord w g :=
        by
          filter_upwards [hO.mem_nhds hr] with t ht
          exact ih ht
      change r • deriv (radialWord w f) r + c • radialWord w f r =
        r • deriv (radialWord w g) r + c • radialWord w g r
      rw [he.deriv_eq,ih hr]

/-- A fixed bounded linear map commutes with every genuine radial
Euler shift, and hence with every finite word of them. -/
theorem radialWord_clm {O : Set ℝ} (hO : IsOpen O) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f O) (L : E →L[ℝ] F) (w : List ℝ) :
    EqOn (radialWord w (fun r => L (f r))) (fun r => L (radialWord w f r)) O := by
  induction w with
  | nil => intro r hr; rfl
  | cons c w ih =>
      intro r hr
      have he : radialWord w (fun r => L (f r)) =ᶠ[𝓝 r]
          (fun r => L (radialWord w f r)) :=
        by
          filter_upwards [hO.mem_nhds hr] with t ht
          exact ih ht
      have hd := ((smooth_radialWord hO hf w).contDiffAt
        (hO.mem_nhds hr)).differentiableAt (by simp)
      have hder := (L.hasFDerivAt.comp_hasDerivAt r hd.hasDerivAt).deriv
      change deriv (fun t => L (radialWord w f t)) r =
        L (deriv (radialWord w f) r) at hder
      change r • deriv (radialWord w (fun r => L (f r))) r +
        c • radialWord w (fun r => L (f r)) r = L (radialShift c (radialWord w f) r)
      rw [he.deriv_eq,hder,ih hr]
      simp only [radialShift,map_add,map_smul]

/-- A finite family of fixed bounded linear maps may be summed before
taking any radial word. This differentiates the common varying input
once, preserving the original list multiplicities. -/
theorem radialWord_list_sum_clm {O : Set ℝ} (hO : IsOpen O)
    {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f O)
    (Ls : List (E →L[ℝ] F)) (w : List ℝ) :
    EqOn (radialWord w (fun r => (Ls.map (fun L => L (f r))).sum))
      (fun r => (Ls.map (fun L => L (radialWord w f r))).sum) O := by
  have he (v : E) : Ls.sum v = (Ls.map (fun L => L v)).sum := by
    induction Ls with
    | nil => simp
    | cons L Ls ih =>
        simp only [List.sum_cons, List.map_cons, add_apply, ih]
  simpa only [he] using radialWord_clm hO hf Ls.sum w

/-- The eigenvalue `∏_{c ∈ w} (d + c)` of the radial word `w` on the monomial `r ^ d`. -/
def wordWeight (w : List ℝ) (d : ℕ) : ℝ :=
  (w.map (fun c => (d : ℝ)+c)).prod

theorem radialShift_pow_smul (c : ℝ) (d : ℕ) (v : E) {r : ℝ} (_hr : r ≠ 0) :
    radialShift c (fun t : ℝ => t^d • v) r = (((d : ℝ)+c)*r^d) • v := by
  have hd := ((hasDerivAt_pow d r).smul_const v).deriv
  rw [radialShift,hd,smul_smul,smul_smul,← add_smul]
  congr 1
  cases d with
  | zero => simp
  | succ d => simp only [Nat.succ_sub_one,Nat.cast_succ,pow_succ]; ring

theorem radialWord_pow_smul (w : List ℝ) (d : ℕ) (v : E) :
    EqOn (radialWord w (fun t : ℝ => t^d • v))
      (fun t => (wordWeight w d*t^d) • v) U := by
  induction w with
  | nil => intro r hr; simp [radialWord,wordWeight]
  | cons c w ih =>
      intro r hr
      have he := radialWord_congr_on isOpen_Ioo ih [c] hr
      change radialShift c (radialWord w (fun t : ℝ => t^d • v)) r =
        radialShift c (fun t : ℝ => (wordWeight w d*t^d) • v) r at he
      change radialShift c (radialWord w (fun t : ℝ => t^d • v)) r = _
      rw [he]
      have hf : (fun t : ℝ => (wordWeight w d*t^d) • v) =
          fun t : ℝ => t^d • (wordWeight w d • v) := by
        funext t
        rw [smul_smul,mul_comm]
      rw [hf,radialShift_pow_smul c d _ hr.1.ne',smul_smul]
      simp only [wordWeight,List.map_cons,List.prod_cons]
      congr 1
      ring

/-- Ambient partial radial shift, with the geometric data fixed.
The domain will include the separated boundary radius. -/
def ambientRadialShift {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (c : ℝ) (K : ℝ × Q → E) (z : ℝ × Q) : E :=
  z.1 • fderiv ℝ K z (1,0) + c • K z

/-- The radial word `w` of Euler shifts applied in the radius variable of a kernel on
`ℝ × Q`; the head of `w` is the outermost shift. -/
def ambientRadialWord {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] :
    List ℝ → (ℝ × Q → E) → ℝ × Q → E
  | [], K => K
  | c::w, K => ambientRadialShift c (ambientRadialWord w K)

theorem smooth_ambientRadialWord {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : Set (ℝ × Q)} (hW : IsOpen W) {K : ℝ × Q → E}
    (hK : ContDiffOn ℝ ∞ K W) (w : List ℝ) :
    ContDiffOn ℝ ∞ (ambientRadialWord w K) W := by
  induction w with
  | nil => exact hK
  | cons c w ih =>
      change ContDiffOn ℝ ∞ (ambientRadialShift c (ambientRadialWord w K)) W
      have hd := (ih.fderiv_of_isOpen hW (by simp : (∞ : ℕ∞ω)+1 ≤ ∞)).clm_apply
        (contDiffOn_const (c := ((1,0) : ℝ × Q)))
      exact (contDiffOn_fst.smul hd).add (ih.const_smul c)

theorem ambientRadialWord_slice {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {W : Set (ℝ × Q)} (hW : IsOpen W) {K : ℝ × Q → E}
    (hK : ContDiffOn ℝ ∞ K W) (q : Q) (w : List ℝ) :
    EqOn (radialWord w (fun r => K (r,q)))
      (fun r => ambientRadialWord w K (r,q)) {r | (r,q) ∈ W} := by
  let O : Set ℝ := {r | (r,q) ∈ W}
  have hO : IsOpen O := hW.preimage (continuous_id.prodMk continuous_const)
  induction w with
  | nil => intro r hr; rfl
  | cons c w ih =>
      intro r hr
      have he : radialWord w (fun r => K (r,q)) =ᶠ[𝓝 r]
          (fun t => ambientRadialWord w K (t,q)) :=
        by
          filter_upwards [hO.mem_nhds hr] with t ht
          exact ih ht
      have hd := ((smooth_ambientRadialWord hW hK w).contDiffAt
        (hW.mem_nhds hr)).differentiableAt (by simp)
      have hc := hd.hasFDerivAt.comp r (hasFDerivAt_prodMk_left (𝕜 := ℝ) r q)
      have hder : deriv (fun t => ambientRadialWord w K (t,q)) r =
          fderiv ℝ (ambientRadialWord w K) (r,q) (1,0) := by
        rw [← fderiv_apply_one_eq_deriv]
        change (fderiv ℝ (ambientRadialWord w K ∘ fun e => (e,q)) r) 1 = _
        rw [hc.fderiv] ; rfl
      change r • deriv (radialWord w (fun t => K (t,q))) r +
        c • radialWord w (fun t => K (t,q)) r =
        r • fderiv ℝ (ambientRadialWord w K) (r,q) (1,0) +
          c • ambientRadialWord w K (r,q)
      rw [he.deriv_eq,hder,ih hr]

end RadialWords

end ClassicalAnalysis.SzegoDiagonals.ExistingWeightedAbelKernel
