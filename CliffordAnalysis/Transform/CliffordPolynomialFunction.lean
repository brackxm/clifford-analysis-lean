/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordHeavisideAxial

/-!
# `ℂ_m`-valued polynomials against the Dirac operator on Schwartz functions

The `ℂ_m`-valued polynomial functions of degree `≤ d` on `ℝᵐ` (`clifPolyFun m d`), the `ℂ`-span of
`x ↦ f(x) v` with `f` a real polynomial of degree `≤ d` (`IsPolyDegLE`) and `v ∈ ℂ_m`, are closed under the
operations of Clifford analysis: multiplication by a coordinate and by the vector variable `x` (degree `+1`),
left and right multiplication by constants, the Hermitian conjugation, and the partial derivatives (degree `−1`).
Against a Schwartz function `Φ` they integrate by parts through the Dirac operator,

`∫ g(x) ∂^n Φ(x) dx = 0` for `deg g < n` (`integral_clifPolyFun_mul_dirac_pow_eq_zero`),

the Clifford–Stokes argument of the orthogonality relations and vanishing moments of [BDeSDeSS08, Theorem 1, §5]:
`[g]∂^{d+1} = 0` for `g` of degree `d`.  In particular `∫ xʲ ∂ⁿΦ = 0` for `j < n` (`integral_vecPow_mul_dirac_pow`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory SchwartzMap
open scoped RealInnerProductSpace LineDeriv ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m

/-- A real polynomial of degree `≤ d` lies in the span of the coordinate monomials of length `≤ d`. -/
theorem _root_.ClassicalAnalysis.IsPolyDegLE.mem_polyBelow {d : ℕ} {f : E → ℝ} (h : IsPolyDegLE d f) : f ∈ polyBelow m (d + 1) := by
  induction h with
  | const d c =>
    have : (fun _ : E => c) = c • coordMonomial ([] : List (Fin m)) := by
      funext x; simp [coordMonomial_nil]
    rw [this]
    exact (polyBelow m (d + 1)).smul_mem c (coordMonomial_mem_polyBelow (by simp))
  | add _ _ ih1 ih2 => exact (polyBelow m _).add_mem ih1 ih2
  | @inner_mul d f a _ ih =>
    have e : (fun x => ⟪x, a⟫ * f x) = ∑ j, a j • fun x => x j * f x := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
        conj_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    exact Submodule.sum_mem _ fun j _ => (polyBelow m _).smul_mem _ (coord_mul_mem_polyBelow j ih)

variable (m) in
/-- **The `ℂ_m`-valued polynomials of degree `≤ d`**: the span of `x ↦ f(x) v`, `f` real of degree `≤ d`. -/
def clifPolyFun (d : ℕ) : Submodule ℂ (E → V) :=
  Submodule.span ℂ {g | ∃ (f : E → ℝ) (v : V), IsPolyDegLE d f ∧ g = fun x => (f x : ℂ) • v}

theorem mem_clifPolyFun_of {d : ℕ} {f : E → ℝ} (hf : IsPolyDegLE d f) (v : V) :
    (fun x => (f x : ℂ) • v) ∈ clifPolyFun m d :=
  Submodule.subset_span ⟨f, v, hf, rfl⟩

theorem clifPolyFun_mono {d e : ℕ} (h : d ≤ e) : clifPolyFun m d ≤ clifPolyFun m e :=
  Submodule.span_mono fun _ ⟨f, v, hf, hg⟩ => ⟨f, v, hf.mono h, hg⟩

/-- Constants are polynomials of every degree. -/
theorem const_mem_clifPolyFun (d : ℕ) (v : V) : (fun _ : E => v) ∈ clifPolyFun m d := by
  have := mem_clifPolyFun_of (IsPolyDegLE.const d 1 : IsPolyDegLE d fun _ : E => (1 : ℝ)) v
  simpa using this

/-- A span induction principle: a property of the generators `f v` that passes to sums and complex multiples. -/
theorem clifPolyFun_induction {d : ℕ} {p : (E → V) → Prop}
    (hgen : ∀ (f : E → ℝ) (v : V), IsPolyDegLE d f → p fun x => (f x : ℂ) • v)
    (h0 : p fun _ => 0) (hadd : ∀ g h, p g → p h → p fun x => g x + h x)
    (hsmul : ∀ (c : ℂ) g, p g → p fun x => c • g x)
    {g : E → V} (hg : g ∈ clifPolyFun m d) : p g := by
  induction hg using Submodule.span_induction with
  | mem g hg => obtain ⟨f, v, hf, rfl⟩ := hg; exact hgen f v hf
  | zero => exact h0
  | add g h _ _ ihg ihh => exact hadd g h ihg ihh
  | smul c g _ ih => exact hsmul c g ih

theorem sum_mem_clifPolyFun' {d : ℕ} {ι : Type*} (s : Finset ι) {F : ι → E → V}
    (h : ∀ i ∈ s, F i ∈ clifPolyFun m d) : (fun x => ∑ i ∈ s, F i x) ∈ clifPolyFun m d := by
  have := Submodule.sum_mem (clifPolyFun m d) h
  convert this using 1
  funext x
  simp [Finset.sum_apply]

theorem zero_mem_clifPolyFun' (d : ℕ) : (fun _ : E => (0 : V)) ∈ clifPolyFun m d :=
  (clifPolyFun m d).zero_mem

theorem add_mem_clifPolyFun' {d : ℕ} {g h : E → V} (hg : g ∈ clifPolyFun m d) (hh : h ∈ clifPolyFun m d) :
    (fun x => g x + h x) ∈ clifPolyFun m d :=
  (clifPolyFun m d).add_mem hg hh

theorem smul_mem_clifPolyFun' {d : ℕ} (c : ℂ) {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => c • g x) ∈ clifPolyFun m d :=
  (clifPolyFun m d).smul_mem c hg

/-- Applying a `ℂ`-linear map pointwise preserves the degree. -/
theorem clm_comp_mem_clifPolyFun {d : ℕ} (L : V →L[ℂ] V) {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => L (g x)) ∈ clifPolyFun m d := by
  refine clifPolyFun_induction (p := fun g => (fun x => L (g x)) ∈ clifPolyFun m d) (fun f v hf => ?_)
    ?_ (fun g h hg hh => ?_) (fun c g hg => ?_) hg
  · simpa using mem_clifPolyFun_of hf (L v)
  · simpa using zero_mem_clifPolyFun' (m := m) d
  · simpa using add_mem_clifPolyFun' hg hh
  · simpa using smul_mem_clifPolyFun' c hg

/-- Multiplication by a coordinate raises the degree by one. -/
theorem coord_smul_mem_clifPolyFun {d : ℕ} (j : Fin m) {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => ((x j : ℝ) : ℂ) • g x) ∈ clifPolyFun m (d + 1) := by
  refine clifPolyFun_induction (p := fun g => (fun x => ((x j : ℝ) : ℂ) • g x) ∈ clifPolyFun m (d + 1))
    (fun f v hf => ?_) ?_ (fun g h hg hh => ?_) (fun c g hg => ?_) hg
  · have h := mem_clifPolyFun_of (hf.inner_mul (EuclideanSpace.single j 1)) v
    convert h using 2 with x
    rw [smul_smul, inner_unitVec]; push_cast; rfl
  · simpa using zero_mem_clifPolyFun' (m := m) (d + 1)
  · simpa [smul_add] using add_mem_clifPolyFun' hg hh
  · simpa [smul_comm c] using smul_mem_clifPolyFun' c hg

/-- Multiplication by the vector variable `x` raises the degree by one. -/
theorem vec_mul_mem_clifPolyFun {d : ℕ} {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => cliffordCoordMul (cliffordVecCL m x) (g x)) ∈ clifPolyFun m (d + 1) := by
  have e : (fun x => cliffordCoordMul (cliffordVecCL m x) (g x)) =
      ∑ j : Fin m, fun x => ((x j : ℝ) : ℂ) • cliffordMulC (euclideanCliffordGenerator j) (g x) := by
    funext x
    rw [cliffordVecCL_eq_sum, cliffordCoordMul_sum_left, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [cliffordCoordMul_smul_left, cliffordCoordMul_cliffordC_left]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    coord_smul_mem_clifPolyFun j (clm_comp_mem_clifPolyFun (cliffordMulC (euclideanCliffordGenerator j)) hg)

/-- Left multiplication by a constant preserves the degree. -/
theorem const_mul_mem_clifPolyFun {d : ℕ} (w : V) {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => cliffordCoordMul w (g x)) ∈ clifPolyFun m d :=
  clm_comp_mem_clifPolyFun (cliffordCoordMulL m w) hg

/-- Right multiplication by a constant preserves the degree. -/
theorem mul_const_mem_clifPolyFun {d : ℕ} (w : V) {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => cliffordCoordMul (g x) w) ∈ clifPolyFun m d :=
  clm_comp_mem_clifPolyFun ((cliffordCoordMulL m).flip w) hg

/-- **The Hermitian conjugate** of a polynomial is a polynomial of the same degree. -/
theorem dagger_mem_clifPolyFun {d : ℕ} {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => cliffordDagger m (g x)) ∈ clifPolyFun m d := by
  refine clifPolyFun_induction (p := fun g => (fun x => cliffordDagger m (g x)) ∈ clifPolyFun m d)
    (fun f v hf => ?_) ?_ (fun g h hg hh => ?_) (fun c g hg => ?_) hg
  · convert mem_clifPolyFun_of hf (cliffordDagger m v) using 2 with x
    rw [cliffordDagger_smul, Complex.conj_ofReal]
  · simpa using zero_mem_clifPolyFun' (m := m) d
  · simpa using add_mem_clifPolyFun' hg hh
  · convert smul_mem_clifPolyFun' (starRingEnd ℂ c) hg using 2 with x
    simp [cliffordDagger_smul]

/-- `ι(x)ʲ` in `ℂ_m` is a polynomial of degree `j`. -/
theorem vecPow_mem_clifPolyFun (j : ℕ) :
    (fun x : E => cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ j)) ∈
      clifPolyFun m j := by
  induction j with
  | zero => simpa using const_mem_clifPolyFun (m := m) 0 (cliffordC m 1)
  | succ j ih =>
    convert vec_mul_mem_clifPolyFun ih using 2 with x
    rw [pow_succ', cliffordVecCL_apply, euclideanVec, cliffordCoordMul_cliffordC]

/-- Polynomials are smooth. -/
theorem contDiff_of_mem_clifPolyFun {d : ℕ} {g : E → V} (hg : g ∈ clifPolyFun m d) :
    ContDiff ℝ ∞ g := by
  refine clifPolyFun_induction (p := fun g => ContDiff ℝ ∞ g) (fun f v hf => ?_) contDiff_const
    (fun g h hg hh => hg.add hh) (fun c g hg => hg.const_smul c) hg
  exact (Complex.ofRealCLM.contDiff.comp (hf.hasTemperateGrowth.1)).smul contDiff_const

/-- **A partial derivative lowers the degree by one**. -/
theorem fderiv_apply_mem_clifPolyFun {d : ℕ} (u : E) {g : E → V} (hg : g ∈ clifPolyFun m d) :
    (fun x => fderiv ℝ g x u) ∈ clifPolyFun m (d - 1) := by
  suffices h : ContDiff ℝ ∞ g ∧ (fun x => fderiv ℝ g x u) ∈ clifPolyFun m (d - 1) from h.2
  refine clifPolyFun_induction (p := fun g => ContDiff ℝ ∞ g ∧ (fun x => fderiv ℝ g x u) ∈ clifPolyFun m (d - 1))
    (fun f v hf => ⟨contDiff_of_mem_clifPolyFun (mem_clifPolyFun_of hf v), ?_⟩) ⟨contDiff_const, ?_⟩
    (fun g h hg hh => ⟨hg.1.add hh.1, ?_⟩) (fun c g hg => ⟨hg.1.const_smul c, ?_⟩) hg
  · have hd : ∀ x, fderiv ℝ (fun x => (f x : ℂ) • v) x u = ((fderiv ℝ f x u : ℝ) : ℂ) • v := fun x => by
      have hfd := (hf.differentiable x).hasFDerivAt
      have h := ((Complex.ofRealCLM.hasFDerivAt.comp x hfd).smul_const v).fderiv
      rw [show (fun x => (f x : ℂ) • v) = fun y => (Complex.ofRealCLM ∘ f) y • v from rfl, h]; simp
    simp_rw [hd]
    exact mem_clifPolyFun_of (hf.fderiv_apply u) v
  · simpa using zero_mem_clifPolyFun' (m := m) (d - 1)
  · have e : (fun x => fderiv ℝ (fun y => g y + h y) x u) = fun x => fderiv ℝ g x u + fderiv ℝ h x u := by
      funext x
      rw [fderiv_fun_add (hg.1.differentiable (by simp) x) (hh.1.differentiable (by simp) x)]; rfl
    rw [e]; exact add_mem_clifPolyFun' hg.2 hh.2
  · have e : (fun x => fderiv ℝ (fun y => c • g y) x u) = fun x => c • fderiv ℝ g x u := by
      funext x
      rw [fderiv_fun_const_smul (hg.1.differentiable (by simp) x)]; rfl
    rw [e]; exact smul_mem_clifPolyFun' c hg.2

/-- The derivative of a generator: `∂_u (f v) = (∂_u f) v`. -/
theorem fderiv_ofReal_smul_apply {f : E → ℝ} (hf : Differentiable ℝ f) (v : V) (x u : E) :
    fderiv ℝ (fun x => (f x : ℂ) • v) x u = ((fderiv ℝ f x u : ℝ) : ℂ) • v := by
  have hfd := (hf x).hasFDerivAt
  have h := ((Complex.ofRealCLM.hasFDerivAt.comp x hfd).smul_const v).fderiv
  rw [show (fun x => (f x : ℂ) • v) = fun y => (Complex.ofRealCLM ∘ f) y • v from rfl, h]; simp

/-- A polynomial of degree `0` has vanishing derivatives. -/
theorem fderiv_eq_zero_of_mem_clifPolyFun_zero {g : E → V} (hg : g ∈ clifPolyFun m 0) (x u : E) :
    fderiv ℝ g x u = 0 := by
  suffices h : ContDiff ℝ ∞ g ∧ ∀ x, fderiv ℝ g x u = 0 from h.2 x
  refine clifPolyFun_induction (p := fun g => ContDiff ℝ ∞ g ∧ ∀ x, fderiv ℝ g x u = 0)
    (fun f v hf => ⟨contDiff_of_mem_clifPolyFun (mem_clifPolyFun_of hf v), fun x => ?_⟩)
    ⟨contDiff_const, fun x => by simp⟩
    (fun g h hg hh => ⟨hg.1.add hh.1, fun x => ?_⟩) (fun c g hg => ⟨hg.1.const_smul c, fun x => ?_⟩) hg
  · obtain ⟨c, hc⟩ := hf.exists_eq_const_of_zero
    have : (fun x => (f x : ℂ) • v) = fun _ => (c : ℂ) • v := funext fun y => by rw [hc]
    rw [this]; simp
  · rw [fderiv_fun_add (hg.1.differentiable (by simp) x) (hh.1.differentiable (by simp) x)]
    simp [hg.2 x, hh.2 x]
  · rw [fderiv_fun_const_smul (hg.1.differentiable (by simp) x)]
    simp [hg.2 x]

/-! ## Integration by parts against Schwartz functions -/

/-- **A polynomial times a Schwartz function is integrable**. -/
theorem integrable_cliffordCoordMul_of_mem_clifPolyFun {d : ℕ} {g : E → V} (hg : g ∈ clifPolyFun m d)
    (Φ : CliffordSchwartz m) : Integrable fun x => cliffordCoordMul (g x) (Φ x) := by
  refine clifPolyFun_induction (p := fun g => Integrable fun x => cliffordCoordMul (g x) (Φ x))
    (fun f v hf => ?_) (by simp [cliffordCoordMul])
    (fun g h hg hh => by
      have := hg.add hh
      convert this using 1
      funext x
      simp [cliffordCoordMul_add_left])
    (fun c g hg => by
      have := hg.smul c
      convert this using 1
      funext x
      simp [cliffordCoordMul_smul_left]) hg
  have h := integrable_smul_of_mem_polyBelow hf.mem_polyBelow (postcompCLM (cliffordCoordMulL m v) Φ)
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [postcompCLM_apply, cliffordCoordMulL_apply]
  rw [cliffordCoordMul_smul_left, Complex.coe_smul]

/-- `∫ ∂_u Ψ = 0` for a Schwartz `Ψ` with values in `ℂ_m`. -/
theorem integral_lineDerivOp_clifford_eq_zero (Ψ : CliffordSchwartz m) (u : E) : ∫ x, (∂_{u} Ψ) x = 0 := by
  have h := integral_smul_lineDerivOp_eq_neg (r := 0) (q := fun _ : E => (1 : ℝ)) (q' := fun _ => 0)
    (by simpa [coordMonomial_nil] using coordMonomial_mem_polyBelow (m := m) (w := []) (r := 1) (by simp))
    (polyBelow m 0).zero_mem (fun x => by
      change HasDerivAt (fun t : ℝ => (1 : ℝ)) 0 0
      exact hasDerivAt_const _ _) Ψ (v := u)
  simpa using h

/-- **One integration by parts**: `∫ g ∂Φ = −∫ g' Φ` with `g' = ∑ᵢ (∂ᵢg) eᵢ` (the right Dirac operator of `g`). -/
theorem integral_cliffordCoordMul_dirac_eq_neg {d : ℕ} {g : E → V} (hg : g ∈ clifPolyFun m d)
    (Φ : CliffordSchwartz m) :
    ∫ x, cliffordCoordMul (g x) ((schwartzDiracWeyl m).dirac Φ x) =
      -∫ x, cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ g x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x) := by
  suffices h : g ∈ clifPolyFun m d ∧ ∫ x, cliffordCoordMul (g x) ((schwartzDiracWeyl m).dirac Φ x) =
      -∫ x, cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ g x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x) from h.2
  refine clifPolyFun_induction (p := fun g => g ∈ clifPolyFun m d ∧
      ∫ x, cliffordCoordMul (g x) ((schwartzDiracWeyl m).dirac Φ x) =
      -∫ x, cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ g x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x))
    (fun f v hf => ⟨mem_clifPolyFun_of hf v, ?_⟩) ⟨zero_mem_clifPolyFun' d, by simp [cliffordCoordMul]⟩
    (fun g h hg hh => ⟨add_mem_clifPolyFun' hg.1 hh.1, ?_⟩)
    (fun c g hg => ⟨smul_mem_clifPolyFun' c hg.1, ?_⟩) hg
  · -- the generator `f v`
    set L : Fin m → V →L[ℂ] V := fun i => (cliffordCoordMulL m v).comp (cliffordMulC (euclideanCliffordGenerator i))
    have hL : ∀ i w, L i w = cliffordCoordMul (cliffordCoordMul v (cliffordC m (euclideanCliffordGenerator i))) w :=
      fun i w => by
        simp only [L, ContinuousLinearMap.comp_apply, cliffordCoordMulL_apply]
        rw [← cliffordCoordMul_cliffordC_left, cliffordCoordMul_assoc]
    have hfd := hf.differentiable
    have hint : ∀ i, Integrable fun x => f x • (∂_{unitVec i} (postcompCLM (L i) Φ)) x := fun i =>
      integrable_smul_of_mem_polyBelow hf.mem_polyBelow _
    have hint' : ∀ i, Integrable fun x => fderiv ℝ f x (unitVec i) • (postcompCLM (L i) Φ) x := fun i =>
      integrable_smul_of_mem_polyBelow (hf.fderiv_apply _).mem_polyBelow _
    have e1 : (fun x => cliffordCoordMul ((f x : ℂ) • v) ((schwartzDiracWeyl m).dirac Φ x)) =
        fun x => ∑ i, f x • (∂_{unitVec i} (postcompCLM (L i) Φ)) x := by
      funext x
      rw [CliffordAnalysis.schwartzDirac_apply, cliffordCoordMul_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [lineDerivOp_postcompCLM, postcompCLM_apply, cliffordCoordMul_smul_left, Complex.coe_smul]
      rfl
    have e2 : (fun x => cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ (fun x => (f x : ℂ) • v) x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x)) =
        fun x => ∑ i, fderiv ℝ f x (unitVec i) • (postcompCLM (L i) Φ) x := by
      funext x
      rw [cliffordCoordMul_sum_left]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_ofReal_smul_apply hfd, postcompCLM_apply, hL, cliffordCoordMul_smul_left,
        cliffordCoordMul_smul_left, Complex.coe_smul]
    rw [e1, e2, integral_finsetSum _ fun i _ => hint i, integral_finsetSum _ fun i _ => hint' i,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfp : f ∈ polyBelow m (d + 1) := hf.mem_polyBelow
    rcases d with _ | d
    · obtain ⟨c, hc⟩ := hf.exists_eq_const_of_zero
      have hf0 : f = fun _ => c := funext hc
      subst hf0
      have h0 : ∀ a : E, fderiv ℝ (fun _ : E => c) a = 0 := fun a => fderiv_const_apply c
      simp only [h0, zero_apply, zero_smul, integral_zero, neg_zero]
      rw [integral_smul, integral_lineDerivOp_clifford_eq_zero, smul_zero]
    · exact integral_smul_lineDerivOp_eq_neg hfp (hf.fderiv_apply _).mem_polyBelow
        (fun x => ((hfd x).hasFDerivAt).hasLineDerivAt _) _
  · have hgd := (contDiff_of_mem_clifPolyFun hg.1).differentiable (by simp)
    have hhd := (contDiff_of_mem_clifPolyFun hh.1).differentiable (by simp)
    have e : ∀ x, cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ (fun y => g y + h y) x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x) =
        cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ g x (unitVec i))
          (cliffordC m (euclideanCliffordGenerator i))) (Φ x) +
        cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ h x (unitVec i))
          (cliffordC m (euclideanCliffordGenerator i))) (Φ x) := fun x => by
      rw [← cliffordCoordMul_add_left, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_fun_add (hgd x) (hhd x), add_apply, cliffordCoordMul_add_left]
    have hg' := fun i => fderiv_apply_mem_clifPolyFun (unitVec i) hg.1
    have hh' := fun i => fderiv_apply_mem_clifPolyFun (unitVec i) hh.1
    have ig : Integrable fun x => cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ g x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x) :=
      integrable_cliffordCoordMul_of_mem_clifPolyFun (sum_mem_clifPolyFun' _ fun i _ =>
        mul_const_mem_clifPolyFun _ (hg' i)) Φ
    have ih : Integrable fun x => cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ h x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x) :=
      integrable_cliffordCoordMul_of_mem_clifPolyFun (sum_mem_clifPolyFun' _ fun i _ =>
        mul_const_mem_clifPolyFun _ (hh' i)) Φ
    have e0 : (fun x => cliffordCoordMul (g x + h x) ((schwartzDiracWeyl m).dirac Φ x)) =
        fun x => cliffordCoordMul (g x) ((schwartzDiracWeyl m).dirac Φ x) +
          cliffordCoordMul (h x) ((schwartzDiracWeyl m).dirac Φ x) :=
      funext fun x => cliffordCoordMul_add_left _ _ _
    rw [e0, funext e]
    rw [integral_add (integrable_cliffordCoordMul_of_mem_clifPolyFun hg.1 _)
      (integrable_cliffordCoordMul_of_mem_clifPolyFun hh.1 _), integral_add ig ih, hg.2, hh.2, neg_add]
  · have hgd := (contDiff_of_mem_clifPolyFun hg.1).differentiable (by simp)
    have e0 : (fun x => cliffordCoordMul (c • g x) ((schwartzDiracWeyl m).dirac Φ x)) =
        fun x => c • cliffordCoordMul (g x) ((schwartzDiracWeyl m).dirac Φ x) :=
      funext fun x => cliffordCoordMul_smul_left _ _ _
    have e1 : (fun x => cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ (fun y => c • g y) x (unitVec i))
        (cliffordC m (euclideanCliffordGenerator i))) (Φ x)) =
        fun x => c • cliffordCoordMul (∑ i, cliffordCoordMul (fderiv ℝ g x (unitVec i))
          (cliffordC m (euclideanCliffordGenerator i))) (Φ x) := funext fun x => by
      rw [← cliffordCoordMul_smul_left, Finset.smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [fderiv_fun_const_smul (hgd x), smul_apply, cliffordCoordMul_smul_left]
    rw [e0, e1, integral_smul, integral_smul, hg.2, smul_neg]

/-- **The Clifford–Stokes argument**: `∫ g ∂ⁿΦ = 0` for a polynomial `g` of degree `< n` and `Φ` Schwartz. -/
theorem integral_clifPolyFun_mul_dirac_pow_eq_zero {d n : ℕ} (hdn : d < n) {g : E → V}
    (hg : g ∈ clifPolyFun m d) (Φ : CliffordSchwartz m) :
    ∫ x, cliffordCoordMul (g x) (((schwartzDiracWeyl m).dirac ^ n) Φ x) = 0 := by
  induction d generalizing n g with
  | zero =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', mul_apply_eq_comp, integral_cliffordCoordMul_dirac_eq_neg hg]
    simp [fderiv_eq_zero_of_mem_clifPolyFun_zero hg, cliffordCoordMul]
  | succ d ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [pow_succ', mul_apply_eq_comp, integral_cliffordCoordMul_dirac_eq_neg hg,
      ih (by omega) (sum_mem_clifPolyFun' _ fun i _ =>
        mul_const_mem_clifPolyFun _ (fderiv_apply_mem_clifPolyFun (unitVec i) hg)), neg_zero]

/-- **Vanishing moments**: `∫ xʲ ∂ⁿΦ(x) dx = 0` for `j < n` and `Φ` Schwartz. -/
theorem integral_vecPow_mul_dirac_pow {j n : ℕ} (hjn : j < n) (Φ : CliffordSchwartz m) :
    ∫ x, cliffordCoordMul (cliffordC m (CliffordAlgebra.ι (euclideanQuadraticForm m) (WithLp.ofLp x) ^ j))
      (((schwartzDiracWeyl m).dirac ^ n) Φ x) = 0 :=
  integral_clifPolyFun_mul_dirac_pow_eq_zero hjn (vecPow_mem_clifPolyFun j) Φ

end CliffordAnalysis
