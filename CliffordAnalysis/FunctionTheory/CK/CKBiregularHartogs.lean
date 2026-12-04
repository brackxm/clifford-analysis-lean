/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBiregularAnalytic
public import CliffordAnalysis.Harmonic.Complexification
public import ClassicalAnalysis.Subharmonic.Hartogs
public import ClassicalAnalysis.Subharmonic.Lelong
public import ClassicalAnalysis.Subharmonic.Polydisc
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The Hartogs theorem for biregular functions

[BP84, Theorem 2.4]: a biregular function is real-analytic
(`analyticOnNhd_of_isCKBiregular`), for every `n`.  For `n ≥ 1` the theorem reduces to local
boundedness (`exists_nhds_bound_of_isCKBiregular`, `locallyBounded_of_isCKBiregular`) by the
weak Hartogs theorem [BP84, Theorem 2.2]; the bound follows [Bom17], specialised to biregular
functions, with Lelong's lemma for `[−1, 1]` proved through the arcsine potential
(`ClassicalAnalysis.lelong_interval`, [Lel61]).  For `n = 0` a biregular function is
separately locally constant, hence locally constant.

* **Harmonic `x`-derivatives** (`laplacianRight_iteratedFDeriv_eq_zero`): for `G` smooth on an open `W ⊆ E × E` with
  vanishing `y`-Laplacian, the `x`-derivatives `D^k G(·)(v₁, 0, …, v_k, 0)` have vanishing
  `y`-Laplacian too; by induction on `k`, Schwarz's theorem letting `∂_{(w, 0)}` pass through
  `Δ_y`.  The `k`-th derivative of a slice `x ↦ G(x, y)` is that of `G` along `(vᵢ, 0)`
  (`iteratedFDeriv_slice_left`).
* **The core** (`exists_bound_of_separatelyHarmonic_box`): `u` smooth and bounded on a box
  `B(x', δ) × B(b, 2r)`, harmonic in `x` on a fixed ball `B(a, 4r)` and in `y` on `B(b, 2r)`.  The
  normalised Taylor coefficients `c_α(y) = ∂_x^α u(x', y)/α!` are harmonic in `y`, as above; the Cauchy
  estimates give `|c_α| ≤ M (2eN/δ)^{|α|}` uniformly and `|c_α(y)| ≤ M(y) (eN/2r)^{|α|}` pointwise.
  Complexified (`ClassicalAnalysis.exists_analyticOnNhd_complexify`) on a polydisc about `b`,
  `φ_k = k⁻¹ maxLog (−kL) ‖(c̃_α)_{|α| = k}‖` is subharmonic in each variable, bounded above, with
  `limsup φ_k ≤ A = log(eN/2r)` at the real points; the floor `−kL`, `L > −A`, keeps the `limsup`
  at `A` rather than at `0`.  Lelong's lemma on a product of ellipses (`ClassicalAnalysis.lelong_polyEllipse`) and
  Hartogs' lemma on a polydisc give `φ_k ≤ A + log 2` uniformly near `b` for `k ≥ k₀`, so the Taylor series of
  `u(·, y)` at `x'` is bounded on `B(x', r/(2eN²))`, a radius free of `δ` and of the bound.
* **Local boundedness** (`exists_nhds_bound_of_separatelyHarmonic`): Baire's theorem in `x` on a small ball about
  `a` finds the box, and the core gives a neighbourhood of `(a, b)`; it is stated for any
  separately harmonic function that is smooth on the boxes where it is bounded, which Theorem 2.2
  supplies for biregular functions.
* **The case `n = 0`** (`analyticOnNhd_of_isCKBiregular_zero`): for `n = 0`, `D = ∂/∂x₀`.

## Deviations from the source

[BP84] proves Theorem 2.4 from Siciak's theorem on separately analytic functions (Lemma 2.3,
p. 12, cited to Hervé and not proved): the extension property on product intervals gives
real-analyticity directly.  Here only local boundedness is proved, after [Bom17], and
real-analyticity comes from [BP84, Theorem 2.2]; the several-variable pluripotential theory of
Siciak's theorem is replaced by Lelong's lemma for an interval, iterated one coordinate at a time.

See the reference keys in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Metric InnerProductSpace Laplacian
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

section Slices

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The derivative of the slice `x ↦ G(x, y)` along `w` is that of `G` along `(w, 0)`. -/
theorem fderiv_slice_left_apply {G : E × E → F} {x y : E} (hG : DifferentiableAt ℝ G (x, y))
    (w : E) : fderiv ℝ (fun x' => G (x', y)) x w = fderiv ℝ G (x, y) (w, 0) := by
  have h := (hG.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)).fderiv
  rw [show (fun x' => G (x', y)) = G ∘ fun x' => (x', y) from rfl, h]
  simp

/-- `p ↦ D^k G(p)(u)` is differentiable where `G` is smooth. -/
theorem differentiableAt_iteratedFDeriv_apply {G : E × E → F} {p : E × E}
    (hG : ContDiffAt ℝ ∞ G p) (k : ℕ) (u : Fin k → E × E) :
    DifferentiableAt ℝ (fun q => iteratedFDeriv ℝ k G q u) p :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E × E) F u).differentiableAt.comp p
    (hG.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _))

/-- `p ↦ D^k G(p)(u)` is smooth where `G` is smooth. -/
theorem contDiffAt_iteratedFDeriv_apply {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {G : E' → F} {p : E'} (hG : ContDiffAt ℝ ∞ G p) (k : ℕ) (u : Fin k → E') :
    ContDiffAt ℝ ∞ (fun q => iteratedFDeriv ℝ k G q u) p := by
  have h := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => E') F u).contDiff.contDiffAt.comp p
    (hG.iteratedFDeriv_right (i := k) (m := ∞) (by simp))
  exact h

/-- The `k`-th derivative of the slice `x ↦ G(x, y)` is that of `G` along `(vᵢ, 0)`. -/
theorem iteratedFDeriv_slice_left {W : Set (E × E)} (hW : IsOpen W) {G : E × E → F}
    (hG : ContDiffOn ℝ ∞ G W) (k : ℕ) :
    ∀ {x y : E}, (x, y) ∈ W → ∀ v : Fin k → E,
      iteratedFDeriv ℝ k (fun x' => G (x', y)) x v = iteratedFDeriv ℝ k G (x, y) fun i => (v i, 0) := by
  induction k with
  | zero => intro x y _ v; simp
  | succ k ih =>
    intro x y hxy v
    have hsl : IsOpen {x' | (x', y) ∈ W} := hW.preimage (continuous_id.prodMk continuous_const)
    have hGs : ContDiffAt ℝ ∞ (fun x' => G (x', y)) x :=
      ((hG.contDiffAt (hW.mem_nhds hxy)).comp x (contDiffAt_id.prodMk contDiffAt_const))
    have hGa : ContDiffAt ℝ ∞ G (x, y) := hG.contDiffAt (hW.mem_nhds hxy)
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_succ_apply_left,
      ← fderiv_continuousMultilinear_apply_const_apply
        (hGs.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)),
      ← fderiv_continuousMultilinear_apply_const_apply
        (hGa.differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _))]
    have hev : (fun x' => iteratedFDeriv ℝ k (fun x'' => G (x'', y)) x' (Fin.tail v)) =ᶠ[𝓝 x]
        fun x' => iteratedFDeriv ℝ k G (x', y) fun i => (Fin.tail v i, 0) := by
      filter_upwards [hsl.mem_nhds hxy] with x' hx'
      exact ih hx' _
    rw [hev.fderiv_eq, fderiv_slice_left_apply (differentiableAt_iteratedFDeriv_apply hGa k _)]
    rfl

theorem fderiv_apply_const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : E × E → (E × E →L[ℝ] V)} {p : E × E} (h : DifferentiableAt ℝ Ψ p) (a v : E × E) :
    fderiv ℝ (fun q => Ψ q a) p v = fderiv ℝ Ψ p v a := by
  rw [fderiv_clm_apply h (differentiableAt_const a)]
  simp

theorem fderiv_apply_const_apply₂ {Ψ : E × E → (E × E →L[ℝ] E × E →L[ℝ] ℝ)} {p : E × E}
    (h : DifferentiableAt ℝ Ψ p) (a c v : E × E) :
    fderiv ℝ (fun q => Ψ q a c) p v = fderiv ℝ Ψ p v a c := by
  rw [fderiv_apply_const_apply (h.clm_apply (differentiableAt_const a)),
    fderiv_apply_const_apply h]

end Slices

section Auxiliary

open ClassicalAnalysis

theorem maxLog_le_iff {b x c : ℝ} : maxLog b x ≤ c ↔ b ≤ c ∧ x ≤ Real.exp c := by
  unfold maxLog
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left (Real.exp_pos b)), max_le_iff,
    Real.exp_le_exp]

theorem norm_le_of_mem_ellipse_two {z : ℂ} (hz : z ∈ ellipse 2) : ‖z‖ ≤ 5 / 4 := by
  simp only [ellipse, joukowskiRadius, mem_ofPred_eq] at hz
  set s := (‖z - 1‖ + ‖z + 1‖) / 2
  have hzs : ‖z‖ ≤ s := by
    have := norm_add_le (z - 1) (z + 1)
    rw [show z - 1 + (z + 1) = 2 * z by ring, norm_mul, Complex.norm_two] at this
    simp only [s]; linarith
  refine hzs.trans (not_lt.1 fun hs => ?_)
  have h1 : 3 / 4 < √(s ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  linarith

theorem mem_ellipse_two_of_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) : z ∈ ellipse 2 := by
  simp only [ellipse, joukowskiRadius, mem_ofPred_eq]
  set s := (‖z - 1‖ + ‖z + 1‖) / 2
  have h1 : ‖z - 1‖ ≤ ‖z‖ + 1 := by simpa using norm_sub_le z 1
  have h2 : ‖z + 1‖ ≤ ‖z‖ + 1 := by simpa using norm_add_le z 1
  have hs : s ≤ 5 / 4 := by simp only [s]; linarith
  have hs0 : 0 ≤ s := by positivity
  have h3 : √(s ^ 2 - 1) ≤ 3 / 4 := by
    rw [Real.sqrt_le_iff]; constructor <;> nlinarith
  linarith

variable {N : ℕ}

theorem abs_apply_le_norm_euclidean (y : EuclideanSpace ℝ (Fin N)) (j : Fin N) : |y j| ≤ ‖y‖ := by
  have := PiLp.norm_apply_le y j
  simpa using this

theorem norm_le_of_abs_le_euclidean {y : EuclideanSpace ℝ (Fin N)} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ j, |y j| ≤ c) : ‖y‖ ≤ N * c := by
  rw [EuclideanSpace.norm_eq]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc √(∑ j, ‖y j‖ ^ 2) ≤ √(∑ _j : Fin N, c ^ 2) := by
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (h j) 2
    _ = √(N : ℝ) * c := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.sqrt_mul hN, Real.sqrt_sq hc]
    _ ≤ N * c := by
        refine mul_le_mul_of_nonneg_right ?_ hc
        rcases Nat.eq_zero_or_pos N with h0 | h0
        · simp [h0]
        · calc √(N : ℝ) ≤ √(N : ℝ) * √(N : ℝ) :=
                le_mul_of_one_le_right (Real.sqrt_nonneg _)
                  (Real.one_le_sqrt.2 (by exact_mod_cast h0))
            _ = N := Real.mul_self_sqrt hN

/-- A multilinear form on `ℝ^N` at `(h, …, h)` is at most `(N |h|)^k` times the largest of its
values on the basis vectors. -/
theorem abs_apply_const_le {k : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin N)) ℝ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ i : Fin k → Fin N, |T fun j => EuclideanSpace.single (i j) 1| ≤ C)
    (h : EuclideanSpace ℝ (Fin N)) : |T fun _ => h| ≤ (N * ‖h‖) ^ k * C := by
  have hh : h = ∑ l, h l • EuclideanSpace.single l (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have hexp : (T fun _ => h) = ∑ r : Fin k → Fin N,
      (∏ j, h (r j)) * T fun j => EuclideanSpace.single (r j) 1 := by
    conv_lhs => rw [hh]
    rw [T.map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [T.map_smul_univ, smul_eq_mul]
  rw [hexp]
  calc |∑ r : Fin k → Fin N, (∏ j, h (r j)) * T fun j => EuclideanSpace.single (r j) 1|
      ≤ ∑ r : Fin k → Fin N, (∏ j, |h (r j)|) * C := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        rw [abs_mul, Finset.abs_prod]
        exact mul_le_mul_of_nonneg_left (hC r) (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    _ = (∑ l, |h l|) ^ k * C := by
        rw [← Finset.sum_mul]
        congr 1
        rw [← Fin.prod_const, Fintype.prod_sum (fun (_ : Fin k) l => |h l|)]
    _ ≤ (N * ‖h‖) ^ k * C := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
          abs_nonneg _) ?_ k) hC0
        calc ∑ l, |h l| ≤ ∑ _l : Fin N, ‖h‖ :=
              Finset.sum_le_sum fun l _ => abs_apply_le_norm_euclidean h l
          _ = N * ‖h‖ := by simp

/-- `k^k ≤ e^k k!`, in the form the Cauchy estimates need. -/
theorem inv_factorial_mul_pow_le (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (k.factorial : ℝ)⁻¹ * (c * k) ^ k ≤ (c * Real.exp 1) ^ k := by
  have h := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (Nat.cast_nonneg k) k
  rw [mul_pow, mul_pow, ← Real.exp_one_pow, ← Real.exp_nat_mul, mul_one] at *
  rw [div_eq_inv_mul] at h
  calc (k.factorial : ℝ)⁻¹ * (c ^ k * (k : ℝ) ^ k) = c ^ k * ((k.factorial : ℝ)⁻¹ * k ^ k) := by
        ring
    _ ≤ c ^ k * Real.exp k := mul_le_mul_of_nonneg_left h (pow_nonneg hc k)

end Auxiliary

section SliceHarmonic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `y`-Laplacian of `G : E × E → ℝ` at `p`, written with an orthonormal basis `b`. -/
def laplacianRight {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (G : E × E → ℝ)
    (p : E × E) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ G) p (0, b i) (0, b i)

/-- **One step of the induction for harmonic `x`-derivatives**: if `G` is smooth on an open `W` with vanishing `y`-Laplacian there, so is
its derivative along `(w, 0)`; Schwarz's theorem lets `∂_{(w,0)}` pass through `Δ_y`. -/
theorem laplacianRight_fderiv_eq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {W : Set (E × E)} (hW : IsOpen W) {G : E × E → ℝ} (hG : ContDiffOn ℝ ∞ G W)
    (hΔ : ∀ p ∈ W, laplacianRight b G p = 0) (w : E) {p : E × E} (hp : p ∈ W) :
    laplacianRight b (fun q => fderiv ℝ G q (w, 0)) p = 0 := by
  set e : E × E := (w, 0)
  set Φ : E × E → (E × E →L[ℝ] E × E →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ G) with hΦ
  have hGa : ∀ q ∈ W, ContDiffAt ℝ ∞ G q := fun q hq => hG.contDiffAt (hW.mem_nhds hq)
  have hD1 : ∀ q ∈ W, DifferentiableAt ℝ (fderiv ℝ G) q := fun q hq =>
    ((hGa q hq).fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  have hD2 : ∀ q ∈ W, DifferentiableAt ℝ Φ q := fun q hq =>
    (((hGa q hq).fderiv_right (m := ∞) le_rfl).fderiv_right (m := ∞) le_rfl).differentiableAt
      (by simp)
  -- the derivative of `q ↦ DG(q) e` is `a ↦ D²G(q) a e`
  have hH : ∀ q ∈ W, ∀ a, fderiv ℝ (fun q => fderiv ℝ G q e) q a = Φ q a e := fun q hq a =>
    fderiv_apply_const_apply (hD1 q hq) e a
  have hHev : (fderiv ℝ fun q => fderiv ℝ G q e) =ᶠ[𝓝 p] fun q => (Φ q).flip e := by
    filter_upwards [hW.mem_nhds hp] with q hq
    refine ContinuousLinearMap.ext fun a => ?_
    simp [hH q hq a]
  have hHd : DifferentiableAt ℝ (fderiv ℝ fun q => fderiv ℝ G q e) p := by
    have hHc : ContDiffAt ℝ ∞ (fun q => fderiv ℝ G q e) p :=
      ((hGa p hp).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
    exact (hHc.fderiv_right (m := ∞) le_rfl).differentiableAt (by simp)
  -- Schwarz at every point of `W`, and for `DG` at `p`
  have hsymm : ∀ q ∈ W, ∀ a c, Φ q a c = Φ q c a := fun q hq a c =>
    ((hGa q hq).isSymmSndFDerivAt (by simp)) a c
  have hsymm' : ∀ a c, fderiv ℝ Φ p a c = fderiv ℝ Φ p c a := fun a c =>
    (((hGa p hp).fderiv_right (m := ∞) le_rfl).isSymmSndFDerivAt (by simp)) a c
  have hterm : ∀ a, fderiv ℝ (fderiv ℝ fun q => fderiv ℝ G q e) p a a = fderiv ℝ Φ p e a a := by
    intro a
    rw [← fderiv_apply_const_apply hHd a a]
    have h1 : (fun q => fderiv ℝ (fun q => fderiv ℝ G q e) q a) =ᶠ[𝓝 p] fun q => Φ q e a := by
      filter_upwards [hW.mem_nhds hp] with q hq
      rw [hH q hq a, hsymm q hq]
    rw [h1.fderiv_eq, fderiv_apply_const_apply₂ (hD2 p hp), hsymm']
  have hzero : laplacianRight b G =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hW.mem_nhds hp] with q hq
    exact hΔ q hq
  have hsum : fderiv ℝ (laplacianRight b G) p e = ∑ i, fderiv ℝ Φ p e (0, b i) (0, b i) := by
    have hfun : laplacianRight b G = fun q => ∑ i, Φ q (0, b i) (0, b i) := rfl
    rw [hfun, fderiv_fun_sum fun i _ =>
      ((hD2 p hp).clm_apply (differentiableAt_const _)).clm_apply (differentiableAt_const _)]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => fderiv_apply_const_apply₂ (hD2 p hp) _ _ e
  unfold laplacianRight
  simp_rw [hterm]
  rw [← hsum, hzero.fderiv_eq]
  simp

/-- The Laplacian of the slice `y ↦ T(x, y)` is `laplacianRight`. -/
theorem laplacian_slice_right_eq [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {T : E × E → ℝ} {x y : E} (hT : ContDiffAt ℝ 2 T (x, y)) :
    Δ (fun y' => T (x, y')) y = laplacianRight b T (x, y) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_slice_right hT, iteratedFDeriv_two_apply]
  rfl

theorem laplacianRight_congr {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {T₁ T₂ : E × E → ℝ} {p : E × E} (h : T₁ =ᶠ[𝓝 p] T₂) :
    laplacianRight b T₁ p = laplacianRight b T₂ p := by
  unfold laplacianRight
  rw [h.fderiv.fderiv_eq]

/-- **Harmonic `x`-derivatives**: the `x`-derivatives `y ↦ D^k G(x, y)(v₁, 0, …, v_k, 0)` of a smooth `G` with vanishing
`y`-Laplacian on an open `W` have vanishing `y`-Laplacian there. -/
theorem laplacianRight_iteratedFDeriv_eq_zero {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {W : Set (E × E)} (hW : IsOpen W) {G : E × E → ℝ} (hG : ContDiffOn ℝ ∞ G W)
    (hΔ : ∀ p ∈ W, laplacianRight b G p = 0) (k : ℕ) :
    ∀ v : Fin k → E, ∀ p ∈ W,
      laplacianRight b (fun q => iteratedFDeriv ℝ k G q fun i => (v i, 0)) p = 0 := by
  have hGa : ∀ q ∈ W, ContDiffAt ℝ ∞ G q := fun q hq => hG.contDiffAt (hW.mem_nhds hq)
  induction k with
  | zero =>
    intro v p hp
    simpa using hΔ p hp
  | succ k ih =>
    intro v p hp
    set u : Fin k → E × E := fun i => (Fin.tail v i, 0)
    have hTk : ContDiffOn ℝ ∞ (fun q => iteratedFDeriv ℝ k G q u) W := fun q hq =>
      (contDiffAt_iteratedFDeriv_apply (hGa q hq) k u).contDiffWithinAt
    have hev : (fun q => iteratedFDeriv ℝ (k + 1) G q fun i => (v i, 0)) =ᶠ[𝓝 p]
        fun q => fderiv ℝ (fun q' => iteratedFDeriv ℝ k G q' u) q (v 0, 0) := by
      filter_upwards [hW.mem_nhds hp] with q hq
      rw [iteratedFDeriv_succ_apply_left, fderiv_continuousMultilinear_apply_const_apply
        ((hGa q hq).differentiableAt_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _))]
      rfl
    rw [laplacianRight_congr b hev]
    exact laplacianRight_fderiv_eq_zero b hW hTk (ih (Fin.tail v)) (v 0) hp

end SliceHarmonic

section Core

open ClassicalAnalysis

variable {N : ℕ}

/-- The Cauchy estimate for the normalised Taylor coefficients of a harmonic function. -/
theorem abs_taylorCoeff_le (hN : 2 ≤ N) {g : EuclideanSpace ℝ (Fin N) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hg : HarmonicOnNhd g Ω)
    {x₀ : EuclideanSpace ℝ (Fin N)} {R M : ℝ} (hR : 0 < R) (hB : closedBall x₀ R ⊆ Ω)
    (hM : ∀ x ∈ closedBall x₀ R, |g x| ≤ M) (k : ℕ) (i : Fin k → Fin N) :
    |(k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k g x₀ (fun j => EuclideanSpace.single (i j) 1)| ≤
      M * (Real.exp 1 * N / R) ^ k := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ (mem_closedBall_self hR.le))
  have h1 := norm_iteratedFDeriv_le_of_harmonicOnNhd hN hΩ hg hR hB hM k
  have h2 : |iteratedFDeriv ℝ k g x₀ (fun j => EuclideanSpace.single (i j) 1)| ≤
      ‖iteratedFDeriv ℝ k g x₀‖ := by
    have := (iteratedFDeriv ℝ k g x₀).le_opNorm (fun j => EuclideanSpace.single (i j) (1 : ℝ))
    simpa using this
  rw [abs_mul, abs_inv, Nat.abs_cast]
  calc (k.factorial : ℝ)⁻¹ * |iteratedFDeriv ℝ k g x₀ (fun j => EuclideanSpace.single (i j) 1)|
      ≤ (k.factorial : ℝ)⁻¹ * (((N : ℝ) * k / R) ^ k * M) :=
        mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
    _ = M * ((k.factorial : ℝ)⁻¹ * ((N / R) * k) ^ k) := by ring
    _ ≤ M * ((N / R) * Real.exp 1) ^ k :=
        mul_le_mul_of_nonneg_left (inv_factorial_mul_pow_le k (by positivity)) hM0
    _ = M * (Real.exp 1 * N / R) ^ k := by ring

/-- **The core** (one coordinate, after Baire): let `u` be smooth and bounded by `M` on the box
`B(x', δ) × B(b, 2r)`, harmonic in `x` on `B(a, 4r)` for each `y ∈ B(b, 2r)` and harmonic in `y`
on `B(b, 2r)` for each `x ∈ B(x', δ)`, with `|x' − a| < r`.  Then `u` is bounded on
`B(x', r / (2eN²)) × B(b, ε)` for some `ε > 0`: a radius in `x` independent of `δ`, `M`. -/
theorem exists_bound_of_separatelyHarmonic_box (hN : 2 ≤ N)
    {u : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ}
    {a b x' : EuclideanSpace ℝ (Fin N)} {r δ M : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hM : 1 ≤ M)
    (hx' : dist x' a < r) (hδa : ball x' δ ⊆ ball a (4 * r))
    (hW : ContDiffOn ℝ ∞ u (ball x' δ ×ˢ ball b (2 * r)))
    (hWM : ∀ p ∈ ball x' δ ×ˢ ball b (2 * r), |u p| ≤ M)
    (hxh : ∀ y ∈ ball b (2 * r), HarmonicOnNhd (fun x => u (x, y)) (ball a (4 * r)))
    (hyh : ∀ x ∈ ball x' δ, HarmonicOnNhd (fun y => u (x, y)) (ball b (2 * r))) :
    ∃ ε > 0, ∃ C, ∀ x ∈ ball x' (r / (2 * Real.exp 1 * N ^ 2)), ∀ y ∈ ball b ε,
      |u (x, y)| ≤ C := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  obtain ⟨W, hWdef⟩ : ∃ W : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)),
      W = ball x' δ ×ˢ ball b (2 * r) := ⟨_, rfl⟩
  rw [← hWdef] at hW hWM
  have hWo : IsOpen W := hWdef ▸ isOpen_ball.prod isOpen_ball
  have hWmem : ∀ {x y}, x ∈ ball x' δ → y ∈ ball b (2 * r) → (x, y) ∈ W := fun hx hy =>
    hWdef ▸ mk_mem_prod hx hy
  have hWmem' : ∀ {x y}, (x, y) ∈ W → x ∈ ball x' δ ∧ y ∈ ball b (2 * r) := fun h => by
    rw [hWdef] at h; exact h
  set bb := EuclideanSpace.basisFun (Fin N) ℝ
  have hx'W : x' ∈ ball x' δ := mem_ball_self hδ
  -- the `y`-Laplacian of `u` vanishes on the box, and so do those of its `x`-derivatives
  have hΔ : ∀ p ∈ W, laplacianRight bb u p = 0 := by
    rintro ⟨x, y⟩ hp
    rw [← laplacian_slice_right_eq bb ((hW.contDiffAt (hWo.mem_nhds hp)).of_le (by simp))]
    exact (hyh x (hWmem' hp).1 y (hWmem' hp).2).2.self_of_nhds
  have hT := laplacianRight_iteratedFDeriv_eq_zero bb hWo hW hΔ
  -- the normalised Taylor coefficients in `x` at `x'`
  obtain ⟨c, hc⟩ : ∃ c : (k : ℕ) → (Fin k → Fin N) → EuclideanSpace ℝ (Fin N) → ℝ,
      ∀ k i y, c k i y = (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k (fun x => u (x, y)) x'
        (fun j => EuclideanSpace.single (i j) 1) := ⟨_, fun _ _ _ => rfl⟩
  have hcH : ∀ k i, HarmonicOnNhd (c k i) (ball b (2 * r)) := by
    intro k i y hy
    obtain ⟨Tk, hTkd⟩ : ∃ Tk : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ℝ,
        Tk = fun q => iteratedFDeriv ℝ k u q
          (fun j => (EuclideanSpace.single (i j) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin N)))) :=
      ⟨_, rfl⟩
    have hev : c k i =ᶠ[𝓝 y] fun y' => (k.factorial : ℝ)⁻¹ • Tk (x', y') := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      rw [hc, smul_eq_mul, hTkd, iteratedFDeriv_slice_left hWo hW k (hWmem hx'W hy')]
    rw [harmonicAt_congr_nhds hev]
    refine HarmonicAt.const_smul ?_
    have hTk : ∀ q ∈ W, ContDiffAt ℝ ∞ Tk q := fun q hq => by
      rw [hTkd]; exact contDiffAt_iteratedFDeriv_apply (hW.contDiffAt (hWo.mem_nhds hq)) k _
    have h1 : ContDiffAt ℝ ∞ (fun y' => Tk (x', y')) y :=
      (hTk (x', y) (hWmem hx'W hy)).comp y (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨h1.of_le (by simp), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
    rw [laplacian_slice_right_eq bb ((hTk _ (hWmem hx'W hy')).of_le (by simp)), hTkd]
    exact hT k _ _ (hWmem hx'W hy')
  -- Cauchy estimates: uniform from the box, pointwise from the big `x`-ball
  have hcoef : ∀ y ∈ ball b (2 * r), ∀ R M', 0 < R → closedBall x' R ⊆ ball a (4 * r) →
      (∀ x ∈ closedBall x' R, |u (x, y)| ≤ M') → ∀ k i,
        |c k i y| ≤ M' * (Real.exp 1 * N / R) ^ k :=
    fun y hy R M' hR hB hM' k i => by
      rw [hc]; exact abs_taylorCoeff_le hN isOpen_ball (hxh y hy) hR hB hM' k i
  set β := Real.exp 1 * N / (δ / 2) with hβ
  have hβ0 : 0 < β := by positivity
  have hcB : ∀ y ∈ ball b (2 * r), ∀ k i, |c k i y| ≤ M * β ^ k := fun y hy k i =>
    hcoef y hy (δ / 2) M (half_pos hδ)
      ((closedBall_subset_ball (half_lt_self hδ)).trans hδa)
      (fun x hx => hWM (x, y) (hWmem (closedBall_subset_ball (half_lt_self hδ) hx) hy)) k i
  have hB2r : closedBall x' (2 * r) ⊆ ball a (4 * r) := by
    intro x hx
    rw [mem_closedBall] at hx
    rw [mem_ball]
    calc dist x a ≤ dist x x' + dist x' a := dist_triangle _ _ _
      _ < 4 * r := by linarith
  have hMy : ∀ y ∈ ball b (2 * r), ∃ My : ℝ, 1 ≤ My ∧
      ∀ x ∈ closedBall x' (2 * r), |u (x, y)| ≤ My := by
    intro y hy
    obtain ⟨C, hC⟩ := (isCompact_closedBall x' (2 * r)).exists_bound_of_continuousOn
      ((hxh y hy).continuousOn.mono hB2r)
    exact ⟨max C 1, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩
  set γ := Real.exp 1 * N / (2 * r) with hγ
  have hγ0 : 0 < γ := by positivity
  have hcA : ∀ y ∈ ball b (2 * r), ∀ My, (∀ x ∈ closedBall x' (2 * r), |u (x, y)| ≤ My) →
      ∀ k i, |c k i y| ≤ My * γ ^ k :=
    fun y hy My hMy k i => hcoef y hy (2 * r) My (by positivity) hB2r hMy k i
  -- complexification
  set ρ₀ := r / (4 * Real.exp 1 * N ^ 2) with hρ₀
  have hρ₀0 : 0 < ρ₀ := by positivity
  have hρ₀N : ρ₀ * N ≤ r / 4 := by
    have h1 : ρ₀ * N = r / (4 * (Real.exp 1 * N)) := by
      simp only [hρ₀]; field_simp
    rw [h1]
    refine div_le_div_of_nonneg_left hr.le (by positivity) ?_
    nlinarith [Real.add_one_le_exp 1]
  have hL5 : ∀ k (i : Fin k → Fin N), ∃ v : (Fin N → ℂ) → ℂ,
      AnalyticOnNhd ℂ v (univ.pi fun j ↦ ball (b j : ℂ) ρ₀) ∧
      (∀ y : EuclideanSpace ℝ (Fin N), (∀ j, |y j - b j| < ρ₀) →
        v (fun j ↦ (y j : ℂ)) = c k i y) ∧
      ∀ w ∈ univ.pi (fun j ↦ ball (b j : ℂ) ρ₀), ‖v w‖ ≤ 2 * (M * β ^ k) := fun k i =>
    exists_analyticOnNhd_complexify hN isOpen_ball (hcH k i) hr
      (closedBall_subset_ball (by linarith))
      (fun y hy => hcB y (closedBall_subset_ball (by linarith) hy) k i)
  choose v hvan hvre hvbd using hL5
  set P := univ.pi fun j : Fin N ↦ ball (b j : ℂ) ρ₀ with hP
  obtain ⟨Ct, hCt⟩ : ∃ Ct : (k : ℕ) → (Fin N → ℂ) → (Fin k → Fin N) → ℂ,
      ∀ k w i, Ct k w i = v k i w := ⟨fun k w i => v k i w, fun _ _ _ => rfl⟩
  have hCan : ∀ k, AnalyticOnNhd ℂ (Ct k) P := fun k w hw =>
    analyticAt_pi_iff.2 fun i => by simp only [hCt]; exact hvan k i w hw
  -- the functions `φ_k = k⁻¹ maxLog (−kL) ‖(c̃_α)_{|α| = k}‖`, rescaled to `[−1, 1]^N`
  set L := 1 - Real.log γ with hL
  set t := ρ₀ / 2 with ht
  have ht0 : 0 < t := by positivity
  obtain ⟨aff, haff⟩ : ∃ aff : (Fin N → ℂ) → (Fin N → ℂ), ∀ z j, aff z j = (b j : ℂ) + t * z j :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℕ → (Fin N → ℂ) → ℝ, ∀ k z,
      ψ k z = (k : ℝ)⁻¹ * maxLog (-(k * L)) ‖Ct k (aff z)‖ := ⟨_, fun _ _ => rfl⟩
  have haffP : ∀ z : Fin N → ℂ, (∀ j, ‖z j‖ ≤ 5 / 4) → aff z ∈ P := by
    intro z hz j _
    rw [mem_ball, dist_eq_norm]
    simp only [haff, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht0]
    nlinarith [hz j]
  have hg : ∀ (z : Fin N → ℂ) (i : Fin N) (w : ℂ),
      AnalyticAt ℂ (fun w : ℂ => aff (Function.update z i w)) w := by
    intro z i w
    refine analyticAt_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp only [haff, Function.update_self]
      exact analyticAt_const.add (analyticAt_const.mul analyticAt_id)
    · simp only [haff, Function.update_of_ne hj]
      exact analyticAt_const
  have hslice : ∀ k (z : Fin N → ℂ) (i : Fin N) (S : Set ℂ),
      (∀ w ∈ S, aff (Function.update z i w) ∈ P) →
        SubharmonicOn (fun w => ψ k (Function.update z i w)) S := by
    intro k z i S hS
    have han : AnalyticOnNhd ℂ (fun w => Ct k (aff (Function.update z i w))) S := fun w hw =>
      (hCan k _ (hS w hw)).comp (f := fun w => aff (Function.update z i w)) (hg z i w)
    have hfun : (fun w => ψ k (Function.update z i w)) = fun w =>
        (k : ℝ)⁻¹ * maxLog (-(k * L)) ‖Ct k (aff (Function.update z i w))‖ :=
      funext fun w => hψ k _
    rw [hfun]
    exact (han.maxLog_norm_subharmonicOn (-(k * L))).const_mul (inv_nonneg.2 (Nat.cast_nonneg k))
  have hupd : ∀ (z : Fin N → ℂ) (i : Fin N) (w : ℂ) (c : ℝ), (∀ j, ‖z j‖ ≤ c) → ‖w‖ ≤ c →
      ∀ j, ‖Function.update z i w j‖ ≤ c := by
    intro z i w c hz hw j
    by_cases hj : j = i
    · subst hj; simpa using hw
    · rw [Function.update_of_ne hj]; exact hz j
  -- the bound above
  set B := |L| + Real.log (2 * M) + |Real.log β| with hB
  have hlog2M : 0 ≤ Real.log (2 * M) := Real.log_nonneg (by linarith)
  have hψB : ∀ k, ∀ z, aff z ∈ P → ψ k z ≤ B := by
    intro k z hz
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [hψ, Nat.cast_zero, inv_zero, zero_mul]
      positivity
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hψ, inv_mul_le_iff₀ hk', maxLog_le_iff]
    constructor
    · nlinarith [neg_abs_le L, abs_nonneg (Real.log β)]
    · have hnorm : ‖Ct k (aff z)‖ ≤ 2 * (M * β ^ k) :=
        (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by rw [hCt]; exact hvbd k i _ hz
      refine hnorm.trans ?_
      rw [show 2 * (M * β ^ k) = Real.exp (Real.log (2 * M) + k * Real.log β) by
        rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul, Real.exp_log hβ0]
        ring]
      refine Real.exp_le_exp.2 ?_
      nlinarith [le_abs_self (Real.log β), abs_nonneg L]
  -- `limsup ψ_k ≤ log γ` at the real points (the pointwise Cauchy estimate)
  have hreal : ∀ s : Fin N → ℝ, aff (realPoint s) =
      fun j => (((b + t • WithLp.toLp 2 s : EuclideanSpace ℝ (Fin N)) j : ℝ) : ℂ) := by
    intro s
    funext j
    simp [haff, realPoint]
  have hyrealb : ∀ s : Fin N → ℝ, (∀ j, |s j| ≤ 1) → ∀ j,
      |(b + t • WithLp.toLp 2 s : EuclideanSpace ℝ (Fin N)) j - b j| < ρ₀ := by
    intro s hs j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      add_sub_cancel_left, abs_mul, abs_of_pos ht0]
    nlinarith [hs j, abs_nonneg (s j)]
  have hA : ∀ s : Fin N → ℝ, (∀ j, s j ∈ Icc (-1 : ℝ) 1) → ∀ η > 0,
      ∀ᶠ k in atTop, ψ k (realPoint s) ≤ Real.log γ + η := by
    intro s hs η hη
    have hs' : ∀ j, |s j| ≤ 1 := fun j => abs_le.2 (hs j)
    set y : EuclideanSpace ℝ (Fin N) := b + t • WithLp.toLp 2 s with hy
    have hyb : y ∈ ball b (2 * r) := by
      rw [mem_ball, dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le]
      have hs1 : ‖(WithLp.toLp 2 s : EuclideanSpace ℝ (Fin N))‖ ≤ N * 1 :=
        norm_le_of_abs_le_euclidean zero_le_one fun j => by simpa using hs' j
      have htN : t * N < 2 * r := by
        simp only [ht]; nlinarith
      nlinarith [norm_nonneg (WithLp.toLp 2 s : EuclideanSpace ℝ (Fin N))]
    obtain ⟨My, hMy1, hMyb⟩ := hMy y hyb
    have hct : ∀ k, ‖Ct k (aff (realPoint s))‖ ≤ My * γ ^ k := by
      intro k
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [hCt, hreal, hvre k i y (hyrealb s hs'), Complex.norm_real, Real.norm_eq_abs]
      exact hcA y hyb My hMyb k i
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (Real.log My / η)]
      with k hk1 hkη
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [hψ, inv_mul_le_iff₀ hk', maxLog_le_iff]
    constructor
    · simp only [hL]; nlinarith
    · refine (hct k).trans ?_
      rw [mul_add, Real.exp_add, Real.exp_nat_mul, Real.exp_log hγ0, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.log_le_iff_le_exp (by linarith)]
      rwa [div_le_iff₀ hη] at hkη
  -- Lelong's lemma on the product of ellipses
  have hpolyP : ∀ z ∈ polyEllipse N 2, aff z ∈ P := fun z hz =>
    haffP z fun j => norm_le_of_mem_ellipse_two (hz j (mem_univ j))
  have hL12 := lelong_polyEllipse (d := N) (R := 2) (A := Real.log γ) (B := B) (by norm_num)
    (φ := ψ)
    (fun k z hz i => hslice k z i (ellipse 2) fun w hw => haffP _ (hupd z i w _
      (fun j => norm_le_of_mem_ellipse_two (hz j (mem_univ j)))
      (norm_le_of_mem_ellipse_two hw)))
    (fun k z hz => hψB k z (hpolyP z hz)) hA
  -- Hartogs' lemma on a polydisc about `0`
  set U := univ.pi fun _ : Fin N => ball (0 : ℂ) (1 / 4) with hU
  set K := univ.pi fun _ : Fin N => closedBall (0 : ℂ) (1 / 8) with hK
  have hUle : ∀ z ∈ U, ∀ j, ‖z j‖ ≤ 1 / 4 := fun z hz j =>
    le_of_lt (by simpa using hz j (mem_univ j))
  have hUE : U ⊆ polyEllipse N 2 := fun z hz j _ => mem_ellipse_two_of_norm_le (hUle z hz j)
  have hUP : ∀ z ∈ U, aff z ∈ P := fun z hz =>
    haffP z fun j => (hUle z hz j).trans (by norm_num)
  have hψc : ∀ k, ContinuousOn (ψ k) U := by
    intro k
    have haffc : Continuous aff := by
      have : aff = fun z j => (b j : ℂ) + t * z j := funext fun z => funext fun j => haff z j
      rw [this]
      exact continuous_pi fun j => continuous_const.add (continuous_const.mul (continuous_apply j))
    have hfun : ψ k = fun z => (k : ℝ)⁻¹ * maxLog (-(k * L)) ‖Ct k (aff z)‖ :=
      funext fun z => hψ k z
    rw [hfun]
    exact continuousOn_const.mul ((continuous_maxLog _).comp_continuousOn
      ((hCan k).continuousOn.comp haffc.continuousOn fun z hz => hUP z hz).norm)
  have hL13 := SeparatelySubharmonicOn.hartogs (U := U) (K := K) (B := B)
    (H := lelongMajorant 2 (Real.log γ) B) (φ := ψ)
    (isOpen_set_pi finite_univ fun _ _ => isOpen_ball)
    (fun k => ⟨hψc k, fun z hz i => hslice k z i _ fun w hw => hUP _ hw⟩)
    (fun k z hz => hψB k z (hUP z hz)) (continuous_lelongMajorant 2 _ _).continuousOn
    (fun z hz η hη => hL12 z (hUE hz) η hη)
    (isCompact_univ_pi fun _ => isCompact_closedBall 0 (1 / 8))
    (pi_mono fun _ _ => closedBall_subset_ball (by norm_num))
    (Real.log 2) (Real.log_pos one_lt_two)
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (hL13.and (eventually_ge_atTop 1))
  -- the improved bound on the coefficients, uniform near `b`
  set ε := t / 8 with hε
  have hε0 : 0 < ε := by positivity
  have hkey : ∀ y ∈ ball b ε, ∀ k ≥ K₀, ∀ i, |c k i y| ≤ (2 * γ) ^ k := by
    intro y hy k hk i
    obtain ⟨hψk, hk1⟩ := hK₀ k hk
    set s : Fin N → ℝ := fun j => (y j - b j) / t with hs
    have hyb' : ‖y - b‖ < ε := by rwa [← dist_eq_norm]
    have hsj : ∀ j, |s j| ≤ 1 / 8 := by
      intro j
      have h1 : |y j - b j| ≤ ‖y - b‖ := by
        simpa using abs_apply_le_norm_euclidean (y - b) j
      rw [hs, abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
      linarith
    have hsK : realPoint s ∈ K := fun j _ => by
      simpa [realPoint, Complex.norm_real] using hsj j
    have h1 := hψk (realPoint s) hsK
    rw [lelongMajorant_realPoint _ _ _ fun j => abs_le.1 ((hsj j).trans (by norm_num))] at h1
    have hyeq : (b + t • WithLp.toLp 2 s : EuclideanSpace ℝ (Fin N)) = y := by
      ext j
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hs]
      field_simp
      ring
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [hψ, inv_mul_le_iff₀ hk', maxLog_le_iff] at h1
    have h2 := (norm_le_pi_norm (Ct k (aff (realPoint s))) i).trans h1.2
    have hs1 : ∀ j, |s j| ≤ 1 := fun j => (hsj j).trans (by norm_num)
    rw [hCt, hreal, hvre k i _ (hyrealb s hs1), hyeq, Complex.norm_real, Real.norm_eq_abs] at h2
    refine h2.trans (le_of_eq ?_)
    rw [← Real.log_mul hγ0.ne' two_ne_zero, Real.exp_nat_mul, Real.exp_log (by positivity),
      mul_comm γ 2]
  -- summing the Taylor series in `x`
  set ρ'' := r / (2 * Real.exp 1 * N ^ 2) with hρ''
  have hρ''0 : 0 < ρ'' := by positivity
  refine ⟨ε, hε0, ∑ k ∈ Finset.range K₀, (N * ρ'' * β) ^ k * M + 2, ?_⟩
  intro x hx y hy
  have hεr : ε < 2 * r := by
    simp only [hε, ht]; nlinarith
  have hyb : y ∈ ball b (2 * r) := ball_subset_ball hεr.le hy
  obtain ⟨My, hMy1, hMyb⟩ := hMy y hyb
  have hps := hasFPowerSeriesOnBall_of_harmonicOnNhd hN isOpen_ball (hxh y hyb)
    (by positivity : 0 < 2 * r) hB2r hMyb
  set h := x - x' with hh
  have hhρ : ‖h‖ < ρ'' := by rw [hh, ← dist_eq_norm]; exact hx
  have hmem : h ∈ Metric.eball (0 : EuclideanSpace ℝ (Fin N))
      (ENNReal.ofReal (2 * r / (2 * N * Real.exp 1))) := by
    rw [mem_eball_zero_iff, ← ofReal_norm]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (hhρ.trans_le ?_)
    simp only [hρ'']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : (N : ℝ) ≤ 2 * N ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * r * Real.exp 1)
    nlinarith [h2]
  have hsum := hps.hasSum hmem
  simp only [hh, add_sub_cancel] at hsum
  set g : ℕ → ℝ := fun k => (if k < K₀ then (N * ρ'' * β) ^ k * M else 0) + (1 / 2) ^ k
  have hgsum : HasSum g (∑ k ∈ Finset.range K₀, (N * ρ'' * β) ^ k * M + 2) := by
    refine HasSum.add ?_ hasSum_geometric_two
    have h0 : HasSum (fun k => if k < K₀ then (N * ρ'' * β) ^ k * M else 0)
        (∑ k ∈ Finset.range K₀, if k < K₀ then (N * ρ'' * β) ^ k * M else 0) :=
      hasSum_sum_of_ne_finset_zero
        (fun k hk => by simp only [Finset.mem_range, not_lt] at hk; simp [not_lt.2 hk])
    convert h0 using 1
    exact Finset.sum_congr rfl fun k hk => by simp only [Finset.mem_range] at hk; simp [hk]
  have hterm : ∀ k, ‖((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k (fun x => u (x, y)) x')
      (fun _ => x - x')‖ ≤ g k := by
    intro k
    have hcy : ∀ i : Fin k → Fin N, ((k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k
        (fun x => u (x, y)) x') (fun j => EuclideanSpace.single (i j) 1) = c k i y := fun i => by
      rw [hc]; rfl
    have hpow : (N * ‖h‖) ^ k ≤ (N * ρ'') ^ k :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hhρ.le hN0.le) k
    rw [Real.norm_eq_abs]
    by_cases hk : k < K₀
    · have h1 := abs_apply_const_le _ (by positivity) (fun i => (hcy i).symm ▸ hcB y hyb k i)
        (x - x')
      rw [← hh] at h1
      refine h1.trans ?_
      simp only [g, hk, ↓reduceIte]
      have : (N * ‖h‖) ^ k * (M * β ^ k) ≤ (N * ρ'' * β) ^ k * M := by
        calc (N * ‖h‖) ^ k * (M * β ^ k) ≤ (N * ρ'') ^ k * (M * β ^ k) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = (N * ρ'' * β) ^ k * M := by rw [mul_pow (N * ρ'') β k]; ring
      linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) k]
    · have h1 := abs_apply_const_le _ (by positivity)
        (fun i => (hcy i).symm ▸ hkey y hy k (not_lt.1 hk) i) (x - x')
      refine h1.trans ?_
      simp only [g, hk, ↓reduceIte, zero_add]
      have h2 : N * ρ'' * (2 * γ) = 1 / 2 := by
        simp only [hρ'', hγ]
        field_simp
      calc (N * ‖x - x'‖) ^ k * (2 * γ) ^ k ≤ (N * ρ'') ^ k * (2 * γ) ^ k :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (1 / 2) ^ k := by rw [← mul_pow, h2]
  have := hsum.norm_le_of_bounded hgsum hterm
  rwa [Real.norm_eq_abs] at this

end Core

section Main

variable {N : ℕ}

/-- **Local boundedness of separately harmonic functions** with a regularity theorem on boxes: if `G` is harmonic
in `x` and in `y` separately on an open `Ω ⊆ ℝ^N × ℝ^N`, `N ≥ 2`, and smooth on each open box in
`Ω` on which it is bounded, then `G` is bounded near each point of `Ω`.  Baire's theorem in `x`
gives a box on which `G` is bounded, and `exists_bound_of_separatelyHarmonic_box` a neighbourhood
of the point. -/
theorem exists_nhds_bound_of_separatelyHarmonic (hN : 2 ≤ N) {ι : Type*} [Fintype ι]
    {Ω : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {G : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) → ι → ℝ}
    (hx : ∀ y, HarmonicOnNhd (fun x => G (x, y)) {x | (x, y) ∈ Ω})
    (hy : ∀ x, HarmonicOnNhd (fun y => G (x, y)) {y | (x, y) ∈ Ω})
    (hreg : ∀ U V : Set (EuclideanSpace ℝ (Fin N)), IsOpen U → IsOpen V → U ×ˢ V ⊆ Ω →
      (∃ M, ∀ p ∈ U ×ˢ V, ‖G p‖ ≤ M) → ContDiffOn ℝ ∞ G (U ×ˢ V)) :
    ∀ p ∈ Ω, ∃ U ∈ 𝓝 p, ∃ C, ∀ q ∈ U, ‖G q‖ ≤ C := by
  rintro ⟨a, b⟩ hp
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ _ hp
  set r := ε / 5 with hrdef
  have hr : 0 < r := by positivity
  have hbox : ball a (4 * r) ×ˢ ball b (4 * r) ⊆ Ω := by
    rw [ball_prod_same]; exact (ball_subset_ball (by linarith)).trans hεΩ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  set ρ'' := r / (2 * Real.exp 1 * N ^ 2) with hρ''
  have hρ''0 : 0 < ρ'' := by positivity
  have hρ''r : ρ'' ≤ r := by
    rw [hρ'']
    refine div_le_self hr.le ?_
    nlinarith [Real.add_one_le_exp 1]
  set s := ρ'' / 2 with hs
  have hs0 : 0 < s := by positivity
  have hxs : ∀ y ∈ ball b (4 * r), HarmonicOnNhd (fun x => G (x, y)) (ball a (4 * r)) :=
    fun y hy' x hx' => hx y x (hbox (mk_mem_prod hx' hy'))
  have hys : ∀ x ∈ ball a (4 * r), HarmonicOnNhd (fun y => G (x, y)) (ball b (4 * r)) :=
    fun x hx' y hy' => hy x y (hbox (mk_mem_prod hx' hy'))
  have hsa : ball a s ⊆ ball a (4 * r) := ball_subset_ball (by linarith)
  have hcB : closedBall b (2 * r) ⊆ ball b (4 * r) := closedBall_subset_ball (by linarith)
  -- Baire's theorem on the ball `B(a, s)`
  have : LocallyCompactSpace (ball a s) := isOpen_ball.locallyCompactSpace
  have : Nonempty (ball a s) := ⟨⟨a, mem_ball_self hs0⟩⟩
  set F : ℕ → Set (ball a s) := fun M =>
    {x | ∀ y ∈ closedBall b (2 * r), ‖G ((x : EuclideanSpace ℝ (Fin N)), y)‖ ≤ M} with hF
  have hFc : ∀ M, IsClosed (F M) := by
    intro M
    have : F M = ⋂ y : closedBall b (2 * r),
        {x : ball a s | ‖G ((x : EuclideanSpace ℝ (Fin N)), (y : EuclideanSpace ℝ (Fin N)))‖ ≤ M} := by
      ext x; simp [hF]
    rw [this]
    refine isClosed_iInter fun y => isClosed_le ?_ continuous_const
    exact continuous_norm.comp (((hxs y (hcB y.2)).continuousOn.mono hsa).comp_continuous
      continuous_subtype_val fun x => x.2)
  have hFU : ⋃ M, F M = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    obtain ⟨C, hC⟩ := (isCompact_closedBall b (2 * r)).exists_bound_of_continuousOn
      ((hys x (hsa x.2)).continuousOn.mono hcB)
    exact ⟨⌈C⌉₊, fun y hy' => (hC y hy').trans (Nat.le_ceil C)⟩
  obtain ⟨M, z, hz⟩ := nonempty_interior_of_iUnion_of_closed hFc hFU
  have hO : IsOpen ((↑) '' interior (F M) : Set (EuclideanSpace ℝ (Fin N))) :=
    isOpen_ball.isOpenMap_subtype_val _ isOpen_interior
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO z ⟨z, hz, rfl⟩
  have hδF : ∀ x ∈ ball (z : EuclideanSpace ℝ (Fin N)) δ,
      x ∈ ball a s ∧ ∀ y ∈ closedBall b (2 * r), ‖G (x, y)‖ ≤ M := by
    intro x hx'
    obtain ⟨w, hw, rfl⟩ := hδO hx'
    exact ⟨w.2, interior_subset hw⟩
  have hx'a : dist (z : EuclideanSpace ℝ (Fin N)) a < s := z.2
  have hδa : ball (z : EuclideanSpace ℝ (Fin N)) δ ⊆ ball a (4 * r) := fun x hx' =>
    hsa (hδF x hx').1
  have hbox' : ball (z : EuclideanSpace ℝ (Fin N)) δ ×ˢ ball b (2 * r) ⊆ Ω := fun q hq =>
    hbox ⟨hδa hq.1, ball_subset_ball (by linarith) hq.2⟩
  have hGb : ∀ q ∈ ball (z : EuclideanSpace ℝ (Fin N)) δ ×ˢ ball b (2 * r), ‖G q‖ ≤ max (M : ℝ) 1 :=
    fun q hq => ((hδF q.1 hq.1).2 q.2 (ball_subset_closedBall hq.2)).trans (le_max_left _ _)
  have hGs := hreg _ _ isOpen_ball isOpen_ball hbox' ⟨_, hGb⟩
  -- each coordinate
  have hcoord : ∀ A : ι, ∃ ε > 0, ∃ C, ∀ x ∈ ball (z : EuclideanSpace ℝ (Fin N)) ρ'',
      ∀ y ∈ ball b ε, |G (x, y) A| ≤ C := by
    intro A
    let L := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) A
    exact exists_bound_of_separatelyHarmonic_box (u := fun p => G p A) hN hr hδ
      (le_max_right _ 1) (hx'a.trans (by linarith)) hδa (L.contDiff.comp_contDiffOn hGs)
      (fun q hq => by simpa using (norm_le_pi_norm (G q) A).trans (hGb q hq))
      (fun y hy' => (hxs y (ball_subset_ball (by linarith) hy')).comp_CLM L)
      (fun x hx' => fun y hy' => (hys x (hδa hx') y (ball_subset_ball (by linarith) hy')).comp_CLM L)
  choose εA hεA CA hCA using hcoord
  refine ⟨ball a (ρ'' / 2) ×ˢ ⋂ A, ball b (εA A),
    prod_mem_nhds (ball_mem_nhds a (by positivity))
      ((Filter.iInter_mem).2 fun A => ball_mem_nhds b (hεA A)), ∑ A, |CA A|, ?_⟩
  rintro ⟨x, y⟩ ⟨hx', hy'⟩
  have hxx' : x ∈ ball (z : EuclideanSpace ℝ (Fin N)) ρ'' := by
    rw [mem_ball] at hx' ⊢
    calc dist x z ≤ dist x a + dist a z := dist_triangle _ _ _
      _ < ρ'' / 2 + s := by rw [dist_comm a]; linarith
      _ = ρ'' := by rw [hs]; ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun A => ?_
  rw [Real.norm_eq_abs]
  exact (hCA A x hxx' y (mem_iInter.1 hy' A)).trans ((le_abs_self _).trans
    (Finset.single_le_sum (fun A _ => abs_nonneg (CA A)) (Finset.mem_univ A)))

end Main

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

/-- **Local boundedness**: a biregular function, `n ≥ 1`, is bounded near each point of `Ω`. -/
theorem exists_nhds_bound_of_isCKBiregular (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    ∀ p ∈ Ω, ∃ U ∈ 𝓝 p, ∃ C : ℝ, ∀ q ∈ U, ‖𝔈 n (f q)‖ ≤ C := by
  set e := euclideanSpaceEquiv (n + 1)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) ≃L[ℝ]
      (EuclideanPoint (n + 1) × EuclideanPoint (n + 1)), Φ = e.prodCongr e := ⟨_, rfl⟩
  have hΦa : ∀ x y, Φ (x, y) = (e x, e y) := fun x y => by rw [hΦ]; rfl
  obtain ⟨G, hG⟩ : ∃ G : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanCliffordCoordinates n, ∀ q, G q = 𝔈 n (f (Φ q)) := ⟨_, fun _ => rfl⟩
  have hΩ' : IsOpen (Φ ⁻¹' Ω) := hΩ.preimage Φ.continuous
  have hx : ∀ y, HarmonicOnNhd (fun x => G (x, y)) {x | (x, y) ∈ Φ ⁻¹' Ω} := by
    intro y
    have h := harmonicOnNhd_ckCoords_of_ckPointDirac hn (isOpen_slice_left hΩ (e y)) (hf.1 (e y))
      (fun u hu => hf.2.2.1 (u, e y) hu)
    have h1 : (fun x => G (x, y)) = fun z => 𝔈 n (f (e z, e y)) := by
      funext x; rw [hG, hΦa]
    have h2 : {x | (x, y) ∈ Φ ⁻¹' Ω} = e ⁻¹' {x | (x, e y) ∈ Ω} := by
      ext x; simp [hΦa]
    rw [h1, h2]; exact h
  have hy : ∀ x, HarmonicOnNhd (fun y => G (x, y)) {y | (x, y) ∈ Φ ⁻¹' Ω} := by
    intro x
    have h := harmonicOnNhd_ckCoords_of_ckPointRightDirac hn (isOpen_slice_right hΩ (e x))
      (hf.2.1 (e x)) (fun v hv => hf.2.2.2 (e x, v) hv)
    have h1 : (fun y => G (x, y)) = fun z => 𝔈 n (f (e x, e z)) := by
      funext y; rw [hG, hΦa]
    have h2 : {y | (x, y) ∈ Φ ⁻¹' Ω} = e ⁻¹' {y | (e x, y) ∈ Ω} := by
      ext y; simp [hΦa]
    rw [h1, h2]; exact h
  have hreg : ∀ U V : Set (EuclideanSpace ℝ (Fin (n + 1))), IsOpen U → IsOpen V →
      U ×ˢ V ⊆ Φ ⁻¹' Ω → (∃ M, ∀ p ∈ U ×ˢ V, ‖G p‖ ≤ M) → ContDiffOn ℝ ∞ G (U ×ˢ V) := by
    rintro U V hU hV hUV ⟨M, hM⟩
    have hΩ₁ : IsOpen (Φ.symm ⁻¹' (U ×ˢ V)) := (hU.prod hV).preimage Φ.symm.continuous
    have hΩ₁Ω : Φ.symm ⁻¹' (U ×ˢ V) ⊆ Ω := fun p hp => by
      have := hUV hp
      rwa [mem_preimage, ContinuousLinearEquiv.apply_symm_apply] at this
    have hs := contDiffOn_of_isCKBiregular_of_locallyBounded hΩ₁ (hf.mono hΩ₁Ω)
      fun K hK _ => ⟨M, fun p hp => by
        have := hM (Φ.symm p) (hK hp)
        rwa [hG, ContinuousLinearEquiv.apply_symm_apply] at this⟩
    have h := hs.comp_continuousLinearMap Φ.toContinuousLinearMap
    have hset : Φ.toContinuousLinearMap ⁻¹' (Φ.symm ⁻¹' (U ×ˢ V)) = U ×ˢ V := by
      ext q; simp
    rw [hset] at h
    refine h.congr fun q _ => ?_
    rw [hG]; rfl
  intro p hp
  obtain ⟨U, hU, C, hC⟩ := exists_nhds_bound_of_separatelyHarmonic (by omega : 2 ≤ n + 1) hΩ' hx
    hy hreg (Φ.symm p) (by simpa using hp)
  refine ⟨Φ.symm ⁻¹' U, Φ.symm.continuous.continuousAt.preimage_mem_nhds hU, C, fun q hq => ?_⟩
  have := hC _ hq
  rwa [hG, ContinuousLinearEquiv.apply_symm_apply] at this

/-- **Boundedness on compact sets**, in the form [BP84, Theorem 2.2] asks: a biregular function, `n ≥ 1`, is bounded on
the compact subsets of `Ω` (from the local form by a finite subcover). -/
theorem locallyBounded_of_isCKBiregular (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C := by
  intro K hKΩ hK
  choose! U hU C hC using exists_nhds_bound_of_isCKBiregular hn hΩ hf
  obtain ⟨t, htK, ht⟩ := hK.elim_nhds_subcover U fun p hp => hU p (hKΩ hp)
  refine ⟨∑ q ∈ t, |C q|, fun p hp => ?_⟩
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
  exact (hC q (hKΩ (htK q hq)) p hpq).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) hq))

/-- **The case `n = 0`**: a biregular function is separately locally constant, hence locally
constant, hence real-analytic.  For `n = 0` the CK operator is `∂/∂x₀` alone. -/
theorem analyticOnNhd_of_isCKBiregular_zero
    {Ω : Set (EuclideanPoint 1 × EuclideanPoint 1)} (hΩ : IsOpen Ω)
    {f : EuclideanPoint 1 × EuclideanPoint 1 → EuclideanCliffordAlgebra 0}
    (hf : IsCKBiregular Ω f) : AnalyticOnNhd ℝ (fun p => 𝔈 0 (f p)) Ω := by
  -- a linear map on `ℝ¹` vanishing on `e₀` vanishes
  have hzero : ∀ T : EuclideanPoint 1 →L[ℝ] EuclideanCliffordCoordinates 0,
      T (standardBasisVector 0) = 0 → T = 0 := by
    intro T hT
    ext1 v
    have hv : v = v 0 • standardBasisVector 0 := by
      ext i; fin_cases i; simp [standardBasisVector]
    rw [hv, T.map_smul, hT, smul_zero]; rfl
  have hpartial : ∀ g : EuclideanPoint 1 → EuclideanCliffordAlgebra 0, ∀ x,
      ckPartial 0 g x = 0 → fderiv ℝ (fun y => 𝔈 0 (g y)) x = 0 := by
    intro g x h
    refine hzero _ ?_
    simpa [ckPartial] using h
  have hdx : ∀ p ∈ Ω, fderiv ℝ (fun x => 𝔈 0 (f (x, p.2))) p.1 = 0 := fun p hp =>
    hpartial _ _ (by simpa [ckPointDirac] using hf.2.2.1 p hp)
  have hdy : ∀ p ∈ Ω, fderiv ℝ (fun y => 𝔈 0 (f (p.1, y))) p.2 = 0 := fun p hp =>
    hpartial _ _ (by simpa [ckPointRightDirac] using hf.2.2.2 p hp)
  rintro ⟨a, b⟩ hp
  obtain ⟨ε, hε, hεΩ⟩ := Metric.isOpen_iff.1 hΩ _ hp
  have hmem : ∀ {x y}, x ∈ ball a ε → y ∈ ball b ε → (x, y) ∈ Ω := fun hx hy =>
    hεΩ (by rw [← ball_prod_same]; exact mk_mem_prod hx hy)
  have hconst : ∀ x ∈ ball a ε, ∀ y ∈ ball b ε, 𝔈 0 (f (x, y)) = 𝔈 0 (f (a, b)) := by
    intro x hx y hy
    have h1 : 𝔈 0 (f (x, y)) = 𝔈 0 (f (a, y)) := by
      refine (convex_ball a ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun x => 𝔈 0 (f (x, y)))
        ?_ (fun x' hx' => ?_) hx (mem_ball_self hε)
      · exact ((hf.1 y).differentiableOn one_ne_zero).mono fun x' hx' => hmem hx' hy
      · rw [fderivWithin_of_isOpen isOpen_ball hx']
        exact hdx (x', y) (hmem hx' hy)
    have h2 : 𝔈 0 (f (a, y)) = 𝔈 0 (f (a, b)) := by
      refine (convex_ball b ε).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) (f := fun y => 𝔈 0 (f (a, y)))
        ?_ (fun y' hy' => ?_) hy (mem_ball_self hε)
      · exact ((hf.2.1 a).differentiableOn one_ne_zero).mono fun y' hy' => hmem (mem_ball_self hε) hy'
      · rw [fderivWithin_of_isOpen isOpen_ball hy']
        exact hdy (a, y') (hmem (mem_ball_self hε) hy')
    rw [h1, h2]
  refine (analyticAt_const (v := 𝔈 0 (f (a, b)))).congr ?_
  filter_upwards [prod_mem_nhds (ball_mem_nhds a hε) (ball_mem_nhds b hε)] with q hq
  exact (hconst q.1 hq.1 q.2 hq.2).symm

/-- **[BP84, Theorem 2.4]**: a biregular function is real-analytic, `n ≥ 0`.  For `n ≥ 1` from local
boundedness and Theorem 2.2, for `n = 0` since `f` is locally constant. -/
theorem analyticOnNhd_of_isCKBiregular
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) : AnalyticOnNhd ℝ (fun p => 𝔈 n (f p)) Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact analyticOnNhd_of_isCKBiregular_zero hΩ hf
  · exact analyticOnNhd_of_isCKBiregular_of_locallyBounded hn hΩ hf
      (locallyBounded_of_isCKBiregular hn hΩ hf)

/-- A biregular function is bounded on the compact subsets of `Ω`, for every `n`: it is continuous
by [BP84, Theorem 2.4]. -/
theorem exists_bound_of_isCKBiregular
    {Ω : Set (EuclideanPoint (n + 1) × EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {f : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IsCKBiregular Ω f) :
    ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ p ∈ K, ‖𝔈 n (f p)‖ ≤ C := fun _ hK hKc =>
  hKc.exists_bound_of_continuousOn ((analyticOnNhd_of_isCKBiregular hΩ hf).continuousOn.mono hK)

/-! ## Open sets of the sources' statements -/

theorem continuous_euclideanNormSq_fst :
    Continuous fun z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => euclideanNormSq z.1 := by
  unfold euclideanNormSq; fun_prop

theorem continuous_euclideanNormSq_snd :
    Continuous fun z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) => euclideanNormSq z.2 := by
  unfold euclideanNormSq; fun_prop

/-- The shell `1/2 < |(x, y)| < 1` of [BP84, 3.2] is open. -/
theorem isOpen_ckShell_setOf :
    IsOpen {p : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      1 / 2 < √(euclideanNormSq p.1 + euclideanNormSq p.2) ∧
        √(euclideanNormSq p.1 + euclideanNormSq p.2) < 1} := by
  have hc := (continuous_euclideanNormSq_fst (n := n)).add continuous_euclideanNormSq_snd |>.sqrt
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

/-- The bi-annular domain `r₁ < |x| < R₁`, `r₂ < |y| < R₂` of [BP86, Theorem 3.1] is open. -/
theorem isOpen_biAnnulus_setOf (r₁ R₁ r₂ R₂ : ℝ) :
    IsOpen {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      r₁ ^ 2 < euclideanNormSq z.1 ∧ euclideanNormSq z.1 < R₁ ^ 2 ∧
        r₂ ^ 2 < euclideanNormSq z.2 ∧ euclideanNormSq z.2 < R₂ ^ 2} :=
  (isOpen_lt continuous_const continuous_euclideanNormSq_fst).inter
    ((isOpen_lt continuous_euclideanNormSq_fst continuous_const).inter
      ((isOpen_lt continuous_const continuous_euclideanNormSq_snd).inter
        (isOpen_lt continuous_euclideanNormSq_snd continuous_const)))

/-- The bi-ball `|x| < R₁`, `|y| < R₂` of [BP86, Theorem 4.1] is open. -/
theorem isOpen_biBall_setOf (R₁ R₂ : ℝ) :
    IsOpen {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      euclideanNormSq z.1 < R₁ ^ 2 ∧ euclideanNormSq z.2 < R₂ ^ 2} :=
  (isOpen_lt continuous_euclideanNormSq_fst continuous_const).inter
    (isOpen_lt continuous_euclideanNormSq_snd continuous_const)

/-- The ball `|x|² + |y|² < R²` of [BP86, Proposition 4.2] is open. -/
theorem isOpen_ball_setOf (R : ℝ) :
    IsOpen {z : EuclideanPoint (n + 1) × EuclideanPoint (n + 1) |
      euclideanNormSq z.1 + euclideanNormSq z.2 < R ^ 2} :=
  isOpen_lt (continuous_euclideanNormSq_fst.add continuous_euclideanNormSq_snd) continuous_const

end CliffordAnalysis
