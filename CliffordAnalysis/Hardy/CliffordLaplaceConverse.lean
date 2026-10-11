/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.Hardy.CliffordLaplaceEstimates
import CliffordAnalysis.Hardy.CliffordFourierSchwartzAutomorphism

/-!
# The converse of the estimates of the generalized Laplace transform

[BDS82, 31.5, pp. 255–256]. Let `f` be left monogenic in `ℝ^{n+1} ∖ {x₀ = 0}` and `R > 0` such
that for every `0 < ε < R` and all multi-indices `β ∈ ℕⁿ`, `α ∈ ℕ^{n+1}`

`|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}`.

Then there is a smooth `u` vanishing in `B̄(0, R)`, with `|t^β u(t)|` bounded for every `β` and
`e^{−δ|t|} u` in `S_(r)(ℝⁿ; A)` for every `δ > 0`, such that

`f = L₊u` on `x₀ > 0`,   `f = L₋u` on `x₀ < 0`   (`exists_eq_cliffordLaplace_of_monogenic`),

`L±` the upper and lower Laplace transforms of `Hardy/CliffordLaplace.lean`, the left monogenic
counterparts of the source's `φL⁻¹`. `u` is the jump across `x₀ = 0` on the Fourier side: with
`F⁻¹(f(x₀, ·)) = e^{−|t| x₀} b` on `x₀ > 0` and `F⁻¹(f(x₀, ·)) = e^{|t| x₀} c` on `x₀ < 0`
(`Hardy/CliffordLaplaceEstimates.lean`), `u = b − c`, and `b = P₊u`, `c = −P₋u`.

## The argument

`exists_boundaryFourierInv_slice_eq_of_monogenic_pos` and `…_neg` give `b` and `c`; three steps
are added.

* **The orientation** `Ωb = −b`, `Ωc = c` (`exists_boundaryFourierInv_slice_eq_orientation_pos`,
  `exists_boundaryFourierInv_slice_eq_orientation_neg`), from the first-order equation
  `∂₀ f = −D f` on the slices: `F⁻¹(eⱼ ∂ⱼ v)(t) = −tⱼ F⁻¹v(S₁ ⋯ Sⱼ₋₁ t)`
  (`boundaryFourierInv_ι_mul_lineDeriv`, [BDS82, 30.7 (iii), p. 248] through the reversal of the
  coordinates), so `F⁻¹(D v) = −|t| Ω F⁻¹v`, while `F⁻¹(∂₀ f(x₀, ·)) = −|t| e^{−|t| x₀} b`; hence
  `|t| b = −|t| Ωb` (`eq_smul_orientationOp_of_slice`). With `P₊ = ½(1 − Ω)` and `P₋ = ½(1 + Ω)`
  [BDS82, 31.16, p. 263] this is `P₊(b − c) = b` and `P₋(b − c) = −c`.
* **The decay**: by the same identity `|tⱼ| |F⁻¹v(t)| = |F⁻¹(eⱼ ∂ⱼ v)(S₁ ⋯ Sⱼ₋₁ t)|`, so
  `|t^β| e^{−|t| x₀} |b(t)| = |t^β F⁻¹(f(x₀, ·))(t)|` is bounded uniformly in `x₀ > 0`
  (`exists_prod_abs_mul_norm_boundaryFourierInv_slice_le`) and `x₀ → 0+` bounds `|t^β b(t)|`
  (`exists_prod_abs_mul_norm_le_of_slice`). `b = e^{|t|} F⁻¹(f(1, ·))` is smooth, `|t|` being
  smooth off the origin and `b` vanishing near it.
* **`L₊u = F(e^{−|t| x₀} P₊u)` and `L₋u = −F(e^{|t| x₀} P₋u)` beyond compact supports**
  (`cliffordLaplaceUpper_eq_boundaryFourier_of_integrable`,
  `cliffordLaplaceLower_eq_neg_boundaryFourier_of_integrable`), for `u` continuous, vanishing
  near the origin, the damped `u` integrable: the self-adjointness of `Ω` for bounded kernels and
  integrable functions (`integral_orientationOp_comm_of_integrable`).

Then `f(x₀, ·) = F(e^{−|t| x₀} b) = F(e^{−|t| x₀} P₊u) = L₊u(x₀, ·)` on `x₀ > 0`, and likewise
on `x₀ < 0`. Not the source's proof, which takes the boundary values `f(x⃗ ± 0)` in `S_(r)`,
`φ = [f(x⃗ + 0) − f(x⃗ − 0)]F`, Cauchy's theorem for the support and Liouville's theorem for
`f = φL⁻¹`: here the boundary values are not used, and the equations in `x₀` on the Fourier side
replace Cauchy and Liouville. The source states the lemma for right monogenic `f` and `φL⁻¹`;
here the left monogenic counterpart, with `u` on the right.

Here `u` is smooth with `|t^β u(t)|` bounded and `e^{−δ|t|} u ∈ S_(r)` for all `δ > 0`; that `u`
lies in `S_(r)(ℝⁿ; A)` itself, and is the inverse transform of the jump of the boundary values, is
`Hardy/CliffordLaplaceConverseSchwartz.lean`.

See the reference key in `references.md`.
-/

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordCoordMulCLM n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)

/-! ## The operator `∂₀ + D` in coordinates -/

/-- **`∂₀ + D` in coordinates**: `(∂₀ + D) f = ∂₀ f + ∑ⱼ eⱼ ∂ⱼ f` with the derivatives of the
coordinates of `f` along the coordinate directions of `ℝ^{n+1}`. -/
theorem ckCoordinates_smoothCKDirac {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hf : DifferentiableAt ℝ (ckCoordinates f) p) :
    𝔈 (smoothCKDirac f p) = ckIterDeriv [none] (ckCoordinates f) p +
      ∑ j, 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] (ckCoordinates f) p) := by
  have hl : HasDerivAt (fun y : ℝ => (y, p.2)) ((1 : ℝ), (0 : EuclideanPoint n)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have hf' : DifferentiableAt ℝ (ckCoordinates f) (p.1, p.2) := hf
  have ht : HasDerivAt (fun y => ckCoordinates f (y, p.2)) (ckIterDeriv [none] (ckCoordinates f) p)
      p.1 := by
    have h := hf'.hasFDerivAt.comp_hasDerivAt p.1 hl
    exact h
  have hs : DifferentiableAt ℝ (cliffordCoordinates fun x => f (p.1, x)) p.2 := by
    have h := hf'.comp p.2 ((differentiableAt_const p.1).prodMk differentiableAt_id)
    exact h
  have hpart : ∀ j, cliffordCoordinates (smoothPartial j fun x => f (p.1, x)) p.2 =
      ckIterDeriv [some j] (ckCoordinates f) p := fun j => by
    rw [cliffordCoordinates_smoothPartial_apply j _ p.2 hs]
    have h := hf'.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    rw [show (cliffordCoordinates fun x => f (p.1, x)) = ckCoordinates f ∘ Prod.mk p.1 from rfl,
      h.fderiv]
    rfl
  simp only [smoothCKDirac, smoothCKTimeDerivative, smoothCKSpatialDirac, smoothDirac, map_add,
    map_sum, LinearEquiv.apply_symm_apply]
  congr 1
  · funext s
    exact (hasDerivAt_pi.1 ht s).deriv
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hpart j, smul_eq_mul, cliffordCoordMulCLM_apply, LinearEquiv.symm_apply_apply,
      cliffordCoordinates, LinearEquiv.symm_apply_apply]

/-! ## The inverse transform of `eⱼ ∂ⱼ v` -/

theorem coordReflect_gt_neg_pointReverse (j : Fin n) (t : EuclideanPoint n) :
    coordReflect (Finset.univ.filter (Fin.rev j < ·)) (-pointReverse t) =
      -pointReverse (reflectBefore j t) := by
  funext i
  simp only [coordReflect, reflectBefore, pointReverse, Finset.mem_filter, Finset.mem_univ,
    true_and, Pi.neg_apply]
  have : Fin.rev j < i ↔ Fin.rev i < j := by
    rw [Fin.rev_lt_iff]
  split_ifs <;> simp_all

/-- **The inverse transform of `eⱼ ∂ⱼ v`**: `F⁻¹(eⱼ ∂ⱼ v)(t) = −tⱼ F⁻¹v(S₁ ⋯ Sⱼ₋₁ t)`, for `v`
with a line derivative `∂ⱼ v` everywhere, both integrable; [BDS82, 30.7 (iii), p. 248] through
the reversal `F⁻¹v(t) = (2π)⁻ⁿ ρ(F(ρv)(−tₙ, …, −t₁))`. -/
theorem boundaryFourierInv_ι_mul_lineDeriv (j : Fin n)
    {v v' : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : Integrable v)
    (hv' : Integrable v') (hd : ∀ x, HasLineDerivAt ℝ v (v' x) x (standardBasisVector j))
    (t : EuclideanPoint n) :
    boundaryFourierInv (fun x => 𝕄 (𝔈 (𝔢 j)) (v' x)) t =
      -(t j • boundaryFourierInv v (reflectBefore j t)) := by
  have hρ : indexRevFun (fun x => 𝕄 (𝔈 (𝔢 j)) (v' x)) =
      fun y => 𝕄 (𝔈 (𝔢 (Fin.rev j))) (indexRevFun v' y) := by
    funext y
    simp only [indexRevFun, indexRevCoord_cliffordCoordMul, indexRevCoord_coordinates,
      indexRevAlgEquiv_ι, pointReverse_standardBasisVector]
  have hd' : ∀ y, HasLineDerivAt ℝ (indexRevFun v) (indexRevFun v' y) y
      (standardBasisVector (Fin.rev j)) := fun y => by
    have h2 := HasLineDerivAt.clm_apply_left (indexRevCoord n).toContinuousLinearMap
      (hd (pointReverse y))
    unfold HasLineDerivAt at h2 ⊢
    simp only [indexRevFun, pointReverse_add_smul, pointReverse_standardBasisVector, Fin.rev_rev]
    exact h2
  have h := boundaryFourier_ι_mul_lineDeriv (Fin.rev j) (integrable_indexRevFun hv)
    (integrable_indexRevFun hv') hd' (-pointReverse t)
  rw [boundaryFourierInv_apply_eq, boundaryFourierInv_apply_eq, hρ, h,
    coordReflect_gt_neg_pointReverse]
  have hj : (-pointReverse t) (Fin.rev j) = -t j := by simp [pointReverse]
  rw [hj, map_smul, smul_comm, neg_smul]

/-! ## The orientation relations from the first-order equation -/

theorem boundaryFourierInv_const_smul (c : ℝ)
    (v : EuclideanPoint n → EuclideanCliffordCoordinates n) (t : EuclideanPoint n) :
    boundaryFourierInv (fun x => c • v x) t = c • boundaryFourierInv v t := by
  simp only [boundaryFourierInv, map_smul, integral_smul, smul_comm c]

/-- `x ↦ G(x₀, x)` has the line derivative `∂ⱼ G(x₀, x)` on `x₀ > 0`. -/
theorem hasLineDerivAt_slice_of_pos {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1}) {y : ℝ} (hy : 0 < y) (j : Fin n) (x : EuclideanPoint n) :
    HasLineDerivAt ℝ (fun x => G (y, x)) (ckIterDeriv [some j] G (y, x)) x
      (standardBasisVector j) := by
  have hK := (contDiffAt_ckIterDeriv_of_pos hG [] (p := (y, x)) hy).differentiableAt (by simp)
  exact (hK.hasFDerivAt.comp x (hasFDerivAt_prodMk_right y x)).hasLineDerivAt _

/-- **The orientation relation from `∂₀ G = κ D G`** [BDS82, 31.5, proof, p. 255]: let `G` be
smooth on `x₀ > 0` with `∂₀ G = κ ∑ⱼ eⱼ ∂ⱼ G` there, all derivatives `O(e^{a x₀})` with the weight
`∏ (1 + xᵢ²)`, and `F⁻¹(G(x₀, ·))(t) = e^{−|t| x₀} b(t)` for every `x₀ > 0`. Then
`b(t) = κ Ωb(t)` for `t ≠ 0`: `F⁻¹` turns `∂₀` into `−|t|` and `D` into `−|t| Ω`. -/
theorem eq_smul_orientationOp_of_slice {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1}) (κ : ℝ)
    (hD : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      ckIterDeriv [none] G p = κ • ∑ j, 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] G p))
    {a : ℝ} (hb : ∀ A : List (Option (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A G p‖ ≤ C * Real.exp (a * p.1))
    {b : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hslice : ∀ y, 0 < y → boundaryFourierInv (fun x => G (y, x)) =
      fun t => Real.exp (-(euclideanAbs t * y)) • b t)
    {t : EuclideanPoint n} (ht : t ≠ 0) : b t = κ • orientationOp b t := by
  choose C hC using hb
  have hD0 : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv [] G p‖ ≤
        (|C []| + |C [none]|) * Real.exp (a * p.1) := fun p hp =>
    (hC [] p hp).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))) (Real.exp_pos _).le)
  have hD1 : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv [none] G p‖ ≤
        (|C []| + |C [none]|) * Real.exp (a * p.1) := fun p hp =>
    (hC [none] p hp).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))) (Real.exp_pos _).le)
  have hslice' : ∀ A : List (Option (Fin n)), ∀ y, 0 < y →
      Integrable fun x => ckIterDeriv A G (y, x) := fun A y hy =>
    integrable_slice_of_pos (contDiffOn_ckIterDeriv isOpen_upperHalf hG A) (hC A) hy
  set r := euclideanAbs t
  have hr : r ≠ 0 := euclideanAbs_ne_zero ht
  -- `∂₀` becomes `−|t|`
  have h1 : HasDerivAt (fun y => boundaryFourierInv (fun x => ckIterDeriv [] G (y, x)) t)
      (boundaryFourierInv (fun x => ckIterDeriv [none] G (1, x)) t) 1 :=
    hasDerivAt_boundaryFourierInv_slice_of_pos hG [] hD0 hD1 t one_pos
  have h2 : HasDerivAt (fun y => boundaryFourierInv (fun x => ckIterDeriv [] G (y, x)) t)
      ((Real.exp (-(r * 1)) * -r) • b t) 1 := by
    have he : HasDerivAt (fun y => Real.exp (-(r * y)) • b t) ((Real.exp (-(r * 1)) * -r) • b t)
        1 := by
      have := (((hasDerivAt_id (1 : ℝ)).const_mul r).neg.exp).smul_const (b t)
      simpa using this
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds one_pos] with y hy
    exact congrFun (hslice y hy) t
  have hdt := h1.unique h2
  -- `D` becomes `−|t| Ω`
  have hterm : ∀ j, boundaryFourierInv (fun x => 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] G (1, x))) t =
      -(t j • (Real.exp (-(r * 1)) • b (reflectBefore j t))) := fun j => by
    rw [boundaryFourierInv_ι_mul_lineDeriv j (hslice' [] 1 one_pos) (hslice' [some j] 1 one_pos)
      (hasLineDerivAt_slice_of_pos hG one_pos j)]
    have h0 : (fun x => ckIterDeriv [] G (1, x)) = fun x => G (1, x) := rfl
    rw [h0, hslice 1 one_pos]
    simp only [euclideanAbs_reflectBefore, r]
  have hsum : boundaryFourierInv (fun x => ckIterDeriv [none] G (1, x)) t =
      κ • -(Real.exp (-(r * 1)) • (r • orientationOp b t)) := by
    have hfun : (fun x => ckIterDeriv [none] G (1, x)) =
        fun x => κ • ∑ j, 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] G (1, x)) :=
      funext fun x => hD (1, x) one_pos
    rw [hfun, boundaryFourierInv_const_smul, boundaryFourierInv_sum _ fun j _ =>
      (𝕄 (𝔈 (𝔢 j))).integrable_comp (hslice' [some j] 1 one_pos)]
    simp only [hterm, Finset.sum_neg_distrib, orientationOp, smul_smul, Finset.smul_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [r] at hr ⊢
    field_simp
  rw [hsum] at hdt
  have he : Real.exp (-(r * 1)) * -r ≠ 0 :=
    mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.2 hr)
  refine smul_right_injective _ he ?_
  simp only
  rw [← hdt]
  module

/-! ## The decay of the boundary data -/

/-- **Uniform weighted bounds for the inverse transforms of the slices**: for `G` smooth on
`x₀ > 0` with `∏ (1 + xᵢ²) |∂^α G(x)|` bounded there for every `α`, `|t^β F⁻¹(c ∂^α G(x₀, ·))(t)|`
is bounded uniformly in `x₀ > 0`; by `|tⱼ| |F⁻¹v(t)| = |F⁻¹(eⱼ ∂ⱼ v)(S₁ ⋯ Sⱼ₋₁ t)|`
(`boundaryFourierInv_ι_mul_lineDeriv`). -/
theorem exists_prod_abs_mul_norm_boundaryFourierInv_slice_le
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1})
    (hb : ∀ A : List (Option (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A G p‖ ≤ C) :
    ∀ (L : List (Fin n)) (c : EuclideanCliffordCoordinates n) (A : List (Option (Fin n))), ∃ K,
      ∀ y, 0 < y → ∀ t, (L.map fun j => |t j|).prod *
        ‖boundaryFourierInv (fun x => 𝕄 c (ckIterDeriv A G (y, x))) t‖ ≤ K
  | [], c, A => by
    obtain ⟨C, hC⟩ := hb A
    obtain ⟨I, hI⟩ : ∃ I, I = ∫ x : EuclideanPoint n, ∏ i, (1 + x i ^ 2)⁻¹ := ⟨_, rfl⟩
    obtain ⟨k, hk_def⟩ : ∃ k, k = ((2 * Real.pi) ^ n)⁻¹ *
      (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) := ⟨_, rfl⟩
    refine ⟨k * (‖𝕄 c‖ * (C * I)), fun y hy t => ?_⟩
    have hi : Integrable fun x => ckIterDeriv A G (y, x) :=
      integrable_slice_of_pos (contDiffOn_ckIterDeriv isOpen_upperHalf hG A) (C := C) (a := 0)
        (fun p hp => by simpa using hC p hp) hy
    have h1 := norm_boundaryFourierInv_le ((𝕄 c).integrable_comp hi) t
    have h2 : ∫ x, ‖𝕄 c (ckIterDeriv A G (y, x))‖ ≤ ‖𝕄 c‖ * (C * I) := by
      rw [hI, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono ((𝕄 c).integrable_comp hi).norm
        ((integrable_prod_inv_one_add_sq.const_mul _).const_mul _) fun x => ?_
      have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
      show ‖𝕄 c (ckIterDeriv A G (y, x))‖ ≤ ‖𝕄 c‖ * (C * ∏ i, (1 + x i ^ 2)⁻¹)
      refine ((𝕄 c).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact hC (y, x) hy
    have hk : 0 ≤ k := by
      rw [hk_def]; have := cliffordExpFactorBound_nonneg (n := n); positivity
    simp only [List.map_nil, List.prod_nil, one_mul]
    calc ‖boundaryFourierInv (fun x => 𝕄 c (ckIterDeriv A G (y, x))) t‖
        ≤ k * ∫ x, ‖𝕄 c (ckIterDeriv A G (y, x))‖ := h1.trans_eq (by rw [hk_def]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hk
  | j :: L, c, A => by
    obtain ⟨K, hK⟩ :=
      exists_prod_abs_mul_norm_boundaryFourierInv_slice_le hG hb L (𝕄 (𝔈 (𝔢 j)) c) (some j :: A)
    refine ⟨K, fun y hy t => ?_⟩
    have hint : ∀ A' : List (Option (Fin n)), Integrable fun x => 𝕄 c (ckIterDeriv A' G (y, x)) :=
      fun A' => by
        obtain ⟨C, hC⟩ := hb A'
        exact (𝕄 c).integrable_comp (integrable_slice_of_pos
          (contDiffOn_ckIterDeriv isOpen_upperHalf hG A') (C := C) (a := 0)
          (fun p hp => by simpa using hC p hp) hy)
    have hd : ∀ x, HasLineDerivAt ℝ (fun x => 𝕄 c (ckIterDeriv A G (y, x)))
        (𝕄 c (ckIterDeriv (some j :: A) G (y, x))) x (standardBasisVector j) := fun x =>
      HasLineDerivAt.clm_apply_left (𝕄 c)
        (hasLineDerivAt_slice_of_pos (contDiffOn_ckIterDeriv isOpen_upperHalf hG A) hy j x)
    set s := reflectBefore j t
    have h := boundaryFourierInv_ι_mul_lineDeriv j (hint A) (hint (some j :: A)) hd s
    rw [reflectBefore_reflectBefore_self] at h
    have hfun : (fun x => 𝕄 (𝔈 (𝔢 j)) (𝕄 c (ckIterDeriv (some j :: A) G (y, x)))) =
        fun x => 𝕄 (𝕄 (𝔈 (𝔢 j)) c) (ckIterDeriv (some j :: A) G (y, x)) :=
      funext fun x => cliffordCoordMulCLM_assoc _ _ _
    rw [hfun] at h
    have hsj : s j = t j := reflectBefore_apply_self j t
    have hprod : (L.map fun i => |s i|).prod = (L.map fun i => |t i|).prod := by
      congr 1; exact List.map_congr_left fun i _ => abs_coordReflect_apply _ t i
    have hs := hK y hy s
    rw [h, norm_neg, norm_smul, Real.norm_eq_abs, hsj, hprod] at hs
    rw [List.map_cons, List.prod_cons]
    calc |t j| * (L.map fun i => |t i|).prod *
          ‖boundaryFourierInv (fun x => 𝕄 c (ckIterDeriv A G (y, x))) t‖
        = (L.map fun i => |t i|).prod *
          (|t j| * ‖boundaryFourierInv (fun x => 𝕄 c (ckIterDeriv A G (y, x))) t‖) := by ring
      _ ≤ K := hs

/-- **The boundary datum decreases rapidly in value**: if moreover
`F⁻¹(G(x₀, ·))(t) = e^{−|t| x₀} b(t)` for every `x₀ > 0`, then `|t^β b(t)|` is bounded, letting
`x₀ → 0+` in the uniform bounds. -/
theorem exists_prod_abs_mul_norm_le_of_slice
    {G : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hG : ContDiffOn ℝ ∞ G {p | 0 < p.1})
    (hb : ∀ A : List (Option (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A G p‖ ≤ C)
    {b : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hslice : ∀ y, 0 < y → boundaryFourierInv (fun x => G (y, x)) =
      fun t => Real.exp (-(euclideanAbs t * y)) • b t) (L : List (Fin n)) :
    ∃ K, ∀ t, (L.map fun j => |t j|).prod * ‖b t‖ ≤ K := by
  obtain ⟨K, hK⟩ := exists_prod_abs_mul_norm_boundaryFourierInv_slice_le hG hb L (𝔈 1) []
  refine ⟨K, fun t => ?_⟩
  set P := (L.map fun j => |t j|).prod
  have hle : ∀ y, 0 < y → P * (Real.exp (-(euclideanAbs t * y)) * ‖b t‖) ≤ K := fun y hy => by
    have h := hK y hy t
    have hfun : (fun x => 𝕄 (𝔈 1) (ckIterDeriv [] G (y, x))) = fun x => G (y, x) :=
      funext fun x => cliffordCoordMul_one_left _
    rw [hfun, hslice y hy, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h
    exact h
  have hc : Continuous fun y : ℝ => P * (Real.exp (-(euclideanAbs t * y)) * ‖b t‖) := by
    fun_prop
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at ht
  exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun y hy => hle y hy)

/-- From `C e^{a x₀}`, `a ≤ 0`, to a uniform bound on `x₀ > 0`. -/
theorem exists_le_of_le_exp {E : ℝ × EuclideanPoint n → ℝ} {a : ℝ} (ha : a ≤ 0)
    (h : ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → E p ≤ C * Real.exp (a * p.1)) :
    ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → E p ≤ C := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, fun p hp => (hC p hp).trans ?_⟩
  calc C * Real.exp (a * p.1) ≤ |C| * Real.exp (a * p.1) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ha hp.le)) (abs_nonneg _)
    _ = |C| := mul_one _

/-! ## Lemma 31.5 on the Fourier side, with the orientation -/

theorem orientationOp_zero_point {V : Type*} [AddCommGroup V] [Module ℝ V]
    (u : EuclideanPoint n → V) : orientationOp u 0 = 0 := by
  simp [orientationOp]

/-- The monogenic equation `∂₀ f = −∑ⱼ eⱼ ∂ⱼ f` in coordinates, on an open set. -/
theorem ckIterDeriv_none_eq_of_monogenic {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {U : Set (ℝ × EuclideanPoint n)} (hU : IsOpen U) (hf : SmoothCKMonogenicOnNhd f U)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ U) :
    ckIterDeriv [none] (ckCoordinates f) p =
      -∑ j, 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] (ckCoordinates f) p) := by
  obtain ⟨hG, hD⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hU).1 hf
  have h := ckCoordinates_smoothCKDirac ((hG.contDiffAt (hU.mem_nhds hp)).differentiableAt
    (by simp))
  rw [hD hp, Pi.zero_apply, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h.symm

/-- `t ↦ e^{|t|} w(t)` is smooth for `w` smooth and vanishing in `B̄(0, R)`, `R > 0`. -/
theorem contDiff_exp_euclideanAbs_smul {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : ContDiff ℝ ∞ w) {R : ℝ} (hR0 : 0 < R) (hR : ∀ t, euclideanAbs t ≤ R → w t = 0) :
    ContDiff ℝ ∞ fun t => Real.exp (euclideanAbs t) • w t :=
  contDiff_smul_of_contDiffOn_ne_zero (Real.contDiff_exp.comp_contDiffOn contDiffOn_euclideanAbs)
    hw (zero_notMem_tsupport_of_le hR0 hR)

/-- **[BDS82, 31.5, proof, p. 255] on the Fourier side, `x₀ > 0`, with the orientation**: for `f`
left monogenic on `x₀ > 0` with `|x^β ∂^α f(x)| ≤ C e^{(ε − R) x₀}` there for `0 < ε < R`, `R > 0`,
and all multi-indices, there is a smooth `b` vanishing in `B̄(0, R)` with `Ωb = −b`, i.e.
`b = P₊b`, and, for every `x₀ > 0`, `F⁻¹(f(x₀, ·))(t) = e^{−|t| x₀} b(t)` rapidly decreasing and
`f(x₀, ·) = F(e^{−|t| x₀} b)`. -/
theorem exists_boundaryFourierInv_slice_eq_orientation_pos
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | 0 < p.1}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → (L.map fun j => |p.2 j|).prod *
        ‖ckIterDeriv A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * p.1)) :
    ∃ b : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ b ∧
      (∀ t, euclideanAbs t ≤ R → b t = 0) ∧ (∀ t, orientationOp b t = -b t) ∧
      (∀ L : List (Fin n), ∃ K, ∀ t, (L.map fun j => |t j|).prod * ‖b t‖ ≤ K) ∧
      ∀ x₀ : ℝ, 0 < x₀ →
        IsRapidlyDecreasing (fun t => Real.exp (-(euclideanAbs t * x₀)) • b t) ∧
        boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
          (fun t => Real.exp (-(euclideanAbs t * x₀)) • b t) ∧
        (fun x => 𝔈 (f (x₀, x))) =
          boundaryFourier (fun t => Real.exp (-(euclideanAbs t * x₀)) • b t) := by
  obtain ⟨b, -, hb0, hb⟩ := exists_boundaryFourierInv_slice_eq_of_monogenic_pos hf hR0 hgrowth
  have hG := ((smoothCKMonogenicOnNhd_iff_of_isOpen isOpen_upperHalf).1 hf).1
  have hD : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → ckIterDeriv [none] (ckCoordinates f) p =
      (-1 : ℝ) • ∑ j, 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] (ckCoordinates f) p) := fun p hp => by
    rw [neg_one_smul]
    exact ckIterDeriv_none_eq_of_monogenic isOpen_upperHalf hf hp
  have hB : ∀ A : List (Option (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A (ckCoordinates f) p‖ ≤
        C * Real.exp ((R / 2 - R) * p.1) := fun A =>
    exists_prod_one_add_sq_mul_norm_le_on (S := {p | 0 < p.1})
      (e := fun p => Real.exp ((R / 2 - R) * p.1))
      fun L => hgrowth (R / 2) (by linarith) (by linarith) A L
  have hrd : ∀ x₀ : ℝ, 0 < x₀ →
      IsRapidlyDecreasing (fun t => Real.exp (-(euclideanAbs t * x₀)) • b t) := fun x₀ hx₀ => by
    rw [← (hb x₀ hx₀).2.1]
    exact (hb x₀ hx₀).1.boundaryFourierInv
  have hsmooth : ContDiff ℝ ∞ b := by
    have h := contDiff_exp_euclideanAbs_smul (hrd 1 one_pos).1 hR0 fun t ht => by
      simp [hb0 t ht]
    convert h using 1
    funext t
    rw [smul_smul, ← Real.exp_add, mul_one, add_neg_cancel, Real.exp_zero, one_smul]
  have hdec := exists_prod_abs_mul_norm_le_of_slice hG (fun A => exists_le_of_le_exp
    (E := fun p => (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A (ckCoordinates f) p‖)
    (by linarith) (hB A)) (fun y hy => (hb y hy).2.1)
  refine ⟨b, hsmooth, hb0, fun t => ?_, hdec, fun x₀ hx₀ => ⟨hrd x₀ hx₀, (hb x₀ hx₀).2⟩⟩
  by_cases ht : t = 0
  · subst ht
    rw [orientationOp_zero_point, hb0 0 (by simp [euclideanAbs] ; exact hR0.le), neg_zero]
  · have h := eq_smul_orientationOp_of_slice hG (-1) hD hB
      (fun y hy => (hb y hy).2.1) ht
    rw [h, neg_one_smul, neg_neg]

/-- **[BDS82, 31.5, proof, p. 255] on the Fourier side, `x₀ < 0`, with the orientation**: for `f`
left monogenic on `x₀ < 0` with `|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}` there for `0 < ε < R`,
`R > 0`, and all multi-indices, there is a smooth `c` vanishing in `B̄(0, R)` with `Ωc = c`, i.e.
`c = P₋c`, and, for every `x₀ < 0`, `F⁻¹(f(x₀, ·))(t) = e^{|t| x₀} c(t)` rapidly decreasing and
`f(x₀, ·) = F(e^{|t| x₀} c)`; by the reflection `x₀ ↦ −x₀`, which turns `∂₀ = −D` into
`∂₀ = D`. -/
theorem exists_boundaryFourierInv_slice_eq_orientation_neg
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | p.1 < 0}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, p.1 < 0 → (L.map fun j => |p.2 j|).prod *
        ‖ckIterDeriv A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * |p.1|)) :
    ∃ c : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ c ∧
      (∀ t, euclideanAbs t ≤ R → c t = 0) ∧ (∀ t, orientationOp c t = c t) ∧
      (∀ L : List (Fin n), ∃ K, ∀ t, (L.map fun j => |t j|).prod * ‖c t‖ ≤ K) ∧
      ∀ x₀ : ℝ, x₀ < 0 →
        IsRapidlyDecreasing (fun t => Real.exp (euclideanAbs t * x₀) • c t) ∧
        boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
          (fun t => Real.exp (euclideanAbs t * x₀) • c t) ∧
        (fun x => 𝔈 (f (x₀, x))) =
          boundaryFourier (fun t => Real.exp (euclideanAbs t * x₀) • c t) := by
  obtain ⟨c, -, hc0, hc⟩ := exists_boundaryFourierInv_slice_eq_of_monogenic_neg hf hR0 hgrowth
  have hU : IsOpen {p : ℝ × EuclideanPoint n | p.1 < 0} := isOpen_lt continuous_fst
    continuous_const
  obtain ⟨hG, -⟩ := (smoothCKMonogenicOnNhd_iff_of_isOpen hU).1 hf
  set G := ckCoordinates f
  have hneg : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → reflectFst n p ∈ {p | p.1 < 0} :=
    fun p hp => by
      show (reflectFst n p).1 < 0
      simp only [reflectFst_apply]; linarith
  have hG' : ContDiffOn ℝ ∞ (G ∘ reflectFst n) {p | 0 < p.1} :=
    hG.comp (reflectFst n).contDiff.contDiffOn fun p hp => hneg p hp
  have hrefl := ckIterDeriv_comp_reflectFst hG
  have hD : ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → ckIterDeriv [none] (G ∘ reflectFst n) p =
      (1 : ℝ) • ∑ j, 𝕄 (𝔈 (𝔢 j)) (ckIterDeriv [some j] (G ∘ reflectFst n) p) := fun p hp => by
    have h := ckIterDeriv_none_eq_of_monogenic hU hf (hneg p hp)
    rw [hrefl [none] p hp, one_smul]
    simp only [fun j => hrefl [some j] p hp, List.count_cons, List.count_nil]
    simp only [G] at h ⊢
    rw [h]
    simp
  have hgrowth' : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, 0 < p.1 → (L.map fun j => |p.2 j|).prod *
        ‖ckIterDeriv A (G ∘ reflectFst n) p‖ ≤ C * Real.exp ((ε - R) * p.1) :=
    fun ε hε hεR A L => by
      obtain ⟨C, hC⟩ := hgrowth ε hε hεR A L
      refine ⟨C, fun p hp => ?_⟩
      have h := hC (reflectFst n p) (hneg p hp)
      simp only [reflectFst_apply, abs_neg, abs_of_pos hp] at h
      rw [hrefl A p hp, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact h
  have hB : ∀ A : List (Option (Fin n)), ∃ C, ∀ p : ℝ × EuclideanPoint n, 0 < p.1 →
      (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A (G ∘ reflectFst n) p‖ ≤
        C * Real.exp ((R / 2 - R) * p.1) := fun A =>
    exists_prod_one_add_sq_mul_norm_le_on (S := {p | 0 < p.1})
      (e := fun p => Real.exp ((R / 2 - R) * p.1))
      fun L => hgrowth' (R / 2) (by linarith) (by linarith) A L
  have hsl : ∀ y : ℝ, (fun x => (G ∘ reflectFst n) (y, x)) = fun x => 𝔈 (f (-y, x)) :=
    fun y => by funext x; simp [G, ckCoordinates]
  have hslice : ∀ y, 0 < y → boundaryFourierInv (fun x => (G ∘ reflectFst n) (y, x)) =
      fun t => Real.exp (-(euclideanAbs t * y)) • c t := fun y hy => by
    rw [hsl, (hc (-y) (by linarith)).2.1]
    funext t
    rw [mul_neg]
  have hrd : ∀ x₀ : ℝ, x₀ < 0 →
      IsRapidlyDecreasing (fun t => Real.exp (euclideanAbs t * x₀) • c t) := fun x₀ hx₀ => by
    rw [← (hc x₀ hx₀).2.1]
    exact (hc x₀ hx₀).1.boundaryFourierInv
  have hsmooth : ContDiff ℝ ∞ c := by
    have h := contDiff_exp_euclideanAbs_smul (hrd (-1) (by norm_num)).1 hR0 fun t ht => by
      simp [hc0 t ht]
    convert h using 1
    funext t
    rw [smul_smul, ← Real.exp_add, mul_neg_one, add_neg_cancel, Real.exp_zero, one_smul]
  have hdec := exists_prod_abs_mul_norm_le_of_slice hG' (fun A => exists_le_of_le_exp
    (E := fun p => (∏ i, (1 + p.2 i ^ 2)) * ‖ckIterDeriv A (G ∘ reflectFst n) p‖)
    (by linarith) (hB A)) hslice
  refine ⟨c, hsmooth, hc0, fun t => ?_, hdec, fun x₀ hx₀ => ⟨hrd x₀ hx₀, (hc x₀ hx₀).2⟩⟩
  by_cases ht : t = 0
  · subst ht
    rw [orientationOp_zero_point, hc0 0 (by simp [euclideanAbs]; exact hR0.le)]
  · have h := eq_smul_orientationOp_of_slice hG' 1 hD hB hslice ht
    rw [h, one_smul]

/-! ## The self-adjointness of `Ω` beyond compact supports -/

theorem abs_le_euclideanAbs (t : EuclideanPoint n) (j : Fin n) : |t j| ≤ euclideanAbs t :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => t i ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j))

theorem abs_inv_euclideanAbs_mul_le_one (t : EuclideanPoint n) (j : Fin n) :
    |(euclideanAbs t)⁻¹ * t j| ≤ 1 := by
  rw [abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (∑ i, t i ^ 2)) with h | h
  · rw [← h, inv_zero, zero_mul]; exact zero_le_one
  · rw [inv_mul_le_iff₀ h, mul_one]; exact abs_le_euclideanAbs t j

theorem reflectBefore_zero (j : Fin n) : reflectBefore j (0 : EuclideanPoint n) = 0 := by
  funext i; simp [reflectBefore, coordReflect]

section Duality

variable {G : EuclideanPoint n → EuclideanCliffordAlgebra n}
  (hG : ContinuousOn (fun t : EuclideanPoint n => euclideanCliffordCoordinateEquiv n (G t))
    {t | t ≠ 0}) {M : ℝ}
  (hM : ∀ t, ‖euclideanCliffordCoordinateEquiv n (G t)‖ ≤ M)
  {v : EuclideanPoint n → EuclideanCliffordCoordinates n} (hv : Continuous v)
  (hvi : Integrable v) (h0 : (0 : EuclideanPoint n) ∉ tsupport v)
include hG hM hv hvi h0

theorem integrable_orientation_left_of_integrable (j : Fin n) :
    Integrable fun t => ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G t)) (v (reflectBefore j t)) := by
  have hK : IsClosed (reflectBefore j ⁻¹' tsupport v) :=
    (isClosed_tsupport v).preimage (continuous_coordReflect _)
  have hc : Continuous fun t => ((euclideanAbs t)⁻¹ * t j) •
      𝕄 (𝔈 (G t)) (v (reflectBefore j t)) := by
    refine continuous_of_continuousOn_ne_zero ?_ hK (by simpa [reflectBefore_zero] using h0)
      fun t ht => ?_
    · refine (continuousOn_euclideanAbs_inv.mul (continuous_apply j).continuousOn).smul ?_
      exact ((𝕄).continuous.comp_continuousOn hG).clm_apply
        (hv.comp (continuous_coordReflect _)).continuousOn
    · rw [image_eq_zero_of_notMem_tsupport ht, map_zero, smul_zero]
  have hvj : Integrable fun t => v (reflectBefore j t) :=
    (measurePreserving_coordReflect _).integrable_comp_of_integrable hvi
  refine (hvj.norm.const_mul (‖𝕄‖ * M)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |(euclideanAbs t)⁻¹ * t j| * ‖𝕄 (𝔈 (G t)) (v (reflectBefore j t))‖
      ≤ 1 * (‖𝕄‖ * M * ‖v (reflectBefore j t)‖) := by
        gcongr
        · exact abs_inv_euclideanAbs_mul_le_one t j
        · exact ((𝕄).le_opNorm₂ _ _).trans (by gcongr; exact hM t)
    _ = _ := one_mul _

theorem integrable_orientation_right_of_integrable (j : Fin n) :
    Integrable fun t => ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G (reflectBefore j t))) (v t) := by
  have hc : Continuous fun t => ((euclideanAbs t)⁻¹ * t j) •
      𝕄 (𝔈 (G (reflectBefore j t))) (v t) := by
    refine continuous_of_continuousOn_ne_zero ?_ (isClosed_tsupport v) h0 fun t ht => ?_
    · refine (continuousOn_euclideanAbs_inv.mul (continuous_apply j).continuousOn).smul ?_
      have hG' : ContinuousOn (fun t => 𝔈 (G (reflectBefore j t))) {t | t ≠ 0} :=
        hG.comp (continuous_coordReflect _).continuousOn fun t ht => reflectBefore_ne_zero ht
      exact ((𝕄).continuous.comp_continuousOn hG').clm_apply hv.continuousOn
    · rw [image_eq_zero_of_notMem_tsupport ht, map_zero, smul_zero]
  refine (hvi.norm.const_mul (‖𝕄‖ * M)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [norm_smul, Real.norm_eq_abs]
  calc |(euclideanAbs t)⁻¹ * t j| * ‖𝕄 (𝔈 (G (reflectBefore j t))) (v t)‖
      ≤ 1 * (‖𝕄‖ * M * ‖v t‖) := by
        gcongr
        · exact abs_inv_euclideanAbs_mul_le_one t j
        · exact ((𝕄).le_opNorm₂ _ _).trans (by gcongr; exact hM _)
    _ = _ := one_mul _

theorem integrable_kernel_mul_of_integrable :
    Integrable fun t => 𝕄 (𝔈 (G t)) (v t) := by
  have hc : Continuous fun t => 𝕄 (𝔈 (G t)) (v t) :=
    continuous_of_continuousOn_ne_zero (((𝕄).continuous.comp_continuousOn hG).clm_apply
      hv.continuousOn) (isClosed_tsupport v) h0 fun t ht => by
        rw [image_eq_zero_of_notMem_tsupport ht, map_zero]
  refine (hvi.norm.const_mul (‖𝕄‖ * M)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => ((𝕄).le_opNorm₂ _ _).trans (by gcongr; exact hM t))

theorem integrable_kernel_mul_orientationOp_of_integrable :
    Integrable fun t => 𝕄 (𝔈 (G t)) (orientationOp v t) := by
  refine (integrable_finsetSum Finset.univ fun j _ =>
    integrable_orientation_left_of_integrable hG hM hv hvi h0 j).congr
    (Eventually.of_forall fun t => ?_)
  simp only [orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul]

theorem integrable_orientationOp_kernel_mul_of_integrable :
    Integrable fun t => 𝕄 (𝔈 (orientationOp G t)) (v t) := by
  refine (integrable_finsetSum Finset.univ fun j _ =>
    integrable_orientation_right_of_integrable hG hM hv hvi h0 j).congr
    (Eventually.of_forall fun t => ?_)
  simp only [Finset.sum_apply, orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul,
    FunLike.coe_sum, FunLike.coe_smul, Pi.smul_apply]

/-- **`Ω` is self-adjoint on integrable functions**: `∫ G Ωv = ∫ ΩG v` for `G` bounded and
continuous off the origin and `v` continuous, integrable and vanishing near the origin; by
`t ↦ S₁ ⋯ Sⱼ₋₁ t` in the `j`-th term, as `integral_orientationOp_comm`. -/
theorem integral_orientationOp_comm_of_integrable :
    ∫ t, 𝕄 (𝔈 (G t)) (orientationOp v t) = ∫ t, 𝕄 (𝔈 (orientationOp G t)) (v t) := by
  have hL : ∀ t, 𝕄 (𝔈 (G t)) (orientationOp v t) =
      ∑ j, ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G t)) (v (reflectBefore j t)) := fun t => by
    simp only [orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul]
  have hR : ∀ t, 𝕄 (𝔈 (orientationOp G t)) (v t) =
      ∑ j, ((euclideanAbs t)⁻¹ * t j) • 𝕄 (𝔈 (G (reflectBefore j t))) (v t) := fun t => by
    simp only [orientationOp, map_smul, map_sum, Finset.smul_sum, smul_smul,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply]
  simp_rw [hL, hR]
  rw [integral_finsetSum _ fun j _ => integrable_orientation_left_of_integrable hG hM hv hvi h0 j,
    integral_finsetSum _ fun j _ => integrable_orientation_right_of_integrable hG hM hv hvi h0 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_comp_coordReflect (Finset.univ.filter (· < j))]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [show coordReflect (Finset.univ.filter (· < j)) t = reflectBefore j t from rfl,
    euclideanAbs_reflectBefore, reflectBefore_apply_self, reflectBefore_reflectBefore_self]

/-- `∫ P₊G v = ∫ G P₊v`. -/
theorem integral_orientationUpper_kernel_mul_of_integrable :
    ∫ t, 𝕄 (𝔈 (orientationUpper G t)) (v t) = ∫ t, 𝕄 (𝔈 (G t)) (orientationUpper v t) := by
  have hl : ∀ t, 𝕄 (𝔈 (orientationUpper G t)) (v t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (v t) - 𝕄 (𝔈 (orientationOp G t)) (v t)) := fun t => by
    simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub,
      smul_apply, sub_apply]
  have hr : ∀ t, 𝕄 (𝔈 (G t)) (orientationUpper v t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (v t) - 𝕄 (𝔈 (G t)) (orientationOp v t)) := fun t => by
    rw [orientationUpper, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub]
  simp_rw [hl, hr]
  rw [integral_smul, integral_smul,
    integral_sub (integrable_kernel_mul_of_integrable hG hM hv hvi h0)
      (integrable_orientationOp_kernel_mul_of_integrable hG hM hv hvi h0),
    integral_sub (integrable_kernel_mul_of_integrable hG hM hv hvi h0)
      (integrable_kernel_mul_orientationOp_of_integrable hG hM hv hvi h0),
    integral_orientationOp_comm_of_integrable hG hM hv hvi h0]

/-- `∫ P₋G v = ∫ G P₋v`. -/
theorem integral_orientationLower_kernel_mul_of_integrable :
    ∫ t, 𝕄 (𝔈 (orientationLower G t)) (v t) = ∫ t, 𝕄 (𝔈 (G t)) (orientationLower v t) := by
  have hl : ∀ t, 𝕄 (𝔈 (orientationLower G t)) (v t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (v t) + 𝕄 (𝔈 (orientationOp G t)) (v t)) := fun t => by
    simp only [orientationLower, Pi.smul_apply, Pi.add_apply, map_smul, map_add,
      smul_apply, add_apply]
  have hr : ∀ t, 𝕄 (𝔈 (G t)) (orientationLower v t) =
      (1 / 2 : ℝ) • (𝕄 (𝔈 (G t)) (v t) + 𝕄 (𝔈 (G t)) (orientationOp v t)) := fun t => by
    rw [orientationLower, Pi.smul_apply, Pi.add_apply, map_smul, map_add]
  simp_rw [hl, hr]
  rw [integral_smul, integral_smul,
    integral_add (integrable_kernel_mul_of_integrable hG hM hv hvi h0)
      (integrable_orientationOp_kernel_mul_of_integrable hG hM hv hvi h0),
    integral_add (integrable_kernel_mul_of_integrable hG hM hv hvi h0)
      (integrable_kernel_mul_orientationOp_of_integrable hG hM hv hvi h0),
    integral_orientationOp_comm_of_integrable hG hM hv hvi h0]

end Duality

/-! ## The Laplace transforms beyond compact supports -/

section Laplace

variable {u : EuclideanPoint n → EuclideanCliffordCoordinates n} (hu : Continuous u)
  (h0 : (0 : EuclideanPoint n) ∉ tsupport u) (p : ℝ × EuclideanPoint n)
include hu h0

omit hu in
theorem zero_notMem_tsupport_smul {e : EuclideanPoint n → ℝ} :
    (0 : EuclideanPoint n) ∉ tsupport fun t => e t • u t :=
  fun h => h0 (tsupport_smul_subset_right e u h)

omit hu h0 in
theorem orientationUpper_radial_smul (e : ℝ → ℝ) (t : EuclideanPoint n) :
    orientationUpper (fun s => e (euclideanAbs s) • u s) t =
      e (euclideanAbs t) • orientationUpper u t := by
  simp only [orientationUpper, Pi.smul_apply, Pi.sub_apply,
    orientationOp_radial_smul e u t, smul_sub, smul_comm (e _) (1 / 2 : ℝ)]

omit hu h0 in
theorem orientationLower_radial_smul (e : ℝ → ℝ) (t : EuclideanPoint n) :
    orientationLower (fun s => e (euclideanAbs s) • u s) t =
      e (euclideanAbs t) • orientationLower u t := by
  simp only [orientationLower, Pi.smul_apply, Pi.add_apply,
    orientationOp_radial_smul e u t, smul_add, smul_comm (e _) (1 / 2 : ℝ)]

/-- **`L₊u = F(e^{−|t| x₀} P₊u)` beyond compact supports**: for `u` continuous, vanishing near the
origin, with `e^{−|t| x₀} u` integrable, as `cliffordLaplaceUpper_eq_boundaryFourier`. -/
theorem cliffordLaplaceUpper_eq_boundaryFourier_of_integrable
    (hi : Integrable fun t => Real.exp (-(euclideanAbs t * p.1)) • u t) :
    𝔈 (cliffordLaplaceUpper u p) =
      boundaryFourier (fun t => Real.exp (-(euclideanAbs t * p.1)) • orientationUpper u t) p.2 := by
  set v := fun t => Real.exp (-(euclideanAbs t * p.1)) • u t
  have hv : Continuous v := (by fun_prop : Continuous fun t : EuclideanPoint n =>
    Real.exp (-(euclideanAbs t * p.1))).smul hu
  have h := integral_orientationUpper_kernel_mul_of_integrable
    (G := fun s => cliffordExpBoundary s p.2)
    (continuous_cliffordExpBoundary_left p.2).continuousOn
    (norm_cliffordExpBoundary_le · p.2) hv hi (zero_notMem_tsupport_smul h0)
  simp only [cliffordLaplaceUpper, LinearEquiv.apply_symm_apply, cliffordExpUpper_eq,
    boundaryFourier]
  have hl : ∀ t, 𝕄 (𝔈 (Real.exp (-(euclideanAbs t * p.1)) •
      orientationUpper (fun s => cliffordExpBoundary s p.2) t)) (u t) =
      𝕄 (𝔈 (orientationUpper (fun s => cliffordExpBoundary s p.2) t)) (v t) := fun t => by
    simp only [v, map_smul, smul_apply]
  have hr : ∀ t, 𝕄 (𝔈 (cliffordExpBoundary t p.2)) (orientationUpper v t) =
      𝕄 (𝔈 (cliffordExpBoundary t p.2))
        (Real.exp (-(euclideanAbs t * p.1)) • orientationUpper u t) := fun t => by
    simp only [v]
    rw [orientationUpper_radial_smul (u := u) (fun r => Real.exp (-(r * p.1)))]
  simp_rw [hl, h, hr]

/-- **`L₋u = −F(e^{|t| x₀} P₋u)` beyond compact supports**: for `u` continuous, vanishing near the
origin, with `e^{|t| x₀} u` integrable. -/
theorem cliffordLaplaceLower_eq_neg_boundaryFourier_of_integrable
    (hi : Integrable fun t => Real.exp (euclideanAbs t * p.1) • u t) :
    𝔈 (cliffordLaplaceLower u p) =
      -boundaryFourier (fun t => Real.exp (euclideanAbs t * p.1) • orientationLower u t) p.2 := by
  set v := fun t => Real.exp (euclideanAbs t * p.1) • u t
  have hv : Continuous v := (by fun_prop : Continuous fun t : EuclideanPoint n =>
    Real.exp (euclideanAbs t * p.1)).smul hu
  have h := integral_orientationLower_kernel_mul_of_integrable
    (G := fun s => cliffordExpBoundary s p.2)
    (continuous_cliffordExpBoundary_left p.2).continuousOn
    (norm_cliffordExpBoundary_le · p.2) hv hi (zero_notMem_tsupport_smul h0)
  simp only [cliffordLaplaceLower, LinearEquiv.apply_symm_apply, cliffordExpLower_eq,
    boundaryFourier]
  have hl : ∀ t, 𝕄 (𝔈 (-(Real.exp (euclideanAbs t * p.1) •
      orientationLower (fun s => cliffordExpBoundary s p.2) t))) (u t) =
      -𝕄 (𝔈 (orientationLower (fun s => cliffordExpBoundary s p.2) t)) (v t) := fun t => by
    simp only [v, map_neg, map_smul, neg_apply,
      smul_apply]
  have hr : ∀ t, 𝕄 (𝔈 (cliffordExpBoundary t p.2)) (orientationLower v t) =
      𝕄 (𝔈 (cliffordExpBoundary t p.2))
        (Real.exp (euclideanAbs t * p.1) • orientationLower u t) := fun t => by
    simp only [v]
    rw [orientationLower_radial_smul (u := u) (fun r => Real.exp (r * p.1))]
  simp_rw [hl, integral_neg, h, hr]

end Laplace

/-! ## Lemma 31.5 -/

theorem IsRapidlyDecreasing.neg {w : EuclideanPoint n → EuclideanCliffordCoordinates n}
    (hw : IsRapidlyDecreasing w) : IsRapidlyDecreasing fun t => -w t := by
  have h := hw.clm_comp_coordReflect (-ContinuousLinearMap.id ℝ _) ∅
  convert h using 2 with t
  have ht : coordReflect ∅ t = t := by funext j; simp [coordReflect]
  simp [ht]

/-- **Lemma [BDS82, 31.5, pp. 255–256]**: let `f` be left monogenic in
`ℝ^{n+1} ∖ {x₀ = 0}` with, for some `R > 0`, every `0 < ε < R` and all multi-indices `β ∈ ℕⁿ`,
`α ∈ ℕ^{n+1}`, `|x^β ∂^α f(x)| ≤ C e^{(ε − R)|x₀|}`. Then there is a smooth `u` vanishing in
`B̄(0, R)`, with `|t^β u(t)|` bounded for every `β` and `e^{−δ|t|} u` rapidly decreasing for every
`δ > 0`, such that

`f = L₊u` on `x₀ > 0` and `f = L₋u` on `x₀ < 0`,

the left monogenic counterparts of the source's `f = φL⁻¹`. `u` is the jump at `x₀ = 0` of the
inverse transforms of the slices, `F⁻¹(f(x₀, ·)) = e^{−|t| x₀} P₊u` on `x₀ > 0` and
`F⁻¹(f(x₀, ·)) = −e^{|t| x₀} P₋u` on `x₀ < 0`, `P₊u + P₋u = u`. -/
theorem exists_eq_cliffordLaplace_of_monogenic
    {f : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : SmoothCKMonogenicOnNhd f {p | p.1 ≠ 0}) {R : ℝ} (hR0 : 0 < R)
    (hgrowth : ∀ ε, 0 < ε → ε < R → ∀ (A : List (Option (Fin n))) (L : List (Fin n)), ∃ C,
      ∀ p : ℝ × EuclideanPoint n, p.1 ≠ 0 → (L.map fun j => |p.2 j|).prod *
        ‖ckIterDeriv A (ckCoordinates f) p‖ ≤ C * Real.exp ((ε - R) * |p.1|)) :
    ∃ u : EuclideanPoint n → EuclideanCliffordCoordinates n, ContDiff ℝ ∞ u ∧
      (∀ t, euclideanAbs t ≤ R → u t = 0) ∧
      (∀ L : List (Fin n), ∃ K, ∀ t, (L.map fun j => |t j|).prod * ‖u t‖ ≤ K) ∧
      (∀ δ : ℝ, 0 < δ →
        IsRapidlyDecreasing fun t => Real.exp (-(euclideanAbs t * δ)) • u t) ∧
      (∀ x₀ : ℝ, 0 < x₀ → boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
        fun t => Real.exp (-(euclideanAbs t * x₀)) • orientationUpper u t) ∧
      (∀ x₀ : ℝ, x₀ < 0 → boundaryFourierInv (fun x => 𝔈 (f (x₀, x))) =
        fun t => -(Real.exp (euclideanAbs t * x₀) • orientationLower u t)) ∧
      (∀ p : ℝ × EuclideanPoint n, 0 < p.1 → f p = cliffordLaplaceUpper u p) ∧
      (∀ p : ℝ × EuclideanPoint n, p.1 < 0 → f p = cliffordLaplaceLower u p) := by
  obtain ⟨b, hbs, hb0, hbΩ, hbd, hb⟩ := exists_boundaryFourierInv_slice_eq_orientation_pos
    (fun p hp => hf p (show p.1 ≠ 0 from ne_of_gt hp)) hR0 fun ε hε hεR A L =>
      (hgrowth ε hε hεR A L).imp fun C hC p hp => by
        simpa [abs_of_pos hp] using hC p (ne_of_gt hp)
  obtain ⟨c, hcs, hc0, hcΩ, hcd, hc⟩ := exists_boundaryFourierInv_slice_eq_orientation_neg
    (fun p hp => hf p (show p.1 ≠ 0 from ne_of_lt hp)) hR0 fun ε hε hεR A L =>
      (hgrowth ε hε hεR A L).imp fun C hC p hp => hC p (ne_of_lt hp)
  have hup : ∀ t, orientationUpper (b - c) t = b t := fun t => by
    simp only [orientationUpper, orientationOp_sub, Pi.smul_apply, Pi.sub_apply, hbΩ, hcΩ]
    module
  have hlo : ∀ t, orientationLower (b - c) t = -c t := fun t => by
    simp only [orientationLower, orientationOp_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      hbΩ, hcΩ]
    module
  -- the damped parts are rapidly decreasing
  have hrb : ∀ δ : ℝ, 0 < δ →
      IsRapidlyDecreasing fun t => Real.exp (-(euclideanAbs t * δ)) • b t :=
    fun δ hδ => (hb δ hδ).1
  have hrc : ∀ δ : ℝ, 0 < δ →
      IsRapidlyDecreasing fun t => Real.exp (-(euclideanAbs t * δ)) • c t := fun δ hδ => by
    have h := (hc (-δ) (by linarith)).1
    simpa only [mul_neg] using h
  have hru : ∀ δ : ℝ, 0 < δ →
      IsRapidlyDecreasing fun t => Real.exp (-(euclideanAbs t * δ)) • (b - c) t := fun δ hδ => by
    have h := (hrb δ hδ).add (hrc δ hδ).neg
    convert h using 1
    funext t
    simp only [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, smul_add, smul_neg]
  have h0 : (0 : EuclideanPoint n) ∉ tsupport (b - c) :=
    zero_notMem_tsupport_of_le hR0 fun t ht => by simp [hb0 t ht, hc0 t ht]
  have hud : ∀ L : List (Fin n), ∃ K, ∀ t, (L.map fun j => |t j|).prod * ‖(b - c) t‖ ≤ K :=
    fun L => by
      obtain ⟨K₁, h₁⟩ := hbd L
      obtain ⟨K₂, h₂⟩ := hcd L
      refine ⟨K₁ + K₂, fun t => ?_⟩
      have hP : 0 ≤ (L.map fun j => |t j|).prod := prod_abs_nonneg L t
      calc (L.map fun j => |t j|).prod * ‖(b - c) t‖
          ≤ (L.map fun j => |t j|).prod * (‖b t‖ + ‖c t‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) hP
        _ ≤ K₁ + K₂ := by rw [mul_add]; exact add_le_add (h₁ t) (h₂ t)
  refine ⟨b - c, hbs.sub hcs, fun t ht => by simp [hb0 t ht, hc0 t ht], hud, hru,
    fun x₀ hx₀ => ?_, fun x₀ hx₀ => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [(hb x₀ hx₀).2.1]
    funext t
    rw [hup]
  · rw [(hc x₀ hx₀).2.1]
    funext t
    rw [hlo, smul_neg, neg_neg]
  · refine (𝔈).injective ?_
    rw [cliffordLaplaceUpper_eq_boundaryFourier_of_integrable (u := b - c)
      (hbs.sub hcs).continuous h0 p (hru p.1 hp).integrable]
    simp only [hup]
    exact congrFun (hb p.1 hp).2.2 p.2
  · refine (𝔈).injective ?_
    have hi : Integrable fun t => Real.exp (euclideanAbs t * p.1) • (b - c) t := by
      have h := (hru (-p.1) (by linarith)).integrable
      simpa only [mul_neg, neg_neg] using h
    rw [cliffordLaplaceLower_eq_neg_boundaryFourier_of_integrable (u := b - c)
      (hbs.sub hcs).continuous h0 p hi]
    simp only [hlo, smul_neg]
    rw [congrFun (hc p.1 hp).2.2 p.2]
    simp only [boundaryFourier, map_neg, integral_neg, neg_neg]

end CliffordAnalysis
