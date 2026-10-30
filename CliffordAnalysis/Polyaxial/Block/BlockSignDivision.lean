/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockSignDerivativeBound

/-!
# Dividing the Taylor pieces by `r_j^{k_j + σ_j}`, one block at a time

For `f` monogenic near `B(0, R)` in `ℝ^m = ℝ^{m_1} × ⋯ × ℝ^{m_N}`, the Taylor piece
`Q_d = Π^σ_{(k)} f_d = ∑_i G_{d,i}(r²) x^σ P_i` ([DSS92, II.2.3.4, p. 239];
`Polyaxial/Block/BlockRadialSeries.lean`) restricts to the product of spheres of radii `ρ` as
`Q_d(ρω) = ρ^{σ+k} V_d(ρ, ω)`, `V_d(ρ, ω) = ω^σ ∑_i G_{d,i}(ρ²) P_i(ω)`: along the ray of the block
`l` it vanishes to order `c_l = k_l + σ_l`. This file divides by `ρ_l^{c_l}` with a bound that
loses only a factor `C (d + 2)^m q^d`: the `c_l`-th derivative of `Q_d` along the ray is bounded
by the interior estimates (`exists_abs_iteratedDirDeriv_polyaxialSignProjection_le`), and a
function `t^c ψ(t)` with `c`-th derivative bounded by `B` on `[0, t]` has `|ψ(t)| ≤ B`.

* `abs_le_of_abs_iteratedDeriv_pow_mul_le` — **division by `t^c`**: for `ψ` smooth, `t ≥ 0` and
  `|(d/du)^c (u^c ψ(u))| ≤ B` on `[0, t]`, `|ψ(t)| ≤ B` (induction on `c`, the mean value
  inequality for `u^c ψ(u)`, whose derivative is `u^{c−1}(c ψ + u ψ')`).
* `iteratedDirDeriv_comp_add_left`, `iteratedDeriv_comp_add_smul` — derivatives along an affine
  line `t ↦ a + t w` are iterated directional derivatives.
* `polySphereRadialPoint_update`, `norm_symm_polySphereRadialPoint_single` — **the ray of the
  block `l`**: `(ρ with ρ_l = t)ω = (ρ with ρ_l = 0)ω + t (0, …, ω_l, …, 0)`, the direction of
  norm `1`.
* `polySignTaylorValue`, `polySignFrame_polySignTaylorTerm`, `contDiff_eval_mvPolynomial`,
  `contDiff_coord_polySignTaylorValue` — **the vanishing structure**: `Q_d(ρω) = ρ^{σ+k}
  V_d(ρ, ω)` with `V_d` polynomial in `ρ`, so along the ray `Q_d = t^{c_l} ψ(t)`,
  `ψ(t) = ∏_{j ≠ l} ρ_j^{c_j} V_d(…, t, …)` smooth.
* `exists_abs_prod_erase_mul_polySignTaylorValue_le` — **the one-block division bound**: for
  `r < R` and a block `l` there are `C ≥ 0`, `0 ≤ q < 1` with
  `|∏_{j ≠ l} ρ_j^{c_j} · V_d(ρ, ω)_s| ≤ C (d + 2)^m q^d` for every `d`, coordinate `s`, `ω ∈ S`,
  and `ρ` with `ρ_l ≥ 0`, `√(∑_j ρ_j²) ≤ r`, the axis `ρ_l = 0` included: the factor
  `ρ_l^{c_l}` is removed uniformly in `d`.

## Deviations from the source

The source does not estimate the pieces degree by degree. This is a step towards bounding the
polynomial radial coefficients `G_{d,i}` up to the block axes; for one block (`N = 1`) it bounds
`V_d` itself. For several blocks the factors `ρ_j^{c_j}`, `j ≠ l`, remain: removing them all at
once needs the same division along the rays of the other blocks applied to the derivatives of
`Q_d` in the block `l`, which is not done here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ContDiff

namespace CliffordAnalysis

/-! ## Division by `t^c` -/

/-- **Division by `t^c`**: for `ψ` smooth on `ℝ`, `t ≥ 0` and `|(d/du)^c (u^c ψ(u))| ≤ B` for
`u ∈ [0, t]`, `|ψ(t)| ≤ B`. -/
theorem abs_le_of_abs_iteratedDeriv_pow_mul_le :
    ∀ (c : ℕ) {ψ : ℝ → ℝ}, ContDiff ℝ ∞ ψ → ∀ {t B : ℝ}, 0 ≤ t →
      (∀ u ∈ Icc 0 t, |iteratedDeriv c (fun u => u ^ c * ψ u) u| ≤ B) → |ψ t| ≤ B
  | 0, ψ, _, t, B, ht, hB => by
    simpa using hB t ⟨ht, le_rfl⟩
  | c + 1, ψ, hψ, t, B, ht, hB => by
    obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ, χ = fun u => ((c : ℝ) + 1) * ψ u + u * deriv ψ u :=
      ⟨_, rfl⟩
    have hψd : ContDiff ℝ ∞ (deriv ψ) := by
      simpa using ContDiff.iterate_deriv 1 hψ
    have hχs : ContDiff ℝ ∞ χ := by
      rw [hχ]; exact (contDiff_const.mul hψ).add (contDiff_id.mul hψd)
    have hder : ∀ u, HasDerivAt (fun u => u ^ (c + 1) * ψ u) (u ^ c * χ u) u := by
      intro u
      have h := (hasDerivAt_pow (c + 1) u).mul ((hψ.differentiable (by simp)) u).hasDerivAt
      convert h using 1
      rw [hχ]
      push_cast
      ring
    have hderiv : deriv (fun u => u ^ (c + 1) * ψ u) = fun u => u ^ c * χ u :=
      funext fun u => (hder u).deriv
    -- the induction hypothesis bounds `χ` on `[0, t]`
    have hχB : ∀ u ∈ Icc 0 t, |χ u| ≤ B := by
      intro u hu
      refine abs_le_of_abs_iteratedDeriv_pow_mul_le c hχs hu.1 fun v hv => ?_
      have h := hB v ⟨hv.1, hv.2.trans hu.2⟩
      rwa [iteratedDeriv_succ', hderiv] at h
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hχB 0 ⟨le_rfl, ht⟩)
    -- the mean value inequality for `u^{c+1} ψ(u)` on `[0, t]`
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun u => u ^ (c + 1) * ψ u)
      (f' := fun u => u ^ c * χ u) (C := t ^ c * B)
      (fun u _ => (hder u).hasDerivWithinAt) (fun u hu => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu.1]
        exact mul_le_mul (pow_le_pow_left₀ hu.1 hu.2.le c) (hχB u ⟨hu.1, hu.2.le⟩)
          (abs_nonneg _) (pow_nonneg ht c)) t ⟨ht, le_rfl⟩
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true,
      zero_pow, zero_mul, sub_zero, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht] at hmv
    rcases ht.lt_or_eq with htp | ht0
    · have hpos : 0 < t ^ (c + 1) := pow_pos htp _
      have : t ^ (c + 1) * |ψ t| ≤ t ^ (c + 1) * B := by
        calc t ^ (c + 1) * |ψ t| ≤ t ^ c * B * t := hmv
          _ = t ^ (c + 1) * B := by ring
      exact le_of_mul_le_mul_left this hpos
    · subst ht0
      have h := hχB 0 ⟨le_rfl, le_rfl⟩
      rw [hχ] at h
      simp only [zero_mul, add_zero, abs_mul] at h
      have hc : (1 : ℝ) ≤ |(c : ℝ) + 1| := by
        rw [abs_of_nonneg (by positivity)]; linarith [(c.cast_nonneg : (0 : ℝ) ≤ c)]
      calc |ψ 0| = 1 * |ψ 0| := (one_mul _).symm
        _ ≤ |(c : ℝ) + 1| * |ψ 0| := mul_le_mul_of_nonneg_right hc (abs_nonneg _)
        _ ≤ B := h

/-! ## Derivatives along affine lines -/

section Lines

variable {n : ℕ}

/-- Iterated directional derivatives commute with translations. -/
theorem iteratedDirDeriv_comp_add_left (vs : List (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (a y : EuclideanSpace ℝ (Fin n)) :
    iteratedDirDeriv vs (fun z => u (a + z)) y = iteratedDirDeriv vs u (a + y) := by
  induction vs generalizing y with
  | nil => rfl
  | cons v vs ih =>
    rw [iteratedDirDeriv_cons, iteratedDirDeriv_cons, funext ih]
    exact congrArg (fun L => L v)
      (fderiv_comp_add_left (𝕜 := ℝ) (f := iteratedDirDeriv vs u) (x := y) a)

/-- **Derivatives along an affine line** `t ↦ a + t w` are iterated directional derivatives:
`(d/dt)^j u(a + t w) = ∂_w^j u(a + t w)` for `u` smooth. -/
theorem iteratedDeriv_comp_add_smul {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ ∞ u)
    (a w : EuclideanSpace ℝ (Fin n)) (j : ℕ) (t : ℝ) :
    iteratedDeriv j (fun s : ℝ => u (a + s • w)) t =
      iteratedDirDeriv (List.replicate j w) u (a + t • w) := by
  have hu' : ContDiff ℝ ∞ fun z => u (a + z) :=
    hu.comp ((contDiff_const : ContDiff ℝ ∞ fun _ : EuclideanSpace ℝ (Fin n) => a).add
      contDiff_id)
  rw [iteratedDeriv_comp_smul hu' w j t, iteratedDirDeriv_comp_add_left]

end Lines

/-! ## The ray of one block -/

variable {N : ℕ} {m : Fin N → ℕ}

/-- A real polynomial in `N` variables is smooth. -/
theorem contDiff_eval_mvPolynomial (p : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ ∞ fun x : Fin N → ℝ => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply ℝ (fun _ => ℝ) i)

/-- **The ray of the block `l`**: `(ρ with ρ_l = t)ω = (ρ with ρ_l = 0)ω + t (0, …, ω_l, …, 0)`,
the last point being `(Pi.single l 1)ω`. -/
theorem polySphereRadialPoint_update (ρ : Fin N → ℝ) (q : PolySphere m) (l : Fin N) (t : ℝ) :
    polySphereRadialPoint m (Function.update ρ l t) q =
      polySphereRadialPoint m (Function.update ρ l 0) q +
        t • polySphereRadialPoint m (Pi.single l 1) q := by
  funext i
  obtain ⟨j, r, rfl⟩ := exists_polyIndex_eq m i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, polySphereRadialPoint_polyIndex]
  by_cases hj : j = l
  · subst hj; simp
  · simp [hj]

/-- `‖(Pi.single l 1)ω‖ = 1`. -/
theorem norm_symm_polySphereRadialPoint_single (q : PolySphere m) (l : Fin N) :
    ‖(euclideanSpaceEquiv (polyDim m)).symm (polySphereRadialPoint m (Pi.single l 1) q)‖ = 1 := by
  rw [norm_symm_polySphereRadialPoint]
  have h : ∑ j, (Pi.single l (1 : ℝ) : Fin N → ℝ) j ^ 2 = 1 := by
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [h, Real.sqrt_one]

/-- The frame of the radial values `G_{d,i}(ρ²)`: `V_d(ρ, ω) = ω^σ ∑_i G_{d,i}(ρ²) P_i(ω)`. -/
def polySignTaylorValue (m : Fin N → ℕ)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) (ρ : Fin N → ℝ) (q : PolySphere m) :
    EuclideanCliffordAlgebra (polyDim m) :=
  polySignFrame m σ k (fun i => MvPolynomial.eval (fun j => ρ j ^ 2)
    (polySignTaylorCoeff m f σ k d i)) q

/-- **The vanishing structure**: `Q_d(ρω) = ρ^{σ+k} V_d(ρ, ω)`. -/
theorem polySignFrame_polySignTaylorTerm
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) (ρ : Fin N → ℝ) (q : PolySphere m) :
    polySignFrame m σ k (polySignTaylorTerm m f σ k ρ d) q =
      (∏ j, ρ j ^ (k j + (σ j).toNat)) • polySignTaylorValue m f σ k d ρ q := by
  have h : polySignTaylorTerm m f σ k ρ d = (∏ j, ρ j ^ (k j + (σ j).toNat)) • fun i =>
      MvPolynomial.eval (fun j => ρ j ^ 2) (polySignTaylorCoeff m f σ k d i) := by
    funext i
    simp [polySignTaylorTerm]
  rw [h, map_smul, polySignTaylorValue]
  rfl

/-- A coordinate of `V_d(ρ, ω)` is a polynomial in `ρ`, hence smooth. -/
theorem contDiff_coord_polySignTaylorValue
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (σ : Fin N → Bool)
    (k : Fin N → ℕ) (d : ℕ) (q : PolySphere m) (s : Finset (Fin (polyDim m))) :
    ContDiff ℝ ∞ fun ρ : Fin N → ℝ =>
      euclideanCliffordCoordinateEquiv (polyDim m) (polySignTaylorValue m f σ k d ρ q) s := by
  simp only [polySignTaylorValue, polySignFrame_apply_eq_sum, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine ContDiff.sum fun i _ => ContDiff.mul ?_ contDiff_const
  exact (contDiff_eval_mvPolynomial _).comp (contDiff_pi.2 fun j => (contDiff_apply ℝ (fun _ => ℝ) j).pow 2)

section Expansion

variable (hm : ∀ j, 0 < m j) (hn : 2 ≤ polyDim m)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {Ω : Set (EuclideanPoint (polyDim m))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
  (hB : ball (0 : EuclideanSpace ℝ (Fin (polyDim m))) R ⊆ euclideanSpaceEquiv (polyDim m) ⁻¹' Ω)
include hm hn hΩ hf hD hB

/-- **The one-block division bound** ([DSS92, II.2.3.4, p. 239]): for `r < R` and a block `l`
there are `C ≥ 0`, `0 ≤ q < 1` such that for every `d`, every coordinate `s`, every `ω ∈ S` and
every `ρ` with `ρ_l ≥ 0` and `√(∑_j ρ_j²) ≤ r`,
`|∏_{j ≠ l} ρ_j^{c_j} · V_d(ρ, ω)_s| ≤ C (d + 2)^m q^d`, `c_j = k_j + σ_j`: the factor
`ρ_l^{c_l}` of `Q_d(ρω) = ρ^c V_d(ρ, ω)` is divided out uniformly in `d`, up to the axis
`ρ_l = 0`. -/
theorem exists_abs_prod_erase_mul_polySignTaylorValue_le (σ : Fin N → Bool) (k : Fin N → ℕ)
    {r : ℝ} (hr : r < R) (l : Fin N) :
    ∃ C q : ℝ, 0 ≤ C ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (d : ℕ) (s : Finset (Fin (polyDim m)))
      (p : PolySphere m) (ρ : Fin N → ℝ), 0 ≤ ρ l → Real.sqrt (∑ j, ρ j ^ 2) ≤ r →
      |(∏ j ∈ Finset.univ.erase l, ρ j ^ (k j + (σ j).toNat)) *
          euclideanCliffordCoordinateEquiv (polyDim m) (polySignTaylorValue m f σ k d ρ p) s| ≤
        C * ((d : ℝ) + 2) ^ polyDim m * q ^ d := by
  obtain ⟨C, q, hC, hq0, hq1, hbd⟩ := exists_abs_iteratedDirDeriv_polyaxialSignProjection_le hm
    hn hΩ hf hD hB σ k hr (k l + (σ l).toNat)
  refine ⟨C, q, hC, hq0, hq1, fun d s p ρ hρl hρ => ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = k l + (σ l).toNat := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∏ j ∈ Finset.univ.erase l, ρ j ^ (k j + (σ j).toNat) :=
    ⟨_, rfl⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = fun t => P * euclideanCliffordCoordinateEquiv (polyDim m)
      (polySignTaylorValue m f σ k d (Function.update ρ l t) p) s := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin (polyDim m)) → ℝ, u = fun v =>
      cliffordCoordinatesL2 (cliffordPolynomialRealize (polyDim m)
        (polyaxialSignProjection (polyBlock m) σ k (taylorPolynomial f 0 d))) v s := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (euclideanSpaceEquiv (polyDim m)).symm
      (polySphereRadialPoint m (Function.update ρ l 0) p) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = (euclideanSpaceEquiv (polyDim m)).symm
      (polySphereRadialPoint m (Pi.single l 1) p) := ⟨_, rfl⟩
  have hψs : ContDiff ℝ ∞ ψ := by
    rw [hψ]
    exact contDiff_const.mul ((contDiff_coord_polySignTaylorValue f σ k d p s).comp
      (contDiff_update ∞ ρ l))
  have hus : ContDiff ℝ ∞ u := by
    rw [hu]
    exact (contDiff_apply ℝ (fun _ => ℝ) s).comp (((cliffordPolynomialRealize_smooth _).of_le
      (by exact_mod_cast le_top)).comp (euclideanSpaceEquiv (polyDim m)).contDiff)
  -- along the ray, `Q_d = t^c ψ(t)`
  have hline : ∀ t, a + t • w = (euclideanSpaceEquiv (polyDim m)).symm
      (polySphereRadialPoint m (Function.update ρ l t) p) := fun t => by
    rw [ha, hw, ← map_smul, ← map_add, ← polySphereRadialPoint_update]
  have hray : (fun t => t ^ c * ψ t) = fun t => u (a + t • w) := by
    funext t
    rw [hline, hu, hψ]
    simp only [cliffordCoordinatesL2, cliffordCoordinates, ContinuousLinearEquiv.apply_symm_apply,
      cliffordPolynomialRealize_polyaxialSignProjection_taylorPolynomial hm,
      polySignFrame_polySignTaylorTerm, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [prod_update_pow, hc, hP, ← mul_assoc]
  have hψt : ψ (ρ l) = P * euclideanCliffordCoordinateEquiv (polyDim m)
      (polySignTaylorValue m f σ k d ρ p) s := by
    rw [hψ]; simp only [Function.update_eq_self]
  rw [← hP, ← hψt]
  refine abs_le_of_abs_iteratedDeriv_pow_mul_le c hψs hρl fun t ht => ?_
  rw [hray, iteratedDeriv_comp_add_smul hus a w c t]
  have hnorm : ‖a + t • w‖ ≤ r := by
    rw [hline, norm_symm_polySphereRadialPoint]
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)) hρ
    by_cases hj : j = l
    · subst hj
      rw [Function.update_self]
      exact pow_le_pow_left₀ ht.1 (ht.2.trans (le_abs_self _) |>.trans_eq (abs_of_nonneg hρl))
        2
    · rw [Function.update_of_ne hj]
  have h := hbd d (List.replicate c w) (by rw [List.length_replicate, hc]) s (a + t • w) hnorm
  have hprod : ((List.replicate c w).map fun v => ‖v‖).prod = 1 := by
    rw [hw]
    simp only [List.map_replicate, norm_symm_polySphereRadialPoint_single, List.prod_replicate,
      one_pow]
  rw [hprod, mul_one] at h
  simpa only [hu] using h

end Expansion

end CliffordAnalysis
