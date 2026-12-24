/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedPower.TwoSidedAxialBasic

/-!
# The converse of [PS12, Proposition 1]: the system (7)

[PSS17b, Proposition 1, p. 4]. For a non-zero homogeneous two-sided monogenic `l`-vector `Pₖ,ₗ`,
`1 ≤ l ≤ m − 1` (the range of [PSS17b, Definition 2]), and real `C¹` coefficients `A, B, C, D` on
an open `Ξ` of the half plane, `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x`
(`twoSidedAxialMul m A B C D P`) is two-sided monogenic in `Ξ* = {(x₀, x) : (x₀, |x|) ∈ Ξ}` exactly
when `C = B` and `A, B, D` solve the system (7) with `μₗ = (−1)ˡ(2l − m)` (`twoSidedMu m l`):

* `eq_zero_of_forall_sphere` — **the linear independence** of `Pₖ,ₗ`, `x Pₖ,ₗ`, `Pₖ,ₗ x`,
  `x Pₖ,ₗ x` over `ℝ` on every sphere `|x| = r > 0`: the main involution splits a relation into
  its parts of grade `l` and `l ± 1`; homogeneity spreads them from the sphere to `x ≠ 0`; the
  Dirac operator, on `b x Pₖ,ₗ + c Pₖ,ₗ x` and on its reversion, gives
  `(2k + m) b − μₗ c = 0 = (2k + m) c − μₗ b`, so `b = c = 0` since `μₗ² < (2k + m)²`; on
  `a |x|² Pₖ,ₗ + d x Pₖ,ₗ x` it gives `(2a − μₗ d) x Pₖ,ₗ − (2k + m + 2) d Pₖ,ₗ x`;
* `eq_zero_of_twoSidedAxialMul_eq_zero` — a function of the form (6) vanishing on `Ξ*` has
  vanishing coefficients on `Ξ`;
* `eq_and_twoSidedVekuaOn_of_isTwoSidedMonogenic` — **the "only if" of Proposition 1**;
  `isTwoSidedMonogenic_twoSidedAxialMul_iff` — **Proposition 1**; `twoSidedVekuaOn_iff_twoSidedMu`
  — the system `TwoSidedVekuaOn` of [PS12] is the system (7) of [PSS17b], written with `μₗ`.

For `l = 0` (and `l = m`) the independence fails: `Pₖ,₀` is scalar valued, so `x Pₖ,₀ = Pₖ,₀ x`
(and Proposition 1 with it: `x₀ + x` is two-sided monogenic, `not_eq_of_twoSided_printed`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-- The main involution on an `l`-vector is `(−1)ˡ`. -/
private theorem involute_of_mem_euclideanGrade {l : ℕ} {a : EuclideanCliffordAlgebra m}
    (ha : a ∈ euclideanGrade m l) : CliffordAlgebra.involute a = ((-1 : ℝ) ^ l) • a := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    rw [euclideanCliffordBasis_eq_monomial, involute_euclideanCliffordMonomial,
      show A.card = l from hA]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

private theorem euclideanNormSq_smul'' (c : ℝ) (x : EuclideanPoint m) :
    euclideanNormSq (c • x) = c ^ 2 * euclideanNormSq x := by
  simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

private theorem coordDeriv_const'' (i : Fin 2) (c : ℝ) (t : Fin 2 → ℝ) :
    coordDeriv i (fun _ => c) t = 0 := by
  simp [coordDeriv]

namespace IsHomogeneousTwoSided

variable {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
  (hP : IsHomogeneousTwoSided k l P)
include hP

/-- A non-zero `Pₖ,ₗ` does not vanish at some `y ≠ 0`, for `m ≥ 1`. -/
theorem exists_ne_zero (hm : 1 ≤ m) (hP0 : P ≠ 0) : ∃ y, y ≠ 0 ∧ P y ≠ 0 := by
  obtain ⟨x, hx⟩ : ∃ x, P x ≠ 0 := by
    by_contra h; push Not at h; exact hP0 (funext h)
  by_cases hx0 : x = 0
  · obtain ⟨v, hv⟩ : ∃ v : EuclideanPoint m, v ≠ 0 := by
      refine ⟨Pi.single ⟨0, hm⟩ 1, fun h => ?_⟩
      have := congrFun h ⟨0, hm⟩
      simp at this
    refine ⟨v, hv, fun hPv => hx ?_⟩
    have h0 := hP.homogeneous 0 v
    rw [zero_smul, ← hx0] at h0
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa [hPv] using h0
    · simpa [zero_pow hk.ne'] using h0
  · exact ⟨x, hx0, hx⟩

/-- **Splitting a relation on a sphere** [PSS17b, Proposition 1]: if
`a Pₖ,ₗ + b x Pₖ,ₗ + c Pₖ,ₗ x + d x Pₖ,ₗ x = 0` on the sphere `|x| = r > 0`, then for every
`y ≠ 0`, `a |y|² Pₖ,ₗ(y) + r² d y Pₖ,ₗ(y) y = 0` (grade `l`) and `b y Pₖ,ₗ(y) + c Pₖ,ₗ(y) y = 0`
(grades `l ± 1`). -/
theorem split_of_forall_sphere {r : ℝ} (hr : 0 < r) {a b c d : ℝ}
    (h : ∀ x, euclideanNormSq x = r ^ 2 →
      a • P x + b • (ιₘ x * P x) + c • (P x * ιₘ x) + d • (ιₘ x * P x * ιₘ x) = 0)
    {y : EuclideanPoint m} (hy : y ≠ 0) :
    (a * euclideanNormSq y) • P y + (r ^ 2 * d) • (ιₘ y * P y * ιₘ y) = 0 ∧
      b • (ιₘ y * P y) + c • (P y * ιₘ y) = 0 := by
  have hρ := sqrt_euclideanNormSq_pos hy
  set ρ := Real.sqrt (euclideanNormSq y)
  have hρ2 : ρ ^ 2 = euclideanNormSq y := Real.sq_sqrt (euclideanNormSq_nonneg y)
  set s := r / ρ
  have hs : 0 < s := div_pos hr hρ
  have hx := h (s • y) (by rw [euclideanNormSq_smul'', ← hρ2]; simp only [s]; field_simp)
  rw [hP.homogeneous, map_smul] at hx
  set U := a • P y + (s ^ 2 * d) • (ιₘ y * P y * ιₘ y)
  set V := b • (ιₘ y * P y) + c • (P y * ιₘ y)
  have hZ : (s ^ k) • (U + s • V) = 0 := by
    rw [← hx]
    simp only [U, V, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    module
  have hZ' : U + s • V = 0 := (smul_eq_zero.1 hZ).resolve_left (pow_ne_zero _ hs.ne')
  have hinv := involute_of_mem_euclideanGrade (hP.grade y)
  have hI : CliffordAlgebra.involute (U + s • V) = ((-1 : ℝ) ^ l) • (U - s • V) := by
    simp only [U, V, map_add, map_smul, map_mul, CliffordAlgebra.involute_ι, hinv, neg_mul,
      mul_neg, smul_mul_assoc, mul_smul_comm, neg_neg, smul_neg]
    module
  rw [hZ', map_zero] at hI
  have hUV : U - s • V = 0 :=
    (smul_eq_zero.1 hI.symm).resolve_left (pow_ne_zero _ (by norm_num))
  have hU : U = 0 := by
    have : (2 : ℝ) • U = 0 := by rw [two_smul]; nth_rw 1 [← sub_add_cancel U (s • V)]
                                 rw [hUV, zero_add, add_comm, hZ']
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  have hV : V = 0 := by
    rw [hU, zero_add] at hZ'
    exact (smul_eq_zero.1 hZ').resolve_left hs.ne'
  refine ⟨?_, hV⟩
  have e : (a * euclideanNormSq y) • P y + (r ^ 2 * d) • (ιₘ y * P y * ιₘ y) =
      (ρ ^ 2) • U := by
    have hs2 : r ^ 2 * d = ρ ^ 2 * (s ^ 2 * d) := by simp only [s]; field_simp
    rw [show a * euclideanNormSq y = ρ ^ 2 * a by rw [hρ2]; ring, hs2]
    simp only [U, smul_add, smul_smul]
  rw [e, hU, smul_zero]

omit hP in
/-- On the half plane, the open set `{(x₀, x) : x ≠ 0}`. -/
private theorem isOpen_halfPlane : IsOpen {t : Fin 2 → ℝ | 0 < t 1} :=
  isOpen_lt continuous_const (continuous_apply 1)

omit hP in
private theorem mem_radialAxialDomain_halfPlane {p : ℝ × EuclideanPoint m} (hp : p.2 ≠ 0) :
    p ∈ radialAxialDomain m {t : Fin 2 → ℝ | 0 < t 1} := by
  rw [radialAxialDomain_pos]; exact hp

omit hP in
/-- A function vanishing off `x = 0` has vanishing spatial Dirac derivative there. -/
private theorem smoothCKSpatialDirac_eq_zero {G : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hG : ∀ p : ℝ × EuclideanPoint m, p.2 ≠ 0 → G p = 0) {p : ℝ × EuclideanPoint m}
    (hp : p.2 ≠ 0) : smoothCKSpatialDirac G p = 0 := by
  have hO : IsOpen {q : ℝ × EuclideanPoint m | q.2 ≠ 0} :=
    isOpen_ne_fun continuous_snd continuous_const
  have hev : G =ᶠ[𝓝 p] fun _ => 0 :=
    Filter.eventually_of_mem (hO.mem_nhds hp) fun q hq => hG q hq
  rw [smoothCKSpatialDirac_congr_of_eventuallyEq hev]
  simp [smoothCKSpatialDirac, smoothDirac, smoothPartial, ← Pi.zero_def]

/-- From `b x Pₖ,ₗ + c Pₖ,ₗ x = 0` off `x = 0`: `(2k + m) b + (−1)^{l+1}(2l − m) c = 0`. -/
private theorem dirac_relation {b c : ℝ}
    (h : ∀ y : EuclideanPoint m, y ≠ 0 → b • (ιₘ y * P y) + c • (P y * ιₘ y) = 0)
    {y₀ : EuclideanPoint m} (hy₀ : y₀ ≠ 0) (hPy₀ : P y₀ ≠ 0) :
    (2 * k + m : ℝ) * b + (-1) ^ (l + 1) * (2 * l - m : ℝ) * c = 0 := by
  have hpos : ∀ t ∈ {t : Fin 2 → ℝ | 0 < t 1}, 0 < t 1 := fun t ht => ht
  have hp : ((0 : ℝ), y₀).2 ≠ 0 := hy₀
  have e := smoothCKSpatialDirac_twoSidedAxialMul isOpen_halfPlane hpos hP
    (A := 0) (B := fun _ => b) (C := fun _ => c) (D := 0) contDiffOn_const contDiffOn_const
    contDiffOn_const contDiffOn_const (mem_radialAxialDomain_halfPlane hp)
  rw [smoothCKSpatialDirac_eq_zero (fun q hq => by simpa [twoSidedAxialMul] using h q.2 hq) hp]
    at e
  simp only [twoSidedAxialMul, coordDeriv_const'', Pi.zero_apply, coordDeriv_zero, mul_zero,
    neg_zero, zero_sub, zero_smul, add_zero] at e
  have e' := (smul_eq_zero.1 e.symm).resolve_right hPy₀
  linear_combination -e'

/-- **[PSS17b, Proposition 1]: `x Pₖ,ₗ` and `Pₖ,ₗ x` are independent** off `x = 0`, for
`Pₖ,ₗ ≠ 0` and `1 ≤ l ≤ m − 1`. -/
theorem eq_zero_of_smul_add_smul (hP0 : P ≠ 0) (hl : 1 ≤ l) (hlm : l < m) {b c : ℝ}
    (h : ∀ y : EuclideanPoint m, y ≠ 0 → b • (ιₘ y * P y) + c • (P y * ιₘ y) = 0) :
    b = 0 ∧ c = 0 := by
  obtain ⟨y₀, hy₀, hPy₀⟩ := hP.exists_ne_zero (by omega) hP0
  have e₁ := hP.dirac_relation h hy₀ hPy₀
  have hrev : ∀ y : EuclideanPoint m, y ≠ 0 → c • (ιₘ y * CliffordAlgebra.reverse (P y)) +
      b • (CliffordAlgebra.reverse (P y) * ιₘ y) = 0 := fun y hy => by
    have := congrArg CliffordAlgebra.reverse (h y hy)
    simpa [CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, add_comm] using this
  have hPy₀' : CliffordAlgebra.reverse (P y₀) ≠ 0 := fun h0 => hPy₀ (by
    simpa using congrArg CliffordAlgebra.reverse h0)
  have e₂ := hP.reverse.dirac_relation hrev hy₀ hPy₀'
  -- `(2k + m)² > ((2l − m))²`
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlm' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hlm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : ((-1 : ℝ) ^ (l + 1)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  set τ := (-1 : ℝ) ^ (l + 1) * (2 * l - m : ℝ)
  have hτ : τ ^ 2 < (2 * k + m : ℝ) ^ 2 := by
    have : τ ^ 2 = (2 * l - m : ℝ) ^ 2 := by simp only [τ, mul_pow, hsq, one_mul]
    rw [this]; nlinarith
  have hb : ((2 * k + m : ℝ) ^ 2 - τ ^ 2) * b = 0 := by
    linear_combination (2 * k + m : ℝ) * e₁ - τ * e₂
  have hc : ((2 * k + m : ℝ) ^ 2 - τ ^ 2) * c = 0 := by
    linear_combination (2 * k + m : ℝ) * e₂ - τ * e₁
  exact ⟨(mul_eq_zero.1 hb).resolve_left (by linarith),
    (mul_eq_zero.1 hc).resolve_left (by linarith)⟩

/-- **[PSS17b, Proposition 1]: the linear independence of `Pₖ,ₗ`, `x Pₖ,ₗ`, `Pₖ,ₗ x`,
`x Pₖ,ₗ x` on a sphere.** For `Pₖ,ₗ ≠ 0`, `1 ≤ l ≤ m − 1` and `r > 0`: if
`a Pₖ,ₗ(x) + b x Pₖ,ₗ(x) + c Pₖ,ₗ(x) x + d x Pₖ,ₗ(x) x = 0` for all `|x| = r`, then
`a = b = c = d = 0`. -/
theorem eq_zero_of_forall_sphere (hP0 : P ≠ 0) (hl : 1 ≤ l) (hlm : l < m) {r : ℝ} (hr : 0 < r)
    {a b c d : ℝ}
    (h : ∀ x, euclideanNormSq x = r ^ 2 →
      a • P x + b • (ιₘ x * P x) + c • (P x * ιₘ x) + d • (ιₘ x * P x * ιₘ x) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hs := fun y (hy : y ≠ 0) => hP.split_of_forall_sphere hr h hy
  obtain ⟨hb, hc⟩ := hP.eq_zero_of_smul_add_smul hP0 hl hlm fun y hy => (hs y hy).2
  -- the grade-`l` part, through `∂ₓ`
  have hpos : ∀ t ∈ {t : Fin 2 → ℝ | 0 < t 1}, 0 < t 1 := fun t ht => ht
  have hA : ContDiffOn ℝ 1 (fun t : Fin 2 → ℝ => a * t 1 ^ 2) {t : Fin 2 → ℝ | 0 < t 1} :=
    (contDiff_const.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ)
      1).contDiff.pow 2)).contDiffOn
  have hdA : ∀ t : Fin 2 → ℝ, coordDeriv 1 (fun t : Fin 2 → ℝ => a * t 1 ^ 2) t =
      a * (2 * t 1) := fun t => by
    refine coordDeriv_eq_of_hasDerivAt 1 (by fun_prop) ?_
    simpa using (hasDerivAt_pow 2 (t 1)).const_mul a
  have hG : ∀ q : ℝ × EuclideanPoint m, q.2 ≠ 0 →
      twoSidedAxialMul m (fun t => a * t 1 ^ 2) 0 0 (fun _ => r ^ 2 * d) P q = 0 := by
    intro q hq
    have := (hs q.2 hq).1
    simp only [twoSidedAxialMul, Pi.zero_apply, zero_smul, add_zero, radialPlanePoint,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.sq_sqrt (euclideanNormSq_nonneg _)]
    exact this
  have hrel : ∀ y : EuclideanPoint m, y ≠ 0 →
      (2 * a - (-1) ^ l * (2 * l - m : ℝ) * (r ^ 2 * d)) • (ιₘ y * P y) +
        (-((2 * k + m + 2 : ℝ) * (r ^ 2 * d))) • (P y * ιₘ y) = 0 := by
    intro y hy
    have hp : ((0 : ℝ), y).2 ≠ 0 := hy
    have e := smoothCKSpatialDirac_twoSidedAxialMul isOpen_halfPlane hpos hP hA
      (B := 0) (C := 0) (D := fun _ => r ^ 2 * d) contDiffOn_const contDiffOn_const
      contDiffOn_const (mem_radialAxialDomain_halfPlane hp)
    rw [smoothCKSpatialDirac_eq_zero hG hp] at e
    have hr0 : Real.sqrt (euclideanNormSq y) ≠ 0 := (sqrt_euclideanNormSq_pos hy).ne'
    simp only [twoSidedAxialMul, coordDeriv_const'', coordDeriv_zero, hdA, Pi.zero_apply,
      radialPlanePoint, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_smul,
      add_zero, zero_add, sub_zero, neg_zero, zero_sub] at e
    refine Eq.trans ?_ e.symm
    match_scalars <;> field_simp
  obtain ⟨h₁, h₂⟩ := hP.eq_zero_of_smul_add_smul hP0 hl hlm hrel
  have hk : (0 : ℝ) < 2 * k + m + 2 := by positivity
  have hd : d = 0 := by
    have : (2 * k + m + 2 : ℝ) * r ^ 2 * d = 0 := by linear_combination -h₂
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 (mul_pos hk (pow_pos hr 2)).ne'
    · exact h0
  refine ⟨?_, hb, hc, hd⟩
  rw [hd] at h₁
  linarith

end IsHomogeneousTwoSided

variable {Ξ : Set (Fin 2 → ℝ)} {k l : ℕ} {P : EuclideanPoint m → EuclideanCliffordAlgebra m}

/-- **A function of the form (6) vanishing on `Ξ*` has vanishing coefficients** on `Ξ`, for
`Pₖ,ₗ ≠ 0` and `1 ≤ l ≤ m − 1`. -/
theorem eq_zero_of_twoSidedAxialMul_eq_zero (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) (hP0 : P ≠ 0) (hl : 1 ≤ l) (hlm : l < m)
    {A B C D : (Fin 2 → ℝ) → ℝ}
    (h : ∀ p ∈ radialAxialDomain m Ξ, twoSidedAxialMul m A B C D P p = 0) :
    ∀ t ∈ Ξ, A t = 0 ∧ B t = 0 ∧ C t = 0 ∧ D t = 0 := by
  intro t ht
  have ht1 := hpos t ht
  refine hP.eq_zero_of_forall_sphere hP0 hl hlm ht1 fun x hx => ?_
  have hr : Real.sqrt (euclideanNormSq x) = t 1 := by rw [hx, Real.sqrt_sq ht1.le]
  have hpt : radialPlanePoint (t 0) (t 1) = t := by ext i; fin_cases i <;> rfl
  have hp : (t 0, x) ∈ radialAxialDomain m Ξ := by
    change radialPlanePoint (t 0) (Real.sqrt (euclideanNormSq x)) ∈ Ξ
    rw [hr, hpt]; exact ht
  have e := h _ hp
  simp only [twoSidedAxialMul, hr, hpt] at e
  exact e

/-- `(2k + m) + (−1)ˡ(2l − m) ≠ 0` for `1 ≤ l ≤ m − 1`: it is `2(k + l)` for even `l` and
`2(k + m − l)` for odd `l`. -/
private theorem two_mul_add_add_neg_one_pow_mul_ne_zero' (hl : 1 ≤ l) (hlm : l < m) :
    (2 * k + m : ℝ) + (-1) ^ l * (2 * l - m : ℝ) ≠ 0 := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hlm' : (l : ℝ) + 1 ≤ m := by exact_mod_cast hlm
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rcases Nat.even_or_odd l with he | ho
  · rw [he.neg_one_pow]; nlinarith
  · rw [ho.neg_one_pow]; nlinarith

/-- **[PSS17b, Proposition 1], p. 4: the "only if".** For `Pₖ,ₗ ≠ 0`, `1 ≤ l ≤ m − 1` and
`A, B, C, D` of class `C¹` on the open `Ξ ⊂ ℝ²₊`: if
`F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` is two-sided monogenic in `Ξ*`, then `C = B` on `Ξ`
and `A, B, D` solve the system (7). -/
theorem eq_and_twoSidedVekuaOn_of_isTwoSidedMonogenic (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) (hP0 : P ≠ 0) (hl : 1 ≤ l) (hlm : l < m)
    {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ)
    (hF : SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) ∧
      ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0) :
    (∀ t ∈ Ξ, C t = B t) ∧ TwoSidedVekuaOn k m l A B D Ξ := by
  have hLz := eq_zero_of_twoSidedAxialMul_eq_zero hpos hP hP0 hl hlm fun p hp => by
    rw [← smoothCKDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD hp]; exact (hF.1 p hp).2
  have hRz := eq_zero_of_twoSidedAxialMul_eq_zero hpos hP hP0 hl hlm fun p hp => by
    rw [← smoothCKRightDirac_twoSidedAxialMul hΞ hpos hP hA hB hC hD hp]; exact hF.2 p hp
  have hL : TwoSidedVekuaLeftOn k m l A B C D Ξ :=
    ⟨fun t ht => by linear_combination (hLz t ht).1, fun t ht => by
      linear_combination (hLz t ht).2.1, fun t ht => by linear_combination (hLz t ht).2.2.1,
      fun t ht => (hLz t ht).2.2.2⟩
  have hR : TwoSidedVekuaRightOn k m l A B C D Ξ :=
    ⟨fun t ht => by linear_combination (hRz t ht).1, fun t ht => by
      linear_combination (hRz t ht).2.2.1, fun t ht => by linear_combination (hRz t ht).2.1,
      fun t ht => (hRz t ht).2.2.2⟩
  have hBC : ∀ t ∈ Ξ, B t = C t := fun t ht =>
    eq_of_twoSided (two_mul_add_add_neg_one_pow_mul_ne_zero' hl hlm) hL hR ht (hpos t ht).ne'
      ((hB.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero)
      ((hC.contDiffAt (hΞ.mem_nhds ht)).differentiableAt one_ne_zero)
  refine ⟨fun t ht => (hBC t ht).symm, ⟨fun t ht => ?_, hL.eq₂, hR.eq₃, hR.eq₄⟩⟩
  rw [hL.eq₁ t ht, ← hBC t ht]
  ring

/-- **[PSS17b, (7)]**: the system `TwoSidedVekuaOn` of [PS12] is the system (7) with
`μₗ = (−1)ˡ(2l − m)`: `∂ₓ₀A − r∂ᵣB = (2k + m − μₗ)B`, `∂ₓ₀B + (1/r)∂ᵣA = μₗD`,
`∂ₓ₀B − r∂ᵣD = (2k + m + 2)D`, `∂ₓ₀D + (1/r)∂ᵣB = 0`. -/
theorem twoSidedVekuaOn_iff_twoSidedMu {A B D : (Fin 2 → ℝ) → ℝ} :
    TwoSidedVekuaOn k m l A B D Ξ ↔ ∀ t ∈ Ξ,
      coordDeriv 0 A t - t 1 * coordDeriv 1 B t = (2 * k + m - twoSidedMu m l) * B t ∧
      coordDeriv 0 B t + 1 / t 1 * coordDeriv 1 A t = twoSidedMu m l * D t ∧
      coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * k + m + 2) * D t ∧
      coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0 := by
  have hμ : ((2 * k + m : ℝ) + (-1) ^ (l + 1) * (2 * l - m : ℝ)) = 2 * k + m - twoSidedMu m l := by
    simp only [twoSidedMu, pow_succ]; ring
  constructor
  · intro h t ht
    exact ⟨by rw [h.eq₁ t ht, hμ], by rw [h.eq₂ t ht]; rfl, h.eq₃ t ht, h.eq₄ t ht⟩
  · intro h
    exact ⟨fun t ht => by rw [(h t ht).1, hμ], fun t ht => (h t ht).2.1,
      fun t ht => (h t ht).2.2.1, fun t ht => (h t ht).2.2.2⟩

/-- **[PSS17b, Proposition 1], p. 4.** For `Pₖ,ₗ ≠ 0`, `1 ≤ l ≤ m − 1` and `A, B, C, D` of class
`C¹` on the open `Ξ ⊂ ℝ²₊`, `F = A Pₖ,ₗ + B x Pₖ,ₗ + C Pₖ,ₗ x + D x Pₖ,ₗ x` is two-sided monogenic
in `Ξ*` if and only if `C = B` on `Ξ` and `A, B, D` solve the system (7). -/
theorem isTwoSidedMonogenic_twoSidedAxialMul_iff (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    (hP : IsHomogeneousTwoSided k l P) (hP0 : P ≠ 0) (hl : 1 ≤ l) (hlm : l < m)
    {A B C D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A Ξ) (hB : ContDiffOn ℝ 1 B Ξ)
    (hC : ContDiffOn ℝ 1 C Ξ) (hD : ContDiffOn ℝ 1 D Ξ) :
    (SmoothCKMonogenicOnNhd (twoSidedAxialMul m A B C D P) (radialAxialDomain m Ξ) ∧
      ∀ p ∈ radialAxialDomain m Ξ, smoothCKRightDirac (twoSidedAxialMul m A B C D P) p = 0) ↔
      (∀ t ∈ Ξ, C t = B t) ∧ TwoSidedVekuaOn k m l A B D Ξ := by
  refine ⟨eq_and_twoSidedVekuaOn_of_isTwoSidedMonogenic hΞ hpos hP hP0 hl hlm hA hB hC hD,
    fun ⟨hCB, h⟩ => ?_⟩
  have hc : ∀ i, ∀ t ∈ Ξ, coordDeriv i C t = coordDeriv i B t := fun i t ht =>
    coordDeriv_congr hΞ i hCB ht
  have hL : TwoSidedVekuaLeftOn k m l A B C D Ξ :=
    ⟨fun t ht => by rw [h.eq₁ t ht, hCB t ht]; ring, h.eq₂,
      fun t ht => by rw [hc 0 t ht]; exact h.eq₃ t ht,
      fun t ht => by rw [hc 1 t ht]; exact h.eq₄ t ht⟩
  have hR : TwoSidedVekuaRightOn k m l A B C D Ξ :=
    ⟨fun t ht => by rw [hc 1 t ht, h.eq₁ t ht, hCB t ht]; ring,
      fun t ht => by rw [hc 0 t ht]; exact h.eq₂ t ht, h.eq₃, h.eq₄⟩
  exact ⟨smoothCKMonogenicOnNhd_twoSidedAxialMul hΞ hpos hP hA hB hC hD hL,
    smoothCKRightDirac_twoSidedAxialMul_eq_zero hΞ hpos hP hA hB hC hD hR⟩

end CliffordAnalysis
