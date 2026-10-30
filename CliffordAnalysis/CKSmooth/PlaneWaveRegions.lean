/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.CKSmooth.PlaneWavePolyOptimal
public import CliffordAnalysis.CKSmooth.GaussianCKExtension
public import CliffordAnalysis.CKSmooth.PlaneWaveCK
public import Mathlib.Analysis.Convex.Combination

/-!
# The regions (A) and (B) as a cylinder and a pyramid, and `p(x, t)ᵏ = p(x, t)^{k⊙}`

[BDS82, 15.7.5, Remark, p. 130]: the regions (A) and (B) of 15.7.4 (p. 129) are optimal, and
"geometrically spoken they can be interpreted as a cylinder and a pyramid respectively". For
`t ∈ ℝⁿ`, `t ≠ 0`, the source's `a⃗`, and `ρ > 0`, in `ℝ^{n+1} ∋ (x₀, x)`:

* **(A), `⟨x, t⟩² + x₀² |t|² < ρ²`, is a cylinder** (`planeWaveCylinder`): with `u = t/|t|`, its
  points are exactly `(a, b u + v)` with `⟨v, t⟩ = 0` and `a² + b² < (ρ/|t|)²`
  (`mem_planeWaveCylinder_iff`), the decomposition being unique (`eq_of_mk_add_ortho`): the open
  disc of radius `ρ/|t|` in the plane spanned by `e₀` and `u` (`mk_smul_mem_planeWaveCylinder_iff`)
  translated along the `(n − 1)`-dimensional axis `{x₀ = 0, ⟨x, t⟩ = 0}`
  (`add_ortho_mem_planeWaveCylinder_iff`).
* **(B), `|x₀| |t| + |x₁| |t₁| + ⋯ + |xₙ| |tₙ| < ρ`, is a pyramid** (`planeWavePyramid`): for
  `tⱼ ≠ 0` for all `j`, the closed pyramids `|x₀| |t| + ∑ⱼ |xⱼ tⱼ| ≤ r`, `r > 0`
  (`planeWaveClosedPyramid`), are the convex hulls of the `2(n + 1)` vertices `±(r/|t|) e₀`,
  `±(r/|tⱼ|) eⱼ` (`planeWaveClosedPyramid_eq_convexHull`), so (B) is their union over
  `0 < r < ρ` (`planeWavePyramid_eq_iUnion_convexHull`); and each is the double pyramid over its
  base in `x₀ = 0`, the convex hull of the base and the two apexes `±(r/|t|) e₀`
  (`planeWaveClosedPyramid_eq_convexHull_apexes_union_base`).
* **The pyramid lies in the cylinder**, strictly (`planeWavePyramid_subset_planeWaveCylinder`,
  `exists_mem_planeWaveCylinder_not_mem_planeWavePyramid`), the source's "smaller region"
  (p. 129), with every vertex on the boundary of the cylinder
  (`planeWavePyramidVertices_on_boundary`): the closed pyramid of radius `r` is inscribed in
  the cylinder of radius `r`.
* **They are exactly the regions of convergence of the geometric series**: for
  `cₖ = ρ⁻ᵏ`, the Taylor coefficients of `(1 − ζ/ρ)⁻¹`, `∑ ψ_u(cₖ) p(x, t)ᵏ` converges iff `x` lies
  in the cylinder (`summable_planeWavePoly_pow_iff`), and its multiple power series converges
  absolutely iff `x` lies in the pyramid (`summable_planeWaveMonomial_iff`), from
  [BDS82, 15.7.4] (`CKSmooth/PlaneWavePolySeries.lean`, `CKSmooth/PlaneWavePolyMultiple.lean`) and
  the optimality of 15.7.5 (`CKSmooth/PlaneWavePolyOptimal.lean`).
* **`p(x, t)ᵏ = p(x, t)^{k⊙}`** [BDS82, 15.7.3, pp. 127–128]: with `⟨x, t⟩ = ∑ⱼ tⱼ xⱼ`
  (`planeWaveLinear`), the `k`-th CK power of `CK(⟨x, t⟩) = ∑ⱼ zⱼ tⱼ` is the ambient power
  `(⟨x, t⟩ − x₀ t)ᵏ` (`ckRealize_ckProductPow_planeWaveLinear`), in particular
  `p(x, t) = ∑ⱼ zⱼ tⱼ` [BDS82, 15.7.1, pp. 126–127] (`ckRealize_ckExtension_planeWaveLinear`). The
  source computes `p(x, t)ᵏ` through the symmetrized products `V_{l₁⋯lₖ}` and 14.13.2; here both
  sides are monogenic and equal `⟨x, t⟩ᵏ` on `x₀ = 0`, so they agree by the identity theorem.

The source's words "cylinder" and "pyramid" are not defined there; they are read as above: a
cylinder over a disc, with an `(n − 1)`-dimensional axis, and the cross-polytope, the double
pyramid over the cross-polytope of the base. With some `tⱼ = 0` the pyramid is unbounded in the
direction `eⱼ`; its vertex description is given only for `tⱼ ≠ 0` for all `j`. Points are in the
library's coordinates `ℝ × EuclideanPoint n`, `tⱼ` the coordinates of `t`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Complex Set Finset
open scoped Nat

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)
local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## The cylinder -/

/-- **The region (A)** [BDS82, 15.7.4, p. 129], `⟨x, t⟩² + x₀² |t|² < ρ²`, a cylinder
[BDS82, 15.7.5, p. 130]. -/
def planeWaveCylinder (t : 𝔼) (ρ : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 + p.1 ^ 2 * ‖t‖ ^ 2 < ρ ^ 2}

theorem isOpen_planeWaveCylinder (t : 𝔼) (ρ : ℝ) : IsOpen (planeWaveCylinder t ρ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- `⟨u, t⟩ = |t|` for `u = t/|t|`, in coordinates. -/
theorem sum_inv_norm_smul_mul_self {t : 𝔼} (ht : t ≠ 0) :
    ∑ j, (‖t‖⁻¹ • euclideanSpaceEquiv n t) j * euclideanSpaceEquiv n t j = ‖t‖ := by
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← sq,
    sum_sq_euclideanSpaceEquiv_eq_norm_sq]
  field_simp

/-- The inner product with `t` of `b u + v`, `⟨v, t⟩ = 0`, is `b |t|`. -/
theorem sum_smul_add_ortho_mul {t : 𝔼} (ht : t ≠ 0) (b : ℝ) {v : EuclideanPoint n}
    (hv : ∑ j, v j * euclideanSpaceEquiv n t j = 0) :
    ∑ j, (b • (‖t‖⁻¹ • euclideanSpaceEquiv n t) + v) j * euclideanSpaceEquiv n t j =
      b * ‖t‖ := by
  set u := ‖t‖⁻¹ • euclideanSpaceEquiv n t with hu
  have h := sum_inv_norm_smul_mul_self ht
  rw [← hu] at h
  calc ∑ j, (b • u + v) j * euclideanSpaceEquiv n t j =
        b * ∑ j, u j * euclideanSpaceEquiv n t j + ∑ j, v j * euclideanSpaceEquiv n t j := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
          Finset.mul_sum, mul_assoc]
    _ = b * ‖t‖ := by rw [h, hv, add_zero]

/-- `⟨b u, t⟩ = b |t|`. -/
private theorem sum_smul_mul {t : 𝔼} (ht : t ≠ 0) (b : ℝ) :
    ∑ j, (b • (‖t‖⁻¹ • euclideanSpaceEquiv n t)) j * euclideanSpaceEquiv n t j = b * ‖t‖ := by
  simpa using sum_smul_add_ortho_mul ht b (v := 0) (by simp)

/-- The cross-section inequality: `(b |t|)² + a² |t|² < ρ²` iff `a² + b² < (ρ/|t|)²`. -/
private theorem sq_mul_norm_add_lt_iff {t : 𝔼} (ht : t ≠ 0) (a b ρ : ℝ) :
    (b * ‖t‖) ^ 2 + a ^ 2 * ‖t‖ ^ 2 < ρ ^ 2 ↔ a ^ 2 + b ^ 2 < (ρ / ‖t‖) ^ 2 := by
  have hpos : 0 < ‖t‖ ^ 2 := by positivity
  rw [div_pow, lt_div_iff₀ hpos]
  constructor <;> intro h <;> linarith

/-- **(A) is a cylinder** [BDS82, 15.7.5, Remark, p. 130]: for `t ≠ 0`, `u = t/|t|`, the points
of `⟨x, t⟩² + x₀² |t|² < ρ²` are exactly `(a, b u + v)` with `⟨v, t⟩ = 0` and
`a² + b² < (ρ/|t|)²`: the disc of radius `ρ/|t|` in the plane of `e₀` and `u`, translated along
the axis `{x₀ = 0, ⟨x, t⟩ = 0}`. -/
theorem mem_planeWaveCylinder_iff {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} {p : ℝ × EuclideanPoint n} :
    p ∈ planeWaveCylinder t ρ ↔ ∃ a b : ℝ, ∃ v : EuclideanPoint n,
      ∑ j, v j * euclideanSpaceEquiv n t j = 0 ∧ a ^ 2 + b ^ 2 < (ρ / ‖t‖) ^ 2 ∧
        p = (a, b • (‖t‖⁻¹ • euclideanSpaceEquiv n t) + v) := by
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  constructor
  · intro hp
    set s := ∑ j, p.2 j * euclideanSpaceEquiv n t j
    set v := p.2 - (s / ‖t‖) • (‖t‖⁻¹ • euclideanSpaceEquiv n t)
    have hv : ∑ j, v j * euclideanSpaceEquiv n t j = 0 := by
      simp only [v, s, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, sum_smul_mul ht,
        div_mul_cancel₀ _ h0, sub_self]
    refine ⟨p.1, s / ‖t‖, v, hv, (sq_mul_norm_add_lt_iff ht _ _ _).1 ?_, by ext <;> simp [v]⟩
    rwa [div_mul_cancel₀ _ h0]
  · rintro ⟨a, b, v, hv, hab, rfl⟩
    simpa only [planeWaveCylinder, mem_ofPred_eq, sum_smul_add_ortho_mul ht b hv] using
      (sq_mul_norm_add_lt_iff ht a b ρ).2 hab

/-- **The decomposition is unique**: `a = x₀` and `b = ⟨x, t⟩/|t|`. -/
theorem eq_of_mk_add_ortho {t : 𝔼} (ht : t ≠ 0) {a b : ℝ} {v : EuclideanPoint n}
    (hv : ∑ j, v j * euclideanSpaceEquiv n t j = 0) {p : ℝ × EuclideanPoint n}
    (hp : p = (a, b • (‖t‖⁻¹ • euclideanSpaceEquiv n t) + v)) :
    a = p.1 ∧ b = (∑ j, p.2 j * euclideanSpaceEquiv n t j) / ‖t‖ ∧
      v = p.2 - b • (‖t‖⁻¹ • euclideanSpaceEquiv n t) := by
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  subst hp
  refine ⟨rfl, ?_, by simp⟩
  rw [sum_smul_add_ortho_mul ht b hv]
  field_simp

/-- **The cross-section of the cylinder** by the plane of `e₀` and `u = t/|t|` is the disc
`a² + b² < (ρ/|t|)²` [BDS82, 15.7.5, p. 130]. -/
theorem mk_smul_mem_planeWaveCylinder_iff {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} (a b : ℝ) :
    ((a, b • (‖t‖⁻¹ • euclideanSpaceEquiv n t)) : ℝ × EuclideanPoint n) ∈
      planeWaveCylinder t ρ ↔ a ^ 2 + b ^ 2 < (ρ / ‖t‖) ^ 2 := by
  simp only [planeWaveCylinder, mem_ofPred_eq, sum_smul_mul ht, sq_mul_norm_add_lt_iff ht]

/-- **The cylinder is invariant along its axis** `{x₀ = 0, ⟨x, t⟩ = 0}` [BDS82, 15.7.5, p. 130]. -/
theorem add_ortho_mem_planeWaveCylinder_iff (t : 𝔼) {ρ : ℝ} {v : EuclideanPoint n}
    (hv : ∑ j, v j * euclideanSpaceEquiv n t j = 0) (p : ℝ × EuclideanPoint n) :
    p + (0, v) ∈ planeWaveCylinder t ρ ↔ p ∈ planeWaveCylinder t ρ := by
  simp only [planeWaveCylinder, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, add_zero,
    Pi.add_apply, add_mul, Finset.sum_add_distrib, hv]

/-! ## The pyramid -/

/-- **The region (B)** [BDS82, 15.7.4, p. 129], `|x₀| |t| + |x₁| |t₁| + ⋯ + |xₙ| |tₙ| < ρ`, a
pyramid [BDS82, 15.7.5, p. 130]. -/
def planeWavePyramid (t : 𝔼) (ρ : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j| < ρ}

/-- The closed pyramid `|x₀| |t| + ∑ⱼ |xⱼ tⱼ| ≤ r`. -/
def planeWaveClosedPyramid (t : 𝔼) (r : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {p | |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j| ≤ r}

/-- The two apexes `±(r/|t|) e₀` of the pyramid. -/
def planeWavePyramidApexes (t : 𝔼) (r : ℝ) : Set (ℝ × EuclideanPoint n) :=
  {(r / ‖t‖, 0), (-(r / ‖t‖), 0)}

/-- **The `2(n + 1)` vertices** `±(r/|t|) e₀`, `±(r/|tⱼ|) eⱼ` of the pyramid. -/
def planeWavePyramidVertices (t : 𝔼) (r : ℝ) : Set (ℝ × EuclideanPoint n) :=
  planeWavePyramidApexes t r ∪ ⋃ j, {(0, Pi.single j (r / |euclideanSpaceEquiv n t j|)),
    (0, Pi.single j (-(r / |euclideanSpaceEquiv n t j|)))}

theorem isOpen_planeWavePyramid (t : 𝔼) (ρ : ℝ) : IsOpen (planeWavePyramid t ρ) :=
  isOpen_lt (by fun_prop) continuous_const

/-- `|(a u + b v) c| ≤ a |u c| + b |v c|` for `a, b ≥ 0`. -/
private theorem abs_combo_mul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u v c : ℝ) :
    |(a * u + b * v) * c| ≤ a * |u * c| + b * |v * c| := by
  rw [add_mul, mul_assoc, mul_assoc]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul a, abs_mul b, abs_of_nonneg ha, abs_of_nonneg hb]

theorem convex_planeWaveClosedPyramid (t : 𝔼) (r : ℝ) :
    Convex ℝ (planeWaveClosedPyramid t r) := by
  intro p hp q hq a b ha hb hab
  simp only [planeWaveClosedPyramid, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp hq ⊢
  have h1 : |a * p.1 + b * q.1| * ‖t‖ ≤ a * (|p.1| * ‖t‖) + b * (|q.1| * ‖t‖) := by
    have := abs_combo_mul_le ha hb p.1 q.1 ‖t‖
    rw [abs_mul, abs_mul, abs_mul, abs_norm] at this
    linarith
  have h2 : ∑ j, |(a * p.2 j + b * q.2 j) * euclideanSpaceEquiv n t j| ≤
      a * ∑ j, |p.2 j * euclideanSpaceEquiv n t j| +
        b * ∑ j, |q.2 j * euclideanSpaceEquiv n t j| := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ => abs_combo_mul_le ha hb _ _ _
  have h3 := mul_le_mul_of_nonneg_left hp ha
  have h4 := mul_le_mul_of_nonneg_left hq hb
  have hr : a * r + b * r = r := by rw [← add_mul, hab, one_mul]
  linarith

/-- A combination with nonnegative weights of total at most `1` of points of a convex set
containing `0` lies in it. -/
private theorem Convex.sum_smul_mem_of_zero_mem {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Fintype ι] {s : Set E} (hs : Convex ℝ s) (h0 : (0 : E) ∈ s) {w : ι → ℝ} {y : ι → E}
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i ≤ 1) (hy : ∀ i, y i ∈ s) : ∑ i, w i • y i ∈ s := by
  have := hs.sum_mem (t := (Finset.univ : Finset (Option ι)))
    (w := fun o => o.elim (1 - ∑ i, w i) w) (z := fun o => o.elim 0 y)
    (fun o _ => by cases o <;> simp [hw, h1]) (by simp [Fintype.sum_option])
    (fun o _ => by cases o <;> simp [h0, hy])
  simpa [Fintype.sum_option] using this

/-- **The closed pyramid is the convex hull of its `2(n + 1)` vertices** `±(r/|t|) e₀`,
`±(r/|tⱼ|) eⱼ` [BDS82, 15.7.5, p. 130], for `t ≠ 0` with all `tⱼ ≠ 0` and `r > 0`: the
cross-polytope. -/
theorem planeWaveClosedPyramid_eq_convexHull {t : 𝔼} (ht : t ≠ 0)
    (htj : ∀ j, euclideanSpaceEquiv n t j ≠ 0) {r : ℝ} (hr : 0 < r) :
    planeWaveClosedPyramid t r = convexHull ℝ (planeWavePyramidVertices t r) := by
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  set t' := euclideanSpaceEquiv n t
  refine subset_antisymm (fun p hp => ?_) (convexHull_min ?_ (convex_planeWaveClosedPyramid t r))
  · set H := convexHull ℝ (planeWavePyramidVertices t r)
    have hHc : Convex ℝ H := convex_convexHull ℝ _
    have hV : planeWavePyramidVertices t r ⊆ H := subset_convexHull ℝ _
    have hap : ∀ s : ℝ, s = 1 ∨ s = -1 → ((s * (r / ‖t‖), 0) : ℝ × EuclideanPoint n) ∈ H :=
      fun s hs => hV (Or.inl (by rcases hs with rfl | rfl <;> simp [planeWavePyramidApexes]))
    have hbase : ∀ j, ∀ s : ℝ, s = 1 ∨ s = -1 →
        ((0, Pi.single j (s * (r / |t' j|))) : ℝ × EuclideanPoint n) ∈ H :=
      fun j s hs => hV (Or.inr (mem_iUnion.2 ⟨j, by
        rcases hs with rfl | rfl
        · rw [one_mul]
          exact Set.mem_insert_iff.2 (Or.inl rfl)
        · rw [neg_one_mul]
          exact Set.mem_insert_iff.2 (Or.inr (Set.mem_singleton_iff.2 rfl))⟩))
    have hzero : (0 : ℝ × EuclideanPoint n) ∈ H := by
      have := hHc (hap 1 (Or.inl rfl)) (hap (-1) (Or.inr rfl)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      convert this using 1
      ext <;> simp
    have hsgn : ∀ x : ℝ, (if 0 ≤ x then (1 : ℝ) else -1) = 1 ∨
        (if 0 ≤ x then (1 : ℝ) else -1) = -1 := fun x => by split_ifs <;> simp
    have habs : ∀ x : ℝ, |x| * (if 0 ≤ x then (1 : ℝ) else -1) = x := fun x => by
      split_ifs with hx
      · rw [abs_of_nonneg hx, mul_one]
      · rw [abs_of_neg (not_le.1 hx)]; ring
    let w : Option (Fin n) → ℝ := fun o =>
      o.elim (|p.1| * ‖t‖ / r) fun j => |p.2 j * t' j| / r
    let y : Option (Fin n) → ℝ × EuclideanPoint n := fun o =>
      o.elim ((if 0 ≤ p.1 then (1 : ℝ) else -1) * (r / ‖t‖), 0) fun j =>
        (0, Pi.single j ((if 0 ≤ p.2 j then (1 : ℝ) else -1) * (r / |t' j|)))
    have hmem := Convex.sum_smul_mem_of_zero_mem hHc hzero (w := w) (y := y)
      (fun o => by cases o <;> simp only [w, Option.elim] <;> positivity)
      (by
        simp only [w, Fintype.sum_option, Option.elim, ← Finset.sum_div, ← add_div]
        exact div_le_one_of_le₀ hp hr.le)
      (fun o => by cases o with
        | none => exact hap _ (hsgn _)
        | some j => exact hbase j _ (hsgn _))
    convert hmem using 1
    simp only [w, y, Fintype.sum_option, Option.elim]
    have hj : ∀ j, (|p.2 j * t' j| / r) • ((0 : ℝ), Pi.single j
        ((if 0 ≤ p.2 j then (1 : ℝ) else -1) * (r / |t' j|))) =
        ((0 : ℝ), (Pi.single j (p.2 j) : EuclideanPoint n)) := fun j => by
      have htj' : |t' j| ≠ 0 := abs_ne_zero.2 (htj j)
      ext i
      · simp
      · simp only [Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_ne i j with rfl | hij
        · simp only [Pi.single_eq_same]
          have hh := habs (p.2 i)
          generalize (if 0 ≤ p.2 i then (1 : ℝ) else -1) = sg at hh ⊢
          rw [abs_mul, ← hh]
          field_simp
          rw [hh, mul_comm]
          exact hh
        · simp [Pi.single_eq_of_ne hij]
    simp only [hj]
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_sum, Finset.sum_const_zero,
        add_zero]
      have hh := habs p.1
      generalize (if 0 ≤ p.1 then (1 : ℝ) else -1) = sg at hh ⊢
      rw [← hh]
      field_simp
      rw [hh, mul_comm]
      exact hh.symm
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, zero_add]
      exact (Finset.univ_sum_single p.2).symm
  · rintro q (hq | hq)
    · rcases hq with rfl | rfl <;>
        simp [planeWaveClosedPyramid, abs_div, abs_of_pos hr, abs_of_pos hn, h0]
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
      have htj' : |t' j| ≠ 0 := abs_ne_zero.2 (htj j)
      have key : ∀ c : ℝ, |c| = r / |t' j| →
          ∑ i, |(Pi.single j c : EuclideanPoint n) i * t' i| = r := fun c hc => by
        rw [Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij])
          (by simp), Pi.single_eq_same, abs_mul, hc]
        field_simp
      rcases hj with rfl | rfl
      · simp only [planeWaveClosedPyramid, mem_ofPred_eq, abs_zero, zero_mul, zero_add]
        rw [key _ (by rw [abs_div, abs_abs, abs_of_pos hr])]
      · simp only [planeWaveClosedPyramid, mem_ofPred_eq, abs_zero, zero_mul, zero_add]
        rw [key _ (by rw [abs_neg, abs_div, abs_abs, abs_of_pos hr])]

/-- **(B) is a union of cross-polytopes** [BDS82, 15.7.5, Remark, p. 130]: for `t ≠ 0` with all
`tⱼ ≠ 0`, `|x₀| |t| + ∑ⱼ |xⱼ tⱼ| < ρ` is the union over `0 < r < ρ` of the convex hulls of the
vertices `±(r/|t|) e₀`, `±(r/|tⱼ|) eⱼ`. -/
theorem planeWavePyramid_eq_iUnion_convexHull {t : 𝔼} (ht : t ≠ 0)
    (htj : ∀ j, euclideanSpaceEquiv n t j ≠ 0) (ρ : ℝ) :
    planeWavePyramid t ρ = ⋃ r ∈ Ioo 0 ρ, convexHull ℝ (planeWavePyramidVertices t r) := by
  ext p
  simp only [mem_iUnion, Set.mem_Ioo, exists_prop]
  constructor
  · intro hp
    set s := |p.1| * ‖t‖ + ∑ j, |p.2 j * euclideanSpaceEquiv n t j|
    have hs : 0 ≤ s := by positivity
    have hp' : s < ρ := hp
    refine ⟨(s + ρ) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← planeWaveClosedPyramid_eq_convexHull ht htj (by linarith)]
    show s ≤ (s + ρ) / 2
    linarith
  · rintro ⟨r, ⟨hr, hrρ⟩, hp⟩
    rw [← planeWaveClosedPyramid_eq_convexHull ht htj hr] at hp
    exact lt_of_le_of_lt hp hrρ

/-- **The closed pyramid is a double pyramid** [BDS82, 15.7.5, p. 130]: for `t ≠ 0` with all
`tⱼ ≠ 0` and `r > 0`, it is the convex hull of its base `{x₀ = 0, ∑ⱼ |xⱼ tⱼ| ≤ r}` and the two
apexes `±(r/|t|) e₀`. -/
theorem planeWaveClosedPyramid_eq_convexHull_apexes_union_base {t : 𝔼} (ht : t ≠ 0)
    (htj : ∀ j, euclideanSpaceEquiv n t j ≠ 0) {r : ℝ} (hr : 0 < r) :
    planeWaveClosedPyramid t r = convexHull ℝ (planeWavePyramidApexes t r ∪
      (planeWaveClosedPyramid t r ∩ {p | p.1 = 0})) := by
  have hV := planeWaveClosedPyramid_eq_convexHull ht htj hr
  refine subset_antisymm ?_ (convexHull_min ?_ (convex_planeWaveClosedPyramid t r))
  · rw [hV]
    refine convexHull_mono ?_
    rintro q (hq | hq)
    · exact Or.inl hq
    · refine Or.inr ⟨?_, ?_⟩
      · exact subset_convexHull ℝ _ (Or.inr hq)
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        rcases hj with rfl | rfl <;> rfl
  · rintro q (hq | hq)
    · rw [hV]; exact subset_convexHull ℝ _ (Or.inl hq)
    · exact hq.1

/-! ## The pyramid in the cylinder -/

/-- **The pyramid lies in the cylinder** [BDS82, 15.7.4, p. 129, "the smaller region"]:
`|x₀| |t| + ∑ⱼ |xⱼ tⱼ| < ρ` implies `⟨x, t⟩² + x₀² |t|² < ρ²`. -/
theorem planeWavePyramid_subset_planeWaveCylinder (t : 𝔼) (ρ : ℝ) :
    planeWavePyramid t ρ ⊆ planeWaveCylinder t ρ := by
  intro p hp
  simp only [planeWavePyramid, planeWaveCylinder, mem_ofPred_eq] at hp ⊢
  set S := ∑ j, |p.2 j * euclideanSpaceEquiv n t j|
  set X := |p.1| * ‖t‖
  have hS : |∑ j, p.2 j * euclideanSpaceEquiv n t j| ≤ S := Finset.abs_sum_le_sum_abs _ _
  have hS0 : 0 ≤ S := by positivity
  have hX0 : 0 ≤ X := by positivity
  have h1 : (∑ j, p.2 j * euclideanSpaceEquiv n t j) ^ 2 ≤ S ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hS 2
  have h2 : p.1 ^ 2 * ‖t‖ ^ 2 = X ^ 2 := by simp only [X, mul_pow, sq_abs]
  rw [h2]
  nlinarith

/-- **The pyramid is strictly smaller** [BDS82, 15.7.4, p. 129]: for `t ≠ 0` and `ρ > 0`, the
point `(a, a u)`, `a = 2ρ/(3|t|)`, `u = t/|t|`, is in the cylinder and not in the pyramid. -/
theorem exists_mem_planeWaveCylinder_not_mem_planeWavePyramid {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ p, p ∈ planeWaveCylinder t ρ ∧ p ∉ planeWavePyramid t ρ := by
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  set a := 2 * ρ / (3 * ‖t‖)
  have ha : 0 < a := by positivity
  have hat : a * ‖t‖ = 2 * ρ / 3 := by simp only [a]; field_simp
  refine ⟨(a, a • (‖t‖⁻¹ • euclideanSpaceEquiv n t)), ?_, ?_⟩
  · rw [mk_smul_mem_planeWaveCylinder_iff ht]
    have h8 : a ^ 2 + a ^ 2 = 8 / 9 * (ρ / ‖t‖) ^ 2 := by simp only [a]; ring
    have hpos : 0 < (ρ / ‖t‖) ^ 2 := by positivity
    rw [h8]
    linarith
  · have hs := sum_smul_mul ht a
    simp only [planeWavePyramid, mem_ofPred_eq, not_lt, abs_of_pos ha]
    have := Finset.abs_sum_le_sum_abs
      (fun j => (a • (‖t‖⁻¹ • euclideanSpaceEquiv n t)) j * euclideanSpaceEquiv n t j) univ
    rw [hs, abs_of_pos (by positivity)] at this
    linarith

/-- **The pyramid is inscribed in the cylinder** [BDS82, 15.7.5, p. 130]: for all `tⱼ ≠ 0`, every
vertex `±(r/|t|) e₀`, `±(r/|tⱼ|) eⱼ` satisfies `⟨x, t⟩² + x₀² |t|² = r²`. -/
theorem planeWavePyramidVertices_on_boundary {t : 𝔼} (ht : t ≠ 0)
    (htj : ∀ j, euclideanSpaceEquiv n t j ≠ 0) (r : ℝ) {q : ℝ × EuclideanPoint n}
    (hq : q ∈ planeWavePyramidVertices t r) :
    (∑ j, q.2 j * euclideanSpaceEquiv n t j) ^ 2 + q.1 ^ 2 * ‖t‖ ^ 2 = r ^ 2 := by
  have h0 : ‖t‖ ≠ 0 := norm_ne_zero_iff.2 ht
  rcases hq with hq | hq
  · rcases hq with rfl | rfl <;>
    · simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_sq, div_pow]
      field_simp
      ring
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    have htj' : euclideanSpaceEquiv n t j ≠ 0 := htj j
    have key : ∀ c : ℝ, c ^ 2 = (r / |euclideanSpaceEquiv n t j|) ^ 2 →
        (∑ i, (Pi.single j c : EuclideanPoint n) i * euclideanSpaceEquiv n t i) ^ 2 +
          (0 : ℝ) ^ 2 * ‖t‖ ^ 2 = r ^ 2 := fun c hc => by
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [Pi.single_eq_of_ne hij]) (by simp),
        Pi.single_eq_same, mul_pow, hc, div_pow, sq_abs]
      field_simp
      ring
    rcases hj with rfl | rfl
    · exact key _ rfl
    · exact key _ (neg_sq _)

/-! ## The regions of convergence of the geometric series -/

/-- **The cylinder is the region of convergence** [BDS82, 15.7.4–15.7.5, pp. 128–130]: for
`t ≠ 0`, `ρ > 0` and `cₖ = ρ⁻ᵏ`, the Taylor coefficients of `(1 − ζ/ρ)⁻¹`, the series
`∑ ψ_u(cₖ) p(x, t)ᵏ` converges, in coordinates, exactly in `⟨x, t⟩² + x₀² |t|² < ρ²`. -/
theorem summable_planeWavePoly_pow_iff {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (p : ℝ × EuclideanPoint n) :
    Summable (fun k : ℕ => 𝔈 (planeWaveHom (unitSphereNormalize ht) (((ρ : ℂ) ^ k)⁻¹) *
      planeWavePoly t p ^ k)) ↔ p ∈ planeWaveCylinder t ρ := by
  refine ⟨fun hs => Classical.byContradiction fun hp =>
    not_summable_planeWavePoly_pow ht hρ (not_lt.1 hp) hs, fun hp => ?_⟩
  simpa only [taylorCoeff_geometric hρ] using
    (hasSum_planeWavePoly_pow ht hρ.le (differentiableOn_geometric hρ) hp).summable

/-- **The pyramid is the region of absolute convergence** [BDS82, 15.7.4–15.7.5, pp. 128–130]: for
`t ≠ 0`, `ρ > 0` and `cₖ = ρ⁻ᵏ`, the multiple power series `∑_β x^β a_β` of
`∑ ψ_u(cₖ) p(x, t)ᵏ` converges absolutely, in coordinates, exactly in
`|x₀| |t| + ∑ⱼ |xⱼ tⱼ| < ρ`. -/
theorem summable_planeWaveMonomial_iff {t : 𝔼} (ht : t ≠ 0) {ρ : ℝ} (hρ : 0 < ρ)
    (p : ℝ × EuclideanPoint n) :
    Summable (fun β : Fin (n + 1) → ℕ => ‖𝔈 (planeWaveMonomial p β •
      planeWaveMultiCoeff ht (fun k => ((ρ : ℂ) ^ k)⁻¹) β)‖) ↔ p ∈ planeWavePyramid t ρ := by
  refine ⟨fun hs => Classical.byContradiction fun hp =>
    not_summable_planeWaveMonomial_smul_planeWaveMultiCoeff ht hρ (not_lt.1 hp) hs, fun hp => ?_⟩
  simpa only [taylorCoeff_geometric hρ] using
    (hasSum_planeWaveMonomial_smul_planeWaveMultiCoeff ht (differentiableOn_geometric hρ) hp).1

/-! ## `p(x, t)ᵏ = p(x, t)^{k⊙}` -/

/-- The linear polynomial `⟨x, t⟩ = ∑ⱼ tⱼ xⱼ`, Clifford-valued. -/
def planeWaveLinear (t : 𝔼) : CliffordPolynomial n :=
  CliffordPolynomial.tmul 1 (∑ j, MvPolynomial.C (euclideanSpaceEquiv n t j) * MvPolynomial.X j)

/-- **`p(x, t)ᵏ = p(x, t)^{k⊙}`** [BDS82, 15.7.3, pp. 127–128], `t ≠ 0`: the `k`-th CK power of
`CK(⟨x, t⟩) = ∑ⱼ zⱼ tⱼ` is the ambient power `(⟨x, t⟩ − x₀ t)ᵏ`; both are `CK(⟨x, t⟩ᵏ)`, the
ambient power being monogenic and equal to `⟨x, t⟩ᵏ` on `x₀ = 0`. -/
theorem ckRealize_ckProductPow_planeWaveLinear {t : 𝔼} (ht : t ≠ 0) (k : ℕ) :
    ckRealize n (ckProductPow (ckExtension (planeWaveLinear t)) k) =
      fun p => planeWavePoly t p ^ k := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (by rintro rfl; exact ht (Subsingleton.elim _ _))
  rw [ckProductPow_ckExtension]
  have h1 : SmoothCKMonogenicOnNhd (ckRealize n (ckExtension (planeWaveLinear t ^ k))) univ :=
    (smoothCKMonogenicOnNhd_univ_ckRealize_iff _).2
      (mem_ckMonogenicSubmodule.2 (ckDirac_ckExtension _))
  have h2 : SmoothCKMonogenicOnNhd (fun p => planeWavePoly t p ^ k) univ := by
    have h := smoothCKMonogenicOnNhd_monogenicPlaneWave (unitSphereNormalize ht)
      (f := fun w => (((‖t‖ : ℝ) : ℂ) * w) ^ k) isOpen_univ (by fun_prop)
    rw [preimage_univ] at h
    convert h using 2 with p
    rw [map_pow, planeWaveHom_norm_mul_planeWaveCoord]
  funext p
  refine (eqOn_of_smoothCKMonogenicOnNhd hn isOpen_univ isPreconnected_univ h1 h2 isOpen_univ
    subset_rfl (p₀ := (0, 0)) trivial rfl ?_) trivial
  rintro ⟨s, x⟩ - (hs : s = 0)
  subst hs
  rw [ckRealize_zero_fst, ckBoundaryEval_ckExtension, planeWaveLinear,
    Algebra.TensorProduct.tmul_pow, one_pow, cliffordPolynomialRealize_tmul]
  simp only [planeWavePoly, zero_smul, sub_zero, smul_pow, one_pow, map_pow, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, mul_comm]

/-- **`p(x, t) = ∑ⱼ zⱼ tⱼ = CK(⟨x, t⟩)`** [BDS82, 15.7.1, pp. 126–127], `t ≠ 0`. -/
theorem ckRealize_ckExtension_planeWaveLinear {t : 𝔼} (ht : t ≠ 0) :
    ckRealize n (ckExtension (planeWaveLinear t)) = planeWavePoly t := by
  simpa [ckProductPow_ckExtension] using ckRealize_ckProductPow_planeWaveLinear ht 1

end CliffordAnalysis
