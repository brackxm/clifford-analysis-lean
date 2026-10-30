/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.GeneralizedTaylor.AxisGlue

/-!
# Domains that are unions of axis balls

For `ℝ^{a+b} = ℝ^a × ℝ^b`, the generalized Taylor series of `GeneralizedTaylor/AxisGlue.lean`
lives on the axis region of `Ω`, the union of the balls of `Ω` centred on the axis `{x = 0}`.
When `Ω` is its own axis region — in particular when `Ω` is a union of balls centred on the axis,
such as a tube `{|x| < ρ}` — the expansion `f = ∑_k f_k` of [DSS92, II.5.2, Theorem 5.2.2 (i),
p. 269] holds on all of `Ω`. Such domains are domains of the source's kind ([DSS92, II.5.1,
p. 265]): membership of `(x, y)` depends on `|x|` only and is monotone in it, so the domain is
`SO(a)`-invariant and its sections parallel to `ℝ^a` are balls about the axis, hence convex.

* `firstBlockNormSq`, `norm_sub_axis_sq` — `|(x, y) − (0, y_c)|² = |x|² + |y − y_c|²`.
* `axisBallRegion_eq_of_eq_iUnion` — **a union of axis balls is its own axis region**.
* `mem_of_firstBlockNormSq_le` — **a union of axis balls is axially convex**: if `(x, y)` lies in it
  and `|x'| ≤ |x|`, so does `(x', y)`.
* `axialTube`, `preimage_axialTube`, `axisBallRegion_axialTube` — the tube `{|x| < ρ}`, `ρ > 0`, is
  the union of the balls `B((0, y), ρ)`, so its own axis region.
* `hasSum_generalizedTaylorFunctionOn_of_axisBallRegion_eq`,
  `tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionOn_of_axisBallRegion_eq`,
  `generalizedTaylorFunctionOn_monogenic_of_axisBallRegion_eq` — **`f = ∑_k f_k` on all of `Ω`**,
  uniformly on compact subsets, `f_k` monogenic on `Ω`, when `Ω` is its own axis region.

## Deviations from the source

Not every domain of the source's kind is a union of axis balls: in `{|x| < r(y)}` a point `(x, y)`
with `|x|` close to `r(y)` lies in no ball centred on the axis inside the domain when `r` drops
steeply near `y`. On such domains the expansion here covers the axis region only.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

namespace CliffordAnalysis

variable {a b : ℕ}

/-- `|x|²` for `z = (x, y) ∈ ℝ^{a+b}`. -/
def firstBlockNormSq (z : EuclideanPoint (a + b)) : ℝ :=
  ∑ i : Fin a, z (Fin.castAdd b i) ^ 2

theorem firstBlockNormSq_nonneg (z : EuclideanPoint (a + b)) : 0 ≤ firstBlockNormSq z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **The distance to an axis point**: for `c = (0, y_c)`,
`|(x, y) − c|² = |x|² + |y − y_c|²`. -/
theorem norm_sub_axis_sq {c : EuclideanPoint (a + b)} (hc : ∀ i ∈ firstBlock a b, c i = 0)
    (w : EuclideanSpace ℝ (Fin (a + b))) :
    ‖w - (euclideanSpaceEquiv (a + b)).symm c‖ ^ 2 =
      firstBlockNormSq (euclideanSpaceEquiv (a + b) w) +
        ∑ j : Fin b, (w (Fin.natAdd a j) - c (Fin.natAdd a j)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add, firstBlockNormSq]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp [hc _ (castAdd_mem_firstBlock i)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp

/-- The axis point `(0, y)`. -/
theorem axisPoint_mem (y : EuclideanPoint b) :
    ∀ i ∈ firstBlock a b, (Fin.append (0 : EuclideanPoint a) y : EuclideanPoint (a + b)) i = 0 :=
  fun i hi => by
    simp only [firstBlock, Finset.mem_map, Finset.mem_univ, true_and, Fin.castAddEmb_apply] at hi
    obtain ⟨i, rfl⟩ := hi
    simp

/-- **A union of axis balls is its own axis region**: if `Ω` is a union of balls `B(cᵢ, Rᵢ)` with
centres on the axis, every point of `Ω` lies in an axis ball of `Ω`. -/
theorem axisBallRegion_eq_of_eq_iUnion {ι : Type*} {Ω : Set (EuclideanPoint (a + b))}
    {c : ι → EuclideanPoint (a + b)} {R : ι → ℝ} (hc : ∀ i, ∀ l ∈ firstBlock a b, c i l = 0)
    (hΩ : euclideanSpaceEquiv (a + b) ⁻¹' Ω =
      ⋃ i, ball ((euclideanSpaceEquiv (a + b)).symm (c i)) (R i)) :
    axisBallRegion Ω = euclideanSpaceEquiv (a + b) ⁻¹' Ω := by
  refine Set.Subset.antisymm (fun v ⟨c', R', hcR, hv⟩ => hcR.2 hv) fun v hv => ?_
  rw [hΩ] at hv
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hv
  exact ⟨c i, R i, ⟨hc i, hΩ ▸ Set.subset_iUnion (fun i =>
    ball ((euclideanSpaceEquiv (a + b)).symm (c i)) (R i)) i⟩, hi⟩

/-- **A union of axis balls is axially convex**: membership of `(x, y)` depends on `|x|` only and
is monotone in `|x|`, so the domain is `SO(a)`-invariant and its sections `{x : (x, y) ∈ Ω}` are
balls about `0` — the source's standing assumption ([DSS92, II.5.1, p. 265]). -/
theorem mem_of_firstBlockNormSq_le {ι : Type*} {c : ι → EuclideanPoint (a + b)} {R : ι → ℝ}
    (hc : ∀ i, ∀ l ∈ firstBlock a b, c i l = 0) {z z' : EuclideanPoint (a + b)}
    (hz : (euclideanSpaceEquiv (a + b)).symm z ∈
      ⋃ i, ball ((euclideanSpaceEquiv (a + b)).symm (c i)) (R i))
    (hy : ∀ j : Fin b, z' (Fin.natAdd a j) = z (Fin.natAdd a j))
    (hx : firstBlockNormSq z' ≤ firstBlockNormSq z) :
    (euclideanSpaceEquiv (a + b)).symm z' ∈
      ⋃ i, ball ((euclideanSpaceEquiv (a + b)).symm (c i)) (R i) := by
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
  refine Set.mem_iUnion.2 ⟨i, ?_⟩
  rw [mem_ball, dist_eq_norm] at hi ⊢
  have h1 := norm_sub_axis_sq (hc i) ((euclideanSpaceEquiv (a + b)).symm z)
  have h2 := norm_sub_axis_sq (hc i) ((euclideanSpaceEquiv (a + b)).symm z')
  simp only [ContinuousLinearEquiv.apply_symm_apply, euclideanSpaceEquiv_symm_apply_coord,
    hy] at h1 h2
  have h3 : ‖(euclideanSpaceEquiv (a + b)).symm z' - (euclideanSpaceEquiv (a + b)).symm (c i)‖ ^ 2
      < R i ^ 2 := by
    rw [h2]
    calc _ ≤ firstBlockNormSq z + ∑ j : Fin b, (z (Fin.natAdd a j) - c i (Fin.natAdd a j)) ^ 2 :=
          by linarith
      _ = _ := h1.symm
      _ < R i ^ 2 := by
          have := norm_nonneg ((euclideanSpaceEquiv (a + b)).symm z -
            (euclideanSpaceEquiv (a + b)).symm (c i))
          nlinarith
  exact abs_lt_of_sq_lt_sq' h3 ((norm_nonneg _).trans hi.le) |>.2

/-- **The tube `{|x| < ρ}`**, `ρ > 0`, the union of the axis balls `B((0, y), ρ)`. -/
def axialTube (a b : ℕ) (ρ : ℝ) : Set (EuclideanPoint (a + b)) :=
  {z | firstBlockNormSq z < ρ ^ 2}

theorem preimage_axialTube {ρ : ℝ} (hρ : 0 < ρ) :
    euclideanSpaceEquiv (a + b) ⁻¹' axialTube a b ρ =
      ⋃ y : EuclideanPoint b, ball ((euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y)) ρ := by
  ext w
  simp only [Set.mem_preimage, axialTube, Set.mem_ofPred_eq, Set.mem_iUnion, mem_ball,
    dist_eq_norm]
  constructor
  · intro hw
    refine ⟨fun j => w (Fin.natAdd a j), ?_⟩
    have h := norm_sub_axis_sq (axisPoint_mem (a := a) fun j => w (Fin.natAdd a j)) w
    simp only [Fin.append_right, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, add_zero] at h
    exact abs_lt_of_sq_lt_sq' (h ▸ hw) hρ.le |>.2
  · rintro ⟨y, hy⟩
    have h := norm_sub_axis_sq (axisPoint_mem (a := a) y) w
    have hs : 0 ≤ ∑ j : Fin b, (w (Fin.natAdd a j) -
        (Fin.append (0 : EuclideanPoint a) y : EuclideanPoint (a + b)) (Fin.natAdd a j)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hy2 : ‖w - (euclideanSpaceEquiv (a + b)).symm (Fin.append 0 y)‖ ^ 2 < ρ ^ 2 :=
      pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero
    linarith

/-- The tube is its own axis region. -/
theorem axisBallRegion_axialTube {ρ : ℝ} (hρ : 0 < ρ) :
    axisBallRegion (axialTube a b ρ) = euclideanSpaceEquiv (a + b) ⁻¹' axialTube a b ρ :=
  axisBallRegion_eq_of_eq_iUnion (fun y => axisPoint_mem y) (preimage_axialTube hρ)

/-! ## The generalized Taylor series on all of such a domain -/

section Full

variable (ha : 0 < a) (hb : 0 < b)
  {f : EuclideanPoint (a + b) → EuclideanCliffordAlgebra (a + b)}
  {Ω : Set (EuclideanPoint (a + b))} (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω)
  (hD : Set.EqOn (smoothDirac f) 0 Ω)
  (hreg : axisBallRegion Ω = euclideanSpaceEquiv (a + b) ⁻¹' Ω)
include ha hb hΩ hf hD hreg

/-- **The generalized Taylor series on all of `Ω`** ([DSS92, II.5.2, Theorem 5.2.2 (i), p. 269]),
for `Ω` its own axis region (e.g. a union of axis balls, `axisBallRegion_eq_of_eq_iUnion`, or a
tube, `axisBallRegion_axialTube`): `f = ∑_k f_k` on `Ω`, uniformly on compact subsets, with `f_k`
monogenic on `Ω`. -/
theorem hasSum_generalizedTaylorFunctionOn_of_axisBallRegion_eq
    {v : EuclideanSpace ℝ (Fin (a + b))} (hv : euclideanSpaceEquiv (a + b) v ∈ Ω) :
    HasSum (fun k => cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v)
      (cliffordCoordinatesL2 f v) :=
  hasSum_generalizedTaylorFunctionOn ha hb hΩ hf hD (hreg ▸ hv)

theorem tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionOn_of_axisBallRegion_eq :
    TendstoLocallyUniformlyOn
      (fun N v => ∑ k ∈ Finset.range N,
        cliffordCoordinatesL2 (generalizedTaylorFunctionOn Ω f k) v)
      (cliffordCoordinatesL2 f) atTop (euclideanSpaceEquiv (a + b) ⁻¹' Ω) :=
  hreg ▸ tendstoLocallyUniformlyOn_sum_generalizedTaylorFunctionOn ha hb hΩ hf hD

theorem generalizedTaylorFunctionOn_monogenic_of_axisBallRegion_eq (k : ℕ) :
    CliffordContDiffOn 2 (generalizedTaylorFunctionOn Ω f k) Ω ∧
      Set.EqOn (smoothDirac (generalizedTaylorFunctionOn Ω f k)) 0 Ω := by
  have h := generalizedTaylorFunctionOn_monogenic ha hb hΩ hf hD (Ω := Ω) k
  have hset : (euclideanSpaceEquiv (a + b)).symm ⁻¹' axisBallRegion Ω = Ω := by
    rw [hreg]; ext x; simp
  rwa [hset] at h

end Full

end CliffordAnalysis
