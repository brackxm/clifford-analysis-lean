/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.FueterSeriesCoefficients
public import CliffordAnalysis.GeneralizedPower.Kelvin
public import CliffordAnalysis.Harmonic.LaurentKernel

/-!
# The Cauchy kernel expanded in Fueter polynomials and its derivatives

[BDS82, 11.4.2, (11.10)–(11.11), pp. 78–79]: for `|x| < |y|`, the Cauchy kernel expands as

`E(y − x) = ∑ₖ ∑_{(l₁,…,l_k)} V_{l₁…l_k}(x) W_{l₁…l_k}(y)`   (11.10)
`        = ∑ₖ ∑_{(l₁,…,l_k)} W_{l₁…l_k}(y) V_{l₁…l_k}(x)`   (11.11)

with `V_{l₁…l_k}` the Fueter polynomials and
`W_{l₁…l_k}(y) = (−1)ᵏ ∂_{y_{l₁}} ⋯ ∂_{y_{l_k}} E(y) = [∂_{u_{l₁}} ⋯ ∂_{u_{l_k}} E(y − u)]_{u=0}`;
and [BDS82, 11.4.3, p. 79] identifies the homogeneous parts: for each `k` the two inner sums agree.

## Main results

* `ckCauchyKernelDeriv` — `W_{l₁…l_k}(y) = [∂_{u_{l₁}} ⋯ ∂_{u_{l_k}} E(y − u)]_{u=0}`.
* `ckCauchyKernelDeriv_eq` — `W_{l₁…l_k}(y) = (−1)ᵏ ∂_{y_{l₁}} ⋯ ∂_{y_{l_k}} E(y)`.
* `hasSum_ckCauchyKernel_sub_fueter` — **(11.10)**: for `|x| < |y|`,
  `E(y − x) = ∑ₖ (1/k!) ∑_{l ∈ {1,…,n}^k} V_{l₁…l_k}(x) W_{l₁…l_k}(y)`.
* `sum_fueter_mul_ckCauchyKernelDeriv_comm` — [BDS82, 11.4.3, p. 79]: for every `k` and every
  point, `∑_l V_{l₁…l_k}(x) W_{l₁…l_k}(y) = ∑_l W_{l₁…l_k}(y) V_{l₁…l_k}(x)`.
* `hasSum_ckCauchyKernel_sub_fueter_right` — **(11.11)**: for `|x| < |y|`,
  `E(y − x) = ∑ₖ (1/k!) ∑_{l ∈ {1,…,n}^k} W_{l₁…l_k}(y) V_{l₁…l_k}(x)`.

## Relation to the source

The model is `ℝ × ℝⁿ` with `∂₀ + D` (the source's `m = n`), `n ≥ 1`, and `E` is `ckCauchyKernel n`,
`x̄/|x|^{n+1}` without the source's factor `1/ω_{m+1}` (as in
`GeneralizedPower/GeneralizedCKCauchyKernel.lean`); both sides of (11.10)–(11.11) are linear in `E`,
so the factor cancels. The condition `|x| < |y|` is in the Euclidean norm of `ℝ^{n+1}`, read through
`ckSpaceEquiv`. The sums run over all sequences `l ∈ {1,…,n}^k` with `V_{l₁…l_k}` the mean of the
`k!` ordered products of `z_{l₁}, …, z_{l_k}` (`ckFueterSymmetrized`), weighted by `1/k!`, as in
`CKSmooth/TaylorSpatial.lean`, where the `k!/α!` sequences of exponent `α` turn this into the
source's sum over combinations `∑_α V_α ∂^α`. The source states normal convergence on `|x| < R <
|y|`; here the series converges at every `x` with `|x| < |y|`, in coordinates, and no
normal-convergence bound is stated.

The source derives (11.10) from the expansion (11.7) of the potential `|y − x|^{1−m}` by applying
`D̄_x` and rearranging (11.9); here (11.10) is the Taylor expansion of the monogenic function
`u ↦ E(y − u)` on the ball `|u| < |y|` (`hasSum_ckTaylorTerm_of_ball_subset`) with its Taylor
terms written through the spatial derivatives (`ckTaylorTerm_eq_sum_ckSpatialIteratedDeriv`).
The source obtains (11.11) since `E` is also right monogenic; here (11.11) follows from (11.10)
term by term through the reversion `a ↦ ã`: it fixes `E`, hence the Taylor terms of
`E(y − ·)` and each `W_{l₁…l_k}(y)`, and it fixes each `V_{l₁…l_k}(x)`, a mean over all orderings
of products of the paravectors `z_l`.

The remaining assertions of 11.4.2–11.4.3, the expansion (11.8) through `K_{k,m+1,y}`, the bounds
(11.12) and the monogenicity and homogeneity of the `W_{l₁…l_k}`, are
`FunctionTheory/CauchyKernelTerms.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric

open scoped BigOperators

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ## Realizations, reversion and permutations -/

/-- Realizing `P a` (right multiplication by `a`) is right multiplication by `a` pointwise. -/
theorem ckRealize_ckRightMul (a : EuclideanCliffordAlgebra n) (P : CKPolynomial n)
    (p : ℝ × EuclideanPoint n) :
    ckRealize n (ckRightMul a P) p = ckRealize n P p * a := by
  induction P using TensorProduct.inductionOn with
  | tmul b q =>
    change ckRealize n (ckRightMul a (CKPolynomial.tmul b q)) p =
      ckRealize n (CKPolynomial.tmul b q) p * a
    rw [ckRightMul_tmul, ckRealize_tmul, ckRealize_tmul, smul_mul_assoc]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, add_mul, hP, hQ]

/-- Reversing a product of reversion-invariant factors reverses their order. -/
theorem reverse_list_prod_of_forall {L : List (EuclideanCliffordAlgebra n)}
    (h : ∀ a ∈ L, CliffordAlgebra.reverse a = a) :
    CliffordAlgebra.reverse L.prod = L.reverse.prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.prod_cons, CliffordAlgebra.reverse.map_mul,
      ih fun b hb => h b (List.mem_cons_of_mem _ hb),
      h a List.mem_cons_self, List.reverse_cons, List.prod_append, List.prod_singleton]

/-- The permutations of a list, each reversed, are the permutations of the list, up to order. -/
theorem perm_map_reverse_permutations {α : Type*} (l : List α) :
    (l.permutations.map List.reverse).Perm l.permutations := by
  have hl : (List.finRange l.length).map l.get = l := List.map_get_finRange l
  have hs : ((List.finRange l.length).permutations.map List.reverse).Perm
      (List.finRange l.length).permutations := by
    have hnd := List.nodup_permutations _ (List.nodup_finRange l.length)
    refine (List.perm_ext_iff_of_nodup (hnd.map List.reverse_injective) hnd).2 fun t => ?_
    rw [List.mem_map, List.mem_permutations]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact (List.reverse_perm u).trans (List.mem_permutations.1 hu)
    · intro ht
      exact ⟨t.reverse, List.mem_permutations.2 ((List.reverse_perm t).trans ht),
        List.reverse_reverse t⟩
  rw [← hl, ← List.map_permutations, List.map_map]
  have hc : List.reverse ∘ List.map l.get = List.map l.get ∘ List.reverse := by
    funext u
    simp [List.map_reverse]
  rw [hc, ← List.map_map]
  exact hs.map _

/-- `zᵢ = xᵢ − x₀ eᵢ` is fixed by the reversion. -/
theorem reverse_ckRealize_ckFueterVariable (i : Fin n) (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckRealize n (ckFueterVariable i) p) =
      ckRealize n (ckFueterVariable i) p := by
  rw [ckRealize_ckFueterVariable, map_sub, map_smul, map_smul, CliffordAlgebra.reverse.map_one,
    CliffordAlgebra.reverse_ι]

/-- The ordered product `z_{l₁} ⋯ z_{l_k}` reversed is `z_{l_k} ⋯ z_{l₁}`. -/
theorem reverse_ckRealize_ckFueterWordProduct (l : List (Fin n)) (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckRealize n (ckFueterWordProduct l) p) =
      ckRealize n (ckFueterWordProduct l.reverse) p := by
  have hw : ∀ m : List (Fin n), ckRealize n (ckFueterWordProduct m) p =
      (m.map fun i => ckRealize n (ckFueterVariable i) p).prod := fun m => by
    rw [ckFueterWordProduct, map_list_prod, Pi.list_prod_apply, List.map_map, List.map_map]
    rfl
  rw [hw, hw, reverse_list_prod_of_forall, List.map_reverse]
  intro a ha
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact reverse_ckRealize_ckFueterVariable i p

/-- **`V_{l₁…l_k}(x)` is fixed by the reversion**: it is the mean of the products of the
`z_{lⱼ}` over all orderings. -/
theorem reverse_ckRealize_ckFueterSymmetrized (l : List (Fin n)) (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckRealize n (ckFueterSymmetrized l) p) =
      ckRealize n (ckFueterSymmetrized l) p := by
  have hs : ∀ L : List (CKPolynomial n),
      ckRealize n L.sum p = (L.map fun P => ckRealize n P p).sum :=
    fun L => by rw [map_list_sum, Pi.list_sum_apply, List.map_map]; rfl
  rw [ckFueterSymmetrized, map_smul, Pi.smul_apply, map_smul, hs, map_list_sum, List.map_map,
    List.map_map]
  congr 1
  have h1 : (CliffordAlgebra.reverse ∘ fun P => ckRealize n P p) ∘ ckFueterWordProduct =
      ((fun P => ckRealize n P p) ∘ ckFueterWordProduct) ∘ List.reverse := by
    funext m
    exact reverse_ckRealize_ckFueterWordProduct m p
  rw [h1, ← List.map_map, ((perm_map_reverse_permutations l).map _).sum_eq, List.map_map]

/-- The Cauchy kernel is fixed by the reversion: `x̄/|x|^{n+1}` is a paravector. -/
theorem reverse_ckCauchyKernel (p : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse (ckCauchyKernel n p) = ckCauchyKernel n p := by
  simp only [ckCauchyKernel, smoothAxial, map_add, map_smul, CliffordAlgebra.reverse.map_one,
    CliffordAlgebra.reverse_ι]

/-- If `F` is fixed by the reversion pointwise, so is every iterated derivative of `F`. -/
theorem reverse_iteratedFDeriv_ckCoordinates
    {F : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hF : ∀ q, CliffordAlgebra.reverse (F q) = F q) (a : ℝ × EuclideanPoint n) {k : ℕ}
    (v : Fin k → ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse ((𝔈).symm (iteratedFDeriv ℝ k (ckCoordinates F) a v)) =
      (𝔈).symm (iteratedFDeriv ℝ k (ckCoordinates F) a v) := by
  have hc : ckCoordinates F = reverseCoordEquiv n ∘ ckCoordinates F := by
    funext q
    simp only [Function.comp_apply, reverseCoordEquiv, ckCoordinates]
    change _ = 𝔈 (CliffordAlgebra.reverse ((𝔈).symm (𝔈 (F q))))
    rw [LinearEquiv.symm_apply_apply, hF]
  have h := congrArg (fun G => (iteratedFDeriv ℝ k G a) v) hc
  simp only [ContinuousLinearEquiv.iteratedFDeriv_comp_left,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] at h
  conv_rhs => rw [h]
  change _ = (𝔈).symm (𝔈 (CliffordAlgebra.reverse ((𝔈).symm _)))
  rw [LinearEquiv.symm_apply_apply]

/-! ## The derivatives of the Cauchy kernel -/

/-- **The derivatives of the Cauchy kernel** [BDS82, 11.4.2, pp. 78–79]:
`W_{l₁…l_k}(y) = [∂_{u_{l₁}} ⋯ ∂_{u_{l_k}} E(y − u)]_{u=0}`. -/
def ckCauchyKernelDeriv (y : ℝ × EuclideanPoint n) {k : ℕ} (l : Fin k → Fin n) :
    EuclideanCliffordAlgebra n :=
  ckSpatialIteratedDeriv (fun u => ckCauchyKernel n (y - u)) 0 l

/-- **`W_{l₁…l_k}(y) = (−1)ᵏ ∂_{y_{l₁}} ⋯ ∂_{y_{l_k}} E(y)`** [BDS82, 11.4.2, p. 79]. -/
theorem ckCauchyKernelDeriv_eq (y : ℝ × EuclideanPoint n) {k : ℕ} (l : Fin k → Fin n) :
    ckCauchyKernelDeriv y l = (-1 : ℝ) ^ k • ckSpatialIteratedDeriv (ckCauchyKernel n) y l := by
  set g : ℝ × EuclideanPoint n → EuclideanCliffordCoordinates n :=
    fun v => ckCoordinates (ckCauchyKernel n) (v - -y)
  set ν : (ℝ × EuclideanPoint n) ≃L[ℝ] ℝ × EuclideanPoint n := ContinuousLinearEquiv.neg ℝ
  have hc : ckCoordinates (fun u => ckCauchyKernel n (y - u)) = g ∘ ν := by
    funext u
    show 𝔈 (ckCauchyKernel n (y - u)) = 𝔈 (ckCauchyKernel n (-u - -y))
    rw [neg_sub_neg]
  have hν : iteratedFDeriv ℝ k (g ∘ ν) 0 =
      (iteratedFDeriv ℝ k g (ν 0)).compContinuousLinearMap fun _ => (ν : _ →L[ℝ] _) := by
    simp only [← iteratedFDerivWithin_univ]
    have h := ν.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (Set.mem_univ (ν 0)) k
    rwa [Set.preimage_univ] at h
  have hg : iteratedFDeriv ℝ k g (ν 0) =
      iteratedFDeriv ℝ k (ckCoordinates (ckCauchyKernel n)) y := by
    simp only [g, iteratedFDeriv_comp_sub, map_zero, zero_sub, neg_neg]
  rw [ckCauchyKernelDeriv, ckSpatialIteratedDeriv, ckSpatialIteratedDeriv, hc, hν, hg, ← map_smul]
  congr 1
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have h := (iteratedFDeriv ℝ k (ckCoordinates (ckCauchyKernel n)) y).map_smul_univ
    (fun _ => (-1 : ℝ)) fun j => ckSpatialDirection (l j)
  simp only [neg_one_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  rfl

/-! ## The expansions (11.10) and (11.11) -/

/-- The open set `{u : y − u ≠ 0}` on which `u ↦ E(y − u)` is monogenic. -/
theorem isOpen_ckCauchyKernelSubDomain (y : ℝ × EuclideanPoint n) :
    IsOpen ((fun u => y - u) ⁻¹' axialDomain n ckKernelDomain) :=
  (isOpen_axialDomain isOpen_ckKernelDomain).preimage (continuous_const.sub continuous_id)

/-- `u ↦ E(y − u)` is monogenic on `{u : y − u ≠ 0}`. -/
theorem smoothCKMonogenicOnNhd_ckCauchyKernel_sub (y : ℝ × EuclideanPoint n) :
    SmoothCKMonogenicOnNhd (fun u => ckCauchyKernel n (y - u))
      ((fun u => y - u) ⁻¹' axialDomain n ckKernelDomain) := by
  intro u hu
  have h1 : SmoothCKMonogenicAt (ckCauchyKernel n) (-u - -y) := by
    rw [neg_sub_neg]
    exact smoothCKMonogenicOnNhd_ckCauchyKernel _ hu
  have h2 := SmoothCKMonogenicAt.comp_neg (SmoothCKMonogenicAt.comp_sub h1)
  have h3 : (fun q => (fun v => ckCauchyKernel n (v - -y)) (-q)) =
      fun q => ckCauchyKernel n (y - q) := by
    funext q
    simp only [neg_sub_neg]
  rw [h3] at h2
  exact h2

/-- `u ↦ E(y − u)` is fixed by the reversion. -/
theorem reverse_ckCauchyKernel_sub (y : ℝ × EuclideanPoint n) (u : ℝ × EuclideanPoint n) :
    CliffordAlgebra.reverse ((fun u => ckCauchyKernel n (y - u)) u) =
      (fun u => ckCauchyKernel n (y - u)) u :=
  reverse_ckCauchyKernel _

/-- The `k`-th Taylor term of `u ↦ E(y − u)` at `0` is `∑_l V_{l₁…l_k} W_{l₁…l_k}(y)`. -/
theorem ckTaylorTerm_ckCauchyKernel_sub (hn : 1 ≤ n) {y : ℝ × EuclideanPoint n} (hy : y ≠ 0)
    (k : ℕ) (p : ℝ × EuclideanPoint n) :
    ckTaylorTerm (fun u => ckCauchyKernel n (y - u)) 0 k p = ∑ l : Fin k → Fin n,
      ckRealize n (ckFueterSymmetrized (List.ofFn l)) p * ckCauchyKernelDeriv y l := by
  have h0 : (0 : ℝ × EuclideanPoint n) ∈ (fun u => y - u) ⁻¹' axialDomain n ckKernelDomain := by
    show y - 0 ∈ axialDomain n ckKernelDomain
    rw [sub_zero]
    exact mem_ckKernelDomain hy
  rw [ckTaylorTerm_eq_sum_ckSpatialIteratedDeriv hn (isOpen_ckCauchyKernelSubDomain y)
    (smoothCKMonogenicOnNhd_ckCauchyKernel_sub y) h0 k, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [ckRealize_ckRightMul]
  rfl

/-- **The expansion (11.10) of the Cauchy kernel** [BDS82, 11.4.2, (11.10), p. 78], `n ≥ 1`:
for `|x| < |y|`, `E(y − x) = ∑ₖ (1/k!) ∑_{l ∈ {1,…,n}^k} V_{l₁…l_k}(x) W_{l₁…l_k}(y)`, with
`V_{l₁…l_k}` the symmetrized product of `z_{l₁}, …, z_{l_k}` (`ckFueterSymmetrized`) and
`W_{l₁…l_k}(y) = (−1)ᵏ ∂_{y_{l₁}} ⋯ ∂_{y_{l_k}} E(y)` (`ckCauchyKernelDeriv_eq`), in
coordinates; `|·|` is the Euclidean norm of `ℝ^{n+1}`. -/
theorem hasSum_ckCauchyKernel_sub_fueter (hn : 1 ≤ n) {x y : ℝ × EuclideanPoint n}
    (hxy : ‖(ckSpaceEquiv n).symm x‖ < ‖(ckSpaceEquiv n).symm y‖) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ • 𝔈 (∑ l : Fin k → Fin n,
        ckRealize n (ckFueterSymmetrized (List.ofFn l)) x * ckCauchyKernelDeriv y l))
      (𝔈 (ckCauchyKernel n (y - x))) := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hxy
    exact (norm_nonneg _).not_gt hxy
  have hB : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) ‖(ckSpaceEquiv n).symm y‖ ⊆
      ckSpaceEquiv n ⁻¹' ((fun u => y - u) ⁻¹' axialDomain n ckKernelDomain) := by
    intro z hz
    rw [mem_ball_zero_iff] at hz
    show y - ckSpaceEquiv n z ∈ axialDomain n ckKernelDomain
    refine mem_ckKernelDomain fun h => hz.ne ?_
    rw [sub_eq_zero.1 h, ContinuousLinearEquiv.symm_apply_apply]
  have h := hasSum_ckTaylorTerm_of_ball_subset hn (isOpen_ckCauchyKernelSubDomain y)
    (smoothCKMonogenicOnNhd_ckCauchyKernel_sub y) hB (x := (ckSpaceEquiv n).symm x)
    (by simpa using hxy)
  simp only [map_zero, sub_zero, ContinuousLinearEquiv.apply_symm_apply] at h
  refine h.congr_fun fun k => ?_
  rw [ckCoordinates, ckTaylorTerm_ckCauchyKernel_sub hn hy]

/-- **The homogeneous parts of (11.10) and (11.11) agree** [BDS82, 11.4.3, p. 79], `n ≥ 1`,
`y ≠ 0`: for every `k` and every point `x`,
`∑_l V_{l₁…l_k}(x) W_{l₁…l_k}(y) = ∑_l W_{l₁…l_k}(y) V_{l₁…l_k}(x)`. -/
theorem sum_fueter_mul_ckCauchyKernelDeriv_comm (hn : 1 ≤ n) {y : ℝ × EuclideanPoint n}
    (hy : y ≠ 0) (k : ℕ) (x : ℝ × EuclideanPoint n) :
    ∑ l : Fin k → Fin n,
        ckRealize n (ckFueterSymmetrized (List.ofFn l)) x * ckCauchyKernelDeriv y l =
      ∑ l : Fin k → Fin n,
        ckCauchyKernelDeriv y l * ckRealize n (ckFueterSymmetrized (List.ofFn l)) x := by
  have hW : ∀ l : Fin k → Fin n,
      CliffordAlgebra.reverse (ckCauchyKernelDeriv y l) = ckCauchyKernelDeriv y l := fun l =>
    reverse_iteratedFDeriv_ckCoordinates (reverse_ckCauchyKernel_sub y) 0 _
  have hT : CliffordAlgebra.reverse (ckTaylorTerm (fun u => ckCauchyKernel n (y - u)) 0 k x) =
      ckTaylorTerm (fun u => ckCauchyKernel n (y - u)) 0 k x :=
    reverse_iteratedFDeriv_ckCoordinates (reverse_ckCauchyKernel_sub y) 0 _
  rw [ckTaylorTerm_ckCauchyKernel_sub hn hy, map_sum] at hT
  rw [← hT]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [CliffordAlgebra.reverse.map_mul, hW, reverse_ckRealize_ckFueterSymmetrized]

/-- **The expansion (11.11) of the Cauchy kernel** [BDS82, 11.4.2, (11.11), p. 78], `n ≥ 1`:
for `|x| < |y|`, `E(y − x) = ∑ₖ (1/k!) ∑_{l ∈ {1,…,n}^k} W_{l₁…l_k}(y) V_{l₁…l_k}(x)`, in
coordinates; `|·|` is the Euclidean norm of `ℝ^{n+1}`. -/
theorem hasSum_ckCauchyKernel_sub_fueter_right (hn : 1 ≤ n) {x y : ℝ × EuclideanPoint n}
    (hxy : ‖(ckSpaceEquiv n).symm x‖ < ‖(ckSpaceEquiv n).symm y‖) :
    HasSum (fun k => ((k.factorial : ℝ))⁻¹ • 𝔈 (∑ l : Fin k → Fin n,
        ckCauchyKernelDeriv y l * ckRealize n (ckFueterSymmetrized (List.ofFn l)) x))
      (𝔈 (ckCauchyKernel n (y - x))) := by
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero, norm_zero] at hxy
    exact (norm_nonneg _).not_gt hxy
  refine (hasSum_ckCauchyKernel_sub_fueter hn hxy).congr_fun fun k => ?_
  rw [sum_fueter_mul_ckCauchyKernelDeriv_comm hn hy]

end CliffordAnalysis
