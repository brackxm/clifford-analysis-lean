/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKFueterPolynomial
public import ClassicalAnalysis.Algebra.PermutationPolarization

/-!
# Fueter's polynomials `V_{l₁…l_p}` of [DB78, §2.3]

With `z_l = x_l e₀ − x₀ e_l` and `V_{l₁…l_q} = (1/q!) ∑ z_{l₁} ⋯ z_{l_q}`, the sum over the
distinguishable permutations of `l₁, …, l_q` (`ckFueterV`, `V = e₀` for `q = 0`), in the CK setting
`D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{m+1}`, `A = Cl_{0,m}`:

* `V_{l₁…l_q}` is left and right monogenic (`ckPointDirac_ckFueterV`,
  `ckPointRightDirac_ckFueterV`), so `(x₀ʲ/j!) V_{l₁…l_q}` is left and right `(j+1)`-monogenic
  [DB78, Proposition 2.4] (`ckFueterV_axis_monogenic`);
* a smooth `Q` homogeneous of degree `p` with `DᵏQ = 0`, `k ≤ p + 1`, is
  `Q(x) = ∑_{j<k} ∑_{(l₁,…,l_{p−j})} (x₀ʲ/j!) V_{l₁…l_{p−j}}(x) ∂^{p−j}DʲQ/∂x_{l₁}⋯∂x_{l_{p−j}}`,
  the second sum over the combinations [DB78, Proposition 2.3 and its Corollary 1]
  (`eq_sum_ckFueterV_ckPointDirac_iterate`, `eq_sum_ckFueterV_of_ckHomogeneous`).

## The argument

As for `ℍ` (`FunctionTheory/Quaternion/QuaternionFueterMonogenic.lean`): for `t ∈ ℝ^m`,
`W = ∑ t_l z_l = r(x) − x₀u`, `r` real and `u = ∑ t_l e_l`, so the constant partials of `W` commute
with `W`, `∂_α W^{q+1} = (q + 1) W^q ∂_αW`, and `DW^q = 0 = W^qD`
(`ckPointDirac_ckFueterW_pow`, `ckPointRightDirac_ckFueterW_pow`). The sum over all orderings is
an alternating sum of such powers (`sum_perm_ofFn_prod_eq`), and the sum over all orderings is the
order of the stabilizer times the sum over the distinguishable ones (`ckFueterSym_eq_card_smul`).
Proposition 2.3 regroups the sum over `{1,…,m}^{p−j}` of Fueter's formula for `Dᵏ`
(`eq_sum_ckFueterProduct_ckPointDirac_iterate`) by the nondecreasing rearrangement
(`Tuple.sort`, `sum_eq_sum_monotone_sum_ckDistPerms`), the partials depending only on how often each
direction occurs (`ckPartialWord_succ_eq_ckSpatialDeriv`). [DB78] proves Proposition 2.4 by the
cancellation in the symmetric sum and Proposition 2.3 by induction on `p` with Euler's formula.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## `W = ∑ t_l z_l` -/

/-- `u = ∑ t_l e_l`. -/
def ckFueterU (t : Fin n → ℝ) : EuclideanCliffordAlgebra n :=
  ∑ l, t l • ιₙ (standardBasisVector l)

/-- `W = ∑ t_l z_l`. -/
def ckFueterW (t : Fin n → ℝ) (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  ∑ l, t l • ckFueterZ l x

/-- `W = r − x₀u` with `r` real. -/
theorem ckFueterW_eq (t : Fin n → ℝ) (x : EuclideanPoint (n + 1)) :
    ckFueterW t x = (∑ l, t l * x l.succ) • (1 : EuclideanCliffordAlgebra n) -
      x 0 • ckFueterU t := by
  simp only [ckFueterW, ckFueterZ, ckFueterU, smul_sub, Finset.sum_sub_distrib, smul_smul,
    Finset.sum_smul, Finset.smul_sum, mul_comm (x 0)]

/-- `W` in coordinates, a continuous linear map. -/
def ckFueterWCLM (t : Fin n → ℝ) : EuclideanPoint (n + 1) →L[ℝ] EuclideanCliffordCoordinates n :=
  ∑ l, t l • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) l.succ).smulRight
      (𝔈 n 1) -
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight
      (𝔈 n (ckFueterU t))

theorem ckFueterWCLM_apply (t : Fin n → ℝ) (x : EuclideanPoint (n + 1)) :
    ckFueterWCLM t x = 𝔈 n (ckFueterW t x) := by
  rw [ckFueterW_eq, map_sub, map_smul, map_smul]
  simp [ckFueterWCLM, Finset.sum_smul, smul_smul]

theorem ckPartial_ckFueterW (t : Fin n → ℝ) (α : Fin (n + 1)) (x : EuclideanPoint (n + 1)) :
    ckPartial α (ckFueterW t) x = (𝔈 n).symm (ckFueterWCLM t (standardBasisVector α)) := by
  have h : (fun y => 𝔈 n (ckFueterW t y)) = ckFueterWCLM t :=
    funext fun y => (ckFueterWCLM_apply t y).symm
  simp only [ckPartial, h, ContinuousLinearMap.fderiv]

theorem ckPartial_zero_ckFueterW (t : Fin n → ℝ) (x : EuclideanPoint (n + 1)) :
    ckPartial 0 (ckFueterW t) x = -ckFueterU t := by
  rw [ckPartial_ckFueterW]
  apply (𝔈 n).injective
  simp [ckFueterWCLM, standardBasisVector, Fin.succ_ne_zero]

theorem ckPartial_succ_ckFueterW (t : Fin n → ℝ) (l : Fin n) (x : EuclideanPoint (n + 1)) :
    ckPartial l.succ (ckFueterW t) x = t l • (1 : EuclideanCliffordAlgebra n) := by
  rw [ckPartial_ckFueterW]
  apply (𝔈 n).injective
  simp [ckFueterWCLM, standardBasisVector, Pi.single_apply, Fin.succ_inj,
    (Fin.succ_ne_zero l).symm]

theorem commute_ckPartial_ckFueterW (t : Fin n → ℝ) (α : Fin (n + 1))
    (x y : EuclideanPoint (n + 1)) :
    Commute (ckPartial α (ckFueterW t) x) (ckFueterW t y) := by
  rw [ckFueterW_eq]
  refine Fin.cases ?_ (fun l => ?_) α
  · rw [ckPartial_zero_ckFueterW]
    refine Commute.neg_left (Commute.sub_right ?_ ((Commute.refl _).smul_right _))
    exact (Commute.one_right _).smul_right _
  · rw [ckPartial_succ_ckFueterW]
    exact ((Commute.one_left _).smul_left _)

theorem contDiff_coords_ckFueterW_pow (t : Fin n → ℝ) (q : ℕ) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckFueterW t y ^ q)) := by
  induction q with
  | zero => simpa using contDiff_const
  | succ q ih =>
    have hW : ContDiff ℝ ∞ (fun y => 𝔈 n (ckFueterW t y)) := by
      have h : (fun y => 𝔈 n (ckFueterW t y)) = ckFueterWCLM t :=
        funext fun y => (ckFueterWCLM_apply t y).symm
      rw [h]; exact (ckFueterWCLM t).contDiff
    simpa only [pow_succ'] using contDiff_coords_mul hW ih

/-- **`∂_α W^{q+1} = (q + 1) W^q ∂_αW`**. -/
theorem ckPartial_ckFueterW_pow (t : Fin n → ℝ) (α : Fin (n + 1)) (q : ℕ)
    (x : EuclideanPoint (n + 1)) :
    ckPartial α (fun y => ckFueterW t y ^ (q + 1)) x =
      ((q + 1 : ℕ) : ℝ) • (ckFueterW t x ^ q * ckPartial α (ckFueterW t) x) := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun y => ckFueterW t y ^ (q + 1 + 1)) =
        fun y => ckFueterW t y * ckFueterW t y ^ (q + 1) := funext fun y => pow_succ' _ _
    have hW : DifferentiableAt ℝ (fun y => 𝔈 n (ckFueterW t y)) x := by
      simpa using (contDiff_coords_ckFueterW_pow t 1).differentiable (by simp) x
    rw [hfun, ckPartial_mul hW ((contDiff_coords_ckFueterW_pow t (q + 1)).differentiable
      (by simp) x), ih]
    have hc := (commute_ckPartial_ckFueterW t α x x).pow_right (q + 1)
    rw [mul_smul_comm, ← mul_assoc, ← pow_succ', hc.eq,
      show ((q + 1 + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 by push_cast; ring, add_smul, one_smul,
      add_comm]

/-- **`D W^q = 0`**: `D W^{q+1} = (q + 1)(−W^q u + u W^q)`, `u` commuting with `W`. -/
theorem ckPointDirac_ckFueterW_pow (t : Fin n → ℝ) (q : ℕ) (x : EuclideanPoint (n + 1)) :
    ckPointDirac (fun y => ckFueterW t y ^ q) x = 0 := by
  cases q with
  | zero => simp [ckPointDirac, ckPartial_const]
  | succ q =>
    have hU : Commute (ckFueterU t) (ckFueterW t x ^ q) := by
      have := commute_ckPartial_ckFueterW t 0 x x
      rw [ckPartial_zero_ckFueterW] at this
      exact (Commute.neg_left_iff.1 this).pow_right q
    have e1 : ∑ l : Fin n, ιₙ (standardBasisVector l) * (((q + 1 : ℕ) : ℝ) •
        (ckFueterW t x ^ q * (t l • (1 : EuclideanCliffordAlgebra n)))) =
        ((q + 1 : ℕ) : ℝ) • (ckFueterU t * ckFueterW t x ^ q) := by
      rw [ckFueterU, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_smul_comm, mul_one, smul_mul_assoc]
    simp only [ckPointDirac, ckPartial_ckFueterW_pow, ckPartial_zero_ckFueterW,
      ckPartial_succ_ckFueterW, e1, mul_neg, hU.eq]
    simp

/-- **`W^q D = 0`**. -/
theorem ckPointRightDirac_ckFueterW_pow (t : Fin n → ℝ) (q : ℕ) (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (fun y => ckFueterW t y ^ q) x = 0 := by
  cases q with
  | zero => simp [ckPointRightDirac, ckPartial_const]
  | succ q =>
    have e1 : ∑ l : Fin n, ((q + 1 : ℕ) : ℝ) •
        (ckFueterW t x ^ q * (t l • (1 : EuclideanCliffordAlgebra n))) *
          ιₙ (standardBasisVector l) =
        ((q + 1 : ℕ) : ℝ) • (ckFueterW t x ^ q * ckFueterU t) := by
      rw [ckFueterU, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [mul_smul_comm, mul_one, smul_mul_assoc]
    simp only [ckPointRightDirac, ckPartial_ckFueterW_pow, ckPartial_zero_ckFueterW,
      ckPartial_succ_ckFueterW, e1, mul_neg]
    simp

/-! ## The symmetrized products -/

theorem ckPointRightDirac_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x) (c : ℝ) :
    ckPointRightDirac (fun y => c • f y) x = c • ckPointRightDirac f x := by
  simp only [ckPointRightDirac, ckPartial_smul hf, smul_mul_assoc, smul_add, Finset.smul_sum]

theorem ckPointRightDirac_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (fun y => 𝔈 n (F i y)) x) :
    ckPointRightDirac (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, ckPointRightDirac (F i) x := by
  simp only [ckPointRightDirac, ckPartial_finset_sum s hF, Finset.sum_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

/-- **Fueter's symmetrized products** `∑_σ z_{s_{σ1}} ⋯ z_{s_{σq}}` over all `σ ∈ S_q`. -/
def ckFueterSym {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  ∑ σ : Equiv.Perm (Fin q), ckFueterProduct (s ∘ σ) x

/-- `∑_{i∈ε} z_{sᵢ} = W_t` with `t_l = #{i ∈ ε : sᵢ = l}`. -/
theorem sum_ckFueterZ_eq_ckFueterW {q : ℕ} (s : Fin q → Fin n) (ε : Finset (Fin q))
    (x : EuclideanPoint (n + 1)) :
    ∑ i ∈ ε, ckFueterZ (s i) x = ckFueterW (fun l => ((ε.filter fun i => s i = l).card : ℝ)) x := by
  classical
  simp only [ckFueterW]
  rw [← Finset.sum_fiberwise ε s (fun i => ckFueterZ (s i) x)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

/-- The symmetrized product as an alternating sum of powers of `W`s. -/
theorem ckFueterSym_eq {q : ℕ} (s : Fin q → Fin n) :
    ckFueterSym s = fun y => ∑ ε : Finset (Fin q), ((-1 : ℤ) ^ (q - ε.card) : ℝ) •
      ckFueterW (fun l => ((ε.filter fun i => s i = l).card : ℝ)) y ^ q := by
  classical
  funext y
  rw [ckFueterSym]
  have := sum_perm_ofFn_prod_eq (fun i => ckFueterZ (s i) y)
  simp only [ckFueterProduct, Function.comp_apply] at this ⊢
  rw [this]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [sum_ckFueterZ_eq_ckFueterW, ← Int.cast_pow, Int.cast_smul_eq_zsmul]

theorem contDiff_coords_ckFueterSym {q : ℕ} (s : Fin q → Fin n) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckFueterSym s y)) := by
  rw [ckFueterSym_eq]
  simp only [map_sum, map_smul]
  exact ContDiff.sum fun ε _ => (contDiff_coords_ckFueterW_pow _ q).const_smul _

/-- **Fueter's symmetrized products are left monogenic.** -/
theorem ckPointDirac_ckFueterSym {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    ckPointDirac (ckFueterSym s) x = 0 := by
  have hd : ∀ (c : ℝ) (t : Fin n → ℝ), DifferentiableAt ℝ
      (fun y => 𝔈 n (c • ckFueterW t y ^ q)) x := fun c t => by
    simp only [map_smul]
    exact ((contDiff_coords_ckFueterW_pow t q).const_smul c).differentiable (by simp) x
  rw [ckFueterSym_eq, ckPointDirac_finset_sum _ fun ε _ => hd _ _]
  refine Finset.sum_eq_zero fun ε _ => ?_
  rw [ckPointDirac_smul ((contDiff_coords_ckFueterW_pow _ q).differentiable (by simp) x),
    ckPointDirac_ckFueterW_pow, smul_zero]

/-- **Fueter's symmetrized products are right monogenic.** -/
theorem ckPointRightDirac_ckFueterSym {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (ckFueterSym s) x = 0 := by
  have hd : ∀ (c : ℝ) (t : Fin n → ℝ), DifferentiableAt ℝ
      (fun y => 𝔈 n (c • ckFueterW t y ^ q)) x := fun c t => by
    simp only [map_smul]
    exact ((contDiff_coords_ckFueterW_pow t q).const_smul c).differentiable (by simp) x
  rw [ckFueterSym_eq, ckPointRightDirac_finset_sum _ fun ε _ => hd _ _]
  refine Finset.sum_eq_zero fun ε _ => ?_
  rw [ckPointRightDirac_smul ((contDiff_coords_ckFueterW_pow _ q).differentiable (by simp) x),
    ckPointRightDirac_ckFueterW_pow, smul_zero]

/-! ## The polynomials `V_{l₁…l_q}` -/

/-- The distinguishable permutations `s ∘ σ` of `s`. -/
def ckDistPerms {q : ℕ} (s : Fin q → Fin n) : Finset (Fin q → Fin n) :=
  Finset.univ.image fun σ : Equiv.Perm (Fin q) => s ∘ σ

/-- **[DB78, §2.3]**: `V_{l₁…l_q} = (1/q!) ∑ z_{l₁} ⋯ z_{l_q}`, the sum over the distinguishable
permutations of `l₁, …, l_q`; `V = e₀` for `q = 0`. -/
def ckFueterV {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  (q.factorial : ℝ)⁻¹ • ∑ s' ∈ ckDistPerms s, ckFueterProduct s' x

theorem card_filter_comp_eq {q : ℕ} (s : Fin q → Fin n) (τ : Equiv.Perm (Fin q)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin q) => s ∘ σ = s ∘ τ).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin q) => s ∘ σ = s).card := by
  refine Finset.card_bij' (fun σ _ => σ * τ⁻¹) (fun σ _ => σ * τ) (fun σ hσ => ?_)
    (fun σ hσ => ?_) (fun σ _ => by simp) (fun σ _ => by simp)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (τ⁻¹ i)
    simpa [Equiv.Perm.mul_apply] using this
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    funext i
    have := congrFun hσ (τ i)
    simpa [Equiv.Perm.mul_apply] using this

/-- `∑_σ z_{s∘σ} = N ∑_{distinguishable} z`, `N` the order of the stabilizer of `s`. -/
theorem ckFueterSym_eq_card_smul {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    ckFueterSym s x = ((Finset.univ.filter fun σ : Equiv.Perm (Fin q) => s ∘ σ = s).card : ℝ) •
      ∑ s' ∈ ckDistPerms s, ckFueterProduct s' x := by
  classical
  rw [ckFueterSym, Finset.sum_comp (fun s' => ckFueterProduct s' x)
    (fun σ : Equiv.Perm (Fin q) => s ∘ ⇑σ), Finset.smul_sum]
  refine Finset.sum_congr rfl fun s' hs' => ?_
  obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hs'
  rw [card_filter_comp_eq, Nat.cast_smul_eq_nsmul]

theorem card_stabilizer_pos {q : ℕ} (s : Fin q → Fin n) :
    0 < (Finset.univ.filter fun σ : Equiv.Perm (Fin q) => s ∘ σ = s).card :=
  Finset.card_pos.2 ⟨1, by simp⟩

/-- `V` is a real multiple of the symmetrized product. -/
theorem ckFueterV_eq_smul {q : ℕ} (s : Fin q → Fin n) :
    ckFueterV s = fun x => ((q.factorial : ℝ) *
      (Finset.univ.filter fun σ : Equiv.Perm (Fin q) => s ∘ σ = s).card)⁻¹ • ckFueterSym s x := by
  funext x
  have hN : ((Finset.univ.filter fun σ : Equiv.Perm (Fin q) => s ∘ σ = s).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (card_stabilizer_pos s).ne'
  rw [ckFueterV, ckFueterSym_eq_card_smul, smul_smul, mul_inv, mul_assoc, inv_mul_cancel₀ hN,
    mul_one]

theorem contDiff_coords_ckFueterV {q : ℕ} (s : Fin q → Fin n) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckFueterV s y)) := by
  rw [ckFueterV_eq_smul]
  simp only [map_smul]
  exact (contDiff_coords_ckFueterSym s).const_smul _

/-- **`V_{l₁…l_q}` is left monogenic** [DB78, §2.3, proof of Proposition 2.4]. -/
theorem ckPointDirac_ckFueterV {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    ckPointDirac (ckFueterV s) x = 0 := by
  rw [ckFueterV_eq_smul, ckPointDirac_smul ((contDiff_coords_ckFueterSym s).differentiable
    (by simp) x), ckPointDirac_ckFueterSym, smul_zero]

/-- **`V_{l₁…l_q}` is right monogenic.** -/
theorem ckPointRightDirac_ckFueterV {q : ℕ} (s : Fin q → Fin n) (x : EuclideanPoint (n + 1)) :
    ckPointRightDirac (ckFueterV s) x = 0 := by
  rw [ckFueterV_eq_smul, ckPointRightDirac_smul ((contDiff_coords_ckFueterSym s).differentiable
    (by simp) x), ckPointRightDirac_ckFueterSym, smul_zero]

/-- `(h Dᵐ⁺¹)((x₀ᵐ/m!) h) = 0` for `h` smooth and right monogenic. -/
theorem ckPointRightDirac_iterate_ckAxisMonomial_smul_eq_zero (m : ℕ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ ∞ (fun y => 𝔈 n (h y))) (hD : ∀ y, ckPointRightDirac h y = 0) :
    ckPointRightDirac^[m + 1] (fun y => ckAxisMonomial m y • h y) = fun _ => 0 := by
  have hd : ∀ y, DifferentiableAt ℝ (fun y => 𝔈 n (h y)) y := fun y =>
    hh.differentiable (by simp) y
  have hD0 : ckPointRightDirac h = fun _ => 0 := funext hD
  induction m with
  | zero =>
    simp only [zero_add, Function.iterate_one, ckAxisMonomial_zero, one_smul]
    exact hD0
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have h1 : ckPointRightDirac (fun y => ckAxisMonomial (m + 1) y • h y) =
        fun y => ckAxisMonomial m y • h y := by
      funext y
      have := ckPointRightDirac_ckAxisMonomial_smul m 0 (hd y)
      simp only [sub_zero] at this
      rw [this, hD y, smul_zero, add_zero]
    rw [h1, ih]

/-- **[DB78, Proposition 2.4]**: `(x₀ʲ/j!) V_{l₁…l_q}` is left and right `(j+1)`-monogenic in
`ℝ^{m+1}`. -/
theorem ckFueterV_axis_monogenic (j : ℕ) {q : ℕ} (s : Fin q → Fin n) :
    (∀ x, (ckPointDirac^[j + 1] fun y => ckAxisMonomial j y • ckFueterV s y) x = 0) ∧
      ∀ x, (ckPointRightDirac^[j + 1] fun y => ckAxisMonomial j y • ckFueterV s y) x = 0 :=
  ⟨fun x => by rw [ckPointDirac_iterate_ckAxisMonomial_smul_eq_zero j
      (contDiff_coords_ckFueterV s) (ckPointDirac_ckFueterV s)]; rfl,
    fun x => by rw [ckPointRightDirac_iterate_ckAxisMonomial_smul_eq_zero j
      (contDiff_coords_ckFueterV s) (ckPointRightDirac_ckFueterV s)]⟩

/-! ## Sequences and combinations -/

/-- The number of occurrences of each letter in `s`. -/
def ckLetterCount {q : ℕ} (s : Fin q → Fin n) : Fin n → ℕ :=
  fun l => (Finset.univ.filter fun i => s i = l).card

theorem ckLetterCount_comp_perm {q : ℕ} (s : Fin q → Fin n) (σ : Equiv.Perm (Fin q)) :
    ckLetterCount (s ∘ σ) = ckLetterCount s := by
  funext l
  simp only [ckLetterCount, Finset.card_filter, Function.comp_apply]
  exact Equiv.sum_comp σ (fun i => if s i = l then 1 else 0)

theorem ckLetterCount_succ {q : ℕ} (s : Fin (q + 1) → Fin n) :
    ckLetterCount s = ckLetterCount (Fin.tail s) + Pi.single (s 0) 1 := by
  funext l
  simp only [ckLetterCount, Finset.card_filter, Fin.sum_univ_succ, Pi.add_apply, Pi.single_apply,
    Fin.tail]
  by_cases h : s 0 = l
  · subst h; simp [add_comm]; rfl
  · simp [h, Ne.symm h]; rfl

/-- **`∂_{s_q} ⋯ ∂_{s₁} G = G^{(α)}`**, `α` the letter count of `s`, for `G` smooth: the spatial
partials commute. -/
theorem ckPartialWord_succ_eq_ckSpatialDeriv {q : ℕ} (s : Fin q → Fin n)
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContDiff ℝ ∞ (fun y => 𝔈 n (G y))) :
    ckPartialWord (Fin.succ ∘ s) G = ckSpatialDeriv (ckLetterCount s) G := by
  induction q generalizing G with
  | zero =>
    have h0 : ckLetterCount s = 0 := funext fun l => by simp [ckLetterCount]
    rw [h0, ckSpatialDeriv_zero_index]
    rfl
  | succ q ih =>
    change ckPartialWord (Fin.succ ∘ Fin.tail s) (ckPartial (s 0).succ G) = _
    rw [ih (Fin.tail s) (contDiff_coords_ckPartial hG _), ckLetterCount_succ]
    funext x
    unfold ckSpatialDeriv
    rw [foldr_ckPartial_ckPartial_eqOn isOpen_univ _ _ hG.contDiffOn _ (mem_univ x),
      ← foldr_ckPartial_single isOpen_univ _ (s 0) hG.contDiffOn _ (List.nodup_finRange n)
        (List.mem_finRange _) (mem_univ x)]

@[deprecated (since := "2026-11-18")]
alias ckIterPartial_succ_eq_ckSpatialDeriv := ckPartialWord_succ_eq_ckSpatialDeriv

theorem ckPartialWord_succ_comp_perm {q : ℕ} (s : Fin q → Fin n) (σ : Equiv.Perm (Fin q))
    {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ContDiff ℝ ∞ (fun y => 𝔈 n (G y))) :
    ckPartialWord (Fin.succ ∘ (s ∘ σ)) G = ckPartialWord (Fin.succ ∘ s) G := by
  rw [ckPartialWord_succ_eq_ckSpatialDeriv _ hG, ckPartialWord_succ_eq_ckSpatialDeriv _ hG,
    ckLetterCount_comp_perm]

@[deprecated (since := "2026-11-18")]
alias ckIterPartial_succ_comp_perm := ckPartialWord_succ_comp_perm

/-- **Every sequence is a distinguishable permutation of exactly one combination**: a sum over
`{1,…,m}^q` regroups into a sum over the nondecreasing sequences `c` of the sums over the
distinguishable permutations of `c`. -/
theorem sum_eq_sum_monotone_sum_ckDistPerms {q : ℕ} {M : Type*} [AddCommMonoid M]
    (g : (Fin q → Fin n) → M) :
    ∑ s, g s = ∑ c ∈ Finset.univ.filter (fun c : Fin q → Fin n => Monotone c),
      ∑ s ∈ ckDistPerms c, g s := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.filter fun c : Fin q → Fin n => Monotone c)
    (g := fun s => s ∘ ⇑(Tuple.sort s)) (fun s _ => by simp [Tuple.monotone_sort])]
  refine Finset.sum_congr rfl fun c hc => Finset.sum_congr ?_ fun _ _ => rfl
  have hcm : Monotone c := (Finset.mem_filter.1 hc).2
  have hc' : c ∘ ⇑(Tuple.sort c) = c := by
    rw [(Tuple.sort_eq_refl_iff_monotone).2 hcm]; rfl
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ckDistPerms, Finset.mem_image]
  constructor
  · intro hs
    refine ⟨(Tuple.sort s)⁻¹, funext fun i => ?_⟩
    rw [← hs]
    simp
  · rintro ⟨σ, -, rfl⟩
    rw [Tuple.comp_perm_comp_sort_eq_comp_sort, hc']

/-- **[DB78, Proposition 2.3, Corollary 1] with `V`**: a smooth `Q`, homogeneous of degree `d`, with
`DᵏQ = 0`, `k ≤ d + 1`, is `Q(x) = ∑_{j<k} ∑_{(l₁,…,l_{d−j})} (x₀ʲ/j!) V_{l₁…l_{d−j}}(x)
∂^{d−j}DʲQ/∂x_{l₁}⋯∂x_{l_{d−j}}`, the second sum over the combinations, repetitions allowed. -/
theorem eq_sum_ckFueterV_ckPointDirac_iterate {d k : ℕ} (hk : k ≤ d + 1)
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q)
    (hD : ∀ x, (ckPointDirac^[k] Q) x = 0) (x : EuclideanPoint (n + 1)) :
    Q x = ∑ j ∈ Finset.range k,
      ∑ c ∈ Finset.univ.filter (fun c : Fin (d - j) → Fin n => Monotone c),
        ckAxisMonomial j x •
          (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[j] Q) x) := by
  rw [eq_sum_ckFueterProduct_ckPointDirac_iterate hk hQ hh hD x]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hG := contDiff_coords_ckPointDirac_iterate hQ j
  rw [sum_eq_sum_monotone_sum_ckDistPerms]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hs : ∀ s ∈ ckDistPerms c, ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[j] Q) x =
      ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[j] Q) x := fun s hs => by
    obtain ⟨σ, -, rfl⟩ := Finset.mem_image.1 hs
    rw [ckPartialWord_succ_comp_perm c σ hG]
  rw [Finset.sum_congr rfl fun s hs' => by rw [hs s hs'], ckFueterV, smul_mul_assoc, smul_smul,
    Finset.sum_mul, Finset.smul_sum]

/-- `V = e₀` for the empty sequence. -/
theorem ckFueterV_zero (s : Fin 0 → Fin n) (x : EuclideanPoint (n + 1)) : ckFueterV s x = 1 := by
  have h : ckDistPerms s = {s} := by
    ext s'
    simp only [ckDistPerms, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  simp [ckFueterV, h, ckFueterProduct]

/-- **[DB78, Proposition 2.3]** with `V`: every smooth `Q` homogeneous of degree `p`. -/
theorem eq_sum_ckFueterV_of_ckHomogeneous {p : ℕ}
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous p Q) (x : EuclideanPoint (n + 1)) :
    Q x = ∑ j ∈ Finset.range (p + 1),
      ∑ c ∈ Finset.univ.filter (fun c : Fin (p - j) → Fin n => Monotone c),
        ckAxisMonomial j x •
          (ckFueterV c x * ckPartialWord (Fin.succ ∘ c) (ckPointDirac^[j] Q) x) :=
  eq_sum_ckFueterV_ckPointDirac_iterate le_rfl hQ hh
    (ckPointDirac_iterate_succ_eq_zero_of_ckHomogeneous hQ hh) x

end CliffordAnalysis
