/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.QuaternionTaylor
public import ClassicalAnalysis.Algebra.PermutationPolarization

/-!
# Fueter's polynomials are monogenic

Fueter's polynomial `P_{l₁…lₙ} = (1/n!) ∑_{σ} z_{l_{σ1}} ⋯ z_{l_{σn}}`, `z_l = x_l − x₀e_l`, is left
monogenic (`quaternionDirac_fueterSym`), the fact [Bra76a, §6] takes from Fueter.

## The argument

For `t ∈ ℝ³`, `W = ∑ t_l z_l = r(x) − x₀u` with `r` real and `u = ∑ t_l e_l`, so the constant
partials `∂_αW` commute with `W`: `∂_α Wⁿ = n W^{n−1} ∂_αW`, and `DWⁿ = n(−u + ∑ e_l t_l) W^{n−1} = 0`
(`quaternionDirac_quaternionW_pow`). The symmetrized product is an alternating sum of such powers
(`sum_perm_ofFn_prod_eq`, `ClassicalAnalysis/Algebra/PermutationPolarization.lean`), each `∑_{i∈ε} z_{lᵢ}` being a
`W`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset
open scoped ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

local notation "ℍ" => Quaternion ℝ

/-- `u = ∑ t_l e_l`. -/
def quaternionU (t : Fin 3 → ℝ) : ℍ := ∑ l, t l • quaternionImagUnit l

/-- `W = ∑ t_l z_l`. -/
def quaternionW (t : Fin 3 → ℝ) (x : EuclideanPoint 4) : ℍ := ∑ l, t l • quaternionZ l x

/-- `W` as a continuous linear map. -/
def quaternionWCLM (t : Fin 3 → ℝ) : EuclideanPoint 4 →L[ℝ] ℍ :=
  ∑ l, t l • ((Algebra.linearMap ℝ ℍ).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) l.succ) -
    (ContinuousLinearMap.mul ℝ ℍ |>.flip (quaternionImagUnit l)).comp
      ((Algebra.linearMap ℝ ℍ).toContinuousLinearMap.comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0)))

theorem quaternionWCLM_apply (t : Fin 3 → ℝ) (x : EuclideanPoint 4) :
    quaternionWCLM t x = quaternionW t x := by
  simp [quaternionWCLM, quaternionW, quaternionZ]

/-- `W = r − x₀u` with `r` real. -/
theorem quaternionW_eq (t : Fin 3 → ℝ) (x : EuclideanPoint 4) :
    quaternionW t x = ((∑ l, t l * x l.succ : ℝ) : ℍ) - (x 0 : ℍ) * quaternionU t := by
  ext <;> simp [quaternionW, quaternionZ, quaternionU, quaternionImagUnit, Fin.sum_univ_three] <;>
    ring

/-- The partials of `W` are the constants `∂₀W = −u`, `∂_{l+1}W = t_l`. -/
theorem quaternionPartial_quaternionW (t : Fin 3 → ℝ) (α : Fin 4) (x : EuclideanPoint 4) :
    quaternionPartial α (quaternionW t) x = quaternionWCLM t (standardBasisVector α) := by
  have h : quaternionW t = quaternionWCLM t := funext fun y => (quaternionWCLM_apply t y).symm
  simp only [quaternionPartial, h, ContinuousLinearMap.fderiv]

theorem quaternionWCLM_standardBasisVector_zero (t : Fin 3 → ℝ) :
    quaternionWCLM t (standardBasisVector 0) = -quaternionU t := by
  rw [quaternionWCLM_apply, quaternionW_eq, quaternionU]
  simp [standardBasisVector, Fin.succ_ne_zero]

theorem quaternionWCLM_standardBasisVector_succ (t : Fin 3 → ℝ) (l : Fin 3) :
    quaternionWCLM t (standardBasisVector l.succ) = (t l : ℍ) := by
  rw [quaternionWCLM_apply, quaternionW_eq]
  simp [standardBasisVector, Pi.single_apply, (Fin.succ_ne_zero l).symm, Fin.succ_inj]

/-- The partials of `W` commute with `W`. -/
theorem commute_quaternionWCLM (t : Fin 3 → ℝ) (α : Fin 4) (x : EuclideanPoint 4) :
    Commute (quaternionWCLM t (standardBasisVector α)) (quaternionW t x) := by
  rw [quaternionW_eq]
  refine Fin.cases ?_ (fun l => ?_) α
  · rw [quaternionWCLM_standardBasisVector_zero]
    refine (Commute.sub_right ((Quaternion.coe_commute _ _).symm) ?_).neg_left
    exact ((Quaternion.coe_commute _ _).symm).mul_right (Commute.refl _)
  · rw [quaternionWCLM_standardBasisVector_succ]
    exact Quaternion.coe_commute _ _

/-- **`∂_α Wⁿ = n W^{n−1} ∂_αW`**. -/
theorem quaternionPartial_quaternionW_pow (t : Fin 3 → ℝ) (α : Fin 4) (n : ℕ)
    (x : EuclideanPoint 4) :
    quaternionPartial α (fun y => quaternionW t y ^ (n + 1)) x =
      ((n + 1 : ℕ) : ℝ) • (quaternionW t x ^ n * quaternionWCLM t (standardBasisVector α)) := by
  have hW : ∀ y, HasFDerivAt (quaternionW t) (quaternionWCLM t) y := fun y => by
    have h : quaternionW t = quaternionWCLM t := funext fun y => (quaternionWCLM_apply t y).symm
    rw [h]; exact (quaternionWCLM t).hasFDerivAt
  induction n with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_mul, Nat.cast_one, one_smul]
    exact quaternionPartial_quaternionW t α x
  | succ n ih =>
    have hdiff : DifferentiableAt ℝ (fun y => quaternionW t y ^ (n + 1)) x :=
      ((hW x).differentiableAt).pow _
    have hm : HasFDerivAt (fun y => quaternionW t y * quaternionW t y ^ (n + 1))
        (quaternionW t x • fderiv ℝ (fun y => quaternionW t y ^ (n + 1)) x +
          (quaternionWCLM t).smulRight (quaternionW t x ^ (n + 1))) x :=
      (hW x).mul' hdiff.hasFDerivAt
    have hmul := hm.fderiv
    have hfun : (fun y => quaternionW t y ^ (n + 1 + 1)) =
        fun y => quaternionW t y * quaternionW t y ^ (n + 1) := funext fun y => pow_succ' _ _
    simp only [quaternionPartial] at ih ⊢
    rw [hfun, hmul]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    rw [ih]
    have hc := (commute_quaternionWCLM t α x).pow_right (n + 1)
    rw [hc.eq, mul_smul_comm, ← mul_assoc, ← pow_succ',
      show ((n + 1 + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 by push_cast; ring, add_smul, one_smul]

/-- **`DWⁿ = 0`**. -/
theorem quaternionDirac_quaternionW_pow (t : Fin 3 → ℝ) (n : ℕ) (x : EuclideanPoint 4) :
    quaternionDirac (fun y => quaternionW t y ^ n) x = 0 := by
  cases n with
  | zero => simp [quaternionDirac, quaternionPartial]
  | succ n =>
    simp only [quaternionDirac, quaternionPartial_quaternionW_pow]
    have hc : ∀ α, quaternionW t x ^ n * quaternionWCLM t (standardBasisVector α) =
        quaternionWCLM t (standardBasisVector α) * quaternionW t x ^ n := fun α =>
      ((commute_quaternionWCLM t α x).pow_right n).eq.symm
    simp only [hc, mul_smul_comm, ← mul_assoc, ← smul_add, ← add_mul]
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl, quaternionWCLM_standardBasisVector_zero,
      quaternionWCLM_standardBasisVector_succ, quaternionWCLM_standardBasisVector_succ,
      quaternionWCLM_standardBasisVector_succ]
    have key : -quaternionU t + (⟨0, 1, 0, 0⟩ : ℍ) * (t 0 : ℍ) + (⟨0, 0, 1, 0⟩ : ℍ) * (t 1 : ℍ) +
        (⟨0, 0, 0, 1⟩ : ℍ) * (t 2 : ℍ) = 0 := by
      ext <;> simp [quaternionU, quaternionImagUnit, Fin.sum_univ_three]
    rw [key, zero_mul, smul_zero]

/-- `W` is smooth. -/
theorem contDiff_quaternionW_pow (t : Fin 3 → ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (fun y => quaternionW t y ^ n) := by
  have h : quaternionW t = quaternionWCLM t := funext fun y => (quaternionWCLM_apply t y).symm
  rw [h]
  exact (quaternionWCLM t).contDiff.pow n

/-- **Fueter's symmetrized products** `∑_σ z_{l_{σ1}} ⋯ z_{l_{σn}}` (`n!` times Fueter's
`P_{l₁…lₙ}`). -/
def fueterSym {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4) : ℍ :=
  ∑ σ : Equiv.Perm (Fin n), fueterProduct (s ∘ σ) x

/-- `∑_{i∈ε} z_{lᵢ} = W_t` with `t_l = #{i ∈ ε : lᵢ = l}`. -/
theorem sum_quaternionZ_eq_quaternionW {n : ℕ} (s : Fin n → Fin 3) (ε : Finset (Fin n))
    (x : EuclideanPoint 4) :
    ∑ i ∈ ε, quaternionZ (s i) x =
      quaternionW (fun l => ((ε.filter fun i => s i = l).card : ℝ)) x := by
  simp only [quaternionW]
  rw [← Finset.sum_fiberwise ε s (fun i => quaternionZ (s i) x)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2], Finset.sum_const,
    Nat.cast_smul_eq_nsmul]

/-- **Fueter's polynomials are left monogenic.** -/
theorem quaternionDirac_fueterSym {n : ℕ} (s : Fin n → Fin 3) (x : EuclideanPoint 4) :
    quaternionDirac (fueterSym s) x = 0 := by
  have hpol : fueterSym s = fun y => ∑ ε : Finset (Fin n), ((-1 : ℤ) ^ (n - ε.card) : ℝ) •
      quaternionW (fun l => ((ε.filter fun i => s i = l).card : ℝ)) y ^ n := by
    funext y
    rw [fueterSym]
    have := sum_perm_ofFn_prod_eq (fun i => quaternionZ (s i) y)
    simp only [fueterProduct, Function.comp_apply] at this ⊢
    rw [this]
    refine Finset.sum_congr rfl fun ε _ => ?_
    rw [sum_quaternionZ_eq_quaternionW, ← Int.cast_pow, Int.cast_smul_eq_zsmul]
  rw [hpol, quaternionDirac_finset_sum_apply fun ε _ =>
    (((contDiff_quaternionW_pow _ n).const_smul _).differentiable (by simp)) x]
  refine Finset.sum_eq_zero fun ε _ => ?_
  rw [quaternionDirac_const_smul _ (((contDiff_quaternionW_pow _ n).differentiable (by simp)) x),
    quaternionDirac_quaternionW_pow, smul_zero]

theorem contDiff_quaternionZ (l : Fin 3) : ContDiff ℝ ∞ (quaternionZ l) := by
  have h : quaternionZ l = quaternionWCLM (Pi.single l 1) := funext fun x => by
    rw [quaternionWCLM_apply, quaternionW]
    simp [Pi.single_apply]
  rw [h]
  exact (quaternionWCLM _).contDiff

theorem contDiff_fueterProduct : ∀ {n : ℕ} (s : Fin n → Fin 3), ContDiff ℝ ∞ (fueterProduct s)
  | 0, s => by
    have : fueterProduct s = fun _ => 1 := funext fun x => by simp [fueterProduct]
    rw [this]; exact contDiff_const
  | n + 1, s => by
    have : fueterProduct s = fun x => quaternionZ (s 0) x * fueterProduct (Fin.tail s) x :=
      funext fun x => by rw [← fueterProduct_cons, Fin.cons_self_tail]
    rw [this]
    exact (contDiff_quaternionZ _).mul (contDiff_fueterProduct _)

theorem contDiff_fueterSym {n : ℕ} (s : Fin n → Fin 3) : ContDiff ℝ ∞ (fueterSym s) :=
  ContDiff.sum fun _ _ => contDiff_fueterProduct _

/-! ## Series of basic polynomials -/

/-- `D(F c) = (DF) c`. -/
theorem quaternionDirac_mul_const {F : EuclideanPoint 4 → ℍ} {y : EuclideanPoint 4}
    (hF : DifferentiableAt ℝ F y) (c : ℍ) :
    quaternionDirac (fun x => F x * c) y = quaternionDirac F y * c := by
  have h : fderiv ℝ (fun x => F x * c) y = ((ContinuousLinearMap.mul ℝ ℍ).flip c).comp (fderiv ℝ F y) :=
    (((ContinuousLinearMap.mul ℝ ℍ).flip c).hasFDerivAt.comp y hF.hasFDerivAt).fderiv
  simp only [quaternionDirac, quaternionPartial, h]
  simp [add_mul, mul_assoc]

/-- `Dʲ` commutes with translations. -/
theorem quaternionDirac_iterate_comp_sub (a : EuclideanPoint 4) (F : EuclideanPoint 4 → ℍ) (j : ℕ) :
    (quaternionDirac^[j] fun x => F (x - a)) = fun x => (quaternionDirac^[j] F) (x - a) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    simp only [quaternionDirac, quaternionPartial, fderiv_comp_sub]

/-- The basic polynomial `(x₀ᵐ/m!) n!P_s(x) c` is left-`(m+1)`-monogenic, so left-`(k)`-monogenic
for `m < k`. -/
theorem quaternionDirac_iterate_basic_eq_zero {m k : ℕ} (hmk : m < k) {d : ℕ} (s : Fin d → Fin 3)
    (c : ℍ) (a : EuclideanPoint 4) :
    (quaternionDirac^[k] fun x => axisPower m (x 0 - a 0) • (fueterSym s (x - a) * c)) = 0 := by
  set G : EuclideanPoint 4 → ℍ := fun y => (y 0 ^ m / m.factorial) • (fueterSym s y * c)
  have hG : (fun x => axisPower m (x 0 - a 0) • (fueterSym s (x - a) * c)) = fun x => G (x - a) :=
    rfl
  have hP : ContDiff ℝ ∞ fun y => fueterSym s y * c := (contDiff_fueterSym s).mul contDiff_const
  have hPD : ∀ y, quaternionDirac (fun y => fueterSym s y * c) y = 0 := fun y => by
    rw [quaternionDirac_mul_const (((contDiff_fueterSym s).differentiable (by simp)) y),
      quaternionDirac_fueterSym, zero_mul]
  have hz := quaternionDirac_iterate_smul_eq_zero m hP hPD
  obtain ⟨r, hr⟩ : ∃ r, k = r + (m + 1) := ⟨k - (m + 1), by omega⟩
  rw [hG, quaternionDirac_iterate_comp_sub, hr, Function.iterate_add_apply]
  change (fun x => (quaternionDirac^[r] (quaternionDirac^[m + 1] G)) (x - a)) = 0
  rw [hz]
  funext x
  rw [show (0 : EuclideanPoint 4 → ℍ) = fun _ => 0 from rfl, quaternionDirac_iterate_zero]

/-- **[Bra76a, Theorem 9.2, p. 24]**: if near each point `a` of an open `Ω` the function `f` is
the uniform limit of the partial sums of a series `∑ₙ ∑_{m<k} ∑_s (x₀ − a₀)ᵐ/m! n!P_s(x − a) cₙₘₛ`
of basic polynomials, then `f` is left-`(k)`-monogenic in `Ω`. -/
theorem quaternionDirac_iterate_eqOn_zero_of_basic_series {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {Ω : Set (EuclideanPoint 4)}
    (h : ∀ a ∈ Ω, ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ V ⊆ Ω ∧
      ∃ c : (n : ℕ) → (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ,
        TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range k,
          ∑ s : Fin (n - m) → Fin 3, axisPower m (x 0 - a 0) • (fueterSym s (x - a) * c n m s))
          f atTop V) :
    ContDiffOn ℝ ∞ f Ω ∧ EqOn (quaternionDirac^[k] f) 0 Ω := by
  -- the partial sums are left-`(k)`-monogenic
  have hS : ∀ (a : EuclideanPoint 4) (c : (n : ℕ) → (m : ℕ) → (Fin (n - m) → Fin 3) → ℍ) (N : ℕ),
      ContDiff ℝ ∞ (fun x => ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range k,
        ∑ s : Fin (n - m) → Fin 3, axisPower m (x 0 - a 0) • (fueterSym s (x - a) * c n m s)) ∧
      ∀ x, (quaternionDirac^[k] fun x => ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range k,
        ∑ s : Fin (n - m) → Fin 3, axisPower m (x 0 - a 0) • (fueterSym s (x - a) * c n m s)) x = 0 := by
    intro a c N
    have hterm : ∀ n m (s : Fin (n - m) → Fin 3), ContDiff ℝ ∞
        (fun x => axisPower m (x 0 - a 0) • (fueterSym s (x - a) * c n m s)) := fun n m s => by
      unfold axisPower
      exact (((by fun_prop : ContDiff ℝ ∞ fun x : EuclideanPoint 4 => x 0 - a 0).pow m).div_const
        _).smul (((contDiff_fueterSym s).comp (contDiff_id.sub contDiff_const)).mul contDiff_const)
    refine ⟨ContDiff.sum fun n _ => ContDiff.sum fun m _ => ContDiff.sum fun s _ => hterm n m s,
      fun x => ?_⟩
    rw [quaternionDirac_iterate_finset_sum isOpen_univ (fun n _ => (ContDiff.sum fun m _ =>
      ContDiff.sum fun s _ => hterm n m s).contDiffOn) k (mem_univ x)]
    refine Finset.sum_eq_zero fun n _ => ?_
    rw [quaternionDirac_iterate_finset_sum isOpen_univ (fun m _ => (ContDiff.sum fun s _ =>
      hterm n m s).contDiffOn) k (mem_univ x)]
    refine Finset.sum_eq_zero fun m hm => ?_
    rw [quaternionDirac_iterate_finset_sum isOpen_univ (fun s _ => (hterm n m s).contDiffOn) k
      (mem_univ x)]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [quaternionDirac_iterate_basic_eq_zero (Finset.mem_range.1 hm)]
    rfl
  -- locally, Weierstrass
  have hloc : ∀ a ∈ Ω, ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ V ⊆ Ω ∧
      ContDiffOn ℝ ∞ f V ∧ EqOn (quaternionDirac^[k] f) 0 V := by
    intro a ha
    obtain ⟨V, hV, haV, hVΩ, c, hc⟩ := h a ha
    have hW := quaternionDirac_iterate_eqOn_zero_of_tendstoLocallyUniformlyOn hV
      (Eventually.of_forall fun N => ⟨((hS a c N).1.of_le (by exact_mod_cast le_top)).contDiffOn,
        fun x _ => (hS a c N).2 x⟩) hc.tendstoLocallyUniformlyOn
    exact ⟨V, hV, haV, hVΩ, hW⟩
  refine ⟨contDiffOn_of_locally_contDiffOn fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨V, hV, haV, -, h1, -⟩ := hloc a ha
    exact ⟨V, hV, haV, h1.mono inter_subset_right⟩
  · obtain ⟨V, -, haV, -, -, h2⟩ := hloc a ha
    exact h2 haV

end CliffordAnalysis
