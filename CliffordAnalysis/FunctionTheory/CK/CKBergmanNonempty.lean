/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBergmanMinimal

/-!
# The sets `G_i^{(k+1)}(Ω)` of [DB78, §3.3.2]

For `t ∈ Ω` and an enumeration `i ↦ αᵢ` of the multi-indices, `G_i^{(k+1)}(Ω)` is the set of
`f ∈ ML²_{k+1}(Ω; A)` with `(Dᵏf)^{(αⱼ)}(t) = e₀δᵢⱼ`, `j ≤ i` (`ckBergmanG`). For `Ω` bounded it is
nonempty (Definition 3.1, Remark, `ckBergmanG_nonempty`), and it is convex
(`convex_ckBergmanG`) and closed (`mem_ckBergmanG_of_tendsto`), with an element of minimal norm,
unique on `Ω` (Lemma 3.1, `exists_ckBergmanG_minimal`).

## The argument

Nonempty: the spatial monomial `P = (x − t)^β/β!` (`ckSpatialMono`) has `∂^αP(t) = δ_{αβ}`
(`ckSpatialDeriv_ckSpatialMono_self`) and is a spatial polynomial of degree `|β|`
(`IsCKSpatialPoly`), killed by `D^{|β|+1}`; its CK extension `M = ∑_{j ≤ |β|} ((t₀ − x₀)ʲ/j!) DʲP`
(`ckSpatialExtension`) is left monogenic, the sum telescoping, and agrees with `P` on `x₀ = t₀`,
so has its spatial derivatives at `t`; then `g = ((x₀ − t₀)ᵏ/k!) M` has `Dᵏg = M`, and every `Dʲg`
is continuous on `ℝ^{m+1}`, so square-integrable on the bounded `Ω`. [DB78] takes for `M` the
Fueter polynomial `V_{αᵢ}(x − t)`, which the library has for `ℍ` only.

Closed: `‖·‖_{k+1}`-convergence is locally uniform (Theorem 3.2, Corollary 1), so `DᵏFⱼ → Dᵏf`
locally uniformly (Theorem 3.1), and so do the spatial derivatives of these monogenic functions,
`∂ᵢ` being a fixed linear image of the derivative of the polyharmonic `Φ f`
(`tendstoLocallyUniformlyOn_ckPartial`). The element of minimal norm is the projection of `0` onto
the closed convex nonempty image of `G_i^{(k+1)}(Ω)` in `CKBergmanSpace`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff
open ClassicalAnalysis

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv

variable {n : ℕ}

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## Spatial monomials -/

/-- `∂ⱼ` of a real function, embedded in `A`. -/
theorem ckPartial_algebraMap {p : EuclideanPoint (n + 1) → ℝ} {x : EuclideanPoint (n + 1)}
    (hp : DifferentiableAt ℝ p x) (j : Fin (n + 1)) :
    ckPartial j (fun y => algebraMap ℝ (EuclideanCliffordAlgebra n) (p y)) x =
      algebraMap ℝ _ (fderiv ℝ p x (standardBasisVector j)) := by
  have e : (fun y => 𝔈 n (algebraMap ℝ (EuclideanCliffordAlgebra n) (p y))) =
      fun y => p y • 𝔈 n 1 := funext fun y => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul]
  apply (𝔈 n).injective
  rw [coords_ckPartial, e, fderiv_smul_const hp, ContinuousLinearMap.smulRight_apply,
    Algebra.algebraMap_eq_smul_one, map_smul]

/-- **`(x − t)^β / β!`** in the spatial coordinates `x₁, …, x_n`. -/
def ckSpatialMonomial (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) (x : EuclideanPoint (n + 1)) :
    ℝ :=
  ∏ l : Fin n, (x l.succ - t l.succ) ^ β l * ((β l).factorial : ℝ)⁻¹

theorem fderiv_ckSpatialMonomial_apply (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ)
    (x : EuclideanPoint (n + 1)) (v : EuclideanPoint (n + 1)) :
    fderiv ℝ (ckSpatialMonomial t β) x v = ∑ l : Fin n,
      (∏ l' ∈ Finset.univ.erase l, (x l'.succ - t l'.succ) ^ β l' * ((β l').factorial : ℝ)⁻¹) *
        (((β l).factorial : ℝ)⁻¹ * (β l * (x l.succ - t l.succ) ^ (β l - 1) * v l.succ)) := by
  classical
  have hfac : ∀ l : Fin n, HasFDerivAt
      (fun y : EuclideanPoint (n + 1) => (y l.succ - t l.succ) ^ β l * ((β l).factorial : ℝ)⁻¹)
      (((β l).factorial : ℝ)⁻¹ • (β l • (x l.succ - t l.succ) ^ (β l - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) l.succ) x :=
    fun l => (((hasFDerivAt_apply l.succ x).sub_const _).pow (β l)).mul_const _
  have h := HasFDerivAt.finsetProd (u := Finset.univ) fun l _ => hfac l
  have e : (fun y => ∏ l ∈ Finset.univ, (y l.succ - t l.succ) ^ β l *
      ((β l).factorial : ℝ)⁻¹) = ckSpatialMonomial t β := rfl
  rw [← e, h.fderiv]
  simp [nsmul_eq_mul]

theorem fderiv_ckSpatialMonomial_zero (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ)
    (x : EuclideanPoint (n + 1)) :
    fderiv ℝ (ckSpatialMonomial t β) x (standardBasisVector 0) = 0 := by
  rw [fderiv_ckSpatialMonomial_apply]
  simp [standardBasisVector, Fin.succ_ne_zero]

theorem fderiv_ckSpatialMonomial_succ (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ)
    (x : EuclideanPoint (n + 1)) (m : Fin n) :
    fderiv ℝ (ckSpatialMonomial t β) x (standardBasisVector m.succ) =
      if β m = 0 then 0 else ckSpatialMonomial t (Function.update β m (β m - 1)) x := by
  classical
  rw [fderiv_ckSpatialMonomial_apply]
  simp only [standardBasisVector, Pi.single_apply, Fin.succ_inj, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hm
  · simp [hm]
  · obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have hp : ∏ l ∈ Finset.univ.erase m, (x l.succ - t l.succ) ^ Function.update β m (β m - 1) l *
        ((Function.update β m (β m - 1) l).factorial : ℝ)⁻¹ =
        ∏ l ∈ Finset.univ.erase m, (x l.succ - t l.succ) ^ β l * ((β l).factorial : ℝ)⁻¹ :=
      Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    unfold ckSpatialMonomial
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), hp, Function.update_self, hb,
      Nat.succ_sub_one, Nat.factorial_succ]
    push_cast
    field_simp

theorem contDiff_ckSpatialMonomial (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) :
    ContDiff ℝ ∞ (ckSpatialMonomial t β) :=
  contDiff_prod fun l _ =>
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
      l.succ).contDiff.sub contDiff_const).pow _).mul contDiff_const

/-- `(x − t)^β / β!` at `x = t` is `δ_{β0}`. -/
theorem ckSpatialMonomial_self (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) :
    ckSpatialMonomial t β t = if β = 0 then 1 else 0 := by
  unfold ckSpatialMonomial
  split_ifs with hβ
  · simp [hβ]
  · obtain ⟨l, hl⟩ : ∃ l, β l ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hβ (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [zero_pow hl])

/-- **The spatial monomial in `A`**, `x ↦ (x − t)^β / β!`. -/
def ckSpatialMono (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  fun x => algebraMap ℝ (EuclideanCliffordAlgebra n) (ckSpatialMonomial t β x)

theorem contDiff_ckSpatialMono (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckSpatialMono t β y)) := by
  have e : (fun y => 𝔈 n (ckSpatialMono t β y)) = fun y => ckSpatialMonomial t β y • 𝔈 n 1 :=
    funext fun y => by rw [ckSpatialMono, Algebra.algebraMap_eq_smul_one, map_smul]
  rw [e]
  exact (contDiff_ckSpatialMonomial t β).smul contDiff_const

theorem ckPartial_zero_ckSpatialMono (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) :
    ckPartial 0 (ckSpatialMono t β) = fun _ => 0 := by
  funext x
  unfold ckSpatialMono
  rw [ckPartial_algebraMap ((contDiff_ckSpatialMonomial t β).differentiable
    (by simp) x), fderiv_ckSpatialMonomial_zero, map_zero]

theorem ckPartial_succ_ckSpatialMono (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) (m : Fin n) :
    ckPartial m.succ (ckSpatialMono t β) =
      if β m = 0 then fun _ => 0 else ckSpatialMono t (Function.update β m (β m - 1)) := by
  funext x
  unfold ckSpatialMono
  rw [ckPartial_algebraMap ((contDiff_ckSpatialMonomial t β).differentiable
    (by simp) x), fderiv_ckSpatialMonomial_succ]
  split_ifs <;> simp

theorem ckPartial_const (j : Fin (n + 1)) (c : EuclideanCliffordAlgebra n) :
    ckPartial j (fun _ : EuclideanPoint (n + 1) => c) = fun _ => 0 := by
  funext x; simp [ckPartial]

theorem ckPartial_iterate_zero (j : Fin (n + 1)) (m : ℕ) :
    (ckPartial j)^[m] (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, ckPartial_const]

theorem ckPartial_iterate_ckSpatialMono (t : EuclideanPoint (n + 1)) (β : Fin n → ℕ) (m : Fin n) :
    ∀ a : ℕ, (ckPartial m.succ)^[a] (ckSpatialMono t β) =
      if a ≤ β m then ckSpatialMono t (Function.update β m (β m - a)) else fun _ => 0
  | 0 => by simp
  | a + 1 => by
    rw [Function.iterate_succ_apply', ckPartial_iterate_ckSpatialMono t β m a]
    by_cases ha : a + 1 ≤ β m
    · rw [ite_eq_left (by omega), ite_eq_left ha, ckPartial_succ_ckSpatialMono,
        Function.update_self,
        ite_eq_right (by omega), Function.update_idem, Nat.sub_sub]
    · rw [ite_eq_right ha]
      split_ifs with h1
      · rw [ckPartial_succ_ckSpatialMono, Function.update_self, ite_eq_left (by omega)]
      · exact ckPartial_const _ _

/-- **`∂^α ((x − t)^β / β!)`**, along a list of distinct spatial directions. -/
theorem foldr_ckSpatialMono (t : EuclideanPoint (n + 1)) (α β : Fin n → ℕ) :
    ∀ L : List (Fin n), L.Nodup →
      L.foldr (fun i g => (ckPartial i.succ)^[α i] g) (ckSpatialMono t β) =
        if ∀ l ∈ L, α l ≤ β l then ckSpatialMono t (fun l => if l ∈ L then β l - α l else β l)
        else fun _ => 0
  | [], _ => by simp
  | i :: L, hnd => by
    classical
    have hiL := (List.nodup_cons.1 hnd).1
    rw [List.foldr_cons, foldr_ckSpatialMono t α β L (List.nodup_cons.1 hnd).2]
    by_cases hL : ∀ l ∈ L, α l ≤ β l
    · rw [ite_eq_left hL, ckPartial_iterate_ckSpatialMono]
      simp only [ite_eq_right hiL]
      by_cases hi : α i ≤ β i
      · rw [ite_eq_left hi, ite_eq_left (fun l hl => by
          rcases List.mem_cons.1 hl with rfl | hl
          exacts [hi, hL l hl])]
        congr 1
        funext l
        by_cases hl : l = i
        · subst hl; simp
        · rw [Function.update_of_ne hl]
          simp [hl]
      · rw [ite_eq_right hi, ite_eq_right (by simp [hi])]
    · rw [ite_eq_right hL, ite_eq_right (fun h => hL fun l hl => h l (List.mem_cons_of_mem i hl)),
        ckPartial_iterate_zero]

/-- **`∂^α ((x − t)^β / β!)` at `t` is `δ_{αβ}`**. -/
theorem ckSpatialDeriv_ckSpatialMono_self (t : EuclideanPoint (n + 1)) (α β : Fin n → ℕ) :
    ckSpatialDeriv α (ckSpatialMono t β) t = if α = β then 1 else 0 := by
  unfold ckSpatialDeriv
  rw [foldr_ckSpatialMono t α β _ (List.nodup_finRange n)]
  simp only [List.mem_finRange, forall_const, ite_true]
  by_cases hab : ∀ l, α l ≤ β l
  · rw [ite_eq_left hab, ckSpatialMono, ckSpatialMonomial_self]
    by_cases h : α = β
    · subst h; simp; rfl
    · rw [ite_eq_right h, ite_eq_right]
      · simp
      · intro h0
        exact h (funext fun l => by have := congrFun h0 l; simp at this; have := hab l; omega)
  · rw [ite_eq_right hab, ite_eq_right]
    rintro rfl
    exact hab fun l => le_rfl

/-! ## Spatial polynomials -/

/-- **Spatial polynomials of degree `≤ d`**, through their derivatives: constants for `d = 0`, and
for `d + 1` smooth functions with `∂₀f = 0` whose spatial derivatives `∂ᵢf` have degree `≤ d`. -/
def IsCKSpatialPoly : ℕ → (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) → Prop
  | 0, f => ∃ c, f = fun _ => c
  | d + 1, f => ContDiff ℝ ∞ (fun y => 𝔈 n (f y)) ∧ ckPartial 0 f = (fun _ => 0) ∧
      ∀ i : Fin n, IsCKSpatialPoly d (ckPartial i.succ f)

theorem IsCKSpatialPoly.contDiff :
    ∀ {d : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
    IsCKSpatialPoly d f → ContDiff ℝ ∞ (fun y => 𝔈 n (f y))
  | 0, _, ⟨_, rfl⟩ => contDiff_const
  | _ + 1, _, h => h.1

theorem isCKSpatialPoly_const : ∀ (d : ℕ) (c : EuclideanCliffordAlgebra n),
    IsCKSpatialPoly (n := n) d (fun _ => c)
  | 0, c => ⟨c, rfl⟩
  | d + 1, c => ⟨contDiff_const, ckPartial_const 0 c, fun i => by
      rw [ckPartial_const]; exact isCKSpatialPoly_const d 0⟩

theorem IsCKSpatialPoly.add : ∀ {d : ℕ} {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
    IsCKSpatialPoly d f → IsCKSpatialPoly d g → IsCKSpatialPoly d (fun y => f y + g y)
  | 0, _, _, ⟨c, rfl⟩, ⟨c', rfl⟩ => ⟨c + c', rfl⟩
  | d + 1, f, g, hf, hg => by
    have hpart : ∀ j, ckPartial j (fun y => f y + g y) =
        fun y => ckPartial j f y + ckPartial j g y := fun j => funext fun x =>
      ckPartial_add (hf.1.differentiable (by simp) x) (hg.1.differentiable (by simp) x) j
    refine ⟨?_, ?_, fun i => ?_⟩
    · simp only [map_add]; exact hf.1.add hg.1
    · rw [hpart, hf.2.1, hg.2.1]; funext; simp
    · rw [hpart]; exact (hf.2.2 i).add (hg.2.2 i)

theorem IsCKSpatialPoly.const_mul (c : EuclideanCliffordAlgebra n) :
    ∀ {d : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
    IsCKSpatialPoly d f → IsCKSpatialPoly d (fun y => c * f y)
  | 0, _, ⟨c', rfl⟩ => ⟨c * c', rfl⟩
  | d + 1, f, hf => by
    have hpart : ∀ j, ckPartial j (fun y => c * f y) = fun y => c * ckPartial j f y :=
      fun j => funext fun x => ckPartial_const_mul (hf.1.differentiable (by simp) x) c j
    refine ⟨contDiffOn_univ.1 (contDiffOn_coords_const_mul (contDiffOn_univ.2 hf.1) c), ?_,
      fun i => ?_⟩
    · rw [hpart, hf.2.1]; funext; simp
    · rw [hpart]; exact IsCKSpatialPoly.const_mul c (hf.2.2 i)

theorem IsCKSpatialPoly.sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, IsCKSpatialPoly d (F i)) : IsCKSpatialPoly d (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCKSpatialPoly_const d 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

/-- **`−D`**, the step of the CK extension `∑ⱼ (−x₀)ʲ/j! Dʲ`. -/
def ckNegDirac (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  fun x => -ckPointDirac f x

theorem IsCKSpatialPoly.ckNegDirac_eq {d : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSpatialPoly (d + 1) f) :
    ckNegDirac f = fun y => ∑ i : Fin n,
      (-CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) *
        ckPartial i.succ f y := by
  funext y
  simp only [ckNegDirac, ckPointDirac, hf.2.1, neg_mul, Finset.sum_neg_distrib, zero_add]

/-- `−D` lowers the degree of a spatial polynomial. -/
theorem IsCKSpatialPoly.negDirac {d : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSpatialPoly (d + 1) f) :
    IsCKSpatialPoly d (ckNegDirac f) := by
  rw [hf.ckNegDirac_eq]
  exact IsCKSpatialPoly.sum _ fun i _ => (hf.2.2 i).const_mul _

theorem ckNegDirac_const (c : EuclideanCliffordAlgebra n) :
    ckNegDirac (fun _ : EuclideanPoint (n + 1) => c) = fun _ => 0 := by
  funext y
  simp [ckNegDirac, ckPointDirac, ckPartial_const]

/-- **`(−D)^{d+1} f = 0`** for a spatial polynomial of degree `≤ d`. -/
theorem IsCKSpatialPoly.ckNegDirac_iterate_eq_zero :
    ∀ {d : ℕ} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
    IsCKSpatialPoly d f → ckNegDirac^[d + 1] f = fun _ => 0
  | 0, _, ⟨c, rfl⟩ => by simp [ckNegDirac_const]
  | d + 1, f, hf => by
    rw [Function.iterate_succ_apply]
    exact hf.negDirac.ckNegDirac_iterate_eq_zero

theorem IsCKSpatialPoly.exists_ckNegDirac {d : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSpatialPoly d f) :
    ∃ d', IsCKSpatialPoly d' (ckNegDirac f) := by
  cases d with
  | zero =>
    obtain ⟨c, rfl⟩ := hf
    exact ⟨0, by rw [ckNegDirac_const]; exact isCKSpatialPoly_const 0 0⟩
  | succ d => exact ⟨d, hf.negDirac⟩

theorem IsCKSpatialPoly.contDiff_ckNegDirac_iterate {d : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : IsCKSpatialPoly d f) (j : ℕ) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckNegDirac^[j] f y)) := by
  induction j generalizing d f with
  | zero => exact hf.contDiff
  | succ j ih =>
    obtain ⟨d', hd'⟩ := hf.exists_ckNegDirac
    rw [Function.iterate_succ_apply]
    exact ih hd'

/-- `(x − t)^β / β!` is a spatial polynomial of degree `|β|`. -/
theorem isCKSpatialPoly_ckSpatialMono (t : EuclideanPoint (n + 1)) :
    ∀ (s : ℕ) (β : Fin n → ℕ), ∑ l, β l = s → IsCKSpatialPoly s (ckSpatialMono t β)
  | 0, β, hβ => by
    have h0 : β = 0 := funext fun l => (Finset.sum_eq_zero_iff.1 hβ) l (Finset.mem_univ l)
    subst h0
    refine ⟨1, funext fun x => ?_⟩
    simp [ckSpatialMono, ckSpatialMonomial]
  | s + 1, β, hβ => by
    classical
    refine ⟨contDiff_ckSpatialMono t β, ckPartial_zero_ckSpatialMono t β, fun m => ?_⟩
    rw [ckPartial_succ_ckSpatialMono]
    split_ifs with hm
    · exact isCKSpatialPoly_const s 0
    · refine isCKSpatialPoly_ckSpatialMono t s _ ?_
      have h1 := Finset.sum_update_of_mem (Finset.mem_univ m) β (β m - 1)
      have h2 := Finset.add_sum_erase Finset.univ β (Finset.mem_univ m)
      rw [Finset.sdiff_singleton_eq_erase] at h1
      omega

/-! ## The CK extension of a spatial polynomial -/

theorem contDiff_ckAxisMonomial_sub_smul (j : ℕ) (t : EuclideanPoint (n + 1))
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ ∞ (fun y => 𝔈 n (h y))) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckAxisMonomial j (y - t) • h y)) := by
  simp only [map_smul]
  exact ((contDiff_ckAxisMonomial j).comp (contDiff_id.sub contDiff_const)).smul hh

/-- **The CK extension `∑_{j ≤ N} ((t₀ − x₀)ʲ/j!) Dʲ P`** of `P`, written with `(−D)ʲ`. -/
def ckSpatialExtension (t : EuclideanPoint (n + 1)) (N : ℕ)
    (P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
  fun x => ∑ j ∈ Finset.range (N + 1), ckAxisMonomial j (x - t) • (ckNegDirac^[j] P) x

theorem contDiff_ckSpatialExtension (t : EuclideanPoint (n + 1)) (N : ℕ)
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ∀ j, ContDiff ℝ ∞ (fun y => 𝔈 n (ckNegDirac^[j] P y))) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckSpatialExtension t N P y)) := by
  simp only [ckSpatialExtension, map_sum]
  exact ContDiff.sum fun j _ => by
    simpa only [map_smul] using contDiff_ckAxisMonomial_sub_smul j t (hP j)

/-- `D` of the truncated extension telescopes: `D ∑_{j ≤ N} = −(t₀ − x₀)^N/N! (−D)^{N+1} P`. -/
theorem ckPointDirac_ckSpatialExtension (t : EuclideanPoint (n + 1))
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ∀ j, ContDiff ℝ ∞ (fun y => 𝔈 n (ckNegDirac^[j] P y))) :
    ∀ (N : ℕ) (x : EuclideanPoint (n + 1)), ckPointDirac (ckSpatialExtension t N P) x =
      -(ckAxisMonomial N (x - t) • (ckNegDirac^[N + 1] P) x)
  | 0, x => by
    have e : ckSpatialExtension t 0 P = P := funext fun y => by simp [ckSpatialExtension]
    rw [e, ckAxisMonomial_zero, one_smul, Function.iterate_one]
    simp [ckNegDirac]
  | N + 1, x => by
    have e : ckSpatialExtension t (N + 1) P = fun y => ckSpatialExtension t N P y +
        ckAxisMonomial (N + 1) (y - t) • (ckNegDirac^[N + 1] P) y :=
      funext fun y => by simp only [ckSpatialExtension, Finset.sum_range_succ _ (N + 1)]
    have hd : DifferentiableAt ℝ (fun y => 𝔈 n ((ckNegDirac^[N + 1] P) y)) x :=
      (hP (N + 1)).differentiable (by simp) x
    rw [e, ckPointDirac_add ((contDiff_ckSpatialExtension t N hP).differentiable (by simp) x)
      ((contDiff_ckAxisMonomial_sub_smul (N + 1) t (hP (N + 1))).differentiable (by simp) x),
      ckPointDirac_ckSpatialExtension t hP N x, ckPointDirac_ckAxisMonomial_smul N t hd,
      Function.iterate_succ_apply' ckNegDirac (N + 1)]
    simp only [ckNegDirac, smul_neg, neg_neg]
    abel

/-- **The CK extension of a spatial polynomial is left monogenic.** -/
theorem IsCKSpatialPoly.ckPointDirac_extension_eq_zero {d : ℕ}
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hP : IsCKSpatialPoly d P)
    (t x : EuclideanPoint (n + 1)) : ckPointDirac (ckSpatialExtension t d P) x = 0 := by
  rw [ckPointDirac_ckSpatialExtension t hP.contDiff_ckNegDirac_iterate,
    hP.ckNegDirac_iterate_eq_zero, smul_zero, neg_zero]

/-- `∂ᵢ` passes `(x₀ − t₀)^{k+1}/(k+1)!`, `i ≥ 1`. -/
theorem ckPartial_succ_ckAxisMonomial_smul (k : ℕ) (t : EuclideanPoint (n + 1)) (i : Fin n)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ ∞ (fun y => 𝔈 n (h y))) :
    ckPartial i.succ (fun z => ckAxisMonomial (k + 1) (z - t) • h z) =
      fun y => ckAxisMonomial (k + 1) (y - t) • ckPartial i.succ h y := by
  funext y
  rw [ckPartial_ckAxisMonomial_smul k t i.succ (hh.differentiable (by simp) y)]
  simp [standardBasisVector, Fin.succ_ne_zero]

theorem ckPartial_iterate_succ_ckAxisMonomial_smul (k : ℕ) (t : EuclideanPoint (n + 1))
    (i : Fin n) {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ ∞ (fun y => 𝔈 n (h y))) :
    ∀ m : ℕ, (ckPartial i.succ)^[m] (fun z => ckAxisMonomial (k + 1) (z - t) • h z) =
      fun y => ckAxisMonomial (k + 1) (y - t) • (ckPartial i.succ)^[m] h y
  | 0 => rfl
  | m + 1 => by
    rw [Function.iterate_succ_apply', ckPartial_iterate_succ_ckAxisMonomial_smul k t i hh m,
      ckPartial_succ_ckAxisMonomial_smul k t i (contDiffOn_univ.1
        (contDiffOn_ckPartial_iterate isOpen_univ i.succ (contDiffOn_univ.2 hh) m)),
      Function.iterate_succ_apply']

theorem foldr_ckAxisMonomial_smul (k : ℕ) (t : EuclideanPoint (n + 1)) (α : Fin n → ℕ)
    {h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hh : ContDiff ℝ ∞ (fun y => 𝔈 n (h y))) :
    ∀ L : List (Fin n), L.foldr (fun i g => (ckPartial i.succ)^[α i] g)
        (fun z => ckAxisMonomial (k + 1) (z - t) • h z) =
      fun y => ckAxisMonomial (k + 1) (y - t) • L.foldr (fun i g => (ckPartial i.succ)^[α i] g) h y
  | [] => rfl
  | i :: L => by
    simp only [List.foldr_cons]
    rw [foldr_ckAxisMonomial_smul k t α hh L, ckPartial_iterate_succ_ckAxisMonomial_smul k t i
      (contDiffOn_univ.1 (foldr_ckPartial_smooth isOpen_univ α (contDiffOn_univ.2 hh) L))]

/-- **The extension has the spatial derivatives of `P` at `t`**: the slice `x₀ = t₀` is `P`. -/
theorem ckSpatialDeriv_ckSpatialExtension (t : EuclideanPoint (n + 1)) (N : ℕ)
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ∀ j, ContDiff ℝ ∞ (fun y => 𝔈 n (ckNegDirac^[j] P y))) (α : Fin n → ℕ) :
    ckSpatialDeriv α (ckSpatialExtension t N P) t = ckSpatialDeriv α P t := by
  have e : ckSpatialExtension t N P = fun y => ∑ j ∈ Finset.range (N + 1),
      1 * (ckAxisMonomial j (y - t) • (ckNegDirac^[j] P) y) :=
    funext fun y => by simp [ckSpatialExtension]
  rw [e, ckSpatialDeriv_sum_const_mul isOpen_univ α _ _ (fun j => contDiffOn_univ.2
    (contDiff_ckAxisMonomial_sub_smul j t (hP j))) (mem_univ t)]
  dsimp only
  rw [Finset.sum_range_succ']
  have h0 : (fun y => ckAxisMonomial 0 (y - t) • (ckNegDirac^[0] P) y) = P :=
    funext fun y => by simp
  rw [h0, one_mul, add_eq_right]
  refine Finset.sum_eq_zero fun j _ => ?_
  have := congrFun (foldr_ckAxisMonomial_smul j t α (hP (j + 1)) (List.finRange n)) t
  unfold ckSpatialDeriv
  rw [this]
  simp [ckAxisMonomial]

/-- `Dᵐ((x₀ − t₀)^{m+j}/(m+j)! M) = (x₀ − t₀)ʲ/j! M` for `M` left monogenic. -/
theorem ckPointDirac_iterate_ckAxisMonomial_sub_smul (t : EuclideanPoint (n + 1))
    {M : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hM : ContDiff ℝ ∞ (fun y => 𝔈 n (M y))) (hD : ∀ y, ckPointDirac M y = 0) :
    ∀ m j : ℕ, ckPointDirac^[m] (fun y => ckAxisMonomial (m + j) (y - t) • M y) =
      fun y => ckAxisMonomial j (y - t) • M y
  | 0, j => by simp
  | m + 1, j => by
    rw [Function.iterate_succ_apply]
    have e : ckPointDirac (fun y => ckAxisMonomial (m + 1 + j) (y - t) • M y) =
        fun y => ckAxisMonomial (m + j) (y - t) • M y := funext fun y => by
      rw [show m + 1 + j = m + j + 1 by omega,
        ckPointDirac_ckAxisMonomial_smul (m + j) t (hM.differentiable (by simp) y), hD y,
        smul_zero, add_zero]
    rw [e, ckPointDirac_iterate_ckAxisMonomial_sub_smul t hM hD m j]

/-- A function smooth on `ℝ^{n+1}` has its `Dʲ` square-integrable on a bounded set. -/
theorem integrable_norm_ckSelf_sq_of_contDiff {Ω : Set (EuclideanPoint (n + 1))}
    (hb : Bornology.IsBounded Ω) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hg : ContDiff ℝ ∞ (fun y => 𝔈 n (g y))) (j : ℕ) :
    Integrable (fun x => ‖ckSelf g j x‖ ^ 2) (volume.restrict Ω) := by
  have h := (contDiffOn_ckPointDirac_iterate (m := 0) j isOpen_univ
    ((hg.of_le (by exact_mod_cast le_top)).contDiffOn)).continuousOn
  have hc : Continuous (ckSelf g j) :=
    ((cliffordSelfCoordEquiv n).continuous.comp (continuousOn_univ.1 h)).congr fun x =>
      (ckSelf_eq g j x).symm
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure

/-- **[DB78, Definition 3.1, Remark]**: `G_i^{(k+1)}(Ω) ≠ ∅` for `Ω` bounded. The witness is
`(x₀ − t₀)ᵏ/k! M`, `M` the CK extension of the spatial monomial `(x − t)^{αᵢ}/αᵢ!`, so that
`Dᵏ` of it is `M`, left monogenic with the spatial derivatives `δ` of the monomial at `t`. -/
theorem ckBergmanG_nonempty {Ω : Set (EuclideanPoint (n + 1))} (hb : Bornology.IsBounded Ω)
    (t : EuclideanPoint (n + 1)) (e : ℕ ≃ (Fin n → ℕ)) (k i : ℕ) :
    (ckBergmanG e k Ω t i).Nonempty := by
  set P := ckSpatialMono t (e i)
  have hP : IsCKSpatialPoly (∑ l, e i l) P := isCKSpatialPoly_ckSpatialMono t _ _ rfl
  set M := ckSpatialExtension t (∑ l, e i l) P
  have hM : ContDiff ℝ ∞ (fun y => 𝔈 n (M y)) :=
    contDiff_ckSpatialExtension t _ hP.contDiff_ckNegDirac_iterate
  have hMD : ∀ y, ckPointDirac M y = 0 := hP.ckPointDirac_extension_eq_zero t
  set g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n :=
    fun y => ckAxisMonomial k (y - t) • M y
  have hg : ContDiff ℝ ∞ (fun y => 𝔈 n (g y)) := contDiff_ckAxisMonomial_sub_smul k t hM
  have hDk : ckPointDirac^[k] g = M := by
    have := ckPointDirac_iterate_ckAxisMonomial_sub_smul t hM hMD k 0
    simp only [add_zero, ckAxisMonomial_zero, one_smul] at this
    exact this
  refine ⟨g, ⟨(hg.of_le (by exact_mod_cast le_top)).contDiffOn, fun x _ => ?_,
    fun j _ => integrable_norm_ckSelf_sq_of_contDiff hb hg j⟩, fun j _ => ?_⟩
  · rw [Function.iterate_succ_apply', hDk]
    exact hMD x
  · rw [hDk, ckSpatialDeriv_ckSpatialExtension t _ hP.contDiff_ckNegDirac_iterate,
      ckSpatialDeriv_ckSpatialMono_self]
    simp [e.injective.eq_iff]

/-! ## Convergence of the spatial derivatives -/

/-- `∂ⱼ` read off the derivative of the coordinates of `Φ f`. -/
theorem coords_ckPartial_eq_ofFDeriv
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ U) (j : Fin (n + 1)) :
    𝔈 n (ckPartial j f x) = ((ckToVectorCoordInv n).comp
      (ContinuousLinearMap.apply ℝ _ ((𝔢).symm (standardBasisVector j))))
      (fderiv ℝ (cliffordCoordinatesL2 (ckVectorForm f)) ((𝔢).symm x)) := by
  set u := cliffordCoordinatesL2 (ckVectorForm f)
  have hsm := (cliffordSmoothOn_ckVectorForm hf).contDiffOn_cliffordCoordinatesL2
  have hd : DifferentiableAt ℝ u ((𝔢).symm x) :=
    (hsm.contDiffAt ((hU.preimage (𝔢).continuous).mem_nhds (by simpa using hx))).differentiableAt
      (by simp)
  have hfd : fderiv ℝ (fun y => 𝔈 n (f y)) x = (ckToVectorCoordInv n).comp
      ((fderiv ℝ u ((𝔢).symm x)).comp ((𝔢).symm : EuclideanPoint (n + 1) →L[ℝ] _)) := by
    conv_lhs => rw [eq_ckToVectorCoordInv_comp f]
    exact ((ckToVectorCoordInv n).hasFDerivAt.comp x
      (hd.hasFDerivAt.comp x (𝔢).symm.hasFDerivAt)).fderiv
  simp only [ckPartial, LinearEquiv.apply_symm_apply, hfd]
  rfl

/-- **`∂ⱼ` passes to locally uniform limits of left `(k)`-monogenic functions**, CK, `n ≥ 1`. -/
theorem tendstoLocallyUniformlyOn_ckPartial {ι : Type*} {l : Filter ι} [l.NeBot] (hn : 1 ≤ n)
    {k : ℕ} {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ᶠ m in l, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F m y)) U ∧ EqOn (ckPointDirac^[k] (F m)) 0 U)
    (hlim : TendstoLocallyUniformlyOn (fun m y => 𝔈 n (F m y)) (fun y => 𝔈 n (f y)) l U)
    (j : Fin (n + 1)) :
    TendstoLocallyUniformlyOn (fun m y => 𝔈 n (ckPartial j (F m) y))
      (fun y => 𝔈 n (ckPartial j f y)) l U := by
  have hform : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      cliffordCoordinatesL2 (ckVectorForm G) =
        (ckCoordinateMap (ckToVector n)) ∘ (fun y => 𝔈 n (G y)) ∘ (𝔢) := fun G =>
    funext fun z => cliffordCoordinatesL2_ckVectorForm G z
  have hlim' : TendstoLocallyUniformlyOn (fun m => cliffordCoordinatesL2 (ckVectorForm (F m)))
      (cliffordCoordinatesL2 (ckVectorForm f)) l (𝔢 ⁻¹' U) := by
    simp only [hform]
    exact ((ckCoordinateMap (ckToVector n)).uniformContinuous.comp_tendstoLocallyUniformlyOn
      hlim).comp (𝔢) (fun _ hz => hz) (𝔢).continuous.continuousOn
  obtain ⟨hsm, hfd⟩ := tendstoLocallyUniformlyOn_fderiv_of_polyharmonic (N := n + 1) (m := k)
    (by omega) hU (hF.mono fun _ hm => ckVectorForm_polyharmonic hU hm.1 hm.2) hlim'
  have hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) U := by
    have h := (ckToVectorCoordInv n).contDiff.comp_contDiffOn (cliffordSmoothOn_iff.1 hsm)
    refine h.congr fun y _ => ?_
    simp [cliffordCoordinates_apply, ckVectorForm, ckToVectorCoordInv_apply]
  have hmaps : MapsTo (𝔢).symm U (𝔢 ⁻¹' U) := fun x hx => by simpa using hx
  refine TendstoLocallyUniformlyOn.congr_right (TendstoLocallyUniformlyOn.congr_eventually
    ((((ckToVectorCoordInv n).comp (ContinuousLinearMap.apply ℝ _
      ((𝔢).symm (standardBasisVector j)))).uniformContinuous.comp_tendstoLocallyUniformlyOn
      hfd).comp (𝔢).symm hmaps (𝔢).symm.continuous.continuousOn) ?_)
    fun x hx => (coords_ckPartial_eq_ofFDeriv hU hf hx j).symm
  filter_upwards [hF] with m hm x hx
  exact (coords_ckPartial_eq_ofFDeriv hU hm.1 hx j).symm

/-- `∂_μ` keeps a function smooth and left monogenic on an open set. -/
theorem ckPartial_smooth_monogenicOn {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U)
    {u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : ContDiffOn ℝ ∞ (fun y => 𝔈 n (u y)) U ∧ EqOn (ckPointDirac u) 0 U) (μ : Fin (n + 1)) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPartial μ u y)) U ∧
      EqOn (ckPointDirac (ckPartial μ u)) 0 U := by
  refine ⟨contDiffOn_coords_ckPartial hU hu.1 μ, fun x hx => ?_⟩
  rw [ckPointDirac_ckPartial_eq μ (hu.1.contDiffAt (hU.mem_nhds hx)),
    ckPartial_eq_of_eventuallyEq (g := fun _ => 0) (Filter.eventuallyEq_of_mem (hU.mem_nhds hx)
      fun y hy => hu.2 hy) μ]
  simp [ckPartial]

theorem tendstoLocallyUniformlyOn_ckPartial_iterate {ι : Type*} {l : Filter ι} [l.NeBot]
    (hn : 1 ≤ n) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (j : Fin (n + 1))
    {G : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hG : ∀ᶠ m in l, ContDiffOn ℝ ∞ (fun y => 𝔈 n (G m y)) U ∧ EqOn (ckPointDirac (G m)) 0 U)
    (hlim : TendstoLocallyUniformlyOn (fun m y => 𝔈 n (G m y)) (fun y => 𝔈 n (g y)) l U) :
    ∀ a : ℕ, TendstoLocallyUniformlyOn (fun m y => 𝔈 n ((ckPartial j)^[a] (G m) y))
        (fun y => 𝔈 n ((ckPartial j)^[a] g y)) l U ∧
      ∀ᶠ m in l, ContDiffOn ℝ ∞ (fun y => 𝔈 n ((ckPartial j)^[a] (G m) y)) U ∧
        EqOn (ckPointDirac ((ckPartial j)^[a] (G m))) 0 U
  | 0 => ⟨hlim, hG⟩
  | a + 1 => by
    obtain ⟨h1, h2⟩ := tendstoLocallyUniformlyOn_ckPartial_iterate hn hU j hG hlim a
    simp only [Function.iterate_succ_apply']
    exact ⟨tendstoLocallyUniformlyOn_ckPartial hn (k := 1) hU
      (h2.mono fun m hm => ⟨hm.1, by simpa using hm.2⟩) h1 j,
      h2.mono fun m hm => ckPartial_smooth_monogenicOn hU hm j⟩

/-- **The spatial derivatives pass to locally uniform limits of left monogenic functions.** -/
theorem tendstoLocallyUniformlyOn_foldr_ckPartial {ι : Type*} {l : Filter ι} [l.NeBot]
    (hn : 1 ≤ n) {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (α : Fin n → ℕ)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ᶠ m in l, ContDiffOn ℝ ∞ (fun y => 𝔈 n (F m y)) U ∧ EqOn (ckPointDirac (F m)) 0 U)
    (hlim : TendstoLocallyUniformlyOn (fun m y => 𝔈 n (F m y)) (fun y => 𝔈 n (f y)) l U) :
    ∀ L : List (Fin n),
      TendstoLocallyUniformlyOn
        (fun m y => 𝔈 n (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) (F m) y))
        (fun y => 𝔈 n (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) f y)) l U ∧
      ∀ᶠ m in l, ContDiffOn ℝ ∞
        (fun y => 𝔈 n (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) (F m) y)) U ∧
        EqOn (ckPointDirac (L.foldr (fun i g => (ckPartial i.succ)^[α i] g) (F m))) 0 U
  | [] => ⟨hlim, hF⟩
  | i :: L => by
    obtain ⟨h1, h2⟩ := tendstoLocallyUniformlyOn_foldr_ckPartial hn hU α hF hlim L
    simp only [List.foldr_cons]
    exact tendstoLocallyUniformlyOn_ckPartial_iterate hn hU i.succ h2 h1 (α i)

/-- **`‖·‖_k`-convergence in `ML²_k(Ω; A)` is locally uniform.** -/
theorem tendstoLocallyUniformlyOn_of_ckBergmanNorm {k : ℕ} (hk : 0 < k) (hn : 1 ≤ n)
    {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hF : ∀ m, IsCKBergman k Ω (F m))
    (hf : IsCKBergman k Ω f)
    (hlim : Tendsto (fun m => ckBergmanNorm k Ω (fun x => f x - F m x)) atTop (𝓝 0)) :
    TendstoLocallyUniformlyOn (fun m y => 𝔈 n (F m y)) (fun y => 𝔈 n (f y)) atTop Ω := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ]
  intro K hKΩ hK
  obtain ⟨C, hCK⟩ := exists_norm_le_ckBergmanNorm hk hn hΩ hK hKΩ
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧
      ∀ a : CliffordSelf n, ‖(cliffordSelfCoordEquiv n).symm a‖ ≤ L * ‖a‖ :=
    ⟨_, norm_nonneg _, fun a => ((cliffordSelfCoordEquiv n).symm :
      CliffordSelf n →L[ℝ] EuclideanCliffordCoordinates n).le_opNorm a⟩
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  have hM : 0 < (|C| + 1) * (L + 1) := mul_pos (by positivity) (by linarith)
  filter_upwards [(tendsto_order.1 hlim).2 _ (div_pos hε hM)] with m hm x hx
  have h1 := hCK _ (hf.sub hn hΩ (hF m)) x hx
  have h3 : 𝔈 n (f x) - 𝔈 n (F m x) =
      (cliffordSelfCoordEquiv n).symm (CliffordSelf.ofCl (f x - F m x)) := by
    rw [← map_sub]
    apply (cliffordSelfCoordEquiv n).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, cliffordSelfCoordEquiv_apply,
      LinearEquiv.symm_apply_apply]
  rw [dist_eq_norm, h3]
  calc _ ≤ L * ‖CliffordSelf.ofCl (f x - F m x)‖ := hL _
    _ ≤ (L + 1) * (|C| * ckBergmanNorm k Ω (fun x => f x - F m x)) := by
        exact mul_le_mul (by linarith) (h1.trans (mul_le_mul_of_nonneg_right (le_abs_self C)
          (ckBergmanNorm_nonneg _))) (norm_nonneg _) (by linarith)
    _ ≤ (L + 1) * (|C| * (ε / ((|C| + 1) * (L + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm.le (abs_nonneg C))
          (by linarith)
    _ < ε := by
        rw [show (L + 1) * (|C| * (ε / ((|C| + 1) * (L + 1)))) = ε * (|C| / (|C| + 1)) by
          field_simp]
        have : |C| / (|C| + 1) < 1 := by rw [div_lt_one (by positivity)]; linarith
        nlinarith

/-- **[DB78, Lemma 3.1], closedness**: a `‖·‖_{k+1}`-limit in `ML²_{k+1}(Ω; A)` of elements of
`G_i^{(k+1)}(Ω)` is in `G_i^{(k+1)}(Ω)`. -/
theorem mem_ckBergmanG_of_tendsto (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)} {k i : ℕ}
    {F : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ m, F m ∈ ckBergmanG e k Ω t i) (hf : IsCKBergman (k + 1) Ω f)
    (hlim : Tendsto (fun m => ckBergmanNorm (k + 1) Ω (fun x => f x - F m x)) atTop (𝓝 0)) :
    f ∈ ckBergmanG e k Ω t i := by
  refine ⟨hf, fun j hj => ?_⟩
  have h0 := tendstoLocallyUniformlyOn_of_ckBergmanNorm (Nat.succ_pos k) hn hΩ
    (fun m => (hF m).1) hf hlim
  have hDk := (tendstoLocallyUniformlyOn_ckPointDirac_iterate hn hΩ
    (Eventually.of_forall fun m => ⟨(hF m).1.1, (hF m).1.2.1⟩) h0 k).2
  have hmono : ∀ m, ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPointDirac^[k] (F m) y)) Ω ∧
      EqOn (ckPointDirac (ckPointDirac^[k] (F m))) 0 Ω := fun m =>
    ⟨contDiffOn_ckPointDirac_iterate_of_smooth hΩ ((hF m).1.contDiffOn hn hΩ) k, fun y hy => by
      have := (hF m).1.2.1 hy
      rwa [Function.iterate_succ_apply'] at this⟩
  have hsp := ((tendstoLocallyUniformlyOn_foldr_ckPartial hn hΩ (e j)
    (Eventually.of_forall hmono) hDk (List.finRange n)).1.tendsto_at ht)
  have hc : Tendsto (fun m => 𝔈 n (ckSpatialDeriv (e j) (ckPointDirac^[k] (F m)) t)) atTop
      (𝓝 (𝔈 n (if j = i then 1 else 0))) := by
    simp only [fun m => (hF m).2 j hj]
    exact tendsto_const_nhds
  exact (𝔈 n).injective (tendsto_nhds_unique hsp hc)

/-- `(Dᵏ(f c))^{(α)}(t) = (Dᵏf)^{(α)}(t) c` for `f` smooth on an open set containing `t`. -/
theorem ckSpatialDeriv_ckPointDirac_iterate_mul_const {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) (α : Fin n → ℕ) (k : ℕ)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun y => 𝔈 n (f y)) Ω) (c : EuclideanCliffordAlgebra n) :
    ckSpatialDeriv α (ckPointDirac^[k] fun y => f y * c) t =
      ckSpatialDeriv α (ckPointDirac^[k] f) t * c := by
  have hD : EqOn (ckPointDirac^[k] fun y => f y * c)
      (fun y => (fun _ => (0 : EuclideanCliffordAlgebra n)) y + ckPointDirac^[k] f y * c) Ω :=
    fun y hy => by rw [ckPointDirac_iterate_mul_const_eqOn hΩ hf c k hy]; simp
  rw [ckSpatialDeriv_eqOn hΩ α hD ht, ckSpatialDeriv_add_mul_const hΩ α contDiffOn_const
    (contDiffOn_ckPointDirac_iterate_of_smooth hΩ hf k) c ht]
  simp [congrFun (ckSpatialDeriv_zero α) t]

/-- `f a + g b ∈ G_i^{(k+1)}(Ω)` for `f, g ∈ G_i^{(k+1)}(Ω)` and real `a + b = 1`. -/
theorem ckBergmanG_combo (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) {e : ℕ ≃ (Fin n → ℕ)} {k i : ℕ}
    {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hf : f ∈ ckBergmanG e k Ω t i)
    (hg : g ∈ ckBergmanG e k Ω t i) {a b : ℝ} (hab : a + b = 1) :
    (fun x => f x * algebraMap ℝ (EuclideanCliffordAlgebra n) a +
      g x * algebraMap ℝ (EuclideanCliffordAlgebra n) b) ∈ ckBergmanG e k Ω t i := by
  set ca := algebraMap ℝ (EuclideanCliffordAlgebra n) a
  set cb := algebraMap ℝ (EuclideanCliffordAlgebra n) b
  have hfs := hf.1.contDiffOn hn hΩ
  have hgs := hg.1.contDiffOn hn hΩ
  have hfa := (hf.1.mul_const hn hΩ ca).contDiffOn hn hΩ
  have hgb := (hg.1.mul_const hn hΩ cb).contDiffOn hn hΩ
  refine ⟨(hf.1.mul_const hn hΩ ca).add hn hΩ (hg.1.mul_const hn hΩ cb), fun j hj => ?_⟩
  have hD : EqOn (ckPointDirac^[k] fun y => f y * ca + g y * cb)
      (fun y => (ckPointDirac^[k] fun y => f y * ca) y + ckPointDirac^[k] g y * cb) Ω := by
    intro y hy
    rw [ckPointDirac_iterate_add_eqOn hΩ hfa hgb k hy]
    dsimp only
    rw [ckPointDirac_iterate_mul_const_eqOn hΩ hgs cb k hy]
  rw [ckSpatialDeriv_eqOn hΩ _ hD ht, ckSpatialDeriv_add_mul_const hΩ _
    (contDiffOn_ckPointDirac_iterate_of_smooth hΩ hfa k)
    (contDiffOn_ckPointDirac_iterate_of_smooth hΩ hgs k) cb ht]
  dsimp only
  rw [ckSpatialDeriv_ckPointDirac_iterate_mul_const hΩ ht _ k hfs, hf.2 j hj, hg.2 j hj]
  split_ifs
  · rw [one_mul, one_mul, ← map_add, hab, map_one]
  · simp

/-- **[DB78, Lemma 3.1], convexity**: `G_i^{(k+1)}(Ω)` is convex. -/
theorem convex_ckBergmanG (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω) (e : ℕ ≃ (Fin n → ℕ)) (k i : ℕ) :
    Convex ℝ (ckBergmanG e k Ω t i) := by
  intro f hf g hg a b _ _ hab
  convert ckBergmanG_combo hn hΩ ht hf hg hab using 1
  funext x
  show a • f x + b • g x = _
  rw [Algebra.smul_def, Algebra.commutes, Algebra.smul_def, Algebra.commutes]

/-- **[DB78, Lemma 3.1], the element of minimal norm**: for `Ω` bounded, `G_i^{(k+1)}(Ω)` has an
element of minimal norm, unique on `Ω`, the projection of `0` onto the closed convex nonempty set
of `CKBergmanSpace`'s elements in it. -/
theorem exists_ckBergmanG_minimal (hn : 1 ≤ n) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {t : EuclideanPoint (n + 1)} (ht : t ∈ Ω)
    (e : ℕ ≃ (Fin n → ℕ)) (k i : ℕ) :
    ∃ g ∈ ckBergmanG e k Ω t i, IsMinOn (ckBergmanNorm (k + 1) Ω) (ckBergmanG e k Ω t i) g ∧
      ∀ g' ∈ ckBergmanG e k Ω t i, IsMinOn (ckBergmanNorm (k + 1) Ω) (ckBergmanG e k Ω t i) g' →
        EqOn g' g Ω := by
  have : Fact (0 < k + 1) := ⟨Nat.succ_pos k⟩
  set K : Set (CKBergmanSpace (k + 1) hn hΩ) := {F | F.val ∈ ckBergmanG e k Ω t i}
  have hof : ∀ {φ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
      (hφ : φ ∈ ckBergmanG e k Ω t i),
      CKBergmanSpace.ofFun (hn := hn) (hΩ := hΩ) hφ.1 ∈ K := fun {φ} hφ =>
    ⟨CKBergmanSpace.val_mem _, fun j hj => by
      rw [← CKBergmanSpace.spatialAt_val, CKBergmanSpace.spatialAt_ofFun ht]
      exact hφ.2 j hj⟩
  have hconv : Convex ℝ K := by
    intro F hF H hH a b _ _ hab
    show (a • F + b • H).val ∈ ckBergmanG e k Ω t i
    simp only [FunctionSubspace.val_add, CKBergmanSpace.val_smul]
    exact ckBergmanG_combo hn hΩ ht hF hH hab
  have hclosed : IsClosed K := by
    refine IsSeqClosed.isClosed fun u F hu hlim => ?_
    refine mem_ckBergmanG_of_tendsto hn hΩ ht hu F.val_mem ?_
    have h := tendsto_iff_norm_sub_tendsto_zero.1 hlim
    refine (h.congr fun m => ?_).trans ?_
    · rw [norm_sub_rev, CKBergmanSpace.norm_eq, FunctionSubspace.val_sub]
    · rfl
  obtain ⟨g0, hg0⟩ := ckBergmanG_nonempty hb t e k i
  obtain ⟨v, hvK, hv⟩ := exists_norm_eq_iInf_of_complete_convex ⟨_, hof hg0⟩
    hclosed.isComplete hconv 0
  have hbdd : BddBelow (Set.range fun w : K => ‖(0 : CKBergmanSpace (k + 1) hn hΩ) - w‖) :=
    ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩
  have hvmin : ∀ w ∈ K, ‖v‖ ≤ ‖w‖ := fun w hw => by
    calc ‖v‖ = ‖(0 : CKBergmanSpace (k + 1) hn hΩ) - v‖ := by rw [zero_sub, norm_neg]
      _ ≤ ‖(0 : CKBergmanSpace (k + 1) hn hΩ) - w‖ := hv ▸ ciInf_le hbdd ⟨w, hw⟩
      _ = ‖w‖ := by rw [zero_sub, norm_neg]
  refine ⟨v.val, hvK, fun g' hg' => ?_, fun g' hg' hmin => ?_⟩
  · show ckBergmanNorm (k + 1) Ω v.val ≤ ckBergmanNorm (k + 1) Ω g'
    rw [← CKBergmanSpace.norm_eq, ← CKBergmanSpace.norm_ofFun (hn := hn) (hΩ := hΩ) hg'.1]
    exact hvmin _ (hof hg')
  · set w := CKBergmanSpace.ofFun (hn := hn) (hΩ := hΩ) hg'.1
    have hw : ‖w‖ ≤ ‖v‖ := by
      rw [CKBergmanSpace.norm_ofFun, CKBergmanSpace.norm_eq]
      exact hmin hvK
    have hwi : ‖(0 : CKBergmanSpace (k + 1) hn hΩ) - w‖ =
        ⨅ z : K, ‖(0 : CKBergmanSpace (k + 1) hn hΩ) - z‖ := by
      have : Nonempty K := ⟨⟨w, hof hg'⟩⟩
      refine le_antisymm ?_ (ciInf_le hbdd ⟨w, hof hg'⟩)
      exact le_ciInf fun z => by
        rw [zero_sub, zero_sub, norm_neg, norm_neg]; exact hw.trans (hvmin _ z.2)
    have h1 := (norm_eq_iInf_iff_real_inner_le_zero hconv hvK).1 hv w (hof hg')
    have h2 := (norm_eq_iInf_iff_real_inner_le_zero hconv (hof hg')).1 hwi v hvK
    have hsq : ‖w - v‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have e1 : inner ℝ (w - v) (w - v) = inner ℝ (0 - v) (w - v) + inner ℝ (0 - w) (v - w) := by
        simp only [zero_sub, inner_neg_left, inner_sub_left, inner_sub_right, real_inner_comm]
        ring
      linarith
    have hwv : w = v := sub_eq_zero.1 (norm_eq_zero.1 (by nlinarith [norm_nonneg (w - v)]))
    intro x hx
    rw [← CKBergmanSpace.ofFun_val_eqOn hg'.1 hx]
    show w.val x = v.val x
    rw [hwv]

/-- **`0 ∉ G_i^{(k+1)}(Ω)`** [DB78, Definition 3.1, Remark]. -/
theorem zero_notMem_ckBergmanG {Ω : Set (EuclideanPoint (n + 1))} (t : EuclideanPoint (n + 1))
    (e : ℕ ≃ (Fin n → ℕ)) (k i : ℕ) :
    (fun _ => (0 : EuclideanCliffordAlgebra n)) ∉ ckBergmanG e k Ω t i := by
  intro h
  have hz : ∀ m, ckPointDirac^[m] (fun _ : EuclideanPoint (n + 1) =>
      (0 : EuclideanCliffordAlgebra n)) = fun _ => 0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih]
      funext x
      simp [ckPointDirac, ckPartial_const]
  have := h.2 i le_rfl
  rw [hz, ite_eq_left rfl, congrFun (ckSpatialDeriv_zero _) t] at this
  exact zero_ne_one this

end CliffordAnalysis
