/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.Coordinate
public import CliffordAnalysis.Hardy.MetricDirac

/-!
# Clifford differential forms in a metric dependent setting

[BDeSS06f, §3.1]: the algebra `Φ` of Clifford forms `F = ∑_A F_A dx^A`, the coefficients `F_A`
Clifford-valued functions on `ℝᵐ`, the basic differentials anticommuting among themselves and
commuting with the Clifford numbers. A form is the family of its coefficients
(`CliffordForm m = Finset (Fin m) → EuclideanPoint m → EuclideanCliffordAlgebra m`, the
coefficient calculus of `ClassicalAnalysis/Forms/Coordinate.lean`): `dxⁱ ∧` is `formWedge i`, the
contraction `∂_{xᵢ}⌋` is `formContract i`, and

* `formMul` — **the product of forms**, `(F G)_C = ∑_{A ⊆ C} ε(A, C ∖ A) F_A G_{C∖A}`, the sign
  `ε(A, B) = (−1)^{#{(a, b) ∈ A × B : b < a}}` (`shuffleSign`) of `dx^A dx^B = ε(A, B) dx^{A∪B}`;
  `formMul_formDx` — `dxⁱ F` is `formWedge i F`;
* `formExtDeriv` — **the exterior derivative** `d = ∑ⱼ dxʲ ∂ₓⱼ`, with the axioms (A1)–(A3)
  (`formExtDeriv_coordMul`, `formExtDeriv_formWedge`, `formExtDeriv_cliffordMul`) and
  `d² = 0` on `C²` forms (`formExtDeriv_formExtDeriv`);
* `formDiracContract` — `∂⌋ = ∑ⱼ eʲ ∂ₓⱼ⌋`; `formVectorContract`, `formDirectional`, `formLie` —
  `v⌋`, `v[·]` and the Lie derivative `𝓛_v = v⌋d + dv⌋` of a vector field `v = ∑ vʲ ∂ₓⱼ` with
  Clifford-valued components, `𝓛_v d = d𝓛_v` (`formLie_formExtDeriv`);
* `lerayForm` — **the Leray form** `L(x, dx) = E⌋dx^M = ∑ⱼ (−1)ʲ xʲ dx^{M∖{j}}` (indices from
  `0`), `dL = m dx^M` (`formExtDeriv_lerayForm`), `r dr L = r² dx^M`
  (`formMul_radiusOneForm_lerayForm`, `r dr = gⱼₖxᵏdxʲ` is `radiusOneForm`), homogeneous of
  degree `m` under dilations (`formDilate_lerayForm`);
* `sigmaForm` — **the sigma form** `σ(x, dx) = ∂⌋dx^M = ∑ⱼ (−1)ʲ eʲ dx^{M∖{j}}`, `dσ = 0`
  (`formExtDeriv_sigmaForm`), `xσ + σx = −2L` (`sigmaForm_anticomm`), `x • σ = −L`;
* `formOuter_sigmaForm` — **`n ∧ σ = ⟨n, dx⟩ τ`**, `⟨n, dx⟩ = gₖₗnᵏdxˡ`,
  `τ = ½ ∑ₜⱼ (eᵗ ∧ eʲ) ∂ₓₜ⌋∂ₓⱼ⌋dx^M` (`tauForm`): `n ∧ σ` vanishes where `⟨n, dx⟩` does, i.e. on
  a hypersurface with normal `n`; for `n = x`, `⟨x, dx⟩ = r dr` vanishes on the spheres;
* `formDx_mul_sigmaForm`, `sigmaForm_mul_formDx` — `dxʲσ = eʲdx^M`, `σdxʲ = (−1)^{m+1}eʲdx^M`;
  `formExtDeriv_sigmaForm_mul_apply` — `d(fσg) = ((f∂)g + f(∂g)) dx^M`, and (3.4)
  (`formExtDeriv_sigmaForm_mul_eq`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- **Clifford forms** on `ℝᵐ`: the family `A ↦ F_A` of the coefficients of `F = ∑_A F_A dx^A`. -/
abbrev CliffordForm (m : ℕ) := Finset (Fin m) → EuclideanPoint m → EuclideanCliffordAlgebra m

/-- **The basis form** `dx^A = dx^{i₁} ⋯ dx^{i_r}`, `A = {i₁ < ⋯ < i_r}`. -/
def formBasis (A : Finset (Fin m)) : CliffordForm m := Pi.single A fun _ => 1

/-- **The volume form** `dx^M = dx¹ ⋯ dxᵐ`. -/
def formVolume (m : ℕ) : CliffordForm m := formBasis univ

/-- **A function as a `0`-form.** -/
def formFun (f : EuclideanPoint m → EuclideanCliffordAlgebra m) : CliffordForm m := Pi.single ∅ f

/-- **A basic differential** `dxⁱ`. -/
def formDx (i : Fin m) : CliffordForm m := formBasis {i}

/-- **Left multiplication** of the coefficients by a Clifford-valued function, `a F`. -/
def formMulLeft (a : EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    CliffordForm m := fun A x => a x * F A x

/-- **Right multiplication** of the coefficients by a Clifford-valued function, `F a`. -/
def formMulRight (F : CliffordForm m) (a : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    CliffordForm m := fun A x => F A x * a x

/-- The sign `ε(A, B) = (−1)^{#{(a, b) ∈ A × B : b < a}}` of `dx^A dx^B = ε(A, B) dx^{A ∪ B}`
for disjoint `A`, `B`. -/
def shuffleSign (A B : Finset (Fin m)) : ℝ := (-1) ^ ((A ×ˢ B).filter fun p => p.2 < p.1).card

/-- **The product of Clifford forms**: `(F G)_C = ∑_{A ⊆ C} ε(A, C ∖ A) F_A G_{C ∖ A}`, the
Clifford numbers commuting with the differentials. -/
def formMul (F H : CliffordForm m) : CliffordForm m :=
  fun C x => ∑ A ∈ C.powerset, shuffleSign A (C \ A) • (F A x * H (C \ A) x)

theorem formBasis_apply (A B : Finset (Fin m)) (x : EuclideanPoint m) :
    formBasis A B x = if B = A then 1 else 0 := by
  by_cases h : B = A
  · subst h; simp [formBasis]
  · simp [formBasis, h]

theorem shuffleSign_empty_left (B : Finset (Fin m)) : shuffleSign ∅ B = 1 := by
  simp [shuffleSign]

theorem shuffleSign_empty_right (A : Finset (Fin m)) : shuffleSign A ∅ = 1 := by
  simp [shuffleSign]

theorem shuffleSign_singleton_left (i : Fin m) (B : Finset (Fin m)) :
    shuffleSign {i} B = wedgeSign i B := by
  rw [shuffleSign, wedgeSign]
  congr 1
  refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) fun b hb => ?_
  · simp only [mem_filter, mem_product, mem_singleton] at hp ⊢
    exact ⟨hp.1.2, hp.1.1 ▸ hp.2⟩
  · simp only [mem_filter, mem_product, mem_singleton] at hp hq
    exact Prod.ext (hp.1.1.trans hq.1.1.symm) h
  · simp only [mem_filter, mem_product, mem_singleton] at hb ⊢
    exact ⟨(i, b), ⟨⟨rfl, hb.1⟩, hb.2⟩, rfl⟩

theorem shuffleSign_singleton_right (A : Finset (Fin m)) (j : Fin m) :
    shuffleSign A {j} = (-1) ^ (A.filter fun a => j < a).card := by
  rw [shuffleSign]
  congr 1
  refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp q hq h => ?_) fun a ha => ?_
  · simp only [mem_filter, mem_product, mem_singleton] at hp ⊢
    exact ⟨hp.1.1, hp.1.2 ▸ hp.2⟩
  · simp only [mem_filter, mem_product, mem_singleton] at hp hq
    exact Prod.ext h (hp.1.2.trans hq.1.2.symm)
  · simp only [mem_filter, mem_product, mem_singleton] at ha ⊢
    exact ⟨(a, j), ⟨⟨ha.1, rfl⟩, ha.2⟩, rfl⟩

/-- **`f F`** for a `0`-form `f`: the product is left multiplication of the coefficients. -/
theorem formMul_formFun (f : EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    formMul (formFun f) F = formMulLeft f F := by
  funext C x
  rw [formMul, sum_eq_single ∅]
  · simp [formFun, formMulLeft, shuffleSign_empty_left]
  · intro A _ hA
    simp [formFun, hA]
  · intro h; exact absurd (empty_mem_powerset C) h

/-- **`F g`** for a `0`-form `g`: the product is right multiplication of the coefficients. -/
theorem formMul_formFun_right (F : CliffordForm m)
    (g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    formMul F (formFun g) = formMulRight F g := by
  funext C x
  rw [formMul, sum_eq_single C]
  · simp [formFun, formMulRight, shuffleSign_empty_right]
  · intro A hA hAC
    have : C \ A ≠ ∅ := by
      intro h
      exact hAC (subset_antisymm (mem_powerset.1 hA) (sdiff_eq_empty_iff_subset.1 h))
    simp [formFun, this]
  · intro h; exact absurd (mem_powerset_self C) h

/-- **`dxⁱ F = formWedge i F`**: the product with a basic differential on the left. -/
theorem formMul_formDx (i : Fin m) (F : CliffordForm m) :
    formMul (formDx i) F = formWedge i F := by
  funext C x
  rw [formMul, formWedge_apply]
  by_cases hi : i ∈ C
  · rw [sum_eq_single {i}]
    · have hsd : C \ {i} = C.erase i := sdiff_singleton_eq_erase i C
      simp only [formDx, formBasis_apply, ↓reduceIte, one_mul, hi, hsd,
        shuffleSign_singleton_left]
      rfl
    · intro A _ hA; simp [formDx, formBasis_apply, hA]
    · intro h; exact absurd (mem_powerset.2 (singleton_subset_iff.2 hi)) h
  · simp only [hi, ↓reduceIte]
    refine sum_eq_zero fun A hA => ?_
    have : A ≠ {i} := by
      rintro rfl; exact hi (singleton_subset_iff.1 (mem_powerset.1 hA))
    simp [formDx, formBasis_apply, this]

/-- **`F = ∑_A F_A dx^A`**. -/
theorem sum_formMul_formBasis (F : CliffordForm m) :
    ∑ A, formMul (formFun (F A)) (formBasis A) = F := by
  funext C x
  simp only [formMul_formFun, formMulLeft, formBasis_apply, Finset.sum_apply]
  rw [sum_eq_single C]
  · simp
  · intro A _ hA; simp [Ne.symm hA]
  · simp

/-! ## The exterior derivative -/

/-- The coefficientwise partial derivative `∂ₓⱼ F = ∑_A ∂ₓⱼ F_A dx^A`. -/
def formPartial (j : Fin m) (F : CliffordForm m) : CliffordForm m := fun A => smoothPartial j (F A)

/-- **The exterior derivative** `d = ∑ⱼ dxʲ ∂ₓⱼ`. -/
def formExtDeriv (F : CliffordForm m) : CliffordForm m := ∑ j, formWedge j (formPartial j F)

/-- A form is `C^k` when its coefficients are. -/
def FormContDiff (k : ℕ) (F : CliffordForm m) : Prop := ∀ A, CliffordContDiff k (F A)

theorem formExtDeriv_apply (F : CliffordForm m) (C : Finset (Fin m)) (x : EuclideanPoint m) :
    formExtDeriv F C x = ∑ j, if j ∈ C then
      wedgeSign j (C.erase j) • smoothPartial j (F (C.erase j)) x else 0 := by
  simp only [formExtDeriv, Finset.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [formWedge_apply]
  split_ifs <;> rfl

/-- **`d = ∂ₓⱼ dxʲ`**: `dF = ∑ⱼ dxʲ (∂ₓⱼ F)`. -/
theorem formExtDeriv_eq_sum_formMul (F : CliffordForm m) :
    formExtDeriv F = ∑ j, formMul (formDx j) (formPartial j F) := by
  simp only [formExtDeriv, formMul_formDx]

/-- **`dF = ∑_A ∑ⱼ ∂ₓⱼ F_A dxʲ dx^A`**. -/
theorem formExtDeriv_eq_sum_sum (F : CliffordForm m) :
    formExtDeriv F = ∑ A, ∑ j,
      formMul (formFun (smoothPartial j (F A))) (formMul (formDx j) (formBasis A)) := by
  rw [Finset.sum_comm, formExtDeriv]
  refine sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← sum_formMul_formBasis (formPartial j F)]
  rw [map_sum]
  refine sum_congr rfl fun A _ => ?_
  funext C x
  simp only [formMul_formFun, formMul_formDx, formMulLeft, formWedge_apply, formPartial]
  split_ifs <;> simp [formMulLeft]

/-- `formWedge i` commutes with a real-linear operation on the coefficients. -/
theorem formWedge_map {S T : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
    (L : S →ₗ[ℝ] T) (i : Fin m) (F : Finset (Fin m) → S) :
    formWedge i (fun A => L (F A)) = fun A => L (formWedge i F A) := by
  funext B
  rw [formWedge_apply, formWedge_apply]
  split_ifs <;> simp

/-- `∂ᵢ(c f) = c ∂ᵢ f` for a real constant `c`, with no differentiability hypothesis. -/
theorem smoothPartial_real_smul_fun (i : Fin m) (c : ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartial i (fun x => c • f x) = fun x => c • smoothPartial i f x := by
  funext x
  simp only [smoothPartial, map_smul]
  rw [← map_smul]
  congr 1
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [deriv_const_mul_field']

theorem formPartial_formWedge (j i : Fin m) (F : CliffordForm m) :
    formPartial j (formWedge i F) = formWedge i (formPartial j F) := by
  funext B
  simp only [formPartial, formWedge_apply]
  split_ifs
  · exact smoothPartial_real_smul_fun j _ _
  · exact smoothPartial_const j 0

/-- **(A1)** `d(xʲF) = dxʲ F + xʲ dF` for a `C¹` form. -/
theorem formExtDeriv_coordMul {F : CliffordForm m} (hF : FormContDiff 1 F) (j : Fin m) :
    formExtDeriv (fun A y => y j • F A y) =
      formMul (formDx j) F + fun A y => y j • formExtDeriv F A y := by
  funext C x
  rw [formMul_formDx, Pi.add_apply, Pi.add_apply, formExtDeriv_apply, formExtDeriv_apply,
    formWedge_apply, Finset.smul_sum]
  have h : ∀ k, (if k ∈ C then wedgeSign k (C.erase k) •
      smoothPartial k (fun y => y j • F (C.erase k) y) x else 0) =
      (if k = j ∧ k ∈ C then wedgeSign k (C.erase k) • F (C.erase k) x else 0) +
        x j • (if k ∈ C then wedgeSign k (C.erase k) • smoothPartial k (F (C.erase k)) x
          else 0) := fun k => by
    by_cases hk : k ∈ C
    · rw [smoothPartial_coord_smul_apply j k
        ((hF _).differentiable_cliffordCoordinates x)]
      by_cases hkj : k = j
      · subst hkj; simp [hk, standardBasisVector, smul_comm (x k)]
      · simp [hk, hkj, standardBasisVector, Ne.symm hkj, smul_comm (x j)]
    · simp [hk]
  simp only [h, sum_add_distrib]
  congr 1
  rw [sum_eq_single j]
  · by_cases hj : j ∈ C <;> simp [hj]
  · intro k _ hk; simp [hk]
  · simp

/-- `formContract i` commutes with a real-linear operation on the coefficients. -/
theorem formContract_map {S T : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T]
    [Module ℝ T] (L : S →ₗ[ℝ] T) (i : Fin m) (F : Finset (Fin m) → S) :
    formContract i (fun A => L (F A)) = fun A => L (formContract i F A) := by
  funext B
  rw [formContract_apply, formContract_apply]
  split_ifs <;> simp

/-- `dxⁱ dxʲ = −dxʲ dxⁱ` for all `i`, `j`. -/
theorem formWedge_mul_formWedge (i j : Fin m) :
    (formWedge i : Module.End ℝ (CliffordForm m)) * formWedge j =
      -(formWedge j * formWedge i) := by
  by_cases hij : i = j
  · subst hij; rw [formWedge_mul_self, neg_zero]
  · exact formWedge_anticomm hij

/-- **(A2)** `d(dxʲ F) = −dxʲ dF`. -/
theorem formExtDeriv_formWedge (j : Fin m) (F : CliffordForm m) :
    formExtDeriv (formWedge j F) = -formWedge j (formExtDeriv F) := by
  simp only [formExtDeriv, formPartial_formWedge, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_apply_eq_comp, formWedge_mul_formWedge, LinearMap.neg_apply, mul_apply_eq_comp]

/-- The constant function `a` as a coefficient multiplier. -/
def constMul (a : EuclideanCliffordAlgebra m) :
    (EuclideanPoint m → EuclideanCliffordAlgebra m) →ₗ[ℝ]
      EuclideanPoint m → EuclideanCliffordAlgebra m :=
  LinearMap.compLeft (LinearMap.mulLeft ℝ a) (EuclideanPoint m)

theorem formMulLeft_const_eq (a : EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    formMulLeft (fun _ => a) F = fun A => constMul a (F A) := rfl

/-- **(A3)** `d(eⱼ F) = eⱼ dF` (any constant Clifford number) for a `C¹` form. -/
theorem formExtDeriv_cliffordMul {F : CliffordForm m} (hF : FormContDiff 1 F)
    (a : EuclideanCliffordAlgebra m) :
    formExtDeriv (formMulLeft (fun _ => a) F) = formMulLeft (fun _ => a) (formExtDeriv F) := by
  have h : ∀ j, formPartial j (fun A => constMul a (F A)) =
      fun A => constMul a (formPartial j F A) := fun j => by
    funext A
    exact smoothPartial_clifford_smul_of_cliffordContDiff j (hF A) a
  rw [formMulLeft_const_eq, formMulLeft_const_eq]
  funext A
  simp only [formExtDeriv, Finset.sum_apply, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h j, formWedge_map]

theorem cliffordContDiff_real_smul {k : ℕ} (c : ℝ)
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} (hf : CliffordContDiff k f) :
    CliffordContDiff k fun x => c • f x := by
  have h : (fun x => euclideanCliffordCoordinateEquiv m (c • f x)) =
      fun x => c • euclideanCliffordCoordinateEquiv m (f x) := by
    funext x; exact map_smul _ _ _
  show ContDiff ℝ k _
  rw [h]
  exact (hf : ContDiff ℝ k _).const_smul c

theorem cliffordContDiff_zero_fun (k : ℕ) :
    CliffordContDiff k (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) :=
  cliffordContDiff_const k 0

theorem FormContDiff.formWedge {k : ℕ} {F : CliffordForm m} (hF : FormContDiff k F)
    (i : Fin m) : FormContDiff k (formWedge i F) := fun B => by
  rw [formWedge_apply]
  split_ifs
  · exact cliffordContDiff_real_smul _ (hF _)
  · exact cliffordContDiff_zero_fun k

theorem FormContDiff.formContract {k : ℕ} {F : CliffordForm m} (hF : FormContDiff k F)
    (i : Fin m) : FormContDiff k (formContract i F) := fun B => by
  rw [formContract_apply]
  split_ifs
  · exact cliffordContDiff_zero_fun k
  · exact cliffordContDiff_real_smul _ (hF _)

theorem FormContDiff.formPartial {k : ℕ} {F : CliffordForm m} (hF : FormContDiff (k + 1) F)
    (j : Fin m) : FormContDiff k (formPartial j F) := fun A => (hF A).smoothPartial j

theorem FormContDiff.sum {k : ℕ} {ι : Type*} (s : Finset ι) {F : ι → CliffordForm m}
    (hF : ∀ i ∈ s, FormContDiff k (F i)) : FormContDiff k (∑ i ∈ s, F i) := fun A => by
  have h : (∑ i ∈ s, F i) A = fun x => ∑ i ∈ s, F i A x := by
    funext x; simp [Finset.sum_apply]
  rw [h]
  exact CliffordContDiff.sum s fun i hi => hF i hi A

theorem FormContDiff.add {k : ℕ} {F H : CliffordForm m} (hF : FormContDiff k F)
    (hH : FormContDiff k H) : FormContDiff k (F + H) := fun A => (hF A).add (hH A)

theorem FormContDiff.formExtDeriv {k : ℕ} {F : CliffordForm m} (hF : FormContDiff (k + 1) F) :
    FormContDiff k (formExtDeriv F) :=
  FormContDiff.sum _ fun j _ => (hF.formPartial j).formWedge j

theorem formPartial_sum (j : Fin m) {ι : Type*} (s : Finset ι) {F : ι → CliffordForm m}
    (hF : ∀ i ∈ s, FormContDiff 1 (F i)) :
    formPartial j (∑ i ∈ s, F i) = ∑ i ∈ s, formPartial j (F i) := by
  funext A x
  have h : (∑ i ∈ s, F i) A = fun x => ∑ i ∈ s, F i A x := by
    funext x; simp [Finset.sum_apply]
  simp only [formPartial, h, Finset.sum_apply]
  rw [smoothPartial_sum_of_cliffordContDiff j s fun i hi => hF i hi A]

theorem formPartial_add (j : Fin m) {F H : CliffordForm m} (hF : FormContDiff 1 F)
    (hH : FormContDiff 1 H) : formPartial j (F + H) = formPartial j F + formPartial j H := by
  funext A x
  exact congrFun (smoothPartial_add_of_cliffordContDiff j (hF A) (hH A)) x

/-- `d(F + H) = dF + dH` for `C¹` forms. -/
theorem formExtDeriv_add {F H : CliffordForm m} (hF : FormContDiff 1 F)
    (hH : FormContDiff 1 H) : formExtDeriv (F + H) = formExtDeriv F + formExtDeriv H := by
  simp only [formExtDeriv, formPartial_add _ hF hH, map_add, sum_add_distrib]

/-- A family `X` symmetric in `(k, j)` is annihilated by `∑ₖⱼ dxᵏ dxʲ`. -/
theorem sum_formWedge_formWedge_of_symm (X : Fin m → Fin m → CliffordForm m)
    (hX : ∀ k j, X k j = X j k) : ∑ k, ∑ j, formWedge k (formWedge j (X k j)) = 0 := by
  set S := ∑ k, ∑ j, formWedge k (formWedge j (X k j)) with hS
  have h : S = -S := by
    rw [hS]
    nth_rewrite 1 [Finset.sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [hX, ← mul_apply_eq_comp, formWedge_mul_formWedge, LinearMap.neg_apply,
      mul_apply_eq_comp]
  have h2 : (2 : ℝ) • S = 0 := by rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel S
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **`d² = 0`** on `C²` forms. -/
theorem formExtDeriv_formExtDeriv {F : CliffordForm m} (hF : FormContDiff 2 F) :
    formExtDeriv (formExtDeriv F) = 0 := by
  have h1 : ∀ j, FormContDiff 1 (formWedge j (formPartial j F)) := fun j =>
    (hF.formPartial j).formWedge j
  have h2 : ∀ k, formPartial k (formExtDeriv F) =
      ∑ j, formWedge j (formPartial k (formPartial j F)) := fun k => by
    rw [formExtDeriv, formPartial_sum k _ fun j _ => h1 j]
    simp only [formPartial_formWedge]
  rw [formExtDeriv]
  simp only [h2, map_sum]
  refine sum_formWedge_formWedge_of_symm (fun k j => formPartial k (formPartial j F)) ?_
  intro k j
  funext A
  exact smoothPartial_comm_of_cliffordContDiff k j (hF A)

/-! ## The contractions -/

/-- **(C1)** `∂ₓⱼ⌋(xᵏF) = xᵏ ∂ₓⱼ⌋F`. -/
theorem formContract_coordMul (j k : Fin m) (F : CliffordForm m) :
    formContract j (fun A y => y k • F A y) = fun A y => y k • formContract j F A y := by
  funext A y
  rw [formContract_apply, formContract_apply]
  split_ifs
  · simp
  · simp [smul_comm (y k)]

/-- **(C2)** `∂ₓⱼ⌋(dxᵏF) = δⱼᵏ F − dxᵏ ∂ₓⱼ⌋F`. -/
theorem formContract_formWedge (j k : Fin m) (F : CliffordForm m) :
    formContract j (formWedge k F) =
      (if j = k then F else 0) - formWedge k (formContract j F) := by
  have h := congrArg (fun T : Module.End ℝ (CliffordForm m) => T F)
    (formContract_mul_formWedge_add (S := EuclideanPoint m → EuclideanCliffordAlgebra m) j k)
  simp only [LinearMap.add_apply, mul_apply_eq_comp] at h
  rw [eq_sub_iff_add_eq, h]
  split_ifs <;> rfl

/-- **The Dirac contraction** `∂⌋ = ∑ⱼ eʲ ∂ₓⱼ⌋`. -/
def formDiracContract (G : Matrix (Fin m) (Fin m) ℝ) (F : CliffordForm m) : CliffordForm m :=
  ∑ j, formMulLeft (fun _ => metricDualBasis G j) (formContract j F)

/-! ## Vector fields, the directional and the Lie derivative -/

/-- **The directional derivative** `v[F] = vʲ ∂ₓⱼ[F]` along the vector field `v = vʲ ∂ₓⱼ`, its
components Clifford-valued. -/
def formDirectional (v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m)
    (F : CliffordForm m) : CliffordForm m :=
  ∑ j, formMulLeft (v j) (formPartial j F)

/-- `v[F] = ∑_A v[F_A] dx^A`. -/
theorem formDirectional_eq_sum (v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m)
    (F : CliffordForm m) :
    formDirectional v F = ∑ A, formMul (formFun fun x => ∑ j, v j x * smoothPartial j (F A) x)
      (formBasis A) := by
  funext C x
  simp only [formDirectional, formMul_formFun, formMulLeft, formBasis_apply, Finset.sum_apply,
    formPartial]
  rw [sum_eq_single C]
  · simp
  · intro A _ hA; simp [Ne.symm hA]
  · simp

/-- **The contraction** `v⌋F = vʲ ∂ₓⱼ⌋F`. -/
def formVectorContract (v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m)
    (F : CliffordForm m) : CliffordForm m :=
  ∑ j, formMulLeft (v j) (formContract j F)

/-- **The Lie derivative** `𝓛_v F = (v⌋d + dv⌋)F`. -/
def formLie (v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    CliffordForm m :=
  formVectorContract v (formExtDeriv F) + formExtDeriv (formVectorContract v F)

theorem cliffordContDiff_mul {k : ℕ} {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : CliffordContDiff k f) (hg : CliffordContDiff k g) :
    CliffordContDiff k fun x => f x * g x := by
  have h : (fun x => euclideanCliffordCoordinateEquiv m (f x * g x)) =
      fun x => cliffordMulCoord m (euclideanCliffordCoordinateEquiv m (f x))
        (euclideanCliffordCoordinateEquiv m (g x)) := by
    funext x; rw [cliffordMulCoord_apply]
  have hf' : ContDiff ℝ k fun x => euclideanCliffordCoordinateEquiv m (f x) := hf
  have hg' : ContDiff ℝ k fun x => euclideanCliffordCoordinateEquiv m (g x) := hg
  show ContDiff ℝ k _
  rw [h]
  exact ((cliffordMulCoord m).contDiff.comp hf').clm_apply hg'

theorem FormContDiff.formMulLeft {k : ℕ} {a : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (ha : CliffordContDiff k a) {F : CliffordForm m} (hF : FormContDiff k F) :
    FormContDiff k (formMulLeft a F) := fun A => cliffordContDiff_mul ha (hF A)

theorem FormContDiff.formVectorContract {k : ℕ}
    {v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hv : ∀ j, CliffordContDiff k (v j)) {F : CliffordForm m} (hF : FormContDiff k F) :
    FormContDiff k (formVectorContract v F) :=
  FormContDiff.sum _ fun j _ => (hF.formContract j).formMulLeft (hv j)

/-- **`𝓛_v d = d 𝓛_v`**, for `v` and `F` of class `C³` (`d²` applied to `C²` forms). -/
theorem formLie_formExtDeriv {v : Fin m → EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hv : ∀ j, CliffordContDiff 3 (v j)) {F : CliffordForm m} (hF : FormContDiff 3 F) :
    formLie v (formExtDeriv F) = formExtDeriv (formLie v F) := by
  have hF2 : FormContDiff 2 F := fun A => (hF A).of_le (by norm_num)
  have hdF : FormContDiff 2 (formExtDeriv F) := hF.formExtDeriv
  have hvF : FormContDiff 3 (formVectorContract v F) := FormContDiff.formVectorContract hv hF
  have hv2 : ∀ j, CliffordContDiff 2 (v j) := fun j => (hv j).of_le (by norm_num)
  have h1 : FormContDiff 1 (formVectorContract v (formExtDeriv F)) := fun A =>
    ((FormContDiff.formVectorContract hv2 hdF) A).of_le (by norm_num)
  have h2 : FormContDiff 1 (formExtDeriv (formVectorContract v F)) := fun A =>
    ((hvF.formExtDeriv : FormContDiff 2 _) A).of_le (by norm_num)
  rw [formLie, formLie, formExtDeriv_formExtDeriv hF2, formExtDeriv_add h1 h2,
    formExtDeriv_formExtDeriv (fun A => (hvF A).of_le (by norm_num))]
  funext A x
  simp [formVectorContract, formMulLeft]

/-! ## Scalar functions as coefficient multipliers -/

/-- Multiplication of a coefficient by a real function, as a linear map. -/
def funSmul (c : EuclideanPoint m → ℝ) :
    (EuclideanPoint m → EuclideanCliffordAlgebra m) →ₗ[ℝ]
      EuclideanPoint m → EuclideanCliffordAlgebra m where
  toFun f y := c y • f y
  map_add' f g := by funext y; simp [smul_add]
  map_smul' a f := by funext y; simp [smul_comm (c y) a]

/-- **`c F`** for a real-valued function `c`. -/
def formSmulFun (c : EuclideanPoint m → ℝ) (F : CliffordForm m) : CliffordForm m :=
  fun A => funSmul c (F A)

theorem formSmulFun_apply (c : EuclideanPoint m → ℝ) (F : CliffordForm m) (A : Finset (Fin m))
    (y : EuclideanPoint m) : formSmulFun c F A y = c y • F A y := rfl

theorem formWedge_formSmulFun (i : Fin m) (c : EuclideanPoint m → ℝ) (F : CliffordForm m) :
    formWedge i (formSmulFun c F) = formSmulFun c (formWedge i F) :=
  formWedge_map (funSmul c) i F

theorem formContract_formSmulFun (i : Fin m) (c : EuclideanPoint m → ℝ) (F : CliffordForm m) :
    formContract i (formSmulFun c F) = formSmulFun c (formContract i F) :=
  formContract_map (funSmul c) i F

theorem formWedge_formMulLeft_const (i : Fin m) (a : EuclideanCliffordAlgebra m)
    (F : CliffordForm m) :
    formWedge i (formMulLeft (fun _ => a) F) = formMulLeft (fun _ => a) (formWedge i F) :=
  formWedge_map (constMul a) i F

theorem formContract_formMulLeft_const (i : Fin m) (a : EuclideanCliffordAlgebra m)
    (F : CliffordForm m) :
    formContract i (formMulLeft (fun _ => a) F) = formMulLeft (fun _ => a) (formContract i F) :=
  formContract_map (constMul a) i F

theorem formPartial_formContract (j i : Fin m) (F : CliffordForm m) :
    formPartial j (formContract i F) = formContract i (formPartial j F) := by
  funext B
  simp only [formPartial, formContract_apply]
  split_ifs
  · exact smoothPartial_const j 0
  · exact smoothPartial_real_smul_fun j _ _

/-! ## Constant forms, the volume form -/

theorem formBasis_eq_const (A B : Finset (Fin m)) :
    formBasis A B = fun _ => if B = A then 1 else 0 := by
  funext x; exact formBasis_apply A B x

/-- A form with constant coefficients is closed. -/
theorem formExtDeriv_const (c : Finset (Fin m) → EuclideanCliffordAlgebra m) :
    formExtDeriv (fun A (_ : EuclideanPoint m) => c A) = 0 := by
  have h : ∀ j, formPartial j (fun A (_ : EuclideanPoint m) => c A) = 0 := fun j => by
    funext A; exact smoothPartial_const j (c A)
  simp [formExtDeriv, h]

/-- `ε(j, M ∖ {j}) = (−1)ʲ`, indices from `0`. -/
theorem wedgeSign_univ_erase (j : Fin m) : wedgeSign j (univ.erase j) = (-1) ^ (j : ℕ) := by
  rw [wedgeSign]
  congr 1
  have : (univ.erase j).filter (· < j) = Iio j := by
    ext a; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Iio]
    exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
  rw [this, Fin.card_Iio]

theorem insert_eq_univ_iff {j : Fin m} {A : Finset (Fin m)} (hj : j ∉ A) :
    insert j A = univ ↔ A = univ.erase j := by
  constructor
  · intro h; rw [← h, erase_insert hj]
  · intro h; rw [h, insert_erase (mem_univ j)]

/-- **`∂ₓⱼ⌋dx^M = (−1)ʲ dx^{M∖{j}}`**. -/
theorem formContract_formVolume_apply (j : Fin m) (A : Finset (Fin m)) (x : EuclideanPoint m) :
    formContract j (formVolume m) A x =
      if A = univ.erase j then ((-1) ^ (j : ℕ) : ℝ) • (1 : EuclideanCliffordAlgebra m)
      else 0 := by
  rw [formContract_apply]
  by_cases hj : j ∈ A
  · have : A ≠ univ.erase j := by rintro rfl; exact notMem_erase j _ hj
    simp [hj, this]
  · have h2 := insert_eq_univ_iff hj
    simp only [hj, ↓reduceIte, Pi.smul_apply, formVolume, formBasis_apply]
    by_cases h : A = univ.erase j
    · simp only [h, insert_erase (mem_univ j), ↓reduceIte]
      rw [wedgeSign_univ_erase]
    · have h3 : insert j A ≠ univ := fun h' => h (h2.1 h')
      simp only [h3, h, ↓reduceIte, smul_zero]

theorem formContract_formVolume_eq_const (j : Fin m) :
    formContract j (formVolume m) = fun A _ => formContract j (formVolume m) A 0 := by
  funext A x
  rw [formContract_formVolume_apply, formContract_formVolume_apply]

theorem formContractVolume_formContDiff (k : ℕ) (j : Fin m) :
    FormContDiff k (formContract j (formVolume m)) := by
  rw [formContract_formVolume_eq_const]
  exact fun A => cliffordContDiff_const k _

theorem formExtDeriv_formContract_formVolume (j : Fin m) :
    formExtDeriv (formContract j (formVolume m)) = 0 := by
  rw [formContract_formVolume_eq_const]; exact formExtDeriv_const _

theorem formWedge_formVolume (i : Fin m) : formWedge i (formVolume m) = 0 := by
  funext B x
  rw [formWedge_apply]
  split_ifs with h1
  · have : B.erase i ≠ univ := fun h => notMem_erase i B (h ▸ mem_univ i)
    simp [formVolume, formBasis_apply, this]
  · rfl

/-! ## The Leray form -/

/-- **The Euler contraction** `E⌋ = xʲ ∂ₓⱼ⌋`. -/
def formEulerContract (F : CliffordForm m) : CliffordForm m :=
  ∑ j, formSmulFun (fun y => y j) (formContract j F)

/-- **The Leray form** `L(x, dx) = E⌋dx^M`. -/
def lerayForm (m : ℕ) : CliffordForm m := formEulerContract (formVolume m)

/-- **`L(x, dx) = ∑ⱼ (−1)ʲ xʲ dx^{M∖{j}}`**, indices from `0` (the paper's `(−1)^{j+1}`, indices
from `1`). -/
theorem lerayForm_apply (A : Finset (Fin m)) (x : EuclideanPoint m) :
    lerayForm m A x = ∑ j, if A = univ.erase j then ((-1) ^ (j : ℕ) * x j) • 1 else 0 := by
  simp only [lerayForm, formEulerContract, Finset.sum_apply, formSmulFun_apply,
    formContract_formVolume_apply]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [smul_smul, mul_comm]

theorem formExtDeriv_sum {ι : Type*} (s : Finset ι) {F : ι → CliffordForm m}
    (hF : ∀ i ∈ s, FormContDiff 1 (F i)) :
    formExtDeriv (∑ i ∈ s, F i) = ∑ i ∈ s, formExtDeriv (F i) := by
  simp only [formExtDeriv, formPartial_sum _ s hF, map_sum]
  exact sum_comm

theorem formWedge_formContract_formVolume (j l : Fin m) :
    formWedge l (formContract j (formVolume m)) = if j = l then formVolume m else 0 := by
  have := congrArg (fun T : Module.End ℝ (CliffordForm m) => T (formVolume m))
    (formContract_mul_formWedge_add (S := EuclideanPoint m → EuclideanCliffordAlgebra m) j l)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, formWedge_formVolume, map_zero,
    zero_add] at this
  rw [this]; split_ifs <;> rfl

theorem coordSmul_formContDiff (k : ℕ) (j : Fin m) (c : EuclideanCliffordAlgebra m) :
    CliffordContDiff k fun y : EuclideanPoint m => y j • c := by
  have h : ContDiff ℝ k ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) j).smulRight
      (euclideanCliffordCoordinateEquiv m c)) := ContinuousLinearMap.contDiff _
  unfold CliffordContDiff
  convert h using 1
  funext y
  rw [ContinuousLinearMap.smulRight_apply, map_smul]
  rfl

/-- **Proposition 3.2 (i)**: `dL(x, dx) = m dx^M`. -/
theorem formExtDeriv_lerayForm : formExtDeriv (lerayForm m) = (m : ℝ) • formVolume m := by
  have hterm : ∀ j, FormContDiff 1
      (formSmulFun (fun y => y j) (formContract j (formVolume m))) := fun j A => by
    have hA : formSmulFun (fun y => y j) (formContract j (formVolume m)) A =
        fun y => y j • formContract j (formVolume m) A 0 := by
      funext y
      rw [formSmulFun_apply, formContract_formVolume_apply, formContract_formVolume_apply]
    rw [hA]
    exact coordSmul_formContDiff 1 j _
  rw [lerayForm, formEulerContract, formExtDeriv_sum _ fun j _ => hterm j]
  have h1 : ∀ j, formExtDeriv (formSmulFun (fun y => y j) (formContract j (formVolume m))) =
      formVolume m := fun j => by
    have h := formExtDeriv_coordMul (formContractVolume_formContDiff 1 j) j
    rw [formMul_formDx, formExtDeriv_formContract_formVolume,
      formWedge_formContract_formVolume] at h
    simp only [↓reduceIte] at h
    have h' : formSmulFun (fun y => y j) (formContract j (formVolume m)) =
        fun A y => y j • formContract j (formVolume m) A y := rfl
    rw [h', h]
    funext A y; simp
  simp only [h1, sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
/-! ## Products of forms: linearity -/

theorem formMul_add_left (F F' H : CliffordForm m) :
    formMul (F + F') H = formMul F H + formMul F' H := by
  funext C x
  simp [formMul, add_mul, smul_add, sum_add_distrib]

theorem formMul_sum_left {ι : Type*} (s : Finset ι) (F : ι → CliffordForm m)
    (H : CliffordForm m) : formMul (∑ i ∈ s, F i) H = ∑ i ∈ s, formMul (F i) H := by
  classical
  induction s using Finset.induction with
  | empty => funext C x; simp [formMul]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, formMul_add_left, ih]

theorem formMul_add_right (F H H' : CliffordForm m) :
    formMul F (H + H') = formMul F H + formMul F H' := by
  funext C x
  simp [formMul, mul_add, smul_add, sum_add_distrib]

theorem formMul_sum_right {ι : Type*} (s : Finset ι) (F : CliffordForm m)
    (H : ι → CliffordForm m) : formMul F (∑ i ∈ s, H i) = ∑ i ∈ s, formMul F (H i) := by
  classical
  induction s using Finset.induction with
  | empty => funext C x; simp [formMul]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, formMul_add_right, ih]

theorem formMul_formSmulFun_left (c : EuclideanPoint m → ℝ) (F H : CliffordForm m) :
    formMul (formSmulFun c F) H = formSmulFun c (formMul F H) := by
  funext C x
  simp [formMul, formSmulFun_apply, Finset.smul_sum, smul_comm (c x)]

theorem formMul_formMulLeft (a : EuclideanPoint m → EuclideanCliffordAlgebra m)
    (F H : CliffordForm m) : formMul (formMulLeft a F) H = formMulLeft a (formMul F H) := by
  funext C x
  simp [formMul, formMulLeft, mul_assoc, Finset.mul_sum]

theorem formMul_formMulRight (F H : CliffordForm m)
    (a : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    formMul F (formMulRight H a) = formMulRight (formMul F H) a := by
  funext C x
  simp [formMul, formMulRight, mul_assoc, Finset.sum_mul]

/-- The product at `x` depends only on the values of the factors at `x`. -/
theorem formMul_congr_left {F F' : CliffordForm m} (H : CliffordForm m) {x : EuclideanPoint m}
    (h : ∀ A, F A x = F' A x) (C : Finset (Fin m)) : formMul F H C x = formMul F' H C x := by
  simp [formMul, h]

/-! ## The radius form `r dr` -/

/-- **The `1`-form `⟨n, dx⟩ = ∑ₖₗ gₖₗ nᵏ dxˡ`** of a vector field `n`. -/
def metricOneForm (G : Matrix (Fin m) (Fin m) ℝ) (n : EuclideanPoint m → Fin m → ℝ) :
    CliffordForm m :=
  ∑ l, formSmulFun (fun y => (G *ᵥ n y) l) (formDx l)

/-- **`r dr = gⱼₖ xᵏ dxʲ = ⟨x, dx⟩`**. -/
def radiusOneForm (G : Matrix (Fin m) (Fin m) ℝ) : CliffordForm m := metricOneForm G id

theorem formWedge_lerayForm (l : Fin m) :
    formWedge l (lerayForm m) = formSmulFun (fun y => y l) (formVolume m) := by
  rw [lerayForm, formEulerContract, map_sum]
  simp only [formWedge_formSmulFun]
  funext A y
  simp only [Finset.sum_apply, formSmulFun_apply, formWedge_formContract_formVolume]
  rw [sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-- **Proposition 3.2 (ii)**: `r dr L(x, dx) = r² dx^M`, `r² = gⱼₖxʲxᵏ`. -/
theorem formMul_radiusOneForm_lerayForm (G : Matrix (Fin m) (Fin m) ℝ) :
    formMul (radiusOneForm G) (lerayForm m) = formSmulFun (metricSq G) (formVolume m) := by
  simp only [radiusOneForm, metricOneForm, formMul_sum_left, formMul_formSmulFun_left,
    formMul_formDx, formWedge_lerayForm]
  funext A y
  simp only [Finset.sum_apply, formSmulFun_apply, smul_smul, ← sum_smul]
  congr 1
  simp [metricSq, dotProduct, mul_comm]

theorem formMul_formSmulFun_right (c : EuclideanPoint m → ℝ) (F H : CliffordForm m) :
    formMul F (formSmulFun c H) = formSmulFun c (formMul F H) := by
  funext C x
  simp [formMul, formSmulFun_apply, Finset.smul_sum, smul_comm (c x)]

/-! ## The Leray form under dilations -/

/-- **The pull-back of a form under the dilation `x ↦ λx`**: `F(λx, d(λx)) = ∑_A λ^{|A|} F_A(λx)
dx^A`, `λ` a real constant. -/
def formDilate (l : ℝ) (F : CliffordForm m) : CliffordForm m :=
  fun A y => (l ^ A.card) • F A (l • y)

/-- **The Leray form is homogeneous of degree `m`**: `L(λx, d(λx)) = λᵐ L(x, dx)`. -/
theorem formDilate_lerayForm (l : ℝ) : formDilate l (lerayForm m) = l ^ m • lerayForm m := by
  funext A y
  simp only [formDilate, lerayForm_apply, Pi.smul_apply, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs with h
  · subst h
    have hp : l ^ (univ.erase j).card * l = l ^ m := by
      rw [← pow_succ, card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin,
        Nat.sub_add_cancel (Fin.pos j)]
    rw [smul_smul, smul_smul, ← hp]
    congr 1
    simp only [smul_eq_mul]
    ring
  · simp

/-! ## The sigma form -/

/-- **The sigma form** `σ(x, dx) = ∂⌋dx^M`. -/
def sigmaForm (G : Matrix (Fin m) (Fin m) ℝ) : CliffordForm m :=
  formDiracContract G (formVolume m)

/-- **`σ(x, dx) = ∑ⱼ (−1)ʲ eʲ dx^{M∖{j}}`**, indices from `0`. -/
theorem sigmaForm_apply (G : Matrix (Fin m) (Fin m) ℝ) (A : Finset (Fin m))
    (x : EuclideanPoint m) :
    sigmaForm G A x = ∑ j, if A = univ.erase j then ((-1) ^ (j : ℕ) : ℝ) • metricDualBasis G j
      else 0 := by
  simp only [sigmaForm, formDiracContract, Finset.sum_apply, formMulLeft,
    formContract_formVolume_apply]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Lemma 3.3**: `dσ(x, dx) = 0`. -/
theorem formExtDeriv_sigmaForm (G : Matrix (Fin m) (Fin m) ℝ) :
    formExtDeriv (sigmaForm G) = 0 := by
  have h : sigmaForm G = fun A (_ : EuclideanPoint m) => sigmaForm G A 0 := by
    funext A x; rw [sigmaForm_apply, sigmaForm_apply]
  rw [h]; exact formExtDeriv_const _

/-- `x eʲ + eʲ x = −2xʲ`. -/
theorem metricVector_mul_metricDualBasis_add {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (x : Fin m → ℝ) (j : Fin m) :
    metricVector G x * metricDualBasis G j + metricDualBasis G j * metricVector G x =
      algebraMap ℝ _ (-2 * x j) := by
  have hU : IsUnit G.det := hG.isUnit.map Matrix.detMonoidHom
  rw [metricDualBasis, metricVector_mul_add hG, metricInner, mulVec_mulVec,
    mul_nonsing_inv _ hU, one_mulVec]
  simp [dotProduct, Pi.single_apply]

/-- **Theorem 3.4**: `x σ(x, dx) + σ(x, dx) x = −2 L(x, dx)` in the whole of `ℝᵐ`. -/
theorem sigmaForm_anticomm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formMulLeft (metricVector G) (sigmaForm G) + formMulRight (sigmaForm G) (metricVector G) =
      (-2 : ℝ) • lerayForm m := by
  funext A x
  simp only [Pi.add_apply, formMulLeft, formMulRight, sigmaForm_apply, lerayForm_apply,
    Finset.mul_sum, Finset.sum_mul, ← sum_add_distrib, Pi.smul_apply, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, metricVector_mul_metricDualBasis_add hG,
      Algebra.algebraMap_eq_smul_one, smul_smul, smul_smul]
    congr 1; ring
  · simp

/-- **The inner product** `a • F = ½(aF + Fa)` of a Clifford vector field with a form. -/
def formDot (a : EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    CliffordForm m := (2 : ℝ)⁻¹ • (formMulLeft a F + formMulRight F a)

/-- **The outer product** `a ∧ F = ½(aF − Fa)` of a Clifford vector field with a form. -/
def formOuter (a : EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    CliffordForm m := (2 : ℝ)⁻¹ • (formMulLeft a F - formMulRight F a)

/-- **Remark 3.5**: `x • σ(x, dx) = −L(x, dx)`. -/
theorem formDot_sigmaForm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formDot (metricVector G) (sigmaForm G) = -lerayForm m := by
  rw [formDot, sigmaForm_anticomm hG, smul_smul]; norm_num

theorem formMulLeft_eq_formDot_add_formOuter
    (a : EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    formMulLeft a F = formDot a F + formOuter a F := by
  rw [formDot, formOuter, ← smul_add, add_add_sub_cancel, ← two_smul ℝ (formMulLeft a F),
    smul_smul]
  norm_num

theorem formMulRight_eq_formDot_sub_formOuter
    (a : EuclideanPoint m → EuclideanCliffordAlgebra m) (F : CliffordForm m) :
    formMulRight F a = formDot a F - formOuter a F := by
  rw [formDot, formOuter, ← smul_sub, add_sub_sub_cancel, ← two_smul ℝ (formMulRight F a),
    smul_smul]
  norm_num

/-! ## `n ∧ σ` -/

/-- The bivector `a ∧ b = ½(ab − ba)`. -/
def cliffordWedge (a b : EuclideanCliffordAlgebra m) : EuclideanCliffordAlgebra m :=
  (2 : ℝ)⁻¹ • (a * b - b * a)

theorem cliffordWedge_swap (a b : EuclideanCliffordAlgebra m) :
    cliffordWedge b a = -cliffordWedge a b := by
  rw [cliffordWedge, cliffordWedge, ← smul_neg, neg_sub]

theorem cliffordWedge_sum_smul_left (c : Fin m → ℝ) (a : Fin m → EuclideanCliffordAlgebra m)
    (b : EuclideanCliffordAlgebra m) :
    cliffordWedge (∑ t, c t • a t) b = ∑ t, c t • cliffordWedge (a t) b := by
  simp only [cliffordWedge, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← sum_sub_distrib, Finset.smul_sum, ← smul_sub, smul_comm (2 : ℝ)⁻¹]

/-- **The `(m − 2)`-form** `τ = ½ ∑ₜⱼ (eᵗ ∧ eʲ) ∂ₓₜ⌋∂ₓⱼ⌋dx^M`, with `n ∧ σ = ⟨n, dx⟩ τ`. -/
def tauForm (G : Matrix (Fin m) (Fin m) ℝ) : CliffordForm m :=
  (2 : ℝ)⁻¹ • ∑ t, ∑ j, formMulLeft (fun _ => cliffordWedge (metricDualBasis G t)
    (metricDualBasis G j)) (formContract t (formContract j (formVolume m)))

theorem formWedge_formContract_eq (l t : Fin m) (X : CliffordForm m) :
    formWedge l (formContract t X) =
      (if t = l then X else 0) - formContract t (formWedge l X) := by
  rw [formContract_formWedge, sub_sub_cancel]

theorem formWedge_formContract_formContract_formVolume (l t j : Fin m) :
    formWedge l (formContract t (formContract j (formVolume m))) =
      (if t = l then formContract j (formVolume m) else 0) -
        (if j = l then formContract t (formVolume m) else 0) := by
  rw [formWedge_formContract_eq, formWedge_formContract_formVolume]
  congr 1
  split_ifs <;> simp

theorem sum_sum_mul_ite_left {R : Type*} [Semiring R] (f : Fin m → Fin m → R) (a : Fin m → R)
    (l : Fin m) : ∑ t, ∑ j, f t j * (if t = l then a j else 0) = ∑ j, f l j * a j := by
  rw [sum_eq_single l]
  · simp
  · intro b _ hb; simp [hb]
  · simp

theorem sum_sum_mul_ite_right {R : Type*} [Semiring R] (f : Fin m → Fin m → R)
    (a : Fin m → R) (l : Fin m) :
    ∑ t, ∑ j, f t j * (if j = l then a t else 0) = ∑ t, f t l * a t := by
  refine sum_congr rfl fun t _ => ?_
  rw [sum_eq_single l]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- `dxˡ τ = ∑ⱼ (eˡ ∧ eʲ) ∂ₓⱼ⌋dx^M`. -/
theorem formWedge_tauForm_apply (G : Matrix (Fin m) (Fin m) ℝ) (l : Fin m)
    (A : Finset (Fin m)) (x : EuclideanPoint m) :
    formWedge l (tauForm G) A x = ∑ j, if A = univ.erase j then
      ((-1) ^ (j : ℕ) : ℝ) • cliffordWedge (metricDualBasis G l) (metricDualBasis G j) else 0 := by
  set w := fun t j => cliffordWedge (metricDualBasis G t) (metricDualBasis G j)
  set c := fun j => formContract j (formVolume m) A x
  have h1 : formWedge l (tauForm G) A x = (2 : ℝ)⁻¹ • ∑ t, ∑ j,
      w t j * ((if t = l then c j else 0) - (if j = l then c t else 0)) := by
    simp only [tauForm, map_smul, map_sum, formWedge_formMulLeft_const,
      formWedge_formContract_formContract_formVolume, Pi.smul_apply, Finset.sum_apply,
      formMulLeft, Pi.sub_apply, w, c]
    congr 1
    refine sum_congr rfl fun t _ => sum_congr rfl fun j _ => ?_
    congr 2 <;> split_ifs <;> rfl
  rw [h1]
  simp only [mul_sub, sum_sub_distrib, sum_sum_mul_ite_left, sum_sum_mul_ite_right]
  have hw : ∀ t, w t l * c t = -(w l t * c t) := fun t => by
    simp only [w]; rw [cliffordWedge_swap, neg_mul]
  simp only [hw, sum_neg_distrib, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num
  refine sum_congr rfl fun j _ => ?_
  simp only [c, w, formContract_formVolume_apply]
  split_ifs <;> simp

/-- `n = ∑ₜ (Gn)ₜ eᵗ`. -/
theorem metricVector_eq_sum_metricDualBasis {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (v : Fin m → ℝ) : metricVector G v = ∑ t, (G *ᵥ v) t • metricDualBasis G t := by
  rw [metricVector_eq_sum]
  simp only [metricBasis_eq_sum hG, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_smul]
  congr 1
  simp only [mulVec, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [hG.isHermitian.isSymm.apply k t, mul_comm]

theorem formOuter_sigmaForm_apply (G : Matrix (Fin m) (Fin m) ℝ)
    (n : EuclideanPoint m → EuclideanCliffordAlgebra m) (A : Finset (Fin m))
    (x : EuclideanPoint m) :
    formOuter n (sigmaForm G) A x = ∑ j, if A = univ.erase j then
      ((-1) ^ (j : ℕ) : ℝ) • cliffordWedge (n x) (metricDualBasis G j) else 0 := by
  simp only [formOuter, Pi.smul_apply, Pi.sub_apply, formMulLeft, formMulRight, sigmaForm_apply,
    Finset.mul_sum, Finset.sum_mul, ← sum_sub_distrib, Finset.smul_sum]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [cliffordWedge, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_comm (2 : ℝ)⁻¹]
  · simp

/-- **Proposition 3.6, (3.3)**: for a vector field `n`, `n ∧ σ(x, dx) = ⟨n, dx⟩ τ`, so `n ∧ σ`
vanishes wherever `⟨n, dx⟩ = ∑ₖₗ gₖₗ nᵏ dxˡ` does: on a hypersurface with normal `n` (3.2). -/
theorem formOuter_sigmaForm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (n : EuclideanPoint m → Fin m → ℝ) :
    formOuter (fun y => metricVector G (n y)) (sigmaForm G) =
      formMul (metricOneForm G n) (tauForm G) := by
  simp only [metricOneForm, formMul_sum_left, formMul_formSmulFun_left, formMul_formDx]
  funext A x
  simp only [formOuter_sigmaForm_apply, Finset.sum_apply, formSmulFun_apply,
    formWedge_tauForm_apply, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [smul_comm _ ((-1) ^ (j : ℕ) : ℝ), ← Finset.smul_sum]
    rw [metricVector_eq_sum_metricDualBasis hG, cliffordWedge_sum_smul_left]
  · simp

/-- **The sigma form along the surface normal**, (3.3): `n ∧ σ = ∑ₖ nᵏ ∑ₜⱼ (−1)ʲ gₖₜ eᵗ ∧ eʲ
dx^{M∖{j}}` (indices from `0`). -/
theorem formOuter_sigmaForm_expand {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    (n : Fin m → ℝ) (A : Finset (Fin m)) (x : EuclideanPoint m) :
    formOuter (fun _ => metricVector G n) (sigmaForm G) A x = ∑ j, if A = univ.erase j then
      ((-1) ^ (j : ℕ) : ℝ) • ∑ k, ∑ t, (n k * G k t) •
        cliffordWedge (metricDualBasis G t) (metricDualBasis G j) else 0 := by
  rw [formOuter_sigmaForm_apply]
  refine sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [metricVector_eq_sum_metricDualBasis hG, cliffordWedge_sum_smul_left,
      Finset.sum_comm (s := univ) (t := univ) (f := fun k t => (n k * G k t) •
        cliffordWedge (metricDualBasis G t) (metricDualBasis G j))]
    congr 1
    refine sum_congr rfl fun t _ => ?_
    simp only [mulVec, dotProduct, Finset.sum_smul]
    refine sum_congr rfl fun k _ => ?_
    rw [hG.isHermitian.isSymm.apply t k, mul_comm]
  · rfl

/-- **Corollary 3.7**: `x ∧ σ(x, dx) = r dr τ` in `ℝᵐ`; on the unit sphere, where `r dr = 0`,
`x ∧ σ(x, dx) = 0`. -/
theorem formOuter_metricVector_sigmaForm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formOuter (metricVector G) (sigmaForm G) = formMul (radiusOneForm G) (tauForm G) :=
  formOuter_sigmaForm hG id

/-- **Corollary 3.8**, first part: `x σ = −L + r dr τ` and `σ x = −L − r dr τ`; on the unit
sphere, where `r dr = 0`, `x σ = σ x = −L`. -/
theorem metricVector_mul_sigmaForm {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef) :
    formMulLeft (metricVector G) (sigmaForm G) =
        -lerayForm m + formMul (radiusOneForm G) (tauForm G) ∧
      formMulRight (sigmaForm G) (metricVector G) =
        -lerayForm m - formMul (radiusOneForm G) (tauForm G) := by
  rw [formMulLeft_eq_formDot_add_formOuter, formMulRight_eq_formDot_sub_formOuter,
    formDot_sigmaForm hG, formOuter_metricVector_sigmaForm hG]
  exact ⟨rfl, rfl⟩

/-- **Corollary 3.8**, second part: on the unit sphere `‖x‖ = 1`,
`σ = x L − x (r dr τ) = L x + (r dr τ) x`, i.e. `σ = xL = Lx` where `r dr = 0`. -/
theorem sigmaForm_eq_on_sphere {G : Matrix (Fin m) (Fin m) ℝ} (hG : G.PosDef)
    {x : EuclideanPoint m} (hx : metricSq G x = 1) (A : Finset (Fin m)) :
    sigmaForm G A x = metricVector G x * lerayForm m A x -
        metricVector G x * formMul (radiusOneForm G) (tauForm G) A x ∧
      sigmaForm G A x = lerayForm m A x * metricVector G x +
        formMul (radiusOneForm G) (tauForm G) A x * metricVector G x := by
  obtain ⟨h1, h2⟩ := metricVector_mul_sigmaForm hG
  have hsq : metricVector G x * metricVector G x = -1 := by
    rw [metricVector_mul_self hG, hx, map_neg, map_one]
  have e1 := congrFun (congrFun h1 A) x
  have e2 := congrFun (congrFun h2 A) x
  simp only [formMulLeft, formMulRight, Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at e1 e2
  constructor
  · have : metricVector G x * (metricVector G x * sigmaForm G A x) = -sigmaForm G A x := by
      rw [← mul_assoc, hsq, neg_one_mul]
    rw [e1, mul_add, mul_neg] at this
    rw [← neg_neg (sigmaForm G A x), ← this]
    abel
  · have : sigmaForm G A x * metricVector G x * metricVector G x = -sigmaForm G A x := by
      rw [mul_assoc, hsq, mul_neg_one]
    rw [e2, sub_mul, neg_mul] at this
    rw [← neg_neg (sigmaForm G A x), ← this]
    abel

/-! ## Products of `σ` with the basic differentials -/

/-- **`dxʲ σ(x, dx) = eʲ dx^M`**. -/
theorem formDx_mul_sigmaForm (G : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    formMul (formDx j) (sigmaForm G) =
      formMulLeft (fun _ => metricDualBasis G j) (formVolume m) := by
  rw [formMul_formDx, sigmaForm, formDiracContract, map_sum]
  simp only [formWedge_formMulLeft_const, formWedge_formContract_formVolume]
  rw [sum_eq_single j]
  · simp
  · intro k _ hk; funext A x; simp [hk, formMulLeft]
  · simp

theorem erase_eq_univ_erase_iff {C : Finset (Fin m)} {j k : Fin m} (hj : j ∈ C) :
    C.erase j = univ.erase k ↔ C = univ ∧ k = j := by
  constructor
  · intro h
    have hjk : j = k := by
      by_contra hne
      have : j ∈ univ.erase k := mem_erase.2 ⟨hne, mem_univ j⟩
      rw [← h] at this
      exact notMem_erase j C this
    subst hjk
    refine ⟨?_, rfl⟩
    rw [← insert_erase hj, h, insert_erase (mem_univ j)]
  · rintro ⟨rfl, rfl⟩; rfl

/-- **`σ(x, dx) dxʲ = (−1)^{m+1} eʲ dx^M`**. -/
theorem sigmaForm_mul_formDx (G : Matrix (Fin m) (Fin m) ℝ) (j : Fin m) :
    formMul (sigmaForm G) (formDx j) =
      ((-1) ^ (m + 1) : ℝ) • formMulLeft (fun _ => metricDualBasis G j) (formVolume m) := by
  funext C x
  simp only [formMul, Pi.smul_apply, formMulLeft, formVolume, formDx, formBasis_apply]
  by_cases hj : j ∈ C
  · rw [sum_eq_single (C.erase j)]
    · have hsd : C \ C.erase j = {j} := by
        ext a; simp only [mem_sdiff, mem_erase, mem_singleton]
        constructor
        · rintro ⟨h1, h2⟩; by_contra hne; exact h2 ⟨hne, h1⟩
        · rintro rfl; exact ⟨hj, fun h => h.1 rfl⟩
      rw [hsd, ite_eq_left (rfl), mul_one, sigmaForm_apply]
      by_cases hC : C = univ
      · subst hC
        rw [sum_eq_single j]
        · simp only [↓reduceIte, smul_smul, mul_one, shuffleSign_singleton_right]
          congr 1
          have : (univ.erase j).filter (fun a => j < a) = Ioi j := by
            ext a; simp only [mem_filter, mem_erase, mem_univ, and_true, mem_Ioi]
            exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
          rw [this, Fin.card_Ioi, ← pow_add]
          have hj' : (j : ℕ) < m := j.isLt
          rw [show m - 1 - (j : ℕ) + (j : ℕ) = m - 1 by omega]
          rw [show m + 1 = m - 1 + 2 by omega, pow_add]
          simp
        · intro k _ hk
          rw [ite_eq_right (fun h => hk ((erase_eq_univ_erase_iff (mem_univ j)).1 h).2)]
        · simp
      · rw [ite_eq_right (hC), mul_zero]
        rw [sum_eq_zero]
        · simp
        · intro k _
          rw [ite_eq_right (fun h => hC ((erase_eq_univ_erase_iff hj).1 h).1)]
    · intro A hA hAC
      have : C \ A ≠ {j} := by
        intro h
        apply hAC
        ext a
        simp only [mem_erase]
        constructor
        · intro ha
          refine ⟨fun hja => ?_, mem_powerset.1 hA ha⟩
          have : j ∈ C \ A := h ▸ mem_singleton_self j
          exact (mem_sdiff.1 this).2 (hja ▸ ha)
        · rintro ⟨hne, haC⟩
          by_contra haA
          have : a ∈ C \ A := mem_sdiff.2 ⟨haC, haA⟩
          rw [h, mem_singleton] at this
          exact hne this
      simp [this]
    · intro h; exact absurd (mem_powerset.2 (erase_subset j C)) h
  · have hC : C ≠ univ := fun h => hj (h ▸ mem_univ j)
    rw [ite_eq_right (hC), mul_zero, smul_zero]
    refine sum_eq_zero fun A hA => ?_
    have : C \ A ≠ {j} := by
      intro h
      have : j ∈ C \ A := h ▸ mem_singleton_self j
      exact hj (mem_sdiff.1 this).1
    simp [this]

/-! ## The exterior derivative of `fσg` -/

/-- **`df = ∑ⱼ ∂ₓⱼ f dxʲ`** for a function `f`. -/
theorem formExtDeriv_formFun (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    formExtDeriv (formFun f) = ∑ j, formMulRight (formDx j) (smoothPartial j f) := by
  funext C x
  simp only [formExtDeriv_apply, Finset.sum_apply, formMulRight, formDx, formBasis_apply]
  refine sum_congr rfl fun j _ => ?_
  by_cases hC : C = {j}
  · subst hC
    simp [formFun, wedgeSign]
  · rw [ite_eq_right (hC), zero_mul]
    split_ifs with hj
    · have : C.erase j ≠ ∅ := by
        intro h
        apply hC
        rw [← insert_erase hj, h]; rfl
      simp only [formFun, Pi.single_apply, this, ↓reduceIte]
      rw [show (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) = fun _ => 0 from rfl,
        smoothPartial_const]
      simp
    · rfl

/-- `∂ⱼ(f a g) = (∂ⱼf) a g + f a (∂ⱼg)` for a constant `a`. -/
theorem smoothPartial_mul_const_mul {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (j : Fin m)
    (a : EuclideanCliffordAlgebra m) :
    smoothPartial j (fun y => f y * a * g y) x =
      smoothPartial j f x * a * g x + f x * a * smoothPartial j g x := by
  have hc : DifferentiableAt ℝ (cliffordCoordinates fun _ : EuclideanPoint m => a) x :=
    differentiableAt_const _
  have hfa := differentiableAt_cliffordCoordinates_mul hf hc
  rw [smoothPartial_mul_apply j hfa hg, smoothPartial_mul_apply j hf hc]
  simp

/-- The coefficients of `f σ g`. -/
theorem sigmaForm_mul_apply (G : Matrix (Fin m) (Fin m) ℝ)
    (f g : EuclideanPoint m → EuclideanCliffordAlgebra m) (A : Finset (Fin m))
    (y : EuclideanPoint m) :
    formMulRight (formMulLeft f (sigmaForm G)) g A y = ∑ k, if A = univ.erase k then
      ((-1) ^ (k : ℕ) : ℝ) • (f y * metricDualBasis G k * g y) else 0 := by
  simp only [formMulRight, formMulLeft, sigmaForm_apply, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

/-- **`d(f σ g) = ((f∂)g + f(∂g)) dx^M`** at a point where `f` and `g` are differentiable. -/
theorem formExtDeriv_sigmaForm_mul_apply (G : Matrix (Fin m) (Fin m) ℝ)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (C : Finset (Fin m)) :
    formExtDeriv (formMulRight (formMulLeft f (sigmaForm G)) g) C x =
      formVolume m C x * ((∑ k, smoothPartial k f x * metricDualBasis G k) * g x +
        f x * metricDirac G g x) := by
  rw [formExtDeriv_apply]
  have hcoef : ∀ j ∈ C, formMulRight (formMulLeft f (sigmaForm G)) g (C.erase j) =
      if C = univ then fun y => ((-1) ^ (j : ℕ) : ℝ) • (f y * metricDualBasis G j * g y)
      else 0 := fun j hj => by
    funext y
    rw [sigmaForm_mul_apply]
    by_cases hC : C = univ
    · rw [ite_eq_left (hC), sum_eq_single j]
      · rw [ite_eq_left (((erase_eq_univ_erase_iff hj).2 ⟨hC, rfl⟩))]
      · intro k _ hk
        rw [ite_eq_right (fun h => hk ((erase_eq_univ_erase_iff hj).1 h).2)]
      · simp
    · rw [ite_eq_right (hC), Pi.zero_apply]
      exact sum_eq_zero fun k _ => ite_eq_right (fun h => hC ((erase_eq_univ_erase_iff hj).1 h).1)
  by_cases hC : C = univ
  · subst hC
    simp only [formVolume, formBasis_apply, ↓reduceIte, one_mul, metricDirac, Finset.sum_mul,
      Finset.mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [ite_eq_left (mem_univ j), hcoef j (mem_univ j), ite_eq_left rfl,
      smoothPartial_real_smul_fun]
    dsimp only
    rw [smoothPartial_mul_const_mul hf hg, wedgeSign_univ_erase, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul, mul_assoc (f x)]
  · simp only [formVolume, formBasis_apply, hC, ↓reduceIte, zero_mul]
    refine sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [hcoef j hj, ite_eq_right (hC),
        show (0 : EuclideanPoint m → EuclideanCliffordAlgebra m) = fun _ => 0 from rfl,
        smoothPartial_const, smul_zero]
    · rfl

/-- **(3.4)**, first line, and **`dxʲσ = eʲdx^M`**: `(df) σ = ∑ⱼ ∂ₓⱼ f eʲ dx^M`. -/
theorem formExtDeriv_formFun_mul_sigmaForm (G : Matrix (Fin m) (Fin m) ℝ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    formMul (formExtDeriv (formFun f)) (sigmaForm G) =
      formMulRight (formVolume m) fun x => ∑ j, smoothPartial j f x * metricDualBasis G j := by
  rw [formExtDeriv_formFun, formMul_sum_left]
  funext C x
  simp only [Finset.sum_apply, formMulRight, Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h : formMul (formMulRight (formDx j) (smoothPartial j f)) (sigmaForm G) C x =
      smoothPartial j f x * formMul (formDx j) (sigmaForm G) C x := by
    simp only [formMul, formMulRight, Finset.mul_sum, formDx, formBasis_apply]
    refine sum_congr rfl fun A _ => ?_
    split_ifs <;> simp
  rw [h, formDx_mul_sigmaForm]
  simp only [formMulLeft, formVolume, formBasis_apply]
  split_ifs <;> simp

/-- **(3.4)**: `σ dg = (−1)^{m+1} ∑ⱼ eʲ ∂ₓⱼ g dx^M`. -/
theorem sigmaForm_mul_formExtDeriv_formFun (G : Matrix (Fin m) (Fin m) ℝ)
    (g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    formMul (sigmaForm G) (formExtDeriv (formFun g)) = ((-1) ^ (m + 1) : ℝ) •
      formMulRight (formVolume m) fun x => metricDirac G g x := by
  rw [formExtDeriv_formFun, formMul_sum_right]
  simp only [formMul_formMulRight, sigmaForm_mul_formDx]
  funext C x
  simp only [Finset.sum_apply, formMulRight, Pi.smul_apply, formMulLeft, metricDirac,
    Finset.mul_sum, Finset.smul_sum, smul_mul_assoc]
  refine sum_congr rfl fun j _ => ?_
  simp only [formVolume, formBasis_apply]
  split_ifs <;> simp

/-- **(3.4)**: `d(f σ g) = (df σ) g + (−1)^{m−1} f σ dg`, both `((f∂)g + f(∂g)) dx^M`. -/
theorem formExtDeriv_sigmaForm_mul_eq (G : Matrix (Fin m) (Fin m) ℝ)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hg : DifferentiableAt ℝ (cliffordCoordinates g) x) (C : Finset (Fin m)) :
    formExtDeriv (formMulRight (formMulLeft f (sigmaForm G)) g) C x =
      formMulRight (formMul (formExtDeriv (formFun f)) (sigmaForm G)) g C x +
        ((-1) ^ (m - 1) : ℝ) •
          formMulLeft f (formMul (sigmaForm G) (formExtDeriv (formFun g))) C x := by
  rw [formExtDeriv_sigmaForm_mul_apply G hf hg, formExtDeriv_formFun_mul_sigmaForm,
    sigmaForm_mul_formExtDeriv_formFun]
  simp only [formMulRight, formMulLeft, Pi.smul_apply, mul_smul_comm, smul_smul, mul_add]
  rcases Nat.eq_zero_or_pos m with h | h
  · subst h; simp [metricDirac]
  have hm : ((-1) ^ (m - 1) * (-1) ^ (m + 1) : ℝ) = 1 := by
    rw [← pow_add, show m - 1 + (m + 1) = 2 * m by omega, pow_mul]; norm_num
  rw [hm, one_smul]
  simp only [formVolume, formBasis_apply]
  split_ifs <;> simp

end CliffordAnalysis
