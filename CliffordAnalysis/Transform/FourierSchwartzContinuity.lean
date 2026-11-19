/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FourierSchwartzAutomorphism

/-!
# Continuity of the hypercomplex Fourier transform on the rapidly decreasing functions

[BDS82, 5.1–5.2, p. 32; 30.2–30.3, p. 246; 30.4, p. 247; 30.7, pp. 247–248]. The topological
half of 30.4: the hypercomplex Fourier transform `F` (`boundaryFourier`) and its inverse `F⁻¹`
(`boundaryFourierInv`) are continuous on `S_(r)(ℝⁿ; A)` (`IsRapidlyDecreasing`) for the system of
seminorms of 5.2,
`p_k(w) = sup_{|α| ≤ k} sup_{s ≤ k} sup_x (1 + |x|²)ˢ |∂^α w(x)|₀` (`rapidlyDecreasingSeminorm`):
for every `k` there are `k'` and `C` with `p_k(Fw) ≤ C p_{k'}(w)` and `p_k(F⁻¹w) ≤ C p_{k'}(w)` for
all `w` (`exists_rapidlyDecreasingSeminorm_boundaryFourier_le`,
`exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le`). As `F` and `F⁻¹` are linear
(`boundaryFourier_sub`, `boundaryFourierInv_sub`), they are continuous: `p_k(w_m − w) → 0` for
all `k` gives `p_k(Fw_m − Fw) → 0` and `p_k(F⁻¹w_m − F⁻¹w) → 0` for all `k`, along any filter
(`tendsto_rapidlyDecreasingSeminorm_boundaryFourier_sub`,
`tendsto_rapidlyDecreasingSeminorm_boundaryFourierInv_sub`). With the bijection of
`Transform/FourierSchwartzAutomorphism.lean` this is "`F` is a topological automorphism of
`S_(r)(ℝⁿ; A)`".

The same estimates hold in the monomial form `sup |x^β ∂^α Fw| ≤ C ∑ sup |x^{β'} ∂^{α'} w|`
(`isSeminormBounded_boundaryFourier`, `isSeminormBounded_boundaryFourierInv`, with the predicate
`IsSeminormBounded` and the seminorms `monomialSeminorm`).

Conventions: multi-indices are lists (of directions for `α`, of coordinates for `β`), as in
`Transform/FourierDecay.lean`; `p_k` takes the supremum over lists of length `≤ k` and only
`s = k`, which is the largest of the `s ≤ k` since `1 + |x|² ≥ 1`; `|·|₀` is the supremum norm of
the coordinates, equivalent to the source's norm, so the topology is the same. The space is not
given a `TopologicalSpace` structure: continuity is stated through the seminorms. The one-variable
transforms `F_j` of 30.3 are in `Transform/FourierSlotSchwartz.lean`, the right transform of
30.5 in `Transform/FourierRight.lean`.

## The argument

The source gives none ("Corollary" of 30.3, whose proof appeals to the classical theory
componentwise). Here: by 30.7 (iv), `∂^α Fw(x) = c F(t^α w)(S x)` for a Clifford number `c` and a
reflection `S` depending only on `α` (`exists_coordPartialWord_boundaryFourier_eq_coordMonomialSMul`);
by 30.7 (i), `|x^β| |Fv(x)| ≤ A^{|β|} B ∫ |∂^β v|`
(`prod_abs_mul_norm_boundaryFourier_le_integral_coordPartialWord`); and
`∫ |v| ≤ I ∑_γ sup |x^{2γ} v|` with `I = ∫ ∏ᵢ (1 + xᵢ²)⁻¹`
(`IsRapidlyDecreasing.integral_norm_le`). The seminorms of `∂^β(t^α w)` are bounded by those of
`w` by an explicit Leibniz rule for a coordinate, `∂^α(tᵢw) = tᵢ ∂^α w + ∑_B ∂^B w`
(`exists_coordPartialWord_coord_smul_eq_sum`), and the bounds compose
(`IsSeminormBounded.comp`). `F⁻¹ = (2π)⁻ⁿ S ρ F ρ`, `ρ` the reversal of the coordinates, gives
`F⁻¹`. Finally `p_k` and the monomial seminorms bound each other: `(1 + |x|²)ᵏ ≤ ∑ x^{2γ}`
(`one_add_sum_sq_pow_le`) and `|x^β| ≤ (1 + |x|²)^{|β|}` (`prod_abs_le_one_add_sum_sq_pow`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set CliffordAlgebra
open scoped ContDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n
local notation "𝕄" => cliffordMulCoord n
local notation "𝔢 " k:max => ι (euclideanQuadraticForm n) (standardBasisVector k)
local notation "𝔽" => EuclideanPoint n → EuclideanCliffordCoordinates n

/-! ## Sums over lists -/

theorem list_sum_map_mul_le {ι : Type*} (P : List ι) (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) :
    (P.map fun i => a i * b i).sum ≤ (P.map a).sum * (P.map b).sum := by
  induction P with
  | nil => simp
  | cons i P ih =>
    simp only [List.map_cons, List.sum_cons]
    have hA : 0 ≤ (P.map a).sum := List.sum_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact ha j
    have hB : 0 ≤ (P.map b).sum := List.sum_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx; exact hb j
    nlinarith [ha i, hb i, mul_nonneg (ha i) hB, mul_nonneg hA (hb i)]

theorem list_sum_map_le_length_mul {ι : Type*} (P : List ι) (f : ι → ℝ) {c : ℝ}
    (h : ∀ i ∈ P, f i ≤ c) : (P.map f).sum ≤ P.length * c := by
  induction P with
  | nil => simp
  | cons i P ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h i (List.mem_cons_self ..)
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    linarith

theorem list_sum_flatMap_map {ι κ : Type*} (P : List ι) (Q : ι → List κ) (f : κ → ℝ) :
    ((P.flatMap Q).map f).sum = (P.map fun i => ((Q i).map f).sum).sum := by
  induction P with
  | nil => simp
  | cons i P ih => simp [List.flatMap_cons, List.sum_append, ih]

/-! ## The seminorms `sup |x^β ∂^α w(x)|` -/

/-- **The seminorm `sup_x |x^β ∂^α w(x)|`** on `S_(r)(ℝⁿ; A)` [BDS82, 5.1–5.2, p. 32], the
multi-indices `α` and `β` given as lists of directions and of coordinates. -/
def monomialSeminorm (A L : List (Fin n)) (w : 𝔽) : ℝ :=
  ⨆ x, (L.map fun j => |x j|).prod * ‖coordPartialWord A w x‖

theorem monomialSeminorm_nonneg (A L : List (Fin n)) (w : 𝔽) : 0 ≤ monomialSeminorm A L w :=
  Real.iSup_nonneg fun x => mul_nonneg (prod_abs_nonneg L x) (norm_nonneg _)

theorem IsRapidlyDecreasing.le_monomialSeminorm {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (A L : List (Fin n)) (x : EuclideanPoint n) :
    (L.map fun j => |x j|).prod * ‖CliffordAnalysis.coordPartialWord A w x‖ ≤
      monomialSeminorm A L w := by
  obtain ⟨C, hC⟩ := hw.2 A L
  exact le_ciSup (f := fun x =>
      (L.map fun j => |x j|).prod * ‖CliffordAnalysis.coordPartialWord A w x‖)
    ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩ x

theorem monomialSeminorm_le {A L : List (Fin n)} {w : 𝔽} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, (L.map fun j => |x j|).prod * ‖coordPartialWord A w x‖ ≤ C) :
    monomialSeminorm A L w ≤ C :=
  Real.iSup_le h hC

/-- The sum of the seminorms `sup |x^β ∂^α w(x)|` over a list of pairs `(α, β)`. -/
def monomialSeminormSum (P : List (List (Fin n) × List (Fin n))) (w : 𝔽) : ℝ :=
  (P.map fun p => monomialSeminorm p.1 p.2 w).sum

theorem monomialSeminormSum_nonneg (P : List (List (Fin n) × List (Fin n))) (w : 𝔽) :
    0 ≤ monomialSeminormSum P w :=
  List.sum_nonneg fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
    exact monomialSeminorm_nonneg _ _ _

theorem monomialSeminormSum_singleton (A L : List (Fin n)) (w : 𝔽) :
    monomialSeminormSum [(A, L)] w = monomialSeminorm A L w := by
  simp [monomialSeminormSum]

/-! ## Operators bounded by the seminorms -/

/-- **`T` is continuous on `S_(r)(ℝⁿ; A)` for the seminorms of [BDS82, 5.2, p. 32]**, in the
monomial form: `T` maps the class into itself and every `sup |x^β ∂^α Tw|` is at most `C` times a
finite sum of seminorms `sup |x^{β'} ∂^{α'} w|`, uniformly in `w`. -/
def IsSeminormBounded (T : 𝔽 → 𝔽) : Prop :=
  (∀ w, IsRapidlyDecreasing w → IsRapidlyDecreasing (T w)) ∧
    ∀ A L : List (Fin n), ∃ (P : List (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ w, IsRapidlyDecreasing w → monomialSeminorm A L (T w) ≤ C * monomialSeminormSum P w

theorem IsSeminormBounded.of_forall {T : 𝔽 → 𝔽}
    (hT : ∀ w, IsRapidlyDecreasing w → IsRapidlyDecreasing (T w))
    (h : ∀ A L : List (Fin n), ∃ (P : List (List (Fin n) × List (Fin n))) (C : ℝ), 0 ≤ C ∧
      ∀ w, IsRapidlyDecreasing w → ∀ x,
        (L.map fun j => |x j|).prod * ‖coordPartialWord A (T w) x‖ ≤ C * monomialSeminormSum P w) :
    IsSeminormBounded T :=
  ⟨hT, fun A L => by
    obtain ⟨P, C, hC, h⟩ := h A L
    exact ⟨P, C, hC, fun w hw =>
      monomialSeminorm_le (mul_nonneg hC (monomialSeminormSum_nonneg _ _)) (h w hw)⟩⟩

/-- A quantity bounded by seminorms of `Tw` is bounded by seminorms of `w`. -/
theorem IsSeminormBounded.exists_le_of_le {T : 𝔽 → 𝔽} (hT : IsSeminormBounded T)
    {f : 𝔽 → ℝ} {P : List (List (Fin n) × List (Fin n))} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ w, IsRapidlyDecreasing w → f w ≤ C * monomialSeminormSum P (T w)) :
    ∃ (P' : List (List (Fin n) × List (Fin n))) (C' : ℝ), 0 ≤ C' ∧
      ∀ w, IsRapidlyDecreasing w → f w ≤ C' * monomialSeminormSum P' w := by
  choose Q D hD hQ using fun p : List (Fin n) × List (Fin n) => hT.2 p.1 p.2
  have hDs : 0 ≤ (P.map D).sum := List.sum_nonneg fun a ha => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha; exact hD p
  refine ⟨P.flatMap Q, C * (P.map D).sum, mul_nonneg hC hDs, fun w hw => (h w hw).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have hsum : monomialSeminormSum (P.flatMap Q) w =
      (P.map fun p => monomialSeminormSum (Q p) w).sum :=
    list_sum_flatMap_map P Q _
  rw [hsum]
  calc monomialSeminormSum P (T w)
      ≤ (P.map fun p => D p * monomialSeminormSum (Q p) w).sum :=
        List.sum_le_sum fun p _ => hQ p w hw
    _ ≤ _ := list_sum_map_mul_le P D _ hD fun p => monomialSeminormSum_nonneg _ _

theorem IsSeminormBounded.comp {T₁ T₂ : 𝔽 → 𝔽} (h₂ : IsSeminormBounded T₂)
    (h₁ : IsSeminormBounded T₁) : IsSeminormBounded fun w => T₂ (T₁ w) :=
  ⟨fun w hw => h₂.1 _ (h₁.1 w hw), fun A L => by
    obtain ⟨P, C, hC, h⟩ := h₂.2 A L
    exact h₁.exists_le_of_le hC fun w hw => h (T₁ w) (h₁.1 w hw)⟩

theorem isSeminormBounded_id : IsSeminormBounded fun w : 𝔽 => w :=
  ⟨fun _ hw => hw, fun A L => ⟨[(A, L)], 1, zero_le_one, fun w _ => by
    rw [monomialSeminormSum_singleton, one_mul]⟩⟩

/-! ## Derivatives, reflections, reversal, coordinates -/

theorem isSeminormBounded_coordPartialWord (B : List (Fin n)) :
    IsSeminormBounded (coordPartialWord (n := n) B) :=
  .of_forall (fun _ hw => hw.coordPartialWord B) fun A L => ⟨[(A ++ B, L)], 1, zero_le_one,
    fun w hw x => by
      rw [monomialSeminormSum_singleton, one_mul, ← coordPartialWord_append]
      exact hw.le_monomialSeminorm (A ++ B) L x⟩

@[deprecated (since := "2026-11-18")]
alias isSeminormBounded_iterLineDeriv := isSeminormBounded_coordPartialWord

theorem isSeminormBounded_clm_comp_coordReflect
    (T : EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n)
    (s : Finset (Fin n)) : IsSeminormBounded fun (w : 𝔽) x => T (w (coordReflect s x)) :=
  .of_forall (fun _ hw => hw.clm_comp_coordReflect T s) fun A L => ⟨[(A, L)], ‖T‖,
    norm_nonneg _, fun w hw x => by
      obtain ⟨ε, hε, hA⟩ := exists_coordPartialWord_clm_comp_coordReflect_eq hw.1 T s A
      rw [hA, monomialSeminormSum_singleton]
      set y := coordReflect s x
      have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
        congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
      rw [hprod, norm_smul, Real.norm_eq_abs, hε, one_mul]
      calc (L.map fun j => |y j|).prod * ‖T (coordPartialWord A w y)‖
          ≤ (L.map fun j => |y j|).prod * (‖T‖ * ‖coordPartialWord A w y‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm _) (prod_abs_nonneg L y)
        _ = ‖T‖ * ((L.map fun j => |y j|).prod * ‖coordPartialWord A w y‖) := by ring
        _ ≤ ‖T‖ * monomialSeminorm A L w :=
            mul_le_mul_of_nonneg_left (hw.le_monomialSeminorm A L y) (norm_nonneg _)⟩

theorem isSeminormBounded_indexRevFun : IsSeminormBounded (indexRevFun (n := n)) :=
  .of_forall (fun _ hw => hw.indexRevFun) fun A L =>
    ⟨[(A.map Fin.rev, L.map Fin.rev)], ‖(indexRevCoord n).toContinuousLinearMap‖, norm_nonneg _,
      fun w hw x => by
        set K := ‖(indexRevCoord n).toContinuousLinearMap‖
        rw [coordPartialWord_indexRevFun hw.1, monomialSeminormSum_singleton]
        have hprod : (L.map fun j => |x j|).prod =
            ((L.map Fin.rev).map fun j => |pointReverse x j|).prod := by
          simp only [List.map_map]
          congr 1
          refine List.map_congr_left fun j _ => ?_
          simp [pointReverse]
        set v := coordPartialWord (A.map Fin.rev) w
        have hn : ‖indexRevFun v x‖ ≤ K * ‖v (pointReverse x)‖ :=
          (indexRevCoord n).toContinuousLinearMap.le_opNorm _
        calc (L.map fun j => |x j|).prod * ‖indexRevFun v x‖
            ≤ (L.map fun j => |x j|).prod * (K * ‖v (pointReverse x)‖) :=
              mul_le_mul_of_nonneg_left hn (prod_abs_nonneg L x)
          _ = K * (((L.map Fin.rev).map fun j => |pointReverse x j|).prod *
                ‖v (pointReverse x)‖) := by rw [hprod]; ring
          _ ≤ K * monomialSeminorm (A.map Fin.rev) (L.map Fin.rev) w :=
              mul_le_mul_of_nonneg_left (hw.le_monomialSeminorm _ _ _) (norm_nonneg _)⟩

theorem hasLineDerivAt_listSum_coordPartialWord {w : 𝔽} (hw : ContDiff ℝ ∞ w) (j : Fin n)
    (x : EuclideanPoint n) : ∀ Bs : List (List (Fin n)),
    HasLineDerivAt ℝ (fun t => (Bs.map fun B => coordPartialWord B w t).sum)
      ((Bs.map fun B => coordPartialWord (j :: B) w x).sum) x (standardBasisVector j)
  | [] => by
    simpa using (hasFDerivAt_const (0 : EuclideanCliffordCoordinates n) x).hasLineDerivAt
      (standardBasisVector j)
  | B :: Bs => by
    simp only [List.map_cons, List.sum_cons]
    exact (hasLineDerivAt_coordPartialWord hw j B x).add
      (hasLineDerivAt_listSum_coordPartialWord hw j x Bs)

@[deprecated (since := "2026-11-18")]
alias hasLineDerivAt_listSum_iterLineDeriv := hasLineDerivAt_listSum_coordPartialWord

theorem contDiff_listSum_coordPartialWord {w : 𝔽} (hw : ContDiff ℝ ∞ w) :
    ∀ Bs : List (List (Fin n)), ContDiff ℝ ∞ fun t => (Bs.map fun B => coordPartialWord B w t).sum
  | [] => by simpa using contDiff_const
  | B :: Bs => by
    simp only [List.map_cons, List.sum_cons]
    exact (contDiff_coordPartialWord hw B).add (contDiff_listSum_coordPartialWord hw Bs)

@[deprecated (since := "2026-11-18")]
alias contDiff_listSum_iterLineDeriv := contDiff_listSum_coordPartialWord

/-- **Leibniz for a coordinate, explicitly**: `∂^α(tᵢw) = tᵢ ∂^α w + ∑_B ∂^B w`, the list of
the `B` (the `α` with one `i` removed) depending only on `α` and `i`. -/
theorem exists_coordPartialWord_coord_smul_eq_sum (i : Fin n) : ∀ A : List (Fin n),
    ∃ Bs : List (List (Fin n)), ∀ w : 𝔽, ContDiff ℝ ∞ w →
      coordPartialWord A (fun t => t i • w t) =
        fun t => t i • coordPartialWord A w t + (Bs.map fun B => coordPartialWord B w t).sum
  | [] => ⟨[], fun w _ => by funext t; simp [coordPartialWord]⟩
  | j :: A => by
    obtain ⟨Bs, hA⟩ := exists_coordPartialWord_coord_smul_eq_sum i A
    refine ⟨(if i = j then [A] else []) ++ Bs.map (j :: ·), fun w hw => funext fun x => ?_⟩
    have hg := (contDiff_coordPartialWord hw A).differentiable (by simp)
    have hv := (contDiff_listSum_coordPartialWord hw Bs).differentiable (by simp)
    show lineDeriv ℝ (coordPartialWord A (fun t => t i • w t)) x (standardBasisVector j) = _
    rw [hA w hw, lineDeriv_coord_smul_add hg hv,
      (hasLineDerivAt_listSum_coordPartialWord hw j x Bs).lineDeriv, List.map_append,
      List.sum_append, List.map_map]
    by_cases hij : i = j
    · simp only [hij, ite_true, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero]
      rw [coordPartialWord_cons]
      simp only [Function.comp_def]
      abel
    · simp only [hij, ite_false, List.map_nil, List.sum_nil, zero_add]
      rw [coordPartialWord_cons]
      simp only [Function.comp_def]

@[deprecated (since := "2026-11-18")]
alias exists_iterLineDeriv_coord_smul_eq_sum := exists_coordPartialWord_coord_smul_eq_sum

theorem isSeminormBounded_coord_smul (i : Fin n) :
    IsSeminormBounded fun (w : 𝔽) t => t i • w t := by
  refine .of_forall (fun _ hw => hw.coord_smul i) fun A L => ?_
  obtain ⟨Bs, hA⟩ := exists_coordPartialWord_coord_smul_eq_sum i A
  refine ⟨(A, i :: L) :: Bs.map fun B => (B, L), 1, zero_le_one, fun w hw x => ?_⟩
  rw [hA w hw.1, one_mul]
  simp only [monomialSeminormSum, List.map_cons, List.sum_cons, List.map_map]
  have hP := prod_abs_nonneg L x
  have h1 := hw.le_monomialSeminorm A (i :: L) x
  rw [List.map_cons, List.prod_cons] at h1
  set S := (Bs.map fun B => coordPartialWord B w x).sum
  have h2 : (L.map fun j => |x j|).prod * ‖S‖ ≤
      (Bs.map ((fun p => monomialSeminorm p.1 p.2 w) ∘ fun B => (B, L))).sum := by
    refine (mul_le_mul_of_nonneg_left
      (List.le_sum_of_subadditive norm norm_zero.le norm_add_le _) hP).trans ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun B _ => hw.le_monomialSeminorm B L x
  calc (L.map fun j => |x j|).prod * ‖x i • coordPartialWord A w x + S‖
      ≤ (L.map fun j => |x j|).prod * (|x i| * ‖coordPartialWord A w x‖ + ‖S‖) := by
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hP
        rw [norm_smul, Real.norm_eq_abs]
    _ = |x i| * (L.map fun j => |x j|).prod * ‖coordPartialWord A w x‖ +
          (L.map fun j => |x j|).prod * ‖S‖ := by ring
    _ ≤ _ := add_le_add h1 h2

/-- `t^γ w`, the product of `w` with the monomial `t_{i₁} ⋯ t_{iₖ}`, `γ = [i₁, …, iₖ]`. -/
def coordMonomialSMul (M : List (Fin n)) (w : 𝔽) : 𝔽 :=
  fun t => (M.map fun i => t i).prod • w t

theorem coordMonomialSMul_nil (w : 𝔽) : coordMonomialSMul [] w = w := by
  funext t; simp [coordMonomialSMul]

theorem coordMonomialSMul_cons (i : Fin n) (M : List (Fin n)) (w : 𝔽) :
    coordMonomialSMul (i :: M) w = fun t => t i • coordMonomialSMul M w t := by
  funext t; simp [coordMonomialSMul, mul_smul]

theorem isSeminormBounded_coordMonomialSMul :
    ∀ M : List (Fin n), IsSeminormBounded (coordMonomialSMul M)
  | [] => by
    rw [show coordMonomialSMul (n := n) [] = fun w => w from funext coordMonomialSMul_nil]
    exact isSeminormBounded_id
  | i :: M => by
    rw [show coordMonomialSMul (i :: M) = fun w => (fun (w : 𝔽) t => t i • w t)
      (coordMonomialSMul M w) from funext (coordMonomialSMul_cons i M)]
    exact (isSeminormBounded_coord_smul i).comp (isSeminormBounded_coordMonomialSMul M)

/-! ## The transform -/

/-- **The iterated derivatives of `Fw`, explicitly** [BDS82, 30.7 (iv), p. 248]:
`∂^α Fw(x) = c F(t^α w)(S_s x)`, the Clifford number `c` and the reflection `S_s` depending only
on `α`. -/
theorem exists_coordPartialWord_boundaryFourier_eq_coordMonomialSMul (A : List (Fin n)) :
    ∃ (c : EuclideanCliffordCoordinates n) (s : Finset (Fin n)), ∀ u : 𝔽,
      IsRapidlyDecreasing u → ∀ x, coordPartialWord A (boundaryFourier u) x =
        𝕄 c (boundaryFourier (coordMonomialSMul A u) (coordReflect s x)) := by
  induction A with
  | nil =>
    refine ⟨𝔈 1, ∅, fun u _ x => ?_⟩
    rw [coordMonomialSMul_nil]
    simp only [coordPartialWord, List.foldr_nil, coordReflect_empty, cliffordMulCoord_apply_coords,
      LinearEquiv.symm_apply_apply, one_mul, LinearEquiv.apply_symm_apply]
  | cons i A ih =>
    obtain ⟨c, s, hA⟩ := ih
    set r := Finset.univ.filter (· < i)
    by_cases his : i ∈ s
    · refine ⟨-𝕄 c (𝔈 (𝔢 i)), symmDiff r s, fun u hu x => ?_⟩
      have hv := (isSeminormBounded_coordMonomialSMul A).1 u hu
      have hd := hasLineDerivAt_boundaryFourier i hv.integrable (hv.coord_smul i).integrable
        (coordReflect s x)
      have h3 := HasLineDerivAt.clm_apply_left (𝕄 c)
        (HasLineDerivAt.comp_coordReflect_of_mem his hd)
      have hfun : coordPartialWord A (boundaryFourier u) =
          fun y => 𝕄 c (boundaryFourier (coordMonomialSMul A u) (coordReflect s y)) :=
        funext (hA u hu)
      show lineDeriv ℝ (coordPartialWord A (boundaryFourier u)) x (standardBasisVector i) = _
      rw [hfun, h3.lineDeriv, map_neg, ← cliffordMulCoord_assoc, coordReflect_coordReflect,
        coordMonomialSMul_cons]
      simp only [map_neg, neg_apply]
      rfl
    · refine ⟨𝕄 c (𝔈 (𝔢 i)), symmDiff r s, fun u hu x => ?_⟩
      have hv := (isSeminormBounded_coordMonomialSMul A).1 u hu
      have hd := hasLineDerivAt_boundaryFourier i hv.integrable (hv.coord_smul i).integrable
        (coordReflect s x)
      have h3 := HasLineDerivAt.clm_apply_left (𝕄 c) (HasLineDerivAt.comp_coordReflect his hd)
      have hfun : coordPartialWord A (boundaryFourier u) =
          fun y => 𝕄 c (boundaryFourier (coordMonomialSMul A u) (coordReflect s y)) :=
        funext (hA u hu)
      show lineDeriv ℝ (coordPartialWord A (boundaryFourier u)) x (standardBasisVector i) = _
      rw [hfun, h3.lineDeriv, ← cliffordMulCoord_assoc, coordReflect_coordReflect,
        coordMonomialSMul_cons]

@[deprecated (since := "2026-11-18")]
alias exists_iterLineDeriv_boundaryFourier_eq_coordMonomialSMul :=
  exists_coordPartialWord_boundaryFourier_eq_coordMonomialSMul

/-- **`|x^β| ‖Fw(x)‖ ≤ A^{|β|} B ∫ ‖∂^β w‖`** for `w` rapidly decreasing [BDS82, 30.7 (i),
p. 247], with the constants of `prod_abs_mul_norm_boundaryFourier_le_integral` and `∂^β` taken
in the reversed order of the list `β`. -/
theorem prod_abs_mul_norm_boundaryFourier_le_integral_coordPartialWord (L : List (Fin n)) :
    ∀ {u : 𝔽}, IsRapidlyDecreasing u → ∀ x,
      (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖ ≤
        unitMulBound n ^ L.length * (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)) *
          ∫ t, ‖coordPartialWord L.reverse u t‖ := by
  induction L with
  | nil =>
    intro u hu x
    simpa [coordPartialWord] using norm_boundaryFourier_le hu.integrable x
  | cons i L ih =>
    intro u hu x
    have hu' := hu.coordPartialWord [i]
    have h1 := abs_mul_norm_boundaryFourier_le i hu.integrable hu'.integrable
      (fun t => hasLineDerivAt_coordPartialWord hu.1 i [] t) x
    set y := coordReflect (Finset.univ.filter (· < i)) x
    have h2 := ih hu' y
    have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
      congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
    have hP := prod_abs_nonneg L y
    set B := ‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n)
    have hA := unitMulBound_nonneg (n := n)
    rw [List.map_cons, List.prod_cons, List.length_cons, List.reverse_cons, coordPartialWord_append]
    calc |x i| * (L.map fun j => |x j|).prod * ‖boundaryFourier u x‖
        = (L.map fun j => |y j|).prod * (|x i| * ‖boundaryFourier u x‖) := by rw [hprod]; ring
      _ ≤ (L.map fun j => |y j|).prod *
            (‖𝕄 (𝔈 (𝔢 i))‖ * ‖boundaryFourier (coordPartialWord [i] u) y‖) :=
          mul_le_mul_of_nonneg_left h1 hP
      _ = ‖𝕄 (𝔈 (𝔢 i))‖ *
            ((L.map fun j => |y j|).prod * ‖boundaryFourier (coordPartialWord [i] u) y‖) := by ring
      _ ≤ unitMulBound n * (unitMulBound n ^ L.length * B *
            ∫ t, ‖coordPartialWord L.reverse (coordPartialWord [i] u) t‖) :=
          mul_le_mul (norm_unitMul_le i) h2 (mul_nonneg hP (norm_nonneg _)) hA
      _ = _ := by ring

@[deprecated (since := "2026-11-18")]
alias prod_abs_mul_norm_boundaryFourier_le_integral_iterLineDeriv :=
  prod_abs_mul_norm_boundaryFourier_le_integral_coordPartialWord

/-- The monomials `x^{2γ}`, `γ ⊆ {1, …, n}`, of `∏ᵢ (1 + xᵢ²)`, as pairs `(∅, 2γ)`. -/
def sqWeightPairs (n : ℕ) : List (List (Fin n) × List (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).toList.map fun S => ([], S.toList ++ S.toList)

theorem IsRapidlyDecreasing.prod_one_add_sq_mul_norm_le {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (x : EuclideanPoint n) :
    (∏ i, (1 + x i ^ 2)) * ‖w x‖ ≤ monomialSeminormSum (sqWeightPairs n) w := by
  have hexp : ∏ i, (1 + x i ^ 2) =
      ∑ S : Finset (Fin n), ((S.toList ++ S.toList).map fun j => |x j|).prod := by
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add, ← Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_const_one, mul_one, List.map_append, List.prod_append,
      Finset.prod_map_toList, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← sq, sq_abs]
  rw [hexp, Finset.sum_mul, monomialSeminormSum, sqWeightPairs, List.map_map,
    Finset.sum_map_toList]
  exact Finset.sum_le_sum fun S _ => hw.le_monomialSeminorm [] _ x

/-- `∫ ‖w‖ ≤ I ∑_γ sup |x^{2γ} w|`, `I = ∫ ∏ᵢ (1 + xᵢ²)⁻¹`. -/
theorem IsRapidlyDecreasing.integral_norm_le {w : 𝔽} (hw : IsRapidlyDecreasing w) :
    ∫ t, ‖w t‖ ≤ (∫ x : EuclideanPoint n, ∏ i, (1 + x i ^ 2)⁻¹) *
      monomialSeminormSum (sqWeightPairs n) w := by
  rw [← integral_mul_const]
  refine integral_mono hw.integrable.norm (integrable_prod_inv_one_add_sq.mul_const _)
    fun x => ?_
  have hpos : 0 < ∏ i, (1 + x i ^ 2) := Finset.prod_pos fun i _ => by positivity
  simp only
  rw [Finset.prod_inv_distrib, inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]
  exact hw.prod_one_add_sq_mul_norm_le x

/-- **`F` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247], in the monomial form: every
`sup |x^β ∂^α Fw|` is bounded by finitely many `sup |x^{β'} ∂^{α'} w|`, uniformly in `w`. -/
theorem isSeminormBounded_boundaryFourier : IsSeminormBounded (boundaryFourier (n := n)) := by
  refine ⟨fun w hw => hw.boundaryFourier, fun A L => ?_⟩
  obtain ⟨c, s, hA⟩ := exists_coordPartialWord_boundaryFourier_eq_coordMonomialSMul A
  set K := unitMulBound n ^ L.length *
    (‖𝕄‖ * (‖𝔈 1‖ * (‖𝕄‖ * cliffordExpFactorBound n) ^ n))
  set I := ∫ x : EuclideanPoint n, ∏ i, (1 + x i ^ 2)⁻¹
  have hK : 0 ≤ K := by
    have := unitMulBound_nonneg (n := n)
    have := cliffordExpFactorBound_nonneg (n := n)
    positivity
  have hI : 0 ≤ I := integral_nonneg fun x => Finset.prod_nonneg fun i _ => by positivity
  have hT := (isSeminormBounded_coordPartialWord L.reverse).comp
    (isSeminormBounded_coordMonomialSMul A)
  have hC : 0 ≤ ‖𝕄 c‖ * K * I := by positivity
  refine hT.exists_le_of_le (P := sqWeightPairs n) hC fun w hw => ?_
  refine monomialSeminorm_le (mul_nonneg hC (monomialSeminormSum_nonneg _ _)) fun x => ?_
  have hg := (isSeminormBounded_coordMonomialSMul A).1 w hw
  set g := coordMonomialSMul A w
  set y := coordReflect s x
  have hprod : (L.map fun j => |x j|).prod = (L.map fun j => |y j|).prod := by
    congr 1; exact List.map_congr_left fun j _ => (abs_coordReflect_apply _ x j).symm
  have hint := (hg.coordPartialWord L.reverse).integral_norm_le
  have hdec := prod_abs_mul_norm_boundaryFourier_le_integral_coordPartialWord L hg y
  rw [hA w hw x, hprod]
  calc (L.map fun j => |y j|).prod * ‖𝕄 c (boundaryFourier g y)‖
      ≤ (L.map fun j => |y j|).prod * (‖𝕄 c‖ * ‖boundaryFourier g y‖) :=
        mul_le_mul_of_nonneg_left ((𝕄 c).le_opNorm _) (prod_abs_nonneg L y)
    _ = ‖𝕄 c‖ * ((L.map fun j => |y j|).prod * ‖boundaryFourier g y‖) := by ring
    _ ≤ ‖𝕄 c‖ * (K * (I * monomialSeminormSum (sqWeightPairs n)
          (coordPartialWord L.reverse g))) :=
        mul_le_mul_of_nonneg_left (hdec.trans (mul_le_mul_of_nonneg_left hint hK))
          (norm_nonneg _)
    _ = _ := by ring

/-- **`F⁻¹` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247], in the monomial form:
`F⁻¹ = (2π)⁻ⁿ S ρ F ρ` with `ρ` the reversal of the coordinates and `S` the reflection
`x ↦ −x`. -/
theorem isSeminormBounded_boundaryFourierInv :
    IsSeminormBounded (boundaryFourierInv (n := n)) := by
  have h := (isSeminormBounded_clm_comp_coordReflect
    (((2 * Real.pi) ^ n)⁻¹ • ContinuousLinearMap.id ℝ (EuclideanCliffordCoordinates n))
    Finset.univ).comp (isSeminormBounded_indexRevFun.comp
      (isSeminormBounded_boundaryFourier.comp isSeminormBounded_indexRevFun))
  convert h using 1
  funext w t
  rw [boundaryFourierInv_apply_eq, coordReflect_univ, smul_apply,
    ContinuousLinearMap.id_apply]
  simp only [indexRevFun, pointReverse_neg]

/-! ## The seminorms `p_k` of 5.2 -/

/-- The lists of directions of length at most `k`, the multi-indices `|α| ≤ k`. -/
def listsUpTo (n k : ℕ) : Finset (List (Fin n)) :=
  (Finset.range (k + 1)).biUnion fun m =>
    Finset.univ.image (List.ofFn : (Fin m → Fin n) → List (Fin n))

theorem mem_listsUpTo {k : ℕ} {A : List (Fin n)} : A ∈ listsUpTo n k ↔ A.length ≤ k := by
  simp only [listsUpTo, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨m, hm, f, rfl⟩
    rw [List.length_ofFn]
    omega
  · intro h
    exact ⟨A.length, by omega, A.get, List.ofFn_get A⟩

theorem nil_mem_listsUpTo (k : ℕ) : ([] : List (Fin n)) ∈ listsUpTo n k :=
  mem_listsUpTo.2 (Nat.zero_le _)

/-- **The seminorm `p_k`** of [BDS82, 5.2, p. 32]:
`p_k(w) = sup_{|α| ≤ k} sup_x (1 + |x|²)ᵏ ‖∂^α w(x)‖`, `|x|² = ∑ᵢ xᵢ²`. -/
def rapidlyDecreasingSeminorm (k : ℕ) (w : 𝔽) : ℝ :=
  ⨆ x : EuclideanPoint n, (listsUpTo n k).sup' ⟨[], nil_mem_listsUpTo k⟩
    fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖coordPartialWord A w x‖

theorem rapidlyDecreasingSeminorm_nonneg (k : ℕ) (w : 𝔽) :
    0 ≤ rapidlyDecreasingSeminorm k w :=
  Real.iSup_nonneg fun x => (mul_nonneg (by positivity) (norm_nonneg _)).trans
    (Finset.le_sup' (fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖coordPartialWord A w x‖)
      (nil_mem_listsUpTo k))

/-- The monomials `x^{2γ}`, `|γ| ≤ k`, whose sum dominates `(1 + |x|²)ᵏ`. -/
def weightMonomials (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | k + 1 => weightMonomials n k ++
      (weightMonomials n k).flatMap fun M => (List.finRange n).map fun i => i :: i :: M

theorem one_add_sum_sq_pow_le (x : EuclideanPoint n) : ∀ k : ℕ,
    (1 + ∑ i, x i ^ 2) ^ k ≤
      ((weightMonomials n k).map fun M => (M.map fun j => |x j|).prod).sum
  | 0 => by simp [weightMonomials]
  | k + 1 => by
    set m := fun M : List (Fin n) => (M.map fun j => |x j|).prod
    set S := ((weightMonomials n k).map m).sum
    have ih := one_add_sum_sq_pow_le x k
    have h2 : (((weightMonomials n k).flatMap fun M =>
        (List.finRange n).map fun i => i :: i :: M).map m).sum = (∑ i, x i ^ 2) * S := by
      rw [list_sum_flatMap_map, ← List.sum_map_mul_left]
      congr 1
      refine List.map_congr_left fun M _ => ?_
      rw [List.map_map, ← Fin.sum_univ_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Function.comp_apply, m, List.map_cons, List.prod_cons]
      rw [← mul_assoc, abs_mul_abs_self, sq]
    have hq : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    rw [weightMonomials, List.map_append, List.sum_append, h2, pow_succ]
    nlinarith

/-- The pairs `(α, 2γ)`, `|α| ≤ k`, `|γ| ≤ k`, whose seminorms dominate `p_k`. -/
def weightPairs (n k : ℕ) : List (List (Fin n) × List (Fin n)) :=
  (listsUpTo n k).toList.flatMap fun A => (weightMonomials n k).map fun M => (A, M)

/-- `(1 + |x|²)ᵏ ‖∂^α w(x)‖ ≤ ∑ sup |x^{2γ} ∂^{α'} w|` for `|α| ≤ k`. -/
theorem IsRapidlyDecreasing.weight_mul_norm_le {w : 𝔽} (hw : IsRapidlyDecreasing w) {k : ℕ}
    {A : List (Fin n)} (hA : A ∈ listsUpTo n k) (x : EuclideanPoint n) :
    (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖ ≤
      monomialSeminormSum (weightPairs n k) w := by
  have h1 : (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖ ≤
      ((weightMonomials n k).map fun M => monomialSeminorm A M w).sum := by
    refine (mul_le_mul_of_nonneg_right (one_add_sum_sq_pow_le x k) (norm_nonneg _)).trans ?_
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun M _ => hw.le_monomialSeminorm A M x
  refine h1.trans ?_
  have hsum : monomialSeminormSum (weightPairs n k) w = ∑ A' ∈ listsUpTo n k,
      ((weightMonomials n k).map fun M => monomialSeminorm A' M w).sum := by
    rw [monomialSeminormSum, weightPairs, list_sum_flatMap_map, Finset.sum_map_toList]
    simp only [List.map_map, Function.comp_def]
  rw [hsum]
  exact Finset.single_le_sum (f := fun A' =>
    ((weightMonomials n k).map fun M => monomialSeminorm A' M w).sum)
    (fun A' _ => List.sum_nonneg fun a ha => by
      obtain ⟨M, -, rfl⟩ := List.mem_map.1 ha; exact monomialSeminorm_nonneg _ _ _) hA

theorem IsRapidlyDecreasing.rapidlyDecreasingSeminorm_le {w : 𝔽} (hw : IsRapidlyDecreasing w)
    (k : ℕ) : rapidlyDecreasingSeminorm k w ≤ monomialSeminormSum (weightPairs n k) w :=
  Real.iSup_le (fun x => Finset.sup'_le _ _ fun _ hA => hw.weight_mul_norm_le hA x)
    (monomialSeminormSum_nonneg _ _)

theorem abs_le_one_add_sum_sq (x : EuclideanPoint n) (j : Fin n) :
    |x j| ≤ 1 + ∑ i, x i ^ 2 := by
  have h := Finset.single_le_sum (f := fun i => x i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ j)
  have h2 : |x j| ≤ 1 + x j ^ 2 := by nlinarith [sq_nonneg (|x j| - 1), sq_abs (x j)]
  linarith

theorem prod_abs_le_one_add_sum_sq_pow (x : EuclideanPoint n) :
    ∀ L : List (Fin n), (L.map fun j => |x j|).prod ≤ (1 + ∑ i, x i ^ 2) ^ L.length
  | [] => by simp
  | j :: L => by
    rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ, mul_comm]
    exact mul_le_mul (prod_abs_le_one_add_sum_sq_pow x L) (abs_le_one_add_sum_sq x j)
      (abs_nonneg _) (by positivity)

/-- `sup |x^β ∂^α w| ≤ p_k(w)` for `|α|, |β| ≤ k`. -/
theorem IsRapidlyDecreasing.monomialSeminorm_le_rapidlyDecreasingSeminorm {w : 𝔽}
    (hw : IsRapidlyDecreasing w)
    {k : ℕ} {A L : List (Fin n)} (hA : A.length ≤ k) (hL : L.length ≤ k) :
    monomialSeminorm A L w ≤ rapidlyDecreasingSeminorm k w := by
  refine monomialSeminorm_le (rapidlyDecreasingSeminorm_nonneg k w) fun x => ?_
  have hbdd : BddAbove (Set.range fun x : EuclideanPoint n =>
      (listsUpTo n k).sup' ⟨[], nil_mem_listsUpTo k⟩
        fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖) :=
    ⟨_, by
      rintro _ ⟨y, rfl⟩
      exact Finset.sup'_le _ _ fun _ hA => hw.weight_mul_norm_le hA y⟩
  refine le_trans ?_ (le_ciSup hbdd x)
  refine le_trans ?_ (Finset.le_sup'
    (fun A => (1 + ∑ i, x i ^ 2) ^ k * ‖CliffordAnalysis.coordPartialWord A w x‖)
    (mem_listsUpTo.2 hA))
  have h1 : (1 : ℝ) ≤ 1 + ∑ i, x i ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => sq_nonneg _)
  exact mul_le_mul_of_nonneg_right ((prod_abs_le_one_add_sum_sq_pow x L).trans
    (pow_le_pow_right₀ h1 hL)) (norm_nonneg _)

/-- **Continuity for the seminorms `p_k` of [BDS82, 5.2, p. 32]**: an operator bounded in the
monomial form satisfies `p_k(Tw) ≤ C p_{k'}(w)` for every `k`. -/
theorem IsSeminormBounded.exists_rapidlyDecreasingSeminorm_le {T : 𝔽 → 𝔽}
    (hT : IsSeminormBounded T) (k : ℕ) : ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ w, IsRapidlyDecreasing w →
        rapidlyDecreasingSeminorm k (T w) ≤ C * rapidlyDecreasingSeminorm k' w := by
  obtain ⟨P, C, hC, h⟩ := hT.exists_le_of_le (f := fun w => rapidlyDecreasingSeminorm k (T w))
    zero_le_one fun w hw => by rw [one_mul]; exact (hT.1 w hw).rapidlyDecreasingSeminorm_le k
  set k' := (P.map fun p => p.1.length + p.2.length).sum
  refine ⟨k', C * P.length, by positivity, fun w hw => (h w hw).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (list_sum_map_le_length_mul P _ fun p hp => ?_) hC
  have hle : p.1.length + p.2.length ≤ k' :=
    List.le_sum_of_mem (List.mem_map_of_mem hp)
  exact hw.monomialSeminorm_le_rapidlyDecreasingSeminorm (by omega) (by omega)

/-- **`F` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247]: for every `k` there are `k'`
and `C` with `p_k(Fw) ≤ C p_{k'}(w)` for all `w`, `p_k` the seminorms of 5.2, p. 32. -/
theorem exists_rapidlyDecreasingSeminorm_boundaryFourier_le (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, IsRapidlyDecreasing w →
      rapidlyDecreasingSeminorm k (boundaryFourier w) ≤ C * rapidlyDecreasingSeminorm k' w :=
  isSeminormBounded_boundaryFourier.exists_rapidlyDecreasingSeminorm_le k

/-- **`F⁻¹` is continuous on `S_(r)(ℝⁿ; A)`** [BDS82, 30.4, p. 247]: for every `k` there are `k'`
and `C` with `p_k(F⁻¹w) ≤ C p_{k'}(w)` for all `w`. -/
theorem exists_rapidlyDecreasingSeminorm_boundaryFourierInv_le (k : ℕ) :
    ∃ (k' : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ w : 𝔽, IsRapidlyDecreasing w →
      rapidlyDecreasingSeminorm k (boundaryFourierInv w) ≤ C * rapidlyDecreasingSeminorm k' w :=
  isSeminormBounded_boundaryFourierInv.exists_rapidlyDecreasingSeminorm_le k

/-! ## Linearity and convergence -/

theorem boundaryFourier_sub {u v : 𝔽} (hu : Integrable u) (hv : Integrable v) :
    boundaryFourier (u - v) = boundaryFourier u - boundaryFourier v := by
  funext x
  simp only [boundaryFourier, Pi.sub_apply, map_sub]
  exact integral_sub (integrable_boundaryFourier_integrand hu x)
    (integrable_boundaryFourier_integrand hv x)

theorem indexRevFun_sub (u v : 𝔽) : indexRevFun (u - v) = indexRevFun u - indexRevFun v := by
  funext x; simp [indexRevFun, map_sub]

theorem boundaryFourierInv_sub {u v : 𝔽} (hu : Integrable u) (hv : Integrable v) :
    boundaryFourierInv (u - v) = boundaryFourierInv u - boundaryFourierInv v := by
  funext t
  simp only [boundaryFourierInv_apply_eq, Pi.sub_apply, indexRevFun_sub,
    boundaryFourier_sub (integrable_indexRevFun hu) (integrable_indexRevFun hv), map_sub,
    smul_sub]

theorem IsRapidlyDecreasing.sub {u v : 𝔽} (hu : IsRapidlyDecreasing u)
    (hv : IsRapidlyDecreasing v) : IsRapidlyDecreasing (u - v) := by
  have h := (isSeminormBounded_clm_comp_coordReflect
    (-ContinuousLinearMap.id ℝ (EuclideanCliffordCoordinates n)) ∅).1 v hv
  simp only [coordReflect_empty, neg_apply,
    ContinuousLinearMap.id_apply] at h
  rw [sub_eq_add_neg]
  exact hu.add h

/-- A linear operator bounded for the seminorms is continuous: `p_k(w_m − w) → 0` for all `k`
gives `p_k(Tw_m − Tw) → 0` for all `k`, along any filter. -/
theorem IsSeminormBounded.tendsto_rapidlyDecreasingSeminorm_sub {T : 𝔽 → 𝔽}
    (hT : IsSeminormBounded T)
    (hlin : ∀ u v, IsRapidlyDecreasing u → IsRapidlyDecreasing v → T (u - v) = T u - T v)
    {ι : Type*} {l : Filter ι} {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, IsRapidlyDecreasing (w m))
    (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k (T (w m) - T w₀)) l (𝓝 0) := by
  obtain ⟨k', C, -, hC⟩ := hT.exists_rapidlyDecreasingSeminorm_le k
  refine squeeze_zero (fun m => rapidlyDecreasingSeminorm_nonneg k _) (fun m => ?_)
    (by simpa using (h k').const_mul C)
  rw [← hlin _ _ (hw m) hw₀]
  exact hC _ ((hw m).sub hw₀)

/-- **The continuity of `F`** [BDS82, 30.4, p. 247]: if `p_k(w_m − w) → 0` for every seminorm
`p_k` of 5.2, then `p_k(Fw_m − Fw) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_boundaryFourier_sub {ι : Type*} {l : Filter ι}
    {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, IsRapidlyDecreasing (w m))
    (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k (boundaryFourier (w m) - boundaryFourier w₀))
      l (𝓝 0) :=
  isSeminormBounded_boundaryFourier.tendsto_rapidlyDecreasingSeminorm_sub
    (fun _ _ hu hv => boundaryFourier_sub hu.integrable hv.integrable) hw hw₀ h k

/-- **The continuity of `F⁻¹`** [BDS82, 30.4, p. 247]: if `p_k(w_m − w) → 0` for every `k`, then
`p_k(F⁻¹w_m − F⁻¹w) → 0` for every `k`. -/
theorem tendsto_rapidlyDecreasingSeminorm_boundaryFourierInv_sub {ι : Type*} {l : Filter ι}
    {w : ι → 𝔽} {w₀ : 𝔽} (hw : ∀ m, IsRapidlyDecreasing (w m))
    (hw₀ : IsRapidlyDecreasing w₀)
    (h : ∀ k, Tendsto (fun m => rapidlyDecreasingSeminorm k (w m - w₀)) l (𝓝 0)) (k : ℕ) :
    Tendsto (fun m => rapidlyDecreasingSeminorm k
      (boundaryFourierInv (w m) - boundaryFourierInv w₀)) l (𝓝 0) :=
  isSeminormBounded_boundaryFourierInv.tendsto_rapidlyDecreasingSeminorm_sub
    (fun _ _ hu hv => boundaryFourierInv_sub hu.integrable hv.integrable) hw hw₀ h k

end CliffordAnalysis
