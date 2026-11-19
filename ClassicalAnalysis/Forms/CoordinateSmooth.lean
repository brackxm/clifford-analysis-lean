/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Forms.Coordinate
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smooth differential forms on an open set

The smooth functions on an open `Ω ⊆ ℝⁿ` are represented by the functions on `ℝⁿ` that are `C^∞`
on `Ω` and vanish off `Ω` (`smoothOnZero Ω`): each `f ∈ C^∞(Ω)` by its extension by `0`, so that
`C^∞(Ω)` is a space of functions with no quotient.  On it the partial derivatives
`∂ᵢ f = fderiv f · eᵢ` (on `Ω`, and `0` off `Ω`) and the multiplications by the coordinates obey
`[∂ᵢ, ∂ⱼ] = [xᵢ, xⱼ] = 0`, `[∂ᵢ, xⱼ] = δᵢⱼ` (`smoothWeyl`), the first by Schwarz's theorem, so the
smooth forms `⋀(Ω) = (Finset (Fin n) → smoothOnZero Ω)` carry the calculus of
`ClassicalAnalysis/Forms/Calculus.lean`.

* `smoothOnZero`, `indicator_mem_smoothOnZero` — `C^∞(Ω)`, and the extension by `0` of a function
  smooth on `Ω`;
* `smoothOnZeroPartial`, `smoothOnZeroPartial_apply_of_mem` — `∂ᵢ`;
* `smoothCoordMul`, `smoothMul` — `f ↦ xⱼ f` and `f ↦ v f` for `v` smooth on `Ω`;
* `smoothWeyl` — the relations, `smoothFormCalculus` the calculus of `⋀(Ω)`;
* `dStar_single` — `d*(ω_B dx^B) = ∑ₖ (−1)ᵏ ∂_{x_{iₖ}}ω_B dx^{B∖{iₖ}}`;
  `form_d_eq_zero_of_helmholtz` — `dω = dd*a`, `d*ω = d*db` for `ω = d*a + db`;
* witnesses on `ℝ²` (`coordSmooth`, `constSmooth`): `not_forall_dStar_single_printed` — the first
  step of the definition of `d*` in [BDS05, §3, p. 9] as printed fails;
  `not_forall_d_eq_zero_iff_harmonic_printed`, `not_forall_dStar_eq_zero_iff_harmonic_printed` —
  the claims after [BDS05, Proposition 5.1] fail.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis

variable {n : ℕ} (Ω : Set (Fin n → ℝ))

/-- **The smooth functions on `Ω`**, extended by `0`: `C^∞` on `Ω` and `0` off `Ω`. -/
def smoothOnZero : Submodule ℝ ((Fin n → ℝ) → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f Ω ∧ ∀ x ∉ Ω, f x = 0}
  add_mem' hf hg := ⟨hf.1.add hg.1, fun x hx => by simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ => rfl⟩
  smul_mem' c f hf := ⟨hf.1.const_smul c, fun x hx => by simp [hf.2 x hx]⟩

variable {Ω}

theorem mem_smoothOnZero {f : (Fin n → ℝ) → ℝ} :
    f ∈ smoothOnZero Ω ↔ ContDiffOn ℝ ∞ f Ω ∧ ∀ x ∉ Ω, f x = 0 := Iff.rfl

/-- The extension by `0` of a function smooth on `Ω`. -/
theorem indicator_mem_smoothOnZero {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω) :
    Ω.indicator f ∈ smoothOnZero Ω :=
  ⟨hf.congr fun _ hx => indicator_of_mem hx f, fun _ hx => indicator_of_notMem hx f⟩

theorem contDiffOn_fderiv_apply_single (hΩ : IsOpen Ω) {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (i : Fin n) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x (Pi.single i 1)) Ω :=
  (hf.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_of_mem (hΩ : IsOpen Ω) {f : (Fin n → ℝ) → ℝ} (hf : ContDiffOn ℝ ∞ f Ω)
    {x : Fin n → ℝ} (hx : x ∈ Ω) : DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)

/-- The derivative of the extension by `0` is the derivative on `Ω`. -/
theorem fderiv_indicator_of_mem (hΩ : IsOpen Ω) (g : (Fin n → ℝ) → ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Ω) : fderiv ℝ (Ω.indicator g) x = fderiv ℝ g x :=
  Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (hΩ.mem_nhds hx)
    fun _ hy => indicator_of_mem hy g)

variable (Ω) in
/-- **The partial derivative `∂ᵢ` on `C^∞(Ω)`**. -/
def smoothOnZeroPartial (hΩ : IsOpen Ω) (i : Fin n) : Module.End ℝ (smoothOnZero Ω) where
  toFun f := ⟨Ω.indicator (fun x => fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1)),
    indicator_mem_smoothOnZero (contDiffOn_fderiv_apply_single hΩ f.2.1 i)⟩
  map_add' f g := by
    ext x
    change Ω.indicator ((fun x => fderiv ℝ ((f : (Fin n → ℝ) → ℝ) + (g : (Fin n → ℝ) → ℝ)) x (Pi.single i 1))) x =
      Ω.indicator (fun x => fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1)) x +
        Ω.indicator (fun x => fderiv ℝ (g : (Fin n → ℝ) → ℝ) x (Pi.single i 1)) x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx,
        fderiv_add (differentiableAt_of_mem hΩ f.2.1 hx)
          (differentiableAt_of_mem hΩ g.2.1 hx)]
      rfl
    · simp [indicator_of_notMem hx]
  map_smul' c f := by
    ext x
    change Ω.indicator ((fun x => fderiv ℝ (c • (f : (Fin n → ℝ) → ℝ)) x (Pi.single i 1))) x =
      c * Ω.indicator (fun x => fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1)) x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, indicator_of_mem hx,
        fderiv_const_smul (differentiableAt_of_mem hΩ f.2.1 hx)]
      rfl
    · simp [indicator_of_notMem hx]

theorem smoothOnZeroPartial_apply_of_mem (hΩ : IsOpen Ω) (i : Fin n) (f : smoothOnZero Ω)
    {x : Fin n → ℝ} (hx : x ∈ Ω) :
    (smoothOnZeroPartial Ω hΩ i f : (Fin n → ℝ) → ℝ) x =
      fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single i 1) := by
  simp [smoothOnZeroPartial, indicator_of_mem hx]

theorem smoothOnZeroPartial_apply_of_notMem (hΩ : IsOpen Ω) (i : Fin n) (f : smoothOnZero Ω)
    {x : Fin n → ℝ} (hx : x ∉ Ω) : (smoothOnZeroPartial Ω hΩ i f : (Fin n → ℝ) → ℝ) x = 0 := by
  simp [smoothOnZeroPartial, indicator_of_notMem hx]

/-- The product of a function smooth on `Ω` and an element of `C^∞(Ω)`. -/
theorem mul_mem_smoothOnZero {v : (Fin n → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (f : smoothOnZero Ω) :
    (fun x => v x * (f : (Fin n → ℝ) → ℝ) x) ∈ smoothOnZero Ω :=
  ⟨hv.mul f.2.1, fun x hx => by simp [f.2.2 x hx]⟩

/-- **The multiplication by a function `v` smooth on `Ω`**. -/
def smoothMul {v : (Fin n → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) : Module.End ℝ (smoothOnZero Ω) where
  toFun f := ⟨fun x => v x * (f : (Fin n → ℝ) → ℝ) x, mul_mem_smoothOnZero hv f⟩
  map_add' f g := by ext x; simp [mul_add]
  map_smul' c f := by ext x; simp [mul_left_comm]

theorem smoothMul_apply {v : (Fin n → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (f : smoothOnZero Ω)
    (x : Fin n → ℝ) : (smoothMul hv f : (Fin n → ℝ) → ℝ) x = v x * (f : (Fin n → ℝ) → ℝ) x := rfl

theorem smoothMul_comm {v w : (Fin n → ℝ) → ℝ} (hv : ContDiffOn ℝ ∞ v Ω) (hw : ContDiffOn ℝ ∞ w Ω) :
    smoothMul hv * smoothMul hw = smoothMul hw * smoothMul hv := by
  refine LinearMap.ext fun f => ?_
  ext x
  simp only [mul_apply_eq_comp, smoothMul_apply]
  ring

theorem contDiffOn_coord (j : Fin n) : ContDiffOn ℝ ∞ (fun x : Fin n → ℝ => x j) Ω :=
  (contDiff_apply ℝ (fun _ => ℝ) j).contDiffOn

variable (Ω) in
/-- **The multiplication by the coordinate `xⱼ`** on `C^∞(Ω)`. -/
def smoothCoordMul (j : Fin n) : Module.End ℝ (smoothOnZero Ω) := smoothMul (contDiffOn_coord j)

/-- **Schwarz's theorem on `Ω`**: `∂ᵢ ∂ⱼ = ∂ⱼ ∂ᵢ` on `C^∞(Ω)`. -/
theorem smoothOnZeroPartial_comm (hΩ : IsOpen Ω) (i j : Fin n) :
    smoothOnZeroPartial Ω hΩ i * smoothOnZeroPartial Ω hΩ j =
      smoothOnZeroPartial Ω hΩ j * smoothOnZeroPartial Ω hΩ i := by
  refine LinearMap.ext fun f => ?_
  ext x
  by_cases hx : x ∈ Ω
  · simp only [mul_apply_eq_comp, smoothOnZeroPartial_apply_of_mem hΩ _ _ hx]
    have hf := f.2.1
    have hdd : DifferentiableAt ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x :=
      ((hf.fderiv_of_isOpen hΩ (m := ∞) (by simp)).contDiffAt (hΩ.mem_nhds hx)).differentiableAt
        (by simp)
    have h : ∀ k l : Fin n, fderiv ℝ ((smoothOnZeroPartial Ω hΩ k f : smoothOnZero Ω) :
        (Fin n → ℝ) → ℝ) x (Pi.single l 1) =
        fderiv ℝ (fderiv ℝ (f : (Fin n → ℝ) → ℝ)) x (Pi.single l 1) (Pi.single k 1) := by
      intro k l
      change fderiv ℝ (Ω.indicator (fun x => fderiv ℝ (f : (Fin n → ℝ) → ℝ) x (Pi.single k 1))) x _ = _
      rw [fderiv_indicator_of_mem hΩ _ hx]
      change fderiv ℝ (fun y => fderiv ℝ (f : (Fin n → ℝ) → ℝ) y (Pi.single k 1)) x _ = _
      rw [fderiv_clm_apply hdd (differentiableAt_const _)]
      simp
    rw [h, h]
    exact ((hf.contDiffAt (hΩ.mem_nhds hx)).isSymmSndFDerivAt (by simp)) _ _
  · simp [smoothOnZeroPartial_apply_of_notMem hΩ _ _ hx]

/-- **`[∂ᵢ, xⱼ] = δᵢⱼ`** on `C^∞(Ω)`. -/
theorem smoothOnZeroPartial_coordMul (hΩ : IsOpen Ω) (i j : Fin n) :
    smoothOnZeroPartial Ω hΩ i * smoothCoordMul Ω j =
      smoothCoordMul Ω j * smoothOnZeroPartial Ω hΩ i + if i = j then 1 else 0 := by
  refine LinearMap.ext fun f => ?_
  ext x
  by_cases hx : x ∈ Ω
  · simp only [mul_apply_eq_comp, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      smoothOnZeroPartial_apply_of_mem hΩ _ _ hx, smoothCoordMul, smoothMul_apply]
    have hfd := differentiableAt_of_mem hΩ f.2.1 hx
    change fderiv ℝ (fun y => y j * (f : (Fin n → ℝ) → ℝ) y) x (Pi.single i 1) = _
    rw [fderiv_fun_mul (differentiableAt_apply j x) hfd,
      show fderiv ℝ (fun y : Fin n → ℝ => y j) x = ContinuousLinearMap.proj j from
        (hasFDerivAt_apply j x).fderiv]
    split_ifs with h
    · subst h; simp [add_comm]
    · simp [Ne.symm h]
  · simp only [mul_apply_eq_comp, LinearMap.add_apply, Submodule.coe_add, Pi.add_apply,
      smoothOnZeroPartial_apply_of_notMem hΩ _ _ hx, smoothCoordMul, smoothMul_apply, mul_zero,
      zero_add]
    split_ifs <;> simp [f.2.2 x hx]

/-- **The coordinate operators on `C^∞(Ω)`**. -/
def smoothWeyl (hΩ : IsOpen Ω) : CoordinateWeyl (smoothOnZero Ω) n where
  D := smoothOnZeroPartial Ω hΩ
  X := smoothCoordMul Ω
  D_comm := smoothOnZeroPartial_comm hΩ
  X_comm _ _ := smoothMul_comm _ _
  D_X := smoothOnZeroPartial_coordMul hΩ

/-- **The calculus of the smooth forms on `Ω`**: `d`, `d*`, `E⌋`, … on `⋀(Ω)`. -/
abbrev smoothFormCalculus (hΩ : IsOpen Ω) :
    FormCalculus (Module.End ℝ (Finset (Fin n) → smoothOnZero Ω)) n :=
  (smoothWeyl hΩ).formCalculus

/-! ### Restriction to an open subset -/

section Restrict

variable {Ω' : Set (Fin n → ℝ)}

/-- **Restriction to `Ω' ⊆ Ω`**: `C^∞(Ω) → C^∞(Ω')`, `f ↦ 𝟙_{Ω'} f`. -/
def smoothOnZeroRestrict (h : Ω' ⊆ Ω) : smoothOnZero Ω →ₗ[ℝ] smoothOnZero Ω' where
  toFun f := ⟨Ω'.indicator f, indicator_mem_smoothOnZero (f.2.1.mono h)⟩
  map_add' f g := Subtype.ext (Set.indicator_add Ω' (f : (Fin n → ℝ) → ℝ) g)
  map_smul' c f := Subtype.ext (Set.indicator_const_smul Ω' c (f : (Fin n → ℝ) → ℝ))

theorem smoothOnZeroRestrict_apply_of_mem (h : Ω' ⊆ Ω) (f : smoothOnZero Ω) {x : Fin n → ℝ}
    (hx : x ∈ Ω') :
    (smoothOnZeroRestrict h f : (Fin n → ℝ) → ℝ) x = (f : (Fin n → ℝ) → ℝ) x :=
  Set.indicator_of_mem hx _

/-- `∂ᵢ` commutes with the restriction. -/
theorem smoothOnZeroPartial_restrict (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω) (h : Ω' ⊆ Ω) (i : Fin n)
    (f : smoothOnZero Ω) :
    smoothOnZeroPartial Ω' hΩ' i (smoothOnZeroRestrict h f) =
      smoothOnZeroRestrict h (smoothOnZeroPartial Ω hΩ i f) := by
  refine Subtype.ext (funext fun x => ?_)
  by_cases hx : x ∈ Ω'
  · rw [smoothOnZeroPartial_apply_of_mem hΩ' _ _ hx, smoothOnZeroRestrict_apply_of_mem h _ hx,
      smoothOnZeroPartial_apply_of_mem hΩ _ _ (h hx)]
    exact congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ => L (Pi.single i 1))
      (fderiv_indicator_of_mem hΩ' _ hx)
  · rw [smoothOnZeroPartial_apply_of_notMem hΩ' _ _ hx]
    exact (Set.indicator_of_notMem hx _).symm

/-- **`d` commutes with the restriction of forms.** -/
theorem d_smoothOnZeroRestrict (hΩ' : IsOpen Ω') (hΩ : IsOpen Ω) (h : Ω' ⊆ Ω)
    (w : Finset (Fin n) → smoothOnZero Ω) :
    (smoothFormCalculus hΩ').d (fun A => smoothOnZeroRestrict h (w A)) =
      fun B => smoothOnZeroRestrict h ((smoothFormCalculus hΩ).d w B) := by
  funext B
  rw [CoordinateWeyl.d_apply, CoordinateWeyl.d_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [map_smul]
    exact congrArg _ (smoothOnZeroPartial_restrict hΩ' hΩ h i _)
  · rw [map_zero]

end Restrict

/-! ### Witnesses on `ℝⁿ` -/

section Witnesses

/-- The coordinate function `xⱼ` as a smooth function on `ℝⁿ`. -/
def coordSmooth (j : Fin n) : smoothOnZero (Set.univ : Set (Fin n → ℝ)) :=
  ⟨fun x => x j, contDiffOn_coord j, fun x hx => absurd (Set.mem_univ x) hx⟩

/-- A constant function on `ℝⁿ`. -/
def constSmooth (c : ℝ) : smoothOnZero (Set.univ : Set (Fin n → ℝ)) :=
  ⟨fun _ => c, contDiffOn_const, fun x hx => absurd (Set.mem_univ x) hx⟩

theorem smoothOnZeroPartial_coordSmooth (i j : Fin n) :
    smoothOnZeroPartial Set.univ isOpen_univ i (coordSmooth j) = constSmooth (if i = j then 1 else 0) := by
  ext x
  rw [smoothOnZeroPartial_apply_of_mem isOpen_univ _ _ (Set.mem_univ x)]
  change fderiv ℝ (fun y : Fin n → ℝ => y j) x (Pi.single i 1) = if i = j then 1 else 0
  rw [show fderiv ℝ (fun y : Fin n → ℝ => y j) x = ContinuousLinearMap.proj j from
    (hasFDerivAt_apply j x).fderiv]
  simp [Pi.single_apply, eq_comm]

theorem smoothOnZeroPartial_constSmooth (i : Fin n) (c : ℝ) :
    smoothOnZeroPartial Set.univ isOpen_univ i (constSmooth c) = 0 := by
  ext x
  rw [smoothOnZeroPartial_apply_of_mem isOpen_univ _ _ (Set.mem_univ x)]
  change fderiv ℝ (fun _ : Fin n → ℝ => c) x (Pi.single i 1) = 0
  simp

/-- **[BDS05, §3, p. 10], the first step of the definition of `d*` as printed**:
`d*(ω_A dx^A) = ∑_{j=1}^r (−1)^j ∂_{x_j}ω_A dx^{A∖{i_j}}`, with `∂_{x_j}` in place of `∂_{x_{i_j}}`;
for `A = {i₁} = {0}` on `ℝ²` it reads `d*(ω dx⁰) = −∂_{x₁}ω`, false for `ω = x₀`, where `d*` (the
operator `∑ⱼ (dxʲ •)∂ⱼ` the paper identifies with it on p. 12) gives `−∂_{x₀}x₀ = −1`. -/
theorem not_forall_dStar_single_printed :
    ¬ ∀ f : smoothOnZero (Set.univ : Set (Fin 2 → ℝ)),
      (smoothFormCalculus isOpen_univ).dStar (Pi.single {0} f) =
        -Pi.single ∅ (smoothOnZeroPartial Set.univ isOpen_univ 1 f) := by
  intro h
  have h1 := congrArg (fun w => ((w ∅ : smoothOnZero _) : (Fin 2 → ℝ) → ℝ) 0) (h (coordSmooth 0))
  simp only [CoordinateWeyl.dStar_apply, smoothWeyl] at h1
  simp [Fin.sum_univ_two, smoothOnZeroPartial_coordSmooth, wedgeSign, constSmooth] at h1

/-- The correct coefficients of `d*` on `ω_B dx^B`: `d*(ω_B dx^B) = ∑_{i ∈ B} −ε(i, B∖{i}) ∂ᵢω_B dx^{B∖{i}}`,
the paper's `∑ₖ (−1)ᵏ ∂_{x_{iₖ}} ω_B dx^{B∖{iₖ}}`. -/
theorem dStar_single {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (B : Finset (Fin n)) (f : smoothOnZero Ω) :
    (smoothFormCalculus hΩ).dStar (Pi.single B f) =
      ∑ i ∈ B, Pi.single (B.erase i) (-(wedgeSign i (B.erase i)) • smoothOnZeroPartial Ω hΩ i f) := by
  funext A
  rw [CoordinateWeyl.dStar_apply, Finset.sum_apply, ← Finset.sum_neg_distrib,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ B)]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (· ∉ B)) fun i hi => ?_, add_zero]
  · refine Finset.sum_congr rfl fun i hiB => ?_
    simp only [smoothWeyl, Pi.single_apply]
    by_cases hiA : i ∈ A
    · have : A ≠ B.erase i := fun h => Finset.notMem_erase i B (h ▸ hiA)
      simp [hiA, this]
    · by_cases hAB : insert i A = B
      · have hA : A = B.erase i := by rw [← hAB, Finset.erase_insert hiA]
        subst hAB
        simp only [hiA, ↓reduceIte, Finset.erase_insert hiA]
        exact (neg_smul _ _).symm
      · have hA : A ≠ B.erase i := fun h => hAB (by rw [h, Finset.insert_erase hiB])
        simp [hiA, hAB, hA]
  · have hiB : i ∉ B := (Finset.mem_filter.1 hi).2
    simp only [smoothWeyl, Pi.single_apply]
    split_ifs with hiA h
    · simp
    · exact absurd (h ▸ Finset.mem_insert_self i A) hiB
    · simp

end Witnesses

section Witnesses2

/-- No forms of degree above `n`. -/
theorem IsFormDegree.eq_zero {S : Type*} [AddCommGroup S] {r : ℕ} {w : Finset (Fin n) → S}
    (hw : IsFormDegree r w) (hr : n < r) : w = 0 := by
  funext A
  refine hw A fun h => ?_
  have := A.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

local notation "𝕌" => smoothFormCalculus (isOpen_univ : IsOpen (Set.univ : Set (Fin 2 → ℝ)))

theorem laplacian_single_coordSmooth (B : Finset (Fin n)) (j : Fin n) :
    (smoothFormCalculus (isOpen_univ : IsOpen (Set.univ : Set (Fin n → ℝ)))).laplacian
      (Pi.single B (coordSmooth j)) = 0 := by
  funext A
  rw [CoordinateWeyl.laplacian_apply]
  simp only [smoothWeyl, Pi.single_apply]
  split_ifs
  · simp [smoothOnZeroPartial_coordSmooth, smoothOnZeroPartial_constSmooth]
  · simp

theorem d_dStar_eq_neg_laplacian {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (w : Finset (Fin n) → smoothOnZero Ω) (hw : (smoothFormCalculus hΩ).d w = 0) :
    (smoothFormCalculus hΩ).d ((smoothFormCalculus hΩ).dStar w) =
      -(smoothFormCalculus hΩ).laplacian w := by
  have h := LinearMap.congr_fun (smoothFormCalculus hΩ).d_mul_dStar_add_dStar_mul_d w
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, hw, map_zero,
    add_zero] at h
  exact h

theorem dStar_d_eq_neg_laplacian {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    (w : Finset (Fin n) → smoothOnZero Ω) (hw : (smoothFormCalculus hΩ).dStar w = 0) :
    (smoothFormCalculus hΩ).dStar ((smoothFormCalculus hΩ).d w) =
      -(smoothFormCalculus hΩ).laplacian w := by
  have h := LinearMap.congr_fun (smoothFormCalculus hΩ).d_mul_dStar_add_dStar_mul_d w
  simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.neg_apply, hw, map_zero,
    zero_add] at h
  exact h

/-- **The remark after Proposition 5.1 as printed** [BDS05, §5, p. 22]: "`dω^r = 0` iff the
`(r + 1)`-form `a^{r+1}` of the Helmholtz decomposition is harmonic"; false on `ℝ²` for `r = 1`,
`a = x₀ dx⁰ ∧ dx¹`, `b = 0`: `ω = d*a = −dx¹` is closed, `d*a ≠ 0`. -/
theorem not_forall_d_eq_zero_iff_harmonic_printed :
    ¬ ∀ (w a b : Finset (Fin 2) → smoothOnZero (Set.univ : Set (Fin 2 → ℝ))),
      IsFormDegree 1 w → IsFormDegree 2 a → IsFormDegree 0 b → (𝕌).d a = 0 → (𝕌).dStar b = 0 →
      w = (𝕌).dStar a + (𝕌).d b → ((𝕌).d w = 0 ↔ (𝕌).d a = 0 ∧ (𝕌).dStar a = 0) := by
  intro h
  have ha : IsFormDegree 2 (Pi.single {0, 1} (coordSmooth 0) :
      Finset (Fin 2) → smoothOnZero (Set.univ : Set (Fin 2 → ℝ))) := fun A hA => by
    have : A ≠ {0, 1} := fun h' => hA (by rw [h']; decide)
    simp [this]
  have hda := ((smoothWeyl isOpen_univ).isFormDegree_d ha).eq_zero (by norm_num)
  have key := (h _ _ 0 ((smoothWeyl isOpen_univ).isFormDegree_dStar ha) ha (fun _ _ => rfl) hda
    (map_zero _) (by rw [map_zero, add_zero])).1 (by
      rw [d_dStar_eq_neg_laplacian _ _ hda, laplacian_single_coordSmooth, neg_zero])
  have h1 := congrArg (fun w => ((w {1} : smoothOnZero _) : (Fin 2 → ℝ) → ℝ) 0) key.2
  simp only [CoordinateWeyl.dStar_apply, smoothWeyl] at h1
  simp [Fin.sum_univ_two, Pi.single_apply, smoothOnZeroPartial_coordSmooth, wedgeSign,
    constSmooth] at h1

/-- **The same remark for `d*`, as printed** [BDS05, §5, p. 22]: "`d*ω^r = 0` iff `b^{r−1}` is
harmonic"; false on `ℝ²` for `r = 1`, `a = 0`, `b = x₀`: `ω = db = dx⁰` is co-closed, `db ≠ 0`. -/
theorem not_forall_dStar_eq_zero_iff_harmonic_printed :
    ¬ ∀ (w a b : Finset (Fin 2) → smoothOnZero (Set.univ : Set (Fin 2 → ℝ))),
      IsFormDegree 1 w → IsFormDegree 2 a → IsFormDegree 0 b → (𝕌).d a = 0 → (𝕌).dStar b = 0 →
      w = (𝕌).dStar a + (𝕌).d b → ((𝕌).dStar w = 0 ↔ (𝕌).d b = 0 ∧ (𝕌).dStar b = 0) := by
  intro h
  have hb : IsFormDegree 0 (Pi.single ∅ (coordSmooth 0) :
      Finset (Fin 2) → smoothOnZero (Set.univ : Set (Fin 2 → ℝ))) := fun A hA => by
    have : A ≠ ∅ := fun h' => hA (by rw [h']; rfl)
    simp [this]
  have hsb : (𝕌).dStar (Pi.single ∅ (coordSmooth 0)) = 0 := by rw [dStar_single]; rfl
  have key := (h _ 0 _ ((smoothWeyl isOpen_univ).isFormDegree_d hb) (fun _ _ => rfl) hb
    (map_zero _) hsb (by rw [map_zero, zero_add])).1 (by
      rw [dStar_d_eq_neg_laplacian _ _ hsb, laplacian_single_coordSmooth, neg_zero])
  have h1 := congrArg (fun w => ((w {0} : smoothOnZero _) : (Fin 2 → ℝ) → ℝ) 0) key.1
  simp only [CoordinateWeyl.d_apply, smoothWeyl] at h1
  simp [Pi.single_apply, smoothOnZeroPartial_coordSmooth, wedgeSign, constSmooth] at h1

/-- **The direction that holds**: if `a` (resp. `b`) is harmonic then `dω = 0` (resp. `d*ω = 0`);
in general `dω = dd*a` and `d*ω = d*db`. -/
theorem form_d_eq_zero_of_helmholtz {Ω : Set (Fin n → ℝ)} (hΩ : IsOpen Ω)
    {w a b : Finset (Fin n) → smoothOnZero Ω}
    (hw : w = (smoothFormCalculus hΩ).dStar a + (smoothFormCalculus hΩ).d b) :
    (smoothFormCalculus hΩ).d w = (smoothFormCalculus hΩ).d ((smoothFormCalculus hΩ).dStar a) ∧
      (smoothFormCalculus hΩ).dStar w =
        (smoothFormCalculus hΩ).dStar ((smoothFormCalculus hΩ).d b) := by
  have hdd : ∀ v, (smoothFormCalculus hΩ).d ((smoothFormCalculus hΩ).d v) = 0 := fun v => by
    rw [← mul_apply_eq_comp, FormCalculus.d_mul_d, LinearMap.zero_apply]
  have hss : ∀ v, (smoothFormCalculus hΩ).dStar ((smoothFormCalculus hΩ).dStar v) = 0 := fun v => by
    rw [← mul_apply_eq_comp, FormCalculus.dStar_mul_dStar, LinearMap.zero_apply]
  subst hw
  rw [map_add, map_add, hdd, hss, add_zero, zero_add]
  exact ⟨rfl, rfl⟩

end Witnesses2

end ClassicalAnalysis
