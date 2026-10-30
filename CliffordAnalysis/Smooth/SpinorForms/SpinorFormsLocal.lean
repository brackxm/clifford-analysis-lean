/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsMonogenic
public import CliffordAnalysis.Smooth.Local

/-!
# Spinor-valued differential forms on an open set and the complex of monogenic forms

[DSS92, IV.2, Definition 2.2, p. 369; IV.3, Definition 3.4, p. 376; IV.4, Theorem 4.4, p. 379]:
the source's forms are `ℰ^k(Ω)`, smooth `Cl_{0,m}`-valued forms on an open set `Ω ⊆ ℝ^m`. Their
coefficients are the functions smooth on `Ω`, read on `Ω`: the quotient `C^∞(Ω; Cl_{0,m})` of the
functions smooth on `Ω` (`smoothOnSubmodule`) by those vanishing on `Ω` (`vanishingOnSubmodule`),
a left `Cl_{0,m}`-module. The coordinate derivatives `smoothPartial` descend to Clifford-linear
maps of it (`smoothPartialOn`) that commute (Clairaut on `Ω`), so the de Rham complex, the
splitting of `SpinorFormsMonogenic.lean` and the monogenic forms are available on `Ω`.

* `smoothOnSubmodule`, `vanishingOnSubmodule`, `SmoothFunctionsOn` — `C^∞(Ω; Cl_{0,m})`;
  `mk_eq_mk_iff` — two classes agree exactly when the functions agree on `Ω`.
* `smoothPartial_add_of_cliffordSmoothOn`, `smoothPartial_clifford_smul_of_cliffordSmoothOn`,
  `smoothPartial_comm_of_cliffordSmoothOn` — on `Ω`, `∂_i` is additive, Clifford-linear, and the
  `∂_i` commute, for functions smooth on `Ω`.
* `smoothPartialOn`, `smoothPartialOn_mk`, `smoothPartialOn_comm` — the derivations of
  `C^∞(Ω; Cl_{0,m})`.
* `formDeriv_formDeriv_smoothPartialOn` — **`d² = 0` on `Ω`**.
* `euclideanDirac_smoothPartialOn_mk_eq_zero_iff` — the Dirac operator of the class of `f` is
  zero exactly when `smoothDirac f = 0` on `Ω`.
* `isMonogenicForm_zeroForm_mk_iff` — **`M^0(Ω)` is the space of monogenic functions on `Ω`**
  (for `m ≥ 3`, or `m = 2` with the forms `M`).
* `IsMonogenicForm.formDeriv_smoothPartialOn` — **the complex of monogenic forms on `Ω`**:
  `d M^k(Ω) ⊆ M^{k+1}(Ω)`.

## Deviations from the source

A coefficient is a class of functions smooth on `Ω` modulo those vanishing on `Ω`, rather than a
function on `Ω`; for open `Ω` the derivatives only see the restriction to `Ω`
(`smoothPartial_eqOn_of_eqOn`), so the two descriptions carry the same information.

See the reference key in `references.md`.
-/

@[expose] public section

open scoped Topology

noncomputable section

namespace CliffordAnalysis

variable {m : ℕ} (Ω : Set (EuclideanPoint m))

/-- The functions smooth on `Ω`, a left `Cl_{0,m}`-module under pointwise left multiplication. -/
def smoothOnSubmodule :
    Submodule (EuclideanCliffordAlgebra m) (EuclideanPoint m → EuclideanCliffordAlgebra m) where
  carrier := {f | CliffordSmoothOn f Ω}
  add_mem' hf hg := CliffordSmoothOn.add hf hg
  zero_mem' := cliffordSmoothOn_const 0 Ω
  smul_mem' a _ hf := CliffordSmoothOn.clifford_smul hf a

/-- The functions smooth on `Ω` that vanish on `Ω`. -/
def vanishingOnSubmodule : Submodule (EuclideanCliffordAlgebra m) (smoothOnSubmodule Ω) where
  carrier := {f | Set.EqOn (f : EuclideanPoint m → EuclideanCliffordAlgebra m) 0 Ω}
  add_mem' {f g} hf hg x hx := by
    simp only [Submodule.coe_add, Pi.add_apply, hf hx, hg hx, Pi.zero_apply, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a f hf x hx := by
    simp only [SetLike.val_smul, Pi.smul_apply, hf hx, Pi.zero_apply, smul_zero]

/-- **`C^∞(Ω; Cl_{0,m})`**: the functions smooth on `Ω`, read on `Ω`. -/
abbrev SmoothFunctionsOn := smoothOnSubmodule Ω ⧸ vanishingOnSubmodule Ω

variable {Ω}

theorem mem_vanishingOnSubmodule {f : smoothOnSubmodule Ω} :
    f ∈ vanishingOnSubmodule Ω ↔
      Set.EqOn (f : EuclideanPoint m → EuclideanCliffordAlgebra m) 0 Ω :=
  Iff.rfl

/-- Two classes agree exactly when the functions agree on `Ω`. -/
theorem mk_eq_mk_iff {f g : smoothOnSubmodule Ω} :
    (Submodule.Quotient.mk f : SmoothFunctionsOn Ω) = Submodule.Quotient.mk g ↔
      Set.EqOn (f : EuclideanPoint m → EuclideanCliffordAlgebra m) g Ω := by
  rw [Submodule.Quotient.eq, mem_vanishingOnSubmodule]
  constructor
  · intro h x hx
    have := h hx
    simp only [Submodule.coe_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
    exact this
  · intro h x hx
    simp only [Submodule.coe_sub, Pi.sub_apply, Pi.zero_apply, h hx, sub_self]

theorem mk_eq_zero_iff {f : smoothOnSubmodule Ω} :
    (Submodule.Quotient.mk f : SmoothFunctionsOn Ω) = 0 ↔
      Set.EqOn (f : EuclideanPoint m → EuclideanCliffordAlgebra m) 0 Ω := by
  rw [Submodule.Quotient.mk_eq_zero, mem_vanishingOnSubmodule]

/-! ### `∂_i` on `Ω` -/

variable {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {x : EuclideanPoint m}

theorem smoothPartial_eventuallyEq_of_eventuallyEq (i : Fin m) (h : f =ᶠ[𝓝 x] g) :
    smoothPartial i f =ᶠ[𝓝 x] smoothPartial i g := by
  filter_upwards [Filter.Eventually.eventually_nhds h] with y hy
  exact smoothPartial_congr_of_eventuallyEq i hy

/-- On `Ω`, `∂_i (f + g) = ∂_i f + ∂_i g` for functions smooth on `Ω`. -/
theorem smoothPartial_add_of_cliffordSmoothOn (hΩ : IsOpen Ω) (hf : CliffordSmoothOn f Ω)
    (hg : CliffordSmoothOn g Ω) (i : Fin m) :
    Set.EqOn (smoothPartial i (fun y => f y + g y))
      (fun y => smoothPartial i f y + smoothPartial i g y) Ω := by
  intro x hx
  obtain ⟨F, hF, hfF⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  obtain ⟨G, hG, hgG⟩ := hg.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hsum : (fun y => f y + g y) =ᶠ[𝓝 x] fun y => F y + G y := hfF.add hgG
  simp only
  rw [smoothPartial_congr_of_eventuallyEq i hsum, smoothPartial_add i hF hG,
    smoothPartial_congr_of_eventuallyEq i hfF, smoothPartial_congr_of_eventuallyEq i hgG]

/-- On `Ω`, `∂_i (a f) = a ∂_i f` for a function smooth on `Ω`. -/
theorem smoothPartial_clifford_smul_of_cliffordSmoothOn (hΩ : IsOpen Ω)
    (hf : CliffordSmoothOn f Ω) (a : EuclideanCliffordAlgebra m) (i : Fin m) :
    Set.EqOn (smoothPartial i (fun y => a • f y)) (fun y => a • smoothPartial i f y) Ω := by
  intro x hx
  obtain ⟨F, hF, hfF⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hs : (fun y => a • f y) =ᶠ[𝓝 x] fun y => a • F y := hfF.fun_comp (a • ·)
  simp only
  rw [smoothPartial_congr_of_eventuallyEq i hs, smoothPartial_clifford_smul i hF a,
    smoothPartial_congr_of_eventuallyEq i hfF]

/-- **Clairaut on `Ω`**: `∂_i ∂_j f = ∂_j ∂_i f` on `Ω` for a function smooth on `Ω`. -/
theorem smoothPartial_comm_of_cliffordSmoothOn (hΩ : IsOpen Ω) (hf : CliffordSmoothOn f Ω)
    (i j : Fin m) :
    Set.EqOn (smoothPartial i (smoothPartial j f)) (smoothPartial j (smoothPartial i f)) Ω := by
  intro x hx
  obtain ⟨F, hF, hfF⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  rw [smoothPartial_congr_of_eventuallyEq i (smoothPartial_eventuallyEq_of_eventuallyEq j hfF),
    smoothPartial_congr_of_eventuallyEq j (smoothPartial_eventuallyEq_of_eventuallyEq i hfF),
    smoothPartial_comm i j hF]

/-- `∂_i` from the functions smooth on `Ω` to `C^∞(Ω; Cl_{0,m})`. -/
def smoothPartialOnAux (hΩ : IsOpen Ω) (i : Fin m) :
    smoothOnSubmodule Ω →ₗ[EuclideanCliffordAlgebra m] SmoothFunctionsOn Ω where
  toFun f := Submodule.Quotient.mk ⟨smoothPartial i f, CliffordSmoothOn.smoothPartial f.2 hΩ i⟩
  map_add' f g := by
    rw [← Submodule.Quotient.mk_add, mk_eq_mk_iff]
    exact smoothPartial_add_of_cliffordSmoothOn hΩ f.2 g.2 i
  map_smul' a f := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, mk_eq_mk_iff]
    exact smoothPartial_clifford_smul_of_cliffordSmoothOn hΩ f.2 a i

/-- **The coordinate derivative `∂_i` of `C^∞(Ω; Cl_{0,m})`**, a Clifford-linear map. -/
def smoothPartialOn (hΩ : IsOpen Ω) (i : Fin m) :
    SmoothFunctionsOn Ω →ₗ[EuclideanCliffordAlgebra m] SmoothFunctionsOn Ω :=
  (vanishingOnSubmodule Ω).liftQ (smoothPartialOnAux hΩ i) fun f hf => by
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0
    rw [mk_eq_zero_iff]
    intro x hx
    have h := smoothPartial_eqOn_of_eqOn hΩ ((mem_vanishingOnSubmodule).1 hf) i hx
    show smoothPartial i f x = 0
    rw [h]
    exact congrFun (smoothPartial_const (n := m) i 0) x

theorem smoothPartialOn_mk (hΩ : IsOpen Ω) (i : Fin m) (f : smoothOnSubmodule Ω) :
    smoothPartialOn hΩ i (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk ⟨smoothPartial i f, CliffordSmoothOn.smoothPartial f.2 hΩ i⟩ :=
  rfl

/-- The derivations of `C^∞(Ω; Cl_{0,m})` commute. -/
theorem smoothPartialOn_comm (hΩ : IsOpen Ω) (i j : Fin m) (v : SmoothFunctionsOn Ω) :
    smoothPartialOn hΩ i (smoothPartialOn hΩ j v) =
      smoothPartialOn hΩ j (smoothPartialOn hΩ i v) := by
  induction v using Submodule.Quotient.induction_on with
  | H f =>
    rw [smoothPartialOn_mk, smoothPartialOn_mk, smoothPartialOn_mk, smoothPartialOn_mk,
      mk_eq_mk_iff]
    exact smoothPartial_comm_of_cliffordSmoothOn hΩ f.2 i j

/-- **`d² = 0` for forms on `Ω`**. -/
theorem formDeriv_formDeriv_smoothPartialOn (hΩ : IsOpen Ω)
    (w : Finset (Fin m) → SmoothFunctionsOn Ω) :
    formDeriv (smoothPartialOn hΩ) (formDeriv (smoothPartialOn hΩ) w) = 0 :=
  formDeriv_formDeriv _ (smoothPartialOn_comm hΩ) w

/-- The Dirac operator of the class of `f` vanishes exactly when `smoothDirac f = 0` on `Ω`. -/
theorem euclideanDirac_smoothPartialOn_mk_eq_zero_iff (hΩ : IsOpen Ω) (f : smoothOnSubmodule Ω) :
    euclideanDirac (smoothPartialOn hΩ) (Submodule.Quotient.mk f : SmoothFunctionsOn Ω) = 0 ↔
      Set.EqOn (smoothDirac (f : EuclideanPoint m → EuclideanCliffordAlgebra m)) 0 Ω := by
  have key : (vanishingOnSubmodule Ω).mkQ (∑ i, CliffordAlgebra.ι (euclideanQuadraticForm m)
      (standardBasisVector i) • (⟨smoothPartial i f, CliffordSmoothOn.smoothPartial f.2 hΩ i⟩ :
        smoothOnSubmodule Ω)) =
      euclideanDirac (smoothPartialOn hΩ) (Submodule.Quotient.mk f : SmoothFunctionsOn Ω) := by
    rw [map_sum, euclideanDirac_eq_sum]
    simp only [map_smul, Submodule.mkQ_apply, smoothPartialOn_mk]
  rw [← key, Submodule.mkQ_apply, mk_eq_zero_iff]
  constructor
  · intro h x hx
    have := h hx
    simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply] at this
    simpa [smoothDirac] using this
  · intro h x hx
    have := h hx
    simp only [smoothDirac, Pi.zero_apply] at this
    simpa [Submodule.coe_sum, Finset.sum_apply] using this

/-- **`M^0(Ω)` is the space of monogenic functions on `Ω`** ([DSS92, IV.3, p. 376]): for `m ≥ 3`,
or `m = 2` with the forms `M`, the class of a function smooth on `Ω` is a monogenic `0`-form
exactly when the function is monogenic on `Ω`. -/
theorem isMonogenicForm_zeroForm_mk_iff (hΩ : IsOpen Ω) {b : Bool}
    (h : 3 ≤ m ∨ (m = 2 ∧ b = false)) (f : smoothOnSubmodule Ω) :
    IsMonogenicForm (smoothPartialOn hΩ) b 0
        (zeroForm (Submodule.Quotient.mk f : SmoothFunctionsOn Ω)) ↔
      SmoothMonogenicOnNhd (f : EuclideanPoint m → EuclideanCliffordAlgebra m) Ω := by
  rw [isMonogenicForm_zeroForm_iff _ h, euclideanDirac_smoothPartialOn_mk_eq_zero_iff,
    smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  exact ⟨fun h' => ⟨f.2, h'⟩, fun h' => h'.2⟩

/-- **The complex of monogenic forms on `Ω`** ([DSS92, IV.4, Theorem 4.4, p. 379]):
`d M^k(Ω) ⊆ M^{k+1}(Ω)`. -/
theorem IsMonogenicForm.formDeriv_smoothPartialOn (hΩ : IsOpen Ω) {b : Bool} {k : ℕ}
    {w : Finset (Fin m) → SmoothFunctionsOn Ω} (hw : IsMonogenicForm (smoothPartialOn hΩ) b k w) :
    IsMonogenicForm (smoothPartialOn hΩ) b (k + 1)
      (CliffordAnalysis.formDeriv (smoothPartialOn hΩ) w) :=
  IsMonogenicForm.formDeriv _ (smoothPartialOn_comm hΩ) hw

end CliffordAnalysis
