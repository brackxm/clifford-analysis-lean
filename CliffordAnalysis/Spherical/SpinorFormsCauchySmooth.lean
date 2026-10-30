/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SpinorForms.SpinorFormsCauchy
public import CliffordAnalysis.Smooth.SpinorForms.SpinorFormsSmooth
public import CliffordAnalysis.Smooth.SpinorForms.SpinorFormsLocal
public import CliffordAnalysis.Smooth.RightDirac
public import CliffordAnalysis.Spherical.CauchyKernel

/-!
# The Cauchy theorem for smooth monogenic forms

[DSS92, IV.5, Theorem 5.1, p. 380]: for smooth `Cl_{0,m}`-valued forms on `ℝ^m`, the wedge
product `ω ∧ τ` of a right monogenic `k`-form `ω` and a left monogenic `(m − k − 1)`-form `τ` is
closed. The pairing `β(r, s) = r~ s` of smooth functions is balanced and obeys the Leibniz rule, so
the algebraic theorem `formDeriv_formPairing_eq_zero` (`Euclidean/SpinorForms/SpinorFormsCauchy.lean`) applies
to `ω~ ∧_β τ`, whose coefficients are those of `ω ∧ τ`.

* `smoothReverseForm` — the coefficientwise reversion `ω~` of a smooth form.
* `smoothReverseMul`, `smoothReversePairing` — `β(r, s) = r~ s`;
  `smoothReversePairing_gen_smul` (balanced) and `smoothPartialLinear_smoothReversePairing` (the
  Leibniz rule).
* `smoothFormWedge`, `coe_smoothFormWedge` — **the wedge**
  `(ω ∧ τ)_C = ∑_{A ⊆ C} τ(A, C ∖ A) ω_A τ_{C∖A}`.
* `IsRightMonogenicForm` — `ω` right monogenic: `ω~` monogenic;
  `isRightMonogenicForm_zeroForm_iff` — the right monogenic `0`-forms are the right monogenic
  functions, `f ∂_x = 0`.
* `formDeriv_smoothFormWedge_eq_zero` — **Theorem 5.1**: `d(ω ∧ τ) = 0`.
* `formDeriv_smoothFormWedge_zeroForm_dxWedge_eq_zero` — the case `k = 0`, `m ≥ 3`: for `f` right
  and `g` left monogenic, `f ∧ (dx)^{m−1} g` is closed, the Cauchy theorem for monogenic functions
  ([DSS92, II.0.2.1, Corollary 1, p. 145]) in the form of `(dx)^{m−1} = ±(m − 1)! e_{[m]} dσ`.
* `smoothOnReversePairing`, `smoothOnReversePairing_gen_smul`,
  `smoothPartialOn_smoothOnReversePairing` — the pairing on `C^∞(Ω; Cl_{0,m})`, the classes of
  functions smooth on an open `Ω` (`Smooth/SpinorForms/SpinorFormsLocal.lean`), balanced and Leibniz;
  `IsRightMonogenicFormOn`, `IsMonogenicFormOn` — monogenic forms on `Ω`.
* `formWedgeFun`, `formWedgeOn`, `cliffordSmoothOn_formWedgeFun`, `formDerivTop` — the coefficients
  of `ω ∧ τ` as functions, smooth on `Ω`, and the top coefficient of `dη`.
* `formDerivTop_formWedgeFun_eqOn_zero` — **Theorem 5.1 on an open set**: `d(ω ∧ τ) = 0` on `Ω`.

## Deviations from the source

The source defines the right monogenic forms through the right actions of `dx` and `∂_x`; here
`ω` is right monogenic when its reversion is left monogenic, which is the same condition since
reversion carries the right operators to the left ones up to signs depending only on the degree
(`reverse_dxWedgeRight`, `reverse_diracContractRight`, `reverse_smoothDirac_apply`) and commutes
with `d`. The forms of the first part are defined on all of `ℝ^m`, those of the second on an open
`Ω`, as classes modulo functions vanishing on `Ω`. The module sits in `Spherical/` because the
smoothness of products, `CliffordSmooth.mul`, is proved in `Spherical/CauchyKernel.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

/-- The generator `e_i` of `Cl_{0,m}`. -/
local notation "𝔢" i:max => CliffordAlgebra.ι (euclideanQuadraticForm _) (standardBasisVector i)

/-- **The reversion of a smooth form**, coefficientwise: `(w~)_A = (w_A)~`. -/
def smoothReverseForm (w : Finset (Fin m) → smoothCliffordSubmodule m) (A : Finset (Fin m)) :
    smoothCliffordSubmodule m :=
  ⟨smoothReverse (w A), (w A).2.comp_linearMap CliffordAlgebra.reverse⟩

@[simp]
theorem coe_smoothReverseForm (w : Finset (Fin m) → smoothCliffordSubmodule m)
    (A : Finset (Fin m)) :
    (smoothReverseForm w A : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      smoothReverse (w A) :=
  rfl

theorem smoothReverseForm_smoothReverseForm (w : Finset (Fin m) → smoothCliffordSubmodule m) :
    smoothReverseForm (smoothReverseForm w) = w := by
  funext A
  exact Subtype.ext (smoothReverse_smoothReverse _)

/-- The product `r~ s` of smooth functions. -/
def smoothReverseMul (r s : smoothCliffordSubmodule m) : smoothCliffordSubmodule m :=
  ⟨fun x => CliffordAlgebra.reverse ((r : EuclideanPoint m → EuclideanCliffordAlgebra m) x) *
      (s : EuclideanPoint m → EuclideanCliffordAlgebra m) x,
    CliffordSmooth.mul (r.2.comp_linearMap CliffordAlgebra.reverse) s.2⟩

/-- **The pairing `β(r, s) = r~ s`** of smooth functions, biadditive. Through it a right form `w`
pairs with a left form `v` as `w~ ∧_β v`, with coefficients `∑ τ(A, C ∖ A) w_A v_{C∖A}`. -/
def smoothReversePairing :
    smoothCliffordSubmodule m →+ smoothCliffordSubmodule m →+ smoothCliffordSubmodule m :=
  AddMonoidHom.mk' (fun r => AddMonoidHom.mk' (smoothReverseMul r) fun s s' => by
      ext x
      simp [smoothReverseMul, mul_add])
    fun r r' => by
      ext s x
      simp [smoothReverseMul, add_mul]

@[simp]
theorem coe_smoothReversePairing (r s : smoothCliffordSubmodule m) :
    (smoothReversePairing r s : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      fun x => CliffordAlgebra.reverse ((r : EuclideanPoint m → EuclideanCliffordAlgebra m) x) *
        (s : EuclideanPoint m → EuclideanCliffordAlgebra m) x :=
  rfl

/-- The pairing is balanced: `(e_i r)~ s = r~ (e_i s)`. -/
theorem smoothReversePairing_gen_smul (i : Fin m) (r s : smoothCliffordSubmodule m) :
    smoothReversePairing (𝔢 i • r) s = smoothReversePairing r (𝔢 i • s) := by
  ext x
  simp only [coe_smoothReversePairing, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]

/-- The Leibniz rule: `∂_i (r~ s) = (∂_i r)~ s + r~ (∂_i s)`. -/
theorem smoothPartialLinear_smoothReversePairing (i : Fin m) (r s : smoothCliffordSubmodule m) :
    smoothPartialLinear m i (smoothReversePairing r s) =
      smoothReversePairing (smoothPartialLinear m i r) s +
        smoothReversePairing r (smoothPartialLinear m i s) := by
  ext x
  have hr := r.2.differentiable_cliffordCoordinates x
  have hs := s.2.differentiable_cliffordCoordinates x
  simp only [smoothPartialLinear_coe, coe_smoothReversePairing, Submodule.coe_add, Pi.add_apply]
  rw [show (fun x => CliffordAlgebra.reverse
      ((r : EuclideanPoint m → EuclideanCliffordAlgebra m) x) *
      (s : EuclideanPoint m → EuclideanCliffordAlgebra m) x) =
      fun y => smoothReverse (r : EuclideanPoint m → EuclideanCliffordAlgebra m) y *
        (s : EuclideanPoint m → EuclideanCliffordAlgebra m) y from rfl,
    smoothPartial_mul_apply i (differentiableAt_cliffordCoordinates_smoothReverse hr) hs]
  congr 2
  exact smoothPartial_comp_linearMap_apply i CliffordAlgebra.reverse hr

/-- **The wedge of a right form and a left form**, smooth `Cl_{0,m}`-valued coefficients:
`(ω ∧ τ)_C = ∑_{A ⊆ C} τ(A, C ∖ A) ω_A τ_{C∖A}`, the coefficients of
`∑_{A, B} ω_A τ_B dx_A ∧ dx_B`; it is `ω~ ∧_β τ` for `β(r, s) = r~ s`. -/
def smoothFormWedge (ω τ : Finset (Fin m) → smoothCliffordSubmodule m) :
    Finset (Fin m) → smoothCliffordSubmodule m :=
  formPairing smoothReversePairing (smoothReverseForm ω) τ

theorem coe_smoothFormWedge (ω τ : Finset (Fin m) → smoothCliffordSubmodule m)
    (C : Finset (Fin m)) :
    (smoothFormWedge ω τ C : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      ∑ A ∈ C.powerset, wedgeSignZ A (C \ A) •
        fun x => (ω A : EuclideanPoint m → EuclideanCliffordAlgebra m) x *
          (τ (C \ A) : EuclideanPoint m → EuclideanCliffordAlgebra m) x := by
  simp only [smoothFormWedge, formPairing, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    coe_smoothReversePairing, coe_smoothReverseForm, smoothReverse, CliffordAlgebra.reverse_reverse]

/-- **Right monogenic forms**: `ω` is a right monogenic `k`-form when its reversion `ω~` is a
(left) monogenic `k`-form. Reversion carries `ω ∧ dx`, `ω ⌞ ∂_x` and `ω ∂_x` to `± dx ∧ ω~`,
`± ∂_x ⌟ ω~` and `∂_x ω~` (`reverse_dxWedgeRight`, `reverse_diracContractRight`,
`reverse_smoothDirac_apply`) and commutes with `d`, so the source's right pieces `ℰ^{k,j}_r`, the
right splitting and the right condition `d″ ω = 0` are the reversions of the left ones. -/
def IsRightMonogenicForm (b : Bool) (k : ℕ) (ω : Finset (Fin m) → smoothCliffordSubmodule m) :
    Prop :=
  IsMonogenicForm (smoothPartialLinear m) b k (smoothReverseForm ω)

theorem smoothReverseForm_zeroForm (f : smoothCliffordSubmodule m) :
    smoothReverseForm (zeroForm (m := m) f) =
      zeroForm ⟨smoothReverse f, f.2.comp_linearMap CliffordAlgebra.reverse⟩ := by
  funext A
  by_cases hA : A = ∅
  · simp only [zeroForm, hA, ↓reduceIte]
    rfl
  · refine Subtype.ext ?_
    simp only [zeroForm, hA, ↓reduceIte, coe_smoothReverseForm, ZeroMemClass.coe_zero]
    funext x
    simp [smoothReverse]

/-- **The right monogenic `0`-forms are the right monogenic functions**: for `m ≥ 3`, or `m = 2`
with the forms `M`, `f` is a right monogenic `0`-form exactly when `f ∂_x = 0`. -/
theorem isRightMonogenicForm_zeroForm_iff {b : Bool} (h : 3 ≤ m ∨ (m = 2 ∧ b = false))
    (f : smoothCliffordSubmodule m) :
    IsRightMonogenicForm b 0 (zeroForm f) ↔
      smoothRightDirac (f : EuclideanPoint m → EuclideanCliffordAlgebra m) = 0 := by
  rw [IsRightMonogenicForm, smoothReverseForm_zeroForm, isMonogenicForm_zeroForm_iff _ h,
    ← Subtype.coe_inj]
  rw [euclideanDirac, coe_dirac_smoothPartialLinear]
  constructor
  · intro hD
    funext x
    have hfx := differentiableAt_cliffordCoordinates_smoothReverse
      (f.2.differentiable_cliffordCoordinates x)
    rw [← smoothReverse_smoothReverse (f : EuclideanPoint m → EuclideanCliffordAlgebra m),
      ← reverse_smoothDirac_apply hfx]
    simp only [hD, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero]
  · intro hD
    funext x
    apply CliffordAlgebra.reverse_involutive.injective
    have hfx := differentiableAt_cliffordCoordinates_smoothReverse
      (f.2.differentiable_cliffordCoordinates x)
    rw [reverse_smoothDirac_apply hfx,
      smoothReverse_smoothReverse, hD]
    simp

/-- **The Cauchy theorem for monogenic forms** ([DSS92, IV.5, Theorem 5.1, p. 380]), smooth
`Cl_{0,m}`-valued forms on `ℝ^m`: for `ω` a right monogenic `k`-form and `τ` a left monogenic
`(m − k − 1)`-form, `k < m`, the `(m − 1)`-form `ω ∧ τ` is closed, `d(ω ∧ τ) = 0`; for `m` even
with `ω ∈ M^k_r` against `τ ∈ M̃^{m−k−1}_l`, or `ω ∈ M̃^k_r` against `τ ∈ M^{m−k−1}_l`. -/
theorem formDeriv_smoothFormWedge_eq_zero (b : Bool) {k : ℕ} (hk : k < m)
    {ω τ : Finset (Fin m) → smoothCliffordSubmodule m} (hω : IsRightMonogenicForm b k ω)
    (hτ : IsMonogenicForm (smoothPartialLinear m) (!b) (m - k - 1) τ) :
    formDeriv (smoothPartialLinear m) (smoothFormWedge ω τ) = 0 :=
  formDeriv_formPairing_eq_zero _ _ _ smoothReversePairing_gen_smul
    smoothPartialLinear_smoothReversePairing b hk hω hτ

/-- **The case `k = 0`, the Cauchy theorem for monogenic functions**: for `m ≥ 3`, `f` right and
`g` left monogenic, `f ∧ (dx)^{m−1} g` is closed — the form `f dσ g` of [DSS92, II.0], up to the
constant `(m − 1)!` and the factor `e_{[m]}` relating `(dx)^{m−1}` to `dσ`. -/
theorem formDeriv_smoothFormWedge_zeroForm_dxWedge_eq_zero (hm : 3 ≤ m)
    {f g : smoothCliffordSubmodule m}
    (hf : smoothRightDirac (f : EuclideanPoint m → EuclideanCliffordAlgebra m) = 0)
    (hg : smoothDirac (g : EuclideanPoint m → EuclideanCliffordAlgebra m) = 0) :
    formDeriv (smoothPartialLinear m)
      (smoothFormWedge (zeroForm f) (dxWedge^[m - 1] (zeroForm g))) = 0 := by
  refine formDeriv_smoothFormWedge_eq_zero false (by omega)
    ((isRightMonogenicForm_zeroForm_iff (Or.inl hm) f).2 hf) ?_
  rw [show m - 0 - 1 = m - 1 by omega]
  refine (isMonogenicForm_sub_one_iff _ hm).2 ⟨g, ?_, rfl⟩
  rw [← Subtype.coe_inj]
  rw [euclideanDirac, coe_dirac_smoothPartialLinear]
  exact hg

/-! ### Forms on an open set -/

section Local

variable {Ω : Set (EuclideanPoint m)}

/-- `r~ s` is smooth on `Ω` with `r` and `s`. -/
theorem CliffordSmoothOn.reverse_mul {r s : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hr : CliffordSmoothOn r Ω) (hs : CliffordSmoothOn s Ω) :
    CliffordSmoothOn (fun x => CliffordAlgebra.reverse (r x) * s x) Ω := by
  have hr' := hr.comp_linearMap CliffordAlgebra.reverse
  unfold CliffordSmoothOn cliffordCoordinates at *
  simp_rw [← cliffordMulCoord_apply]
  exact ((cliffordMulCoord m).contDiff.comp_contDiffOn hr').clm_apply hs

/-- The product `r~ s` of functions smooth on `Ω`. -/
def smoothOnReverseMul (r s : smoothOnSubmodule Ω) : smoothOnSubmodule Ω :=
  ⟨fun x => CliffordAlgebra.reverse ((r : EuclideanPoint m → EuclideanCliffordAlgebra m) x) *
      (s : EuclideanPoint m → EuclideanCliffordAlgebra m) x, r.2.reverse_mul s.2⟩

theorem smoothOnReverseMul_apply (r s : smoothOnSubmodule Ω) (x : EuclideanPoint m) :
    (smoothOnReverseMul r s : EuclideanPoint m → EuclideanCliffordAlgebra m) x =
      CliffordAlgebra.reverse ((r : EuclideanPoint m → EuclideanCliffordAlgebra m) x) *
        (s : EuclideanPoint m → EuclideanCliffordAlgebra m) x :=
  rfl

theorem eqOn_of_quotientRel {r r' : smoothOnSubmodule Ω}
    (h : (vanishingOnSubmodule Ω).quotientRel r r') :
    Set.EqOn (r : EuclideanPoint m → EuclideanCliffordAlgebra m) r' Ω := by
  rw [Submodule.quotientRel_def] at h
  exact mk_eq_mk_iff.1 ((Submodule.Quotient.eq _).2 h)

/-- `r~ s` on classes of functions smooth on `Ω`. -/
def smoothOnReversePairingFun (u v : SmoothFunctionsOn Ω) : SmoothFunctionsOn Ω :=
  Quotient.liftOn₂' u v (fun r s => Submodule.Quotient.mk (smoothOnReverseMul r s))
    fun r₁ s₁ r₂ s₂ hr hs => by
      rw [mk_eq_mk_iff]
      intro x hx
      simp only [smoothOnReverseMul_apply, eqOn_of_quotientRel hr hx, eqOn_of_quotientRel hs hx]

theorem smoothOnReversePairingFun_mk (r s : smoothOnSubmodule Ω) :
    smoothOnReversePairingFun (Submodule.Quotient.mk r) (Submodule.Quotient.mk s) =
      (Submodule.Quotient.mk (smoothOnReverseMul r s) : SmoothFunctionsOn Ω) :=
  rfl

/-- **The pairing `β(r, s) = r~ s` on `C^∞(Ω; Cl_{0,m})`**, biadditive. -/
def smoothOnReversePairing :
    SmoothFunctionsOn Ω →+ SmoothFunctionsOn Ω →+ SmoothFunctionsOn Ω :=
  AddMonoidHom.mk' (fun u => AddMonoidHom.mk' (smoothOnReversePairingFun u) fun v v' => by
      induction u using Submodule.Quotient.induction_on with | H r =>
      induction v using Submodule.Quotient.induction_on with | H s =>
      induction v' using Submodule.Quotient.induction_on with | H s' =>
      rw [← Submodule.Quotient.mk_add, smoothOnReversePairingFun_mk, smoothOnReversePairingFun_mk,
        smoothOnReversePairingFun_mk, ← Submodule.Quotient.mk_add, mk_eq_mk_iff]
      intro x _
      simp [smoothOnReverseMul_apply, mul_add])
    fun u u' => AddMonoidHom.ext fun v => by
      induction u using Submodule.Quotient.induction_on with | H r =>
      induction u' using Submodule.Quotient.induction_on with | H r' =>
      induction v using Submodule.Quotient.induction_on with | H s =>
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]
      rw [← Submodule.Quotient.mk_add, smoothOnReversePairingFun_mk, smoothOnReversePairingFun_mk,
        smoothOnReversePairingFun_mk, ← Submodule.Quotient.mk_add, mk_eq_mk_iff]
      intro x _
      simp [smoothOnReverseMul_apply, add_mul]

theorem smoothOnReversePairing_mk (r s : smoothOnSubmodule Ω) :
    smoothOnReversePairing (Submodule.Quotient.mk r) (Submodule.Quotient.mk s) =
      (Submodule.Quotient.mk (smoothOnReverseMul r s) : SmoothFunctionsOn Ω) :=
  rfl

/-- The pairing on `Ω` is balanced. -/
theorem smoothOnReversePairing_gen_smul (i : Fin m) (u v : SmoothFunctionsOn Ω) :
    smoothOnReversePairing (𝔢 i • u) v = smoothOnReversePairing u (𝔢 i • v) := by
  induction u using Submodule.Quotient.induction_on with | H r =>
  induction v using Submodule.Quotient.induction_on with | H s =>
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smoothOnReversePairing_mk,
    smoothOnReversePairing_mk, mk_eq_mk_iff]
  intro x _
  simp only [smoothOnReverseMul_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι, mul_assoc]

/-- The Leibniz rule on `Ω`. -/
theorem smoothPartialOn_smoothOnReversePairing (hΩ : IsOpen Ω) (i : Fin m)
    (u v : SmoothFunctionsOn Ω) :
    smoothPartialOn hΩ i (smoothOnReversePairing u v) =
      smoothOnReversePairing (smoothPartialOn hΩ i u) v +
        smoothOnReversePairing u (smoothPartialOn hΩ i v) := by
  induction u using Submodule.Quotient.induction_on with | H r =>
  induction v using Submodule.Quotient.induction_on with | H s =>
  rw [smoothOnReversePairing_mk, smoothPartialOn_mk, smoothPartialOn_mk, smoothPartialOn_mk,
    smoothOnReversePairing_mk, smoothOnReversePairing_mk, ← Submodule.Quotient.mk_add,
    mk_eq_mk_iff]
  intro x hx
  have hr : DifferentiableAt ℝ (cliffordCoordinates
      (r : EuclideanPoint m → EuclideanCliffordAlgebra m)) x :=
    (r.2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (cliffordCoordinates
      (s : EuclideanPoint m → EuclideanCliffordAlgebra m)) x :=
    (s.2.contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
  simp only [Submodule.coe_add, Pi.add_apply, smoothOnReverseMul_apply]
  change smoothPartial i (fun y =>
    smoothReverse (r : EuclideanPoint m → EuclideanCliffordAlgebra m) y *
      (s : EuclideanPoint m → EuclideanCliffordAlgebra m) y) x = _
  rw [smoothPartial_mul_apply i (differentiableAt_cliffordCoordinates_smoothReverse hr) hs]
  congr 2
  exact smoothPartial_comp_linearMap_apply i CliffordAlgebra.reverse hr

/-- The reversion `r~` of a function smooth on `Ω`. -/
def smoothOnReverse (r : smoothOnSubmodule Ω) : smoothOnSubmodule Ω :=
  ⟨smoothReverse r, r.2.comp_linearMap CliffordAlgebra.reverse⟩

/-- The reversion `ω~` of a form with coefficients smooth on `Ω`, as classes. -/
def smoothOnReverseForm (ω : Finset (Fin m) → smoothOnSubmodule Ω) (A : Finset (Fin m)) :
    SmoothFunctionsOn Ω :=
  Submodule.Quotient.mk (smoothOnReverse (ω A))

/-- **Right monogenic forms on `Ω`**: `ω~` is monogenic on `Ω`. -/
def IsRightMonogenicFormOn (hΩ : IsOpen Ω) (b : Bool) (k : ℕ)
    (ω : Finset (Fin m) → smoothOnSubmodule Ω) : Prop :=
  IsMonogenicForm (smoothPartialOn hΩ) b k (smoothOnReverseForm ω)

/-- **Left monogenic forms on `Ω`**, for coefficients smooth on `Ω`. -/
def IsMonogenicFormOn (hΩ : IsOpen Ω) (b : Bool) (k : ℕ)
    (τ : Finset (Fin m) → smoothOnSubmodule Ω) : Prop :=
  IsMonogenicForm (smoothPartialOn hΩ) b k fun A => Submodule.Quotient.mk (τ A)

/-- The coefficients `(ω ∧ τ)_C = ∑_{A ⊆ C} τ(A, C ∖ A) ω_A τ_{C∖A}` as functions. -/
def formWedgeFun (ω τ : Finset (Fin m) → EuclideanPoint m → EuclideanCliffordAlgebra m)
    (C : Finset (Fin m)) (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  ∑ A ∈ C.powerset, wedgeSignZ A (C \ A) • (ω A x * τ (C \ A) x)

/-- The coefficients of `ω ∧ τ` as functions smooth on `Ω`. -/
def formWedgeOn (ω τ : Finset (Fin m) → smoothOnSubmodule Ω) (C : Finset (Fin m)) :
    smoothOnSubmodule Ω :=
  ∑ A ∈ C.powerset, wedgeSignZ A (C \ A) • smoothOnReverseMul (smoothOnReverse (ω A)) (τ (C \ A))

theorem coe_formWedgeOn (ω τ : Finset (Fin m) → smoothOnSubmodule Ω) (C : Finset (Fin m)) :
    (formWedgeOn ω τ C : EuclideanPoint m → EuclideanCliffordAlgebra m) =
      formWedgeFun (fun A => (ω A : EuclideanPoint m → _)) (fun A => (τ A : EuclideanPoint m → _))
        C := by
  funext x
  simp [formWedgeOn, formWedgeFun, Finset.sum_apply, smoothOnReverseMul_apply, smoothOnReverse,
    smoothReverse]

/-- The coefficients of `ω ∧ τ` are smooth on `Ω`. -/
theorem cliffordSmoothOn_formWedgeFun (ω τ : Finset (Fin m) → smoothOnSubmodule Ω)
    (C : Finset (Fin m)) :
    CliffordSmoothOn (formWedgeFun (fun A => (ω A : EuclideanPoint m → _))
      (fun A => (τ A : EuclideanPoint m → _)) C) Ω := by
  rw [← coe_formWedgeOn]
  exact (formWedgeOn ω τ C).2

/-- The coefficient of `dx_1 ∧ ⋯ ∧ dx_m` in `d η`:
`(dη)_{[m]} = ∑_i ε(i, [m] ∖ {i}) ∂_i η_{[m]∖{i}}`. -/
def formDerivTop (η : Finset (Fin m) → EuclideanPoint m → EuclideanCliffordAlgebra m)
    (x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  ∑ i, formSignZ i (Finset.univ.erase i) • smoothPartial i (η (Finset.univ.erase i)) x

/-- **The Cauchy theorem for monogenic forms on an open set** ([DSS92, IV.5, Theorem 5.1, p. 380]):
for `ω` right monogenic of degree `k` and `τ` left monogenic of degree `m − k − 1` on `Ω`, the
`(m − 1)`-form `ω ∧ τ` is closed on `Ω`: `(d(ω ∧ τ))_{[m]} = 0` there. -/
theorem formDerivTop_formWedgeFun_eqOn_zero (hΩ : IsOpen Ω) (b : Bool) {k : ℕ} (hk : k < m)
    {ω τ : Finset (Fin m) → smoothOnSubmodule Ω} (hω : IsRightMonogenicFormOn hΩ b k ω)
    (hτ : IsMonogenicFormOn hΩ (!b) (m - k - 1) τ) :
    Set.EqOn (formDerivTop (formWedgeFun (fun A => (ω A : EuclideanPoint m → _))
      (fun A => (τ A : EuclideanPoint m → _)))) 0 Ω := by
  have h := congrFun (formDeriv_formPairing_eq_zero (smoothPartialOn hΩ) (smoothPartialOn hΩ)
    (smoothPartialOn hΩ) smoothOnReversePairing_gen_smul
    (smoothPartialOn_smoothOnReversePairing hΩ) b hk hω hτ) Finset.univ
  have hW : formPairing smoothOnReversePairing (smoothOnReverseForm ω)
      (fun A => Submodule.Quotient.mk (τ A)) = fun C => Submodule.Quotient.mk (formWedgeOn ω τ C) := by
    funext C
    rw [formWedgeOn, formPairing, ← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [map_zsmul]
    rfl
  rw [hW, Pi.zero_apply] at h
  rw [formDeriv] at h
  simp only [smoothPartialOn_mk] at h
  simp only [← Submodule.Quotient.mk_smul] at h
  simp only [← Submodule.mkQ_apply] at h
  rw [← map_sum, Submodule.mkQ_apply, mk_eq_zero_iff] at h
  intro x hx
  have := h hx
  simp only [Submodule.coe_sum, Finset.sum_apply, Pi.zero_apply, formSign_smul] at this
  simp only [formDerivTop, Pi.zero_apply, ← coe_formWedgeOn]
  exact this

end Local

end CliffordAnalysis
