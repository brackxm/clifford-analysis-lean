/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The similitude group of a Euclidean space and its invariant measure

The group behind the continuous wavelet transform in higher dimension (plan item 62): the
similitudes `x ↦ a R x + b` of a finite-dimensional real inner product space `E`, `a > 0` a
dilation, `R` a linear isometry (a rotation, or `s x s̄` for `s ∈ Spin(m)` in the Clifford setting)
and `b ∈ E` a translation.

* `Similitude`, its `Group` structure `(a, R, b)(a', R', b') = (aa', RR', b + a R b')` and its action
  on `E` (`Similitude.instMulAction`);
* `Similitude.rep` — the quasi-regular representation `(U_g f)(x) = a^{−d/2} f(g⁻¹ x)`, `d = dim E`,
  a representation (`Similitude.rep_mul`) preserving `∫ |f|²` (`Similitude.integral_norm_sq_rep`);
* `Similitude.integral_invariant` — **the invariant measure**: `a^{−(d+1)} da db` on `(0, ∞) × E` is
  invariant under `(a, b) ↦ (a₀ a, a₀ R₀ b + b₀)` for every similitude `(a₀, R₀, b₀)`, with no
  integrability hypothesis.

The rotations enter the measure only through their action on `b`; integrating over the rotations
themselves needs an invariant measure on the rotation group, which is not built here.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A similitude** `x ↦ a R x + b`, `a > 0`, `R` a linear isometry, `b ∈ E`. -/
@[ext]
structure Similitude (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- the dilation -/
  a : ℝ
  ha : 0 < a
  /-- the rotation -/
  R : E ≃ₗᵢ[ℝ] E
  /-- the translation -/
  b : E

namespace Similitude

instance : Mul (Similitude E) :=
  ⟨fun g h => ⟨g.a * h.a, mul_pos g.ha h.ha, h.R.trans g.R, g.b + g.a • g.R h.b⟩⟩

instance : One (Similitude E) := ⟨⟨1, one_pos, LinearIsometryEquiv.refl ℝ E, 0⟩⟩

instance : Inv (Similitude E) :=
  ⟨fun g => ⟨g.a⁻¹, inv_pos.2 g.ha, g.R.symm, -(g.a⁻¹ • g.R.symm g.b)⟩⟩

theorem mul_def (g h : Similitude E) :
    g * h = ⟨g.a * h.a, mul_pos g.ha h.ha, h.R.trans g.R, g.b + g.a • g.R h.b⟩ := rfl

instance : Group (Similitude E) where
  mul_assoc g h k := by
    ext x
    · simp only [mul_def]; ring
    · simp only [mul_def]; rfl
    · simp only [mul_def, LinearIsometryEquiv.coe_trans, Function.comp_apply, map_add, map_smul, smul_add,
        smul_smul, add_assoc]
  one_mul g := by ext x <;> simp [mul_def, show (1 : Similitude E) = ⟨1, one_pos, _, 0⟩ from rfl]
  mul_one g := by ext x <;> simp [mul_def, show (1 : Similitude E) = ⟨1, one_pos, _, 0⟩ from rfl]
  inv_mul_cancel g := by
    ext x
    · simp [mul_def, show g⁻¹ = ⟨g.a⁻¹, _, g.R.symm, -(g.a⁻¹ • g.R.symm g.b)⟩ from rfl,
        inv_mul_cancel₀ g.ha.ne', show (1 : Similitude E) = ⟨1, one_pos, _, 0⟩ from rfl]
    · simp [mul_def, show g⁻¹ = ⟨g.a⁻¹, _, g.R.symm, -(g.a⁻¹ • g.R.symm g.b)⟩ from rfl,
        show (1 : Similitude E) = ⟨1, one_pos, _, 0⟩ from rfl]
    · simp [mul_def, show g⁻¹ = ⟨g.a⁻¹, _, g.R.symm, -(g.a⁻¹ • g.R.symm g.b)⟩ from rfl,
        show (1 : Similitude E) = ⟨1, one_pos, _, 0⟩ from rfl]

/-- **The action** `g • x = a R x + b`. -/
instance instMulAction : MulAction (Similitude E) E where
  smul g x := g.a • g.R x + g.b
  one_smul x := by
    show (1 : ℝ) • (LinearIsometryEquiv.refl ℝ E) x + 0 = x
    simp
  mul_smul g h x := by
    show (g.a * h.a) • (h.R.trans g.R) x + (g.b + g.a • g.R h.b) = g.a • g.R (h.a • h.R x + h.b) + g.b
    simp only [LinearIsometryEquiv.coe_trans, Function.comp_apply, map_add, map_smul, smul_add, smul_smul]
    abel

theorem smul_def (g : Similitude E) (x : E) : g • x = g.a • g.R x + g.b := rfl

/-- **The quasi-regular representation** `(U_g f)(x) = a^{−d/2} f(g⁻¹ x)`. -/
def rep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Similitude E) (f : E → F) : E → F :=
  fun x => (g.a ^ (-(finrank ℝ E : ℝ) / 2)) • f (g⁻¹ • x)

theorem rep_mul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g h : Similitude E) (f : E → F) :
    rep (g * h) f = rep g (rep h f) := by
  funext x
  simp only [rep]
  rw [smul_smul, mul_inv_rev, mul_smul, show (g * h).a = g.a * h.a from rfl, Real.mul_rpow g.ha.le h.ha.le]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `∫ f(a R b + b₀) db = a^{−d} ∫ f` for a similitude: the translation-rotation-dilation change
of variables, with no integrability hypothesis. -/
theorem integral_comp_smul_def {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Similitude E) (f : E → G) :
    ∫ x, f (g • x) = (g.a ^ finrank ℝ E)⁻¹ • ∫ x, f x := by
  simp only [smul_def]
  have h1 : ∫ x, f (g.a • g.R x + g.b) = ∫ y, f (g.a • y + g.b) :=
    g.R.measurePreserving.integral_comp g.R.toHomeomorph.measurableEmbedding (fun y => f (g.a • y + g.b))
  rw [h1, Measure.integral_comp_smul (volume : Measure E) (fun z => f (z + g.b)), integral_add_right_eq_self,
    abs_of_pos (inv_pos.2 (pow_pos g.ha _))]

/-- **The invariant measure** `a^{−(d+1)} da db` on `(0, ∞) × E`: for every similitude `(a₀, R₀, b₀)`,
`∫₀^∞ (∫_E F(a₀a, a₀R₀b + b₀) db) da/a^{d+1} = ∫₀^∞ (∫_E F(a, b) db) da/a^{d+1}`, with no
integrability hypothesis. -/
theorem integral_invariant {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : Similitude E)
    (F : ℝ → E → G) :
    ∫ a in Ioi (0 : ℝ), ((a ^ (finrank ℝ E + 1))⁻¹ : ℝ) • ∫ b, F (g.a * a) (g • b) =
      ∫ a in Ioi (0 : ℝ), ((a ^ (finrank ℝ E + 1))⁻¹ : ℝ) • ∫ b, F a b := by
  simp_rw [integral_comp_smul_def g (F (g.a * _))]
  set d := finrank ℝ E
  have h := integral_comp_mul_left_Ioi (fun a : ℝ => ((a ^ (d + 1))⁻¹ : ℝ) • ∫ b, F a b) 0 g.ha
  rw [mul_zero] at h
  calc ∫ a in Ioi (0 : ℝ), ((a ^ (d + 1))⁻¹ : ℝ) • (g.a ^ d)⁻¹ • ∫ x, F (g.a * a) x
      = g.a • ∫ a in Ioi (0 : ℝ), (((g.a * a) ^ (d + 1))⁻¹ : ℝ) • ∫ b, F (g.a * a) b := by
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
        have ha : (0 : ℝ) < a := ha
        rw [smul_smul, smul_smul]
        congr 1
        have := g.ha
        field_simp
        ring
    _ = _ := by rw [h, smul_smul, mul_inv_cancel₀ g.ha.ne', one_smul]

/-- **The representation is unitary**: `∫ |U_g f|² = ∫ |f|²`. -/
theorem integral_norm_sq_rep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Similitude E) (f : E → F) :
    ∫ x, ‖rep g f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  simp only [rep, norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos g.ha _)]
  rw [integral_const_mul, integral_comp_smul_def g⁻¹ (fun y => ‖f y‖ ^ 2), smul_eq_mul, ← mul_assoc]
  have hinv : (g⁻¹).a = g.a⁻¹ := rfl
  rw [hinv, inv_pow, inv_inv, ← Real.rpow_natCast g.a, ← Real.rpow_natCast (g.a ^ _) 2, ← Real.rpow_mul g.ha.le,
    ← Real.rpow_add g.ha]
  norm_num

end Similitude

end ClassicalAnalysis
