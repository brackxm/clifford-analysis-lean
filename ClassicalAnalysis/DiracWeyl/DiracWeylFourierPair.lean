/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.DiracWeylAlgebra

/-!
# The pair `𝓗^+ = O₁`, `𝓗^− = O₂ − m`

[BDeSS09b, §4.4.1, Definition 4.2 and Proposition 4.5, pp. 42–43] normalizes the Clifford–Fourier
transform as `𝓕_{𝓗^±} = exp(−iπ/2 𝓗^±)` with `𝓗^+ = O₁` and `𝓗^− = O₂ − m`, as [BDeSS06] and
[BDeSS10] do; [BDeSS05b] takes `O_{1,2} − m/2` (`DiracWeylSystem.hPlus`, `hMinus`).  In the algebra
`DiracWeylSystem` of `ClassicalAnalysis/DiracWeyl/DiracWeylAlgebra.lean`:

* `opTwo_sub_natCast` — `O₂ − m = 𝓗 − Γ`, so that `𝓗^± = 𝓗 ± Γ` with `O₁ = 𝓗 + Γ`
  (`opOne_eq_oscillator_add`);
* `opOne_add_opTwo_sub_natCast` — `𝓗^+ + 𝓗^− = 2𝓗 = ∂² − x² − m = O₁ + O₂ − m`;
* `DiracWeylFourier.F_opTwo_sub_natCast`, `DiracWeylFourier.F_oscillator_add_smul_gamma` — `O₂ − m`
  and `𝓗 + σΓ` are Fourier invariant.

Clifford-free: the generators are any anticommuting square roots of `−1`. See the reference key in
`references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} (S : DiracWeylSystem R m)

/-- **`O₂ − m = 𝓗 − Γ`**. -/
theorem opTwo_sub_natCast : S.opTwo - (m : R) = S.oscillator - S.gamma := by
  rw [opTwo_eq_oscillator_sub, add_sub_cancel_right]

/-- **`O₁ + (O₂ − m) = 2𝓗 = ∂² − x² − m = O₁ + O₂ − m`**. -/
theorem opOne_add_opTwo_sub_natCast :
    S.opOne + (S.opTwo - (m : R)) = (2 : ℂ) • S.oscillator ∧
      S.opOne + (S.opTwo - (m : R)) = S.dirac * S.dirac - S.pos * S.pos - (m : R) ∧
      S.opOne + (S.opTwo - (m : R)) = S.opOne + S.opTwo - (m : R) := by
  refine ⟨?_, ?_, add_sub_assoc _ _ _ |>.symm⟩
  · rw [opTwo_sub_natCast, opOne_eq_oscillator_add]; module
  · rw [(opOne_add_opTwo S).1.symm]; abel

end DiracWeylSystem

namespace DiracWeylFourier

variable {R : Type*} [Ring R] [Algebra ℂ R] {m : ℕ} {S : DiracWeylSystem R m}
  (T : DiracWeylFourier S)

/-- **`O₂ − m` is Fourier invariant**. -/
theorem F_opTwo_sub_natCast : T.F * (S.opTwo - (m : R)) = (S.opTwo - (m : R)) * T.F := by
  rw [mul_sub, sub_mul, T.F_opTwo, T.F_natCast]

/-- **`𝓗 + σΓ` is Fourier invariant**, `σ ∈ ℂ`; `σ = ±1` gives `𝓗^±`. -/
theorem F_oscillator_add_smul_gamma (σ : ℂ) :
    T.F * (S.oscillator + σ • S.gamma) = (S.oscillator + σ • S.gamma) * T.F := by
  rw [mul_add, add_mul, T.F_oscillator, mul_smul_comm, smul_mul_assoc, T.F_gamma]

end DiracWeylFourier

end ClassicalAnalysis
