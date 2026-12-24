/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.UnitaryAction
public import ClassicalAnalysis.DiracWeyl.QuaternionicHermitianDirac

/-!
# The quaternionic Hermitean Dirac operators commute with `L(s)`, `s ∈ Sp(p)`

[BDeSELS14, §5, Proposition 14]. On the smooth `ℂ_{4p}`-valued functions of
`smoothDiracWeylC (p + p + (p + p))`, the `L`-action `L(s)[F](X) = s F(s̄ X s)` of `s ∈ Spin(4p)`
(`smoothSpinL`, `UnitaryAction.lean`) commutes with:

* every twisted Dirac operator `M[∂] = ∑_b M[e_b] ∂_b` whose matrix commutes with the rotation
  `X ↦ s X s̄` of `s` (`twistDirac_comm_smoothSpinL`): the hypothesis `R_s M = M R_s` for the
  rotation matrix `R_s = A_sᵀ`, `s eₐ s̄ = ∑ₖ (A_s)ₐₖ eₖ`, gives `∑ₖ (A_s)_{ck} M[eₖ] s = s M[e_c]`,
  the hypothesis of `sum_mul_D_mul_smoothSubstOp`;
* hence, for `s` whose rotation commutes with `𝕀_{4p}` and `𝕁_{4p}` (the paper's
  `Sp(p) ≅ Spin_ℚ(4p)`), with `∂`, `𝕀[∂]`, `𝕁[∂]`, `𝕂[∂]` and their combinations
  `∂_z = −¼(1 + i𝕀)[∂]`, `∂_z† = ¼(1 − i𝕀)[∂]`, `∂_z^J = −¼(𝕁 + i𝕂)[∂]`, `∂_z^{†J} = ¼(𝕁 − i𝕂)[∂]`
  (`hDirac_quaternionic_eq`): Proposition 14 (`quaternionic_hDirac_comm_smoothSpinL`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem

namespace CliffordAnalysis

variable {m : ℕ}

/-- `M[∂] = ∑_b M[e_b] ∂_b` on the smooth functions, the vectors `M[e_b] = ∑ₐ M_{ab} eₐ ∈ ℂ_m`
acting by left multiplication. -/
private theorem smoothTwistDirac_eq (M : Matrix (Fin m) (Fin m) ℝ) :
    (smoothDiracWeylC m).twistDirac M =
      ∑ b, smoothCliffordOpCC (∑ a, (M a b : ℂ) • (complexEucGens m).G a) *
        (smoothDiracWeylC m).D b := by
  rw [twistDirac_eq_sum_twistGen]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [twistGen, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smoothCliffordOpCC_gen]
  ext g ξ
  simp

/-- **`M[∂]` commutes with `L(s)` when `M` commutes with the rotation of `s`**: for
`s ∈ Spin(m)` with rotation matrix `R_s = A_sᵀ` (`s eₐ s̄ = ∑ₖ (A_s)ₐₖ eₖ`, `A_s = spinMatrix s`),
`R_s M = M R_s` gives `[M[∂], L(s)] = 0` [BDeSELS14, §5, proof of Proposition 14]. -/
theorem twistDirac_comm_smoothSpinL (s : spinGroup (euclideanQuadraticForm m))
    {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : (Matrix.of (spinMatrix s)).transpose * M = M * (Matrix.of (spinMatrix s)).transpose) :
    (smoothDiracWeylC m).twistDirac M * smoothSpinL s =
      smoothSpinL s * (smoothDiracWeylC m).twistDirac M := by
  rw [smoothTwistDirac_eq, smoothSpinL]
  refine sum_mul_D_mul_smoothSubstOp _ _ _ _ _ fun c => ?_
  have hss : oneTmul (star (s : EuclideanCliffordAlgebra m)) *
      oneTmul (s : EuclideanCliffordAlgebra m) = 1 := by
    rw [oneTmul_mul, spinGroup.star_mul_self_of_mem s.2]
    rfl
  have hent : ∀ a, ∑ k, (spinMatrix s c k : ℂ) * (M a k : ℂ) =
      ∑ d, (M d c : ℂ) * (spinMatrix s d a : ℂ) := fun a => by
    have := congrFun (congrFun hM a) c
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at this
    have := congrArg (fun x : ℝ => (x : ℂ)) this
    push_cast at this
    rw [Finset.sum_congr rfl fun k _ => mul_comm (spinMatrix s c k : ℂ) (M a k : ℂ), ← this]
    exact Finset.sum_congr rfl fun d _ => mul_comm _ _
  have key : ∑ k, (spinMatrix s c k : ℂ) • ∑ a, (M a k : ℂ) • (complexEucGens m).G a =
      oneTmul (s : EuclideanCliffordAlgebra m) * (∑ a, (M a c : ℂ) • (complexEucGens m).G a) *
        oneTmul (star (s : EuclideanCliffordAlgebra m)) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, oneTmul_conj_G,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_smul, ← Finset.sum_smul, hent]
  simp_rw [← smul_mul_assoc, ← Finset.sum_mul, key, mul_assoc, hss, mul_one]

variable {p : ℕ}

local notation "𝔇" => smoothDiracWeylC (p + p + (p + p))

private theorem comm_combo {R : Type*} [Ring R] [Algebra ℂ R] {A B L : R}
    (hA : A * L = L * A) (hB : B * L = L * B) (c d : ℂ) :
    (c • (A + d • B)) * L = L * (c • (A + d • B)) ∧
      (c • (A - d • B)) * L = L * (c • (A - d • B)) := by
  constructor <;>
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, hA, hB]

/-- **[BDeSELS14, Proposition 14]**: for `s ∈ Spin(4p)` whose rotation `X ↦ s X s̄` commutes with
`𝕀_{4p}` and `𝕁_{4p}` (the paper's `Sp(p)`, realized as `Spin_ℚ(4p)`; hence also with
`𝕂_{4p} = 𝕀_{4p}𝕁_{4p}`), the operators `∂_z`, `∂_z†`, `∂_z^J = 𝕁[∂_z]`, `∂_z^{†J} = 𝕁[∂_z†]`
commute with `L(s)[F](X) = s F(s̄ X s)`. The rotation matrix is `R_s = A_sᵀ`,
`s eₐ s̄ = ∑ₖ (A_s)ₐₖ eₖ`; the commutation is `R_s M = M R_s` with `𝕀`, `𝕁` read as maps of vectors.
The proof is the paper's: `∂` is `Spin(4p)`-invariant (`dirac_comm_smoothSpinL`), the twisted
`𝕀[∂]`, `𝕁[∂]`, `𝕂[∂]` are invariant under the rotations commuting with `𝕀`, `𝕁`, `𝕂`, and the four
operators are their combinations by the projections `¼(1 ± i𝕀)`, `¼(𝕁 ± i𝕂)`. -/
theorem quaternionic_hDirac_comm_smoothSpinL
    (s : spinGroup (euclideanQuadraticForm (p + p + (p + p))))
    (hI : (Matrix.of (spinMatrix s)).transpose * twistI (p + p) =
      twistI (p + p) * (Matrix.of (spinMatrix s)).transpose)
    (hJ : (Matrix.of (spinMatrix s)).transpose * twistJ p =
      twistJ p * (Matrix.of (spinMatrix s)).transpose) :
    (𝔇).hDirac * smoothSpinL s = smoothSpinL s * (𝔇).hDirac ∧
    (𝔇).hDiracDagger * smoothSpinL s = smoothSpinL s * (𝔇).hDiracDagger ∧
    (𝔇).twistHDirac (twistJ p) * smoothSpinL s = smoothSpinL s * (𝔇).twistHDirac (twistJ p) ∧
    (𝔇).twistHDiracDagger (twistJ p) * smoothSpinL s =
      smoothSpinL s * (𝔇).twistHDiracDagger (twistJ p) := by
  have hK : (Matrix.of (spinMatrix s)).transpose * twistK p =
      twistK p * (Matrix.of (spinMatrix s)).transpose := by
    rw [twistK, ← mul_assoc, hJ, mul_assoc, hI, mul_assoc]
  have h0 := dirac_comm_smoothSpinL s
  have h1 := twistDirac_comm_smoothSpinL s hI
  have h2 := twistDirac_comm_smoothSpinL s hJ
  have h3 := twistDirac_comm_smoothSpinL s hK
  obtain ⟨e1, e2, e3, e4⟩ := (𝔇).hDirac_quaternionic_eq
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact (comm_combo (R := Module.End ℂ (cliffordSmoothFun _)) h0 h1 _ _).1
  · rw [e2]; exact (comm_combo (R := Module.End ℂ (cliffordSmoothFun _)) h0 h1 _ _).2
  · rw [e3]; exact (comm_combo (R := Module.End ℂ (cliffordSmoothFun _)) h2 h3 _ _).1
  · rw [e4]; exact (comm_combo (R := Module.End ℂ (cliffordSmoothFun _)) h2 h3 _ _).2

end CliffordAnalysis
