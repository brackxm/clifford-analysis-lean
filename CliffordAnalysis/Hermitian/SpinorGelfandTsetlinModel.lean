/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.SpinorDegreeDimension
public import ClassicalAnalysis.DiracWeyl.HermitianSpinorMonomialBases

/-!
# The bases `g^ν_μ` in the spinor space `ℂ_{2n} I`

[BDeSL15, §4, Proposition 7]: in `ℂ_{2n} = ℂ ⊗ Cl_{0,n+n}` with the Witt basis of
`complexEucGens (n + n)` and the primitive idempotent `I` (`hermIdem`), the right multiplication by
`I` is a projection onto the spinor space `S = ℂ_{2n} I` with the properties of `SpinVacuum`: the
vectors of `S` killed by every `𝔣ⱼ` are the multiples of `I`, since `dim S^{(n)} = C(n, n) = 1`
(`finrank_spinorPart_hermIdem`). So the Gel'fand–Tsetlin polynomials `g^ν_μ` (`spB`) form a basis of
the `S`-valued spherical `h`-monogenics `M^{n,r}_{a,b}` (`spB_basis_model`), and the `𝔣†_ν I`
(`spNu`) a basis of `S^r` (`span_spNu_model`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis MvPolynomial

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)

/-- **`I` with `x ↦ x I` is a vacuum of `ℂ_{2n}`**. -/
theorem spinVacuum_hermIdem :
    SpinVacuum (𝔈) (𝔈).hermIdem (LinearMap.mulRight ℂ (𝔈).hermIdem) := by
  refine ⟨(𝔈).witt_mul_hermIdem, hermIdem_ne_zero, hermIdem_mul_self, fun x => ?_,
    fun j x => ?_, fun j x => ?_, fun x hx => ?_⟩
  · simp [mul_assoc, hermIdem_mul_self]
  · simp [mul_assoc]
  · simp [mul_assoc]
  · have hmem : ∀ y : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n), (∀ j, (𝔈).witt j * y = 0) →
        y ∈ LinearMap.range (LinearMap.mulRight ℂ (𝔈).hermIdem) →
        y ∈ spinorPart (𝔈) (𝔈).hermIdem ((n : ℕ) : ℤ) := fun y hy hr => by
      refine ⟨hr, ?_⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply]
      simp [CliffordGens.spinElt, Finset.sum_mul, mul_assoc, hy]
    have hI := hmem _ (𝔈).witt_mul_hermIdem ⟨1, by simp⟩
    have hy := hmem _ hx ⟨x, rfl⟩
    have h1 : Module.finrank ℂ (spinorPart (𝔈) (𝔈).hermIdem ((n : ℕ) : ℤ)) = 1 := by
      rw [finrank_spinorPart_hermIdem le_rfl, Nat.choose_self]
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (⟨_, hI⟩ :
      spinorPart (𝔈) (𝔈).hermIdem ((n : ℕ) : ℤ)) (fun h => hermIdem_ne_zero
        (congrArg Subtype.val h))).1 h1 ⟨_, hy⟩
    exact ⟨c, (congrArg Subtype.val hc).symm⟩

theorem lTensor_mulRight_hermIdem_eq_iff {G : HPoly (ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) n} :
    (LinearMap.mulRight ℂ (𝔈).hermIdem).lTensor _ G = G ↔ G ∈ hSpinorVal (n := n) (𝔈).hermIdem := by
  refine ⟨fun h => ⟨G, h⟩, ?_⟩
  rintro ⟨y, rfl⟩
  change coefRight _ (coefRight _ y) = coefRight _ y
  rw [← mul_apply_eq_comp, coefRight_mul_self hermIdem_mul_self]

end CliffordAnalysis

namespace CliffordAnalysis

variable {k : ℕ}

local notation "𝔈" => complexEucGens (k + 1 + (k + 1))

/-- **[BDeSL15, Proposition 7]** in `ℂ_{2n} I`, `n = k + 1`: the `g^ν_μ` with top `(r, a, b)` lie in
`M^{n,r}_{a,b}`, are linearly independent and span it. -/
theorem spB_basis_model (r a b : ℕ) :
    (∀ y : SGTP k r a b, spB (𝔈) (𝔈).hermIdem y ∈
        hMonSpin (𝔈) a b (((k + 1 : ℕ) : ℤ) - r) ⊓ hSpinorVal (n := k + 1) (𝔈).hermIdem) ∧
      LinearIndependent ℂ (fun y : SGTP k r a b => spB (𝔈) (𝔈).hermIdem y) ∧
      hMonSpin (𝔈) a b (((k + 1 : ℕ) : ℤ) - r) ⊓ hSpinorVal (n := k + 1) (𝔈).hermIdem ≤
        Submodule.span ℂ (Set.range fun y : SGTP k r a b => spB (𝔈) (𝔈).hermIdem y) := by
  refine ⟨fun y => ⟨(spB_mem spinVacuum_hermIdem y).1,
    lTensor_mulRight_hermIdem_eq_iff.1 (spB_mem spinVacuum_hermIdem y).2⟩,
    spB_linearIndependent spinVacuum_hermIdem, fun G hG => ?_⟩
  exact spB_span spinVacuum_hermIdem hG.1 (lTensor_mulRight_hermIdem_eq_iff.2 hG.2)

/-- **[BDeSL15, Remark 4]** in `ℂ_{2n} I`: the `𝔣†_ν I`, `r_n = r`, form a basis of `S^r`, the part of
`ℂ_{2n} I` where `β` acts as `r`. -/
theorem spNu_basis_model (r : ℕ) :
    LinearIndependent ℂ (fun y : SGTP k r 0 0 => spNu (𝔈) (𝔈).hermIdem y) ∧
      Submodule.span ℂ (Set.range fun y : SGTP k r 0 0 => spNu (𝔈) (𝔈).hermIdem y) =
        spinorPart (𝔈) (𝔈).hermIdem (((k + 1 : ℕ) : ℤ) - r) := by
  refine ⟨spNu_linearIndependent spinVacuum_hermIdem r, ?_⟩
  rw [span_spNu spinVacuum_hermIdem r, spinorPart]
  push_cast
  rw [sub_sub_cancel]

/-- **The `n = 2` list of p. 11 lies in `M^{2,1}_{2,0}`, not in `M^{2,0}_{2,1}`**: in `ℂ₄ I`,
`g^{1,1}_{2,0,2,0} = z₁² 𝔣₁† I` has bidegree `(2, 0)`, so it is not in `M^{2,0}_{2,1}`. -/
theorem spin_g_2_0_2_0_not_mem :
    brX (complexEucGens (0 + 1 + 1 + (0 + 1 + 1))) 1 2 0 2 0
        ((z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ
          ((complexEucGens (0 + 1 + 1 + (0 + 1 + 1))).wittDagger 0 *
            (complexEucGens (0 + 1 + 1 + (0 + 1 + 1))).hermIdem)) ∉
      hMonSpin (complexEucGens (0 + 1 + 1 + (0 + 1 + 1))) (2 : ℕ) (1 : ℕ) ((2 : ℕ) - (0 : ℕ)) := by
  set 𝔊 := complexEucGens (0 + 1 + 1 + (0 + 1 + 1))
  rw [spin_g_2_0_2_0 (𝔊 := 𝔊) (𝔊.witt_mul_hermIdem)]
  intro h
  have h21 := ((mem_hMonSpin 𝔊).1 h).1
  rw [mem_hPolySpin] at h21
  have h20 : (z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * 𝔊.hermIdem) ∈
      hPolyHom _ (0 + 1 + 1) (2 : ℕ) (0 : ℕ) := by
    rw [X_pow_eq_monomial]
    exact monomial_tmul_mem_hPolyHom (by rw [degZ_single_castAdd]) (by rw [degZc_single_castAdd]) 1 _
  have h0 := (disjoint_hPolyHom (A := ℂ ⊗[ℝ] EuclideanCliffordAlgebra (0 + 1 + 1 + (0 + 1 + 1)))
    (n := 0 + 1 + 1) (k := (2 : ℕ)) (l := (1 : ℕ)) (k' := (2 : ℕ)) (l' := (0 : ℕ))
    (by simp)).le_bot ⟨h21.1, h20⟩
  have hv : 𝔊.wittDagger 0 * 𝔊.hermIdem ≠ 0 := fun hv => hermIdem_ne_zero (n := 0 + 1 + 1) (by
    have := 𝔊.witt_mul_wittDagger_add 0 0
    rw [ite_eq_left rfl] at this
    calc 𝔊.hermIdem = (𝔊.witt 0 * 𝔊.wittDagger 0 + 𝔊.wittDagger 0 * 𝔊.witt 0) * 𝔊.hermIdem := by
          rw [this, one_mul]
      _ = 0 := by simp only [add_mul, mul_assoc, hv, 𝔊.witt_mul_hermIdem, mul_zero, add_zero])
  exact pow_ne_zero 2 (X_ne_zero _) (eq_zero_of_tmul_eq_zero hv ((Submodule.mem_bot ℂ).1 h0))

end CliffordAnalysis
