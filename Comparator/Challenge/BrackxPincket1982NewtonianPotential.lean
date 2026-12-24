/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNewtonianPotentialHolder
public import CliffordAnalysis.FunctionTheory.Polymonogenic.PolymonogenicNonExtendable

/-!
# The comparator challenge: [BP82]

Generated from `CliffordAnalysis/Literature/BrackxPincket1982NewtonianPotential.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Set Filter Topology TopologicalSpace

open scoped ContDiff ENNReal Distributions

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BP82

local notation "𝔈" => euclideanCliffordCoordinateEquiv
local notation "𝔢" => euclideanCliffordBasis

variable {n : ℕ}

/-! ## §2 -/

/-- **[BP82, 2.1 (i)], p. 224**: `∂^β E_k ∈ C_∞(ℝ^{m+1} ∖ {0}; A)`. -/
theorem section_2_1_i (k : ℕ) :
    ContDiffOn ℝ ∞ (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) {x | x ≠ 0} := sorry

/-- **[BP82, 2.1 (ii)], p. 224**, `β = 0`: `E_k ∈ L₁^{loc}(ℝ^{m+1}; A)`. -/
theorem section_2_1_ii (k : ℕ) :
    LocallyIntegrable (fun x => 𝔈 n (ckPolyFundamentalSolution n k x)) := sorry

/-- **[BP82, 2.1 (ii)], p. 224**: `∂^β E_k ∈ L₁^{loc}(ℝ^{m+1}; A)` for all `|β| ≤ k − 1`. -/
theorem section_2_1_ii_derivatives (k i : ℕ) (hi : i ≤ k) :
    LocallyIntegrable
      (fun z => ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖) := sorry

/-- **[BP82, 2.1 (iii)], p. 224**: in `ℝ^{m+1} ∖ {0}`, `DʲE_k = E_k Dʲ = E_{k−j}` for
`j = 0, 1, …, k − 1`. -/
theorem section_2_1_iii (k j : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x ∧
      (ckPointRightDirac^[j] (ckPolyFundamentalSolution n (k + j))) x =
        ckPolyFundamentalSolution n k x := sorry

/-- **[BP82, 2.1 (iii)], p. 224**: in `ℝ^{m+1} ∖ {0}`, `DᵏE_k = E_k Dᵏ = 0`. -/
theorem section_2_1_iii_self (k : ℕ) {x : EuclideanPoint (n + 1)} (hx : x ≠ 0) :
    (ckPointDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 ∧
      (ckPointRightDirac^[k + 1] (ckPolyFundamentalSolution n k)) x = 0 := sorry

/-- **[BP82, 2.1 (iv)], p. 224**: in distributional sense `DE_{k+1} = E_{k+1}D = E_k`. -/
theorem section_2_1_iv (k : ℕ) :
    ckDistributionalDirac n (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
        ckOfFun (ckPolyFundamentalSolution n k) ∧
      ckDistributionalRightDirac n (ckOfFun (ckPolyFundamentalSolution n (k + 1))) =
        ckOfFun (ckPolyFundamentalSolution n k) := sorry

/-- **[BP82, 2.1 (iv)], p. 224**: in distributional sense `DᵏE_k = E_kDᵏ = δ`. -/
theorem section_2_1_iv_self (k : ℕ) :
    (ckDistributionalDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) = ckDelta n ∧
      (ckDistributionalRightDirac n)^[k + 1] (ckOfFun (ckPolyFundamentalSolution n k)) =
        ckDelta n := sorry

/-- **[BP82, 2.2], pp. 224–225**, the estimate behind (A)–(B): `|E_k(x)|₀ ≤ C |x|^{k−m−1}`. -/
theorem section_2_2 (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanPoint (n + 1),
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C * euclideanNorm z ^ ((k : ℝ) - n) := sorry

/-- **[BP82, 2.2 (A)], p. 224**: if `k ≥ m + 1`, then `E_k ∈ L_∞^{loc}(ℝ^{m+1}; A)`. -/
theorem section_2_2_A {k : ℕ} (hk : n ≤ k) (R : ℝ) :
    ∃ C : ℝ, ∀ z : EuclideanPoint (n + 1), euclideanNorm z ≤ R →
      ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ≤ C := sorry

/-- **[BP82, 2.2 (B)], p. 225**: if `k < m + 1`, then `E_k ∈ L_{q₀}^{loc}(ℝ^{m+1}; A)` for all
`1 ≤ q₀ < (m+1)/(m+1−k)`. -/
theorem section_2_2_B (k : ℕ) {q : ℝ} (hq : 1 ≤ q) (hqk : q * (n - k) < n + 1) :
    LocallyIntegrable (fun z => ‖𝔈 n (ckPolyFundamentalSolution n k z)‖ ^ q) := sorry

/-- **[BP82, 2.2], p. 225**, the derivatives: `∂^β E_k ∈ L_{q_β}^{loc}(ℝ^{m+1}; A)`,
`0 ≤ |β| ≤ k − 1`, where `q_β = +∞` if `k − |β| ≥ m + 1` and `1 ≤ q_β < (m+1)/(m+1−k+|β|)` if
`k − |β| < m + 1`. -/
theorem section_2_2_derivatives (k i : ℕ) (hi : i ≤ k) :
    (n ≤ k - i → ∀ R : ℝ, ∃ C : ℝ, ∀ z : EuclideanPoint (n + 1), z ≠ 0 → euclideanNorm z ≤ R →
      ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ≤ C) ∧
    (k - i < n → ∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
      LocallyIntegrable (fun z =>
        ‖iteratedFDeriv ℝ i (fun y => 𝔈 n (ckPolyFundamentalSolution n k y)) z‖ ^ q)) := sorry

/-! ## §3, Definition 3.2 (i), Theorem 3.6 and Corollary 3.7 -/

/-- **[BP82, Definition 3.2 (i)], p. 226**: the left `A`-distribution `U ∈ 𝓓'(Ω; A)` is a
distributional solution of `Dᵏu = f` iff `⟨DᵏU, φ⟩ = ∫ φ(x) f(x) dx` for every test function
`φ = ∑_A φ_A e_A ∈ 𝓓(Ω; A)`. -/
theorem definition_3_2_i (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    (U : 𝓓'(Ω, EuclideanCliffordCoordinates n)) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) :
    IsCKDistributionalSolution k Ω U f ↔ ∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ),
      ckLeftForm ((ckDiracOn Ω)^[k + 1] U) (CliffordFamily.mk φ) =
        (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * f x)) := sorry

/-- **[BP82, Definition 3.2 (i)], p. 226**: `⟨DᵏU, φ⟩ = ⟨U, φ(−D)ᵏ⟩`. -/
theorem definition_3_2_i_adjoint (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    (U : 𝓓'(Ω, EuclideanCliffordCoordinates n)) (φ : Finset (Fin n) → 𝓓(Ω, ℝ)) :
    ckLeftForm ((ckDiracOn Ω)^[k + 1] U) (CliffordFamily.mk φ) =
      (-1 : ℝ) ^ (k + 1) • ckLeftForm U (CliffordFamily.mk ((ckRightDiracFamily Ω)^[k + 1] φ)) := sorry

/-- **[BP82, Theorem 3.6], p. 228**: a distributional solution `U` of `Dᵏu = f` in `Ω`,
`f ∈ L₁^{loc}(Ω; A)`, is a function `u ∈ L_{q₀}^{loc}(Ω; A)`: `⟨U, φ⟩ = ∫ φ(x) u(x) dx` for all
`φ ∈ 𝓓(Ω; A)`, and in `Ω_ε`, for every `ε > 0`,
`u(y) = ⟨U_x, ((1 − α_ε)E_k(y − x))D_y^k⟩ + α_εE_k ∗ f(y)`. -/
theorem theorem_3_6 (hn : 1 ≤ n) (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {U : 𝓓'(Ω, EuclideanCliffordCoordinates n)} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧
      (∀ q : ℝ, 1 ≤ q → q * (n - k) < n + 1 → LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω) ∧
      (∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ), ckLeftForm U (CliffordFamily.mk φ) =
        (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * u x))) ∧
      ∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
        u y = ckLeftForm U (CliffordFamily.mk fun C => ckKernelTest Ω k hε C y) +
          (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x)) := sorry

/-- **[BP82, Corollary 3.7 (i)], p. 229**: if `f ∈ L_∞^{loc}(Ω; A)` then `u ∈ C_{k−1}(Ω; A)`. -/
theorem corollary_3_7_i (hn : 1 ≤ n) (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {U : 𝓓'(Ω, EuclideanCliffordCoordinates n)} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hfb : ∀ K ⊆ (Ω : Set (EuclideanPoint (n + 1))), IsCompact K →
      ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, ‖𝔈 n (f x)‖ ≤ C)
    (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ k (fun x => 𝔈 n (u x)) Ω ∧ ∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ),
        ckLeftForm U (CliffordFamily.mk φ) = (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * u x)) := sorry

/-- **[BP82, Corollary 3.7 (ii)], p. 229**: if `f ∈ C_r(Ω; A)` then `u ∈ C_{r+k−1}(Ω; A)`. -/
theorem corollary_3_7_ii (hn : 1 ≤ n) (k r : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {U : 𝓓'(Ω, EuclideanCliffordCoordinates n)} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (u x)) Ω ∧ ∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ),
        ckLeftForm U (CliffordFamily.mk φ) = (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * u x)) := sorry

/-- **[BP82, Corollary 3.7 (iii)], p. 229**: if `f ∈ C_∞(Ω; A)` then `u ∈ C_∞(Ω; A)`. -/
theorem corollary_3_7_iii (hn : 1 ≤ n) (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {U : 𝓓'(Ω, EuclideanCliffordCoordinates n)} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ ∞ (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (u x)) Ω ∧ ∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ),
        ckLeftForm U (CliffordFamily.mk φ) = (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * u x)) := sorry

/-- **[BP82, Theorem 3.6], p. 228**, the derivatives: `u` has `∂^βu ∈ L_{q_β}^{loc}(Ω; A)`,
`|β| ≤ k − 1`, `1 ≤ q_β < (m+1)/(m+1−k+|β|)` if `k − |β| < m + 1`, and in `Ω_ε`, for every
`ε > 0`, `∂^βu(y) = ⟨U_x, ∂^β_y((1 − α_ε)E_k(y − x))D_y^k⟩ + ∂^β(α_εE_k) ∗ f(y)`. -/
theorem theorem_3_6_derivatives (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {U : 𝓓'(Ω, EuclideanCliffordCoordinates n)} {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hU : IsCKDistributionalSolution k Ω U f) :
    ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧
      (∀ φ : Finset (Fin n) → 𝓓(Ω, ℝ), ckLeftForm U (CliffordFamily.mk φ) =
        (𝔈 n).symm (∫ x, 𝔈 n ((∑ A, φ A x • 𝔢 n A) * u x))) ∧
      ∀ i ≤ k, ∀ β : Fin i → EuclideanPoint (n + 1),
        ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
          (∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
            LocallyIntegrableOn (fun x => ‖𝔈 n (v x)‖ ^ q) Ω) ∧
          (∀ φ : 𝓓(Ω, ℝ), ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (u x) =
            (-1 : ℝ) ^ i • ∫ x, φ x • 𝔈 n (v x)) ∧
          ∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
            v y = ckLeftForm U (CliffordFamily.mk fun C => ckKernelDerivTest Ω k hε β C y) +
              (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernelDeriv k hε β (y - x) * f x)) := sorry

/-! ## §3, Theorem 3.8 -/


/-- **[BP82, Theorem 3.8], p. 230**: if `u ∈ L₁^{loc}(Ω; A)` is a weak solution of `Dᵏu = f`,
`f ∈ L₁^{loc}(Ω; A)`, then `u ∈ L_{q₀}^{loc}(Ω; A)`. -/
theorem theorem_3_8 (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f)
    {q : ℝ} (hq : 1 ≤ q) (hqk : q * (n - k) < n + 1) :
    LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω := sorry

/-- **[BP82, Theorem 3.8 (i)], p. 230**: if `f ∈ L_∞^{loc}(Ω; A)` then `u ∈ C_{k−1}(Ω; A)`. -/
theorem theorem_3_8_i (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω)
    (hfb : ∀ K ⊆ Ω, IsCompact K → ∃ C : ℝ, ∀ᵐ x ∂volume.restrict K, ‖𝔈 n (f x)‖ ≤ C)
    (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ k (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v := sorry

/-- **[BP82, Theorem 3.8 (ii)], p. 230**: if `f ∈ C_r(Ω; A)` then `u ∈ C_{r+k−1}(Ω; A)`. -/
theorem theorem_3_8_ii (hn : 1 ≤ n) (k r : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v := sorry

/-- **[BP82, Theorem 3.8 (iii)], p. 230**: if `f ∈ C_∞(Ω; A)` then `u ∈ C_∞(Ω; A)`. -/
theorem theorem_3_8_iii (hn : 1 ≤ n) (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : ContDiffOn ℝ ∞ (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContDiffOn ℝ ∞ (fun x => 𝔈 n (v x)) Ω ∧ u =ᵐ[volume.restrict Ω] v := sorry

/-- **[BP82, Theorem 3.8], p. 230**, the representation formula: a weak solution
`u ∈ L₁^{loc}(Ω; A)` of `Dᵏu = f` is given in `Ω_ε`, for every `ε > 0`, by
`u(y) = ∫ ((1 − α_ε)E_k(y − x))D_y^k · u(x) dx + α_εE_k ∗ f(y)`. -/
theorem theorem_3_8_representation (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
      u y = (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffDirac k hε (y - x) * u x)) +
        (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernel k hε (y - x) * f x)) := sorry

/-- **[BP82, Theorem 3.8], p. 230**, the derivatives: `∂^βu ∈ L_{q_β}^{loc}(Ω; A)`,
`|β| ≤ k − 1`, "while analogous formulae hold for the derivatives of `u` in `Ω_ε`":
`∂^βu(y) = ∫ ∂^β_y((1 − α_ε)E_k(y − x))D_y^k · u(x) dx + ∂^β(α_εE_k) ∗ f(y)`. -/
theorem theorem_3_8_derivatives (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    {u f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hu : LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω)
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) (hw : IsCKWeakSolution k Ω u f) :
    ∀ i ≤ k, ∀ β : Fin i → EuclideanPoint (n + 1),
      ∃ v : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        (∀ q : ℝ, 1 ≤ q → q * (n - (k - i : ℕ)) < n + 1 →
          LocallyIntegrableOn (fun x => ‖𝔈 n (v x)‖ ^ q) Ω) ∧
        (∀ φ : 𝓓(Ω, ℝ), ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (u x) =
          (-1 : ℝ) ^ i • ∫ x, φ x • 𝔈 n (v x)) ∧
        ∀ (ε : ℝ) (hε : 0 < ε), ∀ᵐ y ∂volume.restrict (shrinkOpens Ω ε),
          v y = (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffDiracDeriv k hε β (y - x) * u x)) +
            (𝔈 n).symm (∫ x, 𝔈 n (ckCutoffKernelDeriv k hε β (y - x) * f x)) := sorry

/-! ## §4 -/

/-- **[BP82, Theorem 4.1], pp. 230–231**, `x ∈ S̊`, on a ball: for `f ∈ C_k(Ω; A)`,
`∑_{j<k} (−1)ʲ ∫_{∂S} E_{j+1}(y − x) dσ_y Dʲf(y) − (−1)^{k−1} ∫_S E_k(y − x) Dᵏf(y) dy = f(x)`. -/
theorem theorem_4_1_inside (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ}
    (hx : x ∈ euclideanBall c R) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {U : Set (EuclideanPoint (n + 1))} (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    𝔈 n (f x) = ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) +
      (-1 : ℝ) ^ (k + 1) • ∫ y in euclideanBall c R,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) := sorry

/-- **[BP82, Theorem 4.1], pp. 230–231**, `x ∈ co S`, on a ball:
`∑_{j<k} (−1)ʲ ∫_{∂S} E_{j+1}(y − x) dσ_y Dʲf(y) = (−1)^{k−1} ∫_S E_k(y − x) Dᵏf(y) dy`. -/
theorem theorem_4_1_outside (k : ℕ) {c x : EuclideanPoint (n + 1)} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ euclideanClosedBall c R)
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {U : Set (EuclideanPoint (n + 1))}
    (hU : IsOpen U) (hsub : euclideanClosedBall c R ⊆ U)
    (hf : ContDiffOn ℝ (k + 1 : ℕ) (fun y => 𝔈 n (f y)) U) :
    ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j •
        ckBallFlux c R (fun y => ckPolyFundamentalSolution n j (y - x)) (ckPointDirac^[j] f) =
      (-1 : ℝ) ^ k • ∫ y in euclideanBall c R,
        𝔈 n (ckPolyFundamentalSolution n k (y - x) * ckPointDirac^[k + 1] f y) := sorry

/-- **[BP82, 4.2], p. 232**: the Newtonian potential `Φ_S(x) = ∫_S E_k(x − y) ρ(y) dy^{m+1}`. -/
theorem section_4_2 (k : ℕ) (ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint (n + 1)) :
    𝔈 n (ckNewtonianPotential k ρ x) = ∫ y, 𝔈 n (ckPolyFundamentalSolution n k (x - y) * ρ y) := sorry

/-- **[BP82, Property 1], p. 232**, the limit: if `ρ ∈ L₁(S; A)` and `k < m + 1`, then
`lim_{|x|→+∞} Φ_S(x) = 0`. -/
theorem property_1 {k : ℕ} (hk : k < n) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    Tendsto (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (cocompact _) (𝓝 0) := sorry

/-- **[BP82, Property 1], p. 232**: if `ρ ∈ L₁(S; A)` then `Φ_S ∈ M_{(r)}^{(k)}(co S; A)`: smooth
and left `k`-monogenic off `S`. -/
theorem property_1_monogenic (k : ℕ) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    ContDiffOn ℝ ∞ (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (tsupport ρ)ᶜ ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k ρ)) 0 (tsupport ρ)ᶜ := sorry

/-- **[BP82, Property 2 (i)], p. 234**: if `ρ ∈ L_p(S; A)`, `k < m + 1` and `1 ≤ p < (m+1)/k`,
then `Φ_S ∈ L_{r₀}^{loc}(ℝ^{m+1}; A)` for `p ≤ r₀ < p(m+1)/(m+1−kp)`. -/
theorem property_2_i (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) (hρc : HasCompactSupport ρ)
    {r : ℝ} (hr : p ≤ r) (hrp : r * (n + 1 - (k + 1) * p) < p * (n + 1)) :
    LocallyIntegrable (fun x => ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ^ r) := sorry

/-- **[BP82, Property 2 (ii)], p. 234**: if `k ≥ m + 1` and `1 ≤ p < +∞`, or `k < m + 1` and
`(m+1)/k < p < +∞`, then `Φ_S ∈ C₀(ℝ^{m+1}; A)` and `|Φ_S(x)|₀ ≤ M ‖ρ‖_{L_p(S)}` for all
`x ∈ S`. -/
theorem property_2_ii (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hkp : n ≤ k ∨ (k < n ∧ n + 1 < p * (k + 1))) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) → (∀ y ∉ S, ρ y = 0) →
      Continuous (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) ∧
        ∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
          M * (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := sorry

/-- **[BP82, Property 2 (iii)], p. 234**: if `p = +∞` then `Φ_S ∈ C_{k−1}(ℝ^{m+1}; A)`. -/
theorem property_2_iii (hn : 1 ≤ n) (k : ℕ) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) ∞) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ k (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) := sorry

/-- **[BP82, Property 3], p. 235**: if `ρ ∈ L_p(S; A)`, `1 ≤ p ≤ +∞`, the Newtonian potential
`Φ_S` is a weak solution of `Dᵏu = ρ` in `S̊`. -/
theorem property_3 (k : ℕ) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : Integrable (fun y => 𝔈 n (ρ y))) (hρc : HasCompactSupport ρ) :
    IsCKWeakSolution k univ (ckNewtonianPotential k ρ) ρ := sorry

/-- **[BP82, Property 4], p. 236**: if `ρ ∈ Lip_α(S; A)` then `Φ_S` is a strong `C_k`-solution
of `Dᵏu = ρ` in `S̊`. -/
theorem property_4 (hn : 1 ≤ n) (k : ℕ) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S)
    {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hρS : ∀ y ∉ S, ρ y = 0)
    {α C : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hρ : ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ρ x) - 𝔈 n (ρ y)‖ ≤ C * euclideanNorm (x - y) ^ α) :
    ContDiffOn ℝ (k + 1 : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k ρ x)) (interior S) ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k ρ)) ρ (interior S) := sorry

/-- **[BP82, Lemma 4.6], p. 233**: if `f ∈ L₁(S; A)` then `lim_{h→0} ‖f(x + h) − f(x)‖_{L₁(S)} = 0`.
-/
theorem lemma_4_6 {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : Integrable (fun y => 𝔈 n (f y))) :
    Tendsto (fun h : EuclideanPoint (n + 1) => ∫ x, ‖𝔈 n (f (x + h)) - 𝔈 n (f x)‖) (𝓝 0) (𝓝 0) := sorry

/-- **[BP82, Lemma 4.10], p. 237**: `I = ∫_S |u − x|^{−α} |u − y|^{−β} du^{m+1}`,
`0 < α, β < m + 1`, `x, y ∈ S`, satisfies `I ≤ M' |x − y|^{m+1−α−β}` if `α + β > m + 1`,
`I ≤ M'' + C |ln |x − y||` if `α + β = m + 1` and `I ≤ M'''` if `α + β < m + 1`. -/
theorem lemma_4_10 {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {α β : ℝ} (hα : 0 < α)
    (hαn : α < n + 1) (hβ : 0 < β) (hβn : β < n + 1) :
    ∃ M C : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      (n + 1 < α + β → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M * euclideanNorm (x - y) ^ (n + 1 - α - β)) ∧
      (α + β = n + 1 → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M + C * |Real.log (euclideanNorm (x - y))|) ∧
      (α + β < n + 1 → ∫ u in S, euclideanNorm (u - x) ^ (-α) * euclideanNorm (u - y) ^ (-β) ≤
        M) := sorry

/-- **[BP82, Lemma 4.15], p. 241**: let `σ₁, σ₂ > 0`, `σ₁ ≠ σ₂` and `0 ≤ μ ≤ 1`; then
`|σ₁^μ − σ₂^μ| / |σ₁ − σ₂|^μ ≤ 1`. -/
theorem lemma_4_15 {σ₁ σ₂ μ : ℝ} (h₁ : 0 ≤ σ₁) (h₂ : 0 ≤ σ₂) (hμ : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |σ₁ ^ μ - σ₂ ^ μ| ≤ |σ₁ - σ₂| ^ μ := sorry

/-- **[BP82, Property 5], p. 237**: if `ρ ∈ L_p(S; A)` with `m + 1 < p < +∞`, then `Φ_S` is
Hölder continuous on `S` with exponent `α = 1 − (m+1)/p`; for `k = 1`, in the whole space. -/
theorem property_5 (k : ℕ) {p : ℝ} (hp : n + 1 < p) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) {ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hρ : MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p)) (hρS : ∀ y ∉ S, ρ y = 0) :
    (∃ C : ℝ, ∀ x ∈ S, ∀ y ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x) -
      𝔈 n (ckNewtonianPotential k ρ y)‖ ≤ C * euclideanNorm (x - y) ^ (1 - (n + 1) / p)) ∧
    (k = 0 → ∃ C : ℝ, ∀ x y, ‖𝔈 n (ckNewtonianPotential k ρ x) -
      𝔈 n (ckNewtonianPotential k ρ y)‖ ≤ C * euclideanNorm (x - y) ^ (1 - (n + 1) / p)) := sorry

/-- **[BP82, Property 6], p. 239**: if `ρ ∈ C₀(S; A)` then `|Φ_S(x)|₀ ≤ M sup_S |ρ|₀` for all
`x ∈ S`, and `|Φ_S(x) − Φ_S(y)|₀ ≤ M₁ sup_S |ρ|₀ |x − y| ln(2R/|x − y|)` for `x, y ∈ S`,
`R = diam S`. -/
theorem property_6 (k : ℕ) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {R : ℝ}
    (hR : ∀ x ∈ S, ∀ y ∈ S, euclideanNorm (x - y) ≤ R) :
    ∃ M M₁ : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      ContinuousOn (fun y => 𝔈 n (ρ y)) S → (∀ y ∉ S, ρ y = 0) → ∀ B : ℝ,
      (∀ y ∈ S, ‖𝔈 n (ρ y)‖ ≤ B) →
      (∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ M * B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖𝔈 n (ckNewtonianPotential k ρ x) -
        𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
          M₁ * B * euclideanNorm (x - y) * Real.log (2 * R / euclideanNorm (x - y)) := sorry

/-- **[BP82, Property 7], p. 240**: if `ρ ∈ L_∞(S; A)` the estimates of Property 6 hold with the
essential supremum. -/
theorem property_7 (k : ℕ) {S : Set (EuclideanPoint (n + 1))} (hS : IsCompact S) {R : ℝ}
    (hR : ∀ x ∈ S, ∀ y ∈ S, euclideanNorm (x - y) ≤ R) :
    ∃ M M₁ : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) ∞ → (∀ y ∉ S, ρ y = 0) → ∀ B : ℝ,
      (∀ᵐ y, ‖𝔈 n (ρ y)‖ ≤ B) →
      (∀ x ∈ S, ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤ M * B) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖𝔈 n (ckNewtonianPotential k ρ x) -
        𝔈 n (ckNewtonianPotential k ρ y)‖ ≤
          M₁ * B * euclideanNorm (x - y) * Real.log (2 * R / euclideanNorm (x - y)) := sorry

/-- **[BP82, Property 8], p. 241**: if `ρ ∈ L_p(S; A)` with `1 < (m+1)/k < p < m/(k−1)`, then
`|Φ_S(x)|₀ ≤ M ‖ρ‖_{L_p(S)}` for all `x ∈ ℝ^{m+1}`; if `k = m + 1`, for arbitrary `p`. -/
theorem property_8 (k : ℕ) {p : ℝ} (hp : 1 ≤ p)
    (hkp : (n + 1 < p * (k + 1) ∧ p * k < n) ∨ k = n) {S : Set (EuclideanPoint (n + 1))}
    (hS : IsCompact S) :
    ∃ M : ℝ, ∀ ρ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      MemLp (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) → (∀ y ∉ S, ρ y = 0) → ∀ x,
        ‖𝔈 n (ckNewtonianPotential k ρ x)‖ ≤
          M * (eLpNorm (fun y => 𝔈 n (ρ y)) (ENNReal.ofReal p) volume).toReal := sorry

/-! ## §5 -/

/-- **[BP82, 5.1], pp. 242–243**: for `Ω` open and bounded and `f ∈ L₁(Ω; A)` extended by `0`
to `f̃`, `E_k ∗ f̃` is a weak solution of `Dᵏu = f` in `Ω`. -/
theorem section_5_1 (k : ℕ) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : Bornology.IsBounded Ω)
    (hΩm : MeasurableSet Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : IntegrableOn (fun y => 𝔈 n (f y)) Ω) :
    IsCKWeakSolution k Ω (ckNewtonianPotential k (Ω.indicator f)) f := sorry

/-- **[BP82, 5.2], p. 243**: if `f ∈ C_r(Ω; A)`, `r ≥ 1`, on `Ω` open and bounded, then `E_k ∗ f̃`
is a strong `C_{r+k−1}`-solution of `Dᵏu = f` in `Ω`. -/
theorem section_5_2 (hn : 1 ≤ n) (k r : ℕ) (hr : 1 ≤ r) {Ω : Set (EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiffOn ℝ r (fun x => 𝔈 n (f x)) Ω) (hfi : IntegrableOn (fun x => 𝔈 n (f x)) Ω) :
    ContDiffOn ℝ (r + k : ℕ) (fun x => 𝔈 n (ckNewtonianPotential k (Ω.indicator f) x)) Ω ∧
      EqOn (ckPointDirac^[k + 1] (ckNewtonianPotential k (Ω.indicator f))) f Ω := sorry


/-- **[BP82, 5.3], p. 243**: "If `f ∈ L₁^{loc}(Ω; A)` then, in general, this function cannot be
extended to a distribution in `ℝ^{m+1}`": `exp(1/(R − ‖x − c‖))` on the ball `‖x − c‖ < R` is in
`L₁^{loc}` there and is not of slow growth. -/
theorem section_5_3 (c : EuclideanPoint (n + 1)) {R : ℝ} (hR : 0 < R) :
    LocallyIntegrableOn (fun x => 𝔈 n (ckExpInvBoundary c R x)) (Metric.ball c R) ∧
      ¬ IsCKExtendable ⟨Metric.ball c R, Metric.isOpen_ball⟩ (ckExpInvBoundary c R) := sorry

/-- **[BP82, 5.3], pp. 243–244**: for `Ω` open and bounded, `f` can be extended to a distribution
in `ℝ^{m+1}` "if and only if there exists a differential operator `∂^β` and a function `h` which is
continuous in `Ω̄` such that `f = ∂^βh` in `Ω`, or equivalently if and only if `f` can be extended
to a distribution `T` of slow growth in `Ω`: `T ∈ S*(Ω; A) = 𝓓*(Ω̄; A)`". -/
theorem section_5_3_characterization {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    (f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) :
    List.TFAE [IsCKExtendable Ω f,
      ∃ (i : ℕ) (β : Fin i → EuclideanPoint (n + 1))
        (h : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n),
        ContinuousOn (fun x => 𝔈 n (h x)) (closure Ω) ∧
        ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω →
          ∫ x, φ x • 𝔈 n (f x) = ((-1 : ℝ) ^ i) • ∫ x, iteratedFDeriv ℝ i φ x β • 𝔈 n (h x),
      ∃ T : CKDistribution n, Distribution.dsupport T ⊆ closure Ω ∧
        ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω → T φ = ∫ x, φ x • 𝔈 n (f x)] := sorry

/-- **[BP82, 5.3], p. 244**: "So assume that `f ∈ L₁^{loc}(Ω; A)` is extensible to a distribution
`T̃_f`. Then we have in distributional sense `Dᵏ(E_k ∗ T̃_f) = T̃_f` in `𝓓(ℝ^{m+1}; A)` and
`Dᵏ(E_k ∗ T̃_f) = f` in `𝓓(Ω; A)`. This means that `g = E_k ∗ T̃_f` is a distributional solution
of (1). But then we know from Theorem 3.6 that `g` is in fact a weak solution which is in
`L_{q₀}^{loc}(Ω; A)`", for `T̃_f ∈ 𝓓*(Ω̄; A)`. -/
theorem section_5_3_solution (hn : 1 ≤ n) (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {T : CKDistribution n}
    (hT : Distribution.dsupport T ⊆ closure Ω)
    (hTf : ∀ φ : 𝓓(euclideanOpens (n + 1), ℝ), tsupport φ ⊆ Ω → T φ = ∫ x, φ x • 𝔈 n (f x)) :
    (ckDistributionalDirac n)^[k + 1] (ckConvLeft (ckFundDist n k) T) = T ∧
      IsCKDistributionalSolution k Ω (ckRestrict Ω (ckConvLeft (ckFundDist n k) T)) f ∧
      ∃ u : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        LocallyIntegrableOn (fun x => 𝔈 n (u x)) Ω ∧
        (∀ q : ℝ, 1 ≤ q → q * (n - k) < n + 1 →
          LocallyIntegrableOn (fun x => ‖𝔈 n (u x)‖ ^ q) Ω) ∧
        ckRestrict Ω (ckConvLeft (ckFundDist n k) T) = ckOfFunOn Ω u ∧ IsCKWeakSolution k Ω u f := sorry

/-- **[BP82, 5.4], p. 244**: for `f ∈ L₁^{loc}(Ω; A)`, `Ω` bounded, a solution of `Dᵏu = f` is
constructed in `Ω_ε` for every `ε > 0`: `E_k ∗ α_εf`, `α_εf ∈ L₁^{comp}(ℝ^{m+1}; A)`, is a weak
solution of `Dᵏu = f` in `Ω_ε`, the cut-off `α_ε` read as the indicator of `Ω_ε`. -/
theorem section_5_4 (k : ℕ) {Ω : Opens (EuclideanPoint (n + 1))}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))))
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω) {ε : ℝ} (hε : 0 < ε) :
    IsCKWeakSolution k (shrinkOpens Ω ε)
      (ckNewtonianPotential k ((shrinkOpens Ω ε : Set (EuclideanPoint (n + 1))).indicator f)) f := sorry

/-- **[BP82, 5.4], p. 244**, as printed: "if `f ∈ L₁^{loc}(Ω; A)` and `f` is not of slow growth in
`Ω` … with the same mollifier `α_ε` as in 3.2 … `Φ = E_k ∗ α_εf` is a weak solution of (1) in
`Ω_ε` for each `ε > 0`" fails: `α_ε` is supported in `|x| < ε`, and for `Ω = B(c, 3)`, `‖c‖ = 5`,
`f = exp(1/(3 − ‖x − c‖))`, not of slow growth, and `ε = 1`, `α_1f = 0`. -/
theorem section_5_4_printed (k : ℕ) :
    ¬ ∀ (Ω : Opens (EuclideanPoint (n + 1))), Bornology.IsBounded (Ω : Set (EuclideanPoint (n + 1))) →
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
        LocallyIntegrableOn (fun x => 𝔈 n (f x)) Ω → ¬ IsCKExtendable Ω f →
        ∀ (ε : ℝ) (hε : 0 < ε), IsCKWeakSolution k (shrinkOpens Ω ε)
          (ckNewtonianPotential k (fun x => (ckCutoff hε x : ℝ) •
            (Ω : Set (EuclideanPoint (n + 1))).indicator f x)) f := sorry

end CliffordAnalysis.Comparator.BP82
