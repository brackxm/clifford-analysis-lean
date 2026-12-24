/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.FischerExponential
public import ClassicalAnalysis.PolynomialFischer.FischerIsobaricPolar

/-!
# The dual Fischer decomposition and the Fourier–Borel transform

Left `ℝ_m`-linear functionals `G` acting on Clifford-valued polynomials in `u`, given degree by
degree (`P = ⨁_d P_d`): a family `G d : P →ₗ[ℝ_m] ℝ_m` of which only the restriction to `P_d`
matters.  The Dirac derivative of a functional is the distributional one,
`(∂ᵤG)[f] = −G[f ∂ᵤ]` (`functionalDirac`), so `∂ᵤG` vanishes on the right monogenics.

## The Fourier–Borel transform is the Fischer representer

The degree-`d` Fourier–Borel transform `F_d(G)(x) = G_u[⟨x, u⟩ᵈ/d!]` is the realization of the
polynomial `fourierBorelPolynomial G d = ∑_α G[u^α] x^α/α!`
(`cliffordPolynomialRealize_fourierBorelPolynomial`), and it represents `G` on `P_d` for the
Clifford-valued Fischer form: `G[f] = ⟨f̄, F_d(G)⟩` (`apply_eq_cliffordFischerInner_fourierBorelPolynomial`).
Under this correspondence `∂ᵤ` becomes `−x` (`functionalDirac_iterate_apply`), and "vanishes on
every `f(u)u`" becomes "the representer is left monogenic" (`polynomialMonogenic_of_forall`).  So
the dual Fischer decomposition is the Fischer decomposition of the transform:

* `dualFischer_decomposition`, `dualFischer_unique`: `G = ∑ₖ ∂ᵤᵏ Mₖ(G)` with every `Mₖ(G)`
  vanishing on `P·u`, the `Mₖ(G)` unique;
* `exists_monogenicPart`, `monogenicPart_unique`: `M(G) = G − ∂ᵤG₁` vanishing on `P·u`, `G₁`
  unique;
* `forall_rightMonogenic_eq_zero_iff`: `G` vanishes on the right monogenics iff `G = ∂ᵤH`;
* `rightFischer_apply`: `f = ∑ₖ fₖ(u) uᵏ` with `fₖ ∂ᵤ = 0` and `G[f] = ∑ₖ G[fₖ uᵏ]`;
* `fourierBorel_monogenicPart`: `F[M(G)](x) = M(G)_u[⟨x, u⟩ᵈ/d!] = M(G)_u[E_d(x, u)] =
  G_u[E_d(x, u)]`, `E_d` the Fischer exponential of `Transform/FischerExponential.lean`;
* `exists_monogenic_apply_fischerExp`: `x ↦ G_u[E_d(x, u)]` is a left monogenic polynomial.
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Conjugation and the right operators -/

theorem polynomialCliffordConj_smul (c : EuclideanCliffordAlgebra m) (f : CliffordPolynomial m) :
    polynomialCliffordConj (c • f) =
      polynomialRightMul (cliffordConj c) (polynomialCliffordConj f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      rw [TensorProduct.smul_tmul']
      change polynomialCliffordConj (CliffordPolynomial.tmul (c • a) p) =
        polynomialRightMul _ (polynomialCliffordConj (CliffordPolynomial.tmul a p))
      rw [polynomialCliffordConj_tmul, polynomialCliffordConj_tmul, polynomialRightMul_tmul,
        smul_eq_mul, cliffordConj_mul]
  | add f g hf hg => rw [smul_add, map_add, hf, hg, map_add, map_add]

/-- `(f D_r)‾ = −D f̄`. -/
theorem polynomialCliffordConj_polynomialRightDirac (f : CliffordPolynomial m) :
    polynomialCliffordConj (polynomialRightDirac f) =
      -polynomialDirac (polynomialCliffordConj f) := by
  have h := polynomialRightDirac_polynomialCliffordConj (polynomialCliffordConj f)
  rw [polynomialCliffordConj_polynomialCliffordConj] at h
  rw [h, map_neg, polynomialCliffordConj_polynomialCliffordConj]

/-- `(f x)‾ = −x f̄`. -/
theorem polynomialCliffordConj_polynomialRightPosition (f : CliffordPolynomial m) :
    polynomialCliffordConj (polynomialRightPosition f) =
      -polynomialPosition (polynomialCliffordConj f) := by
  have h := congrArg polynomialCliffordConj
    (polynomialCliffordConj_polynomialPosition (polynomialCliffordConj f))
  rw [polynomialCliffordConj_polynomialCliffordConj, map_neg,
    polynomialCliffordConj_polynomialCliffordConj] at h
  rw [h, neg_neg]

private theorem polynomialRightDirac_mem_homogeneous {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m d) :
    polynomialRightDirac f ∈ homogeneousCliffordSubmodule m (d - 1) := by
  rw [← polynomialCliffordConj_polynomialCliffordConj (polynomialRightDirac f),
    polynomialCliffordConj_polynomialRightDirac, map_neg]
  exact Submodule.neg_mem _ (polynomialCliffordConj_mem_homogeneous
    (polynomialDirac_mem_homogeneous (polynomialCliffordConj_mem_homogeneous hf)))

private theorem polynomialRightDirac_eq_zero_of_mem_zero {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m 0) : polynomialRightDirac f = 0 := by
  have h0 := ((mem_homogeneousMonogenicSubmodule _).mp (mem_homogeneousMonogenicSubmodule_zero
    (polynomialCliffordConj_mem_homogeneous hf))).2
  rw [← polynomialCliffordConj_polynomialCliffordConj (polynomialRightDirac f),
    polynomialCliffordConj_polynomialRightDirac, show polynomialDirac _ = 0 from h0, neg_zero,
    map_zero]

private theorem polynomialRightPosition_mem_homogeneous {d : ℕ} {f : CliffordPolynomial m}
    (hf : f ∈ homogeneousCliffordSubmodule m d) :
    polynomialRightPosition f ∈ homogeneousCliffordSubmodule m (d + 1) := by
  rw [← polynomialCliffordConj_polynomialCliffordConj (polynomialRightPosition f),
    polynomialCliffordConj_polynomialRightPosition, map_neg]
  exact Submodule.neg_mem _ (polynomialCliffordConj_mem_homogeneous
    (polynomialPosition_mem_homogeneous (polynomialCliffordConj_mem_homogeneous hf)))

theorem polynomialRightDirac_smul (c : EuclideanCliffordAlgebra m) (f : CliffordPolynomial m) :
    polynomialRightDirac (c • f) = c • polynomialRightDirac f := by
  rw [polynomialRightDirac_eq_sum, polynomialRightDirac_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, polynomialRightMul_smul]

/-- The right Dirac operator `f ↦ f ∂ᵤ` as a left `ℝ_m`-linear map. -/
def polynomialRightDiracCliffordLinear :
    CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] CliffordPolynomial m where
  toFun := polynomialRightDirac
  map_add' := map_add (polynomialRightDiracLinearMap (n := m))
  map_smul' := polynomialRightDirac_smul

private theorem polynomialConj_cliffordInnerPowerKernel (d : ℕ) (t : Fin m → ℝ) :
    polynomialCliffordConj (cliffordInnerPowerKernel m d t) = cliffordInnerPowerKernel m d t := by
  rw [cliffordInnerPowerKernel, CliffordPolynomial.ofMvPolynomial, polynomialCliffordConj_tmul,
    cliffordConj_one]

/-! ## Functionals from Fischer representers -/

private theorem cliffordFischerInner_sub_right (f g h : CliffordPolynomial m) :
    cliffordFischerInner f (g - h) = cliffordFischerInner f g - cliffordFischerInner f h := by
  rw [sub_eq_add_neg, cliffordFischerInner_add_right, cliffordFischerInner_neg_right,
    ← sub_eq_add_neg]

/-- The functional `f ↦ ⟨f̄, A⟩` represented by `A` for the Clifford-valued Fischer form; it is left
`ℝ_m`-linear. -/
def fischerFunctional (A : CliffordPolynomial m) :
    CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m where
  toFun p := cliffordFischerInner (polynomialCliffordConj p) A
  map_add' p q := by rw [map_add, cliffordFischerInner_add_left]
  map_smul' c p := by
    rw [polynomialCliffordConj_smul, cliffordFischerInner_polynomialRightMul_left,
      cliffordConj_cliffordConj]
    rfl

@[simp]
theorem fischerFunctional_apply (A p : CliffordPolynomial m) :
    fischerFunctional A p = cliffordFischerInner (polynomialCliffordConj p) A :=
  rfl

/-- **Nondegeneracy**: two homogeneous polynomials of degree `d` with the same pairings against
`P_d` are equal (test against `⟨x, ·⟩ᵈ/d!` and realize). -/
private theorem eq_of_forall_cliffordFischerInner_eq {d : ℕ} {A B : CliffordPolynomial m}
    (hA : A ∈ homogeneousCliffordSubmodule m d) (hB : B ∈ homogeneousCliffordSubmodule m d)
    (h : ∀ p ∈ homogeneousCliffordSubmodule m d,
      cliffordFischerInner (polynomialCliffordConj p) A =
        cliffordFischerInner (polynomialCliffordConj p) B) : A = B := by
  refine cliffordPolynomialRealize_injective m (funext fun x => ?_)
  have hx := h _ (cliffordInnerPowerKernel_mem d x)
  rwa [polynomialConj_cliffordInnerPowerKernel, cliffordFischerInner_cliffordInnerPowerKernel hA,
    cliffordFischerInner_cliffordInnerPowerKernel hB] at hx

/-- A homogeneous polynomial of degree `d + 1` whose pairing with every `f u` vanishes is left
monogenic: `⟨(f u)‾, A⟩ = ⟨f̄, D A⟩`. -/
theorem polynomialMonogenic_of_forall {d : ℕ} {A : CliffordPolynomial m}
    (hA : A ∈ homogeneousCliffordSubmodule m (d + 1))
    (h : ∀ f ∈ homogeneousCliffordSubmodule m d,
      cliffordFischerInner (polynomialCliffordConj (polynomialRightPosition f)) A = 0) :
    PolynomialMonogenic A := by
  have hDA : polynomialDirac A ∈ homogeneousCliffordSubmodule m d := by
    simpa using polynomialDirac_mem_homogeneous hA
  refine eq_of_forall_cliffordFischerInner_eq hDA (Submodule.zero_mem _) fun p hp => ?_
  have hp' := h _ hp
  rwa [polynomialCliffordConj_polynomialRightPosition,
    cliffordFischerInner_neg_left, cliffordFischerInner_polynomialPosition, neg_neg,
    ← cliffordFischerInner_zero_right (polynomialCliffordConj p)] at hp'

/-- The converse: a left monogenic representer vanishes on every `f u`. -/
private theorem cliffordFischerInner_polynomialRightPosition_eq_zero {A : CliffordPolynomial m}
    (hA : PolynomialMonogenic A) (f : CliffordPolynomial m) :
    cliffordFischerInner (polynomialCliffordConj (polynomialRightPosition f)) A = 0 := by
  rw [polynomialCliffordConj_polynomialRightPosition, cliffordFischerInner_neg_left,
    cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic hA, neg_zero]

/-- A left monogenic `x`-multiple vanishes: `M_d ∩ x P_{d−1} = 0`. -/
private theorem polynomialPosition_eq_zero_of_monogenic (hm : 0 < m) {d : ℕ} {B : CliffordPolynomial m}
    (hB : polynomialPosition B ∈ homogeneousCliffordSubmodule m d)
    (hmono : PolynomialMonogenic (polynomialPosition B)) : polynomialPosition B = 0 := by
  refine cliffordPolynomialRealize_injective m (funext fun x => ?_)
  rw [← cliffordFischerInner_cliffordInnerPowerKernel hB x,
    cliffordFischerInner_cliffordInnerPowerKernel_eq_fischerExpKernel hm hmono,
    cliffordFischerInner_monogenic_polynomialPosition_eq_zero
      ((mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d x)).2, map_zero,
    Pi.zero_apply]

/-! ## The Fourier–Borel transform -/

/-- The multi-indices of degree `d`. -/
def degreeIndices (m d : ℕ) : Finset (Fin m →₀ ℕ) :=
  (piAntidiag univ d).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_degreeIndices {d : ℕ} {α : Fin m →₀ ℕ} : α ∈ degreeIndices m d ↔ α.degree = d := by
  rw [degreeIndices, Finset.mem_map_equiv, Equiv.symm_symm, mem_piAntidiag,
    Finsupp.degree_eq_sum]
  simp

private theorem support_subset_degreeIndices {d : ℕ} {p : MvPolynomial (Fin m) ℝ} (hp : p.IsHomogeneous d) :
    p.support ⊆ degreeIndices m d := fun α hα => by
  rw [mem_degreeIndices, Finsupp.degree_apply]
  exact (hp.degree_eq_sum_deg_support hα).symm

/-- The polynomial `∑_{|α| = d} G[u^α] x^α/α!` of the **degree-`d` Fourier–Borel transform**
`F_d(G)(x) = G_u[⟨x, u⟩ᵈ/d!]`. -/
def fourierBorelPolynomial
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) : CliffordPolynomial m :=
  ∑ α ∈ degreeIndices m d, CliffordPolynomial.tmul
    ((fischerWeight α)⁻¹ • G (CliffordPolynomial.ofMvPolynomial (monomial α 1))) (monomial α 1)

/-- `F_d(G)` is homogeneous of degree `d`. -/
theorem fourierBorelPolynomial_mem
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) : fourierBorelPolynomial G d ∈ homogeneousCliffordSubmodule m d :=
  Submodule.sum_mem _ fun _ hα => CliffordPolynomial.tmul_mem_homogeneous _
    (isHomogeneous_monomial _ (mem_degreeIndices.mp hα))

/-- **The Fourier–Borel transform represents the functional**: `G[f] = ⟨f̄, F_d(G)⟩` for `f`
homogeneous of degree `d`. -/
theorem apply_eq_cliffordFischerInner_fourierBorelPolynomial
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    {d : ℕ} {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m d) :
    G p = cliffordFischerInner (polynomialCliffordConj p) (fourierBorelPolynomial G d) := by
  obtain ⟨T, rfl⟩ := hp
  induction T using TensorProduct.inductionOn with
  | tmul a q =>
      rw [homogeneousCliffordInclusion_tmul, polynomialCliffordConj_tmul, fourierBorelPolynomial,
        cliffordFischerInner_sum_right]
      simp only [cliffordFischerInner_tmul, cliffordConj_cliffordConj]
      have hq : q.1 = ∑ α ∈ degreeIndices m d, q.1.coeff α • monomial α (1 : ℝ) := by
        conv_lhs => rw [q.1.as_sum]
        refine Finset.sum_subset (support_subset_degreeIndices q.2) (fun α _ hα => ?_) |>.trans
          (Finset.sum_congr rfl fun α _ => ?_)
        · rw [notMem_support_iff.mp hα, map_zero]
        · rw [smul_monomial, smul_eq_mul, mul_one]
      have hG : G (CliffordPolynomial.tmul a q.1) =
          ∑ α ∈ degreeIndices m d, q.1.coeff α •
            (a * G (CliffordPolynomial.ofMvPolynomial (monomial α 1))) := by
        conv_lhs => rw [hq]
        rw [show CliffordPolynomial.tmul a (∑ α ∈ degreeIndices m d, q.1.coeff α • monomial α 1) =
            ∑ α ∈ degreeIndices m d, q.1.coeff α •
              (a • CliffordPolynomial.ofMvPolynomial (monomial α 1)) by
          rw [CliffordPolynomial.tmul, TensorProduct.tmul_sum]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [TensorProduct.tmul_smul, CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul]
          simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_sum]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [LinearMap.map_smul_of_tower, map_smul, smul_eq_mul]
      rw [hG]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [fischerInner_comm, fischerInner_monomial_one, mul_smul_comm, smul_smul]
      congr 1
      field_simp [(fischerWeight_pos α).ne']
  | add T₁ T₂ h₁ h₂ =>
      rw [map_add, map_add, h₁, h₂, map_add, cliffordFischerInner_add_left]

/-- **`F_d(G)(x) = G_u[⟨x, u⟩ᵈ/d!]`**. -/
theorem cliffordPolynomialRealize_fourierBorelPolynomial
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) (x : Fin m → ℝ) :
    cliffordPolynomialRealize m (fourierBorelPolynomial G d) x = G (cliffordInnerPowerKernel m d x) := by
  rw [apply_eq_cliffordFischerInner_fourierBorelPolynomial G (cliffordInnerPowerKernel_mem d x),
    polynomialConj_cliffordInnerPowerKernel,
    cliffordFischerInner_cliffordInnerPowerKernel (fourierBorelPolynomial_mem G d)]

/-! ## The Dirac derivative of a functional -/

/-- The **Dirac derivative of a functional**, degree by degree: `(∂ᵤG)_d[f] = −G_{d−1}[f ∂ᵤ]`. -/
def functionalDirac
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m :=
  fun d => -((G (d - 1)).comp polynomialRightDiracCliffordLinear)

private theorem functionalDirac_apply
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) (p : CliffordPolynomial m) :
    functionalDirac G d p = -G (d - 1) (polynomialRightDirac p) :=
  rfl

/-- `∂ᵤG` vanishes on every right monogenic polynomial. -/
private theorem functionalDirac_apply_eq_zero
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (d : ℕ) {f : CliffordPolynomial m} (hf : PolynomialRightMonogenic f) :
    functionalDirac G d f = 0 := by
  rw [functionalDirac_apply, show polynomialRightDirac f = 0 from hf, map_zero, neg_zero]

/-- **`∂ᵤ` is `−x` on representers**: if `G_j[f] = ⟨f̄, B_j⟩` on every `P_j`, then
`(∂ᵤᵏG)_d[f] = ⟨f̄, (−1)ᵏ xᵏ B_{d−k}⟩` for `k ≤ d` and `0` for `k > d`. -/
theorem functionalDirac_iterate_apply
    {G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m}
    {B : ℕ → CliffordPolynomial m}
    (hG : ∀ j, ∀ p ∈ homogeneousCliffordSubmodule m j,
      G j p = cliffordFischerInner (polynomialCliffordConj p) (B j))
    (k : ℕ) {d : ℕ} {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m d) :
    (functionalDirac^[k] G) d p = if k ≤ d then cliffordFischerInner (polynomialCliffordConj p)
      (((-1 : ℝ) ^ k) • polynomialPositionPower k (B (d - k))) else 0 := by
  induction k generalizing d p with
  | zero => simp [hG d p hp]
  | succ k ih =>
      rw [Function.iterate_succ_apply', functionalDirac_apply]
      cases d with
      | zero =>
          rw [polynomialRightDirac_eq_zero_of_mem_zero hp, map_zero, neg_zero, ite_eq_right (by omega)]
      | succ d =>
          have hDp := polynomialRightDirac_mem_homogeneous hp
          rw [Nat.add_sub_cancel] at hDp ⊢
          rw [ih hDp]
          by_cases hk : k ≤ d
          · rw [ite_eq_left hk, ite_eq_left (by omega), show d + 1 - (k + 1) = d - k by omega,
              polynomialCliffordConj_polynomialRightDirac, cliffordFischerInner_neg_left, neg_neg,
              ← cliffordFischerInner_conj _ (polynomialDirac (polynomialCliffordConj p)),
              ← neg_neg (cliffordFischerInner _ (polynomialDirac (polynomialCliffordConj p))),
              ← cliffordFischerInner_polynomialPosition, map_neg, cliffordFischerInner_conj,
              polynomialPositionPower_succ,
              show polynomialPosition (((-1 : ℝ) ^ k) • polynomialPositionPower k (B (d - k))) =
                ((-1 : ℝ) ^ k) • polynomialPosition (polynomialPositionPower k (B (d - k))) from
                map_smul (polynomialPositionLinearMap (n := m)) _ _, ← cliffordFischerInner_neg_right]
            congr 1
            rw [pow_succ, mul_neg_one]
            module
          · rw [ite_eq_right hk, ite_eq_right (by omega), neg_zero]

/-! ## The dual Fischer decomposition -/

/-- **Fischer components** of a homogeneous `A` of degree `d`: `A = ∑_{k ≤ d} xᵏ Nₖ`,
`Nₖ ∈ M_{d−k}`. -/
theorem exists_fischerComponents (hm : 0 < m) {d : ℕ} {A : CliffordPolynomial m}
    (hA : A ∈ homogeneousCliffordSubmodule m d) :
    ∃ N : ℕ → CliffordPolynomial m, (∀ k, N k ∈ homogeneousMonogenicSubmodule m (d - k)) ∧
      A = ∑ k ∈ range (d + 1), polynomialPositionPower k (N k) := by
  have hA' : A ∈ ⨆ s, positionMonogenicPiece m d s := by
    rw [iSup_positionMonogenicPiece hm d]
    exact hA
  refine Submodule.iSup_induction _ (motive := fun A => ∃ N : ℕ → CliffordPolynomial m,
      (∀ k, N k ∈ homogeneousMonogenicSubmodule m (d - k)) ∧
        A = ∑ k ∈ range (d + 1), polynomialPositionPower k (N k)) hA' ?_ ?_ ?_
  · intro s q hq
    obtain ⟨M, hM, rfl⟩ := mem_positionMonogenicPiece.mp hq
    classical
    refine ⟨Pi.single (s : ℕ) M, fun k => ?_, ?_⟩
    · by_cases hk : k = s
      · subst hk; simpa using hM
      · rw [Pi.single_eq_of_ne hk]; exact Submodule.zero_mem _
    · rw [Finset.sum_eq_single (s : ℕ) (fun k _ hk => by
          rw [Pi.single_eq_of_ne hk, ← polynomialPositionPowerLinearMap_apply, map_zero])
        (fun h => absurd (Finset.mem_range.mpr s.2) h), Pi.single_eq_same]
  · exact ⟨0, fun _ => Submodule.zero_mem _, by
      simp [← polynomialPositionPowerLinearMap_apply]⟩
  · rintro _ _ ⟨N₁, hN₁, rfl⟩ ⟨N₂, hN₂, rfl⟩
    refine ⟨N₁ + N₂, fun k => Submodule.add_mem _ (hN₁ k) (hN₂ k), ?_⟩
    simp only [← polynomialPositionPowerLinearMap_apply, Pi.add_apply, map_add,
      Finset.sum_add_distrib]

/-- **Uniqueness of the Fischer components.** -/
private theorem fischerComponents_unique (hm : 0 < m) {d : ℕ} {N N' : ℕ → CliffordPolynomial m}
    (hN : ∀ k, N k ∈ homogeneousMonogenicSubmodule m (d - k))
    (hN' : ∀ k, N' k ∈ homogeneousMonogenicSubmodule m (d - k))
    (h : ∑ k ∈ range (d + 1), polynomialPositionPower k (N k) =
      ∑ k ∈ range (d + 1), polynomialPositionPower k (N' k)) {k : ℕ} (hk : k ≤ d) :
    N k = N' k := by
  let F : ∀ s : Fin (d + 1), ↥(positionMonogenicPiece m d s) := fun s =>
    ⟨polynomialPositionPower s (N s), mem_positionMonogenicPiece.mpr ⟨_, hN s, rfl⟩⟩
  let F' : ∀ s : Fin (d + 1), ↥(positionMonogenicPiece m d s) := fun s =>
    ⟨polynomialPositionPower s (N' s), mem_positionMonogenicPiece.mpr ⟨_, hN' s, rfl⟩⟩
  have hFF := positionMonogenicPiece_sum_injective hm d (F := F) (G := F') (by
    simpa [F, F', Fin.sum_univ_eq_sum_range (fun k => polynomialPositionPower k (N k)),
      Fin.sum_univ_eq_sum_range (fun k => polynomialPositionPower k (N' k))] using h)
  have hk' := congrArg Subtype.val (congrFun hFF ⟨k, Nat.lt_succ_of_le hk⟩)
  simp only [F, F'] at hk'
  rw [← sub_eq_zero]
  refine eq_zero_of_polynomialPositionPower_eq_zero hm (p := k) ?_
  rw [← polynomialPositionPowerLinearMap_apply, map_sub, polynomialPositionPowerLinearMap_apply,
    polynomialPositionPowerLinearMap_apply, hk', sub_self]

open scoped Classical in
/-- A choice of Fischer components of `A` in degree `d` (`0` outside the hypotheses). -/
def fischerComponents (m d : ℕ) (A : CliffordPolynomial m) : ℕ → CliffordPolynomial m :=
  if h : 0 < m ∧ A ∈ homogeneousCliffordSubmodule m d then
    (exists_fischerComponents h.1 h.2).choose
  else 0

/-- The chosen Fischer components are components: `A = ∑_{k ≤ d} xᵏ Nₖ`, `Nₖ ∈ M_{d−k}`. -/
theorem fischerComponents_spec (hm : 0 < m) {d : ℕ} {A : CliffordPolynomial m}
    (hA : A ∈ homogeneousCliffordSubmodule m d) :
    (∀ k, fischerComponents m d A k ∈ homogeneousMonogenicSubmodule m (d - k)) ∧
      A = ∑ k ∈ range (d + 1), polynomialPositionPower k (fischerComponents m d A k) := by
  rw [fischerComponents, dite_eq_left ⟨hm, hA⟩]
  exact (exists_fischerComponents hm hA).choose_spec

/-- The functionals `Mₖ(G)` of the **dual Fischer decomposition**: in degree `j` the one represented
by `(−1)ᵏ` times the `k`-th Fischer component of `F_{j+k}(G)`. -/
def dualFischerComponent
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (k : ℕ) : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m :=
  fun j => fischerFunctional (((-1 : ℝ) ^ k) •
    fischerComponents m (j + k) (fourierBorelPolynomial (G (j + k)) (j + k)) k)

private theorem dualFischerComponent_mem (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (k j : ℕ) :
    ((-1 : ℝ) ^ k) • fischerComponents m (j + k) (fourierBorelPolynomial (G (j + k)) (j + k)) k ∈
      homogeneousMonogenicSubmodule m j := by
  have h := (fischerComponents_spec hm (fourierBorelPolynomial_mem (G (j + k)) (j + k))).1 k
  rw [Nat.add_sub_cancel] at h
  exact Submodule.smul_mem _ _ h

/-- **The dual Fischer decomposition** `G = ∑ₖ ∂ᵤᵏ Mₖ(G)`: every `Mₖ(G)` vanishes on all `f(u)u`,
and on `P_d`, `G = ∑_{k ≤ d} ∂ᵤᵏ Mₖ(G)`. -/
theorem dualFischer_decomposition (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    (∀ k d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      dualFischerComponent G k (d + 1) (polynomialRightPosition f) = 0) ∧
    (∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d,
      G d p = ∑ k ∈ range (d + 1), (functionalDirac^[k] (dualFischerComponent G k)) d p) := by
  refine ⟨fun k d f _ => cliffordFischerInner_polynomialRightPosition_eq_zero
    ((mem_homogeneousMonogenicSubmodule _).mp (dualFischerComponent_mem hm G k (d + 1))).2 f,
    fun d p hp => ?_⟩
  have hiter : ∀ k ∈ range (d + 1), (functionalDirac^[k] (dualFischerComponent G k)) d p =
      cliffordFischerInner (polynomialCliffordConj p) (polynomialPositionPower k
        (fischerComponents m d (fourierBorelPolynomial (G d) d) k)) := by
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [functionalDirac_iterate_apply (B := fun j => ((-1 : ℝ) ^ k) •
      fischerComponents m (j + k) (fourierBorelPolynomial (G (j + k)) (j + k)) k)
      (fun j p _ => rfl) k hp, ite_eq_left hk', Nat.sub_add_cancel hk', ← polynomialPositionPowerLinearMap_apply,
      map_smul, smul_smul, ← mul_pow, show ((-1 : ℝ) * -1) = 1 by norm_num, one_pow, one_smul,
      polynomialPositionPowerLinearMap_apply]
  rw [Finset.sum_congr rfl hiter, ← cliffordFischerInner_sum_right,
    ← (fischerComponents_spec hm (fourierBorelPolynomial_mem (G d) d)).2]
  exact apply_eq_cliffordFischerInner_fourierBorelPolynomial (G d) hp

/-- **The dual Fischer decomposition is unique**: any family `M'ₖ` vanishing on all `f(u)u` with
`G = ∑ₖ ∂ᵤᵏ M'ₖ` on every `P_d` agrees with `Mₖ(G)` on every `P_j`. -/
theorem dualFischer_unique (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (M' : ℕ → ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (hvan : ∀ k d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      M' k (d + 1) (polynomialRightPosition f) = 0)
    (hsum : ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d,
      G d p = ∑ k ∈ range (d + 1), (functionalDirac^[k] (M' k)) d p)
    (k j : ℕ) {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m j) :
    M' k j p = dualFischerComponent G k j p := by
  set B : ℕ → ℕ → CliffordPolynomial m := fun k j => fourierBorelPolynomial (M' k j) j
  have hB : ∀ k j, ∀ p ∈ homogeneousCliffordSubmodule m j,
      M' k j p = cliffordFischerInner (polynomialCliffordConj p) (B k j) := fun k j p hp =>
    apply_eq_cliffordFischerInner_fourierBorelPolynomial _ hp
  have hBmono : ∀ k j, B k j ∈ homogeneousMonogenicSubmodule m j := by
    intro k j
    cases j with
    | zero => exact mem_homogeneousMonogenicSubmodule_zero (fourierBorelPolynomial_mem _ 0)
    | succ j =>
        refine (mem_homogeneousMonogenicSubmodule _).mpr ⟨fourierBorelPolynomial_mem _ _,
          polynomialMonogenic_of_forall (fourierBorelPolynomial_mem _ _) fun f hf => ?_⟩
        rw [← hB k (j + 1) _ (polynomialRightPosition_mem_homogeneous hf)]
        exact hvan k j f hf
  -- the representer of `G d` is `∑ₖ (−1)ᵏ xᵏ B k (d − k)`
  set d := j + k
  have hrep : fourierBorelPolynomial (G d) d = ∑ i ∈ range (d + 1),
      polynomialPositionPower i (((-1 : ℝ) ^ i) • B i (d - i)) := by
    refine eq_of_forall_cliffordFischerInner_eq (fourierBorelPolynomial_mem _ d)
      (Submodule.sum_mem _ fun i hi => ?_) fun q hq => ?_
    · have h := polynomialPositionPower_mem_homogeneous i (Submodule.smul_of_tower_mem _ ((-1 : ℝ) ^ i)
        ((mem_homogeneousMonogenicSubmodule _).mp (hBmono i (d - i))).1)
      rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))] at h
    · rw [← apply_eq_cliffordFischerInner_fourierBorelPolynomial _ hq, hsum d q hq,
        cliffordFischerInner_sum_right]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [functionalDirac_iterate_apply (hB i) i hq,
        ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)),
        ← polynomialPositionPowerLinearMap_apply i (((-1 : ℝ) ^ i) • B i (d - i)), map_smul,
        polynomialPositionPowerLinearMap_apply]
  have hspec := fischerComponents_spec hm (fourierBorelPolynomial_mem (G d) d)
  have heq := fischerComponents_unique hm (N := fun i => ((-1 : ℝ) ^ i) • B i (d - i))
    (N' := fischerComponents m d (fourierBorelPolynomial (G d) d))
    (fun i => Submodule.smul_mem _ _ (hBmono i (d - i))) hspec.1
    (hrep.symm.trans hspec.2) (k := k) (by omega)
  rw [hB k j p hp, dualFischerComponent, fischerFunctional_apply, ← heq,
    show d - k = j by omega, smul_smul, ← mul_pow, show ((-1 : ℝ) * -1) = 1 by norm_num, one_pow,
    one_smul]

/-! ## The monogenic part -/

open scoped Classical in
/-- A choice of the two-piece decomposition `A = N + x g` of a homogeneous `A` of degree `d`. -/
private def monogenicSplit (m d : ℕ) (A : CliffordPolynomial m) : CliffordPolynomial m :=
  if h : 0 < m ∧ A ∈ homogeneousCliffordSubmodule m d then
    (exists_monogenic_add_polynomialPosition h.1 h.2).choose_spec.2.choose
  else 0

private theorem monogenicSplit_spec (hm : 0 < m) {d : ℕ} {A : CliffordPolynomial m}
    (hA : A ∈ homogeneousCliffordSubmodule m d) :
    monogenicSplit m d A ∈ homogeneousCliffordSubmodule m (d - 1) ∧
      PolynomialMonogenic (A - polynomialPosition (monogenicSplit m d A)) ∧
      (d = 0 → monogenicSplit m d A = 0) := by
  rw [monogenicSplit, dite_eq_left ⟨hm, hA⟩]
  have hQ := (exists_monogenic_add_polynomialPosition hm hA).choose_spec.1
  obtain ⟨hg, hA', h0⟩ :=
    (exists_monogenic_add_polynomialPosition hm hA).choose_spec.2.choose_spec
  refine ⟨hg, ?_, h0⟩
  nth_rw 1 [hA']
  rw [add_sub_cancel_right]
  exact ((mem_homogeneousMonogenicSubmodule _).mp hQ).2

/-- The functional `G₁` of the monogenic part, represented in degree `j` by `−g_{j+1}`, where
`F_{j+1}(G) = N + x g_{j+1}`. -/
private def monogenicPartCorrection
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m :=
  fun j => fischerFunctional (-monogenicSplit m (j + 1) (fourierBorelPolynomial (G (j + 1)) (j + 1)))

private theorem functionalDirac_monogenicPartCorrection_apply
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    {d : ℕ} {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m (d + 1)) :
    functionalDirac (monogenicPartCorrection G) (d + 1) p =
      cliffordFischerInner (polynomialCliffordConj p)
        (polynomialPosition (monogenicSplit m (d + 1) (fourierBorelPolynomial (G (d + 1)) (d + 1)))) := by
  have h := functionalDirac_iterate_apply (G := monogenicPartCorrection G)
    (B := fun j => -monogenicSplit m (j + 1) (fourierBorelPolynomial (G (j + 1)) (j + 1)))
    (fun j p _ => rfl) 1 hp
  rw [Function.iterate_one, ite_eq_left (by omega), Nat.add_sub_cancel] at h
  rw [h]
  congr 1
  simp only [pow_one, polynomialPositionPower_succ, polynomialPositionPower_zero]
  rw [show polynomialPosition (-monogenicSplit m (d + 1) (fourierBorelPolynomial (G (d + 1)) (d + 1)))
      = -polynomialPosition (monogenicSplit m (d + 1) (fourierBorelPolynomial (G (d + 1)) (d + 1)))
      from map_neg (polynomialPositionLinearMap (n := m)) _]
  module

/-- **The monogenic part** `M(G) = G − ∂ᵤG₁` vanishes on every `f(u)u`. -/
theorem exists_monogenicPart (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    ∃ G₁ : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
      ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
        G (d + 1) (polynomialRightPosition f) -
          functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0 := by
  refine ⟨monogenicPartCorrection G, fun d f hf => ?_⟩
  have hRf := polynomialRightPosition_mem_homogeneous hf
  rw [functionalDirac_monogenicPartCorrection_apply G hRf,
    apply_eq_cliffordFischerInner_fourierBorelPolynomial _ hRf, ← cliffordFischerInner_sub_right]
  exact cliffordFischerInner_polynomialRightPosition_eq_zero
    (monogenicSplit_spec hm (fourierBorelPolynomial_mem (G (d + 1)) (d + 1))).2.1 f

/-- **The functional `G₁` of the monogenic part is unique** on every `P_j`. -/
theorem monogenicPart_unique (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (G₁ G₁' : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (h₁ : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0)
    (h₁' : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁' (d + 1) (polynomialRightPosition f) = 0)
    (j : ℕ) {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m j) :
    G₁ j p = G₁' j p := by
  set B := fourierBorelPolynomial (G₁ j - G₁' j) j
  have hBmem := fourierBorelPolynomial_mem (G₁ j - G₁' j) j
  have hrep : ∀ i, ∀ q ∈ homogeneousCliffordSubmodule m i, (fun i => G₁ i - G₁' i) i q =
      cliffordFischerInner (polynomialCliffordConj q)
        (fourierBorelPolynomial (G₁ i - G₁' i) i) := fun i q hq =>
    apply_eq_cliffordFischerInner_fourierBorelPolynomial _ hq
  -- `∂ᵤ(G₁ − G₁')` vanishes on `P·u`, so `−x B` is monogenic, hence zero
  have hxB : PolynomialMonogenic (polynomialPosition B) := by
    have hmem := polynomialPosition_mem_homogeneous hBmem
    refine polynomialMonogenic_of_forall hmem fun f hf => ?_
    have hRf := polynomialRightPosition_mem_homogeneous hf
    have h := functionalDirac_iterate_apply hrep 1 hRf
    rw [Function.iterate_one, ite_eq_left (by omega), Nat.add_sub_cancel,
      show ((-1 : ℝ) ^ 1 • polynomialPositionPower 1 (fourierBorelPolynomial (G₁ j - G₁' j) j)) =
        -polynomialPosition B by
          simp only [pow_one, polynomialPositionPower_succ, polynomialPositionPower_zero, B]
          module,
      cliffordFischerInner_neg_right] at h
    have hdiff : functionalDirac (fun i => G₁ i - G₁' i) (j + 1) (polynomialRightPosition f) =
        functionalDirac G₁ (j + 1) (polynomialRightPosition f) -
          functionalDirac G₁' (j + 1) (polynomialRightPosition f) := by
      simp only [functionalDirac_apply, LinearMap.sub_apply]
      abel
    rw [hdiff, show functionalDirac G₁ (j + 1) (polynomialRightPosition f) =
        G (j + 1) (polynomialRightPosition f) from (sub_eq_zero.mp (h₁ j f hf)).symm,
      show functionalDirac G₁' (j + 1) (polynomialRightPosition f) =
        G (j + 1) (polynomialRightPosition f) from (sub_eq_zero.mp (h₁' j f hf)).symm,
      sub_self, eq_comm, neg_eq_zero] at h
    exact h
  have hB0 : B = 0 := polynomialPositionLinearMap_injective hm (by
    rw [map_zero]
    exact polynomialPosition_eq_zero_of_monogenic hm (polynomialPosition_mem_homogeneous hBmem) hxB)
  have h := hrep j p hp
  rw [show fourierBorelPolynomial (G₁ j - G₁' j) j = B from rfl, hB0,
    cliffordFischerInner_zero_right, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

/-! ## Functionals vanishing on the right monogenics -/

/-- **`G` vanishes on the right monogenic polynomials iff `G = ∂ᵤH`**. -/
theorem forall_rightMonogenic_eq_zero_iff (hm : 0 < m)
    (G : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) :
    (∀ d, ∀ f ∈ homogeneousRightMonogenicSubmodule m d, G d f = 0) ↔
      ∃ H : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m,
        ∀ d, ∀ p ∈ homogeneousCliffordSubmodule m d, G d p = functionalDirac H d p := by
  constructor
  · intro hG
    -- the monogenic Fischer component of every representer vanishes
    have hsplit : ∀ d, fourierBorelPolynomial (G d) d =
        polynomialPosition (monogenicSplit m d (fourierBorelPolynomial (G d) d)) := by
      intro d
      obtain ⟨-, hmono, -⟩ := monogenicSplit_spec hm (fourierBorelPolynomial_mem (G d) d)
      rw [← sub_eq_zero]
      refine cliffordPolynomialRealize_injective m (funext fun x => ?_)
      have hmem : fourierBorelPolynomial (G d) d -
          polynomialPosition (monogenicSplit m d (fourierBorelPolynomial (G d) d)) ∈
            homogeneousCliffordSubmodule m d := by
        refine Submodule.sub_mem _ (fourierBorelPolynomial_mem _ d) ?_
        rcases Nat.eq_zero_or_pos d with rfl | hd
        · rw [(monogenicSplit_spec hm (fourierBorelPolynomial_mem (G 0) 0)).2.2 rfl,
            show polynomialPosition (0 : CliffordPolynomial m) = 0 from
              map_zero (polynomialPositionLinearMap (n := m))]
          exact Submodule.zero_mem _
        · have h := polynomialPosition_mem_homogeneous
            (monogenicSplit_spec hm (fourierBorelPolynomial_mem (G d) d)).1
          rwa [Nat.sub_add_cancel hd] at h
      rw [← cliffordFischerInner_cliffordInnerPowerKernel hmem x,
        cliffordFischerInner_cliffordInnerPowerKernel_eq_fischerExpKernel hm hmono,
        cliffordFischerInner_sub_right,
        cliffordFischerInner_monogenic_polynomialPosition_eq_zero
          ((mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d x)).2, sub_zero,
        ← polynomialCliffordConj_polynomialCliffordConj (fischerExpKernel m d x),
        ← apply_eq_cliffordFischerInner_fourierBorelPolynomial _
          (polynomialCliffordConj_mem_homogeneous (((mem_homogeneousMonogenicSubmodule _).mp
            (fischerExpKernel_mem hm d x)).1)),
        hG d _ (polynomialCliffordConj_mem_homogeneousRightMonogenic (fischerExpKernel_mem hm d x)),
        map_zero, Pi.zero_apply]
    refine ⟨monogenicPartCorrection G, fun d p hp => ?_⟩
    rw [apply_eq_cliffordFischerInner_fourierBorelPolynomial _ hp, hsplit d]
    cases d with
    | zero =>
        rw [(monogenicSplit_spec hm (fourierBorelPolynomial_mem (G 0) 0)).2.2 rfl,
          show polynomialPosition (0 : CliffordPolynomial m) = 0 from
            map_zero (polynomialPositionLinearMap (n := m)), cliffordFischerInner_zero_right,
          functionalDirac_apply, polynomialRightDirac_eq_zero_of_mem_zero hp, map_zero, neg_zero]
    | succ d => rw [functionalDirac_monogenicPartCorrection_apply G hp]
  · rintro ⟨H, hH⟩ d f hf
    rw [hH d f ((mem_homogeneousRightMonogenicSubmodule f).mp hf).1]
    exact functionalDirac_apply_eq_zero H d ((mem_homogeneousRightMonogenicSubmodule f).mp hf).2

/-! ## The right Fischer decomposition under a functional -/

/-- **`f = ∑ₖ fₖ(u) uᵏ` with `fₖ ∂ᵤ = 0`, and `G[f] = ∑ₖ G[fₖ(u) uᵏ]`.** -/
theorem rightFischer_apply (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    {d : ℕ} {p : CliffordPolynomial m} (hp : p ∈ homogeneousCliffordSubmodule m d) :
    ∃ f : ℕ → CliffordPolynomial m, (∀ k, f k ∈ homogeneousRightMonogenicSubmodule m (d - k)) ∧
      p = ∑ k ∈ range (d + 1), polynomialRightPositionPowerLinearMap k (f k) ∧
      G p = ∑ k ∈ range (d + 1), G (polynomialRightPositionPowerLinearMap k (f k)) := by
  have hp' : p ∈ ⨆ s, rightPositionMonogenicPiece m d s := by
    rw [iSup_rightPositionMonogenicPiece hm d]
    exact hp
  obtain ⟨f, hf, rfl⟩ : ∃ f : ℕ → CliffordPolynomial m,
      (∀ k, f k ∈ homogeneousRightMonogenicSubmodule m (d - k)) ∧
        p = ∑ k ∈ range (d + 1), polynomialRightPositionPowerLinearMap k (f k) := by
    refine Submodule.iSup_induction _ (motive := fun p => ∃ f : ℕ → CliffordPolynomial m,
        (∀ k, f k ∈ homogeneousRightMonogenicSubmodule m (d - k)) ∧
          p = ∑ k ∈ range (d + 1), polynomialRightPositionPowerLinearMap k (f k)) hp' ?_ ?_ ?_
    · intro s q hq
      obtain ⟨M, hM, rfl⟩ := Submodule.mem_map.mp hq
      classical
      refine ⟨Pi.single (s : ℕ) M, fun k => ?_, ?_⟩
      · by_cases hk : k = s
        · subst hk; simpa using hM
        · rw [Pi.single_eq_of_ne hk]; exact Submodule.zero_mem _
      · rw [Finset.sum_eq_single (s : ℕ) (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero])
          (fun h => absurd (Finset.mem_range.mpr s.2) h), Pi.single_eq_same]
    · exact ⟨0, fun _ => Submodule.zero_mem _, by simp⟩
    · rintro _ _ ⟨f₁, hf₁, rfl⟩ ⟨f₂, hf₂, rfl⟩
      exact ⟨f₁ + f₂, fun k => Submodule.add_mem _ (hf₁ k) (hf₂ k), by
        simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]⟩
  exact ⟨f, hf, rfl, map_sum G _ _⟩

/-! ## The Fourier–Borel transform of the monogenic part -/

/-- **`F[M(G)](x) = M(G)_u[⟨x, u⟩ᵈ/d!] = M(G)_u[E_d(x, u)] = G_u[E_d(x, u)]`**: for `M(G) = G − ∂ᵤG₁`
vanishing on every `f(u)u`, with `u ↦ E_d(x, u)` the right monogenic polynomial `Q̄_x` of the
Fischer exponential. -/
theorem fourierBorel_monogenicPart (hm : 0 < m)
    (G G₁ : ℕ → CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m)
    (h₁ : ∀ d, ∀ f ∈ homogeneousCliffordSubmodule m d,
      G (d + 1) (polynomialRightPosition f) -
        functionalDirac G₁ (d + 1) (polynomialRightPosition f) = 0)
    (d : ℕ) (x : Fin m → ℝ) :
    cliffordPolynomialRealize m (fourierBorelPolynomial (G d - functionalDirac G₁ d) d) x =
        (G d - functionalDirac G₁ d) (cliffordInnerPowerKernel m d x) ∧
      (G d - functionalDirac G₁ d) (cliffordInnerPowerKernel m d x) =
        (G d - functionalDirac G₁ d) (polynomialCliffordConj (fischerExpKernel m d x)) ∧
      (G d - functionalDirac G₁ d) (polynomialCliffordConj (fischerExpKernel m d x)) =
        G d (polynomialCliffordConj (fischerExpKernel m d x)) := by
  refine ⟨cliffordPolynomialRealize_fourierBorelPolynomial _ d x, ?_, ?_⟩
  · obtain ⟨g, hg, hK, h0⟩ := (fischerExpKernel_spec hm d x).2
    rw [← polynomialConj_cliffordInnerPowerKernel, hK, map_add, map_add,
      polynomialCliffordConj_polynomialPosition, add_eq_left, map_neg, neg_eq_zero]
    cases d with
    | zero =>
        rw [h0 rfl, map_zero, show polynomialRightPosition (0 : CliffordPolynomial m) = 0 from
          map_zero (polynomialRightPositionLinearMap (n := m)), map_zero]
    | succ d =>
        have h := h₁ d _ (polynomialCliffordConj_mem_homogeneous hg)
        rwa [LinearMap.sub_apply]
  · rw [LinearMap.sub_apply, functionalDirac_apply_eq_zero, sub_zero]
    exact ((mem_homogeneousRightMonogenicSubmodule _).mp
      (polynomialCliffordConj_mem_homogeneousRightMonogenic (fischerExpKernel_mem hm d x))).2

/-- **`∂ₓ G_u[E(x, u)] = 0`**: for every functional `G`, `x ↦ G_u[E_d(x, u)]` is a left monogenic
polynomial of degree `d` (the monogenic Fischer component of `F_d(G)`). -/
theorem exists_monogenic_apply_fischerExp (hm : 0 < m)
    (G : CliffordPolynomial m →ₗ[EuclideanCliffordAlgebra m] EuclideanCliffordAlgebra m) (d : ℕ) :
    ∃ P ∈ homogeneousMonogenicSubmodule m d,
      ∀ x, G (polynomialCliffordConj (fischerExpKernel m d x)) = cliffordPolynomialRealize m P x := by
  obtain ⟨hg, hmono, -⟩ := monogenicSplit_spec hm (fourierBorelPolynomial_mem G d)
  set N := fourierBorelPolynomial G d - polynomialPosition (monogenicSplit m d
    (fourierBorelPolynomial G d)) with hNdef
  have hNmem : N ∈ homogeneousCliffordSubmodule m d := by
    refine Submodule.sub_mem _ (fourierBorelPolynomial_mem G d) ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [(monogenicSplit_spec hm (fourierBorelPolynomial_mem G 0)).2.2 rfl,
        show polynomialPosition (0 : CliffordPolynomial m) = 0 from
          map_zero (polynomialPositionLinearMap (n := m))]
      exact Submodule.zero_mem _
    · have h := polynomialPosition_mem_homogeneous hg
      rwa [Nat.sub_add_cancel hd] at h
  refine ⟨N, (mem_homogeneousMonogenicSubmodule _).mpr ⟨hNmem, hmono⟩, fun x => ?_⟩
  have hQ := (mem_homogeneousMonogenicSubmodule _).mp (fischerExpKernel_mem hm d x)
  rw [apply_eq_cliffordFischerInner_fourierBorelPolynomial G
      (polynomialCliffordConj_mem_homogeneous hQ.1), polynomialCliffordConj_polynomialCliffordConj,
    ← cliffordFischerInner_cliffordInnerPowerKernel hNmem x,
    cliffordFischerInner_cliffordInnerPowerKernel_eq_fischerExpKernel hm hmono, hNdef,
    cliffordFischerInner_sub_right, cliffordFischerInner_monogenic_polynomialPosition_eq_zero hQ.2,
    sub_zero]

end CliffordAnalysis
