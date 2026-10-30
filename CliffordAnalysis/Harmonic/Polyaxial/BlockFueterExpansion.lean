/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Logic.Equiv.Fin.Rotate
public import CliffordAnalysis.Harmonic.Polyaxial.SeparatelyMonogenicCauchy

/-!
# Homogeneous monogenic polynomials in the Fueter basis of a block

[DSS92, II.3.3, Theorem 3.3.1, p. 245]: in a block `ℝ^{m_j}` with the hypercomplex variables
`z_j^{(p)} = x_j^{(p)} − e_j^{(p)} e_j^{(1)} x_j^{(1)}`, `p = 2, …, m_j`, and the Fueter polynomials
`V_j^{(l)}(x_j) = (1/r!) ∑_{π(l)} z_j^{(l₁)} ⋯ z_j^{(l_r)}`, every inner (separately) spherical
monogenic `P_{(k)}` decomposes as `P_{(k)}(x) = ∑ V_{(l)}(x) a_{(l)}` with `a_{(l)}` the derivatives
`∂_{x^{(l₁)}} ⋯ ∂_{x^{(l_k)}} P_{(k)}`. This file proves the decomposition for one block
`ℝ^{a+1}`, with values in a finite-dimensional real normed space `W` on which `Cl_{0,a+1}` acts
through `ρ`, as in `Harmonic/Polyaxial/SeparatelyMonogenicCauchy.lean`; the coordinate `x_0` plays the
source's `x^{(1)}`. Two blocks are `Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean`.

* `IsDiagPoly k P` — `P` is the diagonal `x ↦ N(x, …, x)` of a continuous `k`-linear map, a
  homogeneous polynomial of degree `k`. Its directional derivatives are homogeneous of degree
  `k − 1` (`IsDiagPoly.fderiv_apply`), `D P(x) x = k P(x)` (`IsDiagPoly.fderiv_self`), the `k`-th
  derivative is symmetric and constant (`IsDiagPoly.iteratedFDeriv_comp_perm`,
  `IsDiagPoly.iteratedFDeriv_eq`), `D^{k+1} P(x)(v, w) = D^k (D_v P)(x)(w)`
  (`IsDiagPoly.iteratedFDeriv_cons`), and **polarization**
  `D^k P(x)(v₁, …, v_k) = ∑_{S ⊆ {1,…,k}} (−1)^{k−|S|} P(∑_{i∈S} vᵢ)`
  (`IsDiagPoly.iteratedFDeriv_eq_sum_powerset`), from that of any multilinear map,
  `∑_σ N(v ∘ σ) = ∑_S (−1)^{k−|S|} N(∑_{i∈S} vᵢ, …)` (`MultilinearMap.sum_perm_eq_sum_powerset`).
* `actDirac_fderiv_eq_zero` — the derivatives `D_v f` of a smooth `f` with `∂_x f = 0` satisfy
  `∂_x D_v f = 0`.
* `blockFueterVariable p x = x_p + x_0 e_0 e_p`, the source's `z^{(p)}`
  (`blockFueterVariable_eq_sub`: `= x_p − e_p e_0 x_0`); `blockFueterWord l x = z_{l₁} ⋯ z_{l_k}`;
  `blockFueterPolynomial l x = (1/k!) ∑_σ z_{l_{σ1}} ⋯ z_{l_{σk}}`, the source's `V^{(l)}`; and
  `blockTaylorCoeff l P = D^k P(0)(e_{l₁}, …, e_{l_k}) = ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`.
* `IsDiagPoly.natCast_smul_eq_sum_blockFueterVariable` — Euler's identity in the Fueter variables:
  `k P(x) = ∑_{p=1}^{a} z_p(x) ∂_{x_p} P(x)` for `P` homogeneous of degree `k` with `∂_x P = 0`.
* `IsDiagPoly.factorial_smul_eq_sum_blockFueterWord` —
  `k! P(x) = ∑_{l ∈ {1,…,a}^k} z_{l₁}(x) ⋯ z_{l_k}(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`.
* `IsDiagPoly.eq_sum_blockFueterPolynomial` — **Theorem 3.3.1 (ii), the expansion**:
  `P(x) = (1/k!) ∑_{l ∈ {1,…,a}^k} V_l(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`.

## Deviations from the source

One block here; two blocks in `Polyaxial/SeparatelyMonogenicTaylorCoefficients.lean`, `n` blocks not
treated. The source sums over the combinations `(l)` of `{2, …, m_j}` with repetition; here the sum
runs over all words `l ∈ {1, …, a}^k` with weight `1/k!`, as in [BDS82, 11.3] and
`FunctionTheory/CauchyKernelFueterExpansion.lean`; the `k!/α!` words with a given multiset of
letters carry the same `V_l` and the same derivative. Theorem 3.3.1 (i), that `V_l` is itself
monogenic, and the uniqueness in (ii) (the linear independence of the `V_l` over the combinations)
are not formalized; the expansion is proved directly, by induction on `k` from Euler's identity, not
through Theorem 1.5.3 of the source. "Polynomial" is read as `IsDiagPoly`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

section Diagonal

variable {m k : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- `P` is a homogeneous polynomial of degree `k` on `ℝᵐ`: the diagonal `x ↦ N(x, …, x)` of a
continuous `k`-linear map `N`. -/
def IsDiagPoly (k : ℕ) (P : EuclideanPoint m → W) : Prop :=
  ∃ N : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint m) W, ∀ x, P x = N fun _ => x

/-- A homogeneous polynomial as a function: `P = fun x => N(x, …, x)`. -/
theorem IsDiagPoly.eq {P : EuclideanPoint m → W} (h : IsDiagPoly k P) :
    ∃ N : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint m) W,
      P = fun x => N fun _ => x :=
  let ⟨N, hN⟩ := h; ⟨N, funext hN⟩

/-- Homogeneous polynomials are smooth (indeed analytic). -/
theorem IsDiagPoly.contDiff {P : EuclideanPoint m → W} (h : IsDiagPoly k P) {n : WithTop ℕ∞} :
    ContDiff ℝ n P := by
  obtain ⟨N, rfl⟩ := h.eq
  exact N.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

/-- Homogeneous polynomials of degree `k` are closed under addition. -/
theorem IsDiagPoly.add {P Q : EuclideanPoint m → W} (hP : IsDiagPoly k P) (hQ : IsDiagPoly k Q) :
    IsDiagPoly k (fun x => P x + Q x) :=
  let ⟨N, hN⟩ := hP; let ⟨M, hM⟩ := hQ; ⟨N + M, fun x => by simp [hN, hM]⟩

/-- Homogeneous polynomials of degree `k` are closed under real scalar multiplication. -/
theorem IsDiagPoly.smul {P : EuclideanPoint m → W} (hP : IsDiagPoly k P) (c : ℝ) :
    IsDiagPoly k (fun x => c • P x) :=
  let ⟨N, hN⟩ := hP; ⟨c • N, fun x => by simp [hN]⟩

/-- The zero function is homogeneous of every degree. -/
theorem IsDiagPoly.zero : IsDiagPoly k (fun _ : EuclideanPoint m => (0 : W)) :=
  ⟨0, fun _ => rfl⟩

/-- Homogeneous polynomials of degree `k` are closed under finite sums. -/
theorem IsDiagPoly.sum {ι : Type*} (s : Finset ι) {P : ι → EuclideanPoint m → W}
    (hP : ∀ i ∈ s, IsDiagPoly k (P i)) : IsDiagPoly k (fun x => ∑ i ∈ s, P i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsDiagPoly.zero (k := k) (m := m) (W := W))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hP i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hP j (Finset.mem_insert_of_mem hj))

/-- The derivative of a multilinear diagonal: `D P(y) v = ∑ᵢ N(y, …, v, …, y)`. -/
theorem fderiv_diag_apply (N : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint m) W)
    (y v : EuclideanPoint m) :
    fderiv ℝ (fun x => N fun _ => x) y v = ∑ i, N (Function.update (fun _ => y) i v) := by
  have h : HasFDerivAt (fun x => N fun _ => x)
      ((N.linearDeriv fun _ => y).comp
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ (EuclideanPoint m))) y :=
    (N.hasStrictFDerivAt fun _ => y).hasFDerivAt.comp y
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ (EuclideanPoint m)).hasFDerivAt
  rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- **Euler's identity**: `D P(x) x = k P(x)` for `P` homogeneous of degree `k`. -/
theorem IsDiagPoly.fderiv_self {P : EuclideanPoint m → W} (h : IsDiagPoly k P)
    (x : EuclideanPoint m) : fderiv ℝ P x x = (k : ℝ) • P x := by
  obtain ⟨N, rfl⟩ := h.eq
  rw [fderiv_diag_apply]
  simp [← Nat.cast_smul_eq_nsmul ℝ]

/-- The directional derivative of a homogeneous polynomial of degree `k + 1` is homogeneous of
degree `k`. -/
theorem IsDiagPoly.fderiv_apply {P : EuclideanPoint m → W} (h : IsDiagPoly (k + 1) P)
    (v : EuclideanPoint m) : IsDiagPoly k (fun y => fderiv ℝ P y v) := by
  obtain ⟨N, rfl⟩ := h.eq
  refine ⟨∑ i, (N.domDomCongr (Equiv.swap 0 i)).curryLeft v, fun y => ?_⟩
  show fderiv ℝ _ y v = _
  rw [fderiv_diag_apply, sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMultilinearMap.curryLeft_apply, ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext j
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
  · by_cases hi : i = 0
    · subst hi; simp
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi
      simp [Function.update_of_ne (Fin.succ_ne_zero i).symm]
  · by_cases hi : i = j.succ
    · subst hi; simp
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero j) (Ne.symm hi), Fin.cons_succ,
        Function.update_of_ne (Ne.symm hi)]

/-- The `k`-th derivative of a homogeneous polynomial of degree `k` is symmetric. -/
theorem IsDiagPoly.iteratedFDeriv_comp_perm {P : EuclideanPoint m → W} (h : IsDiagPoly k P)
    (x : EuclideanPoint m) (v : Fin k → EuclideanPoint m) (σ : Equiv.Perm (Fin k)) :
    iteratedFDeriv ℝ k P x (v ∘ σ) = iteratedFDeriv ℝ k P x v := by
  obtain ⟨N, rfl⟩ := h.eq
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal,
    ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl

/-- The `k`-th derivative of a homogeneous polynomial of degree `k` does not depend on the
point. -/
theorem IsDiagPoly.iteratedFDeriv_eq {P : EuclideanPoint m → W} (h : IsDiagPoly k P)
    (x y : EuclideanPoint m) : iteratedFDeriv ℝ k P x = iteratedFDeriv ℝ k P y := by
  obtain ⟨N, rfl⟩ := h.eq
  ext v
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal,
    ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]

/-- Differentiating first along `v`: for `P` homogeneous of degree `k + 1`,
`D^{k+1} P(x)(v, w₁, …, w_k) = D^k (D_v P)(x)(w₁, …, w_k)`. -/
theorem IsDiagPoly.iteratedFDeriv_cons {P : EuclideanPoint m → W} (h : IsDiagPoly (k + 1) P)
    (x v : EuclideanPoint m) (w : Fin k → EuclideanPoint m) :
    iteratedFDeriv ℝ (k + 1) P x (Fin.cons v w) =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ P y v) x w := by
  have hs : (Fin.snoc w v : Fin (k + 1) → EuclideanPoint m) =
      (Fin.cons v w : Fin (k + 1) → EuclideanPoint m) ∘ finRotate (k + 1) :=
    Fin.snoc_eq_cons_rotate w v
  rw [← h.iteratedFDeriv_comp_perm x _ (finRotate (k + 1)), ← hs,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
  have hc : ContDiff ℝ ⊤ (fun y => fderiv ℝ P y) :=
    h.contDiff.fderiv_right (m := ⊤) le_top
  have := (ContinuousLinearMap.apply ℝ W v).iteratedFDeriv_comp_left hc.contDiffAt
    (x := x) (i := k) le_top
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at this
  rw [this]
  rfl

/-- Inclusion–exclusion over the supersets of the range of `r : Fin k → Fin k`: the alternating sum
`∑_{S ⊇ r(Fin k)} (−1)^{k − |S|}` is `1` when `r` is onto and `0` otherwise (mathlib's
`Finset.sum_powerset_neg_one_pow_card` read through `S ↦ Sᶜ`). -/
theorem sum_finset_neg_one_pow_of_forall_mem (r : Fin k → Fin k) :
    (∑ S : Finset (Fin k), if (∀ j, r j ∈ S) then (-1 : ℝ) ^ (k - S.card) else 0) =
      if Function.Surjective r then 1 else 0 := by
  classical
  have hterm : ∀ S : Finset (Fin k),
      (if (∀ j, r j ∈ Sᶜ) then (-1 : ℝ) ^ (k - Sᶜ.card) else 0) =
        if S ⊆ (Finset.univ.image r)ᶜ then (-1 : ℝ) ^ S.card else 0 := by
    intro S
    rw [Finset.card_compl, Fintype.card_fin, Nat.sub_sub_self (by simpa using S.card_le_univ)]
    refine if_congr ⟨fun h i hi => ?_, fun h j => ?_⟩ rfl rfl
    · simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      exact fun j hj => Finset.mem_compl.1 (h j) (hj ▸ hi)
    · simp only [Finset.mem_compl]
      exact fun hS => by simpa using h hS
  rw [← Equiv.sum_comp (Equiv.mk compl compl compl_compl compl_compl)]
  simp only [Equiv.coe_fn_mk, hterm]
  rw [← Finset.sum_filter,
    show Finset.univ.filter (fun S : Finset (Fin k) => S ⊆ (Finset.univ.image r)ᶜ) =
      (Finset.univ.image r)ᶜ.powerset by ext S; simp]
  have hcast := congrArg (fun z : ℤ => (z : ℝ))
    (Finset.sum_powerset_neg_one_pow_card (x := (Finset.univ.image r)ᶜ))
  push_cast at hcast
  rw [hcast]
  refine if_congr ?_ rfl rfl
  rw [Finset.compl_eq_empty_iff]
  exact ⟨fun h y => by simpa using Finset.ext_iff.1 h y, Finset.image_univ_of_surjective⟩

/-- **Polarization for multilinear maps**: `∑_σ N(v ∘ σ) = ∑_S (−1)^{k−|S|} N(∑_{i∈S} vᵢ, …)`. -/
theorem MultilinearMap.sum_perm_eq_sum_powerset {M V : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup V] [Module ℝ V]
    (N : MultilinearMap ℝ (fun _ : Fin k => M) V)
    (v : Fin k → M) :
    ∑ σ : Equiv.Perm (Fin k), N (fun i => v (σ i)) =
      ∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • N (fun _ => ∑ i ∈ S, v i) := by
  classical
  have h1 : ∀ S : Finset (Fin k), (N fun _ => ∑ i ∈ S, v i) =
      ∑ r : Fin k → Fin k, if (∀ j, r j ∈ S) then N (fun j => v (r j)) else 0 := by
    intro S
    rw [N.map_sum_finset (fun _ i => v i) (fun _ => S), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext r
    simp [Fintype.mem_piFinset]
  simp_rw [h1, Finset.smul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ r : Fin k → Fin k, (∑ S : Finset (Fin k),
      ((-1 : ℝ) ^ (k - S.card)) • (if (∀ j, r j ∈ S) then N (fun j => v (r j)) else 0)) =
      if Function.Surjective r then N (fun j => v (r j)) else 0 := by
    intro r
    have := sum_finset_neg_one_pow_of_forall_mem r
    calc _ = (∑ S : Finset (Fin k), if (∀ j, r j ∈ S) then (-1 : ℝ) ^ (k - S.card) else 0) •
          N (fun j => v (r j)) := by
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun S _ => ?_
          split_ifs <;> simp
      _ = _ := by rw [this]; split_ifs <;> simp
  simp_rw [h2]
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun r hr => Equiv.ofBijective r
      ⟨Finite.injective_iff_surjective.2 (by simpa using hr), by simpa using hr⟩)
    (fun _ _ => Finset.mem_univ _) (fun r _ r' _ h => ?_) (fun σ _ => ⟨σ, by simpa using
      σ.surjective, Equiv.ext fun _ => rfl⟩) (fun _ _ => rfl)
  funext j
  exact congrArg (fun e : Equiv.Perm (Fin k) => e j) h

/-- **Polarization**: the `k`-th derivative of a homogeneous polynomial `P` of degree `k` is an
alternating sum of values of `P`:
`D^k P(x)(v₁, …, v_k) = ∑_{S ⊆ {1,…,k}} (−1)^{k − |S|} P(∑_{i ∈ S} vᵢ)`. -/
theorem IsDiagPoly.iteratedFDeriv_eq_sum_powerset {P : EuclideanPoint m → W}
    (h : IsDiagPoly k P) (x : EuclideanPoint m) (v : Fin k → EuclideanPoint m) :
    iteratedFDeriv ℝ k P x v =
      ∑ S : Finset (Fin k), ((-1 : ℝ) ^ (k - S.card)) • P (∑ i ∈ S, v i) := by
  obtain ⟨N, rfl⟩ := h.eq
  rw [ContinuousMultilinearMap.iteratedFDeriv_comp_diagonal]
  exact MultilinearMap.sum_perm_eq_sum_powerset N.toMultilinearMap v

end Diagonal

section Monogenic

variable {m : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- For `f` differentiable at `y`, the partial derivative `∂ᵢ f(y)` is `D f(y) eᵢ`. -/
theorem coordPartial_eq_fderiv {f : EuclideanPoint m → W} {y : EuclideanPoint m}
    (hf : DifferentiableAt ℝ f y) (i : Fin m) :
    coordPartial i f y = fderiv ℝ f y (standardBasisVector i) := by
  have hf' : HasFDerivAt f (fderiv ℝ f y) (Function.update y i (y i)) := by
    rw [Function.update_eq_self]; exact hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (y i) (hasDerivAt_update y i (y i))).deriv

/-- The block Dirac operator through the derivative: `∂_x f(y) = ∑ᵢ ρ(eᵢ) D f(y) eᵢ`. -/
theorem actDirac_eq_sum_fderiv (ρ : EuclideanCliffordAlgebra m →ₐ[ℝ] Module.End ℝ W)
    {f : EuclideanPoint m → W} {y : EuclideanPoint m} (hf : DifferentiableAt ℝ f y) :
    actDirac ρ f y = ∑ i, ρ (CliffordAlgebra.ι (euclideanQuadraticForm m)
      (standardBasisVector i)) (fderiv ℝ f y (standardBasisVector i)) := by
  simp only [actDirac, coordPartial_eq_fderiv hf]

/-- `D (D_w f)(y) u = D² f(y) u w` for smooth `f`. -/
theorem fderiv_fderiv_apply_of_contDiff {f : EuclideanPoint m → W} (hf : ContDiff ℝ ⊤ f)
    (y u w : EuclideanPoint m) :
    fderiv ℝ (fun z => fderiv ℝ f z w) y u = fderiv ℝ (fderiv ℝ f) y u w := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ⊤) le_top).differentiable (by simp)
  rw [fderiv_clm_apply (hd y) (differentiableAt_const w)]
  simp

variable [FiniteDimensional ℝ W]

/-- **Derivatives of monogenic functions are monogenic**: if `∂_x f = 0` everywhere, `f` smooth,
then `∂_x (D_v f) = 0`, the partial derivatives commuting. -/
theorem actDirac_fderiv_eq_zero (ρ : EuclideanCliffordAlgebra m →ₐ[ℝ] Module.End ℝ W)
    {f : EuclideanPoint m → W} (hf : ContDiff ℝ ⊤ f) (h0 : ∀ y, actDirac ρ f y = 0)
    (v y : EuclideanPoint m) : actDirac ρ (fun z => fderiv ℝ f z v) y = 0 := by
  have hd : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := ⊤) le_top).differentiable (by simp)
  have hdi : ∀ w, Differentiable ℝ (fun z => fderiv ℝ f z w) := fun w z =>
    (hd z).clm_apply (differentiableAt_const w)
  have hsymm := (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)
  rw [actDirac_eq_sum_fderiv ρ (hdi v y)]
  simp_rw [fderiv_fderiv_apply_of_contDiff hf, hsymm.eq _ v,
    ← fderiv_fderiv_apply_of_contDiff hf y v]
  have hG : HasFDerivAt (fun z => ∑ i, LinearMap.toContinuousLinearMap
      (ρ (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i)))
      (fderiv ℝ f z (standardBasisVector i)))
      (∑ i, (LinearMap.toContinuousLinearMap
      (ρ (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i)))).comp
        (fderiv ℝ (fun z => fderiv ℝ f z (standardBasisVector i)) y)) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (ContinuousLinearMap.hasFDerivAt _).comp y (hdi _ y).hasFDerivAt
  have hG0 : (fun z => ∑ i, LinearMap.toContinuousLinearMap
      (ρ (CliffordAlgebra.ι (euclideanQuadraticForm m) (standardBasisVector i)))
      (fderiv ℝ f z (standardBasisVector i))) = fun _ => 0 := funext fun z => by
    rw [← h0 z, actDirac_eq_sum_fderiv ρ (hf.differentiable (by simp) z)]
    rfl
  rw [hG0] at hG
  simpa using congrArg (fun L => L v) (hG.unique (hasFDerivAt_const 0 y))

end Monogenic

section Block

variable {a : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The hypercomplex (Fueter) variables** of a block `ℝ^{a+1}` [DSS92, II.3.3, p. 245]:
`z_p(x) = x_p + x_0 e_0 e_p`, `p = 1, …, a`, the coordinate `x_0` playing the source's `x^{(1)}`;
it is the source's `x_p − e_p e_0 x_0` (`blockFueterVariable_eq_sub`). -/
def blockFueterVariable (p : Fin a) (x : EuclideanPoint (a + 1)) :
    EuclideanCliffordAlgebra (a + 1) :=
  algebraMap ℝ _ (x p.succ) +
    x 0 • (CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector 0) *
      CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector p.succ))

/-- The source's form of the Fueter variable: `z_p(x) = x_p − e_p e_0 x_0`, `e_0`, `e_p`
anticommuting. -/
theorem blockFueterVariable_eq_sub (p : Fin a) (x : EuclideanPoint (a + 1)) :
    blockFueterVariable p x = algebraMap ℝ _ (x p.succ) -
      x 0 • (CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector p.succ) *
        CliffordAlgebra.ι (euclideanQuadraticForm (a + 1)) (standardBasisVector 0)) := by
  have h := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm (a + 1))
    (standardBasisVector 0) (standardBasisVector p.succ)
  have hpol : QuadraticMap.polar (euclideanQuadraticForm (a + 1)) (standardBasisVector 0)
      (standardBasisVector p.succ) = 0 := by
    have hp : (0 : Fin (a + 1)) ≠ p.succ := (Fin.succ_ne_zero p).symm
    simp [hp, QuadraticMap.polar, euclideanQuadraticForm, QuadraticMap.weightedSumSquares_apply,
      standardBasisVector, Pi.single_apply, Fin.sum_univ_succ, Fin.succ_ne_zero]
  rw [hpol, map_zero, add_eq_zero_iff_eq_neg] at h
  rw [blockFueterVariable, h, smul_neg, sub_eq_add_neg]

/-- The ordered product `Z_l(x) = z_{l₁}(x) ⋯ z_{l_k}(x)` of Fueter variables along a word
`l ∈ {1, …, a}^k`. -/
def blockFueterWord {k : ℕ} (l : Fin k → Fin a) (x : EuclideanPoint (a + 1)) :
    EuclideanCliffordAlgebra (a + 1) :=
  (List.ofFn fun i => blockFueterVariable (l i) x).prod

/-- The empty product is `1`. -/
@[simp]
theorem blockFueterWord_zero (l : Fin 0 → Fin a) (x : EuclideanPoint (a + 1)) :
    blockFueterWord l x = 1 := by
  simp [blockFueterWord]

/-- `Z_{(p, l)}(x) = z_p(x) Z_l(x)`. -/
theorem blockFueterWord_cons {k : ℕ} (p : Fin a) (l : Fin k → Fin a) (x : EuclideanPoint (a + 1)) :
    blockFueterWord (Fin.cons p l : Fin (k + 1) → Fin a) x =
      blockFueterVariable p x * blockFueterWord l x := by
  simp [blockFueterWord, List.ofFn_succ]

/-- **The Fueter polynomials** of a block [DSS92, II.3.3, p. 245]:
`V_l(x) = (1/k!) ∑_{σ} z_{l_{σ(1)}}(x) ⋯ z_{l_{σ(k)}}(x)`, the mean of the ordered products over
all permutations of the word `l`. -/
def blockFueterPolynomial {k : ℕ} (l : Fin k → Fin a) (x : EuclideanPoint (a + 1)) :
    EuclideanCliffordAlgebra (a + 1) :=
  ((k.factorial : ℝ))⁻¹ • ∑ σ : Equiv.Perm (Fin k), blockFueterWord (l ∘ σ) x

/-- The coefficient `∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0) = D^k P(0)(e_{l₁}, …, e_{l_k})` along a word
`l ∈ {1, …, a}^k`. -/
def blockTaylorCoeff {k : ℕ} (l : Fin k → Fin a) (P : EuclideanPoint (a + 1) → W) : W :=
  iteratedFDeriv ℝ k P 0 fun i => standardBasisVector (l i).succ

/-- `∂_{x_p} ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)` is the coefficient of `∂_{x_p} P` along `l`. -/
theorem IsDiagPoly.blockTaylorCoeff_cons {k : ℕ} {P : EuclideanPoint (a + 1) → W}
    (h : IsDiagPoly (k + 1) P) (p : Fin a) (l : Fin k → Fin a) :
    blockTaylorCoeff (Fin.cons p l : Fin (k + 1) → Fin a) P =
      blockTaylorCoeff l (fun y => fderiv ℝ P y (standardBasisVector p.succ)) := by
  rw [blockTaylorCoeff, blockTaylorCoeff, ← h.iteratedFDeriv_cons]
  exact congrArg _ (funext fun i => Fin.cases rfl (fun j => rfl) i)

/-- The coefficients of a homogeneous polynomial are symmetric in the word. -/
theorem IsDiagPoly.blockTaylorCoeff_comp_perm {k : ℕ} {P : EuclideanPoint (a + 1) → W}
    (h : IsDiagPoly k P) (l : Fin k → Fin a) (σ : Equiv.Perm (Fin k)) :
    blockTaylorCoeff (l ∘ σ) P = blockTaylorCoeff l P :=
  h.iteratedFDeriv_comp_perm 0 (fun i => standardBasisVector (l i).succ) σ

/-- **Euler's identity through the Fueter variables**: for `P` homogeneous of degree `k` and
monogenic, `k P(x) = ∑_{p=1}^{a} z_p(x) ∂_{x_p} P(x)`; the derivative in `x_0` is eliminated
through `∂_x P = 0`. -/
theorem IsDiagPoly.natCast_smul_eq_sum_blockFueterVariable {k : ℕ}
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {P : EuclideanPoint (a + 1) → W}
    (h : IsDiagPoly k P) (h0 : ∀ y, actDirac ρ P y = 0) (x : EuclideanPoint (a + 1)) :
    (k : ℝ) • P x = ∑ p : Fin a, ρ (blockFueterVariable p x)
      (fderiv ℝ P x (standardBasisVector p.succ)) := by
  have hd : DifferentiableAt ℝ P x := (h.contDiff (n := ⊤)).differentiable (by simp) x
  have hx : x = ∑ j, x j • standardBasisVector j := by
    funext i
    simp [standardBasisVector, Pi.single_apply]
  have hE : (k : ℝ) • P x = ∑ j, x j • fderiv ℝ P x (standardBasisVector j) := by
    rw [← h.fderiv_self x]
    calc fderiv ℝ P x x = fderiv ℝ P x (∑ j, x j • standardBasisVector j) := congrArg _ hx
      _ = _ := by simp [map_sum, map_smul]
  have hD := h0 x
  rw [actDirac_eq_sum_fderiv ρ hd, Fin.sum_univ_succ] at hD
  -- `∂₀ P = ∑ₚ e₀ eₚ ∂ₚ P`
  have hsq : ∀ w : W, ρ (CliffordAlgebra.ι (euclideanQuadraticForm (a + 1))
      (standardBasisVector 0)) (ρ (CliffordAlgebra.ι (euclideanQuadraticForm (a + 1))
      (standardBasisVector 0)) w) = -w := by
    intro w
    rw [← Module.End.mul_apply, ← map_mul, CliffordAlgebra.ι_sq_scalar,
      euclideanQuadraticForm_standardBasisVector, AlgHom.commutes]
    simp
  have h0' := congrArg (ρ (CliffordAlgebra.ι (euclideanQuadraticForm (a + 1))
      (standardBasisVector 0))) hD
  rw [map_add, hsq, map_sum, map_zero, neg_add_eq_zero] at h0'
  rw [hE, Fin.sum_univ_succ, h0']
  simp only [blockFueterVariable, map_add, AlgHom.commutes, map_smul, LinearMap.add_apply,
    Module.algebraMap_end_apply, LinearMap.smul_apply, map_mul, Module.End.mul_apply,
    Finset.sum_add_distrib, Finset.smul_sum]
  rw [add_comm]

variable [FiniteDimensional ℝ W]

/-- **The Taylor expansion of a homogeneous monogenic polynomial along ordered Fueter products**:
for `P` homogeneous of degree `k` with `∂_x P = 0`,
`k! P(x) = ∑_{l ∈ {1,…,a}^k} z_{l₁}(x) ⋯ z_{l_k}(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`, by induction on
`k` from Euler's identity `k P = ∑ₚ zₚ ∂ₚ P`, the derivatives `∂ₚ P` being homogeneous of degree
`k − 1` and monogenic. -/
theorem IsDiagPoly.factorial_smul_eq_sum_blockFueterWord
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {k : ℕ}
    {P : EuclideanPoint (a + 1) → W} (h : IsDiagPoly k P) (h0 : ∀ y, actDirac ρ P y = 0)
    (x : EuclideanPoint (a + 1)) :
    (k.factorial : ℝ) • P x =
      ∑ l : Fin k → Fin a, ρ (blockFueterWord l x) (blockTaylorCoeff l P) := by
  induction k generalizing P with
  | zero =>
    obtain ⟨N, rfl⟩ := h.eq
    simp only [Nat.factorial_zero, Nat.cast_one, one_smul, Finset.univ_unique,
      Finset.sum_singleton, blockFueterWord_zero, map_one, Module.End.one_apply, blockTaylorCoeff,
      iteratedFDeriv_zero_apply]
    exact congrArg N (Subsingleton.elim _ _)
  | succ k ih =>
    have hE := h.natCast_smul_eq_sum_blockFueterVariable ρ h0 x
    have hQ : ∀ p : Fin a, (k.factorial : ℝ) • fderiv ℝ P x (standardBasisVector p.succ) =
        ∑ l : Fin k → Fin a, ρ (blockFueterWord l x)
          (blockTaylorCoeff l (fun y => fderiv ℝ P y (standardBasisVector p.succ))) :=
      fun p => ih (h.fderiv_apply _) (actDirac_fderiv_eq_zero ρ h.contDiff h0 _)
    calc ((k + 1).factorial : ℝ) • P x = (k.factorial : ℝ) • (((k + 1 : ℕ) : ℝ) • P x) := by
          rw [smul_smul, Nat.factorial_succ]; push_cast; ring_nf
      _ = ∑ p : Fin a, ρ (blockFueterVariable p x)
            ((k.factorial : ℝ) • fderiv ℝ P x (standardBasisVector p.succ)) := by
          rw [hE, Finset.smul_sum]; simp only [map_smul]
      _ = ∑ p : Fin a, ∑ l : Fin k → Fin a, ρ (blockFueterVariable p x)
            (ρ (blockFueterWord l x)
              (blockTaylorCoeff l (fun y => fderiv ℝ P y (standardBasisVector p.succ)))) := by
          simp_rw [hQ, map_sum]
      _ = _ := by
          rw [← (Fin.consEquiv fun _ => Fin a).sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun l _ => ?_
          simp [Fin.consEquiv, blockFueterWord_cons, h.blockTaylorCoeff_cons,
            Module.End.mul_apply]

omit [FiniteDimensional ℝ W] in
/-- Against the symmetric coefficients of a homogeneous polynomial, the Fueter polynomials and the
ordered products give the same sum. -/
theorem IsDiagPoly.sum_blockFueterPolynomial_eq
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {k : ℕ}
    {P : EuclideanPoint (a + 1) → W} (h : IsDiagPoly k P) (x : EuclideanPoint (a + 1)) :
    ∑ l : Fin k → Fin a, ρ (blockFueterPolynomial l x) (blockTaylorCoeff l P) =
      ∑ l : Fin k → Fin a, ρ (blockFueterWord l x) (blockTaylorCoeff l P) := by
  have hσ : ∀ σ : Equiv.Perm (Fin k), ∑ l : Fin k → Fin a,
      ρ (blockFueterWord (l ∘ σ) x) (blockTaylorCoeff l P) =
      ∑ l : Fin k → Fin a, ρ (blockFueterWord l x) (blockTaylorCoeff l P) := by
    intro σ
    rw [Finset.sum_congr rfl fun l _ => by rw [← h.blockTaylorCoeff_comp_perm l σ]]
    exact Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun l => rfl
  simp only [blockFueterPolynomial, map_smul, map_sum, LinearMap.smul_apply, LinearMap.sum_apply]
  rw [← Finset.smul_sum, Finset.sum_comm]
  simp_rw [hσ]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-- **The homogeneous monogenic polynomials in the Fueter basis** [DSS92, II.3.3, Theorem 3.3.1
(ii), p. 245], for one block: a homogeneous monogenic polynomial `P` of degree `k` on `ℝ^{a+1}`
is `P(x) = (1/k!) ∑_{l ∈ {1,…,a}^k} V_l(x) ∂_{x_{l₁}} ⋯ ∂_{x_{l_k}} P(0)`. -/
theorem IsDiagPoly.eq_sum_blockFueterPolynomial
    (ρ : EuclideanCliffordAlgebra (a + 1) →ₐ[ℝ] Module.End ℝ W) {k : ℕ}
    {P : EuclideanPoint (a + 1) → W} (h : IsDiagPoly k P) (h0 : ∀ y, actDirac ρ P y = 0)
    (x : EuclideanPoint (a + 1)) :
    P x = ((k.factorial : ℝ))⁻¹ •
      ∑ l : Fin k → Fin a, ρ (blockFueterPolynomial l x) (blockTaylorCoeff l P) := by
  rw [h.sum_blockFueterPolynomial_eq, ← h.factorial_smul_eq_sum_blockFueterWord ρ h0, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

end Block

end CliffordAnalysis
