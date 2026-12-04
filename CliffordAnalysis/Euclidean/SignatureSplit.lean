/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Euclidean.SignatureCentre
public import CliffordAnalysis.Euclidean.SignatureEven
public import CliffordAnalysis.Algebra.CliffordLipschitz
public import ClassicalAnalysis.Algebra.FiniteSums

/-!
# `ℝ_{p,q} ≅ ℝ⁺_{p,q} × ℝ⁺_{p,q}` for `p − q ≡ 1 (mod 4)`

[DSS92, I.1.9.2 (2), p. 68]: for `n = p + q` odd with `e_N² = 1`, i.e. `p − q ≡ 1 (mod 4)`,
`ℝ_{p,q} = (1 + e_N)/2 ℝ_{p,q} ⊕ (1 − e_N)/2 ℝ_{p,q}`, the sum of two simple ideals.  The library
has `p = 0` (`euclideanSplitEquiv`); here every signature:

* `sigMonomial_univ_eq_sigPseudoscalar` — the top monomial `e_N` of the monomial basis is the
  pseudoscalar `sigPseudoscalar p q`; `sigPseudoscalar_mem_center` — it is central for `n` odd.
* `cliffordListProd_mem_evenOdd`, `sigPseudoscalar_mem_evenOdd_one` — `e_N` is odd for `n` odd.
* `finrank_even_sigQuadraticForm` — `dim ℝ⁺_{p,q} = 2^{n−1}`, `n ≥ 1`.
* `even_choose_add_of_mod_four_eq_one`, `sigPseudoscalar_mul_self_of_mod_four_eq_one` — for `n`
  odd and `p + 3q ≡ 1 (mod 4)` (`p − q ≡ 1`), `e_N² = 1`; `sigCentralIdempotents` — then
  `(1 ± e_N)/2` are central orthogonal idempotents summing to `1`.
* `sigSplitEquiv`, `sigSplitEquiv_apply` — **`ℝ⁺_{p,q} × ℝ⁺_{p,q} ≅ ℝ_{p,q}`**,
  `(a, b) ↦ (1 + e_N)/2 · a + (1 − e_N)/2 · b`; both factors are simple
  (`isSimpleRing_even_sigQuadraticForm_of_odd`).
* `odd_choose_two_iff`, `sigPseudoscalar_mul_self_eq_neg_one_iff` — in `ℝ_{n,0}`, `e_N² = −1` exactly
  for `n ≡ 2, 3 (mod 4)`; `sigPseudoscalar_not_mem_center` — for `n` even and `p > 0`, `e_N` is not
  central ([BHS13, (2.7), (2.8)]).

## Deviations from the source

The library's proof for `Cl_{0,n}`, with `e_N` the pseudoscalar of `ℝ_{p,q}` and the dimension
of `ℝ⁺_{p,q}` from `ℝ⁺_{p,q} ≅ ℝ_{p,q−1}` or `ℝ_{0,p−1}`.  The congruence is written
`p + 3q ≡ 1 (mod 4)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open CliffordAlgebra

namespace CliffordAnalysis

open ClassicalAnalysis

variable {p q : ℕ}

/-! ### The top monomial is the pseudoscalar -/

theorem sigVec_castAdd (i : Fin p) : sigVec p q (Fin.castAdd q i) = (Pi.single i 1, 0) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [sigVec_fst]
    by_cases h : k = i
    · subst h; simp
    · simp [h, Fin.castAdd_inj]
  · rw [sigVec_snd]
    have : Fin.natAdd p k ≠ Fin.castAdd q i := fun h =>
      absurd h (Fin.ne_of_gt (by simp [Fin.lt_def]; omega))
    simp [this]

theorem sigVec_natAdd (j : Fin q) : sigVec p q (Fin.natAdd p j) = (0, Pi.single j 1) := by
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · rw [sigVec_fst]
    have : Fin.castAdd q k ≠ Fin.natAdd p j := fun h =>
      absurd h (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
    simp [this]
  · rw [sigVec_snd]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Fin.natAdd_inj]

theorem sigMonomialList_univ : sigMonomialList p q Finset.univ = sigBasis p q := by
  rw [sigMonomialList, Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_add, sigBasis,
    ← List.ofFn_eq_map, ← List.ofFn_eq_map]
  simp only [sigVec_natAdd]
  congr 1
  exact List.ofFn_inj.2 (funext fun i => sigVec_castAdd i)

/-- **The top monomial is the pseudoscalar.** -/
theorem sigMonomial_univ_eq_sigPseudoscalar :
    sigMonomial p q Finset.univ = sigPseudoscalar p q := by
  rw [sigMonomial, sigMonomialList_univ, sigPseudoscalar]

theorem sigPseudoscalar_mem_center (hn : Odd (p + q)) :
    sigPseudoscalar p q ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) := by
  rw [← sigMonomial_univ_eq_sigPseudoscalar]
  exact sigMonomial_univ_mem_center hn

/-! ### Parity and dimensions -/

theorem cliffordListProd_mem_evenOdd {M : Type*} [AddCommGroup M] [Module ℝ M]
    {Q : QuadraticForm ℝ M} (l : List M) :
    cliffordListProd Q l ∈ evenOdd Q (l.length : ZMod 2) := by
  induction l with
  | nil => simpa using SetLike.GradedOne.one_mem (A := evenOdd Q)
  | cons v l ih =>
      rw [cliffordListProd_cons, List.length_cons, Nat.cast_succ, add_comm]
      exact SetLike.mul_mem_graded (ι_mem_evenOdd_one _ v) ih

theorem sigPseudoscalar_mem_evenOdd_one (hn : Odd (p + q)) :
    sigPseudoscalar p q ∈ evenOdd (sigQuadraticForm p q) 1 := by
  have h := cliffordListProd_mem_evenOdd (Q := sigQuadraticForm p q) (sigBasis p q)
  rwa [length_sigBasis, (ZMod.natCast_eq_one_iff_odd).mpr hn] at h

/-- `dim ℝ⁺_{p,q} = 2^{p+q−1}` for `p + q ≥ 1`. -/
theorem finrank_even_sigQuadraticForm (hn : 1 ≤ p + q) :
    2 * Module.finrank ℝ (CliffordAlgebra.even (sigQuadraticForm p q)) = 2 ^ (p + q) := by
  rcases q with _ | q
  · obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    rw [← (sigEvenEquivSwap p 0).toLinearEquiv.finrank_eq, finrank_sigCliffordAlgebra]
    ring
  · rw [← (sigEvenEquiv p q).toLinearEquiv.finrank_eq, finrank_sigCliffordAlgebra]
    ring

/-! ### The central idempotents -/

/-- For `p + q` odd and `p + 3q ≡ 1 (mod 4)`, `n(n−1)/2 + q` is even. -/
theorem even_choose_add_of_mod_four_eq_one (hn : Odd (p + q)) (h4 : (p + 3 * q) % 4 = 1) :
    Even ((p + q).choose 2 + q) := by
  obtain ⟨m, hm⟩ := hn
  rw [hm, Nat.choose_two_right, show (2 * m + 1) * (2 * m + 1 - 1) = 2 * (m * (2 * m + 1)) by
    rw [Nat.add_sub_cancel]; ring, Nat.mul_div_cancel_left _ (by norm_num)]
  have hmq : (m + q) % 2 = 0 := by omega
  refine ⟨m * m + (m + q) / 2, ?_⟩
  have : m + q = 2 * ((m + q) / 2) := by omega
  nlinarith [this]

theorem sigPseudoscalar_mul_self_of_mod_four_eq_one (hn : Odd (p + q))
    (h4 : (p + 3 * q) % 4 = 1) : sigPseudoscalar p q * sigPseudoscalar p q = 1 := by
  rw [sigPseudoscalar_mul_self, (even_choose_add_of_mod_four_eq_one hn h4).neg_one_pow, map_one]

/-- `(1 ± e_N)/2` are central orthogonal idempotents summing to `1` for `p − q ≡ 1 (mod 4)`. -/
theorem sigCentralIdempotents (hn : Odd (p + q)) (h4 : (p + 3 * q) % 4 = 1) :
    let u : SigCliffordAlgebra p q := (1 / 2 : ℝ) • (1 + sigPseudoscalar p q)
    let v : SigCliffordAlgebra p q := (1 / 2 : ℝ) • (1 - sigPseudoscalar p q)
    u ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) ∧
      v ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) ∧
      u * u = u ∧ v * v = v ∧ u * v = 0 ∧ v * u = 0 ∧ u + v = 1 := by
  intro u v
  have hN := sigPseudoscalar_mem_center hn
  have hsq := sigPseudoscalar_mul_self_of_mod_four_eq_one hn h4
  refine ⟨Subalgebra.smul_mem _ (add_mem (one_mem _) hN) _,
    Subalgebra.smul_mem _ (sub_mem (one_mem _) hN) _, ?_, ?_, ?_, ?_, ?_⟩ <;>
  simp only [u, v, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one,
    hsq] <;>
  module

/-! ### The splitting -/

/-- `(a, b) ↦ (1 + e_N)/2 · a + (1 − e_N)/2 · b` on pairs of even elements. -/
def sigSplitLinearMap (p q : ℕ) :
    (CliffordAlgebra.even (sigQuadraticForm p q) × CliffordAlgebra.even (sigQuadraticForm p q))
      →ₗ[ℝ] SigCliffordAlgebra p q :=
  LinearMap.mulLeft ℝ ((1 / 2 : ℝ) • (1 + sigPseudoscalar p q)) ∘ₗ
      (CliffordAlgebra.even (sigQuadraticForm p q)).val.toLinearMap ∘ₗ LinearMap.fst ℝ _ _ +
    LinearMap.mulLeft ℝ ((1 / 2 : ℝ) • (1 - sigPseudoscalar p q)) ∘ₗ
      (CliffordAlgebra.even (sigQuadraticForm p q)).val.toLinearMap ∘ₗ LinearMap.snd ℝ _ _

theorem sigSplitLinearMap_apply
    (x : CliffordAlgebra.even (sigQuadraticForm p q) ×
      CliffordAlgebra.even (sigQuadraticForm p q)) :
    sigSplitLinearMap p q x =
      (1 / 2 : ℝ) • (1 + sigPseudoscalar p q) * x.1 +
        (1 / 2 : ℝ) • (1 - sigPseudoscalar p q) * x.2 := rfl

/-- The splitting map is multiplicative. -/
def sigSplitHom (hn : Odd (p + q)) (h4 : (p + 3 * q) % 4 = 1) :
    (CliffordAlgebra.even (sigQuadraticForm p q) × CliffordAlgebra.even (sigQuadraticForm p q))
      →ₐ[ℝ] SigCliffordAlgebra p q :=
  AlgHom.ofLinearMap (sigSplitLinearMap p q)
    (by
      obtain ⟨-, -, -, -, -, -, h1⟩ := sigCentralIdempotents hn h4
      rw [sigSplitLinearMap_apply]
      simpa using h1)
    (by
      obtain ⟨hu, hv, huu, hvv, huv, hvu, -⟩ := sigCentralIdempotents hn h4
      intro x y
      have key : ∀ c d a b : SigCliffordAlgebra p q,
          d ∈ Subalgebra.center ℝ (SigCliffordAlgebra p q) →
            c * a * (d * b) = c * d * (a * b) :=
        fun c d a b hd => by
          rw [mul_assoc, ← mul_assoc a, Subalgebra.mem_center_iff.mp hd a]
          simp only [mul_assoc]
      simp only [sigSplitLinearMap_apply, Prod.fst_mul, Prod.snd_mul, Subalgebra.coe_mul,
        add_mul, mul_add, key _ _ _ _ hu, key _ _ _ _ hv, huu, hvv, huv, hvu, zero_mul, add_zero,
        zero_add])

/-- **`ℝ⁺_{p,q} × ℝ⁺_{p,q} ≅ ℝ_{p,q}` for `p + q` odd, `p − q ≡ 1 (mod 4)`** [DSS92, I.1.9.2 (2),
p. 68]: `ℝ_{p,q}` is the direct sum of the two simple ideals `(1 ± e_N)/2 ℝ_{p,q}`.  Injective:
`(1 + e_N)/2 · (…) = (a + e_N a)/2` with `a` even and `e_N a` odd; bijective by dimension. -/
def sigSplitEquiv (hn : Odd (p + q)) (h4 : (p + 3 * q) % 4 = 1) :
    (CliffordAlgebra.even (sigQuadraticForm p q) × CliffordAlgebra.even (sigQuadraticForm p q))
      ≃ₐ[ℝ] SigCliffordAlgebra p q :=
  AlgEquiv.ofBijective (sigSplitHom hn h4) (by
    have : FiniteDimensional ℝ (SigCliffordAlgebra p q) :=
      Module.Finite.of_basis (sigCliffordBasis p q)
    have hinj : Function.Injective (sigSplitLinearMap p q) := by
      obtain ⟨-, -, huu, hvv, huv, hvu, -⟩ := sigCentralIdempotents hn h4
      have he1 := sigPseudoscalar_mem_evenOdd_one hn
      have hzero : ∀ (a : SigCliffordAlgebra p q) (s : ℝ),
          a ∈ evenOdd (sigQuadraticForm p q) 0 →
            a + s • (sigPseudoscalar p q * a) = 0 → a = 0 := by
        intro a s ha h
        have h1 : a ∈ evenOdd (sigQuadraticForm p q) 1 := by
          rw [eq_neg_of_add_eq_zero_left h]
          exact Submodule.neg_mem _
            (Submodule.smul_mem _ _ (by simpa using SetLike.mul_mem_graded he1 ha))
        exact Submodule.disjoint_def.mp (evenOdd_isCompl _).disjoint _ ha h1
      have hev : ∀ a : CliffordAlgebra.even (sigQuadraticForm p q),
          (a : SigCliffordAlgebra p q) ∈ evenOdd (sigQuadraticForm p q) 0 := fun a => by
        have := a.2
        rwa [← SetLike.mem_coe, ← Subalgebra.coe_toSubmodule, even_toSubmodule,
          SetLike.mem_coe] at this
      rw [injective_iff_map_eq_zero]
      rintro ⟨a, b⟩ hx
      rw [sigSplitLinearMap_apply] at hx
      have ha : (1 / 2 : ℝ) • (1 + sigPseudoscalar p q) * (a : SigCliffordAlgebra p q) = 0 := by
        have := congrArg (fun z => (1 / 2 : ℝ) • (1 + sigPseudoscalar p q) * z) hx
        simpa only [mul_add, ← mul_assoc, huu, huv, zero_mul, add_zero, mul_zero] using this
      have hb : (1 / 2 : ℝ) • (1 - sigPseudoscalar p q) * (b : SigCliffordAlgebra p q) = 0 := by
        have := congrArg (fun z => (1 / 2 : ℝ) • (1 - sigPseudoscalar p q) * z) hx
        simpa only [mul_add, ← mul_assoc, hvv, hvu, zero_mul, zero_add, mul_zero] using this
      rw [smul_mul_assoc, add_mul, one_mul] at ha
      rw [smul_mul_assoc, sub_mul, one_mul] at hb
      exact Prod.ext
        (Subtype.ext (hzero a 1 (hev a) (by
          rw [one_smul]
          exact (smul_eq_zero.mp ha).resolve_left (by norm_num))))
        (Subtype.ext (hzero b (-1) (hev b) (by
          rw [neg_one_smul, ← sub_eq_add_neg]
          exact (smul_eq_zero.mp hb).resolve_left (by norm_num))))
    change Function.Injective (sigSplitLinearMap p q) ∧
      Function.Surjective (sigSplitLinearMap p q)
    refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
    obtain ⟨m, hm⟩ := hn
    rw [Module.finrank_prod, finrank_sigCliffordAlgebra, ← two_mul,
      finrank_even_sigQuadraticForm (by omega)])

theorem sigSplitEquiv_apply (hn : Odd (p + q)) (h4 : (p + 3 * q) % 4 = 1)
    (x : CliffordAlgebra.even (sigQuadraticForm p q) ×
      CliffordAlgebra.even (sigQuadraticForm p q)) :
    sigSplitEquiv hn h4 x =
      (1 / 2 : ℝ) • (1 + sigPseudoscalar p q) * x.1 +
        (1 / 2 : ℝ) • (1 - sigPseudoscalar p q) * x.2 := rfl

/-! ### The square of the pseudoscalar and its centrality -/

/-- **In `ℝ_{n,0}` the pseudoscalar squares to `−1` exactly for `n ≡ 2, 3 (mod 4)`**. -/
theorem sigPseudoscalar_mul_self_eq_neg_one_iff (n : ℕ) :
    sigPseudoscalar n 0 * sigPseudoscalar n 0 = -1 ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  rw [sigPseudoscalar_mul_self, add_zero, add_zero, ← odd_choose_two_iff,
    ← neg_one_pow_eq_neg_one_iff_odd (R := ℝ) (by norm_num)]
  refine ⟨fun h => cliffordAlgebraMap_injective (sigQuadraticForm n 0) ?_, fun h => ?_⟩
  · rw [map_neg, map_one]; exact h
  · rw [h, map_neg, map_one]

/-- **For `p + q` even and positive the pseudoscalar is not central**: it anticommutes with the
generators (`ι_mul_sigPseudoscalar`). -/
theorem sigPseudoscalar_not_mem_center (h : Even (p + q)) (hp : 0 < p) :
    sigPseudoscalar p q ∉ Subalgebra.center ℝ (SigCliffordAlgebra p q) := by
  intro hc
  set e := ι (sigQuadraticForm p q) ((Pi.single (⟨0, hp⟩ : Fin p) 1, 0) : (Fin p → ℝ) × (Fin q → ℝ))
  have he : e * e = 1 := by
    simp only [e]
    rw [CliffordAlgebra.ι_sq_scalar, sigQuadraticForm_apply]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  set N := sigPseudoscalar p q
  have hcomm : e * N = N * e := Subalgebra.mem_center_iff.1 hc e
  have hanti : e * N = -(N * e) := ι_mul_sigPseudoscalar h _
  have h0 : N * e = 0 := by
    have h2 : (2 : ℝ) • (N * e) = 0 := by rw [two_smul]; nth_rw 1 [← hcomm]; rw [hanti, neg_add_cancel]
    exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hN : N = 0 := by rw [← mul_one N, ← he, ← mul_assoc, h0, zero_mul]
  have hsq := sigPseudoscalar_mul_self p q
  rw [← show N = sigPseudoscalar p q from rfl, hN, zero_mul, ← map_zero (algebraMap ℝ _)] at hsq
  have := cliffordAlgebraMap_injective (sigQuadraticForm p q) hsq
  exact absurd this.symm (pow_ne_zero _ (by norm_num))

end CliffordAnalysis
