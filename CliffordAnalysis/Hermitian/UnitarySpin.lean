/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.WittBasis
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# The unitary spin group `Ũ(n)` and the Hermitean decomposition

[BDeSS08b, §2.4, §3.2]: in `ℂ_{2n}`, `Spin(2n)` is mathlib's `spinGroup` of `Cl_{0,2n}`, read
through `s ↦ 1 ⊗ s`, and

  `Ũ(n) = {s ∈ Spin(2n) : ∃ θ ≥ 0, s̄ I = e^{−iθ} I}` (`unitarySpin`),

`s̄` the Clifford conjugation (mathlib's `star`). Here:

* `oneTmul_mul_vecG_mul_oneTmul_star_mem_span`: `h(s) : a ↦ s a s̄` of `Spin(2n)` keeps the
  complex vectors (the span of the `eₐ`);
* `complexCliffordConj_hermIdem`: `I† = I`; so `I s = e^{iθ} I` for `s ∈ Ũ(n)`
  (`hermIdem_mul_oneTmul_of_mem_unitarySpin`);
* `exists_conj_hvec_eq` and `exists_conj_hvecDagger_eq` — **[BDeSS08b, Lemma 11]**: for
  `s ∈ Ũ(n)`, `h(s)[z] = s z s† ∈ ℂΛₙ¹` and `h(s)[z†] ∈ ℂΛₙ†¹`: `s z s̄` is a vector with
  `(s z s̄) I = e^{−iθ} s z I = 0`, and `I (s z† s̄) = 0`, so Proposition 2 applies.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis CliffordAlgebra

namespace CliffordAnalysis

variable {m n : ℕ}

local notation "𝔈" => complexEucGens (n + n)

/-- `1 ⊗ s ∈ ℂ_m` for `s ∈ Cl_{0,m}`. -/
abbrev oneTmul (s : EuclideanCliffordAlgebra m) : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m := (1 : ℂ) ⊗ₜ s

theorem oneTmul_mul (s t : EuclideanCliffordAlgebra m) :
    oneTmul s * oneTmul t = oneTmul (s * t) := by
  rw [oneTmul, oneTmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

private theorem one_tmul_ι_eq_vecG (v : Fin m → ℝ) :
    (1 : ℂ) ⊗ₜ ι (euclideanQuadraticForm m) v = (complexEucGens m).vecG (fun b => (v b : ℂ)) := by
  conv_lhs => rw [show v = ∑ b, v b • standardBasisVector b by
    ext i; simp [standardBasisVector, Pi.single_apply]]
  simp only [map_sum, map_smul, tmul_sum, CliffordGens.vecG, complexEucGens, tmul_smul,
    Complex.coe_smul, euclideanCliffordGenerator]
  rfl

/-- `h(s)` of `s ∈ Spin(2n)` keeps the complex vectors. -/
theorem oneTmul_mul_vecG_mul_oneTmul_star_mem_span {s : EuclideanCliffordAlgebra m}
    (hs : s ∈ spinGroup (euclideanQuadraticForm m)) (u : Fin m → ℂ) :
    oneTmul s * (complexEucGens m).vecG u * oneTmul (star s) ∈
      Submodule.span ℂ (Set.range (complexEucGens m).G) := by
  have hgen : ∀ a, oneTmul s * (complexEucGens m).G a * oneTmul (star s) ∈
      Submodule.span ℂ (Set.range (complexEucGens m).G) := by
    intro a
    let x : (EuclideanCliffordAlgebra m)ˣ :=
      ⟨s, star s, spinGroup.mul_star_self_of_mem hs, spinGroup.star_mul_self_of_mem hs⟩
    obtain ⟨v, hv⟩ := spinGroup.conjAct_smul_ι_mem_range_ι (Q := euclideanQuadraticForm m)
      (x := x) hs (standardBasisVector a)
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at hv
    have : oneTmul s * (complexEucGens m).G a * oneTmul (star s) =
        (1 : ℂ) ⊗ₜ ι (euclideanQuadraticForm m) v := by
      rw [hv]
      simp [complexEucGens, oneTmul, euclideanCliffordGenerator, x]
    rw [this, one_tmul_ι_eq_vecG]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  simp only [CliffordGens.vecG, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hgen a)

theorem mem_span_G_iff (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) :
    x ∈ Submodule.span ℂ (Set.range (complexEucGens m).G) ↔ ∃ u, x = (complexEucGens m).vecG u := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩

/-! ## `Ũ(n)` -/

/-- **`Ũ(n)`** [BDeSS08b, (2.2)]: the `s ∈ Spin(2n)` with `s̄ I = e^{−iθ} I` for some `θ ≥ 0`. -/
def unitarySpin (n : ℕ) : Set (EuclideanCliffordAlgebra (n + n)) :=
  {s | s ∈ spinGroup (euclideanQuadraticForm (n + n)) ∧ ∃ θ : ℝ, 0 ≤ θ ∧
    oneTmul (star s) * (complexEucGens (n + n)).hermIdem =
      Complex.exp (-(θ * Complex.I)) • (complexEucGens (n + n)).hermIdem}

private theorem complexCliffordConj_list_prod (l : List (ℂ ⊗[ℝ] EuclideanCliffordAlgebra m)) :
    complexCliffordConj m l.prod = (l.map (complexCliffordConj m)).reverse.prod := by
  induction l with
  | nil =>
    rw [List.prod_nil, Algebra.TensorProduct.one_def, complexCliffordConj_tmul, map_one]
    simp [cliffordConj, Algebra.TensorProduct.one_def]
  | cons a l ih => simp [complexCliffordConj_mul, ih]

private theorem list_prod_reverse_of_pairwise_commute {R : Type*} [Monoid R] {l : List R}
    (h : l.Pairwise Commute) : l.reverse.prod = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    rw [List.reverse_cons, List.prod_append, ih h.2, List.prod_singleton, List.prod_cons]
    exact (Commute.list_prod_right _ _ fun b hb => h.1 b hb).eq.symm

theorem wittIdem_commute (j k : Fin n) : Commute ((𝔈).wittIdem j) ((𝔈).wittIdem k) := by
  by_cases h : j = k
  · rw [h]
  · rw [CliffordGens.wittIdem]
    exact Commute.mul_left ((𝔈).witt_commute_wittIdem h) ((𝔈).wittDagger_commute_wittIdem h)

/-- **`I† = I`**. -/
theorem complexCliffordConj_hermIdem :
    complexCliffordConj (n + n) (𝔈).hermIdem = (𝔈).hermIdem := by
  have hj : ∀ j, complexCliffordConj (n + n) ((𝔈).wittIdem j) = (𝔈).wittIdem j := by
    intro j
    have h1 := complexCliffordConj_hermWitt j
    have h2 : complexCliffordConj (n + n) (hermWittDagger j) = hermWitt j := by
      rw [← h1, complexCliffordConj_complexCliffordConj]
    rw [CliffordGens.wittIdem, complexCliffordConj_mul]
    exact congrArg₂ (· * ·) h2 h1
  rw [CliffordGens.hermIdem, complexCliffordConj_list_prod, List.map_ofFn,
    show complexCliffordConj (n + n) ∘ (𝔈).wittIdem = (𝔈).wittIdem from funext hj]
  refine list_prod_reverse_of_pairwise_commute ?_
  rw [List.pairwise_ofFn]
  exact fun i j _ => wittIdem_commute i j

theorem complexCliffordConj_oneTmul (s : EuclideanCliffordAlgebra m) :
    complexCliffordConj m (oneTmul s) = oneTmul (star s) := by
  rw [oneTmul, complexCliffordConj_tmul, map_one, cliffordConj, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, ← star_def]

/-- `I s = e^{iθ} I` for `s ∈ Ũ(n)`, the `h`-conjugate of `s̄ I = e^{−iθ} I`. -/
private theorem hermIdem_mul_oneTmul {s : EuclideanCliffordAlgebra (n + n)} {θ : ℝ}
    (h : oneTmul (star s) * (𝔈).hermIdem = Complex.exp (-(θ * Complex.I)) • (𝔈).hermIdem) :
    (𝔈).hermIdem * oneTmul s = Complex.exp (θ * Complex.I) • (𝔈).hermIdem := by
  have := congrArg (complexCliffordConj (n + n)) h
  rw [complexCliffordConj_mul, complexCliffordConj_hermIdem, complexCliffordConj_oneTmul,
    star_star, complexCliffordConj_complex_smul, complexCliffordConj_hermIdem,
    ← Complex.exp_conj] at this
  rw [this]
  simp [Complex.conj_ofReal]

/-- **[BDeSS08b, Lemma 11]**, `z`: for `s ∈ Ũ(n)`, `h(s)[z] = s z s̄ ∈ ℂΛₙ¹`. -/
theorem exists_conj_hvec_eq {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n)
    (w : Fin n → ℂ) :
    ∃ a : Fin n → ℂ, oneTmul s * (𝔈).hvec w * oneTmul (star s) = ∑ j, a j • (𝔈).witt j := by
  obtain ⟨hspin, θ, -, hθ⟩ := hs
  have hw : (𝔈).hvec w ∈ Submodule.span ℂ (Set.range (𝔈).G) := by
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact (mem_span_G_iff _).2 ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := (mem_span_G_iff _).1 hw
  obtain ⟨u', hu'⟩ := (mem_span_G_iff _).1
    (hu ▸ oneTmul_mul_vecG_mul_oneTmul_star_mem_span hspin u)
  rw [hu']
  refine ((𝔈).vecG_mem_iff hermIdem_ne_zero u').1.2 ?_
  rw [← hu', mul_assoc, hθ, mul_smul_comm, mul_assoc, CliffordGens.hvec, Finset.sum_mul]
  simp [CliffordGens.witt_mul_hermIdem]

/-- **[BDeSS08b, Lemma 11]**, `z†`: for `s ∈ Ũ(n)`, `h(s)[z†] = s z† s̄ ∈ ℂΛₙ†¹`. -/
theorem exists_conj_hvecDagger_eq {s : EuclideanCliffordAlgebra (n + n)}
    (hs : s ∈ unitarySpin n) (w : Fin n → ℂ) :
    ∃ b : Fin n → ℂ, oneTmul s * (𝔈).hvecDagger w * oneTmul (star s) =
      ∑ j, b j • (𝔈).wittDagger j := by
  obtain ⟨hspin, θ, -, hθ⟩ := hs
  have hw : (𝔈).hvecDagger w ∈ Submodule.span ℂ (Set.range (𝔈).G) := by
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    exact (mem_span_G_iff _).2 ⟨_, rfl⟩
  obtain ⟨u, hu⟩ := (mem_span_G_iff _).1 hw
  obtain ⟨u', hu'⟩ := (mem_span_G_iff _).1
    (hu ▸ oneTmul_mul_vecG_mul_oneTmul_star_mem_span hspin u)
  rw [hu']
  refine ((𝔈).vecG_mem_iff hermIdem_ne_zero u').2.2 ?_
  rw [← hu', ← mul_assoc, ← mul_assoc, hermIdem_mul_oneTmul hθ, smul_mul_assoc, smul_mul_assoc,
    CliffordGens.hvecDagger, Finset.mul_sum]
  simp [CliffordGens.hermIdem_mul_wittDagger]

end CliffordAnalysis
