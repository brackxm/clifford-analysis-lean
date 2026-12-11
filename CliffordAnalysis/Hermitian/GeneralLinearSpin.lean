/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.WittBasis
public import CliffordAnalysis.Algebra.CliffordSpinSigned
public import CliffordAnalysis.Euclidean.SignatureClifford

/-!
# `GL~(n)` in `Spin(n, n)`

[BDeSS08b, §2.4]: `ℝ_{n,n}` is the real Clifford algebra `SigCliffordAlgebra n n` of
`(x, y) ↦ |x|² − |y|²`, mapped into `ℂ_{2n}` by `(x, y) ↦ ∑ xⱼ εⱼ + ∑ yⱼ eⱼ`, `εⱼ = i e_{n+j}`
(`sigToComplex`). Its spin group is `spinSigned` (the even elements of the Lipschitz group with
`s̄s = ±1`), the printed `{s ∈ ℝ_{n,n} : s s̄ = s̄ s = ±1}` read as the spin group, as the paper
itself reads `Spin(2n)` (its elements are products of unit vectors, p. 12), and

  `GL~(n) = {s ∈ Spin(n, n) : ∃ λ ∈ ℝ \ {0}, I s = λ I, s I = λ⁻¹ I}` (`glSpin`, (2.1)).

The Grassmann blades `ℝΛₙᵏ` and `ℝΛₙ'ᵏ` are the real spans of the products of `k` vectors of
`ℝΛₙ¹` (the real span of `fⱼ = ½(eⱼ − εⱼ)`) and of `ℝΛₙ'¹` (that of `½(eⱼ + εⱼ)`)
(`realBlade`); the homogeneous parts of the spinor space are `ℝSₙᵏ = ℝΛₙ'ᵏ I` (`realSpinorPart`).

* `glSpin_conj_mem_realBlade_witt`, `glSpin_conj_mem_realBlade_wittDagger` —
  **[BDeSS08b, Lemma 4]**: `h(s) : a ↦ s a s̄` keeps `ℝΛₙᵏ` and `ℝΛₙ'ᵏ`;
* `glSpin_mul_mem_realSpinorPart` — **[BDeSS08b, Lemma 5]**: `l(s) : a ↦ s a` keeps `ℝSₙᵏ`.

The argument: `h(s)` maps vectors to vectors (the Lipschitz group, `s̄ = ±s⁻¹`), and
`(s a s̄) I = ±λ s (a I) = 0`, so Proposition 1 applies; `h(s)` is multiplicative up to the sign
`s̄ s = ±1`; and `s a I = ±λ⁻¹ (s a s̄) I`.
-/

@[expose] public section

noncomputable section

open TensorProduct ClassicalAnalysis CliffordAlgebra

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)
local notation "ℂ₂ₙ" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)

theorem real_smul_eq_complex_smul (r : ℝ) (x : ℂ₂ₙ) : r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x]
  rfl

/-- The coefficients of `∑ xⱼ εⱼ + ∑ yⱼ eⱼ`. -/
def sigCoeff (v : (Fin n → ℝ) × (Fin n → ℝ)) : Fin (n + n) → ℂ :=
  Fin.append (fun j => (v.2 j : ℂ)) (fun j => Complex.I * v.1 j)

/-- The vectors of `ℝ^{n,n}` in `ℂ_{2n}`: `(x, y) ↦ ∑ xⱼ εⱼ + ∑ yⱼ eⱼ`. -/
def sigVecToComplex : ((Fin n → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] ℂ₂ₙ where
  toFun v := (𝔈).vecG (sigCoeff v)
  map_add' v w := by
    simp only [CliffordGens.vecG, ← Finset.sum_add_distrib, ← add_smul]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp [-Fin.natAdd_eq_addNat, sigCoeff, mul_add]
  map_smul' r v := by
    simp only [CliffordGens.vecG, Finset.smul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [real_smul_eq_complex_smul r, smul_smul]
    congr 1
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a <;>
      simp [-Fin.natAdd_eq_addNat, sigCoeff]; ring

theorem sigVecToComplex_mul_self (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    sigVecToComplex v * sigVecToComplex v = algebraMap ℝ ℂ₂ₙ (sigQuadraticForm n n v) := by
  have h0 := (𝔈).vecG_anticomm (sigCoeff v) (sigCoeff v)
  have h : (2 : ℂ) • ((𝔈).vecG (sigCoeff v) * (𝔈).vecG (sigCoeff v)) =
      (-(2 * ∑ a, sigCoeff v a * sigCoeff v a)) • (1 : ℂ₂ₙ) := by rw [two_smul]; exact h0
  rw [sigCoeff, CliffordGens.sum_append_mul_append] at h
  have h2 : (𝔈).vecG (sigCoeff v) * (𝔈).vecG (sigCoeff v) =
      (-(∑ j, (v.2 j : ℂ) * v.2 j + ∑ j, Complex.I * v.1 j * (Complex.I * v.1 j))) • 1 := by
    have h' := congrArg (fun x => (1 / 2 : ℂ) • x) h
    simp only [smul_smul] at h'
    rw [show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] at h'
    rw [sigCoeff, h']
    congr 1
    ring
  change (𝔈).vecG (sigCoeff v) * (𝔈).vecG (sigCoeff v) = _
  rw [h2, sigQuadraticForm_apply, Algebra.algebraMap_eq_smul_one, real_smul_eq_complex_smul]
  congr 1
  push_cast
  simp only [mul_mul_mul_comm, Complex.I_mul_I, neg_one_mul, Finset.sum_neg_distrib]
  ring

/-- **`ℝ_{n,n} → ℂ_{2n}`**, `(x, y) ↦ ∑ xⱼ εⱼ + ∑ yⱼ eⱼ`. -/
def sigToComplex : SigCliffordAlgebra n n →ₐ[ℝ] ℂ₂ₙ :=
  CliffordAlgebra.lift (sigQuadraticForm n n) ⟨sigVecToComplex, sigVecToComplex_mul_self⟩

private theorem sigToComplex_ι (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    sigToComplex (ι (sigQuadraticForm n n) v) = (𝔈).vecG (sigCoeff v) := by
  rw [sigToComplex, CliffordAlgebra.lift_ι_apply]
  rfl

/-- `∑ xⱼ εⱼ + ∑ yⱼ eⱼ`, in the form of Proposition 1. -/
private theorem sigToComplex_ι_eq (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    sigToComplex (ι (sigQuadraticForm n n) v) =
      ∑ j, ((v.2 j : ℂ) • (𝔈).G (Fin.castAdd n j) + (v.1 j : ℂ) • (𝔈).eps j) := by
  rw [sigToComplex_ι, sigCoeff, CliffordGens.vecG_append, ← Finset.sum_add_distrib]
  simp [CliffordGens.eps, smul_smul, mul_comm]

/-- `fⱼ = ½(eⱼ − εⱼ)`. -/
def realWitt (j : Fin n) : ℂ₂ₙ := (1 / 2 : ℂ) • ((𝔈).G (Fin.castAdd n j) - (𝔈).eps j)

/-- `fⱼ' = ½(eⱼ + εⱼ)`. -/
def realWittDagger (j : Fin n) : ℂ₂ₙ := (1 / 2 : ℂ) • ((𝔈).G (Fin.castAdd n j) + (𝔈).eps j)

/-- **The Grassmann `k`-blades** spanned by the products of `k` vectors of the real span of the
`B j`: `ℝΛₙᵏ` for `B = realWitt`, `ℝΛₙ'ᵏ` for `B = realWittDagger`. -/
def realBlade (B : Fin n → ℂ₂ₙ) (k : ℕ) : Submodule ℝ ℂ₂ₙ :=
  Submodule.span ℝ {x | ∃ l : List ℂ₂ₙ, l.length = k ∧
    (∀ a ∈ l, a ∈ Submodule.span ℝ (Set.range B)) ∧ x = l.prod}

/-- **`ℝSₙᵏ = ℝΛₙ'ᵏ I`**. -/
def realSpinorPart (k : ℕ) : Submodule ℝ ℂ₂ₙ :=
  (realBlade realWittDagger k).map (LinearMap.mulRight ℝ (𝔈).hermIdem)

/-- **`GL~(n)`** [BDeSS08b, (2.1)]. -/
def glSpin (n : ℕ) : Set (CliffordAlgebra (sigQuadraticForm n n))ˣ :=
  {s | s ∈ spinSigned (sigQuadraticForm n n) ∧ ∃ lam : ℝ, lam ≠ 0 ∧
    (complexEucGens (n + n)).hermIdem * sigToComplex (s : SigCliffordAlgebra n n) =
      (lam : ℂ) • (complexEucGens (n + n)).hermIdem ∧
    sigToComplex (s : SigCliffordAlgebra n n) * (complexEucGens (n + n)).hermIdem =
      ((lam⁻¹ : ℝ) : ℂ) • (complexEucGens (n + n)).hermIdem}

/-- `h(s) : a ↦ s a s̄`. -/
def hRep (s : SigCliffordAlgebra n n) (a : ℂ₂ₙ) : ℂ₂ₙ :=
  sigToComplex s * a * sigToComplex (star s)

private theorem exists_sign_of_mem_spinSigned {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ spinSigned (sigQuadraticForm n n)) :
    ∃ ε : ℝ, ε * ε = 1 ∧ star (s : SigCliffordAlgebra n n) * s = algebraMap ℝ _ ε ∧
      (s : SigCliffordAlgebra n n) * star (s : SigCliffordAlgebra n n) = algebraMap ℝ _ ε := by
  have key : ∀ ε : ℝ, ε * ε = 1 → star (s : SigCliffordAlgebra n n) * s = algebraMap ℝ _ ε →
      (s : SigCliffordAlgebra n n) * star (s : SigCliffordAlgebra n n) = algebraMap ℝ _ ε := by
    intro ε hε h
    have hst : star (s : SigCliffordAlgebra n n) = ε • ((s⁻¹ : (CliffordAlgebra _)ˣ) : _) := by
      have := congrArg (· * ((s⁻¹ : (CliffordAlgebra _)ˣ) : SigCliffordAlgebra n n)) h
      simp only [mul_assoc, Units.mul_inv, mul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul] at this
      exact this
    rw [hst, mul_smul_comm, Units.mul_inv, Algebra.algebraMap_eq_smul_one]
  rcases hs.1.2 with h | h
  · exact ⟨1, one_mul 1, by simpa using h, key 1 (one_mul 1) (by simpa using h)⟩
  · exact ⟨-1, by norm_num, by simpa using h, key (-1) (by norm_num) (by simpa using h)⟩

/-- `h(s)` keeps the vectors `∑ xⱼ εⱼ + ∑ yⱼ eⱼ`. -/
private theorem hRep_ι_mem {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ spinSigned (sigQuadraticForm n n)) (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    ∃ w, hRep (s : SigCliffordAlgebra n n) (sigToComplex (ι _ v)) = sigToComplex (ι _ w) := by
  obtain ⟨ε, hε, hN, -⟩ := exists_sign_of_mem_spinSigned hs
  obtain ⟨w, hw⟩ := lipschitzGroup.conjAct_smul_ι_mem_range_ι hs.1.1 v
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at hw
  have hst : star (s : SigCliffordAlgebra n n) = ε • ((s⁻¹ : (CliffordAlgebra _)ˣ) : _) := by
    have := congrArg (· * ((s⁻¹ : (CliffordAlgebra _)ˣ) : SigCliffordAlgebra n n)) hN
    simp only [mul_assoc, Units.mul_inv, mul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul] at this
    exact this
  refine ⟨ε • w, ?_⟩
  rw [hRep, ← map_mul, ← map_mul, hst, mul_smul_comm, ← hw, map_smul, map_smul]
  exact (map_smul sigToComplex ε _).symm

/-- The two signs and `λ`: `s̄ I = ±λ I`. -/
private theorem glSpin_star_mul_hermIdem {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) :
    ∃ ε lam : ℝ, ε * ε = 1 ∧ lam ≠ 0 ∧
      sigToComplex (star (s : SigCliffordAlgebra n n)) * (𝔈).hermIdem =
        ((ε * lam : ℝ) : ℂ) • (𝔈).hermIdem ∧
      (𝔈).hermIdem * sigToComplex (star (s : SigCliffordAlgebra n n)) =
        ((ε * lam⁻¹ : ℝ) : ℂ) • (𝔈).hermIdem ∧
      sigToComplex (star (s : SigCliffordAlgebra n n)) * sigToComplex (s : SigCliffordAlgebra n n) =
        algebraMap ℝ ℂ₂ₙ ε ∧
      sigToComplex (s : SigCliffordAlgebra n n) * sigToComplex (star (s : SigCliffordAlgebra n n)) =
        algebraMap ℝ ℂ₂ₙ ε ∧
      (𝔈).hermIdem * sigToComplex (s : SigCliffordAlgebra n n) = (lam : ℂ) • (𝔈).hermIdem ∧
      sigToComplex (s : SigCliffordAlgebra n n) * (𝔈).hermIdem =
        ((lam⁻¹ : ℝ) : ℂ) • (𝔈).hermIdem := by
  obtain ⟨hspin, lam, hlam, hl, hr⟩ := hs
  obtain ⟨ε, hε, hN, hN'⟩ := exists_sign_of_mem_spinSigned hspin
  have hN1 := congrArg sigToComplex hN
  have hN2 := congrArg sigToComplex hN'
  rw [map_mul, AlgHom.commutes] at hN1 hN2
  refine ⟨ε, lam, hε, hlam, ?_, ?_, hN1, hN2, hl, hr⟩
  · have := congrArg (sigToComplex (star (s : SigCliffordAlgebra n n)) * ·) hr
    simp only [← mul_assoc, hN1, mul_smul_comm, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul] at this
    have h2 := congrArg ((lam : ℂ) • ·) this
    simp only [smul_smul] at h2
    rw [show (lam : ℂ) * ((lam⁻¹ : ℝ) : ℂ) = 1 by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hlam, Complex.ofReal_one], one_smul] at h2
    rw [← h2, real_smul_eq_complex_smul, smul_smul]
    congr 1
    push_cast
    ring
  · have := congrArg (· * sigToComplex (star (s : SigCliffordAlgebra n n))) hl
    simp only [mul_assoc, hN2, smul_mul_assoc, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      mul_one] at this
    have h2 := congrArg (((lam⁻¹ : ℝ) : ℂ) • ·) this
    simp only [smul_smul] at h2
    rw [show ((lam⁻¹ : ℝ) : ℂ) * (lam : ℂ) = 1 by
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ hlam, Complex.ofReal_one], one_smul] at h2
    rw [← h2, real_smul_eq_complex_smul, smul_smul]
    congr 1
    push_cast
    ring

private theorem mem_span_realWitt_iff (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    sigToComplex (ι _ v) ∈ Submodule.span ℝ (Set.range realWitt) ↔
      sigToComplex (ι _ v) * (𝔈).hermIdem = 0 := by
  rw [sigToComplex_ι_eq, ← ((𝔈).real_vec_mem_iff hermIdem_ne_zero v.2 v.1).1,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← ha]; simp only [realWitt, real_smul_eq_complex_smul]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha]; simp only [realWitt, real_smul_eq_complex_smul]⟩

private theorem mem_span_realWittDagger_iff (v : (Fin n → ℝ) × (Fin n → ℝ)) :
    sigToComplex (ι _ v) ∈ Submodule.span ℝ (Set.range realWittDagger) ↔
      (𝔈).hermIdem * sigToComplex (ι _ v) = 0 := by
  rw [sigToComplex_ι_eq, ← ((𝔈).real_vec_mem_iff hermIdem_ne_zero v.2 v.1).2,
    Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [← ha]; simp only [realWittDagger, real_smul_eq_complex_smul]⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [ha]; simp only [realWittDagger, real_smul_eq_complex_smul]⟩

private theorem realWitt_eq (j : Fin n) :
    realWitt j = sigToComplex (ι _ (-(1 / 2 : ℝ) • Pi.single j 1, (1 / 2 : ℝ) • Pi.single j 1)) := by
  rw [sigToComplex_ι_eq, Finset.sum_eq_single j (fun b _ hb => by simp [hb])
    (by simp), realWitt]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  push_cast
  module

private theorem realWittDagger_eq (j : Fin n) :
    realWittDagger j = sigToComplex (ι _ ((1 / 2 : ℝ) • Pi.single j 1, (1 / 2 : ℝ) • Pi.single j 1)) := by
  rw [sigToComplex_ι_eq, Finset.sum_eq_single j (fun b _ hb => by simp [hb])
    (by simp), realWittDagger]
  simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  push_cast
  module

private theorem span_le_range {B : Fin n → ℂ₂ₙ} (hB : ∀ j, ∃ v, B j = sigToComplex (ι _ v)) :
    Submodule.span ℝ (Set.range B) ≤
      (LinearMap.range (ι (sigQuadraticForm n n))).map sigToComplex.toLinearMap := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  obtain ⟨v, hv⟩ := hB j
  exact ⟨ι _ v, ⟨v, rfl⟩, hv.symm⟩

/-- `h(s)` is multiplicative up to the sign `s̄ s = ε`. -/
private theorem hRep_mul {s : SigCliffordAlgebra n n} {ε : ℝ} (hε : ε * ε = 1)
    (hN : sigToComplex (star s) * sigToComplex s = algebraMap ℝ ℂ₂ₙ ε) (a b : ℂ₂ₙ) :
    hRep s (a * b) = (ε : ℂ) • (hRep s a * hRep s b) := by
  simp only [hRep]
  rw [show sigToComplex s * a * sigToComplex (star s) * (sigToComplex s * b * sigToComplex (star s))
    = sigToComplex s * a * (sigToComplex (star s) * sigToComplex s) * b * sigToComplex (star s) by
      simp only [mul_assoc], hN, Algebra.algebraMap_eq_smul_one]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, smul_smul, hε, one_smul, mul_assoc,
    ← real_smul_eq_complex_smul]

/-- `h(s)` of a blade of products is a signed product of `h(s)`'s. -/
private theorem hRep_mem_realBlade {B : Fin n → ℂ₂ₙ} {s : SigCliffordAlgebra n n} {ε : ℝ}
    (hε : ε * ε = 1) (hN : sigToComplex (star s) * sigToComplex s = algebraMap ℝ ℂ₂ₙ ε)
    (hN' : sigToComplex s * sigToComplex (star s) = algebraMap ℝ ℂ₂ₙ ε)
    (h1 : ∀ a ∈ Submodule.span ℝ (Set.range B), hRep s a ∈ Submodule.span ℝ (Set.range B))
    (k : ℕ) {x : ℂ₂ₙ} (hx : x ∈ realBlade B k) : hRep s x ∈ realBlade B k := by
  have hlin : ∀ (r : ℝ) (a b : ℂ₂ₙ), hRep s (r • a + b) = r • hRep s a + hRep s b := by
    intro r a b
    simp only [hRep, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  have hgen : ∀ l : List ℂ₂ₙ, (∀ a ∈ l, a ∈ Submodule.span ℝ (Set.range B)) →
      ∃ (c : ℝ) (l' : List ℂ₂ₙ), l'.length = l.length ∧
        (∀ a ∈ l', a ∈ Submodule.span ℝ (Set.range B)) ∧ hRep s l.prod = c • l'.prod := by
    intro l hl
    induction l with
    | nil =>
      refine ⟨ε, [], rfl, by simp, ?_⟩
      simp [hRep, hN', Algebra.algebraMap_eq_smul_one]
    | cons a t ih =>
      obtain ⟨c, l', hlen, hl', heq⟩ := ih fun b hb => hl b (List.mem_cons_of_mem a hb)
      refine ⟨ε * c, hRep s a :: l', by simp [hlen], ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · exact h1 _ (hl a List.mem_cons_self)
        · exact hl' b hb
      · rw [List.prod_cons, hRep_mul hε hN, heq, List.prod_cons, mul_smul_comm,
          real_smul_eq_complex_smul c, real_smul_eq_complex_smul (ε * c), smul_smul]
        push_cast
        rfl
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨l, hlen, hl, rfl⟩ := hy
    obtain ⟨c, l', hlen', hl', heq⟩ := hgen l hl
    rw [heq]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨l', hlen'.trans hlen, hl', rfl⟩)
  | zero => simp [hRep]
  | add a b _ _ ha hb =>
    have := hlin 1 a b
    rw [one_smul, one_smul] at this
    rw [this]
    exact Submodule.add_mem _ ha hb
  | smul r a _ ha =>
    have := hlin r a 0
    simp only [add_zero, hRep, mul_zero, zero_mul] at this
    rw [show hRep s (r • a) = r • hRep s a from by simpa [hRep] using this]
    exact Submodule.smul_mem _ r ha

/-- **[BDeSS08b, Lemma 4]**, `ℝΛₙᵏ`: the `h`-representation of `GL~(n)` keeps the Grassmann
`k`-blades `ℝΛₙᵏ`. -/
theorem glSpin_conj_mem_realBlade_witt {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) (k : ℕ) {a : ℂ₂ₙ} (ha : a ∈ realBlade realWitt k) :
    hRep (s : SigCliffordAlgebra n n) a ∈ realBlade realWitt k := by
  obtain ⟨ε, lam, hε, -, hstar, -, hN, hN', -, -⟩ := glSpin_star_mul_hermIdem hs
  refine hRep_mem_realBlade hε hN hN' (fun b hb => ?_) k ha
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := span_le_range (fun j => ⟨_, realWitt_eq j⟩) hb
  have hI := (mem_span_realWitt_iff v).1 hb
  obtain ⟨w, hw⟩ := hRep_ι_mem hs.1 v
  change hRep _ (sigToComplex (ι _ v)) ∈ _
  rw [hw, mem_span_realWitt_iff, ← hw, hRep, mul_assoc, hstar, mul_smul_comm, smul_eq_zero]
  right
  rw [mul_assoc, hI, mul_zero]

/-- **[BDeSS08b, Lemma 4]**, `ℝΛₙ'ᵏ`: the `h`-representation of `GL~(n)` keeps the Grassmann
`k`-blades `ℝΛₙ'ᵏ`. -/
theorem glSpin_conj_mem_realBlade_wittDagger {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) (k : ℕ) {a : ℂ₂ₙ} (ha : a ∈ realBlade realWittDagger k) :
    hRep (s : SigCliffordAlgebra n n) a ∈ realBlade realWittDagger k := by
  obtain ⟨ε, lam, hε, -, -, -, hN, hN', hl, -⟩ := glSpin_star_mul_hermIdem hs
  refine hRep_mem_realBlade hε hN hN' (fun b hb => ?_) k ha
  obtain ⟨_, ⟨v, rfl⟩, rfl⟩ := span_le_range (fun j => ⟨_, realWittDagger_eq j⟩) hb
  have hI := (mem_span_realWittDagger_iff v).1 hb
  obtain ⟨w, hw⟩ := hRep_ι_mem hs.1 v
  change hRep _ (sigToComplex (ι _ v)) ∈ _
  rw [hw, mem_span_realWittDagger_iff, ← hw, hRep, ← mul_assoc, ← mul_assoc, hl, smul_mul_assoc,
    smul_mul_assoc, hI, zero_mul, smul_zero]

/-- **[BDeSS08b, Lemma 5]**: the `l`-representation `a ↦ s a` of `GL~(n)` keeps the homogeneous
parts `ℝSₙᵏ = ℝΛₙ'ᵏ I` of the spinor space: `s a I = (±λ)⁻¹ (s a s̄) I`. -/
theorem glSpin_mul_mem_realSpinorPart {s : (CliffordAlgebra (sigQuadraticForm n n))ˣ}
    (hs : s ∈ glSpin n) (k : ℕ) {x : ℂ₂ₙ} (hx : x ∈ realSpinorPart k) :
    sigToComplex (s : SigCliffordAlgebra n n) * x ∈ realSpinorPart k := by
  obtain ⟨ε, lam, hε, hlam, hstar, -, -, -, -, -⟩ := glSpin_star_mul_hermIdem hs
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨((ε * lam)⁻¹ : ℝ) • hRep (s : SigCliffordAlgebra n n) a,
    Submodule.smul_mem _ _ (glSpin_conj_mem_realBlade_wittDagger hs k ha), ?_⟩
  have hεl : (ε * lam : ℝ) ≠ 0 := mul_ne_zero (fun h => by simp [h] at hε) hlam
  simp only [LinearMap.mulRight_apply, hRep, smul_mul_assoc, mul_assoc, hstar, mul_smul_comm,
    smul_smul, ← real_smul_eq_complex_smul]
  rw [inv_mul_cancel₀ hεl, one_smul]

end CliffordAnalysis
