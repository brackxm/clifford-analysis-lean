/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.SymplecticWeylTwoRow
public import ClassicalAnalysis.DiracWeyl.SymplecticHarmonic

/-!
# Highest weight vectors of `H^S_{a,b}` and `H^{S†}_{a,b}`

The proof of [BDeSELS14b, Theorems 1–2] identifies the symplectic harmonics
`H^S_{a,b} = H_{a,b} ∩ ker 𝓔` (`a ≥ b`) and `H^{S†}_{a,b} = H_{a,b} ∩ ker 𝓔†` (`a ≤ b`) with the
irreducible `𝔰𝔭_{2p}(ℂ)`-modules `(a, b)_s`, `(b, a)_s` by comparing a branching rule with a
Fischer decomposition; it does not write down a highest weight vector. Here we construct one
(our construction, not the paper's): with `w = z₁z̄₄ − z₃z̄₂` (`sympHwW`),

* `z₁^{a−b} w^b` (`sympHwVec`, `a ≥ b`) lies in `H_{a,b}`, is killed by `𝓔` and by the raising
  operators of `𝔰𝔭_{2p}(ℂ)`, is nonzero, and has weight `(a, b, 0, …, 0)`
  (`sympHwVec_isHighestWeight`);
* `z̄₂^{b−a} w^a` (`sympHwVecDagger`, `a ≤ b`) lies in `H_{a,b}`, is killed by `𝓔†` and the
  raising operators, is nonzero, and has weight `(b, a, 0, …, 0)`
  (`sympHwVecDagger_isHighestWeight`);
* for `p = 1` as well: `z₁^a ∈ H_{a,0}` of weight `(a, 0, …)` and `z̄₂^b ∈ H_{0,b}` of weight
  `(b, 0, …)` (`zOdd_pow_isHighestWeight`, `zbEven_pow_isHighestWeight`).

Harmonicity comes from `hzLapOp_eq_zero_of_mem_supported`: a polynomial in the variables
`z_{2k−1}`, `z̄_{2k}` only, none of which pairs `zⱼ` with `z̄ⱼ`, is killed by `Δ`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

/-! ## Polynomials not pairing `zⱼ` with `z̄ⱼ` are harmonic -/

section Supported

variable {σ : Type*} {s : Set σ}

/-- `∂ᵢ` keeps the polynomials in the variables of `s`. -/
private theorem pderiv_mem_supported (i : σ) {f : MvPolynomial σ ℂ} (hf : f ∈ supported ℂ s) :
    pderiv i f ∈ supported ℂ s := by
  classical
  rw [supported_eq_adjoin_X] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨k, -, rfl⟩ := hx
    rw [pderiv_X]
    by_cases h : k = i
    · subst h; simp
    · rw [Pi.single_eq_of_ne h]; exact Subalgebra.zero_mem _
  | algebraMap r => rw [← C_eq_algebraMap, pderiv_C]; exact Subalgebra.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx' hy) (Subalgebra.mul_mem _ hy' hx)

/-- A polynomial in the variables `zⱼ`, `z̄ₖ` of `s`, where `s` never holds both `zⱼ` and `z̄ⱼ`,
is killed by `Δ/4 = ∑ⱼ ∂_{z̄ⱼ}∂_{zⱼ}`. -/
theorem hzLapOp_eq_zero_of_mem_supported {n : ℕ} {s : Set (Fin (n + n))}
    (hs : ∀ j, Fin.castAdd n j ∈ s → Fin.natAdd n j ∉ s) {f : HZPoly n}
    (hf : f ∈ supported ℂ s) : hzLapOp n f = 0 := by
  simp only [hzLapOp, LinearMap.sum_apply, mul_apply_eq_comp, zVarDer_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : Fin.castAdd n j ∈ s
  · exact pderiv_eq_zero_of_notMem_vars fun h =>
      hs j hj ((mem_supported.1 (pderiv_mem_supported _ hf)) h)
  · rw [pderiv_eq_zero_of_notMem_vars fun h => hj ((mem_supported.1 hf) h), map_zero]

end Supported

/-! ## Eigenvectors of derivations -/

section Eigen

variable {σ : Type*} {D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)}
  {f g : MvPolynomial σ ℂ} {c d : ℂ}

private theorem der_pow_eigen (hf : D f = c • f) (m : ℕ) : D (f ^ m) = ((m : ℂ) * c) • f ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, ih, hf]
    simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_add, map_natCast, map_one,
      Nat.cast_succ]
    ring

private theorem der_pow_mul_eigen (hf : D f = c • f) (hg : D g = d • g) (m k : ℕ) :
    D (f ^ m * g ^ k) = ((m : ℂ) * c + k * d) • (f ^ m * g ^ k) := by
  rw [Derivation.leibniz, der_pow_eigen hf, der_pow_eigen hg]
  simp only [smul_eq_mul, Algebra.smul_def, map_mul, map_add]
  ring

private theorem der_pow_mul_zero (hf : D f = 0) (hg : D g = 0) (m k : ℕ) : D (f ^ m * g ^ k) = 0 := by
  rw [der_pow_mul_eigen (c := 0) (d := 0) (by rw [hf, zero_smul]) (by rw [hg, zero_smul])]
  simp

private theorem der_mul_eigen (hf : D f = c • f) (hg : D g = d • g) :
    D (f * g) = (c + d) • (f * g) := by
  rw [Derivation.leibniz, hf, hg]
  simp only [smul_eq_mul, Algebra.smul_def, map_add]
  ring

end Eigen

/-! ## The vectors -/

section Vec

variable {p : ℕ}

/-- The variables `z_{2k−1}`, `z̄_{2k}`. -/
private def oddBarEven (p : ℕ) : Set (Fin (p + p + (p + p))) := Set.range zOdd ∪ Set.range zbEven

private theorem oddBarEven_pairs (j : Fin (p + p)) :
    Fin.castAdd (p + p) j ∈ oddBarEven p → Fin.natAdd (p + p) j ∉ oddBarEven p := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · intro _
    change zbOdd k ∉ oddBarEven p
    simp [oddBarEven]
  · change zEven k ∈ oddBarEven p → _
    simp [oddBarEven]

private theorem X_zOdd_mem (k : Fin p) : (X (zOdd k) : HZPoly (p + p)) ∈ supported ℂ (oddBarEven p) :=
  (X_mem_supported (R := ℂ)).2 (Or.inl ⟨k, rfl⟩)

private theorem X_zbEven_mem (k : Fin p) :
    (X (zbEven k) : HZPoly (p + p)) ∈ supported ℂ (oddBarEven p) :=
  (X_mem_supported (R := ℂ)).2 (Or.inr ⟨k, rfl⟩)

private theorem X_zOdd_mem_hzBihom (k : Fin p) : (X (zOdd k) : HZPoly (p + p)) ∈ hzBihom (p + p) 1 0 :=
  X_castAdd_mem_hzBihom _

private theorem X_zbEven_mem_hzBihom (k : Fin p) :
    (X (zbEven k) : HZPoly (p + p)) ∈ hzBihom (p + p) 0 1 :=
  X_natAdd_mem_hzBihom _

private theorem mem_hzBihom_of_eq {n a b a' b' : ℕ} {f : HZPoly n} (hf : f ∈ hzBihom n a b)
    (ha : a = a') (hb : b = b') : f ∈ hzBihom n a' b' := by
  subst ha hb; exact hf

/-- Membership in `H_{a,b}` from bidegree and harmonicity. -/
private theorem mem_sympHarm_of {a b : ℕ} {f : HZPoly (p + p)} (h1 : f ∈ hzBihom (p + p) a b)
    (h2 : f ∈ supported ℂ (oddBarEven p)) : f ∈ sympHarm p a b := by
  rw [mem_sympHarm, sympPoly_natCast]
  exact ⟨h1, hzLapOp_eq_zero_of_mem_supported oddBarEven_pairs h2⟩

variable (q : ℕ)

/-- `w = z₁z̄₄ − z₃z̄₂`, in the paper's numbering (`z₁ = z_{2·1−1}`, `z̄₄ = z̄_{2·2}`, …). -/
def sympHwW : HZPoly (q + 2 + (q + 2)) :=
  X (zOdd 0) * X (zbEven 1) - X (zOdd 1) * X (zbEven 0)

/-- **`z₁^{a−b} w^b`**, the highest weight vector of `H^S_{a,b}` (`a ≥ b`) in the proof of
[BDeSELS14b, Theorem 1]; the paper does not write it down, this is our construction. -/
def sympHwVec (a b : ℕ) : HZPoly (q + 2 + (q + 2)) := X (zOdd 0) ^ (a - b) * sympHwW q ^ b

/-- **`z̄₂^{b−a} w^a`**, the highest weight vector of `H^{S†}_{a,b}` (`a ≤ b`) in the proof of
[BDeSELS14b, Theorem 2]; the paper does not write it down, this is our construction. -/
def sympHwVecDagger (a b : ℕ) : HZPoly (q + 2 + (q + 2)) := X (zbEven 0) ^ (b - a) * sympHwW q ^ a

private theorem sympHwW_mem_supported : sympHwW q ∈ supported ℂ (oddBarEven (q + 2)) :=
  Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (X_zOdd_mem _) (X_zbEven_mem _))
    (Subalgebra.mul_mem _ (X_zOdd_mem _) (X_zbEven_mem _))

private theorem sympHwW_mem_hzBihom : sympHwW q ∈ hzBihom (q + 2 + (q + 2)) 1 1 :=
  sub_mem (mem_hzBihom_of_eq (mul_mem_hzBihom (X_zOdd_mem_hzBihom _) (X_zbEven_mem_hzBihom _)) rfl rfl)
    (mem_hzBihom_of_eq (mul_mem_hzBihom (X_zOdd_mem_hzBihom _) (X_zbEven_mem_hzBihom _)) rfl rfl)

/-- The point `z₁ = z̄₄ = 1`, other variables `0`. -/
private def evalPt : Fin (q + 2 + (q + 2) + (q + 2 + (q + 2))) → ℂ :=
  fun i => if i = zOdd 0 ∨ i = zbEven 1 ∨ i = zbEven 0 then 1 else 0

private theorem eval_sympHwW : eval (evalPt q) (sympHwW q) = 1 := by
  simp [sympHwW, evalPt]


end Vec

/-! ## The operators on the generators -/

section Gen

variable {p : ℕ}

private theorem cartan_zOdd (j k : Fin p) :
    sympSpCartanDer j (X (zOdd k)) = (if j = k then (1 : ℂ) else 0) • X (zOdd k) := by
  rcases eq_or_ne j k with rfl | h <;> simp [sympSpCartanDer, hzVecField_X, *]

private theorem cartan_zbEven (j k : Fin p) :
    sympSpCartanDer j (X (zbEven k)) = (if j = k then (1 : ℂ) else 0) • X (zbEven k) := by
  rcases eq_or_ne j k with rfl | h <;> simp [sympSpCartanDer, hzVecField_X, *]

private theorem long_zOdd (j k : Fin p) : sympSpRootLongDer j (X (zOdd k)) = 0 := by
  simp [sympSpRootLongDer, hzVecField_X]

private theorem long_zbEven (j k : Fin p) : sympSpRootLongDer j (X (zbEven k)) = 0 := by
  simp [sympSpRootLongDer, hzVecField_X]

private theorem sum_zOdd (j k i : Fin p) : sympSpRootSumDer j k (X (zOdd i)) = 0 := by
  simp [sympSpRootSumDer, hzVecField_X]

private theorem sum_zbEven (j k i : Fin p) : sympSpRootSumDer j k (X (zbEven i)) = 0 := by
  simp [sympSpRootSumDer, hzVecField_X]

private theorem diff_zOdd (j k i : Fin p) :
    sympSpRootDiffDer j k (X (zOdd i)) = if k = i then -X (zOdd j) else 0 := by
  rcases eq_or_ne k i with rfl | h <;> simp [sympSpRootDiffDer, hzVecField_X, *]

private theorem diff_zbEven (j k i : Fin p) :
    sympSpRootDiffDer j k (X (zbEven i)) = if k = i then -X (zbEven j) else 0 := by
  rcases eq_or_ne k i with rfl | h <;> simp [sympSpRootDiffDer, hzVecField_X, *]

/-- The raising derivations kill `z₁` and `z̄₂`. -/
private theorem raising_gens [NeZero p] {D : Derivation ℂ (HZPoly (p + p)) (HZPoly (p + p))}
    (hD : D ∈ Set.range sympSpRootLongDer ∪ {D | ∃ j k, j < k ∧ D = sympSpRootDiffDer j k} ∪
      {D | ∃ j k, j < k ∧ D = sympSpRootSumDer j k}) :
    D (X (zOdd 0)) = 0 ∧ D (X (zbEven 0)) = 0 := by
  rcases hD with ((⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩)
  · exact ⟨long_zOdd _ _, long_zbEven _ _⟩
  · have hk : k ≠ 0 := ((Fin.zero_le j).trans_lt hjk).ne'
    simp [diff_zOdd, diff_zbEven, hk]
  · exact ⟨sum_zOdd _ _ _, sum_zbEven _ _ _⟩

variable (q : ℕ)

private theorem sympEDer_sympHwW : sympEDer (q + 2) (sympHwW q) = 0 := by
  simp [sympHwW, Derivation.leibniz]
  ring

private theorem sympEDaggerDer_sympHwW : sympEDaggerDer (q + 2) (sympHwW q) = 0 := by
  simp [sympHwW, Derivation.leibniz]
  ring

private theorem cartan_sympHwW (j : Fin (q + 2)) :
    sympSpCartanDer j (sympHwW q) =
      ((if j = 0 then (1 : ℂ) else 0) + (if j = 1 then 1 else 0)) • sympHwW q := by
  rw [sympHwW, map_sub, der_mul_eigen (cartan_zOdd _ _) (cartan_zbEven _ _),
    der_mul_eigen (cartan_zOdd _ _) (cartan_zbEven _ _), smul_sub, add_comm (ite (j = 1) _ _)]

private theorem raising_sympHwW {D : Derivation ℂ (HZPoly (q + 2 + (q + 2))) (HZPoly (q + 2 + (q + 2)))}
    (hD : D ∈ Set.range sympSpRootLongDer ∪ {D | ∃ j k, j < k ∧ D = sympSpRootDiffDer j k} ∪
      {D | ∃ j k, j < k ∧ D = sympSpRootSumDer j k}) :
    D (sympHwW q) = 0 := by
  rcases hD with ((⟨j, rfl⟩ | ⟨j, k, hjk, rfl⟩) | ⟨j, k, hjk, rfl⟩)
  · simp [sympHwW, Derivation.leibniz, long_zOdd, long_zbEven]
  · have hk : k ≠ 0 := ((Fin.zero_le j).trans_lt hjk).ne'
    rcases eq_or_ne k 1 with rfl | hk1
    · have hj : j = 0 := by
        rw [Fin.lt_def] at hjk; ext; simp at hjk ⊢; omega
      subst hj
      simp [sympHwW, Derivation.leibniz, diff_zOdd, diff_zbEven, hk]
      ring
    · simp [sympHwW, Derivation.leibniz, diff_zOdd, diff_zbEven, hk, hk1]
  · simp [sympHwW, Derivation.leibniz, sum_zOdd, sum_zbEven]

end Gen

/-! ## The highest weight vectors -/

section Main

variable (q : ℕ) {a b : ℕ}

private theorem raising_apply {p : ℕ} {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpRaising p)
    {f : HZPoly (p + p)}
    (h : ∀ D ∈ Set.range sympSpRootLongDer ∪ {D | ∃ j k, j < k ∧ D = sympSpRootDiffDer j k} ∪
      {D | ∃ j k, j < k ∧ D = sympSpRootSumDer j k}, D f = 0) : g f = 0 := by
  obtain ⟨D, hD, rfl⟩ := hg
  exact h D hD

/-- `z₁^{a−b} w^b ∈ H_{a,b}` for `a ≥ b`. -/
private theorem sympHwVec_mem_sympHarm (hba : b ≤ a) : sympHwVec q a b ∈ sympHarm (q + 2) a b :=
  mem_sympHarm_of (mem_hzBihom_of_eq (mul_mem_hzBihom (pow_mem_hzBihom (X_zOdd_mem_hzBihom _) _)
      (pow_mem_hzBihom (sympHwW_mem_hzBihom q) _)) (by simp; omega) (by simp))
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_zOdd_mem _) _)
      (Subalgebra.pow_mem _ (sympHwW_mem_supported q) _))

/-- `𝓔 (z₁^{a−b} w^b) = 0`. -/
private theorem sympE_sympHwVec : sympE (q + 2) (sympHwVec q a b) = 0 :=
  der_pow_mul_zero (sympEDer_zOdd _) (sympEDer_sympHwW q) _ _

/-- `z₁^{a−b} w^b ≠ 0`. -/
private theorem sympHwVec_ne_zero : sympHwVec q a b ≠ 0 := fun h => by
  have := congrArg (eval (evalPt q)) h
  simp [sympHwVec, eval_sympHwW] at this
  simp [evalPt] at this

/-- `z₁^{a−b} w^b` has weight `(a, b, 0, …, 0)` for `a ≥ b`. -/
private theorem sympSpCartan_sympHwVec (hba : b ≤ a) (j : Fin (q + 2)) :
    sympSpCartan j (sympHwVec q a b) = (spTwoRowWeight (q + 2) a b j : ℂ) • sympHwVec q a b := by
  change sympSpCartanDer j _ = _
  rw [sympHwVec, der_pow_mul_eigen (cartan_zOdd _ _) (cartan_sympHwW q j)]
  congr 1
  rw [Nat.cast_sub hba]
  rcases eq_or_ne j 0 with rfl | h0
  · simp [spTwoRowWeight]
  rcases eq_or_ne j 1 with rfl | h1
  · simp [spTwoRowWeight]
  have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have h1' : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
  simp [spTwoRowWeight, h0, h1, h0', h1']

/-- The raising operators of `𝔰𝔭_{2p}(ℂ)` kill `z₁^{a−b} w^b`. -/
private theorem sympSpRaising_sympHwVec {g : Module.End ℂ (HZPoly (q + 2 + (q + 2)))}
    (hg : g ∈ sympSpRaising (q + 2)) : g (sympHwVec q a b) = 0 :=
  raising_apply hg fun _ hD =>
    der_pow_mul_zero (raising_gens hD).1 (raising_sympHwW q hD) _ _

/-- **The highest weight vector of `H^S_{a,b}`** (`a ≥ b`, `p ≥ 2`) in the proof of
[BDeSELS14b, Theorem 1] (the paper does not write it down; this is our construction):
`z₁^{a−b} w^b`, `w = z₁z̄₄ − z₃z̄₂`, lies in `H_{a,b}`, is killed by `𝓔` (so lies in `H^S_{a,b}`),
is nonzero, has weight `(a, b, 0, …, 0)` for the Cartan elements and is killed by the raising
operators of `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympHwVec_isHighestWeight (hba : b ≤ a) :
    sympHwVec q a b ∈ sympHarm (q + 2) a b ∧ sympE (q + 2) (sympHwVec q a b) = 0 ∧
      sympHwVec q a b ≠ 0 ∧
      (∀ j, sympSpCartan j (sympHwVec q a b) =
        (spTwoRowWeight (q + 2) a b j : ℂ) • sympHwVec q a b) ∧
      ∀ g ∈ sympSpRaising (q + 2), g (sympHwVec q a b) = 0 :=
  ⟨sympHwVec_mem_sympHarm q hba, sympE_sympHwVec q, sympHwVec_ne_zero q,
    sympSpCartan_sympHwVec q hba, fun _ hg => sympSpRaising_sympHwVec q hg⟩

/-- `z̄₂^{b−a} w^a ∈ H_{a,b}` for `a ≤ b`. -/
private theorem sympHwVecDagger_mem_sympHarm (hab : a ≤ b) :
    sympHwVecDagger q a b ∈ sympHarm (q + 2) a b :=
  mem_sympHarm_of (mem_hzBihom_of_eq (mul_mem_hzBihom (pow_mem_hzBihom (X_zbEven_mem_hzBihom _) _)
      (pow_mem_hzBihom (sympHwW_mem_hzBihom q) _)) (by simp) (by simp; omega))
    (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (X_zbEven_mem _) _)
      (Subalgebra.pow_mem _ (sympHwW_mem_supported q) _))

/-- `𝓔† (z̄₂^{b−a} w^a) = 0`. -/
private theorem sympEDagger_sympHwVecDagger : sympEDagger (q + 2) (sympHwVecDagger q a b) = 0 :=
  der_pow_mul_zero (sympEDaggerDer_zbEven _) (sympEDaggerDer_sympHwW q) _ _

/-- `z̄₂^{b−a} w^a ≠ 0`. -/
private theorem sympHwVecDagger_ne_zero : sympHwVecDagger q a b ≠ 0 := fun h => by
  have := congrArg (eval (evalPt q)) h
  simp [sympHwVecDagger, eval_sympHwW] at this
  simp [evalPt] at this

/-- `z̄₂^{b−a} w^a` has weight `(b, a, 0, …, 0)` for `a ≤ b`. -/
private theorem sympSpCartan_sympHwVecDagger (hab : a ≤ b) (j : Fin (q + 2)) :
    sympSpCartan j (sympHwVecDagger q a b) =
      (spTwoRowWeight (q + 2) b a j : ℂ) • sympHwVecDagger q a b := by
  change sympSpCartanDer j _ = _
  rw [sympHwVecDagger, der_pow_mul_eigen (cartan_zbEven _ _) (cartan_sympHwW q j)]
  congr 1
  rw [Nat.cast_sub hab]
  rcases eq_or_ne j 0 with rfl | h0
  · simp [spTwoRowWeight]
  rcases eq_or_ne j 1 with rfl | h1
  · simp [spTwoRowWeight]
  have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
  have h1' : j.val ≠ 1 := fun h => h1 (Fin.ext (by simpa using h))
  simp [spTwoRowWeight, h0, h1, h0', h1']

/-- The raising operators of `𝔰𝔭_{2p}(ℂ)` kill `z̄₂^{b−a} w^a`. -/
private theorem sympSpRaising_sympHwVecDagger {g : Module.End ℂ (HZPoly (q + 2 + (q + 2)))}
    (hg : g ∈ sympSpRaising (q + 2)) : g (sympHwVecDagger q a b) = 0 :=
  raising_apply hg fun _ hD =>
    der_pow_mul_zero (raising_gens hD).2 (raising_sympHwW q hD) _ _

/-- **The highest weight vector of `H^{S†}_{a,b}`** (`a ≤ b`, `p ≥ 2`) in the proof of
[BDeSELS14b, Theorem 2] (the paper does not write it down; this is our construction):
`z̄₂^{b−a} w^a`, `w = z₁z̄₄ − z₃z̄₂`, lies in `H_{a,b}`, is killed by `𝓔†` (so lies in
`H^{S†}_{a,b}`), is nonzero, has weight `(b, a, 0, …, 0)` and is killed by the raising operators
of `𝔰𝔭_{2p}(ℂ)`. -/
theorem sympHwVecDagger_isHighestWeight (hab : a ≤ b) :
    sympHwVecDagger q a b ∈ sympHarm (q + 2) a b ∧
      sympEDagger (q + 2) (sympHwVecDagger q a b) = 0 ∧ sympHwVecDagger q a b ≠ 0 ∧
      (∀ j, sympSpCartan j (sympHwVecDagger q a b) =
        (spTwoRowWeight (q + 2) b a j : ℂ) • sympHwVecDagger q a b) ∧
      ∀ g ∈ sympSpRaising (q + 2), g (sympHwVecDagger q a b) = 0 :=
  ⟨sympHwVecDagger_mem_sympHarm q hab, sympEDagger_sympHwVecDagger q, sympHwVecDagger_ne_zero q,
    sympSpCartan_sympHwVecDagger q hab, fun _ hg => sympSpRaising_sympHwVecDagger q hg⟩

/-- **The highest weight vector of `H^S_{a,0} = H_{a,0}`** (`p ≥ 1`) in the proof of
[BDeSELS14b, Theorem 1] (our construction): `z₁^a` lies in `H_{a,0}`, is killed by `𝓔`, is
nonzero, has weight `(a, 0, …, 0)` and is killed by the raising operators of `𝔰𝔭_{2p}(ℂ)`. -/
theorem zOdd_pow_isHighestWeight (a : ℕ) :
    (X (zOdd 0) ^ a : HZPoly (q + 1 + (q + 1))) ∈ sympHarm (q + 1) a 0 ∧
      sympE (q + 1) (X (zOdd 0) ^ a) = 0 ∧ (X (zOdd 0) ^ a : HZPoly (q + 1 + (q + 1))) ≠ 0 ∧
      (∀ j, sympSpCartan j (X (zOdd 0) ^ a : HZPoly (q + 1 + (q + 1))) =
        (spTwoRowWeight (q + 1) a 0 j : ℂ) • X (zOdd 0) ^ a) ∧
      ∀ g ∈ sympSpRaising (q + 1), g (X (zOdd 0) ^ a : HZPoly (q + 1 + (q + 1))) = 0 := by
  refine ⟨?_, ?_, pow_ne_zero _ (X_ne_zero _), fun j => ?_, fun g hg => ?_⟩
  · simpa using mem_sympHarm_of (b := 0)
      (mem_hzBihom_of_eq (pow_mem_hzBihom (X_zOdd_mem_hzBihom (0 : Fin (q + 1))) a) (by simp)
        (by simp)) (Subalgebra.pow_mem _ (X_zOdd_mem _) _)
  · change sympEDer _ _ = 0
    rw [Derivation.leibniz_pow, sympEDer_zOdd, smul_zero, smul_zero]
  · change sympSpCartanDer j _ = _
    rw [der_pow_eigen (cartan_zOdd _ _)]
    congr 1
    rcases eq_or_ne j 0 with rfl | h0
    · simp [spTwoRowWeight]
    have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
    simp [spTwoRowWeight, h0, h0']
  · refine raising_apply hg fun _ hD => ?_
    rw [Derivation.leibniz_pow, (raising_gens hD).1, smul_zero, smul_zero]

/-- **The highest weight vector of `H^{S†}_{0,b} = H_{0,b}`** (`p ≥ 1`) in the proof of
[BDeSELS14b, Theorem 2] (our construction): `z̄₂^b` lies in `H_{0,b}`, is killed by `𝓔†`, is
nonzero, has weight `(b, 0, …, 0)` and is killed by the raising operators of `𝔰𝔭_{2p}(ℂ)`. -/
theorem zbEven_pow_isHighestWeight (b : ℕ) :
    (X (zbEven 0) ^ b : HZPoly (q + 1 + (q + 1))) ∈ sympHarm (q + 1) 0 b ∧
      sympEDagger (q + 1) (X (zbEven 0) ^ b) = 0 ∧
      (X (zbEven 0) ^ b : HZPoly (q + 1 + (q + 1))) ≠ 0 ∧
      (∀ j, sympSpCartan j (X (zbEven 0) ^ b : HZPoly (q + 1 + (q + 1))) =
        (spTwoRowWeight (q + 1) b 0 j : ℂ) • X (zbEven 0) ^ b) ∧
      ∀ g ∈ sympSpRaising (q + 1), g (X (zbEven 0) ^ b : HZPoly (q + 1 + (q + 1))) = 0 := by
  refine ⟨?_, ?_, pow_ne_zero _ (X_ne_zero _), fun j => ?_, fun g hg => ?_⟩
  · simpa using mem_sympHarm_of (a := 0)
      (mem_hzBihom_of_eq (pow_mem_hzBihom (X_zbEven_mem_hzBihom (0 : Fin (q + 1))) b) (by simp)
        (by simp)) (Subalgebra.pow_mem _ (X_zbEven_mem _) _)
  · change sympEDaggerDer _ _ = 0
    rw [Derivation.leibniz_pow, sympEDaggerDer_zbEven, smul_zero, smul_zero]
  · change sympSpCartanDer j _ = _
    rw [der_pow_eigen (cartan_zbEven _ _)]
    congr 1
    rcases eq_or_ne j 0 with rfl | h0
    · simp [spTwoRowWeight]
    have h0' : j.val ≠ 0 := fun h => h0 (Fin.ext h)
    simp [spTwoRowWeight, h0, h0']
  · refine raising_apply hg fun _ hD => ?_
    rw [Derivation.leibniz_pow, (raising_gens hD).2, smul_zero, smul_zero]

end Main

end ClassicalAnalysis
