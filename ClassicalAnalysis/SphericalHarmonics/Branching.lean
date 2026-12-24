/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SphericalHarmonics.EmbeddingFactor

/-!
# The branching of the spherical harmonics `H_k(ℝ^m) = ⨁_{j ≤ k} F^{(k−j)}_{m,j} H_j(ℝ^{m−1})`

[BDeSL12, (1)–(2), p. 305]: for `m = n + 1`, the last coordinate `x_m = X (Fin.last n)` and the
harmonics of the first `n` coordinates lifted by `rename Fin.castSucc`,

`H_k(ℝ^m) = ⨁_{j=0}^k F^{(k−j)}_{m,j} H_j(ℝ^{m−1})`,

with the embedding factors `F^{(s)}_{m,j}` = `harmonicEmbeddingFactor 𝕜 n j s`.

* `harmonicEmbeddingFactor_mul_rename_mem` — the summands: `F^{(s)}_{m,j} h ∈ H_{s+j}(ℝ^m)` for
  `h ∈ H_j(ℝ^{m−1})`. For `T_{a,l} = |x|^{2l} x_m^a h`,
  `Δ T_{a,l} = a(a − 1) T_{a−2,l} + 2l(n + 2a + 2j + 2l − 1) T_{a,l−1}`, and the Gegenbauer
  coefficients `c_l` of index `μ = (n − 1)/2 + j` satisfy
  `c_l (s − 2l)(s − 2l − 1) + 4(l + 1)(μ + s − l − 1) c_{l+1} = 0`
  (`gegenbauerCoeff_embedding_step`), so the terms cancel in pairs;
* `pderiv_last_harmonicEmbeddingFactor_mul_rename` — `∂_{x_m}(F^{(s+1)}_{m,j} h) = (s + 1 + j) F^{(s)}_{m,j} h`
  (the Appell property);
* `branching_eq_zero` — the sum is direct: `∑_j F^{(k−j)}_{m,j} h_j = 0` forces every `h_j = 0`,
  by induction on `k` through `∂_{x_m}` (for any polynomials `h_j` of the first `n` coordinates);
* `exists_branching` — the display of [BDeSL12, p. 305]: every `P ∈ H_k(ℝ^m)` is
  `P_k + F^{(1)}_{m,k−1} P_{k−1} + ⋯ + F^{(k)}_{m,0} P_0` with `P_j ∈ H_j(ℝ^{m−1})`, by induction on
  `k`: `∂_{x_m} P ∈ H_{k−1}(ℝ^m)` has such a form, the Appell property integrates it, and a
  harmonic polynomial free of `x_m` is the lift of an element of `H_k(ℝ^{m−1})`
  (`exists_rename_castSucc_of_pderiv_last_eq_zero`). No dimension count is needed;
* `branchingSummand`, `iSupIndep_branchingSummand`, `iSup_branchingSummand`, `branchingEquiv` —
  the decomposition as independent submodules with supremum `H_k(ℝ^m)`, and as a linear
  equivalence `∏_{j ≤ k} H_j(ℝ^{m−1}) ≃ H_k(ℝ^m)`; `finrank_harmonicSubmodule_succ_eq_sum`:
  `dim H_k(ℝ^m) = ∑_{j ≤ k} dim H_j(ℝ^{m−1})`.

The factors are normalized only for `m − 2 + 2j > 0`; the results that use the Appell property are
stated for `m ≥ 3` (`2 ≤ n`), the range of [BDeSL12], whose recursion starts at `m = 3`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

open Finset MvPolynomial

section CommRing

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

/-- `∂_{x_m}` kills the polynomials of the first `n` coordinates. -/
private theorem pderiv_last_rename_castSucc (p : MvPolynomial (Fin n) 𝕜) :
    pderiv (Fin.last n) (rename Fin.castSucc p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i h =>
    rw [map_mul, rename_X, Derivation.leibniz, h, pderiv_X, Pi.single_apply,
      ite_eq_right (Fin.castSucc_ne_last i)]
    simp

/-- The Laplacian commutes with the lift `ℝ^{m−1} → ℝ^m`. -/
private theorem polyLaplacian_rename_castSucc (p : MvPolynomial (Fin n) 𝕜) :
    polyLaplacian 𝕜 (n + 1) (rename Fin.castSucc p) = rename Fin.castSucc (polyLaplacian 𝕜 n p) := by
  rw [polyLaplacian_apply, polyLaplacian_apply, Fin.sum_univ_castSucc, pderiv_last_rename_castSucc,
    map_zero, add_zero, map_sum]
  simp only [pderiv_rename (Fin.castSucc_injective n)]

/-- The product rule `Δ(fg) = (Δf) g + 2 ∑_a ∂_a f ∂_a g + f Δg`. -/
private theorem polyLaplacian_mul {N : ℕ} (f g : MvPolynomial (Fin N) 𝕜) :
    polyLaplacian 𝕜 N (f * g) = polyLaplacian 𝕜 N f * g + 2 * ∑ a, pderiv a f * pderiv a g +
      f * polyLaplacian 𝕜 N g := by
  simp only [polyLaplacian_apply, Derivation.leibniz, map_add, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `Δ(|x|^{2(l+1)} q) = |x|^{2(l+1)} Δq + 2(l + 1)(N + 2d + 2l) |x|^{2l} q` for `q ∈ P_d`. -/
private theorem polyLaplacian_polyRadiusSq_pow_succ_mul {N d : ℕ} {q : MvPolynomial (Fin N) 𝕜}
    (hq : q.IsHomogeneous d) (l : ℕ) :
    polyLaplacian 𝕜 N (polyRadiusSq 𝕜 N ^ (l + 1) * q) =
      polyRadiusSq 𝕜 N ^ (l + 1) * polyLaplacian 𝕜 N q +
        ((2 * (l + 1) * (N + 2 * d + 2 * l) : ℕ) : MvPolynomial (Fin N) 𝕜) *
          (polyRadiusSq 𝕜 N ^ l * q) := by
  induction l with
  | zero =>
    rw [pow_one, polyLaplacian_polyRadiusSq_mul hq, smul_eq_C_mul, map_natCast]
    push_cast
    ring
  | succ l ih =>
    have hd := polyRadiusSq_pow_mul_isHomogeneous (𝕜 := 𝕜) (l + 1) hq
    rw [pow_succ', mul_assoc, polyLaplacian_polyRadiusSq_mul hd, ih, smul_eq_C_mul, map_natCast]
    push_cast
    ring

/-- `Δ(x_m^a h) = a(a − 1) x_m^{a−2} h` for `h` harmonic in the first `n` coordinates. -/
private theorem polyLaplacian_X_last_pow_mul_rename {h : MvPolynomial (Fin n) 𝕜}
    (hh : polyLaplacian 𝕜 n h = 0) (a : ℕ) :
    polyLaplacian 𝕜 (n + 1) (X (Fin.last n) ^ a * rename Fin.castSucc h) =
      ((a * (a - 1) : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) *
        (X (Fin.last n) ^ (a - 2) * rename Fin.castSucc h) := by
  rw [polyLaplacian_mul, polyLaplacian_rename_castSucc, hh, map_zero, mul_zero, add_zero]
  have hcross : ∑ b, pderiv b (X (Fin.last n) ^ a) * pderiv b (rename Fin.castSucc h) =
      (0 : MvPolynomial (Fin (n + 1)) 𝕜) := by
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = Fin.last n
    · subst hb; rw [pderiv_last_rename_castSucc, mul_zero]
    · rw [pderiv_pow, pderiv_X, Pi.single_apply, ite_eq_right (Ne.symm hb)]
      simp
  have hlap : polyLaplacian 𝕜 (n + 1) (X (Fin.last n) ^ a) =
      ((a * (a - 1) : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) * X (Fin.last n) ^ (a - 2) := by
    rw [polyLaplacian_apply, Finset.sum_eq_single (Fin.last n)]
    · rw [pderiv_pow, pderiv_X_self, mul_one, pderiv_mul, pderiv_pow, pderiv_X_self, mul_one]
      simp only [← map_natCast (C (σ := Fin (n + 1))) a, pderiv_C]
      rw [Nat.sub_sub, map_natCast]
      push_cast
      ring
    · intro b _ hb
      rw [pderiv_pow, pderiv_X, Pi.single_apply, ite_eq_right (Ne.symm hb)]
      simp
    · simp
  rw [hcross, hlap]
  ring

end CommRing

section Harmonic

variable {𝕜 : Type*} [CommRing 𝕜] {n : ℕ}

private theorem sum_range_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (s : ℕ) (hf : f s = 0) :
    ∑ l ∈ range s, f (l + 1) + f 0 = ∑ l ∈ range s, f l := by
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, hf, add_zero]

/-- `T_{a,l} = |x|^{2l} x_m^a h`. -/
private def bT (h : MvPolynomial (Fin n) 𝕜) (a l : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜 :=
  polyRadiusSq 𝕜 (n + 1) ^ l * (X (Fin.last n) ^ a * rename Fin.castSucc h)

private theorem isHomogeneous_X_last_pow_mul_rename {j : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h.IsHomogeneous j) (a : ℕ) :
    (X (Fin.last n) ^ a * rename Fin.castSucc h).IsHomogeneous (a + j) :=
  (isHomogeneous_X_pow _ a).mul (hh.rename_isHomogeneous)

private theorem polyLaplacian_bT_zero {j : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n j) (a : ℕ) :
    polyLaplacian 𝕜 (n + 1) (bT h a 0) =
      ((a * (a - 1) : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) * bT h (a - 2) 0 := by
  simp only [bT, pow_zero, one_mul]
  exact polyLaplacian_X_last_pow_mul_rename ((mem_harmonicSubmodule.1 hh).2) a

private theorem polyLaplacian_bT_succ {j : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n j) (a l : ℕ) :
    polyLaplacian 𝕜 (n + 1) (bT h a (l + 1)) =
      ((a * (a - 1) : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) * bT h (a - 2) (l + 1) +
        ((2 * (l + 1) * (n + 2 * a + 2 * j + 2 * l + 1) : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) *
          bT h a l := by
  rw [mem_harmonicSubmodule] at hh
  simp only [bT]
  rw [polyLaplacian_polyRadiusSq_pow_succ_mul (isHomogeneous_X_last_pow_mul_rename hh.1 a),
    polyLaplacian_X_last_pow_mul_rename hh.2,
    show n + 1 + 2 * (a + j) + 2 * l = n + 2 * a + 2 * j + 2 * l + 1 by ring]
  ring

/-- **The Gegenbauer coefficient step of the embedding factors**: for `μ = (n − 1)/2 + j`,
`c_l (s − 2l)(s − 2l − 1) + 2(l + 1)(n + 2(s − 2l − 2) + 2j + 2l + 1) c_{l+1} = 0`, i.e.
`c_{l+1}/c_l = −(s − 2l)(s − 2l − 1)/(4(l + 1)(μ + s − l − 1))`. -/
theorem gegenbauerCoeff_embedding_step (n j s l : ℕ) :
    gegenbauerCoeff (embeddingIndex n j) s l * (((s - 2 * l) * (s - 2 * l - 1) : ℕ) : ℝ) +
      gegenbauerCoeff (embeddingIndex n j) s (l + 1) *
        ((2 * (l + 1) * (n + 2 * (s - 2 * (l + 1)) + 2 * j + 2 * l + 1) : ℕ) : ℝ) = 0 := by
  rcases le_or_gt (2 * (l + 1)) s with h | h
  · obtain ⟨b, rfl⟩ : ∃ b, s = 2 * l + 2 + b := ⟨s - 2 * (l + 1), by omega⟩
    have h1 : 2 * l ≤ 2 * l + 2 + b := by omega
    have e1 : 2 * l + 2 + b - l = (l + 1 + b) + 1 := by omega
    have e2 : 2 * l + 2 + b - 2 * l = b + 2 := by omega
    have e3 : 2 * l + 2 + b - (l + 1) = l + 1 + b := by omega
    have e4 : 2 * l + 2 + b - 2 * (l + 1) = b := by omega
    have e5 : b + 2 - 1 = b + 1 := by omega
    simp only [gegenbauerCoeff, h, h1, ↓reduceIte, e1, e2, e3, e4, e5]
    rw [ascPochhammer_succ_eval, Nat.factorial_succ l, Nat.factorial_succ (b + 1),
      Nat.factorial_succ b]
    simp only [embeddingIndex]
    push_cast
    field_simp
    ring
  · rw [gegenbauerCoeff_of_lt h, zero_mul, add_zero]
    rcases le_or_gt (2 * l) s with h' | h'
    · have : (s - 2 * l) * (s - 2 * l - 1) = 0 := by
        rcases (show s - 2 * l = 0 ∨ s - 2 * l = 1 by omega) with e | e <;> simp [e]
      rw [this, Nat.cast_zero, mul_zero]
    · rw [gegenbauerCoeff_of_lt h', zero_mul]

variable [Algebra ℝ 𝕜]

/-- `F^{(s)}_{m,j} h = ∑_l N c_l T_{s−2l,l}`. -/
private theorem harmonicEmbeddingFactor_mul_rename_eq (h : MvPolynomial (Fin n) 𝕜) (j s : ℕ) :
    harmonicEmbeddingFactor 𝕜 n j s * rename Fin.castSucc h =
      ∑ l ∈ range (s + 1), algebraMap ℝ 𝕜 (embeddingNorm n j s *
        gegenbauerCoeff (embeddingIndex n j) s l) • bT h (s - 2 * l) l := by
  rw [harmonicEmbeddingFactor, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [smul_eq_C_mul, bT]
  ring

/-- **[BDeSL12, (2), p. 305], the summands**: `F^{(s)}_{m,j} h ∈ H_{s+j}(ℝ^m)` for
`h ∈ H_j(ℝ^{m−1})`, `m = n + 1`, lifted by `rename Fin.castSucc`. -/
theorem harmonicEmbeddingFactor_mul_rename_mem {j : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n j) (s : ℕ) :
    harmonicEmbeddingFactor 𝕜 n j s * rename Fin.castSucc h ∈ harmonicSubmodule 𝕜 (n + 1) (s + j) := by
  refine mem_harmonicSubmodule.2 ⟨(isHomogeneous_harmonicEmbeddingFactor n j s).mul
    (mem_harmonicSubmodule.1 hh).1.rename_isHomogeneous, ?_⟩
  rw [harmonicEmbeddingFactor_mul_rename_eq, map_sum]
  simp only [map_smul]
  rw [Finset.sum_range_succ', polyLaplacian_bT_zero hh]
  simp only [polyLaplacian_bT_succ hh, smul_add, Finset.sum_add_distrib]
  set c : ℕ → 𝕜 := fun l => algebraMap ℝ 𝕜 (embeddingNorm n j s *
    gegenbauerCoeff (embeddingIndex n j) s l) with hc
  rw [add_right_comm, sum_range_shift (fun l => c l • ((((s - 2 * l) * (s - 2 * l - 1) : ℕ) :
    MvPolynomial (Fin (n + 1)) 𝕜) * bT h (s - 2 * l - 2) l)) s
    (by simp [show s - 2 * s = 0 by omega]), ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [show s - 2 * l - 2 = s - 2 * (l + 1) by omega]
  have hcoef : c l * (((s - 2 * l) * (s - 2 * l - 1) : ℕ) : 𝕜) +
      c (l + 1) * ((2 * (l + 1) * (n + 2 * (s - 2 * (l + 1)) + 2 * j + 2 * l + 1) : ℕ) : 𝕜) = 0 := by
    have := congrArg (algebraMap ℝ 𝕜) (gegenbauerCoeff_embedding_step n j s l)
    simp only [hc, map_mul, map_add, map_natCast, map_zero] at this ⊢
    linear_combination algebraMap ℝ 𝕜 (embeddingNorm n j s) * this
  have : ∀ (A B : ℕ) (T : MvPolynomial (Fin (n + 1)) 𝕜), c l • ((A : MvPolynomial (Fin (n + 1)) 𝕜) * T) +
      c (l + 1) • ((B : MvPolynomial (Fin (n + 1)) 𝕜) * T) = C (c l * A + c (l + 1) * B) * T := by
    intro A B T
    simp only [smul_eq_C_mul, map_add, map_mul, map_natCast]
    ring
  rw [this, hcoef, map_zero, zero_mul]

end Harmonic


/-! ## The Appell property and the direct sum -/

section Field

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] [Algebra ℝ 𝕜] {n : ℕ}

omit [CharZero 𝕜] in
/-- **The Appell property on the summands**: `∂_{x_m}(F^{(s+1)}_{m,j} h) = (s + 1 + j) F^{(s)}_{m,j} h`
for `h` a polynomial of the first `n` coordinates, `m ≥ 3`. -/
theorem pderiv_last_harmonicEmbeddingFactor_mul_rename (hn : 2 ≤ n) (j s : ℕ)
    (h : MvPolynomial (Fin n) 𝕜) :
    pderiv (Fin.last n) (harmonicEmbeddingFactor 𝕜 n j (s + 1) * rename Fin.castSucc h) =
      ((s + 1 + j : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) *
        (harmonicEmbeddingFactor 𝕜 n j s * rename Fin.castSucc h) := by
  rw [Derivation.leibniz, pderiv_last_rename_castSucc,
    pderiv_last_harmonicEmbeddingFactor_succ (sub_one_add_two_mul_pos hn j), smul_zero, zero_add, smul_eq_mul]
  ring

omit [Algebra ℝ 𝕜] in
/-- **A polynomial free of `x_m`** (`∂_{x_m} p = 0`) is a polynomial of the first `n` coordinates,
in characteristic zero. -/
theorem exists_rename_castSucc_of_pderiv_last_eq_zero {p : MvPolynomial (Fin (n + 1)) 𝕜}
    (h : pderiv (Fin.last n) p = 0) : ∃ q, rename Fin.castSucc q = p := by
  classical
  refine exists_rename_eq_of_vars_subset_range p _ (Fin.castSucc_injective n) fun v hv => ?_
  refine Fin.exists_castSucc_eq.2 fun hlast => ?_
  subst hlast
  obtain ⟨μ, hμ, hiμ⟩ := (mem_vars_iff_mem_support _).1 (Finset.mem_coe.1 hv)
  have hle : Finsupp.single (Fin.last n) 1 ≤ μ := by
    rw [Finsupp.single_le_iff]
    exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hiμ)
  have e := coeff_pderiv (i := Fin.last n) p (μ - Finsupp.single (Fin.last n) 1)
  rw [h, tsub_add_cancel_of_le hle, AddMonoidAlgebra.coeff_zero] at e
  exact mul_ne_zero (mem_support_iff.1 hμ) (Nat.cast_add_one_ne_zero _) (e.symm.trans rfl)

omit [Algebra ℝ 𝕜] in
/-- **A harmonic polynomial free of `x_m` is the lift of a harmonic of `ℝ^{m−1}`.** -/
private theorem exists_harmonic_rename_of_pderiv_last_eq_zero {k : ℕ} {p : MvPolynomial (Fin (n + 1)) 𝕜}
    (hp : p ∈ harmonicSubmodule 𝕜 (n + 1) k) (h : pderiv (Fin.last n) p = 0) :
    ∃ q ∈ harmonicSubmodule 𝕜 n k, rename Fin.castSucc q = p := by
  obtain ⟨q, rfl⟩ := exists_rename_castSucc_of_pderiv_last_eq_zero h
  rw [mem_harmonicSubmodule, IsHomogeneous.rename_isHomogeneous_iff (Fin.castSucc_injective n),
    polyLaplacian_rename_castSucc] at hp
  refine ⟨q, mem_harmonicSubmodule.2 ⟨hp.1, ?_⟩, rfl⟩
  exact rename_injective _ (Fin.castSucc_injective n) (by rw [hp.2, map_zero])

omit [CharZero 𝕜] [Algebra ℝ 𝕜] in
/-- `∂_{x_m}` maps `H_{k+1}(ℝ^m)` to `H_k(ℝ^m)`. -/
private theorem pderiv_mem_harmonicSubmodule {N k : ℕ} {p : MvPolynomial (Fin N) 𝕜}
    (hp : p ∈ harmonicSubmodule 𝕜 N (k + 1)) (a : Fin N) :
    pderiv a p ∈ harmonicSubmodule 𝕜 N k := by
  rw [mem_harmonicSubmodule] at hp ⊢
  refine ⟨by simpa using hp.1.pderiv (i := a), ?_⟩
  rw [polyLaplacian_apply] at hp ⊢
  rw [← map_zero (pderiv a), ← hp.2, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [pderiv_comm b a p, pderiv_comm b a]

/-- **[BDeSL12, (2), p. 305], the sum is direct**: if `∑_{j ≤ k} F^{(k−j)}_{m,j} h_j = 0` then every
`h_j = 0`, for any polynomials `h_j` of the first `n` coordinates, `m = n + 1 ≥ 3`. -/
theorem branching_eq_zero (hn : 2 ≤ n) {k : ℕ} {h : ℕ → MvPolynomial (Fin n) 𝕜}
    (hsum : ∑ j ∈ range (k + 1), harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (h j) = 0) :
    ∀ j ≤ k, h j = 0 := by
  induction k generalizing h with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, harmonicEmbeddingFactor_zero,
      one_mul] at hsum
    exact rename_injective _ (Fin.castSucc_injective n) (by rw [hsum, map_zero])
  | succ k ih =>
    have hd := congrArg (pderiv (Fin.last n)) hsum
    rw [map_sum, Finset.sum_range_succ, Nat.sub_self, harmonicEmbeddingFactor_zero, one_mul,
      pderiv_last_rename_castSucc, add_zero, map_zero] at hd
    have hd' : ((k + 1 : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) *
        ∑ j ∈ range (k + 1), harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (h j) = 0 := by
      rw [← hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [show k + 1 - j = (k - j) + 1 by omega, pderiv_last_harmonicEmbeddingFactor_mul_rename hn,
        show k - j + 1 + j = k + 1 by omega]
    have hk : ((k + 1 : ℕ) : MvPolynomial (Fin (n + 1)) 𝕜) ≠ 0 := by
      rw [← map_natCast (C : 𝕜 →+* MvPolynomial (Fin (n + 1)) 𝕜), Ne, C_eq_zero]
      exact Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    have h0 := ih ((mul_eq_zero.1 hd').resolve_left hk)
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with hj' | hj'
    · exact h0 j (by omega)
    · obtain rfl : j = k + 1 := by omega
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi =>
        by rw [h0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), map_zero, mul_zero],
        zero_add, Nat.sub_self, harmonicEmbeddingFactor_zero, one_mul] at hsum
      exact rename_injective _ (Fin.castSucc_injective n) (by rw [hsum, map_zero])

/-- **[BDeSL12, p. 305], the display**: every `P ∈ H_k(ℝ^m)`, `m = n + 1 ≥ 3`, is
`P = P_k + F^{(1)}_{m,k−1} P_{k−1} + ⋯ + F^{(k)}_{m,0} P_0 = ∑_{j ≤ k} F^{(k−j)}_{m,j} P_j` with
`P_j ∈ H_j(ℝ^{m−1})` (lifted by `rename Fin.castSucc`; `F^{(0)}_{m,k} = 1` is
`harmonicEmbeddingFactor_zero`). -/
theorem exists_branching (hn : 2 ≤ n) {k : ℕ} {P : MvPolynomial (Fin (n + 1)) 𝕜}
    (hP : P ∈ harmonicSubmodule 𝕜 (n + 1) k) :
    ∃ h : ℕ → MvPolynomial (Fin n) 𝕜, (∀ j, h j ∈ harmonicSubmodule 𝕜 n j) ∧
      P = ∑ j ∈ range (k + 1), harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (h j) := by
  induction k generalizing P with
  | zero =>
    have hd : pderiv (Fin.last n) P = 0 :=
      pderiv_eq_zero_of_isHomogeneous_zero (mem_harmonicSubmodule.1 hP).1 _
    obtain ⟨q, hq, rfl⟩ := exists_harmonic_rename_of_pderiv_last_eq_zero hP hd
    refine ⟨fun j => if j = 0 then q else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs with hj
      · subst hj; exact hq
      · exact zero_mem _
    · simp
  | succ k ih =>
    obtain ⟨g, hg, hQ⟩ := ih (pderiv_mem_harmonicSubmodule hP (Fin.last n))
    set c : 𝕜 := ((k + 1 : ℕ) : 𝕜)⁻¹ with hc
    have hc0 : ((k + 1 : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
    set S := ∑ j ∈ range (k + 1),
      harmonicEmbeddingFactor 𝕜 n j (k + 1 - j) * rename Fin.castSucc (c • g j) with hS
    have hSmem : S ∈ harmonicSubmodule 𝕜 (n + 1) (k + 1) := by
      refine Submodule.sum_mem _ fun j hj => ?_
      have hj : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      have := harmonicEmbeddingFactor_mul_rename_mem (Submodule.smul_mem _ c (hg j)) (k + 1 - j)
      rwa [show k + 1 - j + j = k + 1 by omega] at this
    have hdS : pderiv (Fin.last n) S = pderiv (Fin.last n) P := by
      rw [hQ, hS, map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [show k + 1 - j = (k - j) + 1 by omega, pderiv_last_harmonicEmbeddingFactor_mul_rename hn,
        show k - j + 1 + j = k + 1 by omega, map_smul, mul_smul_comm, mul_smul_comm, smul_eq_C_mul,
        ← mul_assoc, ← map_natCast (C : 𝕜 →+* MvPolynomial (Fin (n + 1)) 𝕜), ← C_mul, hc,
        inv_mul_cancel₀ hc0, C_1, one_mul]
    obtain ⟨q, hq, hqP⟩ := exists_harmonic_rename_of_pderiv_last_eq_zero
      (sub_mem hP hSmem) (by rw [map_sub, hdS, sub_self])
    refine ⟨fun j => if j = k + 1 then q else c • g j, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs with hj
      · subst hj; exact hq
      · exact Submodule.smul_mem _ c (hg j)
    · rw [Finset.sum_range_succ]
      simp only [↓reduceIte, Nat.sub_self, harmonicEmbeddingFactor_zero,
        one_mul, hqP]
      rw [Finset.sum_congr rfl fun j hj => by
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.1 hj))], ← hS]
      abel

/-! ## The decomposition as submodules -/

variable (𝕜 n) in
/-- The summand `F^{(k−j)}_{m,j} H_j(ℝ^{m−1})` of `H_k(ℝ^m)`, `m = n + 1`. -/
def branchingSummand (k j : ℕ) : Submodule 𝕜 (MvPolynomial (Fin (n + 1)) 𝕜) :=
  (harmonicSubmodule 𝕜 n j).map (LinearMap.mulLeft 𝕜 (harmonicEmbeddingFactor 𝕜 n j (k - j)) ∘ₗ
    (rename Fin.castSucc).toLinearMap)

omit [CharZero 𝕜] in
theorem mem_branchingSummand {k j : ℕ} {p : MvPolynomial (Fin (n + 1)) 𝕜} :
    p ∈ branchingSummand 𝕜 n k j ↔ ∃ h ∈ harmonicSubmodule 𝕜 n j,
      harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc h = p := by
  simp [branchingSummand]

omit [CharZero 𝕜] in
theorem branchingSummand_le {k j : ℕ} (hj : j ≤ k) :
    branchingSummand 𝕜 n k j ≤ harmonicSubmodule 𝕜 (n + 1) k := by
  rintro _ ⟨h, hh, rfl⟩
  have := harmonicEmbeddingFactor_mul_rename_mem hh (k - j)
  rwa [Nat.sub_add_cancel hj] at this

/-- **[BDeSL12, (2), p. 305], spanning**: `H_k(ℝ^m) = ∑_{j ≤ k} F^{(k−j)}_{m,j} H_j(ℝ^{m−1})`,
`m = n + 1 ≥ 3`. -/
theorem iSup_branchingSummand (hn : 2 ≤ n) (k : ℕ) :
    ⨆ j : Fin (k + 1), branchingSummand 𝕜 n k j = harmonicSubmodule 𝕜 (n + 1) k := by
  refine le_antisymm (iSup_le fun j => branchingSummand_le (Nat.lt_succ_iff.1 j.2)) fun P hP => ?_
  obtain ⟨h, hh, rfl⟩ := exists_branching hn hP
  rw [Finset.sum_range (fun j => harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (h j))]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.mem_iSup_of_mem j (mem_branchingSummand.2 ⟨h j, hh j, rfl⟩)

/-- **[BDeSL12, (2), p. 305], directness**: the summands `F^{(k−j)}_{m,j} H_j(ℝ^{m−1})`, `j ≤ k`, are
independent, `m = n + 1 ≥ 3`. -/
theorem iSupIndep_branchingSummand (hn : 2 ≤ n) (k : ℕ) :
    iSupIndep fun j : Fin (k + 1) => branchingSummand 𝕜 n k j := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hsum
  have hw : ∀ i : Fin (k + 1), ∃ h ∈ harmonicSubmodule 𝕜 n i,
      harmonicEmbeddingFactor 𝕜 n i (k - i) * rename Fin.castSucc h = if i ∈ s then v i else 0 := by
    intro i
    split_ifs with hi
    · exact mem_branchingSummand.1 (hv i hi)
    · exact ⟨0, zero_mem _, by rw [map_zero, mul_zero]⟩
  choose w hw0 hw1 using hw
  set g : ℕ → MvPolynomial (Fin n) 𝕜 := fun j => if hj : j < k + 1 then w ⟨j, hj⟩ else 0 with hg
  have hgi : ∀ i : Fin (k + 1), g i = w i := fun i => by simp only [hg, dite_eq_left i.isLt, Fin.eta]
  have hzero := branching_eq_zero hn (h := g) (k := k) (by
    rw [Finset.sum_range (fun j => harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (g j))]
    simp only [hgi, hw1]
    rw [Finset.sum_ite_mem, Finset.univ_inter, hsum])
  intro i hi
  have := hw1 i
  rw [ite_eq_left hi, ← hgi, hzero i (Nat.lt_succ_iff.1 i.2), map_zero, mul_zero] at this
  exact this.symm

variable (𝕜) in
/-- The branching map `∏_{j ≤ k} H_j(ℝ^{m−1}) → H_k(ℝ^m)`, `(h_j) ↦ ∑_j F^{(k−j)}_{m,j} h_j`. -/
def branchingMap (n k : ℕ) :
    (∀ j : Fin (k + 1), harmonicSubmodule 𝕜 n j) →ₗ[𝕜] harmonicSubmodule 𝕜 (n + 1) k :=
  LinearMap.codRestrict _ (∑ j : Fin (k + 1),
    LinearMap.mulLeft 𝕜 (harmonicEmbeddingFactor 𝕜 n j (k - j)) ∘ₗ (rename Fin.castSucc).toLinearMap ∘ₗ
      (harmonicSubmodule 𝕜 n j).subtype ∘ₗ LinearMap.proj j)
    fun x => by
      rw [LinearMap.sum_apply]
      exact Submodule.sum_mem _ fun j _ => branchingSummand_le (Nat.lt_succ_iff.1 j.2)
        (mem_branchingSummand.2 ⟨x j, (x j).2, rfl⟩)

omit [CharZero 𝕜] in
private theorem branchingMap_apply (k : ℕ) (x : ∀ j : Fin (k + 1), harmonicSubmodule 𝕜 n j) :
    (branchingMap 𝕜 n k x : MvPolynomial (Fin (n + 1)) 𝕜) =
      ∑ j : Fin (k + 1), harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (x j : MvPolynomial (Fin n) 𝕜) := by
  simp [branchingMap, LinearMap.sum_apply]

theorem branchingMap_bijective (hn : 2 ≤ n) (k : ℕ) : Function.Bijective (branchingMap 𝕜 n k) := by
  classical
  refine ⟨?_, fun P => ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' := congrArg Subtype.val hx
    rw [branchingMap_apply, Submodule.coe_zero] at hx'
    set g : ℕ → MvPolynomial (Fin n) 𝕜 :=
      fun j => if hj : j < k + 1 then (x ⟨j, hj⟩ : MvPolynomial (Fin n) 𝕜) else 0 with hg
    have hgi : ∀ i : Fin (k + 1), g i = x i := fun i => by simp only [hg, dite_eq_left i.isLt, Fin.eta]
    have hzero := branching_eq_zero hn (h := g) (k := k) (by
      rw [Finset.sum_range (fun j => harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (g j))]
      simpa only [hgi] using hx')
    funext i
    exact Subtype.ext (by rw [← hgi, hzero i (Nat.lt_succ_iff.1 i.2)]; rfl)
  · obtain ⟨h, hh, hP⟩ := exists_branching hn P.2
    refine ⟨fun j => ⟨h j, hh j⟩, Subtype.ext ?_⟩
    rw [branchingMap_apply, hP,
      Finset.sum_range (fun j => harmonicEmbeddingFactor 𝕜 n j (k - j) * rename Fin.castSucc (h j))]

variable (𝕜) in
/-- **[BDeSL12, (2), p. 305]** as a linear equivalence `∏_{j ≤ k} H_j(ℝ^{m−1}) ≃ H_k(ℝ^m)`,
`m = n + 1 ≥ 3`. -/
def branchingEquiv (hn : 2 ≤ n) (k : ℕ) :
    (∀ j : Fin (k + 1), harmonicSubmodule 𝕜 n j) ≃ₗ[𝕜] harmonicSubmodule 𝕜 (n + 1) k :=
  LinearEquiv.ofBijective _ (branchingMap_bijective hn k)

/-- `dim H_k(ℝ^m) = ∑_{j ≤ k} dim H_j(ℝ^{m−1})`, `m = n + 1 ≥ 3`. -/
theorem finrank_harmonicSubmodule_succ_eq_sum (hn : 2 ≤ n) (k : ℕ) :
    Module.finrank 𝕜 (harmonicSubmodule 𝕜 (n + 1) k) =
      ∑ j : Fin (k + 1), Module.finrank 𝕜 (harmonicSubmodule 𝕜 n j) := by
  rw [← (branchingEquiv 𝕜 hn k).finrank_eq, Module.finrank_pi_fintype]

end Field

end ClassicalAnalysis
