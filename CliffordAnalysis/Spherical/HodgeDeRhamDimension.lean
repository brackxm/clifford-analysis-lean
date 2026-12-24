/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeHarmonicForms
public import CliffordAnalysis.Spherical.MoisilTheodorescoPotentials

/-!
# The dimension of `H^s_k`

[DLS11, Theorem 2 (a4), (6), Lemma 3 (a4), p. 7]: for `m ≥ 2`, `1 ≤ s ≤ m − 1` and `k ≥ 0`,

`dim H^s_k = C(m − 2, s − 1) C(k + m − 2, m − 2) (2k + m)(k + m − 1) / ((k + s)(k + m − s))`,

and `dim H^0_k = dim H^m_k = 1` for `k = 0`, `0` for `k ≥ 1` (`hodgeDeRhamDim`,
`finrank_hodgeDeRhamSubmodule`).

* `harmonicFormCoordEquiv`, `finrank_harmonicFormSubmodule` — `Ker^s_k Δ ≅ (Cl^s_m)-many copies of
  the scalar harmonics`: `dim Ker^s_k Δ = C(m, s) dim ℋ_k`;
* `finrank_harmonicFormSubmodule_eq_add` — Lemma 3 counted:
  `dim Ker^s_k Δ = dim H^s_k + dim U^s_k + dim V^s_k + dim W^s_k`, with
  `dim U^s_k = dim H^{s−1}_{k−1}`, `dim V^s_k = dim H^{s+1}_{k−1}`, `dim W^s_k = dim H^s_{k−2}` in
  the ranges of Lemma 3;
* `hodgeDeRhamDim_rec` — the closed form satisfies the same recursion;
* `finrank_hodgeDeRhamSubmodule` — by induction on `k`.

The source deduces the formula from the Weyl dimension formula and [Hom01]; here it is the
recursion of Lemma 3 against the classical `dim ℋ_k`, without highest weights.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ### `Ker^s_k Δ` in coordinates -/

private theorem cliffordPolynomialCoordinate_eq_zero_of_mem_grade {s : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m s) {A : Finset (Fin m)} (hA : A.card ≠ s) :
    cliffordPolynomialCoordinate m P A = 0 := by
  rw [gradePolynomials, mem_coordFilterPolynomials] at hP
  rw [← hP, cliffordPolynomialCoordinate_polyCoeffMap_filter]
  simp [hA]

private theorem cliffordPolynomialCoordinate_tmul_basis (B A : Finset (Fin m))
    (p : MvPolynomial (Fin m) ℝ) :
    cliffordPolynomialCoordinate m (CliffordPolynomial.tmul (euclideanCliffordBasis m B) p) A =
      if B = A then p else 0 := by
  change cliffordPolynomialCoordinate m (euclideanCliffordBasis m B ⊗ₜ[ℝ] p) A = _
  rw [cliffordPolynomialCoordinate_tmul, euclideanCliffordCoordinateEquiv_basis_apply]
  split_ifs <;> simp

private theorem tmul_basis_mem_harmonicForm {s k : ℕ} {A : Finset (Fin m)} (hA : A.card = s)
    {p : MvPolynomial (Fin m) ℝ} (hp : p ∈ scalarHarmonicSubmodule m k) :
    CliffordPolynomial.tmul (euclideanCliffordBasis m A) p ∈ harmonicFormSubmodule m s k := by
  rw [mem_scalarHarmonicSubmodule] at hp
  refine ⟨?_, (mem_homogeneousHarmonicSubmodule _).2
    ⟨CliffordPolynomial.tmul_mem_homogeneous _ hp.1, ?_⟩⟩
  · show _ ∈ gradePolynomials m s
    rw [gradePolynomials, mem_coordFilterPolynomials]
    change polyCoeffMap _ (euclideanCliffordBasis m A ⊗ₜ[ℝ] p) = _
    rw [polyCoeffMap_tmul, euclideanCliffordBasis_eq_monomial, cliffordCoordFilter_monomial,
      ite_eq_left hA]
  · rw [PolynomialHarmonic, polynomialLaplacian_tmul, show scalarLaplacian p = 0 from hp.2]
    exact TensorProduct.tmul_zero _ _

theorem cliffordPolynomialCoordinate_mem_scalarHarmonic {s k : ℕ} {P : CliffordPolynomial m}
    (hP : P ∈ harmonicFormSubmodule m s k) (A : Finset (Fin m)) :
    cliffordPolynomialCoordinate m P A ∈ scalarHarmonicSubmodule m k := by
  obtain ⟨hPf, hΔ⟩ := mem_harmonicFormSubmodule.1 hP
  rw [mem_scalarHarmonicSubmodule]
  refine ⟨isHomogeneous_cliffordPolynomialCoordinate hPf.2 A, ?_⟩
  change scalarLaplacian _ = 0
  rw [← cliffordPolynomialCoordinate_polynomialLaplacian, hΔ, map_zero, Pi.zero_apply]

theorem sum_tmul_basis_mem_harmonicForm {s k : ℕ}
    (f : {A : Finset (Fin m) // A.card = s} → scalarHarmonicSubmodule m k) :
    ∑ A, CliffordPolynomial.tmul (euclideanCliffordBasis m A.1) (f A : MvPolynomial (Fin m) ℝ) ∈
      harmonicFormSubmodule m s k := by
  refine Submodule.sum_mem _ fun A _ => ?_
  have hA : A.1.card = s := A.2
  have hf : (f A : MvPolynomial (Fin m) ℝ) ∈ scalarHarmonicSubmodule m k := (f A).2
  exact tmul_basis_mem_harmonicForm hA hf

/-- **`Ker^s_k Δ` in coordinates**: a harmonic `s`-form is its `C(m, s)` coordinate harmonics. -/
def harmonicFormCoordEquiv (m s k : ℕ) :
    harmonicFormSubmodule m s k ≃ₗ[ℝ]
      ({A : Finset (Fin m) // A.card = s} → scalarHarmonicSubmodule m k) where
  toFun P A := ⟨cliffordPolynomialCoordinate m P A,
    cliffordPolynomialCoordinate_mem_scalarHarmonic P.2 A⟩
  map_add' P Q := by funext A; ext1; simp
  map_smul' c P := by funext A; ext1; simp
  invFun f := ⟨_, sum_tmul_basis_mem_harmonicForm f⟩
  left_inv P := by
    ext1
    change ∑ A : {A : Finset (Fin m) // A.card = s},
      CliffordPolynomial.tmul (euclideanCliffordBasis m A.1)
        (cliffordPolynomialCoordinate m P A.1) = P
    conv_rhs => rw [← sum_tmul_cliffordPolynomialCoordinate (P : CliffordPolynomial m)]
    rw [← Finset.sum_subtype (univ.filter fun A : Finset (Fin m) => A.card = s)
      (p := fun A => A.card = s) (by simp) (fun A => CliffordPolynomial.tmul
        (euclideanCliffordBasis m A) (cliffordPolynomialCoordinate m P A)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun A _ => ?_
    split_ifs with hA
    · rfl
    · rw [cliffordPolynomialCoordinate_eq_zero_of_mem_grade P.2.1 hA]
      exact (TensorProduct.tmul_zero _ _).symm
  right_inv f := by
    funext A
    ext1
    change cliffordPolynomialCoordinate m (∑ B : {A : Finset (Fin m) // A.card = s},
      CliffordPolynomial.tmul (euclideanCliffordBasis m B.1) (f B : MvPolynomial (Fin m) ℝ)) A =
        f A
    rw [map_sum, Finset.sum_apply]
    simp only [cliffordPolynomialCoordinate_tmul_basis]
    rw [Finset.sum_eq_single A (fun B _ hB => ite_eq_right fun h => hB (Subtype.ext h)) (by simp)]
    simp

instance (s k : ℕ) : Module.Finite ℝ (harmonicFormSubmodule m s k) :=
  Module.Finite.equiv (harmonicFormCoordEquiv m s k).symm

/-- **`dim Ker^s_k Δ = C(m, s) dim ℋ_k`**. -/
theorem finrank_harmonicFormSubmodule (s k : ℕ) :
    Module.finrank ℝ (harmonicFormSubmodule m s k) =
      m.choose s * Module.finrank ℝ (scalarHarmonicSubmodule m k) := by
  rw [(harmonicFormCoordEquiv m s k).finrank_eq, Module.finrank_pi_fintype, sum_const, card_univ,
    Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]

instance (s k : ℕ) : Module.Finite ℝ (hodgeDeRhamSubmodule m s k) :=
  Submodule.finiteDimensional_of_le (hodgeDeRham_le_harmonicForm s k)

instance (s k : ℕ) : Module.Finite ℝ (hodgeUSubmodule m s k) :=
  Submodule.finiteDimensional_of_le (hodgeUSubmodule_le s k)

instance (s k : ℕ) : Module.Finite ℝ (hodgeVSubmodule m s k) :=
  Submodule.finiteDimensional_of_le (hodgeVSubmodule_le s k)

instance (s k : ℕ) : Module.Finite ℝ (hodgeWSubmodule m s k) :=
  Submodule.finiteDimensional_of_le (hodgeWSubmodule_le s k)

/-! ### Lemma 3 counted -/

/-- **`dim Ker^s_k Δ = dim H^s_k + dim U^s_k + dim V^s_k + dim W^s_k`**. -/
theorem finrank_harmonicFormSubmodule_eq_add (s k : ℕ) :
    Module.finrank ℝ (harmonicFormSubmodule m s k) =
      Module.finrank ℝ (hodgeDeRhamSubmodule m s k) + Module.finrank ℝ (hodgeUSubmodule m s k) +
        Module.finrank ℝ (hodgeVSubmodule m s k) + Module.finrank ℝ (hodgeWSubmodule m s k) := by
  set H := hodgeDeRhamSubmodule m s k
  set U := hodgeUSubmodule m s k
  set V := hodgeVSubmodule m s k
  set W := hodgeWSubmodule m s k
  have hsup : H ⊔ U ⊔ V ⊔ W = harmonicFormSubmodule m s k := by
    refine le_antisymm (sup_le (sup_le (sup_le (hodgeDeRham_le_harmonicForm s k)
      (hodgeUSubmodule_le s k)) (hodgeVSubmodule_le s k)) (hodgeWSubmodule_le s k)) fun P hP => ?_
    obtain ⟨h, hh, u, hu, v, hv, w, hw, rfl⟩ := exists_hodge_decomposition hP
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup hh hu) hv) hw
  have uniq := fun {h u v w : CliffordPolynomial m} (hh : h ∈ H) (hu : u ∈ U) (hv : v ∈ V)
    (hw : w ∈ W) (e : h + u + v + w = 0) => hodge_decomposition_unique hh hu hv hw e
  have d1 : Disjoint H U := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have := (uniq hx (neg_mem hx') (zero_mem V) (zero_mem W) (by abel)).1
    exact this
  have d2 : Disjoint (H ⊔ U) V := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    have := uniq hh hu (neg_mem hx') (zero_mem W) (by abel)
    rw [this.1, this.2.1, add_zero]
  have d3 : Disjoint (H ⊔ U ⊔ V) W := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨y, hy, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨h, hh, u, hu, rfl⟩ := Submodule.mem_sup.1 hy
    have := uniq hh hu hv (neg_mem hx') (by abel)
    rw [this.1, this.2.1, this.2.2.1, add_zero, add_zero]
  have e1 := Submodule.finrank_sup_add_finrank_inf_eq H U
  have e2 := Submodule.finrank_sup_add_finrank_inf_eq (H ⊔ U) V
  have e3 := Submodule.finrank_sup_add_finrank_inf_eq (H ⊔ U ⊔ V) W
  rw [d1.eq_bot, finrank_bot, add_zero] at e1
  rw [d2.eq_bot, finrank_bot, add_zero] at e2
  rw [d3.eq_bot, finrank_bot, add_zero] at e3
  rw [← hsup]
  omega

private theorem finrank_hodgeUSubmodule {s k : ℕ} (hs : s ≤ m) :
    Module.finrank ℝ (hodgeUSubmodule m s k) =
      if 1 ≤ s ∧ 1 ≤ k then Module.finrank ℝ (hodgeDeRhamSubmodule m (s - 1) (k - 1)) else 0 := by
  split_ifs with h
  · exact (hodgeUEquiv h.1 hs h.2).finrank_eq.symm
  · rw [hodgeUSubmodule, ite_eq_right h, finrank_bot]

private theorem finrank_hodgeVSubmodule {s k : ℕ} :
    Module.finrank ℝ (hodgeVSubmodule m s k) =
      if 1 ≤ k then Module.finrank ℝ (hodgeDeRhamSubmodule m (s + 1) (k - 1)) else 0 := by
  split_ifs with h
  · exact (hodgeVEquiv h).finrank_eq.symm
  · rw [hodgeVSubmodule, ite_eq_right h, finrank_bot]

private theorem finrank_hodgeWSubmodule {s k : ℕ} (hs : s ≤ m) :
    Module.finrank ℝ (hodgeWSubmodule m s k) =
      if 1 ≤ s ∧ s + 1 ≤ m ∧ 2 ≤ k then Module.finrank ℝ (hodgeDeRhamSubmodule m s (k - 2))
      else 0 := by
  split_ifs with h
  · exact (hodgeWEquiv h.1 h.2.1 h.2.2).finrank_eq.symm
  · by_cases hk : 2 ≤ k
    · rw [hodgeWSubmodule_eq_bot (by omega), finrank_bot]
    · rw [hodgeWSubmodule_of_lt (by omega), finrank_bot]

private theorem finrank_hodgeDeRhamSubmodule_of_lt {s k : ℕ} (hs : m < s) :
    Module.finrank ℝ (hodgeDeRhamSubmodule m s k) = 0 := by
  rw [hodgeDeRhamSubmodule_eq_bot_of_lt hs, finrank_bot]

/-! ### The closed form -/

/-- **[DLS11, (6) and Corollary 1]**: `d(k, m, s) = C(m − 2, s − 1) C(k + m − 2, m − 2)
(2k + m)(k + m − 1)/((k + s)(k + m − s))` for `1 ≤ s ≤ m − 1`, and `d(k, m, 0) = d(k, m,
m)` is `1` for `k = 0`, `0` for `k ≥ 1`. -/
def hodgeDeRhamDim (k m s : ℕ) : ℝ :=
  if s = 0 ∨ s = m then (if k = 0 then 1 else 0) else
    ((m - 2).choose (s - 1) : ℝ) * ((k + m - 2).choose (m - 2) : ℝ) *
      ((2 * (k : ℝ) + m) * ((k : ℝ) + m - 1) / (((k : ℝ) + s) * ((k : ℝ) + m - s)))

private theorem hodgeDeRhamDim_interior (n t j : ℕ) (ht : t ≤ n) :
    hodgeDeRhamDim j (n + 2) (t + 1) = (n.choose t : ℝ) * ((j + n).choose n : ℝ) *
      ((2 * (j : ℝ) + n + 2) * ((j : ℝ) + n + 1) / (((j : ℝ) + t + 1) * ((j : ℝ) + n + 1 - t))) := by
  rw [hodgeDeRhamDim, ite_eq_right (by omega), show n + 2 - 2 = n by omega,
    show t + 1 - 1 = t by omega, show j + (n + 2) - 2 = j + n by omega]
  push_cast
  congr 2 <;> ring

private theorem hodgeDeRhamDim_succ_zero (n j : ℕ) : hodgeDeRhamDim (j + 1) (n + 2) 0 = 0 := by
  simp [hodgeDeRhamDim]

private theorem hodgeDeRhamDim_succ_top (n j : ℕ) :
    hodgeDeRhamDim (j + 1) (n + 2) (n + 2) = 0 := by
  simp [hodgeDeRhamDim]

/-- `C(m, s) s (m − s) = m (m − 1) C(m − 2, s − 1)`, as `C(n + 2, t + 1)(t + 1)(n + 1 − t) =
(n + 2)(n + 1) C(n, t)`. -/
private theorem choose_add_two_rel (n t : ℕ) (ht : t ≤ n) :
    ((n + 2).choose (t + 1) : ℝ) * (t + 1) * ((n : ℝ) + 1 - t) =
      ((n : ℝ) + 2) * (n + 1) * (n.choose t : ℝ) := by
  have h1 := Nat.add_one_mul_choose_eq (n + 1) t
  have h2 := Nat.choose_mul_succ_eq n t
  rw [show n + 1 - t = (n - t) + 1 by omega] at h2
  have e1 : ((n + 2).choose (t + 1) : ℝ) * (t + 1) = (n + 2) * ((n + 1).choose t : ℝ) := by
    exact_mod_cast h1.symm
  have e2 : (n.choose t : ℝ) * (n + 1) = ((n + 1).choose t : ℝ) * (((n - t : ℕ) : ℝ) + 1) := by
    exact_mod_cast h2
  rw [Nat.cast_sub ht] at e2
  rw [e1]
  linear_combination (-((n : ℝ) + 2)) * e2

private theorem hodgeDeRhamDim_zero_left (n t : ℕ) (ht : t ≤ n + 2) :
    hodgeDeRhamDim 0 (n + 2) t = ((n + 2).choose t : ℝ) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · simp [hodgeDeRhamDim]
  rcases eq_or_lt_of_le ht with rfl | ht1
  · simp [hodgeDeRhamDim]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  rw [hodgeDeRhamDim_interior n u 0 (by omega), zero_add, Nat.choose_self, Nat.cast_one, mul_one]
  have hrel := choose_add_two_rel n u (by omega)
  have hu : (u : ℝ) + 1 ≠ 0 := by positivity
  have hnu : (n : ℝ) + 1 - u ≠ 0 := by
    have : (u : ℝ) ≤ n := by exact_mod_cast (show u ≤ n by omega)
    linarith
  have key : ((n + 2).choose (u + 1) : ℝ) =
      ((n : ℝ) + 2) * (n + 1) * (n.choose u : ℝ) / (((u : ℝ) + 1) * ((n : ℝ) + 1 - u)) := by
    rw [eq_div_iff (mul_ne_zero hu hnu)]
    linear_combination hrel
  rw [key]
  push_cast
  ring

/-- `b(j + 1)(j + 1) = b(j)(j + n + 1)` for `b(j) = C(j + n, n)`. -/
private theorem choose_add_rel (n j : ℕ) :
    ((j + 1 + n).choose n : ℝ) * ((j : ℝ) + 1) = ((j + n).choose n : ℝ) * ((j : ℝ) + n + 1) := by
  have h := Nat.choose_mul_succ_eq (j + n) n
  rw [show j + n + 1 - n = j + 1 by omega, show j + n + 1 = j + 1 + n by omega] at h
  have e : ((j + n).choose n : ℝ) * (((j + 1 + n : ℕ) : ℝ)) =
      ((j + 1 + n).choose n : ℝ) * (((j + 1 : ℕ) : ℝ)) := by exact_mod_cast h
  push_cast at e
  linear_combination -e

/-- `h(j + 1)(j + n + 1) = (2j + n + 2) C(j + 1 + n, n)` for `h(k) = dim ℋ_k(ℝ^{n+2})`. -/
private theorem finrank_scalarHarmonic_rel (n j : ℕ) :
    (Module.finrank ℝ (scalarHarmonicSubmodule (n + 2) (j + 1)) : ℝ) * ((j : ℝ) + n + 1) =
      (2 * (j : ℝ) + n + 2) * ((j + 1 + n).choose n : ℝ) := by
  rcases j with _ | j
  · rw [finrank_scalarHarmonic_degree_one (by omega), show 0 + 1 + n = n + 1 by omega,
      Nat.choose_succ_self_right]
    push_cast
    ring
  · rw [finrank_scalarHarmonic_eq_div_mul_choose (by omega) (by omega),
      show n + 2 + 2 * (j + 1 + 1) - 2 = n + 2 * j + 4 by omega,
      show n + 2 + (j + 1 + 1) - 2 = n + j + 2 by omega,
      show j + 1 + 1 + n = n + j + 2 by omega, show n + j + 2 = (j + 2) + n by omega,
      ← Nat.choose_symm_add, show j + 2 + n = n + j + 2 by omega]
    have h0 : ((n + j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast at h0 ⊢
    field_simp
    ring

/-- `h(j + 1) = C(j + n, n)(2j + n + 2)/(j + 1)`. -/
private theorem finrank_scalarHarmonic_succ_eq (n j : ℕ) :
    (Module.finrank ℝ (scalarHarmonicSubmodule (n + 2) (j + 1)) : ℝ) =
      ((j + n).choose n : ℝ) * (2 * (j : ℝ) + n + 2) / ((j : ℝ) + 1) := by
  have hr := finrank_scalarHarmonic_rel n j
  have hb := choose_add_rel n j
  have h1 : (j : ℝ) + n + 1 ≠ 0 := by positivity
  rw [eq_div_iff (by positivity)]
  apply mul_right_cancel₀ h1
  linear_combination ((j : ℝ) + 1) * hr + (2 * (j : ℝ) + n + 2) * hb

/-- The rational identity behind the interior case `k ≥ 2` of `hodgeDeRhamDim_rec`. -/
private theorem hodge_rec_identity (c B J T N : ℝ) (hJ : 0 ≤ J) (hT : 0 ≤ T) (hTN : T ≤ N) :
    (N + 2) * (N + 1) * c / ((T + 1) * (N + 1 - T)) *
      (B * (J + 1 + 1) / (J + 1 + N + 1) * (2 * (J + 1) + N + 2) / (J + 1 + 1)) =
    c * B * ((2 * (J + 1 + 1) + N + 2) * (J + 1 + 1 + N + 1) /
        ((J + 1 + 1 + T + 1) * (J + 1 + 1 + N + 1 - T))) +
      c * T / (N + 1 - T) * (B * (J + 1 + 1) / (J + 1 + N + 1)) *
        ((2 * (J + 1) + N + 2) * (J + 1 + N + 1) / ((J + 1 + T) * (J + 1 + N + 2 - T))) +
      c * (N - T) / (T + 1) * (B * (J + 1 + 1) / (J + 1 + N + 1)) *
        ((2 * (J + 1) + N + 2) * (J + 1 + N + 1) / ((J + 1 + T + 2) * (J + 1 + N - T))) +
      c * (B * (J + 2) * (J + 1) / ((J + N + 2) * (J + N + 1))) *
        ((2 * J + N + 2) * (J + N + 1) / ((J + T + 1) * (J + N + 1 - T))) := by
  have h1 : T + 1 ≠ 0 := by linarith
  have h2 : N + 1 - T ≠ 0 := by linarith
  have h3 : J + 1 + N + 1 ≠ 0 := by linarith
  have h4 : J + 1 + 1 ≠ 0 := by linarith
  have h5 : J + 1 + 1 + T + 1 ≠ 0 := by linarith
  have h6 : J + 1 + 1 + N + 1 - T ≠ 0 := by linarith
  have h7 : J + 1 + T ≠ 0 := by linarith
  have h8 : J + 1 + N + 2 - T ≠ 0 := by linarith
  have h9 : J + 1 + T + 2 ≠ 0 := by linarith
  have h10 : J + 1 + N - T ≠ 0 := by linarith
  have h11 : J + N + 2 ≠ 0 := by linarith
  have h12 : J + N + 1 ≠ 0 := by linarith
  have h13 : J + T + 1 ≠ 0 := by linarith
  have h14 : J + N + 1 - T ≠ 0 := by linarith
  field_simp
  ring

/-- **The closed form satisfies the recursion of Lemma 3**: for `m = n + 2` and `s ≤ m`,
`C(m, s) dim ℋ_k = d(k, s) + d(k − 1, s − 1) + d(k − 1, s + 1) + d(k − 2, s)`, each term present in
the range of Lemma 3. -/
theorem hodgeDeRhamDim_rec (n s k : ℕ) (hs : s ≤ n + 2) :
    ((n + 2).choose s : ℝ) * (Module.finrank ℝ (scalarHarmonicSubmodule (n + 2) k) : ℝ) =
      hodgeDeRhamDim k (n + 2) s +
        (if 1 ≤ s ∧ 1 ≤ k then hodgeDeRhamDim (k - 1) (n + 2) (s - 1) else 0) +
        (if 1 ≤ k then (if s + 1 ≤ n + 2 then hodgeDeRhamDim (k - 1) (n + 2) (s + 1) else 0)
          else 0) +
        (if 1 ≤ s ∧ s + 1 ≤ n + 2 ∧ 2 ≤ k then hodgeDeRhamDim (k - 2) (n + 2) s else 0) := by
  rcases k with _ | j
  · -- `k = 0`
    simp only [Nat.le_zero, one_ne_zero, and_false, ↓reduceIte, add_zero,
      show ¬ (2 ≤ 0) by omega, and_false]
    rw [finrank_scalarHarmonic_degree_zero (by omega), hodgeDeRhamDim_zero_left n s hs]
    push_cast
    ring
  rw [show j + 1 - 1 = j by omega, finrank_scalarHarmonic_succ_eq]
  -- the boundary grades
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · simp only [show ¬ (1 ≤ 0) by omega, false_and, ↓reduceIte, add_zero, Nat.choose_zero_right,
      Nat.cast_one, one_mul, hodgeDeRhamDim_succ_zero, zero_add, show 0 + 1 ≤ n + 2 by omega,
      show 1 ≤ j + 1 by omega]
    rw [hodgeDeRhamDim_interior n 0 j (by omega), Nat.choose_zero_right]
    have h1 : (j : ℝ) + n + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  rcases eq_or_lt_of_le hs with rfl | hs1
  · simp only [show 1 ≤ n + 2 by omega, show 1 ≤ j + 1 by omega, and_self, ↓reduceIte,
      show ¬ (n + 2 + 1 ≤ n + 2) by omega, add_zero, false_and, and_false, Nat.choose_self,
      Nat.cast_one, one_mul, hodgeDeRhamDim_succ_top, zero_add, show n + 2 - 1 = n + 1 by omega]
    rw [hodgeDeRhamDim_interior n n j le_rfl, Nat.choose_self]
    have h1 : (j : ℝ) + n + 1 ≠ 0 := by positivity
    have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [show ((j : ℝ) + n + 1 - n) = (j : ℝ) + 1 by ring]
    field_simp
  -- the interior grades `s = t + 1`, `t ≤ n`
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have htn : t ≤ n := by omega
  have hC := choose_add_two_rel n t htn
  have htR : (t : ℝ) ≤ n := by exact_mod_cast htn
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 1 - t ≠ 0 := by linarith
  have e3 : ((n + 2).choose (t + 1) : ℝ) = ((n : ℝ) + 2) * (n + 1) * (n.choose t : ℝ) /
      (((t : ℝ) + 1) * ((n : ℝ) + 1 - t)) := by
    rw [eq_div_iff (mul_ne_zero h1 h2)]
    linear_combination hC
  rcases j with _ | j
  · -- `k = 1`
    simp only [show 1 ≤ t + 1 by omega, le_refl, and_self, ↓reduceIte,
      show t + 1 + 1 ≤ n + 2 by omega, show ¬ (2 ≤ 0 + 1) by omega, and_false, add_zero,
      show t + 1 - 1 = t by omega]
    rw [hodgeDeRhamDim_zero_left n t (by omega), hodgeDeRhamDim_zero_left n (t + 1 + 1) (by omega),
      hodgeDeRhamDim_interior n t 1 htn]
    have hA := Nat.choose_succ_right_eq (n + 2) t
    have hB := Nat.choose_succ_right_eq (n + 2) (t + 1)
    rw [show n + 2 - (t + 1) = n + 1 - t by omega] at hB
    have eA : ((n + 2).choose (t + 1) : ℝ) * (t + 1) =
        ((n + 2).choose t : ℝ) * ((n : ℝ) + 2 - t) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hA
      push_cast [Nat.cast_sub (show t ≤ n + 2 by omega)] at this
      linear_combination this
    have eB : ((n + 2).choose (t + 1 + 1) : ℝ) * (t + 1 + 1) =
        ((n + 2).choose (t + 1) : ℝ) * ((n : ℝ) + 1 - t) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) hB
      push_cast [Nat.cast_sub (show t ≤ n + 1 by omega)] at this
      linear_combination this
    have h3 : (n : ℝ) + 2 - t ≠ 0 := by linarith
    have h6 : (t : ℝ) + 1 + 1 ≠ 0 := by positivity
    have e1 : ((n + 2).choose t : ℝ) =
        ((n + 2).choose (t + 1) : ℝ) * (t + 1) / ((n : ℝ) + 2 - t) := by
      rw [eq_div_iff h3]
      linear_combination -eA
    have e2 : ((n + 2).choose (t + 1 + 1) : ℝ) =
        ((n + 2).choose (t + 1) : ℝ) * ((n : ℝ) + 1 - t) / (t + 1 + 1) := by
      rw [eq_div_iff h6]
      linear_combination eB
    rw [e1, e2, e3, show 1 + n = n + 1 by omega, Nat.choose_succ_self_right, zero_add,
      Nat.choose_self]
    have h4 : (1 : ℝ) + t + 1 ≠ 0 := by positivity
    have h5 : (1 : ℝ) + n + 1 - t ≠ 0 := by linarith
    push_cast
    field_simp
    ring
  · -- `k = j + 2`
    simp only [show 1 ≤ t + 1 by omega, show 1 ≤ j + 1 + 1 by omega, and_self, ↓reduceIte,
      show 2 ≤ j + 1 + 1 by omega, show t + 1 - 1 = t by omega, show j + 1 + 1 - 2 = j by omega,
      show t + 1 + 1 ≤ n + 2 by omega]
    have hb1 := choose_add_rel n j
    have hb2 := choose_add_rel n (j + 1)
    push_cast at hb2
    rw [show j + 1 + 1 + n = j + 2 + n by omega] at hb2
    have hjn1 : (j : ℝ) + n + 1 ≠ 0 := by positivity
    have hjn2 : (j : ℝ) + 1 + n + 1 ≠ 0 := by positivity
    -- the `s − 1` term
    have hm : (if t = 0 then (0 : ℝ) else ((n.choose (t - 1) : ℝ))) * ((n : ℝ) + 1 - t) =
        (n.choose t : ℝ) * t := by
      split_ifs with h0
      · subst h0; simp
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        have := Nat.choose_succ_right_eq n u
        rw [show u + 1 - 1 = u by omega]
        have e := congrArg (fun x : ℕ => (x : ℝ)) this
        push_cast [Nat.cast_sub (show u ≤ n by omega)] at e ⊢
        linear_combination -e
    have hmterm : hodgeDeRhamDim (j + 1) (n + 2) t = (if t = 0 then (0 : ℝ) else
        ((n.choose (t - 1) : ℝ))) * ((j + 1 + n).choose n : ℝ) * ((2 * ((j : ℝ) + 1) + n + 2) *
          (((j : ℝ) + 1) + n + 1) / ((((j : ℝ) + 1) + t) * (((j : ℝ) + 1) + n + 2 - t))) := by
      split_ifs with h0
      · subst h0; rw [hodgeDeRhamDim_succ_zero]; ring
      · obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
        rw [hodgeDeRhamDim_interior n u (j + 1) (by omega), show u + 1 - 1 = u by omega]
        push_cast
        congr 2; ring
    -- the `s + 1` term
    have hp : (if t + 1 ≤ n then ((n.choose (t + 1) : ℝ)) else 0) * ((t : ℝ) + 1) =
        (n.choose t : ℝ) * ((n : ℝ) - t) := by
      split_ifs with h0
      · have := Nat.choose_succ_right_eq n t
        have e := congrArg (fun x : ℕ => (x : ℝ)) this
        push_cast [Nat.cast_sub htn] at e
        exact e
      · rw [show t = n by omega]; ring
    have hpterm : hodgeDeRhamDim (j + 1) (n + 2) (t + 1 + 1) =
        (if t + 1 ≤ n then ((n.choose (t + 1) : ℝ)) else 0) * ((j + 1 + n).choose n : ℝ) *
          ((2 * ((j : ℝ) + 1) + n + 2) * (((j : ℝ) + 1) + n + 1) /
            ((((j : ℝ) + 1) + t + 2) * (((j : ℝ) + 1) + n - t))) := by
      split_ifs with h0
      · rw [hodgeDeRhamDim_interior n (t + 1) (j + 1) h0]
        push_cast
        congr 2; ring
      · rw [show t = n by omega, show n + 1 + 1 = n + 2 by omega, hodgeDeRhamDim_succ_top]
        ring
    rw [hmterm, hpterm, hodgeDeRhamDim_interior n t (j + 1 + 1) htn,
      hodgeDeRhamDim_interior n t j htn]
    set cm := (if t = 0 then (0 : ℝ) else ((n.choose (t - 1) : ℝ)))
    set cp := (if t + 1 ≤ n then ((n.choose (t + 1) : ℝ)) else 0)
    have e1 : cm = (n.choose t : ℝ) * t / ((n : ℝ) + 1 - t) := by
      rw [eq_div_iff h2]; linear_combination hm
    have e2 : cp = (n.choose t : ℝ) * ((n : ℝ) - t) / ((t : ℝ) + 1) := by
      rw [eq_div_iff h1]; linear_combination hp
    have e4 : ((j + 1 + n).choose n : ℝ) = ((j + 2 + n).choose n : ℝ) * ((j : ℝ) + 1 + 1) /
        ((j : ℝ) + 1 + n + 1) := by
      rw [eq_div_iff hjn2]; linear_combination -hb2
    have e5 : ((j + n).choose n : ℝ) = ((j + 2 + n).choose n : ℝ) * ((j : ℝ) + 2) *
        ((j : ℝ) + 1) / (((j : ℝ) + n + 2) * ((j : ℝ) + n + 1)) := by
      rw [eq_div_iff (by positivity)]
      linear_combination (-((j : ℝ) + 1)) * hb2 + (-((j : ℝ) + n + 2)) * hb1
    rw [e1, e2, e3, e4, e5]
    push_cast
    have h3 : (j : ℝ) + 1 + t + 1 ≠ 0 := by positivity
    have h4 : (j : ℝ) + 1 + n + 2 - t ≠ 0 := by linarith
    have h5 : (j : ℝ) + 1 + t + 2 ≠ 0 := by positivity
    have h6 : (j : ℝ) + 1 + n - t ≠ 0 := by linarith
    have h7 : (j : ℝ) + t + 1 ≠ 0 := by positivity
    have h8 : (j : ℝ) + n + 1 - t ≠ 0 := by linarith
    have h9 : (j : ℝ) + 1 + 1 + t + 1 ≠ 0 := by positivity
    have h10 : (j : ℝ) + 1 + 1 + n + 1 - t ≠ 0 := by linarith
    have h11 : (j : ℝ) + n + 2 ≠ 0 := by positivity
    have h12 : (j : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h13 : (n : ℝ) + 2 ≠ 0 := by positivity
    exact hodge_rec_identity _ _ _ _ _ (Nat.cast_nonneg j) (Nat.cast_nonneg t) htR

/-- **[DLS11, Theorem 2 (a4), Lemma 3 (a4)]**: for `m ≥ 2` and `s ≤ m`,
`dim H^s_k = d(k, m, s)`. -/
theorem finrank_hodgeDeRhamSubmodule (hm : 2 ≤ m) {s : ℕ} (hs : s ≤ m) (k : ℕ) :
    (Module.finrank ℝ (hodgeDeRhamSubmodule m s k) : ℝ) = hodgeDeRhamDim k m s := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  induction k using Nat.strong_induction_on generalizing s with
  | _ k ih =>
    have hrec := hodgeDeRhamDim_rec n s k hs
    have hsum := finrank_harmonicFormSubmodule_eq_add (m := n + 2) s k
    rw [finrank_harmonicFormSubmodule, finrank_hodgeUSubmodule hs, finrank_hodgeVSubmodule,
      finrank_hodgeWSubmodule hs] at hsum
    have hsum' := congrArg (fun x : ℕ => (x : ℝ)) hsum
    simp only [Nat.cast_add, Nat.cast_mul] at hsum'
    have hU : ((if 1 ≤ s ∧ 1 ≤ k then Module.finrank ℝ
        (hodgeDeRhamSubmodule (n + 2) (s - 1) (k - 1)) else 0 : ℕ) : ℝ) =
        if 1 ≤ s ∧ 1 ≤ k then hodgeDeRhamDim (k - 1) (n + 2) (s - 1) else 0 := by
      split_ifs with h
      · exact ih (k - 1) (by omega) (by omega)
      · simp
    have hV : ((if 1 ≤ k then Module.finrank ℝ
        (hodgeDeRhamSubmodule (n + 2) (s + 1) (k - 1)) else 0 : ℕ) : ℝ) =
        if 1 ≤ k then (if s + 1 ≤ n + 2 then hodgeDeRhamDim (k - 1) (n + 2) (s + 1) else 0)
          else 0 := by
      split_ifs with h h'
      · exact ih (k - 1) (by omega) h'
      · rw [finrank_hodgeDeRhamSubmodule_of_lt (by omega), Nat.cast_zero]
      · simp
    have hW : ((if 1 ≤ s ∧ s + 1 ≤ n + 2 ∧ 2 ≤ k then Module.finrank ℝ
        (hodgeDeRhamSubmodule (n + 2) s (k - 2)) else 0 : ℕ) : ℝ) =
        if 1 ≤ s ∧ s + 1 ≤ n + 2 ∧ 2 ≤ k then hodgeDeRhamDim (k - 2) (n + 2) s else 0 := by
      split_ifs with h
      · exact ih (k - 2) (by omega) hs
      · simp
    rw [hU, hV, hW] at hsum'
    linarith

end CliffordAnalysis
