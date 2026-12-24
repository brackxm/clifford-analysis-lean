/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Spherical.HodgeDeRhamFischer
public import CliffordAnalysis.Polynomial.FischerRadialDirectSum

/-!
# The Fischer decomposition for the `H`-action refines the monogenic one

[DLS12, Theorem 2, Lemmas 3 and 4, (8), pp. 4–9], in `ℝ^m` with values in `Cl_{0,m}` (notation of
`Spherical/HodgeDeRhamFischer.lean`: `x = hodgeX m`, `x* = hodgeXStar m`, so that `x + x* = −x̲`
is minus the Clifford multiplication by the vector variable, and `d + d* = D`).  `M_k` is
`homogeneousMonogenicSubmodule m k`.

* `hodgeMMap m s K = (K + m − s)x* − (K + s)x`, `hodgeMSubmodule m s k = M_{s,k} =
  [(k − 1 + m − s)x* − (k − 1 + s)x] H^s_{k−1}`;
* `polynomialDirac_hodgeX_add_hodgeXStar` — **the display of Lemma 3**:
  `(d + d*)(xP₁ + x*P₂) = (k − 1 + m − s)P₁ + (k − 1 + s)P₂` on `H^s_{k−1}`;
* **Lemma 3**: `hodgeX_sup_hodgeXStar_inf_monogenic` — `(xH^s_{k−1} ⊕ x*H^s_{k−1}) ∩ M_k = M_{s,k}`;
* **Lemma 4**: `hodgeX_sup_hodgeXStar_eq` —
  `xH^s_{k−1} ⊕ x*H^s_{k−1} = (x + x*)H^s_{k−1} ⊕ M_{s,k}`;
* `hodgeWSubmodule_eq_map_hodgeMSubmodule` — `W^s_k = (x + x*)M_{s,k−1}`;
* **Theorem 2**: (a) `homogeneousMonogenic_eq_hodgeMonogenicTilde`, `iSupIndep_hodgeMonogenicPiece`
  — `M_k = (⨁_{s=0}^m H^s_k) ⊕ (⨁_{s=1}^{m−1} M_{s,k})`; (b) `map_homogeneousMonogenic_eq`,
  `iSupIndep_hodgePositionPiece` —
  `(x + x*)M_{k−1} = (⨁_s (x + x*)H^s_{k−1}) ⊕ (⨁_{s=1}^{m−1} W^s_k)`; `hodgeMEquiv` —
  `M_{s,k} ≅ H^s_{k−1}` as `O(m)`-modules;
* `homogeneousHarmonic_eq_sup_tilde` — `Ker_k Δ = M̃_k ⊕ (x + x*)M̃_{k−1}`, the proof's display;
* **(8)**: `iSupIndep_monogenicFischerPiece`, `iSup_monogenicFischerPiece` —
  `P* = ⨁_{k,p} r^{2p}(M_k ⊕ (x + x*)M_{k−1})`; and the finer decomposition after Theorem 2,
  `iSupIndep_hodgeFinePiece`, `iSup_hodgeFinePiece`, `hodgeFinePiece_eq_bot_or_eq_of_invariant` —
  its pieces are irreducible under `O(m)`.

## The argument

The source's: Lemma 3 is the display, Lemma 4 solves a `2 × 2` system of determinant
`2(k − 1) + m`, and Theorem 2 follows from `M̃_k ⊆ M_k` and
`Ker_k Δ = M̃_k + (x + x*)M̃_{k−1}` (Lemma 1 grade by grade, Lemma 4 and `W = (x + x*)M`), against
`Ker_k Δ = M_k ⊕ x M_{k−1}`.  Independence is read through the pieces `H, U, V, W` of the graded
harmonic forms (`ClassicalAnalysis.iSupIndep_of_le_finset_sup`): `H^s_k` is one of them, `M_{s,k}`
lies in `U^{s+1}_k ⊕ V^{s−1}_k`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CliffordAnalysis

variable {m : ℕ}

local notation "𝔡⁺" => diracOuterOn (univ : Finset (Fin m))
local notation "𝔡⁻" => diracInnerOn (univ : Finset (Fin m))
local notation "𝔵⁺" => positionOuterOn (univ : Finset (Fin m))
local notation "𝔵⁻" => positionInnerOn (univ : Finset (Fin m))

/-! ### `D = d + d*`, `−x̲ = x + x*` -/

/-- **[DLS12, p. 4]**: `D = d + d*`. -/
theorem polynomialDirac_eq_diracOuterOn_add_diracInnerOn (P : CliffordPolynomial m) :
    polynomialDirac P = 𝔡⁺ P + 𝔡⁻ P := by
  rw [← diracOn_univ, ← diracOuterOn_add_diracInnerOn, LinearMap.add_apply]

/-- **[DLS12, p. 4]**: `−x̲ = x + x*`. -/
theorem hodgeX_add_hodgeXStar_apply (P : CliffordPolynomial m) :
    (hodgeX m + hodgeXStar m) P = -polynomialPosition P := by
  rw [LinearMap.add_apply, hodgeX_apply, hodgeXStar_apply, ← positionOuterOn_add_positionInnerOn]
  abel

private theorem hodgeX_add_hodgeXStar_eq : hodgeX m + hodgeXStar m = -polynomialPositionLinearMap :=
  LinearMap.ext fun P => by
    rw [hodgeX_add_hodgeXStar_apply, LinearMap.neg_apply]
    rfl

private theorem hodgeX_add_hodgeXStar_injective (hm : 0 < m) :
    Function.Injective (hodgeX m + hodgeXStar m) := by
  rw [hodgeX_add_hodgeXStar_eq]
  exact neg_injective.comp (polynomialPositionLinearMap_injective hm)

/-- `(x + x*)S = x̲ S`. -/
private theorem map_hodgeX_add_hodgeXStar (S : Submodule ℝ (CliffordPolynomial m)) :
    S.map (hodgeX m + hodgeXStar m) = S.map polynomialPositionLinearMap := by
  rw [hodgeX_add_hodgeXStar_eq, Submodule.map_neg]

/-! ### `M_{s,k}` and Lemmas 3, 4 -/

/-- **`(K + m − s)x* − (K + s)x`**, on `H^s_K`. -/
def hodgeMMap (m s K : ℕ) : Module.End ℝ (CliffordPolynomial m) :=
  ((K : ℝ) + m - s) • hodgeXStar m - ((K : ℝ) + s) • hodgeX m

/-- **`M_{s,k} = [(k − 1 + m − s)x* − (k − 1 + s)x] H^s_{k−1}`** (`k ≥ 1`; else `0`)
[DLS12, Theorem 2]. -/
def hodgeMSubmodule (m s k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  if 1 ≤ k then (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeMMap m s (k - 1)) else ⊥

theorem hodgeMSubmodule_succ (s K : ℕ) :
    hodgeMSubmodule m s (K + 1) = (hodgeDeRhamSubmodule m s K).map (hodgeMMap m s K) := by
  rw [hodgeMSubmodule, ite_eq_left (by omega), Nat.add_sub_cancel]

theorem hodgeMSubmodule_zero (s : ℕ) : hodgeMSubmodule m s 0 = ⊥ := by
  rw [hodgeMSubmodule, ite_eq_right (by omega)]

/-- **[DLS12, proof of Lemma 3]**: `(d + d*)(xP₁ + x*P₂) = (K + m − s)P₁ + (K + s)P₂` for
`P₁, P₂ ∈ H^s_K`. -/
theorem polynomialDirac_hodgeX_add_hodgeXStar {s K : ℕ} {P₁ P₂ : CliffordPolynomial m}
    (h₁ : P₁ ∈ hodgeDeRhamSubmodule m s K) (h₂ : P₂ ∈ hodgeDeRhamSubmodule m s K) :
    polynomialDirac (hodgeX m P₁ + hodgeXStar m P₂) =
      ((K : ℝ) + m - s) • P₁ + ((K : ℝ) + s) • P₂ := by
  rw [polynomialDirac_eq_diracOuterOn_add_diracInnerOn, hodgeX_apply, hodgeXStar_apply]
  simp only [map_add, map_neg, diracOuterOn_positionOuterOn_of_mem h₁,
    diracInnerOn_positionOuterOn_of_mem h₁, diracOuterOn_positionInnerOn_of_mem h₂,
    diracInnerOn_positionInnerOn_of_mem h₂]
  module

theorem hodgeMMap_apply (s K : ℕ) (P : CliffordPolynomial m) :
    hodgeMMap m s K P = hodgeX m ((-((K : ℝ) + s)) • P) + hodgeXStar m (((K : ℝ) + m - s) • P) := by
  rw [hodgeMMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, map_smul,
    map_smul]
  module

private theorem hodgeMMap_mem_homogeneousMonogenic {s K : ℕ} {h : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s K) :
    hodgeMMap m s K h ∈ homogeneousMonogenicSubmodule m (K + 1) := by
  have hP := hodgeDeRham_le_formPolynomials _ _ hh
  refine (mem_homogeneousMonogenicSubmodule _).2 ⟨?_, ?_⟩
  · rw [hodgeMMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, hodgeX_apply,
      hodgeXStar_apply]
    exact sub_mem (Submodule.smul_of_tower_mem _ _ (neg_mem
      (positionInnerOn_mem_homogeneous _ hP.2)))
      (Submodule.smul_of_tower_mem _ _ (neg_mem (positionOuterOn_mem_homogeneous _ hP.2)))
  · change polynomialDirac _ = 0
    rw [hodgeMMap_apply, polynomialDirac_hodgeX_add_hodgeXStar (Submodule.smul_mem _ _ hh)
      (Submodule.smul_mem _ _ hh), smul_smul, smul_smul]
    rw [← add_smul]
    ring_nf
    exact zero_smul _ _

theorem hodgeMSubmodule_le (s k : ℕ) :
    hodgeMSubmodule m s k ≤ homogeneousMonogenicSubmodule m k := by
  rcases k with _ | K
  · rw [hodgeMSubmodule_zero]; exact bot_le
  rw [hodgeMSubmodule_succ]
  rintro _ ⟨h, hh, rfl⟩
  exact hodgeMMap_mem_homogeneousMonogenic hh

theorem hodgeDeRham_le_homogeneousMonogenic (s k : ℕ) :
    hodgeDeRhamSubmodule m s k ≤ homogeneousMonogenicSubmodule m k :=
  inf_le_left

/-- Elements of grades `t ≠ t'` that agree vanish. -/
private theorem eq_zero_of_mem_grade_of_eq {t t' : ℕ} (htt : t ≠ t') {P Q : CliffordPolynomial m}
    (hP : P ∈ gradePolynomials m t) (hQ : Q ∈ gradePolynomials m t') (he : P = Q) : P = 0 := by
  rw [← polyGradeProj_of_mem hP, he, polyGradeProj_of_mem_of_ne hQ (Ne.symm htt)]

/-- `x h` has grade `s + 1`, `x* h` grade `s − 1`. -/
private theorem hodgeX_mem_grade {s K : ℕ} {h : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s K) : hodgeX m h ∈ gradePolynomials m (s + 1) := by
  rw [hodgeX_apply]
  exact neg_mem (positionOuterOn_mem_gradePolynomials _ (hodgeDeRham_le_formPolynomials _ _ hh).1)

private theorem hodgeXStar_mem_grade {s K : ℕ} {h : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s K) : hodgeXStar m h ∈ gradePolynomials m (s - 1) := by
  rw [hodgeXStar_apply]
  exact neg_mem (positionInnerOn_mem_gradePolynomials _ (hodgeDeRham_le_formPolynomials _ _ hh).1)

/-- If `x a + x* b = x a' + x* b'` with `a, b, a', b' ∈ H^s_K`, `1 ≤ s ≤ m − 1`, then `a = a'`,
`b = b'`: the grades `s + 1`, `s − 1` separate, and `x`, `x*` are injective on `H^s_K`. -/
private theorem hodgeX_add_hodgeXStar_inj {s K : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m)
    {a b a' b' : CliffordPolynomial m} (ha : a ∈ hodgeDeRhamSubmodule m s K)
    (hb : b ∈ hodgeDeRhamSubmodule m s K) (ha' : a' ∈ hodgeDeRhamSubmodule m s K)
    (hb' : b' ∈ hodgeDeRhamSubmodule m s K)
    (he : hodgeX m a + hodgeXStar m b = hodgeX m a' + hodgeXStar m b') : a = a' ∧ b = b' := by
  have hx : hodgeX m (a - a') = hodgeXStar m (b' - b) := by
    rw [map_sub, map_sub]
    rw [← sub_eq_zero] at he ⊢
    rw [← he]
    abel
  have h0 := eq_zero_of_mem_grade_of_eq (by omega) (hodgeX_mem_grade (sub_mem ha ha'))
    (hodgeXStar_mem_grade (sub_mem hb' hb)) hx
  have h1 : 𝔵⁺ (a - a') = 𝔵⁺ 0 := by
    rw [map_zero, ← neg_eq_zero, ← hodgeX_apply, h0]
  have h2 : 𝔵⁻ (b' - b) = 𝔵⁻ 0 := by
    rw [map_zero, ← neg_eq_zero, ← hodgeXStar_apply, ← hx, h0]
  have e1 := injOn_positionOuterOn (Or.inl (by omega)) (sub_mem ha ha') (zero_mem _) h1
  have e2 := injOn_positionInnerOn (Or.inl hs) (sub_mem hb' hb) (zero_mem _) h2
  exact ⟨sub_eq_zero.1 e1, (sub_eq_zero.1 e2).symm⟩

/-- **[DLS12, Lemma 3]**: for `1 ≤ s ≤ m − 1` and `k ≥ 1`, `xH^s_{k−1} ⊕ x*H^s_{k−1}` is direct and
`(xH^s_{k−1} ⊕ x*H^s_{k−1}) ∩ M_k = M_{s,k}`. -/
theorem hodgeX_sup_hodgeXStar_inf_monogenic {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m)
    (hk : 1 ≤ k) :
    Disjoint ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m))
        ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeXStar m)) ∧
      ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m) ⊔
          (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeXStar m)) ⊓
        homogeneousMonogenicSubmodule m k = hodgeMSubmodule m s k := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, hodgeMSubmodule_succ]
  refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    exact eq_zero_of_mem_grade_of_eq (by omega) (hodgeX_mem_grade ha) (hodgeXStar_mem_grade hb)
      he.symm
  · rintro P ⟨hP, hM⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hP
    have hD : polynomialDirac (hodgeX m a + hodgeXStar m b) = 0 :=
      ((mem_homogeneousMonogenicSubmodule _).1 hM).2
    rw [polynomialDirac_hodgeX_add_hodgeXStar ha hb] at hD
    have hc : ((K : ℝ) + m - s) ≠ 0 := by
      have : (s : ℝ) + 1 ≤ m := by exact_mod_cast hsm
      linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
    refine ⟨((K : ℝ) + m - s)⁻¹ • b, Submodule.smul_mem _ _ hb, ?_⟩
    rw [hodgeMMap_apply, smul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
    congr 1
    have : a = (-(((K : ℝ) + m - s)⁻¹ * ((K : ℝ) + s))) • b := by
      have h2 : ((K : ℝ) + m - s) • a = (-((K : ℝ) + s)) • b := by
        linear_combination (norm := module) hD
      calc a = ((K : ℝ) + m - s)⁻¹ • (((K : ℝ) + m - s) • a) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
        _ = _ := by rw [h2, smul_smul]; congr 1; ring
    rw [this, neg_mul, mul_comm]
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨?_, hodgeMMap_mem_homogeneousMonogenic hh⟩
    rw [hodgeMMap_apply]
    exact Submodule.add_mem_sup ⟨_, Submodule.smul_mem _ _ hh, rfl⟩
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩

/-- `x h`, `x* h ∈ (x + x*)H^s_K + M H^s_K` for `h ∈ H^s_K`, `m ≥ 1`: the system has determinant
`2K + m`. -/
private theorem hodgeX_mem_sup {s K : ℕ} (hm : 0 < m) {h : CliffordPolynomial m}
    (hh : h ∈ hodgeDeRhamSubmodule m s K) :
    hodgeX m h ∈ (hodgeDeRhamSubmodule m s K).map (hodgeX m + hodgeXStar m) ⊔
        (hodgeDeRhamSubmodule m s K).map (hodgeMMap m s K) ∧
      hodgeXStar m h ∈ (hodgeDeRhamSubmodule m s K).map (hodgeX m + hodgeXStar m) ⊔
        (hodgeDeRhamSubmodule m s K).map (hodgeMMap m s K) := by
  have hc : (2 * (K : ℝ) + m) ≠ 0 := by positivity
  constructor
  · refine Submodule.mem_sup.2 ⟨(hodgeX m + hodgeXStar m) ((((K : ℝ) + m - s) / (2 * K + m)) • h),
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, hodgeMMap m s K ((-1 / (2 * (K : ℝ) + m)) • h),
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, ?_⟩
    rw [hodgeMMap_apply, LinearMap.add_apply]
    simp only [map_smul, smul_smul]
    rw [show hodgeX m h = (1 : ℝ) • hodgeX m h from (one_smul _ _).symm]
    match_scalars <;> field_simp <;> ring
  · refine Submodule.mem_sup.2 ⟨(hodgeX m + hodgeXStar m) ((((K : ℝ) + s) / (2 * K + m)) • h),
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, hodgeMMap m s K ((1 / (2 * (K : ℝ) + m)) • h),
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, ?_⟩
    rw [hodgeMMap_apply, LinearMap.add_apply]
    simp only [map_smul, smul_smul]
    rw [show hodgeXStar m h = (1 : ℝ) • hodgeXStar m h from (one_smul _ _).symm]
    match_scalars <;> field_simp <;> ring

/-- **[DLS12, Lemma 4]**: for `1 ≤ s ≤ m − 1` and `k ≥ 1`,
`xH^s_{k−1} ⊕ x*H^s_{k−1} = (x + x*)H^s_{k−1} ⊕ M_{s,k}`. -/
theorem hodgeX_sup_hodgeXStar_eq (hm : 0 < m) {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m)
    (hk : 1 ≤ k) :
    (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m) ⊔
        (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeXStar m) =
      (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m) ⊔ hodgeMSubmodule m s k ∧
    Disjoint ((hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m))
      (hodgeMSubmodule m s k) := by
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel, hodgeMSubmodule_succ]
  refine ⟨le_antisymm (sup_le ?_ ?_) (sup_le ?_ ?_), ?_⟩
  · rintro _ ⟨h, hh, rfl⟩; exact (hodgeX_mem_sup hm hh).1
  · rintro _ ⟨h, hh, rfl⟩; exact (hodgeX_mem_sup hm hh).2
  · rintro _ ⟨h, hh, rfl⟩
    rw [LinearMap.add_apply]
    exact Submodule.add_mem_sup ⟨h, hh, rfl⟩ ⟨h, hh, rfl⟩
  · rintro _ ⟨h, hh, rfl⟩
    rw [hodgeMMap_apply]
    exact Submodule.add_mem_sup ⟨_, Submodule.smul_mem _ _ hh, rfl⟩
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩
  · rw [Submodule.disjoint_def]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, he⟩
    rw [hodgeMMap_apply, LinearMap.add_apply] at he
    obtain ⟨e1, e2⟩ := hodgeX_add_hodgeXStar_inj hs hsm (Submodule.smul_mem _ _ hb)
      (Submodule.smul_mem _ _ hb) ha ha he
    have hb0 : b = 0 := by
      have : (2 * (K : ℝ) + m) • b = 0 := by
        have h3 : ((K : ℝ) + m - s) • b - (-((K : ℝ) + s)) • b = 0 := by
          rw [e1, e2, sub_self]
        rw [← h3]
        module
      exact (smul_eq_zero.1 this).resolve_left (by positivity)
    simp [← e2, hb0]

/-- `M_{s,k} = 0` for `s = 0` and for `s ≥ m`. -/
theorem hodgeMSubmodule_eq_bot {s k : ℕ}
    (hs : s = 0 ∨ m ≤ s) : hodgeMSubmodule m s k = ⊥ := by
  rcases k with _ | K
  · exact hodgeMSubmodule_zero s
  rw [hodgeMSubmodule_succ, eq_bot_iff]
  rintro _ ⟨h, hh, rfl⟩
  rw [Submodule.mem_bot]
  have hP := hodgeDeRham_le_formPolynomials _ _ hh
  rcases hs with rfl | hs
  · rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [hodgeMMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hodgeXStar_apply, positionInnerOn_of_mem_grade_zero hP.1]
      simp
    · rw [hodgeDeRhamSubmodule_zero_left_eq_bot hK.ne'] at hh
      rw [(Submodule.mem_bot ℝ).1 hh, map_zero]
  · rcases hs.lt_or_eq with hs | rfl
    · rw [hodgeDeRhamSubmodule_eq_bot_of_lt hs] at hh
      rw [(Submodule.mem_bot ℝ).1 hh, map_zero]
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · rw [hodgeMMap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
        hodgeX_apply, positionOuterOn_of_mem_grade_top hP.1]
      simp
    · rw [hodgeDeRhamSubmodule_self_eq_bot hK.ne'] at hh
      rw [(Submodule.mem_bot ℝ).1 hh, map_zero]

/-- **[DLS12, proof of Theorem 2]**: `W^s_k = (x + x*)M_{s,k−1}`:
`(x + x*)((K + m − s)x* − (K + s)x) = (K + m − s)xx* − (K + s)x*x` is the map `w` of [DLS11]. -/
theorem hodgeWSubmodule_eq_map_hodgeMSubmodule (s k : ℕ) :
    hodgeWSubmodule m s k = (hodgeMSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m) := by
  by_cases hk : 2 ≤ k
  · obtain ⟨K, rfl⟩ : ∃ K, k = K + 2 := ⟨k - 2, by omega⟩
    rw [hodgeWSubmodule_add_two, show K + 2 - 1 = K + 1 by omega, hodgeMSubmodule_succ,
      ← Submodule.map_comp]
    congr 1
    refine LinearMap.ext fun P => ?_
    rw [LinearMap.comp_apply, hodgeMMap_apply, hodgeWMap_apply]
    simp only [LinearMap.add_apply, map_add, map_smul, hodgeX_apply, hodgeXStar_apply, map_neg,
      neg_neg, positionOuterOn_positionOuterOn_apply, positionInnerOn_positionInnerOn_apply,
      neg_zero, add_zero, zero_add]
    module
  · rw [hodgeWSubmodule_of_lt (by omega), show k - 1 = 0 by omega, hodgeMSubmodule_zero,
      Submodule.map_bot]

/-! ### Theorem 2 -/

/-- **`M̃_k = (⨁_{s=0}^m H^s_k) ⊕ (⨁_{s=1}^{m−1} M_{s,k})`** [DLS12, proof of Theorem 2]. -/
def hodgeMonogenicTilde (m k : ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  (⨆ s ∈ range (m + 1), hodgeDeRhamSubmodule m s k) ⊔ ⨆ s ∈ Icc 1 (m - 1), hodgeMSubmodule m s k

/-- The pieces of [DLS12, Theorem 2 (a)], over all `s`: `inl s ↦ H^s_k`, `inr s ↦ M_{s,k}` (zero
outside `0 ≤ s ≤ m`, resp. `1 ≤ s ≤ m − 1`). -/
def hodgeMonogenicPiece (m k : ℕ) : ℕ ⊕ ℕ → Submodule ℝ (CliffordPolynomial m) :=
  Sum.elim (fun s => hodgeDeRhamSubmodule m s k) fun s => hodgeMSubmodule m s k

/-- The pieces of [DLS12, Theorem 2 (b)], over all `s`: `inl s ↦ (x + x*)H^s_{k−1}`,
`inr s ↦ W^s_k`. -/
def hodgePositionPiece (m k : ℕ) : ℕ ⊕ ℕ → Submodule ℝ (CliffordPolynomial m) :=
  Sum.elim (fun s => if 1 ≤ k then
    (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m) else ⊥)
    fun s => hodgeWSubmodule m s k

private theorem hodgeDeRham_le_tilde (s k : ℕ) : hodgeDeRhamSubmodule m s k ≤ hodgeMonogenicTilde m k := by
  by_cases hs : s ≤ m
  · exact le_sup_of_le_left (le_iSup₂_of_le (f := fun s (_ : s ∈ range (m + 1)) =>
      hodgeDeRhamSubmodule m s k) s (mem_range.2 (by omega)) le_rfl)
  · rw [hodgeDeRhamSubmodule_eq_bot_of_lt (by omega)]
    exact bot_le

private theorem hodgeMSubmodule_le_tilde (s k : ℕ) : hodgeMSubmodule m s k ≤ hodgeMonogenicTilde m k := by
  by_cases hs : 1 ≤ s ∧ s ≤ m - 1
  · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun s (_ : s ∈ Icc 1 (m - 1)) =>
      hodgeMSubmodule m s k) s (mem_Icc.2 hs) le_rfl)
  · rw [hodgeMSubmodule_eq_bot (by omega)]
    exact bot_le

theorem hodgeMonogenicTilde_le (k : ℕ) :
    hodgeMonogenicTilde m k ≤ homogeneousMonogenicSubmodule m k :=
  sup_le (iSup₂_le fun s _ => hodgeDeRham_le_homogeneousMonogenic s k)
    (iSup₂_le fun s _ => hodgeMSubmodule_le s k)

private theorem hodgeMonogenicPiece_le_tilde (k : ℕ) (i : ℕ ⊕ ℕ) :
    hodgeMonogenicPiece m k i ≤ hodgeMonogenicTilde m k := by
  rcases i with s | s
  · exact hodgeDeRham_le_tilde s k
  · exact hodgeMSubmodule_le_tilde s k

private theorem iSup_hodgeMonogenicPiece (k : ℕ) :
    ⨆ i, hodgeMonogenicPiece m k i = hodgeMonogenicTilde m k := by
  refine le_antisymm (iSup_le (hodgeMonogenicPiece_le_tilde k)) (sup_le ?_ ?_)
  · exact iSup₂_le fun s _ => le_iSup (hodgeMonogenicPiece m k) (.inl s)
  · exact iSup₂_le fun s _ => le_iSup (hodgeMonogenicPiece m k) (.inr s)

/-- The harmonic `s`-forms of degree `k`, over all grades, are independent. -/
private theorem iSupIndep_harmonicFormSubmodule (k : ℕ) :
    iSupIndep fun t : ℕ => harmonicFormSubmodule m t k :=
  ClassicalAnalysis.iSupIndep_of_proj (fun t => polyGradeProj m t)
    (fun _ _ hP => polyGradeProj_of_mem (mem_harmonicFormSubmodule.1 hP).1.1)
    (fun _ _ hne _ hP => polyGradeProj_of_mem_of_ne (mem_harmonicFormSubmodule.1 hP).1.1 hne)

/-- **[DLS11, Lemma 3] over all grades**: the pieces `H^t_k, U^t_k, V^t_k, W^t_k` are
independent. -/
theorem iSupIndep_hodgePieces (k : ℕ) :
    iSupIndep fun c : ℕ × Fin 4 => hodgePieces m c.1 k c.2 := by
  refine ClassicalAnalysis.iSupIndep_of_fiber Prod.fst (iSupIndep_harmonicFormSubmodule k)
    (fun c => (hodge_decomposition c.1 k).2 ▸ le_iSup (hodgePieces m c.1 k) c.2) fun t => ?_
  have := (hodge_decomposition (m := m) t k).1.comp
    (f := fun i : {c : ℕ × Fin 4 // c.1 = t} => i.1.2)
    fun a b hab => Subtype.ext (Prod.ext (a.2.trans b.2.symm) hab)
  refine this.mono fun i => ?_
  obtain ⟨⟨t', a⟩, rfl⟩ := i
  exact le_rfl

/-- `M_{s,k} ≤ U^{s+1}_k ⊔ V^{s−1}_k` for `s ≥ 1`. -/
private theorem hodgeMSubmodule_le_UV {s k : ℕ} (hs : 1 ≤ s) :
    hodgeMSubmodule m s k ≤ hodgeUSubmodule m (s + 1) k ⊔ hodgeVSubmodule m (s - 1) k := by
  rcases k with _ | K
  · rw [hodgeMSubmodule_zero]; exact bot_le
  rw [hodgeMSubmodule_succ, hodgeUSubmodule_succ, hodgeVSubmodule_succ, Nat.sub_add_cancel hs]
  rintro _ ⟨h, hh, rfl⟩
  rw [hodgeMMap_apply, hodgeX_apply, hodgeXStar_apply]
  exact Submodule.add_mem_sup (neg_mem ⟨_, Submodule.smul_mem _ _ hh, rfl⟩)
    (neg_mem ⟨_, Submodule.smul_mem _ _ hh, rfl⟩)

/-- Where the pieces of Theorem 2 (a) lie among the `H, U, V, W` of the graded harmonic forms. -/
private def hodgeMonogenicIndex (m : ℕ) : ℕ ⊕ ℕ → Finset (ℕ × Fin 4)
  | .inl s => {(s, 0)}
  | .inr s => if 1 ≤ s ∧ s + 1 ≤ m then {(s + 1, 1), (s - 1, 2)} else ∅

/-- **[DLS12, Theorem 2 (a)]**, directness: the `H^s_k` and the `M_{s,k}` are independent. -/
theorem iSupIndep_hodgeMonogenicPiece (k : ℕ) : iSupIndep (hodgeMonogenicPiece m k) := by
  classical
  refine ClassicalAnalysis.iSupIndep_of_le_finset_sup (iSupIndep_hodgePieces (m := m) k)
    (hodgeMonogenicIndex m) (fun i j hij => ?_) fun i => ?_
  · rcases i with s | s <;> rcases j with t | t <;> simp only [hodgeMonogenicIndex]
    · rw [disjoint_singleton]
      exact fun h => hij (congrArg Sum.inl (Prod.mk.inj h).1)
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs with h1 h2 h2
      · rw [disjoint_left]
        intro c hc hc'
        simp only [mem_insert, mem_singleton] at hc hc'
        have hst : s ≠ t := fun h => hij (by rw [h])
        rcases hc with rfl | rfl <;> rcases hc' with h | h <;> simp only [Prod.mk.injEq] at h <;>
          omega
      all_goals simp
  · rcases i with s | s <;> simp only [hodgeMonogenicIndex]
    · simp only [sup_singleton]
      exact le_rfl
    · split_ifs with h
      · rw [sup_insert, sup_singleton]
        exact hodgeMSubmodule_le_UV h.1
      · rw [sup_empty, le_bot_iff]
        exact hodgeMSubmodule_eq_bot (by omega)

private theorem homogeneousMonogenic_le_harmonic (k : ℕ) :
    homogeneousMonogenicSubmodule m k ≤ homogeneousHarmonicSubmodule m k := fun f hf => by
  have hf' := (mem_homogeneousMonogenicSubmodule f).1 hf
  exact (mem_homogeneousHarmonicSubmodule f).2 ⟨hf'.1, PolynomialMonogenic.polynomialHarmonic f hf'.2⟩

/-- `Ker_k Δ = ⨁_t Ker^t_k Δ`, the grade decomposition. -/
private theorem homogeneousHarmonic_le_iSup_harmonicForm (k : ℕ) :
    homogeneousHarmonicSubmodule m k ≤ ⨆ t ∈ range (m + 1), harmonicFormSubmodule m t k := by
  intro P hP
  obtain ⟨hPk, hPh⟩ := (mem_homogeneousHarmonicSubmodule P).1 hP
  rw [← sum_polyGradeProj P]
  refine Submodule.sum_mem _ fun t ht => ?_
  refine (le_iSup₂_of_le (f := fun t (_ : t ∈ range (m + 1)) => harmonicFormSubmodule m t k) t ht
    le_rfl) ?_
  refine mem_harmonicFormSubmodule.2 ⟨⟨polyGradeProj_mem t P, polyGradeProj_mem_homogeneous t hPk⟩,
    ?_⟩
  rw [← polyGradeProj_polynomialLaplacian, hPh, map_zero]

/-- `x H^s_K, x* H^s_K ≤ M̃_{K+1} ⊕ (x + x*)M̃_K`, by Lemma 4 (`m ≥ 1`). -/
private theorem positionOuterInner_le_tilde (hm : 0 < m) (s K : ℕ) :
    (hodgeDeRhamSubmodule m s K).map 𝔵⁺ ≤
        hodgeMonogenicTilde m (K + 1) ⊔ (hodgeMonogenicTilde m K).map (hodgeX m + hodgeXStar m) ∧
      (hodgeDeRhamSubmodule m s K).map 𝔵⁻ ≤
        hodgeMonogenicTilde m (K + 1) ⊔ (hodgeMonogenicTilde m K).map (hodgeX m + hodgeXStar m) := by
  have hle : (hodgeDeRhamSubmodule m s K).map (hodgeX m + hodgeXStar m) ⊔
      (hodgeDeRhamSubmodule m s K).map (hodgeMMap m s K) ≤
      hodgeMonogenicTilde m (K + 1) ⊔ (hodgeMonogenicTilde m K).map (hodgeX m + hodgeXStar m) := by
    refine sup_le (le_sup_of_le_right (Submodule.map_mono (hodgeDeRham_le_tilde s K)))
      (le_sup_of_le_left ?_)
    rw [← hodgeMSubmodule_succ]
    exact hodgeMSubmodule_le_tilde s (K + 1)
  constructor
  · rintro _ ⟨h, hh, rfl⟩
    have := hle (hodgeX_mem_sup hm hh).1
    rw [hodgeX_apply] at this
    simpa using neg_mem this
  · rintro _ ⟨h, hh, rfl⟩
    have := hle (hodgeX_mem_sup hm hh).2
    rw [hodgeXStar_apply] at this
    simpa using neg_mem this

/-- **[DLS12, proof of Theorem 2]**: `Ker_k Δ ≤ M̃_k ⊕ (x + x*)M̃_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem homogeneousHarmonic_le_tilde (hm : 0 < m) (K : ℕ) :
    homogeneousHarmonicSubmodule m (K + 1) ≤
      hodgeMonogenicTilde m (K + 1) ⊔ (hodgeMonogenicTilde m K).map (hodgeX m + hodgeXStar m) := by
  refine (homogeneousHarmonic_le_iSup_harmonicForm (K + 1)).trans (iSup₂_le fun t _ => ?_)
  rw [← (hodge_decomposition t (K + 1)).2]
  refine iSup_le fun a => ?_
  fin_cases a
  · exact le_sup_of_le_left (hodgeDeRham_le_tilde t (K + 1))
  · change hodgeUSubmodule m t (K + 1) ≤ _
    rcases t with _ | t
    · rw [hodgeUSubmodule_zero_left]; exact bot_le
    · rw [hodgeUSubmodule_succ]
      exact (positionOuterInner_le_tilde hm t K).1
  · change hodgeVSubmodule m t (K + 1) ≤ _
    rw [hodgeVSubmodule_succ]
    exact (positionOuterInner_le_tilde hm (t + 1) K).2
  · change hodgeWSubmodule m t (K + 1) ≤ _
    rw [hodgeWSubmodule_eq_map_hodgeMSubmodule, Nat.add_sub_cancel]
    exact le_sup_of_le_right (Submodule.map_mono (hodgeMSubmodule_le_tilde t K))

/-- `Ker_0 Δ ≤ M̃_0`. -/
private theorem homogeneousHarmonic_zero_le_tilde :
    homogeneousHarmonicSubmodule m 0 ≤ hodgeMonogenicTilde m 0 := by
  refine (homogeneousHarmonic_le_iSup_harmonicForm 0).trans (iSup₂_le fun t _ => ?_)
  rw [← (hodge_decomposition t 0).2]
  refine iSup_le fun a => ?_
  fin_cases a
  · exact hodgeDeRham_le_tilde t 0
  · change hodgeUSubmodule m t 0 ≤ _
    rw [hodgeUSubmodule_zero_right]; exact bot_le
  · change hodgeVSubmodule m t 0 ≤ _
    rw [hodgeVSubmodule_zero]; exact bot_le
  · change hodgeWSubmodule m t 0 ≤ _
    rw [hodgeWSubmodule_of_lt (by omega)]; exact bot_le

/-- **[DLS12, Theorem 2 (a)]**: `M_k = M̃_k = (⨁_{s=0}^m H^s_k) ⊕ (⨁_{s=1}^{m−1} M_{s,k})`,
`m ≥ 1`. -/
theorem homogeneousMonogenic_eq_tilde (hm : 0 < m) (k : ℕ) :
    homogeneousMonogenicSubmodule m k = hodgeMonogenicTilde m k := by
  refine le_antisymm ?_ (hodgeMonogenicTilde_le k)
  rcases k with _ | K
  · exact (homogeneousMonogenic_le_harmonic 0).trans homogeneousHarmonic_zero_le_tilde
  intro P hP
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1
    (homogeneousHarmonic_le_tilde hm K (homogeneousMonogenic_le_harmonic (K + 1) hP))
  have hb' : b ∈ homogeneousMonogenicPositionSubmodule m K := by
    have := Submodule.map_mono (f := hodgeX m + hodgeXStar m) (hodgeMonogenicTilde_le K) hb
    rwa [map_hodgeX_add_hodgeXStar] at this
  have hbM : b ∈ homogeneousMonogenicSubmodule m (K + 1) := by
    have := sub_mem hP (hodgeMonogenicTilde_le (K + 1) ha)
    rwa [add_sub_cancel_left] at this
  rw [Submodule.disjoint_def.1 (homogeneousMonogenic_disjoint_position hm) b hbM hb', add_zero]
  exact ha

/-- **[DLS12, Theorem 2 (a)]**, directness over the paper's index sets `0 ≤ s ≤ m`,
`1 ≤ s ≤ m − 1`. -/
theorem iSupIndep_hodgeMonogenic_sum (k : ℕ) :
    iSupIndep (Sum.elim (fun s : range (m + 1) => hodgeDeRhamSubmodule m s k)
      fun s : Icc 1 (m - 1) => hodgeMSubmodule m s k) :=
  ((iSupIndep_hodgeMonogenicPiece k).comp
    (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)).mono fun i => by
    rcases i with s | s <;> exact le_rfl

/-- **[DLS12, p. 4]**: `M_k = {P ∈ P*_k : (d + d*)P = 0}`. -/
theorem mem_homogeneousMonogenic_iff {k : ℕ} {P : CliffordPolynomial m} :
    P ∈ homogeneousMonogenicSubmodule m k ↔
      P ∈ homogeneousCliffordSubmodule m k ∧ 𝔡⁺ P + 𝔡⁻ P = 0 := by
  rw [mem_homogeneousMonogenicSubmodule, PolynomialMonogenic,
    polynomialDirac_eq_diracOuterOn_add_diracInnerOn]

/-- **[DLS12, Theorem 2 (b)]**: `(x + x*)M_K = (⨁_s (x + x*)H^s_K) ⊕ (⨁_{s=1}^{m−1} W^s_{K+1})`. -/
theorem map_homogeneousMonogenic_eq (hm : 0 < m) (K : ℕ) :
    (homogeneousMonogenicSubmodule m K).map (hodgeX m + hodgeXStar m) =
      (⨆ s ∈ range (m + 1), (hodgeDeRhamSubmodule m s K).map (hodgeX m + hodgeXStar m)) ⊔
        ⨆ s ∈ Icc 1 (m - 1), hodgeWSubmodule m s (K + 1) := by
  rw [homogeneousMonogenic_eq_tilde hm, hodgeMonogenicTilde, Submodule.map_sup]
  congr 1
  · simp only [Submodule.map_iSup]
  · simp only [Submodule.map_iSup, hodgeWSubmodule_eq_map_hodgeMSubmodule, Nat.add_sub_cancel]

private theorem hodgePositionPiece_succ (K : ℕ) :
    hodgePositionPiece m (K + 1) =
      fun i => (hodgeMonogenicPiece m K i).map (hodgeX m + hodgeXStar m) := by
  funext i
  rcases i with s | s
  · simp [hodgePositionPiece, hodgeMonogenicPiece]
  · simp [hodgePositionPiece, hodgeMonogenicPiece, hodgeWSubmodule_eq_map_hodgeMSubmodule]

/-- **[DLS12, Theorem 2 (b)]**, directness. -/
theorem iSupIndep_hodgePositionPiece (hm : 0 < m) (k : ℕ) :
    iSupIndep (hodgePositionPiece m k) := by
  rcases k with _ | K
  · refine (iSupIndep_hodgeMonogenicPiece (m := m) 0).mono fun i => ?_
    rcases i with s | s
    · simp [hodgePositionPiece]
    · simp [hodgePositionPiece, hodgeWSubmodule_of_lt]
  rw [hodgePositionPiece_succ]
  exact ClassicalAnalysis.iSupIndep.map_of_injective (iSupIndep_hodgeMonogenicPiece K) _
    (hodgeX_add_hodgeXStar_injective hm)

/-- **[DLS12, Theorem 2 (b)]**, directness over the paper's index sets, `k ≥ 1`. -/
theorem iSupIndep_hodgePosition_sum (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    iSupIndep (Sum.elim (fun s : range (m + 1) =>
      (hodgeDeRhamSubmodule m s (k - 1)).map (hodgeX m + hodgeXStar m))
      fun s : Icc 1 (m - 1) => hodgeWSubmodule m s k) :=
  ((iSupIndep_hodgePositionPiece hm k).comp
    (Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩)).mono fun i => by
    rcases i with s | s
    · simp [hodgePositionPiece, hk]
    · exact le_rfl

/-- **[DLS12, p. 5]**: `Ker_k Δ = M_k ⊕ (x + x*)M_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem homogeneousHarmonic_eq_monogenic_sup (hm : 0 < m) (K : ℕ) :
    homogeneousHarmonicSubmodule m (K + 1) = homogeneousMonogenicSubmodule m (K + 1) ⊔
        (homogeneousMonogenicSubmodule m K).map (hodgeX m + hodgeXStar m) ∧
      Disjoint (homogeneousMonogenicSubmodule m (K + 1))
        ((homogeneousMonogenicSubmodule m K).map (hodgeX m + hodgeXStar m)) := by
  rw [map_hodgeX_add_hodgeXStar]
  exact homogeneousHarmonic_fischer_directSum hm

/-- **[DLS12, proof of Theorem 2]**: `Ker_k Δ = M̃_k ⊕ (x + x*)M̃_{k−1}`, `k ≥ 1`, `m ≥ 1`. -/
theorem homogeneousHarmonic_eq_sup_tilde (hm : 0 < m) (K : ℕ) :
    homogeneousHarmonicSubmodule m (K + 1) = hodgeMonogenicTilde m (K + 1) ⊔
        (hodgeMonogenicTilde m K).map (hodgeX m + hodgeXStar m) ∧
      Disjoint (hodgeMonogenicTilde m (K + 1))
        ((hodgeMonogenicTilde m K).map (hodgeX m + hodgeXStar m)) := by
  rw [← homogeneousMonogenic_eq_tilde hm, ← homogeneousMonogenic_eq_tilde hm]
  exact homogeneousHarmonic_eq_monogenic_sup hm K

/-- `M_{s,k}` is `O(m)`-invariant: `(K + m − s)x* − (K + s)x` commutes with the action. -/
private theorem hodgeMMap_formOrthogonalAction (s K : ℕ) (A : Matrix.orthogonalGroup (Fin m) ℝ)
    (P : CliffordPolynomial m) :
    hodgeMMap m s K (formOrthogonalAction A P) = formOrthogonalAction A (hodgeMMap m s K P) := by
  simp only [hodgeMMap, LinearMap.sub_apply, LinearMap.smul_apply, hodgeX_apply, hodgeXStar_apply,
    map_sub, map_smul, map_neg, positionOuterOn_formOrthogonalAction,
    positionInnerOn_formOrthogonalAction]

/-- `(K + m − s)x* − (K + s)x` is injective on `H^s_K`, `1 ≤ s ≤ m − 1`. -/
theorem injOn_hodgeMMap {s K : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) :
    Set.InjOn (hodgeMMap m s K) (hodgeDeRhamSubmodule m s K) := by
  intro a ha b hb hab
  rw [hodgeMMap_apply, hodgeMMap_apply] at hab
  obtain ⟨e1, -⟩ := hodgeX_add_hodgeXStar_inj hs hsm (Submodule.smul_mem _ _ ha)
    (Submodule.smul_mem _ _ ha) (Submodule.smul_mem _ _ hb) (Submodule.smul_mem _ _ hb) hab
  have hc : (-((K : ℝ) + s)) ≠ 0 := by
    have : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith [(K.cast_nonneg : (0 : ℝ) ≤ K)]
  exact smul_right_injective _ hc e1

/-- **[DLS12, Theorem 2]**: `M_{s,k} ≅ H^s_{k−1}`, `1 ≤ s ≤ m − 1`, `k ≥ 1`. -/
def hodgeMEquiv {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 1 ≤ k) :
    hodgeDeRhamSubmodule m s (k - 1) ≃ₗ[ℝ] hodgeMSubmodule m s k :=
  (linearEquivMapOfInjOn _ _ (injOn_hodgeMMap hs hsm)).trans
    (LinearEquiv.ofEq _ _ (by rw [hodgeMSubmodule, ite_eq_left hk]))

theorem hodgeMEquiv_apply {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 1 ≤ k)
    (P : hodgeDeRhamSubmodule m s (k - 1)) :
    (hodgeMEquiv hs hsm hk P : CliffordPolynomial m) = hodgeMMap m s (k - 1) P :=
  rfl

/-- **[DLS12, Theorem 2]**: `M_{s,k}` is an irreducible `O(m)`-module, `m ≥ 1`. -/
theorem hodgeMSubmodule_eq_bot_or_eq_of_invariant (hm : 0 < m) {s k : ℕ}
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeMSubmodule m s k)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeMSubmodule m s k := by
  rcases k with _ | K
  · rw [hodgeMSubmodule_zero] at hV ⊢
    exact Or.inl (le_bot_iff.1 hV)
  rw [hodgeMSubmodule_succ] at hV ⊢
  exact map_eq_bot_or_eq_of_invariant hm _ (hodgeMMap_formOrthogonalAction s K) hV hinv

/-! ### Lemma 1 (b)–(d) as `O(m)`-isomorphisms -/

/-- **[DLS12, Lemma 1 (b)]**: `x ∧ : H^{s−1}_{k−1} ≅ U^s_k` commutes with `O(m)`. -/
theorem hodgeUEquiv_formOrthogonalAction {s k : ℕ} (hs : 1 ≤ s) (hsm : s ≤ m) (hk : 1 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m (s - 1) (k - 1)) :
    (hodgeUEquiv hs hsm hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeUEquiv hs hsm hk P) :=
  positionOuterOn_formOrthogonalAction A P

/-- **[DLS12, Lemma 1 (c)]**: `x · : H^{s+1}_{k−1} ≅ V^s_k` commutes with `O(m)`. -/
theorem hodgeVEquiv_formOrthogonalAction {s k : ℕ} (hk : 1 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m (s + 1) (k - 1)) :
    (hodgeVEquiv hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeVEquiv hk P) :=
  positionInnerOn_formOrthogonalAction A P

/-- **[DLS12, Lemma 1 (d)]**: `w : H^s_{k−2} ≅ W^s_k` commutes with `O(m)`. -/
theorem hodgeWEquiv_formOrthogonalAction {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 2 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s (k - 2)) :
    (hodgeWEquiv hs hsm hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeWEquiv hs hsm hk P) :=
  hodgeWMap_formOrthogonalAction s (k - 2) A P

/-- **[DLS12, Theorem 2]**: `M_{s,k} ≅ H^s_{k−1}` commutes with `O(m)`. -/
theorem hodgeMEquiv_formOrthogonalAction {s k : ℕ} (hs : 1 ≤ s) (hsm : s + 1 ≤ m) (hk : 1 ≤ k)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : hodgeDeRhamSubmodule m s (k - 1)) :
    (hodgeMEquiv hs hsm hk ⟨formOrthogonalAction A P, formOrthogonalAction_mem_hodgeDeRham A P.2⟩ :
      CliffordPolynomial m) = formOrthogonalAction A (hodgeMEquiv hs hsm hk P) :=
  hodgeMMap_formOrthogonalAction s (k - 1) A P

/-! ### (8) and the finer decomposition -/

/-- **The pieces of (8)**: `((k, p), true) ↦ r^{2p}M_k`, `((k, p), false) ↦ r^{2p}(x + x*)M_{k−1}`
(`0` for `k = 0`). -/
def monogenicFischerPiece (m : ℕ) (c : (ℕ × ℕ) × Bool) : Submodule ℝ (CliffordPolynomial m) :=
  radialFormPiece (if c.2 then homogeneousMonogenicSubmodule m c.1.1 else
    if 1 ≤ c.1.1 then (homogeneousMonogenicSubmodule m (c.1.1 - 1)).map (hodgeX m + hodgeXStar m)
      else ⊥) c.1.2

/-- `r^{2p}H_k`, the pieces of the Clifford Fischer decomposition (1). -/
private abbrev radialHarmonic (m : ℕ) (c : ℕ × ℕ) : Submodule ℝ (CliffordPolynomial m) :=
  radialFormPiece (homogeneousHarmonicSubmodule m c.1) c.2

private theorem iSupIndep_homogeneous :
    iSupIndep fun d : ℕ => (homogeneousCliffordSubmodule m d).restrictScalars ℝ :=
  ClassicalAnalysis.iSupIndep_of_proj
    (fun d => (cliffordHomogeneousComponent (n := m) d).restrictScalars ℝ)
    (fun d P hP => by
      simp [cliffordHomogeneousComponent_of_mem (Submodule.restrictScalars_mem ℝ _ _ |>.1 hP)])
    (fun d d' hne P hP => by
      simp [cliffordHomogeneousComponent_of_mem (Submodule.restrictScalars_mem ℝ _ _ |>.1 hP),
        Ne.symm hne])

/-- `r^{2p}H_k` are independent, `m ≥ 1`. -/
private theorem iSupIndep_radialHarmonic (hm : 0 < m) : iSupIndep (radialHarmonic m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber (fun c => c.1 + 2 * c.2) iSupIndep_homogeneous
    (fun c => ?_) fun d => ?_
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [polynomialRadiusPowerLinearMap_apply]
    exact polynomialRadiusPower_mem_homogeneous _ ((mem_homogeneousHarmonicSubmodule Q).1 hQ).1
  · have := (radialHarmonicCliffordPiece_iSupIndep hm d).comp
      (f := fun c : {c : ℕ × ℕ // c.1 + 2 * c.2 = d} => (⟨c.1.2, by omega⟩ : Fin (d / 2 + 1)))
      fun a b hab => by
        have h1 := a.2
        have h2 := b.2
        have h3 : a.1.2 = b.1.2 := congrArg Fin.val hab
        exact Subtype.ext (Prod.ext (by omega) h3)
    refine this.mono fun c => ?_
    obtain ⟨⟨k, p⟩, hc⟩ := c
    change radialFormPiece _ _ ≤ (homogeneousHarmonicSubmodule m (d - 2 * p)).map _
    rw [show d - 2 * p = k by simp only at hc; omega]

/-- `r^{2p}H_k` span, `m ≥ 1`. -/
private theorem iSup_radialHarmonic (hm : 0 < m) : ⨆ c, radialHarmonic m c = ⊤ := by
  refine eq_top_iff.2 fun P _ => ?_
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  rw [← hN N le_rfl]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hd : cliffordHomogeneousComponent d P ∈
      (homogeneousCliffordSubmodule m d).restrictScalars ℝ := cliffordHomogeneousComponent_mem d P
  rw [← iSup_radialHarmonicCliffordPiece hm d] at hd
  refine (iSup_le fun j => ?_ : _ ≤ ⨆ c, radialHarmonic m c) hd
  exact le_iSup (radialHarmonic m) (d - 2 * (j : ℕ), (j : ℕ))

private theorem disjoint_radialFormPiece (hm : 0 < m) {A B : Submodule ℝ (CliffordPolynomial m)}
    (h : Disjoint A B) (p : ℕ) : Disjoint (radialFormPiece A p) (radialFormPiece B p) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  simp only [polynomialRadiusPowerLinearMap_apply] at hba ⊢
  rw [polynomialRadiusPower_injective hm p hba] at hb
  rw [Submodule.disjoint_def.1 h a ha hb, polynomialRadiusPower_zero_value]

private theorem monogenicFischerPiece_le (hm : 0 < m) (c : (ℕ × ℕ) × Bool) :
    monogenicFischerPiece m c ≤ radialHarmonic m c.1 := by
  obtain ⟨⟨k, p⟩, b⟩ := c
  refine Submodule.map_mono ?_
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    split_ifs with hk
    · obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, map_hodgeX_add_hodgeXStar,
        homogeneousHarmonicSubmodule_eq_sup_monogenic_position hm]
      exact le_sup_right
    · exact bot_le
  · exact homogeneousMonogenic_le_harmonic k


/-- **[DLS12, (8)]**, directness: the pieces `r^{2p}M_k`, `r^{2p}(x + x*)M_{k−1}` are
independent, `m ≥ 1`. -/
theorem iSupIndep_monogenicFischerPiece (hm : 0 < m) : iSupIndep (monogenicFischerPiece m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber Prod.fst (iSupIndep_radialHarmonic hm)
    (monogenicFischerPiece_le hm) fun c => ?_
  obtain ⟨k, p⟩ := c
  refine ClassicalAnalysis.iSupIndep_of_ne_bot_pair fun i j hij _ _ => ?_
  obtain ⟨⟨c₁, b₁⟩, h₁⟩ := i
  obtain ⟨⟨c₂, b₂⟩, h₂⟩ := j
  simp only at h₁ h₂
  subst h₁ h₂
  have hb : b₁ ≠ b₂ := fun h => hij (by rw [h])
  refine ⟨?_, fun l _ => ?_⟩
  · have hd : Disjoint (homogeneousMonogenicSubmodule m k)
        (if 1 ≤ k then (homogeneousMonogenicSubmodule m (k - 1)).map (hodgeX m + hodgeXStar m)
          else ⊥) := by
      split_ifs with hk
      · obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel]
        exact (homogeneousHarmonic_eq_monogenic_sup hm K).2
      · exact disjoint_bot_right
    cases b₁ <;> cases b₂
    · exact absurd rfl hb
    · exact (disjoint_radialFormPiece hm hd p).symm
    · exact disjoint_radialFormPiece hm hd p
    · exact absurd rfl hb
  · obtain ⟨⟨c, b⟩, hc⟩ := l
    simp only at hc
    subst hc
    cases b <;> cases b₁ <;> cases b₂ <;> simp_all

/-- **[DLS12, (8)]**: `P* = ⨁_{k,p} r^{2p}(M_k ⊕ (x + x*)M_{k−1})`, the spanning half, `m ≥ 1`. -/
theorem iSup_monogenicFischerPiece (hm : 0 < m) : ⨆ c, monogenicFischerPiece m c = ⊤ := by
  rw [eq_top_iff, ← iSup_radialHarmonic hm]
  refine iSup_le fun c => ?_
  obtain ⟨k, p⟩ := c
  have h1 : monogenicFischerPiece m ((k, p), true) ≤ ⨆ c, monogenicFischerPiece m c :=
    le_iSup _ _
  have h2 : monogenicFischerPiece m ((k, p), false) ≤ ⨆ c, monogenicFischerPiece m c :=
    le_iSup _ _
  refine le_trans ?_ (sup_le h1 h2)
  rcases k with _ | K
  · refine le_sup_of_le_left (Submodule.map_mono fun P hP => ?_)
    exact mem_homogeneousMonogenicSubmodule_zero ((mem_homogeneousHarmonicSubmodule P).1 hP).1
  · change Submodule.map _ _ ≤ Submodule.map _ _ ⊔ Submodule.map _ _
    rw [← Submodule.map_sup, homogeneousHarmonicSubmodule_eq_sup_monogenic_position hm]
    refine Submodule.map_mono (sup_le le_sup_left (le_sup_of_le_right ?_))
    simp only [Bool.false_eq_true, ite_false, Nat.add_sub_cancel, ite_true,
      le_add_iff_nonneg_left, zero_le, map_hodgeX_add_hodgeXStar]
    exact le_rfl

/-- **The finer decomposition** after [DLS12, Theorem 2]: for `c = ((k, p), i)` the piece
`r^{2p}N`, `N` running through the pieces `H^s_k`, `M_{s,k}` of Theorem 2 (a) (`i = inl _`) and
`(x + x*)H^s_{k−1}`, `W^s_k` of Theorem 2 (b) (`i = inr _`). -/
def hodgeFinePiece (m : ℕ) (c : (ℕ × ℕ) × ((ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ))) :
    Submodule ℝ (CliffordPolynomial m) :=
  radialFormPiece (Sum.elim (hodgeMonogenicPiece m c.1.1) (hodgePositionPiece m c.1.1) c.2) c.1.2

private theorem hodgePositionPiece_le (k : ℕ) (i : ℕ ⊕ ℕ) :
    hodgePositionPiece m k i ≤ if 1 ≤ k then
      (homogeneousMonogenicSubmodule m (k - 1)).map (hodgeX m + hodgeXStar m) else ⊥ := by
  rcases k with _ | K
  · rcases i with s | s
    · simp [hodgePositionPiece]
    · simp [hodgePositionPiece, hodgeWSubmodule_of_lt]
  rw [hodgePositionPiece_succ]
  simp only [le_add_iff_nonneg_left, zero_le, ite_true, Nat.add_sub_cancel]
  exact Submodule.map_mono ((hodgeMonogenicPiece_le_tilde K i).trans (hodgeMonogenicTilde_le K))

/-- **[DLS12, after Theorem 2]**, directness of the finer decomposition, `m ≥ 1`. -/
theorem iSupIndep_hodgeFinePiece (hm : 0 < m) : iSupIndep (hodgeFinePiece m) := by
  refine ClassicalAnalysis.iSupIndep_of_fiber (fun c => (c.1, c.2.isLeft))
    (iSupIndep_monogenicFischerPiece hm) (fun c => ?_) fun d => ?_
  · obtain ⟨⟨k, p⟩, i | i⟩ := c
    · exact Submodule.map_mono ((hodgeMonogenicPiece_le_tilde k i).trans (hodgeMonogenicTilde_le k))
    · exact Submodule.map_mono (hodgePositionPiece_le k i)
  obtain ⟨⟨k, p⟩, b⟩ := d
  let g : {c : (ℕ × ℕ) × ((ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)) // (c.1, c.2.isLeft) = ((k, p), b)} → ℕ ⊕ ℕ :=
    fun c => Sum.elim id id c.1.2
  have hg : Function.Injective g := by
    rintro ⟨⟨c, i⟩, hi⟩ ⟨⟨c', i'⟩, hi'⟩ h
    simp only [Prod.mk.injEq] at hi hi'
    obtain ⟨rfl, hi⟩ := hi
    obtain ⟨rfl, hi'⟩ := hi'
    apply Subtype.ext
    simp only [g] at h
    rcases i with i | i <;> rcases i' with i' | i' <;> simp_all
  have hinj : Function.Injective (polynomialRadiusPowerLinearMap (n := m) p) := fun a b h =>
    polynomialRadiusPower_injective hm p (by simpa [polynomialRadiusPowerLinearMap_apply] using h)
  cases b
  · have := (ClassicalAnalysis.iSupIndep.map_of_injective
      (iSupIndep_hodgePositionPiece hm k) _ hinj).comp hg
    refine this.mono fun c => ?_
    obtain ⟨⟨c, i | i⟩, hc⟩ := c <;> simp only [Prod.mk.injEq, Sum.isLeft_inl, Sum.isLeft_inr] at hc
    · exact absurd hc.2 (by decide)
    · obtain ⟨rfl, -⟩ := hc
      exact le_rfl
  · have := (ClassicalAnalysis.iSupIndep.map_of_injective
      (iSupIndep_hodgeMonogenicPiece (m := m) k) _ hinj).comp hg
    refine this.mono fun c => ?_
    obtain ⟨⟨c, i | i⟩, hc⟩ := c <;> simp only [Prod.mk.injEq, Sum.isLeft_inl, Sum.isLeft_inr] at hc
    · obtain ⟨rfl, -⟩ := hc
      exact le_rfl
    · exact absurd hc.2 (by decide)

/-- **[DLS12, after Theorem 2]**, the finer decomposition spans `P*`, `m ≥ 1`. -/
theorem iSup_hodgeFinePiece (hm : 0 < m) : ⨆ c, hodgeFinePiece m c = ⊤ := by
  rw [eq_top_iff, ← iSup_monogenicFischerPiece hm]
  refine iSup_le fun d => ?_
  obtain ⟨⟨k, p⟩, b⟩ := d
  cases b
  · change Submodule.map _ _ ≤ _
    simp only [Bool.false_eq_true, ite_false]
    split_ifs with hk
    · obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
      rw [Nat.add_sub_cancel, homogeneousMonogenic_eq_tilde hm, ← iSup_hodgeMonogenicPiece,
        Submodule.map_iSup, Submodule.map_iSup]
      refine iSup_le fun i => ?_
      have : (hodgeMonogenicPiece m K i).map (hodgeX m + hodgeXStar m) =
          hodgePositionPiece m (K + 1) i := by rw [hodgePositionPiece_succ]
      rw [this]
      exact le_iSup (hodgeFinePiece m) ((K + 1, p), .inr i)
    · rw [Submodule.map_bot]
      exact bot_le
  · change Submodule.map _ _ ≤ _
    simp only [ite_true]
    rw [homogeneousMonogenic_eq_tilde hm, ← iSup_hodgeMonogenicPiece, Submodule.map_iSup]
    exact iSup_le fun i => le_iSup (hodgeFinePiece m) ((k, p), .inl i)

/-- `r^{2p}` commutes with the action of `O(m)`. -/
private theorem polynomialRadiusPowerLinearMap_formOrthogonalAction (p : ℕ)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (P : CliffordPolynomial m) :
    polynomialRadiusPowerLinearMap p (formOrthogonalAction A P) =
      formOrthogonalAction A (polynomialRadiusPowerLinearMap p P) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [polynomialRadiusPowerLinearMap_apply, polynomialRadiusPower_succ] at ih ⊢
    rw [ih, polynomialRadiusSq_formOrthogonalAction]

/-- **[DLS12, after Theorem 2]**: the pieces of the finer decomposition are irreducible
`O(m)`-modules, `m ≥ 1`. -/
theorem hodgeFinePiece_eq_bot_or_eq_of_invariant (hm : 0 < m) (c : (ℕ × ℕ) × ((ℕ ⊕ ℕ) ⊕ (ℕ ⊕ ℕ)))
    {V : Submodule ℝ (CliffordPolynomial m)} (hV : V ≤ hodgeFinePiece m c)
    (hinv : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ, ∀ P ∈ V, formOrthogonalAction A P ∈ V) :
    V = ⊥ ∨ V = hodgeFinePiece m c := by
  -- every piece is `⊥` or the image of some `H^{s'}_{k'}` under an equivariant map
  have key : hodgeFinePiece m c = ⊥ ∨ ∃ (s' k' : ℕ) (f : Module.End ℝ (CliffordPolynomial m)),
      (∀ A P, f (formOrthogonalAction A P) = formOrthogonalAction A (f P)) ∧
        hodgeFinePiece m c = (hodgeDeRhamSubmodule m s' k').map f := by
    rcases c with ⟨⟨k, p⟩, ⟨s | s⟩ | ⟨s | s⟩⟩
    · refine Or.inr ⟨s, k, polynomialRadiusPowerLinearMap p,
        polynomialRadiusPowerLinearMap_formOrthogonalAction p, rfl⟩
    · rcases k with _ | K
      · left
        change Submodule.map _ (hodgeMSubmodule m s 0) = ⊥
        rw [hodgeMSubmodule_zero, Submodule.map_bot]
      · refine Or.inr ⟨s, K, polynomialRadiusPowerLinearMap p * hodgeMMap m s K, fun A P => ?_, ?_⟩
        · simp only [mul_apply_eq_comp, hodgeMMap_formOrthogonalAction,
            polynomialRadiusPowerLinearMap_formOrthogonalAction]
        · change Submodule.map _ (hodgeMSubmodule m s (K + 1)) = _
          rw [hodgeMSubmodule_succ, Module.End.mul_eq_comp, Submodule.map_comp]
    · rcases k with _ | K
      · left
        change Submodule.map _ (hodgePositionPiece m 0 (.inl s)) = ⊥
        simp [hodgePositionPiece]
      · refine Or.inr ⟨s, K, polynomialRadiusPowerLinearMap p * (hodgeX m + hodgeXStar m),
          fun A P => ?_, ?_⟩
        · simp only [mul_apply_eq_comp, LinearMap.add_apply, map_add, hodgeX_apply,
            hodgeXStar_apply, map_neg, positionOuterOn_formOrthogonalAction,
            positionInnerOn_formOrthogonalAction,
            polynomialRadiusPowerLinearMap_formOrthogonalAction]
        · change Submodule.map _ (hodgePositionPiece m (K + 1) (.inl s)) = _
          simp only [hodgePositionPiece, Sum.elim_inl, le_add_iff_nonneg_left, zero_le, ite_true,
            Nat.add_sub_cancel]
          rw [Module.End.mul_eq_comp, Submodule.map_comp]
    · by_cases hk : 2 ≤ k
      · refine Or.inr ⟨s, k - 2, polynomialRadiusPowerLinearMap p * hodgeWMap m s (k - 2),
          fun A P => ?_, ?_⟩
        · simp only [mul_apply_eq_comp, hodgeWMap_formOrthogonalAction,
            polynomialRadiusPowerLinearMap_formOrthogonalAction]
        · change Submodule.map _ (hodgeWSubmodule m s k) = _
          rw [hodgeWSubmodule_eq_map hk, Module.End.mul_eq_comp, Submodule.map_comp]
      · left
        change Submodule.map _ (hodgeWSubmodule m s k) = ⊥
        rw [hodgeWSubmodule_of_lt (by omega), Submodule.map_bot]
  rcases key with h | ⟨s', k', f, hf, h⟩
  · rw [h] at hV ⊢
    exact Or.inl (le_bot_iff.1 hV)
  · rw [h] at hV ⊢
    exact map_eq_bot_or_eq_of_invariant hm f hf hV hinv

end CliffordAnalysis
