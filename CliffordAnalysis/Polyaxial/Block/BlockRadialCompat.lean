/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.Block.BlockJacobiIteration

/-!
# Radial operators: the action on the coefficient vectors

[DSS92, II.2.3.4, p. 239; II.4, (4.1)–(4.2), p. 256]: the operators `x_j`, `r_j²` and the Jacobi
factors act on the radial combinations `R_u P = ∑_{|x|=d} u_x r^{2i(x)} x^{σ(x)} P` through linear
maps of the coefficient vectors `u`, independent of `P`. This file sets up that bookkeeping.

* `PolyRadialCompat m L d e` — `L(R_u P) = R_{Lᵥ u} P` for a linear `Lᵥ`, from codegree `d` to
  `e`; closed under `id`, composition, sums, scalar multiples, negation and differences
  (`PolyRadialCompat.id`, `.comp`, `.add`, `.smul`, `.neg`, `.sub`, `.sum`, `.congr_fun`,
  `.congr_degree`).
* `polyPositionVec j`, `polyRadialCompat_blockPosition` — `x_j` is radial from `d` to `d + 1`,
  `(Xⱼ u)_y = ε(y − e_j, j) u_{y−e_j}`.
* `blockPosition_polySplitSecond_eq_sum`, `polyRadialCompat_blockPosition_first`,
  `polyRadialCompat_blockPosition_second`, `polyRadialCompat_radiusSq_pow` — for the splitting
  `ℝ^{m₀} × ℝ^{m − m₀}`, `x_S`, `x_T = ∑_{j≥1} x_j` and the powers of `r_S²`, `r_T²` are radial.
* `polyRadialCompat_radialMonomial`, `polyRadialCompat_jacobiHomogeneousMul`,
  `polyRadialCompat_jacobiFactor` — the two-block Jacobi factor `S_{s,k₀,l}`, `k₀ + l ≤ s`, is
  radial from `d` to `d + s − k₀ − l`.
* `exists_iterated_polyRadialFactor` — **the iterated radial factor**: for a radial factor `v` of
  codegree `t` supported on `x₀ = 0`, `S_{s,k₀,|k'|+t}(R_v P) = R_w P` for one `w` of codegree
  `t + c`, and `w` is a radial factor when `M⁺_{(k)} ≠ 0`.

## Deviations from the source

This is bookkeeping for the iteration of the two-block Jacobi factors; the source does not make
it explicit. The independence of the iterated factors and the count
`∑_{t ≤ c} (N − 2) multichoose t = (N − 1) multichoose c` giving a basis of the radial factors are
`Polyaxial/Block/BlockIteratedRadialBasis.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

section Compat

variable {N : ℕ} {m : Fin N → ℕ}

variable (m) in
/-- An operator `L` is **radial** from codegree `d` to codegree `e` when it acts on every radial
combination `R_u P` through a linear map `Lᵥ` of the coefficient vectors, independent of `P`:
`L(R_u P) = R_{Lᵥ u} P`. -/
def PolyRadialCompat (L : CliffordPolynomial (polyDim m) → CliffordPolynomial (polyDim m))
    (d e : ℕ) : Prop :=
  ∃ Lv : ((Fin N → ℕ) → ℝ) →ₗ[ℝ] ((Fin N → ℕ) → ℝ), ∀ u P,
    L (polyRadialCombination m d u P) = polyRadialCombination m e (Lv u) P

theorem PolyRadialCompat.id (d : ℕ) : PolyRadialCompat m (fun f => f) d d :=
  ⟨LinearMap.id, fun _ _ => rfl⟩

theorem PolyRadialCompat.comp {L L' : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e f : ℕ} (h : PolyRadialCompat m L d e)
    (h' : PolyRadialCompat m L' e f) : PolyRadialCompat m (fun g => L' (L g)) d f := by
  obtain ⟨Lv, hL⟩ := h
  obtain ⟨Lv', hL'⟩ := h'
  exact ⟨Lv'.comp Lv, fun u P => by dsimp only; rw [hL, hL']; rfl⟩

theorem PolyRadialCompat.add {L L' : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e : ℕ} (h : PolyRadialCompat m L d e)
    (h' : PolyRadialCompat m L' d e) : PolyRadialCompat m (fun g => L g + L' g) d e := by
  obtain ⟨Lv, hL⟩ := h
  obtain ⟨Lv', hL'⟩ := h'
  exact ⟨Lv + Lv', fun u P => by
    dsimp only
    rw [hL, hL', LinearMap.add_apply, polyRadialCombination_add]⟩

theorem PolyRadialCompat.smul {L : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e : ℕ} (t : ℝ) (h : PolyRadialCompat m L d e) :
    PolyRadialCompat m (fun g => t • L g) d e := by
  obtain ⟨Lv, hL⟩ := h
  exact ⟨t • Lv, fun u P => by
    dsimp only
    rw [hL, LinearMap.smul_apply, polyRadialCombination_smul]⟩

theorem PolyRadialCompat.neg {L : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e : ℕ} (h : PolyRadialCompat m L d e) :
    PolyRadialCompat m (fun g => -L g) d e := by
  obtain ⟨Lv, hL⟩ := h
  refine ⟨-Lv, fun u P => ?_⟩
  dsimp only
  rw [hL, LinearMap.neg_apply, show -(Lv u) = (-1 : ℝ) • Lv u by simp,
    polyRadialCombination_smul]
  module

theorem PolyRadialCompat.sub {L L' : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e : ℕ} (h : PolyRadialCompat m L d e)
    (h' : PolyRadialCompat m L' d e) : PolyRadialCompat m (fun g => L g - L' g) d e := by
  have := h.add h'.neg
  simpa only [sub_eq_add_neg] using this

theorem PolyRadialCompat.sum {ι : Type*} (s : Finset ι)
    {L : ι → CliffordPolynomial (polyDim m) → CliffordPolynomial (polyDim m)} {d e : ℕ}
    (h : ∀ i ∈ s, PolyRadialCompat m (L i) d e) :
    PolyRadialCompat m (fun g => ∑ i ∈ s, L i g) d e := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun u P => by simp [polyRadialCombination]⟩
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    simpa only [Finset.sum_insert ha] using this

theorem PolyRadialCompat.congr_fun {L L' : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e : ℕ} (h : PolyRadialCompat m L d e)
    (hL : ∀ g, L g = L' g) : PolyRadialCompat m L' d e := by
  obtain ⟨Lv, hv⟩ := h
  exact ⟨Lv, fun u P => by rw [← hL, hv]⟩

theorem PolyRadialCompat.congr_degree {L : CliffordPolynomial (polyDim m) →
    CliffordPolynomial (polyDim m)} {d e e' : ℕ} (h : PolyRadialCompat m L d e) (he : e = e') :
    PolyRadialCompat m L d e' := he ▸ h

/-- The vector-level `x_j`: `(Xⱼ u)_y = ε(y − e_j, j) u_{y − e_j}` for `y_j ≥ 1`, `0` otherwise. -/
def polyPositionVec (j : Fin N) : ((Fin N → ℕ) → ℝ) →ₗ[ℝ] ((Fin N → ℕ) → ℝ) where
  toFun u y := if y j = 0 then 0 else
    polyPositionSign (Function.update y j (y j - 1)) j * u (Function.update y j (y j - 1))
  map_add' u w := by
    funext y
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' t u := by
    funext y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- **`x_j` is radial**: `x_j (R_u P) = R_{Xⱼ u} P`, from codegree `d` to `d + 1`. -/
theorem polyRadialCompat_blockPosition (j : Fin N) (d : ℕ) :
    PolyRadialCompat m (blockPosition (polyBlock m j)) d (d + 1) := by
  refine ⟨polyPositionVec j, fun u P => ?_⟩
  have hup : ∀ x : Fin N → ℕ, Function.update (Function.update x j (x j + 1)) j
      (Function.update x j (x j + 1) j - 1) = x := by
    intro x
    funext t
    by_cases ht : t = j
    · subst ht; simp
    · simp [Function.update_of_ne ht]
  have hdown : ∀ y : Fin N → ℕ, y j ≠ 0 → Function.update (Function.update y j (y j - 1)) j
      (Function.update y j (y j - 1) j + 1) = y := by
    intro y hy
    funext t
    by_cases ht : t = j
    · subst ht; simp; omega
    · simp [Function.update_of_ne ht]
  simp only [polyRadialCombination, map_sum, map_smul,
    blockPosition_polyaxialFischerPiece_polyRadialIndex (polyBlock m) (polyBlock_disjoint m),
    smul_smul]
  refine Finset.sum_bij_ne_zero (fun x _ _ => Function.update x j (x j + 1))
    (fun x hx _ => ?_) (fun x₁ _ _ x₂ _ _ he => ?_) (fun y hy hne => ?_) (fun x _ _ => ?_)
  · rw [Nat.mem_antidiagonalTuple] at hx ⊢
    have := sum_update_add x j (x j + 1)
    omega
  · rw [← hup x₁, ← hup x₂, he]
  · have hyj : y j ≠ 0 := fun h0 => hne (by simp [polyPositionVec, h0])
    refine ⟨Function.update y j (y j - 1), ?_, ?_, hdown y hyj⟩
    · rw [Nat.mem_antidiagonalTuple] at hy ⊢
      have := sum_update_add y j (y j - 1)
      omega
    · rw [hdown y hyj]
      intro h0
      apply hne
      simp only [polyPositionVec, LinearMap.coe_mk, AddHom.coe_mk, hyj, ↓reduceIte]
      rw [← h0]
      ring_nf
  · simp only [polyPositionVec, LinearMap.coe_mk, AddHom.coe_mk, Function.update_self,
      Nat.add_one_ne_zero, ↓reduceIte]
    rw [Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self, mul_comm]

end Compat


section Split

variable {N : ℕ} {m : Fin (N + 1) → ℕ}

/-- `x_T = ∑_{j ≥ 1} x_j` for the rest of the splitting. -/
theorem blockPosition_polySplitSecond_eq_sum (f : CliffordPolynomial (polyDim m)) :
    blockPosition (polySplitSecond m) f = ∑ j : Fin N, blockPosition (polyBlock m j.succ) f := by
  have h : blockPosition (polySplitSecond m) f =
      polynomialPosition f - blockPosition (polySplitFirst m) f := by
    rw [← blockPosition_univ, ← polySplit_union, blockPosition, blockPosition,
      blockPosition, LinearMap.sum_apply, LinearMap.sum_apply, LinearMap.sum_apply,
      Finset.sum_union (polySplit_disjoint m)]
    abel
  rw [h, polynomialPosition_eq_sum_blockPosition (polyBlock m) (polyBlock_disjoint m)
    polyBlock_cover, Fin.sum_univ_succ, polySplitFirst_eq]
  abel

theorem polyRadialCompat_blockPosition_first (d : ℕ) :
    PolyRadialCompat m (blockPosition (polySplitFirst m)) d (d + 1) :=
  polyRadialCompat_blockPosition 0 d

theorem polyRadialCompat_blockPosition_second (d : ℕ) :
    PolyRadialCompat m (blockPosition (polySplitSecond m)) d (d + 1) := by
  have h := PolyRadialCompat.sum (m := m) (Finset.univ : Finset (Fin N))
    (L := fun j => blockPosition (polyBlock m j.succ)) (d := d) (e := d + 1)
    (fun j _ => polyRadialCompat_blockPosition j.succ d)
  have hfun : (fun g => ∑ j : Fin N, blockPosition (polyBlock m j.succ) g) =
      blockPosition (polySplitSecond m) := funext fun g =>
    (blockPosition_polySplitSecond_eq_sum g).symm
  rw [hfun] at h
  exact h

/-- `r_S²` and its powers are radial, raising the codegree by `2` each. -/
theorem polyRadialCompat_radiusSq_pow {S : Finset (Fin (polyDim m))}
    (hS : ∀ d, PolyRadialCompat m (blockPosition S) d (d + 1)) (i d : ℕ) :
    PolyRadialCompat m (fun g => (blockRadiusSqMap S ^ i) g) d (d + 2 * i) := by
  induction i with
  | zero => exact ((PolyRadialCompat.id d).congr_degree (by ring)).congr_fun fun g => by simp
  | succ i ih =>
    have h1 := ((hS (d + 2 * i)).comp (hS (d + 2 * i + 1))).neg
    have h2 := ih.comp h1
    refine (h2.congr_degree (by ring)).congr_fun ?_
    intro g
    rw [pow_succ', mul_apply_eq_comp, blockRadiusSqMap_apply]

/-- `r_S^{2i} r_T^{2j}` is radial from `d` to `d + 2i + 2j`. -/
theorem polyRadialCompat_radialMonomial (i j d : ℕ) :
    PolyRadialCompat m (radialMonomial (polySplitFirst m) (polySplitSecond m) i j) d
      (d + 2 * i + 2 * j) := by
  have h := (polyRadialCompat_radiusSq_pow (m := m) polyRadialCompat_blockPosition_second j d).comp
    (polyRadialCompat_radiusSq_pow (m := m) polyRadialCompat_blockPosition_first i (d + 2 * j))
  exact (h.congr_degree (by ring)).congr_fun fun g => rfl

/-- The homogeneous Jacobi operator is radial from `d` to `d + 2N`. -/
theorem polyRadialCompat_jacobiHomogeneousMul (M : ℕ) (α β : ℝ) (d : ℕ) :
    PolyRadialCompat m (jacobiHomogeneousMul (polySplitFirst m) (polySplitSecond m) M α β) d
      (d + 2 * M) := by
  have h := PolyRadialCompat.sum (m := m) (antidiagonal M)
    (L := fun q g => (realChoose (M + α) q.1 * realChoose (M + β) q.2 * (-1) ^ q.2) •
      radialMonomial (polySplitFirst m) (polySplitSecond m) q.1 q.2 g) (d := d) (e := d + 2 * M)
    (fun q hq => ((polyRadialCompat_radialMonomial q.1 q.2 d).smul _).congr_degree (by
      have := Finset.mem_antidiagonal.1 hq
      omega))
  exact h.congr_fun fun g => rfl

/-- **The two-block Jacobi factor is radial** from `d` to `d + (s − (k₀ + l))`, for the splitting
`ℝ^{m₀} × ℝ^{m − m₀}` and `k₀ + l ≤ s`. -/
theorem polyRadialCompat_jacobiFactor {s k₀ l : ℕ} (hs : k₀ + l ≤ s) (d : ℕ) :
    PolyRadialCompat m (jacobiFactor (polySplitFirst m) (polySplitSecond m) s k₀ l) d
      (d + (s - (k₀ + l))) := by
  by_cases h1 : s = k₀ + l
  · refine ((PolyRadialCompat.id d).congr_degree (by omega)).congr_fun fun g => ?_
    simp [jacobiFactor, h1]
  · by_cases h2 : Even (s - (k₀ + l))
    · obtain ⟨M, hM⟩ : ∃ M, s - (k₀ + l) = 2 * M + 2 := by
        obtain ⟨r, hr⟩ := h2
        exact ⟨r - 1, by omega⟩
      have hA := polyRadialCompat_jacobiHomogeneousMul (m := m) (M + 1)
        ((l : ℝ) + (polySplitSecond m).card / 2 - 1) ((k₀ : ℝ) + (polySplitFirst m).card / 2 - 1) d
      have hB := ((polyRadialCompat_jacobiHomogeneousMul (m := m) M
        ((l : ℝ) + (polySplitSecond m).card / 2) ((k₀ : ℝ) + (polySplitFirst m).card / 2) d).comp
          (polyRadialCompat_blockPosition_second (d + 2 * M))).comp
            (polyRadialCompat_blockPosition_first (d + 2 * M + 1))
      refine ((hA.sub (hB.congr_degree (by ring))).congr_degree (by omega)).congr_fun
        fun g => ?_
      simp only [jacobiFactor, h1, h2, ↓reduceIte, jacobiFactorEven]
      rw [show (s - (k₀ + l)) / 2 - 1 = M by omega]
    · obtain ⟨M, hM⟩ : ∃ M, s - (k₀ + l) = 2 * M + 1 := by
        rcases Nat.even_or_odd (s - (k₀ + l)) with h | ⟨r, hr⟩
        · exact absurd h h2
        · exact ⟨r, hr⟩
      have hA := ((polyRadialCompat_jacobiHomogeneousMul (m := m) M
        ((l : ℝ) + (polySplitSecond m).card / 2) ((k₀ : ℝ) + (polySplitFirst m).card / 2 - 1)
          d).comp (polyRadialCompat_blockPosition_second (d + 2 * M))).smul
            ((l : ℝ) - k₀ - (polySplitFirst m).card + 1 - (k₀ + l + 2 * M + 1 : ℕ))
      have hB := ((polyRadialCompat_jacobiHomogeneousMul (m := m) M
        ((l : ℝ) + (polySplitSecond m).card / 2 - 1) ((k₀ : ℝ) + (polySplitFirst m).card / 2)
          d).comp (polyRadialCompat_blockPosition_first (d + 2 * M))).smul
            ((k₀ : ℝ) - l - (polySplitSecond m).card + 1 - (k₀ + l + 2 * M + 1 : ℕ))
      refine ((hA.sub hB).congr_degree (by omega)).congr_fun fun g => ?_
      simp only [jacobiFactor, h1, h2, ↓reduceIte, jacobiFactorOdd]
      rw [show (s - (k₀ + l)) / 2 = M by omega]

/-- **The iterated radial factor** [DSS92, II.4, (4.1)–(4.2), p. 256, iterated along
`ℝ^m = ℝ^{m₀} × ℝ^{m − m₀}`]: for a radial factor `v` of codegree `t` supported on the degrees
with `x₀ = 0`, the two-block Jacobi factor `S_{s,k₀,|k'|+t}`, `s = k₀ + |k'| + t + c`, acts on
every `R_v P` as `R_w P` for one coefficient vector `w` of codegree `t + c`, and `w` is a radial
factor as soon as `M⁺_{(k)} ≠ 0`. -/
theorem exists_iterated_polyRadialFactor (hm : ∀ j, 0 < m j) {k : Fin (N + 1) → ℕ} {t : ℕ}
    {v : Nat.antidiagonalTuple (N + 1) t → ℝ} (hv : v ∈ polyRadialFactors m k t)
    (hv0 : ∀ x : Nat.antidiagonalTuple (N + 1) t, x.1 0 ≠ 0 → v x = 0) (c : ℕ)
    {P₀ : CliffordPolynomial (polyDim m)} (hP₀ : P₀ ∈ blockMonogenicSubmodule (polyBlock m) k)
    (hP₀0 : P₀ ≠ 0) :
    ∃ w : Nat.antidiagonalTuple (N + 1) (t + c) → ℝ, w ∈ polyRadialFactors m k (t + c) ∧
      ∀ P : blockMonogenicSubmodule (polyBlock m) k,
        jacobiFactor (polySplitFirst m) (polySplitSecond m) (k 0 + (∑ j : Fin N, k j.succ + t) + c)
          (k 0) (∑ j : Fin N, k j.succ + t) (polyRadialCombination m t (polyRadialExtend v) P) =
        polyRadialCombination m (t + c) (polyRadialExtend w) P := by
  obtain ⟨Lv, hL⟩ := polyRadialCompat_jacobiFactor (m := m)
    (s := k 0 + (∑ j : Fin N, k j.succ + t) + c) (k₀ := k 0) (l := ∑ j : Fin N, k j.succ + t)
    (Nat.le_add_right _ _) t
  have he : t + (k 0 + (∑ j : Fin N, k j.succ + t) + c - (k 0 + (∑ j : Fin N, k j.succ + t))) =
      t + c := by omega
  rw [he] at hL
  refine ⟨fun x => Lv (polyRadialExtend v) x.1, ?_, fun P => ?_⟩
  · refine restrict_mem_polyRadialFactors hm hP₀ hP₀0 ?_
    have hW := jacobiFactor_polyRadialCombination_mem hm hv hv0 ⟨P₀, hP₀⟩ c
    have hmono := ((mem_homogeneousMonogenicSubmodule _).1 hW.1).2
    rw [hL] at hmono
    exact hmono
  · rw [hL, polyRadialCombination_extend_restrict]

end Split

end CliffordAnalysis
