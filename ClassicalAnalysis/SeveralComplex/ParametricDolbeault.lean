/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.SeveralComplex.ParametricPoisson

/-!
# The `∂`- and `∂̄`-problems in `z̃` with a holomorphic parameter `zₙ`

The fourth step of the `∂̄`-problem, for the existence parts of [BDeSLS13, Theorems 3, 9
and 9']. On `ℂ^{n+1}` with the variables `z̃ = (z₀, …, z_{n−1})` and `z_L`, `L = Fin.last n`, a
family `φ = (φ_K)_{K ⊆ Fin n}` of functions is the form `∑_K φ_K w_K` in the `z̃`-directions; the
operators `∑_{k<n} w_k ∧ ∂̄_k`, `∑_{k<n} w_k ∧ ∂_k` act on it (`tDbarFun`, `tDelFun`).

* `reflectCoords S` — complex conjugation of the coordinates in `S`, a real-linear involution of
  `ℂ^m`, which exchanges `∂ⱼ` and `∂̄ⱼ` for `j ∈ S` (`partialDbar_comp_reflectCoords`,
  `partialDel_comp_reflectCoords`) and maps the polydisc about `c` to the one about its image;
* `dbarForm_map_castSucc` — `∂̄` of a form of `ℂ^{n+1}` on a multi-index free of `L` is the
  `z̃`-operator of the family;
* **`exists_tDbarFun_eq`** — the `∂̄`-problem in `z̃` with a holomorphic parameter, on a smaller
  polydisc: a smooth family without component of degree `0`, closed for `∑ w ∧ ∂̄` and
  holomorphic in `z_L`, is `∑ w ∧ ∂̄ α` with `α` holomorphic in `z_L`. It is Hörmander's induction
  (`exists_dbarForm_eq_on_smaller_polydisc_of_le`) for the form `∑_K φ_K dz̄_K` of `ℂ^{n+1}`,
  which is `∂̄`-closed because `φ` is holomorphic in `z_L` and free of `dz̄_L`;
* `exists_tDelFun_eq` — the `∂`-problem in `z̃` with a holomorphic parameter, by conjugating the
  coordinates `z̃`; `exists_tDbarFun_eq_of_partialDel` — the `∂̄`-problem in `z̃` with an
  antiholomorphic parameter, by conjugating `z_L`;
* for families of functions smooth on `ℂ^{n+1}` (`SmoothOn ⊤`): `tDel`, `tDbar`, `tDbarC`, `tLap`
  (`∂̃_z`, `∑ w ∧ ∂̄`, `∂̃_z†`, `¼Δ̃`) with `∂̃_z∂̃_z† + ∂̃_z†∂̃_z = ¼Δ̃`, their locality on open sets
  (`FamEqOn`), and the Poincaré lemmata `exists_tDel_eq` (holomorphic parameter) and
  `exists_tDbarC_eq` (antiholomorphic parameter, through the complement map);
* `exists_cauchyOp_last`, `exists_cauchyOp_last'` — the Cauchy transform in `z_L` of the datum cut
  off (and its conjugate), a right inverse of `∂_{z̄_L}` (resp. `∂_{z_L}`) on a smaller polydisc
  commuting there with the `z̃`-derivatives.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set Complex
open scoped ContDiff ComplexConjugate

namespace ClassicalAnalysis.SeveralComplex

/-! ## Conjugating some coordinates -/

section Reflect

variable {m : ℕ}

/-- **Complex conjugation of the coordinates in `S`**, a real-linear involution of `ℂ^m`. -/
def reflectCoords (S : Finset (Fin m)) : (Fin m → ℂ) ≃L[ℝ] (Fin m → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z j => if j ∈ S then conj (z j) else z j
      invFun := fun z j => if j ∈ S then conj (z j) else z j
      map_add' := fun z w => funext fun j => by by_cases h : j ∈ S <;> simp [h]
      map_smul' := fun r z => funext fun j => by
        by_cases h : j ∈ S <;> simp [h, Complex.real_smul]
      left_inv := fun z => funext fun j => by by_cases h : j ∈ S <;> simp [h]
      right_inv := fun z => funext fun j => by by_cases h : j ∈ S <;> simp [h] }

private theorem reflectCoords_apply (S : Finset (Fin m)) (z : Fin m → ℂ) (j : Fin m) :
    reflectCoords S z j = if j ∈ S then conj (z j) else z j := rfl

private theorem reflectCoords_reflectCoords (S : Finset (Fin m)) (z : Fin m → ℂ) :
    reflectCoords S (reflectCoords S z) = z :=
  funext fun j => by simp only [reflectCoords_apply]; split_ifs <;> simp

private theorem reflectCoords_single_one (S : Finset (Fin m)) (j : Fin m) :
    reflectCoords S (Pi.single j 1) = Pi.single j 1 :=
  funext fun k => by
    simp only [reflectCoords_apply]
    by_cases hk : k = j
    · subst hk; split_ifs <;> simp
    · split_ifs <;> simp [Pi.single_eq_of_ne hk]

private theorem reflectCoords_single_I (S : Finset (Fin m)) (j : Fin m) :
    reflectCoords S (Pi.single j I) = if j ∈ S then -Pi.single j I else Pi.single j I :=
  funext fun k => by
    simp only [reflectCoords_apply]
    by_cases hk : k = j
    · subst hk; split_ifs <;> simp
    · split_ifs <;> simp [Pi.single_eq_of_ne hk]

/-- **`∂̄ⱼ(f ∘ ρ_S) = (∂ⱼf) ∘ ρ_S` for `j ∈ S`, `(∂̄ⱼf) ∘ ρ_S` otherwise.** -/
theorem partialDbar_comp_reflectCoords (S : Finset (Fin m)) (f : (Fin m → ℂ) → ℂ) (j : Fin m)
    (z : Fin m → ℂ) :
    partialDbar (f ∘ reflectCoords S) j z =
      if j ∈ S then partialDel f j (reflectCoords S z) else partialDbar f j (reflectCoords S z) := by
  simp only [partialDbar, partialDel, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, reflectCoords_single_one,
    reflectCoords_single_I]
  split_ifs <;> simp [map_neg]
  ring

/-- **`∂ⱼ(f ∘ ρ_S) = (∂̄ⱼf) ∘ ρ_S` for `j ∈ S`, `(∂ⱼf) ∘ ρ_S` otherwise.** -/
theorem partialDel_comp_reflectCoords (S : Finset (Fin m)) (f : (Fin m → ℂ) → ℂ) (j : Fin m)
    (z : Fin m → ℂ) :
    partialDel (f ∘ reflectCoords S) j z =
      if j ∈ S then partialDbar f j (reflectCoords S z) else partialDel f j (reflectCoords S z) := by
  simp only [partialDbar, partialDel, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, reflectCoords_single_one,
    reflectCoords_single_I]
  split_ifs <;> simp [map_neg]

theorem mem_openPolydisc_reflectCoords (S : Finset (Fin m)) {c z : Fin m → ℂ} {R : Fin m → ℝ} :
    reflectCoords S z ∈ openPolydisc (reflectCoords S c) R ↔ z ∈ openPolydisc c R := by
  simp only [mem_openPolydisc, mem_ball, reflectCoords_apply]
  refine forall_congr' fun j => ?_
  split_ifs
  · rw [dist_eq_norm, ← map_sub, Complex.norm_conj, ← dist_eq_norm]
  · rfl

end Reflect

/-! ## Families in the `z̃`-directions -/

variable {n : ℕ}

/-- **`∑_{k<n} w_k ∧ ∂̄_k`** on a family of functions on `ℂ^{n+1}`:
`(∂̃̄φ)_K = ∑_{k ∈ K} ε(k, K) ∂̄_k φ_{K ∖ k}`. -/
def tDbarFun (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ) (K : Finset (Fin n))
    (z : Fin (n + 1) → ℂ) : ℂ :=
  ∑ k ∈ K, koszulSign k K * partialDbar (φ (K.erase k)) k.castSucc z

/-- **`∑_{k<n} w_k ∧ ∂_k`** on a family of functions on `ℂ^{n+1}`. -/
def tDelFun (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ) (K : Finset (Fin n))
    (z : Fin (n + 1) → ℂ) : ℂ :=
  ∑ k ∈ K, koszulSign k K * partialDel (φ (K.erase k)) k.castSucc z

/-- The Koszul sign is unchanged by `Fin.castSucc`. -/
theorem koszulSign_map_castSucc (k : Fin n) (K : Finset (Fin n)) :
    koszulSign k.castSucc (K.map Fin.castSuccEmb) = koszulSign k K := by
  rw [koszulSign, koszulSign, Finset.filter_map, Finset.card_map]
  congr 3

/-- **`∂̄` on a multi-index free of `L`** is the `z̃`-operator of the family. -/
theorem dbarForm_map_castSucc (F : DbarForm (n + 1)) (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    dbarForm F (K.map Fin.castSuccEmb) z =
      ∑ k ∈ K, koszulSign k K * partialDbar (F ((K.erase k).map Fin.castSuccEmb)) k.castSucc z := by
  rw [dbarForm, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← koszulSign_map_castSucc k K, Finset.map_erase]
  rfl

/-- The indices `< n` of a multi-index of `ℂ^{n+1}`. -/
def castSuccPreimage (K : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j => j.castSucc ∈ K

theorem castSuccPreimage_map (K : Finset (Fin n)) :
    castSuccPreimage (K.map Fin.castSuccEmb) = K := by
  ext j; simp [castSuccPreimage]

theorem map_castSuccPreimage {K : Finset (Fin (n + 1))} (hK : Fin.last n ∉ K) :
    (castSuccPreimage K).map Fin.castSuccEmb = K := by
  ext i
  simp only [castSuccPreimage, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.coe_castSuccEmb]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact hj
  · intro hi
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact ⟨j, hi, rfl⟩
    · exact absurd hi hK

/-- The form `∑_K φ_K dz̄_K` of `ℂ^{n+1}`, free of `dz̄_L`. -/
def tildeForm (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ) : DbarForm (n + 1) := fun K =>
  if Fin.last n ∈ K then 0 else φ (castSuccPreimage K)

private theorem tildeForm_map (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ) (K : Finset (Fin n)) :
    tildeForm φ (K.map Fin.castSuccEmb) = φ K := by
  have : Fin.last n ∉ K.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  simp [tildeForm, this, castSuccPreimage_map]

/-- **`∑_K φ_K dz̄_K` is `∂̄`-closed** where `φ` is `∑ w ∧ ∂̄`-closed and holomorphic in `z_L`. -/
theorem dbarForm_tildeForm_eq_zero {φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ}
    {U : Set (Fin (n + 1) → ℂ)} (hcl : ∀ K, EqOn (tDbarFun φ K) 0 U)
    (hL : ∀ K, ∀ z ∈ U, partialDbar (φ K) (Fin.last n) z = 0) (K : Finset (Fin (n + 1))) :
    EqOn (dbarForm (tildeForm φ) K) 0 U := by
  intro z hz
  by_cases hK : Fin.last n ∈ K
  · refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hi' : i = Fin.last n
    · subst hi'
      have hK' : Fin.last n ∉ K.erase (Fin.last n) := by simp
      simp only [tildeForm, hK', ↓reduceIte]
      rw [hL _ z hz, mul_zero]
    · have : Fin.last n ∈ K.erase i := Finset.mem_erase.2 ⟨Ne.symm hi', hK⟩
      simp [tildeForm, this, partialDbar]
  · rw [← map_castSuccPreimage hK, dbarForm_map_castSucc]
    simp only [tildeForm_map]
    exact hcl _ hz

/-! ## The `∂̄`-problem in `z̃` with a holomorphic parameter -/

/-- **The `∂̄`-problem in `z̃` with a holomorphic parameter `z_L`, on a smaller polydisc**: a
family smooth on `D = ∏ⱼ B(cⱼ, Rⱼ)`, `0` in degree `0`, closed for `∑_{k<n} w_k ∧ ∂̄_k` and
holomorphic in `z_L` on `D`, is `∑_{k<n} w_k ∧ ∂̄_k α` on `D' = ∏ⱼ B(cⱼ, R'ⱼ)` for a family `α`
smooth on `ℂ^{n+1}` and holomorphic in `z_L` on `D'`. -/
theorem exists_tDbarFun_eq {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i)
    (hRR : ∀ i, R' i < R i) {φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ}
    (hφ : ∀ K, ContDiffOn ℝ ∞ (φ K) (openPolydisc c R)) (hφ0 : EqOn (φ ∅) 0 (openPolydisc c R))
    (hcl : ∀ K, EqOn (tDbarFun φ K) 0 (openPolydisc c R))
    (hL : ∀ K, ∀ z ∈ openPolydisc c R, partialDbar (φ K) (Fin.last n) z = 0) :
    ∃ α : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ, (∀ K, ContDiff ℝ ∞ (α K)) ∧
      (∀ K, EqOn (tDbarFun α K) (φ K) (openPolydisc c R')) ∧
      ∀ K, ∀ z ∈ openPolydisc c R', partialDbar (α K) (Fin.last n) z = 0 := by
  have hsm : ∀ K, ContDiffOn ℝ ∞ (tildeForm φ K) (openPolydisc c R) := fun K => by
    unfold tildeForm; split_ifs
    · exact contDiffOn_const
    · exact hφ _
  have h0 : EqOn (tildeForm φ ∅) 0 (openPolydisc c R) := by
    have : castSuccPreimage (∅ : Finset (Fin (n + 1))) = ∅ := by simp [castSuccPreimage]
    simpa [tildeForm, this] using hφ0
  have hk : ∀ K, ∀ i ∈ K, n ≤ i.val → EqOn (tildeForm φ K) 0 (openPolydisc c R) :=
    fun K i hi hni => by
      have : i = Fin.last n := Fin.ext (by have := i.2; simp; omega)
      subst this
      intro z _
      simp [tildeForm, hi]
  obtain ⟨u, hu, hdu, -, hhol⟩ := exists_dbarForm_eq_on_smaller_polydisc_of_le hR' hRR hsm h0 hk
    (dbarForm_tildeForm_eq_zero hcl hL)
  refine ⟨fun K => u (K.map Fin.castSuccEmb), fun K => hu _, fun K z hz => ?_,
    fun K z hz => hhol _ (Fin.last n) le_rfl z hz⟩
  have h := hdu (K.map Fin.castSuccEmb) hz
  rw [dbarForm_map_castSucc, tildeForm_map] at h
  exact h

/-- The family `φ ∘ ρ_S`. -/
private theorem tDbarFun_comp_reflect {S : Finset (Fin (n + 1))}
    (hS : ∀ k : Fin n, k.castSucc ∈ S) (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ)
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDbarFun (fun K => φ K ∘ reflectCoords S) K z = tDelFun φ K (reflectCoords S z) := by
  simp only [tDbarFun, tDelFun, partialDbar_comp_reflectCoords, hS, ↓reduceIte]

private theorem tDelFun_comp_reflect {S : Finset (Fin (n + 1))}
    (hS : ∀ k : Fin n, k.castSucc ∈ S) (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ)
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDelFun (fun K => φ K ∘ reflectCoords S) K z = tDbarFun φ K (reflectCoords S z) := by
  simp only [tDbarFun, tDelFun, partialDel_comp_reflectCoords, hS, ↓reduceIte]

private theorem tDbarFun_comp_reflect_last (φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ)
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDbarFun (fun K => φ K ∘ reflectCoords {Fin.last n}) K z =
      tDbarFun φ K (reflectCoords {Fin.last n} z) := by
  simp only [tDbarFun, partialDbar_comp_reflectCoords, Finset.mem_singleton,
    Fin.castSucc_ne_last, ↓reduceIte]

private theorem mem_openPolydisc_reflect {S : Finset (Fin (n + 1))} {c z : Fin (n + 1) → ℂ}
    {R : Fin (n + 1) → ℝ} (hz : z ∈ openPolydisc (reflectCoords S c) R) :
    reflectCoords S z ∈ openPolydisc c R := by
  rw [← mem_openPolydisc_reflectCoords S, reflectCoords_reflectCoords]
  exact hz

private theorem contDiffOn_comp_reflect {S : Finset (Fin (n + 1))} {c : Fin (n + 1) → ℂ}
    {R : Fin (n + 1) → ℝ} {f : (Fin (n + 1) → ℂ) → ℂ} (hf : ContDiffOn ℝ ∞ f (openPolydisc c R)) :
    ContDiffOn ℝ ∞ (f ∘ reflectCoords S) (openPolydisc (reflectCoords S c) R) := by
  exact hf.comp (reflectCoords S).contDiff.contDiffOn fun z hz => mem_openPolydisc_reflect hz

/-- **The `∂`-problem in `z̃` with a holomorphic parameter `z_L`, on a smaller polydisc**: a
family smooth on `D`, `0` in degree `0`, closed for `∑_{k<n} w_k ∧ ∂_k` and holomorphic in `z_L`, is
`∑_{k<n} w_k ∧ ∂_k α` on `D'` with `α` smooth and holomorphic in `z_L` on `D'`; by conjugating
the coordinates `z̃`. -/
theorem exists_tDelFun_eq {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i)
    (hRR : ∀ i, R' i < R i) {φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ}
    (hφ : ∀ K, ContDiffOn ℝ ∞ (φ K) (openPolydisc c R)) (hφ0 : EqOn (φ ∅) 0 (openPolydisc c R))
    (hcl : ∀ K, EqOn (tDelFun φ K) 0 (openPolydisc c R))
    (hL : ∀ K, ∀ z ∈ openPolydisc c R, partialDbar (φ K) (Fin.last n) z = 0) :
    ∃ α : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ, (∀ K, ContDiff ℝ ∞ (α K)) ∧
      (∀ K, EqOn (tDelFun α K) (φ K) (openPolydisc c R')) ∧
      ∀ K, ∀ z ∈ openPolydisc c R', partialDbar (α K) (Fin.last n) z = 0 := by
  set S : Finset (Fin (n + 1)) := Finset.univ.erase (Fin.last n)
  have hS : ∀ k : Fin n, k.castSucc ∈ S := fun k => by simp [S, Fin.castSucc_ne_last]
  have hLS : Fin.last n ∉ S := by simp [S]
  obtain ⟨α, hα, hdα, hαL⟩ := exists_tDbarFun_eq (c := (reflectCoords S) c) hR' hRR
    (φ := fun K => φ K ∘ (reflectCoords S)) (fun K => contDiffOn_comp_reflect (hφ K))
    (fun z hz => hφ0 (mem_openPolydisc_reflect hz))
    (fun K z hz => by
      rw [tDbarFun_comp_reflect hS]; exact hcl K (mem_openPolydisc_reflect hz))
    (fun K z hz => by
      simp only [partialDbar_comp_reflectCoords, hLS, ↓reduceIte]
      exact hL K _ (mem_openPolydisc_reflect hz))
  refine ⟨fun K => α K ∘ (reflectCoords S), fun K => (hα K).comp (reflectCoords S).contDiff,
    fun K z hz => ?_, fun K z hz => ?_⟩
  · have hz' : (reflectCoords S) z ∈ openPolydisc ((reflectCoords S) c) R' :=
      (mem_openPolydisc_reflectCoords S).2 hz
    rw [tDelFun_comp_reflect hS, hdα K hz']
    simp [reflectCoords_reflectCoords]
  · have hz' : (reflectCoords S) z ∈ openPolydisc ((reflectCoords S) c) R' :=
      (mem_openPolydisc_reflectCoords S).2 hz
    simp only [partialDbar_comp_reflectCoords, hLS, ↓reduceIte]
    exact hαL K _ hz'

/-- **The `∂̄`-problem in `z̃` with an antiholomorphic parameter `z_L`, on a smaller polydisc**:
by conjugating `z_L`. -/
theorem exists_tDbarFun_eq_of_partialDel {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {φ : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ}
    (hφ : ∀ K, ContDiffOn ℝ ∞ (φ K) (openPolydisc c R)) (hφ0 : EqOn (φ ∅) 0 (openPolydisc c R))
    (hcl : ∀ K, EqOn (tDbarFun φ K) 0 (openPolydisc c R))
    (hL : ∀ K, ∀ z ∈ openPolydisc c R, partialDel (φ K) (Fin.last n) z = 0) :
    ∃ α : Finset (Fin n) → (Fin (n + 1) → ℂ) → ℂ, (∀ K, ContDiff ℝ ∞ (α K)) ∧
      (∀ K, EqOn (tDbarFun α K) (φ K) (openPolydisc c R')) ∧
      ∀ K, ∀ z ∈ openPolydisc c R', partialDel (α K) (Fin.last n) z = 0 := by
  have hLS : Fin.last n ∈ ({Fin.last n} : Finset (Fin (n + 1))) := Finset.mem_singleton_self _
  obtain ⟨α, hα, hdα, hαL⟩ := exists_tDbarFun_eq (c := (reflectCoords {Fin.last n}) c) hR' hRR
    (φ := fun K => φ K ∘ (reflectCoords {Fin.last n})) (fun K => contDiffOn_comp_reflect (hφ K))
    (fun z hz => hφ0 (mem_openPolydisc_reflect hz))
    (fun K z hz => by
      rw [tDbarFun_comp_reflect_last]; exact hcl K (mem_openPolydisc_reflect hz))
    (fun K z hz => by
      simp only [partialDbar_comp_reflectCoords, hLS, ↓reduceIte]
      exact hL K _ (mem_openPolydisc_reflect hz))
  refine ⟨fun K => α K ∘ (reflectCoords {Fin.last n}),
    fun K => (hα K).comp (reflectCoords {Fin.last n}).contDiff,
    fun K z hz => ?_, fun K z hz => ?_⟩
  · have hz' : (reflectCoords {Fin.last n}) z ∈ openPolydisc ((reflectCoords {Fin.last n}) c) R' :=
      (mem_openPolydisc_reflectCoords _).2 hz
    rw [tDbarFun_comp_reflect_last, hdα K hz']
    simp [reflectCoords_reflectCoords]
  · have hz' : (reflectCoords {Fin.last n}) z ∈ openPolydisc ((reflectCoords {Fin.last n}) c) R' :=
      (mem_openPolydisc_reflectCoords _).2 hz
    simp only [partialDel_comp_reflectCoords, hLS, ↓reduceIte]
    exact hαL K _ hz'

/-! ## Smooth families and their `z̃`-operators -/

section Smooth

open TopologicalSpace

/-- A function smooth on `ℂ^m` as an element of `SmoothOn ⊤`. -/
def SmoothOn.ofContDiff {m : ℕ} (f : (Fin m → ℂ) → ℂ) (hf : ContDiff ℝ ∞ f) :
    SmoothOn (⊤ : Opens (Fin m → ℂ)) :=
  SmoothOn.mk f hf.contDiffOn fun z hz => absurd (by simp : z ∈ (⊤ : Opens (Fin m → ℂ))) hz

@[simp]
theorem SmoothOn.ofContDiff_apply {m : ℕ} (f : (Fin m → ℂ) → ℂ) (hf : ContDiff ℝ ∞ f)
    (z : Fin m → ℂ) : SmoothOn.ofContDiff f hf z = f z := rfl

theorem SmoothOn.contDiff_top {m : ℕ} (f : SmoothOn (⊤ : Opens (Fin m → ℂ))) :
    ContDiff ℝ ∞ (f : (Fin m → ℂ) → ℂ) := by
  have := f.contDiffOn
  rwa [Opens.coe_top, contDiffOn_univ] at this

theorem smoothDz_top_apply {m : ℕ} (j : Fin m) (f : SmoothOn (⊤ : Opens (Fin m → ℂ)))
    (z : Fin m → ℂ) : smoothDz ⊤ j f z = partialDel f j z := by
  simp [smoothDz_apply]

theorem smoothDzc_top_apply {m : ℕ} (j : Fin m) (f : SmoothOn (⊤ : Opens (Fin m → ℂ)))
    (z : Fin m → ℂ) : smoothDzc ⊤ j f z = partialDbar f j z := by
  simp [smoothDzc_apply]

/-- **The derivatives are local**: functions smooth on `U`, resp. `V`, agreeing on an open
`W ⊆ U ∩ V` have the same `∂ⱼ` there. -/
theorem smoothDz_eqOn {m : ℕ} {U V : Opens (Fin m → ℂ)} {W : Set (Fin m → ℂ)} (hW : IsOpen W)
    (hWU : W ⊆ U) (hWV : W ⊆ V) {x : SmoothOn U} {y : SmoothOn V}
    (h : EqOn (x : (Fin m → ℂ) → ℂ) y W) (j : Fin m) :
    EqOn (smoothDz U j x : (Fin m → ℂ) → ℂ) (smoothDz V j y) W := fun z hz => by
  have hev : (x : (Fin m → ℂ) → ℂ) =ᶠ[𝓝 z] y := eventually_of_mem (hW.mem_nhds hz) h
  have hzU : z ∈ U := hWU hz
  have hzV : z ∈ V := hWV hz
  simp only [smoothDz_apply, hzU, hzV, ↓reduceIte, partialDel, hev.fderiv_eq]

/-- **The derivatives are local** (`∂̄ⱼ`). -/
theorem smoothDzc_eqOn {m : ℕ} {U V : Opens (Fin m → ℂ)} {W : Set (Fin m → ℂ)} (hW : IsOpen W)
    (hWU : W ⊆ U) (hWV : W ⊆ V) {x : SmoothOn U} {y : SmoothOn V}
    (h : EqOn (x : (Fin m → ℂ) → ℂ) y W) (j : Fin m) :
    EqOn (smoothDzc U j x : (Fin m → ℂ) → ℂ) (smoothDzc V j y) W := fun z hz => by
  have hev : (x : (Fin m → ℂ) → ℂ) =ᶠ[𝓝 z] y := eventually_of_mem (hW.mem_nhds hz) h
  have hzU : z ∈ U := hWU hz
  have hzV : z ∈ V := hWV hz
  simp only [smoothDzc_apply, hzU, hzV, ↓reduceIte, partialDbar, hev.fderiv_eq]

variable {n : ℕ}

/-- **`∂̃_z = ∑_{k<n} w_k ∧ ∂_{z_k}`** on families with coefficients smooth on `U ⊆ ℂ^{n+1}`. -/
def tDel (U : Opens (Fin (n + 1) → ℂ)) : Module.End ℂ (Finset (Fin n) → SmoothOn U) :=
  ∑ k : Fin n, kWedge k * famL (smoothDz U k.castSucc)

/-- `∑_{k<n} w_k ∧ ∂_{z̄_k}`. -/
def tDbar (U : Opens (Fin (n + 1) → ℂ)) : Module.End ℂ (Finset (Fin n) → SmoothOn U) :=
  ∑ k : Fin n, kWedge k * famL (smoothDzc U k.castSucc)

/-- **`∂̃_z† = ∑_{k<n} w_k*⌋ ∂_{z̄_k}`**. -/
def tDbarC (U : Opens (Fin (n + 1) → ℂ)) : Module.End ℂ (Finset (Fin n) → SmoothOn U) :=
  ∑ k : Fin n, kContr k * famL (smoothDzc U k.castSucc)

/-- **`¼Δ̃ = ∑_{k<n} ∂_{z_k}∂_{z̄_k}`**, the Laplacian in `z̃`. -/
def tLap (U : Opens (Fin (n + 1) → ℂ)) : Module.End ℂ (SmoothOn U) :=
  ∑ k : Fin n, smoothDz U k.castSucc * smoothDzc U k.castSucc

theorem tDel_mul_tDel (U : Opens (Fin (n + 1) → ℂ)) : tDel U * tDel U = 0 :=
  koszul_sq_eq_zero _ fun _ _ => (commute_smoothDz U _ _).eq

theorem tDbarC_mul_tDbarC (U : Opens (Fin (n + 1) → ℂ)) : tDbarC U * tDbarC U = 0 :=
  koszulContr_sq_eq_zero _ fun _ _ => (commute_smoothDzc U _ _).eq

/-- **`∂̃_z∂̃_z† + ∂̃_z†∂̃_z = ¼Δ̃`**. -/
theorem tDel_mul_tDbarC_add (U : Opens (Fin (n + 1) → ℂ)) :
    tDel U * tDbarC U + tDbarC U * tDel U = famL (tLap U) :=
  koszul_mul_add _ _ fun _ _ => (commute_smoothDz_smoothDzc U _ _).eq.symm

private theorem famL_mul_koszul {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a : Module.End ℂ V} {b : Fin n → Module.End ℂ V} (h : ∀ k, a * b k = b k * a) :
    (famL a : Module.End ℂ (Finset (Fin n) → V)) * ∑ k, kWedge k * famL (b k) =
      (∑ k, kWedge k * famL (b k)) * famL a := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← kWedge_mul_famL, mul_assoc, ← famL_mul, h k, famL_mul, ← mul_assoc]

private theorem famL_mul_koszulContr {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a : Module.End ℂ V} {b : Fin n → Module.End ℂ V} (h : ∀ k, a * b k = b k * a) :
    (famL a : Module.End ℂ (Finset (Fin n) → V)) * ∑ k, kContr k * famL (b k) =
      (∑ k, kContr k * famL (b k)) * famL a := by
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, ← kContr_mul_famL, mul_assoc, ← famL_mul, h k, famL_mul, ← mul_assoc]

/-- `∂_{z_j}` acting on every coefficient commutes with `∂̃_z`. -/
theorem famL_smoothDz_mul_tDel (U : Opens (Fin (n + 1) → ℂ)) (j : Fin (n + 1)) :
    famL (smoothDz U j) * tDel U = tDel U * famL (smoothDz U j) :=
  famL_mul_koszul fun _ => (commute_smoothDz U _ _).eq

theorem famL_smoothDzc_mul_tDel (U : Opens (Fin (n + 1) → ℂ)) (j : Fin (n + 1)) :
    famL (smoothDzc U j) * tDel U = tDel U * famL (smoothDzc U j) :=
  famL_mul_koszul fun _ => (commute_smoothDz_smoothDzc U _ _).eq.symm

theorem famL_smoothDz_mul_tDbarC (U : Opens (Fin (n + 1) → ℂ)) (j : Fin (n + 1)) :
    famL (smoothDz U j) * tDbarC U = tDbarC U * famL (smoothDz U j) :=
  famL_mul_koszulContr fun _ => (commute_smoothDz_smoothDzc U _ _).eq

theorem famL_smoothDzc_mul_tDbarC (U : Opens (Fin (n + 1) → ℂ)) (j : Fin (n + 1)) :
    famL (smoothDzc U j) * tDbarC U = tDbarC U * famL (smoothDzc U j) :=
  famL_mul_koszulContr fun _ => (commute_smoothDzc U _ _).eq

/-- `⋆ ∂̃_z† = (∑ w ∧ ∂̄) ⋆`. -/
theorem kComp_tDbarC (U : Opens (Fin (n + 1) → ℂ)) (f : Finset (Fin n) → SmoothOn U) :
    kComp (tDbarC U f) = tDbar U (kComp f) := by
  simp only [tDbarC, tDbar, LinearMap.sum_apply, map_sum, mul_apply_eq_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_apply_eq_comp kComp, kComp_mul_kContr, mul_apply_eq_comp, ← mul_apply_eq_comp kComp,
    kComp_mul_famL, mul_apply_eq_comp]

theorem tDel_apply (U : Opens (Fin (n + 1) → ℂ)) (f : Finset (Fin n) → SmoothOn U)
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDel U f K z = ∑ k ∈ K, koszulSign k K * smoothDz U k.castSucc (f (K.erase k)) z := by
  simp only [tDel, LinearMap.sum_apply, Finset.sum_apply, SmoothOn.sum_apply, mul_apply_eq_comp,
    kWedge_apply, famL_apply]
  have e : ∀ k, ((if k ∈ K then koszulSign k K • smoothDz U k.castSucc (f (K.erase k)) else 0 :
      SmoothOn U) : (Fin (n + 1) → ℂ) → ℂ) z = if k ∈ K then koszulSign k K *
        smoothDz U k.castSucc (f (K.erase k)) z else 0 := fun k => by
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_mem, Finset.univ_inter]

private theorem tDbar_apply (U : Opens (Fin (n + 1) → ℂ)) (f : Finset (Fin n) → SmoothOn U)
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDbar U f K z = ∑ k ∈ K, koszulSign k K * smoothDzc U k.castSucc (f (K.erase k)) z := by
  simp only [tDbar, LinearMap.sum_apply, Finset.sum_apply, SmoothOn.sum_apply, mul_apply_eq_comp,
    kWedge_apply, famL_apply]
  have e : ∀ k, ((if k ∈ K then koszulSign k K • smoothDzc U k.castSucc (f (K.erase k)) else 0 :
      SmoothOn U) : (Fin (n + 1) → ℂ) → ℂ) z = if k ∈ K then koszulSign k K *
        smoothDzc U k.castSucc (f (K.erase k)) z else 0 := fun k => by
    split_ifs <;> simp
  simp only [e, Finset.sum_ite_mem, Finset.univ_inter]

theorem tDbarC_apply (U : Opens (Fin (n + 1) → ℂ)) (f : Finset (Fin n) → SmoothOn U)
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDbarC U f K z = ∑ k ∈ Kᶜ, koszulSign k (insert k K) *
      smoothDzc U k.castSucc (f (insert k K)) z := by
  simp only [tDbarC, LinearMap.sum_apply, Finset.sum_apply, SmoothOn.sum_apply,
    mul_apply_eq_comp, kContr_apply, famL_apply]
  have e : ∀ k, ((if k ∈ K then 0 else koszulSign k (insert k K) •
      smoothDzc U k.castSucc (f (insert k K)) : SmoothOn U) : (Fin (n + 1) → ℂ) → ℂ) z =
        if k ∈ Kᶜ then koszulSign k (insert k K) * smoothDzc U k.castSucc (f (insert k K)) z
        else 0 := fun k => by
    by_cases hk : k ∈ K <;> simp [hk]
  simp only [e, Finset.sum_ite_mem, Finset.univ_inter]

/-- Families agreeing coefficientwise on `W`. -/
def FamEqOn {U V : Opens (Fin (n + 1) → ℂ)} (W : Set (Fin (n + 1) → ℂ))
    (f : Finset (Fin n) → SmoothOn U) (g : Finset (Fin n) → SmoothOn V) : Prop :=
  ∀ K, EqOn (f K : (Fin (n + 1) → ℂ) → ℂ) (g K) W

section FamEqOn

variable {U V : Opens (Fin (n + 1) → ℂ)} {W : Set (Fin (n + 1) → ℂ)}

theorem FamEqOn.mono {W' : Set (Fin (n + 1) → ℂ)} {f : Finset (Fin n) → SmoothOn U}
    {g : Finset (Fin n) → SmoothOn V} (h : FamEqOn W f g) (hW : W' ⊆ W) : FamEqOn W' f g :=
  fun K => (h K).mono hW

theorem FamEqOn.trans {U' : Opens (Fin (n + 1) → ℂ)} {f : Finset (Fin n) → SmoothOn U}
    {g : Finset (Fin n) → SmoothOn V} {h : Finset (Fin n) → SmoothOn U'} (h₁ : FamEqOn W f g)
    (h₂ : FamEqOn W g h) : FamEqOn W f h := fun K => (h₁ K).trans (h₂ K)

theorem FamEqOn.symm {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V}
    (h : FamEqOn W f g) : FamEqOn W g f := fun K => (h K).symm

theorem FamEqOn.of_eq {f g : Finset (Fin n) → SmoothOn U} (h : f = g) : FamEqOn W f g :=
  fun _ => h ▸ fun _ _ => rfl

theorem FamEqOn.add {f f' : Finset (Fin n) → SmoothOn U} {g g' : Finset (Fin n) → SmoothOn V}
    (h : FamEqOn W f g) (h' : FamEqOn W f' g') : FamEqOn W (f + f') (g + g') :=
  fun K z hz => by simp [h K hz, h' K hz]

theorem FamEqOn.sub {f f' : Finset (Fin n) → SmoothOn U} {g g' : Finset (Fin n) → SmoothOn V}
    (h : FamEqOn W f g) (h' : FamEqOn W f' g') : FamEqOn W (f - f') (g - g') :=
  fun K z hz => by simp [h K hz, h' K hz]

theorem FamEqOn.neg {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V}
    (h : FamEqOn W f g) : FamEqOn W (-f) (-g) :=
  fun K z hz => by simp [h K hz]

theorem FamEqOn.smul {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V}
    (h : FamEqOn W f g) (c : ℂ) : FamEqOn W (c • f) (c • g) :=
  fun K z hz => by simp [h K hz]

theorem FamEqOn.kComp {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V}
    (h : FamEqOn W f g) : FamEqOn W (kComp f) (kComp g) :=
  fun K z hz => by simp [kComp_apply, h Kᶜ hz]

theorem FamEqOn.famL_smoothDz (hW : IsOpen W) (hWU : W ⊆ U) (hWV : W ⊆ V)
    {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V} (h : FamEqOn W f g)
    (j : Fin (n + 1)) : FamEqOn W (famL (smoothDz U j) f) (famL (smoothDz V j) g) :=
  fun K => smoothDz_eqOn hW hWU hWV (h K) j

theorem FamEqOn.famL_smoothDzc (hW : IsOpen W) (hWU : W ⊆ U) (hWV : W ⊆ V)
    {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V} (h : FamEqOn W f g)
    (j : Fin (n + 1)) : FamEqOn W (famL (smoothDzc U j) f) (famL (smoothDzc V j) g) :=
  fun K => smoothDzc_eqOn hW hWU hWV (h K) j

theorem FamEqOn.tDel (hW : IsOpen W) (hWU : W ⊆ U) (hWV : W ⊆ V)
    {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V} (h : FamEqOn W f g) :
    FamEqOn W (tDel U f) (tDel V g) := fun K z hz => by
  rw [tDel_apply, tDel_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [smoothDz_eqOn hW hWU hWV (h _) _ hz]

theorem FamEqOn.tDbar (hW : IsOpen W) (hWU : W ⊆ U) (hWV : W ⊆ V)
    {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V} (h : FamEqOn W f g) :
    FamEqOn W (tDbar U f) (tDbar V g) := fun K z hz => by
  rw [tDbar_apply, tDbar_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [smoothDzc_eqOn hW hWU hWV (h _) _ hz]

theorem FamEqOn.tDbarC (hW : IsOpen W) (hWU : W ⊆ U) (hWV : W ⊆ V)
    {f : Finset (Fin n) → SmoothOn U} {g : Finset (Fin n) → SmoothOn V} (h : FamEqOn W f g) :
    FamEqOn W (tDbarC U f) (tDbarC V g) := fun K z hz => by
  rw [tDbarC_apply, tDbarC_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [smoothDzc_eqOn hW hWU hWV (h _) _ hz]

end FamEqOn

/-! ## The Poincaré lemmata in `z̃` with a parameter, for families smooth on `ℂ^{n+1}` -/

private theorem tDel_top_apply (f : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)))
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDel ⊤ f K z = tDelFun (fun K => (f K : (Fin (n + 1) → ℂ) → ℂ)) K z := by
  simp [tDel_apply, tDelFun, smoothDz_top_apply]

private theorem tDbar_top_apply (f : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)))
    (K : Finset (Fin n)) (z : Fin (n + 1) → ℂ) :
    tDbar ⊤ f K z = tDbarFun (fun K => (f K : (Fin (n + 1) → ℂ) → ℂ)) K z := by
  simp [tDbar_apply, tDbarFun, smoothDzc_top_apply]

/-- **`∂̃_z α = φ` with `α` holomorphic in `z_L`**, on a smaller polydisc, for a family smooth on
`ℂ^{n+1}`, `0` in degree `0`, with `∂̃_z φ = 0` and `∂_{z̄_L} φ = 0` on the polydisc. -/
theorem exists_tDel_eq {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i)
    (hRR : ∀ i, R' i < R i) {φ : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ))}
    (hφ0 : EqOn (φ ∅ : (Fin (n + 1) → ℂ) → ℂ) 0 (openPolydisc c R))
    (hcl : FamEqOn (V := ⊤) (openPolydisc c R) (tDel ⊤ φ) 0)
    (hL : FamEqOn (V := ⊤) (openPolydisc c R) (famL (smoothDzc ⊤ (Fin.last n)) φ) 0) :
    ∃ α : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)),
      FamEqOn (openPolydisc c R') (tDel ⊤ α) φ ∧
        FamEqOn (V := ⊤) (openPolydisc c R') (famL (smoothDzc ⊤ (Fin.last n)) α) 0 := by
  obtain ⟨α, hα, hdα, hαL⟩ := exists_tDelFun_eq hR' hRR (φ := fun K => (φ K : _ → ℂ))
    (fun K => (φ K).contDiff_top.contDiffOn) hφ0
    (fun K z hz => by rw [← tDel_top_apply]; exact hcl K hz)
    (fun K z hz => by rw [← smoothDzc_top_apply]; exact hL K hz)
  refine ⟨fun K => SmoothOn.ofContDiff (α K) (hα K), fun K z hz => ?_, fun K z hz => ?_⟩
  · rw [tDel_top_apply]; exact hdα K hz
  · simp only [famL_apply, smoothDzc_top_apply]
    exact hαL K z hz

/-- **`∂̃_z† α = φ` with `α` antiholomorphic in `z_L`**, on a smaller polydisc, for a family
smooth on `ℂ^{n+1}`, `0` in the top degree, with `∂̃_z† φ = 0` and `∂_{z_L} φ = 0` on the
polydisc; through the complement map. -/
theorem exists_tDbarC_eq {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i)
    (hRR : ∀ i, R' i < R i) {φ : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ))}
    (hφ0 : EqOn (φ Finset.univ : (Fin (n + 1) → ℂ) → ℂ) 0 (openPolydisc c R))
    (hcl : FamEqOn (V := ⊤) (openPolydisc c R) (tDbarC ⊤ φ) 0)
    (hL : FamEqOn (V := ⊤) (openPolydisc c R) (famL (smoothDz ⊤ (Fin.last n)) φ) 0) :
    ∃ α : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)),
      FamEqOn (openPolydisc c R') (tDbarC ⊤ α) φ ∧
        FamEqOn (V := ⊤) (openPolydisc c R') (famL (smoothDz ⊤ (Fin.last n)) α) 0 := by
  have hψ0 : EqOn ((kComp φ) ∅ : (Fin (n + 1) → ℂ) → ℂ) 0 (openPolydisc c R) := fun z hz => by
    simp [kComp_apply, hφ0 hz]
  have hψcl : FamEqOn (V := ⊤) (openPolydisc c R) (tDbar ⊤ (kComp φ)) 0 := by
    rw [← kComp_tDbarC]
    simpa using hcl.kComp
  have hψL : FamEqOn (V := ⊤) (openPolydisc c R) (famL (smoothDz ⊤ (Fin.last n)) (kComp φ)) 0 := by
    rw [← mul_apply_eq_comp, ← kComp_mul_famL, mul_apply_eq_comp]
    simpa using hL.kComp
  set ψ : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)) := kComp φ with hψdef
  obtain ⟨β, hβ, hdβ, hβL⟩ := exists_tDbarFun_eq_of_partialDel hR' hRR
    (φ := fun K => (ψ K : _ → ℂ)) (fun K => (ψ K).contDiff_top.contDiffOn) hψ0
    (fun K z hz => by rw [← tDbar_top_apply]; exact hψcl K hz)
    (fun K z hz => by rw [← smoothDz_top_apply]; exact hψL K hz)
  set β' : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)) :=
    fun K => SmoothOn.ofContDiff (β K) (hβ K)
  have hdβ' : FamEqOn (openPolydisc c R') (tDbar ⊤ β') (kComp φ) := fun K z hz => by
    rw [tDbar_top_apply]; exact hdβ K hz
  have hu : compSign (Finset.univ : Finset (Fin n)) * compSign (Finset.univ : Finset (Fin n)) = 1 :=
    compSign_mul_self _
  refine ⟨compSign (Finset.univ : Finset (Fin n)) • kComp β', ?_, ?_⟩
  · have h1 : kComp (tDbarC ⊤ (compSign (Finset.univ : Finset (Fin n)) • kComp β')) =
        tDbar ⊤ β' := by
      rw [map_smul, map_smul, kComp_tDbarC, kComp_kComp, map_smul, smul_smul, hu, one_smul]
    have h2 : FamEqOn (openPolydisc c R')
        (kComp (kComp (tDbarC ⊤ (compSign (Finset.univ : Finset (Fin n)) • kComp β'))))
        (kComp (kComp φ)) := by
      rw [h1]; exact hdβ'.kComp
    rw [kComp_kComp, kComp_kComp] at h2
    have h3 := h2.smul (compSign (Finset.univ : Finset (Fin n)))
    rwa [smul_smul, smul_smul, hu, one_smul, one_smul] at h3
  · have hβ'L : FamEqOn (V := ⊤) (openPolydisc c R') (famL (smoothDz ⊤ (Fin.last n)) β') 0 :=
      fun K z hz => by
        simp only [famL_apply, smoothDz_top_apply]
        exact hβL K z hz
    rw [map_smul, ← mul_apply_eq_comp (famL _), ← kComp_mul_famL, mul_apply_eq_comp]
    simpa using (hβ'L.kComp).smul (compSign (Finset.univ : Finset (Fin n)))

end Smooth

/-! ## The Cauchy transform in `z_L`, cut off -/

section Cauchy

open TopologicalSpace MeasureTheory

variable {m : ℕ}

/-- On the lines in the direction `e_j` through points whose `j`-th coordinate is in the inner
discs, `∂ⱼ(χf) = χ ∂ⱼf` and `∂̄ⱼ(χf) = χ ∂̄ⱼf`. -/
private theorem partialDel_cutoff_mul (c : Fin m → ℂ) (φ : ∀ j, ContDiffBump (c j))
    {f : (Fin m → ℂ) → ℂ} (hf : ContDiff ℝ 1 f) {y : Fin m → ℂ} {j : Fin m}
    (hy : y j ∈ ball (c j) (φ j).rIn) :
    partialDel (fun x => polydiscCutoff c φ x * f x) j y =
      polydiscCutoff c φ y * partialDel f j y := by
  have hχ := (contDiff_polydiscCutoff c φ).differentiable (by simp) y
  have hfd := hf.differentiable one_ne_zero y
  simp only [partialDel, fderiv_fun_mul hχ hfd, add_apply, smul_apply, smul_eq_mul,
    fderiv_polydiscCutoff_single c φ hy]
  ring

private theorem partialDbar_cutoff_mul (c : Fin m → ℂ) (φ : ∀ j, ContDiffBump (c j))
    {f : (Fin m → ℂ) → ℂ} (hf : ContDiff ℝ 1 f) {y : Fin m → ℂ} {j : Fin m}
    (hy : y j ∈ ball (c j) (φ j).rIn) :
    partialDbar (fun x => polydiscCutoff c φ x * f x) j y =
      polydiscCutoff c φ y * partialDbar f j y := by
  have hχ := (contDiff_polydiscCutoff c φ).differentiable (by simp) y
  have hfd := hf.differentiable one_ne_zero y
  simp only [partialDbar, fderiv_fun_mul hχ hfd, add_apply, smul_apply, smul_eq_mul,
    fderiv_polydiscCutoff_single c φ hy]
  ring

/-- **`∂ₖTⱼg = Tⱼ∂ₖg`** for every `k`, `g` of class `C¹` with compact support. -/
private theorem partialDel_coordCauchyTransform (j k : Fin m) {g : (Fin m → ℂ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (z : Fin m → ℂ) :
    partialDel (coordCauchyTransform j g) k z = coordCauchyTransform j (partialDel g k) z := by
  have hcont : ∀ v, Continuous fun x : ℂ => fderiv ℝ g (z + x • Pi.single j (1 : ℂ)) v :=
    fun v => ((hg.continuous_fderiv one_ne_zero).comp (continuous_const.add
      (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hcs : ∀ v, HasCompactSupport fun x : ℂ => fderiv ℝ g (z + x • Pi.single j (1 : ℂ)) v :=
    fun v => (hasCompactSupport_line (hc.fderiv ℝ) j z).mono fun x hx h => hx (by simp [h])
  rw [partialDel, fderiv_coordCauchyTransform j hg hc, fderiv_coordCauchyTransform j hg hc,
    coordCauchyTransform_eq, coordCauchyTransform_eq, coordCauchyTransform_eq, sub_eq_add_neg,
    ← neg_mul, ← cauchyTransform_add_smul (hcont _) (hcs _) (hcont _) (hcs _),
    cauchyTransform_apply, cauchyTransform_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [partialDel]
  ring

private theorem coordCauchyTransform_add_mul (j : Fin m) {g h : (Fin m → ℂ) → ℂ}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hh : Continuous h) (hhc : HasCompactSupport h)
    (a : ℂ) (z : Fin m → ℂ) :
    coordCauchyTransform j (fun y => g y + a * h y) z =
      coordCauchyTransform j g z + a * coordCauchyTransform j h z := by
  have hl : Continuous fun x : ℂ => z + x • Pi.single j (1 : ℂ) :=
    continuous_const.add (continuous_id.smul continuous_const)
  rw [coordCauchyTransform_eq, coordCauchyTransform_eq, coordCauchyTransform_eq]
  exact cauchyTransform_add_smul (hg.comp hl) (hasCompactSupport_line hgc j z) (hh.comp hl)
    (hasCompactSupport_line hhc j z) a 0

variable {n : ℕ}

local notation "𝒮" => SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ))

/-- **The Cauchy transform in `z_L`, cut off**: on `D = ∏ⱼ B(cⱼ, Rⱼ)` and a smaller
`D' = ∏ⱼ B(cⱼ, R'ⱼ)`, a linear `T` on the functions smooth on `ℂ^{n+1}` with `∂_{z̄_L} T f = f`
on `D'`, `T f = 0` on `D'` where `f = 0` on `D`, commuting with the `∂_{z_k}`, `∂_{z̄_k}`, `k < n`,
on `D'`: `T f = T_L(χf)`, `χ` a product cutoff equal to `1` near `D̄'` and supported in `D`. -/
theorem exists_cauchyOp_last {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) :
    ∃ T : 𝒮 →ₗ[ℂ] 𝒮,
      (∀ f : 𝒮, EqOn (smoothDzc ⊤ (Fin.last n) (T f) : _ → ℂ) f (openPolydisc c R')) ∧
      (∀ f : 𝒮, EqOn (f : _ → ℂ) 0 (openPolydisc c R) → EqOn (T f : _ → ℂ) 0 (openPolydisc c R')) ∧
      (∀ (k : Fin n) (f : 𝒮), EqOn (smoothDz ⊤ k.castSucc (T f) : _ → ℂ)
        (T (smoothDz ⊤ k.castSucc f)) (openPolydisc c R')) ∧
      (∀ (k : Fin n) (f : 𝒮), EqOn (smoothDzc ⊤ k.castSucc (T f) : _ → ℂ)
        (T (smoothDzc ⊤ k.castSucc f)) (openPolydisc c R')) := by
  set L := Fin.last n
  set Rm : Fin (n + 1) → ℝ := fun i => R' i + (R i - R' i) / 3
  set Ro : Fin (n + 1) → ℝ := fun i => R' i + 2 * (R i - R' i) / 3
  have hRm : ∀ i, R' i < Rm i := fun i => by simp only [Rm]; linarith [hRR i]
  have hRmo : ∀ i, Rm i < Ro i := fun i => by simp only [Rm, Ro]; linarith [hRR i]
  have hRoR : ∀ i, Ro i < R i := fun i => by simp only [Ro]; linarith [hRR i]
  set φ : ∀ j, ContDiffBump (c j) := fun j => ⟨Rm j, Ro j, (hR' j).trans (hRm j), hRmo j⟩
  set χ := polydiscCutoff c φ
  have hχ : ContDiff ℝ ∞ χ := contDiff_polydiscCutoff c φ
  have hχc : HasCompactSupport χ := hasCompactSupport_polydiscCutoff c φ
  have hχD : ∀ y, χ y ≠ 0 → y ∈ openPolydisc c R := fun y hy =>
    openPolydisc_mono (fun i => (hRoR i).le) (mem_openPolydisc_of_polydiscCutoff_ne_zero c φ hy)
  have hin : ∀ z ∈ openPolydisc c R', ∀ i, z i ∈ ball (c i) (φ i).rIn := fun z hz i =>
    ball_subset_ball (hRm i).le (mem_openPolydisc.1 hz i)
  have hg : ∀ f : 𝒮, ContDiff ℝ ∞ fun y => χ y * f y :=
    fun f => hχ.mul f.contDiff_top
  have hgc : ∀ f : 𝒮, HasCompactSupport fun y => χ y * f y :=
    fun f => hχc.mul_right
  let T : 𝒮 →ₗ[ℂ] 𝒮 :=
    { toFun := fun f => SmoothOn.ofContDiff (coordCauchyTransform L fun y => χ y * f y)
        (contDiff_coordCauchyTransform L (hg f) (hgc f))
      map_add' := fun f g => SmoothOn.ext fun z => by
        have := coordCauchyTransform_add_mul L (hg f).continuous (hgc f) (hg g).continuous (hgc g)
          1 z
        simp only [one_mul] at this
        simp only [SmoothOn.ofContDiff_apply, SmoothOn.add_apply, mul_add, this]
      map_smul' := fun a f => SmoothOn.ext fun z => by
        simp only [SmoothOn.ofContDiff_apply, SmoothOn.smul_apply, RingHom.id_apply,
          coordCauchyTransform]
        rw [← integral_const_mul]
        congr 1
        funext w
        ring }
  have hT : ∀ f z, T f z = coordCauchyTransform L (fun y => χ y * f y) z := fun _ _ => rfl
  have hline : ∀ (k : Fin n) (z : Fin (n + 1) → ℂ) (w : ℂ),
      (z - w • (Pi.single L (1 : ℂ) : Fin (n + 1) → ℂ)) k.castSucc = z k.castSucc :=
      fun k z w => by
    simp [L, Fin.castSucc_ne_last]
  refine ⟨T, fun f z hz => ?_, fun f hf z hz => ?_, fun k f z hz => ?_, fun k f z hz => ?_⟩
  · rw [smoothDzc_top_apply]
    change partialDbar (coordCauchyTransform L fun y => χ y * f y) L z = f z
    have h1 : χ z = 1 := polydiscCutoff_eq_one c φ fun i => ball_subset_closedBall (hin z hz i)
    rw [partialDbar_coordCauchyTransform_self L ((hg f).of_le (by simp)) (hgc f), h1, one_mul]
  · rw [hT]
    refine coordCauchyTransform_eq_zero_of_line fun w => ?_
    by_cases hχy : χ (z - w • Pi.single L (1 : ℂ)) = 0
    · rw [hχy, zero_mul]
    · rw [hf (hχD _ hχy), Pi.zero_apply, mul_zero]
  · rw [smoothDz_top_apply, hT]
    change partialDel (coordCauchyTransform L fun y => χ y * f y) k.castSucc z = _
    rw [partialDel_coordCauchyTransform L k.castSucc ((hg f).of_le (by simp)) (hgc f),
      coordCauchyTransform, coordCauchyTransform]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [partialDel_cutoff_mul c φ (f.contDiff_top.of_le (by simp))
      (by rw [hline]; exact hin z hz _), smoothDz_top_apply]
  · rw [smoothDzc_top_apply, hT]
    change partialDbar (coordCauchyTransform L fun y => χ y * f y) k.castSucc z = _
    rw [partialDbar_coordCauchyTransform L k.castSucc ((hg f).of_le (by simp)) (hgc f),
      coordCauchyTransform, coordCauchyTransform]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    rw [partialDbar_cutoff_mul c φ (f.contDiff_top.of_le (by simp))
      (by rw [hline]; exact hin z hz _), smoothDzc_top_apply]

/-- `f ↦ f ∘ ρ`, `ρ` the conjugation of `z_L`, on the functions smooth on `ℂ^{n+1}`. -/
private def reflectLast : 𝒮 →ₗ[ℂ]
    𝒮 where
  toFun f := SmoothOn.ofContDiff (f ∘ reflectCoords {Fin.last n})
    (f.contDiff_top.comp (reflectCoords _).contDiff)
  map_add' _ _ := SmoothOn.ext fun _ => rfl
  map_smul' _ _ := SmoothOn.ext fun _ => rfl

private theorem reflectLast_apply (f : 𝒮)
    (z : Fin (n + 1) → ℂ) : reflectLast f z = f (reflectCoords {Fin.last n} z) := rfl

private theorem smoothDz_reflectLast (j : Fin (n + 1)) (f : 𝒮)
    (z : Fin (n + 1) → ℂ) : smoothDz ⊤ j (reflectLast f) z =
      if j = Fin.last n then smoothDzc ⊤ j f (reflectCoords {Fin.last n} z)
      else smoothDz ⊤ j f (reflectCoords {Fin.last n} z) := by
  rw [smoothDz_top_apply, smoothDzc_top_apply, smoothDz_top_apply]
  change partialDel (f ∘ reflectCoords {Fin.last n}) j z = _
  rw [partialDel_comp_reflectCoords]
  simp only [Finset.mem_singleton]

private theorem smoothDzc_reflectLast (j : Fin (n + 1))
    (f : 𝒮) (z : Fin (n + 1) → ℂ) :
    smoothDzc ⊤ j (reflectLast f) z =
      if j = Fin.last n then smoothDz ⊤ j f (reflectCoords {Fin.last n} z)
      else smoothDzc ⊤ j f (reflectCoords {Fin.last n} z) := by
  rw [smoothDzc_top_apply, smoothDz_top_apply, smoothDzc_top_apply]
  change partialDbar (f ∘ reflectCoords {Fin.last n}) j z = _
  rw [partialDbar_comp_reflectCoords]
  simp only [Finset.mem_singleton]

/-- **The conjugate Cauchy transform in `z_L`, cut off**: `∂_{z_L} T f = f` on `D'`, by
conjugating `z_L`. -/
theorem exists_cauchyOp_last' {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) :
    ∃ T : 𝒮 →ₗ[ℂ] 𝒮,
      (∀ f : 𝒮, EqOn (smoothDz ⊤ (Fin.last n) (T f) : _ → ℂ) f (openPolydisc c R')) ∧
      (∀ f : 𝒮, EqOn (f : _ → ℂ) 0 (openPolydisc c R) → EqOn (T f : _ → ℂ) 0 (openPolydisc c R')) ∧
      (∀ (k : Fin n) (f : 𝒮), EqOn (smoothDz ⊤ k.castSucc (T f) : _ → ℂ)
        (T (smoothDz ⊤ k.castSucc f)) (openPolydisc c R')) ∧
      (∀ (k : Fin n) (f : 𝒮), EqOn (smoothDzc ⊤ k.castSucc (T f) : _ → ℂ)
        (T (smoothDzc ⊤ k.castSucc f)) (openPolydisc c R')) := by
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_cauchyOp_last (c := reflectCoords {Fin.last n} c) hR' hRR
  have hρ : ∀ {z : Fin (n + 1) → ℂ} {R : Fin (n + 1) → ℝ}, z ∈ openPolydisc c R →
      reflectCoords {Fin.last n} z ∈ openPolydisc (reflectCoords {Fin.last n} c) R :=
    fun hz => (mem_openPolydisc_reflectCoords _).2 hz
  have hne : ∀ k : Fin n, k.castSucc ≠ Fin.last n := fun k => Fin.castSucc_ne_last k
  refine ⟨reflectLast ∘ₗ T ∘ₗ reflectLast, fun f z hz => ?_, fun f hf z hz => ?_,
    fun k f z hz => ?_, fun k f z hz => ?_⟩
  · simp only [LinearMap.comp_apply, smoothDz_reflectLast, ↓reduceIte]
    rw [h1 _ (hρ hz), reflectLast_apply, reflectCoords_reflectCoords]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, reflectLast_apply]
    refine h2 _ (fun y hy => ?_) (hρ hz)
    rw [reflectLast_apply]
    refine hf ((mem_openPolydisc_reflectCoords {Fin.last n}).1 ?_)
    rw [reflectCoords_reflectCoords]
    exact hy
  · have e : smoothDz ⊤ k.castSucc (reflectLast f) = reflectLast (smoothDz ⊤ k.castSucc f) :=
      SmoothOn.ext fun y => by simp only [smoothDz_reflectLast, hne k, ↓reduceIte]; rfl
    simp only [LinearMap.comp_apply, smoothDz_reflectLast, hne k, ↓reduceIte]
    rw [h3 k _ (hρ hz), e, reflectLast_apply]
  · have e : smoothDzc ⊤ k.castSucc (reflectLast f) = reflectLast (smoothDzc ⊤ k.castSucc f) :=
      SmoothOn.ext fun y => by simp only [smoothDzc_reflectLast, hne k, ↓reduceIte]; rfl
    simp only [LinearMap.comp_apply, smoothDzc_reflectLast, hne k, ↓reduceIte]
    rw [h4 k _ (hρ hz), e, reflectLast_apply]

end Cauchy

end ClassicalAnalysis.SeveralComplex
