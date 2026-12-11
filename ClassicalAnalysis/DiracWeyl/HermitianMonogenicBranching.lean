/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianMonogenicProjection

/-!
# The Hermitean Fischer decompositions by the spinor degree `r`

[BDeSL15, §4] indexes the spinor-valued polynomials by the homogeneity `r` of their values in
`S_n^r`, the eigenvalue of the spin-Euler operator `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`; [BDS10] by `v = n − r`
(`hMonSpin 𝔊 a b v` is the eigenspace of `β` for `n − v`). Here the decompositions of [BDS10] are
read with `v = n − r` and the embedding operators rescaled to the paper's:

* `hHarmSpin_eq_r` — `H^{n,r}_{a,b} = M^{n,r}_{a,b} ⊕ z M^{n,r+1}_{a−1,b} ⊕ z† M^{n,r−1}_{a,b−1} ⊕
  ((a − 1 + r) z z† − (b − 1 + n − r) z† z) M^{n,r}_{a−1,b−1}` (with `hHarmSpin_unique_r`);
* `hPsiR` — `(b + n − r) z + (a + r) z†`, a nonzero multiple of `hPsi` for `0 < r < n`, so the
  second summand of the Fischer decomposition of `M_k` is `⨁ ((b + n − r) z + (a + r) z†) M^{n,r}_{a,b}`
  (`map_hPsiR`);
* `finrank_hMonSpinS_closedForm_r` — `dim M^{n,r}_{a,b} = (a + b + n)/(a + r) C(b + n − r − 1, b)
  C(a + n − 1, a) C(b + n − 1, r − 1)`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

section Split

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- **`(a − 1 + r) z z† − (b − 1 + n − r) z† z`**, the last embedding operator of [BDeSL15, (11)]. -/
def hTopR (a b r : ℤ) : Module.End ℂ (HPoly A n) :=
  ((a : ℂ) - 1 + r) • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) -
    ((b : ℂ) - 1 + n - r) • ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz)

private theorem hTopR_eq (a b r : ℤ) : hTopR 𝔊 a b r = hTopC 𝔊 a b (n - r) := by
  simp only [hTopR, hTopC]
  push_cast
  congr 2 <;> ring

/-- **[BDeSL15, (11)]**: `H^{n,r}_{a,b} = M^{n,r}_{a,b} + z M^{n,r+1}_{a−1,b} + z† M^{n,r−1}_{a,b−1} +
((a − 1 + r) z z† − (b − 1 + n − r) z† z) M^{n,r}_{a−1,b−1}`. -/
theorem hHarmSpin_eq_r (a b r : ℤ) :
    hHarmSpin 𝔊 a b (n - r) = hMonSpin 𝔊 a b (n - r) ⊔
      (hMonSpin 𝔊 (a - 1) b (n - (r + 1))).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 a (b - 1) (n - (r - 1))).map (hPolyDW 𝔊).hzDagger ⊔
        (hMonSpin 𝔊 (a - 1) (b - 1) (n - r)).map (hTopR 𝔊 a b r) := by
  rw [hTopR_eq, show (n : ℤ) - (r + 1) = n - r - 1 by ring,
    show (n : ℤ) - (r - 1) = n - r + 1 by ring]
  exact hHarmSpin_eq_hTopC (𝔊 := 𝔊) a b (n - r)

variable {𝔊} in
/-- **(11) is direct.** -/
theorem hHarmSpin_unique_r {a b r : ℤ} {x₁ x₂ x₃ x₄ : HPoly A n}
    (h₁ : x₁ ∈ hMonSpin 𝔊 a b (n - r))
    (h₂ : x₂ ∈ (hMonSpin 𝔊 (a - 1) b (n - (r + 1))).map (hPolyDW 𝔊).hz)
    (h₃ : x₃ ∈ (hMonSpin 𝔊 a (b - 1) (n - (r - 1))).map (hPolyDW 𝔊).hzDagger)
    (h₄ : x₄ ∈ (hMonSpin 𝔊 (a - 1) (b - 1) (n - r)).map (hTopR 𝔊 a b r))
    (h : x₁ + x₂ + x₃ + x₄ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  rw [show (n : ℤ) - (r + 1) = n - r - 1 by ring] at h₂
  rw [show (n : ℤ) - (r - 1) = n - r + 1 by ring] at h₃
  rw [hTopR_eq] at h₄
  exact hHarmSpin_unique_hTopC h₁ h₂ h₃ h₄ h

/-- **`(b + n − r) z + (a + r) z†`**, the embedding operator of [BDeSL15, (12)]. -/
def hPsiR (a b r : ℤ) : Module.End ℂ (HPoly A n) :=
  ((b : ℂ) + n - r) • (hPolyDW 𝔊).hz + ((a : ℂ) + r) • (hPolyDW 𝔊).hzDagger

private theorem hPsiR_eq {k a b r : ℤ} (hk : b = k - a - 1) (h₁ : (b : ℂ) + n - r ≠ 0)
    (h₂ : (a : ℂ) + r ≠ 0) :
    hPsiR 𝔊 a b r = (((a : ℂ) + r) * ((b : ℂ) + n - r)) • hPsi 𝔊 k a (n - r) := by
  subst hk
  have h₁' : (k : ℂ) - a - 1 + ((n : ℂ) - r) ≠ 0 := by
    rw [show (k : ℂ) - a - 1 + ((n : ℂ) - r) = ((k - a - 1 : ℤ) : ℂ) + n - r by push_cast; ring]
    exact h₁
  have h₂' : (a : ℂ) + n - ((n : ℂ) - r) ≠ 0 := by
    rw [show (a : ℂ) + n - ((n : ℂ) - r) = a + r by ring]; exact h₂
  simp only [hPsiR, hPsi, smul_add, smul_smul]
  push_cast
  congr 2
  · field_simp; ring
  · field_simp; ring

/-- For `0 < r < n`, `a, b ≥ 0`, the rescaled operator has the same image. -/
theorem map_hPsiR {k a r : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ k - a - 1) (hr : 0 < r) (hrn : r < n) :
    (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r) =
      (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsi 𝔊 k a (n - r)) := by
  have h₁ : ((k - a - 1 : ℤ) : ℂ) + n - r ≠ 0 := by
    rw [← Int.cast_natCast, ← Int.cast_add, ← Int.cast_sub]; exact_mod_cast (by omega)
  have h₂ : (a : ℂ) + r ≠ 0 := by
    rw [← Int.cast_add]; exact_mod_cast (by omega)
  rw [hPsiR_eq 𝔊 rfl h₁ h₂, Submodule.map_smul _ _ _ (mul_ne_zero h₂ h₁)]

private theorem iSup_Icc_reflect {M : Type*} [CompleteLattice M] (f : ℤ → M) (lo hi N : ℤ) :
    ⨆ r ∈ Finset.Icc lo hi, f (N - r) = ⨆ v ∈ Finset.Icc (N - hi) (N - lo), f v := by
  refine le_antisymm (iSup₂_le fun r hr => le_iSup₂_of_le (N - r) ?_ le_rfl)
    (iSup₂_le fun v hv => le_iSup₂_of_le (N - v) ?_ (by rw [sub_sub_cancel]))
  · simp only [Finset.mem_Icc] at hr ⊢; omega
  · simp only [Finset.mem_Icc] at hv ⊢; omega

/-- **[BDeSL15, (12)]**: `M_k = ⨁_{a+b=k} ⨁_{r=0}^n M^{n,r}_{a,b} ⊕
⨁_{a+b=k−1} ⨁_{r=1}^{n−1} ((b + n − r) z + (a + r) z†) M^{n,r}_{a,b}`. -/
theorem hMonDeg_eq_r (k : ℤ) :
    hMonDeg 𝔊 k = (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r)) ⊔
        (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) ∧
      Disjoint (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r))
        (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) := by
  have e1 : (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r)) =
      hHMonDeg 𝔊 k := by
    rw [hHMonDeg_eq_iSup]
    refine iSup_congr fun a => iSup_congr fun _ => ?_
    rw [iSup_Icc_reflect (fun v => hMonSpin 𝔊 a (k - a) v), sub_self, sub_zero]
  have e2 : (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
      (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) = hPsiSum 𝔊 k := by
    rw [hPsiSum]
    refine iSup_congr fun a => iSup_congr fun ha => ?_
    simp only [Finset.mem_Icc] at ha
    have : ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
        (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r) =
        ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsi 𝔊 k a (n - r)) := by
      refine iSup_congr fun r => iSup_congr fun hr => ?_
      simp only [Finset.mem_Icc] at hr
      exact map_hPsiR 𝔊 ha.1 (by omega) (by omega) (by omega)
    rw [this, iSup_Icc_reflect (fun v => (hMonSpin 𝔊 a (k - a - 1) v).map (hPsi 𝔊 k a v)),
      show (n : ℤ) - ((n : ℤ) - 1) = 1 by ring]
  rw [e1, e2]
  exact hMonDeg_eq_sup 𝔊 k

/-- **(12) is direct** in its second summand. -/
theorem iSupIndep_hPsiR (k : ℤ) :
    iSupIndep fun x : {x : ℤ × ℤ // x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)} =>
      (hMonSpin 𝔊 x.1.1 (k - x.1.1 - 1) (n - x.1.2)).map (hPsiR 𝔊 x.1.1 (k - x.1.1 - 1) x.1.2) := by
  have hf : Function.Injective fun x : {x : ℤ × ℤ //
      x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)} =>
      (⟨(x.1.1, n - x.1.2), x.2.1, by
        have := x.2.2; simp only [Finset.mem_Icc] at this ⊢; omega⟩ : {x : ℤ × ℤ //
          x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)}) := by
    intro x y h
    simp only [Subtype.mk.injEq, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 (by linarith [h.2]))
  convert (iSupIndep_hPsi 𝔊 k).comp hf using 1
  funext x
  have hx := x.2
  simp only [Finset.mem_Icc] at hx
  exact map_hPsiR 𝔊 hx.1.1 (by omega) (by omega) (by omega)

end Split

/-! ## The dimensions -/

section Closed

variable {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A] {n : ℕ}
  {𝔊 : CliffordGens A (n + n)} {I : A} {ι : Type*} [Fintype ι]

/-- **[BDeSL15, Remark 2]**: for `0 < r < n`, `dim M^{n,r}_{a,b} = (a + b + n)/(a + r)
C(b + n − r − 1, b) C(a + n − 1, a) C(b + n − 1, r − 1)` ([BDS10, §7] with `v = n − r`). -/
theorem finrank_hMonSpinS_closedForm_r (bA : Module.Basis ι ℂ A) (hn : 0 < n) (hI : I * I = I)
    (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v) {a b r : ℕ}
    (hr : 0 < r) (hrn : r < n) :
    (Module.finrank ℂ ↥(hMonSpin 𝔊 a b ((n - r : ℕ) : ℤ) ⊓ hSpinorVal I) : ℚ) =
      ((a : ℚ) + b + n) / ((a : ℚ) + r) * ((b + n - r - 1).choose b : ℚ) *
        ((a + n - 1).choose a : ℚ) * ((b + n - 1).choose (r - 1) : ℚ) := by
  rw [finrank_hMonSpinS_closedForm bA hn hI hs (v := n - r) (by omega) (by omega),
    show b + (n - r) - 1 = b + n - r - 1 by omega, show n - (n - r) - 1 = r - 1 by omega]
  push_cast [show r ≤ n by omega]
  ring_nf

end Closed

end ClassicalAnalysis
