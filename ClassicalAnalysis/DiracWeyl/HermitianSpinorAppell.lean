/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianSpinorGelfandTsetlin

/-!
# The Appell property of the bases `g^ν_μ`

[BDeSL15, §4, Proposition 8 and Remark 4]: for the Gel'fand–Tsetlin bases `g^ν_μ` of
`M^{n,r}_{a,b}` (`spB`),

* `dz_last_spB`, `dz_last_spB_eq_zero`, `dzc_last_spB`, `dzc_last_spB_eq_zero` — **Proposition 8
  (i)–(ii)**: `∂_{z_n} g^ν_μ = a g^ν_{(a−1,b)μ̲}` if `a > a_{n−1}`, `0` if `a = a_{n−1}`, and likewise
  for `∂_{z_nᶜ}`;
* `gtDerivOp_spB` — **Proposition 8 (iii)**: `∂_μ g^ν_μ = μ! 𝔣†_ν`, `𝔣†_ν = (𝔣_n†)^{r−r_{n−1}} ⋯
  (𝔣₁†)^{r₁} I` (`spNu`);
* `spNu_linearIndependent`, `span_spNu` — **Remark 4**: the `𝔣†_ν` with `r_n = r` form a basis of
  the spinors of degree `r` (the range of `ρ` where `β = r`), the case `a = b = 0` of Proposition 7.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial TensorProduct

namespace ClassicalAnalysis

/-! ## `∂_μ` as a linear map -/

/-- **`∂_μ`** as an endomorphism, on the polynomials in the variables `ι`. -/
def gtDerivOp {N : ℕ} :
    (m : ℕ) → (Fin (m + 1 + (m + 1)) → Fin N) → (Fin (m + 1) → ℕ) → (Fin (m + 1) → ℕ) →
      Module.End ℂ (MvPolynomial (Fin N) ℂ)
  | 0, ι, a, b => (pderiv (ι (Fin.castAdd 1 0))).toLinearMap ^ a 0 *
      (pderiv (ι (Fin.natAdd 1 0))).toLinearMap ^ b 0
  | m + 1, ι, a, b =>
    gtDerivOp m (ι ∘ hckRestrictIdx (m + 1)) (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) *
      ((pderiv (ι (zLastVar (m + 1)))).toLinearMap ^ (a (Fin.last (m + 1)) - a (Fin.last m).castSucc) *
        (pderiv (ι (zcLastVar (m + 1)))).toLinearMap ^ (b (Fin.last (m + 1)) - b (Fin.last m).castSucc))

private theorem pow_pderiv_apply {N : ℕ} (v : Fin N) (j : ℕ) (p : MvPolynomial (Fin N) ℂ) :
    ((pderiv v).toLinearMap ^ j) p = (pderiv v)^[j] p := by
  rw [pow_apply_eq_iterate]; rfl

/-- `∂_μ` is `gtDerivAt`. -/
theorem gtDerivOp_apply {N : ℕ} : ∀ (m : ℕ) (ι : Fin (m + 1 + (m + 1)) → Fin N)
    (a b : Fin (m + 1) → ℕ) (p : MvPolynomial (Fin N) ℂ), gtDerivOp m ι a b p = gtDerivAt m ι a b p
  | 0, ι, a, b, p => by simp only [gtDerivOp, gtDerivAt, mul_apply_eq_comp, pow_pderiv_apply]
  | m + 1, ι, a, b, p => by
    simp only [gtDerivOp, gtDerivAt, mul_apply_eq_comp, pow_pderiv_apply, gtDerivOp_apply m]

theorem gtDerivAt_rename {N N' : ℕ} {ι' : Fin N → Fin N'} (hι : Function.Injective ι') :
    ∀ (m : ℕ) (ι : Fin (m + 1 + (m + 1)) → Fin N) (a b : Fin (m + 1) → ℕ)
      (p : MvPolynomial (Fin N) ℂ),
      rename ι' (gtDerivAt m ι a b p) = gtDerivAt m (ι' ∘ ι) a b (rename ι' p)
  | 0, ι, a, b, p => by simp only [gtDerivAt, Function.comp_apply, pderiv_iterate_rename hι]
  | m + 1, ι, a, b, p => by
    simp only [gtDerivAt, gtDerivAt_rename hι m, Function.comp_apply, pderiv_iterate_rename hι]
    rfl

/-- `∂_μ` commutes with the lift. -/
theorem liftZ_gtDerivOp (m : ℕ) (a b : Fin (m + 1) → ℕ) (p : HZPoly (m + 1)) :
    liftZ (m + 1) (gtDerivOp m id a b p) = gtDerivOp m (hckRestrictIdx (m + 1)) a b (liftZ (m + 1) p) := by
  rw [gtDerivOp_apply, gtDerivOp_apply, liftZ, gtDerivAt_rename (hckRestrictIdx_injective _)]
  rfl

/-! ## Proposition 8 -/

section Appell

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **`𝔣†_ν = (𝔣_n†)^{r−r_{n−1}} ⋯ (𝔣₁†)^{r₁} I`** of a pattern. -/
def spNu : ∀ {k r a b : ℕ}, CliffordGens A (k + 1 + (k + 1)) → A → SGTP k r a b → A
  | 0, r, _, _, 𝔊, I, _ => if r = 0 then I else 𝔊.wittDagger 0 * I
  | k + 1, _, _, _, 𝔊, I, ⟨x, p⟩ =>
    if (x.2.2 : ℕ) = 0 then spNu (hckRestrictGens 𝔊) I p.1
    else 𝔊.wittDagger (Fin.last (k + 1)) * spNu (hckRestrictGens 𝔊) I p.1

theorem SGTP.rowA_last : ∀ {k r a b : ℕ} (p : SGTP k r a b), p.rowA (Fin.last k) = a
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, ⟨_, _⟩ => Fin.snoc_last (α := fun _ => ℕ) _ _

theorem SGTP.rowB_last : ∀ {k r a b : ℕ} (p : SGTP k r a b), p.rowB (Fin.last k) = b
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, ⟨_, _⟩ => Fin.snoc_last (α := fun _ => ℕ) _ _

private theorem SGTP.rowR_last : ∀ {k r a b : ℕ} (p : SGTP k r a b), p.rowR (Fin.last k) = r
  | 0, _, _, _, _ => rfl
  | _ + 1, _, _, _, ⟨_, _⟩ => Fin.snoc_last (α := fun _ => ℕ) _ _

/-- The pattern `(a − 1, b) μ̲`, for `a_{n−1} < a`. -/
def SGTP.lowerA {k r a b : ℕ} (y : SGTP (k + 1) r a b) (h : (y.step.1 : ℕ) < a) :
    SGTP (k + 1) r (a - 1) b :=
  ⟨(⟨y.step.1, by omega⟩, y.step.2), ⟨y.tail, by
    obtain ⟨x, ⟨p, hp⟩⟩ := y
    exact ⟨hp.1, fun h0 => by have := hp.2.1 h0; omega, hp.2.2⟩⟩⟩

/-- The pattern `(a, b − 1) μ̲`, for `b_{n−1} < b`. -/
def SGTP.lowerB {k r a b : ℕ} (y : SGTP (k + 1) r a b) (h : (y.step.2.1 : ℕ) < b) :
    SGTP (k + 1) r a (b - 1) :=
  ⟨(y.step.1, ⟨y.step.2.1, by omega⟩, y.step.2.2), ⟨y.tail, by
    obtain ⟨x, ⟨p, hp⟩⟩ := y
    exact ⟨hp.1, hp.2.1, fun h0 => by have := hp.2.2 h0; omega⟩⟩⟩

theorem SGTP.rowA_lowerA {k r a b : ℕ} (y : SGTP (k + 1) r a b) (h : (y.step.1 : ℕ) < a) :
    (y.lowerA h).rowA = Function.update y.rowA (Fin.last (k + 1)) (a - 1) ∧
      (y.lowerA h).rowB = y.rowB ∧ (y.lowerA h).rowR = y.rowR := by
  obtain ⟨x, ⟨p, hp⟩⟩ := y
  exact ⟨(Fin.update_snoc_last _ _ _).symm, rfl, rfl⟩

theorem SGTP.rowB_lowerB {k r a b : ℕ} (y : SGTP (k + 1) r a b) (h : (y.step.2.1 : ℕ) < b) :
    (y.lowerB h).rowB = Function.update y.rowB (Fin.last (k + 1)) (b - 1) ∧
      (y.lowerB h).rowA = y.rowA ∧ (y.lowerB h).rowR = y.rowR := by
  obtain ⟨x, ⟨p, hp⟩⟩ := y
  exact ⟨(Fin.update_snoc_last _ _ _).symm, rfl, rfl⟩

variable {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))} {I : A} {ρ : A →ₗ[ℂ] A}

private theorem hLift_spB_mem_brSub (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b) :
    hLift A (k + 1) (spB (hckRestrictGens 𝔊) I y.tail) ∈
      brSub 𝔊 y.step.1 y.step.2.1 (r - y.step.2.2) := by
  obtain ⟨hmem, hfix⟩ := spB_mem hV.restrict y.tail
  exact hLift_mem_brSub hmem (restrictProj_fixed hV hfix).1

/-- **[BDeSL15, Proposition 8 (i)]**: `∂_{z_n} g^ν_μ = a g^ν_{(a−1,b)μ̲}` if `a > a_{n−1}`. -/
theorem dz_last_spB (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b)
    (h : (y.step.1 : ℕ) < a) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) (spB 𝔊 I y) = (a : ℂ) • spB 𝔊 I (y.lowerA h) := by
  have hM := hLift_spB_mem_brSub hV y
  rw [spB_eq, spB_eq]
  change _ = (a : ℂ) • brOp 𝔊 r (a - 1) b (⟨y.step.1, by omega⟩, y.step.2) _
  unfold brOp
  split_ifs
  · exact dz_last_brX hM
  · exact dz_last_brXd hM

/-- **[BDeSL15, Proposition 8 (i)]**: `∂_{z_n} g^ν_μ = 0` if `a = a_{n−1}`. -/
theorem dz_last_spB_eq_zero (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b)
    (h : (y.step.1 : ℕ) = a) : (hPolyDW 𝔊).dz (Fin.last (k + 1)) (spB 𝔊 I y) = 0 := by
  have hM := hLift_spB_mem_brSub hV y
  rw [spB_eq]
  unfold brOp
  split_ifs
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [dz_last_brX hM]; simp [h0]
    · rw [dz_last_brX hM, brX_of_lt_left (show a - 1 < (y.step.1 : ℕ) by omega),
        LinearMap.zero_apply, smul_zero]
  · rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [dz_last_brXd hM]; simp [h0]
    · rw [dz_last_brXd hM, brXd_of_lt_left (show a - 1 < (y.step.1 : ℕ) by omega),
        LinearMap.zero_apply, smul_zero]

/-- **[BDeSL15, Proposition 8 (ii)]**: `∂_{z_nᶜ} g^ν_μ = b g^ν_{(a,b−1)μ̲}` if `b > b_{n−1}`. -/
theorem dzc_last_spB (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b)
    (h : (y.step.2.1 : ℕ) < b) :
    (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (spB 𝔊 I y) = (b : ℂ) • spB 𝔊 I (y.lowerB h) := by
  have hM := hLift_spB_mem_brSub hV y
  rw [spB_eq, spB_eq]
  change _ = (b : ℂ) • brOp 𝔊 r a (b - 1) (y.step.1, ⟨y.step.2.1, by omega⟩, y.step.2.2) _
  unfold brOp
  split_ifs
  · exact dzc_last_brX hM
  · exact dzc_last_brXd hM

/-- **[BDeSL15, Proposition 8 (ii)]**: `∂_{z_nᶜ} g^ν_μ = 0` if `b = b_{n−1}`. -/
theorem dzc_last_spB_eq_zero (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b)
    (h : (y.step.2.1 : ℕ) = b) : (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (spB 𝔊 I y) = 0 := by
  have hM := hLift_spB_mem_brSub hV y
  rw [spB_eq]
  unfold brOp
  split_ifs
  · rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [dzc_last_brX hM]; simp [h0]
    · rw [dzc_last_brX hM, brX_of_lt_right (show b - 1 < (y.step.2.1 : ℕ) by omega),
        LinearMap.zero_apply, smul_zero]
  · rcases Nat.eq_zero_or_pos b with h0 | h0
    · rw [dzc_last_brXd hM]; simp [h0]
    · rw [dzc_last_brXd hM, brXd_of_lt_right (show b - 1 < (y.step.2.1 : ℕ) by omega),
        LinearMap.zero_apply, smul_zero]

/-- **Proposition 8 (iii), one step for `X^{n,r,r−1}`**: `∂_{z_n}^{a−c} ∂_{z_nᶜ}^{b−d}
X^{n,r,r−1}_{a,b,c,d} M = (a!/c!)(b!/d!) 𝔣_n† M`. -/
theorem dz_dzc_iterate_brXd {r a b c d s : ℕ} (hc : c ≤ a) (hd : d ≤ b) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) :
    ((hPolyDW 𝔊).dz (Fin.last (k + 1)))^[a - c] (((hPolyDW 𝔊).dzc (Fin.last (k + 1)))^[b - d]
      (brXd 𝔊 r a b c d M)) =
      (((a.descFactorial (a - c) * b.descFactorial (b - d) : ℕ) : ℂ)) •
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M := by
  rw [dzc_last_iterate_brXd hM, iterate_map_smul, dz_last_iterate_brXd hM, Nat.sub_sub_self hc,
    Nat.sub_sub_self hd, brXd_self, smul_smul]
  push_cast; ring_nf

private theorem hzPolyOp_pow_pderiv {n : ℕ} (v : Fin (n + n)) (j : ℕ) (x : HPoly A n) :
    hzPolyOp A ((pderiv v).toLinearMap ^ j) x = (hzPolyOp A (zVarDer v))^[j] x := by
  rw [hzPolyOp, ← LinearMap.rTensor_pow, pow_apply_eq_iterate]; rfl

private theorem hLift_one_tmul {m : ℕ} (v : A) : hLift A m ((1 : HZPoly m) ⊗ₜ v) = (1 : HZPoly (m + 1)) ⊗ₜ v := by
  rw [hLift_tmul, map_one]

end Appell

/-- **[BDeSL15, Proposition 8 (iii)]**: `∂_μ g^ν_μ = μ! 𝔣†_ν`, `μ! = a! b!`. -/
theorem gtDerivOp_spB {A : Type*} [Ring A] [Algebra ℂ A] : ∀ {k r a b : ℕ}
    {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A} (_ : SpinVacuum 𝔊 I ρ)
    (y : SGTP k r a b), hzPolyOp A (gtDerivOp k id y.rowA y.rowB) (spB 𝔊 I y) =
      ((a.factorial * b.factorial : ℕ) : ℂ) • ((1 : HZPoly (k + 1)) ⊗ₜ spNu 𝔊 I y)
  | 0, r, a, b, 𝔊, I, ρ, hV, ⟨_, h⟩ => by
    have hne : (Fin.castAdd 1 0 : Fin (1 + 1)) ≠ Fin.natAdd 1 0 := by decide
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [spB, spNu, ite_true, gtDerivOp, SGTP.rowA, SGTP.rowB, pow_zero, one_mul,
        hzPolyOp, LinearMap.rTensor_tmul, id, pow_pderiv_apply, pderiv_iterate_X_pow,
        Nat.descFactorial_self, Nat.sub_self, Nat.factorial_zero]
      rw [smul_tmul']
    · simp only [spB, spNu, one_ne_zero, ite_false, gtDerivOp, SGTP.rowA, SGTP.rowB, pow_zero,
        mul_one, hzPolyOp, LinearMap.rTensor_tmul, id, pow_pderiv_apply, pderiv_iterate_X_pow,
        Nat.descFactorial_self, Nat.sub_self, Nat.factorial_zero]
      rw [smul_tmul']
  | k + 1, r, a, b, 𝔊, I, ρ, hV, ⟨x, ⟨p, h⟩⟩ => by
    have hM : hLift A (k + 1) (spB (hckRestrictGens 𝔊) I p) ∈ brSub 𝔊 x.1 x.2.1 (r - x.2.2) :=
      hLift_spB_mem_brSub hV (⟨x, ⟨p, h⟩⟩ : SGTP (k + 1) r a b)
    have hc : (x.1 : ℕ) ≤ a := Nat.lt_succ_iff.1 x.1.2
    have hd : (x.2.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 x.2.1.2
    have hIH := gtDerivOp_spB hV.restrict p
    change hzPolyOp A (gtDerivOp (k + 1) id (Fin.snoc p.rowA a) (Fin.snoc p.rowB b))
      (brOp 𝔊 r a b x (hLift A (k + 1) (spB (hckRestrictGens 𝔊) I p))) = _
    simp only [gtDerivOp, Fin.snoc_last, Fin.snoc_comp_castSucc, Fin.snoc_castSucc,
      SGTP.rowA_last, SGTP.rowB_last, Function.id_comp, hzPolyOp_mul, mul_apply_eq_comp, id]
    rw [hzPolyOp_pow_pderiv, hzPolyOp_pow_pderiv, ← dz_hPolyDW (𝔊 := 𝔊), ← dzc_hPolyDW (𝔊 := 𝔊)]
    have hlow : ∀ y, hzPolyOp A (gtDerivOp k (hckRestrictIdx (k + 1)) p.rowA p.rowB)
        (hLift A (k + 1) y) = hLift A (k + 1) (hzPolyOp A (gtDerivOp k id p.rowA p.rowB) y) :=
      fun y => (hLift_hzPolyOp (fun q => liftZ_gtDerivOp k _ _ q) y).symm
    have e : ((a.factorial * b.factorial : ℕ) : ℂ) =
        ((a.descFactorial (a - x.1) * b.descFactorial (b - x.2.1) : ℕ) : ℂ) *
          (((x.1 : ℕ).factorial * (x.2.1 : ℕ).factorial : ℕ) : ℂ) := by
      have e1 := Nat.factorial_mul_descFactorial (Nat.sub_le a x.1)
      have e2 := Nat.factorial_mul_descFactorial (Nat.sub_le b x.2.1)
      rw [Nat.sub_sub_self hc] at e1
      rw [Nat.sub_sub_self hd] at e2
      rw [← e1, ← e2]
      push_cast; ring
    unfold brOp
    split_ifs with he
    · rw [dz_dzc_iterate_brX hc hd hM, map_smul, hlow, hIH, map_smul, hLift_one_tmul, smul_smul,
        e]
      simp only [spNu, he, ite_true]
    · rw [dz_dzc_iterate_brXd hc hd hM, map_smul, hPolyDW_wittDagger,
        ← mul_apply_eq_comp (hzPolyOp A _), ← coefOp_commute_polyOp, mul_apply_eq_comp, hlow, hIH,
        map_smul, map_smul, hLift_one_tmul, coefOp_tmul, smul_smul, e]
      simp only [spNu, he, ite_false]


end ClassicalAnalysis

namespace ClassicalAnalysis

/-! ## Remark 4 -/

section Remark

variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem spB_zero_zero' : ∀ {k r a b : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    (y : SGTP k r a b), a = 0 → b = 0 → spB 𝔊 I y = (1 : HZPoly (k + 1)) ⊗ₜ spNu 𝔊 I y
  | 0, r, a, b, 𝔊, I, _, ha, hb => by
    subst ha hb
    simp only [spB, spNu, pow_zero]
    split_ifs <;> rfl
  | k + 1, r, a, b, 𝔊, I, ⟨x, ⟨p, h⟩⟩, ha, hb => by
    subst ha hb
    have hc : (x.1 : ℕ) = 0 := by have := x.1.2; omega
    have hd : (x.2.1 : ℕ) = 0 := by have := x.2.1.2; omega
    change brOp 𝔊 r 0 0 x (hLift A (k + 1) (spB (hckRestrictGens 𝔊) I p)) = _
    rw [spB_zero_zero' p hc hd, hLift_one_tmul]
    unfold brOp
    split_ifs with he
    · simp only [spNu, he, ite_true]
      generalize spNu (hckRestrictGens 𝔊) I p = v
      rw [hc, hd, brX_self]
    · simp only [spNu, he, ite_false]
      generalize spNu (hckRestrictGens 𝔊) I p = v
      rw [hc, hd, brXd_self, hPolyDW_wittDagger, coefOp_tmul]

/-- **For `a = b = 0`, `g^ν = 𝔣†_ν`**, a constant. -/
theorem spB_zero_zero {k r : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    (y : SGTP k r 0 0) : spB 𝔊 I y = (1 : HZPoly (k + 1)) ⊗ₜ spNu 𝔊 I y :=
  spB_zero_zero' y rfl rfl

/-- The constant coefficient of an `A`-valued polynomial. -/
def hConst (A : Type*) [Ring A] [Algebra ℂ A] (n : ℕ) : HPoly A n →ₗ[ℂ] A :=
  (TensorProduct.lid ℂ A).toLinearMap ∘ₗ (lcoeff ℂ (0 : Fin (n + n) →₀ ℕ)).rTensor A

theorem hConst_one_tmul {n : ℕ} (v : A) : hConst A n ((1 : HZPoly n) ⊗ₜ v) = v := by
  simp [hConst]

variable {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A}

/-- **[BDeSL15, Remark 4]**, the independence: the `𝔣†_ν`, `r_n = r`, are linearly independent. -/
theorem spNu_linearIndependent (hV : SpinVacuum 𝔊 I ρ) (r : ℕ) :
    LinearIndependent ℂ (fun y : SGTP k r 0 0 => spNu 𝔊 I y) := by
  refine LinearIndependent.of_comp ((TensorProduct.mk ℂ (HZPoly (k + 1)) A) 1) ?_
  have := spB_linearIndependent (k := k) (r := r) (a := 0) (b := 0) hV
  simp only [spB_zero_zero] at this
  exact this

/-- **[BDeSL15, Remark 4]**, the spanning: the `𝔣†_ν`, `r_n = r`, span the spinors of degree `r`
(the range of `ρ` where `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` acts as `r`). -/
theorem span_spNu (hV : SpinVacuum 𝔊 I ρ) (r : ℕ) :
    Submodule.span ℂ (Set.range fun y : SGTP k r 0 0 => spNu 𝔊 I y) =
      LinearMap.range ρ ⊓ Module.End.eigenspace (LinearMap.mulLeft ℂ 𝔊.spinElt) r := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨y, rfl⟩
    obtain ⟨hmem, hfix⟩ := spB_mem hV y
    rw [spB_zero_zero] at hmem hfix
    have hβ := (mem_hMonSpin_iff_r'.1 hmem).2.1
    rw [spinEuler_tmul, ← tmul_smul] at hβ
    rw [LinearMap.lTensor_tmul] at hfix
    refine ⟨⟨_, by simpa [hConst_one_tmul] using congrArg (hConst A (k + 1)) hfix⟩, ?_⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply]
    simpa [hConst_one_tmul] using congrArg (hConst A (k + 1)) hβ
  · rintro x ⟨⟨z, rfl⟩, hx⟩
    rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply] at hx
    have hG : (1 : HZPoly (k + 1)) ⊗ₜ ρ z ∈ hMonSpin 𝔊 (0 : ℕ) (0 : ℕ) (((k + 1 : ℕ) : ℤ) - r) := by
      refine mem_hMonSpin_iff_r'.2 ⟨?_, by rw [spinEuler_tmul, hx, tmul_smul], ?_, ?_⟩
      · rw [show (1 : HZPoly (k + 1)) = monomial 0 1 from rfl]
        exact monomial_tmul_mem_hPolyHom (by simp [degZ]) (by simp [degZc]) 1 _
      · simp [hDirac_tmul]
      · simp [hDiracDagger_tmul]
    have hspan := spB_span hV hG (by rw [LinearMap.lTensor_tmul, hV.ρ_idem])
    have := Submodule.mem_map_of_mem (f := hConst A (k + 1)) hspan
    rw [Submodule.map_span, ← Set.range_comp, hConst_one_tmul] at this
    simpa [Function.comp_def, spB_zero_zero, hConst_one_tmul] using this

end Remark

end ClassicalAnalysis

namespace ClassicalAnalysis

/-! ## The coefficients of Theorem 2 as printed fail for `n = 3` -/

section Printed

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- The spinor chain `ν` of a pattern `(ν, μ)`. -/
def SGTP.nu : ∀ {k r a b : ℕ}, SGTP k r a b → SGTP k r 0 0
  | 0, _, _, _, ⟨u, h⟩ => ⟨u, h.imp (fun h => ⟨h.1, rfl⟩) (fun h => ⟨h.1, rfl⟩)⟩
  | _ + 1, _, _, _, ⟨x, ⟨p, h⟩⟩ => ⟨(0, 0, x.2.2), ⟨SGTP.nu p, ⟨h.1, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- An `S^r`-valued polynomial is `∑_ν G_ν 𝔣†_ν` [BDeSL15, Remark 4]. -/
theorem exists_eq_sum_spNu {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {r : ℕ} {G : HPoly A (k + 1)}
    (hρ : ρ.lTensor _ G = G) (hβ : (hPolyDW 𝔊).spinEuler G = (r : ℂ) • G) :
    ∃ Gν : SGTP k r 0 0 → HZPoly (k + 1), G = ∑ ν, Gν ν ⊗ₜ spNu 𝔊 I ν := by
  classical
  set f : A →ₗ[ℂ] A × A := (ρ - LinearMap.id).prod (LinearMap.mulLeft ℂ 𝔊.spinElt - (r : ℂ) • LinearMap.id)
  have hex := Module.Flat.lTensor_exact (HZPoly (k + 1)) (LinearMap.exact_subtype_ker_map f)
  obtain ⟨y, rfl⟩ : G ∈ Set.range ((LinearMap.ker f).subtype.lTensor (HZPoly (k + 1))) := by
    refine (hex G).1 ?_
    apply (TensorProduct.prodRight ℂ ℂ (HZPoly (k + 1)) A A).injective
    rw [map_zero]
    have e : ∀ z : HPoly A (k + 1), TensorProduct.prodRight ℂ ℂ (HZPoly (k + 1)) A A (f.lTensor _ z) =
        (ρ.lTensor _ z - z, (hPolyDW 𝔊).spinEuler z - (r : ℂ) • z) := by
      intro z
      induction z using TensorProduct.inductionOn with
      | tmul p a => simp [f, spinEuler_tmul, tmul_sub, tmul_smul]
      | add u v hu hv =>
        rw [map_add, map_add, hu, hv, map_add, map_add, Prod.mk_add_mk, smul_add]
        congr 1 <;> abel
    rw [e, hρ, hβ, sub_self, sub_self, Prod.mk_zero_zero]
  clear hρ hβ
  induction y using TensorProduct.inductionOn with
  | tmul p v =>
    obtain ⟨v, hv⟩ := v
    have h0 := LinearMap.mem_ker.1 hv
    have h1 : ρ v = v := sub_eq_zero.1 (congrArg Prod.fst h0)
    have h2 : 𝔊.spinElt * v = (r : ℂ) • v := sub_eq_zero.1 (congrArg Prod.snd h0)
    have hmem : v ∈ Submodule.span ℂ (Set.range fun y : SGTP k r 0 0 => spNu 𝔊 I y) := by
      rw [span_spNu hV r]
      exact ⟨⟨v, h1⟩, by rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, LinearMap.mulLeft_apply, h2]⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hmem
    refine ⟨fun ν => c ν • p, ?_⟩
    change p ⊗ₜ v = _
    rw [← hc, tmul_sum]
    exact Finset.sum_congr rfl fun ν _ => by rw [tmul_smul, smul_tmul']
  | add u w hu hw =>
    obtain ⟨P, hP⟩ := hu
    obtain ⟨Q, hQ⟩ := hw
    exact ⟨P + Q, by rw [map_add, hP, hQ, ← Finset.sum_add_distrib]; simp [add_tmul]⟩

/-- The pattern `ν = (1, 0, 0)`, `μ = (1,1)(0,0)(0,0)` on `ℂ³`. -/
def spWit₀ : SGTP 2 1 1 1 :=
  ⟨((0 : Fin 2), (0 : Fin 2), (1 : Fin 2)), ⟨(⟨((0 : Fin 1), (0 : Fin 1), (0 : Fin 2)),
    ⟨⟨(), Or.inl ⟨rfl, rfl⟩⟩, by decide⟩⟩ : SGTP 1 0 0 0), by decide⟩⟩

/-- The pattern `ν = (1, 1, 0)`, `μ = (1,1)(0,1)(0,0)` on `ℂ³`. -/
def spWit₁ : SGTP 2 1 1 1 :=
  ⟨((0 : Fin 2), (1 : Fin 2), (0 : Fin 2)), ⟨(⟨((0 : Fin 1), (0 : Fin 2), (1 : Fin 2)),
    ⟨⟨(), Or.inl ⟨rfl, rfl⟩⟩, by decide⟩⟩ : SGTP 1 1 0 1), by decide⟩⟩

private theorem spWit₁_ne : spWit₁ ≠ spWit₀ := fun h => by
  have := congrArg SGTP.step h
  simp [spWit₀, spWit₁, SGTP.step] at this

/-- `∂_μ` of `μ = (1,1)(0,1)(0,0)` is `∂_{z₂ᶜ}∂_{z₃}`. -/
theorem gtDeriv_spWit₁ (p : HZPoly 3) :
    gtDeriv 2 spWit₁.rowA spWit₁.rowB p = pderiv (Fin.natAdd 3 1) (pderiv (zLastVar 2) p) := by
  simp [gtDeriv, gtDerivAt, spWit₁, SGTP.rowA, SGTP.rowB, hckRestrictIdx, Fin.snoc]
  rfl

variable {𝔊 : CliffordGens A (2 + 1 + (2 + 1))} {I : A} {ρ : A →ₗ[ℂ] A}

private theorem spNu_spWit₁ : spNu 𝔊 I spWit₁.nu = 𝔊.wittDagger 1 * I := by
  simp only [spWit₁, SGTP.nu, spNu, Fin.isValue, Fin.val_zero, Fin.val_one, ite_true,
    one_ne_zero, ite_false, hckRestrictGens_wittDagger]
  rfl

theorem spB_spWit₀ : spB 𝔊 I spWit₀ = brXd 𝔊 1 1 1 0 0 ((1 : HZPoly (2 + 1)) ⊗ₜ I) := by
  rw [spB_eq, spB_zero_zero' spWit₀.tail rfl rfl, hLift_one_tmul,
    show spNu (hckRestrictGens 𝔊) I spWit₀.tail = I from rfl]
  rfl

/-- `p ⊗ v ↦ (∂_{z₂ᶜ}∂_{z₃} p)(0) v`. -/
def phiWit (A : Type*) [Ring A] [Algebra ℂ A] : HPoly A (2 + 1) →ₗ[ℂ] A :=
  hConst A (2 + 1) ∘ₗ
    hzPolyOp A (pderiv (Fin.natAdd 3 1)).toLinearMap ∘ₗ hzPolyOp A (pderiv (zLastVar 2)).toLinearMap

private theorem phiWit_tmul (p : HZPoly (2 + 1)) (v : A) :
    phiWit A (p ⊗ₜ v) = constantCoeff (pderiv (Fin.natAdd 3 1) (pderiv (zLastVar 2) p)) • v := by
  simp [phiWit, hConst, hzPolyOp, constantCoeff_eq]

/-- **`∂_{z₂ᶜ}∂_{z₃} g^{(1,0,0)}_{(1,1)(0,0)(0,0)}` at `0` is `−½ 𝔣₂† I`**. -/
theorem hConst_pderiv_spB_spWit₀ (hV : SpinVacuum 𝔊 I ρ) :
    phiWit A (spB 𝔊 I spWit₀) = (-1 / 2 : ℂ) • (𝔊.wittDagger 1 * I) := by
  simp only [phiWit, LinearMap.comp_apply]
  have hM : (1 : HZPoly (2 + 1)) ⊗ₜ I ∈ brSub 𝔊 0 0 0 := by
    have := hLift_spB_mem_brSub hV spWit₀
    rw [spB_zero_zero' spWit₀.tail rfl rfl, hLift_one_tmul] at this
    exact this
  have e1 : hzPolyOp A (pderiv (zLastVar 2)).toLinearMap (spB 𝔊 I spWit₀) =
      brXd 𝔊 1 0 1 0 0 ((1 : HZPoly (2 + 1)) ⊗ₜ I) := by
    rw [spB_spWit₀, ← zVarDer, ← dz_hPolyDW (𝔊 := 𝔊), dz_last_brXd hM, Nat.cast_one, one_smul]
  rw [e1, brXd_apply, embFactor_of_lt_left (show 0 < 0 + 1 by omega), hzMulOp_zero,
    embFactor_self, hzMulOp_one, embFactor_zero_zero 1 0 (Nat.zero_le 1)]
  simp [hConst, hzPolyOp, hzMulOp_tmul, DiracWeylSystem.hzDagger, mul_apply_eq_comp,
    restrictLast_zcCoord_hPolyDW, restrictLast_wittDagger_hPolyDW, coefOp_tmul, hPolyDW_wittDagger,
    Fin.sum_univ_two, pderiv_X, zlcVar]
  rw [neg_div, one_div, neg_smul]

/-- **The printed coefficients of Theorem 2 fail for `n = 3`**: `t^{r,ν̲}_μ[G] = ∂_μ G_{r,ν̲}(0)/μ!`
does not expand `G = g^{(1,0,0)}_{(1,1)(0,0)(0,0)} ∈ M^{3,1}_{1,1}` in the basis `g^ν_μ`: for
`ν = (1,1,0)`, `μ = (1,1)(0,1)(0,0)` it gives `∂_{z₃}∂_{z₂ᶜ} G_{(1,1,0)} = −½`, while the expansion
of `G` is `G` itself. -/
theorem taylor_coeff_spinor_ne_printed (hV : SpinVacuum 𝔊 I ρ) :
    ¬ ∀ G ∈ hMonSpin 𝔊 (1 : ℕ) (1 : ℕ) (((2 + 1 : ℕ) : ℤ) - (1 : ℕ)), ρ.lTensor _ G = G →
      ∀ Gν : SGTP 2 1 0 0 → HZPoly (2 + 1), G = ∑ ν, Gν ν ⊗ₜ spNu 𝔊 I ν →
        G = ∑ y : SGTP 2 1 1 1, (eval 0 (gtDeriv 2 y.rowA y.rowB (Gν y.nu)) /
          ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ)) • spB 𝔊 I y := by
  classical
  intro H
  obtain ⟨hmem, hfix⟩ := spB_mem hV spWit₀
  obtain ⟨Gν, hdec⟩ := exists_eq_sum_spNu hV hfix (mem_hMonSpin_iff_r'.1 hmem).2.1
  have hT := H _ hmem hfix Gν hdec
  -- the expansion of `G` in the basis is `G` itself
  have h1 := ((Fintype.linearIndependent_iffₛ.1 (spB_linearIndependent hV))
    (fun y => eval 0 (gtDeriv 2 y.rowA y.rowB (Gν y.nu)) /
      ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ)) (fun y => if y = spWit₀ then 1 else 0)
    (by rw [← hT]; simp [ite_smul])) spWit₁
  -- the printed coefficient of `g^{(1,1,0)}_{(1,1)(0,1)(0,0)}` is `−½`
  have e := congrArg (phiWit A) hdec
  rw [hConst_pderiv_spB_spWit₀ hV, map_sum] at e
  simp only [phiWit_tmul] at e
  have h2 := ((Fintype.linearIndependent_iffₛ.1 (spNu_linearIndependent hV 1))
    (fun ν => constantCoeff (pderiv (Fin.natAdd 3 1) (pderiv (zLastVar 2) (Gν ν))))
    (fun ν => if ν = spWit₁.nu then (-1 / 2 : ℂ) else 0)
    (by rw [← e]; simp [ite_smul, spNu_spWit₁])) spWit₁.nu
  simp only [gtDeriv_spWit₁, eval_zero, Nat.factorial_one, mul_one, Nat.cast_one, div_one] at h1
  rw [h1, ite_eq_right spWit₁_ne] at h2
  norm_num at h2

end Printed

end ClassicalAnalysis
