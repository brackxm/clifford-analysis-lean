/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.QuaternionicOspRelations
public import ClassicalAnalysis.DiracWeyl.SymplecticHowe

/-!
# The Fischer decomposition of `osp(4|2)`-monogenics

[BDeSELS16, §§6–7]. For an `𝔰𝔩(2)`-string with an adjoint pair (`SlTwoAdjointString` of
`SymplecticFischer.lean`):

* the strings stop, `X^j (V a b ∩ ker Y) = 0` for `a < b + j` (`X_pow_low_eq_zero`), `X^t` is
  injective on `V a b ∩ ker Y` for `b + t ≤ a` (`eq_zero_of_X_pow_low`), the strings of different
  lengths are independent (`iSupIndep_X_pow_low`), `V a a ∩ ker Y = V a a ∩ ker X`
  (`low_self_eq_high_self`);
* the decomposition `V a b = ⨁_{t ≤ a, a ≤ b + t} X^{b−a+t}(V (b + t) (a − t) ∩ ker Y)` with the
  printed indices of [BDeSELS16, Propositions 7–8] (`iSup_low_shift`, `iSupIndep_low_shift`), and
  `X^t (V (b + c) b ∩ ker Y) = Y^{c−t}(V b (b + c) ∩ ker X)`, Lemma 8 (`X_pow_low_eq_Y_pow_high'`);
* read in `H_{a,b}(ℝ^{4p}; ℂ)`: **Lemma 7, Lemma 8, Proposition 7** (`sympHarmS_string_decomp`,
  `sympEDagger_pow_sympHarmS_eq_sympE_pow`, `sympHarm_eq_iSup_shift`).

The projections on the kernel of a lowering operator of an `𝔰𝔩(2)`-triple, of first and second
order (`lowering_proj_one`, `lowering_proj_two`), read in a Dirac–Weyl system: **the projections
`π_{ker P}`, `π_{ker 𝓔}`, `π_{ker Δ}` of pp. 19–20** (`sympP_proj_one`, `sympP_proj_two`,
`sympE_proj_one`, `sympE_proj_two`, `laplacian_proj_two`).

The tensor product of two internal direct sums (`iSup_tensorSub_and_iSupIndep`), for the
decomposition of `P(ℝ^{4p}; 𝕊)` on p. 18.

In the polynomial model `HPoly A (p + p)` (`A` finite-dimensional, `𝔊` anticommuting square roots
of `−1` in `A`): the quaternionic monogenics (`quatMonPoly`), those of bidegree `(a, b)` with values
in a subspace `K` (`quatMonIn`), the cells `ker P ∩ 𝕊^r`, `ker Q ∩ 𝕊^r`, `Qᵏ(ker P ∩ 𝕊^r)` as
values (`cellPoly`, `cellPolyTop`, `cellPolyShift`); `𝓔`, `𝓔†`, `P`, `Q` keep the quaternionic
monogenics (Proposition 6), so `(E_{z̄} − E_z, 𝓔†, 𝓔)` with the Fischer form is a string on them
(`ospString`); **Definition 3** (`ospCellS`, `ospCellSDagger`, `ospCellT`, `ospCellTDagger`),
**Remark 5** (`remark_5`), **Proposition 8** (`quatMonIn_cellPoly_eq_iSup`) and **Corollary 1**
(`quatMonIn_cellPolyShift_eq_iSup`, through `Q^{r+2k,r}_{a,b} ∩ ker 𝓔 = Qᵏ S^r_{a,b}`,
`cellShiftString_low`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## The strings of an `𝔰𝔩(2)`-module with an adjoint pair -/

namespace SlTwoAdjointString

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (S : SlTwoAdjointString M)

/-- **The strings stop**: `X^j h = 0` for `h ∈ V a b ∩ ker Y` and `a < b + j`. -/
theorem X_pow_low_eq_zero {a b : ℤ} {h : M} (hh : h ∈ S.low a b) {j : ℕ} (hj : a < b + j) :
    (S.X ^ j) h = 0 := by
  rcases lt_or_ge a b with hab | hab
  · rw [S.Y_eq_zero_imp hab hh.1 hh.2, map_zero]
  obtain ⟨c, hc⟩ : ∃ c : ℕ, a = b + c := ⟨(a - b).toNat, by omega⟩
  have h1 : (S.X ^ (c + 1)) h = 0 := by
    have hm := S.X_pow_mem hh.1 (c + 1)
    refine S.Y_eq_zero_imp (by push_cast; omega) hm ?_
    rw [S.Y_X_pow_succ_apply hh.1, LinearMap.mem_ker.1 hh.2, map_zero, zero_add, hc]
    have e : ((b + c : ℤ) : ℂ) - b - c = 0 := by push_cast; ring
    rw [e, mul_zero, zero_smul]
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show c + 1 ≤ j by omega)
  rw [hm, add_comm, pow_add, mul_apply_eq_comp, h1, map_zero]

/-- The pieces `X^j (V (a + j) (b − j) ∩ ker Y)` with `a + j < b` vanish. -/
theorem piece_eq_bot {a : ℤ} {b : ℕ} {j : Fin (b + 1)} (h : a + (j : ℕ) < b) :
    S.piece a b j = ⊥ := by
  rw [eq_bot_iff]
  rintro _ ⟨g, hg, rfl⟩
  exact (Submodule.mem_bot ℂ).2 (S.X_pow_low_eq_zero hg (by omega))

private theorem piece_shift (a b : ℕ) (t : Fin (a + 1)) (ht : a ≤ b + (t : ℕ)) (j : Fin (b + 1))
    (hj : (j : ℕ) = b + t - a) :
    S.piece a b j = (S.low ((b + t : ℕ) : ℤ) ((a - t : ℕ) : ℤ)).map (S.X ^ (b + t - a)) := by
  rw [piece, hj, S.low_congr (a' := ((b + t : ℕ) : ℤ)) (b' := ((a - t : ℕ) : ℤ))
    (by push_cast; omega)
    (by omega)]

/-- **The decomposition with the printed indices** [BDeSELS16, Propositions 7–8]:
`V a b = ∑_{t ≤ a, a ≤ b + t} X^{b−a+t} (V (b + t) (a − t) ∩ ker Y)`, the terms with a negative
power
omitted. -/
theorem iSup_low_shift (a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)),
      (S.low ((b + t : ℕ) : ℤ) ((a - t : ℕ) : ℤ)).map (S.X ^ (b + t - a)) = S.V a b := by
  refine le_antisymm (iSup₂_le fun t ht => ?_) ?_
  · rw [← S.piece_shift a b t ht ⟨b + t - a, by omega⟩ rfl]
    exact S.piece_le _ _ _
  · rw [← S.iSup_piece b a]
    refine iSup_le fun j => ?_
    rcases lt_or_ge ((a : ℤ) + (j : ℕ)) b with h | h
    · rw [S.piece_eq_bot h]; exact bot_le
    · have ht : a + (j : ℕ) - b < a + 1 := by omega
      refine le_iSup₂_of_le (⟨a + (j : ℕ) - b, ht⟩ : Fin (a + 1)) (by dsimp; omega) ?_
      rw [← S.piece_shift a b _ (by dsimp; omega) j (by dsimp; omega)]

/-- **The decomposition with the printed indices is direct.** -/
theorem iSupIndep_low_shift (a b : ℕ) :
    iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
      (S.low ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map (S.X ^ (b + t.1 - a)) := by
  have hf : Function.Injective fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
      (⟨b + t.1 - a, by omega⟩ : Fin (b + 1)) := fun t t' e => by
    have := congrArg Fin.val e
    dsimp at this
    exact Subtype.ext (Fin.ext (by omega))
  have := (S.iSupIndep_piece a b).comp hf
  convert this using 1
  funext t
  exact (S.piece_shift a b t.1 t.2 _ rfl).symm

/-- **[BDeSELS16, Lemma 8] in a string**:
`X^t (V (b + c) b ∩ ker Y) = Y^{c−t} (V b (b + c) ∩ ker X)`
for `t ≤ c`. -/
theorem X_pow_low_eq_Y_pow_high' (b : ℤ) {c t : ℕ} (ht : t ≤ c) :
    (S.low (b + c) b).map (S.X ^ t) = (S.high b (b + c)).map (S.Y ^ (c - t)) := by
  have key : ∀ h ∈ S.low (b + c) b, (S.Y ^ (c - t)) ((S.X ^ c) h) =
      (∏ i ∈ range (c - t), (((t + i : ℕ) : ℂ) + 1) * ((c : ℂ) - (t + i : ℕ))) • (S.X ^ t) h := by
    intro h hh
    have e := S.triple.Y_pow_X_pow_add (S.H_eig hh.1) hh.2 (c - t) t
    rw [show t + (c - t) = c by omega] at e
    rw [e]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    push_cast
    ring
  have hne : (∏ i ∈ range (c - t), (((t + i : ℕ) : ℂ) + 1) * ((c : ℂ) - (t + i : ℕ))) ≠ 0 :=
    prod_ne_zero_iff.2 fun i hi => mul_ne_zero (Nat.cast_add_one_ne_zero _) (by
      have : t + i < c := by have := mem_range.1 hi; omega
      rw [sub_ne_zero]
      exact_mod_cast this.ne')
  refine le_antisymm ?_ ?_
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨_, Submodule.smul_mem _ (∏ i ∈ range (c - t),
      (((t + i : ℕ) : ℂ) + 1) * ((c : ℂ) - (t + i : ℕ)))⁻¹ (S.mapsTo_X_pow_low b c hh), ?_⟩
    rw [map_smul, key h hh, smul_smul, inv_mul_cancel₀ hne, one_smul]
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨h, hh, rfl⟩ := (S.bijOn_X_pow_low b c).surjOn hg
    exact ⟨_, Submodule.smul_mem _ _ hh, by rw [key h hh, map_smul]⟩

end SlTwoAdjointString

/-! ## Projections on the kernel of a lowering operator -/

section Projection

variable {R V : Type*} [Ring R] [Algebra ℂ R] [AddCommGroup V] [Module ℂ V] [Module R V]
  [IsScalarTower ℂ R V] {H X Y : R}

private theorem H_Y_smul (hhy : H * Y - Y * H = (-2 : ℂ) • Y) {v : V} {c : ℂ}
    (hv : H • v = c • v) : H • Y • v = (c - 2) • Y • v := by
  have e : H * Y = Y * H + (-2 : ℂ) • Y := by rw [← hhy]; abel
  rw [← mul_smul, e, add_smul, mul_smul, hv, smul_comm, smul_assoc, ← add_smul]
  congr 1

omit [Algebra ℂ R] [Module ℂ V] [IsScalarTower ℂ R V] in
private theorem Y_X_smul (hxy : X * Y - Y * X = H) (w : V) : Y • X • w = X • Y • w - H • w := by
  have e : Y * X = X * Y - H := by rw [← hxy]; abel
  rw [← mul_smul, e, sub_smul, mul_smul]

/-- **The projection on `ker Y` along `X`, first order** [BDeSELS16, pp. 19–20]: for an
`𝔰𝔩(2)`-triple (`[X, Y] = H`, `[H, Y] = −2Y`) and `Hv = cv`, `Y²v = 0`, `c ≠ 2`:
`Y (v + (c − 2)⁻¹ XYv) = 0`. -/
theorem lowering_proj_one (hxy : X * Y - Y * X = H) (hhy : H * Y - Y * H = (-2 : ℂ) • Y) {v : V}
    {c : ℂ} (hv : H • v = c • v) (hY : Y • Y • v = 0) (hc : c ≠ 2) :
    Y • (v + (c - 2)⁻¹ • X • Y • v) = 0 := by
  have hc' : c - 2 ≠ 0 := sub_ne_zero.2 hc
  rw [smul_add, smul_comm Y ((c - 2)⁻¹ : ℂ), Y_X_smul hxy, hY, smul_zero, zero_sub,
    H_Y_smul hhy hv, smul_neg,
    smul_smul, inv_mul_cancel₀ hc', one_smul, add_neg_cancel]

/-- **The projection on `ker Y` along `X`, second order** [BDeSELS16, p. 20]: for an
`𝔰𝔩(2)`-triple and `Hv = cv`, `Y³v = 0`, `c ≠ 2, 3`:
`Y (v + (c − 2)⁻¹ XYv + (2(c − 2)(c − 3))⁻¹ X²Y²v) = 0`. -/
theorem lowering_proj_two (hxy : X * Y - Y * X = H) (hhx : H * X - X * H = (2 : ℂ) • X)
    (hhy : H * Y - Y * H = (-2 : ℂ) • Y) {v : V} {c : ℂ} (hv : H • v = c • v)
    (hY : Y • Y • Y • v = 0) (hc2 : c ≠ 2) (hc3 : c ≠ 3) :
    Y • (v + (c - 2)⁻¹ • X • Y • v + (2 * (c - 2) * (c - 3))⁻¹ • X • X • Y • Y • v) = 0 := by
  have hc2' : c - 2 ≠ 0 := sub_ne_zero.2 hc2
  have hc3' : c - 3 ≠ 0 := sub_ne_zero.2 hc3
  have hw := H_Y_smul hhy hv
  have hu := H_Y_smul hhy hw
  have hHX : ∀ x : V, H • X • x = X • H • x + (2 : ℂ) • X • x := fun x => by
    have e : H * X = X * H + (2 : ℂ) • X := by rw [← hhx]; abel
    rw [← mul_smul, e, add_smul, mul_smul, smul_assoc]
  have hYXu : Y • X • Y • Y • v = -((c - 2 - 2) • Y • Y • v) := by
    rw [Y_X_smul hxy, hY, smul_zero, zero_sub, hu]
  have hYXXu : Y • X • X • Y • Y • v = (-(2 * c - 6)) • X • Y • Y • v := by
    rw [Y_X_smul hxy, hYXu, hHX, hu, smul_neg, smul_comm X ((c - 2 - 2 : ℂ))]
    set u := X • Y • Y • v
    rw [← neg_smul, ← add_smul, ← sub_smul]
    congr 1; ring
  rw [smul_add, smul_add, smul_comm Y ((c - 2)⁻¹ : ℂ),
    smul_comm Y ((2 * (c - 2) * (c - 3))⁻¹ : ℂ), Y_X_smul hxy (Y • v), hYXXu, hw]
  have e1 : (c - 2)⁻¹ * (c - 2) = 1 := inv_mul_cancel₀ hc2'
  have e2 : (2 * (c - 2) * (c - 3))⁻¹ * (2 * c - 6) = (c - 2)⁻¹ := by
    field_simp; ring
  set u := X • Y • Y • v
  set w := Y • v
  calc _ = (1 - (c - 2)⁻¹ * (c - 2)) • w +
        ((c - 2)⁻¹ - (2 * (c - 2) * (c - 3))⁻¹ * (2 * c - 6)) • u := by
        rw [smul_sub, smul_smul, smul_smul, mul_neg, neg_smul, sub_smul, sub_smul, one_smul]
        abel
    _ = 0 := by rw [e1, e2, sub_self, sub_self, zero_smul, zero_smul, add_zero]

end Projection

/-! ## The projections of [BDeSELS16, pp. 19–20] in a Dirac–Weyl system -/

section SystemProjection

variable {R : Type*} [Ring R] [Algebra ℂ R] {p : ℕ} (S : DiracWeylSystem R (p + p + (p + p)))
  {V : Type*} [AddCommGroup V] [Module ℂ V] [Module R V] [IsScalarTower ℂ R V]

private theorem spin_triple :
    S.wittPair.sympQ * S.wittPair.sympP - S.wittPair.sympP * S.wittPair.sympQ =
        S.spinEuler - (p : ℂ) • (1 : R) ∧
      (S.spinEuler - (p : ℂ) • (1 : R)) * S.wittPair.sympQ -
          S.wittPair.sympQ * (S.spinEuler - (p : ℂ) • (1 : R)) = (2 : ℂ) • S.wittPair.sympQ ∧
      (S.spinEuler - (p : ℂ) • (1 : R)) * S.wittPair.sympP -
          S.wittPair.sympP * (S.spinEuler - (p : ℂ) • (1 : R)) = (-2 : ℂ) • S.wittPair.sympP := by
  have e : S.wittPair.spinEuler = S.spinEuler := rfl
  have h1 := S.wittPair.sympP_comm_sympQ
  have h2 := S.wittPair.sympQ_comm_spinEuler
  have h3 := S.wittPair.sympP_comm_spinEuler
  rw [e] at h1 h2 h3
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_sub, h1]; abel
  · rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      show (2 : ℂ) • S.wittPair.sympQ = -((-2 : ℂ) • S.wittPair.sympQ) by rw [neg_smul, neg_neg],
      ← h2]
    abel
  · rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      show (-2 : ℂ) • S.wittPair.sympP = -((2 : ℂ) • S.wittPair.sympP) by rw [neg_smul], ← h3]
    abel

private theorem spin_eig {T : V} {r : ℕ} (hT : S.spinEuler • T = (r : ℂ) • T) :
    (S.spinEuler - (p : ℂ) • (1 : R)) • T = ((r : ℂ) - p) • T := by
  rw [sub_smul, hT, smul_assoc, one_smul, sub_smul]

/-- **[BDeSELS16, p. 19]: the projection on `ker P`**: for `βT = rT` and `P²T = 0`,
`π_{ker P}[T] = (1 − QP/(p − r + 2)) T` lies in `ker P`. -/
theorem sympP_proj_one {T : V} {r : ℕ} (hT : S.spinEuler • T = (r : ℂ) • T)
    (hP : S.wittPair.sympP • S.wittPair.sympP • T = 0) (hr : (p : ℂ) - r + 2 ≠ 0) :
    S.wittPair.sympP • (T - (1 / ((p : ℂ) - r + 2)) •
      (S.wittPair.sympQ * S.wittPair.sympP) • T) = 0 := by
  have h := lowering_proj_one (spin_triple S).1 (spin_triple S).2.2 (spin_eig S hT) hP
    (fun h => hr (by linear_combination -h))
  convert h using 2
  rw [mul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  rw [show (r : ℂ) - p - 2 = -((p : ℂ) - r + 2) by ring, inv_neg, one_div]

/-- **[BDeSELS16, p. 20]: the projection on `ker P`, second order**: for `βT = rT` and `P³T = 0`,
`π_{ker P}[T] = T − QPT/(p − r + 2) + Q²P²T/(2(p − r + 3)(p − r + 2))` lies in `ker P`. -/
theorem sympP_proj_two {T : V} {r : ℕ} (hT : S.spinEuler • T = (r : ℂ) • T)
    (hP : S.wittPair.sympP • S.wittPair.sympP • S.wittPair.sympP • T = 0)
    (hr2 : (p : ℂ) - r + 2 ≠ 0) (hr3 : (p : ℂ) - r + 3 ≠ 0) :
    S.wittPair.sympP • (T - (1 / ((p : ℂ) - r + 2)) • (S.wittPair.sympQ * S.wittPair.sympP) • T +
      (1 / (2 * ((p : ℂ) - r + 3) * ((p : ℂ) - r + 2))) •
        (S.wittPair.sympQ * S.wittPair.sympQ * S.wittPair.sympP * S.wittPair.sympP) • T) = 0 := by
  have h := lowering_proj_two (spin_triple S).1 (spin_triple S).2.1 (spin_triple S).2.2
    (spin_eig S hT) hP (fun h => hr2 (by linear_combination -h))
    (fun h => hr3 (by linear_combination -h))
  convert h using 2
  simp only [mul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  · rw [show (r : ℂ) - p - 2 = -((p : ℂ) - r + 2) by ring, inv_neg, one_div]
  · rw [one_div]; congr 1; ring

private theorem euler_triple [Algebra ℝ R] :
    S.sympEDagger * S.sympE - S.sympE * S.sympEDagger = S.hEulerDagger - S.hEuler ∧
      (S.hEulerDagger - S.hEuler) * S.sympEDagger - S.sympEDagger * (S.hEulerDagger - S.hEuler) =
        (2 : ℂ) • S.sympEDagger ∧
      (S.hEulerDagger - S.hEuler) * S.sympE - S.sympE * (S.hEulerDagger - S.hEuler) =
        (-2 : ℂ) • S.sympE := by
  have h1 := S.sympE_comm_sympEDagger
  have h2 := S.ospH2_comm_sympEDagger
  have h3 := S.ospH2_comm_sympE
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_sub, h1, neg_sub]
  · rw [← neg_sub S.hEuler, show ∀ X Y : R, -X * Y - Y * -X = -(X * Y - Y * X) by
      intro X Y; noncomm_ring, h2, neg_smul, neg_neg]
  · rw [← neg_sub S.hEuler, show ∀ X Y : R, -X * Y - Y * -X = -(X * Y - Y * X) by
      intro X Y; noncomm_ring, h3, neg_smul]

omit [IsScalarTower ℂ R V] in
private theorem euler_eig {T : V} {a b : ℕ} (ha : S.hEuler • T = (a : ℂ) • T)
    (hb : S.hEulerDagger • T = (b : ℂ) • T) :
    (S.hEulerDagger - S.hEuler) • T = ((b : ℂ) - a) • T := by
  rw [sub_smul, ha, hb, sub_smul]

/-- **[BDeSELS16, p. 19]: the projection on `ker 𝓔`**: for `T` of bidegree `(a, b)` with
`𝓔²T = 0`, `π_{ker 𝓔}[T] = (1 − 𝓔†𝓔/(a − b + 2)) T` lies in `ker 𝓔`. -/
theorem sympE_proj_one [Algebra ℝ R] {T : V} {a b : ℕ} (ha : S.hEuler • T = (a : ℂ) • T)
    (hb : S.hEulerDagger • T = (b : ℂ) • T) (hE : S.sympE • S.sympE • T = 0)
    (hab : (a : ℂ) - b + 2 ≠ 0) :
    S.sympE • (T - (1 / ((a : ℂ) - b + 2)) • (S.sympEDagger * S.sympE) • T) = 0 := by
  have h := lowering_proj_one (euler_triple S).1 (euler_triple S).2.2 (euler_eig S ha hb) hE
    (fun h => hab (by linear_combination -h))
  convert h using 2
  rw [mul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1
  rw [show (b : ℂ) - a - 2 = -((a : ℂ) - b + 2) by ring, inv_neg, one_div]

/-- **[BDeSELS16, p. 20]: the projection on `ker 𝓔`, second order**: for `T` of bidegree `(a, b)`
with `𝓔³T = 0`,
`π_{ker 𝓔}[T] = T − 𝓔†𝓔T/(a − b + 2) + 𝓔†²𝓔²T/(2(a − b + 3)(a − b + 2))` lies in `ker 𝓔`. -/
theorem sympE_proj_two [Algebra ℝ R] {T : V} {a b : ℕ} (ha : S.hEuler • T = (a : ℂ) • T)
    (hb : S.hEulerDagger • T = (b : ℂ) • T) (hE : S.sympE • S.sympE • S.sympE • T = 0)
    (h2 : (a : ℂ) - b + 2 ≠ 0) (h3 : (a : ℂ) - b + 3 ≠ 0) :
    S.sympE • (T - (1 / ((a : ℂ) - b + 2)) • (S.sympEDagger * S.sympE) • T +
      (1 / (2 * ((a : ℂ) - b + 3) * ((a : ℂ) - b + 2))) •
        (S.sympEDagger * S.sympEDagger * S.sympE * S.sympE) • T) = 0 := by
  have h := lowering_proj_two (euler_triple S).1 (euler_triple S).2.1 (euler_triple S).2.2
    (euler_eig S ha hb) hE (fun h => h2 (by linear_combination -h))
    (fun h => h3 (by linear_combination -h))
  convert h using 2
  simp only [mul_smul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  · rw [show (b : ℂ) - a - 2 = -((a : ℂ) - b + 2) by ring, inv_neg, one_div]
  · rw [one_div]; congr 1; ring

/-- **[BDeSELS16, p. 20]: the projection on `ker Δ`**: for `T` of bidegree `(a, b)` with `Δ³T = 0`,
`π_{ker Δ}[T] = T − r²ΔT/(4(2p + a + b − 2)) + r⁴Δ²T/(32(2p + a + b − 2)(2p + a + b − 3))` is
harmonic. -/
theorem laplacian_proj_two {T : V} {a b : ℕ} (ha : S.hEuler • T = (a : ℂ) • T)
    (hb : S.hEulerDagger • T = (b : ℂ) • T)
    (hΔ : S.laplacian • S.laplacian • S.laplacian • T = 0)
    (h2 : 2 * (p : ℂ) + a + b - 2 ≠ 0) (h3 : 2 * (p : ℂ) + a + b - 3 ≠ 0) :
    S.laplacian • (T - (1 / (4 * (2 * (p : ℂ) + a + b - 2))) • (S.hNormSq * S.laplacian) • T +
      (1 / (32 * (2 * (p : ℂ) + a + b - 2) * (2 * (p : ℂ) + a + b - 3))) •
        (S.hNormSq * S.hNormSq * S.laplacian * S.laplacian) • T) = 0 := by
  obtain ⟨e1, e2, e3, -⟩ := S.howe_even
  have hY : S.howeEm = (-(1 / 2) : ℂ) • S.laplacian := by
    rw [DiracWeylSystem.howeEm, S.laplacian_eq, smul_smul, DiracWeylSystem.hLap]; norm_num
  have hxy : S.howeEp * S.howeEm - S.howeEm * S.howeEp = (2 : ℂ) • S.howeH := e3
  have hhx : (2 : ℂ) • S.howeH * S.howeEp - S.howeEp * ((2 : ℂ) • S.howeH) =
      (2 : ℂ) • S.howeEp := by rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, e1]
  have hhy : (2 : ℂ) • S.howeH * S.howeEm - S.howeEm * ((2 : ℂ) • S.howeH) =
      (-2 : ℂ) • S.howeEm := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, e2, smul_neg, neg_smul]
  have hv : ((2 : ℂ) • S.howeH) • T = (2 * (p : ℂ) + a + b) • T := by
    have e : ((p + p : ℕ) : R) = ((p + p : ℕ) : ℂ) • (1 : R) := by
      rw [Nat.cast_smul_eq_nsmul, nsmul_one]
    rw [DiracWeylSystem.howeH, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul, e,
      add_smul, add_smul, ha, hb, smul_assoc, one_smul, ← add_smul, ← add_smul]
    congr 1; push_cast; ring
  have hY3 : S.howeEm • S.howeEm • S.howeEm • T = 0 := by
    simp only [hY, smul_assoc, smul_comm S.laplacian ((-(1 / 2) : ℂ)), hΔ, smul_zero]
  have h := lowering_proj_two hxy hhx hhy hv hY3 (fun h => h2 (by linear_combination h))
    (fun h => h3 (by linear_combination h))
  have hL : ∀ (c : ℂ) (v : V), S.laplacian • c • v = c • S.laplacian • v :=
    fun c v => smul_comm _ _ _
  have hN : ∀ (c : ℂ) (v : V), S.hNormSq • c • v = c • S.hNormSq • v :=
    fun c v => smul_comm _ _ _
  rw [hY, show S.howeEp = (1 / 2 : ℂ) • S.hNormSq from rfl] at h
  simp only [smul_assoc, smul_add, hL, hN] at h
  simp only [mul_smul, smul_add, smul_sub, hL]
  set t0 := S.laplacian • T
  set t1 := S.laplacian • S.hNormSq • S.laplacian • T
  set t2 := S.laplacian • S.hNormSq • S.hNormSq • S.laplacian • S.laplacian • T
  clear_value t0 t1 t2
  linear_combination (norm := skip) (-2 : ℂ) • h
  match_scalars <;> field_simp <;> ring

end SystemProjection

/-! ## Tensor products of direct sum decompositions -/

section Tensor

open TensorProduct

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- `U ⊗ W` inside `M ⊗ N`. -/
def tensorSub (U : Submodule K M) (W : Submodule K N) : Submodule K (M ⊗[K] N) :=
  LinearMap.range (TensorProduct.map U.subtype W.subtype)

private theorem tmul_mem_tensorSub {U : Submodule K M} {W : Submodule K N} {u : M} {w : N} (hu : u ∈ U)
    (hw : w ∈ W) : u ⊗ₜ w ∈ tensorSub U W :=
  ⟨⟨u, hu⟩ ⊗ₜ ⟨w, hw⟩, rfl⟩

/-- The projection on the `i`-th summand of an internal direct sum. -/
private def internalProj {ι : Type*} [DecidableEq ι] {U : ι → Submodule K M}
    (h : DirectSum.IsInternal U) (i : ι) : M →ₗ[K] M :=
  (U i).subtype ∘ₗ DirectSum.component K ι (fun i => U i) i ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h).symm.toLinearMap

private theorem internalProj_of_mem {ι : Type*} [DecidableEq ι] {U : ι → Submodule K M}
    (h : DirectSum.IsInternal U) (i j : ι) {u : M} (hu : u ∈ U j) :
    internalProj h i u = if i = j then u else 0 := by
  change ((LinearEquiv.ofBijective (DirectSum.coeLinearMap U) h).symm u i : M) = _
  split_ifs with hij
  · subst hij; rw [h.ofBijective_coeLinearMap_of_mem hu]
  · rw [h.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hij) hu]; rfl

/-- **The tensor product of two internal direct sums is the internal direct sum of the tensor
products of the summands.** -/
theorem iSup_tensorSub_and_iSupIndep {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    {U : ι → Submodule K M} {W : κ → Submodule K N} (hU : iSupIndep U) (hU' : ⨆ i, U i = ⊤)
    (hW : iSupIndep W) (hW' : ⨆ k, W k = ⊤) :
    ⨆ x : ι × κ, tensorSub (U x.1) (W x.2) = ⊤ ∧
      iSupIndep fun x : ι × κ => tensorSub (U x.1) (W x.2) := by
  have iU := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hU hU'
  have iW := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hW hW'
  have key : ∀ t : M ⊗[K] N, t ∈ ⨆ x : ι × κ, tensorSub (U x.1) (W x.2) := by
    intro t
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => exact add_mem ha hb
    | tmul m n =>
      have hm : m ∈ ⨆ i, U i := hU' ▸ Submodule.mem_top
      have hn : n ∈ ⨆ k, W k := hW' ▸ Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun m => m ⊗ₜ n ∈ _) hm (fun i m hm => ?_)
        (by rw [zero_tmul]; exact zero_mem _)
        (fun a b ha hb => by rw [add_tmul]; exact add_mem ha hb)
      refine Submodule.iSup_induction _ (motive := fun n => m ⊗ₜ n ∈ _) hn (fun k n hn => ?_)
        (by rw [tmul_zero]; exact zero_mem _)
        (fun a b ha hb => by rw [tmul_add]; exact add_mem ha hb)
      exact Submodule.mem_iSup_of_mem (i, k) (tmul_mem_tensorSub hm hn)
  refine ⟨eq_top_iff.2 fun t _ => key t, iSupIndep_of_proj
    (fun x : ι × κ => TensorProduct.map (internalProj iU x.1) (internalProj iW x.2)) ?_ ?_⟩
  · rintro ⟨i, k⟩ _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb]
    | tmul u w =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
        internalProj_of_mem iU i i u.2, internalProj_of_mem iW k k w.2, ite_true]
  · rintro ⟨i, k⟩ ⟨i', k'⟩ hne _ ⟨t, rfl⟩
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add] at ha hb ⊢; rw [ha, hb, add_zero]
    | tmul u w =>
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype,
        internalProj_of_mem iU i i' u.2, internalProj_of_mem iW k k' w.2]
      by_cases h1 : i = i'
      · have h2 : k ≠ k' := fun h2 => hne (by rw [h1, h2])
        simp [h2]
      · simp [h1]

end Tensor

/-- **[BDeSELS16, p. 18]**: the decomposition (20) of `P(ℝ^{4p}; ℂ)` tensored with an internal
direct sum `N = ⨁ W_k` (for `N` the spinor space and its cells): `P(ℝ^{4p}; ℂ) ⊗ N` is the direct
sum of the `|z|^{2ℓ} 𝓔†^t H^S_{a,b} ⊗ W_k`. -/
theorem iSup_tensorSub_sympHowePiece {p : ℕ} (hp : 0 < p) {N : Type*} [AddCommGroup N]
    [Module ℂ N] {W : ℕ × ℕ → Submodule ℂ N} (hW : iSupIndep W) (hW' : ⨆ k, W k = ⊤) :
    ⨆ x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ),
        tensorSub (sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) (W x.2) = ⊤ ∧
      iSupIndep fun x : (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ) =>
        tensorSub (sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2) (W x.2) :=
  iSup_tensorSub_and_iSupIndep
    (U := fun y : ℕ × ℕ × ℕ × ℕ => sympHowePiece p y.1 y.2.1 y.2.2.1 y.2.2.2)
    (iSup_sympHowePiece hp).2 (iSup_sympHowePiece hp).1 hW hW'

/-! ## More on the strings -/

namespace SlTwoAdjointString

variable {M : Type*} [AddCommGroup M] [Module ℂ M] (S : SlTwoAdjointString M)

/-- **`X^t` is injective on `V a b ∩ ker Y` for `b + t ≤ a`.** -/
theorem eq_zero_of_X_pow_low {a b : ℤ} {h : M} (hh : h ∈ S.low a b) {t : ℕ} (ht : b + t ≤ a)
    (h0 : (S.X ^ t) h = 0) : h = 0 := by
  have e := S.triple.Y_pow_X_pow_add (S.H_eig hh.1) hh.2 t 0
  rw [zero_add, h0, map_zero, pow_zero, one_apply_eq_self] at e
  refine (smul_eq_zero.1 e.symm).resolve_left (prod_ne_zero_iff.2 fun i hi => ?_)
  have hi' : (i : ℤ) < a - b := by have := mem_range.1 hi; omega
  refine neg_ne_zero.2 (mul_ne_zero (Nat.cast_add_one_ne_zero _) ?_)
  have : ((b : ℂ) - a + ((0 + i : ℕ) : ℂ)) = (((b - a + i : ℤ)) : ℂ) := by push_cast; ring
  rw [this, Int.cast_ne_zero]
  omega

/-- The strings `X^t (V a b ∩ ker Y)` of different lengths lie in different `H`-eigenspaces, so
their sum is direct. -/
theorem iSupIndep_X_pow_low (a b : ℤ) (c : ℕ) :
    iSupIndep fun t : Fin (c + 1) => (S.low a b).map (S.X ^ (t : ℕ)) := by
  refine ((Module.End.eigenspaces_iSupIndep S.H).comp
    (f := fun t : Fin (c + 1) => (b : ℂ) - a + 2 * ((t : ℕ) : ℂ)) fun t t' e => ?_).mono
    fun t => ?_
  · have := congrArg Complex.re e
    simp only [Complex.add_re, Complex.sub_re, Complex.intCast_re, Complex.mul_re,
      Complex.natCast_re, Complex.natCast_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero,
      sub_zero, add_right_inj] at this
    exact Fin.ext (by exact_mod_cast (mul_left_cancel₀ two_ne_zero this))
  · rintro _ ⟨h, hh, rfl⟩
    rw [Function.comp_apply, Module.End.mem_eigenspace_iff, S.H_X_pow_apply hh.1]

/-- **At the middle weight the two kinds of extremal vectors agree**:
`V a a ∩ ker Y = V a a ∩ ker X`. -/
theorem low_self_eq_high_self (a : ℤ) : S.low a a = S.high a a := by
  have key : ∀ f ∈ S.V a a, S.B (S.X f) (S.X f) = S.B (S.Y f) (S.Y f) := fun f hf => by
    rw [S.norm_X hf, sub_self, zero_mul, add_zero]
  ext f
  refine ⟨fun hf => ⟨hf.1, LinearMap.mem_ker.2 (S.pos _ ?_)⟩, fun hf => ⟨hf.1,
    LinearMap.mem_ker.2 (S.pos _ ?_)⟩⟩
  · rw [key f hf.1, LinearMap.mem_ker.1 hf.2, map_zero]
  · rw [← key f hf.1, LinearMap.mem_ker.1 hf.2, map_zero]

end SlTwoAdjointString

/-! ## Lemmas 7–8 and Proposition 7: the scalar symplectic harmonics -/

section Scalar

variable {p : ℕ}

/-- **[BDeSELS16, Lemma 7]**: for `a ≥ b`, `𝓔†^t` is injective on `H^S_{a,b}` for `t ≤ a − b`,
`𝓔†^{a−b+1} H^S_{a,b} = 0`, and the sum `⨁_{t ≤ a−b} 𝓔†^t H^S_{a,b}` is direct. -/
theorem sympHarmS_string_decomp {a b : ℤ} (hab : b ≤ a) :
    (∀ t : ℕ, b + t ≤ a → ∀ h ∈ sympHarmS p a b, (sympEDagger p ^ t) h = 0 → h = 0) ∧
      (∀ h ∈ sympHarmS p a b, (sympEDagger p ^ ((a - b).toNat + 1)) h = 0) ∧
      iSupIndep fun t : Fin ((a - b).toNat + 1) =>
        (sympHarmS p a b).map (sympEDagger p ^ (t : ℕ)) :=
  ⟨fun _ ht _ hh => (sympString p).eq_zero_of_X_pow_low hh ht,
    fun _ hh => (sympString p).X_pow_low_eq_zero hh (by omega),
    (sympString p).iSupIndep_X_pow_low a b _⟩

/-- **[BDeSELS16, Lemma 8]**: for `c = a − b ≥ t`, `𝓔†^t H^S_{a,b} = 𝓔^{a−b−t} H^{S†}_{b,a}`. -/
theorem sympEDagger_pow_sympHarmS_eq_sympE_pow (b : ℤ) {c t : ℕ} (ht : t ≤ c) :
    (sympHarmS p (b + c) b).map (sympEDagger p ^ t) =
      (sympHarmSDagger p b (b + c)).map (sympE p ^ (c - t)) :=
  (sympString p).X_pow_low_eq_Y_pow_high' b ht

/-- **[BDeSELS16, Proposition 7]**: `H_{a,b} = ⨁_{t=0}^{a} 𝓔†^{b−a+t} H^S_{b+t,a−t}`, the terms
with a negative power of `𝓔†` omitted. -/
theorem sympHarm_eq_iSup_shift (a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)),
      (sympHarmS p ((b + t : ℕ) : ℤ) ((a - t : ℕ) : ℤ)).map (sympEDagger p ^ (b + t - a)) =
        sympHarm p a b :=
  (sympString p).iSup_low_shift a b

/-- **[BDeSELS16, Proposition 7]**: the sum is direct. -/
theorem iSupIndep_sympHarm_shift (a b : ℕ) :
    iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
      (sympHarmS p ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map (sympEDagger p ^ (b + t.1 - a)) :=
  (sympString p).iSupIndep_low_shift a b

end Scalar

/-! ## The polynomial model: `q`-monogenics with values in a cell -/

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} (𝔊 : CliffordGens A (p + p + (p + p)))

/-- **The quaternionic monogenic `A`-valued polynomials**, the common kernel of
`∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}`. -/
def quatMonPoly : Submodule ℂ (HPoly A (p + p)) :=
  LinearMap.ker (hPolyDW 𝔊).hDirac ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger ⊓
    LinearMap.ker ((hPolyDW 𝔊).twistHDirac (twistJ p)) ⊓
      LinearMap.ker ((hPolyDW 𝔊).twistHDiracDagger (twistJ p))

private theorem mem_quatMonPoly {F : HPoly A (p + p)} :
    F ∈ quatMonPoly 𝔊 ↔ (hPolyDW 𝔊).IsQuaternionicMonogenic F := by
  rw [DiracWeylSystem.isQuaternionicMonogenic_iff]
  simp only [quatMonPoly, Submodule.mem_inf, LinearMap.mem_ker, Module.End.smul_def, and_assoc]

/-- **`Q_{a,b}` with values in `K`**: the quaternionic monogenic polynomials of bidegree `(a, b)`
with values in `K`. -/
def quatMonIn (K : Submodule ℂ (HPoly A (p + p))) (a b : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  hPolyHom A (p + p) a b ⊓ K ⊓ quatMonPoly 𝔊

/-- **The values in the symplectic cell `𝕊^r_r = ker P ∩ 𝕊^r`**. -/
def cellPoly (r : ℕ) : Submodule ℂ (HPoly A (p + p)) :=
  LinearMap.ker (hPolyDW 𝔊).wittPair.sympP ⊓ Module.End.eigenspace (hPolyDW 𝔊).spinEuler r

/-- **The values in the symplectic cell `𝕊^r_{2p−r} = ker Q ∩ 𝕊^r`** (`r ≥ p`). -/
def cellPolyTop (r : ℕ) : Submodule ℂ (HPoly A (p + p)) :=
  LinearMap.ker (hPolyDW 𝔊).wittPair.sympQ ⊓ Module.End.eigenspace (hPolyDW 𝔊).spinEuler r

/-- **The values in the symplectic cell `𝕊^{r+2k}_r = Qᵏ 𝕊^r_r`**. -/
def cellPolyShift (r k : ℕ) : Submodule ℂ (HPoly A (p + p)) :=
  (cellPoly 𝔊 r).map ((hPolyDW 𝔊).wittPair.sympQ ^ k)

/-- `P` of the model acts on the values. -/
private theorem sympP_hPolyDW : (hPolyDW 𝔊).wittPair.sympP =
    coefOp (∑ j : Fin p, 𝔊.witt (Fin.natAdd p j) * 𝔊.witt (Fin.castAdd p j)) := by
  simp only [GrassmannDualPair.sympP, DiracWeylSystem.wittPair_f, hPolyDW_witt, coefOp_sum,
    coefOp_mul]

/-- `Q` of the model acts on the values. -/
private theorem sympQ_hPolyDW : (hPolyDW 𝔊).wittPair.sympQ =
    coefOp (∑ j : Fin p, 𝔊.wittDagger (Fin.castAdd p j) * 𝔊.wittDagger (Fin.natAdd p j)) := by
  simp only [GrassmannDualPair.sympQ, DiracWeylSystem.wittPair_fp, hPolyDW_wittDagger, coefOp_sum,
    coefOp_mul]

private theorem polyOp_apply_coefOp (T : Module.End ℂ (HZPoly (p + p))) (a : A)
    (f : HPoly A (p + p)) : hzPolyOp A T (coefOp a f) = coefOp a (hzPolyOp A T f) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, coefOp_commute_polyOp]

private theorem polyOp_apply_coefOp_pow (T : Module.End ℂ (HZPoly (p + p))) (a : A) (k : ℕ)
    (f : HPoly A (p + p)) :
    hzPolyOp A T ((coefOp a ^ k) f) = (coefOp a ^ k) (hzPolyOp A T f) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, polyOp_apply_coefOp, ih]

/-- A scalar operator keeps `ker P ∩ 𝕊^r`, `ker Q ∩ 𝕊^r` and `Qᵏ(ker P ∩ 𝕊^r)`. -/
private theorem polyOp_mem_cell (T : Module.End ℂ (HZPoly (p + p))) {a b : A} (r : ℕ)
    {f : HPoly A (p + p)} (hf : f ∈ LinearMap.ker (coefOp a) ⊓ Module.End.eigenspace (coefOp b) r) :
    hzPolyOp A T f ∈ LinearMap.ker (coefOp a) ⊓ Module.End.eigenspace (coefOp b) r := by
  refine ⟨LinearMap.mem_ker.2 ?_, Module.End.mem_eigenspace_iff.2 ?_⟩
  · rw [← polyOp_apply_coefOp, LinearMap.mem_ker.1 hf.1, map_zero]
  · rw [← polyOp_apply_coefOp, Module.End.mem_eigenspace_iff.1 hf.2, map_smul]

theorem polyOp_mem_cellPoly (T : Module.End ℂ (HZPoly (p + p))) (r : ℕ) {f : HPoly A (p + p)}
    (hf : f ∈ cellPoly 𝔊 r) : hzPolyOp A T f ∈ cellPoly 𝔊 r := by
  rw [cellPoly, sympP_hPolyDW, spinEuler_hPolyDW] at hf ⊢
  exact polyOp_mem_cell T r hf

theorem polyOp_mem_cellPolyTop (T : Module.End ℂ (HZPoly (p + p))) (r : ℕ) {f : HPoly A (p + p)}
    (hf : f ∈ cellPolyTop 𝔊 r) : hzPolyOp A T f ∈ cellPolyTop 𝔊 r := by
  rw [cellPolyTop, sympQ_hPolyDW, spinEuler_hPolyDW] at hf ⊢
  exact polyOp_mem_cell T r hf

theorem polyOp_mem_cellPolyShift (T : Module.End ℂ (HZPoly (p + p))) (r k : ℕ)
    {f : HPoly A (p + p)} (hf : f ∈ cellPolyShift 𝔊 r k) :
    hzPolyOp A T f ∈ cellPolyShift 𝔊 r k := by
  obtain ⟨g, hg, rfl⟩ := hf
  refine ⟨hzPolyOp A T g, polyOp_mem_cellPoly 𝔊 T r hg, ?_⟩
  rw [sympQ_hPolyDW, polyOp_apply_coefOp_pow]

/-! ### The `𝔰𝔩(2)`-string of `𝓔`, `𝓔†` on `Q_{a,b}` -/

/-- `𝓔` raises the bidegree by `(1, −1)`, for `A`-valued polynomials. -/
theorem sympE_polyOp_mem_hPolyHom {k l : ℤ} {v : HPoly A (p + p)}
    (hv : v ∈ hPolyHom A (p + p) k l) :
    hzPolyOp A (sympE p) v ∈ hPolyHom A (p + p) (k + 1) (l - 1) := by
  have h : sympE p = ∑ k : Fin p, (zVarMul (zOdd k) * zVarDer (zbEven k) -
      zVarMul (zEven k) * zVarDer (zbOdd k)) := by
    refine LinearMap.ext fun f => ?_
    simp [sympE, sympEDer, hzVecField_apply, zVarMul_apply, zVarDer_apply, LinearMap.sum_apply]
  rw [h, hzPolyOp_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hzPolyOp_sub, hzPolyOp_mul, hzPolyOp_mul, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  exact sub_mem (zVarMul_castAdd_mem _ (zVarDer_natAdd_mem _ hv))
    (zVarMul_castAdd_mem _ (zVarDer_natAdd_mem _ hv))

/-- `𝓔†` lowers the bidegree by `(1, −1)`, for `A`-valued polynomials. -/
theorem sympEDagger_polyOp_mem_hPolyHom {k l : ℤ} {v : HPoly A (p + p)}
    (hv : v ∈ hPolyHom A (p + p) k l) :
    hzPolyOp A (sympEDagger p) v ∈ hPolyHom A (p + p) (k - 1) (l + 1) := by
  have h : sympEDagger p = ∑ k : Fin p, (zVarMul (zbEven k) * zVarDer (zOdd k) -
      zVarMul (zbOdd k) * zVarDer (zEven k)) := by
    refine LinearMap.ext fun f => ?_
    simp [sympEDagger, sympEDaggerDer, hzVecField_apply, zVarMul_apply, zVarDer_apply,
      LinearMap.sum_apply]
  rw [h, hzPolyOp_sum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [hzPolyOp_sub, hzPolyOp_mul, hzPolyOp_mul, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp]
  exact sub_mem (zVarMul_natAdd_mem _ (zVarDer_castAdd_mem _ hv))
    (zVarMul_natAdd_mem _ (zVarDer_castAdd_mem _ hv))

/-- [BDeSELS16, Proposition 6] in the model: `𝓔` keeps the quaternionic monogenics. -/
theorem sympE_mem_quatMonPoly {F : HPoly A (p + p)} (hF : F ∈ quatMonPoly 𝔊) :
    hzPolyOp A (sympE p) F ∈ quatMonPoly 𝔊 := by
  have := ((mem_quatMonPoly 𝔊).1 hF).sympE
  rwa [Module.End.smul_def, hPolyDW_sympE, ← mem_quatMonPoly] at this

/-- [BDeSELS16, Proposition 6] in the model: `𝓔†` keeps the quaternionic monogenics. -/
theorem sympEDagger_mem_quatMonPoly {F : HPoly A (p + p)} (hF : F ∈ quatMonPoly 𝔊) :
    hzPolyOp A (sympEDagger p) F ∈ quatMonPoly 𝔊 := by
  have := ((mem_quatMonPoly 𝔊).1 hF).sympEDagger
  rwa [Module.End.smul_def, hPolyDW_sympEDagger, ← mem_quatMonPoly] at this

/-- [BDeSELS16, Proposition 6] in the model: `P` keeps the quaternionic monogenics. -/
theorem sympP_mem_quatMonPoly {F : HPoly A (p + p)} (hF : F ∈ quatMonPoly 𝔊) :
    (hPolyDW 𝔊).wittPair.sympP F ∈ quatMonPoly 𝔊 := by
  have := ((mem_quatMonPoly 𝔊).1 hF).sympP
  rwa [Module.End.smul_def, ← mem_quatMonPoly] at this

/-- [BDeSELS16, Proposition 6] in the model: `Q` keeps the quaternionic monogenics. -/
theorem sympQ_mem_quatMonPoly {F : HPoly A (p + p)} (hF : F ∈ quatMonPoly 𝔊) :
    (hPolyDW 𝔊).wittPair.sympQ F ∈ quatMonPoly 𝔊 := by
  have := ((mem_quatMonPoly 𝔊).1 hF).sympQ
  rwa [Module.End.smul_def, ← mem_quatMonPoly] at this

variable [FiniteDimensional ℂ A]

/-- **The `𝔰𝔩(2)`-string `(E_{z̄} − E_z, 𝓔†, 𝓔)` on the quaternionic monogenics with values in
`K`**, a subspace kept by `𝓔` and `𝓔†`, with the Fischer form of `A`-valued polynomials. -/
def ospString (K : Submodule ℂ (HPoly A (p + p)))
    (hK : ∀ f ∈ K, hzPolyOp A (sympE p) f ∈ K ∧ hzPolyOp A (sympEDagger p) f ∈ K) :
    SlTwoAdjointString (HPoly A (p + p)) where
  B := hPolyFischerForm (Module.finBasis ℂ A)
  conj := hPolyFischerForm_conj _
  nonneg := hPolyFischerForm_self_eq_ofReal _
  pos _ h := hPolyFischerForm_self_eq_zero _ h
  V := quatMonIn 𝔊 K
  finite _ _ := Submodule.finiteDimensional_of_le (inf_le_left.trans inf_le_left)
  V_neg_left _ _ h :=
    eq_bot_iff.2 ((inf_le_left.trans inf_le_left).trans (hPolyHom_eq_bot_of_neg_left h).le)
  V_neg_right _ _ h :=
    eq_bot_iff.2 ((inf_le_left.trans inf_le_left).trans (hPolyHom_eq_bot_of_neg_right h).le)
  H := hzPolyOp A (hzEulerDaggerOp (p + p) - hzEulerOp (p + p))
  X := hzPolyOp A (sympEDagger p)
  Y := hzPolyOp A (sympE p)
  triple :=
    ⟨by rw [← hzPolyOp_mul, ← hzPolyOp_mul, ← hzPolyOp_sub, isSlTwoTriple_symp.hx, hzPolyOp_smul],
      by rw [← hzPolyOp_mul, ← hzPolyOp_mul, ← hzPolyOp_sub, isSlTwoTriple_symp.hy, hzPolyOp_smul],
      by rw [← hzPolyOp_mul, ← hzPolyOp_mul, ← hzPolyOp_sub, isSlTwoTriple_symp.xy]⟩
  adj f g := hPolyFischerForm_polyOp _ hermFischer_sympE f g
  Y_mem hf := ⟨⟨sympE_polyOp_mem_hPolyHom hf.1.1, (hK _ hf.1.2).1⟩, sympE_mem_quatMonPoly 𝔊 hf.2⟩
  X_mem hf :=
    ⟨⟨sympEDagger_polyOp_mem_hPolyHom hf.1.1, (hK _ hf.1.2).2⟩, sympEDagger_mem_quatMonPoly 𝔊 hf.2⟩
  H_eig hf := by
    rw [hzPolyOp_sub, LinearMap.sub_apply, hzEulerDaggerOp_of_mem hf.1.1, hzEulerOp_of_mem hf.1.1,
      sub_smul]

variable {𝔊}

theorem ospString_V (K : Submodule ℂ (HPoly A (p + p))) (hK) (a b : ℤ) :
    (ospString 𝔊 K hK).V a b = quatMonIn 𝔊 K a b := rfl

theorem ospString_low (K : Submodule ℂ (HPoly A (p + p))) (hK) (a b : ℤ) :
    (ospString 𝔊 K hK).low a b = quatMonIn 𝔊 K a b ⊓ LinearMap.ker (hzPolyOp A (sympE p)) := rfl

theorem ospString_high (K : Submodule ℂ (HPoly A (p + p))) (hK) (a b : ℤ) :
    (ospString 𝔊 K hK).high a b =
      quatMonIn 𝔊 K a b ⊓ LinearMap.ker (hzPolyOp A (sympEDagger p)) := rfl

/-! ### Definition 3, Remark 5, Proposition 8 and Corollary 1 -/

variable (𝔊)

/-- **[BDeSELS16, Definition 3]**: `S^r_{a,b} = Q^{r,r}_{a,b} ∩ ker(𝓔, P)` (meant for `a ≥ b`). -/
def ospCellS (r : ℕ) (a b : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  quatMonIn 𝔊 (cellPoly 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympE p))

/-- **[BDeSELS16, Definition 3]**: `S^{r†}_{a,b} = Q^{r,r}_{a,b} ∩ ker(𝓔†, P)` (meant for `a ≤ b`).
-/
def ospCellSDagger (r : ℕ) (a b : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  quatMonIn 𝔊 (cellPoly 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympEDagger p))

/-- **[BDeSELS16, Definition 3]**: `T^r_{a,b}`, the quaternionic monogenics of bidegree `(a, b)`
with values in `ker Q ∩ 𝕊^r` (`p ≤ r ≤ 2p`) in `ker 𝓔` (meant for `a ≥ b`). -/
def ospCellT (r : ℕ) (a b : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  quatMonIn 𝔊 (cellPolyTop 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympE p))

/-- **[BDeSELS16, Definition 3]**: `T^{r†}_{a,b}`, as `T^r_{a,b}` with `𝓔†` (meant for `a ≤ b`). -/
def ospCellTDagger (r : ℕ) (a b : ℤ) : Submodule ℂ (HPoly A (p + p)) :=
  quatMonIn 𝔊 (cellPolyTop 𝔊 r) a b ⊓ LinearMap.ker (hzPolyOp A (sympEDagger p))

/-- The string on `Q^{r,r}_{a,b}`. -/
def cellString (r : ℕ) : SlTwoAdjointString (HPoly A (p + p)) :=
  ospString 𝔊 (cellPoly 𝔊 r) fun _ hf =>
    ⟨polyOp_mem_cellPoly 𝔊 _ r hf, polyOp_mem_cellPoly 𝔊 _ r hf⟩

/-- The string on the polynomials with values in `ker Q ∩ 𝕊^r`. -/
def cellTopString (r : ℕ) : SlTwoAdjointString (HPoly A (p + p)) :=
  ospString 𝔊 (cellPolyTop 𝔊 r) fun _ hf =>
    ⟨polyOp_mem_cellPolyTop 𝔊 _ r hf, polyOp_mem_cellPolyTop 𝔊 _ r hf⟩

/-- The string on `Q^{r+2k,r}_{a,b}`. -/
def cellShiftString (r k : ℕ) : SlTwoAdjointString (HPoly A (p + p)) :=
  ospString 𝔊 (cellPolyShift 𝔊 r k) fun _ hf =>
    ⟨polyOp_mem_cellPolyShift 𝔊 _ r k hf, polyOp_mem_cellPolyShift 𝔊 _ r k hf⟩

/-- **[BDeSELS16, Remark 5]**: `Q^{r,r}_{a,b} ∩ ker 𝓔† = 0` for `a > b`,
`Q^{r,r}_{a,b} ∩ ker 𝓔 = 0` for `a < b`, `S^r_{a,a} = S^{r†}_{a,a}` and `T^r_{a,a} = T^{r†}_{a,a}`.
-/
theorem remark_5 (r : ℕ) :
    (∀ a b : ℤ, b < a → ospCellSDagger 𝔊 r a b = ⊥) ∧ (∀ a b : ℤ, a < b → ospCellS 𝔊 r a b = ⊥) ∧
      (∀ a : ℤ, ospCellS 𝔊 r a a = ospCellSDagger 𝔊 r a a) ∧
      ∀ a : ℤ, ospCellT 𝔊 r a a = ospCellTDagger 𝔊 r a a := by
  refine ⟨fun a b h => eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2
      ((cellString 𝔊 r).X_eq_zero_imp h hf.1 hf.2),
    fun a b h => eq_bot_iff.2 fun f hf => (Submodule.mem_bot ℂ).2
      ((cellString 𝔊 r).Y_eq_zero_imp h hf.1 hf.2),
    fun a => (cellString 𝔊 r).low_self_eq_high_self a,
    fun a => (cellTopString 𝔊 r).low_self_eq_high_self a⟩

/-- **[BDeSELS16, Proposition 8]**:
`Q^{r,r}_{a,b} = ⨁_{t=0}^{a} 𝓔†^{b−a+t} S^r_{b+t,a−t}`, the terms with a negative power omitted. -/
theorem quatMonIn_cellPoly_eq_iSup (r a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)), (ospCellS 𝔊 r ((b + t : ℕ) : ℤ)
      ((a - t : ℕ) : ℤ)).map (hzPolyOp A (sympEDagger p) ^ (b + t - a)) =
        quatMonIn 𝔊 (cellPoly 𝔊 r) a b :=
  (cellString 𝔊 r).iSup_low_shift a b

/-- **[BDeSELS16, Proposition 8]**: the sum is direct. -/
theorem iSupIndep_quatMonIn_cellPoly (r a b : ℕ) :
    iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
      (ospCellS 𝔊 r ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map
        (hzPolyOp A (sympEDagger p) ^ (b + t.1 - a)) :=
  (cellString 𝔊 r).iSupIndep_low_shift a b

/-! The `𝔰𝔩(2)` of `β − p`, `Q`, `P` in the model. -/

omit [FiniteDimensional ℂ A] in
private theorem pow_mem_of_mem {T : Module.End ℂ (HPoly A (p + p))}
    {U : Submodule ℂ (HPoly A (p + p))}
    (h : ∀ x ∈ U, T x ∈ U) (k : ℕ) {x : HPoly A (p + p)} (hx : x ∈ U) : (T ^ k) x ∈ U := by
  induction k with
  | zero => simpa using hx
  | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact h _ ih

omit [FiniteDimensional ℂ A] in
private theorem isSlTwoTriple_spin :
    IsSlTwoTriple ((hPolyDW 𝔊).spinEuler - (p : ℂ) • 1) (hPolyDW 𝔊).wittPair.sympQ
      (hPolyDW 𝔊).wittPair.sympP := by
  have e : (hPolyDW 𝔊).wittPair.spinEuler = (hPolyDW 𝔊).spinEuler := rfl
  have h1 := (hPolyDW 𝔊).wittPair.sympQ_comm_spinEuler
  have h2 := (hPolyDW 𝔊).wittPair.sympP_comm_spinEuler
  have h3 := (hPolyDW 𝔊).wittPair.sympP_comm_sympQ
  rw [e] at h1 h2 h3
  refine ⟨LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_, LinearMap.ext fun x => ?_⟩
  · have h := LinearMap.congr_fun h1 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at h ⊢
    linear_combination (norm := module) -h
  · have h := LinearMap.congr_fun h2 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply, one_apply_eq_self,
      map_sub, map_smul] at h ⊢
    linear_combination (norm := module) -h
  · have h := LinearMap.congr_fun h3 x
    simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self] at h ⊢
    linear_combination (norm := module) -h

omit [FiniteDimensional ℂ A] in
/-- `Pᵏ Qᵏ g = (∏_{i<k} (i + 1)(p − r − i)) g` on `ker P ∩ 𝕊^r`. -/
private theorem sympP_pow_sympQ_pow {r : ℕ} {g : HPoly A (p + p)} (hg : g ∈ cellPoly 𝔊 r)
    (k : ℕ) :
    ((hPolyDW 𝔊).wittPair.sympP ^ k) (((hPolyDW 𝔊).wittPair.sympQ ^ k) g) =
      (∏ i ∈ range k, -(((i : ℂ) + 1) * ((r : ℂ) - p + i))) • g := by
  have hH : ((hPolyDW 𝔊).spinEuler - (p : ℂ) • 1) g = ((r : ℂ) - p) • g := by
    rw [LinearMap.sub_apply, Module.End.mem_eigenspace_iff.1 hg.2, LinearMap.smul_apply,
      one_apply_eq_self]
    module
  have := (isSlTwoTriple_spin 𝔊).Y_pow_X_pow_add hH (LinearMap.mem_ker.1 hg.1) k 0
  rw [zero_add, pow_zero, one_apply_eq_self] at this
  rw [this]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  push_cast; ring

private theorem prod_ne_zero_cell {r k : ℕ} (hrk : r + k ≤ p) :
    (∏ i ∈ range k, -(((i : ℂ) + 1) * ((r : ℂ) - p + i))) ≠ 0 :=
  prod_ne_zero_iff.2 fun i hi => neg_ne_zero.2 (mul_ne_zero (Nat.cast_add_one_ne_zero _) (by
    have : r + i < p := by have := mem_range.1 hi; omega
    have e : ((r : ℂ) - p + i) = ((r + i : ℤ) - p : ℤ) := by push_cast; ring
    rw [e, Int.cast_ne_zero]
    omega))

omit [FiniteDimensional ℂ A] in
private theorem coefOp_mem_quatMonIn {a b : ℤ}
    {T : Module.End ℂ (HPoly A (p + p))} (hT : T = (hPolyDW 𝔊).wittPair.sympP ∨
      T = (hPolyDW 𝔊).wittPair.sympQ) (k : ℕ) {f : HPoly A (p + p)}
    (hf : f ∈ hPolyHom A (p + p) a b ⊓ quatMonPoly 𝔊) :
    (T ^ k) f ∈ hPolyHom A (p + p) a b ⊓ quatMonPoly 𝔊 := by
  refine pow_mem_of_mem (fun x hx => Submodule.mem_inf.2 ⟨?_, ?_⟩) k hf
  · rcases hT with rfl | rfl
    · rw [sympP_hPolyDW]; exact coefOp_mem_hPolyHom _ hx.1
    · rw [sympQ_hPolyDW]; exact coefOp_mem_hPolyHom _ hx.1
  · rcases hT with rfl | rfl
    · exact sympP_mem_quatMonPoly 𝔊 hx.2
    · exact sympQ_mem_quatMonPoly 𝔊 hx.2

/-- **`Q^{r+2k,r}_{a,b} ∩ ker 𝓔 = Qᵏ S^r_{a,b}`** for `r + k ≤ p`. -/
theorem cellShiftString_low {r k : ℕ} (hrk : r + k ≤ p) (a b : ℤ) :
    (cellShiftString 𝔊 r k).low a b =
      (ospCellS 𝔊 r a b).map ((hPolyDW 𝔊).wittPair.sympQ ^ k) := by
  have hcomm : ∀ (j : ℕ) (T : Module.End ℂ (HZPoly (p + p))) (f : HPoly A (p + p)),
      hzPolyOp A T (((hPolyDW 𝔊).wittPair.sympQ ^ j) f) =
        ((hPolyDW 𝔊).wittPair.sympQ ^ j) (hzPolyOp A T f) ∧
      hzPolyOp A T (((hPolyDW 𝔊).wittPair.sympP ^ j) f) =
        ((hPolyDW 𝔊).wittPair.sympP ^ j) (hzPolyOp A T f) := fun j T f => by
    rw [sympQ_hPolyDW, sympP_hPolyDW]
    exact ⟨polyOp_apply_coefOp_pow T _ j f, polyOp_apply_coefOp_pow T _ j f⟩
  ext f
  constructor
  · rintro ⟨⟨⟨hfh, g, hg, rfl⟩, hfq⟩, hfE⟩
    have hPQ := sympP_pow_sympQ_pow 𝔊 hg k
    have hne := prod_ne_zero_cell hrk
    set κ := ∏ i ∈ range k, -(((i : ℂ) + 1) * ((r : ℂ) - p + i))
    have hgeq : g = κ⁻¹ • ((hPolyDW 𝔊).wittPair.sympP ^ k)
        (((hPolyDW 𝔊).wittPair.sympQ ^ k) g) := by
      rw [hPQ, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hmem := coefOp_mem_quatMonIn 𝔊 (Or.inl rfl) k ⟨hfh, hfq⟩
    refine ⟨g, ⟨⟨⟨?_, hg⟩, ?_⟩, ?_⟩, rfl⟩
    · rw [hgeq]; exact Submodule.smul_mem _ _ hmem.1
    · rw [hgeq]; exact Submodule.smul_mem _ _ hmem.2
    · have hfE' : hzPolyOp A (sympE p) (((hPolyDW 𝔊).wittPair.sympQ ^ k) g) = 0 := hfE
      show hzPolyOp A (sympE p) g = 0
      rw [hgeq, map_smul, (hcomm k _ _).2, hfE', map_zero, smul_zero]
  · rintro ⟨g, ⟨⟨⟨hgh, hg⟩, hgq⟩, hgE⟩, rfl⟩
    have hmem := coefOp_mem_quatMonIn 𝔊 (Or.inr rfl) k ⟨hgh, hgq⟩
    have hgE' : hzPolyOp A (sympE p) g = 0 := hgE
    exact ⟨⟨⟨hmem.1, g, hg, rfl⟩, hmem.2⟩, show hzPolyOp A (sympE p) _ = 0 by
      rw [(hcomm k _ _).1, hgE', map_zero]⟩

/-- **[BDeSELS16, Corollary 1]**: for `r + k ≤ p`,
`Q^{r+2k,r}_{a,b} = ⨁_{t=0}^{a} 𝓔†^{b−a+t} Qᵏ S^r_{b+t,a−t}`, the terms with a negative power
omitted. -/
theorem quatMonIn_cellPolyShift_eq_iSup {r k : ℕ} (hrk : r + k ≤ p) (a b : ℕ) :
    ⨆ (t : Fin (a + 1)) (_ : a ≤ b + (t : ℕ)), ((ospCellS 𝔊 r ((b + t : ℕ) : ℤ)
      ((a - t : ℕ) : ℤ)).map ((hPolyDW 𝔊).wittPair.sympQ ^ k)).map
        (hzPolyOp A (sympEDagger p) ^ (b + t - a)) = quatMonIn 𝔊 (cellPolyShift 𝔊 r k) a b := by
  simp_rw [← cellShiftString_low 𝔊 hrk]
  exact (cellShiftString 𝔊 r k).iSup_low_shift a b

/-- **[BDeSELS16, Corollary 1]**: the sum is direct. -/
theorem iSupIndep_quatMonIn_cellPolyShift {r k : ℕ} (hrk : r + k ≤ p) (a b : ℕ) :
    iSupIndep fun t : {t : Fin (a + 1) // a ≤ b + (t : ℕ)} =>
      ((ospCellS 𝔊 r ((b + t.1 : ℕ) : ℤ) ((a - t.1 : ℕ) : ℤ)).map
        ((hPolyDW 𝔊).wittPair.sympQ ^ k)).map (hzPolyOp A (sympEDagger p) ^ (b + t.1 - a)) := by
  simp_rw [← cellShiftString_low 𝔊 hrk]
  exact (cellShiftString 𝔊 r k).iSupIndep_low_shift a b

end Model

end ClassicalAnalysis
