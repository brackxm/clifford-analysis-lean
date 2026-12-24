/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticSpinorSpanning

/-!
# The decomposition of all `A`-valued polynomials: the `osp(4|2)` Howe duality

[BDeSELS18, (7), Theorem 4] and [BDeSELS16, Theorem 4], in the polynomial model `ℂ[z, z̄] ⊗ A` of
`ClassicalAnalysis/DiracWeyl/SymplecticSpinorFischer.lean` with a basis of `A` for which the
generators are skew. The three commuting `𝔰𝔩(2)`-triples of `osp(4|2)`
(`(E_z + E_z† + 2p, |z|², −Δ/4)`, `(E_z† − E_z, 𝓔†, 𝓔)`, `(β − p, Q, P)`, `howeTriple₁`,
`howeTriple₂`, `howeTriple₃`), each raising operator Fischer adjoint to its lowering one, give:

* **the value decomposition and the vanishing**: `H^S_{a,b} ⊗ 𝕊^r_r = 0` for `a < b` or `r > p`
  (`ospHarmCell_eq_bot`), from `⟨Xh, Xh⟩ = −c⟨h, h⟩` for a lowest weight vector `h` of weight `c`;
  `𝓔†^{a−b+1}` and `Q^{p−r+1}` kill it (`sympEDagger_pow_apply_eq_zero`,
  `sympQ_pow_apply_eq_zero`); `|z|^{2ℓ}Qʲ𝓔†ᵗ` is injective on it for `t ≤ a − b`, `r + j ≤ p`
  (`howeOp_injOn`);
* **(7) with its directness**: the blocks `|z|^{2ℓ}Qʲ𝓔†ᵗ(H^S_{a,b} ⊗ 𝕊^r_r)` are pairwise Fischer
  orthogonal (`howeBlock_orthogonal`: a lowering operator of one triple kills `Xᵐw` past the power
  `m`, the triples commute, and blocks of equal powers have different grades), and every polynomial
  is a sum of them (`iSup_howeBlock`: the Fischer decomposition for the three adjoint pairs, by
  induction over the grade `(a + b, b, r)`), so `⨆ⱼ Qʲ(ker P ∩ 𝕊^r) = ⊤` needs no hypothesis;
* **Theorem 4**: with Theorem 3 inside each block, the polynomials are the direct sum of the
  `|z|^{2ℓ}Qʲ𝓔†ᵗ S^{r,α}_{a,b}`, `S^{r,6}_{a,b}` dropped for the degenerate parameters
  (`iSup_howePiece`, `iSupIndep_howePiece`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset

namespace ClassicalAnalysis

/-! ## Lowest weight vectors of an `𝔰𝔩(2)`-triple -/

section SlTwo

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {H X Y : Module.End ℂ V} {w : V} {c : ℂ}

/-- `Yʲ Xˡ w = 0` for `j > l`, `w` of lowest weight. -/
theorem IsSlTwoTriple.Y_pow_X_pow_eq_zero (h : IsSlTwoTriple H X Y) (hw : H w = c • w)
    (hy : Y w = 0) {j l : ℕ} (hjl : l < j) : (Y ^ j) ((X ^ l) w) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hjl
  have e := h.Y_pow_X_pow_add hw hy l 0
  rw [zero_add] at e
  rw [show l + k + 1 = (k + 1) + l by omega, pow_add, mul_apply_eq_comp, e, pow_zero,
    one_apply_eq_self, map_smul, pow_succ, mul_apply_eq_comp, hy, map_zero, smul_zero]

/-- `Xˡ` is injective on the lowest weight vectors of weight `c` when `c + i ≠ 0` for `i < l`. -/
theorem IsSlTwoTriple.eq_zero_of_X_pow (h : IsSlTwoTriple H X Y) (hw : H w = c • w)
    (hy : Y w = 0) {l : ℕ} (hc : ∀ i < l, c + i ≠ 0) (hX : (X ^ l) w = 0) : w = 0 := by
  have e := h.Y_pow_X_pow_add hw hy l 0
  simp only [zero_add] at e
  rw [hX, map_zero, pow_zero, one_apply_eq_self] at e
  refine (smul_eq_zero.1 e.symm).resolve_left (prod_ne_zero_iff.2 fun i hi => ?_)
  have hi' := mem_range.1 hi
  exact neg_ne_zero.2 (mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero i) (hc i hi'))

variable {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- A lowest weight vector of weight `−n` is killed by `X^{n+1}` when `X` is adjoint to `Y` for a
positive definite form. -/
theorem IsSlTwoTriple.X_pow_eq_zero (h : IsSlTwoTriple H X Y)
    (hadj : ∀ x y, B (X x) y = B x (Y y)) (hpos : ∀ v, B v v = 0 → v = 0) (hw : H w = c • w)
    (hy : Y w = 0) {n : ℕ} (hc : c = -n) : (X ^ (n + 1)) w = 0 := by
  have e := h.Y_X_pow_succ hw hy n
  rw [pow_succ', mul_apply_eq_comp] at e
  refine hpos _ ?_
  rw [show (X ^ (n + 1)) w = X ((X ^ n) w) by rw [pow_succ', mul_apply_eq_comp], hadj, e, hc]
  simp

/-- A lowest weight vector of positive weight is `0` when `X` is adjoint to `Y` for a positive
definite form. -/
theorem IsSlTwoTriple.eq_zero_of_pos (h : IsSlTwoTriple H X Y)
    (hadj : ∀ x y, B (X x) y = B x (Y y)) (hnn : ∀ v, ∃ t : ℝ, 0 ≤ t ∧ B v v = t)
    (hpos : ∀ v, B v v = 0 → v = 0) (hw : H w = c • w) (hy : Y w = 0) {n : ℕ}
    (hc : c = n + 1) : w = 0 := by
  have e := h.Y_X_pow_succ hw hy 0
  simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, Nat.cast_zero, add_zero,
    one_mul] at e
  obtain ⟨t₁, ht₁, e₁⟩ := hnn (X w)
  obtain ⟨t₂, ht₂, e₂⟩ := hnn w
  have key : B (X w) (X w) = -c * B w w := by rw [hadj, e, map_smul, smul_eq_mul]
  rw [e₁, e₂, hc] at key
  have key' : t₁ = -((n : ℝ) + 1) * t₂ := by exact_mod_cast key
  have : t₂ = 0 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  exact hpos w (by rw [e₂, this, Complex.ofReal_zero])

/-- Moving a power of a raising operator to the other side of the form. -/
theorem form_pow_right_eq {X Y : Module.End ℂ V} (hB : ∀ x y, starRingEnd ℂ (B x y) = B y x)
    (hadj : ∀ x y, B (X x) y = B x (Y y)) (m : ℕ) (x y : V) :
    B x ((X ^ m) y) = B ((Y ^ m) x) y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, ← hB, hadj, hB, pow_succ', mul_apply_eq_comp]

end SlTwo

/-! ## The three triples in the model -/

section Model

variable {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ} {𝔊 : CliffordGens A (p + p + (p + p))}

private theorem sub_swap {R : Type*} [Ring R] {a b c : R} (h : a * b - b * a = c) :
    b * a - a * b = -c := by
  rw [← h]; abel

private theorem comm_flip {R : Type*} [Ring R] {a b x c : R} (h : (a - b) * x - x * (a - b) = c) :
    (b - a) * x - x * (b - a) = -c := by
  rw [← h]; noncomm_ring

private theorem comm_smul_right {R : Type*} [Ring R] [Algebra ℂ R] {H L : R} {d k : ℂ}
    (h : H * L - L * H = d • L) : H * (k • L) - (k • L) * H = d • (k • L) := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, h, smul_comm]

private theorem comm_smul_right' {R : Type*} [Ring R] [Algebra ℂ R] {H L N : R} {k : ℂ}
    (h : L * N - N * L = (4 : ℂ) • H) : N * (k • L) - (k • L) * N = (-(k * 4)) • H := by
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, sub_swap h, smul_neg, smul_smul, neg_smul]

private theorem comm_flip' {R : Type*} [Ring R] [Algebra ℂ R] {a b x : R} {d : ℂ}
    (h : (a - b) * x - x * (a - b) = d • x) : (b - a) * x - x * (b - a) = (-d) • x := by
  rw [comm_flip h, neg_smul]

private theorem commute_neg_sub {R : Type*} [Ring R] {a b x : R} (h : Commute x (a - b)) :
    Commute (b - a) x := by
  rw [← neg_sub]; exact h.symm.neg_left

private theorem cast_sub_pos {a c : ℕ} (h : a < c) :
    ((c : ℂ) - a) = ((c - a - 1 : ℕ) : ℂ) + 1 := by
  rw [Nat.cast_sub (by omega : 1 ≤ c - a), Nat.cast_sub h.le]; push_cast; ring

variable (𝔊) in
/-- **The block operator `|z|^{2ℓ}Qʲ𝓔†ᵗ`.** -/
def howeOp (t j ℓ : ℕ) : Module.End ℂ (HPoly A (p + p)) :=
  (hPolyDW 𝔊).hNormSq ^ ℓ * (hPolyDW 𝔊).wittPair.sympQ ^ j * (hPolyDW 𝔊).sympEDagger ^ t

/-- The triple `(E_z + E_z† + 2p, |z|², −Δ/4)`. -/
theorem howeTriple₁ : IsSlTwoTriple
    ((hPolyDW 𝔊).hEuler + (hPolyDW 𝔊).hEulerDagger + (2 * p : ℂ) • 1) (hPolyDW 𝔊).hNormSq
    ((-(4 : ℂ)⁻¹) • (hPolyDW 𝔊).laplacian) where
  hx := (hPolyDW 𝔊).ospH1_comm_hNormSq
  hy := comm_smul_right (hPolyDW 𝔊).ospH1_comm_laplacian
  xy := (comm_smul_right' (hPolyDW 𝔊).laplacian_comm_hNormSq).trans
    (by rw [show -(-(4 : ℂ)⁻¹ * 4) = 1 by norm_num, one_smul])

/-- The triple `(E_z† − E_z, 𝓔†, 𝓔)`. -/
theorem howeTriple₂ : IsSlTwoTriple ((hPolyDW 𝔊).hEulerDagger - (hPolyDW 𝔊).hEuler)
    (hPolyDW 𝔊).sympEDagger (hPolyDW 𝔊).sympE where
  hx := (comm_flip' (hPolyDW 𝔊).ospH2_comm_sympEDagger).trans (by rw [neg_neg])
  hy := comm_flip' (hPolyDW 𝔊).ospH2_comm_sympE
  xy := by rw [sub_swap (hPolyDW 𝔊).sympE_comm_sympEDagger]; abel

/-- The triple `(β − p, Q, P)`. -/
theorem howeTriple₃ : IsSlTwoTriple ((hPolyDW 𝔊).spinEuler - (p : ℂ) • 1)
    (hPolyDW 𝔊).wittPair.sympQ (hPolyDW 𝔊).wittPair.sympP where
  hx := (comm_flip' (hPolyDW 𝔊).ospH3_comm_sympQ).trans (by rw [neg_neg])
  hy := comm_flip' (hPolyDW 𝔊).ospH3_comm_sympP
  xy := by rw [sub_swap (hPolyDW 𝔊).wittPair_sympP_comm_sympQ]; abel

private theorem apply_comm {S T : Module.End ℂ (HPoly A (p + p))} (h : Commute S T)
    (x : HPoly A (p + p)) : S (T x) = T (S x) :=
  LinearMap.congr_fun h.eq x

/-- The commutations used below, from [BDeSELS16, Lemma 6]. -/
private theorem howe_commute :
    Commute (hPolyDW 𝔊).hNormSq (hPolyDW 𝔊).wittPair.sympQ ∧
      Commute (hPolyDW 𝔊).hNormSq (hPolyDW 𝔊).sympEDagger ∧
      Commute (hPolyDW 𝔊).wittPair.sympQ (hPolyDW 𝔊).sympEDagger ∧
      Commute (hPolyDW 𝔊).laplacian (hPolyDW 𝔊).wittPair.sympQ ∧
      Commute (hPolyDW 𝔊).laplacian (hPolyDW 𝔊).sympEDagger ∧
      Commute (hPolyDW 𝔊).wittPair.sympP (hPolyDW 𝔊).hNormSq ∧
      Commute (hPolyDW 𝔊).wittPair.sympP (hPolyDW 𝔊).sympEDagger ∧
      Commute (hPolyDW 𝔊).sympE (hPolyDW 𝔊).hNormSq ∧
      Commute (hPolyDW 𝔊).sympE (hPolyDW 𝔊).wittPair.sympQ ∧
      Commute ((hPolyDW 𝔊).hEuler + (hPolyDW 𝔊).hEulerDagger + (2 * p : ℂ) • 1)
        (hPolyDW 𝔊).wittPair.sympQ ∧
      Commute ((hPolyDW 𝔊).hEuler + (hPolyDW 𝔊).hEulerDagger + (2 * p : ℂ) • 1)
        (hPolyDW 𝔊).sympEDagger ∧
      Commute ((hPolyDW 𝔊).spinEuler - (p : ℂ) • 1) (hPolyDW 𝔊).sympEDagger := by
  obtain ⟨-, -, h1Ed, -, -, hNEd, -, -, hLEd, -, -, h1Q, -, -, hNQ, -, -, hLQ, -, -, -, -, -, hEQ,
    h3Ed, hEdP, hEdQ⟩ := (hPolyDW 𝔊).osp_triples_commute
  refine ⟨hNQ, hNEd, hEdQ.symm, hLQ, hLEd, (Commute.symm ?_), hEdP.symm, ?_, hEQ, h1Q, h1Ed, ?_⟩
  · exact ((hPolyDW 𝔊).osp_triples_commute.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
  · exact ((hPolyDW 𝔊).osp_triples_commute.2.2.2.2.1).symm
  · exact commute_neg_sub h3Ed

/-- The data of a vector of `H^S_{a,b} ⊗ 𝕊^r_r`. -/
private theorem ospHarmCell_props {r : ℕ} {a c : ℤ} {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) :
    h ∈ hPolyHom A (p + p) a c ∧ (hPolyDW 𝔊).laplacian h = 0 ∧ (hPolyDW 𝔊).sympE h = 0 ∧
      (hPolyDW 𝔊).wittPair.sympP h = 0 ∧ (hPolyDW 𝔊).spinEuler h = (r : ℂ) • h := by
  obtain ⟨⟨⟨hom, hL⟩, hE⟩, hP, hβ⟩ := hh
  exact ⟨hom, hL, by rw [hPolyDW_sympE]; exact hE, hP, Module.End.mem_eigenspace_iff.1 hβ⟩

private theorem H1_apply {r : ℕ} {a c : ℕ} {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) :
    ((hPolyDW 𝔊).hEuler + (hPolyDW 𝔊).hEulerDagger + (2 * p : ℂ) • 1) h =
      ((a : ℂ) + c + 2 * p) • h := by
  have hom := (ospHarmCell_props hh).1
  rw [LinearMap.add_apply, LinearMap.add_apply, hEuler_hPolyDW_of_mem 𝔊 hom,
    hEulerDagger_hPolyDW_of_mem 𝔊 hom]
  simp only [Int.cast_natCast, LinearMap.smul_apply, one_apply_eq_self]
  module

private theorem H2_apply {r : ℕ} {a c : ℕ} {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) :
    ((hPolyDW 𝔊).hEulerDagger - (hPolyDW 𝔊).hEuler) h = ((c : ℂ) - a) • h := by
  have hom := (ospHarmCell_props hh).1
  rw [LinearMap.sub_apply, hEuler_hPolyDW_of_mem 𝔊 hom, hEulerDagger_hPolyDW_of_mem 𝔊 hom]
  simp only [Int.cast_natCast]
  exact (sub_smul _ _ _).symm

private theorem H3_apply {r : ℕ} {a c : ℕ} {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) :
    ((hPolyDW 𝔊).spinEuler - (p : ℂ) • 1) h = ((r : ℂ) - p) • h := by
  rw [LinearMap.sub_apply, (ospHarmCell_props hh).2.2.2.2, LinearMap.smul_apply,
    one_apply_eq_self]
  exact (sub_smul _ _ _).symm

section Skew

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

omit hG in
include b in
/-- **`𝓔†^{a−b+1}` kills `H^S_{a,b} ⊗ 𝕊^r_r`.** -/
theorem sympEDagger_pow_apply_eq_zero {r a c : ℕ} (hac : c ≤ a) {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) : ((hPolyDW 𝔊).sympEDagger ^ (a - c + 1)) h = 0 :=
  (howeTriple₂ (𝔊 := 𝔊)).X_pow_eq_zero (hPolyFischerForm_sympEDagger 𝔊 b)
    (fun v h => hPolyFischerForm_self_eq_zero b h) (H2_apply hh)
    (ospHarmCell_props hh).2.2.1 (by push_cast [Nat.cast_sub hac]; ring)

/-- **`Q^{p−r+1}` kills `H^S_{a,b} ⊗ 𝕊^r_r`.** -/
theorem sympQ_pow_apply_eq_zero {r a c : ℕ} (hr : r ≤ p) {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) : ((hPolyDW 𝔊).wittPair.sympQ ^ (p - r + 1)) h = 0 :=
  (howeTriple₃ (𝔊 := 𝔊)).X_pow_eq_zero (hPolyFischerForm_sympQ 𝔊 b hG)
    (fun v h => hPolyFischerForm_self_eq_zero b h) (H3_apply hh)
    (ospHarmCell_props hh).2.2.2.1 (by push_cast [Nat.cast_sub hr]; ring)

/-- **`H^S_{a,b} ⊗ 𝕊^r_r = 0` for `a < b` or `r > p`.** -/
theorem ospHarmCell_eq_bot {r a c : ℕ} (h : a < c ∨ p < r) : ospHarmCell 𝔊 r a c = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℂ).2 ?_
  rcases h with h | h
  · exact (howeTriple₂ (𝔊 := 𝔊)).eq_zero_of_pos (hPolyFischerForm_sympEDagger 𝔊 b)
      (hPolyFischerForm_self_eq_ofReal b) (fun v h => hPolyFischerForm_self_eq_zero b h)
      (H2_apply hx) (ospHarmCell_props hx).2.2.1
      (cast_sub_pos h)
  · exact (howeTriple₃ (𝔊 := 𝔊)).eq_zero_of_pos (hPolyFischerForm_sympQ 𝔊 b hG)
      (hPolyFischerForm_self_eq_ofReal b) (fun v h => hPolyFischerForm_self_eq_zero b h)
      (H3_apply hx) (ospHarmCell_props hx).2.2.2.1
      (cast_sub_pos h)

omit hG in
/-- **`|z|^{2ℓ}Qʲ𝓔†ᵗ` is injective on `H^S_{a,b} ⊗ 𝕊^r_r`** for `t ≤ a − b`, `r + j ≤ p`. -/
theorem howeOp_injOn (hp : 0 < p) {r a c t j ℓ : ℕ} (ht : t ≤ a - c) (hj : r + j ≤ p)
    {h : HPoly A (p + p)} (hh : h ∈ ospHarmCell 𝔊 r a c) (h0 : howeOp 𝔊 t j ℓ h = 0) :
    h = 0 := by
  obtain ⟨cNQ, cNEd, cQEd, cLQ, cLEd, cPN, cPEd, -, -, c1Q, c1Ed, c3Ed⟩ :=
    howe_commute (𝔊 := 𝔊)
  obtain ⟨-, hL, hE, hP, -⟩ := ospHarmCell_props hh
  set w₂ := ((hPolyDW 𝔊).sympEDagger ^ t) h
  set w₃ := ((hPolyDW 𝔊).wittPair.sympQ ^ j) w₂
  have h3 : w₃ = 0 := by
    refine (howeTriple₁ (𝔊 := 𝔊)).eq_zero_of_X_pow (c := (a : ℂ) + c + 2 * p) (l := ℓ) ?_ ?_
      (fun i _ => ?_) ?_
    · rw [apply_comm (c1Q.pow_right j), apply_comm (c1Ed.pow_right t), H1_apply hh, map_smul,
        map_smul]
    · rw [LinearMap.smul_apply, apply_comm (cLQ.pow_right j), apply_comm (cLEd.pow_right t), hL,
        map_zero, map_zero, smul_zero]
    · have : (0 : ℝ) < (a : ℝ) + c + 2 * p + i := by positivity
      intro e
      have e' : ((a : ℂ) + c + 2 * p + i) = (((a : ℝ) + c + 2 * p + i : ℝ) : ℂ) := by
        push_cast; ring
      rw [e', Complex.ofReal_eq_zero] at e
      linarith
    · simpa [howeOp, mul_apply_eq_comp] using h0
  have h2 : w₂ = 0 := by
    refine (howeTriple₃ (𝔊 := 𝔊)).eq_zero_of_X_pow (l := j) (c := (r : ℂ) - p) ?_ ?_
      (fun i hi => ?_) h3
    · rw [apply_comm (c3Ed.pow_right t), H3_apply hh, map_smul]
    · rw [apply_comm (cPEd.pow_right t), hP, map_zero]
    · have : ((r : ℤ) - p + i : ℤ) ≠ 0 := by omega
      exact_mod_cast this
  refine (howeTriple₂ (𝔊 := 𝔊)).eq_zero_of_X_pow (l := t) (c := (c : ℂ) - a) (H2_apply hh) hE
    (fun i hi => ?_) h2
  have : ((c : ℤ) - a + i : ℤ) ≠ 0 := by omega
  exact_mod_cast this

/-! ## The blocks of (7) -/

variable (𝔊) in
/-- **The block `|z|^{2ℓ}Qʲ𝓔†ᵗ(H^S_{a,b} ⊗ 𝕊^r_r)` of [BDeSELS18, (7)]**, `0` off the range
`b ≤ a`, `t ≤ a − b`, `r + j ≤ p`. -/
def howeBlock (r a c t j ℓ : ℕ) : Submodule ℂ (HPoly A (p + p)) :=
  if c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p then (ospHarmCell 𝔊 r a c).map (howeOp 𝔊 t j ℓ) else ⊥

omit hG in
private theorem howeOp_eq (t j ℓ : ℕ) (x : HPoly A (p + p)) :
    howeOp 𝔊 t j ℓ x = ((hPolyDW 𝔊).hNormSq ^ ℓ) (((hPolyDW 𝔊).wittPair.sympQ ^ j)
      (((hPolyDW 𝔊).sympEDagger ^ t) x)) := rfl

omit hG in
/-- The grade of `|z|^{2ℓ}Qʲ𝓔†ᵗ h`. -/
theorem howeOp_mem_hPolyGrade {r a c t j ℓ : ℕ} {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) :
    howeOp 𝔊 t j ℓ h ∈ hPolyGrade 𝔊 ((a : ℤ) - t + ℓ) ((c : ℤ) + t + ℓ) ((r : ℤ) + 2 * j) := by
  have pw : ∀ (i : Fin 7) (n : ℕ) {a' c' r' : ℤ} {x : HPoly A (p + p)},
      x ∈ hPolyGrade 𝔊 a' c' r' → (raiseOp 𝔊 i ^ n) x ∈ hPolyGrade 𝔊
        (a' + n * (raiseShift i).1) (c' + n * (raiseShift i).2.1)
        (r' + n * (raiseShift i).2.2) := by
    intro i n
    induction n with
    | zero => intro a' c' r' x hx; simpa using hx
    | succ n ih =>
      intro a' c' r' x hx
      obtain ⟨h1, h2, h3⟩ := raiseOp_comm (𝔊 := 𝔊) i
      have := apply_mem_hPolyGrade h1 h2 h3 (ih hx)
      rw [pow_succ', mul_apply_eq_comp]
      convert this using 2 <;> push_cast <;> ring
  have h0 := ospHarmCell_le_hPolyGrade r a c hh
  have h1 := pw 4 t h0
  have h2 := pw 5 j h1
  have h3 := pw 6 ℓ h2
  simp only [raiseOp, raiseShift, Matrix.cons_val, Fin.isValue] at h1 h2 h3
  rw [howeOp_eq]
  convert h3 using 2 <;> ring

omit hG in
private theorem howe_kill {r a c t j ℓ : ℕ} {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) :
    (∀ m, ℓ < m → (((4 : ℂ)⁻¹ • (hPolyDW 𝔊).laplacian) ^ m) (howeOp 𝔊 t j ℓ h) = 0) ∧
      (∀ m, j < m → ((hPolyDW 𝔊).wittPair.sympP ^ m) (howeOp 𝔊 t j ℓ h) = 0) ∧
      (∀ m, t < m → ((hPolyDW 𝔊).sympE ^ m) (howeOp 𝔊 t j ℓ h) = 0) := by
  obtain ⟨-, -, -, cLQ, cLEd, cPN, cPEd, cEN, cEQ, c1Q, c1Ed, c3Ed⟩ := howe_commute (𝔊 := 𝔊)
  obtain ⟨-, hL, hE, hP, -⟩ := ospHarmCell_props hh
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · have hY : (4 : ℂ)⁻¹ • (hPolyDW 𝔊).laplacian =
        (-1 : ℂ) • ((-(4 : ℂ)⁻¹) • (hPolyDW 𝔊).laplacian) := by
      rw [smul_smul]; norm_num
    rw [hY, smul_pow, LinearMap.smul_apply, howeOp_eq,
      (howeTriple₁ (𝔊 := 𝔊)).Y_pow_X_pow_eq_zero (c := (a : ℂ) + c + 2 * p) ?_ ?_ hm, smul_zero]
    · rw [apply_comm (c1Q.pow_right j), apply_comm (c1Ed.pow_right t), H1_apply hh, map_smul,
        map_smul]
    · rw [LinearMap.smul_apply, apply_comm (cLQ.pow_right j), apply_comm (cLEd.pow_right t), hL,
        map_zero, map_zero, smul_zero]
  · rw [howeOp_eq, apply_comm (cPN.pow_pow m ℓ),
      (howeTriple₃ (𝔊 := 𝔊)).Y_pow_X_pow_eq_zero (c := (r : ℂ) - p) ?_ ?_ hm, map_zero]
    · rw [apply_comm (c3Ed.pow_right t), H3_apply hh, map_smul]
    · rw [apply_comm (cPEd.pow_right t), hP, map_zero]
  · rw [howeOp_eq, apply_comm (cEN.pow_pow m ℓ), apply_comm (cEQ.pow_pow m j),
      (howeTriple₂ (𝔊 := 𝔊)).Y_pow_X_pow_eq_zero (H2_apply hh) hE hm, map_zero, map_zero]

/-- The lexicographically smaller block is orthogonal to the larger one. -/
private theorem howe_orth_lt {r a c t j ℓ t' j' ℓ' : ℕ} {h h' : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c)
    (hlt : ℓ < ℓ' ∨ (ℓ = ℓ' ∧ (j < j' ∨ (j = j' ∧ t < t')))) :
    hPolyFischerForm b (howeOp 𝔊 t j ℓ h) (howeOp 𝔊 t' j' ℓ' h') = 0 := by
  obtain ⟨cNQ, cNEd, cQEd, -, -, -, -, -, -, -, -, -⟩ := howe_commute (𝔊 := 𝔊)
  obtain ⟨kL, kP, kE⟩ := howe_kill hh (t := t) (j := j) (ℓ := ℓ)
  have conj := hPolyFischerForm_conj (n := p + p) b
  rcases hlt with hl | ⟨rfl, hj | ⟨rfl, ht⟩⟩
  · rw [howeOp_eq t' j' ℓ', form_pow_right_eq conj (hPolyFischerForm_hNormSq 𝔊 b), kL ℓ' hl,
      map_zero, LinearMap.zero_apply]
  · have e : howeOp 𝔊 t' j' ℓ h' = ((hPolyDW 𝔊).wittPair.sympQ ^ j')
        (((hPolyDW 𝔊).hNormSq ^ ℓ) (((hPolyDW 𝔊).sympEDagger ^ t') h')) := by
      rw [howeOp_eq, apply_comm (cNQ.pow_pow ℓ j')]
    rw [e, form_pow_right_eq conj (hPolyFischerForm_sympQ 𝔊 b hG), kP j' hj, map_zero,
      LinearMap.zero_apply]
  · have e : howeOp 𝔊 t' j ℓ h' = ((hPolyDW 𝔊).sympEDagger ^ t')
        (((hPolyDW 𝔊).hNormSq ^ ℓ) (((hPolyDW 𝔊).wittPair.sympQ ^ j) h')) := by
      rw [howeOp_eq, apply_comm (cQEd.pow_pow j t'), apply_comm (cNEd.pow_pow ℓ t')]
    rw [e, form_pow_right_eq conj (hPolyFischerForm_sympEDagger 𝔊 b), kE t' ht, map_zero,
      LinearMap.zero_apply]

/-- **The blocks are Fischer orthogonal**: `|z|^{2ℓ}Qʲ𝓔†ᵗ h ⊥ |z|^{2ℓ'}Q^{j'}𝓔†^{t'} h'` for
`h ∈ H^S_{a,b} ⊗ 𝕊^r_r`, `h' ∈ H^S_{a',b'} ⊗ 𝕊^{r'}_{r'}` and different indices. -/
theorem howeBlock_orthogonal {r a c t j ℓ r' a' c' t' j' ℓ' : ℕ}
    (hne : (r, a, c, t, j, ℓ) ≠ (r', a', c', t', j', ℓ')) {h h' : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) (hh' : h' ∈ ospHarmCell 𝔊 r' a' c') :
    hPolyFischerForm b (howeOp 𝔊 t j ℓ h) (howeOp 𝔊 t' j' ℓ' h') = 0 := by
  by_cases hs : t = t' ∧ j = j' ∧ ℓ = ℓ'
  · obtain ⟨rfl, rfl, rfl⟩ := hs
    refine hPolyFischerForm_hPolyGrade_eq_zero b hG ?_ (howeOp_mem_hPolyGrade hh)
      (howeOp_mem_hPolyGrade hh')
    intro e
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    exact hne (by rw [show r = r' by omega, show a = a' by omega, show c = c' by omega])
  · rcases (by omega : (ℓ < ℓ' ∨ (ℓ = ℓ' ∧ (j < j' ∨ (j = j' ∧ t < t')))) ∨
        (ℓ' < ℓ ∨ (ℓ' = ℓ ∧ (j' < j ∨ (j' = j ∧ t' < t))))) with hlt | hlt
    · exact howe_orth_lt b hG hh hlt
    · rw [← hPolyFischerForm_conj, howe_orth_lt b hG hh' hlt, map_zero]

/-- **[BDeSELS18, (7)], the directness**: the blocks are independent. -/
theorem iSupIndep_howeBlock :
    iSupIndep fun x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  refine iSupIndep_of_orthogonal (hPolyFischerForm b)
    (fun v h => hPolyFischerForm_self_eq_zero b h) _ fun x y hxy u hu w hw => ?_
  obtain ⟨r, a, c, t, j, ℓ⟩ := x
  obtain ⟨r', a', c', t', j', ℓ'⟩ := y
  simp only [howeBlock] at hu hw
  split_ifs at hu hw
  · obtain ⟨h, hh, rfl⟩ := hu
    obtain ⟨h', hh', rfl⟩ := hw
    exact howeBlock_orthogonal b hG hxy hh hh'
  all_goals first
    | rw [(Submodule.mem_bot ℂ).1 hu, map_zero, LinearMap.zero_apply]
    | rw [(Submodule.mem_bot ℂ).1 hw, map_zero]

omit hG in
private theorem mul_howeOp (t j ℓ : ℕ) :
    (hPolyDW 𝔊).hNormSq * howeOp 𝔊 t j ℓ = howeOp 𝔊 t j (ℓ + 1) ∧
      (hPolyDW 𝔊).wittPair.sympQ * howeOp 𝔊 t j ℓ = howeOp 𝔊 t (j + 1) ℓ ∧
      (hPolyDW 𝔊).sympEDagger * howeOp 𝔊 t j ℓ = howeOp 𝔊 (t + 1) j ℓ := by
  obtain ⟨cNQ, cNEd, cQEd, -, -, -, -, -, -, -, -, -⟩ := howe_commute (𝔊 := 𝔊)
  refine ⟨?_, ?_, ?_⟩ <;> simp only [howeOp]
  · rw [← mul_assoc, ← mul_assoc, ← pow_succ']
  · rw [← mul_assoc, ← mul_assoc, ← (cNQ.pow_left ℓ).eq, mul_assoc _ _ (_ ^ j), ← pow_succ']
  · have hc : Commute (hPolyDW 𝔊).sympEDagger
        ((hPolyDW 𝔊).hNormSq ^ ℓ * (hPolyDW 𝔊).wittPair.sympQ ^ j) :=
      ((cNEd.pow_left ℓ).mul_left (cQEd.pow_left j)).symm
    rw [← mul_assoc, hc.eq, mul_assoc, ← pow_succ']

/-- Every `|z|^{2ℓ}Qʲ𝓔†ᵗ h` lies in the sum of the blocks. -/
private theorem howeOp_mem_iSup {r a c : ℕ} (hac : c ≤ a) (hr : r ≤ p) {h : HPoly A (p + p)}
    (hh : h ∈ ospHarmCell 𝔊 r a c) (t j ℓ : ℕ) :
    howeOp 𝔊 t j ℓ h ∈ ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  obtain ⟨-, -, cQEd, -, -, -, -, -, -, -, -, -⟩ := howe_commute (𝔊 := 𝔊)
  by_cases ht : t ≤ a - c
  · by_cases hj : r + j ≤ p
    · refine Submodule.mem_iSup_of_mem (r, a, c, t, j, ℓ) ?_
      simp only [howeBlock, hac, ht, hj, and_self, ↓reduceIte]
      exact Submodule.mem_map_of_mem hh
    · have e : howeOp 𝔊 t j ℓ h = 0 := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + (p - r + 1) := ⟨j - (p - r + 1), by omega⟩
        rw [howeOp_eq, apply_comm (cQEd.pow_pow _ t), pow_add, mul_apply_eq_comp,
          sympQ_pow_apply_eq_zero b hG hr hh, map_zero, map_zero, map_zero]
      rw [e]; exact zero_mem _
  · have e : howeOp 𝔊 t j ℓ h = 0 := by
      obtain ⟨k, rfl⟩ : ∃ k, t = k + (a - c + 1) := ⟨t - (a - c + 1), by omega⟩
      rw [howeOp_eq, pow_add, mul_apply_eq_comp,
        sympEDagger_pow_apply_eq_zero b hac hh, map_zero, map_zero, map_zero]
    rw [e]; exact zero_mem _

/-- `H^S_{a,b} ⊗ 𝕊^r_r` lies in the sum of the blocks. -/
private theorem ospHarmCell_le_iSup (r a c : ℕ) :
    ospHarmCell 𝔊 r a c ≤ ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  by_cases h : c ≤ a ∧ r ≤ p
  · intro x hx
    simpa [howeOp] using howeOp_mem_iSup b hG h.1 h.2 hx 0 0 0
  · rw [ospHarmCell_eq_bot b hG (by omega)]; exact bot_le

/-- The sum of the blocks is stable under `|z|²`, `Q` and `𝓔†`. -/
private theorem raise_mem_iSup (i : Fin 3) {y : HPoly A (p + p)}
    (hy : y ∈ ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) :
    raiseOp 𝔊 ⟨i + 4, by omega⟩ y ∈ ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  induction hy using Submodule.iSup_induction' with
  | mem x y hy =>
    obtain ⟨r, a, c, t, j, ℓ⟩ := x
    simp only [howeBlock] at hy
    split_ifs at hy with hin
    · obtain ⟨h, hh, rfl⟩ := hy
      obtain ⟨eN, eQ, eE⟩ := mul_howeOp (𝔊 := 𝔊) t j ℓ
      have hr : r ≤ p := by omega
      rw [← mul_apply_eq_comp]
      match i with
      | 0 =>
        change ((hPolyDW 𝔊).sympEDagger * howeOp 𝔊 t j ℓ) h ∈ _
        rw [eE]; exact howeOp_mem_iSup b hG hin.1 hr hh _ _ _
      | 1 =>
        change ((hPolyDW 𝔊).wittPair.sympQ * howeOp 𝔊 t j ℓ) h ∈ _
        rw [eQ]; exact howeOp_mem_iSup b hG hin.1 hr hh _ _ _
      | 2 =>
        change ((hPolyDW 𝔊).hNormSq * howeOp 𝔊 t j ℓ) h ∈ _
        rw [eN]; exact howeOp_mem_iSup b hG hin.1 hr hh _ _ _
    · rw [(Submodule.mem_bot ℂ).1 hy, map_zero]; exact zero_mem _
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- **Every grade lies in the sum of the blocks**, by induction over `(a + b, b, r)` with the
Fischer decomposition for the adjoint pairs `(𝓔†, 𝓔)`, `(Q, P)`, `(|z|², Δ/4)`. -/
theorem hPolyGrade_le_iSup_howeBlock [FiniteDimensional ℂ A] (a c r : ℕ) :
    hPolyGrade 𝔊 a c r ≤ ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  set M := ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
    howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2
  have ih : ∀ a' c' r' : ℕ, (a' + c' < a + c ∨ (a' + c' = a + c ∧ (c' < c ∨ (c' = c ∧ r' < r))))
      → hPolyGrade 𝔊 a' c' r' ≤ M := fun a' c' r' _ => hPolyGrade_le_iSup_howeBlock a' c' r'
  have recZ : ∀ a' c' r' : ℤ, (a' + c' < a + c ∨ (a' + c' = a + c ∧ (c' < c ∨ (c' = c ∧ r' < r))))
      → hPolyGrade 𝔊 a' c' r' ≤ M := fun a' c' r' h => by
    by_cases hneg : a' < 0 ∨ c' < 0 ∨ r' < 0
    · rw [hPolyGrade_eq_bot hneg]; exact bot_le
    · push Not at hneg
      obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le hneg.1
      obtain ⟨c', rfl⟩ := Int.eq_ofNat_of_zero_le hneg.2.1
      obtain ⟨r', rfl⟩ := Int.eq_ofNat_of_zero_le hneg.2.2
      exact ih a' c' r' (by omega)
  set U := hPolyGrade 𝔊 a c r
  let idx : Fin 3 → Fin 7 := fun i => ⟨i + 4, by omega⟩
  let W : Fin 3 → Submodule ℂ (HPoly A (p + p)) := fun i =>
    hPolyGrade 𝔊 (a - (raiseShift (idx i)).1) (c - (raiseShift (idx i)).2.1)
      (r - (raiseShift (idx i)).2.2)
  have hW : ∀ i, W i ≤ M := fun i => recZ _ _ _ (by
    fin_cases i <;> simp only [idx, raiseShift, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, zero_add,
      Nat.reduceAdd] <;> omega)
  have : FiniteDimensional ℂ U := Submodule.finiteDimensional_of_le inf_le_left
  have : ∀ i, FiniteDimensional ℂ (W i) := fun i => Submodule.finiteDimensional_of_le inf_le_left
  have key := sup_ker_iSup_map_adjoint_eq (hPolyFischerForm b) (hPolyFischerForm_conj b)
    (hPolyFischerForm_self_eq_ofReal b) (fun v h => hPolyFischerForm_self_eq_zero b h)
    (fun i => lowerOp 𝔊 (idx i)) (fun i => raiseOp 𝔊 (idx i)) U W
    (fun i => raise_adjoint b hG (idx i))
    (fun i v hv => by
      obtain ⟨h1, h2, h3⟩ := raiseOp_comm (𝔊 := 𝔊) (idx i)
      have := apply_mem_hPolyGrade
        (comm_of_adjoint b (hPolyFischerForm_hEuler b) (raise_adjoint b hG (idx i)) h1)
        (comm_of_adjoint b (hPolyFischerForm_hEulerDagger b) (raise_adjoint b hG (idx i)) h2)
        (comm_of_adjoint b (hPolyFischerForm_spinEuler b hG) (raise_adjoint b hG (idx i)) h3) hv
      simpa [W, sub_eq_add_neg] using this)
    (fun i w hw => by
      obtain ⟨h1, h2, h3⟩ := raiseOp_comm (𝔊 := 𝔊) (idx i)
      simpa only [sub_add_cancel] using apply_mem_hPolyGrade h1 h2 h3 hw)
  intro x hx
  rw [← key] at hx
  obtain ⟨k, hk, m, hm, rfl⟩ := Submodule.mem_sup.1 hx
  refine add_mem (ospHarmCell_le_iSup b hG r a c ?_) ?_
  · obtain ⟨⟨hhom, hβ⟩, hker⟩ := hk
    replace hker : ∀ i, lowerOp 𝔊 (idx i) k = 0 := fun i =>
      LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hker i)
    have h0 := hker 0; have h1 := hker 1; have h2 := hker 2
    simp only [lowerOp, idx, Fin.isValue, Matrix.cons_val, Fin.val_zero, Fin.val_one,
      Fin.val_two, zero_add, Nat.reduceAdd, Fin.reduceFinMk] at h0 h1 h2
    rw [LinearMap.smul_apply, smul_eq_zero] at h2
    replace h2 := h2.resolve_left (by norm_num)
    rw [hPolyDW_sympE] at h0
    exact ⟨⟨⟨hhom, h2⟩, h0⟩, h1, hβ⟩
  · refine (iSup_le fun i => Submodule.map_le_iff_le_comap.2 fun w hw => ?_) hm
    exact raise_mem_iSup b hG i (hW i hw)
termination_by (a + c, c, r)
decreasing_by
  rename_i h; simp only [Prod.lex_def]; omega

/-- **[BDeSELS18, (7)]**: the `A`-valued polynomials are the sum of the blocks
`|z|^{2ℓ}Qʲ𝓔†ᵗ(H^S_{a,b} ⊗ 𝕊^r_r)`; with `iSupIndep_howeBlock`, their direct sum. In particular
`⨆ⱼ Qʲ(ker P ∩ 𝕊^r) = ⊤` holds without hypothesis. -/
theorem iSup_howeBlock [FiniteDimensional ℂ A] :
    ⨆ x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ,
      howeBlock 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 = ⊤ := by
  refine eq_top_iff.2 ?_
  rw [← iSup_hPolyHom (A := A) (n := p + p)]
  refine iSup_le fun ac => ?_
  refine (eq_iSup_inf_eigenspace (hPolyDW 𝔊).spinEuler (Finset.range (p + p + 1))
    (fun i : ℕ => (i : ℂ)) (injOn_natCast_range _) (hPolyDW 𝔊).aeval_spinEuler_nodal
    (U := hPolyHom A (p + p) ac.1 ac.2) fun _ hv => spinEuler_mem_hPolyHom 𝔊 hv).le.trans
    (iSup₂_le fun r _ => ?_)
  refine le_trans (le_of_eq ?_) (hPolyGrade_le_iSup_howeBlock b hG ac.1 ac.2 r)
  simp [hPolyGrade]

omit hG in
private theorem pow_polyOp_mem_cellPolyShift (T : Module.End ℂ (HZPoly (p + p))) (r k n : ℕ)
    {x : HPoly A (p + p)} (hx : x ∈ cellPolyShift 𝔊 r k) :
    (hzPolyOp A T ^ n) x ∈ cellPolyShift 𝔊 r k := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact polyOp_mem_cellPolyShift 𝔊 T r k ih

/-- **The value decomposition `⨆ Qʲ(ker P ∩ 𝕊^r) = ⊤`**, from (7): no hypothesis on `A` beyond a
basis with skew generators. -/
theorem iSup_cellPolyShift_eq_top [FiniteDimensional ℂ A] :
    ⨆ x : ℕ × ℕ, cellPolyShift 𝔊 x.1 x.2 = ⊤ := by
  obtain ⟨-, -, cQEd, -, -, -, -, -, -, -, -, -⟩ := howe_commute (𝔊 := 𝔊)
  refine eq_top_iff.2 ((iSup_howeBlock b hG).symm.le.trans (iSup_le fun x => ?_))
  obtain ⟨r, a, c, t, j, ℓ⟩ := x
  simp only [howeBlock]
  split_ifs
  · rintro _ ⟨h, hh, rfl⟩
    refine Submodule.mem_iSup_of_mem (r, j) ?_
    rw [howeOp_eq, apply_comm (cQEd.pow_pow j t), hNormSq_hPolyDW, hPolyDW_sympEDagger]
    exact pow_polyOp_mem_cellPolyShift _ r j ℓ
      (pow_polyOp_mem_cellPolyShift _ r j t ⟨h, hh.2, rfl⟩)
  · exact bot_le

/-! ## Theorem 4 -/

omit hG in
/-- The corrected components lie in `H^S_{a,b} ⊗ 𝕊^r_r`. -/
theorem ospSummandCorr_le_ospHarmCell (hp : 0 < p) {r a c : ℕ} (hr : r ≤ p) (hac : c ≤ a)
    (α : Fin 16) : ospSummandCorr 𝔊 r a c α ≤ ospHarmCell 𝔊 r a c := by
  unfold ospSummandCorr
  split_ifs
  · exact bot_le
  · unfold ospSummand; split_ifs with h0
    exacts [Submodule.map_le_iff_le_comap.2 fun F hF => ospWordOp_mem_ospHarmCell hp hr hac α h0 hF,
      bot_le]

variable (𝔊) in
/-- **The summand `|z|^{2ℓ}Qʲ𝓔†ᵗ S^{r,α}_{a,b}` of [BDeSELS18, Theorem 4]**, `S^{r,6}_{a,b}` dropped
for the degenerate parameters, `0` off the range `b ≤ a`, `t ≤ a − b`, `r + j ≤ p`. -/
def howePiece (r a c : ℕ) (α : Fin 16) (t j ℓ : ℕ) : Submodule ℂ (HPoly A (p + p)) :=
  if c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p then (ospSummandCorr 𝔊 r a c α).map (howeOp 𝔊 t j ℓ)
  else ⊥

/-- **[BDeSELS18, Theorem 4], the spanning**: every `A`-valued polynomial is a sum of
`|z|^{2ℓ}Qʲ𝓔†ᵗ S^{r,α}_{a,b}`. -/
theorem iSup_howePiece [FiniteDimensional ℂ A] (hp : 0 < p) :
    ⨆ x : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ,
      howePiece 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 = ⊤ := by
  refine eq_top_iff.2 ((iSup_howeBlock b hG).symm.le.trans (iSup_le fun x => ?_))
  obtain ⟨r, a, c, t, j, ℓ⟩ := x
  simp only [howeBlock]
  split_ifs with hin
  · rw [← iSup_ospSummandCorr_eq b hG hp (by omega : r ≤ p) hin.1, Submodule.map_iSup]
    refine iSup_le fun α => le_iSup_of_le (r, a, c, α, t, j, ℓ) ?_
    simp only [howePiece, hin, and_self, ↓reduceIte, le_refl]
  · exact bot_le

end Skew

/-- `T(N k)` is independent when `N` is and `T` is injective on a subspace containing every
`N k`. -/
theorem iSupIndep_map_of_injOn {V : Type*} [AddCommGroup V] [Module ℂ V] {κ : Type*}
    {N : κ → Submodule ℂ V} (hN : iSupIndep N) {U : Submodule ℂ V} (hle : ∀ k, N k ≤ U)
    {T : Module.End ℂ V} (hinj : ∀ x ∈ U, T x = 0 → x = 0) :
    iSupIndep fun k => (N k).map T := by
  have e : ∀ k, ((N k).comap U.subtype).map U.subtype = N k := fun k => by
    rw [Submodule.map_comap_subtype, inf_eq_right.2 (hle k)]
  have h1 : iSupIndep fun k => (N k).comap U.subtype :=
    iSupIndep_of_iSupIndep_map U.subtype U.injective_subtype (by simpa only [e] using hN)
  have hi : Function.Injective (T ∘ₗ U.subtype) := fun x y hxy => by
    have := hinj (x - y : U) (x - y).2 (by simpa [sub_eq_zero] using hxy)
    exact sub_eq_zero.1 (Subtype.ext (by simpa using this))
  convert LinearMap.iSupIndep_map _ hi h1 using 2 with k
  rw [Submodule.map_comp, e]

section Skew'

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))

include hG

/-- **[BDeSELS18, Theorem 4], the directness**: the summands `|z|^{2ℓ}Qʲ𝓔†ᵗ S^{r,α}_{a,b}` are
independent. -/
theorem iSupIndep_howePiece (hp : 0 < p) :
    iSupIndep fun x : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ =>
      howePiece 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2 := by
  let g : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
    fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2.2.1, x.2.2.2.2.2.1, x.2.2.2.2.2.2)
  refine iSupIndep_of_fiber g (iSupIndep_howeBlock b hG) (fun x => ?_) fun k => ?_
  · obtain ⟨r, a, c, α, t, j, ℓ⟩ := x
    simp only [howePiece, howeBlock, g]
    split_ifs with hin
    · exact Submodule.map_mono (ospSummandCorr_le_ospHarmCell hp (by omega) hin.1 α)
    · exact bot_le
  · obtain ⟨r, a, c, t, j, ℓ⟩ := k
    let F : Fin 16 → Submodule ℂ (HPoly A (p + p)) := fun α => howePiece 𝔊 r a c α t j ℓ
    have hF : iSupIndep F := by
      by_cases hin : c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p
      · simp only [F, howePiece, hin, and_self, ↓reduceIte]
        exact iSupIndep_map_of_injOn (iSupIndep_ospSummandCorr b hG hp (by omega) hin.1)
          (ospSummandCorr_le_ospHarmCell hp (by omega) hin.1)
          fun x hx h0 => howeOp_injOn hp hin.2.1 hin.2.2 hx h0
      · simp only [F, howePiece, hin, ↓reduceIte]
        exact fun _ => disjoint_bot_left
    have hinj : Function.Injective fun i : {i // g i = (r, a, c, t, j, ℓ)} => i.1.2.2.2.1 := by
      rintro ⟨⟨r₁, a₁, c₁, α₁, t₁, j₁, ℓ₁⟩, h₁⟩ ⟨⟨r₂, a₂, c₂, α₂, t₂, j₂, ℓ₂⟩, h₂⟩ e
      simp only [g, Prod.mk.injEq] at h₁ h₂ e
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₁
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₂
      subst e; rfl
    convert hF.comp hinj using 1
    funext ⟨⟨r₁, a₁, c₁, α₁, t₁, j₁, ℓ₁⟩, h₁⟩
    simp only [g, Prod.mk.injEq] at h₁
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h₁
    rfl

end Skew'

/-- **The summand in the paper's form**: `|z|^{2ℓ}Qʲ𝓔†ᵗ S^{r,α}_{a,b}` as the image of
`S^{r,α}_{a,b}` under `𝓔†ᵗ`, then `Qʲ`, then `|z|^{2ℓ}`. -/
theorem howePiece_eq (r a c : ℕ) (α : Fin 16) (t j ℓ : ℕ) :
    howePiece 𝔊 r a c α t j ℓ = if c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p then
      (((ospSummandCorr 𝔊 r a c α).map (hzPolyOp A (sympEDagger p) ^ t)).map
        ((hPolyDW 𝔊).wittPair.sympQ ^ j)).map ((hPolyDW 𝔊).hNormSq ^ ℓ) else ⊥ := by
  simp only [howePiece, howeOp, Module.End.mul_eq_comp, Submodule.map_comp, hPolyDW_sympEDagger]


/-- **The summand in [BDeSELS16]'s form**: `|z|^{2ℓ}Qʲ𝓔†ᵗ` of the image of `S^{r+δr}_{a+δa,b+δb}`
under the embedding factor, `0` off the range and for `α = 6` at the degenerate parameters. -/
theorem howePiece_eq_cellS (r a c : ℕ) (α : Fin 16) (t j ℓ : ℕ) :
    howePiece 𝔊 r a c α t j ℓ =
      if c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p ∧ 0 ≤ (r : ℤ) + (ospShift α).1 ∧
          ¬(α = 6 ∧ OspDegenerate p r a c) then
        ((((ospCellS 𝔊 ((r : ℤ) + (ospShift α).1).toNat ((a : ℤ) + (ospShift α).2.1)
          ((c : ℤ) + (ospShift α).2.2)).map
          (if α = 0 then 1 else (hPolyDW 𝔊).ospWordExpr (α : ℕ) (a : ℂ) (c : ℂ) (r : ℂ))).map
            (hzPolyOp A (sympEDagger p) ^ t)).map ((hPolyDW 𝔊).wittPair.sympQ ^ j)).map
              ((hPolyDW 𝔊).hNormSq ^ ℓ)
      else ⊥ := by
  rw [howePiece_eq]
  unfold ospSummandCorr ospSummand ospWordOp
  by_cases h1 : c ≤ a ∧ t ≤ a - c ∧ r + j ≤ p <;> by_cases h2 : 0 ≤ (r : ℤ) + (ospShift α).1 <;>
    by_cases h3 : α = 6 ∧ OspDegenerate p r a c <;> simp [h1, h2, h3]

end Model

/-- [BDeSELS16, Theorem 4], corrected, in the form of its key file: the pieces given by the shifts
of Proposition 9 are `howePiece`. -/
theorem iSup_iSupIndep_howePiece_of_shift {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {p : ℕ} {𝔊 : CliffordGens A (p + p + (p + p))} {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (hp : 0 < p)
    (shift : Fin 16 → ℤ × ℤ × ℤ)
    (hshift : shift = ![(0, 0, 0), (1, -1, 0), (1, 0, -1), (-1, 0, -1), (-1, -1, 0),
      (0, -1, -1), (0, -1, -1), (2, -1, -1), (-2, -1, -1), (0, -2, 0), (0, 0, -2), (-1, -2, -1),
      (1, -1, -2), (1, -2, -1), (-1, -1, -2), (0, -2, -2)])
    (piece : ℕ × ℕ × ℕ × Fin 16 × ℕ × ℕ × ℕ → Submodule ℂ (HPoly A (p + p)))
    (hpiece : ∀ r a b α t j ℓ, piece (r, a, b, α, t, j, ℓ) =
      if b ≤ a ∧ t ≤ a - b ∧ r + j ≤ p ∧ 0 ≤ (r : ℤ) + (shift α).1 ∧
          ¬(α = 6 ∧ OspDegenerate p r a b) then
        ((((ospCellS 𝔊 ((r : ℤ) + (shift α).1).toNat ((a : ℤ) + (shift α).2.1)
          ((b : ℤ) + (shift α).2.2)).map
          (if α = 0 then 1 else (hPolyDW 𝔊).ospWordExpr (α : ℕ) (a : ℂ) (b : ℂ) (r : ℂ))).map
            (hzPolyOp A (sympEDagger p) ^ t)).map ((hPolyDW 𝔊).wittPair.sympQ ^ j)).map
              ((hPolyDW 𝔊).hNormSq ^ ℓ)
      else ⊥) :
    ⨆ x, piece x = ⊤ ∧ iSupIndep piece := by
  obtain rfl : piece = fun x => howePiece 𝔊 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1
    x.2.2.2.2.2.2 := by
    subst hshift; exact funext fun x => (hpiece ..).trans (howePiece_eq_cellS ..).symm
  exact ⟨iSup_howePiece b hG hp, iSupIndep_howePiece b hG hp⟩

end ClassicalAnalysis
