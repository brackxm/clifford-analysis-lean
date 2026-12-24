/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.SymplecticHarmonic
public import ClassicalAnalysis.Algebra.SymplecticWeylTwoRow

/-!
# The symplectic Fischer decompositions of `H_{a,b}(ℝ^{4p}; ℂ)`

[BDeSELS14b, §§4–5]. The splittings of the bihomogeneous harmonics are proved once for an
abstract **`𝔰𝔩(2)`-string with an adjoint pair** (`SlTwoAdjointString`): subspaces `V a b`
(`a, b ∈ ℤ`, `⊥` off the quadrant) of a space with a positive Hermitian form, an `𝔰𝔩(2)`-triple
`(H, X, Y)` with `Y` adjoint to `X`, `Y : V a b → V (a + 1) (b − 1)`, `X : V a b → V (a − 1) (b + 1)`
and `H = b − a` on `V a b`. Its mirror (`SlTwoAdjointString.dual`: `V b a`, `(−H, Y, X)`) gives the
statements with the roles of `X` and `Y` exchanged.

* `split`: `V a b = (V a b ∩ ker Y) ⊕ X V (a + 1) (b − 1)` (the kernel of an operator and the image
  of its adjoint);
* `X_eq_zero_imp`: `X` is injective on `V a b` for `a > b`, from
  `⟨Xf, Xf⟩ = ⟨Yf, Yf⟩ + (a − b)⟨f, f⟩` (`norm_X`);
* `Y_X_pow_succ_apply`: `Y X^{k+1} f = X^{k+1} Y f + (k + 1)(a − b − k) X^k f` on `V a b`;
* `iSup_low` and `iSupIndep_low`: for `b ≤ a`, `V a b = ⨁_{j ≤ b} X^j (V (a + j) (b − j) ∩ ker Y)`, the
  pieces orthogonal since `Y^k X^j` kills the lowest weight vectors for `k > j`;
* `Y_X_pow_low` and `bijOn_Y`: `Y X^j h = j(a − b + j + 1) X^{j−1} h`, so `Y` maps the `j`-th piece
  bijectively onto the `(j − 1)`-th of the same lowest weight space;
* `finrank_low`: `dim (V a b ∩ ker Y) = dim V a b − dim V (a + 1) (b − 1)` for `b ≤ a + 1`;
* `bijOn_X_pow_low`: `X^{a−b}` maps `V a b ∩ ker Y` bijectively onto `V b a ∩ ker X`;
* the Casimir `H² − 2H + 4XY` acts by `c² − 2c` on `X^j h`, `h` of lowest weight `c`, and by
  `c² + 2c` on `Y^j h`, `h` of highest weight `c` (`casimir_X_pow_low`, `casimir_Y_pow_high`), which
  separates the pieces (`le_of_iSup_eigen`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Module

namespace ClassicalAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The mirror of an `𝔰𝔩(2)`-triple: `(−H, Y, X)`. -/
theorem IsSlTwoTriple.neg_swap {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) :
    IsSlTwoTriple (-H) Y X where
  hx := by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h.hy, neg_smul,
    neg_neg]
  hy := by rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h.hx, neg_smul]
  xy := by rw [← h.xy, neg_sub]

/-- **Separation by eigenvalues**: if `P i` lies in the eigenspace of `T` for `μ i`, `μ` injective,
then the part of `⨆ P i` in the eigenspace for `μ j` is `P j`. -/
theorem le_of_iSup_eigen {ι : Type*} (T : Module.End ℂ M) (P : ι → Submodule ℂ M) (μ : ι → ℂ)
    (hμ : Function.Injective μ) (hP : ∀ i, P i ≤ T.eigenspace (μ i)) (j : ι) :
    (⨆ i, P i) ⊓ T.eigenspace (μ j) ≤ P j := by
  rintro v ⟨hv, hvj⟩
  rw [iSup_split_single P j] at hv
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 hv
  have hy' : y ∈ T.eigenspace (μ j) := by
    have := sub_mem hvj (hP j hx)
    rwa [add_sub_cancel_left] at this
  have hle : (⨆ (i) (_ : i ≠ j), P i) ≤ ⨆ (ν : ℂ) (_ : ν ≠ μ j), T.eigenspace ν :=
    iSup₂_le fun i hi => le_iSup₂_of_le (f := fun ν (_ : ν ≠ μ j) => T.eigenspace ν) (μ i)
      (hμ.ne hi) (hP i)
  have hy'' : y ∈ ⨆ (ν : ℂ) (_ : ν ≠ μ j), T.eigenspace ν := hle hy
  have h0 : y = 0 := (Submodule.disjoint_def.1 (Module.End.eigenspaces_iSupIndep T (μ j))) y hy'
    hy''
  rw [h0, add_zero]
  exact hx

/-- **An `𝔰𝔩(2)`-string with an adjoint pair**: subspaces `V a b` of a space with a positive
Hermitian form, an `𝔰𝔩(2)`-triple `(H, X, Y)` with `Y` adjoint to `X`, `Y` shifting the bidegree
by `(1, −1)`, `X` by `(−1, 1)`, and `H = b − a` on `V a b`. -/
structure SlTwoAdjointString (M : Type*) [AddCommGroup M] [Module ℂ M] where
  /-- The form. -/
  B : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ
  conj : ∀ v w, starRingEnd ℂ (B v w) = B w v
  nonneg : ∀ v, ∃ r : ℝ, 0 ≤ r ∧ B v v = r
  pos : ∀ v, B v v = 0 → v = 0
  /-- The graded pieces. -/
  V : ℤ → ℤ → Submodule ℂ M
  finite : ∀ a b, FiniteDimensional ℂ (V a b)
  V_neg_left : ∀ a b, a < 0 → V a b = ⊥
  V_neg_right : ∀ a b, b < 0 → V a b = ⊥
  /-- The triple. -/
  H : Module.End ℂ M
  /-- The raising operator. -/
  X : Module.End ℂ M
  /-- The lowering operator. -/
  Y : Module.End ℂ M
  triple : IsSlTwoTriple H X Y
  adj : ∀ f g, B (Y f) g = B f (X g)
  Y_mem : ∀ {a b f}, f ∈ V a b → Y f ∈ V (a + 1) (b - 1)
  X_mem : ∀ {a b f}, f ∈ V a b → X f ∈ V (a - 1) (b + 1)
  H_eig : ∀ {a b f}, f ∈ V a b → H f = ((b : ℂ) - a) • f

namespace SlTwoAdjointString

variable (S : SlTwoAdjointString M)

instance (a b : ℤ) : FiniteDimensional ℂ (S.V a b) := S.finite a b

/-- **The lowest weight vectors** `V a b ∩ ker Y`. -/
def low (a b : ℤ) : Submodule ℂ M := S.V a b ⊓ LinearMap.ker S.Y

/-- **The highest weight vectors** `V a b ∩ ker X`. -/
def high (a b : ℤ) : Submodule ℂ M := S.V a b ⊓ LinearMap.ker S.X

theorem adj' (f g : M) : S.B (S.X f) g = S.B f (S.Y g) := by
  rw [← S.conj, ← S.adj, S.conj]

/-- **The mirror string**: `V b a` with `(−H, Y, X)`. -/
def dual : SlTwoAdjointString M where
  B := S.B
  conj := S.conj
  nonneg := S.nonneg
  pos := S.pos
  V a b := S.V b a
  finite a b := S.finite b a
  V_neg_left a b h := S.V_neg_right b a h
  V_neg_right a b h := S.V_neg_left b a h
  H := -S.H
  X := S.Y
  Y := S.X
  triple := S.triple.neg_swap
  adj := S.adj'
  Y_mem hf := by simpa [add_comm] using S.X_mem hf
  X_mem hf := by simpa [add_comm] using S.Y_mem hf
  H_eig {a b f} hf := by
    rw [LinearMap.neg_apply, S.H_eig hf, ← neg_smul, neg_sub]

theorem dual_low (a b : ℤ) : S.dual.low a b = S.high b a := rfl

theorem dual_high (a b : ℤ) : S.dual.high a b = S.low b a := rfl

/-! ## The splitting -/

/-- **`V a b = (V a b ∩ ker Y) ⊕ X V (a + 1) (b − 1)`**. -/
theorem split (a b : ℤ) :
    S.low a b ⊔ (S.V (a + 1) (b - 1)).map S.X = S.V a b ∧
      Disjoint (S.low a b) ((S.V (a + 1) (b - 1)).map S.X) := by
  refine ⟨sup_ker_map_adjoint_eq S.B S.B S.Y S.X (S.V a b) (S.V (a + 1) (b - 1))
    (fun v _ h => S.pos v h) (fun v _ h => S.pos v h) (fun v _ w _ => S.adj v w)
    (fun v _ w _ => S.adj' w v) (fun _ hv => S.Y_mem hv) (fun _ hw => ?_),
    disjoint_ker_map_adjoint S.B S.B S.Y S.X (S.V a b) (S.V (a + 1) (b - 1))
      (fun v _ h => S.pos v h) (fun v _ w _ => S.adj' w v)⟩
  simpa using S.X_mem hw

/-! ## Injectivity -/

private theorem Y_X_apply (f : M) : S.Y (S.X f) = S.X (S.Y f) - S.H f := by
  have := LinearMap.congr_fun S.triple.xy f
  simp only [LinearMap.sub_apply, mul_apply_eq_comp] at this
  rw [← this]; abel

/-- `⟨Xf, Xf⟩ = ⟨Yf, Yf⟩ + (a − b)⟨f, f⟩` on `V a b`. -/
theorem norm_X {a b : ℤ} {f : M} (hf : f ∈ S.V a b) :
    S.B (S.X f) (S.X f) = S.B (S.Y f) (S.Y f) + ((a : ℂ) - b) * S.B f f := by
  rw [S.adj', Y_X_apply, map_sub, ← S.adj, S.H_eig hf, map_smul, smul_eq_mul]
  ring

/-- **`X` is injective on `V a b` for `b < a`.** -/
theorem X_eq_zero_imp {a b : ℤ} (hab : b < a) {f : M} (hf : f ∈ S.V a b) (h0 : S.X f = 0) :
    f = 0 := by
  have h := S.norm_X hf
  rw [h0, map_zero] at h
  obtain ⟨r, hr, hYr⟩ := S.nonneg (S.Y f)
  obtain ⟨s, hs, hfs⟩ := S.nonneg f
  rw [hYr, hfs] at h
  have h' : (0 : ℝ) = r + ((a : ℝ) - b) * s := by exact_mod_cast h
  have hab' : (0 : ℝ) < (a : ℝ) - b := by
    have : (b : ℝ) < a := by exact_mod_cast hab
    linarith
  have hs0 : s = 0 := by nlinarith
  exact S.pos f (by rw [hfs, hs0, Complex.ofReal_zero])

/-- **`Y` is injective on `V a b` for `a < b`.** -/
theorem Y_eq_zero_imp {a b : ℤ} (hab : a < b) {f : M} (hf : f ∈ S.V a b) (h0 : S.Y f = 0) :
    f = 0 :=
  S.dual.X_eq_zero_imp (a := b) (b := a) hab hf h0

/-- **`X^j` is injective on `V a b` for `b + 2j ≤ a + 1`.** -/
theorem X_pow_eq_zero_imp (j : ℕ) : ∀ {a b : ℤ}, b + 2 * j ≤ a + 1 → ∀ {f : M}, f ∈ S.V a b →
    (S.X ^ j) f = 0 → f = 0 := by
  induction j with
  | zero => intro a b _ f _ h; simpa using h
  | succ j ih =>
    intro a b hab f hf h0
    rw [pow_succ, mul_apply_eq_comp] at h0
    exact S.X_eq_zero_imp (by omega) hf (ih (by push_cast at hab ⊢; omega) (S.X_mem hf) h0)

/-! ## Lemma 6 -/

theorem H_X_pow_apply {a b : ℤ} {f : M} (hf : f ∈ S.V a b) (k : ℕ) :
    S.H ((S.X ^ k) f) = (((b : ℂ) - a) + 2 * k) • (S.X ^ k) f :=
  S.triple.H_X_pow (S.H_eig hf) k

/-- **`Y X^{k+1} f = X^{k+1} Y f + (k + 1)(a − b − k) X^k f`** on `V a b`. -/
theorem Y_X_pow_succ_apply {a b : ℤ} {f : M} (hf : f ∈ S.V a b) (k : ℕ) :
    S.Y ((S.X ^ (k + 1)) f) =
      (S.X ^ (k + 1)) (S.Y f) + (((k : ℂ) + 1) * ((a : ℂ) - b - k)) • (S.X ^ k) f := by
  induction k with
  | zero =>
    simp only [zero_add, pow_one, pow_zero, one_apply_eq_self, Y_X_apply, S.H_eig hf]
    push_cast
    module
  | succ k ih =>
    have e : ∀ g, S.X ((S.X ^ k) g) = (S.X ^ (k + 1)) g := fun g => by
      rw [pow_succ', mul_apply_eq_comp]
    have e' : ∀ g, S.X ((S.X ^ (k + 1)) g) = (S.X ^ (k + 1 + 1)) g := fun g => by
      rw [pow_succ' _ (k + 1), mul_apply_eq_comp]
    rw [← e', Y_X_apply, ih, map_add, map_smul, H_X_pow_apply S hf, e, e']
    push_cast
    module

theorem X_pow_mem {a b : ℤ} {f : M} (hf : f ∈ S.V a b) (j : ℕ) :
    (S.X ^ j) f ∈ S.V (a - j) (b + j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := S.X_mem ih
    push_cast
    rwa [sub_add_eq_sub_sub, ← add_assoc]

theorem Y_pow_mem {a b : ℤ} {f : M} (hf : f ∈ S.V a b) (j : ℕ) :
    (S.Y ^ j) f ∈ S.V (a + j) (b - j) :=
  S.dual.X_pow_mem (a := b) (b := a) hf j

theorem V_congr {a b a' b' : ℤ} (ha : a = a') (hb : b = b') : S.V a b = S.V a' b' := by
  subst ha hb; rfl

theorem low_congr {a b a' b' : ℤ} (ha : a = a') (hb : b = b') : S.low a b = S.low a' b' := by
  subst ha hb; rfl

/-- `⟨f, X^k g⟩ = ⟨Y^k f, g⟩`. -/
theorem B_X_pow (f g : M) (k : ℕ) : S.B f ((S.X ^ k) g) = S.B ((S.Y ^ k) f) g := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ← S.adj, ih, pow_succ, mul_apply_eq_comp]

/-- `Y^k X^j h = 0` for `h` of lowest weight and `k > j`. -/
theorem Y_pow_X_pow_low_of_lt {a b : ℤ} {h : M} (hh : h ∈ S.low a b) {j k : ℕ} (hjk : j < k) :
    (S.Y ^ k) ((S.X ^ j) h) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hjk
  have e := S.triple.Y_pow_X_pow_add (S.H_eig hh.1) hh.2 j 0
  rw [zero_add, pow_zero, one_apply_eq_self] at e
  rw [show j + m + 1 = m + 1 + j by omega, pow_add, mul_apply_eq_comp, e, map_smul, pow_succ, mul_apply_eq_comp, LinearMap.mem_ker.1 hh.2, map_zero,
    smul_zero]

/-! ## Corollary 2 -/

/-- The pieces `X^j (V (a + j) (b − j) ∩ ker Y)`, `j ≤ b`. -/
def piece (a : ℤ) (b : ℕ) (j : Fin (b + 1)) : Submodule ℂ M :=
  (S.low (a + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map (S.X ^ (j : ℕ))

theorem piece_le (a : ℤ) (b : ℕ) (j : Fin (b + 1)) : S.piece a b j ≤ S.V a b := by
  rintro _ ⟨h, hh, rfl⟩
  have := S.X_pow_mem hh.1 j
  rwa [add_sub_cancel_right, sub_add_cancel] at this

/-- **The spanning**: `V a b = ∑_{j ≤ b} X^j (V (a + j) (b − j) ∩ ker Y)`. -/
theorem iSup_piece (b : ℕ) : ∀ a : ℤ, ⨆ j, S.piece a b j = S.V a b := by
  induction b with
  | zero =>
    intro a
    refine le_antisymm (iSup_le (S.piece_le a 0)) ?_
    rw [← (S.split a ((0 : ℕ) : ℤ)).1, S.V_neg_right _ _ (by norm_num), Submodule.map_bot, sup_bot_eq]
    refine le_iSup_of_le 0 ?_
    simp [piece, Module.End.one_eq_id]
  | succ b ih =>
    intro a
    refine le_antisymm (iSup_le (S.piece_le a (b + 1))) ?_
    rw [← (S.split a ((b + 1 : ℕ) : ℤ)).1]
    refine sup_le (le_iSup_of_le 0 (by simp [piece, Module.End.one_eq_id])) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [show ((b + 1 : ℕ) : ℤ) - 1 = b by push_cast; ring, ← ih (a + 1)] at hy
    refine Submodule.iSup_induction _ (motive := fun y => S.X y ∈ ⨆ j, S.piece a (b + 1) j) hy
      (fun j y hy => ?_) (by rw [map_zero]; exact zero_mem _) (fun y y' hy hy' => by
        rw [map_add]; exact add_mem hy hy')
    obtain ⟨h, hh, rfl⟩ := hy
    refine Submodule.mem_iSup_of_mem j.succ ⟨h, ?_, ?_⟩
    · rw [S.low_congr (a' := a + 1 + (j : ℕ)) (b' := (b : ℤ) - (j : ℕ)) (by rw [Fin.val_succ]; push_cast; ring)
        (by rw [Fin.val_succ]; push_cast; ring)]
      exact hh
    · rw [Fin.val_succ, pow_succ', mul_apply_eq_comp]

/-- **The pieces are orthogonal, hence independent.** -/
theorem iSupIndep_piece (a : ℤ) (b : ℕ) : iSupIndep (S.piece a b) := by
  have key : ∀ i j : Fin (b + 1), (i : ℕ) < j → ∀ u ∈ S.piece a b i, ∀ w ∈ S.piece a b j,
      S.B u w = 0 := by
    rintro i j hij _ ⟨h, hh, rfl⟩ _ ⟨h', -, rfl⟩
    rw [B_X_pow, S.Y_pow_X_pow_low_of_lt hh hij, map_zero, LinearMap.zero_apply]
  refine iSupIndep_of_orthogonal S.B (fun v hv => S.pos v hv) _ fun i j hij u hu w hw => ?_
  rcases lt_or_gt_of_ne (Fin.val_injective.ne hij) with h | h
  · exact key i j h u hu w hw
  · rw [← S.conj, key j i h w hw u hu, map_zero]

/-! ## Corollary 3 -/

/-- **`Y X^{j+1} h = (j + 1)(a − b + j + 2) X^j h`** for `h ∈ V (a + j + 1) (b − j − 1) ∩ ker Y`. -/
theorem Y_X_pow_low {a b : ℤ} (j : ℕ) {h : M}
    (hh : h ∈ S.low (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))) :
    S.Y ((S.X ^ (j + 1)) h) = (((j : ℂ) + 1) * ((a : ℂ) - b + j + 2)) • (S.X ^ j) h := by
  rw [S.Y_X_pow_succ_apply hh.1, LinearMap.mem_ker.1 hh.2, map_zero, zero_add]
  push_cast
  congr 1
  ring

/-- **[Corollary 3]**: for `b ≤ a`, `Y` maps `X^{j+1}(V (a + j + 1) (b − j − 1) ∩ ker Y)`
bijectively onto `X^j` of the same space. -/
theorem bijOn_Y {a b : ℤ} (hab : b ≤ a) (j : ℕ) :
    Set.BijOn S.Y ((S.low (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))).map (S.X ^ (j + 1)))
      ((S.low (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))).map (S.X ^ j)) := by
  have hc : ((j : ℂ) + 1) * ((a : ℂ) - b + j + 2) ≠ 0 := by
    refine mul_ne_zero (Nat.cast_add_one_ne_zero j) ?_
    have : (0 : ℝ) < (a : ℝ) - b + j + 2 := by
      have : (b : ℝ) ≤ a := by exact_mod_cast hab
      positivity
    exact_mod_cast this.ne'
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨(((j : ℂ) + 1) * ((a : ℂ) - b + j + 2)) • h, Submodule.smul_mem _ _ hh, by
      rw [S.Y_X_pow_low j hh, map_smul]⟩
  · rintro _ ⟨h, hh, rfl⟩ _ ⟨h', hh', rfl⟩ e
    simp only [S.Y_X_pow_low j hh, S.Y_X_pow_low j hh'] at e
    have e' := smul_right_injective M hc e
    simp only [pow_succ', mul_apply_eq_comp, e']
  · rintro _ ⟨h, hh, rfl⟩
    refine ⟨(S.X ^ (j + 1)) ((((j : ℂ) + 1) * ((a : ℂ) - b + j + 2))⁻¹ • h),
      ⟨_, Submodule.smul_mem _ _ hh, rfl⟩, ?_⟩
    rw [S.Y_X_pow_low j (Submodule.smul_mem _ _ hh), map_smul, smul_smul, mul_inv_cancel₀ hc,
      one_smul]

/-! ## Dimensions -/

/-- **`dim (V a b ∩ ker Y) + dim V (a + 1) (b − 1) = dim V a b`** for `b ≤ a + 1`. -/
theorem finrank_low {a b : ℤ} (hab : b ≤ a + 1) :
    finrank ℂ (S.low a b) + finrank ℂ (S.V (a + 1) (b - 1)) = finrank ℂ (S.V a b) := by
  have : FiniteDimensional ℂ (S.low a b) := Submodule.finiteDimensional_of_le inf_le_left
  obtain ⟨hsup, hdis⟩ := S.split a b
  have hinj : Function.Injective (S.X.domRestrict (S.V (a + 1) (b - 1))) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    exact Subtype.ext (S.X_eq_zero_imp (by omega) f.2 hf)
  have e : finrank ℂ ((S.V (a + 1) (b - 1)).map S.X) = finrank ℂ (S.V (a + 1) (b - 1)) := by
    rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj]
  rw [← e, ← finrank_sup_of_disjoint hdis, hsup]

/-! ## Corollary 7 -/

theorem mapsTo_X_pow_low (b : ℤ) (c : ℕ) :
    Set.MapsTo (S.X ^ c) (S.low (b + c) b) (S.high b (b + c)) := by
  intro h hh
  have hm := S.X_pow_mem hh.1 c
  rw [add_sub_cancel_right] at hm
  refine ⟨hm, LinearMap.mem_ker.2 ?_⟩
  have h1 := S.X_mem hm
  rw [← mul_apply_eq_comp, ← pow_succ'] at h1 ⊢
  refine S.Y_eq_zero_imp (by omega) h1 ?_
  rw [S.Y_X_pow_succ_apply hh.1, LinearMap.mem_ker.1 hh.2, map_zero, zero_add]
  simp

/-- `Y^c X^c h = (∏_{i < c} (i + 1)(c − i)) h` for `h ∈ V (b + c) b ∩ ker Y`. -/
theorem Y_pow_X_pow_low (b : ℤ) (c : ℕ) {h : M} (hh : h ∈ S.low (b + c) b) :
    (S.Y ^ c) ((S.X ^ c) h) = (∏ i ∈ Finset.range c, (((i : ℂ) + 1) * ((c : ℂ) - i))) • h := by
  have := S.triple.Y_pow_X_pow_add (S.H_eig hh.1) hh.2 c 0
  simp only [zero_add, pow_zero, one_apply_eq_self] at this
  rw [this]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  push_cast
  ring

private theorem prod_ne_zero_of_le (c : ℕ) : (∏ i ∈ Finset.range c, (((i : ℂ) + 1) * ((c : ℂ) - i))) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i hi => mul_ne_zero (Nat.cast_add_one_ne_zero _) (by
    have : i < c := Finset.mem_range.1 hi
    rw [sub_ne_zero]
    exact_mod_cast this.ne')

/-- **`X^c : V (b + c) b ∩ ker Y → V b (b + c) ∩ ker X` is a bijection**, with inverse a multiple of
`Y^c`. -/
theorem bijOn_X_pow_low (b : ℤ) (c : ℕ) :
    Set.BijOn (S.X ^ c) (S.low (b + c) b) (S.high b (b + c)) := by
  refine ⟨S.mapsTo_X_pow_low b c, fun h hh h' hh' e => ?_, fun g hg => ?_⟩
  · have := congrArg (S.Y ^ c) e
    rw [S.Y_pow_X_pow_low b c hh, S.Y_pow_X_pow_low b c hh'] at this
    exact smul_right_injective M (prod_ne_zero_of_le c) this
  · have hg' : g ∈ S.dual.low (b + c) b := hg
    have hYg := S.dual.mapsTo_X_pow_low b c hg'
    refine ⟨(∏ i ∈ Finset.range c, (((i : ℂ) + 1) * ((c : ℂ) - i)))⁻¹ • (S.Y ^ c) g,
      Submodule.smul_mem _ _ hYg, ?_⟩
    have := S.dual.Y_pow_X_pow_low b c hg'
    change (S.X ^ c) ((S.Y ^ c) g) = _ at this
    rw [map_smul, this, smul_smul, inv_mul_cancel₀ (prod_ne_zero_of_le c), one_smul]

/-! ## The Casimir operator -/

/-- **The Casimir operator** `H² − 2H + 4XY`. -/
def cas : Module.End ℂ M := S.H * S.H - (2 : ℂ) • S.H + (4 : ℂ) • (S.X * S.Y)

private theorem dual_cas : S.dual.cas = S.cas := by
  have h : S.Y * S.X = S.X * S.Y - S.H := by rw [← S.triple.xy]; abel
  simp only [cas, dual, neg_mul, mul_neg, neg_neg, smul_neg, h, smul_sub]
  module

/-- The Casimir operator on `X^j h`, `h` of lowest weight `c = b − a`: `c² − 2c`. -/
theorem cas_X_pow_low {a b : ℤ} {h : M} (hh : h ∈ S.low a b) (j : ℕ) :
    S.cas ((S.X ^ j) h) = ((((b : ℂ) - a) ^ 2 - 2 * ((b : ℂ) - a))) • (S.X ^ j) h :=
  S.triple.casimir_of_mem_lowestSpan (S.H_eig hh.1) hh.2 (pow_apply_mem_lowestSpan _ _ j)

/-- The Casimir operator on `Y^j h`, `h` of highest weight `c = b − a`: `c² + 2c`. -/
theorem cas_Y_pow_high {a b : ℤ} {h : M} (hh : h ∈ S.high a b) (j : ℕ) :
    S.cas ((S.Y ^ j) h) = ((((b : ℂ) - a) ^ 2 + 2 * ((b : ℂ) - a))) • (S.Y ^ j) h := by
  have := S.dual.cas_X_pow_low (a := b) (b := a) hh j
  rw [dual_cas] at this
  rw [show S.Y ^ j = S.dual.X ^ j from rfl, this]
  congr 1
  ring

/-! ## Lemmas 8 and 9 -/

/-- The lowest weight space `V a b ∩ ker Y` is `⊥` off the quadrant `b ≥ 0`. -/
theorem low_eq_bot {a b : ℤ} (hb : b < 0) : S.low a b = ⊥ :=
  eq_bot_iff.2 (inf_le_left.trans (S.V_neg_right a b hb).le)

private theorem high_eq_bot {a b : ℤ} (ha : a < 0) : S.high a b = ⊥ :=
  eq_bot_iff.2 (inf_le_left.trans (S.V_neg_left a b ha).le)

private theorem injective_sq (f : ℕ → ℕ) (hf : StrictMono f) {k : ℕ} :
    Function.Injective fun i : Fin (k + 1) => ((f i : ℕ) : ℂ) := fun i i' e => by
  simp only [Nat.cast_inj] at e
  exact Fin.val_injective (hf.injective e)

/-- **[Lemma 8]**: `X^j (V (k + j) (k − j) ∩ ker Y) = Y^j (V (k − j) (k + j) ∩ ker X)`. -/
theorem X_pow_low_eq_Y_pow_high (k j : ℕ) :
    (S.low ((k : ℤ) + j) ((k : ℤ) - j)).map (S.X ^ j) =
      (S.high ((k : ℤ) - j) ((k : ℤ) + j)).map (S.Y ^ j) := by
  rcases lt_or_ge k j with hkj | hjk
  · rw [S.low_eq_bot (by omega), S.high_eq_bot (by omega), Submodule.map_bot, Submodule.map_bot]
  set μ : Fin (k + 1) → ℂ := fun i => ((4 * (i : ℕ) ^ 2 + 4 * i : ℕ) : ℂ)
  have hμ : Function.Injective μ :=
    injective_sq (fun i => 4 * i ^ 2 + 4 * i) (fun x y h => by dsimp; nlinarith)
  have hP : ∀ i, S.piece k k i ≤ S.cas.eigenspace (μ i) := by
    rintro i _ ⟨h, hh, rfl⟩
    rw [Module.End.mem_eigenspace_iff, S.cas_X_pow_low hh]
    simp only [μ]; push_cast; ring_nf
  have hQ : ∀ i, S.dual.piece k k i ≤ S.cas.eigenspace (μ i) := by
    rintro i _ ⟨h, hh, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    erw [S.cas_Y_pow_high (a := (k : ℤ) - (i : ℕ)) (b := (k : ℤ) + (i : ℕ)) hh]
    simp only [μ]; push_cast; ring_nf; rfl
  have e1 := S.iSup_piece k k
  have e2 : ⨆ i, S.dual.piece k k i = S.V k k := S.dual.iSup_piece k k
  let j' : Fin (k + 1) := ⟨j, by omega⟩
  have h1 : S.piece k k j' ≤ S.dual.piece k k j' := by
    refine le_trans ?_ (le_of_iSup_eigen S.cas _ μ hμ hQ j')
    rw [e2]
    exact le_inf (S.piece_le k k j') (hP j')
  have h2 : S.dual.piece k k j' ≤ S.piece k k j' := by
    refine le_trans ?_ (le_of_iSup_eigen S.cas _ μ hμ hP j')
    rw [e1]
    exact le_inf (S.dual.piece_le k k j') (hQ j')
  exact le_antisymm h1 h2

/-- `V k (k + 1) = ∑_i X^{i+1} (V (k + 1 + i) (k − i) ∩ ker Y)`. -/
private theorem iSup_piece_succ (k : ℕ) :
    ⨆ i, (S.piece ((k : ℤ) + 1) k i).map S.X = S.V k (k + 1) := by
  rw [← Submodule.map_iSup, S.iSup_piece k ((k : ℤ) + 1), ← (S.split k (k + 1)).1]
  have : S.low k (k + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    exact (Submodule.mem_bot ℂ).2 (S.Y_eq_zero_imp (by omega) hf.1 hf.2)
  rw [this, bot_sup_eq]
  congr 2; ring

/-- **[Lemma 9]**: `X^{j+1} (V (k + 1 + j) (k − j) ∩ ker Y) = Y^j (V (k − j) (k + 1 + j) ∩ ker X)`. -/
theorem X_pow_succ_low_eq_Y_pow_high (k j : ℕ) :
    (S.low ((k : ℤ) + 1 + j) ((k : ℤ) - j)).map (S.X ^ (j + 1)) =
      (S.high ((k : ℤ) - j) ((k : ℤ) + 1 + j)).map (S.Y ^ j) := by
  rcases lt_or_ge k j with hkj | hjk
  · rw [S.low_eq_bot (by omega), S.high_eq_bot (by omega), Submodule.map_bot, Submodule.map_bot]
  set μ : Fin (k + 1) → ℂ := fun i => (((2 * (i : ℕ) + 1) ^ 2 + 2 * (2 * i + 1) : ℕ) : ℂ)
  have hμ : Function.Injective μ :=
    injective_sq (fun i => (2 * i + 1) ^ 2 + 2 * (2 * i + 1)) (fun x y h => by dsimp; nlinarith)
  have hP : ∀ i, (S.piece ((k : ℤ) + 1) k i).map S.X ≤ S.cas.eigenspace (μ i) := by
    rintro i _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    rw [show S.X ((S.X ^ (i : ℕ)) h) = (S.X ^ ((i : ℕ) + 1)) h by rw [pow_succ', mul_apply_eq_comp],
      Module.End.mem_eigenspace_iff, S.cas_X_pow_low hh]
    simp only [μ]; push_cast; ring_nf
  have hQ : ∀ i, S.dual.piece ((k : ℤ) + 1) k i ≤ S.cas.eigenspace (μ i) := by
    rintro i _ ⟨h, hh, rfl⟩
    rw [Module.End.mem_eigenspace_iff]
    erw [S.cas_Y_pow_high (a := (k : ℤ) - (i : ℕ)) (b := (k : ℤ) + 1 + (i : ℕ)) hh]
    simp only [μ]; push_cast; ring_nf; rfl
  have e1 := S.iSup_piece_succ k
  have e2 : ⨆ i, S.dual.piece ((k : ℤ) + 1) k i = S.V k (k + 1) := S.dual.iSup_piece k ((k : ℤ) + 1)
  let j' : Fin (k + 1) := ⟨j, by omega⟩
  have hPle : ∀ i, (S.piece ((k : ℤ) + 1) k i).map S.X ≤ S.V k (k + 1) := fun i => by
    rw [← e1]; exact le_iSup (fun i => (S.piece ((k : ℤ) + 1) k i).map S.X) i
  have h1 : (S.piece ((k : ℤ) + 1) k j').map S.X ≤ S.dual.piece ((k : ℤ) + 1) k j' := by
    refine le_trans ?_ (le_of_iSup_eigen S.cas _ μ hμ hQ j')
    rw [e2]
    exact le_inf (hPle j') (hP j')
  have h2 : S.dual.piece ((k : ℤ) + 1) k j' ≤ (S.piece ((k : ℤ) + 1) k j').map S.X := by
    refine le_trans ?_ (le_of_iSup_eigen S.cas _ μ hμ hP j')
    rw [e1]
    exact le_inf (S.dual.piece_le ((k : ℤ) + 1) k j') (hQ j')
  have e3 : (S.piece ((k : ℤ) + 1) k j').map S.X =
      (S.low ((k : ℤ) + 1 + j) ((k : ℤ) - j)).map (S.X ^ (j + 1)) := by
    rw [piece, ← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ']
  rw [← e3]
  exact le_antisymm h1 h2

end SlTwoAdjointString

/-! ## The symplectic harmonics -/

section Symp

variable {p : ℕ}

/-- `E_{z̄} − E_z = b − a` on `H_{a,b}`. -/
theorem hzEulerDiff_of_mem {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) f = ((b : ℂ) - a) • f := by
  have hf' := (mem_sympHarm.1 hf).1
  rw [LinearMap.sub_apply, hzEulerDaggerOp_of_mem_sympPoly hf', hzEulerOp_of_mem_sympPoly hf',
    sub_smul]

variable (p) in
/-- **The `𝔰𝔩(2)`-string of [BDeSELS14b, §4]**: `H_{a,b}(ℝ^{4p}; ℂ)` with the Fischer form and
the triple `(E_{z̄} − E_z, 𝓔†, 𝓔)`. -/
def sympString : SlTwoAdjointString (HZPoly (p + p)) where
  B := hermFischerForm ℂ (p + p + (p + p))
  conj v w := by simp only [hermFischerForm_apply]; exact hermFischer_conj v w
  nonneg v := ⟨_, hermFischer_self_nonneg v, by
    simp only [hermFischerForm_apply]; exact hermFischer_self_eq_ofReal v⟩
  pos v h := (hermFischer_self_eq_zero_iff v).1 (by simpa using h)
  V := sympHarm p
  finite _ _ := inferInstance
  V_neg_left _ _ h := sympHarm_eq_bot_of_neg_left h
  V_neg_right _ _ h := sympHarm_eq_bot_of_neg_right h
  H := hzEulerDaggerOp (p + p) - hzEulerOp (p + p)
  X := sympEDagger p
  Y := sympE p
  triple := isSlTwoTriple_symp
  adj f g := by simp only [hermFischerForm_apply]; exact hermFischer_sympE f g
  Y_mem hf := sympE_mem_sympHarm hf
  X_mem hf := sympEDagger_mem_sympHarm hf
  H_eig hf := hzEulerDiff_of_mem hf

variable (p) in
/-- **The symplectic harmonics** `H^S_{a,b} = H_{a,b} ∩ ker 𝓔` [BDeSELS14b, §4]. -/
def sympHarmS (a b : ℤ) : Submodule ℂ (HZPoly (p + p)) := sympHarm p a b ⊓ LinearMap.ker (sympE p)

variable (p) in
/-- **The adjoint symplectic harmonics** `H^{S†}_{a,b} = H_{a,b} ∩ ker 𝓔†` [BDeSELS14b, §4]. -/
def sympHarmSDagger (a b : ℤ) : Submodule ℂ (HZPoly (p + p)) :=
  sympHarm p a b ⊓ LinearMap.ker (sympEDagger p)

instance (a b : ℤ) : FiniteDimensional ℂ (sympHarmS p a b) :=
  Submodule.finiteDimensional_of_le inf_le_left

instance (a b : ℤ) : FiniteDimensional ℂ (sympHarmSDagger p a b) :=
  Submodule.finiteDimensional_of_le inf_le_left

/-- **[BDeSELS14b, Remark 3]**: `H^S_{k,0} = H_{k,0}` and `H^{S†}_{0,k} = H_{0,k}`. -/
theorem sympHarmS_zero_eq (k : ℤ) :
    sympHarmS p k 0 = sympHarm p k 0 ∧ sympHarmSDagger p 0 k = sympHarm p 0 k := by
  refine ⟨inf_eq_left.2 fun f hf => ?_, inf_eq_left.2 fun f hf => ?_⟩
  · have := sympE_mem_sympHarm hf
    rw [sympHarm_eq_bot_of_neg_right (by norm_num), Submodule.mem_bot] at this
    exact this
  · have := sympEDagger_mem_sympHarm hf
    rw [sympHarm_eq_bot_of_neg_left (by norm_num), Submodule.mem_bot] at this
    exact this

theorem sympString_low (a b : ℤ) : (sympString p).low a b = sympHarmS p a b := rfl

theorem sympString_high (a b : ℤ) : (sympString p).high a b = sympHarmSDagger p a b := rfl

end Symp

/-! ## The decompositions of `H_{a,b}` -/

section Decomp

variable {p : ℕ}

/-- **[BDeSELS14b, Proposition 3]**: `H_{a,b} = H^S_{a,b} ⊕ 𝓔† H_{a+1,b−1}`, the two summands
Fischer-orthogonal (stated for all `a`, `b`; the paper's case is `a ≥ b`). -/
theorem sympHarm_eq_sympHarmS_sup (a b : ℤ) :
    sympHarmS p a b ⊔ (sympHarm p (a + 1) (b - 1)).map (sympEDagger p) = sympHarm p a b ∧
      Disjoint (sympHarmS p a b) ((sympHarm p (a + 1) (b - 1)).map (sympEDagger p)) ∧
      ∀ u ∈ sympHarmS p a b, ∀ w ∈ (sympHarm p (a + 1) (b - 1)).map (sympEDagger p),
        hermFischer u w = 0 := by
  refine ⟨((sympString p).split a b).1, ((sympString p).split a b).2, ?_⟩
  rintro u hu _ ⟨w, -, rfl⟩
  rw [← hermFischer_conj, hermFischer_sympEDagger, LinearMap.mem_ker.1 hu.2, hermFischer_zero_right,
    map_zero]

/-- **[BDeSELS14b, Corollary 2]**: `H_{a,b} = ∑_{j ≤ b} 𝓔†^j H^S_{a+j,b−j}`. -/
theorem iSup_sympHarmS (a : ℤ) (b : ℕ) :
    ⨆ j : Fin (b + 1), (sympHarmS p (a + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map (sympEDagger p ^ (j : ℕ)) =
      sympHarm p a b :=
  (sympString p).iSup_piece b a

/-- **[BDeSELS14b, Corollary 2]**: the sum is direct. -/
theorem iSupIndep_sympHarmS (a : ℤ) (b : ℕ) :
    iSupIndep fun j : Fin (b + 1) =>
      (sympHarmS p (a + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map (sympEDagger p ^ (j : ℕ)) :=
  (sympString p).iSupIndep_piece a b

/-- **[BDeSELS14b, Lemma 6]**: `𝓔 𝓔†^{k+1} H = (k + 1)(α − β − k) 𝓔†^k H + 𝓔†^{k+1} 𝓔 H` for
`H ∈ H_{α,β}`. -/
theorem sympE_sympEDagger_pow {α β : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p α β) (k : ℕ) :
    sympE p ((sympEDagger p ^ (k + 1)) f) =
      (((k : ℂ) + 1) * ((α : ℂ) - β - k)) • (sympEDagger p ^ k) f +
        (sympEDagger p ^ (k + 1)) (sympE p f) := by
  exact ((sympString p).Y_X_pow_succ_apply hf k).trans (add_comm _ _)

/-- **[BDeSELS14b, Lemma 6]**, the iterate: `𝓔^ℓ 𝓔†^{m+ℓ} H^S = ∏_{i<ℓ} (m + i + 1)(α − β − m − i)
𝓔†^m H^S`, i.e. `k(k − 1)⋯(k − ℓ + 1)(α − β − k + 1)⋯(α − β − k + ℓ)` with `k = m + ℓ`. -/
theorem sympE_pow_sympEDagger_pow {α β : ℤ} {h : HZPoly (p + p)} (hh : h ∈ sympHarmS p α β)
    (m l : ℕ) :
    (sympE p ^ l) ((sympEDagger p ^ (m + l)) h) =
      (∏ i ∈ Finset.range l, (((m + i : ℕ) : ℂ) + 1) * ((α : ℂ) - β - (m + i : ℕ))) •
        (sympEDagger p ^ m) h := by
  have := (sympString p).triple.Y_pow_X_pow_add ((sympString p).H_eig hh.1) hh.2 l m
  change ((sympString p).Y ^ l) (((sympString p).X ^ (m + l)) h) = _
  rw [this]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  ring

/-- **[BDeSELS14b, Corollary 3]**: for `a ≥ b`, `𝓔 : 𝓔†^{j+1} H^S_{a+j+1,b−j−1} → 𝓔†^j H^S_{a+j+1,b−j−1}`
is bijective, `𝓔 𝓔†^{j+1} h = (j + 1)(a − b + j + 2) 𝓔†^j h`, so its inverse is
`𝓔†/((j + 1)(a − b + j + 2))`. -/
theorem bijOn_sympE {a b : ℤ} (hab : b ≤ a) (j : ℕ) :
    Set.BijOn (sympE p)
      ((sympHarmS p (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))).map (sympEDagger p ^ (j + 1)))
      ((sympHarmS p (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))).map (sympEDagger p ^ j)) ∧
    ∀ h ∈ sympHarmS p (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ)),
      sympE p ((sympEDagger p ^ (j + 1)) h) =
        (((j : ℂ) + 1) * ((a : ℂ) - b + j + 2)) • (sympEDagger p ^ j) h :=
  ⟨(sympString p).bijOn_Y hab j, fun _ hh => (sympString p).Y_X_pow_low j hh⟩

/-- **[BDeSELS14b, Corollary 4]**: `H_{a,b} ∩ ker 𝓔† = 0` for `a > b`. -/
theorem sympHarm_inf_ker_sympEDagger {a b : ℤ} (hab : b < a) :
    sympHarm p a b ⊓ LinearMap.ker (sympEDagger p) = ⊥ :=
  eq_bot_iff.2 fun _ hf => (Submodule.mem_bot ℂ).2 ((sympString p).X_eq_zero_imp hab hf.1 hf.2)

/-- **[BDeSELS14b, Proposition 4 (iii)]**: `H_{a,b} ∩ ker 𝓔 = 0` for `a < b`. -/
theorem sympHarm_inf_ker_sympE {a b : ℤ} (hab : a < b) :
    sympHarm p a b ⊓ LinearMap.ker (sympE p) = ⊥ :=
  eq_bot_iff.2 fun _ hf => (Submodule.mem_bot ℂ).2 ((sympString p).Y_eq_zero_imp hab hf.1 hf.2)

/-- **[BDeSELS14b, Proposition 4 (i)]**: `H_{a,b} = H^{S†}_{a,b} ⊕ 𝓔 H_{a−1,b+1}`. -/
theorem sympHarm_eq_sympHarmSDagger_sup (a b : ℤ) :
    sympHarmSDagger p a b ⊔ (sympHarm p (a - 1) (b + 1)).map (sympE p) = sympHarm p a b ∧
      Disjoint (sympHarmSDagger p a b) ((sympHarm p (a - 1) (b + 1)).map (sympE p)) :=
  (sympString p).dual.split b a

/-- **[BDeSELS14b, Proposition 4 (i)], (15)**: `H_{a,b} = ⨁_{j ≤ a} 𝓔^j H^{S†}_{a−j,b+j}`. -/
theorem iSup_sympHarmSDagger (a : ℕ) (b : ℤ) :
    ⨆ j : Fin (a + 1),
        (sympHarmSDagger p ((a : ℤ) - (j : ℕ)) (b + (j : ℕ))).map (sympE p ^ (j : ℕ)) =
      sympHarm p a b ∧
    iSupIndep fun j : Fin (a + 1) =>
        (sympHarmSDagger p ((a : ℤ) - (j : ℕ)) (b + (j : ℕ))).map (sympE p ^ (j : ℕ)) :=
  ⟨(sympString p).dual.iSup_piece a b, (sympString p).dual.iSupIndep_piece b a⟩

/-- **[BDeSELS14b, Proposition 4 (ii)]**: for `a ≤ b`, `𝓔†` maps
`𝓔^{j+1} H^{S†}_{a−j−1,b+j+1}` bijectively onto `𝓔^j H^{S†}_{a−j−1,b+j+1}`. -/
theorem bijOn_sympEDagger {a b : ℤ} (hab : a ≤ b) (j : ℕ) :
    Set.BijOn (sympEDagger p)
      ((sympHarmSDagger p (a - (j + 1 : ℕ)) (b + (j + 1 : ℕ))).map (sympE p ^ (j + 1)))
      ((sympHarmSDagger p (a - (j + 1 : ℕ)) (b + (j + 1 : ℕ))).map (sympE p ^ j)) :=
  (sympString p).dual.bijOn_Y hab j

/-- **[BDeSELS14b, Corollary 5]**: `dim H^S_{a,b} + dim H_{a+1,b−1} = dim H_{a,b}` (`b ≤ a + 1`). -/
theorem finrank_sympHarmS {a b : ℤ} (hab : b ≤ a + 1) :
    finrank ℂ (sympHarmS p a b) + finrank ℂ (sympHarm p (a + 1) (b - 1)) =
      finrank ℂ (sympHarm p a b) :=
  (sympString p).finrank_low hab

/-- **[BDeSELS14b, Corollary 5]**: `dim H^{S†}_{a,b} + dim H_{a−1,b+1} = dim H_{a,b}` (`a ≤ b + 1`). -/
theorem finrank_sympHarmSDagger {a b : ℤ} (hab : a ≤ b + 1) :
    finrank ℂ (sympHarmSDagger p a b) + finrank ℂ (sympHarm p (a - 1) (b + 1)) =
      finrank ℂ (sympHarm p a b) := by
  have := (sympString p).dual.finrank_low (a := b) (b := a) hab
  exact this

/-- `dim H_{a,b}(ℝ^{4p}; ℂ) = C(2p + a − 1, a) C(2p + b − 1, b) − C(2p + a − 2, a − 1) C(2p + b − 2, b − 1)`
([BDeSELS14b, (11)]). -/
theorem finrank_sympHarm_natCast (hp : 0 < p) (a b : ℕ) :
    finrank ℂ (sympHarm p a b) = spHarmDim p a b := by
  have h := finrank_hzHarm_add (n := p + p) (by omega) a b
  have e : ∀ k, bidegDim (p + p) k = spBidegDim p k := fun k => by
    rw [bidegDim, spBidegDim, two_mul]
  rw [e, e, e, e] at h
  rw [sympHarm_natCast, spHarmDim]
  omega

/-- **[BDeSELS14b, Corollary 5]** in numbers, `p = q + 2`, `b ≤ a`:
`dim H^S_{a,b} = (a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!(b + 2p − 3)!/((2p − 1)!(2p − 3)!(a + 1)!b!)`,
the Weyl product at `(a, b, 0, …, 0)`. -/
theorem finrank_sympHarmS_eq (q a b : ℕ) (hab : b ≤ a) :
    (finrank ℂ (sympHarmS (q + 2) a b) : ℚ) = spWeylDim (q + 2) (spTwoRowWeight (q + 2) a b) := by
  rw [spWeylDim_spTwoRowWeight_eq_spHarmDim_sub, ← finrank_sympHarm_natCast (by omega),
    ← finrank_sympHarmS (p := q + 2) (a := a) (b := b) (by omega)]
  split_ifs with hb
  · rw [show ((a : ℤ) + 1) = ((a + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((b : ℤ) - 1) = ((b - 1 : ℕ) : ℤ) by omega, finrank_sympHarm_natCast (by omega)]
    push_cast; ring
  · rw [sympHarm_eq_bot_of_neg_right (by omega), finrank_bot]
    push_cast; ring

/-- **[BDeSELS14b, Corollary 7]**: for `c = a − b ≥ 0`, `𝓔†^c : H^S_{a,b} → H^{S†}_{b,a}` is
bijective (the inverse a multiple of `𝓔^c`), and so is `𝓔^c : H^{S†}_{b,a} → H^S_{a,b}`. -/
theorem bijOn_sympEDagger_pow (b : ℤ) (c : ℕ) :
    Set.BijOn (sympEDagger p ^ c) (sympHarmS p (b + c) b) (sympHarmSDagger p b (b + c)) ∧
      Set.BijOn (sympE p ^ c) (sympHarmSDagger p b (b + c)) (sympHarmS p (b + c) b) :=
  ⟨(sympString p).bijOn_X_pow_low b c, (sympString p).dual.bijOn_X_pow_low b c⟩

/-- **[BDeSELS14b, Lemma 8]**: `𝓔†^j H^S_{k+j,k−j} = 𝓔^j H^{S†}_{k−j,k+j}` (as subspaces of
`H_{k,k}`). -/
theorem sympEDagger_pow_sympHarmS_eq (k j : ℕ) :
    (sympHarmS p ((k : ℤ) + j) ((k : ℤ) - j)).map (sympEDagger p ^ j) =
      (sympHarmSDagger p ((k : ℤ) - j) ((k : ℤ) + j)).map (sympE p ^ j) :=
  (sympString p).X_pow_low_eq_Y_pow_high k j

/-- **[BDeSELS14b, Lemma 9]**: `𝓔†^{j+1} H^S_{k+1+j,k−j} = 𝓔^j H^{S†}_{k−j,k+1+j}` (as subspaces of
`H_{k,k+1}`). -/
theorem sympEDagger_pow_succ_sympHarmS_eq (k j : ℕ) :
    (sympHarmS p ((k : ℤ) + 1 + j) ((k : ℤ) - j)).map (sympEDagger p ^ (j + 1)) =
      (sympHarmSDagger p ((k : ℤ) - j) ((k : ℤ) + 1 + j)).map (sympE p ^ j) :=
  (sympString p).X_pow_succ_low_eq_Y_pow_high k j

end Decomp

end ClassicalAnalysis
