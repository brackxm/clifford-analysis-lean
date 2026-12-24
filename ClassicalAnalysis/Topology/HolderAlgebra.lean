/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Topology.MetricSpace.HolderNorm
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# The Banach algebra of bounded Hölder functions

The Hölder space `C^{0,ν}(X; E)` of bounded `ν`-Hölder functions on a (pseudo)metric space `X`
with values in a normed ring `E`, with the norm `‖f‖ = sup_X ‖f‖ + |f|_ν`, `|f|_ν` the least
Hölder constant (mathlib's `nnHolderNorm`), as used for the boundary data of [ABBDeSS12b]
(the space `C^{0,ν}(Γ)`, a complete normed ring in the proof of its Theorem 9):

* `HolderSpace ν X E`, its ring structure (pointwise) and, for a commutative semiring `R` with
  `Algebra R E`, its `R`-algebra structure (`(c • f)(x) = c • f(x)`);
* the product rule `|fg|_ν ≤ sup‖f‖ |g|_ν + |f|_ν sup‖g‖` (`nnHolderNorm_mul_le`), so the norm is
  submultiplicative: `HolderSpace ν X E` is a normed ring, a normed algebra over a normed field
  `𝕜` when `E` is one, and **complete when `E` is complete** (the Hölder bound passes to uniform
  limits);
* `‖f(x)‖ ≤ ‖f‖` and `‖f(x) − f(y)‖ ≤ ‖f‖ d(x, y)^ν` (`norm_apply_le`, `dist_apply_le`), and the
  constructor from a Hölder function on a compact space (`ofHolderWith`), `‖f‖ ≤ M + C` for `f`
  bounded by `M` with Hölder constant `C` (`norm_le_of_holderWith`);
* **compactness**: for `X` compact, `E` proper and `ν < α`, the functions with sup bound and
  `α`-Hölder constant `M` form a compact subset of `C^{0,ν}(X; E)` (`isCompact_holderBall`:
  Arzelà–Ascoli, and `[d]_ν ≤ 2 sup‖d‖ δ^{−ν} + 2M δ^{α−ν}` for every `δ > 0`), so an operator into
  `C^{0,ν}(X; E)` gaining Hölder order is compact (`isCompactOperator_of_holderWith`).

Mathlib has the Hölder seminorm (`eHolderNorm`, `nnHolderNorm`, `MemHolder`) but no normed space of
Hölder functions.
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal
open Function BoundedContinuousFunction

namespace ClassicalAnalysis

section Dist

variable {X Y : Type*} [MetricSpace X] [PseudoMetricSpace Y]

/-- Hölder continuity in terms of `dist`. -/
theorem holderWith_iff_dist_le {C r : ℝ≥0} {f : X → Y} :
    HolderWith C r f ↔ ∀ x y, dist (f x) (f y) ≤ C * dist x y ^ (r : ℝ) := by
  refine ⟨fun h x y => h.dist_le x y, fun h x y => ?_⟩
  have h1 : (C : ℝ≥0∞) * edist x y ^ (r : ℝ) = ENNReal.ofReal (C * dist x y ^ (r : ℝ)) := by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
      ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [h1, edist_dist]
  exact ENNReal.ofReal_le_ofReal (h x y)

end Dist

section Lemmas

variable {ν : ℝ≥0} {X : Type*} [MetricSpace X] {E : Type*} [NormedRing E]

private theorem holderWith_neg_iff {C : ℝ≥0} {f : X → E} :
    HolderWith C ν (-f) ↔ HolderWith C ν f := by
  simp only [holderWith_iff_dist_le, Pi.neg_apply, dist_neg_neg]

private theorem nnHolderNorm_neg (f : X → E) : nnHolderNorm ν (-f) = nnHolderNorm ν f := by
  simp only [nnHolderNorm, eHolderNorm, holderWith_neg_iff]

private theorem memHolder_neg {f : X → E} (hf : MemHolder ν f) : MemHolder ν (-f) :=
  let ⟨C, hC⟩ := hf; ⟨C, holderWith_neg_iff.2 hC⟩

private theorem memHolder_sub {f g : X → E} (hf : MemHolder ν f) (hg : MemHolder ν g) :
    MemHolder ν (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add (memHolder_neg hg)

/-- **The product rule**: for bounded `f`, `g`, `fg` is Hölder with constant
`sup‖f‖ C_g + C_f sup‖g‖`. -/
theorem HolderWith.mul_of_bounded {Cf Cg : ℝ≥0} {f g : X → E} {Mf Mg : ℝ≥0}
    (hf : HolderWith Cf ν f) (hg : HolderWith Cg ν g) (hMf : ∀ x, ‖f x‖ ≤ Mf)
    (hMg : ∀ x, ‖g x‖ ≤ Mg) : HolderWith (Mf * Cg + Cf * Mg) ν (f * g) := by
  rw [holderWith_iff_dist_le]
  intro x y
  have hfd := hf.dist_le x y
  have hgd := hg.dist_le x y
  rw [dist_eq_norm] at hfd hgd ⊢
  have hd : 0 ≤ dist x y ^ (ν : ℝ) := Real.rpow_nonneg dist_nonneg _
  have e : (f * g) x - (f * g) y = f x * (g x - g y) + (f x - f y) * g y := by
    simp only [Pi.mul_apply]; noncomm_ring
  rw [e]
  calc ‖f x * (g x - g y) + (f x - f y) * g y‖
      ≤ ‖f x‖ * ‖g x - g y‖ + ‖f x - f y‖ * ‖g y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ Mf * (Cg * dist x y ^ (ν : ℝ)) + (Cf * dist x y ^ (ν : ℝ)) * Mg := by
        gcongr
        · exact hMf x
        · exact hMg y
    _ = ((Mf * Cg + Cf * Mg : ℝ≥0) : ℝ) * dist x y ^ (ν : ℝ) := by push_cast; ring

end Lemmas

/-! ## The space -/

variable (ν : ℝ≥0) (X : Type*) [MetricSpace X] (E : Type*) [NormedRing E]

/-- **The Hölder space `C^{0,ν}(X; E)`**: the bounded continuous `ν`-Hölder functions. -/
structure HolderSpace where
  /-- The underlying bounded continuous function. -/
  toBCF : X →ᵇ E
  memHolder' : MemHolder ν toBCF

namespace HolderSpace

variable {ν X E}

instance : FunLike (HolderSpace ν X E) X E where
  coe f := f.toBCF
  coe_injective f g h := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    congr
    exact DFunLike.coe_injective h

@[ext] theorem ext {f g : HolderSpace ν X E} (h : ∀ x, f x = g x) : f = g := DFunLike.ext _ _ h

@[simp] theorem coe_toBCF (f : HolderSpace ν X E) : ⇑f.toBCF = f := rfl

theorem memHolder (f : HolderSpace ν X E) : MemHolder ν f := f.memHolder'

theorem toBCF_injective : Injective (toBCF : HolderSpace ν X E → X →ᵇ E) := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩ h
  congr

private theorem memHolder_nsmul (k : ℕ) {f : X → E} (hf : MemHolder ν f) : MemHolder ν (k • f) := by
  induction k with
  | zero => rw [zero_smul]; exact memHolder_zero
  | succ k ih => rw [succ_nsmul]; exact ih.add hf

private theorem memHolder_zsmul (k : ℤ) {f : X → E} (hf : MemHolder ν f) : MemHolder ν (k • f) := by
  cases k with
  | ofNat k => rw [Int.ofNat_eq_natCast, natCast_zsmul]; exact memHolder_nsmul k hf
  | negSucc k => rw [negSucc_zsmul]; exact memHolder_neg (memHolder_nsmul (k + 1) hf)

private theorem memHolder_mul' (f g : X →ᵇ E) (hf : MemHolder ν f) (hg : MemHolder ν g) :
    MemHolder ν (⇑f * ⇑g) :=
  ⟨_, HolderWith.mul_of_bounded hf.holderWith hg.holderWith (Mf := ‖f‖₊) (Mg := ‖g‖₊)
    (fun x => f.norm_coe_le_norm x) (fun x => g.norm_coe_le_norm x)⟩

private theorem memHolder_bcf_pow (k : ℕ) {f : X →ᵇ E} (hf : MemHolder ν f) :
    MemHolder ν ⇑(f ^ k) := by
  induction k with
  | zero => rw [pow_zero, FunLike.coe_one]; exact memHolder_const
  | succ k ih => rw [pow_succ, FunLike.coe_mul]; exact memHolder_mul' _ _ ih hf

instance : Zero (HolderSpace ν X E) := ⟨⟨0, by rw [FunLike.coe_zero]; exact memHolder_zero⟩⟩
instance : One (HolderSpace ν X E) := ⟨⟨1, by rw [FunLike.coe_one]; exact memHolder_const⟩⟩
instance : Add (HolderSpace ν X E) :=
  ⟨fun f g => ⟨f.toBCF + g.toBCF, by rw [FunLike.coe_add]; exact f.memHolder.add g.memHolder⟩⟩
instance : Mul (HolderSpace ν X E) :=
  ⟨fun f g => ⟨f.toBCF * g.toBCF, by rw [FunLike.coe_mul]; exact memHolder_mul' _ _ f.memHolder g.memHolder⟩⟩
instance : Neg (HolderSpace ν X E) := ⟨fun f => ⟨-f.toBCF, by rw [FunLike.coe_neg]; exact memHolder_neg f.memHolder⟩⟩
instance : Sub (HolderSpace ν X E) :=
  ⟨fun f g => ⟨f.toBCF - g.toBCF, by rw [FunLike.coe_sub]; exact memHolder_sub f.memHolder g.memHolder⟩⟩
instance : SMul ℕ (HolderSpace ν X E) :=
  ⟨fun k f => ⟨k • f.toBCF, by rw [FunLike.coe_smul]; exact memHolder_nsmul k f.memHolder⟩⟩
instance : SMul ℤ (HolderSpace ν X E) :=
  ⟨fun k f => ⟨k • f.toBCF, by rw [FunLike.coe_smul]; exact memHolder_zsmul k f.memHolder⟩⟩
instance : Pow (HolderSpace ν X E) ℕ := ⟨fun f k => ⟨f.toBCF ^ k, by exact memHolder_bcf_pow k f.memHolder⟩⟩
instance : NatCast (HolderSpace ν X E) :=
  ⟨fun k => ⟨k, ⟨0, holderWith_zero_iff.2 fun x y => by simp⟩⟩⟩
instance : IntCast (HolderSpace ν X E) :=
  ⟨fun k => ⟨k, ⟨0, holderWith_zero_iff.2 fun x y => by simp⟩⟩⟩

instance : Ring (HolderSpace ν X E) :=
  toBCF_injective.ring _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl)

@[simp] theorem zero_apply (x : X) : (0 : HolderSpace ν X E) x = 0 := rfl
@[simp] theorem one_apply (x : X) : (1 : HolderSpace ν X E) x = 1 := rfl
@[simp] theorem add_apply (f g : HolderSpace ν X E) (x : X) : (f + g) x = f x + g x := rfl
@[simp] theorem mul_apply (f g : HolderSpace ν X E) (x : X) : (f * g) x = f x * g x := rfl
@[simp] theorem neg_apply (f : HolderSpace ν X E) (x : X) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : HolderSpace ν X E) (x : X) : (f - g) x = f x - g x := rfl

/-- The coercion to functions as an additive homomorphism. -/
def coeAddHom : HolderSpace ν X E →+ X → E where
  toFun f := f
  map_zero' := rfl
  map_add' _ _ := rfl

/-- A `ν`-Hölder function on a compact space, `0 < ν`, as an element of `C^{0,ν}(X; E)`. -/
def ofHolderWith [CompactSpace X] (hν : 0 < ν) {C : ℝ≥0} (f : X → E) (hf : HolderWith C ν f) :
    HolderSpace ν X E :=
  ⟨BoundedContinuousFunction.mkOfCompact ⟨f, hf.continuous hν⟩, ⟨C, hf⟩⟩

@[simp] theorem ofHolderWith_apply [CompactSpace X] (hν : 0 < ν) {C : ℝ≥0} (f : X → E)
    (hf : HolderWith C ν f) (x : X) : ofHolderWith hν f hf x = f x := rfl

/-! ### The algebra structure -/

section Algebra

variable {R : Type*} [CommSemiring R] [Algebra R E]

instance : SMul R (HolderSpace ν X E) :=
  ⟨fun c f => ⟨BoundedContinuousFunction.const X (algebraMap R E c) * f.toBCF, by
    rw [FunLike.coe_mul]; exact memHolder_mul' _ _ memHolder_const f.memHolder⟩⟩

@[simp] theorem smul_apply (c : R) (f : HolderSpace ν X E) (x : X) : (c • f) x = c • f x := by
  rw [Algebra.smul_def]; rfl

instance : Module R (HolderSpace ν X E) :=
  DFunLike.coe_injective.module R coeAddHom fun c f => funext fun x => smul_apply c f x

instance instAlgebra : Algebra R (HolderSpace ν X E) :=
  Algebra.ofModule (fun c f g => ext fun x => by simp [Algebra.smul_mul_assoc])
    (fun c f g => ext fun x => by simp [Algebra.mul_smul_comm])

@[simp] theorem algebraMap_apply (c : R) (x : X) :
    algebraMap R (HolderSpace ν X E) c x = algebraMap R E c := by
  rw [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply, Algebra.algebraMap_eq_smul_one]

instance {S : Type*} [CommSemiring S] [Algebra S E] [SMul R S] [IsScalarTower R S E] :
    IsScalarTower R S (HolderSpace ν X E) :=
  ⟨fun r s f => ext fun x => by simp [smul_assoc]⟩

end Algebra

/-! ### The norm -/

/-- **The Hölder norm** `‖f‖ = sup_X ‖f‖ + |f|_ν`, as an additive group norm. -/
def addGroupNorm : AddGroupNorm (HolderSpace ν X E) where
  toFun f := ‖f.toBCF‖ + nnHolderNorm ν f
  map_zero' := by
    change ‖(0 : X →ᵇ E)‖ + (nnHolderNorm ν (0 : X → E) : ℝ) = 0
    rw [norm_zero, nnHolderNorm_zero, NNReal.coe_zero, add_zero]
  add_le' f g := by
    have h := f.memHolder.nnHolderNorm_add_le g.memHolder
    have h' : (nnHolderNorm ν ⇑(f + g) : ℝ) ≤ nnHolderNorm ν f + nnHolderNorm ν g := by
      exact_mod_cast h
    have := norm_add_le f.toBCF g.toBCF
    change ‖f.toBCF + g.toBCF‖ + _ ≤ _
    linarith
  neg' f := by
    change ‖-f.toBCF‖ + (nnHolderNorm ν (-⇑f) : ℝ) = _
    rw [norm_neg, nnHolderNorm_neg]
  eq_zero_of_map_eq_zero' f h := by
    have h1 : ‖f.toBCF‖ ≤ ‖f.toBCF‖ + nnHolderNorm ν f := le_add_of_nonneg_right (NNReal.coe_nonneg _)
    have h2 : ‖f.toBCF‖ = 0 := le_antisymm (h ▸ h1) (norm_nonneg _)
    exact toBCF_injective (norm_eq_zero.1 h2)

instance : NormedAddCommGroup (HolderSpace ν X E) := AddGroupNorm.toNormedAddCommGroup addGroupNorm

theorem norm_def (f : HolderSpace ν X E) : ‖f‖ = ‖f.toBCF‖ + nnHolderNorm ν f := rfl

theorem norm_toBCF_le (f : HolderSpace ν X E) : ‖f.toBCF‖ ≤ ‖f‖ :=
  le_add_of_nonneg_right (NNReal.coe_nonneg _)

private theorem nnHolderNorm_le_norm (f : HolderSpace ν X E) : (nnHolderNorm ν f : ℝ) ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg _)

/-- `‖f(x)‖ ≤ ‖f‖`. -/
theorem norm_apply_le (f : HolderSpace ν X E) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  (f.toBCF.norm_coe_le_norm x).trans f.norm_toBCF_le

/-- **`‖f‖ ≤ M + C`** for `f` bounded by `M` and `ν`-Hölder with constant `C`. -/
theorem norm_le_of_holderWith (f : HolderSpace ν X E) {M : ℝ} {C : ℝ≥0} (hM : 0 ≤ M)
    (hb : ∀ x, ‖f x‖ ≤ M) (hf : HolderWith C ν f) : ‖f‖ ≤ M + C := by
  rw [norm_def]
  exact add_le_add ((BoundedContinuousFunction.norm_le hM).2 hb)
    (by exact_mod_cast hf.nnholderNorm_le)

/-- `‖f(x) − f(y)‖ ≤ ‖f‖ d(x, y)^ν`. -/
theorem dist_apply_le (f : HolderSpace ν X E) (x y : X) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y ^ (ν : ℝ) :=
  (f.memHolder.holderWith.dist_le x y).trans
    (mul_le_mul_of_nonneg_right f.nnHolderNorm_le_norm (Real.rpow_nonneg dist_nonneg _))

/-- **The product rule** `|fg|_ν ≤ sup‖f‖ |g|_ν + |f|_ν sup‖g‖`. -/
theorem nnHolderNorm_mul_le (f g : HolderSpace ν X E) :
    (nnHolderNorm ν ⇑(f * g) : ℝ) ≤ ‖f.toBCF‖ * nnHolderNorm ν g + nnHolderNorm ν f * ‖g.toBCF‖ := by
  have h := (HolderWith.mul_of_bounded f.memHolder.holderWith g.memHolder.holderWith
    (Mf := ‖f.toBCF‖₊) (Mg := ‖g.toBCF‖₊) (fun x => f.toBCF.norm_coe_le_norm x)
    (fun x => g.toBCF.norm_coe_le_norm x)).nnholderNorm_le
  exact_mod_cast h

/-- **The Hölder norm is submultiplicative.** -/
theorem norm_mul_le' (f g : HolderSpace ν X E) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_def, norm_def f, norm_def g]
  change ‖f.toBCF * g.toBCF‖ + (nnHolderNorm ν ⇑(f * g) : ℝ) ≤ _
  have h1 := norm_mul_le f.toBCF g.toBCF
  have h2 := nnHolderNorm_mul_le f g
  have a := norm_nonneg f.toBCF
  have b := norm_nonneg g.toBCF
  have c : (0 : ℝ) ≤ nnHolderNorm ν f := NNReal.coe_nonneg _
  have d : (0 : ℝ) ≤ nnHolderNorm ν g := NNReal.coe_nonneg _
  nlinarith [mul_nonneg c d]

instance instNormedRing : NormedRing (HolderSpace ν X E) :=
  { (inferInstance : Ring (HolderSpace ν X E)),
    (inferInstance : NormedAddCommGroup (HolderSpace ν X E)) with
    norm_mul_le := norm_mul_le' }

instance instNormedAlgebra {𝕜 : Type*} [NormedField 𝕜] [NormedAlgebra 𝕜 E] :
    NormedAlgebra 𝕜 (HolderSpace ν X E) where
  __ := (inferInstance : Algebra 𝕜 (HolderSpace ν X E))
  norm_smul_le c f := by
    change ‖(c • f).toBCF‖ + (nnHolderNorm ν ⇑(c • f) : ℝ) ≤ ‖c‖ * (‖f.toBCF‖ + nnHolderNorm ν f)
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
      change ‖(c • f) x‖ ≤ _
      rw [smul_apply]
      exact (norm_smul_le c (f x)).trans (mul_le_mul_of_nonneg_left
        (f.toBCF.norm_coe_le_norm x) (norm_nonneg c))
    · have h : HolderWith (nnHolderNorm ν f * ‖c‖₊) ν ⇑(c • f) := by
        have e : ⇑(c • f) = c • ⇑f := funext fun x => smul_apply c f x
        rw [e]; exact f.memHolder.holderWith.smul c
      have := h.nnholderNorm_le
      have h' : (nnHolderNorm ν ⇑(c • f) : ℝ) ≤ nnHolderNorm ν f * ‖c‖₊ := by exact_mod_cast this
      rw [coe_nnNorm] at h'
      linarith

/-- **The Hölder space of a complete normed ring is complete**: the Hölder bound of a Cauchy
sequence passes to its uniform limit. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (HolderSpace ν X E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hdist : ∀ m n, dist (u m).toBCF (u n).toBCF ≤ dist (u m) (u n) := fun m n => by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_toBCF_le (u m - u n)
  have hu' : CauchySeq fun n => (u n).toBCF := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn => (hdist m n).trans_lt (hN m hm n hn)⟩
  obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete hu'
  have hpt : ∀ x, Filter.Tendsto (fun n => u n x) Filter.atTop (nhds (F x)) := fun x =>
    ((continuous_eval_const x).tendsto F).comp hF
  -- the bounds of the tail pass to the limit
  have key : ∀ ε > 0, ∃ N, ∀ n ≥ N, (∀ x y, dist (u n x - F x) (u n y - F y) ≤
      ε * dist x y ^ (ν : ℝ)) ∧ dist (u n).toBCF F ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ⟨fun x y => ?_, ?_⟩⟩
    · refine le_of_tendsto ((tendsto_const_nhds.sub (hpt x)).dist (tendsto_const_nhds.sub (hpt y)))
        (Filter.eventually_atTop.2 ⟨N, fun m hm => ?_⟩)
      have h1 := (u n - u m).dist_apply_le x y
      have h2 : ‖u n - u m‖ ≤ ε := by rw [← dist_eq_norm]; exact (hN n hn m hm).le
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg dist_nonneg _))
    · refine le_of_tendsto (tendsto_const_nhds.dist hF)
        (Filter.eventually_atTop.2 ⟨N, fun m hm => ((hdist n m).trans (hN n hn m hm).le)⟩)
  have hhol : ∀ {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ), (∀ x y, dist (u n x - F x) (u n y - F y) ≤
      ε * dist x y ^ (ν : ℝ)) → HolderWith ⟨ε, hε⟩ ν (⇑(u n) - ⇑F) := fun hε n h =>
    holderWith_iff_dist_le.2 fun x y => h x y
  obtain ⟨N, hN⟩ := key 1 one_pos
  have hFm : MemHolder ν ⇑F := by
    have h := memHolder_sub (u N).memHolder ⟨_, hhol zero_le_one N (hN N le_rfl).1⟩
    rwa [sub_sub_cancel] at h
  let G : HolderSpace ν X E := ⟨F, hFm⟩
  refine ⟨G, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := key (ε / 3) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hM n hn
  have h3 := (hhol (by positivity) n h1).nnholderNorm_le
  have h3' : (nnHolderNorm ν (⇑(u n) - ⇑F) : ℝ) ≤ ε / 3 := by exact_mod_cast h3
  rw [dist_eq_norm, norm_def]
  change ‖(u n).toBCF - F‖ + (nnHolderNorm ν (⇑(u n) - ⇑F) : ℝ) < ε
  rw [← dist_eq_norm]
  linarith

/-! ### Compactness of Hölder balls of a higher order -/

section Compact

variable [CompactSpace X] [ProperSpace E]

omit [CompactSpace X] [ProperSpace E] in
/-- The `ν`-Hölder constant of a difference `d` with `sup‖d‖ ≤ e` and `α`-Hölder constant `2M`,
`ν < α`: `[d]_ν ≤ 2e δ^{−ν} + 2M δ^{α−ν}` for every `δ > 0`. -/
private theorem dist_le_of_sup_of_holder {α : ℝ≥0} (hνα : ν < α) {d : X → E} {e M δ : ℝ}
    (hδ : 0 < δ) (he : ∀ x, ‖d x‖ ≤ e) (hd : ∀ x y, dist (d x) (d y) ≤ 2 * M * dist x y ^ (α : ℝ))
    (hM : 0 ≤ M) (x y : X) :
    dist (d x) (d y) ≤ (2 * e / δ ^ (ν : ℝ) + 2 * M * δ ^ ((α : ℝ) - ν)) * dist x y ^ (ν : ℝ) := by
  have hν0 : (0 : ℝ) ≤ ν := ν.2
  have hαν : (0 : ℝ) ≤ (α : ℝ) - ν := sub_nonneg.2 (le_of_lt (by exact_mod_cast hνα))
  have hδν : 0 < δ ^ (ν : ℝ) := Real.rpow_pos_of_pos hδ _
  have he0 : 0 ≤ e := (norm_nonneg _).trans (he x)
  have hdν : 0 ≤ dist x y ^ (ν : ℝ) := Real.rpow_nonneg dist_nonneg _
  have h2 : 0 ≤ 2 * M * δ ^ ((α : ℝ) - ν) * dist x y ^ (ν : ℝ) := by positivity
  rcases le_or_gt δ (dist x y) with hxy | hxy
  · have h1 : dist (d x) (d y) ≤ 2 * e := by
      rw [dist_eq_norm]; linarith [norm_sub_le (d x) (d y), he x, he y]
    have h3 : 2 * e ≤ 2 * e / δ ^ (ν : ℝ) * dist x y ^ (ν : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδν]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hxy hν0) (by positivity)
    rw [add_mul]; linarith
  · have hα : dist x y ^ (α : ℝ) = dist x y ^ ((α : ℝ) - ν) * dist x y ^ (ν : ℝ) := by
      have h0 : (0 : ℝ) < α := lt_of_le_of_lt hν0 (by exact_mod_cast hνα)
      rw [← Real.rpow_add' dist_nonneg (by linarith), sub_add_cancel]
    have h3 : dist x y ^ ((α : ℝ) - ν) ≤ δ ^ ((α : ℝ) - ν) :=
      Real.rpow_le_rpow dist_nonneg hxy.le hαν
    have h4 := hd x y
    rw [hα] at h4
    have h5 : 0 ≤ 2 * e / δ ^ (ν : ℝ) * dist x y ^ (ν : ℝ) := by positivity
    rw [add_mul]
    nlinarith [mul_le_mul_of_nonneg_right h3 (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hdν)]

/-- **`ν < α`: the functions with sup bound and `α`-Hölder constant `M` form a compact subset of
`C^{0,ν}(X; E)`**, `X` compact, `E` proper: by Arzelà–Ascoli a subsequence converges uniformly, and on
such a set the `ν`-Hölder seminorm of a difference is controlled by its sup norm,
`[d]_ν ≤ 2 sup‖d‖ δ^{−ν} + 2M δ^{α−ν}` for every `δ > 0`. -/
theorem isCompact_holderBall {α : ℝ≥0} (hνα : ν < α) (M : ℝ≥0) :
    IsCompact {g : HolderSpace ν X E | (∀ x, ‖g x‖ ≤ M) ∧ HolderWith M α g} := by
  set S := {g : HolderSpace ν X E | (∀ x, ‖g x‖ ≤ M) ∧ HolderWith M α g}
  have hα : (0 : ℝ) < α := lt_of_le_of_lt ν.2 (by exact_mod_cast hνα)
  have hA : IsCompact (closure (toBCF '' S)) := by
    refine arzela_ascoli (Metric.closedBall 0 M) (isCompact_closedBall 0 M) _ ?_ ?_
    · rintro _ x ⟨g, hg, rfl⟩
      simpa only [mem_closedBall_zero_iff, coe_toBCF] using hg.1 x
    · intro x₀
      rw [Metric.equicontinuousAt_iff_right]
      intro ε hε
      have ht : Filter.Tendsto (fun x => (M : ℝ) * dist x₀ x ^ (α : ℝ)) (nhds x₀) (nhds 0) := by
        have hc : Continuous fun x => (M : ℝ) * dist x₀ x ^ (α : ℝ) :=
          continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
            fun _ => Or.inr hα.le)
        simpa [Real.zero_rpow hα.ne'] using hc.tendsto x₀
      filter_upwards [ht.eventually (gt_mem_nhds hε)] with x hx
      rintro ⟨_, g, hg, rfl⟩
      exact ((holderWith_iff_dist_le.1 hg.2) x₀ x).trans_lt hx
  refine IsSeqCompact.isCompact fun u hu => ?_
  obtain ⟨F, -, φ, hφ, hF⟩ := hA.tendsto_subseq (x := fun k => (u k).toBCF)
    fun k => subset_closure ⟨u k, hu k, rfl⟩
  have hpt : ∀ x, Filter.Tendsto (fun k => u (φ k) x) Filter.atTop (nhds (F x)) := fun x =>
    ((continuous_eval_const x).tendsto F).comp hF
  have hb : ∀ x, ‖F x‖ ≤ M := fun x => le_of_tendsto' (hpt x).norm fun k => (hu _).1 x
  have hh : HolderWith M α F := holderWith_iff_dist_le.2 fun x y =>
    le_of_tendsto' ((hpt x).dist (hpt y)) fun k => holderWith_iff_dist_le.1 (hu _).2 x y
  let G : HolderSpace ν X E := ⟨F, MemHolder.of_le hh.memHolder hνα.le⟩
  refine ⟨G, ⟨hb, hh⟩, φ, hφ, Metric.tendsto_atTop.2 fun η hη => ?_⟩
  -- the scale `δ`
  have hαν : (0 : ℝ) < (α : ℝ) - ν := sub_pos.2 (by exact_mod_cast hνα)
  have ht2 : Filter.Tendsto (fun δ : ℝ => 2 * (M : ℝ) * δ ^ ((α : ℝ) - ν))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hc : Continuous fun δ : ℝ => 2 * (M : ℝ) * δ ^ ((α : ℝ) - ν) :=
      continuous_const.mul (Real.continuous_rpow_const hαν.le)
    simpa [Real.zero_rpow hαν.ne'] using hc.tendsto 0
  obtain ⟨δ, hδ, hδ0⟩ := ((ht2.eventually (gt_mem_nhds (by positivity : 0 < η / 3))).and
    self_mem_nhdsWithin).exists
  have hδ0 : (0 : ℝ) < δ := hδ0
  have hδν : 0 < δ ^ (ν : ℝ) := Real.rpow_pos_of_pos hδ0 _
  set ε := η / 3 / (1 + 2 / δ ^ (ν : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hF ε hε
  refine ⟨N, fun k hk => ?_⟩
  set e := dist (u (φ k)).toBCF F
  have he : e < ε := hN k hk
  have hsup : ∀ x, ‖(u (φ k) - G) x‖ ≤ e := fun x => by
    rw [sub_apply, ← dist_eq_norm]
    exact (u (φ k)).toBCF.dist_coe_le_dist (g := F) x
  have hd : ∀ x y, dist ((u (φ k) - G) x) ((u (φ k) - G) y) ≤
      2 * M * dist x y ^ (α : ℝ) := fun x y => by
    have hG : ∀ z, G z = F z := fun _ => rfl
    rw [sub_apply, sub_apply, dist_eq_norm, hG, hG,
      show u (φ k) x - F x - (u (φ k) y - F y) = (u (φ k) x - u (φ k) y) - (F x - F y) by abel]
    refine (norm_sub_le _ _).trans ?_
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith [holderWith_iff_dist_le.1 (hu (φ k)).2 x y, holderWith_iff_dist_le.1 hh x y]
  have hC : 0 ≤ 2 * e / δ ^ (ν : ℝ) + 2 * M * δ ^ ((α : ℝ) - ν) := by positivity
  have hH : HolderWith ⟨_, hC⟩ ν (u (φ k) - G) := holderWith_iff_dist_le.2 fun x y =>
    dist_le_of_sup_of_holder hνα hδ0 hsup hd M.2 x y
  have h1 : (nnHolderNorm ν (u (φ k) - G) : ℝ) ≤ 2 * e / δ ^ (ν : ℝ) + 2 * M * δ ^ ((α : ℝ) - ν) :=
    by exact_mod_cast hH.nnholderNorm_le
  have h2 : ‖(u (φ k) - G).toBCF‖ = e := by
    change ‖(u (φ k)).toBCF - F‖ = e
    rw [← dist_eq_norm]
  change dist (u (φ k)) G < η
  rw [dist_eq_norm, norm_def, h2]
  have h3 : e + 2 * e / δ ^ (ν : ℝ) < η / 3 := by
    have : e * (1 + 2 / δ ^ (ν : ℝ)) < ε * (1 + 2 / δ ^ (ν : ℝ)) :=
      mul_lt_mul_of_pos_right he (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at this
    calc e + 2 * e / δ ^ (ν : ℝ) = e * (1 + 2 / δ ^ (ν : ℝ)) := by ring
      _ < η / 3 := this
  linarith

/-- **A compact operator into `C^{0,ν}(X; E)`**: an operator `T` from a seminormed group into
`C^{0,ν}(X; E)`, `X` compact, `E` proper, gaining Hölder order, `T f` bounded by `C‖f‖` and
`α`-Hölder with constant `C‖f‖` for some `α > ν`, is compact. -/
theorem isCompactOperator_of_holderWith {F : Type*} [SeminormedAddCommGroup F]
    {T : F → HolderSpace ν X E} {α : ℝ≥0} (hνα : ν < α) {C : ℝ≥0}
    (hT : ∀ f, (∀ x, ‖T f x‖ ≤ C * ‖f‖) ∧ HolderWith (C * ‖f‖₊) α (T f)) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_exists_mem_nhds_image_subset_compact T).2
    ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos, _, isCompact_holderBall hνα C, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := (mem_ball_zero_iff.1 hf).le
  have hf1' : ‖f‖₊ ≤ 1 := hf1
  refine ⟨fun x => ((hT f).1 x).trans ?_, ?_⟩
  · simpa using mul_le_mul_of_nonneg_left hf1 C.2
  · exact holderOnWith_univ.1 ((holderOnWith_univ.2 (hT f).2).mono_const
      (mul_le_of_le_one_right C.2 hf1'))

end Compact

end HolderSpace

end ClassicalAnalysis
