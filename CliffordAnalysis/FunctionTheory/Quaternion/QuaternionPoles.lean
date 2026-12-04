/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionLaurentDirac
public import CliffordAnalysis.FunctionTheory.Quaternion.QuaternionAnnulusStokes

/-!
# Non-(k)-monogenic points, poles and residues

[Bra76b, §§4, 5 and 7]: non-left-`(k)`-monogenic points (`IsQuaternionNonMonogenicPoint`), isolated
ones (`IsQuaternionIsolatedPoint`), the terms of the second series of Laurent's expansion about a
point (`quaternionSecondSeriesTerm`), left-`(k)`-poles (`IsQuaternionPole`), essential points
(`IsQuaternionEssentialPoint`), left-`(k)`-meromorphic functions (`IsQuaternionMeromorphic`) and the
residue (`quaternionResidue`), with

* the data `G^{(m)}(u) = ∑_{j=m}^{k−1} ((c − u₀)^{j−m}/(j−m)!) Dʲf(u)` of a left-`(k)`-monogenic `f` are
  left monogenic (`quaternionDirac_outerData_eqOn_zero`), the sum telescoping to a multiple of `Dᵏf`;
* so by Cauchy's theorem on an annulus the residue does not depend on the sphere
  (`quaternionResidue_eq_of_annulus`) [Bra76b, Theorem 7.1];
* at a pole of the first order, `Res(0) = lim_{x→0} |x|² x f(x)` (`tendsto_quaternionResidue`)
  [Bra76b, Theorem 7.2].

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

local notation "ℍ" => Quaternion ℝ
local notation "𝔢" => euclideanSpaceEquiv 4

/-! ## Definitions -/

/-- **[Bra76b, Definition 4.1]**: `a` is a non-left-`(k)`-monogenic point of `f` iff there is no
open neighbourhood of `a` in which `f` is left-`(k)`-monogenic. -/
def IsQuaternionNonMonogenicPoint (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) :
    Prop :=
  ¬ ∃ V : Set (EuclideanPoint 4), IsOpen V ∧ a ∈ V ∧ ContDiffOn ℝ k f V ∧
    EqOn (quaternionDirac^[k] f) 0 V

/-- `f` is left-`(k)`-monogenic in the annuli `r < |x − a| < R`, `0 < r < R`. -/
def IsQuaternionMonogenicNear (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (R : ℝ) :
    Prop :=
  0 < R ∧ ∀ r, 0 < r → r < R → ContDiffOn ℝ k f (euclideanAnnulus a r R) ∧
    EqOn (quaternionDirac^[k] f) 0 (euclideanAnnulus a r R)

/-- **[Bra76b, Definition 4.2]**: the non-left-`(k)`-monogenic point `a` is isolated iff there is
`R` with `f` left-`(k)`-monogenic in `B(a, R) ∖ B̄(a, r)` however small `r > 0`. -/
def IsQuaternionIsolatedPoint (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) : Prop :=
  IsQuaternionNonMonogenicPoint k f a ∧ ∃ R, IsQuaternionMonogenicNear k f a R

/-- The term of degree `d` in Fueter's polynomials and `m` in `x₀ − a₀` of the second series of the
Laurent expansion of `f` about `a`, on the sphere `|u − a| = ρ`:
`∑_{s ∈ {1,2,3}^d} Q_s(x − a) ∫ z_s(u − a) dσ_u ∑_{j=m}^{k−1} ((−(u₀ − a₀))^{j−m}/(j−m)!) Dʲf(u)`. -/
def quaternionSecondSeriesTerm (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (ρ : ℝ)
    (m d : ℕ) (x : EuclideanPoint 4) : ℍ :=
  ∑ s : Fin d → Fin 3, quaternionOuterFunction s (x - a) *
    quaternionBallFlux a ρ (fun u => fueterProduct s (u - a)) fun u =>
      ∑ j ∈ Finset.Ico m k, ((-(u 0 - a 0)) ^ (j - m) / (j - m).factorial) •
        (quaternionDirac^[j] f) u

/-- **[Bra76b, Definition 4.3]**: `a` is a left-`(k)`-pole of order `p > 0` of `f` iff it is an
isolated non-left-`(k)`-monogenic point and the second series of `f` breaks off from `n ≥ p`: its
terms of degree `n ≥ p` in Fueter's polynomials vanish, on every sphere of the annulus. -/
def IsQuaternionPole (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (p : ℕ) : Prop :=
  0 < p ∧ IsQuaternionNonMonogenicPoint k f a ∧ ∃ R, IsQuaternionMonogenicNear k f a R ∧
    ∀ ρ, 0 < ρ → ρ < R → ∀ m < k, ∀ d, p ≤ d → ∀ x, x ≠ a →
      quaternionSecondSeriesTerm k f a ρ m d x = 0

/-- **[Bra76b, Definition 4.4]**: an isolated non-left-`(k)`-monogenic point is essential iff the
second series does not break off. -/
def IsQuaternionEssentialPoint (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) : Prop :=
  IsQuaternionIsolatedPoint k f a ∧ ∀ p, ¬ IsQuaternionPole k f a p

/-- **[Bra76b, Definition 5.1]**: `f` is left-`(k)`-meromorphic in `Ω` iff there is `S ⊆ Ω` without
accumulation point in `Ω`, `f` left-`(k)`-monogenic in `Ω ∖ S` and with a left-`(k)`-pole at each
point of `S`. -/
def IsQuaternionMeromorphic (k : ℕ) (f : EuclideanPoint 4 → ℍ) (Ω : Set (EuclideanPoint 4)) : Prop :=
  ∃ S ⊆ Ω, (∀ a ∈ Ω, ¬ AccPt a (𝓟 S)) ∧ ContDiffOn ℝ k f (Ω \ S) ∧
    EqOn (quaternionDirac^[k] f) 0 (Ω \ S) ∧ ∀ a ∈ S, ∃ p, IsQuaternionPole k f a p

/-- **[Bra76b, Definition 7.1]**, with Theorem 7.1's formula: the residue
`Res(a) = (1/ω₄) ∫_{|u−a|=ρ} dσ_u ∑_{j<k} ((−u₀)ʲ/j!) Dʲf(u)`, `ω₄ = 2π²`. -/
def quaternionResidue (k : ℕ) (f : EuclideanPoint 4 → ℍ) (a : EuclideanPoint 4) (ρ : ℝ) : ℍ :=
  (2 * Real.pi ^ 2)⁻¹ • quaternionBallFlux a ρ (fun _ => 1) fun u =>
    ∑ j ∈ Finset.range k, ((-u 0) ^ j / j.factorial) • (quaternionDirac^[j] f) u

/-! ## The data of the outer integrals are monogenic -/

theorem hasDerivAt_sub_pow_div (c : ℝ) (l : ℕ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => (c - t) ^ (l + 1) / ((l + 1).factorial : ℝ))
      (-((c - t) ^ l / (l.factorial : ℝ))) t := by
  have h1 : HasDerivAt (fun t : ℝ => c - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub c
  have h2 := (h1.pow (l + 1)).div_const ((l + 1).factorial : ℝ)
  convert h2 using 1
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- **The data `G^{(m)}` are left monogenic**: for `f` smooth with `Dᵏf = 0` on an open `V`,
`D ∑_{j=m}^{k−1} ((c − u₀)^{j−m}/(j−m)!) Dʲf(u) = 0` there, the sum telescoping to
`((c − u₀)^{k−1−m}/(k−1−m)!) Dᵏf(u)`. -/
theorem quaternionDirac_outerData_eqOn_zero {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {V : Set (EuclideanPoint 4)} (hV : IsOpen V) (hf : ContDiffOn ℝ ∞ f V)
    (hD : EqOn (quaternionDirac^[k] f) 0 V) (c : ℝ) (m : ℕ) :
    EqOn (quaternionDirac fun u => ∑ j ∈ Finset.Ico m k,
      ((c - u 0) ^ (j - m) / ((j - m).factorial : ℝ)) • (quaternionDirac^[j] f) u) 0 V := by
  intro y hy
  set F : ℕ → EuclideanPoint 4 → ℍ := fun j => quaternionDirac^[j] f
  have hFd : ∀ j, DifferentiableAt ℝ (F j) y := fun j =>
    ((contDiffOn_quaternionDirac_iterate (m := 1) j hV
      (hf.of_le (by exact_mod_cast le_top))).differentiableOn one_ne_zero y hy).differentiableAt
      (hV.mem_nhds hy)
  set ψ : ℕ → ℝ → ℝ := fun i t => (c - t) ^ i / (i.factorial : ℝ)
  have hfun : (fun u => ∑ j ∈ Finset.Ico m k,
      ((c - u 0) ^ (j - m) / ((j - m).factorial : ℝ)) • (quaternionDirac^[j] f) u) =
      fun u => ∑ i ∈ Finset.range (k - m), ψ i (u 0) • F (m + i) u := by
    funext u
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ψ, F, Nat.add_sub_cancel_left]
  have hdiff : ∀ i ∈ Finset.range (k - m),
      DifferentiableAt ℝ (fun u : EuclideanPoint 4 => ψ i (u 0) • F (m + i) u) y := fun i _ => by
    have hψ : DifferentiableAt ℝ (fun u : EuclideanPoint 4 => ψ i (u 0)) y := by
      simp only [ψ]; fun_prop
    exact hψ.smul (hFd (m + i))
  rw [hfun, quaternionDirac_finset_sum_apply (s := Finset.range (k - m))
    (F := fun i u => ψ i (u 0) • F (m + i) u) hdiff]
  -- each term
  have hterm : ∀ i, quaternionDirac (fun u => ψ i (u 0) • F (m + i) u) y =
      (if i = 0 then 0 else -(ψ (i - 1) (y 0) • F (m + (i - 1) + 1) y)) +
        ψ i (y 0) • F (m + i + 1) y := fun i => by
    rcases i with _ | l
    · have hc : (fun u => ψ 0 (u 0) • F (m + 0) u) = F (m + 0) := by
        funext u; simp [ψ]
      rw [hc]
      simp only [↓reduceIte, zero_add, ψ, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_smul, F]
      rw [← Function.iterate_succ_apply' quaternionDirac]
    · rw [quaternionDirac_smul_axis (hasDerivAt_sub_pow_div c l (y 0)) (hFd (m + (l + 1)))]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, neg_smul, F, ψ,
        ← Nat.add_assoc, Function.iterate_succ_apply']
  simp only [hterm, Pi.zero_apply]
  -- telescoping
  have htel : ∀ N, ∑ i ∈ Finset.range (N + 1), ((if i = 0 then 0 else
      -(ψ (i - 1) (y 0) • F (m + (i - 1) + 1) y)) + ψ i (y 0) • F (m + i + 1) y) =
      ψ N (y 0) • F (m + N + 1) y := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      abel
  rcases Nat.eq_zero_or_pos (k - m) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨N, hN⟩ : ∃ N, k - m = N + 1 := ⟨k - m - 1, by omega⟩
    rw [hN, htel]
    have hk : m + N + 1 = k := by omega
    rw [hk]
    simp only [F, hD hy, Pi.zero_apply, smul_zero]

/-! ## The residue -/

/-- **The residue does not depend on the sphere** [Bra76b, Theorem 7.1]: for `f`
left-`(k)`-monogenic near the closed annulus `ρ₁ ≤ |u − a| ≤ ρ₂`,
`∫_{|u−a|=ρ₁} dσ G^{(0)} = ∫_{|u−a|=ρ₂} dσ G^{(0)}`, by Cauchy's theorem on the annulus. -/
theorem quaternionResidue_eq_of_annulus {k : ℕ} {f : EuclideanPoint 4 → ℍ} {a : EuclideanPoint 4}
    {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h12 : ρ₁ < ρ₂) {U : Set (EuclideanPoint 4)} (hU : IsOpen U)
    (hsub : euclideanClosedAnnulus a ρ₁ ρ₂ ⊆ U) (hf : ContDiffOn ℝ k f U)
    (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    quaternionResidue k f a ρ₁ = quaternionResidue k f a ρ₂ := by
  have hs : ContDiffOn ℝ ∞ f U := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
  set G : EuclideanPoint 4 → ℍ := fun u =>
    ∑ j ∈ Finset.range k, ((-u 0) ^ j / j.factorial) • (quaternionDirac^[j] f) u
  have hG : G = fun u => ∑ j ∈ Finset.Ico 0 k,
      (((0 : ℝ) - u 0) ^ (j - 0) / ((j - 0).factorial : ℝ)) • (quaternionDirac^[j] f) u := by
    funext u
    simp only [G, Finset.range_eq_Ico, Nat.sub_zero, zero_sub]
  have hGs : ContDiffOn ℝ 1 G U := by
    refine ContDiffOn.sum fun j _ => ContDiffOn.smul (f := fun x : EuclideanPoint 4 => (-x 0) ^ j /
      (j.factorial : ℝ)) (g := fun x => (quaternionDirac^[j] f) x) ?_ ?_
    · exact (by fun_prop : ContDiff ℝ 1 fun x : EuclideanPoint 4 => (-x 0) ^ j /
        (j.factorial : ℝ)).contDiffOn
    · exact contDiffOn_quaternionDirac_iterate (m := 1) j hU (hs.of_le (by exact_mod_cast le_top))
  have hGD : EqOn (quaternionDirac G) 0 U := by
    rw [hG]; exact quaternionDirac_outerData_eqOn_zero hU hs hD 0 0
  have h1D : EqOn (quaternionRightDirac fun _ : EuclideanPoint 4 => (1 : ℍ)) 0 U := fun y _ => by
    simp [quaternionRightDirac, quaternionPartial]
  simp only [quaternionResidue]
  rw [quaternionBallFlux_eq_of_annulus h1 h12 hU hsub contDiffOn_const hGs h1D hGD]

/-- **[Bra76b, Theorem 7.1]** at an isolated point: on all spheres `|u − a| = ρ`, `0 < ρ < R`,
the residue is the same. -/
theorem quaternionResidue_eq_of_monogenicNear {k : ℕ} {f : EuclideanPoint 4 → ℍ}
    {a : EuclideanPoint 4} {R : ℝ} (hf : IsQuaternionMonogenicNear k f a R) {ρ ρ' : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R) (hρ' : 0 < ρ') (hρ'R : ρ' < R) :
    quaternionResidue k f a ρ = quaternionResidue k f a ρ' := by
  have key : ∀ r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < R →
      quaternionResidue k f a r₁ = quaternionResidue k f a r₂ := fun r₁ r₂ h1 h12 h2 => by
    obtain ⟨hfU, hDU⟩ := hf.2 (r₁ / 2) (by positivity) (by linarith)
    have hU : IsOpen (euclideanAnnulus a (r₁ / 2) R) := isOpen_euclideanAnnulus a _ _
    exact quaternionResidue_eq_of_annulus h1 h12 hU
      (fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 h2⟩) hfU hDU
  rcases lt_trichotomy ρ ρ' with h | h | h
  · exact key ρ ρ' hρ h hρ'R
  · rw [h]
  · exact (key ρ' ρ hρ' h hρR).symm

/-- **[Bra76b, Definition 7.1]**: the first term of the second series about `0` is
`(x̄/|x|⁴) Res(0)`. -/
theorem neg_quaternionSecondSeriesTerm_zero_zero (k : ℕ) (f : EuclideanPoint 4 → ℍ) (ρ : ℝ)
    (x : EuclideanPoint 4) :
    -quaternionSecondSeriesTerm k f 0 ρ 0 0 x =
      (euclideanNormSq x ^ 2)⁻¹ • (star (quaternionPoint x) * quaternionResidue k f 0 ρ) := by
  simp only [quaternionSecondSeriesTerm, Finset.univ_unique, Finset.sum_singleton, sub_zero,
    Pi.zero_apply, quaternionResidue]
  simp only [quaternionOuterFunction, quaternionPartialWord, zero_add, pow_one, neg_smul,
    neg_mul, neg_neg, quaternionKernel, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, Finset.range_eq_Ico, Nat.sub_zero, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  field_simp

/-! ## The residue at a pole of the first order -/

/-- `|x|² x g₁(x) = 1/ω₄` off the origin. -/
theorem euclideanNormSq_smul_quaternionPoint_mul_quaternionKernel_one {x : EuclideanPoint 4}
    (hx : x ≠ 0) :
    euclideanNormSq x • (quaternionPoint x * quaternionKernel 1 x) =
      (2 * Real.pi ^ 2)⁻¹ • (1 : ℍ) := by
  have hN : euclideanNormSq x ≠ 0 := by
    rw [← sq_euclideanNorm]; exact pow_ne_zero 2 (euclideanNorm_pos_of_ne_zero hx).ne'
  have hq : quaternionPoint x * star (quaternionPoint x) = ((euclideanNormSq x : ℝ) : ℍ) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_def']
    simp [quaternionPoint, euclideanNormSq, Fin.sum_univ_four]
  simp only [quaternionKernel, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_smul_comm, hq, smul_smul]
  rw [show ((euclideanNormSq x : ℝ) : ℍ) = euclideanNormSq x • (1 : ℍ) by ext <;> simp, smul_smul]
  congr 1
  field_simp

/-- The term of degree `0` of the outer series: `(x₀ᵐ/m!) Q_∅(x) ∫ dσ G^{(m)} = −(x₀ᵐ/m!) g₁(x) β_m`. -/
theorem quaternionOuterGroup_zero (k : ℕ) (G : ℕ → EuclideanPoint 4 → ℍ) (r : ℝ) (m : ℕ)
    (x : EuclideanPoint 4) :
    quaternionOuterGroup k G r m 0 x = axisPower m (x 0) •
      -(quaternionKernel 1 x * quaternionBallFlux 0 r (fun _ => 1) (quaternionOuterData k G m)) := by
  simp only [quaternionOuterGroup, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one,
    Finset.univ_unique, Finset.sum_singleton]
  congr 1
  have h1 : ∀ s : Fin 0 → Fin 3, fueterProduct s = fun _ => 1 := fun s => by
    funext u; simp [fueterProduct]
  simp only [h1]
  simp [quaternionOuterFunction, quaternionPartialWord, neg_mul]

/-- The outer groups of `Dʲf` are the terms of the second series about `0`. -/
theorem quaternionOuterGroup_eq_secondSeriesTerm (k : ℕ) (f : EuclideanPoint 4 → ℍ) (r : ℝ)
    (m d : ℕ) (x : EuclideanPoint 4) :
    quaternionOuterGroup k (fun j => quaternionDirac^[j] f) r m d x =
      (axisPower m (x 0) * (d.factorial : ℝ)⁻¹) • quaternionSecondSeriesTerm k f 0 r m d x := by
  unfold quaternionOuterGroup quaternionSecondSeriesTerm quaternionOuterData
  simp only [sub_zero, Pi.zero_apply]

/-- **The residue at a pole of the first order** [Bra76b, Theorem 7.2]: if `0` is a left-`(k)`-pole
of the first order of `f`, `Res(0) = lim_{x→0} |x|² x f(x)`. -/
theorem tendsto_quaternionResidue {k : ℕ} (hk : 0 < k) {f : EuclideanPoint 4 → ℍ}
    (hp : IsQuaternionPole k f 0 1) :
    ∃ R > 0, ∀ ρ, 0 < ρ → ρ < R → Tendsto (fun x => euclideanNormSq x • (quaternionPoint x * f x))
      (𝓝[≠] 0) (𝓝 (quaternionResidue k f 0 ρ)) := by
  obtain ⟨-, -, R, ⟨hR, hmono⟩, hvan⟩ := hp
  refine ⟨R, hR, fun ρ hρ hρR => ?_⟩
  set G : ℕ → EuclideanPoint 4 → ℍ := fun j => quaternionDirac^[j] f
  set R₁ := (ρ + R) / 2
  have hρR₁ : ρ < R₁ := by simp only [R₁]; linarith
  have hR₁R : R₁ < R := by simp only [R₁]; linarith
  have hR₁ : 0 < R₁ := hρ.trans hρR₁
  have hann : ∀ r, 0 < r → r < R → IsOpen (euclideanAnnulus (0 : EuclideanPoint 4) r R) := fun r _ _ =>
    (isOpen_lt continuous_const (continuous_euclideanNorm.comp (by fun_prop))).inter
      (isOpen_lt (continuous_euclideanNorm.comp (by fun_prop)) continuous_const)
  -- the coefficients `β_m` do not depend on the sphere
  set β : ℕ → ℍ := fun m => quaternionBallFlux 0 ρ (fun _ => 1) (quaternionOuterData k G m)
  have hβ12 : ∀ m r₁ r₂, 0 < r₁ → r₁ < r₂ → r₂ < R →
      quaternionBallFlux 0 r₁ (fun _ => 1) (quaternionOuterData k G m) =
        quaternionBallFlux 0 r₂ (fun _ => 1) (quaternionOuterData k G m) := by
    intro m r₁ r₂ h1 h12 h2R
    obtain ⟨hf, hD⟩ := hmono (r₁ / 2) (by positivity) (by linarith)
    have hU := hann (r₁ / 2) (by positivity) (by linarith)
    have hs : ContDiffOn ℝ ∞ f (euclideanAnnulus 0 (r₁ / 2) R) :=
      contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
    have hO : quaternionOuterData k G m = fun u => ∑ j ∈ Finset.Ico m k,
        ((0 - u 0) ^ (j - m) / ((j - m).factorial : ℝ)) • (quaternionDirac^[j] f) u := by
      funext u; simp only [quaternionOuterData, G, zero_sub]
    have hOs : ContDiffOn ℝ 1 (quaternionOuterData k G m) (euclideanAnnulus 0 (r₁ / 2) R) := by
      refine ContDiffOn.sum fun j _ => ContDiffOn.smul (f := fun x : EuclideanPoint 4 =>
        (-x 0) ^ (j - m) / ((j - m).factorial : ℝ)) (g := fun x => (quaternionDirac^[j] f) x) ?_ ?_
      · exact (by fun_prop : ContDiff ℝ 1 fun x : EuclideanPoint 4 => (-x 0) ^ (j - m) /
          ((j - m).factorial : ℝ)).contDiffOn
      · exact contDiffOn_quaternionDirac_iterate (m := 1) j hU (hs.of_le (by exact_mod_cast le_top))
    have hOD : EqOn (quaternionDirac (quaternionOuterData k G m)) 0
        (euclideanAnnulus 0 (r₁ / 2) R) := by
      rw [hO]; exact quaternionDirac_outerData_eqOn_zero hU hs hD 0 m
    have h1D : EqOn (quaternionRightDirac fun _ : EuclideanPoint 4 => (1 : ℍ)) 0
        (euclideanAnnulus 0 (r₁ / 2) R) := fun y _ => by
      simp [quaternionRightDirac, quaternionPartial]
    exact (quaternionBallFlux_eq_of_annulus h1 h12 hU (fun y hy => ⟨by linarith [hy.1],
      lt_of_le_of_lt hy.2 h2R⟩) contDiffOn_const hOs h1D hOD).symm
  have hβ : ∀ m r, 0 < r → r < R →
      quaternionBallFlux 0 r (fun _ => 1) (quaternionOuterData k G m) = β m := by
    intro m r hr hrR
    rcases lt_trichotomy r ρ with h | h | h
    · exact hβ12 m r ρ hr h hρR
    · rw [h]
    · exact (hβ12 m ρ r hρ h hrR).symm
  -- the inner part
  obtain ⟨hfR, hDR⟩ := hmono (ρ / 2) (by positivity) (by linarith)
  have hUR := hann (ρ / 2) (by positivity) (by linarith)
  obtain ⟨h2s, -⟩ := quaternionCauchyTypeIntegral_dirac_spec (c := 0) (k := k) hR₁ hUR
    (fun u hu => ⟨by simp only [sub_zero] at hu; rw [sub_zero, hu]; linarith,
      by simp only [sub_zero] at hu; rw [sub_zero, hu]; exact hR₁R⟩)
    (hfR.of_le (by exact_mod_cast Nat.sub_le k 1))
  set F₂ := quaternionCauchyTypeIntegral k 0 R₁ G
  have h0B : (0 : EuclideanPoint 4) ∈ {y : EuclideanPoint 4 | euclideanNorm (y - 0) ≠ R₁} := by
    change euclideanNorm (0 - 0) ≠ R₁
    rw [sub_zero, show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from (map_zero _).symm,
      euclideanNorm_euclideanSpaceEquiv, norm_zero]
    exact hR₁.ne
  have hF₂c : ContinuousAt F₂ 0 := (h2s.continuousOn.continuousAt
    ((isOpen_ne_fun (continuous_euclideanNorm.comp (by fun_prop)) continuous_const).mem_nhds h0B))
  set E : EuclideanPoint 4 → ℍ := fun y => euclideanNormSq y • (quaternionPoint y * F₂ y) +
    (2 * Real.pi ^ 2)⁻¹ • ∑ m ∈ Finset.range k, axisPower m (y 0) • β m
  have hEc : ContinuousAt E 0 := by
    have hN : Continuous fun y : EuclideanPoint 4 => euclideanNormSq y := by
      simp only [euclideanNormSq]; fun_prop
    have ha : ∀ m, Continuous fun y : EuclideanPoint 4 => axisPower m (y 0) := fun m => by
      simp only [axisPower]; fun_prop
    have hS : Continuous fun y : EuclideanPoint 4 => ∑ m ∈ Finset.range k, axisPower m (y 0) • β m :=
      continuous_finsetSum _ fun m _ =>
        ((ha m).smul continuous_const :
          Continuous fun y : EuclideanPoint 4 => axisPower m (y 0) • β m)
    have h1 : ContinuousAt (fun y => euclideanNormSq y • (quaternionPoint y * F₂ y)) 0 :=
      hN.continuousAt.smul (continuous_quaternionPoint.continuousAt.mul hF₂c)
    have h2 : ContinuousAt (fun y : EuclideanPoint 4 => (2 * Real.pi ^ 2)⁻¹ •
        ∑ m ∈ Finset.range k, axisPower m (y 0) • β m) 0 :=
      (hS.const_smul ((2 * Real.pi ^ 2)⁻¹)).continuousAt
    exact h1.add h2
  have hE0 : E 0 = quaternionResidue k f 0 ρ := by
    simp only [E, quaternionResidue]
    have hN0 : euclideanNormSq (0 : EuclideanPoint 4) = 0 := by simp [euclideanNormSq]
    rw [hN0, zero_smul, zero_add, Finset.sum_eq_single 0]
    · simp only [axisPower, Pi.zero_apply, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        one_smul, β]
      congr 2
      funext u
      simp only [quaternionOuterData, G, Finset.range_eq_Ico, Nat.sub_zero]
    · intro m _ hm
      simp [axisPower, zero_pow hm]
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  rw [← hE0]
  refine (hEc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  -- near `0`, the expression is `E`
  have hnb : {y : EuclideanPoint 4 | euclideanNorm y < R₁} ∈ 𝓝 (0 : EuclideanPoint 4) :=
    (isOpen_lt continuous_euclideanNorm continuous_const).mem_nhds (by
      change euclideanNorm (0 : EuclideanPoint 4) < R₁
      rw [show (0 : EuclideanPoint 4) = euclideanSpaceEquiv 4 0 from
        (map_zero _).symm, euclideanNorm_euclideanSpaceEquiv, norm_zero]; exact hR₁)
  filter_upwards [nhdsWithin_le_nhds hnb, self_mem_nhdsWithin] with x hxR hx0
  have hx0' : x ≠ 0 := hx0
  have hxpos := euclideanNorm_pos_of_ne_zero hx0'
  set r₁ := euclideanNorm x / 2
  have hr₁ : 0 < r₁ := by positivity
  have hr₁x : r₁ < euclideanNorm x := by simp only [r₁]; linarith
  have hr₁R : r₁ < R := by linarith [show euclideanNorm x < R₁ from hxR]
  obtain ⟨hfU, hDU⟩ := hmono (r₁ / 2) (by positivity) (by linarith)
  have hU := hann (r₁ / 2) (by positivity) (by linarith)
  have hsub : euclideanClosedAnnulus (0 : EuclideanPoint 4) r₁ R₁ ⊆ euclideanAnnulus 0 (r₁ / 2) R :=
    fun y hy => ⟨by linarith [hy.1], lt_of_le_of_lt hy.2 hR₁R⟩
  have hxA : x ∈ euclideanAnnulus (0 : EuclideanPoint 4) r₁ R₁ := by
    refine ⟨by rw [sub_zero]; exact hr₁x, by rw [sub_zero]; exact hxR⟩
  have hfx := eq_sum_quaternionBallFlux_sub_annulus hk hr₁ hxA hU hsub hfU hDU
  have hF₁ : HasSum (fun n => ∑ m ∈ Finset.range (min k (n + 1)),
      quaternionOuterGroup k G r₁ m (n - m) x) (quaternionCauchyTypeIntegral k 0 r₁ G x) :=
    hasSum_quaternionOuterGroup hr₁ (continuous_quaternionDirac_iterate_sphere hr₁ hU
      (fun u hu => hsub ⟨by rw [sub_zero, hu], by rw [sub_zero, hu]; linarith⟩)
      (hfU.of_le (by exact_mod_cast Nat.sub_le k 1))) hr₁x
  have hterm : ∀ n, ∑ m ∈ Finset.range (min k (n + 1)), quaternionOuterGroup k G r₁ m (n - m) x =
      if n ∈ Finset.range k then quaternionOuterGroup k G r₁ n 0 x else 0 := by
    intro n
    have hz : ∀ m, m < k → m < n → quaternionOuterGroup k G r₁ m (n - m) x = 0 := fun m hm hmn => by
      rw [quaternionOuterGroup_eq_secondSeriesTerm, hvan r₁ hr₁ hr₁R m hm (n - m) (by omega) x hx0',
        smul_zero]
    split_ifs with hn
    · rw [Finset.sum_eq_single n]
      · rw [Nat.sub_self]
      · intro m hm hmn
        have := Finset.mem_range.1 hm
        exact hz m (by omega) (by omega)
      · intro h; exact absurd (Finset.mem_range.2 (by have := Finset.mem_range.1 hn; omega)) h
    · refine Finset.sum_eq_zero fun m hm => ?_
      have := Finset.mem_range.1 hm
      simp only [Finset.mem_range, not_lt] at hn
      exact hz m (by omega) (by omega)
  have hF₁x : quaternionCauchyTypeIntegral k 0 r₁ G x =
      ∑ n ∈ Finset.range k, quaternionOuterGroup k G r₁ n 0 x := by
    refine (hF₁.congr_fun fun n => (hterm n).symm).unique ?_
    have h := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range k)
      (f := fun n => if n ∈ Finset.range k then quaternionOuterGroup k G r₁ n 0 x else 0)
      fun n hn => by simp [hn]
    convert h using 1
    exact Finset.sum_congr rfl fun n hn => by simp [hn]
  have hfx' : f x = F₂ x - quaternionCauchyTypeIntegral k 0 r₁ G x := by
    rw [hfx]
    simp only [F₂, G, quaternionCauchyTypeIntegral, smul_sub, Finset.sum_sub_distrib]
  -- the computation
  simp only [E]
  rw [hfx', hF₁x, mul_sub, smul_sub, Finset.mul_sum, Finset.smul_sum, Finset.smul_sum]
  simp only [quaternionOuterGroup_zero, hβ _ r₁ hr₁ hr₁R, mul_smul_comm, smul_comm (euclideanNormSq x),
    mul_neg, smul_neg]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [neg_neg, ← mul_assoc, ← smul_mul_assoc,
    euclideanNormSq_smul_quaternionPoint_mul_quaternionKernel_one hx0', smul_mul_assoc, one_mul,
    smul_comm]

/-! ## The residue theorem -/

/-- **The residue theorem** [Bra76b, Theorem 7.3], on a ball: for `f` left-`(k)`-monogenic near a
closed ball `|x − c| ≤ R` minus finitely many distinct points `a_j` of the open ball,
`∫_{|x−c|=R} dσ_x ∑_{j<k} ((−x₀)ʲ/j!) Dʲf(x) = ω₄ ∑_j Res(a_j)`, the residues on all small spheres. -/
theorem quaternionBallFlux_eq_sum_quaternionResidue {k : ℕ} {ι : Type*} (s : Finset ι)
    {c : EuclideanPoint 4} {R : ℝ} (hR : 0 < R) {a : ι → EuclideanPoint 4} (ha : Set.InjOn a s)
    (hin : ∀ j ∈ s, a j ∈ euclideanBall c R) {f : EuclideanPoint 4 → ℍ}
    {U : Set (EuclideanPoint 4)} (hU : IsOpen U) (hsub : euclideanClosedBall c R \ a '' s ⊆ U)
    (hf : ContDiffOn ℝ k f U) (hD : EqOn (quaternionDirac^[k] f) 0 U) :
    ∀ᶠ ρ in 𝓝[>] 0, quaternionBallFlux c R (fun _ => 1)
      (fun x => ∑ j ∈ Finset.range k, ((-x 0) ^ j / j.factorial) • (quaternionDirac^[j] f) x) =
        (2 * Real.pi ^ 2) • ∑ j ∈ s, quaternionResidue k f (a j) ρ := by
  classical
  set G : EuclideanPoint 4 → ℍ := fun x =>
    ∑ j ∈ Finset.range k, ((-x 0) ^ j / j.factorial) • (quaternionDirac^[j] f) x
  have hs : ContDiffOn ℝ ∞ f U := contDiffOn_of_quaternionDirac_iterate_eqOn_zero hU hf hD
  have hGs : ContDiffOn ℝ 1 G U := by
    refine ContDiffOn.sum fun j _ => ContDiffOn.smul (f := fun x : EuclideanPoint 4 => (-x 0) ^ j /
      (j.factorial : ℝ)) (g := fun x => (quaternionDirac^[j] f) x) ?_ ?_
    · exact (by fun_prop : ContDiff ℝ 1 fun x : EuclideanPoint 4 => (-x 0) ^ j /
        (j.factorial : ℝ)).contDiffOn
    · exact contDiffOn_quaternionDirac_iterate (m := 1) j hU (hs.of_le (by exact_mod_cast le_top))
  have hGD : EqOn (quaternionDirac G) 0 U := by
    have hG : G = fun u => ∑ j ∈ Finset.Ico 0 k,
        (((0 : ℝ) - u 0) ^ (j - 0) / ((j - 0).factorial : ℝ)) • (quaternionDirac^[j] f) u := by
      funext u
      simp only [G, Finset.range_eq_Ico, Nat.sub_zero, zero_sub]
    rw [hG]; exact quaternionDirac_outerData_eqOn_zero hU hs hD 0 0
  -- small radii work
  have hball : ∀ j ∈ s, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), euclideanClosedBall (a j) ρ ⊆ euclideanBall c R :=
    fun j hj => by
      have hj' : euclideanNorm (a j - c) < R := hin j hj
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < R - euclideanNorm (a j - c) by linarith)]
        with ρ hρ y hy
      have hy' : euclideanNorm (y - a j) ≤ ρ := hy
      change euclideanNorm (y - c) < R
      calc euclideanNorm (y - c) = euclideanNorm ((y - a j) + (a j - c)) := by congr 1; abel
        _ ≤ euclideanNorm (y - a j) + euclideanNorm (a j - c) := euclideanNorm_add_le _ _
        _ < R := by linarith [hρ.2]
  have hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      Disjoint (euclideanClosedBall (a i) ρ) (euclideanClosedBall (a j) ρ) := by
    intro i hi j hj hij
    have hne : a i ≠ a j := fun h => hij (ha hi hj h)
    have hpos : 0 < euclideanNorm (a i - a j) :=
      euclideanNorm_pos_of_ne_zero (n := 4) (sub_ne_zero.2 hne)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < euclideanNorm (a i - a j) / 2 by linarith)]
      with ρ hρ
    refine Set.disjoint_left.2 fun y hyi hyj => ?_
    have h1 : euclideanNorm (y - a i) ≤ ρ := hyi
    have h2 : euclideanNorm (y - a j) ≤ ρ := hyj
    have : euclideanNorm (a i - a j) ≤ euclideanNorm (y - a i) + euclideanNorm (y - a j) := by
      calc euclideanNorm (a i - a j) = euclideanNorm ((a i - y) + (y - a j)) := by congr 1; abel
        _ ≤ euclideanNorm (a i - y) + euclideanNorm (y - a j) := euclideanNorm_add_le _ _
        _ = _ := by rw [euclideanNorm_sub_comm]
    linarith [hρ.2]
  have hall : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ ∧ (∀ j ∈ s, euclideanClosedBall (a j) ρ ⊆ euclideanBall c R) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
        Disjoint (euclideanClosedBall (a i) ρ) (euclideanClosedBall (a j) ρ) := by
    have hp : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), 0 < ρ := eventually_mem_nhdsWithin
    refine hp.and ((Filter.eventually_all_finset s).2 hball |>.and ?_)
    refine (Filter.eventually_all_finset s).2 fun i hi => (Filter.eventually_all_finset s).2
      fun j hj => ?_
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · filter_upwards [hpair i hi j hj hij] with ρ hρ _ using hρ
  filter_upwards [hall] with ρ ⟨hρ, hin', hdisj⟩
  rw [quaternionBallFlux_one_eq_sum s hR (r := fun _ => ρ) (fun _ _ => hρ) hin' hdisj hU hsub hGs hGD,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [quaternionResidue, smul_smul]
  rw [mul_inv_cancel₀ (by positivity), one_smul]

end CliffordAnalysis
