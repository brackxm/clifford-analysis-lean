/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
import CliffordAnalysis.CKSmooth.RadonDomainsOptimal
import CliffordAnalysis.CKSmooth.AnalyticCKExtension

/-!
# An optimal Cauchy–Kowalewski extension: the polydisc and `Π̃(R)`

[BDS82, 33.16, Theorem, p. 294] is an optimal version of the CK extension theorem 14.2: for `f`
holomorphic in the polydisc `Λ(R) = {z ∈ ℂⁿ : |zⱼ| < Rⱼ}` [BDS82, 33.2, p. 285], the restriction
`f(x)` to `ℝⁿ` has a unique left monogenic extension `f*` to
`Π̃(R) = {|x₀| + |xⱼ| < Rⱼ, j = 1, …, n}`, whose multiple Taylor series about the origin
converges absolutely in `Π̃(R)`, a domain optimal with respect to absolute convergence
([BDS82, 33.15, p. 293], `isAbsConvOptimal_radonDomainTilde`). The source gives the cases
`Λ̃(R) ↦ Π(R)` and `B*(0, R) ↦ Π*(R⁻¹)` as well.

Formalized here, at the level of functions, is the case `Λ(R) ↦ Π̃(R)`. The datum is the
multiple power series `f(x) = ∑_α x^α a_α` with `∑_α |a_α| r^α < ∞` for every `0 ≤ rⱼ < Rⱼ`,
which is how a function holomorphic in `Λ(R)` is given at the level of its coefficients; the
CK extension is `f* = ∑_α V_α(x₀, x) a_α` of `CKSmooth/AnalyticCKExtension.lean`
(`ckAnalyticSeries`). The theorem `ckAnalyticSeries_radonDomainTilde` states:

* `f*` is left monogenic on `Π̃(R)` and is `f` on `x₀ = 0`;
* one family `b_β`, `β ∈ ℕ^{n+1}`, has `∑_β |x^β b_β| < ∞` and `∑_β x^β b_β = f*(x₀, x)` at
  every point of `Π̃(R)`: the multiple Taylor series converges absolutely there;
* `Π̃(R)` is optimal with respect to absolute convergence.

`eqOn_ckAnalyticSeries_radonDomainTilde` is the uniqueness on `Π̃(R)` (convex, so connected).

The proof is not the source's. The source obtains `f = P*(T)` for an analytic functional `T` on
`Λ̃(R)` by Martineau's duality (33.13) and reads `f*` as the generalized Radon transform
`P(T)`, monogenic with an absolutely convergent series on `Π̃(R)` (the proof cites Theorem 33.11,
which is about `Π(R)`; the statement for `Π̃(R)` is 33.12, p. 292). Here the series is
majorized directly: expanding each product `zᵢ₁ ⋯ zᵢₖ a` of the Fueter variables
`zᵢ = xᵢ − x₀ eᵢ` into monomials (`ckCoeffWord`), with `|eᵢ v| = |v|` in coordinates
(`norm_euclideanCliffordCoordinateEquiv_gen_mul`), gives
`∑_β |x^β| |coefficient of x^β in V_α a| ≤ |a| ∏ⱼ (|xⱼ| + |x₀|)^{αⱼ}`
(`ckCoeffNorm_ckCoeffFueter_le`), summable over `α` on `Π̃(R)`. The explicit formula
`f* = ∑ₖ (−1)ᵏ D̄[x₀^{2k+1}/(2k+1)! Δᵏ f]` of the theorem, Martineau's isomorphism, the complex
extension `f(z)` itself and the cases `Π(R)` and `Π*(R⁻¹)` are not formalized: for `Λ̃(R)` the
direct majorant only reaches `∑ⱼ Rⱼ (|xⱼ| + |x₀|) < 1`, smaller than `Π(R)` for `n ≥ 2`, and the
source's proof goes through the Radon kernel of 33.7–33.12.

See the reference key in `references.md`.
-/

noncomputable section

open Set Finset Filter Topology
open scoped Nat symmDiff

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv n

/-! ### Left multiplication by a generator in coordinates -/

/-- `(eᵢ v)_S = ± v_{S ∆ {i}}`: left multiplication by `eᵢ` permutes the coordinates up to
sign. -/
theorem euclideanCliffordCoordinateEquiv_gen_mul_apply (i : Fin n) (v : EuclideanCliffordAlgebra n)
    (s : Finset (Fin n)) :
    𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * v) s =
      (-1 : ℝ) ^ ((((s ∆ {i}).filter (· < i)).card + if i ∈ s ∆ {i} then 1 else 0)) *
        𝔈 v (s ∆ {i}) := by
  conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr v]
  rw [Finset.mul_sum, map_sum, Finset.sum_apply, Finset.sum_eq_single (s ∆ {i})]
  · rw [mul_smul_comm, euclideanCliffordBasis_eq_monomial, gen_mul_euclideanCliffordMonomial,
      smul_smul, map_smul, ← euclideanCliffordBasis_eq_monomial,
      euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, symmDiff_symmDiff_cancel_right]
    simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [mul_comm]
    rfl
  · intro t _ ht
    rw [mul_smul_comm, euclideanCliffordBasis_eq_monomial, gen_mul_euclideanCliffordMonomial,
      smul_smul, map_smul, ← euclideanCliffordBasis_eq_monomial,
      euclideanCliffordCoordinateEquiv_euclideanCliffordBasis]
    have : t ∆ {i} ≠ s := fun h => ht (by rw [← h, symmDiff_symmDiff_cancel_right])
    simp [Ne.symm this]
  · simp

/-- **`|eᵢ v| = |v|` in coordinates**: left multiplication by a generator does not increase the
sup norm of the coordinates. -/
theorem norm_euclideanCliffordCoordinateEquiv_gen_mul (i : Fin n)
    (v : EuclideanCliffordAlgebra n) :
    ‖𝔈 (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * v)‖ ≤
      ‖𝔈 v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun s => ?_
  rw [euclideanCliffordCoordinateEquiv_gen_mul_apply, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul]
  exact norm_le_pi_norm (𝔈 v) _

/-! ### Clifford-valued polynomials in `(x₀, x)` by their coefficients -/

/-- The monomial `x^β` is multiplicative in `β`. -/
theorem planeWaveMonomial_add (p : ℝ × EuclideanPoint n) (β γ : Fin (n + 1) → ℕ) :
    planeWaveMonomial p (β + γ) = planeWaveMonomial p β * planeWaveMonomial p γ := by
  simp only [planeWaveMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

@[simp]
theorem planeWaveMonomial_zero (p : ℝ × EuclideanPoint n) : planeWaveMonomial p 0 = 1 := by
  simp [planeWaveMonomial]

theorem planeWaveMonomial_single_zero (p : ℝ × EuclideanPoint n) :
    planeWaveMonomial p (Pi.single 0 1) = p.1 := by
  simp [planeWaveMonomial, Fin.succ_ne_zero]

theorem planeWaveMonomial_single_succ (p : ℝ × EuclideanPoint n) (i : Fin n) :
    planeWaveMonomial p (Pi.single i.succ 1) = p.2 i := by
  simp [planeWaveMonomial, Pi.single_apply, Fin.succ_ne_zero]

/-- The point `(|x₀|, |x₁|, …, |xₙ|)`. -/
def ckAbsPoint (p : ℝ × EuclideanPoint n) : ℝ × EuclideanPoint n :=
  (|p.1|, fun j => |p.2 j|)

theorem abs_planeWaveMonomial (p : ℝ × EuclideanPoint n) (β : Fin (n + 1) → ℕ) :
    |planeWaveMonomial p β| = planeWaveMonomial (ckAbsPoint p) β := by
  simp [planeWaveMonomial, ckAbsPoint, abs_mul, abs_pow, Finset.abs_prod]

theorem planeWaveMonomial_nonneg {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1)
    (hq : ∀ j, 0 ≤ q.2 j) (β : Fin (n + 1) → ℕ) : 0 ≤ planeWaveMonomial q β :=
  mul_nonneg (pow_nonneg hq₀ _) (Finset.prod_nonneg fun j _ => pow_nonneg (hq j) _)

/-- A Clifford-valued polynomial `∑_β x^β c_β` in `(x₀, x)`, by its coefficients. -/
abbrev CKCoeffPoly (n : ℕ) := (Fin (n + 1) → ℕ) →₀ EuclideanCliffordAlgebra n

/-- Evaluation `∑_β x^β c_β` at `p = (x₀, x)`. -/
def ckCoeffEval (p : ℝ × EuclideanPoint n) : CKCoeffPoly n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  Finsupp.lsum ℝ fun β => planeWaveMonomial p β • LinearMap.id

theorem ckCoeffEval_apply (p : ℝ × EuclideanPoint n) (P : CKCoeffPoly n) :
    ckCoeffEval p P = P.sum fun β c => planeWaveMonomial p β • c := by
  rw [ckCoeffEval, Finsupp.lsum_apply]
  rfl

/-- The weighted norm `∑_β q^β |c_β|` of the coefficients. -/
def ckCoeffNorm (q : ℝ × EuclideanPoint n) (P : CKCoeffPoly n) : ℝ :=
  P.sum fun β c => planeWaveMonomial q β * ‖𝔈 c‖

theorem ckCoeffNorm_eq_sum (q : ℝ × EuclideanPoint n) {P : CKCoeffPoly n}
    {s : Finset (Fin (n + 1) → ℕ)} (hs : P.support ⊆ s) :
    ckCoeffNorm q P = ∑ β ∈ s, planeWaveMonomial q β * ‖𝔈 (P β)‖ :=
  Finsupp.sum_of_support_subset P hs _ fun β _ => by simp

theorem ckCoeffNorm_single (q : ℝ × EuclideanPoint n) (β : Fin (n + 1) → ℕ)
    (c : EuclideanCliffordAlgebra n) :
    ckCoeffNorm q (Finsupp.single β c) = planeWaveMonomial q β * ‖𝔈 c‖ := by
  simp [ckCoeffNorm, Finsupp.sum_single_index]

theorem ckCoeffNorm_le_of_sub {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1) (hq : ∀ j, 0 ≤ q.2 j)
    (P Q : CKCoeffPoly n) : ckCoeffNorm q (P - Q) ≤ ckCoeffNorm q P + ckCoeffNorm q Q := by
  classical
  rw [ckCoeffNorm_eq_sum q (Finsupp.support_sub (f := P) (g := Q)),
    ckCoeffNorm_eq_sum q (Finset.subset_union_left (s₂ := Q.support)),
    ckCoeffNorm_eq_sum q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Finsupp.sub_apply, map_sub, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (planeWaveMonomial_nonneg hq₀ hq β)

theorem ckCoeffNorm_add_le {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1) (hq : ∀ j, 0 ≤ q.2 j)
    (P Q : CKCoeffPoly n) : ckCoeffNorm q (P + Q) ≤ ckCoeffNorm q P + ckCoeffNorm q Q := by
  have h := ckCoeffNorm_le_of_sub hq₀ hq P (-Q)
  rw [sub_neg_eq_add] at h
  refine h.trans_eq (congrArg _ ?_)
  rw [ckCoeffNorm, ckCoeffNorm, Finsupp.sum_neg_index (fun β => by simp)]
  simp

theorem ckCoeffNorm_smul (q : ℝ × EuclideanPoint n) (r : ℝ) (P : CKCoeffPoly n) :
    ckCoeffNorm q (r • P) = |r| * ckCoeffNorm q P := by
  classical
  rw [ckCoeffNorm_eq_sum q (Finsupp.support_smul (b := r) (g := P)),
    ckCoeffNorm_eq_sum q subset_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finsupp.smul_apply, map_smul, norm_smul, Real.norm_eq_abs]
  ring

theorem ckCoeffNorm_zero (q : ℝ × EuclideanPoint n) : ckCoeffNorm q 0 = 0 := by
  simp [ckCoeffNorm]

theorem ckCoeffNorm_list_sum_le {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1)
    (hq : ∀ j, 0 ≤ q.2 j) (L : List (CKCoeffPoly n)) :
    ckCoeffNorm q L.sum ≤ (L.map (ckCoeffNorm q)).sum := by
  induction L with
  | nil => simp [ckCoeffNorm_zero]
  | cons P L ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (ckCoeffNorm_add_le hq₀ hq _ _).trans (add_le_add_right ih _)

/-- Shifting the exponents by `γ` multiplies by `x^γ`. -/
theorem ckCoeffNorm_mapDomain_add (q : ℝ × EuclideanPoint n) (γ : Fin (n + 1) → ℕ)
    (P : CKCoeffPoly n) :
    ckCoeffNorm q (P.mapDomain (· + γ)) = planeWaveMonomial q γ * ckCoeffNorm q P := by
  rw [ckCoeffNorm, Finsupp.sum_mapDomain_index_inj (add_left_injective γ), ckCoeffNorm,
    Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only
  rw [planeWaveMonomial_add]
  ring

theorem ckCoeffEval_mapDomain_add (p : ℝ × EuclideanPoint n) (γ : Fin (n + 1) → ℕ)
    (P : CKCoeffPoly n) :
    ckCoeffEval p (P.mapDomain (· + γ)) = planeWaveMonomial p γ • ckCoeffEval p P := by
  rw [ckCoeffEval_apply, Finsupp.sum_mapDomain_index (fun _ => smul_zero _)
    (fun _ _ _ => smul_add _ _ _), ckCoeffEval_apply, Finsupp.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  dsimp only
  rw [planeWaveMonomial_add, mul_comm, mul_smul]

/-- Left multiplication of the coefficients by `eᵢ`. -/
def ckCoeffGenMul (i : Fin n) (P : CKCoeffPoly n) : CKCoeffPoly n :=
  P.mapRange (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * ·)
    (mul_zero _)

theorem ckCoeffNorm_ckCoeffGenMul_le {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1)
    (hq : ∀ j, 0 ≤ q.2 j) (i : Fin n) (P : CKCoeffPoly n) :
    ckCoeffNorm q (ckCoeffGenMul i P) ≤ ckCoeffNorm q P := by
  unfold ckCoeffGenMul
  rw [ckCoeffNorm_eq_sum q Finsupp.support_mapRange, ckCoeffNorm_eq_sum q subset_rfl]
  refine Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left ?_
    (planeWaveMonomial_nonneg hq₀ hq β)
  rw [Finsupp.mapRange_apply]
  exact norm_euclideanCliffordCoordinateEquiv_gen_mul i _

theorem ckCoeffEval_ckCoeffGenMul (p : ℝ × EuclideanPoint n) (i : Fin n) (P : CKCoeffPoly n) :
    ckCoeffEval p (ckCoeffGenMul i P) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * ckCoeffEval p P := by
  rw [ckCoeffEval_apply, ckCoeffGenMul, Finsupp.sum_mapRange_index (fun _ => smul_zero _),
    ckCoeffEval_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun β _ => (mul_smul_comm _ _ _).symm

/-- **Left multiplication by the Fueter variable `zᵢ = xᵢ − x₀ eᵢ`** on coefficients. -/
def ckCoeffZMul (i : Fin n) (P : CKCoeffPoly n) : CKCoeffPoly n :=
  P.mapDomain (· + Pi.single i.succ 1) - (ckCoeffGenMul i P).mapDomain (· + Pi.single 0 1)

theorem ckCoeffEval_ckCoeffZMul (p : ℝ × EuclideanPoint n) (i : Fin n) (P : CKCoeffPoly n) :
    ckCoeffEval p (ckCoeffZMul i P) =
      ckRealize n (ckFueterVariable i) p * ckCoeffEval p P := by
  rw [ckCoeffZMul, map_sub, ckCoeffEval_mapDomain_add, ckCoeffEval_mapDomain_add,
    ckCoeffEval_ckCoeffGenMul, planeWaveMonomial_single_succ, planeWaveMonomial_single_zero,
    ckRealize_ckFueterVariable, sub_mul, smul_mul_assoc, one_mul, smul_mul_assoc]

/-- `∑_β q^β |coefficient of x^β in zᵢ P| ≤ (qᵢ + q₀) ∑_β q^β |c_β|`. -/
theorem ckCoeffNorm_ckCoeffZMul_le {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1)
    (hq : ∀ j, 0 ≤ q.2 j) (i : Fin n) (P : CKCoeffPoly n) :
    ckCoeffNorm q (ckCoeffZMul i P) ≤ (q.2 i + q.1) * ckCoeffNorm q P := by
  refine (ckCoeffNorm_le_of_sub hq₀ hq _ _).trans ?_
  rw [ckCoeffNorm_mapDomain_add, ckCoeffNorm_mapDomain_add, planeWaveMonomial_single_succ,
    planeWaveMonomial_single_zero, add_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (ckCoeffNorm_ckCoeffGenMul_le hq₀ hq i P)
    hq₀) _

/-! ### The coefficients of the Fueter polynomials -/

/-- The coefficients of `zᵢ₁ ⋯ zᵢₖ a`, `zᵢ = xᵢ − x₀ eᵢ`, along a word `i₁ ⋯ iₖ`. -/
def ckCoeffWord : List (Fin n) → EuclideanCliffordAlgebra n → CKCoeffPoly n
  | [], a => Finsupp.single 0 a
  | i :: l, a => ckCoeffZMul i (ckCoeffWord l a)

theorem ckCoeffEval_ckCoeffWord (p : ℝ × EuclideanPoint n) (l : List (Fin n))
    (a : EuclideanCliffordAlgebra n) :
    ckCoeffEval p (ckCoeffWord l a) = ckRealize n (ckFueterWordProduct l) p * a := by
  induction l with
  | nil => simp [ckCoeffWord, ckCoeffEval_apply, Finsupp.sum_single_index]
  | cons i l ih =>
    rw [ckCoeffWord, ckCoeffEval_ckCoeffZMul, ih, ckFueterWordProduct_cons, map_mul,
      Pi.mul_apply, mul_assoc]

theorem ckCoeffNorm_ckCoeffWord_le {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1)
    (hq : ∀ j, 0 ≤ q.2 j) (l : List (Fin n)) (a : EuclideanCliffordAlgebra n) :
    ckCoeffNorm q (ckCoeffWord l a) ≤ (l.map fun j => q.2 j + q.1).prod * ‖𝔈 a‖ := by
  induction l with
  | nil => simp [ckCoeffWord, ckCoeffNorm_single]
  | cons i l ih =>
    rw [ckCoeffWord, List.map_cons, List.prod_cons, mul_assoc]
    exact (ckCoeffNorm_ckCoeffZMul_le hq₀ hq i _).trans
      (mul_le_mul_of_nonneg_left ih (add_nonneg (hq i) hq₀))

/-- The coefficients of `V_α a`, `V_α = (1/k!) ∑_π z_{π(1)} ⋯ z_{π(k)}` the Fueter polynomial. -/
def ckCoeffFueter (α : Fin n →₀ ℕ) (a : EuclideanCliffordAlgebra n) : CKCoeffPoly n :=
  ((ckFueterExponentWord α).length ! : ℝ)⁻¹ •
    ((ckFueterExponentWord α).permutations.map fun l => ckCoeffWord l a).sum

/-- `∑_β x^β (coefficient of x^β in V_α a) = V_α(x₀, x) a`. -/
theorem ckCoeffEval_ckCoeffFueter (p : ℝ × EuclideanPoint n) (α : Fin n →₀ ℕ)
    (a : EuclideanCliffordAlgebra n) :
    ckCoeffEval p (ckCoeffFueter α a) = ckAnalyticTerm 0 a α p := by
  rw [ckAnalyticTerm, sub_zero, ← ckFueterPolynomial_eq_ckFueterMonomial, ckFueterPolynomial,
    ckFueterSymmetrized_eq_inv_smul_sum, ckFueterSymmetrizedSum, ckCoeffFueter, map_smul,
    map_list_sum, map_smul, map_list_sum, List.map_map, List.map_map, Pi.smul_apply,
    smul_mul_assoc, Prod.mk.eta]
  congr 1
  induction (ckFueterExponentWord α).permutations with
  | nil => simp
  | cons l L ih =>
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Pi.add_apply, add_mul, ih,
      ckCoeffEval_ckCoeffWord]

/-- **The majorant** [BDS82, 14.2, p. 109; 33.16, p. 294]: for `q ≥ 0`,
`∑_β q^β |coefficient of x^β in V_α a| ≤ |a| ∏ⱼ (qⱼ + q₀)^{αⱼ}`. -/
theorem ckCoeffNorm_ckCoeffFueter_le {q : ℝ × EuclideanPoint n} (hq₀ : 0 ≤ q.1)
    (hq : ∀ j, 0 ≤ q.2 j) (α : Fin n →₀ ℕ) (a : EuclideanCliffordAlgebra n) :
    ckCoeffNorm q (ckCoeffFueter α a) ≤ ‖𝔈 a‖ * α.prod fun j k => (q.2 j + q.1) ^ k := by
  set l := ckFueterExponentWord α
  have hf : (0 : ℝ) < l.length ! := by exact_mod_cast Nat.factorial_pos _
  rw [ckCoeffFueter, ckCoeffNorm_smul, abs_inv, Nat.abs_cast]
  refine (mul_le_mul_of_nonneg_left (ckCoeffNorm_list_sum_le hq₀ hq _)
    (inv_nonneg.2 hf.le)).trans ?_
  have hle : ((l.permutations.map fun l' => ckCoeffWord l' a).map (ckCoeffNorm q)).sum ≤
      l.permutations.length • ((l.map fun j => q.2 j + q.1).prod * ‖𝔈 a‖) := by
    refine (List.sum_le_length_nsmul _ ((l.map fun j => q.2 j + q.1).prod * ‖𝔈 a‖)
      fun x hx => ?_).trans_eq (by simp)
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hP
    refine (ckCoeffNorm_ckCoeffWord_le hq₀ hq l' a).trans_eq ?_
    rw [((List.mem_permutations.1 hl').map _).prod_eq]
  rw [List.length_permutations, nsmul_eq_mul] at hle
  refine (mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hf.le)).trans_eq ?_
  rw [← mul_assoc, inv_mul_cancel₀ hf.ne', one_mul, prod_map_ckFueterExponentWord, mul_comm]

theorem norm_ckCoeffEval_le (p : ℝ × EuclideanPoint n) (P : CKCoeffPoly n) :
    ‖𝔈 (ckCoeffEval p P)‖ ≤ ckCoeffNorm (ckAbsPoint p) P := by
  rw [ckCoeffEval_apply, Finsupp.sum, map_sum, ckCoeffNorm, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_planeWaveMonomial]

/-! ### The CK extension on `Π̃(R)` -/

/-- `Π̃(R)` is open, for any `R` (`isOpen_radonDomainTilde` of `Hardy/RadonTransformDomains.lean`
assumes `Rⱼ > 0`). -/
theorem isOpen_radonDomainTilde' (R : EuclideanPoint n) : IsOpen (radonDomainTilde R) := by
  have : radonDomainTilde R = ⋂ j, {p : ℝ × EuclideanPoint n | |p.1| + |p.2 j| < R j} := by
    ext p; simp [radonDomainTilde]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const

theorem convex_radonDomainTilde (R : EuclideanPoint n) : Convex ℝ (radonDomainTilde R) := by
  intro p hp q hq s t hs ht hst j
  have key : ∀ a b : ℝ, |s * a + t * b| ≤ s * |a| + t * |b| := fun a b =>
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  have h1 := key p.1 q.1
  have h2 := key (p.2 j) (q.2 j)
  have hp' := hp j
  have hq' := hq j
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  rcases hs.eq_or_lt with rfl | hs'
  · rw [zero_add] at hst; subst hst; simpa using hq'
  · have hR : R j = s * R j + t * R j := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_lt_mul_of_pos_left hp' hs', mul_le_mul_of_nonneg_left hq'.le ht]

theorem zero_mem_radonDomainTilde {R : EuclideanPoint n} (hR : ∀ j, 0 < R j) :
    (0 : ℝ × EuclideanPoint n) ∈ radonDomainTilde R := fun j => by simpa using hR j

/-- On `Π̃(R)` the majorant `∏ⱼ (|xⱼ| + |x₀|)^{αⱼ}` is `r^α` with `0 ≤ rⱼ < Rⱼ`. -/
theorem radonDomainTilde_abs_lt {R : EuclideanPoint n} {p : ℝ × EuclideanPoint n}
    (hp : p ∈ radonDomainTilde R) (j : Fin n) :
    (ckAbsPoint p).2 j + (ckAbsPoint p).1 < R j := by
  simpa [ckAbsPoint, add_comm] using hp j

/-- The terms `V_α(x₀, x) a_α` of `f*` are bounded by `|a_α| ∏ⱼ (|xⱼ| + |x₀|)^{αⱼ}`. -/
theorem norm_ckAnalyticTerm_le_prod (p : ℝ × EuclideanPoint n) (α : Fin n →₀ ℕ)
    (a : EuclideanCliffordAlgebra n) :
    ‖𝔈 (ckAnalyticTerm 0 a α p)‖ ≤ ‖𝔈 a‖ * α.prod fun j k => (|p.2 j| + |p.1|) ^ k := by
  rw [← ckCoeffEval_ckCoeffFueter]
  exact (norm_ckCoeffEval_le p _).trans (ckCoeffNorm_ckCoeffFueter_le (abs_nonneg _)
    (fun j => abs_nonneg _) α a)

/-- **`f*` is monogenic on `Π̃(R)`** [BDS82, 33.16, Theorem, p. 294], `n ≥ 1`: if
`∑_α |a_α| r^α < ∞` for all `0 ≤ rⱼ < Rⱼ`, then `∑_α V_α(x₀, x) a_α` converges locally uniformly
on `Π̃(R)`, by the majorant `|a_α| ∏ⱼ (|xⱼ| + |x₀|)^{αⱼ}`, and is monogenic there. -/
theorem smoothCKMonogenicOnNhd_ckAnalyticSeries_radonDomainTilde (hn : n ≠ 0)
    {R : EuclideanPoint n} {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : EuclideanPoint n, (∀ j, 0 ≤ r j) → (∀ j, r j < R j) →
      Summable fun α => ‖𝔈 (a α)‖ * α.prod fun j k => r j ^ k) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries 0 a) (radonDomainTilde R) := by
  set S : Set (EuclideanPoint n) := {r | (∀ j, 0 ≤ r j) ∧ ∀ j, r j < R j}
  have hΩ : radonDomainTilde R = ⋃ r ∈ S, radonDomainTilde r := by
    ext p
    simp only [mem_iUnion, exists_prop]
    refine ⟨fun hp => ⟨fun j => (|p.1| + |p.2 j| + R j) / 2, ⟨fun j => ?_, fun j => ?_⟩,
      fun j => ?_⟩, fun ⟨r, ⟨_, hr⟩, hp⟩ j => (hp j).trans (hr j)⟩ <;>
    linarith [hp j, abs_nonneg p.1, abs_nonneg (p.2 j)]
  refine smoothCKMonogenicOnNhd_of_tendstoLocallyUniformlyOn (Nat.one_le_iff_ne_zero.mpr hn)
    (isOpen_radonDomainTilde' R) (l := atTop)
    (F := fun s p => ∑ α ∈ s, ckAnalyticTerm 0 (a α) α p)
    (Eventually.of_forall fun s => smoothCKMonogenicOnNhd_finset_sum _
      (isOpen_radonDomainTilde' R) fun α _ p _ => smoothCKMonogenicAt_ckAnalyticTerm 0 (a α) α p) ?_
  rw [hΩ]
  refine tendstoLocallyUniformlyOn_biUnion (fun r _ => isOpen_radonDomainTilde' r) fun r hr => ?_
  have hT := tendstoUniformlyOn_tsum (ha r hr.1 hr.2)
    (f := fun α p => 𝔈 (ckAnalyticTerm 0 (a α) α p)) (s := radonDomainTilde r) fun α p hp => by
      refine (norm_ckAnalyticTerm_le_prod p α (a α)).trans
        (mul_le_mul_of_nonneg_left (finsupp_prod_pow_le_prod_pow α (fun j => by positivity)
          fun j => ?_) (norm_nonneg _))
      have := hp j
      linarith
  refine hT.tendstoLocallyUniformlyOn.congr_right ?_ |>.congr ?_
  · intro p _
    simp [ckCoordinates, ckAnalyticSeries]
  · intro s p _
    simp [ckCoordinates, map_sum]

/-- The multiple Taylor coefficients `b_β = ∑_α (coefficient of x^β in V_α a_α)` of
`f* = ∑_α V_α a_α` about the origin. -/
def ckAnalyticTaylorCoeff (a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n)
    (β : Fin (n + 1) → ℕ) : EuclideanCliffordAlgebra n :=
  (𝔈).symm (∑' α, 𝔈 (ckCoeffFueter α (a α) β))

/-- **The multiple Taylor series of `f*` converges absolutely on `Π̃(R)`** [BDS82, 33.16,
Theorem, p. 294]: if `∑_α |a_α| r^α < ∞` for all `0 ≤ rⱼ < Rⱼ`, then at every point of `Π̃(R)`
`∑_β |x^β b_β| < ∞` and `∑_β x^β b_β = f*(x₀, x)`, the double series `∑_α ∑_β` being absolutely
convergent by the majorant `|a_α| ∏ⱼ (|xⱼ| + |x₀|)^{αⱼ}`. -/
theorem hasSum_ckAnalyticTaylorCoeff {R : EuclideanPoint n}
    {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : EuclideanPoint n, (∀ j, 0 ≤ r j) → (∀ j, r j < R j) →
      Summable fun α => ‖𝔈 (a α)‖ * α.prod fun j k => r j ^ k)
    {p : ℝ × EuclideanPoint n} (hp : p ∈ radonDomainTilde R) :
    Summable (fun β => ‖𝔈 (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β)‖) ∧
      HasSum (fun β => 𝔈 (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β))
        (𝔈 (ckAnalyticSeries 0 a p)) := by
  set q := ckAbsPoint p
  have hq₀ : 0 ≤ q.1 := abs_nonneg _
  have hq : ∀ j, 0 ≤ q.2 j := fun j => abs_nonneg _
  set T : (Fin n →₀ ℕ) → CKCoeffPoly n := fun α => ckCoeffFueter α (a α)
  set F : (Fin n →₀ ℕ) × (Fin (n + 1) → ℕ) → ℝ :=
    fun x => planeWaveMonomial q x.2 * ‖𝔈 (T x.1 x.2)‖
  set G : (Fin n →₀ ℕ) × (Fin (n + 1) → ℕ) → EuclideanCliffordCoordinates n :=
    fun x => 𝔈 (planeWaveMonomial p x.2 • T x.1 x.2)
  have hF0 : 0 ≤ F := fun x => mul_nonneg (planeWaveMonomial_nonneg hq₀ hq _) (norm_nonneg _)
  have hGF : ∀ x, ‖G x‖ = F x := fun x => by
    simp only [G, F, map_smul, norm_smul, Real.norm_eq_abs, abs_planeWaveMonomial, q]
  have hfib : ∀ α, HasSum (fun β => F (α, β)) (ckCoeffNorm q (T α)) := fun α => by
    rw [ckCoeffNorm_eq_sum q subset_rfl]
    exact hasSum_sum_of_ne_finset_zero fun β hβ => by
      simp [F, Finsupp.notMem_support_iff.1 hβ]
  have hbound : Summable fun α => ‖𝔈 (a α)‖ * α.prod fun j k => (q.2 j + q.1) ^ k :=
    ha (fun j => q.2 j + q.1) (fun j => add_nonneg (hq j) hq₀) (radonDomainTilde_abs_lt hp)
  have hFs : Summable F := (summable_prod_of_nonneg hF0).2 ⟨fun α => (hfib α).summable,
    hbound.of_nonneg_of_le (fun α => tsum_nonneg fun β => hF0 _) fun α => (hfib α).tsum_eq ▸
      ckCoeffNorm_ckCoeffFueter_le hq₀ hq α (a α)⟩
  have hGs : Summable G := Summable.of_norm (by simpa only [hGF] using hFs)
  -- the sum over `α` first
  have hGα : ∀ α, HasSum (fun β => G (α, β)) (𝔈 (ckAnalyticTerm 0 (a α) α p)) := fun α => by
    rw [← ckCoeffEval_ckCoeffFueter, ckCoeffEval_apply, Finsupp.sum, map_sum]
    exact hasSum_sum_of_ne_finset_zero fun β hβ => by
      simp [G, T, Finsupp.notMem_support_iff.1 hβ]
  have hsumα := hGs.hasSum.prod_fiberwise hGα
  have hval : 𝔈 (ckAnalyticSeries 0 a p) = ∑' x, G x := by
    rw [ckAnalyticSeries, LinearEquiv.apply_symm_apply, hsumα.tsum_eq]
  -- the sum over `β` first
  have hGs' : Summable (G ∘ Prod.swap) := (Equiv.prodComm _ _).summable_iff.2 hGs
  have hGβ : ∀ β, HasSum (fun α => G (α, β))
      (𝔈 (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β)) := fun β => by
    have h : HasSum (fun α => G (α, β)) _ := (hGs'.prod_factor β).hasSum
    convert h using 1
    show _ = ∑' α, 𝔈 (planeWaveMonomial p β • T α β)
    simp_rw [map_smul]
    rw [tsum_const_smul'', ckAnalyticTaylorCoeff, LinearEquiv.apply_symm_apply]
  have hsumβ := ((Equiv.prodComm _ _).hasSum_iff.2 hGs.hasSum).prod_fiberwise
    (f := G ∘ Prod.swap) hGβ
  refine ⟨?_, hval ▸ hsumβ⟩
  have hFs' : Summable (F ∘ Prod.swap) := (Equiv.prodComm _ _).summable_iff.2 hFs
  have hFs'' := (summable_prod_of_nonneg (f := F ∘ Prod.swap) fun x => hF0 _).1 hFs'
  refine hFs''.2.of_nonneg_of_le (fun β => norm_nonneg _) fun β => ?_
  rw [← (hGβ β).tsum_eq]
  refine (norm_tsum_le_tsum_norm ?_).trans_eq ?_
  · simpa only [hGF, Function.comp_apply, Prod.swap_prod_mk] using hFs''.1 β
  · simp only [hGF, Function.comp_apply, Prod.swap_prod_mk]

/-- **An optimal version of the CK extension theorem** [BDS82, 33.16, Theorem, p. 294], the case
of the polydisc `Λ(R)`, `n ≥ 1`, `Rⱼ > 0`: let `f(x) = ∑_α x^α a_α` with `∑_α |a_α| r^α < ∞`
for all `0 ≤ rⱼ < Rⱼ`. Then `f* = ∑_α V_α(x₀, x) a_α` is left monogenic on `Π̃(R)` and is `f`
on `x₀ = 0`; its multiple Taylor series `∑_β x^β b_β` about the origin converges absolutely in
`Π̃(R)`, to `f*`; and `Π̃(R)` is optimal with respect to absolute convergence [BDS82, 33.15,
p. 293]. Uniqueness: `eqOn_ckAnalyticSeries_radonDomainTilde`. -/
theorem ckAnalyticSeries_radonDomainTilde (hn : n ≠ 0) {R : EuclideanPoint n}
    (hR : ∀ j, 0 < R j) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : EuclideanPoint n, (∀ j, 0 ≤ r j) → (∀ j, r j < R j) →
      Summable fun α => ‖𝔈 (a α)‖ * α.prod fun j k => r j ^ k) :
    SmoothCKMonogenicOnNhd (ckAnalyticSeries 0 a) (radonDomainTilde R) ∧
      (∀ x : EuclideanPoint n, ckAnalyticSeries 0 a (0, x) =
        (𝔈).symm (∑' α, (α.prod fun j k => x j ^ k) • 𝔈 (a α))) ∧
      (∀ p ∈ radonDomainTilde R,
        Summable (fun β => ‖𝔈 (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β)‖) ∧
        HasSum (fun β => 𝔈 (planeWaveMonomial p β • ckAnalyticTaylorCoeff a β))
          (𝔈 (ckAnalyticSeries 0 a p))) ∧
      IsAbsConvOptimal (radonDomainTilde R) :=
  ⟨smoothCKMonogenicOnNhd_ckAnalyticSeries_radonDomainTilde hn ha,
    fun x => by simp [ckAnalyticSeries_zero_fst],
    fun _ hp => hasSum_ckAnalyticTaylorCoeff ha hp, isAbsConvOptimal_radonDomainTilde hR⟩

/-- **The extension to `Π̃(R)` is unique** [BDS82, 33.16, proof, p. 294; 14.4, p. 110], `n ≥ 1`:
a monogenic function on `Π̃(R)` that is `f = ∑_α x^α a_α` on `x₀ = 0` is `f*`, `Π̃(R)` being
convex and open. -/
theorem eqOn_ckAnalyticSeries_radonDomainTilde (hn : n ≠ 0) {R : EuclideanPoint n}
    (hR : ∀ j, 0 < R j) {a : (Fin n →₀ ℕ) → EuclideanCliffordAlgebra n}
    (ha : ∀ r : EuclideanPoint n, (∀ j, 0 ≤ r j) → (∀ j, r j < R j) →
      Summable fun α => ‖𝔈 (a α)‖ * α.prod fun j k => r j ^ k)
    {G : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hG : SmoothCKMonogenicOnNhd G (radonDomainTilde R))
    (h0 : ∀ x : EuclideanPoint n, ((0 : ℝ), x) ∈ radonDomainTilde R →
      G (0, x) = (𝔈).symm (∑' α, (α.prod fun j k => x j ^ k) • 𝔈 (a α))) :
    Set.EqOn (ckAnalyticSeries 0 a) G (radonDomainTilde R) := by
  refine eqOn_of_smoothCKMonogenicOnNhd (Nat.one_le_iff_ne_zero.mpr hn)
    (isOpen_radonDomainTilde' R) (convex_radonDomainTilde R).isPreconnected
    (smoothCKMonogenicOnNhd_ckAnalyticSeries_radonDomainTilde hn ha) hG
    (isOpen_radonDomainTilde' R) subset_rfl (zero_mem_radonDomainTilde hR) rfl ?_
  rintro ⟨t, x⟩ hp (rfl : t = 0)
  rw [h0 x hp]
  simp [ckAnalyticSeries_zero_fst]

end CliffordAnalysis
