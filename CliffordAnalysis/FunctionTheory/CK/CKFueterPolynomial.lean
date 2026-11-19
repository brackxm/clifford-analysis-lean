/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.CK.CKBergmanNonempty

/-!
# Fueter's formula for homogeneous `(k)`-monogenic functions, CK

[DB78, §2.3] in the CK setting `D = ∂₀ + ∑ eᵢ∂ᵢ` on `ℝ^{m+1}`, `A = Cl_{0,m}`: with Fueter's
variables `z_l = x_l e₀ − x₀ e_l` (`ckFueterZ`), a smooth `Q`, homogeneous of degree `d`
(`CKHomogeneous`), with `DᵏQ = 0`, `k ≤ d + 1`, is

`Q(x) = ∑_{j<k} ∑_{s ∈ {1,…,m}^{d−j}} (x₀ʲ/j!)(1/(d−j)!) z_{s₁}(x) ⋯ z_{s_{d−j}}(x)
∂_{s_{d−j}} ⋯ ∂_{s₁} DʲQ`

(`eq_sum_ckFueterProduct_ckPointDirac_iterate`), the derivatives being constants
(`ckPartialWord_eq_const`); every smooth homogeneous `Q` of degree `d` has `D^{d+1}Q = 0`
(`ckPointDirac_iterate_succ_eq_zero_of_ckHomogeneous`).

## The argument

As for `ℍ` (`FunctionTheory/Quaternion/QuaternionFueterPolynomial.lean`), after [Bra76a, §6]: Euler's identity
`∑_α x_α ∂_α Q = dQ` (`sum_smul_ckPartial_eq`) and `∂₀Q = −∑ e_l ∂_l Q` give `dQ = ∑_l z_l ∂_l Q`
for `Q` monogenic, and the `∂_l Q` are again smooth, homogeneous of degree `d − 1` and monogenic, so
`d! Q = ∑_s z_s ∂_s Q` by induction (`factorial_smul_eq_sum_ckFueterProduct`). For `DᵏQ = 0`, `Q` is
`∑_{j<k} (x₀ʲ/j!) R_j` with `R_j` homogeneous and monogenic, `R_{k−1} = D^{k−1}Q`
(`exists_eq_sum_ckAxisMonomial_smul`), and `∂_s R_j = ∂_s DʲQ`. Products of `Cl_{0,m}`-valued
functions are differentiated in coordinates through `cliffordMulCoord` (`ckPartial_mul`).
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

local notation "𝔈" => euclideanCliffordCoordinateEquiv
variable {n : ℕ}

local notation "ιₙ" => CliffordAlgebra.ι (euclideanQuadraticForm n)

/-! ## Algebra of `∂ⱼ` and `D` -/

theorem ckPartial_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x) (c : ℝ)
    (j : Fin (n + 1)) : ckPartial j (fun y => c • f y) x = c • ckPartial j f x := by
  apply (𝔈 n).injective
  simp only [coords_ckPartial, map_smul]
  rw [fderiv_fun_const_smul hf]
  rfl

theorem ckPartial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (fun y => 𝔈 n (F i y)) x) (j : Fin (n + 1)) :
    ckPartial j (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, ckPartial j (F i) x := by
  apply (𝔈 n).injective
  simp only [coords_ckPartial, map_sum]
  rw [fderiv_fun_sum hF]
  simp

theorem ckPartial_mul {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x)
    (hg : DifferentiableAt ℝ (fun y => 𝔈 n (g y)) x) (j : Fin (n + 1)) :
    ckPartial j (fun y => f y * g y) x = ckPartial j f x * g x + f x * ckPartial j g x := by
  have e : (fun y => 𝔈 n (f y * g y)) =
      fun y => cliffordMulCoord n (𝔈 n (f y)) (𝔈 n (g y)) :=
    funext fun y => (cliffordMulCoord_apply _ _).symm
  have hd := (cliffordMulCoord n).hasFDerivAt_of_bilinear hf.hasFDerivAt hg.hasFDerivAt
  apply (𝔈 n).injective
  rw [coords_ckPartial, e, hd.fderiv, map_add, ← cliffordMulCoord_apply, ← cliffordMulCoord_apply,
    coords_ckPartial, coords_ckPartial]
  simp [add_comm]

theorem contDiff_coords_mul {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiff ℝ ∞ (fun y => 𝔈 n (f y))) (hg : ContDiff ℝ ∞ (fun y => 𝔈 n (g y))) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (f y * g y)) := by
  have e : (fun y => 𝔈 n (f y * g y)) =
      fun y => cliffordMulCoord n (𝔈 n (f y)) (𝔈 n (g y)) :=
    funext fun y => (cliffordMulCoord_apply _ _).symm
  rw [e]
  exact ((cliffordMulCoord n).contDiff.comp hf).clm_apply hg

theorem contDiff_coords_ckPartial {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiff ℝ ∞ (fun y => 𝔈 n (f y))) (j : Fin (n + 1)) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckPartial j f y)) :=
  contDiffOn_univ.1 (contDiffOn_coords_ckPartial isOpen_univ (contDiffOn_univ.2 hf) j)

theorem contDiff_coords_ckPointDirac_iterate
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiff ℝ ∞ (fun y => 𝔈 n (f y))) (j : ℕ) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckPointDirac^[j] f y)) :=
  contDiffOn_univ.1 (contDiffOn_ckPointDirac_iterate_of_smooth isOpen_univ
    (contDiffOn_univ.2 hf) j)

theorem ckPointDirac_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint (n + 1)} (hf : DifferentiableAt ℝ (fun y => 𝔈 n (f y)) x) (c : ℝ) :
    ckPointDirac (fun y => c • f y) x = c • ckPointDirac f x := by
  simp only [ckPointDirac, ckPartial_smul hf, mul_smul_comm, smul_add, Finset.smul_sum]

theorem ckPointDirac_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} {x : EuclideanPoint (n + 1)}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (fun y => 𝔈 n (F i y)) x) :
    ckPointDirac (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, ckPointDirac (F i) x := by
  simp only [ckPointDirac, ckPartial_finset_sum s hF, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]

theorem ckPointDirac_iterate_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ s, ContDiff ℝ ∞ (fun y => 𝔈 n (F i y))) (j : ℕ) :
    (ckPointDirac^[j] fun y => ∑ i ∈ s, F i y) = fun y => ∑ i ∈ s, (ckPointDirac^[j] (F i)) y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [ckPointDirac_finset_sum s fun i hi =>
      (contDiff_coords_ckPointDirac_iterate (hF i hi) j).differentiable (by simp) x]
    simp only [Function.iterate_succ_apply']

theorem ckPointDirac_iterate_smul {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiff ℝ ∞ (fun y => 𝔈 n (f y))) (c : ℝ) (j : ℕ) :
    (ckPointDirac^[j] fun y => c • f y) = fun y => c • (ckPointDirac^[j] f) y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    rw [ckPointDirac_smul ((contDiff_coords_ckPointDirac_iterate hf j).differentiable (by simp) x),
      Function.iterate_succ_apply']

theorem ckPointDirac_iterate_sub {f g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hf : ContDiff ℝ ∞ (fun y => 𝔈 n (f y))) (hg : ContDiff ℝ ∞ (fun y => 𝔈 n (g y))) (j : ℕ) :
    (ckPointDirac^[j] fun y => f y - g y) =
      fun y => (ckPointDirac^[j] f) y - (ckPointDirac^[j] g) y := by
  have e : (fun y => f y - g y) = fun y => f y + (fun y => (-1 : ℝ) • g y) y := by
    funext y; simp [sub_eq_add_neg]
  have hg' : ContDiff ℝ ∞ (fun y => 𝔈 n ((-1 : ℝ) • g y)) := by
    simp only [map_smul]; exact (contDiff_const (c := (-1 : ℝ))).smul hg
  funext y
  rw [e, ckPointDirac_iterate_add_eqOn isOpen_univ hf.contDiffOn hg'.contDiffOn j (mem_univ y)]
  dsimp only
  rw [ckPointDirac_iterate_smul hg]
  simp [sub_eq_add_neg]

theorem ckPointDirac_iterate_zero_fun (r : ℕ) :
    (ckPointDirac^[r] fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih]
    funext x
    simp [ckPointDirac, ckPartial_const]

/-! ## Fueter's variables and iterated partials -/

/-- **Fueter's variables** `z_l = x_l e₀ − x₀ e_l`, `l = 1, …, m` [DB78, §2.3]. -/
def ckFueterZ (l : Fin n) (x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra n :=
  x l.succ • (1 : EuclideanCliffordAlgebra n) - x 0 • ιₙ (standardBasisVector l)

/-- The product `z_{s₁}(x) ⋯ z_{s_d}(x)`. -/
def ckFueterProduct {d : ℕ} (s : Fin d → Fin n) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra n :=
  (List.ofFn fun i => ckFueterZ (s i) x).prod

theorem ckFueterProduct_cons {d : ℕ} (i : Fin n) (s : Fin d → Fin n) (x : EuclideanPoint (n + 1)) :
    ckFueterProduct (Fin.cons i s : Fin (d + 1) → Fin n) x =
      ckFueterZ i x * ckFueterProduct s x := by
  simp [ckFueterProduct, List.ofFn_succ]

/-- The iterated partial derivative `∂_{s_d} ⋯ ∂_{s₁} Q` along the word `s`, `∂_{s₁}` (the letter
`s 0`) applied **first**: the opposite of the library's convention for words (`smoothPartialWord`,
the head applied last), kept because the Fueter recursions peel `s 0` off the inside. On
smooth functions the order does not matter (`ckPartialWord_succ_comp_perm` for the spatial
partials). -/
def ckPartialWord : {d : ℕ} → (Fin d → Fin (n + 1)) →
    (EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) →
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n
  | 0, _, Q => Q
  | _ + 1, s, Q => ckPartialWord (Fin.tail s) (ckPartial (s 0) Q)

@[deprecated (since := "2026-11-18")] alias ckIterPartial := ckPartialWord

theorem contDiff_coords_ckPartialWord {d : ℕ} (s : Fin d → Fin (n + 1))
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckPartialWord s Q y)) := by
  induction d generalizing Q with
  | zero => exact hQ
  | succ d ih => exact ih (Fin.tail s) (contDiff_coords_ckPartial hQ (s 0))

@[deprecated (since := "2026-11-18")]
alias contDiff_coords_ckIterPartial := contDiff_coords_ckPartialWord

/-! ## Homogeneous functions -/

/-- `Q` is homogeneous of degree `d`: `Q(t x) = t^d Q(x)`. -/
def CKHomogeneous (d : ℕ) (Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n) : Prop :=
  ∀ (t : ℝ) x, Q (t • x) = t ^ d • Q x

/-- **Euler's identity** `∑_α x_α ∂_α Q(x) = d Q(x)` for `Q` differentiable and homogeneous of
degree `d`. -/
theorem sum_smul_ckPartial_eq {d : ℕ} {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : Differentiable ℝ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q)
    (x : EuclideanPoint (n + 1)) :
    ∑ α : Fin (n + 1), x α • ckPartial α Q x = (d : ℝ) • Q x := by
  set F := fun y => 𝔈 n (Q y)
  have h1 : HasDerivAt (fun t : ℝ => F (t • x)) (fderiv ℝ F x x) 1 := by
    have hl : HasDerivAt (fun t : ℝ => t • x) x 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
    have := (hQ (1 • x)).hasFDerivAt.comp_hasDerivAt (1 : ℝ) hl
    rw [one_smul] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => F (t • x)) ((d : ℝ) • F x) 1 := by
    have : (fun t : ℝ => F (t • x)) = fun t => t ^ d • F x := funext fun t => by
      simp only [F, hh t x, map_smul]
    rw [this]
    convert (hasDerivAt_pow d (1 : ℝ)).smul_const (F x) using 1
    simp
  have hx : ∑ α : Fin (n + 1), x α • standardBasisVector α = x := by
    funext i
    simp [standardBasisVector, Finset.sum_apply, Pi.single_apply]
  apply (𝔈 n).injective
  rw [map_sum, map_smul]
  simp only [map_smul, coords_ckPartial]
  calc ∑ α : Fin (n + 1), x α • fderiv ℝ F x (standardBasisVector α)
      = fderiv ℝ F x (∑ α : Fin (n + 1), x α • standardBasisVector α) := by
        simp only [map_sum, map_smul]
    _ = (d : ℝ) • F x := by rw [hx, h1.unique h2]

/-- **The partials of a homogeneous function of degree `d` are homogeneous of degree `d − 1`.** -/
theorem ckHomogeneous_ckPartial {d : ℕ} {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q) (α : Fin (n + 1)) :
    CKHomogeneous (d - 1) (ckPartial α Q) := by
  set F := fun y => 𝔈 n (Q y)
  have hhF : ∀ (t : ℝ) y, F (t • y) = t ^ d • F y := fun t y => by simp only [F, hh t y, map_smul]
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    have hQc : Q = fun _ => Q 0 := funext fun y => by
      have := hh 0 y; simp only [zero_smul, pow_zero, one_smul] at this; exact this.symm
    intro t x
    rw [hQc, ckPartial_const]
    simp
  intro t x
  have hc : Continuous (fun y => 𝔈 n (ckPartial α Q y)) :=
    (contDiff_coords_ckPartial hQ α).continuous
  have hne : ∀ t : ℝ, t ≠ 0 →
      𝔈 n (ckPartial α Q (t • x)) = t ^ (d - 1) • 𝔈 n (ckPartial α Q x) := by
    intro t ht
    have hdiff : DifferentiableAt ℝ F (t • x) := (hQ.differentiable (by simp)) _
    have h1 : HasFDerivAt (fun y => F (t • y))
        ((fderiv ℝ F (t • x)).comp (t • ContinuousLinearMap.id ℝ _)) x :=
      hdiff.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul t)
    have h2 : HasFDerivAt (fun y => F (t • y)) (t ^ d • fderiv ℝ F x) x := by
      have : (fun y => F (t • y)) = fun y => t ^ d • F y := funext fun y => hhF t y
      rw [this]
      exact ((hQ.differentiable (by simp)) x).hasFDerivAt.const_smul (t ^ d)
    have h := congrArg (fun L => L (standardBasisVector α)) (h1.unique h2)
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul] at h
    rw [coords_ckPartial, coords_ckPartial]
    have := congrArg (fun q => t⁻¹ • q) h
    simp only [smul_smul, inv_mul_cancel₀ ht, one_smul] at this
    rw [this, show t⁻¹ * t ^ d = t ^ (d - 1) by
      rw [← Nat.sub_add_cancel hd, pow_succ]; field_simp; simp]
  apply (𝔈 n).injective
  rw [map_smul]
  by_cases ht : t = 0
  · subst ht
    have hdense : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    have hc1 : Continuous fun t : ℝ => 𝔈 n (ckPartial α Q (t • x)) := hc.comp (by fun_prop)
    have hc2 : Continuous fun t : ℝ => t ^ (d - 1) • 𝔈 n (ckPartial α Q x) := by fun_prop
    exact congrFun (Continuous.ext_on hdense hc1 hc2 fun t ht => hne t ht) 0
  · exact hne t ht

/-- The derivatives of order `d` of a homogeneous function of degree `d` are constant. -/
theorem ckPartialWord_eq_const {d : ℕ} {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q) (s : Fin d → Fin (n + 1))
    (x : EuclideanPoint (n + 1)) : ckPartialWord s Q x = ckPartialWord s Q 0 := by
  induction d generalizing Q with
  | zero =>
    have := hh 0 x
    simp only [zero_smul, pow_zero, one_smul] at this
    exact this.symm
  | succ d ih =>
    exact ih (contDiff_coords_ckPartial hQ _)
      (by simpa using ckHomogeneous_ckPartial hQ hh (s 0)) (Fin.tail s)

@[deprecated (since := "2026-11-18")] alias ckIterPartial_eq_const := ckPartialWord_eq_const

/-! ## Fueter's formula -/

/-- **`d Q = ∑_l z_l ∂_l Q`** for `Q` smooth, homogeneous of degree `d` and left monogenic: Euler's
identity with `∂₀Q = −∑ e_l ∂_l Q`. -/
theorem smul_eq_sum_ckFueterZ_mul {d : ℕ} {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q)
    (hD : ∀ x, ckPointDirac Q x = 0) (x : EuclideanPoint (n + 1)) :
    (d : ℝ) • Q x = ∑ l : Fin n, ckFueterZ l x * ckPartial l.succ Q x := by
  rw [← sum_smul_ckPartial_eq (hQ.differentiable (by simp)) hh x, Fin.sum_univ_succ]
  have h0 : ckPartial 0 Q x = -∑ l : Fin n, ιₙ (standardBasisVector l) * ckPartial l.succ Q x := by
    have := hD x
    simp only [ckPointDirac] at this
    exact eq_neg_of_add_eq_zero_left this
  rw [h0]
  simp only [ckFueterZ, sub_mul, smul_mul_assoc, one_mul, Finset.sum_sub_distrib, smul_neg,
    Finset.smul_sum]
  abel

/-- `D` commutes with `∂_α` on smooth functions. -/
theorem ckPointDirac_ckPartial_of_contDiff {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (α : Fin (n + 1)) (x : EuclideanPoint (n + 1)) :
    ckPointDirac (ckPartial α Q) x = ckPartial α (ckPointDirac Q) x :=
  ckPointDirac_ckPartial_eq α hQ.contDiffAt

/-- **Fueter's formula**: for `Q` smooth, homogeneous of degree `d` and left monogenic,
`d! Q(x) = ∑_{s ∈ {1,…,m}^d} z_{s₁}(x) ⋯ z_{s_d}(x) ∂_{s_d} ⋯ ∂_{s₁} Q(x)`. -/
theorem factorial_smul_eq_sum_ckFueterProduct (d : ℕ)
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q)
    (hD : ∀ x, ckPointDirac Q x = 0) (x : EuclideanPoint (n + 1)) :
    (d.factorial : ℝ) • Q x =
      ∑ s : Fin d → Fin n, ckFueterProduct s x * ckPartialWord (Fin.succ ∘ s) Q x := by
  induction d generalizing Q with
  | zero => simp [ckFueterProduct, ckPartialWord]
  | succ d ih =>
    have hPs : ∀ l : Fin n, ContDiff ℝ ∞ (fun y => 𝔈 n (ckPartial l.succ Q y)) := fun l =>
      contDiff_coords_ckPartial hQ _
    have hPh : ∀ l : Fin n, CKHomogeneous d (ckPartial l.succ Q) := fun l => by
      simpa using ckHomogeneous_ckPartial hQ hh l.succ
    have hPD : ∀ l : Fin n, ∀ y, ckPointDirac (ckPartial l.succ Q) y = 0 := fun l y => by
      rw [ckPointDirac_ckPartial_of_contDiff hQ]
      have : ckPointDirac Q = fun _ => 0 := funext hD
      rw [this, ckPartial_const]
    calc ((d + 1).factorial : ℝ) • Q x
        = (d.factorial : ℝ) • (((d + 1 : ℕ) : ℝ) • Q x) := by
          rw [smul_smul, Nat.factorial_succ, Nat.cast_mul, mul_comm]
      _ = ∑ l : Fin n, ckFueterZ l x * ((d.factorial : ℝ) • ckPartial l.succ Q x) := by
          rw [smul_eq_sum_ckFueterZ_mul hQ hh hD x, Finset.smul_sum]
          simp only [mul_smul_comm]
      _ = ∑ l : Fin n, ∑ s : Fin d → Fin n,
            ckFueterProduct (Fin.cons l s : Fin (d + 1) → Fin n) x *
              ckPartialWord (Fin.succ ∘ (Fin.cons l s : Fin (d + 1) → Fin n)) Q x := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [ih (hPs l) (hPh l) (hPD l), Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [ckFueterProduct_cons, mul_assoc]
          rfl
      _ = ∑ s : Fin (d + 1) → Fin n, ckFueterProduct s x * ckPartialWord (Fin.succ ∘ s) Q x := by
          rw [← Fintype.sum_prod_type']
          exact Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ fun p => rfl

/-! ## Products with powers of `x₀` -/

theorem contDiff_ckAxisMonomial_smul (m : ℕ)
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ContDiff ℝ ∞ (fun y => 𝔈 n (P y))) :
    ContDiff ℝ ∞ (fun y => 𝔈 n (ckAxisMonomial m y • P y)) := by
  simpa using contDiff_ckAxisMonomial_sub_smul m 0 hP

/-- **`Dʲ((x₀ᵐ/m!) P) = (x₀^{m−j}/(m−j)!) P`** for `P` smooth and left monogenic, `j ≤ m`. -/
theorem ckPointDirac_iterate_ckAxisMonomial_smul_of_le
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ContDiff ℝ ∞ (fun y => 𝔈 n (P y))) (hD : ∀ x, ckPointDirac P x = 0) {m j : ℕ}
    (hj : j ≤ m) :
    (ckPointDirac^[j] fun x => ckAxisMonomial m x • P x) =
      fun x => ckAxisMonomial (m - j) x • P x := by
  have := ckPointDirac_iterate_ckAxisMonomial_sub_smul 0 hP hD j (m - j)
  simpa [show j + (m - j) = m by omega] using this

/-- `Dʲ((x₀ᵐ/m!) P) = 0` for `j > m`. -/
theorem ckPointDirac_iterate_ckAxisMonomial_smul_of_lt
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ContDiff ℝ ∞ (fun y => 𝔈 n (P y))) (hD : ∀ x, ckPointDirac P x = 0) {m j : ℕ}
    (hj : m < j) :
    (ckPointDirac^[j] fun x => ckAxisMonomial m x • P x) = fun _ => 0 := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + (m + 1) := ⟨j - (m + 1), by omega⟩
  rw [Function.iterate_add_apply, ckPointDirac_iterate_ckAxisMonomial_smul_eq_zero m hP hD]
  exact ckPointDirac_iterate_zero_fun r

/-- `D` lowers the degree of homogeneity by one. -/
theorem ckHomogeneous_ckPointDirac {d : ℕ}
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q) :
    CKHomogeneous (d - 1) (ckPointDirac Q) := by
  intro t x
  simp only [ckPointDirac, ckHomogeneous_ckPartial hQ hh _ t x, mul_smul_comm, smul_add,
    Finset.smul_sum]

theorem ckHomogeneous_ckPointDirac_iterate {d : ℕ}
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q) (j : ℕ) :
    CKHomogeneous (d - j) (ckPointDirac^[j] Q) := by
  induction j with
  | zero => simpa using hh
  | succ j ih =>
    rw [Function.iterate_succ_apply', show d - (j + 1) = d - j - 1 by omega]
    exact ckHomogeneous_ckPointDirac (contDiff_coords_ckPointDirac_iterate hQ j) ih

/-- `(x₀ᵐ/m!) R` is homogeneous of degree `m + d` for `R` homogeneous of degree `d`. -/
theorem ckHomogeneous_ckAxisMonomial_smul {m d : ℕ}
    {R : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n} (hR : CKHomogeneous d R) :
    CKHomogeneous (m + d) (fun x => ckAxisMonomial m x • R x) := by
  intro t x
  simp only [hR t x, ckAxisMonomial, Pi.smul_apply, smul_eq_mul, smul_smul, pow_add, mul_pow]
  congr 1
  ring

/-- **The decomposition in `x₀`**: a smooth `Q`, homogeneous of degree `d`, with `Dᵏ Q = 0`,
`k ≤ d + 1`, is `∑_{m<k} (x₀ᵐ/m!) R_m` with `R_m` smooth, homogeneous of degree `d − m` and left
monogenic. -/
theorem exists_eq_sum_ckAxisMonomial_smul {d : ℕ} : ∀ (k : ℕ), k ≤ d + 1 →
    ∀ {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n},
    ContDiff ℝ ∞ (fun y => 𝔈 n (Q y)) → CKHomogeneous d Q → (∀ x, (ckPointDirac^[k] Q) x = 0) →
    ∃ R : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n,
      (∀ m < k, ContDiff ℝ ∞ (fun y => 𝔈 n (R m y)) ∧ CKHomogeneous (d - m) (R m) ∧
        ∀ x, ckPointDirac (R m) x = 0) ∧
      ∀ x, Q x = ∑ m ∈ Finset.range k, ckAxisMonomial m x • R m x
  | 0, _, Q, _, _, hD => ⟨fun _ _ => 0, fun m hm => absurd hm (by omega), fun x => by
      simpa using hD x⟩
  | k + 1, hk, Q, hQ, hh, hD => by
    set Rk := ckPointDirac^[k] Q
    have hRs : ContDiff ℝ ∞ (fun y => 𝔈 n (Rk y)) := contDiff_coords_ckPointDirac_iterate hQ k
    have hRh : CKHomogeneous (d - k) Rk := ckHomogeneous_ckPointDirac_iterate hQ hh k
    have hRD : ∀ x, ckPointDirac Rk x = 0 := fun x => by
      have := hD x
      rwa [Function.iterate_succ_apply'] at this
    set Q' := fun x => Q x - ckAxisMonomial k x • Rk x
    have hQ's : ContDiff ℝ ∞ (fun y => 𝔈 n (Q' y)) := by
      simp only [Q', map_sub]
      exact hQ.sub (contDiff_ckAxisMonomial_smul k hRs)
    have hQ'h : CKHomogeneous d Q' := by
      intro t x
      have h2 := ckHomogeneous_ckAxisMonomial_smul (m := k) hRh t x
      rw [show k + (d - k) = d by omega] at h2
      simp only [Q', hh t x, h2, smul_sub]
    have hQ'D : ∀ x, (ckPointDirac^[k] Q') x = 0 := fun x => by
      have h := congrFun (ckPointDirac_iterate_sub hQ (contDiff_ckAxisMonomial_smul k hRs) k) x
      rw [ckPointDirac_iterate_ckAxisMonomial_smul_of_le hRs hRD le_rfl] at h
      simp only [Nat.sub_self, ckAxisMonomial_zero, one_smul] at h
      exact h.trans (sub_self _)
    obtain ⟨R, hR, hQR⟩ := exists_eq_sum_ckAxisMonomial_smul k (by omega) hQ's hQ'h hQ'D
    refine ⟨Function.update R k Rk, fun m hm => ?_, fun x => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · rw [Function.update_of_ne (by omega)]; exact hR m hm
      · rw [Function.update_self]; exact ⟨hRs, hRh, hRD⟩
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∀ m ∈ Finset.range k, ckAxisMonomial m x • Function.update R k Rk m x =
          ckAxisMonomial m x • R m x := fun m hm => by
        rw [Function.update_of_ne (by simpa using (Finset.mem_range.1 hm).ne)]
      rw [Finset.sum_congr rfl this, ← hQR x]
      simp [Q']

/-! ## Fueter's formula for `Dᵏ` -/

/-- Spatial partials pass through factors `x₀ʲ/j!`. -/
theorem ckPartial_succ_ckAxisMonomial_smul_zero (j : ℕ) (i : Fin n)
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ContDiff ℝ ∞ (fun y => 𝔈 n (P y))) :
    ckPartial i.succ (fun x => ckAxisMonomial j x • P x) =
      fun x => ckAxisMonomial j x • ckPartial i.succ P x := by
  cases j with
  | zero => simp
  | succ k => simpa using ckPartial_succ_ckAxisMonomial_smul k 0 i hP

theorem ckPartialWord_ckAxisMonomial_smul {d : ℕ} (s : Fin d → Fin n) (j : ℕ)
    {P : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hP : ContDiff ℝ ∞ (fun y => 𝔈 n (P y))) :
    ckPartialWord (Fin.succ ∘ s) (fun x => ckAxisMonomial j x • P x) =
      fun x => ckAxisMonomial j x • ckPartialWord (Fin.succ ∘ s) P x := by
  induction d generalizing P with
  | zero => rfl
  | succ d ih =>
    change ckPartialWord (Fin.succ ∘ Fin.tail s)
      (ckPartial (s 0).succ fun x => ckAxisMonomial j x • P x) = _
    rw [ckPartial_succ_ckAxisMonomial_smul_zero j (s 0) hP,
      ih (Fin.tail s) (contDiff_coords_ckPartial hP _)]
    rfl

@[deprecated (since := "2026-11-18")]
alias ckIterPartial_ckAxisMonomial_smul := ckPartialWord_ckAxisMonomial_smul

theorem ckPartialWord_finset_sum {d : ℕ} (s : Fin d → Fin (n + 1)) {ι : Type*} (t : Finset ι)
    {F : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hF : ∀ i ∈ t, ContDiff ℝ ∞ (fun y => 𝔈 n (F i y))) :
    ckPartialWord s (fun x => ∑ i ∈ t, F i x) = fun x => ∑ i ∈ t, ckPartialWord s (F i) x := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    have h : ckPartial (s 0) (fun x => ∑ i ∈ t, F i x) =
        fun x => ∑ i ∈ t, ckPartial (s 0) (F i) x := funext fun y =>
      ckPartial_finset_sum t (fun i hi => (hF i hi).differentiable (by simp) y) _
    change ckPartialWord (Fin.tail s) (ckPartial (s 0) fun x => ∑ i ∈ t, F i x) = _
    rw [h, ih (Fin.tail s) fun i hi => contDiff_coords_ckPartial (hF i hi) _]
    rfl

@[deprecated (since := "2026-11-18")] alias ckIterPartial_finset_sum := ckPartialWord_finset_sum

theorem ckPartialWord_zero_fun {d : ℕ} (s : Fin d → Fin (n + 1)) :
    ckPartialWord s (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra n)) =
      fun _ => 0 := by
  have := ckPartialWord_finset_sum s (∅ : Finset ℕ) (F := fun _ _ => 0) (by simp)
  simpa using this

@[deprecated (since := "2026-11-18")] alias ckIterPartial_zero_fun := ckPartialWord_zero_fun

/-- **Fueter's formula for `Dᵏ`** [DB78, Proposition 2.3, Corollary 1]: a smooth `Q`, homogeneous of
degree `d`, with `DᵏQ = 0`, `k ≤ d + 1`, is
`Q(x) = ∑_{m<k} ∑_{s ∈ {1,…,m}^{d−m}} (x₀ᵐ/m!)(1/(d−m)!) z_{s₁}(x) ⋯ z_{s_{d−m}}(x)
∂_{s_{d−m}} ⋯ ∂_{s₁} DᵐQ(x)`, the derivatives being constants. -/
theorem eq_sum_ckFueterProduct_ckPointDirac_iterate {d k : ℕ} (hk : k ≤ d + 1)
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q)
    (hD : ∀ x, (ckPointDirac^[k] Q) x = 0) (x : EuclideanPoint (n + 1)) :
    Q x = ∑ m ∈ Finset.range k, ∑ s : Fin (d - m) → Fin n,
      (ckAxisMonomial m x * ((d - m).factorial : ℝ)⁻¹) •
        (ckFueterProduct s x * ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[m] Q) x) := by
  obtain ⟨R, hR, hQR⟩ := exists_eq_sum_ckAxisMonomial_smul k hk hQ hh hD
  have hQfun : Q = fun y => ∑ m ∈ Finset.range k, ckAxisMonomial m y • R m y := funext hQR
  have hterm : ∀ m m', m' < k → (ckPointDirac^[m] fun y => ckAxisMonomial m' y • R m' y) =
      if m ≤ m' then (fun y => ckAxisMonomial (m' - m) y • R m' y) else fun _ => 0 := by
    intro m m' hm'
    obtain ⟨hs, -, hDR⟩ := hR m' hm'
    split_ifs with hmm
    · exact ckPointDirac_iterate_ckAxisMonomial_smul_of_le hs hDR hmm
    · exact ckPointDirac_iterate_ckAxisMonomial_smul_of_lt hs hDR (by omega)
  refine (hQR x).trans (Finset.sum_congr rfl fun m hm => ?_)
  have hmk := Finset.mem_range.1 hm
  obtain ⟨hs, hhR, hDR⟩ := hR m hmk
  have hF := factorial_smul_eq_sum_ckFueterProduct (d - m) hs hhR hDR x
  have hfac : ((d - m).factorial : ℝ) ≠ 0 := by positivity
  have hder : ∀ s : Fin (d - m) → Fin n, ckPartialWord (Fin.succ ∘ s) (R m) x =
      ckPartialWord (Fin.succ ∘ s) (ckPointDirac^[m] Q) x := by
    intro s
    rw [ckPartialWord_eq_const hs hhR, ckPartialWord_eq_const
      (contDiff_coords_ckPointDirac_iterate hQ m) (ckHomogeneous_ckPointDirac_iterate hQ hh m)]
    have hRs : ∀ m' ∈ Finset.range k,
        ContDiff ℝ ∞ (fun y => 𝔈 n (ckAxisMonomial m' y • R m' y)) := fun m' hm' =>
      contDiff_ckAxisMonomial_smul m' (hR m' (Finset.mem_range.1 hm')).1
    have hDQ : (ckPointDirac^[m] Q) = fun y => ∑ m' ∈ Finset.range k,
        (ckPointDirac^[m] fun y => ckAxisMonomial m' y • R m' y) y := by
      rw [hQfun]
      exact ckPointDirac_iterate_finset_sum _ hRs m
    rw [hDQ, ckPartialWord_finset_sum _ _
      (F := fun m' => ckPointDirac^[m] fun y => ckAxisMonomial m' y • R m' y) fun m' hm' =>
      contDiff_coords_ckPointDirac_iterate (hRs m' hm') m]
    beta_reduce
    rw [Finset.sum_eq_single m]
    · simp only [hterm m m hmk, le_refl, ↓reduceIte, Nat.sub_self]
      rw [ckPartialWord_ckAxisMonomial_smul s 0 hs]
      simp
    · intro m' hm' hne
      rw [hterm m m' (Finset.mem_range.1 hm')]
      split_ifs with hmm
      · rw [ckPartialWord_ckAxisMonomial_smul s _ (hR m' (Finset.mem_range.1 hm')).1]
        simp [ckAxisMonomial, show m' - m ≠ 0 by omega]
      · rw [ckPartialWord_zero_fun]
    · intro h; exact absurd hm h
  calc ckAxisMonomial m x • R m x
      = ckAxisMonomial m x • (((d - m).factorial : ℝ)⁻¹ • (((d - m).factorial : ℝ) • R m x)) := by
        rw [smul_smul (((d - m).factorial : ℝ)⁻¹), inv_mul_cancel₀ hfac, one_smul]
    _ = _ := by
        rw [hF, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hder s, smul_smul]

/-- **`D^{d+1}Q = 0`** for `Q` smooth and homogeneous of degree `d`: `D^dQ` is homogeneous of degree
`0`, so constant. -/
theorem ckPointDirac_iterate_succ_eq_zero_of_ckHomogeneous {d : ℕ}
    {Q : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra n}
    (hQ : ContDiff ℝ ∞ (fun y => 𝔈 n (Q y))) (hh : CKHomogeneous d Q)
    (x : EuclideanPoint (n + 1)) : (ckPointDirac^[d + 1] Q) x = 0 := by
  have h0 := ckHomogeneous_ckPointDirac_iterate hQ hh d
  rw [Nat.sub_self] at h0
  have hc : (ckPointDirac^[d] Q) = fun _ => (ckPointDirac^[d] Q) 0 := funext fun y => by
    have := h0 0 y
    simp only [zero_smul, pow_zero, one_smul] at this
    exact this.symm
  rw [Function.iterate_succ_apply', hc]
  simp [ckPointDirac, ckPartial_const]

end CliffordAnalysis
