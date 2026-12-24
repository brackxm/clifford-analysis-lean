/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.CliffordFourierClassKernel
public import CliffordAnalysis.Transform.EvenCliffordFourierClosedForms
public import ClassicalAnalysis.SpecialFunctions.BesselRatioCalculus

/-!
# The Clifford–Fourier system of the kernels of the class

[DBDS11, (1.1), (4.1)–(4.2), (5.1)–(5.2), pp. 10–11 and p. 21].  For a parabivector kernel
`K = F(q, s) + G(q, s) (x ∧ y)` (`scalarBivectorKernel F G`, `q = |x ∧ y|²`, `s = ⟨x, y⟩`), the
left Dirac operator in `y` and the right one in `x` (`kernelDiracLeft`, `kernelDiracRight`) are,
with the partial derivatives `F_q, F_s, G_q, G_s` and `t∂_t = 2q∂_q`, `(1/t)∂_t = 2∂_q`,

`∂_y[K] = x (F_s + (m − 1)G + 2q G_q) + x (x ∧ y)(G_s − 2F_q)`   (p. 10),
`[K]∂_x = y (F_s + (m − 1)G + 2q G_q) − y (x ∧ y)(G_s − 2F_q)`.

Hence the Clifford–Fourier system `∂_y[K⁺] = c K⁻ x`, `[K⁺]∂_x = c y K⁻`, `K⁻(x, y) = K⁺(x, −y)ᶜ`,
reduces to the scalar system (4.2) (`c = a = (−1)^{m/2}`) and (5.2) (`c = I a`,
`a = (−1)^{(m+1)/2}`).  The kernels `cfClassKernelOf a b i ν` of
`Transform/CliffordFourierClassKernel.lean` satisfy it whenever `b = c(−1)ⁱ ā` and `a = c(−1)ⁱ b̄`:
the profile identities `∂_s H^n_ν = n H^{n−1}_ν`, `∂_q H^n_ν = −H^n_{ν+1}/2` and
`2(ν + 1) H^n_{ν+1} − q H^n_{ν+2} = H^n_ν + n(n − 1) H^{n−2}_ν` of
`ClassicalAnalysis/SpecialFunctions/BesselRatioCalculus.lean` give, with `ν = (m − 3)/2`,
`f̃ = −i H^{i−1}_ν`, `f̂ = H^i_ν`, `g = H^i_{ν+1}`:
`∂_y[f̃ + (x ∧ y) g] = x f̂`, `∂_y[f̂] = −x f̃ + x (x ∧ y) g`.

## Main results

* `kernelDiracLeft_scalarBivectorKernel`, `kernelDiracRight_scalarBivectorKernel` — the Dirac
  calculus of p. 10.
* `sum_smul_fderiv_inner_right`, `sum_cliffordMulC_fderiv_euclideanWedge_right` —
  `∂_y[s] = x`, `∂_y[x ∧ y] = (m − 1) x` (p. 10); `∂_y[t] = x (y ∧ x)/t` is the library's
  `sum_fderiv_wedgeNorm_smul`, `x (x ∧ y) = −(x ∧ y) x` its `euclideanVec_left_mul_euclideanWedge`.
* `cfClassKernelOf_system` — the system for the
  kernels; `cfClassKernelEven_system` — **(4.1)** for `K^i_{+,m}` of even dimension;
  `cfClassKernelOdd_system` — **(5.1)** for `K^i_{+,m}` of odd dimension, every `e_i ∈ ℂ`.
* the equivalence (4.1) ⇔ (4.2) of the paper for real `C¹` profiles is not formalized.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped RealInnerProductSpace ComplexConjugate

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)

/-! ## The Dirac operators on kernels -/

/-- **The left Dirac operator in the second variable**, `∂_y[k(x, y)] = ∑ⱼ eⱼ ∂_{yⱼ} k(x, y)`. -/
def kernelDiracLeft (k : E × E → CliffordCoordVec m) (p : E × E) : CliffordCoordVec m :=
  ∑ j, cliffordMulC (euclideanVec (EuclideanSpace.single j (1 : ℝ)))
    (fderiv ℝ k p (0, EuclideanSpace.single j 1))

/-- **The right Dirac operator in the first variable**, `[k(x, y)]∂_x = ∑ⱼ ∂_{xⱼ} k(x, y) eⱼ`. -/
def kernelDiracRight (k : E × E → CliffordCoordVec m) (p : E × E) : CliffordCoordVec m :=
  ∑ j, cliffordMulRightC (euclideanVec (EuclideanSpace.single j (1 : ℝ)))
    (fderiv ℝ k p (EuclideanSpace.single j 1, 0))

/-! ## The auxiliary displays of p. 10 -/

/-- **`∂_y[⟨x, y⟩] = x`**. -/
theorem sum_smul_fderiv_inner_right (x y : E) :
    ∑ j, fderiv ℝ (fun z : E => ⟪x, z⟫) y (EuclideanSpace.single j 1) •
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) = euclideanVec x := by
  have hd : HasFDerivAt (fun z : E => ⟪x, z⟫) (innerSL ℝ x) y := (innerSL ℝ x).hasFDerivAt
  have h : ∀ v, fderiv ℝ (fun z : E => ⟪x, z⟫) y v = ⟪x, v⟫ := fun v => by
    rw [hd.fderiv]; rfl
  simp_rw [h, EuclideanSpace.inner_single_right]
  simpa using sum_smul_euclideanVec_single x

/-- **`∂_y[x ∧ y] = (m − 1) x`**. -/
theorem sum_cliffordMulC_fderiv_euclideanWedge_right (x y : E) :
    ∑ j, cliffordMulC (euclideanVec (EuclideanSpace.single j (1 : ℝ)))
        (fderiv ℝ (fun z : E => cliffordC m (euclideanWedge x z)) y (EuclideanSpace.single j 1)) =
      cliffordC m (((m : ℝ) - 1) • euclideanVec x) := by
  have e : (fun z : E => cliffordC m (euclideanWedge x z)) = euclideanWedgeCL m x :=
    funext fun z => (euclideanWedgeCL_apply x z).symm
  simp_rw [e, (euclideanWedgeCL m x).fderiv, euclideanWedgeCL_apply, cliffordMulC_cliffordC,
    ← map_sum, sum_euclideanVec_single_mul_euclideanWedge_single]

/-! ## The Dirac calculus of `F + G (x ∧ y)` -/

private theorem wedgeNormSqDeriv_zero_single (x y : E) (j : Fin m) :
    wedgeNormSqDeriv x y 0 (EuclideanSpace.single j 1) =
      2 * ‖x‖ ^ 2 * y j - 2 * ⟪x, y⟫ * x j := by
  simp [wedgeNormSqDeriv, EuclideanSpace.inner_single_right]

private theorem wedgeNormSqDeriv_single_zero (x y : E) (j : Fin m) :
    wedgeNormSqDeriv y x 0 (EuclideanSpace.single j 1) =
      2 * ‖y‖ ^ 2 * x j - 2 * ⟪x, y⟫ * y j := by
  simp [wedgeNormSqDeriv, EuclideanSpace.inner_single_right, real_inner_comm]

private theorem sum_smul_add_smul (x y : E) (A B : ℝ) :
    ∑ j, (A * y j + B * x j) • euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      A • euclideanVec y + B • euclideanVec x := by
  simp_rw [add_smul, sum_add_distrib, mul_smul, ← smul_sum, sum_smul_euclideanVec_single]

/-- `y (x ∧ y) = |y|² x − ⟨x, y⟩ y`. -/
private theorem euclideanVec_right_mul_euclideanWedge' (x y : E) :
    euclideanVec y * euclideanWedge x y = ‖y‖ ^ 2 • euclideanVec x - ⟪x, y⟫ • euclideanVec y := by
  rw [euclideanVec_right_mul_euclideanWedge, euclideanWedge_mul_euclideanVec_right]
  module

/-- **The left Dirac operator of `F + G (x ∧ y)`** [DBDS11, p. 10]:
`∂_y[K] = x (F_s + (m − 1)G + 2q G_q) + x (x ∧ y)(G_s − 2F_q)`. -/
theorem kernelDiracLeft_scalarBivectorKernel {F G : ℝ × ℝ → ℝ} {Fq Fs Gq Gs : ℝ} (x y : E)
    (hF : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Fs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x y, ⟪x, y⟫))
    (hG : HasFDerivAt G (Gq • ContinuousLinearMap.fst ℝ ℝ ℝ + Gs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x y, ⟪x, y⟫)) :
    kernelDiracLeft (scalarBivectorKernel F G) (x, y) =
      cliffordC m (euclideanVec x *
        ((Fs + ((m : ℝ) - 1) * G (wedgeNormSq x y, ⟪x, y⟫) + 2 * wedgeNormSq x y * Gq) • 1 +
          (Gs - 2 * Fq) • euclideanWedge x y)) := by
  unfold kernelDiracLeft
  simp_rw [fderiv_scalarBivectorKernel x y _ hF hG, cliffordMulC_cliffordC, ← map_sum]
  congr 1
  set W := euclideanWedge x y
  have hterm : ∀ j, euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
      ((Fq * wedgeNormSqDeriv x y 0 (EuclideanSpace.single j 1) +
          Fs * ⟪x, EuclideanSpace.single j 1⟫) • 1 +
        (Gq * wedgeNormSqDeriv x y 0 (EuclideanSpace.single j 1) +
          Gs * ⟪x, EuclideanSpace.single j 1⟫) • W +
        G (wedgeNormSq x y, ⟪x, y⟫) • euclideanWedge x (EuclideanSpace.single j 1)) =
      (Fq * (2 * ‖x‖ ^ 2) * y j + (Fs - Fq * (2 * ⟪x, y⟫)) * x j) •
          euclideanVec (EuclideanSpace.single j (1 : ℝ)) +
        ((Gq * (2 * ‖x‖ ^ 2) * y j + (Gs - Gq * (2 * ⟪x, y⟫)) * x j) •
          euclideanVec (EuclideanSpace.single j (1 : ℝ))) * W +
        G (wedgeNormSq x y, ⟪x, y⟫) • (euclideanVec (EuclideanSpace.single j (1 : ℝ)) *
          euclideanWedge x (EuclideanSpace.single j 1)) := fun j => by
    rw [wedgeNormSqDeriv_zero_single]
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, mul_add,
      mul_smul_comm, mul_one, smul_mul_assoc]
    module
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_add_distrib, ← sum_mul, ← smul_sum,
    sum_smul_add_smul, sum_smul_add_smul, sum_euclideanVec_single_mul_euclideanWedge_single,
    add_mul, smul_mul_assoc, smul_mul_assoc, euclideanVec_right_mul_euclideanWedge',
    euclideanVec_mul_euclideanWedge_left, mul_add, mul_smul_comm, mul_one, mul_smul_comm,
    euclideanVec_mul_euclideanWedge_left, wedgeNormSq]
  module

/-- `K_{F,G}(x, y) = K_{F,−G}(y, x)`. -/
private theorem scalarBivectorKernel_swap' (F G : ℝ × ℝ → ℝ) (p : E × E) :
    scalarBivectorKernel F G p = scalarBivectorKernel F (fun z => -G z) (p.2, p.1) := by
  simp only [scalarBivectorKernel, wedgeNormSq_comm, real_inner_comm, euclideanWedge_swap p.1 p.2,
    neg_smul, smul_neg, neg_neg]

/-- **The right Dirac operator of `F + G (x ∧ y)`**:
`[K]∂_x = y (F_s + (m − 1)G + 2q G_q) − y (x ∧ y)(G_s − 2F_q)`. -/
theorem kernelDiracRight_scalarBivectorKernel {F G : ℝ × ℝ → ℝ} {Fq Fs Gq Gs : ℝ} (x y : E)
    (hF : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Fs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x y, ⟪x, y⟫))
    (hG : HasFDerivAt G (Gq • ContinuousLinearMap.fst ℝ ℝ ℝ + Gs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq x y, ⟪x, y⟫)) :
    kernelDiracRight (scalarBivectorKernel F G) (x, y) =
      cliffordC m (euclideanVec y *
        ((Fs + ((m : ℝ) - 1) * G (wedgeNormSq x y, ⟪x, y⟫) + 2 * wedgeNormSq x y * Gq) • 1 -
          (Gs - 2 * Fq) • euclideanWedge x y)) := by
  have hz : (wedgeNormSq y x, ⟪y, x⟫) = (wedgeNormSq x y, ⟪x, y⟫) := by
    rw [wedgeNormSq_comm, real_inner_comm]
  have hF' : HasFDerivAt F (Fq • ContinuousLinearMap.fst ℝ ℝ ℝ + Fs • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq y x, ⟪y, x⟫) := hz ▸ hF
  have hG' : HasFDerivAt (fun z => -G z)
      ((-Gq) • ContinuousLinearMap.fst ℝ ℝ ℝ + (-Gs) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (wedgeNormSq y x, ⟪y, x⟫) := by
    have := (hz ▸ hG).neg
    convert this using 1
    ext <;> simp
  set L : E × E →L[ℝ] E × E :=
    (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E) with hL
  have hK : scalarBivectorKernel (m := m) F G = scalarBivectorKernel F (fun z => -G z) ∘ L := by
    funext p; rw [scalarBivectorKernel_swap']; rfl
  have hd := differentiableAt_scalarBivectorKernel (m := m) (p := (y, x)) hF'.differentiableAt
    hG'.differentiableAt
  have hfd : ∀ v : E × E, fderiv ℝ (scalarBivectorKernel (m := m) F G) (x, y) v =
      fderiv ℝ (scalarBivectorKernel F (fun z => -G z)) (y, x) (L v) := fun v => by
    rw [hK, fderiv_comp (x, y) (by simpa [hL] using hd) L.differentiableAt, L.fderiv]
    rfl
  unfold kernelDiracRight
  simp_rw [hfd]
  have hLv : ∀ j, L (EuclideanSpace.single j (1 : ℝ), (0 : E)) =
      ((0 : E), EuclideanSpace.single j (1 : ℝ)) := fun j => rfl
  simp_rw [hLv, fderiv_scalarBivectorKernel y x _ hF' hG', cliffordMulRightC_cliffordC, ← map_sum]
  congr 1
  set W := euclideanWedge x y
  have hterm : ∀ j, ((Fq * wedgeNormSqDeriv y x 0 (EuclideanSpace.single j 1) +
          Fs * ⟪y, EuclideanSpace.single j 1⟫) • 1 +
        (-Gq * wedgeNormSqDeriv y x 0 (EuclideanSpace.single j 1) +
          -Gs * ⟪y, EuclideanSpace.single j 1⟫) • euclideanWedge y x +
        (-G (wedgeNormSq y x, ⟪y, x⟫)) • euclideanWedge y (EuclideanSpace.single j 1)) *
        euclideanVec (EuclideanSpace.single j (1 : ℝ)) =
      (Fq * (2 * ‖y‖ ^ 2) * x j + (Fs - Fq * (2 * ⟪x, y⟫)) * y j) •
          euclideanVec (EuclideanSpace.single j (1 : ℝ)) +
        W * ((Gq * (2 * ‖y‖ ^ 2) * x j + (Gs - Gq * (2 * ⟪x, y⟫)) * y j) •
          euclideanVec (EuclideanSpace.single j (1 : ℝ))) +
        G (wedgeNormSq x y, ⟪x, y⟫) • (euclideanWedge (EuclideanSpace.single j 1) y *
          euclideanVec (EuclideanSpace.single j (1 : ℝ))) := fun j => by
    rw [wedgeNormSqDeriv_single_zero, hz, euclideanWedge_swap x y,
      euclideanWedge_swap (EuclideanSpace.single j 1) y]
    simp only [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, add_mul,
      smul_mul_assoc, mul_smul_comm, neg_mul, smul_neg, real_inner_comm y x]
    module
  rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_add_distrib, ← mul_sum, ← smul_sum,
    sum_smul_add_smul, sum_smul_add_smul, sum_euclideanWedge_single_mul_euclideanVec_single,
    mul_add, mul_smul_comm, mul_smul_comm, euclideanWedge_mul_euclideanVec_right,
    euclideanWedge_mul_euclideanVec_left, mul_sub, mul_smul_comm, mul_one, mul_smul_comm,
    euclideanVec_right_mul_euclideanWedge', wedgeNormSq]
  module

/-! ## The conjugation `λᶜ` -/

theorem cliffordCoordConj_add (v w : CliffordCoordVec m) :
    cliffordCoordConj (v + w) = cliffordCoordConj v + cliffordCoordConj w := by
  ext A; simp [cliffordCoordConj_apply]

theorem cliffordCoordConj_smul (z : ℂ) (v : CliffordCoordVec m) :
    cliffordCoordConj (z • v) = conj z • cliffordCoordConj v := by
  ext A; simp [cliffordCoordConj_apply]

theorem cliffordCoordConj_cliffordC (r : EuclideanCliffordAlgebra m) :
    cliffordCoordConj (cliffordC m r) = cliffordC m r := by
  ext A; simp [cliffordCoordConj_apply, cliffordC_apply]

/-! ## The kernels `cfClassKernelOf` -/

/-- `f̃ = −i H^{i−1}_ν` on `(q, s)`. -/
def cfProfileTilde (i : ℕ) (ν : ℝ) (z : ℝ × ℝ) : ℝ :=
  -(i : ℝ) * besselRatioProfile (i - 1) ν z.2 z.1

/-- `f̂ = H^i_ν` on `(q, s)`. -/
def cfProfileHat (i : ℕ) (ν : ℝ) (z : ℝ × ℝ) : ℝ := besselRatioProfile i ν z.2 z.1

/-- `g = H^i_{ν+1}` on `(q, s)`. -/
def cfProfileG (i : ℕ) (ν : ℝ) (z : ℝ × ℝ) : ℝ := besselRatioProfile i (ν + 1) z.2 z.1

/-- `K = a (f̃ + (x ∧ y) g) + b f̂`. -/
theorem cfClassKernelOf_eq (a b : ℂ) (i : ℕ) (ν : ℝ) (p : E × E) :
    cfClassKernelOf a b i ν p = a • scalarBivectorKernel (cfProfileTilde i ν) (cfProfileG i ν) p +
      b • scalarBivectorKernel (cfProfileHat i ν) 0 p := by
  simp only [cfClassKernelOf, scalarBivectorKernel, cfProfileTilde, cfProfileHat, cfProfileG,
    map_add, map_smul, Pi.zero_apply, zero_smul, add_zero, ← Complex.coe_smul, smul_add, smul_smul,
    add_smul]
  push_cast
  abel

theorem hasFDerivAt_cfProfileTilde {i : ℕ} {ν : ℝ} (hi : ((i / 2 : ℕ) : ℝ) < ν + 1) (q s : ℝ) :
    HasFDerivAt (cfProfileTilde i ν)
      ((-(i : ℝ) * -(besselRatioProfile (i - 1) (ν + 1) s q / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(i : ℝ) * (((i - 1 : ℕ) : ℝ) * besselRatioProfile (i - 1 - 1) ν s q)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) (q, s) := by
  have hi' : (((i - 1) / 2 : ℕ) : ℝ) < ν + 1 :=
    lt_of_le_of_lt (by exact_mod_cast Nat.div_le_div_right (Nat.sub_le i 1)) hi
  have h := (hasFDerivAt_besselRatioProfile hi' q s).const_mul (-(i : ℝ))
  exact h.congr_fderiv (by ext <;> simp)

theorem hasFDerivAt_cfProfileHat {i : ℕ} {ν : ℝ} (hi : ((i / 2 : ℕ) : ℝ) < ν + 1) (q s : ℝ) :
    HasFDerivAt (cfProfileHat i ν)
      ((-(besselRatioProfile i (ν + 1) s q / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((i : ℝ) * besselRatioProfile (i - 1) ν s q) • ContinuousLinearMap.snd ℝ ℝ ℝ) (q, s) :=
  hasFDerivAt_besselRatioProfile hi q s

theorem hasFDerivAt_cfProfileG {i : ℕ} {ν : ℝ} (hi : ((i / 2 : ℕ) : ℝ) < ν + 1) (q s : ℝ) :
    HasFDerivAt (cfProfileG i ν)
      ((-(besselRatioProfile i (ν + 1 + 1) s q / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((i : ℝ) * besselRatioProfile (i - 1) (ν + 1) s q) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (q, s) :=
  hasFDerivAt_besselRatioProfile (by linarith) q s

private theorem hasFDerivAt_zero' (z : ℝ × ℝ) :
    HasFDerivAt (0 : ℝ × ℝ → ℝ)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  exact (hasFDerivAt_const (0 : ℝ) z).congr_fderiv (by ext <;> simp)

private theorem kernelDirac_smul_add {k₁ k₂ : E × E → CliffordCoordVec m} {p : E × E} (a b : ℂ)
    (h₁ : DifferentiableAt ℝ k₁ p) (h₂ : DifferentiableAt ℝ k₂ p) :
    kernelDiracLeft (fun p => a • k₁ p + b • k₂ p) p =
        a • kernelDiracLeft k₁ p + b • kernelDiracLeft k₂ p ∧
      kernelDiracRight (fun p => a • k₁ p + b • k₂ p) p =
        a • kernelDiracRight k₁ p + b • kernelDiracRight k₂ p := by
  have hf : fderiv ℝ (fun p => a • k₁ p + b • k₂ p) p = a • fderiv ℝ k₁ p + b • fderiv ℝ k₂ p :=
    ((h₁.hasFDerivAt.const_smul a).add (h₂.hasFDerivAt.const_smul b)).fderiv
  unfold kernelDiracLeft kernelDiracRight
  constructor <;> simp [hf, map_add, map_smul, sum_add_distrib, smul_sum]

/-- `x (r + t W) = r x + t x W` in `ℂ_m`. -/
private theorem cliffordC_vec_mul (x W : EuclideanCliffordAlgebra m) (r t : ℝ) :
    cliffordC m (x * (r • 1 + t • W)) = (r : ℂ) • cliffordC m x + (t : ℂ) • cliffordC m (x * W) :=
        by
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul,
    Complex.coe_smul, Complex.coe_smul]

/-- `y (r − t W) = r y − t y W` in `ℂ_m`. -/
private theorem cliffordC_vec_mul_sub (y W : EuclideanCliffordAlgebra m) (r t : ℝ) :
    cliffordC m (y * (r • 1 - t • W)) = (r : ℂ) • cliffordC m y + (-(t : ℂ)) • cliffordC m (y *
        W) := by
  rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, map_sub, map_smul, map_smul, sub_eq_add_neg,
    ← neg_smul, ← Complex.coe_smul, ← Complex.coe_smul, Complex.ofReal_neg]

/-- `(α + β W) x = α x − β x W` when `W x = −x W`. -/
private theorem cliffordCoordMul_left_vec {x W : EuclideanCliffordAlgebra m} (h : W * x = -(x * W))
    (α β : ℂ) :
    cliffordCoordMul (α • cliffordC m 1 + β • cliffordC m W) (cliffordC m x) =
      α • cliffordC m x + (-β) • cliffordC m (x * W) := by
  rw [cliffordCoordMul_add_left, cliffordCoordMul_smul_left, cliffordCoordMul_smul_left,
    cliffordCoordMul_cliffordC, cliffordCoordMul_cliffordC, one_mul, h, map_neg, neg_smul, smul_neg]

/-- `y (α + β W) = α y + β y W`. -/
private theorem cliffordCoordMul_right_vec (y W : EuclideanCliffordAlgebra m) (α β : ℂ) :
    cliffordCoordMul (cliffordC m y) (α • cliffordC m 1 + β • cliffordC m W) =
      α • cliffordC m y + β • cliffordC m (y * W) := by
  rw [cliffordCoordMul_add_right, cliffordCoordMul_smul_right, cliffordCoordMul_smul_right,
    cliffordCoordMul_cliffordC, cliffordCoordMul_cliffordC, mul_one]

/-- The profile identity behind (4.1) and (5.1), `ν = (m − 3)/2`:
`∂_s f̃ + (m − 1) g + 2q ∂_q g = f̂`. -/
private theorem cfProfile_identity {i : ℕ} {ν : ℝ} (hν : ν = ((m : ℝ) - 3) / 2)
    (hi : ((i / 2 : ℕ) : ℝ) < ν + 1) (q s : ℝ) :
    -(i : ℝ) * (((i - 1 : ℕ) : ℝ) * besselRatioProfile (i - 1 - 1) ν s q) +
        ((m : ℝ) - 1) * cfProfileG i ν (q, s) + 2 * q * -(besselRatioProfile i (ν + 1 + 1) s q / 2)
            =
      besselRatioProfile i ν s q := by
  have hr := besselRatioProfile_recurrence hi s q
  have e : (i : ℝ) * ((i - 1 : ℕ) : ℝ) = (i : ℝ) * ((i : ℝ) - 1) := by
    rcases i with _ | i
    · simp
    · push_cast; ring
  rw [show i - 1 - 1 = i - 2 by omega, show ν + 1 + 1 = ν + 2 by ring]
  simp only [cfProfileG]
  rw [show (m : ℝ) - 1 = 2 * (ν + 1) by rw [hν]; ring]
  linear_combination hr - besselRatioProfile (i - 2) ν s q * e

/-- `(−1)^{i−1} f̃ = −(−1)ⁱ f̃`. -/
private theorem neg_one_pow_sub_one_mul (i : ℕ) (r : ℝ) :
    (-1 : ℝ) ^ (i - 1) * (-(i : ℝ) * r) = -((-1) ^ i * (-(i : ℝ) * r)) := by
  rcases i with _ | i
  · simp
  · rw [show i + 1 - 1 = i by omega, pow_succ]; ring

private theorem smul_add_smul_eq {u v : CliffordCoordVec m} {a b c α₁ β₁ α₂ β₂ α β : ℂ}
    (h₁ : a * α₁ + b * α₂ = c * α) (h₂ : a * β₁ + b * β₂ = c * β) :
    a • (α₁ • u + β₁ • v) + b • (α₂ • u + β₂ • v) = c • (α • u + β • v) := by
  rw [smul_add c, smul_smul, smul_smul, ← h₁, ← h₂]; module

/-- The value `K(x, −y)ᶜ` of the kernel. -/
private theorem cfClassKernelMinus_cfClassKernelOf (a b : ℂ) (i : ℕ) (ν : ℝ) (x y : E) :
    cfClassKernelMinus (cfClassKernelOf a b i ν) (x, y) =
      (conj a * (((-1) ^ i * (i * besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y)) : ℝ) : ℂ) +
          conj b * (((-1) ^ i * besselRatioProfile i ν ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ)) •
          cliffordC m 1 +
        (-(conj a * (((-1) ^ i * besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℝ) : ℂ))) •
          cliffordC m (euclideanWedge x y) := by
  have e := neg_one_pow_sub_one_mul i (besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y))
  simp only [cfClassKernelMinus, cfClassKernelOf, inner_neg_right, wedgeNormSq_neg_right,
    euclideanWedge_neg_right, besselRatioProfile_neg, cliffordCoordConj_add, cliffordCoordConj_smul,
    cliffordCoordConj_cliffordC, map_add, map_mul, Complex.conj_ofReal, map_neg, smul_neg,
    ← neg_smul]
  congr 2
  · rw [show -(i : ℝ) * ((-1) ^ (i - 1) * besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y)) =
      (-1) ^ (i - 1) * (-(i : ℝ) * besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y)) by ring,
          e]
    push_cast; ring

/-- **The Clifford–Fourier system for the kernels**: with `ν = (m − 3)/2`, every order `ν − ℓ`,
`ℓ ≤ i/2`, above `−1`, and `b = c(−1)ⁱ ā`, `a = c(−1)ⁱ b̄`,
`∂_y[K(x, y)] = c K⁻(x, y) x` and `[K(x, y)]∂_x = c y K⁻(x, y)`, `K⁻(x, y) = K(x, −y)ᶜ`. -/
theorem cfClassKernelOf_system {a b c : ℂ} {i : ℕ} {ν : ℝ} (hν : ν = ((m : ℝ) - 3) / 2)
    (hi : ((i / 2 : ℕ) : ℝ) < ν + 1) (hb : b = c * (-1) ^ i * conj a)
    (ha : a = c * (-1) ^ i * conj b) (x y : E) :
    kernelDiracLeft (cfClassKernelOf a b i ν) (x, y) =
        c • cliffordCoordMul (cfClassKernelMinus (cfClassKernelOf a b i ν) (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelOf a b i ν) (x, y) =
        c • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelMinus (cfClassKernelOf a b i ν) (x, y)) := by
  have hT := hasFDerivAt_cfProfileTilde hi (wedgeNormSq x y) ⟪x, y⟫
  have hH := hasFDerivAt_cfProfileHat hi (wedgeNormSq x y) ⟪x, y⟫
  have hG := hasFDerivAt_cfProfileG hi (wedgeNormSq x y) ⟪x, y⟫
  have h0 := hasFDerivAt_zero' (wedgeNormSq x y, ⟪x, y⟫)
  have hK : cfClassKernelOf (m := m) a b i ν = fun p =>
      a • scalarBivectorKernel (cfProfileTilde i ν) (cfProfileG i ν) p +
        b • scalarBivectorKernel (cfProfileHat i ν) 0 p := funext (cfClassKernelOf_eq a b i ν)
  have hd := kernelDirac_smul_add (p := (x, y)) a b
    (differentiableAt_scalarBivectorKernel (m := m) hT.differentiableAt hG.differentiableAt)
    (differentiableAt_scalarBivectorKernel (m := m) hH.differentiableAt h0.differentiableAt)
  have id1 := congrArg (fun r : ℝ => (r : ℂ))
    (cfProfile_identity (m := m) hν hi (wedgeNormSq x y) ⟪x, y⟫)
  simp only [cfProfileG] at id1
  push_cast at id1
  have hmin := cfClassKernelMinus_cfClassKernelOf (m := m) a b i ν x y
  have hWx : euclideanWedge x y * euclideanVec x = -(euclideanVec x * euclideanWedge x y) := by
    rw [euclideanVec_left_mul_euclideanWedge, neg_neg]
  rw [← hK] at hd
  constructor
  · rw [hd.1, kernelDiracLeft_scalarBivectorKernel x y hT hG,
      kernelDiracLeft_scalarBivectorKernel x y hH h0, hmin, cliffordC_vec_mul, cliffordC_vec_mul,
      cliffordCoordMul_left_vec hWx]
    refine smul_add_smul_eq ?_ ?_
    · simp only [cfProfileG, Pi.zero_apply]
      push_cast
      linear_combination a * id1 +
        ((i : ℂ) * (besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y) : ℂ)) * hb +
        (besselRatioProfile i ν ⟪x, y⟫ (wedgeNormSq x y) : ℂ) * ha
    · push_cast
      linear_combination (besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℂ) * hb
  · rw [hd.2, kernelDiracRight_scalarBivectorKernel x y hT hG,
      kernelDiracRight_scalarBivectorKernel x y hH h0, hmin, cliffordC_vec_mul_sub,
      cliffordC_vec_mul_sub, cliffordCoordMul_right_vec]
    refine smul_add_smul_eq ?_ ?_
    · simp only [cfProfileG, Pi.zero_apply]
      push_cast
      linear_combination a * id1 +
        ((i : ℂ) * (besselRatioProfile (i - 1) ν ⟪x, y⟫ (wedgeNormSq x y) : ℂ)) * hb +
        (besselRatioProfile i ν ⟪x, y⟫ (wedgeNormSq x y) : ℂ) * ha
    · push_cast
      linear_combination (-(besselRatioProfile i (ν + 1) ⟪x, y⟫ (wedgeNormSq x y) : ℂ)) * hb


/-- `⌊i/2⌋ < (m − 1)/2` for `i ≤ m − 2`: every Bessel order of `K^i_{+,m}` exceeds `−1`. -/
theorem cast_div_two_lt_of_le {m i : ℕ} (hm : 2 ≤ m) (hi : i ≤ m - 2) :
    ((i / 2 : ℕ) : ℝ) < ((m : ℝ) - 3) / 2 + 1 := by
  have h : 2 * (i / 2) ≤ m - 2 := (Nat.mul_div_le i 2).trans hi
  have h' : (2 : ℝ) * ((i / 2 : ℕ) : ℝ) ≤ (m : ℝ) - 2 := by
    have := (Nat.cast_le (α := ℝ)).2 h; push_cast [Nat.cast_sub hm] at this; linarith
  linarith

variable (m) in
/-- **[DBDS11, (4.1)]**: the kernel `K^i_{+,m}` of (4.6) satisfies the Clifford–Fourier system
`∂_y[K⁺] = a K⁻ x`, `[K⁺]∂_x = a y K⁻`, `a = (−1)^{m/2}`, `K⁻(x, y) = K⁺(x, −y)ᶜ` (`= K⁺(x, −y)`,
the kernel being real), for `i = 0, …, m − 2`. -/
theorem cfClassKernelEven_system (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (x y : E) :
    kernelDiracLeft (cfClassKernelEven m i) (x, y) =
        ((-1) ^ (m / 2) : ℂ) • cliffordCoordMul (cfClassKernelMinus (cfClassKernelEven m i) (x, y))
          (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelEven m i) (x, y) =
        ((-1) ^ (m / 2) : ℂ) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelMinus (cfClassKernelEven m i) (x, y)) := by
  have hp : ((-1 : ℂ) ^ (m / 2 + i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  refine cfClassKernelOf_system rfl (cast_div_two_lt_of_le hm hi) ?_ ?_ x y
  · simp only [Complex.conj_ofReal]; push_cast; ring
  · simp only [Complex.conj_ofReal]; push_cast
    linear_combination (-(√(π / 2) : ℂ)) * hp

variable (m) in
/-- **[DBDS11, (5.1)]**: the kernel `K^i_{+,m}` of (5.3), any `e_i ∈ ℂ`, satisfies the
Clifford–Fourier system `∂_y[K⁺] = I a K⁻ x`, `[K⁺]∂_x = I a y K⁻`, `a = (−1)^{(m+1)/2}`,
`K⁻(x, y) = K⁺(x, −y)ᶜ`, for `i = 0, …, m − 2`. -/
theorem cfClassKernelOdd_system (hm : 2 ≤ m) {i : ℕ} (hi : i ≤ m - 2) (e : ℂ) (x y : E) :
    kernelDiracLeft (cfClassKernelOdd m i e) (x, y) =
        (Complex.I * (-1) ^ ((m + 1) / 2)) •
          cliffordCoordMul (cfClassKernelMinus (cfClassKernelOdd m i e) (x, y))
            (cliffordC m (euclideanVec x)) ∧
      kernelDiracRight (cfClassKernelOdd m i e) (x, y) =
        (Complex.I * (-1) ^ ((m + 1) / 2)) • cliffordCoordMul (cliffordC m (euclideanVec y))
          (cfClassKernelMinus (cfClassKernelOdd m i e) (x, y)) := by
  have hp : ((-1 : ℂ) ^ ((m + 1) / 2 + i)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  refine cfClassKernelOf_system rfl (cast_div_two_lt_of_le hm hi) ?_ ?_ x y
  · push_cast; ring
  · simp only [map_mul, Complex.conj_I, Complex.conj_conj, Complex.conj_ofReal]
    push_cast
    linear_combination (-e) * hp + (e * ((-1 : ℂ) ^ ((m + 1) / 2 + i)) ^ 2) * Complex.I_sq

end CliffordAnalysis
