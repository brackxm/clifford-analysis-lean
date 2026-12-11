/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.SphericalDerivations
public import CliffordAnalysis.Distribution.ComplexCliffordDistribution

/-!
# The Dirac operator in spherical coordinates

[Bra24c, §8, pp. 5262–5267]: the Clifford-valued spherical operators off the origin.  For a
spherical frame `F` (`ClassicalAnalysis/Calculus/SphericalDerivations.lean`) and a point, an
`ℝ`-algebra map `ev` to `ℝ` (the value at a point off the origin, for the smooth functions), with
`ω = ∑ ωⱼeⱼ`, `∂ = ∑ eⱼ∂ⱼ`, `∂_ω = ∑ eⱼ∂_{ωⱼ}`, `Γ = −∑_{j<k} eⱼeₖL_{jk}` at that point:

* `∂ = ω∂_r + r⁻¹∂_ω` (`diracVec_eq`), `Γ = −ω∂_ω` (`gammaVec_eq`), `∂_ω = ωΓ` with
  `Γω = −ωΓ`, so `∂_ω = ω·Γ` (`sphDiracVec_eq_omegaVec_mul_gammaVec`,
  `gammaVec_mul_omegaVec`), `∂_ω = ∑ⱼ∑ₖ ωⱼeₖL_{jk}`;
* `∂_{ωⱼ}[ω] = ∂_ω[ωⱼ] = eⱼ − ωⱼω`, `∂_ω[ω] = 1 − m`;
* `x∂_rad = −E`, `x∂_ang = −Γ`;
* the four products `∂_rad∂_rad = −∂_r²`, `∂_rad∂_ang = −r⁻²ω∂_ω + r⁻¹ω∂_ω∂_r`,
  `∂_ang∂_rad = −(m − 1)r⁻¹∂_r − r⁻¹∂_rω∂_ω`, `∂_ang∂_ang = r⁻²∂_ω²`, their sum `−Δ`;
  `∂_ω² = ∂_ω·∂_ω + ∂_ω∧∂_ω`, `ω∧∂_ω = ∂_ω∧∂_ω = −Γ`, `Δ* = −∂_ω·∂_ω = ω∂_ω − ∂_ω²`.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

variable {A : Type*} [CommRing A] [Algebra ℝ A] {m : ℕ} (F : SphericalFrame A m)
  (ev : A →ₐ[ℝ] ℝ)

/-- The Clifford vector `∑ⱼ ev(aⱼ) eⱼ`. -/
def frameVec (a : Fin m → A) : ComplexClifford m := ∑ j, ((ev (a j) : ℝ) : ℂ) • cliffordE j

/-- The Clifford bivector `∑_{j<k} ev(b_{jk}) eⱼeₖ`. -/
def frameBivec (b : Fin m → Fin m → A) : ComplexClifford m :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
    ((ev (b p.1 p.2) : ℝ) : ℂ) • (cliffordE p.1 * cliffordE p.2)

/-- `∑ⱼ∑ₖ eⱼeₖ cⱼₖ = −∑ⱼ cⱼⱼ + ∑_{j<k} eⱼeₖ(cⱼₖ − cₖⱼ)`, with real coefficients. -/
theorem sum_smul_cliffordE_mul (c : Fin m → Fin m → A) :
    ∑ j, ∑ k, ((ev (c j k) : ℝ) : ℂ) • (cliffordE j * cliffordE k) =
      -(((ev (∑ j, c j j) : ℝ) : ℂ) • (1 : ComplexClifford m)) +
        frameBivec ev fun j k => c j k - c k j := by
  have h := sum_cliffordE_mul_eq (m := m) fun j k => ((ev (c j k) : ℝ) : ℂ) • 1
  simp only [mul_smul_comm, mul_one] at h
  rw [h, frameBivec, map_sum, Complex.ofReal_sum, Finset.sum_smul]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← sub_smul, mul_smul_comm, mul_one, map_sub, Complex.ofReal_sub]

/-- **The product of two vectors**: `ab = −a·b + a∧b`. -/
theorem frameVec_mul_frameVec (a b : Fin m → A) :
    frameVec ev a * frameVec ev b = -(((ev (∑ j, a j * b j) : ℝ) : ℂ) • (1 : ComplexClifford m)) +
      frameBivec ev fun j k => a j * b k - a k * b j := by
  have : frameVec ev a * frameVec ev b =
      ∑ j, ∑ k, ((ev (a j * b k) : ℝ) : ℂ) • (cliffordE j * cliffordE k) := by
    rw [frameVec, frameVec, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_mul_smul_comm, map_mul, Complex.ofReal_mul]
  rw [this, sum_smul_cliffordE_mul]

/-- `ω = ∑ⱼ ωⱼeⱼ`. -/
def omegaVec : ComplexClifford m := frameVec ev F.om

/-- `∂a = ∑ⱼ eⱼ∂ⱼa`. -/
def diracVec (a : A) : ComplexClifford m := frameVec ev fun j => F.d j a

/-- `∂_ωa = ∑ⱼ eⱼ∂_{ωⱼ}a`. -/
def sphDiracVec (a : A) : ComplexClifford m := frameVec ev fun j => F.ang j a

/-- `Γa = −∑_{j<k} eⱼeₖL_{jk}a`. -/
def gammaVec (a : A) : ComplexClifford m := -frameBivec ev fun j k => F.angMom j k a

/-- **[Bra24c, §8, p. 5262]: `∂ = ω∂_r + r⁻¹∂_ω`**. -/
theorem diracVec_eq (a : A) :
    diracVec F ev a = ((ev (F.radial a) : ℝ) : ℂ) • omegaVec F ev +
      ((ev F.rinv : ℝ) : ℂ) • sphDiracVec F ev a := by
  simp only [diracVec, omegaVec, sphDiracVec, frameVec, Finset.smul_sum, smul_smul,
    ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.d_eq_om_mul_radial_add, map_add, map_mul, map_mul]
  push_cast; ring_nf

/-- `ω∂_ω = ω∧∂_ω`: the scalar part `ω·∂_ω` vanishes. -/
theorem omegaVec_mul_sphDiracVec (a : A) :
    omegaVec F ev * sphDiracVec F ev a =
      frameBivec ev fun j k => F.om j * F.ang k a - F.om k * F.ang j a := by
  rw [omegaVec, sphDiracVec, frameVec_mul_frameVec, F.sum_om_mul_ang, map_zero, Complex.ofReal_zero,
    zero_smul, neg_zero, zero_add]

/-- **[Bra24c, §8, p. 5264]: `Γ = −ω∂_ω = −ω∧∂_ω`**, `ω∧∂_ω = ∑_{j<k} eⱼeₖ(ωⱼ∂_{ωₖ} − ωₖ∂_{ωⱼ})`. -/
theorem gammaVec_eq (a : A) : gammaVec F ev a = -(omegaVec F ev * sphDiracVec F ev a) := by
  rw [omegaVec_mul_sphDiracVec, gammaVec]
  simp only [F.om_mul_ang_sub]

/-- `ω² = −1`. -/
theorem omegaVec_mul_omegaVec : omegaVec F ev * omegaVec F ev = -1 := by
  rw [omegaVec, frameVec_mul_frameVec, F.sum_om_mul_om, map_one, Complex.ofReal_one, one_smul]
  have : frameBivec ev (fun j k => F.om j * F.om k - F.om k * F.om j) = 0 := by
    simp only [frameBivec, mul_comm (F.om _) (F.om _), sub_self, map_zero, Complex.ofReal_zero,
      zero_smul, Finset.sum_const_zero]
  rw [this, add_zero]

/-- **[Bra24c, §8, p. 5265]: `∂_ω = ωΓ`**. -/
theorem sphDiracVec_eq_omegaVec_mul_gammaVec (a : A) :
    sphDiracVec F ev a = omegaVec F ev * gammaVec F ev a := by
  rw [gammaVec_eq, mul_neg, ← mul_assoc, omegaVec_mul_omegaVec, neg_one_mul, neg_neg]

/-- `∂_ωω = −ω∂_ω`, `∂_ω` being orthogonal to `ω`. -/
theorem sphDiracVec_mul_omegaVec (a : A) :
    sphDiracVec F ev a * omegaVec F ev = -(omegaVec F ev * sphDiracVec F ev a) := by
  have h := frameVec_mul_frameVec ev (fun j => F.ang j a) F.om
  have h' := frameVec_mul_frameVec ev F.om (fun j => F.ang j a)
  have hs : ∑ j, F.ang j a * F.om j = 0 := by
    rw [← F.sum_om_mul_ang a]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [hs, map_zero, Complex.ofReal_zero, zero_smul, neg_zero, zero_add] at h
  rw [F.sum_om_mul_ang, map_zero, Complex.ofReal_zero, zero_smul, neg_zero, zero_add] at h'
  rw [sphDiracVec, omegaVec, h, h', frameBivec, frameBivec, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← neg_smul, ← Complex.ofReal_neg, ← map_neg]
  congr 3; ring

/-- **[Bra24c, §8, p. 5265]: `Γω = −ωΓ`**, so `∂_ω = ωΓ = ½(ωΓ − Γω) = ω·Γ`. -/
theorem gammaVec_mul_omegaVec (a : A) :
    gammaVec F ev a * omegaVec F ev = -(omegaVec F ev * gammaVec F ev a) := by
  rw [← sphDiracVec_eq_omegaVec_mul_gammaVec, gammaVec_eq, neg_mul, mul_assoc,
    sphDiracVec_mul_omegaVec, mul_neg, ← mul_assoc, omegaVec_mul_omegaVec, neg_one_mul, neg_neg]

/-- **[Bra24c, §8, p. 5265]: `∂_ω = ∑ⱼ∑ₖ ωⱼeₖL_{jk}`**. -/
theorem sphDiracVec_eq_sum (a : A) :
    sphDiracVec F ev a =
      ∑ j, ∑ k, ((ev (F.om j * F.angMom j k a) : ℝ) : ℂ) • cliffordE k := by
  rw [Finset.sum_comm, sphDiracVec, frameVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [F.ang_eq_sum_om_mul_angMom, map_sum, Complex.ofReal_sum, Finset.sum_smul]

/-- **[Bra24c, §8, p. 5264]: `∂_{ωⱼ}[ω] = eⱼ − ωⱼω`**. -/
theorem frameVec_ang_om (j : Fin m) :
    frameVec ev (fun k => F.ang j (F.om k)) = cliffordE j - ((ev (F.om j) : ℝ) : ℂ) • omegaVec F ev := by
  simp only [frameVec, omegaVec, F.ang_om, map_sub, map_mul, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  congr 1
  simp [apply_ite]

/-- **[Bra24c, §8, p. 5264]: `∂_ω[ωⱼ] = eⱼ − ωⱼω`**. -/
theorem frameVec_ang_om_right (j : Fin m) :
    frameVec ev (fun i => F.ang i (F.om j)) = cliffordE j - ((ev (F.om j) : ℝ) : ℂ) • omegaVec F ev := by
  simp only [frameVec, omegaVec, F.ang_om, map_sub, map_mul, Complex.ofReal_sub, sub_smul,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  congr 1
  · simp [apply_ite, eq_comm]
  · exact Finset.sum_congr rfl fun i _ => by ring_nf

/-- **[Bra24c, §8, p. 5264]: `∂_ω[ω] = 1 − m`**: `∑ⱼ eⱼ∂_{ωⱼ}[ω] = ∑ⱼ eⱼ(eⱼ − ωⱼω)`. -/
theorem sum_cliffordE_mul_frameVec_ang_om :
    ∑ j, cliffordE j * frameVec ev (fun k => F.ang j (F.om k)) = (1 - (m : ℂ)) • 1 := by
  simp only [frameVec_ang_om, mul_sub, mul_smul_comm, Finset.sum_sub_distrib, cliffordE_mul_self]
  have : ∑ j, ((ev (F.om j) : ℝ) : ℂ) • (cliffordE j * omegaVec F ev) =
      omegaVec F ev * omegaVec F ev := by
    rw [omegaVec, frameVec, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc]
  rw [this, omegaVec_mul_omegaVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [sub_smul, one_smul, Nat.cast_smul_eq_nsmul, nsmul_one, nsmul_eq_mul]
  noncomm_ring

/-- `∑ⱼ∑ₖ ev(aⱼbₖ)eⱼeₖ = ab` for vectors `a`, `b`. -/
theorem sum_sum_smul_eq_frameVec_mul_frameVec (a b : Fin m → A) :
    ∑ j, ∑ k, ((ev (a j * b k) : ℝ) : ℂ) • (cliffordE j * cliffordE k) =
      frameVec ev a * frameVec ev b := by
  rw [frameVec, frameVec, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_smul_comm, map_mul, Complex.ofReal_mul]

theorem frameVec_smul (c : A) (a : Fin m → A) :
    frameVec ev (fun j => c * a j) = ((ev c : ℝ) : ℂ) • frameVec ev a := by
  simp only [frameVec, map_mul, Complex.ofReal_mul, Finset.smul_sum, smul_smul]

theorem frameVec_sub (a b : Fin m → A) :
    frameVec ev (fun j => a j - b j) = frameVec ev a - frameVec ev b := by
  simp only [frameVec, map_sub, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]

/-- `x = rω`. -/
theorem frameVec_X : frameVec ev F.X = ((ev F.r : ℝ) : ℂ) • omegaVec F ev := by
  rw [omegaVec, ← frameVec_smul]
  congr 1; funext j
  rw [SphericalFrame.om]
  linear_combination (-(F.X j)) * F.r_mul_rinv

/-- **[Bra24c, §8, p. 5266]: `x∂_rad = −E`**, `∂_rad = ω∂_r = −x⁻¹E`. -/
theorem frameVec_X_mul_rad (a : A) :
    frameVec ev F.X * (((ev (F.radial a) : ℝ) : ℂ) • omegaVec F ev) =
      -(((ev (F.euler a) : ℝ) : ℂ) • (1 : ComplexClifford m)) := by
  rw [frameVec_X, smul_mul_smul_comm, omegaVec_mul_omegaVec, F.euler_eq_r_mul_radial, map_mul,
    Complex.ofReal_mul, smul_neg]

/-- **[Bra24c, §8, p. 5266]: `x∂_ang = −Γ`**, `∂_ang = r⁻¹∂_ω = −x⁻¹Γ`. -/
theorem frameVec_X_mul_ang (a : A) :
    frameVec ev F.X * (((ev F.rinv : ℝ) : ℂ) • sphDiracVec F ev a) = -gammaVec F ev a := by
  rw [frameVec_X, smul_mul_smul_comm, ← Complex.ofReal_mul, ← map_mul, F.r_mul_rinv, map_one,
    Complex.ofReal_one, one_smul, gammaVec_eq, neg_neg]

/-- The operator `∂_rad = ω∂_r` on a Clifford vector `∑ₗ gₗeₗ`: `∑ⱼ∑ₗ ωⱼ∂_r(gₗ)eⱼeₗ`. -/
def radOp (g : Fin m → A) : ComplexClifford m :=
  ∑ j, ∑ l, ((ev (F.om j * F.radial (g l)) : ℝ) : ℂ) • (cliffordE j * cliffordE l)

/-- The operator `∂_ang = r⁻¹∂_ω` on a Clifford vector `∑ₗ gₗeₗ`: `∑ⱼ∑ₗ r⁻¹∂_{ωⱼ}(gₗ)eⱼeₗ`. -/
def angOp (g : Fin m → A) : ComplexClifford m :=
  ∑ j, ∑ l, ((ev (F.rinv * F.ang j (g l)) : ℝ) : ℂ) • (cliffordE j * cliffordE l)

/-- `∂_ω²a = ∑ⱼ∑ₗ ∂_{ωⱼ}∂_{ωₗ}a eⱼeₗ`. -/
def sphDiracSq (a : A) : ComplexClifford m :=
  ∑ j, ∑ l, ((ev (F.ang j (F.ang l a)) : ℝ) : ℂ) • (cliffordE j * cliffordE l)

/-- **[Bra24c, §8, p. 5267]: `∂_rad∂_rad = −∂_r²`**. -/
theorem radOp_rad (a : A) :
    radOp F ev (fun l => F.om l * F.radial a) =
      -(((ev (F.radial (F.radial a)) : ℝ) : ℂ) • (1 : ComplexClifford m)) := by
  have : ∀ j l, F.om j * F.radial (F.om l * F.radial a) =
      F.om j * (F.om l * F.radial (F.radial a)) := fun j l => by
    rw [F.radial_mul, F.radial_om]; ring
  simp only [radOp, this, sum_sum_smul_eq_frameVec_mul_frameVec]
  rw [show (fun l => F.om l * F.radial (F.radial a)) =
    fun l => F.radial (F.radial a) * F.om l from funext fun l => mul_comm _ _, frameVec_smul,
    mul_smul_comm, ← omegaVec, omegaVec_mul_omegaVec, smul_neg]

/-- **[Bra24c, §8, p. 5267]: `∂_rad∂_ang = −r⁻²ω∂_ω + r⁻¹ω∂_ω∂_r`**. -/
theorem radOp_ang (a : A) :
    radOp F ev (fun l => F.rinv * F.ang l a) =
      -(((ev (F.rinv * F.rinv) : ℝ) : ℂ) • (omegaVec F ev * sphDiracVec F ev a)) +
        ((ev F.rinv : ℝ) : ℂ) • (omegaVec F ev * sphDiracVec F ev (F.radial a)) := by
  have hr : F.radial F.rinv = -(F.rinv * F.rinv) := by
    rw [SphericalFrame.radial, F.euler_rinv]; ring
  have : ∀ j l, F.om j * F.radial (F.rinv * F.ang l a) =
      F.om j * (F.rinv * F.ang l (F.radial a) - F.rinv * F.rinv * F.ang l a) := fun j l => by
    rw [F.radial_mul, hr, F.radial_ang]; ring
  simp only [radOp, this, sum_sum_smul_eq_frameVec_mul_frameVec]
  rw [frameVec_sub, frameVec_smul, frameVec_smul, mul_sub, mul_smul_comm, mul_smul_comm, ← omegaVec,
    ← sphDiracVec, ← sphDiracVec]
  abel

/-- **[Bra24c, §8, p. 5267]: `∂_ang∂_rad = −(m − 1)r⁻¹∂_r − r⁻¹∂_rω∂_ω`**. -/
theorem angOp_rad (a : A) :
    angOp F ev (fun l => F.om l * F.radial a) =
      -((((m : ℝ) - 1) * ev (F.rinv * F.radial a) : ℝ) : ℂ) • (1 : ComplexClifford m) -
        ((ev F.rinv : ℝ) : ℂ) • (omegaVec F ev * sphDiracVec F ev (F.radial a)) := by
  have hc : ∀ j l, F.rinv * F.ang j (F.om l * F.radial a) =
      (F.rinv * F.ang j (F.radial a)) * F.om l +
        (F.rinv * F.radial a) * (if j = l then 1 else 0) -
          (F.rinv * F.radial a * F.om j) * F.om l := fun j l => by
    rw [F.ang_mul, F.ang_om]; ring
  have h2 : ∑ j, ∑ l, ((ev ((F.rinv * F.radial a) * (if j = l then 1 else 0)) : ℝ) : ℂ) •
      (cliffordE j * cliffordE l) =
        -(((m : ℝ) * ev (F.rinv * F.radial a) : ℝ) : ℂ) • (1 : ComplexClifford m) := by
    simp only [mul_ite, mul_one, mul_zero, apply_ite ev, map_zero, apply_ite Complex.ofReal,
      Complex.ofReal_zero, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      cliffordE_mul_self, smul_neg, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Complex.ofReal_mul, Complex.ofReal_natCast, neg_smul, mul_smul,
      Nat.cast_smul_eq_nsmul]
  simp only [angOp, hc, map_add, map_sub, Complex.ofReal_add, Complex.ofReal_sub, add_smul,
    sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_sum_smul_eq_frameVec_mul_frameVec]
  rw [h2, frameVec_smul, frameVec_smul, smul_mul_assoc, smul_mul_assoc, ← omegaVec, ← sphDiracVec,
    sphDiracVec_mul_omegaVec, omegaVec_mul_omegaVec]
  simp only [map_mul, Complex.ofReal_mul]
  module

/-- **[Bra24c, §8, p. 5267]: `∂_ang∂_ang = r⁻²∂_ω²`**. -/
theorem angOp_ang (a : A) :
    angOp F ev (fun l => F.rinv * F.ang l a) =
      ((ev (F.rinv * F.rinv) : ℝ) : ℂ) • sphDiracSq F ev a := by
  have : ∀ j l, F.rinv * F.ang j (F.rinv * F.ang l a) =
      F.rinv * F.rinv * F.ang j (F.ang l a) := fun j l => by
    rw [F.ang_mul, F.ang_rinv]; ring
  simp only [angOp, sphDiracSq, this, Finset.smul_sum, smul_smul, map_mul, Complex.ofReal_mul]

/-- **`∂_ω² = ∂_ω·∂_ω + ∂_ω∧∂_ω`** with `∂_ω·∂_ω = −Δ*` and
`∂_ω∧∂_ω = ∑_{j<k} eⱼeₖ[∂_{ωⱼ}, ∂_{ωₖ}]`. -/
theorem sphDiracSq_eq (a : A) :
    sphDiracSq F ev a = -(((ev (F.lapBeltrami a) : ℝ) : ℂ) • (1 : ComplexClifford m)) +
      frameBivec ev fun j k => F.ang j (F.ang k a) - F.ang k (F.ang j a) := by
  rw [sphDiracSq, sum_smul_cliffordE_mul]; rfl

/-- **[Bra24c, §8, p. 5267]: `∂_ω∧∂_ω = −Γ`**. -/
theorem frameBivec_ang_ang_sub (a : A) :
    frameBivec ev (fun j k => F.ang j (F.ang k a) - F.ang k (F.ang j a)) = -gammaVec F ev a := by
  simp only [F.ang_ang_sub, F.om_mul_ang_sub, gammaVec, neg_neg]

/-- **[Bra24c, §8, p. 5267]: `ω∧∂_ω = −Γ`**. -/
theorem frameBivec_om_ang_sub (a : A) :
    frameBivec ev (fun j k => F.om j * F.ang k a - F.om k * F.ang j a) = -gammaVec F ev a := by
  simp only [F.om_mul_ang_sub, gammaVec, neg_neg]

/-- **[Bra24c, §8, p. 5267]: `Δ* = ω∂_ω − ∂_ω²`**. -/
theorem lapBeltrami_eq_omega_sub_sq (a : A) :
    ((ev (F.lapBeltrami a) : ℝ) : ℂ) • (1 : ComplexClifford m) =
      omegaVec F ev * sphDiracVec F ev a - sphDiracSq F ev a := by
  rw [sphDiracSq_eq, omegaVec_mul_sphDiracVec, frameBivec_ang_ang_sub, frameBivec_om_ang_sub]
  abel

/-- **[Bra24c, §8, p. 5267]: `Δ* = ω∧∂_ω − ∂_ω·∂_ω − ∂_ω∧∂_ω`**, with `∂_ω·∂_ω = −Δ*`. -/
theorem lapBeltrami_eq_wedge_sub_dot_sub_wedge (a : A) :
    ((ev (F.lapBeltrami a) : ℝ) : ℂ) • (1 : ComplexClifford m) =
      frameBivec ev (fun j k => F.om j * F.ang k a - F.om k * F.ang j a) -
        -(((ev (F.lapBeltrami a) : ℝ) : ℂ) • (1 : ComplexClifford m)) -
          frameBivec ev (fun j k => F.ang j (F.ang k a) - F.ang k (F.ang j a)) := by
  rw [frameBivec_om_ang_sub, frameBivec_ang_ang_sub]; abel

/-- **[Bra24c, §8, p. 5267]: `−∂² = Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*`**: the four products sum
to `−Δ`. -/
theorem four_products_sum (a : A) :
    radOp F ev (fun l => F.om l * F.radial a) + radOp F ev (fun l => F.rinv * F.ang l a) +
        angOp F ev (fun l => F.om l * F.radial a) + angOp F ev (fun l => F.rinv * F.ang l a) =
      -(((ev (F.laplacian a) : ℝ) : ℂ) • (1 : ComplexClifford m)) := by
  rw [radOp_rad, radOp_ang, angOp_rad, angOp_ang]
  have hΔ := lapBeltrami_eq_omega_sub_sq F ev a
  have hL := congrArg ev (F.laplacian_eq a)
  rw [eq_sub_iff_add_eq] at hΔ
  rw [← hΔ, F.laplacian_eq]
  simp only [map_add, map_mul, map_sub, map_natCast, map_one, Complex.ofReal_add,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
  module

/-! ## Dimensions 2 and 3: the formulas in polar and spherical coordinates -/

/-- The pairs `j < k` of `Fin 2`. -/
theorem filter_lt_fin_two :
    (Finset.univ.filter fun p : Fin 2 × Fin 2 => p.1 < p.2) = {((0 : Fin 2), (1 : Fin 2))} := by
  decide

/-- The pairs `j < k` of `Fin 3`. -/
theorem filter_lt_fin_three :
    (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2) =
      {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2)} := by
  decide

/-- **[Bra24c, §8, p. 5263], `m = 2`**:
`∂ = e₁(cos θ ∂_r − r⁻¹sin θ ∂_θ) + e₂(sin θ ∂_r + r⁻¹cos θ ∂_θ)`. -/
theorem dirac_polarTwo (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∑ j, ((pdAt f (polarTwo r θ) j : ℝ) : ℂ) • cliffordE (m := 2) j =
      ((Real.cos θ * radialDerivTwo f r θ - Real.sin θ * (r⁻¹ * thetaDerivTwo f r θ) : ℝ) : ℂ) •
          cliffordE 0 +
        ((Real.sin θ * radialDerivTwo f r θ + Real.cos θ * (r⁻¹ * thetaDerivTwo f r θ) : ℝ) :
          ℂ) • cliffordE 1 := by
  rw [Fin.sum_univ_two]
  have hΘ : r⁻¹ * thetaDerivTwo f r θ =
      -Real.sin θ * pdAt f (polarTwo r θ) 0 + Real.cos θ * pdAt f (polarTwo r θ) 1 := by
    rw [thetaDerivTwo]; field_simp
  have h0 : Real.cos θ * radialDerivTwo f r θ - Real.sin θ * (r⁻¹ * thetaDerivTwo f r θ) =
      pdAt f (polarTwo r θ) 0 := by
    rw [hΘ, radialDerivTwo]
    linear_combination pdAt f (polarTwo r θ) 0 * Real.cos_sq_add_sin_sq θ
  have h1 : Real.sin θ * radialDerivTwo f r θ + Real.cos θ * (r⁻¹ * thetaDerivTwo f r θ) =
      pdAt f (polarTwo r θ) 1 := by
    rw [hΘ, radialDerivTwo]
    linear_combination pdAt f (polarTwo r θ) 1 * Real.cos_sq_add_sin_sq θ
  rw [h0, h1]

/-- **[Bra24c, §8, p. 5263], `m = 2`: `∂_ω = e_θ∂_θ`**, `e_θ = −e₁sin θ + e₂cos θ`. -/
theorem sphDirac_polarTwo (f : (Fin 2 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    ∑ j, ((angAt f (polarTwo r θ) j : ℝ) : ℂ) • cliffordE (m := 2) j =
      ((thetaDerivTwo f r θ : ℝ) : ℂ) • (((-Real.sin θ : ℝ) : ℂ) • cliffordE 0 +
        ((Real.cos θ : ℝ) : ℂ) • cliffordE 1) := by
  obtain ⟨h0, h1⟩ := angAt_polarTwo f hr θ
  rw [Fin.sum_univ_two, h0, h1, ← thetaDerivTwo, smul_add, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (thetaDerivTwo f r θ),
    mul_comm (thetaDerivTwo f r θ)]

/-- **[Bra24c, §8, p. 5264], `m = 2`: `Γ = −e₁e₂∂_θ`**. -/
theorem gamma_polarTwo (f : (Fin 2 → ℝ) → ℝ) (r θ : ℝ) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 < p.2),
        ((angMomAt f (polarTwo r θ) p.1 p.2 : ℝ) : ℂ) • (cliffordE p.1 * cliffordE p.2) =
      -(((thetaDerivTwo f r θ : ℝ) : ℂ) • (cliffordE (m := 2) 0 * cliffordE 1)) := by
  rw [filter_lt_fin_two, Finset.sum_singleton, angMomAt_polarTwo, thetaDerivTwo]

/-- **[Bra24c, §8, p. 5264], `m = 3`**:
`∂ = [e₁ e₂ e₃] A₃⁻¹ [∂_r, r⁻¹∂_θ, (r sin θ)⁻¹∂_φ]ᵀ`, `A₃⁻¹ = A₃ᵀ`. -/
theorem dirac_sphThree (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    ∑ j, ((pdAt f (sphThree r θ φ) j : ℝ) : ℂ) • cliffordE (m := 3) j =
      ((Real.sin θ * Real.cos φ * radialDerivThree f r θ φ +
          Real.cos θ * Real.cos φ * (r⁻¹ * thetaDerivThree f r θ φ) -
            Real.sin φ * ((r * Real.sin θ)⁻¹ * phiDerivThree f r θ φ) : ℝ) : ℂ) • cliffordE 0 +
        ((Real.sin θ * Real.sin φ * radialDerivThree f r θ φ +
          Real.cos θ * Real.sin φ * (r⁻¹ * thetaDerivThree f r θ φ) +
            Real.cos φ * ((r * Real.sin θ)⁻¹ * phiDerivThree f r θ φ) : ℝ) : ℂ) • cliffordE 1 +
        ((Real.cos θ * radialDerivThree f r θ φ -
          Real.sin θ * (r⁻¹ * thetaDerivThree f r θ φ) : ℝ) : ℂ) • cliffordE 2 := by
  rw [Fin.sum_univ_three]
  have hr' := hr.ne'
  have hΘ : r⁻¹ * thetaDerivThree f r θ φ =
      Real.cos θ * Real.cos φ * pdAt f (sphThree r θ φ) 0 +
        Real.cos θ * Real.sin φ * pdAt f (sphThree r θ φ) 1 -
          Real.sin θ * pdAt f (sphThree r θ φ) 2 := by
    rw [thetaDerivThree]; field_simp
  have hΦ : (r * Real.sin θ)⁻¹ * phiDerivThree f r θ φ =
      -Real.sin φ * pdAt f (sphThree r θ φ) 0 + Real.cos φ * pdAt f (sphThree r θ φ) 1 := by
    rw [phiDerivThree]; field_simp
  rw [hΘ, hΦ, radialDerivThree]
  set P0 := pdAt f (sphThree r θ φ) 0
  set P1 := pdAt f (sphThree r θ φ) 1
  set P2 := pdAt f (sphThree r θ φ) 2
  have hθ := Real.sin_sq_add_cos_sq θ
  have hφ := Real.cos_sq_add_sin_sq φ
  have c0 : Real.sin θ * Real.cos φ * (Real.sin θ * Real.cos φ * P0 +
      Real.sin θ * Real.sin φ * P1 + Real.cos θ * P2) + Real.cos θ * Real.cos φ *
        (Real.cos θ * Real.cos φ * P0 + Real.cos θ * Real.sin φ * P1 - Real.sin θ * P2) -
          Real.sin φ * (-Real.sin φ * P0 + Real.cos φ * P1) = P0 := by
    linear_combination (P0 * Real.cos φ ^ 2 + P1 * Real.cos φ * Real.sin φ) * hθ + P0 * hφ
  have c1 : Real.sin θ * Real.sin φ * (Real.sin θ * Real.cos φ * P0 +
      Real.sin θ * Real.sin φ * P1 + Real.cos θ * P2) + Real.cos θ * Real.sin φ *
        (Real.cos θ * Real.cos φ * P0 + Real.cos θ * Real.sin φ * P1 - Real.sin θ * P2) +
          Real.cos φ * (-Real.sin φ * P0 + Real.cos φ * P1) = P1 := by
    linear_combination (P1 * Real.sin φ ^ 2 + P0 * Real.cos φ * Real.sin φ) * hθ + P1 * hφ
  have c2 : Real.cos θ * (Real.sin θ * Real.cos φ * P0 + Real.sin θ * Real.sin φ * P1 +
      Real.cos θ * P2) - Real.sin θ * (Real.cos θ * Real.cos φ * P0 +
        Real.cos θ * Real.sin φ * P1 - Real.sin θ * P2) = P2 := by
    linear_combination P2 * hθ
  rw [c0, c1, c2]

/-- **[Bra24c, §8, p. 5264], `m = 3`: `∂_ω = e_θ∂_θ + e_φ(1/sin θ)∂_φ`**,
`e_θ = e₁cos θ cos φ + e₂cos θ sin φ − e₃sin θ`, `e_φ = −e₁sin φ + e₂cos φ`. -/
theorem sphDirac_sphThree (f : (Fin 3 → ℝ) → ℝ) {r : ℝ} (hr : 0 < r) (θ φ : ℝ)
    (hs : Real.sin θ ≠ 0) :
    ∑ j, ((angAt f (sphThree r θ φ) j : ℝ) : ℂ) • cliffordE (m := 3) j =
      ((thetaDerivThree f r θ φ : ℝ) : ℂ) •
          (((Real.cos θ * Real.cos φ : ℝ) : ℂ) • cliffordE 0 +
            ((Real.cos θ * Real.sin φ : ℝ) : ℂ) • cliffordE 1 + ((-Real.sin θ : ℝ) : ℂ) • cliffordE 2) +
        (((Real.sin θ)⁻¹ * phiDerivThree f r θ φ : ℝ) : ℂ) •
          (((-Real.sin φ : ℝ) : ℂ) • cliffordE 0 + ((Real.cos φ : ℝ) : ℂ) • cliffordE 1) := by
  obtain ⟨h0, h1, h2⟩ := angAt_sphThree f hr θ φ hs
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
  rw [show ((Real.cos θ * Real.cos φ * thetaDerivThree f r θ φ - Real.sin φ * ((Real.sin θ)⁻¹ *
      phiDerivThree f r θ φ) : ℝ) : ℂ) • cliffordE (m := 3) 0 =
      ((thetaDerivThree f r θ φ * (Real.cos θ * Real.cos φ) : ℝ) : ℂ) • cliffordE 0 +
        (((Real.sin θ)⁻¹ * phiDerivThree f r θ φ * -Real.sin φ : ℝ) : ℂ) • cliffordE 0 by
      rw [← add_smul, ← Complex.ofReal_add]; congr 2; ring,
    show ((Real.cos θ * Real.sin φ * thetaDerivThree f r θ φ + Real.cos φ * ((Real.sin θ)⁻¹ *
      phiDerivThree f r θ φ) : ℝ) : ℂ) • cliffordE (m := 3) 1 =
      ((thetaDerivThree f r θ φ * (Real.cos θ * Real.sin φ) : ℝ) : ℂ) • cliffordE 1 +
        (((Real.sin θ)⁻¹ * phiDerivThree f r θ φ * Real.cos φ : ℝ) : ℂ) • cliffordE 1 by
      rw [← add_smul, ← Complex.ofReal_add]; congr 2; ring,
    show ((-Real.sin θ * thetaDerivThree f r θ φ : ℝ) : ℂ) • cliffordE (m := 3) 2 =
      ((thetaDerivThree f r θ φ * -Real.sin θ : ℝ) : ℂ) • cliffordE 2 by
      congr 2; ring]
  abel

/-- **[Bra24c, §8, p. 5265], `m = 3`**:
`Γ = e₂e₃(sin φ ∂_θ + cot θ cos φ ∂_φ) + e₃e₁(cot θ sin φ ∂_φ − cos φ ∂_θ) + e₁e₂(−∂_φ)`. -/
theorem gamma_sphThree (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    -∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
        ((angMomAt f (sphThree r θ φ) p.1 p.2 : ℝ) : ℂ) • (cliffordE p.1 * cliffordE p.2) =
      ((Real.sin φ * thetaDerivThree f r θ φ +
          Real.cos θ / Real.sin θ * Real.cos φ * phiDerivThree f r θ φ : ℝ) : ℂ) •
          (cliffordE (m := 3) 1 * cliffordE 2) +
        ((Real.cos θ / Real.sin θ * Real.sin φ * phiDerivThree f r θ φ -
          Real.cos φ * thetaDerivThree f r θ φ : ℝ) : ℂ) • (cliffordE 2 * cliffordE 0) +
        ((-phiDerivThree f r θ φ : ℝ) : ℂ) • (cliffordE 0 * cliffordE 1) := by
  obtain ⟨h01, h02, h12⟩ := angMomAt_sphThree f r θ φ hs
  rw [filter_lt_fin_three, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [h01, h02, h12]
  rw [cliffordE_mul_comm_of_ne (show (2 : Fin 3) ≠ 0 by decide), smul_neg, Complex.ofReal_neg,
    neg_smul, Complex.ofReal_neg, neg_smul]
  abel

/-- **[Bra18, §5, p. 17], `m = 3`**: `−Γ = ∂_ω ∧ ∂_ω = e₁e₂∂_φ + e₁e₃(−cos φ∂_θ + (sin φ/tan θ)∂_φ) +
e₂e₃(−sin φ∂_θ − (cos φ/tan θ)∂_φ)`. -/
theorem neg_gamma_sphThree (f : (Fin 3 → ℝ) → ℝ) (r θ φ : ℝ) (hs : Real.sin θ ≠ 0) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin 3 × Fin 3 => p.1 < p.2),
        ((angMomAt f (sphThree r θ φ) p.1 p.2 : ℝ) : ℂ) • (cliffordE p.1 * cliffordE p.2) =
      ((phiDerivThree f r θ φ : ℝ) : ℂ) • (cliffordE (m := 3) 0 * cliffordE 1) +
        ((-Real.cos φ * thetaDerivThree f r θ φ +
          Real.sin φ / Real.tan θ * phiDerivThree f r θ φ : ℝ) : ℂ) •
            (cliffordE (m := 3) 0 * cliffordE 2) +
        ((-Real.sin φ * thetaDerivThree f r θ φ -
          Real.cos φ / Real.tan θ * phiDerivThree f r θ φ : ℝ) : ℂ) •
            (cliffordE (m := 3) 1 * cliffordE 2) := by
  have h := gamma_sphThree f r θ φ hs
  rw [cliffordE_mul_comm_of_ne (show (2 : Fin 3) ≠ 0 by decide)] at h
  rw [← neg_neg (∑ p ∈ _, _), h, Real.tan_eq_sin_div_cos]
  have e1 : Real.sin φ / (Real.sin θ / Real.cos θ) = Real.cos θ / Real.sin θ * Real.sin φ := by
    field_simp
  have e2 : Real.cos φ / (Real.sin θ / Real.cos θ) = Real.cos θ / Real.sin θ * Real.cos φ := by
    field_simp
  rw [e1, e2]
  push_cast
  module

end CliffordAnalysis
