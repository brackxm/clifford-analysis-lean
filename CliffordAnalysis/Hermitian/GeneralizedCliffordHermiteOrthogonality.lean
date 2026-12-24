/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.GeneralizedHermitianCliffordHermiteCWT
public import ClassicalAnalysis.DiracWeyl.HermitianGeneralizedCliffordHermiteRadial
public import ClassicalAnalysis.DiracWeyl.DiracWeylShift

/-!
# The orthogonality of the generalized Hermitean Clifford–Hermite polynomials

[BDeSDeSES08, §4]: for `h`-spherical monogenic polynomials `P` of degree `(k, ℓ)` and `Q` of degree `(k′, ℓ′)`
with `k + ℓ = k′ + ℓ′`, the four types `H_{s,k,ℓ}P` of [BDeSDeSS09] are mutually orthogonal under the Gaussian
pairing `⟨f, g⟩ = ∫ e^{−|ξ|²/2} f(ξ)† g(ξ) dξ` (`gaussPair`), except a type with itself in the same degree. Two
tools carry everything:

* `gaussPair_radOp_eq` — **polar coordinates**: for `f`, `g` homogeneous of degrees `d`, `e` and a real
  polynomial `c`, `⟨f, c(½|ξ|²) g⟩ = (∫₀^∞ e^{−r²/2} r^{2n−1+d+e} c(½r²) dr) ∫_{S^{2n−1}} f(ω)† g(ω) dσ`, so that
  every pairing is a radial integral of `ClassicalAnalysis/DiracWeyl/HermitianGeneralizedCliffordHermiteRadial.lean`
  times a sphere integral;
* `gaussPair_hzDagger_hz_eq`, `gaussPair_hz_hzDagger_eq` — **Gaussian integration by parts**: for `F` with
  `∂_z†F = 0` (`∂_z F = 0`), `⟨F, z†z Q⟩ = 2⟨F, (β + k′)Q⟩` (`⟨F, z z†Q⟩ = 2⟨F, (n − β + ℓ′)Q⟩`), which with the
  Gaussian moments `∫₀^∞ e^{−r²/2} r^{m+2} dr = (m + 1)∫₀^∞ e^{−r²/2} rᵐ dr` gives the sphere identities of
  Lemma 4.6 (`sphere_lemma_4_6`) for every `ℂ_{2n}`-valued `P`, `Q`, and the vanishing `⟨zP, G⟩ = 0` for `∂_z G = 0`
  behind Proposition 4.8.

The results: Proposition 4.2 (`gaussPair_ghcOdd_eq_zero`, for any `h`-spherical monogenic polynomials of degrees
`(k, ℓ)`, `(k′, ℓ′)` with `k + ℓ = k′ + ℓ′`; `integral_ghcOdd_orthogonal` of
`Hermitian/GeneralizedHermitianWaveletMoments.lean` has the same degrees `(k, ℓ)` on both sides and needs only
homogeneity), Lemma 4.3 (`gaussPair_radOp_gchpEven_eq_zero`), Corollary 4.5 (`gaussPair_kTilde_even_eq_zero`),
Lemma 4.6 (`sphere_lemma_4_6`), Proposition 4.7 (`gaussPair_ghcEven_eq_zero`), Proposition 4.8
(`gaussPair_ghcOdd_ghcEven_eq_zero`), with (5) (`ghcPoly_even_add_eq_gchpEven`), (11) (`dirac_twistedPos_fischer`),
(12) (`sphere_pos_twistedPos`), (14), (15) (`sphere_equation_14_15`), (16) (`gaussPair_ghcEven₁_polar`) and the
vanishing of `P^{(j)†}Q^{(p)}` for spinor degrees `j ≠ p` (`cliffordCoordMul_dagger_eq_zero_of_spinEuler`). The
complex structure `𝒥` of `ℂ_{2n}` acts on coefficient vectors (`coordJ`), multiplicatively and commuting with `†`, so
`𝒥[∫ f†g dσ] = ∫ 𝒥[f]†𝒥[g] dσ` (`coordJ_spherePair`); with `𝒥[XF] = X|𝒥[F]`, `𝒥[X|F] = −X𝒥[F]` (`smoothJ_pos`,
`smoothJ_twistedPos`) this gives (9) (`coordJ_spherePair_pos_twistedPos`), (10) (`spherePair_hzDagger_hz_eq`) and
(13) (`coordJ_sphere_pos_twistedPos`) for `P`, `Q` with `𝒥[P] = iʲP`, `𝒥[Q] = iʲQ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.DiracWeylSystem Polynomial Set

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝒮" => smoothDiracWeylC (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))
local notation "V" => CliffordCoordVec (n + n)

/-- **The sphere pairing** `∫_{S^{m−1}} f(ω)† g(ω) dσ(ω)`. -/
def spherePair {m : ℕ} (f g : cliffordSmoothFun m) : CliffordCoordVec m :=
  ∫ ω, cliffordCoordMul (cliffordDagger m (f ω)) (g ω) ∂sphereMeasure m

/-! ## Polynomials -/

private theorem IsPoly.hz {f : cliffordSmoothFun (n + n)} (hf : IsPoly f) : IsPoly ((𝒮).hz f) :=
  gaussAdj_hz.1 f hf

private theorem IsPoly.hzDagger {f : cliffordSmoothFun (n + n)} (hf : IsPoly f) : IsPoly ((𝒮).hzDagger f) :=
  gaussAdj_hzDagger.1 f hf

private theorem IsPoly.spinEuler {f : cliffordSmoothFun (n + n)} (hf : IsPoly f) : IsPoly ((𝒮).spinEuler f) :=
  gaussAdj_spinEuler.1 f hf

private theorem IsPoly.sub {f g : cliffordSmoothFun (n + n)} (hf : IsPoly f) (hg : IsPoly g) : IsPoly (f - g) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g]; exact hf.add (hg.smul _)

private theorem IsPoly.natCast {f : cliffordSmoothFun (n + n)} (hf : IsPoly f) (k : ℕ) :
    IsPoly ((k : Module.End ℂ (cliffordSmoothFun (n + n))) f) := by
  rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ]; exact hf.smul _

/-- `T'` adjoint to `T` and `T` adjoint to itself for the natural numbers. -/
private theorem gaussAdj_natCast (k : ℕ) :
    GaussAdj (k : Module.End ℂ (cliffordSmoothFun (n + n))) (k : Module.End ℂ (cliffordSmoothFun (n + n))) := by
  have h : (k : Module.End ℂ (cliffordSmoothFun (n + n))) = (k : ℂ) • 1 := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]
  rw [h]
  exact (GaussAdj.one.smul (k : ℂ)).congr_right (by rw [map_natCast])

/-- `|z|²/2` is self-adjoint. -/
private theorem gaussAdj_halfNormSq : GaussAdj (𝒮).halfNormSq (𝒮).halfNormSq :=
  (gaussAdj_hNormSq.smul (1 / 2 : ℂ)).congr_right (by
    rw [DiracWeylSystem.halfNormSq, map_div₀, map_one, map_ofNat])

/-- **`c(½|z|²)` is self-adjoint** for a real polynomial `c`. -/
private theorem gaussAdj_radOp (c : ℝ[X]) :
    GaussAdj ((𝒮).radOp (c.map Complex.ofRealHom)) ((𝒮).radOp (c.map Complex.ofRealHom)) := by
  induction c using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.map_C, DiracWeylSystem.radOp, aeval_C, Algebra.algebraMap_eq_smul_one]
    exact (GaussAdj.one.smul _).congr_right (by rw [Complex.ofRealHom_eq_coe, Complex.conj_ofReal])
  | add p q hp hq => rw [Polynomial.map_add, DiracWeylSystem.radOp_add]; exact hp.add hq
  | monomial k a _ =>
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, DiracWeylSystem.radOp, map_mul,
      aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact ((gaussAdj_halfNormSq.pow _).smul _).congr_right (by rw [Complex.ofRealHom_eq_coe, Complex.conj_ofReal])

private theorem IsPoly.radOp {f : cliffordSmoothFun (n + n)} (hf : IsPoly f) (c : ℝ[X]) :
    IsPoly ((𝒮).radOp (c.map Complex.ofRealHom) f) :=
  (gaussAdj_radOp c).1 f hf

private theorem radOp_mul_radOp (a b : ℝ[X]) (f : cliffordSmoothFun (n + n)) :
    (𝒮).radOp (a.map Complex.ofRealHom) ((𝒮).radOp (b.map Complex.ofRealHom) f) =
      (𝒮).radOp ((a * b).map Complex.ofRealHom) f := by
  rw [Polynomial.map_mul, DiracWeylSystem.radOp, DiracWeylSystem.radOp, DiracWeylSystem.radOp, map_mul,
    mul_apply_eq_comp]

/-- `⟨c(½|z|²) f, d(½|z|²) g⟩ = ⟨f, (cd)(½|z|²) g⟩`. -/
private theorem gaussPair_radOp_radOp (a b : ℝ[X]) {f g : cliffordSmoothFun (n + n)} (hf : IsPoly f)
    (hg : IsPoly g) :
    gaussPair ((𝒮).radOp (a.map Complex.ofRealHom) f) ((𝒮).radOp (b.map Complex.ofRealHom) g) =
      gaussPair f ((𝒮).radOp ((a * b).map Complex.ofRealHom) g) := by
  rw [← (gaussAdj_radOp a).2.2 f _ hf (hg.radOp b), radOp_mul_radOp]

/-! ## Homogeneity on rays -/

/-- `f(rξ) = rᵈ f(ξ)` for `r > 0`. -/
private def RayHom (f : cliffordSmoothFun (n + n)) (d : ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ ξ : 𝔼, f (r • ξ) = ((r ^ d : ℝ) : ℂ) • f ξ

private theorem rayHom_of_euler {f : cliffordSmoothFun (n + n)} {d : ℕ} (h : (𝒮).euler f = (d : ℂ) • f) :
    RayHom f d := fun _ hr ξ =>
  cliffordSmoothFun_homogeneous_of_euler (fun η => by rw [← smoothDiracWeylC_euler_apply, h]; rfl) hr ξ

private theorem rayHom_of_hsm {P : cliffordSmoothFun (n + n)} {k ℓ : ℕ} (hP : (𝒮).IsHSphericalMonogenic P k ℓ) :
    RayHom P (k + ℓ) :=
  rayHom_of_euler hP.dirac_euler.2.2

private theorem RayHom.leftMul {T : Module.End ℂ (cliffordSmoothFun (n + n))} (hT : IsLeftMulOp T) {e : ℕ}
    (hT1 : ∀ (r : ℝ) (ξ : 𝔼), T (smoothOneC (n + n)) (r • ξ) = ((r ^ e : ℝ) : ℂ) • T (smoothOneC (n + n)) ξ)
    {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) : RayHom (T f) (d + e) := fun r hr ξ => by
  rw [hT, hT f ξ, hT1, hf r hr, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, smul_smul, pow_add]
  push_cast; ring_nf

private theorem RayHom.hz {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) :
    RayHom ((𝒮).hz f) (d + 1) :=
  RayHom.leftMul isLeftMulOp_hz hz_smoothOneC_smul hf

private theorem RayHom.hzDagger {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) :
    RayHom ((𝒮).hzDagger f) (d + 1) :=
  RayHom.leftMul isLeftMulOp_hzDagger hzDagger_smoothOneC_smul hf

private theorem RayHom.spinEuler {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) :
    RayHom ((𝒮).spinEuler f) d := fun r hr ξ => by
  rw [spinEuler_apply_of_eq (coordOf_coordEquiv_symm (f (r • ξ))).symm,
    spinEuler_apply_of_eq (coordOf_coordEquiv_symm (f ξ)).symm, hf r hr, map_smul, mul_smul_comm, coordOf_smul]

private theorem RayHom.smul {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) (c : ℂ) :
    RayHom (c • f) d := fun r hr ξ => by
  rw [cliffordSmoothFun.smul_apply, cliffordSmoothFun.smul_apply, hf r hr, smul_comm]

private theorem RayHom.add {f g : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) (hg : RayHom g d) :
    RayHom (f + g) d := fun r hr ξ => by
  rw [cliffordSmoothFun.add_apply, cliffordSmoothFun.add_apply, hf r hr, hg r hr, smul_add]

private theorem RayHom.sub {f g : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) (hg : RayHom g d) :
    RayHom (f - g) d := fun r hr ξ => by
  rw [cliffordSmoothFun.sub_apply, cliffordSmoothFun.sub_apply, hf r hr, hg r hr, smul_sub]

private theorem RayHom.natCast {f : cliffordSmoothFun (n + n)} {d : ℕ} (hf : RayHom f d) (k : ℕ) :
    RayHom ((k : Module.End ℂ (cliffordSmoothFun (n + n))) f) d := by
  rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ]; exact hf.smul _

/-! ## Polar coordinates -/

/-- **Polar coordinates for the Gaussian pairing**: for `f`, `g` homogeneous of degrees `d`, `e` and a real
polynomial `c`, `⟨f, c(½|ξ|²) g⟩ = (∫₀^∞ e^{−r²/2} r^{2n−1+d+e} c(½r²) dr) ∫_{S^{2n−1}} f(ω)†g(ω) dσ`. -/
private theorem gaussPair_radOp_eq (hn : 0 < n) (c : ℝ[X]) {f g : cliffordSmoothFun (n + n)} {d e : ℕ}
    (hf : RayHom f d) (hg : RayHom g e) :
    gaussPair f ((𝒮).radOp (c.map Complex.ofRealHom) g) =
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (n + n - 1 + (d + e)) * c.eval (r ^ 2 / 2)) •
        ∫ ω, cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g ω) ∂sphereMeasure (n + n) := by
  set F : 𝔼 → V := fun ξ => cliffordCoordMul (cliffordDagger (n + n) (f ξ)) (g ξ)
  set w : ℝ → ℝ := fun r => Real.exp (-r ^ 2 / 2) * c.eval (r ^ 2 / 2)
  set F' : EuclideanPoint (n + n) → V := fun x => F ((euclideanSpaceEquiv (n + n)).symm x)
  have hF : ∀ ω : unitSphere (n + n), ∀ r : ℝ, 0 < r →
      F' (r • euclideanSpaceEquiv (n + n) ω) = r ^ (d + e) • F' (euclideanSpaceEquiv (n + n) ω) := by
    intro ω r hr
    simp only [F', F, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    rw [hf r hr, hg r hr, cliffordDagger_smul, Complex.conj_ofReal, cliffordCoordMul_smul_left,
      cliffordCoordMul_smul_right, smul_smul, ← Complex.ofReal_mul, ← pow_add, Complex.coe_smul]
  have h1 : gaussPair f ((𝒮).radOp (c.map Complex.ofRealHom) g) =
      ∫ y : 𝔼, w (euclideanNorm (euclideanSpaceEquiv (n + n) y)) • F' (euclideanSpaceEquiv (n + n) y) := by
    rw [gaussPair]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [w, F', F, euclideanNorm_euclideanSpaceEquiv, ContinuousLinearEquiv.symm_apply_apply]
    rw [radOp_apply_eval, show (((‖ξ‖ ^ 2 / 2 : ℝ)) : ℂ) = Complex.ofRealHom (‖ξ‖ ^ 2 / 2) from rfl,
      Polynomial.eval_map_apply, cliffordCoordMul_smul_right, Complex.ofRealHom_eq_coe, Complex.coe_smul, smul_smul]
  rw [h1, integral_euclideanSpaceEquiv (fun x => w (euclideanNorm x) • F' x),
    integral_radial_smul_homogeneous (by omega) w F' (d + e) hF]
  simp only [F', ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [w]; ring

/-- `⟨f, g⟩ = (∫₀^∞ e^{−r²/2} r^{2n−1+d+e} dr) ∫_{S^{2n−1}} f(ω)†g(ω) dσ`. -/
private theorem gaussPair_eq_sphere (hn : 0 < n) {f g : cliffordSmoothFun (n + n)} {d e : ℕ}
    (hf : RayHom f d) (hg : RayHom g e) :
    gaussPair f g =
      (∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (n + n - 1 + (d + e)) * (1 : ℝ[X]).eval (r ^ 2 / 2)) •
        ∫ ω, cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g ω) ∂sphereMeasure (n + n) := by
  rw [← gaussPair_radOp_eq hn 1 hf hg, Polynomial.map_one, DiracWeylSystem.radOp, map_one]; rfl

/-- The Gaussian moments, `∫₀^∞ e^{−r²/2} rᵐ dr = 2^{(m+1)/2−1} Γ((m + 1)/2)`. -/
private theorem moment_eq (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ m * (1 : ℝ[X]).eval (r ^ 2 / 2) =
      2 ^ (((m : ℝ) + 1) / 2 - 1) * Real.Gamma (((m : ℝ) + 1) / 2) := by
  rw [← integral_Ioi_pow_mul_exp_neg_sq_div_two m]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  rw [eval_one]; ring

private theorem moment_pos (m : ℕ) :
    0 < ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ m * (1 : ℝ[X]).eval (r ^ 2 / 2) := by
  rw [moment_eq]
  exact mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))

/-- `∫₀^∞ e^{−r²/2} r^{m+2} dr = (m + 1) ∫₀^∞ e^{−r²/2} rᵐ dr`. -/
private theorem moment_add_two (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (m + 2) * (1 : ℝ[X]).eval (r ^ 2 / 2) =
      (m + 1 : ℝ) * ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ m * (1 : ℝ[X]).eval (r ^ 2 / 2) := by
  rw [moment_eq, moment_eq]
  have hs : (((m + 2 : ℕ) : ℝ) + 1) / 2 = (((m : ℝ) + 1) / 2) + 1 := by push_cast; ring
  have hs' : (((m + 2 : ℕ) : ℝ) + 1) / 2 - 1 = (((m : ℝ) + 1) / 2 - 1) + 1 := by push_cast; ring
  rw [hs', hs, Real.Gamma_add_one (by positivity), Real.rpow_add two_pos, Real.rpow_one]
  ring

/-- **From the Gaussian pairing to the sphere**: if `⟨f, g₂⟩ = 2⟨f, g₀⟩` with `f`, `g₀` homogeneous of degree `N` and
`g₂` of degree `N + 2`, then `∫ f†g₀ dσ = (n + N) ∫ f†g₂ dσ`. -/
private theorem sphere_eq_of_gaussPair (hn : 0 < n) {f g₀ g₂ : cliffordSmoothFun (n + n)} {N : ℕ}
    (hf : RayHom f N) (h0 : RayHom g₀ N) (h2 : RayHom g₂ (N + 2))
    (h : gaussPair f g₂ = (2 : ℂ) • gaussPair f g₀) :
    ∫ ω, cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g₀ ω) ∂sphereMeasure (n + n) =
      ((n + N : ℕ) : ℂ) • ∫ ω, cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g₂ ω) ∂sphereMeasure (n + n) := by
  rw [gaussPair_eq_sphere hn hf h2, gaussPair_eq_sphere hn hf h0,
    show n + n - 1 + (N + (N + 2)) = (n + n - 1 + (N + N)) + 2 by omega, moment_add_two] at h
  set M := ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (n + n - 1 + (N + N)) * (1 : ℝ[X]).eval (r ^ 2 / 2)
  set S₀ := ∫ ω, cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g₀ ω) ∂sphereMeasure (n + n)
  set S₂ := ∫ ω, cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g₂ ω) ∂sphereMeasure (n + n)
  have hM : 2 * M ≠ 0 := mul_ne_zero two_ne_zero (moment_pos _).ne'
  have e : ((n + n - 1 + (N + N) : ℕ) : ℝ) + 1 = 2 * (n + N : ℕ) := by
    rw [show n + n - 1 + (N + N) = 2 * (n + N) - 1 by omega, Nat.cast_sub (by omega)]; push_cast; ring
  have h2c : ∀ x : V, (2 : ℂ) • x = (2 : ℝ) • x := fun x => by rw [← Complex.coe_smul]; norm_num
  rw [e, h2c, smul_smul] at h
  rw [Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℝ]
  refine smul_right_injective V hM ?_
  simp only
  rw [← h, smul_smul, show (2 * M * ((n + N : ℕ) : ℝ)) = 2 * ((n + N : ℕ) : ℝ) * M by ring]

/-! ## Gaussian integration by parts -/

section Gauss

variable {P Q F G : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

/-- For `∂_z† F = 0`: `⟨F, z† G⟩ = 2⟨F, ∂_z G⟩`. -/
private theorem gaussPair_hzDagger_of (hF : IsPoly F) (hF0 : (𝒮).hDiracDagger F = 0) (hG : IsPoly G) :
    gaussPair F ((𝒮).hzDagger G) = (2 : ℂ) • gaussPair F ((𝒮).hDirac G) := by
  have h := gaussAdj_gaussShift_hDirac.2.2 F G hF hG
  have hS : IsPoly ((𝒮).gaussShift.hDirac G) := gaussAdj_gaussShift_hDirac.1 G hG
  have hD : (𝒮).hDirac G = (𝒮).gaussShift.hDirac G + (1 / 2 : ℂ) • (𝒮).hzDagger G := by
    rw [(𝒮).gaussShift_hDirac, LinearMap.sub_apply, LinearMap.smul_apply]; abel
  rw [LinearMap.neg_apply, hF0, neg_zero, gaussPair_zero_left] at h
  rw [hD, gaussPair_add_right hF hS (hG.hzDagger.smul _), h, gaussPair_smul_right, zero_add, smul_smul]
  norm_num

/-- For `∂_z F = 0`: `⟨F, z G⟩ = 2⟨F, ∂_z† G⟩`. -/
private theorem gaussPair_hz_of (hF : IsPoly F) (hF0 : (𝒮).hDirac F = 0) (hG : IsPoly G) :
    gaussPair F ((𝒮).hz G) = (2 : ℂ) • gaussPair F ((𝒮).hDiracDagger G) := by
  have h := gaussAdj_gaussShift_hDiracDagger.2.2 F G hF hG
  have hS : IsPoly ((𝒮).gaussShift.hDiracDagger G) := gaussAdj_gaussShift_hDiracDagger.1 G hG
  have hD : (𝒮).hDiracDagger G = (𝒮).gaussShift.hDiracDagger G + (1 / 2 : ℂ) • (𝒮).hz G := by
    rw [(𝒮).gaussShift_hDiracDagger, LinearMap.sub_apply, LinearMap.smul_apply]; abel
  rw [LinearMap.neg_apply, hF0, neg_zero, gaussPair_zero_left] at h
  rw [hD, gaussPair_add_right hF hS (hG.hz.smul _), h, gaussPair_smul_right, zero_add, smul_smul]
  norm_num

/-- `∂_z(zQ) = (β + k′)Q`. -/
private theorem hDirac_hz_hsm (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') :
    (𝒮).hDirac ((𝒮).hz Q) = ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q := by
  have h := LinearMap.congr_fun (𝒮).hz_mul_hDirac_add Q
  have h1 : (𝒮).hDirac Q = 0 := hQ.dirac
  have h2 : (𝒮).hEuler Q = (k' : ℂ) • Q := hQ.euler
  simp only [LinearMap.add_apply, mul_apply_eq_comp, h1, map_zero, zero_add, h2] at h
  rw [h, LinearMap.add_apply, natCast_apply_eq_smul, Nat.cast_smul_eq_nsmul]

/-- `∂_z†(z†Q) = (n − β + ℓ′)Q`. -/
private theorem hDiracDagger_hzDagger_hsm (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') :
    (𝒮).hDiracDagger ((𝒮).hzDagger Q) =
      ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q := by
  have h := LinearMap.congr_fun (𝒮).hzDagger_mul_hDiracDagger_add Q
  have h1 : (𝒮).hDiracDagger Q = 0 := hQ.diracDagger
  have h2 : (𝒮).hEulerDagger Q = (ℓ' : ℂ) • Q := hQ.eulerDagger
  simp only [LinearMap.add_apply, mul_apply_eq_comp, h1, map_zero, zero_add, h2] at h
  rw [h, LinearMap.add_apply, natCast_apply_eq_smul ℓ', Nat.cast_smul_eq_nsmul]

/-- **Gaussian integration by parts, `z†z`**: for `∂_z† F = 0`, `⟨F, z†z Q⟩ = 2⟨F, (β + k′)Q⟩`. -/
theorem gaussPair_hzDagger_hz_eq (hF : IsPoly F) (hF0 : (𝒮).hDiracDagger F = 0)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) :
    gaussPair F ((𝒮).hzDagger ((𝒮).hz Q)) =
      (2 : ℂ) • gaussPair F (((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q) := by
  rw [gaussPair_hzDagger_of hF hF0 hQp.hz, hDirac_hz_hsm hQ]

/-- **Gaussian integration by parts, `z z†`**: for `∂_z F = 0`, `⟨F, z z† Q⟩ = 2⟨F, (n − β + ℓ′)Q⟩`. -/
theorem gaussPair_hz_hzDagger_eq (hF : IsPoly F) (hF0 : (𝒮).hDirac F = 0)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) :
    gaussPair F ((𝒮).hz ((𝒮).hzDagger Q)) =
      (2 : ℂ) • gaussPair F (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q) := by
  rw [gaussPair_hz_of hF hF0 hQp.hzDagger, hDiracDagger_hzDagger_hsm hQ]

/-- `⟨zP, G⟩ = 0` for `∂_z† P = 0`, `∂_z G = 0`. -/
private theorem gaussPair_hz_eq_zero (hP : IsPoly P) (hP0 : (𝒮).hDiracDagger P = 0) (hG : IsPoly G)
    (hG0 : (𝒮).hDirac G = 0) : gaussPair ((𝒮).hz P) G = 0 := by
  rw [← gaussAdj_hzDagger.2.2 P G hP hG, gaussPair_hzDagger_of hP hP0 hG, hG0, gaussPair_zero_right, smul_zero]

/-- `⟨z†P, G⟩ = 0` for `∂_z P = 0`, `∂_z† G = 0`. -/
private theorem gaussPair_hzDagger_eq_zero (hP : IsPoly P) (hP0 : (𝒮).hDirac P = 0) (hG : IsPoly G)
    (hG0 : (𝒮).hDiracDagger G = 0) : gaussPair ((𝒮).hzDagger P) G = 0 := by
  rw [← gaussAdj_hz.2.2 P G hP hG, gaussPair_hz_of hP hP0 hG, hG0, gaussPair_zero_right, smul_zero]

private theorem hDirac_spinEuler (h : (𝒮).hDirac P = 0) : (𝒮).hDirac ((𝒮).spinEuler P) = 0 := by
  have e := LinearMap.congr_fun (𝒮).spinEuler_mul_hDirac P
  simp only [mul_apply_eq_comp, LinearMap.add_apply, h, map_zero, add_zero] at e
  exact e.symm

private theorem hDiracDagger_spinEuler (h : (𝒮).hDiracDagger P = 0) :
    (𝒮).hDiracDagger ((𝒮).spinEuler P) = 0 := by
  have e := LinearMap.congr_fun (𝒮).spinEuler_mul_hDiracDagger P
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, h, map_zero, sub_zero] at e
  exact e.symm

end Gauss

/-! ## The operators `β + k`, `n − β + ℓ` -/

section Beta

variable {P : cliffordSmoothFun (n + n)}

private theorem hDirac_B₃ (h : (𝒮).hDirac P = 0) (k : ℕ) :
    (𝒮).hDirac (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) P) = 0 := by
  rw [LinearMap.add_apply, natCast_apply_eq_smul, map_add, map_nsmul, hDirac_spinEuler h, h, nsmul_zero, add_zero]

private theorem hDiracDagger_B₃ (h : (𝒮).hDiracDagger P = 0) (k : ℕ) :
    (𝒮).hDiracDagger (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) P) = 0 := by
  rw [LinearMap.add_apply, natCast_apply_eq_smul, map_add, map_nsmul, hDiracDagger_spinEuler h, h, nsmul_zero,
    add_zero]

private theorem hDirac_B₄ (h : (𝒮).hDirac P = 0) (ℓ : ℕ) :
    (𝒮).hDirac (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) P) = 0 := by
  rw [LinearMap.add_apply, LinearMap.sub_apply, natCast_apply_eq_smul, natCast_apply_eq_smul, map_add, map_sub,
    map_nsmul, map_nsmul, hDirac_spinEuler h, h, nsmul_zero, nsmul_zero, sub_zero, add_zero]

private theorem hDiracDagger_B₄ (h : (𝒮).hDiracDagger P = 0) (ℓ : ℕ) :
    (𝒮).hDiracDagger (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) P) = 0 := by
  rw [LinearMap.add_apply, LinearMap.sub_apply, natCast_apply_eq_smul, natCast_apply_eq_smul, map_add, map_sub,
    map_nsmul, map_nsmul, hDiracDagger_spinEuler h, h, nsmul_zero, nsmul_zero, sub_zero, add_zero]

private theorem gaussAdj_B₃ (k : ℕ) :
    GaussAdj ((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n))))
      ((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) :=
  gaussAdj_spinEuler.add (gaussAdj_natCast k)

private theorem gaussAdj_B₄ (ℓ : ℕ) :
    GaussAdj ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n))))
      ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
        (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) :=
  ((gaussAdj_natCast n).sub gaussAdj_spinEuler).add (gaussAdj_natCast ℓ)

private theorem RayHom.B₃ {d : ℕ} (h : RayHom P d) (k : ℕ) :
    RayHom (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) P) d := by
  rw [LinearMap.add_apply]; exact h.spinEuler.add (h.natCast k)

private theorem RayHom.B₄ {d : ℕ} (h : RayHom P d) (ℓ : ℕ) :
    RayHom (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) P) d := by
  rw [LinearMap.add_apply, LinearMap.sub_apply]; exact ((h.natCast n).sub h.spinEuler).add (h.natCast ℓ)

end Beta

/-! ## Lemma 4.6 and (12) -/

section Sphere

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

local notation "β" => DiracWeylSystem.spinEuler (smoothDiracWeylC (n + n))
local notation "ι" x => (x : Module.End ℂ (cliffordSmoothFun (n + n)))


/-- From `⟨BP, A′Q⟩ = 2⟨BP, B′Q⟩` with `B` self-adjoint: `∫ P†BB′Q dσ = (n + N) ∫ P†BA′Q dσ`. -/
private theorem sphere_aux (hn : 0 < n) {B A' B' : Module.End ℂ (cliffordSmoothFun (n + n))} (hB : GaussAdj B B)
    {N : ℕ} (hP : RayHom P N) (hPp : IsPoly P) (h0 : RayHom (B (B' Q)) N) (h2 : RayHom (B (A' Q)) (N + 2))
    (hA : IsPoly (A' Q)) (hB' : IsPoly (B' Q)) (hG : gaussPair (B P) (A' Q) = (2 : ℂ) • gaussPair (B P) (B' Q)) :
    spherePair P ((B * B') Q) = ((n + N : ℕ) : ℂ) • spherePair P ((B * A') Q) := by
  refine sphere_eq_of_gaussPair hn hP h0 h2 ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hB.2.2 P _ hPp hA, hB.2.2 P _ hPp hB', hG]

/-- **Lemma 4.6** [BDeSDeSES08, §4.2]: for `h`-spherical monogenic polynomials `P`, `Q` of degrees `(k, ℓ)`,
`(k′, ℓ′)`, `k + ℓ = k′ + ℓ′`, `n ≥ 1`:
(i) `∫ P†(β + k)(β + k′)Q dσ = (n + k + ℓ)∫ P†(β + k)Ξ†ΞQ dσ`, (ii) `∫ P†(n − β + ℓ)(n − β + ℓ′)Q dσ =
(n + k + ℓ)∫ P†(n − β + ℓ)ΞΞ†Q dσ`, (iii) `∫ P†(β + k)(n − β + ℓ′)Q dσ = (n + k + ℓ)∫ P†(β + k)ΞΞ†Q dσ`,
(iv) `∫ P†(n − β + ℓ)(β + k′)Q dσ = (n + k + ℓ)∫ P†(n − β + ℓ)Ξ†ΞQ dσ`, `Ξ = z` on `S^{2n−1}`. -/
theorem sphere_lemma_4_6 (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') :
    spherePair P (((β + ι k) * (β + ι k')) Q) =
        ((n + k + ℓ : ℕ) : ℂ) • spherePair P (((β + ι k) * (𝒮).hzDagger * (𝒮).hz) Q) ∧
    spherePair P (((ι n - β + ι ℓ) * (ι n - β + ι ℓ')) Q) =
        ((n + k + ℓ : ℕ) : ℂ) • spherePair P (((ι n - β + ι ℓ) * (𝒮).hz * (𝒮).hzDagger) Q) ∧
    spherePair P (((β + ι k) * (ι n - β + ι ℓ')) Q) =
        ((n + k + ℓ : ℕ) : ℂ) • spherePair P (((β + ι k) * (𝒮).hz * (𝒮).hzDagger) Q) ∧
    spherePair P (((ι n - β + ι ℓ) * (β + ι k')) Q) =
        ((n + k + ℓ : ℕ) : ℂ) • spherePair P (((ι n - β + ι ℓ) * (𝒮).hzDagger * (𝒮).hz) Q) := by
  have rP := rayHom_of_hsm hP
  have rQ : RayHom Q (k + ℓ) := h ▸ rayHom_of_hsm hQ
  have e : n + k + ℓ = n + (k + ℓ) := by omega
  have dP : (𝒮).hDirac P = 0 := hP.dirac
  have dP' : (𝒮).hDiracDagger P = 0 := hP.diracDagger
  rw [e, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact sphere_aux hn (gaussAdj_B₃ k) rP hPp ((rQ.B₃ k').B₃ k) (rQ.hz.hzDagger.B₃ k) hQp.hz.hzDagger
      ((hQp.spinEuler).add (hQp.natCast k'))
      (gaussPair_hzDagger_hz_eq ((hPp.spinEuler).add (hPp.natCast k)) (hDiracDagger_B₃ dP' k) hQ hQp)
  · exact sphere_aux hn (gaussAdj_B₄ ℓ) rP hPp ((rQ.B₄ ℓ').B₄ ℓ) (rQ.hzDagger.hz.B₄ ℓ) hQp.hzDagger.hz
      ((((hQp.natCast n).sub hQp.spinEuler)).add (hQp.natCast ℓ'))
      (gaussPair_hz_hzDagger_eq ((((hPp.natCast n).sub hPp.spinEuler)).add (hPp.natCast ℓ)) (hDirac_B₄ dP ℓ) hQ hQp)
  · exact sphere_aux hn (gaussAdj_B₃ k) rP hPp ((rQ.B₄ ℓ').B₃ k) (rQ.hzDagger.hz.B₃ k) hQp.hzDagger.hz
      ((((hQp.natCast n).sub hQp.spinEuler)).add (hQp.natCast ℓ'))
      (gaussPair_hz_hzDagger_eq ((hPp.spinEuler).add (hPp.natCast k)) (hDirac_B₃ dP k) hQ hQp)
  · exact sphere_aux hn (gaussAdj_B₄ ℓ) rP hPp ((rQ.B₃ k').B₄ ℓ) (rQ.hz.hzDagger.B₄ ℓ) hQp.hz.hzDagger
      ((hQp.spinEuler).add (hQp.natCast k'))
      (gaussPair_hzDagger_hz_eq ((((hPp.natCast n).sub hPp.spinEuler)).add (hPp.natCast ℓ)) (hDiracDagger_B₄ dP' ℓ)
        hQ hQp)

end Sphere

/-! ## The four types as radial operators -/

section Types

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

private theorem ghcOdd₁_eq (k ℓ p : ℕ) (P : cliffordSmoothFun (n + n)) :
    (𝒮).ghcOdd₁ k ℓ p P = ((-1 : ℂ) ^ p * (-1 / 2)) •
      (𝒮).radOp ((hTildeReal (n + k + ℓ) p).map Complex.ofRealHom) ((𝒮).hz P) := by
  rw [map_hTildeReal, DiracWeylSystem.ghcOdd₁, (𝒮).hz_mul_radOp]; rfl

private theorem ghcOdd₂_eq (k ℓ p : ℕ) (P : cliffordSmoothFun (n + n)) :
    (𝒮).ghcOdd₂ k ℓ p P = ((-1 : ℂ) ^ p * (-1 / 2)) •
      (𝒮).radOp ((hTildeReal (n + k + ℓ) p).map Complex.ofRealHom) ((𝒮).hzDagger P) := by
  rw [map_hTildeReal, DiracWeylSystem.ghcOdd₂, (𝒮).hzDagger_mul_radOp]; rfl

private theorem ghcEven₁_eq (k ℓ p : ℕ) (P : cliffordSmoothFun (n + n)) :
    (𝒮).ghcEven₁ k ℓ p P =
      (𝒮).radOp ((kTildeReal (n + k + ℓ) p).map Complex.ofRealHom) ((𝒮).hzDagger ((𝒮).hz P)) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (𝒮).radOp ((hTildeReal (n + k + ℓ) p).map Complex.ofRealHom)
          (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) P) := by
  rw [map_kTildeReal, map_hTildeReal, DiracWeylSystem.ghcEven₁, mul_assoc, (𝒮).hz_mul_radOp, ← mul_assoc,
    (𝒮).hzDagger_mul_radOp, mul_assoc, add_mul, (𝒮).spinEuler_mul_radOp, (Nat.cast_commute k _).eq, ← mul_add]
  rfl

private theorem ghcEven₂_eq (k ℓ p : ℕ) (P : cliffordSmoothFun (n + n)) :
    (𝒮).ghcEven₂ k ℓ p P =
      (𝒮).radOp ((kTildeReal (n + k + ℓ) p).map Complex.ofRealHom) ((𝒮).hz ((𝒮).hzDagger P)) +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (𝒮).radOp ((hTildeReal (n + k + ℓ) p).map Complex.ofRealHom)
          (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
            (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) P) := by
  have hc : ∀ a : ℂ[X], ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).radOp a = (𝒮).radOp a *
        ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
          (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) := fun a => LinearMap.ext fun g => by
    have h1 := LinearMap.congr_fun ((𝒮).spinEuler_mul_radOp a) g
    simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, natCast_apply_eq_smul, map_add,
      map_sub, map_nsmul] at h1 ⊢
    rw [h1]
  rw [map_kTildeReal, map_hTildeReal, DiracWeylSystem.ghcEven₂, mul_assoc, (𝒮).hzDagger_mul_radOp, ← mul_assoc,
    (𝒮).hz_mul_radOp, mul_assoc, hc]
  rfl

private theorem isPoly_ghcEven₁ (hP : IsPoly P) (k ℓ p : ℕ) : IsPoly ((𝒮).ghcEven₁ k ℓ p P) := by
  rw [ghcEven₁_eq]; exact (hP.hz.hzDagger.radOp _).add ((((hP.spinEuler).add (hP.natCast k)).radOp _).smul _)

private theorem isPoly_ghcEven₂ (hP : IsPoly P) (k ℓ p : ℕ) : IsPoly ((𝒮).ghcEven₂ k ℓ p P) := by
  rw [ghcEven₂_eq]
  exact (hP.hzDagger.hz.radOp _).add (((((hP.natCast n).sub hP.spinEuler).add (hP.natCast ℓ)).radOp _).smul _)

/-- `⟨a + cb, a′ + c′b′⟩`, expanded. -/
private theorem gaussPair_expand {a b a' b' : cliffordSmoothFun (n + n)} (ha : IsPoly a) (hb : IsPoly b)
    (ha' : IsPoly a') (hb' : IsPoly b') (c c' : ℂ) :
    gaussPair (a + c • b) (a' + c' • b') = gaussPair a a' + c' • gaussPair a b' +
      (starRingEnd ℂ c) • gaussPair b a' + (starRingEnd ℂ c * c') • gaussPair b b' := by
  rw [gaussPair_add_left ha (hb.smul c) (ha'.add (hb'.smul c')), gaussPair_add_right ha ha' (hb'.smul c'),
    gaussPair_add_right (hb.smul c) ha' (hb'.smul c'), gaussPair_smul_left, gaussPair_smul_left,
    gaussPair_smul_right, gaussPair_smul_right, smul_smul]
  abel

/-- `⟨K_{2p} f, K_{2q} g⟩ = 0` for `p ≠ q`, `f`, `g` of degree `N + 2` (Lemma 4.1 (i)). -/
private theorem gaussPair_K_K (hn : 0 < n) {N : ℕ} {f g : cliffordSmoothFun (n + n)} (hf : RayHom f (N + 2))
    (hg : RayHom g (N + 2)) (pf : IsPoly f) (pg : IsPoly g) {p q : ℕ} (hpq : p ≠ q) :
    gaussPair ((𝒮).radOp ((kTildeReal (n + N) p).map Complex.ofRealHom) f)
      ((𝒮).radOp ((kTildeReal (n + N) q).map Complex.ofRealHom) g) = 0 := by
  rw [gaussPair_radOp_radOp _ _ pf pg, gaussPair_radOp_eq hn _ hf hg,
    show n + n - 1 + (N + 2 + (N + 2)) = 2 * (n + N) + 3 by omega]
  simp only [eval_mul]
  rw [integral_kTildeReal_mul (n + N) hpq, zero_smul]

/-- `⟨K_{2p} f, H̃_{2q} g⟩ = 0` for `p < q`, `f` of degree `N + 2`, `g` of degree `N` (Corollary 4.4). -/
private theorem gaussPair_K_H (hn : 0 < n) {N : ℕ} {f g : cliffordSmoothFun (n + n)} (hf : RayHom f (N + 2))
    (hg : RayHom g N) (pf : IsPoly f) (pg : IsPoly g) {p q : ℕ} (hpq : p < q) :
    gaussPair ((𝒮).radOp ((kTildeReal (n + N) p).map Complex.ofRealHom) f)
      ((𝒮).radOp ((hTildeReal (n + N) q).map Complex.ofRealHom) g) = 0 := by
  rw [gaussPair_radOp_radOp _ _ pf pg, gaussPair_radOp_eq hn _ hf hg,
    show n + n - 1 + (N + 2 + N) = 2 * (n + N) + 1 by omega]
  simp only [eval_mul]
  rw [integral_kTildeReal_mul_hTildeReal (n + N) hpq, zero_smul]

/-- The even types against each other, `p < q`: the four terms of [BDeSDeSES08, §4.2, Proposition 4.7]. -/
private theorem gaussPair_even_lt (hn : 0 < n) {N : ℕ} {AP BP AQ BQ : cliffordSmoothFun (n + n)}
    (hAP : RayHom AP (N + 2)) (hBP : RayHom BP N) (hAQ : RayHom AQ (N + 2)) (hBQ : RayHom BQ N)
    (pAP : IsPoly AP) (pBP : IsPoly BP) (pAQ : IsPoly AQ) (pBQ : IsPoly BQ)
    (hG : gaussPair BP AQ = (2 : ℂ) • gaussPair BP BQ) {p q : ℕ} (hpq : p < q) :
    gaussPair ((𝒮).radOp ((kTildeReal (n + N) p).map Complex.ofRealHom) AP +
        ((-1 : ℂ) ^ (p + 1) * (1 / 2)) • (𝒮).radOp ((hTildeReal (n + N) p).map Complex.ofRealHom) BP)
      ((𝒮).radOp ((kTildeReal (n + N) q).map Complex.ofRealHom) AQ +
        ((-1 : ℂ) ^ (q + 1) * (1 / 2)) • (𝒮).radOp ((hTildeReal (n + N) q).map Complex.ofRealHom) BQ) = 0 := by
  rw [gaussPair_expand (pAP.radOp _) (pBP.radOp _) (pAQ.radOp _) (pBQ.radOp _),
    gaussPair_K_K hn hAP hAQ pAP pAQ hpq.ne, gaussPair_K_H hn hAP hBQ pAP pBQ hpq,
    gaussPair_radOp_radOp _ _ pBP pAQ, gaussPair_radOp_radOp _ _ pBP pBQ,
    gaussPair_radOp_eq hn _ hBP hAQ, gaussPair_radOp_eq hn _ hBP hBQ,
    sphere_eq_of_gaussPair hn hBP hBQ hAQ hG]
  obtain ⟨M, hM⟩ : ∃ M, n + N = M + 1 := ⟨n + N - 1, by omega⟩
  rw [show n + n - 1 + (N + (N + 2)) = 2 * M + 3 by omega, show n + n - 1 + (N + N) = 2 * M + 1 by omega, hM]
  simp only [eval_mul]
  rw [integral_hTildeReal_mul_kTildeReal_eq M hpq.le, smul_zero, zero_add, zero_add, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
  convert zero_smul ℂ _ using 2
  push_cast
  ring

private theorem rayHom_of_hsm' {P : cliffordSmoothFun (n + n)} {k ℓ N : ℕ}
    (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (h : k + ℓ = N) : RayHom P N :=
  h ▸ rayHom_of_hsm hP

/-- **Proposition 4.7** for `p < q`. -/
private theorem gaussPair_ghcEven_lt (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p < q) :
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₂ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₂ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 := by
  have rP := rayHom_of_hsm' hP rfl
  have rQ := rayHom_of_hsm' hQ h.symm
  have dP : (𝒮).hDirac P = 0 := hP.dirac
  have dP' : (𝒮).hDiracDagger P = 0 := hP.diracDagger
  have pB₃ := (hPp.spinEuler).add (hPp.natCast k)
  have pB₄ := (((hPp.natCast n).sub hPp.spinEuler)).add (hPp.natCast ℓ)
  have qB₃ := (hQp.spinEuler).add (hQp.natCast k')
  have qB₄ := (((hQp.natCast n).sub hQp.spinEuler)).add (hQp.natCast ℓ')
  simp only [ghcEven₁_eq, ghcEven₂_eq]
  rw [show n + k + ℓ = n + (k + ℓ) by omega, show n + k' + ℓ' = n + (k + ℓ) by omega]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact gaussPair_even_lt hn rP.hz.hzDagger (rP.B₃ k) rQ.hz.hzDagger (rQ.B₃ k') hPp.hz.hzDagger pB₃
      hQp.hz.hzDagger qB₃ (gaussPair_hzDagger_hz_eq pB₃ (hDiracDagger_B₃ dP' k) hQ hQp) hpq
  · exact gaussPair_even_lt hn rP.hz.hzDagger (rP.B₃ k) rQ.hzDagger.hz (rQ.B₄ ℓ') hPp.hz.hzDagger pB₃
      hQp.hzDagger.hz qB₄ (gaussPair_hz_hzDagger_eq pB₃ (hDirac_B₃ dP k) hQ hQp) hpq
  · exact gaussPair_even_lt hn rP.hzDagger.hz (rP.B₄ ℓ) rQ.hz.hzDagger (rQ.B₃ k') hPp.hzDagger.hz pB₄
      hQp.hz.hzDagger qB₃ (gaussPair_hzDagger_hz_eq pB₄ (hDiracDagger_B₄ dP' ℓ) hQ hQp) hpq
  · exact gaussPair_even_lt hn rP.hzDagger.hz (rP.B₄ ℓ) rQ.hzDagger.hz (rQ.B₄ ℓ') hPp.hzDagger.hz pB₄
      hQp.hzDagger.hz qB₄ (gaussPair_hz_hzDagger_eq pB₄ (hDirac_B₄ dP ℓ) hQ hQp) hpq

/-- **Proposition 4.7** [BDeSDeSES08, §4.2]: for `h`-spherical monogenic polynomials `P`, `Q` of degrees `(k, ℓ)`,
`(k′, ℓ′)` with `k + ℓ = k′ + ℓ′` and `p ≠ q`, `∫ e^{−|z|²/2}(H_{2p+2,k,ℓ}^{(i)}P)† H_{2q+2,k′,ℓ′}^{(j)}Q dV = 0`,
`i, j = 3, 4`, `n ≥ 1`. -/
theorem gaussPair_ghcEven_eq_zero (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p ≠ q) :
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₂ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcEven₂ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 := by
  rcases hpq.lt_or_gt with hlt | hgt
  · exact gaussPair_ghcEven_lt hn hP hPp hQ hQp h hlt
  · obtain ⟨e1, e2, e3, e4⟩ := gaussPair_ghcEven_lt hn hQ hQp hP hPp h.symm hgt
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [gaussPair_swap (isPoly_ghcEven₁ hQp _ _ _) (isPoly_ghcEven₁ hPp _ _ _), e1, map_zero]
    · rw [gaussPair_swap (isPoly_ghcEven₂ hQp _ _ _) (isPoly_ghcEven₁ hPp _ _ _), e3, map_zero]
    · rw [gaussPair_swap (isPoly_ghcEven₁ hQp _ _ _) (isPoly_ghcEven₂ hPp _ _ _), e2, map_zero]
    · rw [gaussPair_swap (isPoly_ghcEven₂ hQp _ _ _) (isPoly_ghcEven₂ hPp _ _ _), e4, map_zero]

end Types

/-! ## The odd types: Propositions 4.2 and 4.8 -/

section Odd

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

private theorem spherePair_eq_zero_of (hn : 0 < n) {f g : cliffordSmoothFun (n + n)} {d e : ℕ} (hf : RayHom f d)
    (hg : RayHom g e) (h : gaussPair f g = 0) : spherePair f g = 0 := by
  rw [gaussPair_eq_sphere hn hf hg] at h
  exact (smul_eq_zero.1 h).resolve_left (moment_pos _).ne'

private theorem gaussPair_radOp_radOp_eq_zero (hn : 0 < n) (a b : ℝ[X]) {f g : cliffordSmoothFun (n + n)}
    {d e : ℕ} (hf : RayHom f d) (hg : RayHom g e) (pf : IsPoly f) (pg : IsPoly g) (h : gaussPair f g = 0) :
    gaussPair ((𝒮).radOp (a.map Complex.ofRealHom) f) ((𝒮).radOp (b.map Complex.ofRealHom) g) = 0 := by
  rw [gaussPair_radOp_radOp _ _ pf pg, gaussPair_radOp_eq hn _ hf hg]
  have h0 := spherePair_eq_zero_of hn hf hg h
  rw [spherePair] at h0
  rw [h0, smul_zero]

/-- `⟨a(½|z|²) zP, b(½|z|²) z†G⟩ = ⟨zzP, (ab)(½|z|²)G⟩ = 0`. -/
private theorem gaussPair_radOp_hz_hzDagger (a b : ℝ[X]) {f g : cliffordSmoothFun (n + n)} (pf : IsPoly f)
    (pg : IsPoly g) :
    gaussPair ((𝒮).radOp (a.map Complex.ofRealHom) ((𝒮).hz f))
      ((𝒮).radOp (b.map Complex.ofRealHom) ((𝒮).hzDagger g)) = 0 := by
  have hc : (𝒮).radOp ((a * b).map Complex.ofRealHom) ((𝒮).hzDagger g) =
      (𝒮).hzDagger ((𝒮).radOp ((a * b).map Complex.ofRealHom) g) :=
    (LinearMap.congr_fun ((𝒮).hzDagger_mul_radOp _) g).symm
  have hzz : (𝒮).hz ((𝒮).hz f) = 0 := by simpa using LinearMap.congr_fun (𝒮).hz_mul_hz f
  rw [gaussPair_radOp_radOp _ _ pf.hz pg.hzDagger, hc, gaussAdj_hzDagger.2.2 _ _ pf.hz (pg.radOp _), hzz,
    gaussPair_zero_left]

/-- `⟨a(½|z|²) z†P, b(½|z|²) zG⟩ = ⟨z†z†P, (ab)(½|z|²)G⟩ = 0`. -/
private theorem gaussPair_radOp_hzDagger_hz (a b : ℝ[X]) {f g : cliffordSmoothFun (n + n)} (pf : IsPoly f)
    (pg : IsPoly g) :
    gaussPair ((𝒮).radOp (a.map Complex.ofRealHom) ((𝒮).hzDagger f))
      ((𝒮).radOp (b.map Complex.ofRealHom) ((𝒮).hz g)) = 0 := by
  have hc : (𝒮).radOp ((a * b).map Complex.ofRealHom) ((𝒮).hz g) =
      (𝒮).hz ((𝒮).radOp ((a * b).map Complex.ofRealHom) g) :=
    (LinearMap.congr_fun ((𝒮).hz_mul_radOp _) g).symm
  have hzz : (𝒮).hzDagger ((𝒮).hzDagger f) = 0 := by simpa using LinearMap.congr_fun (𝒮).hzDagger_mul_hzDagger f
  rw [gaussPair_radOp_radOp _ _ pf.hzDagger pg.hz, hc, gaussAdj_hz.2.2 _ _ pf.hzDagger (pg.radOp _), hzz,
    gaussPair_zero_left]

/-- **Proposition 4.2** [BDeSDeSES08, §4.1]: for `h`-spherical monogenic polynomials `P`, `Q` of degrees `(k, ℓ)`,
`(k′, ℓ′)`, `k + ℓ = k′ + ℓ′`, `∫ e^{−|z|²/2}(H_{2p+1,k,ℓ}^{(i)}P)† H_{2q+1,k′,ℓ′}^{(j)}Q dV = 0` for `i ≠ j` and every
`p`, `q` (the integrand vanishes, `z² = (z†)² = 0`), and for `i = j` and `p ≠ q`, `n ≥ 1`. -/
theorem gaussPair_ghcOdd_eq_zero (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') (p q : ℕ) :
    gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcOdd₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcOdd₁ k' ℓ' q Q) = 0 ∧
    (p ≠ q → gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcOdd₁ k' ℓ' q Q) = 0) ∧
    (p ≠ q → gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcOdd₂ k' ℓ' q Q) = 0) := by
  have rP := rayHom_of_hsm' hP rfl
  have rQ := rayHom_of_hsm' hQ h.symm
  simp only [ghcOdd₁_eq, ghcOdd₂_eq, gaussPair_smul_left, gaussPair_smul_right]
  rw [show n + k + ℓ = n + (k + ℓ) by omega, show n + k' + ℓ' = n + (k + ℓ) by omega]
  refine ⟨?_, ?_, fun hpq => ?_, fun hpq => ?_⟩
  · rw [gaussPair_radOp_hz_hzDagger _ _ hPp hQp, smul_zero, smul_zero]
  · rw [gaussPair_radOp_hzDagger_hz _ _ hPp hQp, smul_zero, smul_zero]
  · rw [gaussPair_radOp_radOp _ _ hPp.hz hQp.hz, gaussPair_radOp_eq hn _ rP.hz rQ.hz,
      show n + n - 1 + (k + ℓ + 1 + (k + ℓ + 1)) = 2 * (n + (k + ℓ)) + 1 by omega]
    simp only [eval_mul]
    rw [integral_hTildeReal_mul _ hpq, zero_smul, smul_zero, smul_zero]
  · rw [gaussPair_radOp_radOp _ _ hPp.hzDagger hQp.hzDagger, gaussPair_radOp_eq hn _ rP.hzDagger rQ.hzDagger,
      show n + n - 1 + (k + ℓ + 1 + (k + ℓ + 1)) = 2 * (n + (k + ℓ)) + 1 by omega]
    simp only [eval_mul]
    rw [integral_hTildeReal_mul _ hpq, zero_smul, smul_zero, smul_zero]

private theorem gaussPair_sub_right {f g g' : cliffordSmoothFun (n + n)} (hf : IsPoly f) (hg : IsPoly g)
    (hg' : IsPoly g') : gaussPair f (g - g') = gaussPair f g - gaussPair f g' := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ g', gaussPair_add_right hf hg (hg'.smul _), gaussPair_smul_right, neg_one_smul,
    ← sub_eq_add_neg]

/-- `c(½|z|²)(|z|²g) = (2Xc)(½|z|²)g`. -/
private theorem radOp_hNormSq (c : ℝ[X]) (g : cliffordSmoothFun (n + n)) :
    (𝒮).radOp (c.map Complex.ofRealHom) ((𝒮).hNormSq g) = (𝒮).radOp ((C 2 * X * c).map Complex.ofRealHom) g := by
  have h : (𝒮).hNormSq g = (2 : ℂ) • (𝒮).halfNormSq g := by
    rw [DiracWeylSystem.halfNormSq, LinearMap.smul_apply, smul_smul]; norm_num
  have e : (C 2 * X * c).map Complex.ofRealHom = C (2 : ℂ) * (c.map Complex.ofRealHom * X) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_ofNat]; ring
  rw [h, map_smul, e, DiracWeylSystem.radOp_C_mul, LinearMap.smul_apply, DiracWeylSystem.radOp,
    DiracWeylSystem.radOp, map_mul, aeval_X, mul_apply_eq_comp]

/-- `|z|²(c(½|z|²)g) = (2Xc)(½|z|²)g`. -/
private theorem hNormSq_radOp (c : ℝ[X]) (g : cliffordSmoothFun (n + n)) :
    (𝒮).hNormSq ((𝒮).radOp (c.map Complex.ofRealHom) g) = (𝒮).radOp ((C 2 * X * c).map Complex.ofRealHom) g := by
  have h : (𝒮).hNormSq ((𝒮).radOp (c.map Complex.ofRealHom) g) =
      (2 : ℂ) • (𝒮).halfNormSq ((𝒮).radOp (c.map Complex.ofRealHom) g) := by
    rw [DiracWeylSystem.halfNormSq, LinearMap.smul_apply, smul_smul]; norm_num
  have e : (C 2 * X * c).map Complex.ofRealHom = C (2 : ℂ) * (X * c.map Complex.ofRealHom) := by
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, map_ofNat]; ring
  rw [h, e, DiracWeylSystem.radOp_C_mul, LinearMap.smul_apply, DiracWeylSystem.radOp_X_mul, mul_apply_eq_comp]

private theorem hz_hzDagger_eq (g : cliffordSmoothFun (n + n)) :
    (𝒮).hz ((𝒮).hzDagger g) = (𝒮).hNormSq g - (𝒮).hzDagger ((𝒮).hz g) :=
  eq_sub_of_add_eq (LinearMap.congr_fun (𝒮).hz_mul_hzDagger_add g)

private theorem hzDagger_hz_eq (g : cliffordSmoothFun (n + n)) :
    (𝒮).hzDagger ((𝒮).hz g) = (𝒮).hNormSq g - (𝒮).hz ((𝒮).hzDagger g) :=
  eq_sub_of_add_eq' (LinearMap.congr_fun (𝒮).hz_mul_hzDagger_add g)

/-- **Proposition 4.8** [BDeSDeSES08, §4.3]: for `h`-spherical monogenic polynomials `P`, `Q` of any degrees `(k, ℓ)`,
`(k′, ℓ′)` and every `p`, `q`, `∫ e^{−|z|²/2}(H_{2p+1,k,ℓ}^{(i)}P)† H_{2q+2,k′,ℓ′}^{(j)}Q dV = 0`, `i = 1, 2`,
`j = 3, 4`, `n ≥ 1`. -/
theorem gaussPair_ghcOdd_ghcEven_eq_zero (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (p q : ℕ) :
    gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₁ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
    gaussPair ((𝒮).ghcOdd₂ k ℓ p P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 := by
  have rP := rayHom_of_hsm hP
  have rQ := rayHom_of_hsm hQ
  have dP : (𝒮).hDirac P = 0 := hP.dirac
  have dP' : (𝒮).hDiracDagger P = 0 := hP.diracDagger
  have dQ : (𝒮).hDirac Q = 0 := hQ.dirac
  have dQ' : (𝒮).hDiracDagger Q = 0 := hQ.diracDagger
  have qB₃ : IsPoly (((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q) :=
    (hQp.spinEuler).add (hQp.natCast k')
  have qB₄ : IsPoly (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q) :=
    (((hQp.natCast n).sub hQp.spinEuler)).add (hQp.natCast ℓ')
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ghcOdd₁_eq, ghcEven₁_eq, gaussPair_smul_left,
      gaussPair_add_right (hPp.hz.radOp _) (hQp.hz.hzDagger.radOp _) ((qB₃.radOp _).smul _), gaussPair_smul_right,
      gaussPair_radOp_hz_hzDagger _ _ hPp hQp.hz,
      gaussPair_radOp_radOp_eq_zero hn _ _ rP.hz (rQ.B₃ k') hPp.hz qB₃
        (gaussPair_hz_eq_zero hPp dP' qB₃ (hDirac_B₃ dQ k'))]
    simp
  · rw [ghcOdd₁_eq, ghcEven₂_eq, gaussPair_smul_left,
      gaussPair_add_right (hPp.hz.radOp _) (hQp.hzDagger.hz.radOp _) ((qB₄.radOp _).smul _), gaussPair_smul_right,
      hz_hzDagger_eq, map_sub, gaussPair_sub_right (hPp.hz.radOp _) ((gaussAdj_hNormSq.1 Q hQp).radOp _)
        (hQp.hz.hzDagger.radOp _),
      gaussPair_radOp_hz_hzDagger _ _ hPp hQp.hz, radOp_hNormSq,
      gaussPair_radOp_radOp_eq_zero hn _ _ rP.hz rQ hPp.hz hQp (gaussPair_hz_eq_zero hPp dP' hQp dQ),
      gaussPair_radOp_radOp_eq_zero hn _ _ rP.hz (rQ.B₄ ℓ') hPp.hz qB₄
        (gaussPair_hz_eq_zero hPp dP' qB₄ (hDirac_B₄ dQ ℓ'))]
    simp
  · rw [ghcOdd₂_eq, ghcEven₁_eq, gaussPair_smul_left,
      gaussPair_add_right (hPp.hzDagger.radOp _) (hQp.hz.hzDagger.radOp _) ((qB₃.radOp _).smul _),
      gaussPair_smul_right, hzDagger_hz_eq, map_sub,
      gaussPair_sub_right (hPp.hzDagger.radOp _) ((gaussAdj_hNormSq.1 Q hQp).radOp _) (hQp.hzDagger.hz.radOp _),
      gaussPair_radOp_hzDagger_hz _ _ hPp hQp.hzDagger, radOp_hNormSq,
      gaussPair_radOp_radOp_eq_zero hn _ _ rP.hzDagger rQ hPp.hzDagger hQp (gaussPair_hzDagger_eq_zero hPp dP hQp dQ'),
      gaussPair_radOp_radOp_eq_zero hn _ _ rP.hzDagger (rQ.B₃ k') hPp.hzDagger qB₃
        (gaussPair_hzDagger_eq_zero hPp dP qB₃ (hDiracDagger_B₃ dQ' k'))]
    simp
  · rw [ghcOdd₂_eq, ghcEven₂_eq, gaussPair_smul_left,
      gaussPair_add_right (hPp.hzDagger.radOp _) (hQp.hzDagger.hz.radOp _) ((qB₄.radOp _).smul _),
      gaussPair_smul_right, gaussPair_radOp_hzDagger_hz _ _ hPp hQp.hzDagger,
      gaussPair_radOp_radOp_eq_zero hn _ _ rP.hzDagger (rQ.B₄ ℓ') hPp.hzDagger qB₄
        (gaussPair_hzDagger_eq_zero hPp dP qB₄ (hDiracDagger_B₄ dQ' ℓ'))]
    simp

end Odd

/-! ## Lemma 4.3, Corollary 4.5, (5), (12) -/

section Rest

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

private theorem map_gchpReal (N q : ℕ) :
    (gchpReal N q).map Complex.ofRealHom = C ((2 : ℂ) ^ q * q.factorial) * lagC ((N : ℝ) - 1) q := by
  simp [gchpReal, lagC, Polynomial.map_mul]

/-- **Lemma 4.3** [BDeSDeSES08, §4.2]: for homogeneous polynomials `P`, `Q` of degree `k + ℓ` (in particular inner
spherical monogenics, the case of the paper), (i) `H̃_{2p,k+ℓ}(r)P` is orthogonal to the generalized Clifford–Hermite
polynomial `H_{2q+2,k+ℓ}(X)Q` for `p ≤ q`, (ii) `r²K_{2p,k+ℓ}(r)P` is orthogonal to it for `p < q`, `n ≥ 1`. -/
theorem gaussPair_radOp_gchpEven_eq_zero (hn : 0 < n) {N : ℕ} (hP : (𝒮).euler P = (N : ℂ) • P) (hPp : IsPoly P)
    (hQ : (𝒮).euler Q = (N : ℂ) • Q) (hQp : IsPoly Q) {p q : ℕ} :
    (p ≤ q → gaussPair ((𝒮).radOp (hTildePoly (n + N) p) P) ((𝒮).gchpEven (n + N) (q + 1) Q) = 0) ∧
    (p < q → gaussPair ((𝒮).hNormSq ((𝒮).radOp (kTildePoly (n + N) p) P))
      ((𝒮).gchpEven (n + N) (q + 1) Q) = 0) := by
  obtain ⟨M, hM⟩ : ∃ M, n + N = M + 1 := ⟨n + N - 1, by omega⟩
  have e : n + n - 1 + (N + N) = 2 * M + 1 := by omega
  rw [DiracWeylSystem.gchpEven, ← map_hTildeReal, ← map_kTildeReal, show C ((2 : ℂ) ^ (q + 1) * (q + 1).factorial) *
    lagC (((n + N : ℕ) : ℝ) - 1) (q + 1) = (gchpReal (n + N) (q + 1)).map Complex.ofRealHom from
      (map_gchpReal _ _).symm, hNormSq_radOp]
  refine ⟨fun hpq => ?_, fun hpq => ?_⟩
  · rw [gaussPair_radOp_radOp _ _ hPp hQp, gaussPair_radOp_eq hn _ (rayHom_of_euler hP) (rayHom_of_euler hQ), e, hM]
    simp only [eval_mul]
    rw [integral_hTildeReal_mul_gchpReal M hpq, zero_smul]
  · rw [gaussPair_radOp_radOp _ _ hPp hQp, gaussPair_radOp_eq hn _ (rayHom_of_euler hP) (rayHom_of_euler hQ), e, hM]
    have h0 := integral_X_kTildeReal_mul_gchpReal M hpq
    simp only [eval_mul] at h0 ⊢
    rw [h0, zero_smul]

private theorem hzDagger_hz_radOp_apply (a : ℂ[X]) (P : cliffordSmoothFun (n + n)) :
    ((𝒮).hzDagger * (𝒮).hz * (𝒮).radOp a) P = (𝒮).radOp a ((𝒮).hzDagger ((𝒮).hz P)) := by
  rw [mul_assoc, (𝒮).hz_mul_radOp, ← mul_assoc, (𝒮).hzDagger_mul_radOp, mul_assoc]; rfl

private theorem hz_hzDagger_radOp_apply (a : ℂ[X]) (P : cliffordSmoothFun (n + n)) :
    ((𝒮).hz * (𝒮).hzDagger * (𝒮).radOp a) P = (𝒮).radOp a ((𝒮).hz ((𝒮).hzDagger P)) := by
  rw [mul_assoc, (𝒮).hzDagger_mul_radOp, ← mul_assoc, (𝒮).hz_mul_radOp, mul_assoc]; rfl

/-- `⟨K_{2p}f, K_{2q}AQ + c H̃_{2q}BQ⟩ = 0`, `p < q`. -/
private theorem gaussPair_K_even (hn : 0 < n) {N : ℕ} {f AQ BQ : cliffordSmoothFun (n + n)} (hf : RayHom f (N + 2))
    (hA : RayHom AQ (N + 2)) (hB : RayHom BQ N) (pf : IsPoly f) (pA : IsPoly AQ) (pB : IsPoly BQ) {p q : ℕ}
    (hpq : p < q) (c : ℂ) :
    gaussPair ((𝒮).radOp ((kTildeReal (n + N) p).map Complex.ofRealHom) f)
      ((𝒮).radOp ((kTildeReal (n + N) q).map Complex.ofRealHom) AQ +
        c • (𝒮).radOp ((hTildeReal (n + N) q).map Complex.ofRealHom) BQ) = 0 := by
  rw [gaussPair_add_right (pf.radOp _) (pA.radOp _) ((pB.radOp _).smul _), gaussPair_smul_right,
    gaussPair_K_K hn hf hA pf pA hpq.ne, gaussPair_K_H hn hf hB pf pB hpq, smul_zero, add_zero]

/-- **Corollary 4.5** [BDeSDeSES08, §4.2]: for `h`-spherical monogenic polynomials `P`, `Q` of degrees `(k, ℓ)`,
`(k′, ℓ′)`, `k + ℓ = k′ + ℓ′`, and `p < q`, the functions `z†z K_{2p,k+ℓ}P` and `z z† K_{2p,k+ℓ}P` are orthogonal to
(i) `z†z K_{2q,k+ℓ}Q`, (ii) `z z† K_{2q,k+ℓ}Q`, (iii) `H_{2q+2,k′,ℓ′}^{(3)}Q`, (iv) `H_{2q+2,k′,ℓ′}^{(4)}Q`, `n ≥ 1`. -/
theorem gaussPair_kTilde_even_eq_zero (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p < q) :
    ∀ A ∈ ({(𝒮).hzDagger * (𝒮).hz, (𝒮).hz * (𝒮).hzDagger} : Set (Module.End ℂ (cliffordSmoothFun (n + n)))),
      gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P)
          (((𝒮).hzDagger * (𝒮).hz * (𝒮).radOp (kTildePoly (n + k + ℓ) q)) Q) = 0 ∧
        gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P)
          (((𝒮).hz * (𝒮).hzDagger * (𝒮).radOp (kTildePoly (n + k + ℓ) q)) Q) = 0 ∧
        gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
        gaussPair ((A * (𝒮).radOp (kTildePoly (n + k + ℓ) p)) P) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 := by
  have rP := rayHom_of_hsm' hP rfl
  have rQ := rayHom_of_hsm' hQ h.symm
  have qB₃ := (hQp.spinEuler).add (hQp.natCast k')
  have qB₄ := (((hQp.natCast n).sub hQp.spinEuler)).add (hQp.natCast ℓ')
  have key : ∀ {f : cliffordSmoothFun (n + n)}, RayHom f (k + ℓ + 2) → IsPoly f →
      gaussPair ((𝒮).radOp (kTildePoly (n + k + ℓ) p) f)
          ((𝒮).radOp (kTildePoly (n + k + ℓ) q) ((𝒮).hzDagger ((𝒮).hz Q))) = 0 ∧
        gaussPair ((𝒮).radOp (kTildePoly (n + k + ℓ) p) f)
          ((𝒮).radOp (kTildePoly (n + k + ℓ) q) ((𝒮).hz ((𝒮).hzDagger Q))) = 0 ∧
        gaussPair ((𝒮).radOp (kTildePoly (n + k + ℓ) p) f) ((𝒮).ghcEven₁ k' ℓ' q Q) = 0 ∧
        gaussPair ((𝒮).radOp (kTildePoly (n + k + ℓ) p) f) ((𝒮).ghcEven₂ k' ℓ' q Q) = 0 := by
    intro f hf pf
    rw [ghcEven₁_eq, ghcEven₂_eq, ← map_kTildeReal, ← map_kTildeReal, show n + k + ℓ = n + (k + ℓ) by omega,
      show n + k' + ℓ' = n + (k + ℓ) by omega]
    exact ⟨gaussPair_K_K hn hf rQ.hz.hzDagger pf hQp.hz.hzDagger hpq.ne,
      gaussPair_K_K hn hf rQ.hzDagger.hz pf hQp.hzDagger.hz hpq.ne,
      gaussPair_K_even hn hf rQ.hz.hzDagger (rQ.B₃ k') pf hQp.hz.hzDagger qB₃ hpq _,
      gaussPair_K_even hn hf rQ.hzDagger.hz (rQ.B₄ ℓ') pf hQp.hzDagger.hz qB₄ hpq _⟩
  intro A hA
  rw [hzDagger_hz_radOp_apply, hz_hzDagger_radOp_apply]
  rcases hA with rfl | rfl
  · rw [hzDagger_hz_radOp_apply]; exact key rP.hz.hzDagger hPp.hz.hzDagger
  · rw [hz_hzDagger_radOp_apply]; exact key rP.hzDagger.hz hPp.hzDagger.hz

/-- `x† (B y) = (B x)† y` at every point for `B = β + c`, `β` being self-adjoint. -/
private theorem cliffordCoordMul_dagger_spinEuler (f g : cliffordSmoothFun (n + n)) (ξ : 𝔼) :
    cliffordCoordMul (cliffordDagger (n + n) (f ξ)) ((𝒮).spinEuler g ξ) =
      cliffordCoordMul (cliffordDagger (n + n) ((𝒮).spinEuler f ξ)) (g ξ) := by
  rw [spinEuler_apply_of_eq (coordOf_coordEquiv_symm (g ξ)).symm,
    spinEuler_apply_of_eq (coordOf_coordEquiv_symm (f ξ)).symm, cliffordDagger_coordOf_mul,
    cliffordDagger_coordOf_spinElt, coordOf_mul, coordOf_coordEquiv_symm, coordOf_coordEquiv_symm,
    cliffordCoordMul_assoc]

/-- **[BDeSDeSES08, §4.2], proof of Lemma 4.6, p. 15**: `P^{(j)†}Q^{(p)} = 0` pointwise for `βP = jP`, `βQ = pQ`,
`j ≠ p` (`I f_A f_B† I = 0` for `|A| ≠ |B|`). -/
theorem cliffordCoordMul_dagger_eq_zero_of_spinEuler {j j' : ℕ} (hP : (𝒮).spinEuler P = (j : ℂ) • P)
    (hQ : (𝒮).spinEuler Q = (j' : ℂ) • Q) (h : j ≠ j') (ξ : 𝔼) :
    cliffordCoordMul (cliffordDagger (n + n) (P ξ)) (Q ξ) = 0 := by
  have e := cliffordCoordMul_dagger_spinEuler P Q ξ
  rw [hQ, hP, cliffordSmoothFun.smul_apply, cliffordSmoothFun.smul_apply, cliffordDagger_smul, Complex.conj_natCast,
    cliffordCoordMul_smul_left, cliffordCoordMul_smul_right, ← sub_eq_zero, ← sub_smul] at e
  exact (smul_eq_zero.1 e).resolve_left (sub_ne_zero.2 (by exact_mod_cast h.symm))

/-- **(12)** [BDeSDeSES08, §4.2]: for `h`-spherical monogenic polynomials `P`, `Q` of degrees `(k, ℓ)`, `(k′, ℓ′)`,
`k + ℓ = k′ + ℓ′`, with `βQ = jQ` (`Q` with values in `𝕊ⱼ`), `∫ P†ωJ[ω]Q dσ = −i (n − 2j + ℓ′ − k′)/(k + ℓ + n)
∫ P†Q dσ`, `X J[X] = X X|`, `n ≥ 1`. -/
theorem sphere_pos_twistedPos (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {j : ℕ}
    (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) :
    spherePair P ((𝒮).pos ((𝒮).twistedPos Q)) =
      (-Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q := by
  have rP := rayHom_of_hsm' hP rfl
  have rQ := rayHom_of_hsm' hQ h.symm
  have dP : (𝒮).hDirac P = 0 := hP.dirac
  have dP' : (𝒮).hDiracDagger P = 0 := hP.diracDagger
  have hpt : (𝒮).pos ((𝒮).twistedPos Q) =
      (-Complex.I) • ((𝒮).hz ((𝒮).hzDagger Q) - (𝒮).hzDagger ((𝒮).hz Q)) := by
    have hzz := LinearMap.congr_fun (𝒮).hz_mul_hz Q
    have hzz' := LinearMap.congr_fun (𝒮).hzDagger_mul_hzDagger Q
    rw [(𝒮).pos_eq, (𝒮).twistedPos_eq]
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply, map_smul,
      map_add, LinearMap.zero_apply] at hzz hzz' ⊢
    rw [hzz, hzz']
    module
  have g1 := gaussPair_hz_hzDagger_eq hPp dP hQ hQp
  have g2 := gaussPair_hzDagger_hz_eq hPp dP' hQ hQp
  have hβ1 : ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q = ((n : ℂ) - j + ℓ') • Q := by
    rw [LinearMap.add_apply, LinearMap.sub_apply, hj, natCast_apply_eq_smul, natCast_apply_eq_smul,
      ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, ← sub_smul, ← add_smul]
  have hβ2 : ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q = ((j : ℂ) + k') • Q := by
    rw [LinearMap.add_apply, hj, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, ← add_smul]
  rw [hβ1, gaussPair_smul_right] at g1
  rw [hβ2, gaussPair_smul_right] at g2
  set c : ℂ := -Complex.I * ((n : ℂ) - 2 * j + ℓ' - k')
  have hG : gaussPair P ((𝒮).pos ((𝒮).twistedPos Q)) = (2 : ℂ) • gaussPair P (c • Q) := by
    rw [hpt, gaussPair_smul_right, gaussPair_sub_right hPp hQp.hzDagger.hz hQp.hz.hzDagger, g1, g2,
      gaussPair_smul_right, smul_smul, smul_smul, smul_smul, ← sub_smul, smul_smul]
    congr 1; ring
  have hR : RayHom ((𝒮).pos ((𝒮).twistedPos Q)) (k + ℓ + 2) := by
    rw [hpt]; exact (rQ.hzDagger.hz.sub rQ.hz.hzDagger).smul _
  have hs := sphere_eq_of_gaussPair hn rP (rQ.smul c) hR hG
  have hN : ((n + (k + ℓ) : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + (k + ℓ) ≠ 0)
  have hsm : spherePair P (c • Q) = c • spherePair P Q := by
    rw [spherePair, spherePair, ← integral_smul]
    congr 1; funext ω
    rw [cliffordSmoothFun.smul_apply, cliffordCoordMul_smul_right]
  rw [show n + k + ℓ = n + (k + ℓ) by omega, div_eq_mul_inv, mul_comm, ← smul_smul, ← hsm]
  change _ = _ • (∫ ω, _ ∂_)
  rw [hs, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rfl

/-- **(5)** [BDeSDeSES08, §4.2]: `H_{2q+2,k+ℓ}(X) = 4(−1)^{q+1}(H_{2q+2,k,ℓ}^{(3)} + H_{2q+2,k,ℓ}^{(4)}) =
4(−1)^{q+1}(|z|²K_{2q,k+ℓ} + (−1)^{q+1}½(n + k + ℓ)H̃_{2q,k+ℓ})`. -/
theorem ghcPoly_even_add_eq_gchpEven (k ℓ q : ℕ) :
    (𝒮).gchpEven (n + k + ℓ) (q + 1) (smoothOneC (n + n)) =
        (4 * (-1 : ℂ) ^ (q + 1)) • (ghcPoly₃ n k ℓ q + ghcPoly₄ n k ℓ q) ∧
      ghcPoly₃ n k ℓ q + ghcPoly₄ n k ℓ q = (𝒮).hNormSq ((𝒮).radOp (kTildePoly (n + k + ℓ) q) (smoothOneC (n + n))) +
        ((-1 : ℂ) ^ (q + 1) / 2 * (n + k + ℓ : ℕ)) • (𝒮).radOp (hTildePoly (n + k + ℓ) q) (smoothOneC (n + n)) := by
  refine ⟨?_, ?_⟩
  · rw [ghcPoly₃, ghcPoly₄, ghc_proposition_7 (𝒮) k ℓ q _, smul_smul]
    have : (4 * (-1 : ℂ) ^ (q + 1) * ((-1) ^ (q + 1) / 4)) = 1 := by
      have h1 : ((-1 : ℂ) ^ (q + 1)) * (-1) ^ (q + 1) = 1 := by rw [← mul_pow]; norm_num
      linear_combination h1
    rw [this, one_smul]
  · have e := LinearMap.congr_fun (𝒮).hz_mul_hzDagger_add ((𝒮).radOp (kTildePoly (n + k + ℓ) q) (smoothOneC (n + n)))
    simp only [ghcPoly₃, ghcPoly₄, DiracWeylSystem.ghcEven₁, DiracWeylSystem.ghcEven₂, LinearMap.add_apply,
      LinearMap.smul_apply, mul_apply_eq_comp, LinearMap.sub_apply, natCast_apply_eq_smul] at e ⊢
    rw [← e]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add]
    module

end Rest

/-! ## (11), (14), (15), (16) -/

section Sj

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

private theorem spherePair_smul_right (f g : cliffordSmoothFun (n + n)) (c : ℂ) :
    spherePair f (c • g) = c • spherePair f g := by
  rw [spherePair, spherePair, ← integral_smul]
  congr 1; funext ω
  rw [cliffordSmoothFun.smul_apply, cliffordCoordMul_smul_right]

private theorem B₃_eig {j : ℕ} (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) (k : ℕ) (a : ℂ) :
    ((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) (a • Q) = (((j : ℂ) + k) * a) • Q := by
  simp only [LinearMap.add_apply, map_smul, hj, natCast_apply_eq_smul]
  module

private theorem B₄_eig {j : ℕ} (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) (ℓ : ℕ) (a : ℂ) :
    ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler +
      (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) (a • Q) = (((n : ℂ) - j + ℓ) * a) • Q := by
  simp only [LinearMap.add_apply, LinearMap.sub_apply, map_smul, hj, natCast_apply_eq_smul]
  module

/-- **(14), (15)** [BDeSDeSES08, §4.2] and the corresponding identities of the proof of Lemma 4.6 (i), p. 14: for
`h`-spherical monogenic polynomials `P`, `Q`, `k + ℓ = k′ + ℓ′`, `Q` with values in `𝕊ⱼ` (`βQ = jQ`):
`∫ P†(n − β + ℓ)(n − β + ℓ′)Q dσ = (n − j + ℓ)(n − j + ℓ′)∫ P†Q dσ`,
`∫ P†(n − β + ℓ)ΞΞ†Q dσ = (n − j + ℓ)(n − j + ℓ′)/(k + ℓ + n) ∫ P†Q dσ`,
`∫ P†(β + k)(β + k′)Q dσ = (j + k)(j + k′)∫ P†Q dσ` and `∫ P†(β + k)Ξ†ΞQ dσ = (j + k)(j + k′)/(k + ℓ + n)∫ P†Q dσ`. -/
theorem sphere_equation_14_15 (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {j : ℕ}
    (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) :
    spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler + (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler + (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      (((n : ℂ) - j + ℓ) * ((n : ℂ) - j + ℓ')) • spherePair P Q ∧
    spherePair P ((((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler + (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        (𝒮).hz * (𝒮).hzDagger) Q) =
      (((n : ℂ) - j + ℓ) * ((n : ℂ) - j + ℓ') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q ∧
    spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
        ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) =
      (((j : ℂ) + k) * ((j : ℂ) + k')) • spherePair P Q ∧
    spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hzDagger * (𝒮).hz) Q) =
      (((j : ℂ) + k) * ((j : ℂ) + k') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q := by
  obtain ⟨_, l2, _, _⟩ := sphere_lemma_4_6 hn hP hPp hQ hQp h
  obtain ⟨l1, _, _, _⟩ := sphere_lemma_4_6 hn hP hPp hQ hQp h
  have e4 : (((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler + (ℓ : Module.End ℂ (cliffordSmoothFun (n + n)))) *
      ((n : Module.End ℂ (cliffordSmoothFun (n + n))) - (𝒮).spinEuler + (ℓ' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q =
      (((n : ℂ) - j + ℓ) * ((n : ℂ) - j + ℓ')) • Q := by
    rw [mul_apply_eq_comp, ← one_smul ℂ Q, B₄_eig hj, B₄_eig hj, one_smul, mul_one, mul_comm]
  have e3 : (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
      ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q = (((j : ℂ) + k) * ((j : ℂ) + k')) • Q := by
    rw [mul_apply_eq_comp, ← one_smul ℂ Q, B₃_eig hj, B₃_eig hj, one_smul, mul_one, mul_comm]
  have hN : ((n + k + ℓ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : n + k + ℓ ≠ 0)
  rw [e4, spherePair_smul_right] at l2
  rw [e3, spherePair_smul_right] at l1
  refine ⟨by rw [e4, spherePair_smul_right], ?_, by rw [e3, spherePair_smul_right], ?_⟩
  · rw [div_eq_mul_inv, mul_comm, ← smul_smul, l2, smul_smul, inv_mul_cancel₀ hN, one_smul]
  · rw [div_eq_mul_inv, mul_comm, ← smul_smul, l1, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- **(11)** [BDeSDeSES08, §4.2]: for an `h`-spherical monogenic `Q` of degree `(k′, ℓ′)` with values in `𝕊ⱼ`,
`∂_X(J[X]Q) = −2i(n − 2j + ℓ′ − k′)Q`, so that with `P* = i(n − 2j + ℓ′ − k′)/(k′ + ℓ′ + n) Q =
−∂_X(J[X]Q)/(2(k′ + ℓ′ + n))`, `J[X]Q = P′ + X P*` with `P′` and `P*` monogenic (the Fischer decomposition), `n ≥ 1`. -/
theorem dirac_twistedPos_fischer (hn : 0 < n) (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') {j : ℕ}
    (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) :
    (𝒮).dirac ((𝒮).twistedPos Q) = (-2 * Complex.I * ((n : ℂ) - 2 * j + ℓ' - k')) • Q ∧
      (Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((k' + ℓ' + n : ℕ) : ℂ)) • Q =
        (-1 / (2 * ((k' + ℓ' + n : ℕ) : ℂ))) • (𝒮).dirac ((𝒮).twistedPos Q) ∧
      (𝒮).twistedPos Q = ((𝒮).twistedPos Q - (𝒮).pos ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') /
          ((k' + ℓ' + n : ℕ) : ℂ)) • Q)) + (𝒮).pos ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') /
          ((k' + ℓ' + n : ℕ) : ℂ)) • Q) ∧
      (𝒮).dirac ((𝒮).twistedPos Q - (𝒮).pos ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') /
          ((k' + ℓ' + n : ℕ) : ℂ)) • Q)) = 0 ∧
      (𝒮).dirac ((Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((k' + ℓ' + n : ℕ) : ℂ)) • Q) = 0 := by
  obtain ⟨hd, -, he⟩ := hQ.dirac_euler
  have h1 : (𝒮).hEuler Q = (k' : ℂ) • Q := hQ.euler
  have h2 : (𝒮).hEulerDagger Q = (ℓ' : ℂ) • Q := hQ.eulerDagger
  have hN : ((k' + ℓ' + n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : k' + ℓ' + n ≠ 0)
  have hA : (𝒮).dirac ((𝒮).twistedPos Q) = (-2 * Complex.I * ((n : ℂ) - 2 * j + ℓ' - k')) • Q := by
    have e := LinearMap.congr_fun (𝒮).dirac_mul_twistedPos_add Q
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hd, map_zero, add_zero, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.add_apply, hj, h1, h2, natCast_apply_eq_smul] at e
    rw [e, ← Nat.cast_smul_eq_nsmul ℂ]
    simp only [← sub_smul, ← add_smul, smul_smul]
    congr 1; ring
  have hX0 : (𝒮).dirac ((𝒮).pos Q) = (-(2 * ((k' + ℓ' + n : ℕ) : ℂ))) • Q := by
    have e := LinearMap.congr_fun (𝒮).dirac_mul_pos_add_pos_mul_dirac Q
    simp only [LinearMap.add_apply, mul_apply_eq_comp, hd, map_zero, add_zero, LinearMap.sub_apply,
      LinearMap.neg_apply] at e
    rw [e, show (2 : Module.End ℂ (cliffordSmoothFun (n + n))) = ((2 : ℕ) : Module.End ℂ _) by norm_cast,
      natCast_apply_eq_smul, natCast_apply_eq_smul, he]
    simp only [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← neg_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hX : ∀ c : ℂ, (𝒮).dirac ((𝒮).pos (c • Q)) = (-(2 * ((k' + ℓ' + n : ℕ) : ℂ)) * c) • Q := fun c => by
    rw [map_smul, map_smul, hX0, smul_smul, mul_comm]
  refine ⟨hA, ?_, by abel, ?_, ?_⟩
  · rw [hA, smul_smul]; congr 1; field_simp
  · rw [map_sub, hA, hX, sub_eq_zero]
    congr 1; field_simp
  · rw [map_smul, hd, smul_zero]

end Sj

/-! ## (16) -/

section Sixteen

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

private theorem cliffordCoordMul_dagger_B₃ (f g : cliffordSmoothFun (n + n)) (k : ℕ) (ξ : 𝔼) :
    cliffordCoordMul (cliffordDagger (n + n) ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) f) ξ))
        (g ξ) =
      cliffordCoordMul (cliffordDagger (n + n) (f ξ))
        ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) g) ξ) := by
  simp only [LinearMap.add_apply, natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, cliffordSmoothFun.add_apply,
    cliffordSmoothFun.smul_apply, map_add, cliffordDagger_smul, Complex.conj_natCast, cliffordCoordMul_add_left,
    cliffordCoordMul_add_right, cliffordCoordMul_smul_left, cliffordCoordMul_smul_right,
    cliffordCoordMul_dagger_spinEuler]

/-- **(16)** [BDeSDeSES08, §4.2, proof of Proposition 4.7], p. 17, and the display before Lemma 4.6 (i) is invoked,
p. 18: for `p < q`, `∫ e^{−|z|²/2}(H_{2p+2,k,ℓ}^{(3)}P)†H_{2q+2,k′,ℓ′}^{(3)}Q dV = (−1)^{p+1}/2 [∫₀^∞ e^{−r²/2}
r^{2k+2ℓ+2n+1}H̃_{2p}K_{2q} dr ∫ P†(β + k)Ξ†ΞQ dσ + (−1)^{q+1}/2 ∫₀^∞ e^{−r²/2} r^{2k+2ℓ+2n−1}H̃_{2p}H̃_{2q} dr
∫ P†(β + k)(β + k′)Q dσ] = (−1)^{p+q}/4 ∫₀^∞ e^{−r²/2} r^{2k+2ℓ+2n−1}H̃_{2p}H̃_{2q} dr [∫ P†(β + k)(β + k′)Q dσ −
(n + k + ℓ)∫ P†(β + k)Ξ†ΞQ dσ]`, `k + ℓ = k′ + ℓ′`, `n ≥ 1`. -/
theorem gaussPair_ghcEven₁_polar (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {p q : ℕ} (hpq : p < q) :
    gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) =
        ((-1 : ℂ) ^ (p + 1) / 2) • (((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 2 * ℓ + 2 * n + 1) *
          ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (kTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ) •
            spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hzDagger * (𝒮).hz) Q) +
          ((-1 : ℂ) ^ (q + 1) / 2) • (((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
            r ^ (2 * k + 2 * ℓ + 2 * n - 1) * ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) *
              (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ) •
            spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q))) ∧
      gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) =
        ((-1 : ℂ) ^ (p + q) / 4 * ((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 2 * ℓ + 2 * n - 1) *
          ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ)) •
          (spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q) -
            ((n + k + ℓ : ℕ) : ℂ) • spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              (𝒮).hzDagger * (𝒮).hz) Q)) := by
  have rP := rayHom_of_hsm' hP rfl
  have rQ := rayHom_of_hsm' hQ h.symm
  have pB₃ : IsPoly (((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) P) :=
    (hPp.spinEuler).add (hPp.natCast k)
  have qB₃ : IsPoly (((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n)))) Q) :=
    (hQp.spinEuler).add (hQp.natCast k')
  have hconj : starRingEnd ℂ ((-1 : ℂ) ^ (p + 1) * (1 / 2)) = (-1 : ℂ) ^ (p + 1) / 2 := by
    simp only [map_mul, map_pow, map_neg, map_one, map_div₀, map_ofNat]; ring
  have hS : ∀ g : cliffordSmoothFun (n + n), ∫ ω, cliffordCoordMul (cliffordDagger (n + n)
      ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) P) ω)) (g ω) ∂sphereMeasure (n + n) =
      spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n))))) g) := fun g => by
    rw [spherePair]; congr 1; funext ω; exact cliffordCoordMul_dagger_B₃ P g k ω
  have first : gaussPair ((𝒮).ghcEven₁ k ℓ p P) ((𝒮).ghcEven₁ k' ℓ' q Q) =
      ((-1 : ℂ) ^ (p + 1) / 2) • (((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * k + 2 * ℓ + 2 * n + 1) *
          ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) * (kTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ) •
            spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) * (𝒮).hzDagger * (𝒮).hz) Q) +
          ((-1 : ℂ) ^ (q + 1) / 2) • (((∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) *
            r ^ (2 * k + 2 * ℓ + 2 * n - 1) * ((hTildeReal (n + k + ℓ) p).eval (r ^ 2 / 2) *
              (hTildeReal (n + k + ℓ) q).eval (r ^ 2 / 2)) : ℝ) : ℂ) •
            spherePair P ((((𝒮).spinEuler + (k : Module.End ℂ (cliffordSmoothFun (n + n)))) *
              ((𝒮).spinEuler + (k' : Module.End ℂ (cliffordSmoothFun (n + n))))) Q))) := by
    rw [ghcEven₁_eq, ghcEven₁_eq, show n + k' + ℓ' = n + k + ℓ by omega,
      gaussPair_expand (hPp.hz.hzDagger.radOp _) (pB₃.radOp _) (hQp.hz.hzDagger.radOp _) (qB₃.radOp _),
      show n + k + ℓ = n + (k + ℓ) by omega, gaussPair_K_K hn rP.hz.hzDagger rQ.hz.hzDagger hPp.hz.hzDagger
        hQp.hz.hzDagger hpq.ne, gaussPair_K_H hn rP.hz.hzDagger (rQ.B₃ k') hPp.hz.hzDagger qB₃ hpq,
      gaussPair_radOp_radOp _ _ pB₃ hQp.hz.hzDagger, gaussPair_radOp_radOp _ _ pB₃ qB₃,
      gaussPair_radOp_eq hn _ (rP.B₃ k) rQ.hz.hzDagger, gaussPair_radOp_eq hn _ (rP.B₃ k) (rQ.B₃ k'), hS, hS,
      show n + n - 1 + (k + ℓ + (k + ℓ + 1 + 1)) = 2 * k + 2 * ℓ + 2 * n + 1 by omega,
      show n + n - 1 + (k + ℓ + (k + ℓ)) = 2 * k + 2 * ℓ + 2 * n - 1 by omega, hconj]
    simp only [eval_mul, smul_zero, zero_add, ← Complex.coe_smul]
    rw [mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp]
    module
  refine ⟨first, ?_⟩
  obtain ⟨M, hM⟩ : ∃ M, n + k + ℓ = M + 1 := ⟨n + k + ℓ - 1, by omega⟩
  rw [first, show 2 * k + 2 * ℓ + 2 * n + 1 = 2 * M + 3 by omega, show 2 * k + 2 * ℓ + 2 * n - 1 = 2 * M + 1 by omega,
    hM, integral_hTildeReal_mul_kTildeReal_eq M hpq.le]
  push_cast
  module

end Sixteen

/-! ## `𝒥` on the sphere pairing: (9), (10), (13) -/

section J

open scoped TensorProduct

variable {P Q : cliffordSmoothFun (n + n)} {k ℓ k' ℓ' : ℕ}

variable (n) in
/-- **`𝒥` on coefficient vectors**, `𝒥[λ · 1] = 𝒥[λ] · 1` (`complexJ`), a continuous complex-linear automorphism
of `ℂ^{2^{2n}}`; `smoothJ` acts by it pointwise. -/
def coordJ : V ≃L[ℂ] V :=
  (LinearEquiv.ofInjectiveEndo ((coordEquiv (n + n)).toLinearMap ∘ₗ (complexJ n).toLinearMap ∘ₗ
    (coordEquiv (n + n)).symm.toLinearMap) ((coordEquiv (n + n)).injective.comp
      (complexJ_injective.comp (coordEquiv (n + n)).symm.injective))).toContinuousLinearEquiv

private theorem coordJ_coordOf (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)) :
    coordJ n (coordOf x) = coordOf (complexJ n x) := by
  change coordEquiv (n + n) (complexJ n ((coordEquiv (n + n)).symm (coordOf x))) = _
  rw [coordEquiv_symm_coordOf]; rfl

private theorem smoothJ_apply (g : cliffordSmoothFun (n + n)) (ξ : 𝔼) : smoothJ n g ξ = coordJ n (g ξ) := rfl

private theorem coordJ_cliffordC (a : EuclideanCliffordAlgebra (n + n)) :
    coordJ n (cliffordC (n + n) a) = cliffordC (n + n) (cliffordJ n a) := by
  rw [← one_smul ℂ (cliffordC (n + n) a), ← coordOf_tmul, coordJ_coordOf]
  change coordOf ((1 : ℂ) ⊗ₜ cliffordJ n a) = _
  rw [coordOf_tmul, one_smul]

/-- `𝒥` commutes with the Clifford conjugation `ā`. -/
private theorem cliffordConj_cliffordJ (b : EuclideanCliffordAlgebra (n + n)) :
    cliffordConj (cliffordJ n b) = cliffordJ n (cliffordConj b) := by
  induction b using CliffordAlgebra.induction with
  | algebraMap r => simp [cliffordConj_apply]
  | ι v => simp [cliffordConj_apply, cliffordJ]
  | mul a b ha hb => rw [map_mul, cliffordConj_mul, cliffordConj_mul, hb, ha, map_mul]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- **`𝒥[λ†] = 𝒥[λ]†`**. -/
theorem coordJ_cliffordDagger (w : V) :
    coordJ n (cliffordDagger (n + n) w) = cliffordDagger (n + n) (coordJ n w) := by
  obtain ⟨x, rfl⟩ := coordOf_surjective w
  induction x using TensorProduct.inductionOn with
  | tmul c b =>
    rw [coordOf_tmul, cliffordDagger_smul, cliffordDagger_cliffordC, map_smul, map_smul, coordJ_cliffordC,
      coordJ_cliffordC, cliffordDagger_smul, cliffordDagger_cliffordC, cliffordConj_cliffordJ]
  | add x y hx hy =>
    rw [show coordOf (x + y) = coordOf x + coordOf y from coordOfLinear.map_add x y, map_add, map_add, map_add,
      hx, hy, map_add]

/-- **`𝒥[λμ] = 𝒥[λ]𝒥[μ]`**. -/
theorem coordJ_cliffordCoordMul (a b : V) :
    coordJ n (cliffordCoordMul a b) = cliffordCoordMul (coordJ n a) (coordJ n b) := by
  obtain ⟨x, rfl⟩ := coordOf_surjective a
  obtain ⟨y, rfl⟩ := coordOf_surjective b
  rw [← coordOf_mul, coordJ_coordOf, map_mul, coordOf_mul, coordJ_coordOf, coordJ_coordOf]

/-- **`𝒥` on the sphere pairing**: `𝒥[∫ f†g dσ] = ∫ 𝒥[f]†𝒥[g] dσ`. -/
theorem coordJ_spherePair (f g : cliffordSmoothFun (n + n)) :
    coordJ n (spherePair f g) = spherePair (smoothJ n f) (smoothJ n g) := by
  rw [spherePair, spherePair, ← ContinuousLinearEquiv.integral_comp_comm]
  congr 1; funext ω
  rw [coordJ_cliffordCoordMul, coordJ_cliffordDagger]; rfl

private theorem complexJ_hvec (z : Fin n → ℂ) :
    complexJ n ((complexEucGens (n + n)).hvec z) = (-Complex.I) • (complexEucGens (n + n)).hvec z := by
  simp only [CliffordGens.hvec, map_sum, map_smul, complexJ_witt, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

private theorem complexJ_hvecDagger (z : Fin n → ℂ) :
    complexJ n ((complexEucGens (n + n)).hvecDagger z) = Complex.I • (complexEucGens (n + n)).hvecDagger z := by
  simp only [CliffordGens.hvecDagger, map_sum, map_smul, complexJ_wittDagger, Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _

/-- `𝒥[zF] = −i z𝒥[F]`. -/
private theorem smoothJ_hz (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((𝒮).hz g) = (-Complex.I) • (𝒮).hz (smoothJ n g) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  have hg : g ξ = coordOf ((coordEquiv (n + n)).symm (g ξ)) := (coordOf_coordEquiv_symm _).symm
  have hJg : smoothJ n g ξ = coordOf (complexJ n ((coordEquiv (n + n)).symm (g ξ))) := by
    rw [smoothJ_apply, hg, coordJ_coordOf, coordEquiv_symm_coordOf]
  rw [cliffordSmoothFun.smul_apply, smoothJ_apply, hz_apply_of_eq hg, hz_apply_of_eq hJg, coordJ_coordOf, map_mul,
    complexJ_hvec, smul_mul_assoc, coordOf_smul]

/-- `𝒥[z†F] = i z†𝒥[F]`. -/
private theorem smoothJ_hzDagger (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((𝒮).hzDagger g) = Complex.I • (𝒮).hzDagger (smoothJ n g) := by
  refine cliffordSmoothFun.ext fun ξ => ?_
  have hg : g ξ = coordOf ((coordEquiv (n + n)).symm (g ξ)) := (coordOf_coordEquiv_symm _).symm
  have hJg : smoothJ n g ξ = coordOf (complexJ n ((coordEquiv (n + n)).symm (g ξ))) := by
    rw [smoothJ_apply, hg, coordJ_coordOf, coordEquiv_symm_coordOf]
  rw [cliffordSmoothFun.smul_apply, smoothJ_apply, hzDagger_apply_of_eq hg, hzDagger_apply_of_eq hJg,
    coordJ_coordOf, map_mul, complexJ_hvecDagger, smul_mul_assoc, coordOf_smul]

/-- **`𝒥[XF] = X|𝒥[F]`**, `𝒥[X] = X|`. -/
theorem smoothJ_pos (g : cliffordSmoothFun (n + n)) : smoothJ n ((𝒮).pos g) = (𝒮).twistedPos (smoothJ n g) := by
  rw [(𝒮).pos_eq, (𝒮).twistedPos_eq, LinearMap.sub_apply, map_sub, smoothJ_hz, smoothJ_hzDagger,
    LinearMap.smul_apply, LinearMap.add_apply]
  module

/-- **`𝒥[X|F] = −X𝒥[F]`**, `𝒥[X|] = 𝒥²[X] = −X`. -/
theorem smoothJ_twistedPos (g : cliffordSmoothFun (n + n)) :
    smoothJ n ((𝒮).twistedPos g) = -(𝒮).pos (smoothJ n g) := by
  rw [(𝒮).pos_eq, (𝒮).twistedPos_eq, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, smoothJ_hz,
    smoothJ_hzDagger, LinearMap.sub_apply, smul_add, smul_smul, smul_smul]
  have h1 : -Complex.I * -Complex.I = -1 := by rw [neg_mul_neg, Complex.I_mul_I]
  have h2 : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  rw [h1, h2]
  module

private theorem spherePair_smul_left (f g : cliffordSmoothFun (n + n)) (c : ℂ) :
    spherePair (c • f) g = starRingEnd ℂ c • spherePair f g := by
  rw [spherePair, spherePair, ← integral_smul]
  congr 1; funext ω
  rw [cliffordSmoothFun.smul_apply, cliffordDagger_smul, cliffordCoordMul_smul_left]

private theorem integrable_spherePair (f g : cliffordSmoothFun (n + n)) :
    Integrable (fun ω : unitSphere (n + n) => cliffordCoordMul (cliffordDagger (n + n) (f ω)) (g ω))
      (sphereMeasure (n + n)) :=
  integrable_sphereMeasure_of_continuous (((cliffordCoordMulL (n + n)).continuous.comp
    ((cliffordDagger (n + n)).continuous.comp ((cliffordSmoothFun.contDiff f).continuous.comp
      continuous_subtype_val))).clm_apply ((cliffordSmoothFun.contDiff g).continuous.comp continuous_subtype_val))

private theorem spherePair_add_right (f g h : cliffordSmoothFun (n + n)) :
    spherePair f (g + h) = spherePair f g + spherePair f h := by
  rw [spherePair, spherePair, spherePair, ← integral_add (integrable_spherePair f g) (integrable_spherePair f h)]
  congr 1; funext ω
  rw [cliffordSmoothFun.add_apply, cliffordCoordMul_add_right]

private theorem spherePair_sub_right (f g h : cliffordSmoothFun (n + n)) :
    spherePair f (g - h) = spherePair f g - spherePair f h := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ h, spherePair_add_right, spherePair_smul_right, neg_one_smul, ← sub_eq_add_neg]

/-- `|z|² = 1` on the unit sphere. -/
private theorem spherePair_hNormSq (f g : cliffordSmoothFun (n + n)) :
    spherePair f ((𝒮).hNormSq g) = spherePair f g := by
  rw [spherePair, spherePair]
  congr 1; funext ω
  have hω : ‖(ω : 𝔼)‖ = 1 := by simp
  rw [hNormSq_apply, sum_zAt_mul_conj, hω, one_pow, Complex.ofReal_one, one_smul]

private theorem conj_I_pow_mul (j : ℕ) : starRingEnd ℂ (Complex.I ^ j) * Complex.I ^ j = 1 := by
  rw [map_pow, Complex.conj_I, ← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]

/-- **(9)** [BDeSDeSES08, §4.2, proof of Lemma 4.6 (i)], p. 13: for `P`, `Q` with values in `𝕊ⱼ`, read as
`𝒥[P] = iʲP`, `𝒥[Q] = iʲQ`, `𝒥[∫ P†ωJ[ω]Q dσ] = −∫ P†J[ω]ωQ dσ` (`𝒥[P†] = (−i)ʲP†`, `𝒥[J[ω]] = −ω`). -/
theorem coordJ_spherePair_pos_twistedPos {j : ℕ} (hJP : smoothJ n P = Complex.I ^ j • P)
    (hJQ : smoothJ n Q = Complex.I ^ j • Q) :
    coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q))) = -spherePair P ((𝒮).twistedPos ((𝒮).pos Q)) := by
  rw [coordJ_spherePair, smoothJ_pos, smoothJ_twistedPos, hJP, hJQ, map_neg, map_smul, map_smul,
    spherePair_smul_left, ← neg_one_smul ℂ, spherePair_smul_right, spherePair_smul_right, smul_smul, smul_smul,
    mul_right_comm, conj_I_pow_mul, one_mul, neg_one_smul]

/-- **(10)** [BDeSDeSES08, §4.2, proof of Lemma 4.6 (i)], p. 13: (8) rewritten with (9), for `P`, `Q` with values
in `𝕊ⱼ` (`𝒥[P] = iʲP`, `𝒥[Q] = iʲQ`): `∫ P†Ξ†ΞQ dσ = ½∫ P†Q dσ − (i/4)(∫ P†ωJ[ω]Q dσ + 𝒥[∫ P†ωJ[ω]Q dσ])`. -/
theorem spherePair_hzDagger_hz_eq {j : ℕ} (hJP : smoothJ n P = Complex.I ^ j • P)
    (hJQ : smoothJ n Q = Complex.I ^ j • Q) :
    spherePair P (((𝒮).hzDagger * (𝒮).hz) Q) = (1 / 2 : ℂ) • spherePair P Q -
      (Complex.I / 4) • (spherePair P ((𝒮).pos ((𝒮).twistedPos Q)) +
        coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q)))) := by
  rw [coordJ_spherePair_pos_twistedPos hJP hJQ, (𝒮).hzDagger_mul_hz_eq.2]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp]
  rw [spherePair_add_right, spherePair_sub_right, spherePair_smul_right, spherePair_smul_right, spherePair_smul_right,
    spherePair_hNormSq]
  module

/-- **(13)** [BDeSDeSES08, §4.2, proof of Lemma 4.6 (i)], p. 14: for `h`-spherical monogenic polynomials `P`, `Q`
of degrees `(k, ℓ)`, `(k′, ℓ′)`, `k + ℓ = k′ + ℓ′`, with values in `𝕊ⱼ` (`βQ = jQ`, `𝒥[P] = iʲP`, `𝒥[Q] = iʲQ`),
`𝒥[∫ P†ωJ[ω]Q dσ] = −i (n − 2j + ℓ′ − k′)/(k + ℓ + n) ∫ P†Q dσ`: the integral is invariant under `𝒥`. -/
theorem coordJ_sphere_pos_twistedPos (hn : 0 < n) (hP : (𝒮).IsHSphericalMonogenic P k ℓ) (hPp : IsPoly P)
    (hQ : (𝒮).IsHSphericalMonogenic Q k' ℓ') (hQp : IsPoly Q) (h : k + ℓ = k' + ℓ') {j : ℕ}
    (hj : (𝒮).spinEuler Q = (j : ℂ) • Q) (hJP : smoothJ n P = Complex.I ^ j • P)
    (hJQ : smoothJ n Q = Complex.I ^ j • Q) :
    coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q))) =
        (-Complex.I * ((n : ℂ) - 2 * j + ℓ' - k') / ((n + k + ℓ : ℕ) : ℂ)) • spherePair P Q ∧
      coordJ n (spherePair P ((𝒮).pos ((𝒮).twistedPos Q))) = spherePair P ((𝒮).pos ((𝒮).twistedPos Q)) := by
  have hS : coordJ n (spherePair P Q) = spherePair P Q := by
    rw [coordJ_spherePair, hJP, hJQ, spherePair_smul_left, spherePair_smul_right, smul_smul, conj_I_pow_mul,
      one_smul]
  rw [sphere_pos_twistedPos hn hP hPp hQ hQp h hj, map_smul, hS]
  exact ⟨rfl, rfl⟩

end J

end CliffordAnalysis
