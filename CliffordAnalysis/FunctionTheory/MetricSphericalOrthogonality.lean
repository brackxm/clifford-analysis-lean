/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.MetricSigmaIntegral
public import CliffordAnalysis.FunctionTheory.MetricAngularDirac

/-!
# Orthogonal spherical monogenics in a metric dependent setting

[BDeSS06f, §3.2.2]: spherical monogenics and `g`-spherical harmonics on the unit sphere
`S^{m−1} = {gⱼₖωʲωᵏ = 1}` (`metricSphere`), and their orthogonality for the Leray form
`L(x, dx)` (`metricSphereFormIntegral G 0 1`, in
`CliffordAnalysis/FunctionTheory/MetricSigmaIntegral.lean`):

* `IsMetricInnerSphericalMonogenicOn`, `IsMetricOuterSphericalMonogenicOn`,
  `IsMetricSphericalHarmonicOn` — the restrictions to `S^{m−1}` of solid inner and outer spherical
  monogenics and of solid `g`-spherical harmonics (Definition 3.11);
* `isMetricOuterSphericalMonogenicOn_mul` and its converse for `m ≥ 2` —
  `P_k ∈ 𝓜⁺(k) ⇔ xP_k ∈ 𝓜⁻(k)` on `S^{m−1}`;
* `metricSphereFormIntegral_conj_mul_lerayForm` — (3.5), `∫ Q†P L = ∫ (xQ)† σ P` on the sphere;
  `metricSphereFormIntegral_sigmaForm_mul_radius` — the integral over `‖x‖ = ρ` of a product of
  homogeneous functions scales with `ρ`;
* `integral_inner_outer_eq_zero`, `integral_inner_inner_eq_zero`, `integral_outer_outer_eq_zero` —
  **Theorem 3.12**: inner and outer spherical monogenics are orthogonal (`m ≥ 2`), so are inner,
  resp. outer, ones of different orders.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ClassicalAnalysis MeasureTheory Set Filter Topology
open scoped ContDiff

namespace CliffordAnalysis

variable {m : ℕ} {G : Matrix (Fin m) (Fin m) ℝ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "𝔢" => euclideanSpaceEquiv m

/-- **The unit sphere** `S^{m−1} = {ω : ‖ω‖² = gⱼₖωʲωᵏ = 1}`. -/
def metricSphere (G : Matrix (Fin m) (Fin m) ℝ) : Set (EuclideanPoint m) := {x | metricSq G x = 1}

/-- **An inner spherical monogenic** of order `k`: the restriction to `S^{m−1}` of a solid inner
spherical monogenic. -/
def IsMetricInnerSphericalMonogenicOn (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ)
    (p : EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ∃ P, IsMetricInnerSphericalMonogenic G k P ∧ ∀ x ∈ metricSphere G, p x = P x

/-- **An outer spherical monogenic** of order `k`: the restriction to `S^{m−1}` of a solid outer
spherical monogenic. -/
def IsMetricOuterSphericalMonogenicOn (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ)
    (q : EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ∃ Q, IsMetricOuterSphericalMonogenic G k Q ∧ ∀ x ∈ metricSphere G, q x = Q x

/-- **A `g`-spherical harmonic** of degree `k`: the restriction to `S^{m−1}` of a solid
`g`-spherical harmonic, a homogeneous polynomial of degree `k` annihilated by `Δ_g`. -/
def IsMetricSphericalHarmonicOn (G : Matrix (Fin m) (Fin m) ℝ) (k : ℕ)
    (h : EuclideanPoint m → EuclideanCliffordAlgebra m) : Prop :=
  ∃ S ∈ homogeneousCliffordSubmodule m k,
    (∀ x, metricLaplacian G (cliffordPolynomialRealize m S) x = 0) ∧
      ∀ x ∈ metricSphere G, h x = cliffordPolynomialRealize m S x

theorem metricNorm_eq_one {x : EuclideanPoint m} (hx : x ∈ metricSphere G) :
    metricNorm G x = 1 := by
  rw [metricNorm, show metricSq G x = 1 from hx, Real.sqrt_one]

theorem metricVector_mul_self_sphere (hG : G.PosDef) {x : EuclideanPoint m}
    (hx : x ∈ metricSphere G) : metricVector G x * metricVector G x = -1 := by
  rw [metricVector_mul_self hG, show metricSq G x = 1 from hx, map_neg, map_one]

theorem IsMetricInnerSphericalMonogenic.neg {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) :
    IsMetricInnerSphericalMonogenic G k fun x => -P x := by
  obtain ⟨R, hR, rfl, hD⟩ := hP
  refine ⟨-R, Submodule.neg_mem _ hR, by funext x; simp, fun x => ?_⟩
  have h : (fun y => -cliffordPolynomialRealize m R y) =
      fun y => (-1 : ℝ) • cliffordPolynomialRealize m R y := by funext y; simp
  rw [h]
  simp only [metricDirac]
  simp only [smoothPartial_real_smul_fun, mul_smul_comm, ← Finset.smul_sum]
  rw [show ∑ k, metricDualBasis G k * smoothPartial k (cliffordPolynomialRealize m R) x =
    metricDirac G (cliffordPolynomialRealize m R) x from rfl, hD x, smul_zero]

/-- **`P_k ∈ 𝓜⁺(k) ⇒ xP_k ∈ 𝓜⁻(k)`** on the unit sphere (Proposition 2.39 restricted). -/
theorem IsMetricInnerSphericalMonogenicOn.isMetricOuterSphericalMonogenicOn_mul (hG : G.PosDef)
    {k : ℕ} {p : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hp : IsMetricInnerSphericalMonogenicOn G k p) :
    IsMetricOuterSphericalMonogenicOn G k fun x => metricVector G x * p x := by
  obtain ⟨P, hP, hpP⟩ := hp
  refine ⟨_, (hP.isMetricOuterSphericalMonogenic hG).1, fun x hx => ?_⟩
  simp only [metricNorm_eq_one hx, one_pow, inv_one, one_smul, hpP x hx]

/-- **`xP_k ∈ 𝓜⁻(k) ⇒ P_k ∈ 𝓜⁺(k)`** on the unit sphere, for `m ≥ 2`. -/
theorem IsMetricOuterSphericalMonogenicOn.isMetricInnerSphericalMonogenicOn (hG : G.PosDef)
    (hm : 2 ≤ m) {k : ℕ} {p : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hp : IsMetricOuterSphericalMonogenicOn G k fun x => metricVector G x * p x) :
    IsMetricInnerSphericalMonogenicOn G k p := by
  obtain ⟨Q, hQ, hpQ⟩ := hp
  obtain ⟨P, hP, hPQ⟩ := hQ.exists_isMetricInnerSphericalMonogenic hG hm
  refine ⟨_, hP.neg, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := fun h => by
    have : metricSq G x = 1 := hx
    rw [h] at this; simp [metricSq] at this
  rw [(hPQ x hx0).1, metricNorm_eq_one hx, Real.one_rpow, one_smul, ← hpQ x hx, ← mul_assoc,
    metricVector_mul_self_sphere hG hx, neg_one_mul, neg_neg]

/-! ## The integrals over the unit sphere -/

theorem inv_metricFactor_mulVec_mem_metricSphere (hG : G.PosDef) (u : unitSphere m) :
    (metricFactor G)⁻¹ *ᵥ 𝔢 u ∈ metricSphere G := by
  have h := metricSq_inv_metricFactor_mulVec hG (𝔢 u)
  rw [← norm_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply] at h
  have hu : ‖(u : EuclideanSpace ℝ (Fin m))‖ = 1 := by
    simp
  rw [hu, Real.sqrt_eq_one] at h
  exact h

/-- **(3.5)**: `∫_{S^{m−1}} Q† P L(x, dx) = ∫_{S^{m−1}} (xQ)† σ(x, dx) P`. -/
theorem metricSphereFormIntegral_conj_mul_lerayForm (hG : G.PosDef)
    (Q P : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    metricSphereFormIntegral G 0 1
        (formMulLeft (fun x => cliffordConj (Q x) * P x) (lerayForm m)) =
      metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft
        (fun x => cliffordConj (metricVector G x * Q x)) (sigmaForm G)) P) := by
  rw [metricSphereFormIntegral_lerayForm hG, metricSphereFormIntegral_sigmaForm_mul_eq hG]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hx := inv_metricFactor_mulVec_mem_metricSphere hG u
  simp only [one_pow, one_smul, zero_add]
  congr 1
  have hcv : cliffordConj (metricVector G ((metricFactor G)⁻¹ *ᵥ 𝔢 u)) =
      -metricVector G ((metricFactor G)⁻¹ *ᵥ 𝔢 u) := cliffordConj_ι _
  rw [cliffordConj_mul, hcv, mul_assoc (cliffordConj (Q _)), neg_mul,
    metricVector_mul_self_sphere hG hx, neg_neg, mul_one]

/-- The integral over the unit sphere depends only on the values on the sphere. -/
theorem metricSphereFormIntegral_sigmaForm_mul_congr (hG : G.PosDef)
    {f f' g g' : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hf : ∀ x ∈ metricSphere G, f x = f' x) (hg : ∀ x ∈ metricSphere G, g x = g' x) :
    metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft f (sigmaForm G)) g) =
      metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft f' (sigmaForm G)) g') := by
  rw [metricSphereFormIntegral_sigmaForm_mul_eq hG, metricSphereFormIntegral_sigmaForm_mul_eq hG]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hx := inv_metricFactor_mulVec_mem_metricSphere hG u
  simp only [one_smul, zero_add]
  rw [hf _ hx, hg _ hx]

/-- **The integral over `‖x‖ = ρ` scales with `ρ`**: for `f`, `g` homogeneous of degrees `a`, `b`
off the origin, `∫_{‖x‖=ρ} f σ g = ρ^{m−1+a+b} ∫_{S^{m−1}} f σ g`. -/
theorem metricSphereFormIntegral_sigmaForm_mul_radius (hG : G.PosDef)
    {f g : EuclideanPoint m → EuclideanCliffordAlgebra m} {a b ρ : ℝ}
    (hf : ∀ y, y ≠ 0 → f (ρ • y) = ρ ^ a • f y) (hg : ∀ y, y ≠ 0 → g (ρ • y) = ρ ^ b • g y) :
    metricSphereFormIntegral G 0 ρ (formMulRight (formMulLeft f (sigmaForm G)) g) =
      (ρ ^ (m - 1) * ρ ^ a * ρ ^ b) •
        metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft f (sigmaForm G)) g) := by
  rw [metricSphereFormIntegral_sigmaForm_mul_eq hG, metricSphereFormIntegral_sigmaForm_mul_eq hG,
    smul_smul, mul_comm (ρ ^ (m - 1) * ρ ^ a * ρ ^ b), ← smul_smul]
  congr 1
  rw [← integral_smul (μ := sphereMeasure m) (ρ ^ (m - 1) * ρ ^ a * ρ ^ b)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have hx := inv_metricFactor_mulVec_mem_metricSphere hG u
  have hx0 : (metricFactor G)⁻¹ *ᵥ 𝔢 u ≠ 0 := fun h => by
    have : metricSq G ((metricFactor G)⁻¹ *ᵥ 𝔢 u) = 1 := hx
    rw [h] at this; simp [metricSq] at this
  simp only [zero_add, one_pow, one_smul, hf _ hx0, hg _ hx0, smul_mul_assoc, mul_smul_comm,
    smul_smul, map_smul]
  congr 1
  ring

/-- The integral of `φ L` over the unit sphere depends only on the values on the sphere. -/
theorem metricSphereFormIntegral_lerayForm_congr (hG : G.PosDef)
    {φ φ' : EuclideanPoint m → EuclideanCliffordAlgebra m} (h : ∀ x ∈ metricSphere G, φ x = φ' x) :
    metricSphereFormIntegral G 0 1 (formMulLeft φ (lerayForm m)) =
      metricSphereFormIntegral G 0 1 (formMulLeft φ' (lerayForm m)) := by
  rw [metricSphereFormIntegral_lerayForm hG, metricSphereFormIntegral_lerayForm hG]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  dsimp only
  rw [h _ (inv_metricFactor_mulVec_mem_metricSphere hG u)]

theorem two_rpow_ne_one {e : ℝ} (he : e ≠ 0) : (2 : ℝ) ^ e ≠ 1 := by
  rcases lt_or_gt_of_ne he with h | h
  · exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) h).ne
  · exact (Real.one_lt_rpow (by norm_num) h).ne'

/-- **The radius independence**, the core of Theorem 3.12: for `f` right and `g` left monogenic
in `ℝᵐ ∖ {0}`, homogeneous of degrees `a`, `b` with `m − 1 + a + b ≠ 0`,
`∫_{S^{m−1}} f σ g = ∫_{‖x‖=ρ} f σ g = ρ^{m−1+a+b} ∫_{S^{m−1}} f σ g` forces the integral to
vanish. -/
theorem metricSphereFormIntegral_sigmaForm_mul_eq_zero_of_homogeneous (hm : 0 < m)
    (hG : G.PosDef) {f g : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hfC : CliffordContDiffOn 1 f {0}ᶜ) (hgC : CliffordContDiffOn 1 g {0}ᶜ)
    (hfr : ∀ x, x ≠ 0 → metricRightDirac G f x = 0) (hgl : ∀ x, x ≠ 0 → metricDirac G g x = 0)
    {a b : ℝ} (hf : ∀ ρ : ℝ, 0 < ρ → ∀ y, y ≠ 0 → f (ρ • y) = ρ ^ a • f y)
    (hg : ∀ ρ : ℝ, 0 < ρ → ∀ y, y ≠ 0 → g (ρ • y) = ρ ^ b • g y)
    (hab : (m : ℝ) - 1 + a + b ≠ 0) :
    metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft f (sigmaForm G)) g) = 0 := by
  have hsub : ∀ x, √(metricSq G (x - 0)) ∈ Icc (1 : ℝ) 2 → x ∈ ({0}ᶜ : Set (EuclideanPoint m)) :=
    fun x hx h0 => by
      have h0' : x = 0 := h0
      rw [h0', sub_zero, metricSq, zero_dotProduct, Real.sqrt_zero] at hx
      exact absurd hx.1 (by norm_num)
  have h1 := metricSphereFormIntegral_sigmaForm_mul_eq_of_annulus hm hG 0 one_pos one_lt_two
    isOpen_compl_singleton hsub hfC hgC (fun x hx => hfr x hx) (fun x hx => hgl x hx)
  rw [metricSphereFormIntegral_sigmaForm_mul_radius hG (hf 2 two_pos) (hg 2 two_pos)] at h1
  have he : (2 : ℝ) ^ (m - 1) * 2 ^ a * 2 ^ b = 2 ^ ((m : ℝ) - 1 + a + b) := by
    rw [Real.rpow_add two_pos, Real.rpow_add two_pos, ← Real.rpow_natCast]
    congr 3
    rw [Nat.cast_sub hm, Nat.cast_one]
  rw [he] at h1
  have h2 : ((2 : ℝ) ^ ((m : ℝ) - 1 + a + b) - 1) •
      metricSphereFormIntegral G 0 1 (formMulRight (formMulLeft f (sigmaForm G)) g) = 0 := by
    rw [sub_smul, one_smul, h1, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 (two_rpow_ne_one hab))

theorem IsMetricOuterSphericalMonogenic.cliffordContDiffOn {k : ℕ}
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : IsMetricOuterSphericalMonogenic G k Q) :
    CliffordContDiffOn 1 Q {0}ᶜ :=
  (hQ.1 : ContDiffOn ℝ ∞ (cliffordCoordinates Q) {0}ᶜ).of_le (by exact_mod_cast le_top)

theorem IsMetricInnerSphericalMonogenic.metricDirac_eq_zero {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m} (hP : IsMetricInnerSphericalMonogenic G k P)
    (x : EuclideanPoint m) : metricDirac G P x = 0 := by
  obtain ⟨_, _, _, h⟩ := hP
  exact h x

theorem IsMetricOuterSphericalMonogenic.conj {k : ℕ}
    {Q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hQ : IsMetricOuterSphericalMonogenic G k Q) :
    CliffordContDiffOn 1 (fun x => cliffordConj (Q x)) {0}ᶜ ∧
      ∀ x, x ≠ 0 → metricRightDirac G (fun x => cliffordConj (Q x)) x = 0 := by
  have h := MetricMonogenicOn.metricRightMonogenicOn_cliffordConj (G := G) isOpen_compl_singleton
    (⟨hQ.cliffordContDiffOn, fun x hx => hQ.2.1 x hx⟩ : MetricMonogenicOn G Q {0}ᶜ)
  exact ⟨h.1, fun x hx => h.2 x hx⟩

theorem IsMetricInnerSphericalMonogenic.conj {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hP : IsMetricInnerSphericalMonogenic G k P) :
    CliffordContDiffOn 1 (fun x => cliffordConj (P x)) Set.univ ∧
      ∀ x, metricRightDirac G (fun x => cliffordConj (P x)) x = 0 := by
  have hs : CliffordContDiffOn 1 P Set.univ :=
    ((hP.cliffordSmooth : ContDiff ℝ ∞ _).of_le (by exact_mod_cast le_top)).contDiffOn
  have h := MetricMonogenicOn.metricRightMonogenicOn_cliffordConj (G := G) isOpen_univ
    (⟨hs, fun x _ => hP.metricDirac_eq_zero x⟩ : MetricMonogenicOn G P Set.univ)
  exact ⟨h.1, fun x => h.2 x (Set.mem_univ x)⟩

theorem IsMetricInnerSphericalMonogenic.cliffordContDiffOn {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m} (hP : IsMetricInnerSphericalMonogenic G k P)
    (Ω : Set (EuclideanPoint m)) : CliffordContDiffOn 1 P Ω :=
  ((hP.cliffordSmooth : ContDiff ℝ ∞ _).of_le (by exact_mod_cast le_top)).contDiffOn

theorem IsMetricInnerSphericalMonogenic.homogeneous_rpow {k : ℕ}
    {P : EuclideanPoint m → EuclideanCliffordAlgebra m} (hP : IsMetricInnerSphericalMonogenic G k P)
    (ρ : ℝ) (y : EuclideanPoint m) : P (ρ • y) = ρ ^ (k : ℝ) • P y := by
  rw [hP.homogeneous, Real.rpow_natCast]

/-! ## Dimensions `0` and `1` -/

/-- In dimension `0` the unit sphere is empty, and so is every integral over it. -/
theorem metricSphereFormIntegral_dim_zero (G : Matrix (Fin 0) (Fin 0) ℝ) (c : EuclideanPoint 0)
    (R : ℝ) (F : CliffordForm 0) : metricSphereFormIntegral G c R F = 0 := by
  have : IsEmpty (unitSphere 0) := ⟨fun u => by
    have hu : ‖(u : EuclideanSpace ℝ (Fin 0))‖ = 1 := by simp
    rw [Subsingleton.elim (u : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at hu
    exact zero_ne_one hu⟩
  rw [metricSphereFormIntegral, integral_of_isEmpty, smul_zero]

/-- **In dimension `1` a monogenic function homogeneous of a non-zero degree vanishes**: by
`∂f = e¹∂ₓ₁f = 0`, `∂ₓ₁f = 0`, so `E f = x¹∂ₓ₁f = 0` while `E f = λf`. -/
theorem eq_zero_of_metricDirac_of_homogeneous_one {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.PosDef)
    {f : EuclideanPoint 1 → EuclideanCliffordAlgebra 1} {x : EuclideanPoint 1} {lam : ℝ}
    (hlam : lam ≠ 0) (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (hD : metricDirac G f x = 0) (hhom : ∀ t : ℝ, 0 < t → f (t • x) = t ^ lam • f x) :
    f x = 0 := by
  have hE := smoothEuler_eq_smul_of_homogeneous hhom hf
  have hpos : 0 < G⁻¹ 0 0 := hG.inv.diag_pos
  have h0 : smoothPartial 0 f x = 0 := by
    have hd : metricDualBasis G 0 * smoothPartial 0 f x = 0 := by
      simpa [metricDirac] using hD
    have h2 : (metricDualBasis G 0 * metricDualBasis G 0) * smoothPartial 0 f x = 0 := by
      rw [mul_assoc, hd, mul_zero]
    have h3 : metricDualBasis G 0 * metricDualBasis G 0 =
        algebraMap ℝ (EuclideanCliffordAlgebra 1) (-G⁻¹ 0 0) := by
      have hsq' := metricDualBasis_mul_add hG 0 0
      have h4 : metricDualBasis G 0 * metricDualBasis G 0 = (2 : ℝ)⁻¹ •
          (metricDualBasis G 0 * metricDualBasis G 0 +
            metricDualBasis G 0 * metricDualBasis G 0) := by
        rw [← two_smul ℝ, smul_smul]; norm_num
      rw [h4, hsq', Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, smul_smul]
      congr 1; ring
    rw [h3, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h2
    exact (smul_eq_zero.1 h2).resolve_left (neg_ne_zero.2 hpos.ne')
  have hE0 : smoothEuler f x = 0 := by
    simp [smoothEuler, h0]
  rw [hE0] at hE
  exact (smul_eq_zero.1 hE.symm).resolve_left hlam

theorem IsMetricOuterSphericalMonogenic.eq_zero_one {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.PosDef)
    {k : ℕ} (hk : k ≠ 0) {Q : EuclideanPoint 1 → EuclideanCliffordAlgebra 1}
    (hQ : IsMetricOuterSphericalMonogenic G k Q) {x : EuclideanPoint 1} (hx : x ≠ 0) : Q x = 0 := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates Q) x :=
    ((hQ.cliffordContDiffOn.differentiableOn one_ne_zero) x hx).differentiableAt
      (isOpen_compl_singleton.mem_nhds hx)
  refine eq_zero_of_metricDirac_of_homogeneous_one hG (lam := -((k : ℝ) + ((1 : ℕ) : ℝ) - 1)) ?_ hd
    (hQ.2.1 x hx) fun t ht => hQ.2.2 t ht x hx
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simpa using this

theorem IsMetricInnerSphericalMonogenic.eq_zero_one {G : Matrix (Fin 1) (Fin 1) ℝ} (hG : G.PosDef)
    {k : ℕ} (hk : k ≠ 0) {P : EuclideanPoint 1 → EuclideanCliffordAlgebra 1}
    (hP : IsMetricInnerSphericalMonogenic G k P) (x : EuclideanPoint 1) : P x = 0 := by
  have hd : DifferentiableAt ℝ (cliffordCoordinates P) x :=
    ((hP.cliffordSmooth : ContDiff ℝ ∞ _).differentiable (by simp)) x
  exact eq_zero_of_metricDirac_of_homogeneous_one hG (lam := k) (by exact_mod_cast hk) hd
    (hP.metricDirac_eq_zero x) fun t _ => hP.homogeneous_rpow t x

/-- An integral of `φ L` over the unit sphere vanishes when `φ` vanishes on it. -/
theorem metricSphereFormIntegral_lerayForm_eq_zero (hG : G.PosDef)
    {φ : EuclideanPoint m → EuclideanCliffordAlgebra m} (h : ∀ x ∈ metricSphere G, φ x = 0) :
    metricSphereFormIntegral G 0 1 (formMulLeft φ (lerayForm m)) = 0 := by
  rw [metricSphereFormIntegral_lerayForm_congr hG (φ' := fun _ => 0) h,
    metricSphereFormIntegral_lerayForm hG]
  simp

theorem ne_zero_of_mem_metricSphere {x : EuclideanPoint m} (hx : x ∈ metricSphere G) : x ≠ 0 :=
  fun h => by
    have : metricSq G x = 1 := hx
    rw [h] at this; simp [metricSq] at this

/-- **Theorem 3.12 (ii)**: inner spherical monogenics of different orders are orthogonal,
`∫_{S^{m−1}} P_t† P_k L(x, dx) = 0` for `t ≠ k`. -/
theorem integral_inner_inner_eq_zero (hG : G.PosDef) {t k : ℕ} (htk : t ≠ k)
    {p q : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hp : IsMetricInnerSphericalMonogenicOn G t p) (hq : IsMetricInnerSphericalMonogenicOn G k q) :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (p x) * q x) (lerayForm m)) = 0 := by
  rcases Nat.eq_zero_or_pos m with h0 | hm
  · subst h0; exact metricSphereFormIntegral_dim_zero _ _ _ _
  obtain ⟨P, hP, hpP⟩ := hp
  obtain ⟨Q, hQ, hqQ⟩ := hq
  have hQt := (hP.isMetricOuterSphericalMonogenic hG).1
  rw [metricSphereFormIntegral_lerayForm_congr hG (φ' := fun x => cliffordConj (P x) * Q x)
    fun x hx => by rw [hpP x hx, hqQ x hx], metricSphereFormIntegral_conj_mul_lerayForm hG,
    metricSphereFormIntegral_sigmaForm_mul_congr hG (f' := fun x => cliffordConj
      ((metricNorm G x ^ (2 * t + m))⁻¹ • (metricVector G x * P x)))
      (g' := Q) (fun x hx => by simp [metricNorm_eq_one hx]) fun x _ => rfl]
  obtain ⟨hc, hr⟩ := hQt.conj
  refine metricSphereFormIntegral_sigmaForm_mul_eq_zero_of_homogeneous hm hG hc
    (hQ.cliffordContDiffOn _) hr (fun x _ => hQ.metricDirac_eq_zero x) (a := -((t : ℝ) + m - 1))
    (b := k)
    (fun ρ hρ y hy => by
      have := hQt.2.2 ρ hρ y hy
      simp only at this ⊢
      rw [this, map_smul]) (fun ρ _ y _ => hQ.homogeneous_rpow ρ y) ?_
  intro h
  apply htk
  have : (k : ℝ) = t := by linarith
  exact_mod_cast this.symm

theorem integral_outer_inner_eq_zero_of_two_le (hm : 2 ≤ m) (hG : G.PosDef) {t k : ℕ}
    {q p : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hq : IsMetricOuterSphericalMonogenicOn G t q) (hp : IsMetricInnerSphericalMonogenicOn G k p) :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (q x) * p x) (lerayForm m)) = 0 := by
  obtain ⟨Q, hQ, hqQ⟩ := hq
  obtain ⟨P, hP, hpP⟩ := hp
  obtain ⟨Pt, hPt, hPtQ⟩ := hQ.exists_isMetricInnerSphericalMonogenic hG hm
  rw [metricSphereFormIntegral_lerayForm_congr hG (φ' := fun x => cliffordConj (Q x) * P x)
    fun x hx => by rw [hqQ x hx, hpP x hx], metricSphereFormIntegral_conj_mul_lerayForm hG,
    metricSphereFormIntegral_sigmaForm_mul_congr hG (f' := fun x => cliffordConj (Pt x))
      (g' := P) (fun x hx => ?_) fun x _ => rfl]
  · obtain ⟨hc, hr⟩ := hPt.conj
    refine metricSphereFormIntegral_sigmaForm_mul_eq_zero_of_homogeneous (by omega) hG
      (hc.mono (Set.subset_univ _)) (hP.cliffordContDiffOn _) (fun x _ => hr x)
      (fun x _ => hP.metricDirac_eq_zero x) (a := t) (b := k)
      (fun ρ _ y _ => by rw [hPt.homogeneous_rpow ρ y, map_smul])
      (fun ρ _ y _ => hP.homogeneous_rpow ρ y) ?_
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact ne_of_gt (by linarith)
  · have hx0 : x ≠ 0 := fun h => by
      have : metricSq G x = 1 := hx
      rw [h] at this; simp [metricSq] at this
    rw [(hPtQ x hx0).1, metricNorm_eq_one hx, Real.one_rpow, one_smul]

theorem integral_outer_outer_eq_zero_of_two_le (hm : 2 ≤ m) (hG : G.PosDef) {t k : ℕ} (htk : t ≠ k)
    {q q' : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hq : IsMetricOuterSphericalMonogenicOn G t q)
    (hq' : IsMetricOuterSphericalMonogenicOn G k q') :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (q x) * q' x) (lerayForm m)) = 0 := by
  obtain ⟨Q, hQ, hqQ⟩ := hq
  obtain ⟨Q', hQ', hqQ'⟩ := hq'
  obtain ⟨Pt, hPt, hPtQ⟩ := hQ.exists_isMetricInnerSphericalMonogenic hG hm
  rw [metricSphereFormIntegral_lerayForm_congr hG (φ' := fun x => cliffordConj (Q x) * Q' x)
    fun x hx => by rw [hqQ x hx, hqQ' x hx], metricSphereFormIntegral_conj_mul_lerayForm hG,
    metricSphereFormIntegral_sigmaForm_mul_congr hG (f' := fun x => cliffordConj (Pt x))
      (g' := Q') (fun x hx => ?_) fun x _ => rfl]
  · obtain ⟨hc, hr⟩ := hPt.conj
    refine metricSphereFormIntegral_sigmaForm_mul_eq_zero_of_homogeneous (by omega) hG
      (hc.mono (Set.subset_univ _)) hQ'.cliffordContDiffOn (fun x _ => hr x) hQ'.2.1
      (a := t) (b := -((k : ℝ) + m - 1))
      (fun ρ _ y _ => by rw [hPt.homogeneous_rpow ρ y, map_smul])
      (fun ρ hρ y hy => hQ'.2.2 ρ hρ y hy) ?_
    intro h
    apply htk
    have : (t : ℝ) = k := by linarith
    exact_mod_cast this
  · have hx0 : x ≠ 0 := fun h => by
      have : metricSq G x = 1 := hx
      rw [h] at this; simp [metricSq] at this
    rw [(hPtQ x hx0).1, metricNorm_eq_one hx, Real.one_rpow, one_smul]

/-- **Theorem 3.12 (i)**: inner and outer spherical monogenics are orthogonal,
`∫_{S^{m−1}} Q_t† P_k L(x, dx) = 0`, unless `m = 1` and `t = k = 0` (see
`integral_outer_inner_printed_false`). -/
theorem integral_outer_inner_eq_zero (hG : G.PosDef) {t k : ℕ} (h : t + k + m ≠ 1)
    {q p : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hq : IsMetricOuterSphericalMonogenicOn G t q) (hp : IsMetricInnerSphericalMonogenicOn G k p) :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (q x) * p x) (lerayForm m)) = 0 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rcases Nat.lt_or_ge m 1 with h0 | h1
    · obtain rfl : m = 0 := by omega
      exact metricSphereFormIntegral_dim_zero _ _ _ _
    obtain rfl : m = 1 := by omega
    obtain ⟨Q, hQ, hqQ⟩ := hq
    obtain ⟨P, hP, hpP⟩ := hp
    refine metricSphereFormIntegral_lerayForm_eq_zero hG fun x hx => ?_
    rcases Nat.eq_zero_or_pos t with ht | ht
    · rw [hpP x hx, hP.eq_zero_one hG (by omega) x, mul_zero]
    · rw [hqQ x hx, hQ.eq_zero_one hG ht.ne' (ne_zero_of_mem_metricSphere hx), map_zero,
        zero_mul]
  · exact integral_outer_inner_eq_zero_of_two_le hm hG hq hp

/-- **Theorem 3.12 (iii)**: outer spherical monogenics of different orders are orthogonal,
`∫_{S^{m−1}} Q_t† Q_k L(x, dx) = 0` for `t ≠ k`. -/
theorem integral_outer_outer_eq_zero (hG : G.PosDef) {t k : ℕ} (htk : t ≠ k)
    {q q' : EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hq : IsMetricOuterSphericalMonogenicOn G t q)
    (hq' : IsMetricOuterSphericalMonogenicOn G k q') :
    metricSphereFormIntegral G 0 1
      (formMulLeft (fun x => cliffordConj (q x) * q' x) (lerayForm m)) = 0 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · rcases Nat.lt_or_ge m 1 with h0 | h1
    · obtain rfl : m = 0 := by omega
      exact metricSphereFormIntegral_dim_zero _ _ _ _
    obtain rfl : m = 1 := by omega
    obtain ⟨Q, hQ, hqQ⟩ := hq
    obtain ⟨Q', hQ', hqQ'⟩ := hq'
    refine metricSphereFormIntegral_lerayForm_eq_zero hG fun x hx => ?_
    rcases Nat.eq_zero_or_pos t with ht | ht
    · rw [hqQ' x hx, hQ'.eq_zero_one hG (by omega) (ne_zero_of_mem_metricSphere hx), mul_zero]
    · rw [hqQ x hx, hQ.eq_zero_one hG ht.ne' (ne_zero_of_mem_metricSphere hx), map_zero,
        zero_mul]
  · exact integral_outer_outer_eq_zero_of_two_le hm hG htk hq hq'

/-- **Theorem 3.12 (i) as printed fails for `m = 1`**: on `ℝ¹` with `g₁₁ = 1`, `Q ≡ 1` is a solid
outer and `P ≡ 1` a solid inner spherical monogenic of order `0`, and
`∫_{S⁰} Q† P L = 2 ≠ 0`. -/
theorem integral_outer_inner_printed_false :
    ¬ ∀ (G : Matrix (Fin 1) (Fin 1) ℝ), G.PosDef → ∀ (t k : ℕ)
      (q p : EuclideanPoint 1 → EuclideanCliffordAlgebra 1),
      IsMetricOuterSphericalMonogenicOn G t q → IsMetricInnerSphericalMonogenicOn G k p →
      metricSphereFormIntegral G 0 1
        (formMulLeft (fun x => cliffordConj (q x) * p x) (lerayForm 1)) = 0 := by
  intro h
  have hG : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have hQ : IsMetricOuterSphericalMonogenicOn 1 0 (fun _ => (1 : EuclideanCliffordAlgebra 1)) :=
    ⟨fun _ => 1, ⟨contDiffOn_const, fun x _ => by simp [metricDirac, smoothPartial_const],
      fun t _ y _ => by simp⟩, fun _ _ => rfl⟩
  have hP : IsMetricInnerSphericalMonogenicOn 1 0 (fun _ => (1 : EuclideanCliffordAlgebra 1)) :=
    ⟨fun _ => 1, ⟨CliffordPolynomial.ofClifford 1, CliffordPolynomial.ofClifford_mem_degree_zero 1,
      by funext x; rw [cliffordPolynomialRealize_ofClifford_one],
      fun x => by simp [metricDirac, smoothPartial_const]⟩, fun _ _ => rfl⟩
  have h0 := h 1 hG 0 0 _ _ hQ hP
  simp only [cliffordConj_one, mul_one] at h0
  rw [metricSphereFormIntegral_lerayForm_one hG] at h0
  have hpos := sphereMeasure_real_univ_pos (n := 1) one_pos
  have h1 : (euclideanCliffordCoordinateEquiv 1 1) ≠ 0 :=
    euclideanCliffordCoordinateEquiv_one_ne_zero
  rcases smul_eq_zero.1 h0 with h2 | h2
  · rw [Matrix.det_one, Real.sqrt_one, div_one] at h2; exact hpos.ne' h2
  · exact h1 h2

end CliffordAnalysis
