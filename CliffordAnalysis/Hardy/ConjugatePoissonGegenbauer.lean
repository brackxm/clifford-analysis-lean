/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.ConjugatePoissonBall
public import CliffordAnalysis.FunctionTheory.SphericalConjugatePotential
public import ClassicalAnalysis.PotentialTheory.ConjugatePoissonGegenbauer

/-!
# The Gegenbauer series of the Poisson and conjugate Poisson kernels of the ball

[BVA93, §§1, 4–5]: for `x = rξ`, `ξ, y ∈ S^{m−1}`, `t = ⟨ξ, y⟩`, `0 ≤ r < 1`,

* `P_m(x, y) = (1 − |x|²)/|x − y|ᵐ = ∑_k (2k + m − 2)/(m − 2) C_k^{(m−2)/2}(t) rᵏ`, `m ≥ 3`
  (`hasSum_poisson_gegenbauer_ball`);
* for `g(x) = G(|x|², ⟨x, η⟩)`, `−Γ g = ∂₂G · x ∧ η` (`neg_smoothAngular_comp_normSq_inner`),
  whence `Γ C_k^{(m−2)/2}(⟨x, η⟩/|x|) = −(m − 2) C_{k−1}^{m/2}(t) ξ ∧ η`
  (`smoothAngular_gegenbauer_inner`) and `Γ P_m(x, y) = −m(1 − |x|²)/|y − x|^{m+2} x ∧ y`
  (`smoothAngular_poisson`), with its Gegenbauer series (`hasSum_smoothAngular_poisson`);
* `1/|sx − y|^{m+2} = ∑_k C_k^{(m+2)/2}(t) rᵏsᵏ` (`hasSum_inv_norm_smul_sub_gegenbauer`) and the
  conjugate Poisson kernel `Q_m(x, y)` as the series
  `m ∑_k C_k^{(m+2)/2}(t) rᵏ[1/(k + m − 1) − r²/(k + m + 1)] x ∧ y =
  ∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t) x ∧ y` (`hasSum_ballConjPoisson_gegenbauer`), through
  its closed form (`ballConjPoisson_eq`).

The paper's own statements: `Literature/BrackxVanAcker1993ConjugatePoisson.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)
local notation "𝔞" => algebraMap ℝ (EuclideanCliffordAlgebra m)

/-! ## Unit vectors -/

/-- `|⟨ξ, y⟩| ≤ 1` for unit vectors. -/
private theorem abs_sum_mul_le_one {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) : |∑ i, ξ i * y i| ≤ 1 := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ξ y
  rw [show ∑ i, ξ i ^ 2 = euclideanNormSq ξ from rfl, show ∑ i, y i ^ 2 = euclideanNormSq y from rfl,
    hξ, hy, mul_one] at hcs
  exact (sq_le_one_iff_abs_le_one _).1 hcs

/-- `|rξ − y|² = A(r, t)` for unit vectors `ξ`, `y`, `t = ⟨ξ, y⟩`. -/
private theorem euclideanNormSq_smul_sub_unit {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) (r : ℝ) :
    euclideanNormSq (r • ξ - y) = conjPoissonA r (∑ i, ξ i * y i) := by
  rw [euclideanNormSq_smul_sub_eq_conjPoissonA hy (r := 1) (t := ∑ i, ξ i * y i) (by rw [hξ]; ring)
    (by ring) r, one_mul]

/-- `|z|ᵏ = (|z|²)^{k/2}`. -/
private theorem euclideanNorm_pow_eq_rpow (z : EuclideanPoint m) (k : ℕ) :
    euclideanNorm z ^ k = euclideanNormSq z ^ ((k : ℝ) / 2) := by
  have h0 : 0 ≤ euclideanNormSq z := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  ring_nf

/-- `|rξ − y|ᵏ = A(r, t)^{k/2}`. -/
private theorem euclideanNorm_smul_sub_unit_pow {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) (r : ℝ) (k : ℕ) :
    euclideanNorm (r • ξ - y) ^ k = conjPoissonA r (∑ i, ξ i * y i) ^ ((k : ℝ) / 2) := by
  rw [euclideanNorm_pow_eq_rpow, euclideanNormSq_smul_sub_unit hξ hy]

/-- `|rξ|² = r²` for a unit vector `ξ`. -/
private theorem euclideanNormSq_smul_unit {ξ : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1) (r : ℝ) :
    euclideanNormSq (r • ξ) = r ^ 2 := by
  rw [euclideanNormSq_smul, hξ, mul_one]

/-! ## §1: the Poisson kernel -/

/-- **[BVA93, §1]**: `P_m(rξ, y) = (1 − r²)/|rξ − y|ᵐ = ∑_k (2k + m − 2)/(m − 2) C_k^{(m−2)/2}(t) rᵏ`,
`t = ⟨ξ, y⟩`, `m ≥ 3`, `0 ≤ r < 1`. -/
theorem hasSum_poisson_gegenbauer_ball (hm : 3 ≤ m) {ξ y : EuclideanPoint m}
    (hξ : euclideanNormSq ξ = 1) (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m - 2) / (m - 2) *
        (gegenbauerPolynomial (((m : ℝ) - 2) / 2) k).eval (∑ i, ξ i * y i) * r ^ k)
      ((1 - euclideanNormSq (r • ξ)) / euclideanNorm (r • ξ - y) ^ m) := by
  rw [euclideanNormSq_smul_unit hξ, euclideanNorm_smul_sub_unit_pow hξ hy]
  exact hasSum_poisson_gegenbauer hm (abs_sum_mul_le_one hξ hy)
    (by rw [abs_of_nonneg hr0]; exact hr)

/-! ## §4: `Γ` on functions of `|x|²` and `⟨x, η⟩` -/

/-- The derivative of `x ↦ (|x|², ⟨x, η⟩)`: `v ↦ (2⟨x, v⟩, ⟨v, η⟩)`. -/
theorem hasFDerivAt_normSq_inner (x η : EuclideanPoint m) :
    HasFDerivAt (fun z : EuclideanPoint m => (euclideanNormSq z, ∑ i, z i * η i))
      ((∑ i, (2 • x i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin m => ℝ) i).prod
        (∑ i, η i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i)) x := by
  have h1 : HasFDerivAt (fun z : EuclideanPoint m => euclideanNormSq z)
      (∑ i, (2 • x i ^ (2 - 1)) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin m => ℝ) i) x :=
    HasFDerivAt.fun_sum (A := fun i (y : EuclideanPoint m) => y i ^ 2) (u := Finset.univ)
      fun i _ => (hasFDerivAt_apply i x).pow 2
  have h2 : HasFDerivAt (fun z : EuclideanPoint m => ∑ i, z i * η i)
      (∑ i, η i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) i) x :=
    HasFDerivAt.fun_sum (A := fun i (y : EuclideanPoint m) => y i * η i) (u := Finset.univ)
      fun i _ => (hasFDerivAt_apply i x).mul_const (η i)
  exact h1.prodMk h2

/-- The gradient of `G(|x|², ⟨x, η⟩)` is `2∂₁G x + ∂₂G η`. -/
theorem coordGradient_comp_normSq_inner {G : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ}
    {x η : EuclideanPoint m} (hG : HasFDerivAt G L (euclideanNormSq x, ∑ i, x i * η i)) :
    coordGradient (fun z => G (euclideanNormSq z, ∑ i, z i * η i)) x =
      (2 * L (1, 0)) • x + L (0, 1) • η := by
  have hc := hG.comp x (hasFDerivAt_normSq_inner x η)
  funext i
  rw [coordGradient, show (fun z => G (euclideanNormSq z, ∑ i, z i * η i)) =
    G ∘ fun z : EuclideanPoint m => (euclideanNormSq z, ∑ i, z i * η i) from rfl, hc.fderiv]
  have hv : ∀ a b : ℝ, L (a, b) = a * L (1, 0) + b * L (0, 1) := fun a b => by
    rw [show ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) by ext <;> simp,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hv]
  simp [standardBasisVector, Pi.single_apply, mul_ite, Finset.sum_ite_eq']
  ring

/-- **`−Γ G(|x|², ⟨x, η⟩) = ∂₂G · x ∧ η`**: the radial part `|x|²` is annihilated by `Γ`; `∂₂G` is
read off the line `p ↦ G(|x|², p)`. -/
theorem neg_smoothAngular_comp_normSq_inner {G : ℝ × ℝ → ℝ} {x η : EuclideanPoint m} {d : ℝ}
    (hG : DifferentiableAt ℝ G (euclideanNormSq x, ∑ i, x i * η i))
    (hd : HasDerivAt (fun p => G (euclideanNormSq x, p)) d (∑ i, x i * η i)) :
    -smoothAngular (fun z => 𝔞 (G (euclideanNormSq z, ∑ i, z i * η i))) x =
      d • cliffordOuter (ιₘ x) (ιₘ η) := by
  have hL := hG.hasFDerivAt
  have hline : HasDerivAt (fun p => G (euclideanNormSq x, p))
      (fderiv ℝ G (euclideanNormSq x, ∑ i, x i * η i) (0, 1)) (∑ i, x i * η i) :=
    hL.comp_hasDerivAt (∑ i, x i * η i)
      ((hasDerivAt_const (∑ i, x i * η i) (euclideanNormSq x)).prodMk (hasDerivAt_id _))
  rw [hd.unique hline]
  have hdz : DifferentiableAt ℝ (fun z => G (euclideanNormSq z, ∑ i, z i * η i)) x :=
    (hL.comp x (hasFDerivAt_normSq_inner x η)).differentiableAt
  rw [neg_smoothAngular_algebraMap_comp_eq hdz, coordGradient_comp_normSq_inner hL, map_add,
    map_smul, map_smul, map_add, map_smul, map_smul, cliffordOuter_ι_ι x x, sub_self, smul_zero,
    smul_zero, zero_add]

/-- **[BVA93, §4], p. 8**: `Γ C_{k+1}^{(m−2)/2}(t) = −(m − 2) C_k^{m/2}(t) ξ ∧ η`, `t = ⟨x, η⟩/|x|`,
`ξ = x/|x|`, at `x ≠ 0`. -/
theorem smoothAngular_gegenbauer_inner {x : EuclideanPoint m} (hx : x ≠ 0) (η : EuclideanPoint m)
    (k : ℕ) :
    smoothAngular (fun z => 𝔞 ((gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)).eval
        ((∑ i, z i * η i) / euclideanNorm z))) x =
      -(((m : ℝ) - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        ((∑ i, x i * η i) / euclideanNorm x)) •
        cliffordOuter (ιₘ ((euclideanNorm x)⁻¹ • x)) (ιₘ η) := by
  set C := gegenbauerPolynomial (((m : ℝ) - 2) / 2) (k + 1)
  set s := euclideanNormSq x
  set p := ∑ i, x i * η i
  have hs : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (x i))
    (euclideanNormSq_ne_zero hx).symm
  have hsq : Real.sqrt s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ => C.eval (q.2 / Real.sqrt q.1)) (s, p) :=
    C.differentiable.differentiableAt.comp _ (by fun_prop (disch := simp [hs.ne']))
  have hd : HasDerivAt (fun p' => C.eval (p' / Real.sqrt s))
      ((derivative C).eval (p / Real.sqrt s) * (1 / Real.sqrt s)) p :=
    by have := (C.hasDerivAt (p / Real.sqrt s)).comp p ((hasDerivAt_id' p).div_const (Real.sqrt s))
       exact this
  have h := neg_smoothAngular_comp_normSq_inner (η := η) hG hd
  have hN : euclideanNorm x = Real.sqrt s := rfl
  rw [← neg_neg (smoothAngular _ x)]
  change -(-smoothAngular (fun z => 𝔞 ((fun q : ℝ × ℝ => C.eval (q.2 / Real.sqrt q.1))
    (euclideanNormSq z, ∑ i, z i * η i))) x) = _
  rw [h, hN, map_smul, LinearMap.map_smul₂, smul_smul, ← neg_smul, derivative_gegenbauerPolynomial,
    eval_mul, eval_C]
  congr 1
  rw [show 2 * (((m : ℝ) - 2) / 2) = (m : ℝ) - 2 by ring,
    show ((m : ℝ) - 2) / 2 + 1 = (m : ℝ) / 2 by ring]
  field_simp

/-- **[BVA93, §4], p. 8**: `Γ P_m(x, y) = −m(1 − |x|²)/|y − x|^{m+2} x ∧ y`, `|y| = 1`, `x ≠ y`,
`P_m(x, y) = (1 − |x|²)/|x − y|ᵐ`. -/
theorem smoothAngular_poisson {x y : EuclideanPoint m} (hy : euclideanNormSq y = 1) (hxy : x ≠ y) :
    smoothAngular (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) x =
      -((m : ℝ) * (1 - euclideanNormSq x) / euclideanNorm (y - x) ^ (m + 2)) •
        cliffordOuter (ιₘ x) (ιₘ y) := by
  set s := euclideanNormSq x
  set p := ∑ i, x i * y i
  have hB : ∀ z : EuclideanPoint m,
      euclideanNormSq (z - y) = euclideanNormSq z - 2 * ∑ i, z i * y i + 1 := fun z => by
    rw [← hy]
    simp only [euclideanNormSq, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hB0 : 0 < s - 2 * p + 1 := by
    rw [← hB]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _)
      (euclideanNormSq_ne_zero (sub_ne_zero.2 hxy)).symm
  set R := Real.sqrt (s - 2 * p + 1)
  have hR : R ≠ 0 := (Real.sqrt_pos.2 hB0).ne'
  have hG : DifferentiableAt ℝ (fun q : ℝ × ℝ => (1 - q.1) / Real.sqrt (q.1 - 2 * q.2 + 1) ^ m)
      (s, p) := by
    simp only [div_eq_mul_inv]
    exact (by fun_prop : DifferentiableAt ℝ (fun q : ℝ × ℝ => 1 - q.1) (s, p)).mul
      (DifferentiableAt.inv ((DifferentiableAt.sqrt (by fun_prop) (by simpa using hB0.ne')).pow m)
        (by simpa using pow_ne_zero m hR))
  have hl : HasDerivAt (fun p' : ℝ => s - 2 * p' + 1) (-2) p := by
    simpa using ((hasDerivAt_id p).const_mul 2).const_sub s |>.add_const 1
  have hd : HasDerivAt (fun p' => (1 - s) / Real.sqrt (s - 2 * p' + 1) ^ m)
      ((0 * R ^ m - (1 - s) * ((m : ℝ) * R ^ (m - 1) * (-2 / (2 * R)))) / (R ^ m) ^ 2) p :=
    (hasDerivAt_const p (1 - s)).div ((hl.sqrt hB0.ne').pow m) (pow_ne_zero m hR)
  have h := neg_smoothAngular_comp_normSq_inner (η := y) hG hd
  have hfun : (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) =
      fun z => 𝔞 ((fun q : ℝ × ℝ => (1 - q.1) / Real.sqrt (q.1 - 2 * q.2 + 1) ^ m)
        (euclideanNormSq z, ∑ i, z i * y i)) := by
    funext z
    simp only [euclideanNorm, hB]
  rw [hfun, ← neg_neg (smoothAngular _ x), h, ← neg_smul]
  congr 1
  have hyx : euclideanNorm (y - x) = R := by
    rw [euclideanNorm, euclideanNormSq_sub_comm, hB]
  rw [hyx]
  rcases m with _ | n
  · simp
  · rw [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring

/-- **[BVA93, §4], p. 8**: `Γ P_m(x, y) = −∑_{ℓ≥0} (2ℓ + m) C_ℓ^{m/2}(t) r^ℓ x ∧ y
= −∑_{k≥1} (2k + m − 2) C_{k−1}^{m/2}(t) rᵏ ξ ∧ y`, `x = rξ`, `0 ≤ r < 1`, `ξ, y ∈ S^{m−1}`,
`t = ⟨ξ, y⟩`: the two scalar series converge, to `c = m(1 − r²)/A^{m/2+1}` and `rc`. -/
theorem hasSum_smoothAngular_poisson {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasSum (fun k : ℕ => (2 * k + m) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        (∑ i, ξ i * y i) * r ^ k)
      ((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1)) ∧
    HasSum (fun k : ℕ => (2 * (k + 1 : ℕ) + m - 2) * (gegenbauerPolynomial ((m : ℝ) / 2) k).eval
        (∑ i, ξ i * y i) * r ^ (k + 1))
      (r * ((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1))) ∧
    smoothAngular (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) (r • ξ) =
      -((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1)) •
        cliffordOuter (ιₘ (r • ξ)) (ιₘ y) ∧
    smoothAngular (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m)) (r • ξ) =
      -(r * ((m : ℝ) * (1 - r ^ 2) / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2 + 1))) •
        cliffordOuter (ιₘ ξ) (ιₘ y) := by
  set t := ∑ i, ξ i * y i
  have ht := abs_sum_mul_le_one hξ hy
  have hr1 : |r| < 1 := by rw [abs_of_nonneg hr0]; exact hr
  have hxy : r • ξ ≠ y := by
    intro h
    have := congrArg euclideanNormSq h
    rw [euclideanNormSq_smul_unit hξ, hy] at this
    nlinarith
  have hS := hasSum_poissonGamma_gegenbauer m ht hr1
  have hval : smoothAngular (fun z => 𝔞 ((1 - euclideanNormSq z) / euclideanNorm (z - y) ^ m))
      (r • ξ) = -((m : ℝ) * (1 - r ^ 2) / conjPoissonA r t ^ ((m : ℝ) / 2 + 1)) •
        cliffordOuter (ιₘ (r • ξ)) (ιₘ y) := by
    rw [smoothAngular_poisson hy hxy, euclideanNormSq_smul_unit hξ,
      show euclideanNorm (y - r • ξ) = euclideanNorm (r • ξ - y) by
        rw [euclideanNorm, euclideanNorm, euclideanNormSq_sub_comm],
      euclideanNorm_smul_sub_unit_pow hξ hy]
    push_cast
    rw [show ((m : ℝ) + 2) / 2 = (m : ℝ) / 2 + 1 by ring]
  refine ⟨hS, ?_, hval, ?_⟩
  · convert hS.mul_left r using 1
    funext k
    push_cast
    ring
  · rw [hval, map_smul, LinearMap.map_smul₂, smul_smul, neg_mul, mul_comm]

/-! ## §5: the conjugate Poisson kernel -/

/-- **[BVA93, §5], p. 9**: `1/|sx − y|^{m+2} = ∑_k C_k^{(m+2)/2}(t) rᵏsᵏ`, `x = rξ`, `0 ≤ r < 1`,
`0 ≤ s ≤ 1`, `ξ, y ∈ S^{m−1}`, `t = ⟨ξ, y⟩`. -/
theorem hasSum_inv_norm_smul_sub_gegenbauer {ξ y : EuclideanPoint m} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r s : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 1) :
    HasSum (fun k => (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval (∑ i, ξ i * y i) *
        r ^ k * s ^ k)
      (1 / euclideanNorm (s • (r • ξ) - y) ^ (m + 2)) := by
  have hrs : |r * s| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hr0 hs0)]
    nlinarith
  rw [smul_smul, mul_comm s r, euclideanNorm_smul_sub_unit_pow hξ hy]
  convert hasSum_inv_conjPoissonA_gegenbauer m (abs_sum_mul_le_one hξ hy) hrs using 3
  push_cast
  ring

/-- **[BVA93, §§5–6], p. 9**: the conjugate Poisson kernel as a Gegenbauer series, `x = rξ`,
`0 < r < 1`, `ξ, y ∈ S^{m−1}`, `t = ⟨ξ, y⟩`, `m ≥ 2`: `Q_m(x, y) = c x ∧ y` with
`c = m ∑_k C_k^{(m+2)/2}(t) rᵏ[1/(k + m − 1) − r²/(k + m + 1)]
= ∑_k (2k + m)/(k + m − 1) rᵏ C_k^{m/2}(t) = 2/A^{m/2} − (m − 2)F_m(r, t)/r^{m−1}`. -/
theorem hasSum_ballConjPoisson_gegenbauer (hm : 2 ≤ m) {ξ y : EuclideanPoint m}
    (hξ : euclideanNormSq ξ = 1) (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 < r)
    (hr : r < 1) :
    HasSum (fun k : ℕ => m * (gegenbauerPolynomial (((m : ℝ) + 2) / 2) k).eval (∑ i, ξ i * y i) *
        r ^ k * (1 / (k + m - 1) - r ^ 2 / (k + m + 1)))
      (2 / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r (∑ i, ξ i * y i)) ∧
    HasSum (fun k : ℕ => (2 * k + m) / (k + m - 1) * r ^ k *
        (gegenbauerPolynomial ((m : ℝ) / 2) k).eval (∑ i, ξ i * y i))
      (2 / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r (∑ i, ξ i * y i)) ∧
    ballConjPoisson (r • ξ) y = (2 / conjPoissonA r (∑ i, ξ i * y i) ^ ((m : ℝ) / 2) -
        ((m : ℝ) - 2) / r ^ (m - 1) * conjPoissonPrimitive m r (∑ i, ξ i * y i)) •
      cliffordOuter (ιₘ (r • ξ)) (ιₘ y) := by
  set t := ∑ i, ξ i * y i
  have ht := abs_sum_mul_le_one hξ hy
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    simp [euclideanNormSq] at hξ
  have hx0 : r • ξ ≠ 0 := smul_ne_zero hr0.ne' hξ0
  have hnorm : euclideanNorm (r • ξ) = r := by
    rw [euclideanNorm, euclideanNormSq_smul_unit hξ, Real.sqrt_sq hr0.le]
  have hx1 : euclideanNormSq (r • ξ) < 1 := by
    rw [euclideanNormSq_smul_unit hξ]; nlinarith
  have hinner : (∑ i, (r • ξ) i * y i) / euclideanNorm (r • ξ) = t := by
    rw [hnorm]
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    field_simp
    rfl
  have hyx : euclideanNorm (y - r • ξ) ^ m = conjPoissonA r t ^ ((m : ℝ) / 2) := by
    rw [show euclideanNorm (y - r • ξ) = euclideanNorm (r • ξ - y) by
      rw [euclideanNorm, euclideanNorm, euclideanNormSq_sub_comm],
      euclideanNorm_smul_sub_unit_pow hξ hy]
  refine ⟨hasSum_conjPoisson_gegenbauer_shifted hm ht hr0 hr,
    hasSum_conjPoisson_gegenbauer hm ht hr0 hr, ?_⟩
  rw [ballConjPoisson_eq hm hx0 hx1 hy, hyx, hinner, hnorm]

/-- **[BVA93, §5], p. 9**, for `m = 2`: `Q_2(x, y) = ∑_k 2rᵏ C_k^1(t) x ∧ y = 2/|y − x|² x ∧ y`,
`x = rξ`, `0 < r < 1`. -/
theorem hasSum_ballConjPoisson_two {ξ y : EuclideanPoint 2} (hξ : euclideanNormSq ξ = 1)
    (hy : euclideanNormSq y = 1) {r : ℝ} (hr0 : 0 < r) (hr : r < 1) :
    HasSum (fun k : ℕ => 2 * r ^ k * (gegenbauerPolynomial 1 k).eval (∑ i, ξ i * y i))
      (2 / euclideanNorm (y - r • ξ) ^ 2) ∧
    ballConjPoisson (r • ξ) y = (2 / euclideanNorm (y - r • ξ) ^ 2) •
      cliffordOuter (CliffordAlgebra.ι (euclideanQuadraticForm 2) (r • ξ))
        (CliffordAlgebra.ι (euclideanQuadraticForm 2) y) := by
  obtain ⟨-, h2, hQ⟩ := hasSum_ballConjPoisson_gegenbauer le_rfl hξ hy hr0 hr
  have hyx : euclideanNorm (y - r • ξ) ^ 2 = conjPoissonA r (∑ i, ξ i * y i) := by
    rw [show euclideanNorm (y - r • ξ) = euclideanNorm (r • ξ - y) by
      rw [euclideanNorm, euclideanNorm, euclideanNormSq_sub_comm], sq_euclideanNorm,
      euclideanNormSq_smul_sub_unit hξ hy]
  have hval : (2 / conjPoissonA r (∑ i, ξ i * y i) ^ (((2 : ℕ) : ℝ) / 2) -
      (((2 : ℕ) : ℝ) - 2) / r ^ (2 - 1) * conjPoissonPrimitive 2 r (∑ i, ξ i * y i)) =
      2 / euclideanNorm (y - r • ξ) ^ 2 := by
    rw [hyx]
    norm_num
  rw [hval] at h2 hQ
  refine ⟨?_, hQ⟩
  convert h2 using 2 with k
  push_cast
  have : (k : ℝ) + 2 - 1 ≠ 0 := by have := k.cast_nonneg (α := ℝ); linarith
  field_simp
  ring

end CliffordAnalysis
