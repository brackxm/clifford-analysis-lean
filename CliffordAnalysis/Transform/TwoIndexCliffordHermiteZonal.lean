/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Transform.TwoIndexCliffordHermiteComplex
public import CliffordAnalysis.Smooth.ZonalMonogenic
public import CliffordAnalysis.CKSmooth.ElementaryMonogenic

/-!
# The two-index Clifford–Hermite polynomials through zonal monogenics

[BDeSDeSS08, §4, pp. 10–11]: with the Fischer expansion `⟨x, t⟩ᵖ/p! = ∑_{s ≤ p} xˢ Z_{p,s}(x, t) tˢ` of [BDeSS03]
(`sum_ι_pow_mul_fischerZonal_mul_ι_pow`, `m ≥ 2`; for `m = 2` the plane zonal monogenics
`(−1)ˢ C(p, ⌊s/2⌋)/(2ᵖ p!) (−x u)^{p−s}`, `planeZonal`),

`H_{k,ℓ}(x, t) = (−1)^ℓ ∑ₚ i^{p+ℓ} (∑_{s ≤ p} H*_{k,s+ℓ,p−s}(x) Z_{p,s}(x, t) tˢ) e^{−i⟨x,t⟩}`

(`hasSum_twoIndexHermite_zonal`), a convergent series in `p`.

* `sub_dirac_pow_smul_pos_pow` — `(x − ∂)ˢ (xˡ v) = H*_{s,ℓ,d}(x) v` for `∂v = 0`, `Ev = d v`, in any Dirac–Weyl
  module: the generalized lifted polynomials of an inner spherical monogenic of degree `d`;
* `zonalSmoothC` — `x ↦ Z_{p,s}(x, t)` as a smooth `ℂ_m`-valued function, monogenic, homogeneous of degree
  `p − s`;
* the expansion: `(x − ∂)ᵏ Wᵖ = ∑_{b ≤ k} (p)_b W^{p−b} B_{k,b}` and `(x − it − ∂)ᵏ = ∑_{b ≤ k} iᵇ B_{k,b}` for
  `W = ⟨x, t⟩` (`DiracWeylSystem.ring_pow_mul_pow_of_commutator`, `DiracWeylSystem.ring_sub_smul_pow`), summed
  against the exponential series.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped RealInnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin m)
local notation "V" => CliffordCoordVec m
local notation "𝔖" => smoothDiracWeylC m
local notation "ιₘ" => CliffordAlgebra.ι (euclideanQuadraticForm m)

/-! ## `(x − ∂)ˢ (xˡ v)` in a Dirac–Weyl module -/

section Generic

variable {R : Type*} [Ring R] [Algebra ℂ R] {M : Type*} [AddCommGroup M] [Module R M] [Module ℂ M]
  [IsScalarTower ℂ R M] (S : DiracWeylSystem R m) {v : M} {d : ℕ}

omit [Algebra ℂ R] [IsScalarTower ℂ R M] in
/-- `∂ xⁿ v = −Bₙ xⁿ⁻¹ v` with the constants of `ℝ^{m+2d}`. -/
theorem DiracWeylSystem.dirac_smul_pos_pow_vectorDiracConstant (hd : S.dirac • v = 0)
    (he : S.euler • v = d • v) (n : ℕ) :
    S.dirac • ((S.pos ^ n) • v) =
      -(((vectorDiracConstant ((m : ℝ) + 2 * d) n : ℝ) : ℂ) • ((S.pos ^ (n - 1)) • v)) := by
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' n
  · rcases j with _ | i
    · rw [mul_zero, pow_zero, one_smul, hd, vectorDiracConstant_zero, Complex.ofReal_zero, zero_smul, neg_zero]
    · rw [show 2 * (i + 1) = 2 * i + 2 by ring, (S.dirac_smul_pos_pow_fundamental' hd he i).2,
        show 2 * i + 2 - 1 = 2 * i + 1 by omega, show 2 * i + 2 = 2 * (i + 1) by ring, vectorDiracConstant_even,
        ← Nat.cast_smul_eq_nsmul ℂ]
      push_cast; ring_nf
  · rw [(S.dirac_smul_pos_pow_fundamental' hd he j).1, show 2 * j + 1 - 1 = 2 * j by omega,
      vectorDiracConstant_odd, ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast; ring_nf

theorem DiracWeylSystem.aeval_smul_C_mul_X_pow (c : ℝ) (n : ℕ) :
    aeval S.pos ((C c * X ^ n : ℝ[X]).map (algebraMap ℝ ℂ)) • v = (c : ℂ) • ((S.pos ^ n) • v) := by
  rw [Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, map_mul, aeval_C, map_pow, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]
  rfl

/-- `(x − ∂)(p(x) v) = (Xp − D_{m+2d} p)(x) v`. -/
theorem DiracWeylSystem.sub_dirac_smul_aeval (hd : S.dirac • v = 0) (he : S.euler • v = d • v) (p : ℝ[X]) :
    (S.pos - S.dirac) • (aeval S.pos (p.map (algebraMap ℝ ℂ)) • v) =
      aeval S.pos ((X * p - vectorDirac ((m : ℝ) + 2 * d) p).map (algebraMap ℝ ℂ)) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, map_add, add_smul, smul_add, hp, hq, mul_add, vectorDirac_add, add_sub_add_comm,
      Polynomial.map_add, map_add, add_smul]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, vectorDirac_C_mul_X_pow_eq, DiracWeylSystem.aeval_smul_C_mul_X_pow S,
      show (X * (C c * X ^ n) : ℝ[X]) = C c * X ^ (n + 1) by ring, sub_neg_eq_add, Polynomial.map_add, map_add,
      add_smul, DiracWeylSystem.aeval_smul_C_mul_X_pow S, DiracWeylSystem.aeval_smul_C_mul_X_pow S, sub_smul, smul_comm _ (c : ℂ),
      smul_comm _ (c : ℂ), ← mul_smul, ← pow_succ', DiracWeylSystem.dirac_smul_pos_pow_vectorDiracConstant S hd he, smul_neg,
      sub_neg_eq_add, smul_smul]
    push_cast
    ring_nf

/-- **`(x − ∂)ˢ (xˡ v) = H*_{s,ℓ,d}(x) v`** for `∂v = 0`, `Ev = d v`. -/
theorem DiracWeylSystem.sub_dirac_pow_smul_pos_pow (hd : S.dirac • v = 0) (he : S.euler • v = d • v) (ℓ s : ℕ) :
    ((S.pos - S.dirac) ^ s) • ((S.pos ^ ℓ) • v) =
      aeval S.pos ((liftedHermiteVector ((m : ℝ) + 2 * d) ℓ s).map (algebraMap ℝ ℂ)) • v := by
  induction s with
  | zero => rw [pow_zero, one_smul, liftedHermiteVector_zero, Polynomial.map_pow, map_X, map_pow, aeval_X]
  | succ s ih => rw [pow_succ', mul_smul, ih, DiracWeylSystem.sub_dirac_smul_aeval S hd he, liftedHermiteVector_succ]

end Generic

/-! ## The zonal monogenics of the plane -/

variable (m) in
/-- **The zonal monogenics of `ℝ²`**: `Z_{p,s}(u, x) = (−1)ˢ C(p, ⌊s/2⌋)/(2ᵖ p!) (−x u)^{p−s}`; in `ℝ²` the even
element `−x u = ⟨u, x⟩ + u ∧ x` is a function of `u₁ − e₁₂u₂`, so these are left monogenic in `u`. -/
def planeZonal (p s : ℕ) (u x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  (((-1) ^ s * (p.choose (s / 2) : ℝ)) / (2 ^ p * p.factorial)) • (-(ιₘ x * ιₘ u)) ^ (p - s)

theorem planeZonal_smul_left (p s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    planeZonal m p s (c • u) x = c ^ (p - s) • planeZonal m p s u x := by
  rw [planeZonal, planeZonal, map_smul, mul_smul_comm, ← smul_neg, _root_.smul_pow, smul_comm]

theorem planeZonal_smul_right (p s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    planeZonal m p s u (c • x) = c ^ (p - s) • planeZonal m p s u x := by
  rw [planeZonal, planeZonal, map_smul, smul_mul_assoc, ← smul_neg, _root_.smul_pow, smul_comm]

/-- **The Fischer expansion with the plane zonal monogenics**, `∑ₛ uˢ Z_{p,s}(u, x) xˢ = ⟨u, x⟩ᵖ/p!`; the identity
is algebraic and holds in every dimension. -/
theorem sum_ι_pow_mul_planeZonal_mul_ι_pow (p : ℕ) (u x : EuclideanPoint m) :
    ∑ s ∈ range (p + 1), ιₘ u ^ s * planeZonal m p s u x * ιₘ x ^ s =
      algebraMap ℝ _ ((u ⬝ᵥ x) ^ p / p.factorial) := by
  set q : EuclideanCliffordAlgebra m := -(ιₘ x * ιₘ u)
  set qb : EuclideanCliffordAlgebra m := -(ιₘ u * ιₘ x)
  set N : ℝ := euclideanNormSq u * euclideanNormSq x
  have hsum : q + qb = (2 * (u ⬝ᵥ x)) • (1 : EuclideanCliffordAlgebra m) := by
    have h := euclidean_ι_mul_ι_add_swap_eq x u
    rw [show ∑ i, x i * u i = u ⬝ᵥ x by simp [dotProduct, mul_comm]] at h
    rw [show q + qb = -(ιₘ x * ιₘ u + ιₘ u * ιₘ x) by simp only [q, qb]; abel, h, ← neg_smul]
    congr 1; ring
  have hqqb : q * qb = N • (1 : EuclideanCliffordAlgebra m) := by
    simp only [q, qb, neg_mul_neg, mul_assoc, ← mul_assoc (ιₘ u), ι_mul_ι_self, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_smul, N]
  have hqbq : qb * q = N • (1 : EuclideanCliffordAlgebra m) := by
    simp only [q, qb, neg_mul_neg, mul_assoc, ← mul_assoc (ιₘ x), ι_mul_ι_self, smul_mul_assoc, one_mul,
      mul_smul_comm, smul_smul, N]
    ring_nf
  have hc : Commute q qb := hqqb.trans hqbq.symm
  have hu : ∀ n, ιₘ u * q ^ n = qb ^ n * ιₘ u := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_assoc, show ιₘ u * q = qb * ιₘ u by
        simp only [q, qb, mul_neg, neg_mul, mul_assoc], ← mul_assoc, ← pow_succ]
  have hpowN : ∀ r, (q * qb) ^ r = N ^ r • (1 : EuclideanCliffordAlgebra m) := fun r => by
    rw [hqqb, _root_.smul_pow, one_pow]
  -- the binomial side
  have hbin : algebraMap ℝ _ ((u ⬝ᵥ x) ^ p / p.factorial) = ((2 ^ p * p.factorial : ℝ))⁻¹ •
      ∑ a ∈ range (p + 1), (p.choose a : ℝ) • (q ^ a * qb ^ (p - a)) := by
    have h := hc.add_pow p
    rw [hsum, _root_.smul_pow, one_pow] at h
    simp only [← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ] at h
    rw [← h, smul_smul, Algebra.algebraMap_eq_smul_one]
    congr 1
    have hf : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    field_simp
    ring
  set σ : ℕ → ℕ := fun s => if s % 2 = 0 then p - s / 2 else s / 2
  have hT : ∀ s ∈ range (p + 1), ιₘ u ^ s * planeZonal m p s u x * ιₘ x ^ s =
      ((2 ^ p * p.factorial : ℝ))⁻¹ • ((p.choose (σ s) : ℝ) • (q ^ σ s * qb ^ (p - σ s))) := by
    intro s hs
    rw [Finset.mem_range] at hs
    obtain ⟨r, rfl | rfl⟩ := Nat.even_or_odd' s
    · have hσ : σ (2 * r) = p - r := by
        simp only [σ, show 2 * r % 2 = 0 by omega, ↓reduceIte]; congr 1; omega
      rw [hσ, planeZonal, show 2 * r = 2 * r + 0 from rfl, ι_pow_two_mul_add u r 0, ι_pow_two_mul_add x r 0,
        pow_zero, pow_zero, show p - (p - r) = r by omega,
        show (q ^ (p - r) * qb ^ r) = q ^ (p - (2 * r + 0)) * (q * qb) ^ r by
          rw [hc.mul_pow, ← mul_assoc, ← pow_add, show p - (2 * r + 0) + r = p - r by omega],
        hpowN, mul_smul_comm, mul_one]
      simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul]
      congr 1
      have h1 : ((-1 : ℝ)) ^ (2 * r + 0) = 1 := by rw [add_zero, pow_mul]; norm_num
      rw [show (2 * r + 0) / 2 = r by omega, Nat.choose_symm (by omega : r ≤ p), h1]
      simp only [N]
      ring_nf
      rw [pow_mul']
      norm_num
    · have hσ : σ (2 * r + 1) = r := by
        simp only [σ, show (2 * r + 1) % 2 = 1 by omega, one_ne_zero, ↓reduceIte]; omega
      rw [hσ, planeZonal, ι_pow_two_mul_add u r 1, ι_pow_two_mul_add x r 1, pow_one, pow_one,
        show (q ^ r * qb ^ (p - r)) = (q * qb) ^ r * qb ^ (p - (2 * r + 1) + 1) by
          rw [hc.mul_pow, mul_assoc, ← pow_add, show r + (p - (2 * r + 1) + 1) = p - r by omega],
        hpowN]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, one_mul]
      rw [hu, mul_assoc, show ιₘ u * ιₘ x = -qb by simp only [qb, neg_neg], mul_neg, ← pow_succ, smul_neg,
        ← neg_smul]
      congr 1
      rw [show (2 * r + 1) / 2 = r by omega]
      simp only [N]
      ring_nf
      rw [pow_mul']
      norm_num
  rw [hbin, Finset.sum_congr rfl hT, ← Finset.smul_sum]
  congr 1
  refine Finset.sum_nbij' σ (fun a => if 2 * a < p then 2 * a + 1 else 2 * (p - a)) ?_ ?_ ?_ ?_ ?_
  · intro s hs; simp only [Finset.mem_range, σ] at hs ⊢; split_ifs <;> omega
  · intro a ha; simp only [Finset.mem_range] at ha ⊢; split_ifs <;> omega
  · intro s hs; simp only [Finset.mem_range, σ] at hs ⊢; split_ifs <;> omega
  · intro a ha; simp only [Finset.mem_range, σ] at ha ⊢; split_ifs <;> omega
  · intro s _; rfl

/-! ### Monogenicity in the plane -/

/-- `∂ⱼ [c φ(L(y)ⁿ)] = c φ(n L(y)ⁿ⁻¹ L(eⱼ))` for a real-linear `L : ℝᵐ → ℂ` and `φ : ℂ → ℝ_{0,m}`. -/
theorem smoothPartial_smul_lift_pow (φ : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra m) (L : EuclideanPoint m →L[ℝ] ℂ)
    (c : ℝ) (n : ℕ) (j : Fin m) (y : EuclideanPoint m) :
    smoothPartial j (fun z => c • φ (L z ^ n)) y =
      c • φ ((n : ℂ) * L y ^ (n - 1) * L (standardBasisVector j)) := by
  set Φ : ℂ →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv m).toLinearMap ∘ₗ φ.toLinearMap)
  have hΦ : ∀ z, Φ z = euclideanCliffordCoordinateEquiv m (φ z) := fun z => rfl
  have hd : HasFDerivAt (fun z => euclideanCliffordCoordinateEquiv m (c • φ (L z ^ n)))
      (c • Φ.comp ((n • L y ^ (n - 1)) • L)) y := by
    have h1 := (L.hasFDerivAt (x := y)).pow n
    have h2 := (Φ.hasFDerivAt.comp y h1).const_smul c
    have e : (fun z => euclideanCliffordCoordinateEquiv m (c • φ (L z ^ n))) = c • ⇑Φ ∘ fun x => L x ^ n := by
      funext z; simp only [Pi.smul_apply, Function.comp_apply, hΦ, map_smul]
    rw [e]; exact h2
  rw [smoothPartial_eq_fderiv j hd.differentiableAt, hd.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, hΦ, map_smul, smul_eq_mul,
    LinearEquiv.symm_apply_apply, nsmul_eq_mul]
  rfl

theorem cliffordSmooth_smul_lift_pow (φ : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra m) (L : EuclideanPoint m →L[ℝ] ℂ)
    (c : ℝ) (n : ℕ) : CliffordSmooth (fun z => c • φ (L z ^ n)) := by
  set Φ : ℂ →L[ℝ] EuclideanCliffordCoordinates m :=
    LinearMap.toContinuousLinearMap ((euclideanCliffordCoordinateEquiv m).toLinearMap ∘ₗ φ.toLinearMap)
  have e : (fun z => euclideanCliffordCoordinateEquiv m (c • φ (L z ^ n))) = fun z => c • Φ (L z ^ n) := by
    funext z; rw [map_smul]; rfl
  unfold CliffordSmooth
  rw [e]
  exact ((Φ.contDiff.comp ((contDiff_id.pow n).comp L.contDiff))).const_smul c

section Plane

local notation "ι₂" => CliffordAlgebra.ι (euclideanQuadraticForm 2)
local notation "e₀" => ι₂ (standardBasisVector (0 : Fin 2))
local notation "e₁" => ι₂ (standardBasisVector (1 : Fin 2))

theorem plane_e_sq (i : Fin 2) : ι₂ (standardBasisVector i) * ι₂ (standardBasisVector i) = -1 := by
  rw [ι_mul_ι_self]
  have : euclideanNormSq (standardBasisVector i : EuclideanPoint 2) = 1 := by
    fin_cases i <;> simp [euclideanNormSq, standardBasisVector, Fin.sum_univ_two]
  rw [this, neg_smul, one_smul]

theorem plane_ι_eq (a : EuclideanPoint 2) : ι₂ a = a 0 • e₀ + a 1 • e₁ := by
  rw [ι_eq_sum_smul_generator, Fin.sum_univ_two]

/-- `J = e₁e₂` with `J² = −1`. -/
theorem plane_J_sq : e₀ * e₁ * (e₀ * e₁) = -1 := by
  rw [mul_assoc, ← mul_assoc e₁, CliffordAnalysis.cl2_gen₂_mul_gen₁, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, plane_e_sq,
    neg_one_mul, neg_mul, plane_e_sq, neg_neg]

/-- The complex structure of the even subalgebra of `ℝ_{0,2}`: `i ↦ e₁e₂`. -/
def planePhi : ℂ →ₐ[ℝ] EuclideanCliffordAlgebra 2 := Complex.lift ⟨e₀ * e₁, plane_J_sq⟩

theorem planePhi_apply (z : ℂ) : planePhi z = z.re • (1 : EuclideanCliffordAlgebra 2) + z.im • (e₀ * e₁) := by
  rw [planePhi, Complex.lift_apply, Complex.liftAux_apply, Algebra.algebraMap_eq_smul_one]

/-- The real-linear form `y ↦ ⟨a, y⟩ − i(a₁y₂ − a₂y₁)`. -/
def planeL (a : EuclideanPoint 2) : EuclideanPoint 2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ((a 0 * y 0 + a 1 * y 1 : ℝ) : ℂ) - Complex.I * ((a 0 * y 1 - a 1 * y 0 : ℝ) : ℂ)
      map_add' := fun y z => by simp only [Pi.add_apply]; push_cast; ring
      map_smul' := fun c y => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]; push_cast; ring }

/-- The real-linear form `x ↦ ⟨u, x⟩ + i(u₁x₂ − u₂x₁)`. -/
def planeLr (u : EuclideanPoint 2) : EuclideanPoint 2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ((u 0 * x 0 + u 1 * x 1 : ℝ) : ℂ) + Complex.I * ((u 0 * x 1 - u 1 * x 0 : ℝ) : ℂ)
      map_add' := fun y z => by simp only [Pi.add_apply]; push_cast; ring
      map_smul' := fun c y => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Complex.real_smul]; push_cast; ring }

theorem plane_neg_ι_mul_ι (a b : EuclideanPoint 2) :
    -(ι₂ a * ι₂ b) = (a 0 * b 0 + a 1 * b 1) • (1 : EuclideanCliffordAlgebra 2) - (a 0 * b 1 - a 1 * b 0) • (e₀ * e₁) := by
  rw [plane_ι_eq a, plane_ι_eq b]
  simp only [add_mul, mul_add, smul_mul_smul_comm, plane_e_sq, CliffordAnalysis.cl2_gen₂_mul_gen₁]
  module

theorem planePhi_planeL (a y : EuclideanPoint 2) : planePhi (planeL a y) = -(ι₂ a * ι₂ y) := by
  rw [planePhi_apply, plane_neg_ι_mul_ι]
  simp [planeL]
  module

theorem planePhi_planeLr (u x : EuclideanPoint 2) : planePhi (planeLr u x) = -(ι₂ x * ι₂ u) := by
  rw [planePhi_apply, plane_neg_ι_mul_ι]
  simp [planeLr]
  module

theorem plane_triple (a : EuclideanPoint 2) :
    e₀ * (ι₂ a * e₀) + e₁ * (ι₂ a * e₁) = 0 := by
  have h00 : e₀ * (e₀ * e₀) = -e₀ := by rw [plane_e_sq, mul_neg, mul_one]
  have h11 : e₁ * (e₁ * e₁) = -e₁ := by rw [plane_e_sq, mul_neg, mul_one]
  have h010 : e₀ * (e₁ * e₀) = e₁ := by rw [CliffordAnalysis.cl2_gen₂_mul_gen₁, mul_neg, ← mul_assoc, plane_e_sq, neg_one_mul, neg_neg]
  have h101 : e₁ * (e₀ * e₁) = e₀ := by
    rw [← mul_assoc, CliffordAnalysis.cl2_gen₂_mul_gen₁, neg_mul, mul_assoc, plane_e_sq, mul_neg, mul_one, neg_neg]
  rw [plane_ι_eq a]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h00, h11, h010, h101]
  module

theorem plane_sum_left (a : EuclideanPoint 2) :
    ∑ j : Fin 2, ι₂ (standardBasisVector j) * planePhi (planeL a (standardBasisVector j)) = 0 := by
  simp only [Fin.sum_univ_two, planePhi_planeL, mul_neg, ← neg_add, ← mul_assoc]
  rw [mul_assoc, mul_assoc, plane_triple, neg_zero]

theorem plane_sum_right (u : EuclideanPoint 2) :
    ∑ j : Fin 2, planePhi (planeLr u (standardBasisVector j)) * ι₂ (standardBasisVector j) = 0 := by
  simp only [Fin.sum_univ_two, planePhi_planeLr, neg_mul, ← neg_add, mul_assoc]
  rw [plane_triple, neg_zero]

theorem planeZonal_eq_left (p s : ℕ) (y x : EuclideanPoint 2) :
    planeZonal 2 p s y x = (((-1) ^ s * (p.choose (s / 2) : ℝ)) / (2 ^ p * p.factorial)) •
      planePhi (planeL x y ^ (p - s)) := by
  rw [planeZonal, map_pow, planePhi_planeL]

theorem planeZonal_eq_right (p s : ℕ) (y x : EuclideanPoint 2) :
    planeZonal 2 p s y x = (((-1) ^ s * (p.choose (s / 2) : ℝ)) / (2 ^ p * p.factorial)) •
      planePhi (planeLr y x ^ (p - s)) := by
  rw [planeZonal, map_pow, planePhi_planeLr]

/-- **The plane zonal monogenics are left monogenic in `u`**. -/
theorem smoothMonogenic_planeZonal (p s : ℕ) (x : EuclideanPoint 2) :
    SmoothMonogenic (fun y => planeZonal 2 p s y x) := by
  have e : (fun y => planeZonal 2 p s y x) = fun y => (((-1) ^ s * (p.choose (s / 2) : ℝ)) /
      (2 ^ p * p.factorial)) • planePhi (planeL x y ^ (p - s)) := funext fun y => planeZonal_eq_left p s y x
  rw [e]
  refine ⟨cliffordSmooth_smul_lift_pow _ _ _ _, funext fun y => ?_⟩
  simp only [smoothDirac, smoothPartial_smul_lift_pow, smul_eq_mul, mul_smul_comm, Pi.zero_apply]
  rw [← Finset.smul_sum]
  have h : ∀ i : Fin 2, ι₂ (standardBasisVector i) * planePhi (((p - s : ℕ) : ℂ) * planeL x y ^ (p - s - 1) *
      planeL x (standardBasisVector i)) = ι₂ (standardBasisVector i) * planePhi (planeL x (standardBasisVector i)) *
        planePhi (((p - s : ℕ) : ℂ) * planeL x y ^ (p - s - 1)) := fun i => by
    rw [mul_assoc (ι₂ _), ← map_mul]
    congr 2
    ring
  simp only [h, ← Finset.sum_mul, plane_sum_left, zero_mul, smul_zero]

/-- **The plane zonal monogenics are right monogenic in `x`**. -/
theorem smoothRightDirac_planeZonal (p s : ℕ) (u : EuclideanPoint 2) :
    smoothRightDirac (fun x => planeZonal 2 p s u x) = 0 := by
  have e : (fun x => planeZonal 2 p s u x) = fun x => (((-1) ^ s * (p.choose (s / 2) : ℝ)) /
      (2 ^ p * p.factorial)) • planePhi (planeLr u x ^ (p - s)) := funext fun x => planeZonal_eq_right p s u x
  rw [e]
  funext y
  simp only [smoothRightDirac, smoothPartial_smul_lift_pow, smul_mul_assoc, Pi.zero_apply]
  rw [← Finset.smul_sum]
  have h : ∀ i : Fin 2, planePhi (((p - s : ℕ) : ℂ) * planeLr u y ^ (p - s - 1) * planeLr u (standardBasisVector i)) *
      ι₂ (standardBasisVector i) = planePhi (((p - s : ℕ) : ℂ) * planeLr u y ^ (p - s - 1)) *
        (planePhi (planeLr u (standardBasisVector i)) * ι₂ (standardBasisVector i)) := fun i => by
    rw [← mul_assoc (planePhi _), ← map_mul]
  simp only [h, ← Finset.mul_sum, plane_sum_right, mul_zero, smul_zero]

end Plane

/-! ### The zonal monogenics of [BDeSDeSS08, §4] for every `m ≥ 2` -/

variable (m) in
/-- **The zonal monogenics `Z_{p,s}(u, x)`** of [BDeSDeSS08, §4]: [BDeSS03]'s `fischerZonalMonogenic` for `m ≠ 2`, and
the plane zonal monogenics `planeZonal` for `m = 2` (where the Gegenbauer index `m/2 − 1` vanishes). -/
def fischerZonal (p s : ℕ) (u x : EuclideanPoint m) : EuclideanCliffordAlgebra m :=
  if m = 2 then planeZonal m p s u x else fischerZonalMonogenic m p s u x

theorem fischerZonal_smul_left (p s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonal m p s (c • u) x = c ^ (p - s) • fischerZonal m p s u x := by
  unfold fischerZonal
  split_ifs
  · exact planeZonal_smul_left p s c u x
  · exact fischerZonalMonogenic_smul_left p s c u x

theorem fischerZonal_smul_right (p s : ℕ) (c : ℝ) (u x : EuclideanPoint m) :
    fischerZonal m p s u (c • x) = c ^ (p - s) • fischerZonal m p s u x := by
  unfold fischerZonal
  split_ifs
  · exact planeZonal_smul_right p s c u x
  · exact fischerZonalMonogenic_smul_right p s c u x

/-- `u ↦ Z_{p,s}(u, x)` is left monogenic. -/
theorem smoothMonogenic_fischerZonal (p s : ℕ) (x : EuclideanPoint m) :
    SmoothMonogenic (fun u => fischerZonal m p s u x) := by
  unfold fischerZonal
  by_cases h : m = 2
  · subst h; simpa using smoothMonogenic_planeZonal p s x
  · simpa [h] using smoothMonogenic_fischerZonalMonogenic p s x

/-- `x ↦ Z_{p,s}(u, x)` is right monogenic. -/
theorem smoothRightDirac_fischerZonal (p s : ℕ) (u : EuclideanPoint m) :
    smoothRightDirac (fun x => fischerZonal m p s u x) = 0 := by
  unfold fischerZonal
  by_cases h : m = 2
  · subst h; simpa using smoothRightDirac_planeZonal p s u
  · simpa [h] using smoothRightDirac_fischerZonalMonogenic p s u

/-- **The Fischer expansion** `⟨u, x⟩ᵖ/p! = ∑_{s ≤ p} uˢ Z_{p,s}(u, x) xˢ`, `m ≥ 2`. -/
theorem sum_ι_pow_mul_fischerZonal_mul_ι_pow (hm : 2 ≤ m) (p : ℕ) (u x : EuclideanPoint m) :
    ∑ s ∈ range (p + 1), ιₘ u ^ s * fischerZonal m p s u x * ιₘ x ^ s =
      algebraMap ℝ _ ((u ⬝ᵥ x) ^ p / p.factorial) := by
  unfold fischerZonal
  by_cases h : m = 2
  · simp only [h, ↓reduceIte]; exact sum_ι_pow_mul_planeZonal_mul_ι_pow p u x
  · simp only [h, ↓reduceIte]; exact sum_ι_pow_mul_fischerZonalMonogenic_mul_ι_pow (by omega) p u x

/-! ## The zonal monogenics as smooth functions -/

theorem cliffordCFun_mem_cliffordSmoothFun {F : EuclideanPoint m → EuclideanCliffordAlgebra m} (hF : CliffordSmooth F) :
    cliffordCFun F ∈ cliffordSmoothFun m :=
  mem_cliffordSmoothFun.2 ((cliffordCoordsC m).contDiff.comp
    (hF.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m => ℝ)).contDiff))

variable (m) in
/-- `x ↦ Z_{p,s}(x, t)` in `ℂ_m`, a smooth function. -/
def zonalSmoothC (p s : ℕ) (t : E) : cliffordSmoothFun m :=
  ⟨cliffordCFun fun y => fischerZonal m p s y (WithLp.ofLp t),
    cliffordCFun_mem_cliffordSmoothFun (smoothMonogenic_fischerZonal p s (WithLp.ofLp t)).1⟩

theorem zonalSmoothC_apply (p s : ℕ) (t x : E) :
    zonalSmoothC m p s t x = cliffordC m (fischerZonal m p s (WithLp.ofLp x) (WithLp.ofLp t)) := rfl

theorem dirac_smul_zonalSmoothC (p s : ℕ) (t : E) : (𝔖).dirac • zonalSmoothC m p s t = 0 := by
  rw [Module.End.smul_def]
  refine cliffordSmoothFun.ext fun ξ => ?_
  have h := smoothMonogenic_fischerZonal (m := m) p s (WithLp.ofLp t)
  rw [smoothDiracWeylC_dirac_apply', cliffordSmoothFun.zero_apply]
  change diracC m (cliffordCFun fun y => fischerZonal m p s y (WithLp.ofLp t)) ξ = 0
  rw [diracC_cliffordCFun h.1, h.2]
  exact map_zero _

theorem euler_smul_zonalSmoothC (p s : ℕ) (t : E) :
    (𝔖).euler • zonalSmoothC m p s t = (p - s) • zonalSmoothC m p s t := by
  rw [Module.End.smul_def]
  refine cliffordSmoothFun.ext fun ξ => ?_
  rw [smoothDiracWeylC_euler_apply]
  have hline : HasDerivAt (fun r : ℝ => zonalSmoothC m p s t (ξ + r • ξ))
      (((p - s : ℕ) : ℝ) • zonalSmoothC m p s t ξ) 0 := by
    have e : (fun r : ℝ => zonalSmoothC m p s t (ξ + r • ξ)) =
        fun r : ℝ => (1 + r) ^ (p - s) • zonalSmoothC m p s t ξ := by
      funext r
      rw [show ξ + r • ξ = (1 + r) • ξ by rw [add_smul, one_smul], zonalSmoothC_apply, zonalSmoothC_apply,
        WithLp.ofLp_smul, fischerZonal_smul_left, map_smul]
    rw [e]
    have h := ((hasDerivAt_id (0 : ℝ)).const_add 1).pow (p - s)
    simpa using h.smul_const (zonalSmoothC m p s t ξ)
  rw [fderiv_apply_eq_of_hasDerivAt_lineC ((cliffordSmoothFun.differentiable _) ξ) hline, Nat.cast_smul_eq_nsmul]
  rfl

/-! ## Pointwise evaluations -/

theorem pos_pow_smul_apply_of_eq {g : cliffordSmoothFun m} {x : E} {c : EuclideanCliffordAlgebra m}
    (hg : g x = cliffordC m c) (n : ℕ) : (((𝔖).pos ^ n) • g) x = cliffordC m (ιₘ (WithLp.ofLp x) ^ n * c) := by
  induction n with
  | zero => rw [pow_zero, one_smul, hg, pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_smul, Module.End.smul_def, smoothDiracWeylC_pos_apply', ih, cliffordVecCL_apply,
      euclideanVec, cliffordCoordMul_cliffordC, pow_succ', mul_assoc]

theorem aeval_pos_smul_apply_of_eq {g : cliffordSmoothFun m} {x : E} {c : EuclideanCliffordAlgebra m}
    (hg : g x = cliffordC m c) (L : ℝ[X]) :
    (aeval (𝔖).pos (L.map (algebraMap ℝ ℂ)) • g) x = cliffordC m (aeval (ιₘ (WithLp.ofLp x)) L * c) := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, Finset.sum_smul, cliffordSmoothFun.sum_apply, Finset.sum_mul,
    map_sum, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_assoc, cliffordSmoothFun.smul_apply, pos_pow_smul_apply_of_eq hg, coeff_map, smul_mul_assoc, map_smul]
  rfl

/-- `⟨x, t⟩` as an operator. -/
abbrev innerOpC (t : E) : Module.End ℂ (cliffordSmoothFun m) := (𝔖).linForm fun j => (((WithLp.ofLp t) j : ℝ) : ℂ)

theorem innerOpC_apply (t : E) (g : cliffordSmoothFun m) (x : E) :
    (innerOpC t g) x = ((⟪x, t⟫ : ℝ) : ℂ) • g x := by
  rw [innerOpC, DiracWeylSystem.linForm, LinearMap.sum_apply, cliffordSmoothFun.sum_apply]
  simp only [LinearMap.smul_apply, cliffordSmoothFun.smul_apply, smoothDiracWeylC_X_apply, smul_smul,
    ← Finset.sum_smul]
  congr 1
  rw [PiLp.inner_apply]
  push_cast
  simp only [RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast; ring

theorem innerOpC_pow_smul_apply (t : E) (q : ℕ) (g : cliffordSmoothFun m) (x : E) :
    ((innerOpC t ^ q) • g) x = ((⟪x, t⟫ : ℝ) : ℂ) ^ q • g x := by
  induction q with
  | zero => rw [pow_zero, one_smul, pow_zero, one_smul]
  | succ q ih => rw [pow_succ', mul_smul, Module.End.smul_def, innerOpC_apply, ih, smul_smul, pow_succ']

theorem innerOpC_vecConst (t : E) :
    (𝔖).vecConst (fun j => (((WithLp.ofLp t) j : ℝ) : ℂ)) = smoothVecMulC m t := rfl

/-! ## The exponential series shifted by `b` -/

theorem hasSum_descFactorial_div_factorial (b : ℕ) (z : ℂ) :
    HasSum (fun p : ℕ => ((p.descFactorial b : ℂ) / p.factorial) * z ^ (p - b)) (Complex.exp z) := by
  refine (hasSum_nat_add_iff' b).mp ?_
  have h0 : ∑ i ∈ range b, ((i.descFactorial b : ℂ) / i.factorial) * z ^ (i - b) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [Nat.descFactorial_eq_zero_iff_lt.2 (Finset.mem_range.1 hi), Nat.cast_zero, zero_div, zero_mul]
  rw [h0, sub_zero]
  have he := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Complex.exp_eq_exp_ℂ] at he
  convert he using 1
  funext q
  rw [Nat.add_sub_cancel]
  have hf := Nat.factorial_mul_descFactorial (Nat.le_add_left b q)
  rw [Nat.add_sub_cancel] at hf
  have hq : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast q.factorial_ne_zero
  have hqb : ((q + b).factorial : ℂ) ≠ 0 := by exact_mod_cast (q + b).factorial_ne_zero
  rw [← hf, Nat.cast_mul]
  field_simp

/-! ## The zonal expansion -/

theorem pos_mul_smoothRightMulC (b : EuclideanCliffordAlgebra m) :
    (𝔖).pos * smoothRightMulC m b = smoothRightMulC m b * (𝔖).pos :=
  LinearMap.ext fun g => cliffordSmoothFun.ext fun ξ => by
    simp only [mul_apply_eq_comp, smoothDiracWeylC_pos_apply', smoothRightMulC_apply, cliffordVecCL_apply,
      euclideanVec, cliffordCoordMul_cliffordC_left, cliffordMulC_cliffordMulRightC]

theorem ring_sub_zero_sub {R : Type*} [Ring R] (a b : R) : a - 0 - b = a - b := by rw [sub_zero]

theorem ring_sub_right_comm' {R : Type*} [Ring R] (a b c : R) : a - b - c = a - c - b := sub_right_comm a b c

theorem twoIndexCreation_zero_eq : twoIndexCreation m 0 = (𝔖).pos - (𝔖).dirac := by
  rw [twoIndexCreation, smoothVecMulC_zero, smul_zero]
  exact ring_sub_zero_sub (R := Module.End ℂ (cliffordSmoothFun m)) _ _

theorem twoIndexCreation_eq_sub (t : E) :
    twoIndexCreation m t = twoIndexCreation m 0 - Complex.I • smoothVecMulC m t := by
  rw [twoIndexCreation_zero_eq, twoIndexCreation]
  exact ring_sub_right_comm' (R := Module.End ℂ (cliffordSmoothFun m)) _ _ _

theorem twoIndexCreation_zero_mul_innerOpC (t : E) :
    twoIndexCreation m 0 * innerOpC t = innerOpC t * twoIndexCreation m 0 - smoothVecMulC m t := by
  rw [twoIndexCreation_zero_eq, ← innerOpC_vecConst]
  exact (𝔖).sub_dirac_mul_linForm _

/-- `H_{k,ℓ}(x, t) = (−i)ˡ ∑_{b ≤ k} iᵇ (B_{k,b} xˡ)(x)`. -/
theorem twoIndexHermite_eq_sum_commCoeff (k ℓ : ℕ) (x t : E) :
    twoIndexHermite m k ℓ x t = (-Complex.I) ^ ℓ • ∑ b ∈ range (k + 1), Complex.I ^ b •
      ((DiracWeylSystem.commCoeff (twoIndexCreation m 0) (smoothVecMulC m t) k b) • (((𝔖).pos ^ ℓ) •
        smoothOneC m)) x := by
  have hpow : twoIndexCreation m t ^ k = ∑ b ∈ range (k + 1), Complex.I ^ b •
      DiracWeylSystem.commCoeff (twoIndexCreation m 0) (smoothVecMulC m t) k b := by
    rw [twoIndexCreation_eq_sub]
    exact DiracWeylSystem.ring_sub_smul_pow (R := Module.End ℂ (cliffordSmoothFun m)) _ _ k
  rw [twoIndexHermite, twoIndexHermiteSmooth, hpow, map_smul, LinearMap.sum_apply, cliffordSmoothFun.smul_apply,
    cliffordSmoothFun.sum_apply]
  congr 1

/-- `(x − ∂)ᵏ (⟨x, t⟩ᵖ xˡ)(x) = ∑_{b ≤ k} (p)_b ⟨x, t⟩^{p−b} (B_{k,b} xˡ)(x)`. -/
theorem twoIndexCreation_zero_pow_innerOpC_pow_apply (k ℓ p : ℕ) (x t : E) :
    ((twoIndexCreation m 0 ^ k) • ((innerOpC t ^ p) • (((𝔖).pos ^ ℓ) • smoothOneC m))) x =
      ∑ b ∈ range (k + 1), ((p.descFactorial b : ℂ) * ((⟪x, t⟫ : ℝ) : ℂ) ^ (p - b)) •
        ((DiracWeylSystem.commCoeff (twoIndexCreation m 0) (smoothVecMulC m t) k b) • (((𝔖).pos ^ ℓ) •
          smoothOneC m)) x := by
  rw [← mul_smul, DiracWeylSystem.ring_pow_mul_pow_of_commutator (twoIndexCreation_zero_mul_innerOpC t)
    ((𝔖).vecConst_mul_linForm _ _) k p, Finset.sum_smul, cliffordSmoothFun.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_assoc, mul_smul, ← Nat.cast_smul_eq_nsmul ℂ, cliffordSmoothFun.smul_apply, innerOpC_pow_smul_apply,
    smul_smul]
  rfl

/-- **The Fischer expansion as smooth functions**: `⟨x, t⟩ᵖ = p! ∑_{s ≤ p} xˢ Z_{p,s}(x, t) tˢ`, `m ≥ 2`. -/
theorem innerOpC_pow_smul_smoothOneC (hm : 2 ≤ m) (p : ℕ) (t : E) :
    (innerOpC t ^ p) • smoothOneC m = (p.factorial : ℂ) • ∑ s ∈ range (p + 1),
      smoothRightMulC m (ιₘ (WithLp.ofLp t) ^ s) (((𝔖).pos ^ s) • zonalSmoothC m p s t) := by
  refine cliffordSmoothFun.ext fun x => ?_
  rw [innerOpC_pow_smul_apply, smoothOneC_apply, cliffordSmoothFun.smul_apply, cliffordSmoothFun.sum_apply]
  simp only [smoothRightMulC_apply, pos_pow_smul_apply_of_eq (zonalSmoothC_apply _ _ t x), cliffordMulRightC_cliffordC]
  rw [← map_sum, sum_ι_pow_mul_fischerZonal_mul_ι_pow hm, Algebra.algebraMap_eq_smul_one, map_smul,
    ← Complex.coe_smul, smul_smul]
  congr 1
  have hd : (WithLp.ofLp x) ⬝ᵥ (WithLp.ofLp t) = ⟪x, t⟫ := by
    simp [dotProduct, PiLp.inner_apply, mul_comm]
  have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
  rw [hd]
  push_cast
  field_simp

/-- `(x − ∂)ᵏ (xˡ ⟨x, t⟩ᵖ)(x) = p! ∑_{s ≤ p} H*_{k,s+ℓ,p−s}(x) Z_{p,s}(x, t) tˢ`, `m ≥ 2`. -/
theorem twoIndexCreation_zero_pow_smul_zonal (hm : 2 ≤ m) (k ℓ p : ℕ) (x t : E) :
    ((twoIndexCreation m 0 ^ k) • ((innerOpC t ^ p) • (((𝔖).pos ^ ℓ) • smoothOneC m))) x =
      (p.factorial : ℂ) • ∑ s ∈ range (p + 1), cliffordC m (liftedCliffordHermite m (p - s) (s + ℓ) k
        (WithLp.ofLp x) * fischerZonal m p s (WithLp.ofLp x) (WithLp.ofLp t) * ιₘ (WithLp.ofLp t) ^ s) := by
  have hc : Commute ((𝔖).pos ^ ℓ) (innerOpC t ^ p) :=
    (show Commute (𝔖).pos (innerOpC t) from (𝔖).pos_mul_linForm _).pow_pow ℓ p
  have hR : ∀ s, Commute (twoIndexCreation m 0 ^ k * (𝔖).pos ^ ℓ) (smoothRightMulC m (ιₘ (WithLp.ofLp t) ^ s)) :=
    fun s => ((show Commute (twoIndexCreation m 0) _ from twoIndexCreation_mul_smoothRightMulC 0 _).pow_left k).mul_left
      ((show Commute (𝔖).pos _ from pos_mul_smoothRightMulC _).pow_left ℓ)
  rw [← mul_smul (innerOpC t ^ p), ← hc.eq, mul_smul, innerOpC_pow_smul_smoothOneC hm,
    Module.End.smul_def (twoIndexCreation m 0 ^ k), Module.End.smul_def ((𝔖).pos ^ ℓ), map_smul, map_smul, map_sum,
    map_sum, cliffordSmoothFun.smul_apply, cliffordSmoothFun.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : (twoIndexCreation m 0 ^ k) (((𝔖).pos ^ ℓ) (smoothRightMulC m (ιₘ (WithLp.ofLp t) ^ s)
      (((𝔖).pos ^ s) • zonalSmoothC m p s t))) = smoothRightMulC m (ιₘ (WithLp.ofLp t) ^ s)
        (((twoIndexCreation m 0 ^ k * (𝔖).pos ^ ℓ) * (𝔖).pos ^ s) • zonalSmoothC m p s t) := by
    have := congrArg (fun T : Module.End ℂ (cliffordSmoothFun m) => T (((𝔖).pos ^ s) • zonalSmoothC m p s t))
      (hR s).eq
    simp only [mul_apply_eq_comp] at this
    rw [mul_smul, this]
    rfl
  rw [h1, mul_assoc, ← pow_add, add_comm ℓ s, twoIndexCreation_zero_eq, mul_smul,
    DiracWeylSystem.sub_dirac_pow_smul_pos_pow (𝔖) (dirac_smul_zonalSmoothC p s t) (euler_smul_zonalSmoothC p s t),
    smoothRightMulC_apply, aeval_pos_smul_apply_of_eq (zonalSmoothC_apply _ _ t x), cliffordMulRightC_cliffordC]
  rfl

theorem I_pow_mul_descFactorial (p b : ℕ) :
    Complex.I ^ p * (p.descFactorial b : ℂ) = Complex.I ^ b * Complex.I ^ (p - b) * (p.descFactorial b : ℂ) := by
  rcases le_or_gt b p with h | h
  · rw [← pow_add, Nat.add_sub_cancel' h]
  · rw [Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.cast_zero, mul_zero, mul_zero]

/-- **[BDeSDeSS08, §4, pp. 10–11]**: `H_{k,ℓ}(x, t) = (−1)^ℓ ∑ₚ i^{p+ℓ} (∑_{s ≤ p} H*_{k,s+ℓ,p−s}(x) Z_{p,s}(x, t) tˢ)
e^{−i⟨x,t⟩}`, the series in `p` convergent, `m ≥ 2`. -/
theorem hasSum_twoIndexHermite_zonal (hm : 2 ≤ m) (k ℓ : ℕ) (x t : E) :
    HasSum (fun p => ((-1) ^ ℓ * Complex.I ^ (p + ℓ) * Complex.exp (-(((⟪x, t⟫ : ℝ) : ℂ) * Complex.I))) •
        ∑ s ∈ range (p + 1), cliffordC m (liftedCliffordHermite m (p - s) (s + ℓ) k (WithLp.ofLp x) *
          fischerZonal m p s (WithLp.ofLp x) (WithLp.ofLp t) * ιₘ (WithLp.ofLp t) ^ s))
      (twoIndexHermite m k ℓ x t) := by
  set w : ℂ := ((⟪x, t⟫ : ℝ) : ℂ)
  set u : ℕ → V := fun b => ((DiracWeylSystem.commCoeff (twoIndexCreation m 0) (smoothVecMulC m t) k b) •
    (((𝔖).pos ^ ℓ) • smoothOneC m)) x
  set K : ℂ := (-1) ^ ℓ * Complex.I ^ ℓ * Complex.exp (-(w * Complex.I))
  have hterm : ∀ p, ((-1) ^ ℓ * Complex.I ^ (p + ℓ) * Complex.exp (-(w * Complex.I))) •
      ∑ s ∈ range (p + 1), cliffordC m (liftedCliffordHermite m (p - s) (s + ℓ) k (WithLp.ofLp x) *
        fischerZonal m p s (WithLp.ofLp x) (WithLp.ofLp t) * ιₘ (WithLp.ofLp t) ^ s) =
      ∑ b ∈ range (k + 1), (K * Complex.I ^ b) •
        ((((p.descFactorial b : ℂ) / p.factorial) * (Complex.I * w) ^ (p - b)) • u b) := by
    intro p
    have h := (twoIndexCreation_zero_pow_smul_zonal hm k ℓ p x t).symm.trans
      (twoIndexCreation_zero_pow_innerOpC_pow_apply k ℓ p x t)
    have hf : (p.factorial : ℂ) ≠ 0 := by exact_mod_cast p.factorial_ne_zero
    have h' := congrArg (fun v : V => ((p.factorial : ℂ))⁻¹ • v) h
    simp only [smul_smul, inv_mul_cancel₀ hf, one_smul, Finset.smul_sum] at h'
    rw [h', Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    have hI := I_pow_mul_descFactorial p b
    rw [mul_pow]
    linear_combination ((-1) ^ ℓ * Complex.I ^ ℓ * Complex.exp (-(w * Complex.I)) * (p.factorial : ℂ)⁻¹ *
      w ^ (p - b)) * hI
  simp_rw [hterm]
  have hs : HasSum (fun p => ∑ b ∈ range (k + 1), (K * Complex.I ^ b) •
      ((((p.descFactorial b : ℂ) / p.factorial) * (Complex.I * w) ^ (p - b)) • u b))
      (∑ b ∈ range (k + 1), (K * Complex.I ^ b) • (Complex.exp (Complex.I * w) • u b)) :=
    hasSum_sum fun b _ => ((hasSum_descFactorial_div_factorial b (Complex.I * w)).smul_const (u b)).const_smul _
  convert hs using 1
  rw [twoIndexHermite_eq_sum_commCoeff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  rw [show K * Complex.I ^ b * Complex.exp (Complex.I * w) = (-1) ^ ℓ * Complex.I ^ ℓ * Complex.I ^ b *
    (Complex.exp (-(w * Complex.I)) * Complex.exp (Complex.I * w)) by ring, ← Complex.exp_add,
    show -(w * Complex.I) + Complex.I * w = 0 by ring, Complex.exp_zero, mul_one, neg_pow]

end CliffordAnalysis
