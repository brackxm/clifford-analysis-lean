/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hardy.HypersurfaceHilbertL2
public import CliffordAnalysis.Hardy.PoissonBoundedMeans

/-!
# The Szegő and Garabedian kernels of a smooth closed hypersurface

[BDeS08, §§6–9]. For a smooth domain `Ω⁺ = {ρ < 0}` of `ℝ^{n+1}` (`n + 1 ≥ 2`) with the Hilbert
transform `H` on `L²(∂Ω; Cl_{0,n+1})` (`CliffordAnalysis/Hardy/HypersurfaceHilbertL2.lean`), the
Clifford-valued inner product `⟨f, g⟩ = ∫ f̄ g dσ` and the orthogonal projections `P`, `P⊥`, `Q`,
`Q⊥` onto `H₂^±(∂Ω)` and their complements:

* **the Clifford inner product**: additivity, `⟨g, f⟩ = ⟨f, g⟩‾` (`cliffordInnerL2_comm`),
  `⟨ν f, g⟩ = −⟨f, ν g⟩` (`cliffordInnerL2_normalMul_left`), uniqueness of reproducing elements
  (`eq_of_forall_cliffordInnerL2_eq`); an operator commuting with the right multiplications
  `f ↦ f e_T` is adjoint to its adjoint for the Clifford-valued product
  (`cliffordInnerL2_apply_left_of_comm`, `cliffordInnerL2_starProjection`);
* **the Cauchy kernel** `C(ζ, x) = (E(ζ − x) ν(ζ))‾ = ν(ζ) E(ζ − x)` in `L²(∂Ω)`
  (`cauchyKernelFun`, `cauchyKernelL2`), in the printed form `(1/a_m) ν̄(ζ)(x̄ − ζ̄)/|x − ζ|^m`
  (`cauchyKernelFun_eq`), with `⟨C(·, x), u⟩ = C[u](x)` for every square-integrable density
  (`cliffordInnerL2_cauchyKernelL2_boundaryL2`);
* **`H` commutes with right multiplication by monomials and with the main involution**
  (`mulRightMonomialL2_hypersurfaceHilbertL2`, `involuteL2_hypersurfaceHilbertL2`), by uniqueness
  of the extension from the dense class (`hypersurfaceHilbertL2_comm_of_boundaryL2`); hence so do
  `P`, `P⊥`, `Q`, `Q⊥`, which are self-adjoint for the Clifford-valued product
  (`cliffordInnerL2_P_left`, …) and split it: `⟨f, g⟩ = ⟨P f, P g⟩ + ⟨P⊥ f, P⊥ g⟩`
  (`cliffordInnerL2_eq_P_add_Pperp`, `cliffordInnerL2_eq_Q_add_Qperp`);
* **§6, the Szegő kernel** `S(·, x) = P[C(·, x)]` (`szegoKernelL2`), the unique reproducing
  element of `H₂⁺(∂Ω)` (`existsUnique_szegoKernelL2`, Proposition 6.1), reproducing `M∞(Ω⁺)`
  pointwise (`cliffordInnerL2_szegoKernelL2_monogenicInner`), the kernel of `P`
  (`cliffordInnerL2_szegoKernelL2_eq_P`); `S(y, x) = C[S(·, x)](y)` (`hypersurfaceSzegoKernel`)
  is Hermitian symmetric (`hypersurfaceSzegoKernel_symm`, Proposition 6.2);
  `∫ S(ζ, x)‾ dσ(ζ) = 1` (`integral_cliffordConj_szegoKernelL2`), `[S(x, x)]₀ = ‖S(·, x)‖² > 0`
  (`cliffordScalarCoord_hypersurfaceSzegoKernel_self_pos`); `S(·, x)` and `S(x, x)` are even
  (`involuteL2_szegoKernelL2`), so `S(x, x)` has no parts of grade `1`, `2`, `3`
  (`coord_hypersurfaceSzegoKernel_self_eq_zero`) and is the positive real `‖S(·, x)‖²` for
  `m ≤ 3` (`hypersurfaceSzegoKernel_self_eq_algebraMap`, Proposition 6.3); for every `m`,
  `S(x, x) > 0` in the Clifford `*`-order, `[c̄ S(x, x) c]₀ = ‖S(·, x) c‖² > 0` for `c ≠ 0`
  (`hypersurfaceSzegoKernel_self_pos`, with `⟨f a, g b⟩ = ā ⟨f, g⟩ b`,
  `cliffordInnerL2_mulRightL2`);
* **(6.1)**: `C[f](x) = ⟨S(·, x), P f⟩ + ⟨P⊥ C(·, x), P⊥ f⟩` (`cliffordInnerL2_cauchyKernelL2_eq`);
  for `x ∈ Ω⁻`, `C(·, x) ⊥ H₂⁺(∂Ω)`, `S(·, x) = 0`, `P⊥ C = C` and `E(ζ − x) ∈ H₂⁺(∂Ω)`
  (`cauchyKernelL2_mem_hardyPlusBoundary_orthogonal`, `szegoKernelL2_of_mem_domainOuter`,
  `fundamentalSolution_sub_mem_hardyPlusBoundary`);
* **§8**: `T(·, x) = −Q[C(·, x)]` (`szegoKernelOuterL2`) with `⟨T, g̃⟩ = C[−g̃](x)` on `H₂⁻(∂Ω)`,
  `⟨T, f⟩ = C[−Q f](x)`, `⟨T(·, x), g|∂Ω⟩ = g(x)` on `M∞(Ω⁻)` for `x ∈ Ω⁻`; for `x ∈ Ω⁺`,
  `C(·, x) ⊥ H₂⁻(∂Ω)`, `C[f](x) = ⟨Q⊥ C, Q⊥ f⟩` and `E(ζ − x) ∈ H₂⁻(∂Ω)`;
* **§9, the Garabedian kernel** `L(·, x) = ν S(·, x) ∈ H₂⁺(∂Ω)⊥` (`garabedianKernelL2`),
  `L = P⊥[ν C] = P⊥[E(x − ·)]`, `ν C(·, x) = E(x − ·) ∈ H₂⁻(∂Ω)` for `x ∈ Ω⁺`, and
  `C[ν h](x) = ⟨S, ν h⟩ = −⟨L, h⟩` for `h ⊥ H₂⁺` (`cliffordInnerL2_cauchyKernelL2_normalMul`);
* **§7**: `ν ∈ H₂⁺(∂Ω)⊥`, `H*ν = −ν`, `‖ν‖² = ⟨1, 1⟩ = σ(∂Ω)`, `⟪ν, Hν⟫ = −σ(∂Ω)`,
  `‖Hν‖ = ‖H*1‖`, and `A = ½(H − H*)` the non-singular Kerzman–Stein operator
  (`kerzmanSteinOp_eq_half_smul`).

Errata and departures:
* Proposition 6.1 prints `S = P[(1/a_m) ν(ζ)(ζ − x)/|ζ − x|^m]`; that kernel is `−C(·, x)`, so
  its projection is `−S(·, x) ≠ S(·, x)` for `x ∈ Ω⁺` (`P_szegoPrintedFun_ne`).
* Proposition 6.3 argues that `S` is parabivector valued, so `S̄ S = |S|²`; for `m ≥ 4` this is
  not available (`S` is only shown even, and `S̄ S = |S|²` fails for parabivectors in `m = 4`,
  `not_forall_parabivector_cliffordConj_mul_self_eq_algebraMap`). Here `S(x, x) > 0` is proved
  as a real number for `m ≤ 3`, and for every `m` in the Clifford `*`-order; for every `m`,
  `S(x, x)` is even, self-conjugate, without parts of grade `1`–`3`, with scalar part
  `‖S(·, x)‖² > 0`; whether it is a real number for `m ≥ 4` is open.
* The pointwise identification of `g ∈ H₂^±(∂Ω)` with `C[±g]` is kept as the inner product
  `⟨C(·, x), g⟩`, equal to `C[u](x)` for `g = [u]` (`cliffordInnerL2_cauchyKernelL2_boundaryL2`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Metric Set InnerProductSpace
open scoped ContDiff NNReal ENNReal

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## The Clifford-valued inner product -/

section CliffordInner

variable {m : ℕ} {D : SmoothDomain m}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "κ" => cliffordEuclideanCoord m

/-- Two Clifford inner products agree when all their components `⟪f e_T, g⟫` agree. -/
theorem cliffordInnerL2_eq_of_forall_inner {f g f' g' : HypersurfaceL2 D}
    (h : ∀ T, ⟪mulRightL2 D (euclideanCliffordMonomial m T) f, g⟫_ℝ =
      ⟪mulRightL2 D (euclideanCliffordMonomial m T) f', g'⟫_ℝ) :
    cliffordInnerL2 D f g = cliffordInnerL2 D f' g' :=
  (𝔈).injective (funext fun T => by rw [coord_cliffordInnerL2, coord_cliffordInnerL2, h T])

/-- `⟨f, g + h⟩ = ⟨f, g⟩ + ⟨f, h⟩`. -/
theorem cliffordInnerL2_add_right (f g h : HypersurfaceL2 D) :
    cliffordInnerL2 D f (g + h) = cliffordInnerL2 D f g + cliffordInnerL2 D f h :=
  (𝔈).injective (funext fun T => by
    rw [map_add, Pi.add_apply, coord_cliffordInnerL2, coord_cliffordInnerL2,
      coord_cliffordInnerL2, inner_add_right])

/-- `⟨f + g, h⟩ = ⟨f, h⟩ + ⟨g, h⟩`. -/
theorem cliffordInnerL2_add_left (f g h : HypersurfaceL2 D) :
    cliffordInnerL2 D (f + g) h = cliffordInnerL2 D f h + cliffordInnerL2 D g h :=
  (𝔈).injective (funext fun T => by
    rw [map_add, Pi.add_apply, coord_cliffordInnerL2, coord_cliffordInnerL2,
      coord_cliffordInnerL2, map_add, inner_add_left])

/-- `⟨f, −g⟩ = −⟨f, g⟩`. -/
theorem cliffordInnerL2_neg_right (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D f (-g) = -cliffordInnerL2 D f g :=
  (𝔈).injective (funext fun T => by
    rw [map_neg, Pi.neg_apply, coord_cliffordInnerL2, coord_cliffordInnerL2, inner_neg_right])

/-- `⟨−f, g⟩ = −⟨f, g⟩`. -/
theorem cliffordInnerL2_neg_left (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (-f) g = -cliffordInnerL2 D f g :=
  (𝔈).injective (funext fun T => by
    rw [map_neg, Pi.neg_apply, coord_cliffordInnerL2, coord_cliffordInnerL2, map_neg,
      inner_neg_left])

/-- `⟨f, 0⟩ = 0`. -/
theorem cliffordInnerL2_zero_right (f : HypersurfaceL2 D) : cliffordInnerL2 D f 0 = 0 :=
  (𝔈).injective (funext fun T => by
    rw [map_zero, Pi.zero_apply, coord_cliffordInnerL2, inner_zero_right])

/-- `⟨0, g⟩ = 0`. -/
theorem cliffordInnerL2_zero_left (g : HypersurfaceL2 D) : cliffordInnerL2 D 0 g = 0 :=
  (𝔈).injective (funext fun T => by
    rw [map_zero, Pi.zero_apply, coord_cliffordInnerL2, map_zero, inner_zero_left])

/-- `cliffordConj (κ⁻¹ v) = κ⁻¹ (conj v)`. -/
theorem cliffordConj_cliffordEuclideanCoord_symm (v : EuclideanSpace ℝ (Finset (Fin m))) :
    cliffordConj ((κ).symm v) = (κ).symm (cliffordConjE2 m v) := by
  obtain ⟨a, rfl⟩ := (κ).surjective v
  rw [cliffordConjE2_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- **Hermitian symmetry of the Clifford inner product**: `⟨g, f⟩ = ⟨f, g⟩‾`. -/
theorem cliffordInnerL2_comm (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D g f = cliffordConj (cliffordInnerL2 D f g) := by
  rw [cliffordInnerL2, cliffordInnerL2, cliffordConj_cliffordEuclideanCoord_symm,
    ← (cliffordConjE2 m).integral_comp_comm (integrable_cliffordConj_mul_of_memLp f g)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  obtain ⟨a, ha⟩ := (κ).surjective (f ζ)
  obtain ⟨b, hb⟩ := (κ).surjective (g ζ)
  simp only [← ha, ← hb, cliffordConjE2_apply, cliffordMulE2_apply, cliffordConj_mul,
    cliffordConj_cliffordConj]

/-- **The normal moves across the Clifford inner product**: `⟨ν f, g⟩ = −⟨f, ν g⟩`. -/
theorem cliffordInnerL2_normalMul_left (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (normalMul D f) g = -cliffordInnerL2 D f (normalMul D g) := by
  rw [cliffordInnerL2, cliffordInnerL2, ← map_neg, ← integral_neg]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [normalMul_ae_eq D f, normalMul_ae_eq D g] with ζ h1 h2
  rw [h1, h2]
  obtain ⟨a, ha⟩ := (κ).surjective (f ζ)
  obtain ⟨b, hb⟩ := (κ).surjective (g ζ)
  simp only [← ha, ← hb, normalMulE2_apply, cliffordConjE2_apply, cliffordMulE2_apply,
    cliffordConj_mul, cliffordConj_cliffordNormal, mul_neg, map_neg]
  rw [neg_apply, cliffordMulE2_apply, mul_assoc]

/-- `⟨ν f, ν g⟩ = ⟨f, g⟩`. -/
theorem cliffordInnerL2_normalMul_normalMul (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (normalMul D f) (normalMul D g) = cliffordInnerL2 D f g := by
  rw [cliffordInnerL2_normalMul_left, normalMul_normalMul, cliffordInnerL2_neg_right, neg_neg]

/-- **Operators commuting with the right multiplications are adjoint for the Clifford inner
product**: if `A (f e_T) = (A f) e_T` for every monomial, `⟨A f, g⟩ = ⟨f, A* g⟩`. -/
theorem cliffordInnerL2_apply_left_of_comm (A : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D)
    (hA : ∀ T f, A (mulRightMonomialL2 D T f) = mulRightMonomialL2 D T (A f))
    (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (A f) g = cliffordInnerL2 D f (ContinuousLinearMap.adjoint A g) :=
  cliffordInnerL2_eq_of_forall_inner fun T => by
    rw [← mulRightMonomialL2_apply, ← mulRightMonomialL2_apply, ← hA,
      ContinuousLinearMap.adjoint_inner_right]

/-- **Orthogonal projections commuting with the right multiplications are self-adjoint for
the Clifford inner product**: `⟨π f, g⟩ = ⟨f, π g⟩`. -/
theorem cliffordInnerL2_starProjection (K : Submodule ℝ (HypersurfaceL2 D))
    [K.HasOrthogonalProjection]
    (hK : ∀ T f, K.starProjection (mulRightMonomialL2 D T f) =
      mulRightMonomialL2 D T (K.starProjection f)) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (K.starProjection f) g = cliffordInnerL2 D f (K.starProjection g) :=
  cliffordInnerL2_eq_of_forall_inner fun T => by
    rw [← mulRightMonomialL2_apply, ← mulRightMonomialL2_apply, ← hK,
      Submodule.inner_starProjection_left_eq_right]

/-- **Reproducing elements are unique**: if `S, S' ∈ K` have the same Clifford inner products
with every `g ∈ K`, then `S = S'` (already the scalar parts force it). -/
theorem eq_of_forall_cliffordInnerL2_eq {K : Submodule ℝ (HypersurfaceL2 D)}
    {S S' : HypersurfaceL2 D} (hS : S ∈ K) (hS' : S' ∈ K)
    (h : ∀ g ∈ K, cliffordInnerL2 D S g = cliffordInnerL2 D S' g) : S = S' := by
  have h0 := congrArg (cliffordScalarCoord m) (h (S - S') (K.sub_mem hS hS'))
  rw [cliffordScalarCoord_cliffordInnerL2, cliffordScalarCoord_cliffordInnerL2, ← sub_eq_zero,
    ← inner_sub_left] at h0
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-- Right multiplication by `1` is the identity on `L²(∂Ω)`. -/
theorem mulRightL2_one (f : HypersurfaceL2 D) : mulRightL2 D 1 f = f := by
  refine Lp.ext ?_
  filter_upwards [mulRightL2_ae_eq D 1 f] with ζ h1
  rw [h1]
  obtain ⟨c, hc⟩ := (κ).surjective (f ζ)
  rw [← hc, mulRightE2_apply, mul_one]

/-- **Right constants move across the Clifford inner product**:
`⟨f a, g b⟩ = ā ⟨f, g⟩ b`. -/
theorem cliffordInnerL2_mulRightL2 (a b : EuclideanCliffordAlgebra m) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (mulRightL2 D a f) (mulRightL2 D b g) =
      cliffordConj a * cliffordInnerL2 D f g * b := by
  set L : EuclideanSpace ℝ (Finset (Fin m)) →L[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
    LinearMap.toContinuousLinearMap ((κ).toLinearMap ∘ₗ
      (LinearMap.mulLeft ℝ (cliffordConj a) ∘ₗ LinearMap.mulRight ℝ b) ∘ₗ (κ).symm.toLinearMap)
  have hL : ∀ v, (κ).symm (L v) = cliffordConj a * (κ).symm v * b := fun v => by
    simp [L, mul_assoc]
  rw [cliffordInnerL2, cliffordInnerL2, ← hL,
    ← L.integral_comp_comm (integrable_cliffordConj_mul_of_memLp f g)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [mulRightL2_ae_eq D a f, mulRightL2_ae_eq D b g] with ζ h1 h2
  rw [h1, h2]
  obtain ⟨c, hc⟩ := (κ).surjective (f ζ)
  obtain ⟨d, hd⟩ := (κ).surjective (g ζ)
  simp only [← hc, ← hd, mulRightE2_apply, cliffordConjE2_apply, cliffordMulE2_apply,
    cliffordConj_mul]
  simp [L, mul_assoc]

/-- `⟨f a, g⟩ = ā ⟨f, g⟩`. -/
theorem cliffordInnerL2_mulRightL2_left (a : EuclideanCliffordAlgebra m) (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D (mulRightL2 D a f) g = cliffordConj a * cliffordInnerL2 D f g := by
  have h := cliffordInnerL2_mulRightL2 (D := D) a 1 f g
  rwa [mulRightL2_one, mul_one] at h

end CliffordInner

/-! ## The main involution -/

section Involute

variable {m : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv m
local notation "κ" => cliffordEuclideanCoord m
local notation "α" => CliffordAlgebra.involute (Q := euclideanQuadraticForm m)

/-- The main involution commutes with the conjugation. -/
theorem cliffordConj_involute (a : EuclideanCliffordAlgebra m) :
    cliffordConj (α a) = α (cliffordConj a) := by
  rw [cliffordConj_apply, cliffordConj_apply, CliffordAlgebra.reverse_involute]

/-- The main involution fixes the scalar part: `[a']₀ = [a]₀`. -/
theorem cliffordScalarCoord_involute (a : EuclideanCliffordAlgebra m) :
    cliffordScalarCoord m (α a) = cliffordScalarCoord m a := by
  conv_lhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  conv_rhs => rw [← (euclideanCliffordBasis m).sum_repr a]
  simp only [map_sum, map_smul, euclideanCliffordBasis_eq_monomial,
    involute_euclideanCliffordMonomial]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s = ∅
  · subst hs
    simp
  · have h0 : cliffordScalarCoord m (euclideanCliffordMonomial m s) = 0 := by
      rw [cliffordScalarCoord_euclideanCliffordMonomial, ite_eq_right_iff.2 fun h => absurd h hs]
    rw [h0, smul_zero, smul_zero]

/-- **The main involution in coordinates**: `(a')_T = (−1)^{|T|} a_T`. -/
theorem euclideanCliffordCoordinateEquiv_involute (a : EuclideanCliffordAlgebra m)
    (T : Finset (Fin m)) : 𝔈 (α a) T = (-1 : ℝ) ^ T.card * 𝔈 a T := by
  rw [euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
    euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
    ← cliffordScalarCoord_involute, map_mul, CliffordAlgebra.involute_involute,
    ← cliffordConj_involute, involute_euclideanCliffordMonomial, map_smul, smul_mul_assoc,
    map_smul, smul_eq_mul]

/-- **The conjugation in coordinates**: `(ā)_T = (−1)^{|T| + C(|T|, 2)} a_T`. -/
theorem euclideanCliffordCoordinateEquiv_cliffordConj (a : EuclideanCliffordAlgebra m)
    (T : Finset (Fin m)) :
    𝔈 (cliffordConj a) T = (-1 : ℝ) ^ (T.card + T.card.choose 2) * 𝔈 a T := by
  have he : euclideanCliffordMonomial m T = ((-1 : ℝ) ^ (T.card + T.card.choose 2)) •
      cliffordConj (euclideanCliffordMonomial m T) := by
    rw [cliffordConj_euclideanCliffordMonomial, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_smul]
  rw [euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
    euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
    ← cliffordScalarCoord_cliffordConj, cliffordConj_mul, cliffordConj_cliffordConj,
    cliffordConj_cliffordConj, cliffordScalarCoord_mul_comm]
  conv_lhs => rw [he]
  rw [smul_mul_assoc, map_smul, smul_eq_mul]

/-- **Even self-conjugate Clifford numbers have no parts of grade `1`, `2`, `3`**: if `a' = a`
and `ā = a`, then `a_T = 0` for `1 ≤ |T| ≤ 3` (the signs of the main involution and the
conjugation are `(−1)^k` and `(−1)^{k(k+1)/2}`). -/
theorem euclideanCliffordCoordinateEquiv_eq_zero_of_involute_of_cliffordConj
    {a : EuclideanCliffordAlgebra m} (ha : α a = a) (hc : cliffordConj a = a)
    {T : Finset (Fin m)} (h1 : 1 ≤ T.card) (h3 : T.card ≤ 3) : 𝔈 a T = 0 := by
  have hi := euclideanCliffordCoordinateEquiv_involute a T
  have hcj := euclideanCliffordCoordinateEquiv_cliffordConj a T
  rw [ha] at hi
  rw [hc] at hcj
  interval_cases h : T.card
  · norm_num at hi; linarith
  · norm_num at hcj; linarith
  · norm_num at hi; linarith

/-- **In dimension `m ≤ 3` an even self-conjugate Clifford number is a real scalar**. -/
theorem eq_algebraMap_of_involute_of_cliffordConj (hm : m ≤ 3) {a : EuclideanCliffordAlgebra m}
    (ha : α a = a) (hc : cliffordConj a = a) :
    a = algebraMap ℝ _ (cliffordScalarCoord m a) := by
  refine (𝔈).injective (funext fun T => ?_)
  rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, ← euclideanCliffordBasis_empty,
    euclideanCliffordCoordinateEquiv_basis_apply, smul_eq_mul]
  by_cases hT : T = ∅
  · subst hT
    rw [ite_eq_left_iff.2 fun h => absurd rfl h, mul_one,
      euclideanCliffordCoordinateEquiv_apply_eq_cliffordScalarCoord,
      euclideanCliffordMonomial_empty, cliffordConj_one, one_mul]
  · rw [ite_eq_right_iff.2 fun h => absurd h.symm hT, mul_zero]
    exact euclideanCliffordCoordinateEquiv_eq_zero_of_involute_of_cliffordConj ha hc
      (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hT))
      ((T.card_le_univ.trans_eq (Fintype.card_fin m)).trans hm)

variable (m) in
/-- **The main involution** `a ↦ a'` on the Euclidean coordinates, a linear isometry. -/
def involuteE2 : EuclideanSpace ℝ (Finset (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Finset (Fin m)) :=
  LinearEquiv.isometryOfInner
    ((κ).symm ≪≫ₗ (CliffordAlgebra.involuteEquiv (Q := euclideanQuadraticForm m)).toLinearEquiv
      ≪≫ₗ κ) fun v w => by
    obtain ⟨a, rfl⟩ := (κ).surjective v
    obtain ⟨b, rfl⟩ := (κ).surjective w
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, AlgEquiv.toLinearEquiv_apply,
      CliffordAlgebra.involuteEquiv_apply, inner_cliffordEuclideanCoord, cliffordConj_involute,
      ← map_mul, cliffordScalarCoord_involute]

/-- `involuteE2` is the main involution. -/
theorem involuteE2_apply (a : EuclideanCliffordAlgebra m) : involuteE2 m (κ a) = κ (α a) := by
  simp [involuteE2]

variable (D : SmoothDomain m)

/-- **The main involution** `f ↦ f'` on `L²(∂Ω)`, a unitary operator. -/
def involuteL2 : HypersurfaceL2 D ≃ₗᵢ[ℝ] HypersurfaceL2 D :=
  lpCompLinearIsometryEquiv (involuteE2 m)

/-- The class `f'` is represented by `f'`. -/
theorem involuteL2_ae_eq (f : HypersurfaceL2 D) :
    involuteL2 D f =ᵐ[D.surfaceMeasure] fun ζ => involuteE2 m (f ζ) :=
  lpCompLinearIsometryEquiv_ae_eq _ f

variable {D}

/-- The main involution on classes of functions. -/
theorem involuteL2_boundaryL2 {u : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure) :
    involuteL2 D (boundaryL2 D u) = boundaryL2 D (fun ζ => α (u ζ)) := by
  have hua : MemLp (fun ζ => κ (α (u ζ))) 2 D.surfaceMeasure :=
    ((involuteE2 m).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' hu).ae_eq
      (Eventually.of_forall fun ζ => by
        simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, involuteE2_apply])
  refine Lp.ext ?_
  filter_upwards [involuteL2_ae_eq D (boundaryL2 D u), boundaryL2_ae_eq hu,
    boundaryL2_ae_eq hua] with ζ h1 h2 h3
  rw [h1, h3, h2, involuteE2_apply]

/-- **The main involution is multiplicative for the Clifford inner product**:
`⟨f, g⟩' = ⟨f', g'⟩`. -/
theorem involute_cliffordInnerL2 (f g : HypersurfaceL2 D) :
    α (cliffordInnerL2 D f g) = cliffordInnerL2 D (involuteL2 D f) (involuteL2 D g) := by
  have hs : ∀ v, α ((κ).symm v) = (κ).symm (involuteE2 m v) := fun v => by
    obtain ⟨a, rfl⟩ := (κ).surjective v
    rw [involuteE2_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hc := (involuteE2 m).toContinuousLinearEquiv.integral_comp_comm (μ := D.surfaceMeasure)
    (fun ζ => cliffordMulE2 m (cliffordConjE2 m (f ζ)) (g ζ))
  simp only [LinearIsometryEquiv.coe_toContinuousLinearEquiv] at hc
  rw [cliffordInnerL2, cliffordInnerL2, hs, ← hc]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [involuteL2_ae_eq D f, involuteL2_ae_eq D g] with ζ h1 h2
  rw [h1, h2]
  obtain ⟨a, ha⟩ := (κ).surjective (f ζ)
  obtain ⟨b, hb⟩ := (κ).surjective (g ζ)
  simp only [← ha, ← hb, cliffordConjE2_apply, cliffordMulE2_apply, involuteE2_apply, map_mul,
    cliffordConj_involute]

end Involute

/-! ## The Cauchy kernel as an element of `L²(∂Ω)` -/

section CauchyKernel

variable {n : ℕ} (D : SmoothDomain (n + 1))

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "ι" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "α" => CliffordAlgebra.involute (Q := euclideanQuadraticForm (n + 1))

/-- **The Cauchy kernel** `C(ζ, x) = (E(ζ − x) ν(ζ))‾` [BDeS08, p. 4], so that the Cauchy
integral is `C[u](x) = ⟨C(·, x), u⟩ = ∫ C(ζ, x)‾ u(ζ) dσ(ζ)`. -/
def cauchyKernelFun (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanCliffordAlgebra (n + 1) :=
  cliffordConj (fundamentalSolution (n + 1) (𝔢 ζ - x) * cliffordNormal D ζ)

/-- **`C(ζ, x) = ν(ζ) E(ζ − x)`** [BDeS08, p. 11]. -/
theorem cauchyKernelFun_eq_normal_mul (x : EuclideanPoint (n + 1))
    (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    cauchyKernelFun D x ζ = cliffordNormal D ζ * fundamentalSolution (n + 1) (𝔢 ζ - x) := by
  rw [cauchyKernelFun, cliffordConj_mul, cliffordConj_cliffordNormal,
    cliffordConj_fundamentalSolution, neg_mul_neg]

/-- **The printed Cauchy kernel** [BDeS08, p. 4]:
`C(ζ, x) = (1/a_m) ν̄(ζ) (x̄ − ζ̄)/|x − ζ|^m`, `a_m` the area of the unit sphere. -/
theorem cauchyKernelFun_eq (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    cauchyKernelFun D x ζ = ((sphereMeasure (n + 1)).real univ)⁻¹ •
      (euclideanNorm (x - 𝔢 ζ) ^ (n + 1))⁻¹ •
        (cliffordConj (cliffordNormal D ζ) * (cliffordConj (ι x) - cliffordConj (ι (𝔢 ζ)))) := by
  rw [cauchyKernelFun_eq_normal_mul, fundamentalSolution_eq_smul_ι, cliffordConj_cliffordNormal,
    cliffordConj_ι, cliffordConj_ι, euclideanNorm_sub_comm, neg_sub_neg, ← map_sub, mul_smul_comm,
    smul_smul, neg_mul, neg_mul, neg_smul, smul_neg]

/-- The printed kernel of Proposition 6.1, `(1/a_m) ν(ζ)(ζ − x)/|ζ − x|^m`. -/
def szegoPrintedFun (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanCliffordAlgebra (n + 1) :=
  ((sphereMeasure (n + 1)).real univ)⁻¹ • (euclideanNorm (𝔢 ζ - x) ^ (n + 1))⁻¹ •
    (cliffordNormal D ζ * ι (𝔢 ζ - x))

/-- **The printed kernel of Proposition 6.1 is `−C(ζ, x)`**. -/
theorem szegoPrintedFun_eq_neg (x : EuclideanPoint (n + 1)) (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    szegoPrintedFun D x ζ = -cauchyKernelFun D x ζ := by
  rw [cauchyKernelFun_eq_normal_mul, fundamentalSolution_eq_smul_ι, szegoPrintedFun,
    mul_smul_comm, smul_smul, neg_mul, neg_smul, neg_neg]

/-- The conjugation in the coordinates `EuclideanCliffordCoordinates`, as a continuous linear
equivalence. -/
def cliffordConjCoordEquiv (m : ℕ) :
    EuclideanCliffordCoordinates m ≃L[ℝ] EuclideanCliffordCoordinates m :=
  ((euclideanCliffordCoordinateEquiv m).symm ≪≫ₗ
    LinearEquiv.ofInvolutive cliffordConj cliffordConj_cliffordConj ≪≫ₗ
      euclideanCliffordCoordinateEquiv m).toContinuousLinearEquiv

/-- `cliffordConjCoordEquiv` is the conjugation. -/
theorem cliffordConjCoordEquiv_apply {m : ℕ} (a : EuclideanCliffordAlgebra m) :
    cliffordConjCoordEquiv m (euclideanCliffordCoordinateEquiv m a) =
      euclideanCliffordCoordinateEquiv m (cliffordConj a) := by
  simp only [cliffordConjCoordEquiv, LinearEquiv.coe_toContinuousLinearEquiv',
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- The Cauchy kernel with pole off the boundary is continuous on the boundary, in coordinates. -/
theorem continuousOn_cauchyKernelFun {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    ContinuousOn (fun ζ => 𝔈 (cauchyKernelFun D x ζ)) D.boundary := by
  have h : (fun ζ => 𝔈 (cauchyKernelFun D x ζ)) =
      fun ζ => cliffordConjCoordEquiv (n + 1) (hypersurfaceCauchyKernel D x ζ) :=
    funext fun ζ => by
      rw [hypersurfaceCauchyKernel_eq, cauchyKernelFun, cliffordConjCoordEquiv_apply]
  have hm : MapsTo (fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => (x, ζ)) D.boundary
      ((domainBoundary D)ᶜ ×ˢ D.boundary) := fun ζ hζ => Set.mk_mem_prod hx hζ
  have hK := (continuousOn_hypersurfaceCauchyKernel D).comp
    (f := fun ζ : EuclideanSpace ℝ (Fin (n + 1)) =>
      ((x, ζ) : EuclideanPoint (n + 1) × EuclideanSpace ℝ (Fin (n + 1))))
    (by fun_prop : Continuous _).continuousOn hm
  rw [h]
  exact (cliffordConjCoordEquiv (n + 1)).continuous.comp_continuousOn hK

/-- The Cauchy kernel with pole off the boundary is square integrable. -/
theorem memLp_cauchyKernelFun {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    MemLp (fun ζ => κ (cauchyKernelFun D x ζ)) 2 D.surfaceMeasure :=
  memLp_of_continuousOn (continuousOn_cauchyKernelFun D hx)

/-- **The Cauchy kernel `C(·, x)` as an element of `L²(∂Ω)`** (for `x ∉ ∂Ω`; the class is
`0` when the kernel is not square integrable). -/
def cauchyKernelL2 (x : EuclideanPoint (n + 1)) : HypersurfaceL2 D :=
  boundaryL2 D (cauchyKernelFun D x)

variable {D}

/-- **The Cauchy integral is the Clifford inner product with the Cauchy kernel**
[BDeS08, p. 4]: `C[u](x) = ⟨C(·, x), u⟩` for every square-integrable density `u` and `x ∉ ∂Ω`. -/
theorem cliffordInnerL2_cauchyKernelL2_boundaryL2 {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure) :
    cliffordInnerL2 D (cauchyKernelL2 D x) (boundaryL2 D u) = hypersurfaceCauchy D u x := by
  rw [cauchyKernelL2, cliffordInnerL2_boundaryL2 (memLp_cauchyKernelFun D hx) hu,
    hypersurfaceCauchy]
  simp only [cauchyKernelFun, cliffordConj_cliffordConj]
  have hc := (cliffordCoordinatesEuclideanEquiv (n + 1)).integral_comp_comm
    (μ := D.surfaceMeasure) (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x) *
      cliffordNormal D ζ * u ζ))
  simp only [← cliffordEuclideanCoord_apply] at hc
  rw [hc]
  generalize ∫ ζ, 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - x) * cliffordNormal D ζ * u ζ)
    ∂D.surfaceMeasure = v
  obtain ⟨a, rfl⟩ := (𝔈).surjective v
  rw [← cliffordEuclideanCoord_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

end CauchyKernel

/-! ## The Hilbert transform commutes with right multiplication and the main involution -/

section HilbertComm

variable {n : ℕ} {D : SmoothDomain (n + 1)}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "α" => CliffordAlgebra.involute (Q := euclideanQuadraticForm (n + 1))

/-- **A pointwise operation commuting with the principal-value Hilbert transform commutes with
its `L²` extension**: if `R [u] = [Φ ∘ u]`, `Φ` preserves the Lipschitz densities and
`H[Φ ∘ u] = Φ ∘ H[u]` on `∂Ω` for those, then `R H = H R` (both are continuous and agree on the
dense class). -/
theorem hypersurfaceHilbertL2_comm_of_boundaryL2 (hn : 2 ≤ n + 1)
    (R : HypersurfaceL2 D →L[ℝ] HypersurfaceL2 D)
    (Φ : EuclideanCliffordAlgebra (n + 1) → EuclideanCliffordAlgebra (n + 1))
    (hR : ∀ u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1),
      MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure →
        R (boundaryL2 D u) = boundaryL2 D (fun ζ => Φ (u ζ)))
    (hL : ∀ u ∈ lipschitzSubmodule D, (fun ζ => Φ (u ζ)) ∈ lipschitzSubmodule D)
    (hH : ∀ u ∈ lipschitzSubmodule D, ∀ ξ ∈ D.boundary,
      hypersurfaceHilbert D (fun ζ => Φ (u ζ)) ξ = Φ (hypersurfaceHilbert D u ξ))
    (f : HypersurfaceL2 D) :
    R (hypersurfaceHilbertL2 D hn f) = hypersurfaceHilbertL2 D hn (R f) := by
  have h := (denseRange_cauchyClassL2 D).equalizer
    (R.continuous.comp (hypersurfaceHilbertL2 D hn).continuous)
    ((hypersurfaceHilbertL2 D hn).continuous.comp R.continuous) (funext fun u => ?_)
  · exact congrFun h f
  have hu := cauchyClass_le_lipschitzSubmodule u.2
  simp only [Function.comp_apply, cauchyClassL2_apply]
  rw [hypersurfaceHilbertL2_boundaryL2 hn hu, hR _ (memLp_hypersurfaceHilbert hn hu),
    hR _ (memLp_of_mem_lipschitzSubmodule hu), hypersurfaceHilbertL2_boundaryL2 hn (hL _ hu)]
  exact boundaryL2_congr fun ξ hξ => (hH _ hu ξ hξ).symm

/-- **The Hilbert transform commutes with right multiplication by a monomial**:
`H(f e_T) = (H f) e_T`. -/
theorem mulRightMonomialL2_hypersurfaceHilbertL2 (hn : 2 ≤ n + 1) (T : Finset (Fin (n + 1)))
    (f : HypersurfaceL2 D) :
    mulRightMonomialL2 D T (hypersurfaceHilbertL2 D hn f) =
      hypersurfaceHilbertL2 D hn (mulRightMonomialL2 D T f) := by
  have h := hypersurfaceHilbertL2_comm_of_boundaryL2 hn
    (mulRightL2 D (euclideanCliffordMonomial (n + 1) T)) (· * euclideanCliffordMonomial (n + 1) T)
    (fun u hu => mulRightL2_boundaryL2 _ hu) (fun u hu => mul_const_mem_lipschitzSubmodule hu _)
    (fun u hu ξ hξ => hypersurfaceHilbert_mul_const hn hu hξ _) f
  rw [mulRightMonomialL2_apply, mulRightMonomialL2_apply]
  exact h

/-- The main involution of the fundamental solution: `E(z)' = −E(z)`. -/
theorem involute_fundamentalSolution (z : EuclideanPoint (n + 1)) :
    α (fundamentalSolution (n + 1) z) = -fundamentalSolution (n + 1) z := by
  rw [fundamentalSolution, cauchyKernel_eq_smul_ι, map_smul, map_smul, CliffordAlgebra.involute_ι,
    smul_neg, smul_neg]

/-- The main involution of the normal: `ν' = −ν`. -/
theorem involute_cliffordNormal (ζ : EuclideanSpace ℝ (Fin (n + 1))) :
    α (cliffordNormal D ζ) = -cliffordNormal D ζ :=
  CliffordAlgebra.involute_ι _

/-- The main involution in the coordinates `EuclideanCliffordCoordinates`, as a continuous
linear equivalence. -/
def involuteCoordEquiv (m : ℕ) :
    EuclideanCliffordCoordinates m ≃L[ℝ] EuclideanCliffordCoordinates m :=
  ((euclideanCliffordCoordinateEquiv m).symm ≪≫ₗ
    (CliffordAlgebra.involuteEquiv (Q := euclideanQuadraticForm m)).toLinearEquiv ≪≫ₗ
      euclideanCliffordCoordinateEquiv m).toContinuousLinearEquiv

/-- `involuteCoordEquiv` is the main involution. -/
theorem involuteCoordEquiv_apply {m : ℕ} (a : EuclideanCliffordAlgebra m) :
    involuteCoordEquiv m (euclideanCliffordCoordinateEquiv m a) =
      euclideanCliffordCoordinateEquiv m (CliffordAlgebra.involute a) := by
  simp [involuteCoordEquiv]

/-- The main involution preserves the Lipschitz densities. -/
theorem involute_mem_lipschitzSubmodule
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : u ∈ lipschitzSubmodule D) : (fun ζ => α (u ζ)) ∈ lipschitzSubmodule D := by
  obtain ⟨L, hL⟩ := hu
  have h : (fun ζ => 𝔈 (α (u ζ))) = fun ζ => involuteCoordEquiv (n + 1) (𝔈 (u ζ)) :=
    funext fun ζ => (involuteCoordEquiv_apply _).symm
  exact ⟨_, by rw [h]; exact (involuteCoordEquiv (n + 1)).toContinuousLinearMap.lipschitzWith
    |>.comp_lipschitzOnWith hL⟩

/-- **The principal-value Hilbert transform commutes with the main involution**: its kernel
`E(ζ − ξ) ν(ζ)` is even. -/
theorem hypersurfaceHilbert_involute
    (u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1))
    (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    hypersurfaceHilbert D (fun ζ => α (u ζ)) ξ = α (hypersurfaceHilbert D u ξ) := by
  have hs : ∀ v, α ((𝔈).symm v) = (𝔈).symm (involuteCoordEquiv (n + 1) v) := fun v => by
    obtain ⟨a, rfl⟩ := (𝔈).surjective v
    rw [involuteCoordEquiv_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have hp : (fun ζ => 𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ *
      (α (u ζ) - α (u ξ)))) = fun ζ => involuteCoordEquiv (n + 1)
        (𝔈 (fundamentalSolution (n + 1) (𝔢 ζ - 𝔢 ξ) * cliffordNormal D ζ * (u ζ - u ξ))) :=
    funext fun ζ => by
      rw [involuteCoordEquiv_apply]
      congr 1
      simp only [map_mul, map_sub, involute_fundamentalSolution, involute_cliffordNormal,
        neg_mul_neg]
  rw [hypersurfaceHilbert, hypersurfaceHilbert, hp,
    (involuteCoordEquiv (n + 1)).integral_comp_comm, map_add, map_smul, hs]

/-- **The Hilbert transform on `L²(∂Ω)` commutes with the main involution**: `H(f') = (H f)'`. -/
theorem involuteL2_hypersurfaceHilbertL2 (hn : 2 ≤ n + 1) (f : HypersurfaceL2 D) :
    involuteL2 D (hypersurfaceHilbertL2 D hn f) = hypersurfaceHilbertL2 D hn (involuteL2 D f) :=
  hypersurfaceHilbertL2_comm_of_boundaryL2 hn
    (involuteL2 D).toContinuousLinearEquiv.toContinuousLinearMap (fun a => α a)
    (fun _ hu => involuteL2_boundaryL2 hu) (fun _ hu => involute_mem_lipschitzSubmodule hu)
    (fun u _ ξ _ => hypersurfaceHilbert_involute u ξ) f

end HilbertComm

/-! ## The Szegő projections and the Clifford inner product -/

section Projections

variable {n : ℕ} {D : SmoothDomain (n + 1)} (hn : 2 ≤ n + 1)

local notation "α" => CliffordAlgebra.involute (Q := euclideanQuadraticForm (n + 1))

/-- `P g = g` on `H₂⁺(∂Ω)`. -/
theorem P_of_mem_hardyPlusBoundary {g : HypersurfaceL2 D} (hg : g ∈ hardyPlusBoundary D) :
    (hypersurfaceHilbertData D hn).P g = g :=
  Submodule.starProjection_eq_self_iff.2 ((hardyPlusBoundary_eq hn) ▸ hg)

/-- `Q g = g` on `H₂⁻(∂Ω)`. -/
theorem Q_of_mem_hardyMinusBoundary {g : HypersurfaceL2 D} (hg : g ∈ hardyMinusBoundary D) :
    (hypersurfaceHilbertData D hn).Q g = g :=
  Submodule.starProjection_eq_self_iff.2 ((hardyMinusBoundary_eq hn) ▸ hg)

/-- **`P` commutes with right multiplication by a monomial**: `P(f e_T) = (P f) e_T`. -/
theorem P_mulRightMonomialL2 (T : Finset (Fin (n + 1))) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P (mulRightMonomialL2 D T f) =
      mulRightMonomialL2 D T ((hypersurfaceHilbertData D hn).P f) :=
  (hypersurfaceHilbertData D hn).P_map_of_comm
    (fun g => mulRightMonomialL2_hypersurfaceHilbertL2 hn T g) f

/-- `P⊥` commutes with right multiplication by a monomial. -/
theorem Pperp_mulRightMonomialL2 (T : Finset (Fin (n + 1))) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Pperp (mulRightMonomialL2 D T f) =
      mulRightMonomialL2 D T ((hypersurfaceHilbertData D hn).Pperp f) :=
  (hypersurfaceHilbertData D hn).Pperp_map_of_comm
    (fun g => mulRightMonomialL2_hypersurfaceHilbertL2 hn T g) f

/-- `Q` commutes with right multiplication by a monomial. -/
theorem Q_mulRightMonomialL2 (T : Finset (Fin (n + 1))) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Q (mulRightMonomialL2 D T f) =
      mulRightMonomialL2 D T ((hypersurfaceHilbertData D hn).Q f) :=
  (hypersurfaceHilbertData D hn).Q_map_of_comm
    (fun g => mulRightMonomialL2_hypersurfaceHilbertL2 hn T g) f

/-- `Q⊥` commutes with right multiplication by a monomial. -/
theorem Qperp_mulRightMonomialL2 (T : Finset (Fin (n + 1))) (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Qperp (mulRightMonomialL2 D T f) =
      mulRightMonomialL2 D T ((hypersurfaceHilbertData D hn).Qperp f) :=
  (hypersurfaceHilbertData D hn).Qperp_map_of_comm
    (fun g => mulRightMonomialL2_hypersurfaceHilbertL2 hn T g) f

/-- **`P` commutes with the main involution**: `P(f') = (P f)'`. -/
theorem P_involuteL2 (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).P (involuteL2 D f) =
      involuteL2 D ((hypersurfaceHilbertData D hn).P f) :=
  (hypersurfaceHilbertData D hn).P_map_of_comm (fun g => involuteL2_hypersurfaceHilbertL2 hn g) f

/-- `Q` commutes with the main involution. -/
theorem Q_involuteL2 (f : HypersurfaceL2 D) :
    (hypersurfaceHilbertData D hn).Q (involuteL2 D f) =
      involuteL2 D ((hypersurfaceHilbertData D hn).Q f) :=
  (hypersurfaceHilbertData D hn).Q_map_of_comm (fun g => involuteL2_hypersurfaceHilbertL2 hn g) f

/-- **`P` is self-adjoint for the Clifford inner product**: `⟨P f, g⟩ = ⟨f, P g⟩`. -/
theorem cliffordInnerL2_P_left (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D ((hypersurfaceHilbertData D hn).P f) g =
      cliffordInnerL2 D f ((hypersurfaceHilbertData D hn).P g) :=
  cliffordInnerL2_starProjection _ (P_mulRightMonomialL2 hn) f g

/-- `P⊥` is self-adjoint for the Clifford inner product. -/
theorem cliffordInnerL2_Pperp_left (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Pperp f) g =
      cliffordInnerL2 D f ((hypersurfaceHilbertData D hn).Pperp g) :=
  cliffordInnerL2_starProjection _ (Pperp_mulRightMonomialL2 hn) f g

/-- `Q` is self-adjoint for the Clifford inner product. -/
theorem cliffordInnerL2_Q_left (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Q f) g =
      cliffordInnerL2 D f ((hypersurfaceHilbertData D hn).Q g) :=
  cliffordInnerL2_starProjection _ (Q_mulRightMonomialL2 hn) f g

/-- `Q⊥` is self-adjoint for the Clifford inner product. -/
theorem cliffordInnerL2_Qperp_left (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Qperp f) g =
      cliffordInnerL2 D f ((hypersurfaceHilbertData D hn).Qperp g) :=
  cliffordInnerL2_starProjection _ (Qperp_mulRightMonomialL2 hn) f g

/-- **The orthogonal splitting of the Clifford inner product** [BDeS08, (6.1)]:
`⟨f, g⟩ = ⟨P f, P g⟩ + ⟨P⊥ f, P⊥ g⟩`. -/
theorem cliffordInnerL2_eq_P_add_Pperp (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D f g = cliffordInnerL2 D ((hypersurfaceHilbertData D hn).P f)
      ((hypersurfaceHilbertData D hn).P g) + cliffordInnerL2 D
        ((hypersurfaceHilbertData D hn).Pperp f) ((hypersurfaceHilbertData D hn).Pperp g) := by
  set 𝒟 := hypersurfaceHilbertData D hn
  rw [cliffordInnerL2_P_left, cliffordInnerL2_Pperp_left, 𝒟.P_P, 𝒟.Pperp_Pperp,
    ← cliffordInnerL2_add_right, 𝒟.P_add_Pperp]

/-- The splitting `⟨f, g⟩ = ⟨Q f, Q g⟩ + ⟨Q⊥ f, Q⊥ g⟩` [BDeS08, §8, p. 16]. -/
theorem cliffordInnerL2_eq_Q_add_Qperp (f g : HypersurfaceL2 D) :
    cliffordInnerL2 D f g = cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Q f)
      ((hypersurfaceHilbertData D hn).Q g) + cliffordInnerL2 D
        ((hypersurfaceHilbertData D hn).Qperp f) ((hypersurfaceHilbertData D hn).Qperp g) := by
  set 𝒟 := hypersurfaceHilbertData D hn
  rw [cliffordInnerL2_Q_left, cliffordInnerL2_Qperp_left, 𝒟.Q_Q, 𝒟.Qperp_Qperp,
    ← cliffordInnerL2_add_right, 𝒟.Q_add_Qperp]

end Projections

/-! ## The Szegő kernel (§6) -/

section Szego

variable {n : ℕ} (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "κ" => cliffordEuclideanCoord (n + 1)
local notation "α" => CliffordAlgebra.involute (Q := euclideanQuadraticForm (n + 1))

/-- **The Szegő kernel** `S(·, x) = P[C(·, x)]` [BDeS08, Proposition 6.1], an element of
`H₂⁺(∂Ω)`. -/
def szegoKernelL2 (x : EuclideanPoint (n + 1)) : HypersurfaceL2 D :=
  (hypersurfaceHilbertData D hn).P (cauchyKernelL2 D x)

/-- **The Szegő kernel as a function of two points** [BDeS08, p. 10]: `S(y, x) = C[S(·, x)](y)`,
the paper's identification of `S(·, x) ∈ H₂⁺(∂Ω)` with its monogenic extension. -/
def hypersurfaceSzegoKernel (y x : EuclideanPoint (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  cliffordInnerL2 D (cauchyKernelL2 D y) (szegoKernelL2 D hn x)

variable {D}

/-- `S(·, x) ∈ H₂⁺(∂Ω)`. -/
theorem szegoKernelL2_mem (x : EuclideanPoint (n + 1)) :
    szegoKernelL2 D hn x ∈ hardyPlusBoundary D := by
  rw [hardyPlusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).P_mem _

/-- **The reproducing property of the Szegő kernel** [BDeS08, p. 9]:
`⟨S(·, x), g⟩ = ⟨C(·, x), g⟩ = C[g](x)` for `g ∈ H₂⁺(∂Ω)`. -/
theorem cliffordInnerL2_szegoKernelL2 (x : EuclideanPoint (n + 1)) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyPlusBoundary D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) g = cliffordInnerL2 D (cauchyKernelL2 D x) g := by
  rw [szegoKernelL2, cliffordInnerL2_P_left, P_of_mem_hardyPlusBoundary hn hg]

/-- The reproducing property for classes of densities: `⟨S(·, x), [u]⟩ = C[u](x)`. -/
theorem cliffordInnerL2_szegoKernelL2_boundaryL2 {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanCliffordAlgebra (n + 1)}
    (hu : MemLp (fun ζ => κ (u ζ)) 2 D.surfaceMeasure) (hg : boundaryL2 D u ∈ hardyPlusBoundary D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) (boundaryL2 D u) = hypersurfaceCauchy D u x := by
  rw [cliffordInnerL2_szegoKernelL2 hn x hg, cliffordInnerL2_cauchyKernelL2_boundaryL2 hx hu]

/-- **The Szegő kernel reproduces `M∞(Ω⁺)`**: `⟨S(·, x), g|∂Ω⟩ = g(x)` for `x ∈ Ω⁺` and `g`
smooth and monogenic in `Ω⁺`. -/
theorem cliffordInnerL2_szegoKernelL2_monogenicInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : g ∈ monogenicInner D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) (boundaryL2 D fun ζ => g (𝔢 ζ)) = g x := by
  have hC1 : CliffordContDiffOn 1 g univ :=
    (ContDiff.of_le hg.1 (by exact_mod_cast le_top)).contDiffOn
  rw [cliffordInnerL2_szegoKernelL2_boundaryL2 hn (notMem_domainBoundary_of_mem_domainInner D hx)
    (memLp_boundary_of_cliffordSmooth hg.1)
    (Submodule.le_topologicalClosure _ ⟨⟨g, hg⟩, rfl⟩),
    hypersurfaceCauchy_of_mem_domainInner D hx isOpen_univ (subset_univ _) hC1 hg.2]

include hn in
/-- **Existence and uniqueness of the Szegő kernel** [BDeS08, p. 9 and Proposition 6.1]: exactly
one `S ∈ H₂⁺(∂Ω)` satisfies `⟨S, g⟩ = C[g](x) = ⟨C(·, x), g⟩` for all `g ∈ H₂⁺(∂Ω)`, and it is
`P[C(·, x)]`. -/
theorem existsUnique_szegoKernelL2 (x : EuclideanPoint (n + 1)) :
    ∃! S, S ∈ hardyPlusBoundary D ∧ ∀ g ∈ hardyPlusBoundary D,
      cliffordInnerL2 D S g = cliffordInnerL2 D (cauchyKernelL2 D x) g :=
  ⟨szegoKernelL2 D hn x,
    ⟨szegoKernelL2_mem hn x, fun _ hg => cliffordInnerL2_szegoKernelL2 hn x hg⟩,
    fun _ hS => eq_of_forall_cliffordInnerL2_eq hS.1 (szegoKernelL2_mem hn x) fun g hg =>
      (hS.2 g hg).trans (cliffordInnerL2_szegoKernelL2 hn x hg).symm⟩

/-- **The Szegő kernel is the kernel of the projection `P`** [BDeS08, p. 10]:
`⟨S(·, x), f⟩ = C[P f](x)` for every `f ∈ L²(∂Ω)`. -/
theorem cliffordInnerL2_szegoKernelL2_eq_P (x : EuclideanPoint (n + 1)) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) f =
      cliffordInnerL2 D (cauchyKernelL2 D x) ((hypersurfaceHilbertData D hn).P f) :=
  cliffordInnerL2_P_left hn _ _

/-- `S(y, x) = ⟨S(·, y), S(·, x)⟩`. -/
theorem hypersurfaceSzegoKernel_eq_cliffordInnerL2 (y x : EuclideanPoint (n + 1)) :
    hypersurfaceSzegoKernel D hn y x =
      cliffordInnerL2 D (szegoKernelL2 D hn y) (szegoKernelL2 D hn x) := by
  rw [hypersurfaceSzegoKernel, szegoKernelL2, szegoKernelL2, cliffordInnerL2_P_left,
    HilbertInvolutionData.P_P]

/-- **Proposition 6.2: the Szegő kernel is Hermitian symmetric**, `S(x, y) = S(y, x)‾`. -/
theorem hypersurfaceSzegoKernel_symm (x y : EuclideanPoint (n + 1)) :
    hypersurfaceSzegoKernel D hn x y = cliffordConj (hypersurfaceSzegoKernel D hn y x) := by
  rw [hypersurfaceSzegoKernel_eq_cliffordInnerL2, hypersurfaceSzegoKernel_eq_cliffordInnerL2,
    cliffordInnerL2_comm]

/-- `S(x, x) = S(x, x)‾ = ⟨S(·, x), S(·, x)⟩` [BDeS08, proof of Proposition 6.3]. -/
theorem hypersurfaceSzegoKernel_self (x : EuclideanPoint (n + 1)) :
    hypersurfaceSzegoKernel D hn x x = cliffordConj (hypersurfaceSzegoKernel D hn x x) ∧
      hypersurfaceSzegoKernel D hn x x =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (szegoKernelL2 D hn x) :=
  ⟨hypersurfaceSzegoKernel_symm hn x x, hypersurfaceSzegoKernel_eq_cliffordInnerL2 hn x x⟩

/-- **`⟨S(·, x), 1⟩ = C[1](x) = 1`** for `x ∈ Ω⁺` [BDeS08, proof of Proposition 6.3]. -/
theorem cliffordInnerL2_szegoKernelL2_one {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    cliffordInnerL2 D (szegoKernelL2 D hn x) (boundaryL2 D fun _ => 1) = 1 := by
  rw [cliffordInnerL2_szegoKernelL2_boundaryL2 hn (notMem_domainBoundary_of_mem_domainInner D hx)
    (memLp_of_mem_lipschitzSubmodule one_mem_lipschitzSubmodule) (one_mem_hardyPlusBoundary hn),
    hypersurfaceCauchy_one_of_mem_domainInner D hx]

/-- **`∫_{∂Ω} S(ζ, x)‾ dσ(ζ) = 1`** for `x ∈ Ω⁺` [BDeS08, proof of Proposition 6.3]. -/
theorem integral_cliffordConj_szegoKernelL2 {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    (κ).symm (∫ ζ, cliffordConjE2 (n + 1) (szegoKernelL2 D hn x ζ) ∂D.surfaceMeasure) = 1 := by
  rw [← cliffordInnerL2_szegoKernelL2_one hn hx, cliffordInnerL2]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [boundaryL2_ae_eq (D := D)
    (memLp_of_mem_lipschitzSubmodule (one_mem_lipschitzSubmodule (D := D)))] with ζ hζ
  rw [hζ]
  obtain ⟨a, ha⟩ := (κ).surjective (cliffordConjE2 (n + 1) (szegoKernelL2 D hn x ζ))
  rw [← ha, cliffordMulE2_apply, mul_one]

/-- **The Szegő kernel does not vanish** for `x ∈ Ω⁺` [BDeS08, proof of Proposition 6.3]. -/
theorem szegoKernelL2_ne_zero {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    szegoKernelL2 D hn x ≠ 0 := fun h => by
  have h1 := cliffordInnerL2_szegoKernelL2_one hn hx
  rw [h, cliffordInnerL2_zero_left] at h1
  exact zero_ne_one h1

/-- `[S(x, x)]₀ = ‖S(·, x)‖²`. -/
theorem cliffordScalarCoord_hypersurfaceSzegoKernel_self (x : EuclideanPoint (n + 1)) :
    cliffordScalarCoord (n + 1) (hypersurfaceSzegoKernel D hn x x) =
      ‖szegoKernelL2 D hn x‖ ^ 2 := by
  rw [hypersurfaceSzegoKernel_eq_cliffordInnerL2, cliffordScalarCoord_cliffordInnerL2,
    real_inner_self_eq_norm_sq]

/-- **Proposition 6.3, scalar part**: `[S(x, x)]₀ = ‖S(·, x)‖² > 0` for `x ∈ Ω⁺`. -/
theorem cliffordScalarCoord_hypersurfaceSzegoKernel_self_pos {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    0 < cliffordScalarCoord (n + 1) (hypersurfaceSzegoKernel D hn x x) := by
  rw [cliffordScalarCoord_hypersurfaceSzegoKernel_self]
  exact pow_pos (norm_pos_iff.2 (szegoKernelL2_ne_zero hn hx)) 2

/-- `[c̄ S(x, x) c]₀ = ‖S(·, x) c‖²` for every `c ∈ Cl_{0,m}`. -/
theorem cliffordScalarCoord_conj_mul_hypersurfaceSzegoKernel_self_mul (x : EuclideanPoint (n + 1))
    (c : EuclideanCliffordAlgebra (n + 1)) :
    cliffordScalarCoord (n + 1) (cliffordConj c * hypersurfaceSzegoKernel D hn x x * c) =
      ‖mulRightL2 D c (szegoKernelL2 D hn x)‖ ^ 2 := by
  rw [hypersurfaceSzegoKernel_eq_cliffordInnerL2, ← cliffordInnerL2_mulRightL2,
    cliffordScalarCoord_cliffordInnerL2, real_inner_self_eq_norm_sq]

/-- **`S(·, x) c ≠ 0` for `c ≠ 0`** and `x ∈ Ω⁺`: `⟨S(·, x) c, 1⟩ = c̄ ⟨S(·, x), 1⟩ = c̄`. -/
theorem mulRightL2_szegoKernelL2_ne_zero {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D)
    {c : EuclideanCliffordAlgebra (n + 1)} (hc : c ≠ 0) :
    mulRightL2 D c (szegoKernelL2 D hn x) ≠ 0 := fun h => by
  have h1 := cliffordInnerL2_mulRightL2_left (D := D) c (szegoKernelL2 D hn x)
    (boundaryL2 D fun _ => 1)
  rw [h, cliffordInnerL2_zero_left, cliffordInnerL2_szegoKernelL2_one hn hx, mul_one] at h1
  exact hc (by rw [← cliffordConj_cliffordConj c, ← h1, map_zero])

/-- **Proposition 6.3 in the Clifford `*`-order** (every dimension): for `x ∈ Ω⁺`, `S(x, x)` is
self-conjugate, `S(x, x) = ⟨S(·, x), S(·, x)⟩ = ∫ S̄ S dS`, and `[c̄ S(x, x) c]₀ = ‖S(·, x) c‖² > 0`
for every `c ≠ 0`. -/
theorem hypersurfaceSzegoKernel_self_pos {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    hypersurfaceSzegoKernel D hn x x = cliffordConj (hypersurfaceSzegoKernel D hn x x) ∧
      hypersurfaceSzegoKernel D hn x x =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (szegoKernelL2 D hn x) ∧
      ∀ c : EuclideanCliffordAlgebra (n + 1), c ≠ 0 →
        0 < cliffordScalarCoord (n + 1) (cliffordConj c * hypersurfaceSzegoKernel D hn x x * c) :=
  ⟨hypersurfaceSzegoKernel_symm hn x x, hypersurfaceSzegoKernel_eq_cliffordInnerL2 hn x x,
    fun c hc => by
      rw [cliffordScalarCoord_conj_mul_hypersurfaceSzegoKernel_self_mul]
      exact pow_pos (norm_pos_iff.2 (mulRightL2_szegoKernelL2_ne_zero hn hx hc)) 2⟩

/-- The Cauchy kernel is even: `C(·, x)' = C(·, x)` (`E` and `ν` are vectors). -/
theorem involuteL2_cauchyKernelL2 {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    involuteL2 D (cauchyKernelL2 D x) = cauchyKernelL2 D x := by
  rw [cauchyKernelL2, involuteL2_boundaryL2 (memLp_cauchyKernelFun D hx)]
  refine congrArg (boundaryL2 D) (funext fun ζ => ?_)
  rw [cauchyKernelFun, ← cliffordConj_involute, map_mul, involute_fundamentalSolution,
    involute_cliffordNormal, neg_mul_neg]

/-- **The Szegő kernel is even**: `S(·, x)' = S(·, x)`, since `P` commutes with the main
involution. -/
theorem involuteL2_szegoKernelL2 {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    involuteL2 D (szegoKernelL2 D hn x) = szegoKernelL2 D hn x := by
  rw [szegoKernelL2, ← P_involuteL2, involuteL2_cauchyKernelL2 hx]

/-- **`S(x, x)` is even**: `S(x, x)' = S(x, x)`. -/
theorem involute_hypersurfaceSzegoKernel_self {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) :
    α (hypersurfaceSzegoKernel D hn x x) = hypersurfaceSzegoKernel D hn x x := by
  rw [hypersurfaceSzegoKernel_eq_cliffordInnerL2, involute_cliffordInnerL2,
    involuteL2_szegoKernelL2 hn hx]

/-- **`S(x, x)` has no parts of grade `1`, `2`, `3`** (every dimension): it is even and
self-conjugate. -/
theorem coord_hypersurfaceSzegoKernel_self_eq_zero {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) {T : Finset (Fin (n + 1))} (h1 : 1 ≤ T.card) (h3 : T.card ≤ 3) :
    𝔈 (hypersurfaceSzegoKernel D hn x x) T = 0 :=
  euclideanCliffordCoordinateEquiv_eq_zero_of_involute_of_cliffordConj
    (involute_hypersurfaceSzegoKernel_self hn hx) (hypersurfaceSzegoKernel_symm hn x x).symm h1 h3

/-- **Proposition 6.3 for `m ≤ 3`**: `S(x, x) = ‖S(·, x)‖²` is a positive real number for
`x ∈ Ω⁺`. -/
theorem hypersurfaceSzegoKernel_self_eq_algebraMap (hm : n + 1 ≤ 3) {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    hypersurfaceSzegoKernel D hn x x = algebraMap ℝ _ (‖szegoKernelL2 D hn x‖ ^ 2) ∧
      0 < ‖szegoKernelL2 D hn x‖ ^ 2 := by
  refine ⟨?_, pow_pos (norm_pos_iff.2 (szegoKernelL2_ne_zero hn hx)) 2⟩
  rw [← cliffordScalarCoord_hypersurfaceSzegoKernel_self]
  exact eq_algebraMap_of_involute_of_cliffordConj hm
    (involute_hypersurfaceSzegoKernel_self hn (notMem_domainBoundary_of_mem_domainInner D hx))
    (hypersurfaceSzegoKernel_symm hn x x).symm

/-- The printed kernel of Proposition 6.1 is `−C(·, x)` in `L²(∂Ω)`. -/
theorem boundaryL2_szegoPrintedFun {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    boundaryL2 D (szegoPrintedFun D x) = -cauchyKernelL2 D x := by
  rw [cauchyKernelL2, ← neg_one_smul ℝ (boundaryL2 D _),
    ← boundaryL2_smul _ (memLp_cauchyKernelFun D hx)]
  exact congrArg (boundaryL2 D) (funext fun ζ => by rw [szegoPrintedFun_eq_neg, neg_one_smul])

/-- **Erratum to Proposition 6.1**: the printed `P[(1/a_m) ν(ζ)(ζ − x)/|ζ − x|^m]` is `−S(·, x)`,
not `S(·, x)`, for `x ∈ Ω⁺` (the printed kernel is `−C(·, x)` and `S(·, x) ≠ 0`). -/
theorem P_szegoPrintedFun_ne {x : EuclideanPoint (n + 1)} (hx : x ∈ domainInner D) :
    (hypersurfaceHilbertData D hn).P (boundaryL2 D (szegoPrintedFun D x)) = -szegoKernelL2 D hn x ∧
      (hypersurfaceHilbertData D hn).P (boundaryL2 D (szegoPrintedFun D x)) ≠
        szegoKernelL2 D hn x := by
  have hP : (hypersurfaceHilbertData D hn).P (boundaryL2 D (szegoPrintedFun D x)) =
      -szegoKernelL2 D hn x := by
    rw [boundaryL2_szegoPrintedFun (notMem_domainBoundary_of_mem_domainInner D hx), map_neg,
      szegoKernelL2]
  refine ⟨hP, fun h => szegoKernelL2_ne_zero hn hx ?_⟩
  rw [hP, neg_eq_iff_add_eq_zero, ← two_smul ℝ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

end Szego

/-! ## The Cauchy integral through the Szegő projections (6.1) -/

section CauchyDecomposition

variable {n : ℕ} {D : SmoothDomain (n + 1)} (hn : 2 ≤ n + 1)

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **(6.1)** [BDeS08, p. 11]: `C[f](x) = ⟨P[C(·, x)], P f⟩ + ⟨P⊥[C(·, x)], P⊥ f⟩`, i.e.
`⟨S(·, x), P f⟩ + ⟨P⊥[C(·, x)], P⊥ f⟩`. -/
theorem cliffordInnerL2_cauchyKernelL2_eq (x : EuclideanPoint (n + 1)) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (cauchyKernelL2 D x) f =
      cliffordInnerL2 D (szegoKernelL2 D hn x) ((hypersurfaceHilbertData D hn).P f) +
        cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Pperp (cauchyKernelL2 D x))
          ((hypersurfaceHilbertData D hn).Pperp f) :=
  cliffordInnerL2_eq_P_add_Pperp hn _ _

/-- **For `x ∈ Ω⁻` the Cauchy kernel is orthogonal to `H₂⁺(∂Ω)`** [BDeS08, p. 11]:
`⟨C(·, x), g⟩ = C[g](x) = 0` on the boundary values of `M∞(Ω⁺)`, hence on their closure. -/
theorem cauchyKernelL2_mem_hardyPlusBoundary_orthogonal {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) : cauchyKernelL2 D x ∈ (hardyPlusBoundary D)ᗮ := by
  rw [hardyPlusBoundary, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  rintro _ ⟨g, rfl⟩
  have hC1 : CliffordContDiffOn 1 g.1 univ :=
    (ContDiff.of_le g.2.1 (by exact_mod_cast le_top)).contDiffOn
  rw [← cliffordScalarCoord_cliffordInnerL2]
  show cliffordScalarCoord (n + 1) (cliffordInnerL2 D (cauchyKernelL2 D x)
    (boundaryL2 D fun ζ => g.1 (𝔢 ζ))) = 0
  rw [cliffordInnerL2_cauchyKernelL2_boundaryL2 (notMem_domainBoundary_of_mem_domainOuter D hx)
    (memLp_boundary_of_cliffordSmooth g.2.1),
    hypersurfaceCauchy_of_mem_domainOuter D hx isOpen_univ (subset_univ _) hC1 g.2.2, map_zero]

/-- For `x ∈ Ω⁻`: `P[C(·, x)] = 0`, i.e. `S(·, x) = 0`. -/
theorem szegoKernelL2_of_mem_domainOuter {x : EuclideanPoint (n + 1)} (hx : x ∈ domainOuter D) :
    szegoKernelL2 D hn x = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2
    ((hardyPlusBoundary_eq hn) ▸ cauchyKernelL2_mem_hardyPlusBoundary_orthogonal hx)

/-- For `x ∈ Ω⁻`: `P⊥[C(·, x)] = C(·, x)`. -/
theorem Pperp_cauchyKernelL2_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) :
    (hypersurfaceHilbertData D hn).Pperp (cauchyKernelL2 D x) = cauchyKernelL2 D x := by
  rw [(hypersurfaceHilbertData D hn).Pperp_apply, ← szegoKernelL2,
    szegoKernelL2_of_mem_domainOuter hn hx, sub_zero]

/-- **(6.1) for `x ∈ Ω⁻`** [BDeS08, p. 11]: `C[f](x) = ⟨P⊥[C(·, x)], P⊥ f⟩`. -/
theorem cliffordInnerL2_cauchyKernelL2_of_mem_domainOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (cauchyKernelL2 D x) f =
      cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Pperp (cauchyKernelL2 D x))
        ((hypersurfaceHilbertData D hn).Pperp f) := by
  rw [cliffordInnerL2_cauchyKernelL2_eq hn, szegoKernelL2_of_mem_domainOuter hn hx,
    cliffordInnerL2_zero_left, zero_add]

/-- The class of `ζ ↦ E(ζ − x)` is the class of the generator `E(ζ − x) · 1`. -/
theorem boundaryL2_fundamentalSolution_sub (x : EuclideanPoint (n + 1)) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x)) =
      boundaryL2 D (cauchyGenerator x 1) :=
  congrArg (boundaryL2 D) (funext fun _ => (mul_one _).symm)

include hn in
/-- **For `x ∈ Ω⁻`, `E(ζ − x) ∈ H₂⁺(∂Ω)`** [BDeS08, p. 11] (it extends monogenically to `Ω⁺`). -/
theorem fundamentalSolution_sub_mem_hardyPlusBoundary {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x)) ∈ hardyPlusBoundary D := by
  rw [boundaryL2_fundamentalSolution_sub, mem_hardyPlusBoundary_iff hn,
    hypersurfaceHilbertL2_boundaryL2 hn (cauchyGenerator_mem_lipschitzSubmodule
      (notMem_domainBoundary_of_mem_domainOuter D hx) 1)]
  exact boundaryL2_congr fun ξ hξ =>
    hypersurfaceHilbert_cauchyGenerator_of_mem_domainOuter hn hx 1 hξ

include hn in
/-- **For `x ∈ Ω⁺`, `E(ζ − x) ∈ H₂⁻(∂Ω)`** [BDeS08, p. 17] (it extends monogenically to `Ω⁻`,
vanishing at infinity). -/
theorem fundamentalSolution_sub_mem_hardyMinusBoundary {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x)) ∈ hardyMinusBoundary D := by
  have hl := cauchyGenerator_mem_lipschitzSubmodule (D := D)
    (notMem_domainBoundary_of_mem_domainInner D hx) 1
  rw [boundaryL2_fundamentalSolution_sub, mem_hardyMinusBoundary_iff hn,
    hypersurfaceHilbertL2_boundaryL2 hn hl, ← neg_one_smul ℝ (boundaryL2 D _),
    ← boundaryL2_smul _ (memLp_of_mem_lipschitzSubmodule hl)]
  exact boundaryL2_congr fun ξ hξ => by
    rw [hypersurfaceHilbert_cauchyGenerator_of_mem_domainInner hn hx 1 hξ, neg_one_smul]

end CauchyDecomposition

/-! ## The second orthogonal decomposition (§8) -/

section SzegoOuter

variable {n : ℕ} (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The kernel `T(·, x) = −Q[C(·, x)]`** [BDeS08, §8, p. 16], the counterpart of the Szegő
kernel for `H₂⁻(∂Ω)`. -/
def szegoKernelOuterL2 (x : EuclideanPoint (n + 1)) : HypersurfaceL2 D :=
  -(hypersurfaceHilbertData D hn).Q (cauchyKernelL2 D x)

variable {D}

/-- `T(·, x) ∈ H₂⁻(∂Ω)`. -/
theorem szegoKernelOuterL2_mem (x : EuclideanPoint (n + 1)) :
    szegoKernelOuterL2 D hn x ∈ hardyMinusBoundary D := by
  rw [hardyMinusBoundary_eq hn]
  exact Submodule.neg_mem _ ((hypersurfaceHilbertData D hn).Q_mem _)

/-- **The reproducing property of `T`** [BDeS08, p. 16]: `⟨T(·, x), g̃⟩ = C[−g̃](x)` for
`g̃ ∈ H₂⁻(∂Ω)`. -/
theorem cliffordInnerL2_szegoKernelOuterL2 (x : EuclideanPoint (n + 1)) {g : HypersurfaceL2 D}
    (hg : g ∈ hardyMinusBoundary D) :
    cliffordInnerL2 D (szegoKernelOuterL2 D hn x) g =
      cliffordInnerL2 D (cauchyKernelL2 D x) (-g) := by
  rw [szegoKernelOuterL2, cliffordInnerL2_neg_left, cliffordInnerL2_Q_left,
    Q_of_mem_hardyMinusBoundary hn hg, cliffordInnerL2_neg_right]

/-- **`T` is the kernel of the projection `Q`** [BDeS08, p. 16], the printed `⟨T, f⟩ = Q[f](x)`
read with the paper's identification `g̃ ≈ C[−g̃]`: `⟨T(·, x), f⟩ = C[−Q f](x)`. -/
theorem cliffordInnerL2_szegoKernelOuterL2_eq_Q (x : EuclideanPoint (n + 1))
    (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (szegoKernelOuterL2 D hn x) f =
      cliffordInnerL2 D (cauchyKernelL2 D x) (-(hypersurfaceHilbertData D hn).Q f) := by
  rw [szegoKernelOuterL2, cliffordInnerL2_neg_left, cliffordInnerL2_Q_left,
    cliffordInnerL2_neg_right]

/-- **`T` reproduces `M∞(Ω⁻)`**: `⟨T(·, x), g|∂Ω⟩ = g(x)` for `x ∈ Ω⁻` and `g` smooth, monogenic
in `Ω⁻` and vanishing at infinity (the exterior Cauchy formula `C[g] = −g`). -/
theorem cliffordInnerL2_szegoKernelOuterL2_monogenicOuter {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainOuter D) {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hg : g ∈ monogenicOuter D) :
    cliffordInnerL2 D (szegoKernelOuterL2 D hn x) (boundaryL2 D fun ζ => g (𝔢 ζ)) = g x := by
  have hC1 : CliffordContDiffOn 1 g univ :=
    (ContDiff.of_le hg.1 (by exact_mod_cast le_top)).contDiffOn
  rw [cliffordInnerL2_szegoKernelOuterL2 hn x (show (boundaryL2 D fun ζ => g (𝔢 ζ)) ∈
      hardyMinusBoundary D from Submodule.le_topologicalClosure _ ⟨⟨g, hg⟩, rfl⟩),
    cliffordInnerL2_neg_right, cliffordInnerL2_cauchyKernelL2_boundaryL2
      (notMem_domainBoundary_of_mem_domainOuter D hx) (memLp_boundary_of_cliffordSmooth hg.1),
    hypersurfaceCauchy_of_mem_domainOuter_of_tendsto D hx isOpen_univ (subset_univ _) hC1 hg.2.1
      hg.2.2, neg_neg]

include hn in
/-- **Existence and uniqueness of `T`**: exactly one `T ∈ H₂⁻(∂Ω)` satisfies
`⟨T, g̃⟩ = C[−g̃](x)` for all `g̃ ∈ H₂⁻(∂Ω)`. -/
theorem existsUnique_szegoKernelOuterL2 (x : EuclideanPoint (n + 1)) :
    ∃! T, T ∈ hardyMinusBoundary D ∧ ∀ g ∈ hardyMinusBoundary D,
      cliffordInnerL2 D T g = cliffordInnerL2 D (cauchyKernelL2 D x) (-g) :=
  ⟨szegoKernelOuterL2 D hn x,
    ⟨szegoKernelOuterL2_mem hn x, fun _ hg => cliffordInnerL2_szegoKernelOuterL2 hn x hg⟩,
    fun _ hT => eq_of_forall_cliffordInnerL2_eq hT.1 (szegoKernelOuterL2_mem hn x) fun g hg =>
      (hT.2 g hg).trans (cliffordInnerL2_szegoKernelOuterL2 hn x hg).symm⟩

/-- **For `x ∈ Ω⁺` the Cauchy kernel is orthogonal to `H₂⁻(∂Ω)`** [BDeS08, p. 17]:
`⟨C(·, x), g̃⟩ = C[g̃](x) = 0` on the boundary values of `M∞(Ω⁻)`. -/
theorem cauchyKernelL2_mem_hardyMinusBoundary_orthogonal {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) : cauchyKernelL2 D x ∈ (hardyMinusBoundary D)ᗮ := by
  rw [hardyMinusBoundary, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  rintro _ ⟨g, rfl⟩
  have hC1 : CliffordContDiffOn 1 g.1 univ :=
    (ContDiff.of_le g.2.1 (by exact_mod_cast le_top)).contDiffOn
  rw [← cliffordScalarCoord_cliffordInnerL2]
  show cliffordScalarCoord (n + 1) (cliffordInnerL2 D (cauchyKernelL2 D x)
    (boundaryL2 D fun ζ => g.1 (𝔢 ζ))) = 0
  rw [cliffordInnerL2_cauchyKernelL2_boundaryL2 (notMem_domainBoundary_of_mem_domainInner D hx)
    (memLp_boundary_of_cliffordSmooth g.2.1),
    hypersurfaceCauchy_of_mem_domainInner_of_tendsto D hx isOpen_univ (subset_univ _) hC1
      g.2.2.1 g.2.2.2, map_zero]

/-- For `x ∈ Ω⁺`: `Q[C(·, x)] = 0`, i.e. `T(·, x) = 0`. -/
theorem Q_cauchyKernelL2_of_mem_domainInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) : (hypersurfaceHilbertData D hn).Q (cauchyKernelL2 D x) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2
    ((hardyMinusBoundary_eq hn) ▸ cauchyKernelL2_mem_hardyMinusBoundary_orthogonal hx)

/-- For `x ∈ Ω⁺`: `Q⊥[C(·, x)] = C(·, x)`. -/
theorem Qperp_cauchyKernelL2_of_mem_domainInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    (hypersurfaceHilbertData D hn).Qperp (cauchyKernelL2 D x) = cauchyKernelL2 D x := by
  rw [(hypersurfaceHilbertData D hn).Qperp_apply, Q_cauchyKernelL2_of_mem_domainInner hn hx,
    sub_zero]

/-- **The Cauchy integral for `x ∈ Ω⁺` through `Q`** [BDeS08, p. 16]:
`C[f](x) = ⟨Q[C(·, x)], Q f⟩ + ⟨Q⊥[C(·, x)], Q⊥ f⟩ = ⟨Q⊥[C(·, x)], Q⊥ f⟩`. -/
theorem cliffordInnerL2_cauchyKernelL2_of_mem_domainInner {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) (f : HypersurfaceL2 D) :
    cliffordInnerL2 D (cauchyKernelL2 D x) f =
      cliffordInnerL2 D ((hypersurfaceHilbertData D hn).Qperp (cauchyKernelL2 D x))
        ((hypersurfaceHilbertData D hn).Qperp f) := by
  rw [cliffordInnerL2_eq_Q_add_Qperp hn, Q_cauchyKernelL2_of_mem_domainInner hn hx,
    cliffordInnerL2_zero_left, zero_add]

end SzegoOuter

/-! ## The Garabedian kernel (§9) -/

section Garabedian

variable {n : ℕ} (D : SmoothDomain (n + 1)) (hn : 2 ≤ n + 1)

local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-- **The Garabedian kernel** `L(ζ, x) = ν(ζ) S(ζ, x)` [BDeS08, p. 20]. -/
def garabedianKernelL2 (x : EuclideanPoint (n + 1)) : HypersurfaceL2 D :=
  normalMul D (szegoKernelL2 D hn x)

variable {D}

/-- `L(·, x) ∈ H₂⁺(∂Ω)⊥`. -/
theorem garabedianKernelL2_mem (x : EuclideanPoint (n + 1)) :
    garabedianKernelL2 D hn x ∈ (hardyPlusBoundary D)ᗮ := by
  rw [hardyPlusBoundary_eq hn]
  exact (hypersurfaceHilbertData D hn).ν_mem_hardyPlus_orthogonal
    ((hypersurfaceHilbertData D hn).P_mem _)

/-- **`L = P⊥[ν C]`** [BDeS08, p. 20]: `ν P[C(·, x)] = P⊥[ν C(·, x)]`. -/
theorem garabedianKernelL2_eq_Pperp (x : EuclideanPoint (n + 1)) :
    garabedianKernelL2 D hn x =
      (hypersurfaceHilbertData D hn).Pperp (normalMul D (cauchyKernelL2 D x)) :=
  ((hypersurfaceHilbertData D hn).Pperp_ν _).symm

/-- **`ν(ζ) C(ζ, x) = E(x − ζ)`** [BDeS08, p. 20], in `L²(∂Ω)`. -/
theorem normalMul_cauchyKernelL2 {x : EuclideanPoint (n + 1)} (hx : x ∉ domainBoundary D) :
    normalMul D (cauchyKernelL2 D x) =
      boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ)) := by
  rw [cauchyKernelL2, normalMul_boundaryL2 (memLp_cauchyKernelFun D hx)]
  refine boundaryL2_congr fun ζ hζ => ?_
  rw [cauchyKernelFun_eq_normal_mul, ← mul_assoc, cliffordNormal_mul_self D hζ, neg_one_mul,
    ← fundamentalSolution_neg, neg_sub]

/-- **`L = P⊥[E(x − ζ)]`** [BDeS08, p. 20]. -/
theorem garabedianKernelL2_eq_Pperp_fundamentalSolution {x : EuclideanPoint (n + 1)}
    (hx : x ∉ domainBoundary D) :
    garabedianKernelL2 D hn x = (hypersurfaceHilbertData D hn).Pperp
      (boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ))) := by
  rw [garabedianKernelL2_eq_Pperp, normalMul_cauchyKernelL2 hx]

include hn in
/-- **For `x ∈ Ω⁺`, `E(x − ζ) ∈ H₂⁻(∂Ω)`** [BDeS08, p. 20]. -/
theorem fundamentalSolution_sub_left_mem_hardyMinusBoundary {x : EuclideanPoint (n + 1)}
    (hx : x ∈ domainInner D) :
    boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ)) ∈ hardyMinusBoundary D := by
  have hm : MemLp (fun ζ => cliffordEuclideanCoord (n + 1)
      (fundamentalSolution (n + 1) (𝔢 ζ - x))) 2 D.surfaceMeasure := by
    have h := memLp_of_mem_lipschitzSubmodule (cauchyGenerator_mem_lipschitzSubmodule (D := D)
      (notMem_domainBoundary_of_mem_domainInner D hx) 1)
    simpa only [cauchyGenerator, mul_one] using h
  have h : boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (x - 𝔢 ζ)) =
      (-1 : ℝ) • boundaryL2 D (fun ζ => fundamentalSolution (n + 1) (𝔢 ζ - x)) := by
    rw [← boundaryL2_smul _ hm]
    exact congrArg (boundaryL2 D) (funext fun ζ => by
      rw [neg_one_smul, ← fundamentalSolution_neg, neg_sub])
  rw [h]
  exact Submodule.smul_mem _ _ (fundamentalSolution_sub_mem_hardyMinusBoundary hn hx)

include hn in
/-- `ν H₂⁺(∂Ω)⊥ = H₂⁺(∂Ω)`: for `h ⊥ H₂⁺`, `ν h ∈ H₂⁺(∂Ω)`. -/
theorem normalMul_mem_hardyPlusBoundary {h : HypersurfaceL2 D}
    (hh : h ∈ (hardyPlusBoundary D)ᗮ) : normalMul D h ∈ hardyPlusBoundary D := by
  rw [hardyPlusBoundary_eq hn] at hh ⊢
  exact (hypersurfaceHilbertData D hn).mem_hardyPlus_orthogonal_iff_ν_mem.1 hh

/-- **The Garabedian kernel reproduces `H₂⁺(∂Ω)⊥`** [BDeS08, p. 19]: for `h ⊥ H₂⁺`,
`C[ν h](x) = ⟨S(·, x), ν h⟩ = −⟨L(·, x), h⟩`. -/
theorem cliffordInnerL2_cauchyKernelL2_normalMul (x : EuclideanPoint (n + 1))
    {h : HypersurfaceL2 D} (hh : h ∈ (hardyPlusBoundary D)ᗮ) :
    cliffordInnerL2 D (cauchyKernelL2 D x) (normalMul D h) =
        cliffordInnerL2 D (szegoKernelL2 D hn x) (normalMul D h) ∧
      cliffordInnerL2 D (szegoKernelL2 D hn x) (normalMul D h) =
        -cliffordInnerL2 D (garabedianKernelL2 D hn x) h := by
  refine ⟨(cliffordInnerL2_szegoKernelL2 hn x (normalMul_mem_hardyPlusBoundary hn hh)).symm, ?_⟩
  rw [garabedianKernelL2, cliffordInnerL2_normalMul_left, neg_neg]

end Garabedian

/-! ## The examples of §7 and the Kerzman–Stein operator -/

section Examples

variable {n : ℕ} {D : SmoothDomain (n + 1)} (hn : 2 ≤ n + 1)

include hn in
/-- **`ν ∈ H₂⁺(∂Ω)⊥`** [BDeS08, p. 13], since `1 ∈ H₂⁺(∂Ω)`. -/
theorem normalMul_one_mem_orthogonal :
    normalMul D (boundaryL2 D fun _ => 1) ∈ (hardyPlusBoundary D)ᗮ := by
  have h1 := one_mem_hardyPlusBoundary (D := D) hn
  rw [hardyPlusBoundary_eq hn] at h1 ⊢
  exact (hypersurfaceHilbertData D hn).ν_mem_hardyPlus_orthogonal h1

/-- **`H*[ν] = −ν`** [BDeS08, p. 13]. -/
theorem Hstar_normalMul_one :
    (hypersurfaceHilbertData D hn).Hstar (normalMul D (boundaryL2 D fun _ => 1)) =
      -normalMul D (boundaryL2 D fun _ => 1) := by
  have h1 := one_mem_hardyPlusBoundary (D := D) hn
  rw [hardyPlusBoundary_eq hn] at h1
  exact (hypersurfaceHilbertData D hn).Hstar_ν_of_mem h1

/-- **`⟨ν, ν⟩ = ⟨1, 1⟩ = σ(∂Ω)`** [BDeS08, p. 13 (i)], for the Clifford-valued inner product. -/
theorem cliffordInnerL2_normalMul_one :
    cliffordInnerL2 D (normalMul D (boundaryL2 D fun _ => 1))
        (normalMul D (boundaryL2 D fun _ => 1)) =
      D.surfaceMeasure.real D.boundary • (1 : EuclideanCliffordAlgebra (n + 1)) := by
  rw [cliffordInnerL2_normalMul_normalMul, cliffordInnerL2_one_one]

/-- `‖1‖² = σ(∂Ω)`. -/
theorem norm_boundaryL2_one_sq :
    ‖(boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1)))‖ ^ 2 =
      D.surfaceMeasure.real D.boundary := by
  rw [← real_inner_self_eq_norm_sq, ← cliffordScalarCoord_cliffordInnerL2, cliffordInnerL2_one_one,
    map_smul, ← euclideanCliffordMonomial_empty, cliffordScalarCoord_euclideanCliffordMonomial,
    ite_eq_left_iff.2 fun h => absurd rfl h, smul_eq_mul, mul_one]

/-- **`‖ν‖² = ⟨1, 1⟩ = σ(∂Ω)`** [BDeS08, p. 13 (i)]. -/
theorem norm_normalMul_one_sq :
    ‖normalMul D (boundaryL2 D fun _ => (1 : EuclideanCliffordAlgebra (n + 1)))‖ ^ 2 =
      D.surfaceMeasure.real D.boundary := by
  rw [norm_normalMul, norm_boundaryL2_one_sq]

/-- **`⟨ν, H ν⟩ = ⟨H* ν, ν⟩ = −σ(∂Ω)`** [BDeS08, p. 13 (ii)]. -/
theorem inner_normalMul_one_hypersurfaceHilbertL2 :
    ⟪normalMul D (boundaryL2 D fun _ => 1),
        hypersurfaceHilbertL2 D hn (normalMul D (boundaryL2 D fun _ => 1))⟫_ℝ =
      -D.surfaceMeasure.real D.boundary := by
  have h1 := one_mem_hardyPlusBoundary (D := D) hn
  rw [hardyPlusBoundary_eq hn] at h1
  have h := (hypersurfaceHilbertData D hn).inner_ν_H_ν (boundaryL2 D fun _ => 1)
  rw [(hypersurfaceHilbertData D hn).inner_Hstar_ν_of_mem h1] at h
  change _ = _ at h
  rw [show hypersurfaceHilbertL2 D hn = (hypersurfaceHilbertData D hn).H from rfl,
    show normalMul D = (hypersurfaceHilbertData D hn).ν from rfl, h,
    real_inner_self_eq_norm_sq]
  exact congrArg Neg.neg norm_normalMul_one_sq

/-- **`‖H ν‖ = ‖H* 1‖`** [BDeS08, p. 13 (iii)]. -/
theorem norm_hypersurfaceHilbertL2_normalMul_one :
    ‖hypersurfaceHilbertL2 D hn (normalMul D (boundaryL2 D fun _ => 1))‖ =
      ‖(hypersurfaceHilbertData D hn).Hstar (boundaryL2 D fun _ => 1)‖ :=
  (hypersurfaceHilbertData D hn).norm_H_ν _

/-- **The Kerzman–Stein operator** `A = ½(H − H*)` [BDeS08, p. 15] is the operator of the
non-singular kernel `kerzmanSteinKernel` (`kerzmanSteinOp_eq_ks`). -/
theorem kerzmanSteinOp_eq_half_smul :
    kerzmanSteinOp D hn = (1 / 2 : ℝ) • (hypersurfaceHilbertL2 D hn -
      ContinuousLinearMap.adjoint (hypersurfaceHilbertL2 D hn)) :=
  kerzmanSteinOp_eq_ks hn

end Examples

end CliffordAnalysis
