/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.FunctionTheory.DiracEigenBergmanGauss
public import CliffordAnalysis.Smooth.CliffordGegenbauerHermiteLimit

/-!
# The Bergman kernel of `ML_p2(ℝ^m, e^{−r²/2})`

[BSVA, Theorem 3.2, pp. 13–16]: the explicit reproducing kernel of the square-integrable
polymonogenic functions of order `p` with the Gaussian weight, `f` of class `C^p` in `ℝ^m`,
`m = n + 1 ≥ 2`, `∂ₓ^p f = 0`, `∫ e^{−|x|²/2} |f|² < ∞`, in the generalized Clifford–Hermite
polynomials `H_{s,k} = cliffordHermiteRadial (n + 1) k s`.

## Main results

* `exists_polymonogenic_expansion` — **the expansion** `f = ∑_k F_k`,
  `F_k = ∑_{j<p} xʲ M_{j,k}` with `M_{j,k} ∈ M_k`, at every point, the projections `P(k)`, `Q(k)` of
  the traces of `f` on every sphere being those of `F_k`: Almansi's decomposition
  `f = ∑_{j<p} xʲ g_j` with monogenic `g_j` ([MR02, Theorem 2.1]), the expansion of each `g_j` in
  `ℝ^m` (`exists_diracEigenMode_expansion_univ` at `λ = 0`), `(xʲ g)_R = Rʲ Ωʲ g_R`
  (`hardySlice_posPow`), and `P(k) Ω = Ω Q(k)`, `Q(k) Ω = Ω P(k)`.  This is what the paper uses
  of Sommen's decomposition, which it cites from its [8] (F. Sommen, 1988).
* `polyGaussMode` — the `k`-th term `K_k(x) = ∑_{s<p} γ_{s,k}⁻¹ H_{s,k}(x) ρᵏ K_k(x, ω′)
  \overline{H_{s,k}(ρω′)}`, `K_k(·, ω′)` the reproducing kernel of `M_k`; `polyGaussKernel` — the
  kernel `K_p(ρω′, x) = ∑_{i<p} xⁱ G_i(x)` with `G_i` monogenic in `ℝ^m`
  (`polyGaussMonogenic_monogenic`, `diracEigen_of_normalOnUnitBall` at `λ = 0`), so that
  `K_p(ρω′, ·)` is polymonogenic of order `p` (`polyGaussKernel_polymonogenic`, [MR02,
  Theorem 2.1]); `|K_k(x)| ≤ D e^{|x|} (c|x|)ᵏ/k!` (`exists_norm_polyGaussMode_le`), from
  `γ_{s,k} ≥ 2ᵏ Γ(ν₀ + 1) k!` and coefficients of `H_{s,k}` growing polynomially in `k`; the series
  converges to `K_p` at every point (`hasSum_polyGaussKernel`), and `K_p(ρω′, ·)` is square
  integrable with the weight (`integrable_polyGaussKernel`).
* `gaussianInner_polyGaussMode_piece` — **the finite-dimensional reproduction**
  `(K_k, F_k) = F_k(ρω′)`: by the orthogonality `⟨H_s(K), H_t(Q)⟩ = δ_{st} γ_{s,k} ∫ K̄ Q dσ`
  (`polyGaussFunctional_cliffordHermite`) and `xʲ ∈ span{h_t : t ≤ j}`
  (`X_pow_mem_span_hermiteRadial`).
* `integral_polyGaussMode_congr` — `(K_k, f) = (K_k, F_k)`: in polar coordinates the sphere
  integrals only see `P(k)`, `Q(k)` of the traces (`sphereIntegral_monogenicBasisKernel_congr`).
* `eq_diracEigenGaussInner_polyGaussKernel` — **the reproducing property**
  `f(ρω′) = (K_p(ρω′, ·), f)`, by dominated convergence over `k`.
* `hasSum_polyGaussKernel_printed` — **the paper's form**, `m ≥ 3`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))
local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)

/-! ## Traces of `x f` -/

theorem eq_of_sphereL2Clifford_ae_eq {N : ℕ} {F G : CliffordSphereL2 N}
    (h : sphereL2Clifford F =ᵐ[sphereMeasure N] sphereL2Clifford G) : F = G := by
  refine Lp.ext (h.mono fun η hη => ?_)
  have := congrArg (cliffordEuclideanCoord N) hη
  simpa [sphereL2Clifford] using this

theorem sphereL2Clifford_hardySlice_ae_eq
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun x => 𝔈 (f x)) (R : ℝ) :
    sphereL2Clifford (hardySlice f R) =ᵐ[sphereMeasure (n + 1)] fun η => f (R • 𝔢 η) := by
  have hc : Continuous fun u : unitSphere (n + 1) => cliffordCoordinates f (R • 𝔢 u) :=
    hf.comp (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
  rw [hardySlice_of_continuous hc]
  exact sphereL2Clifford_sphereDataL2_ae_eq hc

theorem continuous_coord_posPow {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun x => 𝔈 (f x)) (j : ℕ) : Continuous fun x => 𝔈 (posPow j f x) := by
  induction j with
  | zero => simpa [posPow_zero] using hf
  | succ j ih =>
    have hL : Continuous fun x : EuclideanPoint (n + 1) => 𝔈 (ι₁ x) :=
      (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ι₁)).continuous
    have := continuousOn_univ.1 (continuousOn_coord_mul (n := n) (s := univ) hL.continuousOn
      ih.continuousOn)
    refine this.congr fun x => ?_
    simp only [posPow, pow_succ', mul_assoc]

/-- **The trace of `x f`**: `(x f)_R = R Ω f_R`. -/
theorem hardySlice_posPow_one {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun x => 𝔈 (f x)) (R : ℝ) :
    hardySlice (posPow 1 f) R = R • spherePositionL2 (n + 1) (hardySlice f R) := by
  have hc := continuous_coord_posPow hf 1
  refine eq_of_sphereL2Clifford_ae_eq ?_
  filter_upwards [sphereL2Clifford_hardySlice_ae_eq hc R,
    Lp.coeFn_smul R (spherePositionL2 (n + 1) (hardySlice f R)),
    sphereL2Clifford_spherePositionL2_ae_eq (hardySlice f R),
    sphereL2Clifford_hardySlice_ae_eq hf R] with η h1 h2 h3 h4
  simp only [sphereL2Clifford] at h1 h3 h4 ⊢
  rw [h1, h2, Pi.smul_apply, map_smul, h3, h4]
  simp only [posPow, pow_one, map_smul, smul_mul_assoc]

/-- `(xʲ f)_R = Rʲ Ωʲ f_R`. -/
theorem hardySlice_posPow {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : Continuous fun x => 𝔈 (f x)) (R : ℝ) (j : ℕ) :
    hardySlice (posPow j f) R =
      R ^ j • (spherePositionL2 (n + 1))^[j] (hardySlice f R) := by
  induction j with
  | zero => simp [posPow_zero]
  | succ j ih =>
    have hc := continuous_coord_posPow hf j
    have e : posPow (j + 1) f = posPow 1 (posPow j f) := by
      funext y; simp only [posPow, pow_succ', pow_zero, one_mul, mul_assoc]
    rw [e, hardySlice_posPow_one hc, ih, map_smul, smul_smul, pow_succ',
      Function.iterate_succ_apply', mul_comm]

theorem hardySlice_finset_sum {ι : Type*} (s : Finset ι)
    {h : ι → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hc : ∀ i, Continuous fun x => 𝔈 (h i x)) (R : ℝ) :
    hardySlice (fun x => ∑ i ∈ s, h i x) R = ∑ i ∈ s, hardySlice (h i) R := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : Continuous fun u : unitSphere (n + 1) =>
        cliffordCoordinates (fun _ : EuclideanPoint (n + 1) => (0 : EuclideanCliffordAlgebra (n + 1)))
          (R • 𝔢 u) := by simp [cliffordCoordinates_apply]; exact continuous_const
    have := hardySlice_smul h0 0
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    have hs : Continuous fun x => 𝔈 (∑ i ∈ s, h i x) := by
      simp only [map_sum]; exact continuous_finsetSum _ fun i _ => hc i
    have hsl : ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        (Continuous fun x => 𝔈 (g x)) →
        Continuous fun u : unitSphere (n + 1) => cliffordCoordinates g (R • 𝔢 u) := fun g hg =>
      hg.comp (((𝔢).continuous.comp continuous_subtype_val).const_smul R)
    rw [hardySlice_add (hsl _ (hc a)) (hsl _ hs), ih]

/-! ## The projections under `Ω` -/

/-- `Q(k)(Ω F) = Ω P(k) F`. -/
theorem sphericalMonogenicPositionProjection_spherePositionL2 {N : ℕ} (k : ℕ)
    (F : CliffordSphereL2 N) :
    sphericalMonogenicPositionProjection N k (spherePositionL2 N F) =
      spherePositionL2 N (sphericalMonogenicProjection N k F) := by
  rw [sphericalMonogenicPositionProjection_eq_neg, spherePositionL2_spherePositionL2, map_neg,
    map_neg, neg_neg]

/-- Two classes with the same `P(k)` and `Q(k)` keep them under `Ωʲ`. -/
theorem projections_iterate_spherePositionL2 {N k : ℕ} {F G : CliffordSphereL2 N}
    (h1 : sphericalMonogenicProjection N k F = sphericalMonogenicProjection N k G)
    (h2 : sphericalMonogenicPositionProjection N k F = sphericalMonogenicPositionProjection N k G)
    (j : ℕ) :
    sphericalMonogenicProjection N k ((spherePositionL2 N)^[j] F) =
        sphericalMonogenicProjection N k ((spherePositionL2 N)^[j] G) ∧
      sphericalMonogenicPositionProjection N k ((spherePositionL2 N)^[j] F) =
        sphericalMonogenicPositionProjection N k ((spherePositionL2 N)^[j] G) := by
  induction j with
  | zero => exact ⟨h1, h2⟩
  | succ j ih =>
    simp only [Function.iterate_succ_apply', sphericalMonogenicProjection_spherePositionL2,
      sphericalMonogenicPositionProjection_spherePositionL2, ih.1, ih.2]
    exact ⟨trivial, trivial⟩

/-! ## The expansion of a polymonogenic function -/

/-- The degree-`k` piece `∑_{j<p} xʲ M_{j,k}(x)` of the expansion, `M_{j,k}` the modes of
`diracEigenMode 0`. -/
def polyGaussPiece (p k : ℕ) (P : ℕ → CliffordPolynomial (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun x => ∑ j ∈ Finset.range p, posPow j (diracEigenMode 0 k (P j)) x

theorem continuous_coord_diracEigenMode (μ : ℝ) (k : ℕ) (P : CliffordPolynomial (n + 1)) :
    Continuous fun x => 𝔈 (diracEigenMode μ k P x) :=
  (contDiff_diracEigenMode μ k P).continuous

/-- The projections of the trace of a mode of `diracEigenMode`. -/
theorem projections_hardySlice_diracEigenMode (μ : ℝ) {k : ℕ} {P : CliffordPolynomial (n + 1)}
    (hP : P ∈ homogeneousMonogenicSubmodule (n + 1) k) (R : ℝ) :
    sphericalMonogenicProjection (n + 1) k (hardySlice (diracEigenMode μ k P) R) =
        modeRadialU n μ k R • sphereRestrictL2 (n + 1) P ∧
      sphericalMonogenicPositionProjection (n + 1) k (hardySlice (diracEigenMode μ k P) R) =
        modeRadialV n μ k R • sphereRestrictL2 (n + 1) (polynomialPosition P) := by
  have hPh := ((mem_homogeneousMonogenicSubmodule _).1 hP).1
  have h1 : sphereRestrictL2 (n + 1) P ∈ sphericalMonogenicL2 (n + 1) k := ⟨P, hP, rfl⟩
  have h2 : sphereRestrictL2 (n + 1) (polynomialPosition P) ∈
      sphericalMonogenicPositionL2 (n + 1) k := ⟨polynomialPosition P, ⟨P, hP, rfl⟩, rfl⟩
  have ho := sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 (n := n + 1) k k
  rw [hardySlice_diracEigenMode μ hPh, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  refine ⟨?_, ?_⟩
  · rw [sphericalMonogenicProjection, Submodule.starProjection_eq_self_iff.2 h1,
      (Submodule.starProjection_apply_eq_zero_iff _).2 (ho.symm h2), smul_zero, add_zero]
  · rw [sphericalMonogenicPositionProjection, Submodule.starProjection_eq_self_iff.2 h2,
      (Submodule.starProjection_apply_eq_zero_iff _).2 (ho h1), smul_zero, zero_add]

/-- **The expansion of a polymonogenic function in `ℝ^m`**: for `f` of class `C^p` with
`∂ₓ^p f = 0`, `m = n + 1 ≥ 2`, there are `M_{j,k} ∈ M_k` with `f = ∑_k ∑_{j<p} xʲ M_{j,k}` at every
point, and on every sphere `|x| = R` the projections `P(k)`, `Q(k)` of the trace of `f` are those
of the trace of its degree-`k` piece: by Almansi's decomposition `f = ∑_{j<p} xʲ g_j`, `g_j`
monogenic ([MR02, Theorem 2.1], `smoothDirac_iterate_eqOn_zero_iff`), the expansion of each `g_j`
(`exists_diracEigenMode_expansion_univ` at `λ = 0`), `(xʲ g)_R = Rʲ Ωʲ g_R` and
`P(k) Ω = Ω Q(k)`, `Q(k) Ω = Ω P(k)`. -/
theorem exists_polymonogenic_expansion (hn : 1 ≤ n) {p : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContDiff ℝ p fun y => 𝔈 (f y)) (hD : ∀ y, smoothDirac^[p] f y = 0) :
    ∃ P : ℕ → ℕ → CliffordPolynomial (n + 1),
      (∀ j k, P j k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      (∀ k (R : ℝ), 0 < R →
        sphericalMonogenicProjection (n + 1) k (hardySlice f R) =
            sphericalMonogenicProjection (n + 1) k
              (hardySlice (polyGaussPiece p k fun j => P j k) R) ∧
          sphericalMonogenicPositionProjection (n + 1) k (hardySlice f R) =
            sphericalMonogenicPositionProjection (n + 1) k
              (hardySlice (polyGaussPiece p k fun j => P j k) R)) ∧
      ∀ x, HasSum (fun k => 𝔈 (polyGaussPiece p k (fun j => P j k) x)) (𝔈 (f x)) := by
  classical
  have hsm := cliffordSmoothOn_of_smoothDirac_iterate_eqOn_zero (by omega) isOpen_univ
    hf.contDiffOn fun y _ => hD y
  obtain ⟨g, hg, hfg⟩ := (smoothDirac_iterate_eqOn_zero_iff (by omega) isOpen_univ
    (starConvex_univ 0) p hsm).1 fun y _ => hD y
  set g' : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) := fun j =>
    if j < p then g j else fun _ => 0
  have hg' : ∀ j, ContDiff ℝ 1 (fun x => 𝔈 (g' j x)) ∧
      ∀ x, smoothDirac (g' j) x = (0 : ℝ) • g' j x := fun j => by
    by_cases hj : j < p
    · simp only [g', hj, ite_true, zero_smul]
      exact ⟨(contDiffOn_univ.1 (hg j hj).1).of_le (by simp), fun x => (hg j hj).2 x trivial⟩
    · simp only [g', hj, ite_false, map_zero, zero_smul]
      exact ⟨contDiff_const, fun x => by simp [smoothDirac, smoothPartial_const]⟩
  choose P hP hproj hsum using fun j => exists_diracEigenMode_expansion_univ (μ := 0) hn
    (hg' j).1 (hg' j).2
  have hfg' : ∀ x, f x = ∑ j ∈ Finset.range p, posPow j (g' j) x := fun x => by
    rw [hfg x trivial]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [g', Finset.mem_range.1 hj, ite_true]
  have hgc : ∀ j, Continuous fun x => 𝔈 (g' j x) := fun j => (hg' j).1.continuous
  refine ⟨P, hP, fun k R hR => ?_, fun x => ?_⟩
  · have e1 : hardySlice f R = ∑ j ∈ Finset.range p,
        R ^ j • (spherePositionL2 (n + 1))^[j] (hardySlice (g' j) R) := by
      rw [show f = fun x => ∑ j ∈ Finset.range p, posPow j (g' j) x from funext hfg',
        hardySlice_finset_sum _ fun j => continuous_coord_posPow (hgc j) j]
      exact Finset.sum_congr rfl fun j _ => hardySlice_posPow (hgc j) R j
    have e2 : hardySlice (polyGaussPiece p k fun j => P j k) R = ∑ j ∈ Finset.range p,
        R ^ j • (spherePositionL2 (n + 1))^[j] (hardySlice (diracEigenMode 0 k (P j k)) R) := by
      unfold polyGaussPiece
      rw [hardySlice_finset_sum _ fun j =>
        continuous_coord_posPow (continuous_coord_diracEigenMode 0 k _) j]
      exact Finset.sum_congr rfl fun j _ =>
        hardySlice_posPow (continuous_coord_diracEigenMode 0 k _) R j
    have key : ∀ j, sphericalMonogenicProjection (n + 1) k
          ((spherePositionL2 (n + 1))^[j] (hardySlice (g' j) R)) =
        sphericalMonogenicProjection (n + 1) k
          ((spherePositionL2 (n + 1))^[j] (hardySlice (diracEigenMode 0 k (P j k)) R)) ∧
        sphericalMonogenicPositionProjection (n + 1) k
          ((spherePositionL2 (n + 1))^[j] (hardySlice (g' j) R)) =
        sphericalMonogenicPositionProjection (n + 1) k
          ((spherePositionL2 (n + 1))^[j] (hardySlice (diracEigenMode 0 k (P j k)) R)) :=
      fun j => projections_iterate_spherePositionL2
        (((hproj j) k R hR).1.trans (projections_hardySlice_diracEigenMode 0 (hP j k) R).1.symm)
        (((hproj j) k R hR).2.trans (projections_hardySlice_diracEigenMode 0 (hP j k) R).2.symm) j
    rw [e1, e2]
    simp only [map_sum, map_smul]
    exact ⟨Finset.sum_congr rfl fun j _ => by rw [(key j).1],
      Finset.sum_congr rfl fun j _ => by rw [(key j).2]⟩
  · rw [hfg' x, map_sum]
    simp only [polyGaussPiece, map_sum]
    refine hasSum_sum fun j _ => ?_
    set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
      cliffordMulCoord (n + 1) (𝔈 (ι₁ x ^ j))
    have hL : ∀ a, L (𝔈 a) = 𝔈 (ι₁ x ^ j * a) := fun a => by
      simp only [L, cliffordMulCoord_apply]
    have := (hsum j x).mapL L
    simp only [hL] at this
    exact this

/-! ## The kernel -/

/-- `H_{s,k}(x) = ∑_{i<p} [h_{s,k}]_i xⁱ` for `s < p`. -/
theorem cliffordHermiteRadial_eq_sum_range {p s : ℕ} (hs : s < p) (k : ℕ)
    (x : EuclideanPoint (n + 1)) :
    cliffordHermiteRadial (n + 1) k s x =
      ∑ i ∈ Finset.range p, (hermiteRadial (n + 1 + 2 * k) s).coeff i • ι₁ x ^ i := by
  rw [cliffordHermiteRadial, Polynomial.aeval_eq_sum_range'
    ((natDegree_hermiteRadial_le _ s).trans_lt hs)]

/-- The coefficient `b_{i,k} = ρᵏ ∑_{s<p} γ_{s,k}⁻¹ [h_{s,k}]_i \overline{H_{s,k}(ρω′)}`. -/
def polyGaussCoeff (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (i k : ℕ) :
    EuclideanCliffordAlgebra (n + 1) :=
  ∑ s ∈ Finset.range p, (ρ ^ k * (cliffordHermiteGamma (n + 1) s k)⁻¹ *
    (hermiteRadial (n + 1 + 2 * k) s).coeff i) •
      cliffordConj (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w))

/-- The monogenic polynomial `K_k(·, ω′) b_{i,k}` of degree `k`. -/
def polyGaussPoly (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (i k : ℕ) :
    CliffordPolynomial (n + 1) :=
  polynomialRightMul (polyGaussCoeff p ρ w i k) (monogenicBasisKernelPoly (n + 1) k w)

theorem polyGaussPoly_mem (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (i k : ℕ) :
    polyGaussPoly p ρ w i k ∈ homogeneousMonogenicSubmodule (n + 1) k := by
  rw [polyGaussPoly, ← op_smul_eq_polynomialRightMul]
  exact (homogeneousMonogenicRightSubmodule (n + 1) k).smul_mem _
    (monogenicBasisKernelPoly_mem k w)

/-- **The `k`-th term of the kernel** `∑_{s<p} γ_{s,k}⁻¹ H_{s,k}(x) ρᵏ K_k(x, ω′)
\overline{H_{s,k}(ρω′)}`, `K_k(x, ω′)` the polynomial of the reproducing kernel of `M_k`. -/
def polyGaussMode (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ) (x : EuclideanPoint (n + 1)) :
    EuclideanCliffordAlgebra (n + 1) :=
  ∑ s ∈ Finset.range p, (cliffordHermiteGamma (n + 1) s k)⁻¹ •
    (cliffordHermiteRadial (n + 1) k s x *
      (ρ ^ k • cliffordPolynomialRealize (n + 1) (monogenicBasisKernelPoly (n + 1) k w) x) *
      cliffordConj (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)))

/-- The term of the kernel is `∑_{i<p} xⁱ K_k(x, ω′) b_{i,k}`. -/
theorem polyGaussMode_eq_sum (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    (x : EuclideanPoint (n + 1)) :
    polyGaussMode p ρ w k x = ∑ i ∈ Finset.range p,
      ι₁ x ^ i * cliffordPolynomialRealize (n + 1) (polyGaussPoly p ρ w i k) x := by
  simp only [polyGaussPoly, cliffordPolynomialRealize_polynomialRightMul, polyGaussCoeff,
    polyGaussMode]
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [cliffordHermiteRadial_eq_sum_range (Finset.mem_range.1 hs), Finset.sum_mul, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
  congr 1
  ring

/-- `diracEigenMode 0` is `Γ(ν_k + 1)⁻¹` times the polynomial. -/
theorem diracEigenMode_zero_apply (k : ℕ) (P : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode 0 k P x =
      (Real.Gamma (besselOrder n k + 1))⁻¹ • cliffordPolynomialRealize (n + 1) P x := by
  rw [diracEigenMode, eigenRadialB, eigenRadialA, zero_div, zero_mul, zero_smul, sub_zero,
    zero_pow two_ne_zero, zero_mul, normalizedBessel_zero (neg_one_lt_besselOrder n k)]

/-! ## Bounds of the terms -/

theorem abs_hermiteCoeff_le (N e q i : ℕ) (he : e ≤ 1) :
    |hermiteCoeff N e q i| ≤ 2 ^ q * ((N : ℝ) + 2 * q + 2) ^ q := by
  unfold hermiteCoeff
  have hf : ∀ l ∈ Finset.Ico i q, 0 ≤ hermiteFactor N e l ∧
      hermiteFactor N e l ≤ (N : ℝ) + 2 * q + 2 := fun l hl => by
    have := (Finset.mem_Ico.1 hl).2
    refine ⟨by unfold hermiteFactor; positivity, ?_⟩
    unfold hermiteFactor
    have h1 : (l : ℝ) + 1 ≤ q := by exact_mod_cast this
    have h2 : (e : ℝ) ≤ 1 := by exact_mod_cast he
    push_cast
    linarith
  have hP0 : 0 ≤ ∏ l ∈ Finset.Ico i q, hermiteFactor N e l :=
    Finset.prod_nonneg fun l hl => (hf l hl).1
  rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hP0)]
  have hc : (q.choose i : ℝ) ≤ 2 ^ q := by exact_mod_cast Nat.choose_le_two_pow q i
  have hP : ∏ l ∈ Finset.Ico i q, hermiteFactor N e l ≤ ((N : ℝ) + 2 * q + 2) ^ q := by
    refine (Finset.prod_le_prod₀ (fun l hl => (hf l hl).1) (fun l hl => (hf l hl).2)).trans ?_
    rw [Finset.prod_const, Nat.card_Ico]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]) (Nat.sub_le _ _)
  exact mul_le_mul hc hP hP0 (by positivity)

/-- **The coefficients of `h_{s,k}` grow polynomially in `k`**: `|[h_{s,k}]_i| ≤ B (k + 1)^p`
for `s < p`. -/
theorem exists_abs_coeff_hermiteRadial_le (p : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ k s i, s < p →
    |(hermiteRadial (n + 1 + 2 * k) s).coeff i| ≤ B * ((k : ℝ) + 1) ^ p := by
  set c : ℝ := 2 ^ p * ((n : ℝ) + 3 + 2 * p) ^ p
  refine ⟨(p + 1) * c, by positivity, fun k s i hs => ?_⟩
  unfold hermiteRadial
  rw [Polynomial.finsetSum_coeff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hq : s / 2 + 1 ≤ p + 1 := by omega
  have hterm : ∀ j ∈ Finset.range (s / 2 + 1),
      |(Polynomial.C (hermiteCoeff (n + 1 + 2 * k) (s % 2) (s / 2) j) *
        Polynomial.X ^ (2 * j + s % 2)).coeff i| ≤ c * ((k : ℝ) + 1) ^ p := fun j _ => by
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · refine (abs_hermiteCoeff_le _ _ _ _ (Nat.lt_succ_iff.1 (Nat.mod_lt s two_pos))).trans ?_
      have hq' : s / 2 ≤ p := by omega
      have h1 : (2 : ℝ) ^ (s / 2) ≤ 2 ^ p := pow_le_pow_right₀ (by norm_num) hq'
      have hb : ((n + 1 + 2 * k : ℕ) : ℝ) + 2 * (s / 2 : ℕ) + 2 ≤
          ((n : ℝ) + 3 + 2 * p) * ((k : ℝ) + 1) := by
        have : ((s / 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast hq'
        push_cast
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
          (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
      have h0 : (1 : ℝ) ≤ ((n + 1 + 2 * k : ℕ) : ℝ) + 2 * (s / 2 : ℕ) + 2 := by
        have := (Nat.cast_nonneg (n + 1 + 2 * k) : (0 : ℝ) ≤ _)
        have := (Nat.cast_nonneg (s / 2) : (0 : ℝ) ≤ _)
        linarith
      calc 2 ^ (s / 2) * (((n + 1 + 2 * k : ℕ) : ℝ) + 2 * (s / 2 : ℕ) + 2) ^ (s / 2)
          ≤ 2 ^ p * (((n + 1 + 2 * k : ℕ) : ℝ) + 2 * (s / 2 : ℕ) + 2) ^ p := by
            gcongr
        _ ≤ 2 ^ p * (((n : ℝ) + 3 + 2 * p) * ((k : ℝ) + 1)) ^ p := by gcongr
        _ = c * ((k : ℝ) + 1) ^ p := by simp only [c]; rw [mul_pow]; ring
    · simp only [abs_zero]; positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ((s / 2 + 1 : ℕ) : ℝ) ≤ p + 1 := by exact_mod_cast hq
  have : 0 ≤ c * ((k : ℝ) + 1) ^ p := by positivity
  nlinarith

theorem gamma_le_gamma_nat_add {x : ℝ} (hx : 1 ≤ x) (j : ℕ) :
    Real.Gamma x ≤ Real.Gamma (j + x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (1 : ℝ) ≤ j + x := by have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j); linarith
    rw [show ((j + 1 : ℕ) : ℝ) + x = (j + x) + 1 by push_cast; ring,
      Real.Gamma_add_one (by linarith)]
    have := Real.Gamma_pos_of_pos (by linarith : (0 : ℝ) < j + x)
    nlinarith

/-- `γ_{s,k} ≥ 2ᵏ Γ(ν₀ + 1) k!`, `m ≥ 2`. -/
theorem le_cliffordHermiteGamma (hn : 1 ≤ n) (s k : ℕ) :
    2 ^ k * (Real.Gamma (besselOrder n 0 + 1) * k.factorial) ≤
      cliffordHermiteGamma (n + 1) s k := by
  unfold cliffordHermiteGamma
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ ((s : ℝ) + k + ((n + 1 : ℕ) : ℝ) / 2 - 1) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have := (Nat.cast_nonneg s : (0 : ℝ) ≤ s)
    push_cast
    linarith
  have hG : Real.Gamma (besselOrder n 0 + 1) * k.factorial ≤
      Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2)) := by
    refine (gamma_mul_factorial_le_gamma_besselOrder hn k).trans (le_of_eq_of_le ?_
      (gamma_le_gamma_nat_add ?_ _))
    · congr 1; unfold besselOrder; push_cast; ring
    · have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); push_cast; linarith
  have hf : (1 : ℝ) ≤ (s / 2).factorial := Nat.one_le_cast.2 (Nat.factorial_pos _)
  have h0 : 0 ≤ Real.Gamma (besselOrder n 0 + 1) * k.factorial :=
    mul_nonneg (Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n 0])).le
      (Nat.cast_nonneg _)
  calc 2 ^ k * (Real.Gamma (besselOrder n 0 + 1) * k.factorial)
      ≤ 2 ^ ((s : ℝ) + k + ((n + 1 : ℕ) : ℝ) / 2 - 1) * 1 *
          Real.Gamma (((s + 1) / 2 : ℕ) + ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2)) := by
        rw [mul_one]; exact mul_le_mul h2 hG h0 (by positivity)
    _ ≤ _ := by gcongr

/-- `|H_{s,k}(y)| ≤ C (k + 1)^p` for `s < p`, `y` fixed. -/
theorem exists_norm_cliffordHermiteRadial_le (p : ℕ) (y : EuclideanPoint (n + 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k s, s < p →
      ‖𝔈 (cliffordHermiteRadial (n + 1) k s y)‖ ≤ C * ((k : ℝ) + 1) ^ p := by
  obtain ⟨B, hB, hb⟩ := exists_abs_coeff_hermiteRadial_le (n := n) p
  set Cy := ∑ i ∈ Finset.range p, ‖𝔈 (ι₁ y ^ i)‖
  have hCy : 0 ≤ Cy := Finset.sum_nonneg fun i _ => norm_nonneg _
  refine ⟨B * Cy, by positivity, fun k s hs => ?_⟩
  rw [cliffordHermiteRadial_eq_sum_range hs, map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range p, ‖𝔈 ((hermiteRadial (n + 1 + 2 * k) s).coeff i • ι₁ y ^ i)‖
      ≤ ∑ i ∈ Finset.range p, B * ((k : ℝ) + 1) ^ p * ‖𝔈 (ι₁ y ^ i)‖ :=
        Finset.sum_le_sum fun i _ => by
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hb k s i hs) (norm_nonneg _)
    _ = B * Cy * ((k : ℝ) + 1) ^ p := by rw [← Finset.mul_sum]; ring

/-- `|b_{i,k}| ≤ D (k + 1)^{2p} (ρ/2)ᵏ/k!`. -/
theorem exists_norm_polyGaussCoeff_le (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i k,
      ‖𝔈 (polyGaussCoeff p ρ w i k)‖ ≤
        D * ((k : ℝ) + 1) ^ (2 * p) * ((ρ / 2) ^ k / k.factorial) := by
  obtain ⟨B, hB, hb⟩ := exists_abs_coeff_hermiteRadial_le (n := n) p
  obtain ⟨C, hC, hc⟩ := exists_norm_cliffordHermiteRadial_le (n := n) p (ρ • 𝔢 w)
  set G0 := Real.Gamma (besselOrder n 0 + 1)
  have hG0 : 0 < G0 := Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n 0])
  set cc := ‖cliffordConjCoord (n + 1)‖
  refine ⟨p * (B * (cc * C)) / G0, by positivity, fun i k => ?_⟩
  have hk : (0 : ℝ) < k.factorial := by positivity
  have hterm : ∀ s ∈ Finset.range p,
      ‖𝔈 ((ρ ^ k * (cliffordHermiteGamma (n + 1) s k)⁻¹ *
        (hermiteRadial (n + 1 + 2 * k) s).coeff i) •
          cliffordConj (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)))‖ ≤
        B * (cc * C) / G0 * ((k : ℝ) + 1) ^ (2 * p) * ((ρ / 2) ^ k / k.factorial) := by
    intro s hs
    have hs' := Finset.mem_range.1 hs
    have hγ := le_cliffordHermiteGamma hn s k
    have hγ0 : 0 < cliffordHermiteGamma (n + 1) s k := cliffordHermiteGamma_pos (by omega) s k
    have hconj : ‖𝔈 (cliffordConj (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)))‖ ≤
        cc * (C * ((k : ℝ) + 1) ^ p) := by
      rw [← cliffordConjCoord_apply]
      exact ((cliffordConjCoord (n + 1)).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hc k s hs') (norm_nonneg _))
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hρ k),
      abs_of_pos (inv_pos.2 hγ0)]
    have hinv : (cliffordHermiteGamma (n + 1) s k)⁻¹ ≤ (2 ^ k * (G0 * k.factorial))⁻¹ :=
      inv_anti₀ (by positivity) hγ
    calc ρ ^ k * (cliffordHermiteGamma (n + 1) s k)⁻¹ *
          |(hermiteRadial (n + 1 + 2 * k) s).coeff i| *
          ‖𝔈 (cliffordConj (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)))‖
        ≤ ρ ^ k * (2 ^ k * (G0 * k.factorial))⁻¹ * (B * ((k : ℝ) + 1) ^ p) *
          (cc * (C * ((k : ℝ) + 1) ^ p)) := by
          gcongr
          exact hb k s i hs'
      _ = B * (cc * C) / G0 * ((k : ℝ) + 1) ^ (2 * p) * ((ρ / 2) ^ k / k.factorial) := by
          rw [div_pow]
          field_simp
          ring
  rw [polyGaussCoeff, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `|K_k(x, ω′)| ≤ A (k + 1)^{2m} |x|ᵏ`. -/
theorem exists_norm_realize_monogenicBasisKernelPoly_le (hn : 1 ≤ n) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (k : ℕ) (w : unitSphere (n + 1)) (x : EuclideanPoint (n + 1)),
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (monogenicBasisKernelPoly (n + 1) k w) x)‖ ≤
        A * ((k : ℝ) + 1) ^ (2 * n + 2) * euclideanNorm x ^ k := by
  obtain ⟨A, hA, hb⟩ := exists_norm_monogenicBasisKernel_le_pow (n := n) hn
  refine ⟨A, hA, fun k w x => ?_⟩
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  have hZ := ((mem_homogeneousMonogenicSubmodule _).1 (monogenicBasisKernelPoly_mem (N := n + 1)
    k w)).1
  have e : cliffordPolynomialRealize (n + 1) (monogenicBasisKernelPoly (n + 1) k w) (𝔢 u) =
      monogenicBasisKernel (n + 1) k u w := by
    rw [← sphereRestrict_monogenicBasisKernelPoly]; rfl
  conv_lhs => rw [hu]
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous hZ, e, map_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (euclideanNorm_nonneg x) k)]
  have h := hb k u w
  have := pow_nonneg (euclideanNorm_nonneg x) k
  nlinarith

/-- **The bound of the monogenic terms**: `|K_k(x, ω′) b_{i,k}| ≤ D (c|x|)ᵏ/k!`, `c = eρ/2`. -/
theorem exists_norm_polyGaussPoly_le (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ i k x,
      ‖𝔈 (cliffordPolynomialRealize (n + 1) (polyGaussPoly p ρ w i k) x)‖ ≤
        D * ((Real.exp 1 * ρ / 2 * euclideanNorm x) ^ k / k.factorial) := by
  obtain ⟨A, hA, ha⟩ := exists_norm_realize_monogenicBasisKernelPoly_le (n := n) hn
  obtain ⟨D1, hD1, hd⟩ := exists_norm_polyGaussCoeff_le hn p hρ w
  set CM := ‖cliffordMulCoord (n + 1)‖
  set r := 2 * n + 2 + 2 * p
  refine ⟨CM * A * D1 * ((r.factorial : ℝ) * Real.exp 1), by positivity, fun i k x => ?_⟩
  set s := euclideanNorm x
  have hs : 0 ≤ s := euclideanNorm_nonneg x
  have hpoly : ((k : ℝ) + 1) ^ r ≤ (r.factorial : ℝ) * Real.exp 1 ^ (k + 1) := by
    have h := Real.pow_div_factorial_le_exp (x := (k : ℝ) + 1) (by positivity) r
    rw [Real.exp_one_pow]
    push_cast
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  rw [polyGaussPoly, cliffordPolynomialRealize_polynomialRightMul]
  refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
  have hk : (0 : ℝ) < k.factorial := by positivity
  calc CM * ‖𝔈 (cliffordPolynomialRealize (n + 1) (monogenicBasisKernelPoly (n + 1) k w) x)‖ *
        ‖𝔈 (polyGaussCoeff p ρ w i k)‖
      ≤ CM * (A * ((k : ℝ) + 1) ^ (2 * n + 2) * s ^ k) *
          (D1 * ((k : ℝ) + 1) ^ (2 * p) * ((ρ / 2) ^ k / k.factorial)) := by
        gcongr
        · exact ha k w x
        · exact hd i k
    _ = CM * A * D1 * ((k : ℝ) + 1) ^ r * ((ρ / 2 * s) ^ k / k.factorial) := by
        simp only [r, pow_add, mul_pow]; ring
    _ ≤ CM * A * D1 * ((r.factorial : ℝ) * Real.exp 1 ^ (k + 1)) *
          ((ρ / 2 * s) ^ k / k.factorial) := by gcongr
    _ = CM * A * D1 * ((r.factorial : ℝ) * Real.exp 1) *
          ((Real.exp 1 * ρ / 2 * s) ^ k / k.factorial) := by
        rw [pow_succ]; field_simp; ring

/-! ## The finite-dimensional reproduction -/

theorem diracEigenGaussInner_eq_gaussianInner {m : ℕ}
    (g f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    diracEigenGaussInner g f = gaussianInner g f := by
  apply (euclideanCliffordCoordinateEquiv m).injective
  rw [coord_diracEigenGaussInner, gaussianInner, cliffordIntegral, LinearEquiv.apply_symm_apply]
  congr 1
  funext x
  rw [map_smul, gaussian, neg_div]

theorem integrable_coord_gaussian_conj_mul {m : ℕ} (A V : CliffordPolynomial m) :
    Integrable fun x => euclideanCliffordCoordinateEquiv m (gaussian x •
      (cliffordConj (cliffordPolynomialRealize m A x) * cliffordPolynomialRealize m V x)) :=
  (integrable_gaussianTerm 1 A 1 V).congr (ae_of_all _ fun x => by simp [gaussianTerm])

theorem monogenicBasisKernelPoly_monogenic (k : ℕ) (w : unitSphere (n + 1)) :
    monogenicBasisKernelPoly (n + 1) k w ∈ homogeneousCliffordSubmodule (n + 1) k ∧
      PolynomialMonogenic (monogenicBasisKernelPoly (n + 1) k w) :=
  (mem_homogeneousMonogenicSubmodule _).1 (monogenicBasisKernelPoly_mem k w)

/-- `Φ_k(V) = ∑_{s<p} γ_{s,k}⁻¹ ρᵏ H_{s,k}(ρω′) ⟨H_s(K_k(·, ω′)), V⟩`. -/
def polyGaussFunctional (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    (V : CliffordPolynomial (n + 1)) : EuclideanCliffordAlgebra (n + 1) :=
  ∑ s ∈ Finset.range p, ((cliffordHermiteGamma (n + 1) s k)⁻¹ * ρ ^ k) •
    (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w) *
      hermiteInner (cliffordHermite s (monogenicBasisKernelPoly (n + 1) k w)) V)

/-- **The pairing with the `k`-th term**: `(K_k, V) = Φ_k(V)` for every polynomial `V`. -/
theorem gaussianInner_polyGaussMode (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    (V : CliffordPolynomial (n + 1)) :
    gaussianInner (polyGaussMode p ρ w k) (cliffordPolynomialRealize (n + 1) V) =
      polyGaussFunctional p ρ w k V := by
  obtain ⟨hZh, hZm⟩ := monogenicBasisKernelPoly_monogenic (n := n) k w
  set Z := monogenicBasisKernelPoly (n + 1) k w
  have hpt : ∀ x, gaussian x • (cliffordConj (polyGaussMode p ρ w k x) *
      cliffordPolynomialRealize (n + 1) V x) = ∑ s ∈ Finset.range p,
        ((cliffordHermiteGamma (n + 1) s k)⁻¹ * ρ ^ k) •
          (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w) * (gaussian x •
            (cliffordConj (cliffordPolynomialRealize (n + 1) (cliffordHermite s Z) x) *
              cliffordPolynomialRealize (n + 1) V x))) := fun x => by
    rw [polyGaussMode, map_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← cliffordHermiteRadial_mul_realize hZh hZm s x]
    simp only [map_smul, cliffordConj_mul, cliffordConj_cliffordConj, smul_mul_assoc,
      mul_smul_comm, smul_smul, mul_assoc]
    congr 1
    ring
  rw [gaussianInner, funext hpt, cliffordIntegral_finsetSum]
  · refine Finset.sum_congr rfl fun s _ => ?_
    rw [cliffordIntegral_real_smul, cliffordIntegral_const_mul (integrable_coord_gaussian_conj_mul _ _)]
    rfl
  · intro s _
    have h := Integrable.smul ((cliffordHermiteGamma (n + 1) s k)⁻¹ * ρ ^ k)
      (integrable_coord_gaussian_conj_mul (cliffordHermite s Z) V)
    have h2 := ((cliffordMulCoord (n + 1)) (𝔈 (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)))).integrable_comp h
    refine h2.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.smul_apply, map_smul, ← cliffordMulCoord_apply, mul_smul_comm]

theorem polyGaussFunctional_add (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    (V W : CliffordPolynomial (n + 1)) :
    polyGaussFunctional p ρ w k (V + W) =
      polyGaussFunctional p ρ w k V + polyGaussFunctional p ρ w k W := by
  simp only [polyGaussFunctional, hermiteInner_add_right, mul_add, smul_add,
    Finset.sum_add_distrib]

theorem polyGaussFunctional_smul (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ) (c : ℝ)
    (V : CliffordPolynomial (n + 1)) :
    polyGaussFunctional p ρ w k (c • V) = c • polyGaussFunctional p ρ w k V := by
  simp only [polyGaussFunctional, hermiteInner_smul_right, mul_smul_comm, Finset.smul_sum,
    smul_comm c]

/-- `∫ \overline{K_k(η, ω′)} Q(η) dσ(η) = Q(ω′)` for `Q ∈ M_k`. -/
theorem sphereInner_monogenicBasisKernelPoly {k : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ homogeneousMonogenicSubmodule (n + 1) k) (w : unitSphere (n + 1)) :
    sphereInner (sphereRestrict (n + 1) (monogenicBasisKernelPoly (n + 1) k w))
        (sphereRestrict (n + 1) Q) = sphereRestrict (n + 1) Q w := by
  have h1 : sphericalMonogenicProjection (n + 1) k (sphereRestrictL2 (n + 1) Q) =
      (1 : ℝ) • sphereRestrictL2 (n + 1) Q := by
    rw [one_smul, sphericalMonogenicProjection]
    exact Submodule.starProjection_eq_self_iff.2 ⟨Q, hQ, rfl⟩
  have h2 : sphericalMonogenicPositionProjection (n + 1) k (sphereRestrictL2 (n + 1) Q) =
      (0 : ℝ) • sphereRestrictL2 (n + 1) (polynomialPosition Q) := by
    rw [zero_smul, sphericalMonogenicPositionProjection]
    exact (Submodule.starProjection_apply_eq_zero_iff _).2
      (sphericalMonogenicL2_isOrtho_sphericalMonogenicPositionL2 (n := n + 1) k k ⟨Q, hQ, rfl⟩)
  have h := smul_sphereRestrict_eq_sphereIntegral_of_projection h1 h2 w
  rw [one_pow, zero_pow two_ne_zero, add_zero, one_smul] at h
  rw [h, sphereInner]
  refine sphereIntegral_congr_ae ?_
  filter_upwards [sphereL2Clifford_sphereRestrictL2_ae_eq Q] with η hη
  rw [hη, sphereRestrict_monogenicBasisKernelPoly, cliffordConj_monogenicBasisKernel, one_smul,
    zero_smul, sub_zero, one_mul]

/-- **`Φ_k` reproduces `H_t(M_k)`**, `t < p`: by the orthogonality `⟨H_s(K), H_t(Q)⟩ = δ_{st} γ_{s,k}
∫ K̄ Q dσ` and the reproducing property of `K_k(·, ω′)` on the sphere. -/
theorem polyGaussFunctional_cliffordHermite (hn : 1 ≤ n) {p t : ℕ} (ht : t < p) (ρ : ℝ)
    (w : unitSphere (n + 1)) {k : ℕ} {Q : CliffordPolynomial (n + 1)}
    (hQ : Q ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    polyGaussFunctional p ρ w k (cliffordHermite t Q) =
      cliffordPolynomialRealize (n + 1) (cliffordHermite t Q) (ρ • 𝔢 w) := by
  obtain ⟨hZh, hZm⟩ := monogenicBasisKernelPoly_monogenic (n := n) k w
  obtain ⟨hQh, hQm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hQ
  rw [polyGaussFunctional, Finset.sum_eq_single t]
  · rw [hermiteInner_cliffordHermite_eq_smul_sphereInner (by omega) hZh hQh hQm,
      sphereInner_monogenicBasisKernelPoly hQ, ← cliffordHermiteRadial_mul_realize hQh hQm,
      cliffordPolynomialRealize_smul_of_mem_homogeneous hQh, sphereRestrict_apply]
    have hγ : 0 < cliffordHermiteGamma (n + 1) t k := cliffordHermiteGamma_pos (by omega) t k
    rw [mul_smul_comm, mul_smul_comm, smul_smul]
    change ((cliffordHermiteGamma (n + 1) t k)⁻¹ * ρ ^ k * cliffordHermiteGamma (n + 1) t k) • _ = _
    rw [mul_comm _ (cliffordHermiteGamma (n + 1) t k), ← mul_assoc,
      mul_inv_cancel₀ hγ.ne', one_mul]
  · intro s _ hst
    rw [hermiteInner_cliffordHermite_eq_zero hZh hZm hQh hQm (Or.inl hst), mul_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_range.2 ht) h

/-- `Xʲ` lies in the span of the radial Hermite polynomials `h_t`, `t ≤ j`: `h_j` is monic of
degree `j` with only the powers `X^{j−2i}`. -/
theorem X_pow_mem_span_hermiteRadial (N j : ℕ) :
    (Polynomial.X ^ j : Polynomial ℝ) ∈
      Submodule.span ℝ ((fun t => hermiteRadial N t) '' {t | t ≤ j}) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    set S := Submodule.span ℝ ((fun t => hermiteRadial N t) '' {t | t ≤ j})
    have hmono : ∀ d < j, Submodule.span ℝ ((fun t => hermiteRadial N t) '' {t | t ≤ d}) ≤ S :=
      fun d hd => Submodule.span_mono (Set.image_mono fun t (ht : t ≤ d) =>
        (show t ≤ j by omega))
    have hj : hermiteRadial N j ∈ S := Submodule.subset_span ⟨j, le_refl j, rfl⟩
    have e : hermiteRadial N j = ∑ i ∈ Finset.range (j / 2),
        Polynomial.C (hermiteCoeff N (j % 2) (j / 2) i) * Polynomial.X ^ (2 * i + j % 2) +
        Polynomial.X ^ j := by
      rw [hermiteRadial, Finset.sum_range_succ, hermiteCoeff_self, map_one, one_mul,
        show 2 * (j / 2) + j % 2 = j from Nat.div_add_mod j 2]
    have hrest : ∑ i ∈ Finset.range (j / 2),
        Polynomial.C (hermiteCoeff N (j % 2) (j / 2) i) * Polynomial.X ^ (2 * i + j % 2) ∈ S := by
      refine Submodule.sum_mem _ fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      have hd : 2 * i + j % 2 < j := by
        have := Nat.div_add_mod j 2; have := Nat.mod_lt j two_pos; omega
      rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (hmono _ hd (ih _ hd))
    have := Submodule.sub_mem _ hj hrest
    rwa [e, add_sub_cancel_left] at this

/-- **`Φ_k` reproduces `h(x) M_k` for `deg h < p`**. -/
theorem polyGaussFunctional_aeval (hn : 1 ≤ n) {p : ℕ} (ρ : ℝ) (w : unitSphere (n + 1)) {k : ℕ}
    {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ homogeneousMonogenicSubmodule (n + 1) k)
    {h : Polynomial ℝ}
    (hh : h ∈ Submodule.span ℝ ((fun t => hermiteRadial (n + 1 + 2 * k) t) '' {t | t < p})) :
    polyGaussFunctional p ρ w k (Polynomial.aeval (polynomialPositionLinearMap (n := n + 1)) h Q) =
      cliffordPolynomialRealize (n + 1)
        (Polynomial.aeval (polynomialPositionLinearMap (n := n + 1)) h Q) (ρ • 𝔢 w) := by
  obtain ⟨hQh, hQm⟩ := (mem_homogeneousMonogenicSubmodule _).1 hQ
  induction hh using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t, ht, rfl⟩ := hx
    rw [← cliffordHermite_eq_aeval_hermiteRadial hQh hQm]
    exact polyGaussFunctional_cliffordHermite hn ht ρ w hQ
  | zero =>
    have := polyGaussFunctional_smul p ρ w k 0 0
    simp only [zero_smul] at this
    simp [this]
  | add x y _ _ hx hy =>
    rw [map_add, LinearMap.add_apply, polyGaussFunctional_add, hx, hy, map_add, Pi.add_apply]
  | smul c x _ hx =>
    rw [map_smul, LinearMap.smul_apply, polyGaussFunctional_smul, hx, map_smul, Pi.smul_apply]

/-! ## The pairing with the `k`-th term only sees the degree-`k` projections -/

/-- `∫ K_k(ω, η) (a − bη) F(η) dσ(η)` only depends on `P(k) F` and `Q(k) F`. -/
theorem sphereIntegral_monogenicBasisKernel_congr {k : ℕ} {F₁ F₂ : CliffordSphereL2 (n + 1)}
    (h1 : sphericalMonogenicProjection (n + 1) k F₁ = sphericalMonogenicProjection (n + 1) k F₂)
    (h2 : sphericalMonogenicPositionProjection (n + 1) k F₁ =
      sphericalMonogenicPositionProjection (n + 1) k F₂) (a b : ℝ) (ω : unitSphere (n + 1)) :
    sphereIntegral (fun η => monogenicBasisKernel (n + 1) k ω η *
        ((a • (1 : EuclideanCliffordAlgebra (n + 1)) - b • ι₁ (𝔢 η)) * sphereL2Clifford F₁ η)) =
      sphereIntegral (fun η => monogenicBasisKernel (n + 1) k ω η *
        ((a • (1 : EuclideanCliffordAlgebra (n + 1)) - b • ι₁ (𝔢 η)) *
          sphereL2Clifford F₂ η)) := by
  have hG : sphericalMonogenicProjection (n + 1) k (a • F₁ - b • spherePositionL2 (n + 1) F₁) =
      sphericalMonogenicProjection (n + 1) k (a • F₂ - b • spherePositionL2 (n + 1) F₂) := by
    rw [map_sub, map_sub, map_smul, map_smul, map_smul, map_smul,
      sphericalMonogenicProjection_spherePositionL2,
      sphericalMonogenicProjection_spherePositionL2, h1, h2]
  rw [sphericalMonogenicProjection_eq_sphereRestrictL2,
    sphericalMonogenicProjection_eq_sphereRestrictL2] at hG
  have h3 := congrFun (sphereRestrict_eq_of_sphereRestrictL2_eq hG) ω
  rw [sphereRestrict_monogenicBasisKernelPolyL2, sphereRestrict_monogenicBasisKernelPolyL2] at h3
  have e : ∀ F : CliffordSphereL2 (n + 1),
      sphereIntegral (fun η => monogenicBasisKernel (n + 1) k ω η *
        ((a • (1 : EuclideanCliffordAlgebra (n + 1)) - b • ι₁ (𝔢 η)) * sphereL2Clifford F η)) =
      sphereIntegral fun η => monogenicBasisKernel (n + 1) k ω η *
        sphereL2Clifford (a • F - b • spherePositionL2 (n + 1) F) η := fun F =>
    sphereIntegral_congr_ae (by
      filter_upwards [sphereL2Clifford_sub_spherePositionL2_ae_eq a b F] with η h
      rw [h])
  rw [e, e, h3]

/-- `\overline{H_{s,k}(Rη)} = a − b η` with `a, b` real and independent of `η`. -/
theorem exists_cliffordConj_cliffordHermiteRadial (k s : ℕ) (R : ℝ) : ∃ a b : ℝ,
    ∀ η : unitSphere (n + 1), cliffordConj (cliffordHermiteRadial (n + 1) k s (R • 𝔢 η)) =
      a • (1 : EuclideanCliffordAlgebra (n + 1)) - b • ι₁ (𝔢 η) := by
  set h := hermiteRadialProfile (n + 1 + 2 * k) s (R ^ 2)
  rcases Nat.mod_two_eq_zero_or_one s with hs | hs
  · refine ⟨h, 0, fun η => ?_⟩
    rw [cliffordConj_cliffordHermiteRadial, cliffordHermiteRadial_eq_profile_smul,
      euclideanNormSq_neg, euclideanNormSq_smul_euclideanSpaceEquiv, hs, pow_zero, zero_smul,
      sub_zero]
  · refine ⟨0, R * h, fun η => ?_⟩
    rw [cliffordConj_cliffordHermiteRadial, cliffordHermiteRadial_eq_profile_smul,
      euclideanNormSq_neg, euclideanNormSq_smul_euclideanSpaceEquiv, hs, pow_one, zero_smul,
      zero_sub, map_neg, map_smul, smul_neg, smul_smul, mul_comm]

/-- `\overline{K_k(Rη, ω′)} = Rᵏ K_k(ω′, η)`. -/
theorem cliffordConj_realize_monogenicBasisKernelPoly (k : ℕ) (w η : unitSphere (n + 1)) (R : ℝ) :
    cliffordConj (cliffordPolynomialRealize (n + 1) (monogenicBasisKernelPoly (n + 1) k w)
      (R • 𝔢 η)) = R ^ k • monogenicBasisKernel (n + 1) k w η := by
  rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
    (monogenicBasisKernelPoly_monogenic (n := n) k w).1, map_smul, ← sphereRestrict_apply,
    sphereRestrict_monogenicBasisKernelPoly, cliffordConj_monogenicBasisKernel]

/-- **The sphere integrals of the pairing with the `k`-th term** only depend on the projections
`P(k)`, `Q(k)` of the traces. -/
theorem sphereIntegral_polyGaussMode_congr (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    {G₁ G₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hc₁ : Continuous fun x => 𝔈 (G₁ x)) (hc₂ : Continuous fun x => 𝔈 (G₂ x)) (R : ℝ)
    (h1 : sphericalMonogenicProjection (n + 1) k (hardySlice G₁ R) =
      sphericalMonogenicProjection (n + 1) k (hardySlice G₂ R))
    (h2 : sphericalMonogenicPositionProjection (n + 1) k (hardySlice G₁ R) =
      sphericalMonogenicPositionProjection (n + 1) k (hardySlice G₂ R)) :
    sphereIntegral (fun η => cliffordConj (polyGaussMode p ρ w k (R • 𝔢 η)) * G₁ (R • 𝔢 η)) =
      sphereIntegral (fun η => cliffordConj (polyGaussMode p ρ w k (R • 𝔢 η)) *
        G₂ (R • 𝔢 η)) := by
  choose a b hab using fun s => exists_cliffordConj_cliffordHermiteRadial (n := n) k s R
  set A : ℕ → EuclideanCliffordAlgebra (n + 1) := fun s =>
    ((cliffordHermiteGamma (n + 1) s k)⁻¹ * ρ ^ k * R ^ k) •
      cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)
  have hconj : ∀ η : unitSphere (n + 1), cliffordConj (polyGaussMode p ρ w k (R • 𝔢 η)) =
      ∑ s ∈ Finset.range p, A s * (monogenicBasisKernel (n + 1) k w η *
        (a s • (1 : EuclideanCliffordAlgebra (n + 1)) - b s • ι₁ (𝔢 η))) := fun η => by
    rw [polyGaussMode, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [A, map_smul, cliffordConj_mul, cliffordConj_cliffordConj, hab s η,
      cliffordConj_realize_monogenicBasisKernelPoly, smul_mul_assoc, mul_smul_comm, smul_smul,
      mul_assoc]
  have hX : ∀ s, Continuous fun η : unitSphere (n + 1) =>
      𝔈 (a s • (1 : EuclideanCliffordAlgebra (n + 1)) - b s • ι₁ (𝔢 η)) := fun s => by
    have hL : Continuous fun η : unitSphere (n + 1) => 𝔈 (ι₁ (𝔢 η)) :=
      (LinearMap.toContinuousLinearMap ((𝔈).toLinearMap ∘ₗ ι₁ ∘ₗ
        (𝔢).toLinearMap)).continuous.comp continuous_subtype_val
    simp only [map_sub, map_smul]
    fun_prop
  have key : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (Continuous fun x => 𝔈 (G x)) →
      sphereIntegral (fun η => cliffordConj (polyGaussMode p ρ w k (R • 𝔢 η)) * G (R • 𝔢 η)) =
        ∑ s ∈ Finset.range p, A s * sphereIntegral (fun η => monogenicBasisKernel (n + 1) k w η *
          ((a s • (1 : EuclideanCliffordAlgebra (n + 1)) - b s • ι₁ (𝔢 η)) *
            sphereL2Clifford (hardySlice G R) η)) := fun G hG => by
    have hint : ∀ s, Integrable (sphereCoordinates fun η => monogenicBasisKernel (n + 1) k w η *
        ((a s • (1 : EuclideanCliffordAlgebra (n + 1)) - b s • ι₁ (𝔢 η)) *
          sphereL2Clifford (hardySlice G R) η)) (sphereMeasure (n + 1)) := fun s =>
      integrable_sphereCoordinates_mul_of_continuous (continuous_monogenicBasisKernel k w)
        (integrable_sphereCoordinates_mul_of_continuous (hX s)
          (integrable_sphereCoordinates_sphereL2Clifford _))
    rw [← Finset.sum_congr rfl fun s _ => sphereIntegral_mul_left (A s) (hint s),
      ← sphereIntegral_finset_sum (F := fun s η => A s * (monogenicBasisKernel (n + 1) k w η *
          ((a s • (1 : EuclideanCliffordAlgebra (n + 1)) - b s • ι₁ (𝔢 η)) *
            sphereL2Clifford (hardySlice G R) η))) _ fun s _ =>
        integrable_sphereCoordinates_mul_of_continuous continuous_const (hint s)]
    refine sphereIntegral_congr_ae ?_
    filter_upwards [sphereL2Clifford_hardySlice_ae_eq hG R] with η hη
    rw [hconj η, Finset.sum_mul, hη]
    exact Finset.sum_congr rfl fun s _ => by simp only [mul_assoc]
  rw [key G₁ hc₁, key G₂ hc₂]
  exact Finset.sum_congr rfl fun s _ => by
    rw [sphereIntegral_monogenicBasisKernel_congr h1 h2]

/-- **The pairing with the `k`-th term only sees the degree-`k` projections** of the traces, in
polar coordinates. -/
theorem integral_polyGaussMode_congr (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    {G₁ G₂ : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hc₁ : Continuous fun x => 𝔈 (G₁ x)) (hc₂ : Continuous fun x => 𝔈 (G₂ x))
    (hi₁ : Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (polyGaussMode p ρ w k x) * G₁ x))
    (hi₂ : Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (polyGaussMode p ρ w k x) * G₂ x))
    (hproj : ∀ R : ℝ, 0 < R →
      sphericalMonogenicProjection (n + 1) k (hardySlice G₁ R) =
          sphericalMonogenicProjection (n + 1) k (hardySlice G₂ R) ∧
        sphericalMonogenicPositionProjection (n + 1) k (hardySlice G₁ R) =
          sphericalMonogenicPositionProjection (n + 1) k (hardySlice G₂ R)) :
    ∫ x, Real.exp (-(euclideanNormSq x / 2)) • 𝔈 (cliffordConj (polyGaussMode p ρ w k x) * G₁ x) =
      ∫ x, Real.exp (-(euclideanNormSq x / 2)) •
        𝔈 (cliffordConj (polyGaussMode p ρ w k x) * G₂ x) := by
  rw [integral_eq_integral_Ioi_integral_unitSphere (by omega) hi₁,
    integral_eq_integral_Ioi_integral_unitSphere (by omega) hi₂]
  refine setIntegral_congr_fun measurableSet_Ioi fun R hR => ?_
  have key : ∀ G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∫ η, Real.exp (-(euclideanNormSq (R • 𝔢 η) / 2)) •
          𝔈 (cliffordConj (polyGaussMode p ρ w k (R • 𝔢 η)) * G (R • 𝔢 η))
            ∂sphereMeasure (n + 1)) =
        Real.exp (-(R ^ 2 / 2)) • 𝔈 (sphereIntegral fun η =>
          cliffordConj (polyGaussMode p ρ w k (R • 𝔢 η)) * G (R • 𝔢 η)) := fun G => by
    rw [euclideanCliffordCoordinateEquiv_sphereIntegral, ← integral_smul]
    congr 1
    funext η
    rw [sphereCoordinates_apply, euclideanNormSq_smul_euclideanSpaceEquiv]
  rw [key G₁, key G₂, sphereIntegral_polyGaussMode_congr p ρ w k hc₁ hc₂ R (hproj R hR).1
    (hproj R hR).2]

/-- The `k`-th term as a polynomial. -/
def polyGaussModePoly (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ) :
    CliffordPolynomial (n + 1) :=
  ∑ s ∈ Finset.range p, ((cliffordHermiteGamma (n + 1) s k)⁻¹ * ρ ^ k) •
    polynomialRightMul (cliffordConj (cliffordHermiteRadial (n + 1) k s (ρ • 𝔢 w)))
      (cliffordHermite s (monogenicBasisKernelPoly (n + 1) k w))

theorem realize_polyGaussModePoly (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ)
    (x : EuclideanPoint (n + 1)) :
    cliffordPolynomialRealize (n + 1) (polyGaussModePoly p ρ w k) x = polyGaussMode p ρ w k x := by
  obtain ⟨hZh, hZm⟩ := monogenicBasisKernelPoly_monogenic (n := n) k w
  rw [polyGaussModePoly, polyGaussMode, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Pi.smul_apply, cliffordPolynomialRealize_polynomialRightMul,
    ← cliffordHermiteRadial_mul_realize hZh hZm]
  simp only [mul_smul_comm, smul_mul_assoc, smul_smul]

/-- The degree-`k` piece as a polynomial. -/
def polyGaussPiecePoly (p k : ℕ) (P : ℕ → CliffordPolynomial (n + 1)) :
    CliffordPolynomial (n + 1) :=
  ∑ j ∈ Finset.range p, Polynomial.aeval (polynomialPositionLinearMap (n := n + 1))
    (Polynomial.X ^ j : Polynomial ℝ) ((Real.Gamma (besselOrder n k + 1))⁻¹ • P j)

theorem realize_polyGaussPiecePoly (p k : ℕ) (P : ℕ → CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    cliffordPolynomialRealize (n + 1) (polyGaussPiecePoly p k P) x =
      polyGaussPiece p k P x := by
  rw [polyGaussPiecePoly, polyGaussPiece, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [cliffordPolynomialRealize_aeval_polynomialPosition, posPow, diracEigenMode_zero_apply,
    map_smul, Pi.smul_apply, Polynomial.aeval_X_pow]

theorem polyGaussFunctional_sum (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (k : ℕ) {ι : Type*}
    (t : Finset ι) (V : ι → CliffordPolynomial (n + 1)) :
    polyGaussFunctional p ρ w k (∑ i ∈ t, V i) = ∑ i ∈ t, polyGaussFunctional p ρ w k (V i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have := polyGaussFunctional_smul p ρ w k 0 0
    simp only [zero_smul] at this
    simp [this]
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, polyGaussFunctional_add, ih]

/-- **The `k`-th term reproduces the degree-`k` piece**: `(K_k, F_k) = F_k(ρω′)`. -/
theorem gaussianInner_polyGaussMode_piece (hn : 1 ≤ n) (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1))
    {k : ℕ} {P : ℕ → CliffordPolynomial (n + 1)}
    (hP : ∀ j, P j ∈ homogeneousMonogenicSubmodule (n + 1) k) :
    gaussianInner (polyGaussMode p ρ w k) (polyGaussPiece p k P) =
      polyGaussPiece p k P (ρ • 𝔢 w) := by
  rw [← funext (realize_polyGaussPiecePoly p k P), gaussianInner_polyGaussMode,
    polyGaussPiecePoly, polyGaussFunctional_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine polyGaussFunctional_aeval hn ρ w (Submodule.smul_mem _ _ (hP j)) ?_
  have hj' := Finset.mem_range.1 hj
  exact Submodule.span_mono (Set.image_mono (s := {t | t ≤ j}) (t := {t | t < p}) fun t ht => by
    simp only [Set.mem_ofPred_eq] at ht ⊢; omega) (X_pow_mem_span_hermiteRadial _ j)

/-! ## The kernel series -/

/-- `|xⁱ| ≤ E |x|ⁱ` in the coordinates of `ℝ_m`. -/
theorem exists_norm_coord_ι_pow_le : ∃ E : ℝ, 0 ≤ E ∧ ∀ (i : ℕ) (x : EuclideanPoint (n + 1)),
    ‖𝔈 (ι₁ x ^ i)‖ ≤ E * euclideanNorm x ^ i := by
  obtain ⟨C, hC, hc⟩ := exists_norm_coord_ι_mul_le (n := n)
  set E1 := ‖𝔈 (1 : EuclideanCliffordAlgebra (n + 1))‖
  refine ⟨E1 + C * E1, by positivity, fun i x => ?_⟩
  obtain ⟨u, hu⟩ := exists_polar_unitSphere x
  set s := euclideanNorm x
  have hs : 0 ≤ s := euclideanNorm_nonneg x
  have e1 : ι₁ x ^ i = s ^ i • ι₁ (𝔢 u) ^ i := by
    conv_lhs => rw [hu]
    rw [map_smul, smul_pow]
  have hn1 : euclideanNormSq (𝔢 u) = 1 := by
    have := euclideanNormSq_smul_euclideanSpaceEquiv 1 u
    rwa [one_smul, one_pow] at this
  have e2 : ι₁ (𝔢 u) ^ i = (-1 : ℝ) ^ (i / 2) • ι₁ (𝔢 u) ^ (i % 2) := by
    conv_lhs => rw [← Nat.div_add_mod i 2]
    rw [ι_pow_two_mul_add, hn1]
  have hb : ‖𝔈 (ι₁ (𝔢 u) ^ (i % 2))‖ ≤ E1 + C * E1 := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · rw [h, pow_zero]; have : 0 ≤ C * E1 := by positivity
      linarith
    · rw [h, pow_one]
      have := hc u 1
      rw [mul_one] at this
      have : 0 ≤ E1 := norm_nonneg _
      linarith
  rw [e1, e2, smul_smul, map_smul, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow,
    abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg hs]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right hb (pow_nonneg hs i)

/-- **The bound of the terms of the kernel**: `|K_k(x)| ≤ D e^{|x|} (c|x|)ᵏ/k!`, `c = eρ/2`. -/
theorem exists_norm_polyGaussMode_le (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ k x,
      ‖𝔈 (polyGaussMode p ρ w k x)‖ ≤ D * Real.exp (euclideanNorm x) *
        ((Real.exp 1 * ρ / 2 * euclideanNorm x) ^ k / k.factorial) := by
  obtain ⟨D0, hD0, hd⟩ := exists_norm_polyGaussPoly_le hn p hρ w
  obtain ⟨E, hE, he⟩ := exists_norm_coord_ι_pow_le (n := n)
  set CM := ‖cliffordMulCoord (n + 1)‖
  refine ⟨p * (CM * E * (p.factorial : ℝ) * D0), by positivity, fun k x => ?_⟩
  set s := euclideanNorm x
  have hs : 0 ≤ s := euclideanNorm_nonneg x
  set T := (Real.exp 1 * ρ / 2 * s) ^ k / k.factorial
  have hT : 0 ≤ T := by positivity
  rw [polyGaussMode_eq_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Finset.range p, ‖𝔈 (ι₁ x ^ i *
      cliffordPolynomialRealize (n + 1) (polyGaussPoly p ρ w i k) x)‖ ≤
        CM * E * (p.factorial : ℝ) * D0 * Real.exp s * T := fun i hi => by
    have hip : i ≤ p := (Finset.mem_range.1 hi).le
    have hsi : s ^ i ≤ (p.factorial : ℝ) * Real.exp s := by
      have h := Real.pow_div_factorial_le_exp (x := s) hs i
      rw [div_le_iff₀ (by positivity)] at h
      have hf : (i.factorial : ℝ) ≤ p.factorial := by exact_mod_cast Nat.factorial_le hip
      nlinarith [Real.exp_pos s]
    refine (norm_euclideanCliffordCoordinateEquiv_mul_le _ _).trans ?_
    calc CM * ‖𝔈 (ι₁ x ^ i)‖ * ‖𝔈 (cliffordPolynomialRealize (n + 1) (polyGaussPoly p ρ w i k) x)‖
        ≤ CM * (E * ((p.factorial : ℝ) * Real.exp s)) * (D0 * T) := by
          gcongr
          · exact (he i x).trans (mul_le_mul_of_nonneg_left hsi hE)
          · exact hd i k x
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem diracEigenMode_zero_gamma_smul (k : ℕ) (Q : CliffordPolynomial (n + 1))
    (x : EuclideanPoint (n + 1)) :
    diracEigenMode 0 k (Real.Gamma (besselOrder n k + 1) • Q) x =
      cliffordPolynomialRealize (n + 1) Q x := by
  rw [diracEigenMode_zero_apply, map_smul, Pi.smul_apply, smul_smul,
    inv_mul_cancel₀ (Real.Gamma_pos_of_pos (by linarith [neg_one_lt_besselOrder n k])).ne',
    one_smul]

/-- The monogenic parts `G_i(x) = ∑_k K_k(x, ω′) b_{i,k}` of the kernel. -/
def polyGaussMonogenic (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) (i : ℕ) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  diracEigenModeSum 0 fun k => Real.Gamma (besselOrder n k + 1) • polyGaussPoly p ρ w i k

theorem hasSum_polyGaussMonogenic (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) (i : ℕ) (x : EuclideanPoint (n + 1)) :
    HasSum (fun k => 𝔈 (cliffordPolynomialRealize (n + 1) (polyGaussPoly p ρ w i k) x))
      (𝔈 (polyGaussMonogenic p ρ w i x)) := by
  obtain ⟨D, -, hd⟩ := exists_norm_polyGaussPoly_le hn p hρ w
  rw [polyGaussMonogenic, diracEigenModeSum, LinearEquiv.apply_symm_apply]
  simp only [diracEigenMode_zero_gamma_smul]
  exact (Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left D)
    fun k => hd i k x).hasSum

/-- **The monogenic parts are monogenic in `ℝ^m`**: `G_i(T ·)` is a normally convergent series of
homogeneous monogenic polynomials in the unit ball (`diracEigen_of_normalOnUnitBall`). -/
theorem polyGaussMonogenic_monogenic (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) (i : ℕ) :
    CliffordSmoothOn (polyGaussMonogenic p ρ w i) univ ∧
      ∀ x, smoothDirac (polyGaussMonogenic p ρ w i) x = 0 := by
  obtain ⟨D, hD, hd⟩ := exists_norm_polyGaussPoly_le hn p hρ w
  set c := Real.exp 1 * ρ / 2
  have hc : 0 ≤ c := by positivity
  set P : ℕ → CliffordPolynomial (n + 1) := fun k =>
    Real.Gamma (besselOrder n k + 1) • polyGaussPoly p ρ w i k
  have hP : ∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k := fun k =>
    Submodule.smul_mem _ _ (polyGaussPoly_mem p ρ w i k)
  have hPh : ∀ k, P k ∈ homogeneousCliffordSubmodule (n + 1) k := fun k =>
    ((mem_homogeneousMonogenicSubmodule _).1 (hP k)).1
  set G := polyGaussMonogenic p ρ w i
  have key : ∀ T : ℝ, 0 < T →
      (∀ y, G (T • y) = diracEigenModeSum 0 (fun k => T ^ k • P k) y) ∧
        NormalOnUnitBall (fun k => diracEigenMode 0 k (T ^ k • P k)) := by
    intro T hT
    have hm : ∀ k y, diracEigenMode 0 k (T ^ k • P k) y = diracEigenMode 0 k (P k) (T • y) :=
      fun k y => by rw [diracEigenMode_smul, diracEigenMode_apply_smul 0 T (hPh k), mul_zero]
    refine ⟨fun y => ?_, fun r hr => ?_⟩
    · simp only [G, polyGaussMonogenic, diracEigenModeSum, hm]
      rfl
    · refine ⟨fun k => D * ((c * T) ^ k / k.factorial),
        (Real.summable_pow_div_factorial _).mul_left D, fun k y hy => ?_⟩
      show ‖𝔈 (diracEigenMode 0 k (T ^ k • P k) y)‖ ≤ D * ((c * T) ^ k / k.factorial)
      rw [hm, diracEigenMode_zero_gamma_smul]
      refine (hd i k _).trans ?_
      have hTy : euclideanNorm (T • y) ≤ T := by
        rw [euclideanNorm_smul, abs_of_pos hT]
        have := euclideanNorm_nonneg y
        nlinarith
      have h0 := euclideanNorm_nonneg (T • y)
      gcongr
  have hloc : ∀ x, ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => 𝔈 (G z)) x ∧
      smoothDirac G x = 0 := by
    intro x
    set T := euclideanNorm x + 1
    have hT0 : 0 < T := by linarith [euclideanNorm_nonneg x]
    obtain ⟨hK, hN⟩ := key T hT0
    obtain ⟨hcd', hDT⟩ := diracEigen_diracEigenModeSum (μ := 0)
      (fun k => Submodule.smul_mem _ _ (hP k)) hN
    set KT := diracEigenModeSum 0 (fun k => T ^ k • P k)
    have hfun : G = fun z => KT (T⁻¹ • z) := funext fun z => by
      rw [← hK, smul_inv_smul₀ hT0.ne']
    have hy : euclideanNormSq (T⁻¹ • x) < 1 := by
      refine euclideanNormSq_lt_one_of_le (r := euclideanNorm x / T)
        ((div_lt_one hT0).2 (by linarith)) ?_
      rw [euclideanNorm_smul, abs_of_pos (inv_pos.2 hT0), inv_mul_eq_div]
    have hB : IsOpen {y : EuclideanPoint (n + 1) | euclideanNormSq y < 1} :=
      isOpen_lt (contDiff_euclideanNormSq (k := 0)).continuous continuous_const
    have h1 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun y => 𝔈 (KT y)) (T⁻¹ • x) :=
      hcd'.contDiffAt (hB.mem_nhds hy)
    have h2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun z : EuclideanPoint (n + 1) => T⁻¹ • z) x :=
      contDiffAt_id.const_smul T⁻¹
    have hDT' : smoothDirac KT (T⁻¹ • x) = (0 : ℝ) • KT (T⁻¹ • x) := hDT hy
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact h1.comp x h2
    · rw [hfun, smoothDirac_comp_smul, hDT', zero_smul, smul_zero]
  refine ⟨?_, fun x => (hloc x).2⟩
  have : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun z => 𝔈 (G z) :=
    contDiff_iff_contDiffAt.2 fun x => (hloc x).1
  exact this.contDiffOn.congr fun x _ => cliffordCoordinates_apply G x

/-- **The kernel** `K_p(ρω′, x) = ∑_{i<p} xⁱ G_i(x)` of `ML_p2(ℝ^m, e^{−r²/2})`. -/
def polyGaussKernel (p : ℕ) (ρ : ℝ) (w : unitSphere (n + 1)) :
    EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1) :=
  fun x => ∑ i ∈ Finset.range p, posPow i (polyGaussMonogenic p ρ w i) x

/-- **The series of the kernel** converges at every point to `K_p`. -/
theorem hasSum_polyGaussKernel (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) (x : EuclideanPoint (n + 1)) :
    HasSum (fun k => 𝔈 (polyGaussMode p ρ w k x)) (𝔈 (polyGaussKernel p ρ w x)) := by
  simp only [polyGaussMode_eq_sum, polyGaussKernel, map_sum]
  refine hasSum_sum fun i _ => ?_
  have := (hasSum_polyGaussMonogenic hn p hρ w i x).mapL
    (cliffordMulCoord (n + 1) (𝔈 (ι₁ x ^ i)))
  simp only [cliffordMulCoord_apply] at this
  exact this

/-- **The kernel is polymonogenic of order `p`** in `ℝ^m`. -/
theorem polyGaussKernel_polymonogenic (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) :
    CliffordSmoothOn (polyGaussKernel p ρ w) univ ∧
      ∀ y, smoothDirac^[p] (polyGaussKernel p ρ w) y = 0 := by
  have hsm := polyGaussMonogenic_monogenic hn p hρ w
  have hK : CliffordSmoothOn (polyGaussKernel p ρ w) univ := by
    have e : cliffordCoordinates (polyGaussKernel p ρ w) = fun x =>
        ∑ i ∈ Finset.range p, cliffordCoordinates (posPow i (polyGaussMonogenic p ρ w i)) x :=
      funext fun x => by simp only [cliffordCoordinates_apply, polyGaussKernel, map_sum]
    unfold CliffordSmoothOn
    rw [e]
    exact ContDiffOn.sum fun i _ => (hsm i).1.posPow i
  refine ⟨hK, fun y => ?_⟩
  exact (smoothDirac_iterate_eqOn_zero_iff (by omega) isOpen_univ (starConvex_univ 0) p hK).2
    ⟨polyGaussMonogenic p ρ w, fun j _ => ⟨(hsm j).1, fun y _ => (hsm j).2 y⟩,
      fun y _ => rfl⟩ y trivial

/-- **The growth of the kernel**: `|K_p(ρω′, x)| ≤ D (1 + |x|) e^{(c+1)|x|}`. -/
theorem exists_norm_polyGaussKernel_le (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ∃ D : ℝ, 0 ≤ D ∧ ∀ x,
      ‖𝔈 (polyGaussKernel p ρ w x)‖ ≤
        D * (1 + euclideanNorm x) * Real.exp ((Real.exp 1 * ρ / 2 + 1) * euclideanNorm x) := by
  obtain ⟨D, hD, hb⟩ := exists_norm_polyGaussMode_le hn p hρ w
  refine ⟨D, hD, fun x => ?_⟩
  set s := euclideanNorm x
  have hs : 0 ≤ s := euclideanNorm_nonneg x
  have hsum : HasSum (fun k => D * Real.exp s * ((Real.exp 1 * ρ / 2 * s) ^ k / k.factorial))
      (D * Real.exp s * Real.exp (Real.exp 1 * ρ / 2 * s)) := by
    have h : HasSum (fun k : ℕ => (Real.exp 1 * ρ / 2 * s) ^ k / k.factorial)
        (Real.exp (Real.exp 1 * ρ / 2 * s)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact (Real.summable_pow_div_factorial _).hasSum
    exact h.mul_left _
  refine ((hasSum_polyGaussKernel hn p hρ w x).norm_le_of_bounded hsum fun k => hb k x).trans ?_
  rw [mul_assoc, ← Real.exp_add, add_mul, one_mul, add_comm s]
  have := Real.exp_pos ((Real.exp 1 * ρ / 2) * s + s)
  have := mul_nonneg hD this.le
  nlinarith

/-! ## The reproducing property -/

/-- `e^{−|x|²/2} D (1 + |x|) e^{a|x|} |f(x)|` is integrable for a continuous `f` with
`∫ e^{−|x|²/2} |f|² < ∞`, by `2uv ≤ u² + v²`. -/
theorem integrable_exp_mul_norm_coord_of_integrable
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hfc : Continuous fun x => 𝔈 (f x))
    (hfi : Integrable fun y => Real.exp (-(euclideanNormSq y / 2)) *
      ‖CliffordSelf.ofCl (f y)‖ ^ 2) (D a : ℝ) :
    Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) *
      (D * (1 + euclideanNorm x) * Real.exp (a * euclideanNorm x) * ‖𝔈 (f x)‖) := by
  set c0 := ‖(cliffordSelfCoordEquiv (n + 1)).symm.toContinuousLinearMap‖
  have hcont : Continuous fun x => Real.exp (-(euclideanNormSq x / 2)) *
      (D * (1 + euclideanNorm x) * Real.exp (a * euclideanNorm x) * ‖𝔈 (f x)‖) := by
    have h1 : Continuous fun x : EuclideanPoint (n + 1) => euclideanNormSq x :=
      (contDiff_euclideanNormSq (k := 0)).continuous
    have h2 : Continuous fun x : EuclideanPoint (n + 1) => euclideanNorm x := h1.sqrt
    fun_prop
  refine (((integrable_exp_neg_sq_mul_one_add_sq_mul_exp (n := n) (2 * a)).const_mul
    (D ^ 2)).add (hfi.const_mul (c0 ^ 2))).div_const 2 |>.mono' hcont.aestronglyMeasurable
    (.of_forall fun x => ?_)
  have hN : ‖𝔈 (f x)‖ ≤ c0 * ‖CliffordSelf.ofCl (f x)‖ := by
    have h1 : 𝔈 (f x) = (cliffordSelfCoordEquiv (n + 1)).symm (CliffordSelf.ofCl (f x)) := by
      rw [ofCl_eq_cliffordSelfCoordEquiv, ContinuousLinearEquiv.symm_apply_apply]
    rw [h1]
    exact (cliffordSelfCoordEquiv (n + 1)).symm.toContinuousLinearMap.le_opNorm _
  set s := euclideanNorm x
  set e := Real.exp (-(euclideanNormSq x / 2))
  have he : 0 ≤ e := (Real.exp_pos _).le
  set B := D * (1 + s) * Real.exp (a * s)
  have hB2 : B ^ 2 = D ^ 2 * ((1 + s) ^ 2 * Real.exp (2 * a * s)) := by
    simp only [B]
    rw [show 2 * a * s = a * s + a * s by ring, Real.exp_add]
    ring
  rw [Real.norm_eq_abs]
  have hNn := norm_nonneg (𝔈 (f x))
  have hc0 : 0 ≤ c0 := by positivity
  have hN2 : ‖𝔈 (f x)‖ ^ 2 ≤ c0 ^ 2 * ‖CliffordSelf.ofCl (f x)‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hNn hN 2
  calc |e * (B * ‖𝔈 (f x)‖)| ≤ e * ((B ^ 2 + ‖𝔈 (f x)‖ ^ 2) / 2) := by
        rw [abs_mul, abs_of_nonneg he]
        refine mul_le_mul_of_nonneg_left ?_ he
        rw [abs_mul, abs_of_nonneg hNn]
        nlinarith [sq_nonneg (|B| - ‖𝔈 (f x)‖), sq_abs B]
    _ ≤ (D ^ 2 * (e * ((1 + s) ^ 2 * Real.exp (2 * a * s))) +
          c0 ^ 2 * (e * ‖CliffordSelf.ofCl (f x)‖ ^ 2)) / 2 := by
        rw [hB2]
        nlinarith [mul_le_mul_of_nonneg_left hN2 he]

/-- **The reproducing property** [BSVA, Theorem 3.2]: for `f` of class `C^p` in `ℝ^m`,
`m = n + 1 ≥ 2`, with `∂ₓ^p f = 0` and `∫ e^{−|x|²/2} |f|² < ∞`,
`f(ρω′) = ∫ e^{−|x|²/2} \overline{K_p(ρω′, x)} f(x) dV(x)`.  By the expansion
`f = ∑_k F_k` (`exists_polymonogenic_expansion`), `(K_k, f) = (K_k, F_k)` in polar coordinates
(`integral_polyGaussMode_congr`), `(K_k, F_k) = F_k(ρω′)` (`gaussianInner_polyGaussMode_piece`),
and dominated convergence over `k` with the bound `e^{−|x|²/2} D e^{|x|} (c|x|)ᵏ/k! |f(x)|`. -/
theorem eq_diracEigenGaussInner_polyGaussKernel (hn : 1 ≤ n) {p : ℕ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : ContDiff ℝ p fun y => 𝔈 (f y)) (hD : ∀ y, smoothDirac^[p] f y = 0)
    (hint : Integrable fun y => Real.exp (-(euclideanNormSq y / 2)) *
      ‖CliffordSelf.ofCl (f y)‖ ^ 2) {ρ : ℝ} (hρ : 0 ≤ ρ) (w : unitSphere (n + 1)) :
    f (ρ • 𝔢 w) = diracEigenGaussInner (polyGaussKernel p ρ w) f := by
  obtain ⟨P, hP, hproj, hsum⟩ := exists_polymonogenic_expansion hn hf hD
  have hfc : Continuous fun x => 𝔈 (f x) := hf.continuous
  obtain ⟨D, hD0, hb⟩ := exists_norm_polyGaussMode_le hn p hρ w
  set c := Real.exp 1 * ρ / 2
  have hc : 0 ≤ c := by positivity
  set cc := ‖cliffordMulCoord (n + 1)‖ * ‖cliffordConjCoord (n + 1)‖
  have hE : Continuous fun x : EuclideanPoint (n + 1) => Real.exp (-(euclideanNormSq x / 2)) :=
    ((contDiff_euclideanNormSq (k := 0)).continuous.div_const 2).neg.rexp
  have hmc : ∀ k, Continuous fun x => 𝔈 (polyGaussMode p ρ w k x) := fun k =>
    (continuous_coord_realize (polyGaussModePoly p ρ w k)).congr fun x => by
      rw [realize_polyGaussModePoly]
  have hprod : ∀ k {G : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)},
      (Continuous fun x => 𝔈 (G x)) → Continuous fun x => Real.exp (-(euclideanNormSq x / 2)) •
        𝔈 (cliffordConj (polyGaussMode p ρ w k x) * G x) := fun k G hG => by
    have h4 : Continuous fun x => 𝔈 (cliffordConj (polyGaussMode p ρ w k x) * G x) :=
      continuousOn_univ.1 (continuousOn_coord_mul (n := n) (s := univ)
        (continuousOn_coord_conj (n := n) (hmc k).continuousOn) hG.continuousOn)
    exact hE.smul h4
  have hbound : ∀ k x, ‖Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (polyGaussMode p ρ w k x) * f x)‖ ≤
        Real.exp (-(euclideanNormSq x / 2)) * (cc * D * Real.exp (euclideanNorm x) *
          ((c * euclideanNorm x) ^ k / k.factorial) * ‖𝔈 (f x)‖) := fun k x => by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ((norm_coord_cliffordConj_mul_le _ _).trans ?_)
      (Real.exp_pos _).le
    have := norm_nonneg (𝔈 (f x))
    calc cc * ‖𝔈 (polyGaussMode p ρ w k x)‖ * ‖𝔈 (f x)‖
        ≤ cc * (D * Real.exp (euclideanNorm x) * ((c * euclideanNorm x) ^ k / k.factorial)) *
          ‖𝔈 (f x)‖ := by gcongr; exact hb k x
      _ = _ := by ring
  have hdom : Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) *
      (cc * D * Real.exp (euclideanNorm x) * Real.exp (c * euclideanNorm x) * ‖𝔈 (f x)‖) := by
    have hcs : Continuous fun x : EuclideanPoint (n + 1) => euclideanNorm x :=
      (contDiff_euclideanNormSq (k := 0)).continuous.sqrt
    have hm : Continuous fun x => Real.exp (-(euclideanNormSq x / 2)) *
        (cc * D * Real.exp (euclideanNorm x) * Real.exp (c * euclideanNorm x) * ‖𝔈 (f x)‖) :=
      hE.mul ((((continuous_const.mul (Real.continuous_exp.comp hcs)).mul
        (Real.continuous_exp.comp (continuous_const.mul hcs)))).mul hfc.norm)
    refine (integrable_exp_mul_norm_coord_of_integrable hfc hint (cc * D) (c + 1)).mono'
      hm.aestronglyMeasurable (.of_forall fun x => ?_)
    have hs := euclideanNorm_nonneg x
    have hF := norm_nonneg (𝔈 (f x))
    have he := (Real.exp_pos (-(euclideanNormSq x / 2))).le
    have hccD : 0 ≤ cc * D := by positivity
    have key : Real.exp (euclideanNorm x) * Real.exp (c * euclideanNorm x) ≤
        (1 + euclideanNorm x) * Real.exp ((c + 1) * euclideanNorm x) := by
      rw [← Real.exp_add, show euclideanNorm x + c * euclideanNorm x =
        (c + 1) * euclideanNorm x by ring]
      have := Real.exp_pos ((c + 1) * euclideanNorm x)
      nlinarith
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-(euclideanNormSq x / 2)) *
          (cc * D * Real.exp (euclideanNorm x) * Real.exp (c * euclideanNorm x) * ‖𝔈 (f x)‖)
        = Real.exp (-(euclideanNormSq x / 2)) * (cc * D) * ‖𝔈 (f x)‖ *
          (Real.exp (euclideanNorm x) * Real.exp (c * euclideanNorm x)) := by ring
      _ ≤ Real.exp (-(euclideanNormSq x / 2)) * (cc * D) * ‖𝔈 (f x)‖ *
          ((1 + euclideanNorm x) * Real.exp ((c + 1) * euclideanNorm x)) := by gcongr
      _ = _ := by ring
  have hik : ∀ k, Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (polyGaussMode p ρ w k x) * f x) := fun k =>
    hdom.mono' (hprod k hfc).aestronglyMeasurable (.of_forall fun x => (hbound k x).trans (by
      have := Real.exp_pos (-(euclideanNormSq x / 2))
      have hs := euclideanNorm_nonneg x
      have h1 : (c * euclideanNorm x) ^ k / k.factorial ≤ Real.exp (c * euclideanNorm x) :=
        Real.pow_div_factorial_le_exp (x := c * euclideanNorm x) (by positivity) k
      have := norm_nonneg (𝔈 (f x))
      gcongr))
  -- each term of the expansion is the pairing with the term of the kernel
  have hterm : ∀ k, 𝔈 (polyGaussPiece p k (fun j => P j k) (ρ • 𝔢 w)) =
      ∫ x, Real.exp (-(euclideanNormSq x / 2)) •
        𝔈 (cliffordConj (polyGaussMode p ρ w k x) * f x) := fun k => by
    have hFc : Continuous fun x => 𝔈 (polyGaussPiece p k (fun j => P j k) x) :=
      (continuous_coord_realize (polyGaussPiecePoly p k fun j => P j k)).congr fun x => by
        rw [realize_polyGaussPiecePoly]
    have hFi : Integrable fun x => Real.exp (-(euclideanNormSq x / 2)) •
        𝔈 (cliffordConj (polyGaussMode p ρ w k x) * polyGaussPiece p k (fun j => P j k) x) :=
      (integrable_coord_gaussian_conj_mul (polyGaussModePoly p ρ w k)
        (polyGaussPiecePoly p k fun j => P j k)).congr (ae_of_all _ fun x => by
          simp only [realize_polyGaussModePoly, realize_polyGaussPiecePoly, map_smul,
            gaussian, neg_div])
    rw [← gaussianInner_polyGaussMode_piece hn p ρ w (fun j => hP j k), gaussianInner,
      cliffordIntegral, LinearEquiv.apply_symm_apply,
      ← integral_polyGaussMode_congr p ρ w k hFc hfc hFi (hik k)
        fun R hR => ⟨(hproj k R hR).1.symm, (hproj k R hR).2.symm⟩]
    congr 1
    funext x
    rw [map_smul, gaussian, neg_div]
  have h1 := hsum (ρ • 𝔢 w)
  simp only [hterm] at h1
  have hbsum : ∀ x, HasSum (fun k => Real.exp (-(euclideanNormSq x / 2)) *
      (cc * D * Real.exp (euclideanNorm x) * ((c * euclideanNorm x) ^ k / k.factorial) *
        ‖𝔈 (f x)‖)) (Real.exp (-(euclideanNormSq x / 2)) *
      (cc * D * Real.exp (euclideanNorm x) * Real.exp (c * euclideanNorm x) * ‖𝔈 (f x)‖)) :=
    fun x => by
      have h : HasSum (fun k : ℕ => (c * euclideanNorm x) ^ k / k.factorial)
          (Real.exp (c * euclideanNorm x)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact (Real.summable_pow_div_factorial _).hasSum
      exact ((h.mul_left (cc * D * Real.exp (euclideanNorm x))).mul_right ‖𝔈 (f x)‖).mul_left _
  have h2 := hasSum_integral_of_dominated_convergence (μ := volume)
    (F := fun k x => Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (polyGaussMode p ρ w k x) * f x))
    (f := fun x => Real.exp (-(euclideanNormSq x / 2)) •
      𝔈 (cliffordConj (polyGaussKernel p ρ w x) * f x))
    (fun k x => Real.exp (-(euclideanNormSq x / 2)) *
      (cc * D * Real.exp (euclideanNorm x) * ((c * euclideanNorm x) ^ k / k.factorial) *
        ‖𝔈 (f x)‖))
    (fun k => (hprod k hfc).aestronglyMeasurable)
    (fun k => .of_forall fun x => hbound k x)
    (.of_forall fun x => (hbsum x).summable)
    (by simp only [fun x => (hbsum x).tsum_eq]; exact hdom)
    (.of_forall fun x => by
      have hs := hasSum_polyGaussKernel hn p hρ w x
      set L : EuclideanCliffordCoordinates (n + 1) →L[ℝ] EuclideanCliffordCoordinates (n + 1) :=
        (cliffordMulCoord (n + 1)).flip (𝔈 (f x)) ∘L cliffordConjCoord (n + 1)
      have hL : ∀ a, L (𝔈 a) = 𝔈 (cliffordConj a * f x) := fun a => by
        simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          cliffordConjCoord_apply, cliffordMulCoord_apply]
      have := (hs.mapL L).const_smul (Real.exp (-(euclideanNormSq x / 2)))
      simp only [hL] at this
      exact this)
  rw [← coord_diracEigenGaussInner] at h2
  exact (𝔈).injective (h1.unique h2)

/-- **`K_p(ρω′, ·)` is square integrable with the weight `e^{−|x|²/2}`**. -/
theorem integrable_polyGaussKernel (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) :
    Integrable fun y => Real.exp (-(euclideanNormSq y / 2)) *
      ‖CliffordSelf.ofCl (polyGaussKernel p ρ w y)‖ ^ 2 := by
  obtain ⟨hsm, -⟩ := polyGaussKernel_polymonogenic hn p hρ w
  have hcd : Continuous fun x => 𝔈 (polyGaussKernel p ρ w x) :=
    (continuousOn_univ.1 hsm.continuousOn).congr fun x => cliffordCoordinates_apply _ x
  obtain ⟨D, hD0, hb⟩ := exists_norm_polyGaussKernel_le hn p hρ w
  set c := Real.exp 1 * ρ / 2 + 1
  set c0 := ‖(cliffordSelfCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
    CliffordSelf (n + 1))‖
  have hmeas : Continuous fun x => Real.exp (-(euclideanNormSq x / 2)) *
      ‖CliffordSelf.ofCl (polyGaussKernel p ρ w x)‖ ^ 2 := by
    have h1 : Continuous fun x => cliffordSelfCoordEquiv (n + 1)
        (𝔈 (polyGaussKernel p ρ w x)) :=
      (cliffordSelfCoordEquiv (n + 1)).continuous.comp hcd
    have h2 := ((contDiff_euclideanNormSq (k := 0)).continuous.div_const 2).neg.rexp.mul
      (h1.norm.pow 2)
    refine h2.congr fun x => ?_
    simp only [ofCl_eq_cliffordSelfCoordEquiv, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
  refine ((integrable_exp_neg_sq_mul_one_add_sq_mul_exp (n := n) (2 * c)).const_mul
    ((c0 * D) ^ 2)).mono' hmeas.aestronglyMeasurable (.of_forall fun x => ?_)
  have hofCl : ‖CliffordSelf.ofCl (polyGaussKernel p ρ w x)‖ ≤
      c0 * (D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x)) := by
    rw [ofCl_eq_cliffordSelfCoordEquiv]
    exact ((cliffordSelfCoordEquiv (n + 1) : EuclideanCliffordCoordinates (n + 1) →L[ℝ]
      CliffordSelf (n + 1)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))
  have hs := euclideanNorm_nonneg x
  rw [Real.norm_of_nonneg (by positivity)]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hofCl 2
  calc Real.exp (-(euclideanNormSq x / 2)) * ‖CliffordSelf.ofCl (polyGaussKernel p ρ w x)‖ ^ 2
      ≤ Real.exp (-(euclideanNormSq x / 2)) *
          (c0 * (D * (1 + euclideanNorm x) * Real.exp (c * euclideanNorm x))) ^ 2 := by gcongr
    _ = (c0 * D) ^ 2 * (Real.exp (-(euclideanNormSq x / 2)) *
          ((1 + euclideanNorm x) ^ 2 * Real.exp (2 * c * euclideanNorm x))) := by
        rw [show 2 * c * euclideanNorm x = c * euclideanNorm x + c * euclideanNorm x by ring,
          Real.exp_add]
        ring

/-! ## The paper's form -/

/-- **The kernel in the paper's form** [BSVA, Theorem 3.2], `m = n + 1 ≥ 3`, `ρ, r ≥ 0`:
`K_p(ρω′, rω)` is the sum over `k` of
`(1/A_{m−1}) (rρ)ᵏ [∑_{ℓ<p, ℓ=2j} H_{2j,m,k}(rω) (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))
\overline{H_{2j,m,k}(ρω′)} / (2^{2j+m/2+k−1} j! Γ(m/2 + k + j)) + ∑_{ℓ<p, ℓ=2j+1} … /
(2^{2j+m/2+k} j! Γ(m/2 + k + j + 1))]`, `t = ⟨ω, ω′⟩`: the denominators are `γ_{ℓ,k}`
(`cliffordHermiteGamma`) and `(C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))/A_{m−1} = K_k(ω, ω′)`
(`monogenicBasisKernel_eq_gegenbauerHalfFactor`). -/
theorem hasSum_polyGaussKernel_printed (hn : 2 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (r : ℝ)
    (w ω : unitSphere (n + 1)) :
    HasSum (fun k : ℕ => 𝔈 (((sphereMeasure (n + 1)).real Set.univ)⁻¹ • ((r * ρ) ^ k •
          ((∑ l ∈ (Finset.range p).filter Even,
              ((2 : ℝ) ^ ((l : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + k - 1) * ((l / 2).factorial : ℝ) *
                Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ)))⁻¹ •
              (cliffordHermiteRadial (n + 1) k l (r • 𝔢 ω) * gegenbauerHalfFactor n k ω w *
                cliffordConj (cliffordHermiteRadial (n + 1) k l (ρ • 𝔢 w)))) +
            ∑ l ∈ (Finset.range p).filter Odd,
              ((2 : ℝ) ^ ((l : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) / 2 + k) * ((l / 2).factorial : ℝ) *
                Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ) + 1))⁻¹ •
              (cliffordHermiteRadial (n + 1) k l (r • 𝔢 ω) * gegenbauerHalfFactor n k ω w *
                cliffordConj (cliffordHermiteRadial (n + 1) k l (ρ • 𝔢 w)))))))
      (𝔈 (polyGaussKernel p ρ w (r • 𝔢 ω))) := by
  refine (hasSum_polyGaussKernel (by omega) p hρ w _).congr_fun fun k => ?_
  congr 1
  set A := (sphereMeasure (n + 1)).real Set.univ
  have hA : 0 < A := sphereMeasure_real_univ_pos (by omega)
  have hZ : cliffordPolynomialRealize (n + 1) (monogenicBasisKernelPoly (n + 1) k w) (r • 𝔢 ω) =
      (r ^ k * A⁻¹) • gegenbauerHalfFactor n k ω w := by
    rw [cliffordPolynomialRealize_smul_of_mem_homogeneous
      (monogenicBasisKernelPoly_monogenic (n := n) k w).1, ← sphereRestrict_apply,
      sphereRestrict_monogenicBasisKernelPoly, monogenicBasisKernel_eq_gegenbauerHalfFactor hn,
      smul_smul]
  set T : ℕ → EuclideanCliffordAlgebra (n + 1) := fun l =>
    cliffordHermiteRadial (n + 1) k l (r • 𝔢 ω) * gegenbauerHalfFactor n k ω w *
      cliffordConj (cliffordHermiteRadial (n + 1) k l (ρ • 𝔢 w))
  have hmode : polyGaussMode p ρ w k (r • 𝔢 ω) = ∑ l ∈ Finset.range p,
      ((cliffordHermiteGamma (n + 1) l k)⁻¹ * (ρ ^ k * (r ^ k * A⁻¹))) • T l := by
    rw [polyGaussMode]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hZ]
    simp only [T, smul_smul, mul_smul_comm, smul_mul_assoc]
  have hev : ∀ l : ℕ, Even l → (2 : ℝ) ^ ((l : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + k - 1) *
      ((l / 2).factorial : ℝ) * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ)) =
      cliffordHermiteGamma (n + 1) l k := fun l hl => by
    obtain ⟨j, rfl⟩ := hl
    rw [cliffordHermiteGamma, show (j + j + 1) / 2 = (j + j) / 2 by omega]
    have e1 : ((j + j : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + k - 1 =
        ((j + j : ℕ) : ℝ) + k + ((n + 1 : ℕ) : ℝ) / 2 - 1 := by ring
    have e2 : ((n + 1 : ℕ) : ℝ) / 2 + k + (((j + j) / 2 : ℕ) : ℝ) =
        (((j + j) / 2 : ℕ) : ℝ) + ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) := by ring
    rw [e1, e2]
  have hod : ∀ l : ℕ, Odd l → (2 : ℝ) ^ ((l : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) / 2 + k) *
      ((l / 2).factorial : ℝ) * Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ) + 1) =
      cliffordHermiteGamma (n + 1) l k := fun l hl => by
    obtain ⟨j, rfl⟩ := hl
    rw [cliffordHermiteGamma, show (2 * j + 1 + 1) / 2 = (2 * j + 1) / 2 + 1 by omega]
    have e1 : ((2 * j + 1 : ℕ) : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) / 2 + k =
        ((2 * j + 1 : ℕ) : ℝ) + k + ((n + 1 : ℕ) : ℝ) / 2 - 1 := by ring
    have e2 : ((n + 1 : ℕ) : ℝ) / 2 + k + (((2 * j + 1) / 2 : ℕ) : ℝ) + 1 =
        (((2 * j + 1) / 2 + 1 : ℕ) : ℝ) + ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2) := by
      push_cast; ring
    rw [e1, e2]
  rw [hmode, ← Finset.sum_filter_add_sum_filter_not (Finset.range p) Even,
    filter_not_even_eq_filter_odd]
  rw [smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [hev l (Finset.mem_filter.1 hl).2, smul_smul, smul_smul]
    congr 1
    ring
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [hod l (Finset.mem_filter.1 hl).2, smul_smul, smul_smul]
    congr 1
    ring

theorem contDiff_polyGaussKernel (hn : 1 ≤ n) (p : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : unitSphere (n + 1)) : ContDiff ℝ p fun y => 𝔈 (polyGaussKernel p ρ w y) := by
  have h := contDiffOn_univ.1 (polyGaussKernel_polymonogenic hn p hρ w).1
  have e : (fun y => 𝔈 (polyGaussKernel p ρ w y)) = cliffordCoordinates (polyGaussKernel p ρ w) :=
    funext fun y => (cliffordCoordinates_apply _ y).symm
  rw [e]
  exact h.of_le (by exact_mod_cast le_top)

/-- **The reproducing kernel of `ML_p2(ℝ^m, e^{−r²/2})` in the paper's form** [BSVA,
Theorem 3.2], `m ≥ 3`. -/
theorem exists_polyGaussKernel_printed (hn : 2 ≤ n) (p : ℕ) :
    ∃ K : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ : ℝ, 0 < ρ → ∀ r : ℝ, 0 < r → ∀ w ω : unitSphere (n + 1),
        HasSum (fun k : ℕ => 𝔈 (((sphereMeasure (n + 1)).real Set.univ)⁻¹ • ((r * ρ) ^ k •
          ((∑ l ∈ (Finset.range p).filter Even,
              ((2 : ℝ) ^ ((l : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 + k - 1) * ((l / 2).factorial : ℝ) *
                Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ)))⁻¹ •
              (cliffordHermiteRadial (n + 1) k l (r • 𝔢 ω) * gegenbauerHalfFactor n k ω w *
                cliffordConj (cliffordHermiteRadial (n + 1) k l (ρ • 𝔢 w)))) +
            ∑ l ∈ (Finset.range p).filter Odd,
              ((2 : ℝ) ^ ((l : ℝ) - 1 + ((n + 1 : ℕ) : ℝ) / 2 + k) * ((l / 2).factorial : ℝ) *
                Real.Gamma (((n + 1 : ℕ) : ℝ) / 2 + k + ((l / 2 : ℕ) : ℝ) + 1))⁻¹ •
              (cliffordHermiteRadial (n + 1) k l (r • 𝔢 ω) * gegenbauerHalfFactor n k ω w *
                cliffordConj (cliffordHermiteRadial (n + 1) k l (ρ • 𝔢 w)))))))
          (𝔈 (K ρ w (r • 𝔢 ω)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
        ContDiff ℝ p (fun y => 𝔈 (K ρ w y)) ∧ (∀ y, smoothDirac^[p] (K ρ w) y = 0) ∧
          Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
            ‖CliffordSelf.ofCl (K ρ w y)‖ ^ 2)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        ContDiff ℝ p (fun y => 𝔈 (f y)) → (∀ y, smoothDirac^[p] f y = 0) →
        Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
          ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
          f (ρ • 𝔢 w) = diracEigenGaussInner (K ρ w) f :=
  ⟨polyGaussKernel p, fun _ hρ r _ w ω => hasSum_polyGaussKernel_printed hn p hρ.le r w ω,
    fun _ hρ w => ⟨contDiff_polyGaussKernel (by omega) p hρ.le w,
      (polyGaussKernel_polymonogenic (by omega) p hρ.le w).2,
      integrable_polyGaussKernel (by omega) p hρ.le w⟩,
    fun _ hf hD hint _ hρ w => eq_diracEigenGaussInner_polyGaussKernel (by omega) hf hD hint hρ.le w⟩

/-- **The reproducing kernel of the monogenic functions in `L₂(ℝ^m, e^{−r²/2})`** [BSVA, after
Theorem 3.2, p. 16], `p = 1`, `m ≥ 3`: `K₁(ρω′, rω) = (1/A_{m−1}) ∑_k (rρ)^k/(2^{k+m/2−1}
Γ(k + m/2)) (C_k^{m/2}(t) + ω ω′ C_{k−1}^{m/2}(t))`. -/
theorem exists_monogenicGaussKernel_printed (hn : 2 ≤ n) :
    ∃ K : ℝ → unitSphere (n + 1) → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ ρ : ℝ, 0 < ρ → ∀ r : ℝ, 0 < r → ∀ w ω : unitSphere (n + 1),
        HasSum (fun k : ℕ => 𝔈 (((sphereMeasure (n + 1)).real Set.univ)⁻¹ • ((r * ρ) ^ k •
          (((2 : ℝ) ^ ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2 - 1) *
            Real.Gamma ((k : ℝ) + ((n + 1 : ℕ) : ℝ) / 2))⁻¹ • gegenbauerHalfFactor n k ω w))))
          (𝔈 (K ρ w (r • 𝔢 ω)))) ∧
      (∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
        ContDiff ℝ 1 (fun y => 𝔈 (K ρ w y)) ∧ (∀ y, smoothDirac (K ρ w) y = 0) ∧
          Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
            ‖CliffordSelf.ofCl (K ρ w y)‖ ^ 2)) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        ContDiff ℝ 1 (fun y => 𝔈 (f y)) → (∀ y, smoothDirac f y = 0) →
        Integrable (fun y => Real.exp (-(euclideanNormSq y / 2)) *
          ‖CliffordSelf.ofCl (f y)‖ ^ 2) →
        ∀ ρ : ℝ, 0 < ρ → ∀ w : unitSphere (n + 1),
          f (ρ • 𝔢 w) = diracEigenGaussInner (K ρ w) f := by
  obtain ⟨K, h1, h2, h3⟩ := exists_polyGaussKernel_printed hn 1
  have hev : (Finset.range 1).filter Even = {0} := by decide
  have hod : (Finset.range 1).filter Odd = ∅ := by decide
  refine ⟨K, fun ρ hρ r hr w ω => ?_, fun ρ hρ w => ?_, fun f hf hD hint ρ hρ w => ?_⟩
  · convert h1 ρ hρ r hr w ω using 1
    funext k
    rw [hev, hod, Finset.sum_singleton, Finset.sum_empty, add_zero,
      cliffordHermiteRadial_index_zero, cliffordHermiteRadial_index_zero, cliffordConj_one, one_mul,
      mul_one]
    congr 4
    push_cast
    ring_nf
  · obtain ⟨a, b, c⟩ := h2 ρ hρ w
    exact ⟨by exact_mod_cast a, fun y => by simpa using b y, c⟩
  · exact h3 f (by exact_mod_cast hf) (fun y => by simpa using hD y) hint ρ hρ w

end CliffordAnalysis
