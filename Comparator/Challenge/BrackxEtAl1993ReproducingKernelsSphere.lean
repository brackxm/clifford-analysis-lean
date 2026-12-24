/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.DiracEigenSzego
public import CliffordAnalysis.Hardy.BesselFrobenius
public import CliffordAnalysis.Hardy.HelmholtzHardyModule

/-!
# The comparator challenge: [BDSVA]

Generated from `CliffordAnalysis/Literature/BrackxEtAl1993ReproducingKernelsSphere.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Filter Topology MeasureTheory Complex

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDSVA

variable {m : ℕ}

/-! ## §2 The Lie ball and the Lie sphere -/

/-- **[BDSVA, §2], p. 2**: the Lie ball is a subset of the complex unit ball in `ℂ^m`. -/
theorem section_2_lieBall_subset :
    ClassicalAnalysis.lieBall m ⊆ {z | ClassicalAnalysis.lieNormSq z < 1} := sorry

/-- **[BDSVA, §2], p. 2**: the boundary of the Lie ball (`L(z) = 1`) has in common with the unit
sphere of `ℂ^m` the points `z = (x, y)` with `x` and `y` linearly dependent, and this part of the
boundary is the Lie sphere `LS^{m−1} = {e^{iθ}ω : θ ∈ ℝ, ω ∈ S^{m−1}}`. -/
theorem section_2_lieSphere :
    {z : Fin m → ℂ | ClassicalAnalysis.lieNorm z = 1 ∧ ClassicalAnalysis.lieNormSq z = 1} =
        {z : Fin m → ℂ | ClassicalAnalysis.lieNormSq z = 1 ∧
          ¬ LinearIndependent ℝ ![ClassicalAnalysis.rePart z, ClassicalAnalysis.imPart z]} ∧
      ClassicalAnalysis.lieSphere m =
        {z | ClassicalAnalysis.lieNorm z = 1 ∧ ClassicalAnalysis.lieNormSq z = 1} := sorry

/-- **[BDSVA, §2], p. 2**: `LS^{m−1}` is the Shilov boundary of the Lie ball: each function
holomorphic in the Lie ball and continuous up to the boundary attains in modulus its maximum on
the Lie sphere. -/
theorem section_2_shilov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (hm : 0 < m)
    {f : (Fin m → ℂ) → E} (hf : DifferentiableOn ℂ f (ClassicalAnalysis.lieBall m))
    (hfc : ContinuousOn f (closure (ClassicalAnalysis.lieBall m))) :
    ∃ w ∈ ClassicalAnalysis.lieSphere m,
      IsMaxOn (fun z => ‖f z‖) (closure (ClassicalAnalysis.lieBall m)) w := sorry

/-- **[BDSVA, §2, Siciak's theorem (i)], p. 2**: if a series of homogeneous polynomials
`∑_k R_k(x)` converges normally in `B̊_m(1)`, then its complexification converges normally in
`LB(0, 1)`. -/
theorem section_2_siciak_i {R : ℕ → MvPolynomial (Fin m) ℂ} (hR : ∀ k, (R k).IsHomogeneous k)
    (h : ClassicalAnalysis.NormallyConvergentOnRealBall R) :
    ClassicalAnalysis.NormallyConvergentOn R (ClassicalAnalysis.lieBall m) := sorry

/-- **[BDSVA, §2, Siciak's theorem (ii)], p. 2**: the Lie ball is the largest domain for which
(i) holds in general. -/
theorem section_2_siciak_ii {U : Set (Fin m → ℂ)}
    (hU : ∀ R : ℕ → MvPolynomial (Fin m) ℂ, (∀ k, (R k).IsHomogeneous k) →
      ClassicalAnalysis.NormallyConvergentOnRealBall R → ClassicalAnalysis.NormallyConvergentOn R U) :
    U ⊆ ClassicalAnalysis.lieBall m := sorry

/-! ## §3 Hilbert modules on the Lie sphere -/

/-- **[BDSVA, §3], p. 3**: the Cauchy–Hua kernel `K₊(z, e^{iθ}ω) = 1/(−(ω − e^{−iθ}z)²)^{m/2}`,
at the real points `z = rω′`, `|r| < 1`, where `−(ω − e^{−iθ}z)² = 1 − 2⟨ω, ω′⟩re^{−iθ} +
(re^{−iθ})²`. -/
theorem section_3_cauchyHua {η ω : EuclideanSpace ℝ (Fin m)} (hη : ‖η‖ = 1) (hω : ‖ω‖ = 1)
    {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    ClassicalAnalysis.cauchyHuaKernel (ClassicalAnalysis.euclideanRealPoint (r • η)) θ ω =
      1 / (1 - 2 * ((inner ℝ ω η : ℝ) : ℂ) * (r * Complex.exp (-(θ * I))) +
        (r * Complex.exp (-(θ * I))) ^ 2) ^ (((m : ℝ) / 2 : ℝ) : ℂ) := sorry

/-- **[BDSVA, §3], p. 3** (cited from its [5] and [8]): `K₊` is the reproducing kernel of
`L₂⁺(LS^{m−1})`: for `f` holomorphic in `LB(1)` whose radial boundary values `f(re^{iθ}ω)`
converge in `L₂(LS^{m−1})` to `F`,
`f(z) = (1/(2πA_{m−1})) ∫₀^{2π} ∫_{S^{m−1}} K₊(z, e^{iθ}ω) F(e^{iθ}ω) dθ dS(ω)`. -/
theorem section_3_reproducing (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ClassicalAnalysis.lieBall m)) (hf0 : AnalyticAt ℂ f 0)
    {F : ℝ × unitSphere m → ℂ} (hF : MemLp F 2 (lieSphereMeasure m))
    (hlim : Tendsto (fun r : ℝ => eLpNorm (fun q : ℝ × unitSphere m =>
        f ((r : ℂ) • ClassicalAnalysis.lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) -
          F q) 2 (lieSphereMeasure m)) (𝓝[<] 1) (𝓝 0))
    {z : Fin m → ℂ} (hz : z ∈ ClassicalAnalysis.lieBall m) :
    f z = ((2 * Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ q, ClassicalAnalysis.cauchyHuaKernel z q.1 (q.2 : EuclideanSpace ℝ (Fin m)) * F q
        ∂lieSphereMeasure m := sorry

/-! ## §4 The method -/

/-- **[BDSVA, Lemma 4.1], p. 5**: if `P(x, ∂ₓ)` is of Frobenius type, the functions
`α_k(∑ zⱼ²)` and `β_k(∑ zⱼ²)` extend holomorphically to the Lie ball. -/
theorem lemma_4_1 (D : FrobeniusData m) (k : ℕ) :
    DifferentiableOn ℂ (fun z : Fin m → ℂ => ClassicalAnalysis.powerSeriesFun (D.a k)
        (ClassicalAnalysis.lieSq z)) (ClassicalAnalysis.lieBall m) ∧
      DifferentiableOn ℂ (fun z : Fin m → ℂ => ClassicalAnalysis.powerSeriesFun (D.b k)
        (ClassicalAnalysis.lieSq z)) (ClassicalAnalysis.lieBall m) := sorry

/-- **[BDSVA, Theorem 4.1], p. 5**: for a nullsolution
`f(x) = ∑_k [α_k(r²)P_k(x) + xβ_k(r²)P̃_k(x)]` of a differential operator of Frobenius type, if
(i) `sup |α_k| = c₁` and `sup |β_k| = c₂` for each `k` and (ii) `∑_k ‖P_k‖²_{L₂(S^{m−1})} < ∞`,
`∑_k ‖P̃_k‖²_{L₂(S^{m−1})} < ∞`, then the complexified series of `f` is in `L₂⁺(LS^{m−1})`: it is
holomorphic in the Lie ball, and its radial boundary values converge in `L₂(LS^{m−1})`. -/
theorem theorem_4_1 (hm : 0 < m) (D : FrobeniusData m) {c₁ c₂ : ℝ}
    (hi : ∀ k (u : ℂ), ‖u‖ < 1 → ‖ClassicalAnalysis.powerSeriesFun (D.a k) u‖ ≤ c₁ ∧
      ‖ClassicalAnalysis.powerSeriesFun (D.b k) u‖ ≤ c₂)
    (hii : Summable (fun k => sphereL2Norm (D.P k) ^ 2) ∧
      Summable (fun k => sphereL2Norm (D.Q k) ^ 2)) :
    DifferentiableOn ℂ D.complexified (ClassicalAnalysis.lieBall m) ∧
      ∃ G : ℝ × unitSphere m → CliffordCoordVec m, MemLp G 2 (lieSphereMeasure m) ∧
        Tendsto (fun r : ℝ => eLpNorm (fun q => D.complexified ((r : ℂ) •
          ClassicalAnalysis.lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m))) - G q) 2
            (lieSphereMeasure m)) (𝓝[<] 1) (𝓝 0) := sorry

/-- **[BDSVA, Theorem 4.1, proof], p. 6**: the `L₂` norms of the complexified series on the
Lie spheres of radius `r < 1` are at most `2π ∑_k (c₁²‖P_k‖² + c₂²‖P̃_k‖²)`. -/
theorem theorem_4_1_bound (hm : 0 < m) (D : FrobeniusData m) {c₁ c₂ : ℝ}
    (h : D.Hypotheses c₁ c₂) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ q, ‖D.complexified ((r : ℂ) •
        ClassicalAnalysis.lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))‖ ^ 2
        ∂lieSphereMeasure m ≤
      2 * Real.pi * ∑' k, (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 +
        c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) := sorry

/-- **[BDSVA, Theorem 4.1, proof], p. 6**, as printed: the bound
`2π ∑_k (c₁^*‖P_k‖² + c₂^*‖P̃_k‖²)` with `c^* = sup |α_k|` fails: for `α_0 ≡ 2`, `P_0 = 1` and every
other term `0` (so `c₁^* = 2`, `c₂^* = 0`), the norm on each Lie sphere of radius `r < 1` exceeds
it. -/
theorem theorem_4_1_bound_printed (hm : 0 < m) :
    ∃ D : FrobeniusData m, D.Hypotheses 2 0 ∧ ∀ r : ℝ, 0 ≤ r → r < 1 →
      2 * Real.pi * ∑' k, ((2 : ℝ) * sphereL2Norm (D.P k) ^ 2 + 0 * sphereL2Norm (D.Q k) ^ 2) <
        ∫ q, ‖D.complexified ((r : ℂ) •
          ClassicalAnalysis.lieSpherePoint q.1 (q.2 : EuclideanSpace ℝ (Fin m)))‖ ^ 2
          ∂lieSphereMeasure m := sorry

/-- **[BDSVA, §4], p. 6**: a nullsolution satisfying the conditions of Theorem 4.1 shows
`L₂`-boundary behaviour on `S^{m−1}`: its `L₂` norms on the spheres of radius `r < 1` are at most
`∑_k (c₁²‖P_k‖² + c₂²‖P̃_k‖²)`. -/
theorem section_4_boundary (hm : 0 < m) (D : FrobeniusData m) {c₁ c₂ : ℝ}
    (h : D.Hypotheses c₁ c₂) {f : EuclideanSpace ℝ (Fin m) → EuclideanCliffordAlgebra m}
    (hf : D.IsExpansionOf f) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ ω : unitSphere m, ∑ S, euclideanCliffordCoordinateEquiv m
        (f (r • (ω : EuclideanSpace ℝ (Fin m)))) S ^ 2 ∂sphereMeasure m ≤
      ∑' k, (c₁ ^ 2 * sphereL2Norm (D.P k) ^ 2 + c₂ ^ 2 * sphereL2Norm (D.Q k) ^ 2) := sorry

/-- **[BDSVA, §4, Step 4], p. 6**: the reproducing property of `K₊`, with the integration over
`θ ∈ [0, π]`: `f(z) = (1/(πA_{m−1})) ∫₀^π dθ ∫_{S^{m−1}} K₊(z, e^{iθ}ω) f(e^{iθ}ω) dS(ω)` for `f`
holomorphic on a neighbourhood of the closed Lie ball. -/
theorem step_4 (hm : 2 ≤ m) {f : (Fin m → ℂ) → ℂ} {ρ : ℝ} (hρ : 1 < ρ)
    (hf : DifferentiableOn ℂ f {z | ClassicalAnalysis.lieNorm z < ρ}) (hf0 : AnalyticAt ℂ f 0)
    {z : Fin m → ℂ} (hz : z ∈ ClassicalAnalysis.lieBall m) :
    f z = ((Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..Real.pi, ∫ ω : unitSphere m,
        ClassicalAnalysis.cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m)) *
          f (ClassicalAnalysis.lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m))) ∂sphereMeasure m := sorry

/-- **[BDSVA, §4, Step 4], p. 6**, as printed: the formula
`f(z) = (1/(πA_{m−1})) ∫₀^π dθ ∫_{S^{m−1}} \overline{K₊(z, e^{iθ}ω)} f(e^{iθ}ω) dS(ω)` fails for the
first coordinate `f(w) = w₁`: its right-hand side vanishes on the Lie ball, and `z₁ ≠ 0` at
`z = e₁/2`. -/
theorem step_4_printed (hm : 0 < m) :
    ∃ z ∈ ClassicalAnalysis.lieBall m, z ⟨0, hm⟩ ≠
      ((Real.pi * (sphereMeasure m).real Set.univ : ℝ) : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..Real.pi, ∫ ω : unitSphere m,
          starRingEnd ℂ (ClassicalAnalysis.cauchyHuaKernel z θ (ω : EuclideanSpace ℝ (Fin m))) *
            ClassicalAnalysis.lieSpherePoint θ (ω : EuclideanSpace ℝ (Fin m)) ⟨0, hm⟩
            ∂sphereMeasure m := sorry

/-! ## §§4–5 The operators `∂ₓ − λ` and `Δₓ + λ²`

Here `m = n + 1`, `λ` is real (written `μ`), `ν_k = k + m/2 − 1`, and the Bessel factors are
normalized: `(λr)^{1−m/2} J_{ν_k}(λr) = 2^{1−m/2}(λ/2)^k Λ_{ν_k}(λ²r²)`, `Λ_ν` the entire function
`normalizedBessel ν` (`rpow_mul_besselJ_eq_modeRadial`). -/

section Bessel

variable {n : ℕ}

local notation "𝔈" => euclideanCliffordCoordinateEquiv (n + 1)
local notation "𝔢" => euclideanSpaceEquiv (n + 1)
local notation "ι₁" => CliffordAlgebra.ι (euclideanQuadraticForm (n + 1))

/-- **[BDSVA, §4, Step 1], p. 4**: the operator `∂ₓ − λ` is of Frobenius type: every
nullsolution in `B̊_m(1)` expands as
`f(rω) = (λr)^{1−m/2} ∑_k [J_{k+m/2−1}(λr) − ωJ_{k+m/2}(λr)] P_k(ω)`, normally convergent, with
`α_k`, `β_k` entire. -/
theorem section_4_frobenius (hn : 1 ≤ n) (μ : ℝ) :
    IsFrobeniusSolutionSet (diracEigenSolutions n μ) := sorry

/-- **[BDSVA, §5 (i)], p. 7**: for `∂ₓ − λ` the first condition of Theorem 4.1 holds: the
functions `α_k`, `β_k` are bounded on the unit disc uniformly in `k`. -/
theorem section_5_i_condition_i (hn : 1 ≤ n) (μ : ℝ) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ k (u : ℂ), ‖u‖ < 1 → ‖ClassicalAnalysis.powerSeriesFun (besselCoeffA n μ k) u‖ ≤ c ∧
      ‖ClassicalAnalysis.powerSeriesFun (fun s => -besselCoeffB n μ k s) u‖ ≤ c := sorry

/-- **[BDSVA, §5 (i)], p. 7**, as printed: the claim that every `f ∈ H₂^λ(B̊_m(1))` satisfies the
second condition of Theorem 4.1, `∑_k ‖P_k‖²_{L₂(S^{m−1})} < ∞`, fails: some `f ∈ H₂^λ`, with its
expansion normally convergent and its boundary values in `L₂(S^{m−1})`, has
`∑_k ‖P_k‖² = ∞`, in the paper's normalization of `P_k` as in the library's. -/
theorem section_5_i_printed (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ P : ℕ → CliffordPolynomial (n + 1), (∀ k, P k ∈ homogeneousMonogenicSubmodule (n + 1) k) ∧
      NormalOnUnitBall (fun k => diracEigenMode μ k (P k)) ∧
      IsDiracEigenHardy μ (diracEigenModeSum μ P) ∧
      ¬ Summable (fun k => ‖sphereRestrictL2 (n + 1) (P k)‖ ^ 2) ∧
      ¬ Summable (fun k => ‖sphereRestrictL2 (n + 1) ((diracEigenSzegoScale n μ k)⁻¹ • P k)‖ ^ 2) := sorry

/-- **[BDSVA, §5 (i)], p. 8**: the reproducing kernel `K_λ` of `H₂^λ(B̊_m(1))`:
`f(rω′) = (1/A_{m−1}) ∫_{S^{m−1}} \overline{K_λ(rω′, ω)} f(ω) dS(ω)` (`K_λ` normalized for
`dS`, so that the paper's is `A_{m−1}` times it). -/
theorem section_5_i_reproducing (hn : 1 ≤ n) {μ : ℝ}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hf : IsDiracEigenHardy μ f)
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    f (r • 𝔢 w) = sphereIntegral fun η =>
      cliffordConj (diracEigenSzegoKernel μ r w η) * sphereL2Clifford F η := sorry

/-- **[BDSVA, §5 (i)], p. 8**: the kernel in the paper's form, for `λ > 0`:
`K_λ(rω′, ω) = r^{1−m/2} ∑_k [J_ν(λ) − ωJ_{ν+1}(λ)](C_k^{m/2}(t) + ωω′C_{k−1}^{m/2}(t))
[J_ν(λr) + ω′J_{ν+1}(λr)] / (J_ν(λ)² + J_{ν+1}(λ)²)`, `t = ⟨ω, ω′⟩`, reproduces `H₂^λ`. -/
theorem section_5_i_kernel (hn : 2 ≤ n) {μ : ℝ} (hμ : 0 < μ) :
    ∃ K : ℝ → unitSphere (n + 1) → unitSphere (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w η : unitSphere (n + 1),
        HasSum (fun k => 𝔈 (diracEigenSzegoBesselTerm μ r k w η)) (𝔈 (K r w η))) ∧
      ∀ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenHardy μ f →
        ∀ F : CliffordSphereL2 (n + 1), Tendsto (hardySlice f) (𝓝[<] 1) (𝓝 F) →
          ∀ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w : unitSphere (n + 1), f (r • 𝔢 w) =
            sphereIntegral fun η => cliffordConj (K r w η) * sphereL2Clifford F η := sorry

/-- **[BDSVA, §5 (i)], p. 8**: `K_λ` belongs to `H₂^λ`: for fixed `rω′`, `ω ↦ K_λ(rω′, ω)` is the
boundary value of a function of `H₂^λ(B̊_m(1))`. -/
theorem section_5_i_mem (hn : 1 ≤ n) (μ : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w : unitSphere (n + 1)) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsDiracEigenHardy μ g ∧
      ∃ T : C(unitSphere (n + 1), EuclideanCliffordCoordinates (n + 1)),
        (∀ η, T η = 𝔈 (diracEigenSzegoKernel μ r w η)) ∧
        Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 (sphereContinuousL2 (n + 1) T)) := sorry

/-- **[BDSVA, §5 (i)], p. 8**: as `λ → 0`, `K_λ` tends to the classical Szegő kernel
`K₀(rω′, ω) = (1 + rωω′)/|rω′ − ω|^m` (divided by `A_{m−1}`). -/
theorem section_5_i_limit (hn : 2 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => 𝔈 (diracEigenSzegoKernel μ r w η)) (𝓝 0)
      (𝓝 (𝔈 (((sphereMeasure (n + 1)).real Set.univ *
        ‖r • (w : EuclideanSpace ℝ (Fin (n + 1))) - η‖ ^ (n + 1))⁻¹ •
          ((1 : EuclideanCliffordAlgebra (n + 1)) + r • (ι₁ (𝔢 η) * ι₁ (𝔢 w)))))) := sorry

/-- **[BDSVA, §5 (ii)], pp. 8–9**: the operator `Δₓ + λ²` is of Frobenius type:
`f(rω) = (λr)^{1−m/2} ∑_k [J_{k+m/2−1}(λr)P_kf(ω) + ωJ_{k+m/2−1}(λr)P̃_kf(ω)]`. -/
theorem section_5_ii_frobenius (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0) :
    IsFrobeniusSolutionSet (helmholtzSolutions n μ) := sorry

/-- **[BDSVA, §5 (ii)], p. 9**: `h₂^λ(B̊_m(1))`, for `J_{k+m/2−1}(λ) ≠ 0` (`α_k(1) ≠ 0`), is a
Hilbert module: the norm is definite. -/
theorem section_5_ii_definite (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g)
    (h0 : diracEigenHardyNorm g = 0) : Set.EqOn g 0 {x | euclideanNormSq x < 1} := sorry

/-- **[BDSVA, §5 (ii)], p. 9**: on `h₂^λ(B̊_m(1))`, for `J_{k+m/2−1}(λ) ≠ 0`, point evaluation
is bounded by the norm of the boundary values. -/
theorem section_5_ii_evaluation (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      IsHelmholtzHardy μ g → ∀ F, Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) →
        ∀ w : unitSphere (n + 1), ‖𝔈 (g (r • 𝔢 w))‖ ≤ C * ‖F‖ := sorry

/-- **[BDSVA, §5 (ii)], p. 9**: `h₂^λ(B̊_m(1))`, for `J_{k+m/2−1}(λ) ≠ 0`, is complete. -/
theorem section_5_ii_complete (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {G : ℕ → EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hG : ∀ i, IsHelmholtzHardy μ (G i))
    (hC : ∀ ε > 0, ∃ N, ∀ r ≥ N, ∀ s ≥ N, diracEigenHardyNorm (fun x => G r x - G s x) < ε) :
    ∃ g, IsHelmholtzHardy μ g ∧
      Tendsto (fun i => diracEigenHardyNorm (fun x => g x - G i x)) atTop (𝓝 0) := sorry

/-- **[BDSVA, §5 (ii)], p. 9**: the hypothesis `J_{k+m/2−1}(λ) ≠ 0` is needed: if it fails for one
`k`, some nonzero `f ∈ h₂^λ` has boundary values `0`. -/
theorem section_5_ii_necessary (hn : 1 ≤ n) {μ : ℝ} {k : ℕ} (hk : eigenRadialA n μ k 1 = 0) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsHelmholtzHardy μ g ∧
      (∃ x, euclideanNormSq x < 1 ∧ g x ≠ 0) ∧ Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 0) := sorry

/-- **[BDSVA, §5 (ii)], pp. 9–10**: the reproducing kernel of `h₂^λ(B̊_m(1))`,
`P_{λ²}(rω′, ω) = r^{1−m/2} ∑_k Ñ(m, k)P_k(m; ⟨ω, ω′⟩) J_{k+m/2−1}(λr)/J_{k+m/2−1}(λ)`
(normalized for `dS`): `f(rω′) = (1/A_{m−1}) ∫_{S^{m−1}} P_{λ²}(rω′, ω) f(ω) dS(ω)`. -/
theorem section_5_ii_reproducing (hn : 1 ≤ n) {μ : ℝ} (hμ : μ ≠ 0)
    (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0)
    {g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)} (hg : IsHelmholtzHardy μ g)
    {F : CliffordSphereL2 (n + 1)} (hF : Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    g (r • 𝔢 w) = sphereIntegral fun η =>
      helmholtzPoissonKernel μ r w η • sphereL2Clifford F η := sorry

/-- **[BDSVA, §5 (ii)], p. 10**: `P_{λ²}` belongs to `h₂^λ`. -/
theorem section_5_ii_mem {μ : ℝ} (hμ : μ ≠ 0) (hJ : ∀ k, eigenRadialA n μ k 1 ≠ 0) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (w : unitSphere (n + 1)) :
    ∃ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1), IsHelmholtzHardy μ g ∧
      ∃ F : CliffordSphereL2 (n + 1), Tendsto (hardySlice g) (𝓝[<] 1) (𝓝 F) ∧
        sphereL2Clifford F =ᵐ[sphereMeasure (n + 1)]
          fun η => helmholtzPoissonKernel μ r w η • (1 : EuclideanCliffordAlgebra (n + 1)) := sorry

/-- **[BDSVA, §5 (ii)], p. 10**: as `λ → 0`, `P_{λ²}` tends to the classical Poisson kernel. -/
theorem section_5_ii_limit (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (w η : unitSphere (n + 1)) :
    Tendsto (fun μ => helmholtzPoissonKernel μ r w η) (𝓝 0)
      (𝓝 (poissonKernel (n + 1) r w η)) := sorry

end Bessel

end CliffordAnalysis.Comparator.BDSVA
