/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hardy.MultivectorHarmonicConjugate

/-!
# The comparator challenge: [BDDeS12]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2012HardyRieszMoisilTeodorescu.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory Filter Topology ClassicalAnalysis Set

open scoped ContDiff FourierTransform SchwartzMap LineDeriv

namespace CliffordAnalysis.Comparator.BDDeS12

/-! ### §2: Clifford analysis -/

/-- **[BDDeS12, (1)], p. 3**: `ℝ_{0,m+1} = ℝ_{0,m} ⊕ ē₀ℝ_{0,m}`: `a = Re a + ē₀ Im a` with
`Re a, Im a ∈ ℝ_{0,m}`, uniquely. -/
theorem formula_1 {m : ℕ} :
    (∀ a : EuclideanCliffordAlgebra (m + 1), reOp m a ∈ cliffordSpatial m ∧
      imOp m a ∈ cliffordSpatial m ∧ reOp m a + cliffordConj (CliffordAlgebra.ι
        (euclideanQuadraticForm (m + 1)) (standardBasisVector 0)) * imOp m a = a) ∧
    ∀ a u v : EuclideanCliffordAlgebra (m + 1), u ∈ cliffordSpatial m → v ∈ cliffordSpatial m →
      a = u + cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1))
        (standardBasisVector 0)) * v → u = reOp m a ∧ v = imOp m a := sorry

/-- **[BDDeS12, (2)], p. 3**: `x v = x • v + x ∧ v` with `x • v = [xv]_{r−1}`, `x ∧ v = [xv]_{r+1}`
for a vector `x` and an `r`-vector `v`. -/
theorem formula_2 {m : ℕ} (u : Fin (m + 1) → ℝ) {r : ℕ} {v : EuclideanCliffordAlgebra (m + 1)}
    (hv : v ∈ euclideanGrade (m + 1) r) :
    CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) u * v = vectorInner u v + vectorOuter u v ∧
      gradeProj (m + 1) (r - 1) (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) u * v) =
        vectorInner u v ∧
      gradeProj (m + 1) (r + 1) (CliffordAlgebra.ι (euclideanQuadraticForm (m + 1)) u * v) =
        vectorOuter u v := sorry

/-- **[BDDeS12, (3)], p. 4**, the generalized Riesz system (GR): for an `r`-vector valued `F_r`,
`∂ₓF_r = 0` iff `∂ₓ⁺F_r = 0` and `∂ₓ⁻F_r = 0`. -/
theorem formula_3 {m r : ℕ} {F : EuclideanPoint (m + 1) → EuclideanCliffordAlgebra (m + 1)}
    (hF : ∀ y, F y ∈ euclideanGrade (m + 1) r) (x : EuclideanPoint (m + 1)) :
    smoothDirac F x = 0 ↔ smoothDiracInner F x = 0 ∧ smoothDiracOuter F x = 0 := sorry

/-- **[BDDeS12, (4)], p. 4**, the Hodge–de Rham system: through `Θ`, (GR) for `F_r` is
`dω^r = 0`, `d*ω^r = 0` for the `r`-form `ω^r`. -/
theorem formula_4 {m : ℕ} {Ω : Set (EuclideanPoint (m + 1))} (hΩ : IsOpen Ω) {r : ℕ}
    {w : Finset (Fin (m + 1)) → smoothOnZero Ω} (hw : IsFormDegree r w) :
    (smoothFormCalculus hΩ).hodgeDirac w = 0 ↔
      (smoothFormCalculus hΩ).d w = 0 ∧ (smoothFormCalculus hΩ).dStar w = 0 := sorry

/-! ### §3: `H²(ℝᵐ)` and `H²(ℝ₊^{m+1})` -/

/-- **[BDDeS12, Property 1], p. 4**: for `f ∈ L²(ℝᵐ; ℂ_{m+1})`, `C[f]` is (left) monogenic in
`ℝ^{m+1} ∖ ℝᵐ`, `m ≥ 1`. -/
theorem property_1 {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    IsMonogenicHS (cauchyTransformL2 m f) {q | q.2 ≠ 0} := sorry

/-- **[BDDeS12, Property 2], p. 5**: `C⁺[f] = lim_{x₀→0+} C[f] = ½f + ē₀½H[f]`, the limit taken
non-tangentially, almost everywhere; `H = ∑ⱼ ēⱼRⱼ`. -/
theorem property_2 {m : ℕ}
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 m f) (coneHS y α)
      (𝓝 ((cauchyPlusL2 m f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) y))) ∧
    cauchyPlusL2 m f = (2⁻¹ : ℂ) • (f + cliffordL2 m (conjGenZeroOp m) (hilbertL2 m f)) ∧
    hilbertL2 m = ∑ j : Fin m, cliffordL2 m (conjGenOp m j.succ) * rieszL2 m j := sorry

/-- **[BDDeS12, Property 3], p. 5**: `H` is a bounded, norm preserving linear operator on
`L²(ℝᵐ; ℂ_{m+1})`, invertible since `H² = 1`, and invariant under translations and dilations:
`H[f(· − a)] = H[f](· − a)`, `H[f(λ ·)] = H[f](λ ·)`, `λ > 0`; `m ≥ 1`. -/
theorem property_3 {m : ℕ} (hm : 0 < m)
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    ‖hilbertL2 m g‖ = ‖g‖ ∧ hilbertL2 m (hilbertL2 m g) = g ∧
      (∀ a, hilbertL2 m (translateL2 a g) = translateL2 a (hilbertL2 m g)) ∧
      ∀ {l : ℝ} (hl : 0 < l), hilbertL2 m (dilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordC m) hl g) =
        dilationL2 (EuclideanSpace ℝ (Fin m)) (CliffordC m) hl (hilbertL2 m g) := sorry

/-- **[BDDeS12, Property 4], p. 5**: the `Rⱼ` commute, `(H⁺)² = 0`, `(H⁻)² = 0`,
`H = H⁺ + H⁻` and `H² = H⁺H⁻ + H⁻H⁺ = −∑ⱼ Rⱼ² = 1`, `m ≥ 1`. -/
theorem property_4 {m : ℕ} (hm : 0 < m)
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ j k : Fin m, rieszL2 m j (rieszL2 m k g) = rieszL2 m k (rieszL2 m j g)) ∧
      hilbertPlusL2 m (hilbertPlusL2 m g) = 0 ∧ hilbertMinusL2 m (hilbertMinusL2 m g) = 0 ∧
      hilbertL2 m g = hilbertPlusL2 m g + hilbertMinusL2 m g ∧
      hilbertPlusL2 m (hilbertMinusL2 m g) + hilbertMinusL2 m (hilbertPlusL2 m g) = g ∧
      -∑ j : Fin m, rieszL2 m j (rieszL2 m j g) = g ∧ hilbertL2 m (hilbertL2 m g) = g := sorry

/-- **[BDDeS12, Remark 1], p. 5**: `(x̲∧)² = (x̲·)² = 0`, `x̲² = x̲∧x̲· + x̲·x̲∧ = −|x̲|²`, and the
wedge and dot parts `−ē₀∫(1/a_{m+1})((x̲ − y̲) ∧/· f(y̲))/|x − y̲|^{m+1} dy̲` of the Cauchy
transform tend non-tangentially to `½ē₀H⁺[f]`, `½ē₀H⁻[f]`. -/
theorem remark_1 {m : ℕ} (ξ : EuclideanSpace ℝ (Fin m))
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (vectorOuterL (spatialVec ξ) * vectorOuterL (spatialVec ξ) = 0 ∧
      vectorInnerL (spatialVec ξ) * vectorInnerL (spatialVec ξ) = 0 ∧
      lmulι m (spatialVec ξ) * lmulι m (spatialVec ξ) =
        (-∑ i, spatialVec ξ i ^ 2) • (1 : Module.End ℝ (EuclideanCliffordAlgebra (m + 1))) ∧
      vectorInnerL (spatialVec ξ) * vectorOuterL (spatialVec ξ) +
        vectorOuterL (spatialVec ξ) * vectorInnerL (spatialVec ξ) =
          (-∑ i, spatialVec ξ i ^ 2) • (1 : Module.End ℝ (EuclideanCliffordAlgebra (m + 1)))) ∧
    (∀ᵐ y, ∀ α, 0 < α → Tendsto (fun q => -cliffordLift m (conjGenZeroOp m)
      (partTransformL2 (vectorOuterLin m) f q)) (coneHS y α) (𝓝 ((2⁻¹ : ℂ) •
        cliffordLift m (conjGenZeroOp m) ((hilbertPlusL2 m f : Lp (CliffordC m) 2
          (volume : Measure (EuclideanSpace ℝ (Fin m)))) y)))) ∧
    ∀ᵐ y, ∀ α, 0 < α → Tendsto (fun q => -cliffordLift m (conjGenZeroOp m)
      (partTransformL2 (vectorInnerLin m) f q)) (coneHS y α) (𝓝 ((2⁻¹ : ℂ) •
        cliffordLift m (conjGenZeroOp m) ((hilbertMinusL2 m f : Lp (CliffordC m) 2
          (volume : Measure (EuclideanSpace ℝ (Fin m)))) y))) := sorry

/-- **[BDDeS12, Remark 2], p. 6**, the kernel: `H∂ = ∂H` is the scalar convolution kernel
`−(2/a_{m+1}) Fp 1/|x̲|^{m+1}` of `(−Δ)^{1/2}`, `⟨𝓗∂, φ⟩ = ∑ⱼ⟨𝓗, ∂ⱼφ⟩ⱼ` on real test
functions ([BDeS05, §4.2]). -/
theorem remark_2 {m : ℕ} {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    (∑ j, 2 / (sphereMeasure (m + 1)).real univ * -radialFinitePartCoord m j (-(m : ℝ))
        (coordDeriv j φ)) =
      -(2 / (sphereMeasure (m + 1)).real univ) * radialFinitePart m (-(m : ℝ) - 1) φ := sorry

/-- **[BDDeS12, Remark 2], p. 6**, the operators: on Schwartz functions `f`, with
`∂ₓ = ∑ⱼ eⱼ∂ⱼ` and its wedge and dot parts `∂ₓ^± = ∑ⱼ eⱼ ∧/· ∂ⱼ`: `H∂ₓ = (−Δ)^{1/2}`,
`H⁺∂ₓ⁺ = 0`, `H⁻∂ₓ⁻ = 0`, `H⁺∂ₓ⁻ + H⁻∂ₓ⁺ = ∑ⱼ Rⱼ∂ⱼ = (−Δ)^{1/2}`, the square root of the negative
Laplacian being the Fourier multiplier `2π|ξ|`. -/
theorem remark_2_operators {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m)) :
    (((𝓕 (hilbertL2 m ((diracPartSchwartz m (lmulι m) f).toLp 2)) :
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ) ∧
    hilbertPlusL2 m ((diracPartSchwartz m (vectorOuterLin m) f).toLp 2) = 0 ∧
    hilbertMinusL2 m ((diracPartSchwartz m (vectorInnerLin m) f).toLp 2) = 0 ∧
    (((𝓕 (hilbertPlusL2 m ((diracPartSchwartz m (vectorInnerLin m) f).toLp 2) +
        hilbertMinusL2 m ((diracPartSchwartz m (vectorOuterLin m) f).toLp 2)) :
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ) ∧
    (((𝓕 (∑ j : Fin m, rieszL2 m j
        ((∂_{(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin m))} f).toLp 2)) :
      Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
        EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
      fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ) := sorry

/-- **[BDDeS12, Remark 2], p. 6**: `∂ₓH[f] = (−Δ)^{1/2}[f]` for a Schwartz function `f`: `H[f]`
has a `C¹` representative `F` with `∂ₓF = ∑ⱼ eⱼ∂ⱼF` square integrable, of Fourier transform
`2π|ξ|𝓕f`. -/
theorem remark_2_dirac_hilbert {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m)) :
    ∃ F : EuclideanSpace ℝ (Fin m) → CliffordC m, ContDiff ℝ 1 F ∧
      F =ᵐ[volume] (hilbertL2 m (f.toLp 2) : EuclideanSpace ℝ (Fin m) → CliffordC m) ∧
      ∃ h : MemLp (fun x => ∑ j : Fin m, cliffordLift m (lmulι m (standardBasisVector j.succ))
          (fderiv ℝ F x (EuclideanSpace.single j 1))) 2 volume,
        ((𝓕 h.toLp : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
          EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
          fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := sorry

/-- **[BDDeS12, Remark 2], p. 6**: `∂ₓ⁺H⁺ = 0`, `∂ₓ⁻H⁻ = 0` and `∂ₓ⁺H⁻ + ∂ₓ⁻H⁺ = (−Δ)^{1/2}` on
Schwartz functions `f`, for `C¹` representatives `F^±` of `H^±[f]`. -/
theorem remark_2_dirac_hilbert_parts {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m)) :
    ∃ Fp Fm : EuclideanSpace ℝ (Fin m) → CliffordC m, ContDiff ℝ 1 Fp ∧ ContDiff ℝ 1 Fm ∧
      Fp =ᵐ[volume] (hilbertPlusL2 m (f.toLp 2) : EuclideanSpace ℝ (Fin m) → CliffordC m) ∧
      Fm =ᵐ[volume] (hilbertMinusL2 m (f.toLp 2) : EuclideanSpace ℝ (Fin m) → CliffordC m) ∧
      (∀ x, ∑ j : Fin m, cliffordLift m (vectorOuterLin m (standardBasisVector j.succ))
          (fderiv ℝ Fp x (EuclideanSpace.single j 1)) = 0) ∧
      (∀ x, ∑ j : Fin m, cliffordLift m (vectorInnerLin m (standardBasisVector j.succ))
          (fderiv ℝ Fm x (EuclideanSpace.single j 1)) = 0) ∧
      ∃ h : MemLp (fun x => ∑ j : Fin m, (cliffordLift m (vectorOuterLin m
          (standardBasisVector j.succ)) (fderiv ℝ Fm x (EuclideanSpace.single j 1)) +
          cliffordLift m (vectorInnerLin m (standardBasisVector j.succ))
            (fderiv ℝ Fp x (EuclideanSpace.single j 1)))) 2 volume,
        ((𝓕 h.toLp : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
          EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
          fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := sorry

/-- **[BDDeS12, Remark 2], p. 6**: `∑ⱼ ∂ⱼRⱼ = (−Δ)^{1/2}` on Schwartz functions `f`, for `C¹`
representatives `Fⱼ` of `Rⱼ[f]`. -/
theorem remark_2_coordDeriv_riesz {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), CliffordC m)) :
    ∃ F : Fin m → EuclideanSpace ℝ (Fin m) → CliffordC m, (∀ j, ContDiff ℝ 1 (F j) ∧
      F j =ᵐ[volume] (rieszL2 m j (f.toLp 2) : EuclideanSpace ℝ (Fin m) → CliffordC m)) ∧
      ∃ h : MemLp (fun x => ∑ j : Fin m, fderiv ℝ (F j) x (EuclideanSpace.single j 1)) 2 volume,
        ((𝓕 h.toLp : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
          EuclideanSpace ℝ (Fin m) → CliffordC m) =ᵐ[volume]
          fun ξ => ((2 * Real.pi * ‖ξ‖ : ℝ) : ℂ) • 𝓕 f ξ := sorry

/-- **[BDDeS12, (5), (6)], p. 6**: `H²(ℝᵐ) = {g ∈ L² | ē₀H[g] = g} = {g ∈ L² | C⁺[g] = g}`. -/
theorem formula_5_6 {m : ℕ}
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (g ∈ euclideanHardyL2 m ↔ cliffordL2 m (conjGenZeroOp m) (hilbertL2 m g) = g) ∧
      (g ∈ euclideanHardyL2 m ↔ cauchyPlusL2 m g = g) := sorry

/-- **[BDDeS12, Property 5], p. 6**: `C⁺[f] ∈ H²(ℝᵐ)`, `m ≥ 1`. -/
theorem property_5 {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cauchyPlusL2 m f ∈ euclideanHardyL2 m := sorry

/-- **[BDDeS12, (7)], p. 6**, and the operators: `f = Re f + ē₀ Im f`, `𝒜 = 1 + ē₀H`,
`ℬ = H + ē₀ = 𝒜H`, `m ≥ 1`. -/
theorem formula_7 {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    cliffordL2 m (reOp m) f + cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (imOp m) f) = f ∧
      hardyBL2 m f = hardyAL2 m (hilbertL2 m f) := sorry

/-- **[BDDeS12, Property 6], p. 6**: `g ∈ H²(ℝᵐ)` is `𝒜[Re g] = ℬ[Im g]`; conversely `𝒜[u]`, `ℬ[v]`
belong to `H²(ℝᵐ)`, `m ≥ 1`. -/
theorem property_6 {m : ℕ} (hm : 0 < m) :
    (∀ g ∈ euclideanHardyL2 m, g = hardyAL2 m (cliffordL2 m (reOp m) g) ∧
      g = hardyBL2 m (cliffordL2 m (imOp m) g)) ∧
    ∀ u ∈ spatialL2 m, ∀ v ∈ spatialL2 m,
      hardyAL2 m u ∈ euclideanHardyL2 m ∧ hardyBL2 m v ∈ euclideanHardyL2 m := sorry

/-- **[BDDeS12, Corollary 1], p. 6**: `H²(ℝᵐ) ≅ L²(ℝᵐ; ℂ_m)`, `m ≥ 1`. -/
theorem corollary_1 {m : ℕ} (hm : 0 < m) : Nonempty (spatialL2 m ≃ₗ[ℂ] euclideanHardyL2 m) := sorry

/-- **[BDDeS12, Property 7], p. 7**, with (8), (9): `F ∈ H²(ℝ₊^{m+1})` has a non-tangential (and
`L²`) limit `F⁺ ∈ H²(ℝᵐ)` with `F = C[F⁺]`; every `g ∈ H²(ℝᵐ)` is the boundary value of
`C[g] ∈ H²(ℝ₊^{m+1})`, and the boundary value determines `F`: `H²(ℝ₊^{m+1}) ≅ H²(ℝᵐ)`,
`m ≥ 1`. -/
theorem property_7 {m : ℕ} (hm : 0 < m) :
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∃ g ∈ euclideanHardyL2 m, (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        F q = cauchyTransformL2 m g q) ∧
        Tendsto (fun z => ∫ x, ‖F (x, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
          (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))) ∧
    (∀ g ∈ euclideanHardyL2 m, IsHardyUpperHS (cauchyTransformL2 m g) ∧
      Tendsto (fun z => ∫ x, ‖cauchyTransformL2 m g (x, z) -
        (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∀ g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun z => ∫ x, ‖F (x, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) →
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q := sorry

/-- **[BDDeS12, Property 8], p. 7**, with (10): `C[f] ∈ H²(ℝ₊^{m+1})` and
`C[f] = P[C⁺[f]] = ½(P[f] + ē₀P[H[f]])`, `m ≥ 1`. -/
theorem property_8 {m : ℕ} (hm : 0 < m)
    (f : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    IsHardyUpperHS (cauchyTransformL2 m f) ∧ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      cauchyTransformL2 m f q = poissonL2 m (cauchyPlusL2 m f) q ∧
        cauchyTransformL2 m f q = (2⁻¹ : ℂ) • (poissonL2 m f q +
          cliffordLift m (conjGenZeroOp m) (poissonL2 m (hilbertL2 m f) q)) := sorry

/-- **[BDDeS12, Property 9], p. 7**: `C[g] = P[g]` for `g ∈ H²(ℝᵐ)`. -/
theorem property_9 {m : ℕ} {g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : g ∈ euclideanHardyL2 m) {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    cauchyTransformL2 m g q = poissonL2 m g q := sorry

/-! ### §4: `H²_{(r)}` -/

/-- **[BDDeS12, Definition 1], p. 7**: `H²_{(r)}(ℝᵐ)`, the `r`-vector valued functions of
`H²(ℝᵐ)`. -/
theorem definition_1 {m r : ℕ}
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    g ∈ hardyGradeL2 m r ↔ g ∈ euclideanHardyL2 m ∧ cliffordL2 m (gradeOp m r) g = g := sorry

/-- **[BDDeS12, Property 10], p. 7**: `H²_{(r)}(ℝ₊^{m+1}) ≅ H²_{(r)}(ℝᵐ)`: the boundary value of an
`r`-vector valued `F ∈ H²(ℝ₊^{m+1})` is `r`-vector valued, `C[g]` of an `r`-vector valued `g` is,
and the boundary value determines `F`, `m ≥ 1`. -/
theorem property_10 {m : ℕ} (hm : 0 < m) (r : ℕ) :
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cliffordLift m (gradeOp m r) (F q) = F q) →
      ∃ g ∈ euclideanHardyL2 m, cliffordL2 m (gradeOp m r) g = g ∧
        (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q) ∧
        Tendsto (fun z => ∫ x, ‖F (x, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
          (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))) ∧
    (∀ g ∈ euclideanHardyL2 m, cliffordL2 m (gradeOp m r) g = g →
      IsHardyUpperHS (cauchyTransformL2 m g) ∧
        (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cliffordLift m (gradeOp m r)
          (cauchyTransformL2 m g q) = cauchyTransformL2 m g q) ∧
        Tendsto (fun z => ∫ x, ‖cauchyTransformL2 m g (x, z) -
          (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∀ g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun z => ∫ x, ‖F (x, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) →
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → F q = cauchyTransformL2 m g q := sorry

/-- **[BDDeS12, Proposition 1], p. 8**: a boundary value `F_r⁺ ∈ H²_{(r)}(ℝᵐ)` is
`Re F_r⁺ + ē₀H⁻[Re F_r⁺]` with `Re F_r⁺ ∈ L²(ℝᵐ; ℂ^{(r)}_m)`, `H⁺[Re F_r⁺] = 0`, and
`H⁺[Im F_r⁺] + ē₀ Im F_r⁺` with `Im F_r⁺ ∈ L²(ℝᵐ; ℂ^{(r−1)}_m)`, `H⁻[Im F_r⁺] = 0`; `0 < r`. -/
theorem proposition_1 {m r : ℕ} (hr : 0 < r)
    {g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hg : g ∈ hardyGradeL2 m r) :
    (g = cliffordL2 m (reOp m) g +
        cliffordL2 m (conjGenZeroOp m) (hilbertMinusL2 m (cliffordL2 m (reOp m) g)) ∧
      cliffordL2 m (reOp m) g ∈ plusL2 m r) ∧
    (g = hilbertPlusL2 m (cliffordL2 m (imOp m) g) +
        cliffordL2 m (conjGenZeroOp m) (cliffordL2 m (imOp m) g) ∧
      cliffordL2 m (imOp m) g ∈ minusL2 m (r - 1)) := sorry

/-- **[BDDeS12, Proposition 2], p. 8**: for `u_r ∈ L₂⁺(ℝᵐ; ℂ^{(r)}_m)` and
`v_{r−1} ∈ L₂⁻(ℝᵐ; ℂ^{(r−1)}_m)`, `𝒜̃[u_r] = u_r + ē₀H⁻[u_r]` and `ℬ̃[v_{r−1}] = H⁺[v_{r−1}] +
ē₀v_{r−1}` belong to `H²_{(r)}(ℝᵐ)`; `0 < r`, `m ≥ 1`. -/
theorem proposition_2 {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : 0 < r)
    {u v : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu : u ∈ plusL2 m r) (hv : v ∈ minusL2 m (r - 1)) :
    hardyTildeAL2 m u ∈ hardyGradeL2 m r ∧ hardyTildeBL2 m v ∈ hardyGradeL2 m r := sorry

/-- **[BDDeS12, §4], p. 8**: `H⁻` maps `L₂⁺(ℂ^{(r)}_m)` into `L₂⁻(ℂ^{(r−1)}_m)` and `H⁺` maps back,
with `H⁺H⁻ = 1` on `L₂⁺` and `H⁻H⁺ = 1` on `L₂⁻`; `0 < r`, `m ≥ 1`. -/
theorem section_4_note {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : 0 < r)
    {u v : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu : u ∈ plusL2 m r) (hv : v ∈ minusL2 m (r - 1)) :
    (hilbertMinusL2 m u ∈ minusL2 m (r - 1) ∧ hilbertPlusL2 m (hilbertMinusL2 m u) = u) ∧
      (hilbertPlusL2 m v ∈ plusL2 m r ∧ hilbertMinusL2 m (hilbertPlusL2 m v) = v) := sorry

/-- **[BDDeS12, Corollary 2], p. 8**: `L₂⁺(ℝᵐ; ℂ^{(r)}_m) ≅ H²_{(r)}(ℝᵐ) ≅ L₂⁻(ℝᵐ; ℂ^{(r−1)}_m)`, and
`H²_{(r)}(ℝᵐ) = 𝒜̃[L₂⁺] = ℬ̃[L₂⁻]`; `0 < r`, `m ≥ 1`. -/
theorem corollary_2 {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : 0 < r) :
    Nonempty (plusL2 m r ≃ₗ[ℂ] hardyGradeL2 m r) ∧
      Nonempty (minusL2 m (r - 1) ≃ₗ[ℂ] hardyGradeL2 m r) ∧
      ∀ g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
        (g ∈ hardyGradeL2 m r ↔ ∃ u ∈ plusL2 m r, g = hardyTildeAL2 m u) ∧
          (g ∈ hardyGradeL2 m r ↔ ∃ v ∈ minusL2 m (r - 1), g = hardyTildeBL2 m v) := sorry

/-- **[BDDeS12, Remark 4], p. 9**: for `v₀ ∈ L₂⁻(ℝᵐ; ℂ^{(0)}_m)`, `F₁⁺ = H⁺[v₀] + ē₀v₀ ∈
H²_{(1)}(ℝᵐ)`, `C[F₁⁺] = P[F₁⁺] = ē₀P[v₀] + ∑ⱼ ēⱼP[Rⱼ[v₀]]`, and
`(P[v₀], P[R₁v₀], …, P[Rₘv₀])` is a system of conjugate harmonic functions in the sense of Stein
and Weiss, `m ≥ 1`. -/
theorem remark_4 {m : ℕ} (hm : 0 < m)
    {v : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))} (hv : v ∈ minusL2 m 0)
    {q : EuclideanSpace ℝ (Fin m) × ℝ} (hq : 0 < q.2) :
    hardyTildeBL2 m v ∈ hardyGradeL2 m 1 ∧
    (cauchyTransformL2 m (hardyTildeBL2 m v) q = poissonL2 m (hardyTildeBL2 m v) q ∧
      poissonL2 m (hardyTildeBL2 m v) q = cliffordLift m (conjGenZeroOp m) (poissonL2 m v q) +
        ∑ j : Fin m, cliffordLift m (conjGenOp m j.succ) (poissonL2 m (rieszL2 m j v) q)) ∧
    (fderiv ℝ (poissonL2 m v) q (0, 1) +
        ∑ j : Fin m, fderiv ℝ (poissonL2 m (rieszL2 m j v)) q (EuclideanSpace.single j 1, 0) = 0 ∧
      (∀ j : Fin m, fderiv ℝ (poissonL2 m v) q (EuclideanSpace.single j 1, 0) =
        fderiv ℝ (poissonL2 m (rieszL2 m j v)) q (0, 1)) ∧
      ∀ j k : Fin m, fderiv ℝ (poissonL2 m (rieszL2 m j v)) q (EuclideanSpace.single k 1, 0) =
        fderiv ℝ (poissonL2 m (rieszL2 m k v)) q (EuclideanSpace.single j 1, 0)) := sorry

/-- **[BDDeS12, Definition 2], p. 9**: `Harm²_{(r)}(ℝ₊^{m+1}; ℂ^{(r)}_m)`, the harmonic
`ℂ^{(r)}_m`-valued functions with `sup_{x₀>0} ∫|U(x̲, x₀)|² dx̲ < ∞`. -/
theorem definition_2 {m r : ℕ} (U : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m) :
    IsHarmonicHardyHS (reOp m * gradeOp m r) U ↔
      ContDiffOn ℝ 2 U {q | 0 < q.2} ∧ (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        halfSpaceLaplacian U q = 0) ∧ (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
        cliffordLift m (reOp m * gradeOp m r) (U q) = U q) ∧
      (∀ z, 0 < z → MemLp (fun x => U (x, z)) 2) ∧
      BddAbove {s | ∃ z, 0 < z ∧ s = ∫ x, ‖U (x, z)‖ ^ 2} := sorry

/-- **[BDDeS12, Proposition 3], p. 9**, "only if": if `U_r ∈ Harm²_{(r)}(ℝ₊^{m+1}; ℂ^{(r)}_m)` with
`L²` boundary value `u_r` admits a conjugate harmonic `ē₀V`, `V ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r−1)}_m)`,
`U_r + ē₀V ∈ H²(ℝ₊^{m+1})`, then `H⁺[u_r] = 0`; and "if", for `U_r = P[u_r]` (`proposition_3_if`
for a given `U_r`): for
`H⁺[u_r] = 0`, `P[u_r] + ē₀P[H[u_r]] ∈ H²(ℝ₊^{m+1})` with `P[H[u_r]]` `ℂ^{(r−1)}_m`-valued;
`0 < r`, `m ≥ 1`. -/
theorem proposition_3 {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : 0 < r) :
    (∀ (U V : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m)
      (u : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))),
      IsHarmonicHardyHS (reOp m * gradeOp m r) U → IsHarmonicHardyHS (reOp m * gradeOp m (r - 1)) V →
      u ∈ spatialGradeL2 m r →
      Tendsto (fun z => ∫ x, ‖U (x, z) - (u : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) →
      IsHardyUpperHS (fun q => U q + cliffordLift m (conjGenZeroOp m) (V q)) →
      hilbertPlusL2 m u = 0) ∧
    ∀ u ∈ plusL2 m r, IsHardyUpperHS (fun q => poissonL2 m u q +
        cliffordLift m (conjGenZeroOp m) (poissonL2 m (hilbertL2 m u) q)) ∧
      ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 → cliffordLift m (reOp m * gradeOp m (r - 1))
        (poissonL2 m (hilbertL2 m u) q) = poissonL2 m (hilbertL2 m u) q := sorry

/-- **[BDDeS12, Proposition 3], p. 9**, "if": a `U_r ∈ Harm²_{(r)}(ℝ₊^{m+1}; ℂ^{(r)}_m)` with `L²`
boundary value `u_r`, `H⁺[u_r] = 0`, admits a conjugate harmonic `ē₀V`,
`V ∈ Harm²(ℝ₊^{m+1}; ℂ^{(r−1)}_m)`, `U_r + ē₀V ∈ H²(ℝ₊^{m+1})`; `0 < r`, `m ≥ 1`. -/
theorem proposition_3_if {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : 0 < r)
    {U : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m}
    (hU : IsHarmonicHardyHS (reOp m * gradeOp m r) U)
    {u : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu : u ∈ spatialGradeL2 m r)
    (hlim : Tendsto (fun z => ∫ x, ‖U (x, z) - (u : EuclideanSpace ℝ (Fin m) → CliffordC m) x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0))
    (hP : hilbertPlusL2 m u = 0) :
    ∃ V : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m,
      IsHarmonicHardyHS (reOp m * gradeOp m (r - 1)) V ∧
        IsHardyUpperHS (fun q => U q + cliffordLift m (conjGenZeroOp m) (V q)) := sorry

/-- **[BDDeS12, Remark 5], p. 9**, corrected: for `U_r = P[u_r]`, `H⁺[u_r] = 0` **iff**
`∂⁺_{x̲}U_r = 0` in `ℝ₊^{m+1}`, `m ≥ 1`. -/
theorem remark_5 {m : ℕ} (hm : 0 < m)
    (u : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    hilbertPlusL2 m u = 0 ↔ ∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      spatialDiracPlusHS (poissonL2 m u) q = 0 := sorry

/-! ### §5: `H²_{(r,p,q)}` -/

/-- **[BDDeS12, Definition 3], p. 9**: `H²_{(r,p,q)}(ℝᵐ)`, the `ℂ^{(r,p,q)}_{m+1}`-valued functions
of `H²(ℝᵐ)`, `ℝ^{(r,p,q)}_{0,m+1} = ⊕_{j=p}^q ℝ^{(r+2j)}_{0,m+1}`. -/
theorem definition_3 {m r p q : ℕ}
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    g ∈ hardyRPQL2 m r p q ↔ g ∈ euclideanHardyL2 m ∧
      ∑ j ∈ Finset.Icc p q, cliffordL2 m (gradeOp m (r + 2 * j)) g = g := sorry

/-- **[BDDeS12, Property 11], p. 10**: `H²_{(r,p,q)}(ℝ₊^{m+1}) ≅ H²_{(r,p,q)}(ℝᵐ)`, `m ≥ 1`. -/
theorem property_11 {m : ℕ} (hm : 0 < m) (r p q : ℕ) :
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      (∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 →
        cliffordLift m (rpqOp m r p q) (F x) = F x) →
      ∃ g ∈ euclideanHardyL2 m, cliffordL2 m (rpqOp m r p q) g = g ∧
        (∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → F x = cauchyTransformL2 m g x) ∧
        Tendsto (fun z => ∫ y, ‖F (y, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) y‖ ^ 2)
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
          (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))) ∧
    (∀ g ∈ euclideanHardyL2 m, cliffordL2 m (rpqOp m r p q) g = g →
      IsHardyUpperHS (cauchyTransformL2 m g) ∧
        (∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → cliffordLift m (rpqOp m r p q)
          (cauchyTransformL2 m g x) = cauchyTransformL2 m g x) ∧
        Tendsto (fun z => ∫ y, ‖cauchyTransformL2 m g (y, z) -
          (g : EuclideanSpace ℝ (Fin m) → CliffordC m) y‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∀ g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun z => ∫ y, ‖F (y, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) y‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) →
      ∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → F x = cauchyTransformL2 m g x := sorry

/-- **[BDDeS12, Proposition 4], p. 10**, with (11)–(16): for `W⁺ ∈ H²_{(r,p,q)}(ℝᵐ)` there are
`u_{r+2j} ∈ L²(ℝᵐ; ℂ^{(r+2j)}_m)`, `u_{r+2q} ∈ L₂⁺`, and `v_{r+2j−1} ∈ L²(ℝᵐ; ℂ^{(r+2j−1)}_m)`,
`v_{r+2p−1} ∈ L₂⁻`, with `W⁺ = ∑u + ē₀(∑_{j<q} H[u_{r+2j}] + H⁻[u_{r+2q}])`,
`W⁺ = (H⁺[v_{r+2p−1}] + ∑_{j>p} H[v_{r+2j−1}]) + ē₀∑v`, intertwined by (11)–(16); `0 < r`,
`p ≤ q`. -/
theorem proposition_4 {m r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q)
    {W : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hW : W ∈ hardyRPQL2 m r p q) :
    ∃ u v : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      (∀ j ∈ Finset.Icc p q, u j ∈ spatialGradeL2 m (r + 2 * j) ∧
        v j ∈ spatialGradeL2 m (r + 2 * j - 1)) ∧
      hilbertPlusL2 m (u q) = 0 ∧ hilbertMinusL2 m (v p) = 0 ∧
      W = ∑ j ∈ Finset.Icc p q, u j + cliffordL2 m (conjGenZeroOp m)
        (∑ j ∈ Finset.Ico p q, hilbertL2 m (u j) + hilbertMinusL2 m (u q)) ∧
      W = (hilbertPlusL2 m (v p) + ∑ j ∈ Finset.Ioc p q, hilbertL2 m (v j)) +
        cliffordL2 m (conjGenZeroOp m) (∑ j ∈ Finset.Icc p q, v j) ∧
      hilbertMinusL2 m (u p) = v p ∧
      (∀ j ∈ Finset.Ico p q, hilbertPlusL2 m (u j) + hilbertMinusL2 m (u (j + 1)) = v (j + 1)) ∧
      (∀ j ∈ Finset.Ico p q, hilbertPlusL2 m (v j) + hilbertMinusL2 m (v (j + 1)) = u j) ∧
      hilbertPlusL2 m (v q) = u q := sorry

/-- **[BDDeS12, Proposition 5], p. 11**: `∑_{j<q} 𝒜[u_{r+2j}] + 𝒜̃[u_{r+2q}]` and
`ℬ̃[v_{r+2p−1}] + ∑_{j>p} ℬ[v_{r+2j−1}]` belong to `H²_{(r,p,q)}(ℝᵐ)`; `0 < r`, `p ≤ q`,
`m ≥ 1`. -/
theorem proposition_5 {m : ℕ} (hm : 0 < m) {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q)
    {u v : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu : ∀ j ∈ Finset.Ico p q, u j ∈ spatialGradeL2 m (r + 2 * j)) (huq : u q ∈ plusL2 m (r + 2 * q))
    (hvp : v p ∈ minusL2 m (r + 2 * p - 1))
    (hv : ∀ j ∈ Finset.Ioc p q, v j ∈ spatialGradeL2 m (r + 2 * j - 1)) :
    ∑ j ∈ Finset.Ico p q, hardyAL2 m (u j) + hardyTildeAL2 m (u q) ∈ hardyRPQL2 m r p q ∧
      hardyTildeBL2 m (v p) + ∑ j ∈ Finset.Ioc p q, hardyBL2 m (v j) ∈ hardyRPQL2 m r p q := sorry

/-- **[BDDeS12, Corollary 3], p. 11**: `H²_{(r,p,q)}(ℝᵐ) = ⊕_{j<q} 𝒜[L²(ℂ^{(r+2j)}_m)] ⊕
𝒜̃[L₂⁺(ℂ^{(r+2q)}_m)]`, the components `u_{r+2j} = [Re W]_{r+2j}` unique, with
`𝒜̃[L₂⁺(ℂ^{(r+2q)}_m)] = H²_{(r+2q)}(ℝᵐ)`; and `= ℬ̃[L₂⁻(ℂ^{(r+2p−1)}_m)] ⊕
⊕_{j>p} ℬ[L²(ℂ^{(r+2j−1)}_m)]`, with `ℬ̃[L₂⁻] = H²_{(r+2p)}(ℝᵐ)`; `0 < r`, `p ≤ q`, `m ≥ 1`. -/
theorem corollary_3 {m : ℕ} (hm : 0 < m) {r p q : ℕ} (hr : 0 < r) (hpq : p ≤ q)
    (W : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (W ∈ hardyRPQL2 m r p q ↔ ∃ u : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      (∀ j ∈ Finset.Ico p q, u j ∈ spatialGradeL2 m (r + 2 * j)) ∧ u q ∈ plusL2 m (r + 2 * q) ∧
      W = ∑ j ∈ Finset.Ico p q, hardyAL2 m (u j) + hardyTildeAL2 m (u q)) ∧
    (W ∈ hardyRPQL2 m r p q ↔ ∃ v : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      v p ∈ minusL2 m (r + 2 * p - 1) ∧
      (∀ j ∈ Finset.Ioc p q, v j ∈ spatialGradeL2 m (r + 2 * j - 1)) ∧
      W = hardyTildeBL2 m (v p) + ∑ j ∈ Finset.Ioc p q, hardyBL2 m (v j)) ∧
    (∀ g, g ∈ hardyGradeL2 m (r + 2 * q) ↔ ∃ u ∈ plusL2 m (r + 2 * q), g = hardyTildeAL2 m u) ∧
    ∀ g, g ∈ hardyGradeL2 m (r + 2 * p) ↔ ∃ v ∈ minusL2 m (r + 2 * p - 1), g = hardyTildeBL2 m v := sorry

/-- **[BDDeS12, Corollary 3], p. 11**, uniqueness: the components of
`∑_{j<q} 𝒜[u_{r+2j}] + 𝒜̃[u_{r+2q}]` are `[Re ·]_{r+2j}`, those of
`ℬ̃[v_{r+2p−1}] + ∑_{j>p} ℬ[v_{r+2j−1}]` are `[Im ·]_{r+2j−1}`. -/
theorem corollary_3_unique {m r p q : ℕ} (hpq : p ≤ q)
    {u v : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))}
    (hu : ∀ j ∈ Finset.Icc p q, u j ∈ spatialGradeL2 m (r + 2 * j))
    (hv : ∀ j ∈ Finset.Icc p q, v j ∈ spatialGradeL2 m (r + 2 * j - 1)) {j : ℕ}
    (hj : j ∈ Finset.Icc p q) :
    rpqReComp m r (∑ i ∈ Finset.Ico p q, hardyAL2 m (u i) + hardyTildeAL2 m (u q)) j = u j ∧
      rpqImComp m r (hardyTildeBL2 m (v p) + ∑ i ∈ Finset.Ioc p q, hardyBL2 m (v i)) j = v j := sorry

/-! ### §6: `H²_E` -/

/-- **[BDDeS12, Definition 4], p. 12**: `H²_E(ℝᵐ)`, the `ℂ⁺_{m+1}`-valued functions of `H²(ℝᵐ)`,
`ℝ⁺_{0,m+1} = ⊕_{k even} ℝ^{(k)}_{0,m+1}`. -/
theorem definition_4 {m : ℕ}
    (g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    g ∈ hardyEvenL2 m ↔ g ∈ euclideanHardyL2 m ∧
      ∑ j ∈ Finset.Icc 0 ((m + 1) / 2), cliffordL2 m (gradeOp m (2 * j)) g = g := sorry

/-- **[BDDeS12, Property 12], p. 12**: `H²_E(ℝᵐ) ≅ H²_E(ℝ₊^{m+1})`, `m ≥ 1`. -/
theorem property_12 {m : ℕ} (hm : 0 < m) :
    (∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      (∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → cliffordLift m (evenOp m) (F x) = F x) →
      ∃ g ∈ euclideanHardyL2 m, cliffordL2 m (evenOp m) g = g ∧
        (∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → F x = cauchyTransformL2 m g x) ∧
        Tendsto (fun z => ∫ y, ‖F (y, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) y‖ ^ 2)
          (𝓝[>] 0) (𝓝 0) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
          (𝓝 ((g : EuclideanSpace ℝ (Fin m) → CliffordC m) y))) ∧
    (∀ g ∈ euclideanHardyL2 m, cliffordL2 m (evenOp m) g = g →
      IsHardyUpperHS (cauchyTransformL2 m g) ∧
        (∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → cliffordLift m (evenOp m)
          (cauchyTransformL2 m g x) = cauchyTransformL2 m g x) ∧
        Tendsto (fun z => ∫ y, ‖cauchyTransformL2 m g (y, z) -
          (g : EuclideanSpace ℝ (Fin m) → CliffordC m) y‖ ^ 2) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ F : EuclideanSpace ℝ (Fin m) × ℝ → CliffordC m, IsHardyUpperHS F →
      ∀ g : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
      Tendsto (fun z => ∫ y, ‖F (y, z) - (g : EuclideanSpace ℝ (Fin m) → CliffordC m) y‖ ^ 2)
        (𝓝[>] 0) (𝓝 0) →
      ∀ x : EuclideanSpace ℝ (Fin m) × ℝ, 0 < x.2 → F x = cauchyTransformL2 m g x := sorry

/-- **[BDDeS12, §6], p. 12**: `L²(ℝᵐ; ℂ^{(m+1)}_m) = 0`; `L₂⁺(ℝᵐ; ℂ^{(m)}_m) = L²(ℝᵐ; ℂ^{(m)}_m)`;
for `m + 1` even `H²_E(ℝᵐ) = ⊕_{j=0}^{(m−1)/2} 𝒜[L²(ℂ^{(2j)}_m)]`, for `m + 1` odd
`H²_E(ℝᵐ) = ⊕_{j=0}^{m/2−1} 𝒜[L²(ℂ^{(2j)}_m)] + 𝒜̃[L²(ℂ^{(m)}_m)]`; in both cases
`H²_E(ℝᵐ) = 𝒜[L²(ℝᵐ; ℂ⁺_m)]`, `m ≥ 1`. -/
theorem section_6 {m : ℕ} (hm : 0 < m)
    (W : Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m)))) :
    (∀ u ∈ spatialGradeL2 m (m + 1), u = 0) ∧ (∀ u ∈ spatialGradeL2 m m, hilbertPlusL2 m u = 0) ∧
    (Even (m + 1) → (W ∈ hardyEvenL2 m ↔
      ∃ u : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
        (∀ j ∈ Finset.range ((m + 1) / 2), u j ∈ spatialGradeL2 m (2 * j)) ∧
        W = ∑ j ∈ Finset.range ((m + 1) / 2), hardyAL2 m (u j))) ∧
    (Odd (m + 1) → (W ∈ hardyEvenL2 m ↔
      ∃ u : ℕ → Lp (CliffordC m) 2 (volume : Measure (EuclideanSpace ℝ (Fin m))),
        (∀ j ∈ Finset.range (m / 2), u j ∈ spatialGradeL2 m (2 * j)) ∧
        u (m / 2) ∈ spatialGradeL2 m m ∧
        W = ∑ j ∈ Finset.range (m / 2), hardyAL2 m (u j) + hardyTildeAL2 m (u (m / 2)))) ∧
    (W ∈ hardyEvenL2 m ↔ ∃ u ∈ spatialEvenL2 m, W = hardyAL2 m u) := sorry

/-- **[BDDeS12, Property 13], p. 12**: `H²_E(ℝᵐ) ≅ L²(ℝᵐ; ℂ⁺_m)`, `m ≥ 1`. -/
theorem property_13 {m : ℕ} (hm : 0 < m) : Nonempty (spatialEvenL2 m ≃ₗ[ℂ] hardyEvenL2 m) := sorry

/-! ### Errata -/

/-- **[BDDeS12, Remark 5], p. 9**, as printed: "`H⁺[u_r] = 0` implies `∂⁺_{x̲}U_r = 0`, **but not
conversely**". The converse holds (`remark_5`): no `u_r ∈ L²(ℝᵐ; ℂ^{(r)}_m)` has
`∂⁺_{x̲}P[u_r] = 0` and `H⁺[u_r] ≠ 0`, `m ≥ 1`. -/
theorem remark_5_printed {m : ℕ} (hm : 0 < m) :
    ¬ ∃ r : ℕ, ∃ u ∈ spatialGradeL2 m r, (∀ q : EuclideanSpace ℝ (Fin m) × ℝ, 0 < q.2 →
      spatialDiracPlusHS (poissonL2 m u) q = 0) ∧ hilbertPlusL2 m u ≠ 0 := sorry

end CliffordAnalysis.Comparator.BDDeS12
