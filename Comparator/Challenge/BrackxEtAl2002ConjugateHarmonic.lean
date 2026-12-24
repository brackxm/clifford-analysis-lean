/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.FunctionTheory.HarmonicPotentialField

/-!
# The comparator challenge: [BDS02]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2002ConjugateHarmonic.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Set InnerProductSpace

open scoped ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDS02

/-! ### §2: conjugate harmonic functions -/

/-- **[BDS02, §2], p. 1558**: `R_{0,m}`-valued smooth `U`, `V` solving (7) in `Ω` are harmonic in
`Ω`, and `F = U + e̅₀V` is monogenic there. -/
theorem section_2_harmonic {m : ℕ} {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {U V : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ckCoordinates U) Ω)
    (hV : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ckCoordinates V) Ω)
    (h7 : ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
      smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0) :
    HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
      HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω := sorry

/-- **[BDS02, §2], p. 1558**: the conjugate harmonic is not unique: if `V` is conjugate harmonic to
`U` in `Ω`, so is `V(x₀, x) + W(x)` for every `R_{0,m}`-valued `W` monogenic w.r.t. `∂ₓ` in `Ω̃`;
the harmonicity of `U`, which the paper's setting gives, is not needed. -/
theorem section_2_conjugate_add {m : ℕ} {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {U V : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hV : HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    (h7 : ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
      smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0)
    {W : EuclideanPoint m → EuclideanCliffordAlgebra m} (hW : CliffordContDiffOn 1 W (Prod.snd '' Ω))
    (hDW : ∀ x ∈ Prod.snd '' Ω, smoothDirac W x = 0) :
    HarmonicOnNhd (ckCoordinates (fun p => V p + W p.2) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative (fun q => V q + W q.2) p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac (fun q => V q + W q.2) p + smoothCKTimeDerivative U p = 0 := sorry

/-- **[BDS02, Definition 2], p. 1558**, the examples, corrected: the regions `]a, b[ × Ω̃` are
normal w.r.t. the `e₀`-direction, with every `x₀*` in `]a, b[`; and an open convex region is normal
with `x₀*` when it contains `(x₀*, x)` for every `x` in `Ω̃`.  The paper calls every open convex
region normal, but Definition 2 asks for one `x₀*` for all `x`: the convex strip `|x₀ − x₁| < 1` in
`ℝ²` has no such point (README errata). -/
theorem definition_2_examples {m : ℕ} :
    (∀ {a b x₀s : ℝ} {Ω' : Set (EuclideanPoint m)}, x₀s ∈ Ioo a b →
      ∀ x ∈ Prod.snd '' (Ioo a b ×ˢ Ω'),
        IsPreconnected {t : ℝ | (t, x) ∈ Ioo a b ×ˢ Ω'} ∧ (x₀s, x) ∈ Ioo a b ×ˢ Ω') ∧
    ∀ {Ω : Set (ℝ × EuclideanPoint m)} {x₀s : ℝ}, Convex ℝ Ω →
      (∀ x ∈ Prod.snd '' Ω, (x₀s, x) ∈ Ω) →
      ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω := sorry

/-! ### Theorem 1 and Corollary 1 -/

/-- **[BDS02, Theorem 1], p. 1559**, the potential, for polynomials: every `Cl_{0,n}`-valued
harmonic polynomial `U` in `n + 1 ≥ 2` variables is `∂₀H` for a harmonic `H` with `D̄H` monogenic. -/
theorem theorem_1 {n : ℕ} (hn : 1 ≤ n) {U : CKPolynomial n} (hU : ckLaplacian U = 0) :
    ∃ H : CKPolynomial n,
      ckLaplacian H = 0 ∧ ckTimeDerivative H = U ∧ ckDirac (ckConjugateDirac H) = 0 := sorry

/-- **[BDS02, Theorem 1 (ii)–(iii)], p. 1559**, for polynomials: a harmonic polynomial `U` has a
harmonic conjugate `V`, solving (7), with `U + V` monogenic. -/
theorem theorem_1_conjugate {n : ℕ} (hn : 1 ≤ n) {U : CKPolynomial n} (hU : ckLaplacian U = 0) :
    ∃ V : CKPolynomial n,
      ckLaplacian V = 0 ∧ ckTimeDerivative V + ckSpatialDirac U = 0 ∧
        ckSpatialDirac V + ckTimeDerivative U = 0 ∧ ckDirac (U + V) = 0 := sorry

/-- **[BDS02, Theorem 1 (ii)–(iii)], p. 1559**, for smooth `U`: on an open `Ω` normal in the
`x₀`-direction with `x₀* = 0`, a harmonic `U` has a harmonic conjugate `V`, solving (7), with
`U + V` monogenic. -/
theorem theorem_1_smooth {n : ℕ} (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {U : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      HarmonicOnNhd (ckCoordinates V ∘ ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω) ∧
      SmoothCKMonogenicOnNhd (fun p => U p + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0 := sorry

/-- **[BDS02, Theorem 1 (i)], p. 1559**: let `Ω` be open and normal w.r.t. the `e₀`-direction, `U`
an `R_{0,m}`-valued harmonic function in `Ω` and `h` with `Δₓh(x) = ∂_{x₀}U(x₀*, x)` in `Ω̃`; then
`H(x₀, x) = ∫_{x₀*}^{x₀} U(t, x) dt − h(x)` is `R_{0,m}`-valued and harmonic in `Ω`. -/
theorem theorem_1_i {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x)) :
    HarmonicOnNhd (ckCoordinates (fun p => (euclideanCliffordCoordinateEquiv m).symm
        (∫ t in x₀s..p.1, ckCoordinates U (t, p.2)) - h p.2) ∘ ckSpaceEquiv m)
      (ckSpaceEquiv m ⁻¹' Ω) := sorry

/-- **[BDS02, Theorem 1 (ii)], p. 1559**: in the setting of (i), `V(x₀, x) = −∂ₓH(x₀, x)` is
conjugate harmonic to `U` in `Ω`: harmonic, and solving (7). -/
theorem theorem_1_ii {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x)) :
    HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun q =>
        (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
          h q.2) p) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
      ∀ p ∈ Ω,
        smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) p + smoothCKSpatialDirac U p = 0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p) p + smoothCKTimeDerivative U p = 0 := sorry

/-- **[BDS02, Theorem 1 (iii)], p. 1559**: in the setting of (i),
`F(x₀, x) = U(x₀, x) + e̅₀V(x₀, x) = ∂ₓe̅₀H(x₀, x)` is monogenic in `Ω`; in the CK model,
`U + V = ∂₀H − ∂ₓH`. -/
theorem theorem_1_iii {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x)) :
    SmoothCKMonogenicOnNhd (fun p => U p + -smoothCKSpatialDirac (fun q =>
        (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
          h q.2) p) Ω ∧
      ∀ p ∈ Ω, U p + -smoothCKSpatialDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p =
        smoothCKConjugateDirac (fun q =>
          (euclideanCliffordCoordinateEquiv m).symm (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) -
            h q.2) p := sorry

/-- **[BDS02, p. 1558]**, after (7): two conjugates `V`, `V'` of the same `U` differ by `W = V − V'`
with `∂₀W = 0` and `∂ₓW = 0`. -/
theorem conjugate_unique {n : ℕ} {U V V' : ℝ × EuclideanPoint n → EuclideanCliffordAlgebra n}
    {p : ℝ × EuclideanPoint n} (hV : DifferentiableAt ℝ (ckCoordinates V) p)
    (hV' : DifferentiableAt ℝ (ckCoordinates V') p)
    (h₁ : smoothCKTimeDerivative V p + smoothCKSpatialDirac U p = 0)
    (h₁' : smoothCKTimeDerivative V' p + smoothCKSpatialDirac U p = 0)
    (h₂ : smoothCKSpatialDirac V p + smoothCKTimeDerivative U p = 0)
    (h₂' : smoothCKSpatialDirac V' p + smoothCKTimeDerivative U p = 0) :
    smoothCKTimeDerivative (fun q => V q - V' q) p = 0 ∧
      smoothCKSpatialDirac (fun q => V q - V' q) p = 0 := sorry

/-- **[BDS02, Corollary 1], p. 1560**: a real harmonic `u` on `Ω` normal in the `x₀`-direction has a
vector-valued conjugate `V`, solving (7) with `U = u`, with `u + V` monogenic. -/
theorem corollary_1 {n : ℕ} (hn : 2 ≤ n + 1) {Ω : Set (ℝ × EuclideanPoint (n + 1))}
    (hΩ : IsOpen Ω) (hseg : ∀ p ∈ Ω, ∀ s ∈ uIcc (0 : ℝ) p.1, (s, p.2) ∈ Ω)
    {u : ℝ × EuclideanPoint (n + 1) → ℝ}
    (hu : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1))) ∘
      ckSpaceEquiv (n + 1)) (ckSpaceEquiv (n + 1) ⁻¹' Ω)) :
    ∃ V : ℝ × EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
      (∀ p ∈ Ω, ∀ s : Finset (Fin (n + 1)), s.card ≠ 1 →
        euclideanCliffordCoordinateEquiv (n + 1) (V p) s = 0) ∧
      SmoothCKMonogenicOnNhd (fun p => u p • (1 : EuclideanCliffordAlgebra (n + 1)) + V p) Ω ∧
      ∀ p ∈ Ω, smoothCKTimeDerivative V p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 ∧
        smoothCKSpatialDirac V p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra (n + 1))) p = 0 := sorry

/-- **[BDS02, Corollary 1], p. 1560**: let `Ω` be open and normal w.r.t. the `e₀`-direction, `U` a
real-valued harmonic function in `Ω` and `h` a real `C^∞` function with
`Δₓh(x) = ∂_{x₀}U(x₀*, x)` in `Ω̃`; then (i) `H(x₀, x) = ∫_{x₀*}^{x₀} U(t, x) dt − h(x)` is a
real-valued harmonic function in `Ω`, (ii) `V = −∂ₓH` is an `ℝ^{0,m}`-valued (vector-valued)
harmonic function in `Ω` conjugate to `U`, and (iii) `F = ∂ₓe̅₀H` is monogenic in `Ω`. -/
theorem corollary_1_potential {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {u : ℝ × EuclideanPoint m → ℝ}
    (hu : HarmonicOnNhd (ckCoordinates (fun p => u p • (1 : EuclideanCliffordAlgebra m)) ∘
      ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → ℝ} (hh : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian (fun y => h y • (1 : EuclideanCliffordAlgebra m)) x =
      smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra m)) (x₀s, x)) :
    HarmonicOnNhd (ckCoordinates (fun p => ((∫ t in x₀s..p.1, u (t, p.2)) - h p.2) •
        (1 : EuclideanCliffordAlgebra m)) ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
    (∀ p ∈ Ω, ∀ s : Finset (Fin m), s.card ≠ 1 →
      euclideanCliffordCoordinateEquiv m (-smoothCKSpatialDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) s = 0) ∧
    HarmonicOnNhd (ckCoordinates (fun p => -smoothCKSpatialDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) ∘
      ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω) ∧
    (∀ p ∈ Ω,
      smoothCKTimeDerivative (fun p => -smoothCKSpatialDirac (fun q =>
          ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKSpatialDirac (fun q => u q • (1 : EuclideanCliffordAlgebra m)) p = 0 ∧
        smoothCKSpatialDirac (fun p => -smoothCKSpatialDirac (fun q =>
          ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m)) p) p +
          smoothCKTimeDerivative (fun q => u q • (1 : EuclideanCliffordAlgebra m)) p = 0) ∧
    SmoothCKMonogenicOnNhd (smoothCKConjugateDirac (fun q =>
        ((∫ t in x₀s..q.1, u (t, q.2)) - h q.2) • (1 : EuclideanCliffordAlgebra m))) Ω := sorry

/-! ### Remark 5: the Stein–Weiss reading -/

/-- **[BDS02, Remark 5 (1)], p. 1561**: for `F = U + e̅₀V`, `U` real and `V = ∑ⱼ eⱼVⱼ`
vector-valued (in the CK model the paravector `U + ∑ⱼ eⱼVⱼ`), the monogenicity of `F` at `p` means
that `F* = (U, −V₁, …, −Vₘ)` is a system of conjugate harmonic functions in the sense of
Stein–Weiss: `div F* = 0` and `curl F* = 0` there. -/
theorem remark_5_i {n : ℕ} {f : Option (Fin n) → ℝ × EuclideanPoint n → ℝ}
    {p : ℝ × EuclideanPoint n} (hf : ∀ v, DifferentiableAt ℝ (f v) p) :
    smoothCKDirac (smoothCKParavector f) p = 0 ↔
      ∑ v, fderiv ℝ (steinWeissField f v) p (ckDirection v) = 0 ∧
        ∀ v w, fderiv ℝ (steinWeissField f w) p (ckDirection v) =
          fderiv ℝ (steinWeissField f v) p (ckDirection w) := sorry

/-- **[BDS02, Remark 5 (2)], p. 1561**: with `U`, `H`, `V` as in Theorem 1, `U = ∂_{x₀}H` and
`V = −∂ₓH = ∑ⱼ eⱼ(−∂_{xⱼ}H)`, and `F* = grad H = ∑_A (grad H_A)e_A` satisfies `div F* = 0` and
`curl F* = 0` in `Ω`; `U + e̅₀V` is `∂ₓe̅₀H` (in the CK model `U + V = D̄H`). -/
theorem remark_5_ii {m : ℕ} (hm : 1 ≤ m) {Ω : Set (ℝ × EuclideanPoint m)} (hΩ : IsOpen Ω)
    {x₀s : ℝ} (hnormal : ∀ x ∈ Prod.snd '' Ω, IsPreconnected {t : ℝ | (t, x) ∈ Ω} ∧ (x₀s, x) ∈ Ω)
    {U : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hU : HarmonicOnNhd (ckCoordinates U ∘ ckSpaceEquiv m) (ckSpaceEquiv m ⁻¹' Ω))
    {h : EuclideanPoint m → EuclideanCliffordAlgebra m} (hh : CliffordSmoothOn h (Prod.snd '' Ω))
    (hΔ : ∀ x ∈ Prod.snd '' Ω, smoothLaplacian h x = smoothCKTimeDerivative U (x₀s, x))
    {H : ℝ × EuclideanPoint m → EuclideanCliffordAlgebra m}
    (hH : H = fun q => (euclideanCliffordCoordinateEquiv m).symm
      (∫ t in x₀s..q.1, ckCoordinates U (t, q.2)) - h q.2) :
    (∀ v, ContDiffOn ℝ ∞ (ckCoordinates (ckDirDeriv H (ckDirection v))) Ω) ∧
      (∀ p ∈ Ω, ∑ v, ckDirDeriv (ckDirDeriv H (ckDirection v)) (ckDirection v) p = 0) ∧
      (∀ p ∈ Ω, ∀ v w, ckDirDeriv (ckDirDeriv H (ckDirection v)) (ckDirection w) p =
        ckDirDeriv (ckDirDeriv H (ckDirection w)) (ckDirection v) p) ∧
      ∀ p ∈ Ω, U p = ckDirDeriv H (ckDirection none) p ∧
        -smoothCKSpatialDirac H p = -∑ j, CliffordAlgebra.ι (euclideanQuadraticForm m)
          (standardBasisVector j) * ckDirDeriv H (ckDirection (some j)) p ∧
        U p + -smoothCKSpatialDirac H p = smoothCKConjugateDirac H p := sorry

/-! ### Errata: the printed forms that fail -/

/-- **[BDS02, after Definition 2], p. 1558**, as printed: "open convex regions in `R^{m+1}`" are
normal w.r.t. the `e₀`-direction fails for `m = 1`: an open convex `Ω ⊆ ℝ²` has no `x₀*` such that
for all `x ∈ Ω̃` the intersection `Ω ∩ {te₀ + x}` is not empty, is connected and contains
`x₀*e₀ + x`. -/
theorem after_definition_2_printed :
    ∃ Ω : Set (ℝ × EuclideanPoint 1), IsOpen Ω ∧ Convex ℝ Ω ∧ Ω.Nonempty ∧
      ¬ ∃ t₀ : ℝ, ∀ x ∈ Prod.snd '' Ω, {t | (t, x) ∈ Ω}.Nonempty ∧
        IsConnected {t | (t, x) ∈ Ω} ∧ (t₀, x) ∈ Ω := sorry

end CliffordAnalysis.Comparator.BDS02
