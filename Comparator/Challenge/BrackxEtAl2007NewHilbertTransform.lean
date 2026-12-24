/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.HalfSpaceCauchyJ
public import CliffordAnalysis.Hermitian.HalfSpaceHilbertKernel

/-!
# The comparator challenge: [BDKDeSDeSS07]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2007NewHilbertTransform.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MeasureTheory ClassicalAnalysis ClassicalAnalysis.AnticommInvolutions Filter Topology

open scoped ComplexInnerProductSpace ContDiff

namespace CliffordAnalysis.Comparator.BDKDeSDeSS07

variable {n : ℕ}

/-- **[BDKDeSDeSS07, Proposition 3.1], p. 6**: `H_X`, `H_X|` are bounded (norm preserving),
`H_X² = H_X|² = 1`, self-adjoint, and preserve the inner product. -/
theorem proposition_3_1 (hn : 0 < n)
    (f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (‖hilbertXL2 n f‖ = ‖f‖ ∧ ‖hilbertXJL2 n f‖ = ‖f‖) ∧
      (hilbertXL2 n (hilbertXL2 n f) = f ∧ hilbertXJL2 n (hilbertXJL2 n f) = f) ∧
      (⟪hilbertXL2 n f, g⟫ = ⟪f, hilbertXL2 n g⟫ ∧ ⟪hilbertXJL2 n f, g⟫ = ⟪f, hilbertXJL2 n g⟫) ∧
      ⟪hilbertXL2 n f, hilbertXL2 n g⟫ = ⟪f, g⟫ ∧ ⟪hilbertXJL2 n f, hilbertXJL2 n g⟫ = ⟪f, g⟫ := sorry

/-- **[BDKDeSDeSS07, Proposition 3.2], p. 6**: `f ∈ H²(ℝ^{2n})` iff `H_X f = f`, `f ∈ H²(ℝ^{2n})^⊥`
iff `H_X f = −f`, and ("similar observations") `f ∈ H|²(ℝ^{2n})` iff `H_X| f = f`,
`f ∈ H|²(ℝ^{2n})^⊥` iff `H_X| f = −f`; `ℙ[H_X f] = ℙ[f]`. -/
theorem proposition_3_2 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (f ∈ euclideanHardyL2 (n + n) ↔ hilbertXL2 n f = f) ∧
      (f ∈ (euclideanHardyL2 (n + n))ᗮ ↔ hilbertXL2 n f = -f) ∧
      (f ∈ hardyJL2 n ↔ hilbertXJL2 n f = f) ∧
      ((∀ g ∈ hardyJL2 n, ⟪g, f⟫ = 0) ↔ hilbertXJL2 n f = -f) ∧
      pPlus (hilbertXL2 n) (hilbertXL2 n f) = pPlus (hilbertXL2 n) f := sorry

/-- **[BDKDeSDeSS07, Proposition 4.1], p. 7**: `H_Z² = H_{Z†}² = 0`, `H_Z* = −H_{Z†}` for the
Hermitian inner product, `H_ZH_{Z†} + H_{Z†}H_Z = −1`,
`H_ZH_{Z†} − H_{Z†}H_Z = ½(iH_XH_X| − iH_X|H_X)`. -/
theorem proposition_4_1 (hn : 0 < n)
    (f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    hZOp U V (hZOp U V f) = 0 ∧ hZdOp U V (hZdOp U V f) = 0 ∧ ⟪hZOp U V f, g⟫ = ⟪f, -hZdOp U V g⟫ ∧
      hZOp U V (hZdOp U V f) + hZdOp U V (hZOp U V f) = -f ∧
      hZOp U V (hZdOp U V f) - hZdOp U V (hZOp U V f) =
        (1 / 2 : ℂ) • (Complex.I • U (V f) - Complex.I • V (U f))) := sorry

/-- **[BDKDeSDeSS07, Lemma 5.1], p. 7, and (5.1), p. 8**: `H_X`, `H_X|` anticommute, and
`K = iH_XH_X| = −iH_X|H_X`. -/
theorem lemma_5_1 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    hilbertXL2 n (hilbertXJL2 n f) + hilbertXJL2 n (hilbertXL2 n f) = 0 ∧
      kOp (hilbertXL2 n) (hilbertXJL2 n) f = Complex.I • hilbertXL2 n (hilbertXJL2 n f) ∧
      kOp (hilbertXL2 n) (hilbertXJL2 n) f = -(Complex.I • hilbertXJL2 n (hilbertXL2 n f)) := sorry

/-- **[BDKDeSDeSS07, p. 8], the kernel of `𝒦`, corrected**: `𝒦[f] = K ∗ f` with
`K(X̲) = i(n−1)!/πⁿ Pv(n X̲X̲|/|X̲|^{2n+2} + ∑ⱼeⱼe_{n+j}/|X̲|^{2n}) + (i/n)∑ⱼeⱼe_{n+j} δ`: for
`f(x) = φ(x)w`, almost everywhere the truncated integrals of the printed kernel tend to
`𝒦[f] − (i/n)∑ⱼeⱼe_{n+j} f`. -/
theorem kernel_formula (hn : 0 < n) {φ : EuclideanPoint (n + n) → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (w : CliffordC (n + n)) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin (n + n)), Tendsto (fun ε : ℝ => kConst n •
        ∫ u in {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
          cliffordLift (n + n) (Algebra.lmul ℝ _ (kernelPrinted n u))
            (((φ (euclideanSpaceEquiv (n + n) y - u) : ℝ) : ℂ) • w)) (𝓝[>] 0)
      (𝓝 ((kOp (hilbertXL2 n) (hilbertXJL2 n) ((testClifford hφ hcs w).toLp 2) :
          EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y -
        (Complex.I / n) • cliffordLift (n + n) (Algebra.lmul ℝ _ (hermE n))
          (((φ (euclideanSpaceEquiv (n + n) y) : ℝ) : ℂ) • w))) := sorry

/-- **[BDKDeSDeSS07, Proposition 5.1], p. 8**: `K` is bounded (norm preserving), `K² = 1`,
self-adjoint, preserves the inner product, has the Fourier symbol `i ξ̲|ξ̲/|ξ|²`, and anticommutes
with `H_X` and `H_X|`. -/
theorem proposition_5_1 (hn : 0 < n)
    (f g : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let K := kOp (hilbertXL2 n) (hilbertXJL2 n)
    ‖K f‖ = ‖f‖ ∧ K (K f) = f ∧ ⟪K f, g⟫ = ⟪f, K g⟫ ∧ ⟪K f, K g⟫ = ⟪f, g⟫ ∧
      (K f = opFourierMultiplierL2
        (fun ξ => Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ))) f ∧
        ∀ ξ : EuclideanSpace ℝ (Fin (n + n)), ξ ≠ 0 → ∀ w,
          (Complex.I • (hilbertSymbol (n + n) ξ * hilbertSymbol (n + n) (jRotVec ξ))) w =
            (Complex.I * (((‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)) • cliffordLift (n + n)
              (lmulι (n + n) (spatialVec (jRotVec ξ)) * lmulι (n + n) (spatialVec ξ)) w) ∧
      hilbertXL2 n (K f) = -K (hilbertXL2 n f) ∧ hilbertXJL2 n (K f) = -K (hilbertXJL2 n f)) := sorry

/-- **[BDKDeSDeSS07, Corollary 5.1], p. 8**: `H²(ℝ^{2n}) ∩ H|²(ℝ^{2n}) = {0}`. -/
theorem corollary_5_1 (hn : 0 < n) :
    (euclideanHardyL2 (n + n) : Set (Lp (CliffordC (n + n)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))))) ∩ hardyJL2 n = {0} := sorry

/-- **[BDKDeSDeSS07, Corollary 5.2], p. 9**, and the decomposition after it: `½(1 ± K)` are
projections, `½(1 + K)½(1 − K) = ½(1 − K)½(1 + K) = 0`, `f = ½(1 + K)f + ½(1 − K)f` with orthogonal
parts. -/
theorem corollary_5_2 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let K := kOp (hilbertXL2 n) (hilbertXJL2 n)
    pPlus K (pPlus K f) = pPlus K f ∧ pMinus K (pMinus K f) = pMinus K f ∧
      (pPlus K (pMinus K f) = 0 ∧ pMinus K (pPlus K f) = 0) ∧
      (f = pPlus K f + pMinus K f ∧ ⟪pPlus K f, pMinus K f⟫ = 0)) := sorry

/-- **[BDKDeSDeSS07, Proposition 5.2], p. 9**: `f ∈ K²` iff `Kf = f`; `f ∈ (K²)^⊥` iff `Kf = −f`;
`f ∈ H²` iff `Kf = −iH_X|f`; `f ∈ (H²)^⊥` iff `Kf = iH_X|f`; `f ∈ H|²` iff `Kf = iH_Xf`;
`f ∈ (H|²)^⊥` iff `Kf = −iH_Xf`. -/
theorem proposition_5_2 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    (f ∈ rangeOp (pPlus (kOp U V)) ↔ kOp U V f = f) ∧
      (f ∈ rangeOp (pMinus (kOp U V)) ↔ kOp U V f = -f) ∧
      (f ∈ euclideanHardyL2 (n + n) ↔ kOp U V f = -(Complex.I • V f)) ∧
      (f ∈ (euclideanHardyL2 (n + n))ᗮ ↔ kOp U V f = Complex.I • V f) ∧
      (f ∈ hardyJL2 n ↔ kOp U V f = Complex.I • U f) ∧
      ((∀ g ∈ hardyJL2 n, ⟪g, f⟫ = 0) ↔ kOp U V f = -(Complex.I • U f))) := sorry

/-- **[BDKDeSDeSS07, Proposition 5.3], p. 9**: `½(1 + K) = −H_{Z†}H_Z`, `½(1 − K) = −H_ZH_{Z†}`,
`H_ZH_{Z†} − H_{Z†}H_Z = K`. -/
theorem proposition_5_3 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    pPlus (kOp U V) f = -hZdOp U V (hZOp U V f) ∧ pMinus (kOp U V) f = -hZOp U V (hZdOp U V f) ∧
      hZOp U V (hZdOp U V f) - hZdOp U V (hZOp U V f) = kOp U V f) := sorry

/-- **[BDKDeSDeSS07, Proposition 5.4], p. 10**: `ker H_{Z†} = K²`, `ker H_Z = (K²)^⊥`. -/
theorem proposition_5_4 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    (hZdOp U V f = 0 ↔ f ∈ rangeOp (pPlus (kOp U V))) ∧
      (hZOp U V f = 0 ↔ f ∈ rangeOp (pMinus (kOp U V)))) := sorry

/-- **[BDKDeSDeSS07, Theorem 5.1], p. 10**: `f ∈ K²` iff `Kf = f` iff `H_{Z†}f = 0` iff
`H_Zf = H_Xf = iH_X|f`; `f ∈ (K²)^⊥` iff `Kf = −f` iff `H_Zf = 0` iff
`H_{Z†}f = −H_Xf = iH_X|f`. -/
theorem theorem_5_1 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    ((f ∈ rangeOp (pPlus (kOp U V)) ↔ kOp U V f = f) ∧ (kOp U V f = f ↔ hZdOp U V f = 0) ∧
      (kOp U V f = f ↔ hZOp U V f = U f ∧ U f = Complex.I • V f)) ∧
    ((f ∈ rangeOp (pMinus (kOp U V)) ↔ kOp U V f = -f) ∧ (kOp U V f = -f ↔ hZOp U V f = 0) ∧
      (kOp U V f = -f ↔ hZdOp U V f = -U f ∧ -U f = Complex.I • V f))) := sorry

/-- **[BDKDeSDeSS07, Corollary 5.3], p. 10**: `k ∈ K²` iff `H_Xk ∈ (K²)^⊥` iff `H_X|k ∈ (K²)^⊥`;
`ℓ ∈ (K²)^⊥` iff `H_Xℓ ∈ K²` iff `H_X|ℓ ∈ K²`. -/
theorem corollary_5_3 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    (f ∈ rangeOp (pPlus (kOp U V)) ↔ U f ∈ rangeOp (pMinus (kOp U V))) ∧
      (f ∈ rangeOp (pPlus (kOp U V)) ↔ V f ∈ rangeOp (pMinus (kOp U V))) ∧
      (f ∈ rangeOp (pMinus (kOp U V)) ↔ U f ∈ rangeOp (pPlus (kOp U V))) ∧
      (f ∈ rangeOp (pMinus (kOp U V)) ↔ V f ∈ rangeOp (pPlus (kOp U V)))) := sorry

/-- **[BDKDeSDeSS07, (5.2)–(5.5)], pp. 11–12**: `f = h_k + g_k + h_ℓ + g_ℓ` with
`h_k = ½(1 + K)½(1 + H_X)f`, …, `H_Xf`, `Kf`, `H_XKf = iH_X|f` in these parts, the action of
`H_X` and `K` on them, `H_Zf = h_ℓ − g_ℓ`, `H_{Z†}f = g_k − h_k`, and the parts as
`¼(1 ± H_X ± K ∓ H_XK)f`. -/
theorem equation_5_2 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    let hk := pPlus (kOp U V) (pPlus U f); let gk := pPlus (kOp U V) (pMinus U f)
    let hl := pMinus (kOp U V) (pPlus U f); let gl := pMinus (kOp U V) (pMinus U f)
    f = hk + gk + hl + gl ∧ U f = hk - gk + hl - gl ∧ kOp U V f = hk + gk - hl - gl ∧
      U (kOp U V f) = Complex.I • V f ∧ Complex.I • V f = -hk + gk + hl - gl ∧
      U hk = hl ∧ U gk = -gl ∧ U hl = hk ∧ U gl = -gk ∧
      kOp U V hk = hk ∧ kOp U V gk = gk ∧ kOp U V hl = -hl ∧ kOp U V gl = -gl ∧
      hZOp U V f = hl - gl ∧ hZdOp U V f = gk - hk ∧
      hk = (1 / 4 : ℂ) • (f + U f + kOp U V f - U (kOp U V f)) ∧
      gk = (1 / 4 : ℂ) • (f - U f + kOp U V f + U (kOp U V f)) ∧
      hl = (1 / 4 : ℂ) • (f + U f - kOp U V f + U (kOp U V f)) ∧
      gl = (1 / 4 : ℂ) • (f - U f - kOp U V f - U (kOp U V f))) := sorry

/-- **[BDKDeSDeSS07, (5.6)–(5.9)], p. 12**: the second matching `f = k_h + k_g + ℓ_h + ℓ_g`,
`k_h = ½(1 + H_X)½(1 + K)f`, …, with `H_Zf = k_h − k_g`, `H_{Z†}f = ℓ_g − ℓ_h`. -/
theorem equation_5_6 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    let kh := pPlus U (pPlus (kOp U V) f); let kg := pMinus U (pPlus (kOp U V) f)
    let lh := pPlus U (pMinus (kOp U V) f); let lg := pMinus U (pMinus (kOp U V) f)
    f = kh + kg + lh + lg ∧ U f = kh - kg + lh - lg ∧ kOp U V f = kh + kg - lh - lg ∧
      Complex.I • V f = kh - kg - lh + lg ∧
      U kh = kh ∧ U kg = -kg ∧ U lh = lh ∧ U lg = -lg ∧
      kOp U V kh = kg ∧ kOp U V kg = kh ∧ kOp U V lh = -lg ∧ kOp U V lg = -lh ∧
      hZOp U V f = kh - kg ∧ hZdOp U V f = lg - lh ∧
      kh = (1 / 4 : ℂ) • (f + U f + kOp U V f + U (kOp U V f)) ∧
      kg = (1 / 4 : ℂ) • (f - U f + kOp U V f - U (kOp U V f)) ∧
      lh = (1 / 4 : ℂ) • (f + U f - kOp U V f - U (kOp U V f)) ∧
      lg = (1 / 4 : ℂ) • (f - U f - kOp U V f + U (kOp U V f))) := sorry

/-- **[BDKDeSDeSS07, §6], pp. 13–14**: `H_X[e₀f] = −e₀H_X[f]`, `H_X|[e₀f] = −e₀H_X|[f]`, so `T_{e₀}`
maps `H²(ℝ^{2n})` and its complement into each other, the analytic signal `A = f + H_Xf` lies in
`H²(ℝ^{2n})` and `T_{e₀}A` in its complement, while `K[e₀f] = e₀K[f]` (`e₀` read as `ē₀ = −e₀`). -/
theorem section_6 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    let T := cliffordL2 (n + n) (conjGenZeroOp (n + n))
    (U (T f) = -T (U f) ∧ V (T f) = -T (V f)) ∧
      (kOp U V (T f) = T (kOp U V f) ∧ (U f = f → U (T f) = -T f) ∧ (U f = -f → U (T f) = T f) ∧
        U (f + U f) = f + U f ∧ U (T (f + U f)) = -T (f + U f))) := sorry

/-- **[BDKDeSDeSS07, (7.2)], p. 14, and the Hardy projections of §7, pp. 14–15**: `𝒞[f]` has the
non-tangential limits `𝒞^±[f] = ±½f + ½H_X[f]` from above and below, `𝒞|[f]` the limits
`𝒞|^±[f] = ±½f + ½H_X|[f]`, almost everywhere; `𝒞⁺ = ℙ`, `𝒞⁻ = −ℙ^⊥`, `𝒞|⁺ = ℙ|`, `𝒞|⁻ = −ℙ|^⊥`. -/
theorem equation_7_2 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    ((∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 (n + n) f) (coneHS y α)
      (𝓝 (((pPlus (hilbertXL2 n) f : Lp (CliffordC (n + n)) 2 volume) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y))) ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyTransformL2 (n + n) f) (coneLowerHS y α)
        (𝓝 ((((pPlus (hilbertXL2 n) - 1) f : Lp (CliffordC (n + n)) 2 volume) :
          EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y))) ∧
    ((∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n f) (coneHS y α)
      (𝓝 (((pPlus (hilbertXJL2 n) f : Lp (CliffordC (n + n)) 2 volume) :
        EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y))) ∧
      ∀ᵐ y, ∀ α, 0 < α → Tendsto (cauchyJTransformL2 n f) (coneLowerHS y α)
        (𝓝 ((((pPlus (hilbertXJL2 n) - 1) f : Lp (CliffordC (n + n)) 2 volume) :
          EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y))) ∧
    ((euclideanHardyL2 (n + n)).starProjection f = pPlus (hilbertXL2 n) f ∧
      (euclideanHardyL2 (n + n))ᗮ.starProjection f = -((pPlus (hilbertXL2 n) - 1) f) ∧
      hardyJL2 n = (eigenSpace (hilbertXJL2 n) 1 : Set (Lp (CliffordC (n + n)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin (n + n)))))) ∧
      (eigenSpace (hilbertXJL2 n) 1).starProjection f = pPlus (hilbertXJL2 n) f ∧
      (eigenSpace (hilbertXJL2 n) 1)ᗮ.starProjection f = -((pPlus (hilbertXJL2 n) - 1) f)) := sorry

/-- **[BDKDeSDeSS07, §7], pp. 14–15, the Cauchy integral `𝒞|`**: `𝒞|[f]` is `∂|`-monogenic in
`ℝ^{2n+1} ∖ ℝ^{2n}` and lies in `H|²(ℝ^{2n+1}_+)`; every `F ∈ H|²(ℝ^{2n+1}_+)` is `𝒞|` of its
non-tangential boundary value, an element of `H|²(ℝ^{2n})`. -/
theorem section_7_cauchyJ (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    IsMonogenicJHS n (cauchyJTransformL2 n f) {q | q.2 ≠ 0} ∧
      IsHardyJUpperHS n (cauchyJTransformL2 n f) ∧
      ∀ F : EuclideanSpace ℝ (Fin (n + n)) × ℝ → CliffordC (n + n), IsHardyJUpperHS n F →
        ∃ g ∈ hardyJL2 n, (∀ q : EuclideanSpace ℝ (Fin (n + n)) × ℝ, 0 < q.2 →
          F q = cauchyJTransformL2 n g q) ∧
        ∀ᵐ y, ∀ α, 0 < α → Tendsto F (coneHS y α)
          (𝓝 ((g : EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y)) := sorry

/-- **[BDKDeSDeSS07, Proposition 7.1], p. 15**: `½K = [𝒞⁺, i𝒞|⁺] = [𝒞⁻, i𝒞|⁻]`, for the Hardy
projections `𝒞⁺ = ½(1 + H_X)`, `𝒞⁻ = 𝒞⁺ − 1`, `𝒞|^±` likewise (`equation_7_2`). -/
theorem proposition_7_1 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    (1 / 2 : ℂ) • kOp U V f = pPlus U (Complex.I • pPlus V f) - Complex.I • pPlus V (pPlus U f) ∧
    (1 / 2 : ℂ) • kOp U V f = (pPlus U - 1) (Complex.I • (pPlus V - 1) f) -
      Complex.I • (pPlus V - 1) ((pPlus U - 1) f)) := sorry

/-- **[BDKDeSDeSS07, Proposition 7.2], p. 15**: `(𝒞⁺ + i𝒞|⁺)[f] = ((1 + i)/2)f + H_Z[f]`,
`(𝒞⁺ − i𝒞|⁺)[f] = ((1 − i)/2)f − H_{Z†}[f]`, `(𝒞⁻ + i𝒞|⁻)[f] = −((1 + i)/2)f + H_Z[f]`,
`(𝒞⁻ − i𝒞|⁻)[f] = −((1 − i)/2)f − H_{Z†}[f]`. -/
theorem proposition_7_2 (hn : 0 < n)
    (f : Lp (CliffordC (n + n)) 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + n))))) :
    (let U := hilbertXL2 n; let V := hilbertXJL2 n
    pPlus U f + Complex.I • pPlus V f = ((1 + Complex.I) / 2) • f + hZOp U V f ∧
    pPlus U f - Complex.I • pPlus V f = ((1 - Complex.I) / 2) • f - hZdOp U V f ∧
    (pPlus U - 1) f + Complex.I • (pPlus V - 1) f = -(((1 + Complex.I) / 2) • f) + hZOp U V f ∧
    (pPlus U - 1) f - Complex.I • (pPlus V - 1) f = -(((1 - Complex.I) / 2) • f) - hZdOp U V f) := sorry

/-! ## Errata -/

/-- **[BDKDeSDeSS07, p. 8], the kernel of `𝒦` as printed, fails**: with the printed
`K(X̲) = i(n−1)!/πⁿ Pv(n X̲X̲|/|X̲|^{2n+2} + ∑ⱼeⱼe_{n+j}/|X̲|^{2n})`, `𝒦[f] = K ∗ f` does not hold for
every test function (`kernel_formula`: the point mass `(i/n)∑ⱼeⱼe_{n+j} δ` is missing). -/
theorem kernel_formula_printed (hn : 0 < n) :
    ¬ ∀ (φ : EuclideanPoint (n + n) → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
      (w : CliffordC (n + n)), ∀ᵐ y : EuclideanSpace ℝ (Fin (n + n)), Tendsto (fun ε : ℝ =>
        kConst n • ∫ u in {u : EuclideanPoint (n + n) | ε < euclideanNorm u},
          cliffordLift (n + n) (Algebra.lmul ℝ _ (kernelPrinted n u))
            (((φ (euclideanSpaceEquiv (n + n) y - u) : ℝ) : ℂ) • w)) (𝓝[>] 0)
        (𝓝 ((kOp (hilbertXL2 n) (hilbertXJL2 n) ((testClifford hφ hcs w).toLp 2) :
          EuclideanSpace ℝ (Fin (n + n)) → CliffordC (n + n)) y)) := sorry

end CliffordAnalysis.Comparator.BDKDeSDeSS07
