/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Ball.HodgeDeRhamOrthogonality
public import CliffordAnalysis.Euclidean.PinInvariantSubspace
public import CliffordAnalysis.Spherical.SphericalHarmonicBranchingL2
public import CliffordAnalysis.Hermitian.HolomorphicBergmanDisc
public import CliffordAnalysis.Hermitian.SpinorL2Orthogonality

/-!
# The comparator challenge: [BDeSL12]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2012BranchingMonogenicPolynomials.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial ClassicalAnalysis TensorProduct

namespace CliffordAnalysis.Comparator.BDeSL12

/-! ## Introduction: holomorphic functions on the disc (p. 304) -/

/-- **[BDeSL12, p. 304]**: a holomorphic `f` on the unit disc is the sum of its Taylor series
`f(z) = ∑ f^{(k)}(0)/k! zᵏ`. -/
theorem introduction_taylor {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ => iteratedDeriv k f 0 / (k.factorial : ℂ) * z ^ k) (f z) := sorry

/-- **[BDeSL12, p. 304]**: `(zᵏ)' = k z^{k−1}`. -/
theorem introduction_deriv (k : ℕ) (z : ℂ) : deriv (fun w : ℂ => w ^ k) z = k * z ^ (k - 1) := sorry

/-- **[BDeSL12, p. 304]**: the powers `zᵏ` (`z = x₁ + ix₂`) are orthogonal in `L²(𝔹₂)`. -/
theorem introduction_orthogonal {a b : ℕ} (hab : a ≠ b) :
    cpolyBallInner (planeForm false ^ a) (planeForm false ^ b) = 0 := sorry

/-- **[BDeSL12, p. 304]**: the powers `zᵏ` are complete among the holomorphic functions in
`L²(𝔹₂)`: a square-integrable holomorphic `G` orthogonal to every `zᵏ` vanishes almost everywhere. -/
theorem introduction_complete {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball 0 1))
    (hL2 : MeasureTheory.MemLp (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => G (discPt x)) 2
      (MeasureTheory.volume.restrict (Metric.ball 0 1)))
    (horth : ∀ k : ℕ, ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1,
      starRingEnd ℂ (discPt x ^ k) * G (discPt x) = 0) :
    (fun x : EuclideanSpace ℝ (Fin (1 + 1)) => G (discPt x)) =ᵐ[MeasureTheory.volume.restrict
      (Metric.ball 0 1)] 0 := sorry

/-! ## Spherical harmonics (p. 305) -/

/-- **[BDeSL12, (2)], p. 305**: the embedding factor `F^{(k−j)}_{m,j}` is the printed
`(j + 1)_{k−j}/(m − 2 + 2j)_{k−j} |x|^{k−j} C^{m/2+j−1}_{k−j}(x_m/|x|)` at every `x ≠ 0`, `m = n + 1`. -/
theorem equation_2 (n j s : ℕ) (y : Fin (n + 1) → ℝ) {r : ℝ} (hr : 0 < r)
    (hR : ∑ v, y v ^ 2 = r ^ 2) :
    MvPolynomial.eval y (harmonicEmbeddingFactor ℝ n j s) =
      (ascPochhammer ℝ s).eval ((j : ℝ) + 1) / (ascPochhammer ℝ s).eval ((n : ℝ) - 1 + 2 * j) *
        (r ^ s * (gegenbauerPolynomial (((n : ℝ) + 1) / 2 + j - 1) s).eval (y (Fin.last n) / r)) := sorry

/-- **[BDeSL12, (1)–(2)], p. 305**, the summands: `F^{(k−j)}_{m,j} H_j(ℝ^{m−1}) ⊆ H_k(ℝ^m)`. -/
theorem equation_1_summand {n j : ℕ} {h : MvPolynomial (Fin n) ℂ} (hh : h ∈ harmonicSubmodule ℂ n j)
    {k : ℕ} (hjk : j ≤ k) :
    harmonicEmbeddingFactor ℂ n j (k - j) * rename Fin.castSucc h ∈ harmonicSubmodule ℂ (n + 1) k := sorry

/-- **[BDeSL12, (1)], p. 305**: `H_k(ℝ^m) = ⨁_{j=0}^k F^{(k−j)}_{m,j} H_j(ℝ^{m−1})`, `m = n + 1 ≥ 3`:
the summands span `H_k(ℝ^m)` and are independent. -/
theorem equation_1 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ⨆ j : Fin (k + 1), branchingSummand ℂ n k j = harmonicSubmodule ℂ (n + 1) k ∧
      iSupIndep fun j : Fin (k + 1) => branchingSummand ℂ n k j := sorry

/-- **[BDeSL12, (1)], p. 305**: the decomposition is orthogonal in `L²(𝔹_m)`: summands with
`j ≠ j'` are orthogonal for `∫_{𝔹_m} \overline{P} Q`. -/
theorem equation_1_orthogonal {n k j j' : ℕ} (hn : 0 < n) (hjj : j ≠ j')
    {P Q : MvPolynomial (Fin (n + 1)) ℂ} (hP : P ∈ branchingSummand ℂ n k j)
    (hQ : Q ∈ branchingSummand ℂ n k j') : cpolyBallInner P Q = 0 := sorry

/-- **[BDeSL12, p. 305]**: for each `P ∈ H_k(ℝ^m)` there are `P_j ∈ H_j(ℝ^{m−1})` with
`P(x) = P_k(x̲) + F^{(1)}_{m,k−1}(x)P_{k−1}(x̲) + ⋯ + F^{(k)}_{m,0}(x)P_0(x̲)`, and `F^{(0)}_{m,k} = 1`. -/
theorem equation_1_expansion {n : ℕ} (hn : 2 ≤ n) {k : ℕ} {P : MvPolynomial (Fin (n + 1)) ℂ}
    (hP : P ∈ harmonicSubmodule ℂ (n + 1) k) :
    (∃ h : ℕ → MvPolynomial (Fin n) ℂ, (∀ j, h j ∈ harmonicSubmodule ℂ n j) ∧
      P = ∑ j ∈ Finset.range (k + 1), harmonicEmbeddingFactor ℂ n j (k - j) * rename Fin.castSucc (h j)) ∧
      harmonicEmbeddingFactor ℂ n k 0 = 1 := sorry

/-- **[BDeSL12, p. 305]**: the polynomials `(x₁ ∓ ix₂)^k`, `k ≥ 1`, form an orthogonal basis of
`H_k(ℝ²)` (`planeForm true = x₁ − ix₂`, `planeForm false = x₁ + ix₂`). -/
theorem equation_3_plane {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℂ ![planeForm true ^ k, planeForm false ^ k] ∧
      Submodule.span ℂ {planeForm true ^ k, planeForm false ^ k} = harmonicSubmodule ℂ 2 k ∧
      cpolyBallInner (planeForm true ^ k) (planeForm false ^ k) = 0 := sorry

/-- **[BDeSL12, (3)], p. 305**: the Gel'fand–Tsetlin polynomials `h_{k,μ}` of the patterns `μ` form a
basis of `H_k(ℝ^m)`, `m = n + 2`. -/
theorem equation_3 (n k : ℕ) :
    (∀ p : GTPattern n k, gtPoly p ∈ harmonicSubmodule ℂ (n + 2) k) ∧
      Submodule.span ℂ (Set.range (gtPoly (n := n) (k := k))) = harmonicSubmodule ℂ (n + 2) k ∧
      LinearIndependent ℂ (gtPoly (n := n) (k := k)) := sorry

/-- **[BDeSL12, (3)], p. 305**: the basis is orthogonal in `L²(𝔹_m)`. -/
theorem equation_3_orthogonal (n : ℕ) {k : ℕ} (p q : GTPattern n k) (h : p ≠ q) :
    cpolyBallInner (gtPoly p) (gtPoly q) = 0 := sorry

/-- **[BDeSL12, (3)], p. 305**, the printed product:
`h_{k,μ}(x) = (x₁ ∓ ix₂)^{k₂} ∏_{r=3}^m F^{(k_r−k_{r−1})}_{r,k_{r−1}}(x)`, each `F_r` a polynomial of
the first `r` coordinates (`p.row` = `(k₂, …, k_m)`, `p.sign` the sign). -/
theorem equation_3_product {n k : ℕ} (p : GTPattern n k) :
    gtPoly p = rename (Fin.castLE (Nat.le_add_left 2 n)) (planeForm p.sign ^ p.row 0) *
      ∏ r : Fin n, rename (Fin.castLE (Nat.add_le_add_right r.isLt 2))
        (harmonicEmbeddingFactor ℂ (r + 2) (p.row r.castSucc) (p.row r.succ - p.row r.castSucc)) := sorry

/-! ## Spherical monogenics (p. 305) -/

/-- **[BDeSL12, (5)], p. 305**: the embedding factor
`X^{(k−j)}_{m,j} = F^{(k−j)}_{m,j} + (j + 1)/(m + 2j − 1) F^{(k−j−1)}_{m,j+1} x̲ e_m`, `F^{(−1)} = 0`,
`m = n + 1`. -/
theorem equation_5 (n j s : ℕ) :
    monogenicEmbeddingFactor n j s =
      CliffordPolynomial.ofMvPolynomial (harmonicEmbeddingFactor ℝ n j s) +
        (((j : ℝ) + 1) / (n + 2 * j)) • (CliffordPolynomial.ofMvPolynomial
          (if s = 0 then 0 else harmonicEmbeddingFactor ℝ n (j + 1) (s - 1)) * lowerPositionLast n) := sorry

/-- **[BDeSL12, Theorem 1, (4)], p. 305**, the summands:
`X^{(k−j)}_{m,j} 𝓜_j(ℝ^{m−1}, 𝒞ℓ_m) ⊆ 𝓜_k(ℝ^m, 𝒞ℓ_m)` (for `m − 2 + 2j > 0`). -/
theorem theorem_1_summand {n j k : ℕ} (h : 0 < (n : ℝ) - 1 + 2 * j) (hjk : j ≤ k)
    {Q : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j) :
    monogenicEmbeddingFactor n j (k - j) * Q ∈ homogeneousMonogenicSubmodule (n + 1) k := sorry

/-- **[BDeSL12, Theorem 1, (4)], p. 305**:
`𝓜_k(ℝ^m, 𝒞ℓ_m) = ⨁_{j=0}^k X^{(k−j)}_{m,j} 𝓜_j(ℝ^{m−1}, 𝒞ℓ_m)`, `m = n + 1 ≥ 3`: the summands span
and are independent. -/
theorem theorem_1 {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ⨆ j : Fin (k + 1), (lowerMonogenicSubmodule n j).map (monogenicEmbeddingMap n j (k - j)) =
        homogeneousMonogenicSubmodule (n + 1) k ∧
      iSupIndep fun j : Fin (k + 1) => (lowerMonogenicSubmodule n j).map (monogenicEmbeddingMap n j (k - j)) := sorry

/-- **[BDeSL12, Theorem 1], p. 305**, the orthogonality: summands with `j ≠ j'` are orthogonal in
`L²(𝔹_m)`, `∫_{𝔹_m} \overline{X^{(k−j)}Q} X^{(k−j')}Q' = 0` (Clifford-valued). -/
theorem theorem_1_orthogonal {n : ℕ} (hn : 0 < n) {j j' : ℕ} (hjj' : j ≠ j') (k : ℕ)
    {Q Q' : CliffordPolynomial (n + 1)} (hQ : Q ∈ lowerMonogenicSubmodule n j)
    (hQ' : Q' ∈ lowerMonogenicSubmodule n j') :
    gegenbauerInner 0 (monogenicEmbeddingFactor n j (k - j) * Q)
      (monogenicEmbeddingFactor n j' (k - j') * Q') = 0 := sorry

/-! ## Hermitian monogenics (p. 306) -/

/-- **[BDeSL12, (6)], p. 306**: the spinor space `𝕊 = A I` (`I` idempotent) is the direct sum
`𝕊 = ⨁_{r=0}^n 𝕊^{(r)}`: the parts span it and are independent. -/
theorem equation_6 {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n)) {I : A}
    (hI : I * I = I) :
    ⨆ r : Fin (n + 1), spinorPart 𝔊 I r = LinearMap.range (LinearMap.mulRight ℂ I) ∧
      iSupIndep fun r : Fin (n + 1) => spinorPart 𝔊 I r := sorry

/-- **[BDeSL12, §"Hermitian monogenics"], p. 306**: the Dirac operator splits as
`∂ = 2(∂_z† − ∂_z)`. -/
theorem dirac_split {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    S.dirac = (2 : ℂ) • (S.hDiracDagger - S.hDirac) := sorry

/-- **[BDeSL12, Theorem 2, (7)], p. 306**, `n = k + 2`, `0 < r = s + 1 < n`:
`M^r_{a,b}(ℂⁿ) = ⨁_{c ≤ a} ⨁_{d ≤ b} ⨁_{s ∈ {r−1, r}} X^{r,s;n}_{a,b;c,d} M^s_{c,d}(ℂ^{n−1})`, the
sum spanning and direct. -/
theorem theorem_2 {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ}
    (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))) {s : ℕ} (hs : s ≤ k) (a b : ℕ) :
    hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) = brSpan 𝔊 s a b ∧
      ∀ M M' : ℕ → ℕ → HPoly A (k + 1 + 1), (∀ c d, M c d ∈ brSub 𝔊 c d (s + 1)) →
        (∀ c d, M' c d ∈ brSub 𝔊 c d s) →
        ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          (brX 𝔊 (s + 1) a b c d (M c d) + brXd 𝔊 (s + 1) a b c d (M' c d)) = 0 →
        ∀ c ≤ a, ∀ d ≤ b, M c d = 0 ∧ M' c d = 0 := sorry

/-- **[BDeSL12, Theorem 2, (7)], p. 306**, the extreme spinor degrees: for `r = 0`,
`M^0_{0,b}(ℂⁿ) = ⨁_{d ≤ b} X^{0,0;n}_{0,b;0,d} M^0_{0,d}(ℂ^{n−1})`, for `r = n`,
`M^n_{a,0}(ℂⁿ) = ⨁_{c ≤ a} X^{n,n−1;n}_{a,0;c,0} M^{n−1}_{c,0}(ℂ^{n−1})`, both sums spanning and
direct (the summands lie in the space by [BDeSL15, Proposition 6]). -/
theorem theorem_2_extreme {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ}
    (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))) (a b : ℕ) :
    hMonSpin 𝔊 (0 : ℕ) b (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ)) ≤
        ⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 b 0 d) ∧
      (∀ M : ℕ → HPoly A (k + 1 + 1), (∀ d, M d ∈ brSub 𝔊 0 d 0) →
        ∑ d ∈ Finset.range (b + 1), brX 𝔊 0 0 b 0 d (M d) = 0 → ∀ d ≤ b, M d = 0) ∧
      hMonSpin 𝔊 a (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) ≤
        ⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) a 0 c 0) ∧
      ∀ M : ℕ → HPoly A (k + 1 + 1), (∀ c, M c ∈ brSub 𝔊 c 0 (k + 1)) →
        ∑ c ∈ Finset.range (a + 1), brXd 𝔊 (k + 1 + 1) a 0 c 0 (M c) = 0 → ∀ c ≤ a, M c = 0 := sorry

/-- **[BDeSL12, Theorem 2], p. 306, the orthogonality**: for `A` with a basis whose form
`(x, y)_b = ∑ᵢ x̄ᵢ yᵢ` makes the generators skew, the summands `X^{r,s;n}_{a,b;c,d} N`,
`X^{r,s';n}_{a,b;c',d'} N'` with `N ∈ M^s_{c,d}(ℂ^{n−1})`, `N' ∈ M^{s'}_{c',d'}(ℂ^{n−1})` (killed by
`𝔣_n`, lifted to `ℂⁿ`) and `(c, d, s) ≠ (c', d', s')` are orthogonal in `L²(S^{2n−1})`. -/
theorem theorem_2_orthogonal {A : Type*} [Ring A] [Algebra ℂ A] {ι : Type*} [Fintype ι]
    (b' : Module.Basis ι ℂ A) {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))}
    (hG : ∀ a x y, basisInner b' (𝔊.G a * x) y = -basisInner b' x (𝔊.G a * y))
    {r a b s s' : ℕ} {x x' : Fin (a + 1) × Fin (b + 1) × Fin 2} {N N' : HPoly A (k + 1)}
    (hN : N ∈ hMonSpin (hckRestrictGens 𝔊) x.1 x.2.1 (((k + 1 : ℕ) : ℤ) - s))
    (hN' : N' ∈ hMonSpin (hckRestrictGens 𝔊) x'.1 x'.2.1 (((k + 1 : ℕ) : ℤ) - s'))
    (hw : coefOp (𝔊.witt (Fin.last (k + 1))) N = 0)
    (hw' : coefOp (𝔊.witt (Fin.last (k + 1))) N' = 0)
    (hne : ((x.1 : ℕ), (x.2.1 : ℕ), s) ≠ ((x'.1 : ℕ), (x'.2.1 : ℕ), s')) :
    hSphereForm b' (brOp 𝔊 r a b x (hLift A (k + 1) N)) (brOp 𝔊 r a b x' (hLift A (k + 1) N')) = 0 := sorry

/-! ## Hodge–de Rham systems (pp. 306–307) -/

/-- **[BDeSL12, p. 306], as printed — false for odd `m`**: "Let `V` be an arbitrary `H`-invariant
subspace of `𝒞ℓ_m`. Then `V = 𝒞ℓ^S_m = ⨁_{s∈S} 𝒞ℓ^s_m` for some `S ⊆ {0, …, m}`": for odd `m` the
pseudoscalar `e_N` is central, and the line `ℝ(1 + e_N)` is invariant under `a ↦ r a r⁻¹`,
`r ∈ Pin(m)` (`r⁻¹ = r̄`), but is no `𝒞ℓ^S_m`. -/
theorem section_hodge_invariant_printed {m : ℕ} (hm : Odd m) :
    ¬ ∀ V : Submodule ℝ (EuclideanCliffordAlgebra m), IsPinConjInvariant V →
      ∃ S : Set ℕ, V = ⨆ s ∈ S, euclideanGrade m s := sorry

/-- **[BDeSL12, p. 306], as printed — false for odd `m`**: "the spaces `𝒞ℓ^s_m` are mutually
non-equivalent" under the `H`-action: for odd `m`, `𝒞ℓ^0_m ≅ 𝒞ℓ^m_m` equivariantly (multiplication by
the central pseudoscalar). -/
theorem section_hodge_equivalent_printed {m : ℕ} (hm : Odd m) :
    ∃ φ : EuclideanCliffordAlgebra m ≃ₗ[ℝ] EuclideanCliffordAlgebra m,
      (euclideanGrade m 0).map φ.toLinearMap = euclideanGrade m m ∧
        ∀ r ∈ pinGroup (euclideanQuadraticForm m), ∀ a, φ (r * a * star r) = r * φ a * star r := sorry

/-- **[BDeSL12, p. 307]**: `x = (x ∧) + (x •)`, left multiplication by the vector variable. -/
theorem section_hodge_position {m : ℕ} (P : CliffordPolynomial m) :
    positionOuterOn Finset.univ P + positionInnerOn Finset.univ P = polynomialPosition P := sorry

/-- **[BDeSL12, p. 307]**: `∂ = (∂ ∧) + (∂ •)`. -/
theorem section_hodge_dirac {m : ℕ} (P : CliffordPolynomial m) :
    diracOuterOn Finset.univ P + diracInnerOn Finset.univ P = polynomialDirac P := sorry

/-- **[BDeSL12, p. 307]**: `𝓗^s_k(ℝ^m)` is the space of homogeneous solutions of the Hodge–de Rham
system `∂ ∧ P = 0`, `∂ • P = 0`. -/
theorem section_hodge_system {m s k : ℕ} {P : CliffordPolynomial m} :
    P ∈ hodgeDeRhamSubmodule m s k ↔
      P ∈ homogeneousCliffordSubmodule m k ∧ P ∈ gradePolynomials m s ∧
        diracOuterOn Finset.univ P = 0 ∧ diracInnerOn Finset.univ P = 0 := sorry

/-- **[BDeSL12, Theorem 3], p. 307**, the embedding factor as printed:
`X^{s,t,m}_{k,j} = X^{(k−j)}_{m,j} e_m^{s−t} + α X^{(k−1−j)}_{m,j+1} (β^{t−s}(x̲ ∧) + β^{t−s+1}(x̲ •)) e_m^{s−t+1}`,
`X^{(−1)}_{m,k+1} = 0`, `β = −(j + m − 1 − t)/(j + t)`, `α = −(j + 1)/(m + 2j − 1)` unless `t ∈ {0, m − 1}`,
`m = n + 1`. -/
theorem theorem_3_factor (n s t k j : ℕ) :
    hodgeDeRhamEmbeddingFactor n s t k j =
      monogenicEmbeddingMap n j (k - j) * mulGenLast n ^ (s - t) +
        if j < k then hdrAlpha n t j • (monogenicEmbeddingMap n (j + 1) (k - 1 - j) *
          ((hdrBeta n t j ^ ((t : ℤ) - s) • positionOuterOn (lowerIndices n) +
            hdrBeta n t j ^ ((t : ℤ) - s + 1) • positionInnerOn (lowerIndices n)) *
              mulGenLast n ^ (s - t + 1))) else 0 := sorry

/-- **[BDeSL12, Theorem 3], p. 307**: `β = −(j + m − 1 − t)/(j + t)` is the one coefficient making
`x̲ ∧ H + β x̲ • H` monogenic in `ℝ^{m−1}` for `H ∈ 𝓗^t_j(ℝ^{m−1})`, `H ≠ 0`, `j + t ≠ 0`. -/
theorem theorem_3_beta {n t j : ℕ} {H : CliffordPolynomial (n + 1)}
    (hH : H ∈ lowerHodgeDeRhamSubmodule n t j) (hH0 : H ≠ 0) (hjt : (j : ℝ) + t ≠ 0) (β : ℝ) :
    positionOuterOn (lowerIndices n) H + β • positionInnerOn (lowerIndices n) H ∈
        lowerMonogenicSubmodule n (j + 1) ↔ β = -((j : ℝ) + n - t) / (j + t) := sorry

/-- **[BDeSL12, Theorem 3, (8)], p. 307**, the summands, `m = n + 1 ≥ 3`, `1 ≤ s ≤ m − 1`:
`X^{s,t,m}_{k,j} 𝓗^t_j(ℝ^{m−1}) ⊆ 𝓗^s_k(ℝ^m)` for `t ∈ {s − 1, s}`, `j ≤ k`. -/
theorem theorem_3_summand {n : ℕ} (hn : 2 ≤ n) {s t k j : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n)
    {H : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j)
    (hst : t = s ∨ t + 1 = s) (hjk : j ≤ k) :
    hodgeDeRhamEmbeddingFactor n s t k j H ∈ hodgeDeRhamSubmodule (n + 1) s k := sorry

/-- **[BDeSL12, Theorem 3, (8)], p. 307**, spanning: every `P ∈ 𝓗^s_k(ℝ^m)` is
`∑_{j=0}^k ∑_{t=s−1}^s X^{s,t,m}_{k,j} H_{j,t}` with `H_{j,t} ∈ 𝓗^t_j(ℝ^{m−1})`. -/
theorem theorem_3 {n : ℕ} (hn : 2 ≤ n) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (k : ℕ)
    {P : CliffordPolynomial (n + 1)} (hP : P ∈ hodgeDeRhamSubmodule (n + 1) s k) :
    ∃ H : ℕ → ℕ → CliffordPolynomial (n + 1), (∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j) ∧
      P = ∑ j ∈ Finset.range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
        hodgeDeRhamEmbeddingFactor n s t k j (H j t) := sorry

/-- **[BDeSL12, Theorem 3, (8)], p. 307**, directness: the decomposition is unique. -/
theorem theorem_3_direct {n : ℕ} (hn : 2 ≤ n) {s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (k : ℕ)
    {H : ℕ → ℕ → CliffordPolynomial (n + 1)} (hH : ∀ j t, H j t ∈ lowerHodgeDeRhamSubmodule n t j)
    (h : ∑ j ∈ Finset.range (k + 1), ∑ t ∈ ({s - 1, s} : Finset ℕ),
      hodgeDeRhamEmbeddingFactor n s t k j (H j t) = 0) :
    ∀ j ≤ k, ∀ t ∈ ({s - 1, s} : Finset ℕ), H j t = 0 := sorry

/-- **[BDeSL12, Theorem 3, (8)], p. 307**, the orthogonality: summands with `(j, t) ≠ (j', t')` are
orthogonal in `L²(𝔹_m)` for the real inner product `[∫_{𝔹_m} \overline{P} Q]₀`. -/
theorem theorem_3_orthogonal {n : ℕ} (hn : 0 < n) {s t t' k j j' : ℕ} (hne : (j, t) ≠ (j', t'))
    {H H' : CliffordPolynomial (n + 1)} (hH : H ∈ lowerHodgeDeRhamSubmodule n t j)
    (hH' : H' ∈ lowerHodgeDeRhamSubmodule n t' j') (hst : t = s ∨ t + 1 = s)
    (hst' : t' = s ∨ t' + 1 = s) :
    cliffordScalarCoord (n + 1) (gegenbauerInner 0 (hodgeDeRhamEmbeddingFactor n s t k j H)
      (hodgeDeRhamEmbeddingFactor n s t' k j' H')) = 0 := sorry

/-- **[BDeSL12, Theorem 3], p. 307, for `s = 0` as printed — false**: with `α = 0` (`t = 0`),
`X^{0,0,m}_{1,0} · 1 = F^{(1)}_{m,0} + (1/(m − 1)) x̲ e_m` is not scalar valued, so the summand
`X^{0,0,m}_{1,0} 𝓗^0_0(ℝ^{m−1})` does not lie in `𝓗^0_1(ℝ^m)`. -/
theorem theorem_3_zero_printed {n : ℕ} (hn : 1 ≤ n) :
    (1 : CliffordPolynomial (n + 1)) ∈ lowerHodgeDeRhamSubmodule n 0 0 ∧
      hodgeDeRhamEmbeddingFactor n 0 0 1 0 1 ∉ hodgeDeRhamSubmodule (n + 1) 0 1 := sorry

/-- **[BDeSL12, Theorem 3], p. 307, for `s = m` as printed — false**: with `α = 0` (`t = m − 1`),
`X^{m,m−1,m}_{1,0} e_{1⋯m−1}` has a nonzero `(m − 2)`-vector part, so it is not in `𝓗^m_1(ℝ^m)`. -/
theorem theorem_3_top_printed {n : ℕ} (hn : 1 ≤ n) :
    lowerPseudoscalar n ∈ lowerHodgeDeRhamSubmodule n n 0 ∧
      hodgeDeRhamEmbeddingFactor n (n + 1) n 1 0 (lowerPseudoscalar n) ∉
        hodgeDeRhamSubmodule (n + 1) (n + 1) 1 := sorry

end CliffordAnalysis.Comparator.BDeSL12
