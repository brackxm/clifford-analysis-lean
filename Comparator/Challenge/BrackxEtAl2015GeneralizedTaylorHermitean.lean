/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Hermitian.MonogenicBergmanDensity

/-!
# The comparator challenge: [BDeSL15]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2015GeneralizedTaylorHermitean.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial ClassicalAnalysis TensorProduct

namespace CliffordAnalysis.Comparator.BDeSL15

/-! ## §3: the embedding factors (pp. 5–7) -/

/-- **[BDeSL15, §3], p. 6**: `F^n_{a,b,a,b} = 1`. -/
theorem embedding_factor_self (k a b : ℕ) : embFactor (k + 1) a b a b = 1 := sorry

/-- **[BDeSL15, (3)], p. 6**, the summands: for `h` harmonic of bidegree `(c, d)` on `ℂ^{n−1}`,
`F^n_{a,b,c,d} h` is harmonic on `ℂⁿ`. -/
theorem equation_3_harmonic {k a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) {h : HZPoly (k + 1)}
    (hE : hzEulerOp (k + 1) h = (c : ℂ) • h) (hE' : hzEulerDaggerOp (k + 1) h = (d : ℂ) • h)
    (hL : hzLapOp (k + 1) h = 0) :
    hzLapOp (k + 1 + 1) (embFactor (k + 1) a b c d * liftZ (k + 1) h) = 0 := sorry

/-- **[BDeSL15, Lemma 1, (4)], p. 6**: for `j < n`, `a ≥ c + 1`, `b ≥ d + 1`,
`∂_{zⱼ} F^n_{a,b,c,d} = −b(c + 1)/(c + d + n − 1) zⱼᶜ F^n_{a,b−1,c+1,d}`. -/
theorem lemma_1_four (k : ℕ) (j : Fin (k + 1)) {a b c d : ℕ} (ha : c + 1 ≤ a) (hb : d + 1 ≤ b) :
    pderiv (zlVar (k + 1) j) (embFactor (k + 1) a b c d) =
      (-((b : ℂ) * (c + 1) / (c + d + (k + 2 : ℕ) - 1))) •
        (X (zlcVar (k + 1) j) * embFactor (k + 1) a (b - 1) (c + 1) d) := sorry

/-- **[BDeSL15, Lemma 1, (5)], p. 6**: for `j < n`, `a ≥ c + 1`, `b ≥ d + 1`,
`∂_{zⱼᶜ} F^n_{a,b,c,d} = −a(d + 1)/(c + d + n − 1) zⱼ F^n_{a−1,b,c,d+1}`. -/
theorem lemma_1_five (k : ℕ) (j : Fin (k + 1)) {a b c d : ℕ} (ha : c + 1 ≤ a) (hb : d + 1 ≤ b) :
    pderiv (zlcVar (k + 1) j) (embFactor (k + 1) a b c d) =
      (-((a : ℂ) * (d + 1) / (c + d + (k + 2 : ℕ) - 1))) •
        (X (zlVar (k + 1) j) * embFactor (k + 1) (a - 1) b c (d + 1)) := sorry

/-- **[BDeSL15, Lemma 1], p. 6**: for `j < n`, `∂_{zⱼ} F^n_{a,b,c,d} = 0` and
`∂_{zⱼᶜ} F^n_{a,b,c,d} = 0` if `a = c` or `b = d`. -/
theorem lemma_1_zero (k : ℕ) (j : Fin (k + 1)) {a b c d : ℕ} (h : a = c ∨ b = d) :
    pderiv (zlVar (k + 1) j) (embFactor (k + 1) a b c d) = 0 ∧
      pderiv (zlcVar (k + 1) j) (embFactor (k + 1) a b c d) = 0 := sorry

/-- **[BDeSL15, Lemma 1, (6)–(7)], p. 7**: `∂_{z_n} F^n_{a,b,c,d} = a F^n_{a−1,b,c,d}` for
`a ≥ c + 1`, `∂_{z_n} F^n_{a,b,a,d} = 0`, `∂_{z_nᶜ} F^n_{a,b,c,d} = b F^n_{a,b−1,c,d}` for
`b ≥ d + 1` and `∂_{z_nᶜ} F^n_{a,b,c,b} = 0`. -/
theorem lemma_1_last (k a b c d : ℕ) :
    (c + 1 ≤ a → pderiv (zLastVar (k + 1)) (embFactor (k + 1) a b c d) =
      (a : ℂ) • embFactor (k + 1) (a - 1) b c d) ∧
    pderiv (zLastVar (k + 1)) (embFactor (k + 1) a b a d) = 0 ∧
    (d + 1 ≤ b → pderiv (zcLastVar (k + 1)) (embFactor (k + 1) a b c d) =
      (b : ℂ) • embFactor (k + 1) a (b - 1) c d) ∧
    pderiv (zcLastVar (k + 1)) (embFactor (k + 1) a b c b) = 0 := sorry

/-- **[BDeSL15, Lemma 2, (8)], p. 7**: `a F^n_{a−1,b,c,d} − (c + 1) F^n_{a,b,c+1,d} +
a(c + 1)(d + 1)/((c + d + n − 1)(c + d + n)) |z̲|² F^n_{a−1,b,c+1,d+1} = 0`. -/
theorem lemma_2_eight (k a b c d : ℕ) :
    (a : ℂ) • embFactor (k + 1) (a - 1) b c d - ((c : ℂ) + 1) • embFactor (k + 1) a b (c + 1) d +
      ((a : ℂ) * (c + 1) * (d + 1) / ((c + d + (k + 2 : ℕ) - 1) * (c + d + (k + 2 : ℕ)))) •
        (zlNormSq (k + 1) * embFactor (k + 1) (a - 1) b (c + 1) (d + 1)) = 0 := sorry

/-- **[BDeSL15, Lemma 2, (9)], p. 7**: `b F^n_{a,b−1,c,d} − (d + 1) F^n_{a,b,c,d+1} +
b(c + 1)(d + 1)/((c + d + n − 1)(c + d + n)) |z̲|² F^n_{a,b−1,c+1,d+1} = 0`. -/
theorem lemma_2_nine (k a b c d : ℕ) :
    (b : ℂ) • embFactor (k + 1) a (b - 1) c d - ((d : ℂ) + 1) • embFactor (k + 1) a b c (d + 1) +
      ((b : ℂ) * (c + 1) * (d + 1) / ((c + d + (k + 2 : ℕ) - 1) * (c + d + (k + 2 : ℕ)))) •
        (zlNormSq (k + 1) * embFactor (k + 1) a (b - 1) (c + 1) (d + 1)) = 0 := sorry

/-- **[BDeSL15, Lemma 2, (10)], p. 7**:
`b(c + 1) F^n_{a,b−1,c+1,d} − a(d + 1) F^n_{a−1,b,c,d+1} = 0`. -/
theorem lemma_2_ten (k a b c d : ℕ) :
    ((b : ℂ) * (c + 1)) • embFactor (k + 1) a (b - 1) (c + 1) d -
      ((a : ℂ) * (d + 1)) • embFactor (k + 1) (a - 1) b c (d + 1) = 0 := sorry

/-! ## §3: the printed and Jacobi forms of `F`, (3) and the dimension (pp. 5–6) -/

/-- **[BDeSL15, §3], p. 6**, the explicit form: for `c ≤ a`, `d ≤ b`,
`F^n_{a,b,c,d} = C ∑_{σ=0}^s C(s + c + d + n − 2, σ) C(S, s − σ) (−|z̲|²)^{s−σ}
z_n^{(S−s+k+2σ)/2} (z_nᶜ)^{(S−s−k+2σ)/2}`, `s = min(a − c, b − d)`, `S = max(a − c, b − d)`,
`k = (a − c) − (b − d)`, `C = (c + 1)_{a−c}(d + 1)_{b−d}/(S! (c + d + n − 1)_s)`. -/
theorem embedding_factor_explicit (k : ℕ) {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) :
    embFactor (k + 1) a b c d =
      efPrintedConst (k + 1) a b c d • ∑ σ ∈ Finset.range (min (a - c) (b - d) + 1),
        ((((min (a - c) (b - d)) + c + d + (k + 2) - 2).choose σ *
            (max (a - c) (b - d)).choose (min (a - c) (b - d) - σ) : ℕ) : ℂ) •
          ((-zlNormSq (k + 1)) ^ (min (a - c) (b - d) - σ) *
            X (zLastVar (k + 1)) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) - (min (a - c) (b - d) : ℕ) +
              (((a - c : ℕ) : ℤ) - (b - d : ℕ)) + 2 * σ) / 2).toNat *
            X (zcLastVar (k + 1)) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) - (min (a - c) (b - d) : ℕ) -
              (((a - c : ℕ) : ℤ) - (b - d : ℕ)) + 2 * σ) / 2).toNat) := sorry

/-- **[BDeSL15, §3], p. 6**, the Jacobi form: at `z ∈ ℂⁿ \ {0}`,
`F^n_{a,b,c,d} = C |z|^{2s} P_s^{(c+d+n−2, S−s)}(t) z_n^{(S−s+k)/2} z̄_n^{(S−s−k)/2}`,
`t = (|z_n|² − |z̲|²)/|z|²`. -/
theorem embedding_factor_jacobi (k : ℕ) {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b)
    (z : Fin (k + 2) → ℂ)
    (hz : Complex.normSq (z (Fin.last (k + 1))) +
      ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc) ≠ 0) :
    eval (hzPt z) (embFactor (k + 1) a b c d) =
      efPrintedConst (k + 1) a b c d *
        (((Complex.normSq (z (Fin.last (k + 1))) + ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc)) ^
            min (a - c) (b - d) *
          (jacobiP (min (a - c) (b - d)) ((c + d + (k + 2) - 2 : ℕ) : ℝ)
            ((max (a - c) (b - d) - min (a - c) (b - d) : ℕ) : ℝ)).eval
            ((Complex.normSq (z (Fin.last (k + 1))) - ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc)) /
              (Complex.normSq (z (Fin.last (k + 1))) + ∑ j : Fin (k + 1), Complex.normSq (z j.castSucc))) : ℝ) :
          ℂ) *
        z (Fin.last (k + 1)) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) - (min (a - c) (b - d) : ℕ) +
          (((a - c : ℕ) : ℤ) - (b - d : ℕ))) / 2).toNat *
        starRingEnd ℂ (z (Fin.last (k + 1))) ^ ((((max (a - c) (b - d) : ℕ) : ℤ) -
          (min (a - c) (b - d) : ℕ) - (((a - c : ℕ) : ℤ) - (b - d : ℕ))) / 2).toNat := sorry

/-- **[BDeSL15, §3], p. 5**: `dim H_{a,b}(ℂⁿ) = C(n + a − 1, n − 1) C(n + b − 1, n − 1) −
C(n + a − 2, n − 1) C(n + b − 2, n − 1)`, `n = k + 2`. -/
theorem dim_harmonic (k a b : ℕ) :
    Module.finrank ℂ (hzHarm (k + 2) a b) =
      (k + 2 + a - 1).choose (k + 2 - 1) * (k + 2 + b - 1).choose (k + 2 - 1) -
        (k + 2 + a - 2).choose (k + 2 - 1) * (k + 2 + b - 2).choose (k + 2 - 1) := sorry

/-- **[BDeSL15, (3)], p. 6**: `H_{a,b}(ℂⁿ) = ⨁_{c ≤ a, d ≤ b} F^n_{a,b,c,d} H_{c,d}(ℂ^{n−1})`,
`n = k + 2`: the summands lie in `H_{a,b}(ℂⁿ)`, the sum is direct (for any `h_{c,d}` on
`ℂ^{n−1}`) and spans, and `∑_{c ≤ a, d ≤ b} dim H_{c,d}(ℂ^{n−1}) = dim H_{a,b}(ℂⁿ)`. -/
theorem equation_3 (k a b : ℕ) :
    (∀ c d (h : HZPoly (k + 1)), c ≤ a → d ≤ b → h ∈ hzHarm (k + 1) c d →
      embFactor (k + 1) a b c d * liftZ (k + 1) h ∈ hzHarm (k + 1 + 1) a b) ∧
    (∀ h : ℕ → ℕ → HZPoly (k + 1), ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      embFactor (k + 1) a b c d * liftZ (k + 1) (h c d) = 0 → ∀ c ≤ a, ∀ d ≤ b, h c d = 0) ∧
    (∀ G ∈ hzHarm (k + 1 + 1) a b, ∃ h : ℕ → ℕ → HZPoly (k + 1),
      (∀ c d, h c d ∈ hzHarm (k + 1) c d) ∧ G = ∑ c ∈ Finset.range (a + 1),
        ∑ d ∈ Finset.range (b + 1), embFactor (k + 1) a b c d * liftZ (k + 1) (h c d)) ∧
    ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
      Module.finrank ℂ (hzHarm (k + 1) c d) = Module.finrank ℂ (hzHarm (k + 1 + 1) a b) := sorry

/-! ## §3: the basis `h_μ` and its Appell property (pp. 7–8) -/

/-- **[BDeSL15, Proposition 1], p. 7**, the basis: the `h_μ` of the patterns `μ` with top `(a, b)`
lie in `H_{a,b}(ℂⁿ)`, are linearly independent and span it, `n = m + 1`. -/
theorem proposition_1 (m a b : ℕ) :
    (∀ p : GTP m a b, gtBasis m p.rowA p.rowB ∈ hzHarm (m + 1) a b) ∧
      LinearIndependent ℂ (fun p : GTP m a b => gtBasis m p.rowA p.rowB) ∧
      Submodule.span ℂ (Set.range fun p : GTP m a b => gtBasis m p.rowA p.rowB) =
        hzHarm (m + 1) a b := sorry

/-- **[BDeSL15, Proposition 2 (i)], p. 7**: `∂_{z_n} h_μ = a h_{(a−1,b)μ̲}` if `a = a_n > a_{n−1}`,
`∂_{z_n} h_μ = 0` if `a_n = a_{n−1}`. -/
theorem proposition_2_i {m : ℕ} (a b : Fin (m + 2) → ℕ) :
    (a (Fin.last m).castSucc < a (Fin.last (m + 1)) →
      pderiv (zLastVar (m + 1)) (gtBasis (m + 1) a b) = (a (Fin.last (m + 1)) : ℂ) •
        gtBasis (m + 1) (Function.update a (Fin.last (m + 1)) (a (Fin.last (m + 1)) - 1)) b) ∧
    (a (Fin.last (m + 1)) = a (Fin.last m).castSucc →
      pderiv (zLastVar (m + 1)) (gtBasis (m + 1) a b) = 0) := sorry

/-- **[BDeSL15, Proposition 2 (ii)], p. 7**, corrected: `∂_{z_nᶜ} h_μ = b h_{(a,b−1)μ̲}` if
`b = b_n > b_{n−1}`, `∂_{z_nᶜ} h_μ = 0` if `b_n = b_{n−1}`. -/
theorem proposition_2_ii {m : ℕ} (a b : Fin (m + 2) → ℕ) :
    (b (Fin.last m).castSucc < b (Fin.last (m + 1)) →
      pderiv (zcLastVar (m + 1)) (gtBasis (m + 1) a b) = (b (Fin.last (m + 1)) : ℂ) •
        gtBasis (m + 1) a (Function.update b (Fin.last (m + 1)) (b (Fin.last (m + 1)) - 1))) ∧
    (b (Fin.last (m + 1)) = b (Fin.last m).castSucc →
      pderiv (zcLastVar (m + 1)) (gtBasis (m + 1) a b) = 0) := sorry

/-- **[BDeSL15, Proposition 2 (ii)], p. 7, "`∂_{z_n} h_μ = 0` if `b = b_{n−1}`" as printed — false**:
on `ℂ²`, `h_{(1,0)(0,0)} = z₂` and `∂_{z₂} z₂ = 1`. Corrected (`∂_{z_nᶜ}`) in `proposition_2_ii`. -/
theorem proposition_2_ii_printed :
    ¬ ∀ a b : Fin 2 → ℕ, Monotone a → Monotone b → b 1 = b 0 →
      pderiv (zLastVar 1) (gtBasis 1 a b) = 0 := sorry

/-- **[BDeSL15, Proposition 2 (iii)], p. 7**: `∂_μ h_μ = μ! = a! b!`. -/
theorem proposition_2_iii (m : ℕ) (a b : Fin (m + 1) → ℕ) (ha : Monotone a) (hb : Monotone b) :
    gtDeriv m a b (gtBasis m a b) =
      C ((a (Fin.last m)).factorial * (b (Fin.last m)).factorial : ℂ) := sorry

/-- **[BDeSL15, §3], p. 8**, the bases for `n = 2`, `μ = (a₂, b₂)(a₁, b₁)`, with `h_{2,0,1,0}`
corrected: `h_{2,0,0,0} = z₂²`, `h_{2,0,1,0} = 2z₁z₂`, `h_{2,0,2,0} = z₁²`,
`h_{1,1,0,0} = −z₁z₁ᶜ + z₂z₂ᶜ`, `h_{1,1,0,1} = z₁ᶜz₂`, `h_{1,1,1,0} = z₁z₂ᶜ`,
`h_{2,1,0,0} = −z₂(2z₁z₁ᶜ − z₂z₂ᶜ)`, `h_{2,1,1,0} = −z₁(z₁z₁ᶜ − 2z₂z₂ᶜ)`, `h_{2,1,0,1} = z₂²z₁ᶜ`,
`h_{2,1,2,0} = z₁²z₂ᶜ`. -/
theorem example_n2 :
    gtBasis 1 ![0, 2] ![0, 0] = z₂ ^ 2 ∧ gtBasis 1 ![1, 2] ![0, 0] = 2 * z₁ * z₂ ∧
    gtBasis 1 ![2, 2] ![0, 0] = z₁ ^ 2 ∧ gtBasis 1 ![0, 1] ![0, 1] = -(z₁ * z₁c) + z₂ * z₂c ∧
    gtBasis 1 ![0, 1] ![1, 1] = z₁c * z₂ ∧ gtBasis 1 ![1, 1] ![0, 1] = z₁ * z₂c ∧
    gtBasis 1 ![0, 2] ![0, 1] = -(z₂ * (2 * z₁ * z₁c - z₂ * z₂c)) ∧
    gtBasis 1 ![1, 2] ![0, 1] = -(z₁ * (z₁ * z₁c - 2 * z₂ * z₂c)) ∧
    gtBasis 1 ![0, 2] ![1, 1] = z₂ ^ 2 * z₁c ∧ gtBasis 1 ![2, 2] ![0, 1] = z₁ ^ 2 * z₂c := sorry

/-- **[BDeSL15, §3], p. 8, `h_{2,0,1,0} = z₁z₂` as printed — false**: it is `2z₁z₂`
(`example_n2`). -/
theorem example_n2_printed : gtBasis 1 ![1, 2] ![0, 0] ≠ z₁ * z₂ := sorry

/-- **[BDeSL15, Theorem 1], p. 8, the coefficients `t_μ[G] = ∂_μ G(0)/μ!` as printed — false for
`n = 3`**: they do not expand the spherical harmonics of `H_{1,1}(ℂ³)` in the basis `h_μ`
(`G = h_{(1,1)(0,0)(0,0)}`, `t_{(1,1)(1,1)(0,0)}[G] = −½`). -/
theorem theorem_1_printed :
    ¬ ∀ G ∈ hzHarm 3 1 1, G = ∑ p : GTP 2 1 1,
      (eval 0 (gtDeriv 2 p.rowA p.rowB G) / ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ)) •
        gtBasis 2 p.rowA p.rowB := sorry

/-- **[BDeSL15, Proposition 1], p. 7, the orthogonality**: the `h_μ` of different patterns `μ` with
top `(a, b)` are orthogonal in `L²(S^{2n−1})`, `n = m + 1`. -/
theorem proposition_1_orthogonal (m : ℕ) {a b : ℕ} (p q : GTP m a b) (h : p ≠ q) :
    hzSphereInner (gtB p) (gtB q) = 0 := sorry

/-- **[BDeSL15, §3], p. 8**: the `h_μ` of all patterns `μ` (all tops `(a, b)`) lie in the harmonic
Bergman space `𝓑²(B_{2n}; ℂ)`, are nonzero and mutually orthogonal in `L²(B_{2n})`, and span a
dense subspace of it. -/
theorem harmonic_bergman_basis (m : ℕ) :
    (∀ μ, gtBallL2 m μ ∈ harmonicBergman (m + 1) ∧ gtBallL2 m μ ≠ 0) ∧
    (∀ μ ν, μ ≠ ν → inner ℂ (gtBallL2 m μ) (gtBallL2 m ν) = 0) ∧
    ∀ G ∈ harmonicBergman (m + 1),
      G ∈ (Submodule.span ℂ (Set.range (gtBallL2 m))).topologicalClosure := sorry

/-- **[BDeSL15, Theorem 1], p. 8**, with the coefficients corrected: every `G` of the harmonic
Bergman space of the unit ball of `ℂⁿ`, `n = m + 1`, is the sum of its orthogonal series
`G = ∑_μ t_μ[G] h_μ` in `L²(B_{2n})`, `t_μ[G] = ⟨G, h_μ⟩/‖h_μ‖²` (the printed
`t_μ[G] = ∂_μ G(0)/μ!` is refuted in `theorem_1_printed`). -/
theorem theorem_1 (m : ℕ) {G : HzBallL2 (m + 1)} (hG : G ∈ harmonicBergman (m + 1)) :
    HasSum (fun μ => (inner ℂ (gtBallL2 m μ) G / (‖gtBallL2 m μ‖ ^ 2 : ℂ)) • gtBallL2 m μ) G := sorry

/-! ## §4: the Hermitean Fischer decompositions (pp. 9–10) -/

section Fischer

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSL15, Proposition 3, (11)], p. 9**: `H^{n,r}_{a,b} = M^{n,r}_{a,b} ⊕ z M^{n,r+1}_{a−1,b} ⊕
z† M^{n,r−1}_{a,b−1} ⊕ ((a − 1 + r) z z† − (b − 1 + n − r) z† z) M^{n,r}_{a−1,b−1}`. -/
theorem proposition_3 (a b r : ℤ) :
    hHarmSpin 𝔊 a b (n - r) = hMonSpin 𝔊 a b (n - r) ⊔
      (hMonSpin 𝔊 (a - 1) b (n - (r + 1))).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 a (b - 1) (n - (r - 1))).map (hPolyDW 𝔊).hzDagger ⊔
        (hMonSpin 𝔊 (a - 1) (b - 1) (n - r)).map (hTopR 𝔊 a b r) ∧
    ∀ {x₁ x₂ x₃ x₄ : HPoly A n}, x₁ ∈ hMonSpin 𝔊 a b (n - r) →
      x₂ ∈ (hMonSpin 𝔊 (a - 1) b (n - (r + 1))).map (hPolyDW 𝔊).hz →
      x₃ ∈ (hMonSpin 𝔊 a (b - 1) (n - (r - 1))).map (hPolyDW 𝔊).hzDagger →
      x₄ ∈ (hMonSpin 𝔊 (a - 1) (b - 1) (n - r)).map (hTopR 𝔊 a b r) →
        x₁ + x₂ + x₃ + x₄ = 0 → x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := sorry

/-- **[BDeSL15, Proposition 4, (12)], p. 9**: `M_k = ⨁_{a+b=k} ⨁_{r=0}^n M^{n,r}_{a,b} ⊕
⨁_{a+b=k−1} ⨁_{r=1}^{n−1} ((b + n − r) z + (a + r) z†) M^{n,r}_{a,b}`, both sums direct. -/
theorem proposition_4 (k : ℤ) :
    hMonDeg 𝔊 k = (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r)) ⊔
        (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) ∧
      Disjoint (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r))
        (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) ∧
      iSupIndep (fun x : ℤ × ℤ × ℤ => hMonSpin 𝔊 x.1 x.2.1 x.2.2) ∧
      iSupIndep fun x : {x : ℤ × ℤ // x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)} =>
        (hMonSpin 𝔊 x.1.1 (k - x.1.1 - 1) (n - x.1.2)).map (hPsiR 𝔊 x.1.1 (k - x.1.1 - 1) x.1.2) := sorry

end Fischer

/-- **[BDeSL15, Remark 2], p. 10**: in the spinor space `ℂ_{2n} I`, for `0 < r < n`,
`dim M^{n,r}_{a,b} = (a + b + n)/(a + r) C(b + n − r − 1, b) C(a + n − 1, a) C(b + n − 1, r − 1)`. -/
theorem remark_2 {n : ℕ} (hn : 0 < n) {a b r : ℕ} (hr : 0 < r) (hrn : r < n) :
    (Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a b ((n - r : ℕ) : ℤ) ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) : ℚ) =
      ((a : ℚ) + b + n) / ((a : ℚ) + r) * ((b + n - r - 1).choose b : ℚ) *
        ((a + n - 1).choose a : ℚ) * ((b + n - 1).choose (r - 1) : ℚ) := sorry

/-- **[BDeSL15, Remark 2], p. 10**: `dim M^{n,n}_{a,0} = C(a + n − 1, a)` and
`dim M^{n,0}_{0,b} = C(b + n − 1, b)`. -/
theorem remark_2_extreme {n : ℕ} (hn : 0 < n) (a b : ℕ) :
    Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) a 0 ((n : ℤ) - n) ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) = (a + n - 1).choose a ∧
      Module.finrank ℂ ↥(hMonSpin (complexEucGens (n + n)) 0 b ((n : ℤ) - 0) ⊓
        hSpinorVal (n := n) (complexEucGens (n + n)).hermIdem) = (b + n - 1).choose b := sorry

/-! ## §4: the branching of the spherical `h`-monogenics (pp. 10–12) -/

section Branching

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1)))

/-- **[BDeSL15, Proposition 5, (13)], p. 10**, `n = k + 2`, `0 < r = s + 1 < n`:
`M^{n,r}_{a,b} = ⨁_{c ≤ a} ⨁_{d ≤ b} ⨁_{s ∈ {r−1, r}} X^{n,r,s}_{a,b,c,d} M^{n−1,s}_{c,d}`, the sum
spanning and direct. -/
theorem proposition_5 {s : ℕ} (hs : s ≤ k) (a b : ℕ) :
    hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) = brSpan 𝔊 s a b ∧
      ∀ M M' : ℕ → ℕ → HPoly A (k + 1 + 1), (∀ c d, M c d ∈ brSub 𝔊 c d (s + 1)) →
        (∀ c d, M' c d ∈ brSub 𝔊 c d s) →
        ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          (brX 𝔊 (s + 1) a b c d (M c d) + brXd 𝔊 (s + 1) a b c d (M' c d)) = 0 →
        ∀ c ≤ a, ∀ d ≤ b, M c d = 0 ∧ M' c d = 0 := sorry

/-- **[BDeSL15, Remark 1], p. 10**: for `r = 0`, `M^{n,0}_{0,b} = ⨁_{d ≤ b} X^{n,0,0}_{0,b,0,d}
M^{n−1,0}_{0,d}`, `X^{n,0,0}_{0,b,0,d} = C(b, d) z_nᶜ^{b−d}`; for `r = n`, `M^{n,n}_{a,0} =
⨁_{c ≤ a} X^{n,n,n−1}_{a,0,c,0} M^{n−1,n−1}_{c,0}`, `X^{n,n,n−1}_{a,0,c,0} = C(a, c) z_n^{a−c} 𝔣_n†`;
both sums direct. -/
theorem remark_1 (a b : ℕ) :
    hMonSpin 𝔊 (0 : ℕ) b (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ)) ≤
        ⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 b 0 d) ∧
      (∀ M : ℕ → HPoly A (k + 1 + 1), (∀ d, M d ∈ brSub 𝔊 0 d 0) →
        ∑ d ∈ Finset.range (b + 1), brX 𝔊 0 0 b 0 d (M d) = 0 → ∀ d ≤ b, M d = 0) ∧
      hMonSpin 𝔊 a (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) ≤
        ⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) a 0 c 0) ∧
      ∀ M : ℕ → HPoly A (k + 1 + 1), (∀ c, M c ∈ brSub 𝔊 c 0 (k + 1)) →
        ∑ c ∈ Finset.range (a + 1), brXd 𝔊 (k + 1 + 1) a 0 c 0 (M c) = 0 → ∀ c ≤ a, M c = 0 := sorry

/-- **[BDeSL15, Proposition 6, (14)–(15)], p. 11**: for `0 < r < n` (`c + r ≠ 0`,
`d + n − r ≠ 0`), `X^{n,r,r}_{a,b,c,d} M^{n−1,r}_{c,d} ⊆ M^{n,r}_{a,b}` and
`X^{n,r,r−1}_{a,b,c,d} M^{n−1,r−1}_{c,d} ⊆ M^{n,r}_{a,b}`, `r = s + 1`. -/
theorem proposition_6 {s a b c d : ℕ} {M M' : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d (s + 1))
    (hM' : M' ∈ brSub 𝔊 c d s) (hs : (d : ℂ) + (k + 2) - (s + 1) ≠ 0) :
    brX 𝔊 (s + 1) a b c d M ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) ∧
      brXd 𝔊 (s + 1) a b c d M' ∈ hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) := sorry

/-- **[BDeSL15, Proposition 6], p. 11**, the extreme factors: `X^{n,0,0}_{0,b,0,d} = b!/((b − d)! d!)
z_nᶜ^{b−d}` and `X^{n,n,n−1}_{a,0,c,0} = a!/((a − c)! c!) z_n^{a−c} 𝔣_n†`, each mapping into
`M^{n,0}_{0,b}`, `M^{n,n}_{a,0}`. -/
theorem proposition_6_extreme {a b c d : ℕ} (hc : c ≤ a) (hd : d ≤ b) :
    brX 𝔊 0 0 b 0 d = hzMulOp A (((b.choose d : ℕ) : ℂ) • X (zcLastVar (k + 1)) ^ (b - d)) ∧
      brXd 𝔊 (k + 1 + 1) a 0 c 0 = hzMulOp A (((a.choose c : ℕ) : ℂ) • X (zLastVar (k + 1)) ^ (a - c)) *
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

/-- **[BDeSL15, Remark 3], p. 11**: the terms of (14)–(15) with `F^n_{a,b,c+1,d}`, `F^n_{a,b,c,d+1}`,
`F^n_{a,b,c+1,d+1}` vanish when `c + 1 > a` or `d + 1 > b` (`F^n_{a,b,c,d} = 0` outside `c ≤ a`,
`d ≤ b`); in particular `X^{n,r,r}_{a,b,a,b} = 1` and `X^{n,r,r−1}_{a,b,a,b} = 𝔣_n†`. -/
theorem remark_3 (r a b : ℕ) :
    (∀ c d, a < c ∨ b < d → embFactor (k + 1) a b c d = 0) ∧
      brX 𝔊 r a b a b = 1 ∧ brXd 𝔊 r a b a b = (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

/-- **[BDeSL15, Proposition 8 (i)–(ii)], p. 12**, through the embedding factors: on
`M^{n−1,s}_{c,d}`, `∂_{z_n} X^{n,r,s}_{a,b,c,d} = a X^{n,r,s}_{a−1,b,c,d}` (`0` for `c = a`) and
`∂_{z_nᶜ} X^{n,r,s}_{a,b,c,d} = b X^{n,r,s}_{a,b−1,c,d}` (`0` for `d = b`). -/
theorem proposition_8_i_ii {r a b c d s : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s) :
    (hPolyDW 𝔊).dz (Fin.last (k + 1)) (brX 𝔊 r a b c d M) = (a : ℂ) • brX 𝔊 r (a - 1) b c d M ∧
      (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (brX 𝔊 r a b c d M) = (b : ℂ) • brX 𝔊 r a (b - 1) c d M ∧
      (hPolyDW 𝔊).dz (Fin.last (k + 1)) (brXd 𝔊 r a b c d M) = (a : ℂ) • brXd 𝔊 r (a - 1) b c d M ∧
      (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (brXd 𝔊 r a b c d M) = (b : ℂ) • brXd 𝔊 r a (b - 1) c d M := sorry

/-- **[BDeSL15, Proposition 8 (iii)], p. 12**, one step: `∂_{z_n}^{a−c} ∂_{z_nᶜ}^{b−d}
X^{n,r,r}_{a,b,c,d} M = (a!/c!)(b!/d!) M` on `M^{n−1,s}_{c,d}`, `c ≤ a`, `d ≤ b`. -/
theorem proposition_8_iii_step {r a b c d s : ℕ} (hc : c ≤ a) (hd : d ≤ b) {M : HPoly A (k + 1 + 1)}
    (hM : M ∈ brSub 𝔊 c d s) :
    ((hPolyDW 𝔊).dz (Fin.last (k + 1)))^[a - c] (((hPolyDW 𝔊).dzc (Fin.last (k + 1)))^[b - d]
      (brX 𝔊 r a b c d M)) = (((a.descFactorial (a - c) * b.descFactorial (b - d) : ℕ) : ℂ)) • M := sorry

end Branching

/-- **[BDeSL15, §4], p. 11**, the bases for `n = 2` (any vacuum `I`, `𝔣ⱼ I = 0`): of `M^{2,1}_{2,1}`,
`g^{1,1}_{2,1,2,0} = z₁²z₂ᶜ 𝔣₁†I`, `g^{1,1}_{2,1,1,0} = z₁²z₂ᶜ 𝔣₂†I + (−z₁²z₁ᶜ + 2z₁z₂z₂ᶜ) 𝔣₁†I`,
`g^{1,1}_{2,1,0,0} = (−z₁²z₁ᶜ + 2z₁z₂z₂ᶜ) 𝔣₂†I + (−2z₁z₂z₁ᶜ + z₂²z₂ᶜ) 𝔣₁†I`,
`g^{1,0}_{2,1,0,1} = z₂²z₁ᶜ 𝔣₂†I`, `g^{1,0}_{2,1,0,0} = −z₂²z₁ᶜ 𝔣₁†I + (−2z₁z₂z₁ᶜ + z₂²z₂ᶜ) 𝔣₂†I`;
of `M^{2,1}_{2,0}`, `g^{1,1}_{2,0,2,0} = z₁² 𝔣₁†I`, `g^{1,1}_{2,0,1,0} = z₁² 𝔣₂†I + 2z₁z₂ 𝔣₁†I`,
`g^{1,1}_{2,0,0,0} = 2z₁z₂ 𝔣₂†I + z₂² 𝔣₁†I`, `g^{1,0}_{2,0,0,0} = z₂² 𝔣₂†I`; of `M^{2,1}_{1,1}`,
`g^{1,1}_{1,0} = z₁z₂ᶜ 𝔣₁†I`, `g^{1,1}_{0,0} = z₁z₂ᶜ 𝔣₂†I + (−z₁z₁ᶜ + z₂z₂ᶜ) 𝔣₁†I`,
`g^{1,0}_{0,1} = z₂z₁ᶜ 𝔣₂†I`, `g^{1,0}_{0,0} = −z₂z₁ᶜ 𝔣₁†I + (−z₁z₁ᶜ + z₂z₂ᶜ) 𝔣₂†I`; with
`g^1_{c,0} = z₁^c 𝔣₁†I`, `g^0_{0,d} = z₁ᶜ^d I`. -/
theorem example_n2_spinor {A : Type*} [Ring A] [Algebra ℂ A]
    (𝔊 : CliffordGens A (0 + 1 + 1 + (0 + 1 + 1))) {I : A} (hI : ∀ j, 𝔊.witt j * I = 0) :
    brX 𝔊 1 2 1 2 0 ((z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (z₁ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brX 𝔊 1 2 1 1 0 ((z₁ : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (z₁ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) +
          (-(z₁ ^ 2 * z₁c) + 2 * z₁ * z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brX 𝔊 1 2 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (-(z₁ ^ 2 * z₁c) + 2 * z₁ * z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) +
          (-(2 * z₁ * z₂ * z₁c) + z₂ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brXd 𝔊 1 2 1 0 1 ((z₁c : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (z₂ ^ 2 * z₁c) ⊗ₜ (𝔊.wittDagger 1 * I) ∧
      brXd 𝔊 1 2 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
        (-(z₂ ^ 2 * z₁c)) ⊗ₜ (𝔊.wittDagger 0 * I) +
          (-(2 * z₁ * z₂ * z₁c) + z₂ ^ 2 * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) ∧
      brX 𝔊 1 2 0 2 0 ((z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (z₁ ^ 2) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brX 𝔊 1 2 0 1 0 ((z₁ : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (z₁ ^ 2) ⊗ₜ (𝔊.wittDagger 1 * I) + (2 * z₁ * z₂) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brX 𝔊 1 2 0 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (2 * z₁ * z₂) ⊗ₜ (𝔊.wittDagger 1 * I) + (z₂ ^ 2) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brXd 𝔊 1 2 0 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (z₂ ^ 2) ⊗ₜ (𝔊.wittDagger 1 * I) ∧
      brX 𝔊 1 1 1 1 0 ((z₁ : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (z₁ * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brX 𝔊 1 1 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) =
        (z₁ * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) + (-(z₁ * z₁c) + z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 0 * I) ∧
      brXd 𝔊 1 1 1 0 1 ((z₁c : HZPoly (0 + 1 + 1)) ⊗ₜ I) = (z₂ * z₁c) ⊗ₜ (𝔊.wittDagger 1 * I) ∧
      brXd 𝔊 1 1 1 0 0 ((1 : HZPoly (0 + 1 + 1)) ⊗ₜ I) =
        (-(z₂ * z₁c)) ⊗ₜ (𝔊.wittDagger 0 * I) +
          (-(z₁ * z₁c) + z₂ * z₂c) ⊗ₜ (𝔊.wittDagger 1 * I) := sorry

/-! ## §4: the bases `g^ν_μ` and their Appell property (pp. 11–13) -/

section Bases

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- **[BDeSL15, Proposition 7], p. 12, first item**: `M^{n,0}_{0,b}` has the basis
`z₁ᶜ^{k₁} ⋯ z_nᶜ^{k_n} I`, `k₁ + ⋯ + k_n = b` (the monomials of bidegree `(0, b)` times `I`), for a
vacuum with a projection `ρ` onto the spinors. -/
theorem proposition_7_zero {n : ℕ} {𝔊 : CliffordGens A (n + n)} {I : A} {ρ : A →ₗ[ℂ] A}
    (hV : SpinVacuum 𝔊 I ρ) (b : ℕ) :
    (∀ μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = 0 ∧ degZc μ = b},
      (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I ∈ hMonSpin 𝔊 (0 : ℕ) b ((n : ℤ) - (0 : ℕ)) ∧
        ρ.lTensor (HZPoly n) ((monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) = (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) ∧
    LinearIndependent ℂ (fun μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = 0 ∧ degZc μ = b} =>
      (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) ∧
    ∀ G ∈ hMonSpin 𝔊 (0 : ℕ) b ((n : ℤ) - (0 : ℕ)), ρ.lTensor (HZPoly n) G = G →
      G ∈ Submodule.span ℂ (Set.range fun μ : {μ : Fin (n + n) →₀ ℕ // degZ μ = 0 ∧ degZc μ = b} =>
        (monomial μ.1 1 : HZPoly n) ⊗ₜ[ℂ] I) := sorry

/-- **[BDeSL15, Proposition 7], p. 12, second item**: `M^{n,n}_{a,0}` has the basis
`z₁^{k₁} ⋯ z_n^{k_n} 𝔣†_ν I`, `k₁ + ⋯ + k_n = a`, `ν = (n, n − 1, …, 1)` the only chain with `r_n = n`
(`𝔣†_ν I = 𝔣_n† ⋯ 𝔣₁† I`), for a vacuum with a projection `ρ` onto the spinors, `n = k + 1`. -/
theorem proposition_7_top {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (a : ℕ) (y : SGTP k (k + 1) 0 0) :
    Fintype.card (SGTP k (k + 1) 0 0) = 1 ∧
    (∀ μ : {μ : Fin (k + 1 + (k + 1)) →₀ ℕ // degZ μ = a ∧ degZc μ = 0},
      (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y ∈
        hMonSpin 𝔊 a (0 : ℕ) (((k + 1 : ℕ) : ℤ) - (k + 1 : ℕ)) ∧
      ρ.lTensor (HZPoly (k + 1)) ((monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) =
        (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) ∧
    LinearIndependent ℂ (fun μ : {μ : Fin (k + 1 + (k + 1)) →₀ ℕ // degZ μ = a ∧ degZc μ = 0} =>
      (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) ∧
    ∀ G ∈ hMonSpin 𝔊 a (0 : ℕ) (((k + 1 : ℕ) : ℤ) - (k + 1 : ℕ)), ρ.lTensor (HZPoly (k + 1)) G = G →
      G ∈ Submodule.span ℂ (Set.range fun μ : {μ : Fin (k + 1 + (k + 1)) →₀ ℕ //
        degZ μ = a ∧ degZc μ = 0} => (monomial μ.1 1 : HZPoly (k + 1)) ⊗ₜ[ℂ] spNu 𝔊 I y) := sorry

/-- **[BDeSL15, Proposition 7], p. 12**, `n = k + 1`, for a vacuum `I` with a projection `ρ` onto the
spinors (`SpinVacuum`): the `g^ν_μ = X^{n,r_n,r_{n−1}}_{a_n,b_n,a_{n−1},b_{n−1}} ⋯ g^{r₁}_{a₁,b₁}` of the
patterns with top `(r, a, b)` lie in `M^{n,r}_{a,b}` with values in the range of `ρ`, are linearly
independent and span the `ρ`-fixed part of `M^{n,r}_{a,b}`. -/
theorem proposition_7 {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A}
    (hV : SpinVacuum 𝔊 I ρ) (r a b : ℕ) :
    (∀ y : SGTP k r a b, spB 𝔊 I y ∈ hMonSpin 𝔊 a b (((k + 1 : ℕ) : ℤ) - r) ∧
      ρ.lTensor (HZPoly (k + 1)) (spB 𝔊 I y) = spB 𝔊 I y) ∧
    LinearIndependent ℂ (fun y : SGTP k r a b => spB 𝔊 I y) ∧
    ∀ G ∈ hMonSpin 𝔊 a b (((k + 1 : ℕ) : ℤ) - r), ρ.lTensor (HZPoly (k + 1)) G = G →
      G ∈ Submodule.span ℂ (Set.range fun y : SGTP k r a b => spB 𝔊 I y) := sorry

/-- **[BDeSL15, Proposition 7], p. 12**, in the spinor space `ℂ_{2n} I`: the `g^ν_μ` form a basis of
`M^{n,r}_{a,b}`. -/
theorem proposition_7_model (k r a b : ℕ) :
    (∀ y : SGTP k r a b, spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem y ∈
        hMonSpin (complexEucGens (k + 1 + (k + 1))) a b (((k + 1 : ℕ) : ℤ) - r) ⊓
          hSpinorVal (n := k + 1) (complexEucGens (k + 1 + (k + 1))).hermIdem) ∧
      LinearIndependent ℂ (fun y : SGTP k r a b =>
        spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem y) ∧
      hMonSpin (complexEucGens (k + 1 + (k + 1))) a b (((k + 1 : ℕ) : ℤ) - r) ⊓
          hSpinorVal (n := k + 1) (complexEucGens (k + 1 + (k + 1))).hermIdem ≤
        Submodule.span ℂ (Set.range fun y : SGTP k r a b =>
          spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem y) := sorry

/-- **[BDeSL15, Proposition 8 (i)], p. 12**, `n = k + 2`: `∂_{z_n} g^ν_μ = a g^ν_{(a−1,b)μ̲}` if
`a > a_{n−1}`, the pattern `(a − 1, b)μ̲` having the rows of `μ` with `a_n` lowered by one;
`∂_{z_n} g^ν_μ = 0` if `a = a_{n−1}`. -/
theorem proposition_8_i {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b) :
    (∀ h : (y.step.1 : ℕ) < a, (hPolyDW 𝔊).dz (Fin.last (k + 1)) (spB 𝔊 I y) =
        (a : ℂ) • spB 𝔊 I (y.lowerA h) ∧
      (y.lowerA h).rowA = Function.update y.rowA (Fin.last (k + 1)) (a - 1) ∧
      (y.lowerA h).rowB = y.rowB ∧ (y.lowerA h).rowR = y.rowR) ∧
    ((y.step.1 : ℕ) = a → (hPolyDW 𝔊).dz (Fin.last (k + 1)) (spB 𝔊 I y) = 0) := sorry

/-- **[BDeSL15, Proposition 8 (ii)], p. 12**, `n = k + 2`: `∂_{z_nᶜ} g^ν_μ = b g^ν_{(a,b−1)μ̲}` if
`b > b_{n−1}`; `∂_{z_nᶜ} g^ν_μ = 0` if `b = b_{n−1}`. -/
theorem proposition_8_ii {k : ℕ} {𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP (k + 1) r a b) :
    (∀ h : (y.step.2.1 : ℕ) < b, (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (spB 𝔊 I y) =
        (b : ℂ) • spB 𝔊 I (y.lowerB h) ∧
      (y.lowerB h).rowB = Function.update y.rowB (Fin.last (k + 1)) (b - 1) ∧
      (y.lowerB h).rowA = y.rowA ∧ (y.lowerB h).rowR = y.rowR) ∧
    ((y.step.2.1 : ℕ) = b → (hPolyDW 𝔊).dzc (Fin.last (k + 1)) (spB 𝔊 I y) = 0) := sorry

/-- **[BDeSL15, Proposition 8 (iii)], p. 12**: `∂_μ g^ν_μ = μ! 𝔣†_ν`, `μ! = a! b!`,
`𝔣†_ν = (𝔣_n†)^{r−r_{n−1}} ⋯ (𝔣₁†)^{r₁} I`. -/
theorem proposition_8_iii {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A}
    {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) {r a b : ℕ} (y : SGTP k r a b) :
    hzPolyOp A (gtDerivOp k id y.rowA y.rowB) (spB 𝔊 I y) =
      ((a.factorial * b.factorial : ℕ) : ℂ) • ((1 : HZPoly (k + 1)) ⊗ₜ spNu 𝔊 I y) := sorry

/-- **[BDeSL15, Remark 4], p. 12**: the `𝔣†_ν`, `r_n = r`, form a basis of the spinors of degree `r`,
the range of `ρ` where `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` acts as `r`. -/
theorem remark_4 {k : ℕ} {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A}
    (hV : SpinVacuum 𝔊 I ρ) (r : ℕ) :
    LinearIndependent ℂ (fun y : SGTP k r 0 0 => spNu 𝔊 I y) ∧
      Submodule.span ℂ (Set.range fun y : SGTP k r 0 0 => spNu 𝔊 I y) =
        LinearMap.range ρ ⊓ Module.End.eigenspace (LinearMap.mulLeft ℂ 𝔊.spinElt) r := sorry

/-- **[BDeSL15, Remark 4], p. 12**, in `ℂ_{2n} I`: the `𝔣†_ν I` form a basis of `S^r_n`. -/
theorem remark_4_model (k r : ℕ) :
    LinearIndependent ℂ (fun y : SGTP k r 0 0 =>
        spNu (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem y) ∧
      Submodule.span ℂ (Set.range fun y : SGTP k r 0 0 =>
          spNu (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem y) =
        spinorPart (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem
          (((k + 1 : ℕ) : ℤ) - r) := sorry

/-- **[BDeSL15, Proposition 7], p. 12, the orthogonality**, `n = k + 1`: for `A` with a basis whose
form `(x, y)_b = ∑ᵢ x̄ᵢ yᵢ` makes the generators skew and a vacuum `I` with a projection onto the
spinors, the `g^ν_μ` of different patterns with top `(r, a, b)` are orthogonal for the sphere pairing
`⟨P, Q⟩_σ = ∫_{S^{2n−1}} (P, Q)_b dσ`. -/
theorem proposition_7_orthogonal {ι : Type*} [Fintype ι] (b' : Module.Basis ι ℂ A) {k : ℕ}
    {𝔊 : CliffordGens A (k + 1 + (k + 1))} {I : A} {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ)
    (hG : ∀ a x y, basisInner b' (𝔊.G a * x) y = -basisInner b' x (𝔊.G a * y)) {r a b : ℕ}
    (p q : SGTP k r a b) (h : p ≠ q) :
    ∫ ω, basisInner b' (hPolyFn b' (spB 𝔊 I p) (euclideanSpaceEquiv (k + 1 + (k + 1)) ω))
      (hPolyFn b' (spB 𝔊 I q) (euclideanSpaceEquiv (k + 1 + (k + 1)) ω))
      ∂sphereMeasure (k + 1 + (k + 1)) = 0 := sorry

end Bases

/-- **[BDeSL15, Proposition 7], p. 12, the orthogonality, in `ℂ_{2n} I`**: the `g^ν_μ` of different
patterns with top `(r, a, b)` are orthogonal for the `L²`-inner product on `S^{2n−1}` built on the
`h`-inner product, `∫_{S^{2n−1}} [g^ν_μ(ω)† g^{ν'}_{μ'}(ω)]₀ dσ(ω) = 0`, `n = k + 1`. -/
theorem proposition_7_orthogonal_model (k : ℕ) {r a b : ℕ} (p q : SGTP k r a b) (h : p ≠ q) :
    ∫ ω, hermInner
        (hPolyFn (cliffordCBasis (k + 1 + (k + 1)))
          (spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem p)
          (euclideanSpaceEquiv (k + 1 + (k + 1)) ω))
        (hPolyFn (cliffordCBasis (k + 1 + (k + 1)))
          (spB (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem q)
          (euclideanSpaceEquiv (k + 1 + (k + 1)) ω)) ∂sphereMeasure (k + 1 + (k + 1)) = 0 := sorry

/-- **[BDeSL15, Remark 4], p. 12**, with the `h`-inner product of `ℂ_{2n}`: the basis `𝔣†_ν I` of
`S^r_n` is orthogonal, each `𝔣†_ν I` with the norm of `I`. -/
theorem remark_4_orthogonal (k r : ℕ) :
    (∀ ν : SGTP k r 0 0,
      hermInner (spNu (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem ν)
        (spNu (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem ν) =
      hermInner (complexEucGens (k + 1 + (k + 1))).hermIdem (complexEucGens (k + 1 + (k + 1))).hermIdem) ∧
    ∀ ν ν' : SGTP k r 0 0, ν ≠ ν' →
      hermInner (spNu (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem ν)
        (spNu (complexEucGens (k + 1 + (k + 1))) (complexEucGens (k + 1 + (k + 1))).hermIdem ν') = 0 := sorry

/-- **[BDeSL15, §4], p. 13**: the `g^ν_μ` of all patterns `(ν, μ)` with `r_n = r` (all tops
`(a, b)`) lie in the Bergman space `𝓐²(B_{2n}; S^r_n) = L²(B_{2n}; S^r_n) ∩ ker ∂`, are nonzero and
mutually orthogonal in `L²(B_{2n}; S^r_n)`, and span a dense subspace of it, `n = k + 1`. -/
theorem monogenic_bergman_basis (k r : ℕ) :
    (∀ y, gSpinBall k r y ∈ spinBergman k r ∧ gSpinBall k r y ≠ 0) ∧
    (∀ y y', y ≠ y' → inner ℂ (gSpinBall k r y) (gSpinBall k r y') = 0) ∧
    ∀ G ∈ spinBergman k r,
      G ∈ (Submodule.span ℂ (Set.range (gSpinBall k r))).topologicalClosure := sorry

/-- **[BDeSL15, Theorem 2], p. 13**, with the coefficients corrected: every `G` of the Bergman space
`𝓐²(B_{2n}; S^r_n)`, `n = k + 1`, is the sum of its orthogonal series
`G = ∑_{μ,ν} t^{r,ν}_μ[G] g^{r,ν}_μ` in `L²(B_{2n}; S^r_n)`, with
`t^{r,ν}_μ[G] = ⟨G, g^{r,ν}_μ⟩/‖g^{r,ν}_μ‖²` (the printed `∂_μ G_{r,ν}(0)/μ!` is refuted in
`theorem_2_printed`). -/
theorem theorem_2 (k r : ℕ) {G : SpinBallL2 k r} (hG : G ∈ spinBergman k r) :
    HasSum (fun y => (inner ℂ (gSpinBall k r y) G / (‖gSpinBall k r y‖ ^ 2 : ℂ)) • gSpinBall k r y)
      G := sorry

/-- **[BDeSL15, §4], p. 11, "the orthogonal basis polynomials of the spaces `M^{2,1}_{2,1}`,
`M^{2,0}_{2,1}` and `M^{2,1}_{1,1}`" as printed — false**: the second list consists of polynomials of
bidegree `(2, 0)` (it is headed `M^{2,1}_{2,0}`); in `ℂ₄ I`, `g^{1,1}_{2,0,2,0} = z₁² 𝔣₁† I` is not in
`M^{2,0}_{2,1}`. -/
theorem example_n2_spinor_printed :
    brX (complexEucGens (0 + 1 + 1 + (0 + 1 + 1))) 1 2 0 2 0
        ((z₁ ^ 2 : HZPoly (0 + 1 + 1)) ⊗ₜ
          ((complexEucGens (0 + 1 + 1 + (0 + 1 + 1))).wittDagger 0 *
            (complexEucGens (0 + 1 + 1 + (0 + 1 + 1))).hermIdem)) ∉
      hMonSpin (complexEucGens (0 + 1 + 1 + (0 + 1 + 1))) (2 : ℕ) (1 : ℕ) ((2 : ℕ) - (0 : ℕ)) := sorry

/-- **[BDeSL15, Theorem 2], p. 13, the coefficients `t^{r,ν̲}_μ[G] = ∂_μ G_{r,ν̲}(0)/μ!` as printed —
false for `n = 3`**: in `ℂ₆ I`, with `G = ∑_ν̲ G_{r,ν̲} 𝔣†_{r,ν̲}` (Remark 4), they do not expand
`G = g^{(1,0,0)}_{(1,1)(0,0)(0,0)} ∈ M^{3,1}_{1,1}` in the basis `g^ν_μ`: the coefficient of
`g^{(1,1,0)}_{(1,1)(0,1)(0,0)}` comes out as `∂_{z₃}∂_{z₂ᶜ} G_{(1,1,0)} = −½`. -/
theorem theorem_2_printed :
    ¬ ∀ G ∈ hMonSpin (complexEucGens (2 + 1 + (2 + 1))) (1 : ℕ) (1 : ℕ) (((2 + 1 : ℕ) : ℤ) - (1 : ℕ)) ⊓
        hSpinorVal (n := 2 + 1) (complexEucGens (2 + 1 + (2 + 1))).hermIdem,
      ∀ Gν : SGTP 2 1 0 0 → HZPoly (2 + 1),
        G = ∑ ν, Gν ν ⊗ₜ spNu (complexEucGens (2 + 1 + (2 + 1)))
          (complexEucGens (2 + 1 + (2 + 1))).hermIdem ν →
        G = ∑ y : SGTP 2 1 1 1, (eval 0 (gtDeriv 2 y.rowA y.rowB (Gν y.nu)) /
          ((Nat.factorial 1 * Nat.factorial 1 : ℕ) : ℂ)) •
            spB (complexEucGens (2 + 1 + (2 + 1))) (complexEucGens (2 + 1 + (2 + 1))).hermIdem y := sorry

end CliffordAnalysis.Comparator.BDeSL15
