/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.DiracWeyl.HermitianJacobiBasisTwo
public import ClassicalAnalysis.DiracWeyl.HermitianStepTwoBranching
public import CliffordAnalysis.Polynomial.SeparatelyMonogenicJacobi

/-!
# The comparator challenge: [BDeSLS15]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2015EmbeddingFactorsBranching.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open MvPolynomial ClassicalAnalysis TensorProduct

open Nat

namespace CliffordAnalysis.Comparator.BDeSLS15

/-! ## §3: the Fischer decomposition and Lemma 4.4 (pp. 4–5) -/

section Fischer

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSLS15, Theorem 1, (2)], p. 5**: `M_k(n) = ⨁_{a+b=k} ⨁_{r=0}^n M^r_{a,b}(n) ⊕
⨁_{a+b=k−1} ⨁_{r=1}^{n−1} ((b + n − r) z + (a + r) z†) M^r_{a,b}(n)`, both sums direct. -/
theorem theorem_1 (k : ℤ) :
    hMonDeg 𝔊 k = (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r)) ⊔
        (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) ∧
      Disjoint (⨆ a ∈ Finset.Icc 0 k, ⨆ r ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) (n - r))
        (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ r ∈ Finset.Icc 1 ((n : ℤ) - 1),
          (hMonSpin 𝔊 a (k - a - 1) (n - r)).map (hPsiR 𝔊 a (k - a - 1) r)) ∧
      iSupIndep (fun x : ℤ × ℤ × ℤ => hMonSpin 𝔊 x.1 x.2.1 x.2.2) := sorry

end Fischer

/-- **[BDeSLS15, Lemma 4.4 (i)] ([DSS92, pp. 260–262], recalled), p. 5**: for `s = k + ℓ + 2N + 2`
and `f ∈ M⁺_{(k,ℓ)}`, the factor `S_{s,k,ℓ} f` (the library's `jacobiFactorEven`, `(−1)^{N+1}` times
the printed one with Clifford squares) is monogenic of degree `s`. -/
theorem lemma_4_4_i {m : ℕ} {S T : Finset (Fin m)} {k l : ℕ} {f : CliffordPolynomial m}
    (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (N : ℕ) {s : ℕ} (hs : s = k + l + 2 * (N + 1)) :
    jacobiFactorEven S T k l N f ∈ homogeneousMonogenicSubmodule m s := sorry

/-- **[BDeSLS15, Lemma 4.4 (ii)] ([DSS92, pp. 260–262], recalled and corrected), p. 5**: for
`s = k + ℓ + 2N + 1` and `f ∈ M⁺_{(k,ℓ)}`, the corrected factor `S_{s,k,ℓ} f` (`jacobiFactorOdd`) is
monogenic of degree `s`. -/
theorem lemma_4_4_ii {m : ℕ} {S T : Finset (Fin m)} {k l : ℕ} {f : CliffordPolynomial m}
    (hST : Disjoint S T) (hcov : S ∪ T = Finset.univ)
    (hf : f ∈ separatelyMonogenicSubmodule S T k l) (N : ℕ) {s : ℕ} (hs : s = k + l + 2 * N + 1) :
    jacobiFactorOdd S T k l N f ∈ homogeneousMonogenicSubmodule m s := sorry

/-! ## §3: Theorem 2, the Euclidean step-two branching (pp. 5–7) -/

section StepTwo

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1)))

/-- **[BDeSLS15, Theorem 2, (3)], p. 5**: `M_N(n) = ⨁_{0≤i+j≤N} S_{N−j−i,j,i} z_nᶜ^j M_i(n − 1) ⊕
S_{N−j−i,j,i} z_n^j 𝔣_n† M_i(n − 1)`, with `S_{2ℓ,j,i}`, `S_{2ℓ+1,j,i}` of (4)–(5): the sum spans
and is direct. -/
theorem theorem_2 (N : ℕ) :
    hMonDeg 𝔊 (N : ℤ) = ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1 - i),
      ((eucSub 𝔊 i).map (eucA 𝔊 N i j) ⊔ (eucSub 𝔊 i).map (eucC 𝔊 N i j)) ∧
    ∀ M M' : ℕ → ℕ → HPoly A (k + 1 + 1), (∀ i j, M i j ∈ eucSub 𝔊 i) →
      (∀ i j, M' i j ∈ eucSub 𝔊 i) →
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1 - i),
        (eucA 𝔊 N i j (M i j) + eucC 𝔊 N i j (M' i j)) = 0 →
      ∀ i j, i + j ≤ N → M i j = 0 ∧ M' i j = 0 := sorry

/-- **[BDeSLS15, §3], p. 6**, `k = 0`: `M_0(n) = M_0(n − 1) ⊕ 𝔣_n† M_0(n − 1)`, the summands of
(3) being `1` and `𝔣_n†`. -/
theorem theorem_2_k_zero :
    eucA 𝔊 0 0 0 = 1 ∧ eucC 𝔊 0 0 0 = (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

/-- **[BDeSLS15, §3], p. 6**, `k = 1`: `M_1(n) = (z̲ − z̲† − (n − 1)(𝔣_n z_n − 𝔣_n† z_nᶜ)) M_0(n − 1)
⊕ (…) 𝔣_n† M_0(n − 1) ⊕ M_1(n − 1) ⊕ 𝔣_n† M_1(n − 1) ⊕ z_nᶜ M_0(n − 1) ⊕ z_n 𝔣_n† M_0(n − 1)`,
by its summand operators. -/
theorem theorem_2_k_one :
    (eucA 𝔊 1 0 0 = xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊 ∧
      eucC 𝔊 1 0 0 = (xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 1 1 0 = 1 ∧ eucC 𝔊 1 1 0 = (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 1 0 1 = hzMulOp A (X (zcLastVar (k + 1))) ∧
      eucC 𝔊 1 0 1 = hzMulOp A (X (zLastVar (k + 1))) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) := sorry

/-- **[BDeSLS15, §3], p. 6**, `k = 2`, twelve terms, by their summand operators: the factors
`(n − 1) z_n z_nᶜ − |z̲|² − (𝔣_n z_n − 𝔣_n† z_nᶜ)(z̲ − z̲†)` on `M_0(n − 1)`,
`z̲ − z̲† − n(𝔣_n z_n − 𝔣_n† z_nᶜ)` on `M_1(n − 1)`, `(2(z̲ − z̲†) − (n − 1)(𝔣_n z_n − 𝔣_n† z_nᶜ)) z_nᶜ`
on `M_0(n − 1)`, `1` on `M_2(n − 1)`, `z_nᶜ` on `M_1(n − 1)`, `z_nᶜ²` on `M_0(n − 1)`, and the same
with `z_n^j 𝔣_n†` for `z_nᶜ^j`. -/
theorem theorem_2_k_two :
    (eucA 𝔊 2 0 0 = hzMulOp A (((k : ℂ) + 1) • (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) -
        zlNormSq (k + 1)) - fzOp 𝔊 * xlOp 𝔊 ∧
      eucC 𝔊 2 0 0 = (hzMulOp A (((k : ℂ) + 1) • (X (zLastVar (k + 1)) * X (zcLastVar (k + 1))) -
        zlNormSq (k + 1)) - fzOp 𝔊 * xlOp 𝔊) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 2 1 0 = xlOp 𝔊 - ((k : ℂ) + 2) • fzOp 𝔊 ∧
      eucC 𝔊 2 1 0 = (xlOp 𝔊 - ((k : ℂ) + 2) • fzOp 𝔊) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 2 0 1 = ((2 : ℂ) • xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊) * hzMulOp A (X (zcLastVar (k + 1))) ∧
      eucC 𝔊 2 0 1 = ((2 : ℂ) • xlOp 𝔊 - ((k : ℂ) + 1) • fzOp 𝔊) * hzMulOp A (X (zLastVar (k + 1))) *
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 2 2 0 = 1 ∧ eucC 𝔊 2 2 0 = (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 2 1 1 = hzMulOp A (X (zcLastVar (k + 1))) ∧
      eucC 𝔊 2 1 1 = hzMulOp A (X (zLastVar (k + 1))) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
    (eucA 𝔊 2 0 2 = hzMulOp A (X (zcLastVar (k + 1)) ^ 2) ∧
      eucC 𝔊 2 0 2 = hzMulOp A (X (zLastVar (k + 1)) ^ 2) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) := sorry

/-- **[BDeSLS15, (7)], p. 7**: (3) with each `M_i(n − 1)` decomposed by (2) for `n − 1`,
`M_i(n − 1) = ⨁_{c+d=i} ⨁_{r=0}^{n−1} M^r_{c,d}(n − 1) ⊕
⨁_{c+d=i−1} ⨁_{r=1}^{n−2} ((d + n − 1 − r) z̲ + (c + r) z̲†) M^r_{c,d}(n − 1)`. -/
theorem equation_7 (N : ℕ) :
    (∀ i : ℕ, eucSub 𝔊 i =
      (⨆ c ∈ Finset.range (i + 1), ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) ⊔
        (⨆ c ∈ Finset.range i, ⨆ r ∈ Finset.Icc 1 k,
          (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r))) ∧
    hMonDeg 𝔊 (N : ℤ) = ⨆ i ∈ Finset.range (N + 1), ⨆ j ∈ Finset.range (N + 1 - i),
      (((⨆ c ∈ Finset.range (i + 1), ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) ⊔
        (⨆ c ∈ Finset.range i, ⨆ r ∈ Finset.Icc 1 k,
          (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r))).map (eucA 𝔊 N i j) ⊔
      ((⨆ c ∈ Finset.range (i + 1), ⨆ r ∈ Finset.range (k + 2), brSub 𝔊 c (i - c) r) ⊔
        (⨆ c ∈ Finset.range i, ⨆ r ∈ Finset.Icc 1 k,
          (brSub 𝔊 c (i - 1 - c) r).map (psiOp 𝔊 c (i - 1 - c) r))).map (eucC 𝔊 N i j)) := sorry

end StepTwo

/-! ## §3: the embedding factors of Theorem 3 (pp. 6–9) -/

section Branching

variable {A : Type*} [Ring A] [Algebra ℂ A] {k : ℕ} (𝔊 : CliffordGens A (k + 1 + 1 + (k + 1 + 1)))

/-- **[BDeSLS15, Theorem 3 (i)], p. 8**: for `a = c + ℓ`, `b = d + ℓ + j`, on `M^r_{c,d}(n − 1)`,
`X^{r,r}_{a,b;c,d} = (ℓ + n + c + d − 1)(c + r) S_{2ℓ,j,c+d} z_nᶜ^j +
S_{2ℓ−1,j,c+d+1} z_nᶜ^j ((d + n − 1 − r) z̲ + (c + r) z̲†)` is `(ℓ + N)! (ℓ + j)! c! d!/(a! b! N!)
(ℓ + N + 1)(c + r)` times [BDeSL15]'s `X^{n,r,r}_{a,b,c,d}`, `N = c + d + n − 2`. -/
theorem theorem_3_i {r c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d r)
    (hcr : (c : ℂ) + r ≠ 0) :
    jbX 𝔊 r c d l j M = ((((Nat.factorial (l + (c + d + k))) * (Nat.factorial (l + j)) *
        c.factorial * d.factorial : ℕ) : ℂ) /
        (((Nat.factorial (c + l)) * (Nat.factorial (d + (l + j))) *
            (Nat.factorial (c + d + k)) : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((c : ℂ) + r))) •
      brX 𝔊 r (c + l) (d + (l + j)) c d M := sorry

/-- **[BDeSLS15, Theorem 3 (ii)], p. 8**: for `a = c + ℓ`, `b = d + ℓ + j`, `j ≥ 1`, on
`M^{r−1}_{c,d}(n − 1)`, `r = s + 1`, `X^{r,r−1}_{a,b;c,d} = (ℓ + j) S_{2ℓ,j−1,c+d+1} z_nᶜ^{j−1}
((d + n − r) z̲ + (c + r − 1) z̲†) − (d + n − r) S_{2ℓ+1,j−1,c+d} z_nᶜ^{j−1}` is
`−(ℓ + N)! (ℓ + j)! c! d!/(a! b! N!) (ℓ + N + 1)(d + n − r)` times [BDeSL15]'s
`X^{n,r,r−1}_{a,b,c,d}`. -/
theorem theorem_3_ii {s c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s)
    (hdr : (d : ℂ) + (k + 2) - (s + 1 : ℕ) ≠ 0) :
    jbXd 𝔊 (s + 1) c d l (j + 1) M = (-((((Nat.factorial (l + (c + d + k))) *
        (Nat.factorial (l + (j + 1))) * c.factorial * d.factorial : ℕ) : ℂ) /
        (((Nat.factorial (c + l)) * (Nat.factorial (d + (l + (j + 1)))) *
            (Nat.factorial (c + d + k)) : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((d : ℂ) + (k + 2) - (s + 1 : ℕ))))) •
      brXd 𝔊 (s + 1) (c + l) (d + (l + (j + 1))) c d M := sorry

/-- **[BDeSLS15, Theorem 3 (iii)], p. 9**: for `a = c + ℓ + j`, `j ≥ 1`, `b = d + ℓ`, on
`M^r_{c,d}(n − 1)`, `X^{r,r}_{a,b;c,d} = (ℓ + j) S_{2ℓ,j−1,c+d+1} z_n^{j−1} 𝔣_n†
((d + n − 1 − r) z̲ + (c + r) z̲†) − (c + r) S_{2ℓ+1,j−1,c+d} z_n^{j−1} 𝔣_n†` is
`(ℓ + N)! (ℓ + j)! c! d!/(a! b! N!) (ℓ + N + 1)(c + r)` times [BDeSL15]'s `X^{n,r,r}_{a,b,c,d}`. -/
theorem theorem_3_iii {r c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d r)
    (hcr : (c : ℂ) + r ≠ 0) :
    jbXu 𝔊 r c d l (j + 1) M = ((((Nat.factorial (l + (c + d + k))) *
        (Nat.factorial (l + (j + 1))) * c.factorial * d.factorial : ℕ) : ℂ) /
        (((Nat.factorial (c + (l + (j + 1)))) * (Nat.factorial (d + l)) *
            (Nat.factorial (c + d + k)) : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((c : ℂ) + r))) •
      brX 𝔊 r (c + (l + (j + 1))) (d + l) c d M := sorry

/-- **[BDeSLS15, Theorem 3 (iv)], p. 9**: for `a = c + ℓ + j`, `b = d + ℓ`, on
`M^{r−1}_{c,d}(n − 1)`, `r = s + 1`, `X^{r,r−1}_{a,b;c,d} = (ℓ + n + c + d − 1)(d + n − r)
S_{2ℓ,j,c+d} z_n^j 𝔣_n† + S_{2ℓ−1,j,c+d+1} z_n^j 𝔣_n† ((d + n − r) z̲ + (c + r − 1) z̲†)` is
`(ℓ + N)! (ℓ + j)! c! d!/(a! b! N!) (ℓ + N + 1)(d + n − r)` times [BDeSL15]'s
`X^{n,r,r−1}_{a,b,c,d}`. -/
theorem theorem_3_iv {s c d l j : ℕ} {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 c d s)
    (hdr : (d : ℂ) + (k + 2) - (s + 1 : ℕ) ≠ 0) :
    jbXdu 𝔊 (s + 1) c d l j M = ((((Nat.factorial (l + (c + d + k))) * (Nat.factorial (l + j)) *
        c.factorial * d.factorial : ℕ) : ℂ) /
        (((Nat.factorial (c + (l + j))) * (Nat.factorial (d + l)) *
            (Nat.factorial (c + d + k)) : ℕ) : ℂ) *
          (((l : ℂ) + (c + d + k) + 1) * ((d : ℂ) + (k + 2) - (s + 1 : ℕ)))) •
      brXd 𝔊 (s + 1) (c + (l + j)) (d + l) c d M := sorry

/-- **[BDeSLS15, Theorem 3, (8)], p. 8**, and (6), p. 7, `n = k + 2`, `0 < r = s + 1 < n`:
`M^r_{a,b}(n) = ⨁_{c ≤ a} ⨁_{d ≤ b} X^{r,r}_{a,b;c,d} M^r_{c,d}(n − 1) ⊕
X^{r,r−1}_{a,b;c,d} M^{r−1}_{c,d}(n − 1)`, the sum spanning and direct. -/
theorem theorem_3 {s : ℕ} (hs : s ≤ k) (a b : ℕ) :
    hMonSpin 𝔊 a b (((k + 1 + 1 : ℕ) : ℤ) - (s + 1 : ℕ)) =
        ⨆ c ∈ Finset.range (a + 1), ⨆ d ∈ Finset.range (b + 1),
          ((brSub 𝔊 c d (s + 1)).map (thmX 𝔊 (s + 1) a b c d) ⊔
            (brSub 𝔊 c d s).map (thmXd 𝔊 (s + 1) a b c d)) ∧
      ∀ M M' : ℕ → ℕ → HPoly A (k + 1 + 1), (∀ c d, M c d ∈ brSub 𝔊 c d (s + 1)) →
        (∀ c d, M' c d ∈ brSub 𝔊 c d s) →
        ∑ c ∈ Finset.range (a + 1), ∑ d ∈ Finset.range (b + 1),
          (thmX 𝔊 (s + 1) a b c d (M c d) + thmXd 𝔊 (s + 1) a b c d (M' c d)) = 0 →
        ∀ c ≤ a, ∀ d ≤ b, M c d = 0 ∧ M' c d = 0 := sorry

/-- **[BDeSLS15, §3], p. 9**, `a = b = 0`: `X^{r,r}_{0,0;0,0} = (n − 1) r S_{0,0,0}`,
`S_{0,0,0} = 1`, `X^{r,r−1}_{0,0;0,0} = (n − 1)(n − r) S_{0,0,0} 𝔣_n†`, whence
`M^r_{0,0}(n) = M^r_{0,0}(n − 1) ⊕ 𝔣_n† M^{r−1}_{0,0}(n − 1)`. -/
theorem example_zero_zero (r : ℕ) :
    thmX 𝔊 r 0 0 0 0 = (((k : ℂ) + 1) * r) • sEven 𝔊 0 0 0 ∧ sEven 𝔊 0 0 0 = 1 ∧
      thmXd 𝔊 r 0 0 0 0 = (((k : ℂ) + 1) * ((k : ℂ) + 2 - r)) •
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

/-- **[BDeSLS15, §3], p. 9**, `(a, b) = (1, 0)`: `X^{r,r}_{1,0;0,0} = (n − 1)(𝔣_n† z̲ + r z_n)` on
`M^r_{0,0}(n − 1)`, `X^{r,r−1}_{1,0;0,0} = (n − 1)(n − r) z_n 𝔣_n†`, `X^{r,r}_{1,0;1,0} = n(r + 1)`,
`X^{r,r−1}_{1,0;1,0} = n(n − r) 𝔣_n†`. -/
theorem example_one_zero (r : ℕ) {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 0 0 r) :
    thmX 𝔊 r 1 0 0 0 M = ((k : ℂ) + 1) •
        ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1))
            ((DiracWeylSystem.restrictLast (hPolyDW 𝔊)).hz M) +
          (r : ℂ) • hzMulOp A (X (zLastVar (k + 1))) M) ∧
      thmXd 𝔊 r 1 0 0 0 = (((k : ℂ) + 1) * ((k : ℂ) + 2 - r)) •
        (hzMulOp A (X (zLastVar (k + 1))) * (hPolyDW 𝔊).wittDagger (Fin.last (k + 1))) ∧
      thmX 𝔊 r 1 0 1 0 = (((k : ℂ) + 2) * (r + 1)) • 1 ∧
      thmXd 𝔊 r 1 0 1 0 = (((k : ℂ) + 2) * ((k : ℂ) + 2 - r)) •
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

/-- **[BDeSLS15, §3], p. 9**, `(a, b) = (0, 1)`, `r = s + 1`: `X^{r,r}_{0,1;0,0} = (n − 1) r z_nᶜ`,
`X^{r,r−1}_{0,1;0,0} = (n − 1)(z̲† − (n − r) z_nᶜ 𝔣_n†)` on `M^{r−1}_{0,0}(n − 1)`,
`X^{r,r}_{0,1;0,1} = n r`, `X^{r,r−1}_{0,1;0,1} = n(n − r + 1) 𝔣_n†`. -/
theorem example_zero_one (s : ℕ) {M : HPoly A (k + 1 + 1)} (hM : M ∈ brSub 𝔊 0 0 s) :
    thmX 𝔊 (s + 1) 0 1 0 0 = (((k : ℂ) + 1) * (s + 1 : ℕ)) • hzMulOp A (X (zcLastVar (k + 1))) ∧
      thmXd 𝔊 (s + 1) 0 1 0 0 M = ((k : ℂ) + 1) •
        ((DiracWeylSystem.restrictLast (hPolyDW 𝔊)).hzDagger M -
          ((k : ℂ) + 2 - (s + 1 : ℕ)) • hzMulOp A (X (zcLastVar (k + 1)))
            ((hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) M)) ∧
      thmX 𝔊 (s + 1) 0 1 0 1 = (((k : ℂ) + 2) * (s + 1 : ℕ)) • 1 ∧
      thmXd 𝔊 (s + 1) 0 1 0 1 = (((k : ℂ) + 2) * ((k : ℂ) + 2 - (s + 1 : ℕ) + 1)) •
        (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

/-- **[BDeSLS15, Remark 2], p. 10**: for `r = 0`, `M^0_{0,b}(n) = ⨁_{d ≤ b} z_nᶜ^{b−d} M^0_{0,d}(n − 1)`
and for `r = n`, `M^n_{a,0}(n) = ⨁_{c ≤ a} z_n^{a−c} 𝔣_n† M^{n−1}_{c,0}(n − 1)`, through
[BDeSL15]'s factors `C(b, d) z_nᶜ^{b−d}`, `C(a, c) z_n^{a−c} 𝔣_n†`: the sums span and are direct. -/
theorem remark_2 (a b : ℕ) :
    hMonSpin 𝔊 (0 : ℕ) b (((k + 1 + 1 : ℕ) : ℤ) - (0 : ℕ)) ≤
        ⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (brX 𝔊 0 0 b 0 d) ∧
      (∀ M : ℕ → HPoly A (k + 1 + 1), (∀ d, M d ∈ brSub 𝔊 0 d 0) →
        ∑ d ∈ Finset.range (b + 1), brX 𝔊 0 0 b 0 d (M d) = 0 → ∀ d ≤ b, M d = 0) ∧
      hMonSpin 𝔊 a (0 : ℕ) (((k + 1 + 1 : ℕ) : ℤ) - (k + 1 + 1 : ℕ)) ≤
        ⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 (k + 1)).map (brXd 𝔊 (k + 1 + 1) a 0 c 0) ∧
      (∀ M : ℕ → HPoly A (k + 1 + 1), (∀ c, M c ∈ brSub 𝔊 c 0 (k + 1)) →
        ∑ c ∈ Finset.range (a + 1), brXd 𝔊 (k + 1 + 1) a 0 c 0 (M c) = 0 → ∀ c ≤ a, M c = 0) ∧
      (∀ d ≤ b, brX 𝔊 0 0 b 0 d =
        hzMulOp A (((b.choose d : ℕ) : ℂ) • X (zcLastVar (k + 1)) ^ (b - d))) ∧
      ∀ c ≤ a, brXd 𝔊 (k + 1 + 1) a 0 c 0 =
        hzMulOp A (((a.choose c : ℕ) : ℂ) • X (zLastVar (k + 1)) ^ (a - c)) *
          (hPolyDW 𝔊).wittDagger (Fin.last (k + 1)) := sorry

end Branching

/-! ## §4.2: the polynomials `Q^{α,β}_l` (p. 14) -/

/-- **[BDeSLS15, Proposition 1 (i)], p. 14**, for `z̲ = (z₁, …, z_{n−1})`, `l + 1` for `l`:
`∂_{zⱼ} Q^{α,β}_{l+1} = −(l + 1 + β) zⱼᶜ Q^{α+1,β}_l`. -/
theorem proposition_1_i (m l : ℕ) (α β : ℝ) (j : Fin m) :
    pderiv (zlVar m j) (hjq m (l + 1) α β) =
      (-(((l : ℝ) + 1 + β : ℝ) : ℂ)) • (X (zlcVar m j) * hjq m l (α + 1) β) := sorry

/-- **[BDeSLS15, Proposition 1 (ii)], p. 14**:
`∂_{zⱼᶜ} Q^{α,β}_{l+1} = −(l + 1 + β) zⱼ Q^{α+1,β}_l`. -/
theorem proposition_1_ii (m l : ℕ) (α β : ℝ) (j : Fin m) :
    pderiv (zlcVar m j) (hjq m (l + 1) α β) =
      (-(((l : ℝ) + 1 + β : ℝ) : ℂ)) • (X (zlVar m j) * hjq m l (α + 1) β) := sorry

/-- **[BDeSLS15, Proposition 1 (iii)], p. 14**:
`∂_{z_n} Q^{α,β}_{l+1} = (l + 1 + α) z_nᶜ Q^{α,β+1}_l`. -/
theorem proposition_1_iii (m l : ℕ) (α β : ℝ) :
    pderiv (zLastVar m) (hjq m (l + 1) α β) =
      ((((l : ℝ) + 1 + α : ℝ) : ℂ)) • (X (zcLastVar m) * hjq m l α (β + 1)) := sorry

/-- **[BDeSLS15, Proposition 1 (iv)], p. 14**:
`∂_{z_nᶜ} Q^{α,β}_{l+1} = (l + 1 + α) z_n Q^{α,β+1}_l`. -/
theorem proposition_1_iv (m l : ℕ) (α β : ℝ) :
    pderiv (zcLastVar m) (hjq m (l + 1) α β) =
      ((((l : ℝ) + 1 + α : ℝ) : ℂ)) • (X (zLastVar m) * hjq m l α (β + 1)) := sorry

/-- **[BDeSLS15, Proposition 1 (v)], p. 14**, `l + 1` for `l`, `x = −z₁z₁ᶜ`, `y = z₂z₂ᶜ`:
`β Q^{α,β}_{l+1} + (l + 1 + α) y Q^{α,β+1}_l = (l + 1 + β) Q^{α,β−1}_{l+1}`. -/
theorem proposition_1_v {R : Type*} [CommRing R] [Algebra ℝ R] (l : ℕ) (α β : ℝ) (x y : R) :
    β • jacQ (l + 1) α β x y + ((l : ℝ) + 1 + α) • (y * jacQ l α (β + 1) x y) =
      ((l : ℝ) + 1 + β) • jacQ (l + 1) α (β - 1) x y := sorry

/-- **[BDeSLS15, Proposition 1 (vi)], p. 14**:
`α Q^{α,β}_{l+1} + (l + 1 + β) x Q^{α+1,β}_l = (l + 1 + α) Q^{α−1,β}_{l+1}`. -/
theorem proposition_1_vi {R : Type*} [CommRing R] [Algebra ℝ R] (l : ℕ) (α β : ℝ) (x y : R) :
    α • jacQ (l + 1) α β x y + ((l : ℝ) + 1 + β) • (x * jacQ l (α + 1) β x y) =
      ((l : ℝ) + 1 + α) • jacQ (l + 1) (α - 1) β x y := sorry

/-- **[BDeSLS15, Corollary 1 (i)], p. 14**, `l + 1` for `l`: `P^{α,β}_l = −(l + α)/(l + 1 + β)
P^{α−2,β}_{l+1} + (α − 1)/(l + 1 + β) P^{α−1,β}_{l+1} − (β − 1)/(l + 1 + α) P^{α,β−1}_{l+1} +
(l + β)/(l + 1 + α) P^{α,β−2}_{l+1}`. -/
theorem corollary_1_i (l : ℕ) {α β : ℝ} (t : ℝ) (hα : (l : ℝ) + 1 + α ≠ 0)
    (hβ : (l : ℝ) + 1 + β ≠ 0) :
    (jacobiP l α β).eval t =
      -((l : ℝ) + α) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 2) β).eval t +
        (α - 1) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 1) β).eval t -
        (β - 1) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 1)).eval t +
        ((l : ℝ) + β) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 2)).eval t := sorry

/-- **[BDeSLS15, Corollary 1 (ii)], p. 14**: `t P^{α,β}_l = (l + α)/(l + 1 + β) P^{α−2,β}_{l+1} −
(α − 1)/(l + 1 + β) P^{α−1,β}_{l+1} − (β − 1)/(l + 1 + α) P^{α,β−1}_{l+1} +
(l + β)/(l + 1 + α) P^{α,β−2}_{l+1}`. -/
theorem corollary_1_ii (l : ℕ) {α β : ℝ} (t : ℝ) (hα : (l : ℝ) + 1 + α ≠ 0)
    (hβ : (l : ℝ) + 1 + β ≠ 0) :
    t * (jacobiP l α β).eval t =
      ((l : ℝ) + α) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 2) β).eval t -
        (α - 1) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 1) β).eval t -
        (β - 1) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 1)).eval t +
        ((l : ℝ) + β) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 2)).eval t := sorry

/-- **[BDeSLS15, Corollary 1 (iii)], p. 14**: `(1 + t)/2 P^{α,β}_l = −(β − 1)/(l + 1 + α)
P^{α,β−1}_{l+1} + (l + β)/(l + 1 + α) P^{α,β−2}_{l+1}`. -/
theorem corollary_1_iii (l : ℕ) {α : ℝ} (β t : ℝ) (hα : (l : ℝ) + 1 + α ≠ 0) :
    (1 + t) / 2 * (jacobiP l α β).eval t =
      -(β - 1) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 1)).eval t +
        ((l : ℝ) + β) / ((l : ℝ) + 1 + α) * (jacobiP (l + 1) α (β - 2)).eval t := sorry

/-- **[BDeSLS15, Corollary 1 (iv)], p. 14**: `(1 − t)/2 P^{α,β}_l = −(l + α)/(l + 1 + β)
P^{α−2,β}_{l+1} + (α − 1)/(l + 1 + β) P^{α−1,β}_{l+1}`. -/
theorem corollary_1_iv (l : ℕ) (α : ℝ) {β : ℝ} (t : ℝ) (hβ : (l : ℝ) + 1 + β ≠ 0) :
    (1 - t) / 2 * (jacobiP l α β).eval t =
      -((l : ℝ) + α) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 2) β).eval t +
        (α - 1) / ((l : ℝ) + 1 + β) * (jacobiP (l + 1) (α - 1) β).eval t := sorry

/-! ## §4: complex dimension 2 (pp. 10–17) -/

section Two

open Nat

variable {A : Type*} [Ring A] [Algebra ℂ A] {𝔊 : CliffordGens A (0 + 1 + 1 + (0 + 1 + 1))} {I : A}

/-- **[BDeSLS15, (9)], p. 11**, `n = 2`, `r = 1`: `M^1_{a,b}(2) = ⨁_{c≤a} X^{1,1}_{a,b;c,0} M^1_{c,0}(1) ⊕
⨁_{d≤b} X^{1,0}_{a,b;0,d} M^0_{0,d}(1)`, the sum spanning and direct. -/
theorem equation_9 (a b : ℕ) :
    hMonSpin 𝔊 a b (((0 + 1 + 1 : ℕ) : ℤ) - (1 : ℕ)) =
        (⨆ c ∈ Finset.range (a + 1), (brSub 𝔊 c 0 1).map (thmX 𝔊 1 a b c 0)) ⊔
          ⨆ d ∈ Finset.range (b + 1), (brSub 𝔊 0 d 0).map (thmXd 𝔊 1 a b 0 d) ∧
      ∀ M M' : ℕ → HPoly A (0 + 1 + 1), (∀ c, M c ∈ brSub 𝔊 c 0 1) → (∀ d, M' d ∈ brSub 𝔊 0 d 0) →
        ∑ c ∈ Finset.range (a + 1), thmX 𝔊 1 a b c 0 (M c) +
          ∑ d ∈ Finset.range (b + 1), thmXd 𝔊 1 a b 0 d (M' d) = 0 →
        (∀ c ≤ a, M c = 0) ∧ ∀ d ≤ b, M' d = 0 := sorry

/-- **[BDeSLS15, §4.1], pp. 11–13**, the explicit forms: on the generators `z₁^c 𝔣₁† I` of
`M^1_{c,0}(1)` and `z₁ᶜ^d I` of `M^0_{0,d}(1)` (for a vacuum, `𝔣ⱼ I = 0`), the embedding factors
`X^{1,1}_{a,b;c,0}` and `X^{1,0}_{a,b;0,d}` are nonzero multiples of `p_{a,b;c,0}` (`a − c ≤ b`),
`p̃_{a,b;c,0}` (`a − c > b`), `q_{a,b;0,d}` (`b − d ≤ a`), `q̃_{a,b;0,d}` (`b − d > a`). -/
theorem section_4_1 (hI : ∀ j, 𝔊.witt j * I = 0) (a b c d : ℕ) :
    (c ≤ a → a ≤ b + c → ∃ κ : ℂ, κ ≠ 0 ∧
      thmX 𝔊 1 a b c 0 ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = κ • jbP 𝔊 I a b c) ∧
    (b + c < a → ∃ κ : ℂ, κ ≠ 0 ∧
      thmX 𝔊 1 a b c 0 ((z₁ ^ c : HZPoly (0 + 1 + 1)) ⊗ₜ (𝔊.wittDagger 0 * I)) = κ • jbPt 𝔊 I a b c) ∧
    (d ≤ b → b ≤ a + d → ∃ κ : ℂ, κ ≠ 0 ∧
      thmXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) = κ • jbQ 𝔊 I a b d) ∧
    (a + d < b → ∃ κ : ℂ, κ ≠ 0 ∧
      thmXd 𝔊 1 a b 0 d ((z₁c ^ d : HZPoly (0 + 1 + 1)) ⊗ₜ I) = κ • jbQt 𝔊 I a b d) := sorry

/-- **[BDeSLS15, §4.2 and Corollary 2], pp. 13–15**: each basis polynomial `p`, `p̃`, `q`, `q̃` of
`M^1_{a,b}(2)` (`jbE`, named by the step `(c, d, e)` of its pattern) is a nonzero multiple of
[BDeSL15]'s `g^ν_μ`; for a vacuum with a projection `ρ` onto the spinors they are linearly
independent and span the `ρ`-fixed elements of `M^1_{a,b}(2)`. -/
theorem corollary_2 {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (a b : ℕ) :
    (∀ y : SGTP (0 + 1) 1 a b, ∃ κ : ℂ, κ ≠ 0 ∧ spB 𝔊 I y = κ • jbE 𝔊 I a b y.step) ∧
      LinearIndependent ℂ (fun y : SGTP (0 + 1) 1 a b => jbE 𝔊 I a b y.step) ∧
      ∀ G ∈ hMonSpin 𝔊 a b (((0 + 1 + 1 : ℕ) : ℤ) - (1 : ℕ)), ρ.lTensor (HZPoly (0 + 1 + 1)) G = G →
        G ∈ Submodule.span ℂ (Set.range fun y : SGTP (0 + 1) 1 a b => jbE 𝔊 I a b y.step) := sorry

/-- **[BDeSLS15, §4.2], p. 15**: the bases are the normalized embedding factors
`(a! b!)⁻¹ X^{1,1}_{a,b,c,0}(z₁^c 𝔣₁† I)` (`jbPn`) and `−(a! b!)⁻¹ X^{1,0}_{a,b,0,d}(z₁ᶜ^d I)` (`jbQn`) of
[BDeSL15]: `p`, `p̃`, `q`, `q̃` in their ranges. -/
theorem proposition_2_families (hI : ∀ j, 𝔊.witt j * I = 0) (a b c d : ℕ) :
    (c ≤ a → a ≤ b + c → jbPn 𝔊 I a b c = jbP 𝔊 I a b c) ∧ (b + c < a → jbPn 𝔊 I a b c = jbPt 𝔊 I a b c) ∧
      (d ≤ b → b ≤ a + d → jbQn 𝔊 I a b d = jbQ 𝔊 I a b d) ∧
      (a + d < b → jbQn 𝔊 I a b d = jbQt 𝔊 I a b d) := sorry

/-- **[BDeSLS15, Proposition 2], p. 16**, the derivatives in `z₂`, `z₂ᶜ`: `∂_{z₂} p_{a,b;c,0} =
p_{a−1,b;c,0}`, `∂_{z₂ᶜ} p_{a,b;c,0} = p_{a,b−1;c,0}` and the same for `q` (crossing to `p̃`, `q̃` where
the range changes), with `p_{a−1,b;a,0} = 0`, `q_{a,b−1;0,b} = 0`. -/
theorem proposition_2_z₂ (hI : ∀ j, 𝔊.witt j * I = 0) (a b c d : ℕ) :
    (1 ≤ a → (hPolyDW 𝔊).dz 1 (jbPn 𝔊 I a b c) = jbPn 𝔊 I (a - 1) b c) ∧
      (1 ≤ b → (hPolyDW 𝔊).dzc 1 (jbPn 𝔊 I a b c) = jbPn 𝔊 I a (b - 1) c) ∧
      (1 ≤ a → (hPolyDW 𝔊).dz 1 (jbQn 𝔊 I a b d) = jbQn 𝔊 I (a - 1) b d) ∧
      (1 ≤ b → (hPolyDW 𝔊).dzc 1 (jbQn 𝔊 I a b d) = jbQn 𝔊 I a (b - 1) d) ∧
      (a < c → jbPn 𝔊 I a b c = 0) ∧ (b < d → jbQn 𝔊 I a b d = 0) := sorry

/-- **[BDeSLS15, Proposition 2], pp. 16–17**, the derivative in `z₁`: `∂_{z₁} p_{a,b;c,0} =
p_{a−1,b;c−1,0}` (`c ≥ 1`), `∂_{z₁} p_{a,b;0,0} = −q_{a−1,b;0,0}` (`q̃` for `a ≤ b`),
`∂_{z₁} q_{a,b;0,d} = −q_{a−1,b;0,d+1}` (`d < b`), `∂_{z₁} q_{a,b;0,b} = 0`, for `p`, `p̃`, `q`, `q̃`
alike. -/
theorem proposition_2_z₁ (hI : ∀ j, 𝔊.witt j * I = 0) (a b c d : ℕ) :
    (1 ≤ c → c ≤ a → (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I a b c) = jbPn 𝔊 I (a - 1) b (c - 1)) ∧
      (1 ≤ a → (hPolyDW 𝔊).dz 0 (jbPn 𝔊 I a b 0) = -jbQn 𝔊 I (a - 1) b 0) ∧
      (1 ≤ a → d < b → (hPolyDW 𝔊).dz 0 (jbQn 𝔊 I a b d) = -jbQn 𝔊 I (a - 1) b (d + 1)) ∧
      (hPolyDW 𝔊).dz 0 (jbQn 𝔊 I a b b) = 0 := sorry

/-- **[BDeSLS15, Proposition 2], pp. 16–17**, the derivative in `z₁ᶜ`: `∂_{z₁ᶜ} p_{a,b;c,0} =
−p_{a,b−1;c+1,0}` (`c < a`), `∂_{z₁ᶜ} p_{a,b;a,0} = 0`, `∂_{z₁ᶜ} q_{a,b;0,d} = q_{a,b−1;0,d−1}`
(`d ≥ 1`), `∂_{z₁ᶜ} q_{a,b;0,0} = p_{a,b−1;0,0}` (`p̃` for `a ≥ b`). -/
theorem proposition_2_z₁c (hI : ∀ j, 𝔊.witt j * I = 0) (a b c d : ℕ) :
    (1 ≤ b → c < a → (hPolyDW 𝔊).dzc 0 (jbPn 𝔊 I a b c) = -jbPn 𝔊 I a (b - 1) (c + 1)) ∧
      (hPolyDW 𝔊).dzc 0 (jbPn 𝔊 I a b a) = 0 ∧
      (1 ≤ d → d ≤ b → (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I a b d) = jbQn 𝔊 I a (b - 1) (d - 1)) ∧
      (1 ≤ b → (hPolyDW 𝔊).dzc 0 (jbQn 𝔊 I a b 0) = jbPn 𝔊 I a (b - 1) 0) := sorry

/-- **[BDeSLS15, Proposition 2], p. 16, the bullet "`∂_{z₁} q_{a,b;0,d} = q_{a−1,b;0,d+1}`" for `a > b`
as printed — false**: it is `−q_{a−1,b;0,d+1}` (`proposition_2_z₁`); fails at `a = 2`, `b = 1`, `d = 0`
for any vacuum with a projection onto the spinors. -/
theorem proposition_2_z₁_q_printed {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) :
    ¬ ∀ a b d : ℕ, b < a → d < b →
      (hPolyDW 𝔊).dz 0 (jbQ 𝔊 I a b d) = jbQ 𝔊 I (a - 1) b (d + 1) := sorry

/-- **[BDeSLS15, Proposition 2], p. 17, the bullet "`∂_{z₁ᶜ} p_{a,b;c,0} = p_{a,b−1;c+1,0}`" for `a > b`,
`c = a − b, …, a − 1` as printed — false**: it is `−p_{a,b−1;c+1,0}`; fails at `a = 2`, `b = 1`, `c = 1`. -/
theorem proposition_2_z₁c_p_printed {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) :
    ¬ ∀ a b c : ℕ, b < a → a - b ≤ c → c < a →
      (hPolyDW 𝔊).dzc 0 (jbP 𝔊 I a b c) = jbP 𝔊 I a (b - 1) (c + 1) := sorry

/-- **[BDeSLS15, Proposition 2], p. 17, the bullet "`∂_{z₁} p_{a,a;0,0} = q̃_{a−1,a;0,0}`" as printed —
false**: it is `−q̃_{a−1,a;0,0}`; fails at `a = 1`. -/
theorem proposition_2_z₁_p_printed {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) :
    ¬ ∀ a : ℕ, 1 ≤ a → (hPolyDW 𝔊).dz 0 (jbP 𝔊 I a a 0) = jbQt 𝔊 I (a - 1) a 0 := sorry

/-- **[BDeSLS15, Proposition 2], the three corrected bullets**: for `a > b`, `d < b`,
`∂_{z₁} q_{a,b;0,d} = −q_{a−1,b;0,d+1}`; for `a > b`, `a − b ≤ c < a`, `∂_{z₁ᶜ} p_{a,b;c,0} =
−p_{a,b−1;c+1,0}`; for `a ≥ 1`, `∂_{z₁} p_{a,a;0,0} = −q̃_{a−1,a;0,0}`. -/
theorem proposition_2_corrected {ρ : A →ₗ[ℂ] A} (hV : SpinVacuum 𝔊 I ρ) (a b c d : ℕ) :
    (b < a → d < b → (hPolyDW 𝔊).dz 0 (jbQ 𝔊 I a b d) = -jbQ 𝔊 I (a - 1) b (d + 1)) ∧
      (b < a → a - b ≤ c → c < a →
        (hPolyDW 𝔊).dzc 0 (jbP 𝔊 I a b c) = -jbP 𝔊 I a (b - 1) (c + 1)) ∧
      (1 ≤ a → (hPolyDW 𝔊).dz 0 (jbP 𝔊 I a a 0) = -jbQt 𝔊 I (a - 1) a 0) := sorry

end Two

end CliffordAnalysis.Comparator.BDeSLS15
