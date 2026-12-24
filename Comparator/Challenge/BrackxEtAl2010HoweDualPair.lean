/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.DiracWeyl.HermitianHoweDecomposition
public import ClassicalAnalysis.DiracWeyl.DiracWeylCasimir
public import CliffordAnalysis.Polynomial.SpinorFischer

/-!
# The comparator challenge: [BDeSES10]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2010HoweDualPair.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open ClassicalAnalysis

open scoped TensorProduct

namespace CliffordAnalysis.Comparator.BDeSES10

/-! ## §2 ([BDeSES10, §2], pp. 3–7) -/

/-- **[BDeSES10, §2], pp. 6–7**: `z² = (z†)² = ∂_z² = (∂_z†)² = 0`, `z z† + z† z = |z|²` and
`Δ = 4(∂_z∂_z† + ∂_z†∂_z)`. -/
theorem section_2 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
      S.hDiracDagger * S.hDiracDagger = 0 ∧ S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) := sorry

/-! ## §3: harmonic analysis for `SO(m)` ([BDeSES10, §3], pp. 7–10) -/

/-- **[BDeSES10, §3], p. 8**: `[X, Y] = [½r², −½Δ] = E + m/2 = H`, `[H, r²] = 2r²`,
`[H, Δ] = −2Δ`. -/
theorem section_3 {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m) :
    S.ospX * S.ospY - S.ospY * S.ospX = S.ospH ∧
      S.ospH * S.normSq - S.normSq * S.ospH = 2 * S.normSq ∧
      S.ospH * S.laplacian - S.laplacian * S.ospH = -2 * S.laplacian := sorry

section SlTwo

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- **[BDeSES10, Lemma 1], p. 8**: for `H w = λ w`, `Y w = 0`,
`Y X^{l+1} w = −(l + 1)(λ + l) X^l w`, hence `Y^l X^l w = C_{λ,l} w`,
`C_{λ,l} = (−1)^l l! (λ + l − 1) ⋯ λ`. -/
theorem lemma_1 {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ}
    (hw : H w = c • w) (hy : Y w = 0) (l : ℕ) :
    Y ((X ^ (l + 1)) w) = (-(((l : ℂ) + 1) * (c + l))) • (X ^ l) w ∧
      (Y ^ l) ((X ^ (0 + l)) w) =
        (∏ i ∈ Finset.range l, -((((0 + i : ℕ) : ℂ) + 1) * (c + (0 + i : ℕ)))) • (X ^ 0) w := sorry

/-- **[BDeSES10, Lemma 1], p. 8, as printed, fails**: `Y X w = λ w` is false for `w = e₂` in the
two-dimensional representation of `𝔰𝔩(2)`. -/
theorem lemma_1_printed :
    ∃ (H X Y : Module.End ℂ (Fin 2 → ℂ)) (w : Fin 2 → ℂ) (c : ℂ), IsSlTwoTriple H X Y ∧
      H w = c • w ∧ Y w = 0 ∧ Y ((X ^ 1) w) ≠ ((1 : ℂ) * (c + 1 - 1)) • (X ^ 0) w := sorry

/-- **[BDeSES10, Lemma 2], p. 9**: `V = span{Xˡ w}` is irreducible for `λ ∉ −ℕ`, and two such
modules are isomorphic only if their lowest weights agree. -/
theorem lemma_2 {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ}
    (hw : H w = c • w) (hy : Y w = 0) (hc : ∀ i : ℕ, c + i ≠ 0) :
    (∀ U : Submodule ℂ M, U ≤ lowestSpan X w → (∀ u ∈ U, X u ∈ U) → (∀ u ∈ U, Y u ∈ U) →
      U ≠ ⊥ → U = lowestSpan X w) ∧
    ∀ {H' Y' : Module.End ℂ M} {w' : M} {c' : ℂ}, H' w' = c' • w' → Y' w' = 0 →
      ∀ T : M →ₗ[ℂ] M, (∀ v, T (H' v) = H (T v)) → (∀ v, T (Y' v) = Y (T v)) →
        T w' ∈ lowestSpan X w → T w' ≠ 0 → w ≠ 0 → c' = c := sorry

end SlTwo

/-- **[BDeSES10, (1)] and Theorem 1, p. 7 and p. 10**: `P_k = ⨁ⱼ r^{2j} H_{k−2j}`, the Fischer
decomposition, independent and spanning. -/
theorem theorem_1 (m k : ℕ) :
    iSupIndep (layerPiece (LinearMap.mulLeft ℂ (polyRadiusSq ℂ m))
        (fun d (_ : Fin 1) => harmonicSubmodule ℂ m d) k) ∧
      ⨆ i, layerPiece (LinearMap.mulLeft ℂ (polyRadiusSq ℂ m))
        (fun d (_ : Fin 1) => harmonicSubmodule ℂ m d) k i =
        MvPolynomial.homogeneousSubmodule (Fin m) ℂ k := sorry

/-! ## §4: harmonic analysis for `U(n)` ([BDeSES10, §4], pp. 10–13) -/

/-- **[BDeSES10, (3)–(5)], pp. 10–13, and Theorem 2, p. 13**: `[r², E_z] = [r², E_{z†}] = −r²`,
`[Δ, E_z] = [Δ, E_{z†}] = Δ` (`Δ = 4 hLap`), `[½r², −½Δ] = E_z + E_{z†} + n`, and
`E_{z†} − E_z + n` commutes with `½r²` and `−½Δ`: the even algebra `𝔤𝔩(2)`. -/
theorem section_4 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    (S.hNormSq * S.hEuler - S.hEuler * S.hNormSq = -S.hNormSq ∧
      S.hNormSq * S.hEulerDagger - S.hEulerDagger * S.hNormSq = -S.hNormSq ∧
      S.hLap * S.hEuler - S.hEuler * S.hLap = S.hLap ∧
      S.hLap * S.hEulerDagger - S.hEulerDagger * S.hLap = S.hLap ∧
      S.howeEp * S.howeEm - S.howeEm * S.howeEp = S.hEuler + S.hEulerDagger + (n : R)) ∧
    ((S.hEulerDagger - S.hEuler + (n : R)) * S.howeEp =
        S.howeEp * (S.hEulerDagger - S.hEuler + (n : R)) ∧
      (S.hEulerDagger - S.hEuler + (n : R)) * S.howeEm =
        S.howeEm * (S.hEulerDagger - S.hEuler + (n : R))) := sorry

/-- **[BDeSES10, (4)], p. 11**: `P(ℝ^{2n}; ℂ) = ⨁_{p,k} ⨁_{a ≤ k} r^{2p} H_{a,k−a}`, the
polynomials in `z`, `zᶜ` (`ℂ[z, zᶜ] ⊗ ℂ`) as the direct sum of the `r^{2p} H_{a,b}`, `H_{a,b}` the
harmonic (`∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ} H = 0`, `Δ = 4∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ}`) polynomials of bidegree `(a, b)`,
indexed by `(p, a, b)`. -/
theorem equation_4 {n : ℕ} (hn : 0 < n) :
    ⨆ x : ℕ × ℕ × ℕ, hPolyRadial ℂ n x.1 x.2.1 x.2.2 = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ => hPolyRadial ℂ n x.1 x.2.1 x.2.2 := sorry

/-! ## §5: Euclidean Clifford analysis ([BDeSES10, §5], pp. 13–17) -/

/-- **[BDeSES10, Definition 1], p. 14**: the supercommutator of an associative superalgebra is a
graded bracket with graded antisymmetry and the generalized Jacobi identity. -/
theorem definition_1 {A : Type*} [Ring A] (i j k : ZMod 2) (a b c : A) :
    superBracket i j a b = -(((-1 : ℤ) ^ (i.val * j.val)) • superBracket j i b a) ∧
      ((-1 : ℤ) ^ (i.val * k.val)) • superBracket i (j + k) a (superBracket j k b c) +
        ((-1 : ℤ) ^ (j.val * i.val)) • superBracket j (k + i) b (superBracket k i c a) +
        ((-1 : ℤ) ^ (k.val * j.val)) • superBracket k (i + j) c (superBracket i j a b) = 0 := sorry

/-- **[BDeSES10, §5], pp. 15–16, and Lemma 3**: `{X, X} = −2r²`, `{∂, ∂} = −2Δ`,
`{∂, X} = −2(E + m/2)`, `[r², Δ] = −4(E + m/2)`, `[E + m/2, r²] = 2r²`, `[E + m/2, Δ] = −2Δ`,
`[X, r²] = 0`, `[X, Δ] = −2∂`, `[X, E + m/2] = −X`, the relations of `𝔬𝔰𝔭(1|2)`; `(F⁻)²` is a
multiple of `Δ`, `∂² = −Δ`. -/
theorem section_5 {R : Type*} [Ring R] [Algebra ℝ R] {m : ℕ} (S : DiracWeylSystem R m) :
    S.pos * S.pos + S.pos * S.pos = -2 * S.normSq ∧
      S.dirac * S.dirac + S.dirac * S.dirac = -2 * S.laplacian ∧
      S.dirac * S.pos + S.pos * S.dirac = -((2 : ℝ) • S.ospH) ∧
      S.normSq * S.laplacian - S.laplacian * S.normSq = -((4 : ℝ) • S.ospH) ∧
      S.ospH * S.normSq - S.normSq * S.ospH = 2 * S.normSq ∧
      S.ospH * S.laplacian - S.laplacian * S.ospH = -2 * S.laplacian ∧
      S.pos * S.normSq = S.normSq * S.pos ∧
      S.pos * S.laplacian - S.laplacian * S.pos = -2 * S.dirac ∧
      S.pos * S.ospH - S.ospH * S.pos = -S.pos ∧ S.laplacian = -(S.dirac * S.dirac) := sorry

/-- **[BDeSES10, (7)] and Theorem 3, pp. 15–17**: `P(ℝ^m; S) = ⨁ X^p M_k(S)`, `S = ℂ_m I` for an
idempotent `I`, in each degree, independent and spanning. -/
theorem theorem_3 {m : ℕ} (hm : 0 < m) {I : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m} (hI : I * I = I)
    (d : ℕ) :
    iSupIndep (spinorPositionMonogenicPiece I d) ∧
      ⨆ s, spinorPositionMonogenicPiece I d s = spinorHomogeneousSubmodule I d := sorry

/-! ## §6: Hermitean Clifford analysis ([BDeSES10, §6], pp. 17–24) -/

/-- **[BDeSES10, §6], p. 20**: `{z, ∂_z} = E_z + β`, `{z, ∂_z†} = 0`, `{z†, ∂_z†} = E_{z†} + n − β`,
`{z†, ∂_z} = 0`, `{z, z†} = |z|²`, `{∂_z, ∂_z†} = Δ/4`. -/
theorem section_6_anticommutators {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler ∧
      S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 ∧
      S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
        ((n : R) - S.spinEuler) + S.hEulerDagger ∧
      S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 ∧
      S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) := sorry

/-- **[BDeSES10, §6], p. 21**: `H`, `E±`, `Z`, `F±`, `F̄±` satisfy the commutation relations of
`𝔰𝔩(1|2)` in the Cartan–Weyl basis. -/
theorem section_6_sl12 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    (S.howeH * S.howeEp - S.howeEp * S.howeH = S.howeEp ∧
      S.howeH * S.howeEm - S.howeEm * S.howeH = -S.howeEm ∧
      S.howeEp * S.howeEm - S.howeEm * S.howeEp = (2 : ℂ) • S.howeH ∧
      S.howeZ * S.howeEp - S.howeEp * S.howeZ = 0 ∧
      S.howeZ * S.howeEm - S.howeEm * S.howeZ = 0 ∧
      S.howeZ * S.howeH - S.howeH * S.howeZ = 0) ∧
    (S.howeH * S.howeF - S.howeF * S.howeH = (1 / 2 : ℂ) • S.howeF ∧
      S.howeH * S.howeFm - S.howeFm * S.howeH = (-(1 / 2) : ℂ) • S.howeFm ∧
      S.howeH * S.howeFb - S.howeFb * S.howeH = (1 / 2 : ℂ) • S.howeFb ∧
      S.howeH * S.howeFbm - S.howeFbm * S.howeH = (-(1 / 2) : ℂ) • S.howeFbm ∧
      S.howeZ * S.howeF - S.howeF * S.howeZ = (1 / 2 : ℂ) • S.howeF ∧
      S.howeZ * S.howeFm - S.howeFm * S.howeZ = (1 / 2 : ℂ) • S.howeFm ∧
      S.howeZ * S.howeFb - S.howeFb * S.howeZ = (-(1 / 2) : ℂ) • S.howeFb ∧
      S.howeZ * S.howeFbm - S.howeFbm * S.howeZ = (-(1 / 2) : ℂ) • S.howeFbm) ∧
    (S.howeEp * S.howeF - S.howeF * S.howeEp = 0 ∧
      S.howeEm * S.howeFm - S.howeFm * S.howeEm = 0 ∧
      S.howeEp * S.howeFm - S.howeFm * S.howeEp = -S.howeF ∧
      S.howeEm * S.howeF - S.howeF * S.howeEm = -S.howeFm ∧
      S.howeEp * S.howeFbm - S.howeFbm * S.howeEp = S.howeFb ∧
      S.howeEm * S.howeFb - S.howeFb * S.howeEm = S.howeFbm ∧
      S.howeEp * S.howeFb - S.howeFb * S.howeEp = 0 ∧
      S.howeEm * S.howeFbm - S.howeFbm * S.howeEm = 0) ∧
    (S.howeF * S.howeF + S.howeF * S.howeF = 0 ∧
      S.howeFm * S.howeFm + S.howeFm * S.howeFm = 0 ∧
      S.howeFb * S.howeFb + S.howeFb * S.howeFb = 0 ∧
      S.howeFbm * S.howeFbm + S.howeFbm * S.howeFbm = 0 ∧
      S.howeF * S.howeFm + S.howeFm * S.howeF = 0 ∧
      S.howeFb * S.howeFbm + S.howeFbm * S.howeFb = 0 ∧
      S.howeF * S.howeFb + S.howeFb * S.howeF = S.howeEp ∧
      S.howeFm * S.howeFbm + S.howeFbm * S.howeFm = S.howeEm ∧
      S.howeF * S.howeFbm + S.howeFbm * S.howeF = S.howeZ - S.howeH ∧
      S.howeFm * S.howeFb + S.howeFb * S.howeFm = S.howeZ + S.howeH) := sorry

/-- **[BDeSES10, Proposition 1, (10)], p. 19, and Theorem 4, p. 24** (with `proposition_2`): the
polynomials of degree `(k, l)` are the sum of
the pieces `w_s M + w'_s M` (`M` `h`-monogenic, `w_s`, `w'_s` the words `z z† z ⋯`, `z† z z† ⋯` of
length `s`), mutually orthogonal for the Fischer form. -/
theorem proposition_1 {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A) (𝔊 : CliffordGens A (n + n))
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ s, hPolyPiece 𝔊 k l s = hPolyHom A n k l ∧
      ∀ {s t : ℕ}, s ≠ t → ∀ {x y : HPoly A n}, x ∈ hPolyPiece 𝔊 k l s →
        y ∈ hPolyPiece 𝔊 k l t → hPolyFischerForm b x y = 0 := sorry

/-- **[BDeSES10, (10)], p. 19, with the spinor degree**: the polynomials of degree `(k, l)` are
the direct sum of the `M_{·,·,j}` and the `w_s^{(i)} M_{·,·,j}`, `s ≥ 1`, `i = 1, 2`, `M_{·,·,j}` the
`h`-monogenics with `β M = j M` (`S^{(j)}`-valued), indexed by `(s, i, j)`. -/
theorem equation_10 {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A) (𝔊 : CliffordGens A (n + n))
    (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y)) (k l : ℤ) :
    ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 = hPolyHom A n k l ∧
      iSupIndep fun x : ℕ × Bool × ℕ => hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 := sorry

section Singular

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

variable {n : ℕ} (S : DiracWeylSystem (Module.End ℂ M) (n + n)) {M₀ : M} {a b : ℕ} {k : ℂ}
  (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0) (hE : S.hEuler M₀ = (a : ℂ) • M₀)
  (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀) (hβ : S.spinEuler M₀ = k • M₀)
include h₁ h₂ hE hE' hβ

/-- **[BDeSES10, Lemma 4], p. 21**: `W^{(1)} = span{|z|^{2l} z M}` and
`W^{(2)} = span{|z|^{2l} z† M}` are irreducible `𝔤𝔩(2)`-modules, generated by the singular vectors
`z M`, `z† M` of `2H`-eigenvalue `a + b + n + 1`. -/
theorem lemma_4 :
    (∀ U : Submodule ℂ M, U ≤ lowestSpan S.howeEp (S.hz M₀) → (∀ u ∈ U, S.howeEp u ∈ U) →
      (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ → U = lowestSpan S.howeEp (S.hz M₀)) ∧
    ∀ U : Submodule ℂ M, U ≤ lowestSpan S.howeEp (S.hzDagger M₀) → (∀ u ∈ U, S.howeEp u ∈ U) →
      (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ → U = lowestSpan S.howeEp (S.hzDagger M₀) := sorry

/-- **[BDeSES10, Lemma 4], p. 21, as printed, fails**: `Z` acts on `z M` by
`½(n − 2k + b − a + 1)` and on `Ũ^{(1)} = span{|z|^{2l} M}` by `½(n − 2k + b − a)`, so a map
commuting with `Z` sends `z M` into `Ũ^{(1)}` only to `0`: `W^{(1)}` is not isomorphic to the
module `I_{a+k,b−k}` that `Ũ^{(1)}` realizes. -/
theorem lemma_4_printed (T : M →ₗ[ℂ] M) (hT : ∀ v, T (S.howeZ v) = S.howeZ (T v))
    (hTw : T (S.hz M₀) ∈ lowestSpan S.howeEp M₀) : T (S.hz M₀) = 0 := sorry

/-- **[BDeSES10, (11)], p. 21**, with `c₂ = n + b − k`: `((a + k) z z† − (n + b − k) z† z) M` is
harmonic, of `2H`-eigenvalue `a + b + n + 2` and `2Z`-eigenvalue `n − 2k + b − a`. -/
theorem equation_11 :
    S.hLap ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) = 0 := sorry

/-- **[BDeSES10, (11)], p. 21, as printed, fails**: with `c₂ = b + m − k`, `m = 2n`, the
Laplacian is `−n(a + k) M`. -/
theorem equation_11_printed :
    S.hLap ((a + k) • S.hz (S.hzDagger M₀) - (b + 2 * n - k) • S.hzDagger (S.hz M₀)) =
      (-(n * (a + k))) • M₀ := sorry

/-- **[BDeSES10, Lemma 5], p. 22**: `Ũ^{(1)} = span{|z|^{2l} M}` and
`Ũ^{(2)} = span{|z|^{2l} (c₁ z z† − c₂ z† z) M}` are irreducible, generated by singular vectors of
`2H`-eigenvalues `a + b + n` and `a + b + n + 2` and the same `2Z`-eigenvalue `n − 2k + b − a`. -/
theorem lemma_5 (hn : 0 < n) :
    (∀ U : Submodule ℂ M, U ≤ lowestSpan S.howeEp M₀ → (∀ u ∈ U, S.howeEp u ∈ U) →
      (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ → U = lowestSpan S.howeEp M₀) ∧
    ∀ U : Submodule ℂ M,
      U ≤ lowestSpan S.howeEp ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) →
      (∀ u ∈ U, S.howeEp u ∈ U) → (∀ u ∈ U, S.howeEm u ∈ U) → U ≠ ⊥ →
      U = lowestSpan S.howeEp ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) := sorry

/-- **[BDeSES10, (12)–(14) and Proposition 2], pp. 22–23**: the singular vectors `M`, `z M`, `z† M`,
`(c₁ z z† − c₂ z† z) M` (`c₁ = a + k`, `c₂ = n + b − k`) with their weights, and the lowering
identities `∂_z(z M) = c₁ M`, `∂_z†(z M) = 0`, `∂_z(z† M) = 0`, `∂_z†(z† M) = c₂ M`,
`∂_z∂_z†(c₁ z z† − c₂ z† z) M = −c₁c₂(1 + c₁ + c₂) M`. -/
theorem proposition_2 :
    (S.howeEm M₀ = 0 ∧ ((2 : ℂ) • S.howeH) M₀ = ((a : ℂ) + b + n) • M₀ ∧
      ((2 : ℂ) • S.howeZ) M₀ = (n - 2 * k + b - a) • M₀ ∧
    S.howeEm (S.hz M₀) = 0 ∧ ((2 : ℂ) • S.howeH) (S.hz M₀) = ((a : ℂ) + b + n + 1) • S.hz M₀ ∧
      ((2 : ℂ) • S.howeZ) (S.hz M₀) = (n - 2 * k + b - a + 1) • S.hz M₀ ∧
    S.howeEm (S.hzDagger M₀) = 0 ∧
      ((2 : ℂ) • S.howeH) (S.hzDagger M₀) = ((a : ℂ) + b + n + 1) • S.hzDagger M₀ ∧
      ((2 : ℂ) • S.howeZ) (S.hzDagger M₀) = (n - 2 * k + b - a - 1) • S.hzDagger M₀ ∧
    S.howeEm ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) = 0 ∧
      ((2 : ℂ) • S.howeH) ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) =
        ((a : ℂ) + b + n + 2) •
          ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) ∧
      ((2 : ℂ) • S.howeZ) ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀)) =
        (n - 2 * k + b - a) •
          ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀))) ∧
    (S.hDirac (S.hz M₀) = (a + k) • M₀ ∧ S.hDiracDagger (S.hz M₀) = 0 ∧
      S.hDirac (S.hzDagger M₀) = 0 ∧ S.hDiracDagger (S.hzDagger M₀) = (n + b - k) • M₀ ∧
      S.hDirac (S.hDiracDagger
        ((a + k) • S.hz (S.hzDagger M₀) - (n + b - k) • S.hzDagger (S.hz M₀))) =
        (-((a + k) * (n + b - k) * (1 + (a + k) + (n + b - k)))) • M₀) := sorry

/-- **[BDeSES10, (12)], p. 22**: `𝕍 = span{w_s^{(i)} M} = (Ũ⁽¹⁾ ⊕ Ũ⁽²⁾) ⊕ (W⁽¹⁾ ⊕ W⁽²⁾)`, the
`span{|z|^{2l} v}` of the four singular vectors `v`, the sum direct. -/
theorem equation_12 (hn : 0 < n) :
    S.howeModule M₀ = lowestSpan S.howeEp M₀ ⊔ lowestSpan S.howeEp (S.howeQ M₀ a b k) ⊔
      lowestSpan S.howeEp (S.hz M₀) ⊔ lowestSpan S.howeEp (S.hzDagger M₀) ∧
    ∀ {x₁ x₄ x₂ x₃ : M}, x₁ ∈ lowestSpan S.howeEp M₀ →
      x₄ ∈ lowestSpan S.howeEp (S.howeQ M₀ a b k) → x₂ ∈ lowestSpan S.howeEp (S.hz M₀) →
      x₃ ∈ lowestSpan S.howeEp (S.hzDagger M₀) → x₁ + x₄ + x₂ + x₃ = 0 →
      x₁ = 0 ∧ x₄ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := sorry

/-- **[BDeSES10, Proposition 2], p. 22**: `𝕍 = span{w_s^{(i)} M}` is an irreducible
`𝔰𝔩(1|2)`-module: `∂_z`, `∂_z†` keep it (as `z`, `z†` do), and a nonzero subspace stable under
`z`, `z†`, `∂_z`, `∂_z†` is all of it (`c₁ = a + k ≠ 0`, `c₂ = n + b − k ≠ 0`). -/
theorem proposition_2_irreducible (hn : 0 < n) (hc₁ : (a : ℂ) + k ≠ 0)
    (hc₂ : (n : ℂ) + b - k ≠ 0) :
    (∀ u ∈ S.howeModule M₀, S.hDirac u ∈ S.howeModule M₀ ∧
      S.hDiracDagger u ∈ S.howeModule M₀) ∧
    ∀ U : Submodule ℂ M, U ≤ S.howeModule M₀ → (∀ u ∈ U, S.hz u ∈ U) →
      (∀ u ∈ U, S.hzDagger u ∈ U) → (∀ u ∈ U, S.hDirac u ∈ U) →
      (∀ u ∈ U, S.hDiracDagger u ∈ U) → U ≠ ⊥ → U = S.howeModule M₀ := sorry

end Singular

end CliffordAnalysis.Comparator.BDeSES10
