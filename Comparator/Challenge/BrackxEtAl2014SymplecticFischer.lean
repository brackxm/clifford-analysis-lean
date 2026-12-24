/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Quaternionic.QuaternionicDiracInvariance
public import ClassicalAnalysis.Algebra.QuaternionicLinear
public import ClassicalAnalysis.DiracWeyl.SymplecticHowe
public import ClassicalAnalysis.DiracWeyl.QuaternionicTwistedVariables
public import ClassicalAnalysis.DiracWeyl.SymplecticTwist
public import ClassicalAnalysis.PotentialTheory.HarmonicDirectSum

/-!
# The comparator challenge: [BDeSELS14b]

Generated from `CliffordAnalysis/Literature/BrackxEtAl2014SymplecticFischer.lean`, not written by hand:
its statements, word for word, with `sorry`, importing what it imports.
-/

public section

open Module Matrix

open ClassicalAnalysis

namespace CliffordAnalysis.Comparator.BDeSELS14b

/-! ## §1: the Fischer decompositions under `SO(m)` and `U(n)` -/

/-- **[BDeSELS14b, (1)], p. 1**: `P(ℝᵐ; ℂ) = ⨁_{k,j} r^{2j} H_k`. -/
theorem display_1 (m : ℕ) :
    iSupIndep (harmonicLayer ℂ m) ∧ ⨆ i, harmonicLayer ℂ m i = ⊤ := sorry

/-- **[BDeSELS14b, (3)], p. 2**: `P_k(ℝᵐ; ℂ) = ⨁_{j ≤ ⌊k/2⌋} r^{2j} H_{k−2j}`. -/
theorem display_3 (m k : ℕ) :
    iSupIndep (fun j : Fin (k / 2 + 1) => harmonicLayer ℂ m (k - 2 * (j : ℕ), (j : ℕ))) ∧
      ⨆ j : Fin (k / 2 + 1), harmonicLayer ℂ m (k - 2 * (j : ℕ), (j : ℕ)) =
        MvPolynomial.homogeneousSubmodule (Fin m) ℂ k := sorry

/-- **[BDeSELS14b, Proposition 1], p. 3**: the `SO(2n)`-matrices commuting with `I_{2n}` form
`SO_I(2n) = φ_n(U(n))`. -/
theorem proposition_1 {n : ℕ} :
    complexToRealBlock '' (unitaryGroup (Fin n) ℂ : Set (Matrix (Fin n) (Fin n) ℂ)) =
      {B | ∃ A ∈ specialOrthogonalJ (standardComplexStructure n), A.1 = B} := sorry

/-- **[BDeSELS14b, (6)], p. 3**: `P(ℝ^{2n}; ℂ) = ⨁_{p,a,b} r^{2p} H_{a,b}`. -/
theorem display_6 {n : ℕ} (hn : 0 < n) :
    ⨆ x : ℕ × ℕ × ℕ, hPolyRadial ℂ n x.1 x.2.1 x.2.2 = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ => hPolyRadial ℂ n x.1 x.2.1 x.2.2 := sorry

/-- **[BDeSELS14b, (7)], p. 3**: `P_{k,l} = ⨁_p r^{2p} H_{k−p,l−p}` (the bidegree form; `P_k` is
the sum over `a + b = k`). -/
theorem display_7 {n : ℕ} (hn : 0 < n) (k l : ℤ) :
    ⨆ j : ℕ, hPolyRadial ℂ n j (k - j) (l - j) = hPolyHom ℂ n k l ∧
      iSupIndep fun j : ℕ => hPolyRadial ℂ n j (k - j) (l - j) := sorry

/-- **[BDeSELS14b, pp. 1, 4]**: `[X, Y] = H` for `X = ½r²`, `Y = −½Δ_{2n}`, `H = E_z + E_{z̄} + n`,
and `(H, X, Y)` is an `𝔰𝔩(2)`-triple (5). -/
theorem display_p4_sl2 {n : ℕ} :
    IsSlTwoTriple (hzEulerOp n + hzEulerDaggerOp n + (n : ℂ) • 1) ((1 / 2 : ℂ) • hzNormSqOp n)
      ((-2 : ℂ) • hzLapOp n) := sorry

/-- **[BDeSELS14b, p. 4]**: `[r², E_z] = −r²`, `[r², E_{z̄}] = −r²`, `[Δ, E_z] = Δ`, `[Δ, E_{z̄}] = Δ`. -/
theorem display_p4_euler {n : ℕ} :
    hzNormSqOp n * hzEulerOp n - hzEulerOp n * hzNormSqOp n = -hzNormSqOp n ∧
      hzNormSqOp n * hzEulerDaggerOp n - hzEulerDaggerOp n * hzNormSqOp n = -hzNormSqOp n ∧
      hzLapOp n * hzEulerOp n - hzEulerOp n * hzLapOp n = hzLapOp n ∧
      hzLapOp n * hzEulerDaggerOp n - hzEulerDaggerOp n * hzLapOp n = hzLapOp n := sorry

/-! ## §2: the symplectic group and algebra -/

/-- **[BDeSELS14b, Proposition 2], p. 6**: `ψ(𝔰𝔭(p)) = 𝔰𝔭_{2p}(ℂ) ∩ 𝔲(2p)`. -/
theorem proposition_2 {p : ℕ} :
    quaternionicToComplex p '' {A | A + star A = 0} =
      {U | Uᵀ * quaternionicOmega ℂ p + quaternionicOmega ℂ p * U = 0 ∧ Uᴴ = -U} := sorry

/-- **[BDeSELS14b, (11)], p. 6**: `dim H_{a,b}(ℝ^{4p}; ℂ) = dim P_{a,b} − dim P_{a−1,b−1}`,
`dim P_{a,b} = C(2p + a − 1, a) C(2p + b − 1, b)`. -/
theorem display_11 {p : ℕ} (hp : 0 < p) (a b : ℕ) :
    finrank ℂ (sympHarm p a b) = spHarmDim p a b := sorry

/-! ## §3: `𝓔`, `𝓔†` -/

/-- **[BDeSELS14b, Lemma 1], p. 8**: `{z, z†} = |z|²`, `{∂_z, ∂_z†} = ¼Δ`, `{∂_z, z} = E_z + β`,
`{∂_z†, z†} = E_{z̄} + n − β`, `{∂_z, z†} = 0 = {∂_z†, z}`. -/
theorem lemma_1 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq ∧
      S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
      S.hz * S.hDirac + S.hDirac * S.hz = S.spinEuler + S.hEuler ∧
      S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger =
        ((n : R) - S.spinEuler) + S.hEulerDagger ∧
      S.hzDagger * S.hDirac + S.hDirac * S.hzDagger = 0 ∧
      S.hz * S.hDiracDagger + S.hDiracDagger * S.hz = 0 := sorry

/-- **[BDeSELS14b, Definition 1], p. 8**: Hermitean monogenicity, `∂_z F = 0 = ∂_z† F`. -/
theorem definition_1 {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
    {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsHermitianMonogenic F ↔ S.hDirac • F = 0 ∧ S.hDiracDagger • F = 0 := sorry

/-- **[BDeSELS14b, Lemma 2], p. 9**: the twisted variables and Dirac operators,
`{z^J, z^{†J}} = |z|²`, `{∂_z^J, ∂_z^{†J}} = ¼Δ`, `{∂_z^J, z^J} = E_z + 2p − β`,
`{∂_z^{†J}, z^{†J}} = E_{z̄} + β`, `{∂_z^J, z^{†J}} = 0 = {∂_z^{†J}, z^J}`. -/
theorem lemma_2 {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) :
    S.twistHz (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHz (twistJ p) = S.hNormSq ∧
      S.twistHDirac (twistJ p) * S.twistHDiracDagger (twistJ p) +
        S.twistHDiracDagger (twistJ p) * S.twistHDirac (twistJ p) = (1 / 4 : ℂ) • S.laplacian ∧
      S.twistHDirac (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDirac (twistJ p) =
          S.hEuler + ((p + p : ℕ) : R) - S.spinEuler ∧
      S.twistHDiracDagger (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHDiracDagger (twistJ p) =
          S.hEulerDagger + S.spinEuler ∧
      S.twistHDirac (twistJ p) * S.twistHzDagger (twistJ p) +
        S.twistHzDagger (twistJ p) * S.twistHDirac (twistJ p) = 0 ∧
      S.twistHDiracDagger (twistJ p) * S.twistHz (twistJ p) +
        S.twistHz (twistJ p) * S.twistHDiracDagger (twistJ p) = 0 := sorry

/-- **[BDeSELS14b, p. 9]**: `𝓔 = {∂_z^{†J}, z}`, `𝓔† = −{∂_z^J, z†}`, `{∂_z†, z^J} = −𝓔`,
`{∂_z, z^{†J}} = 𝓔†`. -/
theorem display_p9_anticomm {R : Type*} [Ring R] [Algebra ℝ R] [Algebra ℂ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) :
    S.twistHDiracDagger (twistJ p) * S.hz + S.hz * S.twistHDiracDagger (twistJ p) = S.sympE ∧
      -(S.twistHDirac (twistJ p) * S.hzDagger + S.hzDagger * S.twistHDirac (twistJ p)) =
        S.sympEDagger ∧
      S.hDiracDagger * S.twistHz (twistJ p) + S.twistHz (twistJ p) * S.hDiracDagger =
        -S.sympE ∧
      S.hDirac * S.twistHzDagger (twistJ p) + S.twistHzDagger (twistJ p) * S.hDirac =
        S.sympEDagger := sorry

/-- **[BDeSELS14b, p. 9]**: in the polynomial model the system's `𝓔`, `𝓔†` are the operators
`sympE p`, `sympEDagger p` on `ℂ[z, z̄]`. -/
theorem display_p9_model {A : Type*} [Ring A] [Algebra ℂ A] {p : ℕ}
    (𝔊 : CliffordGens A (p + p + (p + p))) :
    (hPolyDW 𝔊).sympE = hzPolyOp A (sympE p) ∧ (hPolyDW 𝔊).sympEDagger = hzPolyOp A (sympEDagger p) := sorry

/-- **[BDeSELS14b, Remark 2], p. 9**, from [BDeSELS14, Proposition 14]: `∂_z`, `∂_z†`, `∂_z^J`,
`∂_z^{†J}` are invariant under `Sp(p)`. -/
theorem remark_2 {p : ℕ} (s : spinGroup (euclideanQuadraticForm (p + p + (p + p))))
    (hI : (Matrix.of (spinMatrix s)).transpose * twistI (p + p) =
      twistI (p + p) * (Matrix.of (spinMatrix s)).transpose)
    (hJ : (Matrix.of (spinMatrix s)).transpose * twistJ p =
      twistJ p * (Matrix.of (spinMatrix s)).transpose) :
    (smoothDiracWeylC (p + p + (p + p))).hDirac * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).hDirac ∧
      (smoothDiracWeylC (p + p + (p + p))).hDiracDagger * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).hDiracDagger ∧
      (smoothDiracWeylC (p + p + (p + p))).twistHDirac (twistJ p) * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).twistHDirac (twistJ p) ∧
      (smoothDiracWeylC (p + p + (p + p))).twistHDiracDagger (twistJ p) * smoothSpinL s =
        smoothSpinL s * (smoothDiracWeylC (p + p + (p + p))).twistHDiracDagger (twistJ p) := sorry

/-- **[BDeSELS14b, Definition 2], p. 9**: quaternionic monogenicity, the four operators. -/
theorem definition_2 {R : Type*} [Ring R] [Algebra ℝ R] {p : ℕ}
    (S : DiracWeylSystem R (p + p + (p + p))) {V : Type*} [AddCommGroup V] [Module R V] (F : V) :
    S.IsQuaternionicMonogenic F ↔ S.dirac • F = 0 ∧ S.twistDirac (twistI (p + p)) • F = 0 ∧
      S.twistDirac (twistJ p) • F = 0 ∧ S.twistDirac (twistK p) • F = 0 := sorry

variable {p : ℕ}

/-- **[BDeSELS14b, p. 9]**: `𝓔 = ∑ₖ z_{2k−1}∂_{z̄_{2k}} − z_{2k}∂_{z̄_{2k−1}}` on its values on the
variables: `𝓔 z̄_{2k} = z_{2k−1}`, `𝓔 z̄_{2k−1} = −z_{2k}`, `𝓔` kills `z`. -/
theorem display_p9_E (k : Fin p) :
    sympE p (MvPolynomial.X (zbEven k)) = MvPolynomial.X (zOdd k) ∧
      sympE p (MvPolynomial.X (zbOdd k)) = -MvPolynomial.X (zEven k) ∧
      sympE p (MvPolynomial.X (zOdd k)) = 0 ∧ sympE p (MvPolynomial.X (zEven k)) = 0 := sorry

/-- **[BDeSELS14b, p. 9]**: `𝓔† = ∑ₖ z̄_{2k}∂_{z_{2k−1}} − z̄_{2k−1}∂_{z_{2k}}`. -/
theorem display_p9_EDagger (k : Fin p) :
    sympEDagger p (MvPolynomial.X (zOdd k)) = MvPolynomial.X (zbEven k) ∧
      sympEDagger p (MvPolynomial.X (zEven k)) = -MvPolynomial.X (zbOdd k) ∧
      sympEDagger p (MvPolynomial.X (zbOdd k)) = 0 ∧ sympEDagger p (MvPolynomial.X (zbEven k)) = 0 := sorry

/-- **[BDeSELS14b, Lemma 3], p. 9**: `𝓔`, `𝓔†` commute with `𝔰𝔭_{2p}(ℂ)`. -/
theorem lemma_3 {g : Module.End ℂ (HZPoly (p + p))} (hg : g ∈ sympSpGens p) :
    sympE p * g = g * sympE p ∧ sympEDagger p * g = g * sympEDagger p := sorry

/-- **[BDeSELS14b, Lemma 4] (i)–(iii)**, p. 9: `(E_{z̄} − E_z, 𝓔†, 𝓔)` is an `𝔰𝔩(2)`-triple. -/
theorem lemma_4 :
    IsSlTwoTriple (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) (sympEDagger p) (sympE p) := sorry

/-- **[BDeSELS14b, Lemma 4] (iv)–(v)**, p. 10: `𝓔`, `𝓔†` commute with `|z|²` and `Δ`. -/
theorem lemma_4_iv_v :
    sympEDagger p * hzNormSqOp (p + p) = hzNormSqOp (p + p) * sympEDagger p ∧
      sympE p * hzNormSqOp (p + p) = hzNormSqOp (p + p) * sympE p ∧
      sympEDagger p * hzLapOp (p + p) = hzLapOp (p + p) * sympEDagger p ∧
      sympE p * hzLapOp (p + p) = hzLapOp (p + p) * sympE p := sorry

/-- **[BDeSELS14b, Corollary 1], p. 10**: the two triples are `𝔰𝔩(2)`-triples commuting with each
other, `𝔰𝔩(2) ⊕ 𝔰𝔩(2) ≅ 𝔰𝔬(4, ℂ)`. -/
theorem corollary_1 :
    IsSlTwoTriple (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1)
        ((1 / 2 : ℂ) • hzNormSqOp (p + p)) ((-2 : ℂ) • hzLapOp (p + p)) ∧
      IsSlTwoTriple (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) (sympEDagger p) (sympE p) ∧
      ∀ A ∈ ({hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1,
          (1 / 2 : ℂ) • hzNormSqOp (p + p), (-2 : ℂ) • hzLapOp (p + p)} :
            Set (Module.End ℂ (HZPoly (p + p)))),
        ∀ B ∈ ({hzEulerDaggerOp (p + p) - hzEulerOp (p + p), sympEDagger p, sympE p} :
            Set (Module.End ℂ (HZPoly (p + p)))), A * B = B * A := sorry

/-! ## §4: symplectic harmonics -/

/-- **[BDeSELS14b, p. 10]**: `𝓔 : H_{a,b} → H_{a+1,b−1}`, `𝓔† : H_{a,b} → H_{a−1,b+1}`. -/
theorem display_p10 {a b : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p a b) :
    sympE p f ∈ sympHarm p (a + 1) (b - 1) ∧ sympEDagger p f ∈ sympHarm p (a - 1) (b + 1) := sorry

/-- **[BDeSELS14b, Remark 3], p. 10**: `H_{k,0} = H^S_{k,0}`, `H_{0,k} = H^{S†}_{0,k}`. -/
theorem remark_3 (k : ℤ) : sympHarmS p k 0 = sympHarm p k 0 ∧ sympHarmSDagger p 0 k = sympHarm p 0 k := sorry

/-- **[BDeSELS14b, Lemma 5], p. 10**: `⟨𝓔P, Q⟩ = ⟨P, 𝓔†Q⟩` for the Fischer inner product. -/
theorem lemma_5 (P Q : HZPoly (p + p)) : hermFischer (sympE p P) Q = hermFischer P (sympEDagger p Q) := sorry

/-- **[BDeSELS14b, Proposition 3], p. 11**: `H_{a,b} = H^S_{a,b} ⊕ 𝓔† H_{a+1,b−1}`, orthogonally. -/
theorem proposition_3 (a b : ℤ) :
    sympHarmS p a b ⊔ (sympHarm p (a + 1) (b - 1)).map (sympEDagger p) = sympHarm p a b ∧
      Disjoint (sympHarmS p a b) ((sympHarm p (a + 1) (b - 1)).map (sympEDagger p)) ∧
      ∀ u ∈ sympHarmS p a b, ∀ w ∈ (sympHarm p (a + 1) (b - 1)).map (sympEDagger p),
        hermFischer u w = 0 := sorry

/-- **[BDeSELS14b, Corollary 2], (14), p. 11**: `H_{a,b} = ⨁_{j ≤ b} 𝓔†^j H^S_{a+j,b−j}`. -/
theorem corollary_2 (a : ℤ) (b : ℕ) :
    ⨆ j : Fin (b + 1), (sympHarmS p (a + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map (sympEDagger p ^ (j : ℕ)) =
        sympHarm p a b ∧
      iSupIndep fun j : Fin (b + 1) =>
        (sympHarmS p (a + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map (sympEDagger p ^ (j : ℕ)) := sorry

/-- **[BDeSELS14b, Lemma 6], p. 11**: `𝓔 𝓔†^{k+1} H = (k + 1)(α − β − k) 𝓔†^k H + 𝓔†^{k+1} 𝓔 H`. -/
theorem lemma_6 {α β : ℤ} {f : HZPoly (p + p)} (hf : f ∈ sympHarm p α β) (k : ℕ) :
    sympE p ((sympEDagger p ^ (k + 1)) f) =
      (((k : ℂ) + 1) * ((α : ℂ) - β - k)) • (sympEDagger p ^ k) f +
        (sympEDagger p ^ (k + 1)) (sympE p f) := sorry

/-- **[BDeSELS14b, Lemma 6], p. 11**, the iterate on `H^S_{α,β}`. -/
theorem lemma_6_iterate {α β : ℤ} {h : HZPoly (p + p)} (hh : h ∈ sympHarmS p α β) (m l : ℕ) :
    (sympE p ^ l) ((sympEDagger p ^ (m + l)) h) =
      (∏ i ∈ Finset.range l, (((m + i : ℕ) : ℂ) + 1) * ((α : ℂ) - β - (m + i : ℕ))) •
        (sympEDagger p ^ m) h := sorry

/-- **[BDeSELS14b, Corollary 3], p. 11**. -/
theorem corollary_3 {a b : ℤ} (hab : b ≤ a) (j : ℕ) :
    Set.BijOn (sympE p)
      ((sympHarmS p (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))).map (sympEDagger p ^ (j + 1)))
      ((sympHarmS p (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ))).map (sympEDagger p ^ j)) ∧
    ∀ h ∈ sympHarmS p (a + (j + 1 : ℕ)) (b - (j + 1 : ℕ)),
      sympE p ((sympEDagger p ^ (j + 1)) h) =
        (((j : ℂ) + 1) * ((a : ℂ) - b + j + 2)) • (sympEDagger p ^ j) h := sorry

/-- **[BDeSELS14b, Corollary 4], p. 12**: `H_{a+j,b−j} ∩ ker 𝓔† = 0` (`a ≥ b`, `j ≥ 1`). -/
theorem corollary_4 {a b : ℤ} (hab : b ≤ a) {j : ℤ} (hj : 1 ≤ j) :
    sympHarm p (a + j) (b - j) ⊓ LinearMap.ker (sympEDagger p) = ⊥ := sorry

/-- **[BDeSELS14b, Proposition 4] (i)**, p. 12: `H_{a,b} = H^{S†}_{a,b} ⊕ 𝓔 H_{a−1,b+1}` and (15). -/
theorem proposition_4_i (a : ℕ) (b : ℤ) :
    (sympHarmSDagger p a b ⊔ (sympHarm p ((a : ℤ) - 1) (b + 1)).map (sympE p) = sympHarm p a b ∧
      Disjoint (sympHarmSDagger p a b) ((sympHarm p ((a : ℤ) - 1) (b + 1)).map (sympE p))) ∧
    ⨆ j : Fin (a + 1),
        (sympHarmSDagger p ((a : ℤ) - (j : ℕ)) (b + (j : ℕ))).map (sympE p ^ (j : ℕ)) =
      sympHarm p a b ∧
    iSupIndep fun j : Fin (a + 1) =>
        (sympHarmSDagger p ((a : ℤ) - (j : ℕ)) (b + (j : ℕ))).map (sympE p ^ (j : ℕ)) := sorry

/-- **[BDeSELS14b, Proposition 4] (ii)**, p. 12. -/
theorem proposition_4_ii {a b : ℤ} (hab : a ≤ b) (j : ℕ) :
    Set.BijOn (sympEDagger p)
      ((sympHarmSDagger p (a - (j + 1 : ℕ)) (b + (j + 1 : ℕ))).map (sympE p ^ (j + 1)))
      ((sympHarmSDagger p (a - (j + 1 : ℕ)) (b + (j + 1 : ℕ))).map (sympE p ^ j)) := sorry

/-- **[BDeSELS14b, Proposition 4] (iii)**, p. 12: `H_{a−j,b+j} ∩ ker 𝓔 = 0` (`a ≤ b`, `j ≥ 1`). -/
theorem proposition_4_iii {a b : ℤ} (hab : a ≤ b) {j : ℤ} (hj : 1 ≤ j) :
    sympHarm p (a - j) (b + j) ⊓ LinearMap.ker (sympE p) = ⊥ := sorry

/-- **[BDeSELS14b, Corollary 5], p. 12**: `dim H^S_{a,b} = dim H_{a,b} − dim H_{a+1,b−1}` (`a ≥ b`)
and `dim H^{S†}_{a,b} = dim H_{a,b} − dim H_{a−1,b+1}` (`a ≤ b`). -/
theorem corollary_5 {a b : ℤ} (hab : b ≤ a) :
    finrank ℂ (sympHarmS p a b) + finrank ℂ (sympHarm p (a + 1) (b - 1)) =
        finrank ℂ (sympHarm p a b) ∧
      finrank ℂ (sympHarmSDagger p b a) + finrank ℂ (sympHarm p (b - 1) (a + 1)) =
        finrank ℂ (sympHarm p b a) := sorry

/-- **[BDeSELS14b, Corollary 5], p. 12**, the binomial line, `p = q + 2`. -/
theorem corollary_5_binomial (q a b : ℕ) :
    (spHarmDim (q + 2) a b : ℚ) - (if 1 ≤ b then (spHarmDim (q + 2) (a + 1) (b - 1) : ℚ) else 0) =
      (spBidegDim (q + 2) a : ℚ) * spBidegDim (q + 2) b -
        (if 1 ≤ a ∧ 1 ≤ b then (spBidegDim (q + 2) (a - 1) : ℚ) * spBidegDim (q + 2) (b - 1)
          else 0) -
        (if 1 ≤ b then (spBidegDim (q + 2) (a + 1) : ℚ) * spBidegDim (q + 2) (b - 1) else 0) +
        (if 2 ≤ b then (spBidegDim (q + 2) a : ℚ) * spBidegDim (q + 2) (b - 2) else 0) := sorry

/-- **[BDeSELS14b, Corollary 5], p. 12**, the closed form as printed,
`(2p − 1)(2p − 2)(a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!(b + 2p − 3)!/(((2p − 1)!)²(a + 1)!b!)`,
`p = q + 2`, `b ≤ a`. -/
theorem corollary_5_closed (q a b : ℕ) (hab : b ≤ a) :
    (finrank ℂ (sympHarmS (q + 2) a b) : ℚ) =
      (2 * (q + 2) - 1 : ℚ) * (2 * (q + 2) - 2) * (a - b + 1) * (a + b + 2 * q + 3) *
          (a + 2 * q + 2).factorial * (b + 2 * q + 1).factorial /
        ((2 * q + 3).factorial ^ 2 * (a + 1).factorial * b.factorial) := sorry

/-- **[BDeSELS14b, Corollary 5], p. 13**: `dim H^{S†}_{a,b} = dim H^S_{b,a}`, `a ≤ b`. -/
theorem corollary_5_dagger (a c : ℕ) :
    finrank ℂ (sympHarmSDagger p a ((a : ℤ) + (c : ℕ))) =
      finrank ℂ (sympHarmS p ((a : ℤ) + (c : ℕ)) a) := sorry

/-- **[BDeSELS14b, Lemma 7], p. 13**: `𝓔† T = −T 𝓔`, `𝓔 T = −T 𝓔†`. -/
theorem lemma_7 :
    sympEDagger p * (sympTwist p).toLinearMap = -((sympTwist p).toLinearMap * sympE p) ∧
      sympE p * (sympTwist p).toLinearMap = -((sympTwist p).toLinearMap * sympEDagger p) := sorry

/-- **[BDeSELS14b, proof of Lemma 7], p. 13, as printed**: `T² = −1` fails (`T²` fixes `1`). -/
theorem lemma_7_proof_printed : ¬ ∀ f : HZPoly (p + p), sympTwist p (sympTwist p f) = -f := sorry

/-- **[BDeSELS14b, Corollary 6], p. 13**: `T : H^S_{a,b} ↔ H^{S†}_{b,a}`. -/
theorem corollary_6 (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympE p)).map (sympTwist p).toLinearMap =
        sympHarm p b a ⊓ LinearMap.ker (sympEDagger p) ∧
      Function.Bijective (sympTwist p) := sorry

/-- **[BDeSELS14b, Remark 4], p. 13**: the transformation of `K` also maps `H^S_{a,b}` onto
`H^{S†}_{b,a}`; that of `I` keeps `H^S_{a,b}` and `H^{S†}_{a,b}`. -/
theorem remark_4 (a b : ℤ) :
    (sympHarm p a b ⊓ LinearMap.ker (sympE p)).map (sympTwistK p).toLinearMap =
        sympHarm p b a ⊓ LinearMap.ker (sympEDagger p) ∧
      (sympHarm p a b ⊓ LinearMap.ker (sympE p)).map (sympTwistI p).toLinearMap =
        sympHarm p a b ⊓ LinearMap.ker (sympE p) ∧
      (sympHarm p a b ⊓ LinearMap.ker (sympEDagger p)).map (sympTwistI p).toLinearMap =
        sympHarm p a b ⊓ LinearMap.ker (sympEDagger p) := sorry

/-- **[BDeSELS14b, Lemma 8], p. 14**: `𝓔†^j H^S_{k+j,k−j} = 𝓔^j H^{S†}_{k−j,k+j}`. -/
theorem lemma_8 (k j : ℕ) :
    (sympHarmS p ((k : ℤ) + j) ((k : ℤ) - j)).map (sympEDagger p ^ j) =
      (sympHarmSDagger p ((k : ℤ) - j) ((k : ℤ) + j)).map (sympE p ^ j) := sorry

/-- **[BDeSELS14b, Lemma 9], p. 14**: `𝓔†^{j+1} H^S_{k+1+j,k−j} = 𝓔^j H^{S†}_{k−j,k+1+j}`. -/
theorem lemma_9 (k j : ℕ) :
    (sympHarmS p ((k : ℤ) + 1 + j) ((k : ℤ) - j)).map (sympEDagger p ^ (j + 1)) =
      (sympHarmSDagger p ((k : ℤ) - j) ((k : ℤ) + 1 + j)).map (sympE p ^ j) := sorry

/-- **[BDeSELS14b, Corollary 7], p. 14**: for `a = b + c`, `𝓔†^c : H^S_{a,b} → H^{S†}_{b,a}` and
`𝓔^c : H^{S†}_{b,a} → H^S_{a,b}` are bijective. -/
theorem corollary_7 (b : ℤ) (c : ℕ) :
    Set.BijOn (sympEDagger p ^ c) (sympHarmS p (b + c) b) (sympHarmSDagger p b (b + c)) ∧
      Set.BijOn (sympE p ^ c) (sympHarmSDagger p b (b + c)) (sympHarmS p (b + c) b) := sorry

/-! ## §5: Fischer decompositions -/

/-- **[BDeSELS14b, Theorem 1], p. 15**: for `p = q + 2`, `a ≥ b`, given the cited highest weight
theory, `H^S_{a,b}` is the irreducible `𝔰𝔭_{2p}(ℂ)`-module of highest weight `(a, b, 0, …, 0)`. -/
theorem theorem_1 (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) {a b : ℕ} (hab : b ≤ a) :
    IsPolySpIrreducible (q + 2) (sympHarmS (q + 2) a b) ∧
      ∃ v ∈ sympHarmS (q + 2) a b, IsPolySpHighestWeight (q + 2) v (spTwoRowWeight (q + 2) a b) ∧
        sympHarmS (q + 2) a b = polySpSpan (q + 2) v := sorry

/-- **[BDeSELS14b, Theorem 1], p. 15**, the decomposition of `H_{a,b}` into the irreducibles
`𝓔†^j H^S_{a+j,b−j}` of highest weights `(a + j, b − j)` — the branching rule (12), derived. -/
theorem theorem_1_decomposition (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) {a b : ℕ}
    (hab : b ≤ a) :
    (⨆ j : Fin (b + 1), (sympHarmS (q + 2) ((a : ℤ) + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map
        (sympEDagger (q + 2) ^ (j : ℕ))) = sympHarm (q + 2) a b ∧
      ∀ j : Fin (b + 1),
        IsPolySpIrreducible (q + 2) ((sympHarmS (q + 2) ((a : ℤ) + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map
          (sympEDagger (q + 2) ^ (j : ℕ))) ∧
        ∃ v ∈ (sympHarmS (q + 2) ((a : ℤ) + (j : ℕ)) ((b : ℤ) - (j : ℕ))).map
          (sympEDagger (q + 2) ^ (j : ℕ)),
          IsPolySpHighestWeight (q + 2) v (spTwoRowWeight (q + 2) (a + j) (b - j)) := sorry

/-- **[BDeSELS14b, Theorem 2], p. 16**: for `p = q + 2`, `a ≤ b`, `H^{S†}_{a,b}` is the irreducible
module of highest weight `(b, a, 0, …, 0)`. -/
theorem theorem_2 (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) {a b : ℕ} (hab : a ≤ b) :
    IsPolySpIrreducible (q + 2) (sympHarmSDagger (q + 2) a b) ∧
      ∃ v ∈ sympHarmSDagger (q + 2) a b,
        IsPolySpHighestWeight (q + 2) v (spTwoRowWeight (q + 2) b a) ∧
          sympHarmSDagger (q + 2) a b = polySpSpan (q + 2) v := sorry

/-- **[BDeSELS14b, Corollary 8], p. 16**: `H^S_{a,b} ≅ H^{S†}_{b,a}` as irreducible
`𝔰𝔭_{2p}(ℂ)`-modules, through `𝓔†^{a−b}`. -/
theorem corollary_8 (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) (b c : ℕ) :
    ∃ e : sympHarmS (q + 2) ((b : ℤ) + (c : ℕ)) b ≃ₗ[ℂ] sympHarmSDagger (q + 2) b ((b : ℤ) + (c : ℕ)),
      (∀ x, (e x : HZPoly (q + 2 + (q + 2))) = (sympEDagger (q + 2) ^ c) x) ∧
      (∀ g ∈ sympSpGens (q + 2), sympEDagger (q + 2) ^ c * g = g * sympEDagger (q + 2) ^ c) ∧
      IsPolySpIrreducible (q + 2) (sympHarmS (q + 2) ((b : ℤ) + (c : ℕ)) b) ∧
      IsPolySpIrreducible (q + 2) (sympHarmSDagger (q + 2) b ((b : ℤ) + (c : ℕ))) := sorry

/-- **[BDeSELS14b, p. 16]**: Weyl's dimension `dim (a, b)_s` equals `dim H^S_{a,b}`
(`p = q + 2`, `a ≥ b`). -/
theorem display_p16_weyl (q a b : ℕ) (hab : b ≤ a) :
    spWeylDim (q + 2) (spTwoRowWeight (q + 2) a b) =
        ((a : ℚ) - b + 1) * (a + b + 2 * q + 3) * (a + 2 * q + 2).factorial *
            (b + 2 * q + 1).factorial /
          ((2 * q + 3).factorial * (2 * q + 1).factorial * (a + 1).factorial * b.factorial) ∧
      (finrank ℂ (sympHarmS (q + 2) a b) : ℚ) = spWeylDim (q + 2) (spTwoRowWeight (q + 2) a b) := sorry

/-- **[BDeSELS14b, p. 16], as printed**: `dim (a, b)_s = (a − b + 1)(a + b + 2p − 1)(a + 2p − 2)!
(b + 2p − 3)!/((2p − 3)!(a + 1)!b!)` lacks the factor `(2p − 1)!` of the denominator: at `p = 2`,
`(a, b) = (1, 0)` it gives `24`, Weyl's product `4`. -/
theorem display_p16_printed :
    ((1 : ℚ) - 0 + 1) * (1 + 0 + 2 * 2 - 1) * (1 + 2 * 2 - 2).factorial *
          (0 + 2 * 2 - 3).factorial /
        ((2 * 2 - 3).factorial * (1 + 1).factorial * (0 : ℕ).factorial) = 24 ∧
      spWeylDim 2 (spTwoRowWeight 2 1 0) = 4 := sorry

/-- **[BDeSELS14b, Corollary 9], (16)–(17), p. 17**: for `p ≥ 1`,
`P_{a,b} = ⨁_j |z|^{2j} H_{a−j,b−j}`, refined to
`⨁_{j,t} |z|^{2j} 𝓔†^t H^S_{a−j+t,b−j−t}` (16) and `⨁_{j,t} |z|^{2j} 𝓔^t H^{S†}_{a−j−t,b−j+t}` (17),
indexed by `(j, t) ∈ ℕ × ℕ` (the members off the paper's ranges are `0`; both hold for all
`a`, `b`). -/
theorem corollary_9 (hp : 0 < p) (a b : ℤ) :
    (⨆ j : ℕ, (sympHarm p (a - j) (b - j)).map (hzNormSqOp (p + p) ^ j) = sympPoly p a b ∧
      iSupIndep fun j : ℕ => (sympHarm p (a - j) (b - j)).map (hzNormSqOp (p + p) ^ j)) ∧
    (⨆ x : ℕ × ℕ, ((sympHarmS p (a - x.1 + x.2) (b - x.1 - x.2)).map (sympEDagger p ^ x.2)).map
        (hzNormSqOp (p + p) ^ x.1) = sympPoly p a b ∧
      iSupIndep fun x : ℕ × ℕ => ((sympHarmS p (a - x.1 + x.2) (b - x.1 - x.2)).map
        (sympEDagger p ^ x.2)).map (hzNormSqOp (p + p) ^ x.1)) ∧
    (⨆ x : ℕ × ℕ, ((sympHarmSDagger p (a - x.1 - x.2) (b - x.1 + x.2)).map (sympE p ^ x.2)).map
        (hzNormSqOp (p + p) ^ x.1) = sympPoly p a b ∧
      iSupIndep fun x : ℕ × ℕ => ((sympHarmSDagger p (a - x.1 - x.2) (b - x.1 + x.2)).map
        (sympE p ^ x.2)).map (hzNormSqOp (p + p) ^ x.1)) := sorry

/-- **[BDeSELS14b, Corollary 10], p. 17**: for `p ≥ 1`,
`P_k = ⨁_{2t + a + b = k} |z|^{2t} 𝓔†^s H^S_{a,b}`
(`a ≥ b`, `s ≤ a − b`), the restriction of (20) to the degree `k`; the diagrams are `k ≤ 5`. -/
theorem corollary_10 (hp : 0 < p) (k : ℕ) :
    ⨆ (x : ℕ × ℕ × ℕ × ℕ) (_ : 2 * x.1 + x.2.2.1 + x.2.2.2 = k),
        sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2 =
      MvPolynomial.homogeneousSubmodule (Fin (p + p + (p + p))) ℂ k ∧
    iSupIndep fun x : {x : ℕ × ℕ × ℕ × ℕ // 2 * x.1 + x.2.2.1 + x.2.2.2 = k} =>
      sympHowePiece p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 := sorry

/-- **[BDeSELS14b, Corollary 10], the diagram for `P_2`, p. 17**:
`P_2 = r²H^S_{0,0} ⊕ H^{S†}_{0,2} ⊕ 𝓔†H^S_{2,0} ⊕ H^S_{2,0} ⊕ H^S_{1,1}`. -/
theorem corollary_10_two (hp : 0 < p) :
    ⨆ i, ![(sympHarmS p 0 0).map (hzNormSqOp (p + p)), sympHarmSDagger p 0 2,
        (sympHarmS p 2 0).map (sympEDagger p), sympHarmS p 2 0, sympHarmS p 1 1] i =
      MvPolynomial.homogeneousSubmodule (Fin (p + p + (p + p))) ℂ 2 ∧
    iSupIndep ![(sympHarmS p 0 0).map (hzNormSqOp (p + p)), sympHarmSDagger p 0 2,
        (sympHarmS p 2 0).map (sympEDagger p), sympHarmS p 2 0, sympHarmS p 1 1] := sorry

/-! ## §6: the Howe dual pair -/

/-- **[BDeSELS14b, (18)], p. 18**: `P(ℝ^{2n}; ℂ) = ⨁_{k,p,a} r^{2p} H_{a,k−a}`, the
decomposition (6) summed by the degree `k = a + b`. -/
theorem display_18 {n : ℕ} (hn : 0 < n) :
    ⨆ x : ℕ × ℕ × ℕ, hPolyRadial ℂ n x.1 x.2.1 x.2.2 = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ => hPolyRadial ℂ n x.1 x.2.1 x.2.2 := sorry

/-- **[BDeSELS14b, (19)], p. 19**: for `p ≥ 1`,
`P(ℝ^{4p}; ℂ) = ⨁_t [⨁_{a<b} |z|^{2t}(H^{S†}_{a,b} ⊕ ⋯ ⊕ 𝓔^a H^{S†}_{0,b+a}) ⊕
⨁_{a≥b} |z|^{2t}(H^S_{a,b} ⊕ ⋯ ⊕ 𝓔†^b H^S_{a+b,0})]`. -/
theorem display_19 (hp : 0 < p) :
    (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHoweMixPiece p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHoweMixPiece p x.1 x.2.1 x.2.2.1 x.2.2.2 := sorry

/-- **[BDeSELS14b, (20)], p. 19**:
`P(ℝ^{4p}; ℂ) = ⨁_t ⨁_{a ≥ b} ⨁_{s ≤ a−b} |z|^{2t} 𝓔†^s H^S_{a,b}`. -/
theorem display_20 (hp : 0 < p) :
    (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHowePiece p x.1 x.2.1 x.2.2.1 x.2.2.2 := sorry

/-- **[BDeSELS14b, (21)], p. 19**:
`P(ℝ^{4p}; ℂ) = ⨁_t ⨁_{a ≤ b} ⨁_{s ≤ b−a} |z|^{2t} 𝓔^s H^{S†}_{a,b}`. -/
theorem display_21 (hp : 0 < p) :
    (⨆ x : ℕ × ℕ × ℕ × ℕ, sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2) = ⊤ ∧
      iSupIndep fun x : ℕ × ℕ × ℕ × ℕ => sympHowePieceDagger p x.1 x.2.1 x.2.2.1 x.2.2.2 := sorry

/-- **[BDeSELS14b, p. 19]**: the strings stop, `𝓔†^{a−b+1} H^S_{a,b} = 0` and
`𝓔^{b−a+1} H^{S†}_{a,b} = 0`. -/
theorem display_p19 {a b : ℕ} {h h' : HZPoly (p + p)} (hab : b ≤ a) (hh : h ∈ sympHarmS p a b)
    (hh' : h' ∈ sympHarmSDagger p b a) :
    (sympEDagger p ^ (a - b + 1)) h = 0 ∧ (sympE p ^ (a - b + 1)) h' = 0 := sorry

/-- **[BDeSELS14b, Theorem 3], p. 20**: for `p = q + 2`, given the cited highest weight theory,
`P(ℝ^{4p}; ℂ) = ⨁_{a ≥ b} M_{a,b}`, `M_{a,b} = ⨁_{t, s ≤ a−b} |z|^{2t} 𝓔†^s H^S_{a,b}` realizing
`(I∞_{a,b} ⊗ I_{a,b}) ⊗ H_{a,b}`; each `M_{a,b}` is an irreducible
`(𝔰𝔩(2) ⊕ 𝔰𝔩(2)) × 𝔰𝔭_{2p}(ℂ)`-module, `H_{a,b}` of highest weight `(a, b, 0, …, 0)`. -/
theorem theorem_3 (q : ℕ) (hT : PolySpHighestWeightTheory (q + 2)) :
    (⨆ (x : ℕ × ℕ) (_ : x.2 ≤ x.1), sympHoweM (q + 2) x.1 x.2 = ⊤ ∧
      iSupIndep fun x : {x : ℕ × ℕ // x.2 ≤ x.1} => sympHoweM (q + 2) x.1.1 x.1.2) ∧
    ∀ {a b : ℕ}, b ≤ a →
      (∀ T ∈ sympHoweOps (q + 2), ∀ u ∈ sympHoweM (q + 2) a b, T u ∈ sympHoweM (q + 2) a b) ∧
      (∀ U ≤ sympHoweM (q + 2) a b, (∀ T ∈ sympHoweOps (q + 2), ∀ x ∈ U, T x ∈ U) → U ≠ ⊥ →
        U = sympHoweM (q + 2) a b) ∧
      ∃ v ∈ sympHarmS (q + 2) a b, IsPolySpHighestWeight (q + 2) v (spTwoRowWeight (q + 2) a b) ∧
        sympHarmS (q + 2) a b = polySpSpan (q + 2) v := sorry

/-- **[BDeSELS14b, Theorem 3], `I∞_{a,b}`, p. 20**: `h ∈ H^S_{a,b}` is a lowest weight vector of
weight `a + b + 2p` of the harmonic `𝔰𝔩(2)`, and its orbit is an irreducible Verma module. -/
theorem theorem_3_verma (hp : 0 < p) {a b : ℕ} {h : HZPoly (p + p)} (hh : h ∈ sympHarmS p a b) :
    (hzEulerOp (p + p) + hzEulerDaggerOp (p + p) + ((p + p : ℕ) : ℂ) • 1) h =
        ((a + b + (p + p) : ℕ) : ℂ) • h ∧ ((-2 : ℂ) • hzLapOp (p + p)) h = 0 ∧
      ∀ U ≤ lowestSpan ((1 / 2 : ℂ) • hzNormSqOp (p + p)) h,
        (∀ u ∈ U, ((1 / 2 : ℂ) • hzNormSqOp (p + p)) u ∈ U) →
        (∀ u ∈ U, ((-2 : ℂ) • hzLapOp (p + p)) u ∈ U) → U ≠ ⊥ →
        U = lowestSpan ((1 / 2 : ℂ) • hzNormSqOp (p + p)) h := sorry

/-- **[BDeSELS14b, Theorem 3], `I_{a,b}`, p. 20**: the string `span{𝓔†^s h : s ≤ a − b}` is the
irreducible `𝔰𝔩(2)`-module of highest weight `a − b`. -/
theorem theorem_3_string {a b : ℕ} (hab : b ≤ a) {h : HZPoly (p + p)} (hh : h ∈ sympHarmS p a b) :
    (hzEulerDaggerOp (p + p) - hzEulerOp (p + p)) h = (-((a - b : ℕ) : ℂ)) • h ∧ sympE p h = 0 ∧
      (sympEDagger p ^ (a - b + 1)) h = 0 ∧
      ∀ U ≤ lowestSpan (sympEDagger p) h, (∀ u ∈ U, sympEDagger p u ∈ U) →
        (∀ u ∈ U, sympE p u ∈ U) → U ≠ ⊥ → U = lowestSpan (sympEDagger p) h := sorry

/-- **[BDeSELS14b, Theorem 3], the tensor product, p. 20**: `M_{a,b}` is the direct sum of the
copies `|z|^{2t} 𝓔†^s H^S_{a,b}`, `s ≤ a − b`, of `H^S_{a,b}`. -/
theorem theorem_3_tensor (hp : 0 < p) {a b : ℕ} :
    (∀ t s, s ≤ a - b → ∀ h ∈ sympHarmS p a b,
      (hzNormSqOp (p + p) ^ t) ((sympEDagger p ^ s) h) = 0 → h = 0) ∧
    iSupIndep fun x : ℕ × ℕ => sympHowePiece p x.1 x.2 a b := sorry

/-- **[BDeSELS14b, Theorem 3], multiplicity free, p. 20**: for `(a, b) ≠ (a', b')` a linear map
`M_{a,b} → M_{a',b'}` commuting with the Howe dual pair is `0`. -/
theorem theorem_3_multiplicity_free (hp : 0 < p) {a b a' b' : ℕ} (hne : (a, b) ≠ (a', b'))
    (φ : Module.End ℂ (HZPoly (p + p))) (hφ : ∀ x ∈ sympHoweM p a b, φ x ∈ sympHoweM p a' b')
    (hcomm : ∀ T ∈ sympHoweOps p, ∀ x ∈ sympHoweM p a b, φ (T x) = T (φ x)) :
    ∀ x ∈ sympHoweM p a b, φ x = 0 := sorry

/-- **[BDeSELS14b, Theorem 3 and p. 20], as printed**: the highest weight `(a + b, 0, …, 0)` of
`H_{a,b}` fails: for `p = 2`, `a = b = 1`, `dim H^S_{1,1} = 5` while Weyl's dimension at `(2, 0)` is
`10`. -/
theorem theorem_3_printed :
    finrank ℂ (sympHarmS 2 1 1) = 5 ∧ spWeylDim 2 (spTwoRowWeight 2 2 0) = 10 ∧
      (PolySpHighestWeightTheory 2 →
        ¬ ∃ v ∈ sympHarmS 2 1 1, IsPolySpHighestWeight 2 v (spTwoRowWeight 2 2 0)) := sorry

end CliffordAnalysis.Comparator.BDeSELS14b
