/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianCKExtension
public import ClassicalAnalysis.PDE.CauchyKowalevski
public import ClassicalAnalysis.PotentialTheory.PlaneHarmonicCauchyKowalevski
public import CliffordAnalysis.FunctionTheory.DiracHyperplaneCK

/-!
# [BDeSLS11]: The Cauchy–Kovalevskaya extension theorem in Hermitean Clifford analysis

F. Brackx, H. De Schepper, R. Lávička and V. Souček, "The Cauchy–Kovalevskaya extension theorem
in Hermitian Clifford analysis," *J. Math. Anal. Appl.* **381** (2011), no. 2, 649–660,
doi:10.1016/j.jmaa.2011.03.021 (bibliographic data from Crossref). Read on the authors' version,
the TeX source and its PDF (16 pp., dated February 7, 2011; the PDF's pages are cited), whose
numbering the statements follow. pp. 1–3: introduction, Theorem 1 (the Cauchy–Kovalevskaya
theorem), Proposition 1 (the holomorphic and harmonic CK extensions in the plane). pp. 3–5:
preliminaries, (2), Theorem 2 (the monogenic CK extension), (3), (4), the Hermitean setting.
pp. 5–9: §3, (5)–(9), Theorem 3, Remarks 1–2. pp. 10–11: §4, Corollaries 1–2 and the explicit
forms. pp. 11–13: §5, Propositions 2–3, (10)–(12). p. 14: §6, the real-analytic case.

The setting of §3–§4. A polynomial `M` on `ℂⁿ` of bidegree `(a, b)` is
`M = ∑_{i,j} z_n^i (z_nᶜ)^j/(i! j!) p_{a−i,b−j}` with `p_{a−i,b−j}` polynomials on `ℂ^{n−1}`; the
library reads `M` through its array of coefficients `c i j = p_{a−i,b−j} =
∂^i_{z_n}∂^j_{z_nᶜ} M|_{ℂ^{n−1}}`, in a space `W` of polynomials on `ℂ^{n−1}` graded by the bidegree
(`V k l`), with `∂̃_z`, `∂̃_z†` (`Dt`, `Dtd`) and the left multiplications by `𝔣_n`, `𝔣_n†` (`F`,
`Fd`) subject to the relations §3 uses (`HCKSystem`); `∂_z = ∂̃_z + 𝔣_n†∂_{z_n}` and
`∂_z† = ∂̃_z† + 𝔣_n∂_{z_nᶜ}` act on arrays (`arrDz`, `arrDzD`), `h`-monogenic is `IsHMonArr`,
homogeneous of bidegree `(a, b)` is `IsHomArr`, `−¼Δ̃ = −(∂̃∂̃† + ∂̃†∂̃)` is `hckLap`. The splitting
`p = p⁰ + 𝔣_n† p¹` is `p⁰ = 𝔣_n𝔣_n† p`, `p¹ = 𝔣_n p`; "with values in `(⋀†_{n−1})^{(r)} I`" and
"in `(⋀†_{n−1})^{(r−1)} I`" are read as `𝔣_n p = 0` (no `𝔣_n†`-part). §5's Fischer decompositions
are the library's on `ℂ[z, zᶜ] ⊗ A` (`HPoly A n`, `n` the paper's `n − 1`), `P_{a,b,r}` being
`hPolySpin 𝔊 a b (n − r)` and `X_{a,b,r}`, `Y_{a,b,r}` the kernels `kerDz`, `kerDzD`.

Where the formal statement departs from the paper:

* Theorem 1, Proposition 1 and Theorem 2 as in [Bra10] and [Bra20], which print them alike: the
  index set `i < k`, `i + |α| ≤ k`; an open `Ω ⊇ (−a, a)` and the rhombus `|Re z| + |Im z| < a`
  for "`|z| < a`"; `ℝ_{0,m}`-valued functions, `m ≥ 2`, a normal neighbourhood for the last
  coordinate; the printed forms are refuted (*Errata*);
* (4) is stated term by term, `(e_m ∂̃)^{2s} f̃ = (−Δ̃)^s f̃` and
  `(e_m ∂̃)^{2s+1} f̃ = (e_m ∂̃)(−Δ̃)^s f̃`, for `f̃` smooth on all of `ℝ^{m−1}`; "if `f̃` is monogenic
  then `CK[f̃] = f̃`" is stated as `e_m ∂̃ f̃ = 0`, every term of (3) but the first vanishing;
* §3–§4 are stated on the coefficient arrays for any `HCKSystem`, of which the polynomials on
  `ℂ^{n−1}` with values in `A ⊇ ℂ_{2n}` are an instance (`section_3_setting`); the compatibility
  conditions
  are imposed for every `r` (the paper drops them for `r = n − 1`, resp. `r = 1`, where they hold
  by the spinor degree); (5)–(6) are stated for all `i, j`, the conditions outside the printed
  ranges holding by the grading; the forms of `M⁰_{a,b}`, `M¹_{a,b}` and `M_{a,b}` with
  `(z_n ∂̃ 𝔣_n + z_nᶜ ∂̃† 𝔣_n†)^k` are read through the coefficients they produce, which are those
  of the forms with `(−¼Δ̃)^m` (`ckSlot0`, `ckSlot1`);
* Remarks 1 and 2: `r = 0` is read as "no `𝔣_n†`-part" (`𝔣_n c = 0`), `r = n` as `𝔣_n† c = 0`;
  the anti-holomorphy (holomorphy) of the data and `a = 0` (`b = 0`), quoted from [BBDeSES07b],
  are not re-derived: the remarks are stated as the vanishing of the other coefficients and
  `∂̃ p = 0 = ∂̃† p`;
* §5: `S^{(r)}`-valued read as `β p = (n − r) p`-graded as in [BDeSLS10]; the dimension counts
  `x_{a,b,r}`, `y_{a,b,r}` are stated as the closed forms solving the recurrences (10)–(11) with
  `p_{a,b,r}`, `q_{a,b,r}` (`hckX`, `hckY`, `hckP`, `hckQ`), and (12) both as their sum and as
  `dim M^{(r)}_{a,b}(S)` through [BDS10]'s count; the Weyl dimension formula and Figure 2 are
  [BDS10]'s and are not restated;
* §6 (the real-analytic case) is not formalized: the array model has no convergent power series.

This file is [BDeSLS11]'s reference key: `references.md` points here and records how the paper
was read.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric Complex InnerProductSpace
open ClassicalAnalysis
open scoped Nat ContDiff

namespace CliffordAnalysis.BDeSLS11

/-! ## Introduction (pp. 1–3) -/

/-- **[BDeSLS11, Theorem 1], p. 1**: for `k ≥ 1`, `f₀, …, f_{k−1}` analytic at the origin and `g`
analytic at the jet of the data, `∂_t^k h = g(x, t, ∂_t^i ∂_x^α h)` (`i < k`, `i + |α| ≤ k`),
`∂_t^j h(x, 0) = f_j(x)` has a solution analytic on an open neighbourhood `U` of the origin, the
only analytic one on `U`. -/
theorem theorem_1 {n k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → ℝ) → ℝ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0)) :
    ∃ U, IsOpen U ∧ IsPreconnected U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
      ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ h U ∧
        (∀ p ∈ U, mixedPartial k 0 h p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
        (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) ∧
        ∀ g, AnalyticOnNhd ℝ g U →
          (∀ p ∈ U, mixedPartial k 0 g p = F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p)) →
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 g (x, 0) = f j x) →
            EqOn g h U :=
  cauchyKowalevski_scalar hk F f hf hF

/-- **[BDeSLS11, Theorem 1], p. 1**, the uniqueness: two solutions analytic at the origin with
the same data agree near the origin (systems, `h` with values in `ℝᴺ`). -/
theorem theorem_1_unique {n N k : ℕ} (hk : 0 < k)
    (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndex n k → Fin N → ℝ) → (Fin N → ℝ))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → (Fin N → ℝ)) (hf : ∀ j < k, AnalyticAt ℝ (f j) 0)
    (hF : AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0))
    {g h : EuclideanSpace ℝ (Fin n) × ℝ → (Fin N → ℝ)} (hg : AnalyticAt ℝ g 0)
    (hh : AnalyticAt ℝ h 0)
    (hgP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 g p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 g p))
    (hhP : ∀ᶠ p in 𝓝 0, mixedPartial k 0 h p =
      F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p))
    (hgD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 g (x, 0) = f j x)
    (hhD : ∀ᶠ x in 𝓝 0, ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) : g =ᶠ[𝓝 0] h :=
  cauchyKowalevski_germ_unique hk F f hf hF hg hh hgP hhP hgD hhD

/-- **[BDeSLS11, Proposition 1], p. 2**, (1): for `f₀` real-analytic in `|x| < a`,
`F(x + it) = exp(it d/dx)[f₀(x)] = ∑_k (1/k!) i^k t^k f₀^{(k)}(x)` converges on an open `Ω ⊆ ℂ`
containing `(−a, a)`, is holomorphic there, and `F|_{t=0} = f₀`. -/
theorem proposition_1 {a : ℝ} {f₀ : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re)
        (holomorphicCKSeries f₀ z)) ∧
      DifferentiableOn ℂ (holomorphicCKSeries f₀) Ω ∧
      ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x :=
  exists_isOpen_holomorphicCKSeries hf

/-- **[BDeSLS11, Proposition 1], p. 2**, on the disc: if `f₀` is the restriction of a `g`
holomorphic in `|z| < a`, the series converges to `g` on `|Re z| + |Im z| < a`. -/
theorem proposition_1_rhombus {a : ℝ} {f₀ : ℝ → ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 a)) (hgf : ∀ x ∈ Ioo (-a) a, g x = f₀ x) {z : ℂ}
    (hz : |z.re| + |z.im| < a) :
    HasSum (fun k : ℕ ↦ ((I * z.im) ^ k / k !) * iteratedDeriv k f₀ z.re) (g z) ∧
      holomorphicCKSeries f₀ z = g z :=
  hasSum_holomorphicCKSeries_of_ball hg hgf hz

/-- **[BDeSLS11, Proposition 1], p. 2**, harmonic part: for `f₀`, `f₁` real-analytic in `|x| < a`,
`G = ∑_j ((−1)^j/(2j)!) t^{2j} f₀^{(2j)} + ∑_j ((−1)^j/(2j+1)!) t^{2j+1} f₁^{(2j)}` converges
on an open `Ω ⊇ (−a, a)`, is harmonic there, `G|_{t=0} = f₀` and `∂_t G|_{t=0} = f₁`. -/
theorem proposition_1_harmonic {a : ℝ} {f₀ f₁ : ℝ → ℂ}
    (hf₀ : AnalyticOnNhd ℝ f₀ (Ioo (-a) a)) (hf₁ : AnalyticOnNhd ℝ f₁ (Ioo (-a) a)) :
    ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ Ioo (-a) a, (x : ℂ) ∈ Ω) ∧
      (∀ z ∈ Ω, Summable (harmonicCKEvenTerm f₀ z) ∧ Summable (harmonicCKOddTerm f₁ z)) ∧
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) Ω ∧
      ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
        fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x :=
  exists_isOpen_harmonicCKSeries hf₀ hf₁

/-! ## Preliminaries (pp. 3–5) -/

/-- **[BDeSLS11, (2)], p. 3**: `e_α e_β + e_β e_α = −2δ_{αβ}`. -/
theorem equation_2 {R : Type*} [Ring R] {m : ℕ} (𝔊 : CliffordGens R m) (i j : Fin m) :
    𝔊.G i * 𝔊.G i = -1 ∧ (i ≠ j → 𝔊.G i * 𝔊.G j + 𝔊.G j * 𝔊.G i = 0) :=
  ⟨𝔊.G_sq i, fun h => by rw [𝔊.G_anticomm i j h, neg_add_cancel]⟩

/-- **[BDeSLS11, Theorem 2], p. 3**, `m = n + 1 ≥ 2`: an `ℝ_{0,m}`-valued `f̃`, real-analytic in
an open `Ω̃ ⊆ ℝ^{m−1}` (`X_m = 0`), has a monogenic extension `f` to an open neighbourhood `Ω` of
`Ω̃`, normal for `X_m`, unique there. -/
theorem theorem_2 {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hf₀ : AnalyticOnNhd ℝ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (f₀ x)) Ω₀) :
    ∃ Ω : Set (EuclideanPoint (n + 1)), IsLastNormalNhd Ω₀ Ω ∧
      ∃ f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
        SmoothMonogenicOnNhd f Ω ∧ (∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) ∧
        ∀ g : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1),
          SmoothMonogenicOnNhd g Ω → (∀ x ∈ Ω₀, g (Fin.snoc x 0) = f₀ x) → EqOn g f Ω :=
  exists_isLastNormalNhd_smoothMonogenicOnNhd_snoc_eq hn hΩ₀ hf₀

/-- **[BDeSLS11, Theorem 2], p. 3**, (3): near the origin
`f(X₁, …, X_m) = exp(X_m e_m ∂̃)[f̃] = ∑_k (1/k!) X_m^k (e_m ∂̃)^k [f̃]`, in coordinates. -/
theorem equation_3 {n : ℕ} (hn : n ≠ 0) {Ω₀ : Set (EuclideanPoint n)} (hΩ₀ : IsOpen Ω₀)
    (h0 : (0 : EuclideanPoint n) ∈ Ω₀) {Ω : Set (EuclideanPoint (n + 1))} (hΩ : IsOpen Ω)
    (hsub : ∀ x ∈ Ω₀, (Fin.snoc x 0 : EuclideanPoint (n + 1)) ∈ Ω)
    {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    {f : EuclideanPoint (n + 1) → EuclideanCliffordAlgebra (n + 1)}
    (hf : SmoothMonogenicOnNhd f Ω) (hres : ∀ x ∈ Ω₀, f (Fin.snoc x 0) = f₀ x) :
    ∃ V ∈ 𝓝 (0 : EuclideanPoint (n + 1)), ∀ X ∈ V,
      HasSum (fun k : ℕ => (X (Fin.last n) ^ k / (k.factorial : ℝ)) •
          euclideanCliffordCoordinateEquiv (n + 1) ((hyperplaneCKOperator^[k] f₀) (Fin.init X)))
        (euclideanCliffordCoordinateEquiv (n + 1) (f X)) :=
  exists_mem_nhds_hasSum_hyperplaneCKOperator_iterate hn hΩ₀ h0 hΩ hsub hf hres

/-- **[BDeSLS11, (4)], p. 3**: the CK operator is the sum of a scalar and a bivector part,
`exp(X_m e_m ∂̃) = ∑_s ((−1)^s/(2s)!) X_m^{2s} Δ̃^s + ((−1)^s/(2s+1)!) X_m^{2s+1} (e_m ∂̃) Δ̃^s`,
term by term: for `f̃` smooth, `(e_m ∂̃)^{2s} f̃ = (−Δ̃)^s f̃` and
`(e_m ∂̃)^{2s+1} f̃ = (e_m ∂̃)(−Δ̃)^s f̃`, `Δ̃` the Laplacian of `ℝ^{m−1}`. -/
theorem equation_4 {n : ℕ} {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (hf₀ : ContDiff ℝ ∞ (fun x => euclideanCliffordCoordinateEquiv (n + 1) (f₀ x))) (s : ℕ) :
    hyperplaneCKOperator^[2 * s] f₀ = (fun h x => -hyperplaneLaplacian h x)^[s] f₀ ∧
      hyperplaneCKOperator^[2 * s + 1] f₀ =
        hyperplaneCKOperator ((fun h x => -hyperplaneLaplacian h x)^[s] f₀) :=
  hyperplaneCKOperator_iterate_even_odd (cliffordSmooth_hyperplaneLift hf₀) s

/-- **[BDeSLS11, p. 4]**: if `f̃` is monogenic, `∂̃ f̃ = 0`, then `e_m ∂̃ f̃ = 0`: every term of (3)
but the first vanishes and `CK[f̃] = f̃`. -/
theorem section_2_monogenic {n : ℕ} {f₀ : EuclideanPoint n → EuclideanCliffordAlgebra (n + 1)}
    (h : hyperplaneDirac f₀ = 0) : hyperplaneCKOperator f₀ = 0 := by
  funext x; simp [hyperplaneCKOperator, h]

/-- **[BDeSLS11, §2], p. 4**: the Witt basis `𝔣ⱼ = ½(eⱼ − i e_{n+j})`, `𝔣ⱼ† = −½(eⱼ + i e_{n+j})`,
the Grassmann identities and the duality `𝔣ⱼ𝔣ₖ† + 𝔣ₖ†𝔣ⱼ = δⱼₖ`. -/
theorem section_2_witt {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))
    (j k : Fin n) :
    S.witt j = (1 / 2 : ℂ) • (S.G (Fin.castAdd n j) - Complex.I • S.G (Fin.natAdd n j)) ∧
    S.wittDagger j = -((1 / 2 : ℂ) • (S.G (Fin.castAdd n j) + Complex.I • S.G (Fin.natAdd n j))) ∧
    S.witt j * S.witt k + S.witt k * S.witt j = 0 ∧
    S.wittDagger j * S.wittDagger k + S.wittDagger k * S.wittDagger j = 0 ∧
    S.witt j * S.wittDagger k + S.wittDagger k * S.witt j = if j = k then 1 else 0 :=
  ⟨S.witt_eq j, S.wittDagger_eq j, S.witt_anticomm j k, S.wittDagger_anticomm j k,
    S.witt_mul_wittDagger_add j k⟩

/-- **[BDeSLS11, §2], pp. 4–5**: `z² = (z†)² = ∂_z² = (∂_z†)² = 0`, `Δ = 4(∂_z∂_z† + ∂_z†∂_z)` and
`z z† + z† z = |z|²`. -/
theorem section_2_hermitean {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ}
    (S : DiracWeylSystem R (n + n)) :
    S.hz * S.hz = 0 ∧ S.hzDagger * S.hzDagger = 0 ∧ S.hDirac * S.hDirac = 0 ∧
    S.hDiracDagger * S.hDiracDagger = 0 ∧
    S.laplacian = (4 : ℂ) • (S.hDirac * S.hDiracDagger + S.hDiracDagger * S.hDirac) ∧
    S.hz * S.hzDagger + S.hzDagger * S.hz = S.hNormSq :=
  ⟨S.hz_mul_hz, S.hzDagger_mul_hzDagger, S.hDirac_mul_hDirac, S.hDiracDagger_mul_hDiracDagger,
    S.laplacian_eq, S.hz_mul_hzDagger_add⟩

/-! ## The Hermitean CK extension (pp. 5–9) -/

/-- **[BDeSLS11, §3], pp. 5–6**, the setting: on the `A`-valued polynomials in
`(z₁, …, z_{n−1})` (`HPoly A m`, `n = m + 1`), graded by the bidegree, `∂̃_z`, `∂̃_z†` (the
Hermitean Dirac operators of `𝔣₁, …, 𝔣_{n−1}`) and the multiplications by `𝔣_n`, `𝔣_n†` satisfy
the relations used in §3: `∂̃² = ∂̃†² = 0`, `𝔣_n² = 𝔣_n†² = 0`, `𝔣_n𝔣_n† + 𝔣_n†𝔣_n = 1`, and
`𝔣_n`, `𝔣_n†` anticommute with `∂̃_z`, `∂̃_z†`, which lower the bidegree. -/
theorem section_3_setting {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}
    (𝔊 : CliffordGens A (m + 1 + (m + 1))) :
    HCKSystem (hPolyHom A m) (hPolyDW (hckRestrictGens 𝔊)).hDirac
      (hPolyDW (hckRestrictGens 𝔊)).hDiracDagger (coefOp (𝔊.witt (Fin.last m)))
      (coefOp (𝔊.wittDagger (Fin.last m))) :=
  hckSystem_hPoly 𝔊

section CK

variable {W : Type*} [AddCommGroup W] [Module ℂ W] {V : ℤ → ℤ → Submodule ℂ W}
  {Dt Dtd F Fd : W →ₗ[ℂ] W}

/-- **[BDeSLS11, (5)–(6)], p. 7**: `M` is Hermitean monogenic iff
`𝔣_n† p_{a−i−1,b−j} + ∂̃_z p_{a−i,b−j} = 0` and `𝔣_n p_{a−i,b−j−1} + ∂̃_z† p_{a−i,b−j} = 0`. -/
theorem equation_5_6 {c : ℕ → ℕ → W} :
    IsHMonArr Dt Dtd F Fd c ↔ (∀ i j, Fd (c (i + 1) j) + Dt (c i j) = 0) ∧
      ∀ i j, F (c i (j + 1)) + Dtd (c i j) = 0 :=
  HCKSystem.isHMonArr_iff

/-- **[BDeSLS11, (7)], p. 7**: `p_{a−i−1,b−j−1} = −¼Δ̃ p_{a−i,b−j}`, `Δ̃ = 4(∂̃∂̃† + ∂̃†∂̃)`. -/
theorem equation_7 (hS : HCKSystem V Dt Dtd F Fd) {c : ℕ → ℕ → W}
    (hc : IsHMonArr Dt Dtd F Fd c) (i j : ℕ) :
    c (i + 1) (j + 1) = (-(1 / 4 : ℂ) • ((4 : ℂ) • (Dt * Dtd + Dtd * Dt))) (c i j) := by
  rw [hckLap_eq]; exact hS.diag hc i j

/-- **[BDeSLS11, §3, (i)–(iv), (8), (9)], pp. 7–8**: the compatibility conditions
`∂̃ p⁰ = 0`, `∂̃† p¹ = 0` and the calculation rules `p⁰_{a−i,b−j} = ∂̃ p¹_{a−i+1,b−j}`,
`p¹_{a−i,b−j} = −∂̃† p⁰_{a−i,b−j+1}` (`p⁰ = 𝔣_n𝔣_n† p`, `p¹ = 𝔣_n p`). -/
theorem equation_8_9 (hS : HCKSystem V Dt Dtd F Fd) {c : ℕ → ℕ → W}
    (hc : IsHMonArr Dt Dtd F Fd c) (i j : ℕ) :
    Dt (F (Fd (c i j))) = 0 ∧ F (Fd (c (i + 1) j)) = Dt (F (c i j)) ∧
      Dtd (F (c i j)) = 0 ∧ F (c i (j + 1)) = -Dtd (F (Fd (c i j))) :=
  hS.split hc i j

/-- **[BDeSLS11, p. 8]**, (8) and (9) together: `p¹_{a−i,b−j} = −∂̃†∂̃ p¹_{a−i+1,b−j+1}` and
`p⁰_{a−i,b−j} = −∂̃∂̃† p⁰_{a−i+1,b−j+1}`. -/
theorem equation_8_9_together (hS : HCKSystem V Dt Dtd F Fd) {c : ℕ → ℕ → W}
    (hc : IsHMonArr Dt Dtd F Fd c) (i j : ℕ) :
    F (c (i + 1) (j + 1)) = -Dtd (Dt (F (c i j))) ∧
      F (Fd (c (i + 1) (j + 1))) = -Dt (Dtd (F (Fd (c i j)))) :=
  hS.split_diag hc i j

/-- **[BDeSLS11, Theorem 3], p. 9**: for `p⁰_{a,b−j}` (`j ≤ b`) and `p¹_{a−i,b}` (`i ≤ a`) of
bidegrees `(a, b − j)`, `(a − i, b)`, without `𝔣_n†`-part, with `∂̃ p⁰_{a,b−j} = 0` and
`∂̃† p¹_{a−i,b} = 0`, there is a unique Hermitean monogenic homogeneous `M_{a,b}` with
(i) `M_{a,b}| = p⁰_{a,b} + 𝔣_n† p¹_{a,b}`, (ii) `∂^j_{z_nᶜ} M_{a,b}| = p⁰_{a,b−j} −
𝔣_n† ∂̃† p⁰_{a,b−j+1}`, `1 ≤ j ≤ b`, (iii) `∂^i_{z_n} M_{a,b}| = ∂̃ p¹_{a−i+1,b} + 𝔣_n† p¹_{a−i,b}`,
`1 ≤ i ≤ a`. -/
theorem theorem_3 (hS : HCKSystem V Dt Dtd F Fd) {a b : ℕ} {g0 g1 : ℕ → W}
    (hg0 : ∀ j ≤ b, g0 j ∈ V a ((b : ℤ) - j)) (hg1 : ∀ i ≤ a, g1 i ∈ V ((a : ℤ) - i) b)
    (hF0 : ∀ j ≤ b, F (g0 j) = 0) (hF1 : ∀ i ≤ a, F (g1 i) = 0)
    (hD0 : ∀ j ≤ b, Dt (g0 j) = 0) (hD1 : ∀ i ≤ a, Dtd (g1 i) = 0) :
    ∃! c : ℕ → ℕ → W, IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧
      c 0 0 = g0 0 + Fd (g1 0) ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = g0 j - Fd (Dtd (g0 (j - 1)))) ∧
      ∀ i, 1 ≤ i → i ≤ a → c i 0 = Dt (g1 (i - 1)) + Fd (g1 i) :=
  hS.existsUnique_ck hg0 hg1 hF0 hF1 hD0 hD1

/-- **[BDeSLS11, Remark 1], p. 9**: for `r = 0` (no `𝔣_n†`-part), `M` is Hermitean monogenic iff
all `p_{a−i,b−j}` with `i ≥ 1` vanish and `∂̃ p_{a,b−j} = 0 = ∂̃† p_{a,b−j}`:
`M = ∑_j (z_nᶜ)^j/j! p_{a,b−j}`. -/
theorem remark_1 (hS : HCKSystem V Dt Dtd F Fd) {c : ℕ → ℕ → W} (hF : ∀ i j, F (c i j) = 0) :
    IsHMonArr Dt Dtd F Fd c ↔
      (∀ i j, c (i + 1) j = 0) ∧ ∀ j, Dt (c 0 j) = 0 ∧ Dtd (c 0 j) = 0 :=
  hS.remark_1 hF

/-- **[BDeSLS11, Remark 2], p. 9**: for `r = n` (`𝔣_n† p = 0`), `M` is Hermitean monogenic iff
all `p_{a−i,b−j}` with `j ≥ 1` vanish and `∂̃ p_{a−i,b} = 0 = ∂̃† p_{a−i,b}`:
`M = ∑_i z_n^i/i! p_{a−i,b}`. -/
theorem remark_2 (hS : HCKSystem V Dt Dtd F Fd) {c : ℕ → ℕ → W} (hF : ∀ i j, Fd (c i j) = 0) :
    IsHMonArr Dt Dtd F Fd c ↔
      (∀ i j, c i (j + 1) = 0) ∧ ∀ i, Dt (c i 0) = 0 ∧ Dtd (c i 0) = 0 :=
  hS.remark_2 hF

/-! ## Construction formulae (pp. 10–11) -/

/-- **[BDeSLS11, Corollary 1], p. 10**, with the explicit form of `M⁰_{a,b}`, p. 10:
`M⁰ = ∑_m z_n^m(z_nᶜ)^m/(m!)² (−¼Δ̃)^m[p⁰_{a,b}] +
∑_m z_n^m(z_nᶜ)^{m+1}/(m!(m+1)!) (−¼Δ̃)^m ∂̃†[𝔣_n† p⁰_{a,b}]` (`ckSlot0 0`). -/
theorem corollary_1 (hS : HCKSystem V Dt Dtd F Fd) {a b : ℕ} {p : W} (hp : p ∈ V a b)
    (hF : F p = 0) (hD : Dt p = 0) :
    ∃! c : ℕ → ℕ → W, IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧ c 0 0 = p ∧
      c 0 1 = -Fd (Dtd p) ∧ (∀ j, 2 ≤ j → j ≤ b → c 0 j = 0) ∧
      (∀ i, 1 ≤ i → i ≤ a → c i 0 = 0) ∧ c = ckSlot0 Dt Dtd Fd 0 p :=
  hS.existsUnique_ck_zero hp hF hD

/-- **[BDeSLS11, Corollary 2], p. 10**, with the explicit form of `M¹_{a,b}`, p. 11:
`M¹ = ∑_m z_n^m(z_nᶜ)^m/(m!)² (−¼Δ̃)^m[𝔣_n† p¹_{a,b}] +
∑_m z_n^{m+1}(z_nᶜ)^m/((m+1)! m!) (−¼Δ̃)^m ∂̃[p¹_{a,b}]` (`ckSlot1 0`). -/
theorem corollary_2 (hS : HCKSystem V Dt Dtd F Fd) {a b : ℕ} {p : W} (hp : p ∈ V a b)
    (hF : F p = 0) (hD : Dtd p = 0) :
    ∃! c : ℕ → ℕ → W, IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧ c 0 0 = Fd p ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = 0) ∧ c 1 0 = Dt p ∧
      (∀ i, 2 ≤ i → i ≤ a → c i 0 = 0) ∧ c = ckSlot1 Dt Dtd Fd 0 p :=
  hS.existsUnique_ck_one hp hF hD

/-- **[BDeSLS11, p. 11]**: the CK extension of Theorem 3 is
`M_{a,b} = ∑_{j ≤ b} M⁰_{a,b−j} + ∑_{i ≤ a} M¹_{a−i,b}`, with `M⁰_{a,b−j}` the extension of
`p⁰_{a,b−j}` placed at `∂^j_{z_nᶜ}` (coefficients `(−¼Δ̃)^m p⁰_{a,b−j}` at `z_n^m (z_nᶜ)^{j+m}`) and
`M¹_{a−i,b}` that of `𝔣_n† p¹_{a−i,b}` placed at `∂^i_{z_n}`. -/
theorem section_4_sum (hS : HCKSystem V Dt Dtd F Fd) {a b : ℕ} {g0 g1 : ℕ → W}
    (hg0 : ∀ j ≤ b, g0 j ∈ V a ((b : ℤ) - j)) (hg1 : ∀ i ≤ a, g1 i ∈ V ((a : ℤ) - i) b)
    (hF0 : ∀ j ≤ b, F (g0 j) = 0) (hF1 : ∀ i ≤ a, F (g1 i) = 0)
    (hD0 : ∀ j ≤ b, Dt (g0 j) = 0) (hD1 : ∀ i ≤ a, Dtd (g1 i) = 0) {c : ℕ → ℕ → W}
    (hc : IsHomArr V a b c ∧ IsHMonArr Dt Dtd F Fd c ∧ c 0 0 = g0 0 + Fd (g1 0) ∧
      (∀ j, 1 ≤ j → j ≤ b → c 0 j = g0 j - Fd (Dtd (g0 (j - 1)))) ∧
      ∀ i, 1 ≤ i → i ≤ a → c i 0 = Dt (g1 (i - 1)) + Fd (g1 i)) :
    c = ∑ j ∈ Finset.range (b + 1), ckSlot0 Dt Dtd Fd j (g0 j) +
      ∑ i ∈ Finset.range (a + 1), ckSlot1 Dt Dtd Fd i (g1 i) :=
  hS.ck_eq_sum hg0 hg1 hF0 hF1 hD0 hD1 hc

end CK

/-! ## Dimensional analysis (pp. 11–13) -/

section Fischer

variable {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] (𝔊 : CliffordGens A (n + n))

/-- **[BDeSLS11, Proposition 2], p. 12**, (10): `P_{a,b,r} = X_{a,b,r} ⊕ z̃ X_{a−1,b,r+1}`
(polynomials on `ℂ^{n−1}`, the library's `n`; `r = n − v`). -/
theorem proposition_2 (a b r : ℤ) :
    hPolySpin 𝔊 a b (n - r) = kerDz 𝔊 a b (n - r) ⊔
        (kerDz 𝔊 (a - 1) b (n - r - 1)).map (hPolyDW 𝔊).hz ∧
      Disjoint (kerDz 𝔊 a b (n - r)) ((kerDz 𝔊 (a - 1) b (n - r - 1)).map (hPolyDW 𝔊).hz) :=
  hPolySpin_eq_kerDz_sup a b (n - r)

/-- **[BDeSLS11, proof of Proposition 2], p. 12**: for `ψ ∈ X_{a−1,b,r+1}` and `a + r ≠ 0`,
`φ = z̃ψ/(a + r) ∈ P_{a,b,r}` and `∂̃_z φ = ψ`. -/
theorem proposition_2_proof {a b r : ℤ} (hc : (a : ℂ) + n - (n - r : ℤ) ≠ 0) {ψ : HPoly A n}
    (hψ : ψ ∈ kerDz 𝔊 (a - 1) b (n - r - 1)) :
    ((a : ℂ) + n - (n - r : ℤ))⁻¹ • (hPolyDW 𝔊).hz ψ ∈ hPolySpin 𝔊 a b (n - r) ∧
      (hPolyDW 𝔊).hDirac (((a : ℂ) + n - (n - r : ℤ))⁻¹ • (hPolyDW 𝔊).hz ψ) = ψ :=
  hDirac_smul_hz_of_kerDz hc hψ

/-- **[BDeSLS11, Proposition 3], p. 12**, (11): `Q_{a,b,r} = Y_{a,b,r} ⊕ z̃† Y_{a,b−1,r−1}`
(`Q_{a,b,r}` of spinor degree `r − 1` in `⋀†_{n−1}`, `v = n − (r − 1)`). -/
theorem proposition_3 (a b r : ℤ) :
    hPolySpin 𝔊 a b (n - (r - 1)) = kerDzD 𝔊 a b (n - (r - 1)) ⊔
        (kerDzD 𝔊 a (b - 1) (n - (r - 1) + 1)).map (hPolyDW 𝔊).hzDagger ∧
      Disjoint (kerDzD 𝔊 a b (n - (r - 1)))
        ((kerDzD 𝔊 a (b - 1) (n - (r - 1) + 1)).map (hPolyDW 𝔊).hzDagger) :=
  hPolySpin_eq_kerDzD_sup a b (n - (r - 1))

/-- **[BDeSLS11, Proposition 3], p. 12**, "in a similar way": for `ψ ∈ Y_{a,b−1,r−1}` and
`b + v ≠ 0`, `φ = z̃†ψ/(b + v) ∈ Q_{a,b,r}` and `∂̃_z† φ = ψ`. -/
theorem proposition_3_proof {a b v : ℤ} (hc : (b : ℂ) + v ≠ 0) {ψ : HPoly A n}
    (hψ : ψ ∈ kerDzD 𝔊 a (b - 1) (v + 1)) :
    ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hzDagger ψ ∈ hPolySpin 𝔊 a b v ∧
      (hPolyDW 𝔊).hDiracDagger (((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hzDagger ψ) = ψ :=
  hDiracDagger_smul_hzDagger_of_kerDzD hc hψ

end Fischer

/-- **[BDeSLS11, p. 12]**: the closed forms `x_{a,b,r} = r/(a + r) C(n − 1, r) C(a + n − 1, a)
C(b + n − 2, b)` and `y_{a,b,r} = r/(b + n − r) C(n − 1, r) C(a + n − 2, a) C(b + n − 1, b)` solve
the recurrences `p_{a,b,r} = x_{a,b,r} + x_{a−1,b,r+1}`, `q_{a,b,r} = y_{a,b,r} + y_{a,b−1,r−1}`
(`0 < r < n`), with `p_{a,b,r} = C(n − 1, r) C(a + n − 2, a) C(b + n − 2, b)`,
`q_{a,b,r} = C(n − 1, r − 1) C(a + n − 2, a) C(b + n − 2, b)`. -/
theorem section_5_recurrences {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    hckP n (a + 1) b r = hckX n (a + 1) b r + hckX n a b (r + 1) ∧ hckP n 0 b r = hckX n 0 b r ∧
      hckQ n a (b + 1) r = hckY n a (b + 1) r + hckY n a b (r - 1) ∧
      hckQ n a 0 r = hckY n a 0 r :=
  ⟨hckP_eq_add hr hrn, hckP_zero hr, hckQ_eq_add hr hrn, hckQ_zero hr hrn⟩

/-- **[BDeSLS11, (12)], p. 13**: `∑_{j ≤ b} x_{a,j,r} + ∑_{i ≤ a} y_{i,b,r} =
(a + b + n) r/((a + r)(b + n − r)) C(n − 1, r) C(a + n − 1, a) C(b + n − 1, b)`. -/
theorem equation_12 {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    ∑ j ∈ Finset.range (b + 1), hckX n a j r + ∑ i ∈ Finset.range (a + 1), hckY n i b r =
      ((a : ℚ) + b + n) * r / (((a : ℚ) + r) * ((b : ℚ) + n - r)) * ((n - 1).choose r : ℚ) *
        ((a + n - 1).choose a : ℚ) * ((b + n - 1).choose b : ℚ) :=
  hck_sum_eq_dimForm hr hrn

/-- **[BDeSLS11, p. 13]**: (12) "exactly coincides" with [BDS10]'s
`m^{(r)}_{a,b} = (a + b + n)/(a + r) C(b + n − r − 1, b) C(b + n − 1, r − 1) C(a + n − 1, a)`. -/
theorem equation_12_coincides {n a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    hckDimForm n a b r = ((a : ℚ) + b + n) / ((a : ℚ) + r) * ((b + n - r - 1).choose b : ℚ) *
      ((b + n - 1).choose (r - 1) : ℚ) * ((a + n - 1).choose a : ℚ) :=
  (hckDimForm_eq hr hrn).1

/-- **[BDeSLS11, (12)], p. 13**, as a dimension: for `0 < r < n` and `dim S^{(v)} = C(n, v)`,
`dim HM^{(r)}_{a,b} = (a + b + n) r/((a + r)(b + n − r)) C(n − 1, r) C(a + n − 1, a)
C(b + n − 1, b)` (`HM^{(r)}` is the library's `M^{(n−r)}`). -/
theorem equation_12_dimension {n : ℕ} {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {𝔊 : CliffordGens A (n + n)} {I : A} {ι : Type*} [Fintype ι] (bA : Module.Basis ι ℂ A)
    (hI : I * I = I) (hs : ∀ v : ℕ, v ≤ n → Module.finrank ℂ (spinorPart 𝔊 I v) = n.choose v)
    {a b r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (Module.finrank ℂ ↥(hMonSpin 𝔊 a b (n - r : ℕ) ⊓ hSpinorVal I) : ℚ) = hckDimForm n a b r :=
  finrank_hMonSpinS_eq_hckDimForm bA hI hs hr hrn

/-! ## Errata: the printed forms that fail -/

/-- **[BDeSLS11, Theorem 1], p. 1**, as printed, with the index set `|α| + i ≤ k`, which admits
`(i, α) = (k, 0)`: for `g = J_{(k,0)} + 1` the equation reads `∂_t^k h = ∂_t^k h + 1`
(`n = k = 1`). The corrected index set `i < k` is `theorem_1`. -/
theorem theorem_1_printed : ¬ ∀ (n k : ℕ), 0 < k →
    ∀ (F : EuclideanSpace ℝ (Fin n) × ℝ × (ckJetIndexPrinted n k → ℝ) → ℝ)
      (f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ j < k, AnalyticAt ℝ (f j) 0) →
      AnalyticAt ℝ F (0, 0, fun ι => dataPartial ι.1.2 (f ι.1.1) 0) →
      ∃ U, IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin n)), (0 : ℝ)) ∈ U ∧
        ∃ h : EuclideanSpace ℝ (Fin n) × ℝ → ℝ, AnalyticOnNhd ℝ h U ∧
          (∀ p ∈ U, mixedPartial k 0 h p =
            F (p.1, p.2, fun ι => mixedPartial ι.1.1 ι.1.2 h p)) ∧
          (∀ x, (x, (0 : ℝ)) ∈ U → ∀ j < k, mixedPartial j 0 h (x, 0) = f j x) :=
  not_cauchyKowalevski_printed

/-- **[BDeSLS11, Proposition 1], p. 2**, holomorphic part as printed: "`F` is holomorphic in
`|z| < a` and `F|_{t=0} = f₀`". It fails for `a = 2`, `f₀(x) = 1/(1 + x²)`. The corrected forms
are `proposition_1` and `proposition_1_rhombus`. -/
theorem proposition_1_printed :
    ¬ ∀ a > 0, ∀ f₀ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      DifferentiableOn ℂ (holomorphicCKSeries f₀) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, holomorphicCKSeries f₀ x = f₀ x :=
  not_holomorphicCKSeries_printed

/-- **[BDeSLS11, Proposition 1], p. 2**, harmonic part as printed: "`G` is harmonic in `|z| < a`,
`G|_{t=0} = f₀`, `∂_t G|_{t=0} = f₁`". It fails for `a = 2`, `f₀(x) = 1/(1 + x²)`, `f₁ = 0`. The
corrected form is `proposition_1_harmonic`. -/
theorem proposition_1_harmonic_printed :
    ¬ ∀ a > 0, ∀ f₀ f₁ : ℝ → ℂ, AnalyticOnNhd ℝ f₀ (Ioo (-a) a) →
      AnalyticOnNhd ℝ f₁ (Ioo (-a) a) →
      HarmonicOnNhd (harmonicCKSeries f₀ f₁) (ball 0 a) ∧
        ∀ x ∈ Ioo (-a) a, harmonicCKSeries f₀ f₁ x = f₀ x ∧
          fderiv ℝ (harmonicCKSeries f₀ f₁) x I = f₁ x :=
  not_harmonicCKSeries_printed

end CliffordAnalysis.BDeSLS11
