/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.BallCoreEmbedding

/-!
# The Teodorescu transform and the Cauchy integral of [ABBDeSMS14] on the completed scales

The operators of the polynomial core of the unit ball `B` of `ℝ^{2n}` extended by density to the circulant matrix distributions of
`Hermitian/BallMatrixSobolev.lean`, measured coordinatewise.

* `ballVCoord u ξ` — the coordinate polynomials of a matrix function of the core (entry, real or
  imaginary part, Clifford coordinate), the summands of `ballVSobolevSq` and `ballVTraceSq`
  (`ballVQuad_eq`); `matCoord U ξ` — the `L²(B)` coordinates of a matrix distribution of
  `W₂⁰(B)`, `matAssemble` the inverse;
* `IsVApprox k F u` — the core elements `u m` approximate the coordinates `F` in `W₂ᵏ(B)`
  (coordinatewise `L²(B)` convergence, `S_k`-Cauchy); every element of `W₂ᵏ(B)` has such
  approximations (`exists_isVApprox`); a core operator bounded between the scales maps them to
  approximations whose limit does not depend on the sequence (`IsVApprox.map`,
  `vLimit_map_eq`, from the closability of the core, `tendsto_ballSobolevSq_of_tendsto_zero`);
* `IsBApprox k G w` — the traces of `w m` approximate `G` in `W₂^{k−½}(S)`; every element of the
  trace scale has such approximations (`exists_isBApprox`, from
  `exists_sphereSobolevNormSq_sub_lt`), and the trace of an approximation in `W₂^{k+1}(B)` is one
  (`IsVApprox.isBApprox_ballMatTr`, the `W₂^{k+½}(S)` norm being closed,
  `tendsto_sphereSobolevNormSq_sub`);
* `ballTV` — **the Teodorescu transform on the circulant matrix distributions**: on `W₂⁰(B)` the
  limit of `T u_m` (`ballVSobolevSq_ballT_le`), extended along a complement; **it maps `W₂ᵏ(B)`
  into `W₂^{k+1}(B)`** (`ballTV_mem`) and extends `ballT` (`ballTV_ballEmb`);
* `ballCV` — **the Cauchy integral**: on `W₂^{½}(S)` the limit of `C tr w_m`
  (`ballVSobolevSq_ballC_le`), extended along a complement; **it maps `W₂^{k+½}(S)` into
  `W₂^{k+1}(B)`** (`ballCV_mem`) and extends `ballC` (`ballCV_ballSphEmb`);
* `WConv` — convergence against every test function and every real functional of the values,
  preserved by `𝒟` (`WConvM.ballMatD`): through it the identities of the core pass to the limit;
* **the fields of `DirichletCalculus` proved here**: `ballMatD_ballTV` (`𝒟T = c` on `W₂⁰(B)`,
  [ABBDeSMS14, Theorem 3]), `ballMatD_ballCV` (`𝒟C = 0`), `ballBorelPompeiuV` (Borel–Pompeiu on
  `W₂¹(B)`, Theorem 2), with the Hilbert transform read through the Plemelj formula,
  `ballHV = 2c⁻¹ tr C − I`, `ballTrExtV = c(−½ + ½H)`: `ballMatTr_ballCV` (Plemelj–Sokhotski) and
  `ballHV_ballHV` (`H² = I` on all of the trace space).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set ClassicalAnalysis MvPolynomial

open scoped TensorProduct Distributions

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔸" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + 1 + n + 1)
local notation "𝒫" => MvPolynomial (Fin (n + 1 + n + 1)) ℝ
local notation "Ix" => Finset (Fin (n + 1 + n + 1))
local notation "𝔇" => 𝓓(ballOpens (n + 1 + n + 1), ℝ)
local notation "L2S" => Lp ℝ 2 (sphereMeasure (n + 1 + n + 1))
local notation "L2B" => BallL2 (n + 1 + n + 1)
local notation "Ξ" => Bool × Bool × Finset (Fin (n + 1 + n + 1))

/-! ## Coordinates of matrix functions -/

/-- **The coordinate polynomials of a matrix function of the core**: entry `ξ.1` (first or
second), real or imaginary part `ξ.2.1`, Clifford coordinate `ξ.2.2`. -/
def ballVCoord (u : BallV n) (ξ : Ξ) : 𝒫 := ballPolyCoord (cond ξ.1 u.2 u.1) ξ.2.1 ξ.2.2

private theorem ballVCoord_add (u v : BallV n) (ξ : Ξ) :
    ballVCoord (u + v) ξ = ballVCoord u ξ + ballVCoord v ξ := by
  obtain ⟨i, b, A⟩ := ξ
  cases i <;> exact ballPolyCoord_add _ _ b A

private theorem ballVCoord_sub (u v : BallV n) (ξ : Ξ) :
    ballVCoord (u - v) ξ = ballVCoord u ξ - ballVCoord v ξ := by
  obtain ⟨i, b, A⟩ := ξ
  cases i <;> exact ballPolyCoord_sub _ _ b A

/-- The action of `c ∈ ℂ` on real coordinates. -/
def cmix {M : Type*} [AddCommGroup M] [Module ℝ M] (c : ℂ) (F : Ξ → M) : Ξ → M := fun ξ =>
  cond ξ.2.1 (c.re • F ξ + c.im • F (ξ.1, false, ξ.2.2))
    (c.re • F ξ - c.im • F (ξ.1, true, ξ.2.2))

private theorem ballVCoord_smul (c : ℂ) (u : BallV n) : ballVCoord (c • u) = cmix c (ballVCoord u) := by
  funext ⟨i, b, A⟩
  cases i <;> cases b
  · exact ballPolyCoord_false_smul c u.1 A
  · exact ballPolyCoord_true_smul c u.1 A
  · exact ballPolyCoord_false_smul c u.2 A
  · exact ballPolyCoord_true_smul c u.2 A

theorem cmix_false {M : Type*} [AddCommGroup M] [Module ℝ M] (c : ℂ) (F : Ξ → M) (i : Bool) (A : Ix) :
    cmix c F (i, false, A) = c.re • F (i, false, A) - c.im • F (i, true, A) := rfl

theorem cmix_true {M : Type*} [AddCommGroup M] [Module ℝ M] (c : ℂ) (F : Ξ → M) (i : Bool) (A : Ix) :
    cmix c F (i, true, A) = c.re • F (i, true, A) + c.im • F (i, false, A) := rfl

/-- **The core norms are sums over the coordinate polynomials.** -/
theorem ballVQuad_eq (F : 𝒫 → ℝ) (u : BallV n) : ballVQuad F u = ∑ ξ, F (ballVCoord u ξ) := by
  simp only [ballVQuad, polyQuad_eq_sum, Fintype.sum_prod_type, Fintype.sum_bool, ballVCoord,
    Bool.cond_true, Bool.cond_false]
  ring

/-- The core element with given coordinate polynomials. -/
def ballVOfCoord (q : Ξ → 𝒫) : BallV n :=
  (ballPolyOfCoord fun b A => q (false, b, A), ballPolyOfCoord fun b A => q (true, b, A))

private theorem ballVCoord_ballVOfCoord (q : Ξ → 𝒫) (ξ : Ξ) : ballVCoord (ballVOfCoord q) ξ = q ξ := by
  obtain ⟨i, b, A⟩ := ξ
  cases i <;> simp only [ballVCoord, ballVOfCoord, Bool.cond_false, Bool.cond_true,
    ballPolyCoord_ballPolyOfCoord]

private theorem single_le_ballVQuad {F : 𝒫 → ℝ} (hF : ∀ p, 0 ≤ F p) (u : BallV n) (ξ : Ξ) :
    F (ballVCoord u ξ) ≤ ballVQuad F u := by
  rw [ballVQuad_eq]
  exact Finset.single_le_sum (f := fun ξ => F (ballVCoord u ξ)) (fun _ _ => hF _) (Finset.mem_univ ξ)

/-! ## Matrix distributions by their coordinates -/

/-- The entries of a circulant matrix distribution. -/
abbrev matEntry (U : BallMatDist n) (i : Bool) : BallDist n := cond i U.2 U.1

/-- **The matrix distribution with given `L²(B)` coordinates.** -/
def matAssemble (F : Ξ → L2B) : BallMatDist n :=
  (cAssemble fun b A => ballDist (F (false, b, A)), cAssemble fun b A => ballDist (F (true, b, A)))

private theorem cCoord_comp_matAssemble (F : Ξ → L2B) (ξ : Ξ) :
    cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry (matAssemble F) ξ.1 = ballDist (F ξ) := by
  obtain ⟨i, b, A⟩ := ξ
  cases i <;> simp only [matEntry, matAssemble, Bool.cond_false, Bool.cond_true, cCoord_comp_cAssemble]

open Classical in
/-- **The `L²(B)` coordinates of a matrix distribution** (of `W₂⁰(B)`; `0` where there is none). -/
def matCoord (U : BallMatDist n) (ξ : Ξ) : L2B :=
  if h : ∃ f, cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry U ξ.1 = ballDist f then h.choose else 0

theorem matCoord_eq {U : BallMatDist n} {ξ : Ξ} {f : L2B}
    (h : cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry U ξ.1 = ballDist f) : matCoord U ξ = f := by
  have h' : ∃ f, cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry U ξ.1 = ballDist f := ⟨f, h⟩
  rw [matCoord, dite_eq_left h']
  exact ballDist_injective (h'.choose_spec.symm.trans h)

private theorem exists_matCoord {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) (ξ : Ξ) :
    ∃ f ∈ ballSobolev (N := n + 1 + n + 1) k, cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry U ξ.1 = ballDist f := by
  obtain ⟨i, b, A⟩ := ξ
  cases i
  · exact hU.1 _
  · exact hU.2 _

theorem matCoord_mem {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) (ξ : Ξ) :
    matCoord U ξ ∈ ballSobolev k := by
  obtain ⟨f, hf, e⟩ := exists_matCoord hU ξ
  rw [matCoord_eq e]
  exact hf

theorem cCoord_comp_matEntry {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) (ξ : Ξ) :
    cCoord n ξ.2.1 ξ.2.2 ∘ₗ matEntry U ξ.1 = ballDist (matCoord U ξ) := by
  obtain ⟨f, -, e⟩ := exists_matCoord hU ξ
  rw [matCoord_eq e, e]

theorem matCoord_matAssemble (F : Ξ → L2B) : matCoord (n := n) (matAssemble F) = F :=
  funext fun ξ => matCoord_eq (cCoord_comp_matAssemble F ξ)

theorem matAssemble_matCoord {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) :
    matAssemble (matCoord U) = U := by
  refine Prod.ext (ext_cCoord fun b A => ?_) (ext_cCoord fun b A => ?_)
  · have h1 := cCoord_comp_matAssemble (matCoord U) (false, b, A)
    have h2 := cCoord_comp_matEntry hU (false, b, A)
    exact h1.trans h2.symm
  · have h1 := cCoord_comp_matAssemble (matCoord U) (true, b, A)
    have h2 := cCoord_comp_matEntry hU (true, b, A)
    exact h1.trans h2.symm

private theorem ballMatSobolev_mono' {k l : ℕ} (h : k ≤ l) : ballMatSobolev n l ≤ ballMatSobolev n k :=
  fun _ hU => ⟨ballDistSobolev_mono h hU.1, ballDistSobolev_mono h hU.2⟩

/-- **Coordinates in `W₂ᵏ(B)` give an element of `W₂ᵏ(B)`.** -/
theorem matAssemble_mem {k : ℕ} {F : Ξ → L2B} (h : ∀ ξ, F ξ ∈ ballSobolev k) :
    matAssemble F ∈ ballMatSobolev n k :=
  ⟨cAssemble_mem (f := fun b A => F (false, b, A)) fun _ _ => h _,
    cAssemble_mem (f := fun b A => F (true, b, A)) fun _ _ => h _⟩

private theorem matAssemble_add (F G : Ξ → L2B) :
    matAssemble (n := n) (F + G) = matAssemble F + matAssemble G := by
  refine Prod.ext (ext_cCoord fun b A => ?_) (ext_cCoord fun b A => ?_)
  · rw [Prod.fst_add, LinearMap.comp_add]
    simp only [matAssemble, cCoord_comp_cAssemble, Pi.add_apply, map_add]
  · rw [Prod.snd_add, LinearMap.comp_add]
    simp only [matAssemble, cCoord_comp_cAssemble, Pi.add_apply, map_add]

private theorem matAssemble_cmix (c : ℂ) (F : Ξ → L2B) :
    matAssemble (n := n) (cmix c F) = c • matAssemble F := by
  refine Prod.ext (ext_cCoord fun b A => LinearMap.ext fun φ => ?_)
    (ext_cCoord fun b A => LinearMap.ext fun φ => ?_) <;>
  · simp only [matAssemble, LinearMap.comp_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply]
    cases b
    · rw [cCoord_false_smul]
      simp [cmix, map_sub, map_smul]
    · rw [cCoord_true_smul]
      simp [cmix, map_add, map_smul]

theorem matCoord_add {k : ℕ} {U V : BallMatDist n} (hU : U ∈ ballMatSobolev n k)
    (hV : V ∈ ballMatSobolev n k) : matCoord (U + V) = matCoord U + matCoord V := by
  conv_lhs => rw [← matAssemble_matCoord hU, ← matAssemble_matCoord hV, ← matAssemble_add]
  exact matCoord_matAssemble _

private theorem matCoord_smul {k : ℕ} (c : ℂ) {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) :
    matCoord (c • U) = cmix c (matCoord U) := by
  conv_lhs => rw [← matAssemble_matCoord hU, ← matAssemble_cmix]
  exact matCoord_matAssemble _

/-- The embedded core by its coordinates. -/
private theorem ballEmb_eq_matAssemble (u : BallV n) :
    ballEmb n u = matAssemble fun ξ => ballPolyLp (ballVCoord u ξ) := by
  refine Prod.ext (ext_cCoord fun b A => ?_) (ext_cCoord fun b A => ?_)
  · have h1 := cCoord_comp_matAssemble (fun ξ => ballPolyLp (ballVCoord u ξ)) (false, b, A)
    rw [ballEmb_apply]
    exact (cCoord_comp_ballPolyDist u.1 b A).trans h1.symm
  · have h1 := cCoord_comp_matAssemble (fun ξ => ballPolyLp (ballVCoord u ξ)) (true, b, A)
    rw [ballEmb_apply]
    exact (cCoord_comp_ballPolyDist u.2 b A).trans h1.symm

private theorem matCoord_ballEmb (u : BallV n) : matCoord (ballEmb n u) = fun ξ => ballPolyLp (ballVCoord u ξ) := by
  rw [ballEmb_eq_matAssemble, matCoord_matAssemble]

/-! ## Approximation by the core in `W₂ᵏ(B)` -/

private theorem isBallSobolevCauchy_iff {k : ℕ} {q : ℕ → 𝒫} :
    IsBallSobolevCauchy k q ↔
      Tendsto (fun p : ℕ × ℕ => ballSobolevSq k (q p.1 - q p.2)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨M, hM⟩ := h ε hε
    refine ⟨(M, M), fun p hp => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballSobolevSq_nonneg _ _)]
    exact hM _ hp.1 _ hp.2
  · intro h ε hε
    obtain ⟨⟨a, b⟩, hM⟩ := h ε hε
    refine ⟨max a b, fun m hm m' hm' => ?_⟩
    have := hM (m, m') ⟨le_of_max_le_left hm, le_of_max_le_right hm'⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ballSobolevSq_nonneg _ _)] at this

/-- Real combinations of `S_k`-Cauchy sequences. -/
private theorem isBallSobolevCauchy_lin {k : ℕ} {q q' : ℕ → 𝒫} (r s : ℝ)
    (hq : IsBallSobolevCauchy k q) (hq' : IsBallSobolevCauchy k q') :
    IsBallSobolevCauchy k fun m => r • q m + s • q' m := by
  rw [isBallSobolevCauchy_iff] at hq hq' ⊢
  refine squeeze_zero (g := fun p => 2 * r ^ 2 * ballSobolevSq k (q p.1 - q p.2) +
      2 * s ^ 2 * ballSobolevSq k (q' p.1 - q' p.2)) (fun _ => ballSobolevSq_nonneg _ _) (fun p => ?_)
    (by simpa using (hq.const_mul (2 * r ^ 2)).add (hq'.const_mul (2 * s ^ 2)))
  have e : r • q p.1 + s • q' p.1 - (r • q p.2 + s • q' p.2) =
      r • (q p.1 - q p.2) + s • (q' p.1 - q' p.2) := by
    simp only [smul_sub]; abel
  rw [e]
  have h := ballSobolevSq_add_le k (r • (q p.1 - q p.2)) (s • (q' p.1 - q' p.2))
  rw [ballSobolevSq_smul, ballSobolevSq_smul] at h
  linarith

/-- **`u` approximates the coordinates `F` in `W₂ᵏ(B)`**: coordinatewise `L²(B)` convergence of
the coordinate polynomials, `S_k`-Cauchy. -/
structure IsVApprox (k : ℕ) (F : Ξ → L2B) (u : ℕ → BallV n) : Prop where
  tendsto : ∀ ξ, Tendsto (fun m => ballPolyLp (ballVCoord (u m) ξ)) atTop (𝓝 (F ξ))
  cauchy : ∀ ξ, IsBallSobolevCauchy k fun m => ballVCoord (u m) ξ

theorem IsVApprox.of_le {k l : ℕ} (hkl : k ≤ l) {F : Ξ → L2B} {u : ℕ → BallV n}
    (h : IsVApprox l F u) : IsVApprox k F u :=
  ⟨h.tendsto, fun ξ ε hε => by
    obtain ⟨M, hM⟩ := h.cauchy ξ ε hε
    exact ⟨M, fun a ha b hb => (ballSobolevSq_mono hkl _).trans_lt (hM a ha b hb)⟩⟩

theorem IsVApprox.add {k : ℕ} {F G : Ξ → L2B} {u v : ℕ → BallV n} (h : IsVApprox k F u)
    (h' : IsVApprox k G v) : IsVApprox k (F + G) fun m => u m + v m := by
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · simpa [ballVCoord_add] using (h.tendsto ξ).add (h'.tendsto ξ)
  · simpa [ballVCoord_add] using isBallSobolevCauchy_lin 1 1 (h.cauchy ξ) (h'.cauchy ξ)

theorem IsVApprox.sub {k : ℕ} {F G : Ξ → L2B} {u v : ℕ → BallV n} (h : IsVApprox k F u)
    (h' : IsVApprox k G v) : IsVApprox k (F - G) fun m => u m - v m := by
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩
  · simpa [ballVCoord_sub] using (h.tendsto ξ).sub (h'.tendsto ξ)
  · have := isBallSobolevCauchy_lin 1 (-1) (h.cauchy ξ) (h'.cauchy ξ)
    simp only [one_smul, neg_one_smul, ← sub_eq_add_neg] at this
    simpa only [ballVCoord_sub] using this

private theorem IsVApprox.cmix {k : ℕ} (c : ℂ) {F : Ξ → L2B} {u : ℕ → BallV n} (h : IsVApprox k F u) :
    IsVApprox k (cmix c F) fun m => c • u m := by
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩ <;> obtain ⟨i, b, A⟩ := ξ <;> simp only [ballVCoord_smul] <;>
    cases b <;> simp only [cmix_false, cmix_true]
  · simpa [map_sub, map_smul] using ((h.tendsto (i, false, A)).const_smul c.re).sub
      ((h.tendsto (i, true, A)).const_smul c.im)
  · simpa [map_add, map_smul] using ((h.tendsto (i, true, A)).const_smul c.re).add
      ((h.tendsto (i, false, A)).const_smul c.im)
  · have := isBallSobolevCauchy_lin c.re (-c.im) (h.cauchy (i, false, A)) (h.cauchy (i, true, A))
    simp only [neg_smul, ← sub_eq_add_neg] at this
    exact this
  · exact isBallSobolevCauchy_lin c.re c.im (h.cauchy (i, true, A)) (h.cauchy (i, false, A))

/-- The core norms of the differences of an approximating sequence tend to `0`. -/
private theorem IsVApprox.tendsto_vSq {k : ℕ} {F : Ξ → L2B} {u : ℕ → BallV n} (h : IsVApprox k F u) :
    Tendsto (fun p : ℕ × ℕ => ballVSobolevSq k (u p.1 - u p.2)) atTop (𝓝 0) := by
  simp only [ballVSobolevSq, ballVQuad_eq, ballVCoord_sub]
  simpa using tendsto_finsetSum (Finset.univ : Finset Ξ) fun ξ _ =>
    isBallSobolevCauchy_iff.1 (h.cauchy ξ)

/-- **Closability of the core**: approximations of `0` tend to `0` in the core norm. -/
private theorem IsVApprox.tendsto_zero {k : ℕ} {u : ℕ → BallV n} (h : IsVApprox k 0 u) :
    Tendsto (fun m => ballVSobolevSq k (u m)) atTop (𝓝 0) := by
  simp only [ballVSobolevSq, ballVQuad_eq]
  simpa using tendsto_finsetSum (Finset.univ : Finset Ξ) fun ξ _ =>
    tendsto_ballSobolevSq_of_tendsto_zero k (by simpa using h.tendsto ξ) (h.cauchy ξ)

/-- The `L²(B)` limits of the coordinates of a sequence of the core. -/
def vLimit (w : ℕ → BallV n) (ξ : Ξ) : L2B :=
  limUnder atTop fun m => ballPolyLp (ballVCoord (w m) ξ)

private theorem isVApprox_vLimit {k : ℕ} {w : ℕ → BallV n}
    (hc : ∀ ξ, IsBallSobolevCauchy k fun m => ballVCoord (w m) ξ) : IsVApprox k (vLimit w) w :=
  ⟨fun ξ => (cauchySeq_ballPolyLp (hc ξ)).tendsto_limUnder, hc⟩

private theorem IsVApprox.vLimit_eq {k : ℕ} {F : Ξ → L2B} {w : ℕ → BallV n} (h : IsVApprox k F w) :
    vLimit w = F :=
  funext fun ξ => tendsto_nhds_unique ((isVApprox_vLimit h.cauchy).tendsto ξ) (h.tendsto ξ)

theorem IsVApprox.mem {k : ℕ} {F : Ξ → L2B} {w : ℕ → BallV n} (h : IsVApprox k F w) (ξ : Ξ) :
    F ξ ∈ ballSobolev k :=
  ⟨_, h.tendsto ξ, h.cauchy ξ⟩

private theorem ballVSobolevSq_nonneg' (k : ℕ) (u : BallV n) : 0 ≤ ballVSobolevSq k u := by
  rw [ballVSobolevSq, ballVQuad_eq]
  exact Finset.sum_nonneg fun _ _ => ballSobolevSq_nonneg _ _

/-- Coordinates Cauchy from a bound of the core norm. -/
private theorem cauchy_of_le {k : ℕ} (w : ℕ → BallV n) {Q : ℕ × ℕ → ℝ}
    (hQ : Tendsto Q atTop (𝓝 0)) (K : ℝ) (h : ∀ p : ℕ × ℕ, ballVSobolevSq k (w p.1 - w p.2) ≤ K * Q p)
    (ξ : Ξ) : IsBallSobolevCauchy k fun m => ballVCoord (w m) ξ := by
  rw [isBallSobolevCauchy_iff]
  refine squeeze_zero (g := fun p => K * Q p) (fun _ => ballSobolevSq_nonneg _ _) (fun p => ?_)
    (by simpa using hQ.const_mul K)
  rw [← ballVCoord_sub]
  exact (single_le_ballVQuad (ballSobolevSq_nonneg k) _ ξ).trans (h p)

/-- A core operator bounded from `W₂ᵏ` to `W₂^{k'}` maps approximations to approximations. -/
theorem IsVApprox.map {k k' : ℕ} {L : BallV n →ₗ[ℂ] BallV n} {K : ℝ}
    (hL : ∀ u, ballVSobolevSq k' (L u) ≤ K * ballVSobolevSq k u) {F : Ξ → L2B} {u : ℕ → BallV n}
    (h : IsVApprox k F u) : IsVApprox k' (vLimit fun m => L (u m)) fun m => L (u m) :=
  isVApprox_vLimit (cauchy_of_le _ h.tendsto_vSq K fun p => by rw [← map_sub]; exact hL _)

/-- Coordinates tend to `0` in `L²(B)` when the core norm does. -/
private theorem tendsto_ballPolyLp_of_vSq {k : ℕ} {w : ℕ → BallV n}
    (h : Tendsto (fun m => ballVSobolevSq k (w m)) atTop (𝓝 0)) (ξ : Ξ) :
    Tendsto (fun m => ballPolyLp (ballVCoord (w m) ξ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero (fun _ => norm_nonneg _) (fun m => Real.le_sqrt_of_sq_le ?_) hs
  rw [norm_ballPolyLp_sq]
  exact (ballSq_le_ballSobolevSq k _).trans (single_le_ballVQuad (ballSobolevSq_nonneg k) _ ξ)

/-- **The limit does not depend on the approximating sequence.** -/
theorem vLimit_map_eq {k k' : ℕ} {L : BallV n →ₗ[ℂ] BallV n} {K : ℝ}
    (hL : ∀ u, ballVSobolevSq k' (L u) ≤ K * ballVSobolevSq k u) {F : Ξ → L2B} {u v : ℕ → BallV n}
    (hu : IsVApprox k F u) (hv : IsVApprox k F v) :
    vLimit (fun m => L (u m)) = vLimit fun m => L (v m) := by
  have h0 : IsVApprox k 0 fun m => u m - v m := by simpa using hu.sub hv
  have hz : Tendsto (fun m => ballVSobolevSq k' (L (u m) - L (v m))) atTop (𝓝 0) :=
    squeeze_zero (g := fun m => K * ballVSobolevSq k (u m - v m))
      (fun _ => ballVSobolevSq_nonneg' k' _) (fun m => by rw [← map_sub]; exact hL _)
      (by simpa using h0.tendsto_zero.const_mul K)
  funext ξ
  have hd := tendsto_ballPolyLp_of_vSq hz ξ
  simp only [ballVCoord_sub, map_sub] at hd
  exact sub_eq_zero.1 (tendsto_nhds_unique (((hu.map hL).tendsto ξ).sub ((hv.map hL).tendsto ξ)) hd)

/-- **Every element of `W₂ᵏ(B)` is approximated by the core.** -/
theorem exists_isVApprox {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) :
    ∃ u, IsVApprox k (matCoord U) u := by
  have h : ∀ ξ, ∃ q : ℕ → 𝒫, Tendsto (fun m => ballPolyLp (q m)) atTop (𝓝 (matCoord U ξ)) ∧
      IsBallSobolevCauchy k q := fun ξ => matCoord_mem hU ξ
  choose q hq hc using h
  refine ⟨fun m => ballVOfCoord fun ξ => q ξ m, fun ξ => ?_, fun ξ => ?_⟩ <;>
    simp only [ballVCoord_ballVOfCoord]
  exacts [hq ξ, hc ξ]

/-- A constant sequence approximates the embedded core. -/
private theorem isVApprox_const (k : ℕ) (u : BallV n) : IsVApprox k (matCoord (ballEmb n u)) fun _ => u := by
  rw [matCoord_ballEmb]
  exact ⟨fun ξ => tendsto_const_nhds, fun ξ ε hε => ⟨0, fun _ _ _ _ => by
    simpa [ballSobolevSq_zero] using hε⟩⟩

/-! ## The Teodorescu transform on `W₂⁰(B)` -/

open Classical in
/-- A chosen approximation in `W₂⁰(B)` of an element of `W₂⁰(B)`. -/
def vApproxSeq (U : BallMatDist n) : ℕ → BallV n :=
  if h : ∃ u, IsVApprox 0 (matCoord U) u then h.choose else fun _ => 0

private theorem isVApprox_vApproxSeq {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) :
    IsVApprox 0 (matCoord U) (vApproxSeq U) := by
  have h := exists_isVApprox hU
  rw [vApproxSeq, dite_eq_left h]
  exact h.choose_spec

/-- The Teodorescu transform of an element of `W₂⁰(B)`: the limit of `T u_m`. -/
def ballTFunW (U : BallMatDist n) : BallMatDist n :=
  matAssemble (vLimit fun m => ballT (vApproxSeq U m))

/-- **`T U` is the limit of `T u_m` for every approximation `u` of `U`.** -/
private theorem ballTFunW_eq {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) {u : ℕ → BallV n}
    (hu : IsVApprox k (matCoord U) u) : ballTFunW U = matAssemble (vLimit fun m => ballT (u m)) := by
  rw [ballTFunW, vLimit_map_eq (ballVSobolevSq_ballT_le 0) (isVApprox_vApproxSeq hU) (hu.of_le (Nat.zero_le k))]

/-- The Teodorescu transform on `W₂⁰(B)`. -/
def ballTW : ballMatSobolev n 0 →ₗ[ℂ] BallMatDist n where
  toFun U := ballTFunW U
  map_add' U V := by
    have hu := isVApprox_vApproxSeq U.2
    have hv := isVApprox_vApproxSeq V.2
    have huv := hu.add hv
    rw [← matCoord_add U.2 V.2] at huv
    rw [Submodule.coe_add, ballTFunW_eq (add_mem U.2 V.2) huv, ballTFunW_eq U.2 hu, ballTFunW_eq V.2 hv,
      ← matAssemble_add]
    congr 1
    simp only [map_add]
    exact ((hu.map (ballVSobolevSq_ballT_le 0)).add (hv.map (ballVSobolevSq_ballT_le 0))).vLimit_eq
  map_smul' c U := by
    have hu := isVApprox_vApproxSeq U.2
    have hc := hu.cmix c
    rw [← matCoord_smul c U.2] at hc
    rw [Submodule.coe_smul, RingHom.id_apply, ballTFunW_eq (Submodule.smul_mem _ c U.2) hc, ballTFunW_eq U.2 hu,
      ← matAssemble_cmix]
    congr 1
    simp only [map_smul]
    exact ((hu.map (ballVSobolevSq_ballT_le 0)).cmix c).vLimit_eq

theorem isCompl_ballMatSobolev_zero :
    IsCompl (ballMatSobolev n 0) (Submodule.exists_isCompl (ballMatSobolev n 0)).choose :=
  (Submodule.exists_isCompl _).choose_spec

variable (n) in
/-- **The Teodorescu transform `T_B` on the circulant matrix distributions**: the extension of
`ballT` by density on `W₂⁰(B)`, extended along a complement (only its values on `W₂⁰(B)` enter the
calculus). -/
def ballTV : BallMatDist n →ₗ[ℂ] BallMatDist n :=
  ballTW ∘ₗ (ballMatSobolev n 0).projectionOnto _ isCompl_ballMatSobolev_zero

private theorem ballTV_of_mem {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) :
    ballTV n U = ballTFunW U := by
  rw [ballTV, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left _ hU]
  rfl

/-- **`T U` is the limit of `T u_m`.** -/
private theorem ballTV_eq {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) {u : ℕ → BallV n}
    (hu : IsVApprox k (matCoord U) u) : ballTV n U = matAssemble (vLimit fun m => ballT (u m)) := by
  rw [ballTV_of_mem hU, ballTFunW_eq hU hu]

/-- **[ABBDeSMS14, Remark]: `T_B` maps `W₂ᵏ(B)` into `W₂^{k+1}(B)`**, every `k ≥ 0`. -/
theorem ballTV_mem {k : ℕ} {U : BallMatDist n} (hU : U ∈ ballMatSobolev n k) :
    ballTV n U ∈ ballMatSobolev n (k + 1) := by
  obtain ⟨u, hu⟩ := exists_isVApprox hU
  rw [ballTV_eq (ballMatSobolev_mono' (Nat.zero_le k) hU) hu]
  exact matAssemble_mem (hu.map (ballVSobolevSq_ballT_le k)).mem

/-- **`T_B` extends the Teodorescu transform of the core.** -/
theorem ballTV_ballEmb (u : BallV n) : ballTV n (ballEmb n u) = ballEmb n (ballT u) := by
  have h := isVApprox_const 1 (ballT u)
  rw [matCoord_ballEmb] at h
  rw [ballTV_eq (ballEmb_mem 0 u) (isVApprox_const 0 u), h.vLimit_eq, ← ballEmb_eq_matAssemble]

/-! ## The trace scale -/

private theorem sNSq_smul (k : ℕ) (r : ℝ) (f : L2S) :
    sphereSobolevNormSq k (r • f) = r ^ 2 * sphereSobolevNormSq k f := by
  simp only [sphereSobolevNormSq, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [← tsum_mul_left]
  exact tsum_congr fun j => by ring

private theorem sNSq_add_le {k : ℕ} {f g : L2S} (hf : f ∈ sphereSobolev _ k)
    (hg : g ∈ sphereSobolev _ k) :
    sphereSobolevNormSq k (f + g) ≤ 2 * sphereSobolevNormSq k f + 2 * sphereSobolevNormSq k g := by
  have ha := mem_sphereSobolev.1 hf
  have hb := mem_sphereSobolev.1 hg
  have hab := mem_sphereSobolev.1 (add_mem hf hg)
  rw [sphereSobolevNormSq, sphereSobolevNormSq, sphereSobolevNormSq, ← ha.tsum_mul_left,
    ← hb.tsum_mul_left, ← (ha.mul_left 2).tsum_add (hb.mul_left 2)]
  refine hab.tsum_le_tsum (fun j => ?_) ((ha.mul_left 2).add (hb.mul_left 2))
  rw [map_add]
  have hw := (traceWeight_pos k j).le
  set a := sphericalHarmonicProjection (n + 1 + n + 1) j f
  set b := sphericalHarmonicProjection (n + 1 + n + 1) j g
  have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have := norm_add_le a b
    nlinarith [norm_nonneg (a + b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
  nlinarith [mul_le_mul_of_nonneg_left h hw]

private theorem sNSq_lin_le {k : ℕ} {f g : L2S} (hf : f ∈ sphereSobolev _ k)
    (hg : g ∈ sphereSobolev _ k) (r s : ℝ) :
    sphereSobolevNormSq k (r • f + s • g) ≤
      2 * r ^ 2 * sphereSobolevNormSq k f + 2 * s ^ 2 * sphereSobolevNormSq k g := by
  have h := sNSq_add_le (Submodule.smul_mem _ r hf) (Submodule.smul_mem _ s hg)
  rw [sNSq_smul, sNSq_smul] at h
  linarith

private theorem traceWeight_mono {k l : ℕ} (h : k ≤ l) (j : ℕ) : traceWeight k j ≤ traceWeight l j := by
  unfold traceWeight
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  gcongr

private theorem sphereSobolev_mono {k l : ℕ} (h : k ≤ l) {f : L2S} (hf : f ∈ sphereSobolev _ l) :
    f ∈ sphereSobolev _ k := by
  rw [mem_sphereSobolev] at hf ⊢
  exact hf.of_nonneg_of_le (fun j => mul_nonneg (traceWeight_pos k j).le (sq_nonneg _))
    fun j => mul_le_mul_of_nonneg_right (traceWeight_mono h j) (sq_nonneg _)

private theorem sNSq_mono {k l : ℕ} (h : k ≤ l) {f : L2S} (hf : f ∈ sphereSobolev _ l) :
    sphereSobolevNormSq k f ≤ sphereSobolevNormSq l f :=
  (mem_sphereSobolev.1 (sphereSobolev_mono h hf)).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right (traceWeight_mono h j) (sq_nonneg _)) (mem_sphereSobolev.1 hf)

theorem sphereMatSobolev_mono' {k l : ℕ} (h : k ≤ l) :
    sphereMatSobolev n l ≤ sphereMatSobolev n k := fun _ hG =>
  ⟨fun ℓ => by obtain ⟨g, hg, e⟩ := hG.1 ℓ; exact ⟨g, sphereSobolev_mono h hg, e⟩,
    fun ℓ => by obtain ⟨g, hg, e⟩ := hG.2 ℓ; exact ⟨g, sphereSobolev_mono h hg, e⟩⟩

/-- **The `W₂^{k−½}(S)` norm is closed in `L²(S)`**: an `L²(S)` limit of a sequence Cauchy for it
lies in `W₂^{k−½}(S)`, and the sequence converges to it in norm. -/
theorem tendsto_sphereSobolevNormSq_sub {k : ℕ} {q : ℕ → L2S} {g : L2S}
    (hq : ∀ m, q m ∈ sphereSobolev _ k)
    (hc : Tendsto (fun p : ℕ × ℕ => sphereSobolevNormSq k (q p.1 - q p.2)) atTop (𝓝 0))
    (hl : Tendsto q atTop (𝓝 g)) :
    g ∈ sphereSobolev _ k ∧ Tendsto (fun m => sphereSobolevNormSq k (g - q m)) atTop (𝓝 0) := by
  set a : L2S → ℕ → ℝ := fun v j =>
    traceWeight k j * ‖sphericalHarmonicProjection (n + 1 + n + 1) j v‖ ^ 2 with ha_def
  have ha : ∀ v j, 0 ≤ a v j := fun v j => mul_nonneg (traceWeight_pos k j).le (sq_nonneg _)
  have key : ∀ ε > 0, ∃ M, ∀ m ≥ M, Summable (a (g - q m)) ∧ ∑' j, a (g - q m) j ≤ ε := by
    intro ε hε
    obtain ⟨⟨M1, M2⟩, hM⟩ := Metric.tendsto_atTop.1 hc ε hε
    refine ⟨max M1 M2, fun m hm => ?_⟩
    have hs : ∀ s : Finset ℕ, ∑ j ∈ s, a (g - q m) j ≤ ε := by
      intro s
      have hlim : Tendsto (fun m' => ∑ j ∈ s, a (q m' - q m) j) atTop
          (𝓝 (∑ j ∈ s, a (g - q m) j)) :=
        tendsto_finsetSum _ fun j _ => ((((sphericalHarmonicProjection (n + 1 + n + 1) j).continuous.tendsto
          _).comp (hl.sub_const (q m))).norm.pow 2).const_mul _
      refine le_of_tendsto hlim (eventually_atTop.2 ⟨max M1 M2, fun m' hm' => ?_⟩)
      have hsum : Summable (a (q m' - q m)) := mem_sphereSobolev.1 (sub_mem (hq m') (hq m))
      have hd := hM (m', m) ⟨le_of_max_le_left hm', le_of_max_le_right hm⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sphereSobolevNormSq_nonneg k _)] at hd
      exact (hsum.sum_le_tsum s fun j _ => ha _ j).trans hd.le
    exact ⟨summable_of_sum_le (fun j => ha _ j) hs, Real.tsum_le_of_sum_le (fun j => ha _ j) hs⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨M, hM⟩ := key 1 one_pos
    have h1 : g - q M ∈ sphereSobolev _ k := mem_sphereSobolev.2 (hM M le_rfl).1
    simpa using add_mem h1 (hq M)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := key (ε / 2) (by positivity)
    refine ⟨M, fun m hm => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sphereSobolevNormSq_nonneg k _)]
    exact (hM m hm).2.trans_lt (half_lt_self hε)

/-- The entries of a circulant matrix function on the sphere. -/
abbrev sphEntry (G : SphereMatDist n) (i : Bool) : SphereDist n := cond i G.2 G.1

/-- The matrix function on the sphere with given `L²(S)` coordinates. -/
def sphAssemble (G : Ξ → L2S) : SphereMatDist n :=
  (cAssemble fun b A => innerₗ L2S (G (false, b, A)), cAssemble fun b A => innerₗ L2S (G (true, b, A)))

private theorem cCoord_comp_sphAssemble (G : Ξ → L2S) (ξ : Ξ) :
    cCoord n ξ.2.1 ξ.2.2 ∘ₗ sphEntry (sphAssemble G) ξ.1 = innerₗ L2S (G ξ) := by
  obtain ⟨i, b, A⟩ := ξ
  cases i <;> simp only [sphEntry, sphAssemble, Bool.cond_false, Bool.cond_true, cCoord_comp_cAssemble]

private theorem innerₗ_injective : Function.Injective (innerₗ L2S) := fun f g h =>
  ext_inner_right ℝ fun v => by simpa using LinearMap.congr_fun h v

open Classical in
/-- The `L²(S)` coordinates of a matrix function on the sphere. -/
def sphCoord (G : SphereMatDist n) (ξ : Ξ) : L2S :=
  if h : ∃ g, cCoord n ξ.2.1 ξ.2.2 ∘ₗ sphEntry G ξ.1 = innerₗ L2S g then h.choose else 0

private theorem sphCoord_eq {G : SphereMatDist n} {ξ : Ξ} {g : L2S}
    (h : cCoord n ξ.2.1 ξ.2.2 ∘ₗ sphEntry G ξ.1 = innerₗ L2S g) : sphCoord G ξ = g := by
  have h' : ∃ g, cCoord n ξ.2.1 ξ.2.2 ∘ₗ sphEntry G ξ.1 = innerₗ L2S g := ⟨g, h⟩
  rw [sphCoord, dite_eq_left h']
  exact innerₗ_injective (h'.choose_spec.symm.trans h)

private theorem exists_sphCoord {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n k) (ξ : Ξ) :
    ∃ g ∈ sphereSobolev (n + 1 + n + 1) k, cCoord n ξ.2.1 ξ.2.2 ∘ₗ sphEntry G ξ.1 = innerₗ L2S g := by
  obtain ⟨i, b, A⟩ := ξ
  cases i
  · exact hG.1 _
  · exact hG.2 _

private theorem sphCoord_mem {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n k) (ξ : Ξ) :
    sphCoord G ξ ∈ sphereSobolev _ k := by
  obtain ⟨g, hg, e⟩ := exists_sphCoord hG ξ
  rw [sphCoord_eq e]
  exact hg

theorem sphCoord_sphAssemble (G : Ξ → L2S) : sphCoord (n := n) (sphAssemble G) = G :=
  funext fun ξ => sphCoord_eq (cCoord_comp_sphAssemble G ξ)

private theorem cCoord_comp_sphEntry {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n k) (ξ : Ξ) :
    cCoord n ξ.2.1 ξ.2.2 ∘ₗ sphEntry G ξ.1 = innerₗ L2S (sphCoord G ξ) := by
  obtain ⟨g, -, e⟩ := exists_sphCoord hG ξ
  rw [sphCoord_eq e, e]

theorem sphAssemble_sphCoord {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n k) :
    sphAssemble (sphCoord G) = G := by
  refine Prod.ext (ext_cCoord fun b A => ?_) (ext_cCoord fun b A => ?_)
  · exact (cCoord_comp_sphAssemble (sphCoord G) (false, b, A)).trans
      (cCoord_comp_sphEntry hG (false, b, A)).symm
  · exact (cCoord_comp_sphAssemble (sphCoord G) (true, b, A)).trans
      (cCoord_comp_sphEntry hG (true, b, A)).symm

theorem sphAssemble_add (F G : Ξ → L2S) :
    sphAssemble (n := n) (F + G) = sphAssemble F + sphAssemble G := by
  refine Prod.ext (ext_cCoord fun b A => ?_) (ext_cCoord fun b A => ?_)
  · rw [Prod.fst_add, LinearMap.comp_add]
    simp only [sphAssemble, cCoord_comp_cAssemble, Pi.add_apply, map_add]
  · rw [Prod.snd_add, LinearMap.comp_add]
    simp only [sphAssemble, cCoord_comp_cAssemble, Pi.add_apply, map_add]

theorem sphAssemble_cmix (c : ℂ) (F : Ξ → L2S) :
    sphAssemble (n := n) (cmix c F) = c • sphAssemble F := by
  refine Prod.ext (ext_cCoord fun b A => LinearMap.ext fun φ => ?_)
    (ext_cCoord fun b A => LinearMap.ext fun φ => ?_) <;>
  · simp only [sphAssemble, LinearMap.comp_apply, Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply]
    cases b
    · rw [cCoord_false_smul]
      simp [cmix, map_sub, map_smul]
    · rw [cCoord_true_smul]
      simp [cmix, map_add, map_smul]

theorem sphCoord_add {k : ℕ} {F G : SphereMatDist n} (hF : F ∈ sphereMatSobolev n k)
    (hG : G ∈ sphereMatSobolev n k) : sphCoord (F + G) = sphCoord F + sphCoord G := by
  conv_lhs => rw [← sphAssemble_sphCoord hF, ← sphAssemble_sphCoord hG, ← sphAssemble_add]
  exact sphCoord_sphAssemble _

theorem sphCoord_smul {k : ℕ} (c : ℂ) {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n k) :
    sphCoord (c • G) = cmix c (sphCoord G) := by
  conv_lhs => rw [← sphAssemble_sphCoord hG, ← sphAssemble_cmix]
  exact sphCoord_sphAssemble _

private theorem sphAssemble_mem {k : ℕ} {G : Ξ → L2S} (h : ∀ ξ, G ξ ∈ sphereSobolev _ k) :
    sphAssemble G ∈ sphereMatSobolev n k := by
  refine ⟨fun ℓ => ⟨∑ b, ∑ A, ℓ (cBasisVec n b A) • G (false, b, A), Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (h _), ?_⟩,
    fun ℓ => ⟨∑ b, ∑ A, ℓ (cBasisVec n b A) • G (true, b, A), Submodule.sum_mem _ fun b _ =>
      Submodule.sum_mem _ fun A _ => Submodule.smul_mem _ _ (h _), ?_⟩⟩ <;>
  · simp only [sphAssemble, comp_cAssemble, map_sum, map_smul]

/-- The traces of the core by their coordinates. -/
theorem ballSphEmb_eq_sphAssemble (u : BallV n) :
    ballSphEmb n u = sphAssemble fun ξ => sphereRestrictLp _ (ballVCoord u ξ) := by
  refine Prod.ext (ext_cCoord fun b A => ?_) (ext_cCoord fun b A => ?_)
  · exact (cCoord_comp_ballPolySph u.1 b A).trans
      (cCoord_comp_sphAssemble (fun ξ => sphereRestrictLp _ (ballVCoord u ξ)) (false, b, A)).symm
  · exact (cCoord_comp_ballPolySph u.2 b A).trans
      (cCoord_comp_sphAssemble (fun ξ => sphereRestrictLp _ (ballVCoord u ξ)) (true, b, A)).symm

private theorem restrict_mem (k : ℕ) (p : 𝒫) : sphereRestrictLp (n + 1 + n + 1) p ∈ sphereSobolev _ k :=
  sphereRestrictLp_mem_sphereSobolev (by omega) k p

/-- **The traces of the core lie in every `W₂^{k−½}(S)`.** -/
theorem ballSphEmb_mem (k : ℕ) (u : BallV n) : ballSphEmb n u ∈ sphereMatSobolev n k := by
  rw [ballSphEmb_eq_sphAssemble]
  exact sphAssemble_mem fun ξ => restrict_mem k _

/-! ## Approximation of the traces -/

/-- **The traces of `w m` approximate `G` in `W₂^{k−½}(S)`**, coordinatewise. -/
structure IsBApprox (k : ℕ) (G : Ξ → L2S) (w : ℕ → BallV n) : Prop where
  mem : ∀ ξ, G ξ ∈ sphereSobolev (n + 1 + n + 1) k
  tendsto : ∀ ξ, Tendsto (fun m => sphereSobolevNormSq k (G ξ - sphereRestrictLp _ (ballVCoord (w m) ξ)))
    atTop (𝓝 0)

theorem IsBApprox.of_le {k l : ℕ} (hkl : k ≤ l) {G : Ξ → L2S} {w : ℕ → BallV n}
    (h : IsBApprox l G w) : IsBApprox k G w :=
  ⟨fun ξ => sphereSobolev_mono hkl (h.mem ξ), fun ξ => squeeze_zero (fun _ => sphereSobolevNormSq_nonneg _ _)
    (fun _ => sNSq_mono hkl (sub_mem (h.mem ξ) (restrict_mem _ _))) (h.tendsto ξ)⟩

private theorem tendsto_fst_nat : Tendsto (fun p : ℕ × ℕ => p.1) atTop atTop := by
  rw [← prod_atTop_atTop_eq]; exact tendsto_fst

private theorem tendsto_snd_nat : Tendsto (fun p : ℕ × ℕ => p.2) atTop atTop := by
  rw [← prod_atTop_atTop_eq]; exact tendsto_snd

/-- `‖r(a - a')‖² ≤ 2‖G − r a'‖² + 2‖G − r a‖²` coordinatewise, summed. -/
private theorem traceSq_sub_le {k : ℕ} {G : Ξ → L2S} (hG : ∀ ξ, G ξ ∈ sphereSobolev _ k)
    (w w' : BallV n) :
    ballVTraceSq k (w - w') ≤ ∑ ξ, (2 * sphereSobolevNormSq k (G ξ - sphereRestrictLp _ (ballVCoord w' ξ)) +
      2 * sphereSobolevNormSq k (G ξ - sphereRestrictLp _ (ballVCoord w ξ))) := by
  rw [ballVTraceSq, ballVQuad_eq]
  refine Finset.sum_le_sum fun ξ _ => ?_
  have e : sphereRestrictLp (n + 1 + n + 1) (ballVCoord (w - w') ξ) =
      (1 : ℝ) • (G ξ - sphereRestrictLp _ (ballVCoord w' ξ)) +
        (-1 : ℝ) • (G ξ - sphereRestrictLp _ (ballVCoord w ξ)) := by
    rw [ballVCoord_sub, map_sub]; module
  rw [e]
  have := sNSq_lin_le (sub_mem (hG ξ) (restrict_mem k (ballVCoord w' ξ)))
    (sub_mem (hG ξ) (restrict_mem k (ballVCoord w ξ))) 1 (-1)
  simp only [one_pow, neg_one_sq, mul_one] at this
  exact this

/-- The trace norms of the differences of an approximating sequence tend to `0`. -/
private theorem IsBApprox.tendsto_traceSq {k : ℕ} {G : Ξ → L2S} {w : ℕ → BallV n} (h : IsBApprox k G w) :
    Tendsto (fun p : ℕ × ℕ => ballVTraceSq k (w p.1 - w p.2)) atTop (𝓝 0) := by
  have := tendsto_finsetSum (Finset.univ : Finset Ξ) fun ξ _ =>
    (((h.tendsto ξ).comp tendsto_snd_nat).const_mul 2).add (((h.tendsto ξ).comp tendsto_fst_nat).const_mul 2)
  simp only [mul_zero, add_zero, Finset.sum_const_zero] at this
  refine squeeze_zero (fun _ => ?_) (fun p => traceSq_sub_le h.mem _ _) this
  rw [ballVTraceSq, ballVQuad_eq]
  exact Finset.sum_nonneg fun _ _ => sphereSobolevNormSq_nonneg _ _

theorem IsBApprox.add {k : ℕ} {F G : Ξ → L2S} {u v : ℕ → BallV n} (h : IsBApprox k F u)
    (h' : IsBApprox k G v) : IsBApprox k (F + G) fun m => u m + v m := by
  refine ⟨fun ξ => add_mem (h.mem ξ) (h'.mem ξ), fun ξ => ?_⟩
  refine squeeze_zero (g := fun m => 2 * 1 ^ 2 * sphereSobolevNormSq k
      (F ξ - sphereRestrictLp _ (ballVCoord (u m) ξ)) + 2 * 1 ^ 2 * sphereSobolevNormSq k
        (G ξ - sphereRestrictLp _ (ballVCoord (v m) ξ))) (fun _ => sphereSobolevNormSq_nonneg _ _) (fun m => ?_)
    (by simpa using ((h.tendsto ξ).const_mul 2).add ((h'.tendsto ξ).const_mul 2))
  have e : (F + G) ξ - sphereRestrictLp (n + 1 + n + 1) (ballVCoord (u m + v m) ξ) =
      (1 : ℝ) • (F ξ - sphereRestrictLp _ (ballVCoord (u m) ξ)) +
        (1 : ℝ) • (G ξ - sphereRestrictLp _ (ballVCoord (v m) ξ)) := by
    rw [ballVCoord_add, map_add, Pi.add_apply]; module
  rw [e]
  exact sNSq_lin_le (sub_mem (h.mem ξ) (restrict_mem k _)) (sub_mem (h'.mem ξ) (restrict_mem k _)) 1 1

private theorem IsBApprox.cmix {k : ℕ} (c : ℂ) {G : Ξ → L2S} {w : ℕ → BallV n} (h : IsBApprox k G w) :
    IsBApprox k (cmix c G) fun m => c • w m := by
  refine ⟨fun ξ => ?_, fun ξ => ?_⟩ <;> obtain ⟨i, b, A⟩ := ξ
  · cases b
    · exact sub_mem (Submodule.smul_mem _ _ (h.mem _)) (Submodule.smul_mem _ _ (h.mem _))
    · exact add_mem (Submodule.smul_mem _ _ (h.mem _)) (Submodule.smul_mem _ _ (h.mem _))
  · have h1 := h.tendsto (i, false, A)
    have h2 := h.tendsto (i, true, A)
    have m1 := fun m => sub_mem (h.mem (i, false, A)) (restrict_mem k (ballVCoord (w m) (i, false, A)))
    have m2 := fun m => sub_mem (h.mem (i, true, A)) (restrict_mem k (ballVCoord (w m) (i, true, A)))
    cases b
    · refine squeeze_zero (fun _ => sphereSobolevNormSq_nonneg _ _) (fun m => ?_)
        (by simpa using (h1.const_mul (2 * c.re ^ 2)).add (h2.const_mul (2 * (-c.im) ^ 2)))
      have e : CliffordAnalysis.cmix c G (i, false, A) - sphereRestrictLp (n + 1 + n + 1)
          (ballVCoord (c • w m) (i, false, A)) =
          c.re • (G (i, false, A) - sphereRestrictLp _ (ballVCoord (w m) (i, false, A))) +
            (-c.im) • (G (i, true, A) - sphereRestrictLp _ (ballVCoord (w m) (i, true, A))) := by
        rw [ballVCoord_smul, cmix_false, cmix_false, map_sub, map_smul, map_smul]; module
      rw [e]
      exact sNSq_lin_le (m1 m) (m2 m) _ _
    · refine squeeze_zero (fun _ => sphereSobolevNormSq_nonneg _ _) (fun m => ?_)
        (by simpa using (h2.const_mul (2 * c.re ^ 2)).add (h1.const_mul (2 * c.im ^ 2)))
      have e : CliffordAnalysis.cmix c G (i, true, A) - sphereRestrictLp (n + 1 + n + 1)
          (ballVCoord (c • w m) (i, true, A)) =
          c.re • (G (i, true, A) - sphereRestrictLp _ (ballVCoord (w m) (i, true, A))) +
            c.im • (G (i, false, A) - sphereRestrictLp _ (ballVCoord (w m) (i, false, A))) := by
        rw [ballVCoord_smul, cmix_true, cmix_true, map_add, map_smul, map_smul]; module
      rw [e]
      exact sNSq_lin_le (m2 m) (m1 m) _ _

/-- **Every element of `W₂^{k−½}(S)` is approximated by traces of the core.** -/
theorem exists_isBApprox {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n k) :
    ∃ w, IsBApprox k (sphCoord G) w := by
  have h : ∀ ξ (m : ℕ), ∃ p : 𝒫, sphereSobolevNormSq k (sphCoord G ξ - sphereRestrictLp _ p) <
      1 / ((m : ℝ) + 1) := fun ξ m => by
    obtain ⟨p, -, hp⟩ := exists_sphereSobolevNormSq_sub_lt (sphCoord_mem hG ξ)
      (Nat.one_div_pos_of_nat (n := m))
    exact ⟨p, hp⟩
  choose q hq using h
  refine ⟨fun m => ballVOfCoord fun ξ => q ξ m, sphCoord_mem hG, fun ξ => ?_⟩
  simp only [ballVCoord_ballVOfCoord]
  exact squeeze_zero (fun _ => sphereSobolevNormSq_nonneg _ _) (fun m => (hq ξ m).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- A constant sequence approximates the embedded traces. -/
private theorem isBApprox_const (k : ℕ) (u : BallV n) : IsBApprox k (sphCoord (ballSphEmb n u)) fun _ => u := by
  rw [ballSphEmb_eq_sphAssemble, sphCoord_sphAssemble]
  exact ⟨fun ξ => restrict_mem k _, fun ξ => by simp [sphereSobolevNormSq]⟩

/-! ## The Cauchy integral on `W₂^{½}(S)` -/

/-- The Cauchy integrals of the traces of an approximation of trace data approximate. -/
theorem IsBApprox.map {k : ℕ} {G : Ξ → L2S} {w : ℕ → BallV n} (h : IsBApprox k G w) :
    IsVApprox k (vLimit fun m => ballC (ballTr (w m))) fun m => ballC (ballTr (w m)) :=
  isVApprox_vLimit (cauchy_of_le _ h.tendsto_traceSq (2 * ballCConst n k) fun p => by
    rw [← map_sub, ← map_sub]; exact ballVSobolevSq_ballC_le k _)

/-- **The limit does not depend on the approximating sequence.** -/
theorem vLimit_ballC_eq {k : ℕ} {G : Ξ → L2S} {w w' : ℕ → BallV n} (hw : IsBApprox k G w)
    (hw' : IsBApprox k G w') :
    vLimit (fun m => ballC (ballTr (w m))) = vLimit fun m => ballC (ballTr (w' m)) := by
  have ht : Tendsto (fun m => ballVTraceSq k (w m - w' m)) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset Ξ) fun ξ _ =>
      ((hw'.tendsto ξ).const_mul 2).add ((hw.tendsto ξ).const_mul 2)
    simp only [mul_zero, add_zero, Finset.sum_const_zero] at this
    refine squeeze_zero (fun _ => ?_) (fun m => traceSq_sub_le hw.mem _ _) this
    rw [ballVTraceSq, ballVQuad_eq]
    exact Finset.sum_nonneg fun _ _ => sphereSobolevNormSq_nonneg _ _
  have hz : Tendsto (fun m => ballVSobolevSq k (ballC (ballTr (w m)) - ballC (ballTr (w' m)))) atTop
      (𝓝 0) :=
    squeeze_zero (g := fun m => 2 * ballCConst n k * ballVTraceSq k (w m - w' m))
      (fun _ => ballVSobolevSq_nonneg' k _)
      (fun m => by rw [← map_sub, ← map_sub]; exact ballVSobolevSq_ballC_le k _)
      (by simpa using ht.const_mul (2 * ballCConst n k))
  funext ξ
  have hd := tendsto_ballPolyLp_of_vSq hz ξ
  simp only [ballVCoord_sub, map_sub] at hd
  exact sub_eq_zero.1 (tendsto_nhds_unique ((hw.map.tendsto ξ).sub (hw'.map.tendsto ξ)) hd)

open Classical in
/-- A chosen approximation in `W₂^{½}(S)` of an element of `W₂^{½}(S)`. -/
def bApproxSeq (G : SphereMatDist n) : ℕ → BallV n :=
  if h : ∃ w, IsBApprox 1 (sphCoord G) w then h.choose else fun _ => 0

private theorem isBApprox_bApproxSeq {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n 1) :
    IsBApprox 1 (sphCoord G) (bApproxSeq G) := by
  have h := exists_isBApprox hG
  rw [bApproxSeq, dite_eq_left h]
  exact h.choose_spec

/-- The Cauchy integral of an element of `W₂^{½}(S)`: the limit of `C tr w_m`. -/
def ballCFunW (G : SphereMatDist n) : BallMatDist n :=
  matAssemble (vLimit fun m => ballC (ballTr (bApproxSeq G m)))

private theorem ballCFunW_eq {k : ℕ} (hk : 1 ≤ k) {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n 1)
    {w : ℕ → BallV n} (hw : IsBApprox k (sphCoord G) w) :
    ballCFunW G = matAssemble (vLimit fun m => ballC (ballTr (w m))) := by
  rw [ballCFunW, vLimit_ballC_eq (isBApprox_bApproxSeq hG) (hw.of_le hk)]

/-- The Cauchy integral on `W₂^{½}(S)`. -/
def ballCW : sphereMatSobolev n 1 →ₗ[ℂ] BallMatDist n where
  toFun G := ballCFunW G
  map_add' F G := by
    have hu := isBApprox_bApproxSeq F.2
    have hv := isBApprox_bApproxSeq G.2
    have huv := hu.add hv
    rw [← sphCoord_add F.2 G.2] at huv
    have e1 := ballCFunW_eq le_rfl (add_mem F.2 G.2) huv
    have e2 := ballCFunW_eq le_rfl F.2 hu
    have e3 := ballCFunW_eq le_rfl G.2 hv
    have e4 := (hu.map.add hv.map).vLimit_eq
    simp only [map_add] at e1
    change ballCFunW ((F : SphereMatDist n) + (G : SphereMatDist n)) =
      ballCFunW (F : SphereMatDist n) + ballCFunW (G : SphereMatDist n)
    rw [e1, e2, e3, e4, matAssemble_add]
  map_smul' c G := by
    have hu := isBApprox_bApproxSeq G.2
    have hc := hu.cmix c
    rw [← sphCoord_smul c G.2] at hc
    have e1 := ballCFunW_eq le_rfl (Submodule.smul_mem _ c G.2) hc
    have e2 := ballCFunW_eq le_rfl G.2 hu
    have e3 := (hu.map.cmix c).vLimit_eq
    simp only [map_smul] at e1
    change ballCFunW (c • (G : SphereMatDist n)) = c • ballCFunW (G : SphereMatDist n)
    rw [e1, e2, e3, matAssemble_cmix]

theorem isCompl_sphereMatSobolev_one :
    IsCompl (sphereMatSobolev n 1) (Submodule.exists_isCompl (sphereMatSobolev n 1)).choose :=
  (Submodule.exists_isCompl _).choose_spec

variable (n) in
/-- **The Cauchy integral `C_{∂B}` on the circulant matrix functions on the sphere**: the extension
of `ballC` by density on `W₂^{½}(S)`, extended along a complement (only its values on
`W₂^{½}(S)` enter the calculus). -/
def ballCV : SphereMatDist n →ₗ[ℂ] BallMatDist n :=
  ballCW ∘ₗ (sphereMatSobolev n 1).projectionOnto _ isCompl_sphereMatSobolev_one

private theorem ballCV_of_mem {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n 1) :
    ballCV n G = ballCFunW G := by
  rw [ballCV, LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left _ hG]
  rfl

/-- **`C G` is the limit of `C tr w_m`.** -/
theorem ballCV_eq {k : ℕ} (hk : 1 ≤ k) {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n 1)
    {w : ℕ → BallV n} (hw : IsBApprox k (sphCoord G) w) :
    ballCV n G = matAssemble (vLimit fun m => ballC (ballTr (w m))) := by
  rw [ballCV_of_mem hG, ballCFunW_eq hk hG hw]

/-- `C` only sees the part in `W₂^{½}(S)`. -/
private theorem ballCV_projection (G : SphereMatDist n) :
    ballCV n G = ballCV n ((sphereMatSobolev n 1).projectionOnto _ isCompl_sphereMatSobolev_one G) := by
  rw [ballCV, LinearMap.comp_apply, LinearMap.comp_apply, Submodule.projectionOnto_apply_left]

/-- **[ABBDeSMS14, Remark]: `C_{∂B}` maps `W₂^{k+½}(S)` into `W₂^{k+1}(B)`**, every `k ≥ 0`. -/
theorem ballCV_mem {k : ℕ} {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n (k + 1)) :
    ballCV n G ∈ ballMatSobolev n (k + 1) := by
  obtain ⟨w, hw⟩ := exists_isBApprox hG
  rw [ballCV_eq (Nat.le_add_left 1 k) (sphereMatSobolev_mono' (Nat.le_add_left 1 k) hG) hw]
  exact matAssemble_mem hw.map.mem

/-- **`C_{∂B}` extends the Cauchy integral of the core.** -/
theorem ballCV_ballSphEmb (u : BallV n) : ballCV n (ballSphEmb n u) = ballEmb n (ballC (ballTr u)) := by
  have h := isVApprox_const 1 (ballC (ballTr u))
  rw [matCoord_ballEmb] at h
  rw [ballCV_eq le_rfl (ballSphEmb_mem 1 u) (isBApprox_const 1 u), h.vLimit_eq,
    ← ballEmb_eq_matAssemble]

/-! ## Convergence against test functions -/

/-- **Convergence of distributions against every test function**, in every real coordinate of the
values. -/
def WConv (s : ℕ → BallDist n) (T : BallDist n) : Prop :=
  ∀ (ℓ : 𝔸 →ₗ[ℝ] ℝ) (φ : 𝔇), Tendsto (fun m => ℓ (s m φ)) atTop (𝓝 (ℓ (T φ)))

/-- **The limit is unique.** -/
theorem WConv.unique {s : ℕ → BallDist n} {T T' : BallDist n} (h : WConv s T) (h' : WConv s T') :
    T = T' :=
  ext_cCoord fun b A => LinearMap.ext fun φ =>
    tendsto_nhds_unique (h (cCoord n b A) φ) (h' (cCoord n b A) φ)

/-- An operator preserving the convergence. -/
private def WOk (O : BallDist n →ₗ[ℂ] BallDist n) : Prop :=
  ∀ (s : ℕ → BallDist n) (T : BallDist n), WConv s T → WConv (fun m => O (s m)) (O T)

private theorem wOk_valMap (A : 𝔸 →ₗ[ℂ] 𝔸) : WOk (valMap (n := n) A) := fun _ _ h ℓ φ =>
  h (ℓ ∘ₗ A.restrictScalars ℝ) φ

private theorem wOk_deriv (i : Fin (n + 1 + n + 1)) : WOk (ballDistDeriv n i) := fun _ _ h ℓ φ => by
  simp only [ballDistDeriv_apply, map_neg]
  exact (h ℓ _).neg

private theorem WOk.comp {O O' : BallDist n →ₗ[ℂ] BallDist n} (h : WOk O) (h' : WOk O') :
    WOk (O ∘ₗ O') := fun s T hs => h _ _ (h' s T hs)

private theorem WOk.add {O O' : BallDist n →ₗ[ℂ] BallDist n} (h : WOk O) (h' : WOk O') :
    WOk (O + O') := fun s T hs ℓ φ => by
  simp only [LinearMap.add_apply, map_add]
  exact (h s T hs ℓ φ).add (h' s T hs ℓ φ)

private theorem WOk.smul {O : BallDist n →ₗ[ℂ] BallDist n} (c : ℂ) (h : WOk O) : WOk (c • O) :=
  fun s T hs ℓ φ => by
    simp only [LinearMap.smul_apply]
    exact h s T hs (ℓ ∘ₗ (c • (LinearMap.id : 𝔸 →ₗ[ℂ] 𝔸)).restrictScalars ℝ) φ

private theorem WOk.sub {O O' : BallDist n →ₗ[ℂ] BallDist n} (h : WOk O) (h' : WOk O') :
    WOk (O - O') := fun s T hs ℓ φ => by
  simp only [LinearMap.sub_apply, map_sub]
  exact (h s T hs ℓ φ).sub (h' s T hs ℓ φ)

private theorem WOk.sum {ι : Type*} (t : Finset ι) {O : ι → BallDist n →ₗ[ℂ] BallDist n}
    (h : ∀ i, WOk (O i)) : WOk (∑ i ∈ t, O i) := fun s T hs ℓ φ => by
  simp only [LinearMap.sum_apply, map_sum]
  exact tendsto_finsetSum _ fun i _ => h i s T hs ℓ φ

private theorem wOk_diracX : WOk (ballDistDiracX n) :=
  WOk.sum _ fun i => (wOk_valMap _).comp (wOk_deriv i)

private theorem wOk_diracJ : WOk (ballDistDiracJ n) :=
  (wOk_valMap _).comp (wOk_diracX.comp (wOk_valMap _))

private theorem wOk_dZ : WOk (ballDistDZ n) := by
  unfold ballDistDZ
  exact (wOk_diracX.sub (wOk_diracJ.smul Complex.I)).smul _

private theorem wOk_dZd : WOk (ballDistDZd n) := by
  unfold ballDistDZd
  exact (wOk_diracX.add (wOk_diracJ.smul Complex.I)).smul _

/-- **Convergence of matrix distributions**, entrywise. -/
def WConvM (S : ℕ → BallMatDist n) (U : BallMatDist n) : Prop :=
  WConv (fun m => (S m).1) U.1 ∧ WConv (fun m => (S m).2) U.2

theorem WConvM.unique {S : ℕ → BallMatDist n} {U U' : BallMatDist n} (h : WConvM S U)
    (h' : WConvM S U') : U = U' :=
  Prod.ext (h.1.unique h'.1) (h.2.unique h'.2)

theorem WConvM.add {S S' : ℕ → BallMatDist n} {U U' : BallMatDist n} (h : WConvM S U)
    (h' : WConvM S' U') : WConvM (fun m => S m + S' m) (U + U') :=
  ⟨fun ℓ φ => by simpa using (h.1 ℓ φ).add (h'.1 ℓ φ),
    fun ℓ φ => by simpa using (h.2 ℓ φ).add (h'.2 ℓ φ)⟩

theorem WConvM.smul {S : ℕ → BallMatDist n} {U : BallMatDist n} (c : ℂ) (h : WConvM S U) :
    WConvM (fun m => c • S m) (c • U) :=
  ⟨fun ℓ φ => h.1 (ℓ ∘ₗ (c • (LinearMap.id : 𝔸 →ₗ[ℂ] 𝔸)).restrictScalars ℝ) φ,
    fun ℓ φ => h.2 (ℓ ∘ₗ (c • (LinearMap.id : 𝔸 →ₗ[ℂ] 𝔸)).restrictScalars ℝ) φ⟩

/-- **`𝒟` preserves the convergence.** -/
theorem WConvM.ballMatD {S : ℕ → BallMatDist n} {U : BallMatDist n} (h : WConvM S U) :
    WConvM (fun m => ballMatD n (S m)) (ballMatD n U) := by
  refine ⟨fun ℓ φ => ?_, fun ℓ φ => ?_⟩
  · change Tendsto (fun m => ℓ ((ballDistDZ n (S m).1 + ballDistDZd n (S m).2) φ)) atTop
      (𝓝 (ℓ ((ballDistDZ n U.1 + ballDistDZd n U.2) φ)))
    simp only [LinearMap.add_apply, map_add]
    exact (wOk_dZ _ _ h.1 ℓ φ).add (wOk_dZd _ _ h.2 ℓ φ)
  · change Tendsto (fun m => ℓ ((ballDistDZd n (S m).1 + ballDistDZ n (S m).2) φ)) atTop
      (𝓝 (ℓ ((ballDistDZd n U.1 + ballDistDZ n U.2) φ)))
    simp only [LinearMap.add_apply, map_add]
    exact (wOk_dZd _ _ h.1 ℓ φ).add (wOk_dZ _ _ h.2 ℓ φ)

private theorem cAssemble_wconv {F : ℕ → Bool → Ix → L2B} {F₀ : Bool → Ix → L2B}
    (h : ∀ b A, Tendsto (fun m => F m b A) atTop (𝓝 (F₀ b A))) :
    WConv (fun m => cAssemble fun b A => ballDist (F m b A)) (cAssemble fun b A => ballDist (F₀ b A)) :=
  fun ℓ φ => by
    simp only [cAssemble_apply, map_sum, map_smul, smul_eq_mul, ballDist_apply_inner]
    exact tendsto_finsetSum _ fun b _ => tendsto_finsetSum _ fun A _ =>
      ((h b A).inner tendsto_const_nhds).mul_const _

/-- **Convergence of the coordinates in `L²(B)` gives convergence against test functions.** -/
private theorem wconvM_of_tendsto {w : ℕ → BallV n} {F : Ξ → L2B}
    (h : ∀ ξ, Tendsto (fun m => ballPolyLp (ballVCoord (w m) ξ)) atTop (𝓝 (F ξ))) :
    WConvM (fun m => ballEmb n (w m)) (matAssemble F) := by
  have e : (fun m => ballEmb n (w m)) = fun m => matAssemble fun ξ => ballPolyLp (ballVCoord (w m) ξ) :=
    funext fun m => ballEmb_eq_matAssemble _
  rw [e]
  exact ⟨cAssemble_wconv (F := fun m b A => ballPolyLp (ballVCoord (w m) (false, b, A)))
      (F₀ := fun b A => F (false, b, A)) fun b A => h (false, b, A),
    cAssemble_wconv (F := fun m b A => ballPolyLp (ballVCoord (w m) (true, b, A)))
      (F₀ := fun b A => F (true, b, A)) fun b A => h (true, b, A)⟩

private theorem IsVApprox.wconvM {k : ℕ} {F : Ξ → L2B} {u : ℕ → BallV n} (h : IsVApprox k F u) :
    WConvM (fun m => ballEmb n (u m)) (matAssemble F) :=
  wconvM_of_tendsto h.tendsto

/-! ## `𝒟` and the trace on approximations -/

/-- **`𝒟` maps approximations in `W₂¹(B)` to approximations in `W₂⁰(B)`.** -/
private theorem IsVApprox.map_ballD {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 1) {u : ℕ → BallV n}
    (hu : IsVApprox 1 (matCoord U) u) :
    IsVApprox 0 (matCoord (ballMatD n U)) fun m => ballD (u m) := by
  have h := hu.map (fun v => ballVSobolevSq_ballD_le 0 v)
  have hw := h.wconvM
  have hw' : WConvM (fun m => ballEmb n (ballD (u m))) (ballMatD n U) := by
    simp only [ballEmb_ballD]
    have := hu.wconvM.ballMatD
    rwa [matAssemble_matCoord hU] at this
  rw [← hw.unique hw', matCoord_matAssemble]
  exact h

/-- The trace of an element of `W₂¹(B)` coordinatewise. -/
private theorem sphCoord_ballMatTr {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 1) (ξ : Ξ) :
    sphCoord (ballMatTr n U) ξ = ballTrace (by omega) 0 ⟨matCoord U ξ, matCoord_mem hU ξ⟩ := by
  refine sphCoord_eq ?_
  obtain ⟨i, b, A⟩ := ξ
  rw [ballMatTr_of_mem hU]
  cases i
  · exact comp_ballDistTraceFun ⟨U.1, hU.1⟩ (cCoord n b A) (matCoord_mem hU (false, b, A))
      (cCoord_comp_matEntry hU (false, b, A))
  · exact comp_ballDistTraceFun ⟨U.2, hU.2⟩ (cCoord n b A) (matCoord_mem hU (true, b, A))
      (cCoord_comp_matEntry hU (true, b, A))

/-- **The traces of an approximation in `W₂¹(B)` approximate the trace in `W₂^{½}(S)`.** -/
theorem IsVApprox.isBApprox_ballMatTr {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 1)
    {u : ℕ → BallV n} (hu : IsVApprox 1 (matCoord U) u) :
    IsBApprox 1 (sphCoord (ballMatTr n U)) u := by
  have key : ∀ ξ, sphCoord (ballMatTr n U) ξ ∈ sphereSobolev _ 1 ∧
      Tendsto (fun m => sphereSobolevNormSq 1 (sphCoord (ballMatTr n U) ξ -
        sphereRestrictLp _ (ballVCoord (u m) ξ))) atTop (𝓝 0) := fun ξ => by
    rw [sphCoord_ballMatTr hU ξ]
    refine tendsto_sphereSobolevNormSq_sub (fun m => restrict_mem 1 _) ?_
      (tendsto_ballTrace (by omega) ⟨matCoord U ξ, matCoord_mem hU ξ⟩ (hu.tendsto ξ) (hu.cauchy ξ))
    refine squeeze_zero (g := fun p => trConst (n + 1 + n + 1) 0 *
        ballSobolevSq 1 (ballVCoord (u p.1) ξ - ballVCoord (u p.2) ξ))
      (fun _ => sphereSobolevNormSq_nonneg _ _) (fun p => ?_) ?_
    · rw [← map_sub]
      exact sphereSobolevNormSq_le_ballSobolevSq (by omega) 0 _
    · simpa using (isBallSobolevCauchy_iff.1 (hu.cauchy ξ)).const_mul (trConst (n + 1 + n + 1) 0)
  exact ⟨fun ξ => (key ξ).1, fun ξ => (key ξ).2⟩

/-! ## The fields of the calculus -/

/-- **[ABBDeSMS14, Theorem 3] on `W₂⁰(B)`: `𝒟 T_B U = c U`.** -/
theorem ballMatD_ballTV {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 0) :
    ballMatD n (ballTV n U) = hermConst n • U := by
  have hu := isVApprox_vApproxSeq hU
  have h1 : WConvM (fun m => ballMatD n (ballEmb n (ballT (vApproxSeq U m))))
      (ballMatD n (ballTV n U)) := by
    rw [ballTV_eq hU hu]
    exact (hu.map (ballVSobolevSq_ballT_le 0)).wconvM.ballMatD
  have h2 : WConvM (fun m => ballMatD n (ballEmb n (ballT (vApproxSeq U m)))) (hermConst n • U) := by
    simp only [← ballEmb_ballD, ballD_ballT, map_smul]
    have := hu.wconvM.smul (hermConst n)
    rwa [matAssemble_matCoord hU] at this
  exact h1.unique h2

/-- **`𝒟 C = 0`** on `W₂^{½}(S)`. -/
theorem ballMatD_ballCV {G : SphereMatDist n} (hG : G ∈ sphereMatSobolev n 1) :
    ballMatD n (ballCV n G) = 0 := by
  have hw := isBApprox_bApproxSeq hG
  have h1 : WConvM (fun m => ballMatD n (ballEmb n (ballC (ballTr (bApproxSeq G m)))))
      (ballMatD n (ballCV n G)) := by
    rw [ballCV_eq le_rfl hG hw]
    exact hw.map.wconvM.ballMatD
  have h2 : WConvM (fun m => ballMatD n (ballEmb n (ballC (ballTr (bApproxSeq G m))))) 0 := by
    simp only [← ballEmb_ballD, ballD_ballC, map_zero]
    exact ⟨fun ℓ φ => tendsto_const_nhds, fun ℓ φ => tendsto_const_nhds⟩
  exact h1.unique h2

/-- **[ABBDeSMS14, Theorem 2] on `W₂¹(B)`: the Borel–Pompeiu formula `C(tr U) + T(𝒟U) = cU`.** -/
theorem ballBorelPompeiuV {U : BallMatDist n} (hU : U ∈ ballMatSobolev n 1) :
    ballCV n (ballMatTr n U) + ballTV n (ballMatD n U) = hermConst n • U := by
  obtain ⟨u, hu⟩ := exists_isVApprox hU
  have htr := hu.isBApprox_ballMatTr hU
  have hD := hu.map_ballD hU
  have hC : WConvM (fun m => ballEmb n (ballC (ballTr (u m)))) (ballCV n (ballMatTr n U)) := by
    rw [ballCV_eq le_rfl (ballMatTr_mem (k := 0) hU) htr]
    exact htr.map.wconvM
  have hT : WConvM (fun m => ballEmb n (ballT (ballD (u m)))) (ballTV n (ballMatD n U)) := by
    rw [ballTV_eq (ballMatD_mem hU) hD]
    exact (hD.map (ballVSobolevSq_ballT_le 0)).wconvM
  have h1 := hC.add hT
  have h2 : WConvM (fun m => ballEmb n (ballC (ballTr (u m))) + ballEmb n (ballT (ballD (u m))))
      (hermConst n • U) := by
    simp only [← map_add, ballBorelPompeiu, map_smul]
    have := hu.wconvM.smul (hermConst n)
    rwa [matAssemble_matCoord hU] at this
  exact h1.unique h2

/-- `C tr C = c C` on all of the trace space. -/
private theorem ballCV_ballMatTr_ballCV (G : SphereMatDist n) :
    ballCV n (ballMatTr n (ballCV n G)) = hermConst n • ballCV n G := by
  set P := (sphereMatSobolev n 1).projectionOnto _ isCompl_sphereMatSobolev_one G
  have hP : (P : SphereMatDist n) ∈ sphereMatSobolev n 1 := P.2
  rw [ballCV_projection G]
  have hC : ballCV n P ∈ ballMatSobolev n 1 := ballCV_mem (k := 0) hP
  have h := ballBorelPompeiuV hC
  rwa [ballMatD_ballCV hP, map_zero, add_zero] at h

variable (n) in
/-- **The Hilbert transform through the Plemelj formula**, `H = 2c⁻¹ tr C − I`. -/
def ballHV : SphereMatDist n →ₗ[ℂ] SphereMatDist n :=
  (2 / hermConst n) • (ballMatTr n ∘ₗ ballCV n) - LinearMap.id

variable (n) in
/-- **The exterior trace of the Cauchy integral**, `c(−½ + ½H)`. -/
def ballTrExtV : SphereMatDist n →ₗ[ℂ] SphereMatDist n :=
  hermConst n • ((-(1 / 2 : ℂ)) • LinearMap.id + (1 / 2 : ℂ) • ballHV n)

/-- **[ABBDeSMS14, Theorem 4]: the Plemelj–Sokhotski formula** `tr C = c(½ + ½H)`. -/
theorem ballMatTr_ballCV (G : SphereMatDist n) :
    ballMatTr n (ballCV n G) = hermConst n • ((1 / 2 : ℂ) • G + (1 / 2 : ℂ) • ballHV n G) := by
  have hc := hermConst_ne_zero (n := n)
  simp only [ballHV, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, smul_sub, smul_smul]
  have e : hermConst n * ((1 / 2 : ℂ) * (2 / hermConst n)) = 1 := by field_simp
  rw [show (1 / 2 : ℂ) • G + (((1 / 2 : ℂ) * (2 / hermConst n)) • ballMatTr n (ballCV n G) -
    (1 / 2 : ℂ) • G) = ((1 / 2 : ℂ) * (2 / hermConst n)) • ballMatTr n (ballCV n G) by abel,
    smul_smul, e, one_smul]

/-- The exterior trace. -/
theorem ballTrExtV_apply (G : SphereMatDist n) :
    ballTrExtV n G = hermConst n • (-(1 / 2 : ℂ) • G + (1 / 2 : ℂ) • ballHV n G) := by
  simp only [ballTrExtV, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply]

/-- **`H² = I`** on all of the trace space. -/
theorem ballHV_ballHV (G : SphereMatDist n) : ballHV n (ballHV n G) = G := by
  have hc := hermConst_ne_zero (n := n)
  have h : ballMatTr n (ballCV n (ballMatTr n (ballCV n G))) =
      hermConst n • ballMatTr n (ballCV n G) := by
    rw [ballCV_ballMatTr_ballCV, map_smul]
  simp only [ballHV, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_sub, map_smul, h, smul_smul]
  rw [show 2 / hermConst n * hermConst n = 2 by field_simp]
  module

end CliffordAnalysis
