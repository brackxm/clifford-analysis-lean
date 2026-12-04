/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.AnalyticFunctional.SphericalTransformNormal

/-!
# Normal convergence of the Laurent series of the printed spherical transform

The proof of [BDS82, 13.10, p. 107] rests on the Laurent series `s f(u) = ∑ₖ s Pₖ f(u)` of the
printed transform `s f` of `f` left monogenic in `B(0, R)`, which "converges normally in `ℝ^{m+1} ∖
B̄(0, 1/R)`"; the weighted series of the Lemma then converges normally "a fortiori".
`AnalyticFunctional/SphericalTransformNormal.lean` treats the weighted series. Here the unweighted
series itself converges normally, in the same reading: in coordinates, its terms are bounded on
every `|u| ≥ r`, `r > 1/R`, by a summable sequence, and its partial sums converge to `s f` locally
uniformly on `|u| > 1/R`.

The weights `(m − 1)/(m + 2k − 1)` tend to `0`, so the bound on the weighted terms does not carry
over; the unweighted terms are `((m + 2k − 1)/(m − 1)) (I* Pₖ f)‾`
(`weighted_sphericalTransformDirac_cliffordTaylorTerm_eq`), and the conjugated inversions decay
geometrically on `|u| ≥ r`: `u/|u|²` lies in `B̄(0, 1/r) = q B̄(0, 1/r')` for
`1/R < r' < r`, `q = r'/r < 1`, where the Taylor terms are `qᵏ` times their values on
`B̄(0, 1/r')` (`cliffordCoordinatesL2_cliffordTaylorTerm_smul`), and these are bounded
(`exists_summable_norm_cliffordTaylorTerm_le`). The linear growth of the factor is absorbed by
`qᵏ`.

## Main results

* `exists_geometric_norm_sphericalTransform_cliffordTaylorTerm_le` — on `|u| ≥ r > 1/R`,
  `|(I* (T_k f/k!))‾(u)| ≤ K qᵏ` with `0 ≤ q < 1`, in coordinates.
* `tendstoLocallyUniformlyOn_sphericalTransformDirac_cliffordTaylorTerm` — **the Laurent series of
  `s f` converges normally** [BDS82, 13.10, proof, p. 107]: the terms `s(Pₖ f)(u)` are bounded on
  every `|u| ≥ r`, `r > 1/R`, by a summable sequence, and the partial sums converge to `s f`
  locally uniformly on `|u| > 1/R`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Metric Set

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- **The conjugated inversions of the Taylor terms decay geometrically outside a ball**,
`n ≥ 2`: for `f` monogenic of class `C²` on an open set containing `B(0, R)` and `r > 1/R`, there
are `K ≥ 0` and `0 ≤ q < 1` with `|(I* (T_k f/k!))‾(u)| ≤ K qᵏ` on `|u| ≥ r`, `T_k f` the Taylor
terms at `0`, in coordinates: `u/|u|² = q w` with `|w| ≤ 1/r'`, `1/R < r' < r`, `q = r'/r`, and
the Taylor terms are homogeneous and bounded on `B̄(0, 1/r')`. -/
theorem exists_geometric_norm_sphericalTransform_cliffordTaylorTerm_le (hn : 2 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : CliffordContDiffOn 2 f Ω) (hD : Set.EqOn (smoothDirac f) 0 Ω) {R : ℝ}
    (hR : 0 < R) (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω)
    {r : ℝ} (hr : R⁻¹ < r) :
    ∃ K q : ℝ, 0 ≤ K ∧ 0 ≤ q ∧ q < 1 ∧ ∀ (k : ℕ) (u : EuclideanPoint n), r ≤ euclideanNorm u →
      ‖((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransform (cliffordTaylorTerm f 0 k)) u‖ ≤ K * q ^ k := by
  have hR' : 0 < R⁻¹ := inv_pos.2 hR
  have hr0 : 0 < r := hR'.trans hr
  obtain ⟨r', hr'def⟩ : ∃ r' : ℝ, r' = (R⁻¹ + r) / 2 := ⟨_, rfl⟩
  have hr'R : R⁻¹ < r' := by rw [hr'def]; linarith
  have hr'r : r' < r := by rw [hr'def]; linarith
  have hr'0 : 0 < r' := hR'.trans hr'R
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_summable_norm_cliffordTaylorTerm_le hn hΩ hf hD (y₀ := 0) hB
    (ρ := r'⁻¹) (by rwa [inv_lt_comm₀ hr'0 hR])
  have hC₀0 : ∀ k, 0 ≤ C₀ k := fun k =>
    (norm_nonneg _).trans (hC₀b k 0 (mem_closedBall_self (inv_pos.2 hr'0).le))
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑' k, C₀ k := ⟨_, rfl⟩
  have hB' : ∀ k, C₀ k ≤ B := fun k => hBdef ▸ hC₀.le_tsum k fun j _ => hC₀0 j
  have hB0 : 0 ≤ B := hBdef ▸ tsum_nonneg hC₀0
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = r' / r := ⟨_, rfl⟩
  have hq0 : 0 < q := hqdef ▸ div_pos hr'0 hr0
  have hq1 : q < 1 := hqdef ▸ (div_lt_one hr0).2 hr'r
  obtain ⟨CE, hCE0, hCE⟩ := exists_norm_cliffordCoordinates_cauchyKernel_le n
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ,
      c = ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n‖ * (CE * r ^ (1 - (n : ℝ))) := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := hcdef ▸ mul_nonneg (mul_nonneg (norm_nonneg _)
    (cliffordMulCoord n).opNorm_nonneg) (mul_nonneg hCE0 (Real.rpow_nonneg hr0.le _))
  refine ⟨c * B, q, mul_nonneg hc0 hB0, hq0.le, hq1, fun k u hu => ?_⟩
  obtain ⟨x, hxdef⟩ : ∃ x : EuclideanSpace ℝ (Fin n),
      x = (euclideanSpaceEquiv n).symm (inversionMap u) := ⟨_, rfl⟩
  have hx : ‖x‖ ≤ r⁻¹ := by
    rw [hxdef, norm_euclideanSpaceEquiv_symm, euclideanNorm_inversionMap]
    exact inv_anti₀ hr0 hu
  -- the Taylor term at `x = q w`, `|w| ≤ 1/r'`
  have hw : q⁻¹ • x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) r'⁻¹ := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hq0.le)]
    calc q⁻¹ * ‖x‖ ≤ q⁻¹ * r⁻¹ := mul_le_mul_of_nonneg_left hx (inv_nonneg.2 hq0.le)
      _ = r'⁻¹ := by rw [hqdef]; field_simp
  have hxw : x = q • (q⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hq0.ne', one_smul]
  have hT : ‖((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) x‖ ≤
      q ^ k * B := by
    have hb := hC₀b k _ hw
    rw [sub_zero] at hb
    rw [hxw, cliffordCoordinatesL2_cliffordTaylorTerm_smul, smul_comm, norm_smul,
      Real.norm_of_nonneg (pow_nonneg hq0.le k)]
    exact mul_le_mul_of_nonneg_left (hb.trans (hB' k)) (pow_nonneg hq0.le k)
  have hK : ‖cliffordCoordinates (cauchyKernel n) u‖ ≤ CE * r ^ (1 - (n : ℝ)) := by
    have h1 : (1 : ℝ) - n ≤ 0 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact (hCE u).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr0 hu h1) hCE0)
  have hxe : cliffordCoordinates (((k.factorial : ℝ))⁻¹ • cliffordTaylorTerm f 0 k)
      (inversionMap u) = ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) x := by
    simp [hxdef, cliffordCoordinatesL2, cliffordCoordinates_apply]
  rw [cliffordCoordinates_apply, ← map_smul, ← sphericalTransform_smul,
    ← cliffordCoordinates_apply]
  refine (norm_cliffordCoordinates_sphericalTransform_le _ u).trans ?_
  rw [hxe]
  calc ‖cliffordConjCoord n‖ * ‖cliffordMulCoord n‖ * ‖cliffordCoordinates (cauchyKernel n) u‖ *
        ‖((k.factorial : ℝ))⁻¹ • cliffordCoordinatesL2 (cliffordTaylorTerm f 0 k) x‖
      ≤ c * (q ^ k * B) := by
        rw [hcdef]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hK
          (mul_nonneg (norm_nonneg _) (cliffordMulCoord n).opNorm_nonneg)) hT (norm_nonneg _)
          (hcdef ▸ hc0)
    _ = c * B * q ^ k := by ring

/-- **The Laurent series of the printed transform converges normally outside a ball**
[BDS82, 13.10, proof, p. 107], `n ≥ 3`: for `f` monogenic on an open set containing `B(0, R)`,
with Taylor terms `Pₖ f = T_k f/k!` at `0`, the terms `s(Pₖ f)(u)` of the Laurent series
`s f(u) = ∑ₖ s(Pₖ f)(u)`, `s` the printed transform, are bounded on every `|u| ≥ r`, `r > 1/R`, by a
summable sequence, and the partial sums converge to `s f` locally uniformly on `|u| > 1/R`, in
coordinates (`hasSum_sphericalTransformDirac_cliffordTaylorTerm` for the pointwise sums). The
terms are `((m + 2k − 1)/(m − 1)) (I* Pₖ f)‾`, `m = n − 1`, bounded by `((m + 2k − 1)/(m − 1)) K qᵏ`
(`exists_geometric_norm_sphericalTransform_cliffordTaylorTerm_le`). -/
theorem tendstoLocallyUniformlyOn_sphericalTransformDirac_cliffordTaylorTerm (hn : 3 ≤ n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} {Ω : Set (EuclideanPoint n)}
    (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) {R : ℝ} (hR : 0 < R)
    (hB : ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆ euclideanSpaceEquiv n ⁻¹' Ω) :
    (∀ r, R⁻¹ < r → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n),
      r ≤ euclideanNorm u → ‖((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u‖ ≤ C k) ∧
    TendstoLocallyUniformlyOn (fun N u => ∑ k ∈ Finset.range N, ((k.factorial : ℝ))⁻¹ •
          cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u)
      (cliffordCoordinates (sphericalTransformDirac f)) atTop {u | R⁻¹ < euclideanNorm u} := by
  obtain ⟨hs, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  have hf2 : CliffordContDiffOn 2 f Ω := hs.cliffordContDiffOn 2
  have h0 : (0 : EuclideanPoint n) ∈ Ω := by
    have h := hB (mem_ball_self hR)
    rwa [Set.mem_preimage, map_zero] at h
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (0 : ℝ) < n - 2 := by linarith
  have hne : ∀ u : EuclideanPoint n, R⁻¹ < euclideanNorm u → u ≠ 0 := fun u hu h => by
    rw [h, show euclideanNorm (0 : EuclideanPoint n) = 0 by
      simp [euclideanNorm, euclideanNormSq]] at hu
    linarith [inv_pos.2 hR]
  have hbd : ∀ r, R⁻¹ < r → ∃ C : ℕ → ℝ, Summable C ∧ ∀ (k : ℕ) (u : EuclideanPoint n),
      r ≤ euclideanNorm u → ‖((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u‖ ≤ C k := by
    intro r hr
    obtain ⟨K, q, hK, hq0, hq1, hKb⟩ :=
      exists_geometric_norm_sphericalTransform_cliffordTaylorTerm_le (by omega) hΩ hf2 hD hR hB hr
    have hq' : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
    refine ⟨fun k => K / ((n : ℝ) - 2) * (((n : ℝ) - 2) * q ^ k + 2 * ((k : ℝ) ^ 1 * q ^ k)),
      (((summable_geometric_of_lt_one hq0 hq1).mul_left _).add
        ((summable_pow_mul_geometric_of_norm_lt_one 1 hq').mul_left 2)).mul_left _,
      fun k u hu => ?_⟩
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hw : (0 : ℝ) < (n : ℝ) - 2 + 2 * k := by linarith
    have hterm := weighted_sphericalTransformDirac_cliffordTaylorTerm_eq hn hΩ hf2 hD h0 k
      (hne u (lt_of_lt_of_le hr hu))
    have heq : ((k.factorial : ℝ))⁻¹ •
        cliffordCoordinates (sphericalTransformDirac (cliffordTaylorTerm f 0 k)) u =
        (((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2)) • (((k.factorial : ℝ))⁻¹ •
          cliffordCoordinates (sphericalTransform (cliffordTaylorTerm f 0 k)) u) := by
      rw [← hterm, smul_smul, ← mul_assoc,
        show ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) * (((n : ℝ) - 2) / ((n : ℝ) - 2 + 2 * k)) = 1
          by field_simp, one_mul]
    rw [heq, norm_smul, Real.norm_of_nonneg (div_nonneg hw.le hn2.le)]
    calc ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) * ‖((k.factorial : ℝ))⁻¹ •
          cliffordCoordinates (sphericalTransform (cliffordTaylorTerm f 0 k)) u‖
        ≤ ((n : ℝ) - 2 + 2 * k) / ((n : ℝ) - 2) * (K * q ^ k) :=
          mul_le_mul_of_nonneg_left (hKb k u hu) (div_nonneg hw.le hn2.le)
      _ = K / ((n : ℝ) - 2) * (((n : ℝ) - 2) * q ^ k + 2 * ((k : ℝ) ^ 1 * q ^ k)) := by
          field_simp
  refine ⟨hbd, tendstoLocallyUniformlyOn_sum_of_hasSum
    (fun u hu => hasSum_sphericalTransformDirac_cliffordTaylorTerm hn hΩ hf2 hD hR hB (hne u hu)
      hu) fun x hx => ?_⟩
  have hx' : R⁻¹ < euclideanNorm x := hx
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = (R⁻¹ + euclideanNorm x) / 2 := ⟨_, rfl⟩
  obtain ⟨C, hC, hCb⟩ := hbd r (by rw [hrdef]; linarith)
  have ho : IsOpen {u : EuclideanPoint n | r < euclideanNorm u} :=
    isOpen_lt continuous_const continuous_euclideanNorm
  refine ⟨{u | r < euclideanNorm u}, mem_nhdsWithin_of_mem_nhds
    (ho.mem_nhds (show r < euclideanNorm x by rw [hrdef]; linarith)),
    fun u (hu : r < euclideanNorm u) => show R⁻¹ < euclideanNorm u by
      rw [hrdef] at hu; linarith, C, hC, fun k u (hu : r < euclideanNorm u) =>
      hCb k u hu.le⟩

end CliffordAnalysis
