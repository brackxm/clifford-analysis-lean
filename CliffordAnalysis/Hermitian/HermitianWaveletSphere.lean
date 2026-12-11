/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Hermitian.CliffordHermiteOrthogonality
public import CliffordAnalysis.Hermitian.ComplexStructureSpin

/-!
# The sphere integrals of the Hermitean Clifford–Hermite wavelets

[BDeSDeSS08b, §6]: the ingredients of the admissibility of the Hermitean Clifford–Hermite
wavelets.

* `spinElt_commute_unitarySpin` — **Lemma 6.1**: `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` commutes with every `s ∈ Ũ(n)`;
  `h(s)` maps `𝔣ₖ`, `𝔣ₖ†` to `∑ⱼ aₖⱼ 𝔣ⱼ`, `∑ⱼ bₖⱼ 𝔣ⱼ†`, and the anticommutation relations force
  `A Bᵀ = 1`, hence `Bᵀ A = 1` (`spinElt_conj_unitarySpin`);
* `integral_sphere_hvecDagger`, `integral_sphere_hvec` — `∫_{S^{2n−1}} Ξ† dS = ∫ Ξ dS = 0`, by
  oddness (`integral_sphere_eq_zero_of_odd`);
* `integral_sphere_conj_zAt_mul_zAt` — `∫_{S^{2n−1}} \bar ξⱼ ξₖ dS = δⱼₖ a_{2n}/n`;
* `integral_sphere_hvecDagger_mul_hvec` — `∫_{S^{2n−1}} Ξ†Ξ dS = (β/n) a_{2n}`;
* `integral_rpow_mul_exp_neg_mul_generalizedLaguerre_add_one` —
  `∫₀^∞ x^α e^{−x} L_p^{α+1}(x) dx = Γ(α + 1)`, from `L_p^{α+1} = ∑_{i ≤ p} L_i^α`;
* `integral_kTildeReal_eq` — the radial identity of §6.2:
  `∫₀^∞ e^{−r²/2} r^{2n+1} K̃_{2p} dr = (−1)ᵖ (n/2) ∫₀^∞ e^{−r²/2} r^{2n−1} H̃_{2p} dr`, and on `ℝ^{2n}`
  (`integral_kTilde_hTilde_eq_zero`):
  `∫_{ℝ^{2n}} e^{−r²/2} (r² K̃_{2p} + (−1)^{p+1} (n/2) H̃_{2p}) dV = 0`, by polar coordinates.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory TensorProduct ClassicalAnalysis Polynomial

namespace CliffordAnalysis

variable {n : ℕ}

local notation "𝔈" => complexEucGens (n + n)
local notation "𝒜" => ℂ ⊗[ℝ] EuclideanCliffordAlgebra (n + n)
local notation "𝔼" => EuclideanSpace ℝ (Fin (n + n))

/-! ## Lemma 6.1 -/

/-- **`h(s)[β] = β`** for `s ∈ Ũ(n)`: `s β s̄ = β`. -/
private theorem spinElt_conj_unitarySpin {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    oneTmul s * (𝔈).spinElt * oneTmul (star s) = (𝔈).spinElt := by
  classical
  have e1 : oneTmul (star s) * oneTmul s = (1 : 𝒜) := oneTmul_star_mul_oneTmul hs.1
  have hconj : ∀ x y : 𝒜, oneTmul s * (x * y) * oneTmul (star s) =
      (oneTmul s * x * oneTmul (star s)) * (oneTmul s * y * oneTmul (star s)) := fun x y => by
    calc oneTmul s * (x * y) * oneTmul (star s) =
        oneTmul s * x * (oneTmul (star s) * oneTmul s) * y * oneTmul (star s) := by
          rw [e1, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have hk : ∀ k, ∃ a : Fin n → ℂ, oneTmul s * (𝔈).witt k * oneTmul (star s) = ∑ j, a j • (𝔈).witt j :=
    fun k => by
      obtain ⟨a, ha⟩ := exists_conj_hvec_eq hs (Pi.single k 1)
      exact ⟨a, by rw [← ha]; congr 2; simp [CliffordGens.hvec, Pi.single_apply]⟩
  have hk' : ∀ k, ∃ b : Fin n → ℂ,
      oneTmul s * (𝔈).wittDagger k * oneTmul (star s) = ∑ j, b j • (𝔈).wittDagger j := fun k => by
    obtain ⟨b, hb⟩ := exists_conj_hvecDagger_eq hs (Pi.single k 1)
    exact ⟨b, by rw [← hb]; congr 2; simp [CliffordGens.hvecDagger, Pi.single_apply]⟩
  choose a ha using hk
  choose b hb using hk'
  -- the anticommutation relations: `A Bᵀ = 1`
  have hAB : Matrix.of a * (Matrix.of b).transpose = 1 := by
    ext k l
    have h : oneTmul s * ((𝔈).witt k * (𝔈).wittDagger l) * oneTmul (star s) +
        oneTmul s * ((𝔈).wittDagger l * (𝔈).witt k) * oneTmul (star s) =
          if k = l then 1 else 0 := by
      rw [← add_mul, ← mul_add, (𝔈).witt_mul_wittDagger_add]
      split_ifs
      · rw [mul_one, oneTmul_mul_oneTmul_star hs.1]
      · rw [mul_zero, zero_mul]
    rw [hconj, hconj, ha, hb] at h
    have e : (∑ j, a k j • (𝔈).witt j) * (∑ j, b l j • (𝔈).wittDagger j) +
        (∑ j, b l j • (𝔈).wittDagger j) * (∑ j, a k j • (𝔈).witt j) =
          ∑ x, ∑ y, (a k x * b l y) • ((𝔈).witt x * (𝔈).wittDagger y +
            (𝔈).wittDagger y * (𝔈).witt x) := by
      simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, smul_add,
        Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_comm
      · simp only [mul_comm (b l _)]
    rw [e] at h
    simp only [CliffordGens.witt_mul_wittDagger_add, smul_ite, smul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true] at h
    rw [← Finset.sum_smul] at h
    have h' : (algebraMap ℂ 𝒜) (∑ j, a k j * b l j) = algebraMap ℂ 𝒜 (if k = l then 1 else 0) := by
      rw [Algebra.algebraMap_eq_smul_one, h]
      split_ifs <;> simp; rfl
    have : Nontrivial 𝒜 := nontrivial_of_ne _ _ (hermIdem_ne_zero (n := n))
    have := (algebraMap ℂ 𝒜).injective h'
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have hBA := mul_eq_one_comm.1 hAB
  have hBA' : ∀ j l, ∑ k, b k j * a k l = if j = l then 1 else 0 := fun j l => by
    have := congrFun (congrFun hBA j) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  rw [CliffordGens.spinElt, Finset.mul_sum, Finset.sum_mul]
  simp only [hconj, ha, hb, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, hBA', ite_smul, one_smul, zero_smul, 
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **[BDeSDeSS08b, Lemma 6.1]**: for `s ∈ Ũ(n)`, `s β = β s`, `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`. -/
theorem spinElt_commute_unitarySpin {s : EuclideanCliffordAlgebra (n + n)} (hs : s ∈ unitarySpin n) :
    oneTmul s * (𝔈).spinElt = (𝔈).spinElt * oneTmul s := by
  have e1 : oneTmul (star s) * oneTmul s = (1 : 𝒜) := oneTmul_star_mul_oneTmul hs.1
  calc oneTmul s * (𝔈).spinElt = oneTmul s * (𝔈).spinElt * (oneTmul (star s) * oneTmul s) := by
        rw [e1, mul_one]
    _ = (𝔈).spinElt * oneTmul s := by rw [← mul_assoc, spinElt_conj_unitarySpin hs]

/-! ## The sphere integrals of §6 -/

/-- An odd integrand has zero integral over `S^{m−1}`: `σ` is invariant under `ω ↦ −ω`. -/
private theorem integral_sphere_eq_zero_of_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (F : EuclideanSpace ℝ (Fin m) → E) (hF : ∀ x, F (-x) = -F x) :
    ∫ ω : unitSphere m, F ω ∂sphereMeasure m = 0 := by
  have h := integral_comp_linearIsometrySphereHomeomorph (n := m) (LinearIsometryEquiv.neg ℝ)
    (fun ω : unitSphere m => F ω)
  simp only [coe_linearIsometrySphereHomeomorph, LinearIsometryEquiv.coe_neg, hF,
    integral_neg] at h
  have h2 : (2 : ℝ) • ∫ ω : unitSphere m, F ω ∂sphereMeasure m = 0 := by
    rw [two_smul]; nth_rewrite 1 [← h]; exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- `zⱼ(−ξ) = −zⱼ(ξ)`. -/
private theorem zAt_neg (ξ : 𝔼) : zAt (-ξ) = -zAt ξ := by
  funext j; simp [zAt]; ring

/-- `coordOf` commutes with negation. -/
private theorem coordOf_neg {m : ℕ} (x : ℂ ⊗[ℝ] EuclideanCliffordAlgebra m) : coordOf (-x) = -coordOf x :=
  (coordOfLinear (m := m)).map_neg x

/-- **`∫_{S^{2n−1}} Ξ† dS = 0`** [BDeSDeSS08b, §6]. -/
theorem integral_sphere_hvecDagger :
    ∫ ω : unitSphere (n + n), coordOf ((𝔈).hvecDagger (zAt (ω : 𝔼))) ∂sphereMeasure (n + n) = 0 :=
  integral_sphere_eq_zero_of_odd (fun ξ : 𝔼 => coordOf ((𝔈).hvecDagger (zAt ξ))) fun ξ => by
    rw [zAt_neg, ← coordOf_neg]
    simp [CliffordGens.hvecDagger, Finset.sum_neg_distrib]

/-- **`∫_{S^{2n−1}} Ξ dS = 0`** [BDeSDeSS08b, §6]. -/
theorem integral_sphere_hvec :
    ∫ ω : unitSphere (n + n), coordOf ((𝔈).hvec (zAt (ω : 𝔼))) ∂sphereMeasure (n + n) = 0 :=
  integral_sphere_eq_zero_of_odd (fun ξ : 𝔼 => coordOf ((𝔈).hvec (zAt ξ))) fun ξ => by
    rw [zAt_neg, ← coordOf_neg]
    simp [CliffordGens.hvec, Finset.sum_neg_distrib]

/-- `ω ↦ zⱼ(ω)` is continuous on the sphere. -/
private theorem continuous_sphere_zAt (j : Fin n) :
    Continuous fun ω : unitSphere (n + n) => zAt (ω : 𝔼) j := by
  have hc : ∀ a, Continuous fun ω : unitSphere (n + n) => (ω : 𝔼) a := fun a =>
    (EuclideanSpace.proj a).continuous.comp continuous_subtype_val
  simp only [zAt]
  fun_prop

/-- **`∫_{S^{2n−1}} \bar ξⱼ ξₖ dS = δⱼₖ a_{2n}/n`**, `ξⱼ = x_j + i x_{n+j}`. -/
private theorem integral_sphere_conj_zAt_mul_zAt (hn : 0 < n) (j k : Fin n) :
    ∫ ω : unitSphere (n + n), starRingEnd ℂ (zAt (ω : 𝔼) j) * zAt (ω : 𝔼) k ∂sphereMeasure (n + n) =
      if j = k then ((sphereArea (n + n) / n : ℝ) : ℂ) else 0 := by
  have hn' : 0 < n + n := by omega
  have hc : ∀ a, Continuous fun ω : unitSphere (n + n) => (ω : 𝔼) a := fun a =>
    (EuclideanSpace.proj a).continuous.comp continuous_subtype_val
  have hi : ∀ a b, Integrable (fun ω : unitSphere (n + n) => (ω : 𝔼) a * (ω : 𝔼) b)
      (sphereMeasure (n + n)) := fun a b =>
    integrable_sphereMeasure_of_continuous ((hc a).mul (hc b))
  have hpt : ∀ ω : unitSphere (n + n), starRingEnd ℂ (zAt (ω : 𝔼) j) * zAt (ω : 𝔼) k =
      (((ω : 𝔼) (Fin.castAdd n j) * (ω : 𝔼) (Fin.castAdd n k) +
          (ω : 𝔼) (Fin.natAdd n j) * (ω : 𝔼) (Fin.natAdd n k) : ℝ) : ℂ) +
        Complex.I * (((ω : 𝔼) (Fin.castAdd n j) * (ω : 𝔼) (Fin.natAdd n k) -
          (ω : 𝔼) (Fin.natAdd n j) * (ω : 𝔼) (Fin.castAdd n k) : ℝ) : ℂ) := fun ω => by
    apply Complex.ext <;> simp [zAt]; ring
  simp_rw [hpt]
  rw [integral_add ((hi _ _).add (hi _ _)).ofReal (((hi _ _).sub (hi _ _)).ofReal.const_mul _),
    integral_const_mul, integral_complex_ofReal, integral_complex_ofReal,
    integral_add (hi _ _) (hi _ _), integral_sub (hi _ _) (hi _ _),
    integral_sphere_coord_mul_coord hn', integral_sphere_coord_mul_coord hn',
    integral_sphere_coord_mul_coord hn', integral_sphere_coord_mul_coord hn']
  simp only [CliffordGens.castAdd_ne_natAdd, CliffordGens.natAdd_ne_castAdd, ite_false, sub_self,
    Fin.castAdd_inj, Fin.natAdd_inj]
  split_ifs
  · push_cast
    field_simp
    ring
  · simp

/-- **`∫_{S^{2n−1}} Ξ†Ξ dS = (β/n) a_{2n}`** [BDeSDeSS08b, §6], `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`. -/
theorem integral_sphere_hvecDagger_mul_hvec (hn : 0 < n) :
    ∫ ω : unitSphere (n + n), coordOf ((𝔈).hvecDagger (zAt (ω : 𝔼)) * (𝔈).hvec (zAt (ω : 𝔼)))
        ∂sphereMeasure (n + n) =
      ((sphereArea (n + n) / n : ℝ) : ℂ) • coordOf (𝔈).spinElt := by
  have hexp : ∀ ξ : 𝔼, coordOf ((𝔈).hvecDagger (zAt ξ) * (𝔈).hvec (zAt ξ)) =
      ∑ j, ∑ k, (starRingEnd ℂ (zAt ξ j) * zAt ξ k) •
        coordOf ((𝔈).wittDagger j * (𝔈).witt k) := fun ξ => by
    simp only [CliffordGens.hvecDagger, CliffordGens.hvec, Finset.sum_mul, Finset.mul_sum,
      smul_mul_smul_comm]
    rw [Finset.sum_comm]
    exact (map_sum (coordOfLinear (m := n + n)) _ _).trans
      (Finset.sum_congr rfl fun j _ => (map_sum (coordOfLinear (m := n + n)) _ _).trans
        (Finset.sum_congr rfl fun k _ => map_smul (coordOfLinear (m := n + n)) _ _))
  have hz := continuous_sphere_zAt (n := n)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous (by fun_prop)]
  have hint : ∀ j k, Integrable (fun ω : unitSphere (n + n) =>
      (starRingEnd ℂ (zAt (ω : 𝔼) j) * zAt (ω : 𝔼) k) • coordOf ((𝔈).wittDagger j * (𝔈).witt k))
        (sphereMeasure (n + n)) := fun j k => integrable_sphereMeasure_of_continuous (by fun_prop)
  simp_rw [integral_finsetSum _ fun k _ => hint _ k]
  simp_rw [integral_smul_const, integral_sphere_conj_zAt_mul_zAt hn, ite_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.smul_sum]
  congr 1
  rw [CliffordGens.spinElt]
  exact (map_sum (coordOfLinear (m := n + n)) _ _).symm

/-! ## The radial identity of §6.2 -/

/-- **`∫₀^∞ x^α e^{−x} L_p^{α+1}(x) dx = Γ(α + 1)`**, `α > −1`: `L_p^{α+1} = ∑_{i ≤ p} L_i^α` and
only `L_0^α = 1` has a nonzero integral against the Laguerre weight. -/
private theorem integral_rpow_mul_exp_neg_mul_generalizedLaguerre_add_one {α : ℝ} (hα : -1 < α) (p : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ α * Real.exp (-t) * (generalizedLaguerre (α + 1) p).eval t =
      Real.Gamma (α + 1) := by
  induction p with
  | zero =>
    have h := integral_pow_mul_generalizedLaguerre hα 0 0 le_rfl
    simpa using h
  | succ p ih =>
    have hL := integral_pow_mul_generalizedLaguerre hα (p + 1) 0 (Nat.zero_le _)
    simp only [pow_zero, one_mul, eq_false (Nat.succ_ne_zero p).symm, ite_false] at hL
    rw [sub_eq_iff_eq_add.1 (generalizedLaguerre_succ_sub α p)]
    simp only [eval_add, mul_add]
    rw [integral_add (integrableOn_rpow_mul_exp_neg_mul_eval hα _)
      (integrableOn_rpow_mul_exp_neg_mul_eval hα _), hL, ih, zero_add]

/-- **The radial identity of [BDeSDeSS08b, §6.2]**: for `n > 0`,
`∫₀^∞ e^{−r²/2} r^{2n+1} K̃_{2p}(½r²) dr = (−1)ᵖ (n/2) ∫₀^∞ e^{−r²/2} r^{2n−1} H̃_{2p}(½r²) dr`;
both sides are `(−1)ᵖ 2^{n+p−2} p! n!`. -/
theorem integral_kTildeReal_eq (hn : 0 < n) (p : ℕ) :
    ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * n + 1) * (kTildeReal n p).eval (r ^ 2 / 2) =
      (-1) ^ p * (n / 2) * ∫ r in Set.Ioi (0 : ℝ),
        Real.exp (-r ^ 2 / 2) * r ^ (2 * n - 1) * (hTildeReal n p).eval (r ^ 2 / 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, integral_exp_mul_pow_mul_eval_half_sq,
    integral_exp_mul_pow_mul_eval_half_sq]
  have hK : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ (m + 1) * (kTildeReal (m + 1) p).eval u =
      (-1 : ℝ) ^ p * 2 ^ p * p.factorial / 4 * Real.Gamma (((m + 1 : ℕ) : ℝ) + 1) := by
    rw [← integral_rpow_mul_exp_neg_mul_generalizedLaguerre_add_one
      (by have := (Nat.cast_nonneg (m + 1) : (0 : ℝ) ≤ _); linarith) p,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [kTildeReal, eval_mul, eval_C]
    rw [Real.rpow_natCast]
    ring
  have hH : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * u ^ m * (hTildeReal (m + 1) p).eval u =
      (2 : ℝ) ^ p * p.factorial * Real.Gamma ((m : ℝ) + 1) := by
    rw [← integral_rpow_mul_exp_neg_mul_generalizedLaguerre_add_one
      (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ _); linarith) p, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [hTildeReal, eval_mul, eval_C]
    rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring, Real.rpow_natCast]
    ring
  rw [hK, hH, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial, Nat.factorial_succ]
  push_cast
  ring

/-- `e^{−r²/2} Q(r)` is integrable on `ℝ`. -/
private theorem integrable_exp_neg_sq_half_mul_eval (Q : ℝ[X]) :
    Integrable fun r : ℝ => Real.exp (-r ^ 2 / 2) * Q.eval r := by
  simp_rw [Q.eval_eq_sum_range, Finset.mul_sum]
  refine integrable_finsetSum _ fun i _ => ?_
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := i)
    (by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith)
  refine (h.const_mul (Q.coeff i)).congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Real.rpow_natCast]
  rw [show -(1 / 2 : ℝ) * r ^ 2 = -r ^ 2 / 2 by ring]
  ring

private theorem integrableOn_exp_mul_pow_mul_eval_half_sq (k : ℕ) (P : ℝ[X]) :
    IntegrableOn (fun r : ℝ => Real.exp (-r ^ 2 / 2) * r ^ k * P.eval (r ^ 2 / 2)) (Set.Ioi 0) := by
  refine ((integrable_exp_neg_sq_half_mul_eval (X ^ k * P.comp (C (1 / 2 : ℝ) * X ^ 2))).congr
    (Filter.Eventually.of_forall fun r => ?_)).integrableOn
  simp only [eval_mul, eval_pow, eval_X, eval_comp, eval_C]
  ring_nf

/-- **The radial identity of [BDeSDeSS08b, §6.2] on `ℝ^{2n}`**:
`∫_{ℝ^{2n}} e^{−r²/2} (r² K̃_{2p}(r) + (−1)^{p+1} (n/2) H̃_{2p}(r)) dV(X) = 0`. -/
theorem integral_kTilde_hTilde_eq_zero (hn : 0 < n) (p : ℕ) :
    ∫ x : EuclideanPoint (n + n), Real.exp (-euclideanNorm x ^ 2 / 2) *
      (euclideanNorm x ^ 2 * (kTildeReal n p).eval (euclideanNorm x ^ 2 / 2) +
        (-1) ^ (p + 1) * (n / 2) * (hTildeReal n p).eval (euclideanNorm x ^ 2 / 2)) = 0 := by
  have h := integral_radial (n := n + n) (by omega) fun r => Real.exp (-r ^ 2 / 2) *
    (r ^ 2 * (kTildeReal n p).eval (r ^ 2 / 2) +
      (-1) ^ (p + 1) * (n / 2) * (hTildeReal n p).eval (r ^ 2 / 2))
  rw [h]
  have hI : ∫ r in Set.Ioi (0 : ℝ), r ^ (n + n - 1) • (Real.exp (-r ^ 2 / 2) *
      (r ^ 2 * (kTildeReal n p).eval (r ^ 2 / 2) +
        (-1) ^ (p + 1) * (n / 2) * (hTildeReal n p).eval (r ^ 2 / 2))) =
      (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ (2 * n + 1) * (kTildeReal n p).eval (r ^ 2 / 2)) +
        (-1) ^ (p + 1) * (n / 2) * ∫ r in Set.Ioi (0 : ℝ),
          Real.exp (-r ^ 2 / 2) * r ^ (2 * n - 1) * (hTildeReal n p).eval (r ^ 2 / 2) := by
    rw [← integral_const_mul, ← integral_add (integrableOn_exp_mul_pow_mul_eval_half_sq _ _)
      ((integrableOn_exp_mul_pow_mul_eval_half_sq _ _).const_mul _)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [smul_eq_mul, show m + 1 + (m + 1) - 1 = 2 * m + 1 by omega,
      show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, show 2 * (m + 1) - 1 = 2 * m + 1 by omega,
      pow_add]
    ring
  rw [hI, integral_kTildeReal_eq hn, pow_succ]
  ring_nf

end CliffordAnalysis
