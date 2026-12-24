/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.FockFamilies
public import ClassicalAnalysis.SeveralComplex.ParametricDolbeault

/-!
# Hermitean conjugate pairs and harmonic potentials exist on polydiscs

The fourth step of the `∂̄`-problem, its last part: the existence parts of [BDeSLS13,
Theorems 3, 9 and 9'] on polydiscs. On `ℂ^{n+1}`, `z̃ = (z₀, …, z_{n−1})`, `L = Fin.last n`, a
smooth spinor-valued `g` with values in `⋀(w₀, …, w_{n−1})` (`𝔣_L g = 0`) is the family of its
coefficients in the `z̃`-directions (`famOf`), on which `∂̃_z`, `∂̃_z†`, `∂_{z_L}`, `∂_{z̄_L}` are
`tDel`, `tDbarC` and the derivatives in `z_L` (`famOf_hDiracTilde`, …).

* `exists_potential_first_kind_fam` — for `g⁰` with `∂̃_z g⁰ = 0`, harmonic, its scalar part
  antiholomorphic in `z_L`, an `H` with `∂̃_z H = 0`, `∂_{z̄_L} H = −g⁰`, `∂̃_z∂̃_z† H = ∂_{z_L} g⁰` on
  a smaller polydisc: `F = −T(g⁰)` with the Cauchy transform `T` in `z_L` (`exists_cauchyOp_last`),
  `R = ∂_{z_L} g⁰ − ∂̃_z∂̃_z† F` closed for `∂̃_z` and holomorphic in `z_L`, `R = ∂̃_z α` with `α`
  holomorphic in `z_L` (`exists_tDel_eq`), `¼Δ̃ν = α` with `ν` holomorphic in `z_L`
  (`exists_poisson_param`), `H = F + ∂̃_z ν`; `exists_potential_second_kind_fam` the dual;
* **`exists_conjugatePair_polydisc`, `exists_potential_first_kind_polydisc`,
  `exists_potential_second_kind_polydisc`** — [BDeSLS13, Theorems 3, 9, 9'] for `g⁰` (resp. `g¹`)
  smooth on a polydisc `D`, `𝕊^{(r)}`-valued, `r ≥ 1` (resp. `r < n`), on every concentric smaller
  polydisc `D'`;
* `hDirac_zLastFock_add_ne_zero`, `hDiracDagger_add_zbarTopFock_ne_zero` and
  `not_forall_exists_conjugatePair_polydisc` with its two companions — without the degree condition
  they fail: `g⁰ = z_L` has no conjugate `g¹` (`∂̃_z g¹` has no scalar part, while
  `∂_{z_L} g⁰ = 1`), and `g¹ = z̄_L w₀ ∧ ⋯ ∧ w_{n−1}` no conjugate `g⁰`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set TopologicalSpace ClassicalAnalysis.SeveralComplex
open scoped ContDiff

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Poisson's equation in `z̃` for families -/

private theorem exists_tLap_eq (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i)
    (f : SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ))) :
    ∃ u : SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)),
      EqOn (tLap ⊤ u : _ → ℂ) f (openPolydisc c R') ∧
      (EqOn (smoothDzc ⊤ (Fin.last n) f : _ → ℂ) 0 (openPolydisc c R) →
        EqOn (smoothDzc ⊤ (Fin.last n) u : _ → ℂ) 0 (openPolydisc c R')) ∧
      (EqOn (smoothDz ⊤ (Fin.last n) f : _ → ℂ) 0 (openPolydisc c R) →
        EqOn (smoothDz ⊤ (Fin.last n) u : _ → ℂ) 0 (openPolydisc c R')) := by
  obtain ⟨u, hu, hΔ, h1, h2⟩ := exists_poisson_param hn hR' hRR f.contDiff_top.contDiffOn
  have he : ∀ k, (smoothDzc ⊤ k (SmoothOn.ofContDiff u hu) : _ → ℂ) = fun w => partialDbar u k w :=
    fun k => funext fun w => smoothDzc_top_apply k _ w
  refine ⟨SmoothOn.ofContDiff u hu, fun z hz => ?_, fun hf z hz => ?_, fun hf z hz => ?_⟩
  · simp only [tLap, LinearMap.sum_apply, SmoothOn.sum_apply, mul_apply_eq_comp,
      smoothDz_top_apply, he]
    exact hΔ z hz
  · rw [smoothDzc_top_apply]
    exact h1 (fun w hw => by rw [← smoothDzc_top_apply]; exact hf hw) z hz
  · rw [smoothDz_top_apply]
    exact h2 (fun w hw => by rw [← smoothDz_top_apply]; exact hf hw) z hz

private theorem exists_famL_tLap_eq (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i)
    (α : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ))) :
    ∃ ν : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)),
      FamEqOn (openPolydisc c R') (famL (tLap ⊤) ν) α ∧
      (FamEqOn (V := ⊤) (openPolydisc c R) (famL (smoothDzc ⊤ (Fin.last n)) α) 0 →
        FamEqOn (V := ⊤) (openPolydisc c R') (famL (smoothDzc ⊤ (Fin.last n)) ν) 0) ∧
      (FamEqOn (V := ⊤) (openPolydisc c R) (famL (smoothDz ⊤ (Fin.last n)) α) 0 →
        FamEqOn (V := ⊤) (openPolydisc c R') (famL (smoothDz ⊤ (Fin.last n)) ν) 0) := by
  choose ν h0 h1 h2 using fun K => exists_tLap_eq hn hR' hRR (α K)
  exact ⟨ν, fun K => h0 K, fun h K => h1 K (h K), fun h K => h2 K (h K)⟩

/-! ## The constructions on families -/

section Fam

local notation "𝒮" => SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ))

private theorem isOpen_pd (c : Fin (n + 1) → ℂ) (R : Fin (n + 1) → ℝ) :
    IsOpen (openPolydisc c R) := isOpen_openPolydisc c R

private theorem sub_top (W : Set (Fin (n + 1) → ℂ)) : W ⊆ ((⊤ : Opens (Fin (n + 1) → ℂ)) :
    Set (Fin (n + 1) → ℂ)) := by simp

/-- A linear map applied to every coefficient. -/
private def famMap (T : 𝒮 →ₗ[ℂ] 𝒮) (f : Finset (Fin n) → 𝒮) : Finset (Fin n) → 𝒮 :=
  fun K => T (f K)

private theorem famMap_tDel {T : 𝒮 →ₗ[ℂ] 𝒮} {W : Set (Fin (n + 1) → ℂ)}
    (hT : ∀ (k : Fin n) (f : 𝒮), EqOn (smoothDz ⊤ k.castSucc (T f) : _ → ℂ)
      (T (smoothDz ⊤ k.castSucc f)) W) (f : Finset (Fin n) → 𝒮) :
    FamEqOn W (tDel ⊤ (famMap T f)) (famMap T (tDel ⊤ f)) := fun K z hz => by
  have e : tDel ⊤ f K = ∑ k ∈ K, koszulSign k K • smoothDz ⊤ k.castSucc (f (K.erase k)) :=
    SmoothOn.ext fun w => by rw [tDel_apply]; simp
  rw [tDel_apply, famMap, e, map_sum, SmoothOn.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, SmoothOn.smul_apply, famMap, hT k _ hz]

private theorem famMap_tDbarC {T : 𝒮 →ₗ[ℂ] 𝒮} {W : Set (Fin (n + 1) → ℂ)}
    (hT : ∀ (k : Fin n) (f : 𝒮), EqOn (smoothDzc ⊤ k.castSucc (T f) : _ → ℂ)
      (T (smoothDzc ⊤ k.castSucc f)) W) (f : Finset (Fin n) → 𝒮) :
    FamEqOn W (tDbarC ⊤ (famMap T f)) (famMap T (tDbarC ⊤ f)) := fun K z hz => by
  have e : tDbarC ⊤ f K = ∑ k ∈ Kᶜ, koszulSign k (insert k K) •
      smoothDzc ⊤ k.castSucc (f (insert k K)) :=
    SmoothOn.ext fun w => by rw [tDbarC_apply]; simp
  rw [tDbarC_apply, famMap, e, map_sum, SmoothOn.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, SmoothOn.smul_apply, famMap, hT k _ hz]

private theorem tDel_empty {U : Opens (Fin (n + 1) → ℂ)} (f : Finset (Fin n) → SmoothOn U) :
    tDel U f ∅ = 0 :=
  SmoothOn.ext fun z => by simp [tDel_apply]

private theorem tDbarC_univ {U : Opens (Fin (n + 1) → ℂ)} (f : Finset (Fin n) → SmoothOn U) :
    tDbarC U f Finset.univ = 0 :=
  SmoothOn.ext fun z => by simp [tDbarC_apply]

private theorem tDel_tDbarC_tDel (U : Opens (Fin (n + 1) → ℂ)) (f : Finset (Fin n) → SmoothOn U) :
    tDel U (tDbarC U (tDel U f)) = tDel U (famL (tLap U) f) := by
  rw [← tDel_mul_tDbarC_add, LinearMap.add_apply, map_add, mul_apply_eq_comp,
    ← mul_apply_eq_comp (tDel U) (tDel U), tDel_mul_tDel, LinearMap.zero_apply, zero_add,
    mul_apply_eq_comp]

private theorem tDbarC_tDel_tDbarC (U : Opens (Fin (n + 1) → ℂ))
    (f : Finset (Fin n) → SmoothOn U) :
    tDbarC U (tDel U (tDbarC U f)) = tDbarC U (famL (tLap U) f) := by
  rw [← tDel_mul_tDbarC_add, LinearMap.add_apply, map_add, mul_apply_eq_comp, mul_apply_eq_comp,
    ← mul_apply_eq_comp (tDbarC U) (tDbarC U), tDbarC_mul_tDbarC, LinearMap.zero_apply, add_zero]

private theorem comm_apply {M : Type*} [AddCommGroup M] [Module ℂ M] {a b : Module.End ℂ M}
    (h : a * b = b * a) (x : M) : a (b x) = b (a x) := by
  rw [← mul_apply_eq_comp, h, mul_apply_eq_comp]

/-- **The harmonic potential of the first kind, on families**: for `g` smooth on `ℂ^{n+1}` with
`∂̃_z g = 0`, `∂̃_z∂̃_z† g + ∂_{z_L}∂_{z̄_L} g = 0` (harmonicity) and `∂_{z_L} g_∅ = 0` on `D`, an `H`
with `∂̃_z H = 0`, `∂_{z̄_L} H = −g` and `∂̃_z∂̃_z† H = ∂_{z_L} g` on `D'`. -/
theorem exists_potential_first_kind_fam (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i)
    {g : Finset (Fin n) → 𝒮}
    (hg0 : EqOn (smoothDz ⊤ (Fin.last n) (g ∅) : _ → ℂ) 0 (openPolydisc c R))
    (h31 : FamEqOn (V := ⊤) (openPolydisc c R) (tDel ⊤ g) 0)
    (hharm : FamEqOn (V := ⊤) (openPolydisc c R)
      (tDel ⊤ (tDbarC ⊤ g) + famL (smoothDz ⊤ (Fin.last n)) (famL (smoothDzc ⊤ (Fin.last n)) g))
      0) :
    ∃ H : Finset (Fin n) → 𝒮, FamEqOn (V := ⊤) (openPolydisc c R') (tDel ⊤ H) 0 ∧
      FamEqOn (openPolydisc c R') (famL (smoothDzc ⊤ (Fin.last n)) H) (-g) ∧
      FamEqOn (openPolydisc c R') (tDel ⊤ (tDbarC ⊤ H)) (famL (smoothDz ⊤ (Fin.last n)) g) := by
  set L := Fin.last n
  set δ : Fin (n + 1) → ℝ := fun i => (R i - R' i) / 3
  have hδ : ∀ i, 0 < δ i := fun i => by simp only [δ]; linarith [hRR i]
  set R₁ : Fin (n + 1) → ℝ := fun i => R' i + 2 * δ i
  set R₂ : Fin (n + 1) → ℝ := fun i => R' i + δ i
  have h01 : ∀ i, R₁ i < R i := fun i => by simp only [R₁, δ]; linarith [hRR i]
  have h12 : ∀ i, R₂ i < R₁ i := fun i => by simp only [R₁, R₂]; linarith [hδ i]
  have h2' : ∀ i, R' i < R₂ i := fun i => by simp only [R₂]; linarith [hδ i]
  have hR₁ : ∀ i, 0 < R₁ i := fun i => (hR' i).trans ((h2' i).trans (h12 i))
  have hR₂ : ∀ i, 0 < R₂ i := fun i => (hR' i).trans (h2' i)
  set D := openPolydisc c R
  set D₁ := openPolydisc c R₁
  set D₂ := openPolydisc c R₂
  set D' := openPolydisc c R'
  have s01 : D₁ ⊆ D := openPolydisc_mono fun i => (h01 i).le
  have s12 : D₂ ⊆ D₁ := openPolydisc_mono fun i => (h12 i).le
  have s2' : D' ⊆ D₂ := openPolydisc_mono fun i => (h2' i).le
  -- the Cauchy transform in `z_L`
  obtain ⟨T, hT1, hT2, hT3, -⟩ := exists_cauchyOp_last (c := c) hR₁ h01
  set F : Finset (Fin n) → 𝒮 := -famMap T g
  have hFc : FamEqOn D₁ (famL (smoothDzc ⊤ L) F) (-g) := fun K z hz => by
    simp only [F, famMap, famL_apply, Pi.neg_apply, map_neg, SmoothOn.neg_apply]
    rw [hT1 (g K) hz]
  have hFt : FamEqOn (V := ⊤) D₁ (tDel ⊤ F) 0 := by
    have h := (famMap_tDel hT3 g).neg
    rw [← map_neg] at h
    refine h.trans fun K z hz => ?_
    simp only [famMap, Pi.neg_apply, SmoothOn.neg_apply, Pi.zero_apply, SmoothOn.zero_apply]
    rw [hT2 _ (h31 K) hz]
    simp
  -- the right-hand side `R`
  set Rr : Finset (Fin n) → 𝒮 :=
    famL (smoothDz ⊤ L) g - tDel ⊤ (tDbarC ⊤ F)
  have hR0 : EqOn (Rr ∅ : _ → ℂ) 0 D₁ := fun z hz => by
    simp only [Rr, Pi.sub_apply, famL_apply, tDel_empty, sub_zero]
    exact hg0 (s01 hz)
  have hRt : FamEqOn (V := ⊤) D₁ (tDel ⊤ Rr) 0 := by
    have e : tDel ⊤ Rr = famL (smoothDz ⊤ L) (tDel ⊤ g) := by
      simp only [Rr, map_sub, ← mul_apply_eq_comp (tDel ⊤) (tDel ⊤), tDel_mul_tDel,
        LinearMap.zero_apply, sub_zero]
      exact (comm_apply (famL_smoothDz_mul_tDel ⊤ L) g).symm
    rw [e]
    refine ((h31.mono s01).famL_smoothDz (isOpen_pd c R₁) (sub_top _) (sub_top _) L).trans
      fun K z _ => ?_
    simp
  have hRc : FamEqOn (V := ⊤) D₁ (famL (smoothDzc ⊤ L) Rr) 0 := by
    have e : famL (smoothDzc ⊤ L) Rr = famL (smoothDz ⊤ L) (famL (smoothDzc ⊤ L) g) -
        tDel ⊤ (tDbarC ⊤ (famL (smoothDzc ⊤ L) F)) := by
      simp only [Rr, map_sub]
      rw [comm_apply (famL_smoothDzc_mul_tDel ⊤ L), comm_apply (famL_smoothDzc_mul_tDbarC ⊤ L),
        ← mul_apply_eq_comp (famL _) (famL _), ← mul_apply_eq_comp (famL _) (famL _),
        ← famL_mul, ← famL_mul, (commute_smoothDz_smoothDzc ⊤ L L).eq]
    rw [e]
    have h1 : FamEqOn D₁ (tDel ⊤ (tDbarC ⊤ (famL (smoothDzc ⊤ L) F))) (tDel ⊤ (tDbarC ⊤ (-g))) :=
      (hFc.tDbarC (isOpen_pd c R₁) (sub_top _) (sub_top _)).tDel (isOpen_pd c R₁) (sub_top _)
        (sub_top _)
    intro K z hz
    have h2 := hharm K (s01 hz)
    simp only [Pi.add_apply, SmoothOn.add_apply, Pi.zero_apply, SmoothOn.zero_apply] at h2
    simp only [Pi.sub_apply, SmoothOn.sub_apply, h1 K hz, map_neg, Pi.neg_apply,
      SmoothOn.neg_apply, Pi.zero_apply, SmoothOn.zero_apply]
    linear_combination h2
  -- `R = ∂̃_z α`, `¼Δ̃ν = α`
  obtain ⟨α, hα, hαc⟩ := exists_tDel_eq (c := c) hR₂ h12 hR0 hRt hRc
  obtain ⟨ν, hν, hνc, -⟩ := exists_famL_tLap_eq hn hR' h2' α
  have hνc' := hνc hαc
  refine ⟨F + tDel ⊤ ν, ?_, ?_, ?_⟩
  · rw [map_add, ← mul_apply_eq_comp (tDel ⊤) (tDel ⊤), tDel_mul_tDel, LinearMap.zero_apply,
      add_zero]
    exact (hFt.mono (s2'.trans s12))
  · rw [map_add, comm_apply (famL_smoothDzc_mul_tDel ⊤ L)]
    have h := hνc'.tDel (isOpen_pd c R') (sub_top _) (sub_top _)
    have h' : FamEqOn D' (tDel ⊤ (famL (smoothDzc ⊤ L) ν)) (0 : Finset (Fin n) → 𝒮) :=
      h.trans fun K z _ => by simp
    simpa using (hFc.mono (s2'.trans s12)).add h'
  · rw [map_add, map_add, tDel_tDbarC_tDel]
    have h1 : FamEqOn D' (tDel ⊤ (famL (tLap ⊤) ν)) Rr :=
      (hν.tDel (isOpen_pd c R') (sub_top _) (sub_top _)).trans (hα.mono s2')
    intro K z hz
    simp only [Pi.add_apply, SmoothOn.add_apply, h1 K hz, Rr, Pi.sub_apply, SmoothOn.sub_apply]
    ring

/-- **The harmonic potential of the second kind, on families**: for `g` smooth on `ℂ^{n+1}` with
`∂̃_z† g = 0`, `∂̃_z†∂̃_z g + ∂_{z_L}∂_{z̄_L} g = 0` and `∂_{z̄_L} g_{top} = 0` on `D`, an `H` with
`∂̃_z† H = 0`, `∂_{z_L} H = g` and `∂̃_z†∂̃_z H = −∂_{z̄_L} g` on `D'`. -/
theorem exists_potential_second_kind_fam (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i)
    {g : Finset (Fin n) → 𝒮}
    (hg0 : EqOn (smoothDzc ⊤ (Fin.last n) (g Finset.univ) : _ → ℂ) 0 (openPolydisc c R))
    (h34 : FamEqOn (V := ⊤) (openPolydisc c R) (tDbarC ⊤ g) 0)
    (hharm : FamEqOn (V := ⊤) (openPolydisc c R)
      (tDbarC ⊤ (tDel ⊤ g) + famL (smoothDz ⊤ (Fin.last n)) (famL (smoothDzc ⊤ (Fin.last n)) g))
      0) :
    ∃ H : Finset (Fin n) → 𝒮, FamEqOn (V := ⊤) (openPolydisc c R') (tDbarC ⊤ H) 0 ∧
      FamEqOn (openPolydisc c R') (famL (smoothDz ⊤ (Fin.last n)) H) g ∧
      FamEqOn (openPolydisc c R') (tDbarC ⊤ (tDel ⊤ H)) (-famL (smoothDzc ⊤ (Fin.last n)) g) := by
  set L := Fin.last n
  set δ : Fin (n + 1) → ℝ := fun i => (R i - R' i) / 3
  have hδ : ∀ i, 0 < δ i := fun i => by simp only [δ]; linarith [hRR i]
  set R₁ : Fin (n + 1) → ℝ := fun i => R' i + 2 * δ i
  set R₂ : Fin (n + 1) → ℝ := fun i => R' i + δ i
  have h01 : ∀ i, R₁ i < R i := fun i => by simp only [R₁, δ]; linarith [hRR i]
  have h12 : ∀ i, R₂ i < R₁ i := fun i => by simp only [R₁, R₂]; linarith [hδ i]
  have h2' : ∀ i, R' i < R₂ i := fun i => by simp only [R₂]; linarith [hδ i]
  have hR₁ : ∀ i, 0 < R₁ i := fun i => (hR' i).trans ((h2' i).trans (h12 i))
  have hR₂ : ∀ i, 0 < R₂ i := fun i => (hR' i).trans (h2' i)
  set D := openPolydisc c R
  set D₁ := openPolydisc c R₁
  set D₂ := openPolydisc c R₂
  set D' := openPolydisc c R'
  have s01 : D₁ ⊆ D := openPolydisc_mono fun i => (h01 i).le
  have s12 : D₂ ⊆ D₁ := openPolydisc_mono fun i => (h12 i).le
  have s2' : D' ⊆ D₂ := openPolydisc_mono fun i => (h2' i).le
  obtain ⟨T, hT1, hT2, -, hT4⟩ := exists_cauchyOp_last' (c := c) hR₁ h01
  set F : Finset (Fin n) → 𝒮 := famMap T g
  have hFz : FamEqOn D₁ (famL (smoothDz ⊤ L) F) g := fun K z hz => by
    simp only [F, famMap, famL_apply]
    rw [hT1 (g K) hz]
  have hFd : FamEqOn (V := ⊤) D₁ (tDbarC ⊤ F) 0 :=
    (famMap_tDbarC hT4 g).trans fun K z hz => by
      simp only [famMap, Pi.zero_apply, SmoothOn.zero_apply]
      rw [hT2 _ (h34 K) hz]
      rfl
  set Rr : Finset (Fin n) → 𝒮 :=
    -famL (smoothDzc ⊤ L) g - tDbarC ⊤ (tDel ⊤ F)
  have hR0 : EqOn (Rr Finset.univ : _ → ℂ) 0 D₁ := fun z hz => by
    simp only [Rr, Pi.sub_apply, Pi.neg_apply, famL_apply, tDbarC_univ, sub_zero,
      SmoothOn.neg_apply]
    rw [hg0 (s01 hz)]
    simp
  have hRd : FamEqOn (V := ⊤) D₁ (tDbarC ⊤ Rr) 0 := by
    have e : tDbarC ⊤ Rr = -famL (smoothDzc ⊤ L) (tDbarC ⊤ g) := by
      simp only [Rr, map_sub, map_neg, ← mul_apply_eq_comp (tDbarC ⊤) (tDbarC ⊤),
        tDbarC_mul_tDbarC, LinearMap.zero_apply, sub_zero]
      rw [comm_apply (famL_smoothDzc_mul_tDbarC ⊤ L) g]
    rw [e]
    refine (((h34.mono s01).famL_smoothDzc (isOpen_pd c R₁) (sub_top _) (sub_top _) L).neg).trans
      fun K z _ => ?_
    simp
  have hRz : FamEqOn (V := ⊤) D₁ (famL (smoothDz ⊤ L) Rr) 0 := by
    have e : famL (smoothDz ⊤ L) Rr = -famL (smoothDz ⊤ L) (famL (smoothDzc ⊤ L) g) -
        tDbarC ⊤ (tDel ⊤ (famL (smoothDz ⊤ L) F)) := by
      simp only [Rr, map_sub, map_neg]
      rw [comm_apply (famL_smoothDz_mul_tDbarC ⊤ L), comm_apply (famL_smoothDz_mul_tDel ⊤ L)]
    rw [e]
    have h1 : FamEqOn D₁ (tDbarC ⊤ (tDel ⊤ (famL (smoothDz ⊤ L) F))) (tDbarC ⊤ (tDel ⊤ g)) :=
      (hFz.tDel (isOpen_pd c R₁) (sub_top _) (sub_top _)).tDbarC (isOpen_pd c R₁) (sub_top _)
        (sub_top _)
    intro K z hz
    have h2 := hharm K (s01 hz)
    simp only [Pi.add_apply, SmoothOn.add_apply, Pi.zero_apply, SmoothOn.zero_apply] at h2
    simp only [Pi.sub_apply, SmoothOn.sub_apply, h1 K hz, Pi.neg_apply, SmoothOn.neg_apply,
      Pi.zero_apply, SmoothOn.zero_apply]
    linear_combination -h2
  obtain ⟨α, hα, hαz⟩ := exists_tDbarC_eq (c := c) hR₂ h12 hR0 hRd hRz
  obtain ⟨ν, hν, -, hνz⟩ := exists_famL_tLap_eq hn hR' h2' α
  have hνz' := hνz hαz
  refine ⟨F + tDbarC ⊤ ν, ?_, ?_, ?_⟩
  · rw [map_add, ← mul_apply_eq_comp (tDbarC ⊤) (tDbarC ⊤), tDbarC_mul_tDbarC,
      LinearMap.zero_apply, add_zero]
    exact (hFd.mono (s2'.trans s12))
  · rw [map_add, comm_apply (famL_smoothDz_mul_tDbarC ⊤ L)]
    have h := hνz'.tDbarC (isOpen_pd c R') (sub_top _) (sub_top _)
    have h' : FamEqOn D' (tDbarC ⊤ (famL (smoothDz ⊤ L) ν)) (0 : Finset (Fin n) → 𝒮) :=
      h.trans fun K z _ => by simp
    simpa using (hFz.mono (s2'.trans s12)).add h'
  · rw [map_add, map_add, tDbarC_tDel_tDbarC]
    have h1 : FamEqOn D' (tDbarC ⊤ (famL (tLap ⊤) ν)) Rr :=
      (hν.tDbarC (isOpen_pd c R') (sub_top _) (sub_top _)).trans (hα.mono s2')
    intro K z hz
    simp only [Pi.add_apply, SmoothOn.add_apply, h1 K hz, Rr, Pi.sub_apply, SmoothOn.sub_apply,
      Pi.neg_apply, SmoothOn.neg_apply]
    ring

end Fam

/-! ## Spinor-valued functions free of `w_L` as families in `z̃` -/

section Fock

private theorem kWedge_castSucc_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : Finset (Fin (n + 1)) → V) (j : Fin n) (K : Finset (Fin n)) :
    kWedge j.castSucc F (K.map Fin.castSuccEmb) =
      kWedge j (fun K => F (K.map Fin.castSuccEmb)) K := by
  have hm : j.castSucc ∈ K.map Fin.castSuccEmb ↔ j ∈ K := by simp
  rw [kWedge_apply, kWedge_apply]
  by_cases hj : j ∈ K
  · simp only [hm.2 hj, hj, ↓reduceIte]
    rw [koszulSign_map_castSucc]
    congr 2
    rw [Finset.map_erase]
    rfl
  · have hj' : j.castSucc ∉ K.map Fin.castSuccEmb := fun h => hj (hm.1 h)
    simp only [hj', hj, ↓reduceIte]

private theorem kContr_castSucc_map {V : Type*} [AddCommGroup V] [Module ℂ V]
    (F : Finset (Fin (n + 1)) → V) (j : Fin n) (K : Finset (Fin n)) :
    kContr j.castSucc F (K.map Fin.castSuccEmb) =
      kContr j (fun K => F (K.map Fin.castSuccEmb)) K := by
  have hm : j.castSucc ∈ K.map Fin.castSuccEmb ↔ j ∈ K := by simp
  rw [kContr_apply, kContr_apply]
  by_cases hj : j ∈ K
  · simp only [hm.2 hj, hj, ↓reduceIte]
  · have hj' : j.castSucc ∉ K.map Fin.castSuccEmb := fun h => hj (hm.1 h)
    simp only [hj', hj, ↓reduceIte]
    rw [show insert j.castSucc (K.map Fin.castSuccEmb) = (insert j K).map Fin.castSuccEmb by
      simp [Finset.map_insert], koszulSign_map_castSucc]

variable {U V : Opens (Fin (n + 1) → ℂ)}

/-- **The coefficients in the `z̃`-directions** of a smooth spinor-valued function on
`U ⊆ ℂ^{n+1}`: those of `w_K`, `K ⊆ {0, …, n − 1}`. -/
def famOf (U : Opens (Fin (n + 1) → ℂ)) :
    ExtForms (SmoothOn U) (n + 1) →ₗ[ℂ] (Finset (Fin n) → SmoothOn U) :=
  LinearMap.funLeft ℂ (SmoothOn U) (fun K : Finset (Fin n) => K.map Fin.castSuccEmb) ∘ₗ
    (fockCoeff (SmoothOn U) (n + 1)).toLinearMap

private theorem famOf_apply (X : ExtForms (SmoothOn U) (n + 1)) (K : Finset (Fin n)) :
    famOf U X K = fockCoeff _ _ X (K.map Fin.castSuccEmb) := rfl

/-- `∂̃_z` in the coefficients. -/
theorem famOf_hDiracTilde (X : ExtForms (SmoothOn U) (n + 1)) :
    famOf U ((smoothFockDW U).hDiracTilde X) = tDel U (famOf U X) := by
  funext K
  simp only [famOf_apply, DiracWeylSystem.hDiracTilde, LinearMap.sum_apply, map_sum,
    mul_apply_eq_comp, fockDiracWeyl_wittDagger, smoothFockDW_dz, fockCoeff_wedge,
    fockCoeff_extR, Finset.sum_apply, kWedge_castSucc_map, tDel]
  rfl

/-- `∂̃_z†` in the coefficients. -/
theorem famOf_hDiracDaggerTilde (X : ExtForms (SmoothOn U) (n + 1)) :
    famOf U ((smoothFockDW U).hDiracDaggerTilde X) = tDbarC U (famOf U X) := by
  funext K
  simp only [famOf_apply, DiracWeylSystem.hDiracDaggerTilde, LinearMap.sum_apply, map_sum,
    mul_apply_eq_comp, fockDiracWeyl_witt, smoothFockDW_dzc, fockCoeff_contract,
    fockCoeff_extR, Finset.sum_apply, kContr_castSucc_map, tDbarC]
  rfl

private theorem famOf_dz (j : Fin (n + 1)) (X : ExtForms (SmoothOn U) (n + 1)) :
    famOf U ((smoothFockDW U).dz j X) = famL (smoothDz U j) (famOf U X) := by
  funext K
  simp only [famOf_apply, smoothFockDW_dz, fockCoeff_extR, famL_apply]

private theorem famOf_dzc (j : Fin (n + 1)) (X : ExtForms (SmoothOn U) (n + 1)) :
    famOf U ((smoothFockDW U).dzc j X) = famL (smoothDzc U j) (famOf U X) := by
  funext K
  simp only [famOf_apply, smoothFockDW_dzc, fockCoeff_extR, famL_apply]

/-- `𝔣_L X = 0` iff the coefficients of `X` on multi-indices containing `L` vanish. -/
theorem witt_last_eq_zero_iff (X : ExtForms (SmoothOn U) (n + 1)) :
    (smoothFockDW U).witt (Fin.last n) X = 0 ↔
      ∀ K, Fin.last n ∈ K → fockCoeff _ _ X K = 0 := by
  rw [← (fockCoeff (SmoothOn U) (n + 1)).injective.eq_iff, map_zero, fockDiracWeyl_witt,
    fockCoeff_contract]
  constructor
  · intro h K hK
    have h1 := congrFun h (K.erase (Fin.last n))
    have hn : Fin.last n ∉ K.erase (Fin.last n) := by simp
    rw [kContr_apply] at h1
    simp only [hn, ↓reduceIte, Finset.insert_erase hK, Pi.zero_apply] at h1
    exact (smul_eq_zero.1 h1).resolve_left (koszulSign_ne_zero _ _)
  · intro h
    funext K
    rw [kContr_apply, Pi.zero_apply]
    split_ifs
    · rfl
    · rw [h _ (Finset.mem_insert_self _ _), smul_zero]

/-- Two functions killed by `𝔣_L` with the same coefficients in the `z̃`-directions agree. -/
theorem eq_of_famOf_eq {X Y : ExtForms (SmoothOn U) (n + 1)}
    (hX : (smoothFockDW U).witt (Fin.last n) X = 0) (hY : (smoothFockDW U).witt (Fin.last n) Y = 0)
    (h : famOf U X = famOf U Y) : X = Y := by
  rw [witt_last_eq_zero_iff] at hX hY
  apply (fockCoeff (SmoothOn U) (n + 1)).injective
  funext K
  by_cases hK : Fin.last n ∈ K
  · rw [hX K hK, hY K hK]
  · rw [← map_castSuccPreimage hK]
    exact congrFun h _

/-- Families of functions smooth on `V` agreeing on `V` are equal. -/
private theorem eq_of_famEqOn {f g : Finset (Fin n) → SmoothOn V} (h : FamEqOn (V : Set _) f g) :
    f = g :=
  funext fun K => SmoothOn.ext fun z => by
    by_cases hz : z ∈ V
    · exact h K hz
    · rw [(f K).eq_zero hz, (g K).eq_zero hz]

/-- The function free of `w_L` with given coefficients in the `z̃`-directions. -/
def ofFam (U : Opens (Fin (n + 1) → ℂ)) (f : Finset (Fin n) → SmoothOn U) :
    ExtForms (SmoothOn U) (n + 1) :=
  (fockCoeff (SmoothOn U) (n + 1)).symm fun K =>
    if Fin.last n ∈ K then 0 else f (castSuccPreimage K)

private theorem famOf_ofFam (f : Finset (Fin n) → SmoothOn U) : famOf U (ofFam U f) = f := by
  funext K
  have : Fin.last n ∉ K.map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  simp [famOf_apply, ofFam, this, castSuccPreimage_map]

private theorem witt_ofFam (f : Finset (Fin n) → SmoothOn U) :
    (smoothFockDW U).witt (Fin.last n) (ofFam U f) = 0 := by
  rw [witt_last_eq_zero_iff]
  intro K hK
  simp [ofFam, hK]

/-- The restriction of a function smooth on `U` to `V ⊆ U`. -/
def smoothRestrict (h : V ≤ U) : SmoothOn U →ₗ[ℂ] SmoothOn V where
  toFun f := SmoothOn.ofContDiffOn f (f.contDiffOn.mono h)
  map_add' f g := SmoothOn.ext fun z => by
    by_cases hz : z ∈ V <;> simp [SmoothOn.ofContDiffOn_apply, hz]
  map_smul' a f := SmoothOn.ext fun z => by
    by_cases hz : z ∈ V <;> simp [SmoothOn.ofContDiffOn_apply, hz]

private theorem smoothRestrict_eqOn (h : V ≤ U) (f : SmoothOn U) :
    EqOn (smoothRestrict h f : _ → ℂ) f V := fun z hz => by
  have hz' : z ∈ V := hz
  simp [smoothRestrict, SmoothOn.ofContDiffOn_apply, hz']

/-- **The restriction of a smooth spinor-valued function** on `U` to `V ⊆ U`. -/
def fockRestrict (h : V ≤ U) (X : ExtForms (SmoothOn U) (n + 1)) :
    ExtForms (SmoothOn V) (n + 1) :=
  (fockCoeff (SmoothOn V) (n + 1)).symm fun K => smoothRestrict h (fockCoeff _ _ X K)

private theorem famOf_fockRestrict (h : V ≤ U) (X : ExtForms (SmoothOn U) (n + 1)) :
    FamEqOn (V : Set _) (famOf V (fockRestrict h X)) (famOf U X) := fun K => by
  simp only [famOf_apply, fockRestrict, LinearEquiv.apply_symm_apply]
  exact smoothRestrict_eqOn h _

private theorem witt_fockRestrict (h : V ≤ U) {X : ExtForms (SmoothOn U) (n + 1)}
    (hX : (smoothFockDW U).witt (Fin.last n) X = 0) :
    (smoothFockDW V).witt (Fin.last n) (fockRestrict h X) = 0 := by
  rw [witt_last_eq_zero_iff] at hX ⊢
  intro K hK
  simp [fockRestrict, hX K hK]

private theorem famOf_empty_eq_zero {X : ExtForms (SmoothOn U) (n + 1)} {r : ℕ} (hr : 1 ≤ r)
    (hdeg : (smoothFockDW U).spinEuler X = (r : ℂ) • X) : famOf U X ∅ = 0 := by
  have h := fockCoeff_spinEuler U X ∅
  rw [hdeg, map_smul, Pi.smul_apply, Finset.card_empty, Nat.cast_zero, zero_smul] at h
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  simpa [famOf_apply, hr'] using h

private theorem famOf_univ_eq_zero {X : ExtForms (SmoothOn U) (n + 1)} {r : ℕ} (hr : r + 1 ≤ n)
    (hdeg : (smoothFockDW U).spinEuler X = (r : ℂ) • X) : famOf U X Finset.univ = 0 := by
  have h := fockCoeff_spinEuler U X (Finset.univ.map Fin.castSuccEmb)
  rw [hdeg, map_smul, Pi.smul_apply, Finset.card_map, Finset.card_univ, Fintype.card_fin] at h
  have hr' : (r : ℂ) - n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show r ≠ n by omega))
  have h2 : ((r : ℂ) - n) • famOf U X Finset.univ = 0 := by
    rw [sub_smul, famOf_apply, h, sub_self]
  exact (smul_eq_zero.1 h2).resolve_left hr'

/-- A function smooth on a polydisc agrees on a smaller one with a function smooth on `ℂ^m`. -/
private theorem exists_smoothOn_top_eqOn {m : ℕ} {c : Fin m → ℂ} {R R₀ : Fin m → ℝ}
    (hR₀ : ∀ i, 0 < R₀ i) (hRR : ∀ i, R₀ i < R i) (f : SmoothOn (openPolydiscOpens c R)) :
    ∃ g : SmoothOn (⊤ : Opens (Fin m → ℂ)), EqOn (g : _ → ℂ) f (openPolydisc c R₀) := by
  set Ro : Fin m → ℝ := fun i => (R₀ i + R i) / 2
  have h1 : ∀ i, R₀ i < Ro i := fun i => by simp only [Ro]; linarith [hRR i]
  have h2 : ∀ i, Ro i < R i := fun i => by simp only [Ro]; linarith [hRR i]
  set φ : ∀ j, ContDiffBump (c j) := fun j => ⟨R₀ j, Ro j, hR₀ j, h1 j⟩
  set χ := polydiscCutoff c φ
  have hχ : ContDiff ℝ ∞ χ := contDiff_polydiscCutoff c φ
  set C : Set (Fin m → ℂ) := univ.pi fun j => Metric.closedBall (c j) (Ro j)
  have hC : IsClosed C := isClosed_set_pi fun j _ => Metric.isClosed_closedBall
  have hχC : ∀ y ∉ C, χ y = 0 := fun y hy => by
    simp only [C, mem_univ_pi, not_forall, Metric.mem_closedBall, not_le] at hy
    obtain ⟨j, hj⟩ := hy
    exact polydiscCutoff_eq_zero c φ hj.le
  have hCD : C ⊆ openPolydisc c R := fun y hy => mem_openPolydisc.2 fun j =>
    Metric.closedBall_subset_ball (h2 j) (hy j (mem_univ j))
  have hD := isOpen_openPolydisc c R
  have hg : ContDiff ℝ ∞ fun y => χ y * f y := contDiff_iff_contDiffAt.2 fun y => by
    by_cases hy : y ∈ openPolydisc c R
    · exact hχ.contDiffAt.mul (f.contDiffAt hy)
    · have hyC : y ∈ Cᶜ := fun h => hy (hCD h)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hC.isOpen_compl.mem_nhds hyC) fun x hx => by
          simp [hχC x hx])
  refine ⟨SmoothOn.ofContDiff _ hg, fun z hz => ?_⟩
  have : χ z = 1 := polydiscCutoff_eq_one c φ fun j =>
    Metric.ball_subset_closedBall (mem_openPolydisc.1 hz j)
  simp [this]

end Fock

/-! ## [BDeSLS13, Theorems 3, 9, 9'] on polydiscs -/

section Main

theorem openPolydiscOpens_le {c : Fin (n + 1) → ℂ} {R R' : Fin (n + 1) → ℝ}
    (h : ∀ i, R' i ≤ R i) : openPolydiscOpens c R' ≤ openPolydiscOpens c R :=
  fun _ hz => openPolydisc_mono h hz

private theorem ext_fam {V : Opens (Fin (n + 1) → ℂ)} {X Y : ExtForms (SmoothOn V) (n + 1)}
    (hX : (smoothFockDW V).witt (Fin.last n) X = 0)
    (hY : (smoothFockDW V).witt (Fin.last n) Y = 0)
    (h : FamEqOn (V : Set _) (famOf V X) (famOf V Y)) : X = Y :=
  eq_of_famOf_eq hX hY (eq_of_famEqOn h)

private theorem famEqOn_zero {U V V' : Opens (Fin (n + 1) → ℂ)} {W : Set (Fin (n + 1) → ℂ)}
    {f : Finset (Fin n) → SmoothOn U} (h : FamEqOn (V := V) W f 0) :
    FamEqOn (V := V') W f 0 := fun K z hz => by rw [h K hz]; rfl

/-- The data of the existence theorems moved to `ℂ^{n+1}`: a family smooth on `ℂ^{n+1}` agreeing
with the coefficients of `g` on a smaller polydisc. -/
private theorem exists_top_fam {c : Fin (n + 1) → ℂ} {R R₀ : Fin (n + 1) → ℝ}
    (hR₀ : ∀ i, 0 < R₀ i) (hRR : ∀ i, R₀ i < R i)
    (g : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)) :
    ∃ f : Finset (Fin n) → SmoothOn (⊤ : Opens (Fin (n + 1) → ℂ)),
      FamEqOn (openPolydisc c R₀) f (famOf _ g) := by
  choose f hf using fun K => exists_smoothOn_top_eqOn hR₀ hRR (famOf _ g K)
  exact ⟨f, hf⟩

/-- **[BDeSLS13, Theorem 9], existence, on polydiscs**: for `g⁰` smooth on the polydisc
`D = ∏ⱼ B(cⱼ, Rⱼ)` of `ℂ^{n+1}`, `n ≥ 1`, `𝕊^{(r)}`-valued, `r ≥ 1`, killed by `𝔣_L`, harmonic,
with `∂̃_z g⁰ = 0`, there is on every `D' = ∏ⱼ B(cⱼ, R'ⱼ)`, `0 < R'ⱼ < Rⱼ`, a potential of the
first kind `H¹` killed by `𝔣_L`: (i) harmonic and in `Ker ∂̃_z`, (ii)–(iii)
`g⁰ + 𝔣_L† ∂̃_z† H¹ = −∂_z†(𝔣_L† H¹)` Hermitean monogenic. -/
theorem exists_potential_first_kind_polydisc (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {r : ℕ} (hr : 1 ≤ r)
    {g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)}
    (hdeg : (smoothFockDW _).spinEuler g₀ = (r : ℂ) • g₀)
    (h₀ : (smoothFockDW _).witt (Fin.last n) g₀ = 0)
    (h31 : (smoothFockDW _).hDiracTilde g₀ = 0) (hΔ : (smoothFockDW _).laplacian g₀ = 0) :
    ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
      (smoothFockDW _).witt (Fin.last n) H = 0 ∧
      ((smoothFockDW _).laplacian H = 0 ∧ (smoothFockDW _).hDiracTilde H = 0) ∧
      ((smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H)) = 0 ∧
        (smoothFockDW _).hDiracDagger (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H)) = 0) ∧
      fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H) =
        -(smoothFockDW _).hDiracDagger ((smoothFockDW _).wittDagger (Fin.last n) H) := by
  set L := Fin.last n
  set V := openPolydiscOpens c R'
  have hVU : V ≤ openPolydiscOpens c R := openPolydiscOpens_le fun i => (hRR i).le
  set S := smoothFockDW V
  set R₀ : Fin (n + 1) → ℝ := fun i => (R i + R' i) / 2
  have h0R : ∀ i, R₀ i < R i := fun i => by simp only [R₀]; linarith [hRR i]
  have h0' : ∀ i, R' i < R₀ i := fun i => by simp only [R₀]; linarith [hRR i]
  have hR₀ : ∀ i, 0 < R₀ i := fun i => (hR' i).trans (h0' i)
  have hD₀ : IsOpen (openPolydisc c R₀) := isOpen_openPolydisc c R₀
  have sD₀ : openPolydisc c R₀ ⊆ openPolydisc c R := openPolydisc_mono fun i => (h0R i).le
  have sD' : (V : Set _) ⊆ openPolydisc c R₀ := openPolydisc_mono fun i => (h0' i).le
  obtain ⟨g, hg⟩ := exists_top_fam hR₀ h0R g₀
  have hz : famOf (openPolydiscOpens c R) g₀ ∅ = 0 := famOf_empty_eq_zero hr hdeg
  have hharm := (DiracWeylSystem.laplacian_eq_zero_iff_of_hDiracTilde _ h31).1 hΔ
  have hA0 : FamEqOn (V := ⊤) (openPolydisc c R₀) (tDel ⊤ g) 0 :=
    (hg.tDel hD₀ (sub_top _) sD₀).trans
      (FamEqOn.of_eq (show tDel _ (famOf (openPolydiscOpens c R) g₀) = 0 by
        rw [← famOf_hDiracTilde, h31, map_zero]))
  obtain ⟨H, hA, hC, hAB⟩ := exists_potential_first_kind_fam hn hR' h0' (g := g)
    (fun z hz' => by
      rw [smoothDz_eqOn hD₀ (sub_top _) sD₀ (hg ∅) L hz', hz, map_zero]; rfl) hA0
    ((((hg.tDbarC hD₀ (sub_top _) sD₀).tDel hD₀ (sub_top _) sD₀).add
      ((hg.famL_smoothDzc hD₀ (sub_top _) sD₀ L).famL_smoothDz hD₀ (sub_top _) sD₀ L)).trans
      (FamEqOn.of_eq (show tDel _ (tDbarC _ (famOf (openPolydiscOpens c R) g₀)) +
          famL (smoothDz _ L) (famL (smoothDzc _ L) (famOf (openPolydiscOpens c R) g₀)) = 0 by
        rw [← famOf_hDiracDaggerTilde, ← famOf_hDiracTilde, ← famOf_dzc, ← famOf_dz, ← map_add,
          hharm, map_zero])))
  set g₀' := fockRestrict hVU g₀
  have hg₀' : FamEqOn (V : Set _) (famOf V g₀') g :=
    (famOf_fockRestrict hVU g₀).trans (hg.mono sD').symm
  have hw₀ : S.witt L g₀' = 0 := witt_fockRestrict hVU h₀
  set H' := ofFam V fun K => smoothRestrict le_top (H K)
  have hH' : FamEqOn (V : Set _) (famOf V H') H := by
    rw [famOf_ofFam]; exact fun K => smoothRestrict_eqOn le_top (H K)
  have hwH : S.witt L H' = 0 := witt_ofFam _
  have hV : IsOpen (V : Set (Fin (n + 1) → ℂ)) := V.isOpen
  have e31 : S.hDiracTilde g₀' = 0 := ext_fam
    (by rw [S.witt_last_hDiracTilde_apply, hw₀, map_zero, neg_zero]) (map_zero _) (by
      rw [famOf_hDiracTilde, map_zero]
      exact famEqOn_zero ((hg₀'.tDel hV le_rfl (sub_top _)).trans (hA0.mono sD')))
  have eFt : S.hDiracTilde H' = 0 := ext_fam
    (by rw [S.witt_last_hDiracTilde_apply, hwH, map_zero, neg_zero]) (map_zero _) (by
      rw [famOf_hDiracTilde, map_zero]
      exact famEqOn_zero ((hH'.tDel hV le_rfl (sub_top _)).trans hA))
  have eFc : S.dzc L H' = -g₀' := ext_fam
    (by rw [S.witt_last_dzc_apply, hwH, map_zero]) (by rw [map_neg, hw₀, neg_zero]) (by
      rw [famOf_dzc, map_neg]
      exact ((hH'.famL_smoothDzc hV le_rfl (sub_top _) L).trans hC).trans hg₀'.symm.neg)
  have eAB : S.hDiracTilde (S.hDiracDaggerTilde H') = S.dz L g₀' := ext_fam
    (by rw [S.witt_last_hDiracTilde_apply, S.witt_last_hDiracDaggerTilde_apply, hwH, map_zero,
      neg_zero, map_zero, neg_zero])
    (by rw [S.witt_last_dz_apply, hw₀, map_zero]) (by
      rw [famOf_hDiracTilde, famOf_hDiracDaggerTilde, famOf_dz]
      exact (((hH'.tDbarC hV le_rfl (sub_top _)).tDel hV le_rfl (sub_top _)).trans hAB).trans
        (hg₀'.famL_smoothDz hV le_rfl (sub_top _) L).symm)
  have key := S.potential_first_kind hw₀ hwH (map_zero _) e31 eFt eFc (map_zero _) (map_zero _)
    (by rw [map_zero, map_zero, eAB, sub_self])
  simp only [add_zero] at key
  exact ⟨H', key.2.1, ⟨key.1.2.2.2, key.1.2.1⟩, key.2.2.2, key.2.2.1⟩

/-- **[BDeSLS13, Theorem 3], existence, on polydiscs**: for `g⁰` as in
`exists_potential_first_kind_polydisc`, there is on `D'` a harmonic `g¹` killed by `𝔣_L`, in
`Ker ∂̃_z†`, with `(g⁰, g¹)` a Hermitean conjugate pair: `g¹ = ∂̃_z† H¹`. -/
theorem exists_conjugatePair_polydisc (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {r : ℕ} (hr : 1 ≤ r)
    {g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)}
    (hdeg : (smoothFockDW _).spinEuler g₀ = (r : ℂ) • g₀)
    (h₀ : (smoothFockDW _).witt (Fin.last n) g₀ = 0)
    (h31 : (smoothFockDW _).hDiracTilde g₀ = 0) (hΔ : (smoothFockDW _).laplacian g₀ = 0) :
    ∃ g₁ : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
      (smoothFockDW _).witt (Fin.last n) g₁ = 0 ∧ (smoothFockDW _).hDiracDaggerTilde g₁ = 0 ∧
      (smoothFockDW _).laplacian g₁ = 0 ∧
      ((smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) g₁) = 0 ∧
        (smoothFockDW _).hDiracDagger (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) g₁) = 0) := by
  obtain ⟨H, hw, -, hmono, -⟩ :=
    exists_potential_first_kind_polydisc hn hR' hRR hr hdeg h₀ h31 hΔ
  set S := smoothFockDW (openPolydiscOpens c R')
  have hw1 : S.witt (Fin.last n) (S.hDiracDaggerTilde H) = 0 := by
    rw [S.witt_last_hDiracDaggerTilde_apply, hw, map_zero, neg_zero]
  exact ⟨_, hw1, by rw [← mul_apply_eq_comp, S.hDiracDaggerTilde_mul_self, LinearMap.zero_apply],
    (S.laplacian_pair_eq_zero (witt_fockRestrict _ h₀) hw1 hmono).2, hmono⟩

/-- **[BDeSLS13, Theorem 9'], existence, on polydiscs**: for `g¹` smooth on `D`,
`𝕊^{(r)}`-valued, `r < n`, killed by `𝔣_L`, harmonic, with `∂̃_z† g¹ = 0`, there is on every
smaller concentric `D'` a potential of the second kind `H⁰` killed by `𝔣_L`: (i) harmonic and in
`Ker ∂̃_z†`, (ii)–(iii) `∂̃_z H⁰ + 𝔣_L† g¹ = ∂_z H⁰` Hermitean monogenic. -/
theorem exists_potential_second_kind_polydisc (hn : 1 ≤ n) {c : Fin (n + 1) → ℂ}
    {R R' : Fin (n + 1) → ℝ} (hR' : ∀ i, 0 < R' i) (hRR : ∀ i, R' i < R i) {r : ℕ}
    (hr : r + 1 ≤ n) {g₁ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)}
    (hdeg : (smoothFockDW _).spinEuler g₁ = (r : ℂ) • g₁)
    (h₁ : (smoothFockDW _).witt (Fin.last n) g₁ = 0)
    (h34 : (smoothFockDW _).hDiracDaggerTilde g₁ = 0) (hΔ : (smoothFockDW _).laplacian g₁ = 0) :
    ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
      ((smoothFockDW _).witt (Fin.last n) H = 0 ∧ (smoothFockDW _).laplacian H = 0 ∧
        (smoothFockDW _).hDiracDaggerTilde H = 0) ∧
      ((smoothFockDW _).hDirac ((smoothFockDW _).hDiracTilde H + (smoothFockDW _).wittDagger
          (Fin.last n) (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁)) = 0 ∧
        (smoothFockDW _).hDiracDagger ((smoothFockDW _).hDiracTilde H +
          (smoothFockDW _).wittDagger (Fin.last n)
            (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁)) = 0) ∧
      (smoothFockDW _).hDiracTilde H + (smoothFockDW _).wittDagger (Fin.last n)
          (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁) =
        (smoothFockDW _).hDirac H := by
  set L := Fin.last n
  set V := openPolydiscOpens c R'
  have hVU : V ≤ openPolydiscOpens c R := openPolydiscOpens_le fun i => (hRR i).le
  set S := smoothFockDW V
  set R₀ : Fin (n + 1) → ℝ := fun i => (R i + R' i) / 2
  have h0R : ∀ i, R₀ i < R i := fun i => by simp only [R₀]; linarith [hRR i]
  have h0' : ∀ i, R' i < R₀ i := fun i => by simp only [R₀]; linarith [hRR i]
  have hR₀ : ∀ i, 0 < R₀ i := fun i => (hR' i).trans (h0' i)
  have hD₀ : IsOpen (openPolydisc c R₀) := isOpen_openPolydisc c R₀
  have sD₀ : openPolydisc c R₀ ⊆ openPolydisc c R := openPolydisc_mono fun i => (h0R i).le
  have sD' : (V : Set _) ⊆ openPolydisc c R₀ := openPolydisc_mono fun i => (h0' i).le
  obtain ⟨g, hg⟩ := exists_top_fam hR₀ h0R g₁
  have hz : famOf (openPolydiscOpens c R) g₁ Finset.univ = 0 := famOf_univ_eq_zero hr hdeg
  have hharm := (DiracWeylSystem.laplacian_eq_zero_iff_of_hDiracDaggerTilde _ h34).1 hΔ
  have hB0 : FamEqOn (V := ⊤) (openPolydisc c R₀) (tDbarC ⊤ g) 0 :=
    (hg.tDbarC hD₀ (sub_top _) sD₀).trans
      (FamEqOn.of_eq (show tDbarC _ (famOf (openPolydiscOpens c R) g₁) = 0 by
        rw [← famOf_hDiracDaggerTilde, h34, map_zero]))
  obtain ⟨H, hB, hZ, hBA⟩ := exists_potential_second_kind_fam hn hR' h0' (g := g)
    (fun z hz' => by
      rw [smoothDzc_eqOn hD₀ (sub_top _) sD₀ (hg Finset.univ) L hz', hz, map_zero]; rfl) hB0
    ((((hg.tDel hD₀ (sub_top _) sD₀).tDbarC hD₀ (sub_top _) sD₀).add
      ((hg.famL_smoothDzc hD₀ (sub_top _) sD₀ L).famL_smoothDz hD₀ (sub_top _) sD₀ L)).trans
      (FamEqOn.of_eq (show tDbarC _ (tDel _ (famOf (openPolydiscOpens c R) g₁)) +
          famL (smoothDz _ L) (famL (smoothDzc _ L) (famOf (openPolydiscOpens c R) g₁)) = 0 by
        rw [← famOf_hDiracTilde, ← famOf_hDiracDaggerTilde, ← famOf_dzc, ← famOf_dz, ← map_add,
          hharm, map_zero])))
  set g₁' := fockRestrict hVU g₁
  have hg₁' : FamEqOn (V : Set _) (famOf V g₁') g :=
    (famOf_fockRestrict hVU g₁).trans (hg.mono sD').symm
  have hw₁ : S.witt L g₁' = 0 := witt_fockRestrict hVU h₁
  set H' := ofFam V fun K => smoothRestrict le_top (H K)
  have hH' : FamEqOn (V : Set _) (famOf V H') H := by
    rw [famOf_ofFam]; exact fun K => smoothRestrict_eqOn le_top (H K)
  have hwH : S.witt L H' = 0 := witt_ofFam _
  have hV : IsOpen (V : Set (Fin (n + 1) → ℂ)) := V.isOpen
  have e34 : S.hDiracDaggerTilde g₁' = 0 := ext_fam
    (by rw [S.witt_last_hDiracDaggerTilde_apply, hw₁, map_zero, neg_zero]) (map_zero _) (by
      rw [famOf_hDiracDaggerTilde, map_zero]
      exact famEqOn_zero ((hg₁'.tDbarC hV le_rfl (sub_top _)).trans (hB0.mono sD')))
  have eFd : S.hDiracDaggerTilde H' = 0 := ext_fam
    (by rw [S.witt_last_hDiracDaggerTilde_apply, hwH, map_zero, neg_zero]) (map_zero _) (by
      rw [famOf_hDiracDaggerTilde, map_zero]
      exact famEqOn_zero ((hH'.tDbarC hV le_rfl (sub_top _)).trans hB))
  have eFz : S.dz L H' = g₁' := ext_fam
    (by rw [S.witt_last_dz_apply, hwH, map_zero]) hw₁ (by
      rw [famOf_dz]
      exact ((hH'.famL_smoothDz hV le_rfl (sub_top _) L).trans hZ).trans hg₁'.symm)
  have eBA : S.hDiracDaggerTilde (S.hDiracTilde H') = -S.dzc L g₁' := ext_fam
    (by rw [S.witt_last_hDiracDaggerTilde_apply, S.witt_last_hDiracTilde_apply, hwH, map_zero,
      neg_zero, map_zero, neg_zero])
    (by rw [map_neg, S.witt_last_dzc_apply, hw₁, map_zero, neg_zero]) (by
      rw [famOf_hDiracDaggerTilde, famOf_hDiracTilde, map_neg, famOf_dzc]
      exact (((hH'.tDel hV le_rfl (sub_top _)).tDbarC hV le_rfl (sub_top _)).trans hBA).trans
        (hg₁'.famL_smoothDzc hV le_rfl (sub_top _) L).symm.neg)
  have key := S.potential_second_kind hw₁ hwH (map_zero _) e34 eFd eFz (map_zero _) (map_zero _)
    (by rw [map_zero, map_zero, eBA, sub_neg_eq_add, neg_add_cancel])
  simp only [add_zero] at key
  exact ⟨H', key⟩

end Main

/-! ## Without the degree condition: `z_L` and `z̄_L w₀ ∧ ⋯ ∧ w_{n−1}` -/

section Counter

open scoped ComplexConjugate Classical

variable {U V : Opens (Fin (n + 1) → ℂ)}

/-- `z_L` on `U`. -/
def zLast (U : Opens (Fin (n + 1) → ℂ)) : SmoothOn U :=
  SmoothOn.ofContDiffOn (fun z => z (Fin.last n))
    (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℂ) (Fin.last n)).contDiffOn

/-- `z̄_L` on `U`. -/
def zbarLast (U : Opens (Fin (n + 1) → ℂ)) : SmoothOn U :=
  SmoothOn.ofContDiffOn (fun z => conj (z (Fin.last n)))
    (show ContDiffOn ℝ ∞ (fun z : Fin (n + 1) → ℂ => conj (z (Fin.last n))) U from
      (Complex.conjCLE.contDiff.comp
        (contDiff_apply ℝ (fun _ : Fin (n + 1) => ℂ) (Fin.last n))).contDiffOn)

/-- `1` on `U`. -/
private def oneOn (U : Opens (Fin (n + 1) → ℂ)) : SmoothOn U :=
  SmoothOn.ofContDiffOn (fun _ => 1) contDiffOn_const

private theorem smoothDz_ofContDiffOn_apply {f : (Fin (n + 1) → ℂ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin (n + 1)) (z : Fin (n + 1) → ℂ) :
    smoothDz U j (SmoothOn.ofContDiffOn f hf) z = if z ∈ U then partialDel f j z else 0 := by
  rw [smoothDz_apply]
  split_ifs with hz
  · simp only [partialDel, (SmoothOn.ofContDiffOn_eventuallyEq f hf hz).fderiv_eq]
  · rfl

private theorem smoothDzc_ofContDiffOn_apply {f : (Fin (n + 1) → ℂ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) (j : Fin (n + 1)) (z : Fin (n + 1) → ℂ) :
    smoothDzc U j (SmoothOn.ofContDiffOn f hf) z = if z ∈ U then partialDbar f j z else 0 := by
  rw [smoothDzc_apply]
  split_ifs with hz
  · simp only [partialDbar, (SmoothOn.ofContDiffOn_eventuallyEq f hf hz).fderiv_eq]
  · rfl

private theorem fderiv_apply_last (z v : Fin (n + 1) → ℂ) :
    fderiv ℝ (fun z : Fin (n + 1) → ℂ => z (Fin.last n)) z v = v (Fin.last n) := by
  rw [(hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) z).fderiv]; rfl

private theorem fderiv_conj_apply_last (z v : Fin (n + 1) → ℂ) :
    fderiv ℝ (fun z : Fin (n + 1) → ℂ => conj (z (Fin.last n))) z v = conj (v (Fin.last n)) := by
  have h := (Complex.conjCLE.hasFDerivAt (x := z (Fin.last n))).comp z
    (hasFDerivAt_apply (𝕜 := ℝ) (Fin.last n) z)
  change fderiv ℝ (⇑Complex.conjCLE ∘ fun f : Fin (n + 1) → ℂ => f (Fin.last n)) z v = _
  rw [h.fderiv]; rfl

private theorem smoothDz_zLast (j : Fin (n + 1)) :
    smoothDz U j (zLast U) = if j = Fin.last n then oneOn U else 0 := by
  refine SmoothOn.ext fun z => ?_
  rw [zLast, smoothDz_ofContDiffOn_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [partialDel, fderiv_apply_last, ↓reduceIte, oneOn, SmoothOn.ofContDiffOn_apply]
    split_ifs <;> simp; ring
  · simp only [partialDel, fderiv_apply_last, hj, ↓reduceIte, SmoothOn.zero_apply]
    split_ifs <;> simp [Ne.symm hj]

private theorem smoothDzc_zLast (j : Fin (n + 1)) : smoothDzc U j (zLast U) = 0 := by
  refine SmoothOn.ext fun z => ?_
  rw [zLast, smoothDzc_ofContDiffOn_apply, SmoothOn.zero_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [partialDbar, fderiv_apply_last]
    split_ifs <;> simp
  · simp only [partialDbar, fderiv_apply_last]
    split_ifs <;> simp [Ne.symm hj]

private theorem smoothDz_zbarLast (j : Fin (n + 1)) : smoothDz U j (zbarLast U) = 0 := by
  refine SmoothOn.ext fun z => ?_
  rw [zbarLast, smoothDz_ofContDiffOn_apply, SmoothOn.zero_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [partialDel, fderiv_conj_apply_last]
    split_ifs <;> simp
  · simp only [partialDel, fderiv_conj_apply_last]
    split_ifs <;> simp [Ne.symm hj]

private theorem smoothDzc_zbarLast (j : Fin (n + 1)) :
    smoothDzc U j (zbarLast U) = if j = Fin.last n then oneOn U else 0 := by
  refine SmoothOn.ext fun z => ?_
  rw [zbarLast, smoothDzc_ofContDiffOn_apply]
  by_cases hj : j = Fin.last n
  · subst hj
    simp only [partialDbar, fderiv_conj_apply_last, ↓reduceIte, oneOn,
      SmoothOn.ofContDiffOn_apply]
    split_ifs <;> simp; ring
  · simp only [partialDbar, fderiv_conj_apply_last, hj, ↓reduceIte, SmoothOn.zero_apply]
    split_ifs <;> simp [Ne.symm hj]

private theorem oneOn_ne_zero (hU : (U : Set (Fin (n + 1) → ℂ)).Nonempty) : oneOn U ≠ 0 := by
  obtain ⟨z, hz⟩ := hU
  intro h
  have := congrArg (fun f : SmoothOn U => (f : _ → ℂ) z) h
  simp [oneOn, SmoothOn.ofContDiffOn_apply, show z ∈ U from hz] at this

/-- **`g⁰ = z_L`**, harmonic, killed by `𝔣_L`, in `Ker ∂̃_z`, with values in `𝕊^{(0)}`. -/
def zLastFock (U : Opens (Fin (n + 1) → ℂ)) : ExtForms (SmoothOn U) (n + 1) :=
  ofFam U (Pi.single ∅ (zLast U))

/-- **`g¹ = z̄_L w₀ ∧ ⋯ ∧ w_{n−1}`**, harmonic, killed by `𝔣_L`, in `Ker ∂̃_z†`, with values in
`𝕊^{(n)}`. -/
def zbarTopFock (U : Opens (Fin (n + 1) → ℂ)) : ExtForms (SmoothOn U) (n + 1) :=
  ofFam U (Pi.single Finset.univ (zbarLast U))

/-- An operator acting on every coefficient kills `ofFam (Pi.single K f)` if it kills `f`. -/
private theorem extR_ofFam_single {a : Module.End ℂ (SmoothOn U)} {K₀ : Finset (Fin n)}
    {f : SmoothOn U} (h : a f = 0) : extR a (ofFam U (Pi.single K₀ f)) = 0 := by
  apply (fockCoeff (SmoothOn U) (n + 1)).injective
  rw [fockCoeff_extR, map_zero]
  funext K
  simp only [famL_apply, ofFam, LinearEquiv.apply_symm_apply, Pi.zero_apply]
  split_ifs
  · exact map_zero a
  · by_cases hK : castSuccPreimage K = K₀
    · rw [hK, Pi.single_eq_same, h]
    · rw [Pi.single_eq_of_ne hK, map_zero]

private theorem dz_zLastFock {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    (smoothFockDW U).dz j (zLastFock U) = 0 := by
  rw [smoothFockDW_dz]
  exact extR_ofFam_single (by simp [smoothDz_zLast, hj])

private theorem dzc_zLastFock (j : Fin (n + 1)) : (smoothFockDW U).dzc j (zLastFock U) = 0 := by
  rw [smoothFockDW_dzc]
  exact extR_ofFam_single (smoothDzc_zLast j)

private theorem dz_zbarTopFock (j : Fin (n + 1)) :
    (smoothFockDW U).dz j (zbarTopFock U) = 0 := by
  rw [smoothFockDW_dz]
  exact extR_ofFam_single (smoothDz_zbarLast j)

private theorem dzc_zbarTopFock {j : Fin (n + 1)} (hj : j ≠ Fin.last n) :
    (smoothFockDW U).dzc j (zbarTopFock U) = 0 := by
  rw [smoothFockDW_dzc]
  exact extR_ofFam_single (by simp [smoothDzc_zbarLast, hj])

theorem zLastFock_spec (U : Opens (Fin (n + 1) → ℂ)) :
    (smoothFockDW U).witt (Fin.last n) (zLastFock U) = 0 ∧
      (smoothFockDW U).hDiracTilde (zLastFock U) = 0 ∧
      (smoothFockDW U).laplacian (zLastFock U) = 0 := by
  have hA : (smoothFockDW U).hDiracTilde (zLastFock U) = 0 := by
    simp only [DiracWeylSystem.hDiracTilde, LinearMap.sum_apply, mul_apply_eq_comp,
      dz_zLastFock (Fin.castSucc_ne_last _), map_zero, Finset.sum_const_zero]
  refine ⟨witt_ofFam _, hA, (DiracWeylSystem.laplacian_eq_zero_iff_of_hDiracTilde _ hA).2 ?_⟩
  simp only [DiracWeylSystem.hDiracDaggerTilde, LinearMap.sum_apply, mul_apply_eq_comp,
    dzc_zLastFock, map_zero, Finset.sum_const_zero, add_zero]

theorem zbarTopFock_spec (U : Opens (Fin (n + 1) → ℂ)) :
    (smoothFockDW U).witt (Fin.last n) (zbarTopFock U) = 0 ∧
      (smoothFockDW U).hDiracDaggerTilde (zbarTopFock U) = 0 ∧
      (smoothFockDW U).laplacian (zbarTopFock U) = 0 := by
  have hB : (smoothFockDW U).hDiracDaggerTilde (zbarTopFock U) = 0 := by
    simp only [DiracWeylSystem.hDiracDaggerTilde, LinearMap.sum_apply, mul_apply_eq_comp,
      dzc_zbarTopFock (Fin.castSucc_ne_last _), map_zero, Finset.sum_const_zero]
  refine ⟨witt_ofFam _, hB,
    (DiracWeylSystem.laplacian_eq_zero_iff_of_hDiracDaggerTilde _ hB).2 ?_⟩
  have hA : (smoothFockDW U).hDiracTilde (zbarTopFock U) = 0 := by
    simp only [DiracWeylSystem.hDiracTilde, LinearMap.sum_apply, mul_apply_eq_comp,
      dz_zbarTopFock, map_zero, Finset.sum_const_zero]
  have hc : (smoothFockDW U).dz (Fin.last n) ((smoothFockDW U).dzc (Fin.last n) (zbarTopFock U)) =
      (smoothFockDW U).dzc (Fin.last n) ((smoothFockDW U).dz (Fin.last n) (zbarTopFock U)) := by
    rw [smoothFockDW_dz, smoothFockDW_dzc]
    apply (fockCoeff (SmoothOn U) (n + 1)).injective
    simp only [fockCoeff_extR, ← mul_apply_eq_comp (famL _) (famL _), ← famL_mul,
      (commute_smoothDz_smoothDzc U _ _).eq]
  rw [hA, map_zero, zero_add, hc, dz_zbarTopFock, map_zero]

/-- **`z_L` has no Hermitean conjugate**: for every `g¹` killed by `𝔣_L`, `z_L + 𝔣_L† g¹` is not
`h`-monogenic on a nonempty `U`, `∂̃_z g¹` having no scalar part while `∂_{z_L} z_L = 1`. -/
theorem hDirac_zLastFock_add_ne_zero (hU : (U : Set (Fin (n + 1) → ℂ)).Nonempty)
    {g₁ : ExtForms (SmoothOn U) (n + 1)} (h₁ : (smoothFockDW U).witt (Fin.last n) g₁ = 0) :
    (smoothFockDW U).hDirac (zLastFock U + (smoothFockDW U).wittDagger (Fin.last n) g₁) ≠ 0 := by
  intro h
  rw [(smoothFockDW U).hDirac_pair_apply, (zLastFock_spec U).2.1, zero_add] at h
  have hw : (smoothFockDW U).witt (Fin.last n) ((smoothFockDW U).dz (Fin.last n) (zLastFock U) -
      (smoothFockDW U).hDiracTilde g₁) = 0 := by
    rw [map_sub, (smoothFockDW U).witt_last_dz_apply, (smoothFockDW U).witt_last_hDiracTilde_apply,
      (zLastFock_spec U).1, h₁, map_zero, map_zero, neg_zero, sub_zero]
  have h0 := (((smoothFockDW U).eq_zero_of_add_wittDagger_last (map_zero _) hw).1
    (by rw [zero_add]; exact h)).2
  have h1 := congrArg (fun X => famOf U X ∅) h0
  simp only [map_sub, famOf_dz, famOf_hDiracTilde, Pi.sub_apply, famL_apply, map_zero,
    Pi.zero_apply] at h1
  rw [show tDel U (famOf U g₁) ∅ = 0 from SmoothOn.ext fun z => by simp [tDel_apply], sub_zero,
    zLastFock, famOf_ofFam, Pi.single_eq_same, smoothDz_zLast] at h1
  simp only [↓reduceIte] at h1
  exact oneOn_ne_zero hU h1

/-- **`z̄_L w₀ ∧ ⋯ ∧ w_{n−1}` has no Hermitean conjugate**: for every `g⁰` killed by `𝔣_L`,
`g⁰ + 𝔣_L† z̄_L w₀ ∧ ⋯ ∧ w_{n−1}` is not `h`-monogenic on a nonempty `U`, `∂̃_z† g⁰` having no
component of top degree while `∂_{z̄_L} z̄_L = 1`. -/
theorem hDiracDagger_add_zbarTopFock_ne_zero (hU : (U : Set (Fin (n + 1) → ℂ)).Nonempty)
    {g₀ : ExtForms (SmoothOn U) (n + 1)} (h₀ : (smoothFockDW U).witt (Fin.last n) g₀ = 0) :
    (smoothFockDW U).hDiracDagger (g₀ + (smoothFockDW U).wittDagger (Fin.last n)
      (zbarTopFock U)) ≠ 0 := by
  intro h
  rw [(smoothFockDW U).hDiracDagger_pair_apply h₀ (zbarTopFock_spec U).1,
    (zbarTopFock_spec U).2.1, neg_zero,
    map_zero, add_zero] at h
  have h1 := congrArg (fun X => famOf U X Finset.univ) h
  simp only [map_add, famOf_dzc, famOf_hDiracDaggerTilde, Pi.add_apply, famL_apply, map_zero,
    Pi.zero_apply] at h1
  rw [show tDbarC U (famOf U g₀) Finset.univ = 0 from SmoothOn.ext fun z => by
      simp [tDbarC_apply], zero_add, zbarTopFock, famOf_ofFam, Pi.single_eq_same,
    smoothDzc_zbarLast] at h1
  simp only [↓reduceIte] at h1
  exact oneOn_ne_zero hU h1

private theorem smoothRestrict_ofContDiffOn (h : V ≤ U) {f : (Fin (n + 1) → ℂ) → ℂ}
    (hf : ContDiffOn ℝ ∞ f U) :
    smoothRestrict h (SmoothOn.ofContDiffOn f hf) = SmoothOn.ofContDiffOn f (hf.mono h) :=
  SmoothOn.ext fun z => by
    simp only [smoothRestrict, LinearMap.coe_mk, AddHom.coe_mk, SmoothOn.ofContDiffOn_apply]
    split_ifs with hz hz'
    · rfl
    · exact absurd (h hz) hz'
    · rfl

private theorem fockRestrict_ofFam_single (h : V ≤ U) (K₀ : Finset (Fin n)) (f : SmoothOn U) :
    fockRestrict h (ofFam U (Pi.single K₀ f)) = ofFam V (Pi.single K₀ (smoothRestrict h f)) := by
  rw [fockRestrict, ofFam, ofFam, LinearEquiv.apply_symm_apply]
  congr 1
  funext K
  split_ifs
  · exact map_zero _
  · by_cases hK : castSuccPreimage K = K₀
    · rw [hK, Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne hK, Pi.single_eq_of_ne hK, map_zero]

private theorem fockRestrict_zLastFock (h : V ≤ U) : fockRestrict h (zLastFock U) = zLastFock V := by
  rw [zLastFock, fockRestrict_ofFam_single, zLast, smoothRestrict_ofContDiffOn]; rfl

private theorem fockRestrict_zbarTopFock (h : V ≤ U) :
    fockRestrict h (zbarTopFock U) = zbarTopFock V := by
  rw [zbarTopFock, fockRestrict_ofFam_single, zbarLast, smoothRestrict_ofContDiffOn]; rfl

private theorem nonempty_unitPolydisc :
    ((openPolydiscOpens (0 : Fin (n + 1) → ℂ) fun _ => 1 : Opens (Fin (n + 1) → ℂ)) :
      Set (Fin (n + 1) → ℂ)).Nonempty :=
  ⟨0, mem_openPolydisc.2 fun _ => by simp⟩

/-- **[BDeSLS13, Theorem 3] fails without the degree condition**: `g⁰ = z_L` on the polydisc of
radii `2`, killed by `𝔣_L`, harmonic and in `Ker ∂̃_z`, has on the polydisc of radii `1` no `g¹`
killed by `𝔣_L` with `g⁰ + 𝔣_L† g¹` Hermitean monogenic. -/
theorem not_forall_exists_conjugatePair_polydisc :
    ¬ ∀ (c : Fin (n + 1) → ℂ) (R R' : Fin (n + 1) → ℝ), (∀ i, 0 < R' i) →
      ∀ (hRR : ∀ i, R' i < R i) (g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)),
      (smoothFockDW _).witt (Fin.last n) g₀ = 0 → (smoothFockDW _).hDiracTilde g₀ = 0 →
      (smoothFockDW _).laplacian g₀ = 0 →
      ∃ g₁ : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
        (smoothFockDW _).witt (Fin.last n) g₁ = 0 ∧
        (smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) g₁) = 0 := by
  intro h
  obtain ⟨g₁, hw, hD⟩ := h 0 (fun _ => 2) (fun _ => 1) (fun _ => one_pos)
    (fun _ => one_lt_two) (zLastFock _) (zLastFock_spec _).1 (zLastFock_spec _).2.1
    (zLastFock_spec _).2.2
  rw [fockRestrict_zLastFock] at hD
  exact hDirac_zLastFock_add_ne_zero nonempty_unitPolydisc hw hD

/-- **[BDeSLS13, Theorem 9] fails without the degree condition**: for `g⁰ = z_L` there is no
`H¹` killed by `𝔣_L` with `g⁰ + 𝔣_L† ∂̃_z† H¹` Hermitean monogenic. -/
theorem not_forall_exists_potential_first_kind_polydisc :
    ¬ ∀ (c : Fin (n + 1) → ℂ) (R R' : Fin (n + 1) → ℝ), (∀ i, 0 < R' i) →
      ∀ (hRR : ∀ i, R' i < R i) (g₀ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)),
      (smoothFockDW _).witt (Fin.last n) g₀ = 0 → (smoothFockDW _).hDiracTilde g₀ = 0 →
      (smoothFockDW _).laplacian g₀ = 0 →
      ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
        (smoothFockDW _).witt (Fin.last n) H = 0 ∧
        (smoothFockDW _).hDirac (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₀ +
          (smoothFockDW _).wittDagger (Fin.last n) ((smoothFockDW _).hDiracDaggerTilde H)) = 0 :=
  fun h => not_forall_exists_conjugatePair_polydisc fun c R R' hR' hRR g₀ h₀ h31 hΔ =>
    let ⟨H, hw, hD⟩ := h c R R' hR' hRR g₀ h₀ h31 hΔ
    ⟨_, by rw [DiracWeylSystem.witt_last_hDiracDaggerTilde_apply, hw, map_zero, neg_zero], hD⟩

/-- **[BDeSLS13, Theorem 9'] fails without the degree condition**: `g¹ = z̄_L w₀ ∧ ⋯ ∧ w_{n−1}`
on the polydisc of radii `2`, killed by `𝔣_L`, harmonic and in `Ker ∂̃_z†`, has on the polydisc of
radii `1` no `H⁰` killed by `𝔣_L` with `∂̃_z H⁰ + 𝔣_L† g¹` Hermitean monogenic. -/
theorem not_forall_exists_potential_second_kind_polydisc :
    ¬ ∀ (c : Fin (n + 1) → ℂ) (R R' : Fin (n + 1) → ℝ), (∀ i, 0 < R' i) →
      ∀ (hRR : ∀ i, R' i < R i) (g₁ : ExtForms (SmoothOn (openPolydiscOpens c R)) (n + 1)),
      (smoothFockDW _).witt (Fin.last n) g₁ = 0 → (smoothFockDW _).hDiracDaggerTilde g₁ = 0 →
      (smoothFockDW _).laplacian g₁ = 0 →
      ∃ H : ExtForms (SmoothOn (openPolydiscOpens c R')) (n + 1),
        (smoothFockDW _).witt (Fin.last n) H = 0 ∧
        (smoothFockDW _).hDiracDagger ((smoothFockDW _).hDiracTilde H +
          (smoothFockDW _).wittDagger (Fin.last n)
            (fockRestrict (openPolydiscOpens_le fun i => (hRR i).le) g₁)) = 0 := by
  intro h
  obtain ⟨H, hw, hD⟩ := h 0 (fun _ => 2) (fun _ => 1) (fun _ => one_pos)
    (fun _ => one_lt_two) (zbarTopFock _) (zbarTopFock_spec _).1 (zbarTopFock_spec _).2.1
    (zbarTopFock_spec _).2.2
  rw [fockRestrict_zbarTopFock] at hD
  exact hDiracDagger_add_zbarTopFock_ne_zero nonempty_unitPolydisc
    (by rw [DiracWeylSystem.witt_last_hDiracTilde_apply, hw, map_zero, neg_zero]) hD

end Counter

end ClassicalAnalysis
