/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.TwoSidedVekua

/-!
# Two-sided Vekua systems from derivatives of axial monogenic functions

[PSS17b, §4, pp. 14–15], Clifford-free. On the half plane `t = (x₀, r)`, `r > 0`, with
`κ = 2k + m` and `σ = (−1)ˡ(2l − m)`:

* `twoSidedVekuaOn_of_vekua` — **the coefficients (19)** [PSS17b, p. 14]: if `M`, `N` of class
  `C²` solve the Vekua system (4) `∂ₓ₀M − ∂ᵣN = ((2k + m − 1)/r) N`, `∂ₓ₀N + ∂ᵣM = 0`, then
  `A = ∂ₓ₀M − σN/r`, `B = ∂ₓ₀N/r`, `D = −∂ᵣ(N/r)/r` solve the overdetermined system (7)
  (`TwoSidedVekuaOn`); `vekua_coeff_eq` — `B = C` with `C = −∂ᵣM/r`, the second equation of (4);
* `vekuaPrimitive` — `−∫_c^r t G(x₀, t) dt + α(x₀)`, the shape of both primitives of the proof of
  [PSS17b, Theorem 6], `M = vekuaPrimitive B c α` and `N = r · vekuaPrimitive D c β`
  (`vekuaPrimitiveN`); `contDiffOn_vekuaPrimitive` — they are `C¹` on an open box with
  `∂ᵣM = −rB` and `∂ᵣ(N/r) = −rD`;
* `coordDeriv_zero_vekuaPrimitive_eq_integral`, `coordDeriv_zero_vekuaPrimitive_eq`,
  `coordDeriv_zero_vekuaPrimitiveN_eq_integral`, `coordDeriv_zero_vekuaPrimitiveN_eq` — the
  displays of `∂ₓ₀M` and `∂ₓ₀N` [PSS17b, p. 15], from the last two equations of (7);
  `vekuaPrimitive_vekua_residual` — the two displays
  `∂ₓ₀M − ∂ᵣN = ((2k + m − 1)/r) N + α′ − (2k + m)β + c² D(x₀, c)`,
  `∂ᵣM + ∂ₓ₀N = r (β′ − B(x₀, c))`; `vekuaPrimitive_vekua_iff` — `M`, `N` solve (4) exactly when
  `α′ − (2k + m)β = −c² D(x₀, c)` and `β′ = B(x₀, c)`;
  `exists_vekuaPrimitive_coeff` — such `α`, `β` exist on every open interval;
* `exists_vekua_primitive_of_twoSidedVekuaOn` — **the analytic content of [PSS17b, Theorem 6]**:
  for a `C¹` solution `(A, B, D)` of (7) on an open box `(p, q) × (u, v)`, `u > 0`, there are `C¹`
  solutions `M`, `N` of (4) with `∂ₓ₀N/r = B`, `−∂ᵣM/r = B`, `−∂ᵣ(N/r)/r = D` and
  `A − (∂ₓ₀M − σN/r)` constant;
* `exists_openPlaneBox_subset` — an open set of the half plane containing the rectangle
  `[a₁, b₁] × [a₂, b₂]` contains an open box around it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology intervalIntegral
open scoped ContDiff

namespace ClassicalAnalysis

variable {k m l : ℕ} {Ξ : Set (Fin 2 → ℝ)}

/-! ## Pointwise rules for `coordDeriv` -/

private theorem cd_add {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    coordDeriv i (fun s => f s + g s) t = coordDeriv i f t + coordDeriv i g t := by
  simp only [coordDeriv, fderiv_fun_add hf hg]
  rfl

private theorem cd_sub {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    coordDeriv i (fun s => f s - g s) t = coordDeriv i f t - coordDeriv i g t := by
  simp only [coordDeriv, fderiv_fun_sub hf hg]
  rfl

private theorem cd_neg {f : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (i : Fin 2) :
    coordDeriv i (fun s => -f s) t = -coordDeriv i f t := by
  simp [coordDeriv, fderiv_fun_neg]

private theorem cd_mul {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (i : Fin 2) :
    coordDeriv i (fun s => f s * g s) t = coordDeriv i f t * g t + f t * coordDeriv i g t := by
  simp only [coordDeriv, fderiv_fun_mul hf hg]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private theorem cd_coord (i j : Fin 2) (t : Fin 2 → ℝ) :
    coordDeriv i (fun s => s j) t = (Pi.single i 1 : Fin 2 → ℝ) j := by
  simp [coordDeriv, fderiv_apply]

private theorem dmul {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) : DifferentiableAt ℝ (fun s => f s * g s) t := hf.mul hg

private theorem dsub {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) : DifferentiableAt ℝ (fun s => f s - g s) t := hf.sub hg

private theorem dneg {f : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t) :
    DifferentiableAt ℝ (fun s => -f s) t := hf.neg

private theorem ddiv {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (hg0 : g t ≠ 0) :
    DifferentiableAt ℝ (fun s => f s / g s) t := by
  fun_prop (disch := exact hg0)

private theorem s01 : (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by
  simp

private theorem s10 : (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by
  simp

private theorem cd_div {f g : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ} (hf : DifferentiableAt ℝ f t)
    (hg : DifferentiableAt ℝ g t) (hg0 : g t ≠ 0) (i : Fin 2) :
    coordDeriv i (fun s => f s / g s) t =
      (coordDeriv i f t * g t - f t * coordDeriv i g t) / g t ^ 2 := by
  refine coordDeriv_eq_of_hasDerivAt i (ddiv hf hg hg0) ?_
  have h := (coordDeriv_hasDerivAt_update hf i).div (coordDeriv_hasDerivAt_update hg i)
    (by simpa [Function.update_eq_self] using hg0)
  convert h using 1
  simp [Function.update_eq_self]

private theorem differentiableAt_of_contDiffOn (hΞ : IsOpen Ξ) {g : (Fin 2 → ℝ) → ℝ}
    {n : WithTop ℕ∞} (hg : ContDiffOn ℝ n g Ξ) (hn : 1 ≤ n) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) :
    DifferentiableAt ℝ g t :=
  (hg.contDiffAt (hΞ.mem_nhds ht)).differentiableAt (one_pos.trans_le hn).ne'

/-- `∂ₓ₀(N/r) = ∂ₓ₀N/r` off `r = 0`. -/
theorem coordDeriv_zero_div_coord_one {N : (Fin 2 → ℝ) → ℝ} {t : Fin 2 → ℝ}
    (hN : DifferentiableAt ℝ N t) (ht : t 1 ≠ 0) :
    coordDeriv 0 (fun s => N s / s 1) t = coordDeriv 0 N t / t 1 := by
  rw [cd_div hN (differentiable_apply 1).differentiableAt ht, cd_coord]
  simp only [s01, mul_zero, sub_zero]
  field_simp

/-- The partial derivatives of a `C²` function are `C¹`. -/
theorem contDiffOn_coordDeriv_of_contDiffOn_two (hΞ : IsOpen Ξ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f Ξ) (i : Fin 2) : ContDiffOn ℝ 1 (coordDeriv i f) Ξ :=
  (hf.fderiv_of_isOpen hΞ (by norm_num)).clm_apply contDiffOn_const

/-- **Schwarz**: the partial derivatives of a `C²` function commute. -/
theorem coordDeriv_comm_of_contDiffOn_two (hΞ : IsOpen Ξ) {f : (Fin 2 → ℝ) → ℝ}
    (hf : ContDiffOn ℝ 2 f Ξ) {t : Fin 2 → ℝ} (ht : t ∈ Ξ) (i j : Fin 2) :
    coordDeriv i (coordDeriv j f) t = coordDeriv j (coordDeriv i f) t := by
  have hc : ContDiffAt ℝ 2 f t := hf.contDiffAt (hΞ.mem_nhds ht)
  have hd : DifferentiableAt ℝ (fun y => fderiv ℝ f y) t :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have key : ∀ a b : Fin 2, coordDeriv a (coordDeriv b f) t =
      fderiv ℝ (fderiv ℝ f) t (Pi.single a 1) (Pi.single b 1) := by
    intro a b
    change fderiv ℝ (fun y => fderiv ℝ f y (Pi.single b 1)) t (Pi.single a 1) = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [key, key]
  exact hc.isSymmSndFDerivAt (by simp) _ _

/-! ## The coefficients (19) -/

/-- **[PSS17b, p. 14]: `B = C` in (19)**: the second Vekua equation `∂ₓ₀N + ∂ᵣM = 0` gives
`∂ₓ₀N/r = −∂ᵣM/r`. -/
theorem vekua_coeff_eq {M N : (Fin 2 → ℝ) → ℝ}
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 N t + coordDeriv 1 M t = 0) :
    ∀ t ∈ Ξ, -(coordDeriv 1 M t / t 1) = coordDeriv 0 N t / t 1 := by
  intro t ht
  rw [show coordDeriv 1 M t = -coordDeriv 0 N t by linear_combination h₂ t ht]
  ring

/-- **[PSS17b, (19)], p. 14: the coefficients of `[(M + (x/r)N)Pₖ,ₗ](∂ₓ₀ − ∂ₓ)` solve (7).** For
`M`, `N` of class `C²` on an open `Ξ` of the half plane solving the Vekua system (4)
`∂ₓ₀M − ∂ᵣN = ((2k + m − 1)/r) N`, `∂ₓ₀N + ∂ᵣM = 0`, the functions
`A = ∂ₓ₀M − σN/r`, `B = ∂ₓ₀N/r`, `D = −∂ᵣ(N/r)/r`, `σ = (−1)ˡ(2l − m)`, solve the overdetermined
system (7). -/
theorem twoSidedVekuaOn_of_vekua (hΞ : IsOpen Ξ) (hpos : ∀ t ∈ Ξ, 0 < t 1)
    {M N : (Fin 2 → ℝ) → ℝ} (hM : ContDiffOn ℝ 2 M Ξ) (hN : ContDiffOn ℝ 2 N Ξ)
    (h₁ : ∀ t ∈ Ξ, coordDeriv 0 M t - coordDeriv 1 N t = (2 * k + m - 1) / t 1 * N t)
    (h₂ : ∀ t ∈ Ξ, coordDeriv 0 N t + coordDeriv 1 M t = 0) :
    TwoSidedVekuaOn k m l
      (fun t => coordDeriv 0 M t - (-1) ^ l * (2 * l - m : ℝ) * (N t / t 1))
      (fun t => coordDeriv 0 N t / t 1)
      (fun t => -(coordDeriv 1 (fun s => N s / s 1) t / t 1)) Ξ := by
  set n : (Fin 2 → ℝ) → ℝ := fun s => N s / s 1 with hn_def
  have hc1 : ContDiffOn ℝ 2 (fun s : Fin 2 → ℝ => s 1) Ξ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).contDiffOn
  have hn : ContDiffOn ℝ 2 n Ξ := by
    exact hN.div hc1 fun s hs => (hpos s hs).ne'
  have hn0 := contDiffOn_coordDeriv_of_contDiffOn_two hΞ hn 0
  have hn1 := contDiffOn_coordDeriv_of_contDiffOn_two hΞ hn 1
  have dc : ∀ t, DifferentiableAt ℝ (fun s : Fin 2 → ℝ => s 1) t := fun t =>
    (differentiable_apply 1).differentiableAt
  have hNn : EqOn N (fun s => s 1 * n s) Ξ := fun s hs => by
    simp only [hn_def]; field_simp [(hpos s hs).ne']
  -- `∂ₓ₀N = r ∂ₓ₀n`, `∂ᵣN = n + r ∂ᵣn`
  have F : ∀ t ∈ Ξ, coordDeriv 0 N t = t 1 * coordDeriv 0 n t ∧
      coordDeriv 1 N t = n t + t 1 * coordDeriv 1 n t := by
    intro t ht
    have hd := differentiableAt_of_contDiffOn hΞ hn (by norm_num) ht
    rw [coordDeriv_congr hΞ 0 hNn ht, coordDeriv_congr hΞ 1 hNn ht, cd_mul (dc t) hd,
      cd_mul (dc t) hd, cd_coord, cd_coord]
    simp
  -- the system (4) in terms of `n`
  have E1 : EqOn (coordDeriv 0 M)
      (fun s => s 1 * coordDeriv 1 n s + (2 * k + m : ℝ) * n s) Ξ := fun s hs => by
    have e := h₁ s hs
    rw [(F s hs).2, hNn hs] at e
    have h1 := (hpos s hs).ne'
    field_simp at e
    linear_combination e
  have E2 : EqOn (coordDeriv 1 M) (fun s => -(s 1 * coordDeriv 0 n s)) Ξ := fun s hs => by
    have e := h₂ s hs
    rw [(F s hs).1] at e
    linear_combination e
  have EA : EqOn (fun t => coordDeriv 0 M t - (-1) ^ l * (2 * l - m : ℝ) * (N t / t 1))
      (fun s => s 1 * coordDeriv 1 n s + ((2 * k + m : ℝ) - (-1) ^ l * (2 * l - m : ℝ)) * n s)
      Ξ := fun s hs => by
    simp only [E1 hs, hn_def]; ring
  have EB : EqOn (fun t => coordDeriv 0 N t / t 1) (coordDeriv 0 n) Ξ := fun s hs => by
    simp only [(F s hs).1]; field_simp [(hpos s hs).ne']
  -- Schwarz for `n` and for `M`
  have Sn : ∀ t ∈ Ξ, coordDeriv 0 (coordDeriv 1 n) t = coordDeriv 1 (coordDeriv 0 n) t :=
    fun t ht => coordDeriv_comm_of_contDiffOn_two hΞ hn ht 0 1
  have SM : ∀ t ∈ Ξ, coordDeriv 1 n t + t 1 * coordDeriv 1 (coordDeriv 1 n) t +
      (2 * k + m : ℝ) * coordDeriv 1 n t = -(t 1 * coordDeriv 0 (coordDeriv 0 n) t) := by
    intro t ht
    have h := coordDeriv_comm_of_contDiffOn_two hΞ hM ht 1 0
    have dn := differentiableAt_of_contDiffOn hΞ hn (by norm_num) ht
    have dn0 := differentiableAt_of_contDiffOn hΞ hn0 le_rfl ht
    have dn1 := differentiableAt_of_contDiffOn hΞ hn1 le_rfl ht
    rw [coordDeriv_congr hΞ 1 E1 ht, coordDeriv_congr hΞ 0 E2 ht,
      cd_add (dmul (dc t) dn1) (dmul (differentiableAt_const _) dn), cd_mul (dc t) dn1,
      coordDeriv_const_mul_apply _ _ dn, cd_coord] at h
    have h' : coordDeriv 0 (fun s => -(s 1 * coordDeriv 0 n s)) t =
        -(t 1 * coordDeriv 0 (coordDeriv 0 n) t) := by
      rw [cd_neg, cd_mul (dc t) dn0, cd_coord]
      simp
    rw [h'] at h
    simp only [Pi.single_eq_same] at h
    linear_combination h
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  all_goals
    have h1 := (hpos t ht).ne'
    have dn := differentiableAt_of_contDiffOn hΞ hn (by norm_num) ht
    have dn0 := differentiableAt_of_contDiffOn hΞ hn0 le_rfl ht
    have dn1 := differentiableAt_of_contDiffOn hΞ hn1 le_rfl ht
  · -- `∂ₓ₀A − r∂ᵣB = (κ − σ) B`
    have EBt : coordDeriv 0 N t / t 1 = coordDeriv 0 n t := EB ht
    rw [coordDeriv_congr hΞ 0 EA ht, coordDeriv_congr hΞ 1 EB ht, EBt,
      cd_add (dmul (dc t) dn1) (dmul (differentiableAt_const _) dn), cd_mul (dc t) dn1,
      coordDeriv_const_mul_apply _ _ dn, cd_coord, Sn t ht]
    simp only [s01, zero_mul, zero_add]
    ring
  · -- `∂ₓ₀B + (1/r)∂ᵣA = σ D`
    rw [coordDeriv_congr hΞ 0 EB ht, coordDeriv_congr hΞ 1 EA ht,
      cd_add (dmul (dc t) dn1) (dmul (differentiableAt_const _) dn), cd_mul (dc t) dn1,
      coordDeriv_const_mul_apply _ _ dn, cd_coord]
    simp only [Pi.single_eq_same]
    have e := SM t ht
    field_simp
    linear_combination e
  · -- `∂ₓ₀B − r∂ᵣD = (κ + 2) D`
    have hD : coordDeriv 1 (fun s => -(coordDeriv 1 n s / s 1)) t =
        -((coordDeriv 1 (coordDeriv 1 n) t * t 1 - coordDeriv 1 n t) / t 1 ^ 2) := by
      rw [cd_neg, cd_div dn1 (dc t) h1, cd_coord]
      simp
    rw [coordDeriv_congr hΞ 0 EB ht, hD]
    have e := SM t ht
    field_simp
    linear_combination e
  · -- `∂ₓ₀D + (1/r)∂ᵣB = 0`
    have hD : coordDeriv 0 (fun s => -(coordDeriv 1 n s / s 1)) t =
        -(coordDeriv 0 (coordDeriv 1 n) t / t 1) := by
      rw [cd_neg, cd_div dn1 (dc t) h1, cd_coord]
      simp
      field_simp
    rw [hD, coordDeriv_congr hΞ 1 EB ht, Sn t ht]
    field_simp
    ring

/-! ## The primitives of the proof of Theorem 6 -/

/-- **The open box** `(p, q) × (u, v)` of the plane. -/
def openPlaneBox (p q u v : ℝ) : Set (Fin 2 → ℝ) := {t | t 0 ∈ Ioo p q ∧ t 1 ∈ Ioo u v}

/-- The box `(p, q) × (u, v)` is open. -/
theorem isOpen_openPlaneBox (p q u v : ℝ) : IsOpen (openPlaneBox p q u v) :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))

/-- The box `(p, q) × (u, v)` is convex. -/
theorem convex_openPlaneBox (p q u v : ℝ) : Convex ℝ (openPlaneBox p q u v) := by
  intro x hx y hy a b ha hb hab
  exact ⟨by simpa using (convex_Ioo p q) hx.1 hy.1 ha hb hab,
    by simpa using (convex_Ioo u v) hx.2 hy.2 ha hb hab⟩

variable {p q u v c : ℝ}

private theorem mem_openPlaneBox_of_segment (hc : c ∈ Ioo u v) {t : Fin 2 → ℝ}
    (ht : t ∈ openPlaneBox p q u v) {s : ℝ} (hs : s ∈ uIcc c (t 1)) :
    ![t 0, s] ∈ openPlaneBox p q u v :=
  ⟨by simpa using ht.1, by simpa using (ordConnected_Ioo.uIcc_subset hc ht.2) hs⟩

private theorem mem_openPlaneBox_base (hc : c ∈ Ioo u v) {x : ℝ} (hx : x ∈ Ioo p q) :
    ![x, c] ∈ openPlaneBox p q u v :=
  ⟨by simpa using hx, by simpa using hc⟩

/-- **The primitive** `−∫_c^r t G(x₀, t) dt + α(x₀)` of the proof of [PSS17b, Theorem 6], p. 15:
`M = vekuaPrimitive B c α`. -/
def vekuaPrimitive (G : (Fin 2 → ℝ) → ℝ) (c : ℝ) (α : ℝ → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  -(∫ s in c..t 1, s * G ![t 0, s]) + α (t 0)

/-- **The primitive** `r (−∫_c^r t G(x₀, t) dt + β(x₀))` of the proof of [PSS17b, Theorem 6],
p. 15: `N = vekuaPrimitiveN D c β`. -/
def vekuaPrimitiveN (G : (Fin 2 → ℝ) → ℝ) (c : ℝ) (β : ℝ → ℝ) (t : Fin 2 → ℝ) : ℝ :=
  t 1 * vekuaPrimitive G c β t

private theorem vekuaPrimitive_eq (G : (Fin 2 → ℝ) → ℝ) (c : ℝ) (α : ℝ → ℝ) :
    vekuaPrimitive G c α = fun t => -vekuaIntegralA 1 c G t + α (t 0) := by
  funext t
  simp [vekuaPrimitive, vekuaIntegralA]

private theorem cd_comp_zero {α : ℝ → ℝ} {t : Fin 2 → ℝ} (hα : DifferentiableAt ℝ α (t 0)) :
    DifferentiableAt ℝ (fun s : Fin 2 → ℝ => α (s 0)) t ∧
      coordDeriv 0 (fun s : Fin 2 → ℝ => α (s 0)) t = deriv α (t 0) ∧
      coordDeriv 1 (fun s : Fin 2 → ℝ => α (s 0)) t = 0 := by
  have hd : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => α (s 0)) t :=
    hα.comp t (differentiable_apply 0).differentiableAt
  refine ⟨hd, coordDeriv_eq_of_hasDerivAt 0 hd ?_, coordDeriv_eq_of_hasDerivAt 1 hd ?_⟩
  · simpa only [Function.update_self] using hα.hasDerivAt
  · simpa [Function.update_apply] using hasDerivAt_const (t 1) (α (t 0))

private theorem continuousOn_coordDeriv' {V : Set (Fin 2 → ℝ)} (hV : IsOpen V)
    {G : (Fin 2 → ℝ) → ℝ} (hG : ContDiffOn ℝ 1 G V) (i : Fin 2) :
    ContinuousOn (coordDeriv i G) V :=
  (hG.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const

private theorem continuousOn_segment (hc : c ∈ Ioo u v) {G : (Fin 2 → ℝ) → ℝ}
    (hG : ContinuousOn G (openPlaneBox p q u v)) {t : Fin 2 → ℝ} (ht : t ∈ openPlaneBox p q u v) :
    ContinuousOn (fun s => G ![t 0, s]) (uIcc c (t 1)) :=
  hG.comp (by fun_prop) fun _ hs => mem_openPlaneBox_of_segment hc ht hs

/-- `M = −∫_c^r t G dt + α` is `C¹` on the box, with `∂ₓ₀M = −∫_c^r t ∂ₓ₀G dt + α′` and
`∂ᵣM = −rG`, for `G` of class `C¹` on the box and `α` of class `C¹` on `(p, q)`. -/
theorem contDiffOn_vekuaPrimitive (hc : c ∈ Ioo u v) {G : (Fin 2 → ℝ) → ℝ}
    (hG : ContDiffOn ℝ 1 G (openPlaneBox p q u v)) {α : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α (Ioo p q)) :
    ContDiffOn ℝ 1 (vekuaPrimitive G c α) (openPlaneBox p q u v) ∧
      (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 (vekuaPrimitive G c α) t =
        -(∫ s in c..t 1, s * coordDeriv 0 G ![t 0, s]) + deriv α (t 0)) ∧
      (∀ t ∈ openPlaneBox p q u v, coordDeriv 1 (vekuaPrimitive G c α) t = -(t 1 * G t)) := by
  have hU := isOpen_openPlaneBox p q u v
  obtain ⟨hI, hI0, hI1⟩ := contDiffOn_vekuaIntegralA (N := 1) (c := c) hU hG hU
    (fun t ht s hs => mem_openPlaneBox_of_segment hc ht hs)
  have hαc : ContDiffOn ℝ 1 (fun t : Fin 2 → ℝ => α (t 0)) (openPlaneBox p q u v) :=
    hα.comp ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).contDiff.contDiffOn)
      (fun t ht => ht.1)
  have hdα : ∀ t ∈ openPlaneBox p q u v, DifferentiableAt ℝ α (t 0) := fun t ht =>
    (hα.contDiffAt (isOpen_Ioo.mem_nhds ht.1)).differentiableAt one_ne_zero
  rw [vekuaPrimitive_eq]
  refine ⟨hI.neg.add hαc, fun t ht => ?_, fun t ht => ?_⟩
  · have hd := differentiableAt_of_contDiffOn hU hI le_rfl ht
    obtain ⟨hdc, h0, -⟩ := cd_comp_zero (hdα t ht)
    rw [cd_add (dneg hd) hdc, cd_neg, hI0 t ht, h0]
    simp
  · have hd := differentiableAt_of_contDiffOn hU hI le_rfl ht
    obtain ⟨hdc, -, h1⟩ := cd_comp_zero (hdα t ht)
    rw [cd_add (dneg hd) hdc, cd_neg, hI1 t ht, h1]
    simp

/-! ## The displays of the proof of Theorem 6 -/

section Displays

variable {B D : (Fin 2 → ℝ) → ℝ} (hu : 0 < u) (hc : c ∈ Ioo u v)
  (hB : ContDiffOn ℝ 1 B (openPlaneBox p q u v)) (hD : ContDiffOn ℝ 1 D (openPlaneBox p q u v))
  (h₃ : ∀ t ∈ openPlaneBox p q u v,
    coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * k + m + 2 : ℝ) * D t)
  (h₄ : ∀ t ∈ openPlaneBox p q u v, coordDeriv 0 D t + 1 / t 1 * coordDeriv 1 B t = 0)
include hc hB hD

omit hB hD in
private theorem hasDerivAt_segment {G : (Fin 2 → ℝ) → ℝ}
    (hG : ContDiffOn ℝ 1 G (openPlaneBox p q u v)) {t : Fin 2 → ℝ} (ht : t ∈ openPlaneBox p q u v)
    {s : ℝ} (hs : s ∈ uIcc c (t 1)) :
    HasDerivAt (fun y => G ![t 0, y]) (coordDeriv 1 G ![t 0, s]) s := by
  have h := hasDerivAt_line_one (differentiableAt_of_contDiffOn (isOpen_openPlaneBox p q u v) hG
    le_rfl (mem_openPlaneBox_of_segment hc ht hs))
  simpa using h

omit hD in
include h₃ in
/-- **[PSS17b, p. 15]**, the first line of the display of `∂ₓ₀M`: with the third equation of (7),
`∂ₓ₀M = −∫_c^r (t² ∂ₜD(x₀, t) + (2k + m + 2) t D(x₀, t)) dt + α′(x₀)`. -/
theorem coordDeriv_zero_vekuaPrimitive_eq_integral
    {α : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α (Ioo p q)) {t : Fin 2 → ℝ}
    (ht : t ∈ openPlaneBox p q u v) :
    coordDeriv 0 (vekuaPrimitive B c α) t =
      -(∫ s in c..t 1, (s ^ 2 * coordDeriv 1 D ![t 0, s] +
        (2 * k + m + 2 : ℝ) * (s * D ![t 0, s]))) + deriv α (t 0) := by
  rw [(contDiffOn_vekuaPrimitive hc hB hα).2.1 t ht]
  congr 2
  refine integral_congr fun s hs => ?_
  have e := h₃ _ (mem_openPlaneBox_of_segment hc ht hs)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at e ⊢
  linear_combination s * e

include h₃ in
/-- **[PSS17b, p. 15]**, the display of `∂ₓ₀M`, integrated by parts:
`∂ₓ₀M = −(2k + m) ∫_c^r t D(x₀, t) dt − [t² D(x₀, t)]_{t=c}^{t=r} + α′(x₀)`. -/
theorem coordDeriv_zero_vekuaPrimitive_eq
    {α : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α (Ioo p q)) {t : Fin 2 → ℝ}
    (ht : t ∈ openPlaneBox p q u v) :
    coordDeriv 0 (vekuaPrimitive B c α) t =
      -(2 * k + m : ℝ) * (∫ s in c..t 1, s * D ![t 0, s]) -
        (t 1 ^ 2 * D t - c ^ 2 * D ![t 0, c]) + deriv α (t 0) := by
  rw [coordDeriv_zero_vekuaPrimitive_eq_integral hc hB h₃ hα ht]
  have cD := continuousOn_segment hc hD.continuousOn ht
  have cD1 := continuousOn_segment hc
    (continuousOn_coordDeriv' (isOpen_openPlaneBox p q u v) hD 1) ht
  have ibp := integral_mul_deriv_eq_deriv_mul (a := c) (b := t 1)
    (u := fun s => s ^ 2) (u' := fun s => 2 * s) (v := fun s => D ![t 0, s])
    (v' := fun s => coordDeriv 1 D ![t 0, s])
    (fun s _ => by simpa using hasDerivAt_pow 2 s) (fun s hs => hasDerivAt_segment hc hD ht hs)
    ((by fun_prop : Continuous fun s : ℝ => 2 * s).intervalIntegrable _ _)
    cD1.intervalIntegrable
  have i1 : IntervalIntegrable (fun s => s ^ 2 * coordDeriv 1 D ![t 0, s])
      MeasureTheory.volume c (t 1) :=
    ((by fun_prop : Continuous fun s : ℝ => s ^ 2).continuousOn.mul cD1).intervalIntegrable
  have i2 : IntervalIntegrable (fun s => s * D ![t 0, s]) MeasureTheory.volume c (t 1) :=
    ((by fun_prop : Continuous fun s : ℝ => s).continuousOn.mul cD).intervalIntegrable
  have e2 : ∫ s in c..t 1, 2 * s * D ![t 0, s] = 2 * ∫ s in c..t 1, s * D ![t 0, s] := by
    rw [← integral_const_mul]; exact integral_congr fun s _ => by ring
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, ibp, e2, vec_zero_one]
  ring

omit hB in
include hu h₄ in
/-- **[PSS17b, p. 15]**, the display of `∂ₓ₀N`, first line: with the fourth equation of (7),
`∂ₓ₀N = r (∫_c^r ∂ₜB(x₀, t) dt + β′(x₀))`. -/
theorem coordDeriv_zero_vekuaPrimitiveN_eq_integral {β : ℝ → ℝ}
    (hβ : ContDiffOn ℝ 1 β (Ioo p q)) {t : Fin 2 → ℝ} (ht : t ∈ openPlaneBox p q u v) :
    coordDeriv 0 (vekuaPrimitiveN D c β) t =
      t 1 * ((∫ s in c..t 1, coordDeriv 1 B ![t 0, s]) + deriv β (t 0)) := by
  have hP := contDiffOn_vekuaPrimitive hc hD hβ
  have hd := differentiableAt_of_contDiffOn (isOpen_openPlaneBox p q u v) hP.1 le_rfl ht
  change coordDeriv 0 (fun s => s 1 * vekuaPrimitive D c β s) t = _
  rw [cd_mul (differentiable_apply 1).differentiableAt hd, cd_coord, hP.2.1 t ht]
  simp only [s01, zero_mul, zero_add]
  congr 2
  rw [← integral_neg]
  refine integral_congr fun s hs => ?_
  have hmem := mem_openPlaneBox_of_segment hc ht hs
  have e := h₄ _ hmem
  have hs0 : s ≠ 0 := (hu.trans hmem.2.1).ne'
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at e ⊢
  field_simp at e
  linear_combination -e

include hu h₄ in
/-- **[PSS17b, p. 15]**, the display of `∂ₓ₀N`:
`∂ₓ₀N = r ([B(x₀, t)]_{t=c}^{t=r} + β′(x₀))`. -/
theorem coordDeriv_zero_vekuaPrimitiveN_eq {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo p q))
    {t : Fin 2 → ℝ} (ht : t ∈ openPlaneBox p q u v) :
    coordDeriv 0 (vekuaPrimitiveN D c β) t =
      t 1 * ((B t - B ![t 0, c]) + deriv β (t 0)) := by
  rw [coordDeriv_zero_vekuaPrimitiveN_eq_integral hu hc hD h₄ hβ ht,
    integral_eq_sub_of_hasDerivAt (fun s hs => hasDerivAt_segment hc hB ht hs)
      (continuousOn_segment hc (continuousOn_coordDeriv' (isOpen_openPlaneBox p q u v) hB 1)
        ht).intervalIntegrable, vec_zero_one]

omit hB in
/-- `∂ᵣN = N/r − r² D`, i.e. `∂ᵣ(N/r) = −rD`. -/
private theorem coordDeriv_one_vekuaPrimitiveN {β : ℝ → ℝ} (hβ : ContDiffOn ℝ 1 β (Ioo p q))
    {t : Fin 2 → ℝ} (ht : t ∈ openPlaneBox p q u v) :
    coordDeriv 1 (vekuaPrimitiveN D c β) t =
      vekuaPrimitive D c β t - t 1 * (t 1 * D t) := by
  have hP := contDiffOn_vekuaPrimitive hc hD hβ
  have hd := differentiableAt_of_contDiffOn (isOpen_openPlaneBox p q u v) hP.1 le_rfl ht
  change coordDeriv 1 (fun s => s 1 * vekuaPrimitive D c β s) t = _
  rw [cd_mul (differentiable_apply 1).differentiableAt hd, cd_coord, hP.2.2 t ht]
  simp only [Pi.single_eq_same]
  ring

include hu h₃ h₄ in
/-- **[PSS17b, p. 15]: the Vekua residuals of `M`, `N`**:
`∂ₓ₀M − ∂ᵣN = ((2k + m − 1)/r) N + α′ − (2k + m)β + c² D(x₀, c)` and
`∂ᵣM + ∂ₓ₀N = r (β′ − B(x₀, c))`. -/
theorem vekuaPrimitive_vekua_residual {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α (Ioo p q))
    (hβ : ContDiffOn ℝ 1 β (Ioo p q)) {t : Fin 2 → ℝ} (ht : t ∈ openPlaneBox p q u v) :
    coordDeriv 0 (vekuaPrimitive B c α) t - coordDeriv 1 (vekuaPrimitiveN D c β) t =
        (2 * k + m - 1) / t 1 * vekuaPrimitiveN D c β t +
          (deriv α (t 0) - (2 * k + m) * β (t 0) + c ^ 2 * D ![t 0, c]) ∧
      coordDeriv 1 (vekuaPrimitive B c α) t + coordDeriv 0 (vekuaPrimitiveN D c β) t =
        t 1 * (deriv β (t 0) - B ![t 0, c]) := by
  have h1 : t 1 ≠ 0 := (hu.trans ht.2.1).ne'
  refine ⟨?_, ?_⟩
  · rw [coordDeriv_zero_vekuaPrimitive_eq hc hB hD h₃ hα ht,
      coordDeriv_one_vekuaPrimitiveN hc hD hβ ht]
    simp only [vekuaPrimitiveN, vekuaPrimitive]
    field_simp
    ring
  · rw [(contDiffOn_vekuaPrimitive hc hB hα).2.2 t ht,
      coordDeriv_zero_vekuaPrimitiveN_eq hu hc hB hD h₄ hβ ht]
    ring

include hu h₃ h₄ in
/-- **[PSS17b, p. 15]: `M`, `N` solve the Vekua system (4) if and only if**
`α′(x₀) − (2k + m)β(x₀) = −c² D(x₀, c)` and `β′(x₀) = B(x₀, c)`. -/
theorem vekuaPrimitive_vekua_iff {α β : ℝ → ℝ} (hα : ContDiffOn ℝ 1 α (Ioo p q))
    (hβ : ContDiffOn ℝ 1 β (Ioo p q)) :
    (∀ t ∈ openPlaneBox p q u v,
      coordDeriv 0 (vekuaPrimitive B c α) t - coordDeriv 1 (vekuaPrimitiveN D c β) t =
          (2 * k + m - 1) / t 1 * vekuaPrimitiveN D c β t ∧
        coordDeriv 0 (vekuaPrimitiveN D c β) t + coordDeriv 1 (vekuaPrimitive B c α) t = 0) ↔
      ∀ x ∈ Ioo p q, deriv α x - (2 * k + m) * β x = -(c ^ 2 * D ![x, c]) ∧
        deriv β x = B ![x, c] := by
  constructor
  · intro h x hx
    have ht := mem_openPlaneBox_base (p := p) (q := q) hc hx
    obtain ⟨r₁, r₂⟩ := vekuaPrimitive_vekua_residual (k := k) (m := m) hu hc hB hD h₃ h₄ hα hβ ht
    obtain ⟨e₁, e₂⟩ := h _ ht
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at r₁ r₂ e₁ e₂
    have hc0 : c ≠ 0 := (hu.trans hc.1).ne'
    refine ⟨by linear_combination e₁ - r₁, ?_⟩
    have : c * (deriv β x - B ![x, c]) = 0 := by linear_combination e₂ - r₂
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hc0
    · linarith
  · intro h t ht
    obtain ⟨r₁, r₂⟩ := vekuaPrimitive_vekua_residual (k := k) (m := m) hu hc hB hD h₃ h₄ hα hβ ht
    obtain ⟨e₁, e₂⟩ := h _ ht.1
    refine ⟨by rw [r₁]; linear_combination e₁, by linear_combination r₂ + t 1 * e₂⟩

end Displays

/-- A primitive `x ↦ ∫_{x₁}^x h` of a continuous `h` on `(p, q)` is `C¹` there with derivative
`h`. -/
private theorem prim_facts {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo p q) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Ioo p q)) :
    ContDiffOn ℝ 1 (fun x => ∫ y in x₁..x, h y) (Ioo p q) ∧
      ∀ x ∈ Ioo p q, HasDerivAt (fun x => ∫ y in x₁..x, h y) (h x) x := by
  have hd : ∀ x ∈ Ioo p q, HasDerivAt (fun x => ∫ y in x₁..x, h y) (h x) x := fun x hx =>
    integral_hasDerivAt_right ((hh.mono (ordConnected_Ioo.uIcc_subset hx₁ hx)).intervalIntegrable)
      (hh.stronglyMeasurableAtFilter isOpen_Ioo x hx) (hh.continuousAt (isOpen_Ioo.mem_nhds hx))
  refine ⟨?_, hd⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,
    fun h0 => by simp at h0, contDiffOn_zero.2 ?_⟩
  exact hh.congr fun x hx => (hd x hx).deriv

/-- **[PSS17b, p. 15]: the system for `α`, `β` is solvable**: on `(p, q)` there are `C¹`
functions with `α′ − (2k + m)β = −c² D(x₀, c)` and `β′ = B(x₀, c)`. -/
theorem exists_vekuaPrimitive_coeff {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo p q) (hc : c ∈ Ioo u v)
    {B D : (Fin 2 → ℝ) → ℝ} (hB : ContinuousOn B (openPlaneBox p q u v))
    (hD : ContinuousOn D (openPlaneBox p q u v)) :
    ∃ α β : ℝ → ℝ, ContDiffOn ℝ 1 α (Ioo p q) ∧ ContDiffOn ℝ 1 β (Ioo p q) ∧
      ∀ x ∈ Ioo p q, deriv α x - (2 * k + m) * β x = -(c ^ 2 * D ![x, c]) ∧
        deriv β x = B ![x, c] := by
  have hline : ∀ {G : (Fin 2 → ℝ) → ℝ}, ContinuousOn G (openPlaneBox p q u v) →
      ContinuousOn (fun x => G ![x, c]) (Ioo p q) := fun hG =>
    hG.comp (by fun_prop) fun x hx => mem_openPlaneBox_base hc hx
  obtain ⟨hβ, hβ'⟩ := prim_facts hx₁ (hline hB)
  obtain ⟨hα, hα'⟩ := prim_facts hx₁ (h := fun x => (2 * k + m : ℝ) * (∫ y in x₁..x, B ![y, c]) -
    c ^ 2 * D ![x, c]) ((continuousOn_const.mul hβ.continuousOn).sub
      (continuousOn_const.mul (hline hD)))
  refine ⟨_, _, hα, hβ, fun x hx => ⟨?_, (hβ' x hx).deriv⟩⟩
  rw [(hα' x hx).deriv]
  ring

/-- **The analytic content of [PSS17b, Theorem 6], p. 15.** On an open box `(p, q) × (u, v)`,
`u > 0`, let `A`, `B`, `D` be `C¹` solutions of the system (7). Then there are `C¹` solutions
`M`, `N` of the Vekua system (4) with, in the notation (19), `∂ₓ₀N/r = B`, `−∂ᵣM/r = B`,
`−∂ᵣ(N/r)/r = D`, and `A − (∂ₓ₀M − σN/r)` constant, `σ = (−1)ˡ(2l − m)`. -/
theorem exists_vekua_primitive_of_twoSidedVekuaOn (hu : 0 < u) (hc : c ∈ Ioo u v) {x₁ : ℝ}
    (hx₁ : x₁ ∈ Ioo p q) {A B D : (Fin 2 → ℝ) → ℝ} (hA : ContDiffOn ℝ 1 A (openPlaneBox p q u v))
    (hB : ContDiffOn ℝ 1 B (openPlaneBox p q u v)) (hD : ContDiffOn ℝ 1 D (openPlaneBox p q u v))
    (h : TwoSidedVekuaOn k m l A B D (openPlaneBox p q u v)) :
    ∃ M N : (Fin 2 → ℝ) → ℝ, ContDiffOn ℝ 1 M (openPlaneBox p q u v) ∧
      ContDiffOn ℝ 1 N (openPlaneBox p q u v) ∧
      (∀ t ∈ openPlaneBox p q u v, coordDeriv 0 M t - coordDeriv 1 N t = (2 * k + m - 1) / t 1 * N t ∧
        coordDeriv 0 N t + coordDeriv 1 M t = 0) ∧
      ∃ c₀ : ℝ, ∀ t ∈ openPlaneBox p q u v,
        A t - (coordDeriv 0 M t - (-1) ^ l * (2 * l - m : ℝ) * (N t / t 1)) = c₀ ∧
        coordDeriv 0 N t / t 1 = B t ∧ -(coordDeriv 1 M t / t 1) = B t ∧
        -(coordDeriv 1 (fun s => N s / s 1) t / t 1) = D t := by
  have hU := isOpen_openPlaneBox p q u v
  have h₃ : ∀ t ∈ openPlaneBox p q u v,
      coordDeriv 0 B t - t 1 * coordDeriv 1 D t = (2 * k + m + 2 : ℝ) * D t := h.eq₃
  have h₄ := h.eq₄
  obtain ⟨α, β, hα, hβ, hαβ⟩ := exists_vekuaPrimitive_coeff (k := k) (m := m) hx₁ hc
    hB.continuousOn hD.continuousOn
  have hV := (vekuaPrimitive_vekua_iff hu hc hB hD h₃ h₄ hα hβ).2 hαβ
  have hPM := contDiffOn_vekuaPrimitive hc hB hα
  have hPD := contDiffOn_vekuaPrimitive hc hD hβ
  have hc1 : ContDiffOn ℝ 1 (fun s : Fin 2 → ℝ => s 1) (openPlaneBox p q u v) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).contDiff).contDiffOn
  have hPN : ContDiffOn ℝ 1 (vekuaPrimitiveN D c β) (openPlaneBox p q u v) := hc1.mul hPD.1
  -- `N/r = −∫ tD + β` on the box
  have hNr : EqOn (fun s => vekuaPrimitiveN D c β s / s 1) (vekuaPrimitive D c β)
      (openPlaneBox p q u v) := fun s hs => by
    have := (hu.trans hs.2.1).ne'
    simp only [vekuaPrimitiveN]; field_simp
  -- the function `A − (κ − σ)(N/r) + r² D`, constant on the box
  obtain ⟨E, hE⟩ : ∃ E : (Fin 2 → ℝ) → ℝ, E = fun t => A t -
      (((2 * k + m : ℝ) - (-1) ^ l * (2 * l - m : ℝ)) * vekuaPrimitive D c β t -
        t 1 * (t 1 * D t)) := ⟨_, rfl⟩
  have hEc : ContDiffOn ℝ 1 E (openPlaneBox p q u v) := by
    rw [hE]; exact hA.sub ((contDiffOn_const.mul hPD.1).sub (hc1.mul (hc1.mul hD)))
  have hE0 : ∀ t ∈ openPlaneBox p q u v, coordDeriv 0 E t = 0 ∧ coordDeriv 1 E t = 0 := by
    intro t ht
    have h1 : t 1 ≠ 0 := (hu.trans ht.2.1).ne'
    have dA := differentiableAt_of_contDiffOn hU hA le_rfl ht
    have dD := differentiableAt_of_contDiffOn hU hD le_rfl ht
    have dR := differentiableAt_of_contDiffOn hU hPD.1 le_rfl ht
    have dc : DifferentiableAt ℝ (fun s : Fin 2 → ℝ => s 1) t :=
      (differentiable_apply 1).differentiableAt
    have key : ∀ i : Fin 2, coordDeriv i E t = coordDeriv i A t -
        (((2 * k + m : ℝ) - (-1) ^ l * (2 * l - m : ℝ)) * coordDeriv i (vekuaPrimitive D c β) t -
          ((Pi.single i 1 : Fin 2 → ℝ) 1 * (t 1 * D t) +
            t 1 * ((Pi.single i 1 : Fin 2 → ℝ) 1 * D t + t 1 * coordDeriv i D t))) := by
      intro i
      rw [hE, cd_sub dA (dsub (dmul (differentiableAt_const _) dR) (dmul dc (dmul dc dD))),
        cd_sub (dmul (differentiableAt_const _) dR) (dmul dc (dmul dc dD)),
        coordDeriv_const_mul_apply _ _ dR, cd_mul dc (dmul dc dD), cd_mul dc dD, cd_coord]
    -- `∂ₓ₀(N/r) = B` on the box
    have hR0 : coordDeriv 0 (vekuaPrimitive D c β) t = B t := by
      have e := coordDeriv_zero_vekuaPrimitiveN_eq hu hc hB hD h₄ hβ ht
      have e' : coordDeriv 0 (vekuaPrimitiveN D c β) t = t 1 * coordDeriv 0
          (vekuaPrimitive D c β) t := by
        change coordDeriv 0 (fun s => s 1 * vekuaPrimitive D c β s) t = _
        rw [cd_mul dc dR, cd_coord]; simp
      rw [e', (hαβ _ ht.1).2] at e
      have : t 1 * (coordDeriv 0 (vekuaPrimitive D c β) t - B t) = 0 := by
        linear_combination e
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 h1
      · linarith
    refine ⟨?_, ?_⟩
    · rw [key, hR0]
      have e₁ := h.eq₁ t ht
      have e₄ := h.eq₄ t ht
      simp only [s01, zero_mul, zero_add]
      field_simp at e₄
      linear_combination e₁ + t 1 * e₄
    · rw [key, hPD.2.2 t ht]
      have e₂ := h.eq₂ t ht
      have e₃ := h.eq₃ t ht
      simp only [Pi.single_eq_same]
      field_simp at e₂
      linear_combination e₂ - t 1 * e₃
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, ∀ t ∈ openPlaneBox p q u v, E t = c₀ := by
    refine hU.exists_is_const_of_fderiv_eq_zero (convex_openPlaneBox p q u v).isPreconnected
      (fun t ht => (differentiableAt_of_contDiffOn hU hEc le_rfl ht).differentiableWithinAt)
      fun t ht => ?_
    obtain ⟨h0, h1⟩ := hE0 t ht
    refine ContinuousLinearMap.ext fun w => ?_
    have hw : w = w 0 • (Pi.single 0 1 : Fin 2 → ℝ) + w 1 • Pi.single 1 1 := by
      funext i; fin_cases i <;> simp
    rw [hw, map_add, map_smul, map_smul]
    simp only [coordDeriv] at h0 h1
    simp [h0, h1]
  refine ⟨vekuaPrimitive B c α, vekuaPrimitiveN D c β, hPM.1, hPN, fun t ht => ?_, c₀,
    fun t ht => ?_⟩
  · obtain ⟨e₁, e₂⟩ := hV t ht
    exact ⟨e₁, by linear_combination e₂⟩
  · have h1 : t 1 ≠ 0 := (hu.trans ht.2.1).ne'
    have hαt := (hαβ _ ht.1).1
    have hβt := (hαβ _ ht.1).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · have e := hc₀ t ht
      simp only [hE] at e
      have hNrt : vekuaPrimitiveN D c β t / t 1 = vekuaPrimitive D c β t := hNr ht
      rw [← e, coordDeriv_zero_vekuaPrimitive_eq hc hB hD h₃ hα ht, hNrt]
      simp only [vekuaPrimitive]
      linear_combination -hαt
    · rw [coordDeriv_zero_vekuaPrimitiveN_eq hu hc hB hD h₄ hβ ht, hβt]
      field_simp
      ring
    · rw [hPM.2.2 t ht]; field_simp
    · rw [coordDeriv_congr hU 1 hNr ht, hPD.2.2 t ht]; field_simp

/-- **An open set containing a closed rectangle contains an open box around it**: if
`[a₁, b₁] × [a₂, b₂] ⊆ W`, `W` open, then `(a₁ − ε, b₁ + ε) × (a₂ − ε, b₂ + ε) ⊆ W` for some
`ε > 0`. -/
theorem exists_openPlaneBox_subset {W : Set (Fin 2 → ℝ)} (hW : IsOpen W) {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (hsub : {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} ⊆ W) :
    ∃ ε > 0, openPlaneBox (a₁ - ε) (b₁ + ε) (a₂ - ε) (b₂ + ε) ⊆ W := by
  have hK : {t : Fin 2 → ℝ | t 0 ∈ Icc a₁ b₁ ∧ t 1 ∈ Icc a₂ b₂} = Icc ![a₁, a₂] ![b₁, b₂] := by
    ext t
    simp only [mem_ofPred_eq, mem_Icc, Pi.le_def, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    tauto
  obtain ⟨δ, hδ, hδW⟩ :=
    (isCompact_Icc (a := ![a₁, a₂]) (b := ![b₁, b₂])).exists_thickening_subset_open
    hW (hK ▸ hsub)
  have clamp : ∀ {a b x : ℝ}, a ≤ b → x ∈ Ioo (a - δ / 2) (b + δ / 2) →
      max a (min b x) ∈ Icc a b ∧ dist x (max a (min b x)) < δ := by
    intro a b x hab hx
    refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    obtain ⟨hx1, hx2⟩ := hx
    constructor <;> simp only [max_def, min_def] <;> split_ifs <;> linarith
  refine ⟨δ / 2, half_pos hδ, fun t ht => hδW ?_⟩
  obtain ⟨c₁, d₁⟩ := clamp h₁ ht.1
  obtain ⟨c₂, d₂⟩ := clamp h₂ ht.2
  refine Metric.mem_thickening_iff.2 ⟨![max a₁ (min b₁ (t 0)), max a₂ (min b₂ (t 1))], ?_, ?_⟩
  · rw [← hK]; exact ⟨by simpa using c₁, by simpa using c₂⟩
  · rw [dist_pi_lt_iff hδ, Fin.forall_fin_two]
    exact ⟨by simpa using d₁, by simpa using d₂⟩

end ClassicalAnalysis
