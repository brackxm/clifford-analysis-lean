/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.TeodorescuComponents

/-!
# The Hermitean Teodorescu operators at the blade level

[BDeSLES09, §4, p. 10]. On `ℝ^{2n} ≅ ℂⁿ` (dimension `n + n`, `xⱼ = Fin.castAdd n j`,
`yⱼ = Fin.natAdd n j`) the Hermitean Teodorescu operators are
`𝒯^{(1)}[u] = c(−T − iT|)[u] = Σⱼ 𝔣ⱼ 𝒯⁽¹⁾ⱼ[u]` and `𝒯^{(2)}[u] = c(T − iT|)[u] = Σⱼ 𝔣ⱼ† 𝒯⁽²⁾ⱼ[u]`, with
the scalar components

`𝒯⁽¹⁾ⱼ = −2c(T_{xⱼ} + i T_{yⱼ})`, `𝒯⁽²⁾ⱼ = −2c(T_{xⱼ} − i T_{yⱼ})`

of the Euclidean Teodorescu components `T_α[u](X) = −∫_Ω E_α(Y − X) u(Y) dV(Y)`
(`teodorescuComp`), for `u` with values in any complex Banach space and any constant `c` (the
paper's `(−1)^{n(n+1)/2}(2i)ⁿ`). The dot and wedge products of the Hermitean Dirac operators with
them act on the vector parts, `∂_Z · Σⱼ 𝔣ⱼ Gⱼ = Σₖⱼ (𝔣ₖ† · 𝔣ⱼ) ∂_{zₖ}Gⱼ = ½ Σⱼ ∂_{zⱼ}Gⱼ` and
`∂_Z ∧ Σⱼ 𝔣ⱼ Gⱼ = Σₖⱼ (𝔣ₖ† ∧ 𝔣ⱼ) ∂_{zₖ}Gⱼ`, and are stated on the components:

* `sum_dz_hermTeodComp₁` — `∂_Z · 𝒯^{(1)}[u] = (c/2) u`;
* `tendsto_hermTeodComp₁` — `∂_{zₖ}𝒯⁽¹⁾ⱼ[u] = (c/n) δⱼₖ u + Pv ∫_Ω c ∂_{zₖ}𝓔ⱼ(X − Y) u(Y) dV(Y)`, the
  coefficient of `𝔣ₖ† ∧ 𝔣ⱼ` in `∂_Z ∧ 𝒯^{(1)}[u]`, `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})` the coefficient of
  `𝔣ⱼ` in `𝓔`;
* `dzbar_hermTeodComp₁_comm` — `∂_{z̄ₖ}𝒯⁽¹⁾ⱼ = ∂_{z̄ⱼ}𝒯⁽¹⁾ₖ`, i.e. `∂_{Z†} ∧ 𝒯^{(1)}[u] = 0`;
* the same for `𝒯^{(2)}` with `∂_{Z†}`, `𝓔†ⱼ = −2(E_{xⱼ} − iE_{yⱼ})` and `∂_Z ∧ 𝒯^{(2)}[u] = 0`.

They are read off `∂_β T_α = ∂_α T_β` (`fderiv_teodorescuComp_comm`), `−Σ_α ∂_αT_α = u`
(`neg_sum_fderiv_teodorescuComp`) and the principal values of `∂_β T_α`
(`differentiableAt_teodorescuComp_and_tendsto`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set

namespace ClassicalAnalysis

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "𝕏" => EuclideanPoint (n + n)

variable (n) in
/-- **`𝒯⁽¹⁾ⱼ[u] = −2c(T_{xⱼ}[u] + i T_{yⱼ}[u])`**, the coefficient of `𝔣ⱼ` in `𝒯^{(1)}[u]`. -/
def hermTeodComp₁ (c : ℂ) (Ω : Set 𝕏) (j : Fin n) (u : 𝕏 → F) (x : 𝕏) : F :=
  (-2 * c) • (teodorescuComp (n + n) Ω (Fin.castAdd n j) u x +
    Complex.I • teodorescuComp (n + n) Ω (Fin.natAdd n j) u x)

variable (n) in
/-- **`𝒯⁽²⁾ⱼ[u] = −2c(T_{xⱼ}[u] − i T_{yⱼ}[u])`**, the coefficient of `𝔣ⱼ†` in `𝒯^{(2)}[u]`. -/
def hermTeodComp₂ (c : ℂ) (Ω : Set 𝕏) (j : Fin n) (u : 𝕏 → F) (x : 𝕏) : F :=
  (-2 * c) • (teodorescuComp (n + n) Ω (Fin.castAdd n j) u x -
    Complex.I • teodorescuComp (n + n) Ω (Fin.natAdd n j) u x)

variable (n) in
/-- `∂_{zₖ}G = ½(∂_{xₖ} − i∂_{yₖ})G`. -/
def dzComp (G : 𝕏 → F) (x : 𝕏) (k : Fin n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ G x (Pi.single (Fin.castAdd n k) 1) -
    Complex.I • fderiv ℝ G x (Pi.single (Fin.natAdd n k) 1))

variable (n) in
/-- `∂_{z̄ₖ}G = ½(∂_{xₖ} + i∂_{yₖ})G`. -/
def dzbarComp (G : 𝕏 → F) (x : 𝕏) (k : Fin n) : F :=
  (1 / 2 : ℂ) • (fderiv ℝ G x (Pi.single (Fin.castAdd n k) 1) +
    Complex.I • fderiv ℝ G x (Pi.single (Fin.natAdd n k) 1))

variable (n) in
/-- **`∂_{zₖ}𝓔ⱼ`**, `𝓔ⱼ = −2(E_{xⱼ} + iE_{yⱼ})`, through `∂_βE_α = fundamentalSolutionCompDeriv α β`. -/
def hermKernelCompDeriv (j k : Fin n) (z : 𝕏) : ℂ :=
  -((fundamentalSolutionCompDeriv (n + n) (Fin.castAdd n j) (Fin.castAdd n k) z : ℂ) +
    Complex.I * fundamentalSolutionCompDeriv (n + n) (Fin.natAdd n j) (Fin.castAdd n k) z +
    (-Complex.I) * fundamentalSolutionCompDeriv (n + n) (Fin.castAdd n j) (Fin.natAdd n k) z +
    fundamentalSolutionCompDeriv (n + n) (Fin.natAdd n j) (Fin.natAdd n k) z)

variable (n) in
/-- **`∂_{z̄ₖ}𝓔†ⱼ`**, `𝓔†ⱼ = −2(E_{xⱼ} − iE_{yⱼ})`. -/
def hermKernelDaggerCompDeriv (j k : Fin n) (z : 𝕏) : ℂ :=
  -((fundamentalSolutionCompDeriv (n + n) (Fin.castAdd n j) (Fin.castAdd n k) z : ℂ) +
    (-Complex.I) * fundamentalSolutionCompDeriv (n + n) (Fin.natAdd n j) (Fin.castAdd n k) z +
    Complex.I * fundamentalSolutionCompDeriv (n + n) (Fin.castAdd n j) (Fin.natAdd n k) z +
    fundamentalSolutionCompDeriv (n + n) (Fin.natAdd n j) (Fin.natAdd n k) z)

section Spec

variable {Ω : Set (EuclideanPoint (n + n))} {u : EuclideanPoint (n + n) → F} {x : EuclideanPoint (n + n)}

/-- The partial derivatives `∂_βT_α[u](x)`. -/
abbrev pT (Ω : Set 𝕏) (u : 𝕏 → F) (x : 𝕏) (α β : Fin (n + n)) : F :=
  fderiv ℝ (teodorescuComp (n + n) Ω α u) x (Pi.single β 1)

private theorem hasFDerivAt_hermTeodComp (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c w : ℂ) (j : Fin n) :
    HasFDerivAt (fun x => (-2 * c) • (teodorescuComp (n + n) Ω (Fin.castAdd n j) u x +
        w • teodorescuComp (n + n) Ω (Fin.natAdd n j) u x))
      ((-2 * c) • (fderiv ℝ (teodorescuComp (n + n) Ω (Fin.castAdd n j) u) x +
        w • fderiv ℝ (teodorescuComp (n + n) Ω (Fin.natAdd n j) u) x)) x := by
  have h₁ := (differentiableAt_teodorescuComp_and_tendsto (by omega) hΩ hu hui hx
    (Fin.castAdd n j)).2.1.hasFDerivAt
  have h₂ := (differentiableAt_teodorescuComp_and_tendsto (by omega) hΩ hu hui hx
    (Fin.natAdd n j)).2.1.hasFDerivAt
  exact (h₁.add (h₂.const_smul w)).const_smul (-2 * c)

private theorem fderiv_hermTeodComp₁ (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) (j : Fin n) (β : Fin (n + n)) :
    fderiv ℝ (hermTeodComp₁ n c Ω j u) x (Pi.single β 1) =
      (-2 * c) • (pT Ω u x (Fin.castAdd n j) β + Complex.I • pT Ω u x (Fin.natAdd n j) β) := by
  have e : hermTeodComp₁ n c Ω j u = fun x => (-2 * c) • (teodorescuComp (n + n) Ω
      (Fin.castAdd n j) u x + Complex.I • teodorescuComp (n + n) Ω (Fin.natAdd n j) u x) := rfl
  rw [e, (hasFDerivAt_hermTeodComp hn hΩ hu hui hx c Complex.I j).fderiv]
  rfl

private theorem fderiv_hermTeodComp₂ (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) (j : Fin n) (β : Fin (n + n)) :
    fderiv ℝ (hermTeodComp₂ n c Ω j u) x (Pi.single β 1) =
      (-2 * c) • (pT Ω u x (Fin.castAdd n j) β - Complex.I • pT Ω u x (Fin.natAdd n j) β) := by
  have e : hermTeodComp₂ n c Ω j u = fun x => (-2 * c) • (teodorescuComp (n + n) Ω
      (Fin.castAdd n j) u x + (-Complex.I) • teodorescuComp (n + n) Ω (Fin.natAdd n j) u x) := by
    funext x; simp only [hermTeodComp₂, neg_smul, sub_eq_add_neg]
  rw [e, (hasFDerivAt_hermTeodComp hn hΩ hu hui hx c (-Complex.I) j).fderiv]
  simp [sub_eq_add_neg]

private theorem pT_comm (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω) (hui : IntegrableOn u Ω)
    (hx : x ∈ Ω) (α β : Fin (n + n)) : pT Ω u x α β = pT Ω u x β α :=
  fderiv_teodorescuComp_comm (by omega) hΩ hu hui hx α β

private theorem sum_pT_self (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) :
    ∑ j : Fin n, (pT Ω u x (Fin.castAdd n j) (Fin.castAdd n j) +
      pT Ω u x (Fin.natAdd n j) (Fin.natAdd n j)) = -u x := by
  have h := neg_sum_fderiv_teodorescuComp (by omega) hΩ hu hui hx
  rw [Fin.sum_univ_add] at h
  rw [Finset.sum_add_distrib, ← h, neg_neg]

/-- **[BDeSLES09, §4, p. 10]**: `∂_Z · 𝒯^{(1)}[u] = (c/2) u` in `Ω`, i.e.
`½ Σⱼ ∂_{zⱼ}𝒯⁽¹⁾ⱼ[u] = (c/2) u` (`𝔣ₖ† · 𝔣ⱼ = ½δₖⱼ`). -/
theorem sum_dz_hermTeodComp₁ (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) :
    ∑ j, (1 / 2 : ℂ) • dzComp n (hermTeodComp₁ n c Ω j u) x j = (c / 2) • u x := by
  have e : ∀ j, (1 / 2 : ℂ) • dzComp n (hermTeodComp₁ n c Ω j u) x j = (-(c / 2)) •
      (pT Ω u x (Fin.castAdd n j) (Fin.castAdd n j) + pT Ω u x (Fin.natAdd n j) (Fin.natAdd n j)) :=
    fun j => by
      simp only [dzComp, fderiv_hermTeodComp₁ hn hΩ hu hui hx]
      rw [pT_comm hn hΩ hu hui hx (Fin.natAdd n j) (Fin.castAdd n j)]
      match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum, sum_pT_self hn hΩ hu hui hx]
  module

/-- **[BDeSLES09, §4, p. 10]**: `∂_{Z†} · 𝒯^{(2)}[u] = (c/2) u` in `Ω`. -/
theorem sum_dzbar_hermTeodComp₂ (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) :
    ∑ j, (1 / 2 : ℂ) • dzbarComp n (hermTeodComp₂ n c Ω j u) x j = (c / 2) • u x := by
  have e : ∀ j, (1 / 2 : ℂ) • dzbarComp n (hermTeodComp₂ n c Ω j u) x j = (-(c / 2)) •
      (pT Ω u x (Fin.castAdd n j) (Fin.castAdd n j) + pT Ω u x (Fin.natAdd n j) (Fin.natAdd n j)) :=
    fun j => by
      simp only [dzbarComp, fderiv_hermTeodComp₂ hn hΩ hu hui hx]
      rw [pT_comm hn hΩ hu hui hx (Fin.natAdd n j) (Fin.castAdd n j)]
      match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.smul_sum, sum_pT_self hn hΩ hu hui hx]
  module

/-- **[BDeSLES09, §4, p. 10]**: `∂_{Z†} ∧ 𝒯^{(1)}[u] = 0`: `∂_{z̄ₖ}𝒯⁽¹⁾ⱼ = ∂_{z̄ⱼ}𝒯⁽¹⁾ₖ`. -/
theorem dzbar_hermTeodComp₁_comm (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) (j k : Fin n) :
    dzbarComp n (hermTeodComp₁ n c Ω j u) x k = dzbarComp n (hermTeodComp₁ n c Ω k u) x j := by
  simp only [dzbarComp, fderiv_hermTeodComp₁ hn hΩ hu hui hx]
  rw [pT_comm hn hΩ hu hui hx (Fin.castAdd n j) (Fin.castAdd n k),
    pT_comm hn hΩ hu hui hx (Fin.natAdd n j) (Fin.natAdd n k),
    pT_comm hn hΩ hu hui hx (Fin.castAdd n j) (Fin.natAdd n k),
    pT_comm hn hΩ hu hui hx (Fin.natAdd n j) (Fin.castAdd n k)]
  module

/-- **[BDeSLES09, §4, p. 10]**: `∂_Z ∧ 𝒯^{(2)}[u] = 0`: `∂_{zₖ}𝒯⁽²⁾ⱼ = ∂_{zⱼ}𝒯⁽²⁾ₖ`. -/
theorem dz_hermTeodComp₂_comm (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) (j k : Fin n) :
    dzComp n (hermTeodComp₂ n c Ω j u) x k = dzComp n (hermTeodComp₂ n c Ω k u) x j := by
  simp only [dzComp, fderiv_hermTeodComp₂ hn hΩ hu hui hx]
  rw [pT_comm hn hΩ hu hui hx (Fin.castAdd n j) (Fin.castAdd n k),
    pT_comm hn hΩ hu hui hx (Fin.natAdd n j) (Fin.natAdd n k),
    pT_comm hn hΩ hu hui hx (Fin.castAdd n j) (Fin.natAdd n k),
    pT_comm hn hΩ hu hui hx (Fin.natAdd n j) (Fin.castAdd n k)]
  module


private theorem tendsto_pv_pT (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (α β : Fin (n + n)) :
    Tendsto (fun ε => ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        fundamentalSolutionCompDeriv (n + n) α β (x - y) • u y) (𝓝[>] 0)
      (𝓝 (pT Ω u x α β + (if α = β then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x)) :=
  (differentiableAt_teodorescuComp_and_tendsto (by omega) hΩ hu hui hx α).2.2 β

omit [CompleteSpace F] in
private theorem integral_complex_kernel_smul (hn : 0 < n) (hΩ : IsOpen Ω) (hui : IntegrableOn u Ω)
    {ε : ℝ} (hε : 0 < ε) (a b d q : Fin (n + n)) (s t : ℂ) :
    ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        (-((fundamentalSolutionCompDeriv (n + n) a b (x - y) : ℂ) +
          s * fundamentalSolutionCompDeriv (n + n) d b (x - y) +
          t * fundamentalSolutionCompDeriv (n + n) a q (x - y) +
          fundamentalSolutionCompDeriv (n + n) d q (x - y))) • u y =
      -((∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
          fundamentalSolutionCompDeriv (n + n) a b (x - y) • u y) +
        s • (∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
          fundamentalSolutionCompDeriv (n + n) d b (x - y) • u y) +
        t • (∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
          fundamentalSolutionCompDeriv (n + n) a q (x - y) • u y) +
        ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
          fundamentalSolutionCompDeriv (n + n) d q (x - y) • u y) := by
  have hI : ∀ α β, IntegrableOn (fun y => fundamentalSolutionCompDeriv (n + n) α β (x - y) • u y)
      ({y | ε < euclideanNorm (x - y)} ∩ Ω) := fun α β =>
    integrableOn_fundamentalSolutionCompDeriv_smul (by omega) α β hΩ.measurableSet hui x hε
  have hpt : ∀ y, (-((fundamentalSolutionCompDeriv (n + n) a b (x - y) : ℂ) +
      s * fundamentalSolutionCompDeriv (n + n) d b (x - y) +
      t * fundamentalSolutionCompDeriv (n + n) a q (x - y) +
      fundamentalSolutionCompDeriv (n + n) d q (x - y))) • u y =
      -(fundamentalSolutionCompDeriv (n + n) a b (x - y) • u y +
        s • (fundamentalSolutionCompDeriv (n + n) d b (x - y) • u y) +
        t • (fundamentalSolutionCompDeriv (n + n) a q (x - y) • u y) +
        fundamentalSolutionCompDeriv (n + n) d q (x - y) • u y) := fun y => by
    simp only [neg_smul, add_smul, mul_smul, Complex.coe_smul]
  simp_rw [hpt]
  set S := {y | ε < euclideanNorm (x - y)} ∩ Ω
  have i₁ : IntegrableOn (fun y => fundamentalSolutionCompDeriv (n + n) a b (x - y) • u y +
      s • (fundamentalSolutionCompDeriv (n + n) d b (x - y) • u y)) S :=
    (hI a b).add ((hI d b).smul s)
  have i₂ : IntegrableOn (fun y => fundamentalSolutionCompDeriv (n + n) a b (x - y) • u y +
      s • (fundamentalSolutionCompDeriv (n + n) d b (x - y) • u y) +
      t • (fundamentalSolutionCompDeriv (n + n) a q (x - y) • u y)) S :=
    i₁.add ((hI a q).smul t)
  have i₃ : IntegrableOn (fun y => t • (fundamentalSolutionCompDeriv (n + n) a q (x - y) • u y)) S :=
    (hI a q).smul t
  have i₄ : IntegrableOn (fun y => s • (fundamentalSolutionCompDeriv (n + n) d b (x - y) • u y)) S :=
    (hI d b).smul s
  rw [integral_neg, integral_add i₂ (hI d q), integral_add i₁ i₃, integral_add (hI a b) i₄,
    integral_smul, integral_smul]

/-- **[BDeSLES09, §4, p. 10]**: the coefficient of `𝔣ₖ† ∧ 𝔣ⱼ` in `∂_Z ∧ 𝒯^{(1)}[u]`:
`∂_{zₖ}𝒯⁽¹⁾ⱼ[u](X) = (c/n) δⱼₖ u(X) + Pv ∫_Ω c ∂_{zₖ}𝓔ⱼ(X − Y) u(Y) dV(Y)`. -/
theorem tendsto_hermTeodComp₁ (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) (j k : Fin n) :
    Tendsto (fun ε => c • ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        hermKernelCompDeriv n j k (x - y) • u y) (𝓝[>] 0)
      (𝓝 (dzComp n (hermTeodComp₁ n c Ω j u) x k - (if j = k then c / n else 0) • u x)) := by
  have h := ((((tendsto_pv_pT hn hΩ hu hui hx (Fin.castAdd n j) (Fin.castAdd n k)).add
    ((tendsto_pv_pT hn hΩ hu hui hx (Fin.natAdd n j) (Fin.castAdd n k)).const_smul Complex.I)).add
    ((tendsto_pv_pT hn hΩ hu hui hx (Fin.castAdd n j) (Fin.natAdd n k)).const_smul
      (-Complex.I))).add (tendsto_pv_pT hn hΩ hu hui hx (Fin.natAdd n j) (Fin.natAdd n k))).neg
  have hne : ∀ a b : Fin n, (Fin.castAdd n a : Fin (n + n)) ≠ Fin.natAdd n b := fun a b h => by
    have := congrArg Fin.val h; simp at this; omega
  have hlim : dzComp n (hermTeodComp₁ n c Ω j u) x k - (if j = k then c / n else 0) • u x =
      c • -((pT Ω u x (Fin.castAdd n j) (Fin.castAdd n k) +
        (if Fin.castAdd n j = Fin.castAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x) +
        Complex.I • (pT Ω u x (Fin.natAdd n j) (Fin.castAdd n k) +
          (if Fin.natAdd n j = Fin.castAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x) +
        (-Complex.I) • (pT Ω u x (Fin.castAdd n j) (Fin.natAdd n k) +
          (if Fin.castAdd n j = Fin.natAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x) +
        (pT Ω u x (Fin.natAdd n j) (Fin.natAdd n k) +
          (if Fin.natAdd n j = Fin.natAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x)) := by
    simp only [dzComp, fderiv_hermTeodComp₁ hn hΩ hu hui hx, hne, (hne _ _).symm, ite_false, zero_smul,
      add_zero, Fin.castAdd_inj, Fin.natAdd_inj]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    split_ifs
    · rw [← Complex.coe_smul]
      push_cast
      match_scalars <;> first | ring1 | (field_simp; ring_nf; simp only [Complex.I_sq]; ring1)
    · match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  rw [hlim]
  refine (h.const_smul c).congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  simp only [hermKernelCompDeriv, integral_complex_kernel_smul hn hΩ hui hε]

/-- **[BDeSLES09, §4, p. 10]**: the coefficient of `𝔣ₖ ∧ 𝔣ⱼ†` in `∂_{Z†} ∧ 𝒯^{(2)}[u]`:
`∂_{z̄ₖ}𝒯⁽²⁾ⱼ[u](X) = (c/n) δⱼₖ u(X) + Pv ∫_Ω c ∂_{z̄ₖ}𝓔†ⱼ(X − Y) u(Y) dV(Y)`. -/
theorem tendsto_hermTeodComp₂ (hn : 0 < n) (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 1 u Ω)
    (hui : IntegrableOn u Ω) (hx : x ∈ Ω) (c : ℂ) (j k : Fin n) :
    Tendsto (fun ε => c • ∫ y in {y | ε < euclideanNorm (x - y)} ∩ Ω,
        hermKernelDaggerCompDeriv n j k (x - y) • u y) (𝓝[>] 0)
      (𝓝 (dzbarComp n (hermTeodComp₂ n c Ω j u) x k - (if j = k then c / n else 0) • u x)) := by
  have h := ((((tendsto_pv_pT hn hΩ hu hui hx (Fin.castAdd n j) (Fin.castAdd n k)).add
    ((tendsto_pv_pT hn hΩ hu hui hx (Fin.natAdd n j) (Fin.castAdd n k)).const_smul
      (-Complex.I))).add
    ((tendsto_pv_pT hn hΩ hu hui hx (Fin.castAdd n j) (Fin.natAdd n k)).const_smul Complex.I)).add (tendsto_pv_pT hn hΩ hu hui hx (Fin.natAdd n j) (Fin.natAdd n k))).neg
  have hne : ∀ a b : Fin n, (Fin.castAdd n a : Fin (n + n)) ≠ Fin.natAdd n b := fun a b h => by
    have := congrArg Fin.val h; simp at this; omega
  have hlim : dzbarComp n (hermTeodComp₂ n c Ω j u) x k - (if j = k then c / n else 0) • u x =
      c • -((pT Ω u x (Fin.castAdd n j) (Fin.castAdd n k) +
        (if Fin.castAdd n j = Fin.castAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x) +
        (-Complex.I) • (pT Ω u x (Fin.natAdd n j) (Fin.castAdd n k) +
          (if Fin.natAdd n j = Fin.castAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x) +
        Complex.I • (pT Ω u x (Fin.castAdd n j) (Fin.natAdd n k) +
          (if Fin.castAdd n j = Fin.natAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x) +
        (pT Ω u x (Fin.natAdd n j) (Fin.natAdd n k) +
          (if Fin.natAdd n j = Fin.natAdd n k then ((n + n : ℕ) : ℝ)⁻¹ else 0) • u x)) := by
    simp only [dzbarComp, fderiv_hermTeodComp₂ hn hΩ hu hui hx, hne, (hne _ _).symm, ite_false, zero_smul,
      add_zero, Fin.castAdd_inj, Fin.natAdd_inj]
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    split_ifs
    · rw [← Complex.coe_smul]
      push_cast
      match_scalars <;> first | ring1 | (field_simp; ring_nf; simp only [Complex.I_sq]; ring1)
    · match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)
  rw [hlim]
  refine (h.const_smul c).congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
  simp only [hermKernelDaggerCompDeriv, integral_complex_kernel_smul hn hΩ hui hε]

end Spec

end ClassicalAnalysis
