/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Polyaxial.InvariantDomain
public import CliffordAnalysis.Polyaxial.Toroidal.ToroidalLaurentSmooth
public import CliffordAnalysis.Polyaxial.BiaxialLaurentRadial

/-!
# The Laurent equations on polyaxial and invariant domains

[DSS92, II.2.3.4, (2.6)–(2.9), pp. 238–239; II.2.4, pp. 240–242] derives, for `f` monogenic in an
open `Ω` invariant under `Spin(m_1) × ⋯ × Spin(m_n)`, the Laurent equations (2.9) for the building
blocks `A^σ_{(k)}` of the components `Π_{(k)} f`, and writes them out in the biaxial (2.4.1), axial
((2.10)–(2.13), 2.4.2) and toroidal ((2.14), 2.4.3) cases. The library had these on balls about the
origin (`Polyaxial/BiaxialLaurentRadial.lean`, `Polyaxial/Toroidal/ToroidalLaurentFamily.lean`); this file
proves them on every region `Ω_W` of an open set of radii `W ⊆ (0, ∞)ᴺ`, hence on every open
invariant `Ω` off the block axes, with the building blocks the radial profiles `A_{σ,i}(ρ) =
c_{σ,i}(ρ)` of `P^σ_{(k)} f|_ρ = ∑_i c_{σ,i}(ρ) ω^σ P_i` (`polyComponentCoeff`).

* `polyComponentCoeff_eq_radialProfile` — on `W`, `c_{σ,i}(ρ) = ρ^{σ + k} G_{σ,i}(ρ²)`.
* `polyaxialLaurentRadial_congr` — (2.9) at `ρ` depends only on the germs of the `A^σ` at `ρ`.
* `polyaxialLaurentRadial_polyComponentCoeff` — **(2.9) on `Ω_W`**: for `f` of class `C¹` and
  monogenic on an open set containing the products of spheres of radii in `W`, the profiles
  satisfy (2.9) at every `τ ∈ {0, 1}ᴺ`, every `i` and every `ρ ∈ W`. The proof: `Π_{(k)} f` is
  the radial sum `∑_σ x^σ ∑_i G_{σ,i}(r²) P_i` with `C¹` coefficients and is monogenic
  (`smoothDirac_polyComponent_eq_zero`), so (2.9) holds for `r^{σ + k} G_{σ,i}(r²)`
  (`smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial`), which agrees with `c_{σ,i}` near `ρ`.
* `toroidalLaurent_polyComponentCoeff` — **(2.14) on `Ω_W`** for blocks of size `2`.
* `biaxialLaurent_polyComponentCoeff`, `polyComponent_eq_zero_of_axial`,
  `axialLaurent_polyComponentCoeff` — **the biaxial systems (2.10), the vanishing (2.11) of the
  components of degree `k > 0` in an axial block, and the axial systems (2.12)–(2.13), on `Ω_W`**.
* `polyaxialLaurentRadial_polyComponentCoeff_invariant`, `toroidalLaurent_…_invariant`,
  `biaxialLaurent_…_invariant`, `axialLaurent_…_invariant` — **the same on an open invariant `Ω`**
  (`PolyBlockInvariant`), at every `ρ` with `ρ_j > 0` that is the tuple of block radii of a point
  of `Ω`, for `f` monogenic on `Ω`.

## Deviations from the source

`V = Cl_{0,m}`, `m_j ≥ 1`; on `Ω_W` the function is `C¹`, on invariant domains monogenic in the
library's sense; the building blocks are taken after a basis `P_i` of `M⁺_{(k)}`, one system per
`i`; `∂_{r_j}` is the derivative along the `j`-th coordinate line (`radialPartial`). The group is
`SO(m_j)`, with `O(1)` on blocks of size one, and the block axes are removed (see
`Polyaxial/InvariantDomain.lean`); the vanishing (2.11) is read off `M⁺_{(k,l)} = {0}`
(`polySignDim_eq_zero_of_axial`), not from the projections on `L₂(S⁰)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology

open ClassicalAnalysis

namespace CliffordAnalysis

variable {N : ℕ} {m : Fin N → ℕ}

/-! ## The profiles as radial building blocks -/

/-- **The profiles are radial building blocks**: at radii `ρ_j > 0`,
`c_{σ,i}(ρ) = ρ^{σ + k} G_{σ,i}(ρ²)`. -/
theorem polyComponentCoeff_eq_radialProfile (hm : ∀ j, 0 < m j)
    (f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)) (k : Fin N → ℕ)
    (σ : Fin N → Bool) (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ : ∀ j, 0 < ρ j) :
    polyComponentCoeff hm f k σ ρ i =
      (∏ l, ρ l ^ ((σ l).toNat + k l)) * polyComponentG hm f k σ i (fun l => ρ l ^ 2) := by
  have hsq : (fun l => √(ρ l ^ 2)) = ρ := funext fun l => Real.sqrt_sq (hρ l).le
  have hne : (∏ l, ρ l ^ ((σ l).toNat + k l)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hρ l).ne'
  have hsq' : ∀ l, √(ρ l ^ 2) = ρ l := fun l => Real.sqrt_sq (hρ l).le
  rw [polyComponentG, hsq]
  simp only [hsq', Nat.add_comm (k _)]
  rw [mul_div_cancel₀ _ hne]

/-- **(2.9) is local**: the left side of (2.9) at `ρ` depends only on the germs at `ρ`. -/
theorem polyaxialLaurentRadial_congr (m k : Fin N → ℕ)
    {A B : (Fin N → Bool) → (Fin N → ℝ) → ℝ} {ρ : Fin N → ℝ} (h : ∀ σ, A σ =ᶠ[𝓝 ρ] B σ)
    (τ : Fin N → Bool) : polyaxialLaurentRadial m k A τ ρ = polyaxialLaurentRadial m k B τ ρ := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have hline : Tendsto (fun t => Function.update ρ j t) (𝓝 (ρ j)) (𝓝 ρ) := by
    have hc : Continuous fun t => Function.update ρ j t := continuous_const.update j continuous_id
    simpa using hc.tendsto (ρ j)
  have hd : radialPartial j (A (blockFlip j τ)) ρ = radialPartial j (B (blockFlip j τ)) ρ :=
    ((h _).comp_tendsto hline).deriv_eq
  rw [hd, (h _).eq_of_nhds]

/-! ## The Laurent equations on `Ω_W` -/

section Domain

variable (hm : ∀ j, 0 < m j)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
  (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
  (hD : ∀ x ∈ U, smoothDirac f x = 0) {W : Set (Fin N → ℝ)} (hW : IsOpen W)
  (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)
include hU hf hD hW hpos hS

/-- **The Laurent equations (2.9) on `Ω_W`** ([DSS92, II.2.3.4, (2.6)–(2.9), pp. 238–239]),
`m_j ≥ 1`: for `f` of class `C¹` and monogenic on an open set containing the products of spheres
of radii in an open `W ⊆ (0, ∞)ᴺ`, the profiles `A_{σ,i} = c_{σ,i}` of `Π_{(k)} f` satisfy

`∑_j (−1)^{σ_1 + ⋯ + σ_j} (∂_{r_j} + ((−1)^{σ_j} k_j + (1 − σ_j)(m_j − 1))/r_j)
  A^{(σ_1, …, 1 − σ_j, …, σ_N)}_i = 0`

at every `τ = σ`, every `i` and every `ρ ∈ W`. -/
theorem polyaxialLaurentRadial_polyComponentCoeff (k : Fin N → ℕ) (τ : Fin N → Bool)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ : ρ ∈ W) :
    polyaxialLaurentRadial m k (fun σ r => polyComponentCoeff hm f k σ r i) τ ρ = 0 := by
  have hV := isOpen_polySqRadiusSet hW
  have hVpos : ∀ s ∈ polySqRadiusSet W, ∀ j, 0 < s j := fun s hs => hs.1
  have hG : ∀ σ i, DifferentiableOn ℝ (polyComponentG hm f k σ i) (polySqRadiusSet W) :=
    fun σ i => (contDiffOn_polyComponentG hU hf hW hS σ i).differentiableOn one_ne_zero
  have hmono : Set.EqOn (smoothDirac (polyRadialSum m k (polyComponentG hm f k))) 0
      (polyBlockRadiusSq m ⁻¹' polySqRadiusSet W) := fun x hx => by
    obtain ⟨q, hq⟩ := exists_polySphereRadialPoint_eq hx.1
    have h := smoothDirac_polyComponent_eq_zero hm hU hf hD hW hpos hS k hx.2 q
    rw [hq] at h
    exact h
  have hρ0 := hpos ρ hρ
  have hρs : (fun l => ρ l ^ 2) ∈ polySqRadiusSet W := by
    refine ⟨fun l => pow_pos (hρ0 l) 2, ?_⟩
    have hsq : (fun l => √(ρ l ^ 2)) = ρ := funext fun l => Real.sqrt_sq (hρ0 l).le
    rw [hsq]
    exact hρ
  have hL := (smoothDirac_polyRadialSum_eq_zero_iff_laurentRadial hm k _ hVpos hG hV).1 hmono
    τ i ρ hρ0 hρs
  rw [← hL]
  refine polyaxialLaurentRadial_congr m k (fun σ => ?_) τ
  filter_upwards [hW.mem_nhds hρ] with r hr
  exact polyComponentCoeff_eq_radialProfile hm f k σ i (hpos r hr)

/-- **The toroidal Laurent equations (2.14) on `Ω_W`** ([DSS92, II.2.4.3, (2.14), p. 242]): for
blocks of size `m_j = 2`, with `A_{γ,i} = c_{σ(γ),i}`, `σ(γ)_j = [γ_j < 0]`, at every
`γ = γ(τ, (k))`, every `i` and every `ρ ∈ W`,

`∑_j (∏_{l ≤ j} sgn γ_l)(∂_{r_j} + (γ_j + 1)/r_j) A_{(γ_1, …, −γ_j − 1, …, γ_N),i} = 0`. -/
theorem toroidalLaurent_polyComponentCoeff (hm2 : ∀ j, m j = 2) (k : Fin N → ℕ)
    (τ : Fin N → Bool) (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ : ρ ∈ W) :
    toroidalLaurent (fun γ r => polyComponentCoeff hm f k (fun j => decide (γ j < 0)) r i)
      (toroidalIndex τ k) ρ = 0 := by
  have e : polyaxialLaurentRadial m k = polyaxialLaurentRadial (fun _ => 2) k := by
    rw [show m = fun _ => 2 from funext hm2]
  have hσ : ∀ s : Fin N → Bool, (fun j => decide (toroidalIndex s k j < 0)) = s := fun s =>
    funext fun j => by simp [toroidalIndex_neg_iff]
  rw [← polyaxialLaurentRadial_two_eq_toroidalLaurent, ← e]
  simp only [hσ]
  exact polyaxialLaurentRadial_polyComponentCoeff hm hU hf hD hW hpos hS k τ i hρ

end Domain

/-! ## The biaxial and axial systems on `Ω_W` -/

section Biaxial

variable {m : Fin 2 → ℕ} (hm : ∀ j, 0 < m j)
  {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
  {U : Set (EuclideanPoint (polyDim m))} (hU : IsOpen U)
  (hf : ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y)) U)
  (hD : ∀ x ∈ U, smoothDirac f x = 0) {W : Set (Fin 2 → ℝ)} (hW : IsOpen W)
  (hpos : ∀ ρ ∈ W, ∀ j, 0 < ρ j) (hS : ∀ ρ ∈ W, ∀ q, polySphereRadialPoint m ρ q ∈ U)
include hU hf hD hW hpos hS

/-- **The biaxial Laurent equations on `Ω_W`** ([DSS92, II.2.4.1, p. 240]): for
`ℝ^m = ℝ^{m_1} × ℝ^{m_2}`, `m_j ≥ 1`, `f` of class `C¹` and monogenic on an open set containing
the products of spheres of radii in an open `W ⊆ (0, ∞)²`, degrees `(k) = (k, l)` and a basis
element `P_i` of `M⁺_{(k,l)}`, the profiles `A^{σ_1σ_2} = c_{σ,i}` satisfy at every `ρ ∈ W`

* `(∂_{r_1} + (k + m_1 − 1)/r_1) A^{10} + (∂_{r_2} + (l + m_2 − 1)/r_2) A^{01} = 0`,
  `−(∂_{r_1} − k/r_1) A^{01} + (∂_{r_2} − l/r_2) A^{10} = 0`;
* `(∂_{r_1} + (k + m_1 − 1)/r_1) A^{11} − (∂_{r_2} − l/r_2) A^{00} = 0`,
  `−(∂_{r_1} − k/r_1) A^{00} − (∂_{r_2} + (l + m_2 − 1)/r_2) A^{11} = 0`. -/
theorem biaxialLaurent_polyComponentCoeff (k : Fin 2 → ℕ) (i : Fin (polySignDim m k))
    {ρ : Fin 2 → ℝ} (hρ : ρ ∈ W) :
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ +
        ((k 0 : ℝ) + m 0 - 1) / ρ 0 * polyComponentCoeff hm f k ![true, false] ρ i +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![false, true] ρ i) = 0) ∧
    (-(radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ -
        (k 0 : ℝ) / ρ 0 * polyComponentCoeff hm f k ![false, true] ρ i) +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![true, false] ρ i) = 0) ∧
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ +
        ((k 0 : ℝ) + m 0 - 1) / ρ 0 * polyComponentCoeff hm f k ![true, true] ρ i -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![false, false] ρ i) = 0) ∧
    (-(radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
        (k 0 : ℝ) / ρ 0 * polyComponentCoeff hm f k ![false, false] ρ i) -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![true, true] ρ i) = 0) := by
  have h := fun a b =>
    polyaxialLaurentRadial_polyComponentCoeff hm hU hf hD hW hpos hS k ![a, b] i hρ
  simp only [polyaxialLaurentRadial, Fin.sum_univ_two, blockFlip_zero_vec, blockFlip_one_vec,
    (blockSignExponent_vec _ _).1, (blockSignExponent_vec _ _).2] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h' := h false false
    simp at h'
    linear_combination h'
  · have h' := h true true
    simp at h'
    linear_combination h'
  · have h' := h false true
    simp at h'
    linear_combination h'
  · have h' := h true false
    simp at h'
    linear_combination h'

omit hU hf hD hW hpos hS in
/-- **The components of degree `k > 0` in an axial block vanish** ([DSS92, II.2.4.2, (2.11),
p. 241]): for `m_1 = 1` and `k > 0`, `M⁺_{(k,l)} = {0}`, so `Π_{(k,l)} f = 0` on all of `ℝ^m`,
for every `f`. -/
theorem polyComponent_eq_zero_of_axial (hm0 : m 0 = 1) {k : Fin 2 → ℕ} (hk : 0 < k 0) :
    polyComponent hm f k = 0 := by
  have h0 := polySignDim_eq_zero_of_axial hm0 hk
  funext x
  simp only [polyComponent, polyRadialSum, Pi.zero_apply]
  exact Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => absurd i.2 (by omega)

/-- **The axial Laurent equations on `Ω_W`** ([DSS92, II.2.4.2, (2.12)–(2.13), p. 241]): for
`ℝ^m = ℝ × ℝ^{m_2}`, only the degrees `(0, l)` remain (`polyComponent_eq_zero_of_axial`), and
their profiles satisfy at every `ρ ∈ W`

* (2.12) `∂_{r_1} A^{10} + (∂_{r_2} + (l + m_2 − 1)/r_2) A^{01} = 0`,
  `−∂_{r_1} A^{01} + (∂_{r_2} − l/r_2) A^{10} = 0`;
* (2.13) `∂_{r_1} A^{11} − (∂_{r_2} − l/r_2) A^{00} = 0`,
  `−∂_{r_1} A^{00} − (∂_{r_2} + (l + m_2 − 1)/r_2) A^{11} = 0`. -/
theorem axialLaurent_polyComponentCoeff (hm0 : m 0 = 1) {k : Fin 2 → ℕ} (hk : k 0 = 0)
    (i : Fin (polySignDim m k)) {ρ : Fin 2 → ℝ} (hρ : ρ ∈ W) :
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![false, true] ρ i) = 0) ∧
    (-radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![true, false] ρ i) = 0) ∧
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![false, false] ρ i) = 0) ∧
    (-radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![true, true] ρ i) = 0) := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    biaxialLaurent_polyComponentCoeff hm hU hf hD hW hpos hS k i hρ
  simp only [hm0, hk] at h1 h2 h3 h4
  push_cast at h1 h2 h3 h4
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination h1
  · linear_combination h2
  · linear_combination h3
  · linear_combination h4

end Biaxial

/-! ## On invariant domains -/

/-- **An invariant domain supplies the hypotheses on `Ω_W`**: for `Ω` open and invariant and `f`
monogenic on `Ω`, with `W` the radii of `Ω` and `U = Ω_W`, `U` is open, `f` is `C¹` and
monogenic on `U`, `W` is open in `(0, ∞)ᴺ`, and the products of spheres of radii in `W` lie in
`U`. -/
theorem polyInvariant_laurent_hypotheses (hm : ∀ j, 0 < m j)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hfm : SmoothMonogenicOnNhd f Ω) :
    IsOpen (polyDomain m (polyInvariantRadii m Ω)) ∧
      ContDiffOn ℝ 1 (fun y => euclideanCliffordCoordinateEquiv (polyDim m) (f y))
        (polyDomain m (polyInvariantRadii m Ω)) ∧
      (∀ x ∈ polyDomain m (polyInvariantRadii m Ω), smoothDirac f x = 0) ∧
      IsOpen (polyInvariantRadii m Ω) ∧ (∀ ρ ∈ polyInvariantRadii m Ω, ∀ j, 0 < ρ j) ∧
      ∀ ρ ∈ polyInvariantRadii m Ω, ∀ q,
        polySphereRadialPoint m ρ q ∈ polyDomain m (polyInvariantRadii m Ω) := by
  have hW := isOpen_polyInvariantRadii hm hΩo hΩ
  have hdom := polyDomain_polyInvariantRadii hΩ
  have hU : IsOpen (polyDomain m (polyInvariantRadii m Ω)) := isOpen_polyDomain hW
  have hfm' : SmoothMonogenicOnNhd f (polyDomain m (polyInvariantRadii m Ω)) := fun x hx =>
    hfm x (hdom ▸ hx).1
  obtain ⟨hsm, hD⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hU).1 hfm'
  refine ⟨hU, hsm.of_le (by exact_mod_cast le_top), fun x hx => hD hx, hW, fun ρ hρ => hρ.1,
    fun ρ hρ q => ?_⟩
  have hr := polyRadius_polySphereRadialPoint (fun j => (hρ.1 j).le) q
  refine ⟨fun j => ?_, ?_⟩
  · rw [hr]
    exact hρ.1 j
  · rw [hr]
    exact hρ

/-- **The Laurent equations (2.9) on an invariant domain** ([DSS92, II.2.3.4, (2.6)–(2.9),
pp. 238–239]), `m_j ≥ 1`: for `Ω` open and invariant under `SO(m_1) × ⋯ × SO(m_N)` (`O(1)` on
blocks of size one) and `f` monogenic on `Ω`, the profiles `c_{σ,i}` of every `Π_{(k)} f`
satisfy (2.9) at every `τ`, every `i` and every tuple `ρ` of positive block radii of a point of
`Ω`. -/
theorem polyaxialLaurentRadial_polyComponentCoeff_invariant (hm : ∀ j, 0 < m j)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hfm : SmoothMonogenicOnNhd f Ω) (k : Fin N → ℕ) (τ : Fin N → Bool)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ : ρ ∈ polyInvariantRadii m Ω) :
    polyaxialLaurentRadial m k (fun σ r => polyComponentCoeff hm f k σ r i) τ ρ = 0 := by
  obtain ⟨hU, hf, hD, hW, hpos, hS⟩ := polyInvariant_laurent_hypotheses hm hΩo hΩ hfm
  exact polyaxialLaurentRadial_polyComponentCoeff hm hU hf hD hW hpos hS k τ i hρ

/-- **The toroidal Laurent equations (2.14) on an invariant domain** ([DSS92, II.2.4.3, (2.14),
p. 242]): for blocks of size `2`, `Ω` open and invariant under `SO(2) × ⋯ × SO(2)` and `f`
monogenic on `Ω`, (2.14) holds for `A_{γ,i} = c_{σ(γ),i}` at every `γ = γ(τ, (k))`, every `i`
and every tuple of positive block radii of a point of `Ω`. -/
theorem toroidalLaurent_polyComponentCoeff_invariant (hm : ∀ j, 0 < m j) (hm2 : ∀ j, m j = 2)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hfm : SmoothMonogenicOnNhd f Ω) (k : Fin N → ℕ) (τ : Fin N → Bool)
    (i : Fin (polySignDim m k)) {ρ : Fin N → ℝ} (hρ : ρ ∈ polyInvariantRadii m Ω) :
    toroidalLaurent (fun γ r => polyComponentCoeff hm f k (fun j => decide (γ j < 0)) r i)
      (toroidalIndex τ k) ρ = 0 := by
  obtain ⟨hU, hf, hD, hW, hpos, hS⟩ := polyInvariant_laurent_hypotheses hm hΩo hΩ hfm
  exact toroidalLaurent_polyComponentCoeff hm hU hf hD hW hpos hS hm2 k τ i hρ

/-- **The biaxial Laurent equations on an invariant domain** ([DSS92, II.2.4.1, p. 240]): for
`Ω ⊆ ℝ^{m_1} × ℝ^{m_2}` open and invariant and `f` monogenic on `Ω`, the four equations of
`biaxialLaurent_polyComponentCoeff` hold at every pair of positive block radii of a point of
`Ω`. -/
theorem biaxialLaurent_polyComponentCoeff_invariant {m : Fin 2 → ℕ} (hm : ∀ j, 0 < m j)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hfm : SmoothMonogenicOnNhd f Ω) (k : Fin 2 → ℕ) (i : Fin (polySignDim m k))
    {ρ : Fin 2 → ℝ} (hρ : ρ ∈ polyInvariantRadii m Ω) :
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ +
        ((k 0 : ℝ) + m 0 - 1) / ρ 0 * polyComponentCoeff hm f k ![true, false] ρ i +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![false, true] ρ i) = 0) ∧
    (-(radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ -
        (k 0 : ℝ) / ρ 0 * polyComponentCoeff hm f k ![false, true] ρ i) +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![true, false] ρ i) = 0) ∧
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ +
        ((k 0 : ℝ) + m 0 - 1) / ρ 0 * polyComponentCoeff hm f k ![true, true] ρ i -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![false, false] ρ i) = 0) ∧
    (-(radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
        (k 0 : ℝ) / ρ 0 * polyComponentCoeff hm f k ![false, false] ρ i) -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![true, true] ρ i) = 0) := by
  obtain ⟨hU, hf, hD, hW, hpos, hS⟩ := polyInvariant_laurent_hypotheses hm hΩo hΩ hfm
  exact biaxialLaurent_polyComponentCoeff hm hU hf hD hW hpos hS k i hρ

/-- **The axial Laurent equations on an invariant domain** ([DSS92, II.2.4.2, (2.12)–(2.13),
p. 241]): for `Ω ⊆ ℝ × ℝ^{m_2}` open and invariant under `O(1) × SO(m_2)` and `f` monogenic on
`Ω`, (2.12)–(2.13) hold for the degrees `(0, l)` at every pair of positive block radii of a
point of `Ω`. -/
theorem axialLaurent_polyComponentCoeff_invariant {m : Fin 2 → ℕ} (hm : ∀ j, 0 < m j)
    {Ω : Set (EuclideanPoint (polyDim m))} (hΩo : IsOpen Ω) (hΩ : PolyBlockInvariant m Ω)
    {f : EuclideanPoint (polyDim m) → EuclideanCliffordAlgebra (polyDim m)}
    (hfm : SmoothMonogenicOnNhd f Ω) (hm0 : m 0 = 1) {k : Fin 2 → ℕ} (hk : k 0 = 0)
    (i : Fin (polySignDim m k)) {ρ : Fin 2 → ℝ} (hρ : ρ ∈ polyInvariantRadii m Ω) :
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![false, true] ρ i) = 0) ∧
    (-radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, true] r i) ρ +
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![true, false] ρ i) = 0) ∧
    (radialPartial 0 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
        (k 1 : ℝ) / ρ 1 * polyComponentCoeff hm f k ![false, false] ρ i) = 0) ∧
    (-radialPartial 0 (fun r => polyComponentCoeff hm f k ![false, false] r i) ρ -
      (radialPartial 1 (fun r => polyComponentCoeff hm f k ![true, true] r i) ρ +
        ((k 1 : ℝ) + m 1 - 1) / ρ 1 * polyComponentCoeff hm f k ![true, true] ρ i) = 0) := by
  obtain ⟨hU, hf, hD, hW, hpos, hS⟩ := polyInvariant_laurent_hypotheses hm hΩo hΩ hfm
  exact axialLaurent_polyComponentCoeff hm hU hf hD hW hpos hS hm0 hk i hρ

end CliffordAnalysis
