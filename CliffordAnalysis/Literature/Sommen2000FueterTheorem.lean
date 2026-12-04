/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Axial.FueterSceHolomorphic

/-!
# [Som00]: On a generalization of Fueter's theorem

F. Sommen, "On a generalization of Fueter's theorem," *Zeitschrift für Analysis und ihre
Anwendungen* 19(4), 899–902, 2000.

The paper's one numbered result, stated as the paper states it and proved by one declaration of
the library.  The setting is the paper's and the library's: `ℝ_m`-valued functions of the
paravector `x₀ + x`, `x = ∑ eⱼxⱼ`, and the Cauchy–Riemann operator `∂_{x₀} + ∂ₓ`
(`SmoothCKMonogenicOnNhd`, the CK model of `Axial/FueterSceLocal.lean`).  For `f(z) = a + ib`
holomorphic, the paper's `f(x₀ + x)` is `a(x₀, r) + ω b(x₀, r)`, `x = rω`: here
`smoothAxial m (holA f) (holB f)`, which off the axis is `Re f(x₀ + i|x|) + (x/|x|) Im f(x₀ + i|x|)`
(`smoothAxial_holA_holB_of_ne`) and on it `Re f(x₀)` (`smoothAxial_holA_holB_of_eq_zero`).

Where the formal statement departs from the paper:

* `f` is holomorphic on an open `D ⊆ ℂ` with `f(z̄) = f(z)‾`, the condition under which `a`, `b` are
  real and `f(x₀ + x)` is defined on the axis; the conclusion holds on the axially symmetric set
  `{x₀ + x : x₀ ± i|x| ∈ D}`, axis included;
* `Pₖ` is a homogeneous monogenic polynomial of degree `k`, the paper's spherical monogenic
  `Pₖ(x) = rᵏPₖ(ω)`.

The proof is the paper's §3: on `g(x₀, r)Pₖ` the Laplacian of `ℝ^{m+1}` acts as the axial
Laplacian of dimension `2k + m + 1` (`Axial/Sommen.lean`, `Axial/FueterSceLocal.lean`).  This
file is [Som00]'s reference key: `references.md` points here and records how the paper was read.
-/

@[expose] public section

noncomputable section

open ComplexConjugate

open ClassicalAnalysis

namespace CliffordAnalysis.Som00

/-- **[Som00, Theorem 1], p. 900**: for odd `m`, `f(x₀ + x)` holomorphic and `Pₖ` spherical
monogenic of degree `k`, `Δ^{k+(m−1)/2} [f(x₀ + x) Pₖ(x)]` is left monogenic. -/
theorem theorem_1 {m : ℕ} (hm : Odd m) {k : ℕ} {f : ℂ → ℂ} {D : Set ℂ} (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hint : ∀ z ∈ D, f (conj z) = conj (f z))
    {P : CliffordPolynomial m} (hP : P ∈ homogeneousMonogenicSubmodule m k) :
    SmoothCKMonogenicOnNhd (smoothCKLaplacian^[k + (m - 1) / 2]
      (smoothAxialMul m (holA f) (holB f) (cliffordPolynomialRealize m P)))
      (axialDomain m (holDomain D)) := by
  obtain ⟨j, rfl⟩ := hm
  simp only [show (2 * j + 1 - 1) / 2 = j by omega, mem_homogeneousMonogenicSubmodule] at hP ⊢
  exact smoothCKMonogenicOnNhd_smoothCKLaplacian_iterate_holomorphicMul_polynomial j hD hf hint hP.1 hP.2

end CliffordAnalysis.Som00
