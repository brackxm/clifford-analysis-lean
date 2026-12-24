/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.HermitianFundamentalSolution

/-!
# The quaternionic fundamental solutions and the quaternionic matrix Dirac operators

[BDeSLS20, §5, pp. 18–20]: the distributional identities behind the quaternionic Cauchy integral
formula, the `J`-counterparts of the Hermitean ones of `Distribution/HermitianFundamentalSolution.lean`
([BDKDeSPS09, Lemma 4.2, Theorem 4.1]). The setting is `ℝ^{4p}`, dimension `n + n` with
`n = p + p`, distributions valued in `ℂ_{4p}` (`CliffordDist (p + p + (p + p))`).

**Conventions.**

* *Coordinates.* As in `Quaternionic/QuaternionicSpin.lean`: `e_{xₖ} = e_{Fin.castAdd n k}`,
  `e_{yₖ} = e_{Fin.natAdd n k}`, and the complex index `k` runs over `cⱼ = Fin.castAdd p j`,
  `dⱼ = Fin.natAdd p j`.
* *`J`.* `quatJVec` is the paper's `J_{4p}`: `J e_{x(cⱼ)} = e_{x(dⱼ)}`, `J e_{x(dⱼ)} = −e_{x(cⱼ)}`,
  `J e_{y(cⱼ)} = −e_{y(dⱼ)}`, `J e_{y(dⱼ)} = e_{y(cⱼ)}`, an isometry with `J² = −1`
  (`quatJVec_quatJVec`); `cliffordQJD` is the algebra automorphism `𝒥_J` of `ℂ_{4p}` it induces.
* *`I` and `K`.* The library's complex structure `𝒥 = cliffordJD` has `𝒥[e_{xₖ}] = −e_{yₖ}`, the
  opposite of the paper's `I`; `J` anticommutes with it (`quatJVec_complexJVec`). The paper's
  `K = J ∘ I` is `quatKVec = −(J ∘ 𝒥)`, with algebra map `cliffordQKD`; so
  `∂_{𝒥_J∘𝒥} = −∂_K` (`twistDiracD_cliffordQJD_comp`).
* *Hermitean objects.* `𝓔 = −(E + iE|)` (`hermKernelD`), `𝓔† = E − iE|`, `∂_Z = −¼(∂ − i∂|)`
  (`hDiracZD`), `∂_{Z†} = ¼(∂ + i∂|)`, `β = Σ𝔣ⱼ†𝔣ⱼ` (`spinEulerD`), `Fp Z†Z/|Z|^{2n+2}` (`fpZdZ`),
  `Fp ZZ†/|Z|^{2n+2}` (`fpZZd`), as in the Hermitean file; with `n = 2p` its Lemma 4.2
  (`hDiracZD_hermKernelD`, …, `hDiracZDaggerD_hermKernelDaggerD`) are the four Hermitean displays of
  p. 19, term by term (`(1/2p)βδ + (2/a_{4p})β Fp 1/|z|^{4p} − (2/a_{4p})(2p) Fp z†z/|z|^{4p+2}`
  and its dagger). With `𝒥 = −I` one has `∂_Z = −¼(1 + iI)[∂]` and `𝓔 = −E(X) + iE_I(X)`; the
  paper's `∂_z = ¼(1 + iI)[∂]` carries the opposite overall sign, inherited from [BDKDeSPS09];
  every display below is a product (operator)(kernel) or (operator)(operator), so it is the same
  in either convention once operators and kernels are taken from the same source.
* *The `J`-objects are images under `𝒥_J`*, as in the paper (`z^J = J_{4p}[z]`,
  `∂_z^J = J_{4p}[∂_z]`): `E^J = 𝒥_J[𝓔]` (`quatKernelD`), `E^{†J} = 𝒥_J[𝓔†]`
  (`quatKernelDaggerD`), `∂_z^J = 𝒥_J[∂_Z] = −¼(∂_J − i∂_{𝒥_J∘𝒥})` (`quatDiracZD`),
  `∂_z^{†J} = ¼(∂_J + i∂_{𝒥_J∘𝒥})` (`quatDiracZDaggerD`), `Fp z^{†J}z^J/|z|^{4p+2} = 𝒥_J[Fp Z†Z]`
  (`fpZdZJ`), `Fp z^J z^{†J}/|z|^{4p+2} = 𝒥_J[Fp ZZ†]` (`fpZZdJ`). In the paper's letters
  `E^J = −E_J + iE_K`, `E^{†J} = E_J + iE_K` (`quatKernelD_eq`, `quatKernelDaggerD_eq`) and
  `∂_z^J = −¼(∂_J + i∂_K)`, `∂_z^{†J} = ¼(∂_J − i∂_K)` (`quatDiracZD_eq`, `quatDiracZDaggerD_eq`),
  i.e. `−¼(J + iK)[∂]` and `¼(J − iK)[∂]`: the printed `¼(J + iK)[∂]`, `−¼(J − iK)[∂]` up to the
  same overall sign as `∂_Z` versus `∂_z`.

**Contents.**

* `twistDiracD` — `∂_f = Σₖ f[eₖ]∂ₖ` for any algebra map `f`, with `∂_{f∘g} f[T] = f[∂_g T]`
  (`twistDiracD_comp_mapD`), `∂_f f[T] = f[∂T]` (`twistDiracD_mapD`), `f[δ] = δ` (`mapD_deltaD`);
  `E_J`, `E_K` are fundamental solutions of `∂_J`, `∂_K` (`quatDiracJD_quatFundamentalSolutionJD`,
  `quatDiracKD_quatFundamentalSolutionKD`).
* p. 19: `𝒥_J` maps the Witt basis `𝔣_{cⱼ} ↦ −𝔣†_{dⱼ}`, `𝔣_{dⱼ} ↦ 𝔣†_{cⱼ}`
  (`cliffordQJD_wittD_castAdd`, …), hence `𝒥_J[β] = Σ𝔣ⱼ𝔣ⱼ† = 2p − β`
  (`cliffordQJD_spinEulerD`, `cliffordQJD_spinEulerD_eq`), and the displays
  `∂_z^J E^J = (1/2p)(2p − β)δ + (2/a_{4p})(2p − β) Fp 1/|z|^{4p} − (2/a_{4p})(2p) Fp z^{†J}z^J/|z|^{4p+2}`
  (`quatDiracZD_quatKernelD`), `∂_z^{†J}E^{†J} = (1/2p)βδ + (2/a_{4p})β Fp 1/|z|^{4p}
  − (2/a_{4p})(2p) Fp z^J z^{†J}/|z|^{4p+2}` (`quatDiracZDaggerD_quatKernelDaggerD`),
  `∂_z^{†J}E^J = 0`, `∂_z^J E^{†J} = 0`, and `∂_z^J E^J + ∂_z^{†J}E^{†J} = δ`
  (`quatDiracZ_quatKernel`).
* (26)–(27), p. 20: for the block-diagonal `D_{(z,z^J)}` and `E` (`quatBlockDiracMatrix`,
  `quatBlockKernelMatrix`), **`D_{(z,z^J)} E = δ`** (`quatBlockDiracMatrix_mul_kernel`) and
  **`4 D_{(z,z^J)} D_{(z,z^J)}† = Δ`** (`four_quatBlockDiracMatrix_mul_dagger`), the `J`-block by
  transfer (`four_quatDiracZ_mul_dagger`; `𝒥_J⁴ = 1`, `mapD_lapD`).
* pp. 19–20: for the `4 × 4` matrices `D` and `E` (`quatDiracMatrix`, `quatKernelMatrix`),
  **`D Eᵀ = 2δ`** (`quatDiracMatrix_mul_kernel_transpose`) and **`2 D D† = Δ_{4p}`**
  (`two_quatDiracMatrix_mul_dagger`). The off-diagonal entries such as
  `∂_z E^{†J} + ∂_z† E + ∂_z^J E† + ∂_z^{†J} E^J` vanish because, writing each operator and kernel
  as `Σₖ aₖ∂ₖ`, `Σⱼ bⱼEⱼ` with `aₖ`, `bⱼ` the images of `eₖ` under combinations of `1, 𝒥, 𝒥_J,
  𝒥_J∘𝒥`, the coefficient `Σ aₖbⱼ` of `∂ₖEⱼ = ∂ⱼEₖ` (resp. `∂ₖ∂ⱼ`) is antisymmetric: its quadratic
  form `Σᵢ a⁽ⁱ⁾(x)b⁽ⁱ⁾(x)` vanishes since `x, 𝒥x, Jx, J𝒥x` are mutually orthogonal of equal length.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ## Twisted Dirac operators of algebra maps -/

section General

variable {m : ℕ}

/-- **The twisted Dirac operator of a `ℂ`-algebra map** `f` of `ℂ_m`: `∂_f = Σₖ f[eₖ]∂ₖ`
[BDeSLS20, p. 18] (`∂_I`, `∂_J`, `∂_K` for the maps of `I`, `J`, `K`). -/
def twistDiracD (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m) :
    CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ k, lmulD (f (cliffordE k)) ∘ₗ coordDerivD k

/-- `∂_{id} = ∂`. -/
private theorem twistDiracD_id : twistDiracD (AlgHom.id ℂ (ComplexClifford m)) = diracD := rfl

/-- `∂_𝒥 = ∂_{X|}`. -/
private theorem twistDiracD_cliffordJD (n : ℕ) : twistDiracD (cliffordJD n) = twistedDiracD n := rfl

/-- **`∂_{f∘g} f[T] = f[∂_g T]`** [BDeSLS20, p. 18]. -/
theorem twistDiracD_comp_mapD (f g : ComplexClifford m →ₐ[ℂ] ComplexClifford m)
    (T : CliffordDist m) : twistDiracD (f.comp g) (mapD f T) = mapD f (twistDiracD g T) := by
  ext φ
  simp [twistDiracD, map_sum, map_mul]

/-- **`∂_f f[T] = f[∂T]`** [BDeSLS20, p. 18], generalizing `twistedDiracD_mapD`. -/
theorem twistDiracD_mapD (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m) (T : CliffordDist m) :
    twistDiracD f (mapD f T) = mapD f (diracD T) := by
  ext φ
  simp [twistDiracD, diracD_apply, map_sum, map_mul]

/-- `f[g[T]] = (f ∘ g)[T]`. -/
private theorem mapD_mapD (f g : ComplexClifford m →ₐ[ℂ] ComplexClifford m) (T : CliffordDist m) :
    mapD f (mapD g T) = mapD (f.comp g) T := by
  ext φ; rfl

/-- `f[Fp T] = T` for a scalar `T = T_λ`. -/
private theorem mapD_distT (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m) (s : ℂ) :
    mapD f (distT m s) = distT m s :=
  mapD_scalarD f _

/-- **`f[ΔT] = Δ f[T]`**. -/
theorem mapD_lapD (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m) (T : CliffordDist m) :
    mapD f (lapD T) = lapD (mapD f T) := by
  ext φ
  simp [lapD_apply, map_sum]

/-! ### Operators `Σₖ aₖ∂ₖ` and kernels `Σⱼ bⱼEⱼ` -/

/-- `Σₖ aₖ∂ₖ`. -/
private def famDiracD (a : Fin m → ComplexClifford m) : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ k, lmulD (a k) ∘ₗ coordDerivD k

/-- `Σⱼ bⱼEⱼ`. -/
private def famKernelD (b : Fin m → ComplexClifford m) : CliffordDist m :=
  ∑ j, lmulD (b j) (fundamentalSolutionCompD m j)

private theorem famDiracD_add (a b : Fin m → ComplexClifford m) :
    famDiracD (a + b) = famDiracD a + famDiracD b := by
  ext T φ; simp [famDiracD, add_mul, Finset.sum_add_distrib]; abel

private theorem famDiracD_sub (a b : Fin m → ComplexClifford m) :
    famDiracD (a - b) = famDiracD a - famDiracD b := by
  ext T φ; simp [famDiracD, sub_mul, Finset.sum_sub_distrib]; abel

private theorem famDiracD_smul (c : ℂ) (a : Fin m → ComplexClifford m) :
    famDiracD (c • a) = c • famDiracD a := by
  ext T φ; simp [famDiracD, Finset.smul_sum]

private theorem famDiracD_neg (a : Fin m → ComplexClifford m) :
    famDiracD (-a) = -famDiracD a := by
  ext T φ; simp [famDiracD, neg_mul, Finset.sum_neg_distrib]

private theorem famKernelD_add (a b : Fin m → ComplexClifford m) :
    famKernelD (a + b) = famKernelD a + famKernelD b := by
  ext φ; simp [famKernelD, add_mul, Finset.sum_add_distrib]

private theorem famKernelD_sub (a b : Fin m → ComplexClifford m) :
    famKernelD (a - b) = famKernelD a - famKernelD b := by
  ext φ; simp [famKernelD, sub_mul, Finset.sum_sub_distrib]

private theorem famKernelD_smul (c : ℂ) (a : Fin m → ComplexClifford m) :
    famKernelD (c • a) = c • famKernelD a := by
  ext φ; simp [famKernelD, Finset.smul_sum]

private theorem famKernelD_neg (a : Fin m → ComplexClifford m) :
    famKernelD (-a) = -famKernelD a := by
  ext φ; simp [famKernelD, neg_mul, Finset.sum_neg_distrib]

private theorem fundamentalSolutionD_eq_famKernelD :
    fundamentalSolutionD m = famKernelD cliffordE := by
  rw [fundamentalSolutionD_eq_sum, famKernelD]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨f, hf⟩ := fundamentalSolutionCompD_scalar (m := m) j
  rw [hf, lmulD_scalarD]

private theorem mapD_famKernelD (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m)
    (b : Fin m → ComplexClifford m) : mapD f (famKernelD b) = famKernelD (fun j => f (b j)) := by
  simp only [famKernelD, map_sum, mapD_lmulD]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨g, hg⟩ := fundamentalSolutionCompD_scalar (m := m) j
  rw [hg, mapD_scalarD]

private theorem famDiracD_famKernelD (a b : Fin m → ComplexClifford m) :
    famDiracD a (famKernelD b) =
      ∑ k, ∑ j, lmulD (a k * b j) (coordDerivD k (fundamentalSolutionCompD m j)) := by
  simp only [famDiracD, famKernelD, LinearMap.sum_apply, LinearMap.comp_apply,
    map_sum, ← lmulD_coordDerivD, lmulD_lmulD]
  exact Finset.sum_comm

private theorem famDiracD_famDiracD (a b : Fin m → ComplexClifford m) (T : CliffordDist m) :
    famDiracD a (famDiracD b T) =
      ∑ k, ∑ j, lmulD (a k * b j) (coordDerivD k (coordDerivD j T)) := by
  simp only [famDiracD, LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    ← lmulD_coordDerivD, lmulD_lmulD]
  exact Finset.sum_comm

/-- `a ↦ Σₖ xₖaₖ`, the value of a coefficient family at the vector `x`. -/
private def vecEval (x : Fin m → ℂ) : (Fin m → ComplexClifford m) →ₗ[ℂ] ComplexClifford m where
  toFun a := ∑ k, x k • a k
  map_add' a b := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, smul_smul, mul_comm]

private theorem vecEval_apply (x : Fin m → ℂ) (a : Fin m → ComplexClifford m) :
    vecEval x a = ∑ k, x k • a k := rfl

private theorem vecEval_comp (x : Fin m → ℂ) (f : ComplexClifford m →ₐ[ℂ] ComplexClifford m)
    (a : Fin m → ComplexClifford m) : vecEval x (fun k => f (a k)) = f (vecEval x a) := by
  simp [vecEval_apply, map_sum]

private theorem vecEval_cliffordE (x : Fin m → ℂ) :
    vecEval x (fun k => cliffordE k) = CliffordAlgebra.ι (complexCliffordForm m) x := by
  have hx : x = ∑ k, x k • (Pi.single k 1 : Fin m → ℂ) := by
    ext i; simp [Pi.single_apply]
  conv_rhs => rw [hx]
  simp [vecEval_apply, map_sum, cliffordE]

private theorem vecEval_add_left (x y : Fin m → ℂ) (a : Fin m → ComplexClifford m) :
    vecEval (x + y) a = vecEval x a + vecEval y a := by
  simp [vecEval_apply, add_smul, Finset.sum_add_distrib]

private theorem vecEval_single (k : Fin m) (a : Fin m → ComplexClifford m) :
    vecEval (Pi.single k 1) a = a k := by
  classical
  simp [vecEval_apply, Pi.single_apply]

/-- If the quadratic form `x ↦ Σᵢ a⁽ⁱ⁾(x)b⁽ⁱ⁾(x)` vanishes, the coefficient `Σᵢ a⁽ⁱ⁾ₖb⁽ⁱ⁾ⱼ` is
antisymmetric in `k, j`. -/
private theorem coeff_antisymm {r : ℕ} (a b : Fin r → Fin m → ComplexClifford m)
    (h : ∀ x, ∑ i, vecEval x (a i) * vecEval x (b i) = 0) (k j : Fin m) :
    (∑ i, a i k * b i j) + ∑ i, a i j * b i k = 0 := by
  have h1 := h (Pi.single k 1 + Pi.single j 1)
  have hk := h (Pi.single k 1)
  have hj := h (Pi.single j 1)
  simp only [vecEval_add_left, vecEval_single, add_mul, mul_add, Finset.sum_add_distrib] at h1 hk hj
  rw [hk, hj, zero_add, add_zero] at h1
  exact (add_comm _ _).trans h1

/-- An antisymmetric family against a symmetric one sums to zero. -/
private theorem sum_lmulD_eq_zero_of_antisymm {C : Fin m → Fin m → ComplexClifford m}
    {A : Fin m → Fin m → CliffordDist m} (hA : ∀ k j, A k j = A j k)
    (hC : ∀ k j, C k j + C j k = 0) : ∑ k, ∑ j, lmulD (C k j) (A k j) = 0 := by
  set S := ∑ k, ∑ j, lmulD (C k j) (A k j)
  have h : S = -S := by
    simp only [S]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib, ← lmulD_neg]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hA j k, eq_neg_of_add_eq_zero_left (hC j k)]
  have h2 : (2 : ℂ) • S = 0 := by
    rw [two_smul]; nth_rewrite 2 [h]; exact add_neg_cancel S
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

private theorem sum_sum_sum_lmulD {r : ℕ} (a b : Fin r → Fin m → ComplexClifford m)
    (A : Fin m → Fin m → CliffordDist m) :
    ∑ i, ∑ k, ∑ j, lmulD (a i k * b i j) (A k j) =
      ∑ k, ∑ j, lmulD (∑ i, a i k * b i j) (A k j) := by
  simp only [lmulD_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem coordDerivD_fundamentalSolutionCompD_comm (hm : 0 < m) (k j : Fin m) :
    coordDerivD k (fundamentalSolutionCompD m j) = coordDerivD j (fundamentalSolutionCompD m k) := by
  rw [coordDerivD_fundamentalSolutionCompD hm, coordDerivD_fundamentalSolutionCompD hm,
    coordMulD_comm k j]
  rcases eq_or_ne j k with rfl | h
  · rfl
  · simp only [h, Ne.symm h, ↓reduceIte]

/-- **The vanishing criterion for `Σᵢ (Σₖ a⁽ⁱ⁾ₖ∂ₖ)(Σⱼ b⁽ⁱ⁾ⱼEⱼ)`**. -/
private theorem sum_famDiracD_famKernelD_eq_zero (hm : 0 < m) {r : ℕ}
    (a b : Fin r → Fin m → ComplexClifford m)
    (h : ∀ x, ∑ i, vecEval x (a i) * vecEval x (b i) = 0) :
    ∑ i, famDiracD (a i) (famKernelD (b i)) = 0 := by
  simp only [famDiracD_famKernelD]
  rw [sum_sum_sum_lmulD]
  exact sum_lmulD_eq_zero_of_antisymm (coordDerivD_fundamentalSolutionCompD_comm hm)
    (coeff_antisymm a b h)

/-- **The vanishing criterion for `Σᵢ (Σₖ a⁽ⁱ⁾ₖ∂ₖ)(Σⱼ b⁽ⁱ⁾ⱼ∂ⱼ)`**. -/
private theorem sum_famDiracD_famDiracD_eq_zero {r : ℕ}
    (a b : Fin r → Fin m → ComplexClifford m)
    (h : ∀ x, ∑ i, vecEval x (a i) * vecEval x (b i) = 0) (T : CliffordDist m) :
    ∑ i, famDiracD (a i) (famDiracD (b i) T) = 0 := by
  simp only [famDiracD_famDiracD]
  rw [sum_sum_sum_lmulD]
  exact sum_lmulD_eq_zero_of_antisymm (fun k j => coordDerivD_comm k j T) (coeff_antisymm a b h)

private theorem four_famDiracD_famKernelD_eq_zero (hm : 0 < m)
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin m → ComplexClifford m)
    (h : ∀ x, vecEval x a₁ * vecEval x b₁ + vecEval x a₂ * vecEval x b₂ +
      vecEval x a₃ * vecEval x b₃ + vecEval x a₄ * vecEval x b₄ = 0) :
    famDiracD a₁ (famKernelD b₁) + famDiracD a₂ (famKernelD b₂) + famDiracD a₃ (famKernelD b₃) +
      famDiracD a₄ (famKernelD b₄) = 0 := by
  have := sum_famDiracD_famKernelD_eq_zero hm ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃, b₄]
    (fun x => by simpa [Fin.sum_univ_four] using h x)
  simpa [Fin.sum_univ_four] using this

private theorem four_famDiracD_famDiracD_eq_zero
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : Fin m → ComplexClifford m)
    (h : ∀ x, vecEval x a₁ * vecEval x b₁ + vecEval x a₂ * vecEval x b₂ +
      vecEval x a₃ * vecEval x b₃ + vecEval x a₄ * vecEval x b₄ = 0) (T : CliffordDist m) :
    famDiracD a₁ (famDiracD b₁ T) + famDiracD a₂ (famDiracD b₂ T) + famDiracD a₃ (famDiracD b₃ T) +
      famDiracD a₄ (famDiracD b₄ T) = 0 := by
  have := sum_famDiracD_famDiracD_eq_zero ![a₁, a₂, a₃, a₄] ![b₁, b₂, b₃, b₄]
    (fun x => by simpa [Fin.sum_univ_four] using h x) T
  simpa [Fin.sum_univ_four] using this

/-! ### Isometries of `Q(z) = −Σ zₖ²` -/

private theorem polar_map_eq (F : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hQ : ∀ v, complexCliffordForm m (F v) = complexCliffordForm m v) (a b : Fin m → ℂ) :
    QuadraticMap.polar (complexCliffordForm m) (F a) (F b) =
      QuadraticMap.polar (complexCliffordForm m) a b := by
  simp only [QuadraticMap.polar, ← map_add, hQ]

/-- An isometry with `F² = −1` is antisymmetric: `⟨v, Fv⟩ = 0`. -/
private theorem polar_self_map_eq_zero (F : (Fin m → ℂ) →ₗ[ℂ] (Fin m → ℂ))
    (hQ : ∀ v, complexCliffordForm m (F v) = complexCliffordForm m v) (hF : ∀ v, F (F v) = -v)
    (v : Fin m → ℂ) : QuadraticMap.polar (complexCliffordForm m) v (F v) = 0 := by
  have h := polar_map_eq F hQ v (F v)
  rw [hF, QuadraticMap.polar_neg_right, QuadraticMap.polar_comm _ (F v) v] at h
  linear_combination (-1 / 2 : ℂ) * h

private theorem ι_anticomm_of_polar {a b : Fin m → ℂ}
    (h : QuadraticMap.polar (complexCliffordForm m) a b = 0) :
    CliffordAlgebra.ι (complexCliffordForm m) b * CliffordAlgebra.ι (complexCliffordForm m) a =
      -(CliffordAlgebra.ι (complexCliffordForm m) a * CliffordAlgebra.ι (complexCliffordForm m) b) := by
  have := CliffordAlgebra.ι_mul_ι_add_swap (Q := complexCliffordForm m) a b
  rw [h, map_zero, add_comm] at this
  exact eq_neg_of_add_eq_zero_left this

end General

/-! ## The complex structure `𝒥` on vectors -/

section ComplexJ

variable {n : ℕ}

/-- **`𝒥² = −1`** on vectors. -/
private theorem complexJVec_complexJVec (v : Fin (n + n) → ℂ) : complexJVec n (complexJVec n v) = -v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [complexJVec_castAdd, complexJVec_natAdd, Pi.neg_apply]

/-- `𝒥[ι v] = ι(𝒥 v)`. -/
private theorem cliffordJD_ι (v : Fin (n + n) → ℂ) :
    cliffordJD n (CliffordAlgebra.ι (complexCliffordForm (n + n)) v) =
      CliffordAlgebra.ι (complexCliffordForm (n + n)) (complexJVec n v) :=
  CliffordAlgebra.map_apply_ι _ _

end ComplexJ

/-! ## The quaternionic structure `J` -/

section Quaternionic

variable {p : ℕ}

local notation "ℂℓ" => ComplexClifford (p + p + (p + p))
local notation "𝒬" => complexCliffordForm (p + p + (p + p))
local notation "ιQ" => CliffordAlgebra.ι (complexCliffordForm (p + p + (p + p)))

variable (p) in
/-- **The quaternionic structure `J_{4p}`** on `ℂ^{4p}` [BDeSLS20, p. 18], [BDeSELS14, p. 7]:
`J e_{x(cⱼ)} = e_{x(dⱼ)}`, `J e_{x(dⱼ)} = −e_{x(cⱼ)}`, `J e_{y(cⱼ)} = −e_{y(dⱼ)}`,
`J e_{y(dⱼ)} = e_{y(cⱼ)}` (the library's coordinates, see `quaternionicJMap`). -/
def quatJVec : (Fin (p + p + (p + p)) → ℂ) →ₗ[ℂ] (Fin (p + p + (p + p)) → ℂ) where
  toFun v := Fin.append
    (Fin.append (fun j : Fin p => -v (Fin.castAdd (p + p) (Fin.natAdd p j)))
      (fun j : Fin p => v (Fin.castAdd (p + p) (Fin.castAdd p j))))
    (Fin.append (fun j : Fin p => v (Fin.natAdd (p + p) (Fin.natAdd p j)))
      (fun j : Fin p => -v (Fin.natAdd (p + p) (Fin.castAdd p j))))
  map_add' v w := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.add_apply] <;> ring
  map_smul' c v := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun i => ?_) k <;>
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp only [Fin.append_left, Fin.append_right, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring

private theorem quatJVec_xc (v : Fin (p + p + (p + p)) → ℂ) (j : Fin p) :
    quatJVec p v (Fin.castAdd (p + p) (Fin.castAdd p j)) =
      -v (Fin.castAdd (p + p) (Fin.natAdd p j)) := by
  simp only [quatJVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left]

private theorem quatJVec_xd (v : Fin (p + p + (p + p)) → ℂ) (j : Fin p) :
    quatJVec p v (Fin.castAdd (p + p) (Fin.natAdd p j)) =
      v (Fin.castAdd (p + p) (Fin.castAdd p j)) := by
  simp only [quatJVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]

private theorem quatJVec_yc (v : Fin (p + p + (p + p)) → ℂ) (j : Fin p) :
    quatJVec p v (Fin.natAdd (p + p) (Fin.castAdd p j)) =
      v (Fin.natAdd (p + p) (Fin.natAdd p j)) := by
  simp only [quatJVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_left, Fin.append_right]

private theorem quatJVec_yd (v : Fin (p + p + (p + p)) → ℂ) (j : Fin p) :
    quatJVec p v (Fin.natAdd (p + p) (Fin.natAdd p j)) =
      -v (Fin.natAdd (p + p) (Fin.castAdd p j)) := by
  simp only [quatJVec, LinearMap.coe_mk, AddHom.coe_mk, Fin.append_right]

/-- **`J² = −1`** [BDeSLS20, p. 18]. -/
theorem quatJVec_quatJVec (v : Fin (p + p + (p + p)) → ℂ) : quatJVec p (quatJVec p v) = -v := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, Pi.neg_apply]

/-- **`J` anticommutes with `𝒥`** (and so with the paper's `I = −𝒥`): `𝒥 J = −J 𝒥`. -/
theorem quatJVec_complexJVec (v : Fin (p + p + (p + p)) → ℂ) :
    complexJVec (p + p) (quatJVec p v) = -quatJVec p (complexJVec (p + p) v) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, complexJVec_castAdd, complexJVec_natAdd,
      Pi.neg_apply, neg_neg]

/-- `J` is an isometry of `Q(z) = −Σ zₖ²`. -/
theorem complexCliffordForm_quatJVec (v : Fin (p + p + (p + p)) → ℂ) :
    𝒬 (quatJVec p v) = 𝒬 v := by
  simp only [complexCliffordForm, QuadraticMap.weightedSumSquares_apply, smul_eq_mul,
    Fin.sum_univ_add, quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, neg_mul_neg]
  ring

variable (p) in
/-- `J` as an isometry of `Q(z) = −Σ zₖ²`. -/
def quatJIsometry : QuadraticMap.Isometry 𝒬 𝒬 where
  toLinearMap := quatJVec p
  map_app' := complexCliffordForm_quatJVec

variable (p) in
/-- **The quaternionic structure `𝒥_J` on `ℂ_{4p}`** [BDeSLS20, p. 18], the algebra automorphism
extending `J`. -/
def cliffordQJD : ℂℓ →ₐ[ℂ] ℂℓ := CliffordAlgebra.map (quatJIsometry p)

/-- `𝒥_J[ι v] = ι(J v)`. -/
private theorem cliffordQJD_ι (v : Fin (p + p + (p + p)) → ℂ) : cliffordQJD p (ιQ v) = ιQ (quatJVec p v) :=
  CliffordAlgebra.map_apply_ι _ _

variable (p) in
/-- **The paper's `K = J ∘ I`** on `ℂ^{4p}`; with `I = −𝒥`, `K = −J ∘ 𝒥`. -/
def quatKVec : (Fin (p + p + (p + p)) → ℂ) →ₗ[ℂ] (Fin (p + p + (p + p)) → ℂ) :=
  -(quatJVec p ∘ₗ complexJVec (p + p))

variable (p) in
/-- `K` as an isometry of `Q(z) = −Σ zₖ²`. -/
def quatKIsometry : QuadraticMap.Isometry 𝒬 𝒬 where
  toLinearMap := quatKVec p
  map_app' v := by
    show 𝒬 (quatKVec p v) = 𝒬 v
    simp only [quatKVec, LinearMap.neg_apply, LinearMap.comp_apply, QuadraticMap.map_neg,
      complexCliffordForm_quatJVec, complexCliffordForm_complexJVec]

variable (p) in
/-- **The algebra automorphism `𝒦` of `ℂ_{4p}` extending `K`** [BDeSLS20, p. 18]. -/
def cliffordQKD : ℂℓ →ₐ[ℂ] ℂℓ := CliffordAlgebra.map (quatKIsometry p)

/-- `𝒥_J ∘ 𝒥 = −𝒦` on vectors. -/
private theorem cliffordQJD_cliffordJD_ι (v : Fin (p + p + (p + p)) → ℂ) :
    cliffordQJD p (cliffordJD (p + p) (ιQ v)) = -cliffordQKD p (ιQ v) := by
  rw [cliffordJD_ι, cliffordQJD_ι, cliffordQKD, CliffordAlgebra.map_apply_ι, ← map_neg]
  congr 1
  show _ = -(-(quatJVec p (complexJVec (p + p) v)))
  rw [neg_neg]

private theorem cliffordQJD_cliffordJD_cliffordE (k : Fin (p + p + (p + p))) :
    cliffordQJD p (cliffordJD (p + p) (cliffordE k)) = -cliffordQKD p (cliffordE k) :=
  cliffordQJD_cliffordJD_ι _

/-! ### `𝒥_J` on the generators and on the Witt basis -/

private theorem quatJVec_single_xc (j : Fin p) :
    quatJVec p (Pi.single (Fin.castAdd (p + p) (Fin.castAdd p j)) 1) =
      Pi.single (Fin.castAdd (p + p) (Fin.natAdd p j)) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, Pi.single_apply,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | omega | simp

private theorem quatJVec_single_xd (j : Fin p) :
    quatJVec p (Pi.single (Fin.castAdd (p + p) (Fin.natAdd p j)) 1) =
      -Pi.single (Fin.castAdd (p + p) (Fin.castAdd p j)) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, Pi.single_apply, Pi.neg_apply,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | omega | simp

private theorem quatJVec_single_yc (j : Fin p) :
    quatJVec p (Pi.single (Fin.natAdd (p + p) (Fin.castAdd p j)) 1) =
      -Pi.single (Fin.natAdd (p + p) (Fin.natAdd p j)) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, Pi.single_apply, Pi.neg_apply,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | omega | simp

private theorem quatJVec_single_yd (j : Fin p) :
    quatJVec p (Pi.single (Fin.natAdd (p + p) (Fin.natAdd p j)) 1) =
      Pi.single (Fin.natAdd (p + p) (Fin.castAdd p j)) 1 := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    simp only [quatJVec_xc, quatJVec_xd, quatJVec_yc, quatJVec_yd, Pi.single_apply,
      Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] <;>
    split_ifs <;> first | omega | simp

/-- `𝒥_J[e_{x(cⱼ)}] = e_{x(dⱼ)}`. -/
private theorem cliffordQJD_cliffordE_xc (j : Fin p) :
    cliffordQJD p (cliffordE (Fin.castAdd (p + p) (Fin.castAdd p j))) =
      cliffordE (Fin.castAdd (p + p) (Fin.natAdd p j)) := by
  rw [cliffordE, cliffordQJD_ι, quatJVec_single_xc, cliffordE]

/-- `𝒥_J[e_{x(dⱼ)}] = −e_{x(cⱼ)}`. -/
private theorem cliffordQJD_cliffordE_xd (j : Fin p) :
    cliffordQJD p (cliffordE (Fin.castAdd (p + p) (Fin.natAdd p j))) =
      -cliffordE (Fin.castAdd (p + p) (Fin.castAdd p j)) := by
  rw [cliffordE, cliffordQJD_ι, quatJVec_single_xd, map_neg, cliffordE]

/-- `𝒥_J[e_{y(cⱼ)}] = −e_{y(dⱼ)}`. -/
private theorem cliffordQJD_cliffordE_yc (j : Fin p) :
    cliffordQJD p (cliffordE (Fin.natAdd (p + p) (Fin.castAdd p j))) =
      -cliffordE (Fin.natAdd (p + p) (Fin.natAdd p j)) := by
  rw [cliffordE, cliffordQJD_ι, quatJVec_single_yc, map_neg, cliffordE]

/-- `𝒥_J[e_{y(dⱼ)}] = e_{y(cⱼ)}`. -/
private theorem cliffordQJD_cliffordE_yd (j : Fin p) :
    cliffordQJD p (cliffordE (Fin.natAdd (p + p) (Fin.natAdd p j))) =
      cliffordE (Fin.natAdd (p + p) (Fin.castAdd p j)) := by
  rw [cliffordE, cliffordQJD_ι, quatJVec_single_yd, cliffordE]

/-- **`𝒥_J[𝔣_{cⱼ}] = −𝔣†_{dⱼ}`** [BDeSLS20, p. 18] (`z^J = Σⱼ(z_{dⱼ}𝔣†_{cⱼ} − z_{cⱼ}𝔣†_{dⱼ})`). -/
theorem cliffordQJD_wittD_castAdd (j : Fin p) :
    cliffordQJD p (wittD (p + p) (Fin.castAdd p j)) = -wittDaggerD (p + p) (Fin.natAdd p j) := by
  simp only [wittD, wittDaggerD, map_smul, map_sub, cliffordQJD_cliffordE_xc,
    cliffordQJD_cliffordE_yc, neg_neg]
  module

/-- **`𝒥_J[𝔣_{dⱼ}] = 𝔣†_{cⱼ}`** [BDeSLS20, p. 18]. -/
private theorem cliffordQJD_wittD_natAdd (j : Fin p) :
    cliffordQJD p (wittD (p + p) (Fin.natAdd p j)) = wittDaggerD (p + p) (Fin.castAdd p j) := by
  simp only [wittD, wittDaggerD, map_smul, map_sub, cliffordQJD_cliffordE_xd,
    cliffordQJD_cliffordE_yd]
  module

/-- **`𝒥_J[𝔣†_{cⱼ}] = −𝔣_{dⱼ}`** [BDeSLS20, p. 18]. -/
private theorem cliffordQJD_wittDaggerD_castAdd (j : Fin p) :
    cliffordQJD p (wittDaggerD (p + p) (Fin.castAdd p j)) = -wittD (p + p) (Fin.natAdd p j) := by
  simp only [wittD, wittDaggerD, map_smul, map_neg, map_add, cliffordQJD_cliffordE_xc,
    cliffordQJD_cliffordE_yc]
  module

/-- **`𝒥_J[𝔣†_{dⱼ}] = 𝔣_{cⱼ}`** [BDeSLS20, p. 18]. -/
private theorem cliffordQJD_wittDaggerD_natAdd (j : Fin p) :
    cliffordQJD p (wittDaggerD (p + p) (Fin.natAdd p j)) = wittD (p + p) (Fin.castAdd p j) := by
  simp only [wittD, wittDaggerD, map_smul, map_neg, map_add, cliffordQJD_cliffordE_xd,
    cliffordQJD_cliffordE_yd]
  module

/-- **`𝒥_J[β] = Σⱼ𝔣ⱼ𝔣ⱼ†`** for `β = Σⱼ𝔣ⱼ†𝔣ⱼ`. -/
theorem cliffordQJD_spinEulerD :
    cliffordQJD p (spinEulerD (p + p)) = spinEulerPrintedD (p + p) := by
  rw [spinEulerD, spinEulerPrintedD, map_sum, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [map_mul, cliffordQJD_wittD_castAdd, cliffordQJD_wittD_natAdd,
    cliffordQJD_wittDaggerD_castAdd, cliffordQJD_wittDaggerD_natAdd, neg_mul_neg]
  abel

/-- **`𝒥_J[β] = 2p − β`** [BDeSLS20, p. 19]. -/
theorem cliffordQJD_spinEulerD_eq :
    cliffordQJD p (spinEulerD (p + p)) = ((p + p : ℕ) : ℂ) • (1 : ℂℓ) - spinEulerD (p + p) := by
  have h := two_spinEulerPrintedD_sub (n := p + p)
  rw [sub_eq_iff_eq_add] at h
  rw [cliffordQJD_spinEulerD]
  refine smul_right_injective ℂℓ (two_ne_zero (α := ℂ)) ?_
  simp only
  rw [h]
  module

/-! ### The `J`-operators and `J`-kernels -/

variable (p) in
/-- **`∂_J = Σₖ J[eₖ]∂ₖ`** [BDeSLS20, p. 18]. -/
def quatDiracJD : CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p)) :=
  twistDiracD (cliffordQJD p)

variable (p) in
/-- **`∂_K = Σₖ K[eₖ]∂ₖ`** [BDeSLS20, p. 18]. -/
def quatDiracKD : CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p)) :=
  twistDiracD (cliffordQKD p)

variable (p) in
/-- **`E_J = 𝒥_J[E]`** [BDeSLS20, p. 19]. -/
def quatFundamentalSolutionJD : CliffordDist (p + p + (p + p)) :=
  mapD (cliffordQJD p) (fundamentalSolutionD _)

variable (p) in
/-- **`E_K = 𝒦[E]`** [BDeSLS20, p. 19]. -/
def quatFundamentalSolutionKD : CliffordDist (p + p + (p + p)) :=
  mapD (cliffordQKD p) (fundamentalSolutionD _)

/-- **`∂_J E_J = δ`** [BDeSLS20, p. 19]. -/
theorem quatDiracJD_quatFundamentalSolutionJD (hp : 0 < p) :
    quatDiracJD p (quatFundamentalSolutionJD p) = deltaD _ := by
  rw [quatDiracJD, quatFundamentalSolutionJD, twistDiracD_mapD,
    diracD_fundamentalSolutionD (by omega), mapD_deltaD]

/-- **`∂_K E_K = δ`** [BDeSLS20, p. 19]. -/
theorem quatDiracKD_quatFundamentalSolutionKD (hp : 0 < p) :
    quatDiracKD p (quatFundamentalSolutionKD p) = deltaD _ := by
  rw [quatDiracKD, quatFundamentalSolutionKD, twistDiracD_mapD,
    diracD_fundamentalSolutionD (by omega), mapD_deltaD]

/-- `∂_{𝒥_J∘𝒥} = −∂_K`. -/
theorem twistDiracD_cliffordQJD_comp :
    twistDiracD ((cliffordQJD p).comp (cliffordJD (p + p))) = -quatDiracKD p := by
  ext T φ
  simp [twistDiracD, quatDiracKD, cliffordQJD_cliffordJD_cliffordE]

/-- `(𝒥_J∘𝒥)[E] = −E_K`. -/
private theorem mapD_cliffordQJD_comp_fundamentalSolutionD :
    mapD ((cliffordQJD p).comp (cliffordJD (p + p))) (fundamentalSolutionD _) =
      -quatFundamentalSolutionKD p := by
  rw [quatFundamentalSolutionKD, fundamentalSolutionD_eq_famKernelD, mapD_famKernelD,
    mapD_famKernelD, ← famKernelD_neg]
  congr 1
  funext k
  exact cliffordQJD_cliffordJD_cliffordE k

variable (p) in
/-- **`E^J = 𝒥_J[𝓔]`** [BDeSLS20, p. 19], the image of the Hermitean kernel `𝓔 = −(E + iE|)`. -/
def quatKernelD : CliffordDist (p + p + (p + p)) := mapD (cliffordQJD p) (hermKernelD (p + p))

variable (p) in
/-- **`E^{†J} = 𝒥_J[𝓔†]`** [BDeSLS20, p. 19]. -/
def quatKernelDaggerD : CliffordDist (p + p + (p + p)) :=
  mapD (cliffordQJD p) (hermKernelDaggerD (p + p))

/-- **`E^J = −E_J + iE_K`** [BDeSLS20, p. 19]. -/
theorem quatKernelD_eq :
    quatKernelD p = -quatFundamentalSolutionJD p + Complex.I • quatFundamentalSolutionKD p := by
  rw [quatKernelD, hermKernelD, twistedFundamentalSolutionD, map_neg, map_add, map_smul, mapD_mapD,
    mapD_cliffordQJD_comp_fundamentalSolutionD, ← quatFundamentalSolutionJD]
  module

/-- **`E^{†J} = E_J + iE_K`** [BDeSLS20, p. 19]. -/
theorem quatKernelDaggerD_eq :
    quatKernelDaggerD p = quatFundamentalSolutionJD p + Complex.I • quatFundamentalSolutionKD p := by
  rw [quatKernelDaggerD, hermKernelDaggerD, twistedFundamentalSolutionD, map_sub, map_smul,
    mapD_mapD, mapD_cliffordQJD_comp_fundamentalSolutionD, ← quatFundamentalSolutionJD]
  module

variable (p) in
/-- **`∂_z^J = 𝒥_J[∂_Z] = −¼(∂_J − i∂_{𝒥_J∘𝒥})`** [BDeSLS20, p. 18]. -/
def quatDiracZD : CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p)) :=
  (-(1 / 4 : ℂ)) • (twistDiracD (cliffordQJD p) -
    Complex.I • twistDiracD ((cliffordQJD p).comp (cliffordJD (p + p))))

variable (p) in
/-- **`∂_z^{†J} = 𝒥_J[∂_{Z†}] = ¼(∂_J + i∂_{𝒥_J∘𝒥})`** [BDeSLS20, p. 18]. -/
def quatDiracZDaggerD : CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p)) :=
  (1 / 4 : ℂ) • (twistDiracD (cliffordQJD p) +
    Complex.I • twistDiracD ((cliffordQJD p).comp (cliffordJD (p + p))))

/-- **`∂_z^J = −¼(∂_J + i∂_K)`**, i.e. `−¼(J + iK)[∂]` [BDeSLS20, p. 18]. -/
theorem quatDiracZD_eq :
    quatDiracZD p = (-(1 / 4 : ℂ)) • (quatDiracJD p + Complex.I • quatDiracKD p) := by
  rw [quatDiracZD, twistDiracD_cliffordQJD_comp, quatDiracJD, smul_neg, sub_neg_eq_add]

/-- **`∂_z^{†J} = ¼(∂_J − i∂_K)`**, i.e. `¼(J − iK)[∂]` [BDeSLS20, p. 18]. -/
theorem quatDiracZDaggerD_eq :
    quatDiracZDaggerD p = (1 / 4 : ℂ) • (quatDiracJD p - Complex.I • quatDiracKD p) := by
  rw [quatDiracZDaggerD, twistDiracD_cliffordQJD_comp, quatDiracJD, smul_neg, ← sub_eq_add_neg]

/-- **`∂_z^J 𝒥_J[T] = 𝒥_J[∂_Z T]`**. -/
private theorem quatDiracZD_mapD (T : CliffordDist (p + p + (p + p))) :
    quatDiracZD p (mapD (cliffordQJD p) T) = mapD (cliffordQJD p) (hDiracZD (p + p) T) := by
  simp only [quatDiracZD, hDiracZD, LinearMap.smul_apply, LinearMap.sub_apply, twistDiracD_mapD,
    twistDiracD_comp_mapD, twistDiracD_cliffordJD, map_smul, map_sub]

/-- **`∂_z^{†J} 𝒥_J[T] = 𝒥_J[∂_{Z†} T]`**. -/
private theorem quatDiracZDaggerD_mapD (T : CliffordDist (p + p + (p + p))) :
    quatDiracZDaggerD p (mapD (cliffordQJD p) T) =
      mapD (cliffordQJD p) (hDiracZDaggerD (p + p) T) := by
  simp only [quatDiracZDaggerD, hDiracZDaggerD, LinearMap.smul_apply, LinearMap.add_apply,
    twistDiracD_mapD, twistDiracD_comp_mapD, twistDiracD_cliffordJD, map_smul, map_add]

variable (p) in
/-- **`Fp z^{†J}z^J/|z|^{4p+2} = 𝒥_J[Fp Z†Z/|Z|^{4p+2}]`** [BDeSLS20, p. 19]. -/
def fpZdZJ : CliffordDist (p + p + (p + p)) := mapD (cliffordQJD p) (fpZdZ (p + p))

variable (p) in
/-- **`Fp z^J z^{†J}/|z|^{4p+2} = 𝒥_J[Fp ZZ†/|Z|^{4p+2}]`** [BDeSLS20, p. 19]. -/
def fpZZdJ : CliffordDist (p + p + (p + p)) := mapD (cliffordQJD p) (fpZZd (p + p))

/-! ### The displays of p. 19 -/

/-- **[BDeSLS20, p. 19]**: `∂_z^J E^J = (1/2p)(2p − β)δ + (2/a_{4p})(2p − β) Fp 1/|z|^{4p}
− (2/a_{4p})(2p) Fp z^{†J}z^J/|z|^{4p+2}`. -/
theorem quatDiracZD_quatKernelD (hp : 0 < p) :
    quatDiracZD p (quatKernelD p) =
      (1 / ((p + p : ℕ) : ℂ)) •
          lmulD (((p + p : ℕ) : ℂ) • 1 - spinEulerD (p + p)) (deltaD _) +
        (2 / sphereArea (p + p + (p + p)) : ℂ) •
          lmulD (((p + p : ℕ) : ℂ) • 1 - spinEulerD (p + p))
            (distT (p + p + (p + p)) (-((p + p + (p + p) : ℕ) : ℂ))) -
        (2 / sphereArea (p + p + (p + p)) * ((p + p : ℕ) : ℂ) : ℂ) • fpZdZJ p := by
  rw [quatKernelD, quatDiracZD_mapD, hDiracZD_hermKernelD (by omega)]
  simp only [map_add, map_sub, map_smul, mapD_lmulD, mapD_deltaD, mapD_distT,
    cliffordQJD_spinEulerD_eq, fpZdZJ]

/-- **[BDeSLS20, p. 19]**: `∂_z^{†J} E^{†J} = (1/2p)βδ + (2/a_{4p})β Fp 1/|z|^{4p}
− (2/a_{4p})(2p) Fp z^J z^{†J}/|z|^{4p+2}`. -/
theorem quatDiracZDaggerD_quatKernelDaggerD (hp : 0 < p) :
    quatDiracZDaggerD p (quatKernelDaggerD p) =
      (1 / ((p + p : ℕ) : ℂ)) • lmulD (spinEulerD (p + p)) (deltaD _) +
        (2 / sphereArea (p + p + (p + p)) : ℂ) •
          lmulD (spinEulerD (p + p)) (distT (p + p + (p + p)) (-((p + p + (p + p) : ℕ) : ℂ))) -
        (2 / sphereArea (p + p + (p + p)) * ((p + p : ℕ) : ℂ) : ℂ) • fpZZdJ p := by
  rw [quatKernelDaggerD, quatDiracZDaggerD_mapD, hDiracZDaggerD_hermKernelDaggerD (by omega)]
  simp only [map_add, map_sub, map_smul, mapD_lmulD, mapD_deltaD, mapD_distT, map_one,
    cliffordQJD_spinEulerD_eq, sub_sub_cancel, fpZZdJ]

/-- **[BDeSLS20, p. 19]**: `∂_z^{†J} E^J = 0`. -/
private theorem quatDiracZDaggerD_quatKernelD (hp : 0 < p) : quatDiracZDaggerD p (quatKernelD p) = 0 := by
  rw [quatKernelD, quatDiracZDaggerD_mapD, hDiracZDaggerD_hermKernelD (by omega), map_zero]

/-- **[BDeSLS20, p. 19]**: `∂_z^J E^{†J} = 0`. -/
private theorem quatDiracZD_quatKernelDaggerD (hp : 0 < p) : quatDiracZD p (quatKernelDaggerD p) = 0 := by
  rw [quatKernelDaggerD, quatDiracZD_mapD, hDiracZD_hermKernelDaggerD (by omega), map_zero]

/-- **[BDeSLS20, p. 19]**: `∂_z^J E^J + ∂_z^{†J} E^{†J} = δ`, and `∂_z^J E^{†J} + ∂_z^{†J} E^J = 0`. -/
theorem quatDiracZ_quatKernel (hp : 0 < p) :
    quatDiracZD p (quatKernelD p) + quatDiracZDaggerD p (quatKernelDaggerD p) = deltaD _ ∧
      quatDiracZD p (quatKernelDaggerD p) + quatDiracZDaggerD p (quatKernelD p) = 0 := by
  obtain ⟨h1, h2⟩ := hermDiracMatrix_hermKernelD' (n := p + p) (by omega)
  rw [quatKernelD, quatKernelDaggerD, quatDiracZD_mapD, quatDiracZD_mapD, quatDiracZDaggerD_mapD,
    quatDiracZDaggerD_mapD, ← map_add, ← map_add, h1, h2, mapD_deltaD, map_zero]
  exact ⟨rfl, rfl⟩

/-! ### `4 ∂_z^J∂_z^{†J} + 4 ∂_z^{†J}∂_z^J = Δ` -/

private theorem cliffordQJD_four (y : ℂℓ) :
    cliffordQJD p (cliffordQJD p (cliffordQJD p (cliffordQJD p y))) = y := by
  have h : ((cliffordQJD p).comp (cliffordQJD p)).comp ((cliffordQJD p).comp (cliffordQJD p)) =
      AlgHom.id ℂ ℂℓ := by
    ext v
    simp [cliffordQJD_ι, quatJVec_quatJVec]
  exact AlgHom.congr_fun h y

private theorem exists_mapD_cliffordQJD_eq (T : CliffordDist (p + p + (p + p))) :
    ∃ S, mapD (cliffordQJD p) S = T :=
  ⟨mapD (cliffordQJD p) (mapD (cliffordQJD p) (mapD (cliffordQJD p) T)), by
    ext φ; exact cliffordQJD_four _⟩

/-- **`4(∂_z^J∂_z^{†J} + ∂_z^{†J}∂_z^J) = Δ`** and **`4(∂_z^J∂_z^J + ∂_z^{†J}∂_z^{†J}) = 0`**
[BDeSLS20, p. 20], by transfer of `four_hermDiracMatrix_mul_dagger` along `𝒥_J` (`𝒥_J⁴ = 1`). -/
theorem four_quatDiracZ_mul_dagger (T : CliffordDist (p + p + (p + p))) :
    (4 : ℂ) • (quatDiracZD p (quatDiracZDaggerD p T) + quatDiracZDaggerD p (quatDiracZD p T)) =
        lapD T ∧
      (4 : ℂ) • (quatDiracZD p (quatDiracZD p T) + quatDiracZDaggerD p (quatDiracZDaggerD p T)) =
        0 := by
  obtain ⟨S, rfl⟩ := exists_mapD_cliffordQJD_eq T
  obtain ⟨h1, h2⟩ := four_hermDiracMatrix_mul_dagger (n := p + p) S
  simp only [quatDiracZD_mapD, quatDiracZDaggerD_mapD]
  rw [← map_add, ← map_smul, h1, ← map_add, ← map_smul, h2, mapD_lapD, map_zero]
  exact ⟨rfl, rfl⟩

/-! ### (26)–(27): the block-diagonal matrix operator -/

variable (p) in
/-- **The block-diagonal matrix operator** `D_{(z,z^J)} = diag([[∂_z, ∂_z†], [∂_z†, ∂_z]],
[[∂_z^J, ∂_z^{†J}], [∂_z^{†J}, ∂_z^J]])` of [BDeSLS20, (26), p. 20]. -/
def quatBlockDiracMatrix :
    Matrix (Fin 4) (Fin 4) (CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p))) :=
  !![hDiracZD (p + p), hDiracZDaggerD (p + p), 0, 0;
    hDiracZDaggerD (p + p), hDiracZD (p + p), 0, 0;
    0, 0, quatDiracZD p, quatDiracZDaggerD p;
    0, 0, quatDiracZDaggerD p, quatDiracZD p]

variable (p) in
/-- **The conjugate transpose** `D_{(z,z^J)}†`, `(D†)ᵢⱼ = (Dⱼᵢ)†`, `(∂_z)† = ∂_z†`,
`(∂_z^J)† = ∂_z^{†J}` [BDeSLS20, p. 20]. -/
def quatBlockDiracMatrixDagger :
    Matrix (Fin 4) (Fin 4) (CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p))) :=
  !![hDiracZDaggerD (p + p), hDiracZD (p + p), 0, 0;
    hDiracZD (p + p), hDiracZDaggerD (p + p), 0, 0;
    0, 0, quatDiracZDaggerD p, quatDiracZD p;
    0, 0, quatDiracZD p, quatDiracZDaggerD p]

variable (p) in
/-- **The block-diagonal matrix kernel** `E = diag([[E, E†], [E†, E]], [[E^J, E^{†J}],
[E^{†J}, E^J]])` of [BDeSLS20, (26), p. 20]. -/
def quatBlockKernelMatrix : Matrix (Fin 4) (Fin 4) (CliffordDist (p + p + (p + p))) :=
  !![hermKernelD (p + p), hermKernelDaggerD (p + p), 0, 0;
    hermKernelDaggerD (p + p), hermKernelD (p + p), 0, 0;
    0, 0, quatKernelD p, quatKernelDaggerD p;
    0, 0, quatKernelDaggerD p, quatKernelD p]

/-- **[BDeSLS20, (27), p. 20]**: `D_{(z,z^J)} E = δ`, entrywise
`Σₖ Dᵢₖ Eₖⱼ = δᵢⱼ δ`. -/
theorem quatBlockDiracMatrix_mul_kernel (hp : 0 < p) (i j : Fin 4) :
    ∑ k, quatBlockDiracMatrix p i k (quatBlockKernelMatrix p k j) =
      if i = j then deltaD _ else 0 := by
  obtain ⟨h1, h2⟩ := hermDiracMatrix_hermKernelD' (n := p + p) (by omega)
  obtain ⟨h3, h4⟩ := quatDiracZ_quatKernel hp
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, quatBlockDiracMatrix, quatBlockKernelMatrix] <;>
    first
      | linear_combination (norm := module) h1
      | linear_combination (norm := module) h2
      | linear_combination (norm := module) h3
      | linear_combination (norm := module) h4

/-- **[BDeSLS20, p. 20]**: `4 D_{(z,z^J)} D_{(z,z^J)}† = Δ`, entrywise
`4 Σₖ Dᵢₖ (D†)ₖⱼ T = δᵢⱼ ΔT`. -/
theorem four_quatBlockDiracMatrix_mul_dagger (i j : Fin 4) (T : CliffordDist (p + p + (p + p))) :
    (4 : ℂ) • ∑ k, quatBlockDiracMatrix p i k (quatBlockDiracMatrixDagger p k j T) =
      if i = j then lapD T else 0 := by
  obtain ⟨h1, h2⟩ := four_hermDiracMatrix_mul_dagger (n := p + p) T
  obtain ⟨h3, h4⟩ := four_quatDiracZ_mul_dagger T
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, quatBlockDiracMatrix, quatBlockDiracMatrixDagger] <;>
    first
      | linear_combination (norm := module) h1
      | linear_combination (norm := module) h2
      | linear_combination (norm := module) h3
      | linear_combination (norm := module) h4

/-! ### The `4 × 4` matrices of pp. 19–20 -/

/-- The relations of `x, 𝒥x, Jx, J𝒥x` in `ℂ_{4p}`: mutually anticommuting, of equal square. -/
private theorem polar_complexJVec (x : Fin (p + p + (p + p)) → ℂ) :
    QuadraticMap.polar 𝒬 x (complexJVec (p + p) x) = 0 :=
  polar_self_map_eq_zero _ complexCliffordForm_complexJVec complexJVec_complexJVec x

private theorem polar_quatJVec (x : Fin (p + p + (p + p)) → ℂ) :
    QuadraticMap.polar 𝒬 x (quatJVec p x) = 0 :=
  polar_self_map_eq_zero _ complexCliffordForm_quatJVec quatJVec_quatJVec x

private theorem polar_quatJVec_complexJVec (x : Fin (p + p + (p + p)) → ℂ) :
    QuadraticMap.polar 𝒬 x (quatJVec p (complexJVec (p + p) x)) = 0 :=
  polar_self_map_eq_zero (quatJVec p ∘ₗ complexJVec (p + p))
    (fun v => by simp [complexCliffordForm_quatJVec, complexCliffordForm_complexJVec])
    (fun v => by
      simp only [LinearMap.comp_apply, quatJVec_complexJVec, map_neg, complexJVec_complexJVec,
        quatJVec_quatJVec, neg_neg])
    x

private theorem quat_r10 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ (complexJVec (p + p) x) * ιQ x = -(ιQ x * ιQ (complexJVec (p + p) x)) :=
  ι_anticomm_of_polar (polar_complexJVec x)

private theorem quat_r20 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ (quatJVec p x) * ιQ x = -(ιQ x * ιQ (quatJVec p x)) :=
  ι_anticomm_of_polar (polar_quatJVec x)

private theorem quat_r30 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ (quatJVec p (complexJVec (p + p) x)) * ιQ x =
      -(ιQ x * ιQ (quatJVec p (complexJVec (p + p) x))) :=
  ι_anticomm_of_polar (polar_quatJVec_complexJVec x)

private theorem quat_r21 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ (quatJVec p x) * ιQ (complexJVec (p + p) x) =
      -(ιQ (complexJVec (p + p) x) * ιQ (quatJVec p x)) := by
  refine ι_anticomm_of_polar ?_
  have h := polar_map_eq (quatJVec p) complexCliffordForm_quatJVec (complexJVec (p + p) x)
    (quatJVec p x)
  rw [quatJVec_quatJVec, QuadraticMap.polar_neg_right,
    QuadraticMap.polar_comm _ (quatJVec p (complexJVec (p + p) x)) x,
    polar_quatJVec_complexJVec, neg_zero] at h
  exact h.symm

private theorem quat_r31 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ (quatJVec p (complexJVec (p + p) x)) * ιQ (complexJVec (p + p) x) =
      -(ιQ (complexJVec (p + p) x) * ιQ (quatJVec p (complexJVec (p + p) x))) :=
  ι_anticomm_of_polar (polar_quatJVec _)

private theorem quat_r32 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ (quatJVec p (complexJVec (p + p) x)) * ιQ (quatJVec p x) =
      -(ιQ (quatJVec p x) * ιQ (quatJVec p (complexJVec (p + p) x))) := by
  refine ι_anticomm_of_polar ?_
  rw [polar_map_eq (quatJVec p) complexCliffordForm_quatJVec, polar_complexJVec]

private theorem quat_s0 (x : Fin (p + p + (p + p)) → ℂ) :
    ιQ x * ιQ x = algebraMap ℂ ℂℓ (𝒬 x) :=
  CliffordAlgebra.ι_sq_scalar _ _

/-! Coefficient families of the four operators and kernels. -/

private theorem hDiracZD_eq_fam : hDiracZD (p + p) =
    famDiracD ((-(1 / 4 : ℂ)) • ((fun k => cliffordE k) -
      Complex.I • fun k => cliffordJD (p + p) (cliffordE k))) := by
  rw [famDiracD_smul, famDiracD_sub, famDiracD_smul]; rfl

private theorem hDiracZDaggerD_eq_fam : hDiracZDaggerD (p + p) =
    famDiracD ((1 / 4 : ℂ) • ((fun k => cliffordE k) +
      Complex.I • fun k => cliffordJD (p + p) (cliffordE k))) := by
  rw [famDiracD_smul, famDiracD_add, famDiracD_smul]; rfl

private theorem quatDiracZD_eq_fam : quatDiracZD p =
    famDiracD ((-(1 / 4 : ℂ)) • ((fun k => cliffordQJD p (cliffordE k)) -
      Complex.I • fun k => cliffordQJD p (cliffordJD (p + p) (cliffordE k)))) := by
  rw [famDiracD_smul, famDiracD_sub, famDiracD_smul]; rfl

private theorem quatDiracZDaggerD_eq_fam : quatDiracZDaggerD p =
    famDiracD ((1 / 4 : ℂ) • ((fun k => cliffordQJD p (cliffordE k)) +
      Complex.I • fun k => cliffordQJD p (cliffordJD (p + p) (cliffordE k)))) := by
  rw [famDiracD_smul, famDiracD_add, famDiracD_smul]; rfl

private theorem hermKernelD_eq_fam : hermKernelD (p + p) =
    famKernelD (-((fun k => cliffordE k) + Complex.I • fun k => cliffordJD (p + p) (cliffordE k))) := by
  rw [hermKernelD, twistedFundamentalSolutionD, fundamentalSolutionD_eq_famKernelD, mapD_famKernelD,
    famKernelD_neg, famKernelD_add, famKernelD_smul]

private theorem hermKernelDaggerD_eq_fam : hermKernelDaggerD (p + p) =
    famKernelD ((fun k => cliffordE k) - Complex.I • fun k => cliffordJD (p + p) (cliffordE k)) := by
  rw [hermKernelDaggerD, twistedFundamentalSolutionD, fundamentalSolutionD_eq_famKernelD,
    mapD_famKernelD, famKernelD_sub, famKernelD_smul]

private theorem quatKernelD_eq_fam : quatKernelD p =
    famKernelD (-((fun k => cliffordQJD p (cliffordE k)) +
      Complex.I • fun k => cliffordQJD p (cliffordJD (p + p) (cliffordE k)))) := by
  rw [quatKernelD, hermKernelD_eq_fam, mapD_famKernelD]
  congr 1
  funext k
  simp

private theorem quatKernelDaggerD_eq_fam : quatKernelDaggerD p =
    famKernelD ((fun k => cliffordQJD p (cliffordE k)) -
      Complex.I • fun k => cliffordQJD p (cliffordJD (p + p) (cliffordE k))) := by
  rw [quatKernelDaggerD, hermKernelDaggerD_eq_fam, mapD_famKernelD]
  congr 1
  funext k
  simp

/-- Evaluate the coefficient families at `x`, expand, and normal-order `x, 𝒥x, Jx, J𝒥x`. -/
local macro "quat_symbol" : tactic => `(tactic| (
  intro x
  simp only [map_add, map_sub, map_smul, map_neg, vecEval_comp, vecEval_cliffordE, cliffordJD_ι,
    cliffordQJD_ι]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm,
    quat_r10, quat_r20, quat_r30, quat_r21, quat_r31, quat_r32, quat_s0,
    complexCliffordForm_complexJVec, complexCliffordForm_quatJVec]
  match_scalars <;> i_close))

/-- `(DEᵀ)₁₂ = ∂_z E^{†J} + ∂_z† E + ∂_z^J E† + ∂_z^{†J} E^J = 0`. -/
private theorem quatDirac_kernel_off₁ (hp : 0 < p) :
    hDiracZD (p + p) (quatKernelDaggerD p) + hDiracZDaggerD (p + p) (hermKernelD (p + p)) +
      quatDiracZD p (hermKernelDaggerD (p + p)) + quatDiracZDaggerD p (quatKernelD p) = 0 := by
  rw [hDiracZD_eq_fam, hDiracZDaggerD_eq_fam, quatDiracZD_eq_fam, quatDiracZDaggerD_eq_fam,
    hermKernelD_eq_fam, hermKernelDaggerD_eq_fam, quatKernelD_eq_fam, quatKernelDaggerD_eq_fam]
  exact four_famDiracD_famKernelD_eq_zero (by omega) _ _ _ _ _ _ _ _ (by quat_symbol)

/-- `(DEᵀ)₁₃ = ∂_z E^J + ∂_z† E^{†J} + ∂_z^J E + ∂_z^{†J} E† = 0`. -/
private theorem quatDirac_kernel_off₂ (hp : 0 < p) :
    hDiracZD (p + p) (quatKernelD p) + hDiracZDaggerD (p + p) (quatKernelDaggerD p) +
      quatDiracZD p (hermKernelD (p + p)) + quatDiracZDaggerD p (hermKernelDaggerD (p + p)) = 0 := by
  rw [hDiracZD_eq_fam, hDiracZDaggerD_eq_fam, quatDiracZD_eq_fam, quatDiracZDaggerD_eq_fam,
    hermKernelD_eq_fam, hermKernelDaggerD_eq_fam, quatKernelD_eq_fam, quatKernelDaggerD_eq_fam]
  exact four_famDiracD_famKernelD_eq_zero (by omega) _ _ _ _ _ _ _ _ (by quat_symbol)

/-- `(DEᵀ)₁₄ = ∂_z E† + ∂_z† E^J + ∂_z^J E^{†J} + ∂_z^{†J} E = 0`. -/
private theorem quatDirac_kernel_off₃ (hp : 0 < p) :
    hDiracZD (p + p) (hermKernelDaggerD (p + p)) + hDiracZDaggerD (p + p) (quatKernelD p) +
      quatDiracZD p (quatKernelDaggerD p) + quatDiracZDaggerD p (hermKernelD (p + p)) = 0 := by
  rw [hDiracZD_eq_fam, hDiracZDaggerD_eq_fam, quatDiracZD_eq_fam, quatDiracZDaggerD_eq_fam,
    hermKernelD_eq_fam, hermKernelDaggerD_eq_fam, quatKernelD_eq_fam, quatKernelDaggerD_eq_fam]
  exact four_famDiracD_famKernelD_eq_zero (by omega) _ _ _ _ _ _ _ _ (by quat_symbol)

/-- `(DD†)₁₂ = ∂_z∂_z^J + ∂_z†∂_z† + ∂_z^J∂_z + ∂_z^{†J}∂_z^{†J} = 0`. -/
private theorem quatDirac_dagger_off₁ (T : CliffordDist (p + p + (p + p))) :
    hDiracZD (p + p) (quatDiracZD p T) + hDiracZDaggerD (p + p) (hDiracZDaggerD (p + p) T) +
      quatDiracZD p (hDiracZD (p + p) T) + quatDiracZDaggerD p (quatDiracZDaggerD p T) = 0 := by
  rw [hDiracZD_eq_fam, hDiracZDaggerD_eq_fam, quatDiracZD_eq_fam, quatDiracZDaggerD_eq_fam]
  exact four_famDiracD_famDiracD_eq_zero _ _ _ _ _ _ _ _ (by quat_symbol) T

/-- `(DD†)₁₃ = ∂_z∂_z^{†J} + ∂_z†∂_z^J + ∂_z^J∂_z† + ∂_z^{†J}∂_z = 0`. -/
private theorem quatDirac_dagger_off₂ (T : CliffordDist (p + p + (p + p))) :
    hDiracZD (p + p) (quatDiracZDaggerD p T) + hDiracZDaggerD (p + p) (quatDiracZD p T) +
      quatDiracZD p (hDiracZDaggerD (p + p) T) + quatDiracZDaggerD p (hDiracZD (p + p) T) = 0 := by
  rw [hDiracZD_eq_fam, hDiracZDaggerD_eq_fam, quatDiracZD_eq_fam, quatDiracZDaggerD_eq_fam]
  exact four_famDiracD_famDiracD_eq_zero _ _ _ _ _ _ _ _ (by quat_symbol) T

/-- `(DD†)₁₄ = ∂_z∂_z + ∂_z†∂_z^{†J} + ∂_z^J∂_z^J + ∂_z^{†J}∂_z† = 0`. -/
private theorem quatDirac_dagger_off₃ (T : CliffordDist (p + p + (p + p))) :
    hDiracZD (p + p) (hDiracZD (p + p) T) + hDiracZDaggerD (p + p) (quatDiracZDaggerD p T) +
      quatDiracZD p (quatDiracZD p T) + quatDiracZDaggerD p (hDiracZDaggerD (p + p) T) = 0 := by
  rw [hDiracZD_eq_fam, hDiracZDaggerD_eq_fam, quatDiracZD_eq_fam, quatDiracZDaggerD_eq_fam]
  exact four_famDiracD_famDiracD_eq_zero _ _ _ _ _ _ _ _ (by quat_symbol) T

/-- `(DEᵀ)₁₁ = ∂_z E + ∂_z† E† + ∂_z^J E^J + ∂_z^{†J} E^{†J} = 2δ`. -/
private theorem quatDirac_kernel_diag (hp : 0 < p) :
    hDiracZD (p + p) (hermKernelD (p + p)) + hDiracZDaggerD (p + p) (hermKernelDaggerD (p + p)) +
      quatDiracZD p (quatKernelD p) + quatDiracZDaggerD p (quatKernelDaggerD p) =
        (2 : ℂ) • deltaD _ := by
  linear_combination (norm := module) (hermDiracMatrix_hermKernelD' (n := p + p) (by omega)).1 +
    (quatDiracZ_quatKernel hp).1

/-- `(DD†)₁₁ = ∂_z∂_z† + ∂_z†∂_z + ∂_z^J∂_z^{†J} + ∂_z^{†J}∂_z^J = ½Δ`. -/
private theorem quatDirac_dagger_diag (T : CliffordDist (p + p + (p + p))) :
    (2 : ℂ) • (hDiracZD (p + p) (hDiracZDaggerD (p + p) T) +
      hDiracZDaggerD (p + p) (hDiracZD (p + p) T) + quatDiracZD p (quatDiracZDaggerD p T) +
        quatDiracZDaggerD p (quatDiracZD p T)) = lapD T := by
  have h1 := (four_hermDiracMatrix_mul_dagger (n := p + p) T).1
  have h2 := (four_quatDiracZ_mul_dagger T).1
  linear_combination (norm := module) (1 / 2 : ℂ) • h1 + (1 / 2 : ℂ) • h2

variable (p) in
/-- **The `4 × 4` quaternionic matrix Dirac operator** of [BDeSLS20, p. 19]:
`D = [[∂_z, ∂_z†, ∂_z^J, ∂_z^{†J}], [∂_z^{†J}, ∂_z, ∂_z†, ∂_z^J], [∂_z^J, ∂_z^{†J}, ∂_z, ∂_z†],
[∂_z†, ∂_z^J, ∂_z^{†J}, ∂_z]]`. -/
def quatDiracMatrix :
    Matrix (Fin 4) (Fin 4) (CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p))) :=
  !![hDiracZD (p + p), hDiracZDaggerD (p + p), quatDiracZD p, quatDiracZDaggerD p;
    quatDiracZDaggerD p, hDiracZD (p + p), hDiracZDaggerD (p + p), quatDiracZD p;
    quatDiracZD p, quatDiracZDaggerD p, hDiracZD (p + p), hDiracZDaggerD (p + p);
    hDiracZDaggerD (p + p), quatDiracZD p, quatDiracZDaggerD p, hDiracZD (p + p)]

variable (p) in
/-- **The conjugate transpose `D†`** of `quatDiracMatrix`, `(D†)ᵢⱼ = (Dⱼᵢ)†` with
`(∂_z)† = ∂_z†`, `(∂_z^J)† = ∂_z^{†J}` [BDeSLS20, p. 20]. -/
def quatDiracMatrixDagger :
    Matrix (Fin 4) (Fin 4) (CliffordDist (p + p + (p + p)) →ₗ[ℂ] CliffordDist (p + p + (p + p))) :=
  !![hDiracZDaggerD (p + p), quatDiracZD p, quatDiracZDaggerD p, hDiracZD (p + p);
    hDiracZD (p + p), hDiracZDaggerD (p + p), quatDiracZD p, quatDiracZDaggerD p;
    quatDiracZDaggerD p, hDiracZD (p + p), hDiracZDaggerD (p + p), quatDiracZD p;
    quatDiracZD p, quatDiracZDaggerD p, hDiracZD (p + p), hDiracZDaggerD (p + p)]

variable (p) in
/-- **The `4 × 4` matrix kernel** of [BDeSLS20, p. 20]:
`E = [[E, E†, E^J, E^{†J}], [E^{†J}, E, E†, E^J], [E^J, E^{†J}, E, E†], [E†, E^J, E^{†J}, E]]`. -/
def quatKernelMatrix : Matrix (Fin 4) (Fin 4) (CliffordDist (p + p + (p + p))) :=
  !![hermKernelD (p + p), hermKernelDaggerD (p + p), quatKernelD p, quatKernelDaggerD p;
    quatKernelDaggerD p, hermKernelD (p + p), hermKernelDaggerD (p + p), quatKernelD p;
    quatKernelD p, quatKernelDaggerD p, hermKernelD (p + p), hermKernelDaggerD (p + p);
    hermKernelDaggerD (p + p), quatKernelD p, quatKernelDaggerD p, hermKernelD (p + p)]

/-- **[BDeSLS20, p. 20]**: `D Eᵀ = 2δ`, entrywise `Σₖ Dᵢₖ Eⱼₖ = 2δᵢⱼ δ`. -/
theorem quatDiracMatrix_mul_kernel_transpose (hp : 0 < p) (i j : Fin 4) :
    ∑ k, quatDiracMatrix p i k (quatKernelMatrix p j k) =
      if i = j then (2 : ℂ) • deltaD _ else 0 := by
  have h0 := quatDirac_kernel_diag hp
  have h1 := quatDirac_kernel_off₁ hp
  have h2 := quatDirac_kernel_off₂ hp
  have h3 := quatDirac_kernel_off₃ hp
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, quatDiracMatrix, quatKernelMatrix] <;>
    first
      | linear_combination (norm := module) h0
      | linear_combination (norm := module) h1
      | linear_combination (norm := module) h2
      | linear_combination (norm := module) h3

/-- **[BDeSLS20, p. 20]**: `2 D D† = Δ_{4p}`, entrywise `2 Σₖ Dᵢₖ (D†)ₖⱼ T = δᵢⱼ ΔT`. -/
theorem two_quatDiracMatrix_mul_dagger (i j : Fin 4) (T : CliffordDist (p + p + (p + p))) :
    (2 : ℂ) • ∑ k, quatDiracMatrix p i k (quatDiracMatrixDagger p k j T) =
      if i = j then lapD T else 0 := by
  have h0 := quatDirac_dagger_diag T
  have h1 := congrArg ((2 : ℂ) • ·) (quatDirac_dagger_off₁ T)
  have h2 := congrArg ((2 : ℂ) • ·) (quatDirac_dagger_off₂ T)
  have h3 := congrArg ((2 : ℂ) • ·) (quatDirac_dagger_off₃ T)
  simp only [smul_zero] at h1 h2 h3
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_four, quatDiracMatrix, quatDiracMatrixDagger] <;>
    first
      | linear_combination (norm := module) h0
      | linear_combination (norm := module) h1
      | linear_combination (norm := module) h2
      | linear_combination (norm := module) h3

end Quaternionic

end CliffordAnalysis
