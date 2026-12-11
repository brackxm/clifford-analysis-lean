/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHoweDual
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The Howe decompositions of the Hermitean polynomials

[BDeSES10, (4), (10), (12) and Proposition 2]: the multiplicity-free decompositions behind the
Howe dual pair `(U(n), 𝔰𝔩(1|2))`, read through weight vectors of distinct eigenvalues.

* Linear algebra: independence through the fibres of a map (`iSupIndep_of_fiber`); an
  endomorphism with `∏ᵢ (f − μᵢ) = 0`, `μᵢ` distinct, splits every `f`-stable subspace into its
  eigenspace parts (`eq_iSup_inf_eigenspace`); commuting idempotents `pⱼ` have
  `∏_{i=0}^{|t|} (∑ⱼ pⱼ − i) = 0` (`aeval_sum_idem_nodal`), so **the spin-Euler operator
  `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ` has the eigenvalues `0, …, n`** (`DiracWeylSystem.aeval_spinEuler_nodal`).
* **(4), the bidegree decomposition of the scalar polynomials**: `r² = ∑ zⱼzⱼᶜ` is adjoint to
  `Δ/4 = ∑ ∂_{zⱼ}∂_{zⱼᶜ}` for the Fischer form, so `P_{k,l} = H_{k,l} ⊕⊥ r² P_{k−1,l−1}`
  (`hPolyHarm_little`), `P_{k,l} = ⨁ₚ r^{2p} H_{k−p,l−p}` (`iSup_hPolyRadial`,
  `iSupIndep_hPolyRadial`), and with the independence of the bidegrees (the eigenvalues of `E_z`,
  `E_{zᶜ}`) `ℂ[z, zᶜ] ⊗ A = ⨁_{p,a,b} r^{2p} H_{a,b}` (`iSup_hPolyRadial_eq_top`,
  `iSupIndep_hPolyRadial_all`), for any finite-dimensional `A`, `A = ℂ` being (4).
* **(10) with the spinor degree**: the `h`-monogenics split by the eigenvalue `j` of `β`
  (`hMonPoly_eq_iSup_eigenspace`), `w_s^{(i)}` shifts `β` by a constant (`hzWord_spinEuler`), and
  `P_{k,l} = ⨁ M_{·,·,j} ⊕ ⨁_{s ≥ 1, i, j} w_s^{(i)} M_{·,·,j}` (`iSup_hPolyWordPiece`,
  `iSupIndep_hPolyWordPiece`): the pieces of different length are Fischer-orthogonal, the two
  words of one length are independent (`disjoint_range_hzWord`), and the spinor degrees are
  eigenvalues.
* **Proposition 2**: in a Dirac–Weyl system acting on `M`, for `M₀` `h`-monogenic of degree
  `(a, b)` and spinor degree `k`, `𝕍 = span{w_s^{(i)} M₀}` (`howeModule`) is the direct sum of the
  four `𝔰𝔩(2)`-modules `span{(E⁺)ˡ v}` of the singular vectors `M₀`, `(c₁ z z† − c₂ z† z) M₀`
  (`howeQ`), `z M₀`, `z† M₀` (`howeModule_eq_sup`, (12)): `Z` acts on them by `μ`, `μ`, `μ + ½`,
  `μ − ½`, and the Casimir `H² − 2H + 4XY` of `(2H, E⁺, E⁻)` by `c² − 2c` on a lowest-weight
  module of lowest weight `c` (`IsSlTwoTriple.casimir_of_mem_lowestSpan`), separating `a + b + n`
  from `a + b + n + 2`; so a subspace stable under `z`, `z†`, `∂_z`, `∂_z†` contains the parts of
  each of its vectors (`howe_parts_mem`), a nonzero part gives its singular vector by the
  irreducibility of the `𝔰𝔩(2)`-modules, and the lowering identities give `M₀`: **`𝕍` is
  irreducible** for `c₁ = a + k ≠ 0`, `c₂ = n + b − k ≠ 0` (`eq_howeModule`); `∂_z`, `∂_z†` keep
  `𝕍` (`hDirac_mem_howeModule`), from `[∂_z, E⁺] = ½z†`, `[∂_z†, E⁺] = ½z`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-- **Independence by fibres**: `pᵢ ≤ Q (g i)` with `Q` independent and `p` independent on each
fibre of `g` gives `p` independent. -/
theorem iSupIndep_of_fiber {ι κ R N : Type*} [Ring R] [AddCommGroup N] [Module R N]
    {p : ι → Submodule R N} (g : ι → κ) {Q : κ → Submodule R N} (hQ : iSupIndep Q)
    (hpQ : ∀ i, p i ≤ Q (g i)) (hfib : ∀ c, iSupIndep fun i : {i // g i = c} => p i) :
    iSupIndep p := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hQ ⊢
  intro s v hv h0 i hi
  have hc := hQ (s.image g) (fun c => ∑ j ∈ s with g j = c, v j)
    (fun c _ => Submodule.sum_mem _ fun j hj => by
      obtain ⟨hj', hg⟩ := Finset.mem_filter.1 hj; rw [← hg]; exact hpQ j (hv j hj'))
    (by rw [Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem g hx), h0])
    (g i) (Finset.mem_image_of_mem g hi)
  have hf := hfib (g i)
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hf
  exact hf (s.subtype fun j => g j = g i) (fun x => v x)
    (fun x hx => hv x (Finset.mem_subtype.1 hx))
    (by rw [Finset.sum_subtype_eq_sum_filter]; exact hc) ⟨i, rfl⟩ (Finset.mem_subtype.2 hi)

/-- A polynomial in `f` keeps an `f`-stable submodule. -/
private theorem aeval_mem_of_stable {V : Type*} [AddCommGroup V] [Module ℂ V] {f : Module.End ℂ V}
    {U : Submodule ℂ V} (hU : ∀ v ∈ U, f v ∈ U) (q : Polynomial ℂ) {v : V} (hv : v ∈ U) :
    Polynomial.aeval f q v ∈ U := by
  have hp : ∀ i : ℕ, (f ^ i) v ∈ U := fun i => by
    induction i with
    | zero => simpa using hv
    | succ i ih => rw [pow_succ', mul_apply_eq_comp]; exact hU _ ih
  rw [Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun i _ => by rw [LinearMap.smul_apply]; exact U.smul_mem _ (hp i)

/-- **Eigenspace splitting**: if `∏ᵢ (f − μᵢ) = 0` with distinct `μᵢ`, every `f`-stable
submodule is the sum of its parts in the eigenspaces of `f`. -/
theorem eq_iSup_inf_eigenspace {V : Type*} [AddCommGroup V] [Module ℂ V] (f : Module.End ℂ V)
    {ι : Type*} (s : Finset ι) (μ : ι → ℂ) (hμ : Set.InjOn μ s)
    (h : Polynomial.aeval f (Lagrange.nodal s μ) = 0) {U : Submodule ℂ V}
    (hU : ∀ v ∈ U, f v ∈ U) : U = ⨆ i ∈ s, U ⊓ Module.End.eigenspace f (μ i) := by
  classical
  refine le_antisymm (fun v hv => ?_) (iSup₂_le fun _ _ => inf_le_left)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rw [Lagrange.nodal_empty, map_one] at h
    have : v = 0 := by simpa using LinearMap.congr_fun h v
    rw [this]; exact zero_mem _
  have hsum : v = ∑ i ∈ s, Polynomial.aeval f (Lagrange.basis s μ i) v := by
    rw [← LinearMap.sum_apply, ← map_sum, Lagrange.sum_basis hμ hs, map_one, one_apply_eq_self]
  rw [hsum]
  refine Submodule.sum_mem _ fun i hi => Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    ⟨aeval_mem_of_stable hU _ hv, ?_⟩)
  rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, ← sub_eq_zero]
  have e : Polynomial.X - Polynomial.C (μ i) ∣ Lagrange.nodal s μ := Lagrange.X_sub_C_dvd_nodal μ hi
  have key : (Polynomial.X - Polynomial.C (μ i)) * Lagrange.basis s μ i =
      Polynomial.C (Lagrange.nodalWeight s μ i) * Lagrange.nodal s μ := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hi, mul_left_comm,
      EuclideanDomain.mul_div_cancel' (Polynomial.X_sub_C_ne_zero _) e]
  have := LinearMap.congr_fun (congrArg (Polynomial.aeval f) key) v
  simp only [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, h, mul_zero,
    mul_apply_eq_comp, LinearMap.sub_apply, Module.algebraMap_end_apply,
    LinearMap.zero_apply] at this
  exact this

section Idem

variable {R : Type*} [Ring R] [Algebra ℂ R]

omit [Algebra ℂ R] in
private theorem add_idem_pow {x p : R} (hp : p * p = p) (hxp : Commute x p) (k : ℕ) :
    (x + p) ^ k = (1 - p) * x ^ k + p * (x + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : x ^ k * p = p * x ^ k := (hxp.pow_left k).eq
    have h2 : (x + 1) ^ k * p = p * (x + 1) ^ k := ((hxp.add_left (Commute.one_left p)).pow_left k).eq
    rw [pow_succ, ih, pow_succ, pow_succ]
    calc ((1 - p) * x ^ k + p * (x + 1) ^ k) * (x + p)
        = (1 - p) * x ^ k * x + (1 - p) * (x ^ k * p) + p * (x + 1) ^ k * x +
            p * ((x + 1) ^ k * p) := by noncomm_ring
      _ = (1 - p) * (x ^ k * x) + p * ((x + 1) ^ k * (x + 1)) := by
          have h3 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hp, sub_self]
          rw [h1, h2, ← mul_assoc (1 - p) p, h3, zero_mul, ← mul_assoc p p, hp]
          noncomm_ring

private theorem aeval_add_idem {x p : R} (hp : p * p = p) (hxp : Commute x p) (q : Polynomial ℂ) :
    Polynomial.aeval (x + p) q = (1 - p) * Polynomial.aeval x q + p * Polynomial.aeval (x + 1) q := by
  simp only [Polynomial.aeval_eq_sum_range, add_idem_pow hp hxp, Finset.mul_sum, smul_add,
    Finset.sum_add_distrib, mul_smul_comm]

private theorem nodal_range_succ_comp (c : ℕ) :
    (Lagrange.nodal (Finset.range (c + 1 + 1)) (fun i : ℕ => (i : ℂ))).comp
        (Polynomial.X + 1) =
      (Polynomial.X + 1) * Lagrange.nodal (Finset.range (c + 1)) (fun i : ℕ => (i : ℂ)) := by
  simp only [Lagrange.nodal, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
    Polynomial.C_comp]
  rw [Finset.prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    push_cast; rw [map_add, map_one]; ring

/-- **Commuting idempotents**: `∏_{i=0}^{|t|} (∑_{j∈t} pⱼ − i) = 0`. -/
theorem aeval_sum_idem_nodal {ι : Type*} (p : ι → R) (hp : ∀ j, p j * p j = p j)
    (hc : ∀ j k, Commute (p j) (p k)) [DecidableEq ι] (t : Finset ι) :
    Polynomial.aeval (∑ j ∈ t, p j)
      (Lagrange.nodal (Finset.range (t.card + 1)) (fun i : ℕ => (i : ℂ))) = 0 := by
  induction t using Finset.induction_on with
  | empty => simp [Lagrange.nodal]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, add_comm, Finset.card_insert_of_notMem ha,
      aeval_add_idem (hp a) (Commute.sum_left _ _ _ fun j _ => hc j a)]
    have e1 : Polynomial.aeval (∑ j ∈ t, p j)
        (Lagrange.nodal (Finset.range (t.card + 1 + 1)) (fun i : ℕ => (i : ℂ))) = 0 := by
      rw [Lagrange.nodal, Finset.prod_range_succ, ← Lagrange.nodal, map_mul, ih, zero_mul]
    have e2 : Polynomial.aeval (∑ j ∈ t, p j + 1)
        (Lagrange.nodal (Finset.range (t.card + 1 + 1)) (fun i : ℕ => (i : ℂ))) = 0 := by
      have : (∑ j ∈ t, p j + 1 : R) =
          Polynomial.aeval (∑ j ∈ t, p j) (Polynomial.X + 1 : Polynomial ℂ) := by simp
      rw [this, ← Polynomial.aeval_comp, nodal_range_succ_comp, map_mul, ih, mul_zero]
    rw [e1, e2, mul_zero, mul_zero, add_zero]

end Idem


namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

theorem wittDagger_mul_witt_idem (j : Fin n) :
    S.wittDagger j * S.witt j * (S.wittDagger j * S.witt j) = S.wittDagger j * S.witt j := by
  have e : S.witt j * S.wittDagger j = 1 - S.wittDagger j * S.witt j := by
    have h := S.witt_mul_wittDagger_add j j
    simp only [↓reduceIte] at h
    exact eq_sub_of_add_eq h
  calc S.wittDagger j * S.witt j * (S.wittDagger j * S.witt j)
      = S.wittDagger j * (S.witt j * S.wittDagger j) * S.witt j := by noncomm_ring
    _ = _ := by
      rw [e]
      simp only [mul_sub, sub_mul, mul_one, mul_assoc, S.witt_mul_self, mul_zero, sub_zero]

theorem commute_wittDagger_mul_witt (j k : Fin n) :
    Commute (S.wittDagger j * S.witt j) (S.wittDagger k * S.witt k) := by
  rcases eq_or_ne j k with rfl | hjk
  · exact Commute.refl _
  have hA : S.witt j * S.wittDagger k = -(S.wittDagger k * S.witt j) := by
    rw [← sub_eq_zero, sub_neg_eq_add, S.witt_mul_wittDagger_add j k]; simp [hjk]
  have hD : S.wittDagger j * S.witt k = -(S.witt k * S.wittDagger j) := by
    rw [← sub_eq_zero, sub_neg_eq_add, add_comm, S.witt_mul_wittDagger_add k j]; simp [hjk.symm]
  calc S.wittDagger j * S.witt j * (S.wittDagger k * S.witt k)
      = S.wittDagger j * (S.witt j * S.wittDagger k) * S.witt k := by noncomm_ring
    _ = -(S.wittDagger j * S.wittDagger k * (S.witt j * S.witt k)) := by rw [hA]; noncomm_ring
    _ = -(S.wittDagger k * (S.wittDagger j * S.witt k) * S.witt j) := by
        rw [S.wittDagger_mul_wittDagger, S.witt_mul_witt]; noncomm_ring
    _ = _ := by rw [hD]; noncomm_ring

/-- **`β` has the eigenvalues `0, …, n`**: `∏_{i=0}^{n} (β − i) = 0`, `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`. -/
theorem aeval_spinEuler_nodal :
    Polynomial.aeval S.spinEuler
      (Lagrange.nodal (Finset.range (n + 1)) fun i : ℕ => (i : ℂ)) = 0 := by
  classical
  have := aeval_sum_idem_nodal (fun j => S.wittDagger j * S.witt j) S.wittDagger_mul_witt_idem
    S.commute_wittDagger_mul_witt Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at this

end DiracWeylSystem

theorem injOn_natCast_range (N : ℕ) :
    Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range N : Set ℕ) :=
  fun _ _ _ _ h => by simpa using h

section Spin

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ} (𝔊 : CliffordGens A (n + n))

/-- `w_s^{(i)}` moves the spinor degree `β` by a fixed amount. -/
theorem hzWord_spinEuler (s : ℕ) : ∀ bb : Bool, ∃ c : ℂ, ∀ (μ : ℂ) (v : HPoly A n),
    (hPolyDW 𝔊).spinEuler v = μ • v →
      (hPolyDW 𝔊).spinEuler (hzWord 𝔊 bb s v) = (μ + c) • hzWord 𝔊 bb s v := by
  induction s with
  | zero => intro bb; exact ⟨0, fun μ v h => by cases bb <;> simpa [hzWord] using h⟩
  | succ s ih =>
    intro bb
    cases bb
    · obtain ⟨c, hc⟩ := ih true
      refine ⟨c + 1, fun μ v h => ?_⟩
      simp only [hzWord, mul_apply_eq_comp]
      rw [DiracWeylSystem.spinEuler_hzDagger_apply, hc μ v h, map_smul]; module
    · obtain ⟨c, hc⟩ := ih false
      refine ⟨c - 1, fun μ v h => ?_⟩
      simp only [hzWord, mul_apply_eq_comp]
      rw [DiracWeylSystem.spinEuler_hz_apply, hc μ v h, map_smul]; module

/-- **`w_s^{(i)} M_{·,·,j}`**, the piece of `(10)` of degree `(k, l)`: `w_s^{(i)}` applied to the
`h`-monogenic polynomials of spinor degree `j` (`β M = j M`); for `s = 0` only `i = 1` counts. -/
def hPolyWordPiece (k l : ℤ) (s : ℕ) (bb : Bool) (j : ℕ) : Submodule ℂ (HPoly A n) :=
  if s = 0 ∧ bb = false then ⊥ else
    (hMonPoly 𝔊 (k - (hzWordDeg bb s).1) (l - (hzWordDeg bb s).2) ⊓
      Module.End.eigenspace (hPolyDW 𝔊).spinEuler (j : ℂ)).map (hzWord 𝔊 bb s)

private theorem hPolyWordPiece_le (k l : ℤ) (s : ℕ) (bb : Bool) (j : ℕ) :
    hPolyWordPiece 𝔊 k l s bb j ≤
      (hMonPoly 𝔊 (k - (hzWordDeg bb s).1) (l - (hzWordDeg bb s).2)).map (hzWord 𝔊 bb s) := by
  unfold hPolyWordPiece
  split_ifs
  · exact bot_le
  · exact Submodule.map_mono inf_le_left

/-- **The `h`-monogenics split by spinor degree**: `M_{k,l} = ⨁ⱼ M_{k,l,j}`. -/
theorem hMonPoly_eq_iSup_eigenspace (k l : ℤ) :
    hMonPoly 𝔊 k l = ⨆ j ∈ Finset.range (n + 1),
      hMonPoly 𝔊 k l ⊓ Module.End.eigenspace (hPolyDW 𝔊).spinEuler (j : ℂ) :=
  eq_iSup_inf_eigenspace _ _ _ (injOn_natCast_range _) (hPolyDW 𝔊).aeval_spinEuler_nodal
    fun _ hv => spinEuler_mem_hMonPoly 𝔊 hv

private theorem map_hMonPoly_le_iSup_hPolyWordPiece (k l : ℤ) (s : ℕ) (bb : Bool) :
    (hMonPoly 𝔊 (k - (hzWordDeg bb s).1) (l - (hzWordDeg bb s).2)).map (hzWord 𝔊 bb s) ≤
      ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 := by
  rw [hMonPoly_eq_iSup_eigenspace, Submodule.map_iSup]
  refine iSup_le fun j => ?_
  rw [Submodule.map_iSup]
  refine iSup_le fun _ => ?_
  rcases s with _ | s
  · refine le_iSup_of_le (0, true, j) ?_
    cases bb <;> simp [hPolyWordPiece, hzWord, hzWordDeg]
  · refine le_iSup_of_le (s + 1, bb, j) ?_
    simp [hPolyWordPiece]

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
  (hG : ∀ a x y, basisInner b (𝔊.G a * x) y = -basisInner b x (𝔊.G a * y))
include hG

/-- **(10) spans**: `P_{k,l} = ∑ M_{k,l,·} + ∑_{s ≥ 1} ∑_{i,j} w_s^{(i)} M_{·,·,j}`. -/
theorem iSup_hPolyWordPiece [FiniteDimensional ℂ A] (k l : ℤ) :
    ⨆ x : ℕ × Bool × ℕ, hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 = hPolyHom A n k l := by
  refine le_antisymm (iSup_le fun x => (hPolyWordPiece_le 𝔊 k l _ _ _).trans ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hzWord_mem_hPolyHom 𝔊 _ _ (hMonPoly_le 𝔊 _ _ hv)
  · rw [← iSup_hPolyPiece b hG k l]
    exact iSup_le fun s => sup_le (map_hMonPoly_le_iSup_hPolyWordPiece 𝔊 k l s true)
      (map_hMonPoly_le_iSup_hPolyWordPiece 𝔊 k l s false)

omit hG in
private theorem hz_mul_hzDagger_hz_pow (p : ℕ) :
    (hPolyDW 𝔊).hz * ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ^ p =
      ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ^ p * (hPolyDW 𝔊).hz := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ← mul_assoc, ih, pow_succ, mul_assoc, mul_assoc, mul_assoc]

omit hG in
private theorem hzDagger_mul_hz_hzDagger_pow (p : ℕ) :
    (hPolyDW 𝔊).hzDagger * ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ^ p =
      ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ^ p * (hPolyDW 𝔊).hzDagger := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ← mul_assoc, ih, pow_succ, mul_assoc, mul_assoc, mul_assoc]

omit hG in
/-- **`w_s^{(1)} P` and `w_s^{(2)} Q` are independent** for `s ≥ 1`. -/
theorem disjoint_range_hzWord {s : ℕ} (hs : s ≠ 0) :
    Disjoint (LinearMap.range (hzWord 𝔊 true s)) (LinearMap.range (hzWord 𝔊 false s)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨P, rfl⟩ ⟨Q, hQ⟩
  have h : hzWord 𝔊 true s P + hzWord 𝔊 false s (-Q) = 0 := by rw [map_neg, hQ, add_neg_cancel]
  obtain ⟨p, rfl | rfl⟩ := Nat.even_or_odd' s
  · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    have h0 := (hzWord_even_unique 𝔊 q h).1
    rw [hzWord_true_two_mul, pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, h0, map_zero,
      map_zero]
  · have h0 := (hzWord_odd_unique 𝔊 p h).1
    rw [hzWord_true_two_mul_add_one, hz_mul_hzDagger_hz_pow, mul_apply_eq_comp, h0, map_zero]

theorem iSupIndep_hzWordSpace : iSupIndep (hzWordSpace (n := n) 𝔊) := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro t v hv h0 s hs
  refine hPolyFischerForm_self_eq_zero b ?_
  have := congrArg (hPolyFischerForm b (v s)) h0
  rwa [map_sum, map_zero, Finset.sum_eq_single s (fun r hr hrs =>
    hPolyFischerForm_hzWordSpace_eq_zero b hG hrs (hv s hs) (hv r hr))
    (fun h => absurd hs h)] at this

/-- **(10) is direct**: the pieces `w_s^{(i)} M_{·,·,j}` are independent. -/
theorem iSupIndep_hPolyWordPiece (k l : ℤ) :
    iSupIndep fun x : ℕ × Bool × ℕ => hPolyWordPiece 𝔊 k l x.1 x.2.1 x.2.2 := by
  refine iSupIndep_of_fiber (fun x => x.1) (Q := hzWordSpace 𝔊) (iSupIndep_hzWordSpace 𝔊 b hG)
    (fun x => (hPolyWordPiece_le 𝔊 k l _ _ _).trans ?_) fun s => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hzWord_mem_hzWordSpace 𝔊 _ _ (hMonPoly_le_hzWordSpace 𝔊 _ _ hv)
  refine iSupIndep_of_fiber (fun y : {x : ℕ × Bool × ℕ // x.1 = s} => y.1.2.1)
    (Q := fun bb => if s = 0 ∧ bb = false then ⊥ else LinearMap.range (hzWord 𝔊 bb s)) ?_ ?_
    fun bb => ?_
  · rw [iSupIndep_pair (i := true) (j := false) (by decide) (fun x => by cases x <;> simp)]
    rcases eq_or_ne s 0 with rfl | hs
    · simp
    · simpa [hs] using disjoint_range_hzWord 𝔊 hs
  · rintro ⟨⟨s', bb, j⟩, rfl⟩
    simp only
    unfold hPolyWordPiece
    split_ifs
    · exact bot_le
    · exact LinearMap.map_le_range
  · obtain ⟨c, hc⟩ := hzWord_spinEuler 𝔊 s bb
    refine ((Module.End.eigenspaces_iSupIndep (hPolyDW 𝔊).spinEuler).comp
      (f := fun y : {y : {x : ℕ × Bool × ℕ // x.1 = s} // y.1.2.1 = bb} =>
        ((y.1.1.2.2 : ℕ) : ℂ) + c) ?_).mono fun y => ?_
    · rintro ⟨⟨⟨s1, b1, j1⟩, h1⟩, h1'⟩ ⟨⟨⟨s2, b2, j2⟩, h2⟩, h2'⟩ h
      simp only [add_left_inj, Nat.cast_inj] at h
      simp only at h1 h2 h1' h2'
      subst h1 h2 h1' h2' h
      rfl
    · obtain ⟨⟨⟨s', bb', j⟩, rfl⟩, rfl⟩ := y
      simp only [Function.comp_apply]
      unfold hPolyWordPiece
      split_ifs
      · exact bot_le
      · rintro _ ⟨v, ⟨-, hv⟩, rfl⟩
        rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff] at hv
        rw [Module.End.mem_eigenspace_iff]
        exact hc _ v hv

end Spin


section Scalar

open MvPolynomial in
/-- **`r² = ∑ⱼ zⱼ zⱼᶜ`** on `ℂ[z, zᶜ]`. -/
def hzNormSqOp (n : ℕ) : Module.End ℂ (HZPoly n) :=
  ∑ j : Fin n, zVarMul (Fin.castAdd n j) * zVarMul (Fin.natAdd n j)

/-- **`Δ/4 = ∑ⱼ ∂_{zⱼᶜ}∂_{zⱼ}`** on `ℂ[z, zᶜ]`. -/
def hzLapOp (n : ℕ) : Module.End ℂ (HZPoly n) :=
  ∑ j : Fin n, zVarDer (Fin.natAdd n j) * zVarDer (Fin.castAdd n j)

/-- **`E_z = ∑ⱼ zⱼ∂_{zⱼ}`** on `ℂ[z, zᶜ]`. -/
def hzEulerOp (n : ℕ) : Module.End ℂ (HZPoly n) :=
  ∑ j : Fin n, zVarMul (Fin.castAdd n j) * zVarDer (Fin.castAdd n j)

/-- **`E_{zᶜ} = ∑ⱼ zⱼᶜ∂_{zⱼᶜ}`** on `ℂ[z, zᶜ]`. -/
def hzEulerDaggerOp (n : ℕ) : Module.End ℂ (HZPoly n) :=
  ∑ j : Fin n, zVarMul (Fin.natAdd n j) * zVarDer (Fin.natAdd n j)

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-- **`r²` is adjoint to `Δ/4`** for the Fischer form. -/
theorem hermFischer_hzNormSqOp (p q : HZPoly n) :
    hermFischer (hzNormSqOp n p) q = hermFischer p (hzLapOp n q) := by
  simp only [hzNormSqOp, hzLapOp, LinearMap.sum_apply, hermFischer_sum_left, hermFischer_sum_right,
    mul_apply_eq_comp, zVarMul_apply, zVarDer_apply, hermFischer_X_mul]

variable {k l : ℤ} {v : HPoly A n}

private theorem hzNormSqOp_mem (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (hzNormSqOp n) v ∈ hPolyHom A n (k + 1) (l + 1) := by
  rw [hzNormSqOp, hzPolyOp_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => by
    rw [hzPolyOp_mul, mul_apply_eq_comp]; exact zVarMul_castAdd_mem j (zVarMul_natAdd_mem j hv)

theorem hzLapOp_mem (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (hzLapOp n) v ∈ hPolyHom A n (k - 1) (l - 1) := by
  rw [hzLapOp, hzPolyOp_sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun j _ => by
    rw [hzPolyOp_mul, mul_apply_eq_comp]; exact zVarDer_natAdd_mem j (zVarDer_castAdd_mem j hv)

private theorem hzNormSqOp_pow_mem (p : ℕ) (hv : v ∈ hPolyHom A n k l) :
    (hzPolyOp A (hzNormSqOp n) ^ p) v ∈ hPolyHom A n (k + p) (l + p) := by
  induction p with
  | zero => simpa using hv
  | succ p ih =>
    rw [pow_succ', mul_apply_eq_comp]
    have := hzNormSqOp_mem ih
    push_cast
    rwa [← add_assoc, ← add_assoc]

theorem hzEulerOp_of_mem (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (hzEulerOp n) v = (k : ℂ) • v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, a, h1, -, rfl⟩ := hx
    rw [hzEulerOp, hzPolyOp_sum, LinearMap.sum_apply]
    simp_rw [hzPolyOp_mul, mul_apply_eq_comp, hzPolyOp_tmul, zVarMul_apply, zVarDer_apply,
      X_mul_pderiv_monomial_one, ← TensorProduct.sum_tmul, ← Finset.sum_smul,
      TensorProduct.smul_tmul']
    rw [← h1, degZ]
    push_cast
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

theorem hzEulerDaggerOp_of_mem (hv : v ∈ hPolyHom A n k l) :
    hzPolyOp A (hzEulerDaggerOp n) v = (l : ℂ) • v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨μ, a, -, h2, rfl⟩ := hx
    rw [hzEulerDaggerOp, hzPolyOp_sum, LinearMap.sum_apply]
    simp_rw [hzPolyOp_mul, mul_apply_eq_comp, hzPolyOp_tmul, zVarMul_apply, zVarDer_apply,
      X_mul_pderiv_monomial_one, ← TensorProduct.sum_tmul, ← Finset.sum_smul,
      TensorProduct.smul_tmul']
    rw [← h2, degZc]
    push_cast
    rfl
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul c x _ hx => rw [map_smul, hx, smul_comm]

variable (A n) in
/-- **The polynomials of bidegree `(k, l)` span** `ℂ[z, zᶜ] ⊗ A`. -/
theorem iSup_hPolyHom : ⨆ x : ℕ × ℕ, hPolyHom A n x.1 x.2 = ⊤ := by
  classical
  rw [eq_top_iff]
  rintro v -
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => exact add_mem hx hy
  | tmul p a =>
    rw [p.as_sum, TensorProduct.sum_tmul]
    exact Submodule.sum_mem _ fun μ _ => Submodule.mem_iSup_of_mem (degZ μ, degZc μ)
      (monomial_tmul_mem_hPolyHom rfl rfl _ a)

variable (A n) in
/-- **The bidegrees are independent.** -/
theorem iSupIndep_hPolyHom : iSupIndep fun x : ℕ × ℕ => hPolyHom A n x.1 x.2 := by
  refine iSupIndep_of_fiber (fun x : ℕ × ℕ => ((x.1 : ℕ) : ℂ))
    (Module.End.eigenspaces_iSupIndep (hzPolyOp A (hzEulerOp n)))
    (fun x v hv => Module.End.mem_eigenspace_iff.2 (by simpa using hzEulerOp_of_mem hv))
    fun c => ?_
  refine ((Module.End.eigenspaces_iSupIndep (hzPolyOp A (hzEulerDaggerOp n))).comp
    (f := fun y : {x : ℕ × ℕ // ((x.1 : ℕ) : ℂ) = c} => ((y.1.2 : ℕ) : ℂ)) ?_).mono fun y v hv =>
      Module.End.mem_eigenspace_iff.2 (by simpa using hzEulerDaggerOp_of_mem hv)
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ e
  simp only [Nat.cast_inj] at e
  have : a = a' := by simp only at h h'; exact_mod_cast h.trans h'.symm
  subst e this; rfl

theorem hzPolyOp_hzNormSqOp_injective (hn : 0 < n) :
    Function.Injective (hzPolyOp A (hzNormSqOp n)) := by
  set q : HZPoly n := ∑ j : Fin n, MvPolynomial.X (Fin.castAdd n j) * MvPolynomial.X (Fin.natAdd n j)
  have hq : q ≠ 0 := by
    intro h
    have := congrArg (MvPolynomial.eval fun _ => (1 : ℂ)) h
    simp [q] at this
    omega
  have h : hzNormSqOp n = LinearMap.mulLeft ℂ q := by
    refine LinearMap.ext fun p => ?_
    simp [hzNormSqOp, q, zVarMul_apply, Finset.sum_mul, mul_assoc]
  rw [h]
  exact Module.Flat.rTensor_preserves_injective_linearMap _ (mul_right_injective₀ hq)

variable (A n) in
/-- **`H_{k,l}`**: the harmonic polynomials of bidegree `(k, l)`, `∑ⱼ ∂_{zⱼ}∂_{zⱼᶜ} H = 0`. -/
def hPolyHarm (k l : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolyHom A n k l ⊓ LinearMap.ker (hzPolyOp A (hzLapOp n))

variable (A n) in
/-- **`r^{2p} H_{a,b}`**. -/
def hPolyRadial (p : ℕ) (a b : ℤ) : Submodule ℂ (HPoly A n) :=
  (hPolyHarm A n a b).map (hzPolyOp A (hzNormSqOp n) ^ p)

private theorem hPolyHarm_congr {k l k' l' : ℤ} (hk : k = k') (hl : l = l') :
    hPolyHarm A n k l = hPolyHarm A n k' l' := by
  subst hk hl; rfl

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ A)
include b

variable (A n) in
/-- **The bidegree Fischer decomposition** `P_{k,l} = H_{k,l} ⊕⊥ r² P_{k−1,l−1}`. -/
theorem hPolyHarm_little [FiniteDimensional ℂ A] (k l : ℤ) :
    hPolyHarm A n k l ⊔ (hPolyHom A n (k - 1) (l - 1)).map (hzPolyOp A (hzNormSqOp n)) =
        hPolyHom A n k l ∧
      Disjoint (hPolyHarm A n k l)
        ((hPolyHom A n (k - 1) (l - 1)).map (hzPolyOp A (hzNormSqOp n))) := by
  set B := hPolyFischerForm (n := n) b
  have hST : ∀ v ∈ hPolyHom A n k l, ∀ w ∈ hPolyHom A n (k - 1) (l - 1),
      B (hzPolyOp A (hzNormSqOp n) w) v = B w (hzPolyOp A (hzLapOp n) v) :=
    fun v _ w _ => hPolyFischerForm_polyOp b hermFischer_hzNormSqOp w v
  refine ⟨sup_ker_map_adjoint_eq B B _ _ _ _ (fun v _ h => hPolyFischerForm_self_eq_zero b h)
    (fun v _ h => hPolyFischerForm_self_eq_zero b h) (fun v hv w hw => ?_) hST
    (fun v hv => hzLapOp_mem hv) (fun w hw => by simpa using hzNormSqOp_mem hw),
    disjoint_ker_map_adjoint B B _ _ _ _ (fun v _ h => hPolyFischerForm_self_eq_zero b h) hST⟩
  rw [← hPolyFischerForm_conj, ← hST v hv w hw, hPolyFischerForm_conj]

/-- **`P_{k,l} = ∑ₚ r^{2p} H_{k−p,l−p}`**. -/
theorem iSup_hPolyRadial [FiniteDimensional ℂ A] (k l : ℤ) :
    ⨆ p : ℕ, hPolyRadial A n p (k - p) (l - p) = hPolyHom A n k l := by
  refine le_antisymm (iSup_le fun p => ?_) ?_
  · rintro _ ⟨v, hv, rfl⟩
    simpa using hzNormSqOp_pow_mem p hv.1
  suffices h : ∀ N : ℕ, ∀ k l : ℤ, k + l ≤ N →
      hPolyHom A n k l ≤ ⨆ p : ℕ, hPolyRadial A n p (k - p) (l - p) by
    exact h (k + l).toNat k l (by omega)
  intro N
  induction N with
  | zero =>
    intro k l hkl
    rw [← (hPolyHarm_little A n b k l).1]
    rcases lt_or_ge k 1 with hk | hk
    · rw [hPolyHom_eq_bot_of_neg_left (by omega), Submodule.map_bot, sup_bot_eq]
      refine le_iSup_of_le 0 ?_
      simp [hPolyRadial, Module.End.one_eq_id]
    · rw [hPolyHom_eq_bot_of_neg_right (by omega), Submodule.map_bot, sup_bot_eq]
      refine le_iSup_of_le 0 ?_
      simp [hPolyRadial, Module.End.one_eq_id]
  | succ N ih =>
    intro k l hkl
    rw [← (hPolyHarm_little A n b k l).1]
    refine sup_le (le_iSup_of_le 0 (by simp [hPolyRadial, Module.End.one_eq_id])) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx' := ih (k - 1) (l - 1) (by push_cast at hkl ⊢; omega) hx
    refine Submodule.iSup_induction _
      (motive := fun x => hzPolyOp A (hzNormSqOp n) x ∈ ⨆ p : ℕ, hPolyRadial A n p (k - p) (l - p))
      hx' ?_ ?_ ?_
    · rintro p _ ⟨y, hy, rfl⟩
      refine Submodule.mem_iSup_of_mem (p + 1) ⟨y, ?_, ?_⟩
      · rw [hPolyHarm_congr (k' := k - 1 - p) (l' := l - 1 - p) (by push_cast; ring)
          (by push_cast; ring)]
        exact hy
      · rw [pow_succ', mul_apply_eq_comp]
    · rw [map_zero]; exact zero_mem _
    · intro y y' hy hy'; rw [map_add]; exact add_mem hy hy'

/-- **The expansion `∑ₚ r^{2p} hₚ`, `hₚ ∈ H_{k−p,l−p}`, is unique** (`n ≥ 1`). -/
private theorem eq_zero_of_sum_hPolyRadial [FiniteDimensional ℂ A] (hn : 0 < n) (N : ℕ) :
    ∀ (k l : ℤ) (h : ℕ → HPoly A n), (∀ p : ℕ, h p ∈ hPolyHarm A n (k - p) (l - p)) →
      ∑ p ∈ Finset.range N, (hzPolyOp A (hzNormSqOp n) ^ p) (h p) = 0 → ∀ p < N, h p = 0 := by
  induction N with
  | zero => intro _ _ _ _ _ p hp; omega
  | succ N ih =>
    intro k l h hh hsum
    rw [Finset.sum_range_succ'] at hsum
    simp only [pow_succ', mul_apply_eq_comp, pow_zero, one_apply_eq_self] at hsum
    have hmem : ∑ p ∈ Finset.range N, (hzPolyOp A (hzNormSqOp n) ^ p) (h (p + 1)) ∈
        hPolyHom A n (k - 1) (l - 1) := Submodule.sum_mem _ fun p _ => by
      have := hzNormSqOp_pow_mem p (hh (p + 1)).1
      convert this using 2 <;> push_cast <;> ring
    rw [← map_sum] at hsum
    have h0 : h 0 = 0 := by
      have hd := (hPolyHarm_little A n b k l).2
      rw [Submodule.disjoint_def] at hd
      refine hd _ (by simpa using hh 0) ?_
      rw [eq_neg_of_add_eq_zero_right hsum]
      exact neg_mem ⟨_, hmem, rfl⟩
    rw [h0, add_zero] at hsum
    have := ih (k - 1) (l - 1) (fun p => h (p + 1)) (fun p => by
      rw [hPolyHarm_congr (k' := k - (p + 1 : ℕ)) (l' := l - (p + 1 : ℕ)) (by push_cast; ring)
        (by push_cast; ring)]
      exact hh (p + 1)) ((map_eq_zero_iff _ (hzPolyOp_hzNormSqOp_injective hn)).1 hsum)
    intro p hp
    rcases p with _ | p
    · exact h0
    · exact this p (by omega)

/-- **The pieces `r^{2p} H_{k−p,l−p}` of `P_{k,l}` are independent** (`n ≥ 1`). -/
theorem iSupIndep_hPolyRadial [FiniteDimensional ℂ A] (hn : 0 < n) (k l : ℤ) :
    iSupIndep fun p : ℕ => hPolyRadial A n p (k - p) (l - p) := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv h0 i hi
  choose! h hh hvh using hv
  set N := s.sup id + 1
  have hsN : s ⊆ Finset.range N := fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le
    (Finset.le_sup (f := id) hp))
  let h' : ℕ → HPoly A n := fun p => if p ∈ s then h p else 0
  have hh' : ∀ p : ℕ, h' p ∈ hPolyHarm A n (k - p) (l - p) := fun p => by
    simp only [h']; split_ifs with hp
    · exact hh p hp
    · exact zero_mem _
  have hsum : ∑ p ∈ Finset.range N, (hzPolyOp A (hzNormSqOp n) ^ p) (h' p) = 0 := by
    rw [← Finset.sum_subset hsN (fun p _ hp => by simp [h', hp])]
    rw [← h0]
    exact Finset.sum_congr rfl fun p hp => by simp [h', hp, hvh p hp]
  have := eq_zero_of_sum_hPolyRadial b hn N k l h' hh' hsum i (Finset.mem_range.1 (hsN hi))
  rw [← hvh i hi]
  simp only [h', hi, ↓reduceIte] at this
  rw [this, map_zero]

/-- **(4): `P(ℝ^{2n}) = ⨁_{p,a,b} r^{2p} H_{a,b}`** (`A`-valued; `A = ℂ` is the paper's). -/
theorem iSup_hPolyRadial_eq_top [FiniteDimensional ℂ A] :
    ⨆ x : ℕ × ℕ × ℕ, hPolyRadial A n x.1 x.2.1 x.2.2 = ⊤ := by
  rw [eq_top_iff, ← iSup_hPolyHom A n]
  refine iSup_le fun x => ?_
  rw [← iSup_hPolyRadial b]
  refine iSup_le fun p => ?_
  rcases le_or_gt p x.1 with h1 | h1
  · rcases le_or_gt p x.2 with h2 | h2
    · refine le_iSup_of_le (p, x.1 - p, x.2 - p) (le_of_eq ?_)
      simp only [hPolyRadial]
      rw [hPolyHarm_congr (k' := ((x.1 - p : ℕ) : ℤ)) (l' := ((x.2 - p : ℕ) : ℤ)) (by omega)
        (by omega)]
    · simp [hPolyRadial, hPolyHarm, hPolyHom_eq_bot_of_neg_right (show (x.2 : ℤ) - p < 0 by omega)]
  · simp [hPolyRadial, hPolyHarm, hPolyHom_eq_bot_of_neg_left (show (x.1 : ℤ) - p < 0 by omega)]

theorem iSupIndep_hPolyRadial_all [FiniteDimensional ℂ A] (hn : 0 < n) :
    iSupIndep fun x : ℕ × ℕ × ℕ => hPolyRadial A n x.1 x.2.1 x.2.2 := by
  refine iSupIndep_of_fiber (fun x : ℕ × ℕ × ℕ => (x.2.1 + x.1, x.2.2 + x.1))
    (iSupIndep_hPolyHom A n) (fun x => ?_) fun c => ?_
  · rintro _ ⟨v, hv, rfl⟩
    simpa using hzNormSqOp_pow_mem x.1 hv.1
  refine ((iSupIndep_hPolyRadial b hn c.1 c.2).comp
    (f := fun y : {x : ℕ × ℕ × ℕ // (x.2.1 + x.1, x.2.2 + x.1) = c} => y.1.1) ?_).mono
      fun y => le_of_eq ?_
  · rintro ⟨⟨p, a, b⟩, h⟩ ⟨⟨p', a', b'⟩, h'⟩ e
    simp only [Prod.ext_iff] at h h' e
    subst e
    have : a = a' := by omega
    have : b = b' := by omega
    subst_vars; rfl
  · obtain ⟨⟨p, a, b⟩, rfl⟩ := y
    simp only [Function.comp_apply, hPolyRadial]
    rw [hPolyHarm_congr (k' := ((a + p : ℕ) : ℤ) - (p : ℕ)) (l' := ((b + p : ℕ) : ℤ) - (p : ℕ))
      (by push_cast; ring) (by push_cast; ring)]

end Scalar


section Irreducible

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Two eigenvectors of `T` for distinct eigenvalues whose sum lies in a `T`-stable subspace lie in
it. -/
private theorem mem_of_add_mem_of_eigen {T : Module.End ℂ M} {U : Submodule ℂ M} (hU : ∀ u ∈ U, T u ∈ U)
    {x y : M} {μ ν : ℂ} (hx : T x = μ • x) (hy : T y = ν • y) (h : μ ≠ ν) (hxy : x + y ∈ U) :
    x ∈ U ∧ y ∈ U := by
  have h1 : T (x + y) - ν • (x + y) = (μ - ν) • x := by rw [map_add, hx, hy]; module
  have hx' : x ∈ U := by
    have := sub_mem (hU _ hxy) (U.smul_mem ν hxy)
    rw [h1] at this
    exact (U.smul_mem_iff (sub_ne_zero.2 h)).1 this
  exact ⟨hx', by simpa using sub_mem hxy hx'⟩

/-- The three-eigenvalue version. -/
private theorem mem_of_add_mem_of_eigen₃ {T : Module.End ℂ M} {U : Submodule ℂ M} (hU : ∀ u ∈ U, T u ∈ U)
    {x y z : M} {μ ν ρ : ℂ} (hx : T x = μ • x) (hy : T y = ν • y) (hz : T z = ρ • z)
    (hμν : μ ≠ ν) (hμρ : μ ≠ ρ) (hνρ : ν ≠ ρ) (h : x + y + z ∈ U) : x ∈ U ∧ y ∈ U ∧ z ∈ U := by
  have h1 : T (x + y + z) - ρ • (x + y + z) = (μ - ρ) • x + (ν - ρ) • y := by
    rw [map_add, map_add, hx, hy, hz]; module
  have h2 : (μ - ρ) • x + (ν - ρ) • y ∈ U := by
    rw [← h1]; exact sub_mem (hU _ h) (U.smul_mem ρ h)
  obtain ⟨hx', hy'⟩ := mem_of_add_mem_of_eigen hU (x := (μ - ρ) • x) (y := (ν - ρ) • y)
    (by rw [map_smul, hx, smul_comm]) (by rw [map_smul, hy, smul_comm]) hμν h2
  have hx'' := (U.smul_mem_iff (sub_ne_zero.2 hμρ)).1 hx'
  have hy'' := (U.smul_mem_iff (sub_ne_zero.2 hνρ)).1 hy'
  exact ⟨hx'', hy'', by simpa using sub_mem h (add_mem hx'' hy'')⟩

variable {H X Y : Module.End ℂ M} {w : M} {c : ℂ}

/-- **The Casimir on `span{Xˡ w}`**: `H² − 2H + 4XY = c² − 2c` for a lowest-weight vector `w`. -/
theorem IsSlTwoTriple.casimir_of_mem_lowestSpan (h : IsSlTwoTriple H X Y) (hw : H w = c • w)
    (hy : Y w = 0) {u : M} (hu : u ∈ lowestSpan X w) :
    (H * H - (2 : ℂ) • H + (4 : ℂ) • (X * Y)) u = (c ^ 2 - 2 * c) • u := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      h.H_X_pow hw, map_smul]
    rcases l with _ | l
    · simp only [pow_zero, one_apply_eq_self, hy, map_zero, smul_zero, add_zero] at *
      push_cast; module
    · rw [h.Y_X_pow_succ hw hy l, map_smul, ← mul_apply_eq_comp, ← pow_succ']
      push_cast; module
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, smul_add]
  | smul a x _ hx => rw [map_smul, hx, smul_comm]

/-- `lowestSpan X w ≤ W` for `w ∈ W`, `W` stable under `X`; and an operator commuting with `X`
maps `span{Xˡ w}` into `span{Xˡ (T w)}`. -/
private theorem map_mem_lowestSpan {T : Module.End ℂ M} (hT : T * X = X * T) {u : M}
    (hu : u ∈ lowestSpan X w) : T u ∈ lowestSpan X (T w) := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [← mul_apply_eq_comp, (Commute.pow_right hT l).eq, mul_apply_eq_comp]
    exact pow_apply_mem_lowestSpan X _ l
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

end Irreducible

namespace DiracWeylSystem

variable {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (S : DiracWeylSystem R (n + n))

/-- **The words** `w_s^{(1)} = z z† z ⋯`, `w_s^{(2)} = z† z z† ⋯` (`s` factors). -/
def hWord : Bool → ℕ → R
  | _, 0 => 1
  | true, s + 1 => S.hz * hWord false s
  | false, s + 1 => S.hzDagger * hWord true s

private theorem howeZ_eq_anticomm :
    S.howeZ = (1 / 2 : ℂ) • ((S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger) -
      (S.hz * S.hDirac + S.hDirac * S.hz)) := by
  rw [S.hzDagger_mul_hDiracDagger_add, S.hz_mul_hDirac_add, howeZ]
  congr 1
  rw [two_smul]; abel

private theorem howeH_eq_anticomm :
    S.howeH = (1 / 2 : ℂ) • ((S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger) +
      (S.hz * S.hDirac + S.hDirac * S.hz)) := by
  rw [S.hzDagger_mul_hDiracDagger_add, S.hz_mul_hDirac_add, howeH]
  congr 1
  abel

end DiracWeylSystem

namespace DiracWeylSystem

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {n : ℕ}
  (S : DiracWeylSystem (Module.End ℂ M) (n + n))

/-- **`𝕍 = span{w_s^{(i)} M}`**, the `𝔰𝔩(1|2)`-module generated by `M`. -/
def howeModule (M₀ : M) : Submodule ℂ M :=
  Submodule.span ℂ (Set.range fun x : Bool × ℕ => S.hWord x.1 x.2 M₀)

private theorem hWord_mem_of_stable {U : Submodule ℂ M} {M₀ : M} (h0 : M₀ ∈ U)
    (hz : ∀ u ∈ U, S.hz u ∈ U) (hzd : ∀ u ∈ U, S.hzDagger u ∈ U) (s : ℕ) :
    ∀ bb, S.hWord bb s M₀ ∈ U := by
  induction s with
  | zero => intro bb; cases bb <;> simpa [hWord] using h0
  | succ s ih =>
    intro bb
    cases bb
    · simpa [hWord, mul_apply_eq_comp] using hzd _ (ih true)
    · simpa [hWord, mul_apply_eq_comp] using hz _ (ih false)

private theorem howeModule_le {U : Submodule ℂ M} {M₀ : M} (h0 : M₀ ∈ U)
    (hz : ∀ u ∈ U, S.hz u ∈ U) (hzd : ∀ u ∈ U, S.hzDagger u ∈ U) : S.howeModule M₀ ≤ U :=
  Submodule.span_le.2 fun _ ⟨x, hx⟩ => hx ▸ S.hWord_mem_of_stable h0 hz hzd x.2 x.1

private theorem hz_mem_howeModule {M₀ u : M} (hu : u ∈ S.howeModule M₀) : S.hz u ∈ S.howeModule M₀ := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨bb, s⟩, rfl⟩ := hx
    cases bb
    · exact Submodule.subset_span ⟨(true, s + 1), by simp [hWord, mul_apply_eq_comp]⟩
    · rcases s with _ | s
      · exact Submodule.subset_span ⟨(true, 1), by simp [hWord]⟩
      · simp only [hWord, mul_apply_eq_comp]
        rw [← mul_apply_eq_comp, S.hz_mul_hz, LinearMap.zero_apply]; exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

private theorem hzDagger_mem_howeModule {M₀ u : M} (hu : u ∈ S.howeModule M₀) :
    S.hzDagger u ∈ S.howeModule M₀ := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨bb, s⟩, rfl⟩ := hx
    cases bb
    · rcases s with _ | s
      · exact Submodule.subset_span ⟨(false, 1), by simp [hWord]⟩
      · simp only [hWord, mul_apply_eq_comp]
        rw [← mul_apply_eq_comp, S.hzDagger_mul_hzDagger, LinearMap.zero_apply]; exact zero_mem _
    · exact Submodule.subset_span ⟨(false, s + 1), by simp [hWord, mul_apply_eq_comp]⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

private theorem hz_hzDagger_hz : S.hz * S.hzDagger * S.hz = S.hNormSq * S.hz := by
  rw [← S.hz_mul_hzDagger_add, add_mul, mul_assoc S.hzDagger, S.hz_mul_hz, mul_zero, add_zero]

private theorem hzDagger_hz_hzDagger : S.hzDagger * S.hz * S.hzDagger = S.hNormSq * S.hzDagger := by
  rw [← S.hz_mul_hzDagger_add, add_mul, mul_assoc S.hz, S.hzDagger_mul_hzDagger, mul_zero,
    zero_add]

private theorem lowestSpan_X_stable {X : Module.End ℂ M} {w u : M} (hu : u ∈ lowestSpan X w) :
    X u ∈ lowestSpan X w := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [← mul_apply_eq_comp, ← pow_succ']; exact pow_apply_mem_lowestSpan X w _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

private theorem lowestSpan_Y_stable {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {w : M} {c : ℂ}
    (hw : H w = c • w) (hy : Y w = 0) {u : M} (hu : u ∈ lowestSpan X w) :
    Y u ∈ lowestSpan X w := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rcases l with _ | l
    · simp [hy]
    · rw [h.Y_X_pow_succ hw hy l]; exact Submodule.smul_mem _ _ (pow_apply_mem_lowestSpan X w l)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- A nonzero vector of `span{Xˡ v}` in a subspace stable under `X`, `Y` puts the lowest-weight
vector `v` in it. -/
private theorem mem_of_mem_lowestSpan {H X Y : Module.End ℂ M} (h : IsSlTwoTriple H X Y) {v : M} {c : ℂ}
    (hv : H v = c • v) (hy : Y v = 0) (hc : ∀ i : ℕ, c + i ≠ 0) {U : Submodule ℂ M}
    (hX : ∀ u ∈ U, X u ∈ U) (hY : ∀ u ∈ U, Y u ∈ U) {x : M} (hxU : x ∈ U)
    (hxv : x ∈ lowestSpan X v) (hx0 : x ≠ 0) : v ∈ U := by
  have := h.eq_lowestSpan hv hy hc (U := U ⊓ lowestSpan X v) inf_le_right
    (fun u hu => ⟨hX u hu.1, lowestSpan_X_stable hu.2⟩)
    (fun u hu => ⟨hY u hu.1, lowestSpan_Y_stable h hv hy hu.2⟩)
    (fun h0 => hx0 (by simpa [h0] using (show x ∈ U ⊓ lowestSpan X v from ⟨hxU, hxv⟩)))
  have hv' : v ∈ lowestSpan X v := by simpa using pow_apply_mem_lowestSpan X v 0
  rw [← this] at hv'
  exact hv'.1

omit S in
private theorem mem_sup₄ {A B C D : Submodule ℂ M} {u : M} (hu : u ∈ A ⊔ B ⊔ C ⊔ D) :
    ∃ x1 ∈ A, ∃ x4 ∈ B, ∃ x2 ∈ C, ∃ x3 ∈ D, u = x1 + x4 + x2 + x3 := by
  obtain ⟨y, hy, x3, h3, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨z, hz, x2, h2, rfl⟩ := Submodule.mem_sup.1 hy
  obtain ⟨x1, h1, x4, h4, rfl⟩ := Submodule.mem_sup.1 hz
  exact ⟨x1, h1, x4, h4, x2, h2, x3, h3, rfl⟩

private theorem howeEp_eq : S.howeEp = (1 / 2 : ℂ) • (S.hz * S.hzDagger + S.hzDagger * S.hz) := by
  rw [howeEp, S.hz_mul_hzDagger_add]

section Prop2

variable {M₀ : M} {a b : ℕ} {k : ℂ}

/-- The fourth singular vector `(c₁ z z† − c₂ z† z) M`, `c₁ = a + k`, `c₂ = n + b − k`. -/
def howeQ (M₀ : M) (a b : ℕ) (k : ℂ) : M :=
  ((a : ℂ) + k) • S.hz (S.hzDagger M₀) - ((n : ℂ) + b - k) • S.hzDagger (S.hz M₀)

private theorem hz_howeQ :
    S.hz (S.howeQ M₀ a b k) = (-(2 * ((n : ℂ) + b - k))) • S.howeEp (S.hz M₀) := by
  have e : S.hz (S.hz (S.hzDagger M₀)) = 0 := by
    rw [← mul_apply_eq_comp, S.hz_mul_hz, LinearMap.zero_apply]
  have e2 : S.hz (S.hzDagger (S.hz M₀)) = S.hNormSq (S.hz M₀) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, S.hz_hzDagger_hz, mul_apply_eq_comp]
  simp only [howeQ, map_sub, map_smul, e, e2, howeEp, LinearMap.smul_apply]
  module

private theorem hzDagger_howeQ :
    S.hzDagger (S.howeQ M₀ a b k) = (2 * ((a : ℂ) + k)) • S.howeEp (S.hzDagger M₀) := by
  have e : S.hzDagger (S.hzDagger (S.hz M₀)) = 0 := by
    rw [← mul_apply_eq_comp, S.hzDagger_mul_hzDagger, LinearMap.zero_apply]
  have e2 : S.hzDagger (S.hz (S.hzDagger M₀)) = S.hNormSq (S.hzDagger M₀) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, S.hzDagger_hz_hzDagger,
      mul_apply_eq_comp]
  simp only [howeQ, map_sub, map_smul, e, e2, howeEp, LinearMap.smul_apply]
  module

private theorem howeQ_add_hz_hzDagger :
    ((a : ℂ) + b + n) • S.hz (S.hzDagger M₀) =
      S.howeQ M₀ a b k + (2 * ((n : ℂ) + b - k)) • S.howeEp M₀ := by
  have e : S.hNormSq M₀ = S.hz (S.hzDagger M₀) + S.hzDagger (S.hz M₀) := by
    rw [← S.hz_mul_hzDagger_add]; rfl
  simp only [howeQ, howeEp, LinearMap.smul_apply, e]
  module

private theorem howeQ_add_hzDagger_hz :
    ((a : ℂ) + b + n) • S.hzDagger (S.hz M₀) =
      (2 * ((a : ℂ) + k)) • S.howeEp M₀ - S.howeQ M₀ a b k := by
  have e : S.hNormSq M₀ = S.hz (S.hzDagger M₀) + S.hzDagger (S.hz M₀) := by
    rw [← S.hz_mul_hzDagger_add]; rfl
  simp only [howeQ, howeEp, LinearMap.smul_apply, e]
  module

/-- **`𝕍 ⊆ Ũ⁽¹⁾ + Ũ⁽²⁾ + W⁽¹⁾ + W⁽²⁾`**: every word applied to `M` lies in the sum of the
`sl(2)`-modules `span{(E⁺)ˡ v}` of the four singular vectors. -/
theorem howeModule_le_sup (hn : 0 < n) :
    S.howeModule M₀ ≤ lowestSpan S.howeEp M₀ ⊔ lowestSpan S.howeEp (S.howeQ M₀ a b k) ⊔
      lowestSpan S.howeEp (S.hz M₀) ⊔ lowestSpan S.howeEp (S.hzDagger M₀) := by
  set E := S.howeEp
  set W := lowestSpan E M₀ ⊔ lowestSpan E (S.howeQ M₀ a b k) ⊔ lowestSpan E (S.hz M₀) ⊔
    lowestSpan E (S.hzDagger M₀) with hW
  have hEz : S.hz * E = E * S.hz := by
    simp only [E, howeEp, mul_smul_comm, smul_mul_assoc, S.hz_mul_hNormSq]
  have hEzd : S.hzDagger * E = E * S.hzDagger := by
    simp only [E, howeEp, mul_smul_comm, smul_mul_assoc, S.hzDagger_mul_hNormSq]
  have hWE : ∀ u ∈ W, E u ∈ W := fun u hu => by
    obtain ⟨x1, h1, x4, h4, x2, h2, x3, h3, rfl⟩ := mem_sup₄ hu
    simp only [map_add]
    exact add_mem (add_mem (add_mem (Submodule.mem_sup_left (Submodule.mem_sup_left
      (Submodule.mem_sup_left (lowestSpan_X_stable h1))))
      (Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right
        (lowestSpan_X_stable h4)))))
      (Submodule.mem_sup_left (Submodule.mem_sup_right (lowestSpan_X_stable h2))))
      (Submodule.mem_sup_right (lowestSpan_X_stable h3))
  have hm1 : ∀ u ∈ lowestSpan E M₀, u ∈ W := fun u hu =>
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hu))
  have hm4 : ∀ u ∈ lowestSpan E (S.howeQ M₀ a b k), u ∈ W := fun u hu =>
    Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right hu))
  have hm2 : ∀ u ∈ lowestSpan E (S.hz M₀), u ∈ W := fun u hu =>
    Submodule.mem_sup_left (Submodule.mem_sup_right hu)
  have hm3 : ∀ u ∈ lowestSpan E (S.hzDagger M₀), u ∈ W := fun u hu => Submodule.mem_sup_right hu
  have hE1 : ∀ w, E w ∈ lowestSpan E w := fun w => by
    simpa using pow_apply_mem_lowestSpan E w 1
  have hw0 : ∀ w, w ∈ lowestSpan E w := fun w => by
    simpa using pow_apply_mem_lowestSpan E w 0
  have hab : ((a : ℂ) + b + n) ≠ 0 := by norm_cast; omega
  -- `T` commuting with `E` and with `T v ∈ W` maps `span{Eˡ v}` into `W`
  have key : ∀ {T : Module.End ℂ M}, T * E = E * T → ∀ v, T v ∈ W →
      ∀ u ∈ lowestSpan E v, T u ∈ W := fun hT v hv u hu =>
    lowestSpan_le hv hWE (map_mem_lowestSpan hT hu)
  have hzW : ∀ u ∈ W, S.hz u ∈ W := fun u hu => by
    obtain ⟨x1, h1, x4, h4, x2, h2, x3, h3, rfl⟩ := mem_sup₄ hu
    simp only [map_add]
    refine add_mem (add_mem (add_mem (key hEz _ (hm2 _ (hw0 _)) _ h1) (key hEz _ ?_ _ h4))
      (key hEz _ ?_ _ h2)) (key hEz _ ?_ _ h3)
    · rw [hz_howeQ]; exact W.smul_mem _ (hm2 _ (hE1 _))
    · rw [← mul_apply_eq_comp, S.hz_mul_hz, LinearMap.zero_apply]; exact zero_mem _
    · refine (W.smul_mem_iff hab).1 ?_
      rw [S.howeQ_add_hz_hzDagger (k := k)]
      exact add_mem (hm4 _ (hw0 _)) (W.smul_mem _ (hm1 _ (hE1 _)))
  have hzdW : ∀ u ∈ W, S.hzDagger u ∈ W := fun u hu => by
    obtain ⟨x1, h1, x4, h4, x2, h2, x3, h3, rfl⟩ := mem_sup₄ hu
    simp only [map_add]
    refine add_mem (add_mem (add_mem (key hEzd _ (hm3 _ (hw0 _)) _ h1) (key hEzd _ ?_ _ h4))
      (key hEzd _ ?_ _ h2)) (key hEzd _ ?_ _ h3)
    · rw [hzDagger_howeQ]; exact W.smul_mem _ (hm3 _ (hE1 _))
    · refine (W.smul_mem_iff hab).1 ?_
      rw [S.howeQ_add_hzDagger_hz (k := k)]
      exact sub_mem (W.smul_mem _ (hm1 _ (hE1 _))) (hm4 _ (hw0 _))
    · rw [← mul_apply_eq_comp, S.hzDagger_mul_hzDagger, LinearMap.zero_apply]; exact zero_mem _
  exact S.howeModule_le (hm1 _ (hw0 _)) hzW hzdW

/-- `Z` and the `sl(2)`-Casimir `Ω = (2H)² − 2(2H) + 4E⁺E⁻` act by scalars on the four
modules; `Ω` separates `Ũ⁽¹⁾` from `Ũ⁽²⁾`, `Z` separates them from `W⁽¹⁾`, `W⁽²⁾`: a sum
`x₁ + x₄ + x₂ + x₃` in a subspace stable under `z`, `z†`, `∂_z`, `∂_z†` has each part in it. -/
theorem howe_parts_mem (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0)
    (hE : S.hEuler M₀ = (a : ℂ) • M₀) (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀)
    (hβ : S.spinEuler M₀ = k • M₀) (hn : 0 < n) {U : Submodule ℂ M}
    (hz : ∀ u ∈ U, S.hz u ∈ U) (hzd : ∀ u ∈ U, S.hzDagger u ∈ U)
    (hd : ∀ u ∈ U, S.hDirac u ∈ U) (hdd : ∀ u ∈ U, S.hDiracDagger u ∈ U)
    {x₁ x₄ x₂ x₃ : M} (h1 : x₁ ∈ lowestSpan S.howeEp M₀)
    (h4 : x₄ ∈ lowestSpan S.howeEp (S.howeQ M₀ a b k)) (h2 : x₂ ∈ lowestSpan S.howeEp (S.hz M₀))
    (h3 : x₃ ∈ lowestSpan S.howeEp (S.hzDagger M₀)) (hu : x₁ + x₄ + x₂ + x₃ ∈ U) :
    x₁ ∈ U ∧ x₄ ∈ U ∧ x₂ ∈ U ∧ x₃ ∈ U := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12⟩ :=
    S.howe_singular (a := (a : ℂ)) (b := (b : ℂ)) h₁ h₂ hE hE' hβ
  have hQ : S.howeQ M₀ a b k =
      ((a : ℂ) + k) • S.hz (S.hzDagger M₀) - ((n : ℂ) + b - k) • S.hzDagger (S.hz M₀) := rfl
  rw [← hQ] at s10 s11 s12
  -- stability of `U`
  have hstab : ∀ T : Module.End ℂ M, (∀ u ∈ U, T u ∈ U) → ∀ T' : Module.End ℂ M,
      (∀ u ∈ U, T' u ∈ U) → ∀ u ∈ U, (T * T') u ∈ U := fun T hT T' hT' u hu => by
    rw [mul_apply_eq_comp]; exact hT _ (hT' _ hu)
  have hadd : ∀ T T' : Module.End ℂ M, (∀ u ∈ U, T u ∈ U) → (∀ u ∈ U, T' u ∈ U) →
      ∀ u ∈ U, (T + T') u ∈ U := fun T T' hT hT' u hu => by
    rw [LinearMap.add_apply]; exact add_mem (hT _ hu) (hT' _ hu)
  have hsub : ∀ T T' : Module.End ℂ M, (∀ u ∈ U, T u ∈ U) → (∀ u ∈ U, T' u ∈ U) →
      ∀ u ∈ U, (T - T') u ∈ U := fun T T' hT hT' u hu => by
    rw [LinearMap.sub_apply]; exact sub_mem (hT _ hu) (hT' _ hu)
  have hsm : ∀ (c : ℂ) (T : Module.End ℂ M), (∀ u ∈ U, T u ∈ U) → ∀ u ∈ U, (c • T) u ∈ U :=
    fun c T hT u hu => by rw [LinearMap.smul_apply]; exact U.smul_mem c (hT _ hu)
  have hP : ∀ u ∈ U, (S.hzDagger * S.hDiracDagger + S.hDiracDagger * S.hzDagger) u ∈ U :=
    hadd _ _ (hstab _ hzd _ hdd) (hstab _ hdd _ hzd)
  have hP' : ∀ u ∈ U, (S.hz * S.hDirac + S.hDirac * S.hz) u ∈ U :=
    hadd _ _ (hstab _ hz _ hd) (hstab _ hd _ hz)
  have hZ : ∀ u ∈ U, S.howeZ u ∈ U := by
    rw [howeZ_eq_anticomm]; exact hsm _ _ (hsub _ _ hP hP')
  have hH : ∀ u ∈ U, ((2 : ℂ) • S.howeH) u ∈ U := by
    rw [howeH_eq_anticomm]; exact hsm _ _ (hsm _ _ (hadd _ _ hP hP'))
  have hEp : ∀ u ∈ U, S.howeEp u ∈ U := by
    rw [howeEp_eq]; exact hsm _ _ (hadd _ _ (hstab _ hz _ hzd) (hstab _ hzd _ hz))
  have hEm : ∀ u ∈ U, S.howeEm u ∈ U := by
    rw [howeEm, hLap]; exact hsm _ _ (hadd _ _ (hstab _ hd _ hdd) (hstab _ hdd _ hd))
  -- `Z` on the parts
  have zsc : ∀ {v : M} {ν : ℂ}, ((2 : ℂ) • S.howeZ) v = ν • v → S.howeZ v = ((1 / 2 : ℂ) * ν) • v :=
    fun {v ν} hv => by rw [mul_smul, ← hv, LinearMap.smul_apply]; module
  have z1 := S.howeZ_of_mem_lowestSpan (zsc s3) h1
  have z4 := S.howeZ_of_mem_lowestSpan (zsc s12) h4
  have z2 := S.howeZ_of_mem_lowestSpan (zsc s6) h2
  have z3 := S.howeZ_of_mem_lowestSpan (zsc s9) h3
  have z14 : S.howeZ (x₁ + x₄) = ((1 / 2 : ℂ) * (n - 2 * k + b - a)) • (x₁ + x₄) := by
    rw [map_add, z1, z4, smul_add]
  obtain ⟨h14, hx2, hx3⟩ := mem_of_add_mem_of_eigen₃ hZ z14 z2 z3
    (fun h => one_ne_zero (by linear_combination -2 * h : (1 : ℂ) = 0))
    (fun h => one_ne_zero (by linear_combination 2 * h : (1 : ℂ) = 0))
    (fun h => one_ne_zero (by linear_combination h : (1 : ℂ) = 0)) hu
  -- the Casimir on `Ũ⁽¹⁾`, `Ũ⁽²⁾`
  have T := S.isSlTwoTriple_howe
  set Ω := (2 : ℂ) • S.howeH * ((2 : ℂ) • S.howeH) - (2 : ℂ) • ((2 : ℂ) • S.howeH) +
    (4 : ℂ) • (S.howeEp * S.howeEm)
  have hΩ : ∀ u ∈ U, Ω u ∈ U :=
    hadd _ _ (hsub _ _ (hstab _ hH _ hH) (hsm _ _ hH)) (hsm _ _ (hstab _ hEp _ hEm))
  have o1 := T.casimir_of_mem_lowestSpan s2 s1 h1
  have o4 := T.casimir_of_mem_lowestSpan s11 s10 h4
  obtain ⟨hx1, hx4⟩ := mem_of_add_mem_of_eigen hΩ o1 o4 (fun h => by
    have : (4 : ℂ) * ((a : ℂ) + b + n) = 0 := by linear_combination -h
    norm_cast at this; omega) h14
  exact ⟨hx1, hx4, hx2, hx3⟩

/-- **(12)**: `𝕍 = (Ũ⁽¹⁾ ⊕ Ũ⁽²⁾) ⊕ (W⁽¹⁾ ⊕ W⁽²⁾)`, the sum of the `sl(2)`-modules
`span{(E⁺)ˡ v}` of the four singular vectors, and the sum is direct. -/
theorem howeModule_eq_sup (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0)
    (hE : S.hEuler M₀ = (a : ℂ) • M₀) (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀)
    (hβ : S.spinEuler M₀ = k • M₀) (hn : 0 < n) :
    S.howeModule M₀ = lowestSpan S.howeEp M₀ ⊔ lowestSpan S.howeEp (S.howeQ M₀ a b k) ⊔
      lowestSpan S.howeEp (S.hz M₀) ⊔ lowestSpan S.howeEp (S.hzDagger M₀) ∧
    ∀ {x₁ x₄ x₂ x₃ : M}, x₁ ∈ lowestSpan S.howeEp M₀ →
      x₄ ∈ lowestSpan S.howeEp (S.howeQ M₀ a b k) → x₂ ∈ lowestSpan S.howeEp (S.hz M₀) →
      x₃ ∈ lowestSpan S.howeEp (S.hzDagger M₀) → x₁ + x₄ + x₂ + x₃ = 0 →
      x₁ = 0 ∧ x₄ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
  refine ⟨le_antisymm (S.howeModule_le_sup hn) ?_, fun h1 h4 h2 h3 h0 => ?_⟩
  · set V := S.howeModule M₀
    have hw : ∀ (bb : Bool) (s : ℕ), S.hWord bb s M₀ ∈ V := fun bb s =>
      Submodule.subset_span ⟨(bb, s), rfl⟩
    have hEV : ∀ u ∈ V, S.howeEp u ∈ V := fun u hu => by
      rw [howeEp_eq, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
        mul_apply_eq_comp]
      exact V.smul_mem _ (add_mem (S.hz_mem_howeModule (S.hzDagger_mem_howeModule hu))
        (S.hzDagger_mem_howeModule (S.hz_mem_howeModule hu)))
    have h0 : M₀ ∈ V := by simpa [hWord] using hw true 0
    refine sup_le (sup_le (sup_le (lowestSpan_le h0 hEV) (lowestSpan_le ?_ hEV))
      (lowestSpan_le (S.hz_mem_howeModule h0) hEV))
      (lowestSpan_le (S.hzDagger_mem_howeModule h0) hEV)
    exact sub_mem (V.smul_mem _ (S.hz_mem_howeModule (S.hzDagger_mem_howeModule h0)))
      (V.smul_mem _ (S.hzDagger_mem_howeModule (S.hz_mem_howeModule h0)))
  · have := S.howe_parts_mem h₁ h₂ hE hE' hβ hn (U := ⊥) (by simp) (by simp) (by simp)
      (by simp) h1 h4 h2 h3 (by rw [h0]; exact zero_mem _)
    simpa using this

/-- **[BDeSES10, Proposition 2]: `𝕍 = span{w_s^{(i)} M}` is irreducible**: for `M` `h`-monogenic
of degree `(a, b)` and spinor degree `k`, `n ≥ 1`, `c₁ = a + k ≠ 0`, `c₂ = n + b − k ≠ 0`, a
nonzero subspace of `𝕍` stable under `z`, `z†`, `∂_z`, `∂_z†` is all of `𝕍`. -/
theorem eq_howeModule (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0)
    (hE : S.hEuler M₀ = (a : ℂ) • M₀) (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀)
    (hβ : S.spinEuler M₀ = k • M₀) (hn : 0 < n) (hc₁ : (a : ℂ) + k ≠ 0)
    (hc₂ : (n : ℂ) + b - k ≠ 0) {U : Submodule ℂ M} (hU : U ≤ S.howeModule M₀)
    (hz : ∀ u ∈ U, S.hz u ∈ U) (hzd : ∀ u ∈ U, S.hzDagger u ∈ U)
    (hd : ∀ u ∈ U, S.hDirac u ∈ U) (hdd : ∀ u ∈ U, S.hDiracDagger u ∈ U) (hne : U ≠ ⊥) :
    U = S.howeModule M₀ := by
  refine le_antisymm hU (S.howeModule_le ?_ hz hzd)
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨x₁, h1, x₄, h4, x₂, h2, x₃, h3, rfl⟩ := mem_sup₄ (S.howeModule_le_sup (k := k) hn (hU huU))
  obtain ⟨hx1, hx4, hx2, hx3⟩ := S.howe_parts_mem h₁ h₂ hE hE' hβ hn hz hzd hd hdd h1 h4 h2 h3 huU
  obtain ⟨s1, s2, -, s4, s5, -, s7, s8, -, s10, s11, -⟩ :=
    S.howe_singular (a := (a : ℂ)) (b := (b : ℂ)) h₁ h₂ hE hE' hβ
  obtain ⟨l1, -, -, l4, l5⟩ := S.howe_lowering (a := (a : ℂ)) (b := (b : ℂ)) h₁ h₂ hE hE' hβ
  have T := S.isSlTwoTriple_howe
  have hEp : ∀ u ∈ U, S.howeEp u ∈ U := fun u hu => by
    rw [howeEp_eq, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    exact U.smul_mem _ (add_mem (hz _ (hzd _ hu)) (hzd _ (hz _ hu)))
  have hEm : ∀ u ∈ U, S.howeEm u ∈ U := fun u hu => by
    rw [howeEm_apply, hLap_apply]
    exact U.smul_mem _ (add_mem (hd _ (hdd _ hu)) (hdd _ (hd _ hu)))
  have hc : ∀ c : ℕ, ∀ i : ℕ, ((a : ℂ) + b + n + c) + i ≠ 0 := fun c i => by
    norm_cast; omega
  by_cases e1 : x₁ = 0
  · by_cases e4 : x₄ = 0
    · by_cases e2 : x₂ = 0
      · have e3 : x₃ ≠ 0 := by rintro rfl; exact hu0 (by simp [e1, e4, e2])
        have := mem_of_mem_lowestSpan T (by simpa using s8) s7 (by simpa using hc 1) hEp hEm hx3
          h3 e3
        exact (U.smul_mem_iff hc₂).1 (l4 ▸ hdd _ this)
      · have := mem_of_mem_lowestSpan T (by simpa using s5) s4 (by simpa using hc 1) hEp hEm hx2
          h2 e2
        exact (U.smul_mem_iff hc₁).1 (l1 ▸ hd _ this)
    · have := mem_of_mem_lowestSpan T (by simpa using s11) s10 (by simpa using hc 2) hEp hEm hx4
        h4 e4
      have h' := hd _ (hdd _ this)
      rw [l5] at h'
      refine (U.smul_mem_iff ?_).1 h'
      refine neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hc₁ hc₂) fun h0 => hc 1 0 ?_)
      push_cast
      linear_combination h0
  · exact mem_of_mem_lowestSpan T (by simpa using s2) s1 (by simpa using hc 0) hEp hEm hx1 h1 e1

omit S in
/-- `T E = E T + C` with `E`, `C` keeping `V` maps `span{Eˡ v}` into `V` once `v`, `T v ∈ V`. -/
private theorem map_lowestSpan_mem_of_commutator {T E C : Module.End ℂ M} (hTE : T * E = E * T + C)
    {V : Submodule ℂ M} (hEV : ∀ u ∈ V, E u ∈ V) (hCV : ∀ u ∈ V, C u ∈ V) {v : M} (hv : v ∈ V)
    (hTv : T v ∈ V) {u : M} (hu : u ∈ lowestSpan E v) : T u ∈ V := by
  have key : ∀ l : ℕ, (E ^ l) v ∈ V ∧ T ((E ^ l) v) ∈ V := fun l => by
    induction l with
    | zero => simpa using ⟨hv, hTv⟩
    | succ l ih =>
      rw [pow_succ', mul_apply_eq_comp, ← mul_apply_eq_comp T, hTE, LinearMap.add_apply,
        mul_apply_eq_comp]
      exact ⟨hEV _ ih.1, add_mem (hEV _ ih.2) (hCV _ ih.1)⟩
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨l, rfl⟩ := hx; exact (key l).2
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- **The invariance of `𝕍`**: `∂_z`, `∂_z†` keep `𝕍` (`[∂_z, E⁺] = ½z†`, `[∂_z†, E⁺] = ½z`,
and the lowering of the four singular vectors). -/
theorem hDirac_mem_howeModule (h₁ : S.hDirac M₀ = 0) (h₂ : S.hDiracDagger M₀ = 0)
    (hE : S.hEuler M₀ = (a : ℂ) • M₀) (hE' : S.hEulerDagger M₀ = (b : ℂ) • M₀)
    (hβ : S.spinEuler M₀ = k • M₀) (hn : 0 < n) {u : M} (hu : u ∈ S.howeModule M₀) :
    S.hDirac u ∈ S.howeModule M₀ ∧ S.hDiracDagger u ∈ S.howeModule M₀ := by
  set V := S.howeModule M₀
  have hEV : ∀ u ∈ V, S.howeEp u ∈ V := fun u hu => by
    rw [howeEp_eq, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp,
      mul_apply_eq_comp]
    exact V.smul_mem _ (add_mem (S.hz_mem_howeModule (S.hzDagger_mem_howeModule hu))
      (S.hzDagger_mem_howeModule (S.hz_mem_howeModule hu)))
  have h0 : M₀ ∈ V := Submodule.subset_span ⟨(true, 0), by simp [hWord]⟩
  have hzM : S.hz M₀ ∈ V := S.hz_mem_howeModule h0
  have hzdM : S.hzDagger M₀ ∈ V := S.hzDagger_mem_howeModule h0
  have hQ : S.howeQ M₀ a b k ∈ V := sub_mem (V.smul_mem _ (S.hz_mem_howeModule hzdM))
    (V.smul_mem _ (S.hzDagger_mem_howeModule hzM))
  obtain ⟨l1, l2, l3, l4, -⟩ := S.howe_lowering (a := (a : ℂ)) (b := (b : ℂ)) h₁ h₂ hE hE' hβ
  have c1 : S.hDirac * S.howeEp = S.howeEp * S.hDirac + (1 / 2 : ℂ) • S.hzDagger := by
    rw [howeEp, mul_smul_comm, S.nf_hDirac_hNormSq, smul_mul_assoc, smul_add]
  have c2 : S.hDiracDagger * S.howeEp = S.howeEp * S.hDiracDagger + (1 / 2 : ℂ) • S.hz := by
    rw [howeEp, mul_smul_comm, S.nf_hDiracDagger_hNormSq, smul_mul_assoc, smul_add]
  have hzdV : ∀ u ∈ V, ((1 / 2 : ℂ) • S.hzDagger) u ∈ V := fun u hu => by
    rw [LinearMap.smul_apply]; exact V.smul_mem _ (S.hzDagger_mem_howeModule hu)
  have hzV : ∀ u ∈ V, ((1 / 2 : ℂ) • S.hz) u ∈ V := fun u hu => by
    rw [LinearMap.smul_apply]; exact V.smul_mem _ (S.hz_mem_howeModule hu)
  have dQ : S.hDirac (S.howeQ M₀ a b k) =
      (((a : ℂ) + k) * ((a : ℂ) + k + 1) + ((n : ℂ) + b - k) * ((a : ℂ) + k)) •
        S.hzDagger M₀ := by
    simp only [howeQ, map_sub, map_smul, hDirac_hz_apply, hDirac_hzDagger_apply, h₁, l1,
      spinEuler_hzDagger_apply, hEuler_hzDagger_apply, hβ, hE, map_zero, neg_zero, zero_add]
    module
  have dQ' : S.hDiracDagger (S.howeQ M₀ a b k) =
      (-(((a : ℂ) + k) * ((n : ℂ) + b - k)) -
        ((n : ℂ) + b - k) * ((n : ℂ) - (k - 1) + b)) • S.hz M₀ := by
    simp only [howeQ, map_sub, map_smul, hDiracDagger_hzDagger_apply, hDiracDagger_hz_apply, h₂, l4,
      spinEuler_hz_apply, hEulerDagger_hz_apply, hβ, hE', map_zero, neg_zero, zero_add]
    module
  obtain ⟨x₁, h1, x₄, h4, x₂, h2, x₃, h3, rfl⟩ := mem_sup₄ (S.howeModule_le_sup (k := k) hn hu)
  simp only [map_add]
  exact ⟨add_mem (add_mem (add_mem
    (map_lowestSpan_mem_of_commutator c1 hEV hzdV h0 (by rw [h₁]; exact zero_mem _) h1)
    (map_lowestSpan_mem_of_commutator c1 hEV hzdV hQ (by rw [dQ]; exact V.smul_mem _ hzdM) h4))
    (map_lowestSpan_mem_of_commutator c1 hEV hzdV hzM (by rw [l1]; exact V.smul_mem _ h0) h2))
    (map_lowestSpan_mem_of_commutator c1 hEV hzdV hzdM (by rw [l3]; exact zero_mem _) h3),
    add_mem (add_mem (add_mem
    (map_lowestSpan_mem_of_commutator c2 hEV hzV h0 (by rw [h₂]; exact zero_mem _) h1)
    (map_lowestSpan_mem_of_commutator c2 hEV hzV hQ (by rw [dQ']; exact V.smul_mem _ hzM) h4))
    (map_lowestSpan_mem_of_commutator c2 hEV hzV hzM (by rw [l2]; exact zero_mem _) h2))
    (map_lowestSpan_mem_of_commutator c2 hEV hzV hzdM (by rw [l4]; exact V.smul_mem _ h0) h3)⟩

end Prop2

end DiracWeylSystem

end ClassicalAnalysis
