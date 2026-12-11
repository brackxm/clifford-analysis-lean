/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DiracWeyl.HermitianHoweDecomposition
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The splitting of the spherical monogenics into `h`-monogenic pieces

[BDS10, §§5–6]: on the `A`-valued polynomials `ℂ[z, zᶜ] ⊗ A` of the Hermitean Dirac–Weyl system
(`hPolyDW 𝔊`), the pieces `P^{(v)}_{a,b}` of bidegree `(a, b)` and spinor degree `v`
(`hPolySpin`, `β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ = n − v`) decompose the polynomials (`isInternal_hPolySpin`), with the
components `hComp`; the Hermitean operators shift the pieces (`hDirac_mem_hPolySpin`, …), so they
shift the components (`hComp_map`).

* **Lemma 1** (`dirac_eq_zero_iff`): on a bidegree monogenicity is `h`-monogenicity.
* **Proposition 1** (`hHMonDeg_eq_iSup`, `hHMonDeg_eq_inf_ker_hDirac`): the `h`-monogenics of
  degree `k` are `⨁ M^{(v)}_{a,k−a}`, the monogenics killed by `∂_z` (or by `∂_z†`); the
  components of a monogenic are in `Ker ∂_z∂_z† ∩ Ker ∂_z†∂_z` (`hComp_hDirac_hDiracDagger`).
* **Lemmas 2–3, Proposition 2** (`map_hDirac_hMonDeg_eq`): `∂_z M_k = ∂_z† M_k =
  ⨁_{a<k} ⨁_{0<v<n} M^{(v)}_{a,k−a−1}`, with the inverse `ψ = (z/(a + n − v) + z†/(k − a − 1 + v)) φ`
  (`hPsi_spec`).
* **Theorem 1** (`hMonDeg_eq_sup`, `iSupIndep_hPsi`): `M_k = HM_k ⊕ ⨁ ψ M^{(v)}_{a,k−a−1}`, with
  the projections (`hComp_projection`).
* **(8)** (`hHarmSpin_eq`, `hHarmSpin_unique`, `hHarmSpin_projection`):
  `H^{(v)}_{a,b} = M^{(v)}_{a,b} ⊕ z M^{(v−1)}_{a−1,b} ⊕ z† M^{(v+1)}_{a,b−1} ⊕
  (z z†/(b − 1 + v) − z† z/(a − 1 + n − v)) M^{(v)}_{a−1,b−1}`, built from `u = ∂_z†∂_z H` and the
  lowering identities (`hTop_spec`); `M^{(0)}_{a,b} = 0` for `b ≠ 0` and `M^{(n)}_{a,b} = 0` for
  `a ≠ 0` (`hMonSpin_zero_eq_bot`, `hMonSpin_n_eq_bot`) give the cases `v = 0`, `v = n`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}

/-! ## Bidegrees and spinor degrees -/

variable (A n) in
/-- **The bidegrees are independent**, indexed by `ℤ × ℤ`. -/
theorem iSupIndep_hPolyHom_int : iSupIndep fun x : ℤ × ℤ => hPolyHom A n x.1 x.2 := by
  refine iSupIndep_of_fiber (fun x : ℤ × ℤ => (x.1 : ℂ))
    (Module.End.eigenspaces_iSupIndep (hzPolyOp A (hzEulerOp n)))
    (fun x v hv => Module.End.mem_eigenspace_iff.2 (by simpa using hzEulerOp_of_mem hv))
    fun c => ?_
  refine ((Module.End.eigenspaces_iSupIndep (hzPolyOp A (hzEulerDaggerOp n))).comp
    (f := fun y : {x : ℤ × ℤ // (x.1 : ℂ) = c} => (y.1.2 : ℂ)) ?_).mono fun y v hv =>
      Module.End.mem_eigenspace_iff.2 (by simpa using hzEulerDaggerOp_of_mem hv)
  rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ e
  simp only [Int.cast_inj] at e
  have : a = a' := by simp only at h h'; exact_mod_cast h.trans h'.symm
  subst e this; rfl

/-- **Distinct bidegrees meet in `0`.** -/
theorem disjoint_hPolyHom {k l k' l' : ℤ} (h : (k, l) ≠ (k', l')) :
    Disjoint (hPolyHom A n k l) (hPolyHom A n k' l') :=
  (iSupIndep_hPolyHom_int A n).pairwiseDisjoint h

variable (𝔊 : CliffordGens A (n + n))

/-- **A spinor degree outside `0, …, n` is `0`**: `β v = c v` with `c ∉ {0, …, n}` gives `v = 0`. -/
theorem eq_zero_of_spinEuler_eq {v : HPoly A n} {c : ℂ} (h : (hPolyDW 𝔊).spinEuler v = c • v)
    (hc : ∀ i ∈ Finset.range (n + 1), c ≠ (i : ℂ)) : v = 0 := by
  by_contra hv
  have e := LinearMap.congr_fun (hPolyDW 𝔊).aeval_spinEuler_nodal v
  rw [Module.End.aeval_apply_of_hasEigenvector (Module.End.hasEigenvector_iff.2
    ⟨Module.End.mem_eigenspace_iff.2 h, hv⟩), LinearMap.zero_apply,
    smul_eq_zero] at e
  exact e.elim (Lagrange.eval_nodal_not_at_node hc) hv

/-- **`P^{(v)}_{a,b}`**: the polynomials of bidegree `(a, b)` with values in `S^{(v)}`, read as
`β = n − v` (`β = ∑ⱼ 𝔣ⱼ†𝔣ⱼ`, so that `β^c = ∑ⱼ 𝔣ⱼ𝔣ⱼ† = n − β = v`). -/
def hPolySpin (a b v : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolyHom A n a b ⊓ Module.End.eigenspace (hPolyDW 𝔊).spinEuler ((n : ℂ) - v)

/-- **`M^{(v)}_{a,b}`**: the `h`-monogenic polynomials of `P^{(v)}_{a,b}`. -/
def hMonSpin (a b v : ℤ) : Submodule ℂ (HPoly A n) :=
  hMonPoly 𝔊 a b ⊓ Module.End.eigenspace (hPolyDW 𝔊).spinEuler ((n : ℂ) - v)

theorem mem_hPolySpin {a b v : ℤ} {f : HPoly A n} :
    f ∈ hPolySpin 𝔊 a b v ↔
      f ∈ hPolyHom A n a b ∧ (hPolyDW 𝔊).spinEuler f = ((n : ℂ) - v) • f := by
  rw [hPolySpin, Submodule.mem_inf, Module.End.mem_eigenspace_iff]

theorem mem_hMonSpin {a b v : ℤ} {f : HPoly A n} :
    f ∈ hMonSpin 𝔊 a b v ↔ f ∈ hPolySpin 𝔊 a b v ∧ (hPolyDW 𝔊).hDirac f = 0 ∧
      (hPolyDW 𝔊).hDiracDagger f = 0 := by
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h4⟩, h2, h3⟩
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

theorem hMonSpin_le (a b v : ℤ) : hMonSpin 𝔊 a b v ≤ hPolySpin 𝔊 a b v :=
  fun _ hf => ((mem_hMonSpin 𝔊).1 hf).1

theorem hPolySpin_eq_bot {a b v : ℤ} (h : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v) :
    hPolySpin 𝔊 a b v = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨h1, h2⟩ := (mem_hPolySpin 𝔊).1 hf
  rw [Submodule.mem_bot]
  rcases h with h | h | h
  · rwa [hPolyHom_eq_bot_of_neg_left h, Submodule.mem_bot] at h1
  · rwa [hPolyHom_eq_bot_of_neg_right h, Submodule.mem_bot] at h1
  · refine eq_zero_of_spinEuler_eq 𝔊 h2 fun i hi e => ?_
    have hi' := Finset.mem_range.1 hi
    have : ((n : ℤ) - v : ℤ) = (i : ℤ) := by exact_mod_cast e
    omega

theorem hMonSpin_eq_bot {a b v : ℤ} (h : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v) :
    hMonSpin 𝔊 a b v = ⊥ :=
  eq_bot_iff.2 ((hMonSpin_le 𝔊 a b v).trans (hPolySpin_eq_bot 𝔊 h).le)

/-! ## The Hermitean operators on the pieces -/

section Maps

variable {a b v : ℤ} {f : HPoly A n}

theorem hDirac_mem_hPolySpin (hf : f ∈ hPolySpin 𝔊 a b v) :
    (hPolyDW 𝔊).hDirac f ∈ hPolySpin 𝔊 (a - 1) b (v - 1) := by
  obtain ⟨h1, h2⟩ := (mem_hPolySpin 𝔊).1 hf
  refine (mem_hPolySpin 𝔊).2 ⟨hDirac_mem_hPolyHom 𝔊 h1, ?_⟩
  have := (hPolyDW 𝔊).hDirac_spinEuler_apply f
  rw [h2, map_smul] at this
  rw [eq_add_of_sub_eq this.symm]
  push_cast
  module

theorem hDiracDagger_mem_hPolySpin (hf : f ∈ hPolySpin 𝔊 a b v) :
    (hPolyDW 𝔊).hDiracDagger f ∈ hPolySpin 𝔊 a (b - 1) (v + 1) := by
  obtain ⟨h1, h2⟩ := (mem_hPolySpin 𝔊).1 hf
  refine (mem_hPolySpin 𝔊).2 ⟨hDiracDagger_mem_hPolyHom 𝔊 h1, ?_⟩
  have := (hPolyDW 𝔊).hDiracDagger_spinEuler_apply f
  rw [h2, map_smul] at this
  rw [eq_sub_of_add_eq this.symm]
  push_cast
  module

theorem hz_mem_hPolySpin (hf : f ∈ hPolySpin 𝔊 a b v) :
    (hPolyDW 𝔊).hz f ∈ hPolySpin 𝔊 (a + 1) b (v + 1) := by
  obtain ⟨h1, h2⟩ := (mem_hPolySpin 𝔊).1 hf
  refine (mem_hPolySpin 𝔊).2 ⟨hz_mem_hPolyHom 𝔊 h1, ?_⟩
  rw [(hPolyDW 𝔊).spinEuler_hz_apply, h2, map_smul]
  push_cast
  module

theorem hzDagger_mem_hPolySpin (hf : f ∈ hPolySpin 𝔊 a b v) :
    (hPolyDW 𝔊).hzDagger f ∈ hPolySpin 𝔊 a (b + 1) (v - 1) := by
  obtain ⟨h1, h2⟩ := (mem_hPolySpin 𝔊).1 hf
  refine (mem_hPolySpin 𝔊).2 ⟨hzDagger_mem_hPolyHom 𝔊 h1, ?_⟩
  rw [(hPolyDW 𝔊).spinEuler_hzDagger_apply, h2, map_smul]
  push_cast
  module

end Maps

/-! ## The decomposition into the pieces `P^{(v)}_{a,b}` -/

private theorem iSupIndep_hPolySpin : iSupIndep fun x : ℤ × ℤ × ℤ => hPolySpin 𝔊 x.1 x.2.1 x.2.2 := by
  refine iSupIndep_of_fiber (fun x : ℤ × ℤ × ℤ => (x.1, x.2.1)) (iSupIndep_hPolyHom_int A n)
    (fun x => inf_le_left) fun c => ?_
  refine ((Module.End.eigenspaces_iSupIndep (hPolyDW 𝔊).spinEuler).comp
    (f := fun y : {x : ℤ × ℤ × ℤ // (x.1, x.2.1) = c} => (n : ℂ) - y.1.2.2) ?_).mono
      fun y => inf_le_right
  rcases c with ⟨c1, c2⟩
  rintro ⟨⟨a, b, v⟩, h⟩ ⟨⟨a', b', v'⟩, h'⟩ e
  simp only [sub_right_inj, Int.cast_inj] at e
  simp only [Prod.mk.injEq] at h h'
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := h'
  subst e
  rfl

theorem hPolyHom_le_iSup_hPolySpin (a b : ℤ) :
    hPolyHom A n a b ≤ ⨆ v ∈ Finset.Icc 0 (n : ℤ), hPolySpin 𝔊 a b v := by
  refine (eq_iSup_inf_eigenspace (hPolyDW 𝔊).spinEuler (Finset.range (n + 1))
    (fun i : ℕ => (i : ℂ)) (injOn_natCast_range _) (hPolyDW 𝔊).aeval_spinEuler_nodal
    (U := hPolyHom A n a b) fun _ hv => spinEuler_mem_hPolyHom 𝔊 hv).le.trans
    (iSup₂_le fun j hj => ?_)
  have hj' := Finset.mem_range.1 hj
  refine le_iSup₂_of_le ((n : ℤ) - j) (by rw [Finset.mem_Icc]; omega) (le_of_eq ?_)
  rw [hPolySpin]
  congr 2
  push_cast
  ring

private theorem iSup_hPolySpin : ⨆ x : ℤ × ℤ × ℤ, hPolySpin 𝔊 x.1 x.2.1 x.2.2 = ⊤ := by
  rw [eq_top_iff, ← iSup_hPolyHom A n]
  refine iSup_le fun x => (hPolyHom_le_iSup_hPolySpin 𝔊 _ _).trans
    (iSup₂_le fun v _ => le_iSup_of_le ((x.1 : ℤ), (x.2 : ℤ), v) le_rfl)

theorem isInternal_hPolySpin :
    DirectSum.IsInternal fun x : ℤ × ℤ × ℤ => hPolySpin 𝔊 x.1 x.2.1 x.2.2 :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_hPolySpin 𝔊, iSup_hPolySpin 𝔊⟩

/-- **The component `P^{(v)}_{a,b}` of a polynomial**, `x = (a, b, v)`. -/
def hComp (x : ℤ × ℤ × ℤ) : HPoly A n →ₗ[ℂ] HPoly A n :=
  (hPolySpin 𝔊 x.1 x.2.1 x.2.2).subtype ∘ₗ
    (DirectSum.component ℂ (ℤ × ℤ × ℤ) (fun x => hPolySpin 𝔊 x.1 x.2.1 x.2.2) x) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun x : ℤ × ℤ × ℤ =>
        hPolySpin 𝔊 x.1 x.2.1 x.2.2) (isInternal_hPolySpin 𝔊)).symm.toLinearMap

theorem hComp_mem (x : ℤ × ℤ × ℤ) (f : HPoly A n) :
    hComp 𝔊 x f ∈ hPolySpin 𝔊 x.1 x.2.1 x.2.2 := by
  simp only [hComp, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply]
  exact Submodule.coe_mem _

theorem hComp_of_mem {x y : ℤ × ℤ × ℤ} {f : HPoly A n} (hf : f ∈ hPolySpin 𝔊 x.1 x.2.1 x.2.2) :
    hComp 𝔊 y f = if y = x then f else 0 := by
  split_ifs with h
  · subst h
    simp only [hComp, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      ← DirectSum.apply_eq_component, (isInternal_hPolySpin 𝔊).ofBijective_coeLinearMap_of_mem hf,
      Submodule.subtype_apply]
  · simp only [hComp, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      ← DirectSum.apply_eq_component,
      (isInternal_hPolySpin 𝔊).ofBijective_coeLinearMap_of_mem_ne (Ne.symm h) hf, map_zero]

/-- **An operator shifting the pieces shifts the components**: if `T` maps `P_x` into `P_{e x}`,
the `e x`-component of `T f` is `T` of the `x`-component of `f`. -/
theorem hComp_map (e : ℤ × ℤ × ℤ ≃ ℤ × ℤ × ℤ) (T : HPoly A n →ₗ[ℂ] HPoly A n)
    (hT : ∀ x, ∀ f ∈ hPolySpin 𝔊 x.1 x.2.1 x.2.2,
      T f ∈ hPolySpin 𝔊 (e x).1 (e x).2.1 (e x).2.2) (x : ℤ × ℤ × ℤ) (f : HPoly A n) :
    hComp 𝔊 (e x) (T f) = T (hComp 𝔊 x f) := by
  have hf : f ∈ ⨆ x : ℤ × ℤ × ℤ, hPolySpin 𝔊 x.1 x.2.1 x.2.2 := by
    rw [iSup_hPolySpin]; trivial
  induction hf using Submodule.iSup_induction' with
  | mem y g hg =>
    rw [hComp_of_mem 𝔊 (hT y g hg), hComp_of_mem 𝔊 hg]
    simp only [e.apply_eq_iff_eq]
    split_ifs <;> simp
  | zero => simp
  | add g g' _ _ h h' => rw [map_add, map_add, h, h', map_add, map_add]

/-- **A sum of pieces is the sum of its components**. -/
theorem eq_sum_hComp {k : ℤ} {s t : Finset ℤ} {f : HPoly A n}
    (hf : f ∈ ⨆ a ∈ s, ⨆ v ∈ t, hPolySpin 𝔊 a (k - a) v) :
    f = ∑ a ∈ s, ∑ v ∈ t, hComp 𝔊 (a, k - a, v) f := by
  classical
  let K : Submodule ℂ (HPoly A n) := LinearMap.ker
    (LinearMap.id - ∑ a ∈ s, ∑ v ∈ t, hComp 𝔊 (a, k - a, v))
  suffices f ∈ K by
    simpa [K, LinearMap.mem_ker, sub_eq_zero, LinearMap.sum_apply] using this
  refine (iSup₂_le fun a ha => iSup₂_le fun v hv => ?_ : _ ≤ K) hf
  intro g hg
  simp only [K, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply,
    hComp_of_mem 𝔊 (x := (a, k - a, v)) hg, Prod.mk.injEq]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single v]
  · simp
  · intro v' _ hv'; simp [hv']
  · intro h; exact absurd hv h
  · intro a' _ ha'; simp [ha']
  · intro h; exact absurd ha h

/-! ## Components and the Hermitean operators -/

section Comp

variable {f : HPoly A n}

private theorem hComp_hDirac {x y : ℤ × ℤ × ℤ} (h : y = x + (-1, 0, -1)) (f : HPoly A n) :
    hComp 𝔊 y ((hPolyDW 𝔊).hDirac f) = (hPolyDW 𝔊).hDirac (hComp 𝔊 x f) := by
  subst h
  exact hComp_map 𝔊 (Equiv.addRight (-1, 0, -1)) _ (fun x g hg => by
    simpa [sub_eq_add_neg] using hDirac_mem_hPolySpin 𝔊 hg) x f

private theorem hComp_hDiracDagger {x y : ℤ × ℤ × ℤ} (h : y = x + (0, -1, 1)) (f : HPoly A n) :
    hComp 𝔊 y ((hPolyDW 𝔊).hDiracDagger f) = (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 x f) := by
  subst h
  exact hComp_map 𝔊 (Equiv.addRight (0, -1, 1)) _ (fun x g hg => by
    simpa [sub_eq_add_neg] using hDiracDagger_mem_hPolySpin 𝔊 hg) x f

private theorem hComp_eq_zero {x : ℤ × ℤ × ℤ} (h : x.1 < 0 ∨ x.2.1 < 0 ∨ x.2.2 < 0 ∨ (n : ℤ) < x.2.2)
    (f : HPoly A n) : hComp 𝔊 x f = 0 := by
  have := hComp_mem 𝔊 x f
  rwa [hPolySpin_eq_bot 𝔊 h, Submodule.mem_bot] at this

/-- The components of an element of a sum of sub-pieces lie in the sub-pieces. -/
private theorem hComp_mem_of_mem_iSup {U : ℤ × ℤ × ℤ → Submodule ℂ (HPoly A n)}
    (hU : ∀ x, U x ≤ hPolySpin 𝔊 x.1 x.2.1 x.2.2) {f : HPoly A n} (hf : f ∈ ⨆ x, U x)
    (y : ℤ × ℤ × ℤ) : hComp 𝔊 y f ∈ U y := by
  induction hf using Submodule.iSup_induction' with
  | mem x g hg =>
    rw [hComp_of_mem 𝔊 (hU x hg)]
    split_ifs with h
    · exact h ▸ hg
    · exact zero_mem _
  | zero => simp
  | add g g' _ _ h h' => rw [map_add]; exact add_mem h h'

end Comp

/-! ## §6: the spherical monogenics -/

variable (A n) in
/-- **`P_k`**: the polynomials of degree `k`, `⨁_{a+b=k} P_{a,b}`. -/
def hPolyDeg (k : ℤ) : Submodule ℂ (HPoly A n) := ⨆ a ∈ Finset.Icc 0 k, hPolyHom A n a (k - a)

/-- **`M_k`**: the monogenic polynomials of degree `k`, `∂ M = 0`. -/
def hMonDeg (k : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolyDeg A n k ⊓ LinearMap.ker (hPolyDW 𝔊).dirac

/-- **`HM_k`**: the `h`-monogenic polynomials of degree `k`, `∂_z Q = 0 = ∂_z† Q`. -/
def hHMonDeg (k : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolyDeg A n k ⊓ LinearMap.ker (hPolyDW 𝔊).hDirac ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger

theorem hDirac_hDirac_apply (f : HPoly A n) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDirac f) = 0 := by
  rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hDirac_mul_hDirac, LinearMap.zero_apply]

theorem hDiracDagger_hDiracDagger_apply (f : HPoly A n) :
    (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDiracDagger f) = 0 := by
  rw [← mul_apply_eq_comp, (hPolyDW 𝔊).hDiracDagger_mul_hDiracDagger, LinearMap.zero_apply]

private theorem dirac_eq_zero_iff_hDirac_eq {f : HPoly A n} :
    (hPolyDW 𝔊).dirac f = 0 ↔ (hPolyDW 𝔊).hDirac f = (hPolyDW 𝔊).hDiracDagger f := by
  rw [DiracWeylSystem.dirac_eq, LinearMap.smul_apply, smul_eq_zero, or_iff_right two_ne_zero,
    LinearMap.sub_apply, sub_eq_zero, eq_comm]

private theorem mem_hMonDeg {k : ℤ} {f : HPoly A n} :
    f ∈ hMonDeg 𝔊 k ↔ f ∈ hPolyDeg A n k ∧ (hPolyDW 𝔊).hDirac f = (hPolyDW 𝔊).hDiracDagger f := by
  rw [hMonDeg, Submodule.mem_inf, LinearMap.mem_ker, dirac_eq_zero_iff_hDirac_eq]

private theorem mem_hHMonDeg {k : ℤ} {f : HPoly A n} :
    f ∈ hHMonDeg 𝔊 k ↔ f ∈ hPolyDeg A n k ∧ (hPolyDW 𝔊).hDirac f = 0 ∧
      (hPolyDW 𝔊).hDiracDagger f = 0 := by
  simp only [hHMonDeg, Submodule.mem_inf, LinearMap.mem_ker, and_assoc]

private theorem hPolyHom_le_hPolyDeg {a k : ℤ} (ha : 0 ≤ a) (hak : a ≤ k) :
    hPolyHom A n a (k - a) ≤ hPolyDeg A n k :=
  le_iSup₂_of_le a (Finset.mem_Icc.2 ⟨ha, hak⟩) le_rfl

private theorem hPolyDeg_eq_iSup (k : ℤ) :
    hPolyDeg A n k = ⨆ a ∈ Finset.Icc 0 k, ⨆ v ∈ Finset.Icc 0 (n : ℤ), hPolySpin 𝔊 a (k - a) v :=
  le_antisymm (iSup₂_mono fun a _ => hPolyHom_le_iSup_hPolySpin 𝔊 a (k - a))
    (iSup₂_mono fun _ _ => iSup₂_le fun _ _ => inf_le_left)

theorem eq_sum_hComp_of_mem {k : ℤ} {f : HPoly A n} (hf : f ∈ hPolyDeg A n k) :
    f = ∑ a ∈ Finset.Icc 0 k, ∑ v ∈ Finset.Icc 0 (n : ℤ), hComp 𝔊 (a, k - a, v) f :=
  eq_sum_hComp 𝔊 ((hPolyDeg_eq_iSup 𝔊 k) ▸ hf)

private theorem hDirac_mem_hPolyDeg {k : ℤ} {f : HPoly A n} (hf : f ∈ hPolyDeg A n k) :
    (hPolyDW 𝔊).hDirac f ∈ hPolyDeg A n (k - 1) := by
  refine (iSup₂_le fun a hak => ?_ : hPolyDeg A n k ≤ (hPolyDeg A n (k - 1)).comap _) hf
  intro g hg
  have h := hDirac_mem_hPolyHom 𝔊 hg
  rcases lt_or_ge (a - 1) 0 with ha | ha
  · rw [hPolyHom_eq_bot_of_neg_left ha, Submodule.mem_bot] at h
    rw [Submodule.mem_comap, h]; exact zero_mem _
  · have hk : k - a = k - 1 - (a - 1) := by ring
    rw [hk] at h
    exact hPolyHom_le_hPolyDeg ha (by have := (Finset.mem_Icc.1 hak).2; omega) h

/-- **[BDS10, Lemma 1]**: on a polynomial of bidegree `(a, b)` monogenicity is `h`-monogenicity. -/
theorem dirac_eq_zero_iff {a b : ℤ} {f : HPoly A n} (hf : f ∈ hPolyHom A n a b) :
    (hPolyDW 𝔊).dirac f = 0 ↔ (hPolyDW 𝔊).hDirac f = 0 ∧ (hPolyDW 𝔊).hDiracDagger f = 0 := by
  rw [dirac_eq_zero_iff_hDirac_eq]
  constructor
  · intro h
    have h1 := hDirac_mem_hPolyHom 𝔊 hf
    have h2 := hDiracDagger_mem_hPolyHom 𝔊 hf
    rw [h] at h1
    have h0 := Submodule.disjoint_def.1 (disjoint_hPolyHom (A := A) (n := n) (k := a) (l := b - 1)
      (k' := a - 1) (l' := b) (by simp)) _ h2 h1
    exact ⟨h.trans h0, h0⟩
  · rintro ⟨h1, h2⟩; rw [h1, h2]

theorem iSupIndep_hMonSpin : iSupIndep fun x : ℤ × ℤ × ℤ => hMonSpin 𝔊 x.1 x.2.1 x.2.2 :=
  (iSupIndep_hPolySpin 𝔊).mono fun _ => hMonSpin_le 𝔊 _ _ _

private theorem hDirac_hComp_eq_zero {f : HPoly A n} (h : (hPolyDW 𝔊).hDirac f = 0)
    (x : ℤ × ℤ × ℤ) : (hPolyDW 𝔊).hDirac (hComp 𝔊 x f) = 0 := by
  rw [← hComp_hDirac 𝔊 (x := x) rfl, h, map_zero]

private theorem hDiracDagger_hComp_eq_zero {f : HPoly A n} (h : (hPolyDW 𝔊).hDiracDagger f = 0)
    (x : ℤ × ℤ × ℤ) : (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 x f) = 0 := by
  rw [← hComp_hDiracDagger 𝔊 (x := x) rfl, h, map_zero]

theorem hHMonDeg_eq_inf_ker_hDirac (k : ℤ) :
    hHMonDeg 𝔊 k = hMonDeg 𝔊 k ⊓ LinearMap.ker (hPolyDW 𝔊).hDirac := by
  refine Submodule.ext fun f => ?_
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_hHMonDeg, mem_hMonDeg]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1.trans h2.symm⟩, h1⟩
  · rintro ⟨⟨h0, h12⟩, h1⟩; exact ⟨h0, h1, h12.symm.trans h1⟩

theorem hHMonDeg_eq_inf_ker_hDiracDagger (k : ℤ) :
    hHMonDeg 𝔊 k = hMonDeg 𝔊 k ⊓ LinearMap.ker (hPolyDW 𝔊).hDiracDagger := by
  refine Submodule.ext fun f => ?_
  rw [Submodule.mem_inf, LinearMap.mem_ker, mem_hHMonDeg, mem_hMonDeg]
  constructor
  · rintro ⟨h0, h1, h2⟩; exact ⟨⟨h0, h1.trans h2.symm⟩, h2⟩
  · rintro ⟨⟨h0, h12⟩, h2⟩; exact ⟨h0, h12.trans h2, h2⟩

private theorem hMonSpin_le_iSup {k a v : ℤ} (ha : a ∈ Finset.Icc 0 k) (hv : v ∈ Finset.Icc 0 (n : ℤ)) :
    hMonSpin 𝔊 a (k - a) v ≤
      ⨆ a ∈ Finset.Icc 0 k, ⨆ v ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) v :=
  le_iSup₂_of_le a ha (le_iSup₂_of_le (f := fun v _ => hMonSpin 𝔊 a (k - a) v) v hv le_rfl)

/-- **[BDS10, Proposition 1]**: `HM_k = ⨁_{a ≤ k} ⨁_{v ≤ n} M^{(v)}_{a,k−a}`. -/
theorem hHMonDeg_eq_iSup (k : ℤ) :
    hHMonDeg 𝔊 k = ⨆ a ∈ Finset.Icc 0 k, ⨆ v ∈ Finset.Icc 0 (n : ℤ), hMonSpin 𝔊 a (k - a) v := by
  refine le_antisymm (fun f hf => ?_) (iSup₂_le fun a ha => iSup₂_le fun v _ g hg => ?_)
  · obtain ⟨h0, h1, h2⟩ := (mem_hHMonDeg 𝔊).1 hf
    rw [eq_sum_hComp_of_mem 𝔊 h0]
    exact Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun v hv =>
      hMonSpin_le_iSup 𝔊 ha hv ((mem_hMonSpin 𝔊).2 ⟨hComp_mem 𝔊 (a, k - a, v) f,
        hDirac_hComp_eq_zero 𝔊 h1 _, hDiracDagger_hComp_eq_zero 𝔊 h2 _⟩)
  · obtain ⟨⟨h0, -⟩, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hg
    obtain ⟨ha0, hak⟩ := Finset.mem_Icc.1 ha
    exact (mem_hHMonDeg 𝔊).2 ⟨hPolyHom_le_hPolyDeg ha0 hak h0, h1, h2⟩

theorem hHMonDeg_le_hMonDeg (k : ℤ) : hHMonDeg 𝔊 k ≤ hMonDeg 𝔊 k :=
  (hHMonDeg_eq_inf_ker_hDirac 𝔊 k).le.trans inf_le_left

/-- **[BDS10, Remark 1]**: the components `P^{(v)}_{a,k−a}` of a spherical monogenic are in
`Ker ∂_z ∂_z†` and in `Ker ∂_z† ∂_z`. -/
theorem hComp_hDirac_hDiracDagger {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k)
    (x : ℤ × ℤ × ℤ) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hDiracDagger (hComp 𝔊 x f)) = 0 ∧
      (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac (hComp 𝔊 x f)) = 0 := by
  have h := ((mem_hMonDeg 𝔊).1 hf).2
  constructor
  · rw [← hComp_hDiracDagger 𝔊 rfl, ← hComp_hDirac 𝔊 rfl, ← h, hDirac_hDirac_apply, map_zero]
  · rw [← hComp_hDirac 𝔊 rfl, ← hComp_hDiracDagger 𝔊 rfl, h, hDiracDagger_hDiracDagger_apply,
      map_zero]

/-- **The identity behind [BDS10, Lemma 2]**: for `M ∈ M_k` with components `P^{(v)}_{a,b}`,
`∂_z P^{(v+1)}_{a+1,k−a−1} = ∂_z† P^{(v−1)}_{a,k−a}`, an element of `M^{(v)}_{a,k−a−1}`. -/
theorem hDirac_hComp_eq {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k) (a v : ℤ) :
    (hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, v + 1) f) =
        (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v - 1) f) ∧
      (hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, v + 1) f) ∈ hMonSpin 𝔊 a (k - a - 1) v := by
  have h := ((mem_hMonDeg 𝔊).1 hf).2
  have e : (hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, v + 1) f) =
      (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v - 1) f) := by
    rw [← hComp_hDirac 𝔊 (y := (a, k - a - 1, v)) (by ext <;> simp),
      ← hComp_hDiracDagger 𝔊 (y := (a, k - a - 1, v)) (by ext <;> simp; ring), h]
  refine ⟨e, (mem_hMonSpin 𝔊).2 ⟨?_, ?_, ?_⟩⟩
  · have := hDirac_mem_hPolySpin 𝔊 (hComp_mem 𝔊 (a + 1, k - a - 1, v + 1) f)
    simpa using this
  · exact hDirac_hDirac_apply 𝔊 _
  · rw [e]; exact hDiracDagger_hDiracDagger_apply 𝔊 _

/-! ## Lemmas 2–3, Proposition 2 and Theorem 1 -/

private theorem mem_biSup_biSup {U : ℤ → ℤ → Submodule ℂ (HPoly A n)} {s t : Finset ℤ} {a v : ℤ}
    (ha : a ∈ s) (hv : v ∈ t) {g : HPoly A n} (hg : g ∈ U a v) :
    g ∈ ⨆ a ∈ s, ⨆ v ∈ t, U a v :=
  (le_iSup₂_of_le a ha (le_iSup₂_of_le (f := fun v _ => U a v) v hv le_rfl) : U a v ≤ _) hg

/-- **[BDS10, Lemma 2]**, the first two identities: `∂_z P^{(1)}_{a+1,k−a−1} = 0`. -/
theorem hDirac_hComp_one {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k) (a : ℤ) :
    (hPolyDW 𝔊).hDirac (hComp 𝔊 (a + 1, k - a - 1, 1) f) = 0 := by
  have h := (hDirac_hComp_eq 𝔊 hf a 0).1
  simp only [zero_add, zero_sub] at h
  rw [h, hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inl (by norm_num)))) f, map_zero]

/-- **[BDS10, Lemma 2]**: `∂_z† P^{(n−1)}_{a,k−a} = 0`. -/
theorem hDiracDagger_hComp_sub_one {k : ℤ} {f : HPoly A n} (hf : f ∈ hMonDeg 𝔊 k) (a : ℤ) :
    (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, n - 1) f) = 0 := by
  rw [← (hDirac_hComp_eq 𝔊 hf a n).1,
    hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inr (by simp)))) f, map_zero]

/-- **[BDS10, Lemma 2]**: `Im ∂̃_z ⊂ ⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1} M^{(v)}_{a,k−a−1}`. -/
theorem map_hDirac_hMonDeg_le (k : ℤ) :
    (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDirac ≤
      ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1), hMonSpin 𝔊 a (k - a - 1) v := by
  rintro _ ⟨f, hf, rfl⟩
  rw [eq_sum_hComp_of_mem 𝔊 (hDirac_mem_hPolyDeg 𝔊 ((mem_hMonDeg 𝔊).1 hf).1)]
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun v hv => ?_
  rw [hComp_hDirac 𝔊 (x := (a + 1, k - a - 1, v + 1)) (by ext <;> simp; ring) f]
  obtain ⟨he, hm⟩ := hDirac_hComp_eq 𝔊 hf a v
  obtain ⟨hv0, hvn⟩ := Finset.mem_Icc.1 hv
  rcases eq_or_lt_of_le hv0 with rfl | hv0
  · rw [he, hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inl (by norm_num)))) f, map_zero]
    exact zero_mem _
  rcases eq_or_lt_of_le hvn with rfl | hvn
  · rw [hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inr (by simp)))) f, map_zero]
    exact zero_mem _
  exact mem_biSup_biSup ha (Finset.mem_Icc.2 ⟨by omega, by omega⟩) hm

/-- **[BDS10, Lemma 3]**, the anticommutators: for `φ` `h`-monogenic of bidegree `(a, b)` and
spinor degree `v` (`β φ = (n − v) φ`), `∂_z(zφ) = (a + n − v)φ`, `∂_z(z†φ) = 0`, `∂_z†(zφ) = 0`,
`∂_z†(z†φ) = (b + v)φ`. -/
theorem hDirac_hz_of_hMon {a b : ℤ} {v : ℂ} {φ : HPoly A n} (hφ : φ ∈ hMonPoly 𝔊 a b)
    (hv : (hPolyDW 𝔊).spinEuler φ = ((n : ℂ) - v) • φ) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz φ) = ((a : ℂ) + n - v) • φ ∧
      (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hzDagger φ) = 0 ∧
      (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hz φ) = 0 ∧
      (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger φ) = ((b : ℂ) + v) • φ := by
  set S := hPolyDW 𝔊
  obtain ⟨⟨hh, h1⟩, h2⟩ := hφ
  have h1' : S.hDirac φ = 0 := h1
  have h2' : S.hDiracDagger φ = 0 := h2
  have ha : S.hEuler φ = (a : ℂ) • φ := hEuler_hPolyDW_of_mem 𝔊 hh
  have hb : S.hEulerDagger φ = (b : ℂ) • φ := hEulerDagger_hPolyDW_of_mem 𝔊 hh
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [S.hDirac_hz_apply, h1', map_zero, hv, ha]; module
  · rw [S.hDirac_hzDagger_apply, h1', map_zero, neg_zero]
  · rw [S.hDiracDagger_hz_apply, h2', map_zero, neg_zero]
  · rw [S.hDiracDagger_hzDagger_apply, h2', map_zero, hv, hb]; module

/-- **`ψ = (z/(a + n − v) + z†/(k − a − 1 + v))`** of [BDS10, Lemma 3]. -/
def hPsi (k a v : ℤ) : Module.End ℂ (HPoly A n) :=
  ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hz + ((k : ℂ) - a - 1 + v)⁻¹ • (hPolyDW 𝔊).hzDagger

/-- **[BDS10, Lemma 3]**: for `φ ∈ M^{(v)}_{a,k−a−1}` and nonzero denominators,
`ψ = (z/(a + n − v) + z†/(k − a − 1 + v)) φ ∈ M_k` and `∂_z ψ = ∂_z† ψ = φ`. -/
theorem hPsi_spec {k a v : ℤ} {φ : HPoly A n} (hφ : φ ∈ hMonSpin 𝔊 a (k - a - 1) v)
    (h₁ : (a : ℂ) + n - v ≠ 0) (h₂ : (k : ℂ) - a - 1 + v ≠ 0) :
    hPsi 𝔊 k a v φ ∈ hMonDeg 𝔊 k ∧ (hPolyDW 𝔊).hDirac (hPsi 𝔊 k a v φ) = φ ∧
      (hPolyDW 𝔊).hDiracDagger (hPsi 𝔊 k a v φ) = φ := by
  obtain ⟨hp, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hφ
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hp
  obtain ⟨e1, e2, e3, e4⟩ := hDirac_hz_of_hMon 𝔊 (v := v) ⟨⟨hh, h1⟩, h2⟩ he
  have d1 : (hPolyDW 𝔊).hDirac (hPsi 𝔊 k a v φ) = φ := by
    simp only [hPsi, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, e1, e2,
      smul_zero, add_zero, smul_smul, inv_mul_cancel₀ h₁, one_smul]
  have d2 : (hPolyDW 𝔊).hDiracDagger (hPsi 𝔊 k a v φ) = φ := by
    simp only [hPsi, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, e3, e4,
      smul_zero, zero_add, smul_smul]
    rw [show ((((k - a - 1 : ℤ) : ℂ) + v)) = (k : ℂ) - a - 1 + v by push_cast; ring,
      inv_mul_cancel₀ h₂, one_smul]
  refine ⟨(mem_hMonDeg 𝔊).2 ⟨?_, d1.trans d2.symm⟩, d1, d2⟩
  rcases lt_or_ge a 0 with ha | ha
  · rw [hMonSpin_eq_bot 𝔊 (Or.inl ha), Submodule.mem_bot] at hφ
    rw [hφ, map_zero]; exact zero_mem _
  rcases lt_or_ge (k - a - 1) 0 with hb | hb
  · rw [hMonSpin_eq_bot 𝔊 (Or.inr (Or.inl hb)), Submodule.mem_bot] at hφ
    rw [hφ, map_zero]; exact zero_mem _
  refine add_mem (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ ?_)
  · have := hz_mem_hPolyHom 𝔊 hh
    rw [show k - a - 1 = k - (a + 1) by ring] at this
    exact hPolyHom_le_hPolyDeg (by omega) (by omega) this
  · have := hzDagger_mem_hPolyHom 𝔊 hh
    rw [show k - a - 1 + 1 = k - a by ring] at this
    exact hPolyHom_le_hPolyDeg ha (by omega) this

private theorem hPsi_spec_of_mem {k a v : ℤ} (ha : a ∈ Finset.Icc 0 (k - 1))
    (hv : v ∈ Finset.Icc 1 ((n : ℤ) - 1)) {φ : HPoly A n} (hφ : φ ∈ hMonSpin 𝔊 a (k - a - 1) v) :
    hPsi 𝔊 k a v φ ∈ hMonDeg 𝔊 k ∧ (hPolyDW 𝔊).hDirac (hPsi 𝔊 k a v φ) = φ ∧
      (hPolyDW 𝔊).hDiracDagger (hPsi 𝔊 k a v φ) = φ := by
  obtain ⟨ha0, hak⟩ := Finset.mem_Icc.1 ha
  obtain ⟨hv1, hvn⟩ := Finset.mem_Icc.1 hv
  refine hPsi_spec 𝔊 hφ ?_ ?_
  · have : (a + n - v : ℤ) ≠ 0 := by omega
    exact_mod_cast this
  · have : (k - a - 1 + v : ℤ) ≠ 0 := by omega
    exact_mod_cast this

/-- **[BDS10, Proposition 2]**: `Im ∂̃_z = Im ∂̃_z† = ⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1} M^{(v)}_{a,k−a−1}`. -/
theorem map_hDirac_hMonDeg_eq (k : ℤ) :
    (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDirac = (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDiracDagger ∧
    (hMonDeg 𝔊 k).map (hPolyDW 𝔊).hDirac =
      ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1), hMonSpin 𝔊 a (k - a - 1) v := by
  refine ⟨Submodule.ext fun g => ⟨?_, ?_⟩, le_antisymm (map_hDirac_hMonDeg_le 𝔊 k)
    (iSup₂_le fun a ha => iSup₂_le fun v hv φ hφ => ?_)⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, ((mem_hMonDeg 𝔊).1 hf).2.symm⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨f, hf, ((mem_hMonDeg 𝔊).1 hf).2⟩
  · obtain ⟨h0, h1, -⟩ := hPsi_spec_of_mem 𝔊 ha hv hφ
    exact ⟨_, h0, h1⟩

/-- **`⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1} (z/(a + n − v) + z†/(k − a − 1 + v)) M^{(v)}_{a,k−a−1}`**, the
second summand of (12). -/
def hPsiSum (k : ℤ) : Submodule ℂ (HPoly A n) :=
  ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1),
    (hMonSpin 𝔊 a (k - a - 1) v).map (hPsi 𝔊 k a v)

/-- `φ ↦ ∑_{a,v} ψ_{a,v}(φ_{a,v})`, the inverse of `∂_z` on the second summand of (12). -/
def hPsiLift (k : ℤ) : HPoly A n →ₗ[ℂ] HPoly A n :=
  ∑ a ∈ Finset.Icc 0 (k - 1), ∑ v ∈ Finset.Icc 1 ((n : ℤ) - 1),
    hPsi 𝔊 k a v ∘ₗ hComp 𝔊 (a, k - a - 1, v)

private theorem hPsiLift_of_mem {k a v : ℤ} (ha : a ∈ Finset.Icc 0 (k - 1))
    (hv : v ∈ Finset.Icc 1 ((n : ℤ) - 1)) {φ : HPoly A n} (hφ : φ ∈ hPolySpin 𝔊 a (k - a - 1) v) :
    hPsiLift 𝔊 k φ = hPsi 𝔊 k a v φ := by
  classical
  simp only [hPsiLift, LinearMap.sum_apply, LinearMap.comp_apply,
    hComp_of_mem 𝔊 (x := (a, k - a - 1, v)) hφ, Prod.mk.injEq]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single v]
  · simp
  · intro v' _ hv'; simp [hv']
  · intro h; exact absurd hv h
  · intro a' _ ha'; simp [ha']
  · intro h; exact absurd ha h

/-- On the second summand of (12): `Ψ ∈ M_k`, `∂_z Ψ ∈ ⨁ M^{(v)}_{a,k−a−1}` and
`Ψ = ∑ ψ_{a,v}((∂_z Ψ)_{a,v})`. -/
private theorem hPsiSum_le (k : ℤ) :
    hPsiSum 𝔊 k ≤ hMonDeg 𝔊 k ⊓ LinearMap.ker (LinearMap.id - hPsiLift 𝔊 k ∘ₗ (hPolyDW 𝔊).hDirac) := by
  refine iSup₂_le fun a ha => iSup₂_le fun v hv => ?_
  rintro _ ⟨φ, hφ, rfl⟩
  obtain ⟨h0, h1, -⟩ := hPsi_spec_of_mem 𝔊 ha hv hφ
  refine ⟨h0, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, h1,
    hPsiLift_of_mem 𝔊 ha hv (hMonSpin_le 𝔊 _ _ _ hφ), sub_self]

private theorem hPsiSum_eq {k : ℤ} {g : HPoly A n} (hg : g ∈ hPsiSum 𝔊 k) :
    g = hPsiLift 𝔊 k ((hPolyDW 𝔊).hDirac g) := by
  have : g ∈ LinearMap.ker (LinearMap.id - hPsiLift 𝔊 k ∘ₗ (hPolyDW 𝔊).hDirac) :=
    (hPsiSum_le 𝔊 k hg).2
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at this

private theorem iSup_hMonSpin_le_iSup (k : ℤ) :
    (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1), hMonSpin 𝔊 a (k - a - 1) v) ≤
      ⨆ x : ℤ × ℤ × ℤ, hMonSpin 𝔊 x.1 x.2.1 x.2.2 :=
  iSup₂_le fun a _ => iSup₂_le fun v _ => le_iSup_of_le (a, k - a - 1, v) le_rfl

/-- **[BDS10, Theorem 1], (12)**: `M_k = (⨁_{a ≤ k} ⨁_{v ≤ n} M^{(v)}_{a,k−a}) ⊕
⨁_{a=0}^{k−1} ⨁_{v=1}^{n−1} (z/(a + n − v) + z†/(k − a − 1 + v)) M^{(v)}_{a,k−a−1}`. -/
theorem hMonDeg_eq_sup (k : ℤ) :
    hMonDeg 𝔊 k = hHMonDeg 𝔊 k ⊔ hPsiSum 𝔊 k ∧ Disjoint (hHMonDeg 𝔊 k) (hPsiSum 𝔊 k) := by
  refine ⟨le_antisymm (fun f hf => ?_) (sup_le (hHMonDeg_le_hMonDeg 𝔊 k)
    ((hPsiSum_le 𝔊 k).trans inf_le_left)), Submodule.disjoint_def.2 fun g hg hg' => ?_⟩
  · set φ := (hPolyDW 𝔊).hDirac f
    have hφ : φ ∈ ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1),
        hMonSpin 𝔊 a (k - a - 1) v := map_hDirac_hMonDeg_le 𝔊 k ⟨f, hf, rfl⟩
    have hφ' : φ ∈ ⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1),
        hPolySpin 𝔊 a (k - 1 - a) v := by
      have hle : (⨆ a ∈ Finset.Icc 0 (k - 1), ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1),
          hMonSpin 𝔊 a (k - a - 1) v) ≤ ⨆ a ∈ Finset.Icc 0 (k - 1),
            ⨆ v ∈ Finset.Icc 1 ((n : ℤ) - 1), hPolySpin 𝔊 a (k - 1 - a) v :=
        iSup₂_mono fun a _ => iSup₂_mono fun v _ => by
          rw [show k - 1 - a = k - a - 1 by ring]; exact hMonSpin_le 𝔊 _ _ _
      exact hle hφ
    have hsum := eq_sum_hComp 𝔊 hφ'
    have hcomp : ∀ a v, hComp 𝔊 (a, k - a - 1, v) φ ∈ hMonSpin 𝔊 a (k - a - 1) v := fun a v =>
      hComp_mem_of_mem_iSup 𝔊 (U := fun x => hMonSpin 𝔊 x.1 x.2.1 x.2.2)
        (fun x => hMonSpin_le 𝔊 _ _ _) (iSup_hMonSpin_le_iSup 𝔊 k hφ) (a, k - a - 1, v)
    set Ψ := hPsiLift 𝔊 k φ
    have hΨ : Ψ ∈ hPsiSum 𝔊 k := by
      simp only [Ψ, hPsiLift, LinearMap.sum_apply, LinearMap.comp_apply]
      exact Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun v hv =>
        mem_biSup_biSup ha hv ⟨_, hcomp a v, rfl⟩
    have hdΨ : (hPolyDW 𝔊).hDirac Ψ = φ := by
      simp only [Ψ, hPsiLift, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
      conv_rhs => rw [hsum]
      refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun v hv => ?_
      rw [(hPsi_spec_of_mem 𝔊 ha hv (hcomp a v)).2.1, show k - 1 - a = k - a - 1 by ring]
    have hf' : f - Ψ ∈ hHMonDeg 𝔊 k := by
      rw [hHMonDeg_eq_inf_ker_hDirac]
      exact ⟨sub_mem hf ((hPsiSum_le 𝔊 k hΨ).1), by
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hdΨ, sub_self]⟩
    rw [← sub_add_cancel f Ψ]
    exact Submodule.add_mem_sup hf' hΨ
  · rw [hPsiSum_eq 𝔊 hg', ((mem_hHMonDeg 𝔊).1 hg).2.1, map_zero]

/-- **[BDS10, (12)] is direct in its second summand**: the pieces
`(z/(a + n − v) + z†/(k − a − 1 + v)) M^{(v)}_{a,k−a−1}` are independent. -/
theorem iSupIndep_hPsi (k : ℤ) :
    iSupIndep fun x : {x : ℤ × ℤ // x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)} =>
      (hMonSpin 𝔊 x.1.1 (k - x.1.1 - 1) x.1.2).map (hPsi 𝔊 k x.1.1 x.1.2) := by
  have hind := (iSupIndep_hMonSpin 𝔊).comp (f := fun x : {x : ℤ × ℤ //
    x.1 ∈ Finset.Icc 0 (k - 1) ∧ x.2 ∈ Finset.Icc 1 ((n : ℤ) - 1)} => (x.1.1, k - x.1.1 - 1, x.1.2))
    (fun x y h => by
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2.2))
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero] at hind ⊢
  intro s w hw h0 x hx
  have hmem : ∀ y ∈ s, w y ∈ hPsiSum 𝔊 k := fun y hy => by
    obtain ⟨φ, hφ, e⟩ := hw y hy
    rw [← e]
    exact mem_biSup_biSup y.2.1 y.2.2 ⟨φ, hφ, rfl⟩
  have hd := hind s (fun y => (hPolyDW 𝔊).hDirac (w y)) (fun y hy => by
    obtain ⟨φ, hφ, e⟩ := hw y hy
    simp only [Function.comp_apply, ← e, (hPsi_spec_of_mem 𝔊 y.2.1 y.2.2 hφ).2.1]
    exact hφ) (by rw [← map_sum, h0, map_zero]) x hx
  rw [hPsiSum_eq 𝔊 (hmem x hx), hd, map_zero]

/-! ## The projections of Theorem 1 -/

section Projection

variable {k : ℤ} {f : HPoly A n}

private theorem hDirac_hComp_eq_zero_of (hf : f ∈ hMonDeg 𝔊 k) {a v : ℤ} (h : a ≤ 0 ∨ v ≤ 1) :
    (hPolyDW 𝔊).hDirac (hComp 𝔊 (a, k - a, v) f) = 0 := by
  rcases le_or_gt v 0 with hv | hv
  · rw [← hComp_hDirac 𝔊 (x := (a, k - a, v)) rfl,
      hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inl (by simp; omega))))]
  rcases h with ha | hv1
  · rw [← hComp_hDirac 𝔊 (x := (a, k - a, v)) rfl, hComp_eq_zero 𝔊 (Or.inl (by simp; omega))]
  · have := hDirac_hComp_one 𝔊 hf (a - 1)
    rwa [sub_add_cancel, show k - (a - 1) - 1 = k - a by ring, show (1 : ℤ) = v by omega] at this

private theorem hDiracDagger_hComp_eq_zero_of (hf : f ∈ hMonDeg 𝔊 k) {a v : ℤ}
    (h : k - a ≤ 0 ∨ (n : ℤ) - 1 ≤ v) :
    (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v) f) = 0 := by
  rcases le_or_gt (n : ℤ) v with hv | hv
  · rw [← hComp_hDiracDagger 𝔊 (x := (a, k - a, v)) rfl,
      hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inr (by simp; omega))))]
  rcases h with ha | hv1
  · rw [← hComp_hDiracDagger 𝔊 (x := (a, k - a, v)) rfl,
      hComp_eq_zero 𝔊 (Or.inr (Or.inl (by simp; omega)))]
  · have := hDiracDagger_hComp_sub_one 𝔊 hf a
    rwa [show (n : ℤ) - 1 = v by omega] at this

/-- **The projections of [BDS10, Theorem 1]**: for `M_k ∈ M_k` with components
`P^{(v)}_{a,k−a}`, `g^{(v−1)}_{a−1,k−a} = ∂_z P^{(v)}_{a,k−a}` and
`g^{(v+1)}_{a,k−a−1} = ∂_z† P^{(v)}_{a,k−a}` are `h`-monogenic, and so is
`f^{(v)}_{a,k−a} = (1 − z∂_z/(a + n − v) − z†∂_z†/(k − a + v)) P^{(v)}_{a,k−a}`. -/
theorem hComp_projection (hf : f ∈ hMonDeg 𝔊 k) (a v : ℤ) :
    (hPolyDW 𝔊).hDirac (hComp 𝔊 (a, k - a, v) f) ∈ hMonSpin 𝔊 (a - 1) (k - a) (v - 1) ∧
    (hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v) f) ∈ hMonSpin 𝔊 a (k - a - 1) (v + 1) ∧
    hComp 𝔊 (a, k - a, v) f -
        ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDirac (hComp 𝔊 (a, k - a, v) f)) -
        ((k : ℂ) - a + v)⁻¹ •
          (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger (hComp 𝔊 (a, k - a, v) f)) ∈
      hMonSpin 𝔊 a (k - a) v := by
  set S := hPolyDW 𝔊
  set P := hComp 𝔊 (a, k - a, v) f
  have hP := hComp_mem 𝔊 (a, k - a, v) f
  obtain ⟨r1, r2⟩ := hComp_hDirac_hDiracDagger 𝔊 hf (a, k - a, v)
  have m1 : S.hDirac P ∈ hMonSpin 𝔊 (a - 1) (k - a) (v - 1) :=
    (mem_hMonSpin 𝔊).2 ⟨hDirac_mem_hPolySpin 𝔊 hP, hDirac_hDirac_apply 𝔊 _, r2⟩
  have m2 : S.hDiracDagger P ∈ hMonSpin 𝔊 a (k - a - 1) (v + 1) :=
    (mem_hMonSpin 𝔊).2 ⟨hDiracDagger_mem_hPolySpin 𝔊 hP, r1, hDiracDagger_hDiracDagger_apply 𝔊 _⟩
  refine ⟨m1, m2, ?_⟩
  obtain ⟨e1, -, -, -⟩ := hDirac_hz_of_hMon 𝔊 m1.1 (Module.End.mem_eigenspace_iff.1 m1.2)
  obtain ⟨-, -, -, e4⟩ := hDirac_hz_of_hMon 𝔊 m2.1 (Module.End.mem_eigenspace_iff.1 m2.2)
  have e2 : S.hDirac (S.hzDagger (S.hDiracDagger P)) = 0 := by
    rw [S.hDirac_hzDagger_apply, r1, map_zero, neg_zero]
  have e3 : S.hDiracDagger (S.hz (S.hDirac P)) = 0 := by
    rw [S.hDiracDagger_hz_apply, r2, map_zero, neg_zero]
  have z1 : ((a : ℂ) + n - v)⁻¹ • (((a - 1 : ℤ) : ℂ) + n - ((v - 1 : ℤ) : ℂ)) • S.hDirac P =
      S.hDirac P := by
    rw [smul_smul, show (((a - 1 : ℤ) : ℂ) + n - ((v - 1 : ℤ) : ℂ)) = (a : ℂ) + n - v by
      push_cast; ring]
    by_cases hc : (a : ℂ) + n - v = 0
    · have hc' : a + n - v = 0 := by exact_mod_cast hc
      rcases le_or_gt a 0 with ha | ha
      · rw [hDirac_hComp_eq_zero_of 𝔊 hf (Or.inl ha), smul_zero]
      · rw [show P = 0 from hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inr (by simp; omega)))) f,
          map_zero, smul_zero]
    · rw [inv_mul_cancel₀ hc, one_smul]
  have z2 : ((k : ℂ) - a + v)⁻¹ • (((k - a - 1 : ℤ) : ℂ) + ((v + 1 : ℤ) : ℂ)) •
      S.hDiracDagger P = S.hDiracDagger P := by
    rw [smul_smul, show (((k - a - 1 : ℤ) : ℂ) + ((v + 1 : ℤ) : ℂ)) = (k : ℂ) - a + v by
      push_cast; ring]
    by_cases hc : (k : ℂ) - a + v = 0
    · have hc' : k - a + v = 0 := by exact_mod_cast hc
      rcases le_or_gt (k - a) 0 with ha | ha
      · rw [hDiracDagger_hComp_eq_zero_of 𝔊 hf (Or.inl ha), smul_zero]
      · rw [show P = 0 from hComp_eq_zero 𝔊 (Or.inr (Or.inr (Or.inl (by simp; omega)))) f,
          map_zero, smul_zero]
    · rw [inv_mul_cancel₀ hc, one_smul]
  refine (mem_hMonSpin 𝔊).2 ⟨sub_mem (sub_mem hP (Submodule.smul_mem _ _ ?_))
    (Submodule.smul_mem _ _ ?_), ?_, ?_⟩
  · simpa using hz_mem_hPolySpin 𝔊 (hDirac_mem_hPolySpin 𝔊 hP)
  · simpa using hzDagger_mem_hPolySpin 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 hP)
  · rw [map_sub, map_sub, map_smul, map_smul, e1, e2, smul_zero, sub_zero, z1, sub_self]
  · rw [map_sub, map_sub, map_smul, map_smul, e3, e4, smul_zero, sub_zero, z2, sub_self]

end Projection

/-! ## (8): the spherical harmonics of bidegree `(a, b)` and spinor degree `v` -/

section Harmonic

variable {a b v : ℤ} {u : HPoly A n}

/-- **`H^{(v)}_{a,b}`**: the harmonic polynomials of `P^{(v)}_{a,b}`. -/
def hHarmSpin (a b v : ℤ) : Submodule ℂ (HPoly A n) :=
  hPolySpin 𝔊 a b v ⊓ LinearMap.ker (hPolyDW 𝔊).hLap

/-- **The operator of the last summand of (8)**: `z z†/(b − 1 + v) − z† z/(a − 1 + n − v)`,
reduced to `z z†` when `b − 1 + v = 0` and to `z† z` when `a − 1 + n − v = 0`. -/
def hTop (a b v : ℤ) : Module.End ℂ (HPoly A n) :=
  if (b : ℂ) - 1 + v = 0 then (hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger
  else if (a : ℂ) - 1 + n - v = 0 then (hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz
  else ((b : ℂ) - 1 + v)⁻¹ • ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) -
    ((a : ℂ) - 1 + n - v)⁻¹ • ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz)

/-- The four lowering identities on `z z† u`, `z† z u` for `u ∈ M^{(v)}_{a−1,b−1}`. -/
theorem hDirac_hz_hzDagger (hu : u ∈ hMonSpin 𝔊 (a - 1) (b - 1) v) :
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz u) = ((a : ℂ) - 1 + n - v) • u ∧
    (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger u) = ((b : ℂ) - 1 + v) • u ∧
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz ((hPolyDW 𝔊).hzDagger u)) =
      ((a : ℂ) + n - v) • (hPolyDW 𝔊).hzDagger u ∧
    (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hz u)) =
      (-((a : ℂ) - 1 + n - v)) • (hPolyDW 𝔊).hzDagger u ∧
    (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hz ((hPolyDW 𝔊).hzDagger u)) =
      (-((b : ℂ) - 1 + v)) • (hPolyDW 𝔊).hz u ∧
    (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hz u)) =
      ((b : ℂ) + v) • (hPolyDW 𝔊).hz u := by
  set S := hPolyDW 𝔊
  obtain ⟨hp, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hu
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hp
  obtain ⟨e1, e2, e3, e4⟩ := hDirac_hz_of_hMon 𝔊 ⟨⟨hh, h1⟩, h2⟩ he
  have hE := hEuler_hPolyDW_of_mem 𝔊 hh
  have hE' := hEulerDagger_hPolyDW_of_mem 𝔊 hh
  push_cast at e1 e4 hE hE'
  refine ⟨by rw [e1], by rw [e4], ?_, ?_, ?_, ?_⟩
  · rw [S.hDirac_hz_apply, e2, map_zero, neg_zero, zero_add, S.spinEuler_hzDagger_apply, he,
      S.hEuler_hzDagger_apply, hE, map_smul, map_smul]
    module
  · rw [S.hDirac_hzDagger_apply, e1, map_smul]; module
  · rw [S.hDiracDagger_hz_apply, e4, map_smul]; module
  · rw [S.hDiracDagger_hzDagger_apply, e3, map_zero, neg_zero, zero_add, S.spinEuler_hz_apply, he,
      S.hEulerDagger_hz_apply, hE', map_smul, map_smul]
    module


theorem eq_zero_of_hPolySpin {x : HPoly A n} (hx : x ∈ hPolySpin 𝔊 a b v)
    (h : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v) : x = 0 := by
  rwa [hPolySpin_eq_bot 𝔊 h, Submodule.mem_bot] at hx

private theorem hTop_mem_hPolySpin (hu : u ∈ hPolySpin 𝔊 (a - 1) (b - 1) v) :
    hTop 𝔊 a b v u ∈ hPolySpin 𝔊 a b v := by
  have h1 : (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hzDagger u) ∈ hPolySpin 𝔊 a b v := by
    simpa using hz_mem_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hu)
  have h2 : (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hz u) ∈ hPolySpin 𝔊 a b v := by
    simpa using hzDagger_mem_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hu)
  unfold hTop
  split_ifs
  · exact h1
  · exact h2
  · exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)

/-- **The last summand of (8)**: for `u ∈ M^{(v)}_{a−1,b−1}` the polynomial
`(z z†/(b − 1 + v) − z† z/(a − 1 + n − v)) u` is harmonic, with
`∂_z†∂_z` of it `(k + n − 1) u`, `k = a + b`; in the reduced cases it is `0`. -/
theorem hTop_spec (hu : u ∈ hMonSpin 𝔊 (a - 1) (b - 1) v) :
    hTop 𝔊 a b v u ∈ hHarmSpin 𝔊 a b v ∧
    ((b : ℂ) - 1 + v ≠ 0 → (a : ℂ) - 1 + n - v ≠ 0 →
      (hPolyDW 𝔊).hDirac (hTop 𝔊 a b v u) =
        (((a : ℂ) + b + n - 1) / ((b : ℂ) - 1 + v)) • (hPolyDW 𝔊).hzDagger u ∧
      (hPolyDW 𝔊).hDiracDagger (hTop 𝔊 a b v u) =
        (-(((a : ℂ) + b + n - 1) / ((a : ℂ) - 1 + n - v))) • (hPolyDW 𝔊).hz u ∧
      (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac (hTop 𝔊 a b v u)) =
        ((a : ℂ) + b + n - 1) • u) ∧
    ((b : ℂ) - 1 + v = 0 ∨ (a : ℂ) - 1 + n - v = 0 → hTop 𝔊 a b v u = 0) := by
  set S := hPolyDW 𝔊
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := hDirac_hz_hzDagger 𝔊 hu
  have hp := ((mem_hMonSpin 𝔊).1 hu).1
  have hdeg : (b : ℂ) - 1 + v = 0 ∨ (a : ℂ) - 1 + n - v = 0 → hTop 𝔊 a b v u = 0 := by
    intro hc
    rcases hc with hc | hc
    · have hc' : b - 1 + v = 0 := by exact_mod_cast hc
      rw [hTop, ite_eq_left hc, mul_apply_eq_comp]
      by_cases hb : b - 1 < 0 ∨ v < 0
      · rw [eq_zero_of_hPolySpin 𝔊 hp (by omega), map_zero, map_zero]
      · rw [eq_zero_of_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hp) (by omega), map_zero]
    · have hc' : a - 1 + n - v = 0 := by exact_mod_cast hc
      by_cases hc2 : (b : ℂ) - 1 + v = 0
      · rw [hTop, ite_eq_left hc2, mul_apply_eq_comp]
        by_cases hb : b - 1 < 0 ∨ v < 0
        · rw [eq_zero_of_hPolySpin 𝔊 hp (by omega), map_zero, map_zero]
        · have hc2' : b - 1 + v = 0 := by exact_mod_cast hc2
          rw [eq_zero_of_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hp) (by omega), map_zero]
      rw [hTop, ite_eq_right hc2, ite_eq_left hc, mul_apply_eq_comp]
      by_cases ha : a - 1 < 0 ∨ (n : ℤ) < v
      · rw [eq_zero_of_hPolySpin 𝔊 hp (by omega), map_zero, map_zero]
      · rw [eq_zero_of_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hp) (by omega), map_zero]
  have hnd : (b : ℂ) - 1 + v ≠ 0 → (a : ℂ) - 1 + n - v ≠ 0 →
      S.hDirac (hTop 𝔊 a b v u) = (((a : ℂ) + b + n - 1) / ((b : ℂ) - 1 + v)) • S.hzDagger u ∧
      S.hDiracDagger (hTop 𝔊 a b v u) =
        (-(((a : ℂ) + b + n - 1) / ((a : ℂ) - 1 + n - v))) • S.hz u ∧
      S.hDiracDagger (S.hDirac (hTop 𝔊 a b v u)) = ((a : ℂ) + b + n - 1) • u := by
    intro h2 h1
    have t1 : S.hDirac (hTop 𝔊 a b v u) =
        (((a : ℂ) + b + n - 1) / ((b : ℂ) - 1 + v)) • S.hzDagger u := by
      rw [hTop, ite_eq_right h2, ite_eq_right h1, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub, map_smul, map_smul,
        d3, d4, smul_smul, smul_smul, ← sub_smul]
      congr 1; field_simp; ring
    refine ⟨t1, ?_, ?_⟩
    · rw [hTop, ite_eq_right h2, ite_eq_right h1, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, map_sub, map_smul, map_smul,
        d5, d6, smul_smul, smul_smul, ← sub_smul]
      congr 1; field_simp; ring
    · rw [t1, map_smul, d2, smul_smul]
      congr 1; field_simp
  refine ⟨⟨hTop_mem_hPolySpin 𝔊 hp, ?_⟩, hnd, hdeg⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  by_cases hc : (b : ℂ) - 1 + v = 0 ∨ (a : ℂ) - 1 + n - v = 0
  · rw [hdeg hc, map_zero]
  push Not at hc
  obtain ⟨hc2, hc1⟩ := hc
  obtain ⟨t1, t2, t3⟩ := hnd hc2 hc1
  rw [S.hLap_apply, t2, map_smul, d1, t3, smul_smul, ← add_smul]
  convert zero_smul ℂ u using 2
  field_simp; ring


/-- `∂_z(z g) = (a + n − v) g` for `g ∈ M^{(v−1)}_{a−1,b}`, and `= g` after dividing, `a ≥ 0`. -/
theorem inv_smul_hDirac_hz {g : HPoly A n} (hg : g ∈ hMonSpin 𝔊 (a - 1) b (v - 1)) (ha : 0 ≤ a)
    (hv : v ≤ n) :
    ((a : ℂ) + n - v)⁻¹ • (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hz g) = g ∧
      (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hz g) = 0 := by
  obtain ⟨e1, -, e3, -⟩ := hDirac_hz_of_hMon 𝔊 hg.1 (Module.End.mem_eigenspace_iff.1 hg.2)
  refine ⟨?_, e3⟩
  rw [e1, smul_smul, show (((a - 1 : ℤ) : ℂ) + n - ((v - 1 : ℤ) : ℂ)) = (a : ℂ) + n - v by
    push_cast; ring]
  by_cases hc : (a : ℂ) + n - v = 0
  · have hc' : a + n - v = 0 := by exact_mod_cast hc
    rw [eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hg) (by omega), smul_zero]
  · rw [inv_mul_cancel₀ hc, one_smul]

/-- `∂_z†(z† g) = (b + v) g` for `g ∈ M^{(v+1)}_{a,b−1}`, and `= g` after dividing, `b, v ≥ 0`. -/
theorem inv_smul_hDiracDagger_hzDagger {g : HPoly A n} (hg : g ∈ hMonSpin 𝔊 a (b - 1) (v + 1))
    (hb : 0 ≤ b) (hv : 0 ≤ v) :
    ((b : ℂ) + v)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hzDagger g) = g ∧
      (hPolyDW 𝔊).hDirac ((hPolyDW 𝔊).hzDagger g) = 0 := by
  obtain ⟨-, e2, -, e4⟩ := hDirac_hz_of_hMon 𝔊 hg.1 (Module.End.mem_eigenspace_iff.1 hg.2)
  refine ⟨?_, e2⟩
  rw [e4, smul_smul, show (((b - 1 : ℤ) : ℂ) + ((v + 1 : ℤ) : ℂ)) = (b : ℂ) + v by
    push_cast; ring]
  by_cases hc : (b : ℂ) + v = 0
  · have hc' : b + v = 0 := by exact_mod_cast hc
    rw [eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hg) (by omega), smul_zero]
  · rw [inv_mul_cancel₀ hc, one_smul]

/-- **The projections of (8)** [BDS10, §6]: for `H ∈ H^{(v)}_{a,b}`, `k = a + b`,
`u = ∂_z†∂_z H/(k + n − 1)`, `G₁ = (∂_z − z†/(b − 1 + v) ∂_z†∂_z) H/(a + n − v)`,
`G₂ = (∂_z† + z/(a − 1 + n − v) ∂_z†∂_z) H/(b + v)` and
`f = H − z G₁ − z† G₂ − (z z†/(b − 1 + v) − z† z/(a − 1 + n − v)) u` are `h`-monogenic,
in `M^{(v−1)}_{a−1,b}`, `M^{(v+1)}_{a,b−1}`, `M^{(v)}_{a−1,b−1}`, `M^{(v)}_{a,b}`. -/
theorem hHarmSpin_projection {H : HPoly A n} (hH : H ∈ hHarmSpin 𝔊 a b v) :
    ((a : ℂ) + b + n - 1)⁻¹ • (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H) ∈
        hMonSpin 𝔊 (a - 1) (b - 1) v ∧
    ((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac H - ((b : ℂ) - 1 + v)⁻¹ •
        (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H))) ∈
        hMonSpin 𝔊 (a - 1) b (v - 1) ∧
    ((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger H + ((a : ℂ) - 1 + n - v)⁻¹ •
        (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H))) ∈
        hMonSpin 𝔊 a (b - 1) (v + 1) ∧
    H - (hPolyDW 𝔊).hz (((a : ℂ) + n - v)⁻¹ • ((hPolyDW 𝔊).hDirac H - ((b : ℂ) - 1 + v)⁻¹ •
        (hPolyDW 𝔊).hzDagger ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H)))) -
      (hPolyDW 𝔊).hzDagger (((b : ℂ) + v)⁻¹ • ((hPolyDW 𝔊).hDiracDagger H +
        ((a : ℂ) - 1 + n - v)⁻¹ •
          (hPolyDW 𝔊).hz ((hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H)))) -
      hTop 𝔊 a b v (((a : ℂ) + b + n - 1)⁻¹ •
        (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac H)) ∈ hMonSpin 𝔊 a b v := by
  set S := hPolyDW 𝔊
  obtain ⟨hP, hL⟩ := hH
  rw [SetLike.mem_coe, LinearMap.mem_ker, S.hLap_apply] at hL
  obtain ⟨u, hu_def⟩ : ∃ u, u = S.hDiracDagger (S.hDirac H) := ⟨_, rfl⟩
  rw [← hu_def] at hL ⊢
  have hu : u ∈ hMonSpin 𝔊 (a - 1) (b - 1) v := by
    have hm := hDiracDagger_mem_hPolySpin 𝔊 (hDirac_mem_hPolySpin 𝔊 hP)
    simp only [sub_add_cancel] at hm
    refine (mem_hMonSpin 𝔊).2 ⟨by rw [hu_def]; exact hm, ?_,
      by rw [hu_def]; exact hDiracDagger_hDiracDagger_apply 𝔊 _⟩
    rw [eq_neg_of_add_eq_zero_right hL, map_neg, hDirac_hDirac_apply, neg_zero]
  by_cases hbot : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v
  · have h0 := eq_zero_of_hPolySpin 𝔊 hP hbot
    simp only [hu_def, h0, map_zero, smul_zero, sub_zero, add_zero]
    exact ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _⟩
  push Not at hbot
  obtain ⟨ha, hb, hv0, hvn⟩ := hbot
  set T := hTop 𝔊 a b v (((a : ℂ) + b + n - 1)⁻¹ • u)
  have hNu : ((a : ℂ) + b + n - 1)⁻¹ • u ∈ hMonSpin 𝔊 (a - 1) (b - 1) v := Submodule.smul_mem _ _ hu
  obtain ⟨hTh, hTnd, hTdeg⟩ := hTop_spec 𝔊 hNu
  -- the key identities `∂_z T = z† u/(b − 1 + v)`, `∂_z† T = −z u/(a − 1 + n − v)`, `∂_z†∂_z T = u`
  have key : S.hDirac T = ((b : ℂ) - 1 + v)⁻¹ • S.hzDagger u ∧
      S.hDiracDagger T = (-((a : ℂ) - 1 + n - v)⁻¹) • S.hz u ∧ S.hDiracDagger (S.hDirac T) = u := by
    by_cases hu0 : u = 0
    · simp only [T, hu0, smul_zero, map_zero, and_self]
    have ha1 : 1 ≤ a := by
      by_contra h; exact hu0 (eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hu) (by omega))
    have hb1 : 1 ≤ b := by
      by_contra h; exact hu0 (eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hu) (by omega))
    have hN : (a : ℂ) + b + n - 1 ≠ 0 := by
      have : (a + b + n - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast this
    have hc2 : (b : ℂ) - 1 + v ≠ 0 := by
      intro hc
      have hc' : b - 1 + v = 0 := by exact_mod_cast hc
      apply hu0
      rw [hu_def, eq_zero_of_hPolySpin 𝔊 (hDirac_mem_hPolySpin 𝔊 hP) (by omega), map_zero]
    have hc1 : (a : ℂ) - 1 + n - v ≠ 0 := by
      intro hc
      have hc' : a - 1 + n - v = 0 := by exact_mod_cast hc
      apply hu0
      rw [eq_neg_of_add_eq_zero_right hL,
        eq_zero_of_hPolySpin 𝔊 (hDiracDagger_mem_hPolySpin 𝔊 hP) (by omega), map_zero, neg_zero]
    obtain ⟨t1, t2, t3⟩ := hTnd hc2 hc1
    refine ⟨?_, ?_, ?_⟩
    · rw [t1, map_smul, smul_smul]; congr 1; field_simp
    · rw [t2, map_smul, smul_smul]; congr 1; field_simp
    · rw [t3, smul_smul, mul_inv_cancel₀ hN, one_smul]
  obtain ⟨k1, k2, k3⟩ := key
  have hTL : S.hDirac (S.hDiracDagger T) + S.hDiracDagger (S.hDirac T) = 0 := by
    have := hTh.2; rwa [SetLike.mem_coe, LinearMap.mem_ker, S.hLap_apply] at this
  -- `H' = H − T`, with `∂_z†∂_z H' = 0 = ∂_z∂_z† H'`
  set g₁ := S.hDirac H - ((b : ℂ) - 1 + v)⁻¹ • S.hzDagger u
  set g₂ := S.hDiracDagger H + ((a : ℂ) - 1 + n - v)⁻¹ • S.hz u
  have eg₁ : g₁ = S.hDirac (H - T) := by rw [map_sub, k1]
  have eg₂ : g₂ = S.hDiracDagger (H - T) := by rw [map_sub, k2]; module
  have hH'P : H - T ∈ hPolySpin 𝔊 a b v := sub_mem hP hTh.1
  have d1 : S.hDiracDagger (S.hDirac (H - T)) = 0 := by
    rw [map_sub, map_sub, k3, ← hu_def, sub_self]
  have d2 : S.hDirac (S.hDiracDagger (H - T)) = 0 := by
    rw [map_sub, map_sub, eq_neg_of_add_eq_zero_left hL, eq_neg_of_add_eq_zero_left hTL, k3]
    exact sub_self _
  have hg₁ : g₁ ∈ hMonSpin 𝔊 (a - 1) b (v - 1) := by
    rw [eg₁]
    exact (mem_hMonSpin 𝔊).2 ⟨hDirac_mem_hPolySpin 𝔊 hH'P, hDirac_hDirac_apply 𝔊 _, d1⟩
  have hg₂ : g₂ ∈ hMonSpin 𝔊 a (b - 1) (v + 1) := by
    rw [eg₂]
    exact (mem_hMonSpin 𝔊).2 ⟨hDiracDagger_mem_hPolySpin 𝔊 hH'P, d2,
      hDiracDagger_hDiracDagger_apply 𝔊 _⟩
  have hG₁ := Submodule.smul_mem _ ((a : ℂ) + n - v)⁻¹ hg₁
  have hG₂ := Submodule.smul_mem _ ((b : ℂ) + v)⁻¹ hg₂
  obtain ⟨z1, z1'⟩ := inv_smul_hDirac_hz 𝔊 hg₁ ha hvn
  obtain ⟨z2, z2'⟩ := inv_smul_hDiracDagger_hzDagger 𝔊 hg₂ hb hv0
  refine ⟨hNu, hG₁, hG₂, (mem_hMonSpin 𝔊).2 ⟨?_, ?_, ?_⟩⟩
  · refine sub_mem (sub_mem (sub_mem hP ?_) ?_) hTh.1
    · simpa using hz_mem_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hG₁)
    · simpa using hzDagger_mem_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hG₂)
  · simp only [map_sub, map_smul]
    rw [z1, z2', smul_zero, sub_zero, eg₁, map_sub]; abel
  · simp only [map_sub, map_smul]
    rw [z1', z2, smul_zero, sub_zero, eg₂, map_sub]; abel


/-- **[BDS10, (8)]**: `H^{(v)}_{a,b} = M^{(v)}_{a,b} ⊕ z M^{(v−1)}_{a−1,b} ⊕ z† M^{(v+1)}_{a,b−1} ⊕
(z z†/(b − 1 + v) − z† z/(a − 1 + n − v)) M^{(v)}_{a−1,b−1}`, the sum. -/
theorem hHarmSpin_eq :
    hHarmSpin 𝔊 a b v = hMonSpin 𝔊 a b v ⊔ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger ⊔
        (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTop 𝔊 a b v) := by
  set S := hPolyDW 𝔊
  refine le_antisymm (fun H hH => ?_) (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_)
  · obtain ⟨h1, h2, h3, h4⟩ := hHarmSpin_projection 𝔊 hH
    set U := ((a : ℂ) + b + n - 1)⁻¹ • S.hDiracDagger (S.hDirac H)
    set G₁ := ((a : ℂ) + n - v)⁻¹ • (S.hDirac H - ((b : ℂ) - 1 + v)⁻¹ •
      S.hzDagger (S.hDiracDagger (S.hDirac H)))
    set G₂ := ((b : ℂ) + v)⁻¹ • (S.hDiracDagger H + ((a : ℂ) - 1 + n - v)⁻¹ •
      S.hz (S.hDiracDagger (S.hDirac H)))
    have e : H = (H - S.hz G₁ - S.hzDagger G₂ - hTop 𝔊 a b v U) + S.hz G₁ + S.hzDagger G₂ +
      hTop 𝔊 a b v U := by abel
    rw [e]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup (Submodule.add_mem_sup h4 ⟨G₁, h2, rfl⟩)
      ⟨G₂, h3, rfl⟩) ⟨U, h1, rfl⟩
  · intro g hg
    obtain ⟨hp, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hg
    exact ⟨hp, S.hLap_of_hMonogenic h1 h2⟩
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hp, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hg
    refine ⟨by simpa using hz_mem_hPolySpin 𝔊 hp, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact S.hLap_hz_of_hMonogenic h1 h2 (hEuler_hPolyDW_of_mem 𝔊 ((mem_hPolySpin 𝔊).1 hp).1)
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hp, h1, h2⟩ := (mem_hMonSpin 𝔊).1 hg
    refine ⟨by simpa using hzDagger_mem_hPolySpin 𝔊 hp, ?_⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    exact S.hLap_hzDagger_of_hMonogenic h1 h2
      (hEulerDagger_hPolyDW_of_mem 𝔊 ((mem_hPolySpin 𝔊).1 hp).1)
  · rintro _ ⟨g, hg, rfl⟩
    exact (hTop_spec 𝔊 hg).1

/-- **[BDS10, (8)] is direct**: a vanishing sum of elements of the four summands has all its
terms `0`. -/
theorem hHarmSpin_unique {x₁ x₂ x₃ x₄ : HPoly A n} (h₁ : x₁ ∈ hMonSpin 𝔊 a b v)
    (h₂ : x₂ ∈ (hMonSpin 𝔊 (a - 1) b (v - 1)).map (hPolyDW 𝔊).hz)
    (h₃ : x₃ ∈ (hMonSpin 𝔊 a (b - 1) (v + 1)).map (hPolyDW 𝔊).hzDagger)
    (h₄ : x₄ ∈ (hMonSpin 𝔊 (a - 1) (b - 1) v).map (hTop 𝔊 a b v))
    (h : x₁ + x₂ + x₃ + x₄ = 0) : x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 ∧ x₄ = 0 := by
  obtain ⟨g₁, hg₁, rfl⟩ := h₂
  obtain ⟨g₂, hg₂, rfl⟩ := h₃
  obtain ⟨u, hu, rfl⟩ := h₄
  obtain ⟨hp1, d1, d1'⟩ := (mem_hMonSpin 𝔊).1 h₁
  obtain ⟨hTh, hTnd, hTdeg⟩ := hTop_spec 𝔊 hu
  have hx2P : (hPolyDW 𝔊).hz g₁ ∈ hPolySpin 𝔊 a b v := by
    simpa using hz_mem_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hg₁)
  have hx3P : (hPolyDW 𝔊).hzDagger g₂ ∈ hPolySpin 𝔊 a b v := by
    simpa using hzDagger_mem_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hg₂)
  by_cases hbot : a < 0 ∨ b < 0 ∨ v < 0 ∨ (n : ℤ) < v
  · exact ⟨eq_zero_of_hPolySpin 𝔊 hp1 hbot, eq_zero_of_hPolySpin 𝔊 hx2P hbot,
      eq_zero_of_hPolySpin 𝔊 hx3P hbot, eq_zero_of_hPolySpin 𝔊 hTh.1 hbot⟩
  push Not at hbot
  obtain ⟨ha, hb, hv0, hvn⟩ := hbot
  obtain ⟨z1, z1'⟩ := inv_smul_hDirac_hz 𝔊 hg₁ ha hvn
  obtain ⟨z2, z2'⟩ := inv_smul_hDiracDagger_hzDagger 𝔊 hg₂ hb hv0
  obtain ⟨e1, -, -, -⟩ := hDirac_hz_of_hMon 𝔊 hg₁.1 (Module.End.mem_eigenspace_iff.1 hg₁.2)
  have g1d : (hPolyDW 𝔊).hDiracDagger g₁ = 0 := ((mem_hMonSpin 𝔊).1 hg₁).2.2
  have h4 : hTop 𝔊 a b v u = 0 := by
    by_cases hc : (b : ℂ) - 1 + v = 0 ∨ (a : ℂ) - 1 + n - v = 0
    · exact hTdeg hc
    push Not at hc
    obtain ⟨-, -, t3⟩ := hTnd hc.1 hc.2
    have e := congrArg (fun x => (hPolyDW 𝔊).hDiracDagger ((hPolyDW 𝔊).hDirac x)) h
    simp only [map_add, map_zero, d1, e1, map_smul, g1d, smul_zero, z2', t3, zero_add,
      smul_eq_zero] at e
    rcases e with e | e
    · have e' : a + b + n - 1 = 0 := by exact_mod_cast e
      rw [eq_zero_of_hPolySpin 𝔊 (hMonSpin_le 𝔊 _ _ _ hu) (by omega), map_zero]
    · rw [e, map_zero]
  rw [h4, add_zero] at h
  have hz1 : (hPolyDW 𝔊).hz g₁ = 0 := by
    have e := congrArg (hPolyDW 𝔊).hDirac h
    simp only [map_add, map_zero, d1, z2', zero_add, add_zero] at e
    rw [← z1, e, smul_zero, map_zero]
  rw [hz1, add_zero] at h
  have hz2 : (hPolyDW 𝔊).hzDagger g₂ = 0 := by
    have e := congrArg (hPolyDW 𝔊).hDiracDagger h
    simp only [map_add, map_zero, d1', zero_add] at e
    rw [← z2, e, smul_zero, map_zero]
  rw [hz2, add_zero] at h
  exact ⟨h, hz1, hz2, h4⟩


/-- **[BDS10, §5]: for `v = 0` `h`-monogenicity is holomorphy**: `M^{(0)}_{a,b} = 0` for `b ≠ 0`. -/
theorem hMonSpin_zero_eq_bot (hb : b ≠ 0) : hMonSpin 𝔊 a b 0 = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  obtain ⟨hp, -, h2⟩ := (mem_hMonSpin 𝔊).1 hφ
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hp
  rw [Submodule.mem_bot]
  by_cases hb0 : b < 0
  · exact eq_zero_of_hPolySpin 𝔊 hp (Or.inr (Or.inl hb0))
  have h0 : (hPolyDW 𝔊).hzDagger φ = 0 :=
    eq_zero_of_hPolySpin 𝔊 (hzDagger_mem_hPolySpin 𝔊 hp) (Or.inr (Or.inr (Or.inl (by norm_num))))
  have e := (hPolyDW 𝔊).hDiracDagger_hzDagger_apply φ
  rw [h0, h2] at e
  simp only [map_zero, neg_zero, zero_add] at e
  rw [he, hEulerDagger_hPolyDW_of_mem 𝔊 hh] at e
  have e' : (b : ℂ) • φ = 0 := by rw [e]; push_cast; module
  exact (smul_eq_zero.1 e').resolve_left (by exact_mod_cast hb)

/-- **[BDS10, §5]: for `v = n` `h`-monogenicity is anti-holomorphy**: `M^{(n)}_{a,b} = 0` for
`a ≠ 0`. -/
theorem hMonSpin_n_eq_bot (ha : a ≠ 0) : hMonSpin 𝔊 a b n = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  obtain ⟨hp, h1, -⟩ := (mem_hMonSpin 𝔊).1 hφ
  obtain ⟨hh, he⟩ := (mem_hPolySpin 𝔊).1 hp
  rw [Submodule.mem_bot]
  by_cases ha0 : a < 0
  · exact eq_zero_of_hPolySpin 𝔊 hp (Or.inl ha0)
  have h0 : (hPolyDW 𝔊).hz φ = 0 :=
    eq_zero_of_hPolySpin 𝔊 (hz_mem_hPolySpin 𝔊 hp) (Or.inr (Or.inr (Or.inr (by simp))))
  have e := (hPolyDW 𝔊).hDirac_hz_apply φ
  rw [h0, h1] at e
  simp only [map_zero, neg_zero, zero_add] at e
  rw [he, hEuler_hPolyDW_of_mem 𝔊 hh] at e
  have e' : (a : ℂ) • φ = 0 := by rw [e]; push_cast; module
  exact (smul_eq_zero.1 e').resolve_left (by exact_mod_cast ha)

private theorem map_eq_bot_of_eq_bot {U : Submodule ℂ (HPoly A n)} (hU : U = ⊥)
    (T : Module.End ℂ (HPoly A n)) : U.map T = ⊥ := by
  rw [hU, Submodule.map_bot]

/-- **[BDS10, §5], `v = 0`**: `H^{(0)}_{a,0} = M^{(0)}_{a,0}`, `H^{(0)}_{a,1} = z† M^{(1)}_{a,0} ⊕
z z† M^{(0)}_{a−1,0}` and `H^{(0)}_{a,b} = z† M^{(1)}_{a,b−1}` for `b ≠ 0, 1`. -/
theorem hHarmSpin_zero (a b : ℤ) :
    hHarmSpin 𝔊 a 0 0 = hMonSpin 𝔊 a 0 0 ∧
    hHarmSpin 𝔊 a 1 0 = (hMonSpin 𝔊 a 0 1).map (hPolyDW 𝔊).hzDagger ⊔
      (hMonSpin 𝔊 (a - 1) 0 0).map ((hPolyDW 𝔊).hz * (hPolyDW 𝔊).hzDagger) ∧
    (b ≠ 0 → b ≠ 1 → hHarmSpin 𝔊 a b 0 = (hMonSpin 𝔊 a (b - 1) 1).map (hPolyDW 𝔊).hzDagger) := by
  have hm : ∀ a b : ℤ, hMonSpin 𝔊 a b (0 - 1) = ⊥ := fun a b =>
    hMonSpin_eq_bot 𝔊 (Or.inr (Or.inr (Or.inl (by norm_num))))
  refine ⟨?_, ?_, fun hb0 hb1 => ?_⟩
  · rw [hHarmSpin_eq, hm, map_eq_bot_of_eq_bot rfl,
      map_eq_bot_of_eq_bot (hMonSpin_eq_bot 𝔊 (Or.inr (Or.inl (by norm_num)))),
      map_eq_bot_of_eq_bot (hMonSpin_eq_bot 𝔊 (Or.inr (Or.inl (by norm_num))))]
    simp
  · rw [hHarmSpin_eq, hMonSpin_zero_eq_bot 𝔊 one_ne_zero, hm, map_eq_bot_of_eq_bot rfl, hTop]
    simp
  · rw [hHarmSpin_eq, hMonSpin_zero_eq_bot 𝔊 hb0, hm, map_eq_bot_of_eq_bot rfl,
      map_eq_bot_of_eq_bot (hMonSpin_zero_eq_bot 𝔊 (by omega))]
    simp

/-- **[BDS10, §5], `v = n`**: `H^{(n)}_{0,b} = M^{(n)}_{0,b}`, `H^{(n)}_{1,b} = z M^{(n−1)}_{0,b} ⊕
z† z M^{(n)}_{0,b−1}` and `H^{(n)}_{a,b} = z M^{(n−1)}_{a−1,b}` for `a ≠ 0, 1`. -/
theorem hHarmSpin_n (hn : 0 < n) (a b : ℤ) :
    hHarmSpin 𝔊 0 b n = hMonSpin 𝔊 0 b n ∧
    hHarmSpin 𝔊 1 b n = (hMonSpin 𝔊 0 b (n - 1)).map (hPolyDW 𝔊).hz ⊔
      (hMonSpin 𝔊 0 (b - 1) n).map ((hPolyDW 𝔊).hzDagger * (hPolyDW 𝔊).hz) ∧
    (a ≠ 0 → a ≠ 1 → hHarmSpin 𝔊 a b n = (hMonSpin 𝔊 (a - 1) b (n - 1)).map (hPolyDW 𝔊).hz) := by
  have hm : ∀ a b : ℤ, hMonSpin 𝔊 a b ((n : ℤ) + 1) = ⊥ := fun a b =>
    hMonSpin_eq_bot 𝔊 (Or.inr (Or.inr (Or.inr (by omega))))
  refine ⟨?_, ?_, fun ha0 ha1 => ?_⟩
  · rw [hHarmSpin_eq, hm, map_eq_bot_of_eq_bot rfl,
      map_eq_bot_of_eq_bot (hMonSpin_eq_bot 𝔊 (Or.inl (by norm_num))),
      map_eq_bot_of_eq_bot (hMonSpin_eq_bot 𝔊 (Or.inl (by norm_num)))]
    simp
  · rw [hHarmSpin_eq, hMonSpin_n_eq_bot 𝔊 one_ne_zero, hm, map_eq_bot_of_eq_bot rfl]
    simp only [bot_sup_eq, sub_self, sup_bot_eq]
    congr 1
    rcases lt_or_ge (b - 1) 0 with hb | hb
    · rw [hMonSpin_eq_bot 𝔊 (Or.inr (Or.inl hb)), Submodule.map_bot, Submodule.map_bot]
    · have hc : ((b : ℂ) - 1 + n) ≠ 0 := by
        have : (b - 1 + n : ℤ) ≠ 0 := by omega
        exact_mod_cast this
      rw [hTop]
      push_cast
      rw [ite_eq_right hc]
      simp
  · rw [hHarmSpin_eq, hMonSpin_n_eq_bot 𝔊 ha0, hm, map_eq_bot_of_eq_bot rfl,
      map_eq_bot_of_eq_bot (hMonSpin_n_eq_bot 𝔊 (by omega))]
    simp

end Harmonic

end ClassicalAnalysis
