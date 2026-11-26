/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PDE.TimeIntegral
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The contraction of the Cauchy–Kowalevski proof

The Cauchy–Kowalevski problem `∂_t^k u_l = F_l(x, t, (∂_t^i ∂_x^α u)_{(i, α), l})` (`i < k`,
`i + |α| ≤ k`) with data series `D_l` is solved by `u = D + ∫_t^k w`. The unknown `w ∈ X^N`, `X` the
weighted algebra `ckWeighted n s ρ`, is the formal `∂_t^k u`. For a jet index `ι` with
`(i, α) = idx ι` the jet coordinate of `u_l` without its value at the origin is
`v_{ι,l}(w) = (∂_t^i ∂_x^α D_l − z_{ι,l}) + ckOp k i α (w_l)`, `z_{ι,l}` the constant term of
`∂_t^i ∂_x^α D_l` (`jetSeries`, `args`). With `a_l` the Taylor series of `F_l` at the base jet
`(0, 0, z)`, the equation reads `w = Ψ(w)`, `Ψ(w)_l = a_l⟦x, t, v(w)⟧` (`psi`), the series `a_l`
evaluated in the Banach algebra `X`.

For `s ≤ s₀` and `ρ ≤ δ s` the map `Ψ` sends the closed ball of radius `r` of `X^N` into itself and
is a `1/2`-contraction there (`exists_params`): the space variables have norm `s`, the time
variable `ρ`, the data part `‖∂_t^i ∂_x^α D_l − z‖ ≤ (s/s₁) C ≤ R_F/4`, and by the key bound
`‖ckOp k i α w‖ ≤ ρ^{k−i}/s^{|α|} ‖w‖ ≤ δ ‖w‖ ≤ R_F/4`. So every argument has norm at most `R_F/2`,
`‖Ψ(w)‖ ≤ ∑_γ |a_γ| (R_F/2)^{|γ|} ≤ r`, and since `Ψ` sees `w` only through the `ckOp` terms, the
Lipschitz estimate of a power series gives `‖Ψ(w) − Ψ(w')‖ ≤ L δ ‖w − w'‖ ≤ ‖w − w'‖/2`. Banach's
fixed point theorem (mathlib's `ContractingWith.exists_fixedPoint'`) gives a unique fixed point in
the ball. Evaluation at points commutes with `Ψ` (`eval_psi`).

* `ckMk`, `ckMk_of_mem`, `coe_ckMk` — a power series as an element of the weighted algebra.
* `CKSeriesData` — the series data of the problem.
* `CKSeriesData.z`, `CKSeriesData.jetSeries`, `CKSeriesData.coeff_zero_jetSeries`.
* `CKSeriesData.args`, `CKSeriesData.coe_args_inl`, `CKSeriesData.coe_args_inr`,
  `CKSeriesData.coeff_zero_args_inr`, `CKSeriesData.args_inr_sub` — the arguments of `F`.
* `CKSeriesData.psi` — the map of the contraction.
* `CKSeriesData.radius`, `CKSeriesData.delta`, `CKSeriesData.sZero` — the parameters.
* `CKSeriesData.norm_args_le`, `CKSeriesData.norm_args_sub_le`, `CKSeriesData.norm_psi_le`,
  `CKSeriesData.dist_psi_le` — the estimates.
* `CKSeriesData.exists_params` — **the contraction**, with existence and uniqueness of the fixed
  point.
* `CKSeriesData.eval_psi`, `CKSeriesData.ckEvalHom_args_inl` — evaluation at points.

Clifford-free; part of the classical Cauchy–Kowalevski theorem
(`ClassicalAnalysis/PDE/CauchyKowalevski.lean`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Power series as weighted series -/

/-- A power series as an element of the weighted algebra: the series itself if it is weighted,
`0` otherwise. -/
def ckMk {s ρ : ℝ} (c : MvPowerSeries (Option (Fin n)) ℝ) : ckWeighted n s ρ := by
  classical
  exact if h : c ∈ ckWeighted n s ρ then ⟨c, h⟩ else 0

/-- `ckMk c = ⟨c, h⟩` for a weighted series `c`. -/
theorem ckMk_of_mem {s ρ : ℝ} {c : MvPowerSeries (Option (Fin n)) ℝ}
    (h : c ∈ ckWeighted n s ρ) : (ckMk c : ckWeighted n s ρ) = ⟨c, h⟩ := by
  simp [ckMk, h]

/-- `ckMk c = c` for a weighted series `c`. -/
theorem coe_ckMk {s ρ : ℝ} {c : MvPowerSeries (Option (Fin n)) ℝ} (h : c ∈ ckWeighted n s ρ) :
    ((ckMk c : ckWeighted n s ρ) : MvPowerSeries (Option (Fin n)) ℝ) = c := by
  rw [ckMk_of_mem h]

/-- `ρ^K / s^A ≤ δ` for `0 < s ≤ 1`, `0 ≤ ρ ≤ δ s`, `0 ≤ δ ≤ 1` and `A ≤ K`, `1 ≤ K`. -/
theorem pow_div_pow_le_of_le_mul {s ρ δ : ℝ} {K A : ℕ} (hs : 0 < s) (hs1 : s ≤ 1) (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ δ * s) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hAK : A ≤ K) (hK : 1 ≤ K) :
    ρ ^ K / s ^ A ≤ δ := by
  rw [div_le_iff₀ (pow_pos hs A)]
  calc ρ ^ K ≤ (δ * s) ^ K := pow_le_pow_left₀ hρ0 hρ K
    _ = δ ^ K * s ^ K := mul_pow _ _ _
    _ ≤ δ * s ^ A := mul_le_mul (pow_le_of_le_one hδ0 hδ1 (by omega))
        (pow_le_pow_of_le_one hs.le hs1 hAK) (pow_nonneg hs.le _) hδ0

/-! ## The data -/

/-- **The series data of the Cauchy–Kowalevski problem**: the jet indices `idx ι = (i, α)` with
`i < k`, `i + |α| ≤ k`; the Taylor series `a_l` of the right-hand sides at the base jet in the
variables `x, t` (`inl`) and the jet coordinates (`inr (ι, l)`), convergent on the ball of radius
`RF`; and the data series `D_l`, convergent on the ball of radius `RD`. -/
structure CKSeriesData (n N k : ℕ) (J : Type*) [Fintype J] where
  /-- The jet index `(i, α)` of `ι`: the coordinate `∂_t^i ∂_x^α`. -/
  idx : J → ℕ × (Fin n → ℕ)
  /-- The time order of a jet index is below `k`. -/
  idx_lt : ∀ ι, (idx ι).1 < k
  /-- The total order of a jet index is at most `k`. -/
  idx_le : ∀ ι, (idx ι).1 + ∑ j, (idx ι).2 j ≤ k
  /-- The Taylor series of the right-hand sides at the base jet. -/
  a : Fin N → MvPowerSeries (Option (Fin n) ⊕ (J × Fin N)) ℝ
  /-- The radius of convergence of the `a l`. -/
  RF : ℝ
  /-- The radius `RF` is positive. -/
  RF_pos : 0 < RF
  /-- The series `a l` converge on the ball of radius `RF`. -/
  a_conv : ∀ l, PSConv (a l) RF
  /-- The series of the Cauchy data. -/
  D : Fin N → MvPowerSeries (Option (Fin n)) ℝ
  /-- The radius of convergence of the `D l`. -/
  RD : ℝ
  /-- The radius `RD` is positive. -/
  RD_pos : 0 < RD
  /-- The series `D l` converge on the ball of radius `RD`. -/
  D_conv : ∀ l, PSConv (D l) RD

namespace CKSeriesData

variable {N k : ℕ} {J : Type*} [Fintype J] (P : CKSeriesData n N k J)

/-- The base jet: the constant term of `∂_t^i ∂_x^α D_l`. -/
def z (ι : J) (l : Fin N) : ℝ :=
  MvPowerSeries.coeff 0 (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l))

/-- The data part of the jet coordinate: `∂_t^i ∂_x^α D_l − z_{ι,l}`. -/
def jetSeries (ι : J) (l : Fin N) : MvPowerSeries (Option (Fin n)) ℝ :=
  psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l) - MvPowerSeries.C (P.z ι l)

/-- The data part of the jet coordinate has no constant term. -/
theorem coeff_zero_jetSeries (ι : J) (l : Fin N) :
    MvPowerSeries.coeff 0 (P.jetSeries ι l) = 0 := by
  rw [jetSeries, map_sub, MvPowerSeries.coeff_zero_C, z, sub_self]

/-- The data part of the jet coordinate is a weighted series for `|s|, |ρ| < RD`. -/
theorem jetSeries_mem {s ρ : ℝ} (hs : |s| < P.RD) (hρ : |ρ| < P.RD) (ι : J) (l : Fin N) :
    P.jetSeries ι l ∈ ckWeighted n s ρ :=
  (((P.D_conv l).psPdList _).sub (psConv_C _ _)).mem_ckWeighted hs hρ

/-- The arguments of the right-hand sides: `x_j`, `t`, and the jet coordinates
`v_{ι,l}(w) = (∂_t^i ∂_x^α D_l − z_{ι,l}) + ckOp k i α (w_l)`. -/
def args {s ρ : ℝ} (w : Fin N → ckWeighted n s ρ) :
    Option (Fin n) ⊕ (J × Fin N) → ckWeighted n s ρ :=
  Sum.elim (fun o => ⟨MvPowerSeries.X o, X_mem_ckWeighted s ρ o⟩)
    (fun q => ckMk (P.jetSeries q.1 q.2) + ckMk (ckOp k (P.idx q.1).1 (P.idx q.1).2 (w q.2)))

/-- The arguments `inl o` are the variables. -/
theorem coe_args_inl {s ρ : ℝ} (w : Fin N → ckWeighted n s ρ) (o : Option (Fin n)) :
    (P.args w (Sum.inl o) : MvPowerSeries (Option (Fin n)) ℝ) = MvPowerSeries.X o := rfl

/-- The arguments `inr (ι, l)` are the jet coordinates. -/
theorem coe_args_inr {s ρ : ℝ} (hs0 : 0 < s) (hρ0 : 0 < ρ) (hs : s < P.RD) (hρ : ρ < P.RD)
    (w : Fin N → ckWeighted n s ρ) (ι : J) (l : Fin N) :
    (P.args w (Sum.inr (ι, l)) : MvPowerSeries (Option (Fin n)) ℝ) =
      P.jetSeries ι l + ckOp k (P.idx ι).1 (P.idx ι).2 (w l) := by
  rw [args, Sum.elim_inr, Subalgebra.coe_add,
    coe_ckMk (P.jetSeries_mem (by rwa [abs_of_pos hs0]) (by rwa [abs_of_pos hρ0]) ι l),
    coe_ckMk (ckOp_mem (P.idx_le ι) hs0 hρ0 (w l).2)]

/-- The jet coordinates have no constant term. -/
theorem coeff_zero_args_inr {s ρ : ℝ} (hs0 : 0 < s) (hρ0 : 0 < ρ) (hs : s < P.RD)
    (hρ : ρ < P.RD) (w : Fin N → ckWeighted n s ρ) (ι : J) (l : Fin N) :
    MvPowerSeries.coeff 0 (P.args w (Sum.inr (ι, l)) : MvPowerSeries (Option (Fin n)) ℝ) = 0 := by
  rw [P.coe_args_inr hs0 hρ0 hs hρ, map_add, coeff_zero_jetSeries,
    coeff_zero_ckOp (P.idx_lt ι), add_zero]

/-- The jet coordinates depend on `w` only through `ckOp`:
`v_{ι,l}(w) − v_{ι,l}(w') = ckOp k i α (w_l − w'_l)`. -/
theorem args_inr_sub {s ρ : ℝ} (hs0 : 0 < s) (hρ0 : 0 < ρ) (w w' : Fin N → ckWeighted n s ρ)
    (ι : J) (l : Fin N) :
    P.args w (Sum.inr (ι, l)) - P.args w' (Sum.inr (ι, l)) =
      ⟨ckOp k (P.idx ι).1 (P.idx ι).2 (w l - w' l : ckWeighted n s ρ),
        ckOp_mem (P.idx_le ι) hs0 hρ0 (w l - w' l).2⟩ := by
  simp only [args, Sum.elim_inr]
  rw [add_sub_add_left_eq_sub,
    ckMk_of_mem (ckOp_mem (P.idx_le ι) hs0 hρ0 (w l).2),
    ckMk_of_mem (ckOp_mem (P.idx_le ι) hs0 hρ0 (w' l).2)]
  apply Subtype.ext
  simp [map_sub]

/-- **The map of the contraction**: `Ψ(w)_l = a_l⟦x, t, v(w)⟧`. -/
def psi {s ρ : ℝ} [Fact (0 < s)] [Fact (0 < ρ)] (w : Fin N → ckWeighted n s ρ) :
    Fin N → ckWeighted n s ρ :=
  fun l => psAeval (fun γ => MvPowerSeries.coeff γ (P.a l)) (P.args w)

/-! ## The parameters -/

/-- `∑_γ |a_{l,γ}| (RF/2)^{|γ|}` converges. -/
theorem summable_a (l : Fin N) :
    Summable fun γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ =>
      |MvPowerSeries.coeff γ (P.a l)| * (P.RF / 2) ^ γ.degree :=
  P.a_conv l _ (by linarith [P.RF_pos]) (by linarith [P.RF_pos])

/-- `∑_γ |a_{l,γ}| |γ| (RF/2)^{|γ|−1}` converges. -/
theorem summable_a_deriv (l : Fin N) :
    Summable fun γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ =>
      |MvPowerSeries.coeff γ (P.a l)| * γ.degree * (P.RF / 2) ^ (γ.degree - 1) :=
  summable_degree_mul_pow (P.a_conv l) (by linarith [P.RF_pos]) (by linarith [P.RF_pos])

/-- The bound `M = ∑_l ∑_γ |a_{l,γ}| (RF/2)^{|γ|}` of the right-hand sides. -/
def bigM : ℝ :=
  ∑ l, ∑' γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ,
    |MvPowerSeries.coeff γ (P.a l)| * (P.RF / 2) ^ γ.degree

/-- The Lipschitz constant `L = ∑_l ∑_γ |a_{l,γ}| |γ| (RF/2)^{|γ|−1}` of the right-hand sides. -/
def lip : ℝ :=
  ∑ l, ∑' γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ,
    |MvPowerSeries.coeff γ (P.a l)| * γ.degree * (P.RF / 2) ^ (γ.degree - 1)

/-- The radius `r = M + 1` of the ball of the contraction. -/
def radius : ℝ := P.bigM + 1

/-- The ratio `δ = min(1, RF/(4r), 1/(2L + 2))` of `ρ` to `s`. -/
def delta : ℝ := min 1 (min (P.RF / (4 * P.radius)) (1 / (2 * P.lip + 2)))

/-- The bound `C = ∑_{ι,l} ∑_m |(∂_t^i ∂_x^α D_l)_m| (RD/2)^{|m|}` of the data. -/
def cdat : ℝ :=
  ∑ ι, ∑ l, ∑' m : Option (Fin n) →₀ ℕ,
    |MvPowerSeries.coeff m (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l))| *
      (P.RD / 2) ^ m.degree

/-- The bound `s₀ = min(1, RF/2, RD/2, (RD/2) RF/(4(C + 1)))` of `s`. -/
def sZero : ℝ :=
  min 1 (min (P.RF / 2) (min (P.RD / 2) (P.RD / 2 * P.RF / (4 * (P.cdat + 1)))))

/-- `M ≥ 0`. -/
theorem bigM_nonneg : 0 ≤ P.bigM :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _)
    (pow_nonneg (by linarith [P.RF_pos]) _)

/-- `L ≥ 0`. -/
theorem lip_nonneg : 0 ≤ P.lip :=
  Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => mul_nonneg
    (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg (by linarith [P.RF_pos]) _)

/-- `C ≥ 0`. -/
theorem cdat_nonneg : 0 ≤ P.cdat :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [P.RD_pos]) _)

/-- The radius is positive. -/
theorem radius_pos : 0 < P.radius := by
  have := P.bigM_nonneg
  rw [radius]
  linarith

/-- The term of `M` of index `l` is at most `M`. -/
theorem tsum_le_bigM (l : Fin N) :
    ∑' γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ,
      |MvPowerSeries.coeff γ (P.a l)| * (P.RF / 2) ^ γ.degree ≤ P.bigM :=
  Finset.single_le_sum (f := fun l => ∑' γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ,
      |MvPowerSeries.coeff γ (P.a l)| * (P.RF / 2) ^ γ.degree)
    (fun _ _ => tsum_nonneg fun _ => mul_nonneg (abs_nonneg _)
      (pow_nonneg (by linarith [P.RF_pos]) _)) (Finset.mem_univ l)

/-- The term of `L` of index `l` is at most `L`. -/
theorem tsum_le_lip (l : Fin N) :
    ∑' γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ,
      |MvPowerSeries.coeff γ (P.a l)| * γ.degree * (P.RF / 2) ^ (γ.degree - 1) ≤ P.lip :=
  Finset.single_le_sum (f := fun l => ∑' γ : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ,
      |MvPowerSeries.coeff γ (P.a l)| * γ.degree * (P.RF / 2) ^ (γ.degree - 1))
    (fun _ _ => tsum_nonneg fun _ => mul_nonneg (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
      (pow_nonneg (by linarith [P.RF_pos]) _)) (Finset.mem_univ l)

/-- The term of `C` of index `(ι, l)` is at most `C`. -/
theorem tsum_le_cdat (ι : J) (l : Fin N) :
    ∑' m : Option (Fin n) →₀ ℕ,
      |MvPowerSeries.coeff m (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l))| *
        (P.RD / 2) ^ m.degree ≤ P.cdat := by
  have h0 : ∀ ι l, 0 ≤ ∑' m : Option (Fin n) →₀ ℕ,
      |MvPowerSeries.coeff m (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l))| *
        (P.RD / 2) ^ m.degree := fun _ _ =>
    tsum_nonneg fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [P.RD_pos]) _)
  exact (Finset.single_le_sum (fun l _ => h0 ι l) (Finset.mem_univ l)).trans
    (Finset.single_le_sum (f := fun ι => ∑ l, ∑' m : Option (Fin n) →₀ ℕ,
      |MvPowerSeries.coeff m (psPdList (ckList (P.idx ι).1 (P.idx ι).2) (P.D l))| *
        (P.RD / 2) ^ m.degree) (fun ι _ => Finset.sum_nonneg fun l _ => h0 ι l)
      (Finset.mem_univ ι))

/-- `|a_{l,0}| + 1 ≤ r`. -/
theorem abs_coeff_zero_add_one_le (l : Fin N) :
    |MvPowerSeries.coeff 0 (P.a l)| + 1 ≤ P.radius := by
  have h := (P.summable_a l).le_tsum 0 fun _ _ =>
    mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith [P.RF_pos]) _)
  rw [show Finsupp.degree (0 : Option (Fin n) ⊕ (J × Fin N) →₀ ℕ) = 0 by simp, pow_zero,
    mul_one] at h
  rw [radius]
  linarith [P.tsum_le_bigM l]

/-- `δ > 0`. -/
theorem delta_pos : 0 < P.delta := by
  have := P.radius_pos
  have := P.lip_nonneg
  have := P.RF_pos
  exact lt_min one_pos (lt_min (by positivity) (by positivity))

/-- `δ ≤ 1`. -/
theorem delta_le_one : P.delta ≤ 1 := min_le_left _ _

/-- `δ r ≤ RF/4`. -/
theorem delta_mul_radius_le : P.delta * P.radius ≤ P.RF / 4 := by
  have h : P.delta ≤ P.RF / (4 * P.radius) := (min_le_right _ _).trans (min_le_left _ _)
  rw [le_div_iff₀ (by linarith [P.radius_pos])] at h
  linarith

/-- `L δ ≤ 1/2`. -/
theorem lip_mul_delta_le : P.lip * P.delta ≤ 2⁻¹ := by
  have h : P.delta ≤ 1 / (2 * P.lip + 2) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by linarith [P.lip_nonneg])] at h
  nlinarith [P.delta_pos]

/-- `s₀ > 0`. -/
theorem sZero_pos : 0 < P.sZero := by
  have := P.cdat_nonneg
  have := P.RF_pos
  have := P.RD_pos
  exact lt_min one_pos (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- `s₀ ≤ 1`. -/
theorem sZero_le_one : P.sZero ≤ 1 := min_le_left _ _

/-- `s₀ ≤ RF/2`. -/
theorem sZero_le_RF : P.sZero ≤ P.RF / 2 := (min_le_right _ _).trans (min_le_left _ _)

/-- `s₀ ≤ RD/2`. -/
theorem sZero_le_RD : P.sZero ≤ P.RD / 2 :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))

/-- `s₀ < RD`. -/
theorem sZero_lt_RD : P.sZero < P.RD := P.sZero_le_RD.trans_lt (by linarith [P.RD_pos])

/-- `s₀ ≤ (RD/2) RF/(4(C + 1))`, so that `(s₀/(RD/2)) C ≤ RF/4`. -/
theorem sZero_le_cdat : P.sZero ≤ P.RD / 2 * P.RF / (4 * (P.cdat + 1)) :=
  (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))

/-! ## The estimates -/

section Estimates

variable {s ρ : ℝ} [hs0 : Fact (0 < s)] [hρ0 : Fact (0 < ρ)]

/-- The data part of the jet coordinate has norm at most `RF/4` for `s ≤ s₀`, `ρ ≤ s`. -/
theorem norm_ckMk_jetSeries_le (hs : s ≤ P.sZero) (hρ : ρ ≤ s) (ι : J) (l : Fin N) :
    ‖(ckMk (P.jetSeries ι l) : ckWeighted n s ρ)‖ ≤ P.RF / 4 := by
  have hRD := P.RD_pos
  have hRF := P.RF_pos
  have hsRD : s < P.RD := hs.trans_lt P.sZero_lt_RD
  have hmem := P.jetSeries_mem (s := s) (ρ := ρ) (by rwa [abs_of_pos hs0.out])
    (by rw [abs_of_pos hρ0.out]; exact hρ.trans_lt hsRD) ι l
  rw [ckMk_of_mem hmem]
  have h := norm_sub_C_le (s := s) (ρ := ρ) ((P.D_conv l).psPdList (ckList (P.idx ι).1
    (P.idx ι).2)) hρ (hs.trans P.sZero_le_RD) (by linarith) hmem
  refine h.trans ?_
  have hT := P.tsum_le_cdat ι l
  have hc := P.cdat_nonneg
  have hs' := hs.trans P.sZero_le_cdat
  rw [le_div_iff₀ (by positivity)] at hs'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [hs0.out]

/-- The `ckOp` part of the jet coordinate: `‖ckOp k i α c‖ ≤ δ ‖c‖` for `s ≤ s₀`, `ρ ≤ δ s`. -/
theorem norm_ckOp_le_delta (hs : s ≤ P.sZero) (hρ : ρ ≤ P.delta * s) (ι : J)
    (c : ckWeighted n s ρ) :
    ‖(⟨ckOp k (P.idx ι).1 (P.idx ι).2 c, ckOp_mem (P.idx_le ι) hs0.out hρ0.out c.2⟩ :
      ckWeighted n s ρ)‖ ≤ P.delta * ‖c‖ := by
  refine (norm_ckOp_le (P.idx_le ι) c).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 := P.idx_lt ι
  have h2 := P.idx_le ι
  exact pow_div_pow_le_of_le_mul hs0.out (hs.trans P.sZero_le_one) hρ0.out.le hρ
    P.delta_pos.le P.delta_le_one (by omega) (by omega)

omit hρ0 in
/-- `ρ ≤ s` for `ρ ≤ δ s`. -/
theorem le_of_le_delta_mul (hρ : ρ ≤ P.delta * s) : ρ ≤ s :=
  hρ.trans (mul_le_of_le_one_left hs0.out.le P.delta_le_one)

/-- **The arguments are small**: for `s ≤ s₀`, `ρ ≤ δ s` and `‖w‖ ≤ r`, every argument has norm at
most `RF/2`. -/
theorem norm_args_le (hs : s ≤ P.sZero) (hρ : ρ ≤ P.delta * s) {w : Fin N → ckWeighted n s ρ}
    (hw : ‖w‖ ≤ P.radius) (q : Option (Fin n) ⊕ (J × Fin N)) : ‖P.args w q‖ ≤ P.RF / 2 := by
  have hρs := P.le_of_le_delta_mul hρ
  rcases q with (_ | j) | ⟨ι, l⟩
  · rw [args, Sum.elim_inl, norm_X_none]
    exact hρs.trans (hs.trans P.sZero_le_RF)
  · rw [args, Sum.elim_inl, norm_X_some]
    exact hs.trans P.sZero_le_RF
  · rw [args, Sum.elim_inr]
    refine (norm_add_le _ _).trans ?_
    rw [ckMk_of_mem (ckOp_mem (P.idx_le ι) hs0.out hρ0.out (w l).2)]
    have h1 := P.norm_ckMk_jetSeries_le hs hρs ι l
    have h2 := P.norm_ckOp_le_delta hs hρ ι (w l)
    have h3 : P.delta * ‖w l‖ ≤ P.delta * P.radius :=
      mul_le_mul_of_nonneg_left ((norm_le_pi_norm w l).trans hw) P.delta_pos.le
    linarith [P.delta_mul_radius_le]

/-- **The arguments are Lipschitz**: `‖v(w) − v(w')‖ ≤ δ ‖w − w'‖` for `s ≤ s₀`, `ρ ≤ δ s`. -/
theorem norm_args_sub_le (hs : s ≤ P.sZero) (hρ : ρ ≤ P.delta * s)
    (w w' : Fin N → ckWeighted n s ρ) (q : Option (Fin n) ⊕ (J × Fin N)) :
    ‖P.args w q - P.args w' q‖ ≤ P.delta * ‖w - w'‖ := by
  rcases q with o | ⟨ι, l⟩
  · simp only [args, Sum.elim_inl, sub_self, norm_zero]
    exact mul_nonneg P.delta_pos.le (norm_nonneg _)
  · rw [P.args_inr_sub hs0.out hρ0.out]
    exact (P.norm_ckOp_le_delta hs hρ ι _).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (w - w') l) P.delta_pos.le)

/-- **`Ψ` maps the ball into itself**: `‖Ψ(w)‖ ≤ r` for `‖w‖ ≤ r`, `s ≤ s₀`, `ρ ≤ δ s`. -/
theorem norm_psi_le (hs : s ≤ P.sZero) (hρ : ρ ≤ P.delta * s) {w : Fin N → ckWeighted n s ρ}
    (hw : ‖w‖ ≤ P.radius) : ‖P.psi w‖ ≤ P.radius := by
  refine (pi_norm_le_iff_of_nonneg P.radius_pos.le).2 fun l => ?_
  refine (norm_psAeval_le (P.summable_a l) (P.norm_args_le hs hρ hw)).trans ?_
  rw [radius]
  linarith [P.tsum_le_bigM l]

/-- **`Ψ` is a `1/2`-contraction** on the ball of radius `r` for `s ≤ s₀`, `ρ ≤ δ s`. -/
theorem dist_psi_le (hs : s ≤ P.sZero) (hρ : ρ ≤ P.delta * s) {w w' : Fin N → ckWeighted n s ρ}
    (hw : ‖w‖ ≤ P.radius) (hw' : ‖w'‖ ≤ P.radius) :
    dist (P.psi w) (P.psi w') ≤ 2⁻¹ * dist w w' := by
  rw [dist_eq_norm, dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  refine (norm_psAeval_sub_le (P.summable_a l) (P.summable_a_deriv l) (P.norm_args_le hs hρ hw)
    (P.norm_args_le hs hρ hw') (P.norm_args_sub_le hs hρ w w')).trans ?_
  have h1 := P.tsum_le_lip l
  have h2 := P.lip_mul_delta_le
  have h3 : 0 ≤ P.delta * ‖w - w'‖ := mul_nonneg P.delta_pos.le (norm_nonneg _)
  calc _ ≤ P.lip * (P.delta * ‖w - w'‖) := mul_le_mul_of_nonneg_right h1 h3
    _ = P.lip * P.delta * ‖w - w'‖ := by ring
    _ ≤ 2⁻¹ * ‖w - w'‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

end Estimates

/-- **The contraction of the Cauchy–Kowalevski proof**: there are `r, s₀, δ > 0` such that for
all `0 < s ≤ s₀` and `0 < ρ ≤ δ s` the map `Ψ` of `(ckWeighted n s ρ)^N` has arguments of norm at
most `RF/2` on the closed ball of radius `r`, maps that ball into itself, is a `1/2`-contraction
there, and has exactly one fixed point there. -/
theorem exists_params : ∃ r s₀ δ : ℝ, 0 < r ∧ 0 < s₀ ∧ 0 < δ ∧ δ ≤ 1 ∧ s₀ ≤ 1 ∧ s₀ < P.RD ∧
    s₀ ≤ P.RF / 2 ∧ (∀ l, |MvPowerSeries.coeff 0 (P.a l)| + 1 ≤ r) ∧
    ∀ (s ρ : ℝ) [Fact (0 < s)] [Fact (0 < ρ)], s ≤ s₀ → ρ ≤ δ * s →
      (∀ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r, ∀ q, ‖P.args w q‖ ≤ P.RF / 2) ∧
      (∀ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r,
        P.psi w ∈ Metric.closedBall 0 r) ∧
      (∀ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r,
        ∀ w' ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r,
          dist (P.psi w) (P.psi w') ≤ 2⁻¹ * dist w w') ∧
      (∃ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r, P.psi w = w) ∧
      (∀ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r,
        ∀ w' ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) r,
          P.psi w = w → P.psi w' = w' → w = w') := by
  refine ⟨P.radius, P.sZero, P.delta, P.radius_pos, P.sZero_pos, P.delta_pos, P.delta_le_one,
    P.sZero_le_one, P.sZero_lt_RD, P.sZero_le_RF, P.abs_coeff_zero_add_one_le,
    fun s ρ _ _ hs hρ => ?_⟩
  have hmap : Set.MapsTo P.psi (Metric.closedBall (0 : Fin N → ckWeighted n s ρ) P.radius)
      (Metric.closedBall 0 P.radius) := fun w hw =>
    mem_closedBall_zero_iff.2 (P.norm_psi_le hs hρ (mem_closedBall_zero_iff.1 hw))
  have hcon : ∀ w ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) P.radius,
      ∀ w' ∈ Metric.closedBall (0 : Fin N → ckWeighted n s ρ) P.radius,
        dist (P.psi w) (P.psi w') ≤ 2⁻¹ * dist w w' := fun w hw w' hw' =>
    P.dist_psi_le hs hρ (mem_closedBall_zero_iff.1 hw) (mem_closedBall_zero_iff.1 hw')
  obtain ⟨w₀, hw₀, hfix, -⟩ := ContractingWith.exists_fixedPoint' (K := 2⁻¹)
    Metric.isClosed_closedBall.isComplete hmap ⟨by norm_num, LipschitzWith.of_dist_le_mul
      fun a b => by simpa [Subtype.dist_eq] using hcon _ a.2 _ b.2⟩
    (Metric.mem_closedBall_self P.radius_pos.le) (edist_ne_top _ _)
  refine ⟨fun w hw => P.norm_args_le hs hρ (mem_closedBall_zero_iff.1 hw), hmap, hcon,
    ⟨w₀, hw₀, hfix⟩, fun w hw w' hw' h h' => ?_⟩
  have h2 := hcon w hw w' hw'
  rw [h, h'] at h2
  exact dist_le_zero.1 (by linarith [dist_nonneg (x := w) (y := w')])

/-! ## Evaluation at points -/

section Eval

variable {s ρ : ℝ} [Fact (0 < s)] [Fact (0 < ρ)]

/-- **Evaluation commutes with `Ψ`**: `Ψ(w)_l(p) = F_l(p, v(w)(p))` in series form, when the
arguments have norm at most `RF/2`. -/
theorem eval_psi (w : Fin N → ckWeighted n s ρ) (hw : ∀ q, ‖P.args w q‖ ≤ P.RF / 2)
    (p : Option (Fin n) → ℝ) (hpx : ∀ j, |p (some j)| ≤ s / 2) (hpt : |p none| ≤ ρ / 2)
    (l : Fin N) :
    ckEvalHom p hpx hpt (P.psi w l) = psEval (P.a l) fun q => ckEvalHom p hpx hpt (P.args w q) :=
  map_psAeval (ckEvalHom p hpx hpt) (P.summable_a l) hw

/-- The arguments `inl o` evaluate to the coordinates of the point. -/
theorem ckEvalHom_args_inl (w : Fin N → ckWeighted n s ρ) (p : Option (Fin n) → ℝ)
    (hpx : ∀ j, |p (some j)| ≤ s / 2) (hpt : |p none| ≤ ρ / 2) (o : Option (Fin n)) :
    ckEvalHom p hpx hpt (P.args w (Sum.inl o)) = p o := by
  rw [ckEvalHom_apply, coe_args_inl, psEval_X]

end Eval

end CKSeriesData

end ClassicalAnalysis
