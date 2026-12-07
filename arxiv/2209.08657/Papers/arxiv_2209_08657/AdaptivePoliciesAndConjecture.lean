module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v2), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.OLPFormulation
public import Papers.arxiv_2209_08657.OLPMatrixChernoff
public import Papers.arxiv_2209_08657.RegretDefinitions

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Adaptive Dual-Based Learning Policies (Algorithms 3–5) and Non-Stationary Trend Conjecture

Formalization of Algorithms 3, 4, and 5 and Conjecture 1 from Sections 5–6 of Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v2`), under standard Lean axioms:

- Jointly Borel-measurable full-orthant empirical dual selector `olpDualOptSelectorOrthant`
  (imported from `OLPFormulation.lean`), helper `olpDualOptSelectorOrthant_mem_omegaP`, and
  jointly Borel-measurable `omegaP`-box selector `olpDualOptSelectorJoint`.
- Canonical geometric epoch schedule (`geomEpochCount`, `geomEpochDelta`, `geomEpochStart`,
  `geomEpochPrevIndex`) and Algorithm 3 (`alg3ShrinkageFactor`, `alg3Price`,
  `alg3ConservativePolicy`, plus literal warmup-zero `alg3WarmupZeroAction`), solving its shrunk
  empirical dual LP over the full nonnegative orthant `p ≥ 0` via `olpDualOptSelectorOrthant`.
- Algorithm 4 (`alg4Leftover`, `alg4Price`, `alg4HistoryPolicy`, and leftover consistency
  `alg4HistoryPolicy_rem_eq_leftover`), solving its remaining-budget empirical dual LP over the
  full nonnegative orthant `p ≥ 0` via `olpDualOptSelectorOrthant`.
- Algorithm 5 (`olsSlopeIntercept`, `alg5CompletedSeq`, `alg5Price`, `alg5TrendAdaptivePolicy`,
  plus literal warmup-zero `alg5WarmupZeroAction` and `alg5WarmupZeroRev`), solving its
  extrapolated empirical dual LP over the full nonnegative orthant `p ≥ 0`.
- Open Conjecture 1 (`NonstationaryTrendModel`, `nonstationaryTrendRegretConjecture`, and literal
  warmup-zero `nonstationaryTrendRegretConjectureLiteral`) as `Prop` definitions (never axioms),
  together with a non-vacuity witness on Random Input V.

## Source correspondence
Anchored to `main.tex` (`arXiv:2209.08657v2`):
- Sec. 5.2 Algorithm 3 (L855–891): `geomEpochCount`, `geomEpochDelta`,
  `geomEpochStart`, `geomEpochPrevIndex`, `alg3ShrinkageFactor`, `alg3Price`,
  `alg3ConservativePolicy`, `alg3WarmupZeroAction`.
- Sec. 5.3 Algorithm 4 (L951–987): `alg4Leftover`, `alg4Price`,
  `alg4HistoryPolicy`, `alg4HistoryPolicy_rem_eq_leftover`.
- Sec. 6 Algorithm 5 (L1077–1119) & Conjecture 6.1 (L1151–1157):
  `olsSlopeIntercept`, `alg5CompletedSeq`, `alg5Price`, `alg5TrendAdaptivePolicy`,
  `alg5WarmupZeroAction`, `alg5WarmupZeroRev`, `NonstationaryTrendModel`,
  `nonstationaryTrendRegretConjecture`, `nonstationaryTrendRegretConjectureLiteral`,
  `nonstationaryTrendModel_nonempty`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Jointly Measurable and Orthant Empirical Dual Selectors -/

section JointSelector

variable {m n : ℕ}

private lemma inner_eq_sum_ap (u v : EuclideanSpace ℝ (Fin m)) : ⟪u, v⟫_ℝ = ∑ i, u i * v i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Canonical jointly Borel-measurable empirical dual optimizer in `(d, a, r)`: when `0 < d_under`
and `0 ≤ rbar`, returns the unique minimum-norm minimizer of `olpDualObj d a r` on
`omegaP d_under rbar` (falling back to `0` otherwise). -/
def olpDualOptSelectorJoint (d_under rbar : ℝ) (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) : EuclideanSpace ℝ (Fin m) :=
  olpDualOptSelector d d_under rbar a r

theorem olpDualOptSelectorJoint_mem_omegaP {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) :
    olpDualOptSelectorJoint d_under rbar d a r ∈ omegaP d_under rbar :=
  olpDualOptSelector_mem_omegaP d hd_pos hrbar a r

theorem olpDualOptSelectorJoint_le_of_mem_omegaP {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (d : EuclideanSpace ℝ (Fin m))
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp : p ∈ omegaP d_under rbar) :
    olpDualObj d a r (olpDualOptSelectorJoint d_under rbar d a r) ≤ olpDualObj d a r p :=
  olpDualOptSelector_le_of_mem_omegaP d hd_pos hrbar a r hp

theorem olpDualOptSelectorJoint_isGlobalMin {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, d_under ≤ d i) {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    (hr : ∀ j, |r j| ≤ rbar) {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    olpDualObj d a r (olpDualOptSelectorJoint d_under rbar d a r) ≤ olpDualObj d a r p :=
  olpDualOptSelector_isGlobalMin hd_pos hrbar hd hr hp

/-- Joint Borel measurability of `(d, a, r) ↦ olpDualOptSelectorJoint d_under rbar d a r`, proved
via Tikhonov regularization and pointwise convergence of unique regularized minimizers. -/
theorem measurable_olpDualOptSelectorJoint (d_under rbar : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin m) × (Fin n → EuclideanSpace ℝ (Fin m)) ×
        (Fin n → ℝ) ↦ olpDualOptSelectorJoint d_under rbar z.1 z.2.1 z.2.2) :=
  measurable_olpDualOptSelector_joint d_under rbar

private lemma olpDualOptSelectorOrthant_mem_omegaP {m n : ℕ} {d : EuclideanSpace ℝ (Fin m)}
    {d_under rbar : ℝ} (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (hd : ∀ i, d_under ≤ d i)
    (a : Fin n → EuclideanSpace ℝ (Fin m)) {r : Fin n → ℝ} (hr : ∀ j, r j ≤ rbar) :
    olpDualOptSelectorOrthant d a r ∈ omegaP d_under rbar := by
  let p := olpDualOptSelectorOrthant d a r
  have hp_nn : ∀ i, 0 ≤ p i := olpDualOptSelectorOrthant_nonneg d a r
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ hd_pos.le.trans (hd i)
  have hmin : olpDualObj d a r p ≤ olpDualObj d a r 0 :=
    olpDualOptSelectorOrthant_isGlobalMin hd_nn a r (fun _ ↦ le_rfl)
  have h0_le : olpDualObj d a r 0 ≤ rbar := by
    rw [olpDualObj_def, inner_zero_right, zero_add]
    have hsum : ∑ j : Fin n, max (r j - ⟪a j, 0⟫_ℝ) 0 ≤ (n : ℝ) * rbar :=
      (sum_le_sum fun j _ ↦ by
        simpa only [inner_zero_right, sub_zero, max_le_iff] using ⟨hr j, hrbar⟩).trans_eq
        (by simp)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hrbar
    · exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
        (by field_simp [(Nat.cast_pos.mpr hn).ne'])
  have hdp_ge : d_under * ∑ i : Fin m, p i ≤ ⟪d, p⟫_ℝ := by
    rw [mul_sum, inner_eq_sum_ap]
    exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hd i) (hp_nn i)
  have hp_ge : ⟪d, p⟫_ℝ ≤ olpDualObj d a r p := by
    rw [olpDualObj_def]
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ le_max_right _ _))
  refine mem_omegaP_iff.mpr ⟨hp_nn, (le_div_iff₀ hd_pos).mpr ?_⟩
  rw [mul_comm]
  linarith

end JointSelector

/-! ### 2. Geometric Epoch Schedule and Algorithm 3 -/

section GeometricScheduleAndAlg3

/-- Number of geometric epochs `L = ⌈log₂ n⌉` (`Nat.clog 2 n`). -/
def geomEpochCount (n : ℕ) : ℕ := Nat.clog 2 n

theorem geomEpochCount_def (n : ℕ) : geomEpochCount n = Nat.clog 2 n := by rfl

theorem one_le_geomEpochCount {n : ℕ} (hn : 2 ≤ n) : 1 ≤ geomEpochCount n := by
  rw [geomEpochCount_def, Nat.one_le_iff_ne_zero]
  exact Nat.ne_of_gt (Nat.clog_pos (by norm_num) (by omega))

theorem le_two_pow_geomEpochCount (n : ℕ) : n ≤ 2 ^ geomEpochCount n := by
  rw [geomEpochCount_def]; exact Nat.le_pow_clog (by norm_num) n

/-- Geometric epoch ratio `δ = n ^ (1 / L)` with `L = geomEpochCount n`, satisfying `δ ∈ (1, 2]`
and `δ ^ L = n` for `2 ≤ n`. -/
def geomEpochDelta (n : ℕ) : ℝ := (n : ℝ) ^ (1 / (geomEpochCount n : ℝ))

theorem geomEpochDelta_def (n : ℕ) :
    geomEpochDelta n = (n : ℝ) ^ (1 / (geomEpochCount n : ℝ)) := by rfl

theorem one_lt_geomEpochDelta {n : ℕ} (hn : 2 ≤ n) : 1 < geomEpochDelta n := by
  rw [geomEpochDelta_def]
  have hL : (0 : ℝ) < (geomEpochCount n : ℝ) :=
    Nat.cast_pos.mpr (one_le_geomEpochCount hn)
  exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < n)) (by positivity)

theorem geomEpochDelta_le_two {n : ℕ} (hn : 2 ≤ n) : geomEpochDelta n ≤ 2 := by
  rw [geomEpochDelta_def]
  have hL_pos : (0 : ℝ) < (geomEpochCount n : ℝ) :=
    Nat.cast_pos.mpr (one_le_geomEpochCount hn)
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (geomEpochCount n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast le_two_pow_geomEpochCount n
  calc (n : ℝ) ^ (1 / (geomEpochCount n : ℝ))
      ≤ ((2 : ℝ) ^ (geomEpochCount n : ℝ)) ^ (1 / (geomEpochCount n : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (by positivity)
    _ = (2 : ℝ) ^ ((geomEpochCount n : ℝ) * (1 / (geomEpochCount n : ℝ))) :=
        (Real.rpow_mul (by norm_num) _ _).symm
    _ = 2 := by rw [mul_one_div_cancel hL_pos.ne', Real.rpow_one]

theorem geomEpochDelta_pow_geomEpochCount {n : ℕ} (hn : 2 ≤ n) :
    geomEpochDelta n ^ geomEpochCount n = (n : ℝ) := by
  rw [geomEpochDelta_def]
  have hL_pos : (0 : ℝ) < (geomEpochCount n : ℝ) :=
    Nat.cast_pos.mpr (one_le_geomEpochCount hn)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n),
    one_div_mul_cancel hL_pos.ne', Real.rpow_one]

theorem floor_geomEpochDelta_pow_geomEpochCount {n : ℕ} (hn : 2 ≤ n) :
    Nat.floor (geomEpochDelta n ^ geomEpochCount n) = n := by
  rw [geomEpochDelta_pow_geomEpochCount hn, Nat.floor_natCast]

/-- Epoch boundary `t_k = ⌊δ ^ k⌋`. -/
def geomEpochStart (δ : ℝ) (k : ℕ) : ℕ := Nat.floor (δ ^ k)

theorem geomEpochStart_def (δ : ℝ) (k : ℕ) : geomEpochStart δ k = Nat.floor (δ ^ k) := by rfl

theorem geomEpochStart_mono {δ : ℝ} (hδ : 1 ≤ δ) : Monotone (geomEpochStart δ) := fun _ _ hab ↦
  Nat.floor_mono (pow_le_pow_right₀ hδ hab)

theorem geomEpochStart_geomEpochCount {n : ℕ} (hn : 2 ≤ n) :
    geomEpochStart (geomEpochDelta n) (geomEpochCount n) = n :=
  floor_geomEpochDelta_pow_geomEpochCount hn

/-- Largest epoch index `k ∈ {1, ..., max L 1}` with `geomEpochStart δ k ≤ t` (or `0` when
`t < geomEpochStart δ 1`). -/
def geomEpochPrevIndex (n : ℕ) (δ : ℝ) (t : ℕ) : ℕ :=
  ((Finset.Icc 1 (max (geomEpochCount n) 1)).filter fun k ↦ geomEpochStart δ k ≤ t).sup id

theorem geomEpochPrevIndex_def (n : ℕ) (δ : ℝ) (t : ℕ) :
    geomEpochPrevIndex n δ t =
      ((Finset.Icc 1 (max (geomEpochCount n) 1)).filter fun k ↦ geomEpochStart δ k ≤ t).sup id :=
  by rfl

private lemma geomEpochPrevIndex_mem {n t : ℕ} {δ : ℝ} (ht : geomEpochStart δ 1 ≤ t) :
    geomEpochPrevIndex n δ t ∈
      (Finset.Icc 1 (max (geomEpochCount n) 1)).filter fun k ↦ geomEpochStart δ k ≤ t := by
  let S := (Finset.Icc 1 (max (geomEpochCount n) 1)).filter fun k ↦ geomEpochStart δ k ≤ t
  have h1 : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, le_max_right _ _⟩, ht⟩
  have hS : S.Nonempty := ⟨1, h1⟩
  have hle : S.sup id ≤ S.max' hS := Finset.sup_le fun k hk ↦ le_max' S k hk
  have hge : S.max' hS ≤ S.sup id := Finset.le_sup (f := id) (max'_mem S hS)
  rw [geomEpochPrevIndex_def, le_antisymm hle hge]
  exact max'_mem S hS

theorem one_le_geomEpochPrevIndex {n t : ℕ} {δ : ℝ} (ht : geomEpochStart δ 1 ≤ t) :
    1 ≤ geomEpochPrevIndex n δ t :=
  (mem_Icc.mp (mem_filter.mp (geomEpochPrevIndex_mem ht)).1).1

theorem geomEpochPrevIndex_le_geomEpochCount {n t : ℕ} (hn : 2 ≤ n) (δ : ℝ) :
    geomEpochPrevIndex n δ t ≤ geomEpochCount n := by
  rw [geomEpochPrevIndex_def]
  exact Finset.sup_le fun k hk ↦ by
    have := (mem_Icc.mp (mem_filter.mp hk).1).2
    rwa [max_eq_left (one_le_geomEpochCount hn)] at this

theorem geomEpochStart_geomEpochPrevIndex_le {n t : ℕ} {δ : ℝ} (ht : geomEpochStart δ 1 ≤ t) :
    geomEpochStart δ (geomEpochPrevIndex n δ t) ≤ t :=
  (mem_filter.mp (geomEpochPrevIndex_mem ht)).2

theorem lt_geomEpochStart_geomEpochPrevIndex_succ {n t : ℕ} (hn : 2 ≤ n)
    (ht1 : geomEpochStart (geomEpochDelta n) 1 ≤ t) (htn : t < n) :
    t < geomEpochStart (geomEpochDelta n) (geomEpochPrevIndex n (geomEpochDelta n) t + 1) := by
  set k := geomEpochPrevIndex n (geomEpochDelta n) t
  have hk_le : k ≤ geomEpochCount n := geomEpochPrevIndex_le_geomEpochCount hn (geomEpochDelta n)
  have hk_ne : k ≠ geomEpochCount n := by
    intro heq
    have hle : geomEpochStart (geomEpochDelta n) k ≤ t :=
      geomEpochStart_geomEpochPrevIndex_le ht1
    rw [heq, geomEpochStart_geomEpochCount hn] at hle
    omega
  have hk1_mem : k + 1 ∈ Finset.Icc 1 (max (geomEpochCount n) 1) :=
    mem_Icc.mpr ⟨by omega, le_max_of_le_left (by omega)⟩
  by_contra! hle
  have hmem : k + 1 ∈ (Finset.Icc 1 (max (geomEpochCount n) 1)).filter
      fun j ↦ geomEpochStart (geomEpochDelta n) j ≤ t := mem_filter.mpr ⟨hk1_mem, hle⟩
  have hsup : id (k + 1) ≤ geomEpochPrevIndex n (geomEpochDelta n) t := by
    rw [geomEpochPrevIndex_def]; exact Finset.le_sup hmem
  change k + 1 ≤ k at hsup
  omega

/-- Shrinkage multiplier `max (1 - ε √(n / t_k)) 0` for Algorithm 3 (`main.tex` L867). -/
def alg3ShrinkageFactor (ε : ℝ) (n t_k : ℕ) : ℝ :=
  max (1 - ε * Real.sqrt ((n : ℝ) / (t_k : ℝ))) 0

theorem alg3ShrinkageFactor_def (ε : ℝ) (n t_k : ℕ) :
    alg3ShrinkageFactor ε n t_k = max (1 - ε * Real.sqrt ((n : ℝ) / (t_k : ℝ))) 0 := by rfl

theorem alg3ShrinkageFactor_nonneg (ε : ℝ) (n t_k : ℕ) : 0 ≤ alg3ShrinkageFactor ε n t_k :=
  le_max_right _ _

/-- **Algorithm 3 (Conservative Dynamic Learning Algorithm)** dual price rule (`main.tex` L855–891):
returns `0` on the warmup prefix `t < geomEpochStart δ 1` and solves the empirical dual problem at
the epoch start `t_k = geomEpochStart δ (geomEpochPrevIndex n δ t)` with shrunk right-hand side
`d_shrunk = alg3ShrinkageFactor ε n t_k • d` over the full nonnegative orthant `{p | ∀ i, 0 ≤ p i}`
via `olpDualOptSelectorOrthant`.

Note: `main.tex` L867 places `(1 - ε √(n / t_k))` in the primal constraint while L874 omits it in
the dual display; `alg3Price` uses `d_shrunk` faithfully to the primal LP in L867. -/
def alg3Price {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (n : ℕ) (δ : ℝ)
    (t : ℕ) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin m) :=
  if ht : t < geomEpochStart δ 1 then 0
  else
    let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
    let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
    -- Use `d_shrunk` faithful to the primal LP constraint at `main.tex` L867 (omitted at L874).
    let d_shrunk := alg3ShrinkageFactor ε n t_k • d
    olpDualOptSelectorOrthant d_shrunk
      (fun j : Fin t_k ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.1)
      (fun j : Fin t_k ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.2)

/-- Every coordinate of `alg3Price d ε n δ t h` is nonnegative. -/
theorem alg3Price_nonneg {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (n : ℕ) (δ : ℝ)
    (t : ℕ) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) (i : Fin m) :
    0 ≤ alg3Price d ε n δ t h i := by
  by_cases ht : t < geomEpochStart δ 1
  · simp [alg3Price, ht]
  · simp only [alg3Price, ht, ↓reduceDIte]
    exact olpDualOptSelectorOrthant_nonneg _ _ _ i

/-- For `geomEpochStart δ 1 ≤ t` and `∀ i, 0 ≤ d i`, `alg3Price` minimizes the shrunk Algorithm 3
empirical dual LP over the nonnegative orthant `{p | ∀ i, 0 ≤ p i}`. -/
theorem alg3Price_isGlobalMin {m : ℕ} {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i)
    (ε : ℝ) (n : ℕ) (δ : ℝ) {t : ℕ} (ht : geomEpochStart δ 1 ≤ t)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
    let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le ht
    let d_shrunk := alg3ShrinkageFactor ε n t_k • d
    let a_pref : Fin t_k → EuclideanSpace ℝ (Fin m) :=
      fun j ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.1
    let r_pref : Fin t_k → ℝ := fun j ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.2
    olpDualObj d_shrunk a_pref r_pref (alg3Price d ε n δ t h) ≤
      olpDualObj d_shrunk a_pref r_pref p := by
  have hnot : ¬ t < geomEpochStart δ 1 := not_lt.mpr ht
  simp only [alg3Price, hnot, ↓reduceDIte]
  refine olpDualOptSelectorOrthant_isGlobalMin (fun i ↦ ?_) _ _ hp
  simp only [PiLp.smul_apply, smul_eq_mul]
  exact mul_nonneg (alg3ShrinkageFactor_nonneg ε n _) (hd i)

/-- When `0 < d_under`, `0 ≤ rbar`, and (outside warmup) `d_shrunk` is at least `d_under`
coordinatewise and prefix rewards are bounded above by `rbar`, `alg3Price` lies in
`omegaP d_under rbar`. -/
theorem alg3Price_mem_omegaP {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (ε : ℝ) (n : ℕ) (δ : ℝ) (t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ)
    (hd_shrunk : (ht : ¬ t < geomEpochStart δ 1) →
      let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
      ∀ i, d_under ≤ (alg3ShrinkageFactor ε n t_k • d) i)
    (hr : (ht : ¬ t < geomEpochStart δ 1) →
      let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
      let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
      ∀ j : Fin t_k, (h ⟨j.1, j.2.trans_le htk⟩).1.2 ≤ rbar) :
    alg3Price d ε n δ t h ∈ omegaP d_under rbar := by
  by_cases ht : t < geomEpochStart δ 1
  · simp only [alg3Price, ht, ↓reduceDIte]
    exact mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩
  · simp only [alg3Price, ht, ↓reduceDIte]
    exact olpDualOptSelectorOrthant_mem_omegaP hd_pos hrbar (hd_shrunk ht) _ (hr ht)

theorem measurable_alg3Price {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (n : ℕ) (δ : ℝ) (t : ℕ) :
    Measurable (alg3Price d ε n δ t) := by
  by_cases ht : t < geomEpochStart δ 1
  · rw [show alg3Price d ε n δ t = fun _ ↦ 0 from funext fun h ↦ by simp [alg3Price, ht]]
    exact measurable_const
  · set t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
    have htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
    let d_shrunk := alg3ShrinkageFactor ε n t_k • d
    have hmap : Measurable (fun h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
        (d_shrunk,
          (fun j : Fin t_k ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.1,
           fun j : Fin t_k ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.2))) :=
      measurable_const.prodMk
        ((measurable_pi_iff.mpr fun j ↦
          measurable_fst.comp (measurable_fst.comp (measurable_pi_apply _))).prodMk
          (measurable_pi_iff.mpr fun j ↦
            measurable_snd.comp (measurable_fst.comp (measurable_pi_apply _))))
    have heq : alg3Price d ε n δ t =
        (fun z ↦ olpDualOptSelectorOrthant z.1 z.2.1 z.2.2) ∘
          (fun h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
            (d_shrunk,
              (fun j : Fin t_k ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.1,
               fun j : Fin t_k ↦ (h ⟨j.1, j.2.trans_le htk⟩).1.2))) :=
      funext fun h ↦ by simp [alg3Price, ht, t_k, d_shrunk]
    rw [heq]
    exact measurable_olpDualOptSelectorOrthant.comp hmap

/-- **Algorithm 3 (Conservative Dynamic Learning Algorithm)** packaged as a `DualBasedPolicy`. -/
def alg3ConservativePolicy {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (n : ℕ) (δ : ℝ) : DualBasedPolicy m where
  priceRule := alg3Price d ε n δ
  measurable_priceRule := measurable_alg3Price d ε n δ

theorem alg3ConservativePolicy_def {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (n : ℕ) (δ : ℝ) :
    alg3ConservativePolicy d ε n δ =
      { priceRule := alg3Price d ε n δ,
        measurable_priceRule := measurable_alg3Price d ε n δ } := by rfl

@[simp]
theorem alg3ConservativePolicy_priceRule {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (ε : ℝ) (n : ℕ) (δ : ℝ) (t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    (alg3ConservativePolicy d ε n δ).priceRule t h = alg3Price d ε n δ t h := by rfl

theorem alg3ConservativePolicy_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i)
    (ε : ℝ) (δ : ℝ) :
    olpPrimalFeasible a ((n : ℝ) • d)
      (dualPolicyAction a r d (alg3ConservativePolicy d ε n δ)) :=
  dualPolicyAction_feasible a r hd (alg3ConservativePolicy d ε n δ)

private def alg3WarmupZeroActionNat {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (t : ℕ) : ℝ :=
  if ht : t < n then
    if t < geomEpochStart δ 1 then 0
    else
      let h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ := fun j : Fin t ↦
        ((a ⟨j.1, j.2.trans ht⟩, r ⟨j.1, j.2.trans ht⟩),
          alg3WarmupZeroActionNat a r d ε δ j.1)
      let p := alg3Price d ε n δ t h
      let xTilde : ℝ := if ⟪a ⟨t, ht⟩, p⟫_ℝ < r ⟨t, ht⟩ then 1 else 0
      if ∀ i : Fin m, (∑ j : Fin t, a ⟨j.1, j.2.trans ht⟩ i *
          alg3WarmupZeroActionNat a r d ε δ j.1) +
          a ⟨t, ht⟩ i * xTilde ≤ (n : ℝ) * d i then xTilde else 0
  else 0
termination_by t
decreasing_by all_goals exact Fin.isLt _

/-- Literal action sequence for Algorithm 3 (`main.tex` L861, L878–887): sets `x_t = 0`
unconditionally on the warmup prefix `t < geomEpochStart δ 1`, and follows the greedy
feasibility-checked `alg3Price` threshold rule thereafter. -/
def alg3WarmupZeroAction {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (t : Fin n) : ℝ :=
  alg3WarmupZeroActionNat a r d ε δ t.1

theorem alg3WarmupZeroAction_eq_zero_of_lt {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) {t : Fin n}
    (ht : t.1 < geomEpochStart δ 1) :
    alg3WarmupZeroAction a r d ε δ t = 0 := by
  rw [alg3WarmupZeroAction, alg3WarmupZeroActionNat]; simp [t.2, ht]

private lemma alg3WarmupZeroActionNat_zero_or_one {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m))
    (ε δ : ℝ) (t : ℕ) :
    alg3WarmupZeroActionNat a r d ε δ t = 0 ∨
      alg3WarmupZeroActionNat a r d ε δ t = 1 := by
  rw [alg3WarmupZeroActionNat]; dsimp only; split_ifs <;> simp

theorem alg3WarmupZeroAction_zero_or_one {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (t : Fin n) :
    alg3WarmupZeroAction a r d ε δ t = 0 ∨
      alg3WarmupZeroAction a r d ε δ t = 1 :=
  alg3WarmupZeroActionNat_zero_or_one a r d ε δ t.1

theorem alg3WarmupZeroAction_nonneg {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (t : Fin n) :
    0 ≤ alg3WarmupZeroAction a r d ε δ t := by
  rcases alg3WarmupZeroAction_zero_or_one a r d ε δ t with h | h <;> linarith

theorem alg3WarmupZeroAction_le_one {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (ε δ : ℝ) (t : Fin n) :
    alg3WarmupZeroAction a r d ε δ t ≤ 1 := by
  rcases alg3WarmupZeroAction_zero_or_one a r d ε δ t with h | h <;> linarith

private lemma alg3WarmupZeroAction_prefix_sum_le {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, 0 ≤ d i) (ε δ : ℝ) (t : ℕ) (i : Fin m) :
    (∑ j : Fin n, if j.1 < t then
        a j i * alg3WarmupZeroAction a r d ε δ j else 0) ≤ (n : ℝ) * d i := by
  induction t with
  | zero =>
    simpa using mul_nonneg (Nat.cast_nonneg n) (hd i)
  | succ k ih =>
    by_cases hk : k < n
    · have hsplit :
          (∑ j : Fin n, if j.1 < k + 1 then
              a j i * alg3WarmupZeroAction a r d ε δ j else 0) =
            (∑ j : Fin n, if j.1 < k then
              a j i * alg3WarmupZeroAction a r d ε δ j else 0) +
              a ⟨k, hk⟩ i * alg3WarmupZeroAction a r d ε δ ⟨k, hk⟩ := by
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ ⟨k, hk⟩),
          ← Finset.add_sum_erase Finset.univ _ (mem_univ ⟨k, hk⟩)]
        simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
        have hcongr :
            ∑ j ∈ Finset.univ.erase ⟨k, hk⟩,
              (if j.1 < k + 1 then
                a j i * alg3WarmupZeroAction a r d ε δ j else 0) =
            ∑ j ∈ Finset.univ.erase ⟨k, hk⟩,
              (if j.1 < k then
                a j i * alg3WarmupZeroAction a r d ε δ j else 0) :=
          sum_congr rfl fun j hj ↦ by
            have hne : j.1 ≠ k := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
            simp [show j.1 < k + 1 ↔ j.1 < k by omega]
        rw [hcongr]; ring
      have hprefix_eq :
          (∑ j : Fin n, if j.1 < k then
              a j i * alg3WarmupZeroAction a r d ε δ j else 0) =
            ∑ j : Fin k, a ⟨j.1, j.2.trans hk⟩ i *
              alg3WarmupZeroActionNat a r d ε δ j.1 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_bij (fun (j : Fin n) hj ↦ ⟨j.1, (mem_filter.mp hj).2⟩)
          (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, j.2.trans hk⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsplit]
      by_cases hwarm : k < geomEpochStart δ 1
      · rw [alg3WarmupZeroAction_eq_zero_of_lt a r d ε δ hwarm, mul_zero, add_zero]
        exact ih
      · rw [alg3WarmupZeroAction]; conv_lhs => rw [alg3WarmupZeroActionNat]
        simp only [hk, ↓reduceDIte, hwarm, ↓reduceIte]
        split_ifs with h1 h2 <;> first
          | simpa using ih
          | (rw [hprefix_eq]; exact h2 i)
    · have hcongr :
          (∑ j : Fin n, if j.1 < k + 1 then
              a j i * alg3WarmupZeroAction a r d ε δ j else 0) =
            (∑ j : Fin n, if j.1 < k then
              a j i * alg3WarmupZeroAction a r d ε δ j else 0) :=
        sum_congr rfl fun j _ ↦ by simp [show j.1 < k + 1 ↔ j.1 < k by omega]
      rw [hcongr]; exact ih

theorem alg3WarmupZeroAction_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i)
    (ε δ : ℝ) :
    olpPrimalFeasible a ((n : ℝ) • d) (alg3WarmupZeroAction a r d ε δ) := by
  rw [olpPrimalFeasible_iff]
  refine ⟨fun i ↦ ?_,
    fun j ↦ ⟨alg3WarmupZeroAction_nonneg a r d ε δ j,
      alg3WarmupZeroAction_le_one a r d ε δ j⟩⟩
  have hle := alg3WarmupZeroAction_prefix_sum_le a r hd ε δ n i
  rw [PiLp.smul_apply, smul_eq_mul]
  rwa [show (∑ j : Fin n, a j i * alg3WarmupZeroAction a r d ε δ j) =
      ∑ j : Fin n, if j.1 < n then
        a j i * alg3WarmupZeroAction a r d ε δ j else 0 from
    sum_congr rfl fun j _ ↦ by simp [j.2]]

end GeometricScheduleAndAlg3

/-! ### 3. Algorithm 4: Action-History-Dependent Learning Algorithm -/

section Alg4History

/-- Remaining capacity vector `b_t = n • d - ∑_{j < t} x_j • a_j` computed from prefix
history `h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ` (`main.tex` L955, L968). -/
def alg4Leftover {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin m) :=
  (n : ℝ) • d - ∑ j : Fin t, (h j).2 • (h j).1.1

theorem alg4Leftover_def {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    alg4Leftover d n t h = (n : ℝ) • d - ∑ j : Fin t, (h j).2 • (h j).1.1 := by rfl

theorem measurable_alg4Leftover {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n t : ℕ) :
    Measurable (alg4Leftover d n t) := by
  rw [show alg4Leftover d n t = fun h ↦ (n : ℝ) • d - ∑ j : Fin t, (h j).2 • (h j).1.1 from
    funext fun h ↦ alg4Leftover_def d n t h]
  have hj : ∀ j : Fin t,
      Measurable (fun h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦ h j) :=
    measurable_pi_apply
  exact measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_snd.comp (hj j)).smul (measurable_fst.comp (measurable_fst.comp (hj j))))

/-- **Algorithm 4 (Action-History-Dependent Learning Algorithm)** price rule (`main.tex` L951–987):
returns `p_1 = 0` at `t = 0`, and for `0 < t` minimizes the remaining-budget empirical dual
objective with scaled right-hand side `d_rem = (1 / (n - t)) • b_t` (for `t < n`, else `0`)
over the full nonnegative orthant `{p | ∀ i, 0 ≤ p i}` via `olpDualOptSelectorOrthant`. -/
def alg4Price {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin m) :=
  if _ht : 0 < t then
    let b_t := alg4Leftover d n t h
    let d_rem := if t < n then (1 / ((n - t : ℕ) : ℝ)) • b_t else 0
    olpDualOptSelectorOrthant d_rem
      (fun j : Fin t ↦ (h j).1.1) (fun j : Fin t ↦ (h j).1.2)
  else 0

@[simp]
theorem alg4Price_zero {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ)
    (h : Fin 0 → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    alg4Price d n 0 h = 0 := by simp [alg4Price]

/-- Every coordinate of `alg4Price d n t h` is nonnegative. -/
theorem alg4Price_nonneg {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) (i : Fin m) :
    0 ≤ alg4Price d n t h i := by
  by_cases ht : 0 < t
  · simp only [alg4Price, ht, ↓reduceDIte]
    exact olpDualOptSelectorOrthant_nonneg _ _ _ i
  · simp [alg4Price, ht]

/-- For `0 < t` with nonnegative leftover capacity `b_t`, `alg4Price` minimizes the Algorithm 4
remaining-budget empirical dual LP over the nonnegative orthant `{p | ∀ i, 0 ≤ p i}`. -/
theorem alg4Price_isGlobalMin {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ) {t : ℕ}
    (ht : 0 < t) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ)
    (hrem : t < n → ∀ i, 0 ≤ alg4Leftover d n t h i)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    let b_t := alg4Leftover d n t h
    let d_rem := if t < n then (1 / ((n - t : ℕ) : ℝ)) • b_t else 0
    let a_pref : Fin t → EuclideanSpace ℝ (Fin m) := fun j ↦ (h j).1.1
    let r_pref : Fin t → ℝ := fun j ↦ (h j).1.2
    olpDualObj d_rem a_pref r_pref (alg4Price d n t h) ≤
      olpDualObj d_rem a_pref r_pref p := by
  simp only [alg4Price, ht, ↓reduceDIte]
  refine olpDualOptSelectorOrthant_isGlobalMin (fun i ↦ ?_) _ _ hp
  dsimp only
  split_ifs with htn
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hrem htn i)
  · simp

/-- When `0 < d_under`, `0 ≤ rbar`, and (for `0 < t`) the remaining-budget rate `d_rem` is at
least `d_under` coordinatewise and prefix rewards are bounded above by `rbar`, `alg4Price` lies
in `omegaP d_under rbar`. -/
theorem alg4Price_mem_omegaP {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (n t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ)
    (hd_rem : (ht : 0 < t) →
      let b_t := alg4Leftover d n t h
      let d_rem := if t < n then (1 / ((n - t : ℕ) : ℝ)) • b_t else 0
      ∀ i, d_under ≤ d_rem i)
    (hr : 0 < t → ∀ j : Fin t, (h j).1.2 ≤ rbar) :
    alg4Price d n t h ∈ omegaP d_under rbar := by
  by_cases ht : 0 < t
  · simp only [alg4Price, ht, ↓reduceDIte]
    exact olpDualOptSelectorOrthant_mem_omegaP hd_pos hrbar (hd_rem ht) _ (hr ht)
  · simp only [alg4Price, ht, ↓reduceDIte]
    exact mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩

theorem measurable_alg4Price {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (n t : ℕ) : Measurable (alg4Price d n t) := by
  by_cases ht : 0 < t
  · let bFn := alg4Leftover d n t
    let dFn : (Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin m) :=
      if t < n then fun h ↦ (1 / ((n - t : ℕ) : ℝ)) • bFn h else fun _ ↦ 0
    have hd_meas : Measurable dFn := by
      dsimp only [dFn]; split_ifs
      · exact (measurable_alg4Leftover d n t).const_smul (1 / ((n - t : ℕ) : ℝ))
      · exact measurable_const
    have hmap : Measurable (fun h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
        (dFn h, (fun j : Fin t ↦ (h j).1.1, fun j : Fin t ↦ (h j).1.2))) :=
      hd_meas.prodMk
        ((measurable_pi_iff.mpr fun j ↦
          measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
          (measurable_pi_iff.mpr fun j ↦
            measurable_snd.comp (measurable_fst.comp (measurable_pi_apply j))))
    have heq : alg4Price d n t =
        (fun z ↦ olpDualOptSelectorOrthant z.1 z.2.1 z.2.2) ∘
          (fun h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ ↦
            (dFn h, (fun j : Fin t ↦ (h j).1.1, fun j : Fin t ↦ (h j).1.2))) :=
      funext fun h ↦ by
        simp only [alg4Price, ht, ↓reduceDIte, Function.comp_apply, dFn, bFn]
        split_ifs <;> rfl
    rw [heq]
    exact measurable_olpDualOptSelectorOrthant.comp hmap
  · rw [show alg4Price d n t = fun _ ↦ 0 from
      funext fun h ↦ by simp [alg4Price, ht]]
    exact measurable_const

/-- **Algorithm 4 (Action-History-Dependent Learning Algorithm)** as a `DualBasedPolicy`. -/
def alg4HistoryPolicy {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    DualBasedPolicy m where
  priceRule := alg4Price d n
  measurable_priceRule := measurable_alg4Price d n

theorem alg4HistoryPolicy_def {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ) :
    alg4HistoryPolicy d n =
      { priceRule := alg4Price d n,
        measurable_priceRule := measurable_alg4Price d n } := by rfl

@[simp]
theorem alg4HistoryPolicy_priceRule {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (n t : ℕ) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    (alg4HistoryPolicy d n).priceRule t h = alg4Price d n t h := by rfl

theorem alg4HistoryPolicy_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) :
    olpPrimalFeasible a ((n : ℝ) • d)
      (dualPolicyAction a r d (alg4HistoryPolicy d n)) :=
  dualPolicyAction_feasible a r hd (alg4HistoryPolicy d n)

private lemma piLp_sum_apply_ap {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-- Exact consistency of the history-computed remaining resource `alg4Leftover` with
`dualPolicyLeftover` at every step `t ≤ n`. -/
theorem alg4HistoryPolicy_rem_eq_leftover {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) {t : ℕ} (ht : t ≤ n) :
    alg4Leftover d n t (fun j : Fin t ↦
        ((a ⟨j.1, j.2.trans_le ht⟩, r ⟨j.1, j.2.trans_le ht⟩),
          dualPolicyAction a r d (alg4HistoryPolicy d n) ⟨j.1, j.2.trans_le ht⟩)) =
      dualPolicyLeftover a r d (alg4HistoryPolicy d n) t := by
  ext i
  rw [alg4Leftover_def, dualPolicyLeftover_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply_ap]
  congr 1
  rw [show (∑ j : Fin n, (if j.1 < t then
        dualPolicyAction a r d (alg4HistoryPolicy d n) j • a j else 0) i) =
      ∑ j : Fin n, if j.1 < t then
        dualPolicyAction a r d (alg4HistoryPolicy d n) j * a j i else 0 from
    sum_congr rfl fun j _ ↦ by split_ifs <;> simp [PiLp.smul_apply, smul_eq_mul]]
  rw [← Finset.sum_filter]
  exact Finset.sum_bij (fun (j : Fin t) _ ↦ ⟨j.1, j.2.trans_le ht⟩)
    (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j hj ↦ ⟨⟨j.1, (mem_filter.mp hj).2⟩, mem_univ _, Fin.ext rfl⟩)
    (fun j _ ↦ by simp)

end Alg4History

/-! ### 4. Algorithm 5: Trend-Adaptive Action-History-Dependent Learning Algorithm -/

section Alg5TrendAdaptive

/-- Closed-form ordinary least squares slope and intercept `(α, b)` fitting `(j + 1, r j)` over
`j : Fin n₀` (`main.tex` L1086). Falls back to `α = 0, b = yBar` when `denom = 0`. -/
def olsSlopeIntercept (n₀ : ℕ) (r : Fin n₀ → ℝ) : ℝ × ℝ :=
  let x : Fin n₀ → ℝ := fun j ↦ (j.1 : ℝ) + 1
  let xBar : ℝ := (∑ j : Fin n₀, x j) / (n₀ : ℝ)
  let yBar : ℝ := (∑ j : Fin n₀, r j) / (n₀ : ℝ)
  let denom : ℝ := ∑ j : Fin n₀, (x j - xBar) ^ 2
  let α : ℝ := if denom = 0 then 0 else (∑ j : Fin n₀, (x j - xBar) * (r j - yBar)) / denom
  let b : ℝ := yBar - α * xBar
  (α, b)

theorem olsSlopeIntercept_def (n₀ : ℕ) (r : Fin n₀ → ℝ) :
    olsSlopeIntercept n₀ r =
      let x : Fin n₀ → ℝ := fun j ↦ (j.1 : ℝ) + 1
      let xBar : ℝ := (∑ j : Fin n₀, x j) / (n₀ : ℝ)
      let yBar : ℝ := (∑ j : Fin n₀, r j) / (n₀ : ℝ)
      let denom : ℝ := ∑ j : Fin n₀, (x j - xBar) ^ 2
      let α : ℝ := if denom = 0 then 0 else (∑ j : Fin n₀, (x j - xBar) * (r j - yBar)) / denom
      (α, yBar - α * xBar) := by rfl

theorem measurable_olsSlopeIntercept (n₀ : ℕ) : Measurable (olsSlopeIntercept n₀) := by
  let x : Fin n₀ → ℝ := fun j ↦ (j.1 : ℝ) + 1
  let xBar : ℝ := (∑ j : Fin n₀, x j) / (n₀ : ℝ)
  let denom : ℝ := ∑ j : Fin n₀, (x j - xBar) ^ 2
  let yBarFn : (Fin n₀ → ℝ) → ℝ := fun r ↦ (∑ j : Fin n₀, r j) / (n₀ : ℝ)
  have hyBar : Measurable yBarFn :=
    (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j).div_const _
  let αFn : (Fin n₀ → ℝ) → ℝ := fun r ↦
    if denom = 0 then 0 else (∑ j : Fin n₀, (x j - xBar) * (r j - yBarFn r)) / denom
  have hα : Measurable αFn := by
    dsimp only [αFn]; split_ifs
    · exact measurable_const
    · exact (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul ((measurable_pi_apply j).sub hyBar)).div_const _
  have hb : Measurable (fun r ↦ yBarFn r - αFn r * xBar) :=
    hyBar.sub (hα.mul measurable_const)
  rw [show olsSlopeIntercept n₀ = fun r ↦ (αFn r, yBarFn r - αFn r * xBar) from
    funext fun r ↦ olsSlopeIntercept_def n₀ r]
  exact hα.prodMk hb

theorem olsSlopeIntercept_affine {n₀ : ℕ} (hn₀ : 2 ≤ n₀) (α₀ b₀ : ℝ) :
    olsSlopeIntercept n₀ (fun j : Fin n₀ ↦ α₀ * ((j.1 : ℝ) + 1) + b₀) = (α₀, b₀) := by
  rw [olsSlopeIntercept_def]
  dsimp only
  let x : Fin n₀ → ℝ := fun j ↦ (j.1 : ℝ) + 1
  let xBar : ℝ := (∑ j : Fin n₀, x j) / (n₀ : ℝ)
  have hn_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hyBar : (∑ j : Fin n₀, (α₀ * x j + b₀)) / (n₀ : ℝ) = α₀ * xBar + b₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, add_div, mul_div_assoc,
      mul_div_cancel_left₀ _ hn_pos.ne']
  have hdenom_pos : 0 < ∑ j : Fin n₀, (x j - xBar) ^ 2 := by
    let j0 : Fin n₀ := ⟨0, by omega⟩
    let j1 : Fin n₀ := ⟨1, by omega⟩
    have hj_ne : j0 ≠ j1 := fun h ↦ by simpa [j0, j1] using congrArg Fin.val h
    have hsum2 : (x j0 - xBar) ^ 2 + (x j1 - xBar) ^ 2 ≤ ∑ j : Fin n₀, (x j - xBar) ^ 2 := by
      have hsub : {j0, j1} ⊆ (Finset.univ : Finset (Fin n₀)) := Finset.subset_univ _
      have hle : ∑ j ∈ ({j0, j1} : Finset (Fin n₀)), (x j - xBar) ^ 2 ≤
          ∑ j : Fin n₀, (x j - xBar) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
      rwa [Finset.sum_pair hj_ne] at hle
    have hpos2 : 0 < (x j0 - xBar) ^ 2 + (x j1 - xBar) ^ 2 := by
      have hdiff : x j1 - x j0 = 1 := by simp [x, j0, j1]
      nlinarith [sq_nonneg ((x j0 - xBar) + (x j1 - xBar)),
        sq_nonneg ((x j1 - xBar) - (x j0 - xBar))]
    linarith
  have hnum : ∑ j : Fin n₀, (x j - xBar) * (α₀ * x j + b₀ - (α₀ * xBar + b₀)) =
      α₀ * ∑ j : Fin n₀, (x j - xBar) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hyBar, ite_eq_right_iff.mpr fun h ↦ absurd h hdenom_pos.ne', hnum,
    mul_div_cancel_right₀ _ hdenom_pos.ne']
  exact Prod.ext rfl (by ring)

/-- Completed horizon sequence of `(a_j, r_j)` for Algorithm 5 (`main.tex` L1086–1089): retains
observed `(a_pref j, r_pref j)` for `j < t_k` and fills `t_k ≤ j < n` with the empirical mean
resource vector and OLS linear trend extrapolation `((j + 1) * α + b)`. -/
def alg5CompletedSeq {m : ℕ} (n t_k : ℕ) (a_pref : Fin t_k → EuclideanSpace ℝ (Fin m))
    (r_pref : Fin t_k → ℝ) : Fin n → EuclideanSpace ℝ (Fin m) × ℝ :=
  let ab := olsSlopeIntercept t_k r_pref
  let aMean : EuclideanSpace ℝ (Fin m) := (1 / (t_k : ℝ)) • ∑ s : Fin t_k, a_pref s
  fun j : Fin n ↦
    if hj : j.1 < t_k then (a_pref ⟨j.1, hj⟩, r_pref ⟨j.1, hj⟩)
    else (aMean, ((j.1 : ℝ) + 1) * ab.1 + ab.2)

theorem alg5CompletedSeq_def {m : ℕ} (n t_k : ℕ)
    (a_pref : Fin t_k → EuclideanSpace ℝ (Fin m)) (r_pref : Fin t_k → ℝ) :
    alg5CompletedSeq n t_k a_pref r_pref =
      let ab := olsSlopeIntercept t_k r_pref
      let aMean : EuclideanSpace ℝ (Fin m) := (1 / (t_k : ℝ)) • ∑ s : Fin t_k, a_pref s
      fun j : Fin n ↦
        if hj : j.1 < t_k then (a_pref ⟨j.1, hj⟩, r_pref ⟨j.1, hj⟩)
        else (aMean, ((j.1 : ℝ) + 1) * ab.1 + ab.2) := by rfl

theorem measurable_alg5CompletedSeq {m : ℕ} (n t_k : ℕ) :
    Measurable (fun z : (Fin t_k → EuclideanSpace ℝ (Fin m)) × (Fin t_k → ℝ) ↦
      alg5CompletedSeq n t_k z.1 z.2) := by
  refine measurable_pi_iff.mpr fun j : Fin n ↦ ?_
  by_cases hj : j.1 < t_k
  · simp only [alg5CompletedSeq_def, hj, ↓reduceDIte]
    exact ((measurable_pi_apply (⟨j.1, hj⟩ : Fin t_k)).comp measurable_fst).prodMk
      ((measurable_pi_apply (⟨j.1, hj⟩ : Fin t_k)).comp measurable_snd)
  · simp only [alg5CompletedSeq_def, hj, ↓reduceDIte]
    have hab : Measurable (fun z : (Fin t_k → EuclideanSpace ℝ (Fin m)) × (Fin t_k → ℝ) ↦
        olsSlopeIntercept t_k z.2) := (measurable_olsSlopeIntercept t_k).comp measurable_snd
    have haM : Measurable (fun z : (Fin t_k → EuclideanSpace ℝ (Fin m)) × (Fin t_k → ℝ) ↦
        (1 / (t_k : ℝ)) • ∑ s : Fin t_k, z.1 s) :=
      (Finset.measurable_sum Finset.univ fun s _ ↦
        (measurable_pi_apply s).comp measurable_fst).const_smul (1 / (t_k : ℝ))
    exact haM.prodMk ((measurable_const.mul (measurable_fst.comp hab)).add
      (measurable_snd.comp hab))

/-- **Algorithm 5 (Trend-Adaptive Action-History-Dependent Learning Algorithm)** price rule
(`main.tex` L1077–1119): returns `0` during warmup `t < geomEpochStart δ 1`, and at epoch start
`t_k = geomEpochStart δ (geomEpochPrevIndex n δ t)` extrapolates `(a, r)` over the remaining
horizon `Fin (n - t_k)` via `alg5CompletedSeq` and solves the scaled dual LP over the full
nonnegative orthant `{p | ∀ i, 0 ≤ p i}` via `olpDualOptSelectorOrthant`.

Note: `main.tex` L1094 sums from `j = t_k` to `n` and L1096 copies `j = 1, ..., t_k`; `alg5Price`
optimizes over the remaining `n - t_k` future steps `j ∈ {t_k, ..., n - 1}` with remaining budget
`b_{t_k}`, scaled by `1 / (n - t_k)` so its argmin matches `olpDualOptSelectorOrthant`. -/
def alg5Price {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ) (δ : ℝ)
    (t : ℕ) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) : EuclideanSpace ℝ (Fin m) :=
  if ht : t < geomEpochStart δ 1 then 0
  else
    let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
    let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
    let a_pref : Fin t_k → EuclideanSpace ℝ (Fin m) :=
      fun j ↦ (h ⟨j.val, j.isLt.trans_le htk⟩).fst.fst
    let r_pref : Fin t_k → ℝ := fun j ↦ (h ⟨j.val, j.isLt.trans_le htk⟩).fst.snd
    let completed := alg5CompletedSeq n t_k a_pref r_pref
    let b_rem := alg4Leftover d n t_k fun j : Fin t_k ↦ h ⟨j.val, j.isLt.trans_le htk⟩
    let d_rem := if t_k < n then (1 / ((n - t_k : ℕ) : ℝ)) • b_rem else 0
    let a_future : Fin (n - t_k) → EuclideanSpace ℝ (Fin m) :=
      fun s ↦ (completed ⟨t_k + s.val, by omega⟩).fst
    let r_future : Fin (n - t_k) → ℝ := fun s ↦ (completed ⟨t_k + s.val, by omega⟩).snd
    olpDualOptSelectorOrthant d_rem a_future r_future

/-- Every coordinate of `alg5Price d n δ t h` is nonnegative. -/
theorem alg5Price_nonneg {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ) (δ : ℝ) (t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) (i : Fin m) :
    0 ≤ alg5Price d n δ t h i := by
  by_cases ht : t < geomEpochStart δ 1
  · simp [alg5Price, ht]
  · simp only [alg5Price, ht, ↓reduceDIte]
    exact olpDualOptSelectorOrthant_nonneg _ _ _ i

/-- When `0 < d_under`, `0 ≤ rbar`, and (outside the warmup prefix `t < geomEpochStart δ 1`)
the scaled remaining budget `d_rem` is at least `d_under` coordinatewise and extrapolated future
rewards are bounded above by `rbar`, `alg5Price d n δ t h` lies in `omegaP d_under rbar`. -/
theorem alg5Price_mem_omegaP {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hrbar : 0 ≤ rbar) (n : ℕ) (δ : ℝ) (t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ)
    (hd_rem : (ht : ¬ t < geomEpochStart δ 1) →
      let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
      let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
      let b_rem := alg4Leftover d n t_k fun j : Fin t_k ↦ h ⟨j.val, j.isLt.trans_le htk⟩
      let d_rem := if t_k < n then (1 / ((n - t_k : ℕ) : ℝ)) • b_rem else 0
      ∀ i, d_under ≤ d_rem i)
    (hr_fut : (ht : ¬ t < geomEpochStart δ 1) →
      let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
      let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
      let completed := alg5CompletedSeq n t_k
        (fun j ↦ (h ⟨j.val, j.isLt.trans_le htk⟩).fst.fst)
        (fun j ↦ (h ⟨j.val, j.isLt.trans_le htk⟩).fst.snd)
      ∀ s : Fin (n - t_k), (completed ⟨t_k + s.val, by omega⟩).snd ≤ rbar) :
    alg5Price d n δ t h ∈ omegaP d_under rbar := by
  by_cases ht : t < geomEpochStart δ 1
  · simp only [alg5Price, ht, ↓reduceDIte]
    exact mem_omegaP_iff.mpr ⟨fun _ ↦ le_rfl, by simpa using div_nonneg hrbar hd_pos.le⟩
  · simp only [alg5Price, ht, ↓reduceDIte]
    exact olpDualOptSelectorOrthant_mem_omegaP hd_pos hrbar (hd_rem ht) _ (hr_fut ht)

/-- For `geomEpochStart δ 1 ≤ t` with nonnegative leftover capacity `b_{t_k}`, `alg5Price` minimizes
the Algorithm 5 empirical dual LP over the nonnegative orthant `{p | ∀ i, 0 ≤ p i}`. -/
theorem alg5Price_isGlobalMin {m : ℕ} (d : EuclideanSpace ℝ (Fin m)) (n : ℕ) (δ : ℝ) {t : ℕ}
    (ht : geomEpochStart δ 1 ≤ t) (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ)
    (hrem : let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
      let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le ht
      t_k < n →
        ∀ i, 0 ≤ alg4Leftover d n t_k (fun j : Fin t_k ↦ h ⟨j.val, j.isLt.trans_le htk⟩) i)
    {p : EuclideanSpace ℝ (Fin m)} (hp : ∀ i, 0 ≤ p i) :
    let t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
    let htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le ht
    let completed := alg5CompletedSeq n t_k
      (fun j ↦ (h ⟨j.val, j.isLt.trans_le htk⟩).fst.fst)
      (fun j ↦ (h ⟨j.val, j.isLt.trans_le htk⟩).fst.snd)
    let b_rem := alg4Leftover d n t_k fun j : Fin t_k ↦ h ⟨j.val, j.isLt.trans_le htk⟩
    let d_rem := if t_k < n then (1 / ((n - t_k : ℕ) : ℝ)) • b_rem else 0
    let a_future : Fin (n - t_k) → EuclideanSpace ℝ (Fin m) :=
      fun s ↦ (completed ⟨t_k + s.val, by omega⟩).fst
    let r_future : Fin (n - t_k) → ℝ := fun s ↦ (completed ⟨t_k + s.val, by omega⟩).snd
    olpDualObj d_rem a_future r_future (alg5Price d n δ t h) ≤
      olpDualObj d_rem a_future r_future p := by
  have hnot : ¬ t < geomEpochStart δ 1 := not_lt.mpr ht
  simp only [alg5Price, hnot, ↓reduceDIte]
  refine olpDualOptSelectorOrthant_isGlobalMin (fun i ↦ ?_) _ _ hp
  dsimp only
  split_ifs with htn
  · simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) (hrem htn i)
  · simp

/-- Borel measurability of the Algorithm 5 price rule `alg5Price d n δ t` in the history `h`. -/
theorem measurable_alg5Price {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (δ : ℝ) (t : ℕ) : Measurable (alg5Price d n δ t) := by
  by_cases ht : t < geomEpochStart δ 1
  · rw [show alg5Price d n δ t = fun _ ↦ 0 from funext fun h ↦ by simp [alg5Price, ht]]
    exact measurable_const
  · set t_k := geomEpochStart δ (geomEpochPrevIndex n δ t)
    have htk : t_k ≤ t := geomEpochStart_geomEpochPrevIndex_le (not_lt.mp ht)
    let prefFn : (Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) →
        Fin t_k → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ :=
      fun h j ↦ h ⟨j.1, j.2.trans_le htk⟩
    have hpref : Measurable prefFn := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
    let dFn : (Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin m) :=
      if t_k < n then fun h ↦ (1 / ((n - t_k : ℕ) : ℝ)) • alg4Leftover d n t_k (prefFn h)
      else fun _ ↦ 0
    have hd_meas : Measurable dFn := by
      dsimp only [dFn]; split_ifs
      · exact ((measurable_alg4Leftover d n t_k).comp hpref).const_smul
          (1 / ((n - t_k : ℕ) : ℝ))
      · exact measurable_const
    let compFn : (Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) →
        Fin n → EuclideanSpace ℝ (Fin m) × ℝ := fun h ↦
      alg5CompletedSeq n t_k (fun j ↦ (prefFn h j).1.1) (fun j ↦ (prefFn h j).1.2)
    have hcomp : Measurable compFn := (measurable_alg5CompletedSeq n t_k).comp
      ((measurable_pi_iff.mpr fun j ↦
        measurable_fst.comp (measurable_fst.comp (measurable_pi_apply j))).prodMk
        (measurable_pi_iff.mpr fun j ↦
          measurable_snd.comp (measurable_fst.comp (measurable_pi_apply j))) |>.comp hpref)
    have ha_fut : Measurable (fun h ↦ fun s : Fin (n - t_k) ↦
        (compFn h ⟨t_k + s.1, by omega⟩).1) :=
      measurable_pi_iff.mpr fun s ↦ measurable_fst.comp ((measurable_pi_apply _).comp hcomp)
    have hr_fut : Measurable (fun h ↦ fun s : Fin (n - t_k) ↦
        (compFn h ⟨t_k + s.1, by omega⟩).2) :=
      measurable_pi_iff.mpr fun s ↦ measurable_snd.comp ((measurable_pi_apply _).comp hcomp)
    have heq : alg5Price d n δ t =
        (fun z ↦ olpDualOptSelectorOrthant z.1 z.2.1 z.2.2) ∘
          (fun h ↦ (dFn h,
            (fun s : Fin (n - t_k) ↦ (compFn h ⟨t_k + s.1, by omega⟩).1,
             fun s : Fin (n - t_k) ↦ (compFn h ⟨t_k + s.1, by omega⟩).2))) :=
      funext fun h ↦ by
        simp only [alg5Price, ht, ↓reduceDIte, Function.comp_apply, dFn, compFn, prefFn, t_k]
        split_ifs <;> rfl
    rw [heq]
    exact measurable_olpDualOptSelectorOrthant.comp
      (hd_meas.prodMk (ha_fut.prodMk hr_fut))

/-- **Algorithm 5 (Trend-Adaptive Action-History-Dependent Learning Algorithm)** packaged as a
`DualBasedPolicy`. -/
def alg5TrendAdaptivePolicy {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (δ : ℝ) : DualBasedPolicy m where
  priceRule := alg5Price d n δ
  measurable_priceRule := measurable_alg5Price d n δ

/-- Defining equation for `alg5TrendAdaptivePolicy`. -/
theorem alg5TrendAdaptivePolicy_def {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (δ : ℝ) :
    alg5TrendAdaptivePolicy d n δ =
      { priceRule := alg5Price d n δ,
        measurable_priceRule := measurable_alg5Price d n δ } := by rfl

/-- Price rule projection for `alg5TrendAdaptivePolicy`. -/
@[simp]
theorem alg5TrendAdaptivePolicy_priceRule {m : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (n : ℕ) (δ : ℝ) (t : ℕ)
    (h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) :
    (alg5TrendAdaptivePolicy d n δ).priceRule t h = alg5Price d n δ t h := by rfl

/-- Primal feasibility of Algorithm 5 for any nonnegative resource capacity vector `d`. -/
theorem alg5TrendAdaptivePolicy_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (δ : ℝ) :
    olpPrimalFeasible a ((n : ℝ) • d)
      (dualPolicyAction a r d (alg5TrendAdaptivePolicy d n δ)) :=
  dualPolicyAction_feasible a r hd (alg5TrendAdaptivePolicy d n δ)

private def alg5WarmupZeroActionNat {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) (t : ℕ) : ℝ :=
  if ht : t < n then
    if t < geomEpochStart δ 1 then 0
    else
      let h : Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ := fun j : Fin t ↦
        ((a ⟨j.1, j.2.trans ht⟩, r ⟨j.1, j.2.trans ht⟩),
          alg5WarmupZeroActionNat a r d δ j.1)
      let p := alg5Price d n δ t h
      let xTilde : ℝ := if ⟪a ⟨t, ht⟩, p⟫_ℝ < r ⟨t, ht⟩ then 1 else 0
      if ∀ i : Fin m, (∑ j : Fin t, a ⟨j.1, j.2.trans ht⟩ i *
          alg5WarmupZeroActionNat a r d δ j.1) +
          a ⟨t, ht⟩ i * xTilde ≤ (n : ℝ) * d i then xTilde else 0
  else 0
termination_by t
decreasing_by all_goals exact Fin.isLt _

/-- Literal action sequence for Algorithm 5 (`main.tex` L1083, L1106–1116): sets `x_t = 0`
unconditionally on the warmup prefix `t < geomEpochStart δ 1`, and follows the greedy
feasibility-checked `alg5Price` threshold rule thereafter. -/
def alg5WarmupZeroAction {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) (t : Fin n) : ℝ :=
  alg5WarmupZeroActionNat a r d δ t.1

theorem alg5WarmupZeroAction_eq_zero_of_lt {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) {t : Fin n}
    (ht : t.1 < geomEpochStart δ 1) :
    alg5WarmupZeroAction a r d δ t = 0 := by
  rw [alg5WarmupZeroAction, alg5WarmupZeroActionNat]; simp [t.2, ht]

private lemma alg5WarmupZeroActionNat_zero_or_one {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (t : ℕ) :
    alg5WarmupZeroActionNat a r d δ t = 0 ∨ alg5WarmupZeroActionNat a r d δ t = 1 := by
  rw [alg5WarmupZeroActionNat]; dsimp only; split_ifs <;> simp

theorem alg5WarmupZeroAction_zero_or_one {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) (t : Fin n) :
    alg5WarmupZeroAction a r d δ t = 0 ∨ alg5WarmupZeroAction a r d δ t = 1 :=
  alg5WarmupZeroActionNat_zero_or_one a r d δ t.1

theorem alg5WarmupZeroAction_nonneg {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) (t : Fin n) :
    0 ≤ alg5WarmupZeroAction a r d δ t := by
  rcases alg5WarmupZeroAction_zero_or_one a r d δ t with h | h <;> linarith

theorem alg5WarmupZeroAction_le_one {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) (t : Fin n) :
    alg5WarmupZeroAction a r d δ t ≤ 1 := by
  rcases alg5WarmupZeroAction_zero_or_one a r d δ t with h | h <;> linarith

private lemma alg5WarmupZeroAction_prefix_sum_le {m n : ℕ}
    (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)}
    (hd : ∀ i, 0 ≤ d i) (δ : ℝ) (t : ℕ) (i : Fin m) :
    (∑ j : Fin n, if j.1 < t then a j i * alg5WarmupZeroAction a r d δ j else 0) ≤
      (n : ℝ) * d i := by
  induction t with
  | zero => simpa using mul_nonneg (Nat.cast_nonneg n) (hd i)
  | succ k ih =>
    by_cases hk : k < n
    · have hsplit :
          (∑ j : Fin n, if j.1 < k + 1 then
              a j i * alg5WarmupZeroAction a r d δ j else 0) =
            (∑ j : Fin n, if j.1 < k then
              a j i * alg5WarmupZeroAction a r d δ j else 0) +
              a ⟨k, hk⟩ i * alg5WarmupZeroAction a r d δ ⟨k, hk⟩ := by
        rw [← Finset.add_sum_erase Finset.univ _ (mem_univ ⟨k, hk⟩),
          ← Finset.add_sum_erase Finset.univ _ (mem_univ ⟨k, hk⟩)]
        simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
        have hcongr :
            ∑ j ∈ Finset.univ.erase ⟨k, hk⟩,
              (if j.1 < k + 1 then a j i * alg5WarmupZeroAction a r d δ j else 0) =
            ∑ j ∈ Finset.univ.erase ⟨k, hk⟩,
              (if j.1 < k then a j i * alg5WarmupZeroAction a r d δ j else 0) :=
          sum_congr rfl fun j hj ↦ by
            have hne : j.1 ≠ k := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
            simp [show j.1 < k + 1 ↔ j.1 < k by omega]
        rw [hcongr]; ring
      have hprefix_eq :
          (∑ j : Fin n, if j.1 < k then a j i * alg5WarmupZeroAction a r d δ j else 0) =
            ∑ j : Fin k, a ⟨j.1, j.2.trans hk⟩ i *
              alg5WarmupZeroActionNat a r d δ j.1 := by
        rw [← Finset.sum_filter]
        exact Finset.sum_bij (fun (j : Fin n) hj ↦ ⟨j.1, (mem_filter.mp hj).2⟩)
          (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun j _ ↦ ⟨⟨j.1, j.2.trans hk⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsplit]
      by_cases hwarm : k < geomEpochStart δ 1
      · rw [alg5WarmupZeroAction_eq_zero_of_lt a r d δ hwarm, mul_zero, add_zero]
        exact ih
      · rw [alg5WarmupZeroAction]; conv_lhs => rw [alg5WarmupZeroActionNat]
        simp only [hk, ↓reduceDIte, hwarm, ↓reduceIte]
        split_ifs with h1 h2 <;> first
          | simpa using ih
          | (rw [hprefix_eq]; exact h2 i)
    · have hcongr :
          (∑ j : Fin n, if j.1 < k + 1 then
              a j i * alg5WarmupZeroAction a r d δ j else 0) =
            (∑ j : Fin n, if j.1 < k then
              a j i * alg5WarmupZeroAction a r d δ j else 0) :=
        sum_congr rfl fun j _ ↦ by simp [show j.1 < k + 1 ↔ j.1 < k by omega]
      rw [hcongr]; exact ih

theorem alg5WarmupZeroAction_feasible {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (δ : ℝ) :
    olpPrimalFeasible a ((n : ℝ) • d) (alg5WarmupZeroAction a r d δ) := by
  rw [olpPrimalFeasible_iff]
  refine ⟨fun i ↦ ?_,
    fun j ↦ ⟨alg5WarmupZeroAction_nonneg a r d δ j, alg5WarmupZeroAction_le_one a r d δ j⟩⟩
  have hle := alg5WarmupZeroAction_prefix_sum_le a r hd δ n i
  rw [PiLp.smul_apply, smul_eq_mul]
  rwa [show (∑ j : Fin n, a j i * alg5WarmupZeroAction a r d δ j) =
      ∑ j : Fin n, if j.1 < n then a j i * alg5WarmupZeroAction a r d δ j else 0 from
    sum_congr rfl fun j _ ↦ by simp [j.2]]

private lemma measurable_alg5WarmupZeroActionNat {m n : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (t : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      alg5WarmupZeroActionNat z.1 z.2 d δ t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let Z := (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
    by_cases ht : t < n
    · by_cases hw : t < geomEpochStart δ 1
      · rw [show (fun z : Z ↦ alg5WarmupZeroActionNat z.1 z.2 d δ t) = fun _ ↦ 0 from
          funext fun z ↦ by rw [alg5WarmupZeroActionNat]; simp [ht, hw]]
        exact measurable_const
      · let pFn : Z → EuclideanSpace ℝ (Fin m) := fun z ↦
          alg5Price d n δ t fun j : Fin t ↦
            ((z.1 ⟨j.1, j.2.trans ht⟩, z.2 ⟨j.1, j.2.trans ht⟩),
              alg5WarmupZeroActionNat z.1 z.2 d δ j.1)
        have hp : Measurable pFn := (measurable_alg5Price d n δ t).comp
          (measurable_pi_iff.mpr fun j ↦ (((measurable_pi_apply _).comp measurable_fst).prodMk
            ((measurable_pi_apply _).comp measurable_snd)).prodMk (ih j.1 j.2))
        let xT : Z → ℝ := fun z ↦ if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0
        have hxT : Measurable xT := Measurable.ite (measurableSet_lt
          (continuous_inner.measurable.comp (((measurable_pi_apply _).comp measurable_fst).prodMk
            hp)) ((measurable_pi_apply _).comp measurable_snd)) measurable_const measurable_const
        let fF : Fin m → Z → ℝ := fun i z ↦
          (∑ j : Fin t, z.1 ⟨j.1, j.2.trans ht⟩ i * alg5WarmupZeroActionNat z.1 z.2 d δ j.1) +
            z.1 ⟨t, ht⟩ i * xT z
        have hset : MeasurableSet {z : Z | ∀ i : Fin m, fF i z ≤ (n : ℝ) * d i} := by
          rw [show {z : Z | ∀ i : Fin m, fF i z ≤ (n : ℝ) * d i} =
              ⋂ i : Fin m, {z : Z | fF i z ≤ (n : ℝ) * d i} by ext z; simp]
          exact MeasurableSet.iInter fun i ↦ measurableSet_le
            ((Finset.measurable_sum Finset.univ fun j _ ↦
              ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
                ((measurable_pi_apply _).comp measurable_fst)).mul (ih j.1 j.2)).add
              (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
                ((measurable_pi_apply _).comp measurable_fst)).mul hxT)) measurable_const
        rw [show (fun z : Z ↦ alg5WarmupZeroActionNat z.1 z.2 d δ t) =
            fun z ↦ if ∀ i : Fin m, fF i z ≤ (n : ℝ) * d i then xT z else 0 from
          funext fun z ↦ by
            conv_lhs => rw [alg5WarmupZeroActionNat]
            simp only [ht, ↓reduceDIte, hw, ↓reduceIte]; rfl]
        exact Measurable.ite hset hxT measurable_const
    · rw [show (fun z : Z ↦ alg5WarmupZeroActionNat z.1 z.2 d δ t) = fun _ ↦ 0 from
        funext fun z ↦ by rw [alg5WarmupZeroActionNat]; simp [ht]]
      exact measurable_const

/-- Borel measurability of `alg5WarmupZeroAction` in `(a, r)`. -/
theorem measurable_alg5WarmupZeroAction {m n : ℕ} (d : EuclideanSpace ℝ (Fin m))
    (δ : ℝ) (t : Fin n) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      alg5WarmupZeroAction z.1 z.2 d δ t) :=
  measurable_alg5WarmupZeroActionNat d δ t.1

/-- Total online revenue `∑ t : Fin n, r t * alg5WarmupZeroAction a r d δ t` for the literal
warmup-zero execution of Algorithm 5 (`main.tex` L1083). -/
def alg5WarmupZeroRev {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) : ℝ :=
  ∑ t : Fin n, r t * alg5WarmupZeroAction a r d δ t

theorem alg5WarmupZeroRev_def {m n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    alg5WarmupZeroRev a r d δ = ∑ t : Fin n, r t * alg5WarmupZeroAction a r d δ t := by rfl

end Alg5TrendAdaptive

/-! ### 5. Non-Stationary Trend Model, Conjecture 1, and Non-Vacuity Witness -/

section ConjectureOne

/-- Regularity hypotheses for Conjecture 1 (`main.tex` L1052–1063, L1151–1157): `a_t` is i.i.d.
norm-bounded with positive-definite second moment matrix `lamMin ≤ λ_min(E[a_0 a_0ᵀ])`, capacities
satisfy `d_under < d_i ≤ d_bar`, and `r_t` follows either a bounded-parameter weighted random walk
`r_{t+1} = w r_t + c + η_{t+1}` (`0 < w ≤ 1`) or a linear regression trend
`r_t = α t + β + η_t` with mean-zero bounded i.i.d. white noise `η_t` independent of `a`. -/
structure NonstationaryTrendModel {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ) (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (d_under d_bar rbar abar lamMin : ℝ) : Prop where
  hd_under_pos : 0 < d_under
  hrbar_pos : 0 < rbar
  habar_pos : 0 < abar
  hlamMin_pos : 0 < lamMin
  hm_pos : 1 ≤ m
  hd_bounds : ∀ i : Fin m, d_under < d i ∧ d i ≤ d_bar
  ha_meas : ∀ t, Measurable (a t)
  ha_iIndep : iIndepFun a μ
  ha_ident : ∀ t, IdentDistrib (a t) (a 0) μ μ
  ha_bdd : ∀ t, ∀ᵐ ω ∂μ, ‖a t ω‖ ≤ abar
  hM_lambdaMin : lamMin ≤ (∫ ω, outerProd (a 0 ω) ∂μ).lambdaMin
  hr_meas : ∀ t, Measurable (r t)
  hr_trend :
    (∃ (w c : ℝ) (η : ℕ → Ω → ℝ), 0 < w ∧ w ≤ 1 ∧ |c| ≤ rbar ∧
      (∀ᵐ ω ∂μ, |r 0 ω| ≤ rbar) ∧ (∀ t, Measurable (η t)) ∧ iIndepFun η μ ∧
      (∀ t, IdentDistrib (η t) (η 0) μ μ) ∧ (∀ t, ∫ ω, η t ω ∂μ = 0) ∧
      (∀ t, ∀ᵐ ω ∂μ, |η t ω| ≤ rbar) ∧
      IndepFun (fun ω t ↦ a t ω) (fun ω t ↦ η t ω) μ ∧
      (∀ t ω, r (t + 1) ω = w * r t ω + c + η (t + 1) ω)) ∨
    (∃ (α β : ℝ) (η : ℕ → Ω → ℝ), |α| ≤ rbar ∧ |β| ≤ rbar ∧
      (∀ t, Measurable (η t)) ∧ iIndepFun η μ ∧
      (∀ t, IdentDistrib (η t) (η 0) μ μ) ∧ (∀ t, ∫ ω, η t ω ∂μ = 0) ∧
      (∀ t, ∀ᵐ ω ∂μ, |η t ω| ≤ rbar) ∧
      IndepFun (fun ω t ↦ a t ω) (fun ω t ↦ η t ω) μ ∧
      (∀ t ω, r t ω = α * (t : ℝ) + β + η t ω))

/-- **Conjecture 1 (Non-Stationary Trend Regret for Algorithm 5, `main.tex` L1151–1157)**:
under `NonstationaryTrendModel`, Algorithm 5 (`alg5TrendAdaptivePolicy`, setting `p_t = 0` on the
warmup prefix `t < geomEpochStart (geomEpochDelta n) 1` and solving its dual LP over the full
nonnegative orthant `p ≥ 0` via `olpDualOptSelectorOrthant` thereafter) achieves `O(n log n)`
expected regret. -/
def nonstationaryTrendRegretConjecture : Prop :=
  ∀ (m : ℕ) (d_under d_bar rbar abar lamMin : ℝ),
    0 < d_under ∧ 0 < rbar ∧ 0 < abar ∧ 0 < lamMin ∧ 1 ≤ m →
    ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (d : EuclideanSpace ℝ (Fin m)),
      NonstationaryTrendModel μ m a r d d_under d_bar rbar abar lamMin →
      ∀ {n : ℕ}, 2 ≤ n →
        ∫ ω, (offlineOptRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d -
          dualPolicyRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
            (alg5TrendAdaptivePolicy d n (geomEpochDelta n))) ∂μ ≤
          C * (n : ℝ) * Real.log n

/-- Unfolding equation for `nonstationaryTrendRegretConjecture`. -/
theorem nonstationaryTrendRegretConjecture_def :
    nonstationaryTrendRegretConjecture =
      ∀ (m : ℕ) (d_under d_bar rbar abar lamMin : ℝ),
        0 < d_under ∧ 0 < rbar ∧ 0 < abar ∧ 0 < lamMin ∧ 1 ≤ m →
        ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ)
          (d : EuclideanSpace ℝ (Fin m)),
          NonstationaryTrendModel μ m a r d d_under d_bar rbar abar lamMin →
          ∀ {n : ℕ}, 2 ≤ n →
            ∫ ω, (offlineOptRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d -
              dualPolicyRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
                (alg5TrendAdaptivePolicy d n (geomEpochDelta n))) ∂μ ≤
              C * (n : ℝ) * Real.log n := by rfl

/-- **Conjecture 1 (Literal Warmup-Zero Variant for Algorithm 5, `main.tex` L1083, L1151–1157)**:
under `NonstationaryTrendModel`, the literal warmup-zero execution `alg5WarmupZeroAction`
(setting `x_t = 0` for `t < geomEpochStart (geomEpochDelta n) 1` and solving the Algorithm 5 dual
LP over the full nonnegative orthant `p ≥ 0` thereafter) achieves `O(n log n)` expected regret. -/
def nonstationaryTrendRegretConjectureLiteral : Prop :=
  ∀ (m : ℕ) (d_under d_bar rbar abar lamMin : ℝ),
    0 < d_under ∧ 0 < rbar ∧ 0 < abar ∧ 0 < lamMin ∧ 1 ≤ m →
    ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ) (d : EuclideanSpace ℝ (Fin m)),
      NonstationaryTrendModel μ m a r d d_under d_bar rbar abar lamMin →
      ∀ {n : ℕ}, 2 ≤ n →
        ∫ ω, (offlineOptRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d -
          alg5WarmupZeroRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω)
            d (geomEpochDelta n)) ∂μ ≤
          C * (n : ℝ) * Real.log n

/-- Unfolding equation for `nonstationaryTrendRegretConjectureLiteral`. -/
theorem nonstationaryTrendRegretConjectureLiteral_def :
    nonstationaryTrendRegretConjectureLiteral =
      ∀ (m : ℕ) (d_under d_bar rbar abar lamMin : ℝ),
        0 < d_under ∧ 0 < rbar ∧ 0 < abar ∧ 0 < lamMin ∧ 1 ≤ m →
        ∃ C > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
          (a : ℕ → Ω → EuclideanSpace ℝ (Fin m)) (r : ℕ → Ω → ℝ)
          (d : EuclideanSpace ℝ (Fin m)),
          NonstationaryTrendModel μ m a r d d_under d_bar rbar abar lamMin →
          ∀ {n : ℕ}, 2 ≤ n →
            ∫ ω, (offlineOptRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d -
              alg5WarmupZeroRev (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω)
                d (geomEpochDelta n)) ∂μ ≤
              C * (n : ℝ) * Real.log n := by rfl

private lemma iIndepFun_comp_measurePreserving {Ω Ω₁ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω₁] {μ : Measure Ω} {μ₁ : Measure Ω₁} {ι : Type*} {β : ι → Type*}
    [∀ i, MeasurableSpace (β i)] {φ : Ω → Ω₁} (hφ : MeasurePreserving φ μ μ₁)
    {f : ∀ i, Ω₁ → β i} (hf_meas : ∀ i, Measurable (f i)) (hf_ind : iIndepFun f μ₁) :
    iIndepFun (fun i ω ↦ f i (φ ω)) μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hf_ind ⊢
  intro S A hA
  have heq : (⋂ i ∈ S, (fun ω ↦ f i (φ ω)) ⁻¹' A i) = φ ⁻¹' (⋂ i ∈ S, f i ⁻¹' A i) := by
    ext ω; simp
  have hS_meas : MeasurableSet (⋂ i ∈ S, f i ⁻¹' A i) :=
    MeasurableSet.biInter S.countable_toSet fun i hi ↦ hf_meas i (hA i hi)
  rw [heq, hφ.measure_preimage hS_meas.nullMeasurableSet, hf_ind S hA]
  exact Finset.prod_congr rfl fun i hi ↦
    (hφ.measure_preimage (hf_meas i (hA i hi)).nullMeasurableSet).symm

/-- Non-vacuity witness instantiating Random Input V (`main.tex` L1061): `m = 2`, `d = (1/4, 1/4)`,
`a_{t,i} ~ Uniform(0.6, 1.4)` i.i.d., and `r_t = 1 + 0.2 * t + Uniform(-0.2, 0.2)`. -/
theorem nonstationaryTrendModel_nonempty :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (r : ℕ → Ω → ℝ)
      (d : EuclideanSpace ℝ (Fin 2)),
      NonstationaryTrendModel μ 2 a r d (1 / 8) (1 / 4) 1 2 (4 / 75) := by
  let ν_A : Measure ℝ := TauCeti.Probability.uniformMeasure (3 / 5) (7 / 5)
  let ν_η : Measure ℝ := TauCeti.Probability.uniformMeasure (-1 / 5) (1 / 5)
  have hν_A : IsProbabilityMeasure ν_A :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hν_η : IsProbabilityMeasure ν_η :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  let ρ_A : Measure (ℝ × ℝ) := ν_A.prod ν_A
  let μ_A : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ_A
  let μ_η : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν_η
  let Ω := (ℕ → ℝ × ℝ) × (ℕ → ℝ)
  let μ : Measure Ω := μ_A.prod μ_η
  let vec : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun p ↦
    p.1 • EuclideanSpace.single 0 (1 : ℝ) + p.2 • EuclideanSpace.single 1 (1 : ℝ)
  have hvec_cont : Continuous vec :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)
  let a : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ vec (ω.1 t)
  let η : ℕ → Ω → ℝ := fun t ω ↦ ω.2 t
  let r : ℕ → Ω → ℝ := fun t ω ↦ (1 / 5 : ℝ) * (t : ℝ) + 1 + η t ω
  let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 / 4 : ℝ)
  have hmp_fst : MeasurePreserving Prod.fst μ μ_A := measurePreserving_fst
  have hmp_snd : MeasurePreserving Prod.snd μ μ_η := measurePreserving_snd
  have ha_meas (t : ℕ) : Measurable (a t) :=
    hvec_cont.measurable.comp ((measurable_pi_apply t).comp measurable_fst)
  have hη_meas (t : ℕ) : Measurable (η t) := (measurable_pi_apply t).comp measurable_snd
  have hr_meas (t : ℕ) : Measurable (r t) := measurable_const.add (hη_meas t)
  have ha_iIndep : iIndepFun a μ := by
    have h1 := (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ρ_A)).comp
      (fun _ ↦ vec) (fun _ ↦ hvec_cont.measurable)
    exact iIndepFun_comp_measurePreserving hmp_fst
      (fun t ↦ hvec_cont.measurable.comp (measurable_pi_apply t)) h1
  have hη_iIndep : iIndepFun η μ :=
    iIndepFun_comp_measurePreserving hmp_snd (fun t ↦ measurable_pi_apply t)
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ ν_η))
  have ha_map (t : ℕ) : μ.map (fun ω : Ω ↦ ω.1 t) = ρ_A := by
    rw [show (fun ω : Ω ↦ ω.1 t) = (fun x : ℕ → ℝ × ℝ ↦ x t) ∘ Prod.fst from rfl,
      ← Measure.map_map (measurable_pi_apply t) measurable_fst, hmp_fst.map_eq,
      Measure.infinitePi_map_eval]
  have hη_map (t : ℕ) : μ.map (η t) = ν_η := by
    rw [show η t = (fun y : ℕ → ℝ ↦ y t) ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply t) measurable_snd, hmp_snd.map_eq,
      Measure.infinitePi_map_eval]
  have ha_ident (t : ℕ) : IdentDistrib (a t) (a 0) μ μ := by
    refine ⟨(ha_meas t).aemeasurable, (ha_meas 0).aemeasurable, ?_⟩
    change μ.map (vec ∘ fun ω : Ω ↦ ω.1 t) = μ.map (vec ∘ fun ω : Ω ↦ ω.1 0)
    rw [← Measure.map_map hvec_cont.measurable ((measurable_pi_apply t).comp measurable_fst),
      ← Measure.map_map hvec_cont.measurable ((measurable_pi_apply 0).comp measurable_fst),
      ha_map t, ha_map 0]
  have hη_ident (t : ℕ) : IdentDistrib (η t) (η 0) μ μ :=
    ⟨(hη_meas t).aemeasurable, (hη_meas 0).aemeasurable, by rw [hη_map t, hη_map 0]⟩
  have hIocA : ∀ᵐ z ∂ρ_A, z ∈ Set.Ioc (3 / 5 : ℝ) (7 / 5) ×ˢ Set.Ioc (3 / 5 : ℝ) (7 / 5) :=
    (Measure.quasiMeasurePreserving_fst.ae TauCeti.Probability.ae_mem_Ioc_uniformMeasure).and
      (Measure.quasiMeasurePreserving_snd.ae TauCeti.Probability.ae_mem_Ioc_uniformMeasure)
  have ha_bdd (t : ℕ) : ∀ᵐ ω ∂μ, ‖a t ω‖ ≤ 2 := by
    have hIocAt : μ.map (fun ω : Ω ↦ ω.1 t) = ρ_A := ha_map t
    have hω := (ae_map_iff ((measurable_pi_apply t).comp measurable_fst).aemeasurable
      (measurableSet_Ioc.prod measurableSet_Ioc)).mp (hIocAt.symm ▸ hIocA)
    refine hω.mono fun ω hmem ↦ ?_
    dsimp only [Function.comp_apply] at hmem
    have hsq : ‖a t ω‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : a t ω 0 = (ω.1 t).1 := by simp [a, vec]
      have h1 : a t ω 1 = (ω.1 t).2 := by simp [a, vec]
      rw [h0, h1]
      have hx : |(ω.1 t).1| ≤ 7 / 5 := abs_le.mpr ⟨by linarith [hmem.1.1], hmem.1.2⟩
      have hy : |(ω.1 t).2| ≤ 7 / 5 := abs_le.mpr ⟨by linarith [hmem.2.1], hmem.2.2⟩
      have hx2 : (ω.1 t).1 ^ 2 ≤ (7 / 5 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num)]; exact hx)
      have hy2 : (ω.1 t).2 ^ 2 ≤ (7 / 5 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos (show (0 : ℝ) < 7 / 5 by norm_num)]; exact hy)
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num)
  have hη_bdd (t : ℕ) : ∀ᵐ ω ∂μ, |η t ω| ≤ 1 := by
    have hIoc : ∀ᵐ x ∂ν_η, x ∈ Set.Ioc (-1 / 5 : ℝ) (1 / 5) :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    rw [← hη_map t] at hIoc
    exact ((ae_map_iff (hη_meas t).aemeasurable measurableSet_Ioc).mp hIoc).mono fun ω h ↦
      abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
  have hη_mean (t : ℕ) : ∫ ω, η t ω ∂μ = 0 := by
    have h : ∫ x, x ∂(μ.map (η t)) = ∫ ω, η t ω ∂μ :=
      integral_map (hη_meas t).aemeasurable aestronglyMeasurable_id
    rw [hη_map t, TauCeti.Probability.integral_id_uniformMeasure (by norm_num)] at h
    rw [← h]; norm_num
  have hind_a_η : IndepFun (fun ω t ↦ a t ω) (fun ω t ↦ η t ω) μ :=
    ProbabilityTheory.indepFun_prod
      (measurable_pi_iff.mpr fun t ↦ hvec_cont.measurable.comp (measurable_pi_apply t))
      (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t)
  have hM_lam : (4 / 75 : ℝ) ≤ (∫ ω, outerProd (a 0 ω) ∂μ).lambdaMin := by
    have ha0_int : Integrable (fun ω ↦ outerProd (a 0 ω)) μ :=
      integrable_outerProd (ha_meas 0).aemeasurable (ha_bdd 0)
    have hmap_M : ∫ ω, outerProd (a 0 ω) ∂μ = ∫ p : ℝ × ℝ, outerProd (vec p) ∂ρ_A := by
      have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ outerProd (vec p))
          (μ.map fun ω : Ω ↦ ω.1 0) :=
        (continuous_outerProd.comp hvec_cont).measurable.aestronglyMeasurable
      have h := integral_map (φ := fun ω : Ω ↦ ω.1 0)
        ((measurable_pi_apply 0).comp measurable_fst).aemeasurable hm
      rw [ha_map 0] at h; exact h.symm
    have hρ_int : Integrable (fun p : ℝ × ℝ ↦ outerProd (vec p)) ρ_A := by
      refine Integrable.of_bound
        (continuous_outerProd.comp hvec_cont).measurable.aestronglyMeasurable 4 ?_
      refine hIocA.mono fun z hmem ↦ (norm_outerProd_le (vec z)).trans ?_
      have hsq : ‖vec z‖ ^ 2 ≤ 4 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        have h0 : vec z 0 = z.1 := by simp [vec]
        have h1 : vec z 1 = z.2 := by simp [vec]
        rw [h0, h1]
        nlinarith [hmem.1.1, hmem.1.2, hmem.2.1, hmem.2.2]
      exact hsq
    have hx_mean : ∫ x, x ∂ν_A = 1 := by
      rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num)]; norm_num
    have hx_sq : ∫ x, x ^ 2 ∂ν_A = 79 / 75 := by
      rw [TauCeti.Probability.integral_uniformMeasure (by norm_num),
        integral_pow (a := (3 / 5 : ℝ)) (b := 7 / 5) 2]
      norm_num
    have hM_entry (i j : Fin 2) :
        (∫ p : ℝ × ℝ, outerProd (vec p) ∂ρ_A) i j =
          ∫ p : ℝ × ℝ, outerProd (vec p) i j ∂ρ_A := by
      let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
        LinearMap.toContinuousLinearMap ⟨⟨fun M ↦ M i j, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
      exact (L.integral_comp_comm hρ_int).symm
    have h00 : ∫ p : ℝ × ℝ, p.1 * p.1 ∂(ν_A.prod ν_A) = 79 / 75 := by
      have h := integral_prod_mul (f := fun x : ℝ ↦ x * x) (g := fun _ : ℝ ↦ (1 : ℝ))
        (μ := ν_A) (ν := ν_A)
      simpa [← sq, hx_sq] using h
    have h01 : ∫ p : ℝ × ℝ, p.1 * p.2 ∂(ν_A.prod ν_A) = 1 := by
      have h := integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
        (μ := ν_A) (ν := ν_A)
      simpa [hx_mean] using h
    have h11 : ∫ p : ℝ × ℝ, p.2 * p.2 ∂(ν_A.prod ν_A) = 79 / 75 := by
      have h := integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun y : ℝ ↦ y * y)
        (μ := ν_A) (ν := ν_A)
      simpa [← sq, hx_sq] using h
    have hM_eq : ∫ ω, outerProd (a 0 ω) ∂μ =
        Matrix.of ![![(79 / 75 : ℝ), 1], ![1, 79 / 75]] := by
      rw [hmap_M]
      ext i j; rw [hM_entry i j]
      fin_cases i <;> fin_cases j <;> dsimp only [ρ_A]
      · simpa [outerProd_apply, vec] using h00
      · simpa [outerProd_apply, vec] using h01
      · simpa [outerProd_apply, vec, mul_comm] using h01
      · simpa [outerProd_apply, vec] using h11
    rw [hM_eq]
    have hsym : (Matrix.of ![![(79 / 75 : ℝ), 1], ![1, 79 / 75]]).IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    refine (hsym.le_lambdaMin_iff_smul_one_le _).mpr ?_
    rw [Matrix.le_iff]
    let ones : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)
    have hdiff : Matrix.of ![![(79 / 75 : ℝ), 1], ![1, 79 / 75]] -
        (4 / 75 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = outerProd ones := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [outerProd_apply, ones, Matrix.one_apply]
    rw [hdiff]
    exact outerProd_posSemidef ones
  exact ⟨Ω, inferInstance, μ, inferInstance, a, r, d,
    { hd_under_pos := by norm_num
      hrbar_pos := one_pos
      habar_pos := by norm_num
      hlamMin_pos := by norm_num
      hm_pos := by norm_num
      hd_bounds := fun i ↦ by fin_cases i <;> norm_num [d]
      ha_meas := ha_meas
      ha_iIndep := ha_iIndep
      ha_ident := ha_ident
      ha_bdd := ha_bdd
      hM_lambdaMin := hM_lam
      hr_meas := hr_meas
      hr_trend := Or.inr ⟨1 / 5, 1, η, by norm_num, by norm_num, hη_meas, hη_iIndep,
        hη_ident, hη_mean, hη_bdd, hind_a_η, fun t ω ↦ by simp [r]⟩ }⟩

/-- Existence of primal-feasible Algorithms 3, 4, and 5 policies (and literal warmup-zero
executions) on a `NonstationaryTrendModel` witness for any horizon `n`. -/
theorem exists_alg3_alg4_alg5_policies :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (a : ℕ → Ω → EuclideanSpace ℝ (Fin 2)) (r : ℕ → Ω → ℝ)
      (d : EuclideanSpace ℝ (Fin 2)),
      NonstationaryTrendModel μ 2 a r d (1 / 8) (1 / 4) 1 2 (4 / 75) ∧
      ∀ (n : ℕ) (ω : Ω),
        olpPrimalFeasible (fun j : Fin n ↦ a j.1 ω) ((n : ℝ) • d)
          (dualPolicyAction (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
            (alg3ConservativePolicy d (1 / 10) n (geomEpochDelta n))) ∧
        olpPrimalFeasible (fun j : Fin n ↦ a j.1 ω) ((n : ℝ) • d)
          (alg3WarmupZeroAction (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
            (1 / 10) (geomEpochDelta n)) ∧
        olpPrimalFeasible (fun j : Fin n ↦ a j.1 ω) ((n : ℝ) • d)
          (dualPolicyAction (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
            (alg4HistoryPolicy d n)) ∧
        olpPrimalFeasible (fun j : Fin n ↦ a j.1 ω) ((n : ℝ) • d)
          (dualPolicyAction (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
            (alg5TrendAdaptivePolicy d n (geomEpochDelta n))) ∧
        olpPrimalFeasible (fun j : Fin n ↦ a j.1 ω) ((n : ℝ) • d)
          (alg5WarmupZeroAction (fun j : Fin n ↦ a j.1 ω) (fun j : Fin n ↦ r j.1 ω) d
            (geomEpochDelta n)) := by
  obtain ⟨Ω, _, μ, _, a, r, d, hmodel⟩ := nonstationaryTrendModel_nonempty
  have hd_nn : ∀ i, 0 ≤ d i := fun i ↦ (hmodel.hd_under_pos.trans (hmodel.hd_bounds i).1).le
  refine ⟨Ω, inferInstance, μ, inferInstance, a, r, d, hmodel, fun n ω ↦ ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact alg3ConservativePolicy_feasible _ _ hd_nn (1 / 10) (geomEpochDelta n)
  · exact alg3WarmupZeroAction_feasible _ _ hd_nn (1 / 10) (geomEpochDelta n)
  · exact alg4HistoryPolicy_feasible _ _ hd_nn
  · exact alg5TrendAdaptivePolicy_feasible _ _ hd_nn (geomEpochDelta n)
  · exact alg5WarmupZeroAction_feasible _ _ hd_nn (geomEpochDelta n)

end ConjectureOne

end Papers.arxiv_2209_08657

end
end
