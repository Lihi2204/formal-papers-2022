module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Hao, Xuxin Huang, Chunjing Jia,
   Cheng Peng, "A quantum-inspired tensor network method for constrained combinatorial
   optimization problems", arXiv:2203.15246, https://arxiv.org/abs/2203.15246, DOI:
   https://doi.org/10.3389/fphy.2022.906590. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15246.ImaginaryTimeEvolution

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Two-Dimensional Open-Pit Mining Problem and Planar PEPS Framework

Formalizes Section 3 (`main.tex:198-261`, Eqs. 17–26, Figs. 2–4) of Tianyi Hao, Xuxin Huang,
Chunjing Jia, and Cheng Peng, *A quantum-inspired tensor network method for constrained
combinatorial optimization problems* (`arXiv:2203.15246`).

## Main definitions

- `Papers.arxiv_2203_15246.IsExcavatable` and `Papers.arxiv_2203_15246.ExcavatableBlock`:
  the light-brown excavatable trapezoid `r ≤ c ∧ c + r < W` in a `W × H` 2D open-pit mine
  (Fig. 2(a), `main.tex:203, 216, 225`).
- `Papers.arxiv_2203_15246.IsParent` and `Papers.arxiv_2203_15246.MiningFeasible`: the `45°`
  slope precedence DAG where excavating `(r, c)` requires excavating its three parent blocks
  `(r - 1, c - 1)`, `(r - 1, c)`, `(r - 1, c + 1)`.
- `Papers.arxiv_2203_15246.miningProfit`, `Papers.arxiv_2203_15246.miningSmoothness`, and
  `Papers.arxiv_2203_15246.miningPenalizedCost`: profit `C_p`, smoothness penalty `C_s`, and
  penalized cost `C = -C_p + λ C_s` (Eqs. 17–19).
- `Papers.arxiv_2203_15246.MiningRel`, `Papers.arxiv_2203_15246.miningPEPSSem`, and
  `Papers.arxiv_2203_15246.miningPEPSCSP`: the planar 2D PEPS encoding using the 4-leg interior
  plaquette tensor `R^{[1]}` (Eq. 25, 7 nonzero entries) and the 3-leg boundary plaquette tensor
  `R^{[2]}` (Eq. 26, 5 nonzero entries).

## Main results

- `Papers.arxiv_2203_15246.isExcavatable_iff_exists_fullGridFeasible`: exact characterization
  of excavatable (light-brown) vs. unexcavatable (dark-brown) blocks under the `45°` slope
  constraint (`main.tex:216, 225`).
- `Papers.arxiv_2203_15246.miningFeasible_iff_closed_subset`: equivalence between open-pit
  mining feasibility and maximum-weight closure on the precedence DAG (`main.tex:220`).
- `Papers.arxiv_2203_15246.miningSmoothness_eq_zero_iff`,
  `Papers.arxiv_2203_15246.exact_penalty_threshold`, and
  `Papers.arxiv_2203_15246.penalty_fails_small_lambda_witness`: exact characterization of the
  classical penalty formulation (Eqs. 17–19) and why hyperparameter tuning of `λ` is required.
- `Papers.arxiv_2203_15246.r1_nonzero_iff`, `Papers.arxiv_2203_15246.r2_nonzero_iff`,
  `Papers.arxiv_2203_15246.miningPEPSCSP_eval_iff_feasible`,
  `Papers.arxiv_2203_15246.miningPEPS_contraction_eq`, and
  `Papers.arxiv_2203_15246.miningPEPS_maxDegreeLE_four`: exact equivalence between the planar
  degree-`≤ 4` PEPS tensor network and the 3-parent `45°` slope constraint for all `W, H : ℕ`.
- `Papers.arxiv_2203_15246.mine5x3_card_excavatable`,
  `Papers.arxiv_2203_15246.mine5x3_plaquettes_count`,
  `Papers.arxiv_2203_15246.mine5x3_virtual_degrees`, and
  `Papers.arxiv_2203_15246.mine5x3_feasible_card`: complete verification of the `5 × 3` mine
  tensors `T^{[1]}`–`T^{[5]}` and `R^{[1]}`–`R^{[2]}` (Eqs. 20–26, Fig. 3).
- `Papers.arxiv_2203_15246.openPitMining_php_groundEnergy`,
  `Papers.arxiv_2203_15246.openPitMining_ite_energy_convergence`,
  `Papers.arxiv_2203_15246.openPitMining_ite_recovers_unique_optimal`,
  `Papers.arxiv_2203_15246.openPitMining_ite_recovers_least_excavation`, and
  `Papers.arxiv_2203_15246.mine5x3_end_to_end_witness`: end-to-end correctness of the PEPS +
  ITE + Pauli-`Z` / `Z̃` optimization algorithm for arbitrary `W × H` mines with an unconditional
  non-degenerate `5 × 3` joint-hypothesis witness.
-/

public section

namespace Papers.arxiv_2203_15246

open scoped Topology
open Cslib.Circuits.Frontier Cslib.Logic.PL Cslib.Quantum Filter Finset

/-! ### Grid geometry, `45°` slope feasibility, and excavatable trapezoid (Section 3.1) -/

/-- A grid cell `(r, c)` (vertical depth `r`, horizontal column `c`) in a `W × H` mine is
*excavatable* (light brown in Fig. 2(a)) iff its `45°` upward cone fits within the grid bounds:
`r ≤ c` and `c + r < W` (`main.tex:216, 225`). -/
@[expose]
def IsExcavatable (W H : ℕ) (r : Fin H) (c : Fin W) : Prop :=
  r.1 ≤ c.1 ∧ c.1 + r.1 < W

instance instDecidableIsExcavatable (W H : ℕ) (r : Fin H) (c : Fin W) :
    Decidable (IsExcavatable W H r c) :=
  inferInstanceAs (Decidable (r.1 ≤ c.1 ∧ c.1 + r.1 < W))

/-- Full-grid `45°` slope feasibility on all `H × W` cells: excavating `(r, c)` with `r ≥ 1`
requires all three parent cells `(r - 1, c - 1)`, `(r - 1, c)`, `(r - 1, c + 1)` to lie inside
the grid and be excavated (`main.tex:203, 216`). -/
def FullGridFeasible (W H : ℕ) (x : Fin H × Fin W → Bool) : Prop :=
  ∀ (r : Fin H) (c : Fin W), x (r, c) = true → (hr : 0 < r.1) →
    ∃ (hcL : 0 < c.1) (hcR : c.1 + 1 < W),
      x (⟨r.1 - 1, by omega⟩, ⟨c.1 - 1, by omega⟩) = true ∧
      x (⟨r.1 - 1, by omega⟩, c) = true ∧
      x (⟨r.1 - 1, by omega⟩, ⟨c.1 + 1, hcR⟩) = true

/-- Every cell excavated in a full-grid `45°`-feasible configuration lies in the excavatable
trapezoid `r ≤ c ∧ c + r < W`. -/
theorem fullGridFeasible_imp_isExcavatable {W H : ℕ} {x : Fin H × Fin W → Bool}
    (hx : FullGridFeasible W H x) {r : Fin H} {c : Fin W} (hrc : x (r, c) = true) :
    IsExcavatable W H r c := by
  rcases r with ⟨rval, hrlt⟩
  induction rval generalizing c with
  | zero =>
    exact ⟨Nat.zero_le c.1, by simp⟩
  | succ k ih =>
    rcases hx ⟨k + 1, hrlt⟩ c hrc (Nat.succ_pos k) with ⟨hcL, hcR, hL, _, hR⟩
    have h1 := ih (hrlt := by omega) (c := ⟨c.1 - 1, by omega⟩) hL
    have h2 := ih (hrlt := by omega) (c := ⟨c.1 + 1, hcR⟩) hR
    unfold IsExcavatable at h1 h2 ⊢
    dsimp only at h1 h2 ⊢
    omega

/-- Dark-brown (unexcavatable) blocks must be unexcavated in every feasible full-grid mining
pattern (`main.tex:225`). -/
theorem eq_false_of_not_isExcavatable {W H : ℕ} {x : Fin H × Fin W → Bool}
    (hx : FullGridFeasible W H x) {r : Fin H} {c : Fin W} (hnot : ¬ IsExcavatable W H r c) :
    x (r, c) = false := by
  cases h : x (r, c)
  · rfl
  · exact (hnot (fullGridFeasible_imp_isExcavatable hx h)).elim

/-- Exact characterization of excavatable (light-brown) vs. unexcavatable (dark-brown) blocks
(`main.tex:216, 225`): cell `(r, c)` belongs to some full-grid `45°`-feasible configuration iff
`IsExcavatable W H r c`. -/
theorem isExcavatable_iff_exists_fullGridFeasible (W H : ℕ) (r : Fin H) (c : Fin W) :
    IsExcavatable W H r c ↔
      ∃ x : Fin H × Fin W → Bool, FullGridFeasible W H x ∧ x (r, c) = true := by
  constructor
  · intro hexc
    let x : Fin H × Fin W → Bool := fun p ↦
      decide (p.1.1 ≤ r.1 ∧ c.1 ≤ p.2.1 + (r.1 - p.1.1) ∧ p.2.1 ≤ c.1 + (r.1 - p.1.1))
    refine ⟨x, ?_, ?_⟩
    · intro r' c' hrc' hr'
      simp only [x, decide_eq_true_eq] at hrc'
      unfold IsExcavatable at hexc
      have hcL : 0 < c'.1 := by omega
      have hcR : c'.1 + 1 < W := by omega
      refine ⟨hcL, hcR, ?_, ?_, ?_⟩ <;> simp only [x, decide_eq_true_eq] <;> omega
    · simp only [x, decide_eq_true_eq]
      omega
  · rintro ⟨x, hx, hrc⟩
    exact fullGridFeasible_imp_isExcavatable hx hrc

/-- The finite set of excavatable blocks in a `W × H` 2D open-pit mine. -/
abbrev ExcavatableBlock (W H : ℕ) : Type :=
  { p : Fin H × Fin W // IsExcavatable W H p.1 p.2 }

/-- Smart constructor for an excavatable block from raw natural coordinates. -/
@[expose]
def mkBlock {W H : ℕ} (r c : ℕ) (hr : r < H) (hc : c < W) (h1 : r ≤ c) (h2 : c + r < W) :
    ExcavatableBlock W H :=
  ⟨(⟨r, hr⟩, ⟨c, hc⟩), ⟨h1, h2⟩⟩

/-- Equality criterion for `mkBlock`. -/
theorem mkBlock_eq_iff {W H r1 c1 r2 c2 : ℕ} {hr1 hr2 hc1 hc2 h11 h12 h21 h22} :
    mkBlock (W := W) (H := H) r1 c1 hr1 hc1 h11 h12 = mkBlock r2 c2 hr2 hc2 h21 h22 ↔
      r1 = r2 ∧ c1 = c2 := by
  constructor
  · intro h
    exact ⟨congrArg (fun b ↦ b.1.1.1) h, congrArg (fun b ↦ b.1.2.1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Precedence (parent) relation on excavatable blocks (`main.tex:203, 216, 239`): block `p` is one
of the three `45°` parent blocks above `b` iff `p.row + 1 = b.row` and
`p.col ∈ {b.col - 1, b.col, b.col + 1}`. -/
@[expose]
def IsParent {W H : ℕ} (b p : ExcavatableBlock W H) : Prop :=
  p.1.1.1 + 1 = b.1.1.1 ∧
    (p.1.2.1 + 1 = b.1.2.1 ∨ p.1.2.1 = b.1.2.1 ∨ p.1.2.1 = b.1.2.1 + 1)

instance instDecidableIsParent {W H : ℕ} (b p : ExcavatableBlock W H) :
    Decidable (IsParent b p) :=
  inferInstanceAs
    (Decidable
      (p.1.1.1 + 1 = b.1.1.1 ∧
        (p.1.2.1 + 1 = b.1.2.1 ∨ p.1.2.1 = b.1.2.1 ∨ p.1.2.1 = b.1.2.1 + 1)))

/-- Upper-left parent `(r - 1, c - 1)` of an excavatable block at depth `r ≥ 1`. -/
def parentLeft {W H : ℕ} (b : ExcavatableBlock W H) (hr : 0 < b.1.1.1) :
    ExcavatableBlock W H :=
  mkBlock (b.1.1.1 - 1) (b.1.2.1 - 1) (by omega) (by have := b.2.1; have := b.2.2; omega)
    (by have := b.2.1; omega) (by have := b.2.1; have := b.2.2; omega)

/-- Upper-middle parent `(r - 1, c)` of an excavatable block at depth `r ≥ 1`. -/
def parentMid {W H : ℕ} (b : ExcavatableBlock W H) (hr : 0 < b.1.1.1) :
    ExcavatableBlock W H :=
  mkBlock (b.1.1.1 - 1) b.1.2.1 (by omega) b.1.2.2
    (by have := b.2.1; omega) (by have := b.2.2; omega)

/-- Upper-right parent `(r - 1, c + 1)` of an excavatable block at depth `r ≥ 1`. -/
def parentRight {W H : ℕ} (b : ExcavatableBlock W H) (hr : 0 < b.1.1.1) :
    ExcavatableBlock W H :=
  mkBlock (b.1.1.1 - 1) (b.1.2.1 + 1) (by omega) (by have := b.2.2; omega)
    (by have := b.2.1; omega) (by have := b.2.2; omega)

/-- Feasibility of a mining pattern `x : ExcavatableBlock W H → Bool` under the `45°` slope
constraint (`main.tex:203, 239`): whenever block `b` is excavated, every parent block `p` of `b`
is excavated as well. -/
@[expose]
def MiningFeasible {W H : ℕ} (x : ExcavatableBlock W H → Bool) : Prop :=
  ∀ b p : ExcavatableBlock W H, IsParent b p → x b = true → x p = true

instance instDecidableMiningFeasible {W H : ℕ} (x : ExcavatableBlock W H → Bool) :
    Decidable (MiningFeasible x) :=
  inferInstanceAs
    (Decidable (∀ b p : ExcavatableBlock W H, IsParent b p → x b = true → x p = true))

/-- The finite set of all `45°`-slope-feasible configurations on a `W × H` mine. -/
def miningFeasibleSet (W H : ℕ) : Finset (ExcavatableBlock W H → Bool) :=
  Finset.univ.filter fun x ↦ MiningFeasible x

/-- Membership in `miningFeasibleSet W H`. -/
@[simp]
theorem mem_miningFeasibleSet {W H : ℕ} (x : ExcavatableBlock W H → Bool) :
    x ∈ miningFeasibleSet W H ↔ MiningFeasible x := by
  simp [miningFeasibleSet]

/-- The empty mine (`x ≡ false`) is always `45°`-slope-feasible. -/
theorem miningFeasible_empty (W H : ℕ) :
    MiningFeasible (W := W) (H := H) (fun _ ↦ false) := by
  intro _ _ _ h
  exact Bool.noConfusion h

/-- The feasible set `miningFeasibleSet W H` is always nonempty (containing the empty mine). -/
theorem miningFeasibleSet_nonempty (W H : ℕ) : (miningFeasibleSet W H).Nonempty :=
  ⟨fun _ ↦ false, (mem_miningFeasibleSet _).mpr (miningFeasible_empty W H)⟩

/-- Profit function `C_p(x) = ∑ i, w_i x_i` (Eq. 18, `main.tex:208`). -/
def miningProfit {W H : ℕ} (w : ExcavatableBlock W H → ℝ)
    (x : ExcavatableBlock W H → Bool) : ℝ :=
  linearObj w x

/-- The empty mine has zero profit. -/
@[simp]
theorem miningProfit_empty {W H : ℕ} (w : ExcavatableBlock W H → ℝ) :
    miningProfit w (fun _ ↦ false) = 0 := by
  simp [miningProfit, linearObj_eq_sum]

/-- Maximum-closure equivalence (`main.tex:220`): a configuration `x` is `45°`-slope-feasible iff
the excavated set `S = {b | x b = true}` is a closed subset of the precedence DAG, and its profit
equals `∑ b ∈ S, w b`. -/
theorem miningFeasible_iff_closed_subset {W H : ℕ} (w : ExcavatableBlock W H → ℝ)
    (x : ExcavatableBlock W H → Bool) :
    (MiningFeasible x ↔
      ∀ b ∈ Finset.univ.filter (fun b : ExcavatableBlock W H ↦ x b = true),
        ∀ p : ExcavatableBlock W H, IsParent b p →
          p ∈ Finset.univ.filter (fun b : ExcavatableBlock W H ↦ x b = true)) ∧
      miningProfit w x =
        ∑ b ∈ Finset.univ.filter (fun b : ExcavatableBlock W H ↦ x b = true), w b := by
  constructor
  · constructor
    · intro hx b hb p hbp
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨Finset.mem_univ p, hx b p hbp hb.2⟩
    · intro hclosed b p hbp hxb
      have hb : b ∈ Finset.univ.filter (fun b : ExcavatableBlock W H ↦ x b = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hxb⟩
      exact (Finset.mem_filter.mp (hclosed b hb p hbp)).2
  · rw [miningProfit, linearObj_eq_sum]
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hxb := (Finset.mem_filter.mp hb).2
      simp [hxb]
    · intro b _ hb
      have hxf : x b = false := by
        cases h : x b
        · rfl
        · exact (hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)).elim
      simp [hxf]

/-! ### Classical smoothness penalty vs. penalty-free postselection (Eqs. 17–19) -/

/-- Classical smoothness violation term `C_s(x) = ∑_{i, j ∈ p(i)} x_i (1 - x_j)`
(Eq. 19, `main.tex:209`). -/
def miningSmoothness {W H : ℕ} (x : ExcavatableBlock W H → Bool) : ℝ :=
  ∑ b : ExcavatableBlock W H,
    ∑ p ∈ Finset.univ.filter (IsParent b), bitVal (x b) * (1 - bitVal (x p))

/-- Penalized classical cost function `C(x) = -C_p(x) + λ C_s(x)` (Eq. 17, `main.tex:207`). -/
def miningPenalizedCost {W H : ℕ} (w : ExcavatableBlock W H → ℝ) (lam : ℝ)
    (x : ExcavatableBlock W H → Bool) : ℝ :=
  -miningProfit w x + lam * miningSmoothness x

/-- Nonnegativity of the smoothness violation term `C_s(x) ≥ 0`. -/
theorem miningSmoothness_nonneg {W H : ℕ} (x : ExcavatableBlock W H → Bool) :
    0 ≤ miningSmoothness x := by
  unfold miningSmoothness
  refine Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun p _ ↦ ?_
  exact mul_nonneg (bitVal_nonneg _) (sub_nonneg.mpr (bitVal_le_one _))

/-- Zero-violation characterization: `C_s(x) = 0 ↔ MiningFeasible x`. -/
theorem miningSmoothness_eq_zero_iff {W H : ℕ} (x : ExcavatableBlock W H → Bool) :
    miningSmoothness x = 0 ↔ MiningFeasible x := by
  unfold miningSmoothness MiningFeasible
  have hnonneg_inner : ∀ b : ExcavatableBlock W H,
      0 ≤ ∑ p ∈ Finset.univ.filter (IsParent b), bitVal (x b) * (1 - bitVal (x p)) := fun b ↦
    Finset.sum_nonneg fun p _ ↦ mul_nonneg (bitVal_nonneg _) (sub_nonneg.mpr (bitVal_le_one _))
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ hnonneg_inner b)]
  constructor
  · intro h b p hbp hxb
    have hb := h b (Finset.mem_univ b)
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun q _ ↦
      mul_nonneg (bitVal_nonneg _) (sub_nonneg.mpr (bitVal_le_one _)))] at hb
    have hp := hb p (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbp⟩)
    rw [hxb, bitVal_true, one_mul] at hp
    cases hxp : x p
    · rw [hxp, bitVal_false] at hp; norm_num at hp
    · rfl
  · intro hfeas b _
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hbp : IsParent b p := (Finset.mem_filter.mp hp).2
    cases hxb : x b
    · simp
    · simp [hfeas b p hbp hxb]

/-- Every infeasible configuration has at least `1` smoothness violation (`C_s(x) ≥ 1`). -/
theorem one_le_miningSmoothness_of_not_feasible {W H : ℕ} {x : ExcavatableBlock W H → Bool}
    (hnot : ¬ MiningFeasible x) : 1 ≤ miningSmoothness x := by
  unfold MiningFeasible at hnot
  push Not at hnot
  rcases hnot with ⟨b, p, hbp, hxb, hxp⟩
  have hxp_f : x p = false := by
    cases h : x p
    · rfl
    · exact (hxp h).elim
  have hterm : bitVal (x b) * (1 - bitVal (x p)) = 1 := by
    simp [hxb, hxp_f]
  unfold miningSmoothness
  have hinner :
      bitVal (x b) * (1 - bitVal (x p)) ≤
        ∑ q ∈ Finset.univ.filter (IsParent b), bitVal (x b) * (1 - bitVal (x q)) :=
    Finset.single_le_sum (fun q _ ↦
      mul_nonneg (bitVal_nonneg _) (sub_nonneg.mpr (bitVal_le_one _)))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hbp⟩)
  let g : ExcavatableBlock W H → ℝ := fun b' ↦
    ∑ q ∈ Finset.univ.filter (IsParent b'), bitVal (x b') * (1 - bitVal (x q))
  have houter : g b ≤ ∑ b' : ExcavatableBlock W H, g b' :=
    Finset.single_le_sum (f := g) (fun b' _ ↦ Finset.sum_nonneg fun q _ ↦
      mul_nonneg (bitVal_nonneg _) (sub_nonneg.mpr (bitVal_le_one _))) (Finset.mem_univ b)
  linarith

/-- On feasible configurations, the penalized cost equals `-C_p(x)` independently of `λ`. -/
theorem miningPenalizedCost_eq_of_feasible {W H : ℕ} (w : ExcavatableBlock W H → ℝ) (lam : ℝ)
    {x : ExcavatableBlock W H → Bool} (hx : MiningFeasible x) :
    miningPenalizedCost w lam x = -miningProfit w x := by
  rw [miningPenalizedCost, (miningSmoothness_eq_zero_iff x).mpr hx, mul_zero, add_zero]

/-- Exact penalty threshold theorem (quantifying Section 2.2 & Eq. 17): whenever
`λ > ∑ b, max (w b) 0`, every global minimizer of `C(x) = -C_p(x) + λ C_s(x)` is automatically
`45°`-slope-feasible and maximizes profit `C_p(x)` over all feasible configurations. -/
theorem exact_penalty_threshold {W H : ℕ} (w : ExcavatableBlock W H → ℝ) {lam : ℝ}
    (hlam : ∑ b : ExcavatableBlock W H, max (w b) 0 < lam)
    {xstar : ExcavatableBlock W H → Bool}
    (hmin : ∀ y : ExcavatableBlock W H → Bool,
      miningPenalizedCost w lam xstar ≤ miningPenalizedCost w lam y) :
    MiningFeasible xstar ∧ ∀ y, MiningFeasible y → miningProfit w y ≤ miningProfit w xstar := by
  have hlam_pos : 0 < lam :=
    lt_of_le_of_lt (Finset.sum_nonneg fun b _ ↦ le_max_right (w b) 0) hlam
  have hfeas : MiningFeasible xstar := by
    by_contra hnot
    have hsmooth : 1 ≤ miningSmoothness xstar := one_le_miningSmoothness_of_not_feasible hnot
    have hprof_le : miningProfit w xstar ≤ ∑ b : ExcavatableBlock W H, max (w b) 0 := by
      rw [miningProfit, linearObj_eq_sum]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      cases xstar b <;> simp
    have hcost_empty : miningPenalizedCost w lam (fun _ ↦ false) = 0 := by
      rw [miningPenalizedCost_eq_of_feasible w lam (miningFeasible_empty W H), miningProfit_empty,
        neg_zero]
    have hle := hmin (fun _ ↦ false)
    rw [hcost_empty, miningPenalizedCost] at hle
    have hmul : lam ≤ lam * miningSmoothness xstar := by nlinarith
    linarith
  refine ⟨hfeas, fun y hy ↦ ?_⟩
  have hle := hmin y
  rw [miningPenalizedCost_eq_of_feasible w lam hfeas,
    miningPenalizedCost_eq_of_feasible w lam hy] at hle
  linarith

/-- Small-`λ` penalty failure witness (motivating Section 2.2's penalty-free postselection):
on a `3 × 2` mine with overburden `-2` on the top row and ore `+4` at `(1, 1)`, every feasible
configuration has profit `≤ 0`, yet for any `λ < 4 / 3` the infeasible excavation `{(1, 1)}`
achieves strictly negative penalized cost `-4 + 3 λ < 0`. -/
theorem penalty_fails_small_lambda_witness {lam : ℝ} (hlam : lam < 4 / 3) :
    let w : ExcavatableBlock 3 2 → ℝ := fun b ↦ if b.1.1.1 = 1 then 4 else -2
    let xBad : ExcavatableBlock 3 2 → Bool := fun b ↦ decide (b.1.1.1 = 1)
    ¬ MiningFeasible xBad ∧
      (∀ y : ExcavatableBlock 3 2 → Bool, MiningFeasible y → miningProfit w y ≤ 0) ∧
      miningPenalizedCost w lam xBad < miningPenalizedCost w lam (fun _ ↦ false) := by
  intro w xBad
  let b00 : ExcavatableBlock 3 2 := mkBlock 0 0 (by omega) (by omega) (by omega) (by omega)
  let b01 : ExcavatableBlock 3 2 := mkBlock 0 1 (by omega) (by omega) (by omega) (by omega)
  let b02 : ExcavatableBlock 3 2 := mkBlock 0 2 (by omega) (by omega) (by omega) (by omega)
  let b11 : ExcavatableBlock 3 2 := mkBlock 1 1 (by omega) (by omega) (by omega) (by omega)
  have huniv : (Finset.univ : Finset (ExcavatableBlock 3 2)) = {b00, b01, b02, b11} := by
    ext ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨h1, h2⟩⟩
    dsimp only at h1 h2
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    change mkBlock r c hr hc h1 h2 = b00 ∨ mkBlock r c hr hc h1 h2 = b01 ∨
      mkBlock r c hr hc h1 h2 = b02 ∨ mkBlock r c hr hc h1 h2 = b11
    simp only [b00, b01, b02, b11, mkBlock_eq_iff]
    omega
  have hne : b00 ∉ ({b01, b02, b11} : Finset _) ∧ b01 ∉ ({b02, b11} : Finset _) ∧
      b02 ≠ b11 := by
    refine ⟨?_, ?_, ?_⟩ <;> decide
  have hnot_feas : ¬ MiningFeasible xBad := by
    intro hf
    have hp : IsParent b11 b00 := by simp [IsParent, b11, b00, mkBlock]
    have h1 := hf b11 b00 hp (by simp [xBad, b11, mkBlock])
    simp [xBad, b00, mkBlock] at h1
  have hfeas_le : ∀ y : ExcavatableBlock 3 2 → Bool, MiningFeasible y → miningProfit w y ≤ 0 := by
    intro y hy
    rw [miningProfit, linearObj_eq_sum, huniv,
      Finset.sum_insert hne.1, Finset.sum_insert hne.2.1, Finset.sum_pair hne.2.2]
    have hw : w b00 = -2 ∧ w b01 = -2 ∧ w b02 = -2 ∧ w b11 = 4 := ⟨rfl, rfl, rfl, rfl⟩
    rw [hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]
    cases hb11 : y b11
    · have h0 := bitVal_nonneg (y b00)
      have h1 := bitVal_nonneg (y b01)
      have h2 := bitVal_nonneg (y b02)
      simp only [bitVal_false, mul_zero, add_zero]
      linarith
    · have hp0 : y b00 = true := hy b11 b00 (by simp [IsParent, b11, b00, mkBlock]) hb11
      have hp1 : y b01 = true := hy b11 b01 (by simp [IsParent, b11, b01, mkBlock]) hb11
      have hp2 : y b02 = true := hy b11 b02 (by simp [IsParent, b11, b02, mkBlock]) hb11
      simp only [hp0, hp1, hp2, bitVal_true, mul_one]
      norm_num
  have hbad_prof : miningProfit w xBad = 4 := by
    rw [miningProfit, linearObj_eq_sum, huniv,
      Finset.sum_insert hne.1, Finset.sum_insert hne.2.1, Finset.sum_pair hne.2.2]
    have hx : xBad b00 = false ∧ xBad b01 = false ∧ xBad b02 = false ∧ xBad b11 = true :=
      ⟨rfl, rfl, rfl, rfl⟩
    have hw : w b00 = -2 ∧ w b01 = -2 ∧ w b02 = -2 ∧ w b11 = 4 := ⟨rfl, rfl, rfl, rfl⟩
    simp [hx, hw]
  have hbad_smooth : miningSmoothness xBad = 3 := by
    have hb11_par : Finset.univ.filter (IsParent b11) = {b00, b01, b02} := by
      ext p
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hp_mem : p ∈ ({b00, b01, b02, b11} : Finset _) := by
        rw [← huniv]; exact Finset.mem_univ p
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem ⊢
      rcases hp_mem with rfl | rfl | rfl | rfl <;> decide
    have hsum4 : ∀ f : ExcavatableBlock 3 2 → ℝ,
        ∑ b : ExcavatableBlock 3 2, f b = f b00 + (f b01 + (f b02 + f b11)) := fun f ↦ by
      rw [huniv, Finset.sum_insert hne.1, Finset.sum_insert hne.2.1, Finset.sum_pair hne.2.2]
    unfold miningSmoothness
    rw [hsum4]
    have h0 : xBad b00 = false := rfl
    have h1 : xBad b01 = false := rfl
    have h2 : xBad b02 = false := rfl
    have h3 : xBad b11 = true := rfl
    rw [h0, h1, h2, h3, hb11_par]
    have hne' : b00 ∉ ({b01, b02} : Finset _) ∧ b01 ≠ b02 := by refine ⟨?_, ?_⟩ <;> decide
    simp only [bitVal_false, zero_mul, Finset.sum_const_zero, zero_add, bitVal_true, one_mul,
      Finset.sum_insert hne'.1, Finset.sum_pair hne'.2, h0, h1, h2, sub_zero]
    norm_num
  refine ⟨hnot_feas, hfeas_le, ?_⟩
  rw [miningPenalizedCost, hbad_prof, hbad_smooth,
    miningPenalizedCost_eq_of_feasible w lam (miningFeasible_empty 3 2), miningProfit_empty]
  linarith

/-! ### Planar 2D PEPS tensor network construction (Section 3.2, Eqs. 20–26, Fig. 3) -/

/-- The two auxiliary constraint tensor species of Eqs. (25)–(26) (`main.tex:233-234`):
- `r1`: 4-index interior plaquette tensor `R^{[1]}_{β_1 β_2 β_3 β_4}` (7 nonzero entries),
- `r2`: 3-index boundary plaquette tensor `R^{[2]}_{β_1 β_2 β_3}` (5 nonzero entries). -/
inductive MiningRel : Type
  | r1
  | r2
  deriving DecidableEq

/-- Exact Boolean semantics of `R^{[1]}` and `R^{[2]}` (Eqs. 25–26, `main.tex:233-234`). -/
@[expose]
def miningPEPSSem : MiningRel → List Bool → Bool
  | .r1, [b1, b2, b3, b4] => !(b3 || b4) || (b1 && b2)
  | .r2, [b1, b2, b3] => !b3 || (b1 && b2)
  | _, _ => false

/-- Exact verification of Eq. (25) (`main.tex:233`): `R^{[1]}_{β_1 β_2 β_3 β_4} = 1` on precisely
the 7 tuples `1111, 1110, 1101, 1100, 1000, 0100, 0000` and `0` on the other 9 tuples. -/
theorem r1_nonzero_iff (b1 b2 b3 b4 : Bool) :
    miningPEPSSem .r1 [b1, b2, b3, b4] = true ↔
      (b1, b2, b3, b4) = (true, true, true, true) ∨
      (b1, b2, b3, b4) = (true, true, true, false) ∨
      (b1, b2, b3, b4) = (true, true, false, true) ∨
      (b1, b2, b3, b4) = (true, true, false, false) ∨
      (b1, b2, b3, b4) = (true, false, false, false) ∨
      (b1, b2, b3, b4) = (false, true, false, false) ∨
      (b1, b2, b3, b4) = (false, false, false, false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

/-- `R^{[1]}` has exactly `7` nonzero entries out of `16`. -/
theorem r1_support_card :
    (Finset.univ.filter fun t : Bool × Bool × Bool × Bool ↦
      miningPEPSSem .r1 [t.1, t.2.1, t.2.2.1, t.2.2.2] = true).card = 7 := by
  decide

/-- Exact verification of Eq. (26) (`main.tex:234`): `R^{[2]}_{β_1 β_2 β_3} = 1` on precisely the
5 tuples `111, 110, 100, 010, 000` and `0` on the other 3 tuples. -/
theorem r2_nonzero_iff (b1 b2 b3 : Bool) :
    miningPEPSSem .r2 [b1, b2, b3] = true ↔
      (b1, b2, b3) = (true, true, true) ∨
      (b1, b2, b3) = (true, true, false) ∨
      (b1, b2, b3) = (true, false, false) ∨
      (b1, b2, b3) = (false, true, false) ∨
      (b1, b2, b3) = (false, false, false) := by
  cases b1 <;> cases b2 <;> cases b3 <;> decide

/-- `R^{[2]}` has exactly `5` nonzero entries out of `8`. -/
theorem r2_support_card :
    (Finset.univ.filter fun t : Bool × Bool × Bool ↦
      miningPEPSSem .r2 [t.1, t.2.1, t.2.2] = true).card = 5 := by
  decide

/-- Helper: plaquette constraint at level `r` (connecting row `r` to row `r + 1`) and horizontal
plaquette index `k` (`r ≤ k ≤ W - 2 - r`). -/
@[expose]
def miningPlaquette (W H r k : ℕ) (hr : r + 1 < H) (hW : 2 * (r + 1) < W)
    (hk1 : r ≤ k) (hk2 : k + r + 1 < W) :
    Constraint MiningRel (ExcavatableBlock W H) :=
  let pL : ExcavatableBlock W H :=
    mkBlock r k (by omega) (by omega) hk1 (by omega)
  let pR : ExcavatableBlock W H :=
    mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)
  if hL : k = r then
    let cR : ExcavatableBlock W H :=
      mkBlock (r + 1) (k + 1) hr (by omega) (by omega) (by omega)
    ⟨.r2, [pL, pR, cR]⟩
  else if hR : k + r + 2 = W then
    let cL : ExcavatableBlock W H :=
      mkBlock (r + 1) k hr (by omega) (by omega) (by omega)
    ⟨.r2, [pL, pR, cL]⟩
  else
    let cL : ExcavatableBlock W H :=
      mkBlock (r + 1) k hr (by omega) (by omega) (by omega)
    let cR : ExcavatableBlock W H :=
      mkBlock (r + 1) (k + 1) hr (by omega) (by omega) (by omega)
    ⟨.r1, [pL, pR, cL, cR]⟩

/-- List of all plaquette constraints in row transition `r → r + 1` (when `r + 1 < H` and
`2 * (r + 1) < W`). -/
@[expose]
def miningRowPlaquettes (W H r : ℕ) : List (Constraint MiningRel (ExcavatableBlock W H)) :=
  if h : r + 1 < H ∧ 2 * (r + 1) < W then
    (List.finRange (W - 2 * r - 1)).map fun j ↦
      miningPlaquette W H r (r + j.1) h.1 h.2 (by omega) (by have := j.2; omega)
  else
    []

/-- The complete planar 2D PEPS CSP encoding all `45°` slope constraints on a `W × H` mine
using only `R^{[1]}` (interior) and `R^{[2]}` (boundary) local tensors (Section 3.2, Fig. 3). -/
@[expose]
def miningPEPSCSP (W H : ℕ) : CSP MiningRel (ExcavatableBlock W H) :=
  (List.finRange H).flatMap fun r ↦ miningRowPlaquettes W H r.1

/-- Membership characterization of constraints in `miningPEPSCSP W H`. -/
private theorem mem_miningPEPSCSP_iff {W H : ℕ}
    {ctr : Constraint MiningRel (ExcavatableBlock W H)} :
    ctr ∈ miningPEPSCSP W H ↔
      ∃ (r k : ℕ) (hr : r + 1 < H) (hW : 2 * (r + 1) < W) (hk1 : r ≤ k) (hk2 : k + r + 1 < W),
        ctr = miningPlaquette W H r k hr hW hk1 hk2 := by
  unfold miningPEPSCSP
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨r, _, hctr⟩
    unfold miningRowPlaquettes at hctr
    split_ifs at hctr with h
    · rw [List.mem_map] at hctr
      rcases hctr with ⟨j, _, rfl⟩
      exact ⟨r.1, r.1 + j.1, h.1, h.2, by omega, by have := j.2; omega, rfl⟩
    · simp at hctr
  · rintro ⟨r, k, hr, hW, hk1, hk2, rfl⟩
    refine ⟨⟨r, by omega⟩, List.mem_finRange _, ?_⟩
    unfold miningRowPlaquettes
    dsimp only
    split_ifs with hcond
    · rw [List.mem_map]
      refine ⟨⟨k - r, by omega⟩, List.mem_finRange _, ?_⟩
      have hadd : r + (k - r) = k := by omega
      congr 1
    · exact (hcond ⟨hr, hW⟩).elim

/-- Satisfaction of a single plaquette `miningPlaquette W H r k` implies its parent conditions,
and conversely is implied by `MiningFeasible x`. -/
private theorem miningPlaquette_eval_iff {W H r k : ℕ} (hr : r + 1 < H) (hW : 2 * (r + 1) < W)
    (hk1 : r ≤ k) (hk2 : k + r + 1 < W) (x : ExcavatableBlock W H → Bool) :
    (miningPlaquette W H r k hr hW hk1 hk2).eval miningPEPSSem x = true ↔
      (∀ c : ExcavatableBlock W H, c.1.1.1 = r + 1 → (c.1.2.1 = k ∨ c.1.2.1 = k + 1) →
        x c = true →
          x (mkBlock r k (by omega) (by omega) hk1 (by omega)) = true ∧
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)) = true) := by
  unfold miningPlaquette
  dsimp only
  split_ifs with hL hR
  · simp only [Constraint.eval, List.map_cons, List.map_nil, miningPEPSSem]
    let cR : ExcavatableBlock W H :=
      mkBlock (r + 1) (k + 1) hr (by omega) (by omega) (by omega)
    constructor
    · intro hsat c hcr hcc hxc
      have hcc_eq : c = cR := by
        rcases hcc with hck | hck
        · exfalso; have := c.2.1; omega
        · exact Subtype.ext (Prod.ext (Fin.ext hcr) (Fin.ext hck))
      subst hcc_eq
      change (!x cR ||
        (x (mkBlock r k (by omega) (by omega) hk1 (by omega)) &&
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)))) = true at hsat
      rw [hxc] at hsat
      simpa using hsat
    · intro hall
      change (!x cR ||
        (x (mkBlock r k (by omega) (by omega) hk1 (by omega)) &&
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)))) = true
      cases h3 : x cR
      · simp
      · have h := hall cR rfl (Or.inr rfl) h3
        simp [h.1, h.2]
  · simp only [Constraint.eval, List.map_cons, List.map_nil, miningPEPSSem]
    let cL : ExcavatableBlock W H :=
      mkBlock (r + 1) k hr (by omega) (by omega) (by omega)
    constructor
    · intro hsat c hcr hcc hxc
      have hcc_eq : c = cL := by
        rcases hcc with hck | hck
        · exact Subtype.ext (Prod.ext (Fin.ext hcr) (Fin.ext hck))
        · exfalso; have := c.2.2; omega
      subst hcc_eq
      change (!x cL ||
        (x (mkBlock r k (by omega) (by omega) hk1 (by omega)) &&
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)))) = true at hsat
      rw [hxc] at hsat
      simpa using hsat
    · intro hall
      change (!x cL ||
        (x (mkBlock r k (by omega) (by omega) hk1 (by omega)) &&
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)))) = true
      cases h3 : x cL
      · simp
      · have h := hall cL rfl (Or.inl rfl) h3
        simp [h.1, h.2]
  · simp only [Constraint.eval, List.map_cons, List.map_nil, miningPEPSSem]
    let cL : ExcavatableBlock W H :=
      mkBlock (r + 1) k hr (by omega) (by omega) (by omega)
    let cR : ExcavatableBlock W H :=
      mkBlock (r + 1) (k + 1) hr (by omega) (by omega) (by omega)
    constructor
    · intro hsat c hcr hcc hxc
      change (!(x cL || x cR) ||
        (x (mkBlock r k (by omega) (by omega) hk1 (by omega)) &&
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)))) = true at hsat
      rcases hcc with hck | hck
      · have heq : c = cL := Subtype.ext (Prod.ext (Fin.ext hcr) (Fin.ext hck))
        subst heq
        rw [hxc] at hsat
        simpa using hsat
      · have heq : c = cR := Subtype.ext (Prod.ext (Fin.ext hcr) (Fin.ext hck))
        subst heq
        rw [hxc] at hsat
        simpa using hsat
    · intro hall
      change (!(x cL || x cR) ||
        (x (mkBlock r k (by omega) (by omega) hk1 (by omega)) &&
          x (mkBlock r (k + 1) (by omega) (by omega) (by omega) (by omega)))) = true
      cases h3 : x cL <;> cases h4 : x cR
      · simp
      · have h := hall cR rfl (Or.inr rfl) h4
        simp [h.1, h.2]
      · have h := hall cL rfl (Or.inl rfl) h3
        simp [h.1, h.2]
      · have h := hall cL rfl (Or.inl rfl) h3
        simp [h.1, h.2]

/-- Exact equivalence of the planar 2D PEPS with the 3-parent `45°` slope constraint for EVERY
`W, H : ℕ` (Section 3.2, `main.tex:225-240`). -/
theorem miningPEPSCSP_eval_iff_feasible (W H : ℕ) (x : ExcavatableBlock W H → Bool) :
    (miningPEPSCSP W H).eval miningPEPSSem x = true ↔ MiningFeasible x := by
  rw [CSP.eval, List.all_eq_true]
  constructor
  · intro hall b p hbp hxb
    rcases hbp with ⟨hrow, hcol⟩
    have hr : p.1.1.1 + 1 < H := by have := b.1.1.2; omega
    have hW : 2 * (p.1.1.1 + 1) < W := by have := b.2.1; have := b.2.2; omega
    rcases hcol with hL | hM | hR
    · have hk1 : p.1.1.1 ≤ p.1.2.1 := p.2.1
      have hk2 : p.1.2.1 + p.1.1.1 + 1 < W := by have := b.2.2; omega
      have hmem : miningPlaquette W H p.1.1.1 p.1.2.1 hr hW hk1 hk2 ∈ miningPEPSCSP W H :=
        mem_miningPEPSCSP_iff.mpr ⟨p.1.1.1, p.1.2.1, hr, hW, hk1, hk2, rfl⟩
      have hsat := (miningPlaquette_eval_iff hr hW hk1 hk2 x).mp (hall _ hmem)
      have hres := hsat b hrow.symm (Or.inr hL.symm) hxb
      have hp_eq : mkBlock p.1.1.1 p.1.2.1 (by omega) (by omega) hk1 (by omega) = p :=
        Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      rw [hp_eq] at hres
      exact hres.1
    · have hk1 : p.1.1.1 ≤ p.1.2.1 := p.2.1
      have hk2 : p.1.2.1 + p.1.1.1 + 1 < W := by have := b.2.2; omega
      have hmem : miningPlaquette W H p.1.1.1 p.1.2.1 hr hW hk1 hk2 ∈ miningPEPSCSP W H :=
        mem_miningPEPSCSP_iff.mpr ⟨p.1.1.1, p.1.2.1, hr, hW, hk1, hk2, rfl⟩
      have hsat := (miningPlaquette_eval_iff hr hW hk1 hk2 x).mp (hall _ hmem)
      have hres := hsat b hrow.symm (Or.inl hM.symm) hxb
      have hp_eq : mkBlock p.1.1.1 p.1.2.1 (by omega) (by omega) hk1 (by omega) = p :=
        Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext rfl))
      rw [hp_eq] at hres
      exact hres.1
    · have hk1 : p.1.1.1 ≤ b.1.2.1 := by have := b.2.1; omega
      have hk2 : b.1.2.1 + p.1.1.1 + 1 < W := by have := b.2.2; omega
      have hmem : miningPlaquette W H p.1.1.1 b.1.2.1 hr hW hk1 hk2 ∈ miningPEPSCSP W H :=
        mem_miningPEPSCSP_iff.mpr ⟨p.1.1.1, b.1.2.1, hr, hW, hk1, hk2, rfl⟩
      have hsat := (miningPlaquette_eval_iff hr hW hk1 hk2 x).mp (hall _ hmem)
      have hres := hsat b hrow.symm (Or.inl rfl) hxb
      have hp_eq : mkBlock p.1.1.1 (b.1.2.1 + 1) (by omega) (by omega) (by omega) (by omega) = p :=
        Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext hR.symm))
      rw [hp_eq] at hres
      exact hres.2
  · intro hfeas ctr hctr
    rcases mem_miningPEPSCSP_iff.mp hctr with ⟨r, k, hr, hW, hk1, hk2, rfl⟩
    rw [miningPlaquette_eval_iff hr hW hk1 hk2 x]
    intro c hcr hcc hxc
    constructor
    · apply hfeas c _ _ hxc
      refine ⟨hcr.symm, ?_⟩
      rcases hcc with hck | hck
      · exact Or.inr (Or.inl hck.symm)
      · exact Or.inl hck.symm
    · apply hfeas c _ _ hxc
      refine ⟨hcr.symm, ?_⟩
      rcases hcc with hck | hck
      · exact Or.inr (Or.inr (by simp [mkBlock]; omega))
      · exact Or.inr (Or.inl (by simp [mkBlock]; omega))

/-- `cspFeasibleSet` of the planar PEPS coincides identically with `miningFeasibleSet W H`. -/
theorem cspFeasibleSet_miningPEPSCSP (W H : ℕ) :
    cspFeasibleSet (miningPEPSCSP W H) miningPEPSSem = miningFeasibleSet W H := by
  ext x
  rw [mem_cspFeasibleSet, mem_miningFeasibleSet, miningPEPSCSP_eval_iff_feasible]

/-- Exact PEPS contraction theorem for a `W × H` open-pit mine: contracting all virtual bonds
yields `1` iff `x` satisfies the `45°` slope constraint and `0` otherwise. -/
theorem miningPEPS_contraction_eq (W H : ℕ) (x : ExcavatableBlock W H → Bool) :
    (cspTensorNetwork (miningPEPSCSP W H) miningPEPSSem x).contraction =
      if MiningFeasible x then 1 else 0 := by
  rw [cspTensorNetwork_contraction]
  by_cases hx : MiningFeasible x
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
      ite_eq_left_iff.mpr fun h ↦ (h ((miningPEPSCSP_eval_iff_feasible W H x).mpr hx)).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
      ite_eq_right_iff.mpr fun h ↦ (hx ((miningPEPSCSP_eval_iff_feasible W H x).mp h)).elim]

/-- The contracted 2D PEPS quantum state equals the projected uniform superposition over all
`45°`-slope-feasible mining patterns. -/
theorem miningPEPSState_eq_projected (W H : ℕ) :
    cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem =
      feasibleProjector (miningFeasibleSet W H) uniformSuperposition := by
  rw [cspTensorNetworkState_eq_projected, cspFeasibleSet_miningPEPSCSP]

/-- Helper: every constraint in `miningPEPSCSP W H` has scope length `3` or `4` (hence `≤ 4`). -/
private theorem miningPlaquette_scope_le_four {W H r k : ℕ} (hr : r + 1 < H) (hW : 2 * (r + 1) < W)
    (hk1 : r ≤ k) (hk2 : k + r + 1 < W) :
    (miningPlaquette W H r k hr hW hk1 hk2).scope.length ≤ 4 := by
  unfold miningPlaquette
  split_ifs <;> simp

/-- Helper: a block `b` appears only in plaquettes with
`(r, k) ∈ {(b.r, b.c - 1), (b.r, b.c), (b.r - 1, b.c - 1), (b.r - 1, b.c)}`. -/
private theorem miningPlaquette_mem_scope_imp {W H r k : ℕ} (hr : r + 1 < H) (hW : 2 * (r + 1) < W)
    (hk1 : r ≤ k) (hk2 : k + r + 1 < W) {b : ExcavatableBlock W H}
    (hb : b ∈ (miningPlaquette W H r k hr hW hk1 hk2).scope) :
    (r = b.1.1.1 ∨ r + 1 = b.1.1.1) ∧ (k = b.1.2.1 ∨ k + 1 = b.1.2.1) := by
  unfold miningPlaquette at hb
  split_ifs at hb <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false] at hb;
     rcases hb with rfl | rfl | rfl | rfl <;> simp [mkBlock])

/-- Helper: every plaquette scope has pairwise distinct blocks. -/
private theorem miningPlaquette_scope_nodup {W H r k : ℕ} (hr : r + 1 < H) (hW : 2 * (r + 1) < W)
    (hk1 : r ≤ k) (hk2 : k + r + 1 < W) :
    (miningPlaquette W H r k hr hW hk1 hk2).scope.Nodup := by
  unfold miningPlaquette
  split_ifs <;> simp [mkBlock_eq_iff]

/-- Helper: all plaquettes in `miningPEPSCSP W H` are pairwise distinct. -/
private theorem miningPEPSCSP_nodup (W H : ℕ) : (miningPEPSCSP W H).Nodup := by
  unfold miningPEPSCSP
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro r _
    unfold miningRowPlaquettes
    split_ifs with h
    · rw [List.nodup_map_iff_inj_on (List.nodup_finRange _)]
      intro j1 _ j2 _ heq
      have hhead := congrArg (fun c : Constraint MiningRel (ExcavatableBlock W H) ↦
        (c.scope.head?).map fun b ↦ b.1.2.1) heq
      have hcol : ∀ (j : Fin (W - 2 * r.1 - 1)),
          ((miningPlaquette W H r.1 (r.1 + j.1) h.1 h.2 (by omega)
            (by have := j.2; omega)).scope.head?).map (fun b ↦ b.1.2.1) = some (r.1 + j.1) := by
        intro j
        unfold miningPlaquette
        split_ifs <;> rfl
      rw [hcol j1, hcol j2] at hhead
      exact Fin.ext (by injection hhead with h'; omega)
    · exact List.nodup_nil
  · refine (List.nodup_finRange H).pairwise_of_forall_ne fun r1 _ r2 _ hne ↦ ?_
    intro ctr h1 h2
    have hrow : ∀ r : Fin H, ctr ∈ miningRowPlaquettes W H r.1 →
        (ctr.scope.head?).map (fun b ↦ b.1.1.1) = some r.1 := by
      intro r hr
      unfold miningRowPlaquettes at hr
      split_ifs at hr with h
      · rw [List.mem_map] at hr
        rcases hr with ⟨j, _, rfl⟩
        unfold miningPlaquette
        split_ifs <;> rfl
      · simp at hr
    have e1 := hrow r1 h1
    have e2 := hrow r2 h2
    rw [e1] at e2
    exact hne (Fin.ext (Option.some.inj e2))

/-- Universal constant-degree bound for the 2D open-pit mining PEPS (Section 3.2,
`main.tex:227-240`): for every mine size `W × H`, every vertex in
`cspTensorNetwork (miningPEPSCSP W H) miningPEPSSem` has virtual degree at most `4`
(`MaxDegreeLE 4`: every `R`-tensor has order `3` or `4`, and every `T`-tensor has at most `4`
virtual bonds, matching `T^{[5]}` in Eq. 24). -/
theorem miningPEPS_maxDegreeLE_four (W H : ℕ) (x : ExcavatableBlock W H → Bool) :
    (cspTensorNetwork (miningPEPSCSP W H) miningPEPSSem x).MaxDegreeLE 4 := by
  apply cspTensorNetwork_maxDegreeLE
  · intro b
    let key : IncidenceEdge (miningPEPSCSP W H) → Bool × Bool := fun e ↦
      match ((miningPEPSCSP W H).get e.1).scope.head? with
      | some pL => (decide (pL.1.1.1 = b.1.1.1), decide (pL.1.2.1 = b.1.2.1))
      | none => (false, false)
    have hcard_target : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    rw [← hcard_target]
    refine Finset.card_le_card_of_injOn key (fun _ _ ↦ Finset.mem_univ _) ?_
    intro e1 he1 e2 he2 hkey
    rw [Finset.mem_coe, Finset.mem_filter] at he1 he2
    have h1 := he1.2
    have h2 := he2.2
    have hm1 := mem_miningPEPSCSP_iff.mp (List.get_mem (miningPEPSCSP W H) e1.1)
    have hm2 := mem_miningPEPSCSP_iff.mp (List.get_mem (miningPEPSCSP W H) e2.1)
    rcases hm1 with ⟨r1, k1, hr1, hW1, hk11, hk12, hctr1⟩
    rcases hm2 with ⟨r2, k2, hr2, hW2, hk21, hk22, hctr2⟩
    have hhead : ∀ (r k : ℕ) (hr : r + 1 < H) (hW : 2 * (r + 1) < W)
        (hk1 : r ≤ k) (hk2 : k + r + 1 < W),
        ∃ pL, (miningPlaquette W H r k hr hW hk1 hk2).scope.head? = some pL ∧
          pL.1.1.1 = r ∧ pL.1.2.1 = k := by
      intro r k hr hW hk1 hk2
      unfold miningPlaquette
      split_ifs <;> exact ⟨_, rfl, rfl, rfl⟩
    rcases hhead r1 k1 hr1 hW1 hk11 hk12 with ⟨pL1, hpL1, hr1eq, hk1eq⟩
    rcases hhead r2 k2 hr2 hW2 hk21 hk22 with ⟨pL2, hpL2, hr2eq, hk2eq⟩
    have hb1 : b ∈ (miningPlaquette W H r1 k1 hr1 hW1 hk11 hk12).scope := by
      rw [← hctr1, ← h1, IncidenceEdge.var_eq]; exact List.get_mem _ _
    have hb2 : b ∈ (miningPlaquette W H r2 k2 hr2 hW2 hk21 hk22).scope := by
      rw [← hctr2, ← h2, IncidenceEdge.var_eq]; exact List.get_mem _ _
    have hcoord1 := miningPlaquette_mem_scope_imp hr1 hW1 hk11 hk12 hb1
    have hcoord2 := miningPlaquette_mem_scope_imp hr2 hW2 hk21 hk22 hb2
    simp only [key, hctr1, hctr2, hpL1, hpL2, hr1eq, hk1eq, hr2eq, hk2eq, Prod.mk.injEq,
      decide_eq_decide] at hkey
    have hr_eq : r1 = r2 := by omega
    have hk_eq : k1 = k2 := by omega
    subst hr_eq; subst hk_eq
    have hctr_eq : (miningPEPSCSP W H).get e1.1 = (miningPEPSCSP W H).get e2.1 := by
      rw [hctr1, hctr2]
    have hc_eq : e1.1 = e2.1 :=
      (List.nodup_iff_injective_get.mp (miningPEPSCSP_nodup W H)) hctr_eq
    rcases e1 with ⟨c1, p1⟩
    rcases e2 with ⟨c2, p2⟩
    dsimp only at hc_eq
    subst hc_eq
    congr 1
    have hnd : ((miningPEPSCSP W H).get c1).scope.Nodup := by
      rw [hctr1]; exact miningPlaquette_scope_nodup hr1 hW1 hk11 hk12
    have hget_eq : ((miningPEPSCSP W H).get c1).scope.get p1 =
        ((miningPEPSCSP W H).get c1).scope.get p2 := by
      rw [← IncidenceEdge.var_eq ⟨c1, p1⟩, ← IncidenceEdge.var_eq ⟨c1, p2⟩, h1, h2]
    exact (List.nodup_iff_injective_get.mp hnd) hget_eq
  · intro c
    rcases mem_miningPEPSCSP_iff.mp (List.get_mem (miningPEPSCSP W H) c) with
      ⟨r, k, hr, hW, hk1, hk2, hctr⟩
    rw [hctr]
    exact miningPlaquette_scope_le_four hr hW hk1 hk2

/-! ### Complete verification of the `5 × 3` open-pit mine example (Eqs. 20–26, Fig. 3) -/

/-- The `5 × 3` open-pit mine has exactly `9` excavatable blocks (`5 + 3 + 1 = 9`, Fig. 3(a)). -/
theorem mine5x3_card_excavatable : Fintype.card (ExcavatableBlock 5 3) = 9 := by
  decide

/-- The `5 × 3` PEPS has exactly `6` auxiliary plaquette tensors: `2` of type `R^{[1]}` and `4`
of type `R^{[2]}` (Fig. 3(b)–(c)). -/
theorem mine5x3_plaquettes_count :
    (miningPEPSCSP 5 3).length = 6 ∧
      ((miningPEPSCSP 5 3).filter fun c ↦ c.rel == .r1).length = 2 ∧
      ((miningPEPSCSP 5 3).filter fun c ↦ c.rel == .r2).length = 4 := by
  decide

/-- Exact virtual-bond degree of every one of the `9` excavatable blocks in the `5 × 3` mine,
matching the tensor orders in Eqs. (20)–(24) (`main.tex:228-232`):
- `(0,0), (0,4)` have virtual degree `1` (order-2 tensor `T^{[1]}`),
- `(0,1), (0,2), (0,3)` have virtual degree `2` (order-3 tensor `T^{[3]}`),
- `(2,2)` has virtual degree `2` (order-3 tensor `T^{[4]}`),
- `(1,1), (1,3)` have virtual degree `3` (order-4 tensor `T^{[2]}`),
- `(1,2)` has virtual degree `4` (order-5 tensor `T^{[5]}`). -/
theorem mine5x3_virtual_degrees :
    let deg (b : ExcavatableBlock 5 3) : ℕ :=
      ((miningPEPSCSP 5 3).flatMap fun c ↦ c.scope).count b
    deg (mkBlock 0 0 (by omega) (by omega) (by omega) (by omega)) = 1 ∧
    deg (mkBlock 0 4 (by omega) (by omega) (by omega) (by omega)) = 1 ∧
    deg (mkBlock 0 1 (by omega) (by omega) (by omega) (by omega)) = 2 ∧
    deg (mkBlock 0 2 (by omega) (by omega) (by omega) (by omega)) = 2 ∧
    deg (mkBlock 0 3 (by omega) (by omega) (by omega) (by omega)) = 2 ∧
    deg (mkBlock 2 2 (by omega) (by omega) (by omega) (by omega)) = 2 ∧
    deg (mkBlock 1 1 (by omega) (by omega) (by omega) (by omega)) = 3 ∧
    deg (mkBlock 1 3 (by omega) (by omega) (by omega) (by omega)) = 3 ∧
    deg (mkBlock 1 2 (by omega) (by omega) (by omega) (by omega)) = 4 := by
  decide

/-- The `5 × 3` mine has exactly `51` `45°`-slope-feasible configurations out of `512`
(`1` with `(2,2)` excavated plus `32 + 4 + 4 + 4 + 2 + 2 + 1 + 1 = 50` with `(2,2)` unexcavated).
-/
theorem mine5x3_feasible_card : (miningFeasibleSet 5 3).card = 51 := by
  -- Biject `miningFeasibleSet 5 3` onto valid tuples `(row0, row1, row2)`
  -- partitioned by `(row2, row1)` (16 fibers of size at most 32).
  let b0 : Fin 5 → ExcavatableBlock 5 3 := fun j ↦
    mkBlock 0 j.1 (by omega) j.2 (by omega) (by have := j.2; omega)
  let b1 : Fin 3 → ExcavatableBlock 5 3 := fun j ↦
    mkBlock 1 (j.1 + 1) (by omega) (by have := j.2; omega) (by omega) (by have := j.2; omega)
  let b2 : ExcavatableBlock 5 3 := mkBlock 2 2 (by omega) (by omega) (by omega) (by omega)
  -- For a given `(r1, r2) : (Fin 3 → Bool) × Bool`, compute the valid surface rows `r0`.
  let validPair : (Fin 5 → Bool) → (Fin 3 → Bool) × Bool → Prop := fun r0 p ↦
    (p.2 = true → p.1 0 = true ∧ p.1 1 = true ∧ p.1 2 = true) ∧
    (p.1 0 = true → r0 0 = true ∧ r0 1 = true ∧ r0 2 = true) ∧
    (p.1 1 = true → r0 1 = true ∧ r0 2 = true ∧ r0 3 = true) ∧
    (p.1 2 = true → r0 2 = true ∧ r0 3 = true ∧ r0 4 = true)
  -- Bijection between `miningFeasibleSet 5 3` and the sigma-sum of fibers over `(r1, r2)`.
  let fiber (p : (Fin 3 → Bool) × Bool) : Finset (Fin 5 → Bool) :=
    Finset.univ.filter fun r0 ↦ validPair r0 p
  have hcard_eq :
      (miningFeasibleSet 5 3).card =
        ∑ p : (Fin 3 → Bool) × Bool, (fiber p).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun x _ ↦ ⟨(fun j ↦ x (b1 j), x b2), fun j ↦ x (b0 j)⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_miningFeasibleSet] at hx
      rw [Finset.mem_sigma]
      refine ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      refine ⟨fun h2 ↦ ⟨hx b2 (b1 0) (by decide) h2, hx b2 (b1 1) (by decide) h2,
          hx b2 (b1 2) (by decide) h2⟩,
        fun h0 ↦ ⟨hx (b1 0) (b0 0) (by decide) h0, hx (b1 0) (b0 1) (by decide) h0,
          hx (b1 0) (b0 2) (by decide) h0⟩,
        fun h1 ↦ ⟨hx (b1 1) (b0 1) (by decide) h1, hx (b1 1) (b0 2) (by decide) h1,
          hx (b1 1) (b0 3) (by decide) h1⟩,
        fun h2 ↦ ⟨hx (b1 2) (b0 2) (by decide) h2, hx (b1 2) (b0 3) (by decide) h2,
          hx (b1 2) (b0 4) (by decide) h2⟩⟩
    · intro x1 _ x2 _ heq
      have hr1 : (fun j ↦ x1 (b1 j)) = (fun j ↦ x2 (b1 j)) :=
        congrArg (fun t ↦ t.1.1) heq
      have hr2 : x1 b2 = x2 b2 := congrArg (fun t ↦ t.1.2) heq
      have hr0 : (fun j ↦ x1 (b0 j)) = (fun j ↦ x2 (b0 j)) :=
        eq_of_heq (Sigma.mk.inj heq).2
      funext ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨h1, h2⟩⟩
      dsimp only at h1 h2
      have hrc : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hrc with rfl | rfl | rfl
      · exact congrFun hr0 ⟨c, hc⟩
      · have heq1 : (⟨(⟨1, hr⟩, ⟨c, hc⟩), ⟨h1, h2⟩⟩ : ExcavatableBlock 5 3) =
            b1 ⟨c - 1, by omega⟩ :=
          Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [b1, mkBlock]; omega)))
        rw [heq1]
        exact congrFun hr1 ⟨c - 1, by omega⟩
      · have heq2 : (⟨(⟨2, hr⟩, ⟨c, hc⟩), ⟨h1, h2⟩⟩ : ExcavatableBlock 5 3) = b2 :=
          Subtype.ext (Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp [b2, mkBlock]; omega)))
        rw [heq2]
        exact hr2
    · intro ⟨⟨r1, r2⟩, r0⟩ hmem
      rw [Finset.mem_sigma, Finset.mem_filter] at hmem
      rcases hmem.2.2 with ⟨hr2_imp, hr10, hr11, hr12⟩
      dsimp only at hr2_imp hr10 hr11 hr12
      let x : ExcavatableBlock 5 3 → Bool := fun b ↦
        if h0 : b.1.1.1 = 0 then r0 b.1.2
        else if h1 : b.1.1.1 = 1 then r1 ⟨b.1.2.1 - 1, by have := b.2.1; have := b.2.2; omega⟩
        else r2
      refine ⟨x, (mem_miningFeasibleSet x).mpr ?_, ?_⟩
      · intro b p hbp hxb
        rcases b with ⟨⟨⟨rb, hrb⟩, ⟨cb, hcb⟩⟩, ⟨hb1, hb2⟩⟩
        rcases p with ⟨⟨⟨rp, hrp⟩, ⟨cp, hcp⟩⟩, ⟨hp1, hp2⟩⟩
        dsimp only at hb1 hb2 hp1 hp2
        unfold IsParent at hbp
        dsimp only at hbp
        have hrb_cases : rb = 1 ∨ rb = 2 := by omega
        rcases hrb_cases with rfl | rfl
        · have hrp0 : rp = 0 := by omega
          subst hrp0
          have hcb_cases : cb = 1 ∨ cb = 2 ∨ cb = 3 := by omega
          rcases hcb_cases with rfl | rfl | rfl
          · have h10 : r1 0 = true := by simpa [x] using hxb
            have hcp_cases : cp = 0 ∨ cp = 1 ∨ cp = 2 := by omega
            rcases hcp_cases with rfl | rfl | rfl <;>
              simp [x, (hr10 h10).1, (hr10 h10).2.1, (hr10 h10).2.2]
          · have h11 : r1 1 = true := by simpa [x] using hxb
            have hcp_cases : cp = 1 ∨ cp = 2 ∨ cp = 3 := by omega
            rcases hcp_cases with rfl | rfl | rfl <;>
              simp [x, (hr11 h11).1, (hr11 h11).2.1, (hr11 h11).2.2]
          · have h12 : r1 2 = true := by simpa [x] using hxb
            have hcp_cases : cp = 2 ∨ cp = 3 ∨ cp = 4 := by omega
            rcases hcp_cases with rfl | rfl | rfl <;>
              simp [x, (hr12 h12).1, (hr12 h12).2.1, (hr12 h12).2.2]
        · have hrp1 : rp = 1 := by omega
          have hcb2 : cb = 2 := by omega
          subst hrp1; subst hcb2
          have h2t : r2 = true := by simpa [x] using hxb
          have hcp_cases : cp = 1 ∨ cp = 2 ∨ cp = 3 := by omega
          rcases hcp_cases with rfl | rfl | rfl <;>
            simp [x, (hr2_imp h2t).1, (hr2_imp h2t).2.1, (hr2_imp h2t).2.2]
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · ext j <;> simp [x, b1, b2, mkBlock]
        · funext j; simp [x, b0, mkBlock]
  rw [hcard_eq]
  -- Each fiber lives in `Fin 5 → Bool` (size `32 ≤ 250`), and there are `16` fibers (`16 ≤ 250`).
  have hfiber_sum :
      (∑ p : (Fin 3 → Bool) × Bool, (fiber p).card) = 51 := by
    decide
  exact hfiber_sum

/-! ### Headline end-to-end PEPS + ITE + readout theorems for 2D open-pit mining -/

/-- Because the empty pit is always feasible with profit `0`, the constrained minimum energy of the
Eq. (4) Hamiltonian `H_w = ∑_i (w_i / 2)(Z_i - I)` is always nonpositive (`≤ 0`), so unconstrained
minimization of `P H_w P` over all nonzero states achieves the exact negated maximum profit
`-max_{x feasible} C_p(x)` (`main.tex:124, 220`). -/
theorem openPitMining_php_groundEnergy (W H : ℕ) (w : ExcavatableBlock W H → ℝ)
    {ψ : EuclideanSpace ℂ (ExcavatableBlock W H → Bool)} (hψ : ψ ≠ 0) :
    -((miningFeasibleSet W H).sup' (miningFeasibleSet_nonempty W H) (miningProfit w)) ≤
      (feasibleProjector (miningFeasibleSet W H) * linearHamiltonianEq4 w *
        feasibleProjector (miningFeasibleSet W H)).rayleighQuotient ψ := by
  set S := miningFeasibleSet W H
  have hS : S.Nonempty := miningFeasibleSet_nonempty W H
  have hneg_inf : -(S.sup' hS (miningProfit w)) = S.inf' hS (fun x ↦ -miningProfit w x) := by
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro x hx
      exact neg_le_neg (Finset.le_sup' (miningProfit w) hx)
    · rw [le_neg, Finset.sup'_le_iff]
      intro x hx
      have hle := Finset.inf'_le (fun y ↦ -miningProfit w y) hx
      linarith
  have hnonpos : S.inf' hS (fun x ↦ -miningProfit w x) ≤ 0 := by
    calc
      S.inf' hS (fun x ↦ -miningProfit w x)
          ≤ -miningProfit w (fun _ ↦ false) :=
            Finset.inf'_le _ ((mem_miningFeasibleSet _).mpr (miningFeasible_empty W H))
      _ = 0 := by simp
  rw [hneg_inf, linearHamiltonianEq4_eq_diag]
  exact php_min_le_rayleighQuotient_of_min_nonpos hS (fun x ↦ -miningProfit w x) hnonpos hψ

/-- End-to-end energy convergence for the 2D open-pit mining PEPS + ITE algorithm (Sections 2–3):
starting from the planar degree-`≤ 4` PEPS state `cspTensorNetworkState (miningPEPSCSP W H)` and
evolving under `e^{-τ H_w}` (`H_w = linearHamiltonianEq4 w`), the Rayleigh-quotient energy
converges to `-max_{x feasible} C_p(x)` as `τ → ∞`. -/
theorem openPitMining_ite_energy_convergence (W H : ℕ) (w : ExcavatableBlock W H → ℝ) :
    Tendsto
      (fun τ : ℝ ↦ (linearHamiltonianEq4 w).rayleighQuotient
        (iteState (linearHamiltonianEq4 w)
          (cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem) τ))
      atTop (𝓝 (-((miningFeasibleSet W H).sup' (miningFeasibleSet_nonempty W H)
        (miningProfit w)))) := by
  set S := miningFeasibleSet W H
  have hS : S.Nonempty := miningFeasibleSet_nonempty W H
  have hneg_inf : -(S.sup' hS (miningProfit w)) = S.inf' hS (fun x ↦ -miningProfit w x) := by
    apply le_antisymm
    · rw [Finset.le_inf'_iff]
      intro x hx
      exact neg_le_neg (Finset.le_sup' (miningProfit w) hx)
    · rw [le_neg, Finset.sup'_le_iff]
      intro x hx
      have hle := Finset.inf'_le (fun y ↦ -miningProfit w y) hx
      linarith
  have hψ₀ :
      cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem = ∑ x ∈ S, ket x := by
    rw [cspTensorNetworkState_eq_sum_feasible, cspFeasibleSet_miningPEPSCSP]
  rw [hneg_inf, hψ₀, linearHamiltonianEq4_eq_diag]
  exact tendsto_energy_iteState_sum_feasible hS (fun x ↦ -miningProfit w x)

/-- Headline end-to-end recovery theorem for 2D open-pit mining (Sections 2–3, Eqs. 4, 8, 13–14,
18, 20–26): if `xstar` is the unique maximum-profit `45°`-slope-feasible mining configuration on a
`W × H` mine, then for all sufficiently large imaginary time `τ`, Pauli-`Z` readout (Eq. 14) on
the ITE-evolved planar PEPS state recovers `xstar` identically (zero slope violations and maximum
profit). -/
theorem openPitMining_ite_recovers_unique_optimal (W H : ℕ) (w : ExcavatableBlock W H → ℝ)
    {xstar : ExcavatableBlock W H → Bool} (hfeas : MiningFeasible xstar)
    (huniq : ∀ x : ExcavatableBlock W H → Bool, MiningFeasible x → x ≠ xstar →
      miningProfit w x < miningProfit w xstar) :
    ∀ᶠ τ : ℝ in atTop,
      ∀ b : ExcavatableBlock W H,
        pauliZReadout (iteState (linearHamiltonianEq4 w)
          (cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem) τ) b = xstar b := by
  have hψ₀ :
      cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem =
        ∑ x ∈ miningFeasibleSet W H, ket x := by
    rw [cspTensorNetworkState_eq_sum_feasible, cspFeasibleSet_miningPEPSCSP]
  rw [hψ₀, linearHamiltonianEq4_eq_diag]
  refine eventually_pauliZReadout_iteState_eq_unique (miningFeasibleSet_nonempty W H)
    (fun x ↦ -miningProfit w x) ((mem_miningFeasibleSet _).mpr hfeas) ?_
  intro x hx hne
  exact neg_lt_neg (huniq x ((mem_miningFeasibleSet _).mp hx) hne)

/-- Headline degeneracy-breaking recovery theorem for 2D open-pit mining (Eqs. 15–16,
`main.tex:175-185`): under independent free-degenerate blocks, modified readout `Z̃_i` with
`α > 1` and `-1 < β < (α - 1) / 2` recovers a least-excavation maximum-profit feasible
configuration for all sufficiently large imaginary time `τ`. -/
theorem openPitMining_ite_recovers_least_excavation (W H : ℕ) (w : ExcavatableBlock W H → ℝ)
    {α β : ℝ} (hα : 1 < α) (hβlo : -1 < β) (hβhi : β < (α - 1) / 2)
    (hindep : ∀ b : ExcavatableBlock W H,
      let G := groundSet (miningFeasibleSet W H) (miningFeasibleSet_nonempty W H)
        (fun x ↦ -miningProfit w x)
      (∀ x ∈ G, x b = true) ∨ (∀ x ∈ G, x b = false) ∨ IsFreeDegenerate G b) :
    let xtilde : ExcavatableBlock W H → Bool :=
      fun b ↦ modifiedZReadout α β
        (groundUniformState (miningFeasibleSet W H) (miningFeasibleSet_nonempty W H)
          (fun x ↦ -miningProfit w x)) b
    MiningFeasible xtilde ∧
      (∀ x, MiningFeasible x → miningProfit w x ≤ miningProfit w xtilde) ∧
      (∀ x, MiningFeasible x → miningProfit w x = miningProfit w xtilde →
        ∀ b, xtilde b = true → x b = true) ∧
      ∀ᶠ τ : ℝ in atTop,
        ∀ b : ExcavatableBlock W H,
          modifiedZReadout α β (iteState (linearHamiltonianEq4 w)
            (cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem) τ) b = xtilde b := by
  intro xtilde
  set S := miningFeasibleSet W H
  have hS : S.Nonempty := miningFeasibleSet_nonempty W H
  have hmain := eventually_modifiedZReadout_iteState_eq_of_independent hS
    (fun x ↦ -miningProfit w x) hα hβlo hβhi hindep
  rcases hmain with ⟨hmem, hcomp, hevent⟩
  have hmem' := mem_groundSet.mp hmem
  have hfeas : MiningFeasible xtilde := (mem_miningFeasibleSet _).mp hmem'.1
  have hopt : ∀ x, MiningFeasible x → miningProfit w x ≤ miningProfit w xtilde := by
    intro x hx
    have hle := Finset.inf'_le (fun y ↦ -miningProfit w y) ((mem_miningFeasibleSet _).mpr hx)
    linarith [hmem'.2]
  have hleast :
      ∀ x, MiningFeasible x → miningProfit w x = miningProfit w xtilde →
        ∀ b, xtilde b = true → x b = true := by
    intro x hx heq
    have hxG : x ∈ groundSet S hS (fun y ↦ -miningProfit w y) :=
      mem_groundSet.mpr ⟨(mem_miningFeasibleSet _).mpr hx, by linarith [hmem'.2]⟩
    exact hcomp x hxG
  have hψ₀ :
      cspTensorNetworkState (miningPEPSCSP W H) miningPEPSSem = ∑ x ∈ S, ket x := by
    rw [cspTensorNetworkState_eq_sum_feasible, cspFeasibleSet_miningPEPSCSP]
  refine ⟨hfeas, hopt, hleast, ?_⟩
  rw [hψ₀, linearHamiltonianEq4_eq_diag]
  exact hevent

/-- Unconditional non-degenerate joint-hypothesis witness on the paper's `5 × 3` open-pit mine:
with a rich deep ore body `w(2,2) = 10` beneath overburden `-1` on all other `8` excavatable
blocks, excavating the entire `9`-block inverted cone (`xFull ≡ true`) is `45°`-slope-feasible
with profit `+2`, strictly beats all other `50` feasible patterns (every other feasible pattern
avoids `(2,2)` and has profit `≤ 0`), and is therefore recovered identically by the PEPS + ITE +
Pauli-`Z` algorithm for all sufficiently large `τ`. -/
theorem mine5x3_end_to_end_witness :
    let w : ExcavatableBlock 5 3 → ℝ := fun b ↦ if b.1.1.1 = 2 then 10 else -1
    let xFull : ExcavatableBlock 5 3 → Bool := fun _ ↦ true
    MiningFeasible xFull ∧
      miningProfit w xFull = 2 ∧
      (∀ x : ExcavatableBlock 5 3 → Bool, MiningFeasible x → x ≠ xFull →
        miningProfit w x < miningProfit w xFull) ∧
      ∀ᶠ τ : ℝ in atTop,
        ∀ b : ExcavatableBlock 5 3,
          pauliZReadout (iteState (linearHamiltonianEq4 w)
            (cspTensorNetworkState (miningPEPSCSP 5 3) miningPEPSSem) τ) b = xFull b := by
  intro w xFull
  have hfeas : MiningFeasible xFull := fun _ _ _ _ ↦ rfl
  let apex : ExcavatableBlock 5 3 := mkBlock 2 2 (by omega) (by omega) (by omega) (by omega)
  have hapex_uniq : ∀ b : ExcavatableBlock 5 3, b.1.1.1 = 2 ↔ b = apex := by
    intro ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨h1, h2⟩⟩
    dsimp only at h1 h2
    change r = 2 ↔ mkBlock r c hr hc h1 h2 = apex
    rw [mkBlock_eq_iff]
    omega
  have hfull_prof : miningProfit w xFull = 2 := by
    rw [miningProfit, linearObj_eq_sum]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun b : ExcavatableBlock 5 3 ↦ w b * bitVal (xFull b)) (Finset.mem_univ apex)
    rw [← hsplit]
    have hapex_val : w apex * bitVal (xFull apex) = 10 := by simp [w, xFull, apex, mkBlock]
    have hrest :
        ∑ b ∈ Finset.univ.erase apex, w b * bitVal (xFull b) = -8 := by
      have hterm : ∀ b ∈ Finset.univ.erase apex, w b * bitVal (xFull b) = -1 := by
        intro b hb
        have hne : b ≠ apex := Finset.ne_of_mem_erase hb
        have hrne : b.1.1.1 ≠ 2 := fun h ↦ hne ((hapex_uniq b).mp h)
        simp [w, xFull, hrne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, mine5x3_card_excavatable]
      norm_num
    rw [hapex_val, hrest]
    norm_num
  have huniq :
      ∀ x : ExcavatableBlock 5 3 → Bool, MiningFeasible x → x ≠ xFull →
        miningProfit w x < miningProfit w xFull := by
    intro x hx hne
    have hapex_false : x apex = false := by
      cases hax : x apex
      · rfl
      · exfalso
        apply hne
        funext b
        have hrow1 : ∀ c : Fin 5, (h : IsExcavatable 5 3 ⟨1, by omega⟩ c) →
            x ⟨(⟨1, by omega⟩, c), h⟩ = true := by
          intro c hc
          apply hx apex ⟨(⟨1, by omega⟩, c), hc⟩ _ hax
          unfold IsParent apex mkBlock
          unfold IsExcavatable at hc
          dsimp only at hc ⊢
          omega
        rcases b with ⟨⟨⟨r, hr⟩, ⟨c, hc⟩⟩, ⟨h1, h2⟩⟩
        dsimp only at h1 h2
        have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases hr_cases with rfl | rfl | rfl
        · have hc_cases : c ≤ 2 ∨ c ≥ 2 := by omega
          rcases hc_cases with hcle | hcge
          · let b1 : ExcavatableBlock 5 3 :=
              mkBlock 1 (if c = 0 then 1 else c) (by omega)
                (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
            have hb1_t : x b1 = true := hrow1 _ b1.2
            apply hx b1 _ _ hb1_t
            unfold IsParent b1 mkBlock
            dsimp only
            split_ifs <;> omega
          · let b1 : ExcavatableBlock 5 3 :=
              mkBlock 1 (if c = 4 then 3 else c) (by omega)
                (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
            have hb1_t : x b1 = true := hrow1 _ b1.2
            apply hx b1 _ _ hb1_t
            unfold IsParent b1 mkBlock
            dsimp only
            split_ifs <;> omega
        · exact hrow1 ⟨c, hc⟩ ⟨h1, h2⟩
        · have heq : (⟨(⟨2, hr⟩, ⟨c, hc⟩), ⟨h1, h2⟩⟩ : ExcavatableBlock 5 3) = apex :=
            (hapex_uniq _).mp rfl
          rw [heq]; exact hax
    have hprof_nonpos : miningProfit w x ≤ 0 := by
      rw [miningProfit, linearObj_eq_sum]
      refine Finset.sum_nonpos fun b _ ↦ ?_
      by_cases hb : b = apex
      · subst hb; simp [hapex_false]
      · have hrne : b.1.1.1 ≠ 2 := fun h ↦ hb ((hapex_uniq b).mp h)
        have hwb : w b = -1 := by simp [w, hrne]
        rw [hwb]
        linarith [bitVal_nonneg (x b)]
    linarith
  exact ⟨hfeas, hfull_prof, huniq,
    openPitMining_ite_recovers_unique_optimal 5 3 w hfeas huniq⟩

end Papers.arxiv_2203_15246
