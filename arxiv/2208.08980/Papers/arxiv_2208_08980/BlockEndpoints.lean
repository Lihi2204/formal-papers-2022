module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Papers.arxiv_2208_08980.IntervalClassification

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Circulation Block Structure and Attracting-Endpoint Definitions

This module formalizes the single-block structure, invariance threshold $\beta_0$, outer extremizer
points $\underline{\kappa}(\beta), \bar{\kappa}(\beta)$, and recursive attracting-endpoint
sequences $(d_k(\beta), c_k(\beta))$ on an individual circulation block $\mathcal{V}_{2s+1}$ from
Appendix 6.3.2 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and
cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».IsCirculationBlock`,
  `Papers.«arxiv-2208.08980».isCirculationBlock_circBlock`: index-shifted circulation block
  hypothesis on $(K_0, K_{2(m+r)})$ with $0, \dots, m \in I^+$ and $m + 1, \dots, m + r - 1 \in
  I^-$, together with transfer from each active block $s < s_0$.
* `Papers.«arxiv-2208.08980».blockBetaZeroSet`, `Papers.«arxiv-2208.08980».blockBetaZero`,
  `Papers.«arxiv-2208.08980».blockGMax`, `Papers.«arxiv-2208.08980».blockUpperCap`,
  `Papers.«arxiv-2208.08980».blockLowerKappa`, `Papers.«arxiv-2208.08980».blockUpperKappa`:
  block invariance threshold $\beta_0$, left-group peak $g_m$, domain-capped upper bound, and
  extremal points $\underline{\kappa}(\beta), \bar{\kappa}(\beta)$.
* `Papers.«arxiv-2208.08980».blockDCPair`, `Papers.«arxiv-2208.08980».blockDSeq`,
  `Papers.«arxiv-2208.08980».blockCSeq`, `Papers.«arxiv-2208.08980».blockStopSet`,
  `Papers.«arxiv-2208.08980».blockKZero`, `Papers.«arxiv-2208.08980».blockDLim`,
  `Papers.«arxiv-2208.08980».blockCLim`: iterative attracting endpoints $(d_k(\beta), c_k(\beta))$,
  stopping index $k_0(\beta) \in \mathbb{N} \cup \{\infty\}$, and limits
  $\hat{d}(\beta), \hat{c}(\beta)$.
* `Papers.«arxiv-2208.08980».blockBetaOneSet`, `Papers.«arxiv-2208.08980».blockBetaOne`:
  admissible set and infimum threshold $\beta_1$ eliminating two-cycles on $(K_0, K_{2(m+r)})$.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:Kmr1}`, `\label{as:Kmr}` (lines 1345--1360): `IsCirculationBlock`,
    `isCirculationBlock_circBlock`.
  * `\eqref{def:beta0mr}` (lines 1367--1375): `blockBetaZeroSet`, `blockBetaZero`,
    `IsCirculationBlock.mapsTo_upperIoo_of_gt_blockBetaZero`,
    `IsCirculationBlock.mapsTo_mid_Ioo`, `IsCirculationBlock.mapsTo_mid_Icc`.
  * Lines 1377--1399: `blockGMax`, `blockUpperCap`, `blockLowerKappa`, `blockUpperKappa`,
    `blockDCPair`, `blockDSeq`, `blockCSeq`, `blockStopSet`, `blockKZero`, `blockDLim`,
    `blockCLim`, `blockBetaOneSet`, `blockBetaOne`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Circulation Block Structure and Threshold `blockBetaZero` -/

/-- Structural assumption for a single circulation block $(K_0, K_{2(m+r)})$ with $r \ge 2$,
`IsAdmissibleArbEquilibria` on $2(m + r)$ segments, $0, \dots, m \in I^+$, and
$m + 1, \dots, m + r - 1 \in I^-$. -/
def IsCirculationBlock (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  2 ≤ r ∧ IsAdmissibleArbEquilibria g (2 * (m + r)) K Ktop Lminus Lplus ∧
  (∀ i ≤ m, i ∈ iPlusSet (2 * (m + r)) Lminus Lplus) ∧
  (∀ i : ℕ, m + 1 ≤ i → i < m + r → i ∈ iMinusSet (2 * (m + r)) Lminus Lplus)

/-- Definitional unfolding of `IsCirculationBlock`. -/
lemma isCirculationBlock_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    IsCirculationBlock g m r K Ktop Lminus Lplus =
      (2 ≤ r ∧ IsAdmissibleArbEquilibria g (2 * (m + r)) K Ktop Lminus Lplus ∧
      (∀ i ≤ m, i ∈ iPlusSet (2 * (m + r)) Lminus Lplus) ∧
      (∀ i : ℕ, m + 1 ≤ i → i < m + r → i ∈ iMinusSet (2 * (m + r)) Lminus Lplus)) := by rfl

@[simp, grind =]
lemma isCirculationBlock_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} :
    IsCirculationBlock g m r K Ktop Lminus Lplus ↔
      2 ≤ r ∧ IsAdmissibleArbEquilibria g (2 * (m + r)) K Ktop Lminus Lplus ∧
      (∀ i ≤ m, i ∈ iPlusSet (2 * (m + r)) Lminus Lplus) ∧
      (∀ i : ℕ, m + 1 ≤ i → i < m + r → i ∈ iMinusSet (2 * (m + r)) Lminus Lplus) := by rfl

/-- Every active circulation block $s < s_0$ extracted in `IntervalClassification` satisfies
`IsCirculationBlock`. -/
theorem isCirculationBlock_circBlock {g : ℝ → ℝ} {j₀ s : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsAdmissibleArbEquilibria g j₀ K Ktop Lminus Lplus)
    (hs : s < numCircBlocks j₀ Lminus Lplus) :
    IsCirculationBlock g (circBlockM j₀ Lminus Lplus s) (circBlockR j₀ Lminus Lplus s)
      (circBlockK j₀ K Lminus Lplus s) (circBlockKtop j₀ K Ktop Lminus Lplus s)
      (circBlockLminus j₀ Lminus Lplus s) (circBlockLplus j₀ Lminus Lplus s) := by
  obtain ⟨hr2, _, _⟩ := circBlock_params_spec hs
  obtain ⟨hadm, hplus, hminus⟩ := isAdmissibleArbEquilibria_circBlock h hs
  rw [circBlockLen_apply] at hadm hplus hminus
  exact isCirculationBlock_iff.mpr ⟨hr2, hadm, hplus, hminus⟩

/-- Admissible parameter set defining $\beta_0$ on a circulation block $(K_0, K_{2(m+r)})$. -/
def blockBetaZeroSet (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  {β ∈ Set.Ioo (barL g (2 * (m + r)) K Ktop Lminus Lplus /
      (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1)) 1 |
    K 0 < sInf (pbcMap g β '' upperIoo (K 1) Ktop) ∧
    ∀ k : ℝ, Ktop = (k : WithTop ℝ) →
      sSup (pbcMap g β '' Set.Ioo (K 0) (K (2 * (m + r) - 1))) < k}

/-- Definitional unfolding of `blockBetaZeroSet`. -/
lemma blockBetaZeroSet_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    blockBetaZeroSet g m r K Ktop Lminus Lplus =
      {β ∈ Set.Ioo (barL g (2 * (m + r)) K Ktop Lminus Lplus /
          (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1)) 1 |
        K 0 < sInf (pbcMap g β '' upperIoo (K 1) Ktop) ∧
        ∀ k : ℝ, Ktop = (k : WithTop ℝ) →
          sSup (pbcMap g β '' Set.Ioo (K 0) (K (2 * (m + r) - 1))) < k} := by rfl

@[simp, grind =]
lemma mem_blockBetaZeroSet {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {β : ℝ} :
    β ∈ blockBetaZeroSet g m r K Ktop Lminus Lplus ↔
      β ∈ Set.Ioo (barL g (2 * (m + r)) K Ktop Lminus Lplus /
        (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1)) 1 ∧
      K 0 < sInf (pbcMap g β '' upperIoo (K 1) Ktop) ∧
      ∀ k : ℝ, Ktop = (k : WithTop ℝ) →
        sSup (pbcMap g β '' Set.Ioo (K 0) (K (2 * (m + r) - 1))) < k := by rfl

/-- Invariance threshold $\beta_0 = \inf \text{blockBetaZeroSet}$ on $(K_0, K_{2(m+r)})$. -/
noncomputable def blockBetaZero (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  sInf (blockBetaZeroSet g m r K Ktop Lminus Lplus)

/-- Definitional unfolding of `blockBetaZero`. -/
lemma blockBetaZero_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    blockBetaZero g m r K Ktop Lminus Lplus =
      sInf (blockBetaZeroSet g m r K Ktop Lminus Lplus) := by rfl

private lemma div_add_one_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a / (a + 1) ≤ b / (b + 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

namespace IsCirculationBlock

variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

/-- Lower bound $2 \le r$. -/
lemma two_le_r (h : IsCirculationBlock g m r K Ktop Lminus Lplus) : 2 ≤ r :=
  (isCirculationBlock_iff.mp h).1

/-- Underlying `IsAdmissibleArbEquilibria` hypothesis on $2(m + r)$ segments. -/
lemma toAdmissible (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    IsAdmissibleArbEquilibria g (2 * (m + r)) K Ktop Lminus Lplus :=
  (isCirculationBlock_iff.mp h).2.1

/-- Underlying `IsArbEquilibriaMap` hypothesis on $2(m + r)$ segments. -/
lemma toArbEquilibriaMap (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    IsArbEquilibriaMap g (2 * (m + r)) K Ktop :=
  h.toAdmissible.toArbEquilibriaMap

/-- Membership $i \in I^+$ for $i \le m$. -/
lemma mem_iPlusSet_of_le (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {i : ℕ}
    (hi : i ≤ m) : i ∈ iPlusSet (2 * (m + r)) Lminus Lplus :=
  (isCirculationBlock_iff.mp h).2.2.1 i hi

/-- Membership $i \in I^-$ for $m + 1 \le i < m + r$. -/
lemma mem_iMinusSet_of_Ico (h : IsCirculationBlock g m r K Ktop Lminus Lplus) {i : ℕ}
    (hi1 : m + 1 ≤ i) (hi2 : i < m + r) : i ∈ iMinusSet (2 * (m + r)) Lminus Lplus :=
  (isCirculationBlock_iff.mp h).2.2.2 i hi1 hi2

/-- Transition index $m \in I^+$. -/
lemma m_mem_iPlusSet (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    m ∈ iPlusSet (2 * (m + r)) Lminus Lplus :=
  h.mem_iPlusSet_of_le le_rfl

/-- Transition index $m + 1 \in I^-$. -/
lemma m_add_one_mem_iMinusSet (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    m + 1 ∈ iMinusSet (2 * (m + r)) Lminus Lplus :=
  h.mem_iMinusSet_of_Ico le_rfl (by have := h.two_le_r; omega)

/-- Index bound $2 m + 3 < 2 (m + r)$. -/
lemma two_m_add_three_lt (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    2 * m + 3 < 2 * (m + r) := by
  have := h.two_le_r; omega

/-- Every $\beta \in (\bar{L}/(\bar{L} + 1), 1)$ belongs to `blockBetaZeroSet`. -/
lemma blockBetaZeroSet_eq_Ioo (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    blockBetaZeroSet g m r K Ktop Lminus Lplus =
      Set.Ioo (barL g (2 * (m + r)) K Ktop Lminus Lplus /
        (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1)) 1 := by
  have h2mr := h.two_m_add_three_lt
  have hmap := h.toArbEquilibriaMap
  ext β
  rw [mem_blockBetaZeroSet]
  refine ⟨fun hβ ↦ hβ.1, fun hβ ↦ ⟨hβ, ?_, fun k hk ↦ ?_⟩⟩
  · set L₀ := leftBoundLip g (K 0) Ktop
    have hL₀ : 1 ≤ L₀ := one_le_leftBoundLip _ _ _
    have hβL₀ : L₀ / (L₀ + 1) < β := lt_of_le_of_lt
      (div_add_one_mono (by linarith) (leftBoundLip_le_barL g (2 * (m + r)) K Ktop Lminus Lplus))
      hβ.1
    have hcoef : 0 < (1 + L₀) * β - L₀ := by
      have := (div_lt_iff₀ (by linarith)).mp hβL₀; linarith
    have hK01 : K 0 < K 1 := hmap.lt_succ (by omega)
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    have hne : (pbcMap g β '' upperIoo (K 1) Ktop).Nonempty :=
      (upperIoo_nonempty (hmap.coe_lt_Ktop (by omega))).image _
    refine lt_of_lt_of_le (b := K 0 + ((1 + L₀) * β - L₀) * (K 1 - K 0))
      (by linarith [mul_pos hcoef (sub_pos.mpr hK01)]) (le_csInf hne ?_)
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : K 1 < x := (mem_upperIoo.mp hx).1
    have hx0 : x ∈ upperIoo (K 0) Ktop :=
      mem_upperIoo.mpr ⟨lt_trans hK01 hx1, (mem_upperIoo.mp hx).2⟩
    have hgx := hmap.sub_K₀_ge_neg_leftBoundLip_mul hx0
    have hid : pbcMap g β x - K 0 = (1 - β) * (g x - K 0) + β * (x - K 0) := by
      rw [pbcMap_apply]; ring
    have hle : ((1 + L₀) * β - L₀) * (K 1 - K 0) ≤ pbcMap g β x - K 0 := by
      rw [hid]
      calc
        ((1 + L₀) * β - L₀) * (K 1 - K 0)
          ≤ ((1 + L₀) * β - L₀) * (x - K 0) :=
            mul_le_mul_of_nonneg_left (by linarith) hcoef.le
        _ ≤ (1 - β) * (g x - K 0) + β * (x - K 0) := by nlinarith
    linarith
  · subst hk
    set Lj := rightBoundLip g (K 0) (k : WithTop ℝ)
    have hLj : 1 ≤ Lj := one_le_rightBoundLip_coe _ _ _
    have hβLj : Lj / (Lj + 1) < β := lt_of_le_of_lt
      (div_add_one_mono (by linarith)
        (rightBoundLip_le_barL g (2 * (m + r)) K (k : WithTop ℝ) Lminus Lplus)) hβ.1
    have hcoef : 0 < (1 + Lj) * β - Lj := by
      have := (div_lt_iff₀ (by linarith)).mp hβLj; linarith
    have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
    have hlast_lt : K (2 * (m + r) - 1) < k := WithTop.coe_lt_coe.mp hmap.coe_pred_lt_Ktop
    have h0last : K 0 < K (2 * (m + r) - 1) := hmap.lt_of_lt (by omega) (by omega)
    have hne : (pbcMap g β '' Set.Ioo (K 0) (K (2 * (m + r) - 1))).Nonempty :=
      (Set.nonempty_Ioo.mpr h0last).image _
    refine lt_of_le_of_lt (b := k - ((1 + Lj) * β - Lj) * (k - K (2 * (m + r) - 1)))
      (csSup_le hne ?_) (by linarith [mul_pos hcoef (sub_pos.mpr hlast_lt)])
    rintro _ ⟨x, hx, rfl⟩
    have hgk := h.toAdmissible.sub_coe_le_rightBoundLip_mul ⟨hx.1, lt_trans hx.2 hlast_lt⟩
    have hid : k - pbcMap g β x = (1 - β) * (k - g x) + β * (k - x) := by
      rw [pbcMap_apply]; ring
    have hle : ((1 + Lj) * β - Lj) * (k - K (2 * (m + r) - 1)) ≤ k - pbcMap g β x := by
      rw [hid]
      calc
        ((1 + Lj) * β - Lj) * (k - K (2 * (m + r) - 1))
          ≤ ((1 + Lj) * β - Lj) * (k - x) :=
            mul_le_mul_of_nonneg_left (by linarith [hx.2]) hcoef.le
        _ ≤ (1 - β) * (k - g x) + β * (k - x) := by nlinarith
    linarith

/-- Nonemptiness of `blockBetaZeroSet`. -/
lemma blockBetaZeroSet_nonempty (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    (blockBetaZeroSet g m r K Ktop Lminus Lplus).Nonempty := by
  rw [h.blockBetaZeroSet_eq_Ioo]
  exact Set.nonempty_Ioo.mpr (barL_div_add_one_mem_Ioo g (2 * (m + r)) K Ktop Lminus Lplus).2

/-- Identification `blockBetaZero = barL / (barL + 1)` on an admissible circulation block. -/
lemma blockBetaZero_eq (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    blockBetaZero g m r K Ktop Lminus Lplus =
      barL g (2 * (m + r)) K Ktop Lminus Lplus /
        (barL g (2 * (m + r)) K Ktop Lminus Lplus + 1) := by
  rw [blockBetaZero_def, h.blockBetaZeroSet_eq_Ioo]
  exact csInf_Ioo (barL_div_add_one_mem_Ioo g (2 * (m + r)) K Ktop Lminus Lplus).2

/-- Inclusion `blockBetaZero ∈ (0, 1)`. -/
lemma blockBetaZero_mem_Ioo (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    blockBetaZero g m r K Ktop Lminus Lplus ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [h.blockBetaZero_eq]
  exact barL_div_add_one_mem_Ioo g (2 * (m + r)) K Ktop Lminus Lplus

/-- Every $\beta \in (\beta_0, 1)$ belongs to `blockBetaZeroSet`. -/
lemma mem_blockBetaZeroSet_of_mem_Ioo (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) :
    β ∈ blockBetaZeroSet g m r K Ktop Lminus Lplus := by
  rwa [h.blockBetaZeroSet_eq_Ioo, ← h.blockBetaZero_eq]

/-- Forward invariance of $(K_0, K_{2(m+r)})$ under `pbcMap g β` for $\beta \in (\beta_0, 1]$. -/
theorem mapsTo_upperIoo_of_gt_blockBetaZero (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (hβ : β ∈ Set.Ioc (blockBetaZero g m r K Ktop Lminus Lplus) 1) :
    Set.MapsTo (pbcMap g β) (upperIoo (K 0) Ktop) (upperIoo (K 0) Ktop) := by
  rw [h.blockBetaZero_eq] at hβ
  exact h.toAdmissible.mapsTo_pbcMap_upperIoo hβ

/-- Forward invariance of $(K_{2m+1}, K_{2m+3})$ under `pbcMap g β` for $\beta \in (\beta_0, 1)$. -/
theorem mapsTo_mid_Ioo (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) :
    Set.MapsTo (pbcMap g β) (Set.Ioo (K (2 * m + 1)) (K (2 * m + 3)))
      (Set.Ioo (K (2 * m + 1)) (K (2 * m + 3))) := by
  rw [h.blockBetaZero_eq] at hβ
  exact mapsTo_Ioo_of_iPlus_iMinus h.toAdmissible h.m_mem_iPlusSet h.m_add_one_mem_iMinusSet hβ

/-- Forward invariance of $[K_{2m+1}, K_{2m+3}]$ under `pbcMap g β` for $\beta \in (\beta_0, 1)$. -/
theorem mapsTo_mid_Icc (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1) :
    Set.MapsTo (pbcMap g β) (Set.Icc (K (2 * m + 1)) (K (2 * m + 3)))
      (Set.Icc (K (2 * m + 1)) (K (2 * m + 3))) := by
  rw [h.blockBetaZero_eq] at hβ
  exact mapsTo_Icc_of_iPlus_iMinus h.toAdmissible h.m_mem_iPlusSet h.m_add_one_mem_iMinusSet hβ

end IsCirculationBlock

/-! ### 2. Attracting Endpoint Sequences and Threshold `blockBetaOne` -/

/-- Maximum $g_m = \max_{x \in [K_0, K_{2m+1}]} g(x)$ on the left group of a circulation block. -/
noncomputable def blockGMax (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) : ℝ :=
  sSup (g '' Set.Icc (K 0) (K (2 * m + 1)))

/-- Unapplied definitional unfolding of `blockGMax`. -/
lemma blockGMax_def (g : ℝ → ℝ) (m : ℕ) :
    blockGMax g m = fun K ↦ sSup (g '' Set.Icc (K 0) (K (2 * m + 1))) := by rfl

@[simp, grind =]
lemma blockGMax_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) :
    blockGMax g m K = sSup (g '' Set.Icc (K 0) (K (2 * m + 1))) := by rfl

/-- Domain-capped upper bound $\min\{g_m, K_{2(m+r)}\} \in \mathbb{R} \cup \{\infty\}$ keeping the
right attracting sequence inside $(K_0, K_{2(m+r)})$. -/
noncomputable def blockUpperCap (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) : WithTop ℝ :=
  min (blockGMax g m K : WithTop ℝ) Ktop

/-- Unapplied definitional unfolding of `blockUpperCap`. -/
lemma blockUpperCap_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) :
    blockUpperCap g m K = fun Ktop ↦ min (blockGMax g m K : WithTop ℝ) Ktop := by rfl

@[simp, grind =]
lemma blockUpperCap_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    blockUpperCap g m K Ktop = min (blockGMax g m K : WithTop ℝ) Ktop := by rfl

/-- Real value of `blockUpperCap` (which is always finite because `blockGMax g m K : ℝ`). -/
noncomputable def blockUpperCapReal (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) : ℝ :=
  (blockUpperCap g m K Ktop).untopD (blockGMax g m K)

/-- Unapplied definitional unfolding of `blockUpperCapReal`. -/
lemma blockUpperCapReal_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) :
    blockUpperCapReal g m K = fun Ktop ↦
      (blockUpperCap g m K Ktop).untopD (blockGMax g m K) := by rfl

/-- Applied definitional unfolding of `blockUpperCapReal`. -/
lemma blockUpperCapReal_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    blockUpperCapReal g m K Ktop = (blockUpperCap g m K Ktop).untopD (blockGMax g m K) := by rfl

/-- Coercing `blockUpperCapReal` to `WithTop ℝ` always recovers `blockUpperCap`. -/
@[simp, grind =]
lemma coe_blockUpperCapReal (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    ((blockUpperCapReal g m K Ktop : ℝ) : WithTop ℝ) = blockUpperCap g m K Ktop := by
  rw [blockUpperCapReal_apply, blockUpperCap_apply]
  cases Ktop with
  | top => simp
  | coe k =>
    have hmin : min (blockGMax g m K : WithTop ℝ) (k : WithTop ℝ) =
        ((min (blockGMax g m K) k : ℝ) : WithTop ℝ) := by
      rcases le_total (blockGMax g m K) k with hle | hle
      · rw [min_eq_left (WithTop.coe_le_coe.mpr hle), min_eq_left hle]
      · rw [min_eq_right (WithTop.coe_le_coe.mpr hle), min_eq_right hle]
    rw [hmin]; rfl

/-- Largest maximizer $\underline{\kappa}(\beta)$ of `pbcMap g β` on $[K_0, K_{2m+1}]$. -/
noncomputable def blockLowerKappa (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (β : ℝ) : ℝ :=
  sSup {y ∈ Set.Icc (K 0) (K (2 * m + 1)) |
    pbcMap g β y = sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1)))}

/-- Unapplied definitional unfolding of `blockLowerKappa`. -/
lemma blockLowerKappa_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) :
    blockLowerKappa g m K = fun β ↦
      sSup {y ∈ Set.Icc (K 0) (K (2 * m + 1)) |
        pbcMap g β y = sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1)))} := by rfl

@[simp, grind =]
lemma blockLowerKappa_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (β : ℝ) :
    blockLowerKappa g m K β =
      sSup {y ∈ Set.Icc (K 0) (K (2 * m + 1)) |
        pbcMap g β y = sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1)))} := by rfl

/-- Smallest minimizer $\bar{\kappa}(\beta)$ of `pbcMap g β` on
$[K_{2m+3}, \max\{K_{2m+3}, \text{blockUpperCapReal}\}]$. -/
noncomputable def blockUpperKappa (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (β : ℝ) : ℝ :=
  let u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
  sInf {y ∈ Set.Icc (K (2 * m + 3)) u |
    pbcMap g β y = sInf (pbcMap g β '' Set.Icc (K (2 * m + 3)) u)}

/-- Unapplied definitional unfolding of `blockUpperKappa`. -/
lemma blockUpperKappa_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    blockUpperKappa g m K Ktop = fun β ↦
      let u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
      sInf {y ∈ Set.Icc (K (2 * m + 3)) u |
        pbcMap g β y = sInf (pbcMap g β '' Set.Icc (K (2 * m + 3)) u)} := by rfl

@[simp, grind =]
lemma blockUpperKappa_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockUpperKappa g m K Ktop β =
      let u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
      sInf {y ∈ Set.Icc (K (2 * m + 3)) u |
        pbcMap g β y = sInf (pbcMap g β '' Set.Icc (K (2 * m + 3)) u)} := by rfl

private noncomputable def blockNextD (g : ℝ → ℝ) (K₀ β d c : ℝ) : ℝ :=
  @ite ℝ (∀ y ∈ Set.Icc K₀ d, pbcMap g β y ≤ c) (Classical.propDecidable _) d
    (sInf {x ∈ Set.Ioc K₀ d | ∀ y ∈ Set.Icc x d, pbcMap g β y ≤ c})

private noncomputable def blockNextC (g : ℝ → ℝ) (β dNext c : ℝ) (cap : WithTop ℝ) : ℝ :=
  @ite ℝ (∀ y ∈ upperIco c cap, dNext ≤ pbcMap g β y) (Classical.propDecidable _) c
    (sSup {x ∈ upperIco c cap | ∀ y ∈ Set.Icc c x, dNext ≤ pbcMap g β y})

/-- Coupled attracting-endpoint sequence $(d_k(\beta), c_k(\beta))_{k \in \mathbb{N}}$ starting at
$(K_{2m+1}, K_{2m+3})$. -/
noncomputable def blockDCPair (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    ℕ → ℝ × ℝ
  | 0 => (K (2 * m + 1), K (2 * m + 3))
  | k + 1 =>
    let cur := blockDCPair g m K Ktop β k
    let dNext := blockNextD g (K 0) β cur.1 cur.2
    let cNext := blockNextC g β dNext cur.2 (blockUpperCap g m K Ktop)
    (dNext, cNext)

@[simp, grind =]
lemma blockDCPair_zero (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockDCPair g m K Ktop β 0 = (K (2 * m + 1), K (2 * m + 3)) := by rfl

/-- Left attracting-endpoint sequence $d_k(\beta)$ on a circulation block. -/
noncomputable def blockDSeq (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ)
    (k : ℕ) : ℝ :=
  (blockDCPair g m K Ktop β k).1

/-- Unapplied definitional unfolding of `blockDSeq`. -/
lemma blockDSeq_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockDSeq g m K Ktop β = fun k ↦ (blockDCPair g m K Ktop β k).1 := by rfl

/-- Applied definitional unfolding of `blockDSeq`. -/
lemma blockDSeq_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) (k : ℕ) :
    blockDSeq g m K Ktop β k = (blockDCPair g m K Ktop β k).1 := by rfl

/-- Right attracting-endpoint sequence $c_k(\beta)$ on a circulation block. -/
noncomputable def blockCSeq (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ)
    (k : ℕ) : ℝ :=
  (blockDCPair g m K Ktop β k).2

/-- Unapplied definitional unfolding of `blockCSeq`. -/
lemma blockCSeq_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockCSeq g m K Ktop β = fun k ↦ (blockDCPair g m K Ktop β k).2 := by rfl

/-- Applied definitional unfolding of `blockCSeq`. -/
lemma blockCSeq_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) (k : ℕ) :
    blockCSeq g m K Ktop β k = (blockDCPair g m K Ktop β k).2 := by rfl

@[simp, grind =]
lemma blockDSeq_zero (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockDSeq g m K Ktop β 0 = K (2 * m + 1) := by rfl

@[simp, grind =]
lemma blockCSeq_zero (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockCSeq g m K Ktop β 0 = K (2 * m + 3) := by rfl

/-- Recurrence equation for `blockDSeq` at $k + 1$. -/
lemma blockDSeq_succ (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) (k : ℕ) :
    blockDSeq g m K Ktop β (k + 1) =
      @ite ℝ (∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β k),
        pbcMap g β y ≤ blockCSeq g m K Ktop β k) (Classical.propDecidable _)
      (blockDSeq g m K Ktop β k)
      (sInf {x ∈ Set.Ioc (K 0) (blockDSeq g m K Ktop β k) |
        ∀ y ∈ Set.Icc x (blockDSeq g m K Ktop β k),
          pbcMap g β y ≤ blockCSeq g m K Ktop β k}) := by rfl

/-- Recurrence equation for `blockCSeq` at $k + 1$. -/
lemma blockCSeq_succ (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) (k : ℕ) :
    blockCSeq g m K Ktop β (k + 1) =
      @ite ℝ (∀ y ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop),
        blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y) (Classical.propDecidable _)
      (blockCSeq g m K Ktop β k)
      (sSup {x ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop) |
        ∀ y ∈ Set.Icc (blockCSeq g m K Ktop β k) x,
          blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y}) := by rfl

/-- Set $\mathcal{S}(\beta)$ of positive indices $k \ge 1$ at which `blockDSeq` or `blockCSeq`
stabilizes. -/
def blockStopSet (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) : Set ℕ :=
  {k : ℕ | 1 ≤ k ∧ (blockDSeq g m K Ktop β k = blockDSeq g m K Ktop β (k + 1) ∨
    blockCSeq g m K Ktop β k = blockCSeq g m K Ktop β (k + 1))}

/-- Definitional unfolding of `blockStopSet`. -/
lemma blockStopSet_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockStopSet g m K Ktop β =
      {k : ℕ | 1 ≤ k ∧ (blockDSeq g m K Ktop β k = blockDSeq g m K Ktop β (k + 1) ∨
        blockCSeq g m K Ktop β k = blockCSeq g m K Ktop β (k + 1))} := by rfl

@[simp, grind =]
lemma mem_blockStopSet {g : ℝ → ℝ} {m : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {β : ℝ} {k : ℕ} :
    k ∈ blockStopSet g m K Ktop β ↔
      1 ≤ k ∧ (blockDSeq g m K Ktop β k = blockDSeq g m K Ktop β (k + 1) ∨
        blockCSeq g m K Ktop β k = blockCSeq g m K Ktop β (k + 1)) := by rfl

/-- Stopping moment $k_0(\beta) \in \mathbb{N} \cup \{\infty\}$ (`ℕ∞`), equal to `⊤` when
`blockStopSet` is empty. -/
noncomputable def blockKZero (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β)

/-- Unapplied definitional unfolding of `blockKZero`. -/
lemma blockKZero_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    blockKZero g m K Ktop = fun β ↦
      sInf ((Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β) := by rfl

@[simp, grind =]
lemma blockKZero_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockKZero g m K Ktop β = sInf ((Nat.cast : ℕ → ℕ∞) '' blockStopSet g m K Ktop β) := by rfl

/-- Lower attracting limit $\hat{d}(\beta) = \inf_{k \in \mathbb{N}} d_k(\beta)$. -/
noncomputable def blockDLim (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) : ℝ :=
  ⨅ k : ℕ, blockDSeq g m K Ktop β k

/-- Unapplied definitional unfolding of `blockDLim`. -/
lemma blockDLim_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    blockDLim g m K Ktop = fun β ↦ ⨅ k : ℕ, blockDSeq g m K Ktop β k := by rfl

@[simp, grind =]
lemma blockDLim_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockDLim g m K Ktop β = ⨅ k : ℕ, blockDSeq g m K Ktop β k := by rfl

/-- Upper attracting limit $\hat{c}(\beta) = \sup_{k \in \mathbb{N}} c_k(\beta)$. -/
noncomputable def blockCLim (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) : ℝ :=
  ⨆ k : ℕ, blockCSeq g m K Ktop β k

/-- Unapplied definitional unfolding of `blockCLim`. -/
lemma blockCLim_def (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) :
    blockCLim g m K Ktop = fun β ↦ ⨆ k : ℕ, blockCSeq g m K Ktop β k := by rfl

@[simp, grind =]
lemma blockCLim_apply (g : ℝ → ℝ) (m : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ) (β : ℝ) :
    blockCLim g m K Ktop β = ⨆ k : ℕ, blockCSeq g m K Ktop β k := by rfl

/-- Parameter set defining the circulation-elimination threshold $\beta_1$ on a circulation
block. -/
def blockBetaOneSet (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Set ℝ :=
  {β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 |
    sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1))) < blockCLim g m K Ktop β ∨
    ((K (2 * m + 3) : WithTop ℝ) < blockUpperCap g m K Ktop ∧
      blockDLim g m K Ktop β <
        sInf (pbcMap g β '' upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)))}

/-- Definitional unfolding of `blockBetaOneSet`. -/
lemma blockBetaOneSet_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    blockBetaOneSet g m r K Ktop Lminus Lplus =
      {β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 |
        sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1))) < blockCLim g m K Ktop β ∨
        ((K (2 * m + 3) : WithTop ℝ) < blockUpperCap g m K Ktop ∧
          blockDLim g m K Ktop β <
            sInf (pbcMap g β '' upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)))} := by rfl

@[simp, grind =]
lemma mem_blockBetaOneSet {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} {β : ℝ} :
    β ∈ blockBetaOneSet g m r K Ktop Lminus Lplus ↔
      β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1 ∧
      (sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1))) < blockCLim g m K Ktop β ∨
        ((K (2 * m + 3) : WithTop ℝ) < blockUpperCap g m K Ktop ∧
          blockDLim g m K Ktop β <
            sInf (pbcMap g β '' upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)))) := by rfl

/-- Circulation-elimination threshold $\beta_1 = \inf \text{blockBetaOneSet}$ on a circulation
block. -/
noncomputable def blockBetaOne (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℝ :=
  sInf (blockBetaOneSet g m r K Ktop Lminus Lplus)

/-- Definitional unfolding of `blockBetaOne`. -/
lemma blockBetaOne_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) :
    blockBetaOne g m r K Ktop Lminus Lplus =
      sInf (blockBetaOneSet g m r K Ktop Lminus Lplus) := by rfl

/-! ### 3. Step Specifications and Extremizer Bounds -/

private lemma blockNextD_spec {g : ℝ → ℝ} {K₀ β d c : ℝ} (hg : Continuous g)
    (hd : K₀ < d) (hK₀ : pbcMap g β K₀ < c) (hdc : pbcMap g β d ≤ c) :
    let d' := blockNextD g K₀ β d c
    K₀ < d' ∧ d' ≤ d ∧ (∀ y ∈ Set.Icc d' d, pbcMap g β y ≤ c) ∧
    (((∀ y ∈ Set.Icc K₀ d, pbcMap g β y ≤ c) ∧ d' = d) ∨
      ((¬ ∀ y ∈ Set.Icc K₀ d, pbcMap g β y ≤ c) ∧ pbcMap g β d' = c)) := by
  classical
  dsimp only [blockNextD]
  split_ifs with hstop
  · exact ⟨hd, le_rfl, fun y hy ↦ hstop y ⟨le_trans hd.le hy.1, hy.2⟩, Or.inl ⟨hstop, rfl⟩⟩
  · push Not at hstop
    obtain ⟨y₀, hy₀_mem, hy₀_gt⟩ := hstop
    have hy₀_gt_K₀ : K₀ < y₀ := lt_of_le_of_ne hy₀_mem.1 fun heq ↦ by
      rw [← heq] at hy₀_gt
      exact lt_irrefl c (lt_trans hy₀_gt hK₀)
    set S := {x ∈ Set.Ioc K₀ d | ∀ y ∈ Set.Icc x d, pbcMap g β y ≤ c}
    have hd_mem : d ∈ S := ⟨⟨hd, le_rfl⟩, fun y hy ↦ by
      have heq : y = d := le_antisymm hy.2 hy.1
      rwa [heq]⟩
    have hbdd : ∀ x ∈ S, y₀ ≤ x := fun x hx ↦ by
      by_contra hlt
      exact not_lt_of_ge (hx.2 y₀ ⟨(not_le.mp hlt).le, hy₀_mem.2⟩) hy₀_gt
    have hd'_ge : y₀ ≤ sInf S := le_csInf ⟨d, hd_mem⟩ hbdd
    have hd'_le : sInf S ≤ d := csInf_le ⟨y₀, hbdd⟩ hd_mem
    have hcont : Continuous (pbcMap g β) := continuous_pbcMap hg β
    have hIoc : ∀ y ∈ Set.Ioc (sInf S) d, pbcMap g β y ≤ c := fun y hy ↦ by
      obtain ⟨x, hxS, hxy⟩ := exists_lt_of_csInf_lt ⟨d, hd_mem⟩ hy.1
      exact hxS.2 y ⟨hxy.le, hy.2⟩
    have hd'_val_le : pbcMap g β (sInf S) ≤ c := by
      rcases eq_or_lt_of_le hd'_le with heq | hlt
      · rwa [heq]
      · by_contra hgt
        have hopen : IsOpen {z : ℝ | c < pbcMap g β z} := isOpen_lt continuous_const hcont
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sInf S) (not_le.mp hgt)
        set z := min d (sInf S + ε / 2)
        have hz_gt : sInf S < z := lt_min hlt (by linarith)
        have hz_ball : z ∈ Metric.ball (sInf S) ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
          linarith [min_le_right d (sInf S + ε / 2)]
        exact not_lt_of_ge (hIoc z ⟨hz_gt, min_le_left _ _⟩) (hball hz_ball)
    have hIcc : ∀ y ∈ Set.Icc (sInf S) d, pbcMap g β y ≤ c := fun y hy ↦ by
      rcases eq_or_lt_of_le hy.1 with rfl | hgt
      · exact hd'_val_le
      · exact hIoc y ⟨hgt, hy.2⟩
    have hd'_val_eq : pbcMap g β (sInf S) = c := by
      rcases lt_or_eq_of_le hd'_val_le with hlt | heq
      · exfalso
        have hopen : IsOpen {z : ℝ | pbcMap g β z < c} := isOpen_lt hcont continuous_const
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sInf S) hlt
        have hK₀_lt : K₀ < sInf S := lt_of_lt_of_le hy₀_gt_K₀ hd'_ge
        set z := max ((K₀ + sInf S) / 2) (sInf S - ε / 2)
        have hz_K₀ : K₀ < z := lt_of_lt_of_le (by linarith) (le_max_left _ _)
        have hz_lt : z < sInf S := max_lt (by linarith) (by linarith)
        have hz_mem : z ∈ S := ⟨⟨hz_K₀, le_trans hz_lt.le hd'_le⟩, fun y hy ↦ by
          rcases le_or_gt y (sInf S) with hyle | hygt
          · have hy_ball : y ∈ Metric.ball (sInf S) ε := by
              rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hyle)]
              linarith [le_max_right ((K₀ + sInf S) / 2) (sInf S - ε / 2), hy.1]
            exact (hball hy_ball).le
          · exact hIcc y ⟨hygt.le, hy.2⟩⟩
        exact not_lt_of_ge (csInf_le ⟨y₀, hbdd⟩ hz_mem) hz_lt
      · exact heq
    exact ⟨lt_of_lt_of_le hy₀_gt_K₀ hd'_ge, hd'_le, hIcc,
      Or.inr ⟨by push Not; exact ⟨y₀, hy₀_mem, hy₀_gt⟩, hd'_val_eq⟩⟩

/-- Step specification for `blockDSeq` at $k + 1$. -/
theorem blockDSeq_succ_spec {g : ℝ → ℝ} {m : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {β : ℝ}
    (hg : Continuous g) {k : ℕ}
    (hd : K 0 < blockDSeq g m K Ktop β k)
    (hK₀ : pbcMap g β (K 0) < blockCSeq g m K Ktop β k)
    (hdc : pbcMap g β (blockDSeq g m K Ktop β k) ≤ blockCSeq g m K Ktop β k) :
    K 0 < blockDSeq g m K Ktop β (k + 1) ∧
    blockDSeq g m K Ktop β (k + 1) ≤ blockDSeq g m K Ktop β k ∧
    (∀ y ∈ Set.Icc (blockDSeq g m K Ktop β (k + 1)) (blockDSeq g m K Ktop β k),
      pbcMap g β y ≤ blockCSeq g m K Ktop β k) ∧
    (((∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β k),
          pbcMap g β y ≤ blockCSeq g m K Ktop β k) ∧
        blockDSeq g m K Ktop β (k + 1) = blockDSeq g m K Ktop β k) ∨
      ((¬ ∀ y ∈ Set.Icc (K 0) (blockDSeq g m K Ktop β k),
          pbcMap g β y ≤ blockCSeq g m K Ktop β k) ∧
        pbcMap g β (blockDSeq g m K Ktop β (k + 1)) = blockCSeq g m K Ktop β k)) :=
  blockNextD_spec hg hd hK₀ hdc

private lemma blockNextC_spec {g : ℝ → ℝ} {β d' c u : ℝ} (hg : Continuous g)
    (hdc : d' ≤ pbcMap g β c) :
    let c' := blockNextC g β d' c (u : WithTop ℝ)
    c ≤ c' ∧ (∀ y ∈ Set.Icc c c', d' ≤ pbcMap g β y) ∧
    (((∀ y ∈ upperIco c (u : WithTop ℝ), d' ≤ pbcMap g β y) ∧ c' = c) ∨
      ((¬ ∀ y ∈ upperIco c (u : WithTop ℝ), d' ≤ pbcMap g β y) ∧ c' < u ∧
        pbcMap g β c' = d')) := by
  classical
  dsimp only [blockNextC]
  split_ifs with hstop
  · refine ⟨le_rfl, fun y hy ↦ ?_, Or.inl ⟨hstop, rfl⟩⟩
    have heq : y = c := le_antisymm hy.2 hy.1
    rwa [heq]
  · have hstop' : ¬ ∀ y ∈ Set.Ico c u, d' ≤ pbcMap g β y := by
      rwa [upperIco_coe] at hstop
    push Not at hstop'
    obtain ⟨y₀, hy₀_mem, hy₀_lt⟩ := hstop'
    have hcu : c < u := lt_of_le_of_lt hy₀_mem.1 hy₀_mem.2
    set S := {x ∈ upperIco c (u : WithTop ℝ) | ∀ y ∈ Set.Icc c x, d' ≤ pbcMap g β y}
    have hc_mem : c ∈ S := ⟨by rw [upperIco_coe]; exact ⟨le_rfl, hcu⟩, fun y hy ↦ by
      have heq : y = c := le_antisymm hy.2 hy.1
      rwa [heq]⟩
    have hbdd : ∀ x ∈ S, x ≤ y₀ := fun x hx ↦ by
      by_contra hgt
      exact not_lt_of_ge (hx.2 y₀ ⟨hy₀_mem.1, (not_le.mp hgt).le⟩) hy₀_lt
    have hc'_ge : c ≤ sSup S := le_csSup ⟨y₀, hbdd⟩ hc_mem
    have hc'_le_y₀ : sSup S ≤ y₀ := csSup_le ⟨c, hc_mem⟩ hbdd
    have hc'_lt_u : sSup S < u := lt_of_le_of_lt hc'_le_y₀ hy₀_mem.2
    have hcont : Continuous (pbcMap g β) := continuous_pbcMap hg β
    have hIco : ∀ y ∈ Set.Ico c (sSup S), d' ≤ pbcMap g β y := fun y hy ↦ by
      obtain ⟨x, hxS, hyx⟩ := exists_lt_of_lt_csSup ⟨c, hc_mem⟩ hy.2
      exact hxS.2 y ⟨hy.1, hyx.le⟩
    have hc'_val_ge : d' ≤ pbcMap g β (sSup S) := by
      rcases eq_or_lt_of_le hc'_ge with heq | hgt
      · rwa [← heq]
      · by_contra hlt
        have hopen : IsOpen {z : ℝ | pbcMap g β z < d'} := isOpen_lt hcont continuous_const
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sSup S) (not_le.mp hlt)
        set z := max c (sSup S - ε / 2)
        have hz_lt : z < sSup S := max_lt hgt (by linarith)
        have hz_ball : z ∈ Metric.ball (sSup S) ε := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
          linarith [le_max_right c (sSup S - ε / 2)]
        exact not_lt_of_ge (hIco z ⟨le_max_left _ _, hz_lt⟩) (hball hz_ball)
    have hIcc : ∀ y ∈ Set.Icc c (sSup S), d' ≤ pbcMap g β y := fun y hy ↦ by
      rcases eq_or_lt_of_le hy.2 with rfl | hlt
      · exact hc'_val_ge
      · exact hIco y ⟨hy.1, hlt⟩
    have hc'_val_eq : pbcMap g β (sSup S) = d' := by
      rcases lt_or_eq_of_le hc'_val_ge with hgt | heq
      · exfalso
        have hopen : IsOpen {z : ℝ | d' < pbcMap g β z} := isOpen_lt continuous_const hcont
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sSup S) hgt
        set z := min ((sSup S + u) / 2) (sSup S + ε / 2)
        have hz_u : z < u := lt_of_le_of_lt (min_le_left _ _) (by linarith)
        have hz_gt : sSup S < z := lt_min (by linarith) (by linarith)
        have hz_mem : z ∈ S := ⟨by rw [upperIco_coe]; exact ⟨le_trans hc'_ge hz_gt.le, hz_u⟩,
          fun y hy ↦ by
            rcases lt_or_ge y (sSup S) with hylt | hyge
            · exact hIcc y ⟨hy.1, hylt.le⟩
            · have hy_ball : y ∈ Metric.ball (sSup S) ε := by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyge)]
                linarith [min_le_right ((sSup S + u) / 2) (sSup S + ε / 2), hy.2]
              exact (hball hy_ball).le⟩
        exact not_lt_of_ge (le_csSup ⟨y₀, hbdd⟩ hz_mem) hz_gt
      · exact heq.symm
    exact ⟨hc'_ge, hIcc, Or.inr ⟨hstop, hc'_lt_u, hc'_val_eq⟩⟩

/-- Step specification for `blockCSeq` at $k + 1$. -/
theorem blockCSeq_succ_spec {g : ℝ → ℝ} {m : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {β : ℝ}
    (hg : Continuous g) {k : ℕ}
    (hdc : blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β (blockCSeq g m K Ktop β k)) :
    blockCSeq g m K Ktop β k ≤ blockCSeq g m K Ktop β (k + 1) ∧
    (∀ y ∈ Set.Icc (blockCSeq g m K Ktop β k) (blockCSeq g m K Ktop β (k + 1)),
      blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y) ∧
    (((∀ y ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop),
          blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y) ∧
        blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k) ∨
      ((¬ ∀ y ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop),
          blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y) ∧
        blockCSeq g m K Ktop β (k + 1) < blockUpperCapReal g m K Ktop ∧
        pbcMap g β (blockCSeq g m K Ktop β (k + 1)) = blockDSeq g m K Ktop β (k + 1))) := by
  have hspec := blockNextC_spec (u := blockUpperCapReal g m K Ktop) hg
    (d' := blockDSeq g m K Ktop β (k + 1)) (c := blockCSeq g m K Ktop β k) hdc
  have hceq : blockCSeq g m K Ktop β (k + 1) =
      blockNextC g β (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k)
        (blockUpperCapReal g m K Ktop : WithTop ℝ) := by
    rw [coe_blockUpperCapReal]; rfl
  rw [← hceq, coe_blockUpperCapReal] at hspec
  exact hspec

/-- Once `blockDCPair` repeats at step $k$, it stays constant at $(d_k(\beta), c_k(\beta))$ for all
$n \ge k$. -/
lemma blockDCPair_const_of_eq {g : ℝ → ℝ} {m : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {β : ℝ} {k : ℕ}
    (heq : blockDCPair g m K Ktop β (k + 1) = blockDCPair g m K Ktop β k) :
    ∀ n ≥ k, blockDCPair g m K Ktop β n = blockDCPair g m K Ktop β k := by
  have hiter : ∀ t : ℕ, blockDCPair g m K Ktop β (k + t) = blockDCPair g m K Ktop β k := by
    intro t; induction t with
    | zero => rfl
    | succ t ih =>
      change (let cur := blockDCPair g m K Ktop β (k + t)
        let dNext := blockNextD g (K 0) β cur.1 cur.2
        let cNext := blockNextC g β dNext cur.2 (blockUpperCap g m K Ktop)
        (dNext, cNext)) = blockDCPair g m K Ktop β k
      rw [ih]; exact heq
  intro n hn
  simpa only [Nat.add_sub_of_le hn] using hiter (n - k)

/-- If $c_{k+1}(\beta) = c_k(\beta)$, idempotence of `blockNextD` at fixed $c_k(\beta)$ yields
$d_{k+2}(\beta) = d_{k+1}(\beta)$ and $c_{k+2}(\beta) = c_{k+1}(\beta)$. -/
lemma blockDCPair_succ_succ_eq_of_cSeq_eq {g : ℝ → ℝ} {m : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {β : ℝ} (hg : Continuous g) {k : ℕ}
    (hd : K 0 < blockDSeq g m K Ktop β k)
    (hK₀ : pbcMap g β (K 0) < blockCSeq g m K Ktop β k)
    (hdc : pbcMap g β (blockDSeq g m K Ktop β k) ≤ blockCSeq g m K Ktop β k)
    (hc_eq : blockCSeq g m K Ktop β (k + 1) = blockCSeq g m K Ktop β k) :
    blockDCPair g m K Ktop β (k + 2) = blockDCPair g m K Ktop β (k + 1) := by
  classical
  have hspec1 := blockDSeq_succ_spec hg hd hK₀ hdc
  have hd2_eq : blockDSeq g m K Ktop β (k + 2) = blockDSeq g m K Ktop β (k + 1) := by
    change blockNextD g (K 0) β (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β (k + 1)) =
      _
    rw [hc_eq]
    dsimp only [blockNextD]
    split_ifs with hstop
    · rfl
    · refine le_antisymm ?_ ?_
      · have hd1_mem : blockDSeq g m K Ktop β (k + 1) ∈
            {x ∈ Set.Ioc (K 0) (blockDSeq g m K Ktop β (k + 1)) |
              ∀ y ∈ Set.Icc x (blockDSeq g m K Ktop β (k + 1)),
                pbcMap g β y ≤ blockCSeq g m K Ktop β k} :=
          ⟨⟨hspec1.1, le_rfl⟩, fun y hy ↦ by
            have hy_eq : y = blockDSeq g m K Ktop β (k + 1) := le_antisymm hy.2 hy.1
            rw [hy_eq]; exact hspec1.2.2.1 _ ⟨le_rfl, hspec1.2.1⟩⟩
        exact csInf_le ⟨K 0, fun z hz ↦ hz.1.1.le⟩ hd1_mem
      · refine le_csInf ⟨blockDSeq g m K Ktop β (k + 1), ⟨hspec1.1, le_rfl⟩, fun y hy ↦ by
          have hy_eq : y = blockDSeq g m K Ktop β (k + 1) := le_antisymm hy.2 hy.1
          rw [hy_eq]; exact hspec1.2.2.1 _ ⟨le_rfl, hspec1.2.1⟩⟩ fun x hx ↦ ?_
        rcases hspec1.2.2.2 with ⟨hall0, heq0⟩ | ⟨hnot0, _⟩
        · exact absurd (fun y hy ↦ hall0 y ⟨hy.1, le_trans hy.2 hspec1.2.1⟩) hstop
        · have hd1_inf : blockDSeq g m K Ktop β (k + 1) =
              sInf {z ∈ Set.Ioc (K 0) (blockDSeq g m K Ktop β k) |
                ∀ y ∈ Set.Icc z (blockDSeq g m K Ktop β k),
                  pbcMap g β y ≤ blockCSeq g m K Ktop β k} := by
            change blockNextD g (K 0) β (blockDSeq g m K Ktop β k) (blockCSeq g m K Ktop β k) = _
            dsimp only [blockNextD]
            exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot0
          rw [hd1_inf]
          refine csInf_le ⟨K 0, fun z hz ↦ hz.1.1.le⟩ ⟨⟨hx.1.1, le_trans hx.1.2 hspec1.2.1⟩,
            fun y hy ↦ ?_⟩
          rcases le_or_gt y (blockDSeq g m K Ktop β (k + 1)) with hyle | hygt
          · exact hx.2 y ⟨hy.1, hyle⟩
          · exact hspec1.2.2.1 y ⟨hygt.le, hy.2⟩
  have hc2_eq : blockCSeq g m K Ktop β (k + 2) = blockCSeq g m K Ktop β (k + 1) := by
    change blockNextC g β (blockDSeq g m K Ktop β (k + 2)) (blockCSeq g m K Ktop β (k + 1))
      (blockUpperCap g m K Ktop) = blockCSeq g m K Ktop β (k + 1)
    rw [hd2_eq, hc_eq]
    exact hc_eq
  exact Prod.ext hd2_eq hc2_eq

/-- If $d_{k+2}(\beta) = d_{k+1}(\beta)$, idempotence of `blockNextC` at fixed $d_{k+1}(\beta)$
yields $c_{k+2}(\beta) = c_{k+1}(\beta)$ and hence
`blockDCPair (k + 2) = blockDCPair (k + 1)`. -/
lemma blockDCPair_succ_succ_eq_of_dSeq_succ_eq {g : ℝ → ℝ} {m : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {β : ℝ} (hg : Continuous g) {k : ℕ}
    (hdc : blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β (blockCSeq g m K Ktop β k))
    (hd_eq : blockDSeq g m K Ktop β (k + 2) = blockDSeq g m K Ktop β (k + 1)) :
    blockDCPair g m K Ktop β (k + 2) = blockDCPair g m K Ktop β (k + 1) := by
  classical
  have hspec1 := blockCSeq_succ_spec hg hdc
  have hc2_eq : blockCSeq g m K Ktop β (k + 2) = blockCSeq g m K Ktop β (k + 1) := by
    change blockNextC g β (blockDSeq g m K Ktop β (k + 2)) (blockCSeq g m K Ktop β (k + 1))
      (blockUpperCap g m K Ktop) = _
    rw [hd_eq]
    dsimp only [blockNextC]
    split_ifs with hstop
    · rfl
    · rcases hspec1.2.2 with ⟨hall0, heq0⟩ | ⟨hnot0, hlt_u, _⟩
      · exact absurd (fun y hy ↦ hall0 y (heq0 ▸ hy)) hstop
      · have hcu : blockCSeq g m K Ktop β (k + 1) < blockUpperCapReal g m K Ktop := hlt_u
        have hmem1 : blockCSeq g m K Ktop β (k + 1) ∈
            {x ∈ upperIco (blockCSeq g m K Ktop β (k + 1)) (blockUpperCap g m K Ktop) |
              ∀ y ∈ Set.Icc (blockCSeq g m K Ktop β (k + 1)) x,
                blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y} := by
          refine ⟨by rw [← coe_blockUpperCapReal, upperIco_coe]; exact ⟨le_rfl, hcu⟩,
            fun y hy ↦ ?_⟩
          have hy_eq : y = blockCSeq g m K Ktop β (k + 1) := le_antisymm hy.2 hy.1
          rw [hy_eq]; exact hspec1.2.1 _ ⟨hspec1.1, le_rfl⟩
        have hbdd2 : BddAbove
            {x ∈ upperIco (blockCSeq g m K Ktop β (k + 1)) (blockUpperCap g m K Ktop) |
              ∀ y ∈ Set.Icc (blockCSeq g m K Ktop β (k + 1)) x,
                blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y} := by
          refine ⟨blockUpperCapReal g m K Ktop, fun x hx ↦ ?_⟩
          have hx' := hx.1; rw [← coe_blockUpperCapReal, upperIco_coe] at hx'; exact hx'.2.le
        refine le_antisymm ?_ (le_csSup hbdd2 hmem1)
        refine csSup_le ⟨_, hmem1⟩ fun x hx ↦ ?_
        have hc1_sup : blockCSeq g m K Ktop β (k + 1) =
            sSup {z ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop) |
              ∀ y ∈ Set.Icc (blockCSeq g m K Ktop β k) z,
                blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y} := by
          change blockNextC g β (blockDSeq g m K Ktop β (k + 1)) (blockCSeq g m K Ktop β k)
            (blockUpperCap g m K Ktop) = _
          dsimp only [blockNextC]
          exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hnot0
        rw [hc1_sup]
        have hbdd1 : BddAbove
            {z ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop) |
              ∀ y ∈ Set.Icc (blockCSeq g m K Ktop β k) z,
                blockDSeq g m K Ktop β (k + 1) ≤ pbcMap g β y} := by
          refine ⟨blockUpperCapReal g m K Ktop, fun z hz ↦ ?_⟩
          have hz' := hz.1; rw [← coe_blockUpperCapReal, upperIco_coe] at hz'; exact hz'.2.le
        have hx_up : x ∈ upperIco (blockCSeq g m K Ktop β k) (blockUpperCap g m K Ktop) := by
          have hx' := hx.1
          rw [← coe_blockUpperCapReal, upperIco_coe] at hx' ⊢
          exact ⟨le_trans hspec1.1 hx'.1, hx'.2⟩
        refine le_csSup hbdd1 ⟨hx_up, fun y hy ↦ ?_⟩
        rcases le_or_gt y (blockCSeq g m K Ktop β (k + 1)) with hyle | hygt
        · exact hspec1.2.1 y ⟨hy.1, hyle⟩
        · exact hx.2 y ⟨hygt.le, hy.2⟩
  exact Prod.ext hd_eq hc2_eq

/-- On an admissible circulation block, $K_{2m+1} \le g_m$ and $g(x) \le g_m$ on
$[K_0, K_{2m+1}]$. -/
lemma blockGMax_bounds {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    K (2 * m + 1) ≤ blockGMax g m K ∧
      ∀ x ∈ Set.Icc (K 0) (K (2 * m + 1)), g x ≤ blockGMax g m K := by
  have hmap := h.toArbEquilibriaMap
  have hlt := h.two_m_add_three_lt
  have hK01 : K 0 < K (2 * m + 1) := hmap.lt_of_lt (by omega) (by omega)
  have hbdd : BddAbove (g '' Set.Icc (K 0) (K (2 * m + 1))) :=
    (isCompact_Icc.image hmap.continuous).bddAbove
  have hall : ∀ x ∈ Set.Icc (K 0) (K (2 * m + 1)), g x ≤ blockGMax g m K := fun x hx ↦ by
    rw [blockGMax_apply]
    exact le_csSup hbdd ⟨x, hx, rfl⟩
  refine ⟨?_, hall⟩
  have hmem : K (2 * m + 1) ∈ Set.Icc (K 0) (K (2 * m + 1)) := ⟨hK01.le, le_rfl⟩
  have hval := hall (K (2 * m + 1)) hmem
  rwa [hmap.map_K (by omega)] at hval

/-- Equivalence `(K (2 * m + 3) : WithTop ℝ) < blockUpperCap g m K Ktop ↔ K (2 * m + 3) <
blockGMax g m K` and `↔ K (2 * m + 3) < blockUpperCapReal g m K Ktop`. -/
lemma coe_lt_blockUpperCap_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) :
    (((K (2 * m + 3) : ℝ) : WithTop ℝ) < blockUpperCap g m K Ktop ↔
      K (2 * m + 3) < blockGMax g m K) ∧
    (((K (2 * m + 3) : ℝ) : WithTop ℝ) < blockUpperCap g m K Ktop ↔
      K (2 * m + 3) < blockUpperCapReal g m K Ktop) := by
  have hKtop : ((K (2 * m + 3) : ℝ) : WithTop ℝ) < Ktop :=
    h.toArbEquilibriaMap.coe_lt_Ktop h.two_m_add_three_lt
  refine ⟨?_, by rw [← coe_blockUpperCapReal, WithTop.coe_lt_coe]⟩
  rw [blockUpperCap_apply, lt_min_iff, WithTop.coe_lt_coe]
  exact ⟨fun h' ↦ h'.1, fun h' ↦ ⟨h', hKtop⟩⟩

/-- For $\beta \in (\beta_0, 1)$, `pbcMap g β` maps $[K_0, K_{2m+1}]$ into
$[K_0, \text{blockUpperCapReal}]$. -/
lemma pbcMap_le_blockUpperCapReal {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    {β x : ℝ} (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hx : x ∈ Set.Icc (K 0) (K (2 * m + 1))) :
    pbcMap g β x ≤ blockUpperCapReal g m K Ktop := by
  have hβ0 : 0 < β := lt_trans h.blockBetaZero_mem_Ioo.1 hβ.1
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  obtain ⟨hKm, hgmax⟩ := blockGMax_bounds h
  have hle_gm : pbcMap g β x ≤ blockGMax g m K := by
    rw [pbcMap_apply]
    nlinarith [hgmax x hx, hx.2]
  rw [← WithTop.coe_le_coe, coe_blockUpperCapReal, blockUpperCap_apply, le_min_iff]
  refine ⟨WithTop.coe_le_coe.mpr hle_gm, ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K
      (by have := h.two_m_add_three_lt; omega))]
    exact (h.toArbEquilibriaMap.coe_lt_Ktop (by have := h.two_m_add_three_lt; omega)).le
  · have hx_upp : x ∈ upperIoo (K 0) Ktop := mem_upperIoo.mpr
      ⟨hgt, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hx.2)
        (h.toArbEquilibriaMap.coe_lt_Ktop (by have := h.two_m_add_three_lt; omega))⟩
    exact (mem_upperIoo.mp (h.mapsTo_upperIoo_of_gt_blockBetaZero ⟨hβ.1, hβ.2.le⟩ hx_upp)).2.le

/-- `blockLowerKappa g m K β` lies in $[K_0, K_{2m+1}]$ and attains the maximum of `pbcMap g β`
on $[K_0, K_{2m+1}]$. -/
theorem blockLowerKappa_spec {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) (β : ℝ) :
    blockLowerKappa g m K β ∈ Set.Icc (K 0) (K (2 * m + 1)) ∧
    pbcMap g β (blockLowerKappa g m K β) =
      sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1))) := by
  have hlt := h.two_m_add_three_lt
  have hK01 : K 0 < K (2 * m + 1) := h.toArbEquilibriaMap.lt_of_lt (by omega) (by omega)
  have hcont : Continuous (pbcMap g β) := continuous_pbcMap h.toArbEquilibriaMap.continuous β
  set I := Set.Icc (K 0) (K (2 * m + 1))
  set M := sSup (pbcMap g β '' I)
  obtain ⟨x₀, hx₀I, hx₀max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hK01.le)
    hcont.continuousOn
  have hbddI : BddAbove (pbcMap g β '' I) := (isCompact_Icc.image hcont).bddAbove
  have hx₀M : pbcMap g β x₀ = M := le_antisymm (le_csSup hbddI ⟨x₀, hx₀I, rfl⟩)
    (csSup_le ⟨pbcMap g β x₀, x₀, hx₀I, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx₀max hy))
  set A := {y ∈ I | pbcMap g β y = M}
  have hAne : A.Nonempty := ⟨x₀, hx₀I, hx₀M⟩
  have hAcl : IsClosed A := isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have hAbdd : BddAbove A := ⟨K (2 * m + 1), fun y hy ↦ hy.1.2⟩
  have hmem : sSup A ∈ A := hAcl.csSup_mem hAne hAbdd
  rw [blockLowerKappa_apply]
  exact hmem

/-- `blockUpperKappa g m K Ktop β` lies in
$[K_{2m+3}, \max\{K_{2m+3}, \text{blockUpperCapReal}\}]$ and attains the minimum of `pbcMap g β`
there. -/
theorem blockUpperKappa_spec {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus) (β : ℝ) :
    let u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
    blockUpperKappa g m K Ktop β ∈ Set.Icc (K (2 * m + 3)) u ∧
    pbcMap g β (blockUpperKappa g m K Ktop β) =
      sInf (pbcMap g β '' Set.Icc (K (2 * m + 3)) u) := by
  dsimp only
  set u := max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)
  have hle : K (2 * m + 3) ≤ u := le_max_left _ _
  have hcont : Continuous (pbcMap g β) := continuous_pbcMap h.toArbEquilibriaMap.continuous β
  set I := Set.Icc (K (2 * m + 3)) u
  set M := sInf (pbcMap g β '' I)
  obtain ⟨x₀, hx₀I, hx₀min⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hle)
    hcont.continuousOn
  have hbddI : BddBelow (pbcMap g β '' I) := (isCompact_Icc.image hcont).bddBelow
  have hx₀M : pbcMap g β x₀ = M := le_antisymm
    (le_csInf ⟨pbcMap g β x₀, x₀, hx₀I, rfl⟩ (by rintro _ ⟨y, hy, rfl⟩; exact hx₀min hy))
    (csInf_le hbddI ⟨x₀, hx₀I, rfl⟩)
  set A := {y ∈ I | pbcMap g β y = M}
  have hAne : A.Nonempty := ⟨x₀, hx₀I, hx₀M⟩
  have hAcl : IsClosed A := isClosed_Icc.inter (isClosed_eq hcont continuous_const)
  have hAbdd : BddBelow A := ⟨K (2 * m + 3), fun y hy ↦ hy.1.1⟩
  have hmem : sInf A ∈ A := hAcl.csInf_mem hAne hAbdd
  rw [blockUpperKappa_apply]
  exact hmem

/-- When `(K (2 * m + 3) : WithTop ℝ) < blockUpperCap g m K Ktop`, the minimum of `pbcMap g β` at
`blockUpperKappa` equals its infimum over the open interval
`upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)`. -/
lemma pbcMap_blockUpperKappa_eq_sInf_upperIoo {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ}
    {Lminus Lplus : ℕ → WithTop ℝ} (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcap : ((K (2 * m + 3) : ℝ) : WithTop ℝ) < blockUpperCap g m K Ktop) (β : ℝ) :
    pbcMap g β (blockUpperKappa g m K Ktop β) =
      sInf (pbcMap g β '' upperIoo (K (2 * m + 3)) (blockUpperCap g m K Ktop)) := by
  have hlt_u : K (2 * m + 3) < blockUpperCapReal g m K Ktop :=
    (coe_lt_blockUpperCap_iff h).2.mp hcap
  have hcont : Continuous (pbcMap g β) := continuous_pbcMap h.toArbEquilibriaMap.continuous β
  obtain ⟨_, hval⟩ := blockUpperKappa_spec h β
  rw [hval, max_eq_right hlt_u.le, ← coe_blockUpperCapReal, upperIoo_coe]
  set u := blockUpperCapReal g m K Ktop
  have hbdd_cl : BddBelow (pbcMap g β '' Set.Icc (K (2 * m + 3)) u) :=
    (isCompact_Icc.image hcont).bddBelow
  have hne_oo : (pbcMap g β '' Set.Ioo (K (2 * m + 3)) u).Nonempty :=
    (Set.nonempty_Ioo.mpr hlt_u).image _
  refine le_antisymm
    (le_csInf hne_oo fun _ ⟨y, hy, hy_eq⟩ ↦
      hy_eq ▸ csInf_le hbdd_cl ⟨y, Set.Ioo_subset_Icc_self hy, rfl⟩) ?_
  have hcl : IsClosed {z : ℝ | sInf (pbcMap g β '' Set.Ioo (K (2 * m + 3)) u) ≤ pbcMap g β z} :=
    isClosed_le continuous_const hcont
  have hsub := hcl.closure_subset_iff.mpr fun y hy ↦
    csInf_le (hbdd_cl.mono (Set.image_mono Set.Ioo_subset_Icc_self)) ⟨y, hy, rfl⟩
  rw [closure_Ioo hlt_u.ne] at hsub
  exact le_csInf ((Set.nonempty_Icc.mpr hlt_u.le).image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hsub hy

end Papers.arxiv_2208_08980
