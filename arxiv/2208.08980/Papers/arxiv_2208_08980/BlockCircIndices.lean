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

public import Papers.arxiv_2208_08980.BlockAttracting

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Stochastic Circulation Blocks and Extremizer Segment Indices

Formalizes strict-displacement circulation blocks (`IsStochCirculationBlock`), two-sided
circulation overshoot (`HasBlockCirculation`), and the extremizer segment indices `blockTau` and
`blockTheta` together with outer-segment dominance from Appendix 6.3.4 of Elena Braverman and
Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy prediction-based control*
(`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».upperIcc`: closed-left interval $[a, b]$ with extended upper
  endpoint $b \in \mathbb{R} \cup \{\infty\}$.
* `Papers.«arxiv-2208.08980».IsStochCirculationBlock`: `IsCirculationBlock` with $g(x) \neq x$ on
  all open segments $(K_p, K_{p+1})$.
* `Papers.«arxiv-2208.08980».HasBlockCirculation` and
  `Papers.«arxiv-2208.08980».blockBetaOne_eq_blockBetaZero_of_not_hasBlockCirculation`: two-sided
  overshoot condition at $\beta_0$ and $\beta_1 = \beta_0$ when it fails.
* `Papers.«arxiv-2208.08980».blockTau`, `Papers.«arxiv-2208.08980».blockTheta`,
  `Papers.«arxiv-2208.08980».blockTau_spec`, `Papers.«arxiv-2208.08980».blockTheta_spec`,
  `Papers.«arxiv-2208.08980».pbcMap_lt_blockLowerKappa_of_le_two_tau`, and
  `Papers.«arxiv-2208.08980».pbcMap_blockUpperKappa_lt_of_ge_two_theta`: extremizer segment
  indices and outer-segment dominance.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{as:stochmr}`, `\eqref{def:tautheta}` (lines 1437--1457): `IsStochCirculationBlock`,
    `HasBlockCirculation`, `blockTau`, `blockTheta`, `blockTau_spec`, `blockTheta_spec`,
    `pbcMap_lt_blockLowerKappa_of_le_two_tau`, `pbcMap_blockUpperKappa_lt_of_ge_two_theta`.

## Formalization notes

* In `\eqref{def:tautheta}` (line 1452), `arXiv:2208.08980v1` writes $s > m + 1$ in the definition
  of $\theta$; `blockTheta` uses $m + 1 \le s < m + r$ so that `blockTheta_spec` remains valid for
  $r = 2$ (witnessed in `Papers.«arxiv-2208.08980».BlockStochErrata`).
-/

public section

namespace Papers.arxiv_2208_08980

private lemma pbc_bddA {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddAbove (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddAbove

private lemma pbc_bddB {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddBelow (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddBelow

/-! ### 1. Closed-Left Intervals, Strict Displacement, and Block Circulation -/

/-- Closed-left interval $[a, b] \subseteq \mathbb{R}$ with extended upper endpoint $b$. -/
def upperIcc (a : ℝ) (b : WithTop ℝ) : Set ℝ := {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) ≤ b}

/-- Definitional unfolding of `upperIcc`. -/
lemma upperIcc_def (a : ℝ) (b : WithTop ℝ) :
    upperIcc a b = {x : ℝ | a ≤ x ∧ (x : WithTop ℝ) ≤ b} := by rfl

@[simp, grind =] lemma mem_upperIcc {a x : ℝ} {b : WithTop ℝ} :
    x ∈ upperIcc a b ↔ a ≤ x ∧ (x : WithTop ℝ) ≤ b := by rfl

@[simp, grind =] lemma upperIcc_top (a : ℝ) : upperIcc a ⊤ = Set.Ici a := by ext; simp

@[simp, grind =] lemma upperIcc_coe (a b : ℝ) :
    upperIcc a (b : WithTop ℝ) = Set.Icc a b := by ext; simp

/-- Strict-displacement circulation block: `IsCirculationBlock` with $g(x) \neq x$ on open
segments. -/
def IsStochCirculationBlock (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  IsCirculationBlock g m r K Ktop Lminus Lplus ∧
  ∀ p < 2 * (m + r), ∀ x ∈ segIoo K (2 * (m + r)) Ktop p, g x ≠ x

/-- Definitional unfolding of `IsStochCirculationBlock`. -/
lemma isStochCirculationBlock_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : IsStochCirculationBlock g m r K Ktop Lminus Lplus =
      (IsCirculationBlock g m r K Ktop Lminus Lplus ∧
      ∀ p < 2 * (m + r), ∀ x ∈ segIoo K (2 * (m + r)) Ktop p, g x ≠ x) := by rfl

@[simp, grind =] lemma isStochCirculationBlock_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} :
    IsStochCirculationBlock g m r K Ktop Lminus Lplus ↔
      IsCirculationBlock g m r K Ktop Lminus Lplus ∧
      ∀ p < 2 * (m + r), ∀ x ∈ segIoo K (2 * (m + r)) Ktop p, g x ≠ x := by rfl

namespace IsStochCirculationBlock

variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

/-- Underlying `IsCirculationBlock` structure. -/
lemma toCirculationBlock (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus) :
    IsCirculationBlock g m r K Ktop Lminus Lplus := (isStochCirculationBlock_iff.mp h).1

/-- Absence of interior fixed points $g(x) \neq x$ on `segIoo`. -/
lemma map_ne_self (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus) {p : ℕ}
    (hp : p < 2 * (m + r)) {x : ℝ} (hx : x ∈ segIoo K (2 * (m + r)) Ktop p) : g x ≠ x :=
  (isStochCirculationBlock_iff.mp h).2 p hp x hx

/-- Strict positive displacement $0 < g(x) - x$ on even open segments. -/
lemma even_sub_pos (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus) {p : ℕ}
    (hp : p < 2 * (m + r)) (he : Even p) {x : ℝ} (hx : x ∈ segIoo K (2 * (m + r)) Ktop p) :
    0 < g x - x :=
  lt_of_le_of_ne (h.toCirculationBlock.toArbEquilibriaMap.even_sub_nonneg hp he hx)
    (sub_ne_zero.mpr (h.map_ne_self hp hx)).symm

/-- Strict negative displacement $g(x) - x < 0$ on odd open segments. -/
lemma odd_sub_neg (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus) {p : ℕ}
    (hp : p < 2 * (m + r)) (ho : Odd p) {x : ℝ} (hx : x ∈ segIoo K (2 * (m + r)) Ktop p) :
    g x - x < 0 :=
  lt_of_le_of_ne (h.toCirculationBlock.toArbEquilibriaMap.odd_sub_nonpos hp ho hx)
    (sub_ne_zero.mpr (h.map_ne_self hp hx))

/-- Fixed points of $g$ in `upperIoo (K 0) Ktop` are precisely $K_j$ for $0 < j < 2(m+r)$. -/
theorem isFixedPt_iff_of_mem_upperIoo (h : IsStochCirculationBlock g m r K Ktop Lminus Lplus)
    {x : ℝ} (hx : x ∈ upperIoo (K 0) Ktop) :
    Function.IsFixedPt g x ↔ ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧ x = K j := by
  have hm := h.toCirculationBlock.toArbEquilibriaMap
  refine ⟨fun hf ↦ ?_, fun ⟨j, _, hj, heq⟩ ↦ heq ▸ hm.isFixedPt_K hj⟩
  rcases hm.eq_K_or_mem_segIoo hx with ⟨j, hj0, hj, rfl⟩ | ⟨p, hp, hs⟩
  · exact ⟨j, hj0, hj, rfl⟩
  · exact absurd hf.eq (h.map_ne_self hp hs)

end IsStochCirculationBlock

/-- Two-sided overshoot $G(\beta_0, \underline{\kappa}(\beta_0)) > K_{2m+3}$ and
$G(\beta_0, \bar{\kappa}(\beta_0)) < K_{2m+1}$. -/
def HasBlockCirculation (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : Prop :=
  let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
  K (2 * m + 3) < pbcMap g β₀ (blockLowerKappa g m K β₀) ∧
  pbcMap g β₀ (blockUpperKappa g m K Ktop β₀) < K (2 * m + 1)

/-- Definitional unfolding of `HasBlockCirculation`. -/
lemma hasBlockCirculation_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : HasBlockCirculation g m r K Ktop Lminus Lplus =
      (let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
      K (2 * m + 3) < pbcMap g β₀ (blockLowerKappa g m K β₀) ∧
      pbcMap g β₀ (blockUpperKappa g m K Ktop β₀) < K (2 * m + 1)) := by rfl

@[simp, grind =] lemma hasBlockCirculation_iff {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ} :
    HasBlockCirculation g m r K Ktop Lminus Lplus ↔
      K (2 * m + 3) < pbcMap g (blockBetaZero g m r K Ktop Lminus Lplus)
        (blockLowerKappa g m K (blockBetaZero g m r K Ktop Lminus Lplus)) ∧
      pbcMap g (blockBetaZero g m r K Ktop Lminus Lplus)
        (blockUpperKappa g m K Ktop (blockBetaZero g m r K Ktop Lminus Lplus)) <
        K (2 * m + 1) := by rfl

/-- Under `HasBlockCirculation`, `K (2 * m + 3)` lies strictly below `blockUpperCap`. -/
lemma HasBlockCirculation.coe_lt_blockUpperCap {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    ((K (2 * m + 3) : ℝ) : WithTop ℝ) < blockUpperCap g m K Ktop := by
  rw [(coe_lt_blockUpperCap_iff h).2]; by_contra! hle
  have hm := (blockUpperKappa_spec h (blockBetaZero g m r K Ktop Lminus Lplus)).1
  rw [max_eq_left hle] at hm; have h1 := (hasBlockCirculation_iff.mp hcirc).2
  rw [le_antisymm hm.2 hm.1,
    pbcMap_of_isFixedPt (h.toArbEquilibriaMap.isFixedPt_K h.two_m_add_three_lt)] at h1
  linarith [h.toArbEquilibriaMap.lt_of_lt (by omega : 2 * m + 1 < 2 * m + 3)
    h.two_m_add_three_lt]

/-- Without `HasBlockCirculation`, $\beta_1 = \beta_0$. -/
theorem blockBetaOne_eq_blockBetaZero_of_not_hasBlockCirculation {g : ℝ → ℝ} {m r : ℕ}
    {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hnot : ¬ HasBlockCirculation g m r K Ktop Lminus Lplus) :
    blockBetaOne g m r K Ktop Lminus Lplus = blockBetaZero g m r K Ktop Lminus Lplus := by
  symm; rw [blockBetaZero_eq_blockBetaOne_iff h]
  set β₀ := blockBetaZero g m r K Ktop Lminus Lplus; have hβ₀ := h.blockBetaZero_mem_Ioo
  have hlt3 := h.two_m_add_three_lt; have hc := h.toArbEquilibriaMap.continuous
  have h13 := h.toArbEquilibriaMap.lt_of_lt (by omega : 2 * m + 1 < 2 * m + 3) hlt3
  rw [hasBlockCirculation_iff, not_and_or, not_lt, not_lt] at hnot; intro β hβ
  refine blockKZero_lt_top_of_mem_blockBetaOneSet h (mem_blockBetaOneSet.mpr ⟨hβ, ?_⟩)
  obtain ⟨hκL, hκL_v⟩ := blockLowerKappa_spec h β
  obtain ⟨_, _, _, _, _, _, hdLim, hcLim⟩ := blockDCSeq_monotone_and_tendsto h β
  rcases hnot with hle | hge
  · left; rw [← hκL_v]
    have := le_trans ((blockLowerKappa_spec h β₀).2 ▸
      le_csSup (pbc_bddA hc β₀) ⟨_, hκL, rfl⟩) hle
    obtain ⟨hμ, hr⟩ := pbcMap_reparam_Ioo hβ₀ hβ (blockLowerKappa g m K β)
    exact lt_of_lt_of_le (by rw [hr]; nlinarith [hμ.1, sub_pos.mpr hμ.2, hκL.2, h13]) hcLim.1
  · by_cases hcap : ((K (2 * m + 3) : ℝ) : WithTop ℝ) < blockUpperCap g m K Ktop
    · right; refine ⟨hcap, ?_⟩; rw [← pbcMap_blockUpperKappa_eq_sInf_upperIoo h hcap β]
      obtain ⟨hκU, _⟩ := blockUpperKappa_spec h β
      have := le_trans hge ((blockUpperKappa_spec h β₀).2 ▸
        csInf_le (pbc_bddB hc β₀) ⟨_, hκU, rfl⟩)
      obtain ⟨hμ, hr⟩ := pbcMap_reparam_Ioo hβ₀ hβ (blockUpperKappa g m K Ktop β)
      exact lt_of_le_of_lt hdLim.2 (by rw [hr]; nlinarith [hμ.1, sub_pos.mpr hμ.2, hκU.1, h13])
    · left; rw [← hκL_v]
      have hg := le_trans ((blockGMax_bounds h).2 _ hκL)
        (not_lt.mp (mt (coe_lt_blockUpperCap_iff h).1.mpr hcap))
      exact lt_of_lt_of_le (by rw [pbcMap_apply]; nlinarith [hβ₀.1, hβ.1, hβ.2, hκL.2, hg])
        hcLim.1

/-! ### 2. Extremizer Segment Indices `blockTau` and `blockTheta` -/

/-- Left extremizer index $\tau = \inf\{s \le m : \underline{\kappa}(\beta_0) \le
K_{2s+1}\}$. -/
noncomputable def blockTau (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℕ :=
  sInf {s : ℕ | s ≤ m ∧
    blockLowerKappa g m K (blockBetaZero g m r K Ktop Lminus Lplus) ≤ K (2 * s + 1)}

/-- Definitional unfolding of `blockTau`. -/
lemma blockTau_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : blockTau g m r K Ktop Lminus Lplus =
      sInf {s : ℕ | s ≤ m ∧ blockLowerKappa g m K
        (blockBetaZero g m r K Ktop Lminus Lplus) ≤ K (2 * s + 1)} := by rfl

/-- Right extremizer index $\theta = \sup\{s : m + 1 \le s < m + r \wedge K_{2s+1} \le
\bar{\kappa}(\beta_0)\}$. -/
noncomputable def blockTheta (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : ℕ :=
  sSup {s : ℕ | m + 1 ≤ s ∧ s < m + r ∧
    K (2 * s + 1) ≤ blockUpperKappa g m K Ktop (blockBetaZero g m r K Ktop Lminus Lplus)}

/-- Definitional unfolding of `blockTheta`. -/
lemma blockTheta_def (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Ktop : WithTop ℝ)
    (Lminus Lplus : ℕ → WithTop ℝ) : blockTheta g m r K Ktop Lminus Lplus =
      sSup {s : ℕ | m + 1 ≤ s ∧ s < m + r ∧ K (2 * s + 1) ≤
        blockUpperKappa g m K Ktop (blockBetaZero g m r K Ktop Lminus Lplus)} := by rfl

private lemma nat_sSup_mem {S : Set ℕ} (hne : S.Nonempty) (hbdd : BddAbove S) : sSup S ∈ S := by
  by_contra hnot; obtain ⟨x, hx⟩ := hne
  have hlt : ∀ y ∈ S, y < sSup S :=
    fun y hy ↦ lt_of_le_of_ne (le_csSup hbdd hy) fun e ↦ hnot (e ▸ hy)
  have := csSup_le ⟨x, hx⟩ fun y hy ↦ Nat.le_sub_one_of_lt (hlt y hy)
  have := hlt x hx; omega

section Extremizers
variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

/-- `blockTau ≤ m` and `blockLowerKappa g m K β₀ ∈ Set.Ioo (K (2 * blockTau))
(K (2 * blockTau + 1))`. -/
theorem blockTau_spec (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
    let τ := blockTau g m r K Ktop Lminus Lplus
    τ ≤ m ∧ blockLowerKappa g m K β₀ ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) := by
  dsimp only; set β₀ := blockBetaZero g m r K Ktop Lminus Lplus
  set S : Set ℕ := {s : ℕ | s ≤ m ∧ blockLowerKappa g m K β₀ ≤ K (2 * s + 1)}
  have hm := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  have hβ₀ := h.blockBetaZero_mem_Ioo; obtain ⟨hκL, _⟩ := blockLowerKappa_spec h β₀
  have hgt3 := (hasBlockCirculation_iff.mp hcirc).1
  obtain ⟨hτm, hτK⟩ : blockTau g m r K Ktop Lminus Lplus ∈ S :=
    blockTau_def g m r K Ktop Lminus Lplus ▸ csInf_mem ⟨m, le_rfl, hκL.2⟩
  have hne : ∀ p < 2 * (m + r), blockLowerKappa g m K β₀ ≠ K p := fun p hp heq ↦ by
    by_cases hp_le : p ≤ 2 * m + 3
    · rw [heq, pbcMap_of_isFixedPt (hm.isFixedPt_K hp)] at hgt3
      exact not_lt_of_ge (hm.le_of_le hp_le hlt3) hgt3
    · linarith [hκL.2, hm.lt_of_lt (by omega : 2 * m + 1 < p) hp]
  refine ⟨hτm, ?_, lt_of_le_of_ne hτK (hne _ (by omega))⟩
  rcases Nat.eq_zero_or_pos (blockTau g m r K Ktop Lminus Lplus) with h0 | hpos
  · exact h0 ▸ lt_of_le_of_ne hκL.1 (hne 0 (by omega)).symm
  · obtain ⟨s, hs⟩ : ∃ s, blockTau g m r K Ktop Lminus Lplus = s + 1 :=
      ⟨blockTau g m r K Ktop Lminus Lplus - 1, by omega⟩
    have hs_gt : K (2 * s + 1) < blockLowerKappa g m K β₀ := not_le.mp fun hle ↦ by
      have : blockTau g m r K Ktop Lminus Lplus ≤ s :=
        blockTau_def g m r K Ktop Lminus Lplus ▸ csInf_le (OrderBot.bddBelow S) ⟨by omega, hle⟩
      omega
    rw [hs, show 2 * (s + 1) = 2 * s + 2 by ring]
    refine lt_of_le_of_ne (not_lt.mp fun hlt ↦ ?_) (hne _ (by omega)).symm
    have hseg : blockLowerKappa g m K β₀ ∈ segIoo K (2 * (m + r)) Ktop (2 * s + 1) := by
      rw [segIoo_of_add_one_lt (by omega)]; exact ⟨hs_gt, hlt⟩
    linarith [mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hβ₀.2).le
      (hm.odd_sub_nonpos (by omega) ⟨s, rfl⟩ hseg),
      pbcMap_sub_self g β₀ (blockLowerKappa g m K β₀),
      hm.le_of_le (p := 2 * s + 2) (by omega) hlt3]

/-- `m + 1 ≤ blockTheta < m + r` and
`blockUpperKappa g m K Ktop β₀ ∈ segIoo K (2 * (m + r)) Ktop (2 * blockTheta + 1)`. -/
theorem blockTheta_spec (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) :
    let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
    let θ := blockTheta g m r K Ktop Lminus Lplus
    m + 1 ≤ θ ∧ θ < m + r ∧
    blockUpperKappa g m K Ktop β₀ ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) := by
  dsimp only; set β₀ := blockBetaZero g m r K Ktop Lminus Lplus
  set S : Set ℕ :=
    {s : ℕ | m + 1 ≤ s ∧ s < m + r ∧ K (2 * s + 1) ≤ blockUpperKappa g m K Ktop β₀}
  have hm := h.toArbEquilibriaMap; have hβ₀ := h.blockBetaZero_mem_Ioo; have hr2 := h.two_le_r
  have hlt_u := (coe_lt_blockUpperCap_iff h).2.mp (hcirc.coe_lt_blockUpperCap h)
  obtain ⟨hκU, _⟩ := blockUpperKappa_spec h β₀; rw [max_eq_right hlt_u.le] at hκU
  have hlt1 := (hasBlockCirculation_iff.mp hcirc).2
  have hSbdd : BddAbove S := ⟨m + r, fun _ hs ↦ hs.2.1.le⟩
  obtain ⟨hθ_ge, hθ_lt, hθ_K⟩ : blockTheta g m r K Ktop Lminus Lplus ∈ S :=
    blockTheta_def g m r K Ktop Lminus Lplus ▸ nat_sSup_mem ⟨m + 1, le_rfl, by omega,
      by simpa [show 2 * (m + 1) + 1 = 2 * m + 3 by ring] using hκU.1⟩ hSbdd
  have hne : ∀ p : ℕ, 2 * m + 1 ≤ p → p < 2 * (m + r) →
      blockUpperKappa g m K Ktop β₀ ≠ K p := fun p hp1 hp2 heq ↦ by
    rw [heq, pbcMap_of_isFixedPt (hm.isFixedPt_K hp2)] at hlt1
    exact not_lt_of_ge (hm.le_of_le hp1 hp2) hlt1
  refine ⟨hθ_ge, hθ_lt, mem_segIoo_iff.mpr
    ⟨lt_of_le_of_ne hθ_K (hne _ (by omega) (by omega)).symm, ?_⟩⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hθ_lt) with htop | hmr
  · rw [equilAt_of_ge (by omega)]
    have hle_Ktop : (blockUpperKappa g m K Ktop β₀ : WithTop ℝ) ≤ Ktop :=
      le_trans (WithTop.coe_le_coe.mpr hκU.2)
        (by rw [coe_blockUpperCapReal, blockUpperCap_apply]; exact min_le_right _ _)
    refine lt_of_le_of_ne hle_Ktop fun heq ↦ ?_
    rw [pbcMap_of_isFixedPt (hm.map_of_Ktop_eq heq.symm)] at hlt1
    exact not_lt_of_ge (WithTop.coe_lt_coe.mp (heq.symm ▸ hm.coe_lt_Ktop (by omega))).le hlt1
  · rw [equilAt_of_lt (by omega), WithTop.coe_lt_coe]
    have hlt_next : blockUpperKappa g m K Ktop β₀ <
        K (2 * (blockTheta g m r K Ktop Lminus Lplus + 1) + 1) := not_le.mp fun hge ↦ by
      have hle : blockTheta g m r K Ktop Lminus Lplus + 1 ≤ sSup S :=
        le_csSup hSbdd ⟨by omega, hmr, hge⟩
      rw [← blockTheta_def] at hle; omega
    refine lt_of_le_of_ne (not_lt.mp fun hgt ↦ ?_) (hne _ (by omega) (by omega))
    have hseg : blockUpperKappa g m K Ktop β₀ ∈
        segIoo K (2 * (m + r)) Ktop (2 * (blockTheta g m r K Ktop Lminus Lplus + 1)) := by
      rw [segIoo_of_add_one_lt (by omega)]
      exact ⟨by simpa only [show 2 * (blockTheta g m r K Ktop Lminus Lplus + 1) =
        2 * blockTheta g m r K Ktop Lminus Lplus + 2 by ring] using hgt, hlt_next⟩
    linarith [mul_nonneg (sub_pos.mpr hβ₀.2).le (hm.even_sub_nonneg (by omega)
      ⟨blockTheta g m r K Ktop Lminus Lplus + 1, by ring⟩ hseg),
      pbcMap_sub_self g β₀ (blockUpperKappa g m K Ktop β₀),
      hm.le_of_le (p := 2 * m + 1) (q := 2 * blockTheta g m r K Ktop Lminus Lplus + 2)
        (by omega) (by omega)]

/-- Left outer-segment dominance on $[K_0, K_{2\tau}]$ for $\beta \in (\beta_0, 1)$. -/
theorem pbcMap_lt_blockLowerKappa_of_le_two_tau
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) {β x : ℝ}
    (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hx : x ∈ Set.Icc (K 0) (K (2 * blockTau g m r K Ktop Lminus Lplus))) :
    let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
    let τ := blockTau g m r K Ktop Lminus Lplus
    pbcMap g β x < pbcMap g β (blockLowerKappa g m K β₀) ∧
    pbcMap g β (blockLowerKappa g m K β₀) ≤
      sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) := by
  dsimp only; set β₀ := blockBetaZero g m r K Ktop Lminus Lplus
  obtain ⟨hτ_le, hκL⟩ := blockTau_spec h hcirc; have hlt3 := h.two_m_add_three_lt
  have hc := h.toArbEquilibriaMap.continuous
  have h0_le : pbcMap g β₀ x ≤ pbcMap g β₀ (blockLowerKappa g m K β₀) :=
    (blockLowerKappa_spec h β₀).2 ▸ le_csSup (pbc_bddA hc β₀)
      ⟨x, ⟨hx.1, le_trans hx.2 (h.toArbEquilibriaMap.le_of_le (by omega) (by omega))⟩, rfl⟩
  obtain ⟨hμ, hrx⟩ := pbcMap_reparam_Ioo h.blockBetaZero_mem_Ioo hβ x
  obtain ⟨_, hrκ⟩ := pbcMap_reparam_Ioo h.blockBetaZero_mem_Ioo hβ (blockLowerKappa g m K β₀)
  exact ⟨by rw [hrx, hrκ]; nlinarith [hμ.1, sub_pos.mpr hμ.2, lt_of_le_of_lt hx.2 hκL.1],
    le_csSup (pbc_bddA hc β) ⟨_, Set.Ioo_subset_Icc_self hκL, rfl⟩⟩

/-- Right outer-segment dominance on $[K_{2\theta+2}, \text{blockUpperCapReal}]$ when
$2\theta + 2 < 2(m + r)$. -/
theorem pbcMap_blockUpperKappa_lt_of_ge_two_theta
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hθ2 : 2 * blockTheta g m r K Ktop Lminus Lplus + 2 < 2 * (m + r)) {β x : ℝ}
    (hβ : β ∈ Set.Ioo (blockBetaZero g m r K Ktop Lminus Lplus) 1)
    (hx : x ∈ Set.Icc (K (2 * blockTheta g m r K Ktop Lminus Lplus + 2))
      (blockUpperCapReal g m K Ktop)) :
    let β₀ := blockBetaZero g m r K Ktop Lminus Lplus
    let θ := blockTheta g m r K Ktop Lminus Lplus
    sInf (pbcMap g β '' Set.Icc (K (2 * θ + 1)) (K (2 * θ + 2))) ≤
      pbcMap g β (blockUpperKappa g m K Ktop β₀) ∧
    pbcMap g β (blockUpperKappa g m K Ktop β₀) < pbcMap g β x := by
  dsimp only; set β₀ := blockBetaZero g m r K Ktop Lminus Lplus
  obtain ⟨_, _, hκU⟩ := blockTheta_spec h hcirc; rw [segIoo_of_add_one_lt hθ2] at hκU
  have hc := h.toArbEquilibriaMap.continuous
  have h0_ge : pbcMap g β₀ (blockUpperKappa g m K Ktop β₀) ≤ pbcMap g β₀ x :=
    (blockUpperKappa_spec h β₀).2 ▸ csInf_le (pbc_bddB hc β₀)
      ⟨x, ⟨le_trans (h.toArbEquilibriaMap.le_of_le (by omega) hθ2) hx.1,
        le_trans hx.2 (le_max_right _ _)⟩, rfl⟩
  obtain ⟨hμ, hrx⟩ := pbcMap_reparam_Ioo h.blockBetaZero_mem_Ioo hβ x
  obtain ⟨_, hrκ⟩ := pbcMap_reparam_Ioo h.blockBetaZero_mem_Ioo hβ (blockUpperKappa g m K Ktop β₀)
  refine ⟨csInf_le (pbc_bddB hc β) ⟨_, Set.Ioo_subset_Icc_self hκU, rfl⟩, ?_⟩
  rw [hrx, hrκ]; nlinarith [hμ.1, sub_pos.mpr hμ.2, lt_of_lt_of_le hκU.2 hx.1]

end Extremizers

end Papers.arxiv_2208_08980
