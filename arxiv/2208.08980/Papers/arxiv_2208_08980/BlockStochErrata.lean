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

public import Papers.arxiv_2208_08980.BlockStochWindow

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Counterexamples for Appendix 6.3.4 Discrepancies

Constructs explicit piecewise-linear strict-displacement circulation blocks witnessing source
discrepancies in Appendix 6.3.4 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple
equilibria and cycles with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».erratumK`, `Papers.«arxiv-2208.08980».erratumLminus`,
  `Papers.«arxiv-2208.08980».erratumLplus`, `Papers.«arxiv-2208.08980».erratumBlockMap`:
  strict-displacement block ($m = 0, r = 2$) with active circulation window $(1 / 2, 6 / 11)$.
* `Papers.«arxiv-2208.08980».erratum_tautheta_strict_gt_counterexample`: refutes strict $s > m + 1$
  in `\eqref{def:tautheta}` when $r = 2$.
* `Papers.«arxiv-2208.08980».erratum_rem_aux3_cSeq_one_counterexample`: refutes
  $c_1(\beta) \in (K_{2\theta+1}, K_{2\theta+2})$ in `\label{rem:aux3}` (`\eqref{eq:incl}`).
* `Papers.«arxiv-2208.08980».erratum_beta3Set_empty_counterexample`: witnesses `beta3Set = ∅`
  under all standing hypotheses (`\eqref{cond:notempty}`), refuting line 1529.
* `Papers.«arxiv-2208.08980».erratumCasesK`, `Papers.«arxiv-2208.08980».erratumCasesLminus`,
  `Papers.«arxiv-2208.08980».erratumCasesLplus`, `Papers.«arxiv-2208.08980».erratumCasesMap`, and
  `Papers.«arxiv-2208.08980».erratum_rem_cases_inf_below_two_tau_counterexample`: strict
  displacement block ($m = 1, r = 3$) refuting the unguarded full-tail invariance and infimum
  bounds on $(K_{2\theta+1}, K_{2(m+r)})$ in `\label{rem:cases}` and `\label{thm:stochmr}`.
* `Papers.«arxiv-2208.08980».erratumStochRemK`, `Papers.«arxiv-2208.08980».erratumStochRemLminus`,
  `Papers.«arxiv-2208.08980».erratumStochRemLplus`,
  `Papers.«arxiv-2208.08980».erratumStochRemMap`, and
  `Papers.«arxiv-2208.08980».erratum_rem_stoch_m_pos_counterexample`: strict-displacement block
  ($m = 1, r = 2$) refuting the unguarded $m \ge 1$ claim in `\label{rem:stoch}`.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:tautheta}` (line 1452): `erratum_tautheta_strict_gt_counterexample`.
  * `\label{rem:aux3}`, `\eqref{eq:incl}` (lines 1495--1505):
    `erratum_rem_aux3_cSeq_one_counterexample`.
  * Line 1529: `erratum_beta3Set_empty_counterexample`.
  * `\label{rem:cases}`, `\label{thm:stochmr}` (lines 1508--1510, 1564--1567):
    `erratum_rem_cases_inf_below_two_tau_counterexample`.
  * `\label{rem:stoch}` (lines 1512--1518): `erratum_rem_stoch_m_pos_counterexample`.
-/

public section

namespace Papers.arxiv_2208_08980

private lemma pbc_bddA {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddAbove (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddAbove

private lemma pbc_bddB {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddBelow (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddBelow

/-- Equilibrium grid $K = (0, 4, 5, 6, 20, \dots)$ for `erratumBlockMap` ($m = 0, r = 2$). -/
def erratumK (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 4 else if j = 2 then 5 else if j = 3 then 6 else
    (16 : ℝ) + j

/-- Definitional unfolding of `erratumK`. -/
lemma erratumK_def : erratumK = fun j : ℕ ↦
    if j = 0 then 0 else if j = 1 then 4 else if j = 2 then 5 else if j = 3 then 6 else
      (16 : ℝ) + j := by rfl

@[simp, grind =] lemma erratumK_apply (j : ℕ) : erratumK j =
    if j = 0 then 0 else if j = 1 then 4 else if j = 2 then 5 else if j = 3 then 6 else
      (16 : ℝ) + j := by rfl

/-- Left Lipschitz constants $(10, 1, \dots)$ for `erratumBlockMap`. -/
def erratumLminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ((10 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `erratumLminus`. -/
lemma erratumLminus_def :
    erratumLminus = fun i ↦ if i = 0 then ((10 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by
  rfl

@[simp, grind =] lemma erratumLminus_apply (i : ℕ) :
    erratumLminus i = if i = 0 then ((10 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by rfl

/-- Right Lipschitz constants $(1, 7, \dots)$ for `erratumBlockMap`. -/
def erratumLplus (i : ℕ) : WithTop ℝ :=
  if i = 1 then ((7 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `erratumLplus`. -/
lemma erratumLplus_def :
    erratumLplus = fun i ↦ if i = 1 then ((7 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by
  rfl

@[simp, grind =] lemma erratumLplus_apply (i : ℕ) :
    erratumLplus i = if i = 1 then ((7 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by rfl

/-- Continuous piecewise-linear map on $[0, 20]$ witnessing the three Appendix 6.3.4 errata. -/
noncomputable def erratumBlockMap (x : ℝ) : ℝ :=
  if x ≤ 6 then
    if x ≤ 0 then 0 else if x ≤ 7 / 2 then (18 / 7) * x else if x ≤ 4 then 44 - 10 * x
    else if x ≤ 9 / 2 then 4 else if x ≤ 11 / 2 then 2 * x - 5 else 6
  else if x ≤ 9 then 21 - (5 / 2) * x else if x ≤ 15 then (75 - 9 * x) / 4
  else if x ≤ 20 then 7 * x - 120 else 20

/-- Definitional unfolding of `erratumBlockMap`. -/
lemma erratumBlockMap_def : erratumBlockMap = fun x ↦
    if x ≤ 6 then
      if x ≤ 0 then 0 else if x ≤ 7 / 2 then (18 / 7) * x else if x ≤ 4 then 44 - 10 * x
      else if x ≤ 9 / 2 then 4 else if x ≤ 11 / 2 then 2 * x - 5 else 6
    else if x ≤ 9 then 21 - (5 / 2) * x else if x ≤ 15 then (75 - 9 * x) / 4
    else if x ≤ 20 then 7 * x - 120 else 20 := by rfl

@[simp, grind =] lemma erratumBlockMap_apply (x : ℝ) : erratumBlockMap x =
    if x ≤ 6 then
      if x ≤ 0 then 0 else if x ≤ 7 / 2 then (18 / 7) * x else if x ≤ 4 then 44 - 10 * x
      else if x ≤ 9 / 2 then 4 else if x ≤ 11 / 2 then 2 * x - 5 else 6
    else if x ≤ 9 then 21 - (5 / 2) * x else if x ≤ 15 then (75 - 9 * x) / 4
    else if x ≤ 20 then 7 * x - 120 else 20 := by rfl

private lemma cont_if_le {f h : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hh : Continuous h)
    (heq : f c = h c) : Continuous (fun x ↦ if x ≤ c then f x else h x) :=
  hf.if_le hh continuous_id continuous_const fun _ hx ↦ hx ▸ heq

private lemma continuous_ebm : Continuous erratumBlockMap := by
  refine cont_if_le (cont_if_le continuous_const (cont_if_le (by fun_prop) (cont_if_le
    (by fun_prop) (cont_if_le continuous_const (cont_if_le (by fun_prop) continuous_const
    (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
    (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le (by fun_prop)
      continuous_const (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)

private lemma ebm_0_4 {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) :
    erratumBlockMap x = if x ≤ 7 / 2 then (18 / 7) * x else 44 - 10 * x := by
  dsimp [erratumBlockMap]; split_ifs <;> linarith

private lemma ebm_6_20 {x : ℝ} (hx6 : 6 < x) (hx20 : x ≤ 20) :
    erratumBlockMap x = if x ≤ 9 then 21 - (5 / 2) * x else
      if x ≤ 15 then (75 - 9 * x) / 4 else 7 * x - 120 := by
  dsimp [erratumBlockMap]; split_ifs <;> linarith

private lemma ebm_sup_04 {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    sSup (pbcMap erratumBlockMap β '' Set.Icc (erratumK 0) (erratumK 1)) =
      max 4 (9 - (11 / 2) * β) := by
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr (by norm_num [erratumK])).image _)
    fun _ ⟨x, hx, heq⟩ ↦ by
      simp only [erratumK] at hx; norm_num at hx
      rw [← heq, pbcMap_apply, ebm_0_4 hx.1 hx.2]; split_ifs with h72
      · refine le_max_of_le_right ?_
        linarith [mul_le_mul_of_nonneg_left h72 (by nlinarith [hβ.1, hβ.2] :
          0 ≤ (1 - β) * (18 / 7) + β)]
      · have hcx : (1 - β) * (44 - 10 * x) + β * x = 4 + (11 * β - 10) * (x - 4) := by ring
        rcases le_or_gt (11 * β - 10) 0 with h11 | h11
        · exact le_max_of_le_right
            (by linarith [mul_le_mul_of_nonpos_left (by linarith : 7 / 2 ≤ x) h11])
        · exact le_max_of_le_left (by
            have hle0 : x - 4 ≤ 0 := by linarith [hx.2]
            linarith [mul_nonpos_of_nonneg_of_nonpos h11.le hle0]))
    (max_le (le_csSup (pbc_bddA continuous_ebm β) ⟨4, ⟨by norm_num [erratumK],
      by norm_num [erratumK]⟩, by rw [pbcMap_apply]; norm_num [erratumBlockMap]; ring⟩)
      (le_csSup (pbc_bddA continuous_ebm β) ⟨7 / 2, ⟨by norm_num [erratumK],
        by norm_num [erratumK]⟩, by rw [pbcMap_apply]; norm_num [erratumBlockMap]; ring⟩))

private lemma ebm_6_20_lb {β x : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) (hx6 : 6 ≤ x)
    (hx20 : x ≤ 20) :
    2 * β - 1 < pbcMap erratumBlockMap β x ∧
      (x ≤ 9 → 15 / 4 ≤ pbcMap erratumBlockMap β x) := by
  rw [pbcMap_apply]; rcases eq_or_lt_of_le hx6 with rfl | hx6'
  · norm_num [erratumBlockMap]; constructor <;> linarith [hβ.1, hβ.2]
  · rw [ebm_6_20 hx6' hx20]; split_ifs with h9 h15
    · have hid : (1 - β) * (21 - (5 / 2) * x) + β * x - 15 / 4 =
          (9 - x) / 3 * (9 / 4) + (x - 6) / 3 * (21 / 2 * (β - 1 / 2)) := by ring
      have := mul_nonneg (by linarith : 0 ≤ (9 - x) / 3) (by norm_num : (0 : ℝ) ≤ 9 / 4)
      have := mul_nonneg (by linarith : 0 ≤ (x - 6) / 3)
        (by linarith [hβ.1] : 0 ≤ 21 / 2 * (β - 1 / 2))
      exact ⟨by linarith [hβ.2], fun _ ↦ by linarith⟩
    · have hid : (1 - β) * ((75 - 9 * x) / 4) + β * x - (2 * β - 1) =
          (15 - x) / 6 * ((17 / 2) * β - 1 / 2) + (x - 9) / 6 * (14 * (2 * β - 1)) := by ring
      have := mul_nonneg (by linarith : 0 ≤ (15 - x) / 6)
        (by linarith [hβ.1] : 0 ≤ (17 / 2) * β - 1 / 2)
      have := mul_pos (by linarith : 0 < (x - 9) / 6)
        (by linarith [hβ.1] : 0 < 14 * (2 * β - 1))
      exact ⟨by linarith, fun hx9 ↦ absurd hx9 h9⟩
    · have hid : (1 - β) * (7 * x - 120) + β * x - (2 * β - 1) =
          (7 - 6 * β) * (x - 15) + 14 * (2 * β - 1) := by ring
      have := mul_pos (by linarith [hβ.2] : 0 < 7 - 6 * β) (by linarith : 0 < x - 15)
      exact ⟨by linarith [hβ.1], fun hx9 ↦ absurd (le_trans hx9 (by norm_num)) h9⟩

private lemma erratumBlockMap_props :
    IsStochCirculationBlock erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    blockBetaZero erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 / 2 ∧
    HasBlockCirculation erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    blockTau erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 0 ∧
    blockTheta erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 ∧
    blockUpperCapReal erratumBlockMap 0 erratumK (20 : ℝ) = 9 ∧
    underBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 / 2 ∧
    barBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 6 / 11 ∧
    HasActiveBeta2Window erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus := by
  have hseg : (∀ x ∈ Set.Ioo (0 : ℝ) 4, x < erratumBlockMap x ∧ erratumBlockMap x ≤ 9 ∧
      erratumBlockMap x - 4 ≤ 10 * (4 - x)) ∧
      (∀ x ∈ Set.Ioo (4 : ℝ) 5, 4 ≤ erratumBlockMap x ∧ erratumBlockMap x < x) ∧
      (∀ x ∈ Set.Ioo (5 : ℝ) 6, x < erratumBlockMap x ∧ erratumBlockMap x - 6 ≤ 6 - x) ∧
      (∀ x ∈ Set.Ioo (6 : ℝ) 20, 6 - erratumBlockMap x ≤ 7 * (x - 6) ∧ erratumBlockMap x < x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 20, 0 ≤ erratumBlockMap x + x ∧ erratumBlockMap x + x ≤ 40) :=
    ⟨fun x hx ↦ by rw [ebm_0_4 hx.1.le hx.2.le]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;>
        linarith [hx.1, hx.2],
      fun x hx ↦ by dsimp [erratumBlockMap]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by dsimp [erratumBlockMap]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by rw [ebm_6_20 hx.1 hx.2.le]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x ⟨_, _⟩ ↦ by dsimp [erratumBlockMap]; constructor <;> (split_ifs <;> linarith)⟩
  have hstoch : IsStochCirculationBlock erratumBlockMap 0 2 erratumK (20 : ℝ)
      erratumLminus erratumLplus := by
    refine isStochCirculationBlock_iff.mpr ⟨isCirculationBlock_iff.mpr ⟨le_rfl,
      isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr
        ⟨by omega, continuous_ebm, ⟨fun j hj ↦ ?_, WithTop.coe_lt_coe.mpr (by norm_num [erratumK])⟩,
          ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun p hp ↦ ⟨fun he x hx ↦ ?_, fun ho x hx ↦ ?_⟩,
          fun ht ↦ absurd ht WithTop.coe_ne_top⟩,
        isArbOneSidedLip_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, Or.inl ⟨2, rfl⟩⟩,
      fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩, fun p hp x hx ↦ ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> norm_num [erratumK]
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
        norm_num [erratumK, erratumBlockMap]
    · cases WithTop.coe_inj.mp hk; norm_num [erratumBlockMap]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        linarith [(hseg.1 x (by simpa [erratumK] using hx)).1]
      · exact absurd he (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        linarith [(hseg.2.2.1 x (by simpa [erratumK] using hx)).1]
      · exact absurd he (by decide)
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        linarith [(hseg.2.1 x (by simpa [erratumK] using hx)).2]
      · exact absurd ho (by decide)
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        linarith [(hseg.2.2.2.1 x (by simpa [erratumK] using hx)).2]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine ⟨by norm_num [erratumLplus], fun L hL x hx ↦ ?_⟩
      · cases WithTop.coe_inj.mp (by simpa [erratumLplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [-erratumBlockMap_apply, erratumK] at hx ⊢; linarith [(hseg.2.1 x hx).1, hx.1]
      · cases WithTop.coe_inj.mp (by simpa [erratumLplus] using hL.symm)
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        norm_num [-erratumBlockMap_apply, erratumK] at hx ⊢; linarith [(hseg.2.2.2.1 x hx).1]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        refine ⟨by norm_num [erratumLminus], fun L k hL hk x hx ↦ ?_⟩
      · cases WithTop.coe_inj.mp (by simpa [erratumLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumK] using hk.symm)
        exact (hseg.1 x (by simpa [erratumK] using hx)).2.2
      · cases WithTop.coe_inj.mp (by simpa [erratumLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumK] using hk.symm)
        simpa [erratumK] using (hseg.2.2.1 x (by simpa [erratumK] using hx)).2
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        norm_num [erratumLminus, erratumLplus, WithTop.coe_lt_top]
    · rw [show i = 0 by omega, mem_iPlusSet]; norm_num [erratumLminus, erratumLplus]
    · rw [show i = 1 by omega, mem_iMinusSet]; norm_num [erratumLminus, erratumLplus]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hseg.1 x (by simpa [erratumK] using hx)).1.ne'
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hseg.2.1 x (by simpa [erratumK] using hx)).2.ne
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hseg.2.2.1 x (by simpa [erratumK] using hx)).1.ne'
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        exact (hseg.2.2.2.1 x (by simpa [erratumK] using hx)).2.ne
  have hblk := hstoch.toCirculationBlock
  have hbarL : barL erratumBlockMap 4 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 := by
    have hL0 : leftBoundLip erratumBlockMap (erratumK 0) (20 : ℝ) = 1 := by
      rw [leftBoundLip_apply, upperIoo_coe]; dsimp [erratumK]
      exact max_eq_left (csSup_le ((Set.nonempty_Ioo.mpr (by norm_num)).image _)
        fun _ ⟨x, hx, he⟩ ↦ he ▸ (div_le_one (by linarith [hx.1])).mpr
          (by linarith [(hseg.2.2.2.2 x hx).1]))
    have hR0 : rightBoundLip erratumBlockMap (erratumK 0) (20 : ℝ) = 1 := by
      rw [rightBoundLip_coe]; dsimp [erratumK]
      exact max_eq_left (csSup_le ((Set.nonempty_Ioo.mpr (by norm_num)).image _)
        fun _ ⟨x, hx, he⟩ ↦ he ▸ (div_le_one (by linarith [hx.2])).mpr
          (by linarith [(hseg.2.2.2.2 x hx).2]))
    rw [barL_def, hL0, hR0]; refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ 1 (Finset.mem_insert_self _ _))
    simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
    rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
    · exact le_rfl
    · exact le_rfl
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        simp [minLip_apply, erratumLminus, erratumLplus]
  have hβ0 : blockBetaZero erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus =
      1 / 2 := by rw [hblk.blockBetaZero_eq, show 2 * (0 + 2) = 4 by rfl, hbarL]; norm_num
  have hgmax : blockGMax erratumBlockMap 0 erratumK = 9 := by
    rw [blockGMax_apply]; refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr
      (by norm_num [erratumK])).image _) fun _ ⟨x, hx, heq⟩ ↦ by
        simp only [erratumK] at hx; norm_num at hx
        rw [← heq, ebm_0_4 hx.1 hx.2]; split_ifs <;> linarith [hx.1, hx.2])
      (le_csSup (isCompact_Icc.image continuous_ebm).bddAbove ⟨7 / 2,
        ⟨by norm_num [erratumK], by norm_num [erratumK]⟩, by norm_num [erratumBlockMap]⟩)
  have hcap : blockUpperCapReal erratumBlockMap 0 erratumK (20 : ℝ) = 9 := by
    rw [blockUpperCapReal_apply, blockUpperCap_apply, hgmax,
      show min ((9 : ℝ) : WithTop ℝ) (20 : ℝ) = (9 : ℝ) from
        min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]; rfl
  have hLgt : 6 < pbcMap erratumBlockMap (1 / 2) (blockLowerKappa erratumBlockMap 0 erratumK
      (1 / 2)) := by
    rw [(blockLowerKappa_spec hblk (1 / 2)).2]
    exact lt_of_lt_of_le (by norm_num [pbcMap_apply, erratumBlockMap]) (le_csSup
      (pbc_bddA continuous_ebm (1 / 2)) ⟨7 / 2, ⟨by norm_num [erratumK],
        by norm_num [erratumK]⟩, rfl⟩)
  have hUlt : pbcMap erratumBlockMap (1 / 2)
      (blockUpperKappa erratumBlockMap 0 erratumK (20 : ℝ) (1 / 2)) < 4 := by
    rw [(blockUpperKappa_spec hblk (1 / 2)).2, hcap,
      show max (erratumK (2 * 0 + 3)) 9 = 9 by norm_num [erratumK]]
    exact lt_of_le_of_lt (csInf_le (pbc_bddB continuous_ebm (1 / 2))
      ⟨9, ⟨by norm_num [erratumK], le_rfl⟩, rfl⟩) (by norm_num [pbcMap_apply, erratumBlockMap])
  have hcirc : HasBlockCirculation erratumBlockMap 0 2 erratumK (20 : ℝ)
      erratumLminus erratumLplus := by
    rw [hasBlockCirculation_iff, hβ0]; exact ⟨by simpa [erratumK] using hLgt,
      by simpa [erratumK] using hUlt⟩
  have hτ : blockTau erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 0 :=
    Nat.eq_zero_of_le_zero (blockTau_spec hblk hcirc).1
  have hθ : blockTheta erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 := by
    have := blockTheta_spec hblk hcirc; omega
  obtain ⟨h21_ne, h21_ge, h21_lt, h21_eq⟩ := beta21_bounds hblk hcirc
  obtain ⟨h23_ne, h23_ge, h23_lt, h23_eq⟩ := beta23_bounds hblk hcirc
  have h_half : ∀ {b : ℝ} {S : Set ℝ}, 1 / 2 ≤ b → b < 1 → S = Set.Ioo b 1 →
      (∀ β ∈ Set.Ioo (1 / 2 : ℝ) 1, β ∈ S) → b = 1 / 2 := fun {b S} hge hb1 hS hmem ↦
    le_antisymm (not_lt.mp fun hgt ↦ by
      let β := (1 / 2 + b) / 2
      have := hmem β ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
      rw [hS] at this; linarith [this.1, show β < b by dsimp [β]; linarith]) hge
  have hb21 : beta21 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 / 2 :=
    h_half (hβ0 ▸ h21_ge) h21_lt h21_eq fun β hβ_Ioo ↦ by
      rw [mem_beta21Set, hβ0, hτ, hθ, equilAt_of_ge le_rfl, WithTop.coe_lt_coe]
      refine ⟨hβ_Ioo, ?_, ?_⟩
      · rw [Set.Icc_self, Set.image_singleton, csSup_singleton,
          pbcMap_of_isFixedPt (hblk.toArbEquilibriaMap.isFixedPt_K (by omega))]
        norm_num [erratumK]
      · rw [ebm_sup_04 hβ_Ioo]
        exact max_lt (by norm_num [erratumK]) (by norm_num [erratumK]; linarith [hβ_Ioo.1])
  have hb23 : beta23 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 / 2 :=
    h_half (hβ0 ▸ h23_ge) h23_lt h23_eq fun β hβ_Ioo ↦ by
      rw [mem_beta23Set, hβ0, hτ, hθ, equilAt_of_ge le_rfl, upperIcc_coe]
      refine ⟨hβ_Ioo, ?_, lt_of_lt_of_le (b := 2 * β - 1)
          (by norm_num [erratumK]; linarith [hβ_Ioo.1])
          (le_csInf ((Set.nonempty_Icc.mpr (by norm_num [erratumK])).image _)
            fun _ ⟨x, hx, he⟩ ↦ he ▸ (ebm_6_20_lb hβ_Ioo hx.1 hx.2).1.le)⟩
      rw [Set.Icc_self, Set.image_singleton, csInf_singleton,
        pbcMap_of_isFixedPt (hblk.toArbEquilibriaMap.isFixedPt_K hblk.two_m_add_three_lt)]
      norm_num [erratumK]
  have hunder : underBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus =
      1 / 2 := by rw [underBeta2_def, hb21, hb23, max_self]
  have hb22_set : beta22Set erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus =
      Set.Ioo (1 / 2 : ℝ) (6 / 11) := by
    ext β; rw [mem_beta22Set, hb21, hτ, hθ]; constructor
    · rintro ⟨hβ, hgt⟩; rw [ebm_sup_04 hβ] at hgt
      refine ⟨hβ.1, ?_⟩; dsimp [erratumK] at hgt; rcases lt_max_iff.mp hgt with h4 | h9 <;> linarith
    · intro hβ; refine ⟨⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩, ?_⟩
      rw [ebm_sup_04 ⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩]
      exact lt_max_of_lt_right (by norm_num [erratumK]; linarith [hβ.2])
  have hb22 : beta22 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 6 / 11 := by
    rw [beta22_def, hb22_set, csSup_Ioo (by norm_num)]
  have hne22 : (beta22Set erratumBlockMap 0 2 erratumK (20 : ℝ)
      erratumLminus erratumLplus).Nonempty := hb22_set ▸ Set.nonempty_Ioo.mpr (by norm_num)
  have hmem24 : ∀ β ∈ Set.Ioo (1 / 2 : ℝ) (19 / 30),
      β ∈ beta24Set erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus :=
    fun β hβ ↦ by
      rw [mem_beta24Set, hb23, hτ, hθ, equilAt_of_ge le_rfl, upperIcc_coe]
      refine ⟨⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩, lt_of_le_of_lt (csInf_le
        (pbc_bddB continuous_ebm β) ⟨15, ⟨by norm_num [erratumK], by norm_num⟩, rfl⟩) ?_⟩
      rw [pbcMap_apply]; norm_num [erratumK, erratumBlockMap]; linarith [hβ.2]
  have hne24 : (beta24Set erratumBlockMap 0 2 erratumK (20 : ℝ)
      erratumLminus erratumLplus).Nonempty := ⟨7 / 12, hmem24 (7 / 12) (by norm_num)⟩
  have hb24_ge : 19 / 30 ≤ beta24 erratumBlockMap 0 2 erratumK (20 : ℝ)
      erratumLminus erratumLplus := by
    rw [beta24_def]
    exact le_of_forall_lt_imp_le_of_dense fun q hq ↦ le_trans (le_max_left _ _)
      (le_csSup (((rem_beta1234_bounds hblk hcirc).2.1 hne24).2.2.1 ▸ bddAbove_Ioo)
        (hmem24 (max q (3 / 5)) ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
          max_lt hq (by norm_num)⟩))
  have hbar : barBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus =
      6 / 11 := by rw [barBeta2_def, hb22]; exact min_eq_left (le_trans (by norm_num) hb24_ge)
  exact ⟨hstoch, hβ0, hcirc, hτ, hθ, hcap, hunder, hbar,
    hasActiveBeta2Window_iff.mpr ⟨h21_ne, hne22, h23_ne, hne24, by rw [hunder, hbar]; norm_num⟩⟩

/-- Counterexample refuting strict `s > m + 1` in the printed definition of $\theta$: with
$m = 0, r = 2$, no integer satisfies $1 < s < 2$. -/
theorem erratum_tautheta_strict_gt_counterexample :
    let β₀ := blockBetaZero erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus
    IsStochCirculationBlock erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    HasBlockCirculation erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    {s : ℕ | 0 + 1 < s ∧ s < 0 + 2 ∧ erratumK (2 * s + 1) ≤
      blockUpperKappa erratumBlockMap 0 erratumK (20 : ℝ) β₀} = ∅ ∧
    blockUpperKappa erratumBlockMap 0 erratumK (20 : ℝ) β₀ ∉
      segIoo erratumK (2 * (0 + 2)) (20 : ℝ) (2 * 0 + 1) ∧
    blockTheta erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 ∧
    blockUpperKappa erratumBlockMap 0 erratumK (20 : ℝ) β₀ ∈
      segIoo erratumK (2 * (0 + 2)) (20 : ℝ) (2 * 1 + 1) := by
  dsimp only; obtain ⟨hst, _, hcirc, _, hθ, _, _, _, _⟩ := erratumBlockMap_props
  have hseg := (blockTheta_spec hst.toCirculationBlock hcirc).2.2; rw [hθ] at hseg
  refine ⟨hst, hcirc, Set.eq_empty_iff_forall_notMem.mpr fun s ⟨hs1, hs2, _⟩ ↦ by omega,
    fun hm ↦ ?_, hθ, hseg⟩
  rw [segIoo_of_add_one_lt (by omega)] at hm
  rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hseg
  norm_num [erratumK] at hm hseg; linarith

/-- Counterexample refuting unconditional $c_k(\beta) \in (K_{2\theta+1}, K_{2\theta+2})$ at
$k = 1$ on $(\underline{\beta}_2, \bar{\beta}_2)$. -/
theorem erratum_rem_aux3_cSeq_one_counterexample :
    IsStochCirculationBlock erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    HasBlockCirculation erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    HasActiveBeta2Window erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    underBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 1 / 2 ∧
    barBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = 6 / 11 ∧
    ∀ β ∈ Set.Ioo (1 / 2 : ℝ) (6 / 11),
      blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 ∈ Set.Ioo (7 / 2 : ℝ) (32 / 9) ∧
      (∀ y ∈ upperIco (erratumK 3) (blockUpperCap erratumBlockMap 0 erratumK (20 : ℝ)),
        blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 ≤ pbcMap erratumBlockMap β y) ∧
      blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 = erratumK 3 ∧
      blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 ∉
        segIoo erratumK (2 * (0 + 2)) (20 : ℝ) (2 * blockTheta erratumBlockMap 0 2 erratumK
          (20 : ℝ) erratumLminus erratumLplus + 1) := by
  obtain ⟨hst, _, hcirc, _, hθ, hcap, hunder, hbar, hwin⟩ := erratumBlockMap_props
  have hblk := hst.toCirculationBlock; have hmap := hblk.toArbEquilibriaMap
  refine ⟨hst, hcirc, hwin, hunder, hbar, fun β hβ ↦ ?_⟩
  have hβ_Ioo : β ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩
  have hc0 : blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 0 = 6 := by simp [erratumK]
  have hd1_b : blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 ∈ Set.Ioo (7 / 2 : ℝ) (32 / 9) :=
    by
    have hcore0 := blockDCSeq_core hblk β 0
    have hK0c : pbcMap erratumBlockMap β (erratumK 0) <
        blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 0 := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega)), hc0]; norm_num [erratumK]
    have hds := blockDSeq_succ_spec (m := 0) (K := erratumK) (Ktop := (20 : ℝ)) (β := β)
      hmap.continuous (k := 0) hcore0.1 hK0c hcore0.2.2.2.2.2.2.1
    rcases hds.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
    · exfalso; have := hall (7 / 2) ⟨by norm_num [erratumK], by norm_num [erratumK]⟩
      rw [hc0, pbcMap_apply] at this; norm_num [erratumBlockMap] at this; linarith [hβ.2]
    · have hmem := (blockDCSeq_core hblk β 1).2.1
      have hgt72 : 7 / 2 < blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 := by
        by_contra! hle
        have := hds.2.2.1 (7 / 2) ⟨hle, by simp [erratumK]; norm_num⟩
        rw [hc0, pbcMap_apply] at this; norm_num [erratumBlockMap] at this; linarith [hβ.2]
      rw [hc0, pbcMap_apply, ebm_0_4 (by linarith) (by simpa [erratumK] using hmem)] at hval
      split_ifs at hval with h72
      · linarith
      · have hlt_x : blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 ≤ 4 := by
          simpa [erratumK] using hmem
        exact ⟨hgt72, by nlinarith [hβ.1, hβ.2, hlt_x, hval]⟩
  have hall_u : ∀ y ∈ upperIco (erratumK 3) (blockUpperCap erratumBlockMap 0 erratumK (20 : ℝ)),
      blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 ≤ pbcMap erratumBlockMap β y :=
    fun y hy ↦ by
      rw [← coe_blockUpperCapReal, hcap, upperIco_coe] at hy
      exact le_trans (by linarith [hd1_b.2])
        ((ebm_6_20_lb hβ_Ioo (by simpa [erratumK] using hy.1) (by linarith [hy.2])).2 hy.2.le)
  have hc1 : blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 = erratumK 3 := by
    rcases (blockCSeq_succ_spec (m := 0) (K := erratumK) (Ktop := (20 : ℝ)) (β := β)
      hmap.continuous (k := 0) (le_trans (blockDCSeq_core hblk β 0).2.2.1
        (blockDCSeq_core hblk β 0).2.2.2.2.2.2.2.1)).2.2 with ⟨_, heq⟩ | ⟨hn, _, _⟩
    · exact heq.trans hc0
    · exact absurd (fun y hy ↦ hall_u y (by simpa [blockCSeq_zero] using hy)) hn
  refine ⟨hd1_b, hall_u, hc1, ?_⟩
  rw [hc1, hθ, segIoo_of_le_add_one (by omega), upperIoo_coe, Set.mem_Ioo]
  exact fun hm ↦ lt_irrefl _ hm.1

/-- Counterexample refuting line 1529 of `arXiv:2208.08980v1`: `IsStochCirculationBlock`,
`HasBlockCirculation`, and `HasActiveBeta2Window` hold on `erratumBlockMap`, yet `beta3Set = ∅`. -/
theorem erratum_beta3Set_empty_counterexample :
    IsStochCirculationBlock erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    HasBlockCirculation erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    HasActiveBeta2Window erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    underBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus <
      barBeta2 erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus ∧
    beta3Set erratumBlockMap 0 2 erratumK (20 : ℝ) erratumLminus erratumLplus = ∅ := by
  obtain ⟨hst, _, hcirc, hτ, hθ, _, hunder, hbar, hwin⟩ := erratumBlockMap_props
  obtain ⟨_, _, _, _, _, hd1_aux⟩ := erratum_rem_aux3_cSeq_one_counterexample
  have hblk := hst.toCirculationBlock; have hcont := hblk.toArbEquilibriaMap.continuous
  refine ⟨hst, hcirc, hwin, by rw [hunder, hbar]; norm_num, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro β hβ; rw [mem_beta3Set, hunder, hbar, hτ, hθ] at hβ
  obtain ⟨hβ_Ioo, hdisj⟩ := hβ; obtain ⟨hd1_b, _, hc1_eq, _⟩ := hd1_aux β hβ_Ioo
  have hcore0 := blockDCSeq_core hblk β 0
  have hK0c0 : pbcMap erratumBlockMap β (erratumK 0) <
      blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 0 := by
    rw [pbcMap_of_isFixedPt (hblk.toArbEquilibriaMap.isFixedPt_K (by omega)), blockCSeq_zero]
    norm_num [erratumK]
  have hpair2 := blockDCPair_succ_succ_eq_of_cSeq_eq hcont hcore0.1 hK0c0
    hcore0.2.2.2.2.2.2.1 (hc1_eq.trans (by simp [erratumK]))
  have hd2_eq : blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 2 =
      blockDSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 := by
    rw [blockDSeq_apply, blockDSeq_apply, hpair2]
  have hstop : 1 ∈ blockStopSet erratumBlockMap 0 erratumK (20 : ℝ) β := by
    rw [mem_blockStopSet]; exact ⟨le_rfl, Or.inl hd2_eq.symm⟩
  have hlim := blockDCSeq_eq_of_mem_blockStopSet hblk hstop 2 le_rfl
  have hc2_eq : blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 2 =
      blockCSeq erratumBlockMap 0 erratumK (20 : ℝ) β 1 := by
    rw [blockCSeq_apply, blockCSeq_apply, hpair2]
  rcases hdisj with hsup | hinf
  · have hle : pbcMap erratumBlockMap β (7 / 2) ≤ sSup (pbcMap erratumBlockMap β ''
        Set.Ioo (erratumK 0) (erratumK 1)) :=
      le_csSup ((pbc_bddA hcont β (a := erratumK 0) (b := erratumK 1)).mono
        (Set.image_mono Set.Ioo_subset_Icc_self))
        ⟨7 / 2, ⟨by norm_num [erratumK], by norm_num [erratumK]⟩, rfl⟩
    have hval : 6 < pbcMap erratumBlockMap β (7 / 2) := by
      rw [pbcMap_apply]; norm_num [erratumBlockMap]; linarith [hβ_Ioo.2]
    linarith [hlim.2, hc2_eq, hc1_eq, show erratumK 3 = 6 by norm_num [erratumK]]
  · have hbdd : BddBelow (pbcMap erratumBlockMap β ''
        segIoo erratumK (2 * (0 + 2)) (20 : ℝ) (2 * 1 + 1)) :=
      (pbc_bddB hcont β (a := erratumK 3) (b := 20)).mono (Set.image_mono fun z hz ↦ by
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hz; exact ⟨hz.1.le, hz.2.le⟩)
    have hle : sInf (pbcMap erratumBlockMap β ''
        segIoo erratumK (2 * (0 + 2)) (20 : ℝ) (2 * 1 + 1)) ≤ pbcMap erratumBlockMap β 15 :=
      csInf_le hbdd ⟨15, by rw [segIoo_of_le_add_one (by omega), upperIoo_coe]; norm_num [erratumK],
        rfl⟩
    have hval : pbcMap erratumBlockMap β 15 < 7 / 2 := by
      rw [pbcMap_apply]; norm_num [erratumBlockMap]; linarith [hβ_Ioo.2]
    linarith [hlim.1, hd2_eq, hd1_b.1]

/-! ### Erratum 5d: Tail Overshoot Beyond $K_{2\theta+2}$ and Infimum Below $K_{2\tau}$ -/

/-- Equilibrium grid $K = (0, 2, 100, 102, 103, 104, 120, 122, 300, \dots)$ for
`erratumCasesMap` ($m = 1, r = 3$). -/
def erratumCasesK (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 2 else if j = 2 then 100 else if j = 3 then 102
  else if j = 4 then 103 else if j = 5 then 104 else if j = 6 then 120
  else if j = 7 then 122 else (292 : ℝ) + j

/-- Definitional unfolding of `erratumCasesK`. -/
lemma erratumCasesK_def : erratumCasesK = fun j : ℕ ↦
    if j = 0 then 0 else if j = 1 then 2 else if j = 2 then 100 else if j = 3 then 102
    else if j = 4 then 103 else if j = 5 then 104 else if j = 6 then 120
    else if j = 7 then 122 else (292 : ℝ) + j := by rfl

@[simp, grind =] lemma erratumCasesK_apply (j : ℕ) : erratumCasesK j =
    if j = 0 then 0 else if j = 1 then 2 else if j = 2 then 100 else if j = 3 then 102
    else if j = 4 then 103 else if j = 5 then 104 else if j = 6 then 120
    else if j = 7 then 122 else (292 : ℝ) + j := by rfl

/-- Left Lipschitz constants $(\top, 16, 1, \dots)$ for `erratumCasesMap`. -/
def erratumCasesLminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then (⊤ : WithTop ℝ) else if i = 1 then ((16 : ℝ) : WithTop ℝ)
  else ((1 : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `erratumCasesLminus`. -/
lemma erratumCasesLminus_def : erratumCasesLminus = fun i ↦
    if i = 0 then (⊤ : WithTop ℝ) else if i = 1 then ((16 : ℝ) : WithTop ℝ)
    else ((1 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =] lemma erratumCasesLminus_apply (i : ℕ) : erratumCasesLminus i =
    if i = 0 then (⊤ : WithTop ℝ) else if i = 1 then ((16 : ℝ) : WithTop ℝ)
    else ((1 : ℝ) : WithTop ℝ) := by rfl

/-- Right Lipschitz constants $(1, 1, 7, \top, \dots)$ for `erratumCasesMap`. -/
def erratumCasesLplus (i : ℕ) : WithTop ℝ :=
  if i ≤ 1 then ((1 : ℝ) : WithTop ℝ) else if i = 2 then ((7 : ℝ) : WithTop ℝ)
  else (⊤ : WithTop ℝ)

/-- Definitional unfolding of `erratumCasesLplus`. -/
lemma erratumCasesLplus_def : erratumCasesLplus = fun i ↦
    if i ≤ 1 then ((1 : ℝ) : WithTop ℝ) else if i = 2 then ((7 : ℝ) : WithTop ℝ)
    else (⊤ : WithTop ℝ) := by rfl

@[simp, grind =] lemma erratumCasesLplus_apply (i : ℕ) : erratumCasesLplus i =
    if i ≤ 1 then ((1 : ℝ) : WithTop ℝ) else if i = 2 then ((7 : ℝ) : WithTop ℝ)
    else (⊤ : WithTop ℝ) := by rfl

/-- Continuous piecewise-linear circulation block ($m = 1, r = 3$) whose trajectories from
$(K_{2\theta+2}, K_{2(m+r)}) = (120, 300)$ fall strictly below $K_{2\tau} = 100$ for every
$\beta \in (\underline{\beta}_2, \bar{\beta}_2) = (1/2, 5/8)$. -/
noncomputable def erratumCasesMap (x : ℝ) : ℝ :=
  if x ≤ 102 then
    if x ≤ 0 then 0
    else if x ≤ 1 then (3 / 2) * x
    else if x ≤ 99 then (x + 2) / 2
    else if x ≤ 100 then 100 - (99 / 2) * (100 - x)
    else if x ≤ 101 then 100 + 18 * (x - 100)
    else 102 + 16 * (102 - x)
  else
    if x ≤ 104 then
      if x ≤ 205 / 2 then (x + 102) / 2
      else if x ≤ 103 then 103 - (3 / 2) * (103 - x)
      else if x ≤ 207 / 2 then (3 / 2) * x - 103 / 2
      else (x + 104) / 2
    else
      if x ≤ 105 then 104 - 7 * (x - 104)
      else if x ≤ 120 then 97 + (23 / 15) * (x - 105)
      else if x ≤ 121 then (3 / 2) * x - 60
      else if x ≤ 122 then (x + 122) / 2
      else if x ≤ 123 then 122 - 121 * (x - 122)
      else if x ≤ 300 then 1 + (299 / 177) * (x - 123)
      else 300

/-- Definitional unfolding of `erratumCasesMap`. -/
lemma erratumCasesMap_def : erratumCasesMap = fun x ↦
    if x ≤ 102 then
      if x ≤ 0 then 0
      else if x ≤ 1 then (3 / 2) * x
      else if x ≤ 99 then (x + 2) / 2
      else if x ≤ 100 then 100 - (99 / 2) * (100 - x)
      else if x ≤ 101 then 100 + 18 * (x - 100)
      else 102 + 16 * (102 - x)
    else
      if x ≤ 104 then
        if x ≤ 205 / 2 then (x + 102) / 2
        else if x ≤ 103 then 103 - (3 / 2) * (103 - x)
        else if x ≤ 207 / 2 then (3 / 2) * x - 103 / 2
        else (x + 104) / 2
      else
        if x ≤ 105 then 104 - 7 * (x - 104)
        else if x ≤ 120 then 97 + (23 / 15) * (x - 105)
        else if x ≤ 121 then (3 / 2) * x - 60
        else if x ≤ 122 then (x + 122) / 2
        else if x ≤ 123 then 122 - 121 * (x - 122)
        else if x ≤ 300 then 1 + (299 / 177) * (x - 123)
        else 300 := by rfl

@[simp, grind =] lemma erratumCasesMap_apply (x : ℝ) : erratumCasesMap x =
    if x ≤ 102 then
      if x ≤ 0 then 0
      else if x ≤ 1 then (3 / 2) * x
      else if x ≤ 99 then (x + 2) / 2
      else if x ≤ 100 then 100 - (99 / 2) * (100 - x)
      else if x ≤ 101 then 100 + 18 * (x - 100)
      else 102 + 16 * (102 - x)
    else
      if x ≤ 104 then
        if x ≤ 205 / 2 then (x + 102) / 2
        else if x ≤ 103 then 103 - (3 / 2) * (103 - x)
        else if x ≤ 207 / 2 then (3 / 2) * x - 103 / 2
        else (x + 104) / 2
      else
        if x ≤ 105 then 104 - 7 * (x - 104)
        else if x ≤ 120 then 97 + (23 / 15) * (x - 105)
        else if x ≤ 121 then (3 / 2) * x - 60
        else if x ≤ 122 then (x + 122) / 2
        else if x ≤ 123 then 122 - 121 * (x - 122)
        else if x ≤ 300 then 1 + (299 / 177) * (x - 123)
        else 300 := by rfl

private lemma continuous_ecm : Continuous erratumCasesMap := by
  refine cont_if_le (cont_if_le continuous_const (cont_if_le (by fun_prop) (cont_if_le
    (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) (by fun_prop)
    (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
    (cont_if_le (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le (by fun_prop)
      (by fun_prop) (by norm_num)) (by norm_num)) (by norm_num))
      (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le
        (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) continuous_const
        (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num))
      (by norm_num)) (by norm_num)

private lemma ecm_le_102 {x : ℝ} (hx : x ≤ 102) : erratumCasesMap x =
    if x ≤ 0 then 0 else if x ≤ 1 then (3 / 2) * x else if x ≤ 99 then (x + 2) / 2
    else if x ≤ 100 then 100 - (99 / 2) * (100 - x)
    else if x ≤ 101 then 100 + 18 * (x - 100) else 102 + 16 * (102 - x) := by
  dsimp [erratumCasesMap]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma ecm_102_104 {x : ℝ} (hx1 : 102 < x) (hx2 : x ≤ 104) : erratumCasesMap x =
    if x ≤ 205 / 2 then (x + 102) / 2 else if x ≤ 103 then 103 - (3 / 2) * (103 - x)
    else if x ≤ 207 / 2 then (3 / 2) * x - 103 / 2 else (x + 104) / 2 := by
  dsimp [erratumCasesMap]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx2 h

private lemma ecm_gt_104 {x : ℝ} (hx : 104 < x) : erratumCasesMap x =
    if x ≤ 105 then 104 - 7 * (x - 104) else if x ≤ 120 then 97 + (23 / 15) * (x - 105)
    else if x ≤ 121 then (3 / 2) * x - 60 else if x ≤ 122 then (x + 122) / 2
    else if x ≤ 123 then 122 - 121 * (x - 122) else if x ≤ 300 then 1 + (299 / 177) * (x - 123)
    else 300 := by
  dsimp [erratumCasesMap]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith))]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

private lemma ecm_0_300_bounds (x : ℝ) : 0 ≤ erratumCasesMap x ∧ erratumCasesMap x ≤ 300 := by
  rcases le_or_gt x 102 with h102 | h102
  · rw [ecm_le_102 h102]; split_ifs <;> constructor <;> linarith
  · rcases le_or_gt x 104 with h104 | h104
    · rw [ecm_102_104 h102 h104]; split_ifs <;> constructor <;> linarith
    · rw [ecm_gt_104 h104]; split_ifs <;> constructor <;> linarith

private lemma ecm_100_102_sup {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    sSup (pbcMap erratumCasesMap β '' Set.Icc (erratumCasesK 2) (erratumCasesK 3)) =
      max 102 (118 - 17 * β) := by
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr (by norm_num [erratumCasesK])).image _)
    fun _ ⟨x, hx, heq⟩ ↦ by
      simp only [erratumCasesK] at hx; norm_num at hx
      rw [← heq, pbcMap_apply, ecm_le_102 hx.2]; split_ifs with h0 h1 h99 h100 h101
      · linarith
      · linarith
      · linarith
      · exact le_max_of_le_left (by rw [show x = 100 by linarith]; ring_nf; norm_num)
      · have hid : (1 - β) * (100 + 18 * (x - 100)) + β * x - (118 - 17 * β) =
            (18 - 17 * β) * (x - 101) := by ring
        have hmul := mul_nonpos_of_nonneg_of_nonpos (by linarith [hβ.2] : 0 ≤ 18 - 17 * β)
          (by linarith : x - 101 ≤ 0)
        exact le_max_of_le_right (by linarith)
      · have hid : (1 - β) * (102 + 16 * (102 - x)) + β * x =
            (x - 101) * 102 + (102 - x) * (118 - 17 * β) := by ring
        have hx1 : 0 ≤ x - 101 := by linarith
        have hx2 : 0 ≤ 102 - x := by linarith [hx.2]
        have hub := add_le_add (mul_le_mul_of_nonneg_left (le_max_left 102 (118 - 17 * β)) hx1)
          (mul_le_mul_of_nonneg_left (le_max_right 102 (118 - 17 * β)) hx2)
        linarith)
    (max_le
      (le_csSup (pbc_bddA continuous_ecm β) ⟨102, ⟨by norm_num [erratumCasesK],
        by norm_num [erratumCasesK]⟩, by rw [pbcMap_apply]; norm_num [erratumCasesMap]; ring⟩)
      (le_csSup (pbc_bddA continuous_ecm β) ⟨101, ⟨by norm_num [erratumCasesK],
        by norm_num [erratumCasesK]⟩, by rw [pbcMap_apply]; norm_num [erratumCasesMap]; ring⟩))

private lemma ecm_104_120_inf {β : ℝ} (hβ : β ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    sInf (pbcMap erratumCasesMap β '' Set.Icc (erratumCasesK 5) (erratumCasesK 6)) =
      min 104 (97 + 8 * β) := by
  refine le_antisymm (le_min
      (csInf_le (pbc_bddB continuous_ecm β) ⟨104, ⟨by norm_num [erratumCasesK],
        by norm_num [erratumCasesK]⟩, by rw [pbcMap_apply]; norm_num [erratumCasesMap]; ring⟩)
      (csInf_le (pbc_bddB continuous_ecm β) ⟨105, ⟨by norm_num [erratumCasesK],
        by norm_num [erratumCasesK]⟩, by rw [pbcMap_apply]; norm_num [erratumCasesMap]; ring⟩))
    (le_csInf ((Set.nonempty_Icc.mpr (by norm_num [erratumCasesK])).image _) fun _ ⟨x, hx, heq⟩ ↦ by
      simp only [erratumCasesK] at hx; norm_num at hx; rw [← heq, pbcMap_apply]
      rcases eq_or_lt_of_le hx.1 with rfl | h104
      · rw [show (1 - β) * erratumCasesMap 104 + β * 104 = 104 by
            norm_num [erratumCasesMap]; ring]
        exact min_le_left _ _
      · rw [ecm_gt_104 h104]
        rcases le_or_gt x 105 with h105 | h105
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h105 h]
          have hid : (1 - β) * (104 - 7 * (x - 104)) + β * x =
              (105 - x) * 104 + (x - 104) * (97 + 8 * β) := by ring
          have hx1 : 0 ≤ 105 - x := by linarith
          have hx2 : 0 ≤ x - 104 := by linarith
          have hlb := add_le_add (mul_le_mul_of_nonneg_left (min_le_left 104 (97 + 8 * β)) hx1)
            (mul_le_mul_of_nonneg_left (min_le_right 104 (97 + 8 * β)) hx2)
          linarith
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr h105),
            ite_eq_left_iff.mpr fun h ↦ absurd hx.2 h]
          have hid : (1 - β) * (97 + (23 / 15) * (x - 105)) + β * x - (97 + 8 * β) =
              ((23 / 15) * (1 - β) + β) * (x - 105) := by ring
          have hpos : 0 ≤ (23 / 15) * (1 - β) + β := by linarith [hβ.1, hβ.2]
          have hmul := mul_nonneg hpos (by linarith : 0 ≤ x - 105)
          exact min_le_of_right_le (by linarith))

private lemma erratumCasesMap_props :
    IsStochCirculationBlock erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus ∧
    blockBetaZero erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 ∧
    HasBlockCirculation erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus ∧
    blockTau erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 ∧
    blockTheta erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 2 ∧
    blockUpperCapReal erratumCasesMap 1 erratumCasesK (300 : ℝ) = 118 ∧
    underBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 ∧
    barBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 5 / 8 ∧
    HasActiveBeta2Window erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus := by
  have hseg02 : (∀ x ∈ Set.Ioo (0 : ℝ) 2, x < erratumCasesMap x) ∧
      (∀ x ∈ Set.Ioo (2 : ℝ) 100, erratumCasesMap x < x ∧ 2 - erratumCasesMap x ≤ x - 2) ∧
      (∀ x ∈ Set.Ioo (100 : ℝ) 102, x < erratumCasesMap x ∧
        erratumCasesMap x - 102 ≤ 16 * (102 - x)) :=
    ⟨fun x hx ↦ by rw [ecm_le_102 (by linarith [hx.2])]; split_ifs <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [ecm_le_102 (by linarith [hx.2])]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [ecm_le_102 hx.2.le]; split_ifs <;> constructor <;> linarith [hx.1, hx.2]⟩
  have hseg24 : (∀ x ∈ Set.Ioo (102 : ℝ) 103, 102 - erratumCasesMap x ≤ x - 102 ∧
        erratumCasesMap x < x) ∧
      (∀ x ∈ Set.Ioo (103 : ℝ) 104, x < erratumCasesMap x ∧
        erratumCasesMap x - 104 ≤ 104 - x) ∧
      (∀ x ∈ Set.Ioo (104 : ℝ) 120, 104 - erratumCasesMap x ≤ 7 * (x - 104) ∧
        erratumCasesMap x < x) ∧
      (∀ x ∈ Set.Ioo (120 : ℝ) 122, x < erratumCasesMap x ∧
        erratumCasesMap x - 122 ≤ 122 - x) ∧
      (∀ x ∈ Set.Ioo (122 : ℝ) 300, erratumCasesMap x < x) :=
    ⟨fun x hx ↦ by
        rw [ecm_102_104 hx.1 (by linarith [hx.2])]
        split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [ecm_102_104 (by linarith [hx.1]) hx.2.le]
        split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [ecm_gt_104 hx.1]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [ecm_gt_104 (by linarith [hx.1])]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [ecm_gt_104 (by linarith [hx.1])]; split_ifs <;> linarith [hx.1, hx.2]⟩
  have hstoch : IsStochCirculationBlock erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus := by
    refine isStochCirculationBlock_iff.mpr ⟨isCirculationBlock_iff.mpr ⟨by omega,
      isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr
        ⟨by omega, continuous_ecm,
          ⟨fun j hj ↦ ?_, WithTop.coe_lt_coe.mpr (by norm_num [erratumCasesK])⟩,
          ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun p hp ↦ ⟨fun he x hx ↦ ?_, fun ho x hx ↦ ?_⟩,
          fun ht ↦ absurd ht WithTop.coe_ne_top⟩,
        isArbOneSidedLip_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, Or.inl ⟨4, rfl⟩⟩,
      fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩, fun p hp x hx ↦ ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [erratumCasesK]
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [erratumCasesK, erratumCasesMap]
    · cases WithTop.coe_inj.mp hk; norm_num [erratumCasesMap]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonneg.mpr (hseg02.1 x hx).le
      · exact absurd he (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonneg.mpr (hseg02.2.2 x hx).1.le
      · exact absurd he (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonneg.mpr (hseg24.2.1 x hx).1.le
      · exact absurd he (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx
        exact sub_nonneg.mpr (hseg24.2.2.2.1 x hx).1.le
      · exact absurd he (by decide)
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonpos.mpr (hseg02.2.1 x hx).1.le
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonpos.mpr (hseg24.1 x hx).2.le
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonpos.mpr (hseg24.2.2.1 x hx).2.le
      · exact absurd ho (by decide)
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact sub_nonpos.mpr (hseg24.2.2.2.2 x hx).le
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · refine ⟨by norm_num [erratumCasesLplus], fun L hL x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratumCasesLplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [-erratumCasesMap_apply, erratumCasesK, Set.mem_Ioo] at hx ⊢
        linarith [(hseg02.2.1 x hx).2]
      · refine ⟨by norm_num [erratumCasesLplus], fun L hL x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratumCasesLplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [-erratumCasesMap_apply, erratumCasesK, Set.mem_Ioo] at hx ⊢
        linarith [(hseg24.1 x hx).1]
      · refine ⟨by norm_num [erratumCasesLplus], fun L hL x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratumCasesLplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [-erratumCasesMap_apply, erratumCasesK, Set.mem_Ioo] at hx ⊢
        linarith [(hseg24.2.2.1 x hx).1]
      · exact ⟨by norm_num [erratumCasesLplus], fun L hL ↦ absurd hL (by simp)⟩
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
      · exact ⟨by norm_num [erratumCasesLminus], fun L _ hL ↦ absurd hL (by simp)⟩
      · refine ⟨by norm_num [erratumCasesLminus], fun L k hL hk x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratumCasesLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumCasesK] using hk.symm)
        norm_num [-erratumCasesMap_apply, erratumCasesK, Set.mem_Ioo] at hx ⊢
        linarith [(hseg02.2.2 x hx).2]
      · refine ⟨by norm_num [erratumCasesLminus], fun L k hL hk x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratumCasesLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumCasesK] using hk.symm)
        norm_num [-erratumCasesMap_apply, erratumCasesK, Set.mem_Ioo] at hx ⊢
        linarith [(hseg24.2.1 x hx).2]
      · refine ⟨by norm_num [erratumCasesLminus], fun L k hL hk x hx ↦ ?_⟩
        cases WithTop.coe_inj.mp (by simpa [erratumCasesLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumCasesK] using hk.symm)
        norm_num [-erratumCasesMap_apply, erratumCasesK, Set.mem_Ioo] at hx ⊢
        linarith [(hseg24.2.2.2.1 x hx).2]
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        norm_num [erratumCasesLminus, erratumCasesLplus, WithTop.coe_lt_top]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rw [mem_iPlusSet] <;> norm_num [erratumCasesLminus, erratumCasesLplus]
    · rcases (by omega : i = 2 ∨ i = 3) with rfl | rfl <;>
        rw [mem_iMinusSet] <;> norm_num [erratumCasesLminus, erratumCasesLplus, WithTop.coe_lt_top]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg02.1 x hx).ne'
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg02.2.1 x hx).1.ne
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg02.2.2 x hx).1.ne'
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg24.1 x hx).2.ne
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg24.2.1 x hx).1.ne'
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg24.2.2.1 x hx).2.ne
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg24.2.2.2.1 x hx).1.ne'
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        norm_num [erratumCasesK, Set.mem_Ioo] at hx; exact (hseg24.2.2.2.2 x hx).ne
  have hblk := hstoch.toCirculationBlock
  have hbarL : barL erratumCasesMap 8 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 := by
    have hL0 : leftBoundLip erratumCasesMap (erratumCasesK 0) (300 : ℝ) = 1 := by
      rw [leftBoundLip_apply, upperIoo_coe]; dsimp [erratumCasesK]
      exact max_eq_left (csSup_le ((Set.nonempty_Ioo.mpr (by norm_num)).image _)
        fun _ ⟨x, hx, he⟩ ↦ he ▸ (div_le_one (by linarith [hx.1])).mpr
          (by linarith [(ecm_0_300_bounds x).1, hx.1]))
    have hR0 : rightBoundLip erratumCasesMap (erratumCasesK 0) (300 : ℝ) = 1 := by
      rw [rightBoundLip_coe]; dsimp [erratumCasesK]
      exact max_eq_left (csSup_le ((Set.nonempty_Ioo.mpr (by norm_num)).image _)
        fun _ ⟨x, hx, he⟩ ↦ he ▸ (div_le_one (by linarith [hx.2])).mpr
          (by linarith [(ecm_0_300_bounds x).2, hx.2]))
    rw [barL_def, hL0, hR0]; refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ 1 (Finset.mem_insert_self _ _))
    simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
    rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
    · exact le_rfl
    · exact le_rfl
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
        simp [minLip_apply, erratumCasesLminus, erratumCasesLplus]
  have hβ0 : blockBetaZero erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 := by
    rw [hblk.blockBetaZero_eq, show 2 * (1 + 3) = 8 by rfl, hbarL]; norm_num
  have hgmax : blockGMax erratumCasesMap 1 erratumCasesK = 118 := by
    rw [blockGMax_apply]; refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr
      (by norm_num [erratumCasesK])).image _) fun _ ⟨x, hx, heq⟩ ↦ by
        simp only [erratumCasesK] at hx; norm_num at hx
        rw [← heq, ecm_le_102 hx.2]; split_ifs <;> linarith [hx.1, hx.2])
      (le_csSup (isCompact_Icc.image continuous_ecm).bddAbove ⟨101,
        ⟨by norm_num [erratumCasesK], by norm_num [erratumCasesK]⟩, by norm_num [erratumCasesMap]⟩)
  have hcap : blockUpperCapReal erratumCasesMap 1 erratumCasesK (300 : ℝ) = 118 := by
    rw [blockUpperCapReal_apply, blockUpperCap_apply, hgmax,
      show min ((118 : ℝ) : WithTop ℝ) (300 : ℝ) = (118 : ℝ) from
        min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]; rfl
  have hLgt : 104 < pbcMap erratumCasesMap (1 / 2)
      (blockLowerKappa erratumCasesMap 1 erratumCasesK (1 / 2)) := by
    rw [(blockLowerKappa_spec hblk (1 / 2)).2]
    exact lt_of_lt_of_le (by norm_num [pbcMap_apply, erratumCasesMap]) (le_csSup
      (pbc_bddA continuous_ecm (1 / 2)) ⟨101, ⟨by norm_num [erratumCasesK],
        by norm_num [erratumCasesK]⟩, rfl⟩)
  have hUlt : pbcMap erratumCasesMap (1 / 2)
      (blockUpperKappa erratumCasesMap 1 erratumCasesK (300 : ℝ) (1 / 2)) < 102 := by
    rw [(blockUpperKappa_spec hblk (1 / 2)).2, hcap,
      show max (erratumCasesK (2 * 1 + 3)) 118 = 118 by norm_num [erratumCasesK]]
    exact lt_of_le_of_lt (csInf_le (pbc_bddB continuous_ecm (1 / 2))
      ⟨105, ⟨by norm_num [erratumCasesK], by norm_num⟩, rfl⟩)
      (by norm_num [pbcMap_apply, erratumCasesMap])
  have hcirc : HasBlockCirculation erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus := by
    rw [hasBlockCirculation_iff, hβ0]; exact ⟨by simpa [erratumCasesK] using hLgt,
      by simpa [erratumCasesK] using hUlt⟩
  have hτ_le := (blockTau_spec hblk hcirc).1
  have hτ_gt : 0 < blockTau erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus := by
    by_contra! h0
    have hspec2 := (blockTau_spec hblk hcirc).2
    rw [Nat.le_zero.mp h0, hβ0] at hspec2
    have hsup_le : pbcMap erratumCasesMap (1 / 2)
        (blockLowerKappa erratumCasesMap 1 erratumCasesK (1 / 2)) ≤ 100 := by
      have hge0 : 0 ≤ blockLowerKappa erratumCasesMap 1 erratumCasesK (1 / 2) := by
        simpa [erratumCasesK] using hspec2.1.le
      have hle2 : blockLowerKappa erratumCasesMap 1 erratumCasesK (1 / 2) ≤ 2 := by
        simpa [erratumCasesK] using hspec2.2.le
      rw [pbcMap_apply, ecm_le_102 (by linarith)]; split_ifs <;> linarith
    linarith
  have hτ : blockTau erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 := by omega
  have hθ_spec := blockTheta_spec hblk hcirc
  have hθ_le : blockTheta erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus ≤ 2 := by
    by_contra! h3
    have hmem := mem_segIoo_iff.mp hθ_spec.2.2
    rw [hβ0] at hmem
    have hk_le := (blockUpperKappa_spec hblk (1 / 2)).1.2
    rw [hcap, show max (erratumCasesK (2 * 1 + 3)) 118 = 118 by norm_num [erratumCasesK]] at hk_le
    have hK_ge : 120 ≤ erratumCasesK (2 * blockTheta erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
        erratumCasesLminus erratumCasesLplus + 1) := by
      have := hblk.toArbEquilibriaMap.le_of_le (p := 6)
        (q := 2 * blockTheta erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
          erratumCasesLminus erratumCasesLplus + 1) (by omega) (by omega)
      simpa [erratumCasesK] using this
    linarith [hmem.1]
  have hθ : blockTheta erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 2 := by have := hθ_spec.1; omega
  obtain ⟨h21_ne, h21_ge, h21_lt, h21_eq⟩ := beta21_bounds hblk hcirc
  obtain ⟨h23_ne, h23_ge, h23_lt, h23_eq⟩ := beta23_bounds hblk hcirc
  have h_half : ∀ {b : ℝ} {S : Set ℝ}, 1 / 2 ≤ b → b < 1 → S = Set.Ioo b 1 →
      (∀ β ∈ Set.Ioo (1 / 2 : ℝ) 1, β ∈ S) → b = 1 / 2 := fun {b S} hge hb1 hS hmem ↦
    le_antisymm (not_lt.mp fun hgt ↦ by
      let β := (1 / 2 + b) / 2
      have := hmem β ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
      rw [hS] at this; linarith [this.1, show β < b by dsimp [β]; linarith]) hge
  have hb21 : beta21 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 :=
    h_half (hβ0 ▸ h21_ge) h21_lt h21_eq fun β hβ_Ioo ↦ by
      rw [mem_beta21Set, hβ0, hτ, hθ, equilAt_of_lt (by omega), WithTop.coe_lt_coe]
      refine ⟨hβ_Ioo, ?_, ?_⟩
      · rw [Set.Icc_self, Set.image_singleton, csSup_singleton,
          pbcMap_of_isFixedPt (hblk.toArbEquilibriaMap.isFixedPt_K (by omega))]
        norm_num [erratumCasesK]
      · rw [ecm_100_102_sup hβ_Ioo]
        exact max_lt (by norm_num [erratumCasesK])
          (by norm_num [erratumCasesK]; linarith [hβ_Ioo.1])
  have hb23 : beta23 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 :=
    h_half (hβ0 ▸ h23_ge) h23_lt h23_eq fun β hβ_Ioo ↦ by
      rw [mem_beta23Set, hβ0, hτ, hθ, equilAt_of_lt (by omega), upperIcc_coe]
      refine ⟨hβ_Ioo, ?_, ?_⟩
      · rw [Set.Icc_self, Set.image_singleton, csInf_singleton,
          pbcMap_of_isFixedPt (hblk.toArbEquilibriaMap.isFixedPt_K hblk.two_m_add_three_lt)]
        norm_num [erratumCasesK]
      · rw [ecm_104_120_inf hβ_Ioo]
        exact lt_min (by norm_num [erratumCasesK])
          (by norm_num [erratumCasesK]; linarith [hβ_Ioo.1])
  have hunder : underBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 := by rw [underBeta2_def, hb21, hb23, max_self]
  have hb22_set : beta22Set erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = Set.Ioo (1 / 2 : ℝ) (14 / 17) := by
    ext β; rw [mem_beta22Set, hb21, hτ, hθ]; constructor
    · rintro ⟨hβ, hgt⟩; rw [ecm_100_102_sup hβ] at hgt
      refine ⟨hβ.1, ?_⟩; dsimp [erratumCasesK] at hgt
      rcases lt_max_iff.mp hgt with h4 | h9 <;> linarith
    · intro hβ; refine ⟨⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩, ?_⟩
      rw [ecm_100_102_sup ⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩]
      exact lt_max_of_lt_right (by dsimp [erratumCasesK]; linarith [hβ.2])
  have hb22 : beta22 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 14 / 17 := by
    rw [beta22_def, hb22_set, csSup_Ioo (by norm_num)]
  have hne22 : (beta22Set erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus).Nonempty :=
    hb22_set ▸ Set.nonempty_Ioo.mpr (by norm_num)
  have hb24_set : beta24Set erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = Set.Ioo (1 / 2 : ℝ) (5 / 8) := by
    ext β; rw [mem_beta24Set, hb23, hτ, hθ, equilAt_of_lt (by omega), upperIcc_coe]
    constructor
    · rintro ⟨hβ, hlt⟩; rw [ecm_104_120_inf hβ] at hlt
      refine ⟨hβ.1, ?_⟩; dsimp [erratumCasesK] at hlt
      rcases min_lt_iff.mp hlt with h104 | h97 <;> linarith
    · intro hβ; refine ⟨⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩, ?_⟩
      rw [ecm_104_120_inf ⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩]
      exact min_lt_of_right_lt (by dsimp [erratumCasesK]; linarith [hβ.2])
  have hb24 : beta24 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 5 / 8 := by
    rw [beta24_def, hb24_set, csSup_Ioo (by norm_num)]
  have hne24 : (beta24Set erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus).Nonempty :=
    hb24_set ▸ Set.nonempty_Ioo.mpr (by norm_num)
  have hbar : barBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 5 / 8 := by
    rw [barBeta2_def, hb22, hb24]; norm_num
  exact ⟨hstoch, hβ0, hcirc, hτ, hθ, hcap, hunder, hbar,
    hasActiveBeta2Window_iff.mpr ⟨h21_ne, hne22, h23_ne, hne24, by rw [hunder, hbar]; norm_num⟩⟩

/-- Counterexample refuting `\label{rem:cases}` (lines 1508--1510) and `\label{thm:stochmr}` proof
(lines 1564--1567) of `arXiv:2208.08980v1`: for $\beta \in (\underline{\beta}_2, \bar{\beta}_2)$,
$G(\beta, x)$ on $(K_{2\theta+2}, K_{2(m+r)}) \subseteq (K_{2m+3}, K_{2(m+r)})$ can drop strictly
below $K_{2\tau}$. -/
theorem erratum_rem_cases_inf_below_two_tau_counterexample :
    let τ := blockTau erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus
    let θ := blockTheta erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus
    IsStochCirculationBlock erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus ∧
    HasBlockCirculation erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus ∧
    HasActiveBeta2Window erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus ∧
    underBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 1 / 2 ∧
    barBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus = 5 / 8 ∧
    (3 / 5 : ℝ) ∈ Set.Ioo (underBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
      erratumCasesLminus erratumCasesLplus)
      (barBeta2 erratumCasesMap 1 3 erratumCasesK (300 : ℝ)
        erratumCasesLminus erratumCasesLplus) ∧
    (123 : ℝ) ∈ upperIoo (erratumCasesK (2 * θ + 2)) (300 : ℝ) ∧
    pbcMap erratumCasesMap (3 / 5) 123 < erratumCasesK (2 * τ) ∧
    sInf (pbcMap erratumCasesMap (3 / 5) '' upperIoo (erratumCasesK (2 * 1 + 3)) (300 : ℝ)) <
      erratumCasesK (2 * τ) := by
  dsimp only
  obtain ⟨hst, _, hcirc, hτ, hθ, _, hunder, hbar, hwin⟩ := erratumCasesMap_props
  have h123 : (123 : ℝ) ∈ upperIoo (erratumCasesK (2 * 1 + 3)) (300 : ℝ) := by
    rw [upperIoo_coe]; norm_num [erratumCasesK]
  have hbdd : BddBelow (pbcMap erratumCasesMap (3 / 5) ''
      upperIoo (erratumCasesK (2 * 1 + 3)) (300 : ℝ)) :=
    (pbc_bddB continuous_ecm (3 / 5) (a := erratumCasesK 5) (b := 300)).mono
      (Set.image_mono fun x hx ↦ by rw [upperIoo_coe] at hx; exact ⟨hx.1.le, hx.2.le⟩)
  have hval : pbcMap erratumCasesMap (3 / 5) 123 < erratumCasesK 2 := by
    rw [pbcMap_apply]; norm_num [erratumCasesMap, erratumCasesK]
  refine ⟨hst, hcirc, hwin, hunder, hbar, by rw [hunder, hbar]; norm_num, ?_, ?_, ?_⟩
  · rw [hθ, upperIoo_coe]; norm_num [erratumCasesK]
  · rw [hτ]; exact hval
  · rw [hτ]; exact lt_of_le_of_lt (csInf_le hbdd ⟨123, h123, rfl⟩) hval

/-! ### Erratum: Unguarded $m \ge 1$ Claim in `\label{rem:stoch}` -/

/-- Equilibrium grid $K = (0, 1, 2, 10, 11, 12, 30, \dots)$ for `erratumStochRemMap`
($m = 1, r = 2$). -/
def erratumStochRemK (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if j = 3 then 10
  else if j = 4 then 11 else if j = 5 then 12 else (24 : ℝ) + j

/-- Definitional unfolding of `erratumStochRemK`. -/
lemma erratumStochRemK_def : erratumStochRemK = fun j : ℕ ↦
    if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if j = 3 then 10
    else if j = 4 then 11 else if j = 5 then 12 else (24 : ℝ) + j := by rfl

@[simp, grind =] lemma erratumStochRemK_apply (j : ℕ) : erratumStochRemK j =
    if j = 0 then 0 else if j = 1 then 1 else if j = 2 then 2 else if j = 3 then 10
    else if j = 4 then 11 else if j = 5 then 12 else (24 : ℝ) + j := by rfl

/-- Left Lipschitz constants $(55, 10, 1, \dots)$ for `erratumStochRemMap`. -/
def erratumStochRemLminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ((55 : ℝ) : WithTop ℝ) else if i = 1 then ((10 : ℝ) : WithTop ℝ)
  else ((1 : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `erratumStochRemLminus`. -/
lemma erratumStochRemLminus_def : erratumStochRemLminus = fun i ↦
    if i = 0 then ((55 : ℝ) : WithTop ℝ) else if i = 1 then ((10 : ℝ) : WithTop ℝ)
    else ((1 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =] lemma erratumStochRemLminus_apply (i : ℕ) : erratumStochRemLminus i =
    if i = 0 then ((55 : ℝ) : WithTop ℝ) else if i = 1 then ((10 : ℝ) : WithTop ℝ)
    else ((1 : ℝ) : WithTop ℝ) := by rfl

/-- Right Lipschitz constants $(1, 1, 45, \dots)$ for `erratumStochRemMap`. -/
def erratumStochRemLplus (i : ℕ) : WithTop ℝ :=
  if i = 2 then ((45 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ)

/-- Definitional unfolding of `erratumStochRemLplus`. -/
lemma erratumStochRemLplus_def : erratumStochRemLplus = fun i ↦
    if i = 2 then ((45 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =] lemma erratumStochRemLplus_apply (i : ℕ) : erratumStochRemLplus i =
    if i = 2 then ((45 : ℝ) : WithTop ℝ) else ((1 : ℝ) : WithTop ℝ) := by rfl

/-- Continuous piecewise-linear strict-displacement block ($m = 1, r = 2$) satisfying the range
bounds of `\label{rem:stoch}` on $[K_2, K_3] = [2, 10]$ and $[K_5, K_6] = [12, 30]$, yet having
$\tau = 0 \neq 1$ and $\beta_{21} \ge 11 / 20 > 1 / 2 = \beta_0$. -/
noncomputable def erratumStochRemMap (x : ℝ) : ℝ :=
  if x ≤ 2 then
    if x ≤ 0 then 0 else if x ≤ 1 / 2 then 54 * x else if x ≤ 1 then 53 - 52 * x
    else if x ≤ 3 / 2 then (x + 1) / 2 else (3 / 2) * x - 1
  else if x ≤ 12 then
    if x ≤ 3 then 21 * x - 40 else if x ≤ 10 then (200 - 13 * x) / 7
    else if x ≤ 21 / 2 then (x + 10) / 2 else if x ≤ 23 / 2 then (3 / 2) * x - 11 / 2
    else (x + 12) / 2
  else if x ≤ 61 / 5 then 552 - 45 * x else if x ≤ 30 then (135 * x - 1380) / 89 else 30

/-- Definitional unfolding of `erratumStochRemMap`. -/
lemma erratumStochRemMap_def : erratumStochRemMap = fun x ↦
    if x ≤ 2 then
      if x ≤ 0 then 0 else if x ≤ 1 / 2 then 54 * x else if x ≤ 1 then 53 - 52 * x
      else if x ≤ 3 / 2 then (x + 1) / 2 else (3 / 2) * x - 1
    else if x ≤ 12 then
      if x ≤ 3 then 21 * x - 40 else if x ≤ 10 then (200 - 13 * x) / 7
      else if x ≤ 21 / 2 then (x + 10) / 2 else if x ≤ 23 / 2 then (3 / 2) * x - 11 / 2
      else (x + 12) / 2
    else if x ≤ 61 / 5 then 552 - 45 * x
    else if x ≤ 30 then (135 * x - 1380) / 89 else 30 := by rfl

@[simp, grind =] lemma erratumStochRemMap_apply (x : ℝ) : erratumStochRemMap x =
    if x ≤ 2 then
      if x ≤ 0 then 0 else if x ≤ 1 / 2 then 54 * x else if x ≤ 1 then 53 - 52 * x
      else if x ≤ 3 / 2 then (x + 1) / 2 else (3 / 2) * x - 1
    else if x ≤ 12 then
      if x ≤ 3 then 21 * x - 40 else if x ≤ 10 then (200 - 13 * x) / 7
      else if x ≤ 21 / 2 then (x + 10) / 2 else if x ≤ 23 / 2 then (3 / 2) * x - 11 / 2
      else (x + 12) / 2
    else if x ≤ 61 / 5 then 552 - 45 * x
    else if x ≤ 30 then (135 * x - 1380) / 89 else 30 := by rfl

private lemma continuous_esrm : Continuous erratumStochRemMap := by
  refine cont_if_le (cont_if_le continuous_const (cont_if_le (by fun_prop) (cont_if_le
    (by fun_prop) (cont_if_le (by fun_prop) (by fun_prop) (by norm_num)) (by norm_num))
    (by norm_num)) (by norm_num)) (cont_if_le (cont_if_le (by fun_prop) (cont_if_le
      (by fun_prop) (cont_if_le (by fun_prop) (cont_if_le (by fun_prop) (by fun_prop)
      (by norm_num)) (by norm_num)) (by norm_num)) (by norm_num)) (cont_if_le (by fun_prop)
      (cont_if_le (by fun_prop) continuous_const (by norm_num)) (by norm_num)) (by norm_num))
    (by norm_num)

private lemma esr_le_2 {x : ℝ} (hx : x ≤ 2) : erratumStochRemMap x =
    if x ≤ 0 then 0 else if x ≤ 1 / 2 then 54 * x else if x ≤ 1 then 53 - 52 * x
    else if x ≤ 3 / 2 then (x + 1) / 2 else (3 / 2) * x - 1 := by
  dsimp [erratumStochRemMap]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

private lemma esr_2_12 {x : ℝ} (hx1 : 2 < x) (hx2 : x ≤ 12) : erratumStochRemMap x =
    if x ≤ 3 then 21 * x - 40 else if x ≤ 10 then (200 - 13 * x) / 7
    else if x ≤ 21 / 2 then (x + 10) / 2 else if x ≤ 23 / 2 then (3 / 2) * x - 11 / 2
    else (x + 12) / 2 := by
  dsimp [erratumStochRemMap]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx1)]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx2 h

private lemma esr_gt_12 {x : ℝ} (hx : 12 < x) : erratumStochRemMap x =
    if x ≤ 61 / 5 then 552 - 45 * x else if x ≤ 30 then (135 * x - 1380) / 89 else 30 := by
  dsimp [erratumStochRemMap]
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith))]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)

private lemma erratumStochRemMap_props :
    IsStochCirculationBlock erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ∧
    blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 1 / 2 ∧
    HasBlockCirculation erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ∧
    blockTau erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 0 ∧
    (∀ x ∈ Set.Icc (erratumStochRemK 2) (erratumStochRemK 3),
      (erratumStochRemMap x : WithTop ℝ) ≤ equilAt erratumStochRemK 6 (30 : ℝ) 6) ∧
    (∀ x ∈ upperIcc (erratumStochRemK 5) (equilAt erratumStochRemK 6 (30 : ℝ) 6),
      erratumStochRemK 2 ≤ erratumStochRemMap x) := by
  have hsegA : (∀ x ∈ Set.Ioo (0 : ℝ) 1, x < erratumStochRemMap x ∧
        erratumStochRemMap x ≤ 27 ∧ erratumStochRemMap x - 1 ≤ 55 * (1 - x)) ∧
      (∀ x ∈ Set.Ioo (1 : ℝ) 2, 1 ≤ erratumStochRemMap x ∧ erratumStochRemMap x < x) ∧
      (∀ x ∈ Set.Ioo (2 : ℝ) 10, x < erratumStochRemMap x ∧
        erratumStochRemMap x ≤ 23 ∧ erratumStochRemMap x - 10 ≤ 10 * (10 - x)) :=
    ⟨fun x hx ↦ by rw [esr_le_2 (by linarith [hx.2])]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;>
        linarith [hx.1, hx.2],
      fun x hx ↦ by rw [esr_le_2 hx.2.le]; split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by rw [esr_2_12 hx.1 (by linarith [hx.2])]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;>
        linarith [hx.1, hx.2]⟩
  have hsegB : (∀ x ∈ Set.Ioo (10 : ℝ) 11, 10 ≤ erratumStochRemMap x ∧
        erratumStochRemMap x < x) ∧
      (∀ x ∈ Set.Ioo (11 : ℝ) 12, x < erratumStochRemMap x ∧ erratumStochRemMap x ≤ 12) ∧
      (∀ x ∈ Set.Ioo (12 : ℝ) 30, 3 ≤ erratumStochRemMap x ∧ erratumStochRemMap x < x ∧
        12 - erratumStochRemMap x ≤ 45 * (x - 12)) ∧
      (∀ x : ℝ, 0 ≤ erratumStochRemMap x ∧ erratumStochRemMap x ≤ 30) :=
    ⟨fun x hx ↦ by
        rw [esr_2_12 (by linarith [hx.1]) (by linarith [hx.2])]
        split_ifs <;> constructor <;> linarith [hx.1, hx.2],
      fun x hx ↦ by
        rw [esr_2_12 (by linarith [hx.1]) hx.2.le]; split_ifs <;> constructor <;>
          linarith [hx.1, hx.2],
      fun x hx ↦ by rw [esr_gt_12 hx.1]; split_ifs <;> refine ⟨?_, ?_, ?_⟩ <;>
        linarith [hx.1, hx.2],
      fun x ↦ by
        rcases le_or_gt x 2 with h2 | h2
        · rw [esr_le_2 h2]; split_ifs <;> constructor <;> linarith
        · rcases le_or_gt x 12 with h12 | h12
          · rw [esr_2_12 h2 h12]; split_ifs <;> constructor <;> linarith
          · rw [esr_gt_12 h12]; split_ifs <;> constructor <;> linarith⟩
  have hstoch : IsStochCirculationBlock erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus := by
    refine isStochCirculationBlock_iff.mpr ⟨isCirculationBlock_iff.mpr ⟨le_rfl,
      isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr
        ⟨by omega, continuous_esrm,
          ⟨fun j hj ↦ ?_, WithTop.coe_lt_coe.mpr (by norm_num [erratumStochRemK])⟩,
          ⟨fun j hj ↦ ?_, fun k hk ↦ ?_⟩, fun p hp ↦ ⟨fun he x hx ↦ ?_, fun ho x hx ↦ ?_⟩,
          fun ht ↦ absurd ht WithTop.coe_ne_top⟩,
        isArbOneSidedLip_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun i hi ↦ ?_, Or.inl ⟨3, rfl⟩⟩,
      fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩, fun p hp x hx ↦ ?_⟩
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num [erratumStochRemK]
    · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [erratumStochRemK, erratumStochRemMap]
    · cases WithTop.coe_inj.mp hk; norm_num [erratumStochRemMap]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact sub_nonneg.mpr (hsegA.1 x (by simpa [erratumStochRemK] using hx)).1.le
      · exact absurd he (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact sub_nonneg.mpr (hsegA.2.2 x (by simpa [erratumStochRemK] using hx)).1.le
      · exact absurd he (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact sub_nonneg.mpr (hsegB.2.1 x (by simpa [erratumStochRemK] using hx)).1.le
      · exact absurd he (by decide)
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact sub_nonpos.mpr (hsegA.2.1 x (by simpa [erratumStochRemK] using hx)).2.le
      · exact absurd ho (by decide)
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact sub_nonpos.mpr (hsegB.1 x (by simpa [erratumStochRemK] using hx)).2.le
      · exact absurd ho (by decide)
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        exact sub_nonpos.mpr (hsegB.2.2.1 x (by simpa [erratumStochRemK] using hx)).2.1.le
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        refine ⟨by norm_num [erratumStochRemLplus], fun L hL x hx ↦ ?_⟩
      · cases WithTop.coe_inj.mp (by simpa [erratumStochRemLplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [-erratumStochRemMap_apply, erratumStochRemK] at hx ⊢
        linarith [(hsegA.2.1 x hx).1]
      · cases WithTop.coe_inj.mp (by simpa [erratumStochRemLplus] using hL.symm)
        rw [segIoo_of_add_one_lt (by omega)] at hx
        norm_num [-erratumStochRemMap_apply, erratumStochRemK] at hx ⊢
        linarith [(hsegB.1 x hx).1]
      · cases WithTop.coe_inj.mp (by simpa [erratumStochRemLplus] using hL.symm)
        rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        norm_num [-erratumStochRemMap_apply, erratumStochRemK] at hx ⊢
        linarith [(hsegB.2.2.1 x hx).2.2]
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        refine ⟨by norm_num [erratumStochRemLminus], fun L k hL hk x hx ↦ ?_⟩
      · cases WithTop.coe_inj.mp (by simpa [erratumStochRemLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumStochRemK] using hk.symm)
        exact (hsegA.1 x (by simpa [erratumStochRemK] using hx)).2.2
      · cases WithTop.coe_inj.mp (by simpa [erratumStochRemLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumStochRemK] using hk.symm)
        exact (hsegA.2.2 x (by simpa [erratumStochRemK] using hx)).2.2
      · cases WithTop.coe_inj.mp (by simpa [erratumStochRemLminus] using hL.symm)
        rw [equilAt_of_lt (by omega)] at hk
        cases WithTop.coe_inj.mp (by simpa [erratumStochRemK] using hk.symm)
        norm_num [-erratumStochRemMap_apply, erratumStochRemK] at hx ⊢
        linarith [(hsegB.2.1 x hx).2]
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        norm_num [erratumStochRemLminus, erratumStochRemLplus, WithTop.coe_lt_top]
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
        rw [mem_iPlusSet] <;> norm_num [erratumStochRemLminus, erratumStochRemLplus]
    · rw [show i = 2 by omega, mem_iMinusSet]
      norm_num [erratumStochRemLminus, erratumStochRemLplus]
    · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hsegA.1 x (by simpa [erratumStochRemK] using hx)).1.ne'
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hsegA.2.1 x (by simpa [erratumStochRemK] using hx)).2.ne
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hsegA.2.2 x (by simpa [erratumStochRemK] using hx)).1.ne'
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hsegB.1 x (by simpa [erratumStochRemK] using hx)).2.ne
      · rw [segIoo_of_add_one_lt (by omega)] at hx
        exact (hsegB.2.1 x (by simpa [erratumStochRemK] using hx)).1.ne'
      · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
        exact (hsegB.2.2.1 x (by simpa [erratumStochRemK] using hx)).2.1.ne
  have hblk := hstoch.toCirculationBlock
  have hbarL : barL erratumStochRemMap 6 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 1 := by
    have hL0 : leftBoundLip erratumStochRemMap (erratumStochRemK 0) (30 : ℝ) = 1 := by
      rw [leftBoundLip_apply, upperIoo_coe]; dsimp [erratumStochRemK]
      exact max_eq_left (csSup_le ((Set.nonempty_Ioo.mpr (by norm_num)).image _)
        fun _ ⟨x, hx, he⟩ ↦ he ▸ (div_le_one (by linarith [hx.1])).mpr
          (by linarith [(hsegB.2.2.2 x).1, hx.1]))
    have hR0 : rightBoundLip erratumStochRemMap (erratumStochRemK 0) (30 : ℝ) = 1 := by
      rw [rightBoundLip_coe]; dsimp [erratumStochRemK]
      exact max_eq_left (csSup_le ((Set.nonempty_Ioo.mpr (by norm_num)).image _)
        fun _ ⟨x, hx, he⟩ ↦ he ▸ (div_le_one (by linarith [hx.2])).mpr
          (by linarith [(hsegB.2.2.2 x).2, hx.2]))
    rw [barL_def, hL0, hR0]; refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ 1 (Finset.mem_insert_self _ _))
    simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
    rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
    · exact le_rfl
    · exact le_rfl
    · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
        simp [minLip_apply, erratumStochRemLminus, erratumStochRemLplus]
  have hβ0 : blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 1 / 2 := by
    rw [hblk.blockBetaZero_eq, show 2 * (1 + 2) = 6 by rfl, hbarL]; norm_num
  have hgmax : blockGMax erratumStochRemMap 1 erratumStochRemK = 27 := by
    rw [blockGMax_apply]; refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr
      (by norm_num [erratumStochRemK])).image _) fun _ ⟨x, hx, heq⟩ ↦ by
        simp only [erratumStochRemK] at hx; norm_num at hx
        rw [← heq]; rcases le_or_gt x 2 with h2 | h2
        · rw [esr_le_2 h2]; split_ifs <;> linarith [hx.1]
        · rw [esr_2_12 h2 (by linarith [hx.2])]; split_ifs <;> linarith [hx.2])
      (le_csSup (isCompact_Icc.image continuous_esrm).bddAbove ⟨1 / 2,
        ⟨by norm_num [erratumStochRemK], by norm_num [erratumStochRemK]⟩,
        by norm_num [erratumStochRemMap]⟩)
  have hcap : blockUpperCapReal erratumStochRemMap 1 erratumStochRemK (30 : ℝ) = 27 := by
    rw [blockUpperCapReal_apply, blockUpperCap_apply, hgmax,
      show min ((27 : ℝ) : WithTop ℝ) (30 : ℝ) = (27 : ℝ) from
        min_eq_left (WithTop.coe_le_coe.mpr (by norm_num))]; rfl
  have h55_4 : (55 / 4 : ℝ) ≤ pbcMap erratumStochRemMap (1 / 2)
      (blockLowerKappa erratumStochRemMap 1 erratumStochRemK (1 / 2)) := by
    rw [(blockLowerKappa_spec hblk (1 / 2)).2]
    exact le_trans (by norm_num [pbcMap_apply, erratumStochRemMap]) (le_csSup
      (pbc_bddA continuous_esrm (1 / 2)) ⟨1 / 2, ⟨by norm_num [erratumStochRemK],
        by norm_num [erratumStochRemK]⟩, rfl⟩)
  have hUlt : pbcMap erratumStochRemMap (1 / 2)
      (blockUpperKappa erratumStochRemMap 1 erratumStochRemK (30 : ℝ) (1 / 2)) < 10 := by
    rw [(blockUpperKappa_spec hblk (1 / 2)).2, hcap,
      show max (erratumStochRemK (2 * 1 + 3)) 27 = 27 by norm_num [erratumStochRemK]]
    exact lt_of_le_of_lt (csInf_le (pbc_bddB continuous_esrm (1 / 2))
      ⟨61 / 5, ⟨by norm_num [erratumStochRemK], by norm_num⟩, rfl⟩)
      (by norm_num [pbcMap_apply, erratumStochRemMap])
  have hcirc : HasBlockCirculation erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus := by
    rw [hasBlockCirculation_iff, hβ0]
    exact ⟨lt_of_lt_of_le (by norm_num [erratumStochRemK]) h55_4,
      by simpa [erratumStochRemK] using hUlt⟩
  have hκL_lt1 : blockLowerKappa erratumStochRemMap 1 erratumStochRemK (1 / 2) < 1 := by
    by_contra! hge1
    have hle10 : blockLowerKappa erratumStochRemMap 1 erratumStochRemK (1 / 2) ≤ 10 := by
      simpa [erratumStochRemK] using (blockLowerKappa_spec hblk (1 / 2)).1.2
    have hpbc_le : pbcMap erratumStochRemMap (1 / 2)
        (blockLowerKappa erratumStochRemMap 1 erratumStochRemK (1 / 2)) ≤ 13 := by
      rw [pbcMap_apply]; rcases le_or_gt
          (blockLowerKappa erratumStochRemMap 1 erratumStochRemK (1 / 2)) 2 with h2 | h2
      · rw [esr_le_2 h2]; split_ifs <;> linarith
      · rw [esr_2_12 h2 (by linarith)]; split_ifs <;> linarith
    linarith
  have hτ : blockTau erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [blockTau_def, hβ0]
    exact csInf_le (OrderBot.bddBelow _)
      ⟨Nat.zero_le 1, by simpa [erratumStochRemK] using hκL_lt1.le⟩
  refine ⟨hstoch, hβ0, hcirc, hτ, fun x _ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [equilAt_of_ge le_rfl, WithTop.coe_le_coe]; exact (hsegB.2.2.2 x).2
  · rw [equilAt_of_ge le_rfl, upperIcc_coe] at hx
    simp only [erratumStochRemK] at hx ⊢; norm_num [-erratumStochRemMap_apply] at hx ⊢
    rcases eq_or_lt_of_le hx.1 with rfl | hx12
    · norm_num [erratumStochRemMap]
    · rcases eq_or_lt_of_le hx.2 with rfl | hx30
      · norm_num [erratumStochRemMap]
      · linarith [(hsegB.2.2.1 x ⟨hx12, hx30⟩).1]

/-- Counterexample refuting the unguarded $m \ge 1$ claim in `\label{rem:stoch}` (lines 1512--1518)
of `arXiv:2208.08980v1`: `erratumStochRemMap` ($m = 1, r = 2$) satisfies `IsStochCirculationBlock`,
`HasBlockCirculation`, and the range bounds on $[K_2, K_3]$ and $[K_5, K_6]$, yet $\tau = 0 \neq 1$
and $\beta_{21}, \underline{\beta}_2 \ge 11 / 20 > 1 / 2 = \beta_0$. -/
theorem erratum_rem_stoch_m_pos_counterexample :
    IsStochCirculationBlock erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ∧
    HasBlockCirculation erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ∧
    blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 1 / 2 ∧
    (∀ x ∈ Set.Icc (erratumStochRemK (2 * 1)) (erratumStochRemK (2 * 1 + 1)),
      (erratumStochRemMap x : WithTop ℝ) ≤
        equilAt erratumStochRemK (2 * (1 + 2)) (30 : ℝ) (2 * 1 + 4)) ∧
    (∀ x ∈ upperIcc (erratumStochRemK (2 * 1 + 3))
        (equilAt erratumStochRemK (2 * (1 + 2)) (30 : ℝ) (2 * 1 + 4)),
      erratumStochRemK (2 * 1) ≤ erratumStochRemMap x) ∧
    blockTau erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus = 0 ∧
    blockTau erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ≠ 1 ∧
    11 / 20 ≤ beta21 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ∧
    beta21 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ≠
      blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
        erratumStochRemLminus erratumStochRemLplus ∧
    underBeta2 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ≠
      blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
        erratumStochRemLminus erratumStochRemLplus := by
  obtain ⟨hst, hβ0, hcirc, hτ, hgL, hgR⟩ := erratumStochRemMap_props
  have hblk := hst.toCirculationBlock
  obtain ⟨h21_ne, _, _, _⟩ := beta21_bounds hblk hcirc
  have h21_ge : 11 / 20 ≤ beta21 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus := by
    rw [beta21_def]; refine le_csInf h21_ne fun β hβ ↦ ?_
    have hsup := (mem_beta21Set.mp hβ).2.1
    rw [hτ] at hsup
    have h3 : (3 : ℝ) ∈ Set.Icc (erratumStochRemK 1) (erratumStochRemK 3) := by
      norm_num [erratumStochRemK]
    have hle := le_csSup (pbc_bddA continuous_esrm β) ⟨3, h3, rfl⟩
    have hlt := lt_of_le_of_lt hle hsup
    rw [pbcMap_apply] at hlt; norm_num [erratumStochRemMap, erratumStochRemK] at hlt; linarith
  have hne21 : beta21 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ≠
      blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
        erratumStochRemLminus erratumStochRemLplus := by linarith
  have hunder_ne : underBeta2 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
      erratumStochRemLminus erratumStochRemLplus ≠
      blockBetaZero erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
        erratumStochRemLminus erratumStochRemLplus := by
    have hle : beta21 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
        erratumStochRemLminus erratumStochRemLplus ≤
        underBeta2 erratumStochRemMap 1 2 erratumStochRemK (30 : ℝ)
          erratumStochRemLminus erratumStochRemLplus := by
      rw [underBeta2_def]; exact le_max_left _ _
    linarith
  exact ⟨hst, hcirc, hβ0, hgL, hgR, hτ, by omega, h21_ge, hne21, hunder_ne⟩

end Papers.arxiv_2208_08980
