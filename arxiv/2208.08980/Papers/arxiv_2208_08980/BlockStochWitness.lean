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

public import Papers.arxiv_2208_08980.BlockStochastic
public import Papers.arxiv_2208_08980.FourEquilibriaStoch

/-!
# Active-Noise Joint Non-Vacuity Witness for Stochastic Circulation Blocks

Constructs an explicit intended-domain active-noise (`underBeta2 < beta3`) joint non-vacuity
witness for Theorem `\label{thm:stochmr}` (Appendix 6.3.4) of Elena Braverman and Alexandra Rodkina,
*Stabilizing multiple equilibria and cycles with noisy prediction-based control*
(`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`),
proved under standard Lean axioms.

Reusing `stochWitnessMap` on $[0, \infty)$ as a strict-displacement circulation block with
$m = 0$, $r = 2$, $K = (0, 10, 11, 12)$, $K_4 = \top$, $L^- = (\top, 3/2)$, and
$L^+ = (3/2, \top)$, this module establishes:

1. `IsStochCirculationBlock`, `HasBlockCirculation`, `blockBetaZero = 3 / 5`, `blockTau = 0`,
   `blockTheta = 1`, `underBeta2 = 3 / 5`, `barBeta2 = 3 / 4`, and `HasActiveBeta2Window`.
2. Non-stopping at $\beta = 2 / 3$ (`blockKZero ... (2 / 3) = ⊤` via invariant open-endpoint
   bounds $9 < d_k \le 10$ and $12 \le c_k < 13$) and active-noise upper bound
   $37 / 50 \in \text{beta3Set}$, yielding
   $3 / 5 = \underline{\beta}_2 < 2 / 3 \le \beta_3 \le 37 / 50 < 3 / 4 = \bar{\beta}_2$.
3. Explicit admissible noisy PBC instantiation on `(ℕ → ℝ, rademacherProductMeasure)` with
   `clampedRademacherSeq`, baseline control $\alpha < \beta_3$, and probability-one convergence to
   $\{K_1, K_2, K_3\} = \{10, 11, 12\}$ via `prob_tendsto_grid_eq_one_of_stochPBC_top`.

## Main declarations

* `Papers.«arxiv-2208.08980».blockWitnessK`,
  `Papers.«arxiv-2208.08980».blockWitnessLminus`,
  `Papers.«arxiv-2208.08980».blockWitnessLplus`: equilibrium grid and one-sided Lipschitz bounds
  viewing `stochWitnessMap` as an $m = 0, r = 2$ circulation block on $(0, \infty)$.
* `Papers.«arxiv-2208.08980».exists_isAdmissibleBlockNoiseControl_lt_beta3`: existence of
  admissible $(\alpha, \ell)$ with strictly sub-threshold baseline control $\alpha < \beta_3$
  whenever $\underline{\beta}_2 < \beta_3$ and `beta3Set` is nonempty.
* `Papers.«arxiv-2208.08980».exists_blockStoch_activeNoise_witness`: intended-domain joint
  non-vacuity witness for `\label{thm:stochmr}` in the strictly active-noise regime.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\eqref{def:almr0}` and `\label{thm:stochmr}` (lines 1538--1644):
    `exists_isAdmissibleBlockNoiseControl_lt_beta3`,
    `exists_blockStoch_activeNoise_witness`.
-/

public section

namespace Papers.arxiv_2208_08980

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

private lemma pbc_bddA {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddAbove (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddAbove

private lemma pbc_bddB {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddBelow (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddBelow

/-! ### 1. Grid Data and Circulation-Block Instantiation for `stochWitnessMap` -/

/-- Equilibrium grid $K = (0, 10, 11, 12, \dots)$ viewing `stochWitnessMap` as an
$m = 0, r = 2$ block on $[0, \infty)$. -/
def blockWitnessK (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 10 else if j = 2 then 11
  else if j = 3 then 12 else (9 : ℝ) + j

/-- Unapplied definitional unfolding of `blockWitnessK`. -/
lemma blockWitnessK_def :
    blockWitnessK = fun j : ℕ ↦
      if j = 0 then 0 else if j = 1 then 10 else if j = 2 then 11
      else if j = 3 then 12 else (9 : ℝ) + j := by rfl

@[simp, grind =]
lemma blockWitnessK_apply (j : ℕ) :
    blockWitnessK j =
      if j = 0 then 0 else if j = 1 then 10 else if j = 2 then 11
      else if j = 3 then 12 else (9 : ℝ) + j := by rfl

/-- Left one-sided Lipschitz bounds $(\top, 3/2, \dots)$ for `stochWitnessMap`. -/
noncomputable def blockWitnessLminus (i : ℕ) : WithTop ℝ :=
  if i = 0 then (⊤ : WithTop ℝ) else ((3 / 2 : ℝ) : WithTop ℝ)

/-- Unapplied definitional unfolding of `blockWitnessLminus`. -/
lemma blockWitnessLminus_def :
    blockWitnessLminus = fun i : ℕ ↦
      if i = 0 then (⊤ : WithTop ℝ) else ((3 / 2 : ℝ) : WithTop ℝ) := by rfl

@[simp, grind =]
lemma blockWitnessLminus_apply (i : ℕ) :
    blockWitnessLminus i = if i = 0 then (⊤ : WithTop ℝ) else ((3 / 2 : ℝ) : WithTop ℝ) := by
  rfl

/-- Right one-sided Lipschitz bounds $(3/2, \top, \dots)$ for `stochWitnessMap`. -/
noncomputable def blockWitnessLplus (i : ℕ) : WithTop ℝ :=
  if i = 0 then ((3 / 2 : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ)

/-- Unapplied definitional unfolding of `blockWitnessLplus`. -/
lemma blockWitnessLplus_def :
    blockWitnessLplus = fun i : ℕ ↦
      if i = 0 then ((3 / 2 : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ) := by rfl

@[simp, grind =]
lemma blockWitnessLplus_apply (i : ℕ) :
    blockWitnessLplus i = if i = 0 then ((3 / 2 : ℝ) : WithTop ℝ) else (⊤ : WithTop ℝ) := by
  rfl

private lemma stochWitnessMap_le_10 {x : ℝ} (hx : x ≤ 10) : stochWitnessMap x =
    if x ≤ 0 then 0 else if x ≤ 9 then (7 / 3) * x else 120 - 11 * x := by
  rw [stochWitnessMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma stochWitnessMap_gt_10 {x : ℝ} (hx : 10 < x) : stochWitnessMap x =
    if x ≤ 51 / 5 then 20 - x else if x ≤ 59 / 5 then (3 / 2) * x - 11 / 2
    else if x ≤ 12 then 24 - x else if x ≤ 13 then 144 - 11 * x else 1 := by
  rw [stochWitnessMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

private lemma stochWitnessMap_ge_12 {x : ℝ} (hx : 12 ≤ x) :
    stochWitnessMap x = if x ≤ 13 then 144 - 11 * x else 1 := by
  rcases eq_or_lt_of_le hx with rfl | hgt
  · rw [stochWitnessMap_gt_10 (by norm_num)]; norm_num
  · rw [stochWitnessMap_gt_10 (by linarith)]
    split_ifs <;> linarith

/-- `stochWitnessMap` forms a strict-displacement circulation block on $(0, \infty)$ with
$m = 0, r = 2$, $K = (0, 10, 11, 12)$, and Lipschitz constants $(\top, 3/2), (3/2, \top)$. -/
theorem isStochCirculationBlock_stochWitnessMap :
    IsStochCirculationBlock stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus := by
  have h4 := isFourEquilibriaMap_stochWitnessMap
  refine isStochCirculationBlock_iff.mpr ⟨isCirculationBlock_iff.mpr ⟨le_rfl,
    isAdmissibleArbEquilibria_iff.mpr ⟨isArbEquilibriaMap_iff.mpr ⟨by omega,
      continuous_stochWitnessMap,
      ⟨fun j hj ↦ ?_, WithTop.coe_lt_top _⟩,
      ⟨fun j hj ↦ ?_, fun k hk ↦ (WithTop.top_ne_coe hk).elim⟩,
      fun p hp ↦ ⟨fun he x hx ↦ ?_, fun ho x hx ↦ ?_⟩,
      fun _ ↦ ⟨⟨2, rfl⟩, 1, fun x hx ↦ ?_⟩⟩,
    isArbOneSidedLip_iff.mpr ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩,
    fun i hi ↦ ?_, Or.inl ⟨2, rfl⟩⟩,
    fun i hi ↦ ?_, fun i hi1 hi2 ↦ ?_⟩, fun p hp x hx ↦ ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
      norm_num [blockWitnessK]
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp only [blockWitnessK_apply]
    · exact h4.map_K₀
    · exact h4.map_K₁
    · exact h4.map_K₂
    · exact h4.map_K₃
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact (h4.sub_pos_Ioo_K₀_K₁ (by simpa [blockWitnessK] using hx)).le
    · exact absurd he (by decide)
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact (h4.sub_pos_Ioo_K₂_K₃ (by simpa [blockWitnessK] using hx)).le
    · exact absurd he (by decide)
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · exact absurd ho (by decide)
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact (h4.sub_neg_Ioo_K₁_K₂ (by simpa [blockWitnessK] using hx)).le
    · exact absurd ho (by decide)
    · rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
      have hx12 : 12 < x := by simpa [blockWitnessK] using hx
      exact (h4.sub_neg_upperIoo_K₃_K₄ (mem_upperIoo.mpr ⟨hx12, WithTop.coe_lt_top _⟩)).le
  · have hx12 : 12 < x := by simpa [blockWitnessK] using hx
    rw [stochWitnessMap_ge_12 hx12.le]; split_ifs <;> exact ⟨by linarith, by linarith⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨by norm_num [blockWitnessLplus], fun L hL x hx ↦ ?_⟩
      have hL_eq : L = 3 / 2 := WithTop.coe_inj.mp (by simpa [blockWitnessLplus] using hL.symm)
      subst hL_eq; rw [segIoo_of_add_one_lt (by omega)] at hx
      norm_num [-stochWitnessMap_apply, blockWitnessK] at hx ⊢
      have hbd := h4.abs_map_sub_K₁_le (x := x) ⟨by linarith [hx.1], hx.2⟩
      rw [abs_of_neg (sub_neg.mpr hx.1), neg_sub] at hbd
      linarith [neg_le_abs (stochWitnessMap x - 10)]
    · refine ⟨by simp [blockWitnessLplus], fun L hL ↦ ?_⟩
      simp [blockWitnessLplus] at hL
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine ⟨by simp [blockWitnessLminus], fun L _ hL ↦ ?_⟩
      simp [blockWitnessLminus] at hL
    · refine ⟨by norm_num [blockWitnessLminus], fun L k hL hk x hx ↦ ?_⟩
      have hL_eq : L = 3 / 2 := WithTop.coe_inj.mp (by simpa [blockWitnessLminus] using hL.symm)
      rw [equilAt_of_lt (by omega)] at hk
      have hk_eq : k = 12 := WithTop.coe_inj.mp (by simpa [blockWitnessK] using hk.symm)
      subst hL_eq hk_eq; norm_num [blockWitnessK] at hx
      have hbd := h4.abs_K₃_sub_map_le (x := x) ⟨hx.1, by linarith [hx.2]⟩
      rw [abs_of_neg (sub_neg.mpr hx.2), neg_sub] at hbd
      linarith [neg_le_abs (12 - stochWitnessMap x)]
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      norm_num [blockWitnessLminus, blockWitnessLplus, WithTop.coe_lt_top]
  · rw [show i = 0 by omega, mem_iPlusSet]; norm_num [blockWitnessLminus, blockWitnessLplus]
  · rw [show i = 1 by omega, mem_iMinusSet]; norm_num [blockWitnessLminus, blockWitnessLplus]
  · rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact sub_ne_zero.mp (h4.sub_pos_Ioo_K₀_K₁ (by simpa [blockWitnessK] using hx)).ne'
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact sub_ne_zero.mp (h4.sub_neg_Ioo_K₁_K₂ (by simpa [blockWitnessK] using hx)).ne
    · rw [segIoo_of_add_one_lt (by omega)] at hx
      exact sub_ne_zero.mp (h4.sub_pos_Ioo_K₂_K₃ (by simpa [blockWitnessK] using hx)).ne'
    · rw [segIoo_of_le_add_one (by omega), upperIoo_top] at hx
      have hx12 : 12 < x := by simpa [blockWitnessK] using hx
      exact sub_ne_zero.mp (h4.sub_neg_upperIoo_K₃_K₄
        (mem_upperIoo.mpr ⟨hx12, WithTop.coe_lt_top _⟩)).ne

private lemma stochWitnessMap_Icc_0_10_sup {β : ℝ} (hβ : β ∈ Set.Ioo (3 / 5 : ℝ) 1) :
    sSup (pbcMap stochWitnessMap β '' Set.Icc (blockWitnessK 0) (blockWitnessK 1)) =
      max 10 (21 - 12 * β) := by
  refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr
      (by norm_num [blockWitnessK])).image _) fun _ ⟨x, hx, heq⟩ ↦ ?_) ?_
  · simp only [blockWitnessK] at hx; norm_num at hx
    rw [← heq, pbcMap_apply, stochWitnessMap_le_10 hx.2]; split_ifs with h0 h9
    · exact le_max_of_le_right (by nlinarith [hβ.1, hβ.2])
    · have hpos : 0 ≤ (1 - β) * (7 / 3) + β := by nlinarith [hβ.1, hβ.2]
      exact le_max_of_le_right (by nlinarith [mul_le_mul_of_nonneg_left h9 hpos])
    · have hcx : (1 - β) * (120 - 11 * x) + β * x =
          (21 - 12 * β) + (12 * β - 11) * (x - 9) := by ring
      have hcx' : (1 - β) * (120 - 11 * x) + β * x =
          10 + (12 * β - 11) * (x - 10) := by ring
      rcases le_or_gt (12 * β - 11) 0 with h12 | h12
      · exact le_max_of_le_right
          (by linarith [mul_nonpos_of_nonpos_of_nonneg h12 (by linarith : 0 ≤ x - 9)])
      · exact le_max_of_le_left
          (by linarith [mul_nonpos_of_nonneg_of_nonpos h12.le (by linarith [hx.2] : x - 10 ≤ 0)])
  · refine max_le ?_ ?_
    · refine le_csSup (pbc_bddA continuous_stochWitnessMap β) ⟨10, ⟨by norm_num [blockWitnessK],
        by norm_num [blockWitnessK]⟩, ?_⟩
      rw [pbcMap_apply, stochWitnessMap_le_10 le_rfl]; norm_num; ring
    · refine le_csSup (pbc_bddA continuous_stochWitnessMap β) ⟨9, ⟨by norm_num [blockWitnessK],
        by norm_num [blockWitnessK]⟩, ?_⟩
      rw [pbcMap_apply, stochWitnessMap_le_10 (by norm_num)]; norm_num; ring

private lemma stochWitnessMap_Ici_12_bounds {β : ℝ} (hβ : β ∈ Set.Ioo (3 / 5 : ℝ) 1) :
    (∀ x : ℝ, 12 ≤ x → min 12 (1 + 12 * β) ≤ pbcMap stochWitnessMap β x) ∧
    sInf (pbcMap stochWitnessMap β ''
      upperIcc (blockWitnessK 3) (equilAt blockWitnessK 4 ⊤ 4)) = min 12 (1 + 12 * β) := by
  have hlb : ∀ x : ℝ, 12 ≤ x → min 12 (1 + 12 * β) ≤ pbcMap stochWitnessMap β x := by
    intro x hx; rw [pbcMap_apply, stochWitnessMap_ge_12 hx]; split_ifs with h13
    · have h12 : (1 - β) * (144 - 11 * x) + β * x = 12 + (12 * β - 11) * (x - 12) := by ring
      have h13' : (1 - β) * (144 - 11 * x) + β * x =
          (1 + 12 * β) + (12 * β - 11) * (x - 13) := by ring
      rcases le_or_gt (12 * β - 11) 0 with hpos | hpos
      · exact min_le_of_right_le
          (by linarith [mul_nonneg_of_nonpos_of_nonpos hpos (by linarith : x - 13 ≤ 0)])
      · exact min_le_of_left_le
          (by linarith [mul_nonneg hpos.le (by linarith : 0 ≤ x - 12)])
    · exact min_le_of_right_le (by nlinarith [hβ.1])
  refine ⟨hlb, ?_⟩
  rw [equilAt_of_ge le_rfl, upperIcc_top]
  refine le_antisymm (le_min ?_ ?_) (le_csInf (Set.nonempty_Ici.image _) ?_)
  · refine csInf_le ⟨min 12 (1 + 12 * β), ?_⟩ ⟨12, by norm_num [blockWitnessK], ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hlb x (by simpa [blockWitnessK] using hx)
    · rw [pbcMap_apply, stochWitnessMap_ge_12 le_rfl]; norm_num; ring
  · refine csInf_le ⟨min 12 (1 + 12 * β), ?_⟩ ⟨13, by norm_num [blockWitnessK], ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hlb x (by simpa [blockWitnessK] using hx)
    · rw [pbcMap_apply, stochWitnessMap_ge_12 (by norm_num)]; norm_num; ring
  · rintro _ ⟨x, hx, rfl⟩; exact hlb x (by simpa [blockWitnessK] using hx)

private lemma stochWitnessMap_window_props :
    let β₀ := blockBetaZero stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus
    β₀ = 3 / 5 ∧
    HasBlockCirculation stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus ∧
    blockTau stochWitnessMap 0 2 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus = 0 ∧
    blockTheta stochWitnessMap 0 2 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus = 1 ∧
    blockUpperCapReal stochWitnessMap 0 blockWitnessK ⊤ = 21 ∧
    underBeta2 stochWitnessMap 0 2 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus = 3 / 5 ∧
    barBeta2 stochWitnessMap 0 2 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus = 3 / 4 ∧
    HasActiveBeta2Window stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus := by
  dsimp only
  have hst := isStochCirculationBlock_stochWitnessMap; have hblk := hst.toCirculationBlock
  have h4 := isFourEquilibriaMap_stochWitnessMap
  have hbarL : barL stochWitnessMap 4 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus =
      3 / 2 := by
    have hL0 : leftBoundLip stochWitnessMap (blockWitnessK 0) ⊤ = 1 := by
      rw [leftBoundLip_apply, upperIoo_top]
      refine max_eq_left (csSup_le (Set.nonempty_Ioi.image _) ?_)
      rintro _ ⟨x, hx, rfl⟩
      have hx0 : 0 < x := by simpa [blockWitnessK] using hx
      have hpos : 0 < stochWitnessMap x :=
        h4.K₀_lt_map (mem_upperIoo.mpr ⟨hx0, WithTop.coe_lt_top _⟩)
      have hnum : blockWitnessK 0 - stochWitnessMap x ≤ 0 := by
        rw [show blockWitnessK 0 = 0 by simp]; linarith
      have hden : 0 ≤ x - blockWitnessK 0 := by
        rw [show blockWitnessK 0 = 0 by simp]; linarith
      exact le_trans (div_nonpos_of_nonpos_of_nonneg hnum hden) zero_le_one
    rw [barL_def, hL0, rightBoundLip_top]
    refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
      (Finset.le_max' _ (3 / 2) ?_)
    · simp only [Finset.mem_insert, Finset.mem_image, mem_oddPairIdxSet] at hy
      rcases hy with rfl | rfl | ⟨i, hi, rfl⟩
      · norm_num
      · norm_num
      · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          simp [minLip_apply, blockWitnessLminus, blockWitnessLplus]
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨0, mem_oddPairIdxSet.mpr (by omega),
          by simp [minLip_apply, blockWitnessLminus, blockWitnessLplus]⟩))
  have hβ₀ : blockBetaZero stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = 3 / 5 := by
    rw [hblk.blockBetaZero_eq, show 2 * (0 + 2) = 4 by rfl, hbarL]; norm_num
  have hgmax : blockGMax stochWitnessMap 0 blockWitnessK = 21 := by
    rw [blockGMax_apply]
    refine le_antisymm (csSup_le ((Set.nonempty_Icc.mpr (by norm_num [blockWitnessK])).image _)
      fun _ ⟨x, hx, he⟩ ↦ ?_) (le_csSup (isCompact_Icc.image continuous_stochWitnessMap).bddAbove
        ⟨9, ⟨by norm_num [blockWitnessK], by norm_num [blockWitnessK]⟩,
          by rw [stochWitnessMap_le_10 (by norm_num)]; norm_num⟩)
    simp only [blockWitnessK] at hx; norm_num at hx
    rw [← he, stochWitnessMap_le_10 hx.2]; split_ifs <;> linarith [hx.1, hx.2]
  have hcap : blockUpperCapReal stochWitnessMap 0 blockWitnessK ⊤ = 21 := by
    rw [blockUpperCapReal_apply, blockUpperCap_apply, hgmax]; rfl
  have hLgt : 12 < pbcMap stochWitnessMap (3 / 5)
      (blockLowerKappa stochWitnessMap 0 blockWitnessK (3 / 5)) := by
    rw [(blockLowerKappa_spec hblk (3 / 5)).2]
    exact lt_of_lt_of_le (by rw [pbcMap_apply, stochWitnessMap_le_10 (by norm_num)]; norm_num)
      (le_csSup (pbc_bddA continuous_stochWitnessMap (3 / 5))
        ⟨9, ⟨by norm_num [blockWitnessK], by norm_num [blockWitnessK]⟩, rfl⟩)
  have hUlt : pbcMap stochWitnessMap (3 / 5)
      (blockUpperKappa stochWitnessMap 0 blockWitnessK ⊤ (3 / 5)) < 10 := by
    rw [(blockUpperKappa_spec hblk (3 / 5)).2, hcap,
      show max (blockWitnessK (2 * 0 + 3)) 21 = 21 by norm_num [blockWitnessK]]
    exact lt_of_le_of_lt (csInf_le (pbc_bddB continuous_stochWitnessMap (3 / 5))
        ⟨13, ⟨by norm_num [blockWitnessK], by norm_num⟩, rfl⟩)
      (by rw [pbcMap_apply, stochWitnessMap_ge_12 (by norm_num)]; norm_num)
  have hcirc : HasBlockCirculation stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus := by
    rw [hasBlockCirculation_iff, hβ₀, show blockWitnessK (2 * 0 + 3) = 12 by simp,
      show blockWitnessK (2 * 0 + 1) = 10 by simp]
    exact ⟨hLgt, hUlt⟩
  have hτ : blockTau stochWitnessMap 0 2 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus = 0 :=
    Nat.eq_zero_of_le_zero (blockTau_spec hblk hcirc).1
  have hθ : blockTheta stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = 1 :=
    by have := blockTheta_spec hblk hcirc; omega
  obtain ⟨hb21, hb23, hunder, hwin⟩ := beta21_eq_and_beta23_eq_blockBetaZero hblk hcirc hτ hθ
    (fun _ _ ↦ by rw [equilAt_of_ge le_rfl]; exact le_top)
    (fun x hx ↦ by
      rw [equilAt_of_ge le_rfl, upperIcc_top, Set.mem_Ici,
        show blockWitnessK (2 * 0 + 3) = 12 by simp] at hx
      rw [show blockWitnessK (2 * 0) = 0 by simp, stochWitnessMap_ge_12 hx]
      split_ifs <;> linarith)
  rw [hβ₀] at hb21 hb23 hunder
  have hb22_set : beta22Set stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = Set.Ioo (3 / 5 : ℝ) (3 / 4) := by
    ext β; rw [mem_beta22Set, hb21, hτ, hθ]; constructor
    · rintro ⟨hβ, hgt⟩; rw [stochWitnessMap_Icc_0_10_sup hβ] at hgt
      refine ⟨hβ.1, ?_⟩; dsimp [blockWitnessK] at hgt
      rcases lt_max_iff.mp hgt with h10 | h21 <;> linarith
    · intro hβ; refine ⟨⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩, ?_⟩
      rw [stochWitnessMap_Icc_0_10_sup ⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩]
      exact lt_max_of_lt_right (by norm_num [blockWitnessK]; linarith [hβ.2])
  have hb22 : beta22 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = 3 / 4 := by
    rw [beta22_def, hb22_set, csSup_Ioo (by norm_num)]
  have hb24_set : beta24Set stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = Set.Ioo (3 / 5 : ℝ) (3 / 4) := by
    ext β; rw [mem_beta24Set, hb23, hτ, hθ]; constructor
    · rintro ⟨hβ, hlt⟩; rw [(stochWitnessMap_Ici_12_bounds hβ).2] at hlt
      refine ⟨hβ.1, ?_⟩; dsimp [blockWitnessK] at hlt
      rcases min_lt_iff.mp hlt with h12 | h1 <;> linarith
    · intro hβ; refine ⟨⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩, ?_⟩
      rw [(stochWitnessMap_Ici_12_bounds ⟨hβ.1, lt_trans hβ.2 (by norm_num)⟩).2]
      exact min_lt_of_right_lt (by norm_num [blockWitnessK]; linarith [hβ.2])
  have hb24 : beta24 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = 3 / 4 := by
    rw [beta24_def, hb24_set, csSup_Ioo (by norm_num)]
  have hbar : barBeta2 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus = 3 / 4 := by
    rw [barBeta2_def, hb22, hb24, min_self]
  exact ⟨hβ₀, hcirc, hτ, hθ, hcap, hunder, hbar, hwin⟩

/-! ### 2. Strict Threshold Bounds: `2 / 3 ≤ beta3 ≤ 37 / 50` -/

private lemma blockKZero_2_3_eq_top :
    blockKZero stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) = ⊤ := by
  have hblk := isStochCirculationBlock_stochWitnessMap.toCirculationBlock
  have hmap := hblk.toArbEquilibriaMap
  have hwin := stochWitnessMap_window_props
  have hp9 : pbcMap stochWitnessMap (2 / 3) 9 = 13 := by
    rw [pbcMap_apply, stochWitnessMap_le_10 (by norm_num)]; norm_num
  have hp13 : pbcMap stochWitnessMap (2 / 3) 13 = 9 := by
    rw [pbcMap_apply, stochWitnessMap_ge_12 (by norm_num)]; norm_num
  have hdc_bounds : ∀ k : ℕ,
      9 < blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) k ∧
      blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) k ≤ 10 ∧
      12 ≤ blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) k ∧
      blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) k < 13 := by
    intro k; induction k with
    | zero => rw [blockDSeq_zero, blockCSeq_zero]; norm_num [blockWitnessK]
    | succ k ih =>
      obtain ⟨hd_gt, hd_le, hc_ge, hc_lt⟩ := ih
      have hcore := blockDCSeq_core hblk (2 / 3) k
      have hK0c : pbcMap stochWitnessMap (2 / 3) (blockWitnessK 0) <
          blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) k := by
        rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; norm_num [blockWitnessK]; linarith
      have hds := blockDSeq_succ_spec hmap.continuous hcore.1 hK0c hcore.2.2.2.2.2.2.1
      have hd_next_gt : 9 < blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1) := by
        by_contra! hle
        have := hds.2.2.1 9 ⟨hle, hd_gt.le⟩
        linarith [hp9]
      have hd_next_le : blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1) ≤ 10 :=
        le_trans hds.2.1 hd_le
      have hcs := blockCSeq_succ_spec hmap.continuous
        (le_trans hcore.2.2.1 hcore.2.2.2.2.2.2.2.1)
      have hc_next_ge : 12 ≤ blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1) :=
        le_trans hc_ge hcs.1
      have hc_next_lt : blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1) < 13 := by
        by_contra! hge
        have := hcs.2.1 13 ⟨hc_lt.le, hge⟩
        linarith [hp13]
      exact ⟨hd_next_gt, hd_next_le, hc_next_ge, hc_next_lt⟩
  rw [blockKZero_apply]; by_contra hne
  have hne_set : ((Nat.cast : ℕ → ℕ∞) ''
      blockStopSet stochWitnessMap 0 blockWitnessK ⊤ (2 / 3)).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, sInf_empty] at hne
    exact hne rfl
  obtain ⟨_, k, hk_mem, _⟩ := hne_set
  have hlim := blockDCSeq_eq_of_mem_blockStopSet hblk hk_mem
  have hd_eq : blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 2) =
      blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1) :=
    (hlim (k + 2) (by omega)).1.trans (hlim (k + 1) le_rfl).1.symm
  have hc_eq : blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 2) =
      blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1) :=
    (hlim (k + 2) (by omega)).2.trans (hlim (k + 1) le_rfl).2.symm
  set D := blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1)
  set C := blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 1)
  obtain ⟨hD_gt, hD_le, hC_ge, hC_lt⟩ := hdc_bounds (k + 1)
  change 9 < D at hD_gt; change D ≤ 10 at hD_le
  change 12 ≤ C at hC_ge; change C < 13 at hC_lt
  have hcore1 := blockDCSeq_core hblk (2 / 3) (k + 1)
  have hK0C : pbcMap stochWitnessMap (2 / 3) (blockWitnessK 0) < C := by
    rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; norm_num [blockWitnessK]; linarith
  have hds1 := blockDSeq_succ_spec hmap.continuous hcore1.1 hK0C hcore1.2.2.2.2.2.2.1
  have hGD_eq : pbcMap stochWitnessMap (2 / 3) D = C := by
    rcases hds1.2.2.2 with ⟨hall, _⟩ | ⟨_, hval⟩
    · exact absurd (hall 9 ⟨by norm_num [blockWitnessK], hD_gt.le⟩) (by linarith [hp9])
    · change pbcMap stochWitnessMap (2 / 3)
        (blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 2)) = C at hval
      rwa [hd_eq] at hval
  have hcs1 := blockCSeq_succ_spec hmap.continuous
    (le_trans hds1.2.1 hcore1.2.2.2.2.2.2.2.1)
  have hGC_eq : pbcMap stochWitnessMap (2 / 3) C = D := by
    rcases hcs1.2.2 with ⟨hall, _⟩ | ⟨_, _, hval⟩
    · have h13_mem : (13 : ℝ) ∈ upperIco C (blockUpperCap stochWitnessMap 0 blockWitnessK ⊤) := by
        rw [← coe_blockUpperCapReal, hwin.2.2.2.2.1, upperIco_coe]
        exact ⟨hC_lt.le, by norm_num⟩
      have hle_13 := hall 13 h13_mem
      change blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 2) ≤
        pbcMap stochWitnessMap (2 / 3) 13 at hle_13
      rw [hd_eq] at hle_13
      linarith [hp13]
    · change pbcMap stochWitnessMap (2 / 3)
        (blockCSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 2)) =
        blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (2 / 3) (k + 2) at hval
      rwa [hc_eq, hd_eq] at hval
  have hGD_val : pbcMap stochWitnessMap (2 / 3) D = 40 - 3 * D := by
    rw [pbcMap_apply, stochWitnessMap_le_10 hD_le]
    split_ifs <;> linarith
  have hGC_val : pbcMap stochWitnessMap (2 / 3) C = 48 - 3 * C := by
    rw [pbcMap_apply, stochWitnessMap_ge_12 hC_ge]
    split_ifs <;> linarith
  linarith

private lemma mem_beta3Set_37_div_50 :
    (37 / 50 : ℝ) ∈ beta3Set stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus := by
  have hwin := stochWitnessMap_window_props
  rw [mem_beta3Set, hwin.2.2.2.2.2.1, hwin.2.2.2.2.2.2.1, hwin.2.2.1, hwin.2.2.2.1]
  refine ⟨by norm_num, Or.inr ?_⟩
  have h9 : (9 : ℝ) ∈ Set.Icc (blockWitnessK 0) (blockWitnessK 1) := by
    norm_num [blockWitnessK]
  have hp9 : (12 : ℝ) < pbcMap stochWitnessMap (37 / 50) 9 := by
    rw [pbcMap_apply, stochWitnessMap_le_10 (by norm_num)]; norm_num
  have h480_mem : (480 / 53 : ℝ) ∈ {x ∈ Set.Ioc (blockWitnessK 0) (blockWitnessK 1) |
      ∀ y ∈ Set.Icc x (blockWitnessK 1), pbcMap stochWitnessMap (37 / 50) y ≤
        blockWitnessK 3} := by
    refine ⟨by norm_num [blockWitnessK], fun y hy ↦ ?_⟩
    simp only [blockWitnessK] at hy; norm_num at hy
    rw [pbcMap_apply, stochWitnessMap_le_10 hy.2]
    split_ifs <;> try linarith [hy.1]
    norm_num [blockWitnessK, -stochWitnessMap_apply]; linarith [hy.1]
  have hd1_le : blockDSeq stochWitnessMap 0 blockWitnessK ⊤ (37 / 50) 1 ≤ 480 / 53 := by
    rw [blockDSeq_succ, blockDSeq_zero, blockCSeq_zero,
      show (2 * 0 + 1 : ℕ) = 1 by rfl, show (2 * 0 + 3 : ℕ) = 3 by rfl]
    split_ifs with hall
    · exfalso; have h12 := hall 9 h9
      rw [show blockWitnessK 3 = 12 by simp] at h12; linarith [hp9]
    · exact csInf_le ⟨0, fun x hx ↦ by norm_num [blockWitnessK] at hx; linarith [hx.1.1]⟩ h480_mem
  have hdLim_le : blockDLim stochWitnessMap 0 blockWitnessK ⊤ (37 / 50) ≤ 480 / 53 := by
    have hblk := isStochCirculationBlock_stochWitnessMap.toCirculationBlock
    have hbd := (blockDCSeq_monotone_and_tendsto hblk (37 / 50)).2.2.2.2.1
    rw [blockDLim_apply]
    exact le_trans (ciInf_le ⟨blockLowerKappa stochWitnessMap 0 blockWitnessK (37 / 50),
      by rintro _ ⟨k, rfl⟩; exact (hbd k).1⟩ 1) hd1_le
  have hinf_ge : (247 / 25 : ℝ) ≤ sInf (pbcMap stochWitnessMap (37 / 50) ''
      segIoo blockWitnessK (2 * (0 + 2)) ⊤ (2 * 1 + 1)) := by
    rw [segIoo_of_le_add_one (by omega), upperIoo_top]
    refine le_csInf (Set.nonempty_Ioi.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    have hx12 : 12 < x := by simpa [blockWitnessK] using hx
    have hlb := (stochWitnessMap_Ici_12_bounds (β := 37 / 50) (by norm_num)).1 x hx12.le
    refine le_trans ?_ hlb; norm_num
  linarith

/-! ### 3. General Sub-Threshold Selection and Joint Non-Vacuity Witness -/

/-- Whenever $\underline{\beta}_2 < \beta_3$ and `beta3Set` is nonempty, there exist admissible
parameters $(\alpha, \ell)$ satisfying `IsAdmissibleBlockNoiseControl` with baseline control
strictly below the deterministic-noise threshold ($\alpha < \beta_3$). -/
theorem exists_isAdmissibleBlockNoiseControl_lt_beta3 {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ}
    {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}
    (hne : (beta3Set g m r K Ktop Lminus Lplus).Nonempty)
    (hlt : underBeta2 g m r K Ktop Lminus Lplus < beta3 g m r K Ktop Lminus Lplus) :
    ∃ α ℓ : ℝ, IsAdmissibleBlockNoiseControl g m r K Ktop Lminus Lplus α ℓ ∧
      α < beta3 g m r K Ktop Lminus Lplus := by
  obtain ⟨_, _, hb3_lt⟩ := beta3_bounds_of_nonempty hne
  let u := underBeta2 g m r K Ktop Lminus Lplus
  let b₃ := beta3 g m r K Ktop Lminus Lplus
  let b₂ := barBeta2 g m r K Ktop Lminus Lplus
  let α := (u + 3 * b₃) / 4
  let ℓ := (b₃ - α + min (α - u) (b₂ - α)) / 2
  have hgap0 : 0 < b₃ - α := by dsimp [α, u, b₃]; linarith
  have hgap1 : b₃ - α < α - u := by dsimp [α, u, b₃]; linarith
  have hgap2 : b₃ - α < b₂ - α := by dsimp [α, b₂, b₃]; linarith
  have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; linarith [lt_min hgap1 hgap2]
  refine ⟨α, ℓ, isAdmissibleBlockNoiseControl_iff.mpr ⟨hℓ_pos,
    ⟨by dsimp [α, u, b₃]; linarith, by dsimp [α, u, b₃, b₂]; linarith⟩,
    ⟨by dsimp [ℓ]; linarith [lt_min hgap1 hgap2],
      by dsimp [ℓ]; linarith [lt_min hgap1 hgap2]⟩⟩,
    by dsimp [α, u, b₃]; linarith⟩

/-- Intended-domain active-noise joint non-vacuity witness for `\label{thm:stochmr}`:
simultaneously instantiates `IsStochCirculationBlock`, `HasBlockCirculation`,
`HasActiveBeta2Window`, exact thresholds $\underline{\beta}_2 = 3 / 5 < 2 / 3 \le \beta_3 \le
37 / 50 < 3 / 4 = \bar{\beta}_2$, `blockKZero ... (2 / 3) = ⊤`, `IsBoundedIIDNoise`,
`IsAdmissibleBlockNoiseControl` with $\alpha < \beta_3$, `IsStochPBCSolution`, and
probability-one convergence to an equilibrium in $\mathbb{K}$ on $(K_0, \infty)$. -/
theorem exists_blockStoch_activeNoise_witness :
    ∃ (g : ℝ → ℝ) (m r : ℕ) (K : ℕ → ℝ) (Lminus Lplus : ℕ → WithTop ℝ)
      (α ℓ x₀ : ℝ) (P : Measure (ℕ → ℝ)) (ξ x : ℕ → (ℕ → ℝ) → ℝ),
      IsStochCirculationBlock g m r K ⊤ Lminus Lplus ∧
      HasBlockCirculation g m r K ⊤ Lminus Lplus ∧
      HasActiveBeta2Window g m r K ⊤ Lminus Lplus ∧
      underBeta2 g m r K ⊤ Lminus Lplus = 3 / 5 ∧
      barBeta2 g m r K ⊤ Lminus Lplus = 3 / 4 ∧
      blockTau g m r K ⊤ Lminus Lplus = 0 ∧
      blockTheta g m r K ⊤ Lminus Lplus = 1 ∧
      blockKZero g m K ⊤ (2 / 3) = ⊤ ∧
      (37 / 50 : ℝ) ∈ beta3Set g m r K ⊤ Lminus Lplus ∧
      underBeta2 g m r K ⊤ Lminus Lplus < 2 / 3 ∧
      (2 / 3 : ℝ) ≤ beta3 g m r K ⊤ Lminus Lplus ∧
      beta3 g m r K ⊤ Lminus Lplus ≤ 37 / 50 ∧
      37 / 50 < barBeta2 g m r K ⊤ Lminus Lplus ∧
      IsBoundedIIDNoise P ξ ∧
      IsAdmissibleBlockNoiseControl g m r K ⊤ Lminus Lplus α ℓ ∧
      α < beta3 g m r K ⊤ Lminus Lplus ∧
      IsStochPBCSolution g α ℓ ξ x ∧
      (∀ ω, x 0 ω = x₀) ∧ x₀ ∈ Set.Ioi (K 0) ∧
      P {ω : (ℕ → ℝ) | ∃ j : ℕ, 0 < j ∧ j < 2 * (m + r) ∧
        Function.IsFixedPt g (K j) ∧ Tendsto (fun k ↦ x k ω) atTop (nhds (K j))} = 1 := by
  have hst := isStochCirculationBlock_stochWitnessMap
  have hwin := stochWitnessMap_window_props
  have hne : (beta3Set stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus).Nonempty := ⟨37 / 50, mem_beta3Set_37_div_50⟩
  have h23_le : (2 / 3 : ℝ) ≤ beta3 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus := by
    by_contra! hlt
    have hkfin := blockKZero_lt_top_of_gt_beta3 hst.toCirculationBlock hwin.2.1 hwin.2.2.2.2.2.2.2
      hne ⟨hlt, by norm_num⟩
    rw [blockKZero_2_3_eq_top] at hkfin
    exact lt_irrefl ⊤ hkfin
  have hb3_le : beta3 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus ≤ 37 / 50 := by
    rw [(beta3_bounds_of_nonempty hne).1]
    exact csInf_le ⟨underBeta2 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus, fun _ hβ ↦ (mem_beta3Set.mp hβ).1.1.le⟩
      mem_beta3Set_37_div_50
  have hlt_u : underBeta2 stochWitnessMap 0 2 blockWitnessK ⊤
      blockWitnessLminus blockWitnessLplus <
      beta3 stochWitnessMap 0 2 blockWitnessK ⊤ blockWitnessLminus blockWitnessLplus := by
    rw [hwin.2.2.2.2.2.1]; linarith
  obtain ⟨α, ℓ, hc, hα_lt⟩ := exists_isAdmissibleBlockNoiseControl_lt_beta3 hne hlt_u
  let xTraj := stochPBCTraj stochWitnessMap α ℓ clampedRademacherSeq 9
  have hxTraj := isStochPBCSolution_stochPBCTraj stochWitnessMap α ℓ clampedRademacherSeq 9
  have hx0 := stochPBCTraj_zero stochWitnessMap α ℓ clampedRademacherSeq 9
  exact ⟨stochWitnessMap, 0, 2, blockWitnessK, blockWitnessLminus, blockWitnessLplus, α, ℓ, 9,
    rademacherProductMeasure, clampedRademacherSeq, xTraj, hst, hwin.2.1,
    hwin.2.2.2.2.2.2.2, hwin.2.2.2.2.2.1, hwin.2.2.2.2.2.2.1, hwin.2.2.1, hwin.2.2.2.1,
    blockKZero_2_3_eq_top, mem_beta3Set_37_div_50, by rw [hwin.2.2.2.2.2.1]; norm_num,
    h23_le, hb3_le, by rw [hwin.2.2.2.2.2.2.1]; norm_num, isBoundedIIDNoise_clampedRademacherSeq,
    hc, hα_lt, hxTraj, hx0, by norm_num [blockWitnessK],
    hst.prob_tendsto_grid_eq_one_of_stochPBC_top hwin.2.1 hwin.2.2.2.2.2.2.2
      isBoundedIIDNoise_clampedRademacherSeq hc hxTraj hx0 (by norm_num [blockWitnessK])⟩

end Papers.arxiv_2208_08980
