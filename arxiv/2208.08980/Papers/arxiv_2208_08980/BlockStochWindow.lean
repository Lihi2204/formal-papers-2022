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

public import Papers.arxiv_2208_08980.BlockStochThresholds

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Circulation Window Invariance and Active-Noise Threshold Properties

Formalizes the extremizer-segment inclusions (`\label{rem:aux3}`), inner-trap forward invariance
(`\label{rem:cases}`), the $\beta_{21} = \beta_{23} = \beta_0$ criterion (`\label{rem:stoch}`),
and the `beta3` bounds together with passive-noise stability (`\label{rem:beta23}`) from
Appendix 6.3.4 of Elena Braverman and Alexandra Rodkina, *Stabilizing multiple equilibria and cycles
with noisy prediction-based control* (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.08980».blockLower_mem_Ioo_of_mem_beta2Window` and
  `Papers.«arxiv-2208.08980».blockUpper_mem_segIoo_of_mem_beta2Window`: extremizer-segment
  inclusions for $\underline{\kappa}, d_k, \hat{d}$ and conditional upper inclusions for
  $\bar{\kappa}, c_k, \hat{c}$ on $(\underline{\beta}_2, \bar{\beta}_2)$.
* `Papers.«arxiv-2208.08980».mapsTo_innerTrap_Ioo` and
  `Papers.«arxiv-2208.08980».mapsTo_innerTrap_Icc`: forward invariance of the inner trap
  $(K_{2\tau+1}, K_{2\theta+1})$ and outer-segment no-overshoot bounds.
* `Papers.«arxiv-2208.08980».beta21_eq_and_beta23_eq_blockBetaZero` and
  `Papers.«arxiv-2208.08980».beta21_eq_and_beta23_eq_blockBetaZero_of_m0_r2`: sufficient criteria
  for $\beta_{21} = \beta_{23} = \underline{\beta}_2 = \beta_0$ and `HasActiveBeta2Window`.
* `Papers.«arxiv-2208.08980».beta3_bounds_of_nonempty`,
  `Papers.«arxiv-2208.08980».blockKZero_lt_top_of_gt_beta3`, and
  `Papers.«arxiv-2208.08980».blockKZero_lt_top_of_underBeta2_eq_beta3`: `beta3` order bounds,
  finite stopping above `beta3`, and passive-noise stability when $\underline{\beta}_2 = \beta_3$.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{rem:aux3}` / `\eqref{eq:incl}` (lines 1495--1505):
    `blockLower_mem_Ioo_of_mem_beta2Window`, `blockUpper_mem_segIoo_of_mem_beta2Window`.
  * `\label{rem:cases}` (lines 1506--1510): `mapsTo_innerTrap_Ioo`, `mapsTo_innerTrap_Icc`.
  * `\label{rem:stoch}` (lines 1512--1518): `beta21_eq_and_beta23_eq_blockBetaZero`,
    `beta21_eq_and_beta23_eq_blockBetaZero_of_m0_r2`.
  * `\eqref{def:beta3mr}`, `\label{rem:beta23}` (lines 1520--1537): `beta3_bounds_of_nonempty`,
    `blockKZero_lt_top_of_gt_beta3`, `blockKZero_lt_top_of_underBeta2_eq_beta3`.
-/

public section

namespace Papers.arxiv_2208_08980

private lemma pbc_bddA {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddAbove (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddAbove

private lemma pbc_bddB {g : ℝ → ℝ} (hg : Continuous g) (β : ℝ) {a b : ℝ} :
    BddBelow (pbcMap g β '' Set.Icc a b) :=
  (isCompact_Icc.image (continuous_pbcMap hg β)).bddBelow

section WindowTheorems
variable {g : ℝ → ℝ} {m r : ℕ} {K : ℕ → ℝ} {Ktop : WithTop ℝ} {Lminus Lplus : ℕ → WithTop ℝ}

/-- Lower inclusion: for $\beta \in (\underline{\beta}_2, \bar{\beta}_2)$,
$\underline{\kappa}(\beta), \hat{d}(\beta)$, and $d_k(\beta)$ ($k \ge 1$) lie in
$(K_{2\tau}, K_{2\tau+1})$. -/
theorem blockLower_mem_Ioo_of_mem_beta2Window (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus) {β : ℝ}
    (hβ : β ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus)) :
    let τ := blockTau g m r K Ktop Lminus Lplus
    blockLowerKappa g m K β ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) ∧
    blockDLim g m K Ktop β ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) ∧
    ∀ k ≥ 1, blockDSeq g m K Ktop β k ∈ Set.Ioo (K (2 * τ)) (K (2 * τ + 1)) := by
  dsimp only; set τ := blockTau g m r K Ktop Lminus Lplus
  set θ := blockTheta g m r K Ktop Lminus Lplus
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, _⟩ := blockTheta_spec h hcirc
  have hrem := rem_beta1234_bounds h hcirc
  obtain ⟨_, hbar_lt1, hIoo_eq⟩ := hrem.2.2.2.2.2 hwin; have hβ_int := hIoo_eq ▸ hβ
  have hβ_21 : β ∈ beta21Set g m r K Ktop Lminus Lplus :=
    (beta21_bounds h hcirc).2.2.2 ▸ ⟨hβ_int.1.1, lt_trans hβ.2 hbar_lt1⟩
  have hsub_le : sSup (pbcMap g β '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) ≤
      sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1))) :=
    csSup_le_csSup (pbc_bddA hmap.continuous β)
      ((Set.nonempty_Icc.mpr (hmap.le_of_le (by omega) (by omega))).image _)
      (Set.image_mono fun _ hx ↦ ⟨le_trans (hmap.le_of_le (Nat.zero_le _) (by omega)) hx.1,
        le_trans hx.2 (hmap.le_of_le (by omega) (by omega))⟩)
  have hsup_gt : K (2 * m + 3) < sSup (pbcMap g β '' Set.Icc (K 0) (K (2 * m + 1))) :=
    lt_of_le_of_lt (hmap.le_of_le (by omega) (by omega)) (lt_of_lt_of_le
      ((hrem.1 (hasActiveBeta2Window_iff.mp hwin).2.1).2.2.2 β hβ_int.1).1 hsub_le)
  obtain ⟨hκL_mem, hκL_val⟩ := blockLowerKappa_spec h β
  have hκ_gt : K (2 * τ) < blockLowerKappa g m K β := by
    by_contra! hle
    have hdom := pbcMap_lt_blockLowerKappa_of_le_two_tau h hcirc (mem_beta21Set.mp hβ_21).1
      ⟨hκL_mem.1, hle⟩
    linarith [hdom.1, hdom.2, hκL_val, hsub_le]
  have hκ_lt : blockLowerKappa g m K β < K (2 * τ + 1) := by
    by_contra! hge
    have hle := le_csSup (pbc_bddA hmap.continuous β)
      (Set.mem_image_of_mem _ (⟨hge, hκL_mem.2⟩ :
        blockLowerKappa g m K β ∈ Set.Icc (K (2 * τ + 1)) (K (2 * m + 1))))
    linarith [hκL_val, hsup_gt, (mem_beta21Set.mp hβ_21).2.1]
  have hd1_lt : blockDSeq g m K Ktop β 1 < K (2 * τ + 1) := by
    have hcore0 := blockDCSeq_core h β 0
    have hK0c0 : pbcMap g β (K 0) < blockCSeq g m K Ktop β 0 := by
      rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega)), blockCSeq_zero]
      exact hmap.lt_of_lt (by omega) hlt3
    rcases (blockDSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
      hmap.continuous (k := 0) hcore0.1 hK0c0 hcore0.2.2.2.2.2.2.1).2.2.2 with
      ⟨hall, _⟩ | ⟨_, _⟩
    · rw [blockDSeq_zero, blockCSeq_zero] at hall; linarith [hall _ hκL_mem, hκL_val, hsup_gt]
    · by_contra! hge
      have hle := le_csSup (pbc_bddA hmap.continuous β)
        (Set.mem_image_of_mem _ (⟨hge, (blockDCSeq_core h β 1).2.1⟩ :
          blockDSeq g m K Ktop β 1 ∈ Set.Icc (K (2 * τ + 1)) (K (2 * m + 1))))
      rw [blockCSeq_zero] at *; linarith [(mem_beta21Set.mp hβ_21).2.1]
  obtain ⟨hd_anti, _, _, _, hbd, _, hdLim_mem, _⟩ := blockDCSeq_monotone_and_tendsto h β
  have hd_bdd : BddBelow (Set.range (blockDSeq g m K Ktop β)) :=
    ⟨blockLowerKappa g m K β, by rintro _ ⟨j, rfl⟩; exact (hbd j).1⟩
  exact ⟨⟨hκ_gt, hκ_lt⟩, ⟨lt_of_lt_of_le hκ_gt hdLim_mem.1,
    lt_of_le_of_lt (by rw [blockDLim_apply]; exact ciInf_le hd_bdd 1) hd1_lt⟩,
    fun k hk ↦ ⟨lt_of_lt_of_le hκ_gt (hbd k).1, lt_of_le_of_lt (hd_anti hk) hd1_lt⟩⟩

/-- Upper inclusion: for $\beta \in (\underline{\beta}_2, \bar{\beta}_2)$, whenever
$\inf_{[K_{2m+3}, u)} G(\beta, \cdot) < d_1(\beta)$ (in particular when $k_0(\beta) = \infty$),
$\bar{\kappa}(\beta), \hat{c}(\beta)$, and $c_k(\beta)$ ($k \ge 1$) lie in
`segIoo K (2 * (m + r)) Ktop (2 * blockTheta + 1)`. -/
theorem blockUpper_mem_segIoo_of_mem_beta2Window
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus) {β : ℝ}
    (hβ : β ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus)) :
    let θ := blockTheta g m r K Ktop Lminus Lplus
    (sInf (pbcMap g β '' upperIco (K (2 * m + 3)) (blockUpperCap g m K Ktop)) <
        blockDSeq g m K Ktop β 1 →
      blockUpperKappa g m K Ktop β ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) ∧
      blockCLim g m K Ktop β ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) ∧
      ∀ k ≥ 1, blockCSeq g m K Ktop β k ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1)) ∧
    (blockKZero g m K Ktop β = ⊤ →
      blockCLim g m K Ktop β ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1)) := by
  dsimp only; set θ := blockTheta g m r K Ktop Lminus Lplus
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, _⟩ := blockTheta_spec h hcirc
  obtain ⟨_, hbar_lt1, hIoo_eq⟩ := (rem_beta1234_bounds h hcirc).2.2.2.2.2 hwin
  have hβ_23 : β ∈ beta23Set g m r K Ktop Lminus Lplus :=
    (beta23_bounds h hcirc).2.2.2 ▸ ⟨(hIoo_eq ▸ hβ).2.1, lt_trans hβ.2 hbar_lt1⟩
  have hd1_Ioo := (blockLower_mem_Ioo_of_mem_beta2Window h hcirc hwin hβ).2.2 1 le_rfl
  have hlt_u := (coe_lt_blockUpperCap_iff h).2.mp (hcirc.coe_lt_blockUpperCap h)
  have hne_Ico : (upperIco (K (2 * m + 3)) (blockUpperCap g m K Ktop)).Nonempty := by
    rw [← coe_blockUpperCapReal, upperIco_coe]; exact Set.nonempty_Ico.mpr hlt_u
  have hbdd_Ico : BddBelow (pbcMap g β '' upperIco (K (2 * m + 3)) (blockUpperCap g m K Ktop)) :=
    (pbc_bddB hmap.continuous β (a := K (2 * m + 3))
      (b := blockUpperCapReal g m K Ktop)).mono (Set.image_mono fun x hx ↦ by
        rw [← coe_blockUpperCapReal, upperIco_coe] at hx; exact ⟨hx.1, hx.2.le⟩)
  have hmain : sInf (pbcMap g β '' upperIco (K (2 * m + 3)) (blockUpperCap g m K Ktop)) <
      blockDSeq g m K Ktop β 1 →
      blockUpperKappa g m K Ktop β ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) ∧
      blockCLim g m K Ktop β ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) ∧
      ∀ k ≥ 1, blockCSeq g m K Ktop β k ∈ segIoo K (2 * (m + r)) Ktop (2 * θ + 1) :=
    fun hinf_lt ↦ by
      obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hy₀_lt⟩ := exists_lt_of_csInf_lt (hne_Ico.image _) hinf_lt
      obtain ⟨hκU_mem, hκU_val⟩ := blockUpperKappa_spec h β
      rw [max_eq_right hlt_u.le] at hκU_mem
      have hy₀_Icc : y₀ ∈ Set.Icc (K (2 * m + 3))
          (max (K (2 * m + 3)) (blockUpperCapReal g m K Ktop)) := by
        rw [← coe_blockUpperCapReal, upperIco_coe] at hy₀
        exact ⟨hy₀.1, le_trans hy₀.2.le (le_max_right _ _)⟩
      have hκU_lt_d1 : pbcMap g β (blockUpperKappa g m K Ktop β) < blockDSeq g m K Ktop β 1 :=
        lt_of_le_of_lt (hκU_val ▸ csInf_le (pbc_bddB hmap.continuous β)
          (Set.mem_image_of_mem _ hy₀_Icc)) hy₀_lt
      have hκU_gt_θ : K (2 * θ + 1) < blockUpperKappa g m K Ktop β := by
        by_contra! hle
        have h1 := csInf_le (pbc_bddB hmap.continuous β)
          (Set.mem_image_of_mem _ (⟨hκU_mem.1, hle⟩ :
            blockUpperKappa g m K Ktop β ∈ Set.Icc (K (2 * m + 3)) (K (2 * θ + 1))))
        linarith [(mem_beta23Set.mp hβ_23).2.1, hd1_Ioo.2]
      have hκU_lt_eq : (blockUpperKappa g m K Ktop β : WithTop ℝ) <
          equilAt K (2 * (m + r)) Ktop (2 * θ + 2) := by
        rcases lt_or_ge (2 * θ + 2) (2 * (m + r)) with hθ2 | hθ2
        · rw [equilAt_of_lt hθ2, WithTop.coe_lt_coe]; by_contra! hge
          have hdom := (pbcMap_blockUpperKappa_lt_of_ge_two_theta h hcirc hθ2
            (mem_beta23Set.mp hβ_23).1 ⟨hge, hκU_mem.2⟩).2
          linarith [hκU_val ▸ csInf_le (pbc_bddB hmap.continuous β) (Set.mem_image_of_mem _
            (blockUpperKappa_spec h (blockBetaZero g m r K Ktop Lminus Lplus)).1)]
        · rw [equilAt_of_ge hθ2]
          have hle_Ktop : (blockUpperKappa g m K Ktop β : WithTop ℝ) ≤ Ktop :=
            le_trans (WithTop.coe_le_coe.mpr hκU_mem.2)
              (by rw [coe_blockUpperCapReal, blockUpperCap_apply]; exact min_le_right _ _)
          rcases lt_or_eq_of_le hle_Ktop with hlt_t | heq_t
          · exact hlt_t
          · rw [pbcMap_of_isFixedPt (hmap.map_of_Ktop_eq heq_t.symm)] at hκU_lt_d1
            exact absurd hκU_lt_d1 (not_lt_of_ge (le_trans hd1_Ioo.2.le
              (WithTop.coe_lt_coe.mp (heq_t.symm ▸ hmap.coe_lt_Ktop (by omega))).le))
      have hc1_gt : K (2 * θ + 1) < blockCSeq g m K Ktop β 1 := by
        have hcore0 := blockDCSeq_core h β 0
        rcases (blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β)
          hmap.continuous (k := 0) (le_trans hcore0.2.2.1 hcore0.2.2.2.2.2.2.2.1)).2.2 with
          ⟨hall, _⟩ | ⟨_, _, _⟩
        · rw [blockCSeq_zero] at hall; exact absurd hy₀_lt (not_lt_of_ge (hall y₀ hy₀))
        · by_contra! hle
          have h1 := csInf_le (pbc_bddB hmap.continuous β)
            (Set.mem_image_of_mem _ (⟨(blockDCSeq_core h β 1).2.2.2.1, hle⟩ :
              blockCSeq g m K Ktop β 1 ∈ Set.Icc (K (2 * m + 3)) (K (2 * θ + 1))))
          linarith [(mem_beta23Set.mp hβ_23).2.1, hd1_Ioo.2]
      obtain ⟨_, hc_mono, _, _, _, hbc, _, hcLim_mem⟩ := blockDCSeq_monotone_and_tendsto h β
      have hc_bdd : BddAbove (Set.range (blockCSeq g m K Ktop β)) :=
        ⟨blockUpperKappa g m K Ktop β, by rintro _ ⟨j, rfl⟩; exact (hbc j).2⟩
      exact ⟨mem_segIoo_iff.mpr ⟨hκU_gt_θ, hκU_lt_eq⟩,
        mem_segIoo_iff.mpr
          ⟨lt_of_lt_of_le hc1_gt (by rw [blockCLim_apply]; exact le_ciSup hc_bdd 1),
            lt_of_le_of_lt (WithTop.coe_le_coe.mpr hcLim_mem.2) hκU_lt_eq⟩,
        fun k hk ↦ mem_segIoo_iff.mpr ⟨lt_of_lt_of_le hc1_gt (hc_mono hk),
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hbc k).2) hκU_lt_eq⟩⟩
  refine ⟨hmain, fun htop ↦ (hmain ?_).2.1⟩
  have hact := (isPeriodicPt_two_of_blockKZero_eq_top h htop).1
  have hc2_lt_u : blockCSeq g m K Ktop β 2 < blockUpperCapReal g m K Ktop := by
    rcases (blockCSeq_succ_spec (m := m) (K := K) (Ktop := Ktop) (β := β) hmap.continuous (k := 1)
      (le_trans (blockDCSeq_core h β 1).2.2.1 (blockDCSeq_core h β 1).2.2.2.2.2.2.2.1)).2.2 with
      ⟨_, heq⟩ | ⟨_, hltu, _⟩
    · exact absurd heq (hact 1).2.1.ne'
    · exact hltu
  exact lt_of_le_of_lt (csInf_le hbdd_Ico ⟨_, by
    rw [← coe_blockUpperCapReal, upperIco_coe]
    exact ⟨(blockDCSeq_core h β 2).2.2.2.1, hc2_lt_u⟩, rfl⟩)
    (by rw [(hact 1).2.2.2]; exact (hact 1).1)

/-- Forward invariance of the open inner trap $(K_{2\tau+1}, K_{2\theta+1})$ for
$\gamma \in (\underline{\beta}_2, 1)$. -/
theorem mapsTo_innerTrap_Ioo (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) 1) :
    let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
    Set.MapsTo (pbcMap g γ) (Set.Ioo (K (2 * τ + 1)) (K (2 * θ + 1)))
      (Set.Ioo (K (2 * τ + 1)) (K (2 * θ + 1))) := by
  dsimp only; set τ := blockTau g m r K Ktop Lminus Lplus
  set θ := blockTheta g m r K Ktop Lminus Lplus
  have hmap := h.toArbEquilibriaMap; have hlt3 := h.two_m_add_three_lt
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, _⟩ := blockTheta_spec h hcirc
  have hγ_21 : γ ∈ beta21Set g m r K Ktop Lminus Lplus :=
    (beta21_bounds h hcirc).2.2.2 ▸
      ⟨lt_of_le_of_lt (le_max_left _ _) (underBeta2_def g m r K Ktop Lminus Lplus ▸ hγ.1), hγ.2⟩
  have hγ_23 : γ ∈ beta23Set g m r K Ktop Lminus Lplus :=
    (beta23_bounds h hcirc).2.2.2 ▸
      ⟨lt_of_le_of_lt (le_max_right _ _) (underBeta2_def g m r K Ktop Lminus Lplus ▸ hγ.1), hγ.2⟩
  have hγ_Ioo := (mem_beta21Set.mp hγ_21).1; have hγ_bL := h.blockBetaZero_eq ▸ hγ_Ioo
  intro x hx; rcases le_or_gt x (K (2 * m + 1)) with hx1 | hx1
  · refine ⟨?_, lt_of_le_of_lt (le_csSup (pbc_bddA hmap.continuous γ)
        (Set.mem_image_of_mem _ ⟨hx.1.le, hx1⟩))
      (lt_of_lt_of_le (mem_beta21Set.mp hγ_21).2.1 (hmap.le_of_le (by omega) (by omega)))⟩
    rcases eq_or_lt_of_le hx1 with rfl | hx1_lt
    · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; exact hx.1
    · have hτm : 2 * τ + 1 < 2 * m + 1 := by
        by_contra hge; exact lt_irrefl _ (lt_trans hx.1 (lt_of_lt_of_le hx1_lt
          (hmap.le_of_le (by omega) (by omega))))
      rcases eq_K_or_mem_segIoo_of_subrange hmap hτm (by omega)
        (by rw [equilAt_of_lt (by omega), upperIoo_coe]; exact ⟨hx.1, hx1_lt⟩) with
        ⟨q, hq1, _, rfl⟩ | ⟨q, hq1, _, hq_seg⟩
      · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; exact hmap.lt_of_lt hq1 (by omega)
      · rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · linarith [hx.1, mul_nonneg (sub_pos.mpr hγ.2).le
            (hmap.even_sub_nonneg (by omega) ⟨j, rfl⟩ hq_seg), pbcMap_sub_self g γ x]
        · exact lt_of_le_of_lt (hmap.le_of_le hq1 (by omega)) (mem_segIoo_iff.mp
            (step_segIoo_of_mem_iPlusSet h.toAdmissible
              (h.mem_iPlusSet_of_le (by omega)) hγ_bL hq_seg).2).1
  · rcases lt_or_ge x (K (2 * m + 3)) with hx3 | hx3
    · have hm := h.mapsTo_mid_Ioo hγ_Ioo ⟨hx1, hx3⟩
      exact ⟨lt_of_le_of_lt (hmap.le_of_le (by omega) (by omega)) hm.1,
        lt_of_lt_of_le hm.2 (hmap.le_of_le (by omega) (by omega))⟩
    · refine ⟨lt_of_lt_of_le (mem_beta23Set.mp hγ_23).2.1 (csInf_le (pbc_bddB hmap.continuous γ)
        (Set.mem_image_of_mem _ ⟨hx3, hx.2.le⟩)), ?_⟩
      rcases eq_or_lt_of_le hx3 with heq3 | hx3_gt
      · rw [← heq3, pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]; exact heq3 ▸ hx.2
      · have hmθ : 2 * m + 3 < 2 * θ + 1 := by
          by_contra hle; exact lt_irrefl _ (lt_trans hx3_gt (lt_of_lt_of_le hx.2
            (hmap.le_of_le (by omega) (by omega))))
        rcases eq_K_or_mem_segIoo_of_subrange hmap hmθ (by omega)
          (by rw [equilAt_of_lt (by omega), upperIoo_coe]; exact ⟨hx3_gt, hx.2⟩) with
          ⟨q, _, hq2, rfl⟩ | ⟨q, hq1, hq2, hq_seg⟩
        · rw [pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]
          exact hmap.lt_of_lt hq2 (by omega)
        · rcases Nat.even_or_odd q with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · rw [← two_mul] at hq1 hq2 hq_seg; rw [segIoo_of_add_one_lt (by omega)] at hq_seg
            exact lt_of_lt_of_le (step_Ioo_of_mem_iMinusSet h.toAdmissible
              (h.mem_iMinusSet_of_Ico (by omega) (by omega)) hγ_bL hq_seg).2.2
              (hmap.le_of_le (by omega) (by omega))
          · linarith [hx.2, mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hγ.2).le
              (hmap.odd_sub_nonpos (by omega) ⟨j, rfl⟩ hq_seg), pbcMap_sub_self g γ x]

/-- Forward invariance of $[K_{2\tau+1}, K_{2\theta+1}]$ and outer-segment overshoot bounds for
$\gamma \in (\underline{\beta}_2, 1)$. -/
theorem mapsTo_innerTrap_Icc (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) 1) :
    let τ := blockTau g m r K Ktop Lminus Lplus; let θ := blockTheta g m r K Ktop Lminus Lplus
    Set.MapsTo (pbcMap g γ) (Set.Icc (K (2 * τ + 1)) (K (2 * θ + 1)))
      (Set.Icc (K (2 * τ + 1)) (K (2 * θ + 1))) ∧
    (∀ x ∈ Set.Icc (K 0) (K (2 * τ + 1)),
      (pbcMap g γ x : WithTop ℝ) < equilAt K (2 * (m + r)) Ktop (2 * θ + 2)) ∧
    (∀ x ∈ upperIcc (K (2 * θ + 1)) (equilAt K (2 * (m + r)) Ktop (2 * θ + 2)),
      K (2 * τ) < pbcMap g γ x) := by
  dsimp only; set τ := blockTau g m r K Ktop Lminus Lplus
  set θ := blockTheta g m r K Ktop Lminus Lplus; have hmap := h.toArbEquilibriaMap
  obtain ⟨_, _⟩ := blockTau_spec h hcirc; obtain ⟨_, _, _⟩ := blockTheta_spec h hcirc
  have hγ_21 : γ ∈ beta21Set g m r K Ktop Lminus Lplus :=
    (beta21_bounds h hcirc).2.2.2 ▸
      ⟨lt_of_le_of_lt (le_max_left _ _) (underBeta2_def g m r K Ktop Lminus Lplus ▸ hγ.1), hγ.2⟩
  have hγ_23 : γ ∈ beta23Set g m r K Ktop Lminus Lplus :=
    (beta23_bounds h hcirc).2.2.2 ▸
      ⟨lt_of_le_of_lt (le_max_right _ _) (underBeta2_def g m r K Ktop Lminus Lplus ▸ hγ.1), hγ.2⟩
  obtain ⟨_, _, _, hR_eq⟩ := sInf_upperIcc_blockTheta_eq h hcirc
  have hcl := (isClosed_Icc.preimage (continuous_pbcMap hmap.continuous γ)).closure_subset_iff.mpr
    ((mapsTo_innerTrap_Ioo h hcirc hγ).mono_right Set.Ioo_subset_Icc_self)
  rw [closure_Ioo (hmap.lt_of_lt (by omega) (by omega) : K (2 * τ + 1) < K (2 * θ + 1)).ne] at hcl
  refine ⟨hcl, fun x hx ↦ ?_, fun x hx ↦ lt_of_lt_of_le (mem_beta23Set.mp hγ_23).2.2
    (csInf_le (hR_eq γ ⟨(mem_beta23Set.mp hγ_23).1.1.le, hγ.2.le⟩).1 ⟨x, hx, rfl⟩)⟩
  have hle_sup : pbcMap g γ x ≤ sSup (pbcMap g γ '' Set.Icc (K (2 * τ)) (K (2 * τ + 1))) := by
    rcases le_or_gt x (K (2 * τ)) with hxτ | hxτ
    · have hd := pbcMap_lt_blockLowerKappa_of_le_two_tau h hcirc (mem_beta21Set.mp hγ_21).1
        ⟨hx.1, hxτ⟩
      exact (lt_of_lt_of_le hd.1 hd.2).le
    · exact le_csSup (pbc_bddA hmap.continuous γ) (Set.mem_image_of_mem _ ⟨hxτ.le, hx.2⟩)
  exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle_sup) (mem_beta21Set.mp hγ_21).2.2

/-- Sufficient condition ensuring $\beta_{21} = \beta_{23} = \underline{\beta}_2 = \beta_0$ and
`HasActiveBeta2Window` when $\tau = m$ and $\theta = m + 1$. -/
theorem beta21_eq_and_beta23_eq_blockBetaZero (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hτ : blockTau g m r K Ktop Lminus Lplus = m)
    (hθ : blockTheta g m r K Ktop Lminus Lplus = m + 1)
    (hgL : ∀ x ∈ Set.Icc (K (2 * m)) (K (2 * m + 1)),
      (g x : WithTop ℝ) ≤ equilAt K (2 * (m + r)) Ktop (2 * m + 4))
    (hgR : ∀ x ∈ upperIcc (K (2 * m + 3)) (equilAt K (2 * (m + r)) Ktop (2 * m + 4)),
      K (2 * m) ≤ g x) :
    beta21 g m r K Ktop Lminus Lplus = blockBetaZero g m r K Ktop Lminus Lplus ∧
    beta23 g m r K Ktop Lminus Lplus = blockBetaZero g m r K Ktop Lminus Lplus ∧
    underBeta2 g m r K Ktop Lminus Lplus = blockBetaZero g m r K Ktop Lminus Lplus ∧
    HasActiveBeta2Window g m r K Ktop Lminus Lplus := by
  set β₀ := blockBetaZero g m r K Ktop Lminus Lplus; have hmap := h.toArbEquilibriaMap
  have hlt3 := h.two_m_add_three_lt; have hβ₀ := h.blockBetaZero_mem_Ioo
  obtain ⟨h21_ne, h21_ge, h21_lt, h21_eq⟩ := beta21_bounds h hcirc
  obtain ⟨h23_ne, h23_ge, h23_lt, h23_eq⟩ := beta23_bounds h hcirc
  have hidx4 : 2 * (m + 1) + 2 = 2 * m + 4 := by ring
  have hidx3 : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
  have hmid : ∀ {b : ℝ} {S : Set ℝ}, β₀ ≤ b → b < 1 → S = Set.Ioo b 1 →
      (∀ β ∈ Set.Ioo β₀ 1, β ∈ S) → b = β₀ := fun {b S} hge hb1 hS hmem ↦
    le_antisymm (not_lt.mp fun hgt ↦ by
      let β := (β₀ + b) / 2
      have h1 := hmem β ⟨by dsimp [β]; linarith, by dsimp [β]; linarith⟩
      rw [hS] at h1; linarith [h1.1, show β < b by dsimp [β]; linarith]) hge
  have hb21 : beta21 g m r K Ktop Lminus Lplus = β₀ :=
    hmid h21_ge h21_lt h21_eq fun β hβIoo ↦ mem_beta21Set.mpr ⟨hβIoo,
      by rw [hτ, Set.Icc_self, Set.image_singleton, csSup_singleton,
        pbcMap_of_isFixedPt (hmap.isFixedPt_K (by omega))]; exact hmap.lt_of_lt (by omega) hlt3,
      by rw [hτ, hθ, hidx4]; cases heq : equilAt K (2 * (m + r)) Ktop (2 * m + 4) with
        | top => exact WithTop.coe_lt_top _
        | coe b =>
          rw [WithTop.coe_lt_coe]; obtain ⟨_, _, hκU⟩ := blockTheta_spec h hcirc
          rw [hθ, mem_segIoo_iff, hidx3] at hκU
          have hKb : K (2 * m + 1) < b := lt_trans (hmap.lt_of_lt (by omega) hlt3)
            (lt_trans hκU.1 (WithTop.coe_lt_coe.mp (heq ▸ hκU.2)))
          have hβ0 : 0 < β := lt_trans hβ₀.1 hβIoo.1; have h1β : 0 < 1 - β := sub_pos.mpr hβIoo.2
          refine lt_of_le_of_lt (csSup_le ((Set.nonempty_Icc.mpr (hmap.le_of_le (by omega)
            (by omega))).image _) fun _ ⟨x, hx, he⟩ ↦ ?_)
            (show (1 - β) * b + β * K (2 * m + 1) < b by nlinarith)
          rw [← he, pbcMap_apply]; have := WithTop.coe_le_coe.mp (heq ▸ hgL x hx)
          nlinarith [hx.2]⟩
  have hb23 : beta23 g m r K Ktop Lminus Lplus = β₀ :=
    hmid h23_ge h23_lt h23_eq fun β hβIoo ↦ mem_beta23Set.mpr ⟨hβIoo,
      by rw [hτ, hθ, hidx3, Set.Icc_self, Set.image_singleton, csInf_singleton,
        pbcMap_of_isFixedPt (hmap.isFixedPt_K hlt3)]; exact hmap.lt_of_lt (by omega) hlt3,
      by have hne_up : (upperIcc (K (2 * blockTheta g m r K Ktop Lminus Lplus + 1))
            (equilAt K (2 * (m + r)) Ktop
              (2 * blockTheta g m r K Ktop Lminus Lplus + 2))).Nonempty :=
          ⟨_, mem_upperIcc.mpr ⟨le_rfl, (lt_trans (WithTop.coe_lt_coe.mpr
            (mem_segIoo_iff.mp (blockTheta_spec h hcirc).2.2).1)
            (mem_segIoo_iff.mp (blockTheta_spec h hcirc).2.2).2).le⟩⟩
         have hβ0 : 0 < β := lt_trans hβ₀.1 hβIoo.1; have h1β : 0 < 1 - β := sub_pos.mpr hβIoo.2
         refine lt_of_lt_of_le (b := (1 - β) * K (2 * m) + β * K (2 * m + 3))
           (by rw [hτ]; nlinarith [hmap.lt_of_lt (by omega : 2 * m < 2 * m + 3) hlt3])
           (le_csInf (hne_up.image _) fun _ ⟨x, hx, he⟩ ↦ ?_)
         have hx' : x ∈ upperIcc (K (2 * m + 3)) (equilAt K (2 * (m + r)) Ktop (2 * m + 4)) := by
           rwa [hθ, hidx3, hidx4] at hx
         rw [← he, pbcMap_apply]; nlinarith [hgR x hx', (mem_upperIcc.mp hx').1]⟩
  have hunder : underBeta2 g m r K Ktop Lminus Lplus = β₀ := by
    rw [underBeta2_def, hb21, hb23, max_self]
  have hpick : ∀ {f : ℝ → ℝ}, Continuous f → f β₀ < 0 → ∃ γ ∈ Set.Ioo β₀ 1, f γ < 0 :=
    fun hf h0 ↦ by
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hf continuous_const) β₀ h0
      let t := min (δ / 2) ((1 - β₀) / 2)
      have hp : 0 < t := lt_min (by linarith) (by linarith [hβ₀.2])
      exact ⟨β₀ + t, ⟨by linarith, by linarith [min_le_right (δ / 2) ((1 - β₀) / 2)]⟩,
        hball (by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hp]
                  exact lt_of_le_of_lt (min_le_left _ _) (by linarith))⟩
  obtain ⟨γL, hγL_Ioo, hγL⟩ := hpick (f := fun β ↦ K (2 * m + 3) -
    pbcMap g β (blockLowerKappa g m K β₀)) (by simp only [pbcMap_apply]; fun_prop)
    (sub_neg.mpr (hasBlockCirculation_iff.mp hcirc).1)
  have hne22 : (beta22Set g m r K Ktop Lminus Lplus).Nonempty := ⟨γL, mem_beta22Set.mpr
    ⟨hb21.symm ▸ hγL_Ioo, by
      rw [hθ, hidx3, hτ]; refine lt_of_lt_of_le (sub_neg.mp hγL) (le_csSup
        (pbc_bddA hmap.continuous γL) (Set.mem_image_of_mem _
          ⟨(hτ ▸ (blockTau_spec h hcirc).2).1.le, (hτ ▸ (blockTau_spec h hcirc).2).2.le⟩))⟩⟩
  obtain ⟨γU, hγU_Ioo, hγU⟩ := hpick (f := fun β ↦ pbcMap g β (blockUpperKappa g m K Ktop β₀) -
    K (2 * m + 1)) (by simp only [pbcMap_apply]; fun_prop)
    (sub_neg.mpr (hasBlockCirculation_iff.mp hcirc).2)
  obtain ⟨_, _, _, hR_eq⟩ := sInf_upperIcc_blockTheta_eq h hcirc
  have hκU_seg := mem_segIoo_iff.mp (blockTheta_spec h hcirc).2.2
  have hne24 : (beta24Set g m r K Ktop Lminus Lplus).Nonempty := ⟨γU, mem_beta24Set.mpr
    ⟨hb23.symm ▸ hγU_Ioo, by
      rw [hτ]; exact lt_of_le_of_lt (csInf_le (hR_eq γU ⟨hγU_Ioo.1.le, hγU_Ioo.2.le⟩).1
        ⟨_, mem_upperIcc.mpr ⟨hκU_seg.1.le, hκU_seg.2.le⟩, rfl⟩) (sub_neg.mp hγU)⟩⟩
  have hrem := rem_beta1234_bounds h hcirc
  exact ⟨hb21, hb23, hunder, hasActiveBeta2Window_iff.mpr ⟨h21_ne, hne22, h23_ne, hne24, by
    rw [hunder, barBeta2_def]
    exact lt_min (hb21 ▸ (hrem.1 hne22).1) (hb23 ▸ (hrem.2.1 hne24).1)⟩⟩

/-- Unconditional criterion for $\beta_{21} = \beta_{23} = \underline{\beta}_2 = \beta_0$ and
`HasActiveBeta2Window` in the base case $m = 0, r = 2$, where $\tau = 0$ and $\theta = 1$ follow
automatically from `blockTau_spec` and `blockTheta_spec`. -/
theorem beta21_eq_and_beta23_eq_blockBetaZero_of_m0_r2
    (h : IsCirculationBlock g 0 2 K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g 0 2 K Ktop Lminus Lplus)
    (hgL : ∀ x ∈ Set.Icc (K 0) (K 1), (g x : WithTop ℝ) ≤ equilAt K 4 Ktop 4)
    (hgR : ∀ x ∈ upperIcc (K 3) (equilAt K 4 Ktop 4), K 0 ≤ g x) :
    beta21 g 0 2 K Ktop Lminus Lplus = blockBetaZero g 0 2 K Ktop Lminus Lplus ∧
    beta23 g 0 2 K Ktop Lminus Lplus = blockBetaZero g 0 2 K Ktop Lminus Lplus ∧
    underBeta2 g 0 2 K Ktop Lminus Lplus = blockBetaZero g 0 2 K Ktop Lminus Lplus ∧
    HasActiveBeta2Window g 0 2 K Ktop Lminus Lplus := by
  have hτ : blockTau g 0 2 K Ktop Lminus Lplus = 0 :=
    Nat.eq_zero_of_le_zero (blockTau_spec h hcirc).1
  have hθ : blockTheta g 0 2 K Ktop Lminus Lplus = 1 := by
    have := blockTheta_spec h hcirc; omega
  exact beta21_eq_and_beta23_eq_blockBetaZero h hcirc hτ hθ hgL hgR

/-- Bounds $\underline{\beta}_2 \le \beta_3 < \bar{\beta}_2$ whenever `beta3Set` is nonempty. -/
theorem beta3_bounds_of_nonempty (hne : (beta3Set g m r K Ktop Lminus Lplus).Nonempty) :
    beta3 g m r K Ktop Lminus Lplus = sInf (beta3Set g m r K Ktop Lminus Lplus) ∧
    underBeta2 g m r K Ktop Lminus Lplus ≤ beta3 g m r K Ktop Lminus Lplus ∧
    beta3 g m r K Ktop Lminus Lplus < barBeta2 g m r K Ktop Lminus Lplus := by
  classical
  have heq : beta3 g m r K Ktop Lminus Lplus = sInf (beta3Set g m r K Ktop Lminus Lplus) := by
    rw [beta3_def, ite_eq_left_iff.mpr fun hn ↦ absurd hne hn]
  obtain ⟨γ, hγ⟩ := hne
  exact ⟨heq, heq ▸ le_csInf ⟨γ, hγ⟩ fun _ hβ ↦ (mem_beta3Set.mp hβ).1.1.le, heq ▸ lt_of_le_of_lt
    (csInf_le ⟨underBeta2 g m r K Ktop Lminus Lplus, fun _ hβ ↦ (mem_beta3Set.mp hβ).1.1.le⟩ hγ)
    (mem_beta3Set.mp hγ).1.2⟩

/-- Finite stopping $k_0(\beta) < \top$ for every $\beta \in (\beta_3, 1)$ when `beta3Set` is
nonempty. -/
theorem blockKZero_lt_top_of_gt_beta3 (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (hne : (beta3Set g m r K Ktop Lminus Lplus).Nonempty) {β : ℝ}
    (hβ : β ∈ Set.Ioo (beta3 g m r K Ktop Lminus Lplus) 1) :
    blockKZero g m K Ktop β < ⊤ := by
  obtain ⟨γ, hγ_mem, hγ_lt⟩ := exists_lt_of_csInf_lt hne ((beta3_bounds_of_nonempty hne).1 ▸ hβ.1)
  have hγ_fin : blockKZero g m K Ktop γ < ⊤ := by
    by_contra hnot; have htop : blockKZero g m K Ktop γ = ⊤ := top_unique (not_lt.mp hnot)
    obtain ⟨_, hGd, hGc, _, _, _⟩ := isPeriodicPt_two_of_blockKZero_eq_top h htop
    obtain ⟨hγ_Ioo, hdisj⟩ := mem_beta3Set.mp hγ_mem
    have hd_Ioo := (blockLower_mem_Ioo_of_mem_beta2Window h hcirc hwin hγ_Ioo).2.1
    have hc_seg := (blockUpper_mem_segIoo_of_mem_beta2Window h hcirc hwin hγ_Ioo).2 htop
    obtain ⟨_, _, _, hR_eq⟩ := sInf_upperIcc_blockTheta_eq h hcirc
    obtain ⟨hβ0_le, hbar_lt1, _⟩ := (rem_beta1234_bounds h hcirc).2.2.2.2.2 hwin
    rcases hdisj with hsup_lt | hinf_gt
    · have hbdd_oo := (pbc_bddA h.toArbEquilibriaMap.continuous γ
        (a := K (2 * blockTau g m r K Ktop Lminus Lplus))
        (b := K (2 * blockTau g m r K Ktop Lminus Lplus + 1))).mono
        (Set.image_mono Set.Ioo_subset_Icc_self)
      linarith [le_csSup hbdd_oo ⟨_, hd_Ioo, rfl⟩]
    · have hbdd_seg := (hR_eq γ ⟨le_trans hβ0_le hγ_Ioo.1.le,
        (lt_trans hγ_Ioo.2 hbar_lt1).le⟩).1.mono (Set.image_mono fun _ hz ↦
          mem_upperIcc.mpr ⟨(mem_segIoo_iff.mp hz).1.le, (mem_segIoo_iff.mp hz).2.le⟩)
      linarith [csInf_le hbdd_seg ⟨_, hc_seg, rfl⟩]
  exact blockStop_implies_all_gt_kZero_lt_top h hγ_fin β ⟨hγ_lt, hβ.2⟩

/-- Passive-noise stability when $\underline{\beta}_2 = \beta_3$. -/
theorem blockKZero_lt_top_of_underBeta2_eq_beta3
    (h : IsCirculationBlock g m r K Ktop Lminus Lplus)
    (hcirc : HasBlockCirculation g m r K Ktop Lminus Lplus)
    (hwin : HasActiveBeta2Window g m r K Ktop Lminus Lplus)
    (heq : underBeta2 g m r K Ktop Lminus Lplus = beta3 g m r K Ktop Lminus Lplus) :
    (beta3Set g m r K Ktop Lminus Lplus).Nonempty ∧
    ∀ α ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus) (barBeta2 g m r K Ktop Lminus Lplus),
      ∀ ℓ : ℝ, 0 ≤ ℓ →
        ℓ < min (barBeta2 g m r K Ktop Lminus Lplus - α)
          (α - underBeta2 g m r K Ktop Lminus Lplus) →
        ∀ γ ∈ Set.Icc (α - ℓ) (α + ℓ),
          γ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
            (barBeta2 g m r K Ktop Lminus Lplus) ∧ blockKZero g m K Ktop γ < ⊤ := by
  classical
  have hne : (beta3Set g m r K Ktop Lminus Lplus).Nonempty := by
    by_contra hemp; rw [beta3_def, ite_eq_right_iff.mpr fun hn ↦ absurd hn hemp] at heq
    exact (hasActiveBeta2Window_iff.mp hwin).2.2.2.2.ne heq
  obtain ⟨_, hbar_lt1, _⟩ := (rem_beta1234_bounds h hcirc).2.2.2.2.2 hwin
  refine ⟨hne, fun α _ ℓ _ hℓ γ hγ ↦ ?_⟩
  have hγ_win : γ ∈ Set.Ioo (underBeta2 g m r K Ktop Lminus Lplus)
      (barBeta2 g m r K Ktop Lminus Lplus) :=
    ⟨by linarith [lt_min_iff.mp hℓ, hγ.1], by linarith [lt_min_iff.mp hℓ, hγ.2]⟩
  exact ⟨hγ_win, blockKZero_lt_top_of_gt_beta3 h hcirc hwin hne
    ⟨heq ▸ hγ_win.1, lt_trans hγ_win.2 hbar_lt1⟩⟩

end WindowTheorems

end Papers.arxiv_2208_08980
