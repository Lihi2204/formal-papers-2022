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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2208_08980.FourEquilibriaDet

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Deterministic Stabilization Above $\underline{\alpha}$ and Threshold $\underline{\alpha}_1$

Global deterministic stabilization above $\underline{\alpha}$ (`\label{thm:detcd}`), the
derivative-based upper estimate $\underline{\alpha} \le \underline{\alpha}_1$ (`\label{rem:exG}`,
`\label{subsec:exG}`, `\eqref{def:alpha1}`), and the Erratum 2 counterexample (`erratum2Map`) from
Section 2.3 and Appendices 6.1--6.2 of Braverman and Rodkina (`arXiv:2208.08980v1`,
`2_DCDS-B_201105_for_arXiv.tex`), proved under standard Lean axioms.

## Source correspondence
* `\label{thm:detcd}` (lines 450--454, 1128--1130): `tendsto_K₁_or_K₃_or_hit_K₂_of_gt_underAlpha`,
  `tendsto_isFixedPt_of_gt_underAlpha`, `tendsto_isFixedPt_of_gt_underAlpha_top`,
  `tendsto_K₁_or_K₃_of_gt_underAlpha`.
* `\label{rem:exG}`, `\label{subsec:exG}`, `\eqref{def:alpha1}` (lines 456--459, 1169--1245):
  `underAlphaOne`, `div_mul_sub_one_lt_div`, `one_sub_mul_sub_pos_of_lt_div`,
  `mul_one_sub_mul_sub_lt_one`, `underAlpha_le_underAlphaOne`,
  `tendsto_isFixedPt_of_gt_underAlphaOne`.

## Formalization notes

* **Lemma 2.7 (lines 395--413)**: `erratum2Map` exhibits an interior
  plateau point $x \in (d_1(\beta), K_1 - \delta)$ at $\beta = 2/3$ with $1 < k_0(\beta)$ where
  $G(\beta, x) = c_0(\beta)$, and controls $\beta_2 = 98/100 < \beta_1 = 99/100$ with
  $\hat{d}(\beta_1) = K_1 - \delta$, $\hat{c}(\beta_1) = K_3 + \delta$,
  $d_1(\beta_1) = d_1(\beta_2)$, and $c_1(\beta_1) = c_1(\beta_2)$.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Stopping Characterization and Global Stabilization Above $\underline{\alpha}$ -/

namespace IsFourEquilibriaMap

section GlobalStabilization

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Every `IsFourEquilibriaMap` with parameter $\delta \ge 0$ also holds at $\delta = 0$. -/
theorem to_delta_zero (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L 0 := by
  rw [isFourEquilibriaMap_iff]
  refine ⟨h.continuous, h.mapsTo, ⟨h.lt_K₁, h.lt_K₂, h.lt_K₃, h.coe_lt_K₄⟩,
    ⟨h.map_K₀, h.map_K₁, h.map_K₂, h.map_K₃⟩, fun x hx ↦ h.K₀_lt_map hx,
    ⟨fun x hx ↦ h.sub_pos_Ioo_K₀_K₁ hx, fun x hx ↦ h.sub_neg_Ioo_K₁_K₂ hx,
      fun x hx ↦ h.sub_pos_Ioo_K₂_K₃ hx, fun x hx ↦ h.sub_neg_upperIoo_K₃_K₄ hx⟩,
    h.one_lt_L, ⟨le_rfl, sub_pos.mpr h.lt_K₁, sub_pos.mpr h.lt_K₂, sub_pos.mpr h.lt_K₃,
      by simpa using h.coe_lt_K₄⟩,
    ⟨fun x hx ↦ h.abs_map_sub_K₁_le ⟨by linarith [hx.1, h.delta_nonneg], hx.2⟩,
      fun x hx ↦ h.abs_K₃_sub_map_le ⟨hx.1, by linarith [hx.2, h.delta_nonneg]⟩⟩⟩

/-- Every control $\alpha \in (\underline{\alpha}, 1)$ satisfies $k_0(\alpha) < \top$. -/
theorem kZero_lt_top_of_gt_underAlpha (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {α : ℝ}
    (hα : α ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1) : kZero g K₀ K₁ K₃ δ α < ⊤ := by
  obtain ⟨β, hβ_mem, hβ_lt⟩ :=
    exists_lt_of_csInf_lt h.nonempty_underAlphaSet (underAlpha_def g K₀ K₁ K₂ K₃ L δ ▸ hα.1)
  exact h.kZero_lt_top_of_lt (mem_underAlphaSet_iff.mp hβ_mem).1 ⟨hβ_lt, hα.2⟩
    (h.kZero_lt_top_of_mem_underAlphaSet hβ_mem)

/-- Finite stopping $k_0(\beta) < \top$ yields trapping into $[d_m(\beta), c_m(\beta)]$. -/
theorem exists_cSeq_ge_or_dSeq_le_of_kZero_lt_top (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hfin : kZero g K₀ K₁ K₃ δ β < ⊤) :
    ∃ m : ℕ, (∀ y ∈ Set.Icc K₀ (K₁ - δ), pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β m) ∨
      (K₃ + δ < gMax g K₀ K₁ δ ∧
        ∀ y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ), dSeq g K₀ K₁ K₃ δ β m ≤ pbcMap g β y) := by
  have hβ_Icc : β ∈ Set.Icc (0 : ℝ) 1 := ⟨(lt_trans h.alphaZero_pos hβ.1).le, hβ.2.le⟩
  rcases le_or_gt (gMax g K₀ K₁ δ) (K₃ + δ) with hgm | hgm
  · exact ⟨0, Or.inl fun y hy ↦
      cSeq_zero g K₀ K₁ K₃ δ β ▸ le_trans (h.pbcMap_le_gMax hβ_Icc hy) hgm⟩
  · have hclose : ∀ m : ℕ,
        (∀ y ∈ Set.Ico (K₃ + δ) (gMax g K₀ K₁ δ), dSeq g K₀ K₁ K₃ δ β m ≤ pbcMap g β y) →
        ∀ y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ), dSeq g K₀ K₁ K₃ δ β m ≤ pbcMap g β y :=
      fun m hall ↦ closure_Ico hgm.ne ▸ (isClosed_le continuous_const
        (continuous_pbcMap h.continuous β)).closure_subset_iff.mpr fun y hy ↦ hall y hy
    obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
    by_cases hd1 : dSeq g K₀ K₁ K₃ δ β 1 = dSeq g K₀ K₁ K₃ δ β 0
    · exact ⟨0, Or.inl (by simpa using (h.dSeq_succ_eq_self_iff_of_lt (k := 0)
        (by rw [dSeq_zero]; linarith [h.delta_lt_sub_K₁_K₀]) (by simpa using hd0)).mp hd1)⟩
    · have hd1_lt : dSeq g K₀ K₁ K₃ δ β 1 < K₁ - δ :=
        lt_of_le_of_ne (by simpa using h.antitone_dSeq hβ (Nat.le_succ 0)) (by simpa using hd1)
      by_cases hc1 : cSeq g K₀ K₁ K₃ δ β 1 = cSeq g K₀ K₁ K₃ δ β 0
      · exact ⟨1, Or.inr ⟨hgm, hclose 1 (by simpa using (h.cSeq_succ_eq_self_iff_of_gt (k := 0)
          (by rw [cSeq_zero]; exact lt_trans hd1_lt hc0)).mp hc1)⟩⟩
      · have hc1_gt : K₃ + δ < cSeq g K₀ K₁ K₃ δ β 1 :=
          lt_of_le_of_ne (by simpa using h.monotone_cSeq hβ (Nat.le_succ 0))
            (by simpa [eq_comm] using hc1)
        obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
        obtain ⟨hk₀_ge, hstop_disj⟩ := mem_stopSet_iff.mp
          (h.dcSeq_eq_dLim_cLim_of_kZero_eq_coe hβ hk₀.symm).1
        have hprev : dSeq g K₀ K₁ K₃ δ β k₀ < dSeq g K₀ K₁ K₃ δ β (k₀ - 1) ∧
            cSeq g K₀ K₁ K₃ δ β (k₀ - 1) < cSeq g K₀ K₁ K₃ δ β k₀ := by
          rcases eq_or_lt_of_le hk₀_ge with rfl | _
          · simpa using ⟨hd1_lt, hc1_gt⟩
          · have hnot : k₀ - 1 ∉ stopSet g K₀ K₁ K₃ δ β := fun hmem ↦ by
              have hle : kZero g K₀ K₁ K₃ δ β ≤ ((k₀ - 1 : ℕ) : ℕ∞) := by
                rw [kZero_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hmem)
              rw [← hk₀] at hle; have := Nat.cast_le.mp hle; omega
            rw [mem_stopSet_iff] at hnot; push Not at hnot
            obtain ⟨hd_ne, hc_ne⟩ := hnot (by omega); rw [Nat.sub_add_cancel hk₀_ge] at hd_ne hc_ne
            exact ⟨lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.sub_le k₀ 1)) (Ne.symm hd_ne),
              lt_of_le_of_ne (h.monotone_cSeq hβ (Nat.sub_le k₀ 1)) hc_ne⟩
        by_cases hd_eq : dSeq g K₀ K₁ K₃ δ β k₀ = dSeq g K₀ K₁ K₃ δ β (k₀ + 1)
        · refine ⟨k₀, Or.inl fun y hy ↦ ?_⟩
          have hGd : pbcMap g β (dSeq g K₀ K₁ K₃ δ β k₀) = cSeq g K₀ K₁ K₃ δ β (k₀ - 1) := by
            have h1 := h.pbcMap_dSeq_succ_eq hβ (k := k₀ - 1)
            rw [Nat.sub_add_cancel hk₀_ge] at h1; exact h1 hprev.1
          have hall := (h.dSeq_succ_eq_self_iff_of_lt (h.dSeq_mem_Ioc hβ k₀).1
            (hGd ▸ hprev.2)).mp hd_eq.symm
          exact (le_or_gt y (dSeq g K₀ K₁ K₃ δ β k₀)).elim (fun hle ↦ hall y ⟨hy.1, hle⟩) fun hgt ↦
            le_trans (h.pbcMap_le_cSeq_pred hβ hk₀_ge ⟨hgt.le, hy.2⟩)
              (h.monotone_cSeq hβ (Nat.sub_le k₀ 1))
        · refine ⟨k₀ + 1, Or.inr ⟨hgm, hclose (k₀ + 1) fun y hy ↦ ?_⟩⟩
          have hd_lt : dSeq g K₀ K₁ K₃ δ β (k₀ + 1) < dSeq g K₀ K₁ K₃ δ β k₀ :=
            lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.le_succ k₀)) (Ne.symm hd_eq)
          have hGc : pbcMap g β (cSeq g K₀ K₁ K₃ δ β k₀) = dSeq g K₀ K₁ K₃ δ β k₀ := by
            have h1 := h.pbcMap_cSeq_succ_eq hβ (k := k₀ - 1)
            rw [Nat.sub_add_cancel hk₀_ge] at h1; exact (h1 hprev.2).2
          have hall := (h.cSeq_succ_eq_self_iff_of_gt (hGc ▸ hd_lt)).mp
            (hstop_disj.resolve_left hd_eq).symm
          exact (le_or_gt y (cSeq g K₀ K₁ K₃ δ β k₀)).elim
            (fun hle ↦ le_trans hd_lt.le (h.dSeq_le_pbcMap hβ k₀ ⟨hy.1, hle⟩))
            fun hgt ↦ hall y ⟨hgt.le, hy.2⟩

private def stopStagePred (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) (n : ℕ) : Prop :=
  if n % 2 = 0 then ∀ y ∈ Set.Icc K₀ (K₁ - δ), pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β (n / 2)
  else ∀ y ∈ Set.Ico (K₃ + δ) (gMax g K₀ K₁ δ), dSeq g K₀ K₁ K₃ δ β (n / 2 + 1) ≤ pbcMap g β y

private lemma active_of_forall_not_stopStagePred (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {n : ℕ}
    (hnot : ∀ m < n, ¬ stopStagePred g K₀ K₁ K₃ δ β m) :
    (∀ j : ℕ, 2 * j < n → dSeq g K₀ K₁ K₃ δ β (j + 1) < dSeq g K₀ K₁ K₃ δ β j) ∧
      (∀ j : ℕ, 2 * j + 1 < n → cSeq g K₀ K₁ K₃ δ β j < cSeq g K₀ K₁ K₃ δ β (j + 1)) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  have hmain : ∀ j : ℕ, (2 * j < n → dSeq g K₀ K₁ K₃ δ β (j + 1) < dSeq g K₀ K₁ K₃ δ β j) ∧
      (2 * j + 1 < n → cSeq g K₀ K₁ K₃ δ β j < cSeq g K₀ K₁ K₃ δ β (j + 1)) := fun j ↦ by
    induction j with
    | zero =>
      have hd1 : 0 < n → dSeq g K₀ K₁ K₃ δ β 1 < dSeq g K₀ K₁ K₃ δ β 0 := fun h0 ↦
        lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.le_succ 0)) fun heq ↦ hnot 0 h0
          (by dsimp [stopStagePred]; simpa using (h.dSeq_succ_eq_self_iff_of_lt (k := 0)
            (by rw [dSeq_zero]; linarith [h.delta_lt_sub_K₁_K₀]) (by simpa using hd0)).mp heq)
      exact ⟨hd1, fun h1 ↦ lt_of_le_of_ne (h.monotone_cSeq hβ (Nat.le_succ 0)) fun heq ↦
        hnot 1 h1 (by dsimp [stopStagePred]; simpa using (h.cSeq_succ_eq_self_iff_of_gt (k := 0)
          (lt_trans (by simpa using hd1 (by omega)) (by simpa using hc0))).mp heq.symm)⟩
    | succ j ih =>
      have hd_cur : 2 * (j + 1) < n →
          dSeq g K₀ K₁ K₃ δ β (j + 2) < dSeq g K₀ K₁ K₃ δ β (j + 1) := fun hlt ↦ by
        refine lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.le_succ (j + 1))) fun heq ↦
          hnot (2 * (j + 1)) hlt ?_
        simp only [stopStagePred, Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2)]
        have hall := (h.dSeq_succ_eq_self_iff_of_lt (h.dSeq_mem_Ioc hβ (j + 1)).1
          (h.pbcMap_dSeq_succ_eq hβ (ih.1 (by omega)) ▸ ih.2 (by omega))).mp heq
        exact fun y hy ↦ (le_or_gt y (dSeq g K₀ K₁ K₃ δ β (j + 1))).elim
          (fun hle ↦ hall y ⟨hy.1, hle⟩) fun hgt ↦
            le_trans (h.pbcMap_le_cSeq_pred hβ (Nat.le_add_left 1 j) ⟨hgt.le, hy.2⟩)
              (h.monotone_cSeq hβ (Nat.le_succ j))
      refine ⟨hd_cur, fun hlt ↦ lt_of_le_of_ne (h.monotone_cSeq hβ (Nat.le_succ (j + 1)))
        fun heq ↦ hnot (2 * (j + 1) + 1) hlt ?_⟩
      simp only [stopStagePred, show (2 * (j + 1) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * (j + 1) + 1) / 2 = j + 1 by omega]
      have hall := (h.cSeq_succ_eq_self_iff_of_gt
        ((h.pbcMap_cSeq_succ_eq hβ (ih.2 (by omega))).2 ▸ hd_cur (by omega))).mp heq.symm
      exact fun y hy ↦ (le_or_gt y (cSeq g K₀ K₁ K₃ δ β (j + 1))).elim
        (fun hle ↦ le_trans (h.antitone_dSeq hβ (Nat.le_succ (j + 1)))
          (h.dSeq_le_pbcMap hβ (j + 1) ⟨hy.1, hle⟩)) fun hgt ↦ hall y ⟨hgt.le, hy.2⟩
  exact ⟨fun j hj ↦ (hmain j).1 hj, fun j hj ↦ (hmain j).2 hj⟩

/-- Upper bound criterion: if $\underline{\alpha}_0 \le b$ and $k_0(\alpha) < \top$ for all
$\alpha \in (b, 1)$, then $\underline{\alpha} \le b$. -/
theorem underAlpha_le_of_forall_kZero_lt_top (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {b : ℝ} (hb₀ : alphaZero g K₁ K₂ K₃ L δ ≤ b)
    (hfin : ∀ α ∈ Set.Ioo b 1, kZero g K₀ K₁ K₃ δ α < ⊤) :
    underAlpha g K₀ K₁ K₂ K₃ L δ ≤ b := by
  classical
  by_contra hgt; push Not at hgt
  let a := (b + underAlpha g K₀ K₁ K₂ K₃ L δ) / 2; let c := underAlpha g K₀ K₁ K₂ K₃ L δ
  have ha_gt : alphaZero g K₁ K₂ K₃ L δ < a := by dsimp [a]; linarith
  have hc1 : c < 1 := h.underAlpha_lt_one
  have hex_n : ∃ n : ℕ, ∃ α ∈ Set.Ioo a c, stopStagePred g K₀ K₁ K₃ δ α n := by
    let αm := (a + c) / 2
    have hαm : αm ∈ Set.Ioo a c := ⟨by dsimp [a, c, αm]; linarith, by dsimp [a, c, αm]; linarith⟩
    have hαm_Ioo : αm ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
      ⟨lt_trans ha_gt hαm.1, lt_trans hαm.2 hc1⟩
    obtain ⟨m, hA | ⟨_, hB⟩⟩ := h.exists_cSeq_ge_or_dSeq_le_of_kZero_lt_top hαm_Ioo
      (hfin αm ⟨by dsimp [a] at hαm; linarith [hαm.1], lt_trans hαm.2 hc1⟩)
    · exact ⟨2 * m, αm, hαm, by simp only [stopStagePred, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right _ (by omega : 0 < 2)]; exact hA⟩
    · exact ⟨2 * m + 1, αm, hαm, by
        simp only [stopStagePred, show (2 * m + 1) % 2 ≠ 0 by omega, ↓reduceIte,
          show (2 * m + 1) / 2 = m by omega]
        exact fun y hy ↦ le_trans (h.antitone_dSeq hαm_Ioo (Nat.le_succ m)) (hB y ⟨hy.1, hy.2.le⟩)⟩
  set nMin := Nat.find hex_n with hnMin_def
  obtain ⟨α₀, hα₀_ac, hα₀_stop⟩ : ∃ α ∈ Set.Ioo a c, stopStagePred g K₀ K₁ K₃ δ α nMin :=
    Nat.find_spec hex_n
  have hα₀ : α₀ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_trans ha_gt hα₀_ac.1, lt_trans hα₀_ac.2 hc1⟩
  let α₁ := (α₀ + c) / 2
  have hα₁_ac : α₁ ∈ Set.Ioo a c :=
    ⟨lt_trans hα₀_ac.1 (by dsimp [α₁]; linarith [hα₀_ac.2]), by dsimp [α₁]; linarith [hα₀_ac.2]⟩
  have hα₁ : α₁ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_trans ha_gt hα₁_ac.1, lt_trans hα₁_ac.2 hc1⟩
  have hlt_α : α₀ < α₁ := by dsimp [α₁]; linarith [hα₀_ac.2]
  have hnot : ∀ m < nMin, ¬ stopStagePred g K₀ K₁ K₃ δ α₁ m :=
    fun m hm hpm ↦ Nat.find_min hex_n hm ⟨α₁, hα₁_ac, hpm⟩
  obtain ⟨hact_d, hact_c⟩ := h.active_of_forall_not_stopStagePred hα₁ hnot
  obtain ⟨hd0₀, hc0₀⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hα₀
  obtain ⟨hd0₁, hc0₁⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hα₁
  have hα₁_mem : α₁ ∈ underAlphaSet g K₀ K₁ K₂ K₃ L δ := by
    refine mem_underAlphaSet_iff.mpr ⟨hα₁, ?_⟩
    dsimp only [stopStagePred] at hα₀_stop; split_ifs at hα₀_stop with heven
    · left; set k := nMin / 2
      have hc_le : cSeq g K₀ K₁ K₃ δ α₀ k ≤ cLim g K₀ K₁ K₃ δ α₁ := by
        rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
        · rw [hk0, cSeq_zero]; simpa using h.cSeq_le_cLim hα₁ 0
        · obtain ⟨_, hc_fn⟩ := h.dSeq_lt_and_cSeq_gt_of_active_base hlt_α hd0₁.le hc0₁.le hd0₀.le
            hc0₀.le (k - 1) (fun j hj ↦ hact_d j (by omega)) (fun j hj ↦ hact_c j (by omega))
          have hlt_c := hc_fn (hact_c (k - 1) (by omega))
          rw [Nat.sub_add_cancel hk_pos] at hlt_c; exact le_trans hlt_c.le (h.cSeq_le_cLim hα₁ k)
      obtain ⟨x₀, hx₀, hx₀_eq⟩ := (isCompact_Icc.image (continuous_pbcMap h.continuous α₁)).sSup_mem
        ((Set.nonempty_Icc.mpr h.lt_K₁.le).image _)
      rw [← hx₀_eq]
      rcases eq_or_lt_of_le hx₀.1 with hK₀_eq | hK₀_lt
      · rw [← hK₀_eq, pbcMap_of_isFixedPt h.isFixedPt_K₀]
        linarith [h.lt_K₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg, h.cSeq_le_cLim hα₁ 0,
          cSeq_zero g K₀ K₁ K₃ δ α₁]
      · rcases eq_or_lt_of_le hx₀.2 with hK₁_eq | hx₀_lt
        · rw [hK₁_eq, pbcMap_of_isFixedPt h.isFixedPt_K₁]
          linarith [h.lt_K₂, h.lt_K₃, h.delta_nonneg, h.cSeq_le_cLim hα₁ 0,
            cSeq_zero g K₀ K₁ K₃ δ α₁]
        · rcases le_or_gt x₀ (K₁ - δ) with hle_d | hgt_d
          · have hid : pbcMap g α₀ x₀ - pbcMap g α₁ x₀ = (α₁ - α₀) * (g x₀ - x₀) := by
              rw [pbcMap_apply, pbcMap_apply]; ring
            exact lt_of_lt_of_le
              (by linarith [mul_pos (sub_pos.mpr hlt_α) (h.sub_pos_Ioo_K₀_K₁ ⟨hK₀_lt, hx₀_lt⟩)])
              (le_trans (hα₀_stop x₀ ⟨hx₀.1, hle_d⟩) hc_le)
          · have hm := h.mapsTo_pbcMap_Ioo_firstTrap_left hα₁ ⟨hgt_d, lt_trans hx₀_lt h.lt_K₂⟩
            linarith [hm.2, h.lt_K₃, h.delta_nonneg, h.cSeq_le_cLim hα₁ 0,
              cSeq_zero g K₀ K₁ K₃ δ α₁]
    · right; set k := nMin / 2
      have hgm_gt : K₃ + δ < gMax g K₀ K₁ δ := not_le.mp fun hle ↦ hnot 0 (by omega) (by
        simp only [stopStagePred, Nat.zero_mod, ↓reduceIte, Nat.zero_div, cSeq_zero]
        exact fun y hy ↦
          le_trans (h.pbcMap_le_gMax ⟨(lt_trans h.alphaZero_pos hα₁.1).le, hα₁.2.le⟩ hy) hle)
      have hK₃_lt_gm : K₃ < gMax g K₀ K₁ δ := by linarith [h.delta_nonneg]
      have hd_lt : dLim g K₀ K₁ K₃ δ α₁ < dSeq g K₀ K₁ K₃ δ α₀ (k + 1) :=
        lt_of_le_of_lt (h.dLim_le_dSeq hα₁ (k + 1))
          (h.dSeq_lt_and_cSeq_gt_of_active_base hlt_α hd0₁.le hc0₁.le hd0₀.le hc0₀.le k
            (fun j hj ↦ hact_d j (by omega)) (fun j hj ↦ hact_c j (by omega))).1
      have hstop_cl : ∀ y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ),
          dSeq g K₀ K₁ K₃ δ α₀ (k + 1) ≤ pbcMap g α₀ y :=
        closure_Ico hgm_gt.ne ▸ (isClosed_le continuous_const
          (continuous_pbcMap h.continuous α₀)).closure_subset_iff.mpr fun y hy ↦ hα₀_stop y hy
      obtain ⟨y₀, hy₀, hy₀_eq⟩ := (isCompact_Icc.image (continuous_pbcMap h.continuous α₁)).sInf_mem
        ((Set.nonempty_Icc.mpr hK₃_lt_gm.le).image _)
      refine ⟨hK₃_lt_gm, lt_of_lt_of_le ?_
        (csInf_le_csInf (isCompact_Icc.image (continuous_pbcMap h.continuous α₁)).bddBelow
          ((Set.nonempty_Ioc.mpr hK₃_lt_gm).image _) (Set.image_mono Set.Ioc_subset_Icc_self))⟩
      rw [← hy₀_eq]
      rcases le_or_gt y₀ (K₃ + δ) with hle_c | hgt_c
      · rcases eq_or_lt_of_le hy₀.1 with hK₃_eq | hK₃_lt
        · rw [← hK₃_eq, pbcMap_of_isFixedPt h.isFixedPt_K₃]
          linarith [h.dLim_le_dSeq hα₁ 0, dSeq_zero g K₀ K₁ K₃ δ α₁, h.lt_K₂, h.lt_K₃,
            h.delta_nonneg]
        · rcases eq_or_lt_of_le hle_c with rfl | hlt_c
          · exact lt_of_le_of_lt (by simpa using h.dLim_le_dSeq hα₁ 0) hc0₁
          · have hm := h.mapsTo_pbcMap_Ioo_firstTrap_right hα₁ ⟨lt_trans h.lt_K₃ hK₃_lt, hlt_c⟩
            linarith [hm.1, h.dLim_le_dSeq hα₁ 0, dSeq_zero g K₀ K₁ K₃ δ α₁, h.lt_K₂,
              h.delta_nonneg]
      · have hup : y₀ ∈ upperIoo K₃ K₄ := mem_upperIoo.mpr ⟨by linarith [hgt_c, h.delta_nonneg],
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hy₀.2) h.gMax_coe_lt_K₄⟩
        have hid : pbcMap g α₁ y₀ - pbcMap g α₀ y₀ = (α₁ - α₀) * (y₀ - g y₀) := by
          rw [pbcMap_apply, pbcMap_apply]; ring
        have hpos_yg : 0 ≤ y₀ - g y₀ := by linarith [h.sub_neg_upperIoo_K₃_K₄ hup]
        have hge : pbcMap g α₀ y₀ ≤ pbcMap g α₁ y₀ := by
          linarith [mul_nonneg (sub_pos.mpr hlt_α).le hpos_yg]
        exact lt_of_lt_of_le hd_lt (le_trans (hstop_cl y₀ ⟨hgt_c.le, hy₀.2⟩) hge)
  have hle_c : c ≤ α₁ := by
    dsimp [c]; rw [underAlpha_def]
    exact csInf_le (bddBelow_underAlphaSet g K₀ K₁ K₂ K₃ L δ) hα₁_mem
  exact not_lt_of_ge hle_c hα₁_ac.2

/-- Every control $\beta \in (\underline{\alpha}_0, \underline{\alpha})$ has $k_0(\beta) = \top$. -/
theorem kZero_eq_top_of_lt_underAlpha (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) (underAlpha g K₀ K₁ K₂ K₃ L δ)) :
    kZero g K₀ K₁ K₃ δ β = ⊤ := by
  by_contra hne
  exact not_lt_of_ge (h.underAlpha_le_of_forall_kZero_lt_top hβ.1.le fun α hα ↦
    h.kZero_lt_top_of_lt ⟨hβ.1, lt_trans hβ.2 h.underAlpha_lt_one⟩ hα (lt_top_iff_ne_top.mpr hne))
    hβ.2

/-- Whenever $\beta \in (\underline{\alpha}_0, \underline{\alpha})$, `HasTwoSidedOvershoot`
holds and $g_m^2 < d_1(\beta) < K_1 - \delta$, $K_3 + \delta < c_1(\beta) < g_m$. -/
theorem hasTwoSidedOvershoot_of_lt_underAlpha (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) (underAlpha g K₀ K₁ K₂ K₃ L δ)) :
    HasTwoSidedOvershoot g K₀ K₁ K₃ δ ∧ dSeq g K₀ K₁ K₃ δ β 1 < K₁ - δ ∧
      K₃ + δ < cSeq g K₀ K₁ K₃ δ β 1 ∧ gMaxMin g K₀ K₁ K₃ δ < dSeq g K₀ K₁ K₃ δ β 1 ∧
      cSeq g K₀ K₁ K₃ δ β 1 < gMax g K₀ K₁ δ := by
  have htop := h.kZero_eq_top_of_lt_underAlpha hβ
  have hβ_Ioo : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨hβ.1, lt_trans hβ.2 h.underAlpha_lt_one⟩
  obtain ⟨hd1, hc1⟩ := h.dSeq_lt_and_cSeq_lt_of_lt_kZero hβ_Ioo (htop ▸ ENat.natCast_lt_top 1)
  obtain ⟨hc1_gm, hGc1⟩ := h.pbcMap_cSeq_succ_eq hβ_Ioo hc1
  rw [dSeq_zero] at hd1; rw [cSeq_zero] at hc1
  have hc1_up : cSeq g K₀ K₁ K₃ δ β 1 ∈ upperIoo K₃ K₄ := mem_upperIoo.mpr
    ⟨by linarith [hc1, h.delta_nonneg], lt_trans (WithTop.coe_lt_coe.mpr hc1_gm) h.gMax_coe_lt_K₄⟩
  have hid : pbcMap g β (cSeq g K₀ K₁ K₃ δ β 1) - g (cSeq g K₀ K₁ K₃ δ β 1) =
      β * (cSeq g K₀ K₁ K₃ δ β 1 - g (cSeq g K₀ K₁ K₃ δ β 1)) := by rw [pbcMap_apply]; ring
  have hpos_cg : 0 < cSeq g K₀ K₁ K₃ δ β 1 - g (cSeq g K₀ K₁ K₃ δ β 1) := by
    linarith [h.sub_neg_upperIoo_K₃_K₄ hc1_up]
  have hgm_min : gMaxMin g K₀ K₁ K₃ δ < dSeq g K₀ K₁ K₃ δ β 1 :=
    lt_of_le_of_lt (h.gMaxMin_le_map ⟨hc1.le, hc1_gm.le⟩)
      (by linarith [mul_pos (lt_trans h.alphaZero_pos hβ.1) hpos_cg, hid, hGc1])
  exact ⟨hasTwoSidedOvershoot_iff.mpr ⟨lt_trans hc1 hc1_gm, lt_trans hgm_min hd1⟩,
    hd1, hc1, hgm_min, hc1_gm⟩

/-- Unconditional global classification above $\underline{\alpha}$: every PBC trajectory starting
in `upperIoo K₀ K₄` under controls in $[\alpha_*, \alpha^*]$ ($\underline{\alpha} < \alpha_* \le
\alpha^* < 1$) converges to $K_1$, $K_3$, or hits $K_2$. -/
theorem tendsto_K₁_or_K₃_or_hit_K₂_of_gt_underAlpha
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ upperIoo K₀ K₄) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) ∨
      (∃ N : ℕ, x N = K₂ ∧ Filter.Tendsto x Filter.atTop (nhds K₂)) := by
  have hα₀ : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_of_le_of_lt h.alphaZero_le_underAlpha hαStar.1, hαStar.2⟩
  have hα_pos : 0 < αStar := lt_trans h.alphaZero_pos hα₀.1
  have hx_up : ∀ n : ℕ, x n ∈ upperIoo K₀ K₄ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih =>
      rw [hx.step_eq_pbcMap n]
      exact h.mapsTo_pbcMap_upperIoo
        ⟨lt_of_lt_of_le hα_pos (hαSeq n).1, lt_of_le_of_lt (hαSeq n).2 hαTop.2⟩ ih
  obtain ⟨m, hstop⟩ :=
    h.exists_cSeq_ge_or_dSeq_le_of_kZero_lt_top hα₀ (h.kZero_lt_top_of_gt_underAlpha hαStar)
  by_cases hhit : ∃ N : ℕ, x N ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ αStar m) (cSeq g K₀ K₁ K₃ δ αStar m)
  · obtain ⟨N, hxN⟩ := hhit
    rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Icc_dSeq_cSeq hα₀ hαTop m
        (fun n ↦ hαSeq (n + N)) (hx.shift N) (by simpa using hxN) with h₁ | h₃ | ⟨M, hM, h₂⟩
    · exact Or.inl ((Filter.tendsto_add_atTop_iff_nat N).mp h₁)
    · exact Or.inr (Or.inl ((Filter.tendsto_add_atTop_iff_nat N).mp h₃))
    · exact Or.inr (Or.inr ⟨M + N, hM, (Filter.tendsto_add_atTop_iff_nat N).mp h₂⟩)
  · push Not at hhit
    have hdm := h.dSeq_mem_Ioc hα₀ m; have hcm := h.add_delta_le_cSeq hα₀ m
    rcases hstop with hleft_stop | ⟨hgm, hright_stop⟩
    · have hstay_left : ∀ n : ℕ, x n ∈ Set.Ioo K₀ (dSeq g K₀ K₁ K₃ δ αStar m) →
          x (n + 1) ∈ Set.Ioo K₀ (dSeq g K₀ K₁ K₃ δ αStar m) := fun n hxn ↦ by
        have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨hxn.1, by linarith [hxn.2, hdm.2, h.delta_nonneg]⟩
        have hid : pbcMap g αStar (x n) - pbcMap g (αSeq n) (x n) =
            (αSeq n - αStar) * (g (x n) - x n) := by rw [pbcMap_apply, pbcMap_apply]; ring
        have hle_αStar : x (n + 1) ≤ pbcMap g αStar (x n) := by
          rw [hx.step_eq_pbcMap n]; linarith [mul_nonneg (sub_nonneg.mpr (hαSeq n).1) hdisp.le]
        have hle_c := le_trans hle_αStar (hleft_stop (x n) ⟨hxn.1.le, le_trans hxn.2.le hdm.2⟩)
        exact ⟨(mem_upperIoo.mp (hx_up (n + 1))).1, not_le.mp fun hge ↦ hhit (n + 1) ⟨hge, hle_c⟩⟩
      by_cases hex : ∃ N : ℕ, x N ∈ Set.Ioo K₀ (dSeq g K₀ K₁ K₃ δ αStar m)
      · obtain ⟨N, hN⟩ := hex
        have hj : ∀ j : ℕ, x (j + N) ∈ Set.Ioo K₀ (dSeq g K₀ K₁ K₃ δ αStar m) := fun j ↦ by
          induction j with
          | zero => simpa using hN
          | succ j ihj => simpa only [Nat.add_right_comm j 1 N] using hstay_left (j + N) ihj
        exact Or.inl (h.tendsto_K₁_of_forall_mem_left (N := N) hα₀ hαTop hαSeq hx fun j ↦
          ⟨(hj j).1, lt_of_lt_of_le (hj j).2 hdm.2⟩)
      · push Not at hex
        refine Or.inr (Or.inl (h.tendsto_K₃_of_forall_mem_right (N := 0) hα₀ hαTop hαSeq hx
          fun n ↦ ?_))
        have hup := mem_upperIoo.mp (hx_up n)
        have hge_d : dSeq g K₀ K₁ K₃ δ αStar m ≤ x n := not_lt.mp fun hlt ↦ hex n ⟨hup.1, hlt⟩
        simpa using mem_upperIoo.mpr ⟨lt_of_le_of_lt hcm
          (not_le.mp fun hle ↦ hhit n ⟨hge_d, hle⟩), hup.2⟩
    · by_cases hall_right : ∀ n : ℕ, x n ∈ upperIoo (K₃ + δ) K₄
      · exact Or.inr (Or.inl (h.tendsto_K₃_of_forall_mem_right (N := 0) hα₀ hαTop hαSeq hx
          fun n ↦ by simpa using hall_right n))
      · push Not at hall_right; obtain ⟨N₀, hN₀⟩ := hall_right
        have hxN₀_left : x N₀ ∈ Set.Ioo K₀ (dSeq g K₀ K₁ K₃ δ αStar m) := by
          have hup := mem_upperIoo.mp (hx_up N₀)
          exact ⟨hup.1, not_le.mp fun hge ↦ hhit N₀
            ⟨hge, le_trans (not_lt.mp fun hgt ↦ hN₀ (mem_upperIoo.mpr ⟨hgt, hup.2⟩)) hcm⟩⟩
        have hstay_right : ∀ n : ℕ,
            x n ∈ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar m) (gMax g K₀ K₁ δ) →
            x (n + 1) ∈ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar m) (gMax g K₀ K₁ δ) := fun n hxn ↦ by
          have hup : x n ∈ upperIoo K₃ K₄ := mem_upperIoo.mpr
            ⟨by linarith [hcm, hxn.1, h.delta_nonneg],
              lt_of_le_of_lt (WithTop.coe_le_coe.mpr hxn.2) h.gMax_coe_lt_K₄⟩
          have hdisp := h.sub_neg_upperIoo_K₃_K₄ hup
          have hstep_lt : x (n + 1) < x n := by
            linarith [mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_lt (hαSeq n).2 hαTop.2))
              hdisp, hx.step_eq_pbcMap n, pbcMap_sub_self g (αSeq n) (x n)]
          have hid : pbcMap g (αSeq n) (x n) - pbcMap g αStar (x n) =
              (αSeq n - αStar) * (x n - g (x n)) := by rw [pbcMap_apply, pbcMap_apply]; ring
          have hge_αStar : pbcMap g αStar (x n) ≤ x (n + 1) := by
            rw [hx.step_eq_pbcMap n]
            linarith [mul_nonneg (sub_nonneg.mpr (hαSeq n).1) (by linarith : 0 ≤ x n - g (x n))]
          have hge_d := le_trans (hright_stop (x n) ⟨le_trans hcm hxn.1.le, hxn.2⟩) hge_αStar
          exact ⟨not_le.mp fun hle ↦ hhit (n + 1) ⟨hge_d, hle⟩, le_trans hstep_lt.le hxn.2⟩
        have hle_gMax : ∀ j : ℕ, x (j + N₀) ≤ gMax g K₀ K₁ δ := fun j ↦ by
          induction j with
          | zero => simpa using le_trans hxN₀_left.2.le (le_trans hdm.2 (le_trans
              (by linarith [h.lt_K₂, h.lt_K₃, h.delta_nonneg] : K₁ - δ ≤ K₃ + δ) hgm.le))
          | succ j ihj =>
            have hup := mem_upperIoo.mp (hx_up (j + N₀))
            rcases lt_or_ge (x (j + N₀)) (dSeq g K₀ K₁ K₃ δ αStar m) with hlt_d | hge_d
            · rw [Nat.add_right_comm j 1 N₀, hx.step_eq_pbcMap (j + N₀)]
              exact h.pbcMap_le_gMax ⟨(lt_of_lt_of_le hα_pos (hαSeq (j + N₀)).1).le,
                (lt_of_le_of_lt (hαSeq (j + N₀)).2 hαTop.2).le⟩ ⟨hup.1.le, le_trans hlt_d.le hdm.2⟩
            · simpa only [Nat.add_right_comm j 1 N₀] using (hstay_right (j + N₀)
                ⟨not_le.mp fun hle ↦ hhit (j + N₀) ⟨hge_d, hle⟩, ihj⟩).2
        by_cases hex_r : ∃ j : ℕ,
            x (j + N₀) ∈ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar m) (gMax g K₀ K₁ δ)
        · obtain ⟨j₀, hj₀⟩ := hex_r
          have hi : ∀ i : ℕ, x (i + (j₀ + N₀)) ∈
              Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar m) (gMax g K₀ K₁ δ) := fun i ↦ by
            induction i with
            | zero => simpa using hj₀
            | succ i ihi =>
              simpa only [Nat.add_right_comm i 1 (j₀ + N₀)] using hstay_right (i + (j₀ + N₀)) ihi
          exact Or.inr (Or.inl (h.tendsto_K₃_of_forall_mem_right (N := j₀ + N₀) hα₀ hαTop hαSeq hx
            fun i ↦ mem_upperIoo.mpr ⟨lt_of_le_of_lt hcm (hi i).1,
              lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hi i).2) h.gMax_coe_lt_K₄⟩))
        · push Not at hex_r
          refine Or.inl (h.tendsto_K₁_of_forall_mem_left (N := N₀) hα₀ hαTop hαSeq hx fun j ↦ ?_)
          have hup := mem_upperIoo.mp (hx_up (j + N₀))
          exact ⟨hup.1, lt_of_lt_of_le (not_le.mp fun hge ↦ hex_r j
            ⟨not_le.mp fun hle ↦ hhit (j + N₀) ⟨hge, hle⟩, hle_gMax j⟩) hdm.2⟩

/-- Global deterministic convergence to a fixed point of $g$ from $x_0 \in (K_0, K_4)$ when
$\alpha_* \in (\underline{\alpha}, 1)$, $\alpha^* \in (\alpha_*, 1)$, and
$\alpha_n \in [\alpha_*, \alpha^*]$. -/
theorem tendsto_isFixedPt_of_gt_underAlpha (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ upperIoo K₀ K₄) :
    ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) := by
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_gt_underAlpha hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0
    with h₁ | h₃ | ⟨_, _, h₂⟩
  · exact ⟨K₁, h.isFixedPt_K₁, h₁⟩
  · exact ⟨K₃, h.isFixedPt_K₃, h₃⟩
  · exact ⟨K₂, h.isFixedPt_K₂, h₂⟩

/-- Global deterministic convergence on $(K_0, \infty)$ when $K_4 = \top$. -/
theorem tendsto_isFixedPt_of_gt_underAlpha_top (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ ⊤ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioi K₀) :
    ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) :=
  h.tendsto_isFixedPt_of_gt_underAlpha hαStar hαTop hαSeq hx (by rwa [upperIoo_top])

/-- Global deterministic convergence to $K_1$ or $K_3$ when the trajectory avoids $K_2$. -/
theorem tendsto_K₁_or_K₃_of_gt_underAlpha (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (underAlpha g K₀ K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ upperIoo K₀ K₄) (hne : ∀ n : ℕ, x n ≠ K₂) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) := by
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_gt_underAlpha hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0
    with h₁ | h₃ | ⟨N, hN, _⟩
  · exact Or.inl h₁
  · exact Or.inr h₃
  · exact False.elim (hne N hN)

end GlobalStabilization

end IsFourEquilibriaMap

/-! ### 2. Derivative-Based Control Threshold $\underline{\alpha}_1$ -/

/-- Derivative-based explicit threshold
$\underline{\alpha}_1 = \max\{\underline{\alpha}_0, (L_1 L_3 - 1)/((L_1 + 1)(L_3 + 1))\}$. -/
noncomputable def underAlphaOne (α₀ L₁ L₃ : ℝ) : ℝ :=
  max α₀ ((L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1)))

/-- Unapplied definitional unfolding of `underAlphaOne`. -/
lemma underAlphaOne_def :
    underAlphaOne = fun α₀ L₁ L₃ ↦ max α₀ ((L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1))) := by rfl

@[simp, grind =]
lemma underAlphaOne_apply (α₀ L₁ L₃ : ℝ) :
    underAlphaOne α₀ L₁ L₃ = max α₀ ((L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1))) := by rfl

/-- Ordering $(L_1 L_3 - 1)/((L_1 + 1)(L_3 + 1)) < L_3/(L_3 + 1) \le L_1/(L_1 + 1)$ for
$0 < L_3 \le L_1$, with strict second inequality when $L_3 < L_1$. -/
theorem div_mul_sub_one_lt_div {L₁ L₃ : ℝ} (hL₃ : 0 < L₃) (hL₃₁ : L₃ ≤ L₁) :
    (L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1)) < L₃ / (L₃ + 1) ∧ L₃ / (L₃ + 1) ≤ L₁ / (L₁ + 1) ∧
      (L₃ < L₁ → L₃ / (L₃ + 1) < L₁ / (L₁ + 1)) := by
  have h1 : 0 < L₁ + 1 := by linarith
  have h3 : 0 < L₃ + 1 := by linarith
  exact ⟨by rw [div_lt_div_iff₀ (mul_pos h1 h3) h3]; nlinarith,
    by rw [div_le_div_iff₀ h3 h1]; nlinarith, fun hlt ↦ by rw [div_lt_div_iff₀ h3 h1]; nlinarith⟩

/-- Positivity $0 < (1 - \alpha) L_i - \alpha$ when $0 < L_i$ and $\alpha < L_i / (L_i + 1)$. -/
theorem one_sub_mul_sub_pos_of_lt_div {Lᵢ α : ℝ} (hL : 0 < Lᵢ) (hα : α < Lᵢ / (Lᵢ + 1)) :
    0 < (1 - α) * Lᵢ - α := by
  have := (lt_div_iff₀ (by linarith : 0 < Lᵢ + 1)).mp hα; nlinarith

private lemma mul_one_sub_mul_sub_lt_one_of_pos {L₁ L₃ α : ℝ} (hL₁ : 0 < L₁) (hL₃ : 0 < L₃)
    (hlow : (L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1)) < α)
    (hpos₁ : 0 < (1 - α) * L₁ - α) (hpos₃ : 0 < (1 - α) * L₃ - α) :
    ((1 - α) * L₃ - α) * ((1 - α) * L₁ - α) < 1 := by
  have h1 : 0 < L₁ + 1 := by linarith
  have h3 : 0 < L₃ + 1 := by linarith
  let z : ℝ := (L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1))
  have hz3 : (1 - z) * L₃ - z = (L₃ + 1) / (L₁ + 1) := by
    dsimp [z]; field_simp [h1.ne', h3.ne']; ring
  have hz1 : (1 - z) * L₁ - z = (L₁ + 1) / (L₃ + 1) := by
    dsimp [z]; field_simp [h1.ne', h3.ne']; ring
  have hdiff3 : (1 - z) * L₃ - z - ((1 - α) * L₃ - α) = (α - z) * (L₃ + 1) := by ring
  have hdiff1 : (1 - z) * L₁ - z - ((1 - α) * L₁ - α) = (α - z) * (L₁ + 1) := by ring
  calc ((1 - α) * L₃ - α) * ((1 - α) * L₁ - α)
      < ((L₃ + 1) / (L₁ + 1)) * ((L₁ + 1) / (L₃ + 1)) :=
        mul_lt_mul'' (by linarith [mul_pos (sub_pos.mpr hlow) h3])
          (by linarith [mul_pos (sub_pos.mpr hlow) h1]) hpos₃.le hpos₁.le
    _ = 1 := by field_simp [h1.ne', h3.ne']

/-- Contraction product inequality $((1 - \alpha) L_3 - \alpha)((1 - \alpha) L_1 - \alpha) < 1$
for $(L_1 L_3 - 1)/((L_1 + 1)(L_3 + 1)) < \alpha < L_3/(L_3 + 1)$ with $0 < L_3 \le L_1$. -/
theorem mul_one_sub_mul_sub_lt_one {L₁ L₃ α : ℝ} (hL₃ : 0 < L₃) (hL₃₁ : L₃ ≤ L₁)
    (hlow : (L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1)) < α) (hhigh : α < L₃ / (L₃ + 1)) :
    ((1 - α) * L₃ - α) * ((1 - α) * L₁ - α) < 1 :=
  mul_one_sub_mul_sub_lt_one_of_pos (lt_of_lt_of_le hL₃ hL₃₁) hL₃ hlow
    (one_sub_mul_sub_pos_of_lt_div (lt_of_lt_of_le hL₃ hL₃₁)
      (lt_of_lt_of_le hhigh (div_mul_sub_one_lt_div hL₃ hL₃₁).2.1))
    (one_sub_mul_sub_pos_of_lt_div hL₃ hhigh)

private lemma sub_le_mul_sub_of_neg_le_deriv {g : ℝ → ℝ} {a b M : ℝ}
    (hcont : ContinuousOn g (Set.Icc a b)) (hdiff : DifferentiableOn ℝ g (Set.Ioo a b))
    (hderiv : ∀ x ∈ Set.Ioo a b, -M ≤ deriv g x) {x y : ℝ}
    (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hxy : x ≤ y) : g x - g y ≤ M * (y - x) := by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope g hlt
      (hcont.mono (Set.Icc_subset_Icc hx.1 hy.2)) (hdiff.mono (Set.Ioo_subset_Ioo hx.1 hy.2))
    have hle := hderiv ξ ⟨lt_of_le_of_lt hx.1 hξ.1, lt_of_lt_of_le hξ.2 hy.2⟩
    rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hle; linarith

private lemma exists_two_cycle_antitone {g : ℝ → ℝ} (hg : Continuous g) {dStar d₁ c₁ cStar : ℝ}
    (hd : dStar < d₁) (hc : c₁ < cStar) (hant : AntitoneOn g (Set.Icc dStar d₁))
    (hgdStar : cStar < g dStar) (hgd₁ : g d₁ ≤ c₁) (hgc₁ : d₁ ≤ g c₁) (hgcStar : g cStar < dStar) :
    ∃ d₀ c₀ : ℝ, dStar < d₀ ∧ d₀ ≤ d₁ ∧ c₁ ≤ c₀ ∧ c₀ < cStar ∧ g d₀ = c₀ ∧ g c₀ = d₀ := by
  obtain ⟨a, ha_mem, hga⟩ :=
    intermediate_value_Icc' hd.le hg.continuousOn ⟨le_trans hgd₁ hc.le, hgdStar.le⟩
  obtain ⟨b, hb_mem, hgb⟩ :=
    intermediate_value_Icc' hd.le hg.continuousOn ⟨hgd₁, le_trans hc.le hgdStar.le⟩
  have ha_lt_b : a < b := not_le.mp fun hba ↦ by
    have := hant hb_mem ha_mem hba; linarith [hga, hgb]
  let F : ℝ → ℝ := fun x ↦ g (g x) - x
  have h0_mem : (0 : ℝ) ∈ Set.Icc (F a) (F b) :=
    ⟨by dsimp [F]; rw [hga]; linarith [ha_mem.1], by dsimp [F]; rw [hgb]; linarith [hb_mem.2]⟩
  obtain ⟨d₀, hd₀_ab, hd₀_eq⟩ := intermediate_value_Icc ha_lt_b.le
    ((hg.comp hg).sub continuous_id).continuousOn h0_mem
  have hd₀_mem : d₀ ∈ Set.Icc dStar d₁ := ⟨le_trans ha_mem.1 hd₀_ab.1, le_trans hd₀_ab.2 hb_mem.2⟩
  have hgd₀_mem : g d₀ ∈ Set.Icc c₁ cStar :=
    ⟨hgb ▸ hant hd₀_mem hb_mem hd₀_ab.2, hga ▸ hant ha_mem hd₀_mem hd₀_ab.1⟩
  have hggd₀ : g (g d₀) = d₀ := sub_eq_zero.mp hd₀_eq
  have hdStar_lt : dStar < d₀ :=
    lt_of_le_of_ne hd₀_mem.1 fun heq ↦ not_lt_of_ge hgd₀_mem.2 (heq ▸ hgdStar)
  exact ⟨d₀, g d₀, hdStar_lt, hd₀_mem.2, hgd₀_mem.1, lt_of_le_of_ne hgd₀_mem.2 fun heq ↦
    not_lt_of_ge (le_trans hdStar_lt.le (hggd₀ ▸ heq ▸ le_rfl)) hgcStar, rfl, hggd₀⟩

namespace IsFourEquilibriaMap

section AlphaOneEstimate

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Explicit derivative-based upper bound $\underline{\alpha} \le \underline{\alpha}_1$ when $g$
attains its maximum on $[K_0, K_1 - \delta]$ at $x_m$, is antitone on $[x_m, K_1]$ and
$[K_3, g_m]$, and satisfies $g'(x) \ge -L_1$ on $(x_m, d_1(0))$ and $g'(x) \ge -L_3$ on
$(c_1(0), g_m)$ for $0 < L_1, L_3$. -/
theorem underAlpha_le_underAlphaOne (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {xm L₁ L₃ : ℝ} (hxm : xm ∈ Set.Icc K₀ (K₁ - δ))
    (hxm_max : ∀ y ∈ Set.Icc K₀ (K₁ - δ), g y ≤ g xm)
    (hant₁ : AntitoneOn g (Set.Icc xm K₁)) (hant₃ : AntitoneOn g (Set.Icc K₃ (gMax g K₀ K₁ δ)))
    (hL₁ : 0 < L₁) (hL₃ : 0 < L₃)
    (hdiff₁ : DifferentiableOn ℝ g (Set.Ioo xm (dSeq g K₀ K₁ K₃ 0 0 1)))
    (hderiv₁ : ∀ x ∈ Set.Ioo xm (dSeq g K₀ K₁ K₃ 0 0 1), -L₁ ≤ deriv g x)
    (hdiff₃ : DifferentiableOn ℝ g (Set.Ioo (cSeq g K₀ K₁ K₃ 0 0 1) (gMax g K₀ K₁ δ)))
    (hderiv₃ : ∀ x ∈ Set.Ioo (cSeq g K₀ K₁ K₃ 0 0 1) (gMax g K₀ K₁ δ), -L₃ ≤ deriv g x) :
    underAlpha g K₀ K₁ K₂ K₃ L δ ≤ underAlphaOne (alphaZero g K₁ K₂ K₃ L δ) L₁ L₃ := by
  have h₀ := h.to_delta_zero
  have hd0₀ : pbcMap g 0 (K₁ - 0) ≤ K₃ + 0 := by
    rw [sub_zero, add_zero, pbcMap_zero, h.map_K₁]; exact (lt_trans h.lt_K₂ h.lt_K₃).le
  have hc0₀ : K₁ - 0 ≤ pbcMap g 0 (K₃ + 0) := by
    rw [sub_zero, add_zero, pbcMap_zero, h.map_K₃]; exact (lt_trans h.lt_K₂ h.lt_K₃).le
  obtain ⟨_, hmono_c0, hmem_d0, heq_d0, heq_c0⟩ := h₀.dcSeq_base_props hd0₀ hc0₀
  set d₁ := dSeq g K₀ K₁ K₃ 0 0 1; set c₁ := cSeq g K₀ K₁ K₃ 0 0 1
  have hd₁_le_K₁ : d₁ ≤ K₁ := by simpa using (hmem_d0 1).1.2
  have hc₁_ge_K₃ : K₃ ≤ c₁ := by simpa using hmono_c0 (Nat.zero_le 1)
  have hgMax_eq : gMax g K₀ K₁ 0 = gMax g K₀ K₁ δ := by
    refine le_antisymm ?_ (gMax_def g K₀ K₁ δ ▸ gMax_def g K₀ K₁ 0 ▸
      csSup_le_csSup (isCompact_Icc.image h.continuous).bddAbove
        ((Set.nonempty_Icc.mpr (by linarith [h.delta_lt_sub_K₁_K₀])).image g)
        (Set.image_mono (Set.Icc_subset_Icc_right (by linarith [h.delta_nonneg]))))
    rw [gMax_def, sub_zero]; refine csSup_le ((Set.nonempty_Icc.mpr h.lt_K₁.le).image g) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (le_or_gt y (K₁ - δ)).elim (fun hle ↦ h.map_le_gMax ⟨hy.1, hle⟩) fun hgt ↦
      le_trans (hant₁ ⟨le_rfl, by linarith [hxm.2, h.delta_nonneg]⟩
        ⟨le_trans hxm.2 hgt.le, hy.2⟩ (le_trans hxm.2 hgt.le)) (h.map_le_gMax hxm)
  refine h.underAlpha_le_of_forall_kZero_lt_top (le_max_left _ _) fun αStar hαStar ↦ ?_
  by_contra hnot; have htop : kZero g K₀ K₁ K₃ δ αStar = ⊤ := not_lt_top_iff.mp hnot
  have hα₀ : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_of_le_of_lt (le_max_left _ _) hαStar.1, hαStar.2⟩
  have hα_pos : 0 < αStar := lt_trans h.alphaZero_pos hα₀.1
  have hα_z : (L₁ * L₃ - 1) / ((L₁ + 1) * (L₃ + 1)) < αStar :=
    lt_of_le_of_lt (le_max_right _ _) hαStar.1
  obtain ⟨hGd, hGc, _, _, _⟩ := h.two_cycle_dLim_cLim_of_kZero_eq_top hα₀ htop
  obtain ⟨hd1_lt, hc1_lt⟩ := h.dSeq_lt_and_cSeq_lt_of_lt_kZero hα₀ (htop ▸ ENat.natCast_lt_top 1)
  have hgm_gt : K₃ + δ < gMax g K₀ K₁ δ :=
    lt_trans (by simpa using hc1_lt) (h.pbcMap_cSeq_succ_eq hα₀ hc1_lt).1
  have hgxm_eq : g xm = gMax g K₀ K₁ δ := le_antisymm (h.map_le_gMax hxm) (gMax_def g K₀ K₁ δ ▸
    csSup_le ((Set.nonempty_Icc.mpr (by linarith [h.delta_lt_sub_K₁_K₀])).image g)
      (by rintro _ ⟨y, hy, rfl⟩; exact hxm_max y hy))
  set dStar := dLim g K₀ K₁ K₃ δ αStar; set cStar := cLim g K₀ K₁ K₃ δ αStar
  have hxm_le : xm ≤ dStar :=
    le_trans (h.le_lowerKappa_of_map_eq_gMax hxm hgxm_eq ⟨hα_pos, hαStar.2⟩) (h.dLim_mem_Icc hα₀).1
  have hdStar_lt_K₁ : dStar < K₁ := by
    linarith [h.dLim_le_dSeq hα₀ 1, hd1_lt, dSeq_zero g K₀ K₁ K₃ δ αStar, h.delta_nonneg]
  have hK₀_lt_dStar : K₀ < dStar := (eq_or_lt_of_le hxm.1).elim
    (fun h0 ↦ by
      rw [← h0, h.map_K₀] at hgxm_eq; linarith [h.lt_K₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg, hgm_gt])
    fun h0 ↦ lt_of_lt_of_le h0 hxm_le
  have hcStar_gt_K₃ : K₃ < cStar := by
    linarith [h.cSeq_le_cLim hα₀ 1, hc1_lt, cSeq_zero g K₀ K₁ K₃ δ αStar, h.delta_nonneg]
  have hcStar_le_gm : cStar ≤ gMax g K₀ K₁ δ := by
    dsimp only [cStar]; rw [cLim_def]; exact ciSup_le fun k ↦ h.cSeq_le_gMax hgm_gt.le hα₀ k
  have hgdStar_gt : cStar < g dStar := by
    have hid : g dStar - pbcMap g αStar dStar = αStar * (g dStar - dStar) := by
      rw [pbcMap_apply]; ring
    linarith [mul_pos hα_pos (h.sub_pos_Ioo_K₀_K₁ ⟨hK₀_lt_dStar, hdStar_lt_K₁⟩), hid, hGd]
  have hgcStar_lt : g cStar < dStar := by
    have hup : cStar ∈ upperIoo K₃ K₄ := mem_upperIoo.mpr
      ⟨hcStar_gt_K₃, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hcStar_le_gm) h.gMax_coe_lt_K₄⟩
    have hid : pbcMap g αStar cStar - g cStar = αStar * (cStar - g cStar) := by
      rw [pbcMap_apply]; ring
    linarith [mul_pos hα_pos (by linarith [h.sub_neg_upperIoo_K₃_K₄ hup] : 0 < cStar - g cStar),
      hid, hGc]
  have hd₁_lt_K₁ : d₁ < K₁ := by
    refine lt_of_le_of_ne hd₁_le_K₁ fun heq ↦ ?_
    have hall := (h₀.dSeq_succ_eq_self_iff_of_lt (β := 0) (k := 0)
      (by rw [dSeq_zero, sub_zero]; exact h.lt_K₁)
      (by rw [dSeq_zero, cSeq_zero, sub_zero, add_zero, pbcMap_zero, h.map_K₁]
          exact lt_trans h.lt_K₂ h.lt_K₃)).mp (by rw [dSeq_zero, sub_zero]; exact heq)
    rw [dSeq_zero, sub_zero, cSeq_zero, add_zero] at hall
    have hle := hall dStar ⟨hK₀_lt_dStar.le, hdStar_lt_K₁.le⟩
    rw [pbcMap_zero] at hle; exact not_lt_of_ge hle (lt_trans hcStar_gt_K₃ hgdStar_gt)
  have hgd₁_eq : g d₁ = K₃ := by simpa [pbcMap_zero] using heq_d0 0 (by simpa using hd₁_lt_K₁)
  have hdStar_lt_d₁ : dStar < d₁ := by
    let S : Set ℝ := { x ∈ Set.Icc xm K₁ | g x ≤ K₃ }
    obtain ⟨x₀, hx₀_mem, hgx₀⟩ := intermediate_value_Icc'
      (by linarith [hxm.2, h.delta_nonneg] : xm ≤ K₁) h.continuous.continuousOn
      (show (K₁ + K₃) / 2 ∈ Set.Icc (g K₁) (g xm) from
        ⟨by rw [h.map_K₁]; linarith [h.lt_K₂, h.lt_K₃],
          by rw [hgxm_eq]; linarith [h.lt_K₂, h.lt_K₃, h.delta_nonneg, hgm_gt]⟩)
    have hx₀_S : x₀ ∈ S := ⟨hx₀_mem, by linarith [h.lt_K₂, h.lt_K₃]⟩
    have hx₀_lt_K₁ : x₀ < K₁ := lt_of_le_of_ne hx₀_mem.2 fun heq ↦ by
      rw [heq, h.map_K₁] at hgx₀; linarith [h.lt_K₂, h.lt_K₃]
    have hs_mem : sInf S ∈ S := (isClosed_Icc.inter
      (isClosed_le h.continuous continuous_const)).csInf_mem ⟨x₀, hx₀_S⟩
      (bddBelow_Icc.mono (Set.sep_subset _ _))
    set d' := sInf S
    have hxm_lt_d' : xm < d' := lt_of_le_of_ne hs_mem.1.1 fun heq ↦
      not_lt_of_ge (heq ▸ hs_mem.2) (hgxm_eq.symm ▸ by linarith [hgm_gt, h.delta_nonneg])
    have hd'_lt_K₁ : d' < K₁ :=
      lt_of_le_of_lt (csInf_le (bddBelow_Icc.mono (Set.sep_subset _ _)) hx₀_S) hx₀_lt_K₁
    have hd₁_eq_d' : d₁ = d' := by
      refine dSeq_succ_eq_of_forall_le_and_exists_gt g K₀ K₁ K₃ 0 0 (k := 0)
        ⟨lt_of_le_of_lt hxm.1 hxm_lt_d', by simpa using hd'_lt_K₁⟩ (fun y hy ↦ ?_) fun x hx ↦ ?_
      · rw [dSeq_zero, sub_zero] at hy; rw [pbcMap_zero, cSeq_zero, add_zero]
        exact le_trans (hant₁ hs_mem.1 ⟨le_trans hs_mem.1.1 hy.1, hy.2⟩ hy.1) hs_mem.2
      · simp only [pbcMap_zero, cSeq_zero, add_zero]
        exact (le_or_gt x xm).elim
          (fun hle ↦ ⟨xm, ⟨hle, hxm_lt_d'.le⟩, hgxm_eq.symm ▸ by linarith [hgm_gt, h.delta_nonneg]⟩)
          fun hgt ↦ ⟨x, ⟨le_rfl, hx.2.le⟩, not_le.mp fun hle_K₃ ↦
            not_lt_of_ge (csInf_le (bddBelow_Icc.mono (Set.sep_subset _ _))
              ⟨⟨hgt.le, le_trans hx.2.le hs_mem.1.2⟩, hle_K₃⟩) hx.2⟩
    rw [hd₁_eq_d']
    exact not_le.mp fun hge ↦
      not_lt_of_ge (le_trans (hant₁ hs_mem.1 ⟨hxm_le, hdStar_lt_K₁.le⟩ hge) hs_mem.2)
        (lt_trans hcStar_gt_K₃ hgdStar_gt)
  have hencl : c₁ < cStar ∧ g d₁ ≤ c₁ ∧ d₁ ≤ g c₁ := by
    rcases eq_or_lt_of_le hc₁_ge_K₃ with hc₁_eq | hc₁_gt
    · exact ⟨hc₁_eq ▸ hcStar_gt_K₃, hgd₁_eq ▸ hc₁_ge_K₃,
        by rw [← hc₁_eq, h.map_K₃]; linarith [hd₁_lt_K₁, h.lt_K₂, h.lt_K₃]⟩
    · obtain ⟨hc₁_lt_gm0, hgc₁_eq⟩ := heq_c0 0 (by simpa using hc₁_gt)
      rw [pbcMap_zero] at hgc₁_eq; have hc₁_lt_gm : c₁ < gMax g K₀ K₁ δ := hgMax_eq ▸ hc₁_lt_gm0
      refine ⟨not_le.mp fun hge ↦ ?_, hgd₁_eq ▸ hc₁_ge_K₃, hgc₁_eq.ge⟩
      have hle := hant₃ ⟨hcStar_gt_K₃.le, hcStar_le_gm⟩ ⟨hc₁_ge_K₃, hc₁_lt_gm.le⟩ hge
      linarith [hgc₁_eq, hgcStar_lt, hdStar_lt_d₁]
  obtain ⟨d₀, c₀, hdStar_lt_d₀, hd₀_le_d₁, hc₁_le_c₀, hc₀_lt_cStar, hgd₀, hgc₀⟩ :=
    exists_two_cycle_antitone h.continuous hdStar_lt_d₁ hencl.1
      (hant₁.mono (Set.Icc_subset_Icc hxm_le hd₁_lt_K₁.le)) hgdStar_gt hencl.2.1 hencl.2.2
      hgcStar_lt
  have hd₀_lt_K₁ : d₀ < K₁ := lt_of_le_of_lt hd₀_le_d₁ hd₁_lt_K₁
  have hc₀_gt_K₃ : K₃ < c₀ := lt_of_le_of_ne (le_trans hc₁_ge_K₃ hc₁_le_c₀) fun heq ↦
    not_lt_of_ge hd₀_le_d₁ (by linarith [hgc₀, heq ▸ h.map_K₃, hd₁_lt_K₁, h.lt_K₂, h.lt_K₃])
  have hmvt₁ : g dStar - g d₀ ≤ L₁ * (d₀ - dStar) :=
    sub_le_mul_sub_of_neg_le_deriv h.continuous.continuousOn hdiff₁ hderiv₁
      ⟨hxm_le, le_trans hdStar_lt_d₀.le hd₀_le_d₁⟩ ⟨le_trans hxm_le hdStar_lt_d₀.le, hd₀_le_d₁⟩
      hdStar_lt_d₀.le
  have hmvt₃ : g c₀ - g cStar ≤ L₃ * (cStar - c₀) :=
    sub_le_mul_sub_of_neg_le_deriv h.continuous.continuousOn hdiff₃ hderiv₃
      ⟨hc₁_le_c₀, le_trans hc₀_lt_cStar.le hcStar_le_gm⟩
      ⟨le_trans hc₁_le_c₀ hc₀_lt_cStar.le, hcStar_le_gm⟩ hc₀_lt_cStar.le
  have hG_d₀_lt : pbcMap g αStar d₀ < g d₀ := by
    have hid : g d₀ - pbcMap g αStar d₀ = αStar * (g d₀ - d₀) := by rw [pbcMap_apply]; ring
    linarith [mul_pos hα_pos (h.sub_pos_Ioo_K₀_K₁ ⟨lt_trans hK₀_lt_dStar hdStar_lt_d₀, hd₀_lt_K₁⟩)]
  have hG_c₀_gt : g c₀ < pbcMap g αStar c₀ := by
    have hup : c₀ ∈ upperIoo K₃ K₄ := mem_upperIoo.mpr ⟨hc₀_gt_K₃, lt_of_le_of_lt
      (WithTop.coe_le_coe.mpr (le_trans hc₀_lt_cStar.le hcStar_le_gm)) h.gMax_coe_lt_K₄⟩
    have hid : pbcMap g αStar c₀ - g c₀ = αStar * (c₀ - g c₀) := by rw [pbcMap_apply]; ring
    linarith [mul_pos hα_pos (by linarith [h.sub_neg_upperIoo_K₃_K₄ hup] : 0 < c₀ - g c₀)]
  have hstep₁ : cStar - c₀ < ((1 - αStar) * L₁ - αStar) * (d₀ - dStar) := by
    have hid : pbcMap g αStar dStar - pbcMap g αStar d₀ =
        (1 - αStar) * (g dStar - g d₀) + αStar * (dStar - d₀) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    have heq : (1 - αStar) * (L₁ * (d₀ - dStar)) + αStar * (dStar - d₀) =
        ((1 - αStar) * L₁ - αStar) * (d₀ - dStar) := by ring
    linarith [hGd, hgd₀, hG_d₀_lt, mul_le_mul_of_nonneg_left hmvt₁ (sub_pos.mpr hαStar.2).le]
  have hstep₃ : d₀ - dStar < ((1 - αStar) * L₃ - αStar) * (cStar - c₀) := by
    have hid : pbcMap g αStar c₀ - pbcMap g αStar cStar =
        (1 - αStar) * (g c₀ - g cStar) + αStar * (c₀ - cStar) := by
      rw [pbcMap_apply, pbcMap_apply]; ring
    have heq : (1 - αStar) * (L₃ * (cStar - c₀)) + αStar * (c₀ - cStar) =
        ((1 - αStar) * L₃ - αStar) * (cStar - c₀) := by ring
    linarith [hGc, hgc₀, hG_c₀_gt, mul_le_mul_of_nonneg_left hmvt₃ (sub_pos.mpr hαStar.2).le]
  have hdd_pos : 0 < d₀ - dStar := sub_pos.mpr hdStar_lt_d₀
  have hcc_pos : 0 < cStar - c₀ := sub_pos.mpr hc₀_lt_cStar
  have hpos₁ : 0 < (1 - αStar) * L₁ - αStar :=
    pos_of_mul_pos_left (lt_trans hcc_pos hstep₁) hdd_pos.le
  have hpos₃ : 0 < (1 - αStar) * L₃ - αStar :=
    pos_of_mul_pos_left (lt_trans hdd_pos hstep₃) hcc_pos.le
  have hprod := mul_one_sub_mul_sub_lt_one_of_pos hL₁ hL₃ hα_z hpos₁ hpos₃
  exact (calc d₀ - dStar < ((1 - αStar) * L₃ - αStar) * (cStar - c₀) := hstep₃
    _ < ((1 - αStar) * L₃ - αStar) * (((1 - αStar) * L₁ - αStar) * (d₀ - dStar)) :=
        mul_lt_mul_of_pos_left hstep₁ hpos₃
    _ = (((1 - αStar) * L₃ - αStar) * ((1 - αStar) * L₁ - αStar)) * (d₀ - dStar) := by ring
    _ < 1 * (d₀ - dStar) := mul_lt_mul_of_pos_right hprod hdd_pos
    _ = d₀ - dStar := one_mul _).false

/-- Global stabilization corollary under controls in $(\underline{\alpha}_1, 1)$. -/
theorem tendsto_isFixedPt_of_gt_underAlphaOne (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {xm L₁ L₃ αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hxm : xm ∈ Set.Icc K₀ (K₁ - δ)) (hxm_max : ∀ y ∈ Set.Icc K₀ (K₁ - δ), g y ≤ g xm)
    (hant₁ : AntitoneOn g (Set.Icc xm K₁)) (hant₃ : AntitoneOn g (Set.Icc K₃ (gMax g K₀ K₁ δ)))
    (hL₁ : 0 < L₁) (hL₃ : 0 < L₃)
    (hdiff₁ : DifferentiableOn ℝ g (Set.Ioo xm (dSeq g K₀ K₁ K₃ 0 0 1)))
    (hderiv₁ : ∀ x ∈ Set.Ioo xm (dSeq g K₀ K₁ K₃ 0 0 1), -L₁ ≤ deriv g x)
    (hdiff₃ : DifferentiableOn ℝ g (Set.Ioo (cSeq g K₀ K₁ K₃ 0 0 1) (gMax g K₀ K₁ δ)))
    (hderiv₃ : ∀ x ∈ Set.Ioo (cSeq g K₀ K₁ K₃ 0 0 1) (gMax g K₀ K₁ δ), -L₃ ≤ deriv g x)
    (hαStar : αStar ∈ Set.Ioo (underAlphaOne (alphaZero g K₁ K₂ K₃ L δ) L₁ L₃) 1)
    (hαTop : αTop ∈ Set.Ioo αStar 1) (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution g αSeq x) (hx0 : x 0 ∈ upperIoo K₀ K₄) :
    ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) :=
  h.tendsto_isFixedPt_of_gt_underAlpha
    ⟨lt_of_le_of_lt (h.underAlpha_le_underAlphaOne hxm hxm_max hant₁ hant₃ hL₁ hL₃
      hdiff₁ hderiv₁ hdiff₃ hderiv₃) hαStar.1, hαStar.2⟩ hαTop hαSeq hx hx0

end AlphaOneEstimate

end IsFourEquilibriaMap

/-! ### 3. Erratum 2 Counterexample for Attracting-Sequence Strict Inequalities -/

/-- Explicit continuous piecewise-linear map on $\mathbb{R}$ satisfying `IsFourEquilibriaMap`
($K_0 = 0, K_1 = 30, K_2 = 33, K_3 = 36, K_4 = \top, L = 3/2, \delta = 1$) and
`HasTwoSidedOvershoot`. -/
noncomputable def erratum2Map (x : ℝ) : ℝ :=
  if x ≤ 29 then
    if x ≤ 0 then 0 else if x ≤ 10 then (159 / 10) * x
    else if x ≤ 27 then 219 - 6 * x else if x ≤ 28 then 111 - 2 * x else 727 - 24 * x
  else
    if x ≤ 153 / 5 then 60 - x else if x ≤ 177 / 5 then (3 / 2) * x - 33 / 2
    else if x ≤ 37 then 72 - x else if x ≤ 38 then 1293 - 34 * x else 1

/-- Unapplied definitional unfolding of `erratum2Map`. -/
lemma erratum2Map_def :
    erratum2Map = fun x ↦
      if x ≤ 29 then
        if x ≤ 0 then 0 else if x ≤ 10 then (159 / 10) * x
        else if x ≤ 27 then 219 - 6 * x else if x ≤ 28 then 111 - 2 * x else 727 - 24 * x
      else
        if x ≤ 153 / 5 then 60 - x else if x ≤ 177 / 5 then (3 / 2) * x - 33 / 2
        else if x ≤ 37 then 72 - x else if x ≤ 38 then 1293 - 34 * x else 1 := by rfl

@[simp, grind =]
lemma erratum2Map_apply (x : ℝ) :
    erratum2Map x =
      if x ≤ 29 then
        if x ≤ 0 then 0 else if x ≤ 10 then (159 / 10) * x
        else if x ≤ 27 then 219 - 6 * x else if x ≤ 28 then 111 - 2 * x else 727 - 24 * x
      else
        if x ≤ 153 / 5 then 60 - x else if x ≤ 177 / 5 then (3 / 2) * x - 33 / 2
        else if x ≤ 37 then 72 - x else if x ≤ 38 then 1293 - 34 * x else 1 := by rfl

private lemma cont_if_le {f g : ℝ → ℝ} {c : ℝ} (hf : Continuous f) (hg : Continuous g)
    (hfg : f c = g c) : Continuous (fun x ↦ if x ≤ c then f x else g x) :=
  hf.if_le hg continuous_id continuous_const fun _ hx ↦ hx ▸ hfg

/-- Continuity of `erratum2Map` on $\mathbb{R}$. -/
theorem continuous_erratum2Map : Continuous erratum2Map := by
  rw [erratum2Map_def]
  have haff : ∀ a b : ℝ, Continuous (fun x : ℝ ↦ a - b * x) :=
    fun a b ↦ continuous_const.sub (continuous_const.mul continuous_id)
  exact cont_if_le
    (cont_if_le continuous_const (cont_if_le (continuous_const.mul continuous_id)
      (cont_if_le (haff 219 6) (cont_if_le (haff 111 2) (haff 727 24) (by norm_num))
        (by norm_num)) (by norm_num)) (by norm_num))
    (cont_if_le (continuous_const.sub continuous_id)
      (cont_if_le ((continuous_const.mul continuous_id).sub continuous_const)
        (cont_if_le (continuous_const.sub continuous_id)
          (cont_if_le (haff 1293 34) continuous_const (by norm_num)) (by norm_num))
        (by norm_num)) (by norm_num)) (by norm_num)

private lemma erratum2Map_le_29 {x : ℝ} (hx : x ≤ 29) : erratum2Map x =
    if x ≤ 0 then 0 else if x ≤ 10 then (159 / 10) * x
    else if x ≤ 27 then 219 - 6 * x else if x ≤ 28 then 111 - 2 * x else 727 - 24 * x := by
  rw [erratum2Map_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

private lemma erratum2Map_gt_29 {x : ℝ} (hx : 29 < x) : erratum2Map x =
    if x ≤ 153 / 5 then 60 - x else if x ≤ 177 / 5 then (3 / 2) * x - 33 / 2
    else if x ≤ 37 then 72 - x else if x ≤ 38 then 1293 - 34 * x else 1 := by
  rw [erratum2Map_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hx)]

/-- `erratum2Map` satisfies `IsFourEquilibriaMap` on $[0, \infty)$ with $K_1 = 30, K_2 = 33,
K_3 = 36, L = 3/2, \delta = 1$. -/
theorem isFourEquilibriaMap_erratum2Map :
    IsFourEquilibriaMap erratum2Map 0 30 33 36 ⊤ (3 / 2) 1 := by
  have hpos_gt0 : ∀ x : ℝ, 0 < x → 0 < erratum2Map x := fun x hx ↦ by
    rcases le_or_gt x 29 with h29 | h29
    · rw [erratum2Map_le_29 h29]; split_ifs <;> linarith
    · rw [erratum2Map_gt_29 h29]; split_ifs <;> linarith
  rw [isFourEquilibriaMap_iff]
  refine ⟨continuous_erratum2Map, ?_, ⟨by norm_num, by norm_num, by norm_num, WithTop.coe_lt_top _⟩,
    by simp only [erratum2Map_apply]; norm_num, ?_, ⟨?_, ?_, ?_, ?_⟩, by norm_num,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, WithTop.coe_lt_top _⟩, ⟨?_, ?_⟩⟩
  · intro x hx; rw [upperIco_top, Set.mem_Ici] at hx ⊢
    exact (eq_or_lt_of_le hx).elim (fun h0 ↦ by rw [← h0, erratum2Map_apply]; norm_num)
      fun hpos ↦ (hpos_gt0 x hpos).le
  · intro x hx; rw [upperIoo_top, Set.mem_Ioi] at hx; exact hpos_gt0 x hx
  · intro x hx; rcases le_or_gt x 29 with h29 | h29
    · rw [erratum2Map_le_29 h29]; split_ifs <;> linarith [hx.1]
    · rw [erratum2Map_gt_29 h29]; split_ifs <;> linarith [hx.2]
  · intro x hx; rw [erratum2Map_gt_29 (by linarith [hx.1])]; split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx; rw [erratum2Map_gt_29 (by linarith [hx.1])]; split_ifs <;> linarith [hx.1, hx.2]
  · intro x hx; rw [upperIoo_top, Set.mem_Ioi] at hx
    rw [erratum2Map_gt_29 (by linarith)]; split_ifs <;> linarith
  · intro x hx; rw [erratum2Map_gt_29 (by linarith [hx.1]), abs_le]
    rcases le_or_gt x 30 with h30 | h30
    · rw [abs_of_nonneg (by linarith : 0 ≤ 30 - x)]; constructor <;> (split_ifs <;> linarith)
    · rw [abs_of_neg (by linarith : 30 - x < 0)]; constructor <;> (split_ifs <;> linarith [hx.2])
  · intro x hx; rw [erratum2Map_gt_29 (by linarith [hx.1]), abs_le]
    rcases le_or_gt x 36 with h36 | h36
    · rw [abs_of_nonpos (by linarith : x - 36 ≤ 0)]; constructor <;> (split_ifs <;> linarith [hx.1])
    · rw [abs_of_pos (by linarith : 0 < x - 36)]; constructor <;> (split_ifs <;> linarith [hx.2])

/-- Exact overshoot maximum `gMax erratum2Map 0 30 1 = 159`. -/
theorem gMax_erratum2Map : gMax erratum2Map 0 30 1 = 159 := by
  refine le_antisymm (by
    rw [gMax_def]; refine csSup_le ((Set.nonempty_Icc.mpr (by norm_num)).image erratum2Map) ?_
    rintro _ ⟨x, hx, rfl⟩; rw [erratum2Map_le_29 (by linarith [hx.2])]
    split_ifs <;> linarith [hx.1, hx.2]) ?_
  have h10 : erratum2Map 10 = 159 := by rw [erratum2Map_apply]; norm_num
  exact h10 ▸ isFourEquilibriaMap_erratum2Map.map_le_gMax ⟨by norm_num, by norm_num⟩

/-- `erratum2Map` satisfies `HasTwoSidedOvershoot`. -/
theorem hasTwoSidedOvershoot_erratum2Map : HasTwoSidedOvershoot erratum2Map 0 30 36 1 := by
  rw [hasTwoSidedOvershoot_iff, gMax_erratum2Map]
  have hle := isFourEquilibriaMap_erratum2Map.gMaxMin_le_map
    (x := 38) ⟨by norm_num, by rw [gMax_erratum2Map]; norm_num⟩
  have h38 : erratum2Map 38 = 1 := by rw [erratum2Map_apply]; norm_num
  exact ⟨by norm_num, by linarith⟩

/-- Simultaneous counterexample to the unguarded strict claims in `\label{lem:propseqcd}` (i),
(iv), and (vi) on a single map satisfying both `IsFourEquilibriaMap` and `HasTwoSidedOvershoot`. -/
theorem erratum2_propseqcd_strict_claims_false :
    ∃ (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ : ℝ),
      IsFourEquilibriaMap g K₀ K₁ K₂ K₃ ⊤ L δ ∧ HasTwoSidedOvershoot g K₀ K₁ K₃ δ ∧
      (∃ β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1, (1 : ℕ∞) < kZero g K₀ K₁ K₃ δ β ∧
        ∃ x ∈ Set.Ioo (dSeq g K₀ K₁ K₃ δ β 1) (K₁ - δ), pbcMap g β x = cSeq g K₀ K₁ K₃ δ β 0) ∧
      (∃ β₁ β₂ : ℝ, β₂ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 ∧ β₁ ∈ Set.Ioo β₂ 1 ∧
        dLim g K₀ K₁ K₃ δ β₁ = K₁ - δ ∧ cLim g K₀ K₁ K₃ δ β₁ = K₃ + δ ∧
        dSeq g K₀ K₁ K₃ δ β₁ 1 = dSeq g K₀ K₁ K₃ δ β₂ 1 ∧
        cSeq g K₀ K₁ K₃ δ β₁ 1 = cSeq g K₀ K₁ K₃ δ β₂ 1) := by
  have h4 := isFourEquilibriaMap_erratum2Map
  have hα0_le : alphaZero erratum2Map 30 33 36 (3 / 2) 1 ≤ 3 / 5 := by
    have := h4.alphaZero_le_div; linarith
  refine ⟨erratum2Map, 0, 30, 33, 36, 3 / 2, 1, h4, hasTwoSidedOvershoot_erratum2Map, ?_, ?_⟩
  · have hβ : (2 / 3 : ℝ) ∈ Set.Ioo (alphaZero erratum2Map 30 33 36 (3 / 2) 1) 1 :=
      ⟨by linarith, by norm_num⟩
    have hd1 : dSeq erratum2Map 0 30 36 1 (2 / 3) 1 = 27 := by
      refine IsFourEquilibriaMap.dSeq_succ_eq_of_forall_le_and_exists_gt erratum2Map 0 30 36 1
        (2 / 3) (k := 0) ⟨by norm_num, by rw [dSeq_zero]; norm_num⟩ (fun y hy ↦ ?_) fun x hx ↦ ?_
      · rw [dSeq_zero] at hy; rw [cSeq_zero, pbcMap_apply, erratum2Map_le_29 (by linarith [hy.2])]
        split_ifs <;> linarith [hy.1, hy.2]
      · rw [cSeq_zero]; exact (le_or_gt x 10).elim
          (fun h10 ↦ ⟨10, ⟨h10, by norm_num⟩, by rw [pbcMap_apply, erratum2Map_apply]; norm_num⟩)
          fun h10 ↦ ⟨x, ⟨le_rfl, hx.2.le⟩, by
            rw [pbcMap_apply, erratum2Map_le_29 (by linarith [hx.2])]
            split_ifs <;> linarith [hx.2]⟩
    have hp26 : pbcMap erratum2Map (2 / 3) 26 = 115 / 3 := by
      rw [pbcMap_apply, erratum2Map_apply]; norm_num
    have hp38 : pbcMap erratum2Map (2 / 3) 38 = 77 / 3 := by
      rw [pbcMap_apply, erratum2Map_apply]; norm_num
    have hc1_gt : cSeq erratum2Map 0 30 36 1 (2 / 3) 0 < cSeq erratum2Map 0 30 36 1 (2 / 3) 1 := by
      refine lt_of_le_of_ne (h4.monotone_cSeq hβ (Nat.zero_le 1)) fun heq ↦ ?_
      have hall := (h4.cSeq_succ_eq_self_iff_of_gt (k := 0)
        (by rw [hd1, cSeq_zero, pbcMap_apply, erratum2Map_apply]; norm_num)).mp heq.symm
      linarith [hall 38 ⟨by rw [cSeq_zero]; norm_num, by rw [gMax_erratum2Map]; norm_num⟩, hd1]
    have hc1_le_38 : cSeq erratum2Map 0 30 36 1 (2 / 3) 1 ≤ 38 :=
      not_lt.mp fun hgt ↦ by linarith [h4.dSeq_le_pbcMap hβ 1 ⟨by norm_num, hgt.le⟩, hd1]
    have hd2_lt : dSeq erratum2Map 0 30 36 1 (2 / 3) 2 < 27 := by
      refine lt_of_le_of_ne (hd1 ▸ h4.antitone_dSeq hβ (Nat.le_succ 1)) fun heq ↦ ?_
      have hG27 : pbcMap erratum2Map (2 / 3) 27 < cSeq erratum2Map 0 30 36 1 (2 / 3) 1 := by
        have := h4.pbcMap_dSeq_succ_eq hβ (k := 0) (by rw [hd1, dSeq_zero]; norm_num)
        rw [hd1] at this; exact this ▸ hc1_gt
      have hall := (h4.dSeq_succ_eq_self_iff_of_lt (k := 1) (by rw [hd1]; norm_num)
        (by rwa [hd1])).mp (heq.trans hd1.symm)
      linarith [hall 26 ⟨by norm_num, by rw [hd1]; norm_num⟩]
    have hd2_ge_26 : (26 : ℝ) ≤ dSeq erratum2Map 0 30 36 1 (2 / 3) 2 :=
      not_lt.mp fun hlt ↦ by
        linarith [h4.pbcMap_le_cSeq_pred hβ (k := 2) (by omega) ⟨hlt.le, by norm_num⟩]
    have hc2_gt : cSeq erratum2Map 0 30 36 1 (2 / 3) 1 < cSeq erratum2Map 0 30 36 1 (2 / 3) 2 := by
      refine lt_of_le_of_ne (h4.monotone_cSeq hβ (Nat.le_succ 1)) fun heq ↦ ?_
      have hall := (h4.cSeq_succ_eq_self_iff_of_gt (k := 1)
        (by rw [(h4.pbcMap_cSeq_succ_eq hβ hc1_gt).2, hd1]; exact hd2_lt)).mp heq.symm
      linarith [hall 38 ⟨hc1_le_38, by rw [gMax_erratum2Map]; norm_num⟩]
    have hk0_gt : (1 : ℕ∞) < kZero erratum2Map 0 30 36 1 (2 / 3) := by
      rw [kZero_def]
      by_cases hne : ((Nat.cast : ℕ → ℕ∞) '' stopSet erratum2Map 0 30 36 1 (2 / 3)).Nonempty
      · refine lt_of_lt_of_le (by decide : (1 : ℕ∞) < ((2 : ℕ) : ℕ∞)) (le_csInf hne ?_)
        rintro _ ⟨m, hm, rfl⟩; obtain ⟨hm1, hdisj⟩ := mem_stopSet_iff.mp hm
        have hm_ne1 : m ≠ 1 := fun h1 ↦ by
          subst h1; exact hdisj.elim (fun hd_eq ↦ hd2_lt.ne (hd_eq.symm.trans hd1)) hc2_gt.ne
        exact Nat.cast_le.mpr (by omega)
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, sInf_empty]; exact ENat.natCast_lt_top 1
    refine ⟨2 / 3, hβ, hk0_gt, 55 / 2, ⟨by rw [hd1]; norm_num, by norm_num⟩, ?_⟩
    rw [cSeq_zero, pbcMap_apply, erratum2Map_apply]; norm_num
  · have hstop_ge : ∀ β : ℝ, 98 / 100 ≤ β → β < 1 → ∀ k : ℕ,
        dSeq erratum2Map 0 30 36 1 β k = 29 ∧ cSeq erratum2Map 0 30 36 1 β k = 37 := by
      intro β hβ98 hβ1 k; induction k with
      | zero => rw [dSeq_zero, cSeq_zero]; norm_num
      | succ k ih =>
        have hd_eq : dSeq erratum2Map 0 30 36 1 β (k + 1) = 29 := by
          refine (IsFourEquilibriaMap.dSeq_succ_eq_self_of_forall_le erratum2Map 0 30 36 1 β
            (k := k) fun y hy ↦ ?_).trans ih.1
          rw [ih.1] at hy; rw [ih.2, pbcMap_apply]
          nlinarith [hy.2, hβ98, hβ1, gMax_erratum2Map ▸ h4.map_le_gMax ⟨hy.1, by linarith [hy.2]⟩]
        refine ⟨hd_eq, (IsFourEquilibriaMap.cSeq_succ_eq_self_of_forall_ge erratum2Map 0 30 36 1 β
          (k := k) fun y hy ↦ ?_).trans ih.2⟩
        rw [ih.2] at hy; rw [hd_eq, pbcMap_apply]
        have hgy : 0 ≤ erratum2Map y := (mem_upperIco.mp (h4.mapsTo
          (mem_upperIco.mpr ⟨by linarith [hy.1], WithTop.coe_lt_top _⟩))).1
        nlinarith [hy.1, hβ98, hβ1, hgy]
    have h98 := hstop_ge (98 / 100) le_rfl (by norm_num)
    have h99 := hstop_ge (99 / 100) (by norm_num) (by norm_num)
    refine ⟨99 / 100, 98 / 100, ⟨by linarith, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_,
      (h99 1).1.trans (h98 1).1.symm, (h99 1).2.trans (h98 1).2.symm⟩
    · rw [dLim_def]; simp only [fun k ↦ (h99 k).1, ciInf_const]; norm_num
    · rw [cLim_def]; simp only [fun k ↦ (h99 k).2, ciSup_const]; norm_num

end Papers.arxiv_2208_08980
