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

public import Papers.arxiv_2208_08980.AttractingSets

import Mathlib.Topology.ContinuousMap.Compact

/-!
# Extended Attracting Basin and Critical Control Threshold $\underline{\alpha}$

This module formalizes the extended attracting-interval convergence and critical threshold
characterization from Section 2.3 (`\label{subsec:trap2}`) and Appendix 6.1 of Elena Braverman and
Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy prediction-based control*
(`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`), proved
under standard Lean axioms:

1. Convergence on the extended attracting interval $(\hat{d}(\alpha_*), \hat{c}(\alpha_*))$
   (`\label{lem:x0beta0}`).
2. The global deterministic control threshold `underAlpha` ($\underline{\alpha}$,
   `\eqref{def:underalphacd}`), nonemptiness, bounds $\underline{\alpha}_0 \le \underline{\alpha}
   < 1$, and its equivalence with finite stopping $k_0(\alpha) < \infty$ (`\label{lem:k0}`).

Global deterministic stabilization above $\underline{\alpha}$ (`\label{thm:detcd}`), the
derivative-based upper bound $\underline{\alpha}_1$ (Appendix 6.2), and the Erratum 2
counterexample are formalized in `Papers.«arxiv-2208.08980».AlphaEstimation`.

## Main declarations

* `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_isFixedPt_of_mem_Ioo_dLim_cLim`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.tendsto_K₁_or_K₃_of_mem_Ioo_dLim_cLim`:
  convergence on $(\hat{d}(\alpha_*), \hat{c}(\alpha_*))$.
* `Papers.«arxiv-2208.08980».underAlphaSet`, `Papers.«arxiv-2208.08980».underAlpha`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.alphaZero_eq_underAlpha_iff_forall_kZero_lt_top`,
  `Papers.«arxiv-2208.08980».IsFourEquilibriaMap.alphaZero_lt_underAlpha_iff_exists_kZero_eq_top`:
  global control threshold $\underline{\alpha}$ and finite-stopping dichotomy.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{lem:x0beta0}` (lines 418--424, 1090--1102):
    `tendsto_isFixedPt_of_mem_Ioo_dLim_cLim`, `tendsto_K₁_or_K₃_of_mem_Ioo_dLim_cLim`.
  * `\eqref{def:underalphacd}` (lines 430--435): `underAlphaSet`, `underAlpha`,
    `nonempty_underAlphaSet`, `alphaZero_le_underAlpha`, `underAlpha_lt_one`.
  * `\label{lem:k0}` (lines 438--446, 1105--1119):
    `alphaZero_eq_underAlpha_iff_forall_kZero_lt_top`,
    `alphaZero_lt_underAlpha_iff_exists_kZero_eq_top`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Convergence on the Extended Attracting Interval -/

namespace IsFourEquilibriaMap

section ExtendedAttracting

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Finite-step induction: every PBC trajectory starting in $[d_k(\alpha_*), c_k(\alpha_*)]$ under
controls in $[\alpha_*, \alpha^*]$ ($\underline{\alpha}_0 < \alpha_* \le \alpha^* < 1$) converges
to $K_1$, $K_3$, or hits $K_2$. -/
theorem tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Icc_dSeq_cSeq
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {αStar αTop : ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (k : ℕ) :
    ∀ {αSeq x : ℕ → ℝ}, (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) → IsPBCSolution g αSeq x →
      x 0 ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ αStar k) (cSeq g K₀ K₁ K₃ δ αStar k) →
      Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) ∨
        (∃ N : ℕ, x N = K₂ ∧ Filter.Tendsto x Filter.atTop (nhds K₂)) := by
  have hαStar_pos : 0 < αStar := lt_trans h.alphaZero_pos hαStar.1
  induction k with
  | zero =>
    intro αSeq x hαSeq hx hx0
    rw [dSeq_zero, cSeq_zero] at hx0
    exact h.tendsto_of_mem_Icc_firstTrap hαStar hαTop hαSeq hx (N := 0) hx0
  | succ k ih =>
    have hhalf : ∀ {αSeq x : ℕ → ℝ}, (∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) →
        IsPBCSolution g αSeq x →
        x 0 ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (cSeq g K₀ K₁ K₃ δ αStar k) →
        Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) ∨
          (∃ N : ℕ, x N = K₂ ∧ Filter.Tendsto x Filter.atTop (nhds K₂)) := by
      intro αSeq x hαSeq hx hx0
      have hdk1 := h.dSeq_mem_Ioc hαStar (k + 1)
      have hdk := h.dSeq_mem_Ioc hαStar k
      by_cases hstay : ∀ n : ℕ, x n ∈ Set.Ico (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (K₁ - δ)
      · exact Or.inl (h.tendsto_K₁_of_forall_mem_left (N := 0) hαStar hαTop hαSeq hx
          fun n ↦ ⟨lt_of_lt_of_le hdk1.1 (hstay n).1, (hstay n).2⟩)
      · classical
        have hex : ∃ n : ℕ, x n ∉ Set.Ico (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (K₁ - δ) := by
          push Not at hstay; exact hstay
        set N := Nat.find hex with hN_def
        have hN_not : x N ∉ Set.Ico (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (K₁ - δ) :=
          Nat.find_spec hex
        have hxN_mem : x N ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ αStar k) (cSeq g K₀ K₁ K₃ δ αStar k) := by
          rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
          · rw [hN0] at hN_not ⊢
            have hge : K₁ - δ ≤ x 0 := by
              by_contra hlt; push Not at hlt; exact hN_not ⟨hx0.1, hlt⟩
            exact ⟨le_trans hdk.2 hge, hx0.2⟩
          · have hprev : x (N - 1) ∈ Set.Ico (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (K₁ - δ) :=
              not_not.mp (Nat.find_min hex (Nat.sub_lt hN_pos Nat.one_pos))
            have hK₀_lt : K₀ < x (N - 1) := lt_of_lt_of_le hdk1.1 hprev.1
            have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨hK₀_lt, by linarith [hprev.2, h.delta_nonneg]⟩
            have hstep_gt : x (N - 1) < x N := by
              have h1α : 0 < 1 - αSeq (N - 1) :=
                sub_pos.mpr (lt_of_le_of_lt (hαSeq (N - 1)).2 hαTop.2)
              have hstep := hx.step_eq_pbcMap (N - 1)
              rw [Nat.sub_add_cancel hN_pos] at hstep
              linarith [mul_pos h1α hdisp, hstep, pbcMap_sub_self g (αSeq (N - 1)) (x (N - 1))]
            have hle_αStar : x N ≤ pbcMap g αStar (x (N - 1)) := by
              have hstep := hx.step_eq_pbcMap (N - 1)
              rw [Nat.sub_add_cancel hN_pos] at hstep
              have hid : pbcMap g αStar (x (N - 1)) - pbcMap g (αSeq (N - 1)) (x (N - 1)) =
                  (αSeq (N - 1) - αStar) * (g (x (N - 1)) - x (N - 1)) := by
                rw [pbcMap_apply, pbcMap_apply]; ring
              linarith [mul_nonneg (sub_nonneg.mpr (hαSeq (N - 1)).1) hdisp.le, hid, hstep]
            have hle_ck : x N ≤ cSeq g K₀ K₁ K₃ δ αStar k :=
              le_trans hle_αStar (by
                simpa using h.pbcMap_le_cSeq_pred hαStar (Nat.le_add_left 1 k)
                  ⟨hprev.1, hprev.2.le⟩)
            have hge : K₁ - δ ≤ x N := by
              by_contra hlt; push Not at hlt
              exact hN_not ⟨le_trans hprev.1 hstep_gt.le, hlt⟩
            exact ⟨le_trans hdk.2 hge, hle_ck⟩
        have hres := ih (fun n ↦ hαSeq (n + N)) (hx.shift N) (by simpa using hxN_mem)
        rcases hres with h1 | h3 | ⟨M, hM, h2⟩
        · exact Or.inl ((Filter.tendsto_add_atTop_iff_nat N).mp h1)
        · exact Or.inr (Or.inl ((Filter.tendsto_add_atTop_iff_nat N).mp h3))
        · exact Or.inr (Or.inr ⟨M + N, hM, (Filter.tendsto_add_atTop_iff_nat N).mp h2⟩)
    intro αSeq x hαSeq hx hx0
    have hck := h.add_delta_le_cSeq hαStar k
    have hck1_lt : (cSeq g K₀ K₁ K₃ δ αStar (k + 1) : WithTop ℝ) < K₄ := by
      rcases le_or_gt (gMax g K₀ K₁ δ) (K₃ + δ) with hgm | hgm
      · have hle : cSeq g K₀ K₁ K₃ δ αStar (k + 1) ≤ K₃ + δ := by
          have : ∀ m, cSeq g K₀ K₁ K₃ δ αStar m = K₃ + δ := fun m ↦ by
            induction m with
            | zero => simp
            | succ m ihm =>
              rw [cSeq_succ_eq_self_of_forall_ge g K₀ K₁ K₃ δ αStar]
              · exact ihm
              · intro y hy; rw [ihm] at hy
                exact False.elim (not_lt_of_ge hgm (lt_of_le_of_lt hy.1 hy.2))
          exact (this (k + 1)).le
        exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr hle) h.add_delta_coe_lt_K₄
      · exact lt_of_le_of_lt (WithTop.coe_le_coe.mpr (h.cSeq_le_gMax hgm.le hαStar (k + 1)))
          h.gMax_coe_lt_K₄
    by_cases hstay : ∀ n : ℕ, x n ∈ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar k)
        (cSeq g K₀ K₁ K₃ δ αStar (k + 1))
    · exact Or.inr (Or.inl (h.tendsto_K₃_of_forall_mem_right (N := 0) hαStar hαTop hαSeq hx
        fun n ↦ mem_upperIoo.mpr ⟨lt_of_le_of_lt hck (hstay n).1,
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr (hstay n).2) hck1_lt⟩))
    · classical
      have hex : ∃ n : ℕ, x n ∉ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar k)
          (cSeq g K₀ K₁ K₃ δ αStar (k + 1)) := by
        push Not at hstay; exact hstay
      set N := Nat.find hex with hN_def
      have hN_not : x N ∉ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar k)
          (cSeq g K₀ K₁ K₃ δ αStar (k + 1)) := Nat.find_spec hex
      have hxN_mem :
          x N ∈ Set.Icc (dSeq g K₀ K₁ K₃ δ αStar (k + 1)) (cSeq g K₀ K₁ K₃ δ αStar k) := by
        rcases Nat.eq_zero_or_pos N with hN0 | hN_pos
        · rw [hN0] at hN_not ⊢
          have hle : x 0 ≤ cSeq g K₀ K₁ K₃ δ αStar k := by
            by_contra hgt; push Not at hgt; exact hN_not ⟨hgt, hx0.2⟩
          exact ⟨hx0.1, hle⟩
        · have hprev : x (N - 1) ∈ Set.Ioc (cSeq g K₀ K₁ K₃ δ αStar k)
              (cSeq g K₀ K₁ K₃ δ αStar (k + 1)) :=
            not_not.mp (Nat.find_min hex (Nat.sub_lt hN_pos Nat.one_pos))
          have hup : x (N - 1) ∈ upperIoo K₃ K₄ :=
            mem_upperIoo.mpr ⟨by linarith [hck, hprev.1, h.delta_nonneg],
              lt_of_le_of_lt (WithTop.coe_le_coe.mpr hprev.2) hck1_lt⟩
          have hdisp := h.sub_neg_upperIoo_K₃_K₄ hup
          have hstep_lt : x N < x (N - 1) := by
            have h1α : 0 < 1 - αSeq (N - 1) :=
              sub_pos.mpr (lt_of_le_of_lt (hαSeq (N - 1)).2 hαTop.2)
            have hstep := hx.step_eq_pbcMap (N - 1)
            rw [Nat.sub_add_cancel hN_pos] at hstep
            linarith [mul_neg_of_pos_of_neg h1α hdisp, hstep,
              pbcMap_sub_self g (αSeq (N - 1)) (x (N - 1))]
          have hge_αStar : pbcMap g αStar (x (N - 1)) ≤ x N := by
            have hstep := hx.step_eq_pbcMap (N - 1)
            rw [Nat.sub_add_cancel hN_pos] at hstep
            have hid : pbcMap g (αSeq (N - 1)) (x (N - 1)) - pbcMap g αStar (x (N - 1)) =
                (αSeq (N - 1) - αStar) * (x (N - 1) - g (x (N - 1))) := by
              rw [pbcMap_apply, pbcMap_apply]; ring
            linarith [mul_nonneg (sub_nonneg.mpr (hαSeq (N - 1)).1) (by linarith : 0 ≤ x (N - 1) -
              g (x (N - 1))), hid, hstep]
          have hge_dk1 : dSeq g K₀ K₁ K₃ δ αStar (k + 1) ≤ x N :=
            le_trans (h.dSeq_le_pbcMap hαStar (k + 1) ⟨le_trans hck hprev.1.le, hprev.2⟩) hge_αStar
          have hle : x N ≤ cSeq g K₀ K₁ K₃ δ αStar k := by
            by_contra hgt; push Not at hgt
            exact hN_not ⟨hgt, le_trans hstep_lt.le hprev.2⟩
          exact ⟨hge_dk1, hle⟩
      have hres := hhalf (fun n ↦ hαSeq (n + N)) (hx.shift N) (by simpa using hxN_mem)
      rcases hres with h1 | h3 | ⟨M, hM, h2⟩
      · exact Or.inl ((Filter.tendsto_add_atTop_iff_nat N).mp h1)
      · exact Or.inr (Or.inl ((Filter.tendsto_add_atTop_iff_nat N).mp h3))
      · exact Or.inr (Or.inr ⟨M + N, hM, (Filter.tendsto_add_atTop_iff_nat N).mp h2⟩)

/-- Classification of PBC trajectories starting in $(\hat{d}(\alpha_*), \hat{c}(\alpha_*))$ under
controls in $[\alpha_*, \alpha^*]$ ($\underline{\alpha}_0 < \alpha_* \le \alpha^* < 1$). -/
theorem tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Ioo_dLim_cLim
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (dLim g K₀ K₁ K₃ δ αStar) (cLim g K₀ K₁ K₃ δ αStar)) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) ∨
      (∃ N : ℕ, x N = K₂ ∧ Filter.Tendsto x Filter.atTop (nhds K₂)) := by
  obtain ⟨k₁, hk₁⟩ := exists_lt_of_ciInf_lt (by rw [← dLim_def]; exact hx0.1)
  obtain ⟨k₂, hk₂⟩ := exists_lt_of_lt_ciSup (by rw [← cLim_def]; exact hx0.2)
  exact h.tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Icc_dSeq_cSeq hαStar hαTop (max k₁ k₂) hαSeq hx
    ⟨le_trans (h.antitone_dSeq hαStar (le_max_left k₁ k₂)) hk₁.le,
      le_trans hk₂.le (h.monotone_cSeq hαStar (le_max_right k₁ k₂))⟩

/-- Convergence to a fixed point of $g$ from $x_0 \in (\hat{d}(\alpha_*), \hat{c}(\alpha_*))$ for
$\alpha_* \in (\underline{\alpha}_0, 1)$, $\alpha^* \in (\alpha_*, 1)$, and
$\alpha_n \in [\alpha_*, \alpha^*]$. -/
theorem tendsto_isFixedPt_of_mem_Ioo_dLim_cLim (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (dLim g K₀ K₁ K₃ δ αStar) (cLim g K₀ K₁ K₃ δ αStar)) :
    ∃ xLim : ℝ, Function.IsFixedPt g xLim ∧ Filter.Tendsto x Filter.atTop (nhds xLim) := by
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Ioo_dLim_cLim hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0
    with h1 | h3 | ⟨_, _, h2⟩
  · exact ⟨K₁, h.isFixedPt_K₁, h1⟩
  · exact ⟨K₃, h.isFixedPt_K₃, h3⟩
  · exact ⟨K₂, h.isFixedPt_K₂, h2⟩

/-- Convergence to $K_1$ or $K_3$ from $x_0 \in (\hat{d}(\alpha_*), \hat{c}(\alpha_*))$ when the
trajectory avoids $K_2$. -/
theorem tendsto_K₁_or_K₃_of_mem_Ioo_dLim_cLim (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hαTop : αTop ∈ Set.Ioo αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop) (hx : IsPBCSolution g αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (dLim g K₀ K₁ K₃ δ αStar) (cLim g K₀ K₁ K₃ δ αStar))
    (hne : ∀ n : ℕ, x n ≠ K₂) :
    Filter.Tendsto x Filter.atTop (nhds K₁) ∨ Filter.Tendsto x Filter.atTop (nhds K₃) := by
  rcases h.tendsto_K₁_or_K₃_or_hit_K₂_of_mem_Ioo_dLim_cLim hαStar ⟨hαTop.1.le, hαTop.2⟩ hαSeq hx hx0
    with h1 | h3 | ⟨N, hN, _⟩
  · exact Or.inl h1
  · exact Or.inr h3
  · exact False.elim (hne N hN)

end ExtendedAttracting

end IsFourEquilibriaMap

/-! ### 2. Critical Global Control Threshold $\underline{\alpha}$ and Stopping Dichotomy -/

/-- Set of control parameters $\beta \in (\underline{\alpha}_0, 1)$ breaking infinite outer
oscillation between $[K_0, K_1]$ and $(K_3, g_m]$. -/
def underAlphaSet (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ : ℝ) : Set ℝ :=
  { β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 |
    sSup (pbcMap g β '' Set.Icc K₀ K₁) < cLim g K₀ K₁ K₃ δ β ∨
      (K₃ < gMax g K₀ K₁ δ ∧
        dLim g K₀ K₁ K₃ δ β < sInf (pbcMap g β '' Set.Ioc K₃ (gMax g K₀ K₁ δ))) }

/-- Definitional unfolding of `underAlphaSet`. -/
lemma underAlphaSet_def (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ : ℝ) :
    underAlphaSet g K₀ K₁ K₂ K₃ L δ =
      { β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 |
        sSup (pbcMap g β '' Set.Icc K₀ K₁) < cLim g K₀ K₁ K₃ δ β ∨
          (K₃ < gMax g K₀ K₁ δ ∧
            dLim g K₀ K₁ K₃ δ β < sInf (pbcMap g β '' Set.Ioc K₃ (gMax g K₀ K₁ δ))) } := by rfl

@[simp, grind =]
lemma mem_underAlphaSet_iff {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ L δ β : ℝ} :
    β ∈ underAlphaSet g K₀ K₁ K₂ K₃ L δ ↔
      β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 ∧
        (sSup (pbcMap g β '' Set.Icc K₀ K₁) < cLim g K₀ K₁ K₃ δ β ∨
          (K₃ < gMax g K₀ K₁ δ ∧
            dLim g K₀ K₁ K₃ δ β < sInf (pbcMap g β '' Set.Ioc K₃ (gMax g K₀ K₁ δ)))) := by rfl

/-- Critical global deterministic stabilization threshold $\underline{\alpha}$. -/
noncomputable def underAlpha (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ : ℝ) : ℝ :=
  sInf (underAlphaSet g K₀ K₁ K₂ K₃ L δ)

/-- Definitional unfolding of `underAlpha`. -/
lemma underAlpha_def (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ : ℝ) :
    underAlpha g K₀ K₁ K₂ K₃ L δ = sInf (underAlphaSet g K₀ K₁ K₂ K₃ L δ) := by rfl

/-- `underAlphaSet` is bounded below by `alphaZero`. -/
lemma bddBelow_underAlphaSet (g : ℝ → ℝ) (K₀ K₁ K₂ K₃ L δ : ℝ) :
    BddBelow (underAlphaSet g K₀ K₁ K₂ K₃ L δ) :=
  ⟨alphaZero g K₁ K₂ K₃ L δ, fun _ hβ ↦ (mem_underAlphaSet_iff.mp hβ).1.1.le⟩

namespace IsFourEquilibriaMap

section UnderAlphaAndLemmaK0

variable {g : ℝ → ℝ} {K₀ K₁ K₂ K₃ : ℝ} {K₄ : WithTop ℝ} {L δ : ℝ}

/-- Nonemptiness of `underAlphaSet`: controls sufficiently close to $1$ satisfy
$\max_{x \in [K_0, K_1]} G(\beta, x) < K_3 \le \hat{c}(\beta)$. -/
theorem nonempty_underAlphaSet (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    (underAlphaSet g K₀ K₁ K₂ K₃ L δ).Nonempty := by
  have hε : 0 < (K₃ - K₁) / 2 := by linarith [h.lt_K₂, h.lt_K₃]
  have hunif := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_pbcMap_sub_self h.continuous K₀ K₁) ((K₃ - K₁) / 2) hε
  rw [Filter.eventually_iff_exists_mem] at hunif
  obtain ⟨s, hs, hbound⟩ := hunif
  rw [Metric.mem_nhdsWithin_iff] at hs
  obtain ⟨r, hr_pos, hr_sub⟩ := hs
  let β : ℝ := max ((alphaZero g K₁ K₂ K₃ L δ + 1) / 2) (1 - r / 2)
  have hβ_Ioo : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 := by
    refine ⟨lt_of_lt_of_le (by linarith [h.alphaZero_lt_one]) (le_max_left _ _),
      max_lt (by linarith [h.alphaZero_lt_one]) (by linarith)⟩
  have hβ_mem : β ∈ s := hr_sub ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_Ioo.2)]
    linarith [le_max_right ((alphaZero g K₁ K₂ K₃ L δ + 1) / 2) (1 - r / 2)],
    ⟨(lt_trans h.alphaZero_pos hβ_Ioo.1).le, hβ_Ioo.2⟩⟩
  have hne : (Set.Icc K₀ K₁).Nonempty := Set.nonempty_Icc.mpr h.lt_K₁.le
  obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
    (isCompact_Icc.image (continuous_pbcMap h.continuous β)).sSup_mem (hne.image _)
  have hdist := hbound β hβ_mem x₀ hx₀
  rw [Pi.zero_apply, dist_comm, Real.dist_0_eq_abs] at hdist
  have hlt_cLim : pbcMap g β x₀ < cLim g K₀ K₁ K₃ δ β := by
    have hle_cLim : K₃ + δ ≤ cLim g K₀ K₁ K₃ δ β := by
      simpa using h.cSeq_le_cLim hβ_Ioo 0
    linarith [(abs_lt.mp hdist).2, hx₀.2, h.delta_nonneg, hle_cLim]
  exact ⟨β, mem_underAlphaSet_iff.mpr ⟨hβ_Ioo, Or.inl (hx₀_eq ▸ hlt_cLim)⟩⟩

/-- Lower bound $\underline{\alpha}_0 \le \underline{\alpha}$. -/
theorem alphaZero_le_underAlpha (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    alphaZero g K₁ K₂ K₃ L δ ≤ underAlpha g K₀ K₁ K₂ K₃ L δ := by
  rw [underAlpha_def]
  exact le_csInf h.nonempty_underAlphaSet fun _ hβ ↦ (mem_underAlphaSet_iff.mp hβ).1.1.le

/-- Strict upper bound $\underline{\alpha} < 1$. -/
theorem underAlpha_lt_one (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    underAlpha g K₀ K₁ K₂ K₃ L δ < 1 := by
  obtain ⟨β, hβ⟩ := h.nonempty_underAlphaSet
  rw [underAlpha_def]
  exact lt_of_le_of_lt (csInf_le (bddBelow_underAlphaSet g K₀ K₁ K₂ K₃ L δ) hβ)
    (mem_underAlphaSet_iff.mp hβ).1.2

/-- Every $\beta \in \text{underAlphaSet}$ satisfies finite stopping $k_0(\beta) < \top$. -/
theorem kZero_lt_top_of_mem_underAlphaSet (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ underAlphaSet g K₀ K₁ K₂ K₃ L δ) : kZero g K₀ K₁ K₃ δ β < ⊤ := by
  obtain ⟨hβ_Ioo, hsup | ⟨hgm, hinf⟩⟩ := mem_underAlphaSet_iff.mp hβ
  · obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup (by rw [← cLim_def]; exact hsup)
    let m := max k 1
    have hcm : sSup (pbcMap g β '' Set.Icc K₀ K₁) < cSeq g K₀ K₁ K₃ δ β m :=
      lt_of_lt_of_le hk (h.monotone_cSeq hβ_Ioo (le_max_left k 1))
    have hd_eq : dSeq g K₀ K₁ K₃ δ β (m + 1) = dSeq g K₀ K₁ K₃ δ β m := by
      refine dSeq_succ_eq_self_of_forall_le g K₀ K₁ K₃ δ β fun y hy ↦ ?_
      have hy_Icc : y ∈ Set.Icc K₀ K₁ :=
        ⟨hy.1, by linarith [hy.2, (h.dSeq_mem_Ioc hβ_Ioo m).2, h.delta_nonneg]⟩
      exact le_trans (le_csSup (isCompact_Icc.image (continuous_pbcMap h.continuous β)).bddAbove
        (Set.mem_image_of_mem _ hy_Icc)) hcm.le
    have hm_stop : m ∈ stopSet g K₀ K₁ K₃ δ β :=
      mem_stopSet_iff.mpr ⟨le_max_right k 1, Or.inl hd_eq.symm⟩
    have hle : kZero g K₀ K₁ K₃ δ β ≤ (m : ℕ∞) := by
      rw [kZero_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hm_stop)
    exact lt_of_le_of_lt hle (ENat.natCast_lt_top m)
  · obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt (by rw [← dLim_def]; exact hinf)
    let m := max k 1
    have hdm : dSeq g K₀ K₁ K₃ δ β (m + 1) < sInf (pbcMap g β '' Set.Ioc K₃ (gMax g K₀ K₁ δ)) :=
      lt_of_le_of_lt (h.antitone_dSeq hβ_Ioo (le_trans (le_max_left k 1) (Nat.le_succ m))) hk
    have hbdd_inf : BddBelow (pbcMap g β '' Set.Ioc K₃ (gMax g K₀ K₁ δ)) :=
      (isCompact_Icc.image (continuous_pbcMap h.continuous β)).bddBelow.mono
        (Set.image_mono Set.Ioc_subset_Icc_self)
    have hc_eq : cSeq g K₀ K₁ K₃ δ β (m + 1) = cSeq g K₀ K₁ K₃ δ β m := by
      refine cSeq_succ_eq_self_of_forall_ge g K₀ K₁ K₃ δ β fun y hy ↦ ?_
      have hK₃_le : K₃ ≤ y := by linarith [h.add_delta_le_cSeq hβ_Ioo m, hy.1, h.delta_nonneg]
      rcases eq_or_lt_of_le hK₃_le with rfl | hK₃_lt
      · rw [pbcMap_of_isFixedPt h.isFixedPt_K₃]
        linarith [(h.dSeq_mem_Ioc hβ_Ioo (m + 1)).2, h.lt_K₂, h.lt_K₃, h.delta_nonneg]
      · exact le_trans hdm.le (csInf_le hbdd_inf (Set.mem_image_of_mem _ ⟨hK₃_lt, hy.2.le⟩))
    have hm_stop : m ∈ stopSet g K₀ K₁ K₃ δ β :=
      mem_stopSet_iff.mpr ⟨le_max_right k 1, Or.inr hc_eq.symm⟩
    have hle : kZero g K₀ K₁ K₃ δ β ≤ (m : ℕ∞) := by
      rw [kZero_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hm_stop)
    exact lt_of_le_of_lt hle (ENat.natCast_lt_top m)

private lemma forall_pbcMap_le_cLim_or_dLim_le_of_kZero_lt_top
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hfin : kZero g K₀ K₁ K₃ δ β < ⊤) :
    (∀ y ∈ Set.Icc K₀ (K₁ - δ), pbcMap g β y ≤ cLim g K₀ K₁ K₃ δ β) ∨
      (∀ y ∈ Set.Ico (K₃ + δ) (gMax g K₀ K₁ δ), dLim g K₀ K₁ K₃ δ β ≤ pbcMap g β y) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  have hK₀d0 : K₀ < K₁ - δ := by linarith [h.delta_lt_sub_K₁_K₀]
  by_cases hd1 : dSeq g K₀ K₁ K₃ δ β 1 = dSeq g K₀ K₁ K₃ δ β 0
  · left
    have hall := (h.dSeq_succ_eq_self_iff_of_lt (k := 0) (by simpa using hK₀d0)
      (by simpa using hd0)).mp hd1
    intro y hy
    exact le_trans (hall y (by simpa using hy)) (h.cSeq_le_cLim hβ 0)
  · have hd1_lt : dSeq g K₀ K₁ K₃ δ β 1 < K₁ - δ :=
      lt_of_le_of_ne (by simpa using h.antitone_dSeq hβ (Nat.le_succ 0)) (by simpa using hd1)
    by_cases hc1 : cSeq g K₀ K₁ K₃ δ β 1 = cSeq g K₀ K₁ K₃ δ β 0
    · right
      have hall := (h.cSeq_succ_eq_self_iff_of_gt (k := 0)
        (by rw [cSeq_zero]; exact lt_trans hd1_lt hc0)).mp hc1
      intro y hy
      exact le_trans (h.dLim_le_dSeq hβ 1) (hall y (by simpa using hy))
    · have hc1_gt : K₃ + δ < cSeq g K₀ K₁ K₃ δ β 1 :=
        lt_of_le_of_ne (by simpa using h.monotone_cSeq hβ (Nat.le_succ 0))
          (by simpa [eq_comm] using hc1)
      obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
      obtain ⟨hk₀_stop, hstab⟩ := h.dcSeq_eq_dLim_cLim_of_kZero_eq_coe hβ hk₀.symm
      obtain ⟨hk₀_ge, hstop_disj⟩ := mem_stopSet_iff.mp hk₀_stop
      have hprev_strict : dSeq g K₀ K₁ K₃ δ β k₀ < dSeq g K₀ K₁ K₃ δ β (k₀ - 1) ∧
          cSeq g K₀ K₁ K₃ δ β (k₀ - 1) < cSeq g K₀ K₁ K₃ δ β k₀ := by
        rcases eq_or_lt_of_le hk₀_ge with rfl | hk₀_gt
        · simpa using ⟨hd1_lt, hc1_gt⟩
        · have hnot_mem : k₀ - 1 ∉ stopSet g K₀ K₁ K₃ δ β := by
            intro hmem
            have hle : kZero g K₀ K₁ K₃ δ β ≤ ((k₀ - 1 : ℕ) : ℕ∞) := by
              rw [kZero_def]; exact csInf_le (OrderBot.bddBelow _) (Set.mem_image_of_mem _ hmem)
            rw [← hk₀] at hle
            have : k₀ ≤ k₀ - 1 := Nat.cast_le.mp hle
            omega
          rw [mem_stopSet_iff] at hnot_mem; push Not at hnot_mem
          obtain ⟨hd_ne, hc_ne⟩ := hnot_mem (by omega)
          rw [Nat.sub_add_cancel hk₀_ge] at hd_ne hc_ne
          exact ⟨lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.sub_le k₀ 1)) (Ne.symm hd_ne),
            lt_of_le_of_ne (h.monotone_cSeq hβ (Nat.sub_le k₀ 1)) hc_ne⟩
      by_cases hd_eq : dSeq g K₀ K₁ K₃ δ β k₀ = dSeq g K₀ K₁ K₃ δ β (k₀ + 1)
      · left
        have hGd : pbcMap g β (dSeq g K₀ K₁ K₃ δ β k₀) = cSeq g K₀ K₁ K₃ δ β (k₀ - 1) := by
          have h1 := h.pbcMap_dSeq_succ_eq hβ (k := k₀ - 1)
          rw [Nat.sub_add_cancel hk₀_ge] at h1
          exact h1 hprev_strict.1
        have hlt : pbcMap g β (dSeq g K₀ K₁ K₃ δ β k₀) < cSeq g K₀ K₁ K₃ δ β k₀ :=
          hGd ▸ hprev_strict.2
        have hall := (h.dSeq_succ_eq_self_iff_of_lt (h.dSeq_mem_Ioc hβ k₀).1 hlt).mp hd_eq.symm
        intro y hy
        rcases le_or_gt y (dSeq g K₀ K₁ K₃ δ β k₀) with hle | hgt
        · exact le_trans (hall y ⟨hy.1, hle⟩) (h.cSeq_le_cLim hβ k₀)
        · exact le_trans (h.pbcMap_le_cSeq_pred hβ hk₀_ge ⟨hgt.le, hy.2⟩)
            (h.cSeq_le_cLim hβ (k₀ - 1))
      · right
        have hc_eq : cSeq g K₀ K₁ K₃ δ β k₀ = cSeq g K₀ K₁ K₃ δ β (k₀ + 1) :=
          hstop_disj.resolve_left hd_eq
        have hd_lt : dSeq g K₀ K₁ K₃ δ β (k₀ + 1) < dSeq g K₀ K₁ K₃ δ β k₀ :=
          lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.le_succ k₀)) (Ne.symm hd_eq)
        have hGc : pbcMap g β (cSeq g K₀ K₁ K₃ δ β k₀) = dSeq g K₀ K₁ K₃ δ β k₀ := by
          have h1 := h.pbcMap_cSeq_succ_eq hβ (k := k₀ - 1)
          rw [Nat.sub_add_cancel hk₀_ge] at h1
          exact (h1 hprev_strict.2).2
        have hall := (h.cSeq_succ_eq_self_iff_of_gt (hGc ▸ hd_lt)).mp hc_eq.symm
        have hd_lim : dSeq g K₀ K₁ K₃ δ β (k₀ + 1) = dLim g K₀ K₁ K₃ δ β := (hstab _ le_rfl).1
        intro y hy
        rcases le_or_gt y (cSeq g K₀ K₁ K₃ δ β k₀) with hle | hgt
        · exact le_trans (h.dLim_le_dSeq hβ k₀) (h.dSeq_le_pbcMap hβ k₀ ⟨hy.1, hle⟩)
        · exact hd_lim ▸ hall y ⟨hgt.le, hy.2⟩

/-- Monotonicity of finite stopping in $\beta$: if $\underline{\alpha}_0 < \beta_2 < \beta_1 < 1$
and $k_0(\beta_2) < \top$, then $k_0(\beta_1) < \top$. -/
theorem kZero_lt_top_of_lt (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β₁ β₂ : ℝ}
    (hβ₂ : β₂ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hβ₁ : β₁ ∈ Set.Ioo β₂ 1)
    (hfin : kZero g K₀ K₁ K₃ δ β₂ < ⊤) : kZero g K₀ K₁ K₃ δ β₁ < ⊤ := by
  have hβ₁_Ioo : β₁ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 := ⟨lt_trans hβ₂.1 hβ₁.1, hβ₁.2⟩
  by_contra hnot; rw [lt_top_iff_ne_top, not_not] at hnot
  obtain ⟨hd0₂, hc0₂⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ₂
  obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  obtain ⟨_, hstab⟩ := h.dcSeq_eq_dLim_cLim_of_kZero_eq_coe hβ₂ hk₀.symm
  obtain ⟨hall_lt, _, _⟩ :=
    h.dLim_le_and_cLim_ge_of_kZero_eq_top_base hβ₁_Ioo hβ₁.1 hd0₂.le hc0₂.le hnot
  obtain ⟨hGd₁, hGc₁, _, _, _⟩ := h.two_cycle_dLim_cLim_of_kZero_eq_top hβ₁_Ioo hnot
  have hd_strict : dLim g K₀ K₁ K₃ δ β₁ < dLim g K₀ K₁ K₃ δ β₂ :=
    calc dLim g K₀ K₁ K₃ δ β₁
      _ ≤ dSeq g K₀ K₁ K₃ δ β₁ (k₀ + 2) := h.dLim_le_dSeq hβ₁_Ioo (k₀ + 2)
      _ < dSeq g K₀ K₁ K₃ δ β₁ (k₀ + 1) :=
          (h.dSeq_lt_and_cSeq_lt_of_lt_kZero hβ₁_Ioo (hnot ▸ ENat.natCast_lt_top (k₀ + 2))).1
      _ < dSeq g K₀ K₁ K₃ δ β₂ (k₀ + 1) := (hall_lt k₀).1
      _ = dLim g K₀ K₁ K₃ δ β₂ := (hstab (k₀ + 1) le_rfl).1
  have hc_strict : cLim g K₀ K₁ K₃ δ β₂ < cLim g K₀ K₁ K₃ δ β₁ :=
    calc cLim g K₀ K₁ K₃ δ β₂
      _ = cSeq g K₀ K₁ K₃ δ β₂ (k₀ + 1) := (hstab (k₀ + 1) le_rfl).2.symm
      _ < cSeq g K₀ K₁ K₃ δ β₁ (k₀ + 1) := (hall_lt k₀).2
      _ < cSeq g K₀ K₁ K₃ δ β₁ (k₀ + 2) :=
          (h.dSeq_lt_and_cSeq_lt_of_lt_kZero hβ₁_Ioo (hnot ▸ ENat.natCast_lt_top (k₀ + 2))).2
      _ ≤ cLim g K₀ K₁ K₃ δ β₁ := h.cSeq_le_cLim hβ₁_Ioo (k₀ + 2)
  rcases h.forall_pbcMap_le_cLim_or_dLim_le_of_kZero_lt_top hβ₂ hfin with hA | hB
  · have hd₁_mem : dLim g K₀ K₁ K₃ δ β₁ ∈ Set.Icc K₀ (K₁ - δ) :=
      ⟨by rw [dLim_def]; exact le_ciInf fun k ↦ (h.dSeq_mem_Ioc hβ₁_Ioo k).1.le,
        le_trans (h.dLim_le_dSeq hβ₁_Ioo 0) (by simp)⟩
    have hd₁_pos : 0 ≤ g (dLim g K₀ K₁ K₃ δ β₁) - dLim g K₀ K₁ K₃ δ β₁ := by
      rcases eq_or_lt_of_le hd₁_mem.1 with hK₀ | hK₀
      · rw [← hK₀, h.map_K₀, sub_self]
      · rcases eq_or_lt_of_le (show dLim g K₀ K₁ K₃ δ β₁ ≤ K₁ by
            linarith [hd₁_mem.2, h.delta_nonneg]) with hK₁ | hK₁
        · rw [hK₁, h.map_K₁, sub_self]
        · exact (h.sub_pos_Ioo_K₀_K₁ ⟨hK₀, hK₁⟩).le
    have hle : pbcMap g β₁ (dLim g K₀ K₁ K₃ δ β₁) ≤ pbcMap g β₂ (dLim g K₀ K₁ K₃ δ β₁) := by
      have hid : pbcMap g β₂ (dLim g K₀ K₁ K₃ δ β₁) - pbcMap g β₁ (dLim g K₀ K₁ K₃ δ β₁) =
          (β₁ - β₂) * (g (dLim g K₀ K₁ K₃ δ β₁) - dLim g K₀ K₁ K₃ δ β₁) := by
        rw [pbcMap_apply, pbcMap_apply]; ring
      linarith [mul_nonneg (sub_pos.mpr hβ₁.1).le hd₁_pos]
    linarith [hA _ hd₁_mem, hGd₁]
  · have hc1_gt : cSeq g K₀ K₁ K₃ δ β₁ 0 < cSeq g K₀ K₁ K₃ δ β₁ 1 :=
      (h.dSeq_lt_and_cSeq_lt_of_lt_kZero hβ₁_Ioo (hnot ▸ ENat.natCast_lt_top 1)).2
    have hgm : K₃ + δ < gMax g K₀ K₁ δ :=
      lt_trans (by simpa using hc1_gt) (h.pbcMap_cSeq_succ_eq hβ₁_Ioo hc1_gt).1
    have hB_cl : ∀ y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ),
        dLim g K₀ K₁ K₃ δ β₂ ≤ pbcMap g β₂ y := by
      have hcl : IsClosed { y : ℝ | dLim g K₀ K₁ K₃ δ β₂ ≤ pbcMap g β₂ y } :=
        isClosed_le continuous_const (continuous_pbcMap h.continuous β₂)
      have hsub := hcl.closure_subset_iff.mpr fun y hy ↦ hB y hy
      rwa [closure_Ico hgm.ne] at hsub
    have hc₁_mem : cLim g K₀ K₁ K₃ δ β₁ ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ) :=
      ⟨le_trans (by simp) (h.cSeq_le_cLim hβ₁_Ioo 0),
        by rw [cLim_def]; exact ciSup_le fun k ↦ h.cSeq_le_gMax hgm.le hβ₁_Ioo k⟩
    have hc₁_neg : g (cLim g K₀ K₁ K₃ δ β₁) - cLim g K₀ K₁ K₃ δ β₁ ≤ 0 := by
      have hK₃_lt : K₃ < cLim g K₀ K₁ K₃ δ β₁ := by
        linarith [hc_strict, h.cSeq_le_cLim hβ₂ 0, cSeq_zero g K₀ K₁ K₃ δ β₂, h.delta_nonneg]
      exact (h.sub_neg_upperIoo_K₃_K₄ (mem_upperIoo.mpr
        ⟨hK₃_lt, lt_of_le_of_lt (WithTop.coe_le_coe.mpr hc₁_mem.2) h.gMax_coe_lt_K₄⟩)).le
    have hge : pbcMap g β₂ (cLim g K₀ K₁ K₃ δ β₁) ≤ pbcMap g β₁ (cLim g K₀ K₁ K₃ δ β₁) := by
      have hid : pbcMap g β₁ (cLim g K₀ K₁ K₃ δ β₁) - pbcMap g β₂ (cLim g K₀ K₁ K₃ δ β₁) =
          (β₁ - β₂) * (cLim g K₀ K₁ K₃ δ β₁ - g (cLim g K₀ K₁ K₃ δ β₁)) := by
        rw [pbcMap_apply, pbcMap_apply]; ring
      linarith [mul_nonneg (sub_pos.mpr hβ₁.1).le (by linarith : 0 ≤ cLim g K₀ K₁ K₃ δ β₁ -
        g (cLim g K₀ K₁ K₃ δ β₁))]
    linarith [hB_cl _ hc₁_mem, hGc₁]

private def stopPred (g : ℝ → ℝ) (K₀ K₁ K₃ δ β : ℝ) (n : ℕ) : Prop :=
  if n % 2 = 0 then
    ∀ y ∈ Set.Icc K₀ (K₁ - δ), pbcMap g β y ≤ cSeq g K₀ K₁ K₃ δ β (n / 2)
  else
    ∀ y ∈ Set.Ico (K₃ + δ) (gMax g K₀ K₁ δ), dSeq g K₀ K₁ K₃ δ β (n / 2 + 1) ≤ pbcMap g β y

private lemma exists_stopPred_of_kZero_lt_top (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ)
    {β : ℝ} (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) (hfin : kZero g K₀ K₁ K₃ δ β < ⊤) :
    ∃ n : ℕ, stopPred g K₀ K₁ K₃ δ β n := by
  obtain ⟨k₀, hk₀⟩ := WithTop.ne_top_iff_exists.mp hfin.ne
  obtain ⟨_, hstab⟩ := h.dcSeq_eq_dLim_cLim_of_kZero_eq_coe hβ hk₀.symm
  rcases h.forall_pbcMap_le_cLim_or_dLim_le_of_kZero_lt_top hβ hfin with hA | hB
  · refine ⟨2 * (k₀ + 1), ?_⟩
    dsimp [stopPred]; simp only [Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_right _ (by omega : 0 < 2)]
    exact (hstab (k₀ + 1) le_rfl).2.symm ▸ hA
  · refine ⟨2 * k₀ + 1, ?_⟩
    dsimp [stopPred]; simp only [show (2 * k₀ + 1) % 2 ≠ 0 by omega, ↓reduceIte,
      show (2 * k₀ + 1) / 2 = k₀ by omega]
    exact (hstab (k₀ + 1) le_rfl).1.symm ▸ hB

private lemma active_of_forall_not_stopPred (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1) {n : ℕ}
    (hnot : ∀ m < n, ¬ stopPred g K₀ K₁ K₃ δ β m) :
    (∀ j : ℕ, 2 * j < n → dSeq g K₀ K₁ K₃ δ β (j + 1) < dSeq g K₀ K₁ K₃ δ β j) ∧
      (∀ j : ℕ, 2 * j + 1 < n → cSeq g K₀ K₁ K₃ δ β j < cSeq g K₀ K₁ K₃ δ β (j + 1)) := by
  obtain ⟨hd0, hc0⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hβ
  have hmain : ∀ j : ℕ,
      (2 * j < n → dSeq g K₀ K₁ K₃ δ β (j + 1) < dSeq g K₀ K₁ K₃ δ β j) ∧
      (2 * j + 1 < n → cSeq g K₀ K₁ K₃ δ β j < cSeq g K₀ K₁ K₃ δ β (j + 1)) := fun j ↦ by
    induction j with
    | zero =>
      have hd1 : 0 < n → dSeq g K₀ K₁ K₃ δ β 1 < dSeq g K₀ K₁ K₃ δ β 0 := by
        intro h0
        refine lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.le_succ 0)) fun heq ↦ hnot 0 h0 ?_
        dsimp [stopPred]
        have := (h.dSeq_succ_eq_self_iff_of_lt (k := 0)
          (by rw [dSeq_zero]; linarith [h.delta_lt_sub_K₁_K₀]) (by simpa using hd0)).mp heq
        simpa using this
      refine ⟨hd1, fun h1 ↦ ?_⟩
      refine lt_of_le_of_ne (h.monotone_cSeq hβ (Nat.le_succ 0)) fun heq ↦ hnot 1 h1 ?_
      dsimp [stopPred]
      have hlt : dSeq g K₀ K₁ K₃ δ β 1 < pbcMap g β (cSeq g K₀ K₁ K₃ δ β 0) :=
        lt_trans (by simpa using hd1 (by omega)) (by simpa using hc0)
      simpa using (h.cSeq_succ_eq_self_iff_of_gt (k := 0) hlt).mp heq.symm
    | succ j ih =>
      have hd_prev : 2 * (j + 1) < n → dSeq g K₀ K₁ K₃ δ β (j + 1) < dSeq g K₀ K₁ K₃ δ β j :=
        fun hlt ↦ ih.1 (by omega)
      have hc_prev : 2 * (j + 1) < n → cSeq g K₀ K₁ K₃ δ β j < cSeq g K₀ K₁ K₃ δ β (j + 1) :=
        fun hlt ↦ ih.2 (by omega)
      have hd_cur : 2 * (j + 1) < n →
          dSeq g K₀ K₁ K₃ δ β (j + 2) < dSeq g K₀ K₁ K₃ δ β (j + 1) := by
        intro hlt
        refine lt_of_le_of_ne (h.antitone_dSeq hβ (Nat.le_succ (j + 1))) fun heq ↦
          hnot (2 * (j + 1)) hlt ?_
        dsimp [stopPred]; simp only [Nat.mul_mod_right, ↓reduceIte,
          Nat.mul_div_right _ (by omega : 0 < 2)]
        have hGd := h.pbcMap_dSeq_succ_eq hβ (hd_prev hlt)
        have hall := (h.dSeq_succ_eq_self_iff_of_lt (h.dSeq_mem_Ioc hβ (j + 1)).1
          (hGd ▸ hc_prev hlt)).mp heq
        intro y hy
        rcases le_or_gt y (dSeq g K₀ K₁ K₃ δ β (j + 1)) with hle | hgt
        · exact hall y ⟨hy.1, hle⟩
        · exact le_trans (h.pbcMap_le_cSeq_pred hβ (Nat.le_add_left 1 j) ⟨hgt.le, hy.2⟩)
            (h.monotone_cSeq hβ (Nat.le_succ j))
      refine ⟨hd_cur, fun hlt ↦ ?_⟩
      refine lt_of_le_of_ne (h.monotone_cSeq hβ (Nat.le_succ (j + 1))) fun heq ↦
        hnot (2 * (j + 1) + 1) hlt ?_
      dsimp [stopPred]; simp only [show (2 * (j + 1) + 1) % 2 ≠ 0 by omega, ↓reduceIte,
        show (2 * (j + 1) + 1) / 2 = j + 1 by omega]
      have hGc := (h.pbcMap_cSeq_succ_eq hβ (hc_prev (by omega))).2
      have hall := (h.cSeq_succ_eq_self_iff_of_gt (hGc ▸ hd_cur (by omega))).mp heq.symm
      intro y hy
      rcases le_or_gt y (cSeq g K₀ K₁ K₃ δ β (j + 1)) with hle | hgt
      · exact le_trans (h.antitone_dSeq hβ (Nat.le_succ (j + 1)))
          (h.dSeq_le_pbcMap hβ (j + 1) ⟨hy.1, hle⟩)
      · exact hall y ⟨hgt.le, hy.2⟩
  exact ⟨fun j hj ↦ (hmain j).1 hj, fun j hj ↦ (hmain j).2 hj⟩

private lemma exists_mem_underAlphaSet_of_forall_kZero_lt_top
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) {a b : ℝ}
    (ha : alphaZero g K₁ K₂ K₃ L δ < a) (hab : a < b) (hb : b < 1)
    (hfin : ∀ α ∈ Set.Ioo a b, kZero g K₀ K₁ K₃ δ α < ⊤) :
    ∃ β ∈ Set.Ioo a b, β ∈ underAlphaSet g K₀ K₁ K₂ K₃ L δ := by
  classical
  have hex_n : ∃ n : ℕ, ∃ α ∈ Set.Ioo a b, stopPred g K₀ K₁ K₃ δ α n := by
    let αm := (a + b) / 2
    have hαm : αm ∈ Set.Ioo a b := ⟨by dsimp [αm]; linarith, by dsimp [αm]; linarith⟩
    obtain ⟨n, hn⟩ := h.exists_stopPred_of_kZero_lt_top ⟨lt_trans ha hαm.1, lt_trans hαm.2 hb⟩
      (hfin αm hαm)
    exact ⟨n, αm, hαm, hn⟩
  set nMin := Nat.find hex_n with hnMin_def
  obtain ⟨α₀, hα₀_ab, hα₀_stop⟩ : ∃ α ∈ Set.Ioo a b, stopPred g K₀ K₁ K₃ δ α nMin :=
    Nat.find_spec hex_n
  have hα₀ : α₀ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_trans ha hα₀_ab.1, lt_trans hα₀_ab.2 hb⟩
  let α₁ := (α₀ + b) / 2
  have hα₁_ab : α₁ ∈ Set.Ioo a b :=
    ⟨lt_trans hα₀_ab.1 (by dsimp [α₁]; linarith [hα₀_ab.2]), by dsimp [α₁]; linarith [hα₀_ab.2]⟩
  have hα₁ : α₁ ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1 :=
    ⟨lt_trans ha hα₁_ab.1, lt_trans hα₁_ab.2 hb⟩
  have hlt_α : α₀ < α₁ := by dsimp [α₁]; linarith [hα₀_ab.2]
  have hnot : ∀ m < nMin, ¬ stopPred g K₀ K₁ K₃ δ α₁ m :=
    fun m hm hpm ↦ Nat.find_min hex_n hm ⟨α₁, hα₁_ab, hpm⟩
  obtain ⟨hact_d, hact_c⟩ := h.active_of_forall_not_stopPred hα₁ hnot
  obtain ⟨hd0₀, hc0₀⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hα₀
  obtain ⟨hd0₁, hc0₁⟩ := h.pbcMap_endpoints_lt_of_mem_Ioo_alphaZero hα₁
  refine ⟨α₁, hα₁_ab, mem_underAlphaSet_iff.mpr ⟨hα₁, ?_⟩⟩
  by_cases heven : nMin % 2 = 0
  · left
    set k := nMin / 2
    have hn_eq : nMin = 2 * k := by omega
    have hstop' : ∀ y ∈ Set.Icc K₀ (K₁ - δ), pbcMap g α₀ y ≤ cSeq g K₀ K₁ K₃ δ α₀ k := by
      simpa [stopPred, heven] using hα₀_stop
    have hc_le : cSeq g K₀ K₁ K₃ δ α₀ k ≤ cLim g K₀ K₁ K₃ δ α₁ := by
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hk0, cSeq_zero]; simpa using h.cSeq_le_cLim hα₁ 0
      · obtain ⟨_, hc_fn⟩ := h.dSeq_lt_and_cSeq_gt_of_active_base hlt_α hd0₁.le hc0₁.le hd0₀.le
          hc0₀.le (k - 1) (fun j hj ↦ hact_d j (by omega)) (fun j hj ↦ hact_c j (by omega))
        have hlt_c := hc_fn (hact_c (k - 1) (by omega))
        rw [Nat.sub_add_cancel hk_pos] at hlt_c
        exact le_trans hlt_c.le (h.cSeq_le_cLim hα₁ k)
    have hne : (Set.Icc K₀ K₁).Nonempty := Set.nonempty_Icc.mpr h.lt_K₁.le
    obtain ⟨x₀, hx₀, hx₀_eq⟩ :=
      (isCompact_Icc.image (continuous_pbcMap h.continuous α₁)).sSup_mem (hne.image _)
    rw [← hx₀_eq]
    rcases eq_or_lt_of_le hx₀.1 with hK₀_eq | hK₀_lt
    · rw [← hK₀_eq, pbcMap_of_isFixedPt h.isFixedPt_K₀]
      linarith [h.lt_K₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg, h.cSeq_le_cLim hα₁ 0,
        cSeq_zero g K₀ K₁ K₃ δ α₁]
    · rcases eq_or_lt_of_le hx₀.2 with hK₁_eq | hx₀_lt
      · rw [hK₁_eq, pbcMap_of_isFixedPt h.isFixedPt_K₁]
        linarith [h.lt_K₂, h.lt_K₃, h.delta_nonneg, h.cSeq_le_cLim hα₁ 0, cSeq_zero g K₀ K₁ K₃ δ α₁]
      · rcases le_or_gt x₀ (K₁ - δ) with hle_d | hgt_d
        · have hdisp := h.sub_pos_Ioo_K₀_K₁ ⟨hK₀_lt, hx₀_lt⟩
          have hstrict : pbcMap g α₁ x₀ < pbcMap g α₀ x₀ := by
            have hid : pbcMap g α₀ x₀ - pbcMap g α₁ x₀ = (α₁ - α₀) * (g x₀ - x₀) := by
              rw [pbcMap_apply, pbcMap_apply]; ring
            linarith [mul_pos (sub_pos.mpr hlt_α) hdisp]
          exact lt_of_lt_of_le hstrict (le_trans (hstop' x₀ ⟨hx₀.1, hle_d⟩) hc_le)
        · have hm := h.mapsTo_pbcMap_Ioo_firstTrap_left hα₁ ⟨hgt_d, lt_trans hx₀_lt h.lt_K₂⟩
          linarith [hm.2, h.lt_K₃, h.delta_nonneg, h.cSeq_le_cLim hα₁ 0, cSeq_zero g K₀ K₁ K₃ δ α₁]
  · right
    set k := nMin / 2
    have hn_eq : nMin = 2 * k + 1 := by omega
    have hstop' : ∀ y ∈ Set.Ico (K₃ + δ) (gMax g K₀ K₁ δ),
        dSeq g K₀ K₁ K₃ δ α₀ (k + 1) ≤ pbcMap g α₀ y := by
      simpa [stopPred, heven] using hα₀_stop
    have hgm_gt : K₃ + δ < gMax g K₀ K₁ δ := by
      by_contra hle; push Not at hle
      refine hnot 0 (by omega) ?_
      dsimp [stopPred]; rw [cSeq_zero]
      exact fun y hy ↦ le_trans (h.pbcMap_le_gMax
        ⟨(lt_trans h.alphaZero_pos hα₁.1).le, hα₁.2.le⟩ hy) hle
    have hK₃_lt_gm : K₃ < gMax g K₀ K₁ δ := by linarith [h.delta_nonneg]
    have hd_lt : dLim g K₀ K₁ K₃ δ α₁ < dSeq g K₀ K₁ K₃ δ α₀ (k + 1) := by
      obtain ⟨h1, _⟩ := h.dSeq_lt_and_cSeq_gt_of_active_base hlt_α hd0₁.le hc0₁.le hd0₀.le
        hc0₀.le k (fun j hj ↦ hact_d j (by omega)) (fun j hj ↦ hact_c j (by omega))
      exact lt_of_le_of_lt (h.dLim_le_dSeq hα₁ (k + 1)) h1
    have hstop_cl : ∀ y ∈ Set.Icc (K₃ + δ) (gMax g K₀ K₁ δ),
        dSeq g K₀ K₁ K₃ δ α₀ (k + 1) ≤ pbcMap g α₀ y := by
      have hcl : IsClosed { y : ℝ | dSeq g K₀ K₁ K₃ δ α₀ (k + 1) ≤ pbcMap g α₀ y } :=
        isClosed_le continuous_const (continuous_pbcMap h.continuous α₀)
      have hsub := hcl.closure_subset_iff.mpr fun y hy ↦ hstop' y hy
      rwa [closure_Ico hgm_gt.ne] at hsub
    refine ⟨hK₃_lt_gm, ?_⟩
    have hne : (Set.Icc K₃ (gMax g K₀ K₁ δ)).Nonempty := Set.nonempty_Icc.mpr hK₃_lt_gm.le
    obtain ⟨y₀, hy₀, hy₀_eq⟩ :=
      (isCompact_Icc.image (continuous_pbcMap h.continuous α₁)).sInf_mem (hne.image _)
    have hinf_le : sInf (pbcMap g α₁ '' Set.Icc K₃ (gMax g K₀ K₁ δ)) ≤
        sInf (pbcMap g α₁ '' Set.Ioc K₃ (gMax g K₀ K₁ δ)) :=
      csInf_le_csInf (isCompact_Icc.image (continuous_pbcMap h.continuous α₁)).bddBelow
        ((Set.nonempty_Ioc.mpr hK₃_lt_gm).image _) (Set.image_mono Set.Ioc_subset_Icc_self)
    refine lt_of_lt_of_le ?_ hinf_le
    rw [← hy₀_eq]
    rcases le_or_gt y₀ (K₃ + δ) with hle_c | hgt_c
    · rcases eq_or_lt_of_le hy₀.1 with hK₃_eq | hK₃_lt
      · rw [← hK₃_eq, pbcMap_of_isFixedPt h.isFixedPt_K₃]
        linarith [h.dLim_le_dSeq hα₁ 0, dSeq_zero g K₀ K₁ K₃ δ α₁, h.lt_K₂, h.lt_K₃, h.delta_nonneg]
      · rcases eq_or_lt_of_le hle_c with rfl | hlt_c
        · exact lt_of_le_of_lt (by simpa using h.dLim_le_dSeq hα₁ 0) hc0₁
        · have hm := h.mapsTo_pbcMap_Ioo_firstTrap_right hα₁ ⟨lt_trans h.lt_K₃ hK₃_lt, hlt_c⟩
          linarith [hm.1, h.dLim_le_dSeq hα₁ 0, dSeq_zero g K₀ K₁ K₃ δ α₁, h.lt_K₂, h.delta_nonneg]
    · have hup : y₀ ∈ upperIoo K₃ K₄ :=
        mem_upperIoo.mpr ⟨by linarith [hgt_c, h.delta_nonneg],
          lt_of_le_of_lt (WithTop.coe_le_coe.mpr hy₀.2) h.gMax_coe_lt_K₄⟩
      have hge : pbcMap g α₀ y₀ ≤ pbcMap g α₁ y₀ := by
        have hid : pbcMap g α₁ y₀ - pbcMap g α₀ y₀ = (α₁ - α₀) * (y₀ - g y₀) := by
          rw [pbcMap_apply, pbcMap_apply]; ring
        linarith [mul_nonneg (sub_pos.mpr hlt_α).le (by linarith [h.sub_neg_upperIoo_K₃_K₄ hup] :
          0 ≤ y₀ - g y₀)]
      exact lt_of_lt_of_le hd_lt (le_trans (hstop_cl y₀ ⟨hgt_c.le, hy₀.2⟩) hge)

/-- Equality $\underline{\alpha}_0 = \underline{\alpha}$ holds if and only if $k_0(\alpha) < \top$
for every $\alpha \in (\underline{\alpha}_0, 1)$. -/
theorem alphaZero_eq_underAlpha_iff_forall_kZero_lt_top
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    alphaZero g K₁ K₂ K₃ L δ = underAlpha g K₀ K₁ K₂ K₃ L δ ↔
      ∀ α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1, kZero g K₀ K₁ K₃ δ α < ⊤ := by
  refine ⟨fun heq α hα ↦ ?_, fun hall ↦ le_antisymm h.alphaZero_le_underAlpha ?_⟩
  · have hlt : sInf (underAlphaSet g K₀ K₁ K₂ K₃ L δ) < α := by
      rw [← underAlpha_def, ← heq]; exact hα.1
    obtain ⟨β, hβ_mem, hβ_lt⟩ := exists_lt_of_csInf_lt h.nonempty_underAlphaSet hlt
    exact h.kZero_lt_top_of_lt (mem_underAlphaSet_iff.mp hβ_mem).1 ⟨hβ_lt, hα.2⟩
      (h.kZero_lt_top_of_mem_underAlphaSet hβ_mem)
  · by_contra hgt; push Not at hgt
    let a := (alphaZero g K₁ K₂ K₃ L δ + underAlpha g K₀ K₁ K₂ K₃ L δ) / 2
    obtain ⟨β, hβ_ab, hβ_mem⟩ := h.exists_mem_underAlphaSet_of_forall_kZero_lt_top
      (a := a) (b := underAlpha g K₀ K₁ K₂ K₃ L δ)
      (by dsimp [a]; linarith) (by dsimp [a]; linarith) h.underAlpha_lt_one
      fun α hα ↦ hall α ⟨lt_trans (by dsimp [a]; linarith) hα.1,
        lt_trans hα.2 h.underAlpha_lt_one⟩
    have hle : underAlpha g K₀ K₁ K₂ K₃ L δ ≤ β := by
      rw [underAlpha_def]; exact csInf_le (bddBelow_underAlphaSet g K₀ K₁ K₂ K₃ L δ) hβ_mem
    exact not_lt_of_ge hle hβ_ab.2

/-- Strict inequality $\underline{\alpha}_0 < \underline{\alpha}$ holds if and only if there
exists $\alpha \in (\underline{\alpha}_0, 1)$ with $k_0(\alpha) = \top$. -/
theorem alphaZero_lt_underAlpha_iff_exists_kZero_eq_top
    (h : IsFourEquilibriaMap g K₀ K₁ K₂ K₃ K₄ L δ) :
    alphaZero g K₁ K₂ K₃ L δ < underAlpha g K₀ K₁ K₂ K₃ L δ ↔
      ∃ α ∈ Set.Ioo (alphaZero g K₁ K₂ K₃ L δ) 1, kZero g K₀ K₁ K₃ δ α = ⊤ := by
  rw [lt_iff_le_and_ne, and_iff_right h.alphaZero_le_underAlpha, ne_eq,
    h.alphaZero_eq_underAlpha_iff_forall_kZero_lt_top]
  push Not
  simp only [top_le_iff]

end UnderAlphaAndLemmaK0

end IsFourEquilibriaMap

end Papers.arxiv_2208_08980
