module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v2),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10992.ConjugateFixedPoint
public import Papers.arxiv_2201_10992.DynamicsAndConjugacy

import PaperLib.Dynamics.Interval.Schwarzian
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbed Equilibrium Localization, Stability Thresholds, and Logit Dichotomy

Formalizes Sections 4.1, 4.3, and 4.4 of Bielawski, Chotibut, Falniowski, Misiurewicz, and
Piliouras (`arXiv:2201.10992v2`) under standard Lean axioms (`sigma-jet-arxiv.tex`):
Remark 4.3, Proposition 4.5, Remark 4.6, Lemma 4.4 (statement discrepancy at
$\sigma = 0$ and sharp $\sigma > 0$ repair), Theorem 4.7, Proposition 4.10, Proposition 4.11,
and Proposition 4.12.

## Formalization Notes
- Lemma 4.4 (`sigma-jet-arxiv.tex:615-639`): omits $\sigma > 0$
  ($\overline{x} = b$ constant at $\sigma = 0$) and writes $(1 - 2x)$ for $(1 - 2\overline{x})$.
-/

public section

namespace Papers.arxiv_2201_10992

open Dynamics Filter Function Set Topology

section PerturbedEquilibriumAndLocalization

/-- Interior perturbed equilibrium $\overline{x} = h^{-1}(\overline{y}) \in (0, 1)$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaEquilibrium (a b σ : ℝ) : ℝ := ewaFromReal a (ewaConjugateFixedPt a b σ)
/-- Definitional unfolding of `ewaEquilibrium`. -/
theorem ewaEquilibrium_def :
    ewaEquilibrium = fun a b σ : ℝ ↦ ewaFromReal a (ewaConjugateFixedPt a b σ) := by rfl
/-- Pointwise evaluation formula for `ewaEquilibrium`. -/
@[simp] theorem ewaEquilibrium_apply (a b σ : ℝ) :
    ewaEquilibrium a b σ = ewaFromReal a (ewaConjugateFixedPt a b σ) := by rfl

/-- `ewaEquilibrium a b σ` always lies in $(0, 1)$. -/
theorem ewaEquilibrium_mem_Ioo (a b σ : ℝ) : ewaEquilibrium a b σ ∈ Ioo 0 1 :=
  ewaEquilibrium_apply a b σ ▸ ewaFromReal_mem_Ioo a (ewaConjugateFixedPt a b σ)

/-- Conjugate coordinate of `ewaEquilibrium a b σ` when $a \ne 0$. -/
theorem ewaToReal_ewaEquilibrium {a b σ : ℝ} (ha : a ≠ 0) :
    ewaToReal a (ewaEquilibrium a b σ) = ewaConjugateFixedPt a b σ := by
  rw [ewaEquilibrium_apply, ewaToReal_ewaFromReal ha]

/-- Fixed point $f_{a,b,\sigma}(\overline{x}) = \overline{x}$ for $a > 0$, $\sigma \ge 0$. -/
theorem ewaMap_ewaEquilibrium {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    ewaMap a b σ (ewaEquilibrium a b σ) = ewaEquilibrium a b σ := by
  rw [ewaEquilibrium_apply, ← ewaFromReal_ewaConjugateMap, ewaConjugateMap_fixedPt ha hb hσ]

/-- Uniqueness characterization of the interior perturbed equilibrium. -/
theorem isEwaPerturbedEquilibrium_iff_eq_ewaEquilibrium {a b σ x : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) (hx : x ∈ Ioo 0 1) :
    IsEwaPerturbedEquilibrium a b σ x ↔ x = ewaEquilibrium a b σ := by
  rw [isEwaPerturbedEquilibrium_iff]; refine ⟨fun ⟨_, hfix⟩ ↦ ?_, fun h ↦ h ▸
    ⟨Ioo_subset_Icc_self (ewaEquilibrium_mem_Ioo a b σ), ewaMap_ewaEquilibrium ha hb hσ⟩⟩
  have hF := ((isFixedPt_ewaMap_iff_ewaConjugateMap ha.ne' hx).mp hfix).eq
  rw [← ewaFromReal_ewaToReal ha.ne' hx, (ewaConjugateMap_eq_self_iff ha hb hσ).mp hF,
    ewaEquilibrium_apply]

/-- For $\sigma \in [0, 1)$, $a > 0$, and $b \in (0, 1)$, the perturbed equilibria in $[0, 1]$
are $0$, $1$, and $\overline{x}$ (Section 4.1, `sigma-jet-arxiv.tex:516`). -/
theorem isEwaPerturbedEquilibrium_iff_of_sigma_lt_one {a b σ x : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1) :
    IsEwaPerturbedEquilibrium a b σ x ↔ x = 0 ∨ x = 1 ∨ x = ewaEquilibrium a b σ := by
  rw [isEwaPerturbedEquilibrium_iff]
  constructor
  · rintro ⟨hx, hfix⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hx.2 with rfl | hx1
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr
          ((isEwaPerturbedEquilibrium_iff_eq_ewaEquilibrium ha hb hσ0 ⟨hx0, hx1⟩).mp
            (isEwaPerturbedEquilibrium_iff.mpr ⟨hx, hfix⟩)))
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, ewaMap_zero hσ1⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, ewaMap_one hσ1⟩
    · exact ⟨Ioo_subset_Icc_self (ewaEquilibrium_mem_Ioo a b σ),
        ewaMap_ewaEquilibrium ha hb hσ0⟩

/-- For $\sigma = 1$, $a > 0$, and $b \in (0, 1)$, $\overline{x} \in (0, 1)$ is the unique
perturbed equilibrium in $[0, 1]$ (Section 4.1, `sigma-jet-arxiv.tex:506`). -/
theorem isEwaPerturbedEquilibrium_sigma_one_iff {a b x : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) :
    IsEwaPerturbedEquilibrium a b 1 x ↔ x = ewaEquilibrium a b 1 := by
  rw [isEwaPerturbedEquilibrium_iff]
  constructor
  · rintro ⟨_, hfix⟩
    have hxIoo : x ∈ Ioo 0 1 := hfix ▸ ewaMap_sigma_one_mem_Ioo a b x
    exact (isEwaPerturbedEquilibrium_iff_eq_ewaEquilibrium ha hb zero_le_one hxIoo).mp
      (isEwaPerturbedEquilibrium_iff.mpr ⟨Ioo_subset_Icc_self hxIoo, hfix⟩)
  · rintro rfl
    exact ⟨Ioo_subset_Icc_self (ewaEquilibrium_mem_Ioo a b 1),
      ewaMap_ewaEquilibrium ha hb zero_le_one⟩

/-- At $\sigma = 0$, `ewaEquilibrium a b 0` coincides with the Nash equilibrium $b$. -/
theorem ewaEquilibrium_sigma_zero {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) :
    ewaEquilibrium a b 0 = b :=
  ((isEwaPerturbedEquilibrium_iff_eq_ewaEquilibrium ha hb le_rfl hb).mp
    ((isEwaPerturbedEquilibrium_sigma_zero_iff ha hb hb).mpr rfl)).symm

/-- At $b = 1 / 2$, `ewaEquilibrium a (1 / 2) σ = 1 / 2`. -/
theorem ewaEquilibrium_half {a σ : ℝ} (ha : 0 < a) (hσ : 0 ≤ σ) :
    ewaEquilibrium a (1 / 2) σ = 1 / 2 := by
  rw [ewaEquilibrium_apply, ewaConjugateFixedPt_half ha hσ, ewaFromReal_apply]; norm_num

/-- Reflection symmetry $\overline{x}(a, 1 - b, \sigma) = 1 - \overline{x}(a, b, \sigma)$. -/
theorem ewaEquilibrium_one_sub {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    ewaEquilibrium a (1 - b) σ = 1 - ewaEquilibrium a b σ := by
  rw [ewaEquilibrium_apply, ewaEquilibrium_apply, ewaConjugateFixedPt_one_sub ha hb hσ,
    ewaFromReal_apply, ewaFromReal_apply, mul_neg, Real.exp_neg]; field_simp; ring

/-- Remark 4.3 (`sigma-jet-arxiv.tex:602-604`): `ewaEquilibrium a b σ` is a perturbed
equilibrium. -/
theorem isEwaPerturbedEquilibrium_ewaEquilibrium {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    IsEwaPerturbedEquilibrium a b σ (ewaEquilibrium a b σ) :=
  (isEwaPerturbedEquilibrium_iff_eq_ewaEquilibrium ha hb hσ (ewaEquilibrium_mem_Ioo a b σ)).mpr rfl

/-- Unique Nash equilibrium at $\sigma = 0$ for $b = \beta / (\alpha + \beta)$. -/
theorem isEwaNashEquilibrium_ewaEquilibrium_sigma_zero {N α β a : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hβ : 0 < β) (ha : 0 < a) :
    IsEwaNashEquilibrium N α β (ewaEquilibrium a (β / (α + β)) 0) := by
  rw [ewaEquilibrium_sigma_zero ha ⟨div_pos hβ (by linarith),
    (div_lt_one (by linarith)).mpr (by linarith)⟩, isEwaNashEquilibrium_iff_eq hN hα hβ]

private lemma ewaEquilibrium_eq_add_log {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    ewaEquilibrium a b σ =
      b + (σ / a) * Real.log ((1 - ewaEquilibrium a b σ) / ewaEquilibrium a b σ) :=
  (isEwaPerturbedEquilibrium_iff_eq_add_log ha (ewaEquilibrium_mem_Ioo a b σ)).mp
    (ewaMap_ewaEquilibrium ha hb hσ)

/-- Proposition 4.5 (`sigma-jet-arxiv.tex:642-645`): $b \in (0, 1/2)$, $\sigma > 0 \implies
\overline{x} \in (b, 1/2)$. -/
theorem ewaEquilibrium_mem_Ioo_of_lt_half {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 (1 / 2)) (hσ : 0 < σ) :
    ewaEquilibrium a b σ ∈ Ioo b (1 / 2) := by
  set x := ewaEquilibrium a b σ; have hx := ewaEquilibrium_mem_Ioo a b σ
  have heq := ewaEquilibrium_eq_add_log ha ⟨hb.1, hb.2.trans (by norm_num)⟩ hσ.le
  have hx_lt : x < 1 / 2 := not_le.mp fun hge ↦ by
    linarith [hb.2, mul_nonpos_of_nonneg_of_nonpos (div_pos hσ ha).le (Real.log_nonpos
      (div_nonneg (sub_nonneg.mpr hx.2.le) hx.1.le) ((div_le_one hx.1).mpr (by linarith)))]
  have hq : 1 < (1 - x) / x := (one_lt_div hx.1).mpr (by linarith)
  exact ⟨by linarith [mul_pos (div_pos hσ ha) (Real.log_pos hq)], hx_lt⟩

/-- Proposition 4.5 (`sigma-jet-arxiv.tex:642-645`): $b \in (1/2, 1)$, $\sigma > 0 \implies
\overline{x} \in (1/2, b)$. -/
theorem ewaEquilibrium_mem_Ioo_of_half_lt {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo (1 / 2) 1) (hσ : 0 < σ) :
    ewaEquilibrium a b σ ∈ Ioo (1 / 2) b := by
  have hm := ewaEquilibrium_mem_Ioo_of_lt_half ha ⟨sub_pos.mpr hb.2, by linarith [hb.1]⟩ hσ
  have := ewaEquilibrium_one_sub ha ⟨by linarith [hb.1], hb.2⟩ hσ.le
  exact ⟨by linarith [hm.2], by linarith [hm.1]⟩

private lemma b_mul_one_sub_le_ewaEquilibrium {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    b * (1 - b) ≤ ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos; · rw [ewaEquilibrium_sigma_zero ha hb]
  rcases lt_trichotomy b (1 / 2) with h | rfl | h
  · have hm := ewaEquilibrium_mem_Ioo_of_lt_half ha ⟨hb.1, h⟩ hσ_pos; nlinarith [hm.1, hm.2]
  · rw [ewaEquilibrium_half ha hσ]
  · have hm := ewaEquilibrium_mem_Ioo_of_half_lt ha ⟨h, hb.2⟩ hσ_pos; nlinarith [hm.1, hm.2]

private noncomputable def eqParam (b σ x : ℝ) : ℝ := σ * Real.log ((1 - x) / x) / (x - b)

private lemma eqParam_ewaEquilibrium {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 (1 / 2))
    (hσ : 0 < σ) : eqParam b σ (ewaEquilibrium a b σ) = a := by
  have heq := ewaEquilibrium_eq_add_log ha ⟨hb.1, hb.2.trans (by norm_num)⟩ hσ.le
  rw [eqParam, div_eq_iff (sub_ne_zero.mpr (ewaEquilibrium_mem_Ioo_of_lt_half ha hb hσ).1.ne')]
  have := ha.ne'; field_simp at heq; linarith

private lemma strictAntiOn_eqParam {b σ : ℝ} (hb : b ∈ Ioo 0 (1 / 2)) (hσ : 0 < σ) :
    StrictAntiOn (eqParam b σ) (Ioo b (1 / 2)) := fun x hx y hy hxy ↦ by
  have hx0 := hb.1.trans hx.1; have hy0 := hb.1.trans hy.1
  have hlog := Real.log_lt_log (div_pos (by linarith [hy.2]) hy0)
    (by rw [div_lt_div_iff₀ hy0 hx0]; nlinarith : (1 - y) / y < (1 - x) / x)
  have hlogy := Real.log_pos ((one_lt_div hy0).mpr (by linarith [hy.2]) : 1 < (1 - y) / y)
  exact (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlog hσ) (sub_pos.mpr hy.1)).trans
    (div_lt_div_of_pos_left (mul_pos hσ (hlogy.trans hlog)) (sub_pos.mpr hx.1)
      (sub_lt_sub_right hxy b))

/-- Strict antitonicity in $a$ (Proposition 4.5, `sigma-jet-arxiv.tex:642-645`) for
$b \in (0, 1 / 2)$, $\sigma > 0$. -/
theorem strictAntiOn_ewaEquilibrium_Ioi_of_lt_half {b σ : ℝ}
    (hb : b ∈ Ioo 0 (1 / 2)) (hσ : 0 < σ) :
    StrictAntiOn (fun a ↦ ewaEquilibrium a b σ) (Ioi 0) := fun a₁ ha₁ a₂ ha₂ ha12 ↦ by
  by_contra! hle
  have hanti := (strictAntiOn_eqParam hb hσ).antitoneOn (ewaEquilibrium_mem_Ioo_of_lt_half
    ha₁ hb hσ) (ewaEquilibrium_mem_Ioo_of_lt_half ha₂ hb hσ) hle
  rw [eqParam_ewaEquilibrium ha₁ hb hσ, eqParam_ewaEquilibrium ha₂ hb hσ] at hanti; linarith

/-- Strict monotonicity in $a$ (Proposition 4.5, `sigma-jet-arxiv.tex:642-645`) for
$b \in (1 / 2, 1)$, $\sigma > 0$. -/
theorem strictMonoOn_ewaEquilibrium_Ioi_of_half_lt {b σ : ℝ}
    (hb : b ∈ Ioo (1 / 2) 1) (hσ : 0 < σ) :
    StrictMonoOn (fun a ↦ ewaEquilibrium a b σ) (Ioi 0) := fun a₁ ha₁ a₂ ha₂ ha12 ↦ by
  have hb01 : b ∈ Ioo 0 1 := ⟨by linarith [hb.1], hb.2⟩
  linarith [strictAntiOn_ewaEquilibrium_Ioi_of_lt_half ⟨sub_pos.mpr hb.2, by linarith [hb.1]⟩ hσ
    ha₁ ha₂ ha12, ewaEquilibrium_one_sub ha₁ hb01 hσ.le, ewaEquilibrium_one_sub ha₂ hb01 hσ.le]

/-- Limit as $a \to 0^+$ (Proposition 4.5, `sigma-jet-arxiv.tex:642-645`):
$\lim_{a \to 0^+} \overline{x} = 1 / 2$. -/
theorem tendsto_ewaEquilibrium_nhdsGT_zero {b σ : ℝ} (hb : b ∈ Ioo 0 1) (hσ : 0 < σ) :
    Tendsto (fun a ↦ ewaEquilibrium a b σ) (𝓝[>] 0) (nhds (1 / 2)) := by
  have harg : Tendsto (fun a ↦ a * (ewaEquilibrium a b σ - b) / σ) (𝓝[>] 0) (nhds 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).div_const σ))
    filter_upwards [self_mem_nhdsWithin] with a ha; have hx := ewaEquilibrium_mem_Ioo a b σ
    rw [sub_zero, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos ha, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right ha.le
      (abs_le.mpr ⟨by linarith [hx.1, hb.2], by linarith [hx.2, hb.1]⟩)) hσ.le
  refine Tendsto.congr' ?_ (by simpa only [Function.comp_def, Real.exp_zero, one_div,
    (by norm_num : (1 : ℝ) + 1 = 2)] using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.continuous_exp.continuousAt.tendsto.comp harg)).inv₀ (by norm_num))
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hx := ewaEquilibrium_mem_Ioo a b σ; have heq := ewaEquilibrium_eq_add_log ha hb hσ.le
  rw [show a * (ewaEquilibrium a b σ - b) / σ = Real.log ((1 - ewaEquilibrium a b σ) /
    ewaEquilibrium a b σ) by have := ha.ne'; have := hσ.ne'; field_simp at heq ⊢; linarith,
    Real.exp_log (div_pos (sub_pos.mpr hx.2) hx.1)]
  have := hx.1.ne'; field_simp; ring

private lemma abs_ewaEquilibrium_sub_b_le {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    |ewaEquilibrium a b σ - b| ≤ (σ / a) * |Real.log ((1 - b) / b)| := by
  have hlt : ∀ {b'}, b' ∈ Ioo 0 (1 / 2) → 0 < σ →
      |Real.log ((1 - ewaEquilibrium a b' σ) / ewaEquilibrium a b' σ)| ≤
        |Real.log ((1 - b') / b')| := fun {b'} hb' hσ' ↦ by
    have hm := ewaEquilibrium_mem_Ioo_of_lt_half ha hb' hσ'; have hx0 := hb'.1.trans hm.1
    have hl1 : 0 ≤ Real.log ((1 - ewaEquilibrium a b' σ) / ewaEquilibrium a b' σ) :=
      Real.log_nonneg ((one_le_div hx0).mpr (by linarith [hm.2]))
    have hl2 := Real.log_le_log (div_pos (by linarith [hm.2]) hx0)
      (show (1 - ewaEquilibrium a b' σ) / ewaEquilibrium a b' σ ≤ (1 - b') / b' from
        (div_le_div_iff₀ hx0 hb'.1).mpr (by nlinarith [hm.1]))
    rwa [abs_of_nonneg hl1, abs_of_nonneg (hl1.trans hl2)]
  rw [show ewaEquilibrium a b σ - b = (σ / a) * Real.log ((1 - ewaEquilibrium a b σ) /
    ewaEquilibrium a b σ) by linarith [ewaEquilibrium_eq_add_log ha hb hσ],
    abs_mul, abs_of_nonneg (div_nonneg hσ ha.le)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hσ ha.le)
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos; · rw [ewaEquilibrium_sigma_zero ha hb]
  rcases lt_trichotomy b (1 / 2) with h | rfl | h
  · exact hlt ⟨hb.1, h⟩ hσ_pos
  · rw [ewaEquilibrium_half ha hσ]
  · have h' := hlt ⟨sub_pos.mpr hb.2, by linarith⟩ hσ_pos
    rwa [ewaEquilibrium_one_sub ha hb hσ, sub_sub_cancel, sub_sub_cancel, ← inv_div (1 - _),
      Real.log_inv, abs_neg, ← inv_div (1 - b), Real.log_inv, abs_neg] at h'

/-- Limit as $a \to \infty$ (Proposition 4.5, `sigma-jet-arxiv.tex:642-645`):
$\lim_{a \to \infty} \overline{x} = b$. -/
theorem tendsto_ewaEquilibrium_atTop {b σ : ℝ} (hb : b ∈ Ioo 0 1) (hσ : 0 < σ) :
    Tendsto (fun a ↦ ewaEquilibrium a b σ) atTop (nhds b) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ ha ↦ abs_ewaEquilibrium_sub_b_le ha hb hσ.le)
    (by simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.const_mul σ).mul_const |Real.log ((1 - b) / b)|)

/-- Continuity at $\sigma = 0$ (Remark 4.6, `sigma-jet-arxiv.tex:670-672`):
$\lim_{\sigma \to 0^+} \overline{x} = b$. -/
theorem tendsto_ewaEquilibrium_sigma_nhdsGE_zero {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) :
    Tendsto (fun σ ↦ ewaEquilibrium a b σ) (𝓝[≥] 0) (nhds b) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun _ hσ ↦ abs_ewaEquilibrium_sub_b_le ha hb hσ)
    (by simpa using (((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds).div_const a).mul_const |Real.log ((1 - b) / b)|)

end PerturbedEquilibriumAndLocalization

section MonotonicityErratumAndRepair

/-- Statement-discrepancy helper: at $\sigma = 0$, $\partial \overline{x} / \partial a = 0$. -/
theorem deriv_ewaEquilibrium_sigma_zero {a b : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) :
    deriv (fun t ↦ ewaEquilibrium t b 0) a = 0 := by
  rw [Filter.EventuallyEq.deriv_eq (eventually_of_mem (isOpen_Ioi.mem_nhds ha) fun t ht ↦
    ewaEquilibrium_sigma_zero ht hb), deriv_const]

/-- Statement-discrepancy counterexample (Lemma 4.4, `sigma-jet-arxiv.tex:615-639`):
without $\sigma > 0$, literal monotonicity fails at $\sigma = 0$ for every
$b \in (0, 1) \setminus \{1/2\}$. -/
theorem ewaEquilibrium_monotonic_counterexample :
    (∃ a b : ℝ, 0 < a ∧ b ∈ Ioo 0 (1 / 2) ∧ ¬ deriv (fun t ↦ ewaEquilibrium t b 0) a < 0) ∧
    (∃ a b : ℝ, 0 < a ∧ b ∈ Ioo (1 / 2) 1 ∧ ¬ 0 < deriv (fun t ↦ ewaEquilibrium t b 0) a) :=
  ⟨⟨1, 1 / 4, zero_lt_one, ⟨by norm_num, by norm_num⟩, by
    rw [deriv_ewaEquilibrium_sigma_zero zero_lt_one ⟨by norm_num, by norm_num⟩]; norm_num⟩,
   ⟨1, 3 / 4, zero_lt_one, ⟨by norm_num, by norm_num⟩, by
    rw [deriv_ewaEquilibrium_sigma_zero zero_lt_one ⟨by norm_num, by norm_num⟩]; norm_num⟩⟩

/-- At $\sigma = 0$, the product inequality of Lemma 4.4 (`sigma-jet-arxiv.tex:617`) also fails
for every $a > 0$, $b \in (0, 1)$, and $x \in \mathbb{R}$. -/
theorem not_one_sub_two_mul_deriv_lt_zero_sigma_zero {a b x : ℝ} (ha : 0 < a)
    (hb : b ∈ Ioo 0 1) :
    ¬ (1 - 2 * x) * deriv (fun t ↦ ewaEquilibrium t b 0) a < 0 := by
  rw [deriv_ewaEquilibrium_sigma_zero ha hb, mul_zero]
  exact lt_irrefl 0

private lemma continuousAt_ewaEquilibrium_of_lt_half {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 (1 / 2)) (hσ : 0 < σ) :
    ContinuousAt (fun t ↦ ewaEquilibrium t b σ) a := by
  set x₀ := ewaEquilibrium a b σ; have hx₀ := ewaEquilibrium_mem_Ioo_of_lt_half ha hb hσ
  refine (nhds_basis_Ioo_pos x₀).tendsto_right_iff.mpr fun ε hε ↦ ?_
  set η := min (ε / 2) (min (x₀ - b) (1 / 2 - x₀) / 2)
  have hη : 0 < η :=
    lt_min (half_pos hε) (half_pos (lt_min (sub_pos.mpr hx₀.1) (sub_pos.mpr hx₀.2)))
  have hle : η ≤ min (x₀ - b) (1 / 2 - x₀) / 2 := min_le_right _ _
  have hlo : x₀ - η ∈ Ioo b (1 / 2) :=
    ⟨by linarith [hle, min_le_left (x₀ - b) (1 / 2 - x₀)], by linarith [hx₀.2]⟩
  have hhi : x₀ + η ∈ Ioo b (1 / 2) :=
    ⟨by linarith [hx₀.1], by linarith [hle, min_le_right (x₀ - b) (1 / 2 - x₀)]⟩
  have hanti := strictAntiOn_eqParam hb hσ
  have h0 : 0 < eqParam b σ (x₀ + η) := div_pos (mul_pos hσ (Real.log_pos
    ((one_lt_div (hb.1.trans hhi.1)).mpr (by linarith [hhi.2])))) (sub_pos.mpr hhi.1)
  filter_upwards [Ioo_mem_nhds (eqParam_ewaEquilibrium ha hb hσ ▸ hanti hx₀ hhi (by linarith))
    (eqParam_ewaEquilibrium ha hb hσ ▸ hanti hlo hx₀ (by linarith))] with t ht
  have hm := ewaEquilibrium_mem_Ioo_of_lt_half (h0.trans ht.1) hb hσ
  rw [← eqParam_ewaEquilibrium (h0.trans ht.1) hb hσ] at ht
  have hηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  exact ⟨by linarith [not_le.mp fun h ↦ ht.2.not_ge (hanti.antitoneOn hm hlo h)],
    by linarith [not_le.mp fun h ↦ ht.1.not_ge (hanti.antitoneOn hhi hm h)]⟩

private lemma hasDerivAt_eqParam {b σ x : ℝ} (hb : b ∈ Ioo 0 (1 / 2)) (hx : x ∈ Ioo b (1 / 2)) :
    HasDerivAt (eqParam b σ) (-(eqParam b σ x + σ / (x * (1 - x))) / (x - b)) x := by
  have hx01 : x ∈ Ioo 0 1 := ⟨hb.1.trans hx.1, hx.2.trans (by norm_num)⟩
  have hlog : HasDerivAt (fun z ↦ Real.log ((1 - z) / z)) (-1 / (x * (1 - x))) x := by
    rw [show (fun z ↦ Real.log ((1 - z) / z)) = ewaToReal 1 from by
      ext z; rw [ewaToReal_apply, div_one, one_mul]]
    simpa using hasDerivAt_ewaToReal (a := 1) hx01
  have := sub_ne_zero.mpr hx.1.ne'; have := hx01.1.ne'; have := sub_ne_zero.mpr hx01.2.ne'
  refine ((hlog.const_mul σ).fun_div ((hasDerivAt_id x).sub_const b)
    (sub_ne_zero.mpr hx.1.ne')).congr_deriv (by rw [eqParam]; dsimp only [id]; field_simp; ring)

private lemma hasDerivAt_ewaEquilibrium_of_lt_half {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 (1 / 2)) (hσ : 0 < σ) :
    HasDerivAt (fun t ↦ ewaEquilibrium t b σ) ((b - ewaEquilibrium a b σ) /
      (a + σ / (ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ)))) a := by
  set x₀ := ewaEquilibrium a b σ; have hx₀ := ewaEquilibrium_mem_Ioo_of_lt_half ha hb hσ
  have hne : -(a + σ / (x₀ * (1 - x₀))) / (x₀ - b) ≠ 0 := by
    have := hb.1.trans hx₀.1; have : 0 < 1 - x₀ := by linarith [hx₀.2]
    exact div_ne_zero (neg_ne_zero.mpr (by positivity)) (sub_ne_zero.mpr hx₀.1.ne')
  refine (((hasDerivAt_eqParam (σ := σ) hb hx₀).congr_deriv
    (by rw [eqParam_ewaEquilibrium ha hb hσ])).of_local_left_inverse
    (continuousAt_ewaEquilibrium_of_lt_half ha hb hσ) hne (eventually_of_mem
      (isOpen_Ioi.mem_nhds ha) fun t ht ↦ eqParam_ewaEquilibrium ht hb hσ)).congr_deriv ?_
  have := sub_ne_zero.mpr hx₀.1.ne'; field_simp; ring

/-- Sharp repair (Lemma 4.4, Eq. (15), `sigma-jet-arxiv.tex:615-639`): for $\sigma, a > 0$,
$b \in (0, 1)$,
$\partial_a \overline{x} = (b - \overline{x})/(a + \sigma/(\overline{x}(1-\overline{x})))$. -/
theorem hasDerivAt_ewaEquilibrium {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 < σ) :
    HasDerivAt (fun t ↦ ewaEquilibrium t b σ) ((b - ewaEquilibrium a b σ) /
      (a + σ / (ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ)))) a := by
  rcases lt_trichotomy b (1 / 2) with hb_lt | rfl | hb_gt
  · exact hasDerivAt_ewaEquilibrium_of_lt_half ha ⟨hb.1, hb_lt⟩ hσ
  · rw [ewaEquilibrium_half ha hσ.le, sub_self, zero_div]
    exact (hasDerivAt_const a (1 / 2 : ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_Ioi.mem_nhds ha) fun t ht ↦ ewaEquilibrium_half ht hσ.le)
  · have hd := (hasDerivAt_const a (1 : ℝ)).sub
      (hasDerivAt_ewaEquilibrium_of_lt_half ha ⟨sub_pos.mpr hb.2, by linarith⟩ hσ)
    refine (hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds ha) fun t ht ↦ by
      dsimp only [Pi.sub_apply]; rw [ewaEquilibrium_one_sub ht hb hσ.le]; ring)).congr_deriv ?_
    rw [ewaEquilibrium_one_sub ha hb hσ.le]; ring

/-- Derivative formula Eq. (15) (`sigma-jet-arxiv.tex:634`) for `ewaEquilibrium` in $a > 0$
($\sigma > 0$). -/
theorem deriv_ewaEquilibrium_eq {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 < σ) :
    deriv (fun t ↦ ewaEquilibrium t b σ) a = (b - ewaEquilibrium a b σ) /
      (a + σ / (ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ))) :=
  (hasDerivAt_ewaEquilibrium ha hb hσ).deriv

/-- Repair: $\partial_a \overline{x} < 0$ ($b < 1/2$, $\sigma, a > 0$). -/
theorem deriv_ewaEquilibrium_lt_zero_of_lt_half {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 (1 / 2))
    (hσ : 0 < σ) : deriv (fun t ↦ ewaEquilibrium t b σ) a < 0 := by
  rw [deriv_ewaEquilibrium_eq ha ⟨hb.1, hb.2.trans (by norm_num)⟩ hσ]
  have := mul_pos (ewaEquilibrium_mem_Ioo a b σ).1 (sub_pos.mpr (ewaEquilibrium_mem_Ioo a b σ).2)
  exact div_neg_of_neg_of_pos (sub_neg.mpr (ewaEquilibrium_mem_Ioo_of_lt_half ha hb hσ).1)
    (by positivity)

/-- Repair: $\partial_a \overline{x} > 0$ ($b > 1/2$, $\sigma, a > 0$). -/
theorem deriv_ewaEquilibrium_gt_zero_of_half_lt {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo (1 / 2) 1)
    (hσ : 0 < σ) : 0 < deriv (fun t ↦ ewaEquilibrium t b σ) a := by
  rw [deriv_ewaEquilibrium_eq ha ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans hb.1, hb.2⟩ hσ]
  have := mul_pos (ewaEquilibrium_mem_Ioo a b σ).1 (sub_pos.mpr (ewaEquilibrium_mem_Ioo a b σ).2)
  exact div_pos (sub_pos.mpr (ewaEquilibrium_mem_Ioo_of_half_lt ha hb hσ).2) (by positivity)

/-- Repair: $(1 - 2\overline{x})\partial_a \overline{x} < 0$. -/
theorem one_sub_two_mul_ewaEquilibrium_mul_deriv_lt_zero {a b σ : ℝ} (ha : 0 < a)
    (hb : b ∈ Ioo 0 1) (hb_ne : b ≠ 1 / 2) (hσ : 0 < σ) :
    (1 - 2 * ewaEquilibrium a b σ) * deriv (fun t ↦ ewaEquilibrium t b σ) a < 0 :=
  hb_ne.lt_or_gt.elim
    (fun h ↦ mul_neg_of_pos_of_neg (by linarith [(ewaEquilibrium_mem_Ioo_of_lt_half ha ⟨hb.1, h⟩
      hσ).2]) (deriv_ewaEquilibrium_lt_zero_of_lt_half ha ⟨hb.1, h⟩ hσ))
    fun h ↦ mul_neg_of_neg_of_pos (by linarith [(ewaEquilibrium_mem_Ioo_of_half_lt ha ⟨h, hb.2⟩
      hσ).1]) (deriv_ewaEquilibrium_gt_zero_of_half_lt ha ⟨h, hb.2⟩ hσ)

end MonotonicityErratumAndRepair

section GlobalAttraction

private lemma tendsto_iterate_ewaMap_Ioo_of_isAttracting_Icc {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hattr : IsAttractingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ)) :
    ∀ x ∈ Ioo 0 1,
      Tendsto (fun n ↦ (ewaMap a b σ)^[n] x) atTop (nhds (ewaEquilibrium a b σ)) := by
  have hx0 := ewaEquilibrium_mem_Ioo a b σ
  have hconj := (isAttractingFixedPtOn_ewaMap_iff (a := a) (b := b) (σ := σ) ha.ne' hx0).mp hattr
  rw [ewaToReal_ewaEquilibrium ha.ne', isAttractingFixedPtOn_iff, nhdsWithin_univ] at hconj
  exact tendsto_iterate_ewaMap_Ioo_of_ewaConjugateMap ha.ne' hx0
    ((ewaToReal_ewaEquilibrium ha.ne').symm ▸
      tendsto_iterate_ewaConjugateMap_of_isAttracting ha hb hσ0 hσ1 hconj.2.2)

/-- Theorem 4.7 (`sigma-jet-arxiv.tex:677-679`, $\sigma \in [0, 1)$): attraction on $[0, 1]$ is
global on $(0, 1)$. -/
theorem tendsto_iterate_ewaMap_Ioo_of_isAttracting {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Ico 0 1)
    (hattr : IsAttractingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ)) :
    ∀ x ∈ Ioo 0 1, Tendsto (fun n ↦ (ewaMap a b σ)^[n] x) atTop (nhds (ewaEquilibrium a b σ)) :=
  tendsto_iterate_ewaMap_Ioo_of_isAttracting_Icc ha hb hσ.1 hσ.2.le hattr

/-- Theorem 4.7 (`sigma-jet-arxiv.tex:677-679`, $\sigma = 1$): attraction on $[0, 1]$ is global
on $[0, 1]$. -/
theorem tendsto_iterate_ewaMap_Icc_of_isAttracting_sigma_one {a b : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hattr : IsAttractingFixedPtOn (ewaMap a b 1) (Icc 0 1) (ewaEquilibrium a b 1)) :
    ∀ x ∈ Icc 0 1, Tendsto (fun n ↦ (ewaMap a b 1)^[n] x) atTop (nhds (ewaEquilibrium a b 1)) :=
  tendsto_iterate_ewaMap_Icc_of_sigma_one
    (tendsto_iterate_ewaMap_Ioo_of_isAttracting_Icc ha hb zero_le_one le_rfl hattr)

end GlobalAttraction

section StabilityThreshold

private lemma deriv_ewaMap_ewaEquilibrium {a b σ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ : 0 ≤ σ) :
    deriv (ewaMap a b σ) (ewaEquilibrium a b σ) =
      1 - σ - a * ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ) :=
  deriv_ewaMap_of_isFixedPt (ewaEquilibrium_mem_Ioo a b σ) (ewaMap_ewaEquilibrium ha hb hσ)

private lemma ewaMap_one_sub_of_mem_Ioo {a b σ x : ℝ} (hx : x ∈ Ioo 0 1) :
    ewaMap a (1 - b) σ (1 - x) = 1 - ewaMap a b σ x := by
  have hx0 := hx.1; have hx1 := sub_pos.mpr hx.2; have := (Real.exp_pos (a * (x - b))).ne'
  rw [ewaMap_apply, ewaMap_apply, sub_sub_cancel,
    show a * (1 - x - (1 - b)) = -(a * (x - b)) by ring, Real.exp_neg]
  field_simp; ring

/-- Comparison Eq. (17) (`sigma-jet-arxiv.tex:779`): for $\sigma_1 < \sigma_2$, $x \in (0, 1)$,
$f_{a,b,\sigma_1}(x) < f_{a,b,\sigma_2}(x) \iff x < 1 / 2$. -/
theorem ewaMap_lt_ewaMap_iff_lt_half {a b σ₁ σ₂ x : ℝ} (hσ : σ₁ < σ₂) (hx : x ∈ Ioo 0 1) :
    ewaMap a b σ₁ x < ewaMap a b σ₂ x ↔ x < 1 / 2 := by
  have hx0 := hx.1; have hx1 := sub_pos.mpr hx.2; set u := (1 - x) / x
  have hu0 := div_pos hx1 hx0; have hE := Real.exp_pos (a * (x - b))
  have hrew : ∀ σ, ewaMap a b σ x = 1 / (1 + u ^ (1 - σ) * Real.exp (a * (x - b))) := fun σ ↦ by
    rw [ewaMap_apply, Real.div_rpow hx1.le hx0.le]; field_simp
  rw [hrew σ₁, hrew σ₂, one_div_lt_one_div (by positivity) (by positivity), add_lt_add_iff_left,
    mul_lt_mul_iff_left₀ hE, ← one_lt_div (Real.rpow_pos_of_pos hu0 _), ← Real.rpow_sub hu0,
    show 1 - σ₁ - (1 - σ₂) = σ₂ - σ₁ by ring]
  have hu_iff : 1 < u ^ (σ₂ - σ₁) ↔ 1 < u := by
    rcases lt_trichotomy u 1 with h | h | h <;>
      [exact iff_of_false (Real.rpow_lt_one hu0.le h (sub_pos.mpr hσ)).not_gt h.not_gt;
       rw [h, Real.one_rpow]; exact iff_of_true (Real.one_lt_rpow h (sub_pos.mpr hσ)) h]
  rw [hu_iff, one_lt_div hx0]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Comparison Eq. (17) (`sigma-jet-arxiv.tex:779`): for $\sigma_1 < \sigma_2$, $x \in (0, 1)$,
$f_{a,b,\sigma_2}(x) < f_{a,b,\sigma_1}(x) \iff 1 / 2 < x$. -/
theorem ewaMap_gt_ewaMap_iff_half_lt {a b σ₁ σ₂ x : ℝ} (hσ : σ₁ < σ₂) (hx : x ∈ Ioo 0 1) :
    ewaMap a b σ₂ x < ewaMap a b σ₁ x ↔ 1 / 2 < x := by
  rw [← sub_lt_sub_iff_left (1 : ℝ), ← ewaMap_one_sub_of_mem_Ioo hx,
    ← ewaMap_one_sub_of_mem_Ioo hx,
    ewaMap_lt_ewaMap_iff_lt_half hσ ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma ewaEquilibrium_lt_of_sigma_lt_of_lt_half {a b σ₁ σ₂ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 (1 / 2)) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂) :
    ewaEquilibrium a b σ₁ < ewaEquilibrium a b σ₂ := by
  have hb01 : b ∈ Ioo 0 1 := ⟨hb.1, hb.2.trans (by norm_num)⟩
  set x₁ := ewaEquilibrium a b σ₁; have hx₁ := ewaEquilibrium_mem_Ioo a b σ₁
  have hx₁_lt : x₁ < 1 / 2 := (eq_or_lt_of_le hσ₁).elim
    (fun h ↦ by subst h; dsimp [x₁]; rw [ewaEquilibrium_sigma_zero ha hb01]; exact hb.2)
    fun h ↦ (ewaEquilibrium_mem_Ioo_of_lt_half ha hb h).2
  have hlt_conj : ewaConjugateMap a b σ₂ (ewaToReal a x₁) < ewaToReal a x₁ :=
    ewaToReal_ewaMap (b := b) (σ := σ₂) ha.ne' hx₁ ▸ strictAntiOn_ewaToReal ha hx₁
      (ewaMap_mem_Ioo hx₁) (lt_of_eq_of_lt (ewaMap_ewaEquilibrium ha hb01 hσ₁).symm
        ((ewaMap_lt_ewaMap_iff_lt_half hσ hx₁).mpr hx₁_lt))
  rw [ewaConjugateMap_lt_iff ha hb01 (hσ₁.trans hσ.le)] at hlt_conj
  have hres := strictAnti_ewaFromReal ha hlt_conj
  rwa [ewaFromReal_ewaToReal ha.ne' hx₁, ← ewaEquilibrium_apply] at hres

private lemma deriv_ewaMap_ewaEquilibrium_strictAnti_sigma {a b σ₁ σ₂ : ℝ}
    (ha : 0 < a) (hb : b ∈ Ioo 0 1) (hσ₁ : 0 ≤ σ₁) (hσ : σ₁ < σ₂) :
    deriv (ewaMap a b σ₂) (ewaEquilibrium a b σ₂) <
      deriv (ewaMap a b σ₁) (ewaEquilibrium a b σ₁) := by
  have hσ₂ := hσ₁.trans hσ.le
  rw [deriv_ewaMap_ewaEquilibrium ha hb hσ₂, deriv_ewaMap_ewaEquilibrium ha hb hσ₁]
  have hprod : ewaEquilibrium a b σ₁ * (1 - ewaEquilibrium a b σ₁) ≤
      ewaEquilibrium a b σ₂ * (1 - ewaEquilibrium a b σ₂) := by
    rcases lt_trichotomy b (1 / 2) with h | rfl | h
    · have := ewaEquilibrium_lt_of_sigma_lt_of_lt_half ha ⟨hb.1, h⟩ hσ₁ hσ
      have := (ewaEquilibrium_mem_Ioo_of_lt_half ha ⟨hb.1, h⟩ (hσ₁.trans_lt hσ)).2; nlinarith
    · rw [ewaEquilibrium_half ha hσ₁, ewaEquilibrium_half ha hσ₂]
    · have hb' : 1 - b ∈ Ioo 0 (1 / 2) := ⟨sub_pos.mpr hb.2, by linarith⟩
      have h1 := ewaEquilibrium_lt_of_sigma_lt_of_lt_half ha hb' hσ₁ hσ
      have h2 := (ewaEquilibrium_mem_Ioo_of_lt_half ha hb' (hσ₁.trans_lt hσ)).2
      simp only [ewaEquilibrium_one_sub ha hb hσ₁, ewaEquilibrium_one_sub ha hb hσ₂] at h1 h2
      nlinarith
  nlinarith

/-- Strict antitonicity of $a \mapsto f'_{a,b,\sigma}(\overline{x})$ on $(0, \infty)$
($b \in (0, 1)$, $\sigma \in [0, 1]$, Proposition 4.10, `sigma-jet-arxiv.tex:747-750`). -/
theorem deriv_ewaMap_ewaEquilibrium_strictAntiOn {b σ : ℝ}
    (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    StrictAntiOn (fun a ↦ deriv (ewaMap a b σ) (ewaEquilibrium a b σ)) (Ioi 0) :=
  fun a₁ ha₁ a₂ ha₂ ha12 ↦ by
  dsimp only
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ_pos
  · rw [deriv_ewaMap_ewaEquilibrium ha₁ hb le_rfl, deriv_ewaMap_ewaEquilibrium ha₂ hb le_rfl,
      ewaEquilibrium_sigma_zero ha₁ hb, ewaEquilibrium_sigma_zero ha₂ hb]
    nlinarith [mul_pos hb.1 (sub_pos.mpr hb.2)]
  by_cases hbh : b = 1 / 2
  · subst hbh; rw [deriv_ewaMap_ewaEquilibrium ha₁ hb hσ.1,
      deriv_ewaMap_ewaEquilibrium ha₂ hb hσ.1, ewaEquilibrium_half ha₁ hσ.1,
      ewaEquilibrium_half ha₂ hσ.1]; linarith
  let g : ℝ → ℝ := fun a ↦ 1 - σ - a * ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ)
  have hg_d : ∀ a ∈ Ioi (0 : ℝ), ∃ d < 0, HasDerivAt g d a := fun a (ha : 0 < a) ↦ by
    set x := ewaEquilibrium a b σ; have hx01 := ewaEquilibrium_mem_Ioo a b σ
    have hx := (hasDerivAt_ewaEquilibrium ha hb hσ_pos).differentiableAt.hasDerivAt
    have hadx : (a + σ / (x * (1 - x))) * deriv (fun t ↦ ewaEquilibrium t b σ) a = b - x := by
      rw [deriv_ewaEquilibrium_eq ha hb hσ_pos, mul_div_cancel₀ _
        (by have := hx01.1; have := hx01.2; positivity)]
    refine ⟨σ / (x * (1 - x)) * ((1 - 2 * x) * deriv (fun t ↦ ewaEquilibrium t b σ) a) -
      b * (1 - b) - (b - x) ^ 2, ?_,
      ((hasDerivAt_const a (1 - σ)).sub (((hasDerivAt_id a).fun_mul hx).fun_mul
        ((hasDerivAt_const a (1 : ℝ)).sub hx))).congr_deriv
        (by dsimp only [id, Pi.sub_apply]; linear_combination -(1 - 2 * x) * hadx)⟩
    have := mul_neg_of_pos_of_neg (div_pos hσ_pos (mul_pos hx01.1 (sub_pos.mpr hx01.2)))
      (one_sub_two_mul_ewaEquilibrium_mul_deriv_lt_zero ha hb hbh hσ_pos)
    linarith [mul_pos hb.1 (sub_pos.mpr hb.2), sq_nonneg (b - x)]
  rw [deriv_ewaMap_ewaEquilibrium ha₁ hb hσ.1, deriv_ewaMap_ewaEquilibrium ha₂ hb hσ.1]
  exact strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun a ha ↦ (hg_d a ha).choose_spec.2.continuousAt.continuousWithinAt)
    (fun a ha ↦ by rw [interior_Ioi] at ha; obtain ⟨_, _, hgd⟩ := hg_d a ha; rwa [hgd.deriv])
    ha₁ ha₂ ha12

private lemma continuousOn_deriv_ewaMap_ewaEquilibrium {b σ : ℝ}
    (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    ContinuousOn (fun a ↦ deriv (ewaMap a b σ) (ewaEquilibrium a b σ)) (Ioi 0) := by
  refine ContinuousOn.congr ?_ fun a ha ↦ deriv_ewaMap_ewaEquilibrium ha hb hσ.1
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ_pos
  · exact (by fun_prop : ContinuousOn (fun a ↦ 1 - 0 - a * b * (1 - b)) (Ioi 0)).congr
      fun a ha ↦ by rw [ewaEquilibrium_sigma_zero ha hb]
  · intro a ha; have hc := (hasDerivAt_ewaEquilibrium ha hb hσ_pos).continuousAt
    exact (continuousAt_const.sub ((continuousAt_id.mul hc).mul
      (continuousAt_const.sub hc))).continuousWithinAt

private lemma exists_ewaStabilityThreshold {b σ : ℝ}
    (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    ∃ a : ℝ, 0 < a ∧ deriv (ewaMap a b σ) (ewaEquilibrium a b σ) = -1 := by
  have hbm := mul_pos hb.1 (sub_pos.mpr hb.2); set a₂ : ℝ := 3 / (b * (1 - b))
  have ha₂ : 1 ≤ a₂ := (le_div_iff₀ hbm).mpr (by nlinarith [sq_nonneg (b - 1 / 2)])
  have hg1 : -1 ≤ deriv (ewaMap 1 b σ) (ewaEquilibrium 1 b σ) := by
    rw [deriv_ewaMap_ewaEquilibrium zero_lt_one hb hσ.1]
    linarith [hσ.2, sq_nonneg (ewaEquilibrium 1 b σ - 1 / 2)]
  have hg2 : deriv (ewaMap a₂ b σ) (ewaEquilibrium a₂ b σ) ≤ -1 := by
    have ha₂p := zero_lt_one.trans_le ha₂; rw [deriv_ewaMap_ewaEquilibrium ha₂p hb hσ.1]
    nlinarith [b_mul_one_sub_le_ewaEquilibrium ha₂p hb hσ.1,
      div_mul_cancel₀ (3 : ℝ) hbm.ne', hσ.1]
  obtain ⟨a, hm, heq⟩ := intermediate_value_Icc' ha₂ ((continuousOn_deriv_ewaMap_ewaEquilibrium
    hb hσ).mono fun _ hx ↦ zero_lt_one.trans_le hx.1) ⟨hg2, hg1⟩
  exact ⟨a, zero_lt_one.trans_le hm.1, heq⟩

/-- Critical intensity $a_0(b, \sigma) > 0$ with $f'_{a_0,b,\sigma}(\overline{x}) = -1$. -/
@[nolint defsWithUnderscore]
noncomputable def ewaStabilityThreshold (b σ : ℝ) : ℝ := by
  classical exact (if b ∈ Ioo 0 1 ∧ σ ∈ Icc 0 1 then
    invFun (fun a : ℝ ↦ if 0 < a then deriv (ewaMap a b σ) (ewaEquilibrium a b σ) else 2) (-1)
  else 0)
/-- Definitional unfolding of `ewaStabilityThreshold`. -/
theorem ewaStabilityThreshold_def :
    ewaStabilityThreshold = fun b σ : ℝ ↦ by
      classical exact (if b ∈ Ioo 0 1 ∧ σ ∈ Icc 0 1 then
        invFun (fun a : ℝ ↦ if 0 < a then deriv (ewaMap a b σ) (ewaEquilibrium a b σ) else 2) (-1)
      else 0) := by rfl
/-- Pointwise evaluation formula for `ewaStabilityThreshold`. -/
@[simp] theorem ewaStabilityThreshold_apply (b σ : ℝ) :
    ewaStabilityThreshold b σ = by
      classical exact (if b ∈ Ioo 0 1 ∧ σ ∈ Icc 0 1 then
        invFun (fun a : ℝ ↦ if 0 < a then deriv (ewaMap a b σ) (ewaEquilibrium a b σ) else 2) (-1)
      else 0) := by rfl

private lemma ewaStabilityThreshold_spec {b σ : ℝ} (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    0 < ewaStabilityThreshold b σ ∧ deriv (ewaMap (ewaStabilityThreshold b σ) b σ)
      (ewaEquilibrium (ewaStabilityThreshold b σ) b σ) = -1 := by
  classical
  obtain ⟨a, ha_pos, ha_eq⟩ := exists_ewaStabilityThreshold hb hσ
  let Φ : ℝ → ℝ := fun t ↦ if 0 < t then deriv (ewaMap t b σ) (ewaEquilibrium t b σ) else 2
  have hinv := invFun_eq (⟨a, by
    dsimp [Φ]; rw [ite_eq_left_iff.mpr fun h ↦ (h ha_pos).elim, ha_eq]⟩ : ∃ t : ℝ, Φ t = -1)
  rw [ewaStabilityThreshold_apply, ite_eq_left_iff.mpr fun h ↦ (h ⟨hb, hσ⟩).elim]
  dsimp [Φ] at hinv; split_ifs at hinv with hpos; exacts [⟨hpos, hinv⟩, by norm_num at hinv]

/-- Positivity of the stability threshold $a_0(b, \sigma) > 0$. -/
theorem ewaStabilityThreshold_pos {b σ : ℝ} (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    0 < ewaStabilityThreshold b σ := (ewaStabilityThreshold_spec hb hσ).1

/-- Defining derivative equation $f'_{a_0, b, \sigma}(\overline{x}) = -1$. -/
theorem deriv_ewaMap_ewaEquilibrium_threshold {b σ : ℝ} (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    deriv (ewaMap (ewaStabilityThreshold b σ) b σ)
      (ewaEquilibrium (ewaStabilityThreshold b σ) b σ) = -1 :=
  (ewaStabilityThreshold_spec hb hσ).2

/-- Uniqueness of the stability threshold $a_0(b, \sigma)$ in $(0, \infty)$. -/
theorem ewaStabilityThreshold_eq_iff {a b σ : ℝ} (ha : 0 < a) (hb : b ∈ Ioo 0 1)
    (hσ : σ ∈ Icc 0 1) :
    deriv (ewaMap a b σ) (ewaEquilibrium a b σ) = -1 ↔ a = ewaStabilityThreshold b σ :=
  ⟨fun hd ↦ (deriv_ewaMap_ewaEquilibrium_strictAntiOn hb hσ).injOn ha
    (ewaStabilityThreshold_pos hb hσ)
    (hd.trans (deriv_ewaMap_ewaEquilibrium_threshold hb hσ).symm),
   fun h ↦ h ▸ deriv_ewaMap_ewaEquilibrium_threshold hb hσ⟩

/-- For $0 < a < a_0(b, \sigma)$, $|f'_{a,b,\sigma}(\overline{x})| < 1$. -/
theorem abs_deriv_ewaMap_ewaEquilibrium_lt_one {a b σ : ℝ}
    (ha : 0 < a) (hlt : a < ewaStabilityThreshold b σ) (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    |deriv (ewaMap a b σ) (ewaEquilibrium a b σ)| < 1 := by
  have hgt := (deriv_ewaMap_ewaEquilibrium_threshold hb hσ).symm.trans_lt
    (deriv_ewaMap_ewaEquilibrium_strictAntiOn hb hσ ha (ewaStabilityThreshold_pos hb hσ) hlt)
  have hx := ewaEquilibrium_mem_Ioo a b σ
  exact abs_lt.mpr ⟨hgt, by
    rw [deriv_ewaMap_ewaEquilibrium ha hb hσ.1]
    nlinarith [mul_pos (mul_pos ha hx.1) (sub_pos.mpr hx.2), hσ.1]⟩

/-- For $a_0(b, \sigma) < a$, $1 < |f'_{a,b,\sigma}(\overline{x})|$. -/
theorem one_lt_abs_deriv_ewaMap_ewaEquilibrium {a b σ : ℝ}
    (hgt : ewaStabilityThreshold b σ < a) (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    1 < |deriv (ewaMap a b σ) (ewaEquilibrium a b σ)| :=
  have ha0 := ewaStabilityThreshold_pos hb hσ
  lt_abs.mpr (Or.inr (by linarith [(deriv_ewaMap_ewaEquilibrium_strictAntiOn hb hσ ha0
    (ha0.trans hgt) hgt).trans_eq (deriv_ewaMap_ewaEquilibrium_threshold hb hσ)]))

/-- Local attraction of $\overline{x}$ on $[0, 1]$ for $0 < a < a_0(b, \sigma)$. -/
theorem isAttractingFixedPtOn_ewaEquilibrium_of_lt_threshold {a b σ : ℝ}
    (ha : 0 < a) (hlt : a < ewaStabilityThreshold b σ) (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    IsAttractingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ) :=
  have hx := ewaEquilibrium_mem_Ioo a b σ
  isAttractingFixedPtOn_of_abs_deriv_lt_one (Ioo_subset_Icc_self hx)
    (ewaMap_ewaEquilibrium ha hb hσ.1) (hasDerivAt_ewaMap hx).differentiableAt
    (abs_deriv_ewaMap_ewaEquilibrium_lt_one ha hlt hb hσ)

/-- Local repulsion of $\overline{x}$ on $[0, 1]$ for $a_0(b, \sigma) < a$. -/
theorem isRepellingFixedPtOn_ewaEquilibrium_of_threshold_lt {a b σ : ℝ}
    (hgt : ewaStabilityThreshold b σ < a) (hb : b ∈ Ioo 0 1) (hσ : σ ∈ Icc 0 1) :
    IsRepellingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ) :=
  have hx := ewaEquilibrium_mem_Ioo a b σ
  isRepellingFixedPtOn_of_one_lt_abs_deriv (Ioo_subset_Icc_self hx)
    (ewaMap_ewaEquilibrium ((ewaStabilityThreshold_pos hb hσ).trans hgt) hb hσ.1)
    (hasDerivAt_ewaMap hx).differentiableAt (one_lt_abs_deriv_ewaMap_ewaEquilibrium hgt hb hσ)

/-- Strict antitonicity of $\sigma \mapsto a_0(b, \sigma)$ on $[0, 1]$. -/
theorem strictAntiOn_ewaStabilityThreshold {b : ℝ} (hb : b ∈ Ioo 0 1) :
    StrictAntiOn (fun σ ↦ ewaStabilityThreshold b σ) (Icc 0 1) := fun σ₁ hσ₁ σ₂ hσ₂ hlt ↦ by
  by_contra! hle
  have ha₁ := ewaStabilityThreshold_pos hb hσ₁; have ha₂ := ewaStabilityThreshold_pos hb hσ₂
  linarith [(deriv_ewaMap_ewaEquilibrium_threshold hb hσ₁) ▸
    (deriv_ewaMap_ewaEquilibrium_strictAntiOn hb hσ₁).antitoneOn ha₁ ha₂ hle,
    (deriv_ewaMap_ewaEquilibrium_threshold hb hσ₂) ▸
      deriv_ewaMap_ewaEquilibrium_strictAnti_sigma ha₂ hb hσ₁.1 hlt]

/-- Proposition 4.10 (`sigma-jet-arxiv.tex:747-750`): for $b \in (0, 1)$, $\sigma \in [0, 1]$,
$a_0 > 0$ separates attraction from repulsion and decreases strictly in $\sigma$. -/
theorem ewaEquilibrium_stability_threshold {b : ℝ} (hb : b ∈ Ioo 0 1) :
    (∀ σ ∈ Icc 0 1, ∀ a, 0 < a → a < ewaStabilityThreshold b σ →
      IsAttractingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ)) ∧
    (∀ σ ∈ Icc 0 1, ∀ a, ewaStabilityThreshold b σ < a →
      IsRepellingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ)) ∧
    StrictAntiOn (fun σ ↦ ewaStabilityThreshold b σ) (Icc 0 1) :=
  ⟨fun _ hσ _ ha hlt ↦ isAttractingFixedPtOn_ewaEquilibrium_of_lt_threshold ha hlt hb hσ,
   fun _ hσ _ hgt ↦ isRepellingFixedPtOn_ewaEquilibrium_of_threshold_lt hgt hb hσ,
   strictAntiOn_ewaStabilityThreshold hb⟩

/-- Proposition 4.11 (`sigma-jet-arxiv.tex:806-809`, part 1): for $\sigma \in (0, 1]$,
$\exists a^* > 0$ such that $\overline{x}$ is repelling on $[0, 1]$ for all $a > a^*$,
$b \in (0, 1)$. -/
theorem exists_uniform_repelling_threshold_of_sigma_pos {σ : ℝ} (hσ : σ ∈ Ioc 0 1) :
    ∃ a_star > 0, ∀ a > a_star, ∀ b ∈ Ioo 0 1,
      IsRepellingFixedPtOn (ewaMap a b σ) (Icc 0 1) (ewaEquilibrium a b σ) := by
  have h2σ : 0 < 2 - σ := by linarith [hσ.2]
  set M := 2 * (2 - σ) / σ; set c := 1 / (Real.exp M + 2)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_lt : c < 1 / 2 :=
    (div_lt_div_iff₀ (by positivity) two_pos).mpr (by linarith [Real.exp_pos M])
  have hlog_c : M < Real.log ((1 - c) / c) := by
    rw [show (1 - c) / c = Real.exp M + 1 by dsimp [c]; field_simp; ring]
    exact (Real.log_exp M).symm.trans_lt (Real.log_lt_log (Real.exp_pos M) (by linarith))
  refine ⟨(2 - σ) / (c * (1 - c)), div_pos h2σ (mul_pos hc_pos (by linarith)), fun a ha b hb ↦ ?_⟩
  have ha_pos := (div_pos h2σ (mul_pos hc_pos (by linarith))).trans ha
  have hmain : ∀ b' ∈ Ioc 0 (1 / 2 : ℝ),
      2 - σ < a * (ewaEquilibrium a b' σ * (1 - ewaEquilibrium a b' σ)) := fun b' hb' ↦ by
    set x := ewaEquilibrium a b' σ; have hx_pos : 0 < x := (ewaEquilibrium_mem_Ioo a b' σ).1
    have hx_le : x ≤ 1 / 2 := hb'.2.eq_or_lt.elim
      (fun h ↦ h ▸ (ewaEquilibrium_half ha_pos hσ.1.le).le)
      fun h ↦ (ewaEquilibrium_mem_Ioo_of_lt_half ha_pos ⟨hb'.1, h⟩ hσ.1).2.le
    rcases le_or_gt x c with hxc | hcx
    · have hM_lt := hlog_c.trans_le (Real.log_le_log (div_pos (by linarith) hc_pos)
        (show (1 - c) / c ≤ (1 - x) / x from (div_le_div_iff₀ hc_pos hx_pos).mpr (by nlinarith)))
      have hg_x : 2 - σ < σ * (1 - x) * Real.log ((1 - x) / x) := by
        have hσM : σ * M = 2 * (2 - σ) := by dsimp [M]; field_simp [hσ.1.ne']
        nlinarith [mul_lt_mul_of_pos_left hM_lt (mul_pos hσ.1 (by linarith : 0 < 1 - x)), hσ.1]
      have heq : x = b' + (σ / a) * Real.log ((1 - x) / x) :=
        ewaEquilibrium_eq_add_log ha_pos ⟨hb'.1, hb'.2.trans_lt (by norm_num)⟩ hσ.1.le
      have := ha_pos.ne'; field_simp at heq
      linarith [mul_lt_mul_of_pos_right (by linarith [mul_pos hb'.1 ha_pos] :
        σ * Real.log ((1 - x) / x) < a * x) (by linarith : 0 < 1 - x)]
    · have hcx' : c * (1 - c) < x * (1 - x) := by nlinarith [hcx, hx_le, hc_lt]
      nlinarith [(div_lt_iff₀ (mul_pos hc_pos (by linarith))).mp ha, ha_pos]
  have hprod_gt : 2 - σ < a * (ewaEquilibrium a b σ * (1 - ewaEquilibrium a b σ)) :=
    (le_or_gt b (1 / 2)).elim (fun h ↦ hmain b ⟨hb.1, h⟩) fun h ↦ by
      have := hmain (1 - b) ⟨sub_pos.mpr hb.2, by linarith⟩
      rwa [ewaEquilibrium_one_sub ha_pos hb hσ.1.le, sub_sub_cancel, mul_comm (1 - _)] at this
  have hx := ewaEquilibrium_mem_Ioo a b σ
  refine isRepellingFixedPtOn_of_one_lt_abs_deriv (Ioo_subset_Icc_self hx)
    (ewaMap_ewaEquilibrium ha_pos hb hσ.1.le) (hasDerivAt_ewaMap hx).differentiableAt
    (lt_abs.mpr (Or.inr (by rw [deriv_ewaMap_ewaEquilibrium ha_pos hb hσ.1.le]; linarith)))

/-- Proposition 4.11 (`sigma-jet-arxiv.tex:806-809`, part 2): at $\sigma = 0$, $\forall a > 0$,
$\exists b \in (0, 1)$ with Nash equilibrium $\overline{x} = b$ attracting on $[0, 1]$. -/
theorem exists_attracting_nash_of_sigma_zero {a : ℝ} (ha : 0 < a) :
    ∃ b ∈ Ioo 0 1, IsAttractingFixedPtOn (ewaMap a b 0) (Icc 0 1) (ewaEquilibrium a b 0) := by
  have hb : (1 / (a + 2) : ℝ) ∈ Ioo 0 1 :=
    ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hx := ewaEquilibrium_mem_Ioo a (1 / (a + 2)) 0
  refine ⟨1 / (a + 2), hb, isAttractingFixedPtOn_of_abs_deriv_lt_one (Ioo_subset_Icc_self hx)
    (ewaMap_ewaEquilibrium ha hb le_rfl) (hasDerivAt_ewaMap hx).differentiableAt ?_⟩
  rw [deriv_ewaMap_ewaEquilibrium ha hb le_rfl, ewaEquilibrium_sigma_zero ha hb, sub_zero, abs_lt]
  have hab : a * (1 / (a + 2)) < 1 := by rw [mul_one_div, div_lt_one (by linarith)]; linarith
  constructor <;> nlinarith [mul_pos (mul_pos ha hb.1) (sub_pos.mpr hb.2), hb.1, hb.2]

end StabilityThreshold

section LogitBestResponseDichotomy

private lemma deriv_ewaConjugateMap_sigma_one_neg {a b : ℝ} (ha : 0 < a) (y : ℝ) :
    deriv (ewaConjugateMap a b 1) y < 0 := by
  rw [deriv_ewaConjugateMap, sub_self, zero_sub]
  exact neg_neg_of_pos (div_pos (mul_pos ha (Real.exp_pos _)) (by positivity))

private lemma strictAnti_ewaConjugateMap_sigma_one {a b : ℝ} (ha : 0 < a) :
    StrictAnti (ewaConjugateMap a b 1) :=
  strictAntiOn_univ.mp (strictAntiOn_of_deriv_neg convex_univ (continuous_ewaConjugateMap a b
    1).continuousOn fun y _ ↦ deriv_ewaConjugateMap_sigma_one_neg ha y)

private lemma tendsto_even_odd_shift {f : ℝ → ℝ} {x q₁ q₂ : ℝ}
    (h1 : Tendsto (fun n ↦ (f^[2 * n]) (f x)) atTop (nhds q₁))
    (h2 : Tendsto (fun n ↦ (f^[2 * n + 1]) (f x)) atTop (nhds q₂)) :
    Tendsto (fun n ↦ (f^[2 * n]) x) atTop (nhds q₂) ∧
      Tendsto (fun n ↦ (f^[2 * n + 1]) x) atTop (nhds q₁) :=
  ⟨(tendsto_add_atTop_iff_nat 1).mp (h2.congr fun n ↦ by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, iterate_succ_apply f (2 * n + 1) x]),
   h1.congr fun n ↦ (iterate_succ_apply f (2 * n) x).symm⟩

private lemma ewaMap_sigma_one_dichotomy_conj {a b : ℝ}
    (hb : b ∈ Ioo 0 1) (hgt : ewaStabilityThreshold b 1 < a) :
    ∃ p₁ : ℝ, p₁ < ewaConjugateFixedPt a b 1 ∧
      IsAttractingPeriodicPtOn (ewaConjugateMap a b 1) univ 2 p₁ ∧
      (∀ y < ewaConjugateFixedPt a b 1,
        Tendsto (fun n ↦ ((ewaConjugateMap a b 1)^[2 * n]) y) atTop (nhds p₁) ∧
        Tendsto (fun n ↦ ((ewaConjugateMap a b 1)^[2 * n + 1]) y) atTop
          (nhds (ewaConjugateMap a b 1 p₁))) ∧
      (∀ y, ewaConjugateFixedPt a b 1 < y →
        Tendsto (fun n ↦ ((ewaConjugateMap a b 1)^[2 * n]) y) atTop
          (nhds (ewaConjugateMap a b 1 p₁)) ∧
        Tendsto (fun n ↦ ((ewaConjugateMap a b 1)^[2 * n + 1]) y) atTop (nhds p₁)) := by
  have hσ1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have ha := (ewaStabilityThreshold_pos hb hσ1).trans hgt
  set F := ewaConjugateMap a b 1; set y₀ := ewaConjugateFixedPt a b 1; set G := F^[2]
  have hy₀_fix : F y₀ = y₀ := ewaConjugateMap_fixedPt ha hb zero_le_one
  have hGy₀ : G y₀ = y₀ := by simp [G, hy₀_fix]
  have hy₀_mem : y₀ ∈ Ioo (-b) (1 - b) := hy₀_fix ▸ ewaConjugateMap_sigma_one_mem_Ioo a b y₀
  have hF_anti := strictAnti_ewaConjugateMap_sigma_one (b := b) ha
  have hG_mono : StrictMono G := hF_anti.comp hF_anti
  have hF_diff : Differentiable ℝ F :=
    fun y ↦ (hasDerivAt_ewaConjugateMap _ _ _ y).differentiableAt
  have hG_diff : Differentiable ℝ G := hF_diff.comp hF_diff
  have hGid : Continuous (fun y : ℝ ↦ G y - y) := hG_diff.continuous.sub continuous_id
  have hG_dp : ∀ y, 0 < deriv G y := fun y ↦ by
    rw [show G = F ∘ F from rfl, deriv_comp y (hF_diff (F y)) (hF_diff y)]
    exact mul_pos_of_neg_of_neg (deriv_ewaConjugateMap_sigma_one_neg ha _)
      (deriv_ewaConjugateMap_sigma_one_neg ha _)
  have hS := hasNegSchwarzianOn_ewaConjugateMap (b := b) ha le_rfl (by linarith)
  have hG_S : HasNegSchwarzianOn G univ := hS.comp hS (mapsTo_univ _ _)
  have hG_mem : ∀ y, G y ∈ Ioo (-b) (1 - b) := fun y ↦ ewaConjugateMap_sigma_one_mem_Ioo a b _
  have hd_G_y₀ : 1 < deriv G y₀ := by
    have hd := (deriv_ewaMap_ewaEquilibrium_strictAntiOn hb hσ1 (ewaStabilityThreshold_pos hb hσ1)
      ha hgt).trans_eq (deriv_ewaMap_ewaEquilibrium_threshold hb hσ1)
    dsimp only at hd
    rw [deriv_ewaMap_eq_deriv_ewaConjugateMap_of_isFixedPt ha.ne' (ewaEquilibrium_mem_Ioo a b 1)
      (ewaMap_ewaEquilibrium ha hb zero_le_one), ewaToReal_ewaEquilibrium ha.ne'] at hd
    rw [show G = F ∘ F from rfl, deriv_comp y₀ (hF_diff (F y₀)) (hF_diff y₀), hy₀_fix]; nlinarith
  obtain ⟨c, hc, hcu⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (((hasDerivAt_iff_tendsto_slope.mp (hG_diff y₀).hasDerivAt).mono_left
      (nhdsWithin_mono _ fun _ h ↦ ne_of_lt h)).eventually (lt_mem_nhds hd_G_y₀))
  set u := (max (-b) c + y₀) / 2
  have hmax : max (-b) c < y₀ := max_lt (by linarith [hy₀_mem.1]) hc
  have hu_lt : u < y₀ := by dsimp [u]; linarith
  have hGu_lt : G u < u := by
    have h1 : 1 < slope G y₀ u :=
      hcu ⟨by dsimp [u]; linarith [le_max_right (-b) c, hmax], hu_lt⟩
    rw [slope_def_field, hGy₀, lt_div_iff_of_neg (sub_neg.mpr hu_lt)] at h1; linarith
  obtain ⟨p₁, hp₁_mem, hp₁_eq⟩ := intermediate_value_Icc'
    (by dsimp [u]; linarith [le_max_left (-b) c, hy₀_mem.1] : -b ≤ u) hGid.continuousOn
    (⟨by linarith, by linarith [(hG_mem (-b)).1]⟩ : (0 : ℝ) ∈ Icc _ _)
  have hp₁_fix : G p₁ = p₁ := sub_eq_zero.mp hp₁_eq
  have hp₁_lt_u : p₁ < u := hp₁_mem.2.lt_of_ne fun h ↦ hGu_lt.ne (h ▸ hp₁_fix)
  have hp₁_lt_y₀ : p₁ < y₀ := hp₁_lt_u.trans hu_lt
  set p₂ := F p₁; have hy₀_lt_p₂ : y₀ < p₂ := hy₀_fix ▸ hF_anti hp₁_lt_y₀
  have hp₂_fix : G p₂ = p₂ := congrArg F hp₁_fix
  have hfix_set : ∀ z, G z = z → z = p₁ ∨ z = y₀ ∨ z = p₂ := fun z hz ↦ by
    by_contra! h
    have h4 := (hG_S.mono (subset_univ (Icc (-b) (1 - b)))).not_exists_four_fixedPoints_Icc
      fun x _ ↦ hG_dp x
    have P {w} (gw : G w = w) : G w = w ∧ w ∈ Icc (-b) (1 - b) :=
      ⟨gw, Ioo_subset_Icc_self (gw ▸ hG_mem w)⟩
    have J : ∀ {w₁ w₂ w₃ w₄}, G w₁ = w₁ → G w₂ = w₂ → G w₃ = w₃ → G w₄ = w₄ →
        w₁ < w₂ → w₂ < w₃ → w₃ < w₄ → False :=
      fun g1 g2 g3 g4 o1 o2 o3 ↦ h4 ⟨_, _, _, _, P g1, P g2, P g3, P g4, o1, o2, o3⟩
    rcases h.1.lt_or_gt with h1 | h1; · exact J hz hp₁_fix hGy₀ hp₂_fix h1 hp₁_lt_y₀ hy₀_lt_p₂
    rcases h.2.1.lt_or_gt with h2 | h2; · exact J hp₁_fix hz hGy₀ hp₂_fix h1 h2 hy₀_lt_p₂
    rcases h.2.2.lt_or_gt with h3 | h3; · exact J hp₁_fix hGy₀ hz hp₂_fix hp₁_lt_y₀ h2 h3
    exact J hp₁_fix hGy₀ hp₂_fix hz hp₁_lt_y₀ hy₀_lt_p₂ h3
  have hIVT : ∀ {u₁ u₂}, u₁ ≤ u₂ → u₂ < y₀ → p₁ ∉ Icc u₁ u₂ →
      ((G u₁ ≤ u₁ ∧ u₂ ≤ G u₂) ∨ (u₁ ≤ G u₁ ∧ G u₂ ≤ u₂)) → False := fun hu _ hp h0 ↦ by
    have hC {s} : ContinuousOn (fun y ↦ G y - y) s := hGid.continuousOn
    obtain ⟨w, hw, he⟩ := h0.elim
      (fun h ↦ intermediate_value_Icc hu hC ⟨sub_nonpos.mpr h.1, sub_nonneg.mpr h.2⟩)
      (fun h ↦ intermediate_value_Icc' hu hC ⟨sub_nonpos.mpr h.2, sub_nonneg.mpr h.1⟩)
    rcases hfix_set w (sub_eq_zero.mp he) with rfl | rfl | rfl <;>
      [exact hp hw; linarith [hw.2]; linarith [hw.2]]
  have hlt_p₁ : ∀ y < p₁, y < G y := fun y hy ↦ by_contra fun hle ↦
    hIVT (by linarith [(hG_mem y).1]) (hy.trans hp₁_lt_y₀) (fun h ↦ by linarith [h.2])
      (Or.inr ⟨(hG_mem (-b)).1.le, not_lt.mp hle⟩)
  have hIoo_p₁_y₀ : ∀ y ∈ Ioo p₁ y₀, G y < y := fun y hy ↦ by_contra fun hle ↦
    (le_or_gt y u).elim (fun h ↦ hIVT h hu_lt (fun m ↦ by linarith [hy.1, m.1])
        (Or.inr ⟨not_lt.mp hle, hGu_lt.le⟩))
      (fun h ↦ hIVT h.le hy.2 (fun m ↦ by linarith [hp₁_lt_u, m.1])
        (Or.inl ⟨hGu_lt.le, not_lt.mp hle⟩))
  have hd_G_p₁ : deriv G p₁ < 1 := by
    by_contra! hge
    obtain ⟨c₁, hc₁, hc₁d⟩ :=
      exists_deriv_eq_slope G hp₁_lt_y₀ hG_diff.continuous.continuousOn hG_diff.differentiableOn
    rw [hGy₀, hp₁_fix, div_self (sub_ne_zero.mpr hp₁_lt_y₀.ne')] at hc₁d
    obtain ⟨d, hd, hdd⟩ :=
      exists_deriv_eq_slope G hc₁.1 hG_diff.continuous.continuousOn hG_diff.differentiableOn
    have hmin := (hG_S.mono (subset_univ (Icc p₁ c₁))).min_abs_deriv_lt hc₁.1
      (fun x _ ↦ (hG_dp x).ne') d hd
    rw [abs_of_pos (hG_dp p₁), abs_of_pos (hG_dp c₁), abs_of_pos (hG_dp d), hc₁d] at hmin
    have hgt1 : 1 < deriv G d := (le_min hge le_rfl).trans_lt hmin
    rw [hdd, hp₁_fix, lt_div_iff₀ (sub_pos.mpr hc₁.1)] at hgt1; linarith [hIoo_p₁_y₀ c₁ hc₁]
  have hper_p₁ : IsAttractingPeriodicPtOn F univ 2 p₁ :=
    have hper : IsPeriodicPt F 2 p₁ := hp₁_fix
    have hmper : minimalPeriod F p₁ = 2 :=
      ((Nat.dvd_prime Nat.prime_two).mp hper.minimalPeriod_dvd).resolve_left fun h1 ↦ by
        linarith [show p₂ = p₁ from
          (by rw [← iterate_one F, ← h1]; exact isPeriodicPt_minimalPeriod F p₁ : F p₁ = p₁)]
    isAttractingPeriodicPtOn_iff.mpr
      ⟨by norm_num, hmper, isAttractingFixedPtOn_of_abs_deriv_lt_one
        (mem_univ p₁) hper (hG_diff p₁) (by rwa [abs_of_pos (hG_dp p₁)])⟩
  have hconv_lt : ∀ y < y₀, Tendsto (fun n ↦ (G^[n]) y) atTop (nhds p₁) := fun y hy ↦ by
    have hpick : ∀ {L}, Tendsto (fun n ↦ (G^[n]) y) atTop (nhds L) → L < y₀ → L = p₁ :=
      fun {L} hlim _ ↦ by
        rcases hfix_set _ (tendsto_nhds_unique (hG_diff.continuous.continuousAt.tendsto.comp
          hlim) (((tendsto_add_atTop_iff_nat 1).mpr hlim).congr fun n ↦
          iterate_succ_apply' G n y)) with rfl | rfl | rfl <;> first | rfl | linarith
    rcases le_or_gt y p₁ with hle_p₁ | hgt_p₁
    · have hle : ∀ n, (G^[n]) y ≤ p₁ := Nat.rec hle_p₁ fun n ih ↦
        (iterate_succ_apply' G n y).symm ▸ hp₁_fix ▸ hG_mono.monotone ih
      have hlim := tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n ↦ (hle n).lt_or_eq.elim
        (fun h ↦ (iterate_succ_apply' G n y).symm ▸ (hlt_p₁ _ h).le)
        fun h ↦ by rw [iterate_succ_apply', h, hp₁_fix]) ⟨p₁, forall_mem_range.mpr hle⟩
      rwa [hpick hlim ((ciSup_le hle).trans_lt hp₁_lt_y₀)] at hlim
    · have hmem : ∀ n, (G^[n]) y ∈ Ioo p₁ y₀ := Nat.rec ⟨hgt_p₁, hy⟩ fun n ih ↦ by
        rw [iterate_succ_apply']; exact ⟨hp₁_fix ▸ hG_mono ih.1, hGy₀ ▸ hG_mono ih.2⟩
      have hbdd : BddBelow (range fun n ↦ (G^[n]) y) :=
        ⟨p₁, forall_mem_range.mpr fun n ↦ (hmem n).1.le⟩
      have hlim := tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦
        (iterate_succ_apply' G n y).symm ▸ (hIoo_p₁_y₀ _ (hmem n)).le) hbdd
      rwa [hpick hlim ((ciInf_le hbdd 0).trans_lt hy)] at hlim
  have hpair_lt : ∀ y < y₀, Tendsto (fun n ↦ (F^[2 * n]) y) atTop (nhds p₁) ∧
      Tendsto (fun n ↦ (F^[2 * n + 1]) y) atTop (nhds (F p₁)) := fun y hy ↦
    have h1 : Tendsto (fun n ↦ (F^[2 * n]) y) atTop (nhds p₁) :=
      (hconv_lt y hy).congr fun n ↦ by change (F^[2])^[n] y = _; rw [← iterate_mul]
    ⟨h1, ((continuous_ewaConjugateMap a b 1).continuousAt.tendsto.comp h1).congr
      fun n ↦ (iterate_succ_apply' F (2 * n) y).symm⟩
  exact ⟨p₁, hp₁_lt_y₀, hper_p₁, hpair_lt, fun y hy ↦ have h := hpair_lt (F y) (hy₀_fix ▸
    hF_anti hy); tendsto_even_odd_shift h.1 h.2⟩

/-- Proposition 4.12 (`sigma-jet-arxiv.tex:891-894`, $\sigma = 1$): $\overline{x}$ attracts
$[0, 1]$ for $a < a_0$; for $a > a_0$ an attracting $2$-cycle attracts outside a countable
preimage of $\overline{x}$. -/
theorem ewaMap_sigma_one_dichotomy {b : ℝ} (hb : b ∈ Ioo 0 1) :
    let a₀ := ewaStabilityThreshold b 1
    0 < a₀ ∧
    (∀ a : ℝ, 0 < a → a < a₀ →
      IsAttractingFixedPtOn (ewaMap a b 1) (Icc 0 1) (ewaEquilibrium a b 1) ∧
      ∀ x ∈ Icc 0 1,
        Tendsto (fun n ↦ (ewaMap a b 1)^[n] x) atTop (nhds (ewaEquilibrium a b 1))) ∧
    (∀ a : ℝ, a₀ < a →
      IsRepellingFixedPtOn (ewaMap a b 1) (Icc 0 1) (ewaEquilibrium a b 1) ∧
      ∃ p ∈ Ioo 0 1, IsAttractingPeriodicPtOn (ewaMap a b 1) (Icc 0 1) 2 p ∧
        ∃ S : Set ℝ, S.Countable ∧
          (∀ x ∈ S, ∃ n : ℕ, ((ewaMap a b 1)^[n]) x = ewaEquilibrium a b 1) ∧
          ∀ x ∈ Icc 0 1, x ∉ S →
            (Tendsto (fun n ↦ ((ewaMap a b 1)^[2 * n]) x) atTop (nhds p) ∧
              Tendsto (fun n ↦ ((ewaMap a b 1)^[2 * n + 1]) x) atTop (nhds (ewaMap a b 1 p))) ∨
            (Tendsto (fun n ↦ ((ewaMap a b 1)^[2 * n]) x) atTop (nhds (ewaMap a b 1 p)) ∧
              Tendsto (fun n ↦ ((ewaMap a b 1)^[2 * n + 1]) x) atTop (nhds p))) := by
  have hσ1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨ewaStabilityThreshold_pos hb hσ1, fun a ha hlt ↦ ?_, fun a hgt ↦ ?_⟩
  · have hattr := isAttractingFixedPtOn_ewaEquilibrium_of_lt_threshold ha hlt hb hσ1
    exact ⟨hattr, tendsto_iterate_ewaMap_Icc_of_isAttracting_sigma_one ha hb hattr⟩
  · have ha := (ewaStabilityThreshold_pos hb hσ1).trans hgt
    obtain ⟨p₁, _, hper_p₁, hconj_lt, hconj_gt⟩ := ewaMap_sigma_one_dichotomy_conj hb hgt
    set p := ewaFromReal a p₁; have hp_mem := ewaFromReal_mem_Ioo a p₁
    have hper_p : IsAttractingPeriodicPtOn (ewaMap a b 1) (Icc 0 1) 2 p := by
      rwa [isAttractingPeriodicPtOn_ewaMap_iff ha.ne' hp_mem, ewaToReal_ewaFromReal ha.ne']
    refine ⟨isRepellingFixedPtOn_ewaEquilibrium_of_threshold_lt hgt hb hσ1, p, hp_mem, hper_p,
      {ewaEquilibrium a b 1}, countable_singleton _, fun _ hx ↦ ⟨0, hx⟩, fun x _ hxS ↦ ?_⟩
    set z := ewaMap a b 1 x; have hz := ewaMap_sigma_one_mem_Ioo a b x
    have hne : ewaToReal a z ≠ ewaConjugateFixedPt a b 1 := fun heq ↦ hxS
      ((strictAnti_ewaMap_sigma_one ha b).injective <|
        (by dsimp [z]; rw [← ewaFromReal_ewaToReal ha.ne' hz, heq, ewaEquilibrium_apply] :
          z = ewaEquilibrium a b 1).trans (ewaMap_ewaEquilibrium ha hb zero_le_one).symm)
    have htr : ∀ (m : ℕ → ℕ) q₁,
        Tendsto (fun n ↦ ((ewaConjugateMap a b 1)^[m n]) (ewaToReal a z)) atTop (nhds q₁) →
        Tendsto (fun n ↦ ((ewaMap a b 1)^[m n]) z) atTop (nhds (ewaFromReal a q₁)) :=
      fun m q₁ htm ↦ ((continuous_ewaFromReal a).continuousAt.tendsto.comp htm).congr fun n ↦ by
        dsimp; rw [ewaFromReal_iterate_ewaConjugateMap, ewaFromReal_ewaToReal ha.ne' hz]
    exact hne.lt_or_gt.elim
      (fun h ↦ Or.inr (tendsto_even_odd_shift (htr _ _ (hconj_lt _ h).1)
        ((ewaFromReal_ewaConjugateMap a b 1 p₁).symm ▸ htr _ _ (hconj_lt _ h).2)))
      fun h ↦ Or.inl (tendsto_even_odd_shift
        ((ewaFromReal_ewaConjugateMap a b 1 p₁).symm ▸ htr _ _ (hconj_gt _ h).1)
        (htr _ _ (hconj_gt _ h).2))

end LogitBestResponseDichotomy

end Papers.arxiv_2201_10992
