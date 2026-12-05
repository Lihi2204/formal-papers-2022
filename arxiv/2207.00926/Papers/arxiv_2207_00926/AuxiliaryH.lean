module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Auxiliary Threshold Function $H(\mu)$ for `arXiv:2207.00926v1`

This module formalizes the auxiliary function $H(\mu)$, its unique positive root $\mu_t$, and the
supremum $C_t^{\max} = \sup_{\mu \in (-\mu_t, \mu_t)} H(\mu)$ used in Lemma 2 (part `(P2)`) of
Mei, Yu, and Jiang (*Asymptotic Uncertainty of False Discovery Proportion*,
`arXiv:2207.00926v1`, `FDP-JASA.tex:187-190`, `Supp.tex:241-253, 338-362`).

## Main declarations

- `Hfun`, `Hfun_def`: $H(\mu) = \phi(|z_{t/2}| + \mu)(|z_{t/2}| + \mu) +
  \phi(|z_{t/2}| - \mu)(|z_{t/2}| - \mu)$.
- `muRoot`, `muRoot_mem_Ioo`, `Hfun_muRoot`, `muRoot_unique`: the unique positive root
  $\mu_t \in (|z_{t/2}|, |z_{t/2}| + 1)$ of $H(\mu) = 0$.
- `Hfun_pos_iff`, `Hfun_nonneg_iff`: exact sign characterization of $H(\mu)$ on
  $(-\mu_t, \mu_t)$ and $[-\mu_t, \mu_t]$.
- `Cmax`, `Hfun_le_Cmax`, `Cmax_pos`, `Cmax_eq_sSup_Icc`: the supremum
  $C_t^{\max} = \sup_{\mu \in (-\mu_t, \mu_t)} H(\mu) > 0$.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Papers.arxiv_2207_00926

/-! ### Auxiliary threshold function `Hfun`, root `muRoot`, and supremum `Cmax` -/

section AuxiliaryThresholdH

/-- The auxiliary function $H(\mu) = \phi(|z_{t/2}| + \mu)(|z_{t/2}| + \mu) +
\phi(|z_{t/2}| - \mu)(|z_{t/2}| - \mu)$ from `FDP-JASA.tex:187` and `Supp.tex:338`. -/
def Hfun (t μ : ℝ) : ℝ :=
  phiPdf (|zQuantile t| + μ) * (|zQuantile t| + μ) +
    phiPdf (|zQuantile t| - μ) * (|zQuantile t| - μ)

/-- Definitional equality for `Hfun`. -/
theorem Hfun_def (t μ : ℝ) :
    Hfun t μ = phiPdf (|zQuantile t| + μ) * (|zQuantile t| + μ) +
      phiPdf (|zQuantile t| - μ) * (|zQuantile t| - μ) :=
  rfl

/-- `Hfun t` is an even function of `μ`. -/
theorem Hfun_neg (t μ : ℝ) : Hfun t (-μ) = Hfun t μ := by
  rw [Hfun_def, Hfun_def, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]

/-- Continuity of `Hfun t`. -/
@[fun_prop]
theorem continuous_Hfun (t : ℝ) : Continuous (Hfun t) := by
  unfold Hfun
  fun_prop

/-- Derivative of `u ↦ phiPdf u * u` at `u` is `phiPdf u * (1 - u ^ 2)`. -/
private theorem hasDerivAt_phiPdf_mul (u : ℝ) :
    HasDerivAt (fun x => phiPdf x * x) (phiPdf u * (1 - u ^ 2)) u := by
  have h := (hasDerivAt_phiPdf u).mul (hasDerivAt_id' u)
  refine h.congr_deriv ?_
  ring

/-- `u ↦ phiPdf u * u` is strictly decreasing on `[1, ∞)`. -/
private theorem strictAntiOn_phiPdf_mul_Ici_one :
    StrictAntiOn (fun u => phiPdf u * u) (Set.Ici 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 1) (by fun_prop) fun u hu => ?_
  rw [interior_Ici, Set.mem_Ioi] at hu
  rw [(hasDerivAt_phiPdf_mul u).deriv]
  exact mul_neg_of_pos_of_neg (phiPdf_pos u) (by nlinarith)

/-- Derivative of `Hfun t` at `μ` is
`phiPdf (c + μ) * (1 - (c + μ) ^ 2) - phiPdf (c - μ) * (1 - (c - μ) ^ 2)` where
`c = |zQuantile t|`. -/
private theorem hasDerivAt_Hfun (t μ : ℝ) :
    HasDerivAt (Hfun t)
      (phiPdf (|zQuantile t| + μ) * (1 - (|zQuantile t| + μ) ^ 2) -
        phiPdf (|zQuantile t| - μ) * (1 - (|zQuantile t| - μ) ^ 2)) μ := by
  have h1 := (hasDerivAt_phiPdf_mul (|zQuantile t| + μ)).comp μ
    ((hasDerivAt_id' μ).const_add |zQuantile t|)
  have h2 := (hasDerivAt_phiPdf_mul (|zQuantile t| - μ)).comp μ
    ((hasDerivAt_id' μ).const_sub |zQuantile t|)
  refine (h1.add h2).congr_deriv ?_
  ring

/-- For `t ∈ (0, 1)` and `|μ| ≤ |zQuantile t|`, `0 < Hfun t μ`. -/
theorem Hfun_pos_of_abs_le {t μ : ℝ} (ht : t ∈ Set.Ioo 0 1) (hμ : |μ| ≤ |zQuantile t|) :
    0 < Hfun t μ := by
  have _hz_pos : 0 < |zQuantile t| := abs_pos.mpr (zQuantile_lt_zero ht).ne
  have hμ_ge : -|zQuantile t| ≤ μ := (abs_le.mp hμ).1
  have hμ_le : μ ≤ |zQuantile t| := (abs_le.mp hμ).2
  have h1 : 0 ≤ |zQuantile t| + μ := by linarith
  have h2 : 0 ≤ |zQuantile t| - μ := by linarith
  rw [Hfun_def]
  rcases eq_or_lt_of_le h1 with h1_eq | h1_pos
  · have h2_pos : 0 < |zQuantile t| - μ := by linarith
    rw [← h1_eq, mul_zero, zero_add]
    exact mul_pos (phiPdf_pos _) h2_pos
  · have hterm1 : 0 < phiPdf (|zQuantile t| + μ) * (|zQuantile t| + μ) :=
      mul_pos (phiPdf_pos _) h1_pos
    have hterm2 : 0 ≤ phiPdf (|zQuantile t| - μ) * (|zQuantile t| - μ) :=
      mul_nonneg (phiPdf_pos _).le h2
    linarith

/-- For `t ∈ (0, 1)` and `|zQuantile t| + 1 ≤ |μ|`, `Hfun t μ < 0`. -/
theorem Hfun_neg_of_abs_ge_add_one {t μ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hμ : |zQuantile t| + 1 ≤ |μ|) :
    Hfun t μ < 0 := by
  have hz_pos : 0 < |zQuantile t| := abs_pos.mpr (zQuantile_lt_zero ht).ne
  suffices hpos : ∀ m : ℝ, |zQuantile t| + 1 ≤ m → Hfun t m < 0 by
    rcases le_total 0 μ with hm | hm
    · exact hpos μ (by simpa [abs_of_nonneg hm] using hμ)
    · rw [← Hfun_neg]
      exact hpos (-μ) (by simpa [abs_of_nonpos hm] using hμ)
  intro m hm
  set c : ℝ := |zQuantile t|
  have hu2 : 1 ≤ m - c := by linarith
  have hu1 : m - c < m + c := by linarith
  have hanti := strictAntiOn_phiPdf_mul_Ici_one (Set.mem_Ici.mpr hu2)
    (Set.mem_Ici.mpr (hu2.trans hu1.le)) hu1
  have hneg : phiPdf (c - m) * (c - m) = -(phiPdf (m - c) * (m - c)) := by
    rw [show c - m = -(m - c) by ring, phiPdf_neg]
    ring
  rw [Hfun_def, add_comm c m, hneg]
  linarith

/-- On `[|zQuantile t|, |zQuantile t| + 1]`, `Hfun t` is strictly decreasing for `t ∈ (0, 1)`. -/
theorem strictAntiOn_Hfun_Icc {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    StrictAntiOn (Hfun t) (Set.Icc |zQuantile t| (|zQuantile t| + 1)) := by
  set c : ℝ := |zQuantile t|
  have hc_pos : 0 < c := abs_pos.mpr (zQuantile_lt_zero ht).ne
  refine strictAntiOn_of_deriv_neg (convex_Icc c (c + 1)) (continuous_Hfun t).continuousOn
    fun μ hμ => ?_
  rw [interior_Icc, Set.mem_Ioo] at hμ
  rw [(hasDerivAt_Hfun t μ).deriv]
  have hcm_lt : c - μ ∈ Set.Ioo (-1 : ℝ) 0 := ⟨by linarith [hμ.2], by linarith [hμ.1]⟩
  have h1_pos : 0 < 1 - (c - μ) ^ 2 := by nlinarith [hcm_lt.1, hcm_lt.2]
  have hlt_abs : |c - μ| < |c + μ| := by
    rw [abs_of_neg hcm_lt.2, abs_of_pos (by linarith [hc_pos, hμ.1])]
    linarith
  have hφ_lt : phiPdf (c + μ) < phiPdf (c - μ) := by
    rw [← phiPdf_neg (c - μ)]
    have h_eq1 : phiPdf (c + μ) = phiPdf |c + μ| := by
      rw [abs_of_pos (by linarith [hc_pos, hμ.1])]
    have h_eq2 : phiPdf (-(c - μ)) = phiPdf |c - μ| := by
      rw [abs_of_neg hcm_lt.2]
    rw [h_eq1, h_eq2]
    exact strictAntiOn_phiPdf_Ici (abs_nonneg _) (abs_nonneg _) hlt_abs
  have hstep1 : phiPdf (c + μ) * (1 - (c + μ) ^ 2) ≤ phiPdf (c + μ) * (1 - (c - μ) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (phiPdf_pos _).le
    nlinarith [hc_pos, hμ.1]
  have hstep2 : phiPdf (c + μ) * (1 - (c - μ) ^ 2) < phiPdf (c - μ) * (1 - (c - μ) ^ 2) :=
    mul_lt_mul_of_pos_right hφ_lt h1_pos
  linarith

/-- For `t ∈ (0, 1)`, there is a unique root `r ∈ (|zQuantile t|, |zQuantile t| + 1)` of
`Hfun t r = 0`. -/
theorem existsUnique_muRoot {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ∃! r, r ∈ Set.Ioo |zQuantile t| (|zQuantile t| + 1) ∧ Hfun t r = 0 := by
  set c : ℝ := |zQuantile t|
  have hc_pos : 0 < c := abs_pos.mpr (zQuantile_lt_zero ht).ne
  have hHc : 0 < Hfun t c := Hfun_pos_of_abs_le ht (by rw [abs_of_nonneg hc_pos.le])
  have hHc1 : Hfun t (c + 1) < 0 :=
    Hfun_neg_of_abs_ge_add_one ht (by rw [abs_of_nonneg (by linarith : 0 ≤ c + 1)])
  have hmem : (0 : ℝ) ∈ Set.Icc (Hfun t (c + 1)) (Hfun t c) := ⟨hHc1.le, hHc.le⟩
  obtain ⟨r, hr_Icc, hr_eq⟩ :=
    intermediate_value_Icc' (by linarith : c ≤ c + 1) (continuous_Hfun t).continuousOn hmem
  have hr_ne_c : r ≠ c := fun h => by
    have h0 := hHc
    rw [← h, hr_eq] at h0
    exact lt_irrefl 0 h0
  have hr_ne_c1 : r ≠ c + 1 := fun h => by
    have h0 := hHc1
    rw [← h, hr_eq] at h0
    exact lt_irrefl 0 h0
  have hr_Ioo : r ∈ Set.Ioo c (c + 1) :=
    ⟨lt_of_le_of_ne hr_Icc.1 hr_ne_c.symm, lt_of_le_of_ne hr_Icc.2 hr_ne_c1⟩
  refine ⟨r, ⟨hr_Ioo, hr_eq⟩, fun r' ⟨hr'_Ioo, hr'_eq⟩ => ?_⟩
  exact (strictAntiOn_Hfun_Icc ht).injOn (Set.Ioo_subset_Icc_self hr'_Ioo) hr_Icc
    (hr'_eq.trans hr_eq.symm)

/-- The unique root $\mu_t \in (|z_{t/2}|, |z_{t/2}| + 1)$ of $H(\mu) = 0$ for $t \in (0, 1)$,
defaulted to `0` outside `(0, 1)`. -/
def muRoot (t : ℝ) : ℝ :=
  if ht : t ∈ Set.Ioo 0 1 then (existsUnique_muRoot ht).choose else 0

/-- Definitional equality for `muRoot`. -/
theorem muRoot_def (t : ℝ) :
    muRoot t = if ht : t ∈ Set.Ioo 0 1 then (existsUnique_muRoot ht).choose else 0 :=
  rfl

/-- For `t ∈ (0, 1)`, `muRoot t ∈ (|zQuantile t|, |zQuantile t| + 1)`. -/
theorem muRoot_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    muRoot t ∈ Set.Ioo |zQuantile t| (|zQuantile t| + 1) := by
  rw [muRoot_def]
  split_ifs
  exact (existsUnique_muRoot ht).choose_spec.1.1

/-- For `t ∈ (0, 1)`, `0 < muRoot t`. -/
theorem muRoot_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : 0 < muRoot t :=
  lt_of_le_of_lt (abs_nonneg _) (muRoot_mem_Ioo ht).1

/-- For `t ∈ (0, 1)`, `Hfun t (muRoot t) = 0`. -/
theorem Hfun_muRoot {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : Hfun t (muRoot t) = 0 := by
  rw [muRoot_def]
  split_ifs
  exact (existsUnique_muRoot ht).choose_spec.1.2

/-- Uniqueness of `muRoot t` as the nonnegative root of `Hfun t r = 0` for `t ∈ (0, 1)`. -/
theorem muRoot_unique {t r : ℝ} (ht : t ∈ Set.Ioo 0 1) (hr0 : 0 ≤ r) (hr : Hfun t r = 0) :
    r = muRoot t := by
  have h1 : r ∈ Set.Ioo |zQuantile t| (|zQuantile t| + 1) := by
    refine ⟨?_, ?_⟩
    · by_contra hle
      push Not at hle
      have hpos := Hfun_pos_of_abs_le ht (by rwa [abs_of_nonneg hr0])
      linarith
    · by_contra hge
      push Not at hge
      have hneg := Hfun_neg_of_abs_ge_add_one ht (by rwa [abs_of_nonneg hr0])
      linarith
  exact (existsUnique_muRoot ht).unique ⟨h1, hr⟩ ⟨muRoot_mem_Ioo ht, Hfun_muRoot ht⟩

/-- Sign characterization of `Hfun`: for `t ∈ (0, 1)`, `0 < Hfun t μ ↔ μ ∈ (-muRoot t, muRoot t)`.
-/
theorem Hfun_pos_iff {t μ : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 < Hfun t μ ↔ μ ∈ Set.Ioo (-muRoot t) (muRoot t) := by
  have hanti := strictAntiOn_Hfun_Icc ht
  have hroot_mem := muRoot_mem_Ioo ht
  have hroot_eq := Hfun_muRoot ht
  have hnonneg : ∀ m : ℝ, 0 ≤ m → (0 < Hfun t m ↔ m < muRoot t) := by
    intro m hm
    rcases le_or_gt m |zQuantile t| with hmc | hmc
    · have hpos := Hfun_pos_of_abs_le ht (by rwa [abs_of_nonneg hm])
      exact ⟨fun _ => hmc.trans_lt hroot_mem.1, fun _ => hpos⟩
    · rcases lt_or_ge m (|zQuantile t| + 1) with hm1 | hm1
      · have hm_Icc : m ∈ Set.Icc |zQuantile t| (|zQuantile t| + 1) := ⟨hmc.le, hm1.le⟩
        have hr_Icc : muRoot t ∈ Set.Icc |zQuantile t| (|zQuantile t| + 1) :=
          Set.Ioo_subset_Icc_self hroot_mem
        constructor
        · intro hpos
          by_contra hge
          push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hlt
          · exact lt_irrefl 0 (hroot_eq ▸ hpos)
          · exact lt_irrefl 0 (hpos.trans ((hanti hr_Icc hm_Icc hlt).trans_eq hroot_eq))
        · intro hlt
          rw [← hroot_eq]
          exact hanti hm_Icc hr_Icc hlt
      · have hneg := Hfun_neg_of_abs_ge_add_one ht (by rwa [abs_of_nonneg hm])
        exact ⟨fun h => absurd (h.trans hneg) (lt_irrefl 0),
          fun h => absurd (h.trans hroot_mem.2) (not_lt.mpr hm1)⟩
  rcases le_total 0 μ with hμ | hμ
  · rw [hnonneg μ hμ, Set.mem_Ioo]
    exact ⟨fun h => ⟨by linarith [muRoot_pos ht], h⟩, fun h => h.2⟩
  · rw [← Hfun_neg, hnonneg (-μ) (neg_nonneg.mpr hμ), Set.mem_Ioo]
    constructor
    · intro h
      exact ⟨by linarith, by linarith [muRoot_pos ht]⟩
    · intro h
      linarith [h.1]

/-- Nonnegativity characterization of `Hfun`: for `t ∈ (0, 1)`,
`0 ≤ Hfun t μ ↔ μ ∈ [-muRoot t, muRoot t]`. -/
theorem Hfun_nonneg_iff {t μ : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    0 ≤ Hfun t μ ↔ μ ∈ Set.Icc (-muRoot t) (muRoot t) := by
  have hroot_eq : Hfun t (muRoot t) = 0 := Hfun_muRoot ht
  have hneg_root_eq : Hfun t (-muRoot t) = 0 := by rw [Hfun_neg, hroot_eq]
  constructor
  · intro hnn
    rcases hnn.eq_or_lt with heq | hpos
    · rcases le_total 0 μ with hμ | hμ
      · have h := muRoot_unique ht hμ heq.symm
        rw [h]
        exact ⟨by linarith [muRoot_pos ht], le_rfl⟩
      · have h := muRoot_unique ht (neg_nonneg.mpr hμ) (by rw [Hfun_neg, heq])
        rw [show μ = -muRoot t by linarith]
        exact ⟨le_rfl, by linarith [muRoot_pos ht]⟩
    · exact Set.Ioo_subset_Icc_self ((Hfun_pos_iff ht).mp hpos)
  · intro hIcc
    by_cases h1 : μ = -muRoot t
    · rw [h1, hneg_root_eq]
    · by_cases h2 : μ = muRoot t
      · rw [h2, hroot_eq]
      · exact ((Hfun_pos_iff ht).mpr
          ⟨lt_of_le_of_ne hIcc.1 (Ne.symm h1), lt_of_le_of_ne hIcc.2 h2⟩).le

/-- The supremum $C_t^{\max} = \sup_{\mu \in (-\mu_t, \mu_t)} H(\mu)$ from `FDP-JASA.tex:189` and
`Supp.tex:359`. -/
def Cmax (t : ℝ) : ℝ :=
  sSup (Hfun t '' Set.Ioo (-muRoot t) (muRoot t))

/-- Definitional equality for `Cmax`. -/
theorem Cmax_def (t : ℝ) : Cmax t = sSup (Hfun t '' Set.Ioo (-muRoot t) (muRoot t)) :=
  rfl

/-- For `t ∈ (0, 1)`, `Cmax t` is bounded above and `Hfun t μ ≤ Cmax t` for every
`μ ∈ [-muRoot t, muRoot t]`. -/
theorem Hfun_le_Cmax {t μ : ℝ} (ht : t ∈ Set.Ioo 0 1)
    (hμ : μ ∈ Set.Icc (-muRoot t) (muRoot t)) :
    Hfun t μ ≤ Cmax t := by
  have hbdd_Icc : BddAbove (Hfun t '' Set.Icc (-muRoot t) (muRoot t)) :=
    (isCompact_Icc.image (continuous_Hfun t)).bddAbove
  have hbdd_Ioo : BddAbove (Hfun t '' Set.Ioo (-muRoot t) (muRoot t)) :=
    hbdd_Icc.mono (Set.image_mono Set.Ioo_subset_Icc_self)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-muRoot t) (muRoot t) :=
    ⟨neg_lt_zero.mpr (muRoot_pos ht), muRoot_pos ht⟩
  have hC0 : 0 < Cmax t := by
    have hH0 : 0 < Hfun t 0 := (Hfun_pos_iff ht).mpr h0_mem
    have hle : Hfun t 0 ≤ Cmax t := le_csSup hbdd_Ioo ⟨0, h0_mem, rfl⟩
    exact hH0.trans_le hle
  by_cases h1 : μ = -muRoot t
  · rw [h1, Hfun_neg, Hfun_muRoot ht]
    exact hC0.le
  · by_cases h2 : μ = muRoot t
    · rw [h2, Hfun_muRoot ht]
      exact hC0.le
    · refine le_csSup hbdd_Ioo ⟨μ, ?_, rfl⟩
      exact ⟨lt_of_le_of_ne hμ.1 (Ne.symm h1), lt_of_le_of_ne hμ.2 h2⟩

/-- For `t ∈ (0, 1)`, `0 < Cmax t`. -/
theorem Cmax_pos {t : ℝ} (ht : t ∈ Set.Ioo 0 1) : 0 < Cmax t := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-muRoot t) (muRoot t) :=
    ⟨neg_lt_zero.mpr (muRoot_pos ht), muRoot_pos ht⟩
  exact ((Hfun_pos_iff ht).mpr h0).trans_le (Hfun_le_Cmax ht (Set.Ioo_subset_Icc_self h0))

/-- For `t ∈ (0, 1)`, `Cmax t` equals the supremum over the closed interval `[-muRoot t, muRoot t]`.
-/
theorem Cmax_eq_sSup_Icc {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    Cmax t = sSup (Hfun t '' Set.Icc (-muRoot t) (muRoot t)) := by
  have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-muRoot t) (muRoot t) :=
    ⟨neg_lt_zero.mpr (muRoot_pos ht), muRoot_pos ht⟩
  have hbdd_Icc : BddAbove (Hfun t '' Set.Icc (-muRoot t) (muRoot t)) :=
    (isCompact_Icc.image (continuous_Hfun t)).bddAbove
  refine le_antisymm ?_ ?_
  · exact csSup_le_csSup hbdd_Icc ⟨Hfun t 0, 0, h0_Ioo, rfl⟩
      (Set.image_mono Set.Ioo_subset_Icc_self)
  · refine csSup_le ⟨Hfun t 0, 0, Set.Ioo_subset_Icc_self h0_Ioo, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact Hfun_le_Cmax ht hμ

end AuxiliaryThresholdH

end Papers.arxiv_2207_00926

end
