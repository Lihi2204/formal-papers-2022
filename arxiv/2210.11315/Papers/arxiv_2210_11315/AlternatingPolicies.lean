module

/- Source paper attribution (adapted work):
   Title: The Kind of Silence: Managing a Reputation for Voluntary Disclosure in Financial Markets
   Creators: Miles B. Gietzmann, Adam J. Ostaszewski
   Source: arXiv:2210.11315 (v2, 2023-02-23), https://arxiv.org/abs/2210.11315
   Copyright: Copyright © 2022–2023 Miles B. Gietzmann, Adam J. Ostaszewski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: The original authors do not endorse this adapted work. -/

public import Papers.arxiv_2210_11315.BaselinePolicies

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alternating Multi-Switch Policies, Lemma 4, and Certainty-Equivalent $\kappa$

This module formalizes binary alternating $n$-switch disclosure policies on $[0, 1]$, their exact
piecewise trajectory formulas (Lemma 4), monotonicity of the effective $\bar\kappa$ sequence,
the reduced interval sum for `(obj-2)` under piecewise-constant or constant $\kappa$, and the
first-mean-value certainty-equivalent $\kappa$ lemma from Sections 4, 5, and Appendix B of the
paper under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2210_11315.alternatingPolicy`,
  `Papers.arxiv_2210_11315.isAdmissibleControl_alternatingPolicy`,
  `Papers.arxiv_2210_11315.controlState_alternatingPolicy_mem_Icc`,
  `Papers.arxiv_2210_11315.controlState_alternatingPolicy_step`.
- `Papers.arxiv_2210_11315.kappaSeq`, `Papers.arxiv_2210_11315.kappaSeq_zero`,
  `Papers.arxiv_2210_11315.lemma4_candidFirst`,
  `Papers.arxiv_2210_11315.lemma4_sparingFirst`,
  `Papers.arxiv_2210_11315.kappaSeq_antitone`.
- `Papers.arxiv_2210_11315.objective2_alternatingPolicy_piecewiseKappa_eq_sum`,
  `Papers.arxiv_2210_11315.objective2_alternatingPolicy_eq_sum`,
  `Papers.arxiv_2210_11315.certaintyEquivalent_kappa_exists`.

## Source correspondence

`Kind_of_Silencev-v2-arXiv.tex` (`arXiv:2210.11315v2`):
- Section 4.3 Remark (`lines 1014–1020`): `certaintyEquivalent_kappa_exists`.
- Section 5 Remark (`lines 1071–1093`) and Appendix B Lemma 4 (`lines 1985–2169`):
  `alternatingPolicy`, `kappaSeq`, `lemma4_candidFirst`, `lemma4_sparingFirst`,
  `kappaSeq_antitone`.
- Section 2 (`lines 501–504`) and Appendix B (`lines 2175–2185, 2366–2422`):
  `objective2_alternatingPolicy_piecewiseKappa_eq_sum`, `objective2_alternatingPolicy_eq_sum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped Topology

namespace Papers.arxiv_2210_11315

/-! ### Alternating $n$-switch policies and trajectories -/

/-- Alternating $n$-switch control policy on $0 = \theta_0 < \theta_1 < \dots < \theta_{n+1} = 1$:
takes value `initVal` on even-indexed intervals $[\theta_{2k}, \theta_{2k+1})$ and `1 - initVal`
on odd-indexed intervals $[\theta_{2k+1}, \theta_{2k+2})$. -/
def alternatingPolicy (n : ℕ) (θ : Fin (n + 2) → ℝ) (initVal : ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin (n + 1), if t ∈ Ico (θ i.castSucc) (θ i.succ) then
    (if i.val % 2 = 0 then initVal else 1 - initVal) else 0

/-- Definitional unfolding of `alternatingPolicy`. -/
theorem alternatingPolicy_def (n : ℕ) (θ : Fin (n + 2) → ℝ) (initVal : ℝ) (t : ℝ) :
    alternatingPolicy n θ initVal t = ∑ i : Fin (n + 1), if t ∈ Ico (θ i.castSucc) (θ i.succ) then
      (if i.val % 2 = 0 then initVal else 1 - initVal) else 0 := by rfl

private lemma alternatingPolicy_disjoint {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    {i j : Fin (n + 1)} {t : ℝ} (hi : t ∈ Ico (θ i.castSucc) (θ i.succ))
    (hj : t ∈ Ico (θ j.castSucc) (θ j.succ)) : i = j := by
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [hi.2, hj.1, hθ.monotone (Fin.succ_le_castSucc_iff.2 hlt)]
  · linarith [hj.2, hi.1, hθ.monotone (Fin.succ_le_castSucc_iff.2 hgt)]

private lemma integral_Ioo_congr_of_le {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, f t = g t) : ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact setIntegral_congr_fun measurableSet_Ioo h

private lemma continuous_sparingState (σ lam : ℝ) : Continuous (sparingState σ lam) := by
  rw [show sparingState σ lam = fun t ↦ Real.exp (-lam * discountG σ t) from
    funext (sparingState_def σ lam)]
  exact Real.continuous_exp.comp (continuous_const.mul (continuous_discountG σ))

/-- Value of `alternatingPolicy` on $[\theta_i, \theta_{i+1})$. -/
theorem alternatingPolicy_apply_of_mem_Ico {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (initVal : ℝ) {i : Fin (n + 1)} {t : ℝ} (ht : t ∈ Ico (θ i.castSucc) (θ i.succ)) :
    alternatingPolicy n θ initVal t = if i.val % 2 = 0 then initVal else 1 - initVal := by
  rw [alternatingPolicy_def, Finset.sum_eq_single i]
  · exact ite_eq_left_iff.2 fun h ↦ absurd ht h
  · exact fun j _ hji ↦ ite_eq_right_iff.2 fun hj ↦ absurd (alternatingPolicy_disjoint hθ hj ht) hji
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Value of `alternatingPolicy` on $(\theta_i, \theta_{i+1})$. -/
theorem alternatingPolicy_apply_of_mem_Ioo {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (initVal : ℝ) {i : Fin (n + 1)} {t : ℝ} (ht : t ∈ Ioo (θ i.castSucc) (θ i.succ)) :
    alternatingPolicy n θ initVal t = if i.val % 2 = 0 then initVal else 1 - initVal :=
  alternatingPolicy_apply_of_mem_Ico hθ initVal ⟨ht.1.le, ht.2⟩

private lemma exists_mem_Ico_of_strictMono {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    ∃ i : Fin (n + 1), t ∈ Ico (θ i.castSucc) (θ i.succ) := by
  classical
  have hex : ∃ m : ℕ, ∃ hm : m < n + 2, t < θ ⟨m, hm⟩ := ⟨n + 1, by omega, h1 ▸ ht.2⟩
  let k : ℕ := Nat.find hex
  obtain ⟨hk_lt, ht_lt⟩ := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra hk0
    rw [show (⟨k, hk_lt⟩ : Fin (n + 2)) = 0 from Fin.ext (by dsimp; omega), h0] at ht_lt
    linarith [ht.1]
  refine ⟨⟨k - 1, by omega⟩, not_lt.1 fun hlt ↦
    Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, hlt⟩, ?_⟩
  convert ht_lt using 2; ext; simp only [Fin.val_succ]; omega

/-- Admissibility of `alternatingPolicy` on $[0, 1]$ whenever `initVal ∈ [0, 1]` and
$0 = \theta_0 < \theta_1 < \dots < \theta_{n+1} = 1$. -/
theorem isAdmissibleControl_alternatingPolicy {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ)
    (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) {initVal : ℝ}
    (hinit : initVal ∈ Icc (0 : ℝ) 1) :
    IsAdmissibleControl (alternatingPolicy n θ initVal) := by
  classical
  refine (isAdmissibleControl_iff).2 ⟨fun t ht ↦ ?_, ?_, Finset.univ.image θ, fun t ht ↦ ?_⟩
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · rw [alternatingPolicy_def, Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.2 fun hmem ↦ by
        linarith [hmem.2, hθ.monotone (Fin.le_last i.succ), h1]]
      exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_strictMono h0 h1 ⟨ht.1, ht1⟩
      rw [alternatingPolicy_apply_of_mem_Ico hθ initVal hi]
      split_ifs <;> [exact hinit; exact ⟨by linarith [hinit.2], by linarith [hinit.1]⟩]
  · rw [show alternatingPolicy n θ initVal = fun t ↦ ∑ i : Fin (n + 1),
        (Ico (θ i.castSucc) (θ i.succ)).indicator
          (fun _ ↦ if i.val % 2 = 0 then initVal else 1 - initVal) t from
        funext (fun t ↦ by
          rw [alternatingPolicy_def]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [Set.indicator]),
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      (integrable_const _).indicator measurableSet_Ico
  · obtain ⟨i, hi⟩ := exists_mem_Ico_of_strictMono h0 h1 ⟨ht.1.1.le, ht.1.2⟩
    have ht_ne : t ≠ θ i.castSucc := fun heq ↦
      ht.2 (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i.castSucc, Finset.mem_univ _, heq.symm⟩))
    exact (continuousAt_const (y := if i.val % 2 = 0 then initVal else 1 - initVal)).congr
      (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne hi.1 ht_ne.symm, hi.2⟩) fun s hs ↦
        (alternatingPolicy_apply_of_mem_Ioo hθ initVal hs).symm)

private lemma intervalIntegral_eq_sum_fin {n : ℕ} {θ : Fin (n + 2) → ℝ} {f : ℝ → ℝ}
    (hf : ∀ i : Fin (n + 1), IntervalIntegrable f volume (θ i.castSucc) (θ i.succ))
    (k : ℕ) (hk : k < n + 2) :
    ∫ u in θ 0..θ ⟨k, hk⟩, f u = ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < k),
      ∫ u in θ j.castSucc..θ j.succ, f u := by
  have hpref : ∀ m (hm : m < n + 2), IntervalIntegrable f volume (θ 0) (θ ⟨m, hm⟩) := by
    intro m; induction m with
    | zero => exact fun _ ↦ IntervalIntegrable.refl
    | succ r ihr => exact fun hr ↦ (ihr (by omega)).trans (hf ⟨r, by omega⟩)
  induction k with
  | zero =>
    rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < 0) = ∅ by ext j; simp,
      Finset.sum_empty]; exact intervalIntegral.integral_same
  | succ m ih =>
    let jm : Fin (n + 1) := ⟨m, by omega⟩
    have hfilt : Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < m + 1) =
        insert jm (Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < m)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jm]; omega
    have hjm0 : (⟨m, by omega⟩ : Fin (n + 2)) = jm.castSucc := Fin.ext rfl
    have hfjm : IntervalIntegrable f volume (θ ⟨m, by omega⟩) (θ jm.succ) := hjm0 ▸ hf jm
    rw [show (⟨m + 1, hk⟩ : Fin (n + 2)) = jm.succ from Fin.ext rfl,
      ← intervalIntegral.integral_add_adjacent_intervals (hpref m (by omega)) hfjm,
      ih (by omega), hfilt, Finset.sum_insert (by simp [jm]), hjm0, add_comm]

/-- Exact value of `controlState` inside a constancy interval $[\theta_i, \theta_{i+1}]$. -/
theorem controlState_alternatingPolicy_mem_Icc {σ lam : ℝ} {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    {initVal : ℝ} (hinit : initVal ∈ Icc (0 : ℝ) 1) (i : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Icc (θ i.castSucc) (θ i.succ)) :
    controlState σ lam (alternatingPolicy n θ initVal) t =
      controlState σ lam (alternatingPolicy n θ initVal) (θ i.castSucc) *
        Real.exp (-lam * (if i.val % 2 = 0 then initVal else 1 - initVal) *
          (discountG σ t - discountG σ (θ i.castSucc))) := by
  have hpi_int := ((isAdmissibleControl_iff).1
    (isAdmissibleControl_alternatingPolicy hθ h0 h1 hinit)).2.1
  have ha01 : θ i.castSucc ∈ Icc (0 : ℝ) 1 :=
    ⟨h0 ▸ hθ.monotone (Fin.zero_le _), h1 ▸ hθ.monotone (Fin.le_last _)⟩
  have hb01 : θ i.succ ∈ Icc (0 : ℝ) 1 :=
    ⟨h0 ▸ hθ.monotone (Fin.zero_le _), h1 ▸ hθ.monotone (Fin.le_last _)⟩
  have hdiv := controlState_div_controlState σ lam hpi_int ha01
    ⟨ha01.1.trans ht.1, ht.2.trans hb01.2⟩
  have hint : ∫ u in θ i.castSucc..t, alternatingPolicy n θ initVal u * discountH σ u =
      (if i.val % 2 = 0 then initVal else 1 - initVal) *
        (discountG σ t - discountG σ (θ i.castSucc)) := by
    rw [integral_Ioo_congr_of_le ht.1 (fun u hu ↦ by
        rw [alternatingPolicy_apply_of_mem_Ioo hθ initVal ⟨hu.1, hu.2.trans_le ht.2⟩]),
      intervalIntegral.integral_const_mul, discountG_def, discountG_def,
      intervalIntegral.integral_interval_sub_left
        ((continuous_discountH σ).intervalIntegrable 0 t)
        ((continuous_discountH σ).intervalIntegrable 0 (θ i.castSucc))]
  rw [hint, div_eq_iff (controlState_pos σ lam _ _).ne'] at hdiv
  rw [hdiv, mul_comm]; congr 2; ring

/-- Exact step formula for `controlState` across one subinterval $[\theta_i, \theta_{i+1}]$. -/
theorem controlState_alternatingPolicy_step {σ lam : ℝ} {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    {initVal : ℝ} (hinit : initVal ∈ Icc (0 : ℝ) 1) (i : Fin (n + 1)) :
    controlState σ lam (alternatingPolicy n θ initVal) (θ i.succ) =
      controlState σ lam (alternatingPolicy n θ initVal) (θ i.castSucc) *
        Real.exp (-lam * (if i.val % 2 = 0 then initVal else 1 - initVal) *
          (discountG σ (θ i.succ) - discountG σ (θ i.castSucc))) :=
  controlState_alternatingPolicy_mem_Icc hθ h0 h1 hinit i
    (right_mem_Icc.2 (hθ (Fin.castSucc_lt_succ (i := i))).le)

/-! ### Effective $\kappa$-sequence and Lemma 4 -/

/-- Effective $\kappa$-sequence $\bar\kappa_j := \kappa \gamma_{\theta_j}$ (`lines 501–504`). -/
def kappaSeq (σ lam κ : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ) (initVal : ℝ)
    (j : Fin (n + 2)) : ℝ :=
  κ * controlState σ lam (alternatingPolicy n θ initVal) (θ j)

/-- Definitional unfolding of `kappaSeq`. -/
theorem kappaSeq_def (σ lam κ : ℝ) (n : ℕ) (θ : Fin (n + 2) → ℝ) (initVal : ℝ)
    (j : Fin (n + 2)) :
    kappaSeq σ lam κ n θ initVal j =
      κ * controlState σ lam (alternatingPolicy n θ initVal) (θ j) := by rfl

/-- Initial value $\bar\kappa_0 = \kappa$ when $\theta_0 = 0$. -/
theorem kappaSeq_zero (σ lam κ : ℝ) {n : ℕ} {θ : Fin (n + 2) → ℝ} (h0 : θ 0 = 0)
    (initVal : ℝ) : kappaSeq σ lam κ n θ initVal 0 = κ := by
  rw [kappaSeq_def, h0, controlState_zero, mul_one]

private lemma alt_sum_step2 {N M L p : ℕ} (f : Fin N → ℝ) (hL : L = M + 2) (hLN : L ≤ N)
    (hp : (M + p) % 2 = 0) :
    ∑ k : Fin L, (-1 : ℝ) ^ (k.val + p) * f ⟨k.val, by omega⟩ =
      (∑ k : Fin M, (-1 : ℝ) ^ (k.val + p) * f ⟨k.val, by omega⟩) +
        f ⟨M, by omega⟩ - f ⟨M + 1, by omega⟩ := by
  subst hL
  have hp0 : (-1 : ℝ) ^ (M + p) = 1 := by
    rw [show M + p = 2 * ((M + p) / 2) by omega, pow_mul]; norm_num
  have hp1 : (-1 : ℝ) ^ (M + 1 + p) = -1 := by
    rw [show M + 1 + p = (M + p) + 1 by omega, pow_succ, hp0]; norm_num
  have h1 : ∑ k : Fin ((M + 1) + 1), (-1 : ℝ) ^ (k.val + p) * f ⟨k.val, by omega⟩ =
      (∑ k : Fin (M + 1), (-1 : ℝ) ^ (k.val + p) * f ⟨k.val, by omega⟩) - f ⟨M + 1, by omega⟩ := by
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, hp1]; ring
  rw [h1, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last, hp0]; ring

/-- **Lemma 4(i)** (`lines 1990–2003, 2101–2112`): for a candid-first alternating policy
(`initVal = 0`), $\gamma_{\theta_{2m+1}} = \gamma_{\theta_{2m}}$ and
$\log \gamma_{\theta_{2m}} = \lambda \sum_{k=0}^{2m} (-1)^{k+1} g(\theta_k)$. -/
theorem lemma4_candidFirst {σ lam : ℝ} {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) (m : ℕ)
    (hm : 2 * m < n + 2) :
    Real.log (controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * m, hm⟩)) =
        lam * ∑ k : Fin (2 * m + 1), (-1 : ℝ) ^ (k.val + 1) * discountG σ (θ ⟨k.val, by omega⟩) ∧
      controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * m, hm⟩) =
        Real.exp (lam * ∑ k : Fin (2 * m + 1),
          (-1 : ℝ) ^ (k.val + 1) * discountG σ (θ ⟨k.val, by omega⟩)) ∧
      (∀ hm1 : 2 * m + 1 < n + 2,
        controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * m + 1, hm1⟩) =
          controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * m, hm⟩)) := by
  have hinit : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hstep_even : ∀ (r : ℕ) (hr : 2 * r + 1 < n + 2),
      controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * r + 1, hr⟩) =
        controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * r, by omega⟩) := fun r hr ↦ by
    have hs := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit
      ⟨2 * r, by omega⟩
    simpa [show (2 * r) % 2 = 0 by omega] using hs
  have hexp : ∀ (r : ℕ) (hr : 2 * r < n + 2),
      controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * r, hr⟩) =
        Real.exp (lam * ∑ k : Fin (2 * r + 1),
          (-1 : ℝ) ^ (k.val + 1) * discountG σ (θ ⟨k.val, by omega⟩)) := by
    intro r; induction r with
    | zero =>
      exact fun hr ↦ by
        rw [show (⟨2 * 0, hr⟩ : Fin (n + 2)) = 0 from Fin.ext rfl, h0, controlState_zero]; simp [h0]
    | succ q ih =>
      intro hr
      have hs1 := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit
        ⟨2 * q + 1, by omega⟩
      rw [show (⟨2 * q + 1, by omega⟩ : Fin (n + 1)).succ = ⟨2 * (q + 1), hr⟩ from
        Fin.ext (by dsimp; omega)] at hs1
      have hs1' : controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * (q + 1), hr⟩) =
          controlState σ lam (alternatingPolicy n θ 0) (θ ⟨2 * q + 1, by omega⟩) *
            Real.exp (-lam * (discountG σ (θ ⟨2 * (q + 1), hr⟩) -
              discountG σ (θ ⟨2 * q + 1, by omega⟩))) := by
        simpa [show ¬ (2 * q + 1) % 2 = 0 by omega] using hs1
      rw [hs1', hstep_even q (by omega), ih (by omega), ← Real.exp_add]; congr 1
      rw [alt_sum_step2 (fun j : Fin (n + 2) ↦ discountG σ (θ j))
        (M := 2 * q + 1) (L := 2 * (q + 1) + 1) (p := 1) (by omega) (by omega) (by omega),
        show (⟨2 * q + 1 + 1, by omega⟩ : Fin (n + 2)) = ⟨2 * (q + 1), hr⟩ from
          Fin.ext (by dsimp; omega)]; ring
  exact ⟨by rw [hexp m hm, Real.log_exp], hexp m hm, hstep_even m⟩

/-- **Lemma 4(ii)** (`lines 2005–2019, 2113–2124`): for a sparing-first alternating policy
(`initVal = 1`), $\gamma_{\theta_{2m+2}} = \gamma_{\theta_{2m+1}}$ and
$\log \gamma_{\theta_{2m+1}} = \lambda \sum_{k=0}^{2m+1} (-1)^k g(\theta_k)$. -/
theorem lemma4_sparingFirst {σ lam : ℝ} {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1) (m : ℕ)
    (hm : 2 * m + 1 < n + 2) :
    Real.log (controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * m + 1, hm⟩)) =
        lam * ∑ k : Fin (2 * m + 2), (-1 : ℝ) ^ k.val * discountG σ (θ ⟨k.val, by omega⟩) ∧
      controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * m + 1, hm⟩) =
        Real.exp (lam * ∑ k : Fin (2 * m + 2),
          (-1 : ℝ) ^ k.val * discountG σ (θ ⟨k.val, by omega⟩)) ∧
      (∀ hm2 : 2 * m + 2 < n + 2,
        controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * m + 2, hm2⟩) =
          controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * m + 1, hm⟩)) := by
  have hinit : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstep_odd : ∀ (r : ℕ) (hr : 2 * r + 2 < n + 2),
      controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * r + 2, hr⟩) =
        controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * r + 1, by omega⟩) := fun r hr ↦ by
    have hs := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit
      ⟨2 * r + 1, by omega⟩
    simpa [show ¬ (2 * r + 1) % 2 = 0 by omega] using hs
  have hexp : ∀ (r : ℕ) (hr : 2 * r + 1 < n + 2),
      controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * r + 1, hr⟩) =
        Real.exp (lam * ∑ k : Fin (2 * r + 2),
          (-1 : ℝ) ^ k.val * discountG σ (θ ⟨k.val, by omega⟩)) := by
    intro r; induction r with
    | zero =>
      intro hr
      have hs := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit
        ⟨0, by omega⟩
      have hs' : controlState σ lam (alternatingPolicy n θ 1) (θ ⟨1, hr⟩) =
          Real.exp (-lam * discountG σ (θ ⟨1, hr⟩)) := by
        simpa [show (⟨0, by omega⟩ : Fin (n + 2)) = 0 from Fin.ext rfl, h0] using hs
      rw [hs']; congr 1; rw [Fin.sum_univ_two]; simp [h0]
    | succ q ih =>
      intro hr
      have hs1 := controlState_alternatingPolicy_step (σ := σ) (lam := lam) hθ h0 h1 hinit
        ⟨2 * (q + 1), by omega⟩
      have hidx_eq : (⟨2 * (q + 1), by omega⟩ : Fin (n + 2)) = ⟨2 * q + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hs1' : controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * (q + 1) + 1, hr⟩) =
          controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * q + 2, by omega⟩) *
            Real.exp (-lam * (discountG σ (θ ⟨2 * (q + 1) + 1, hr⟩) -
              discountG σ (θ ⟨2 * q + 2, by omega⟩))) := by
        have h0' : controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * (q + 1) + 1, hr⟩) =
            controlState σ lam (alternatingPolicy n θ 1) (θ ⟨2 * (q + 1), by omega⟩) *
              Real.exp (-lam * (discountG σ (θ ⟨2 * (q + 1) + 1, hr⟩) -
                discountG σ (θ ⟨2 * (q + 1), by omega⟩))) := by
          simpa [show (2 * (q + 1)) % 2 = 0 by omega] using hs1
        rwa [hidx_eq] at h0'
      rw [hs1', hstep_odd q (by omega), ih (by omega), ← Real.exp_add]; congr 1
      have hstep := alt_sum_step2 (fun j : Fin (n + 2) ↦ discountG σ (θ j))
        (M := 2 * q + 2) (L := 2 * (q + 1) + 2) (p := 0) (by omega) (by omega) (by omega)
      simp only [add_zero] at hstep
      rw [hstep, show (⟨2 * q + 2 + 1, by omega⟩ : Fin (n + 2)) = ⟨2 * (q + 1) + 1, hr⟩ from
        Fin.ext (by dsimp; omega)]; ring
  exact ⟨by rw [hexp m hm, Real.log_exp], hexp m hm, hstep_odd m⟩

/-- Monotonicity of `kappaSeq` (`lines 530–531, 2131–2137, 2294–2295`): $\bar\kappa_j$ is weakly
decreasing and strictly decreases across every sparing subinterval where $\pi = 1$. -/
theorem kappaSeq_antitone {σ lam κ : ℝ} (hσ : 0 < σ) (hlam : 0 < lam) (hκ : 0 < κ)
    {n : ℕ} {θ : Fin (n + 2) → ℝ} (hθ : StrictMono θ) (h0 : θ 0 = 0)
    (h1 : θ (Fin.last (n + 1)) = 1) {initVal : ℝ} (hinit : initVal ∈ Icc (0 : ℝ) 1) :
    Antitone (kappaSeq σ lam κ n θ initVal) ∧
      ∀ i : Fin (n + 1), (if i.val % 2 = 0 then initVal else 1 - initVal) = 1 →
        kappaSeq σ lam κ n θ initVal i.succ < kappaSeq σ lam κ n θ initVal i.castSucc := by
  obtain ⟨hrng, hint, -⟩ :=
    (isAdmissibleControl_iff).1 (isAdmissibleControl_alternatingPolicy hθ h0 h1 hinit)
  have hanti := antitoneOn_controlState hσ.le hlam.le hint (fun u hu ↦ (hrng u hu).1)
  have hmem : ∀ j : Fin (n + 2), θ j ∈ Icc (0 : ℝ) 1 := fun j ↦
    ⟨h0 ▸ hθ.monotone (Fin.zero_le j), h1 ▸ hθ.monotone (Fin.le_last j)⟩
  refine ⟨fun a b hab ↦ mul_le_mul_of_nonneg_left
    (hanti (hmem a) (hmem b) (hθ.monotone hab)) hκ.le, fun i hval ↦ ?_⟩
  rw [kappaSeq_def, kappaSeq_def, controlState_alternatingPolicy_step hθ h0 h1 hinit i,
    hval, mul_one]
  have hg := strictMonoOn_discountG_Iic hσ (hmem i.castSucc).2 (hmem i.succ).2
    (hθ (Fin.castSucc_lt_succ (i := i)))
  have hexp_lt : Real.exp (-lam * (discountG σ (θ i.succ) - discountG σ (θ i.castSucc))) < 1 :=
    Real.exp_lt_one_iff.2 (by nlinarith)
  nlinarith [mul_pos hκ (controlState_pos σ lam (alternatingPolicy n θ initVal) (θ i.castSucc))]

/-! ### Reduced objective for alternating policies (constant and piecewise-constant $\kappa$) -/

private lemma intervalIntegrable_congr_Ioo_continuous {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ContinuousOn g (Icc a b)) (h : ∀ t ∈ Ioo a b, f t = g t) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  dsimp only [IntegrableOn]
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    ((hg.intervalIntegrable_of_Icc hab).1).mono_set Ioo_subset_Ioc_self
  exact hg_int.congr_fun (fun t ht ↦ (h t ht).symm) measurableSet_Ioo

/-- Exact interval-sum evaluation of `objective2` for an alternating $n$-switch policy with
piecewise-constant $\kappa_t = \kappa_j$ on each subinterval $(\theta_j, \theta_{j+1})$
(`lines 2175–2185, 2366–2406`). -/
theorem objective2_alternatingPolicy_piecewiseKappa_eq_sum {β σ lam : ℝ} {κ : ℝ → ℝ}
    {n : ℕ} {θ : Fin (n + 2) → ℝ} {κVal : Fin (n + 1) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    (hκ_pw : ∀ j : Fin (n + 1), ∀ t ∈ Ioo (θ j.castSucc) (θ j.succ), κ t = κVal j)
    {initVal : ℝ} (hinit : initVal = 0 ∨ initVal = 1) :
    objective2 (fun _ ↦ β) κ σ lam (alternatingPolicy n θ initVal) =
      ∑ j : Fin (n + 1),
        (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
          ((∫ t in θ j.castSucc..θ j.succ, sparingState σ lam t) -
            κVal j * controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
              (θ j.succ - θ j.castSucc)) := by
  have hinit_mem : initVal ∈ Icc (0 : ℝ) 1 := by rcases hinit with rfl | rfl <;> norm_num
  have hcont_sp := continuous_sparingState σ lam
  have hcell_int : ∀ j : Fin (n + 1), IntervalIntegrable
      (objIntegrand2 (fun _ ↦ β) κ σ lam (alternatingPolicy n θ initVal))
      volume (θ j.castSucc) (θ j.succ) := fun j ↦ by
    have hle : θ j.castSucc ≤ θ j.succ := (hθ (Fin.castSucc_lt_succ (i := j))).le
    have hcj : (if j.val % 2 = 0 then initVal else 1 - initVal) = 0 ∨
        (if j.val % 2 = 0 then initVal else 1 - initVal) = 1 := by
      split_ifs <;> rcases hinit with rfl | rfl <;> norm_num
    refine intervalIntegrable_congr_Ioo_continuous hle
      (g := fun t ↦ (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
        (sparingState σ lam t -
          κVal j * controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc)))
      (continuousOn_const.mul (hcont_sp.continuousOn.sub continuousOn_const)) fun t ht ↦ ?_
    rw [objIntegrand2_def, alternatingPolicy_apply_of_mem_Ioo hθ initVal ht, hκ_pw j t ht]
    rcases hcj with hcj0 | hcj1
    · have hst := controlState_alternatingPolicy_mem_Icc (σ := σ) (lam := lam) hθ h0 h1 hinit_mem
        j (Ioo_subset_Icc_self ht)
      rw [hcj0] at hst; simp [hcj0, hst]
    · simp [hcj1]
  rw [objective2_def,
    show ∫ t in (0 : ℝ)..1,
        objIntegrand2 (fun _ ↦ β) κ σ lam (alternatingPolicy n θ initVal) t =
      ∫ t in θ 0..θ ⟨n + 1, by omega⟩,
        objIntegrand2 (fun _ ↦ β) κ σ lam (alternatingPolicy n θ initVal) t by
      rw [h0, show (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) from rfl, h1],
    intervalIntegral_eq_sum_fin hcell_int (n + 1) (by omega),
    show Finset.univ.filter (fun j : Fin (n + 1) ↦ j.val < n + 1) = Finset.univ by
      ext j; simp [Nat.le_of_lt_succ j.isLt]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : θ j.castSucc ≤ θ j.succ := (hθ (Fin.castSucc_lt_succ (i := j))).le
  have hcj_bin : (if j.val % 2 = 0 then initVal else 1 - initVal) = 0 ∨
      (if j.val % 2 = 0 then initVal else 1 - initVal) = 1 := by
    split_ifs <;> rcases hinit with rfl | rfl <;> norm_num
  rcases hcj_bin with hcj0 | hcj1
  · have hcongr := integral_Ioo_congr_of_le hle
        (f := objIntegrand2 (fun _ ↦ β) κ σ lam (alternatingPolicy n θ initVal))
        (g := fun t ↦ β * (sparingState σ lam t -
          κVal j * controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc)))
        fun t ht ↦ by
      rw [objIntegrand2_def, alternatingPolicy_apply_of_mem_Ioo hθ initVal ht, hκ_pw j t ht, hcj0]
      have hst := controlState_alternatingPolicy_mem_Icc (σ := σ) (lam := lam) hθ h0 h1 hinit_mem
        j (Ioo_subset_Icc_self ht)
      rw [hcj0] at hst; simp [hst]
    rw [hcongr, hcj0, sub_zero, one_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (hcont_sp.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  · have hzero : ∫ t in θ j.castSucc..θ j.succ,
        objIntegrand2 (fun _ ↦ β) κ σ lam (alternatingPolicy n θ initVal) t = 0 := by
      rw [intervalIntegral.integral_of_le hle, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
      rw [objIntegrand2_def, alternatingPolicy_apply_of_mem_Ioo hθ initVal ht, hcj1]; ring
    rw [hzero, hcj1]; ring

/-- Specialization of `objective2_alternatingPolicy_piecewiseKappa_eq_sum` to constant $\kappa$. -/
theorem objective2_alternatingPolicy_eq_sum {β κ σ lam : ℝ} {n : ℕ} {θ : Fin (n + 2) → ℝ}
    (hθ : StrictMono θ) (h0 : θ 0 = 0) (h1 : θ (Fin.last (n + 1)) = 1)
    {initVal : ℝ} (hinit : initVal = 0 ∨ initVal = 1) :
    objective2 (fun _ ↦ β) (fun _ ↦ κ) σ lam (alternatingPolicy n θ initVal) =
      ∑ j : Fin (n + 1),
        (1 - (if j.val % 2 = 0 then initVal else 1 - initVal)) * β *
          ((∫ t in θ j.castSucc..θ j.succ, sparingState σ lam t) -
            κ * controlState σ lam (alternatingPolicy n θ initVal) (θ j.castSucc) *
              (θ j.succ - θ j.castSucc)) :=
  objective2_alternatingPolicy_piecewiseKappa_eq_sum hθ h0 h1 (fun _ _ _ ↦ rfl) hinit

/-- **First mean-value certainty-equivalent $\kappa$** (`lines 1014–1020`): on any inter-switching
interval $[a, b]$ ($a \le b$), for continuous $\kappa$ and continuous nonnegative $w$ on $[a, b]$,
there exists an intermediate point $c \in [a, b]$ whose constant $\kappa(c)$ yields the same
weighted integral $\int_a^b \kappa(t) w(t)\,dt = \kappa(c) \int_a^b w(t)\,dt$. -/
theorem certaintyEquivalent_kappa_exists {κ w : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hκ : ContinuousOn κ (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hw_nn : ∀ t ∈ Icc a b, 0 ≤ w t) :
    ∃ c ∈ Icc a b, ∫ t in a..b, κ t * w t = κ c * ∫ t in a..b, w t := by
  have hne : (Icc a b).Nonempty := nonempty_Icc.2 hab
  obtain ⟨tMin, htMin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hκ
  obtain ⟨tMax, htMax, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hκ
  have hw_int : IntervalIntegrable w volume a b := hw.intervalIntegrable_of_Icc hab
  have hκw_int : IntervalIntegrable (fun t ↦ κ t * w t) volume a b :=
    (hκ.mul hw).intervalIntegrable_of_Icc hab
  have hI_nn : 0 ≤ ∫ t in a..b, w t := intervalIntegral.integral_nonneg hab hw_nn
  have hlo : κ tMin * ∫ t in a..b, w t ≤ ∫ t in a..b, κ t * w t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab (hw_int.const_mul (κ tMin)) hκw_int fun t ht ↦
      mul_le_mul_of_nonneg_right (hmin ht) (hw_nn t ht)
  have hhi : ∫ t in a..b, κ t * w t ≤ κ tMax * ∫ t in a..b, w t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hab hκw_int (hw_int.const_mul (κ tMax)) fun t ht ↦
      mul_le_mul_of_nonneg_right (hmax ht) (hw_nn t ht)
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · rw [← hI0, mul_zero] at hlo hhi
    exact ⟨a, left_mem_Icc.2 hab, by rw [← hI0, mul_zero]; linarith⟩
  · have hmem_uIcc : (∫ t in a..b, κ t * w t) / (∫ t in a..b, w t) ∈
        uIcc (κ tMin) (κ tMax) := by
      have hk_le : κ tMin ≤ κ tMax := hmin htMax
      rw [uIcc_of_le hk_le]
      exact ⟨(le_div_iff₀ hI_pos).2 hlo, (div_le_iff₀ hI_pos).2 hhi⟩
    have hu_sub : uIcc tMin tMax ⊆ Icc a b := uIcc_subset_Icc htMin htMax
    obtain ⟨c, hc_u, hc_eq⟩ := intermediate_value_uIcc (hκ.mono hu_sub) hmem_uIcc
    exact ⟨c, hu_sub hc_u, by rw [hc_eq, div_mul_cancel₀ _ hI_pos.ne']⟩

end Papers.arxiv_2210_11315
