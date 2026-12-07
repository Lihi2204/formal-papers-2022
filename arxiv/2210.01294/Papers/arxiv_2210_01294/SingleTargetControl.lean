module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01294.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Target Optimal Control Characterization

Formalizes the bang-track-bang control modification and single-target cost improvement lemma
(Lemma 1, Eq. (5)) of `arXiv:2210.01294v1`.

## Main declarations
- `Papers.arxiv_2210_01294.singleTargetBangTrackBangControl`: bang-track-bang modification of
  agent `j`'s control on `(t₁, t₂)` relative to target `i` and switching times `tCheck ≤ tHat`.
- `Papers.arxiv_2210_01294.singleTargetBangTrackBangControl_mem_admissibleControl`: admissibility
  of the modified control when `t₁ ≤ tCheck ≤ tHat ≤ t₂` and `|dϑ_i| ≤ 1`.
- `Papers.arxiv_2210_01294.singleTargetSwitchingTimes`: explicit construction of `tCheck, tHat`
  from the earliest target-arrival time `t̃₁` and latest target-departure time `t̃₂`.
- `Papers.arxiv_2210_01294.lem_optimal_control`: cost non-increase `J(u') ≤ J(u)` whenever
  agent `j` senses at most target `i` on `(t₁, t₂)`.

## Source correspondence
- Lemma 1 (`sections/optimal_control_characterization.tex:14-25`), Eq. (5)
  (`sections/optimal_control_characterization.tex:16-23`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set

/-- Bang-track-bang modification of agent `j`'s velocity control on `(t₁, t₂)` with switching
times `tCheck` and `tHat` relative to target `i` (Eq. (5)). -/
noncomputable def singleTargetBangTrackBangControl {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    (t₁ t₂ tCheck tHat : ℝ) : Fin N → ℝ → ℝ :=
  fun j' t ↦
    if j' ≠ j then
      u j' t
    else if t ∉ Ioo t₁ t₂ then
      u j t
    else if t ∈ Ioo t₁ tCheck then
      Real.sign (ϑ i t₁ - agentTraj s₀ u j t₁)
    else if t ∈ Icc tCheck tHat ∩ Ioo t₁ t₂ then
      dϑ i t
    else
      Real.sign (agentTraj s₀ u j t₂ - ϑ i t₂)

lemma singleTargetBangTrackBangControl_of_ne {N M : ℕ} (u : Fin N → ℝ → ℝ) {j j' : Fin N}
    (hj : j' ≠ j) (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    (t₁ t₂ tCheck tHat : ℝ) :
    singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j' = u j' := by
  ext t
  simp [singleTargetBangTrackBangControl, hj]

lemma singleTargetBangTrackBangControl_of_not_mem_Ioo {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    (t₁ t₂ tCheck tHat t : ℝ) (ht : t ∉ Ioo t₁ t₂) :
    singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j t = u j t := by
  simp [singleTargetBangTrackBangControl, ht]

lemma singleTargetBangTrackBangControl_of_mem_Ioo_left {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    {t₁ t₂ tCheck tHat t : ℝ} (hHat₂ : tHat ≤ t₂) (hCheckHat : tCheck ≤ tHat)
    (ht : t ∈ Ioo t₁ tCheck) :
    singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j t =
      Real.sign (ϑ i t₁ - agentTraj s₀ u j t₁) := by
  have ht₁₂ : t ∈ Ioo t₁ t₂ := ⟨ht.1, lt_of_lt_of_le ht.2 (le_trans hCheckHat hHat₂)⟩
  simp [singleTargetBangTrackBangControl, ht₁₂, ht]

lemma singleTargetBangTrackBangControl_of_mem_Icc_mid {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    {t₁ t₂ tCheck tHat t : ℝ} (ht : t ∈ Icc tCheck tHat ∩ Ioo t₁ t₂) :
    singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j t = dϑ i t := by
  have hnot_left : t ∉ Ioo t₁ tCheck := fun h ↦ not_lt_of_ge ht.1.1 h.2
  simp [singleTargetBangTrackBangControl, ht.2, hnot_left, ht.1]

lemma singleTargetBangTrackBangControl_of_mem_Ioo_right {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ)
    {t₁ t₂ tCheck tHat t : ℝ} (h₁Check : t₁ ≤ tCheck) (hCheckHat : tCheck ≤ tHat)
    (ht : t ∈ Ioo tHat t₂) :
    singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j t =
      Real.sign (agentTraj s₀ u j t₂ - ϑ i t₂) := by
  have ht₁₂ : t ∈ Ioo t₁ t₂ := ⟨lt_of_le_of_lt (le_trans h₁Check hCheckHat) ht.1, ht.2⟩
  have hnot_left : t ∉ Ioo t₁ tCheck := fun h ↦ not_lt_of_gt (lt_of_le_of_lt hCheckHat ht.1) h.2
  have hnot_mid : t ∉ Icc tCheck tHat ∩ Ioo t₁ t₂ := fun h ↦ not_le_of_gt ht.1 h.1.2
  simp [singleTargetBangTrackBangControl, ht₁₂, hnot_left, hnot_mid]

private lemma real_sign_mem_Icc (x : ℝ) : Real.sign x ∈ Icc (-1 : ℝ) 1 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; norm_num
  · rw [Real.sign_zero]; norm_num
  · rw [Real.sign_of_pos hx]; norm_num

private lemma sign_eq_one_iff {x : ℝ} : Real.sign x = 1 ↔ 0 < x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; constructor <;> intro h <;> linarith
  · rw [Real.sign_zero]; constructor <;> intro h <;> linarith
  · rw [Real.sign_of_pos hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩

private lemma sign_eq_neg_one_iff {x : ℝ} : Real.sign x = -1 ↔ x < 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg hx]; exact ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
  · rw [Real.sign_zero]; constructor <;> intro h <;> linarith
  · rw [Real.sign_of_pos hx]; constructor <;> intro h <;> linarith

/-- Admissibility of `singleTargetBangTrackBangControl` for ordered switching times
`t₁ ≤ tCheck ≤ tHat ≤ t₂` when `|dϑ_i| ≤ 1` on `[0, T]`. -/
theorem singleTargetBangTrackBangControl_mem_admissibleControl {N M : ℕ} {T : ℝ}
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {i : Fin M} {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, |dϑ i t| ≤ 1)
    (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ) {t₁ t₂ tCheck tHat : ℝ} :
    singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j ∈
      AdmissibleControl T := by
  refine ⟨?_, ?_⟩
  · have hfn : singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat j =
        fun t ↦ if t ∉ Ioo t₁ t₂ then u j t
          else if t ∈ Ioo t₁ tCheck then Real.sign (ϑ i t₁ - agentTraj s₀ u j t₁)
          else if t ∈ Icc tCheck tHat ∩ Ioo t₁ t₂ then dϑ i t
          else Real.sign (agentTraj s₀ u j t₂ - ϑ i t₂) := by
      ext t; simp [singleTargetBangTrackBangControl]
    rw [hfn]
    exact Measurable.ite measurableSet_Ioo.compl hu.1
      (Measurable.ite measurableSet_Ioo measurable_const
        (Measurable.ite (measurableSet_Icc.inter measurableSet_Ioo) hdϑ_meas measurable_const))
  · intro t ht
    by_cases h1 : t ∉ Ioo t₁ t₂
    · rw [singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _ h1]
      exact hu.2 t ht
    · by_cases h2 : t ∈ Ioo t₁ tCheck
      · simp only [singleTargetBangTrackBangControl, ne_eq, not_true_eq_false, ↓reduceIte, h1, h2]
        exact real_sign_mem_Icc _
      · by_cases h3 : t ∈ Icc tCheck tHat ∩ Ioo t₁ t₂
        · rw [singleTargetBangTrackBangControl_of_mem_Icc_mid _ _ _ _ _ _ h3]
          exact abs_le.1 (hdϑ_bnd t ht)
        · simp only [singleTargetBangTrackBangControl, ne_eq, not_true_eq_false, ↓reduceIte,
            h1, h2, h3]
          exact real_sign_mem_Icc _

private noncomputable def targetArrivalSet {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ) (t₁ t₂ : ℝ) : Set ℝ :=
  { t ∈ Icc t₁ t₂ |
    agentTraj s₀ u j t₁ + Real.sign (ϑ i t₁ - agentTraj s₀ u j t₁) * (t - t₁) = ϑ i t }

private noncomputable def targetDepartureSet {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ) (t₁ t₂ : ℝ) : Set ℝ :=
  { t ∈ Icc t₁ t₂ |
    ϑ i t + Real.sign (agentTraj s₀ u j t₂ - ϑ i t₂) * (t₂ - t) = agentTraj s₀ u j t₂ }

private noncomputable def hasTrackingSwitch {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ) (t₁ t₂ : ℝ) : Prop :=
  (targetArrivalSet u j i ϑ s₀ t₁ t₂).Nonempty ∧
    (targetDepartureSet u j i ϑ s₀ t₁ t₂).Nonempty ∧
    sInf (targetArrivalSet u j i ϑ s₀ t₁ t₂) ≤ sSup (targetDepartureSet u j i ϑ s₀ t₁ t₂)

/-- Explicit switching times `(tCheck, tHat)` in `[t₁, t₂]` for Lemma 1: earliest arrival time
and latest departure time when tracking occurs, or the bang-bang midpoint `tCheck = tHat`
when the target is not reached. -/
noncomputable def singleTargetSwitchingTimes {N M : ℕ} (u : Fin N → ℝ → ℝ) (j : Fin N)
    (i : Fin M) (ϑ : Fin M → ℝ → ℝ) (s₀ : Fin N → ℝ) (t₁ t₂ : ℝ) : ℝ × ℝ :=
  let _ := Classical.propDecidable
  let s₁ := agentTraj s₀ u j t₁
  let s₂ := agentTraj s₀ u j t₂
  let γ₁ := Real.sign (ϑ i t₁ - s₁)
  if hasTrackingSwitch u j i ϑ s₀ t₁ t₂ then
    (sInf (targetArrivalSet u j i ϑ s₀ t₁ t₂), sSup (targetDepartureSet u j i ϑ s₀ t₁ t₂))
  else
    let tMid := (γ₁ * (s₂ - s₁) + (t₁ + t₂)) / 2
    (tMid, tMid)

private lemma target_continuous {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) :
    Continuous (ϑ i) :=
  continuous_iff_continuousAt.2 fun t ↦ (hSA.target_hasDerivAt i t).continuousAt

private lemma target_intervalIntegrable {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) {i : Fin M}
    (hdϑ : Measurable (dϑ i)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    IntervalIntegrable (dϑ i) volume a b := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
    hdϑ.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  rw [Real.norm_eq_abs]
  exact hSA.target_vel_bound t (uIcc_subset_Icc ha hb (uIoc_subset_uIcc ht)) i

private lemma target_sub_eq_integral {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) {i : Fin M}
    (hdϑ : Measurable (dϑ i)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    ϑ i b - ϑ i a = ∫ σ in a..b, dϑ i σ :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hSA.target_hasDerivAt i x)
    (target_intervalIntegrable hSA hdϑ ha hb)).symm

private lemma target_abs_sub_le {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    |ϑ i b - ϑ i a| ≤ |b - a| := by
  have hbnd : ∀ x ∈ uIcc a b, ‖dϑ i x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hSA.target_vel_bound x (uIcc_subset_Icc ha hb hx) i
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hSA.target_hasDerivAt i x).hasDerivWithinAt) hbnd left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

private lemma agentTraj_eq_start_at_left {N M : ℕ} (s₀ : Fin N → ℝ) (u : Fin N → ℝ → ℝ)
    (j : Fin N) (i : Fin M) (dϑ : Fin M → ℝ → ℝ) (ϑ : Fin M → ℝ → ℝ)
    {t₁ t₂ tCheck tHat : ℝ} (ht₁0 : 0 ≤ t₁) :
    agentTraj s₀ (singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat) j t₁ =
      agentTraj s₀ u j t₁ := by
  rw [agentTraj_def, agentTraj_def]
  congr 1
  refine intervalIntegral.integral_congr fun σ hσ ↦ ?_
  rw [uIcc_of_le ht₁0] at hσ
  exact singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _
    fun hmem ↦ not_lt_of_ge hσ.2 hmem.1

private lemma agentTraj_eq_of_const_on_Ioo {N : ℕ} {T : ℝ} (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : a ≤ b) {c : ℝ}
    (hc : ∀ σ ∈ Ioo a b, u j σ = c) :
    agentTraj s₀ u j b = agentTraj s₀ u j a + c * (b - a) := by
  have hsub := agentTraj_sub s₀ hu ha hb
  have hint : ∫ σ in a..b, u j σ = ∫ σ in a..b, c := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_iff.2 (by simp : volume {σ : ℝ | ¬σ ≠ b} = 0)] with σ hσb hσ
    exact hc σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hσb⟩
  rw [hint, intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hsub
  linarith

private lemma agentTraj_eq_target_on_Icc {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {i : Fin M} (hdϑ : Measurable (dϑ i)) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : a ≤ b)
    (hstart : agentTraj s₀ u j a = ϑ i a) (htrack : ∀ σ ∈ Ioo a b, u j σ = dϑ i σ) :
    agentTraj s₀ u j b = ϑ i b := by
  have hsub := agentTraj_sub s₀ hu ha hb
  have hint : ∫ σ in a..b, u j σ = ∫ σ in a..b, dϑ i σ := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [uIoc_of_le hab]
    filter_upwards [ae_iff.2 (by simp : volume {σ : ℝ | ¬σ ≠ b} = 0)] with σ hσb hσ
    exact htrack σ ⟨hσ.1, lt_of_le_of_ne hσ.2 hσb⟩
  rw [hint, ← target_sub_eq_integral hSA hdϑ ha hb] at hsub
  linarith

private lemma abs_sub_le_of_le_le_target {y x₁ x₂ : ℝ} (h1 : x₁ ≤ x₂) (h2 : x₂ ≤ y) :
    |y - x₂| ≤ |y - x₁| := by
  rw [abs_of_nonneg (sub_nonneg.2 h2), abs_of_nonneg (sub_nonneg.2 (le_trans h1 h2))]
  linarith

private lemma abs_sub_le_of_target_le_le {y x₁ x₂ : ℝ} (h1 : y ≤ x₂) (h2 : x₂ ≤ x₁) :
    |y - x₂| ≤ |y - x₁| := by
  rw [abs_of_nonpos (sub_nonpos.2 h1), abs_of_nonpos (sub_nonpos.2 (le_trans h1 h2))]
  linarith

private lemma exists_root_Icc (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b))
    (hsign : (f a ≤ 0 ∧ 0 ≤ f b) ∨ (0 ≤ f a ∧ f b ≤ 0)) :
    ∃ c ∈ Icc a b, f c = 0 := by
  rcases hsign with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact intermediate_value_Icc hab hf ⟨ha, hb⟩
  · exact intermediate_value_Icc' hab hf ⟨hb, ha⟩

private lemma arrivalFun_continuous {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) (s₁ γ₁ t₁ : ℝ) :
    Continuous (fun x : ℝ ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) :=
  (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))).sub
    (target_continuous hSA i)

private lemma departureFun_continuous {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) (s₂ γ₂ t₂ : ℝ) :
    Continuous (fun x : ℝ ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) :=
  ((target_continuous hSA i).add
    (continuous_const.mul (continuous_const.sub continuous_id))).sub continuous_const

private lemma isCompact_arrivalSet {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    (u : Fin N → ℝ → ℝ) (j : Fin N) (i : Fin M) (t₁ t₂ : ℝ) :
    IsCompact (targetArrivalSet u j i ϑ s₀ t₁ t₂) := by
  have hclosed : IsClosed { t : ℝ |
      agentTraj s₀ u j t₁ + Real.sign (ϑ i t₁ - agentTraj s₀ u j t₁) * (t - t₁) = ϑ i t } :=
    isClosed_eq (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
      (target_continuous hSA i)
  exact isCompact_Icc.inter_right hclosed

private lemma isCompact_departureSet {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    (u : Fin N → ℝ → ℝ) (j : Fin N) (i : Fin M) (t₁ t₂ : ℝ) :
    IsCompact (targetDepartureSet u j i ϑ s₀ t₁ t₂) := by
  have hclosed : IsClosed { t : ℝ |
      ϑ i t + Real.sign (agentTraj s₀ u j t₂ - ϑ i t₂) * (t₂ - t) = agentTraj s₀ u j t₂ } :=
    isClosed_eq ((target_continuous hSA i).add
      (continuous_const.mul (continuous_const.sub continuous_id))) continuous_const
  exact isCompact_Icc.inter_right hclosed

private lemma case1_trajectory_props {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {i : Fin M} (hdϑ : Measurable (dϑ i)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hcase : hasTrackingSwitch u j i ϑ s₀ t₁ t₂) :
    let sw := singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂
    let u' := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ sw.1 sw.2
    sw.1 ∈ Icc t₁ t₂ ∧ sw.2 ∈ Icc t₁ t₂ ∧ sw.1 ≤ sw.2 ∧
      agentTraj s₀ u' j t₂ = agentTraj s₀ u j t₂ ∧
      ∀ t ∈ Ioo t₁ t₂, |ϑ i t - agentTraj s₀ u' j t| ≤ |ϑ i t - agentTraj s₀ u j t| := by
  dsimp only
  set s₁ := agentTraj s₀ u j t₁
  set s₂ := agentTraj s₀ u j t₂
  set γ₁ := Real.sign (ϑ i t₁ - s₁)
  set γ₂ := Real.sign (s₂ - ϑ i t₂)
  set S₁ := targetArrivalSet u j i ϑ s₀ t₁ t₂
  set S₂ := targetDepartureSet u j i ϑ s₀ t₁ t₂
  set tArr := sInf S₁
  set tDep := sSup S₂
  have hsw : singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂ = (tArr, tDep) := by
    dsimp only [singleTargetSwitchingTimes]
    split_ifs
    rfl
  rw [hsw]
  dsimp only
  set u' := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tArr tDep
  have htArr_mem : tArr ∈ S₁ := (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).sInf_mem hcase.1
  have htDep_mem : tDep ∈ S₂ := (isCompact_departureSet hSA s₀ u j i t₁ t₂).sSup_mem hcase.2.1
  have htArrDep : tArr ≤ tDep := hcase.2.2
  have hu' : u' j ∈ AdmissibleControl T :=
    singleTargetBangTrackBangControl_mem_admissibleControl hu hdϑ
      (fun t ht ↦ hSA.target_vel_bound t ht i) ϑ s₀
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁0, le_trans ht₁₂ ht₂T⟩
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁0 ht₁₂, ht₂T⟩
  have htArr_Icc : tArr ∈ Icc (0 : ℝ) T :=
    ⟨le_trans ht₁0 htArr_mem.1.1, le_trans htArr_mem.1.2 ht₂T⟩
  have htDep_Icc : tDep ∈ Icc (0 : ℝ) T :=
    ⟨le_trans ht₁0 htDep_mem.1.1, le_trans htDep_mem.1.2 ht₂T⟩
  have hu't₁ : agentTraj s₀ u' j t₁ = s₁ := agentTraj_eq_start_at_left s₀ u j i dϑ ϑ ht₁0
  have hphase1 : ∀ t ∈ Icc t₁ tArr, agentTraj s₀ u' j t = s₁ + γ₁ * (t - t₁) := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T :=
      ⟨le_trans ht₁0 ht.1, le_trans (le_trans ht.2 htArr_mem.1.2) ht₂T⟩
    rw [agentTraj_eq_of_const_on_Ioo s₀ hu' ht₁_Icc ht_Icc ht.1 (c := γ₁), hu't₁]
    exact fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Ioo_left _ _ _ _ _ _
      (t := σ) htDep_mem.1.2 htArrDep ⟨hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩
  have hu'tArr : agentTraj s₀ u' j tArr = ϑ i tArr := by
    rw [hphase1 tArr (right_mem_Icc.2 htArr_mem.1.1)]; exact htArr_mem.2
  have hphase2 : ∀ t ∈ Icc tArr tDep, agentTraj s₀ u' j t = ϑ i t := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T :=
      ⟨le_trans htArr_Icc.1 ht.1, le_trans (le_trans ht.2 htDep_mem.1.2) ht₂T⟩
    refine agentTraj_eq_target_on_Icc hSA s₀ hu' hdϑ htArr_Icc ht_Icc ht.1 hu'tArr fun σ hσ ↦ ?_
    refine singleTargetBangTrackBangControl_of_mem_Icc_mid _ _ _ _ _ _
      ⟨⟨hσ.1.le, le_trans hσ.2.le ht.2⟩, ?_⟩
    exact ⟨lt_of_le_of_lt htArr_mem.1.1 hσ.1,
      lt_of_lt_of_le (lt_of_lt_of_le hσ.2 ht.2) htDep_mem.1.2⟩
  have hu'tDep : agentTraj s₀ u' j tDep = ϑ i tDep := hphase2 tDep (right_mem_Icc.2 htArrDep)
  have hphase3 : ∀ t ∈ Icc tDep t₂, agentTraj s₀ u' j t = ϑ i tDep + γ₂ * (t - tDep) := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨le_trans htDep_Icc.1 ht.1, le_trans ht.2 ht₂T⟩
    rw [agentTraj_eq_of_const_on_Ioo s₀ hu' htDep_Icc ht_Icc ht.1 (c := γ₂), hu'tDep]
    exact fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Ioo_right _ _ _ _ _ _
      (t := σ) htArr_mem.1.1 htArrDep ⟨hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩
  refine ⟨htArr_mem.1, htDep_mem.1, htArrDep, ?_, ?_⟩
  · rw [hphase3 t₂ (right_mem_Icc.2 htDep_mem.1.2)]; exact htDep_mem.2
  · intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁0 ht.1.le, le_trans ht.2.le ht₂T⟩
    by_cases hlt1 : t < tArr
    · rw [hphase1 t ⟨ht.1.le, hlt1.le⟩]
      have hγ₁_ne : γ₁ ≠ 0 := by
        intro h0
        have h1 : t₁ ∈ S₁ := ⟨left_mem_Icc.2 ht₁₂, by
          have : ϑ i t₁ - s₁ = 0 := Real.sign_eq_zero_iff.1 h0; linarith⟩
        exact not_lt_of_ge (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow h1)
          (lt_trans ht.1 hlt1)
      have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht₁_Icc ht_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hstep_u
      rcases lt_trichotomy (ϑ i t₁ - s₁) 0 with hneg | hzero | hpos
      · have hγ₁ : γ₁ = -1 := Real.sign_of_neg hneg
        have hgt : ϑ i t ≤ s₁ + γ₁ * (t - t₁) := by
          by_contra hlt
          push Not at hlt
          obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) ht.1.le
            (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
            (Or.inr ⟨by rw [hγ₁]; linarith, by linarith⟩)
          have hcS₁ : c ∈ S₁ := ⟨⟨hc.1, le_trans hc.2 ht.2.le⟩, sub_eq_zero.1 hfc⟩
          exact not_lt_of_ge
            (le_trans (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hcS₁) hc.2) hlt1
        exact abs_sub_le_of_target_le_le hgt (by rw [hγ₁] at hgt ⊢; linarith [hstep_u.1])
      · exact absurd (Real.sign_eq_zero_iff.2 hzero) hγ₁_ne
      · have hγ₁ : γ₁ = 1 := Real.sign_of_pos hpos
        have hlt : s₁ + γ₁ * (t - t₁) ≤ ϑ i t := by
          by_contra hgt
          push Not at hgt
          obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) ht.1.le
            (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
            (Or.inl ⟨by rw [hγ₁]; linarith, by linarith⟩)
          have hcS₁ : c ∈ S₁ := ⟨⟨hc.1, le_trans hc.2 ht.2.le⟩, sub_eq_zero.1 hfc⟩
          exact not_lt_of_ge
            (le_trans (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hcS₁) hc.2) hlt1
        exact abs_sub_le_of_le_le_target (by rw [hγ₁] at hlt ⊢; linarith [hstep_u.2]) hlt
    · push Not at hlt1
      by_cases hle2 : t ≤ tDep
      · rw [hphase2 t ⟨hlt1, hle2⟩, sub_self, abs_zero]; exact abs_nonneg _
      · push Not at hle2
        rw [hphase3 t ⟨hle2.le, ht.2.le⟩]
        have hγ₂_ne : γ₂ ≠ 0 := by
          intro h0
          have h2 : t₂ ∈ S₂ := ⟨right_mem_Icc.2 ht₁₂, by
            have : s₂ - ϑ i t₂ = 0 := Real.sign_eq_zero_iff.1 h0; linarith⟩
          exact not_lt_of_ge (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove h2)
            (lt_trans hle2 ht.2)
        have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht_Icc ht₂_Icc)
        rw [abs_of_nonneg (sub_nonneg.2 ht.2.le)] at hstep_u
        have htraj_eq : ϑ i tDep + γ₂ * (t - tDep) = s₂ - γ₂ * (t₂ - t) := by
          have := htDep_mem.2; linarith
        rw [htraj_eq]
        rcases lt_trichotomy (s₂ - ϑ i t₂) 0 with hneg | hzero | hpos
        · have hγ₂ : γ₂ = -1 := Real.sign_of_neg hneg
          have hlt : s₂ - γ₂ * (t₂ - t) ≤ ϑ i t := by
            by_contra hgt
            push Not at hgt
            obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) ht.2.le
              (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
              (Or.inl ⟨by rw [hγ₂] at hgt ⊢; linarith, by simp [s₂]; linarith⟩)
            have hcS₂ : c ∈ S₂ := ⟨⟨le_trans ht.1.le hc.1, hc.2⟩, sub_eq_zero.1 hfc⟩
            exact not_lt_of_ge
              (le_trans hc.1
                (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove hcS₂)) hle2
          exact abs_sub_le_of_le_le_target (by rw [hγ₂] at hlt ⊢; linarith [hstep_u.2]) hlt
        · exact absurd (Real.sign_eq_zero_iff.2 hzero) hγ₂_ne
        · have hγ₂ : γ₂ = 1 := Real.sign_of_pos hpos
          have hgt : ϑ i t ≤ s₂ - γ₂ * (t₂ - t) := by
            by_contra hlt
            push Not at hlt
            obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) ht.2.le
              (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
              (Or.inr ⟨by rw [hγ₂] at hlt ⊢; linarith, by simp [s₂]; linarith⟩)
            have hcS₂ : c ∈ S₂ := ⟨⟨le_trans ht.1.le hc.1, hc.2⟩, sub_eq_zero.1 hfc⟩
            exact not_lt_of_ge
              (le_trans hc.1
                (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove hcS₂)) hle2
          exact abs_sub_le_of_target_le_le hgt (by rw [hγ₂] at hgt ⊢; linarith [hstep_u.1])

private lemma case2_signs {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    (i : Fin M) {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hnot : ¬ hasTrackingSwitch u j i ϑ s₀ t₁ t₂) :
    let s₁ := agentTraj s₀ u j t₁
    let s₂ := agentTraj s₀ u j t₂
    let γ₁ := Real.sign (ϑ i t₁ - s₁)
    let γ₂ := Real.sign (s₂ - ϑ i t₂)
    (γ₁ = 1 ∨ γ₁ = -1) ∧ γ₂ = -γ₁ := by
  dsimp only
  set s₁ := agentTraj s₀ u j t₁
  set s₂ := agentTraj s₀ u j t₂
  set γ₁ := Real.sign (ϑ i t₁ - s₁)
  set γ₂ := Real.sign (s₂ - ϑ i t₂)
  let S₁ := targetArrivalSet u j i ϑ s₀ t₁ t₂
  let S₂ := targetDepartureSet u j i ϑ s₀ t₁ t₂
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁0, le_trans ht₁₂ ht₂T⟩
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁0 ht₁₂, ht₂T⟩
  have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht₁_Icc ht₂_Icc)
  rw [abs_of_nonneg (sub_nonneg.2 ht₁₂)] at hstep_u
  have hγ₁_ne : γ₁ ≠ 0 := by
    intro h0
    have hs₁_eq : ϑ i t₁ = s₁ := sub_eq_zero.1 (Real.sign_eq_zero_iff.1 h0)
    have ht₁_S₁ : t₁ ∈ S₁ := ⟨left_mem_Icc.2 ht₁₂, by simp [s₁, hs₁_eq]⟩
    have htArr_eq : sInf S₁ = t₁ :=
      le_antisymm (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow ht₁_S₁)
        (le_csInf ⟨t₁, ht₁_S₁⟩ fun _ ht ↦ ht.1.1)
    have hS₂_ex : ∃ c ∈ Icc t₁ t₂, c ∈ S₂ := by
      rcases lt_trichotomy (s₂ - ϑ i t₂) 0 with hneg | hzero | hpos
      · have hγ₂ : γ₂ = -1 := Real.sign_of_neg hneg
        obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) ht₁₂
          (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
          (Or.inl ⟨by rw [hγ₂]; linarith [hstep_u.2], by linarith⟩)
        exact ⟨c, hc, hc, sub_eq_zero.1 hfc⟩
      · exact ⟨t₂, right_mem_Icc.2 ht₁₂, right_mem_Icc.2 ht₁₂, by simp; linarith⟩
      · have hγ₂ : γ₂ = 1 := Real.sign_of_pos hpos
        obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) ht₁₂
          (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
          (Or.inr ⟨by rw [hγ₂]; linarith [hstep_u.1], by linarith⟩)
        exact ⟨c, hc, hc, sub_eq_zero.1 hfc⟩
    rcases hS₂_ex with ⟨c, hc, hcS₂⟩
    exact hnot ⟨⟨t₁, ht₁_S₁⟩, ⟨c, hcS₂⟩, by
      rw [htArr_eq]
      exact le_trans hc.1 (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove hcS₂)⟩
  have hγ₂_ne : γ₂ ≠ 0 := by
    intro h0
    have hs₂_eq : s₂ = ϑ i t₂ := sub_eq_zero.1 (Real.sign_eq_zero_iff.1 h0)
    have ht₂_S₂ : t₂ ∈ S₂ := ⟨right_mem_Icc.2 ht₁₂, by simp [s₂, hs₂_eq]⟩
    have htDep_eq : sSup S₂ = t₂ :=
      le_antisymm (csSup_le ⟨t₂, ht₂_S₂⟩ fun _ ht ↦ ht.1.2)
        (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove ht₂_S₂)
    have hS₁_ex : ∃ c ∈ Icc t₁ t₂, c ∈ S₁ := by
      rcases lt_trichotomy (ϑ i t₁ - s₁) 0 with hneg | hzero | hpos
      · have hγ₁ : γ₁ = -1 := Real.sign_of_neg hneg
        obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) ht₁₂
          (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
          (Or.inr ⟨by linarith, by rw [hγ₁]; linarith [hstep_u.1]⟩)
        exact ⟨c, hc, hc, sub_eq_zero.1 hfc⟩
      · exact absurd (Real.sign_eq_zero_iff.2 hzero) hγ₁_ne
      · have hγ₁ : γ₁ = 1 := Real.sign_of_pos hpos
        obtain ⟨c, hc, hfc⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) ht₁₂
          (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
          (Or.inl ⟨by linarith, by rw [hγ₁]; linarith [hstep_u.2]⟩)
        exact ⟨c, hc, hc, sub_eq_zero.1 hfc⟩
    rcases hS₁_ex with ⟨c, hc, hcS₁⟩
    exact hnot ⟨⟨c, hcS₁⟩, ⟨t₂, ht₂_S₂⟩, by
      rw [htDep_eq]
      exact le_trans (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hcS₁) hc.2⟩
  have hγ₁_cases : γ₁ = 1 ∨ γ₁ = -1 := by
    rcases lt_trichotomy (ϑ i t₁ - s₁) 0 with hneg | hzero | hpos
    · exact Or.inr (Real.sign_of_neg hneg)
    · exact absurd (Real.sign_eq_zero_iff.2 hzero) hγ₁_ne
    · exact Or.inl (Real.sign_of_pos hpos)
  have hγ₂_cases : γ₂ = 1 ∨ γ₂ = -1 := by
    rcases lt_trichotomy (s₂ - ϑ i t₂) 0 with hneg | hzero | hpos
    · exact Or.inr (Real.sign_of_neg hneg)
    · exact absurd (Real.sign_eq_zero_iff.2 hzero) hγ₂_ne
    · exact Or.inl (Real.sign_of_pos hpos)
  refine ⟨hγ₁_cases, ?_⟩
  rcases hγ₁_cases with h1 | h1 <;> rcases hγ₂_cases with h2 | h2
  · exfalso
    obtain ⟨c₁, hc₁, hfc₁⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) ht₁₂
      (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
      (Or.inl ⟨by linarith [sign_eq_one_iff.1 h1],
        by rw [h1]; linarith [hstep_u.2, sign_eq_one_iff.1 h2]⟩)
    obtain ⟨c₂, hc₂, hfc₂⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) ht₁₂
      (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
      (Or.inr ⟨by rw [h2]; linarith [hstep_u.2, sign_eq_one_iff.1 h1],
        by linarith [sign_eq_one_iff.1 h2]⟩)
    have hS₁_ne : S₁.Nonempty := ⟨c₁, hc₁, sub_eq_zero.1 hfc₁⟩
    have hS₂_ne : S₂.Nonempty := ⟨c₂, hc₂, sub_eq_zero.1 hfc₂⟩
    have htArr_mem := (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).sInf_mem hS₁_ne
    have htDep_mem := (isCompact_departureSet hSA s₀ u j i t₁ t₂).sSup_mem hS₂_ne
    rcases le_or_gt (sInf S₁) (sSup S₂) with hle | hlt
    · exact hnot ⟨hS₁_ne, hS₂_ne, hle⟩
    · have htArr_Icc : sInf S₁ ∈ Icc (0 : ℝ) T :=
        ⟨le_trans ht₁0 htArr_mem.1.1, le_trans htArr_mem.1.2 ht₂T⟩
      have htDep_Icc : sSup S₂ ∈ Icc (0 : ℝ) T :=
        ⟨le_trans ht₁0 htDep_mem.1.1, le_trans htDep_mem.1.2 ht₂T⟩
      have hϑ_diff := abs_le.1 (target_abs_sub_le hSA i htDep_Icc htArr_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 hlt.le)] at hϑ_diff
      have heq1 : s₁ + 1 * (sInf S₁ - t₁) = ϑ i (sInf S₁) := by
        have h : s₁ + γ₁ * (sInf S₁ - t₁) = ϑ i (sInf S₁) := htArr_mem.2
        rw [show γ₁ = 1 from h1] at h; exact h
      have heq2 : ϑ i (sSup S₂) + 1 * (t₂ - sSup S₂) = s₂ := by
        have h : ϑ i (sSup S₂) + γ₂ * (t₂ - sSup S₂) = s₂ := htDep_mem.2
        rw [show γ₂ = 1 from h2] at h; exact h
      have hmem_S₁ : sSup S₂ ∈ S₁ := ⟨htDep_mem.1, by
        change s₁ + γ₁ * (sSup S₂ - t₁) = ϑ i (sSup S₂)
        rw [show γ₁ = 1 from h1]
        linarith [hstep_u.2, hϑ_diff.2, heq1, heq2]⟩
      exact not_lt_of_ge (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hmem_S₁) hlt
  · rw [h1, h2]
  · rw [h1, h2]; norm_num
  · exfalso
    obtain ⟨c₁, hc₁, hfc₁⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) ht₁₂
      (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
      (Or.inr ⟨by linarith [sign_eq_neg_one_iff.1 h1],
        by rw [h1]; linarith [hstep_u.1, sign_eq_neg_one_iff.1 h2]⟩)
    obtain ⟨c₂, hc₂, hfc₂⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) ht₁₂
      (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
      (Or.inl ⟨by rw [h2]; linarith [hstep_u.1, sign_eq_neg_one_iff.1 h1],
        by linarith [sign_eq_neg_one_iff.1 h2]⟩)
    have hS₁_ne : S₁.Nonempty := ⟨c₁, hc₁, sub_eq_zero.1 hfc₁⟩
    have hS₂_ne : S₂.Nonempty := ⟨c₂, hc₂, sub_eq_zero.1 hfc₂⟩
    have htArr_mem := (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).sInf_mem hS₁_ne
    have htDep_mem := (isCompact_departureSet hSA s₀ u j i t₁ t₂).sSup_mem hS₂_ne
    rcases le_or_gt (sInf S₁) (sSup S₂) with hle | hlt
    · exact hnot ⟨hS₁_ne, hS₂_ne, hle⟩
    · have htArr_Icc : sInf S₁ ∈ Icc (0 : ℝ) T :=
        ⟨le_trans ht₁0 htArr_mem.1.1, le_trans htArr_mem.1.2 ht₂T⟩
      have htDep_Icc : sSup S₂ ∈ Icc (0 : ℝ) T :=
        ⟨le_trans ht₁0 htDep_mem.1.1, le_trans htDep_mem.1.2 ht₂T⟩
      have hϑ_diff := abs_le.1 (target_abs_sub_le hSA i htDep_Icc htArr_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 hlt.le)] at hϑ_diff
      have heq1 : s₁ + (-1) * (sInf S₁ - t₁) = ϑ i (sInf S₁) := by
        have h : s₁ + γ₁ * (sInf S₁ - t₁) = ϑ i (sInf S₁) := htArr_mem.2
        rw [show γ₁ = -1 from h1] at h; exact h
      have heq2 : ϑ i (sSup S₂) + (-1) * (t₂ - sSup S₂) = s₂ := by
        have h : ϑ i (sSup S₂) + γ₂ * (t₂ - sSup S₂) = s₂ := htDep_mem.2
        rw [show γ₂ = -1 from h2] at h; exact h
      have hmem_S₁ : sSup S₂ ∈ S₁ := ⟨htDep_mem.1, by
        change s₁ + γ₁ * (sSup S₂ - t₁) = ϑ i (sSup S₂)
        rw [show γ₁ = -1 from h1]
        linarith [hstep_u.1, hϑ_diff.1, heq1, heq2]⟩
      exact not_lt_of_ge (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hmem_S₁) hlt

private lemma case2_trajectory_props {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {i : Fin M} (hdϑ : Measurable (dϑ i)) {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hnot : ¬ hasTrackingSwitch u j i ϑ s₀ t₁ t₂) :
    let sw := singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂
    let u' := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ sw.1 sw.2
    sw.1 ∈ Icc t₁ t₂ ∧ sw.2 ∈ Icc t₁ t₂ ∧ sw.1 ≤ sw.2 ∧
      agentTraj s₀ u' j t₂ = agentTraj s₀ u j t₂ ∧
      ∀ t ∈ Ioo t₁ t₂, |ϑ i t - agentTraj s₀ u' j t| ≤ |ϑ i t - agentTraj s₀ u j t| := by
  classical
  dsimp only
  set s₁ := agentTraj s₀ u j t₁
  set s₂ := agentTraj s₀ u j t₂
  set γ₁ := Real.sign (ϑ i t₁ - s₁)
  set γ₂ := Real.sign (s₂ - ϑ i t₂)
  set S₁ := targetArrivalSet u j i ϑ s₀ t₁ t₂
  set S₂ := targetDepartureSet u j i ϑ s₀ t₁ t₂
  set tMid := (γ₁ * (s₂ - s₁) + (t₁ + t₂)) / 2
  have hsw : singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂ = (tMid, tMid) := by
    dsimp only [singleTargetSwitchingTimes]
    split_ifs
    rfl
  rw [hsw]
  dsimp only
  set u' := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tMid tMid
  obtain ⟨hγ₁_cases, hγ₂_eq⟩ := case2_signs hSA s₀ hu i ht₁0 ht₁₂ ht₂T hnot
  have hγ₂_neg : γ₂ = -γ₁ := hγ₂_eq
  have hγ₁_sq : γ₁ ^ 2 = 1 := by
    rcases hγ₁_cases with (h : γ₁ = 1) | (h : γ₁ = -1) <;> rw [h] <;> norm_num
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁0, le_trans ht₁₂ ht₂T⟩
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁0 ht₁₂, ht₂T⟩
  have hstep_12 := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht₁_Icc ht₂_Icc)
  rw [abs_of_nonneg (sub_nonneg.2 ht₁₂)] at hstep_12
  have htMid_Icc₁₂ : tMid ∈ Icc t₁ t₂ := by
    rcases hγ₁_cases with (h1 : γ₁ = 1) | (h1 : γ₁ = -1) <;>
      constructor <;> simp only [tMid, h1] <;> linarith
  have htMid_Icc : tMid ∈ Icc (0 : ℝ) T :=
    ⟨le_trans ht₁0 htMid_Icc₁₂.1, le_trans htMid_Icc₁₂.2 ht₂T⟩
  have hu' : u' j ∈ AdmissibleControl T :=
    singleTargetBangTrackBangControl_mem_admissibleControl hu hdϑ
      (fun t ht ↦ hSA.target_vel_bound t ht i) ϑ s₀
  have hu't₁ : agentTraj s₀ u' j t₁ = s₁ := agentTraj_eq_start_at_left s₀ u j i dϑ ϑ ht₁0
  have hleft : ∀ t ∈ Icc t₁ tMid, agentTraj s₀ u' j t = s₁ + γ₁ * (t - t₁) := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T :=
      ⟨le_trans ht₁0 ht.1, le_trans (le_trans ht.2 htMid_Icc₁₂.2) ht₂T⟩
    rw [agentTraj_eq_of_const_on_Ioo s₀ hu' ht₁_Icc ht_Icc ht.1 (c := γ₁), hu't₁]
    exact fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Ioo_left _ _ _ _ _ _
      (t := σ) htMid_Icc₁₂.2 le_rfl ⟨hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩
  have hu'tMid : agentTraj s₀ u' j tMid = s₁ + γ₁ * (tMid - t₁) :=
    hleft tMid (right_mem_Icc.2 htMid_Icc₁₂.1)
  have hright : ∀ t ∈ Icc tMid t₂,
      agentTraj s₀ u' j t = s₁ + γ₁ * (tMid - t₁) + γ₂ * (t - tMid) := by
    intro t ht
    have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨le_trans htMid_Icc.1 ht.1, le_trans ht.2 ht₂T⟩
    rw [agentTraj_eq_of_const_on_Ioo s₀ hu' htMid_Icc ht_Icc ht.1 (c := γ₂), hu'tMid]
    exact fun σ hσ ↦ singleTargetBangTrackBangControl_of_mem_Ioo_right _ _ _ _ _ _
      (t := σ) htMid_Icc₁₂.1 le_rfl ⟨hσ.1, lt_of_lt_of_le hσ.2 ht.2⟩
  have hu't₂ : agentTraj s₀ u' j t₂ = s₂ := by
    rw [hright t₂ (right_mem_Icc.2 htMid_Icc₁₂.2), hγ₂_neg]
    calc s₁ + γ₁ * (tMid - t₁) + -γ₁ * (t₂ - tMid)
        = s₁ + γ₁ * (2 * tMid - (t₁ + t₂)) := by ring
      _ = s₁ + γ₁ ^ 2 * (s₂ - s₁) := by dsimp [tMid]; ring
      _ = s₂ := by rw [hγ₁_sq]; ring
  refine ⟨htMid_Icc₁₂, htMid_Icc₁₂, le_rfl, hu't₂, ?_⟩
  intro t ht
  have ht_Icc : t ∈ Icc (0 : ℝ) T := ⟨le_trans ht₁0 ht.1.le, le_trans ht.2.le ht₂T⟩
  have hmid_not_eq : agentTraj s₀ u' j tMid ≠ ϑ i tMid := by
    intro heq_mid
    have hc₁ : tMid ∈ S₁ := ⟨htMid_Icc₁₂, hu'tMid ▸ heq_mid⟩
    have hc₂ : tMid ∈ S₂ := ⟨htMid_Icc₁₂, by
      linarith [hu't₂, hright t₂ (right_mem_Icc.2 htMid_Icc₁₂.2), hu'tMid, heq_mid]⟩
    exact hnot ⟨⟨tMid, hc₁⟩, ⟨tMid, hc₂⟩,
      le_trans (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hc₁)
        (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove hc₂)⟩
  rcases hγ₁_cases with (h1 : γ₁ = 1) | (h1 : γ₁ = -1)
  · have h2 : γ₂ = -1 := by rw [hγ₂_neg, h1]
    have hright_t₂ := hright t₂ (right_mem_Icc.2 htMid_Icc₁₂.2)
    rw [h2] at hright_t₂
    have hmid_lt : s₁ + γ₁ * (tMid - t₁) < ϑ i tMid := by
      rw [← hu'tMid]
      by_contra hge
      push Not at hge
      have hgt : ϑ i tMid < agentTraj s₀ u' j tMid := lt_of_le_of_ne hge (Ne.symm hmid_not_eq)
      obtain ⟨c₁, hc₁, hfc₁⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) htMid_Icc₁₂.1
        (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
        (Or.inl ⟨by linarith [sign_eq_one_iff.1 h1], by rw [← hu'tMid]; linarith⟩)
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) htMid_Icc₁₂.2
        (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
        (Or.inl ⟨by rw [h2]; linarith [hu't₂, hright_t₂, hu'tMid],
          by linarith [sign_eq_neg_one_iff.1 h2]⟩)
      have hc₁S₁ : c₁ ∈ S₁ := ⟨⟨hc₁.1, le_trans hc₁.2 htMid_Icc₁₂.2⟩, sub_eq_zero.1 hfc₁⟩
      have hc₂S₂ : c₂ ∈ S₂ := ⟨⟨le_trans htMid_Icc₁₂.1 hc₂.1, hc₂.2⟩, sub_eq_zero.1 hfc₂⟩
      exact hnot ⟨⟨c₁, hc₁S₁⟩, ⟨c₂, hc₂S₂⟩,
        le_trans
          (le_trans (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hc₁S₁) hc₁.2)
          (le_trans hc₂.1 (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove hc₂S₂))⟩
    by_cases hle_mid : t ≤ tMid
    · have hϑ_diff := abs_le.1 (target_abs_sub_le hSA i ht_Icc htMid_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 hle_mid)] at hϑ_diff
      have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht₁_Icc ht_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hstep_u
      rw [hleft t ⟨ht.1.le, hle_mid⟩, h1]
      rw [h1] at hmid_lt
      exact abs_sub_le_of_le_le_target (by linarith [hstep_u.2]) (by linarith [hϑ_diff.2])
    · push Not at hle_mid
      have hϑ_diff := abs_le.1 (target_abs_sub_le hSA i htMid_Icc ht_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 hle_mid.le)] at hϑ_diff
      have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht_Icc ht₂_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 ht.2.le)] at hstep_u
      have hu'_eq : agentTraj s₀ u' j t = s₂ + (t₂ - t) := by
        rw [hright t ⟨hle_mid.le, ht.2.le⟩, h2]; linarith [hu't₂, hright_t₂]
      rw [hu'_eq]
      exact abs_sub_le_of_le_le_target (by linarith [hstep_u.1])
        (by linarith [hϑ_diff.1, hmid_lt, hu't₂, hright_t₂])
  · have h2 : γ₂ = 1 := by rw [hγ₂_neg, h1]; norm_num
    have hright_t₂ := hright t₂ (right_mem_Icc.2 htMid_Icc₁₂.2)
    rw [h2] at hright_t₂
    have hmid_gt : ϑ i tMid < s₁ + γ₁ * (tMid - t₁) := by
      rw [← hu'tMid]
      by_contra hle
      push Not at hle
      have hlt : agentTraj s₀ u' j tMid < ϑ i tMid := lt_of_le_of_ne hle hmid_not_eq
      obtain ⟨c₁, hc₁, hfc₁⟩ := exists_root_Icc (fun x ↦ s₁ + γ₁ * (x - t₁) - ϑ i x) htMid_Icc₁₂.1
        (arrivalFun_continuous hSA i s₁ γ₁ t₁).continuousOn
        (Or.inr ⟨by linarith [sign_eq_neg_one_iff.1 h1], by rw [← hu'tMid]; linarith⟩)
      obtain ⟨c₂, hc₂, hfc₂⟩ := exists_root_Icc (fun x ↦ ϑ i x + γ₂ * (t₂ - x) - s₂) htMid_Icc₁₂.2
        (departureFun_continuous hSA i s₂ γ₂ t₂).continuousOn
        (Or.inr ⟨by rw [h2]; linarith [hu't₂, hright_t₂, hu'tMid],
          by linarith [sign_eq_one_iff.1 h2]⟩)
      have hc₁S₁ : c₁ ∈ S₁ := ⟨⟨hc₁.1, le_trans hc₁.2 htMid_Icc₁₂.2⟩, sub_eq_zero.1 hfc₁⟩
      have hc₂S₂ : c₂ ∈ S₂ := ⟨⟨le_trans htMid_Icc₁₂.1 hc₂.1, hc₂.2⟩, sub_eq_zero.1 hfc₂⟩
      exact hnot ⟨⟨c₁, hc₁S₁⟩, ⟨c₂, hc₂S₂⟩,
        le_trans
          (le_trans (csInf_le (isCompact_arrivalSet hSA s₀ u j i t₁ t₂).bddBelow hc₁S₁) hc₁.2)
          (le_trans hc₂.1 (le_csSup (isCompact_departureSet hSA s₀ u j i t₁ t₂).bddAbove hc₂S₂))⟩
    by_cases hle_mid : t ≤ tMid
    · have hϑ_diff := abs_le.1 (target_abs_sub_le hSA i ht_Icc htMid_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 hle_mid)] at hϑ_diff
      have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht₁_Icc ht_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 ht.1.le)] at hstep_u
      rw [hleft t ⟨ht.1.le, hle_mid⟩, h1]
      rw [h1] at hmid_gt
      exact abs_sub_le_of_target_le_le (by linarith [hϑ_diff.1]) (by linarith [hstep_u.1])
    · push Not at hle_mid
      have hϑ_diff := abs_le.1 (target_abs_sub_le hSA i htMid_Icc ht_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 hle_mid.le)] at hϑ_diff
      have hstep_u := abs_le.1 (agentTraj_abs_sub_le s₀ hu ht_Icc ht₂_Icc)
      rw [abs_of_nonneg (sub_nonneg.2 ht.2.le)] at hstep_u
      have hu'_eq : agentTraj s₀ u' j t = s₂ - (t₂ - t) := by
        rw [hright t ⟨hle_mid.le, ht.2.le⟩, h2]; linarith [hu't₂, hright_t₂]
      rw [hu'_eq]
      exact abs_sub_le_of_target_le_le (by linarith [hϑ_diff.2, hmid_gt, hu't₂, hright_t₂])
        (by linarith [hstep_u.2])

/-- Summary of switching-time bounds and trajectory properties for `singleTargetSwitchingTimes`. -/
theorem singleTargetSwitchingTimes_props {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {i : Fin M} {t₁ t₂ : ℝ} (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T) :
    let sw := singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂
    let u' := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ sw.1 sw.2
    sw.1 ∈ Icc t₁ t₂ ∧ sw.2 ∈ Icc t₁ t₂ ∧ sw.1 ≤ sw.2 ∧
      agentTraj s₀ u' j t₂ = agentTraj s₀ u j t₂ ∧
      (∀ t ∈ Icc (0 : ℝ) T, t ∉ Ioo t₁ t₂ → agentTraj s₀ u' j t = agentTraj s₀ u j t) ∧
      (∀ t ∈ Ioo t₁ t₂, |ϑ i t - agentTraj s₀ u' j t| ≤ |ϑ i t - agentTraj s₀ u j t|) := by
  have hdϑ : Measurable (dϑ i) := hSA.measurable_dϑ i
  have hu' : singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂
      (singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂).1
      (singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂).2 j ∈ AdmissibleControl T :=
    singleTargetBangTrackBangControl_mem_admissibleControl hu hdϑ
      (fun t ht ↦ hSA.target_vel_bound t ht i) ϑ s₀
  by_cases hcase : hasTrackingSwitch u j i ϑ s₀ t₁ t₂
  · obtain ⟨h1, h2, h12, ht₂, hdist⟩ :=
      case1_trajectory_props hSA s₀ hu hdϑ ht₁0 ht₁₂ ht₂T hcase
    refine ⟨h1, h2, h12, ht₂, ?_, hdist⟩
    exact agentTraj_eq_of_eq_on_compl_Ioo s₀ hu hu' ht₁0 ht₁₂ ht₂T
      (fun t ht ↦ singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _ ht) ht₂
  · obtain ⟨h1, h2, h12, ht₂, hdist⟩ :=
      case2_trajectory_props hSA s₀ hu hdϑ ht₁0 ht₁₂ ht₂T hcase
    refine ⟨h1, h2, h12, ht₂, ?_, hdist⟩
    exact agentTraj_eq_of_eq_on_compl_Ioo s₀ hu hu' ht₁0 ht₁₂ ht₂T
      (fun t ht ↦ singleTargetBangTrackBangControl_of_not_mem_Ioo _ _ _ _ _ _ _ _ _ _ _ ht) ht₂

/-- Lemma 1 (`sections/optimal_control_characterization.tex:14-25`): over an interval `(t₁, t₂)` on
which agent `j` senses at most target `i`, there exist switching times `tCheck ≤ tHat` in `[t₁, t₂]`
such that the bang-track-bang control `u'` satisfies `J(u') ≤ J(u)`. -/
theorem lem_optimal_control {N M : ℕ} {T : ℝ} {A B : Fin M → ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (hA : ∀ i', 0 < A i') (hAB : ∀ i', A i' < B i') (R₀ : Fin M → ℝ) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} (hu : ∀ j', u j' ∈ AdmissibleControl T)
    {j : Fin N} {i : Fin M} {t₁ t₂ : ℝ}
    (ht₁0 : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂T : t₂ ≤ T)
    (hSingle : ∀ t ∈ Ioo t₁ t₂, ∀ i', i' ≠ i → r j ≤ |ϑ i' t - agentTraj s₀ u j t|) :
    ∃ tCheck ∈ Icc t₁ t₂, ∃ tHat ∈ Icc t₁ t₂, tCheck ≤ tHat ∧
      cost T A B r R₀ ϑ s₀
        (singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ tCheck tHat) ≤
        cost T A B r R₀ ϑ s₀ u := by
  have hdϑ : ∀ i', Measurable (dϑ i') := hSA.measurable_dϑ
  set sw := singleTargetSwitchingTimes u j i ϑ s₀ t₁ t₂
  set u' := singleTargetBangTrackBangControl u j i dϑ ϑ s₀ t₁ t₂ sw.1 sw.2
  obtain ⟨h1, h2, h12, _, hcompl, hdist⟩ :=
    singleTargetSwitchingTimes_props hSA s₀ (hu j) ht₁0 ht₁₂ ht₂T
  refine ⟨sw.1, h1, sw.2, h2, h12, ?_⟩
  have hu' : ∀ j', u' j' ∈ AdmissibleControl T := by
    intro j'
    by_cases hj' : j' = j
    · subst hj'
      exact singleTargetBangTrackBangControl_mem_admissibleControl (hu j') (hdϑ i)
        (fun t ht ↦ hSA.target_vel_bound t ht i) ϑ s₀
    · rw [show u' j' = u j' from singleTargetBangTrackBangControl_of_ne u hj' _ _ _ _ _ _ _ _]
      exact hu j'
  refine cost_mono_of_jointMonitoring_le hSA.pos_T hSA.pos_r hA hAB R₀
    (fun i' ↦ (target_continuous hSA i').continuousOn) s₀ hu hu' fun i' t ht ↦ ?_
  refine jointMonitoring_mono hSA.pos_r fun j' ↦ ?_
  by_cases hj' : j' = j
  · subst hj'
    by_cases ht_in : t ∈ Ioo t₁ t₂
    · by_cases hi' : i' = i
      · subst hi'
        exact monitoringFun_anti_dist (hSA.pos_r j') (hdist t ht_in)
      · rw [monitoringFun_eq_zero_of_le_abs (hSA.pos_r j') (hSingle t ht_in i' hi')]
        exact monitoringFun_nonneg r j' (ϑ i' t) (agentTraj s₀ u' j' t)
    · rw [hcompl t ht ht_in]
  · have htraj_eq : agentTraj s₀ u' j' t = agentTraj s₀ u j' t := by
      rw [agentTraj_def, agentTraj_def,
        show u' j' = u j' from singleTargetBangTrackBangControl_of_ne u hj' _ _ _ _ _ _ _ _]
    rw [htraj_eq]

end Papers.arxiv_2210_01294
