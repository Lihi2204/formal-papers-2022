module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Kopteva, Martin Stynes, "A
   Posteriori Error Analysis for Variable-Coefficient Multiterm Time-Fractional Subdiffusion
   Equations", arXiv:2202.13357, https://arxiv.org/abs/2202.13357, DOI:
   https://doi.org/10.1007/s10915-022-01936-2. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13357.Defs

import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Section 2.1–2.2: Temporal Regularity Closure and Comparison Principles

Formalizes Section 2.1 (`\label{sec:fnregular}`) and the first part of Section 2.2 of Kopteva and
Stynes (`arXiv:2202.13357`, DOI `10.1007/s10915-022-01936-2`): algebraic closure of
`HasLeftContWeakDerivOn`, `TimeBoundedLipOn`, and `TimeContLipOn`; weakened Marchaud Caputo
integrability criteria (`\ref{rem:weakerHolder}`, `\ref{rem:limt0}`); and the tilted-minimum
comparison principles and uniqueness for the multiterm fractional initial-value problem
(`\ref{lem:v0w0}`, `\ref{cor:wnotcont}`).

## Main declarations

- `Papers.«arxiv-2202.13357».marchaudCaputoZeroIntegrable_of_weakerHolder`,
  `Papers.«arxiv-2202.13357».marchaudCaputoZeroIntegrable_of_essBounded`,
  `Papers.«arxiv-2202.13357».marchaudCaputoZeroIntegrable_of_limZero_holder`
- `Papers.«arxiv-2202.13357».multitermCaputoDeriv_neg_of_tilted_isMin`,
  `Papers.«arxiv-2202.13357».comparison_of_tilted_min`,
  `Papers.«arxiv-2202.13357».lem_v0w0_le`, `Papers.«arxiv-2202.13357».lem_v0w0`,
  `Papers.«arxiv-2202.13357».cor_wnotcont_le`, `Papers.«arxiv-2202.13357».cor_wnotcont`,
  `Papers.«arxiv-2202.13357».ivp_unique`

## Source correspondence

* `MultitermL1_apostR3.tex` (`arXiv:2202.13357v2`, `L168–233`):
  Remark 2.1 (`marchaudCaputoZeroIntegrable_of_weakerHolder`), Remark 2.2
  (`continuousOn_Ioc_of_timeBoundedLipOn`, `continuousOn_Ioc_of_timeLimZeroLipOn`,
  `marchaudCaputoZeroIntegrable_of_essBounded`, `marchaudCaputoZeroIntegrable_of_limZero_holder`),
  Lemma 2.3 and Corollary 2.4 (`comparison_of_tilted_min`, `lem_v0w0_le`, `lem_v0w0`,
  `cor_wnotcont_le`, `cor_wnotcont`, `ivp_unique`).
-/

public section

namespace Papers.arxiv_2202_13357

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### Section 2.1: Regularity Closure and Weakened Caputo Integrability Criteria -/

section RegularityAndRemarks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Additive closure of `HasLeftContWeakDerivOn`. -/
theorem HasLeftContWeakDerivOn.add {T : ℝ} {y₁ y₁' y₂ y₂' : ℝ → E}
    (h₁ : HasLeftContWeakDerivOn T y₁ y₁') (h₂ : HasLeftContWeakDerivOn T y₂ y₂') :
    HasLeftContWeakDerivOn T (y₁ + y₂) (y₁' + y₂') := by
  rw [hasLeftContWeakDerivOn_iff] at h₁ h₂ ⊢
  exact ⟨fun ε t hε hεt htT ↦ (h₁.1 ε t hε hεt htT).add (h₂.1 ε t hε hεt htT),
    fun t ht ↦ (h₁.2 t ht).add (h₂.2 t ht)⟩

/-- Subtractive closure of `HasLeftContWeakDerivOn`. -/
theorem HasLeftContWeakDerivOn.sub {T : ℝ} {y₁ y₁' y₂ y₂' : ℝ → E}
    (h₁ : HasLeftContWeakDerivOn T y₁ y₁') (h₂ : HasLeftContWeakDerivOn T y₂ y₂') :
    HasLeftContWeakDerivOn T (y₁ - y₂) (y₁' - y₂') := by
  rw [hasLeftContWeakDerivOn_iff] at h₁ h₂ ⊢
  exact ⟨fun ε t hε hεt htT ↦ (h₁.1 ε t hε hεt htT).sub (h₂.1 ε t hε hεt htT),
    fun t ht ↦ (h₁.2 t ht).sub (h₂.2 t ht)⟩

private lemma hasLeftContWeakDerivOn_neg {T : ℝ} {y y' : ℝ → E}
    (h : HasLeftContWeakDerivOn T y y') : HasLeftContWeakDerivOn T (-y) (-y') := by
  rw [hasLeftContWeakDerivOn_iff] at h ⊢
  exact ⟨fun ε t hε hεt htT ↦ (h.1 ε t hε hεt htT).neg, fun t ht ↦ (h.2 t ht).neg⟩

private lemma hasLeftContWeakDerivOn_smul {T : ℝ} (c : ℝ) {y y' : ℝ → E}
    (h : HasLeftContWeakDerivOn T y y') : HasLeftContWeakDerivOn T (c • y) (c • y') := by
  rw [hasLeftContWeakDerivOn_iff] at h ⊢
  exact ⟨fun ε t hε hεt htT ↦ (h.1 ε t hε hεt htT).const_smul c, fun t ht ↦ (h.2 t ht).const_smul c⟩

private lemma hasLeftContWeakDerivOn_mono {T' T : ℝ} (hTT' : T' ≤ T) {y y' : ℝ → E}
    (h : HasLeftContWeakDerivOn T y y') : HasLeftContWeakDerivOn T' y y' := by
  rw [hasLeftContWeakDerivOn_iff] at h ⊢
  exact ⟨fun ε t hε hεt htT' ↦ h.1 ε t hε hεt (htT'.trans hTT'),
    fun t ht ↦ h.2 t ⟨ht.1, ht.2.trans hTT'⟩⟩

/-- Additive closure of `TimeBoundedLipOn`. -/
theorem TimeBoundedLipOn.add {T α₁ : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : TimeBoundedLipOn T α₁ y₁) (hy₂ : TimeBoundedLipOn T α₁ y₂) :
    TimeBoundedLipOn T α₁ (y₁ + y₂) := by
  rw [timeBoundedLipOn_iff] at hy₁ hy₂ ⊢
  rcases hy₁ with ⟨⟨M₁, hM₁⟩, hlip₁, hd₁⟩; rcases hy₂ with ⟨⟨M₂, hM₂⟩, hlip₂, hd₂⟩
  refine ⟨⟨M₁ + M₂, fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ (norm_add_le _ _).trans
      (add_le_add (hM₁ ⟨s, hs, rfl⟩) (hM₂ ⟨s, hs, rfl⟩))⟩,
    fun ε t hε hεt htT ↦ let ⟨K₁, hK₁⟩ := hlip₁ ε t hε hεt htT
      let ⟨K₂, hK₂⟩ := hlip₂ ε t hε hεt htT; ⟨K₁ + K₂, hK₁.add hK₂⟩,
    fun h1 ↦ let ⟨y₁', hw₁⟩ := hd₁ h1; let ⟨y₂', hw₂⟩ := hd₂ h1; ⟨y₁' + y₂', hw₁.add hw₂⟩⟩

/-- Subtractive closure of `TimeBoundedLipOn`. -/
theorem TimeBoundedLipOn.sub {T α₁ : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : TimeBoundedLipOn T α₁ y₁) (hy₂ : TimeBoundedLipOn T α₁ y₂) :
    TimeBoundedLipOn T α₁ (y₁ - y₂) := by rw [sub_eq_add_neg]; exact hy₁.add hy₂.neg

/-- Negation closure of `TimeContLipOn`. -/
theorem TimeContLipOn.neg {T α₁ : ℝ} {y : ℝ → E} (hy : TimeContLipOn T α₁ y) :
    TimeContLipOn T α₁ (-y) := by
  rw [timeContLipOn_iff] at hy ⊢
  exact ⟨hy.1.neg, fun ε t hε hεt htT ↦ let ⟨K, hK⟩ := hy.2.1 ε t hε hεt htT; ⟨K, hK.neg⟩,
    fun h1 ↦ let ⟨y', hw⟩ := hy.2.2 h1; ⟨-y', hasLeftContWeakDerivOn_neg hw⟩⟩

/-- Scalar multiplication closure of `TimeContLipOn`. -/
theorem TimeContLipOn.smul {T α₁ : ℝ} (c : ℝ) {y : ℝ → E} (hy : TimeContLipOn T α₁ y) :
    TimeContLipOn T α₁ (c • y) := by
  rw [timeContLipOn_iff] at hy ⊢
  refine ⟨continuousOn_const.smul hy.1, fun ε t hε hεt htT ↦ let ⟨K, hK⟩ := hy.2.1 ε t hε hεt htT
    ⟨‖c‖₊ * K, fun s hs r hr ↦ by
      dsimp only [Pi.smul_apply]; rw [edist_smul₀, ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul,
        mul_assoc]; exact mul_le_mul_of_nonneg_left (hK hs hr) bot_le⟩,
    fun h1 ↦ let ⟨y', hw⟩ := hy.2.2 h1; ⟨c • y', hasLeftContWeakDerivOn_smul c hw⟩⟩

/-- Additive closure of `TimeContLipOn`. -/
theorem TimeContLipOn.add {T α₁ : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : TimeContLipOn T α₁ y₁) (hy₂ : TimeContLipOn T α₁ y₂) :
    TimeContLipOn T α₁ (y₁ + y₂) := by
  rw [timeContLipOn_iff] at hy₁ hy₂ ⊢
  exact ⟨hy₁.1.add hy₂.1, fun ε t hε hεt htT ↦ let ⟨K₁, hK₁⟩ := hy₁.2.1 ε t hε hεt htT
    let ⟨K₂, hK₂⟩ := hy₂.2.1 ε t hε hεt htT; ⟨K₁ + K₂, hK₁.add hK₂⟩,
    fun h1 ↦ let ⟨y₁', hw₁⟩ := hy₁.2.2 h1; let ⟨y₂', hw₂⟩ := hy₂.2.2 h1; ⟨y₁' + y₂', hw₁.add hw₂⟩⟩

/-- Subtractive closure of `TimeContLipOn`. -/
theorem TimeContLipOn.sub {T α₁ : ℝ} {y₁ y₂ : ℝ → E}
    (hy₁ : TimeContLipOn T α₁ y₁) (hy₂ : TimeContLipOn T α₁ y₂) :
    TimeContLipOn T α₁ (y₁ - y₂) := by rw [sub_eq_add_neg]; exact hy₁.add hy₂.neg

/-- Restriction of `TimeContLipOn` to a subinterval `[0, T'] ⊆ [0, T]`. -/
theorem TimeContLipOn.mono {T' T α₁ : ℝ} {y : ℝ → E} (hTT' : T' ≤ T)
    (hy : TimeContLipOn T α₁ y) : TimeContLipOn T' α₁ y := by
  rw [timeContLipOn_iff] at hy ⊢
  exact ⟨hy.1.mono (Icc_subset_Icc_right hTT'),
    fun ε t hε hεt htT' ↦ hy.2.1 ε t hε hεt (htT'.trans hTT'),
    fun h1 ↦ let ⟨y', hw⟩ := hy.2.2 h1; ⟨y', hasLeftContWeakDerivOn_mono hTT' hw⟩⟩

/-- Restriction of `TimeLimZeroLipOn` to a subinterval `[0, T'] ⊆ [0, T]`. -/
theorem TimeLimZeroLipOn.mono {T' T α₁ : ℝ} {y : ℝ → E} (hTT' : T' ≤ T)
    (hy : TimeLimZeroLipOn T α₁ y) : TimeLimZeroLipOn T' α₁ y := by
  rw [timeLimZeroLipOn_iff] at hy ⊢
  exact ⟨hy.1, fun ε t hε hεt htT' ↦ hy.2.1 ε t hε hεt (htT'.trans hTT'),
    fun h1 ↦ let ⟨y', hw⟩ := hy.2.2 h1; ⟨y', hasLeftContWeakDerivOn_mono hTT' hw⟩⟩

private lemma differentiableWithinAt_and_marchaud_of_timeBoundedLipOn {n : ℕ} {T : ℝ}
    {α : Fin (n + 1) → ℝ} (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {y : ℝ → E} (hy : TimeBoundedLipOn T (α 0) y) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    (∀ i, α i = 1 → DifferentiableWithinAt ℝ y (Iic t) t) ∧
      (∀ i, α i ≠ 1 → MarchaudCaputoZeroIntegrable (α i) y t) := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ hy.marchaudCaputoZeroIntegrable (hα_pos i)
    (lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) hi) ht⟩
  have hα0 : α 0 = 1 := le_antisymm hα_le (hi ▸ hα_anti.antitone (Fin.zero_le i))
  obtain ⟨y', _, hd⟩ := (hα0 ▸ hy : TimeBoundedLipOn T 1 y).exists_hasDerivWithinAt_Iic
  exact (hd t ht).1.differentiableWithinAt

/-- Additivity of `multitermCaputoDeriv` on `TimeBoundedLipOn` functions at `t ∈ (0, T]`. -/
theorem TimeBoundedLipOn.multitermCaputoDeriv_add {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (q : Fin (n + 1) → ℝ → ℝ) {y₁ y₂ : ℝ → E} (hy₁ : TimeBoundedLipOn T (α 0) y₁)
    (hy₂ : TimeBoundedLipOn T (α 0) y₂) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    multitermCaputoDeriv α q (y₁ + y₂) t =
      multitermCaputoDeriv α q y₁ t + multitermCaputoDeriv α q y₂ t := by
  obtain ⟨hd₁, hi₁⟩ :=
    differentiableWithinAt_and_marchaud_of_timeBoundedLipOn hα_anti hα_pos hα_le hy₁ ht
  obtain ⟨hd₂, hi₂⟩ :=
    differentiableWithinAt_and_marchaud_of_timeBoundedLipOn hα_anti hα_pos hα_le hy₂ ht
  exact Papers.arxiv_2202_13357.multitermCaputoDeriv_add q hd₁ hd₂ hi₁ hi₂

/-- Subtractivity of `multitermCaputoDeriv` on `TimeBoundedLipOn` functions at `t ∈ (0, T]`. -/
theorem TimeBoundedLipOn.multitermCaputoDeriv_sub {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    (q : Fin (n + 1) → ℝ → ℝ) {y₁ y₂ : ℝ → E} (hy₁ : TimeBoundedLipOn T (α 0) y₁)
    (hy₂ : TimeBoundedLipOn T (α 0) y₂) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    multitermCaputoDeriv α q (y₁ - y₂) t =
      multitermCaputoDeriv α q y₁ t - multitermCaputoDeriv α q y₂ t := by
  obtain ⟨hd₁, hi₁⟩ :=
    differentiableWithinAt_and_marchaud_of_timeBoundedLipOn hα_anti hα_pos hα_le hy₁ ht
  obtain ⟨hd₂, hi₂⟩ :=
    differentiableWithinAt_and_marchaud_of_timeBoundedLipOn hα_anti hα_pos hα_le hy₂ ht
  exact Papers.arxiv_2202_13357.multitermCaputoDeriv_sub q hd₁ hd₂ hi₁ hi₂

/-- Marchaud Caputo integrability on `(0, T]` when local Lipschitz regularity on `[ε, t]` is
weakened to local $\beta$-Hölder regularity with $\beta > \alpha_i$. -/
theorem marchaudCaputoZeroIntegrable_of_weakerHolder {T : ℝ} {m : ℕ} {α : Fin m → ℝ} {y : ℝ → E}
    {i : Fin m} (hα_pos : 0 < α i) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_hold : ∀ ε t, 0 < ε → ε < t → t ≤ T →
      ∃ C β : ℝ≥0, α i < (β : ℝ) ∧ HolderOnWith C β y (Icc ε t))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : MarchaudCaputoZeroIntegrable (α i) y t := by
  obtain ⟨C, β, hαβ, hhold⟩ := hy_hold (t / 2) t (half_pos ht.1) (half_lt_self ht.1) ht.2
  exact marchaudCaputoZeroIntegrable_of_continuousOn_of_holderOnWith hα_pos hαβ ht.1
    (hy_cont.mono (Icc_subset_Icc_right ht.2)) hhold

/-- `TimeBoundedLipOn` implies continuity on `(0, T]`. -/
theorem continuousOn_Ioc_of_timeBoundedLipOn {T α₁ : ℝ} {y : ℝ → E}
    (hy : TimeBoundedLipOn T α₁ y) : ContinuousOn y (Ioc 0 T) :=
  continuousOn_Ioc_of_locally_lipschitz (timeBoundedLipOn_iff.mp hy).2.1

/-- `TimeLimZeroLipOn` implies continuity on `(0, T]`. -/
theorem continuousOn_Ioc_of_timeLimZeroLipOn {T α₁ : ℝ} {y : ℝ → E}
    (hy : TimeLimZeroLipOn T α₁ y) : ContinuousOn y (Ioc 0 T) :=
  continuousOn_Ioc_of_locally_lipschitz (timeLimZeroLipOn_iff.mp hy).2.1

/-- Essential boundedness $y \in L_\infty(0, T; E)$ combined with local Lipschitz regularity on
every $[\varepsilon, t] \subseteq (0, T]$ implies `MarchaudCaputoZeroIntegrable α y t` for
$0 < \alpha < 1$ and $t \in (0, T]$. -/
theorem marchaudCaputoZeroIntegrable_of_essBounded {T α : ℝ} {y : ℝ → E} (hα0 : 0 < α) (hα1 : α < 1)
    (hy_ess : MemLp y ⊤ (volume.restrict (Ioo 0 T)))
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K y (Icc ε t))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : MarchaudCaputoZeroIntegrable α y t := by
  have hcont : ContinuousOn y (Ioc 0 T) := continuousOn_Ioc_of_locally_lipschitz hlip
  obtain ⟨K, hK⟩ := hlip (t / 2) t (half_pos ht.1) (half_lt_self ht.1) ht.2
  have ht2 : t / 2 ≤ T := (half_lt_self ht.1).le.trans ht.2
  have hy_sub : MemLp y ⊤ (volume.restrict (Ioo 0 (t / 2))) :=
    hy_ess.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_right ht2) le_rfl)
  let M : ℝ := (eLpNorm y ⊤ (volume.restrict (Ioo 0 (t / 2)))).toReal
  have hae : ∀ᵐ s ∂volume.restrict (Ioo 0 (t / 2)), ‖y s‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := y) (μ := volume.restrict (Ioo 0 (t / 2)))] with s hs
    rw [← eLpNorm_exponent_top hy_sub.aestronglyMeasurable, ← ofReal_norm] at hs
    have hle := ENNReal.toReal_mono hy_sub.eLpNorm_lt_top.ne hs
    rwa [ENNReal.toReal_ofReal (norm_nonneg (y s))] at hle
  have hcont_sub : ContinuousOn y (Ioo 0 (t / 2)) :=
    hcont.mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right ht2))
  have hbdd : BddAbove ((fun s ↦ ‖y s‖) '' Ioo 0 (t / 2)) := ⟨M, fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ by
    by_contra hgt; push Not at hgt
    have hnull := ae_iff.mp hae
    rw [Measure.restrict_apply' measurableSet_Ioo, inter_comm] at hnull
    simp only [not_le] at hnull
    exact ((hcont_sub.norm.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi).measure_pos volume
      ⟨s, hs, hgt⟩).ne' hnull⟩
  exact marchaudCaputoZeroIntegrable_of_bddAbove_of_lipschitzOnWith hα0 hα1 ht.1
    (hcont_sub.aestronglyMeasurable measurableSet_Ioo) hbdd hK

/-- Existence of a right limit at $0^+$ combined with continuity on $(0, T]$ and local
$\beta$-Hölder regularity ($\beta > \alpha$) implies `MarchaudCaputoZeroIntegrable α y t` on
`(0, T]`. -/
theorem marchaudCaputoZeroIntegrable_of_limZero_holder {T α : ℝ} {y : ℝ → E} {L : E}
    (hα0 : 0 < α) (hlim : Tendsto y (𝓝[>] 0) (𝓝 L)) (hcont : ContinuousOn y (Ioc 0 T))
    (hhold : ∀ ε t, 0 < ε → ε < t → t ≤ T →
      ∃ C β : ℝ≥0, α < (β : ℝ) ∧ HolderOnWith C β y (Icc ε t))
    {t : ℝ} (ht : t ∈ Ioc 0 T) : MarchaudCaputoZeroIntegrable α y t := by
  obtain ⟨C, β, hαβ, hh⟩ := hhold (t / 2) t (half_pos ht.1) (half_lt_self ht.1) ht.2
  exact marchaudCaputoZeroIntegrable_of_tendsto_of_holderOnWith hα0 hαβ ht.1 hlim
    (hcont.mono (Ioc_subset_Ioc_right ht.2)) hh

end RegularityAndRemarks

/-! ### Section 2.2: Tilted Minimum Core, Comparison Principles, and Uniqueness -/

section ComparisonPrinciples

/-- At a tilted negative minimum `t₀ ∈ (0, T]` where `exp (-t₀) * w t₀ ≤ exp (-s) * w s` on
`(0, t₀]` and `w 0 ≥ 0`, the multiterm Caputo derivative `multitermCaputoDeriv α q w t₀` is
strictly negative. -/
theorem multitermCaputoDeriv_neg_of_tilted_isMin {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t)
    {w : ℝ → ℝ} (hw0 : 0 ≤ w 0) {L : ℝ} (hL : Tendsto w (𝓝[>] 0) (𝓝 L))
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K w (Icc ε t))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioc 0 T) (hw_t₀_neg : w t₀ < 0)
    (hderiv : α 0 = 1 → ∃ d, HasDerivWithinAt w d (Iic t₀) t₀)
    (hmin : ∀ s ∈ Ioc 0 t₀, Real.exp (-t₀) * w t₀ ≤ Real.exp (-s) * w s) :
    multitermCaputoDeriv α q w t₀ < 0 := by
  let wHat : ℝ → ℝ := fun s ↦ Real.exp (-s) * w s
  have hwHat_t₀_neg : wHat t₀ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hw_t₀_neg
  have hw_cont : ContinuousOn w (Ioc 0 T) := continuousOn_Ioc_of_locally_lipschitz hlip
  have hneg_all : ∀ i : Fin (n + 1), timeFracDeriv (α i) w t₀ < 0 := fun i ↦ by
    by_cases hαi : α i = 1
    · obtain ⟨d, hd⟩ :=
        hderiv (le_antisymm hα_le (hαi ▸ hα_anti.antitone (Fin.zero_le i)))
      rw [hαi, timeFracDeriv_one, hd.derivWithin (uniqueDiffWithinAt_Iic t₀)]
      have hd_exp : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t₀))
          (Iic t₀) t₀ := by
        simpa [Function.comp_def] using
          ((Real.hasDerivAt_exp (-t₀)).comp t₀ (hasDerivAt_id t₀).neg).hasDerivWithinAt
      have hloc : IsLocalMinOn wHat (Iic t₀) t₀ := by
        filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht₀.1))
          self_mem_nhdsWithin] with s hs
        exact hmin s ⟨hs.1, hs.2⟩
      have hnonpos := hloc.hasDerivWithinAt_Iic_nonpos (hd_exp.mul hd)
      have hsub_le : d - w t₀ ≤ 0 := nonpos_of_mul_nonpos_right
        (by linarith : Real.exp (-t₀) * (d - w t₀) ≤ 0) (Real.exp_pos _)
      linarith
    · have hαi_lt : α i < 1 := lt_of_le_of_ne ((hα_anti.antitone (Fin.zero_le i)).trans hα_le) hαi
      obtain ⟨K, hK⟩ := hlip (t₀ / 2) t₀ (half_pos ht₀.1) (half_lt_self ht₀.1) ht₀.2
      rw [timeFracDeriv_of_ne_one hαi]
      exact marchaudCaputoZeroDeriv_neg_of_tilted_isMin (hα_pos i) hαi_lt ht₀.1 zero_lt_one
        (marchaudCaputoZeroIntegrable_of_tendsto_of_lipschitzOnWith (hα_pos i) hαi_lt ht₀.1 hL
          (hw_cont.mono (Ioc_subset_Ioc_right ht₀.2)) hK)
        (by simpa [wHat] using hwHat_t₀_neg) hw0
        (fun s hs ↦ by simpa [wHat] using hmin s ⟨hs.1, hs.2.le⟩)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (n + 1), 0 < q i₀ t₀ := by
    by_contra hall; push Not at hall; linarith [hq_sum t₀ ht₀,
      Finset.sum_eq_zero fun i (_ : i ∈ Finset.univ) ↦ le_antisymm (hall i) (hq_nn i t₀ ht₀)]
  rw [multitermCaputoDeriv_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  exact add_neg_of_neg_of_nonpos
    (by simpa [smul_eq_mul] using mul_neg_of_pos_of_neg hi₀ (hneg_all i₀))
    (Finset.sum_nonpos fun i _ ↦ by
      simpa [smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos (hq_nn i t₀ ht₀) (hneg_all i).le)

/-- **Tilted-minimum comparison core**: for $0 < \alpha_\ell < \dots < \alpha_1 \le 1$,
$q_i \ge 0$ with $\sum_i q_i > 0$ on $(0, T]$, and $\lambda \ge 0$, if $w(0) \ge 0$,
$\lim_{t \to 0^+} w(t) \ge 0$ exists, $w$ is locally Lipschitz on $(0, T]$, $w$ is left
differentiable at points where $w(t) < 0$ when $\alpha_1 = 1$, and
$(D_t^{\bar\alpha} + \lambda) w \ge 0$ on $(0, T]$, then $w \ge 0$ on $(0, T]$. -/
theorem comparison_of_tilted_min {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ℝ → ℝ} (hw0 : 0 ≤ w 0) (hlim : ∃ L ≥ 0, Tendsto w (𝓝[>] 0) (𝓝 L))
    (hlip : ∀ ε t, 0 < ε → ε < t → t ≤ T → ∃ K : ℝ≥0, LipschitzOnWith K w (Icc ε t))
    (hderiv : ∀ t ∈ Ioc 0 T, α 0 = 1 → w t < 0 → ∃ d, HasDerivWithinAt w d (Iic t) t)
    (hineq : ∀ t ∈ Ioc 0 T, 0 ≤ multitermCaputoDeriv α q w t + lam * w t) :
    ∀ t ∈ Ioc 0 T, 0 ≤ w t := by
  by_contra hnot; push Not at hnot; obtain ⟨t₁, ht₁, hwt₁⟩ := hnot; obtain ⟨L, hL_nn, hL⟩ := hlim
  let wHat : ℝ → ℝ := fun s ↦ Real.exp (-s) * w s
  have hwHat_t₁ : wHat t₁ < 0 := mul_neg_of_pos_of_neg (Real.exp_pos _) hwt₁
  have hexp0 : Tendsto (fun s : ℝ ↦ Real.exp (-s)) (𝓝[>] 0) (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.comp
      (continuous_neg.continuousAt (x := (0 : ℝ)))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨δ₁, hδ₁_pos, hball₁⟩ := Metric.mem_nhdsWithin_iff.mp
    (((by simpa [wHat, one_mul] using hexp0.mul hL : Tendsto wHat (𝓝[>] 0) (𝓝 L))).eventually
      (Ioi_mem_nhds (hwHat_t₁.trans_le hL_nn)))
  let δ : ℝ := min δ₁ t₁
  have hδ_pos : 0 < δ := lt_min hδ₁_pos ht₁.1; have hδ_t₁ : δ ≤ t₁ := min_le_right _ _
  have hw_cont : ContinuousOn w (Ioc 0 T) := continuousOn_Ioc_of_locally_lipschitz hlip
  obtain ⟨t₀, ht₀_Icc, ht₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨t₁, hδ_t₁, ht₁.2⟩
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      (hw_cont.mono fun s hs ↦ ⟨hδ_pos.trans_le hs.1, hs.2⟩) : ContinuousOn wHat (Icc δ T))
  have ht₀ : t₀ ∈ Ioc 0 T := ⟨hδ_pos.trans_le ht₀_Icc.1, ht₀_Icc.2⟩
  have hwHat_t₀_neg : wHat t₀ < 0 := (ht₀_min ⟨hδ_t₁, ht₁.2⟩).trans_lt hwHat_t₁
  have hw_t₀_neg : w t₀ < 0 := (mul_neg_iff.mp hwHat_t₀_neg).elim
    (fun h ↦ h.2) (fun h ↦ absurd h.1 (not_lt_of_gt (Real.exp_pos _)))
  have hwHat_all : ∀ s ∈ Ioc 0 T, wHat t₀ ≤ wHat s := fun s hs ↦ by
    rcases lt_or_ge s δ with hsδ | hsδ
    · exact ((ht₀_min ⟨hδ_t₁, ht₁.2⟩).trans_lt (hball₁ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hsδ.trans_le (min_le_left _ _), hs.1⟩)).le
    · exact ht₀_min ⟨hsδ, hs.2⟩
  have hsum_neg := multitermCaputoDeriv_neg_of_tilted_isMin hα_anti hα_pos hα_le hq_nn hq_sum
    hw0 hL hlip ht₀ hw_t₀_neg (fun h1 ↦ hderiv t₀ ht₀ h1 hw_t₀_neg)
    fun s hs ↦ hwHat_all s ⟨hs.1, hs.2.trans ht₀.2⟩
  linarith [hineq t₀ ht₀, mul_nonpos_of_nonneg_of_nonpos hlam hw_t₀_neg.le]

/-- **Comparison principle for the multiterm initial-value problem (differential inequality
form)**: under `TimeContLipOn T (α 0) w`, `0 ≤ w 0`, and
`0 ≤ multitermCaputoDeriv α q w t + lam * w t` on `(0, T]`, one has `0 ≤ w t` on `[0, T]`. -/
theorem lem_v0w0_le {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w) (hw0 : 0 ≤ w 0)
    (hineq : ∀ t ∈ Ioc 0 T, 0 ≤ multitermCaputoDeriv α q w t + lam * w t) :
    ∀ t ∈ Icc 0 T, 0 ≤ w t := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact hw0
  · have hT : 0 < T := ht0.trans_le ht.2
    rw [timeContLipOn_iff] at hw; rcases hw with ⟨hc, hlip, hd⟩
    refine comparison_of_tilted_min hα_anti hα_pos hα_le hq_nn hq_sum hlam hw0
      ⟨w 0, hw0, (hc 0 ⟨le_rfl, hT.le⟩).mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioc_mem_nhdsGT hT) Ioc_subset_Icc_self))⟩
      hlip (fun s hs hα1 _ ↦ ?_) hineq t ⟨ht0, ht.2⟩
    obtain ⟨w', hw'⟩ := hd hα1
    exact ⟨w' s, (hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn hlip hw' hs).1⟩

/-- **Comparison principle for the multiterm initial-value problem (equation form)**: if `w`
satisfies `TimeContLipOn T (α 0) w`, `w 0 = w₀ ≥ 0`, `v ≥ 0` on `(0, T]`, and
`multitermCaputoDeriv α q w t + lam * w t = v t` on `(0, T]`, then `0 ≤ w t` on `[0, T]`. -/
theorem lem_v0w0 {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam w₀ : ℝ} (hlam : 0 ≤ lam) (hw₀ : 0 ≤ w₀)
    {w v : ℝ → ℝ} (hw : TimeContLipOn T (α 0) w) (hw_init : w 0 = w₀)
    (hv_nn : ∀ t ∈ Ioc 0 T, 0 ≤ v t)
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) :
    ∀ t ∈ Icc 0 T, 0 ≤ w t :=
  lem_v0w0_le hα_anti hα_pos hα_le hq_nn hq_sum hlam hw (hw_init ▸ hw₀)
    fun t ht ↦ (hivp t ht).symm ▸ hv_nn t ht

/-- **Weakened comparison principle with right limit at $0^+$ (inequality form)**: replacing
continuity at $0$ by `TimeLimZeroLipOn` with a nonnegative right limit
`∃ L ≥ 0, Tendsto w (𝓝[>] 0) (𝓝 L)` and `0 ≤ w 0` yields `0 ≤ w t` on `(0, T]`. -/
theorem cor_wnotcont_le {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam : ℝ} (hlam : 0 ≤ lam)
    {w : ℝ → ℝ} (hw : TimeLimZeroLipOn T (α 0) w) (hw0 : 0 ≤ w 0)
    (hlim : ∃ L ≥ 0, Tendsto w (𝓝[>] 0) (𝓝 L))
    (hineq : ∀ t ∈ Ioc 0 T, 0 ≤ multitermCaputoDeriv α q w t + lam * w t) :
    ∀ t ∈ Ioc 0 T, 0 ≤ w t := by
  rw [timeLimZeroLipOn_iff] at hw; rcases hw with ⟨_, hlip, hd⟩
  refine comparison_of_tilted_min hα_anti hα_pos hα_le hq_nn hq_sum hlam hw0 hlim hlip
    (fun s hs hα1 _ ↦ ?_) hineq
  obtain ⟨w', hw'⟩ := hd hα1
  exact ⟨w' s, (hasDerivWithinAt_Iic_of_hasLeftContWeakDerivOn hlip hw' hs).1⟩

/-- **Weakened comparison principle with right limit at $0^+$ (equation form)**: if `w` satisfies
`TimeLimZeroLipOn T (α 0) w`, `w 0 = w₀ ≥ 0`, `∃ L ≥ 0, Tendsto w (𝓝[>] 0) (𝓝 L)`, `v ≥ 0` on
`(0, T]`, and `multitermCaputoDeriv α q w t + lam * w t = v t` on `(0, T]`, then `0 ≤ w t` on
`(0, T]`. -/
theorem cor_wnotcont {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam w₀ : ℝ} (hlam : 0 ≤ lam) (hw₀ : 0 ≤ w₀)
    {w v : ℝ → ℝ} (hw : TimeLimZeroLipOn T (α 0) w) (hw_init : w 0 = w₀)
    (hlim : ∃ L ≥ 0, Tendsto w (𝓝[>] 0) (𝓝 L)) (hv_nn : ∀ t ∈ Ioc 0 T, 0 ≤ v t)
    (hivp : ∀ t ∈ Ioc 0 T, multitermCaputoDeriv α q w t + lam * w t = v t) :
    ∀ t ∈ Ioc 0 T, 0 ≤ w t :=
  cor_wnotcont_le hα_anti hα_pos hα_le hq_nn hq_sum hlam hw (hw_init ▸ hw₀) hlim
    fun t ht ↦ (hivp t ht).symm ▸ hv_nn t ht

/-- **Uniqueness of solutions to the multiterm initial-value problem**: any two `TimeContLipOn`
solutions on `[0, T]` with the same initial value at `0` and the same right-hand side on `(0, T]`
coincide on `[0, T]`. -/
theorem ivp_unique {n : ℕ} {T : ℝ} {α : Fin (n + 1) → ℝ}
    (hα_anti : StrictAnti α) (hα_pos : ∀ i, 0 < α i) (hα_le : α 0 ≤ 1)
    {q : Fin (n + 1) → ℝ → ℝ} (hq_nn : ∀ i, ∀ t ∈ Ioc 0 T, 0 ≤ q i t)
    (hq_sum : ∀ t ∈ Ioc 0 T, 0 < ∑ i, q i t) {lam : ℝ} (hlam : 0 ≤ lam)
    {w₁ w₂ : ℝ → ℝ} (hw₁ : TimeContLipOn T (α 0) w₁) (hw₂ : TimeContLipOn T (α 0) w₂)
    (h0 : w₁ 0 = w₂ 0)
    (heq : ∀ t ∈ Ioc 0 T,
      multitermCaputoDeriv α q w₁ t + lam * w₁ t = multitermCaputoDeriv α q w₂ t + lam * w₂ t) :
    EqOn w₁ w₂ (Icc 0 T) := fun t ht ↦ by
  rcases ht.1.eq_or_lt with rfl | ht0
  · exact h0
  · have hT : 0 < T := ht0.trans_le ht.2
    have hstep (u₁ u₂ : ℝ → ℝ) (hu₁ : TimeContLipOn T (α 0) u₁) (hu₂ : TimeContLipOn T (α 0) u₂)
        (hu0 : u₁ 0 = u₂ 0) (hueq : ∀ s ∈ Ioc 0 T,
          multitermCaputoDeriv α q u₁ s + lam * u₁ s =
            multitermCaputoDeriv α q u₂ s + lam * u₂ s) : 0 ≤ (u₁ - u₂) t :=
      lem_v0w0_le hα_anti hα_pos hα_le hq_nn hq_sum hlam (hu₁.sub hu₂) (by simp [hu0])
        (fun s hs ↦ by
          rw [(hu₁.toTimeBoundedLipOn hT).multitermCaputoDeriv_sub hα_anti hα_pos hα_le q
            (hu₂.toTimeBoundedLipOn hT) hs]; dsimp only [Pi.sub_apply]; linarith [hueq s hs]) t ht
    have hle₁ := hstep w₁ w₂ hw₁ hw₂ h0 heq
    have hle₂ := hstep w₂ w₁ hw₂ hw₁ h0.symm fun s hs ↦ (heq s hs).symm
    dsimp only [Pi.sub_apply] at hle₁ hle₂; linarith

end ComparisonPrinciples

end Papers.arxiv_2202_13357
