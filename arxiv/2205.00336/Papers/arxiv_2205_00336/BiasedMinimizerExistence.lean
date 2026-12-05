module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alton Barbehenn, Sihai Dave Zhao, "A
   nonparametric regression alternative to empirical Bayes approaches to simultaneous
   estimation", arXiv:2205.00336, https://arxiv.org/abs/2205.00336. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00336.Defs

import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2205_00336.ConcentrationAndRademacher
import Papers.arxiv_2205_00336.ExtendedStein
import Papers.arxiv_2205_00336.PwcPenaltyBounds
import Papers.arxiv_2205_00336.RationalStepApprox

/-!
# Exact Minimizer Existence, Sample Stability, and Measurability for Biased Risk Minimization

Proves Helly-type sequential compactness on bounded monotone (`classD0`) and bounded total-variation
(`classC0`) function classes, continuity of the biased risk functional `biasedRisk σ h · x` under
bounded pointwise and Lebesgue-a.e. convergence, exact minimizer existence
(`exists_isBiasedD0Minimizer` and `exists_isBiasedC0Minimizer`), sample strong convexity
(`biasedRisk_sub_minimizer_ge_sq_of_mem_classC0`, `biasedRisk_sub_minimizer_ge_sq_of_mem_classD0`),
and automatic `AEStronglyMeasurable` regularity of exact `IsBiasedD0Minimizer` and
`IsBiasedC0Minimizer` oracle losses, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_00336.exists_subseq_tendsto_of_monotone_bounded`,
  `Papers.arxiv_2205_00336.exists_subseq_tendsto_of_bv_bounded`: Helly selection theorems for
  uniformly bounded monotone and bounded-variation sequences preserving values on a prescribed
  finite sample `x` and Lebesgue-almost everywhere.
- `Papers.arxiv_2205_00336.tendsto_biasedRisk_of_ae_tendsto`: dominated-convergence continuity of
  `biasedRisk σ h · x` via integration by parts against `kdeEst h x`.
- `Papers.arxiv_2205_00336.exists_isBiasedD0Minimizer`,
  `Papers.arxiv_2205_00336.exists_isBiasedC0Minimizer`: exact existence of global biased-risk
  minimizers in `classD0` and `classC0`.
- `Papers.arxiv_2205_00336.biasedRisk_sub_minimizer_ge_sq_of_mem_classC0`,
  `Papers.arxiv_2205_00336.biasedRisk_sub_minimizer_ge_sq_of_mem_classD0`: sample strong
  convexity of `biasedRisk` around exact minimizers on `classC0` and `classD0`.
- `Papers.arxiv_2205_00336.aestronglyMeasurable_oracleLoss_of_isBiasedD0Minimizer`,
  `Papers.arxiv_2205_00336.aestronglyMeasurable_oracleLoss_of_isBiasedC0Minimizer`: automatic
  a.e.-strong measurability of `oracleLoss` for arbitrary exact `classD0` and `classC0` minimizers.

## Source correspondence

Supports `\eqref{eq-estimator0}`, Theorem `\ref{thrm-pwc-rate}`, and Corollary
`\ref{corollary-pwc-rate}` in `paper.tex` (lines 289–349) and
`supplement.tex` (lines 714–960).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_00336

/-! ### 1. Helly's Selection Theorem for Bounded Monotone and BV Sequences -/

section HellySelection

/-- Helly's selection theorem for uniformly bounded monotone functions: given a sequence
$u_k : \mathbb{R} \to [L, U]$ of monotone non-decreasing functions and a finite sample
$x : \mathrm{Fin}\,n \to \mathbb{R}$, there exist a subsequence $u_{\varphi(k)}$, a monotone
non-decreasing limit $\tilde{d} : \mathbb{R} \to [L, U]$, and a countable exceptional set
$E \subset \mathbb{R}$ disjoint from $\mathrm{range}(x)$ such that
$u_{\varphi(k)}(x_i) \to \tilde{d}(x_i)$ for all $i$ and $u_{\varphi(k)}(t) \to \tilde{d}(t)$ for
all $t \notin E$ (hence Lebesgue-almost everywhere). -/
theorem exists_subseq_tendsto_of_monotone_bounded {L U : ℝ} {n : ℕ} (x : Fin n → ℝ)
    {u : ℕ → ℝ → ℝ} (hu_bd : ∀ k t, u k t ∈ Set.Icc L U) (hu_mono : ∀ k, Monotone (u k)) :
    ∃ (dTil : ℝ → ℝ) (φ : ℕ → ℕ) (E : Set ℝ),
      StrictMono φ ∧ E.Countable ∧
      (∀ t, dTil t ∈ Set.Icc L U) ∧ Monotone dTil ∧
      (∀ i : Fin n, Tendsto (fun k ↦ u (φ k) (x i)) atTop (nhds (dTil (x i)))) ∧
      (∀ t ∉ E, Tendsto (fun k ↦ u (φ k) t) atTop (nhds (dTil t))) := by
  classical
  let S : Set ℝ := Set.range (Rat.cast : ℚ → ℝ) ∪ Set.range x
  have hS_count : S.Countable := (Set.countable_range _).union (Set.countable_range _)
  have : Countable S := hS_count.to_subtype
  have hS_dense : Dense S := Rat.denseRange_cast.mono Set.subset_union_left
  let K : Set (S → ℝ) := {f | ∀ s : S, f s ∈ Set.Icc L U}
  have hK_cpct : IsCompact K := isCompact_pi_infinite fun _ ↦ isCompact_Icc
  have hu_mem : ∀ k : ℕ, (fun s : S ↦ u k s.1) ∈ K := fun k s ↦ hu_bd k s.1
  obtain ⟨gS, hgS_mem, φ, hφ_mono, hφ_lim⟩ := hK_cpct.isSeqCompact hu_mem
  have hgS_lim : ∀ s : S, Tendsto (fun k ↦ u (φ k) s.1) atTop (nhds (gS s)) := fun s ↦
    (tendsto_pi_nhds.mp hφ_lim) s
  have hgS_mono : Monotone gS := fun s₁ s₂ hs ↦
    le_of_tendsto_of_tendsto' (hgS_lim s₁) (hgS_lim s₂) fun k ↦ hu_mono (φ k) hs
  let dStar : ℝ → ℝ := fun t ↦ sInf (gS '' {s : S | t < (s : ℝ)})
  have hdStar_ne : ∀ t : ℝ, (gS '' {s : S | t < (s : ℝ)}).Nonempty := fun t ↦ by
    obtain ⟨y, hyS, hty, _⟩ := hS_dense.exists_between (lt_add_one t)
    exact ⟨gS ⟨y, hyS⟩, ⟨y, hyS⟩, hty, rfl⟩
  have hdStar_bddBelow : ∀ t : ℝ, BddBelow (gS '' {s : S | t < (s : ℝ)}) := fun t ↦
    ⟨L, by rintro _ ⟨s, _, rfl⟩; exact (hgS_mem s).1⟩
  have hdStar_mem : ∀ t : ℝ, dStar t ∈ Set.Icc L U := fun t ↦ by
    refine ⟨le_csInf (hdStar_ne t) (by rintro _ ⟨s, _, rfl⟩; exact (hgS_mem s).1), ?_⟩
    obtain ⟨_, ⟨s, hs, rfl⟩⟩ := hdStar_ne t
    exact (csInf_le (hdStar_bddBelow t) ⟨s, hs, rfl⟩).trans (hgS_mem s).2
  have hdStar_mono : Monotone dStar := fun t₁ t₂ ht ↦
    csInf_le_csInf (hdStar_bddBelow t₁) (hdStar_ne t₂)
      (Set.image_mono fun _ hs ↦ lt_of_le_of_lt ht hs)
  have hdStar_le_gS : ∀ {t : ℝ} {s : S}, t < s.1 → dStar t ≤ gS s := fun {t s} hts ↦
    csInf_le (hdStar_bddBelow t) ⟨s, hts, rfl⟩
  have gS_le_hdStar : ∀ {s : S} {t : ℝ}, s.1 ≤ t → gS s ≤ dStar t := fun {s t} hst ↦
    le_csInf (hdStar_ne t) (by rintro _ ⟨s', hs', rfl⟩; exact hgS_mono (hst.trans hs'.le))
  have hcont_lim : ∀ {t : ℝ}, ContinuousAt dStar t →
      Tendsto (fun k ↦ u (φ k) t) atTop (nhds (dStar t)) := fun {t} hc ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ_dist⟩ := Metric.continuousAt_iff.mp hc (ε / 2) (half_pos hε)
    obtain ⟨s₁, hs₁S, hs₁_lo, hs₁_hi⟩ := hS_dense.exists_between (sub_lt_self t hδ_pos)
    obtain ⟨s₀, hs₀S, hs₀_lo, hs₀_hi⟩ := hS_dense.exists_between hs₁_lo
    obtain ⟨s₂, hs₂S, hs₂_lo, hs₂_hi⟩ := hS_dense.exists_between (lt_add_of_pos_right t hδ_pos)
    have h0_dist : dist s₀ t < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have h2_dist : dist s₂ t < δ := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    have h0_lt : dStar t - ε / 2 < dStar s₀ := by
      have hd0 := hδ_dist h0_dist; rw [Real.dist_eq, abs_lt] at hd0; linarith [hd0.1]
    have h2_gt : dStar s₂ < dStar t + ε / 2 := by
      have hd2 := hδ_dist h2_dist; rw [Real.dist_eq, abs_lt] at hd2; linarith [hd2.2]
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp (hgS_lim ⟨s₁, hs₁S⟩) (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hgS_lim ⟨s₂, hs₂S⟩) (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
    have h1k := abs_lt.mp (Real.dist_eq _ _ ▸ hN₁ k ((le_max_left _ _).trans hk))
    have h2k := abs_lt.mp (Real.dist_eq _ _ ▸ hN₂ k ((le_max_right _ _).trans hk))
    have hmono_k1 : u (φ k) s₁ ≤ u (φ k) t := hu_mono (φ k) hs₁_hi.le
    have hmono_k2 : u (φ k) t ≤ u (φ k) s₂ := hu_mono (φ k) hs₂_lo.le
    have hd0_le : dStar s₀ ≤ gS ⟨s₁, hs₁S⟩ := hdStar_le_gS hs₀_hi
    have hg2_le : gS ⟨s₂, hs₂S⟩ ≤ dStar s₂ := gS_le_hdStar le_rfl
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [h1k.1], by linarith [h2k.2]⟩
  let dTil : ℝ → ℝ := fun t ↦ if h : t ∈ S then gS ⟨t, h⟩ else dStar t
  let E : Set ℝ := {t | ¬ ContinuousAt dStar t} \ S
  refine ⟨dTil, φ, E, hφ_mono,
    (Set.countable_coe_iff.mp hdStar_mono.countable_not_continuousAt).mono Set.sdiff_subset,
    fun t ↦ ?_, fun t₁ t₂ ht ↦ ?_, fun i ↦ ?_, fun t htE ↦ ?_⟩
  · dsimp only [dTil]
    split_ifs with h
    · exact hgS_mem ⟨t, h⟩
    · exact hdStar_mem t
  · dsimp only [dTil]
    split_ifs with h₁ h₂ h₂
    · exact hgS_mono ht
    · exact gS_le_hdStar ht
    · exact hdStar_le_gS (lt_of_le_of_ne ht fun heq ↦ h₁ (heq ▸ h₂))
    · exact hdStar_mono ht
  · have hxi : x i ∈ S := Or.inr ⟨i, rfl⟩
    have hd_eq : dTil (x i) = gS ⟨x i, hxi⟩ := dite_eq_left hxi
    rw [hd_eq]
    exact hgS_lim ⟨x i, hxi⟩
  · by_cases htS : t ∈ S
    · have hd_eq : dTil t = gS ⟨t, htS⟩ := dite_eq_left htS
      rw [hd_eq]
      exact hgS_lim ⟨t, htS⟩
    · have hc : ContinuousAt dStar t := by
        by_contra hnc
        exact htE ⟨hnc, htS⟩
      have hd_eq : dTil t = dStar t := dite_eq_right htS
      rw [hd_eq]
      exact hcont_lim hc

private lemma dist_le_sub_eVariationOn_Iic {f : ℝ → ℝ} {Λ : ℝ}
    (hf_var : eVariationOn f Set.univ ≤ ENNReal.ofReal Λ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    |f t₂ - f t₁| ≤
      (eVariationOn f (Set.Iic t₂)).toReal - (eVariationOn f (Set.Iic t₁)).toReal := by
  have hunion : Set.Iic t₁ ∪ Set.Icc t₁ t₂ = Set.Iic t₂ := by
    ext z
    simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
    refine ⟨fun h ↦ by rcases h with h | ⟨_, h⟩ <;> linarith, fun h ↦ ?_⟩
    by_cases h1 : z ≤ t₁
    · exact Or.inl h1
    · exact Or.inr ⟨by linarith, h⟩
  have hadd : eVariationOn f (Set.Iic t₂) =
      eVariationOn f (Set.Iic t₁) + eVariationOn f (Set.Icc t₁ t₂) := by
    rw [← hunion]
    exact eVariationOn.union f isGreatest_Iic (isLeast_Icc ht)
  have hfin2 : eVariationOn f (Set.Iic t₂) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((eVariationOn.mono f (Set.subset_univ _)).trans hf_var)
  have hfin1 : eVariationOn f (Set.Iic t₁) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2 (eVariationOn.mono f (Set.Iic_subset_Iic.mpr ht))
  have hfin12 : eVariationOn f (Set.Icc t₁ t₂) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin2 (eVariationOn.mono f Set.Icc_subset_Iic_self)
  have hed : edist (f t₂) (f t₁) ≤ eVariationOn f (Set.Icc t₁ t₂) :=
    eVariationOn.edist_le f (Set.right_mem_Icc.mpr ht) (Set.left_mem_Icc.mpr ht)
  have hreal_ed : |f t₂ - f t₁| ≤ (eVariationOn f (Set.Icc t₁ t₂)).toReal := by
    simpa [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin12 hed
  have hreal_add : (eVariationOn f (Set.Iic t₂)).toReal =
      (eVariationOn f (Set.Iic t₁)).toReal + (eVariationOn f (Set.Icc t₁ t₂)).toReal := by
    rw [hadd, ENNReal.toReal_add hfin1 hfin12]
  linarith

private lemma abs_min_const_sub_le (U a b : ℝ) : |min U a - min U b| ≤ |a - b| := by
  have hab := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rcases le_total U a with ha | ha <;> rcases le_total U b with hb | hb
  · simp [min_eq_left ha, min_eq_left hb]
  · rw [min_eq_left ha, min_eq_right hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right ha, min_eq_left hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [min_eq_right ha, min_eq_right hb]

private lemma abs_max_const_sub_le (L a b : ℝ) : |max L a - max L b| ≤ |a - b| := by
  have hab := abs_le.mp (le_rfl : |a - b| ≤ |a - b|)
  rcases le_total L a with ha | ha <;> rcases le_total L b with hb | hb
  · rw [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · rw [max_eq_left ha, max_eq_right hb, abs_le]; exact ⟨by linarith, by linarith⟩
  · simp [max_eq_left ha, max_eq_left hb]

private lemma abs_clamp_sub_le (L U a b : ℝ) :
    |max L (min U a) - max L (min U b)| ≤ |a - b| :=
  (abs_max_const_sub_le L _ _).trans (abs_min_const_sub_le U a b)

/-- Helly's selection theorem for uniformly bounded BV functions (via Jordan decomposition):
given $u_k : \mathbb{R} \to [L, U]$ with $\mathrm{TV}(u_k) \le \Lambda$ and a finite sample
$x : \mathrm{Fin}\,n \to \mathbb{R}$, there exist a subsequence $u_{\varphi(k)}$ and a limit
$\tilde{d} : \mathbb{R} \to [L, U]$ with $\mathrm{TV}(\tilde{d}) \le \Lambda$ such that
$u_{\varphi(k)}(x_i) \to \tilde{d}(x_i)$ for all $i$ and $u_{\varphi(k)}(t) \to \tilde{d}(t)$
Lebesgue-almost everywhere. -/
theorem exists_subseq_tendsto_of_bv_bounded {L U Λ : ℝ} (hΛ : 0 ≤ Λ) {n : ℕ} (x : Fin n → ℝ)
    {u : ℕ → ℝ → ℝ} (hu_bd : ∀ k t, u k t ∈ Set.Icc L U)
    (hu_var : ∀ k, eVariationOn (u k) Set.univ ≤ ENNReal.ofReal Λ) :
    ∃ (dTil : ℝ → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ t, dTil t ∈ Set.Icc L U) ∧
      eVariationOn dTil Set.univ ≤ ENNReal.ofReal Λ ∧
      (∀ i : Fin n, Tendsto (fun k ↦ u (φ k) (x i)) atTop (nhds (dTil (x i)))) ∧
      (∀ᵐ t ∂volume, Tendsto (fun k ↦ u (φ k) t) atTop (nhds (dTil t))) := by
  have hLU : L ≤ U := (hu_bd 0 0).1.trans (hu_bd 0 0).2
  let V : ℕ → ℝ → ℝ := fun k t ↦ (eVariationOn (u k) (Set.Iic t)).toReal
  have hV_bd : ∀ k t, V k t ∈ Set.Icc 0 Λ := fun k t ↦ by
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hle : eVariationOn (u k) (Set.Iic t) ≤ ENNReal.ofReal Λ :=
      (eVariationOn.mono (u k) (Set.subset_univ _)).trans (hu_var k)
    simpa [ENNReal.toReal_ofReal hΛ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  let p : ℕ → ℝ → ℝ := fun k t ↦ (V k t + u k t) / 2
  let q : ℕ → ℝ → ℝ := fun k t ↦ (V k t - u k t) / 2
  have hp_bd : ∀ k t, p k t ∈ Set.Icc (L / 2) ((Λ + U) / 2) := fun k t ↦
    ⟨by dsimp only [p]; linarith [(hV_bd k t).1, (hu_bd k t).1],
      by dsimp only [p]; linarith [(hV_bd k t).2, (hu_bd k t).2]⟩
  have hq_bd : ∀ k t, q k t ∈ Set.Icc (-U / 2) ((Λ - L) / 2) := fun k t ↦
    ⟨by dsimp only [q]; linarith [(hV_bd k t).1, (hu_bd k t).2],
      by dsimp only [q]; linarith [(hV_bd k t).2, (hu_bd k t).1]⟩
  have hp_mono : ∀ k, Monotone (p k) := fun k t₁ t₂ ht ↦ by
    have hdiff := abs_le.mp (dist_le_sub_eVariationOn_Iic (hu_var k) ht)
    dsimp only [p, V]; linarith [hdiff.1]
  have hq_mono : ∀ k, Monotone (q k) := fun k t₁ t₂ ht ↦ by
    have hdiff := abs_le.mp (dist_le_sub_eVariationOn_Iic (hu_var k) ht)
    dsimp only [q, V]; linarith [hdiff.2]
  obtain ⟨pTil, φ₁, E₁, hφ₁, hE₁, _, hpTil_mono, hp_x, hp_ae⟩ :=
    exists_subseq_tendsto_of_monotone_bounded x hp_bd hp_mono
  obtain ⟨qTil, φ₂, E₂, hφ₂, hE₂, _, hqTil_mono, hq_x, hq_ae⟩ :=
    exists_subseq_tendsto_of_monotone_bounded x (u := fun k ↦ q (φ₁ k))
      (fun k t ↦ hq_bd (φ₁ k) t) (fun k ↦ hq_mono (φ₁ k))
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  let E : Set ℝ := E₁ ∪ E₂
  let dRaw : ℝ → ℝ := fun t ↦ pTil t - qTil t
  let W : ℝ → ℝ := fun t ↦ pTil t + qTil t
  have hW_mono : Monotone W := hpTil_mono.add hqTil_mono
  have hE_null : volume E = 0 := (hE₁.union hE₂).measure_zero volume
  have hdRaw_lim : ∀ t ∉ E, Tendsto (fun k ↦ u (φ k) t) atTop (nhds (dRaw t)) := fun t htE ↦ by
    have heq : (fun k ↦ u (φ k) t) = fun k ↦ p (φ₁ (φ₂ k)) t - q (φ₁ (φ₂ k)) t :=
      funext fun k ↦ by dsimp [p, q, φ]; ring
    rw [heq]
    exact ((hp_ae t fun h ↦ htE (Or.inl h)).comp hφ₂.tendsto_atTop).sub
      (hq_ae t fun h ↦ htE (Or.inr h))
  have hdRaw_x : ∀ i : Fin n, Tendsto (fun k ↦ u (φ k) (x i)) atTop (nhds (dRaw (x i))) :=
    fun i ↦ by
      have heq : (fun k ↦ u (φ k) (x i)) = fun k ↦ p (φ₁ (φ₂ k)) (x i) - q (φ₁ (φ₂ k)) (x i) :=
        funext fun k ↦ by dsimp [p, q, φ]; ring
      rw [heq]
      exact ((hp_x i).comp hφ₂.tendsto_atTop).sub (hq_x i)
  have hW_notE : ∀ t ∉ E, W t ∈ Set.Icc 0 Λ := fun t htE ↦ by
    have heq : (fun k ↦ V (φ k) t) = fun k ↦ p (φ₁ (φ₂ k)) t + q (φ₁ (φ₂ k)) t :=
      funext fun k ↦ by dsimp [p, q, φ]; ring
    have hlim : Tendsto (fun k ↦ V (φ k) t) atTop (nhds (W t)) := by
      rw [heq]
      exact ((hp_ae t fun h ↦ htE (Or.inl h)).comp hφ₂.tendsto_atTop).add
        (hq_ae t fun h ↦ htE (Or.inr h))
    exact isClosed_Icc.mem_of_tendsto hlim (Filter.Eventually.of_forall fun k ↦ hV_bd (φ k) t)
  have hex_notE : ∀ {a b : ℝ}, a < b → ∃ y ∈ Set.Ioo a b, y ∉ E := fun {a b} hab ↦ by
    by_contra hnone
    push Not at hnone
    have hpos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (hpos.trans_le ((measure_mono hnone).trans_eq hE_null)).false
  have hW_bd : ∀ t : ℝ, W t ∈ Set.Icc 0 Λ := fun t ↦ by
    obtain ⟨y₁, hy₁_ioo, hy₁_notE⟩ := hex_notE (sub_lt_self t zero_lt_one)
    obtain ⟨y₂, hy₂_ioo, hy₂_notE⟩ := hex_notE (lt_add_one t)
    exact ⟨(hW_notE y₁ hy₁_notE).1.trans (hW_mono hy₁_ioo.2.le),
      (hW_mono hy₂_ioo.1.le).trans (hW_notE y₂ hy₂_notE).2⟩
  let dTil : ℝ → ℝ := fun t ↦ max L (min U (dRaw t))
  have hdTil_eq : ∀ {t : ℝ}, dRaw t ∈ Set.Icc L U → dTil t = dRaw t := fun {t} ht ↦ by
    dsimp only [dTil]; rw [min_eq_right ht.2, max_eq_right ht.1]
  refine ⟨dTil, φ, hφ₁.comp hφ₂, fun t ↦ ⟨le_max_left _ _, max_le hLU (min_le_left _ _)⟩,
    ?_, fun i ↦ ?_, ?_⟩
  · refine iSup_le fun ⟨m, w, hw, _⟩ ↦ ?_
    have hstep : ∀ j : ℕ, |dTil (w (j + 1)) - dTil (w j)| ≤ W (w (j + 1)) - W (w j) := fun j ↦ by
      have hwj : w j ≤ w (j + 1) := hw (Nat.le_succ j)
      have hpj : pTil (w j) ≤ pTil (w (j + 1)) := hpTil_mono hwj
      have hqj : qTil (w j) ≤ qTil (w (j + 1)) := hqTil_mono hwj
      refine (abs_clamp_sub_le L U _ _).trans ?_
      dsimp only [dRaw, W]
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hsum : ∑ j ∈ Finset.range m, |dTil (w (j + 1)) - dTil (w j)| ≤ Λ :=
      calc ∑ j ∈ Finset.range m, |dTil (w (j + 1)) - dTil (w j)|
          ≤ ∑ j ∈ Finset.range m, (W (w (j + 1)) - W (w j)) :=
            Finset.sum_le_sum fun j _ ↦ hstep j
        _ = W (w m) - W (w 0) := Finset.sum_range_sub (fun j ↦ W (w j)) m
        _ ≤ Λ := by linarith [(hW_bd (w m)).2, (hW_bd (w 0)).1]
    simpa only [edist_dist, Real.dist_eq,
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] using ENNReal.ofReal_le_ofReal hsum
  · have hmem : dRaw (x i) ∈ Set.Icc L U :=
      isClosed_Icc.mem_of_tendsto (hdRaw_x i)
        (Filter.Eventually.of_forall fun k ↦ hu_bd (φ k) (x i))
    rw [hdTil_eq hmem]
    exact hdRaw_x i
  · filter_upwards [compl_mem_ae_iff.mpr hE_null] with t htE
    have hmem : dRaw t ∈ Set.Icc L U :=
      isClosed_Icc.mem_of_tendsto (hdRaw_lim t htE)
        (Filter.Eventually.of_forall fun k ↦ hu_bd (φ k) t)
    rw [hdTil_eq hmem]
    exact hdRaw_lim t htE

end HellySelection

/-! ### 2. Dominated-Convergence Continuity and Exact Minimizer Existence -/

section MinimizerExistence

private lemma integrable_deriv_kdeEst {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ) :
    Integrable (deriv (kdeEst h x)) volume := by
  have heq : deriv (kdeEst h x) =
      fun t ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * deriv (fun u ↦ phiSigma h (u - x i)) t := by
    ext t
    rw [show kdeEst h x = fun u ↦ ∑ i : Fin n, (n : ℝ)⁻¹ * phiSigma h (u - x i) from
      funext fun u ↦ by rw [kdeEst_eq_sum_phiSigma hh, Finset.mul_sum]]
    exact deriv_phiSigma_comb Finset.univ (fun _ ↦ (n : ℝ)⁻¹) x (fun _ ↦ h) t
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_deriv_phiSigma_shift' (x i) hh).const_mul (n : ℝ)⁻¹

private lemma integrable_mul_deriv_kdeEst {n : ℕ} {h : ℝ} (hh : 0 < h) (x : Fin n → ℝ)
    {d : ℝ → ℝ} (hd_bv : BoundedVariationOn d Set.univ) {M : ℝ} (hd_bd : ∀ t, |d t| ≤ M) :
    Integrable (fun t ↦ d t * deriv (kdeEst h x) t) volume :=
  ((integrable_deriv_kdeEst hh x).abs.const_mul M).mono'
    (((measurable_of_boundedVariationOn hd_bv).mul (measurable_deriv _)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hd_bd t) (abs_nonneg _))

private lemma tendsto_finsetSum {ι α : Type*} {l : Filter α} {s : Finset ι} {f : ι → α → ℝ}
    {g : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i t hit ih =>
    simp_rw [Finset.sum_insert hit]
    exact (h i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Dominated-convergence continuity of `biasedRisk σ h · x`: if a uniformly bounded sequence of
bounded-variation functions converges at every sample coordinate `x i` and Lebesgue-almost
everywhere to a bounded-variation limit `dTil`, then `biasedRisk σ h (u k) x` converges to
`biasedRisk σ h dTil x`. -/
theorem tendsto_biasedRisk_of_ae_tendsto {σ h : ℝ} (hh : 0 < h) {n : ℕ} (x : Fin n → ℝ)
    {u : ℕ → ℝ → ℝ} {dTil : ℝ → ℝ} {M : ℝ}
    (hu_bv : ∀ k, BoundedVariationOn (u k) Set.univ)
    (hd_bv : BoundedVariationOn dTil Set.univ)
    (hu_bd : ∀ k t, |u k t| ≤ M)
    (hx_lim : ∀ i : Fin n, Tendsto (fun k ↦ u k (x i)) atTop (nhds (dTil (x i))))
    (hae_lim : ∀ᵐ t ∂volume, Tendsto (fun k ↦ u k t) atTop (nhds (dTil t))) :
    Tendsto (fun k ↦ biasedRisk σ h (u k) x) atTop (nhds (biasedRisk σ h dTil x)) := by
  simp_rw [biasedRisk_def, stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x (hu_bv _),
    stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x hd_bv]
  have h_emp : Tendsto (fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - u k (x i)) ^ 2) atTop
      (nhds ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - dTil (x i)) ^ 2)) :=
    (tendsto_finsetSum (s := Finset.univ) fun i _ ↦
      (tendsto_const_nhds.sub (hx_lim i)).pow 2).const_mul _
  have h_dom : Tendsto (fun k ↦ ∫ t, u k t * deriv (kdeEst h x) t) atTop
      (nhds (∫ t, dTil t * deriv (kdeEst h x) t)) :=
    tendsto_integral_of_dominated_convergence (fun t ↦ M * |deriv (kdeEst h x) t|)
      (fun k ↦ ((measurable_of_boundedVariationOn (hu_bv k)).mul
        (measurable_deriv _)).aestronglyMeasurable)
      ((integrable_deriv_kdeEst hh x).abs.const_mul M)
      (fun k ↦ Filter.Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hu_bd k t) (abs_nonneg _))
      (hae_lim.mono fun t ht ↦ ht.mul tendsto_const_nhds)
  exact (h_emp.add (h_dom.neg.const_mul (2 * σ ^ 2))).sub tendsto_const_nhds

private lemma bddBelow_biasedRisk_classC0 (σ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) (x : Fin n → ℝ) :
    BddBelow ((fun d ↦ biasedRisk σ h d x) '' classC0 hn b x) := by
  refine ⟨-(2 * σ ^ 2 * ((√(2 * π * h ^ 2))⁻¹ * lambdaBound hn b x)) - σ ^ 2, ?_⟩
  rintro _ ⟨d, hd, rfl⟩
  dsimp only
  have hd_bv : BoundedVariationOn d Set.univ := boundedVariationOn_of_mem_classC0 hd
  have hvar : (eVariationOn d Set.univ).toReal ≤ lambdaBound hn b x := by
    simpa [ENNReal.toReal_ofReal (lambdaBound_nonneg hn hb x)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (mem_classC0_iff.mp hd).2
  have hpen : |stieltjesPenalty (kdeEst h x) d| ≤
      (√(2 * π * h ^ 2))⁻¹ * lambdaBound hn b x :=
    (stieltjesPenalty_abs_le hd_bv (kdeEst_abs_le hn hh x)).trans
      (mul_le_mul_of_nonneg_left hvar (by positivity))
  have hsq : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2 :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [biasedRisk_def]
  nlinarith [abs_le.mp hpen, sq_nonneg σ]

private lemma tendsto_inv_nat_add_one {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun k ↦ 1 / ((φ k : ℝ) + 1)) atTop (nhds 0) := by
  have h1 : Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 1)) atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact h1.comp hφ.tendsto_atTop

/-- Exact existence of a global minimizer of `biasedRisk σ h · x` over `classC0 hn b x`. -/
theorem exists_isBiasedC0Minimizer (σ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b : ℝ}
    (hb : 0 ≤ b) (x : Fin n → ℝ) :
    ∃ dTil : ℝ → ℝ, IsBiasedC0Minimizer σ h hn b x dTil := by
  let S := classC0 hn b x
  have hne : ((fun d ↦ biasedRisk σ h d x) '' S).Nonempty :=
    ⟨_, _, classD0_subset_classC0 hn b x
      (classD1_subset_classD0 σ hn b x (const_sampleMean_mem_classD1 σ hn hb x)), rfl⟩
  have hbdd : BddBelow ((fun d ↦ biasedRisk σ h d x) '' S) :=
    bddBelow_biasedRisk_classC0 σ hh hn hb x
  let I : ℝ := sInf ((fun d ↦ biasedRisk σ h d x) '' S)
  have hex_seq : ∀ k : ℕ, ∃ d ∈ S, biasedRisk σ h d x < I + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right I hk_pos)
    exact ⟨d, hd, hlt⟩
  choose u hu_mem hu_lt using hex_seq
  let L := sampleMin hn x - b
  let U := sampleMax hn x + b
  obtain ⟨dTil, φ, hφ, hd_bd, hd_var, hx_lim, hae_lim⟩ :=
    exists_subseq_tendsto_of_bv_bounded (lambdaBound_nonneg hn hb x) x
      (fun k t ↦ (mem_classC0_iff.mp (hu_mem k)).1 t)
      (fun k ↦ (mem_classC0_iff.mp (hu_mem k)).2)
  have hdTil_mem : dTil ∈ classC0 hn b x := mem_classC0_iff.mpr ⟨hd_bd, hd_var⟩
  have hrisk_lim : Tendsto (fun k ↦ biasedRisk σ h (u (φ k)) x) atTop
      (nhds (biasedRisk σ h dTil x)) :=
    tendsto_biasedRisk_of_ae_tendsto hh x
      (fun k ↦ boundedVariationOn_of_mem_classC0 (hu_mem (φ k)))
      (boundedVariationOn_of_mem_classC0 hdTil_mem)
      (M := max |L| |U|)
      (fun k t ↦ abs_le.mpr
        ⟨by linarith [((mem_classC0_iff.mp (hu_mem (φ k))).1 t).1, neg_abs_le L,
           le_max_left |L| |U|],
         by linarith [((mem_classC0_iff.mp (hu_mem (φ k))).1 t).2, le_abs_self U,
           le_max_right |L| |U|]⟩)
      hx_lim hae_lim
  have hdTil_le_I : biasedRisk σ h dTil x ≤ I := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto' hrisk_lim
      (tendsto_const_nhds.add (tendsto_inv_nat_add_one hφ)) fun k ↦ (hu_lt (φ k)).le
  exact ⟨dTil, hdTil_mem, fun d hd ↦ hdTil_le_I.trans (csInf_le hbdd ⟨d, hd, rfl⟩)⟩

/-- Exact existence of a global minimizer of `biasedRisk σ h · x` over `classD0 hn b x`. -/
theorem exists_isBiasedD0Minimizer (σ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) {b : ℝ}
    (hb : 0 ≤ b) (x : Fin n → ℝ) :
    ∃ dTil : ℝ → ℝ, IsBiasedD0Minimizer σ h hn b x dTil := by
  let S := classD0 hn b x
  have hne : ((fun d ↦ biasedRisk σ h d x) '' S).Nonempty :=
    ⟨_, _, classD1_subset_classD0 σ hn b x (const_sampleMean_mem_classD1 σ hn hb x), rfl⟩
  have hbdd : BddBelow ((fun d ↦ biasedRisk σ h d x) '' S) :=
    (bddBelow_biasedRisk_classC0 σ hh hn hb x).mono (Set.image_mono (classD0_subset_classC0 hn b x))
  let I : ℝ := sInf ((fun d ↦ biasedRisk σ h d x) '' S)
  have hex_seq : ∀ k : ℕ, ∃ d ∈ S, biasedRisk σ h d x < I + 1 / ((k : ℝ) + 1) := fun k ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨_, ⟨d, hd, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right I hk_pos)
    exact ⟨d, hd, hlt⟩
  choose u hu_mem hu_lt using hex_seq
  let L := sampleMin hn x - b
  let U := sampleMax hn x + b
  obtain ⟨dTil, φ, E, hφ, hE, hd_bd, hd_mono, hx_lim, hnotE_lim⟩ :=
    exists_subseq_tendsto_of_monotone_bounded x
      (fun k t ↦ (mem_classD0_iff.mp (hu_mem k)).1 t)
      (fun k ↦ (mem_classD0_iff.mp (hu_mem k)).2)
  have hdTil_mem : dTil ∈ classD0 hn b x := mem_classD0_iff.mpr ⟨hd_bd, hd_mono⟩
  have hae_lim : ∀ᵐ t ∂volume, Tendsto (fun k ↦ u (φ k) t) atTop (nhds (dTil t)) := by
    filter_upwards [compl_mem_ae_iff.mpr (hE.measure_zero volume)] with t htE
    exact hnotE_lim t htE
  have hrisk_lim : Tendsto (fun k ↦ biasedRisk σ h (u (φ k)) x) atTop
      (nhds (biasedRisk σ h dTil x)) :=
    tendsto_biasedRisk_of_ae_tendsto hh x
      (fun k ↦ boundedVariationOn_of_mem_classD0 (hu_mem (φ k)))
      (boundedVariationOn_of_mem_classD0 hdTil_mem)
      (M := max |L| |U|)
      (fun k t ↦ abs_le.mpr
        ⟨by linarith [((mem_classD0_iff.mp (hu_mem (φ k))).1 t).1, neg_abs_le L,
           le_max_left |L| |U|],
         by linarith [((mem_classD0_iff.mp (hu_mem (φ k))).1 t).2, le_abs_self U,
           le_max_right |L| |U|]⟩)
      hx_lim hae_lim
  have hdTil_le_I : biasedRisk σ h dTil x ≤ I := by
    simpa only [add_zero] using le_of_tendsto_of_tendsto' hrisk_lim
      (tendsto_const_nhds.add (tendsto_inv_nat_add_one hφ)) fun k ↦ (hu_lt (φ k)).le
  exact ⟨dTil, hdTil_mem, fun d hd ↦ hdTil_le_I.trans (csInf_le hbdd ⟨d, hd, rfl⟩)⟩

end MinimizerExistence

/-! ### 3. Sample Strong Convexity Around Exact Minimizers -/

section SampleStrongConvexity

private lemma convex_comb_mem_classC0 {n : ℕ} {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ}
    {d₁ d₂ : ℝ → ℝ} (hd₁ : d₁ ∈ classC0 hn b x) (hd₂ : d₂ ∈ classC0 hn b x)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    (fun u ↦ (1 - t) * d₁ u + t * d₂ u) ∈ classC0 hn b x := by
  have h1 := mem_classC0_iff.mp hd₁
  have h2 := mem_classC0_iff.mp hd₂
  have hL : 0 ≤ lambdaBound hn b x := by
    rw [lambdaBound_def]; linarith [(h1.1 0).1, (h1.1 0).2]
  refine mem_classC0_iff.mpr ⟨fun u ↦ ⟨by nlinarith [ht.1, ht.2, (h1.1 u).1, (h2.1 u).1],
    by nlinarith [ht.1, ht.2, (h1.1 u).2, (h2.1 u).2]⟩, ?_⟩
  refine iSup_le fun ⟨m, w, hw, _⟩ ↦ ?_
  have hsum_var : ∀ {f : ℝ → ℝ}, eVariationOn f Set.univ ≤ ENNReal.ofReal (lambdaBound hn b x) →
      ∑ j ∈ Finset.range m, |f (w (j + 1)) - f (w j)| ≤ lambdaBound hn b x := fun {f} hf ↦ by
    have hfin : ∑ j ∈ Finset.range m, ENNReal.ofReal |f (w (j + 1)) - f (w j)| ≤
        ENNReal.ofReal (lambdaBound hn b x) := by
      simpa only [edist_dist, Real.dist_eq] using
        (eVariationOn.sum_le (f := f) (s := Set.univ) (n := m) hw (fun _ ↦ trivial)).trans hf
    rwa [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ abs_nonneg _),
      ENNReal.ofReal_le_ofReal_iff hL] at hfin
  have hsum_comb : ∑ j ∈ Finset.range m,
      |((1 - t) * d₁ (w (j + 1)) + t * d₂ (w (j + 1))) -
        ((1 - t) * d₁ (w j) + t * d₂ (w j))| ≤ lambdaBound hn b x := by
    have hpt : ∀ j, |((1 - t) * d₁ (w (j + 1)) + t * d₂ (w (j + 1))) -
        ((1 - t) * d₁ (w j) + t * d₂ (w j))| ≤
        (1 - t) * |d₁ (w (j + 1)) - d₁ (w j)| + t * |d₂ (w (j + 1)) - d₂ (w j)| := fun j ↦ by
      rw [show ((1 - t) * d₁ (w (j + 1)) + t * d₂ (w (j + 1))) -
          ((1 - t) * d₁ (w j) + t * d₂ (w j)) =
          (1 - t) * (d₁ (w (j + 1)) - d₁ (w j)) + t * (d₂ (w (j + 1)) - d₂ (w j)) by ring]
      exact (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr ht.2), abs_of_pos ht.1])
    calc ∑ j ∈ Finset.range m,
            |((1 - t) * d₁ (w (j + 1)) + t * d₂ (w (j + 1))) -
              ((1 - t) * d₁ (w j) + t * d₂ (w j))|
        ≤ ∑ j ∈ Finset.range m,
            ((1 - t) * |d₁ (w (j + 1)) - d₁ (w j)| + t * |d₂ (w (j + 1)) - d₂ (w j)|) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
      _ = (1 - t) * (∑ j ∈ Finset.range m, |d₁ (w (j + 1)) - d₁ (w j)|) +
            t * (∑ j ∈ Finset.range m, |d₂ (w (j + 1)) - d₂ (w j)|) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ lambdaBound hn b x := by
          nlinarith [ht.1, ht.2, hsum_var h1.2, hsum_var h2.2]
  simpa only [edist_dist, Real.dist_eq,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _] using ENNReal.ofReal_le_ofReal hsum_comb

private lemma biasedRisk_sub_minimizer_ge_sq_aux {σ h : ℝ} (hh : 0 < h) {n : ℕ} {hn : 0 < n}
    {b : ℝ} {x : Fin n → ℝ} {dhat d : ℝ → ℝ}
    (hdhat_c0 : dhat ∈ classC0 hn b x) (hd_c0 : d ∈ classC0 hn b x)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      biasedRisk σ h dhat x ≤ biasedRisk σ h (fun u ↦ (1 - t) * dhat u + t * d u) x) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (d (x i) - dhat (x i)) ^ 2 ≤
      biasedRisk σ h d x - biasedRisk σ h dhat x := by
  let L := sampleMin hn x - b
  let U := sampleMax hn x + b
  let M := max |L| |U|
  have hbd_M : ∀ {g : ℝ → ℝ}, g ∈ classC0 hn b x → ∀ u, |g u| ≤ M := fun {g} hg u ↦
    abs_le.mpr ⟨by linarith [((mem_classC0_iff.mp hg).1 u).1, neg_abs_le L, le_max_left |L| |U|],
      by linarith [((mem_classC0_iff.mp hg).1 u).2, le_abs_self U, le_max_right |L| |U|]⟩
  have hdhat_int := integrable_mul_deriv_kdeEst hh x
    (boundedVariationOn_of_mem_classC0 hdhat_c0) (hbd_M hdhat_c0)
  have hd_int := integrable_mul_deriv_kdeEst hh x
    (boundedVariationOn_of_mem_classC0 hd_c0) (hbd_M hd_c0)
  let S_sq : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (d (x i) - dhat (x i)) ^ 2
  have hS_nn : 0 ≤ S_sq :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hstep : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      (1 - t) * S_sq ≤ biasedRisk σ h d x - biasedRisk σ h dhat x := fun t ht ↦ by
    let dt : ℝ → ℝ := fun u ↦ (1 - t) * dhat u + t * d u
    have hdt_c0 : dt ∈ classC0 hn b x := convex_comb_mem_classC0 hdhat_c0 hd_c0 ht
    have hpen_dt : stieltjesPenalty (kdeEst h x) dt =
        (1 - t) * stieltjesPenalty (kdeEst h x) dhat +
          t * stieltjesPenalty (kdeEst h x) d := by
      rw [stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x
          (boundedVariationOn_of_mem_classC0 hdt_c0),
        stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x
          (boundedVariationOn_of_mem_classC0 hdhat_c0),
        stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x
          (boundedVariationOn_of_mem_classC0 hd_c0),
        show (fun u ↦ dt u * deriv (kdeEst h x) u) =
          fun u ↦ (1 - t) * (dhat u * deriv (kdeEst h x) u) +
            t * (d u * deriv (kdeEst h x) u) from funext fun u ↦ by dsimp [dt]; ring,
        integral_add (hdhat_int.const_mul (1 - t)) (hd_int.const_mul t),
        integral_const_mul, integral_const_mul]
      ring
    have heq_sq : (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - dt (x i)) ^ 2 =
        (1 - t) * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - dhat (x i)) ^ 2) +
          t * ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - d (x i)) ^ 2) - t * (1 - t) * S_sq := by
      have hterm : ∀ i : Fin n, (x i - dt (x i)) ^ 2 =
          (1 - t) * (x i - dhat (x i)) ^ 2 + t * (x i - d (x i)) ^ 2 -
            t * (1 - t) * (d (x i) - dhat (x i)) ^ 2 := fun i ↦ by dsimp [dt]; ring
      dsimp only [S_sq]
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    have hle := hmin t ht
    rw [biasedRisk_def σ h dt x, hpen_dt, heq_sq, biasedRisk_def σ h dhat x] at hle
    have hmul : 0 ≤ t * ((biasedRisk σ h d x - biasedRisk σ h dhat x) - (1 - t) * S_sq) := by
      rw [biasedRisk_def σ h d x, biasedRisk_def σ h dhat x]; linarith
    nlinarith [ht.1]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let t : ℝ := min (1 / 2) (ε / (S_sq + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := hstep t ⟨ht_pos, ht_lt⟩
  have htS : t * S_sq ≤ ε := by
    calc t * S_sq ≤ (ε / (S_sq + 1)) * S_sq :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hS_nn
      _ ≤ (ε / (S_sq + 1)) * (S_sq + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hε.le (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  linarith

/-- Sample strong convexity on `classC0`: around any exact biased-risk minimizer `dhat` in
`classC0 hn b x`, every `d ∈ classC0 hn b x` satisfies
$n^{-1} \sum_i (d(x_i) - \hat{d}(x_i))^2 \le \hat{R}_0(d) - \hat{R}_0(\hat{d})$. -/
theorem biasedRisk_sub_minimizer_ge_sq_of_mem_classC0 {σ h : ℝ} (hh : 0 < h) {n : ℕ}
    {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ} {dhat d : ℝ → ℝ}
    (hdhat : IsBiasedC0Minimizer σ h hn b x dhat) (hd : d ∈ classC0 hn b x) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (d (x i) - dhat (x i)) ^ 2 ≤
      biasedRisk σ h d x - biasedRisk σ h dhat x :=
  biasedRisk_sub_minimizer_ge_sq_aux hh hdhat.1 hd fun _ ht ↦
    hdhat.2 _ (convex_comb_mem_classC0 hdhat.1 hd ht)

/-- Sample strong convexity on `classD0`: around any exact biased-risk minimizer `dhat` in
`classD0 hn b x`, every `d ∈ classD0 hn b x` satisfies
$n^{-1} \sum_i (d(x_i) - \hat{d}(x_i))^2 \le \hat{R}_0(d) - \hat{R}_0(\hat{d})$. -/
theorem biasedRisk_sub_minimizer_ge_sq_of_mem_classD0 {σ h : ℝ} (hh : 0 < h) {n : ℕ}
    {hn : 0 < n} {b : ℝ} {x : Fin n → ℝ} {dhat d : ℝ → ℝ}
    (hdhat : IsBiasedD0Minimizer σ h hn b x dhat) (hd : d ∈ classD0 hn b x) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (d (x i) - dhat (x i)) ^ 2 ≤
      biasedRisk σ h d x - biasedRisk σ h dhat x :=
  biasedRisk_sub_minimizer_ge_sq_aux hh (classD0_subset_classC0 hn b x hdhat.1)
    (classD0_subset_classC0 hn b x hd) fun t ht ↦ hdhat.2 _ (mem_classD0_iff.mpr
      ⟨fun u ↦ ⟨by nlinarith [ht.1, ht.2, ((mem_classD0_iff.mp hdhat.1).1 u).1,
                  ((mem_classD0_iff.mp hd).1 u).1],
                by nlinarith [ht.1, ht.2, ((mem_classD0_iff.mp hdhat.1).1 u).2,
                  ((mem_classD0_iff.mp hd).1 u).2]⟩,
       fun u₁ u₂ hu ↦ add_le_add
         (mul_le_mul_of_nonneg_left ((mem_classD0_iff.mp hdhat.1).2 hu) (sub_nonneg.mpr ht.2.le))
         (mul_le_mul_of_nonneg_left ((mem_classD0_iff.mp hd).2 hu) ht.1.le)⟩)

end SampleStrongConvexity

/-! ### 4. Automatic Measurability of Exact Biased-Risk Minimizer Losses -/

section AutomaticMeasurability

private abbrev RatStepParam := Σ m : ℕ, (Fin m → ℚ) × (Fin (m + 1) → ℚ)

private noncomputable def enumRatStepParam : ℕ → RatStepParam :=
  have : Nonempty RatStepParam := ⟨⟨0, Fin.elim0, fun _ ↦ 0⟩⟩
  (exists_surjective_nat RatStepParam).choose

private lemma surjective_enumRatStepParam : Function.Surjective enumRatStepParam := by
  have : Nonempty RatStepParam := ⟨⟨0, Fin.elim0, fun _ ↦ 0⟩⟩
  exact (exists_surjective_nat RatStepParam).choose_spec

private lemma measurable_select_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : α → ℕ → Prop} [∀ x k, Decidable (P x k)] (hex : ∀ x, ∃ k, P x k)
    (hP : ∀ k, MeasurableSet {x | P x k}) {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun x ↦ f (Nat.find (hex x)) x) := by
  have hidx : ∀ k : ℕ, MeasurableSet {x | Nat.find (hex x) = k} := fun k ↦ by
    have heq : {x | Nat.find (hex x) = k} =
        {x | P x k} ∩ ⋂ j : Fin k, {x | P x j.1}ᶜ := by
      ext x
      simp only [Set.mem_ofPred, Nat.find_eq_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ h2 j.1 j.isLt⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun j hj ↦ h2 ⟨j, hj⟩⟩⟩
    rw [heq]
    exact (hP k).inter (MeasurableSet.iInter fun j ↦ (hP j.1).compl)
  intro s hs
  have hpre : (fun x ↦ f (Nat.find (hex x)) x) ⁻¹' s =
      ⋃ k : ℕ, {x | Nat.find (hex x) = k} ∩ (f k ⁻¹' s) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred]
    exact ⟨fun hx ↦ ⟨Nat.find (hex x), rfl, hx⟩, fun ⟨k, hk, hx⟩ ↦ hk ▸ hx⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun k ↦ (hidx k).inter (hf k hs)

private lemma biasedRisk_affine_diff_le (σ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {b : ℝ} (hb : 0 ≤ b) (x : Fin n → ℝ) (c : ℝ) {w u : ℝ → ℝ}
    (hw_bv : BoundedVariationOn w Set.univ) (hu_bv : BoundedVariationOn u Set.univ)
    (hw_c0 : (fun t ↦ c + lambdaBound hn b x * w t) ∈ classC0 hn b x)
    (hu_c0 : (fun t ↦ c + lambdaBound hn b x * u t) ∈ classC0 hn b x)
    {δ : ℝ} (hpt : ∀ i : Fin n, |w (x i) - u (x i)| ≤ δ)
    (hl1 : ∫ y, |w y - u y| * |deriv (kdeEst h x) y| ≤ δ)
    (hw_bd : ∀ t, |w t| ≤ 1) (hu_bd : ∀ t, |u t| ≤ 1) :
    |biasedRisk σ h (fun t ↦ c + lambdaBound hn b x * w t) x -
      biasedRisk σ h (fun t ↦ c + lambdaBound hn b x * u t) x| ≤
      (2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x) * δ := by
  let L := lambdaBound hn b x
  have hL : 0 ≤ L := lambdaBound_nonneg hn hb x
  let dw : ℝ → ℝ := fun t ↦ c + L * w t
  let du : ℝ → ℝ := fun t ↦ c + L * u t
  have hres_le : ∀ {g : ℝ → ℝ}, g ∈ classC0 hn b x → ∀ i : Fin n, |x i - g (x i)| ≤ L :=
    fun {g} hg i ↦ abs_le.mpr ⟨by
      dsimp [L]; rw [lambdaBound_def]
      linarith [sampleMin_le hn x i, ((mem_classC0_iff.mp hg).1 (x i)).2, hb], by
      dsimp [L]; rw [lambdaBound_def]
      linarith [le_sampleMax hn x i, ((mem_classC0_iff.mp hg).1 (x i)).1, hb]⟩
  have hsq_diff : ∀ i : Fin n, |(x i - dw (x i)) ^ 2 - (x i - du (x i)) ^ 2| ≤
      2 * L ^ 2 * δ := fun i ↦ by
    have h1 : |(x i - dw (x i)) + (x i - du (x i))| ≤ 2 * L :=
      (abs_add_le _ _).trans (by linarith [hres_le hw_c0 i, hres_le hu_c0 i])
    have h2 : |du (x i) - dw (x i)| ≤ L * δ := by
      dsimp only [dw, du]
      rw [show (c + L * u (x i)) - (c + L * w (x i)) = -(L * (w (x i) - u (x i))) by ring,
        abs_neg, abs_mul, abs_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left (hpt i) hL
    rw [show (x i - dw (x i)) ^ 2 - (x i - du (x i)) ^ 2 =
        ((x i - dw (x i)) + (x i - du (x i))) * (du (x i) - dw (x i)) by ring, abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hemp_diff : |(n : ℝ)⁻¹ * ∑ i : Fin n, (x i - dw (x i)) ^ 2 -
      (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - du (x i)) ^ 2| ≤ 2 * L ^ 2 * δ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hn))]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, ((x i - dw (x i)) ^ 2 - (x i - du (x i)) ^ 2)|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, |(x i - dw (x i)) ^ 2 - (x i - du (x i)) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, (2 * L ^ 2 * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hsq_diff i) (by positivity)
      _ = 2 * L ^ 2 * δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ (Nat.cast_pos.mpr hn).ne']
  have hpen_sub : stieltjesPenalty (kdeEst h x) dw - stieltjesPenalty (kdeEst h x) du =
      -(L * ∫ t, (w t - u t) * deriv (kdeEst h x) t) := by
    rw [stieltjesPenalty_shift_smul (continuous_kdeEst h x) (kdeEst_abs_le hn hh x) hw_bv,
      stieltjesPenalty_shift_smul (continuous_kdeEst h x) (kdeEst_abs_le hn hh x) hu_bv,
      stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x hw_bv,
      stieltjesPenalty_kdeEst_eq_neg_integral_deriv hh x hu_bv,
      show (fun t ↦ (w t - u t) * deriv (kdeEst h x) t) =
        fun t ↦ w t * deriv (kdeEst h x) t - u t * deriv (kdeEst h x) t from
        funext fun _ ↦ by ring,
      integral_sub (integrable_mul_deriv_kdeEst hh x hw_bv hw_bd)
        (integrable_mul_deriv_kdeEst hh x hu_bv hu_bd)]
    ring
  have hpen_diff : |stieltjesPenalty (kdeEst h x) dw - stieltjesPenalty (kdeEst h x) du| ≤
      L * δ := by
    rw [hpen_sub, abs_neg, abs_mul, abs_of_nonneg hL]
    refine mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans ?_) hL
    exact (integral_congr_ae (Filter.Eventually.of_forall fun y ↦ abs_mul _ _)).trans_le hl1
  rw [biasedRisk_def σ h dw x, biasedRisk_def σ h du x,
    show ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - dw (x i)) ^ 2 +
        2 * σ ^ 2 * stieltjesPenalty (kdeEst h x) dw - σ ^ 2) -
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - du (x i)) ^ 2 +
        2 * σ ^ 2 * stieltjesPenalty (kdeEst h x) du - σ ^ 2) =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, (x i - dw (x i)) ^ 2 -
        (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - du (x i)) ^ 2) +
      2 * σ ^ 2 * (stieltjesPenalty (kdeEst h x) dw - stieltjesPenalty (kdeEst h x) du) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * σ ^ 2)]
  nlinarith [sq_nonneg σ]

private lemma measurable_biasedRisk_affine (σ : ℝ) {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    (b : ℝ) {c : (Fin n → ℝ) → ℝ} (hc : Measurable c) {w : ℝ → ℝ}
    (hw_bv : BoundedVariationOn w Set.univ) :
    (∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦ c x + lambdaBound hn b x * w (x i))) ∧
      Measurable (fun x : Fin n → ℝ ↦
        biasedRisk σ h (fun t ↦ c x + lambdaBound hn b x * w t) x) := by
  have hL_meas : Measurable (lambdaBound hn b : (Fin n → ℝ) → ℝ) :=
    ((measurable_sampleMax hn).sub (measurable_sampleMin hn)).add_const _
  have hw_meas : Measurable w := measurable_of_boundedVariationOn hw_bv
  have hval_meas :
      ∀ i : Fin n, Measurable (fun x : Fin n → ℝ ↦ c x + lambdaBound hn b x * w (x i)) :=
    fun i ↦ hc.add (hL_meas.mul (hw_meas.comp (measurable_pi_apply i)))
  let LipK : ℝ≥0 := ⟨(eVariationOn w Set.univ).toReal * (h * √(2 * π * h ^ 2))⁻¹, by positivity⟩
  have hpen_lip : LipschitzWith LipK (fun x : Fin n → ℝ ↦ stieltjesPenalty (kdeEst h x) w) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, show (LipK : ℝ) =
        (eVariationOn w Set.univ).toReal * (h * √(2 * π * h ^ 2))⁻¹ from rfl, mul_assoc]
      exact stieltjesPenalty_kdeEst_sub_le hn hh hw_bv x y
  refine ⟨hval_meas, ?_⟩
  have heq : (fun x : Fin n → ℝ ↦ biasedRisk σ h (fun t ↦ c x + lambdaBound hn b x * w t) x) =
      fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, (x i - (c x + lambdaBound hn b x * w (x i))) ^ 2 +
        2 * σ ^ 2 * (lambdaBound hn b x * stieltjesPenalty (kdeEst h x) w) - σ ^ 2 := by
    ext x
    rw [biasedRisk_def,
      stieltjesPenalty_shift_smul (continuous_kdeEst h x) (kdeEst_abs_le hn hh x) hw_bv]
  rw [heq]
  exact (((Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_pi_apply i).sub (hval_meas i)).pow_const 2).const_mul _).add
    ((hL_meas.mul hpen_lip.continuous.measurable).const_mul _)).sub_const _

private lemma aestronglyMeasurable_oracleLoss_of_dense_cand
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ h : ℝ} {n : ℕ} (hn : 0 < n)
    (θ : Fin n → ℝ) {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {Class : (Fin n → ℝ) → Set (ℝ → ℝ)}
    {cand : (Fin n → ℝ) → ℕ → ℝ → ℝ}
    (hcand_mem : ∀ x k, cand x k ∈ Class x)
    (hcand_val : ∀ k i, Measurable (fun x : Fin n → ℝ ↦ cand x k (x i)))
    (hcand_risk : ∀ k, Measurable (fun x : Fin n → ℝ ↦ biasedRisk σ h (cand x k) x))
    (hdense : ∀ x, ∀ d ∈ Class x, ∀ ε > 0,
      ∃ k : ℕ, biasedRisk σ h (cand x k) x < biasedRisk σ h d x + ε)
    (hex_min : ∀ x, ∃ dStar ∈ Class x, ∀ d ∈ Class x, biasedRisk σ h dStar x ≤ biasedRisk σ h d x)
    {dhat : Ω → ℝ → ℝ}
    (hdhat_sc : ∀ ω, ∀ d ∈ Class (fun i ↦ X i ω),
      (n : ℝ)⁻¹ * ∑ i : Fin n, (d (X i ω) - dhat ω (X i ω)) ^ 2 ≤
        biasedRisk σ h d (fun i ↦ X i ω) - biasedRisk σ h (dhat ω) (fun i ↦ X i ω))
    (hdhat_mem : ∀ ω, dhat ω ∈ Class (fun i ↦ X i ω)) :
    AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P := by
  classical
  let Q : ℕ → (Fin n → ℝ) → ℕ → Prop := fun r x k ↦
    ∀ m : ℕ, biasedRisk σ h (cand x k) x ≤ biasedRisk σ h (cand x m) x + 1 / ((r : ℝ) + 1)
  have hQ_ex : ∀ r x, ∃ k : ℕ, Q r x k := fun r x ↦ by
    obtain ⟨dStar, hdStar_mem, hdStar_min⟩ := hex_min x
    obtain ⟨k, hk⟩ := hdense x dStar hdStar_mem (1 / ((r : ℝ) + 1)) (by positivity)
    exact ⟨k, fun m ↦ by linarith [hk, hdStar_min _ (hcand_mem x m)]⟩
  have hQ_meas : ∀ r k, MeasurableSet {x : Fin n → ℝ | Q r x k} := fun r k ↦ by
    have heq : {x : Fin n → ℝ | Q r x k} =
        ⋂ m : ℕ, {x | biasedRisk σ h (cand x k) x ≤
          biasedRisk σ h (cand x m) x + 1 / ((r : ℝ) + 1)} := by
      ext x; simp [Q]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦
      measurableSet_le (hcand_risk k) ((hcand_risk m).add_const _)
  let selVal : ℕ → Fin n → (Fin n → ℝ) → ℝ := fun r i x ↦
    cand x (Nat.find (hQ_ex r x)) (x i)
  have hsel_meas : ∀ r i, Measurable (selVal r i) := fun r i ↦
    measurable_select_nat (hQ_ex r) (hQ_meas r) (fun k ↦ hcand_val k i)
  let lossSeq : ℕ → (Fin n → ℝ) → ℝ := fun r x ↦
    (n : ℝ)⁻¹ * ∑ i : Fin n, (θ i - selVal r i x) ^ 2
  have hloss_meas : ∀ r, Measurable (lossSeq r) := fun r ↦
    (Finset.measurable_sum Finset.univ fun i _ ↦
      (measurable_const.sub (hsel_meas r i)).pow_const 2).const_mul _
  have hX_ae : AEMeasurable (fun ω i ↦ X i ω) P := aemeasurable_pi_iff.mpr hX
  have hloss_ae : ∀ r : ℕ, AEStronglyMeasurable (fun ω ↦ lossSeq r (fun i ↦ X i ω)) P :=
    fun r ↦ ((hloss_meas r).comp_aemeasurable hX_ae).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hloss_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  let x : Fin n → ℝ := fun i ↦ X i ω
  have hcoord_lim : ∀ i : Fin n,
      Tendsto (fun r ↦ selVal r i x) atTop (nhds (dhat ω (x i))) := fun i ↦ by
    have hsq_le : ∀ r : ℕ, (selVal r i x - dhat ω (x i)) ^ 2 ≤ (n : ℝ) / ((r : ℝ) + 1) :=
      fun r ↦ by
        let kr := Nat.find (hQ_ex r x)
        have hQr : Q r x kr := Nat.find_spec (hQ_ex r x)
        have hrisk_le : biasedRisk σ h (cand x kr) x ≤
            biasedRisk σ h (dhat ω) x + 1 / ((r : ℝ) + 1) := by
          refine le_of_forall_pos_le_add fun η hη ↦ ?_
          obtain ⟨m, hm⟩ := hdense x (dhat ω) (hdhat_mem ω) η hη
          linarith [hQr m]
        have hsc := hdhat_sc ω (cand x kr) (hcand_mem x kr)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hsum_le : ∑ j : Fin n, (cand x kr (x j) - dhat ω (x j)) ^ 2 ≤
            (n : ℝ) * (1 / ((r : ℝ) + 1)) :=
          calc ∑ j : Fin n, (cand x kr (x j) - dhat ω (x j)) ^ 2
              = (n : ℝ) * ((n : ℝ)⁻¹ * ∑ j : Fin n, (cand x kr (x j) - dhat ω (x j)) ^ 2) := by
                rw [mul_inv_cancel_left₀ hn_pos.ne']
            _ ≤ (n : ℝ) * (1 / ((r : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left (by dsimp [x]; linarith) hn_pos.le
        have hsingle : (selVal r i x - dhat ω (x i)) ^ 2 ≤
            ∑ j : Fin n, (cand x kr (x j) - dhat ω (x j)) ^ 2 :=
          Finset.single_le_sum (f := fun j ↦ (cand x kr (x j) - dhat ω (x j)) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        simpa [div_eq_mul_inv] using hsingle.trans hsum_le
    have hsq_tend : Tendsto (fun r : ℕ ↦ (selVal r i x - dhat ω (x i)) ^ 2) atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le ?_
      simpa [mul_zero, div_eq_mul_inv] using
        (tendsto_inv_nat_add_one strictMono_id).const_mul (n : ℝ)
    have habs_tend : Tendsto (fun r : ℕ ↦ |selVal r i x - dhat ω (x i)|) atTop (nhds 0) := by
      simpa [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [Real.norm_eq_abs] using habs_tend
  rw [oracleLoss_def]
  exact (tendsto_finsetSum (s := Finset.univ) fun i _ ↦
    (tendsto_const_nhds.sub (hcoord_lim i)).pow 2).const_mul _

/-- Automatic `AEStronglyMeasurable` regularity of `oracleLoss` for any exact `classD0`
biased-risk minimizer under coordinatewise a.e.-measurable observations. -/
theorem aestronglyMeasurable_oracleLoss_of_isBiasedD0Minimizer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedD0Minimizer σ h hn b (fun i ↦ X i ω) (dhat ω)) :
    AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P := by
  classical
  let wD0 : ℕ → ℝ → ℝ := fun k ↦
    let q := ratStepFun (enumRatStepParam k).2.1 (enumRatStepParam k).2.2
    if q ∈ unitMonoClass then q else fun _ ↦ 0
  have hwD0_mem : ∀ k, wD0 k ∈ unitMonoClass := fun k ↦ by
    dsimp only [wD0]
    split_ifs with hq
    · exact hq
    · exact const_mem_unitMonoClass ⟨le_rfl, zero_le_one⟩
  have hwD0_bv : ∀ k, BoundedVariationOn (wD0 k) Set.univ := fun k ↦
    ne_top_of_le_ne_top ENNReal.one_ne_top (unitMonoClass_subset_unitBVClass (hwD0_mem k)).2
  let candD0 : (Fin n → ℝ) → ℕ → ℝ → ℝ := fun x k t ↦
    (sampleMin hn x - b) + lambdaBound hn b x * wD0 k t
  have hcand_mem : ∀ x k, candD0 x k ∈ classD0 hn b x := fun x k ↦ by
    have hL : 0 ≤ lambdaBound hn b x := lambdaBound_nonneg hn hb x
    have hw := mem_unitMonoClass_iff.mp (hwD0_mem k)
    refine mem_classD0_iff.mpr ⟨fun t ↦ ⟨?_, ?_⟩,
      fun t₁ t₂ ht ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw.2 ht) hL)⟩
    · dsimp only [candD0]; nlinarith [(hw.1 t).1, hL]
    · dsimp only [candD0]; rw [lambdaBound_def] at hL ⊢; nlinarith [(hw.1 t).2, hL]
  have hmeas_all : ∀ k, (∀ i, Measurable (fun x : Fin n → ℝ ↦ candD0 x k (x i))) ∧
      Measurable (fun x : Fin n → ℝ ↦ biasedRisk σ h (candD0 x k) x) := fun k ↦
    measurable_biasedRisk_affine σ hh hn b ((measurable_sampleMin hn).sub_const b) (hwD0_bv k)
  refine aestronglyMeasurable_oracleLoss_of_dense_cand hn θ hX hcand_mem
    (fun k i ↦ (hmeas_all k).1 i) (fun k ↦ (hmeas_all k).2)
    (fun x d hd ε hε ↦ ?_)
    (fun x ↦ let ⟨dStar, hdStar⟩ := exists_isBiasedD0Minimizer σ hh hn hb x
      ⟨dStar, hdStar.1, hdStar.2⟩)
    (fun ω _ hd ↦ biasedRisk_sub_minimizer_ge_sq_of_mem_classD0 hh (hdhat ω) hd)
    (fun ω ↦ (hdhat ω).1)
  obtain ⟨u, hu, hdu⟩ := exists_unitMonoClass_of_mem_classD0 hn hb hd
  let K : ℝ := 2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x + 1
  have hK : 0 < K := by
    have := lambdaBound_nonneg hn hb x
    positivity
  obtain ⟨q, hq, hpt, hl1⟩ := exists_ratUnitMonoClass_approx x
    (ν := fun _ ↦ volume) (w := fun _ ↦ deriv (kdeEst h x))
    (fun _ ↦ (integrable_deriv_kdeEst hh x).abs) hu (div_pos hε hK)
  obtain ⟨p, hp⟩ := hq.1
  obtain ⟨k, hk⟩ := surjective_enumRatStepParam p
  have hw_eq : wD0 k = q := by
    dsimp only [wD0]
    rw [hk, ← hp]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hq.2).elim
  refine ⟨k, ?_⟩
  have hu_bv : BoundedVariationOn u Set.univ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (unitMonoClass_subset_unitBVClass hu).2
  have hdiff := biasedRisk_affine_diff_le σ hh hn hb x (sampleMin hn x - b) (hwD0_bv k) hu_bv
    (classD0_subset_classC0 hn b x (hcand_mem x k))
    (by rw [← funext hdu]; exact classD0_subset_classC0 hn b x hd)
    (fun i ↦ by rw [hw_eq]; exact (hpt i).le)
    (by rw [hw_eq]; exact (hl1 ⟨0, hn⟩).le)
    (fun t ↦ (unitMonoClass_subset_unitBVClass (hwD0_mem k)).1 t)
    (fun t ↦ (unitMonoClass_subset_unitBVClass hu).1 t)
  rw [← funext hdu] at hdiff
  have hstrict : (2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x) * (ε / K) < ε := by
    have hnn : 0 ≤ 2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x := by
      have := lambdaBound_nonneg hn hb x; positivity
    calc (2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x) * (ε / K)
        < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (div_pos hε hK)
      _ = ε := mul_div_cancel₀ ε hK.ne'
  linarith [(abs_le.mp hdiff).2]

/-- Automatic `AEStronglyMeasurable` regularity of `oracleLoss` for any exact `classC0`
biased-risk minimizer under coordinatewise a.e.-measurable observations. -/
theorem aestronglyMeasurable_oracleLoss_of_isBiasedC0Minimizer
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {σ h : ℝ} (hh : 0 < h)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 ≤ b) (θ : Fin n → ℝ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {dhat : Ω → ℝ → ℝ}
    (hdhat : ∀ ω, IsBiasedC0Minimizer σ h hn b (fun i ↦ X i ω) (dhat ω)) :
    AEStronglyMeasurable (fun ω ↦ oracleLoss θ (dhat ω) (fun i ↦ X i ω)) P := by
  classical
  let clampHalf : (ℝ → ℝ) → ℝ → ℝ := fun f t ↦ max (-(1 / 2 : ℝ)) (min (1 / 2 : ℝ) (f t))
  let wC0 : ℕ → ℝ → ℝ := fun k ↦
    let w := clampHalf (ratStepFun (enumRatStepParam k).2.1 (enumRatStepParam k).2.2)
    if eVariationOn w Set.univ ≤ 1 then w else fun _ ↦ 0
  have hwC0_mem : ∀ k, wC0 k ∈ halfUnitBVClass := fun k ↦ by
    dsimp only [wC0]
    split_ifs with hvar
    · refine mem_halfUnitBVClass_iff.mpr ⟨fun t ↦ abs_le.mpr ?_, hvar⟩
      dsimp only [clampHalf]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · exact zero_mem_halfUnitBVClass
  have hwC0_bv : ∀ k, BoundedVariationOn (wC0 k) Set.univ := fun k ↦
    bddVar_of_halfUnitBV (hwC0_mem k)
  let candC0 : (Fin n → ℝ) → ℕ → ℝ → ℝ := fun x k t ↦
    (sampleMin hn x + sampleMax hn x) / 2 + lambdaBound hn b x * wC0 k t
  have hcand_mem : ∀ x k, candC0 x k ∈ classC0 hn b x := fun x k ↦
    mem_classC0_of_mem_halfUnitBVClass hn hb x (hwC0_mem k)
  have hmeas_all : ∀ k, (∀ i, Measurable (fun x : Fin n → ℝ ↦ candC0 x k (x i))) ∧
      Measurable (fun x : Fin n → ℝ ↦ biasedRisk σ h (candC0 x k) x) := fun k ↦
    measurable_biasedRisk_affine σ hh hn b
      (((measurable_sampleMin hn).add (measurable_sampleMax hn)).div_const 2) (hwC0_bv k)
  refine aestronglyMeasurable_oracleLoss_of_dense_cand hn θ hX hcand_mem
    (fun k i ↦ (hmeas_all k).1 i) (fun k ↦ (hmeas_all k).2)
    (fun x d hd ε hε ↦ ?_)
    (fun x ↦ let ⟨dStar, hdStar⟩ := exists_isBiasedC0Minimizer σ hh hn hb x
      ⟨dStar, hdStar.1, hdStar.2⟩)
    (fun ω _ hd ↦ biasedRisk_sub_minimizer_ge_sq_of_mem_classC0 hh (hdhat ω) hd)
    (fun ω ↦ (hdhat ω).1)
  obtain ⟨u, hu, hdu⟩ := exists_halfUnitBVClass_of_mem_classC0 hn hb hd
  let K : ℝ := 2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x + 1
  have hK : 0 < K := by
    have := lambdaBound_nonneg hn hb x
    positivity
  obtain ⟨q, hq, hpt, hl1⟩ := exists_ratUnitBVClass_approx x
    (ν := fun _ ↦ volume) (w := fun _ ↦ deriv (kdeEst h x))
    (fun _ ↦ (integrable_deriv_kdeEst hh x).abs) (halfUnitBVClass_subset_unitBVClass hu)
    (div_pos hε hK)
  obtain ⟨p, hp⟩ := hq.1
  obtain ⟨k, hk⟩ := surjective_enumRatStepParam p
  have hclamp_var : eVariationOn (clampHalf q) Set.univ ≤ 1 := by
    refine (iSup_le fun ⟨m, s, hs, _⟩ ↦ ?_).trans (mem_unitBVClass_iff.mp hq.2).2
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (eVariationOn.sum_le (f := q) (s := Set.univ) (n := m) hs fun _ ↦ trivial)
    simp only [edist_dist, Real.dist_eq, clampHalf]
    exact ENNReal.ofReal_le_ofReal (abs_clamp_sub_le (-(1 / 2)) (1 / 2) _ _)
  have hw_eq : wC0 k = clampHalf q := by
    dsimp only [wC0]
    rw [hk, ← hp]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hclamp_var).elim
  have hu_clamp : ∀ t, clampHalf u t = u t := fun t ↦ by
    have hbd := abs_le.mp ((mem_halfUnitBVClass_iff.mp hu).1 t)
    dsimp only [clampHalf]
    rw [min_eq_right hbd.2, max_eq_right hbd.1]
  have herr_le : ∀ t, |wC0 k t - u t| ≤ |q t - u t| := fun t ↦ by
    conv_lhs => rw [hw_eq, ← hu_clamp t]
    exact abs_clamp_sub_le (-(1 / 2)) (1 / 2) (q t) (u t)
  refine ⟨k, ?_⟩
  have hq_bv : BoundedVariationOn q Set.univ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mem_unitBVClass_iff.mp hq.2).2
  have hu_bv : BoundedVariationOn u Set.univ := bddVar_of_halfUnitBV hu
  have hq_int : Integrable (fun y ↦ |q y - u y| * |deriv (kdeEst h x) y|) volume :=
    ((integrable_deriv_kdeEst hh x).abs.const_mul 2).mono'
      ((continuous_abs.measurable.comp ((measurable_of_boundedVariationOn hq_bv).sub
        (measurable_of_boundedVariationOn hu_bv))).mul
        (continuous_abs.measurable.comp (measurable_deriv _))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
          (by linarith [(mem_unitBVClass_iff.mp hq.2).1 y,
            (halfUnitBVClass_subset_unitBVClass hu).1 y])) (abs_nonneg _))
  have hw_int : Integrable (fun y ↦ |wC0 k y - u y| * |deriv (kdeEst h x) y|) volume :=
    hq_int.mono'
      ((continuous_abs.measurable.comp ((measurable_of_boundedVariationOn (hwC0_bv k)).sub
        (measurable_of_boundedVariationOn hu_bv))).mul
        (continuous_abs.measurable.comp (measurable_deriv _))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        exact mul_le_mul_of_nonneg_right (herr_le y) (abs_nonneg _))
  have hdiff := biasedRisk_affine_diff_le σ hh hn hb x ((sampleMin hn x + sampleMax hn x) / 2)
    (hwC0_bv k) hu_bv (hcand_mem x k) (by rw [← funext hdu]; exact hd)
    (fun i ↦ (herr_le (x i)).trans (hpt i).le)
    ((integral_mono hw_int hq_int fun y ↦
      mul_le_mul_of_nonneg_right (herr_le y) (abs_nonneg _)).trans (hl1 ⟨0, hn⟩).le)
    (fun t ↦ (halfUnitBVClass_subset_unitBVClass (hwC0_mem k)).1 t)
    (fun t ↦ (halfUnitBVClass_subset_unitBVClass hu).1 t)
  rw [← funext hdu] at hdiff
  have hstrict : (2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x) * (ε / K) < ε := by
    have hnn : 0 ≤ 2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x := by
      have := lambdaBound_nonneg hn hb x; positivity
    calc (2 * (lambdaBound hn b x) ^ 2 + 2 * σ ^ 2 * lambdaBound hn b x) * (ε / K)
        < K * (ε / K) := mul_lt_mul_of_pos_right (by dsimp [K]; linarith) (div_pos hε hK)
      _ = ε := mul_div_cancel₀ ε hK.ne'
  linarith [(abs_le.mp hdiff).2]

end AutomaticMeasurability

end Papers.arxiv_2205_00336
