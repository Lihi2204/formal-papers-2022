module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caroline Hillairet, Anthony Reveillac, "On
   the chaotic expansion for counting processes", arXiv:2209.01972,
   https://arxiv.org/abs/2209.01972, DOI: https://doi.org/10.1214/24-ejp1193. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01972.HawkesWellPosedness

import all Papers.arxiv_2209_01972.Preliminaries
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Linear Hawkes Coupling, Pathwise Uniqueness, and Bounded-Mark Truncation

Formalizes the almost-sure Hawkes SDE characterization, pathwise uniqueness, and coupling of
`(hawkesH, hawkesLambda)` with the bounded-mark truncated system `(hawkesTruncH, hawkesTruncLambda)`
on $\Omega^M$ from Section 4.2 (`\label{th:explicitHawkes}`) of Hillairet and Réveillac, *On the
chaotic expansion for counting processes* (`arXiv:2209.01972`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2209.01972».hawkesLambda_eq_sde_ae`,
  `Papers.«arxiv-2209.01972».hawkesH_eq_sde_ae`,
  `Papers.«arxiv-2209.01972».hawkesH_counting_paths_ae`,
  `Papers.«arxiv-2209.01972».isLinearHawkesProcess_hawkesH`.
- `Papers.«arxiv-2209.01972».hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top`,
  `Papers.«arxiv-2209.01972».hawkesSDE_pathwise_unique`,
  `Papers.«arxiv-2209.01972».hawkesSDE_pathwise_unique_of_le`.
- `Papers.«arxiv-2209.01972».hawkesOmegaM`,
  `Papers.«arxiv-2209.01972».hawkesOmegaM_def`,
  `Papers.«arxiv-2209.01972».mem_hawkesOmegaM_iff`,
  `Papers.«arxiv-2209.01972».hawkesOmegaM_mono`,
  `Papers.«arxiv-2209.01972».iSup_hawkesLambda_le_of_mem_hawkesOmegaM`,
  `Papers.«arxiv-2209.01972».mem_hawkesOmegaM_iff_iSup_le`,
  `Papers.«arxiv-2209.01972».hawkesTruncLambda_eq_hawkesLambda_of_mem_hawkesOmegaM`,
  `Papers.«arxiv-2209.01972».hawkesLambda_le_add_mul_hawkesH`,
  `Papers.«arxiv-2209.01972».poissonP_compl_hawkesOmegaM_le_integral`,
  `Papers.«arxiv-2209.01972».poissonP_compl_hawkesOmegaM_le`,
  `Papers.«arxiv-2209.01972».tendsto_poissonP_compl_hawkesOmegaM_of_bound`,
  `Papers.«arxiv-2209.01972».ae_exists_hawkesOmegaM_of_bound`,
  `Papers.«arxiv-2209.01972».tendsto_poissonP_compl_hawkesOmegaM_of_integrable_iSup`,
  `Papers.«arxiv-2209.01972».ae_exists_hawkesOmegaM_of_integrable_iSup`.

## Source correspondence

- `main.tex`:
  - `\label{eq:Hawkes}` (`main.tex:824-833`): `hawkesLambda_eq_sde_ae`, `hawkesH_eq_sde_ae`,
    `hawkesH_counting_paths_ae`, `isLinearHawkesProcess_hawkesH`.
  - Pathwise uniqueness (`main.tex:855, 871`): `hawkesSDE_pathwise_unique`,
    `hawkesSDE_pathwise_unique_of_le`.
  - `\label{eq:HawkesM}` and Markov tail (`main.tex:856-872, 913`): `hawkesOmegaM`,
    `hawkesTruncLambda_eq_hawkesLambda_of_mem_hawkesOmegaM`, `poissonP_compl_hawkesOmegaM_le`,
    `tendsto_poissonP_compl_hawkesOmegaM_of_bound`, `ae_exists_hawkesOmegaM_of_bound`,
    `tendsto_poissonP_compl_hawkesOmegaM_of_integrable_iSup`,
    `ae_exists_hawkesOmegaM_of_integrable_iSup`.

## Formalization notes

- In the Markov bound in `main.tex:858`, the printed upper bound replaces $\mu T$ in
  $\mathbb{E}[H_T] \le \frac{\mu T}{1 - \|\Phi\|_1}$ by $\|\Phi\|_1$; formalized with the exact
  bound $(\mu + C (\mu T / (1 - \|\Phi\|_1))) / M$ (`poissonP_compl_hawkesOmegaM_le`).
- As noted in `HawkesSDE.lean`, `\label{eq:HawkesM}` (`main.tex:866`) writes the untruncated
  $\lambda_s$ inside $H_t^M$; coupling on $\Omega^M$ holds with the self-consistent truncated
  system (`hawkesTruncLambda_eq_hawkesLambda_of_mem_hawkesOmegaM`).
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2209_01972

/-! ### 1. Almost-Sure Hawkes SDE and Linear Hawkes Process -/

/-- Almost surely under `poissonP`, `hawkesLambda μ Φ` satisfies the Poisson-imbedded linear
Hawkes intensity equation at time `t`. -/
theorem hawkesLambda_eq_sde_ae {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, hawkesLambda μ Φ t ω = μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0 := by
  filter_upwards [ae_hawkesHENN_lt_top hμ hΦ t] with ω hω
  have hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite :=
    (finite_of_hawkesHENN_lt_top hω).subset fun _ ⟨hx, h0, hlt, hle⟩ ↦ ⟨hx, h0, hlt.le, hle⟩
  exact hawkesLambda_eq_sde_of_finite hμ hΦ.nonneg hfin

/-- Almost surely under `poissonP`, `hawkesH μ Φ` satisfies the Poisson-imbedded counting
equation at time `t`. -/
theorem hawkesH_eq_sde_ae {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, hawkesH μ Φ t ω = ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then 1 else 0 := by
  filter_upwards [ae_hawkesHENN_lt_top hμ hΦ t] with ω hω
  exact (hawkesH_eq_sde_and_ncard_of_finite μ Φ (finite_of_hawkesHENN_lt_top hω)).2

/-- If `hawkesHENN μ Φ T ω < ⊤`, then `hawkesLambdaENN μ Φ t ω < ⊤` for all `t ≤ T`. -/
theorem hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0} {ω : ConfigX}
    (hH : hawkesHENN μ Φ T ω < ⊤) {t : ℝ≥0} (ht : t ≤ T) :
    hawkesLambdaENN μ Φ t ω < ⊤ := by
  have hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite :=
    (finite_of_hawkesHENN_lt_top hH).subset fun _ ⟨hx, h0, hlt, hle⟩ ↦
      ⟨hx, h0, hlt.le.trans ht, hle⟩
  exact (hawkesLambdaENN_eq_sde_and_lt_top_of_finite μ Φ hfin).1

private lemma processJump_hawkesH_eq {μ : ℝ} {Φ : ℝ → ℝ} {ω : ConfigX}
    (hHfin : ∀ t : ℝ≥0, hawkesHENN μ Φ t ω < ⊤) (hdist : Set.InjOn Prod.fst ω.pts)
    {s : ℝ≥0} (hs : 0 < s) :
    (∀ x ∈ ω.pts, x.1 = s → (x.2 : ℝ) ≤ hawkesLambda μ Φ s ω →
      processJump (hawkesH μ Φ) s ω = 1) ∧
    ((¬ ∃ x ∈ ω.pts, x.1 = s ∧ (x.2 : ℝ) ≤ hawkesLambda μ Φ s ω) →
      processJump (hawkesH μ Φ) s ω = 0) := by
  classical
  let A : ℝ≥0 → Set SpaceX := fun u ↦
    {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ u ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}
  have hAfin : ∀ u : ℝ≥0, (A u).Finite := fun u ↦ finite_of_hawkesHENN_lt_top (hHfin u)
  have hH_eq : ∀ u : ℝ≥0, hawkesH μ Φ u ω = ((A u).ncard : ℝ) := fun u ↦
    (hawkesH_eq_sde_and_ncard_of_finite μ Φ (hAfin u)).1
  let S_lt : Finset SpaceX := (hAfin s).toFinset.filter (fun x ↦ x.1 < s)
  obtain ⟨u₀, hu₀_lt, hAu₀⟩ : ∃ u₀ < s, A u₀ = {x ∈ A s | x.1 < s} := by
    by_cases hne : S_lt.Nonempty
    · have hu₀_lt := (Finset.sup'_lt_iff hne).mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
      refine ⟨S_lt.sup' hne Prod.fst, hu₀_lt, ?_⟩
      ext x; refine ⟨fun hx ↦ ⟨⟨hx.1, hx.2.1, hx.2.2.1.trans hu₀_lt.le, hx.2.2.2⟩,
        hx.2.2.1.trans_lt hu₀_lt⟩, fun hx ↦ ⟨hx.1.1, hx.1.2.1, Finset.le_sup' Prod.fst
          (Finset.mem_filter.mpr ⟨(hAfin s).mem_toFinset.mpr hx.1, hx.2⟩), hx.1.2.2.2⟩⟩
    · refine ⟨0, hs, ?_⟩
      ext x; refine ⟨fun hx ↦ False.elim (lt_irrefl 0 (hx.2.1.trans_le hx.2.2.1)), fun hx ↦ ?_⟩
      exact False.elim (hne ⟨x, Finset.mem_filter.mpr ⟨(hAfin s).mem_toFinset.mpr hx.1, hx.2⟩⟩)
  have hleft : leftLimProcess (hawkesH μ Φ) s ω = hawkesH μ Φ u₀ ω := by
    rw [leftLimProcess_of_pos _ hs]
    have hle_u₀ : ∀ u : Set.Iio s, hawkesH μ Φ u.1 ω ≤ hawkesH μ Φ u₀ ω := fun u ↦ by
      rw [hH_eq u.1, hH_eq u₀]
      refine Nat.cast_le.mpr (Set.ncard_le_ncard (fun x hx ↦ ?_) (hAfin u₀))
      rw [hAu₀]; exact ⟨⟨hx.1, hx.2.1, hx.2.2.1.trans u.2.le, hx.2.2.2⟩, hx.2.2.1.trans_lt u.2⟩
    have : Nonempty (Set.Iio s) := ⟨⟨0, hs⟩⟩
    have hbdd : BddAbove (Set.range fun u : Set.Iio s ↦ hawkesH μ Φ u.1 ω) :=
      ⟨hawkesH μ Φ u₀ ω, by rintro _ ⟨u, rfl⟩; exact hle_u₀ u⟩
    exact le_antisymm (ciSup_le hle_u₀) (le_ciSup hbdd ⟨u₀, hu₀_lt⟩)
  let J : Set SpaceX := {x ∈ A s | x.1 = s}
  have hdisj : Disjoint (A u₀) J := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [hAu₀] at hx1; exact ne_of_lt hx1.2 hx2.2
  have hunion : A u₀ ∪ J = A s := by
    ext x; rw [Set.mem_union, hAu₀]; constructor
    · rintro (h | h) <;> exact h.1
    · intro hx; rcases lt_or_eq_of_le hx.2.2.1 with hlt | heq
      · exact Or.inl ⟨hx, hlt⟩
      · exact Or.inr ⟨hx, heq⟩
  have hcard : (A s).ncard = (A u₀).ncard + J.ncard := by
    rw [← hunion, Set.ncard_union_eq hdisj (hAfin u₀) ((hAfin s).subset fun _ h ↦ h.1)]
  rw [processJump_apply, hleft, hH_eq s, hH_eq u₀, hcard, Nat.cast_add, add_sub_cancel_left]
  have hJ_iff : ∀ x : SpaceX, x ∈ J ↔ x ∈ ω.pts ∧ x.1 = s ∧ (x.2 : ℝ) ≤ hawkesLambda μ Φ s ω :=
    fun x ↦ by
      refine ⟨fun hx ↦ ⟨hx.1.1, hx.2, ?_⟩, fun ⟨hxω, hxs, hle⟩ ↦ ?_⟩
      · have hlt := hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top (hHfin s) le_rfl
        rw [← hx.2] at hlt; rw [hawkesLambda_apply, ← hx.2]
        exact (coe_le_iff_coe_le_toReal hlt.ne).mp hx.1.2.2.2
      · have hlt := hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top (hHfin s) le_rfl
        rw [← hxs] at hlt; rw [hawkesLambda_apply, ← hxs] at hle
        exact ⟨⟨hxω, hxs ▸ hs, hxs.le, (coe_le_iff_coe_le_toReal hlt.ne).mpr hle⟩, hxs⟩
  have hJsub : J.Subsingleton := fun x₁ hx₁ x₂ hx₂ ↦
    hdist hx₁.1.1 hx₂.1.1 (hx₁.2.trans hx₂.2.symm)
  constructor
  · intro x hxω hxs hle
    have hJx : J = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨(hJ_iff x).mpr ⟨hxω, hxs, hle⟩, fun y hy ↦ hJsub hy ((hJ_iff x).mpr ⟨hxω, hxs, hle⟩)⟩
    rw [hJx, Set.ncard_singleton, Nat.cast_one]
  · intro hno
    have hJe : J = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ hno ⟨y, (hJ_iff y).mp hy⟩
    rw [hJe, Set.ncard_empty, Nat.cast_zero]

/-- Almost surely under `poissonP`, the sample paths of `hawkesH μ Φ` are monotone,
right-continuous, `ℕ`-valued, and simple (jumps of size at most `1`). -/
theorem hawkesH_counting_paths_ae {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    ∀ᵐ ω ∂poissonP, Monotone (fun t ↦ hawkesH μ Φ t ω) ∧
      (∀ t : ℝ≥0, ContinuousWithinAt (fun s ↦ hawkesH μ Φ s ω) (Set.Ici t) t) ∧
      (∀ t : ℝ≥0, ∃ n : ℕ, hawkesH μ Φ t ω = (n : ℝ)) ∧
      (∀ s : ℝ≥0, 0 < s → processJump (hawkesH μ Φ) s ω ≤ 1) := by
  classical
  filter_upwards [ae_forall_hawkesHENN_lt_top hμ hΦ, ae_poissonP_distinct_fst] with ω hHfin hdist
  refine ⟨fun _ _ hst ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun s hs ↦ ?_⟩
  · dsimp only; rw [hawkesH_apply, hawkesH_apply]
    exact ENNReal.toReal_mono (hHfin _).ne (hawkesHENN_mono μ Φ ω hst)
  · let A : ℝ≥0 → Set SpaceX := fun u ↦
      {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ u ∧ (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}
    have hAfin : ∀ u : ℝ≥0, (A u).Finite := fun u ↦ finite_of_hawkesHENN_lt_top (hHfin u)
    have hH_eq : ∀ u : ℝ≥0, hawkesH μ Φ u ω = ((A u).ncard : ℝ) := fun u ↦
      (hawkesH_eq_sde_and_ncard_of_finite μ Φ (hAfin u)).1
    let S_gt : Finset SpaceX := (hAfin (t + 1)).toFinset.filter (fun x ↦ t < x.1)
    obtain ⟨t₁, ht₁_gt, hconst⟩ : ∃ t₁ : ℝ≥0, t < t₁ ∧ ∀ s ∈ Set.Ico t t₁, A s = A t := by
      by_cases hne : S_gt.Nonempty
      · obtain ⟨b, hb_mem, hb_min⟩ := S_gt.exists_min_image Prod.fst hne
        have hbT : b.1 ≤ t + 1 :=
          ((hAfin (t + 1)).mem_toFinset.mp (Finset.mem_filter.mp hb_mem).1).2.2.1
        refine ⟨b.1, (Finset.mem_filter.mp hb_mem).2, fun s hs ↦ ?_⟩
        ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1.trans hs.1, hx.2.2.2⟩⟩
        have hx_t1 : x ∈ A (t + 1) :=
          ⟨hx.1, hx.2.1, hx.2.2.1.trans (hs.2.le.trans hbT), hx.2.2.2⟩
        refine ⟨hx.1, hx.2.1, le_of_not_gt fun htx ↦ ?_, hx.2.2.2⟩
        have hle := hb_min x (Finset.mem_filter.mpr ⟨(hAfin (t + 1)).mem_toFinset.mpr hx_t1, htx⟩)
        exact not_lt_of_ge (hle.trans hx.2.2.1) hs.2
      · refine ⟨t + 1, lt_add_one t, fun s hs ↦ ?_⟩
        ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ⟨hx.1, hx.2.1, hx.2.2.1.trans hs.1, hx.2.2.2⟩⟩
        have hx_t1 : x ∈ A (t + 1) := ⟨hx.1, hx.2.1, hx.2.2.1.trans hs.2.le, hx.2.2.2⟩
        refine ⟨hx.1, hx.2.1, le_of_not_gt fun htx ↦ ?_, hx.2.2.2⟩
        exact hne ⟨x, Finset.mem_filter.mpr ⟨(hAfin (t + 1)).mem_toFinset.mpr hx_t1, htx⟩⟩
    have hev : (fun s ↦ hawkesH μ Φ s ω) =ᶠ[𝓝[Set.Ici t] t] (fun _ ↦ hawkesH μ Φ t ω) := by
      filter_upwards [Ico_mem_nhdsGE ht₁_gt] with s hs
      rw [hH_eq s, hH_eq t, hconst s hs]
    exact continuousWithinAt_const.congr_of_eventuallyEq hev rfl
  · exact ⟨_, (hawkesH_eq_sde_and_ncard_of_finite μ Φ (finite_of_hawkesHENN_lt_top (hHfin t))).1⟩
  · by_cases hex : ∃ x ∈ ω.pts, x.1 = s ∧ (x.2 : ℝ) ≤ hawkesLambda μ Φ s ω
    · obtain ⟨x, hxω, hxs, hle⟩ := hex
      rw [(processJump_hawkesH_eq hHfin hdist hs).1 x hxω hxs hle]
    · rw [(processJump_hawkesH_eq hHfin hdist hs).2 hex]; norm_num

private lemma natFiltration_window_invariant {s : ℝ≥0} {A : Set ConfigX}
    (hA : MeasurableSet[natFiltration s] A) (ω : ConfigX) :
    ω.window (Set.Icc 0 s ×ˢ Set.univ) ∈ A ↔ ω ∈ A := by
  let W : ConfigX → ConfigX := PointConfig.window (Set.Icc 0 s ×ˢ Set.univ)
  let mW : MeasurableSpace ConfigX := MeasurableSpace.comap W ⊤
  have hle : natFiltration s ≤ mW := by
    refine iSup₂_le fun B hBm ↦ iSup_le fun hBsub ↦ ?_
    rintro U ⟨S, _, rfl⟩
    refine ⟨(fun η : ConfigX ↦ canonN η B) ⁻¹' S, trivial, ?_⟩
    ext η; simp only [Set.mem_preimage]
    have hN : canonN (W η) B = canonN η B := by
      rw [canonN_def, canonN_def,
        PointConfig.toMeasure_window _ (measurableSet_Icc.prod MeasurableSet.univ),
        Measure.restrict_apply hBm, Set.inter_eq_left.mpr hBsub]
    change (canonN (W η) B ∈ S ↔ canonN η B ∈ S); rw [hN]
  rcases hle A hA with ⟨C, _, rfl⟩
  have hWW : W (W ω) = W ω := by
    dsimp only [W]; rw [PointConfig.window_window, Set.inter_self]
  simp only [Set.mem_preimage]; rw [hWW]

private lemma lintegral_Ioc_hawkesLambdaENN_lt_top {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∫⁻ ω, (∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), hawkesLambdaENN μ Φ r.toNNReal ω) ∂poissonP < ⊤ := by
  have hmL : Measurable fun p : ℝ × ConfigX ↦ hawkesLambdaENN μ Φ p.1.toNNReal p.2 :=
    (measurable_hawkesLambdaENN_uncurry μ hΦ.measurable).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  rw [← lintegral_prod_symm _ hmL.aemeasurable, lintegral_prod _ hmL.aemeasurable]
  calc ∫⁻ r in Set.Ioc (0 : ℝ) (t : ℝ), ∫⁻ ω, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP
      ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) (t : ℝ), ENNReal.ofReal (μ / (1 - l1Norm Φ)) :=
        setLIntegral_mono' measurableSet_Ioc fun r _ ↦ lintegral_hawkesLambdaENN_le hμ hΦ _
    _ = ENNReal.ofReal (μ / (1 - l1Norm Φ)) * ENNReal.ofReal (t : ℝ) := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma ae_integrableOn_hawkesLambda {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (t : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, IntegrableOn (fun r : ℝ ↦ hawkesLambda μ Φ r.toNNReal ω)
      (Set.Ioc (0 : ℝ) (t : ℝ)) := by
  have hmL : Measurable fun p : ConfigX × ℝ ↦ hawkesLambdaENN μ Φ p.2.toNNReal p.1 :=
    (measurable_hawkesLambdaENN_uncurry μ hΦ.measurable).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  filter_upwards [ae_lt_top hmL.lintegral_prod_right'
    (lintegral_Ioc_hawkesLambdaENN_lt_top hμ hΦ t).ne] with ω hω
  refine ⟨((measurable_hawkesLambda_uncurry μ hΦ.measurable).comp
    (measurable_real_toNNReal.prodMk measurable_const)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (setLIntegral_mono' measurableSet_Ioc fun r _ ↦ ?_) hω
  rw [Real.eNorm_eq_ofReal (hawkesLambda_nonneg μ Φ r.toNNReal ω), hawkesLambda_apply]
  exact ENNReal.ofReal_toReal_le

private lemma integrable_setIntegral_hawkesLambda {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) (s t : ℝ≥0) :
    Integrable (fun ω ↦ ∫ r in Set.Ioc (s : ℝ) (t : ℝ), hawkesLambda μ Φ r.toNNReal ω)
      poissonP := by
  have hm : Measurable fun p : ConfigX × ℝ ↦ hawkesLambda μ Φ p.2.toNNReal p.1 :=
    (measurable_hawkesLambda_uncurry μ hΦ.measurable).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  refine ⟨hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine lt_of_le_of_lt (lintegral_mono fun ω ↦ ?_)
    (lintegral_Ioc_hawkesLambdaENN_lt_top hμ hΦ t)
  refine (eNorm_integral_le_lintegral_eNorm _).trans
    ((lintegral_mono_set (Set.Ioc_subset_Ioc_left s.coe_nonneg)).trans
      (setLIntegral_mono' measurableSet_Ioc fun r _ ↦ ?_))
  rw [Real.eNorm_eq_ofReal (hawkesLambda_nonneg μ Φ r.toNNReal ω), hawkesLambda_apply]
  exact ENNReal.ofReal_toReal_le

/-- The canonical Picard solution `(hawkesH μ Φ, hawkesLambda μ Φ)` is a linear Hawkes process
on `(ConfigX, natFiltration, poissonP)` in the sense of Definition 4.3 (`IsLinearHawkesProcess`).
-/
theorem isLinearHawkesProcess_hawkesH {μ : ℝ} (hμ : 0 < μ) {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) :
    IsLinearHawkesProcess poissonP natFiltration μ Φ (hawkesH μ Φ) (hawkesLambda μ Φ) := by
  refine ⟨hμ, hΦ, adapted_hawkesH μ hΦ.measurable,
    isStronglyPredictable_hawkesLambda μ hΦ.measurable,
    Filter.Eventually.of_forall (hawkesH_zero μ Φ),
    hawkesH_counting_paths_ae hμ.le hΦ,
    fun t ↦ Filter.Eventually.of_forall (hawkesLambda_nonneg μ Φ t),
    ae_integrableOn_hawkesLambda hμ.le hΦ, ?_, integrable_hawkesH hμ.le hΦ,
    fun s t _ ↦ integrable_setIntegral_hawkesLambda hμ.le hΦ s t, ?_⟩
  · intro t
    classical
    filter_upwards [ae_forall_hawkesHENN_lt_top hμ.le hΦ, ae_poissonP_distinct_fst,
      hawkesLambda_eq_sde_ae hμ.le hΦ t] with ω hHfin hdist hsde
    rw [hsde]; congr 1
    let B : Set SpaceX := {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ) ≤ hawkesLambda μ Φ x.1 ω}
    have hBfin : B.Finite := (finite_of_hawkesHENN_lt_top (hHfin t)).subset fun x hx ↦ by
      have hlt := hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top (hHfin t) hx.2.2.1.le
      have hle := hx.2.2.2; rw [hawkesLambda_apply] at hle
      exact ⟨hx.1, hx.2.1, hx.2.2.1.le, (coe_le_iff_coe_le_toReal hlt.ne).mpr hle⟩
    let Tset : Set (Set.Ioo (0 : ℝ≥0) t) := {s | ∃ x ∈ B, x.1 = s.1}
    have hTfin : Tset.Finite := by
      let f : B → Set.Ioo (0 : ℝ≥0) t := fun x ↦ ⟨x.1.1, x.2.2.1, x.2.2.2.1⟩
      have _ := hBfin.to_subtype
      exact (Set.finite_range f).subset fun s ⟨x, hx, hxs⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxs⟩
    have htsum_rhs : (∑' x : ω.pts, if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧
        (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0) =
        ∑ x ∈ hBfin.toFinset, Φ ((t : ℝ) - (x.1 : ℝ)) :=
      tsum_pts_eq_sum_of_finite (M₀ := ℝ) (show {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
        (x.2 : ℝ) ≤ hawkesLambda μ Φ x.1 ω}.Finite from hBfin) fun z ↦ Φ ((t : ℝ) - (z.1 : ℝ))
    have htsum_lhs : (∑' s : Set.Ioo (0 : ℝ≥0) t,
        Φ ((t : ℝ) - (s.1 : ℝ)) * processJump (hawkesH μ Φ) s.1 ω) =
        ∑ s ∈ hTfin.toFinset, Φ ((t : ℝ) - (s.1 : ℝ)) := by
      rw [tsum_eq_sum (s := hTfin.toFinset) fun s hs ↦ ?_]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        obtain ⟨x, hx, hxs⟩ := hTfin.mem_toFinset.mp hs
        rw [(processJump_hawkesH_eq hHfin hdist s.2.1).1 x hx.1 hxs (hxs ▸ hx.2.2.2), mul_one]
      · have hno : ¬ ∃ x ∈ ω.pts, x.1 = s.1 ∧ (x.2 : ℝ) ≤ hawkesLambda μ Φ s.1 ω := by
          rintro ⟨x, hxω, hxs, hle⟩
          exact hs (hTfin.mem_toFinset.mpr
            ⟨x, ⟨hxω, hxs ▸ s.2.1, hxs ▸ s.2.2, hxs ▸ hle⟩, hxs⟩)
        rw [(processJump_hawkesH_eq hHfin hdist s.2.1).2 hno, mul_zero]
    rw [htsum_lhs, htsum_rhs]
    refine Finset.sum_bij (fun x hx ↦ (⟨x.1, (hBfin.mem_toFinset.mp hx).2.1,
        (hBfin.mem_toFinset.mp hx).2.2.1⟩ : Set.Ioo (0 : ℝ≥0) t))
      (fun x hx ↦ hTfin.mem_toFinset.mpr ⟨x, hBfin.mem_toFinset.mp hx, rfl⟩)
      (fun x₁ hx₁ x₂ hx₂ h ↦ hdist (hBfin.mem_toFinset.mp hx₁).1 (hBfin.mem_toFinset.mp hx₂).1
        (congrArg Subtype.val h))
      (fun s hs ↦ let ⟨x, hxB, hxs⟩ := hTfin.mem_toFinset.mp hs
        ⟨x, hBfin.mem_toFinset.mpr hxB, Subtype.ext hxs⟩)
      (fun _ _ ↦ rfl)
  · intro s t hst A hA
    classical
    have hAm : MeasurableSet A := natFiltration.le s A hA
    let D : ConfigX → ℝ≥0∞ := fun ω ↦ ∑' x : ω.pts,
      if s < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω then 1 else 0
    have hmL := measurable_hawkesLambdaENN_uncurry μ hΦ.measurable
    have hm_enn : Measurable ((↑) : ℝ≥0 → ℝ≥0∞) := ENNReal.continuous_coe.measurable
    let F : SpaceX × ConfigX → ℝ≥0∞ := fun q ↦
      if q.2 ∈ A ∧ s < q.1.1 ∧ q.1.1 ≤ t ∧ (q.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ q.1.1 q.2
        then 1 else 0
    have hFm : Measurable F := Measurable.ite
      ((hAm.preimage measurable_snd).inter
        ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
          ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
            (measurableSet_le (hm_enn.comp (measurable_snd.comp measurable_fst))
              (hmL.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))))))
      measurable_const measurable_const
    have hmecke := lintegral_tsum_poissonConfigMeasure (1 : ℝ≥0) lebesgueX hFm
    simp only [ENNReal.coe_one, one_mul, ← poissonP_def] at hmecke
    have hsum_lhs : (fun ω : ConfigX ↦ ∑' x : ω.pts, F (x.1, ω)) = A.indicator D := by
      funext ω; by_cases hω : ω ∈ A
      · rw [Set.indicator_of_mem hω]; exact tsum_congr fun x ↦ by simp [F, hω]
      · rw [Set.indicator_of_notMem hω]; exact tsum_eq_zero_iff.mpr fun x ↦ by simp [F, hω]
    have h_ins : ∀ (x : SpaceX) (ω : ConfigX), F (x, ω.insertPt x) = F (x, ω) := fun x ω ↦ by
      by_cases hxs : s < x.1
      · have hW : (ω.insertPt x).window (Set.Icc 0 s ×ˢ Set.univ) =
            ω.window (Set.Icc 0 s ×ˢ Set.univ) := by
          ext y; simp only [PointConfig.pts_window, PointConfig.pts_insertPt, Set.mem_inter_iff,
            Set.mem_insert_iff, Set.mem_prod, Set.mem_Icc, Set.mem_univ, and_true]
          refine ⟨?_, fun ⟨hy, h0, hys⟩ ↦ ⟨Or.inr hy, h0, hys⟩⟩
          rintro ⟨rfl | hy, h0, hys⟩
          · exact False.elim (not_le_of_gt hxs hys)
          · exact ⟨hy, h0, hys⟩
        have hmem : ω.insertPt x ∈ A ↔ ω ∈ A := by
          rw [← natFiltration_window_invariant hA (ω.insertPt x), hW,
            natFiltration_window_invariant hA ω]
        have hlam : hawkesLambdaENN μ Φ x.1 (ω.insertPt x) = hawkesLambdaENN μ Φ x.1 ω :=
          hawkesLambdaENN_insertPt_of_le μ Φ le_rfl ω
        simp only [F, hmem, hlam]
      · simp [F, hxs]
    have h_outer : Measurable fun x : SpaceX ↦ ∫⁻ ω, F (x, ω) ∂poissonP :=
      hFm.lintegral_prod_right'
    have hD_eq : ∫⁻ ω in A, D ω ∂poissonP = ∫⁻ ω in A,
        (∫⁻ r in Set.Ioc (s : ℝ) (t : ℝ), hawkesLambdaENN μ Φ r.toNNReal ω) ∂poissonP := by
      rw [← lintegral_indicator hAm, ← hsum_lhs, hmecke]
      simp_rw [h_ins, lebesgueX_def]
      rw [lintegral_prod _ h_outer.aemeasurable]
      have h_s (u : ℝ≥0) : (∫⁻ θ : ℝ≥0, ∫⁻ ω, F ((u, θ), ω) ∂poissonP ∂nnvolume) =
          if s < u ∧ u ≤ t then ∫⁻ ω in A, hawkesLambdaENN μ Φ u ω ∂poissonP else 0 := by
        by_cases hu : s < u ∧ u ≤ t
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h,
            lintegral_lintegral_swap (f := fun (θ : ℝ≥0) (ω : ConfigX) ↦ F ((u, θ), ω))
              (hFm.comp ((measurable_const.prodMk measurable_fst).prodMk
                measurable_snd)).aemeasurable,
            ← lintegral_indicator hAm]
          refine lintegral_congr fun ω ↦ ?_
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]
            have hm1 : MeasurableSet {θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ u ω} :=
              measurableSet_le hm_enn measurable_const
            have hind : (fun θ : ℝ≥0 ↦ F ((u, θ), ω)) =
                ({θ : ℝ≥0 | (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ u ω}).indicator 1 := by
              funext θ; dsimp only [F]
              by_cases h : (θ : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ u ω
              · rw [ite_eq_left_iff.mpr fun h' ↦ absurd ⟨hω, hu.1, hu.2, h⟩ h',
                  Set.indicator_of_mem h, Pi.one_apply]
              · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h'.2.2.2 h, Set.indicator_of_notMem h]
            rw [hind, lintegral_indicator_one hm1, TauCeti.nnvolume_setOf_coe_le]
          · rw [Set.indicator_of_notMem hω]
            exact (lintegral_congr fun θ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hω).trans
              lintegral_zero
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu]
          exact (lintegral_congr fun θ ↦ (lintegral_congr fun ω ↦
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.2.1, h.2.2.1⟩ hu).trans lintegral_zero).trans
            lintegral_zero
      simp_rw [h_s]
      have hm_pair : Measurable fun p : ℝ × ConfigX ↦ hawkesLambdaENN μ Φ p.1.toNNReal p.2 :=
        hmL.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
      have hm_r : Measurable fun r : ℝ ↦ ∫⁻ ω in A, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP :=
        hm_pair.lintegral_prod_right'
      let g : ℝ → ℝ≥0∞ := (Set.Ioc (s : ℝ) (t : ℝ)).indicator
        fun r ↦ ∫⁻ ω in A, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP
      have hgm : Measurable g := hm_r.indicator measurableSet_Ioc
      have hcomp : (fun u : ℝ≥0 ↦
          if s < u ∧ u ≤ t then ∫⁻ ω in A, hawkesLambdaENN μ Φ u ω ∂poissonP else 0) =
          fun u : ℝ≥0 ↦ g (u : ℝ) := funext fun u ↦ by
        by_cases hu : s < u ∧ u ≤ t
        · simp [g, hu, NNReal.coe_lt_coe.mpr hu.1, NNReal.coe_le_coe.mpr hu.2]
        · have hnot : (u : ℝ) ∉ Set.Ioc (s : ℝ) (t : ℝ) := fun h ↦
            hu ⟨NNReal.coe_lt_coe.mp h.1, NNReal.coe_le_coe.mp h.2⟩
          simp [g, hu, hnot]
      have h_nn : (∫⁻ u : ℝ≥0,
          (if s < u ∧ u ≤ t then ∫⁻ ω in A, hawkesLambdaENN μ Φ u ω ∂poissonP else 0)
          ∂nnvolume) = ∫⁻ r in Set.Ioc (s : ℝ) (t : ℝ),
            ∫⁻ ω in A, hawkesLambdaENN μ Φ r.toNNReal ω ∂poissonP := by
        rw [hcomp, ← lintegral_map hgm NNReal.continuous_coe.measurable, TauCeti.map_coe_nnvolume,
          lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset
            (show Set.Ioc (s : ℝ) (t : ℝ) ⊆ Set.Ici 0 from fun _ h ↦ s.coe_nonneg.trans h.1.le)]
      rw [h_nn]
      exact lintegral_lintegral_swap hm_pair.aemeasurable
    have h_lhs_nonneg : 0 ≤ᵐ[poissonP.restrict A] fun ω ↦ hawkesH μ Φ t ω - hawkesH μ Φ s ω := by
      filter_upwards [ae_restrict_of_ae (ae_hawkesHENN_lt_top hμ.le hΦ t)] with ω hω
      rw [hawkesH_apply, hawkesH_apply]
      exact sub_nonneg.mpr (ENNReal.toReal_mono hω.ne (hawkesHENN_mono μ Φ ω hst))
    have h_lhs_int : IntegrableOn (fun ω ↦ hawkesH μ Φ t ω - hawkesH μ Φ s ω) A poissonP :=
      ((integrable_hawkesH hμ.le hΦ t).sub (integrable_hawkesH hμ.le hΦ s)).integrableOn
    have h_lhs_eq : ENNReal.ofReal (∫ ω in A, (hawkesH μ Φ t ω - hawkesH μ Φ s ω) ∂poissonP) =
        ∫⁻ ω in A, D ω ∂poissonP := by
      rw [ofReal_integral_eq_lintegral_ofReal h_lhs_int h_lhs_nonneg]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_hawkesHENN_lt_top hμ.le hΦ t)] with ω hω
      have hH_add : hawkesHENN μ Φ t ω = hawkesHENN μ Φ s ω + D ω := by
        rw [hawkesHENN_apply, hawkesHENN_apply, ← tsum_add]
        refine tsum_congr fun x ↦ ?_
        rcases le_or_gt x.1.1 s with hxs | hxs
        · have hnot : ¬ (s < x.1.1 ∧ x.1.1 ≤ t ∧
              (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω) := fun h ↦ not_lt_of_ge hxs h.1
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, add_zero]
          by_cases h0 : (0 : ℝ≥0) < x.1.1 ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0.1, hxs.trans hst, h0.2⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨h0.1, hxs, h0.2⟩ h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.2⟩ h0,
              ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.2⟩ h0]
        · have hnot : ¬ ((0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ s ∧
              (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω) := fun h ↦ not_lt_of_ge h.2.1 hxs
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_add]
          by_cases ht : x.1.1 ≤ t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨lt_of_le_of_lt zero_le hxs, ht⟩ h,
              ite_eq_left_iff.mpr fun h ↦ absurd ⟨hxs, ht⟩ h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht,
              ite_eq_right_iff.mpr fun h ↦ absurd h.2 ht]
      have hD_lt : D ω < ⊤ := lt_of_le_of_lt (hH_add ▸ le_add_self) hω
      have hs_lt : hawkesHENN μ Φ s ω < ⊤ := (hawkesHENN_mono μ Φ ω hst).trans_lt hω
      rw [hawkesH_apply, hawkesH_apply, hH_add, ENNReal.toReal_add hs_lt.ne hD_lt.ne,
        add_sub_cancel_left, ENNReal.ofReal_toReal hD_lt.ne]
    have h_rhs_nonneg : 0 ≤ᵐ[poissonP.restrict A] fun ω ↦
        ∫ r in Set.Ioc (s : ℝ) (t : ℝ), hawkesLambda μ Φ r.toNNReal ω :=
      Filter.Eventually.of_forall fun ω ↦
        setIntegral_nonneg measurableSet_Ioc fun r _ ↦ hawkesLambda_nonneg μ Φ r.toNNReal ω
    have h_rhs_eq : ENNReal.ofReal (∫ ω in A,
        (∫ r in Set.Ioc (s : ℝ) (t : ℝ), hawkesLambda μ Φ r.toNNReal ω) ∂poissonP) =
        ∫⁻ ω in A, (∫⁻ r in Set.Ioc (s : ℝ) (t : ℝ), hawkesLambdaENN μ Φ r.toNNReal ω)
          ∂poissonP := by
      rw [ofReal_integral_eq_lintegral_ofReal
        (integrable_setIntegral_hawkesLambda hμ.le hΦ s t).integrableOn h_rhs_nonneg]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (ae_integrableOn_hawkesLambda hμ.le hΦ t),
        ae_restrict_of_ae (ae_forall_hawkesLambdaENN_lt_top hμ.le hΦ)] with ω hω_int hω_lt
      rw [ofReal_integral_eq_lintegral_ofReal
        (hω_int.mono_set (Set.Ioc_subset_Ioc_left s.coe_nonneg))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r _ ↦
          hawkesLambda_nonneg μ Φ r.toNNReal ω)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
      rw [hawkesLambda_apply, ENNReal.ofReal_toReal (hω_lt r.toNNReal).ne]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae h_lhs_nonneg)
      (integral_nonneg_of_ae h_rhs_nonneg)).mp (h_lhs_eq.trans (hD_eq.trans h_rhs_eq.symm))

/-! ### 2. Pathwise Uniqueness of the Hawkes SDE -/

/-- Pathwise uniqueness for the Poisson-imbedded linear Hawkes SDE on `[0, T]` under a finite
support condition on the union of accepted points. -/
theorem hawkesSDE_pathwise_unique {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : ∀ u ≥ 0, 0 ≤ Φ u)
    {ω : ConfigX} {T : ℝ≥0} {lam' H' : ℝ≥0 → ℝ}
    (hlam' : ∀ t ≤ T, lam' t = μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ lam' x.1.1
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0)
    (hH' : ∀ t ≤ T, H' t = ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ lam' x.1.1
        then 1 else 0)
    (hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ T ∧
      ((x.2 : ℝ) ≤ lam' x.1 ∨ (x.2 : ℝ) ≤ hawkesLambda μ Φ x.1 ω)}.Finite)
    (hlam_lt : ∀ t ≤ T, hawkesLambdaENN μ Φ t ω < ⊤) :
    ∀ t ≤ T, lam' t = hawkesLambda μ Φ t ω ∧ H' t = hawkesH μ Φ t ω := by
  have hfin_enn : ∀ t ≤ T, {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite := fun t ht ↦
    hfin.subset fun x ⟨hx, h0, hxt, hle⟩ ↦ ⟨hx, h0, hxt.trans ht, Or.inr (by
      rw [hawkesLambda_apply]
      exact (coe_le_iff_coe_le_toReal (hlam_lt x.1 (hxt.trans ht)).ne).mp hle)⟩
  have hlam_sde : ∀ t ≤ T, hawkesLambda μ Φ t ω = μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0 := fun t ht ↦
    hawkesLambda_eq_sde_of_finite hμ hΦ ((hfin_enn t ht).subset fun _ ⟨hx, h0, hlt, hle⟩ ↦
      ⟨hx, h0, hlt.le, hle⟩)
  have hH_sde : ∀ t ≤ T, hawkesH μ Φ t ω = ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then 1 else 0 := fun t ht ↦
    (hawkesH_eq_sde_and_ncard_of_finite μ Φ (hfin_enn t ht)).2
  let Δ : Set SpaceX := {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ T ∧
    ¬ ((x.2 : ℝ) ≤ lam' x.1 ↔ (x.2 : ℝ) ≤ hawkesLambda μ Φ x.1 ω)}
  have hΔ_fin : Δ.Finite := hfin.subset fun x ⟨hx, h0, hxT, hneq⟩ ↦ by
    refine ⟨hx, h0, hxT, ?_⟩
    by_contra hnot; push Not at hnot
    exact hneq ⟨fun h ↦ False.elim (not_le_of_gt hnot.1 h),
      fun h ↦ False.elim (not_le_of_gt hnot.2 h)⟩
  have hΔ_empty : Δ = ∅ := by
    by_contra hne
    obtain ⟨x₀', hx₀'⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      hΔ_fin.toFinset.exists_min_image Prod.fst ⟨x₀', hΔ_fin.mem_toFinset.mpr hx₀'⟩
    have hx₀ : x₀ ∈ Δ := hΔ_fin.mem_toFinset.mp hx₀_mem
    have hlam_eq_x₀ : lam' x₀.1 = hawkesLambda μ Φ x₀.1 ω := by
      rw [hlam' x₀.1 hx₀.2.2.1, hlam_sde x₀.1 hx₀.2.2.1]
      congr 1; refine tsum_congr fun x ↦ ?_
      by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < x₀.1
      · have hnot_Δ : x.1 ∉ Δ := fun hmem ↦
          not_le_of_gt hx.2 (hx₀_min x.1 (hΔ_fin.mem_toFinset.mpr hmem))
        have hiff : (x.1.2 : ℝ) ≤ lam' x.1.1 ↔ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω := by
          by_contra hcontr; exact hnot_Δ ⟨x.2, hx.1, hx.2.le.trans hx₀.2.2.1, hcontr⟩
        simp [hx.1, hx.2, hiff]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
          ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
    exact hx₀.2.2.2 (by rw [hlam_eq_x₀])
  intro t ht
  have hiff_all : ∀ x : ω.pts, x.1.1 ≤ T →
      ((x.1.2 : ℝ) ≤ lam' x.1.1 ↔ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω) := fun x hxT ↦ by
    by_cases h0 : (0 : ℝ≥0) < x.1.1
    · by_contra hcontr
      have hxΔ : x.1 ∈ Δ := ⟨x.2, h0, hxT, hcontr⟩
      rw [hΔ_empty] at hxΔ; exact hxΔ
    · have hno : ∀ y : ω.pts, ¬ ((0 : ℝ≥0) < y.1.1 ∧ y.1.1 < x.1.1) :=
        fun y hy ↦ h0 (hy.1.trans hy.2)
      have hlam1 : lam' x.1.1 = μ := by
        rw [hlam' x.1.1 hxT, tsum_congr fun y ↦ ite_eq_right_iff.mpr fun hy ↦
          False.elim (hno y ⟨hy.1, hy.2.1⟩), tsum_zero, add_zero]
      have hlam2 : hawkesLambda μ Φ x.1.1 ω = μ := by
        rw [hlam_sde x.1.1 hxT, tsum_congr fun y ↦ ite_eq_right_iff.mpr fun hy ↦
          False.elim (hno y ⟨hy.1, hy.2.1⟩), tsum_zero, add_zero]
      rw [hlam1, hlam2]
  constructor
  · rw [hlam' t ht, hlam_sde t ht]
    congr 1; refine tsum_congr fun x ↦ ?_
    by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t
    · simp [hx.1, hx.2, hiff_all x (hx.2.le.trans ht)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
  · rw [hH' t ht, hH_sde t ht]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t
    · simp [hx.1, hx.2, hiff_all x (hx.2.trans ht)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]

/-- Pathwise uniqueness specialization when both candidate intensities are bounded by `M` on
`[0, T]` and `hawkesHENN μ Φ T ω < ⊤`. -/
theorem hawkesSDE_pathwise_unique_of_le {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ} (hΦ : ∀ u ≥ 0, 0 ≤ Φ u)
    {ω : ConfigX} {T : ℝ≥0} {M : ℝ} {lam' H' : ℝ≥0 → ℝ}
    (hlam' : ∀ t ≤ T, lam' t = μ + ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ lam' x.1.1
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0)
    (hH' : ∀ t ≤ T, H' t = ∑' x : ω.pts,
      if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t ∧ (x.1.2 : ℝ) ≤ lam' x.1.1
        then 1 else 0)
    (hlam'_le : ∀ t ≤ T, lam' t ≤ M)
    (hlam_le : ∀ t ≤ T, hawkesLambda μ Φ t ω ≤ M)
    (hH_lt : hawkesHENN μ Φ T ω < ⊤) :
    ∀ t ≤ T, lam' t = hawkesLambda μ Φ t ω ∧ H' t = hawkesH μ Φ t ω := by
  have hfin : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 ≤ T ∧
      ((x.2 : ℝ) ≤ lam' x.1 ∨ (x.2 : ℝ) ≤ hawkesLambda μ Φ x.1 ω)}.Finite := by
    refine (ω.finite_inter (isBounded_rectTM T M.toNNReal)).subset fun x ⟨hx, _, hxT, hle⟩ ↦ ?_
    have hxM_real : (x.2 : ℝ) ≤ M :=
      hle.elim (fun h ↦ h.trans (hlam'_le x.1 hxT)) (fun h ↦ h.trans (hlam_le x.1 hxT))
    have hxM : x.2 ≤ M.toNNReal := NNReal.coe_le_coe.mp
      (by rwa [Real.coe_toNNReal M (x.2.coe_nonneg.trans hxM_real)])
    exact ⟨hx, mem_rectTM_iff.mpr ⟨hxT, hxM⟩⟩
  exact hawkesSDE_pathwise_unique hμ hΦ hlam' hH' hfin
    fun _ ht ↦ hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top hH_lt ht

/-! ### 3. Bounded-Mark Coupling on $\Omega^M$ and Markov Tail -/

/-- Good coupling event $\Omega^M := \{\omega : \forall t \le T,\, \lambda_t(\omega) \le M\}$
on which the Hawkes intensity stays bounded by `M` up to time `T`. -/
def hawkesOmegaM (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) : Set ConfigX :=
  {ω | ∀ t ≤ T, hawkesLambda μ Φ t ω ≤ (M : ℝ)}

/-- Definitional unfolding of `hawkesOmegaM`. -/
lemma hawkesOmegaM_def (M : ℝ≥0) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) :
    hawkesOmegaM M μ Φ T = {ω | ∀ t ≤ T, hawkesLambda μ Φ t ω ≤ (M : ℝ)} := (rfl)

@[simp, grind =] theorem mem_hawkesOmegaM_iff {M : ℝ≥0} {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0}
    {ω : ConfigX} :
    ω ∈ hawkesOmegaM M μ Φ T ↔ ∀ t ≤ T, hawkesLambda μ Φ t ω ≤ (M : ℝ) := Iff.rfl

/-- Monotonicity of `hawkesOmegaM M μ Φ T` in the mark cutoff `M`. -/
theorem hawkesOmegaM_mono {M₁ M₂ : ℝ≥0} (hM : M₁ ≤ M₂) (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0) :
    hawkesOmegaM M₁ μ Φ T ⊆ hawkesOmegaM M₂ μ Φ T := fun _ hω t ht ↦
  (hω t ht).trans (NNReal.coe_le_coe.mpr hM)

/-- Membership in `hawkesOmegaM M μ Φ T` implies `BddAbove` and `⨆ t ∈ [0, T], λ_t(ω) ≤ M`. -/
theorem iSup_hawkesLambda_le_of_mem_hawkesOmegaM {M : ℝ≥0} {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0}
    {ω : ConfigX} (hω : ω ∈ hawkesOmegaM M μ Φ T) :
    BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω) ∧
      (⨆ t : Set.Icc (0 : ℝ≥0) T, hawkesLambda μ Φ t.1 ω) ≤ (M : ℝ) := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω) :=
    ⟨(M : ℝ), by rintro _ ⟨t, rfl⟩; exact hω t.1 t.2.2⟩
  exact ⟨hbdd, (ciSup_le_iff hbdd).mpr fun t ↦ hω t.1 t.2.2⟩

/-- When `t ↦ hawkesLambda μ Φ t ω` is bounded above on `[0, T]`, membership in `hawkesOmegaM` is
equivalent to `⨆ t : Set.Icc 0 T, hawkesLambda μ Φ t.1 ω ≤ M`. -/
theorem mem_hawkesOmegaM_iff_iSup_le {M : ℝ≥0} {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0} {ω : ConfigX}
    (hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω)) :
    ω ∈ hawkesOmegaM M μ Φ T ↔
      (⨆ t : Set.Icc (0 : ℝ≥0) T, hawkesLambda μ Φ t.1 ω) ≤ (M : ℝ) := by
  have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, zero_le⟩⟩
  rw [mem_hawkesOmegaM_iff, ciSup_le_iff hbdd]
  exact ⟨fun h t ↦ h t.1 t.2.2, fun h t ht ↦ h ⟨t, zero_le, ht⟩⟩

/-- On $\Omega^M$ (where `hawkesLambdaENN μ Φ t ω < ⊤` on `[0, T]`), the bounded-mark truncated
system `(hawkesTruncH, hawkesTruncLambda)` agrees identically with `(hawkesH, hawkesLambda)` on
`[0, T]`. -/
theorem hawkesTruncLambda_eq_hawkesLambda_of_mem_hawkesOmegaM {M : ℝ≥0} {μ : ℝ} {Φ : ℝ → ℝ}
    {T : ℝ≥0} {ω : ConfigX} (hω : ω ∈ hawkesOmegaM M μ Φ T)
    (hlam_lt : ∀ t ≤ T, hawkesLambdaENN μ Φ t ω < ⊤) :
    ∀ t ≤ T, hawkesTruncLambda M μ Φ t ω = hawkesLambda μ Φ t ω ∧
      hawkesTruncH M μ Φ t ω = hawkesH μ Φ t ω := by
  let W : Set SpaceX := Set.univ ×ˢ Set.Icc 0 M
  let ωM : ConfigX := ω.window W
  have hmem_W : ∀ {x : SpaceX}, x.1 ≤ T → (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω →
      x ∈ W := fun {x} hxT hle ↦ by
    have hle' := (coe_le_iff_coe_le_toReal (hlam_lt x.1 hxT).ne).mp hle
    rw [← hawkesLambda_apply] at hle'
    exact ⟨trivial, zero_le, NNReal.coe_le_coe.mp (hle'.trans (hω x.1 hxT))⟩
  have hiter_eq : ∀ k : ℕ, ∀ t ≤ T,
      hawkesLambdaIterENN μ Φ k t ωM = hawkesLambdaIterENN μ Φ k t ω := by
    intro k; induction k with
    | zero => intro _ _; simp
    | succ k ih =>
      intro t htT
      rw [hawkesLambdaIterENN_succ, hawkesLambdaIterENN_succ]; congr 1
      rw [tsum_pts_window ω W (fun z ↦
        if (0 : ℝ≥0) < z.1 ∧ z.1 < t ∧ (z.2 : ℝ≥0∞) ≤ hawkesLambdaIterENN μ Φ k z.1 ωM
          then ENNReal.ofReal (Φ ((t : ℝ) - (z.1 : ℝ))) else 0)]
      refine tsum_congr fun x ↦ ?_
      by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t
      · have hxT : x.1.1 ≤ T := hx.2.le.trans htT
        by_cases hmem : x.1 ∈ W
        · simp [hmem, ih x.1.1 hxT]
        · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd
            (hmem_W hxT (h.2.2.trans (hawkesLambdaIterENN_le_hawkesLambdaENN μ Φ k x.1.1 ω))) hmem]
      · by_cases hmem : x.1 ∈ W
        · rw [Set.indicator_of_mem hmem,
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
            ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
        · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
  have hlamENN_eq : ∀ t ≤ T, hawkesLambdaENN μ Φ t ωM = hawkesLambdaENN μ Φ t ω := fun t ht ↦ by
    simp only [hawkesLambdaENN_apply]; exact iSup_congr fun k ↦ hiter_eq k t ht
  intro t htT
  refine ⟨by rw [hawkesTruncLambda_apply, hawkesLambda_apply, hawkesLambda_apply, hlamENN_eq t htT],
    ?_⟩
  rw [hawkesTruncH_apply, hawkesH_apply, hawkesH_apply]; congr 1
  rw [hawkesHENN_apply, hawkesHENN_apply, tsum_pts_window ω W (fun z ↦
    if (0 : ℝ≥0) < z.1 ∧ z.1 ≤ t ∧ (z.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ z.1 ωM
      then (1 : ℝ≥0∞) else 0)]
  refine tsum_congr fun x ↦ ?_
  by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 ≤ t
  · by_cases hmem : x.1 ∈ W
    · rw [Set.indicator_of_mem hmem, hlamENN_eq x.1.1 (hx.2.trans htT)]
    · rw [Set.indicator_of_notMem hmem,
        ite_eq_right_iff.mpr fun h ↦ absurd (hmem_W (hx.2.trans htT) h.2.2) hmem]
  · by_cases hmem : x.1 ∈ W
    · rw [Set.indicator_of_mem hmem,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
    · rw [Set.indicator_of_notMem hmem, ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]

/-- Deterministic upper bound $\lambda_t(\omega) \le \mu + C H_T(\omega)$ for $t \le T$ when
`0 ≤ Φ u ≤ C` on $[0, \infty)$ and `hawkesHENN μ Φ T ω < ⊤`. -/
theorem hawkesLambda_le_add_mul_hawkesH {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ₀ : ∀ u ≥ 0, 0 ≤ Φ u) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) {T : ℝ≥0} {ω : ConfigX}
    (hH : hawkesHENN μ Φ T ω < ⊤) :
    ∀ t ≤ T, hawkesLambda μ Φ t ω ≤ μ + C * hawkesH μ Φ T ω := by
  have hC : 0 ≤ C := (hΦ₀ 0 le_rfl).trans (hΦC 0 le_rfl)
  have hfinT := finite_of_hawkesHENN_lt_top hH
  have hH_ncard := (hawkesH_eq_sde_and_ncard_of_finite μ Φ hfinT).1
  intro t ht
  have hfint : {x ∈ ω.pts | (0 : ℝ≥0) < x.1 ∧ x.1 < t ∧
      (x.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1 ω}.Finite :=
    hfinT.subset fun _ ⟨hx, h0, hlt, hle⟩ ↦ ⟨hx, h0, hlt.le.trans ht, hle⟩
  rw [hawkesLambda_eq_sde_of_finite hμ hΦ₀ hfint]
  have hcongr : ∀ x : ω.pts,
      (if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0) =
      (if (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t ∧ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω
        then Φ ((t : ℝ) - (x.1.1 : ℝ)) else 0) := fun x ↦ by
    by_cases hx : (0 : ℝ≥0) < x.1.1 ∧ x.1.1 < t
    · have hlt := hawkesLambdaENN_lt_top_of_hawkesHENN_lt_top hH (hx.2.le.trans ht)
      by_cases hle : (x.1.2 : ℝ) ≤ hawkesLambda μ Φ x.1.1 ω
      · have hle' : (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω :=
          (coe_le_iff_coe_le_toReal hlt.ne).mpr (by rwa [← hawkesLambda_apply])
        rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2, hle⟩ h,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hx.1, hx.2, hle'⟩ h]
      · have hle' : ¬ (x.1.2 : ℝ≥0∞) ≤ hawkesLambdaENN μ Φ x.1.1 ω := fun h ↦ by
          have h' := (coe_le_iff_coe_le_toReal hlt.ne).mp h
          rw [← hawkesLambda_apply] at h'; exact hle h'
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hle,
          ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 hle']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx,
        ite_eq_right_iff.mpr fun h ↦ absurd ⟨h.1, h.2.1⟩ hx]
  simp_rw [hcongr]
  rw [tsum_pts_eq_sum_of_finite (M₀ := ℝ) hfint (fun z ↦ Φ ((t : ℝ) - (z.1 : ℝ))),
    hH_ncard, Set.ncard_eq_toFinset_card _ hfinT]
  have hsum_le : ∑ x ∈ hfint.toFinset, Φ ((t : ℝ) - (x.1 : ℝ)) ≤ ∑ _ ∈ hfint.toFinset, C :=
    Finset.sum_le_sum fun x hx ↦ hΦC _
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hfint.mem_toFinset.mp hx).2.2.1.le))
  have hsub : hfint.toFinset ⊆ hfinT.toFinset := fun x hx ↦
    hfinT.mem_toFinset.mpr (let h := hfint.mem_toFinset.mp hx
      ⟨h.1, h.2.1, h.2.2.1.le.trans ht, h.2.2.2⟩)
  have hcard_le : (hfint.toFinset.card : ℝ) ≤ (hfinT.toFinset.card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  calc μ + ∑ x ∈ hfint.toFinset, Φ ((t : ℝ) - (x.1 : ℝ))
      ≤ μ + ∑ _ ∈ hfint.toFinset, C := add_le_add_right hsum_le μ
    _ = μ + C * (hfint.toFinset.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ μ + C * (hfinT.toFinset.card : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left hcard_le hC) _

private lemma poissonP_le_ofReal_integral_div {f : ConfigX → ℝ} (hf_nn : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f poissonP) {M : ℝ≥0} (hM : 0 < M) :
    poissonP {ω | (M : ℝ) ≤ f ω} ≤ ENNReal.ofReal ((∫ ω, f ω ∂poissonP) / (M : ℝ)) := by
  have hmarkov :=
    mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hf_nn) hf_int (M : ℝ)
  rw [← ENNReal.ofReal_toReal (measure_ne_top poissonP _), ← measureReal_def]
  exact ENNReal.ofReal_le_ofReal
    ((le_div_iff₀ (NNReal.coe_pos.mpr hM)).mpr (by rw [mul_comm]; exact hmarkov))

private lemma tendsto_poissonP_compl_of_bound_fn {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0} (c : ℝ)
    (hc : ∀ M : ℝ≥0, 0 < M →
      poissonP (hawkesOmegaM M μ Φ T)ᶜ ≤ ENNReal.ofReal (c / (M : ℝ))) :
    Tendsto (fun M : ℝ≥0 ↦ poissonP (hawkesOmegaM M μ Φ T)ᶜ) atTop (nhds 0) := by
  have htend_enn : Tendsto (fun M : ℝ≥0 ↦ ENNReal.ofReal (c / (M : ℝ))) atTop (nhds 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_enn
    (Filter.Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ≥0)] with M hM
  exact hc M (lt_of_lt_of_le zero_lt_one hM)

/-- Markov tail estimate for `(hawkesOmegaM M μ Φ T)ᶜ` in terms of `∫ ω, hawkesH μ Φ T ω ∂poissonP`
when `0 ≤ Φ u ≤ C`. -/
theorem poissonP_compl_hawkesOmegaM_le_integral {M : ℝ≥0} (hM : 0 < M) {μ : ℝ} (hμ : 0 ≤ μ)
    {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0) :
    poissonP (hawkesOmegaM M μ Φ T)ᶜ ≤
      ENNReal.ofReal ((μ + C * ∫ ω, hawkesH μ Φ T ω ∂poissonP) / (M : ℝ)) := by
  let B : ConfigX → ℝ := fun ω ↦ μ + C * hawkesH μ Φ T ω
  have hC : 0 ≤ C := (hΦ.nonneg 0 le_rfl).trans (hΦC 0 le_rfl)
  have hB_nn : ∀ ω, 0 ≤ B ω := fun ω ↦ add_nonneg hμ (mul_nonneg hC (hawkesH_nonneg μ Φ T ω))
  have hB_int : Integrable B poissonP :=
    (integrable_const μ).add ((integrable_hawkesH hμ hΦ T).const_mul C)
  have hB_mean : ∫ ω, B ω ∂poissonP = μ + C * ∫ ω, hawkesH μ Φ T ω ∂poissonP := by
    rw [integral_add (integrable_const μ) ((integrable_hawkesH hμ hΦ T).const_mul C),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]
  have henn_le := hB_mean ▸ poissonP_le_ofReal_integral_div hB_nn hB_int hM
  have hsub : (hawkesOmegaM M μ Φ T)ᶜ ⊆
      {ω | (M : ℝ) ≤ B ω} ∪ {ω | ¬ hawkesHENN μ Φ T ω < ⊤} := by
    intro ω hω
    by_cases hH : hawkesHENN μ Φ T ω < ⊤
    · refine Or.inl ?_
      rw [Set.mem_compl_iff, mem_hawkesOmegaM_iff] at hω; push Not at hω
      obtain ⟨t, htT, hlt⟩ := hω
      exact (lt_of_lt_of_le hlt (hawkesLambda_le_add_mul_hawkesH hμ hΦ.nonneg hΦC hH t htT)).le
    · exact Or.inr hH
  have hnull : poissonP {ω | ¬ hawkesHENN μ Φ T ω < ⊤} = 0 :=
    ae_iff.mp (ae_hawkesHENN_lt_top hμ hΦ T)
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (by rw [hnull, add_zero]; exact henn_le))

/-- Closed-form Markov tail bound for `(hawkesOmegaM M μ Φ T)ᶜ` using the subcritical expectation
bound `E[H_T] ≤ μ T / (1 - ‖Φ‖₁)`. -/
theorem poissonP_compl_hawkesOmegaM_le {M : ℝ≥0} (hM : 0 < M) {μ : ℝ} (hμ : 0 ≤ μ)
    {Φ : ℝ → ℝ} (hΦ : IsHawkesKernel Φ) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0) :
    poissonP (hawkesOmegaM M μ Φ T)ᶜ ≤
      ENNReal.ofReal ((μ + C * (μ * (T : ℝ) / (1 - l1Norm Φ))) / (M : ℝ)) := by
  refine (poissonP_compl_hawkesOmegaM_le_integral hM hμ hΦ hΦC T).trans ?_
  have hC : 0 ≤ C := (hΦ.nonneg 0 le_rfl).trans (hΦC 0 le_rfl)
  have hE_le : ∫ ω, hawkesH μ Φ T ω ∂poissonP ≤ μ * (T : ℝ) / (1 - l1Norm Φ) := by
    rw [hawkesH_def, integral_toReal (measurable_hawkesHENN μ hΦ.measurable T).aemeasurable
      (ae_hawkesHENN_lt_top hμ hΦ T)]
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_hawkesHENN_le hμ hΦ T)
    rwa [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hμ T.coe_nonneg)
      (sub_nonneg.mpr hΦ.l1Norm_lt_one.le))] at h1
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (NNReal.coe_pos.mpr hM).le)
  exact add_le_add_right (mul_le_mul_of_nonneg_left hE_le hC) μ

private lemma ae_exists_hawkesOmegaM_of_tendsto {μ : ℝ} {Φ : ℝ → ℝ} {T : ℝ≥0}
    (htend : Tendsto (fun M : ℝ≥0 ↦ poissonP (hawkesOmegaM M μ Φ T)ᶜ) atTop (nhds 0)) :
    ∀ᵐ ω ∂poissonP, ∃ M : ℝ≥0, ω ∈ hawkesOmegaM M μ Φ T := by
  let E : Set ConfigX := ⋂ n : ℕ, (hawkesOmegaM (n : ℝ≥0) μ Φ T)ᶜ
  have hE_zero : poissonP E = 0 := le_antisymm
    (le_of_tendsto_of_tendsto' tendsto_const_nhds (htend.comp tendsto_natCast_atTop_atTop) fun n ↦
      measure_mono (Set.iInter_subset _ n)) zero_le
  have hsub : {ω : ConfigX | ¬ ∃ M : ℝ≥0, ω ∈ hawkesOmegaM M μ Φ T} ⊆ E := fun ω hω ↦
    Set.mem_iInter.mpr fun n hmem ↦ hω ⟨(n : ℝ≥0), hmem⟩
  exact ae_iff.mpr (measure_mono_null hsub hE_zero)

/-- Convergence of `poissonP (hawkesOmegaM M μ Φ T)ᶜ` to `0` as `M → ∞` for bounded `Φ`. -/
theorem tendsto_poissonP_compl_hawkesOmegaM_of_bound {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0) :
    Tendsto (fun M : ℝ≥0 ↦ poissonP (hawkesOmegaM M μ Φ T)ᶜ) atTop (nhds 0) :=
  tendsto_poissonP_compl_of_bound_fn (μ + C * (μ * (T : ℝ) / (1 - l1Norm Φ)))
    fun _ hM ↦ poissonP_compl_hawkesOmegaM_le hM hμ hΦ hΦC T

/-- Almost every configuration `ω` belongs to `hawkesOmegaM M μ Φ T` for some `M : ℝ≥0` when
`Φ` is bounded on `[0, ∞)`. -/
theorem ae_exists_hawkesOmegaM_of_bound {μ : ℝ} (hμ : 0 ≤ μ) {Φ : ℝ → ℝ}
    (hΦ : IsHawkesKernel Φ) {C : ℝ} (hΦC : ∀ u ≥ 0, Φ u ≤ C) (T : ℝ≥0) :
    ∀ᵐ ω ∂poissonP, ∃ M : ℝ≥0, ω ∈ hawkesOmegaM M μ Φ T :=
  ae_exists_hawkesOmegaM_of_tendsto (tendsto_poissonP_compl_hawkesOmegaM_of_bound hμ hΦ hΦC T)

/-- Remark 4.6 (`main.tex:913`): convergence `poissonP (hawkesOmegaM M μ Φ T)ᶜ → 0` under a
general integrable supremum assumption `Integrable (fun ω ↦ ⨆ t : Set.Icc 0 T, λ_t(ω))`
(guarded by a.s. `BddAbove` against Mathlib's totalized `sSup` on `ℝ`). -/
theorem tendsto_poissonP_compl_hawkesOmegaM_of_integrable_iSup (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    (hbdd : ∀ᵐ ω ∂poissonP,
      BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω))
    (hint : Integrable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, hawkesLambda μ Φ t.1 ω) poissonP) :
    Tendsto (fun M : ℝ≥0 ↦ poissonP (hawkesOmegaM M μ Φ T)ᶜ) atTop (nhds 0) := by
  let S : ConfigX → ℝ := fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, hawkesLambda μ Φ t.1 ω
  have hS_nn : ∀ ω, 0 ≤ S ω := fun ω ↦ by
    by_cases hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω)
    · exact (hawkesLambda_nonneg μ Φ 0 ω).trans (le_ciSup hb ⟨0, le_rfl, zero_le⟩)
    · dsimp only [S]; rw [iSup, Real.sSup_of_not_bddAbove hb]
  refine tendsto_poissonP_compl_of_bound_fn (∫ ω, S ω ∂poissonP) fun M hM ↦ ?_
  have henn_le := poissonP_le_ofReal_integral_div hS_nn hint hM
  have hsub : (hawkesOmegaM M μ Φ T)ᶜ ⊆ {ω | (M : ℝ) ≤ S ω} ∪
      {ω | ¬ BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω)} := by
    intro ω hω
    by_cases hb : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω)
    · refine Or.inl ?_
      rw [Set.mem_compl_iff, mem_hawkesOmegaM_iff_iSup_le hb] at hω
      exact (not_le.mp hω).le
    · exact Or.inr hb
  have hnull : poissonP
      {ω | ¬ BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω)} = 0 :=
    ae_iff.mp hbdd
  exact (measure_mono hsub).trans
    ((measure_union_le _ _).trans (by rw [hnull, add_zero]; exact henn_le))

/-- Remark 4.6 (`main.tex:913`): almost every configuration belongs to `hawkesOmegaM M μ Φ T` for
some `M : ℝ≥0` under an integrable a.s.-finite pathwise supremum on `[0, T]`. -/
theorem ae_exists_hawkesOmegaM_of_integrable_iSup (μ : ℝ) (Φ : ℝ → ℝ) (T : ℝ≥0)
    (hbdd : ∀ᵐ ω ∂poissonP,
      BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ hawkesLambda μ Φ t.1 ω))
    (hint : Integrable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, hawkesLambda μ Φ t.1 ω) poissonP) :
    ∀ᵐ ω ∂poissonP, ∃ M : ℝ≥0, ω ∈ hawkesOmegaM M μ Φ T :=
  ae_exists_hawkesOmegaM_of_tendsto
    (tendsto_poissonP_compl_hawkesOmegaM_of_integrable_iSup μ Φ T hbdd hint)

end Papers.arxiv_2209_01972
