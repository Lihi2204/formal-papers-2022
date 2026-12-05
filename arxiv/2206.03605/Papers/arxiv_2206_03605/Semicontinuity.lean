module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Comerford, Anca Radulescu, Kieran
   Cavanagh, "Mandelbrot sets for fixed template iterations", arXiv:2206.03605,
   https://arxiv.org/abs/2206.03605v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03605.Defs
public import Papers.arxiv_2206_03605.Perturbation

import Papers.arxiv_2206_03605.Boundedness
import Papers.arxiv_2206_03605.Connectedness

/-!
# Hausdorff Upper Semicontinuity and Discontinuity of Fixed-Template Mandelbrot Sets

This module formalizes Section 3 of Comerford, Rădulescu, and Cavanagh (`arXiv:2206.03605`):

1. **Theorem 3.1 (`tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero`)**: if
   $s : \mathbb{N} \to \mathrm{Fin}\,D$ is a full template and $\{s^N\}_{N \in \mathbb{N}}$
   converges to $s$ in the template metric, then
   $\lim_{N \to \infty} d(\mathcal{M}^{s^N}, \mathcal{M}^s) = 0$.
2. **Theorem 3.2 (`not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate`)**:
   when $D = d = 2$, $s = (0, 1, 1, \dots)$ (`limitTemplate`), and $\{s^N\}_{N \in \mathbb{N}}$
   converges to $s$ with $s^N \ne s$ infinitely often,
   $d(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ as $N \to \infty$, and consequently
   $d_H(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$.
3. **Periodic approximation family and $\mathbb{C}^2$-slice identification**: explicit periodic
   approximations $s^N$ of period $N + 1$ realizing Theorem 3.2, isometric $\mathbb{C}^2$
   identification $\mathcal{M}^s = \mathcal{M}^s_{\mathbb{C}^2} \times \{(2, 2)\}$ for $D = d = 2$,
   and an unconditional non-degenerate intended-domain joint witness.

## Main declarations

- `Papers.arxiv_2206_03605.tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero`
- `Papers.arxiv_2206_03605
  .not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate`
- `Papers.arxiv_2206_03605.not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate`
- `Papers.arxiv_2206_03605.periodicApproxTemplate`
- `Papers.arxiv_2206_03605.not_tendsto_hausdorffSemidist_periodicApproxTemplate_zero`
- `Papers.arxiv_2206_03605.not_tendsto_hausdorffDist_periodicApproxTemplate_zero`
- `Papers.arxiv_2206_03605.quadFixedTemplateMandelbrot`
- `Papers.arxiv_2206_03605.fixedTemplateMandelbrot_two_eq_prod`
- `Papers.arxiv_2206_03605.hausdorffSemidist_fixedTemplateMandelbrot_two_eq`
- `Papers.arxiv_2206_03605.hausdorffDist_fixedTemplateMandelbrot_two_eq`
- `Papers.arxiv_2206_03605.tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero`
- `Papers.arxiv_2206_03605
  .not_tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero_limitTemplate`
- `Papers.arxiv_2206_03605
  .not_tendsto_hausdorffDist_quadFixedTemplateMandelbrot_zero_limitTemplate`
- `Papers.arxiv_2206_03605
  .exists_nondegenerate_fixedTemplateMandelbrot_and_semicontinuity_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.03605v1`):
- Section 3, Theorem 3.1 (`\label{usc}`, lines 231–283):
  `tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero`,
  `tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero`.
- Section 3, Theorem 3.2 (`\label{counterexample}`, lines 303–308 and 349–481):
  `not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate`,
  `not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate`,
  `periodicApproxTemplate`, `not_tendsto_hausdorffSemidist_periodicApproxTemplate_zero`,
  `not_tendsto_hausdorffDist_periodicApproxTemplate_zero`.
- Section 3, Remarks on constant degree $2$ (lines 135 and 309, identifying $\mathcal{M}^s
  \subseteq \mathbb{C}^2 \times \{2\}^2$ with its $\mathbb{C}^2$ slice):
  `quadFixedTemplateMandelbrot`, `fixedTemplateMandelbrot_two_eq_prod`,
  `hausdorffSemidist_fixedTemplateMandelbrot_two_eq`,
  `hausdorffDist_fixedTemplateMandelbrot_two_eq`,
  `tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero`,
  `not_tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero_limitTemplate`,
  `not_tendsto_hausdorffDist_quadFixedTemplateMandelbrot_zero_limitTemplate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_03605

open Bornology Filter Function Metric Set
open scoped Topology

private lemma eventually_ball_finset {α β : Type*} {l : Filter α} {s : Finset β}
    {p : β → α → Prop} (hp : ∀ b ∈ s, ∀ᶠ a in l, p b a) :
    ∀ᶠ a in l, ∀ b ∈ s, p b a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s _ ih =>
    filter_upwards [hp b (Finset.mem_insert_self b s),
      ih fun x hx ↦ hp x (Finset.mem_insert_of_mem hx)] with a hb hs x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hb
    · exact hs x hx'

/-! ### Theorem 3.1: Hausdorff Upper Semicontinuity at Full Templates -/

/-- **Theorem 3.1 (`usc`)**: if $s : \mathbb{N} \to \mathrm{Fin}\,D$ is a full template and
$\{s^N\}_{N \in \mathbb{N}}$ converges to $s$ in the template metric, then
$\lim_{N \to \infty} d(\mathcal{M}^{s^N}, \mathcal{M}^s) = 0$. -/
theorem tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero {D d : ℕ}
    {s : ℕ → Fin D} (hs : IsFullTemplate s) {sSeq : ℕ → ℕ → Fin D}
    (htend : Tendsto (fun N ↦ templateDist (sSeq N) s) atTop (𝓝 0)) :
    Tendsto (fun N ↦
      Metric.hausdorffSemidist (fixedTemplateMandelbrot d (sSeq N))
        (fixedTemplateMandelbrot d s)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / 2
  have hη : 0 < η := half_pos hε
  have htend_pi : Tendsto sSeq atTop (𝓝 s) := tendsto_templateDist_zero_iff.mp htend
  have hcoord : ∀ k : ℕ, ∀ᶠ N in atTop, sSeq N k = s k := fun k ↦ by
    simpa only [nhds_discrete, tendsto_pure] using (tendsto_pi_nhds.mp htend_pi) k
  have hfull_ev : ∀ᶠ N in atTop, IsFullTemplate (sSeq N) := by
    have hall : ∀ᶠ N in atTop, ∀ i : Fin D, sSeq N (hs i).choose = s (hs i).choose :=
      eventually_all.mpr fun i : Fin D ↦ hcoord (hs i).choose
    filter_upwards [hall] with N hN i
    exact ⟨(hs i).choose, (hN i).trans (hs i).choose_spec⟩
  let M_s : Set ((Fin D → ℂ) × (Fin D → ℕ)) := fixedTemplateMandelbrot d s
  have hopen_nbhd : IsOpen {p : (Fin D → ℂ) × (Fin D → ℕ) | Metric.infDist p M_s < η} :=
    isOpen_lt (Metric.continuous_infDist_pt M_s) continuous_const
  let K_η : Set ((Fin D → ℂ) × (Fin D → ℕ)) :=
    closedDiscParamBox D d 2 \ {p | Metric.infDist p M_s < η}
  have hK_cpt : IsCompact K_η := (isCompact_closedDiscParamBox D d 2).diff hopen_nbhd
  have hex_nbhd : ∀ p : K_η, ∃ U : Set ((Fin D → ℂ) × (Fin D → ℕ)),
      IsOpen U ∧ p.1 ∈ U ∧
        ∀ᶠ N in atTop, Disjoint U (fixedTemplateMandelbrot d (sSeq N) ∩ K_η) := by
    rintro ⟨p, hpK⟩
    have hp_box : p ∈ closedDiscParamBox D d 2 := hpK.1
    have hp_not_nbhd : ¬ Metric.infDist p M_s < η := hpK.2
    have hp_not_Ms : p ∉ M_s := fun hpM ↦
      hp_not_nbhd (by simpa [Metric.infDist_zero_of_mem hpM] using hη)
    have hc_le2 : ∀ i, ‖p.1 i‖ ≤ 2 := fun i ↦ mem_closedBall_zero_iff.mp (hp_box.1 i)
    rw [mem_fixedTemplateMandelbrot_iff_forall_norm_le_two hc_le2] at hp_not_Ms
    push Not at hp_not_Ms
    obtain ⟨m_e, n_e, hmn, hgt⟩ := hp_not_Ms hp_box.2
    let U : Set ((Fin D → ℂ) × (Fin D → ℕ)) :=
      {q | 2 < ‖templateComp q.1 q.2 s m_e n_e 0‖}
    have hUo : IsOpen U :=
      isOpen_lt continuous_const (continuous_templateComp_param s m_e n_e 0).norm
    have hpre_ev : ∀ᶠ N in atTop, ∀ k < n_e, sSeq N k = s k := by
      have hfin : ∀ᶠ N in atTop, ∀ k ∈ Finset.range n_e, sSeq N k = s k :=
        eventually_ball_finset fun k _ ↦ hcoord k
      filter_upwards [hfin] with N hN k hk
      exact hN k (Finset.mem_range.mpr hk)
    refine ⟨U, hUo, hgt, ?_⟩
    filter_upwards [hpre_ev] with N hpre
    rw [Set.disjoint_left]
    rintro q hqU ⟨hqM, hqK⟩
    dsimp only [U, mem_ofPred_eq] at hqU
    have hcq : ∀ i, ‖q.1 i‖ ≤ 2 := fun i ↦ mem_closedBall_zero_iff.mp (hqK.1.1 i)
    have hq_le := ((mem_fixedTemplateMandelbrot_iff_forall_norm_le_two hcq).mp hqM).2 m_e n_e hmn
    have hcongr : templateComp q.1 q.2 s m_e n_e 0 = templateComp q.1 q.2 (sSeq N) m_e n_e 0 :=
      templateComp_congr_template q.1 q.2 (fun k _ hkn ↦ (hpre k hkn).symm) 0
    rw [hcongr] at hqU
    linarith
  choose U_of hUo_of hp_in_U hdisj_K using hex_nbhd
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover U_of hUo_of fun p hp ↦
    mem_iUnion.mpr ⟨⟨p, hp⟩, hp_in_U ⟨p, hp⟩⟩
  have ht_ev : ∀ᶠ N in atTop, ∀ p ∈ t,
      Disjoint (U_of p) (fixedTemplateMandelbrot d (sSeq N) ∩ K_η) :=
    eventually_ball_finset fun p _ ↦ hdisj_K p
  filter_upwards [hfull_ev, ht_ev] with N hfullN htN
  let M_N : Set ((Fin D → ℂ) × (Fin D → ℕ)) := fixedTemplateMandelbrot d (sSeq N)
  have hMN_sub : M_N ⊆ closedDiscParamBox D d 2 :=
    fixedTemplateMandelbrot_subset_closedDiscParamBox_two hfullN
  have hsemi_le : Metric.hausdorffSemidist M_N M_s ≤ η := by
    refine Metric.hausdorffSemidist_le_of_forall_le hη.le fun q hq ↦ ?_
    have hq_not_K : q ∉ K_η := by
      intro hqK
      obtain ⟨p, hp_t, hqU⟩ := mem_iUnion₂.mp (ht hqK)
      exact Set.disjoint_left.mp (htN p hp_t) hqU ⟨hq, hqK⟩
    have hq_nbhd : Metric.infDist q M_s < η := by
      by_contra hnot
      exact hq_not_K ⟨hMN_sub hq, hnot⟩
    exact hq_nbhd.le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Metric.hausdorffSemidist_nonneg M_N M_s)]
  dsimp only [η] at hsemi_le
  linarith

/-! ### Theorem 3.2: Failure of Lower Semicontinuity at `(0, 1, 1, …)` -/

/-- **Theorem 3.2 (`counterexample`, semidistance form)**: when $D = d = 2$ and
$s = (0, 1, 1, \dots)$ (`limitTemplate`), any sequence $\{s^N\}_{N \in \mathbb{N}}$ of binary
templates converging to $s$ with $s^N \ne s$ infinitely often satisfies
$d(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ as $N \to \infty$. -/
theorem not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate
    {sSeq : ℕ → ℕ → Fin 2}
    (htend : Tendsto (fun N ↦ templateDist (sSeq N) limitTemplate) atTop (𝓝 0))
    (hfreq : ∃ᶠ N in atTop, sSeq N ≠ limitTemplate) :
    ¬ Tendsto (fun N ↦
      Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N))) atTop (𝓝 0) := by
  classical
  obtain ⟨ε₀, ε₁, c₀, c₁, hε₀_pos, hε₀_le, hε₁_pos, hε₁_le, hc₀, hc₁, hsmall⟩ :=
    exists_concrete_counterexample_params
  let p₀ : (Fin 2 → ℂ) × (Fin 2 → ℕ) := (vec2 ↑c₀ ↑c₁, quadDeg2)
  have hp₀_mem : p₀ ∈ fixedTemplateMandelbrot 2 limitTemplate :=
    vec2_mem_fixedTemplateMandelbrot_limitTemplate hε₀_pos hε₀_le hε₁_pos hε₁_le hc₀ hc₁
  obtain ⟨η', hη', N₀, htrap⟩ :=
    exists_step_zero_one_one_zero_notMem_fixedTemplateMandelbrot
      hε₀_pos hε₀_le hε₁_pos hε₁_le hc₀ hc₁ hsmall
  let r : ℝ := min (η' / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hη') (by norm_num)
  have htend_pi : Tendsto sSeq atTop (𝓝 limitTemplate) :=
    tendsto_templateDist_zero_iff.mp htend
  have hpre_ev : ∀ᶠ N in atTop, ∀ k < N₀ + 2, sSeq N k = limitTemplate k := by
    have hfin : ∀ᶠ N in atTop, ∀ k ∈ Finset.range (N₀ + 2), sSeq N k = limitTemplate k :=
      eventually_ball_finset fun k _ ↦ by
        simpa only [nhds_discrete, tendsto_pure] using (tendsto_pi_nhds.mp htend_pi) k
    filter_upwards [hfin] with N hN k hk
    exact hN k (Finset.mem_range.mpr hk)
  have hfreq_both : ∃ᶠ N in atTop,
      (∀ k < N₀ + 2, sSeq N k = limitTemplate k) ∧ sSeq N ≠ limitTemplate :=
    (hfreq.and_eventually hpre_ev).mono fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
  intro hconv
  obtain ⟨N, hsemi_lt, hpre, hne⟩ :=
    ((Metric.tendsto_nhds.mp hconv r hr_pos).and_frequently hfreq_both).exists
  have hex_diff : ∃ k : ℕ, sSeq N k ≠ limitTemplate k := Function.ne_iff.mp hne
  let M : ℕ := Nat.find hex_diff
  have hM_ne : sSeq N M ≠ limitTemplate M := Nat.find_spec hex_diff
  have hM_min : ∀ k < M, sSeq N k = limitTemplate k :=
    fun k hk ↦ Classical.not_not.mp (Nat.find_min hex_diff hk)
  have hM_ge : N₀ + 2 ≤ M := by
    by_contra hlt
    exact hM_ne (hpre M (by omega))
  let N₁ : ℕ := M - 1
  have hN₁_ge : N₀ ≤ N₁ := by omega
  have hM_eq : N₁ + 1 = M := by omega
  have hu0 : sSeq N 0 = 0 := by
    rw [hM_min 0 (by omega), limitTemplate_zero]
  have hu1 : ∀ k, 1 ≤ k → k ≤ N₁ → sSeq N k = 1 := by
    intro k hk1 hk2
    rw [hM_min k (by omega), limitTemplate_of_ne_zero (by omega)]
  have huN : sSeq N (N₁ + 1) = 0 := by
    rw [hM_eq]
    have hlimM : limitTemplate M = 1 := limitTemplate_of_ne_zero (by omega)
    rw [hlimM] at hM_ne
    match hval : sSeq N M with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => exact absurd hval hM_ne
    | ⟨k + 2, hk⟩ => omega
  have hball_sub : Metric.ball p₀ r ⊆ (fixedTemplateMandelbrot 2 (sSeq N))ᶜ := by
    intro q hq hqM
    have hq_dist_lt_one : dist p₀ q < 1 := by
      rw [dist_comm]
      exact (Metric.mem_ball.mp hq).trans_le ((min_le_right _ _).trans (by norm_num))
    have hq2 : q.2 = quadDeg2 := (eq_snd_of_dist_param_lt_one hq_dist_lt_one).symm
    have hq1 : dist q.1 (vec2 ↑c₀ ↑c₁) < η' := by
      have h1 := ((mem_ball_param_iff hr_pos).mp hq).1
      rw [dist_pi_lt_iff hη']
      intro i
      have hi : dist (q.1 i) (p₀.1 i) < r := Metric.mem_ball.mp (h1 i)
      exact lt_trans hi ((min_le_left _ _).trans_lt (half_lt_self hη'))
    have hq_eq : q = (q.1, quadDeg2) := Prod.ext rfl hq2
    rw [hq_eq] at hqM
    exact htrap q.1 (sSeq N) N₁ hq1 hN₁_ge hu0 hu1 huN hqM
  have hr_le_inf : r ≤ Metric.infDist p₀ (fixedTemplateMandelbrot 2 (sSeq N)) := by
    refine (Metric.le_infDist (fixedTemplateMandelbrot_nonempty le_rfl (sSeq N))).mpr fun q hqM ↦ ?_
    by_contra hlt
    push Not at hlt
    rw [dist_comm] at hlt
    exact hball_sub (Metric.mem_ball.mpr hlt) hqM
  have hbdd_lim : Bornology.IsBounded (fixedTemplateMandelbrot 2 limitTemplate) :=
    (isCompact_fixedTemplateMandelbrot isFullTemplate_limitTemplate).isBounded
  have hinf_le_semi : Metric.infDist p₀ (fixedTemplateMandelbrot 2 (sSeq N)) ≤
      Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N)) :=
    Metric.infDist_le_hausdorffSemidist hbdd_lim hp₀_mem
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Metric.hausdorffSemidist_nonneg _ _)] at hsemi_lt
  linarith

/-- **Theorem 3.2 (`counterexample`, Hausdorff-distance form)**: under the hypotheses of
`not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate`, the full Hausdorff
distance $d_H(\mathcal{M}^s, \mathcal{M}^{s^N})$ does not converge to $0$. -/
theorem not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate
    {sSeq : ℕ → ℕ → Fin 2}
    (htend : Tendsto (fun N ↦ templateDist (sSeq N) limitTemplate) atTop (𝓝 0))
    (hfreq : ∃ᶠ N in atTop, sSeq N ≠ limitTemplate) :
    ¬ Tendsto (fun N ↦
      Metric.hausdorffDist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N))) atTop (𝓝 0) := by
  have htend_pi : Tendsto sSeq atTop (𝓝 limitTemplate) :=
    tendsto_templateDist_zero_iff.mp htend
  have hfull_ev : ∀ᶠ N in atTop, IsFullTemplate (sSeq N) := by
    have hall : ∀ᶠ N in atTop, ∀ i : Fin 2,
        sSeq N (isFullTemplate_limitTemplate i).choose =
          limitTemplate (isFullTemplate_limitTemplate i).choose :=
      eventually_all.mpr fun i : Fin 2 ↦ by
        simpa only [nhds_discrete, tendsto_pure] using
          (tendsto_pi_nhds.mp htend_pi) (isFullTemplate_limitTemplate i).choose
    filter_upwards [hall] with N hN i
    exact ⟨(isFullTemplate_limitTemplate i).choose,
      (hN i).trans (isFullTemplate_limitTemplate i).choose_spec⟩
  have hbdd_lim : Bornology.IsBounded (fixedTemplateMandelbrot 2 limitTemplate) :=
    (isCompact_fixedTemplateMandelbrot isFullTemplate_limitTemplate).isBounded
  have hle_ev : ∀ᶠ N in atTop,
      Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N)) ≤
      Metric.hausdorffDist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N)) := by
    filter_upwards [hfull_ev] with N hfullN
    have hbdd_N : Bornology.IsBounded (fixedTemplateMandelbrot 2 (sSeq N)) :=
      (isCompact_fixedTemplateMandelbrot hfullN).isBounded
    have hfin : Metric.hausdorffEDist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N)) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        (fixedTemplateMandelbrot_nonempty le_rfl limitTemplate)
        (fixedTemplateMandelbrot_nonempty le_rfl (sSeq N)) hbdd_lim hbdd_N
    exact Metric.hausdorffSemidist_le_hausdorffDist hfin
  intro hconv
  have hsemi : Tendsto (fun N ↦
      Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (sSeq N))) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.hausdorffSemidist_nonneg _ _) hle_ev hconv
  exact not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate htend hfreq hsemi

/-! ### Explicit Periodic Approximation Family -/

/-- Periodic binary template $s^N$ of period $N + 1$ with block $(0, 1, \dots, 1)$ of length
$N + 1$, approximating `limitTemplate` as $N \to \infty$. -/
@[expose] def periodicApproxTemplate (N : ℕ) : ℕ → Fin 2 :=
  fun k ↦ if k % (N + 1) = 0 then 0 else 1

/-- Definitional unfolding of `periodicApproxTemplate`. -/
theorem periodicApproxTemplate_def (N : ℕ) :
    periodicApproxTemplate N = fun k ↦ if k % (N + 1) = 0 then (0 : Fin 2) else 1 := rfl

/-- Prefix agreement `periodicApproxTemplate N k = limitTemplate k` for all $k < N + 1$. -/
theorem periodicApproxTemplate_eq_limitTemplate_of_lt {N k : ℕ} (hk : k < N + 1) :
    periodicApproxTemplate N k = limitTemplate k := by
  cases k with
  | zero => simp [periodicApproxTemplate_def]
  | succ k =>
    have hmod : (k + 1) % (N + 1) = k + 1 := Nat.mod_eq_of_lt hk
    simp [periodicApproxTemplate_def, hmod]

/-- Distinctness `periodicApproxTemplate N ≠ limitTemplate` for every $N \in \mathbb{N}$. -/
theorem periodicApproxTemplate_ne_limitTemplate (N : ℕ) :
    periodicApproxTemplate N ≠ limitTemplate := by
  intro heq
  have hval := congr_fun heq (N + 1)
  simp [periodicApproxTemplate_def] at hval

/-- Convergence `templateDist (periodicApproxTemplate N) limitTemplate → 0` as $N \to \infty$. -/
theorem tendsto_templateDist_periodicApproxTemplate :
    Tendsto (fun N ↦ templateDist (periodicApproxTemplate N) limitTemplate) atTop (𝓝 0) := by
  have hpow0 : Tendsto (fun N : ℕ ↦ 1 / (2 : ℝ) ^ (N + 1)) atTop (𝓝 0) := by
    have hlt1 : (2 : ℝ)⁻¹ < 1 := by norm_num
    exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp
      (tendsto_add_atTop_nat 1)).congr fun N ↦ by
        dsimp only [Function.comp_apply]
        rw [inv_pow, one_div]
  exact squeeze_zero (fun N ↦ templateDist_nonneg _ _)
    (fun N ↦ templateDist_le_one_div_pow
      (fun _ hk ↦ periodicApproxTemplate_eq_limitTemplate_of_lt hk) le_rfl)
    hpow0

/-- The periodic approximation family `periodicApproxTemplate` witnesses Theorem 3.2:
$d(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ as $N \to \infty$. -/
theorem not_tendsto_hausdorffSemidist_periodicApproxTemplate_zero :
    ¬ Tendsto (fun N ↦
      Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (periodicApproxTemplate N))) atTop (𝓝 0) :=
  not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate
    tendsto_templateDist_periodicApproxTemplate
    (Frequently.of_forall periodicApproxTemplate_ne_limitTemplate)

/-- The periodic approximation family `periodicApproxTemplate` witnesses Theorem 3.2 in full
Hausdorff distance: $d_H(\mathcal{M}^s, \mathcal{M}^{s^N}) \not\to 0$ as $N \to \infty$. -/
theorem not_tendsto_hausdorffDist_periodicApproxTemplate_zero :
    ¬ Tendsto (fun N ↦
      Metric.hausdorffDist (fixedTemplateMandelbrot 2 limitTemplate)
        (fixedTemplateMandelbrot 2 (periodicApproxTemplate N))) atTop (𝓝 0) :=
  not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate
    tendsto_templateDist_periodicApproxTemplate
    (Frequently.of_forall periodicApproxTemplate_ne_limitTemplate)

/-! ### Isometric $\mathbb{C}^2$-Slice Identification for $D = d = 2$ -/

/-- The quadratic $\mathbb{C}^2$ slice of the fixed-template Mandelbrot set for $D = d = 2$:
$\mathcal{M}^s_{\mathbb{C}^2} = \{c \in \mathbb{C}^2 \mid (c, (2, 2)) \in \mathcal{M}^s\}$. -/
@[expose] def quadFixedTemplateMandelbrot (s : ℕ → Fin 2) : Set (Fin 2 → ℂ) :=
  {c | (c, quadDeg2) ∈ fixedTemplateMandelbrot 2 s}

/-- Definitional unfolding of `quadFixedTemplateMandelbrot`. -/
theorem quadFixedTemplateMandelbrot_def (s : ℕ → Fin 2) :
    quadFixedTemplateMandelbrot s = {c | (c, quadDeg2) ∈ fixedTemplateMandelbrot 2 s} := rfl

/-- Membership characterization for `quadFixedTemplateMandelbrot`. -/
@[simp, grind =] theorem mem_quadFixedTemplateMandelbrot_iff {s : ℕ → Fin 2} {c : Fin 2 → ℂ} :
    c ∈ quadFixedTemplateMandelbrot s ↔ (c, quadDeg2) ∈ fixedTemplateMandelbrot 2 s := Iff.rfl

/-- Product decomposition $\mathcal{M}^s = \mathcal{M}^s_{\mathbb{C}^2} \times \{(2, 2)\}$ for
$D = d = 2$. -/
theorem fixedTemplateMandelbrot_two_eq_prod (s : ℕ → Fin 2) :
    fixedTemplateMandelbrot 2 s = quadFixedTemplateMandelbrot s ×ˢ {quadDeg2} := by
  ext p
  simp only [mem_prod, mem_singleton_iff, mem_quadFixedTemplateMandelbrot_iff]
  constructor
  · intro hp
    have hp2 : p.2 = quadDeg2 := by
      funext i
      have hi := hp.1 i
      rw [Set.mem_Icc] at hi
      rw [quadDeg2_apply]
      omega
    exact ⟨by simpa [hp2] using hp, hp2⟩
  · rintro ⟨hc, hp2⟩
    simpa [hp2] using hc

private lemma infDist_prod_singleton_quadDeg2 (B : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) :
    Metric.infDist (c, quadDeg2) (B ×ˢ {quadDeg2}) = Metric.infDist c B := by
  by_cases hB : B.Nonempty
  · have hBp : (B ×ˢ ({quadDeg2} : Set (Fin 2 → ℕ))).Nonempty :=
      hB.prod (singleton_nonempty quadDeg2)
    refine le_antisymm ?_ ?_
    · refine (Metric.le_infDist hB).mpr fun c' hc' ↦ ?_
      have hdist : dist c c' = dist (c, quadDeg2) (c', quadDeg2) := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      rw [hdist]
      exact Metric.infDist_le_dist_of_mem ⟨hc', mem_singleton quadDeg2⟩
    · refine (Metric.le_infDist hBp).mpr fun q hq ↦ ?_
      rcases hq with ⟨hq1, hq2⟩
      rw [mem_singleton_iff] at hq2
      have hdist : dist (c, quadDeg2) q = dist c q.1 := by
        rw [Prod.dist_eq, hq2, dist_self, max_eq_left dist_nonneg]
      rw [hdist]
      exact Metric.infDist_le_dist_of_mem hq1
  · rw [Set.not_nonempty_iff_eq_empty] at hB
    simp [hB]

/-- Isometric equality of Hausdorff semidistances between $\mathcal{M}^s \subseteq \mathbb{C}^2
\times \{2\}^2$ and its $\mathbb{C}^2$ slice $\mathcal{M}^s_{\mathbb{C}^2}$ (Remark after
Theorem 3.2). -/
theorem hausdorffSemidist_fixedTemplateMandelbrot_two_eq (s s' : ℕ → Fin 2) :
    Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 s) (fixedTemplateMandelbrot 2 s') =
      Metric.hausdorffSemidist
        (quadFixedTemplateMandelbrot s) (quadFixedTemplateMandelbrot s') := by
  rw [fixedTemplateMandelbrot_two_eq_prod s, fixedTemplateMandelbrot_two_eq_prod s',
    Metric.hausdorffSemidist_eq_sSup_infDist, Metric.hausdorffSemidist_eq_sSup_infDist]
  congr 1
  ext r
  simp only [mem_image, mem_prod, mem_singleton_iff, Prod.exists]
  refine ⟨?_, ?_⟩
  · rintro ⟨c, _, ⟨hc, rfl⟩, hr⟩
    exact ⟨c, hc, (infDist_prod_singleton_quadDeg2 _ c).symm.trans hr⟩
  · rintro ⟨c, hc, hr⟩
    exact ⟨c, quadDeg2, ⟨hc, rfl⟩, (infDist_prod_singleton_quadDeg2 _ c).trans hr⟩

private lemma infEDist_prod_singleton_quadDeg2 (B : Set (Fin 2 → ℂ)) (c : Fin 2 → ℂ) :
    Metric.infEDist (c, quadDeg2) (B ×ˢ {quadDeg2}) = Metric.infEDist c B := by
  refine le_antisymm ?_ ?_
  · refine Metric.le_infEDist.mpr fun c' hc' ↦ ?_
    have hedist : edist c c' = edist (c, quadDeg2) (c', quadDeg2) := by
      rw [Prod.edist_eq, edist_self, max_eq_left zero_le]
    rw [hedist]
    exact Metric.infEDist_le_edist_of_mem ⟨hc', mem_singleton quadDeg2⟩
  · refine Metric.le_infEDist.mpr fun q hq ↦ ?_
    rcases hq with ⟨hq1, hq2⟩
    rw [mem_singleton_iff] at hq2
    have hedist : edist (c, quadDeg2) q = edist c q.1 := by
      rw [Prod.edist_eq, hq2, edist_self, max_eq_left zero_le]
    rw [hedist]
    exact Metric.infEDist_le_edist_of_mem hq1

private lemma hausdorffESemidist_fixedTemplateMandelbrot_two_eq (s s' : ℕ → Fin 2) :
    Metric.hausdorffESemidist (fixedTemplateMandelbrot 2 s) (fixedTemplateMandelbrot 2 s') =
      Metric.hausdorffESemidist
        (quadFixedTemplateMandelbrot s) (quadFixedTemplateMandelbrot s') := by
  rw [fixedTemplateMandelbrot_two_eq_prod s, fixedTemplateMandelbrot_two_eq_prod s',
    Metric.hausdorffESemidist_def, Metric.hausdorffESemidist_def]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun p hp ↦ ?_
    rcases hp with ⟨hc, hp2⟩
    rw [mem_singleton_iff] at hp2
    have hp_eq : p = (p.1, quadDeg2) := Prod.ext rfl hp2
    rw [hp_eq, infEDist_prod_singleton_quadDeg2]
    exact le_iSup₂ (f := fun c _ ↦ Metric.infEDist c (quadFixedTemplateMandelbrot s')) p.1 hc
  · refine iSup₂_le fun c hc ↦ ?_
    rw [← infEDist_prod_singleton_quadDeg2]
    have hmem : (c, quadDeg2) ∈ quadFixedTemplateMandelbrot s ×ˢ ({quadDeg2} : Set (Fin 2 → ℕ)) :=
      ⟨hc, mem_singleton quadDeg2⟩
    exact le_iSup₂
      (f := fun p _ ↦ Metric.infEDist p (quadFixedTemplateMandelbrot s' ×ˢ {quadDeg2}))
      (c, quadDeg2) hmem

/-- Isometric equality of Hausdorff distances between $\mathcal{M}^s \subseteq \mathbb{C}^2
\times \{2\}^2$ and its $\mathbb{C}^2$ slice $\mathcal{M}^s_{\mathbb{C}^2}$ (Remark after
Theorem 3.2). -/
theorem hausdorffDist_fixedTemplateMandelbrot_two_eq (s s' : ℕ → Fin 2) :
    Metric.hausdorffDist (fixedTemplateMandelbrot 2 s) (fixedTemplateMandelbrot 2 s') =
      Metric.hausdorffDist
        (quadFixedTemplateMandelbrot s) (quadFixedTemplateMandelbrot s') := by
  simp only [Metric.hausdorffDist, Metric.hausdorffEDist_eq_max_hausdorffESemidist,
    hausdorffESemidist_fixedTemplateMandelbrot_two_eq]

/-- **Theorem 3.1 (`usc`, $\mathbb{C}^2$-slice form)**: if $s : \mathbb{N} \to \mathrm{Fin}\,2$
is a full template and $\{s^N\}_{N \in \mathbb{N}}$ converges to $s$ in `templateDist`, then
$\lim_{N \to \infty} d(\mathcal{M}^{s^N}_{\mathbb{C}^2}, \mathcal{M}^s_{\mathbb{C}^2}) = 0$. -/
theorem tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero
    {s : ℕ → Fin 2} (hs : IsFullTemplate s) {sSeq : ℕ → ℕ → Fin 2}
    (htend : Tendsto (fun N ↦ templateDist (sSeq N) s) atTop (𝓝 0)) :
    Tendsto (fun N ↦
      Metric.hausdorffSemidist (quadFixedTemplateMandelbrot (sSeq N))
        (quadFixedTemplateMandelbrot s)) atTop (𝓝 0) := by
  simpa only [← hausdorffSemidist_fixedTemplateMandelbrot_two_eq] using
    tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero (d := 2) hs htend

/-- **Theorem 3.2 (`counterexample`, $\mathbb{C}^2$-slice semidistance form)**: when
$s = (0, 1, 1, \dots)$ (`limitTemplate`) and $\{s^N\}_{N \in \mathbb{N}}$ converges to $s$ with
$s^N \ne s$ infinitely often, the quadratic $\mathbb{C}^2$-slice semidistance
$d(\mathcal{M}^s_{\mathbb{C}^2}, \mathcal{M}^{s^N}_{\mathbb{C}^2})$ does not converge to $0$. -/
theorem not_tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero_limitTemplate
    {sSeq : ℕ → ℕ → Fin 2}
    (htend : Tendsto (fun N ↦ templateDist (sSeq N) limitTemplate) atTop (𝓝 0))
    (hfreq : ∃ᶠ N in atTop, sSeq N ≠ limitTemplate) :
    ¬ Tendsto (fun N ↦
      Metric.hausdorffSemidist (quadFixedTemplateMandelbrot limitTemplate)
        (quadFixedTemplateMandelbrot (sSeq N))) atTop (𝓝 0) := by
  simpa only [← hausdorffSemidist_fixedTemplateMandelbrot_two_eq] using
    not_tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero_limitTemplate htend hfreq

/-- **Theorem 3.2 (`counterexample`, $\mathbb{C}^2$-slice Hausdorff-distance form)**: under the
hypotheses of `not_tendsto_hausdorffSemidist_quadFixedTemplateMandelbrot_zero_limitTemplate`,
the quadratic $\mathbb{C}^2$-slice Hausdorff distance
$d_H(\mathcal{M}^s_{\mathbb{C}^2}, \mathcal{M}^{s^N}_{\mathbb{C}^2})$ does not converge to $0$. -/
theorem not_tendsto_hausdorffDist_quadFixedTemplateMandelbrot_zero_limitTemplate
    {sSeq : ℕ → ℕ → Fin 2}
    (htend : Tendsto (fun N ↦ templateDist (sSeq N) limitTemplate) atTop (𝓝 0))
    (hfreq : ∃ᶠ N in atTop, sSeq N ≠ limitTemplate) :
    ¬ Tendsto (fun N ↦
      Metric.hausdorffDist (quadFixedTemplateMandelbrot limitTemplate)
        (quadFixedTemplateMandelbrot (sSeq N))) atTop (𝓝 0) := by
  simpa only [← hausdorffDist_fixedTemplateMandelbrot_two_eq] using
    not_tendsto_hausdorffDist_fixedTemplateMandelbrot_zero_limitTemplate htend hfreq

/-! ### Non-Degenerate Intended-Domain Joint Witness -/

/-- Unconditional non-degenerate intended-domain joint witness realizing full templates,
connectedness and compactness of $\mathcal{M}^s$ with distinct degrees $(2, 3)$, complete
invariance, Hausdorff upper semicontinuity (Theorem 3.1), and failure of lower semicontinuity
(Theorem 3.2). -/
theorem exists_nondegenerate_fixedTemplateMandelbrot_and_semicontinuity_witness :
    let c : Fin 2 → ℂ := vec2 (-1 : ℂ) 0
    let deg : Fin 2 → ℕ := vec2 2 3
    IsFullTemplate limitTemplate ∧
      c 0 ≠ 0 ∧
      deg 0 ≠ deg 1 ∧
      (c, deg) ∈ fixedTemplateMandelbrot 3 limitTemplate ∧
      IsConnected (filledJulia c deg limitTemplate) ∧
      IsConnected (juliaSet c deg limitTemplate) ∧
      iteratedFilledJulia c deg limitTemplate 0 ⊆ Metric.closedBall 0 2 ∧
      IsCompact (fixedTemplateMandelbrot 3 limitTemplate) ∧
      (templateComp c deg limitTemplate 0 1 '' iteratedBasinInf c deg limitTemplate 0 =
          iteratedBasinInf c deg limitTemplate 1 ∧
        templateComp c deg limitTemplate 0 1 '' iteratedFilledJulia c deg limitTemplate 0 =
          iteratedFilledJulia c deg limitTemplate 1 ∧
        templateComp c deg limitTemplate 0 1 '' iteratedJulia c deg limitTemplate 0 =
          iteratedJulia c deg limitTemplate 1) ∧
      Tendsto (fun N ↦
        Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 (periodicApproxTemplate N))
          (fixedTemplateMandelbrot 2 limitTemplate)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun N ↦
        Metric.hausdorffSemidist (fixedTemplateMandelbrot 2 limitTemplate)
          (fixedTemplateMandelbrot 2 (periodicApproxTemplate N))) atTop (𝓝 0) := by
  dsimp only
  let c : Fin 2 → ℂ := vec2 (-1 : ℂ) 0
  let deg : Fin 2 → ℕ := vec2 2 3
  have hdeg : ∀ i : Fin 2, 2 ≤ deg i := fun i ↦ by fin_cases i <;> decide
  have hdeg_mem : ∀ i : Fin 2, deg i ∈ Set.Icc 2 3 := fun i ↦ by fin_cases i <;> decide
  have horb0 : ∀ n : ℕ, 1 ≤ n → templateComp c deg limitTemplate 0 n 0 = -1 := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hn with h1 | hgt
      · have hn0 : n = 0 := by omega
        subst hn0
        simp [c, deg, templateStepMap_def, unicriticalStepMap_def]
      · rw [templateComp_succ_of_le c deg limitTemplate (Nat.zero_le n), ih (by omega),
          templateStepMap_def, unicriticalStepMap_def, limitTemplate_of_ne_zero (by omega)]
        simp only [c, deg, vec2_one, add_zero]
        norm_num
  have horb_pos : ∀ m n : ℕ, 1 ≤ m → m ≤ n → templateComp c deg limitTemplate m n 0 = 0 := by
    intro m n hm hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases eq_or_lt_of_le hmn with rfl | hlt
      · simp
      · rw [templateComp_succ_of_le c deg limitTemplate (by omega), ih (by omega),
          templateStepMap_def, unicriticalStepMap_def, limitTemplate_of_ne_zero (by omega)]
        simp [c, deg]
  have hmem : (c, deg) ∈ fixedTemplateMandelbrot 3 limitTemplate := by
    rw [mem_fixedTemplateMandelbrot_iff_forall_norm_le]
    refine ⟨hdeg_mem, fun m n hmn ↦ ?_⟩
    have hR : 3 ≤ templateEscapeRadius c := three_le_templateEscapeRadius c
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp; linarith
      · rw [horb0 n hn, norm_neg, norm_one]; linarith
    · rw [horb_pos m n hm hmn, norm_zero]; linarith
  exact ⟨isFullTemplate_limitTemplate,
    by simp,
    by decide,
    hmem,
    (mem_fixedTemplateMandelbrot_iff_isConnected_filledJulia.mp hmem).2,
    (mem_fixedTemplateMandelbrot_iff_isConnected_juliaSet.mp hmem).2,
    iteratedFilledJulia_subset_closedBall_two_of_mem_fixedTemplateMandelbrot hmem 0,
    isCompact_fixedTemplateMandelbrot isFullTemplate_limitTemplate,
    complete_invariance hdeg limitTemplate Nat.zero_lt_one,
    tendsto_hausdorffSemidist_fixedTemplateMandelbrot_zero (d := 2)
      isFullTemplate_limitTemplate tendsto_templateDist_periodicApproxTemplate,
    not_tendsto_hausdorffSemidist_periodicApproxTemplate_zero⟩

end Papers.arxiv_2206_03605
