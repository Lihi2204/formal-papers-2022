module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Thiparat Chotibut,
   Fryderyk Falniowski, Michal Misiurewicz, Georgios Piliouras, "Unpredictable dynamics in
   congestion games: memory loss can prevent chaos", arXiv:2201.10992 (v1),
   https://arxiv.org/abs/2201.10992. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Horseshoe.LiYorke
public import PaperLib.Dynamics.Interval.PeriodThreeEntropy
public import Papers.arxiv_2201_10992.ConjugateAsymptotics
public import Papers.arxiv_2201_10992.EquilibriumStability

import PaperLib.Dynamics.Interval.Sharkovskii.Coppel

/-!
# Attracting Period-Two Orbits, Li--Yorke Chaos, and Entropy Bounds for EWA Dynamics

This module formalizes the remaining main results of Section 4.5 of Bielawski, Chotibut,
Falniowski, Misiurewicz, and Piliouras (`arXiv:2201.10992v1`) for the Experience-Weighted
Attraction (EWA) map $f_{a,b,\sigma}$ on $[0, 1]$:

1. **Attracting period-two regime**: for $\sigma \in [0, 1)$ and $b \in (\frac{1-\sigma}{2-\sigma},
   \frac{1}{2-\sigma})$ (uniformly on $[b_0, 1 - b_0]$ for $b_0 \in (\frac{1-\sigma}{2-\sigma},
   \frac{1}{2})$), sufficiently large intensity of choice $a$ produces an attracting period-$2$
   orbit in $(0, 1)$ whose basin covers $(0, 1)$ off a countable set of preimages of the
   interior perturbed equilibrium $\overline{x}$.
2. **Chaotic and positive-entropy regime**: for
   $\sigma \in [0, 1]$ and $b \in (0, 1)$ outside $[\frac{1-\sigma}{2-\sigma},
   \frac{1}{2-\sigma}]$, sufficiently large $a$ yields periodic points of every minimal period
   $n \ge 1$, Li--Yorke chaos on $[0, 1]$, and topological entropy
   $h_{\mathrm{top}}(f_{a,b,\sigma}; [0, 1]) \ge \log\frac{1 + \sqrt{5}}{2} > 0$.
3. **Intended-domain non-vacuity and regime-separation witnesses**: explicit instantiations in
   both regimes and a congestion-game witness at $b = 1 / 3$ showing how increasing memory loss
   from $\sigma = 0$ to $\sigma = 3 / 4$ eliminates chaos in favor of an attracting $2$-cycle.

## Main declarations

- `Papers.arxiv_2201_10992.exists_threshold_attracting_period_two_ewaMap`
- `Papers.arxiv_2201_10992.exists_threshold_attracting_period_two_ewaMap_of_mem`
- `Papers.arxiv_2201_10992.exists_threshold_liYorke_and_coverEntropy_ewaMap`
- `Papers.arxiv_2201_10992.exists_threshold_chaos_ewaMap_of_mem`
- `Papers.arxiv_2201_10992.exists_threshold_attracting_period_two_ewaMap_half_two_fifths`
- `Papers.arxiv_2201_10992.exists_threshold_chaos_ewaMap_quarter_one_tenth`
- `Papers.arxiv_2201_10992.exists_threshold_memory_loss_prevents_chaos`
- `Papers.arxiv_2201_10992.exists_congestion_game_regime_transition_witness`

## Source correspondence

- `sigma-jet-arxiv.tex` (`arXiv:2201.10992v1`):
  - Theorem 4.13 (`sigma-jet-arxiv.tex:977-982`):
    `exists_threshold_attracting_period_two_ewaMap`.
  - Corollary 4.14 (`sigma-jet-arxiv.tex:984-986`):
    `exists_threshold_attracting_period_two_ewaMap_of_mem`.
  - Theorem 4.21 (`sigma-jet-arxiv.tex:1210-1214`):
    `exists_threshold_liYorke_and_coverEntropy_ewaMap`.
  - Corollary 4.25 (`sigma-jet-arxiv.tex:1277-1279`):
    `exists_threshold_chaos_ewaMap_of_mem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_10992

open Dynamics Filter Function Set Topology

section PeriodTwoRegime

private lemma tendsto_subseq_ewaMap_pt {a b σ x q : ℝ} (m : ℕ → ℕ) (ha : a ≠ 0)
    (hx : x ∈ Ioo 0 1)
    (htend : Tendsto (fun n ↦ ((ewaConjugateMap a b σ)^[m n]) (ewaToReal a x))
      atTop (nhds q)) :
    Tendsto (fun n ↦ ((ewaMap a b σ)^[m n]) x) atTop (nhds (ewaFromReal a q)) := by
  refine (((continuous_ewaFromReal a).tendsto q).comp htend).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  rw [ewaFromReal_iterate_ewaConjugateMap, ewaFromReal_ewaToReal ha hx]

/-- Uniform threshold for an attracting period-$2$ orbit of $f_{a,b,\sigma}$ on $(0, 1)$ for
$\sigma \in [0, 1)$, $b_0 \in (\frac{1-\sigma}{2-\sigma}, \frac{1}{2})$, and
$b \in [b_0, 1 - b_0]$, attracting all trajectories in $(0, 1)$ outside a countable set whose
orbits reach $\overline{x}$. -/
theorem exists_threshold_attracting_period_two_ewaMap {σ b₀ : ℝ}
    (hσ : σ ∈ Ico 0 1) (hb₀ : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2)) :
    ∃ a₁ > 0, ∀ a ≥ a₁, ∀ b ∈ Icc b₀ (1 - b₀),
      ∃ p ∈ Ioo 0 1, IsAttractingPeriodicPtOn (ewaMap a b σ) (Icc 0 1) 2 p ∧
        ∃ S : Set ℝ, S.Countable ∧
          (∀ x ∈ S, ∃ n : ℕ, ((ewaMap a b σ)^[n]) x = ewaEquilibrium a b σ) ∧
          ∀ x ∈ Ioo 0 1, x ∉ S →
            (Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n]) x) atTop (nhds p) ∧
              Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n + 1]) x) atTop
                (nhds (ewaMap a b σ p))) ∨
            (Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n]) x) atTop
                (nhds (ewaMap a b σ p)) ∧
              Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n + 1]) x) atTop (nhds p)) := by
  rcases eq_or_lt_of_le hσ.1 with rfl | hσ0
  · norm_num at hb₀
  · obtain ⟨a₁, ha₁, hres⟩ :=
      exists_threshold_attracting_period_two_ewaConjugateMap hσ0 hσ.2 hb₀
    refine ⟨a₁, ha₁, fun a ha b hb ↦ ?_⟩
    have ha_pos : 0 < a := ha₁.trans_le ha
    obtain ⟨zm, zp, _, _, hzm_eq, _, hattr_zm, S_conj, hS_cnt, hS_hit, hconv⟩ :=
      hres a ha b hb
    let p : ℝ := ewaFromReal a zm
    have hp_mem : p ∈ Ioo 0 1 := ewaFromReal_mem_Ioo a zm
    have hp_map : ewaMap a b σ p = ewaFromReal a zp := by
      dsimp only [p]
      rw [← hzm_eq, ewaFromReal_ewaConjugateMap]
    have hattr_p : IsAttractingPeriodicPtOn (ewaMap a b σ) (Icc 0 1) 2 p := by
      rw [isAttractingPeriodicPtOn_ewaMap_iff ha_pos.ne' hp_mem]
      simpa only [p, ewaToReal_ewaFromReal ha_pos.ne'] using hattr_zm
    refine ⟨p, hp_mem, hattr_p, ewaFromReal a '' S_conj, hS_cnt.image (ewaFromReal a),
      ?_, fun x hx hxS ↦ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨n, hn⟩ := hS_hit y hy
      refine ⟨n, ?_⟩
      rw [← ewaFromReal_iterate_ewaConjugateMap, hn, ewaEquilibrium_apply]
    · have hyS : ewaToReal a x ∉ S_conj := fun hy ↦
        hxS ⟨ewaToReal a x, hy, ewaFromReal_ewaToReal ha_pos.ne' hx⟩
      rcases hconv (ewaToReal a x) hyS with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨?_, ?_⟩
        · exact tendsto_subseq_ewaMap_pt (fun n ↦ 2 * n) ha_pos.ne' hx h1
        · simpa only [hp_map] using
            tendsto_subseq_ewaMap_pt (fun n ↦ 2 * n + 1) ha_pos.ne' hx h2
      · refine Or.inr ⟨?_, ?_⟩
        · simpa only [hp_map] using
            tendsto_subseq_ewaMap_pt (fun n ↦ 2 * n) ha_pos.ne' hx h1
        · exact tendsto_subseq_ewaMap_pt (fun n ↦ 2 * n + 1) ha_pos.ne' hx h2

/-- Pointwise threshold for an attracting period-$2$ orbit of $f_{a,b,\sigma}$ on $(0, 1)$ for
$\sigma \in [0, 1)$ and $b \in (\frac{1-\sigma}{2-\sigma}, \frac{1}{2-\sigma})$. -/
theorem exists_threshold_attracting_period_two_ewaMap_of_mem {σ b : ℝ}
    (hσ : σ ∈ Ico 0 1) (hb : b ∈ Ioo ((1 - σ) / (2 - σ)) (1 / (2 - σ))) :
    ∃ a₁ > 0, ∀ a ≥ a₁,
      ∃ p ∈ Ioo 0 1, IsAttractingPeriodicPtOn (ewaMap a b σ) (Icc 0 1) 2 p ∧
        ∃ S : Set ℝ, S.Countable ∧
          (∀ x ∈ S, ∃ n : ℕ, ((ewaMap a b σ)^[n]) x = ewaEquilibrium a b σ) ∧
          ∀ x ∈ Ioo 0 1, x ∉ S →
            (Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n]) x) atTop (nhds p) ∧
              Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n + 1]) x) atTop
                (nhds (ewaMap a b σ p))) ∨
            (Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n]) x) atTop
                (nhds (ewaMap a b σ p)) ∧
              Tendsto (fun n ↦ ((ewaMap a b σ)^[2 * n + 1]) x) atTop (nhds p)) := by
  have h2σ : 0 < 2 - σ := by linarith [hσ.2]
  have h1sub : 1 - (1 - σ) / (2 - σ) = 1 / (2 - σ) := by
    field_simp [h2σ.ne']
    ring
  have hσ_pos : 0 < σ := by
    have hlt : (1 - σ) / (2 - σ) < 1 / (2 - σ) := hb.1.trans hb.2
    rw [div_lt_div_iff_of_pos_right h2σ] at hlt
    linarith
  have hc_lt_half : (1 - σ) / (2 - σ) < 1 / 2 := by
    rw [div_lt_div_iff₀ h2σ two_pos]
    linarith
  have hc_lt_1mb : (1 - σ) / (2 - σ) < 1 - b := by linarith [hb.2, h1sub]
  let m : ℝ := min b (1 - b)
  have hc_lt_m : (1 - σ) / (2 - σ) < m := lt_min hb.1 hc_lt_1mb
  have hm_le_half : m ≤ 1 / 2 := by
    rcases le_total b (1 / 2) with hb_le | hb_ge
    · exact (min_le_left b (1 - b)).trans hb_le
    · exact (min_le_right b (1 - b)).trans (by linarith)
  let b₀ : ℝ := ((1 - σ) / (2 - σ) + m) / 2
  have hb₀_mem : b₀ ∈ Ioo ((1 - σ) / (2 - σ)) (1 / 2) :=
    ⟨by dsimp only [b₀]; linarith, by dsimp only [b₀]; linarith⟩
  have hb₀_lt_m : b₀ < m := by dsimp only [b₀]; linarith
  have hb_mem : b ∈ Icc b₀ (1 - b₀) :=
    ⟨hb₀_lt_m.le.trans (min_le_left b (1 - b)),
      by linarith [hb₀_lt_m.le.trans (min_le_right b (1 - b))]⟩
  obtain ⟨a₁, ha₁, hres⟩ := exists_threshold_attracting_period_two_ewaMap hσ hb₀_mem
  exact ⟨a₁, ha₁, fun a ha ↦ hres a ha b hb_mem⟩

end PeriodTwoRegime

section ChaoticRegime

/-- Threshold for all minimal periods $n \ge 1$, Li--Yorke chaos on $[0, 1]$, and the
golden-ratio topological entropy lower bound $\log\frac{1 + \sqrt{5}}{2} > 0$ for
$f_{a,b,\sigma}$ when $\sigma \in [0, 1]$, $b \in (0, 1)$, and either
$b \le \frac{1}{2} \land b < \frac{1-\sigma}{2-\sigma}$ or
$\frac{1}{2} \le b \land \frac{1}{2-\sigma} < b$. -/
theorem exists_threshold_liYorke_and_coverEntropy_ewaMap {σ b : ℝ}
    (hσ : σ ∈ Icc 0 1) (hb : b ∈ Ioo 0 1)
    (hcond : (b ≤ 1 / 2 ∧ b < (1 - σ) / (2 - σ)) ∨
      (1 / 2 ≤ b ∧ 1 / (2 - σ) < b)) :
    ∃ a₁ > 0, ∀ a > a₁,
      (∀ n ≥ 1, ∃ x ∈ Icc 0 1, Function.minimalPeriod (ewaMap a b σ) x = n) ∧
      IsLiYorkeChaoticOn (ewaMap a b σ) (Icc 0 1) ∧
      ((Real.log ((1 + Real.sqrt 5) / 2) : ℝ) : EReal) ≤
        coverEntropy (ewaMap a b σ) (Icc 0 1) ∧
      0 < Real.log ((1 + Real.sqrt 5) / 2) := by
  rcases eq_or_lt_of_le hσ.2 with rfl | hσ1
  · exfalso
    norm_num at hcond
    rcases hcond with ⟨_, hlt⟩ | ⟨_, hgt⟩
    · linarith [hb.1]
    · linarith [hb.2]
  · obtain ⟨a₁, ha₁, h3⟩ :=
      exists_minimalPeriod_three_ewaConjugateMap hσ1 hb (hcond.imp And.right And.right)
    refine ⟨a₁, ha₁, fun a ha ↦ ?_⟩
    have ha_pos : 0 < a := ha₁.trans ha
    obtain ⟨y₀, hy₀⟩ := h3 a ha
    let x₀ : ℝ := ewaFromReal a y₀
    have hx₀_Icc : x₀ ∈ Icc 0 1 := Ioo_subset_Icc_self (ewaFromReal_mem_Ioo a y₀)
    have hx₀_per : minimalPeriod (ewaMap a b σ) x₀ = 3 :=
      (minimalPeriod_ewaConjugateMap_eq_ewaMap ha_pos.ne').symm.trans hy₀
    have hcont : ContinuousOn (ewaMap a b σ) (Icc 0 1) :=
      continuousOn_ewaMap_Icc hσ1.le
    have hmaps : MapsTo (ewaMap a b σ) (Icc 0 1) (Icc 0 1) :=
      mapsTo_ewaMap_Icc hσ1.le
    obtain ⟨_, _, hly⟩ :=
      le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
        hcont hmaps hx₀_Icc hx₀_per
    obtain ⟨hent, hlog⟩ :=
      le_coverEntropy_goldenRatio_of_minimalPeriod_three_of_mapsTo
        hcont hmaps hx₀_Icc hx₀_per
    refine ⟨fun n hn ↦ ?_, hly, hent, hlog⟩
    exact PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three
      hx₀_Icc (hmaps hx₀_Icc) ((hmaps.iterate 2) hx₀_Icc) hcont hx₀_per hn

/-- Chaos and topological entropy threshold on $(0, \frac{1-\sigma}{2-\sigma}) \cup
(\frac{1}{2-\sigma}, 1)$ for $\sigma \in [0, 1)$. -/
theorem exists_threshold_chaos_ewaMap_of_mem {σ b : ℝ} (hσ : σ ∈ Ico 0 1)
    (hb : b ∈ Ioo 0 ((1 - σ) / (2 - σ)) ∪ Ioo (1 / (2 - σ)) 1) :
    ∃ a₁ > 0, ∀ a > a₁,
      (∀ n ≥ 1, ∃ x ∈ Icc 0 1, Function.minimalPeriod (ewaMap a b σ) x = n) ∧
      IsLiYorkeChaoticOn (ewaMap a b σ) (Icc 0 1) ∧
      ((Real.log ((1 + Real.sqrt 5) / 2) : ℝ) : EReal) ≤
        coverEntropy (ewaMap a b σ) (Icc 0 1) ∧
      0 < Real.log ((1 + Real.sqrt 5) / 2) := by
  have h2σ : 0 < 2 - σ := by linarith [hσ.2]
  have hc_le : (1 - σ) / (2 - σ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ h2σ two_pos]
    linarith [hσ.1]
  have hd_ge : 1 / 2 ≤ 1 / (2 - σ) := by
    rw [div_le_div_iff₀ two_pos h2σ]
    linarith [hσ.1]
  rcases hb with ⟨hb0, hbc⟩ | ⟨hdb, hb1⟩
  · exact exists_threshold_liYorke_and_coverEntropy_ewaMap ⟨hσ.1, hσ.2.le⟩
      ⟨hb0, hbc.trans (hc_le.trans_lt (by norm_num))⟩ (Or.inl ⟨hbc.le.trans hc_le, hbc⟩)
  · exact exists_threshold_liYorke_and_coverEntropy_ewaMap ⟨hσ.1, hσ.2.le⟩
      ⟨(lt_of_lt_of_le (by norm_num) hd_ge).trans hdb, hb1⟩
      (Or.inr ⟨hd_ge.trans hdb.le, hdb⟩)

end ChaoticRegime

section ConcreteWitnesses

/-- Non-vacuity witness in the periodic-$2$ regime at $\sigma = 1 / 2$, $b = 2 / 5$. -/
theorem exists_threshold_attracting_period_two_ewaMap_half_two_fifths :
    ∃ a₁ > 0, ∀ a ≥ a₁,
      ∃ p ∈ Ioo 0 1, IsAttractingPeriodicPtOn (ewaMap a (2 / 5) (1 / 2)) (Icc 0 1) 2 p ∧
        ∃ S : Set ℝ, S.Countable ∧
          (∀ x ∈ S, ∃ n : ℕ, ((ewaMap a (2 / 5) (1 / 2))^[n]) x =
            ewaEquilibrium a (2 / 5) (1 / 2)) ∧
          ∀ x ∈ Ioo 0 1, x ∉ S →
            (Tendsto (fun n ↦ ((ewaMap a (2 / 5) (1 / 2))^[2 * n]) x) atTop (nhds p) ∧
              Tendsto (fun n ↦ ((ewaMap a (2 / 5) (1 / 2))^[2 * n + 1]) x) atTop
                (nhds (ewaMap a (2 / 5) (1 / 2) p))) ∨
            (Tendsto (fun n ↦ ((ewaMap a (2 / 5) (1 / 2))^[2 * n]) x) atTop
                (nhds (ewaMap a (2 / 5) (1 / 2) p)) ∧
              Tendsto (fun n ↦ ((ewaMap a (2 / 5) (1 / 2))^[2 * n + 1]) x) atTop (nhds p)) :=
  exists_threshold_attracting_period_two_ewaMap_of_mem
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩

/-- Non-vacuity witness in the chaotic regime at $\sigma = 1 / 4$, $b = 1 / 10$. -/
theorem exists_threshold_chaos_ewaMap_quarter_one_tenth :
    ∃ a₁ > 0, ∀ a > a₁,
      (∀ n ≥ 1, ∃ x ∈ Icc 0 1, Function.minimalPeriod (ewaMap a (1 / 10) (1 / 4)) x = n) ∧
      IsLiYorkeChaoticOn (ewaMap a (1 / 10) (1 / 4)) (Icc 0 1) ∧
      ((Real.log ((1 + Real.sqrt 5) / 2) : ℝ) : EReal) ≤
        coverEntropy (ewaMap a (1 / 10) (1 / 4)) (Icc 0 1) ∧
      0 < Real.log ((1 + Real.sqrt 5) / 2) :=
  exists_threshold_chaos_ewaMap_of_mem ⟨by norm_num, by norm_num⟩
    (Or.inl ⟨by norm_num, by norm_num⟩)

/-- Regime-separation witness at $b = 1 / 3$: increasing memory loss from $\sigma = 0$ to
$\sigma = 3 / 4$ eliminates Li--Yorke chaos and transitions the large-$a$ dynamics to a
globally attracting period-$2$ orbit. -/
theorem exists_threshold_memory_loss_prevents_chaos :
    ∃ a₁ > 0, ∀ a > a₁,
      ((∀ n ≥ 1, ∃ x ∈ Icc 0 1, Function.minimalPeriod (ewaMap a (1 / 3) 0) x = n) ∧
        IsLiYorkeChaoticOn (ewaMap a (1 / 3) 0) (Icc 0 1) ∧
        ((Real.log ((1 + Real.sqrt 5) / 2) : ℝ) : EReal) ≤
          coverEntropy (ewaMap a (1 / 3) 0) (Icc 0 1) ∧
        0 < Real.log ((1 + Real.sqrt 5) / 2)) ∧
      (∃ p ∈ Ioo 0 1, IsAttractingPeriodicPtOn (ewaMap a (1 / 3) (3 / 4)) (Icc 0 1) 2 p ∧
        ∃ S : Set ℝ, S.Countable ∧
          (∀ x ∈ S, ∃ n : ℕ, ((ewaMap a (1 / 3) (3 / 4))^[n]) x =
            ewaEquilibrium a (1 / 3) (3 / 4)) ∧
          ∀ x ∈ Ioo 0 1, x ∉ S →
            (Tendsto (fun n ↦ ((ewaMap a (1 / 3) (3 / 4))^[2 * n]) x) atTop (nhds p) ∧
              Tendsto (fun n ↦ ((ewaMap a (1 / 3) (3 / 4))^[2 * n + 1]) x) atTop
                (nhds (ewaMap a (1 / 3) (3 / 4) p))) ∨
            (Tendsto (fun n ↦ ((ewaMap a (1 / 3) (3 / 4))^[2 * n]) x) atTop
                (nhds (ewaMap a (1 / 3) (3 / 4) p)) ∧
              Tendsto (fun n ↦ ((ewaMap a (1 / 3) (3 / 4))^[2 * n + 1]) x) atTop (nhds p))) := by
  obtain ⟨ac, hac, hc⟩ := exists_threshold_chaos_ewaMap_of_mem (σ := 0) (b := 1 / 3)
    ⟨le_rfl, zero_lt_one⟩ (Or.inl ⟨by norm_num, by norm_num⟩)
  obtain ⟨ap, hap, hp⟩ := exists_threshold_attracting_period_two_ewaMap_of_mem
    (σ := 3 / 4) (b := 1 / 3) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  exact ⟨max ac ap, lt_of_lt_of_le hac (le_max_left _ _), fun a ha ↦
    ⟨hc a (lt_of_le_of_lt (le_max_left _ _) ha),
      hp a (le_of_lt (lt_of_le_of_lt (le_max_right _ _) ha))⟩⟩

/-- Joint intended-domain witness inhabiting the two-strategy linear congestion game parameters
($N > 0$, $\alpha, \beta > 0$, $\alpha + \beta = 1$, $\varepsilon \in (0, 1)$,
$\sigma \in [0, 1)$), recovering the Nash equilibrium, discounted MWU weight update, interior
perturbed equilibrium, and the memory-loss transition from chaos at $\sigma = 0$ to attracting
period-$2$ dynamics at $\sigma = 3 / 4$. -/
theorem exists_congestion_game_regime_transition_witness :
    ∃ (N α β ε σ_chaos σ_per : ℝ),
      0 < N ∧ 0 < α ∧ 0 < β ∧ α + β = 1 ∧ ε ∈ Ioo 0 1 ∧
        σ_chaos ∈ Ico 0 1 ∧ σ_per ∈ Ico 0 1 ∧
        let a := (α + β) * N * Real.log (1 / (1 - ε))
        let b := β / (α + β)
        0 < a ∧
        IsEwaNashEquilibrium N α β b ∧
        (∀ σ ∈ ({σ_chaos, σ_per} : Set ℝ),
          IsEwaPerturbedEquilibrium a b σ (ewaEquilibrium a b σ) ∧
          ∀ (x : ℕ → ℝ) (n : ℕ),
            x n = ewaWeightFirst N α ε σ x n /
              (ewaWeightFirst N α ε σ x n + ewaWeightSecond N β ε σ x n) →
            ewaWeightFirst N α ε σ x (n + 1) /
              (ewaWeightFirst N α ε σ x (n + 1) +
                ewaWeightSecond N β ε σ x (n + 1)) =
              ewaMap a b σ (x n)) ∧
        ((∀ n ≥ 1, ∃ x ∈ Icc 0 1, Function.minimalPeriod (ewaMap a b σ_chaos) x = n) ∧
          IsLiYorkeChaoticOn (ewaMap a b σ_chaos) (Icc 0 1) ∧
          ((Real.log ((1 + Real.sqrt 5) / 2) : ℝ) : EReal) ≤
            coverEntropy (ewaMap a b σ_chaos) (Icc 0 1) ∧
          0 < Real.log ((1 + Real.sqrt 5) / 2)) ∧
        (∃ p ∈ Ioo 0 1, IsAttractingPeriodicPtOn (ewaMap a b σ_per) (Icc 0 1) 2 p ∧
          ∃ S : Set ℝ, S.Countable ∧
            (∀ x ∈ S, ∃ n : ℕ, ((ewaMap a b σ_per)^[n]) x = ewaEquilibrium a b σ_per) ∧
            ∀ x ∈ Ioo 0 1, x ∉ S →
              (Tendsto (fun n ↦ ((ewaMap a b σ_per)^[2 * n]) x) atTop (nhds p) ∧
                Tendsto (fun n ↦ ((ewaMap a b σ_per)^[2 * n + 1]) x) atTop
                  (nhds (ewaMap a b σ_per p))) ∨
              (Tendsto (fun n ↦ ((ewaMap a b σ_per)^[2 * n]) x) atTop
                  (nhds (ewaMap a b σ_per p)) ∧
                Tendsto (fun n ↦ ((ewaMap a b σ_per)^[2 * n + 1]) x) atTop (nhds p))) := by
  obtain ⟨a₁, ha₁, hsep⟩ := exists_threshold_memory_loss_prevents_chaos
  let t : ℝ := a₁ + 1
  have ht_pos : 0 < t := by dsimp only [t]; linarith
  let ε : ℝ := 1 - Real.exp (-t)
  have hε_mem : ε ∈ Ioo 0 1 :=
    ⟨by dsimp only [ε]; linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht_pos)],
      by dsimp only [ε]; linarith [Real.exp_pos (-t)]⟩
  have hlog : Real.log (1 / (1 - ε)) = t := by
    dsimp only [ε]
    rw [sub_sub_cancel, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
  refine ⟨1, 2 / 3, 1 / 3, ε, 0, 3 / 4, one_pos, by norm_num, by norm_num, by norm_num, hε_mem,
    ⟨le_rfl, zero_lt_one⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  dsimp only
  have ha_eq : (2 / 3 + 1 / 3 : ℝ) * 1 * Real.log (1 / (1 - ε)) = t := by
    rw [hlog]; ring
  have hb_eq : (1 / 3 : ℝ) / (2 / 3 + 1 / 3) = 1 / 3 := by norm_num
  rw [ha_eq, hb_eq]
  have ha₁_lt : a₁ < t := by dsimp only [t]; linarith
  obtain ⟨hchaos, hper⟩ := hsep t ha₁_lt
  refine ⟨ht_pos,
    (isEwaNashEquilibrium_iff_eq one_pos (by norm_num) (by norm_num)).mpr hb_eq.symm,
    fun σ hσ ↦ ⟨?_, fun x n hxn ↦ ?_⟩, hchaos, hper⟩
  · have hσ_nonneg : 0 ≤ σ := by
      rcases hσ with rfl | hmem
      · exact le_rfl
      · rw [mem_singleton_iff.mp hmem]; norm_num
    exact isEwaPerturbedEquilibrium_ewaEquilibrium ht_pos ⟨by norm_num, by norm_num⟩ hσ_nonneg
  · simpa only [ha_eq, hb_eq] using
      ewaWeight_ratio_succ_eq_ewaMap (N := 1) (α := 2 / 3) (β := 1 / 3) (ε := ε) (σ := σ)
        (by norm_num) hε_mem.2 x n hxn

end ConcreteWitnesses

end Papers.arxiv_2201_10992
