module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rivu Bardhan, Cenep Ozel, Liliana Guran, "A
   generalization of Kannan and Fisher fixed point theorems with an application to Volterra type
   integral equations", arXiv:2202.01067 (v1), https://arxiv.org/abs/2202.01067. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_01067.Defs

import PaperLib.Topology.FixedPoint.PresicContraction

/-!
# Fixed Point and Convergence Theorems for Generalized Multi-Tuple Contractions

This module formalizes all fixed-point existence, uniqueness, and multi-step Picard convergence
theorems and corollaries of Bardhan, Özel, and Guran (`arXiv:2202.01067v1`, Section 2) under
standard Lean axioms.

## Main declarations

- `IsCContraction.eq_of_isPresicFixedPoint`, `IsCContraction.existsUnique_fixedPoint`,
  `IsCContraction.tendsto_presicSeq`, `IsCContraction.tendsto_presicSeq_choose`: existence,
  uniqueness, and multi-step Picard convergence for finite-arity $\mathcal{C}_\eta$ contractions.
- `IsGenCContraction.eq_of_isInfFixedPoint`, `IsGenCContraction.existsUnique_fixedPoint`,
  `IsGenCContraction.tendsto_infEtaPicardSeq`,
  `IsGenCContraction.tendsto_infEtaPicardSeq_choose`: existence, uniqueness, and infinite
  $\eta$-Picard convergence for generalized infinite-arity $\mathcal{C}_\eta$ contractions.
- `IsKannanGenContractionFin.isCContraction`, `IsKannanGenContractionInf.isGenCContraction`,
  `IsKannanGenContractionFin.existsUnique_fixedPoint`,
  `IsKannanGenContractionFin.tendsto_presicSeq`,
  `IsKannanGenContractionInf.existsUnique_fixedPoint`,
  `IsKannanGenContractionInf.tendsto_infEtaPicardSeq`: fixed-point and Picard convergence
  corollaries for generalized Kannan contractions.
- `IsFisherGenContractionFin.isCContraction`, `IsFisherGenContractionInf.isGenCContraction`,
  `IsFisherGenContractionFin.existsUnique_fixedPoint`,
  `IsFisherGenContractionFin.tendsto_presicSeq`,
  `IsFisherGenContractionInf.existsUnique_fixedPoint`,
  `IsFisherGenContractionInf.tendsto_infEtaPicardSeq`: fixed-point and Picard convergence
  corollaries for generalized Fisher contractions.
- `IsBanachGenContractionFin.isCContraction_of_lt_half`,
  `IsBanachGenContractionInf.isGenCContraction_of_lt_half`,
  `IsBanachGenContractionFin.isPresicContraction`,
  `IsBanachGenContractionFin.existsUnique_fixedPoint`,
  `IsBanachGenContractionFin.tendsto_presicSeq`,
  `IsBanachGenContractionInf.existsUnique_fixedPoint`,
  `IsBanachGenContractionInf.tendsto_infEtaPicardSeq`: fixed-point and Picard convergence
  corollaries for generalized Banach contractions across the full range $c \in (0, 1)$.
- `IsLContraction.existsUnique_fixedPoint`, `IsLContraction.tendsto_presicSeq`,
  `IsGenLContraction.existsUnique_fixedPoint`, `IsGenLContraction.tendsto_infEtaPicardSeq`:
  fixed-point and Picard convergence theorems for finite- and infinite-arity $L^\alpha_\eta$
  contractions.
- `IsHContraction.isCContraction`, `IsGenHContraction.isGenCContraction`,
  `IsHContraction.existsUnique_fixedPoint`, `IsHContraction.tendsto_presicSeq`,
  `IsGenHContraction.existsUnique_fixedPoint`, `IsGenHContraction.tendsto_infEtaPicardSeq`:
  reduction to $\mathcal{C}_\eta$ contractions and fixed-point theorems for finite- and
  infinite-arity $H^\alpha_\eta$ contractions.

## Source correspondence

- Source file: `main.tex` (`arXiv:2202.01067v1`)
- `main.tex:305-506`: `IsGenCContraction.existsUnique_fixedPoint`,
  `IsGenCContraction.tendsto_infEtaPicardSeq`
- `main.tex:519-525`: `IsKannanGenContractionInf.existsUnique_fixedPoint`,
  `IsFisherGenContractionInf.existsUnique_fixedPoint`,
  `IsBanachGenContractionInf.existsUnique_fixedPoint`
- `main.tex:528-538`: `IsGenLContraction.existsUnique_fixedPoint`,
  `IsGenLContraction.tendsto_infEtaPicardSeq`, `IsLContraction.existsUnique_fixedPoint`,
  `IsLContraction.tendsto_presicSeq`
- `main.tex:542-548`: `IsCContraction.existsUnique_fixedPoint`,
  `IsCContraction.tendsto_presicSeq`
- `main.tex:551-556`: `IsGenHContraction.isGenCContraction`,
  `IsGenHContraction.existsUnique_fixedPoint`, `IsGenHContraction.tendsto_infEtaPicardSeq`
- `main.tex:568-573`: `IsHContraction.isCContraction`, `IsHContraction.existsUnique_fixedPoint`,
  `IsHContraction.tendsto_presicSeq`
- `main.tex:577-583`: `IsKannanGenContractionFin.existsUnique_fixedPoint`,
  `IsFisherGenContractionFin.existsUnique_fixedPoint`,
  `IsBanachGenContractionFin.existsUnique_fixedPoint`

## Formalization Notes

In the proofs of the generalized Banach contraction corollaries (`main.tex:523-525, 581-583`),
specializing $\alpha = 1, \gamma = \delta = 0$ in the $\mathbb{G}_{1/2}$ theorem directly covers
$c \in (0, 1/2)$ (`IsBanachGenContractionFin.isCContraction_of_lt_half`); for $c \in [1/2, 1)$
the constant map $t \mapsto c$ does not belong to $\mathbb{G}_{1/2}$, and the stated conclusion
for the full range $c \in (0, 1)$ is established unconditionally via Prešić contractions
(`IsBanachGenContractionFin.isPresicContraction`). Similarly, in the proof of the
$L^\alpha_\eta$ theorem (`main.tex:537`), the $f_2 = \max$ branch does not literally reduce to a
constant-factor Banach, Kannan, or Fisher contraction for general $\beta \in \mathbb{G}_{1/2}$
and is proved directly for all $\beta \in \mathbb{G}_{1/2}$.
-/

public section

namespace Papers.arxiv_2202_01067

open Filter Set Function

/-! ### Private Sequence and Generalized Geraghty Helpers -/

section PrivateHelpers

private lemma tendsto_dist_of_tendsto_dist_zero {X : Type*} [PseudoMetricSpace X]
    {a b c : ℕ → X} {L : ℝ}
    (hab : Tendsto (fun k ↦ dist (a k) (b k)) atTop (nhds 0))
    (hbc : Tendsto (fun k ↦ dist (b k) (c k)) atTop (nhds L)) :
    Tendsto (fun k ↦ dist (a k) (c k)) atTop (nhds L) := by
  have hlow : Tendsto (fun k ↦ dist (b k) (c k) - dist (a k) (b k)) atTop (nhds L) := by
    simpa using hbc.sub hab
  have hup : Tendsto (fun k ↦ dist (a k) (b k) + dist (b k) (c k)) atTop (nhds L) := by
    simpa using hab.add hbc
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
  · linarith [dist_triangle (b k) (a k) (c k), dist_comm (b k) (a k)]
  · exact dist_triangle (a k) (b k) (c k)

private lemma cauchySeq_of_shift {X : Type*} [PseudoMetricSpace X] {x : ℕ → X} (d : ℕ)
    (h : CauchySeq (fun n ↦ x (n + d))) : CauchySeq x := by
  rw [Metric.cauchySeq_iff] at h ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N + d, fun a ha b hb ↦ ?_⟩
  have ha_eq : a - d + d = a := Nat.sub_add_cancel (le_trans (Nat.le_add_left d N) ha)
  have hb_eq : b - d + d = b := Nat.sub_add_cancel (le_trans (Nat.le_add_left d N) hb)
  simpa [ha_eq, hb_eq] using hN (a - d) (by omega) (b - d) (by omega)

private lemma exists_subseq_of_not_cauchySeq {X : Type*} [PseudoMetricSpace X] {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ,
      Tendsto m atTop atTop ∧ Tendsto n atTop atTop ∧
      (∀ k, ε ≤ dist (x (m k)) (x (n k))) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hmin_nat : ∀ {P : ℕ → Prop}, (∃ d, P d) → ∃ d, P d ∧ ∀ j < d, ¬ P j := by
    intro P ⟨d₀, hd₀⟩
    induction d₀ using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hlt : ∃ j < d, P j
      · obtain ⟨j, hjd, hj⟩ := hlt
        exact ih j hjd hj
      · push Not at hlt
        exact ⟨d, hd₀, hlt⟩
  have hex : ∀ k : ℕ, ∃ m prev : ℕ, k ≤ m ∧ k ≤ prev ∧
      ε ≤ dist (x m) (x (prev + 1)) ∧ dist (x m) (x prev) < ε := fun k ↦ by
    obtain ⟨a, ha, b, hb, hab_dist⟩ := hbad (k + N₀)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab_dist
      linarith
    have hdist_mm : ε ≤ dist (x (min a b)) (x (max a b)) := by
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hab_dist
      · simpa [min_eq_right hle, max_eq_left hle, dist_comm] using hab_dist
    have hmin_ge : k + N₀ ≤ min a b := le_min ha hb
    have hmin_lt : min a b < max a b := min_lt_max.mpr hab_ne
    obtain ⟨d, hd, hmin_d⟩ := hmin_nat
      (P := fun d ↦ ε ≤ dist (x (min a b)) (x (min a b + d + 1)))
      ⟨max a b - min a b - 1, by
        have heq : min a b + (max a b - min a b - 1) + 1 = max a b := by omega
        rwa [heq]⟩
    rcases d with _ | e
    · exfalso
      simp only [Nat.add_zero] at hd
      linarith [hstep_lt (min a b) (le_trans (Nat.le_add_left N₀ k) hmin_ge)]
    · exact ⟨min a b, min a b + e + 1, by omega, by omega, hd, not_le.mp (hmin_d e (by omega))⟩
  choose m prev hm_ge hprev_ge hge_eps hlt_prev using hex
  let n : ℕ → ℕ := fun k ↦ prev k + 1
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono hm_ge tendsto_id
  have hprev_top : Tendsto prev atTop atTop := tendsto_atTop_mono hprev_ge tendsto_id
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_trans (hprev_ge k) (Nat.le_succ _)) tendsto_id
  have htend1 : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) := by
    have hup : Tendsto (fun k ↦ ε + dist (x (prev k)) (x (prev k + 1))) atTop (nhds ε) := by
      simpa using (tendsto_const_nhds (x := ε)).add (hstep.comp hprev_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge_eps fun k ↦ ?_
    exact le_trans (dist_triangle _ _ _) (add_le_add_left (le_of_lt (hlt_prev k)) _)
  have htend2 : Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
    have hmid : Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k))) atTop (nhds ε) := by
      refine tendsto_dist_of_tendsto_dist_zero (b := fun k ↦ x (m k)) ?_ htend1
      simpa [Function.comp_def, dist_comm] using hstep.comp hm_top
    refine (tendsto_dist_of_tendsto_dist_zero (b := fun k ↦ x (n k)) ?_
      (by simpa [dist_comm] using hmid)).congr fun k ↦ dist_comm _ _
    simpa [Function.comp_def, dist_comm] using hstep.comp hn_top
  exact ⟨ε, hε, m, n, hm_top, hn_top, hge_eps, htend1, htend2⟩

private lemma false_of_geraghtyGen_half_sandwich {β : ℝ → ℝ} (hβ : IsGeraghtyGen (1 / 2) β)
    {L C : ℝ} (hL : 0 < L) (hC : C ≤ 2 * L) {d M U : ℕ → ℝ}
    (hd0 : ∀ k, 0 ≤ d k) (hM0 : ∀ k, 0 ≤ M k)
    (hle : ∀ k, d k ≤ β (M k) * M k) (hMU : ∀ k, M k ≤ U k)
    (hd_lim : Tendsto d atTop (nhds L)) (hU_lim : Tendsto U atTop (nhds C)) : False := by
  have h2d_le_M : ∀ k, 2 * d k ≤ M k := fun k ↦ by
    have hlt := (hβ.lt_bound (hM0 k)).le
    have hmul := mul_le_mul_of_nonneg_right hlt (hM0 k)
    linarith [hle k]
  have h2d_le_U : ∀ k, 2 * d k ≤ U k := fun k ↦ (h2d_le_M k).trans (hMU k)
  have h2L_le_C : 2 * L ≤ C :=
    le_of_tendsto_of_tendsto (hd_lim.const_mul 2) hU_lim
      (Filter.Eventually.of_forall h2d_le_U)
  have hC_eq : C = 2 * L := le_antisymm hC h2L_le_C
  rw [hC_eq] at hU_lim
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp (hd_lim.eventually (isOpen_Ioi.mem_nhds (half_lt_self hL)))
  let idx : ℕ → ℕ := fun k ↦ k + K₀
  have hL_lt_M : ∀ k, L < M (idx k) := fun k ↦ by
    have hk : L / 2 < d (idx k) := hK₀ (idx k) (Nat.le_add_left K₀ k)
    linarith [h2d_le_M (idx k)]
  have hM_pos : ∀ k, 0 < M (idx k) := fun k ↦ lt_trans hL (hL_lt_M k)
  have hlow_le : ∀ k, d (idx k) / U (idx k) ≤ β (M (idx k)) := fun k ↦ by
    have h1 : d (idx k) / U (idx k) ≤ d (idx k) / M (idx k) :=
      div_le_div_of_nonneg_left (hd0 (idx k)) (hM_pos k) (hMU (idx k))
    have h2 : d (idx k) / M (idx k) ≤ β (M (idx k)) :=
      (div_le_iff₀ (hM_pos k)).mpr (hle (idx k))
    exact h1.trans h2
  have hup_le : ∀ k, β (M (idx k)) ≤ 1 / 2 := fun k ↦ (hβ.lt_bound (hM0 (idx k))).le
  have hd_shift : Tendsto (fun k ↦ d (idx k)) atTop (nhds L) :=
    (tendsto_add_atTop_iff_nat K₀).mpr hd_lim
  have hU_shift : Tendsto (fun k ↦ U (idx k)) atTop (nhds (2 * L)) :=
    (tendsto_add_atTop_iff_nat K₀).mpr hU_lim
  have hdiv_lim : Tendsto (fun k ↦ d (idx k) / U (idx k)) atTop (nhds (1 / 2)) := by
    have h2L_ne : 2 * L ≠ 0 := ne_of_gt (by linarith)
    have hlim := hd_shift.div hU_shift h2L_ne
    have heq : L / (2 * L) = 1 / 2 := by
      have hL_ne : L ≠ 0 := ne_of_gt hL
      field_simp
    rwa [heq] at hlim
  have hβ_lim : Tendsto (fun k ↦ β (M (idx k))) atTop (nhds (1 / 2)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hdiv_lim tendsto_const_nhds hlow_le hup_le
  have hM_zero : Tendsto (fun k ↦ M (idx k)) atTop (nhds 0) :=
    hβ.tendsto_zero (fun k ↦ hM0 (idx k)) hβ_lim
  have hL_le_zero : L ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hM_zero
      (Filter.Eventually.of_forall fun k ↦ (hL_lt_M k).le)
  linarith

private lemma eq_of_isPresicFixedPoint_of_le_f2 {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {β : ℝ → ℝ} {T : (Fin η → X) → X} {Φ : (Fin η → X) → (Fin η → X) → ℝ}
    (hβ : IsGeraghtyGen (1 / 2) β) (hΦ0 : ∀ u v, 0 ≤ Φ u v)
    (hΦ_le : ∀ u v, Φ u v ≤ f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v))
    (hdist : ∀ u v, dist (T u) (T v) ≤ β (Φ u v) * Φ u v)
    {w v : X} (hw : IsPresicFixedPoint T w) (hv : IsPresicFixedPoint T v) : w = v := by
  by_contra hne
  have hd : 0 < dist w v := dist_pos.mpr hne
  let wBar : Fin η → X := fun _ ↦ w
  let vBar : Fin η → X := fun _ ↦ v
  have hTw : T wBar = w := isPresicFixedPoint_iff.mp hw
  have hTv : T vBar = v := isPresicFixedPoint_iff.mp hv
  have hU : f2Aggregator (banachFin wBar vBar) (kannanFin T wBar vBar) (fisherFin T wBar vBar) =
      2 * dist w v := by
    rw [f2Aggregator_apply, banachFin_apply, kannanFin_apply, fisherFin_apply, hTw, hTv]
    dsimp [wBar, vBar]
    rw [dist_self, dist_self, add_zero, dist_comm v w, ← two_mul]
    have h1 : (0 : ℝ) ≤ 2 * dist w v := by linarith
    have h2 : dist w v ≤ 2 * dist w v := by linarith
    rw [max_eq_right h1, max_eq_right h2]
  have hle_2d : Φ wBar vBar ≤ 2 * dist w v := by
    have hle := hΦ_le wBar vBar
    rwa [hU] at hle
  exact false_of_geraghtyGen_half_sandwich hβ hd le_rfl (fun _ ↦ hd.le)
    (fun _ ↦ hΦ0 wBar vBar) (fun _ ↦ by simpa [hTw, hTv] using hdist wBar vBar)
    (fun _ ↦ hle_2d) tendsto_const_nhds tendsto_const_nhds

private def presicWindow {X : Type*} {η : ℕ} [NeZero η] (T : (Fin η → X) → X)
    (init : Fin η → X) (n : ℕ) : Fin η → X :=
  fun i ↦ presicSeq T init (n + i.val)

private def presicTail {X : Type*} {η : ℕ} [NeZero η] (T : (Fin η → X) → X)
    (init : Fin η → X) (n : ℕ) : X :=
  presicSeq T init (n + (η - 1))

private lemma presicWindow_etaLast {X : Type*} {η : ℕ} [NeZero η] (T : (Fin η → X) → X)
    (init : Fin η → X) (n : ℕ) :
    presicWindow T init n (etaLast η) = presicTail T init n := by
  simp [presicWindow, presicTail]

private lemma apply_presicWindow {X : Type*} {η : ℕ} [NeZero η] (T : (Fin η → X) → X)
    (init : Fin η → X) (n : ℕ) :
    T (presicWindow T init n) = presicTail T init (n + 1) := by
  have hidx : n + η = n + 1 + (η - 1) := by have := NeZero.pos η; omega
  dsimp [presicWindow, presicTail]
  rw [← hidx]
  exact (presicSeq_add_right T init n).symm

private lemma tendsto_step_zero_of_le_f2 {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    {β : ℝ → ℝ} {T : (Fin η → X) → X} {Φ : (Fin η → X) → (Fin η → X) → ℝ}
    (hβ : IsGeraghtyGen (1 / 2) β) (hΦ0 : ∀ u v, 0 ≤ Φ u v)
    (hΦ_le : ∀ u v, Φ u v ≤ f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v))
    (hdist : ∀ u v, dist (T u) (T v) ≤ β (Φ u v) * Φ u v) (init : Fin η → X) :
    Tendsto (fun n ↦ dist (presicTail T init n) (presicTail T init (n + 1))) atTop (nhds 0) := by
  let u : ℕ → Fin η → X := presicWindow T init
  let y : ℕ → X := presicTail T init
  let s : ℕ → ℝ := fun n ↦ dist (y n) (y (n + 1))
  let M : ℕ → ℝ := fun n ↦ Φ (u n) (u (n + 1))
  have hM_le : ∀ n, M n ≤ s n + s (n + 1) := fun n ↦ by
    refine (hΦ_le (u n) (u (n + 1))).trans ?_
    rw [f2Aggregator_apply, banachFin_apply, kannanFin_apply, fisherFin_apply]
    dsimp [u, y]
    rw [presicWindow_etaLast, presicWindow_etaLast, apply_presicWindow T init,
      apply_presicWindow T init]
    have hs1_nonneg : 0 ≤ s (n + 1) := dist_nonneg
    have hB : dist (y n) (y (n + 1)) ≤ s n + s (n + 1) := by dsimp [s, y]; linarith
    have hK : dist (y (n + 1)) (y n) + dist (y (n + 2)) (y (n + 1)) ≤ s n + s (n + 1) := by
      dsimp [s, y]
      rw [dist_comm (presicTail T init (n + 1)) (presicTail T init n),
        dist_comm (presicTail T init (n + 2)) (presicTail T init (n + 1))]
    have hF : dist (y (n + 1)) (y (n + 1)) + dist (y (n + 2)) (y n) ≤ s n + s (n + 1) := by
      dsimp [s, y]
      rw [dist_self, zero_add]
      have htri := dist_triangle (presicTail T init (n + 2)) (presicTail T init (n + 1))
        (presicTail T init n)
      rw [dist_comm (presicTail T init (n + 2)) (presicTail T init (n + 1)),
        dist_comm (presicTail T init (n + 1)) (presicTail T init n)] at htri
      linarith
    exact max_le hB (max_le hK hF)
  have hs_step : ∀ n, s (n + 1) ≤ β (M n) * M n := fun n ↦ by
    simpa [s, M, u, y, apply_presicWindow T init] using hdist (u n) (u (n + 1))
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun n ↦ by
    have h0 : 0 ≤ M n := hΦ0 (u n) (u (n + 1))
    have hlt := (hβ.lt_bound h0).le
    have hmul := mul_le_mul_of_nonneg_right hlt h0
    linarith [hs_step n, hM_le n]
  have hbdd : BddBelow (Set.range s) := ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
  have hs_lim : Tendsto s atTop (nhds (⨅ n, s n)) := tendsto_atTop_ciInf hs_anti hbdd
  have hL0 : 0 ≤ ⨅ n, s n := le_ciInf fun n ↦ dist_nonneg
  have hL_eq : ⨅ n, s n = 0 := by
    by_contra hne
    have hL : 0 < ⨅ n, s n := lt_of_le_of_ne hL0 (Ne.symm hne)
    have hs1_lim : Tendsto (fun n ↦ s (n + 1)) atTop (nhds (⨅ n, s n)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hs_lim
    have hsum_lim : Tendsto (fun n ↦ s n + s (n + 1)) atTop (nhds (2 * ⨅ n, s n)) := by
      simpa [two_mul] using hs_lim.add hs1_lim
    exact false_of_geraghtyGen_half_sandwich hβ hL le_rfl (fun _ ↦ dist_nonneg)
      (fun n ↦ hΦ0 (u n) (u (n + 1))) hs_step hM_le hs1_lim hsum_lim
  rwa [hL_eq] at hs_lim

private lemma cauchySeq_presicSeq_of_le_f2 {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    {β : ℝ → ℝ} {T : (Fin η → X) → X} {Φ : (Fin η → X) → (Fin η → X) → ℝ}
    (hβ : IsGeraghtyGen (1 / 2) β) (hΦ0 : ∀ u v, 0 ≤ Φ u v)
    (hΦ_le : ∀ u v, Φ u v ≤ f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v))
    (hdist : ∀ u v, dist (T u) (T v) ≤ β (Φ u v) * Φ u v) (init : Fin η → X) :
    CauchySeq (presicSeq T init) := by
  let u : ℕ → Fin η → X := presicWindow T init
  let y : ℕ → X := presicTail T init
  let s : ℕ → ℝ := fun n ↦ dist (y n) (y (n + 1))
  have hs0 : Tendsto s atTop (nhds 0) :=
    tendsto_step_zero_of_le_f2 hβ hΦ0 hΦ_le hdist init
  refine cauchySeq_of_shift (η - 1) ?_
  change CauchySeq y
  by_contra hnot_cauchy
  obtain ⟨ε, hε, m, n, hm_top, hn_top, _, htend0, htend1⟩ :=
    exists_subseq_of_not_cauchySeq hs0 hnot_cauchy
  let uk : ℕ → Fin η → X := fun k ↦ u (m k)
  let vk : ℕ → Fin η → X := fun k ↦ u (n k)
  have hB_lim : Tendsto (fun k ↦ banachFin (uk k) (vk k)) atTop (nhds ε) := by
    simpa [uk, vk, u, y, presicWindow_etaLast] using htend0
  have hK_lim : Tendsto (fun k ↦ kannanFin T (uk k) (vk k)) atTop (nhds 0) := by
    have hEq : (fun k ↦ kannanFin T (uk k) (vk k)) = fun k ↦ s (m k) + s (n k) := by
      ext k
      simp [uk, vk, u, y, kannanFin_apply, presicWindow_etaLast, apply_presicWindow T init, s,
        dist_comm]
    rw [hEq]
    simpa using (hs0.comp hm_top).add (hs0.comp hn_top)
  have hF_lim : Tendsto (fun k ↦ fisherFin T (uk k) (vk k)) atTop (nhds (2 * ε)) := by
    have h1 : Tendsto (fun k ↦ dist (y (m k + 1)) (y (n k))) atTop (nhds ε) := by
      refine tendsto_dist_of_tendsto_dist_zero (b := fun k ↦ y (m k)) ?_ htend0
      simpa [Function.comp_def, s, dist_comm] using hs0.comp hm_top
    have h2 : Tendsto (fun k ↦ dist (y (n k + 1)) (y (m k))) atTop (nhds ε) := by
      refine tendsto_dist_of_tendsto_dist_zero (b := fun k ↦ y (n k)) ?_
        (by simpa [dist_comm] using htend0)
      simpa [Function.comp_def, s, dist_comm] using hs0.comp hn_top
    have hEq : (fun k ↦ fisherFin T (uk k) (vk k)) =
        fun k ↦ dist (y (m k + 1)) (y (n k)) + dist (y (n k + 1)) (y (m k)) := by
      ext k
      simp [uk, vk, u, y, fisherFin_apply, presicWindow_etaLast, apply_presicWindow T init]
    rw [hEq]
    simpa [two_mul] using h1.add h2
  have hU_lim : Tendsto (fun k ↦
      f2Aggregator (banachFin (uk k) (vk k)) (kannanFin T (uk k) (vk k))
        (fisherFin T (uk k) (vk k))) atTop (nhds (2 * ε)) := by
    have hlim := hB_lim.max (hK_lim.max hF_lim)
    have h0 : (0 : ℝ) ≤ 2 * ε := by linarith
    have h1 : ε ≤ 2 * ε := by linarith
    have hmax_eq : max ε (max 0 (2 * ε)) = 2 * ε := by
      rw [max_eq_right h0, max_eq_right h1]
    rw [hmax_eq] at hlim
    simpa [f2Aggregator_apply] using hlim
  exact false_of_geraghtyGen_half_sandwich hβ hε le_rfl (fun _ ↦ dist_nonneg)
    (fun k ↦ hΦ0 (uk k) (vk k))
    (fun k ↦ by simpa [uk, vk, u, y, apply_presicWindow T init] using hdist (uk k) (vk k))
    (fun k ↦ hΦ_le (uk k) (vk k)) htend1 hU_lim

private lemma isPresicFixedPoint_of_tendsto_of_le_f2 {X : Type*} [MetricSpace X] {η : ℕ}
    [NeZero η] {β : ℝ → ℝ} {T : (Fin η → X) → X} {Φ : (Fin η → X) → (Fin η → X) → ℝ}
    (hβ : IsGeraghtyGen (1 / 2) β) (hΦ0 : ∀ u v, 0 ≤ Φ u v)
    (hΦ_le : ∀ u v, Φ u v ≤ f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v))
    (hdist : ∀ u v, dist (T u) (T v) ≤ β (Φ u v) * Φ u v) {init : Fin η → X} {w : X}
    (hx : Tendsto (presicSeq T init) atTop (nhds w)) : IsPresicFixedPoint T w := by
  let u : ℕ → Fin η → X := presicWindow T init
  let y : ℕ → X := presicTail T init
  let wBar : Fin η → X := fun _ ↦ w
  let D : ℝ := dist (T wBar) w
  have hu_last : ∀ n, u n (etaLast η) = y n := presicWindow_etaLast T init
  have hTu : ∀ n, T (u n) = y (n + 1) := apply_presicWindow T init
  have hy : Tendsto y atTop (nhds w) := (tendsto_add_atTop_iff_nat (η - 1)).mpr hx
  have hy1 : Tendsto (fun n ↦ y (n + 1)) atTop (nhds w) := (tendsto_add_atTop_iff_nat 1).mpr hy
  have hB_lim : Tendsto (fun n ↦ banachFin (u n) wBar) atTop (nhds 0) := by
    simpa [banachFin_apply, hu_last, wBar, dist_self] using hy.dist (tendsto_const_nhds (x := w))
  have hK_lim : Tendsto (fun n ↦ kannanFin T (u n) wBar) atTop (nhds D) := by
    have hEq : (fun n ↦ kannanFin T (u n) wBar) = fun n ↦ dist (y (n + 1)) (y n) + D := by
      ext n
      simp [kannanFin_apply, hu_last, hTu, wBar, D]
    rw [hEq]
    simpa [dist_self] using (hy1.dist hy).add (tendsto_const_nhds (x := D))
  have hF_lim : Tendsto (fun n ↦ fisherFin T (u n) wBar) atTop (nhds D) := by
    have hEq : (fun n ↦ fisherFin T (u n) wBar) =
        fun n ↦ dist (y (n + 1)) w + dist (T wBar) (y n) := by
      ext n
      simp [fisherFin_apply, hu_last, hTu, wBar]
    rw [hEq]
    simpa [dist_self, D] using
      (hy1.dist (tendsto_const_nhds (x := w))).add ((tendsto_const_nhds (x := T wBar)).dist hy)
  have hU_lim : Tendsto (fun n ↦
      f2Aggregator (banachFin (u n) wBar) (kannanFin T (u n) wBar)
        (fisherFin T (u n) wBar)) atTop (nhds D) := by
    have hlim := hB_lim.max (hK_lim.max hF_lim)
    have hD0 : 0 ≤ D := dist_nonneg
    have hmax_eq : max 0 (max D D) = D := by rw [max_self, max_eq_right hD0]
    rw [hmax_eq] at hlim
    simpa [f2Aggregator_apply] using hlim
  have hD_le : ∀ n, D ≤ (1 / 2) *
      f2Aggregator (banachFin (u n) wBar) (kannanFin T (u n) wBar)
        (fisherFin T (u n) wBar) + dist (y (n + 1)) w := fun n ↦ by
    have htri : D ≤ dist (T (u n)) (T wBar) + dist (y (n + 1)) w := by
      calc
        D = dist (T wBar) w := rfl
        _ ≤ dist (T wBar) (y (n + 1)) + dist (y (n + 1)) w := dist_triangle _ _ _
        _ = dist (T (u n)) (T wBar) + dist (y (n + 1)) w := by
          rw [← hTu n, dist_comm (T wBar) (T (u n))]
    have h0 : 0 ≤ Φ (u n) wBar := hΦ0 (u n) wBar
    have hmul : β (Φ (u n) wBar) * Φ (u n) wBar ≤ (1 / 2) * Φ (u n) wBar :=
      mul_le_mul_of_nonneg_right (hβ.lt_bound h0).le h0
    have hstep := (hdist (u n) wBar).trans (hmul.trans
      (mul_le_mul_of_nonneg_left (hΦ_le (u n) wBar) (by norm_num)))
    linarith
  have hRHS_lim : Tendsto (fun n ↦ (1 / 2) *
      f2Aggregator (banachFin (u n) wBar) (kannanFin T (u n) wBar)
        (fisherFin T (u n) wBar) + dist (y (n + 1)) w) atTop (nhds ((1 / 2) * D)) := by
    simpa [dist_self] using
      (hU_lim.const_mul (1 / 2 : ℝ)).add (hy1.dist (tendsto_const_nhds (x := w)))
  have hD_half : D ≤ (1 / 2) * D :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hRHS_lim (Filter.Eventually.of_forall hD_le)
  have hD_nonneg : 0 ≤ D := dist_nonneg
  have hD_zero : D = 0 := by linarith
  exact isPresicFixedPoint_iff.mpr (dist_eq_zero.mp hD_zero)

private lemma genMPrimeFin_le_f2Aggregator {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    {α γ δ : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hsum : α + 2 * γ + 2 * δ = 1)
    (T : (Fin η → X) → X) (u v : Fin η → X) :
    genMPrimeFin α γ δ T u v ≤
      f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v) := by
  rw [genMPrimeFin_apply, f2Aggregator_apply]
  let m : ℝ := max (banachFin u v) (max (kannanFin T u v) (fisherFin T u v))
  have h1 : banachFin u v ≤ m := le_max_left _ _
  have h2 : kannanFin T u v ≤ m := le_max_of_le_right (le_max_left _ _)
  have h3 : fisherFin T u v ≤ m := le_max_of_le_right (le_max_right _ _)
  calc
    α * banachFin u v + 2 * γ * kannanFin T u v + 2 * δ * fisherFin T u v
      ≤ α * m + 2 * γ * m + 2 * δ * m := by
        gcongr
    _ = (α + 2 * γ + 2 * δ) * m := by ring
    _ = m := by rw [hsum, one_mul]

end PrivateHelpers

/-! ### Finite and Infinite $\mathcal{C}_\eta$ Contractions -/

section CContractionResults

/-- On any metric space, a finite-arity $\mathcal{C}_\eta$ contraction admits at most one Prešić
fixed point. -/
theorem IsCContraction.eq_of_isPresicFixedPoint {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {α γ δ : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} (hT : IsCContraction α γ δ β T)
    {w v : X} (hw : IsPresicFixedPoint T w) (hv : IsPresicFixedPoint T v) : w = v := by
  rcases isCContraction_iff.mp hT with ⟨hα, hγ, hδ, hsum, hβ, hdist⟩
  exact eq_of_isPresicFixedPoint_of_le_f2 hβ (genMPrimeFin_nonneg hα hγ hδ T)
    (genMPrimeFin_le_f2Aggregator hα hγ hδ hsum T) hdist hw hv

/-- On a complete metric space, for every initial tuple `init : Fin η → X` and every Prešić fixed
point `w` of a $\mathcal{C}_\eta$ contraction `T`, the multi-step sequence `presicSeq T init`
converges to `w`. -/
theorem IsCContraction.tendsto_presicSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsCContraction α γ δ β T) (init : Fin η → X) {w : X}
    (hw : IsPresicFixedPoint T w) : Tendsto (presicSeq T init) atTop (nhds w) := by
  rcases isCContraction_iff.mp hT with ⟨hα, hγ, hδ, hsum, hβ, hdist⟩
  have hcauchy : CauchySeq (presicSeq T init) :=
    cauchySeq_presicSeq_of_le_f2 hβ (genMPrimeFin_nonneg hα hγ hδ T)
      (genMPrimeFin_le_f2Aggregator hα hγ hδ hsum T) hdist init
  obtain ⟨w', hw'⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfp' : IsPresicFixedPoint T w' :=
    isPresicFixedPoint_of_tendsto_of_le_f2 hβ (genMPrimeFin_nonneg hα hγ hδ T)
      (genMPrimeFin_le_f2Aggregator hα hγ hδ hsum T) hdist hw'
  rwa [hT.eq_of_isPresicFixedPoint hfp' hw] at hw'

/-- Every finite-arity $\mathcal{C}_\eta$ contraction on a nonempty complete metric space admits a
unique Prešić fixed point. -/
theorem IsCContraction.existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsCContraction α γ δ β T) : ∃! w : X, IsPresicFixedPoint T w := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let init : Fin η → X := fun _ ↦ x₀
  rcases isCContraction_iff.mp hT with ⟨hα, hγ, hδ, hsum, hβ, hdist⟩
  have hcauchy : CauchySeq (presicSeq T init) :=
    cauchySeq_presicSeq_of_le_f2 hβ (genMPrimeFin_nonneg hα hγ hδ T)
      (genMPrimeFin_le_f2Aggregator hα hγ hδ hsum T) hdist init
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hfp : IsPresicFixedPoint T w :=
    isPresicFixedPoint_of_tendsto_of_le_f2 hβ (genMPrimeFin_nonneg hα hγ hδ T)
      (genMPrimeFin_le_f2Aggregator hα hγ hδ hsum T) hdist hw
  exact ⟨w, hfp, fun v hv ↦ hT.eq_of_isPresicFixedPoint hv hfp⟩

/-- For every initial tuple `init : Fin η → X`, the multi-step sequence `presicSeq T init` of a
$\mathcal{C}_\eta$ contraction on a nonempty complete metric space converges to its unique Prešić
fixed point. -/
theorem IsCContraction.tendsto_presicSeq_choose {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsCContraction α γ δ β T) (init : Fin η → X) :
    Tendsto (presicSeq T init) atTop (nhds hT.existsUnique_fixedPoint.choose) :=
  hT.tendsto_presicSeq init hT.existsUnique_fixedPoint.choose_spec.1

/-- On any metric space, a generalized infinite-arity $\mathcal{C}_\eta$ contraction admits at
most one constant-tuple fixed point. -/
theorem IsGenCContraction.eq_of_isInfFixedPoint {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {α γ δ : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} (hU : IsGenCContraction η α γ δ β U)
    {w v : X} (hw : IsInfFixedPoint U w) (hv : IsInfFixedPoint U v) : w = v :=
  (isGenCContraction_iff_fin.mp hU).eq_of_isPresicFixedPoint
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hw)
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hv)

/-- Every generalized infinite-arity $\mathcal{C}_\eta$ contraction on a nonempty complete metric
space admits a unique constant-tuple fixed point. -/
theorem IsGenCContraction.existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenCContraction η α γ δ β U) : ∃! w : X, IsInfFixedPoint U w := by
  simp_rw [isInfFixedPoint_iff_isPresicFixedPoint (η := η)]
  exact (isGenCContraction_iff_fin.mp hU).existsUnique_fixedPoint

/-- On a complete metric space, for every initial tuple `init : Fin η → X` and every fixed point
`w` of a generalized $\mathcal{C}_\eta$ contraction `U`, the infinite $\eta$-Picard sequence
`infEtaPicardSeq U init` converges to `w`. -/
theorem IsGenCContraction.tendsto_infEtaPicardSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenCContraction η α γ δ β U) (init : Fin η → X) {w : X}
    (hw : IsInfFixedPoint U w) : Tendsto (infEtaPicardSeq U init) atTop (nhds w) := by
  rw [infEtaPicardSeq_def]
  exact (isGenCContraction_iff_fin.mp hU).tendsto_presicSeq init
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hw)

/-- For every initial tuple `init : Fin η → X`, the infinite $\eta$-Picard sequence
`infEtaPicardSeq U init` of a generalized $\mathcal{C}_\eta$ contraction on a nonempty complete
metric space converges to its unique fixed point. -/
theorem IsGenCContraction.tendsto_infEtaPicardSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {α γ δ : ℝ} {β : ℝ → ℝ}
    {U : (ℕ → X) → X} (hU : IsGenCContraction η α γ δ β U) (init : Fin η → X) :
    Tendsto (infEtaPicardSeq U init) atTop (nhds hU.existsUnique_fixedPoint.choose) :=
  hU.tendsto_infEtaPicardSeq init hU.existsUnique_fixedPoint.choose_spec.1

end CContractionResults

/-! ### Generalized Kannan, Fisher, and Banach Contractions -/

section KannanFisherBanachResults

/-- Every finite-arity Kannan generalized contraction (`c ∈ (0, 1/2)`) is a $\mathcal{C}_\eta$
contraction with parameters `α = 0, γ = 1 / 2, δ = 0` and constant comparison map `fun _ ↦ c`. -/
theorem IsKannanGenContractionFin.isCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ}
    [NeZero η] {c : ℝ} {T : (Fin η → X) → X} (hT : IsKannanGenContractionFin c T) :
    IsCContraction 0 (1 / 2) 0 (fun _ ↦ c) T := by
  rcases isKannanGenContractionFin_iff.mp hT with ⟨hc0, hc1, hdist⟩
  rw [isCContraction_iff]
  refine ⟨le_rfl, by norm_num, le_rfl, by norm_num,
    isGeraghtyGen_const (by norm_num) hc0.le hc1, fun u v ↦ ?_⟩
  have hM : genMPrimeFin 0 (1 / 2) 0 T u v = kannanFin T u v := by
    rw [genMPrimeFin_apply]
    ring
  rw [hM]
  exact hdist u v

/-- Every infinite-arity Kannan generalized contraction (`c ∈ (0, 1/2)`) is a generalized
$\mathcal{C}_\eta$ contraction with parameters `α = 0, γ = 1 / 2, δ = 0` and constant comparison
map `fun _ ↦ c`. -/
theorem IsKannanGenContractionInf.isGenCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ}
    [NeZero η] {c : ℝ} {U : (ℕ → X) → X} (hU : IsKannanGenContractionInf η c U) :
    IsGenCContraction η 0 (1 / 2) 0 (fun _ ↦ c) U :=
  isGenCContraction_iff_fin.mpr (isKannanGenContractionInf_iff_fin.mp hU).isCContraction

/-- Every finite-arity Kannan generalized contraction on a nonempty complete metric space admits a
unique Prešić fixed point. -/
theorem IsKannanGenContractionFin.existsUnique_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsKannanGenContractionFin c T) : ∃! w : X, IsPresicFixedPoint T w :=
  hT.isCContraction.existsUnique_fixedPoint

/-- Multi-step Picard convergence for a finite-arity Kannan generalized contraction on a complete
metric space. -/
theorem IsKannanGenContractionFin.tendsto_presicSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X} (hT : IsKannanGenContractionFin c T)
    (init : Fin η → X) {w : X} (hw : IsPresicFixedPoint T w) :
    Tendsto (presicSeq T init) atTop (nhds w) :=
  hT.isCContraction.tendsto_presicSeq init hw

/-- Multi-step Picard convergence to the chosen unique fixed point of a finite-arity Kannan
generalized contraction on a nonempty complete metric space. -/
theorem IsKannanGenContractionFin.tendsto_presicSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsKannanGenContractionFin c T) (init : Fin η → X) :
    Tendsto (presicSeq T init) atTop (nhds hT.existsUnique_fixedPoint.choose) :=
  hT.tendsto_presicSeq init hT.existsUnique_fixedPoint.choose_spec.1

/-- Every infinite-arity Kannan generalized contraction on a nonempty complete metric space admits
a unique constant-tuple fixed point. -/
theorem IsKannanGenContractionInf.existsUnique_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsKannanGenContractionInf η c U) : ∃! w : X, IsInfFixedPoint U w :=
  hU.isGenCContraction.existsUnique_fixedPoint

/-- Infinite $\eta$-Picard convergence for an infinite-arity Kannan generalized contraction on a
complete metric space. -/
theorem IsKannanGenContractionInf.tendsto_infEtaPicardSeq {X : Type*} [MetricSpace X]
    [CompleteSpace X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsKannanGenContractionInf η c U) (init : Fin η → X) {w : X}
    (hw : IsInfFixedPoint U w) : Tendsto (infEtaPicardSeq U init) atTop (nhds w) :=
  hU.isGenCContraction.tendsto_infEtaPicardSeq init hw

/-- Infinite $\eta$-Picard convergence to the chosen unique fixed point of an infinite-arity
Kannan generalized contraction on a nonempty complete metric space. -/
theorem IsKannanGenContractionInf.tendsto_infEtaPicardSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsKannanGenContractionInf η c U) (init : Fin η → X) :
    Tendsto (infEtaPicardSeq U init) atTop (nhds hU.existsUnique_fixedPoint.choose) :=
  hU.tendsto_infEtaPicardSeq init hU.existsUnique_fixedPoint.choose_spec.1

/-- Every finite-arity Fisher generalized contraction (`c ∈ (0, 1/2)`) is a $\mathcal{C}_\eta$
contraction with parameters `α = 0, γ = 0, δ = 1 / 2` and constant comparison map `fun _ ↦ c`. -/
theorem IsFisherGenContractionFin.isCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ}
    [NeZero η] {c : ℝ} {T : (Fin η → X) → X} (hT : IsFisherGenContractionFin c T) :
    IsCContraction 0 0 (1 / 2) (fun _ ↦ c) T := by
  rcases isFisherGenContractionFin_iff.mp hT with ⟨hc0, hc1, hdist⟩
  rw [isCContraction_iff]
  refine ⟨le_rfl, le_rfl, by norm_num, by norm_num,
    isGeraghtyGen_const (by norm_num) hc0.le hc1, fun u v ↦ ?_⟩
  have hM : genMPrimeFin 0 0 (1 / 2) T u v = fisherFin T u v := by
    rw [genMPrimeFin_apply]
    ring
  rw [hM]
  exact hdist u v

/-- Every infinite-arity Fisher generalized contraction (`c ∈ (0, 1/2)`) is a generalized
$\mathcal{C}_\eta$ contraction with parameters `α = 0, γ = 0, δ = 1 / 2` and constant comparison
map `fun _ ↦ c`. -/
theorem IsFisherGenContractionInf.isGenCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ}
    [NeZero η] {c : ℝ} {U : (ℕ → X) → X} (hU : IsFisherGenContractionInf η c U) :
    IsGenCContraction η 0 0 (1 / 2) (fun _ ↦ c) U :=
  isGenCContraction_iff_fin.mpr (isFisherGenContractionInf_iff_fin.mp hU).isCContraction

/-- Every finite-arity Fisher generalized contraction on a nonempty complete metric space admits a
unique Prešić fixed point. -/
theorem IsFisherGenContractionFin.existsUnique_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsFisherGenContractionFin c T) : ∃! w : X, IsPresicFixedPoint T w :=
  hT.isCContraction.existsUnique_fixedPoint

/-- Multi-step Picard convergence for a finite-arity Fisher generalized contraction on a complete
metric space. -/
theorem IsFisherGenContractionFin.tendsto_presicSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X} (hT : IsFisherGenContractionFin c T)
    (init : Fin η → X) {w : X} (hw : IsPresicFixedPoint T w) :
    Tendsto (presicSeq T init) atTop (nhds w) :=
  hT.isCContraction.tendsto_presicSeq init hw

/-- Multi-step Picard convergence to the chosen unique fixed point of a finite-arity Fisher
generalized contraction on a nonempty complete metric space. -/
theorem IsFisherGenContractionFin.tendsto_presicSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsFisherGenContractionFin c T) (init : Fin η → X) :
    Tendsto (presicSeq T init) atTop (nhds hT.existsUnique_fixedPoint.choose) :=
  hT.tendsto_presicSeq init hT.existsUnique_fixedPoint.choose_spec.1

/-- Every infinite-arity Fisher generalized contraction on a nonempty complete metric space admits
a unique constant-tuple fixed point. -/
theorem IsFisherGenContractionInf.existsUnique_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsFisherGenContractionInf η c U) : ∃! w : X, IsInfFixedPoint U w :=
  hU.isGenCContraction.existsUnique_fixedPoint

/-- Infinite $\eta$-Picard convergence for an infinite-arity Fisher generalized contraction on a
complete metric space. -/
theorem IsFisherGenContractionInf.tendsto_infEtaPicardSeq {X : Type*} [MetricSpace X]
    [CompleteSpace X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsFisherGenContractionInf η c U) (init : Fin η → X) {w : X}
    (hw : IsInfFixedPoint U w) : Tendsto (infEtaPicardSeq U init) atTop (nhds w) :=
  hU.isGenCContraction.tendsto_infEtaPicardSeq init hw

/-- Infinite $\eta$-Picard convergence to the chosen unique fixed point of an infinite-arity
Fisher generalized contraction on a nonempty complete metric space. -/
theorem IsFisherGenContractionInf.tendsto_infEtaPicardSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsFisherGenContractionInf η c U) (init : Fin η → X) :
    Tendsto (infEtaPicardSeq U init) atTop (nhds hU.existsUnique_fixedPoint.choose) :=
  hU.tendsto_infEtaPicardSeq init hU.existsUnique_fixedPoint.choose_spec.1

/-- When `c < 1 / 2`, a finite-arity Banach generalized contraction is a $\mathcal{C}_\eta$
contraction with parameters `α = 1, γ = 0, δ = 0` and constant comparison map `fun _ ↦ c`. -/
theorem IsBanachGenContractionFin.isCContraction_of_lt_half {X : Type*} [PseudoMetricSpace X]
    {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X} (hT : IsBanachGenContractionFin c T)
    (hc : c < 1 / 2) : IsCContraction 1 0 0 (fun _ ↦ c) T := by
  rcases isBanachGenContractionFin_iff.mp hT with ⟨hc0, _, hdist⟩
  rw [isCContraction_iff]
  refine ⟨by norm_num, le_rfl, le_rfl, by norm_num,
    isGeraghtyGen_const (by norm_num) hc0.le hc, fun u v ↦ ?_⟩
  have hM : genMPrimeFin 1 0 0 T u v = banachFin u v := by
    rw [genMPrimeFin_apply]
    ring
  rw [hM]
  exact hdist u v

/-- When `c < 1 / 2`, an infinite-arity Banach generalized contraction is a generalized
$\mathcal{C}_\eta$ contraction with parameters `α = 1, γ = 0, δ = 0` and constant comparison map
`fun _ ↦ c`. -/
theorem IsBanachGenContractionInf.isGenCContraction_of_lt_half {X : Type*} [PseudoMetricSpace X]
    {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X} (hU : IsBanachGenContractionInf η c U)
    (hc : c < 1 / 2) : IsGenCContraction η 1 0 0 (fun _ ↦ c) U :=
  isGenCContraction_iff_fin.mpr
    ((isBanachGenContractionInf_iff_fin.mp hU).isCContraction_of_lt_half hc)

/-- Every finite-arity Banach generalized contraction (`c ∈ (0, 1)`) is a Prešić $\eta$-step
contraction with weight `c` concentrated on `etaLast η`. -/
theorem IsBanachGenContractionFin.isPresicContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ}
    [NeZero η] {c : ℝ} {T : (Fin η → X) → X} (hT : IsBanachGenContractionFin c T) :
    IsPresicContraction (fun i : Fin η ↦ if i = etaLast η then c else 0) T := by
  rcases isBanachGenContractionFin_iff.mp hT with ⟨hc0, hc1, hdist⟩
  rw [isPresicContraction_iff]
  refine ⟨fun i ↦ by split_ifs <;> linarith, ?_, fun x ↦ ?_⟩
  · simp [hc1]
  · refine (hdist (fun i ↦ x i.castSucc) (fun i ↦ x i.succ)).trans (le_of_eq ?_)
    rw [banachFin_apply, Finset.sum_eq_single (etaLast η)]
    · simp
    · intro i _ hne
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ (etaLast η)) hmem

/-- Every finite-arity Banach generalized contraction (`c ∈ (0, 1)`) on a nonempty complete metric
space admits a unique Prešić fixed point. -/
theorem IsBanachGenContractionFin.existsUnique_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsBanachGenContractionFin c T) : ∃! w : X, IsPresicFixedPoint T w :=
  PaperLib.IsPresicContraction.existsUnique_isPresicFixedPoint hT.isPresicContraction

/-- Multi-step Picard convergence for a finite-arity Banach generalized contraction (`c ∈ (0, 1)`)
on a complete metric space. -/
theorem IsBanachGenContractionFin.tendsto_presicSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsBanachGenContractionFin c T) (init : Fin η → X) {w : X}
    (hw : IsPresicFixedPoint T w) : Tendsto (presicSeq T init) atTop (nhds w) := by
  have : Nonempty X := ⟨w⟩
  rw [PaperLib.IsPresicContraction.fixedPoint_unique hT.isPresicContraction hw]
  exact PaperLib.IsPresicContraction.tendsto_presicSeq hT.isPresicContraction init

/-- Multi-step Picard convergence to the chosen unique fixed point of a finite-arity Banach
generalized contraction (`c ∈ (0, 1)`) on a nonempty complete metric space. -/
theorem IsBanachGenContractionFin.tendsto_presicSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {T : (Fin η → X) → X}
    (hT : IsBanachGenContractionFin c T) (init : Fin η → X) :
    Tendsto (presicSeq T init) atTop (nhds hT.existsUnique_fixedPoint.choose) :=
  hT.tendsto_presicSeq init hT.existsUnique_fixedPoint.choose_spec.1

/-- Every infinite-arity Banach generalized contraction (`c ∈ (0, 1)`) on a nonempty complete
metric space admits a unique constant-tuple fixed point. -/
theorem IsBanachGenContractionInf.existsUnique_fixedPoint {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsBanachGenContractionInf η c U) : ∃! w : X, IsInfFixedPoint U w := by
  simp_rw [isInfFixedPoint_iff_isPresicFixedPoint (η := η)]
  exact (isBanachGenContractionInf_iff_fin.mp hU).existsUnique_fixedPoint

/-- Infinite $\eta$-Picard convergence for an infinite-arity Banach generalized contraction
(`c ∈ (0, 1)`) on a complete metric space. -/
theorem IsBanachGenContractionInf.tendsto_infEtaPicardSeq {X : Type*} [MetricSpace X]
    [CompleteSpace X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsBanachGenContractionInf η c U) (init : Fin η → X) {w : X}
    (hw : IsInfFixedPoint U w) : Tendsto (infEtaPicardSeq U init) atTop (nhds w) := by
  rw [infEtaPicardSeq_def]
  exact (isBanachGenContractionInf_iff_fin.mp hU).tendsto_presicSeq init
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hw)

/-- Infinite $\eta$-Picard convergence to the chosen unique fixed point of an infinite-arity
Banach generalized contraction (`c ∈ (0, 1)`) on a nonempty complete metric space. -/
theorem IsBanachGenContractionInf.tendsto_infEtaPicardSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {c : ℝ} {U : (ℕ → X) → X}
    (hU : IsBanachGenContractionInf η c U) (init : Fin η → X) :
    Tendsto (infEtaPicardSeq U init) atTop (nhds hU.existsUnique_fixedPoint.choose) :=
  hU.tendsto_infEtaPicardSeq init hU.existsUnique_fixedPoint.choose_spec.1

end KannanFisherBanachResults

/-! ### Finite and Infinite $L^\alpha_\eta$ Contractions -/

section LContractionResults

private lemma isLContraction_f1_isCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ}
    [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hsum : c₁ + 2 * c₂ + 2 * c₃ = 1)
    (hf1 : ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f1Aggregator c₁ c₂ c₃ x₁ x₂ x₃)
    (hβ : IsGeraghtyGen (1 / 2) β)
    (hdist : ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genLFin f T u v) * genLFin f T u v) :
    IsCContraction c₁ c₂ c₃ β T := by
  rw [isCContraction_iff]
  refine ⟨hc₁, hc₂, hc₃, hsum, hβ, fun u v ↦ ?_⟩
  have hEq : genLFin f T u v = genMPrimeFin c₁ c₂ c₃ T u v := by
    rw [genLFin_apply, genMPrimeFin_apply,
      hf1 _ (banachFin_nonneg u v) _ (kannanFin_nonneg T u v) _ (fisherFin_nonneg T u v),
      f1Aggregator_apply]
  have h := hdist u v
  rwa [hEq] at h

private lemma isLContraction_f3_isBanachGenContractionFin {X : Type*} [PseudoMetricSpace X]
    {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hf3 : ∀ x₁ ≥ 0, ∀ x₂ ≥ 0, ∀ x₃ ≥ 0, f x₁ x₂ x₃ = f3Aggregator x₁ x₂ x₃)
    (hβ : IsGeraghtyGen (1 / 2) β)
    (hdist : ∀ u v : Fin η → X, dist (T u) (T v) ≤ β (genLFin f T u v) * genLFin f T u v) :
    IsBanachGenContractionFin (1 / 2) T := by
  rw [isBanachGenContractionFin_iff]
  refine ⟨by norm_num, by norm_num, fun u v ↦ ?_⟩
  have hEq : genLFin f T u v =
      min (banachFin u v) (min (kannanFin T u v) (fisherFin T u v)) := by
    rw [genLFin_apply,
      hf3 _ (banachFin_nonneg u v) _ (kannanFin_nonneg T u v) _ (fisherFin_nonneg T u v),
      f3Aggregator_apply]
  have hL0 : 0 ≤ genLFin f T u v := by
    rw [hEq]
    exact le_min (banachFin_nonneg u v) (le_min (kannanFin_nonneg T u v) (fisherFin_nonneg T u v))
  have hL_le : genLFin f T u v ≤ banachFin u v := by
    rw [hEq]
    exact min_le_left _ _
  calc
    dist (T u) (T v) ≤ β (genLFin f T u v) * genLFin f T u v := hdist u v
    _ ≤ (1 / 2) * genLFin f T u v :=
      mul_le_mul_of_nonneg_right (hβ.lt_bound hL0).le hL0
    _ ≤ (1 / 2) * banachFin u v :=
      mul_le_mul_of_nonneg_left hL_le (by norm_num)

/-- On any metric space, a finite-arity $L^{\alpha^*}_\eta$ contraction admits at most one Prešić
fixed point. -/
theorem IsLContraction.eq_of_isPresicFixedPoint {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} (hT : IsLContraction f β T)
    {w v : X} (hw : IsPresicFixedPoint T w) (hv : IsPresicFixedPoint T v) : w = v := by
  rcases isLContraction_iff.mp hT with ⟨hf, hβ, hdist⟩
  rcases memClassF_iff.mp hf with ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hsum, hf1⟩ | hf2 | hf3
  · exact (isLContraction_f1_isCContraction hc₁ hc₂ hc₃ hsum hf1 hβ
      hdist).eq_of_isPresicFixedPoint hw hv
  · refine eq_of_isPresicFixedPoint_of_le_f2 hβ (fun u u' ↦ ?_) (fun u u' ↦ ?_) hdist hw hv
    · rw [genLFin_apply]
      exact hf.nonneg (banachFin_nonneg u u') (kannanFin_nonneg T u u') (fisherFin_nonneg T u u')
    · rw [genLFin_apply,
        hf2 _ (banachFin_nonneg u u') _ (kannanFin_nonneg T u u') _ (fisherFin_nonneg T u u')]
  · exact PaperLib.IsPresicContraction.eq_of_isPresicFixedPoint
      (isLContraction_f3_isBanachGenContractionFin hf3 hβ hdist).isPresicContraction hw hv

/-- Every finite-arity $L^{\alpha^*}_\eta$ contraction on a nonempty complete metric space admits
a unique Prešić fixed point. -/
theorem IsLContraction.existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsLContraction f β T) : ∃! w : X, IsPresicFixedPoint T w := by
  rcases isLContraction_iff.mp hT with ⟨hf, hβ, hdist⟩
  rcases memClassF_iff.mp hf with ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hsum, hf1⟩ | hf2 | hf3
  · exact (isLContraction_f1_isCContraction hc₁ hc₂ hc₃ hsum hf1 hβ hdist).existsUnique_fixedPoint
  · obtain ⟨x₀⟩ := ‹Nonempty X›
    let init : Fin η → X := fun _ ↦ x₀
    have hΦ0 : ∀ u v : Fin η → X, 0 ≤ genLFin f T u v := fun u v ↦ by
      rw [genLFin_apply]
      exact hf.nonneg (banachFin_nonneg u v) (kannanFin_nonneg T u v) (fisherFin_nonneg T u v)
    have hΦ_le : ∀ u v : Fin η → X,
        genLFin f T u v ≤ f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v) :=
      fun u v ↦ by
        rw [genLFin_apply,
          hf2 _ (banachFin_nonneg u v) _ (kannanFin_nonneg T u v) _ (fisherFin_nonneg T u v)]
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_presicSeq_of_le_f2 hβ hΦ0 hΦ_le hdist init)
    have hfp : IsPresicFixedPoint T w :=
      isPresicFixedPoint_of_tendsto_of_le_f2 hβ hΦ0 hΦ_le hdist hw
    exact ⟨w, hfp, fun v hv ↦ hT.eq_of_isPresicFixedPoint hv hfp⟩
  · exact (isLContraction_f3_isBanachGenContractionFin hf3 hβ hdist).existsUnique_fixedPoint

/-- Multi-step Picard convergence for a finite-arity $L^{\alpha^*}_\eta$ contraction on a complete
metric space. -/
theorem IsLContraction.tendsto_presicSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsLContraction f β T) (init : Fin η → X) {w : X}
    (hw : IsPresicFixedPoint T w) : Tendsto (presicSeq T init) atTop (nhds w) := by
  rcases isLContraction_iff.mp hT with ⟨hf, hβ, hdist⟩
  rcases memClassF_iff.mp hf with ⟨c₁, hc₁, c₂, hc₂, c₃, hc₃, hsum, hf1⟩ | hf2 | hf3
  · exact (isLContraction_f1_isCContraction hc₁ hc₂ hc₃ hsum hf1 hβ hdist).tendsto_presicSeq
      init hw
  · have hΦ0 : ∀ u v : Fin η → X, 0 ≤ genLFin f T u v := fun u v ↦ by
      rw [genLFin_apply]
      exact hf.nonneg (banachFin_nonneg u v) (kannanFin_nonneg T u v) (fisherFin_nonneg T u v)
    have hΦ_le : ∀ u v : Fin η → X,
        genLFin f T u v ≤ f2Aggregator (banachFin u v) (kannanFin T u v) (fisherFin T u v) :=
      fun u v ↦ by
        rw [genLFin_apply,
          hf2 _ (banachFin_nonneg u v) _ (kannanFin_nonneg T u v) _ (fisherFin_nonneg T u v)]
    obtain ⟨w', hw'⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_presicSeq_of_le_f2 hβ hΦ0 hΦ_le hdist init)
    have hfp' : IsPresicFixedPoint T w' :=
      isPresicFixedPoint_of_tendsto_of_le_f2 hβ hΦ0 hΦ_le hdist hw'
    rwa [hT.eq_of_isPresicFixedPoint hfp' hw] at hw'
  · exact (isLContraction_f3_isBanachGenContractionFin hf3 hβ hdist).tendsto_presicSeq init hw

/-- Multi-step Picard convergence to the chosen unique fixed point of a finite-arity
$L^{\alpha^*}_\eta$ contraction on a nonempty complete metric space. -/
theorem IsLContraction.tendsto_presicSeq_choose {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsLContraction f β T) (init : Fin η → X) :
    Tendsto (presicSeq T init) atTop (nhds hT.existsUnique_fixedPoint.choose) :=
  hT.tendsto_presicSeq init hT.existsUnique_fixedPoint.choose_spec.1

/-- On any metric space, a generalized infinite-arity $L^\alpha_\eta$ contraction admits at most
one constant-tuple fixed point. -/
theorem IsGenLContraction.eq_of_isInfFixedPoint {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} (hU : IsGenLContraction η f β U)
    {w v : X} (hw : IsInfFixedPoint U w) (hv : IsInfFixedPoint U v) : w = v :=
  (isGenLContraction_iff_fin.mp hU).eq_of_isPresicFixedPoint
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hw)
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hv)

/-- Every generalized infinite-arity $L^\alpha_\eta$ contraction on a nonempty complete metric
space admits a unique constant-tuple fixed point. -/
theorem IsGenLContraction.existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenLContraction η f β U) : ∃! w : X, IsInfFixedPoint U w := by
  simp_rw [isInfFixedPoint_iff_isPresicFixedPoint (η := η)]
  exact (isGenLContraction_iff_fin.mp hU).existsUnique_fixedPoint

/-- Infinite $\eta$-Picard convergence for a generalized infinite-arity $L^\alpha_\eta$
contraction on a complete metric space. -/
theorem IsGenLContraction.tendsto_infEtaPicardSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenLContraction η f β U) (init : Fin η → X) {w : X}
    (hw : IsInfFixedPoint U w) : Tendsto (infEtaPicardSeq U init) atTop (nhds w) := by
  rw [infEtaPicardSeq_def]
  exact (isGenLContraction_iff_fin.mp hU).tendsto_presicSeq init
    (isInfFixedPoint_iff_isPresicFixedPoint.mp hw)

/-- Infinite $\eta$-Picard convergence to the chosen unique fixed point of a generalized
infinite-arity $L^\alpha_\eta$ contraction on a nonempty complete metric space. -/
theorem IsGenLContraction.tendsto_infEtaPicardSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {f : ℝ → ℝ → ℝ → ℝ} {β : ℝ → ℝ}
    {U : (ℕ → X) → X} (hU : IsGenLContraction η f β U) (init : Fin η → X) :
    Tendsto (infEtaPicardSeq U init) atTop (nhds hU.existsUnique_fixedPoint.choose) :=
  hU.tendsto_infEtaPicardSeq init hU.existsUnique_fixedPoint.choose_spec.1

end LContractionResults

/-! ### Finite and Infinite $H^\alpha_\eta$ Contractions -/

section HContractionResults

/-- Every finite-arity $H^{\alpha^*}_\eta$ contraction (`α ∈ [0, 1]`, `β ∈ 𝔾_{1/2}`) is a
$\mathcal{C}_\eta$ contraction with parameters `0`, `α / 2`, and `(1 - α) / 2`. -/
theorem IsHContraction.isCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    {α : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} (hT : IsHContraction α β T) :
    IsCContraction 0 (α / 2) ((1 - α) / 2) β T := by
  rcases isHContraction_iff.mp hT with ⟨hα0, hα1, hβ, hdist⟩
  rw [isCContraction_iff]
  refine ⟨le_rfl, by linarith, by linarith, by ring, hβ, fun u v ↦ ?_⟩
  have hEq : genMPrimeFin 0 (α / 2) ((1 - α) / 2) T u v = genMFin α T u v := by
    rw [genMPrimeFin_apply, genMFin_apply]
    ring
  rw [hEq]
  exact hdist u v

/-- Every generalized infinite-arity $H^\alpha_\eta$ contraction (`α ∈ [0, 1]`, `β ∈ 𝔾_{1/2}`) is
a generalized $\mathcal{C}_\eta$ contraction with parameters `0`, `α / 2`, and `(1 - α) / 2`. -/
theorem IsGenHContraction.isGenCContraction {X : Type*} [PseudoMetricSpace X] {η : ℕ} [NeZero η]
    {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} (hU : IsGenHContraction η α β U) :
    IsGenCContraction η 0 (α / 2) ((1 - α) / 2) β U :=
  isGenCContraction_iff_fin.mpr (isGenHContraction_iff_fin.mp hU).isCContraction

/-- On any metric space, a finite-arity $H^{\alpha^*}_\eta$ contraction admits at most one Prešić
fixed point. -/
theorem IsHContraction.eq_of_isPresicFixedPoint {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {α : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X} (hT : IsHContraction α β T)
    {w v : X} (hw : IsPresicFixedPoint T w) (hv : IsPresicFixedPoint T v) : w = v :=
  hT.isCContraction.eq_of_isPresicFixedPoint hw hv

/-- Every finite-arity $H^{\alpha^*}_\eta$ contraction on a nonempty complete metric space admits
a unique Prešić fixed point. -/
theorem IsHContraction.existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {α : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsHContraction α β T) : ∃! w : X, IsPresicFixedPoint T w :=
  hT.isCContraction.existsUnique_fixedPoint

/-- Multi-step Picard convergence for a finite-arity $H^{\alpha^*}_\eta$ contraction on a complete
metric space. -/
theorem IsHContraction.tendsto_presicSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {α : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsHContraction α β T) (init : Fin η → X) {w : X}
    (hw : IsPresicFixedPoint T w) : Tendsto (presicSeq T init) atTop (nhds w) :=
  hT.isCContraction.tendsto_presicSeq init hw

/-- Multi-step Picard convergence to the chosen unique fixed point of a finite-arity
$H^{\alpha^*}_\eta$ contraction on a nonempty complete metric space. -/
theorem IsHContraction.tendsto_presicSeq_choose {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {α : ℝ} {β : ℝ → ℝ} {T : (Fin η → X) → X}
    (hT : IsHContraction α β T) (init : Fin η → X) :
    Tendsto (presicSeq T init) atTop (nhds hT.existsUnique_fixedPoint.choose) :=
  hT.tendsto_presicSeq init hT.existsUnique_fixedPoint.choose_spec.1

/-- On any metric space, a generalized infinite-arity $H^\alpha_\eta$ contraction admits at most
one constant-tuple fixed point. -/
theorem IsGenHContraction.eq_of_isInfFixedPoint {X : Type*} [MetricSpace X] {η : ℕ} [NeZero η]
    {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X} (hU : IsGenHContraction η α β U)
    {w v : X} (hw : IsInfFixedPoint U w) (hv : IsInfFixedPoint U v) : w = v :=
  hU.isGenCContraction.eq_of_isInfFixedPoint hw hv

/-- Every generalized infinite-arity $H^\alpha_\eta$ contraction on a nonempty complete metric
space admits a unique constant-tuple fixed point. -/
theorem IsGenHContraction.existsUnique_fixedPoint {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {η : ℕ} [NeZero η] {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenHContraction η α β U) : ∃! w : X, IsInfFixedPoint U w :=
  hU.isGenCContraction.existsUnique_fixedPoint

/-- Infinite $\eta$-Picard convergence for a generalized infinite-arity $H^\alpha_\eta$
contraction on a complete metric space. -/
theorem IsGenHContraction.tendsto_infEtaPicardSeq {X : Type*} [MetricSpace X] [CompleteSpace X]
    {η : ℕ} [NeZero η] {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenHContraction η α β U) (init : Fin η → X) {w : X}
    (hw : IsInfFixedPoint U w) : Tendsto (infEtaPicardSeq U init) atTop (nhds w) :=
  hU.isGenCContraction.tendsto_infEtaPicardSeq init hw

/-- Infinite $\eta$-Picard convergence to the chosen unique fixed point of a generalized
infinite-arity $H^\alpha_\eta$ contraction on a nonempty complete metric space. -/
theorem IsGenHContraction.tendsto_infEtaPicardSeq_choose {X : Type*} [MetricSpace X]
    [CompleteSpace X] [Nonempty X] {η : ℕ} [NeZero η] {α : ℝ} {β : ℝ → ℝ} {U : (ℕ → X) → X}
    (hU : IsGenHContraction η α β U) (init : Fin η → X) :
    Tendsto (infEtaPicardSeq U init) atTop (nhds hU.existsUnique_fixedPoint.choose) :=
  hU.tendsto_infEtaPicardSeq init hU.existsUnique_fixedPoint.choose_spec.1

end HContractionResults

end Papers.arxiv_2202_01067
