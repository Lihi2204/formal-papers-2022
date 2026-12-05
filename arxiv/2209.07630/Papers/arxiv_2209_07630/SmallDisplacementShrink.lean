module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Freedman, Michael Starbird,
   "Shrinking Without Doing Much At All", arXiv:2209.07630 (v2),
   https://arxiv.org/abs/2209.07630, DOI: https://doi.org/10.2140/agt.2025.25.2099. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07630.Defs
public import Papers.arxiv_2209_07630.ShrinkState

import Papers.arxiv_2209_07630.TangentCircles
import Papers.arxiv_2209_07630.RetraceWiggle
import Mathlib.MeasureTheory.Measure.Real

/-!
# Global Small-Displacement Shrinking `BingTree` and Main Theorem

This module proves that the global small-displacement `BingTree` constructed in
`Papers.arxiv_2209_07630.ShrinkState` (`BingTree.smallDisplacementBingTree`, whose domain width
`< 1 + εL` and clasp-displacement `< ε σ.length` bounds are established there) shrinks whenever
`∑ (ε i)² = ∞`, yielding the main existence theorems of Michael Freedman and Michael Starbird,
*Shrinking Without Doing Much At All*
(`Shrinking_Without_Doing_Much.tex`, `arXiv:2209.07630v2`).

## Main declarations

- `BingTree.smallDisplacementBingTree_shrinks`: shrinking of `smallDisplacementBingTree` whenever
  `∑ (ε i)²` diverges.
- `BingTree.exists_shrinking_bingTree_of_not_summable_sq`: main existence theorem for any positive
  square-divergent sequence `ε : ℕ → ℝ`.
- `BingTree.exists_shrinking_bingTree_of_tendsto_sum_sq_atTop`: partial-sum `∑_{i=1}^n (ε i)² → ∞`
  formulation matching the informal statement.
- `BingTree.exists_shrinking_bingTree_with_decaying_displacements`: corollary with uniform
  displacement bound `< δ` and decay to `0` as string length tends to `∞`.
- `BingTree.small_displacement_shrink_inv_sqrt_witness`: concrete non-vacuity witness for
  `εL = 1 / 10` and `ε i = 1 / √(i + 1)`.

## Source correspondence

`Shrinking_Without_Doing_Much.tex`:

- Theorem 1 (lines 237--244, proof lines 246--315) and Introduction decaying-displacement claim
  (line 92):
  `BingTree.exists_shrinking_bingTree_of_not_summable_sq`,
  `BingTree.exists_shrinking_bingTree_of_tendsto_sum_sq_atTop`,
  `BingTree.exists_shrinking_bingTree_with_decaying_displacements`.
-/

public section

namespace Papers.arxiv_2209_07630

namespace BingTree

/-! ### Factored Pause-Exit Geometry and Phase Progression -/

private lemma pause_ancestors_bullseye {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) {μ p : List Bool} (bit : Bool)
    (hpp : (shrinkState εL ε μ).pausePrefix = p)
    (huτ : (shrinkState εL ε μ).u =
      middleThirdLeft ((smallDisplacementBingTree hεL hε_pos).c p)
        ((smallDisplacementBingTree hεL hε_pos).d p) (shrinkState εL ε μ).t₀
        (shrinkState εL ε μ).mode)
    (hvτ : (shrinkState εL ε μ).v =
      middleThirdRight ((smallDisplacementBingTree hεL hε_pos).c p)
        ((smallDisplacementBingTree hεL hε_pos).d p) (shrinkState εL ε μ).t₀
        (shrinkState εL ε μ).mode) :
    ∀ ν ∈ ancestorsIco p (μ ++ [bit]),
      let T := smallDisplacementBingTree hεL hε_pos; let st := shrinkState εL ε μ
      let u' := middleThirdLeft (T.c p) (T.d p) st.t₀ st.mode
      let v' := middleThirdRight (T.c p) (T.d p) st.t₀ st.mode
      T.c ν ≤ u' ∧ v' ≤ T.d ν ∧ T.a ν - T.c ν ≤ st.δMax ∧ T.a ν - T.c ν ≤ (v' - u') / 4 ∧
        T.d ν - T.b ν ≤ st.δMax ∧ T.d ν - T.b ν ≤ (v' - u') / 4 := by
  let T := smallDisplacementBingTree hεL hε_pos
  let st := shrinkState εL ε μ
  obtain ⟨_, _, hc₀u, huv, hvd₀, hlen₀, hδMax, _, _, _, _, _, _, _, _, _, _, _, _, hanc, _⟩ :=
    (stateInv_and_step_bounds hεL hε_pos μ.length μ le_rfl).1
  intro ν hν
  dsimp only
  rw [← huτ, ← hvτ]
  rw [ancestorsIco_snoc, mem_ancestorsIcc_iff] at hν
  have hν_inv := (stateInv_and_step_bounds hεL hε_pos ν.length ν le_rfl).1
  have hν_fields : (shrinkState εL ε ν).c₀ = st.c₀ ∧ (shrinkState εL ε ν).d₀ = st.d₀ ∧
      (shrinkState εL ε ν).u = st.u ∧ (shrinkState εL ε ν).v = st.v ∧
      (shrinkState εL ε ν).δMax = st.δMax := by
    by_cases hνμ : ν = μ
    · subst hνμ; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, _, _, hc₀ν, hd₀ν, huν, hvν, hδν, _⟩ := hanc ν (hpp.symm ▸ hν.1) hν.2 hνμ
      exact ⟨hc₀ν, hd₀ν, huν, hvν, hδν⟩
  have hν_arc := hν_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hν_fields.1, hν_fields.2.1, hν_fields.2.2.1, hν_fields.2.2.2.1,
    hν_fields.2.2.2.2] at hν_arc
  have hν_arc' := hν_arc
  rw [inBullseyeArc_iff] at hν_arc'
  let capν := bullseyeCap st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax
  have hstepν_pos : 0 < min capν (ε ν.length / 2) :=
    lt_min (bullseyeCap_pos huv hlen₀ hδMax) (half_pos (hε_pos ν.length))
  obtain ⟨⟨_, hδLν, _, hδRν, _⟩, _⟩ := bullseyeStep_properties hc₀u huv hvd₀ hlen₀ hδMax
    hν_arc hstepν_pos (min_le_left _ _)
  have ha_eq : T.a ν - T.c ν = (stateDelta εL ε ν.length (shrinkState εL ε ν)).1 := by
    rw [smallDisplacementBingTree_a_eq, smallDisplacementBingTree_c_eq, stateClasp_fst]; ring
  have hb_eq : T.d ν - T.b ν = (stateDelta εL ε ν.length (shrinkState εL ε ν)).2 := by
    rw [smallDisplacementBingTree_d_eq, smallDisplacementBingTree_b_eq, stateClasp_snd]; ring
  have hδ_eq' : stateDelta εL ε ν.length (shrinkState εL ε ν) =
      bullseyeStep (st.u - bullseyeOffset st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax)
        (st.v + bullseyeOffset st.c₀ st.d₀ st.u st.v (1 + εL) st.δMax)
        (shrinkState εL ε ν).c (shrinkState εL ε ν).d (min capν (ε ν.length / 2)) := by
    rw [stateDelta_eq, hν_fields.1, hν_fields.2.1, hν_fields.2.2.1, hν_fields.2.2.2.1,
      hν_fields.2.2.2.2]
  have hcap_vu' : capν ≤ (st.v - st.u) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
  rw [ha_eq, hb_eq, smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq, hδ_eq']
  exact ⟨hν_arc'.2.1, hν_arc'.2.2.1,
    hδLν.trans ((min_le_left _ _).trans (bullseyeCap_le_max _ _ _ _ _ _)),
    hδLν.trans ((min_le_left _ _).trans hcap_vu'),
    hδRν.trans ((min_le_left _ _).trans (bullseyeCap_le_max _ _ _ _ _ _)),
    hδRν.trans ((min_le_left _ _).trans hcap_vu')⟩

private lemma pause_maxLeftClaspStrict_eq {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) {μ p : List Bool} (bit : Bool)
    (hpp : (shrinkState εL ε μ).pausePrefix = p) :
    (smallDisplacementBingTree hεL hε_pos).maxLeftClaspStrict p (μ ++ [bit]) =
      if (shrinkState εL ε μ).isPauseStart then (stateClasp εL ε μ.length (shrinkState εL ε μ)).1
      else max (shrinkState εL ε μ).mAccL (stateClasp εL ε μ.length (shrinkState εL ε μ)).1 := by
  let T := smallDisplacementBingTree hεL hε_pos; let st := shrinkState εL ε μ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpre_p, hpause_iff, _, _, hanc, hreal⟩ :=
    (stateInv_and_step_bounds hεL hε_pos μ.length μ le_rfl).1
  have hp_pre : p <+: μ ++ [bit] := (hpp ▸ hpre_p).trans ⟨[bit], rfl⟩
  have hp_ne : p ≠ μ ++ [bit] := by
    intro heq; have hl := (hpp ▸ hpre_p).length_le; rw [heq, List.length_append] at hl; simp at hl
  rw [maxLeftClaspStrict_def]
  have hneIco := nonempty_ancestorsIco hp_pre hp_ne
  have hbdd := (finite_ancestorsIco p (μ ++ [bit])).image T.a |>.bddAbove
  apply le_antisymm
  · refine csSup_le (hneIco.image T.a) ?_
    rintro _ ⟨ν, hν, rfl⟩
    rw [ancestorsIco_snoc, mem_ancestorsIcc_iff] at hν; rw [smallDisplacementBingTree_a_eq]
    by_cases hνμ : ν = μ
    · subst hνμ
      by_cases hps_μ : (shrinkState εL ε ν).isPauseStart = true
      · rw [ite_eq_left hps_μ]
      · rw [ite_eq_right hps_μ]; exact le_max_right _ _
    · obtain ⟨_, _, haν, _⟩ := hanc ν (hpp.symm ▸ hν.1) hν.2 hνμ
      have hps_μ : st.isPauseStart = false := by
        by_contra htrue
        have hpm : st.pausePrefix = μ := hpause_iff.mp (Bool.eq_true_of_not_eq_false htrue)
        rw [hpm] at hpp; exact hνμ (prefix_antisymm hν.2 (hpp.symm ▸ hν.1))
      rw [ite_eq_right (by dsimp [st] at hps_μ; simp [hps_μ])]; exact haν.trans (le_max_left _ _)
  · by_cases hps_μ : (shrinkState εL ε μ).isPauseStart = true
    · rw [ite_eq_left hps_μ]
      refine le_csSup hbdd ⟨μ, ?_, smallDisplacementBingTree_a_eq hεL hε_pos μ⟩
      rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]; exact ⟨hpp ▸ hpre_p, List.prefix_rfl⟩
    · rw [ite_eq_right hps_μ]
      obtain ⟨⟨μa, hμa₁, hμa₂, _, hμa_eq⟩, _⟩ := hreal (Bool.eq_false_iff.mpr hps_μ)
      refine max_le (le_csSup hbdd ⟨μa, ?_, by rw [smallDisplacementBingTree_a_eq, hμa_eq]⟩)
        (le_csSup hbdd ⟨μ, ?_, smallDisplacementBingTree_a_eq hεL hε_pos μ⟩)
      · rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]; exact ⟨hpp ▸ hμa₁, hμa₂⟩
      · rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]; exact ⟨hpp ▸ hpre_p, List.prefix_rfl⟩

private lemma pause_minRightClaspStrict_eq {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) {μ p : List Bool} (bit : Bool)
    (hpp : (shrinkState εL ε μ).pausePrefix = p) :
    (smallDisplacementBingTree hεL hε_pos).minRightClaspStrict p (μ ++ [bit]) =
      if (shrinkState εL ε μ).isPauseStart then (stateClasp εL ε μ.length (shrinkState εL ε μ)).2
      else min (shrinkState εL ε μ).mAccR (stateClasp εL ε μ.length (shrinkState εL ε μ)).2 := by
  let T := smallDisplacementBingTree hεL hε_pos; let st := shrinkState εL ε μ
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpre_p, hpause_iff, _, _, hanc, hreal⟩ :=
    (stateInv_and_step_bounds hεL hε_pos μ.length μ le_rfl).1
  have hp_pre : p <+: μ ++ [bit] := (hpp ▸ hpre_p).trans ⟨[bit], rfl⟩
  have hp_ne : p ≠ μ ++ [bit] := by
    intro heq; have hl := (hpp ▸ hpre_p).length_le; rw [heq, List.length_append] at hl; simp at hl
  rw [minRightClaspStrict_def]
  have hneIco := nonempty_ancestorsIco hp_pre hp_ne
  have hbdd := (finite_ancestorsIco p (μ ++ [bit])).image T.b |>.bddBelow
  apply le_antisymm
  · by_cases hps_μ : (shrinkState εL ε μ).isPauseStart = true
    · rw [ite_eq_left hps_μ]
      refine csInf_le hbdd ⟨μ, ?_, smallDisplacementBingTree_b_eq hεL hε_pos μ⟩
      rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]; exact ⟨hpp ▸ hpre_p, List.prefix_rfl⟩
    · rw [ite_eq_right hps_μ]
      obtain ⟨_, ⟨μb, hμb₁, hμb₂, _, hμb_eq⟩⟩ := hreal (Bool.eq_false_iff.mpr hps_μ)
      refine le_min (csInf_le hbdd ⟨μb, ?_, by rw [smallDisplacementBingTree_b_eq, hμb_eq]⟩)
        (csInf_le hbdd ⟨μ, ?_, smallDisplacementBingTree_b_eq hεL hε_pos μ⟩)
      · rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]; exact ⟨hpp ▸ hμb₁, hμb₂⟩
      · rw [ancestorsIco_snoc, mem_ancestorsIcc_iff]; exact ⟨hpp ▸ hpre_p, List.prefix_rfl⟩
  · refine le_csInf (hneIco.image T.b) ?_
    rintro _ ⟨ν, hν, rfl⟩
    rw [ancestorsIco_snoc, mem_ancestorsIcc_iff] at hν; rw [smallDisplacementBingTree_b_eq]
    by_cases hνμ : ν = μ
    · subst hνμ
      by_cases hps_μ : (shrinkState εL ε ν).isPauseStart = true
      · rw [ite_eq_left hps_μ]
      · rw [ite_eq_right hps_μ]; exact min_le_right _ _
    · obtain ⟨_, _, _, hbν, _⟩ := hanc ν (hpp.symm ▸ hν.1) hν.2 hνμ
      have hps_μ : st.isPauseStart = false := by
        by_contra htrue
        have hpm : st.pausePrefix = μ := hpause_iff.mp (Bool.eq_true_of_not_eq_false htrue)
        rw [hpm] at hpp; exact hνμ (prefix_antisymm hν.2 (hpp.symm ▸ hν.1))
      rw [ite_eq_right (by dsimp [st] at hps_μ; simp [hps_μ])]; exact (min_le_left _ _).trans hbν

private lemma smallDisplacementBingTree_pause_invariant
    {εL : ℝ} (hεL : 0 < εL) {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) :
    ∀ n : ℕ, ∀ τ : List Bool, τ.length ≤ n →
      (shrinkState εL ε τ).isPauseStart = true →
        WiggleBound (smallDisplacementBingTree hεL hε_pos) τ
          (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).η₀ (shrinkState εL ε τ).mode ∧
        (∀ m : ℕ, m ≤ (shrinkState εL ε τ).phase →
          Metric.diam (Set.range ((smallDisplacementBingTree hεL hε_pos).f τ)) ≤
            4 * (1 / 2 : ℝ) ^ m) := by
  let T := smallDisplacementBingTree hεL hε_pos
  intro n
  induction n with
  | zero =>
      intro τ hlen _
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      rw [shrinkState_nil]
      refine ⟨?_, fun m hm ↦ ?_⟩
      · rw [initShrinkState_t₀, initShrinkState_η₀, initShrinkState_mode, wiggleBound_false_iff]
        have himg : T.imageSet [] (Set.Icc 1 (T.d [])) = Set.Icc (1 : ℝ) 1 := by
          ext y; simp only [mem_imageSet_iff, Set.mem_Icc]; constructor
          · rintro ⟨x, hx, rfl⟩
            have hx_hi : (x : ℝ) ≤ 1 := T.d_nil ▸ x.2.2
            rw [T.f_nil]; exact ⟨hx.1, hx_hi⟩
          · intro hy; obtain rfl : y = 1 := le_antisymm hy.2 hy.1
            have h1_mem : (1 : ℝ) ∈ Set.Icc (T.c []) (T.d []) :=
              ⟨by rw [T.c_nil]; norm_num, by rw [T.d_nil]⟩
            exact ⟨⟨1, h1_mem⟩, ⟨le_rfl, h1_mem.2⟩, T.f_nil _⟩
        rw [himg, Real.volume_real_Icc]; norm_num
      · obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
        have hdiam : Metric.diam (Set.range (T.f [])) ≤ 1 := by
          refine Metric.diam_le_of_forall_dist_le zero_le_one ?_
          rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
          rw [Subtype.dist_eq, Real.dist_eq, abs_le]
          exact ⟨by linarith [(T.f [] x).2.1, (T.f [] y).2.2],
            by linarith [(T.f [] x).2.2, (T.f [] y).2.1]⟩
        linarith
  | succ n ih =>
      intro τ hlen hps
      cases τ using List.reverseRecOn with
      | nil => exact ih [] (Nat.zero_le _) hps
      | append_singleton μ bit =>
          have hμlen : μ.length ≤ n := by
            rw [List.length_append, List.length_singleton] at hlen; omega
          let st := shrinkState εL ε μ
          obtain ⟨_, _, _, _, _, _, hδMax, hδ_eq, hε_eq, hη₀_nn, hη₀_lt,
            hmode, hu_eq, hv_eq, _, hpre_p, hpause_iff_μ, hpause_eq, _, hanc, _⟩ :=
            (stateInv_and_step_bounds hεL hε_pos μ.length μ le_rfl).1
          have hstay : ¬ stepStay εL ε μ.length st bit := by
            intro hstay_true; have hps_f := hps
            rw [stepShrinkState_stay hstay_true] at hps_f; exact Bool.noConfusion hps_f
          let p := st.pausePrefix
          have hp_len : p.length ≤ n := hpre_p.length_le.trans hμlen
          have hp_inv := (stateInv_and_step_bounds hεL hε_pos p.length p le_rfl).1
          have hp_ps : (shrinkState εL ε p).isPauseStart = true := by
            by_cases hpm : p = μ
            · have hpm' : (shrinkState εL ε μ).pausePrefix = μ := hpm
              have hμ_ps := hpause_iff_μ.mpr hpm'
              change (shrinkState εL ε st.pausePrefix).isPauseStart = true
              rwa [hpm']
            · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hpp_p⟩ :=
                hanc p List.prefix_rfl hpre_p hpm
              exact hp_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mpr hpp_p
          obtain ⟨hwig_p, hdiam_p⟩ := ih p hp_len hp_ps
          have hp_pre : p <+: μ ++ [bit] := hpre_p.trans ⟨[bit], rfl⟩
          have hp_ne : p ≠ μ ++ [bit] := by
            intro heq
            have hl : st.pausePrefix.length ≤ μ.length := hpre_p.length_le
            change p.length ≤ μ.length at hl
            rw [heq, List.length_append] at hl
            simp at hl
          have hp_fields : (shrinkState εL ε p).c = st.c₀ ∧ (shrinkState εL ε p).d = st.d₀ ∧
              (shrinkState εL ε p).t₀ = st.t₀ ∧ (shrinkState εL ε p).η₀ = st.η₀ ∧
              (shrinkState εL ε p).mode = st.mode ∧ (shrinkState εL ε p).u = st.u ∧
              (shrinkState εL ε p).v = st.v ∧ (shrinkState εL ε p).phase = st.phase := by
            by_cases hpm : p = μ
            · obtain ⟨hc_eq, hd_eq⟩ := hpause_eq hpm
              rw [congrArg (shrinkState εL ε) hpm]
              exact ⟨hc_eq, hd_eq, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · obtain ⟨_, _, _, _, hc₀p, hd₀p, hup, hvp, _, ht₀p, _, hηp, hmp, hpp, hppp⟩ :=
                hanc p List.prefix_rfl hpre_p hpm
              have hp_eq := hp_inv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hppp
              exact ⟨hp_eq.1.trans hc₀p, hp_eq.2.trans hd₀p, ht₀p, hηp, hmp, hup, hvp, hpp⟩
          have hu_p : st.u = middleThirdLeft (T.c p) (T.d p) st.t₀ st.mode := by
            rw [smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
              hp_fields.1, hp_fields.2.1, ← hu_eq]
          have hv_p : st.v = middleThirdRight (T.c p) (T.d p) st.t₀ st.mode := by
            rw [smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
              hp_fields.1, hp_fields.2.1, ← hv_eq]
          have hmode_T : ModeBounds (T.c p) (T.d p) st.t₀ st.mode := by
            rw [smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
              hp_fields.1, hp_fields.2.1]; exact hmode
          have hwig_T : WiggleBound T p st.t₀ st.η₀ st.mode := by
            rw [hp_fields.2.2.1, hp_fields.2.2.2.1, hp_fields.2.2.2.2.1] at hwig_p; exact hwig_p
          have hexit_T : ¬ (T.c (μ ++ [bit]) ≤ middleThirdLeft (T.c p) (T.d p) st.t₀ st.mode ∧
              middleThirdRight (T.c p) (T.d p) st.t₀ st.mode ≤ T.d (μ ++ [bit])) := by
            rw [← hu_p, ← hv_p, smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
              shrinkState_snoc_c_raw, shrinkState_snoc_d_raw]; exact hstay
          obtain ⟨hmode_raw, hwig_raw, _, _, hη_le⟩ := bullseye_exit_wiggle_le T hp_pre hp_ne
            hmode_T hwig_T hη₀_nn hδMax (pause_ancestors_bullseye hεL hε_pos bit rfl hu_p hv_p)
            hexit_T
          let c' := (shrinkState εL ε (μ ++ [bit])).c; let d' := (shrinkState εL ε (μ ++ [bit])).d
          have hTc_p : T.c p = st.c₀ := by rw [smallDisplacementBingTree_c_eq]; exact hp_fields.1
          have hTd_p : T.d p = st.d₀ := by rw [smallDisplacementBingTree_d_eq]; exact hp_fields.2.1
          have hTc' : T.c (μ ++ [bit]) = c' := smallDisplacementBingTree_c_eq hεL hε_pos _
          have hTd' : T.d (μ ++ [bit]) = d' := smallDisplacementBingTree_d_eq hεL hε_pos _
          rw [hTc_p, hTd_p, hTc', hTd', ← hu_eq, ← hv_eq,
            pause_maxLeftClaspStrict_eq hεL hε_pos bit rfl,
            pause_minRightClaspStrict_eq hεL hε_pos bit rfl] at hmode_raw hwig_raw
          let modeRaw := rawPostExitMode st.mode st.u st.v c' d'
          let tRaw := rawPostExitSplit st.mode st.u st.v c' d'
            (if st.isPauseStart then (stateClasp εL ε μ.length st).1
              else max st.mAccL (stateClasp εL ε μ.length st).1)
            (if st.isPauseStart then (stateClasp εL ε μ.length st).2
              else min st.mAccR (stateClasp εL ε μ.length st).2) st.t₀
          let ηRaw := rawPostExitWiggle st.mode st.u st.v c' d' st.η₀ st.δMax
          have hdiam_exit : Metric.diam (Set.range (T.f (μ ++ [bit]))) ≤
              retraceWidth c' d' tRaw modeRaw + ηRaw := by
            have hmode_T' : ModeBounds (T.c (μ ++ [bit])) (T.d (μ ++ [bit])) tRaw modeRaw := by
              rw [hTc', hTd']; exact hmode_raw
            have hwig_T' : WiggleBound T (μ ++ [bit]) tRaw ηRaw modeRaw := by
              change WiggleBound T (μ ++ [bit]) tRaw ηRaw modeRaw at hwig_raw
              exact hwig_raw
            simpa [hTc', hTd'] using
              diam_range_le_retrace_add_wiggle T (μ ++ [bit]) hmode_T' hwig_T'
          have hc'_raw := shrinkState_snoc_c_raw εL ε μ bit
          have hd'_raw := shrinkState_snoc_d_raw εL ε μ bit
          by_cases hphase : exitRetraceLt εL ε μ.length st bit
          · obtain ⟨_, _, _, _, _, _, _, ht₀_eq, _, hη₀_eq, hmd_eq, _, hph_eq, _⟩ :=
              stepShrinkState_exit_lt_fields hstay hphase
            refine ⟨?_, fun m hm ↦ ?_⟩
            · rw [ht₀_eq, hη₀_eq, hmd_eq, wiggleBound_false_iff, ← hd'_raw,
                ← smallDisplacementBingTree_d_eq hεL hε_pos (μ ++ [bit])]
              simpa using T.volume_real_imageSet_Icc_le (μ ++ [bit])
                (T.d (μ ++ [bit])) (T.d (μ ++ [bit]))
            · rw [hph_eq] at hm
              by_cases hle : m ≤ (shrinkState εL ε μ).phase
              · exact (T.diam_range_mono hp_pre).trans (hdiam_p m (hp_fields.2.2.2.2.2.2.2 ▸ hle))
              · have hm_eq : m = (shrinkState εL ε μ).phase + 1 := by
                  change m ≤ (shrinkState εL ε μ).phase + 1 at hm
                  omega
                subst hm_eq
                have hret_lt : retraceWidth c' d' tRaw modeRaw < st.εCur := by
                  dsimp only [c', d', tRaw, modeRaw]
                  rw [hc'_raw, hd'_raw, stateClasp_fst, stateClasp_snd]
                  exact (exitRetraceLt_iff εL ε μ.length st bit).mp hphase
                have hη_lt' : ηRaw < st.εCur := by
                  dsimp only [ηRaw]
                  rw [← hu_p, ← hv_p, hTc', hTd'] at hη_le
                  linarith
                have hpow : (2 : ℝ) * (1 / 2 : ℝ) ^ st.phase =
                    4 * (1 / 2 : ℝ) ^ (st.phase + 1) := by rw [pow_succ]; ring
                linarith [hdiam_exit, hε_eq]
          · obtain ⟨_, _, _, _, _, _, _, ht₀_eq, _, hη₀_eq, hmd_eq, _, hph_eq, _⟩ :=
              stepShrinkState_exit_ge_fields hstay hphase
            refine ⟨?_, fun m hm ↦ ?_⟩
            · rw [ht₀_eq, hη₀_eq, hmd_eq, ← hc'_raw, ← hd'_raw]; exact hwig_raw
            · rw [hph_eq, ← hp_fields.2.2.2.2.2.2.2] at hm
              exact (T.diam_range_mono hp_pre).trans (hdiam_p m hm)

private lemma shrinkState_same_pause_of_stay {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    {τ : List Bool} (hps : (shrinkState εL ε τ).isPauseStart = true) :
    ∀ δ : List Bool,
      (∀ ν : List Bool, ν <+: δ → ν ≠ [] →
        (shrinkState εL ε (τ ++ ν)).isPauseStart = false) →
      let stτ := shrinkState εL ε τ; let stδ := shrinkState εL ε (τ ++ δ)
      let x₀ := stτ.u - bullseyeOffset stτ.c₀ stτ.d₀ stτ.u stτ.v (1 + εL) stτ.δMax
      let y₀ := stτ.v + bullseyeOffset stτ.c₀ stτ.d₀ stτ.u stτ.v (1 + εL) stτ.δMax
      let cap := bullseyeCap stτ.c₀ stτ.d₀ stτ.u stτ.v (1 + εL) stτ.δMax
      let r₀ := Real.sqrt ((stτ.c₀ - x₀) ^ 2 + (stτ.d₀ - y₀) ^ 2)
      let seq := fun k ↦ min cap (ε (τ.length + k) / 2)
      stδ.c₀ = stτ.c₀ ∧ stδ.d₀ = stτ.d₀ ∧ stδ.u = stτ.u ∧ stδ.v = stτ.v ∧
        stδ.δMax = stτ.δMax ∧ stδ.phase = stτ.phase ∧ stδ.εCur = stτ.εCur ∧
        stδ.t₀ = stτ.t₀ ∧ stδ.η₀ = stτ.η₀ ∧ stδ.mode = stτ.mode ∧ stδ.pausePrefix = τ ∧
        (stδ.c - x₀) ^ 2 + (stδ.d - y₀) ^ 2 = (pythagoreanRadius r₀ seq δ.length) ^ 2 := by
  intro δ hstay
  induction δ using List.reverseRecOn with
  | nil =>
      rw [List.append_nil]
      have hinvτ := (stateInv_and_step_bounds hεL hε_pos τ.length τ le_rfl).1
      have hpp := hinvτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.mp hps
      have hp_eq := hinvτ.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hpp
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hpp, ?_⟩
      rw [hp_eq.1, hp_eq.2]; simp only [List.length_nil, pythagoreanRadius_zero]
      exact (Real.sq_sqrt (by positivity)).symm
  | append_singleton μ bit ih =>
      obtain ⟨hc₀, hd₀, hu, hv, hδM, hph, hεC, ht₀, hη₀, hmd, hpp, hrad⟩ :=
        ih fun ν hν hne ↦ hstay ν (hν.trans ⟨[bit], rfl⟩) hne
      have hps_next : (shrinkState εL ε (τ ++ (μ ++ [bit]))).isPauseStart = false :=
        hstay (μ ++ [bit]) List.prefix_rfl (by simp)
      rw [← List.append_assoc] at hps_next ⊢
      obtain ⟨_, _, hc₀u, huv, hvd₀, hlen₀, hδMax_pos, _, _, _, _, _, _, _, harc, _⟩ :=
        (stateInv_and_step_bounds hεL hε_pos (τ ++ μ).length (τ ++ μ) le_rfl).1
      rw [hc₀] at harc hc₀u hlen₀; rw [hd₀] at harc hvd₀ hlen₀
      rw [hu] at harc hc₀u huv; rw [hv] at harc huv hvd₀; rw [hδM] at harc hδMax_pos
      by_cases hstay_step : stepStay εL ε (τ ++ μ).length (shrinkState εL ε (τ ++ μ)) bit
      · rw [stepShrinkState_stay hstay_step] at hps_next ⊢
        have hstep_pos : 0 < min (bullseyeCap _ _ _ _ (1 + εL) _) (ε (τ ++ μ).length / 2) :=
          lt_min (bullseyeCap_pos huv hlen₀ hδMax_pos) (half_pos (hε_pos _))
        have hprops := bullseyeStep_properties hc₀u huv hvd₀ hlen₀ hδMax_pos harc hstep_pos
          (min_le_left _ _)
        refine ⟨hc₀, hd₀, hu, hv, hδM, hph, hεC, ht₀, hη₀, hmd, hpp, ?_⟩
        simp only [List.length_append, List.length_singleton] at hprops ⊢
        rw [pythagoreanRadius_sq_succ, ← hrad]
        rw [stateDelta_eq, hc₀, hd₀, hu, hv, hδM]
        cases bit with
        | false => exact hprops.2.2.2.1
        | true => exact hprops.2.2.2.2.1
      · by_cases hlt : exitRetraceLt εL ε (τ ++ μ).length (shrinkState εL ε (τ ++ μ)) bit
        · have hps_t := (stepShrinkState_exit_lt_fields hstay_step hlt).2.2.2.2.2.2.2.2.2.2.2.1
          rw [hps_t] at hps_next; exact Bool.noConfusion hps_next
        · have hps_t := (stepShrinkState_exit_ge_fields hstay_step hlt).2.2.2.2.2.2.2.2.2.2.2.1
          rw [hps_t] at hps_next; exact Bool.noConfusion hps_next

private lemma shrinkState_next_pause_cut {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    {τ : List Bool} (hps : (shrinkState εL ε τ).isPauseStart = true) :
    ∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length →
      ∃ γ : List Bool, ∃ bit : Bool,
        γ ++ [bit] <+: δ ∧ (γ ++ [bit]).length ≤ K ∧
        (shrinkState εL ε (τ ++ (γ ++ [bit]))).isPauseStart = true ∧
        ((shrinkState εL ε (τ ++ (γ ++ [bit]))).phase ≥ (shrinkState εL ε τ).phase + 1 ∨
          ((shrinkState εL ε (τ ++ (γ ++ [bit]))).phase = (shrinkState εL ε τ).phase ∧
            (shrinkState εL ε (τ ++ (γ ++ [bit]))).εCur = (shrinkState εL ε τ).εCur ∧
            (shrinkState εL ε τ).εCur ≤
              retraceWidth (shrinkState εL ε (τ ++ (γ ++ [bit]))).c
                (shrinkState εL ε (τ ++ (γ ++ [bit]))).d
                (shrinkState εL ε (τ ++ (γ ++ [bit]))).t₀
                (shrinkState εL ε (τ ++ (γ ++ [bit]))).mode ∧
            retraceWidth (shrinkState εL ε (τ ++ (γ ++ [bit]))).c
              (shrinkState εL ε (τ ++ (γ ++ [bit]))).d
              (shrinkState εL ε (τ ++ (γ ++ [bit]))).t₀
              (shrinkState εL ε (τ ++ (γ ++ [bit]))).mode <
              (2 / 3) * retraceWidth (shrinkState εL ε τ).c
                (shrinkState εL ε τ).d (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode)) := by
  let stτ := shrinkState εL ε τ
  obtain ⟨_, _, hc₀u, huv, hvd₀, hlen₀, hδMax, _, _, _, _, _, _, _, _, _,
    hpause_iff, hpause_eq, _, _⟩ := (stateInv_and_step_bounds hεL hε_pos τ.length τ le_rfl).1
  obtain ⟨_, K, hK⟩ := exists_bullseye_exit_depth hc₀u huv hvd₀ hlen₀ hδMax hε_pos hε_div τ.length
  refine ⟨K, fun δ hδlen ↦ ?_⟩
  let δ₀ := δ.take K
  have hδ₀_len : δ₀.length = K := List.length_take_of_le hδlen
  have hδ₀_pre : δ₀ <+: δ := List.take_prefix K δ
  let P : List Bool → Bool := fun ν ↦
    if ν = [] then true else !(shrinkState εL ε (τ ++ ν)).isPauseStart
  have hex_false : ∃ ν : List Bool, ν <+: δ₀ ∧ P ν = false := by
    by_contra hnone; push Not at hnone
    have hstay_all : ∀ ν : List Bool, ν <+: δ₀ → ν ≠ [] →
        (shrinkState εL ε (τ ++ ν)).isPauseStart = false := by
      intro ν hν hne; have hPt := Bool.eq_true_of_not_eq_false (hnone ν hν)
      dsimp only [P] at hPt; rw [ite_eq_right hne] at hPt; simpa using hPt
    obtain ⟨hc₀, hd₀, hu, hv, hδM, _, _, _, _, _, _, hrad⟩ :=
      shrinkState_same_pause_of_stay hεL hε_pos hps δ₀ hstay_all
    have harc_δ₀ := (stateInv_and_step_bounds hεL hε_pos (τ ++ δ₀).length (τ ++ δ₀)
      le_rfl).1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hc₀, hd₀, hu, hv, hδM] at harc_δ₀; rw [hδ₀_len] at hrad; exact hK _ _ hrad harc_δ₀
  obtain ⟨ν₁, hν₁_pre, hν₁_false⟩ := hex_false
  obtain ⟨γ, bit, hγ_pre, hγb_false, hγ_all⟩ :=
    exists_first_false_prefix (rfl : P [] = true) ν₁ hν₁_false
  have hγb_len : (γ ++ [bit]).length ≤ K := (hγ_pre.trans hν₁_pre).length_le.trans hδ₀_len.le
  have hγb_ps : (shrinkState εL ε (τ ++ (γ ++ [bit]))).isPauseStart = true := by
    dsimp only [P] at hγb_false; rw [ite_eq_right (by simp : γ ++ [bit] ≠ [])] at hγb_false
    simpa using hγb_false
  have hγ_stay : ∀ ν : List Bool, ν <+: γ → ν ≠ [] →
      (shrinkState εL ε (τ ++ ν)).isPauseStart = false := by
    intro ν hν hne; have hPt := hγ_all ν hν
    dsimp only [P] at hPt; rw [ite_eq_right hne] at hPt; simpa using hPt
  obtain ⟨hc₀, hd₀, hu, hv, hδM, hph, hεC, ht₀, hη₀, hmd, hpp, _⟩ :=
    shrinkState_same_pause_of_stay hεL hε_pos hps γ hγ_stay
  let T := smallDisplacementBingTree hεL hε_pos; let μ := τ ++ γ; let st := shrinkState εL ε μ
  have hps_next : (shrinkState εL ε (μ ++ [bit])).isPauseStart = true := by
    simpa [μ, List.append_assoc] using hγb_ps
  obtain ⟨_, _, _, _, _, _, _, _, _, hη₀_nn, _, hmode_μ, hu_μ, hv_μ, _, _, _, _, _, _⟩ :=
    (stateInv_and_step_bounds hεL hε_pos μ.length μ le_rfl).1
  have hstay_false : ¬ stepStay εL ε μ.length st bit := by
    intro hstay_true; have hps_f := hps_next
    rw [stepShrinkState_stay hstay_true] at hps_f; exact Bool.noConfusion hps_f
  have hτ_pre_next : τ <+: μ ++ [bit] := ⟨γ ++ [bit], by simp [μ, List.append_assoc]⟩
  have hτ_ne_next : τ ≠ μ ++ [bit] := by
    intro heq; have hl := congrArg List.length heq; simp [μ] at hl
  have hτ_eq := hpause_eq (hpause_iff.mp hps)
  have huτ : st.u = middleThirdLeft (T.c τ) (T.d τ) st.t₀ st.mode := by
    rw [smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
      hτ_eq.1, hτ_eq.2, ← hc₀, ← hd₀, ← hu_μ]
  have hvτ : st.v = middleThirdRight (T.c τ) (T.d τ) st.t₀ st.mode := by
    rw [smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
      hτ_eq.1, hτ_eq.2, ← hc₀, ← hd₀, ← hv_μ]
  have hmode_T : ModeBounds (T.c τ) (T.d τ) st.t₀ st.mode := by
    rw [smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
      hτ_eq.1, hτ_eq.2, ← hc₀, ← hd₀]; exact hmode_μ
  have hwig_T : WiggleBound T τ st.t₀ st.η₀ st.mode := by
    have hinv_wig := (smallDisplacementBingTree_pause_invariant hεL hε_pos τ.length τ le_rfl hps).1
    rwa [ht₀, hη₀, hmd]
  have hexit_T : ¬ (T.c (μ ++ [bit]) ≤ middleThirdLeft (T.c τ) (T.d τ) st.t₀ st.mode ∧
      middleThirdRight (T.c τ) (T.d τ) st.t₀ st.mode ≤ T.d (μ ++ [bit])) := by
    rw [← huτ, ← hvτ, smallDisplacementBingTree_c_eq, smallDisplacementBingTree_d_eq,
      shrinkState_snoc_c_raw, shrinkState_snoc_d_raw]; exact hstay_false
  obtain ⟨_, _, hret_raw, _, _⟩ := bullseye_exit_wiggle_le T hτ_pre_next hτ_ne_next hmode_T hwig_T
    (hη₀ ▸ hη₀_nn) (hδM ▸ hδMax) (pause_ancestors_bullseye hεL hε_pos bit hpp huτ hvτ) hexit_T
  let c' := (shrinkState εL ε (μ ++ [bit])).c; let d' := (shrinkState εL ε (μ ++ [bit])).d
  have hTc_τ : T.c τ = stτ.c := smallDisplacementBingTree_c_eq hεL hε_pos τ
  have hTd_τ : T.d τ = stτ.d := smallDisplacementBingTree_d_eq hεL hε_pos τ
  have hTc' : T.c (μ ++ [bit]) = c' := smallDisplacementBingTree_c_eq hεL hε_pos _
  have hTd' : T.d (μ ++ [bit]) = d' := smallDisplacementBingTree_d_eq hεL hε_pos _
  rw [← huτ, ← hvτ, hTc_τ, hTd_τ, hTc', hTd',
    pause_maxLeftClaspStrict_eq hεL hε_pos bit hpp,
    pause_minRightClaspStrict_eq hεL hε_pos bit hpp] at hret_raw
  let modeRaw := rawPostExitMode st.mode st.u st.v c' d'
  let tRaw := rawPostExitSplit st.mode st.u st.v c' d'
    (if st.isPauseStart then (stateClasp εL ε μ.length st).1
      else max st.mAccL (stateClasp εL ε μ.length st).1)
    (if st.isPauseStart then (stateClasp εL ε μ.length st).2
      else min st.mAccR (stateClasp εL ε μ.length st).2) st.t₀
  have hc'_raw := shrinkState_snoc_c_raw εL ε μ bit
  have hd'_raw := shrinkState_snoc_d_raw εL ε μ bit
  refine ⟨γ, bit, hγ_pre.trans (hν₁_pre.trans hδ₀_pre), hγb_len, hγb_ps, ?_⟩
  rw [← List.append_assoc]
  by_cases hphase : exitRetraceLt εL ε μ.length st bit
  · left
    have hph_eq := (stepShrinkState_exit_lt_fields hstay_false hphase).2.2.2.2.2.2.2.2.2.2.2.2.1
    change (shrinkState εL ε (μ ++ [bit])).phase = st.phase + 1 at hph_eq
    change (shrinkState εL ε (μ ++ [bit])).phase ≥ stτ.phase + 1
    rw [hph_eq, hph]
  · right
    obtain ⟨_, _, _, _, _, _, _, ht₀_eq', hε_eq', _, hmd_eq', _, hph_eq, _⟩ :=
      stepShrinkState_exit_ge_fields hstay_false hphase
    refine ⟨hph_eq.trans hph, hε_eq'.trans hεC, ?_, ?_⟩
    · rw [ht₀_eq', hmd_eq', ← hεC, ← hc'_raw, ← hd'_raw]
      have hge : ¬ (retraceWidth c' d' tRaw modeRaw < st.εCur) := by
        dsimp only [c', d', tRaw, modeRaw]
        rw [hc'_raw, hd'_raw, stateClasp_fst, stateClasp_snd]
        exact mt (exitRetraceLt_iff εL ε μ.length st bit).mpr hphase
      exact not_lt.mp hge
    · rw [ht₀_eq', hmd_eq', ← hc'_raw, ← hd'_raw]
      have ht₀_eq : stτ.t₀ = st.t₀ := ht₀.symm
      have hmd_eq : stτ.mode = st.mode := hmd.symm
      rw [ht₀_eq, hmd_eq]; exact hret_raw

private lemma shrinkState_phase_cut_aux {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2)) :
    ∀ N : ℕ, ∀ τ : List Bool, (shrinkState εL ε τ).isPauseStart = true →
      (2 / 3 : ℝ) ^ (N + 1) * retraceWidth (shrinkState εL ε τ).c
        (shrinkState εL ε τ).d (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode <
        (shrinkState εL ε τ).εCur →
      ∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length →
        ∃ τ' : List Bool, τ <+: τ' ∧ τ' <+: τ ++ δ ∧
          (shrinkState εL ε τ').isPauseStart = true ∧
          (shrinkState εL ε τ').phase ≥ (shrinkState εL ε τ).phase + 1 := by
  intro N
  induction N with
  | zero =>
      intro τ hps hret
      simp only [zero_add, pow_one] at hret
      obtain ⟨K, hK⟩ := shrinkState_next_pause_cut hεL hε_pos hε_div hps
      refine ⟨K, fun δ hδ ↦ ?_⟩
      obtain ⟨γ, bit, hpre, _, hps', hcase⟩ := hK δ hδ
      rcases hcase with hge | ⟨-, -, hge_cur, hlt⟩
      · exact ⟨τ ++ (γ ++ [bit]), ⟨γ ++ [bit], rfl⟩, prefix_append_left hpre, hps', hge⟩
      · exfalso; exact absurd (hlt.trans hret) (not_lt.mpr hge_cur)
  | succ N ih =>
      intro τ hps hret
      obtain ⟨K₀, hK₀⟩ := shrinkState_next_pause_cut hεL hε_pos hε_div hps
      classical
      let S₀ : Finset (List Bool) :=
        ((finite_length_le K₀).image (fun ν ↦ τ ++ ν)).toFinset
      let K_of : List Bool → ℕ := fun σ ↦
        if h : (shrinkState εL ε σ).isPauseStart = true ∧
            (shrinkState εL ε σ).phase = (shrinkState εL ε τ).phase ∧
            (2 / 3 : ℝ) ^ (N + 1) * retraceWidth (shrinkState εL ε σ).c
              (shrinkState εL ε σ).d (shrinkState εL ε σ).t₀ (shrinkState εL ε σ).mode <
              (shrinkState εL ε σ).εCur then
          Classical.choose (ih σ h.1 h.2.2)
        else 0
      refine ⟨K₀ + S₀.sup K_of, fun δ hδlen ↦ ?_⟩
      obtain ⟨γ, bit, hpre, hlen_γb, hps', hcase⟩ := hK₀ δ (by omega)
      rcases hcase with hge | ⟨hpeq, hε_eq, -, hlt⟩
      · exact ⟨τ ++ (γ ++ [bit]), ⟨γ ++ [bit], rfl⟩, prefix_append_left hpre, hps', hge⟩
      · let σ := τ ++ (γ ++ [bit])
        have hσ_mem : σ ∈ S₀ := by
          dsimp only [S₀]; rw [Set.Finite.mem_toFinset]; exact ⟨γ ++ [bit], hlen_γb, rfl⟩
        have hσ_ret : (2 / 3 : ℝ) ^ (N + 1) * retraceWidth (shrinkState εL ε σ).c
            (shrinkState εL ε σ).d (shrinkState εL ε σ).t₀ (shrinkState εL ε σ).mode <
            (shrinkState εL ε σ).εCur := by
          have hpow_pos : (0 : ℝ) < (2 / 3 : ℝ) ^ (N + 1) := by positivity
          have h1 := mul_lt_mul_of_pos_left hlt hpow_pos
          have h2 : (2 / 3 : ℝ) ^ (N + 1) * ((2 / 3 : ℝ) * retraceWidth (shrinkState εL ε τ).c
                (shrinkState εL ε τ).d (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode) =
              (2 / 3 : ℝ) ^ (N + 1 + 1) * retraceWidth (shrinkState εL ε τ).c
                (shrinkState εL ε τ).d (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode := by
            rw [pow_succ]; ring
          rw [hε_eq]; linarith
        have hcond : (shrinkState εL ε σ).isPauseStart = true ∧
            (shrinkState εL ε σ).phase = (shrinkState εL ε τ).phase ∧
            (2 / 3 : ℝ) ^ (N + 1) * retraceWidth (shrinkState εL ε σ).c
              (shrinkState εL ε σ).d (shrinkState εL ε σ).t₀ (shrinkState εL ε σ).mode <
              (shrinkState εL ε σ).εCur := ⟨hps', hpeq, hσ_ret⟩
        let δ₁ := δ.drop (γ ++ [bit]).length
        have hδ₁_len : K_of σ ≤ δ₁.length := by
          have hle_sup : K_of σ ≤ S₀.sup K_of := Finset.le_sup hσ_mem
          rw [List.length_drop]; omega
        have hspec := Classical.choose_spec (ih σ hcond.1 hcond.2.2)
        have hK_eq : K_of σ = Classical.choose (ih σ hcond.1 hcond.2.2) := by
          dsimp only [K_of]; rw [dite_eq_left hcond]
        obtain ⟨τ', hστ', hτ'δ, hps_τ', hph_τ'⟩ := hspec δ₁ (hK_eq ▸ hδ₁_len)
        have hprefix_eq : σ ++ δ₁ = τ ++ δ := by
          rcases hpre with ⟨s, hs⟩; dsimp only [σ, δ₁]; rw [← hs, List.drop_left, List.append_assoc]
        rw [hprefix_eq] at hτ'δ
        exact ⟨τ', List.IsPrefix.trans ⟨γ ++ [bit], rfl⟩ hστ', hτ'δ, hps_τ', by omega⟩

private lemma shrinkState_phase_step {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2))
    {τ : List Bool} (hps : (shrinkState εL ε τ).isPauseStart = true) :
    ∃ K : ℕ, ∀ δ : List Bool, K ≤ δ.length →
      ∃ τ' : List Bool, τ <+: τ' ∧ τ' <+: τ ++ δ ∧
        (shrinkState εL ε τ').isPauseStart = true ∧
        (shrinkState εL ε τ').phase ≥ (shrinkState εL ε τ).phase + 1 := by
  have hinvτ := (stateInv_and_step_bounds hεL hε_pos τ.length τ le_rfl).1
  obtain ⟨_, hlen, _, _, _, _, _, _, hε_eq, _, _, hmode, _, _, _, _, hpause_iff, hpause_eq, _⟩ :=
    hinvτ
  have hτ_eq := hpause_eq (hpause_iff.mp hps)
  have hret_bounds : 0 ≤ retraceWidth (shrinkState εL ε τ).c (shrinkState εL ε τ).d
      (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode ∧
      retraceWidth (shrinkState εL ε τ).c (shrinkState εL ε τ).d
        (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode ≤
        (shrinkState εL ε τ).d - (shrinkState εL ε τ).c := by
    cases hmd : (shrinkState εL ε τ).mode with
    | false =>
        rw [hmd, modeBounds_false_iff, ← hτ_eq.1, ← hτ_eq.2] at hmode
        rw [retraceWidth_false]; exact ⟨by linarith, by linarith⟩
    | true =>
        rw [hmd, modeBounds_true_iff, ← hτ_eq.1, ← hτ_eq.2] at hmode
        rw [retraceWidth_true]; exact ⟨by linarith, by linarith⟩
  have hε_pos_cur : 0 < (shrinkState εL ε τ).εCur := by rw [hε_eq]; positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε_pos_cur (by linarith : (0 : ℝ) < 1 + εL))
    (by norm_num : (2 / 3 : ℝ) < 1)
  have hN' : (2 / 3 : ℝ) ^ (N + 1) * retraceWidth (shrinkState εL ε τ).c
      (shrinkState εL ε τ).d (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode <
      (shrinkState εL ε τ).εCur := by
    have hpow_le : (2 / 3 : ℝ) ^ (N + 1) ≤ (2 / 3 : ℝ) ^ N :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N)
    have hmul : (2 / 3 : ℝ) ^ (N + 1) * retraceWidth (shrinkState εL ε τ).c
        (shrinkState εL ε τ).d (shrinkState εL ε τ).t₀ (shrinkState εL ε τ).mode <
        (2 / 3 : ℝ) ^ N * (1 + εL) := by
      calc (2 / 3 : ℝ) ^ (N + 1) * _
          ≤ (2 / 3 : ℝ) ^ N * ((shrinkState εL ε τ).d - (shrinkState εL ε τ).c) :=
              mul_le_mul hpow_le hret_bounds.2 hret_bounds.1 (by positivity)
        _ < (2 / 3 : ℝ) ^ N * (1 + εL) := mul_lt_mul_of_pos_left hlen (by positivity)
    exact hmul.trans ((lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + εL)).mp hN)
  exact shrinkState_phase_cut_aux hεL hε_pos hε_div N τ hps hN'

private lemma shrinkState_reach_phase {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i) (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2)) :
    ∀ m : ℕ, ∃ K : ℕ, ∀ σ : List Bool, K ≤ σ.length →
      ∃ τ : List Bool, τ <+: σ ∧ (shrinkState εL ε τ).isPauseStart = true ∧
        m ≤ (shrinkState εL ε τ).phase := by
  intro m
  induction m with
  | zero => refine ⟨0, fun σ _ ↦ ⟨[], List.nil_prefix, by rw [shrinkState_nil]; rfl, Nat.zero_le _⟩⟩
  | succ m ih =>
      obtain ⟨K₀, hK₀⟩ := ih
      classical
      let S₀ : Finset (List Bool) := (finite_length_le K₀).toFinset
      let K_of : List Bool → ℕ := fun τ ↦
        if h : (shrinkState εL ε τ).isPauseStart = true then
          Classical.choose (shrinkState_phase_step hεL hε_pos hε_div h)
        else 0
      refine ⟨K₀ + S₀.sup K_of, fun σ hσlen ↦ ?_⟩
      let σ₀ := σ.take K₀
      have hσ₀_len : σ₀.length = K₀ := List.length_take_of_le (by omega)
      obtain ⟨τ, hτσ₀, hps_τ, hm_τ⟩ := hK₀ σ₀ hσ₀_len.ge
      have hτ_mem : τ ∈ S₀ := by
        dsimp only [S₀]; rw [Set.Finite.mem_toFinset]; exact hτσ₀.length_le.trans hσ₀_len.le
      let δ := σ.drop τ.length
      have hδ_len : K_of τ ≤ δ.length := by
        have hle_sup : K_of τ ≤ S₀.sup K_of := Finset.le_sup hτ_mem
        have hτ_le : τ.length ≤ K₀ := hτσ₀.length_le.trans hσ₀_len.le
        rw [List.length_drop]; omega
      have hspec := Classical.choose_spec (shrinkState_phase_step hεL hε_pos hε_div hps_τ)
      have hK_eq : K_of τ = Classical.choose (shrinkState_phase_step hεL hε_pos hε_div hps_τ) := by
        dsimp only [K_of]; rw [dite_eq_left hps_τ]
      have hτδ_eq : τ ++ δ = σ := by
        rcases hτσ₀.trans (List.take_prefix K₀ σ) with ⟨s, hs⟩
        dsimp only [δ]; rw [← hs, List.drop_left]
      obtain ⟨τ', -, hτ'δ, hps_τ', hph_τ'⟩ := hspec δ (hK_eq ▸ hδ_len)
      rw [hτδ_eq] at hτ'δ; exact ⟨τ', hτ'δ, hps_τ', by omega⟩

/-! ### Main Small-Displacement Shrinking Theorems -/

/-- Whenever `∑ (ε i)²` diverges, `smallDisplacementBingTree hεL hε_pos` shrinks. -/
theorem smallDisplacementBingTree_shrinks
    {εL : ℝ} (hεL : 0 < εL) {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2)) :
    (smallDisplacementBingTree hεL hε_pos).Shrinks := by
  let T := smallDisplacementBingTree hεL hε_pos
  rw [shrinks_iff]
  intro εr hεr
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hεr (by norm_num : (0 : ℝ) < 4))
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hm4 : (4 : ℝ) * (1 / 2 : ℝ) ^ m < εr := (lt_div_iff₀' (by norm_num : (0 : ℝ) < 4)).mp hm
  obtain ⟨K, hK⟩ := shrinkState_reach_phase hεL hε_pos hε_div m
  refine ⟨K, fun σ hσlen ↦ ?_⟩
  obtain ⟨τ, hτσ, hps_τ, hm_τ⟩ := hK σ hσlen
  have hdiam_τ :=
    (smallDisplacementBingTree_pause_invariant hεL hε_pos τ.length τ le_rfl hps_τ).2 m hm_τ
  exact ((T.diam_range_mono hτσ).trans hdiam_τ).trans_lt hm4

/-- Main theorem: for any positive length tolerance `εL > 0` and any positive sequence `ε : ℕ → ℝ`
such that `∑ (ε i)²` diverges, there exists a shrinking `BingTree` whose domain intervals all have
length `< 1 + εL` and whose clasp displacements at string length `i` are `< ε i`. -/
theorem exists_shrinking_bingTree_of_not_summable_sq
    {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2)) :
    ∃ T : BingTree,
      T.Shrinks ∧
        (∀ σ : List Bool, |T.d σ - T.c σ| < 1 + εL) ∧
        (∀ σ : List Bool,
          |T.a σ - T.c σ| < ε σ.length ∧ |T.d σ - T.b σ| < ε σ.length) :=
  ⟨smallDisplacementBingTree hεL hε_pos,
    smallDisplacementBingTree_shrinks hεL hε_pos hε_div,
    smallDisplacementBingTree_domain_length_lt hεL hε_pos,
    smallDisplacementBingTree_clasp_displacement_lt hεL hε_pos⟩

/-- Partial-sum formulation of the main theorem: for any `εL > 0` and positive `ε : ℕ → ℝ` with
`∑_{i=1}^n (ε i)² → ∞`, there exists a shrinking `BingTree` with domain lengths `< 1 + εL` and
clasp displacements `< ε σ.length`. -/
theorem exists_shrinking_bingTree_of_tendsto_sum_sq_atTop
    {εL : ℝ} (hεL : 0 < εL)
    {ε : ℕ → ℝ} (hε_pos : ∀ i, 0 < ε i)
    (hε_div : Filter.Tendsto (fun n : ℕ ↦ ∑ i ∈ Finset.Icc 1 n, (ε i) ^ 2)
      Filter.atTop Filter.atTop) :
    ∃ T : BingTree,
      T.Shrinks ∧
        (∀ σ : List Bool, |T.d σ - T.c σ| < 1 + εL) ∧
        (∀ σ : List Bool,
          |T.a σ - T.c σ| < ε σ.length ∧ |T.d σ - T.b σ| < ε σ.length) := by
  have hnot : ¬ Summable (fun i ↦ (ε i) ^ 2) := by
    intro hsum
    have hbdd : ∀ n : ℕ, ∑ i ∈ Finset.Icc 1 n, (ε i) ^ 2 ≤ ∑' i, (ε i) ^ 2 := fun n ↦
      hsum.sum_le_tsum (Finset.Icc 1 n) fun i _ ↦ sq_nonneg (ε i)
    rcases (Filter.tendsto_atTop.mp hε_div) (∑' i, (ε i) ^ 2 + 1) |>
      Filter.eventually_atTop.mp with ⟨N, hN⟩
    linarith [hbdd N, hN N le_rfl]
  exact exists_shrinking_bingTree_of_not_summable_sq hεL hε_pos hnot

/-- Decaying-displacement corollary: for any positive length tolerance `εL` and displacement cap
`δ`, there exists a shrinking `BingTree` whose domain lengths are `< 1 + εL`, whose clasp
displacements are uniformly `< δ`, and whose clasp displacements decay to `0` as
`σ.length → ∞`. -/
theorem exists_shrinking_bingTree_with_decaying_displacements
    {εL δ : ℝ} (hεL : 0 < εL) (hδ : 0 < δ) :
    ∃ T : BingTree,
      T.Shrinks ∧
        (∀ σ : List Bool, |T.d σ - T.c σ| < 1 + εL) ∧
        (∀ σ : List Bool, |T.a σ - T.c σ| < δ ∧ |T.d σ - T.b σ| < δ) ∧
        Filter.Tendsto (fun σ : List Bool ↦ max |T.a σ - T.c σ| |T.d σ - T.b σ|)
          (Filter.comap List.length Filter.atTop) (nhds 0) := by
  let ε : ℕ → ℝ := fun i ↦ min (δ / 2) (1 / Real.sqrt ((i : ℝ) + 1))
  have hε_pos : ∀ i : ℕ, 0 < ε i := fun i ↦ lt_min (half_pos hδ) (by positivity)
  have hε_div : ¬ Summable (fun i ↦ (ε i) ^ 2) := by
    have hinv_pos : ∀ i : ℕ, 0 < 1 / Real.sqrt ((i : ℝ) + 1) := fun i ↦ by positivity
    have hdiv := not_summable_sq_min_shift hinv_pos not_summable_sq_inv_sqrt_succ.1
      (half_pos hδ) one_pos 0
    refine fun hsum ↦ hdiv (hsum.congr fun k ↦ ?_)
    simp [ε]
  obtain ⟨T, hShr, hLen, hClasp⟩ :=
    exists_shrinking_bingTree_of_not_summable_sq hεL hε_pos hε_div
  refine ⟨T, hShr, hLen, fun σ ↦ ?_, ?_⟩
  · obtain ⟨ha, hb⟩ := hClasp σ
    have hle : ε σ.length ≤ δ / 2 := min_le_left _ _
    exact ⟨lt_of_lt_of_le ha (hle.trans (half_lt_self hδ).le),
      lt_of_lt_of_le hb (hle.trans (half_lt_self hδ).le)⟩
  · rw [Metric.tendsto_nhds]
    intro r hr
    have ht : Filter.Tendsto (fun i : ℕ ↦ 1 / Real.sqrt ((i : ℝ) + 1)) Filter.atTop (nhds 0) :=
      not_summable_sq_inv_sqrt_succ.2
    have hev := (Metric.tendsto_nhds.mp ht) r hr
    rw [Filter.eventually_atTop] at hev
    rcases hev with ⟨N, hN⟩
    refine Filter.eventually_comap.mpr (Filter.eventually_atTop.mpr ⟨N, fun n hn σ hlen ↦ ?_⟩)
    rw [Real.dist_0_eq_abs]
    have hmax_nn : 0 ≤ max |T.a σ - T.c σ| |T.d σ - T.b σ| := le_max_of_le_left (abs_nonneg _)
    rw [abs_of_nonneg hmax_nn]
    obtain ⟨ha, hb⟩ := hClasp σ
    have hε_le : ε σ.length ≤ 1 / Real.sqrt ((σ.length : ℝ) + 1) := min_le_right _ _
    have hinv_lt : 1 / Real.sqrt ((σ.length : ℝ) + 1) < r := by
      have hd := hN σ.length (hlen ▸ hn)
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)] at hd
    exact max_lt ((lt_of_lt_of_le ha hε_le).trans hinv_lt)
      ((lt_of_lt_of_le hb hε_le).trans hinv_lt)

/-- Concrete intended-domain witness with length tolerance `1 / 10` and square-divergent
displacement budget `ε i = 1 / √(i + 1)`. -/
theorem small_displacement_shrink_inv_sqrt_witness :
    ∃ T : BingTree,
      T.Shrinks ∧
        (∀ σ : List Bool, |T.d σ - T.c σ| < 11 / 10) ∧
        (∀ σ : List Bool,
          |T.a σ - T.c σ| < 1 / Real.sqrt ((σ.length : ℝ) + 1) ∧
            |T.d σ - T.b σ| < 1 / Real.sqrt ((σ.length : ℝ) + 1)) := by
  let ε : ℕ → ℝ := fun i ↦ 1 / Real.sqrt ((i : ℝ) + 1)
  have hε_pos : ∀ i : ℕ, 0 < ε i := fun i ↦ by dsimp [ε]; positivity
  have hεL : (0 : ℝ) < 1 / 10 := by norm_num
  obtain ⟨T, hShr, hLen, hClasp⟩ :=
    exists_shrinking_bingTree_of_not_summable_sq hεL hε_pos not_summable_sq_inv_sqrt_succ.1
  exact ⟨T, hShr, fun σ ↦ by linarith [hLen σ], hClasp⟩

end BingTree

end Papers.arxiv_2209_07630

end
