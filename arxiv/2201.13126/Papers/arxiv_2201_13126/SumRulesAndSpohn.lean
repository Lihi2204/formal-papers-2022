module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsuo Kuniba, Grégoire Misguich, Vincent
   Pasquier, "Current correlations, Drude weights and large deviations in a box-ball system",
   arXiv:2201.13126, https://arxiv.org/abs/2201.13126, DOI:
   https://doi.org/10.1088/1751-8121/ac6d8c. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_13126.StationaryBurke
public import TauCeti.Probability.Distributions.Bernoulli.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Periodic Ring Invariance, Correlation Sum Rules, and Spohn's Inequality

Formalizes periodic-ring Bernoulli invariance, Appendix A discrete correlation sum rules,
infinite-line causal decorrelation, $n$-independence of generalized energy correlations when
$1 \in \{m, l, i, j\}$, and Spohn's inequality $D_{L,t} \le f_L$ from `arXiv:2201.13126`:

- `BoxBallSystem.reverseConfig`, `BoxBallSystem.bbsStep_reverse_involutive`,
  `BoxBallSystem.bbsStep_bijective`, `BoxBallSystem.measurePreserving_bbsStep`,
  `BoxBallSystem.bbsStep_one_comm_bbsStep`: periodic ring bijectivity and Bernoulli invariance.
- `BoxBallSystem.ringDensity`, `BoxBallSystem.ringCurrent`, `BoxBallSystem.periodic_abel_sumRule`,
  `BoxBallSystem.abelSumRule_tsum`, `BoxBallSystem.variance_transferred_eq_tsum_abs`,
  `BoxBallSystem.variance_transferred_eq_sum_cov_jn`, `BoxBallSystem.drudeSum_eq_tsum_sq`,
  `BoxBallSystem.cov_lineDensity_decorr_and_causal`: discrete Abel sum rules and $c_2$/$D$
  identities.
- `BoxBallSystem.finiteRingGenCorr`, `BoxBallSystem.finiteRingGenCorr_indep_of_one_mem`:
  $n$-independence of $\mathcal{C}^{m,l,n}_{i,j}$ when $1 \in \{m, l, i, j\}$.
- `BoxBallSystem.ringF`, `BoxBallSystem.ringD`, `BoxBallSystem.ringF_eq_sum_cov`,
  `BoxBallSystem.spohn_ineq`, `BoxBallSystem.ringD_eq_ringF_one`: Spohn inequality $f_L \ge D_{L,t}$
  and $l = 1$ equality $f_L = D_{L,t} = p(1 - p)$.

## Source correspondence

From `bbs_current_fluctuations.tex` (`arXiv:2201.13126`):
- Section 2.2.1:
  second cumulant sum rules and $j$--$n$ representations.
- Section 2.3 (, , line 494): Drude weight $x^2$-moment sum rule.
- Section 2.4 (lines 731--756): $n$-independence when $1 \in \{m, l, i, j\}$.
- Section 2.7 (, , Table 3, line 1139): Spohn inequality
  $f \ge D$ and $l = 1$ equality $f = D = p(1 - p)$.
- Appendix A: discrete continuity Abel sum rule.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_13126

namespace BoxBallSystem

open MeasureTheory ProbabilityTheory unitInterval
open scoped MeasureTheory ProbabilityTheory unitInterval ENNReal

/-! ### 3. Periodic Ring Invariance, Appendix A Sum Rules, and `c2`/`D` Identities -/

/-- Spatial reversal of a periodic configuration `s : PeriodicConfig L`. -/
def reverseConfig {L : ℕ} (s : PeriodicConfig L) : PeriodicConfig L :=
  fun i ↦ s ⟨L - 1 - i.val, by omega⟩

/-- Definitional equality for `BoxBallSystem.reverseConfig`. -/
lemma reverseConfig_def {L : ℕ} (s : PeriodicConfig L) (i : Fin L) :
    reverseConfig s i = s ⟨L - 1 - i.val, by omega⟩ := by rfl

lemma reverseConfig_reverseConfig {L : ℕ} (s : PeriodicConfig L) :
    reverseConfig (reverseConfig s) = s := by
  ext i; simp only [reverseConfig_def]; congr 1; apply Fin.ext; dsimp only; omega

lemma list_ofFn_reverseConfig {L : ℕ} (s : PeriodicConfig L) :
    List.ofFn (reverseConfig s) = (List.ofFn s).reverse := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_ofFn] at hi
  rw [List.getElem_ofFn, reverseConfig_def, List.getElem_reverse, List.getElem_ofFn]
  congr 1; apply Fin.ext; simp only [List.length_ofFn]

private lemma carrierPass_gap_le (l : ℕ) (w : List Bool) {c₁ c₂ : Fin (l + 1)} (hc : c₁ ≤ c₂) :
    (carrierPass l c₂ w).1.val - (carrierPass l c₁ w).1.val ≤ c₂.val - c₁.val := by
  induction w generalizing c₁ c₂ with
  | nil => simp
  | cons b bs ih =>
    have hstep : (carrierStep l c₂ b).1.val - (carrierStep l c₁ b).1.val ≤ c₂.val - c₁.val := by
      have hv : c₁.val ≤ c₂.val := hc
      cases b
      · rw [carrierStep_false_fst_val, carrierStep_false_fst_val]; omega
      · rw [carrierStep_true_fst_val, carrierStep_true_fst_val]
        have := c₁.isLt; have := c₂.isLt; omega
    exact le_trans (ih (carrierStep_monotone_in_load b hc)) hstep

private lemma carrierPass_reverse (l : ℕ) (c : Fin (l + 1)) (w : List Bool) :
    carrierPass l (carrierPass l c w).1 (carrierPass l c w).2.reverse = (c, w.reverse) := by
  induction w generalizing c with
  | nil => simp
  | cons b bs ih =>
    simp only [carrierPass_cons, List.reverse_cons, carrierPass_append]
    rw [ih (carrierStep l c b).1]; dsimp only
    have hinv := carrierStep_involution l (c, b); dsimp only at hinv; simp [hinv]

private lemma carrierPass_take_reverse (l : ℕ) (c : Fin (l + 1)) (w : List Bool) (k : ℕ) :
    (carrierPass l (carrierPass l c w).1
        ((carrierPass l c w).2.reverse.take (w.length - k))).1 =
      (carrierPass l c (w.take k)).1 := by
  have h1 : (carrierPass l c w).1 =
      (carrierPass l (carrierPass l c (w.take k)).1 (w.drop k)).1 := by
    conv_lhs => rw [← List.take_append_drop k w, carrierPass_append]
  have h2 : (carrierPass l c w).2 = (carrierPass l c (w.take k)).2 ++
      (carrierPass l (carrierPass l c (w.take k)).1 (w.drop k)).2 := by
    conv_lhs => rw [← List.take_append_drop k w, carrierPass_append]
  rw [h1, h2, List.reverse_append,
    List.take_left' (by simp [List.length_drop] :
      (carrierPass l (carrierPass l c (w.take k)).1 (w.drop k)).2.reverse.length = w.length - k)]
  rw [carrierPass_reverse]

private lemma carrierPass_gap_eq_at_step (l : ℕ) (w : List Bool) {c₁ c₂ : Fin (l + 1)}
    (hlt : c₁ < c₂) (hfix : (carrierPass l c₂ w).1.val - (carrierPass l c₁ w).1.val =
      c₂.val - c₁.val) (m : ℕ) (hm : m < w.length) :
    let u₁ := (carrierPass l c₁ (w.take m)).1
    let u₂ := (carrierPass l c₂ (w.take m)).1
    u₁.val < u₂.val ∧ (w[m] = true → u₂.val < l) := by
  induction m generalizing c₁ c₂ w with
  | zero =>
    cases w with
    | nil => simp at hm
    | cons b bs =>
      have hgap1 := carrierPass_gap_le l bs (carrierStep_monotone_in_load b (le_of_lt hlt))
      simp only [carrierPass_cons] at hfix
      have hstep : (carrierStep l c₂ b).1.val - (carrierStep l c₁ b).1.val ≤ c₂.val - c₁.val := by
        have : c₁.val < c₂.val := hlt
        cases b
        · rw [carrierStep_false_fst_val, carrierStep_false_fst_val]; omega
        · rw [carrierStep_true_fst_val, carrierStep_true_fst_val]; have := c₂.isLt; omega
      refine ⟨hlt, fun hb ↦ ?_⟩
      simp only [List.getElem_cons_zero] at hb
      subst hb
      have hdiff : (carrierStep l c₂ true).1.val - (carrierStep l c₁ true).1.val =
          c₂.val - c₁.val := by omega
      rw [carrierStep_true_fst_val, carrierStep_true_fst_val] at hdiff
      have : c₁.val < c₂.val := hlt; have := c₂.isLt
      simp only [List.take_zero, carrierPass_nil]; omega
  | succ m ih =>
    cases w with
    | nil => simp at hm
    | cons b bs =>
      have hgap1 := carrierPass_gap_le l bs (carrierStep_monotone_in_load b (le_of_lt hlt))
      have hgap2 : (carrierStep l c₂ b).1.val - (carrierStep l c₁ b).1.val ≤ c₂.val - c₁.val := by
        have : c₁.val < c₂.val := hlt
        cases b
        · rw [carrierStep_false_fst_val, carrierStep_false_fst_val]; omega
        · rw [carrierStep_true_fst_val, carrierStep_true_fst_val]; have := c₂.isLt; omega
      simp only [carrierPass_cons] at hfix
      have hlt' : (carrierStep l c₁ b).1 < (carrierStep l c₂ b).1 := by
        change (carrierStep l c₁ b).1.val < (carrierStep l c₂ b).1.val
        have : c₁.val < c₂.val := hlt; omega
      exact ih bs hlt' (by omega) (Nat.lt_of_succ_lt_succ hm)

private lemma carrierPass_shift_down (l : ℕ) (c : Fin (l + 1)) (w : List Bool)
    (hpos : ∀ k ≤ w.length, 0 < (carrierPass l c (w.take k)).1.val)
    (hnoL : ∀ k, (hk : k < w.length) → w[k] = true →
      (carrierPass l c (w.take k)).1.val < l) :
    (carrierPass l ⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le _ 1) c.isLt⟩ w).1.val =
      (carrierPass l c w).1.val - 1 := by
  induction w generalizing c with
  | nil => simp
  | cons b bs ih =>
    have h0_pos : 0 < c.val := by simpa using hpos 0 (Nat.zero_le _)
    have h1_pos : 0 < (carrierStep l c b).1.val := by simpa using hpos 1 (by simp)
    have hstep : (carrierStep l ⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le _ 1) c.isLt⟩ b).1.val =
        (carrierStep l c b).1.val - 1 := by
      cases b
      · rw [carrierStep_false_fst_val, carrierStep_false_fst_val]
      · have hl := hnoL 0 (by simp) rfl; simp only [List.take_zero, carrierPass_nil] at hl
        rw [carrierStep_true_fst_val, carrierStep_true_fst_val]; dsimp only; omega
    have hc' : (⟨(carrierStep l c b).1.val - 1,
        lt_of_le_of_lt (Nat.sub_le _ 1) (carrierStep l c b).1.isLt⟩ : Fin (l + 1)) =
        (carrierStep l ⟨c.val - 1, lt_of_le_of_lt (Nat.sub_le _ 1) c.isLt⟩ b).1 :=
      Fin.ext hstep.symm
    rw [carrierPass_cons, carrierPass_cons, ← hc']
    exact ih (carrierStep l c b).1
      (fun k hk ↦ by simpa [List.take_succ_cons] using hpos (k + 1) (Nat.succ_le_succ hk))
      (fun k hk hb ↦ by simpa [List.take_succ_cons] using hnoL (k + 1) (Nat.succ_lt_succ hk) hb)

/-- Exact time-reversal conjugation `(reverseConfig ∘ bbsStep l)^[2] = id` for all `l, L, s`. -/
theorem bbsStep_reverse_involutive (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    reverseConfig (bbsStep l (reverseConfig (bbsStep l s))) = s := by
  let w := List.ofFn s; let s' := bbsStep l s; let w' := List.ofFn s'
  let cMin := CrystalElem.equivFin l (periodicCarrier l s)
  have hper : (carrierPass l cMin w).1 = cMin :=
    (isPeriodicCarrier_iff_carrierPass l L s (periodicCarrier l s)).mp
      (isPeriodicCarrier_periodicCarrier l s)
  have hw' : w' = (carrierPass l cMin w).2 := by
    have hcc := congr_arg Prod.snd
      (chainCarrier_chainOutput_eq_carrierPass (periodicCarrier l s) (List.ofFn s))
    dsimp only at hcc; rw [← list_ofFn_bbsStep] at hcc; exact hcc
  have hrev_pass : carrierPass l cMin w'.reverse = (cMin, w.reverse) := by
    rw [hw']; have hr := carrierPass_reverse l cMin w; rwa [hper] at hr
  let cRev := CrystalElem.equivFin l (periodicCarrier l (reverseConfig s'))
  have hle : cRev ≤ cMin := Fin.le_def.mpr (periodicCarrier_le_of_isPeriodicCarrier (by
    rw [isPeriodicCarrier_iff_carrierPass, list_ofFn_reverseConfig]
    exact congr_arg Prod.fst hrev_pass))
  have hpc_eq : periodicCarrier l (reverseConfig s') = periodicCarrier l s := by
    by_contra hne
    have hlt : cRev < cMin := lt_of_le_of_ne hle fun h ↦ hne ((CrystalElem.equivFin l).injective h)
    have hcRev_fix : (carrierPass l cRev w'.reverse).1 = cRev := by
      rw [← list_ofFn_reverseConfig]
      exact (isPeriodicCarrier_iff_carrierPass l L (reverseConfig s') _).mp
        (isPeriodicCarrier_periodicCarrier l _)
    have hcMin_fix : (carrierPass l cMin w'.reverse).1 = cMin := congr_arg Prod.fst hrev_pass
    have hlen : w'.reverse.length = L := by simp [w']
    have hlen_w : w.length = L := by simp [w]
    have hstep_rev : ∀ m (hm : m < L), 0 < (carrierPass l cMin (w'.reverse.take m)).1.val ∧
        (w'.reverse[m]'(hlen ▸ hm) = true →
          (carrierPass l cMin (w'.reverse.take m)).1.val < l) := fun m hm ↦ by
      have hg := carrierPass_gap_eq_at_step l w'.reverse hlt
        (by rw [hcRev_fix, hcMin_fix]) m (hlen ▸ hm)
      exact ⟨lt_of_le_of_lt (Nat.zero_le _) hg.1, hg.2⟩
    have hpos_fwd : ∀ k ≤ L, 0 < (carrierPass l cMin (w.take k)).1.val := fun k hk ↦ by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [List.take_zero, carrierPass_nil]; exact lt_of_le_of_lt (Nat.zero_le _) hlt
      · have htr := carrierPass_take_reverse l cMin w k
        rw [← hw', hper, hlen_w] at htr; rw [← htr]
        exact (hstep_rev (L - k) (by omega)).1
    have hnoL_fwd : ∀ k (hk : k < w.length), w[k] = true →
        (carrierPass l cMin (w.take k)).1.val < l := fun k hk hwk ↦ by
      have hkL : k < L := by simpa [w] using hk
      let u_k := (carrierPass l cMin (w.take k)).1
      let u_k1 := (carrierPass l cMin (w.take (k + 1))).1
      have hu_step : u_k1 = (carrierStep l u_k w[k]).1 := by
        dsimp only [u_k1, u_k]
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, carrierPass_append]
        simp
      by_contra hge
      have huk_fin : u_k = Fin.last l :=
        Fin.ext (by have := Nat.le_of_lt_succ u_k.isLt; change u_k.val = l; omega)
      have htake_k1 : (carrierPass l cMin (w.take (k + 1))).2 =
          (carrierPass l cMin (w.take k)).2 ++ [true] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, carrierPass_append]
        dsimp only
        rw [show (carrierPass l cMin (w.take k)).1 = u_k from rfl, huk_fin, hwk, carrierPass_cons,
          carrierStep_true_last, carrierPass_nil]
      have hw'_k : w'[k]'(by simp [w', hkL]) = true := by
        have hw_take : w'.take (k + 1) = (carrierPass l cMin (w.take (k + 1))).2 := by
          rw [hw']; nth_rw 1 [← List.take_append_drop (k + 1) w, carrierPass_append]
          rw [List.take_left' (by simp [Nat.min_eq_left (Nat.succ_le_of_lt hk)])]
        have hget := congr_arg (fun ls : List Bool ↦ ls[k]?) hw_take
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self k), htake_k1,
          List.getElem?_append_right (by simp [Nat.min_eq_left hk.le]),
          show (carrierPass l cMin (w.take k)).2.length = k by simp [Nat.min_eq_left hk.le],
          Nat.sub_self, List.getElem?_cons_zero] at hget
        simpa [List.getElem?_eq_getElem (by simp [w', hkL] : k < w'.length)] using hget
      have htr := carrierPass_take_reverse l cMin w (k + 1)
      rw [← hw', hper, hlen_w] at htr
      have hrev_b : w'.reverse[L - (k + 1)]'(by rw [hlen]; omega) = true := by
        rw [List.getElem_reverse]; convert hw'_k using 2; simp [w']; omega
      have hrev_val := (hstep_rev (L - (k + 1)) (by omega)).2 hrev_b
      rw [htr] at hrev_val
      have : u_k1.val = l := by rw [hu_step, huk_fin, hwk, carrierStep_true_last]; simp
      change u_k1.val < l at hrev_val; omega
    let cMinus : Fin (l + 1) := ⟨cMin.val - 1, lt_of_le_of_lt (Nat.sub_le _ 1) cMin.isLt⟩
    have hc0 : 0 < cMin.val := lt_of_le_of_lt (Nat.zero_le _) hlt
    have hshift := carrierPass_shift_down l cMin w
      (fun k hk ↦ hpos_fwd k (hlen_w ▸ hk)) hnoL_fwd
    have hmin_le := periodicCarrier_le_of_isPeriodicCarrier (by
      rw [isPeriodicCarrier_iff_carrierPass, Equiv.apply_symm_apply]
      exact Fin.ext (by change (carrierPass l cMinus w).1.val = cMinus.val; rw [hshift, hper]))
    simp only [CrystalElem.equivFin_symm_apply] at hmin_le
    change cMin.val ≤ cMin.val - 1 at hmin_le; omega
  have hrev_eq : List.ofFn (bbsStep l (reverseConfig s')) = w.reverse := by
    rw [list_ofFn_bbsStep]
    have hcc := congr_arg Prod.snd (chainCarrier_chainOutput_eq_carrierPass
      (periodicCarrier l (reverseConfig s')) (List.ofFn (reverseConfig s')))
    dsimp only at hcc
    rw [hcc, congr_arg (CrystalElem.equivFin l) hpc_eq, list_ofFn_reverseConfig]
    exact congr_arg Prod.snd hrev_pass
  have hfinal : List.ofFn (reverseConfig (bbsStep l (reverseConfig (bbsStep l s)))) =
      List.ofFn s := by rw [list_ofFn_reverseConfig, hrev_eq, List.reverse_reverse]
  funext i
  simpa [List.getElem?_ofFn, i.isLt] using congr_arg (fun ls : List Bool ↦ ls[i.val]?) hfinal

/-- `bbsStep l` is an exact bijection on `PeriodicConfig L` for all `l, L : ℕ`. -/
theorem bbsStep_bijective (l L : ℕ) : Function.Bijective (bbsStep l (L := L)) :=
  Function.bijective_iff_has_inverse.mpr ⟨fun s ↦ reverseConfig (bbsStep l (reverseConfig s)),
    fun s ↦ by simpa [reverseConfig_reverseConfig] using bbsStep_reverse_involutive l s,
    fun s ↦ by simpa [reverseConfig_reverseConfig] using
      congr_arg reverseConfig (bbsStep_reverse_involutive l (reverseConfig s))⟩

private lemma bernoulliHomMeasure_singleton_ballCount :
    ∀ {L : ℕ} (p : unitInterval) (cfg : PeriodicConfig L),
      bernoulliHomMeasure (Fin L) p {cfg} =
        (toNNReal p : ℝ≥0∞) ^ ballCount cfg * (toNNReal (σ p) : ℝ≥0∞) ^ (L - ballCount cfg)
  | 0, p, cfg => by simp [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton, ballCount_def]
  | n + 1, p, cfg => by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton, ballCount_def]
    have ih := bernoulliHomMeasure_singleton_ballCount p (fun i : Fin n ↦ cfg i.succ)
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_singleton, ballCount_def] at ih
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ, ih]
    have hle : ∑ i : Fin n, (cfg i.succ).toNat ≤ n :=
      (Finset.sum_le_sum fun i _ ↦ (by cases cfg i.succ <;> decide :
        (cfg i.succ).toNat ≤ 1)).trans (by simp)
    cases cfg 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, zero_add]
      rw [show n + 1 - ∑ i : Fin n, (cfg i.succ).toNat =
        (n - ∑ i : Fin n, (cfg i.succ).toNat) + 1 by omega, pow_succ']; ring
    · simp only [↓reduceIte, Bool.toNat_true]
      rw [show n + 1 - (1 + ∑ i : Fin n, (cfg i.succ).toNat) =
        n - ∑ i : Fin n, (cfg i.succ).toNat by omega, pow_add, pow_one]; ring

/-- `bbsStep l` preserves `bernoulliHomMeasure (Fin L) p` unconditionally for all `l, L, p`. -/
theorem measurePreserving_bbsStep (l L : ℕ) (p : unitInterval) :
    MeasurePreserving (bbsStep l (L := L))
      (bernoulliHomMeasure (Fin L) p) (bernoulliHomMeasure (Fin L) p) := by
  refine ⟨measurable_of_countable _, Measure.ext_of_singleton fun s ↦ ?_⟩
  obtain ⟨s₀, hs₀, huniq⟩ := (bbsStep_bijective l L).existsUnique s
  have hpre : (bbsStep l (L := L)) ⁻¹' {s} = {s₀} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ huniq x hx, fun hx ↦ hx ▸ hs₀⟩
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton s), hpre,
    bernoulliHomMeasure_singleton_ballCount, bernoulliHomMeasure_singleton_ballCount,
    ← hs₀, ballCount_bbsStep]

private lemma fin_sub_one_val {L : ℕ} [NeZero L] (x : Fin L) :
    (x - 1 : Fin L).val = (x.val + L - 1) % L := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  rcases eq_or_ne L 1 with rfl | hL2
  · simp
  · have hL1 : 1 < L := Nat.lt_of_le_of_ne hL (Ne.symm hL2)
    have h1 : (1 : Fin L).val = 1 := by simp [Nat.mod_eq_of_lt hL1]
    rw [Fin.sub_def, h1]; simp only; congr 1; omega

private lemma bbsStep_one_apply {L : ℕ} [NeZero L] (s : PeriodicConfig L) (x : Fin L) :
    bbsStep 1 s x = s (x - 1) := by
  rw [bbsStep_one_eq_shift (Nat.pos_of_ne_zero (NeZero.ne L))]
  congr 1; exact Fin.ext (fin_sub_one_val x).symm

private lemma split_list_ofFn {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L) :
    List.ofFn s = (List.ofFn s).take (L - 1) ++ [s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩] ∧
    List.ofFn (bbsStep 1 s) =
      [s ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩] ++ (List.ofFn s).take (L - 1) := by
  let lastIdx : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  refine ⟨?_, ?_⟩
  · have hdrop : (List.ofFn s).drop (L - 1) = [s lastIdx] := by
      refine List.ext_getElem (by simp; omega) fun i _ hi₂ ↦ ?_
      simp only [List.length_singleton, Nat.lt_one_iff] at hi₂
      subst hi₂; simp [lastIdx]
    rw [← hdrop, List.take_append_drop]
  · refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
    simp only [List.length_ofFn] at hi; rw [List.getElem_ofFn, bbsStep_one_eq_shift hL]
    cases i with
    | zero =>
      simp only [Nat.zero_add, List.singleton_append, List.getElem_cons_zero]
      congr 1; exact Fin.ext (by simp [Nat.mod_eq_of_lt (Nat.sub_lt hL Nat.one_pos)])
    | succ m =>
      simp only [List.singleton_append, List.getElem_cons_succ, List.getElem_take,
        List.getElem_ofFn]
      congr 1; exact Fin.ext (by
        change (m + 1 + L - 1) % L = m
        rw [show m + 1 + L - 1 = m + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])

private lemma carrierAt_bbsStep_one_succ (l : ℕ) {L : ℕ} (hL : 1 ≤ L) (s : PeriodicConfig L)
    (x : Fin L) : carrierAt l (bbsStep 1 s) x.succ = carrierAt l s x.castSucc := by
  let lastIdx : Fin L := ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩
  obtain ⟨hsplit_s, hsplit_shift⟩ := split_list_ofFn hL s
  let A : Fin (l + 1) → Fin (l + 1) := fun c ↦ (carrierPass l c [s lastIdx]).1
  let B : Fin (l + 1) → Fin (l + 1) := fun c ↦ (carrierPass l c ((List.ofFn s).take (L - 1))).1
  have hcomp₁ : (fun c ↦ (carrierPass l c (List.ofFn s)).1) = A ∘ B := funext fun c ↦ by
    dsimp only [Function.comp_apply, A, B]; nth_rw 1 [hsplit_s]; rw [carrierPass_append]
  have hcomp₂ : (fun c ↦ (carrierPass l c (List.ofFn (bbsStep 1 s))).1) = B ∘ A := funext fun c ↦ by
    dsimp only [Function.comp_apply, A, B]; rw [hsplit_shift, carrierPass_append]
  have hp₀ : A (B (CrystalElem.equivFin l (periodicCarrier l s))) =
      CrystalElem.equivFin l (periodicCarrier l s) := by
    rw [← Function.comp_apply (f := A) (g := B), ← hcomp₁]
    exact (isPeriodicCarrier_iff_carrierPass l L s _).mp (isPeriodicCarrier_periodicCarrier l s)
  have hq₀ : B (A (CrystalElem.equivFin l (periodicCarrier l (bbsStep 1 s)))) =
      CrystalElem.equivFin l (periodicCarrier l (bbsStep 1 s)) := by
    rw [← Function.comp_apply (f := B) (g := A), ← hcomp₂]
    exact (isPeriodicCarrier_iff_carrierPass l L (bbsStep 1 s) _).mp
      (isPeriodicCarrier_periodicCarrier l (bbsStep 1 s))
  have hpc_fin : B (CrystalElem.equivFin l (periodicCarrier l s)) =
      CrystalElem.equivFin l (periodicCarrier l (bbsStep 1 s)) := by
    have hq : CrystalElem.equivFin l (periodicCarrier l (bbsStep 1 s)) ≤
        B (CrystalElem.equivFin l (periodicCarrier l s)) := by
      rw [Fin.le_def, CrystalElem.equivFin_apply_val]
      have hle' := periodicCarrier_le_of_isPeriodicCarrier (u := (CrystalElem.equivFin l).symm
        (B (CrystalElem.equivFin l (periodicCarrier l s)))) (by
          rw [isPeriodicCarrier_iff_carrierPass, Equiv.apply_symm_apply, congr_fun hcomp₂]
          exact congr_arg B hp₀)
      rw [CrystalElem.equivFin_symm_apply] at hle'; exact hle'
    have hp : CrystalElem.equivFin l (periodicCarrier l s) ≤
        A (CrystalElem.equivFin l (periodicCarrier l (bbsStep 1 s))) := by
      rw [Fin.le_def, CrystalElem.equivFin_apply_val]
      have hle' := periodicCarrier_le_of_isPeriodicCarrier (u := (CrystalElem.equivFin l).symm
        (A (CrystalElem.equivFin l (periodicCarrier l (bbsStep 1 s))))) (by
          rw [isPeriodicCarrier_iff_carrierPass, Equiv.apply_symm_apply, congr_fun hcomp₁]
          exact congr_arg A hq₀)
      rw [CrystalElem.equivFin_symm_apply] at hle'; exact hle'
    have hle := carrierPass_monotone_in_load l ((List.ofFn s).take (L - 1)) hp
    change B _ ≤ B (A _) at hle; rw [hq₀] at hle; exact le_antisymm hle hq
  have hpc : periodicCarrier l (bbsStep 1 s) =
      chainCarrier (periodicCarrier l s) ((List.ofFn s).take (L - 1)) := by
    apply (CrystalElem.equivFin l).injective; rw [← hpc_fin]
    exact (congr_arg Prod.fst (chainCarrier_chainOutput_eq_carrierPass
      (periodicCarrier l s) ((List.ofFn s).take (L - 1)))).symm
  have hper : chainCarrier (periodicCarrier l (bbsStep 1 s)) [s lastIdx] =
      periodicCarrier l s := by
    rw [hpc, ← chainCarrier_append, ← hsplit_s]; exact isPeriodicCarrier_periodicCarrier l s
  rw [carrierAt_def, carrierAt_def, prefixWord_def, prefixWord_def, hsplit_shift,
    show ((List.ofFn s).take x.castSucc.val) = ((List.ofFn s).take (L - 1)).take x.val by
      rw [List.take_take]; congr 1; simp; omega,
    show ([s lastIdx] ++ (List.ofFn s).take (L - 1)).take x.succ.val =
      [s lastIdx] ++ ((List.ofFn s).take (L - 1)).take x.val by simp,
    chainCarrier_append, hper]

private lemma carrierAt_bbsStep_one_castSucc (l : ℕ) {L : ℕ} [NeZero L]
    (s : PeriodicConfig L) (x : Fin L) :
    carrierAt l (bbsStep 1 s) x.castSucc = carrierAt l s (x - 1).castSucc := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  rcases eq_or_ne x.val 0 with hx0 | hxpos
  · have hx : x = 0 := Fin.ext hx0; subst hx
    have hl : (0 - 1 : Fin L).succ = Fin.last L := Fin.ext (by
      rw [Fin.val_succ, fin_sub_one_val, Fin.val_zero, zero_add, Fin.val_last]
      rcases eq_or_ne L 1 with rfl | hL2
      · simp
      · rw [Nat.mod_eq_of_lt (Nat.sub_lt hL Nat.one_pos)]; omega)
    have h := carrierAt_bbsStep_one_succ l hL s (0 - 1)
    rwa [hl, carrierAt_last, ← carrierAt_zero] at h
  · have hs : (x - 1 : Fin L).succ = x.castSucc := Fin.ext (by
      simp [fin_sub_one_val, show x.val + L - 1 = (x.val - 1) + L by omega,
        Nat.mod_eq_of_lt (by omega : x.val - 1 < L)]; omega)
    have h := carrierAt_bbsStep_one_succ l hL s (x - 1)
    rwa [hs] at h

/-- Unconditional commutation `bbsStep l (bbsStep 1 s) = bbsStep 1 (bbsStep l s)`. -/
theorem bbsStep_one_comm_bbsStep (l : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    bbsStep l (bbsStep 1 s) = bbsStep 1 (bbsStep l s) := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · funext i; exact Fin.elim0 i
  · have : NeZero L := ⟨hL.ne'⟩
    funext x
    have hsnd1 := congr_arg Prod.snd (carrierAt_succ_step l (bbsStep 1 s) x)
    have hsnd2 := congr_arg Prod.snd (carrierAt_succ_step l s (x - 1))
    dsimp only at hsnd1 hsnd2
    rw [hsnd1, carrierAt_bbsStep_one_castSucc l s x, bbsStep_one_apply, ← hsnd2, bbsStep_one_apply]

private lemma bbsStep_iterate_bbsStep_one (l t : ℕ) {L : ℕ} (s : PeriodicConfig L) :
    (bbsStep l)^[t] (bbsStep 1 s) = bbsStep 1 ((bbsStep l)^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
    bbsStep_one_comm_bbsStep]

/-- Periodic ring ball density $n(x, t) \in \{0, 1\}$ at site `x : Fin L` and time `t`. -/
def ringDensity (l t : ℕ) {L : ℕ} (x : Fin L) (s : PeriodicConfig L) : ℝ :=
  (((bbsStep l)^[t] s x).toNat : ℝ)

/-- Definitional equality for `BoxBallSystem.ringDensity`. -/
lemma ringDensity_def (l t : ℕ) {L : ℕ} (x : Fin L) (s : PeriodicConfig L) :
    ringDensity l t x s = (((bbsStep l)^[t] s x).toNat : ℝ) := by rfl

/-- Periodic ring bond current $j(x, t) \in \{0, \dots, l\}$ at bond `x : Fin L` and time `t`. -/
def ringCurrent (l t : ℕ) {L : ℕ} (x : Fin L) (s : PeriodicConfig L) : ℝ :=
  (bbsCarrierLoad l ((bbsStep l)^[t] s) x.castSucc : ℝ)

/-- Definitional equality for `BoxBallSystem.ringCurrent`. -/
lemma ringCurrent_def (l t : ℕ) {L : ℕ} (x : Fin L) (s : PeriodicConfig L) :
    ringCurrent l t x s = (bbsCarrierLoad l ((bbsStep l)^[t] s) x.castSucc : ℝ) := by rfl

/-- Discrete-time continuity equation on `PeriodicConfig L`. -/
theorem ringDensity_sub_eq_sum_current_diff (l t : ℕ) {L : ℕ} [NeZero L]
    (x : Fin L) (s : PeriodicConfig L) :
    ringDensity l t x s - ringDensity l 0 x s =
      ∑ u ∈ Finset.range t, (ringCurrent l u x s - ringCurrent l u (x + 1) s) := by
  have hsucc : ∀ (cfg : PeriodicConfig L) (y : Fin L),
      bbsCarrierLoad l cfg y.succ = bbsCarrierLoad l cfg (y + 1).castSucc := fun cfg y ↦ by
    have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
    rcases eq_or_ne (y.val + 1) L with hlast | hlt
    · have ha : y + 1 = 0 := Fin.ext (by
        rcases eq_or_ne L 1 with rfl | hL2
        · simp
        · simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < L), hlast])
      rw [show y.succ = Fin.last L from Fin.ext (by simp [hlast]), ha, bbsCarrierLoad_last]; rfl
    · rw [show (y + 1).castSucc = y.succ from Fin.ext (by
        have hL2 : 2 ≤ L := by have := y.isLt; omega
        simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < L),
          Nat.mod_eq_of_lt (by have := y.isLt; omega : y.val + 1 < L)])]
  induction t with
  | zero => simp [ringDensity_def]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hc := bbsStep_ball_continuity l ((bbsStep l)^[t] s) x
    rw [hsucc] at hc
    have hcr : ringDensity l (t + 1) x s - ringDensity l t x s =
        ringCurrent l t x s - ringCurrent l t (x + 1) s := by
      rw [ringDensity_def, ringDensity_def, ringCurrent_def, ringCurrent_def,
        Function.iterate_succ_apply']; exact_mod_cast hc
    linarith

private lemma ringCurrent_bbsStep_one (l t : ℕ) {L : ℕ} [NeZero L]
    (x : Fin L) (s : PeriodicConfig L) :
    ringCurrent l t x (bbsStep 1 s) = ringCurrent l t (x - 1) s := by
  simp only [ringCurrent_def, bbsStep_iterate_bbsStep_one, bbsCarrierLoad_def,
    carrierAt_bbsStep_one_castSucc]

private lemma memLp_periodicConfig {L : ℕ} (μ : Measure (PeriodicConfig L)) [IsFiniteMeasure μ]
    (f : PeriodicConfig L → ℝ) : MemLp f 2 μ :=
  MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable
    (∑ s : PeriodicConfig L, ‖f s‖)
    (Filter.Eventually.of_forall fun s ↦
      Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ s))

/-- **Exact finite-ring space translation invariance** of current correlators under
`bernoulliHomMeasure (Fin L) p`. -/
theorem cov_ringCurrent_shift_invariant (l s s' L : ℕ) [NeZero L] (p : unitInterval)
    (x y : Fin L) :
    cov[ringCurrent l s x, ringCurrent l s' (y + 1); bernoulliHomMeasure (Fin L) p] =
      cov[ringCurrent l s (x - 1), ringCurrent l s' y; bernoulliHomMeasure (Fin L) p] := by
  have hcov := (measurePreserving_bbsStep 1 L p).hasLaw.covariance_fun_comp
    (measurable_of_countable (ringCurrent l s x)).aemeasurable
    (measurable_of_countable (ringCurrent l s' (y + 1))).aemeasurable
  simp_rw [ringCurrent_bbsStep_one, add_sub_cancel_right] at hcov; exact hcov.symm

/-- **Finite-ring Appendix A Abel sum rule (`eq:sum_rule`)**. -/
theorem periodic_abel_sumRule (l t L : ℕ) [NeZero L] (p : unitInterval) (f : Fin L → ℝ) :
    ∑ x : Fin L, f x * cov[fun s ↦ ringDensity l t x s - ringDensity l 0 x s,
        fun s ↦ ringDensity l t 0 s - ringDensity l 0 0 s;
        bernoulliHomMeasure (Fin L) p] =
      ∑ x : Fin L, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
        (2 * f x - f (x + 1) - f (x - 1)) *
          cov[ringCurrent l u x, ringCurrent l v 0; bernoulliHomMeasure (Fin L) p] := by
  let μ := bernoulliHomMeasure (Fin L) p
  change ∑ x : Fin L, f x * cov[fun s ↦ ringDensity l t x s - ringDensity l 0 x s,
      fun s ↦ ringDensity l t 0 s - ringDensity l 0 0 s; μ] =
    ∑ x : Fin L, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
      (2 * f x - f (x + 1) - f (x - 1)) * cov[ringCurrent l u x, ringCurrent l v 0; μ]
  have hmem : ∀ u (y : Fin L), MemLp (ringCurrent l u y) 2 μ := fun _ _ ↦ memLp_periodicConfig μ _
  have hcov_diff : ∀ x : Fin L,
      cov[fun s ↦ ringDensity l t x s - ringDensity l 0 x s,
          fun s ↦ ringDensity l t 0 s - ringDensity l 0 0 s; μ] =
        ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
          (2 * cov[ringCurrent l u x, ringCurrent l v 0; μ] -
           cov[ringCurrent l u (x - 1), ringCurrent l v 0; μ] -
           cov[ringCurrent l u (x + 1), ringCurrent l v 0; μ]) := fun x ↦ by
    have hL : (fun s ↦ ringDensity l t x s - ringDensity l 0 x s) =
        fun s ↦ ∑ u ∈ Finset.range t, (ringCurrent l u x s - ringCurrent l u (x + 1) s) :=
      funext (ringDensity_sub_eq_sum_current_diff l t x)
    have hR : (fun s ↦ ringDensity l t 0 s - ringDensity l 0 0 s) =
        fun s ↦ ∑ v ∈ Finset.range t, (ringCurrent l v 0 s - ringCurrent l v ((0 : Fin L) + 1) s) :=
      funext (ringDensity_sub_eq_sum_current_diff l t (0 : Fin L))
    rw [hL, hR, covariance_fun_sum_fun_sum'
      (X := fun u s ↦ ringCurrent l u x s - ringCurrent l u (x + 1) s)
      (Y := fun v s ↦ ringCurrent l v 0 s - ringCurrent l v ((0 : Fin L) + 1) s)
      (fun u _ ↦ (hmem u x).sub (hmem u (x + 1)))
      (fun v _ ↦ (hmem v 0).sub (hmem v ((0 : Fin L) + 1)))]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    rw [covariance_fun_sub_fun_sub (hmem u x) (hmem u (x + 1))
        (hmem v 0) (hmem v ((0 : Fin L) + 1)),
      cov_ringCurrent_shift_invariant l u v L p x 0,
      cov_ringCurrent_shift_invariant l u v L p (x + 1) 0, add_sub_cancel_right]
    ring
  simp_rw [hcov_diff, Finset.mul_sum]
  rw [Finset.sum_comm]; conv_lhs => enter [2, u]; rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]; enter [2, u]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  let C : Fin L → ℝ := fun x ↦ cov[ringCurrent l u x, ringCurrent l v 0; μ]
  have hs1 : ∑ x : Fin L, f x * C (x - 1) = ∑ x : Fin L, f (x + 1) * C x :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ fun x ↦ by simp
  have hs2 : ∑ x : Fin L, f x * C (x + 1) = ∑ x : Fin L, f (x - 1) * C x :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun x ↦ by simp
  calc ∑ x : Fin L, f x * (2 * C x - C (x - 1) - C (x + 1))
      = 2 * ∑ x : Fin L, f x * C x - ∑ x : Fin L, f x * C (x - 1) -
          ∑ x : Fin L, f x * C (x + 1) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 2; congr 1; ext x; ring
    _ = ∑ x : Fin L, (2 * f x - f (x + 1) - f (x - 1)) * C x := by
        rw [hs1, hs2]; simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 2; congr 1; ext x; ring

private lemma abel_sum_1d (f C : ℤ → ℝ) (hs0 : Summable fun x ↦ f x * C x)
    (hs1 : Summable fun x ↦ f (x + 1) * C x) (hs2 : Summable fun x ↦ f (x - 1) * C x) :
    ∑' x : ℤ, (2 * (f x * C x) - f x * C (x - 1) - f x * C (x + 1)) =
      ∑' x : ℤ, (2 * f x - f (x + 1) - f (x - 1)) * C x := by
  have hsh1 : Summable fun x ↦ f x * C (x - 1) := by
    simpa [Function.comp_def] using (Equiv.subRight (1 : ℤ)).summable_iff.mpr hs1
  have hsh2 : Summable fun x ↦ f x * C (x + 1) := by
    simpa [Function.comp_def] using (Equiv.addRight (1 : ℤ)).summable_iff.mpr hs2
  have heq1 : (∑' x : ℤ, f x * C (x - 1)) = ∑' x : ℤ, f (x + 1) * C x := by
    simpa [Function.comp_def, add_sub_cancel_right] using
      (Equiv.tsum_eq (Equiv.addRight (1 : ℤ)) (fun x : ℤ ↦ f x * C (x - 1))).symm
  have heq2 : (∑' x : ℤ, f x * C (x + 1)) = ∑' x : ℤ, f (x - 1) * C x := by
    simpa [Function.comp_def, sub_add_cancel] using
      (Equiv.tsum_eq (Equiv.subRight (1 : ℤ)) (fun x : ℤ ↦ f x * C (x + 1))).symm
  rw [Summable.tsum_sub ((hs0.mul_left 2).sub hsh1) hsh2,
    Summable.tsum_sub (hs0.mul_left 2) hsh1, tsum_mul_left, heq1, heq2,
    show (fun x : ℤ ↦ (2 * f x - f (x + 1) - f (x - 1)) * C x) =
      fun x ↦ 2 * (f x * C x) - f (x + 1) * C x - f (x - 1) * C x from funext fun _ ↦ by ring,
    Summable.tsum_sub ((hs0.mul_left 2).sub hs1) hs2, Summable.tsum_sub (hs0.mul_left 2) hs1,
    tsum_mul_left]

private lemma cov_diff_tele {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n j : ℤ → ℕ → Ω → ℝ) (t : ℕ) (hj : ∀ x s, MemLp (j x s) 2 μ)
    (hcont : ∀ x u ω, n x (u + 1) ω - n x u ω = j x u ω - j (x + 1) u ω)
    (htrans : ∀ x u v, cov[j x u, j 1 v; μ] = cov[j (x - 1) u, j 0 v; μ]) (x : ℤ) :
    cov[fun ω ↦ n x t ω - n x 0 ω, fun ω ↦ n 0 t ω - n 0 0 ω; μ] =
      ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
        (2 * cov[j x u, j 0 v; μ] - cov[j (x - 1) u, j 0 v; μ] -
          cov[j (x + 1) u, j 0 v; μ]) := by
  have htele : ∀ k y ω, n y k ω - n y 0 ω = ∑ u ∈ Finset.range k, (j y u ω - j (y + 1) u ω) :=
    fun k y ω ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ← ih]; linarith [hcont y k ω]
  rw [show (fun ω ↦ n x t ω - n x 0 ω) = fun ω ↦ ∑ u ∈ Finset.range t,
      (j x u ω - j (x + 1) u ω) from funext (htele t x),
    show (fun ω ↦ n 0 t ω - n 0 0 ω) = fun ω ↦ ∑ v ∈ Finset.range t,
      (j 0 v ω - j 1 v ω) from funext (by simpa using htele t 0),
    covariance_fun_sum_fun_sum'
      (X := fun u ω ↦ j x u ω - j (x + 1) u ω) (Y := fun v ω ↦ j 0 v ω - j 1 v ω)
      (fun u _ ↦ (hj x u).sub (hj (x + 1) u)) (fun v _ ↦ (hj 0 v).sub (hj 1 v))]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
  rw [covariance_fun_sub_fun_sub (hj x u) (hj (x + 1) u) (hj 0 v) (hj 1 v), htrans x u v,
    htrans (x + 1) u v, add_sub_cancel_right]
  ring

/-- **Infinite-lattice Appendix A Abel sum rule (`eq:sum_rule`)**. -/
theorem abelSumRule_tsum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n j : ℤ → ℕ → Ω → ℝ) (t : ℕ) (f : ℤ → ℝ) (hj : ∀ x s, MemLp (j x s) 2 μ)
    (hcont : ∀ x u ω, n x (u + 1) ω - n x u ω = j x u ω - j (x + 1) u ω)
    (htrans : ∀ x u v, cov[j x u, j 1 v; μ] = cov[j (x - 1) u, j 0 v; μ])
    (hsum₀ : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ f x * cov[j x u, j 0 v; μ])
    (hsum₁ : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ f (x + 1) * cov[j x u, j 0 v; μ])
    (hsum₂ : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ f (x - 1) * cov[j x u, j 0 v; μ]) :
    ∑' x : ℤ, f x * cov[fun ω ↦ n x t ω - n x 0 ω, fun ω ↦ n 0 t ω - n 0 0 ω; μ] =
      ∑' x : ℤ, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
        (2 * f x - f (x + 1) - f (x - 1)) * cov[j x u, j 0 v; μ] := by
  let C : ℕ → ℕ → ℤ → ℝ := fun u v x ↦ cov[j x u, j 0 v; μ]
  have hsL : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ 2 * (f x * C u v x) - f x * C u v (x - 1) - f x * C u v (x + 1) :=
    fun u hu v hv ↦
      (((hsum₀ u hu v hv).mul_left 2).sub (by
        simpa [Function.comp_def, C] using
          (Equiv.subRight (1 : ℤ)).summable_iff.mpr (hsum₁ u hu v hv))).sub
        (by simpa [Function.comp_def, C] using
          (Equiv.addRight (1 : ℤ)).summable_iff.mpr (hsum₂ u hu v hv))
  have hsR : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ (2 * f x - f (x + 1) - f (x - 1)) * C u v x := fun u hu v hv ↦ by
    rw [show (fun x : ℤ ↦ (2 * f x - f (x + 1) - f (x - 1)) * C u v x) =
        fun x ↦ 2 * (f x * C u v x) - f (x + 1) * C u v x - f (x - 1) * C u v x from
      funext fun _ ↦ by ring]
    exact (((hsum₀ u hu v hv).mul_left 2).sub (hsum₁ u hu v hv)).sub (hsum₂ u hu v hv)
  have hlhs : (fun x : ℤ ↦ f x * cov[fun ω ↦ n x t ω - n x 0 ω, fun ω ↦ n 0 t ω - n 0 0 ω; μ]) =
      fun x ↦ ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
        (2 * (f x * C u v x) - f x * C u v (x - 1) - f x * C u v (x + 1)) := funext fun x ↦ by
    rw [cov_diff_tele n j t hj hcont htrans x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by dsimp only [C]; ring
  rw [hlhs, Summable.tsum_finsetSum fun u hu ↦ summable_sum fun v hv ↦ hsL u hu v hv,
    Summable.tsum_finsetSum fun u hu ↦ summable_sum fun v hv ↦ hsR u hu v hv]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [Summable.tsum_finsetSum fun v hv ↦ hsL u hu v hv,
    Summable.tsum_finsetSum fun v hv ↦ hsR u hu v hv]
  exact Finset.sum_congr rfl fun v hv ↦
    abel_sum_1d f (C u v) (hsum₀ u hu v hv) (hsum₁ u hu v hv) (hsum₂ u hu v hv)

private lemma abelSumRule_even_lhs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (n : ℤ → ℕ → Ω → ℝ) (t : ℕ) (f : ℤ → ℝ) (heven : ∀ x : ℤ, f (-x) = f x)
    (hn : ∀ x s, MemLp (n x s) 2 μ)
    (htrans_n : ∀ x, cov[n x t, n 0 t; μ] = cov[n x 0, n 0 0; μ] ∧
      cov[n x 0, n 0 t; μ] = cov[n (-x) t, n 0 0; μ])
    (hsum_nt : Summable fun x : ℤ ↦ f x * cov[n x t, n 0 0; μ])
    (hsum_n0 : Summable fun x : ℤ ↦ f x * cov[n x 0, n 0 0; μ]) :
    (∑' x : ℤ, f x * cov[fun ω ↦ n x t ω - n x 0 ω, fun ω ↦ n 0 t ω - n 0 0 ω; μ]) =
      -2 * ∑' x : ℤ, f x * (cov[n x t, n 0 0; μ] - cov[n x 0, n 0 0; μ]) := by
  have hneg : Summable fun x : ℤ ↦ f x * cov[n (-x) t, n 0 0; μ] := by
    simpa [Function.comp_def, heven] using (Equiv.neg ℤ).summable_iff.mpr hsum_nt
  have heq_neg : (∑' x : ℤ, f x * cov[n (-x) t, n 0 0; μ]) =
      ∑' x : ℤ, f x * cov[n x t, n 0 0; μ] := by
    simpa [Function.comp_def, heven] using
      Equiv.tsum_eq (Equiv.neg ℤ) (fun x : ℤ ↦ f x * cov[n x t, n 0 0; μ])
  simp_rw [show ∀ x : ℤ, f x * cov[fun ω ↦ n x t ω - n x 0 ω, fun ω ↦ n 0 t ω - n 0 0 ω; μ] =
      2 * (f x * cov[n x 0, n 0 0; μ]) - f x * cov[n x t, n 0 0; μ] -
        f x * cov[n (-x) t, n 0 0; μ] from fun x ↦ by
    rw [covariance_fun_sub_fun_sub (hn x t) (hn x 0) (hn 0 t) (hn 0 0),
      (htrans_n x).1, (htrans_n x).2]; ring]
  rw [Summable.tsum_sub ((hsum_n0.mul_left 2).sub hsum_nt) hneg,
    Summable.tsum_sub (hsum_n0.mul_left 2) hsum_nt, tsum_mul_left, heq_neg,
    show (∑' x : ℤ, f x * (cov[n x t, n 0 0; μ] - cov[n x 0, n 0 0; μ])) =
      (∑' x : ℤ, f x * cov[n x t, n 0 0; μ]) - ∑' x : ℤ, f x * cov[n x 0, n 0 0; μ] by
      simp_rw [mul_sub]; exact Summable.tsum_sub hsum_nt hsum_n0]
  ring

private lemma abs_secondDiff (x : ℤ) :
    2 * |(x : ℝ)| - |((x + 1 : ℤ) : ℝ)| - |((x - 1 : ℤ) : ℝ)| = if x = 0 then -2 else 0 := by
  push_cast
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hx1 : (x : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hx
    rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith), abs_of_neg (by linarith)]
    simp [hx.ne]; ring
  · norm_num
  · have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith), abs_of_nonneg (by linarith)]
    simp [hx.ne']; ring

/-- **Second cumulant density-correlation sum rule (`eq:c2nn`)**. -/
theorem variance_transferred_eq_tsum_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (n j : ℤ → ℕ → Ω → ℝ) (t : ℕ)
    (hn : ∀ x s, MemLp (n x s) 2 μ) (hj : ∀ x s, MemLp (j x s) 2 μ)
    (hcont : ∀ x u ω, n x (u + 1) ω - n x u ω = j x u ω - j (x + 1) u ω)
    (htrans_j : ∀ x u v, cov[j x u, j 1 v; μ] = cov[j (x - 1) u, j 0 v; μ])
    (htrans_n : ∀ x, cov[n x t, n 0 t; μ] = cov[n x 0, n 0 0; μ] ∧
      cov[n x 0, n 0 t; μ] = cov[n (-x) t, n 0 0; μ])
    (hsum_j : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ (|(x : ℝ)| + 1) * |cov[j x u, j 0 v; μ]|)
    (hsum_nt : Summable fun x : ℤ ↦ |(x : ℝ)| * cov[n x t, n 0 0; μ])
    (hsum_n0 : Summable fun x : ℤ ↦ |(x : ℝ)| * cov[n x 0, n 0 0; μ]) :
    Var[fun ω ↦ ∑ u ∈ Finset.range t, j 0 u ω; μ] =
      ∑' x : ℤ, |(x : ℝ)| * (cov[n x t, n 0 0; μ] - cov[n x 0, n 0 0; μ]) := by
  let f : ℤ → ℝ := fun x ↦ |(x : ℝ)|
  have hs_f : ∀ s ∈ ({-1, 0, 1} : Finset ℤ), ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ f (x + s) * cov[j x u, j 0 v; μ] := fun s hs u hu v hv ↦
    Summable.of_norm_bounded (hsum_j u hu v hv) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      dsimp only [f]; rw [abs_abs]; push_cast
      have hs1 : |(s : ℝ)| ≤ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl <;> norm_num
      linarith [abs_add_le (x : ℝ) (s : ℝ)]
  have hrule := abelSumRule_tsum n j t f hj hcont htrans_j
    (fun u hu v hv ↦ by simpa using hs_f 0 (by simp) u hu v hv)
    (fun u hu v hv ↦ hs_f 1 (by simp) u hu v hv)
    (fun u hu v hv ↦ by simpa [sub_eq_add_neg] using hs_f (-1) (by simp) u hu v hv)
  have hrhs : (∑' x : ℤ, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
      (2 * f x - f (x + 1) - f (x - 1)) * cov[j x u, j 0 v; μ]) =
      -2 * Var[fun ω ↦ ∑ u ∈ Finset.range t, j 0 u ω; μ] := by
    have hzero : ∀ x : ℤ, (∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
        (2 * f x - f (x + 1) - f (x - 1)) * cov[j x u, j 0 v; μ]) =
        if x = 0 then -2 * ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
          cov[j 0 u, j 0 v; μ] else 0 := fun x ↦ by
      simp_rw [f, abs_secondDiff]
      by_cases hx : x = 0 <;> simp [hx, Finset.mul_sum]
    simp_rw [hzero, tsum_ite_eq, variance_fun_sum' (fun u _ ↦ hj 0 u)]
  rw [abelSumRule_even_lhs n t f (fun x ↦ by simp [f]) hn htrans_n hsum_nt hsum_n0, hrhs] at hrule
  linarith

/-- **Section 2.2.1 (`eq:c2A`--`eq:c2_jnt`)**: under initial decorrelation and causal support. -/
theorem variance_transferred_eq_sum_cov_jn {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (n j : ℤ → ℕ → Ω → ℝ) (t : ℕ)
    (hn : ∀ x s, MemLp (n x s) 2 μ) (hj : ∀ x s, MemLp (j x s) 2 μ)
    (hcont : ∀ x u ω, n x (u + 1) ω - n x u ω = j x u ω - j (x + 1) u ω)
    (htrans_j : ∀ x u v, cov[j x u, j 1 v; μ] = cov[j (x - 1) u, j 0 v; μ])
    (htrans_n : ∀ x, cov[n x t, n 0 t; μ] = cov[n x 0, n 0 0; μ] ∧
      cov[n x 0, n 0 t; μ] = cov[n (-x) t, n 0 0; μ])
    (hdecorr : ∀ x : ℤ, x ≠ 0 → cov[n x 0, n 0 0; μ] = 0)
    (hcausal : ∀ x : ℤ, x < 0 → cov[n x t, n 0 0; μ] = 0)
    (hsum_j : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ (|(x : ℝ)| + 1) * |cov[j x u, j 0 v; μ]|)
    (hsum_nt : Summable fun x : ℤ ↦ |(x : ℝ)| * cov[n x t, n 0 0; μ])
    (hsum_jn : ∀ u ∈ Finset.range t,
      Summable fun x : ℤ ↦ (|(x : ℝ)| + 1) * |cov[j x u, n 0 0; μ]|) :
    Var[fun ω ↦ ∑ u ∈ Finset.range t, j 0 u ω; μ] =
        ∑' x : ℤ, (x : ℝ) * cov[n x t, n 0 0; μ] ∧
      ∑' x : ℤ, (x : ℝ) * cov[n x t, n 0 0; μ] =
        ∑ u ∈ Finset.range t, ∑' x : ℤ, cov[j x u, n 0 0; μ] := by
  have hc2 := variance_transferred_eq_tsum_abs n j t hn hj hcont htrans_j htrans_n hsum_j hsum_nt
    (by rw [show (fun x : ℤ ↦ |(x : ℝ)| * cov[n x 0, n 0 0; μ]) = 0 from funext fun x ↦ by
      by_cases hx : x = 0 <;> simp [hx, hdecorr]]; exact summable_zero)
  simp_rw [show ∀ x : ℤ, |(x : ℝ)| * (cov[n x t, n 0 0; μ] - cov[n x 0, n 0 0; μ]) =
      (x : ℝ) * cov[n x t, n 0 0; μ] from fun x ↦ by
    have hd : |(x : ℝ)| * cov[n x 0, n 0 0; μ] = 0 := by by_cases hx : x = 0 <;> simp [hx, hdecorr]
    have hc : |(x : ℝ)| * cov[n x t, n 0 0; μ] = (x : ℝ) * cov[n x t, n 0 0; μ] := by
      by_cases hx : x < 0
      · simp [hcausal x hx]
      · rw [abs_of_nonneg (by exact_mod_cast not_lt.mp hx)]
    rw [mul_sub, hc, hd, sub_zero]] at hc2
  have hs1 : ∀ u ∈ Finset.range t, Summable fun x : ℤ ↦ (x : ℝ) * cov[j x u, n 0 0; μ] :=
    fun u hu ↦ Summable.of_norm_bounded (hsum_jn u hu) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (x : ℝ)]) (abs_nonneg _)
  have hs2 : ∀ u ∈ Finset.range t, Summable fun x : ℤ ↦ (x : ℝ) * cov[j (x + 1) u, n 0 0; μ] :=
    fun u hu ↦
      ((Equiv.addRight (1 : ℤ)).summable_iff
        (f := fun x : ℤ ↦ ((x : ℝ) - 1) * cov[j x u, n 0 0; μ])).mpr
        (Summable.of_norm_bounded (hsum_jn u hu) fun x : ℤ ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right ((abs_sub (x : ℝ) 1).trans (by norm_num)) (abs_nonneg _))
      |>.congr fun x ↦ by simp
  have hs_u : ∀ u ∈ Finset.range t,
      Summable fun x : ℤ ↦ (x : ℝ) * cov[fun ω ↦ n x (u + 1) ω - n x u ω, n 0 0; μ] :=
    fun u hu ↦ by
      rw [show (fun x : ℤ ↦ (x : ℝ) * cov[fun ω ↦ n x (u + 1) ω - n x u ω, n 0 0; μ]) =
          fun x : ℤ ↦ (x : ℝ) * cov[j x u, n 0 0; μ] - (x : ℝ) * cov[j (x + 1) u, n 0 0; μ] from
        funext fun x ↦ by
          rw [show (fun ω ↦ n x (u + 1) ω - n x u ω) = fun ω ↦ j x u ω - j (x + 1) u ω from
              funext (hcont x u), covariance_fun_sub_left (hj x u) (hj (x + 1) u) (hn 0 0)]; ring]
      exact (hs1 u hu).sub (hs2 u hu)
  have htel : ∀ x : ℤ, (x : ℝ) * cov[n x t, n 0 0; μ] =
      ∑ u ∈ Finset.range t, (x : ℝ) * cov[fun ω ↦ n x (u + 1) ω - n x u ω, n 0 0; μ] := fun x ↦ by
    have h0 : (x : ℝ) * cov[n x 0, n 0 0; μ] = 0 := by by_cases hx : x = 0 <;> simp [hx, hdecorr]
    have hsum_t : ∀ m, (fun ω ↦ n x m ω - n x 0 ω) =
        fun ω ↦ ∑ u ∈ Finset.range m, (n x (u + 1) ω - n x u ω) := fun m ↦ funext fun ω ↦ by
      induction m with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ← ih]; ring
    have hcov := covariance_fun_sum_left' (s := Finset.range t)
      (X := fun u ω ↦ n x (u + 1) ω - n x u ω) (fun u _ ↦ (hn x (u + 1)).sub (hn x u)) (hn 0 0)
    rw [← hsum_t t, covariance_fun_sub_left (hn x t) (hn x 0) (hn 0 0)] at hcov
    rw [← Finset.mul_sum, ← hcov, mul_sub, h0, sub_zero]
  refine ⟨hc2, ?_⟩
  simp_rw [htel]; rw [Summable.tsum_finsetSum hs_u]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hs3 : Summable fun x : ℤ ↦ cov[j x u, n 0 0; μ] :=
    Summable.of_norm_bounded (hsum_jn u hu) fun x ↦ by
      rw [Real.norm_eq_abs]; exact le_mul_of_one_le_left (abs_nonneg _)
        (by linarith [abs_nonneg (x : ℝ)])
  simp_rw [show ∀ x : ℤ, (x : ℝ) * cov[fun ω ↦ n x (u + 1) ω - n x u ω, n 0 0; μ] =
      (x : ℝ) * cov[j x u, n 0 0; μ] - (x : ℝ) * cov[j (x + 1) u, n 0 0; μ] from fun x ↦ by
    rw [show (fun ω ↦ n x (u + 1) ω - n x u ω) = fun ω ↦ j x u ω - j (x + 1) u ω from
      funext (hcont x u), covariance_fun_sub_left (hj x u) (hj (x + 1) u) (hn 0 0)]; ring]
  rw [Summable.tsum_sub (hs1 u hu) (hs2 u hu),
    show (∑' x : ℤ, (x : ℝ) * cov[j (x + 1) u, n 0 0; μ]) =
      ∑' x : ℤ, ((x : ℝ) - 1) * cov[j x u, n 0 0; μ] by
      simpa [Function.comp_def, Int.cast_add, Int.cast_one, add_sub_cancel_right] using
        Equiv.tsum_eq (Equiv.addRight (1 : ℤ))
          (fun x : ℤ ↦ ((x : ℝ) - 1) * cov[j x u, n 0 0; μ]),
    ← Summable.tsum_sub (hs1 u hu) (by
      rw [show (fun x : ℤ ↦ ((x : ℝ) - 1) * cov[j x u, n 0 0; μ]) =
          fun x : ℤ ↦ (x : ℝ) * cov[j x u, n 0 0; μ] - cov[j x u, n 0 0; μ] from
        funext fun _ ↦ by ring]
      exact (hs1 u hu).sub hs3)]
  congr 1; funext x; ring

/-- **Drude weight $x^2$-moment sum rule (`eq:Djj`, line 494)**. -/
theorem drudeSum_eq_tsum_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (n j : ℤ → ℕ → Ω → ℝ) (t : ℕ)
    (hn : ∀ x s, MemLp (n x s) 2 μ) (hj : ∀ x s, MemLp (j x s) 2 μ)
    (hcont : ∀ x u ω, n x (u + 1) ω - n x u ω = j x u ω - j (x + 1) u ω)
    (htrans_j : ∀ x u v, cov[j x u, j 1 v; μ] = cov[j (x - 1) u, j 0 v; μ])
    (htrans_n : ∀ x, cov[n x t, n 0 t; μ] = cov[n x 0, n 0 0; μ] ∧
      cov[n x 0, n 0 t; μ] = cov[n (-x) t, n 0 0; μ])
    (hsum_j : ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ ((x : ℝ) ^ 2 + 2 * |(x : ℝ)| + 1) * |cov[j x u, j 0 v; μ]|)
    (hsum_nt : Summable fun x : ℤ ↦ (x : ℝ) ^ 2 * cov[n x t, n 0 0; μ])
    (hsum_n0 : Summable fun x : ℤ ↦ (x : ℝ) ^ 2 * cov[n x 0, n 0 0; μ]) :
    (∑' x : ℤ, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t, cov[j x u, j 0 v; μ]) =
        -(1 / 2 : ℝ) * ∑' x : ℤ, (x : ℝ) ^ 2 *
          cov[fun ω ↦ n x t ω - n x 0 ω, fun ω ↦ n 0 t ω - n 0 0 ω; μ] ∧
      (∑' x : ℤ, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t, cov[j x u, j 0 v; μ]) =
        ∑' x : ℤ, (x : ℝ) ^ 2 * (cov[n x t, n 0 0; μ] - cov[n x 0, n 0 0; μ]) := by
  let f : ℤ → ℝ := fun x ↦ (x : ℝ) ^ 2
  have hs_f : ∀ s ∈ ({-1, 0, 1} : Finset ℤ), ∀ u ∈ Finset.range t, ∀ v ∈ Finset.range t,
      Summable fun x : ℤ ↦ f (x + s) * cov[j x u, j 0 v; μ] := fun s hs u hu v hv ↦
    Summable.of_norm_bounded (hsum_j u hu v hv) fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl <;> dsimp only [f] <;> push_cast <;>
        rw [abs_of_nonneg (sq_nonneg _)] <;>
        nlinarith [sq_abs (x : ℝ), abs_nonneg (x : ℝ), le_abs_self (x : ℝ), neg_le_abs (x : ℝ)]
  have hrule := abelSumRule_tsum n j t f hj hcont htrans_j
    (fun u hu v hv ↦ by simpa using hs_f 0 (by simp) u hu v hv)
    (fun u hu v hv ↦ hs_f 1 (by simp) u hu v hv)
    (fun u hu v hv ↦ by simpa [sub_eq_add_neg] using hs_f (-1) (by simp) u hu v hv)
  have hrhs : (∑' x : ℤ, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t,
      (2 * f x - f (x + 1) - f (x - 1)) * cov[j x u, j 0 v; μ]) =
      -2 * ∑' x : ℤ, ∑ u ∈ Finset.range t, ∑ v ∈ Finset.range t, cov[j x u, j 0 v; μ] := by
    have hdiff : ∀ x : ℤ, 2 * f x - f (x + 1) - f (x - 1) = -2 := fun x ↦ by
      dsimp only [f]; push_cast; ring
    simp_rw [hdiff, ← Finset.mul_sum, tsum_mul_left]
  rw [hrhs] at hrule
  refine ⟨by linarith, ?_⟩
  rw [abelSumRule_even_lhs n t f (fun x ↦ by simp [f]) hn htrans_n hsum_nt hsum_n0] at hrule
  linarith

/-- Concrete infinite-line verification: under `bernoulliHomMeasure ℤ p`, initial densities at
`x ≠ 0` are uncorrelated and time-`t` densities at `x < 0` are causally uncorrelated from `0`. -/
theorem cov_lineDensity_decorr_and_causal (l t : ℕ) (p : unitInterval) :
    (∀ x : ℤ, x ≠ 0 →
      cov[fun ω ↦ ((ω x).toNat : ℝ), fun ω ↦ ((ω 0).toNat : ℝ); bernoulliHomMeasure ℤ p] = 0) ∧
    (∀ x : ℤ, x < 0 →
      cov[fun ω ↦ (((lineBbsStep l)^[t] ω x).toNat : ℝ), fun ω ↦ ((ω 0).toNat : ℝ);
        bernoulliHomMeasure ℤ p] = 0) := by
  let μℤ := bernoulliHomMeasure ℤ p
  have hmem0 : ∀ y : ℤ, MemLp (fun ω : ℤ → Bool ↦ ((ω y).toNat : ℝ)) 2 μℤ := fun y ↦
    MemLp.of_bound ((measurable_of_countable fun b : Bool ↦ (b.toNat : ℝ)).comp
      (measurable_pi_apply y)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ by cases ω y <;> norm_num)
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : ℤ ↦ p)).indepFun hx
    rw [← bernoulliHomMeasure_def] at hind
    exact (hind.comp (measurable_of_countable fun b : Bool ↦ (b.toNat : ℝ))
      (measurable_of_countable fun b : Bool ↦ (b.toNat : ℝ))).covariance_eq_zero
      (hmem0 x) (hmem0 0)
  · have hdisj : Disjoint {y : ℤ | y < 0} ({0} : Set ℤ) :=
      Set.disjoint_singleton_right.mpr (by simp)
    have hind := indepFun_domRestrict_bernoulliProdMeasure (fun _ : ℤ ↦ p) hdisj
    rw [← bernoulliHomMeasure_def] at hind
    have hdep : ∀ k : ℕ, ∀ y : ℤ, y < 0 → ∀ ω₁ ω₂ : ℤ → Bool, (∀ z < 0, ω₁ z = ω₂ z) →
        (lineBbsStep l)^[k] ω₁ y = (lineBbsStep l)^[k] ω₂ y := by
      intro k; induction k with
      | zero => exact fun y hy _ _ h ↦ h y hy
      | succ k ih =>
        intro y hy ω₁ ω₂ h
        simp only [Function.iterate_succ_apply', lineBbsStep_def]
        have hw : ∀ R : ℕ, windowLoad l ((lineBbsStep l)^[k] ω₁) y R =
            windowLoad l ((lineBbsStep l)^[k] ω₂) y R := fun R ↦ by
          simp only [windowLoad_def]; congr 3; funext j; exact ih (y - R + j.val) (by omega) ω₁ ω₂ h
        rw [show lineCarrierLoad l ((lineBbsStep l)^[k] ω₁) y =
            lineCarrierLoad l ((lineBbsStep l)^[k] ω₂) y from
            Fin.ext (by simp only [lineCarrierLoad_def, hw]), ih y hy ω₁ ω₂ h]
    let extendL : ({y : ℤ | y < 0} → Bool) → ℤ → Bool := fun u z ↦
      if hz : z < 0 then u ⟨z, hz⟩ else false
    have hmExt : Measurable extendL := Measurable.of_eval fun z ↦ by
      by_cases hz : z < 0
      · simp only [extendL, hz, ↓reduceDIte]; exact measurable_pi_apply _
      · simp [extendL, hz]
    have hmL : Measurable (fun u : {y : ℤ | y < 0} → Bool ↦
        (((lineBbsStep l)^[t] (extendL u) x).toNat : ℝ)) :=
      (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).comp
        (((measurable_pi_apply x).comp ((measurable_lineBbsStep l).iterate t)).comp hmExt)
    have hcomp := hind.comp hmL
      ((measurable_of_countable (fun v : ({0} : Set ℤ) → Bool ↦
          ((v ⟨0, rfl⟩).toNat : ℝ))).comp (measurable_id))
    have hEqL : ((fun u : {y : ℤ | y < 0} → Bool ↦
          (((lineBbsStep l)^[t] (extendL u) x).toNat : ℝ)) ∘
          fun ω ↦ {y : ℤ | y < 0}.domRestrict ω) =
        fun ω ↦ (((lineBbsStep l)^[t] ω x).toNat : ℝ) := funext fun ω ↦ by
      dsimp only [Function.comp_apply]
      congr 2; exact hdep t x hx _ ω fun z hz ↦ by simp [extendL, hz]
    rw [hEqL] at hcomp
    exact hcomp.covariance_eq_zero (MemLp.of_bound ((measurable_of_countable
        (fun b : Bool ↦ (b.toNat : ℝ))).comp
        ((measurable_pi_apply x).comp ((measurable_lineBbsStep l).iterate t))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ by cases (lineBbsStep l)^[t] ω x <;> norm_num))
      (hmem0 0)

/-! ### 4. Generalized Correlation $n$-Independence (`1 ∈ {m, l, i, j}`) and Spohn's Inequality -/

/-- Finite-ring time-averaged generalized energy-current correlation $\mathcal{C}^{m,l,n}_{i,j}(t)$.
-/
noncomputable def finiteRingGenCorr (L m l i j n t : ℕ) (μ : Measure (PeriodicConfig L)) : ℝ :=
  (t : ℝ)⁻¹ * ∑ u ∈ Finset.range t, ∑ x : Fin L,
    cov[fun s ↦ (genCurrent m i ((bbsStep n)^[u] s) x.castSucc : ℝ),
      fun s ↦ (genCurrent l j s 0 : ℝ); μ]

/-- Definitional equality for `BoxBallSystem.finiteRingGenCorr`. -/
lemma finiteRingGenCorr_def (L m l i j n t : ℕ) (μ : Measure (PeriodicConfig L)) :
    finiteRingGenCorr L m l i j n t μ =
      (t : ℝ)⁻¹ * ∑ u ∈ Finset.range t, ∑ x : Fin L,
        cov[fun s ↦ (genCurrent m i ((bbsStep n)^[u] s) x.castSucc : ℝ),
          fun s ↦ (genCurrent l j s 0 : ℝ); μ] := by rfl

private lemma covariance_congr_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X X' Y Y' : Ω → ℝ} (hX : X =ᵐ[μ] X') (hY : Y =ᵐ[μ] Y') :
    cov[X, Y; μ] = cov[X', Y'; μ] := by
  simp_rw [covariance]; rw [integral_congr_ae hX, integral_congr_ae hY]
  refine integral_congr_ae ?_; filter_upwards [hX, hY] with ω h1 h2; rw [h1, h2]

private lemma sum_genCurrent_left_ae_eq (L m i n u : ℕ) (μ : Measure (PeriodicConfig L))
    (hm : m = 1 ∨ i = 1) (hs : ∀ᵐ s ∂μ, 2 * ballCount s ≠ L) :
    (fun s : PeriodicConfig L ↦
        ∑ x : Fin L, (genCurrent m i ((bbsStep n)^[u] s) x.castSucc : ℝ)) =ᵐ[μ]
      fun s ↦ (bbsEnergy (if m = 1 then i else m) s : ℝ) := by
  have hbc : ∀ k (s : PeriodicConfig L),
      2 * ballCount s ≠ L → 2 * ballCount ((bbsStep n)^[k] s) ≠ L := fun k s h ↦ by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply', ballCount_bbsStep]; exact ih
  filter_upwards [hs] with s hs0
  rcases hm with rfl | rfl
  · simp only [↓reduceIte]
    simpa using sum_genCurrent_one_left_iterate_mul i n u hs0 (fun _ ↦ (1 : ℝ))
  · by_cases hm1 : m = 1
    · subst hm1; simp only [↓reduceIte]
      simpa using sum_genCurrent_one_left_iterate_mul 1 n u hs0 (fun _ ↦ (1 : ℝ))
    · simp only [hm1, ↓reduceIte]
      have hcomm : ∀ x : Fin L, genCurrent m 1 ((bbsStep n)^[u] s) x.castSucc =
          genCurrent 1 m ((bbsStep n)^[u] s) x.castSucc :=
        fun x ↦ genCurrent_comm m 1 (hbc u s hs0) x.castSucc
      simp_rw [hcomm]
      simpa using sum_genCurrent_one_left_iterate_mul m n u hs0 (fun _ ↦ (1 : ℝ))

private lemma genCurrent_iterate_bbsStep_one (l i r : ℕ) {L : ℕ} [NeZero L]
    (s : PeriodicConfig L) (y : Fin L) :
    genCurrent l i ((bbsStep 1)^[r] s) y.castSucc =
      genCurrent l i s (y - r • (1 : Fin L)).castSucc := by
  induction r generalizing s y with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply, ih, genCurrent_def, bbsStep_one_comm_bbsStep]
    simp_rw [carrierAt_bbsStep_one_castSucc]
    rw [← genCurrent_def, succ_nsmul, sub_add_eq_sub_sub]

private lemma nsmul_one_fin {L : ℕ} [NeZero L] (x : Fin L) : x.val • (1 : Fin L) = x := by
  rcases x with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul, ih (Nat.lt_of_succ_lt hk)]
    apply Fin.ext
    rcases eq_or_ne L 1 with rfl | hL
    · omega
    · simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hk]

/-- **Section 2.4 ($n$-independence when `1 ∈ {m, l, i, j}`)**: on `PeriodicConfig L` with a
`bbsStep 1`- and `bbsStep n`-invariant probability measure `μ` supported off half-filling,
$\mathcal{C}^{m,l,n}_{i,j}(t)$ is independent of both `n` and `t ≥ 1`. -/
theorem finiteRingGenCorr_indep_of_one_mem (L m l i j n n' t t' : ℕ) [NeZero L]
    (ht : 1 ≤ t) (ht' : 1 ≤ t') (μ : Measure (PeriodicConfig L)) [IsProbabilityMeasure μ]
    (hshift : MeasurePreserving (bbsStep 1) μ μ)
    (hn : MeasurePreserving (bbsStep n) μ μ)
    (hn' : MeasurePreserving (bbsStep n') μ μ)
    (hs : ∀ᵐ s ∂μ, 2 * ballCount s ≠ L)
    (h1 : m = 1 ∨ l = 1 ∨ i = 1 ∨ j = 1) :
    finiteRingGenCorr L m l i j n t μ = finiteRingGenCorr L m l i j n' t' μ := by
  have hconst_left : ∀ k a, 1 ≤ a → (m = 1 ∨ i = 1) →
      finiteRingGenCorr L m l i j k a μ =
        cov[fun s ↦ (bbsEnergy (if m = 1 then i else m) s : ℝ),
          fun s ↦ (genCurrent l j s 0 : ℝ); μ] := fun k a ha hm ↦ by
    rw [finiteRingGenCorr_def]
    have heach : ∀ u : ℕ,
        ∑ x : Fin L, cov[fun s ↦ (genCurrent m i ((bbsStep k)^[u] s) x.castSucc : ℝ),
        fun s ↦ (genCurrent l j s 0 : ℝ); μ] =
        cov[fun s ↦ (bbsEnergy (if m = 1 then i else m) s : ℝ),
          fun s ↦ (genCurrent l j s 0 : ℝ); μ] := fun u ↦ by
      rw [← covariance_fun_sum_left (fun _ ↦ memLp_periodicConfig μ _) (memLp_periodicConfig μ _)]
      exact covariance_congr_ae (sum_genCurrent_left_ae_eq L m i k u μ hm hs)
        Filter.EventuallyEq.rfl
    simp_rw [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    field_simp [ha0]
  have hconst_right : ∀ k a, 1 ≤ a → MeasurePreserving (bbsStep k) μ μ → (l = 1 ∨ j = 1) →
      finiteRingGenCorr L m l i j k a μ =
        cov[fun s ↦ (genCurrent m i s 0 : ℝ),
          fun s ↦ (bbsEnergy (if l = 1 then j else l) s : ℝ); μ] := fun k a ha hmk hl ↦ by
    rw [finiteRingGenCorr_def]
    have hcomm_iter2 : ∀ u r (s : PeriodicConfig L),
        (bbsStep k)^[u] ((bbsStep 1)^[r] s) = (bbsStep 1)^[r] ((bbsStep k)^[u] s) := fun u r ↦ by
      induction r with
      | zero => intro; rfl
      | succ r ih => intro s; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        bbsStep_iterate_bbsStep_one, ih s]
    have heach : ∀ u : ℕ,
        ∑ x : Fin L, cov[fun s ↦ (genCurrent m i ((bbsStep k)^[u] s) x.castSucc : ℝ),
        fun s ↦ (genCurrent l j s 0 : ℝ); μ] =
        cov[fun s ↦ (genCurrent m i s 0 : ℝ),
          fun s ↦ (bbsEnergy (if l = 1 then j else l) s : ℝ); μ] := fun u ↦ by
      have hsh : ∀ x : Fin L,
          cov[fun s ↦ (genCurrent m i ((bbsStep k)^[u] s) x.castSucc : ℝ),
            fun s ↦ (genCurrent l j s 0 : ℝ); μ] =
          cov[fun s ↦ (genCurrent m i ((bbsStep k)^[u] s) 0 : ℝ),
            fun s ↦ (genCurrent l j s (-x).castSucc : ℝ); μ] := fun x ↦ by
        have hmp := (hshift.iterate (-x : Fin L).val).hasLaw.covariance_fun_comp
          (measurable_of_countable
            (fun s ↦ (genCurrent m i ((bbsStep k)^[u] s) 0 : ℝ))).aemeasurable
          (measurable_of_countable (fun s ↦ (genCurrent l j s (-x).castSucc : ℝ))).aemeasurable
        rw [← hmp]
        congr 1 <;> funext s
        · rw [show (0 : Fin (L + 1)) = (0 : Fin L).castSucc from rfl, hcomm_iter2,
            genCurrent_iterate_bbsStep_one, nsmul_one_fin, zero_sub, neg_neg]
        · rw [show (0 : Fin (L + 1)) = (0 : Fin L).castSucc from rfl,
            genCurrent_iterate_bbsStep_one, nsmul_one_fin, sub_self]
      simp_rw [hsh]
      rw [Fintype.sum_equiv (Equiv.neg (Fin L)) _ (fun x ↦
          cov[fun s ↦ (genCurrent m i ((bbsStep k)^[u] s) 0 : ℝ),
            fun s ↦ (genCurrent l j s x.castSucc : ℝ); μ]) (fun x ↦ by simp),
        ← covariance_fun_sum_right (fun _ ↦ memLp_periodicConfig μ _) (memLp_periodicConfig μ _)]
      have hE_ae : (fun s : PeriodicConfig L ↦ ∑ x : Fin L, (genCurrent l j s x.castSucc : ℝ)) =ᵐ[μ]
          fun s ↦ (bbsEnergy (if l = 1 then j else l) ((bbsStep k)^[u] s) : ℝ) := by
        have h1 := sum_genCurrent_left_ae_eq L l j k 0 μ hl hs
        have h2 : (fun s : PeriodicConfig L ↦ (bbsEnergy (if l = 1 then j else l) s : ℝ)) =ᵐ[μ]
            fun s ↦ (bbsEnergy (if l = 1 then j else l) ((bbsStep k)^[u] s) : ℝ) := by
          filter_upwards [hs] with s hs0
          have hiter : ∀ r, bbsEnergy (if l = 1 then j else l) ((bbsStep k)^[r] s) =
              bbsEnergy (if l = 1 then j else l) s ∧ 2 * ballCount ((bbsStep k)^[r] s) ≠ L := by
            intro r; induction r with
            | zero => exact ⟨rfl, hs0⟩
            | succ r ih =>
              rw [Function.iterate_succ_apply']
              exact ⟨(bbsEnergy_bbsStep k _ ih.2).trans ih.1, by rw [ballCount_bbsStep]; exact ih.2⟩
          exact congrArg Nat.cast (hiter u).1.symm
        exact h1.trans h2
      rw [covariance_congr_ae Filter.EventuallyEq.rfl hE_ae]
      exact (hmk.iterate u).hasLaw.covariance_fun_comp
        (measurable_of_countable (fun s ↦ (genCurrent m i s 0 : ℝ))).aemeasurable
        (measurable_of_countable (fun s ↦ (bbsEnergy (if l = 1 then j else l) s : ℝ))).aemeasurable
    simp_rw [heach, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    field_simp [ha0]
  rcases h1 with hm | hl | hi | hj
  · rw [hconst_left n t ht (Or.inl hm), hconst_left n' t' ht' (Or.inl hm)]
  · rw [hconst_right n t ht hn (Or.inl hl), hconst_right n' t' ht' hn' (Or.inl hl)]
  · rw [hconst_left n t ht (Or.inr hi), hconst_left n' t' ht' (Or.inr hi)]
  · rw [hconst_right n t ht hn (Or.inr hj), hconst_right n' t' ht' hn' (Or.inr hj)]

/-- **Spohn's general equal-time vs time-averaged variance inequality**:
`Var[t⁻¹ ∑_{s < t} J ∘ T^[s]; μ] ≤ Var[J; μ]`. -/
theorem variance_timeAvg_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ) {J : Ω → ℝ} (hJ : MemLp J 2 μ)
    {t : ℕ} (ht : 1 ≤ t) :
    Var[fun ω ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, J (T^[s] ω); μ] ≤ Var[J; μ] := by
  let Javg : Ω → ℝ := fun ω ↦ (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, J (T^[s] ω)
  have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  have hTs : ∀ s, MeasurePreserving (T^[s]) μ μ := fun s ↦ hT.iterate s
  have hJs : ∀ s, MemLp (fun ω ↦ J (T^[s] ω)) 2 μ := fun s ↦ hJ.comp_measurePreserving (hTs s)
  have hJavg_Lp : MemLp Javg 2 μ := (memLp_finsetSum _ fun s _ ↦ hJs s).const_mul _
  have hmean_s : ∀ s, μ[fun ω ↦ J (T^[s] ω)] = μ[J] := fun s ↦ by
    have h1 := integral_map (hTs s).measurable.aemeasurable
      (by rw [(hTs s).map_eq]; exact hJ.aestronglyMeasurable)
    rw [(hTs s).map_eq] at h1; exact h1.symm
  have hmean : μ[Javg] = μ[J] := by
    dsimp only [Javg]
    rw [integral_const_mul, integral_finsetSum _ fun s _ ↦ (hJs s).integrable one_le_two]
    simp_rw [hmean_s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ht0]
  have hvar_s : ∀ s, ∫ ω, (J (T^[s] ω) - μ[J]) ^ 2 ∂μ = Var[J; μ] := fun s ↦ by
    have h := (hTs s).variance_fun_comp hJ.aemeasurable
    rw [← h, variance_eq_integral (hJs s).aemeasurable, hmean_s]
  rw [variance_eq_integral hJavg_Lp.aemeasurable, hmean]
  have hpt : ∀ ω, (Javg ω - μ[J]) ^ 2 ≤
      (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, (J (T^[s] ω) - μ[J]) ^ 2 := fun ω ↦ by
    have hdiff : Javg ω - μ[J] = (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, (J (T^[s] ω) - μ[J]) := by
      dsimp only [Javg]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_sub]; field_simp [ht0]
    rw [hdiff, mul_pow]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun s ↦ J (T^[s] ω) - μ[J])
    rw [Finset.card_range] at hcs
    calc (t : ℝ)⁻¹ ^ 2 * (∑ s ∈ Finset.range t, (J (T^[s] ω) - μ[J])) ^ 2
        ≤ (t : ℝ)⁻¹ ^ 2 * ((t : ℝ) * ∑ s ∈ Finset.range t, (J (T^[s] ω) - μ[J]) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, (J (T^[s] ω) - μ[J]) ^ 2 := by field_simp [ht0]
  calc ∫ ω, (Javg ω - μ[J]) ^ 2 ∂μ
      ≤ ∫ ω, (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, (J (T^[s] ω) - μ[J]) ^ 2 ∂μ :=
        integral_mono ((hJavg_Lp.sub (memLp_const _)).integrable_sq)
          ((integrable_finsetSum _ fun s _ ↦
            ((hJs s).sub (memLp_const _)).integrable_sq).const_mul _) hpt
    _ = (t : ℝ)⁻¹ * ∑ s ∈ Finset.range t, ∫ ω, (J (T^[s] ω) - μ[J]) ^ 2 ∂μ := by
        rw [integral_const_mul, integral_finsetSum (f := fun s ω ↦ (J (T^[s] ω) - μ[J]) ^ 2) _
          fun s _ ↦ ((hJs s).sub (memLp_const _)).integrable_sq]
    _ = Var[J; μ] := by
        simp_rw [hvar_s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ht0]

/-- Spatially integrated periodic ball current $J(s) = \sum_x j^{(l)}(x)(s)$. -/
def totalBallCurrent (l L : ℕ) (s : PeriodicConfig L) : ℝ :=
  ∑ x : Fin L, ringCurrent l 0 x s

/-- Definitional equality for `BoxBallSystem.totalBallCurrent`. -/
lemma totalBallCurrent_def (l L : ℕ) (s : PeriodicConfig L) :
    totalBallCurrent l L s = ∑ x : Fin L, ringCurrent l 0 x s := by rfl

/-- Scaled equal-time current variance $f_L = L^{-1} \mathrm{Var}[J; \mu]$ (`eq:fdef`). -/
noncomputable def ringF (l L : ℕ) (μ : Measure (PeriodicConfig L)) : ℝ :=
  (L : ℝ)⁻¹ * Var[totalBallCurrent l L; μ]

/-- Definitional equality for `BoxBallSystem.ringF`. -/
lemma ringF_def (l L : ℕ) (μ : Measure (PeriodicConfig L)) :
    ringF l L μ = (L : ℝ)⁻¹ * Var[totalBallCurrent l L; μ] := by rfl

/-- Finite-horizon finite-ring Drude weight
$D_{L,t} = L^{-1} \mathrm{Var}[t^{-1} \sum_{s < t} J(T_n^s \cdot); \mu]$. -/
noncomputable def ringD (l n L t : ℕ) (μ : Measure (PeriodicConfig L)) : ℝ :=
  (L : ℝ)⁻¹ * Var[fun s ↦ (t : ℝ)⁻¹ * ∑ u ∈ Finset.range t,
    totalBallCurrent l L ((bbsStep n)^[u] s); μ]

/-- Definitional equality for `BoxBallSystem.ringD`. -/
lemma ringD_def (l n L t : ℕ) (μ : Measure (PeriodicConfig L)) :
    ringD l n L t μ = (L : ℝ)⁻¹ * Var[fun s ↦ (t : ℝ)⁻¹ * ∑ u ∈ Finset.range t,
      totalBallCurrent l L ((bbsStep n)^[u] s); μ] := by rfl

/-- Equal-time covariance expansion `eq:fdef` (line 1130). -/
theorem ringF_eq_sum_cov (l L : ℕ) [NeZero L] (p : unitInterval) :
    ringF l L (bernoulliHomMeasure (Fin L) p) =
      ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 0; bernoulliHomMeasure (Fin L) p] := by
  let μ := bernoulliHomMeasure (Fin L) p
  change ringF l L μ = ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 0; μ]
  have hshift_sum : ∀ y : Fin L, ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 y; μ] =
      ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 0; μ] := fun y ↦ by
    have hstep : ∀ z : Fin L, ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 (z + 1); μ] =
        ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 z; μ] := fun z ↦ by
      rw [Finset.sum_congr rfl fun x _ ↦ cov_ringCurrent_shift_invariant l 0 0 L p x z]
      exact Fintype.sum_equiv (Equiv.subRight 1) _ _ fun _ ↦ rfl
    have hgen : ∀ k : ℕ, ∀ hk : k < L,
        ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 ⟨k, hk⟩; μ] =
          ∑ x : Fin L, cov[ringCurrent l 0 x, ringCurrent l 0 0; μ] := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ rfl
      | succ k ih =>
        intro hk
        have h1 : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin L) + 1 = ⟨k + 1, hk⟩ := Fin.ext (by
          have : 2 ≤ L := by omega
          simp [Fin.add_def, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hk])
        rw [← h1, hstep, ih (Nat.lt_of_succ_lt hk)]
    exact hgen y.val y.isLt
  rw [ringF_def, show totalBallCurrent l L = ∑ x : Fin L, ringCurrent l 0 x from
      funext fun s ↦ by simp [totalBallCurrent_def],
    variance_sum (fun _ ↦ memLp_periodicConfig μ _), Finset.sum_comm]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  simp_rw [hshift_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL0]

/-- **Spohn's inequality (`f ≥ D`, Sec. 2.7, line 1139)** on `PeriodicConfig L`. -/
theorem spohn_ineq (l n L t : ℕ) (ht : 1 ≤ t) (p : unitInterval) :
    ringD l n L t (bernoulliHomMeasure (Fin L) p) ≤
      ringF l L (bernoulliHomMeasure (Fin L) p) := by
  rw [ringD_def, ringF_def]
  exact mul_le_mul_of_nonneg_left (variance_timeAvg_le (measurePreserving_bbsStep n L p)
    (memLp_periodicConfig _ _) ht) (inv_nonneg.mpr (Nat.cast_nonneg L))

/-- **Equality $f_L = D_{L,t} = p(1 - p)$ for $l = 1$** (`Table 3`, lines 1147 and 1161). -/
theorem ringD_eq_ringF_one (n L t : ℕ) [NeZero L] (ht : 1 ≤ t) (p : unitInterval) :
    ringD 1 n L t (bernoulliHomMeasure (Fin L) p) =
        ringF 1 L (bernoulliHomMeasure (Fin L) p) ∧
      ringF 1 L (bernoulliHomMeasure (Fin L) p) = (p : ℝ) * (1 - p) := by
  have hL : 1 ≤ L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hJ_eq : ∀ s : PeriodicConfig L, totalBallCurrent 1 L s = (ballCount s : ℝ) := fun s ↦ by
    rw [totalBallCurrent_def]
    simp_rw [ringCurrent_def, Function.iterate_zero_apply, bbsCarrierLoad_def, carrierAt_one hL]
    have hshift : ∀ x : Fin L,
        ((CrystalElem.boolEquiv.symm (s ⟨(x.val + L - 1) % L, Nat.mod_lt _ hL⟩)).val₁ : ℝ) =
          ((s (x - 1)).toNat : ℝ) := fun x ↦ by
      rw [← bbsStep_one_eq_shift hL s x, bbsStep_one_apply s x]
      cases s (x - 1) <;> rfl
    simp_rw [Fin.val_castSucc, hshift]
    have hsum : ∑ x : Fin L, ((s (x - 1)).toNat : ℝ) = ∑ x : Fin L, ((s x).toNat : ℝ) := by
      simpa [Equiv.subRight_apply] using
        (Equiv.subRight (1 : Fin L)).sum_comp (fun x : Fin L ↦ ((s x).toNat : ℝ))
    rw [hsum, ballCount_def]; push_cast; rfl
  have hinv : ∀ u s, totalBallCurrent 1 L ((bbsStep n)^[u] s) = totalBallCurrent 1 L s :=
      fun u s ↦ by
    rw [hJ_eq, hJ_eq]; induction u with
    | zero => rfl
    | succ u ih => rw [Function.iterate_succ_apply', ballCount_bbsStep, ih]
  have hD_eq : ringD 1 n L t (bernoulliHomMeasure (Fin L) p) =
      ringF 1 L (bernoulliHomMeasure (Fin L) p) := by
    rw [ringD_def, ringF_def]; congr 2
    have ht0 : (t : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    rw [show (fun s ↦ (t : ℝ)⁻¹ * ∑ u ∈ Finset.range t, totalBallCurrent 1 L ((bbsStep n)^[u] s)) =
        totalBallCurrent 1 L from funext fun s ↦ by
      simp_rw [hinv _ s, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [ht0]]
  refine ⟨hD_eq, ?_⟩
  let μ := bernoulliHomMeasure (Fin L) p
  rw [ringF_def, show totalBallCurrent 1 L = ∑ x : Fin L, fun s ↦ ((s x).toNat : ℝ) from
      funext fun s ↦ by rw [hJ_eq, ballCount_def]; simp,
    IndepFun.variance_sum (fun _ _ ↦ memLp_periodicConfig μ _) (fun i _ j _ hij ↦ by
      have hind := (iIndepFun_eval_bernoulliProdMeasure (fun _ : Fin L ↦ p)).indepFun hij
      rw [← bernoulliHomMeasure_def] at hind
      exact hind.comp (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ)))
        (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))))]
  have hvar_x : ∀ x : Fin L, Var[fun s : PeriodicConfig L ↦ ((s x).toNat : ℝ); μ] =
      (p : ℝ) * (1 - p) := fun x ↦ by
    have hlaw_b : HasLaw (fun s : PeriodicConfig L ↦ s x) (bernoulliMeasure true false p) μ :=
      ⟨(measurable_pi_apply x).aemeasurable, by
        dsimp only [μ]; rw [bernoulliHomMeasure_def]; exact map_eval_bernoulliProdMeasure _ x⟩
    have hcast : HasLaw (fun b : Bool ↦ (b.toNat : ℝ)) Ber((1 : ℝ), 0, p)
        (bernoulliMeasure true false p) :=
      ⟨(measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))).aemeasurable, by
        simp [map_bernoulliMeasure' true false
          (measurable_of_countable (fun b : Bool ↦ (b.toNat : ℝ))) p]⟩
    exact TauCeti.Probability.variance_of_hasLaw_bernoulliMeasure (hcast.comp hlaw_b)
  simp_rw [hvar_x, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  field_simp [hL0]

end BoxBallSystem

end Papers.arxiv_2201_13126
