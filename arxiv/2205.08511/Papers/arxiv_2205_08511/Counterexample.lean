module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, "A counterexample of two
   Romanov type conjectures", arXiv:2205.08511, https://arxiv.org/abs/2205.08511. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_08511.Defs
public import Papers.arxiv_2205_08511.DensityAndConjectures
public import Papers.arxiv_2205_08511.DingSetup

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Papers.arxiv_2205_08511.AsymptoticUpperBound
import Papers.arxiv_2205_08511.LowerBound
import Papers.arxiv_2205_08511.UpperBound

/-!
# Simultaneous Disproof of Chen's Conjectures, Zero-Exponent Invariance, and Sparse Open Cases

Combines the lower-bound and upper-bound estimates for Yuchen Ding's construction to establish the
main disproofs of Chen's two Romanov-type conjectures, proves invariance of both the counterexample
and Ding's open problem under including $0$ in the exponent set ($\mathbb{N}$ vs $\mathbb{Z}_+$),
and resolves the $o(\log x)$ sparse regime of Ding's open question together with hypothesis
sharpness and non-vacuity:

1. **Simultaneous counterexample and unconditional disproofs**: Ding's sets
   $\mathscr{A} = \mathbb{Z}_+$ and $\mathscr{B} = \bigcup_{t \ge 1} \mathscr{B}_t$ satisfy
   $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ eventually for every $c \in \mathbb{R}$, yet
   $\mathscr{C} = 2^{\mathscr{A}} + \mathscr{B}$ has asymptotic natural density $0$ (hence both
   lower asymptotic density $0$ and upper natural density $0$), refuting both of Chen's conjectures
   in their real-variable and natural-number formulations.
2. **Upper bound on $\mathscr{B}(x)$ and zero-exponent invariance**: $\mathscr{B}(x) =
   O\bigl(x / \sqrt{\log \log x}\bigr) = o(x)$, so $\mathscr{B}$ itself has asymptotic density $0$,
   and enlarging the exponent set from $\mathbb{Z}_+$ to $\mathbb{N} = \{0, 1, 2, \dots\}$ preserves
   the $O\bigl(x / \log \log \log x\bigr)$ bound and zero asymptotic density of
   $2^{\mathbb{N}} + \mathscr{B}$.
3. **Ding's open question — invariance, sparse resolution, non-vacuity, and sharpness**: equivalence
   of `Papers.arxiv_2205_08511.DingOpenQuestion` between $2^{\mathbb{Z}_+} + B$ and
   $2^{\mathbb{N}} + B$, unconditional proof of $\limsup_{x \to \infty} C(x) / B(x) = \infty$
   whenever $B \subseteq [1, \infty)$ is nonempty with $B(x) = o(\log x)$ (in particular for every
   finite nonempty $B$), non-vacuity witness for the standing hypotheses at $B = \{1\}$, and
   sharpness of `B.Nonempty` witnessed at $B = \emptyset$.

## Main declarations

* Simultaneous counterexample & disproofs of Chen's conjectures:
  `Papers.arxiv_2205_08511.dingCounterexample_simultaneous`,
  `Papers.arxiv_2205_08511.exists_simultaneous_counterexample_chenConjectures`,
  `Papers.arxiv_2205_08511.not_chenConjectureA`,
  `Papers.arxiv_2205_08511.not_chenConjectureB`,
  `Papers.arxiv_2205_08511.not_chenConjectureA_and_not_chenConjectureB`,
  `Papers.arxiv_2205_08511.not_forall_pos_lowerAsymptoticDensity_of_eventually_nat`,
  `Papers.arxiv_2205_08511.not_forall_pos_upperNaturalDensity_of_infinite_nat`.
* Upper bound on $\mathscr{B}$ & zero-exponent ($0 \in \mathbb{N}$) invariance:
  `Papers.arxiv_2205_08511.posCount_dingSetB_le_div_oddPrimorial_add_dingTower`,
  `Papers.arxiv_2205_08511.posCount_dingSetB_isBigO_div_sqrt_log_log`,
  `Papers.arxiv_2205_08511.posCount_dingSetB_isLittleO_self`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_dingSetB_zero`,
  `Papers.arxiv_2205_08511.romanovSumset_univ_eq_union`,
  `Papers.arxiv_2205_08511.posCount_image_one_add_le`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_univ_le`,
  `Papers.arxiv_2205_08511.not_posCount_romanovSumset_univ_le_singleton_zero`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_univ_dingSetB_isBigO_div_log_log_log`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_univ_dingSetB_isLittleO_self`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_romanovSumset_univ_dingSetB_zero`,
  `Papers.arxiv_2205_08511.lowerAsymptoticDensity_romanovSumset_univ_dingSetB_eq_zero`,
  `Papers.arxiv_2205_08511.upperNaturalDensity_romanovSumset_univ_dingSetB_eq_zero`.
* Ding's open question — invariance, sparse case, non-vacuity & sharpness:
  `Papers.arxiv_2205_08511.limsup_posCount_romanovSumset_univ_div_eq_top_iff`,
  `Papers.arxiv_2205_08511.dingOpenQuestion_iff_univ`,
  `Papers.arxiv_2205_08511.eventually_half_log_le_posCount_romanovSumset`,
  `Papers.arxiv_2205_08511.limsup_romanovSumset_div_eq_top_of_isLittleO_log`,
  `Papers.arxiv_2205_08511.limsup_romanovSumset_div_eq_top_of_finite`,
  `Papers.arxiv_2205_08511.exists_dingOpenQuestion_hypotheses`,
  `Papers.arxiv_2205_08511.limsup_romanovSumset_empty_div_eq_zero`,
  `Papers.arxiv_2205_08511.not_dingOpenQuestion_without_nonempty`.

## Source correspondence

Corresponds to `main.tex`:
* , , and lines 97–106, 110–174 (simultaneous counterexample disproving both
  of Chen's conjectures):
  `Papers.arxiv_2205_08511.dingCounterexample_simultaneous`,
  `Papers.arxiv_2205_08511.exists_simultaneous_counterexample_chenConjectures`,
  `Papers.arxiv_2205_08511.not_chenConjectureA`,
  `Papers.arxiv_2205_08511.not_chenConjectureB`,
  `Papers.arxiv_2205_08511.not_chenConjectureA_and_not_chenConjectureB`,
  `Papers.arxiv_2205_08511.not_forall_pos_lowerAsymptoticDensity_of_eventually_nat`,
  `Papers.arxiv_2205_08511.not_forall_pos_upperNaturalDensity_of_infinite_nat`.
* Lines 111–113 and 168–173 (density of $\mathscr{B}$ and invariance between $2^{\mathbb{Z}_+}$ and
  $2^{\mathbb{N}}$):
  `Papers.arxiv_2205_08511.posCount_dingSetB_le_div_oddPrimorial_add_dingTower`,
  `Papers.arxiv_2205_08511.posCount_dingSetB_isBigO_div_sqrt_log_log`,
  `Papers.arxiv_2205_08511.posCount_dingSetB_isLittleO_self`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_dingSetB_zero`,
  `Papers.arxiv_2205_08511.romanovSumset_univ_eq_union`,
  `Papers.arxiv_2205_08511.posCount_image_one_add_le`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_univ_le`,
  `Papers.arxiv_2205_08511.not_posCount_romanovSumset_univ_le_singleton_zero`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_univ_dingSetB_isBigO_div_log_log_log`,
  `Papers.arxiv_2205_08511.posCount_romanovSumset_univ_dingSetB_isLittleO_self`,
  `Papers.arxiv_2205_08511.hasAsymptoticDensity_romanovSumset_univ_dingSetB_zero`,
  `Papers.arxiv_2205_08511.lowerAsymptoticDensity_romanovSumset_univ_dingSetB_eq_zero`,
  `Papers.arxiv_2205_08511.upperNaturalDensity_romanovSumset_univ_dingSetB_eq_zero`.
* Lines 180–182 (open question on $\limsup_{x \to \infty} \mathscr{C}(x) / \mathscr{B}(x)$
  under $\mathscr{B}(x) = O(x / \log x)$):
  `Papers.arxiv_2205_08511.limsup_posCount_romanovSumset_univ_div_eq_top_iff`,
  `Papers.arxiv_2205_08511.dingOpenQuestion_iff_univ`,
  `Papers.arxiv_2205_08511.eventually_half_log_le_posCount_romanovSumset`,
  `Papers.arxiv_2205_08511.limsup_romanovSumset_div_eq_top_of_isLittleO_log`,
  `Papers.arxiv_2205_08511.limsup_romanovSumset_div_eq_top_of_finite`,
  `Papers.arxiv_2205_08511.exists_dingOpenQuestion_hypotheses`,
  `Papers.arxiv_2205_08511.limsup_romanovSumset_empty_div_eq_zero`,
  `Papers.arxiv_2205_08511.not_dingOpenQuestion_without_nonempty`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_08511

open Filter Set
open scoped Topology Asymptotics

/-! ### Part 1: Simultaneous counterexample and unconditional disproofs of Chen's conjectures -/

section SimultaneousCounterexample

/-- Ding's sets $\mathscr{A} = [1, \infty)$ and $\mathscr{B} = \bigcup_{t \ge 1} \mathscr{B}_t$
consist of positive integers, satisfy $\mathscr{A}(\log x / \log 2)\mathscr{B}(x) > c x$ eventually
for every real constant $c$, and yet their Romanov sumset $2^{\mathscr{A}} + \mathscr{B}$ has
asymptotic natural density $0$ (and hence both lower asymptotic density $0$ and upper natural
density $0$). -/
theorem dingCounterexample_simultaneous :
    dingSetA ⊆ Set.Ici 1 ∧
      dingSetB ⊆ Set.Ici 1 ∧
      (∀ c : ℝ, ∀ᶠ x : ℝ in Filter.atTop,
        c * x < (posCount dingSetA (Real.log x / Real.log 2) : ℝ) * (posCount dingSetB x : ℝ)) ∧
      ProbabilityTheory.HasAsymptoticDensity (romanovSumset dingSetA dingSetB) 0 ∧
      ProbabilityTheory.lowerAsymptoticDensity (romanovSumset dingSetA dingSetB) = 0 ∧
      Dynamics.upperNaturalDensity (romanovSumset dingSetA dingSetB) = 0 := by
  rw [← dingSetC_def]
  exact ⟨dingSetA_subset_Ici_one, dingSetB_subset_Ici_one,
    eventually_lt_posCount_dingSetA_mul_dingSetB, hasAsymptoticDensity_dingSetC_zero,
    lowerAsymptoticDensity_dingSetC_eq_zero, upperNaturalDensity_dingSetC_eq_zero⟩

/-- Existence of a single pair of positive-integer sets $(A, B)$ simultaneously satisfying the
eventual and frequent product-growth hypotheses of both of Chen's Romanov-type conjectures while
having neither positive lower asymptotic density nor positive upper natural density for
$2^A + B$. -/
theorem exists_simultaneous_counterexample_chenConjectures :
    ∃ A B : Set ℕ,
      A ⊆ Set.Ici 1 ∧
        B ⊆ Set.Ici 1 ∧
        (∃ c > (0 : ℝ), ∀ᶠ x : ℝ in Filter.atTop,
          c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) ∧
        (∃ c > (0 : ℝ), ∃ᶠ x : ℝ in Filter.atTop,
          c * x < (posCount A (Real.log x / Real.log 2) : ℝ) * (posCount B x : ℝ)) ∧
        ¬ (0 < ProbabilityTheory.lowerAsymptoticDensity (romanovSumset A B)) ∧
        ¬ (0 < Dynamics.upperNaturalDensity (romanovSumset A B)) := by
  refine ⟨dingSetA, dingSetB, dingSetA_subset_Ici_one, dingSetB_subset_Ici_one,
    ⟨1, zero_lt_one, eventually_lt_posCount_dingSetA_mul_dingSetB 1⟩,
    ⟨1, zero_lt_one, frequently_lt_posCount_dingSetA_mul_dingSetB 1⟩, ?_, ?_⟩
  · rw [← dingSetC_def, lowerAsymptoticDensity_dingSetC_eq_zero]; exact lt_irrefl 0
  · rw [← dingSetC_def, upperNaturalDensity_dingSetC_eq_zero]; exact lt_irrefl 0

/-- Unconditional disproof of Chen's first Romanov-type conjecture (`ChenConjectureA`). -/
theorem not_chenConjectureA : ¬ ChenConjectureA := by
  rw [chenConjectureA_iff]
  intro h
  have hpos := h dingSetA dingSetB dingSetA_subset_Ici_one dingSetB_subset_Ici_one
    ⟨1, zero_lt_one, eventually_lt_posCount_dingSetA_mul_dingSetB 1⟩
  rw [← dingSetC_def, lowerAsymptoticDensity_dingSetC_eq_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Unconditional disproof of Chen's second Romanov-type conjecture (`ChenConjectureB`). -/
theorem not_chenConjectureB : ¬ ChenConjectureB := by
  rw [chenConjectureB_iff]
  intro h
  have hpos := h dingSetA dingSetB dingSetA_subset_Ici_one dingSetB_subset_Ici_one
    ⟨1, zero_lt_one, frequently_lt_posCount_dingSetA_mul_dingSetB 1⟩
  rw [← dingSetC_def, upperNaturalDensity_dingSetC_eq_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Joint unconditional disproof of both of Chen's Romanov-type conjectures. -/
theorem not_chenConjectureA_and_not_chenConjectureB : ¬ ChenConjectureA ∧ ¬ ChenConjectureB :=
  ⟨not_chenConjectureA, not_chenConjectureB⟩

/-- Standalone disproof of the natural-number formulation of Chen's first Romanov-type conjecture:
it is not the case that for all $A, B \subseteq [1, \infty)$, eventual product growth
$A(\log n / \log 2) B(n) > c n$ over $n \in \mathbb{N}$ implies positive lower asymptotic density
for $2^A + B$. -/
theorem not_forall_pos_lowerAsymptoticDensity_of_eventually_nat :
    ¬ ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
          c * (n : ℝ) <
            (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) * (posCount B (n : ℝ) : ℝ)) →
        0 < ProbabilityTheory.lowerAsymptoticDensity (romanovSumset A B) :=
  mt chenConjectureA_iff_nat.mpr not_chenConjectureA

/-- Standalone disproof of the natural-number formulation of Chen's second Romanov-type conjecture:
it is not the case that for all $A, B \subseteq [1, \infty)$, having infinitely many positive
integers $n$ with $A(\log n / \log 2) B(n) > c n$ implies positive upper natural density for
$2^A + B$. -/
theorem not_forall_pos_upperNaturalDensity_of_infinite_nat :
    ¬ ∀ A B : Set ℕ, A ⊆ Set.Ici 1 → B ⊆ Set.Ici 1 →
        (∃ c > (0 : ℝ),
          {n : ℕ | 0 < n ∧ c * (n : ℝ) <
            (posCount A (Real.log (n : ℝ) / Real.log 2) : ℝ) *
              (posCount B (n : ℝ) : ℝ)}.Infinite) →
        0 < Dynamics.upperNaturalDensity (romanovSumset A B) :=
  mt chenConjectureB_iff_nat_infinite.mpr not_chenConjectureB

end SimultaneousCounterexample

/-! ### Part 2: Upper bound on $\mathscr{B}(x)$ and zero-exponent invariance -/

section ZeroExponentInvariance

private lemma card_Icc_filter_dvd_le_div (N : ℕ) {d : ℕ} (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card ≤ N / d := by
  have hmaps : ∀ b ∈ (Finset.Icc 1 N).filter (d ∣ ·), b / d ∈ Finset.Icc 1 (N / d) := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨q, rfl⟩ := hb.2
    have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun hq0 ↦ by simp [hq0] at hb
    rw [Finset.mem_Icc, Nat.mul_div_cancel_left q hd]
    exact ⟨hq_pos, (Nat.le_div_iff_mul_le hd).mpr (by simpa only [mul_comm] using hb.1.2)⟩
  have hinj : Set.InjOn (· / d) ((Finset.Icc 1 N).filter (d ∣ ·)) := by
    intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at hb₁ hb₂
    dsimp only at heq
    rw [← Nat.mul_div_cancel' hb₁.2, ← Nat.mul_div_cancel' hb₂.2, heq]
  calc ((Finset.Icc 1 N).filter (d ∣ ·)).card
      ≤ (Finset.Icc 1 (N / d)).card := Finset.card_le_card_of_injOn (· / d) hmaps hinj
    _ = N / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]

/-- Block-structure upper bound on $\mathscr{B}(x)$: for every $x \ge 65536$ (so $j(x) \ge 2$),
every $b \in \mathscr{B}$ with $b \le x$ either lies in $\mathscr{B}_{j(x)} \cup
\mathscr{B}_{j(x)-1}$ (hence is divisible by $d_{j(x)-1}$) or satisfies
$b < 2^{2^{(j(x)-1)^2}}$, giving
$\mathscr{B}(x) \le \lfloor x \rfloor_+ / d_{j(x)-1} + 2^{2^{(j(x)-1)^2}}$. -/
theorem posCount_dingSetB_le_div_oddPrimorial_add_dingTower {x : ℝ} (hx : 65536 ≤ x) :
    posCount dingSetB x ≤
      ⌊x⌋₊ / oddPrimorial (dingIndex x - 1) + dingTower (dingIndex x - 1) := by
  classical
  let j := dingIndex x
  have hx0 : 0 ≤ x := by linarith
  let N := ⌊x⌋₊
  let d := oddPrimorial (j - 1)
  let M := dingTower (j - 1)
  have hlt_next : x < (dingTower (j + 1) : ℝ) := lt_dingTower_dingIndex_add_one x
  have hsub : (Finset.Icc 1 N).filter (· ∈ dingSetB) ⊆
      (Finset.Icc 1 N).filter (d ∣ ·) ∪ Finset.Ico 1 M := by
    intro b hb
    rw [Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨t, _, hbt⟩ := mem_dingSetB_iff.mp hb.2
    obtain ⟨_, hdvd, hlo, hhi⟩ := mem_dingBlock_iff.mp hbt
    have hb_le_x : (b : ℝ) ≤ x := (Nat.cast_le.mpr hb.1.2).trans (Nat.floor_le hx0)
    have ht_le_j : t ≤ j := by
      have htow_lt : (dingTower t : ℝ) < (dingTower (j + 1) : ℝ) :=
        ((Nat.cast_le.mpr hlo).trans hb_le_x).trans_lt hlt_next
      have hlt_succ : t < j + 1 := strictMono_dingTower.lt_iff_lt.mp (Nat.cast_lt.mp htow_lt)
      omega
    rw [Finset.mem_union]
    rcases le_or_gt (j - 1) t with hjt | htl
    · exact Or.inl (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr hb.1, dvd_trans (dvd_oddPrimorial_of_le hjt) hdvd⟩)
    · exact Or.inr (Finset.mem_Ico.mpr ⟨hb.1.1,
        hhi.trans_le (strictMono_dingTower.monotone (by omega : t + 1 ≤ j - 1))⟩)
  rw [posCount_eq_card_filter]
  calc ((Finset.Icc 1 N).filter (· ∈ dingSetB)).card
      ≤ ((Finset.Icc 1 N).filter (d ∣ ·) ∪ Finset.Ico 1 M).card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 N).filter (d ∣ ·)).card + (Finset.Ico 1 M).card := Finset.card_union_le _ _
    _ ≤ N / d + (M - 1) :=
        Nat.add_le_add (card_Icc_filter_dvd_le_div N (oddPrimorial_pos (j - 1)))
          (by rw [Nat.card_Ico])
    _ ≤ N / d + M := Nat.add_le_add_left (Nat.sub_le M 1) _

/-- Quantitative upper bound on Ding's set $\mathscr{B}$:
$\mathscr{B}(x) = O\bigl(x / \sqrt{\log \log x}\bigr)$ as $x \to \infty$. -/
theorem posCount_dingSetB_isBigO_div_sqrt_log_log :
    (fun x : ℝ ↦ (posCount dingSetB x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.sqrt (Real.log (Real.log x))) := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop (65536 : ℝ),
    tendsto_dingIndex_atTop.eventually (Filter.eventually_ge_atTop 5),
    Filter.eventually_ge_atTop (Real.exp (Real.exp 1))] with x hx hj5 hll
  let j := dingIndex x
  let d := oddPrimorial (j - 1)
  have hx_pos : 0 < x := by linarith
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hll
  have hlogx_pos : 0 < Real.log x := (Real.exp_pos 1).trans_le hlogx_ge_e
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
  have hs_pos : 0 < Real.sqrt (Real.log (Real.log x)) := Real.sqrt_pos.mpr (by linarith)
  have hd_gt_j : j < d := by
    have hdvd : oddPrime (j - 1) ∣ d := (oddPrime_dvd_oddPrimorial_iff (by omega)).mpr le_rfl
    have hle : oddPrime (j - 1) ≤ d := Nat.le_of_dvd (oddPrimorial_pos (j - 1)) hdvd
    have hadd := add_two_le_oddPrime (j - 1)
    omega
  have hs_lt_d : Real.sqrt (Real.log (Real.log x)) < (d : ℝ) :=
    (sqrt_log_log_lt_dingIndex hj5).trans (by exact_mod_cast hd_gt_j)
  have hd_pos : (0 : ℝ) < (d : ℝ) := hs_pos.trans hs_lt_d
  have hdiv_fl : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / (d : ℝ) := by
    rw [le_div_iff₀ hd_pos]
    exact (by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ d :
      ((⌊x⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le hx_pos.le)
  have hterm1 : ((⌊x⌋₊ / d : ℕ) : ℝ) ≤ x / Real.sqrt (Real.log (Real.log x)) :=
    hdiv_fl.trans (div_le_div_of_nonneg_left hx_pos.le hs_pos hs_lt_d.le)
  have hll_le_x : Real.log (Real.log x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hlogx_pos, Real.log_le_sub_one_of_pos hx_pos]
  have hsqrt_le : Real.sqrt x ≤ x / Real.sqrt (Real.log (Real.log x)) := by
    rw [le_div_iff₀ hs_pos]
    calc Real.sqrt x * Real.sqrt (Real.log (Real.log x))
        ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hll_le_x) (Real.sqrt_nonneg x)
      _ = x := Real.mul_self_sqrt hx_pos.le
  have hterm2 : (dingTower (j - 1) : ℝ) ≤ x / Real.sqrt (Real.log (Real.log x)) :=
    (dingTower_dingIndex_sub_one_lt_sqrt hx).le.trans hsqrt_le
  have hnat : (posCount dingSetB x : ℝ) ≤
      ((⌊x⌋₊ / d : ℕ) : ℝ) + (dingTower (j - 1) : ℝ) := by
    exact_mod_cast posCount_dingSetB_le_div_oddPrimorial_add_dingTower hx
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (div_nonneg hx_pos.le hs_pos.le)]
  linarith

/-- Little-$o$ growth bound $\mathscr{B}(x) = o(x)$ as $x \to \infty$ for Ding's set
$\mathscr{B}$. -/
theorem posCount_dingSetB_isLittleO_self :
    (fun x : ℝ ↦ (posCount dingSetB x : ℝ)) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
  have hs_top : Filter.Tendsto (fun x : ℝ ↦ Real.sqrt (Real.log (Real.log x)))
      Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hinv_o :
      (fun x : ℝ ↦ (Real.sqrt (Real.log (Real.log x)))⁻¹) =o[Filter.atTop]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_inv_atTop_zero.comp hs_top)
  have hdiv_o :
      (fun x : ℝ ↦ x / Real.sqrt (Real.log (Real.log x))) =o[Filter.atTop] (fun x : ℝ ↦ x) := by
    simpa only [div_eq_mul_inv, mul_one] using
      (Asymptotics.isBigO_refl (fun x : ℝ ↦ x) Filter.atTop).mul_isLittleO hinv_o
  exact posCount_dingSetB_isBigO_div_sqrt_log_log.trans_isLittleO hdiv_o

/-- Ding's set $\mathscr{B}$ has asymptotic natural density $0$. -/
theorem hasAsymptoticDensity_dingSetB_zero :
    ProbabilityTheory.HasAsymptoticDensity dingSetB 0 :=
  hasAsymptoticDensity_zero_iff_posCount_isLittleO.mpr posCount_dingSetB_isLittleO_self

/-- Including $0$ in the exponent set decomposes $2^{\mathbb{N}} + B$ into the unit-shifted image
$(1 + B)$ (coming from $2^0 = 1$) together with $2^{\mathbb{Z}_+} + B$. -/
theorem romanovSumset_univ_eq_union (B : Set ℕ) :
    romanovSumset Set.univ B = ((1 + ·) '' B) ∪ romanovSumset dingSetA B := by
  ext c
  simp only [mem_romanovSumset_iff, Set.mem_univ, true_and, Set.mem_union, Set.mem_image,
    mem_dingSetA_iff]
  constructor
  · rintro ⟨a, b, hb, rfl⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact Or.inl ⟨b, hb, by simp⟩
    · exact Or.inr ⟨a, Nat.pos_of_ne_zero ha0, b, hb, rfl⟩
  · rintro (⟨b, hb, rfl⟩ | ⟨a, _, b, hb, rfl⟩)
    · exact ⟨0, b, hb, by simp⟩
    · exact ⟨a, b, hb, rfl⟩

/-- For any positive-integer subset $B \subseteq [1, \infty)$ and any cutoff $x \in \mathbb{R}$,
shifting $B$ upward by $1$ cannot increase `posCount`. -/
theorem posCount_image_one_add_le {B : Set ℕ} (hB : B ⊆ Set.Ici 1) (x : ℝ) :
    posCount ((1 + ·) '' B) x ≤ posCount B x := by
  classical
  rw [posCount_eq_card_filter, posCount_eq_card_filter]
  have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ (1 + ·) '' B) ⊆
      ((Finset.Icc 1 ⌊x⌋₊).filter (· ∈ B)).image (1 + ·) := by
    intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc, Set.mem_image] at hc
    obtain ⟨⟨_, hcx⟩, b, hb, rfl⟩ := hc
    have hb1 : 1 ≤ b := hB hb
    exact Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb1, by omega⟩, hb⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- For every subset $B \subseteq [1, \infty)$ of positive integers and every $x \in \mathbb{R}$,
the counting function of $2^{\mathbb{N}} + B$ is bounded above by $B(x)$ plus the counting function
of $2^{\mathbb{Z}_+} + B$. -/
theorem posCount_romanovSumset_univ_le {B : Set ℕ} (hB : B ⊆ Set.Ici 1) (x : ℝ) :
    posCount (romanovSumset Set.univ B) x ≤
      posCount B x + posCount (romanovSumset dingSetA B) x := by
  rw [romanovSumset_univ_eq_union]
  exact (posCount_union_le _ _ x).trans
    (Nat.add_le_add_right (posCount_image_one_add_le hB x) _)

/-- Sharpness of the positive-integer hypothesis $B \subseteq [1, \infty)$ in
`posCount_romanovSumset_univ_le`: for $B = \{0\}$ at $x = 1$, $2^0 + 0 = 1$ contributes to
`posCount (romanovSumset Set.univ {0}) 1 = 1` whereas both `posCount {0} 1` and
`posCount (romanovSumset dingSetA {0}) 1` vanish. -/
theorem not_posCount_romanovSumset_univ_le_singleton_zero :
    ¬ posCount (romanovSumset Set.univ ({0} : Set ℕ)) 1 ≤
        posCount ({0} : Set ℕ) 1 + posCount (romanovSumset dingSetA ({0} : Set ℕ)) 1 := by
  classical
  have hfl : ⌊(1 : ℝ)⌋₊ = 1 := by norm_num
  have h1 : 1 ∈ romanovSumset Set.univ ({0} : Set ℕ) :=
    mem_romanovSumset_iff.mpr ⟨0, Set.mem_univ 0, 0, Set.mem_singleton 0, by decide⟩
  have hU_pos : 1 ≤ posCount (romanovSumset Set.univ ({0} : Set ℕ)) 1 := by
    rw [posCount_eq_card_filter, hfl]
    exact Finset.one_le_card.mpr ⟨1, Finset.mem_filter.mpr ⟨by decide, h1⟩⟩
  have hB0 : posCount ({0} : Set ℕ) 1 = 0 := by
    rw [posCount_eq_card_filter, hfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro n hn; rw [Finset.mem_Icc] at hn; simp only [Set.mem_singleton_iff]; omega
  have hA0 : posCount (romanovSumset dingSetA ({0} : Set ℕ)) 1 = 0 := by
    rw [posCount_eq_card_filter, hfl, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c hc; rw [Finset.mem_Icc] at hc
    rw [mem_romanovSumset_iff]
    rintro ⟨a, ha, b, hb, rfl⟩
    rw [mem_dingSetA_iff] at ha; rw [Set.mem_singleton_iff] at hb
    have h2 : 2 ≤ 2 ^ a := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
    omega
  rw [hB0, hA0]; omega

private lemma div_sqrt_log_log_isBigO_div_log_log_log :
    (fun x : ℝ ↦ x / Real.sqrt (Real.log (Real.log x))) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log (Real.log (Real.log x))) := by
  have hll : Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log x)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine Asymptotics.IsBigO.of_bound 2 ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ),
    hll.eventually (Filter.eventually_ge_atTop (4 : ℝ))] with x hx0 hv4
  set v : ℝ := Real.log (Real.log x)
  have hv_pos : 0 < v := by linarith
  have hs_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hlv_pos : 0 < Real.log v := Real.log_pos (by linarith)
  have hlv_le : Real.log v ≤ 2 * Real.sqrt v := by
    have h1 := Real.log_le_sub_one_of_pos hs_pos
    rw [Real.log_sqrt hv_pos.le] at h1
    linarith
  have hdiv : x / Real.sqrt v ≤ 2 * (x / Real.log v) := by
    have hinv : (Real.sqrt v)⁻¹ ≤ 2 * (Real.log v)⁻¹ := by
      have h := (inv_le_inv₀ (by positivity) hlv_pos).mpr hlv_le
      rw [show (2 * Real.sqrt v)⁻¹ = (2 : ℝ)⁻¹ * (Real.sqrt v)⁻¹ by rw [mul_inv]] at h
      linarith
    calc x / Real.sqrt v = x * (Real.sqrt v)⁻¹ := div_eq_mul_inv _ _
      _ ≤ x * (2 * (Real.log v)⁻¹) := mul_le_mul_of_nonneg_left hinv hx0
      _ = 2 * (x / Real.log v) := by rw [div_eq_mul_inv]; ring
  rw [Real.norm_of_nonneg (div_nonneg hx0 hs_pos.le),
    Real.norm_of_nonneg (div_nonneg hx0 hlv_pos.le)]
  exact hdiv

/-- Including $0$ in the exponent set preserves Ding's quantitative triple-logarithm upper bound:
$|((2^{\mathbb{N}} + \mathscr{B}) \cap [1, x])| = O\bigl(x / \log \log \log x\bigr)$ as
$x \to \infty$. -/
theorem posCount_romanovSumset_univ_dingSetB_isBigO_div_log_log_log :
    (fun x : ℝ ↦ (posCount (romanovSumset Set.univ dingSetB) x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log (Real.log (Real.log x))) := by
  have hB_O : (fun x : ℝ ↦ (posCount dingSetB x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log (Real.log (Real.log x))) :=
    posCount_dingSetB_isBigO_div_sqrt_log_log.trans div_sqrt_log_log_isBigO_div_log_log_log
  have hC_O : (fun x : ℝ ↦ (posCount dingSetC x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log (Real.log (Real.log x))) := by
    simpa only [div_eq_mul_inv] using posCount_dingSetC_isBigO_div_log_log_log
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans (hB_O.add hC_O)
  filter_upwards with x
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), dingSetC_def]
  exact_mod_cast posCount_romanovSumset_univ_le dingSetB_subset_Ici_one x

/-- Little-$o$ upper bound $|((2^{\mathbb{N}} + \mathscr{B}) \cap [1, x])| = o(x)$ as
$x \to \infty$. -/
theorem posCount_romanovSumset_univ_dingSetB_isLittleO_self :
    (fun x : ℝ ↦ (posCount (romanovSumset Set.univ dingSetB) x : ℝ)) =o[Filter.atTop]
      (fun x : ℝ ↦ x) := by
  have hsum_o :
      (fun x : ℝ ↦ (posCount dingSetB x : ℝ) + (posCount dingSetC x : ℝ)) =o[Filter.atTop]
        (fun x : ℝ ↦ x) :=
    posCount_dingSetB_isLittleO_self.add posCount_dingSetC_isLittleO_self
  refine (Asymptotics.IsBigO.of_bound 1 ?_).trans_isLittleO hsum_o
  filter_upwards with x
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)), dingSetC_def]
  exact_mod_cast posCount_romanovSumset_univ_le dingSetB_subset_Ici_one x

/-- The zero-inclusive Romanov sumset $2^{\mathbb{N}} + \mathscr{B}$ has asymptotic natural density
$0$. -/
theorem hasAsymptoticDensity_romanovSumset_univ_dingSetB_zero :
    ProbabilityTheory.HasAsymptoticDensity (romanovSumset Set.univ dingSetB) 0 :=
  hasAsymptoticDensity_zero_iff_posCount_isLittleO.mpr
    posCount_romanovSumset_univ_dingSetB_isLittleO_self

/-- The zero-inclusive Romanov sumset $2^{\mathbb{N}} + \mathscr{B}$ has lower asymptotic density
$0$. -/
theorem lowerAsymptoticDensity_romanovSumset_univ_dingSetB_eq_zero :
    ProbabilityTheory.lowerAsymptoticDensity (romanovSumset Set.univ dingSetB) = 0 :=
  hasAsymptoticDensity_romanovSumset_univ_dingSetB_zero.lowerAsymptoticDensity_eq

/-- The zero-inclusive Romanov sumset $2^{\mathbb{N}} + \mathscr{B}$ has upper natural density
$0$. -/
theorem upperNaturalDensity_romanovSumset_univ_dingSetB_eq_zero :
    Dynamics.upperNaturalDensity (romanovSumset Set.univ dingSetB) = 0 :=
  hasAsymptoticDensity_romanovSumset_univ_dingSetB_zero.upperNaturalDensity_eq

end ZeroExponentInvariance

/-! ### Part 3: Ding's open question — invariance, sparse resolution, and sharpness -/

section OpenQuestionAnalysis

/-- For every nonempty positive-integer set $B \subseteq [1, \infty)$, the upper limit of
$|(2^{\mathbb{Z}_+} + B) \cap [1, x]| / |B \cap [1, x]|$ equals $\infty$ if and only if the upper
limit of $|(2^{\mathbb{N}} + B) \cap [1, x]| / |B \cap [1, x]|$ equals $\infty$. -/
theorem limsup_posCount_romanovSumset_univ_div_eq_top_iff {B : Set ℕ} (hB : B ⊆ Set.Ici 1)
    (hne : B.Nonempty) :
    Filter.limsup
      (fun x : ℝ ↦
        (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
      Filter.atTop = ⊤ ↔
    Filter.limsup
      (fun x : ℝ ↦
        (posCount (romanovSumset Set.univ B) x : ENNReal) / (posCount B x : ENNReal))
      Filter.atTop = ⊤ := by
  constructor
  · intro htop
    refine top_unique (htop ▸ Filter.limsup_le_limsup ?_
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ bot_le)
      (Filter.isBoundedUnder_of ⟨⊤, fun _ ↦ le_top⟩))
    filter_upwards with x
    exact ENNReal.div_le_div_right
      (Nat.cast_le.mpr (posCount_mono_set (romanovSumset_mono_left (Set.subset_univ _) B) x)) _
  · intro htop
    rw [limsup_ennreal_posCount_div_eq_top_iff hB hne]
    intro M
    let K : ℝ := max M 0 + 2
    have hK_pos : 0 < K := by dsimp [K]; positivity
    have hlt_top : ENNReal.ofReal K < Filter.limsup
        (fun x : ℝ ↦
          (posCount (romanovSumset Set.univ B) x : ENNReal) / (posCount B x : ENNReal))
        Filter.atTop :=
      htop ▸ ENNReal.ofReal_lt_top
    have hfreq := (Filter.frequently_lt_of_lt_limsup
      (Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ bot_le) hlt_top).and_eventually
      (eventually_posCount_pos_of_nonempty hB hne)
    refine hfreq.mono fun x ⟨hlt, hBpos⟩ ↦ ?_
    have hB_real : (0 : ℝ) < (posCount B x : ℝ) := Nat.cast_pos.mpr hBpos
    have heq : (posCount (romanovSumset Set.univ B) x : ENNReal) / (posCount B x : ENNReal) =
        ENNReal.ofReal
          ((posCount (romanovSumset Set.univ B) x : ℝ) / (posCount B x : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hB_real, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [heq] at hlt
    have hU_div_pos : 0 < (posCount (romanovSumset Set.univ B) x : ℝ) / (posCount B x : ℝ) := by
      by_contra! hle
      rw [ENNReal.ofReal_eq_zero.mpr hle] at hlt; exact not_lt_zero hlt
    have hK_lt : K < (posCount (romanovSumset Set.univ B) x : ℝ) / (posCount B x : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff hU_div_pos).mp hlt
    have hU_le : (posCount (romanovSumset Set.univ B) x : ℝ) ≤
        (posCount B x : ℝ) + (posCount (romanovSumset dingSetA B) x : ℝ) := by
      exact_mod_cast posCount_romanovSumset_univ_le hB x
    have hdiv_le : (posCount (romanovSumset Set.univ B) x : ℝ) / (posCount B x : ℝ) ≤
        1 + (posCount (romanovSumset dingSetA B) x : ℝ) / (posCount B x : ℝ) := by
      calc (posCount (romanovSumset Set.univ B) x : ℝ) / (posCount B x : ℝ)
          ≤ ((posCount B x : ℝ) + (posCount (romanovSumset dingSetA B) x : ℝ)) /
              (posCount B x : ℝ) := div_le_div_of_nonneg_right hU_le hB_real.le
        _ = 1 + (posCount (romanovSumset dingSetA B) x : ℝ) / (posCount B x : ℝ) := by
            rw [add_div, div_self hB_real.ne']
    have hMK : M + 1 < K := by dsimp [K]; linarith [le_max_left M 0]
    linarith

/-- Equivalence of `DingOpenQuestion` with the formulation using the zero-inclusive sumset
$2^{\mathbb{N}} + B$ (`romanovSumset Set.univ B`). -/
theorem dingOpenQuestion_iff_univ :
    DingOpenQuestion ↔
      ∀ B : Set ℕ, B ⊆ Set.Ici 1 → B.Nonempty →
        ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) →
        Filter.limsup
          (fun x : ℝ ↦
            (posCount (romanovSumset Set.univ B) x : ENNReal) / (posCount B x : ENNReal))
          Filter.atTop = ⊤ := by
  rw [dingOpenQuestion_def]
  refine forall_congr' fun B ↦ imp_congr_right fun hB ↦ imp_congr_right fun hne ↦ ?_
  exact imp_congr_right fun _ ↦ limsup_posCount_romanovSumset_univ_div_eq_top_iff hB hne

/-- For any nonempty set $B \subseteq \mathbb{N}$, a single element $b_0 \in B$ generates at least
$\frac{1}{2} \log x$ distinct elements $2^a + b_0 \le x$ ($a \ge 1$) for all sufficiently large
$x \in \mathbb{R}$. -/
theorem eventually_half_log_le_posCount_romanovSumset {B : Set ℕ} (hne : B.Nonempty) :
    ∀ᶠ x : ℝ in Filter.atTop,
      (1 / 2 : ℝ) * Real.log x ≤ (posCount (romanovSumset dingSetA B) x : ℝ) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hne
  filter_upwards [Filter.eventually_ge_atTop (max (2 * (b₀ : ℝ)) (Real.exp 8))] with x hx
  have hx_ge_b : 2 * (b₀ : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx_ge_e8 : Real.exp 8 ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := (Real.exp_pos 8).trans_le hx_ge_e8
  have hlogx_ge8 : 8 ≤ Real.log x := by
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 8) hx_ge_e8
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  let y : ℝ := Real.log (x / 2) / Real.log 2
  have hy_eq : y = Real.log x / Real.log 2 - 1 := by
    dsimp [y]
    rw [Real.log_div hx_pos.ne' two_ne_zero, sub_div, div_self hlog2_pos.ne']
  have hlog_le_div : Real.log x ≤ Real.log x / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by nlinarith)
  have hy_ge7 : 7 ≤ y := by linarith
  let K : ℕ := ⌊y⌋₊
  have hK_gt : y - 1 < (K : ℝ) := Nat.sub_one_lt_floor y
  have hhalf_le_K : (1 / 2 : ℝ) * Real.log x ≤ (K : ℝ) := by linarith
  have hmaps : ∀ a ∈ Finset.Icc 1 K,
      2 ^ a + b₀ ∈ (Finset.Icc 1 ⌊x⌋₊).filter (· ∈ romanovSumset dingSetA B) := by
    intro a ha
    rw [Finset.mem_Icc] at ha
    have ha_le_y : (a : ℝ) ≤ y := (Nat.cast_le.mpr ha.2).trans (Nat.floor_le (by linarith))
    have hmul_le : (a : ℝ) * Real.log 2 ≤ Real.log (x / 2) := (le_div_iff₀ hlog2_pos).mp ha_le_y
    have h2a_le : (2 : ℝ) ^ a ≤ x / 2 := by
      rw [show (2 : ℝ) ^ a = Real.exp ((a : ℝ) * Real.log 2) by
        rw [mul_comm, Real.exp_mul, Real.exp_log zero_lt_two, Real.rpow_natCast],
        ← Real.exp_log (half_pos hx_pos)]
      exact Real.exp_le_exp.mpr hmul_le
    have hsum_le : ((2 ^ a + b₀ : ℕ) : ℝ) ≤ x := by push_cast; linarith
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.le_add_right_of_le Nat.one_le_two_pow, (Nat.le_floor_iff hx_pos.le).mpr hsum_le⟩,
      mem_romanovSumset_iff.mpr ⟨a, mem_dingSetA_iff.mpr ha.1, b₀, hb₀, rfl⟩⟩
  have hinj : Set.InjOn (fun a : ℕ ↦ 2 ^ a + b₀) (Finset.Icc 1 K) := fun a₁ _ a₂ _ heq ↦
    Nat.pow_right_injective le_rfl (Nat.add_right_cancel heq)
  have hcard : K ≤ posCount (romanovSumset dingSetA B) x := by
    rw [posCount_eq_card_filter]
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
      Finset.card_le_card_of_injOn (fun a : ℕ ↦ 2 ^ a + b₀) hmaps hinj
  exact hhalf_le_K.trans (Nat.cast_le.mpr hcard)

private lemma log_isBigO_div_log :
    Real.log =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x) := by
  refine Asymptotics.IsBigO.of_bound 4 ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx2
  have hx_pos : 0 < x := by linarith
  have hs_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog_le : Real.log x ≤ 2 * Real.sqrt x := by
    have h := Real.log_le_sub_one_of_pos hs_pos
    rw [Real.log_sqrt hx_pos.le] at h
    linarith
  have hsq_le : (Real.log x) ^ 2 ≤ 4 * x := by
    have hmul : Real.log x * Real.log x ≤ (2 * Real.sqrt x) * (2 * Real.sqrt x) :=
      mul_le_mul hlog_le hlog_le hlog_pos.le (by positivity)
    nlinarith [Real.mul_self_sqrt hx_pos.le]
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (div_nonneg hx_pos.le hlog_pos.le),
    show 4 * (x / Real.log x) = (4 * x) / Real.log x by ring, le_div_iff₀ hlog_pos]
  nlinarith

/-- Unconditional sparse resolution of Ding's open question: for any nonempty positive-integer set
$B \subseteq [1, \infty)$ satisfying $B(x) = o(\log x)$, both $B(x) = O(x / \log x)$ and
$\limsup_{x \to \infty} |(2^{\mathbb{Z}_+} + B) \cap [1, x]| / |B \cap [1, x]| = \infty$ hold. -/
theorem limsup_romanovSumset_div_eq_top_of_isLittleO_log {B : Set ℕ} (hB : B ⊆ Set.Ici 1)
    (hne : B.Nonempty)
    (ho : (fun x : ℝ ↦ (posCount B x : ℝ)) =o[Filter.atTop] Real.log) :
    ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) ∧
      Filter.limsup
        (fun x : ℝ ↦
          (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
        Filter.atTop = ⊤ := by
  refine ⟨ho.isBigO.trans log_isBigO_div_log, ?_⟩
  rw [limsup_ennreal_posCount_div_eq_top_iff hB hne]
  intro M
  let K : ℝ := max M 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hε_pos : 0 < 1 / (2 * K) := by positivity
  refine (Filter.Eventually.frequently ?_)
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    eventually_posCount_pos_of_nonempty hB hne,
    eventually_half_log_le_posCount_romanovSumset hne,
    ho.bound hε_pos] with x hx1 hBpos hC_ge hB_le
  have hB_real : (0 : ℝ) < (posCount B x : ℝ) := Nat.cast_pos.mpr hBpos
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlog_nn] at hB_le
  have hKB : K * (posCount B x : ℝ) ≤ (posCount (romanovSumset dingSetA B) x : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hB_le hK_pos.le
    have hsimp : K * (1 / (2 * K) * Real.log x) = (1 / 2 : ℝ) * Real.log x := by
      field_simp [hK_pos.ne']
    linarith
  have hK_div : K ≤ (posCount (romanovSumset dingSetA B) x : ℝ) / (posCount B x : ℝ) :=
    (le_div_iff₀ hB_real).mpr hKB
  exact (le_max_left M 1).trans hK_div

/-- Specialization of `limsup_romanovSumset_div_eq_top_of_isLittleO_log` to every finite nonempty
set $B \subseteq [1, \infty)$ of positive integers. -/
theorem limsup_romanovSumset_div_eq_top_of_finite {B : Set ℕ} (hB : B ⊆ Set.Ici 1)
    (hfin : B.Finite) (hne : B.Nonempty) :
    ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) ∧
      Filter.limsup
        (fun x : ℝ ↦
          (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
        Filter.atTop = ⊤ := by
  refine limsup_romanovSumset_div_eq_top_of_isLittleO_log hB hne ?_
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually
      (Filter.eventually_ge_atTop ((B.ncard : ℝ) / c))] with x hx1 hlog
  have hcard_le : posCount B x ≤ B.ncard := by
    rw [posCount_eq_ncard_Icc_real]
    exact Set.ncard_le_ncard (fun _ hn ↦ hn.1) hfin
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.log_nonneg hx1)]
  have hcast : (posCount B x : ℝ) ≤ (B.ncard : ℝ) := Nat.cast_le.mpr hcard_le
  have hmul : (B.ncard : ℝ) ≤ Real.log x * c := (div_le_iff₀ hc).mp hlog
  linarith

/-- Non-vacuity witness for the standing hypotheses of `DingOpenQuestion`: the singleton
$B = \{1\}$ consists of positive integers, is nonempty, and satisfies $B(x) = O(x / \log x)$. -/
theorem exists_dingOpenQuestion_hypotheses :
    ∃ B : Set ℕ, B ⊆ Set.Ici 1 ∧ B.Nonempty ∧
      ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) := by
  have h1 : ({1} : Set ℕ) ⊆ Set.Ici 1 := by simp
  have hne : ({1} : Set ℕ).Nonempty := Set.singleton_nonempty 1
  exact ⟨{1}, h1, hne,
    (limsup_romanovSumset_div_eq_top_of_finite h1 (Set.finite_singleton 1) hne).1⟩

/-- At $B = \emptyset$, the ratio $|(2^{\mathbb{Z}_+} + \emptyset) \cap [1, x]| / |\emptyset \cap
[1, x]|$ vanishes identically in `ENNReal`, so its `Filter.limsup` equals $0$. -/
theorem limsup_romanovSumset_empty_div_eq_zero :
    Filter.limsup
      (fun x : ℝ ↦
        (posCount (romanovSumset dingSetA (∅ : Set ℕ)) x : ENNReal) /
          (posCount (∅ : Set ℕ) x : ENNReal))
      Filter.atTop = 0 := by
  simp only [romanovSumset_empty_right, posCount_empty, Nat.cast_zero, ENNReal.zero_div,
    Filter.limsup_const]

/-- Sharpness of `B.Nonempty` in `DingOpenQuestion`: omitting nonemptiness makes the universal
statement false, witnessed by $B = \emptyset$. -/
theorem not_dingOpenQuestion_without_nonempty :
    ¬ ∀ B : Set ℕ, B ⊆ Set.Ici 1 →
        ((fun x : ℝ ↦ (posCount B x : ℝ)) =O[Filter.atTop] (fun x : ℝ ↦ x / Real.log x)) →
        Filter.limsup
          (fun x : ℝ ↦
            (posCount (romanovSumset dingSetA B) x : ENNReal) / (posCount B x : ENNReal))
          Filter.atTop = ⊤ := by
  intro h
  have hO : (fun x : ℝ ↦ (posCount (∅ : Set ℕ) x : ℝ)) =O[Filter.atTop]
      (fun x : ℝ ↦ x / Real.log x) := by
    simpa only [posCount_empty, Nat.cast_zero] using
      (Asymptotics.isBigO_zero (fun x : ℝ ↦ x / Real.log x) Filter.atTop)
  have htop := h ∅ (Set.empty_subset _) hO
  rw [limsup_romanovSumset_empty_div_eq_zero] at htop
  exact ENNReal.zero_ne_top htop

end OpenQuestionAnalysis

end Papers.arxiv_2205_08511
