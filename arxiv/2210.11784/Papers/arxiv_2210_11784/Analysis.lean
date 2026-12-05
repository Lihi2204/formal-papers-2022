module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Václav Rozhoň, Bernhard Haeupler, Christoph
   Grunau, "A Simple Deterministic Distributed Low-Diameter Clustering", arXiv:2210.11784,
   https://arxiv.org/abs/2210.11784. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11784.ForestStep
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Correctness Analysis: Ruling, Separation, and Deletion Claims

Complete proof of Section 2.2 (`sec:analysis_phase`, `main.tex:613-693`) of `arXiv:2210.11784`:

* **Claim 2.3 (`claim:distance_to_root`, Ruling Claim)**: `ruling_claim` proves both the Blue
  Property (`d_j(u) = d_0(u)`) and Red Property (`d_j(u) ≤ d_0(u) + 2j`), preserving Invariant I
  (`ruling_invariant_step`).
* **Claim 2.4 (`claim:tree_size`, Separation Claim)**: `separation_claim` proves that no red node
  in `F_t` neighbors a blue node in `F_t` (using `(1 + 1/(2b))^{2b²} > 2^b ≥ n`), preserving
  Invariant II (`separation_invariant_step`).
* **Claim 2.5 (`claim:deletion`, Deletion Claim)**: `deletion_claim` proves
  `|V(F_t)| ≥ (1 - 1/(2b)) |V(F_0)| ≥ |V_i| - |V|/(2b)`, preserving Invariant III
  (`deletion_invariant_step`).
* **Combinatorial end-of-phases clustering theorem**: `runPhases_invariants` and
  `runPhases_isLowDiameterClustering` show that after `b` phases the surviving vertices `V_b` have
  size `≥ |V_0| / 2` and partition into separated clusters of strong diameter at most `8 b³`.
-/

public section

namespace Papers.arxiv_2210_11784

/-! ### Elementary growth inequality for the Separation Claim -/

/-- For every integer `m ≥ 2`, `2 * m ^ m < (m + 1) ^ m`. -/
theorem two_mul_pow_lt_succ_pow {m : ℕ} (hm : 2 ≤ m) : 2 * m ^ m < (m + 1) ^ m := by
  have hbinom : (m + 1) ^ m = ∑ k ∈ Finset.range (m + 1), m.choose k * m ^ (m - k) := by
    rw [show m + 1 = 1 + m by omega, add_pow, Nat.add_comm 1 m]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, one_mul, Nat.cast_id, mul_comm]
  rw [hbinom]
  have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (m + 1) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hsum_le := Finset.sum_le_sum_of_subset (f := fun k => m.choose k * m ^ (m - k)) hsub
  have h012 :
      ∑ k ∈ ({0, 1, 2} : Finset ℕ), m.choose k * m ^ (m - k) =
        m ^ m + m * m ^ (m - 1) + m.choose 2 * m ^ (m - 2) := by
    simp [Finset.sum_insert, Nat.choose_zero_right, Nat.choose_one_right, add_assoc]
  have hm1 : m * m ^ (m - 1) = m ^ m := by
    cases m with
    | zero => omega
    | succ k => simp [pow_succ']
  have hch2 : 0 < m.choose 2 := Nat.choose_pos hm
  have hpow2 : 0 < m ^ (m - 2) := Nat.pow_pos (by omega)
  have hterm2 : 0 < m.choose 2 * m ^ (m - 2) := Nat.mul_pos hch2 hpow2
  omega

/-- Key exponential growth inequality (`main.tex:671`): for every `b ≥ 1`,
`2 ^ b * (2 * b) ^ (2 * b ^ 2) < (2 * b + 1) ^ (2 * b ^ 2)`. -/
theorem growth_bound_nat {b : ℕ} (hb : 1 ≤ b) :
    2 ^ b * (2 * b) ^ (2 * b ^ 2) < (2 * b + 1) ^ (2 * b ^ 2) := by
  have hstep : 2 * (2 * b) ^ (2 * b) < (2 * b + 1) ^ (2 * b) :=
    two_mul_pow_lt_succ_pow (by omega)
  have hpow : (2 * (2 * b) ^ (2 * b)) ^ b < ((2 * b + 1) ^ (2 * b)) ^ b :=
    Nat.pow_lt_pow_left hstep (by omega)
  have hexp : 2 * b * b = 2 * b ^ 2 := by rw [sq, mul_assoc]
  rw [mul_pow, ← pow_mul, ← pow_mul, hexp] at hpow
  exact hpow

/-- Real-valued form of the exponential growth inequality (`main.tex:671`):
`2 ^ b < (1 + 1 / (2 * b : ℝ)) ^ (2 * b ^ 2)` for `b ≥ 1`. -/
theorem growth_bound_real {b : ℕ} (hb : 1 ≤ b) :
    (2 : ℝ) ^ b < (1 + 1 / (2 * (b : ℝ))) ^ (2 * b ^ 2) := by
  have h2b_pos : (0 : ℝ) < 2 * (b : ℝ) := by positivity
  have hnat : ((2 ^ b * (2 * b) ^ (2 * b ^ 2) : ℕ) : ℝ) < (((2 * b + 1) ^ (2 * b ^ 2) : ℕ) : ℝ) :=
    Nat.cast_lt.2 (growth_bound_nat hb)
  push_cast at hnat
  have hdiv : 1 + 1 / (2 * (b : ℝ)) = (2 * (b : ℝ) + 1) / (2 * (b : ℝ)) := by
    rw [add_div, div_self (ne_of_gt h2b_pos)]
  rw [hdiv, div_pow]
  rw [lt_div_iff₀ (pow_pos h2b_pos _)]
  exact hnat

/-! ### Phase invariants and Claims 2.3, 2.4, 2.5 -/

section PhaseAnalysis

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every forest `F_j = phaseForestSeq G b id i F₀ j` in a phase is valid when `F₀` is valid. -/
theorem validForest_phaseForestSeq (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) (j : ℕ) :
    ValidForest G (phaseForestSeq G b id i F₀ j) := by
  induction j with
  | zero => simpa only [phaseForestSeq_zero] using hF₀
  | succ j ih =>
    rw [phaseForestSeq_succ]
    exact validForest_stepForest G b hid i ih

/-- Alive vertices monotonically shrink along `phaseForestSeq`. -/
theorem phaseForestSeq_alive_mono (b : ℕ) (id : V → ℕ) (i : ℕ) (F₀ : ForestState V)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {u : V}
    (hu : (phaseForestSeq G b id i F₀ j₂).alive u = true) :
    (phaseForestSeq G b id i F₀ j₁).alive u = true := by
  induction hle with
  | refl => exact hu
  | step _ ih =>
    rw [phaseForestSeq_succ] at hu
    exact ih (stepForest_alive_imp G hu)

/-- Roots of `F_j` are roots of `F_0`. -/
theorem phaseForestSeq_root_imp (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) (j : ℕ) {r : V}
    (hr_a : (phaseForestSeq G b id i F₀ j).alive r = true)
    (hr_p : (phaseForestSeq G b id i F₀ j).parent r = none) :
    F₀.alive r = true ∧ F₀.parent r = none := by
  induction j with
  | zero =>
    rw [phaseForestSeq_zero] at hr_a hr_p
    exact ⟨hr_a, hr_p⟩
  | succ j ih =>
    have hFj := validForest_phaseForestSeq G b hid i hF₀ j
    rw [phaseForestSeq_succ] at hr_a hr_p
    obtain ⟨ha, hp⟩ := stepForest_root_imp G hid hFj hr_a hr_p
    exact ih ha hp

/-- Red vertices stay red with identical `alive`, `root`, `parent`, and `depth` across any number
of steps in `phaseForestSeq`. -/
theorem phaseForestSeq_red_stable (b : ℕ) (id : V → ℕ) (i : ℕ) (F₀ : ForestState V)
    {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {u : V}
    (hu : isRed id i (phaseForestSeq G b id i F₀ j₁) u = true) :
    let F₁ := phaseForestSeq G b id i F₀ j₁
    let F₂ := phaseForestSeq G b id i F₀ j₂
    F₂.alive u = true ∧ F₂.root u = F₁.root u ∧ F₂.parent u = F₁.parent u ∧
    F₂.depth u = F₁.depth u ∧ isRed id i F₂ u = true := by
  induction hle with
  | refl =>
    have ha := (isRed_eq_true_iff id i _ u).1 hu |>.1
    exact ⟨ha, rfl, rfl, rfl, hu⟩
  | step _ ih =>
    obtain ⟨_, hr, hp, hd, hred⟩ := ih
    obtain ⟨ha', hr', hp', hd', hred'⟩ := stepForest_of_isRed G b hred
    dsimp only
    rw [phaseForestSeq_succ]
    exact ⟨ha', hr'.trans hr, hp'.trans hp, hd'.trans hd, hred'⟩

/-- Blue vertices in `F_{j₂}` were blue in `F_{j₁}` with identical `root`, `parent`, and `depth`
for all `j₁ ≤ j₂`. -/
theorem phaseForestSeq_blue_back (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) {u : V}
    (hu : isBlue id i (phaseForestSeq G b id i F₀ j₂) u = true) :
    let F₁ := phaseForestSeq G b id i F₀ j₁
    let F₂ := phaseForestSeq G b id i F₀ j₂
    isBlue id i F₁ u = true ∧ F₂.root u = F₁.root u ∧ F₂.parent u = F₁.parent u ∧
    F₂.depth u = F₁.depth u := by
  induction hle with
  | refl => exact ⟨hu, rfl, rfl, rfl⟩
  | @step m _ ih =>
    have hFm := validForest_phaseForestSeq G b hid i hF₀ m
    dsimp only
    rw [phaseForestSeq_succ] at hu ⊢
    obtain ⟨hbm, _, hrm, hpm, hdm⟩ := isBlue_stepForest_spec G hid hFm hu
    obtain ⟨hb1, hr1, hp1, hd1⟩ := ih hbm
    exact ⟨hb1, hrm.trans hr1, hpm.trans hp1, hdm.trans hd1⟩

/-- **Claim 2.3 (Ruling Claim, `claim:distance_to_root`, `main.tex:618-654`)**:
Assuming `F₀` is a valid forest satisfying the BFS neighbor property `d₀(w) ≤ d₀(v) + 1`, for every
step `j` in phase `i`:
1. (Blue Property) Every blue node `u` in `F_j` satisfies `d_j(u) = d_0(u)`.
2. (Red Property) Every red node `u` in `F_j` satisfies `d_j(u) ≤ d_0(u) + 2 j`. -/
theorem ruling_claim (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀)
    (hbfs : ∀ w v, F₀.alive w = true → F₀.alive v = true → G.Adj w v → F₀.depth w ≤ F₀.depth v + 1)
    (j : ℕ) :
    let Fj := phaseForestSeq G b id i F₀ j
    (∀ u, isBlue id i Fj u = true → Fj.depth u = F₀.depth u) ∧
    (∀ u, isRed id i Fj u = true → Fj.depth u ≤ F₀.depth u + 2 * j) := by
  induction j with
  | zero =>
    dsimp only
    rw [phaseForestSeq_zero]
    exact ⟨fun _ _ => rfl, fun _ _ => by omega⟩
  | succ j ih =>
    obtain ⟨ih_blue, ih_red⟩ := ih
    dsimp only
    rw [phaseForestSeq_succ]
    set Fj := phaseForestSeq G b id i F₀ j
    have hFj : ValidForest G Fj := validForest_phaseForestSeq G b hid i hF₀ j
    refine ⟨fun u hu => ?_, fun u hu => ?_⟩
    · have hspec := isBlue_stepForest_spec G hid hFj hu
      exact hspec.2.2.2.2.trans (ih_blue u hspec.1)
    · have ha' : (stepForest G b id i Fj).alive u = true := (isRed_eq_true_iff id i _ u).1 hu |>.1
      have ha : Fj.alive u = true := stepForest_alive_imp G ha'
      rcases (isRed_xor_isBlue id i Fj u).2 ha with hred_j | hblue_j
      · have hdep := (stepForest_of_isRed G b hred_j).2.2.2.1
        have hle := ih_red u hred_j
        omega
      · cases hhi : highestRedAdj G id i Fj u with
        | none =>
          have hblue' := (stepForest_of_isBlue_none G b hblue_j hhi).2.2.2.2
          have hnb' := (isRed_xor_isBlue id i (stepForest G b id i Fj) u).1 hu
          rw [hblue'] at hnb'; cases hnb'
        | some v =>
          obtain ⟨hvu, hv_prop⟩ := (highestRedAdj_eq_some_iff G hFj hblue_j v).1 hhi
          obtain ⟨hv_blue, hv_has, _⟩ := (isProposer_iff G id i Fj v).1 hv_prop
          cases hw : bestRedNbr G id i Fj v with
          | none =>
            have hnr := (bestRedNbr_eq_none_iff G id i Fj v).1 hw
            rw [hv_has] at hnr; cases hnr
          | some w =>
            cases hacc : redGrows G b id i Fj (Fj.root w) with
            | false =>
              have hdel := stepForest_of_isBlue_declined G hblue_j hhi hw hacc
              rw [hdel] at ha'; cases ha'
            | true =>
              have hdep' := (stepForest_of_isBlue_accepted G hid hblue_j hhi hw hacc).2.2.2.1
              obtain ⟨⟨hadj_vw, hw_red⟩, _⟩ := (bestRedNbr_eq_some_iff G hid i Fj v w).1 hw
              have hdu_eq : Fj.depth u = F₀.depth u := ih_blue u hblue_j
              have hdv_eq : Fj.depth v = F₀.depth v := ih_blue v hv_blue
              have hdv_le : Fj.depth v ≤ Fj.depth u := (hvu.spec hFj).2.2.2
              have hdw_le : Fj.depth w ≤ F₀.depth w + 2 * j := ih_red w hw_red
              have hw_a0 : F₀.alive w = true := by
                have := phaseForestSeq_alive_mono G b id i F₀ (Nat.zero_le j)
                  ((isRed_eq_true_iff id i Fj w).1 hw_red).1
                rwa [phaseForestSeq_zero] at this
              have hv_a0 : F₀.alive v = true := by
                have := phaseForestSeq_alive_mono G b id i F₀ (Nat.zero_le j)
                  ((isBlue_eq_true_iff id i Fj v).1 hv_blue).1
                rwa [phaseForestSeq_zero] at this
              have hbfs_wv : F₀.depth w ≤ F₀.depth v + 1 := hbfs w v hw_a0 hv_a0 hadj_vw.symm
              omega

/-- Once a red root `r` of `F₀` declines at step `j₀`, for every later step `k ≥ j₀ + 1`:
its tree is frozen (`treeFinset F_k r = treeFinset F_{j₀} r`), it has no blue neighbors in `F_k`,
its `proposedWeight` is `0`, and `redGrows = false`. -/
theorem declined_red_tree_frozen (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) {r : V}
    (hr_red : isRed id i F₀ r = true) (hr_p : F₀.parent r = none)
    {j₀ : ℕ} (hdec : redGrows G b id i (phaseForestSeq G b id i F₀ j₀) r = false) :
    ∀ k, j₀ + 1 ≤ k →
      let Fk := phaseForestSeq G b id i F₀ k
      treeFinset Fk r = treeFinset (phaseForestSeq G b id i F₀ j₀) r ∧
      (∀ x ∈ treeFinset Fk r, ∀ y, isBlue id i Fk y = true → ¬ G.Adj x y) ∧
      proposedWeight G id i Fk r = 0 ∧
      redGrows G b id i Fk r = false := by
  have hr_red_z : isRed id i (phaseForestSeq G b id i F₀ 0) r = true := by
    rwa [phaseForestSeq_zero]
  intro k hk
  induction hk with
  | refl =>
    have hFj₀ := validForest_phaseForestSeq G b hid i hF₀ j₀
    have hr_stab := phaseForestSeq_red_stable G b id i F₀ (Nat.zero_le j₀) hr_red_z
    have hdecl := stepForest_declined_red_tree G hid hFj₀ hr_stab.2.2.2.2 hdec
    have hFj1 := validForest_phaseForestSeq G b hid i hF₀ (j₀ + 1)
    have hr_stab1 := phaseForestSeq_red_stable G b id i F₀ (Nat.zero_le (j₀ + 1)) hr_red_z
    dsimp only at hdecl hr_stab1 ⊢
    rw [phaseForestSeq_zero] at hr_stab1
    rw [phaseForestSeq_succ] at hFj1 hr_stab1 ⊢
    have hno_prop :=
      redGrows_false_of_no_blue_nbr G (b := b) hid hFj1 hr_stab1.1
        (hr_stab1.2.2.1.trans hr_p) hdecl.2
    exact ⟨hdecl.1, hdecl.2, hno_prop.1, hno_prop.2⟩
  | @step m hm ih =>
    obtain ⟨htree_m, _, _, hdec_m⟩ := ih
    have hFm := validForest_phaseForestSeq G b hid i hF₀ m
    have hr_stabm := phaseForestSeq_red_stable G b id i F₀ (Nat.zero_le m) hr_red_z
    have hdecl := stepForest_declined_red_tree G hid hFm hr_stabm.2.2.2.2 hdec_m
    have hFm1 := validForest_phaseForestSeq G b hid i hF₀ (m + 1)
    have hr_stabm1 := phaseForestSeq_red_stable G b id i F₀ (Nat.zero_le (m + 1)) hr_red_z
    dsimp only at hdecl hr_stabm1 ⊢
    rw [phaseForestSeq_zero] at hr_stabm1
    rw [phaseForestSeq_succ] at hFm1 hr_stabm1 ⊢
    have hno_prop :=
      redGrows_false_of_no_blue_nbr G (b := b) hid hFm1 hr_stabm1.1
        (hr_stabm1.2.2.1.trans hr_p) hdecl.2
    exact ⟨hdecl.1.trans htree_m, hdecl.2, hno_prop.1, hno_prop.2⟩

/-- Every red root `r` of `F₀` declines at some step `j₀ < 2 b²` when `1 ≤ b` and `|V| ≤ 2 ^ b`. -/
theorem exists_decline_step {b : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hcard : Fintype.card V ≤ 2 ^ b) (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀)
    {r : V} (hr_red : isRed id i F₀ r = true) (hr_p : F₀.parent r = none) :
    ∃ j₀ < phaseSteps b,
      redGrows G b id i (phaseForestSeq G b id i F₀ j₀) r = false ∧
      ∀ k < j₀, redGrows G b id i (phaseForestSeq G b id i F₀ k) r = true := by
  by_contra hnone
  have hall_grow : ∀ j < phaseSteps b,
      redGrows G b id i (phaseForestSeq G b id i F₀ j) r = true := by
    intro j hj
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases hg : redGrows G b id i (phaseForestSeq G b id i F₀ j) r with
      | true => rfl
      | false =>
        exact absurd ⟨j, hj, hg, fun k hk => ih k hk (lt_trans hk hj)⟩ hnone
  have hmul_grow : ∀ j ≤ phaseSteps b,
      (2 * b + 1) ^ j * (treeFinset F₀ r).card ≤
        (2 * b) ^ j * (treeFinset (phaseForestSeq G b id i F₀ j) r).card := by
    intro j hj
    induction j with
    | zero => simp [phaseForestSeq_zero]
    | succ j ih =>
      have hj_lt : j < phaseSteps b := by omega
      have ih' := ih (Nat.le_of_lt hj_lt)
      have hFj := validForest_phaseForestSeq G b hid i hF₀ j
      have hr_red_z : isRed id i (phaseForestSeq G b id i F₀ 0) r = true := by
        rwa [phaseForestSeq_zero]
      have hr_stab := phaseForestSeq_red_stable G b id i F₀ (Nat.zero_le j) hr_red_z
      dsimp only at hr_stab
      rw [phaseForestSeq_zero] at hr_stab
      have hacc := hall_grow j hj_lt
      have hstep_card :=
        card_treeFinset_stepForest_of_redGrows G hid hFj hr_stab.2.2.2.2
          (hr_stab.2.2.1.trans hr_p) hacc
      have hgrow_ineq :
          (treeFinset (phaseForestSeq G b id i F₀ j) r).card ≤
            2 * b * proposedWeight G id i (phaseForestSeq G b id i F₀ j) r :=
        (redGrows_eq_true_iff G b id i _ r).1 hacc
      have hone_step :
          (2 * b + 1) * (treeFinset (phaseForestSeq G b id i F₀ j) r).card ≤
            (2 * b) * (treeFinset (phaseForestSeq G b id i F₀ (j + 1)) r).card := by
        rw [phaseForestSeq_succ]
        have h1 :
            (2 * b + 1) * (treeFinset (phaseForestSeq G b id i F₀ j) r).card ≤
              2 * b * ((treeFinset (phaseForestSeq G b id i F₀ j) r).card +
                proposedWeight G id i (phaseForestSeq G b id i F₀ j) r) := by
          nlinarith
        exact h1.trans (Nat.mul_le_mul_left (2 * b) hstep_card)
      calc
        (2 * b + 1) ^ (j + 1) * (treeFinset F₀ r).card
            = (2 * b + 1) * ((2 * b + 1) ^ j * (treeFinset F₀ r).card) := by
              rw [pow_succ', mul_assoc]
        _ ≤ (2 * b + 1) * ((2 * b) ^ j * (treeFinset (phaseForestSeq G b id i F₀ j) r).card) :=
              Nat.mul_le_mul_left _ ih'
        _ = (2 * b) ^ j * ((2 * b + 1) * (treeFinset (phaseForestSeq G b id i F₀ j) r).card) := by
              ring
        _ ≤ (2 * b) ^ j * ((2 * b) * (treeFinset (phaseForestSeq G b id i F₀ (j + 1)) r).card) :=
              Nat.mul_le_mul_left _ hone_step
        _ = (2 * b) ^ (j + 1) * (treeFinset (phaseForestSeq G b id i F₀ (j + 1)) r).card := by
              rw [pow_succ', mul_assoc]; ring
  have hfinal := hmul_grow (phaseSteps b) le_rfl
  have hr_a : F₀.alive r = true := (isRed_eq_true_iff id i F₀ r).1 hr_red |>.1
  have hr_mem : r ∈ treeFinset F₀ r :=
    (mem_treeFinset F₀ r r).2 ⟨hr_a, hF₀.root_of_parent_none r hr_a hr_p⟩
  have hcard_pos : 1 ≤ (treeFinset F₀ r).card := Finset.card_pos.2 ⟨r, hr_mem⟩
  have hcard_le_V : (treeFinset (phaseForestSeq G b id i F₀ (phaseSteps b)) r).card ≤ 2 ^ b :=
    (Finset.card_le_univ _).trans hcard
  have hlt := growth_bound_nat hb
  have h1 : (2 * b + 1) ^ (2 * b ^ 2) ≤ (2 * b + 1) ^ (phaseSteps b) * (treeFinset F₀ r).card := by
    rw [phaseSteps_eq_two_mul_sq]
    simpa only [mul_one] using Nat.mul_le_mul_left ((2 * b + 1) ^ (2 * b ^ 2)) hcard_pos
  have h2 :
      (2 * b) ^ (phaseSteps b) *
        (treeFinset (phaseForestSeq G b id i F₀ (phaseSteps b)) r).card ≤
      2 ^ b * (2 * b) ^ (2 * b ^ 2) := by
    rw [mul_comm (2 ^ b)]
    exact Nat.mul_le_mul_left ((2 * b) ^ (2 * b ^ 2)) hcard_le_V
  exact absurd (lt_of_lt_of_le hlt (h1.trans (hfinal.trans h2))) (lt_irrefl _)

/-- **Claim 2.4 (Separation Claim, `claim:tree_size`, `main.tex:663-675`)**:
For `1 ≤ b` and `|V| ≤ 2 ^ b`, no red node in `F_t` is adjacent to any blue node in `F_t`. -/
theorem separation_claim {b : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hcard : Fintype.card V ≤ 2 ^ b) (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) :
    let Ft := phaseForestSeq G b id i F₀ (phaseSteps b)
    ∀ u v, isRed id i Ft u = true → isBlue id i Ft v = true → ¬ G.Adj u v := by
  dsimp only
  intro u v hu hv hadj
  set Ft := phaseForestSeq G b id i F₀ (phaseSteps b)
  have hFt : ValidForest G Ft := validForest_phaseForestSeq G b hid i hF₀ (phaseSteps b)
  obtain ⟨hu_a, hu_bit⟩ := (isRed_eq_true_iff id i Ft u).1 hu
  set r := Ft.root u
  have hr_at : Ft.alive r = true := hFt.root_alive u hu_a
  have hr_pt : Ft.parent r = none := hFt.root_parent_none hu_a
  obtain ⟨hr_a0, hr_p0⟩ := phaseForestSeq_root_imp G b hid i hF₀ (phaseSteps b) hr_at hr_pt
  have hr_r0 : F₀.root r = r := hF₀.root_of_parent_none r hr_a0 hr_p0
  have hr_red0 : isRed id i F₀ r = true :=
    (isRed_eq_true_iff id i F₀ r).2 ⟨hr_a0, by rw [hr_r0]; exact hu_bit⟩
  obtain ⟨j₀, hj₀_lt, hdec, _⟩ := exists_decline_step G hb hid hcard i hF₀ hr_red0 hr_p0
  have hfrozen := declined_red_tree_frozen G b hid i hF₀ hr_red0 hr_p0 hdec (phaseSteps b)
    (Nat.succ_le_of_lt hj₀_lt)
  have hu_in : u ∈ treeFinset Ft r := (mem_treeFinset Ft r u).2 ⟨hu_a, rfl⟩
  exact hfrozen.2.1 u hu_in v hv hadj

/-- **Claim 2.5 (Deletion Claim, `claim:deletion`, `main.tex:678-689`)**:
For `1 ≤ b` and `|V| ≤ 2 ^ b`, the number of deleted nodes in phase `i` satisfies
`2 * b * (|V(F_0)| - |V(F_t)|) ≤ |V(F_t)| ≤ |V(F_0)|`, and consequently
`|V(F_t)| ≥ (1 - 1 / (2b)) |V(F_0)| ≥ |V(F_0)| - |V_init| / (2b)`. -/
theorem deletion_claim_nat {b : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hcard : Fintype.card V ≤ 2 ^ b) (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) :
    let Ft := phaseForestSeq G b id i F₀ (phaseSteps b)
    Ft.aliveFinset ⊆ F₀.aliveFinset ∧
    2 * b * (F₀.aliveFinset.card - Ft.aliveFinset.card) ≤ Ft.aliveFinset.card := by
  set Ft := phaseForestSeq G b id i F₀ (phaseSteps b)
  have hsub : Ft.aliveFinset ⊆ F₀.aliveFinset := by
    intro u hu
    rw [ForestState.mem_aliveFinset] at hu ⊢
    have := phaseForestSeq_alive_mono G b id i F₀ (Nat.zero_le _) hu
    rwa [phaseForestSeq_zero] at this
  refine ⟨hsub, ?_⟩
  set R := F₀.rootFinset.filter fun r => isRed id i F₀ r = true
  -- For each red root `r ∈ R`, pick its unique decline step `j₀ < phaseSteps b`.
  have hex_dec : ∀ r ∈ R, ∃ j₀ < phaseSteps b,
      redGrows G b id i (phaseForestSeq G b id i F₀ j₀) r = false ∧
      ∀ k < j₀, redGrows G b id i (phaseForestSeq G b id i F₀ k) r = true := by
    intro r hr
    simp only [R, Finset.mem_filter, ForestState.mem_rootFinset] at hr
    exact exists_decline_step G hb hid hcard i hF₀ hr.2 hr.1.2
  -- Define the set of vertices blamed on red root `r` at its unique decline step.
  classical
  let decStep (r : V) : ℕ :=
    if h : r ∈ R then Classical.choose (hex_dec r h) else 0
  let blamed (r : V) : Finset V :=
    let Fj := phaseForestSeq G b id i F₀ (decStep r)
    ((proposerFinset G id i Fj).filter fun v => targetRoot G id i Fj v = some r).biUnion
      (subtreeFinset Fj)
  have hdel_sub : F₀.aliveFinset \ Ft.aliveFinset ⊆ R.biUnion blamed := by
    intro u hu
    simp only [Finset.mem_sdiff, ForestState.mem_aliveFinset] at hu
    obtain ⟨hu0, hut⟩ := hu
    have hut_f : Ft.alive u = false := Bool.eq_false_iff.2 hut
    -- Find the step `j < phaseSteps b` where `u` transitions from alive to dead.
    have hex_j : ∃ j < phaseSteps b,
        (phaseForestSeq G b id i F₀ j).alive u = true ∧
        (phaseForestSeq G b id i F₀ (j + 1)).alive u = false := by
      suffices h : ∀ k, (phaseForestSeq G b id i F₀ k).alive u = false →
          ∃ j < k, (phaseForestSeq G b id i F₀ j).alive u = true ∧
            (phaseForestSeq G b id i F₀ (j + 1)).alive u = false from
        h (phaseSteps b) hut_f
      intro k hk
      induction k with
      | zero => rw [phaseForestSeq_zero, hu0] at hk; cases hk
      | succ k ih =>
        cases hk_prev : (phaseForestSeq G b id i F₀ k).alive u with
        | true => exact ⟨k, Nat.lt_succ_self k, hk_prev, hk⟩
        | false =>
          obtain ⟨j, hjk, hj1, hj2⟩ := ih hk_prev
          exact ⟨j, Nat.lt_succ_of_lt hjk, hj1, hj2⟩
    obtain ⟨j, hj_lt, hja, hjd⟩ := hex_j
    set Fj := phaseForestSeq G b id i F₀ j
    have hFj : ValidForest G Fj := validForest_phaseForestSeq G b hid i hF₀ j
    rw [phaseForestSeq_succ] at hjd
    -- `u` must be blue in `Fj` with proposing ancestor `v` and declined target red root `r`.
    have hu_blue : isBlue id i Fj u = true := by
      rcases (isRed_xor_isBlue id i Fj u).2 hja with hred | hblue
      · have := (stepForest_of_isRed G b hred).1
        rw [this] at hjd; cases hjd
      · exact hblue
    cases hhi : highestRedAdj G id i Fj u with
    | none =>
      have := (stepForest_of_isBlue_none G b hu_blue hhi).1
      rw [this] at hjd; cases hjd
    | some v =>
      obtain ⟨hvu, hv_prop⟩ := (highestRedAdj_eq_some_iff G hFj hu_blue v).1 hhi
      obtain ⟨hv_blue, hv_has, _⟩ := (isProposer_iff G id i Fj v).1 hv_prop
      cases hw : bestRedNbr G id i Fj v with
      | none =>
        have hnr := (bestRedNbr_eq_none_iff G id i Fj v).1 hw
        rw [hv_has] at hnr; cases hnr
      | some w =>
        cases hacc : redGrows G b id i Fj (Fj.root w) with
        | true =>
          have := (stepForest_of_isBlue_accepted G hid hu_blue hhi hw hacc).1
          rw [this] at hjd; cases hjd
        | false =>
          set r := Fj.root w
          obtain ⟨⟨_, hw_red⟩, _⟩ := (bestRedNbr_eq_some_iff G hid i Fj v w).1 hw
          obtain ⟨hw_a, hw_bit⟩ := (isRed_eq_true_iff id i Fj w).1 hw_red
          have hr_aj : Fj.alive r = true := hFj.root_alive w hw_a
          have hr_pj : Fj.parent r = none := hFj.root_parent_none hw_a
          obtain ⟨hr_a0, hr_p0⟩ := phaseForestSeq_root_imp G b hid i hF₀ j hr_aj hr_pj
          have hr_r0 : F₀.root r = r := hF₀.root_of_parent_none r hr_a0 hr_p0
          have hr_red0 : isRed id i F₀ r = true :=
            (isRed_eq_true_iff id i F₀ r).2 ⟨hr_a0, by rw [hr_r0]; exact hw_bit⟩
          have hrR : r ∈ R := by
            simp only [R, Finset.mem_filter, ForestState.mem_rootFinset]
            exact ⟨⟨hr_a0, hr_p0⟩, hr_red0⟩
          have hdec_spec := Classical.choose_spec (hex_dec r hrR)
          have hdec_eq : decStep r = j := by
            simp only [decStep, hrR, ↓reduceDIte]
            set j₀ := Classical.choose (hex_dec r hrR)
            rcases lt_trichotomy j₀ j with hlt | heq | hgt
            · exfalso
              have hfr :=
                declined_red_tree_frozen G b hid i hF₀ hr_red0 hr_p0 hdec_spec.2.1 j
                  (Nat.succ_le_of_lt hlt)
              have ht_r : targetRoot G id i Fj v = some r :=
                (targetRoot_eq_some_iff G id i Fj v r).2 ⟨w, hw, rfl⟩
              have hv_pos : 0 < (subtreeFinset Fj v).card :=
                Finset.card_pos.2 ⟨v, (mem_subtreeFinset Fj v v).2
                  (IsAncestor.refl ((isBlue_eq_true_iff id i Fj v).1 hv_blue).1)⟩
              have hpw_pos : 0 < proposedWeight G id i Fj r :=
                lt_of_lt_of_le hv_pos (card_subtree_le_proposedWeight G hFj hv_prop ht_r)
              have hpw0 : proposedWeight G id i Fj r = 0 := hfr.2.2.1
              omega
            · exact heq
            · exfalso
              have hgrow := hdec_spec.2.2 j hgt
              rw [hacc] at hgrow; cases hgrow
          rw [Finset.mem_biUnion]
          refine ⟨r, hrR, ?_⟩
          simp only [blamed, hdec_eq, Finset.mem_biUnion, Finset.mem_filter, mem_subtreeFinset]
          exact ⟨v, ⟨(mem_proposerFinset_iff G hFj v).2 hv_prop,
            (targetRoot_eq_some_iff G id i Fj v r).2 ⟨w, hw, rfl⟩⟩, hvu⟩
  have hblamed_bound : ∀ r ∈ R, 2 * b * (blamed r).card ≤ (treeFinset Ft r).card := by
    intro r hrR
    have hr_spec : (F₀.alive r = true ∧ F₀.parent r = none) ∧ isRed id i F₀ r = true := by
      simpa only [R, Finset.mem_filter, ForestState.mem_rootFinset] using hrR
    have hdec_spec := Classical.choose_spec (hex_dec r hrR)
    set j₀ := decStep r
    have hj₀_eq : j₀ = Classical.choose (hex_dec r hrR) := by simp [j₀, decStep, hrR]
    have hj₀_lt : j₀ < phaseSteps b := hj₀_eq ▸ hdec_spec.1
    have hdec_j₀ : redGrows G b id i (phaseForestSeq G b id i F₀ j₀) r = false :=
      hj₀_eq ▸ hdec_spec.2.1
    set Fj₀ := phaseForestSeq G b id i F₀ j₀
    have hFj₀ : ValidForest G Fj₀ := validForest_phaseForestSeq G b hid i hF₀ j₀
    have hcard_blamed : (blamed r).card = proposedWeight G id i Fj₀ r :=
      card_biUnion_proposers_eq_proposedWeight G hFj₀ r
    have hlt_tree : 2 * b * proposedWeight G id i Fj₀ r < (treeFinset Fj₀ r).card :=
      (redGrows_eq_false_iff G b id i Fj₀ r).1 hdec_j₀
    have hfrozen :=
      declined_red_tree_frozen G b hid i hF₀ hr_spec.2 hr_spec.1.2 hdec_j₀ (phaseSteps b)
        (Nat.succ_le_of_lt hj₀_lt)
    rw [hcard_blamed, hfrozen.1]
    exact Nat.le_of_lt hlt_tree
  have hR_disj : (R : Set V).PairwiseDisjoint (treeFinset Ft) := by
    intro r₁ _ r₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_treeFinset] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)
  have hR_sub : R.biUnion (treeFinset Ft) ⊆ Ft.aliveFinset := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨r, _, hxr⟩ := hx
    rw [mem_treeFinset] at hxr
    exact (ForestState.mem_aliveFinset Ft x).2 hxr.1
  calc
    2 * b * (F₀.aliveFinset.card - Ft.aliveFinset.card)
        = 2 * b * (F₀.aliveFinset \ Ft.aliveFinset).card := by
          rw [Finset.card_sdiff_of_subset hsub]
    _ ≤ 2 * b * (R.biUnion blamed).card := Nat.mul_le_mul_left _ (Finset.card_le_card hdel_sub)
    _ ≤ 2 * b * ∑ r ∈ R, (blamed r).card := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ r ∈ R, 2 * b * (blamed r).card := Finset.mul_sum R (fun r => (blamed r).card) (2 * b)
    _ ≤ ∑ r ∈ R, (treeFinset Ft r).card := Finset.sum_le_sum hblamed_bound
    _ = (R.biUnion (treeFinset Ft)).card := (Finset.card_biUnion hR_disj).symm
    _ ≤ Ft.aliveFinset.card := Finset.card_le_card hR_sub

/-- **Claim 2.5 (Deletion Claim, real-valued form, `claim:deletion`, `main.tex:680`)**:
`|V(F_t)| ≥ (1 - 1 / (2b)) |V(F_0)| ≥ |V(F_0)| - |V| / (2b)`. -/
theorem deletion_claim {b : ℕ} (hb : 1 ≤ b) {id : V → ℕ} (hid : Function.Injective id)
    (hcard : Fintype.card V ≤ 2 ^ b) (i : ℕ) {F₀ : ForestState V} (hF₀ : ValidForest G F₀) :
    let Ft := phaseForestSeq G b id i F₀ (phaseSteps b)
    (1 - 1 / (2 * (b : ℝ))) * (F₀.aliveFinset.card : ℝ) ≤ (Ft.aliveFinset.card : ℝ) ∧
    (F₀.aliveFinset.card : ℝ) - (Fintype.card V : ℝ) / (2 * (b : ℝ)) ≤
      (1 - 1 / (2 * (b : ℝ))) * (F₀.aliveFinset.card : ℝ) := by
  obtain ⟨hsub, hdel⟩ := deletion_claim_nat G hb hid hcard i hF₀
  set Ft := phaseForestSeq G b id i F₀ (phaseSteps b)
  have hle_card : Ft.aliveFinset.card ≤ F₀.aliveFinset.card := Finset.card_le_card hsub
  have hdel_le : 2 * b * (F₀.aliveFinset.card - Ft.aliveFinset.card) ≤ F₀.aliveFinset.card :=
    hdel.trans hle_card
  have h2b_pos : (0 : ℝ) < 2 * (b : ℝ) := by positivity
  have hdel_r :
      2 * (b : ℝ) * ((F₀.aliveFinset.card : ℝ) - (Ft.aliveFinset.card : ℝ)) ≤
        (F₀.aliveFinset.card : ℝ) := by
    have hcast :
        ((2 * b * (F₀.aliveFinset.card - Ft.aliveFinset.card) : ℕ) : ℝ) ≤
          (F₀.aliveFinset.card : ℝ) := Nat.cast_le.2 hdel_le
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle_card] at hcast
    exact hcast
  have hF0_le_V : (F₀.aliveFinset.card : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.2 (Finset.card_le_univ _)
  constructor
  · have h1 : (F₀.aliveFinset.card : ℝ) - (Ft.aliveFinset.card : ℝ) ≤
        (F₀.aliveFinset.card : ℝ) / (2 * (b : ℝ)) :=
      (le_div_iff₀' h2b_pos).2 hdel_r
    linarith [show (1 - 1 / (2 * (b : ℝ))) * (F₀.aliveFinset.card : ℝ) =
      (F₀.aliveFinset.card : ℝ) - (F₀.aliveFinset.card : ℝ) / (2 * (b : ℝ)) by ring]
  · have h2 : (F₀.aliveFinset.card : ℝ) / (2 * (b : ℝ)) ≤
        (Fintype.card V : ℝ) / (2 * (b : ℝ)) :=
      div_le_div_of_nonneg_right hF0_le_V (le_of_lt h2b_pos)
    linarith [show (1 - 1 / (2 * (b : ℝ))) * (F₀.aliveFinset.card : ℝ) =
      (F₀.aliveFinset.card : ℝ) - (F₀.aliveFinset.card : ℝ) / (2 * (b : ℝ)) by ring]

/-! ### Preservation of Invariants I, II, III across all `b` phases -/

/-- Exact radius bound `R_i = 4 i b²` for Invariant I at the beginning of phase `i`. -/
@[expose] def phaseRadius (b i : ℕ) : ℕ := 4 * i * b ^ 2

/-- For every `i < b`, `phaseRadius b i ≤ phaseDepthBound b`. -/
theorem phaseRadius_le_phaseDepthBound {b i : ℕ} (hi : i < b) :
    phaseRadius b i ≤ phaseDepthBound b := by
  rw [phaseDepthBound_eq_four_mul_cube]
  unfold phaseRadius
  have h1 : 4 * i * b ^ 2 ≤ 4 * b * b ^ 2 :=
    Nat.mul_le_mul_right (b ^ 2) (Nat.mul_le_mul_left 4 (Nat.le_of_lt hi))
  have h2 : 4 * b * b ^ 2 = 4 * b ^ 3 := by ring
  omega

/-- For every `i < b`, `phaseRadius b i + 2 * phaseSteps b ≤ phaseDepthBound b`. -/
theorem phaseRadius_add_two_phaseSteps_le {b i : ℕ} (hi : i < b) :
    phaseRadius b i + 2 * phaseSteps b ≤ phaseDepthBound b := by
  rw [phaseSteps_eq_two_mul_sq, phaseDepthBound_eq_four_mul_cube]
  unfold phaseRadius
  have h1 : 4 * (i + 1) * b ^ 2 ≤ 4 * b * b ^ 2 :=
    Nat.mul_le_mul_right (b ^ 2) (Nat.mul_le_mul_left 4 hi)
  have h2 : 4 * b * b ^ 2 = 4 * b ^ 3 := by ring
  have h3 : 4 * i * b ^ 2 + 2 * (2 * b ^ 2) = 4 * (i + 1) * b ^ 2 := by ring
  omega

/-- The three construction invariants (`main.tex:571-575`) after `i` phases (`0 ≤ i ≤ b`), relative
to an initial active vertex subset `active : V → Bool`. -/
structure PhaseInvariants (b : ℕ) (id : V → ℕ) (active : V → Bool) (i : ℕ)
    (F : ForestState V) : Prop where
  /-- `F` is a valid rooted forest. -/
  valid : ValidForest G F
  /-- All alive vertices of `F` belong to the initial active set. -/
  alive_sub : ∀ u, F.alive u = true → active u = true
  /-- Invariant I (Ruling Invariant): `Q_i = F.rootSet` is `(4 i b²)`-ruling in `G[V_i]`. -/
  ruling : IsRulingSet (G.induce F.aliveSet) (phaseRadius b i) {q | F.parent q.1 = none}
  /-- Invariant II (Separation Invariant): terminals in the same connected component of `G[V_i]`
  coincide in their first `i` identifier bits. -/
  separation : ∀ q₁ q₂, (hq₁ : F.alive q₁ = true) → (hq₂ : F.alive q₂ = true) →
    F.parent q₁ = none → F.parent q₂ = none →
    (G.induce F.aliveSet).Reachable ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ →
    ∀ k < i, (id q₁).testBit k = (id q₂).testBit k
  /-- Invariant III (Deletion Invariant, integer form): `2 b |V_i| ≥ (2 b - i) |V_0|`. -/
  deletion : (2 * b - i) * (Finset.univ.filter fun v => active v = true).card ≤
    2 * b * F.aliveFinset.card

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- Base case (`i = 0`): `initForest active` satisfies all three invariants (`main.tex:577`). -/
theorem phaseInvariants_zero (b : ℕ) (id : V → ℕ) (active : V → Bool) :
    PhaseInvariants G b id active 0 (initForest active) where
  valid := validForest_initForest G active
  alive_sub _ hu := hu
  ruling := by
    rw [isRulingSet_iff]
    rintro ⟨v, hv⟩
    exact ⟨⟨v, hv⟩, rfl, by rw [SimpleGraph.edist_self]; exact bot_le⟩
  separation _ _ _ _ _ _ _ k hk := by omega
  deletion := by
    have hEq : (initForest active).aliveFinset = Finset.univ.filter fun v => active v = true := by
      ext u
      simp only [ForestState.mem_aliveFinset, initForest_alive, Finset.mem_filter,
        Finset.mem_univ, true_and]
    rw [Nat.sub_zero, hEq]

/-- Induction step (`i → i + 1` for `i < b`): `runPhase` preserves all three construction
invariants (`main.tex:618-689`). -/
theorem phaseInvariants_step {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hcard : Fintype.card V ≤ 2 ^ b) {active : V → Bool} {i : ℕ} (hi : i < b)
    {F_prev : ForestState V} (hinv : PhaseInvariants G b id active i F_prev) :
    PhaseInvariants G b id active (i + 1) (runPhase G b id i F_prev) := by
  have hb : 1 ≤ b := by omega
  set F₀ := phaseInitForest G b id F_prev
  set Ft := runPhase G b id i F_prev
  have hRD : phaseRadius b i ≤ phaseDepthBound b := phaseRadius_le_phaseDepthBound hi
  let isRootPrev : V → Bool := fun u => F_prev.alive u && (F_prev.parent u).isNone
  have hrul_prev :
      IsRulingSet (G.induce {v : V | F_prev.alive v = true}) (phaseRadius b i)
        {q | isRootPrev q.1 = true} := by
    rw [isRulingSet_iff]
    intro v
    obtain ⟨q, hqp, hed⟩ := isRulingSet_iff.1 hinv.ruling v
    refine ⟨q, ?_, hed⟩
    have hqa : F_prev.alive q.1 = true := q.2
    have hqp' : F_prev.parent q.1 = none := hqp
    exact Bool.and_eq_true_iff.2 ⟨hqa, Option.isNone_iff_eq_none.2 hqp'⟩
  obtain ⟨hF₀_alive, hF₀_valid, hF₀_roots, hF₀_depth, hF₀_bfs⟩ :=
    bfsForest_properties G hid hRD hrul_prev
  have hF₀_def : F₀ = bfsForest G id F_prev.alive isRootPrev (phaseDepthBound b) := rfl
  rw [← hF₀_def] at hF₀_alive hF₀_valid hF₀_roots hF₀_depth hF₀_bfs
  have hFt_valid : ValidForest G Ft := validForest_phaseForestSeq G b hid i hF₀_valid (phaseSteps b)
  have hFt_sub_F₀ : ∀ u, Ft.alive u = true → F₀.alive u = true := fun u hu => by
    have := phaseForestSeq_alive_mono G b id i F₀ (Nat.zero_le _) hu
    rwa [phaseForestSeq_zero] at this
  have hFt_sub_prev : ∀ u, Ft.alive u = true → F_prev.alive u = true := fun u hu => by
    have := hFt_sub_F₀ u hu
    rwa [hF₀_alive] at this
  have hFt_root_prev : ∀ r, Ft.alive r = true → Ft.parent r = none →
      F_prev.alive r = true ∧ F_prev.parent r = none := by
    intro r hr_a hr_p
    obtain ⟨hr_a0, hr_p0⟩ := phaseForestSeq_root_imp G b hid i hF₀_valid (phaseSteps b) hr_a hr_p
    rw [hF₀_alive] at hr_a0
    have hr_ir : isRootPrev r = true := (hF₀_roots r hr_a0).1 hr_p0
    have hr_and := Bool.and_eq_true_iff.1 hr_ir
    exact ⟨hr_a0, Option.isNone_iff_eq_none.1 hr_and.2⟩
  constructor
  · exact hFt_valid
  · intro u hu
    exact hinv.alive_sub u (hFt_sub_prev u hu)
  · -- Invariant I (Ruling Invariant) from Claim 2.3.
    rw [isRulingSet_iff]
    rintro ⟨u, hu⟩
    have hrc := ruling_claim G b hid i hF₀_valid (fun w v hw hv hadj =>
      hF₀_bfs w v (hF₀_alive ▸ hw) (hF₀_alive ▸ hv) hadj) (phaseSteps b)
    have hdu_bound : Ft.depth u ≤ phaseRadius b (i + 1) := by
      have hu0 : F_prev.alive u = true := hFt_sub_prev u hu
      have hd0_le : F₀.depth u ≤ phaseRadius b i := hF₀_depth u hu0
      have hrad_eq : phaseRadius b (i + 1) = phaseRadius b i + 2 * phaseSteps b := by
        rw [phaseSteps_eq_two_mul_sq]
        simp only [phaseRadius]; ring
      rw [hrad_eq]
      rcases (isRed_xor_isBlue id i Ft u).2 hu with hred | hblue
      · exact (hrc.2 u hred).trans (Nat.add_le_add_right hd0_le _)
      · have hbe : Ft.depth u = F₀.depth u := hrc.1 u hblue
        omega
    refine ⟨⟨Ft.root u, hFt_valid.root_alive u hu⟩, hFt_valid.root_parent_none hu, ?_⟩
    exact (hFt_valid.edist_root_le_depth hu).trans (by exact_mod_cast hdu_bound)
  · -- Invariant II (Separation Invariant) from Claim 2.4.
    intro q₁ q₂ hq₁ hq₂ hp₁ hp₂ hreach k hk
    by_cases hki : k < i
    · -- Inherit bits `< i` from phase `i` via `V_{i+1} ⊆ V_i`.
      obtain ⟨hq₁_p, hp₁_p⟩ := hFt_root_prev q₁ hq₁ hp₁
      obtain ⟨hq₂_p, hp₂_p⟩ := hFt_root_prev q₂ hq₂ hp₂
      obtain ⟨p⟩ := hreach
      let incl : G.induce Ft.aliveSet →g G.induce F_prev.aliveSet :=
        ⟨fun x => ⟨x.1, hFt_sub_prev x.1 x.2⟩, fun h => h⟩
      have hreach_prev : (G.induce F_prev.aliveSet).Reachable ⟨q₁, hq₁_p⟩ ⟨q₂, hq₂_p⟩ :=
        ⟨p.map incl⟩
      exact hinv.separation q₁ q₂ hq₁_p hq₂_p hp₁_p hp₂_p hreach_prev k hki
    · -- Bit `k = i` agrees because red and blue nodes are non-adjacent in `F_t`.
      have hkeq : k = i := by omega
      subst k
      have hsep := separation_claim G hb hid hcard i hF₀_valid
      have hwalk_color : ∀ {x y : Ft.aliveSet}, (G.induce Ft.aliveSet).Walk x y →
          isRed id i Ft x.1 = isRed id i Ft y.1 := by
        intro x y p
        induction p with
        | nil => rfl
        | @cons a b c hab _ ih =>
          have hab_eq : isRed id i Ft a.1 = isRed id i Ft b.1 := by
            rcases (isRed_xor_isBlue id i Ft a.1).2 a.2 with ha_r | ha_b <;>
            rcases (isRed_xor_isBlue id i Ft b.1).2 b.2 with hb_r | hb_b
            · rw [ha_r, hb_r]
            · exact absurd hab (hsep a.1 b.1 ha_r hb_b)
            · exact absurd hab.symm (hsep b.1 a.1 hb_r ha_b)
            · have ha_nr : isRed id i Ft a.1 = false := by
                cases hr : isRed id i Ft a.1 with
                | false => rfl
                | true =>
                  have := (isRed_xor_isBlue id i Ft a.1).1 hr
                  rw [ha_b] at this; cases this
              have hb_nr : isRed id i Ft b.1 = false := by
                cases hr : isRed id i Ft b.1 with
                | false => rfl
                | true =>
                  have := (isRed_xor_isBlue id i Ft b.1).1 hr
                  rw [hb_b] at this; cases this
              rw [ha_nr, hb_nr]
          exact hab_eq.trans ih
      obtain ⟨p⟩ := hreach
      have hcol := hwalk_color p
      have hr₁ : Ft.root q₁ = q₁ := hFt_valid.root_of_parent_none q₁ hq₁ hp₁
      have hr₂ : Ft.root q₂ = q₂ := hFt_valid.root_of_parent_none q₂ hq₂ hp₂
      rw [isRed_of_alive _ _ _ hq₁, isRed_of_alive _ _ _ hq₂, hr₁, hr₂] at hcol
      exact Bool.not_inj hcol
  · -- Invariant III (Deletion Invariant) from Claim 2.5.
    obtain ⟨hsub, hdel⟩ := deletion_claim_nat G hb hid hcard i hF₀_valid
    have hF₀_card : F₀.aliveFinset.card = F_prev.aliveFinset.card := by
      congr 1
      ext u
      simp [ForestState.mem_aliveFinset, hF₀_alive]
    have hprev_le_act :
        F_prev.aliveFinset.card ≤ (Finset.univ.filter fun v => active v = true).card := by
      apply Finset.card_le_card
      intro u hu
      simp only [ForestState.mem_aliveFinset] at hu
      simp [hinv.alive_sub u hu]
    have hFt_le_F₀ : Ft.aliveFinset.card ≤ F₀.aliveFinset.card := Finset.card_le_card hsub
    have hdel_le : 2 * b * (F_prev.aliveFinset.card - Ft.aliveFinset.card) ≤
        (Finset.univ.filter fun v => active v = true).card := by
      rw [← hF₀_card]
      exact (hdel.trans hFt_le_F₀).trans (hF₀_card.symm ▸ hprev_le_act)
    have hinv_del := hinv.deletion
    have hsub_eq : 2 * b - i = (2 * b - (i + 1)) + 1 := by omega
    rw [hsub_eq, Nat.add_mul, one_mul] at hinv_del
    have hdiff :
        2 * b * F_prev.aliveFinset.card =
          2 * b * Ft.aliveFinset.card +
            2 * b * (F_prev.aliveFinset.card - Ft.aliveFinset.card) := by
      rw [← Nat.mul_add, Nat.add_sub_of_le (hF₀_card ▸ hFt_le_F₀)]
    omega

/-- All three construction invariants hold for every `i ≤ b`. -/
theorem runPhases_invariants {b : ℕ} {id : V → ℕ} (hid : Function.Injective id)
    (hcard : Fintype.card V ≤ 2 ^ b) (active : V → Bool) :
    ∀ i ≤ b, PhaseInvariants G b id active i (runPhases G b id active i) := by
  intro i hi
  induction i with
  | zero =>
    rw [runPhases_zero]
    exact phaseInvariants_zero G b id active
  | succ i ih =>
    rw [runPhases_succ]
    exact phaseInvariants_step G hid hcard (by omega) (ih (by omega))

/-- Partial cluster-ID assignment read off from a forest state: alive vertices output their root's
identifier `some (id (F.root u))`, dead vertices output `none`. -/
@[expose] def forestOutput (id : V → ℕ) (F : ForestState V) (u : V) : Option ℕ :=
  if F.alive u then some (id (F.root u)) else none

omit [Fintype V] [DecidableEq V] in
/-- For an alive vertex, `forestOutput` returns `some (id (F.root u))`. -/
theorem forestOutput_of_alive {id : V → ℕ} {F : ForestState V} {u : V} (h : F.alive u = true) :
    forestOutput id F u = some (id (F.root u)) := by
  simp [forestOutput, h]

omit [Fintype V] [DecidableEq V] in
/-- For a dead vertex, `forestOutput` returns `none`. -/
theorem forestOutput_of_not_alive {id : V → ℕ} {F : ForestState V} {u : V}
    (h : F.alive u = false) : forestOutput id F u = none := by
  simp [forestOutput, h]

omit [Fintype V] [DecidableEq V] in
/-- `forestOutput id F u` is `some _` iff `u` is alive in `F`. -/
theorem forestOutput_isSome (id : V → ℕ) (F : ForestState V) (u : V) :
    (forestOutput id F u).isSome = F.alive u := by
  cases h : F.alive u <;> simp [forestOutput, h]

/-- **End-of-phases combinatorial clustering theorem**:
For any `b : ℕ`, injective `b`-bit identifiers `id : V → ℕ` (`∀ v, id v < 2 ^ b`), and active
subset `active : V → Bool`, the forest `F_b = runPhases G b id active b` yields a partial cluster
assignment `out = forestOutput id F_b` such that:
1. Every clustered vertex is active (`(out u).isSome → active u = true`).
2. At least half of the active vertices are clustered (`2 * |V'| ≥ |U|`).
3. `clustersOfOutput out` is a strong low-diameter clustering of `G` with diameter at most `8 b³`.
-/
theorem runPhases_isLowDiameterClustering (b : ℕ) {id : V → ℕ} (hid : Function.Injective id)
    (hbits : ∀ v, id v < 2 ^ b) (active : V → Bool) :
    let Fb := runPhases G b id active b
    let out := forestOutput id Fb
    (∀ u, Fb.alive u = true → active u = true) ∧
    (Finset.univ.filter fun v => active v = true).card ≤ 2 * Fb.aliveFinset.card ∧
    IsLowDiameterClustering G (8 * b ^ 3) (clustersOfOutput out) := by
  have hcard : Fintype.card V ≤ 2 ^ b := by
    have h := Fintype.card_le_of_injective (fun v : V => (⟨id v, hbits v⟩ : Fin (2 ^ b)))
      (fun u v heq => hid (congrArg Fin.val heq))
    simpa only [Fintype.card_fin] using h
  have hinv := runPhases_invariants G hid hcard active b le_rfl
  set Fb := runPhases G b id active b
  set out := forestOutput id Fb
  have hhalf : (Finset.univ.filter fun v => active v = true).card ≤ 2 * Fb.aliveFinset.card := by
    by_cases hb0 : b = 0
    · subst hb0
      have hEq : Fb.aliveFinset = Finset.univ.filter fun v => active v = true := by
        ext u
        simp only [Fb, runPhases_zero, ForestState.mem_aliveFinset, initForest_alive,
          Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hEq]
      omega
    · have hb : 1 ≤ b := by omega
      have hdel := hinv.deletion
      have h2b : 2 * b - b = b := by omega
      rw [h2b] at hdel
      have hmul : b * (Finset.univ.filter fun v => active v = true).card ≤
          b * (2 * Fb.aliveFinset.card) := by
        simpa only [mul_assoc, mul_left_comm] using hdel
      exact Nat.le_of_mul_le_mul_left hmul hb
  -- Two alive vertices reachable in `G[V_b]` share the exact same root in `Fb`.
  have hroot_eq_of_reachable :
      ∀ {u v : V} (hu : Fb.alive u = true) (hv : Fb.alive v = true),
        (G.induce Fb.aliveSet).Reachable ⟨u, hu⟩ ⟨v, hv⟩ → Fb.root u = Fb.root v := by
    intro u v hu hv hreach
    have hru_a := hinv.valid.root_alive u hu
    have hrv_a := hinv.valid.root_alive v hv
    have hru_p := hinv.valid.root_parent_none hu
    have hrv_p := hinv.valid.root_parent_none hv
    have hru_reach : (G.induce Fb.aliveSet).Reachable ⟨Fb.root u, hru_a⟩ ⟨u, hu⟩ :=
      SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hinv.valid.edist_root_le_depth hu))
    have hrv_reach : (G.induce Fb.aliveSet).Reachable ⟨Fb.root v, hrv_a⟩ ⟨v, hv⟩ :=
      SimpleGraph.reachable_of_edist_ne_top
        (ne_top_of_le_ne_top WithTop.coe_ne_top (hinv.valid.edist_root_le_depth hv))
    have hr_reach : (G.induce Fb.aliveSet).Reachable ⟨Fb.root u, hru_a⟩ ⟨Fb.root v, hrv_a⟩ :=
      hru_reach.trans (hreach.trans hrv_reach.symm)
    apply hid
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases hkb : k < b
    · exact hinv.separation (Fb.root u) (Fb.root v) hru_a hrv_a hru_p hrv_p hr_reach k hkb
    · rw [Nat.testBit_lt_two_pow ((hbits (Fb.root u)).trans_le (Nat.pow_le_pow_right (by omega)
        (by omega))),
        Nat.testBit_lt_two_pow ((hbits (Fb.root v)).trans_le (Nat.pow_le_pow_right (by omega)
        (by omega)))]
  -- Also every alive vertex `u` has `(G.induce {w | Fb.alive w ∧ Fb.root w = Fb.root u}).edist`
  -- to `Fb.root u` at most `4 b³`, using the Ruling Invariant and uniqueness of root per component.
  refine ⟨hinv.alive_sub, hhalf, ?_⟩
  refine ⟨clustersOfOutput_pairwiseDisjoint out, ?_, ?_⟩
  · -- Non-adjacency between distinct clusters.
    intro C₁ hC₁ C₂ hC₂ hne u hu v hv hadj
    obtain ⟨c₁, _, rfl⟩ := mem_clustersOfOutput_iff.1 hC₁
    obtain ⟨c₂, _, rfl⟩ := mem_clustersOfOutput_iff.1 hC₂
    have hu' : out u = some c₁ := hu
    have hv' : out v = some c₂ := hv
    have hu_a : Fb.alive u = true := by
      cases ha : Fb.alive u with
      | true => rfl
      | false => simp [out, forestOutput, ha] at hu'
    have hv_a : Fb.alive v = true := by
      cases ha : Fb.alive v with
      | true => rfl
      | false => simp [out, forestOutput, ha] at hv'
    have hrt_eq : Fb.root u = Fb.root v :=
      hroot_eq_of_reachable hu_a hv_a (SimpleGraph.Adj.reachable hadj)
    simp only [out, forestOutput, hu_a, hv_a, ↓reduceIte, Option.some.injEq] at hu' hv'
    have hc : c₁ = c₂ := hu'.symm.trans ((congrArg id hrt_eq).trans hv')
    exact hne (by subst hc; rfl)
  · -- Strong diameter bound `≤ 8 b³` on every cluster.
    intro C hC
    obtain ⟨c, ⟨v₀, hv₀⟩, rfl⟩ := mem_clustersOfOutput_iff.1 hC
    have hv₀_a : Fb.alive v₀ = true := by
      cases ha : Fb.alive v₀ with
      | true => rfl
      | false => simp [forestOutput, ha] at hv₀
    set r := Fb.root v₀
    have hc_eq : c = id r := by
      simp only [forestOutput, hv₀_a, ↓reduceIte, Option.some.injEq] at hv₀
      exact hv₀.symm
    have hC_char : ∀ x, x ∈ {v : V | out v = some c} ↔ Fb.alive x = true ∧ Fb.root x = r := by
      intro x
      simp only [Set.mem_ofPred_eq, out, forestOutput, hc_eq]
      cases hx : Fb.alive x with
      | false => simp
      | true =>
        simp only [↓reduceIte, Option.some.injEq, true_and]
        exact ⟨fun h => hid h, fun h => congrArg id h⟩
    have hr_a : Fb.alive r = true := hinv.valid.root_alive v₀ hv₀_a
    have hr_p : Fb.parent r = none := hinv.valid.root_parent_none hv₀_a
    have hr_r : Fb.root r = r := hinv.valid.root_of_parent_none r hr_a hr_p
    have hr_in : r ∈ {v : V | out v = some c} := (hC_char r).2 ⟨hr_a, hr_r⟩
    -- Every `x ∈ C` has distance at most `4 b³` to `r` inside `G[C]`.
    have hed_to_r : ∀ (x : {v : V | out v = some c}),
        (G.induce {v : V | out v = some c}).edist ⟨r, hr_in⟩ x ≤ (phaseRadius b b : ℕ∞) := by
      rintro ⟨x, hx⟩
      obtain ⟨hx_a, hx_r⟩ := (hC_char x).1 hx
      obtain ⟨⟨q, hq_a⟩, hq_p, hed_qx⟩ := isRulingSet_iff.1 hinv.ruling ⟨x, hx_a⟩
      have hq_reach : (G.induce Fb.aliveSet).Reachable ⟨q, hq_a⟩ ⟨x, hx_a⟩ :=
        SimpleGraph.reachable_of_edist_ne_top (ne_top_of_le_ne_top WithTop.coe_ne_top hed_qx)
      have hq_eq_r : q = r := by
        have h1 := hroot_eq_of_reachable hq_a hx_a hq_reach
        have hqr : Fb.root q = q := hinv.valid.root_of_parent_none q hq_a hq_p
        exact hqr.symm.trans (h1.trans hx_r)
      subst hq_eq_r
      -- Lift a shortest walk in `G[Fb.aliveSet]` from `r` to `x` into `G[C]`: every vertex on the
      -- walk is reachable from `r`, hence has root `r` and lies in `C`.
      obtain ⟨w, hw_len⟩ := hq_reach.exists_walk_length_eq_dist
      have hdist_le : (G.induce Fb.aliveSet).dist ⟨r, hq_a⟩ ⟨x, hx_a⟩ ≤ phaseRadius b b := by
        cases hed : (G.induce Fb.aliveSet).edist ⟨r, hq_a⟩ ⟨x, hx_a⟩ with
        | top => rw [hed] at hed_qx; simp at hed_qx
        | coe k =>
          rw [hed] at hed_qx
          rw [SimpleGraph.dist, hed]
          exact Nat.cast_le.1 hed_qx
      have hw_mem : ∀ z ∈ w.support, z.1 ∈ {v : V | out v = some c} := by
        intro z hz
        have hrz : (G.induce Fb.aliveSet).Reachable ⟨r, hq_a⟩ z :=
          ⟨w.takeUntil z hz⟩
        have hrt_z : Fb.root z.1 = r :=
          (hroot_eq_of_reachable hq_a z.2 hrz).symm.trans hr_r
        exact (hC_char z.1).2 ⟨z.2, hrt_z⟩
      -- Map walk `w` into `G[C]`.
      have hlift : ∀ {a b' : Fb.aliveSet} (p : (G.induce Fb.aliveSet).Walk a b'),
          (∀ z ∈ p.support, z.1 ∈ {v : V | out v = some c}) →
          ∃ (ha : a.1 ∈ {v : V | out v = some c}) (hb' : b'.1 ∈ {v : V | out v = some c}),
            (G.induce {v : V | out v = some c}).edist ⟨a.1, ha⟩ ⟨b'.1, hb'⟩ ≤ p.length := by
        intro a b' p hp
        induction p with
        | nil =>
          refine ⟨hp _ (SimpleGraph.Walk.start_mem_support _),
            hp _ (SimpleGraph.Walk.start_mem_support _), ?_⟩
          rw [SimpleGraph.edist_self]; exact bot_le
        | @cons u₁ u₂ u₃ hadj p' ih =>
          have hu₁ : u₁.1 ∈ {v : V | out v = some c} :=
            hp u₁ (SimpleGraph.Walk.start_mem_support _)
          have hp' : ∀ z ∈ p'.support, z.1 ∈ {v : V | out v = some c} :=
            fun z hz => hp z (List.mem_cons_of_mem u₁ hz)
          obtain ⟨hu₂, hu₃, hle'⟩ := ih hp'
          refine ⟨hu₁, hu₃, ?_⟩
          have hstep :
              (G.induce {v : V | out v = some c}).edist ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ ≤ 1 :=
            le_of_eq ((SimpleGraph.edist_eq_one_iff_adj
              (G := G.induce {v : V | out v = some c})).2 hadj)
          calc
            (G.induce {v : V | out v = some c}).edist ⟨u₁.1, hu₁⟩ ⟨u₃.1, hu₃⟩
                ≤ (G.induce {v : V | out v = some c}).edist ⟨u₁.1, hu₁⟩ ⟨u₂.1, hu₂⟩ +
                    (G.induce {v : V | out v = some c}).edist ⟨u₂.1, hu₂⟩ ⟨u₃.1, hu₃⟩ :=
                  SimpleGraph.edist_triangle
            _ ≤ 1 + (p'.length : ℕ∞) := add_le_add hstep hle'
            _ = ((p'.length + 1 : ℕ) : ℕ∞) := by push_cast; ring
      obtain ⟨_, _, hle_w⟩ := hlift w hw_mem
      exact hle_w.trans (by exact_mod_cast (hw_len.le.trans hdist_le))
    rw [SimpleGraph.ediam_le_iff]
    intro x y
    calc
      (G.induce {v : V | out v = some c}).edist x y
          ≤ (G.induce {v : V | out v = some c}).edist x ⟨r, hr_in⟩ +
              (G.induce {v : V | out v = some c}).edist ⟨r, hr_in⟩ y :=
            SimpleGraph.edist_triangle
      _ = (G.induce {v : V | out v = some c}).edist ⟨r, hr_in⟩ x +
            (G.induce {v : V | out v = some c}).edist ⟨r, hr_in⟩ y := by
          rw [SimpleGraph.edist_comm]
      _ ≤ (phaseRadius b b : ℕ∞) + (phaseRadius b b : ℕ∞) :=
          add_le_add (hed_to_r x) (hed_to_r y)
      _ = ((8 * b ^ 3 : ℕ) : ℕ∞) := by
          have heq : phaseRadius b b + phaseRadius b b = 8 * b ^ 3 := by
            simp only [phaseRadius]; ring
          exact_mod_cast heq

end PhaseAnalysis

end Papers.arxiv_2210_11784
