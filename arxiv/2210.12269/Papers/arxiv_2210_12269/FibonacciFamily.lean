module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Spahn, Doron Zeilberger, "Variations
   on the Missionaries and Cannibals Problem", arXiv:2210.12269,
   https://arxiv.org/abs/2210.12269. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2210_12269.Defs

/-!
# Zero-Slack Walk Counting and the Fibonacci Family

Establishes the general headcount lower bound (zero-slack principle) for the generalized
Missionaries and Cannibals problem and proves the Fibonacci conjecture from Spahn and Zeilberger
(`arXiv:2210.12269`): for `(M, C, B, d) = (i + 5, i, 3, 1)` with `i ≥ 3`, the minimal crossing
length is `2 * i + 3` and the number of shortest solutions is `Nat.fib (i + 4)`.

## Main declarations

- `Papers.arxiv_2210_12269.headcountDrop`: maximum net headcount decrease after `t` crossings.
- `Papers.arxiv_2210_12269.exactCount`: `mcWalkDP` evaluated at an exact-sum bank pair.
- `Papers.arxiv_2210_12269.exactDPList`: computable linear-time zero-slack DP table.
- `Papers.arxiv_2210_12269.mcWalkCount_eq_zero_of_lt_zeroSlack`: lower bound on crossing length.
- `Papers.arxiv_2210_12269.fibonacciFamily_minLength`: minimal length `2 * i + 3` for `i ≥ 1`.
- `Papers.arxiv_2210_12269.fibonacciFamily_conjecture_proved`: `mcSolutionCount (i + 5) i 3 1 =
  Nat.fib (i + 4)` for `i ≥ 3`.
- `Papers.arxiv_2210_12269.fibonacciFamily_first_eight`: first eight terms
  `[4, 4, 13, 21, 34, 55, 89, 144]`.
-/

public section

namespace Papers.arxiv_2210_12269

/-! ### General Zero-Slack Headcount Machinery -/

/-- Maximum possible drop in first-bank headcount `m + c` after `t` crossings with boat capacity
`B`, starting from the first bank (`b = true`). -/
@[expose] def headcountDrop (B t : ℕ) : ℕ :=
  if t % 2 = 0 then (t / 2) * (B - 1) else (t / 2) * (B - 1) + B

@[simp]
lemma headcountDrop_zero (B : ℕ) : headcountDrop B 0 = 0 := by
  simp [headcountDrop]

lemma headcountDrop_even (B k : ℕ) : headcountDrop B (2 * k) = k * (B - 1) := by
  simp [headcountDrop]

lemma headcountDrop_odd (B k : ℕ) : headcountDrop B (2 * k + 1) = k * (B - 1) + B := by
  have h1 : (2 * k + 1) % 2 = 1 := by omega
  have h2 : (2 * k + 1) / 2 = k := by omega
  simp [headcountDrop, h1, h2]

lemma headcountDrop_succ_of_even {B t : ℕ} (ht : t % 2 = 0) :
    headcountDrop B (t + 1) = headcountDrop B t + B := by
  have h1 : (t + 1) % 2 = 1 := by omega
  have h2 : (t + 1) / 2 = t / 2 := by omega
  simp [headcountDrop, ht, h1, h2]

lemma headcountDrop_succ_of_odd {B t : ℕ} (hB : 1 ≤ B) (ht : t % 2 = 1) :
    headcountDrop B (t + 1) + 1 = headcountDrop B t := by
  have h1 : (t + 1) % 2 = 0 := by omega
  have h2 : (t + 1) / 2 = t / 2 + 1 := by omega
  have h3 : t % 2 ≠ 0 := by omega
  simp only [headcountDrop, h1, h2, h3, ↓reduceIte]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Any state with positive `mcWalkDP` at step `t` has the forced boat parity, satisfies the
headcount lower bound `M + C ≤ m + c + headcountDrop B t`, and is legal whenever `mcStart` is
legal. -/
theorem mcWalkDP_ne_zero_props {M C B d t : ℕ} (hB : 1 ≤ B) {v : MCState M C}
    (hv : mcWalkDP M C B d t v ≠ 0) :
    v.2.2 = decide (t % 2 = 0) ∧
    M + C ≤ v.1.val + v.2.1.val + headcountDrop B t ∧
    (isLegalState M C d (mcStart M C) → isLegalState M C d v) := by
  induction t generalizing v with
  | zero =>
    rw [mcWalkDP_zero] at hv
    have heq : v = mcStart M C := by
      by_contra hne
      simp [hne] at hv
    subst heq
    exact ⟨rfl, by simp, id⟩
  | succ t ih =>
    rw [mcWalkDP_succ] at hv
    have hex : ∃ u : MCState M C, (mcDigraph M C B d).Adj u v ∧ mcWalkDP M C B d t u ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with hadj
      · exact hall u hadj
      · rfl
    obtain ⟨u, hadj, hu⟩ := hex
    obtain ⟨hpar, hhc, _⟩ := ih hu
    rw [mcDigraph_adj_iff] at hadj
    rcases hadj with ⟨_, hvleg, hfwd | hbwd⟩
    · rcases hfwd with ⟨hu1, hv1, hm, hc, hboat⟩
      have hteven : t % 2 = 0 := by
        rw [hu1] at hpar
        exact of_decide_eq_true hpar.symm
      have ht1odd : (t + 1) % 2 ≠ 0 := by omega
      refine ⟨by simp [hv1, ht1odd], ?_, fun _ ↦ hvleg⟩
      rw [headcountDrop_succ_of_even hteven]
      rw [isLegalBoat_def] at hboat
      omega
    · rcases hbwd with ⟨hu1, hv1, hm, hc, hboat⟩
      have htodd : t % 2 = 1 := by
        rw [hu1] at hpar
        have hne : t % 2 ≠ 0 := of_decide_eq_false hpar.symm
        omega
      have ht1even : (t + 1) % 2 = 0 := by omega
      refine ⟨by simp [hv1, ht1even], ?_, fun _ ↦ hvleg⟩
      have hdrop := headcountDrop_succ_of_odd hB htodd
      rw [isLegalBoat_def] at hboat
      omega

/-- General zero-slack lower bound: when `M + C = k * (B - 1) + B` with `B ≥ 2`, there are no
legal walks from `mcStart M C` to `mcGoal M C` of length strictly less than `2 * k + 1`. -/
theorem mcWalkCount_eq_zero_of_lt_zeroSlack {M C B d k j : ℕ} (hB : 2 ≤ B)
    (hsum : M + C = k * (B - 1) + B) (hj : j < 2 * k + 1) :
    mcWalkCount M C B d j = 0 := by
  rw [mcWalkCount_eq_mcWalkDP]
  by_contra hne
  obtain ⟨hpar, hhc, _⟩ := mcWalkDP_ne_zero_props (by omega : 1 ≤ B) hne
  simp only [mcGoal_fst, mcGoal_snd_fst, mcGoal_snd_snd, zero_add] at hpar hhc
  have hjodd : j % 2 = 1 := by
    have h0 : j % 2 ≠ 0 := of_decide_eq_false hpar.symm
    omega
  have hq : j / 2 < k := by omega
  have hdrop : headcountDrop B j = (j / 2) * (B - 1) + B := by
    simp [headcountDrop, hjodd]
  rw [hdrop, hsum] at hhc
  have hmul : (j / 2) * (B - 1) < k * (B - 1) :=
    Nat.mul_lt_mul_of_pos_right hq (by omega)
  omega

/-- `mcWalkDP` evaluated at the bank counts `(m, c)` with the forced boat parity
`decide (t % 2 = 0)`, returning `0` outside `[0, M] × [0, C]`. -/
def exactCount (M C B d t m c : ℕ) : ℕ :=
  if h : m ≤ M ∧ c ≤ C then
    mcWalkDP M C B d t
      (⟨m, Nat.lt_succ_of_le h.1⟩, ⟨c, Nat.lt_succ_of_le h.2⟩, decide (t % 2 = 0))
  else 0

lemma exactCount_def (M C B d t m c : ℕ) :
    exactCount M C B d t m c =
      if h : m ≤ M ∧ c ≤ C then
        mcWalkDP M C B d t
          (⟨m, Nat.lt_succ_of_le h.1⟩, ⟨c, Nat.lt_succ_of_le h.2⟩, decide (t % 2 = 0))
      else 0 := by
  rfl

lemma exactCount_of_le {M C B d t m c : ℕ} (hm : m ≤ M) (hc : c ≤ C) :
    exactCount M C B d t m c =
      mcWalkDP M C B d t
        (⟨m, Nat.lt_succ_of_le hm⟩, ⟨c, Nat.lt_succ_of_le hc⟩, decide (t % 2 = 0)) := by
  rw [exactCount_def, dite_eq_left_of_eq_true (eq_true ⟨hm, hc⟩)]

lemma exactCount_eq_zero_of_not_le {M C B d t m c : ℕ} (h : ¬ (m ≤ M ∧ c ≤ C)) :
    exactCount M C B d t m c = 0 := by
  rw [exactCount_def, dite_eq_right_of_eq_false (eq_false h)]

lemma exactCount_goal {M C B d t : ℕ} (ht : t % 2 = 1) :
    exactCount M C B d t 0 0 = mcWalkCount M C B d t := by
  rw [exactCount_of_le (Nat.zero_le M) (Nat.zero_le C), mcWalkCount_eq_mcWalkDP]
  simp only [show decide (t % 2 = 0) = false by simp [ht]]
  rfl

lemma exactCount_zero (M C B d m c : ℕ) :
    exactCount M C B d 0 m c = if m = M ∧ c = C then 1 else 0 := by
  rw [exactCount_def]
  split_ifs with h1 h2 h2
  · rcases h2 with ⟨rfl, rfl⟩
    have hs : (⟨m, Nat.lt_succ_of_le h1.1⟩, ⟨c, Nat.lt_succ_of_le h1.2⟩, decide (0 % 2 = 0)) =
        mcStart m c := by ext <;> simp
    rw [mcWalkDP_zero, hs]; simp
  · simp only [mcWalkDP_zero, ite_eq_right_iff]
    intro heq
    exact absurd ⟨congrArg (fun s : MCState M C ↦ s.1.val) heq,
      congrArg (fun s : MCState M C ↦ s.2.1.val) heq⟩ h2
  · rcases h2 with ⟨rfl, rfl⟩; exact absurd ⟨le_rfl, le_rfl⟩ h1
  · rfl

private lemma exactCount_succ_eq_zero_of_not_legal {M C B d t m c : ℕ}
    (hleg : ¬ isLegalBank M C d m c) :
    exactCount M C B d (t + 1) m c = 0 := by
  rw [exactCount_def]
  split_ifs with hmc
  · rw [mcWalkDP_succ]
    exact Finset.sum_eq_zero fun u _ ↦ ite_eq_right_iff.mpr fun hadj ↦ absurd hadj.2.1 hleg
  · rfl

/-- Exact-sum zero-slack recurrence at an even step `t` (forward boat crossing of size `B`). -/
theorem exactCount_succ_even {M C B d t m c : ℕ} (hB : 1 ≤ B)
    (hstart : isLegalState M C d (mcStart M C)) (ht : t % 2 = 0)
    (hsum : m + c + headcountDrop B (t + 1) = M + C) :
    exactCount M C B d (t + 1) m c =
      if isLegalBank M C d m c then
        ∑ e₁ ∈ Finset.range (B + 1),
          if isLegalBoat B d e₁ (B - e₁) then
            exactCount M C B d t (m + e₁) (c + (B - e₁))
          else 0
      else 0 := by
  have hdec0 : decide (t % 2 = 0) = true := by simp [ht]
  have hdec1 : decide ((t + 1) % 2 = 0) = false := by simp [show (t + 1) % 2 = 1 by omega]
  have hdrop : headcountDrop B (t + 1) = headcountDrop B t + B := headcountDrop_succ_of_even ht
  by_cases hleg : isLegalBank M C d m c
  · simp only [hleg, ↓reduceIte]
    rw [exactCount_of_le hleg.1 hleg.2.1, mcWalkDP_succ]
    set v : MCState M C :=
      (⟨m, Nat.lt_succ_of_le hleg.1⟩, ⟨c, Nat.lt_succ_of_le hleg.2.1⟩, decide ((t + 1) % 2 = 0))
    have hterm : ∀ u : MCState M C,
        (if (mcDigraph M C B d).Adj u v then mcWalkDP M C B d t u else 0) =
          if ∃ e₁ ∈ Finset.range (B + 1),
              isLegalBoat B d e₁ (B - e₁) ∧ u.1.val = m + e₁ ∧ u.2.1.val = c + (B - e₁) ∧
              u.2.2 = true then
            mcWalkDP M C B d t u
          else 0 := by
      intro u
      by_cases hzero : mcWalkDP M C B d t u = 0
      · simp [hzero]
      · obtain ⟨hupar, huhc, huleg⟩ := mcWalkDP_ne_zero_props hB hzero
        rw [hdec0] at hupar
        have hiff : (mcDigraph M C B d).Adj u v ↔
            ∃ e₁ ∈ Finset.range (B + 1),
              isLegalBoat B d e₁ (B - e₁) ∧ u.1.val = m + e₁ ∧ u.2.1.val = c + (B - e₁) ∧
              u.2.2 = true := by
          rw [mcDigraph_adj_iff]
          constructor
          · rintro ⟨_, _, ⟨_, _, hmle, hcle, hboat⟩ | ⟨hu0, _⟩⟩
            · change m ≤ u.1.val at hmle; change c ≤ u.2.1.val at hcle
              change isLegalBoat B d (u.1.val - m) (u.2.1.val - c) at hboat
              have hb := (isLegalBoat_def _ _ _ _).mp hboat |>.2.1
              refine ⟨u.1.val - m, Finset.mem_range.mpr (by omega), ?_, by omega, by omega, hupar⟩
              rwa [show B - (u.1.val - m) = u.2.1.val - c by omega]
            · simp [hupar] at hu0
          · rintro ⟨e₁, he₁, hboat, hu1, hu2, hub⟩
            have he₁le : e₁ ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp he₁)
            refine ⟨huleg hstart, hleg, Or.inl ⟨hub, hdec1, by change m ≤ u.1.val; omega,
              by change c ≤ u.2.1.val; omega, ?_⟩⟩
            change isLegalBoat B d (u.1.val - m) (u.2.1.val - c)
            rwa [show u.1.val - m = e₁ by omega, show u.2.1.val - c = B - e₁ by omega]
        simp [hiff]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.sum_filter]
    have hrhs :
        (∑ e₁ ∈ Finset.range (B + 1),
          if isLegalBoat B d e₁ (B - e₁) then
            exactCount M C B d t (m + e₁) (c + (B - e₁))
          else 0) =
        ∑ e₁ ∈ (Finset.range (B + 1)).filter
            (fun e₁ ↦ isLegalBoat B d e₁ (B - e₁) ∧ m + e₁ ≤ M ∧ c + (B - e₁) ≤ C),
          exactCount M C B d t (m + e₁) (c + (B - e₁)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
      by_cases hboat : isLegalBoat B d e₁ (B - e₁)
      · by_cases hbd : m + e₁ ≤ M ∧ c + (B - e₁) ≤ C
        · simp [hboat, hbd]
        · simp [hboat, hbd, exactCount_eq_zero_of_not_le hbd]
      · simp [hboat]
    rw [hrhs]
    refine Finset.sum_nbij' (fun u ↦ u.1.val - m)
      (fun e₁ ↦
        if h : m + e₁ ≤ M ∧ c + (B - e₁) ≤ C then
          (⟨m + e₁, Nat.lt_succ_of_le h.1⟩, ⟨c + (B - e₁), Nat.lt_succ_of_le h.2⟩, true)
        else mcGoal M C)
      ?_ ?_ ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨e₁, he₁, hboat, hu1, hu2, _⟩ := hu
      rw [Finset.mem_filter, show u.1.val - m = e₁ by omega]
      exact ⟨he₁, hboat, by have := u.1.isLt; omega, by have := u.2.1.isLt; omega⟩
    · intro e₁ he₁
      simp only [Finset.mem_filter] at he₁
      rcases he₁ with ⟨hr, hboat, hle1, hle2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hbd
      · exact ⟨e₁, hr, hboat, rfl, rfl, rfl⟩
      · exact absurd ⟨hle1, hle2⟩ hbd
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨e₁, _, _, hu1, hu2, hub⟩ := hu
      split_ifs with hbd
      · rcases u with ⟨⟨um, _⟩, ⟨uc, _⟩, ub⟩
        simp only [Prod.mk.injEq, Fin.ext_iff] at hu1 hu2 hub ⊢
        exact ⟨by omega, by omega, hub.symm⟩
      · exact absurd ⟨by have := u.1.isLt; omega, by have := u.2.1.isLt; omega⟩ hbd
    · intro e₁ he₁
      simp only [Finset.mem_filter] at he₁
      split_ifs with hbd
      · simp
      · exact absurd ⟨he₁.2.2.1, he₁.2.2.2⟩ hbd
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
      obtain ⟨e₁, _, _, hu1, hu2, hub⟩ := hu
      rw [exactCount_of_le (by have := u.1.isLt; omega) (by have := u.2.1.isLt; omega)]
      congr 1
      rcases u with ⟨⟨um, _⟩, ⟨uc, _⟩, ub⟩
      simp only [Prod.mk.injEq, Fin.ext_iff, hdec0] at hu1 hu2 hub ⊢
      exact ⟨by omega, by omega, hub⟩
  · simp only [hleg, ↓reduceIte]
    exact exactCount_succ_eq_zero_of_not_legal hleg

/-- Exact-sum zero-slack recurrence at an odd step `t` (backward boat crossing of size `1`). -/
theorem exactCount_succ_odd {M C B d t m c : ℕ} (hB : 1 ≤ B)
    (hstart : isLegalState M C d (mcStart M C)) (ht : t % 2 = 1)
    (hsum : m + c + headcountDrop B (t + 1) = M + C) :
    exactCount M C B d (t + 1) m c =
      if isLegalBank M C d m c then
        (if 1 ≤ m then exactCount M C B d t (m - 1) c else 0) +
        (if 1 ≤ c then exactCount M C B d t m (c - 1) else 0)
      else 0 := by
  have hdec0 : decide (t % 2 = 0) = false := by simp [ht]
  have hdec1 : decide ((t + 1) % 2 = 0) = true := by simp [show (t + 1) % 2 = 0 by omega]
  have hdrop : headcountDrop B (t + 1) + 1 = headcountDrop B t := headcountDrop_succ_of_odd hB ht
  by_cases hleg : isLegalBank M C d m c
  · simp only [hleg, ↓reduceIte]
    rw [exactCount_of_le hleg.1 hleg.2.1, mcWalkDP_succ]
    set v : MCState M C :=
      (⟨m, Nat.lt_succ_of_le hleg.1⟩, ⟨c, Nat.lt_succ_of_le hleg.2.1⟩, decide ((t + 1) % 2 = 0))
    set u₁ : MCState M C :=
      (⟨m - 1, by have := hleg.1; omega⟩, ⟨c, Nat.lt_succ_of_le hleg.2.1⟩, false)
    set u₂ : MCState M C :=
      (⟨m, Nat.lt_succ_of_le hleg.1⟩, ⟨c - 1, by have := hleg.2.1; omega⟩, false)
    have hterm : ∀ u : MCState M C,
        (if (mcDigraph M C B d).Adj u v then mcWalkDP M C B d t u else 0) =
          (if 1 ≤ m ∧ u = u₁ then mcWalkDP M C B d t u else 0) +
          (if 1 ≤ c ∧ u = u₂ then mcWalkDP M C B d t u else 0) := by
      intro u
      by_cases hzero : mcWalkDP M C B d t u = 0
      · simp [hzero]
      · obtain ⟨hupar, huhc, huleg⟩ := mcWalkDP_ne_zero_props hB hzero
        rw [hdec0] at hupar
        have hne12 : 1 ≤ m → 1 ≤ c → u₁ ≠ u₂ := fun hm hc heq ↦ by
          have h1 : m - 1 = m := congrArg (fun s : MCState M C ↦ s.1.val) heq
          omega
        have hadj_iff : (mcDigraph M C B d).Adj u v ↔ (1 ≤ m ∧ u = u₁) ∨ (1 ≤ c ∧ u = u₂) := by
          rw [mcDigraph_adj_iff]
          constructor
          · rintro ⟨_, _, ⟨hu1, _⟩ | ⟨_, _, hmle, hcle, hboat⟩⟩
            · simp [hupar] at hu1
            · change u.1.val ≤ m at hmle; change u.2.1.val ≤ c at hcle
              change isLegalBoat B d (m - u.1.val) (c - u.2.1.val) at hboat
              have hb := (isLegalBoat_def _ _ _ _).mp hboat |>.1
              rcases u with ⟨⟨um, _⟩, ⟨uc, _⟩, ub⟩
              dsimp only at huhc hmle hcle hb hupar
              simp only [Prod.mk.injEq, Fin.ext_iff, u₁, u₂]
              by_cases hdm : m - um = 1
              · exact Or.inl ⟨by omega, by omega, by omega, hupar⟩
              · exact Or.inr ⟨by omega, by omega, by omega, hupar⟩
          · rintro (⟨hm, rfl⟩ | ⟨hc, rfl⟩)
            · refine ⟨huleg hstart, hleg, Or.inr ⟨rfl, hdec1, by change m - 1 ≤ m; omega,
                le_rfl, ?_⟩⟩
              change isLegalBoat B d (m - (m - 1)) (c - c)
              rw [isLegalBoat_def]; exact ⟨by omega, by omega, fun _ h0 ↦ by omega⟩
            · refine ⟨huleg hstart, hleg, Or.inr ⟨rfl, hdec1, le_rfl,
                by change c - 1 ≤ c; omega, ?_⟩⟩
              change isLegalBoat B d (m - m) (c - (c - 1))
              rw [isLegalBoat_def]; exact ⟨by omega, by omega, fun h0 _ ↦ by omega⟩
        by_cases h1 : 1 ≤ m ∧ u = u₁ <;> by_cases h2 : 1 ≤ c ∧ u = u₂
        · exact absurd (h1.2.symm.trans h2.2) (hne12 h1.1 h2.1)
        · have ha : (mcDigraph M C B d).Adj u v := hadj_iff.mpr (Or.inl h1)
          simp only [eq_true ha, eq_true h1, eq_false h2, ↓reduceIte, add_zero]
        · have ha : (mcDigraph M C B d).Adj u v := hadj_iff.mpr (Or.inr h2)
          simp only [eq_true ha, eq_false h1, eq_true h2, ↓reduceIte, zero_add]
        · have ha : ¬ (mcDigraph M C B d).Adj u v := mt hadj_iff.mp (by tauto)
          simp only [ha, h1, h2, ↓reduceIte, add_zero]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_add_distrib]
    congr 1
    · by_cases hm : 1 ≤ m
      · rw [exactCount_of_le (by have := hleg.1; omega) hleg.2.1]
        simp only [hm, ↓reduceIte, true_and, Finset.sum_ite_eq', Finset.mem_univ, hdec0, u₁]
      · simp [hm]
    · by_cases hc : 1 ≤ c
      · rw [exactCount_of_le hleg.1 (by have := hleg.2.1; omega)]
        simp only [hc, ↓reduceIte, true_and, Finset.sum_ite_eq', Finset.mem_univ, hdec0, u₂]
      · simp [hc]
  · simp only [hleg, ↓reduceIte]
    exact exactCount_succ_eq_zero_of_not_legal hleg

/-! ### Computable Linear-Time Zero-Slack DP Table -/

/-- Computable `O(M)`-per-step exact-sum zero-slack DP table of length `M + 1`, indexed by
`m ∈ {0, ..., M}` with `c = M + C - headcountDrop B t - m`. -/
@[expose] def exactDPList (M C B d : ℕ) : ℕ → List ℕ
  | 0 => (List.range (M + 1)).map fun m ↦ if m = M then 1 else 0
  | t + 1 =>
    let prev := exactDPList M C B d t
    let S' := M + C - headcountDrop B (t + 1)
    (List.range (M + 1)).map fun m ↦
      if m ≤ S' ∧ isLegalBank M C d m (S' - m) then
        if t % 2 = 0 then
          ((List.range (B + 1)).map fun e₁ ↦
            if isLegalBoat B d e₁ (B - e₁) then prev.getD (m + e₁) 0 else 0).sum
        else
          (if 1 ≤ m then prev.getD (m - 1) 0 else 0) +
          (if 1 ≤ S' - m then prev.getD m 0 else 0)
      else 0

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

private lemma getD_map_range (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

/-- For every exact-sum pair `(m, c)` at step `t`, `exactCount` agrees with `exactDPList`. -/
theorem exactCount_eq_exactDPList {M C B d : ℕ} (hB : 1 ≤ B)
    (hstart : isLegalState M C d (mcStart M C)) :
    ∀ (t m c : ℕ), m + c + headcountDrop B t = M + C →
      exactCount M C B d t m c = (exactDPList M C B d t).getD m 0
  | 0, m, c, hsum => by
    simp only [headcountDrop_zero, add_zero] at hsum
    rw [exactCount_zero, exactDPList, getD_map_range]
    by_cases hm : m = M
    · subst hm; simp [show c = C by omega]
    · by_cases hlt : m < M + 1 <;> simp [hm, hlt]
  | t + 1, m, c, hsum => by
    have ih := exactCount_eq_exactDPList hB hstart t
    have hcm : M + C - headcountDrop B (t + 1) - m = c := by omega
    have hmle : m ≤ M + C - headcountDrop B (t + 1) := by omega
    by_cases hteven : t % 2 = 0
    · rw [exactCount_succ_even hB hstart hteven hsum]
      simp only [exactDPList, getD_map_range, hmle, true_and, hcm, hteven, ↓reduceIte]
      by_cases hleg : isLegalBank M C d m c
      · simp only [hleg, Nat.lt_succ_of_le hleg.1, ↓reduceIte]
        rw [list_range_map_sum]
        refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
        have he₁le : e₁ ≤ B := Nat.lt_succ_iff.mp (Finset.mem_range.mp he₁)
        have hdrop := headcountDrop_succ_of_even (B := B) hteven
        split_ifs
        · exact ih (m + e₁) (c + (B - e₁)) (by omega)
        · rfl
      · simp [hleg]
    · have htodd : t % 2 = 1 := by omega
      rw [exactCount_succ_odd hB hstart htodd hsum]
      simp only [exactDPList, getD_map_range, hmle, true_and, hcm, hteven, ↓reduceIte]
      by_cases hleg : isLegalBank M C d m c
      · have hdrop := headcountDrop_succ_of_odd hB htodd
        simp only [hleg, Nat.lt_succ_of_le hleg.1, ↓reduceIte]
        congr 1
        · split_ifs with hm1
          · exact ih (m - 1) c (by omega)
          · rfl
        · split_ifs with hc1
          · exact ih m (c - 1) (by omega)
          · rfl
      · simp [hleg]

/-- Computes `mcWalkCount M C B d (2 * k + 1)` via `exactDPList` in the zero-slack case. -/
theorem mcWalkCount_eq_exactDPList_zeroSlack {M C B d k : ℕ} (hB : 1 ≤ B)
    (hstart : isLegalState M C d (mcStart M C)) (hsum : M + C = k * (B - 1) + B) :
    mcWalkCount M C B d (2 * k + 1) = (exactDPList M C B d (2 * k + 1)).getD 0 0 := by
  rw [← exactCount_goal (by omega : (2 * k + 1) % 2 = 1)]
  exact exactCount_eq_exactDPList hB hstart (2 * k + 1) 0 0 (by rw [headcountDrop_odd]; omega)

/-! ### The Fibonacci Family `(i + 5, i, 3, 1)` -/

private lemma isLegalState_mcStart_fib (i : ℕ) :
    isLegalState (i + 5) i 1 (mcStart (i + 5) i) :=
  isLegalState_mcStart (i + 5) i 1 (fun _ _ ↦ by omega)

private lemma exactCount_fib_succ_even {i t m c : ℕ} (ht : t % 2 = 0)
    (hsum : m + c + headcountDrop 3 (t + 1) = 2 * i + 5) :
    exactCount (i + 5) i 3 1 (t + 1) m c =
      if isLegalBank (i + 5) i 1 m c then
        exactCount (i + 5) i 3 1 t m (c + 3) +
        exactCount (i + 5) i 3 1 t (m + 2) (c + 1) +
        exactCount (i + 5) i 3 1 t (m + 3) c
      else 0 := by
  rw [exactCount_succ_even (by omega) (isLegalState_mcStart_fib i) ht (by omega)]
  have h0 : isLegalBoat 3 1 0 3 := by rw [isLegalBoat_def]; omega
  have h1 : ¬ isLegalBoat 3 1 1 2 := by rw [isLegalBoat_def]; omega
  have h2 : isLegalBoat 3 1 2 1 := by rw [isLegalBoat_def]; omega
  have h3 : isLegalBoat 3 1 3 0 := by rw [isLegalBoat_def]; omega
  simp [Finset.sum_range_succ, h0, h1, h2, h3]

private lemma exactCount_fib_succ_odd {i t m c : ℕ} (ht : t % 2 = 1)
    (hsum : m + c + headcountDrop 3 (t + 1) = 2 * i + 5) :
    exactCount (i + 5) i 3 1 (t + 1) m c =
      if isLegalBank (i + 5) i 1 m c then
        (if 1 ≤ m then exactCount (i + 5) i 3 1 t (m - 1) c else 0) +
        (if 1 ≤ c then exactCount (i + 5) i 3 1 t m (c - 1) else 0)
      else 0 :=
  exactCount_succ_odd (by omega) (isLegalState_mcStart_fib i) ht (by omega)

private lemma fib_step1 {i m c : ℕ} (hsum : m + c = 2 * i + 2) :
    exactCount (i + 5) i 3 1 1 m c =
      if m = i + 5 ∨ m = i + 3 ∨ m = i + 2 then 1 else 0 := by
  rw [exactCount_fib_succ_even (t := 0) (by omega) (by rw [headcountDrop_odd 3 0]; omega)]
  simp only [exactCount_zero]
  by_cases hleg : isLegalBank (i + 5) i 1 m c
  · simp only [hleg, ↓reduceIte]; split_ifs <;> omega
  · simp only [hleg, ↓reduceIte]
    split_ifs with h
    · exfalso; apply hleg; rw [isLegalBank_def]; omega
    · rfl

private lemma fib_step2 {i m c : ℕ} (hi : 3 ≤ i) (hsum : m + c = 2 * i + 3) :
    exactCount (i + 5) i 3 1 2 m c =
      if m = i + 5 then 1 else if m = i + 3 then 2 else 0 := by
  rw [exactCount_fib_succ_odd (t := 1) (by omega) (by rw [headcountDrop_even 3 1]; omega)]
  by_cases hleg : isLegalBank (i + 5) i 1 m c
  · simp only [hleg, ↓reduceIte]
    have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
    have hL : (if 1 ≤ m then exactCount (i + 5) i 3 1 1 (m - 1) c else 0) =
        if m = i + 3 then 1 else 0 := by
      by_cases hm1 : 1 ≤ m
      · simp only [hm1, ↓reduceIte]; rw [fib_step1 (by omega)]; split_ifs <;> omega
      · simp only [hm1, ↓reduceIte]; split_ifs <;> omega
    have hR : (if 1 ≤ c then exactCount (i + 5) i 3 1 1 m (c - 1) else 0) =
        if m = i + 5 ∨ m = i + 3 then 1 else 0 := by
      by_cases hc1 : 1 ≤ c
      · simp only [hc1, ↓reduceIte]; rw [fib_step1 (by omega)]; split_ifs <;> omega
      · simp only [hc1, ↓reduceIte]; split_ifs <;> omega
    rw [hL, hR]; split_ifs <;> omega
  · simp only [hleg, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)

private lemma fib_step3 {i m c : ℕ} (hi : 3 ≤ i) (hm : m < i + 5) (hsum : m + c = 2 * i) :
    exactCount (i + 5) i 3 1 3 m c =
      if m = i + 2 then 1 else if m = i + 1 then 2 else 0 := by
  rw [exactCount_fib_succ_even (t := 2) (by omega) (by rw [headcountDrop_odd 3 1]; omega)]
  by_cases hleg : isLegalBank (i + 5) i 1 m c
  · simp only [hleg, ↓reduceIte]
    have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
    rw [fib_step2 hi (by omega), fib_step2 hi (by omega), fib_step2 hi (by omega)]
    have t1 : (if m = i + 5 then 1 else if m = i + 3 then 2 else 0) = 0 := by split_ifs <;> omega
    have t2 : (if m + 2 = i + 5 then 1 else if m + 2 = i + 3 then 2 else 0) =
        if m = i + 1 then 2 else 0 := by split_ifs <;> omega
    have t3 : (if m + 3 = i + 5 then 1 else if m + 3 = i + 3 then 2 else 0) =
        if m = i + 2 then 1 else 0 := by split_ifs <;> omega
    rw [t1, t2, t3]; split_ifs <;> omega
  · simp only [hleg, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)

private lemma fib_step4 {i m c : ℕ} (hi : 3 ≤ i) (hm : m < i + 5) (hsum : m + c = 2 * i + 1) :
    exactCount (i + 5) i 3 1 4 m c =
      if m = i + 1 then Nat.fib 3 else if m = i + 2 then Nat.fib 4 else 0 := by
  rw [exactCount_fib_succ_odd (t := 3) (by omega) (by rw [headcountDrop_even 3 2]; omega)]
  rw [show Nat.fib 3 = 2 by decide, show Nat.fib 4 = 3 by decide]
  by_cases hleg : isLegalBank (i + 5) i 1 m c
  · simp only [hleg, ↓reduceIte]
    have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
    have hL : (if 1 ≤ m then exactCount (i + 5) i 3 1 3 (m - 1) c else 0) =
        if m = i + 2 then 2 else 0 := by
      by_cases hm1 : 1 ≤ m
      · simp only [hm1, ↓reduceIte]; rw [fib_step3 hi (by omega) (by omega)]; split_ifs <;> omega
      · simp only [hm1, ↓reduceIte]; split_ifs <;> omega
    have hR : (if 1 ≤ c then exactCount (i + 5) i 3 1 3 m (c - 1) else 0) =
        if m = i + 1 then 2 else if m = i + 2 then 1 else 0 := by
      by_cases hc1 : 1 ≤ c
      · simp only [hc1, ↓reduceIte]; rw [fib_step3 hi hm (by omega)]; split_ifs <;> omega
      · simp only [hc1, ↓reduceIte]; split_ifs <;> omega
    rw [hL, hR]; split_ifs <;> omega
  · simp only [hleg, ↓reduceIte]
    split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)

/-- Main 2-state Fibonacci invariant: for `i ≥ 3` and `2 ≤ t ≤ i`, at step `2 * t`, the only
active exact-sum states with `m < i + 5` are `m = i + 3 - t` with count `Nat.fib (t + 1)` and
`m = i + 4 - t` with count `Nat.fib (t + 2)`. -/
private lemma fib_even_invariant {i : ℕ} (hi : 3 ≤ i) :
    ∀ t : ℕ, 2 ≤ t → t ≤ i →
      ∀ m c : ℕ, m < i + 5 → m + c = 2 * i + 5 - 2 * t →
        exactCount (i + 5) i 3 1 (2 * t) m c =
          if m = i + 3 - t then Nat.fib (t + 1)
          else if m = i + 4 - t then Nat.fib (t + 2)
          else 0 := by
  intro t ht hti
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases ht2 : t + 1 = 2
    · obtain rfl : t = 1 := by omega
      intro m c hm hsum
      simpa only [show i + 3 - 2 = i + 1 by omega, show i + 4 - 2 = i + 2 by omega] using
        fib_step4 (m := m) (c := c) hi hm (by omega)
    · have ih_t := ih (by omega) (by omega)
      have hodd : ∀ m c : ℕ, m < i + 5 → m + c = 2 * i + 2 - 2 * t →
          exactCount (i + 5) i 3 1 (2 * t + 1) m c =
            if m = i + 2 - t then Nat.fib (t + 2)
            else if m = i + 3 - t then Nat.fib (t + 1)
            else 0 := by
        intro m c hm hsum
        rw [exactCount_fib_succ_even (t := 2 * t) (by omega) (by rw [headcountDrop_odd 3 t]; omega)]
        by_cases hleg : isLegalBank (i + 5) i 1 m c
        · simp only [hleg, ↓reduceIte]
          have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
          rw [ih_t m (c + 3) hm (by omega), ih_t (m + 2) (c + 1) (by omega) (by omega),
            ih_t (m + 3) c (by omega) (by omega)]
          have t1 : (if m = i + 3 - t then Nat.fib (t + 1)
              else if m = i + 4 - t then Nat.fib (t + 2) else 0) =
              if m = i + 3 - t then Nat.fib (t + 1) else 0 := by split_ifs <;> omega
          have t2 : (if m + 2 = i + 3 - t then Nat.fib (t + 1)
              else if m + 2 = i + 4 - t then Nat.fib (t + 2) else 0) =
              if m = i + 2 - t then Nat.fib (t + 2) else 0 := by split_ifs <;> omega
          have t3 : (if m + 3 = i + 3 - t then Nat.fib (t + 1)
              else if m + 3 = i + 4 - t then Nat.fib (t + 2) else 0) = 0 := by split_ifs <;> omega
          rw [t1, t2, t3]; split_ifs <;> omega
        · simp only [hleg, ↓reduceIte]
          split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)
      intro m c hm hsum
      have hstep : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [hstep, exactCount_fib_succ_odd (t := 2 * t + 1) (by omega)
        (by rw [← hstep, headcountDrop_even 3 (t + 1)]; omega)]
      by_cases hleg : isLegalBank (i + 5) i 1 m c
      · simp only [hleg, ↓reduceIte]
        have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
        have hL : (if 1 ≤ m then exactCount (i + 5) i 3 1 (2 * t + 1) (m - 1) c else 0) =
            if m = i + 4 - (t + 1) then Nat.fib (t + 2) else 0 := by
          by_cases hm1 : 1 ≤ m
          · simp only [hm1, ↓reduceIte, hodd (m - 1) c (by omega) (by omega)]; split_ifs <;> omega
          · simp only [hm1, ↓reduceIte]; split_ifs <;> omega
        have hR : (if 1 ≤ c then exactCount (i + 5) i 3 1 (2 * t + 1) m (c - 1) else 0) =
            if m = i + 3 - (t + 1) then Nat.fib (t + 2)
            else if m = i + 4 - (t + 1) then Nat.fib (t + 1) else 0 := by
          by_cases hc1 : 1 ≤ c
          · simp only [hc1, ↓reduceIte, hodd m (c - 1) hm (by omega)]; split_ifs <;> omega
          · simp only [hc1, ↓reduceIte]; split_ifs <;> omega
        rw [hL, hR]
        have hfib0 : Nat.fib (t + 1 + 1) = Nat.fib (t + 2) := rfl
        have hfib : Nat.fib (t + 1 + 2) = Nat.fib (t + 2) + Nat.fib (t + 1) := by
          rw [show t + 1 + 2 = (t + 1) + 2 from rfl, Nat.fib_add_two, add_comm]
        split_ifs <;> omega
      · simp only [hleg, ↓reduceIte]
        split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)

/-- Exact walk count at length `2 * i + 3` for `(i + 5, i, 3, 1)` when `i ≥ 3`. -/
private lemma fib_walkCount_eq {i : ℕ} (hi : 3 ≤ i) :
    mcWalkCount (i + 5) i 3 1 (2 * i + 3) = Nat.fib (i + 4) := by
  rw [← exactCount_goal (by omega : (2 * i + 3) % 2 = 1)]
  have h2i := fib_even_invariant hi i (by omega) le_rfl
  have h2i1 : ∀ m c : ℕ, m + c = 2 →
      exactCount (i + 5) i 3 1 (2 * i + 1) m c =
        if m = 0 then Nat.fib (i + 1) else if m = 2 then Nat.fib (i + 2) else 0 := by
    intro m c hsum
    rw [exactCount_fib_succ_even (t := 2 * i) (by omega) (by rw [headcountDrop_odd 3 i]; omega)]
    by_cases hleg : isLegalBank (i + 5) i 1 m c
    · simp only [hleg, ↓reduceIte]
      have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
      rw [h2i m (c + 3) (by omega) (by omega), h2i (m + 2) (c + 1) (by omega) (by omega),
        h2i (m + 3) c (by omega) (by omega)]
      have t1 : (if m = i + 3 - i then Nat.fib (i + 1)
          else if m = i + 4 - i then Nat.fib (i + 2) else 0) = 0 := by split_ifs <;> omega
      have t2 : (if m + 2 = i + 3 - i then Nat.fib (i + 1)
          else if m + 2 = i + 4 - i then Nat.fib (i + 2) else 0) =
          if m = 2 then Nat.fib (i + 2) else 0 := by split_ifs <;> omega
      have t3 : (if m + 3 = i + 3 - i then Nat.fib (i + 1)
          else if m + 3 = i + 4 - i then Nat.fib (i + 2) else 0) =
          if m = 0 then Nat.fib (i + 1) else 0 := by split_ifs <;> omega
      rw [t1, t2, t3]; split_ifs <;> omega
    · simp only [hleg, ↓reduceIte]
      split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)
  have h2i2 : ∀ m c : ℕ, m + c = 3 →
      exactCount (i + 5) i 3 1 (2 * i + 2) m c =
        if m = 0 then Nat.fib (i + 1) else if m = 2 ∨ m = 3 then Nat.fib (i + 2) else 0 := by
    intro m c hsum
    rw [exactCount_fib_succ_odd (t := 2 * i + 1) (by omega)
      (by rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, headcountDrop_even 3 (i + 1)]; omega)]
    by_cases hleg : isLegalBank (i + 5) i 1 m c
    · simp only [hleg, ↓reduceIte]
      have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
      have hL : (if 1 ≤ m then exactCount (i + 5) i 3 1 (2 * i + 1) (m - 1) c else 0) =
          if m = 3 then Nat.fib (i + 2) else 0 := by
        by_cases hm1 : 1 ≤ m
        · simp only [hm1, ↓reduceIte, h2i1 (m - 1) c (by omega)]; split_ifs <;> omega
        · simp only [hm1, ↓reduceIte]; split_ifs <;> omega
      have hR : (if 1 ≤ c then exactCount (i + 5) i 3 1 (2 * i + 1) m (c - 1) else 0) =
          if m = 0 then Nat.fib (i + 1) else if m = 2 then Nat.fib (i + 2) else 0 := by
        by_cases hc1 : 1 ≤ c
        · simp only [hc1, ↓reduceIte, h2i1 m (c - 1) (by omega)]
        · simp only [hc1, ↓reduceIte]; split_ifs <;> omega
      rw [hL, hR]; split_ifs <;> omega
    · simp only [hleg, ↓reduceIte]
      split_ifs <;> first | rfl | (exfalso; apply hleg; rw [isLegalBank_def]; omega)
  rw [exactCount_fib_succ_even (t := 2 * i + 2) (by omega)
    (by rw [show 2 * i + 2 + 1 = 2 * (i + 1) + 1 by omega, headcountDrop_odd 3 (i + 1)]; omega)]
  have hleg0 : isLegalBank (i + 5) i 1 0 0 := by rw [isLegalBank_def]; omega
  simp only [hleg0, ↓reduceIte, h2i2 0 3 rfl, h2i2 2 1 rfl, h2i2 3 0 rfl, true_or, or_true,
    OfNat.ofNat_ne_zero]
  have hfib1 : Nat.fib (i + 3) = Nat.fib (i + 1) + Nat.fib (i + 2) := by
    rw [show i + 3 = (i + 1) + 2 by omega, Nat.fib_add_two]
  have hfib2 : Nat.fib (i + 4) = Nat.fib (i + 2) + Nat.fib (i + 3) := by
    rw [show i + 4 = (i + 2) + 2 by omega, Nat.fib_add_two]
  omega

private lemma fib_walkCount_one : mcWalkCount 6 1 3 1 5 = 4 := by
  rw [mcWalkCount_eq_exactDPList_zeroSlack (k := 2) (by omega)
    (isLegalState_mcStart_fib 1) (by omega)]; decide

private lemma fib_walkCount_two : mcWalkCount 7 2 3 1 7 = 4 := by
  rw [mcWalkCount_eq_exactDPList_zeroSlack (k := 3) (by omega)
    (isLegalState_mcStart_fib 2) (by omega)]; decide

/-- The minimal crossing length for `(M, C, B, d) = (i + 5, i, 3, 1)` is `2 * i + 3` for all
`i ≥ 1`. -/
theorem fibonacciFamily_minLength (i : ℕ) (hi : 1 ≤ i) :
    mcMinLength (i + 5) i 3 1 = (2 * i + 3 : ℕ) := by
  rw [mcMinLength_eq_coe_iff]
  refine ⟨?_, fun j hj ↦
    mcWalkCount_eq_zero_of_lt_zeroSlack (k := i + 1) (by omega) (by omega) (by omega)⟩
  by_cases hi1 : i = 1
  · subst hi1; rw [fib_walkCount_one]; omega
  · by_cases hi2 : i = 2
    · subst hi2; rw [fib_walkCount_two]; omega
    · rw [fib_walkCount_eq (by omega)]; exact Nat.fib_pos.mpr (by omega)

/-- Proof of the Fibonacci Conjecture: for all `i ≥ 3`, the number of shortest solutions to the
Missionaries and Cannibals problem with `i + 5` missionaries, `i` cannibals, boat capacity `3`,
and safety margin `1` is the Fibonacci number `Nat.fib (i + 4)`. -/
theorem fibonacciFamily_conjecture_proved (i : ℕ) (hi : 3 ≤ i) :
    mcSolutionCount (i + 5) i 3 1 = Nat.fib (i + 4) := by
  rw [mcSolutionCount_eq_of_minLength (i + 5) i 3 1 (2 * i + 3)
    (fibonacciFamily_minLength i (by omega))]
  exact fib_walkCount_eq hi

/-- First eight terms of the `(i + 5, i, 3, 1)` solution-count sequence (`i = 1, ..., 8`). -/
theorem fibonacciFamily_first_eight :
    List.map (fun i ↦ mcSolutionCount (i + 5) i 3 1) [1, 2, 3, 4, 5, 6, 7, 8] =
      [4, 4, 13, 21, 34, 55, 89, 144] := by
  have h1 : mcSolutionCount 6 1 3 1 = 4 := by
    rw [mcSolutionCount_eq_of_minLength 6 1 3 1 5 (fibonacciFamily_minLength 1 (by omega))]
    exact fib_walkCount_one
  have h2 : mcSolutionCount 7 2 3 1 = 4 := by
    rw [mcSolutionCount_eq_of_minLength 7 2 3 1 7 (fibonacciFamily_minLength 2 (by omega))]
    exact fib_walkCount_two
  simp only [List.map_cons, List.map_nil, h1, h2,
    fibonacciFamily_conjecture_proved 3 (by omega),
    fibonacciFamily_conjecture_proved 4 (by omega),
    fibonacciFamily_conjecture_proved 5 (by omega),
    fibonacciFamily_conjecture_proved 6 (by omega),
    fibonacciFamily_conjecture_proved 7 (by omega),
    fibonacciFamily_conjecture_proved 8 (by omega)]
  decide

end Papers.arxiv_2210_12269
