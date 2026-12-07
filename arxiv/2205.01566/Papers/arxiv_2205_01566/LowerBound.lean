module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Hofer, Gerhard Larcher, "The exact
   order of discrepancy for Levin's normal number in base 2", arXiv:2205.01566v3,
   https://arxiv.org/abs/2205.01566v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01566.ExcessParameters
public import Papers.arxiv_2205_01566.LevinDiscrepancy

/-!
# Discrepancy Lower Bound and Exact Order for Levin's Normal Number in Base 2

This module formalizes Section 4 (`\label{sect_d}`) and the main discrepancy lower bound of
Roswitha Hofer and Gerhard Larcher, *The exact order of discrepancy for Levin's normal number in
base 2* (`arXiv:2205.01566`), completing the proof that the sequence $(\{2^n \alpha\})_{n \ge 0}$
associated with Mordechay B. Levin's base-$2$ normal number $\alpha$ satisfies
$D_N(\{2^n \alpha\}) \ge c (\log N)^2 / N$ for infinitely many $N$, and hence has exact discrepancy
order $\Theta((\log N)^2 / N)$.

## Main declarations

- `Papers.«arxiv-2205.01566».levinSampleSize`:
  sample size $N_m = n_m + 2^m \sum_{l = 0}^M 2^{w_l}$, together with
  `levinBlockStart_lt_levinSampleSize`, `levinSampleSize_lt_succ`, and `log_levinSampleSize_sq_le`.
- `Papers.«arxiv-2205.01566».levinExceptionalCells`,
  `Papers.«arxiv-2205.01566».levinCoarseIndex`,
  `Papers.«arxiv-2205.01566».levinStartU`,
  `Papers.«arxiv-2205.01566».levinStepChoice`,
  `Papers.«arxiv-2205.01566».levinDescendU`:
  exceptional dyadic cell sets for blocks $\mathcal{B}_l$, exceptional-free coarse dyadic cell
  selection $Z = [t / 2^{2 m}, (t + 1) / 2^{2 m})$, and pure deterministic top-down recursion for
  the interval endpoints $U(M), U(M - 1), \dots, U(0)$.
- `Papers.«arxiv-2205.01566».levinIntervalU`,
  `Papers.«arxiv-2205.01566».levinIntervalTwoV`,
  `Papers.«arxiv-2205.01566».levinSubinterval`,
  `Papers.«arxiv-2205.01566».levinPrefixUnion`,
  `Papers.«arxiv-2205.01566».levinIntervalLeft`,
  `Papers.«arxiv-2205.01566».levinIntervalRight`,
  `Papers.«arxiv-2205.01566».levinInterval`:
  adjacent dyadic subintervals $J_l = [U(l) / 2^{w_l}, V(l) / 2^{w_l})$, prefix unions
  $J_M \cup \dots \cup J_l$, and full interval
  $J = J_M \cup \dots \cup J_0 = [U(M) / 2^{w_M}, V(0) / 2^{w_0}) \subseteq [0, 1)$, together with
  `even_levinIntervalU`, `levinSubinterval_gluing`, `biUnion_Icc_levinSubinterval_eq`,
  `biUnion_levinSubinterval_eq`, `levinInterval_length_lt`, and `levinTailUnion_length_le`.
- `Papers.«arxiv-2205.01566».card_block_levinSubinterval_ge`,
  `Papers.«arxiv-2205.01566».card_block_prefixUnion_levinSubinterval_ge`:
  single-block excess lower bound on $J_l$ and cumulative prefix-union lower bound on
  $J_M \cup \dots \cup J_l$.
- `Papers.«arxiv-2205.01566».exists_pos_interval_excess_levinSampleSize`:
  constructive interval excess lower bound
  $\#\{0 \le n < N_m : \{2^n \alpha\} \in [a, b)\} \ge N_m (b - a) + c (\log N_m)^2$.
- `Papers.«arxiv-2205.01566».exists_pos_frequently_seqDiscrepancy_levinNumber_ge`,
  `Papers.«arxiv-2205.01566».exists_pos_infinite_seqDiscrepancy_levinNumber_ge`,
  `Papers.«arxiv-2205.01566».exists_pos_frequently_seqExtremeDiscrepancy_levinNumber_ge`,
  `Papers.«arxiv-2205.01566».exists_pos_frequently_seqStarDiscrepancy_levinNumber_ge`,
  `Papers.«arxiv-2205.01566».exact_order_seqDiscrepancy_levinNumber`,
  `Papers.«arxiv-2205.01566».exact_order_levinNumber`:
  main $\Omega((\log N)^2 / N)$ discrepancy lower bounds and combined exact-order theorems for
  Levin's normal number in base $2$.

## Source correspondence

- Section 1 (`\label{sect_a}`), Theorem 1 (lines 151–157), title, and abstract (lines 49, 62–64):
  `exists_pos_frequently_seqDiscrepancy_levinNumber_ge`,
  `exists_pos_infinite_seqDiscrepancy_levinNumber_ge`,
  `exists_pos_frequently_seqExtremeDiscrepancy_levinNumber_ge`,
  `exists_pos_frequently_seqStarDiscrepancy_levinNumber_ge`,
  `exact_order_seqDiscrepancy_levinNumber`,
  `exact_order_levinNumber`.
- Section 4 (`\label{sect_d}`), lines 499–510, 763:
  sample size $N_m$, block bracketing $n_m < N_m < n_{m + 1}$, and logarithmic bound
  $(\log N_m)^2 \le 16 \cdot 2^{2 m}$ (`levinSampleSize`, `levinBlockStart_lt_levinSampleSize`,
  `levinSampleSize_lt_succ`, `log_levinSampleSize_sq_le`).
- Section 4 (`\label{sect_d}`), lines 521–685 (`\label{equ:number:B_l}`):
  inductive construction of $J = J_M \cup \dots \cup J_0 \subseteq Z$, length bound
  $\lambda(J) < 4 / 2^{2^{m - 4}}$ (`levinInterval_length_lt`), single-block excess bound on $J_l$
  (`card_block_levinSubinterval_ge`), and prefix-union bound (`\label{equ:number:B_l}`,
  `card_block_prefixUnion_levinSubinterval_ge`).
- Section 4 (`\label{sect_d}`), lines 686–767 (`\label{equ:sv}`, `\label{equ:bound_J...}`):
  tail-union length bound $\lambda(J_{l - 1} \cup \dots \cup J_0) \le 3 / 2^{w_l + 8}$
  (`levinTailUnion_length_le`) and master constructive excess inequality
  (`exists_pos_interval_excess_levinSampleSize`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_01566

open scoped Matrix
open scoped Papers.arxiv_2205_01566

/-! ### 1. Sample size $N_m$ and logarithm bounds -/

/-- Sample size $N_m = n_m + 2^m \sum_{l = 0}^M 2^{w_l}$ inside the $m$-th Levin block. -/
def levinSampleSize (m : ℕ) : ℕ :=
  levinBlockStart m + 2 ^ m * ∑ l ∈ Finset.range (levinM m + 1), 2 ^ levinWidth m l

/-- Definitional expansion of `levinSampleSize`. -/
theorem levinSampleSize_def (m : ℕ) :
    levinSampleSize m =
      levinBlockStart m + 2 ^ m * ∑ l ∈ Finset.range (levinM m + 1), 2 ^ levinWidth m l :=
  rfl

/-- Expresses `levinSampleSize m` in terms of the cumulative block offset `B_{M + 1}`. -/
theorem levinSampleSize_eq_add_mul_offset (m : ℕ) :
    levinSampleSize m = levinBlockStart m + 2 ^ m * levinBlockOffset m (levinM m + 1) := by
  rw [levinSampleSize_def, levinBlockOffset_def]

/-- The sample size `levinSampleSize m` strictly exceeds the $m$-th block start `n_m`. -/
theorem levinBlockStart_lt_levinSampleSize (m : ℕ) :
    levinBlockStart m < levinSampleSize m := by
  rw [levinSampleSize_def]
  have hmem : 0 ∈ Finset.range (levinM m + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hsum_pos : 0 < ∑ l ∈ Finset.range (levinM m + 1), 2 ^ levinWidth m l :=
    lt_of_lt_of_le (Nat.two_pow_pos (levinWidth m 0))
      (Finset.single_le_sum (fun l _ ↦ Nat.zero_le (2 ^ levinWidth m l)) hmem)
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.two_pow_pos m) hsum_pos)

/-- For $m > 7$, `levinSampleSize m` strictly precedes the next block start `n_{m + 1}`. -/
theorem levinSampleSize_lt_succ {m : ℕ} (hm : 7 < m) :
    levinSampleSize m < levinBlockStart (m + 1) := by
  rw [levinSampleSize_def, levinBlockStart_succ (by omega), levinBlockLen_def]
  exact Nat.add_lt_add_left
    (Nat.mul_lt_mul_of_pos_left (sum_two_pow_levinWidth_lt_two_pow_two_pow hm) (Nat.two_pow_pos m))
    _

private lemma log_levinSampleSize_le_two_mul_two_pow {m : ℕ} (hm : 7 < m) :
    Real.log (levinSampleSize m : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
  have hpos : 0 < levinSampleSize m :=
    lt_of_le_of_lt (Nat.zero_le _) (levinBlockStart_lt_levinSampleSize m)
  have hstart_le := levinBlockStart_le_mul_blockLen_pred (show 1 ≤ m + 1 by omega)
  simp only [Nat.add_sub_cancel] at hstart_le
  have h2m_le_pow : 2 * m ≤ 2 ^ m := by
    have h1 := two_mul_add_seven_le_levinWidth hm le_rfl
    have h2 := levinWidth_lt_two_pow_sub_three m (levinM m)
    have h3 : 2 ^ (m - 3) ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have hN_le_pow : levinSampleSize m ≤ 2 ^ (2 ^ (m + 1)) := by
    calc levinSampleSize m
        ≤ levinBlockStart (m + 1) := (levinSampleSize_lt_succ hm).le
      _ ≤ m * levinBlockLen m := hstart_le
      _ = (m * 2 ^ m) * 2 ^ (2 ^ m) := by rw [levinBlockLen_def, mul_assoc]
      _ ≤ (2 ^ m * 2 ^ m) * 2 ^ (2 ^ m) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * m) * 2 ^ (2 ^ m) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (2 ^ m) * 2 ^ (2 ^ m) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.zero_lt_two h2m_le_pow)
      _ = 2 ^ (2 ^ (m + 1)) := by rw [← pow_add, ← two_mul, mul_comm 2, ← pow_succ]
  have hN_le_R : (levinSampleSize m : ℝ) ≤ (2 : ℝ) ^ (2 ^ (m + 1)) := by exact_mod_cast hN_le_pow
  have hlog_le : Real.log (levinSampleSize m : ℝ) ≤ ((2 ^ (m + 1) : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]; exact Real.log_le_log (Nat.cast_pos.mpr hpos) hN_le_R
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hpow_succ : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ m := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [hpow_succ] at hlog_le
  nlinarith [show (0 : ℝ) ≤ 2 * (2 : ℝ) ^ m by positivity]

/-- For $m > 7$, the squared natural logarithm of `levinSampleSize m` satisfies
$(\log N_m)^2 \le 16 \cdot 2^{2 m}$. -/
theorem log_levinSampleSize_sq_le {m : ℕ} (hm : 7 < m) :
    (Real.log (levinSampleSize m : ℝ)) ^ 2 ≤ 16 * (2 : ℝ) ^ (2 * m) := by
  have h1_le : 1 ≤ levinSampleSize m :=
    Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (levinBlockStart_lt_levinSampleSize m))
  have hlog_nonneg : 0 ≤ Real.log (levinSampleSize m : ℝ) :=
    Real.log_nonneg (by exact_mod_cast h1_le)
  have hlog_le := log_levinSampleSize_le_two_mul_two_pow hm
  have hsq : (Real.log (levinSampleSize m : ℝ)) ^ 2 ≤ (2 * (2 : ℝ) ^ m) ^ 2 := by nlinarith
  have hpow : (2 * (2 : ℝ) ^ m) ^ 2 = 4 * (2 : ℝ) ^ (2 * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m 2]; ring
  have h2m_nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by positivity
  linarith

/-! ### 2. Exceptional dyadic cells and deterministic recursive construction of $J_M, \dots, J_0$ -/

/-- Exceptional dyadic cell indices $c < 2^{w_l}$ at block level $l$, where the cell
$[c / 2^{w_l}, (c + 1) / 2^{w_l})$ fails to contain exactly $2^m$ points
$\{2^{n_m + 2^m n + k} \alpha\}$ with $0 \le k < 2^m$ and $B_l \le n < B_l + 2^{w_l}$. -/
noncomputable def levinExceptionalCells (m l : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ levinWidth m l)).filter fun c : ℕ ↦
    ((Finset.range (2 ^ m) ×ˢ
        Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
      fun p : ℕ × ℕ ↦ Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
          (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l)).card ≠ 2 ^ m

/-- Definitional expansion of `levinExceptionalCells`. -/
theorem levinExceptionalCells_def (m l : ℕ) :
    levinExceptionalCells m l =
      (Finset.range (2 ^ levinWidth m l)).filter fun c : ℕ ↦
        ((Finset.range (2 ^ m) ×ˢ
            Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
          fun p : ℕ × ℕ ↦
            Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
              Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
                (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l)).card ≠ 2 ^ m :=
  rfl

/-- For $m > 7$ and $l \le M$, at most $2^{m + 1}$ dyadic cells at scale $2^{w_l}$ are exceptional
for block $\mathcal{B}_l$. -/
theorem card_levinExceptionalCells_le {m : ℕ} (hm : 7 < m) :
    ∀ l ≤ levinM m, (levinExceptionalCells m l).card ≤ 2 ^ (m + 1) := by
  intro l hl
  have hw_lt : levinWidth m l < 2 ^ m :=
    (levinWidth_lt_two_pow_sub_three m l).trans_le
      (Nat.pow_le_pow_right Nat.zero_lt_two (by omega))
  rw [levinExceptionalCells_def, levinBlockOffset_eq_mul hm hl]
  exact card_exceptional_dyadic_le_two_pow_succ (by omega) hw_lt (levinHighMultiplier_lt hm hl)

private lemma card_dyadic_cell_eq_of_notMem_exceptional {m l c : ℕ}
    (hc_lt : c < 2 ^ levinWidth m l) (hc_not : c ∉ levinExceptionalCells m l) :
    ((Finset.range (2 ^ m) ×ˢ
        Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
      fun p : ℕ × ℕ ↦ Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
          (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l)).card = 2 ^ m := by
  rw [levinExceptionalCells_def, Finset.mem_filter, Finset.mem_range] at hc_not
  by_contra hne
  exact hc_not ⟨hc_lt, hne⟩

/-- Canonical coarse dyadic cell index $t < 2^{2 m}$ defining the exceptional-free subinterval
$Z = [t / 2^{2 m}, (t + 1) / 2^{2 m}) \subseteq [0, 1)$ for $m > 7$. -/
noncomputable def levinCoarseIndex (m : ℕ) : ℕ := by
  classical
  exact if hm : 7 < m then
    Nat.find (exists_dyadic_subinterval_disjoint_exceptional hm (card_levinExceptionalCells_le hm))
  else 0

/-- Rescaled initial even left endpoint $U(M) = t \cdot 2^{w_M - 2 m}$ at block level $M$. -/
noncomputable def levinStartU (m : ℕ) : ℕ :=
  levinCoarseIndex m * 2 ^ (levinWidth m (levinM m) - 2 * m)

/-- Definitional expansion of `levinStartU`. -/
theorem levinStartU_def (m : ℕ) :
    levinStartU m = levinCoarseIndex m * 2 ^ (levinWidth m (levinM m) - 2 * m) :=
  rfl

/-- Defining properties of the exceptional-free coarse dyadic cell $Z$ and initial endpoint
`levinStartU m` for $m > 7$. -/
theorem levinCoarseIndex_spec {m : ℕ} (hm : 7 < m) :
    let t := levinCoarseIndex m
    t < 2 ^ (2 * m) ∧
      Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) ⊆
        Set.Ico (0 : ℝ) 1 ∧
      (∀ l ≤ levinM m, ∀ c : ℕ,
        Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
            (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l) ⊆
          Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) →
        c ∉ levinExceptionalCells m l) ∧
      Even (levinStartU m) ∧
      levinStartU m + 4 < 2 ^ levinWidth m (levinM m) ∧
      (levinStartU m : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m) =
        (t : ℝ) / (2 : ℝ) ^ (2 * m) ∧
      ∀ rightJ : ℝ,
        rightJ ≤ ((levinStartU m : ℝ) + 4) / (2 : ℝ) ^ levinWidth m (levinM m) →
        Set.Ico ((levinStartU m : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m)) rightJ ⊆
          Set.Ico ((t : ℝ) / (2 : ℝ) ^ (2 * m)) (((t : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) := by
  classical
  have hspec :=
    Nat.find_spec
      (exists_dyadic_subinterval_disjoint_exceptional hm (card_levinExceptionalCells_le hm))
  have ht_eq :
      Nat.find
        (exists_dyadic_subinterval_disjoint_exceptional hm (card_levinExceptionalCells_le hm)) =
      levinCoarseIndex m := by
    simp [levinCoarseIndex, hm]
  rw [ht_eq] at hspec
  rcases hspec with ⟨ht_lt, _, hZ_sub, _, hcell_sub, heven, hu4, hu_div, hJ_sub⟩
  rw [← levinStartU_def] at heven hu4 hu_div hJ_sub
  exact ⟨ht_lt, hZ_sub, hcell_sub, heven, hu4, hu_div, hJ_sub⟩

/-- Step increment $2 (V(l) - U(l)) \in \{1, 3\}$ at level $l$ and integer endpoint $u$, choosing
$1$ when $\mathcal{A}_0(l) \ge \mathcal{A}_1(l)$ and $3$ otherwise. -/
def levinStepChoice (m l u : ℕ) : ℕ :=
  if levinGammaCount m l (natBigBits (levinWidth m l) u) 1 ≤
      levinGammaCount m l (natBigBits (levinWidth m l) u) 0
  then 1 else 3

/-- Definitional expansion of `levinStepChoice`. -/
theorem levinStepChoice_def (m l u : ℕ) :
    levinStepChoice m l u =
      if levinGammaCount m l (natBigBits (levinWidth m l) u) 1 ≤
          levinGammaCount m l (natBigBits (levinWidth m l) u) 0
      then 1 else 3 :=
  rfl

private lemma one_le_levinStepChoice (m l u : ℕ) : 1 ≤ levinStepChoice m l u := by
  rw [levinStepChoice_def]; split_ifs <;> omega

private lemma levinStepChoice_le_three (m l u : ℕ) : levinStepChoice m l u ≤ 3 := by
  rw [levinStepChoice_def]; split_ifs <;> omega

/-- Pure deterministic top-down recursion computing $U(M - s)$ in $s$ steps from a starting value
$u_0 = U(M)$. -/
def levinDescendU (m uStart : ℕ) : ℕ → ℕ
  | 0 => uStart
  | s + 1 =>
    let l := levinM m - s
    let u := levinDescendU m uStart s
    (2 * u + levinStepChoice m l u) * 2 ^ 7

@[simp, grind =]
theorem levinDescendU_zero (m uStart : ℕ) : levinDescendU m uStart 0 = uStart := rfl

@[simp, grind =]
theorem levinDescendU_succ (m uStart s : ℕ) :
    levinDescendU m uStart (s + 1) =
      (2 * levinDescendU m uStart s +
        levinStepChoice m (levinM m - s) (levinDescendU m uStart s)) * 2 ^ 7 :=
  rfl

/-- Left integer numerator $U(l)$ of the subinterval $J_l = [U(l) / 2^{w_l}, V(l) / 2^{w_l})$. -/
noncomputable def levinIntervalU (m l : ℕ) : ℕ :=
  levinDescendU m (levinStartU m) (levinM m - l)

/-- Definitional expansion of `levinIntervalU`. -/
theorem levinIntervalU_def (m l : ℕ) :
    levinIntervalU m l = levinDescendU m (levinStartU m) (levinM m - l) :=
  rfl

@[simp, grind =]
theorem levinIntervalU_levinM (m : ℕ) : levinIntervalU m (levinM m) = levinStartU m := by
  simp [levinIntervalU_def]

/-- Doubled right numerator $2 V(l) = 2 U(l) + \mathrm{levinStepChoice}(m, l, U(l))$ of $J_l$. -/
noncomputable def levinIntervalTwoV (m l : ℕ) : ℕ :=
  2 * levinIntervalU m l + levinStepChoice m l (levinIntervalU m l)

/-- Definitional expansion of `levinIntervalTwoV`. -/
theorem levinIntervalTwoV_def (m l : ℕ) :
    levinIntervalTwoV m l = 2 * levinIntervalU m l + levinStepChoice m l (levinIntervalU m l) :=
  rfl

/-- Coherent transition rule $U(l - 1) = 2 V(l) \cdot 2^7$ for $1 \le l \le M$. -/
theorem levinIntervalU_pred_eq {m l : ℕ} (hl₁ : 1 ≤ l) (hl : l ≤ levinM m) :
    levinIntervalU m (l - 1) = levinIntervalTwoV m l * 2 ^ 7 := by
  have hsub : levinM m - (l - 1) = (levinM m - l) + 1 := by omega
  have hcancel : levinM m - (levinM m - l) = l := by omega
  rw [levinIntervalU_def, hsub, levinDescendU_succ, hcancel, ← levinIntervalU_def,
    ← levinIntervalTwoV_def]

/-- For $m > 7$ and $l \le M$, the integer left numerator $U(l)$ is even. -/
theorem even_levinIntervalU {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    Even (levinIntervalU m l) := by
  rcases eq_or_lt_of_le hl with rfl | hlt
  · rw [levinIntervalU_levinM]; exact (levinCoarseIndex_spec hm).2.2.2.1
  · have hpred := levinIntervalU_pred_eq (m := m) (l := l + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hpred
    rw [hpred]
    exact ⟨levinIntervalTwoV m (l + 1) * 64, by ring⟩

/-- Exact endpoint gluing $U(l - 1) / 2^{w_{l - 1}} = V(l) / 2^{w_l}$ for $m > 7$ and
$1 \le l \le M$. -/
theorem levinSubinterval_gluing {m l : ℕ} (hm : 7 < m) (hl₁ : 1 ≤ l) (hl : l ≤ levinM m) :
    (levinIntervalU m (l - 1) : ℝ) / (2 : ℝ) ^ levinWidth m (l - 1) =
      (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) := by
  rw [levinIntervalU_pred_eq hl₁ hl, levinWidth_pred_eq hm hl₁ hl, pow_add]
  have hpow_ne : (2 : ℝ) ^ levinWidth m l ≠ 0 := by positivity
  push_cast; field_simp [hpow_ne]; ring

/-- Subinterval $J_l = [U(l) / 2^{w_l}, V(l) / 2^{w_l})$ at block level $l$. -/
noncomputable def levinSubinterval (m l : ℕ) : Set ℝ :=
  Set.Ico ((levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l)
    ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l))

/-- Definitional expansion of `levinSubinterval`. -/
theorem levinSubinterval_def (m l : ℕ) :
    levinSubinterval m l =
      Set.Ico ((levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l)
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l)) :=
  rfl

/-- Classical decidability of membership in `levinSubinterval m l`. -/
noncomputable scoped instance instDecidableMemLevinSubinterval
    (m l : ℕ) (x : ℝ) : Decidable (x ∈ levinSubinterval m l) :=
  Classical.propDecidable _

/-- Prefix union $J_M \cup \dots \cup J_l = \bigcup_{r = l}^M J_r$ from level $M$ down to $l$. -/
noncomputable def levinPrefixUnion (m l : ℕ) : Set ℝ :=
  ⋃ r ∈ Finset.Icc l (levinM m), levinSubinterval m r

/-- Definitional expansion of `levinPrefixUnion`. -/
theorem levinPrefixUnion_def (m l : ℕ) :
    levinPrefixUnion m l = ⋃ r ∈ Finset.Icc l (levinM m), levinSubinterval m r :=
  rfl

/-- Classical decidability of membership in `levinPrefixUnion m l`. -/
noncomputable scoped instance instDecidableMemLevinPrefixUnion
    (m l : ℕ) (x : ℝ) : Decidable (x ∈ levinPrefixUnion m l) :=
  Classical.propDecidable _

/-- Left endpoint $U(M) / 2^{w_M}$ of the combined interval $J = J_M \cup \dots \cup J_0$. -/
noncomputable def levinIntervalLeft (m : ℕ) : ℝ :=
  (levinIntervalU m (levinM m) : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m)

/-- Definitional expansion of `levinIntervalLeft`. -/
theorem levinIntervalLeft_def (m : ℕ) :
    levinIntervalLeft m =
      (levinIntervalU m (levinM m) : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m) :=
  rfl

/-- Right endpoint $V(0) / 2^{w_0}$ of the combined interval $J = J_M \cup \dots \cup J_0$. -/
noncomputable def levinIntervalRight (m : ℕ) : ℝ :=
  (levinIntervalTwoV m 0 : ℝ) / (2 * (2 : ℝ) ^ levinWidth m 0)

/-- Definitional expansion of `levinIntervalRight`. -/
theorem levinIntervalRight_def (m : ℕ) :
    levinIntervalRight m = (levinIntervalTwoV m 0 : ℝ) / (2 * (2 : ℝ) ^ levinWidth m 0) :=
  rfl

/-- Combined target interval $J = [U(M) / 2^{w_M}, V(0) / 2^{w_0})$. -/
noncomputable def levinInterval (m : ℕ) : Set ℝ :=
  Set.Ico (levinIntervalLeft m) (levinIntervalRight m)

/-- Definitional expansion of `levinInterval`. -/
theorem levinInterval_def (m : ℕ) :
    levinInterval m = Set.Ico (levinIntervalLeft m) (levinIntervalRight m) :=
  rfl

/-- Classical decidability of membership in `levinInterval m`. -/
noncomputable scoped instance instDecidableMemLevinInterval
    (m : ℕ) (x : ℝ) : Decidable (x ∈ levinInterval m) :=
  Classical.propDecidable _

/-! ### 3. Adjacency, union decompositions, and length bounds on $J$ -/

private lemma levinSubinterval_len_eq (m l : ℕ) :
    (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) -
        (levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l =
      (levinStepChoice m l (levinIntervalU m l) : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) := by
  have hpow : (2 : ℝ) ^ levinWidth m l ≠ 0 := by positivity
  rw [levinIntervalTwoV_def]; push_cast; field_simp [hpow]; ring

private lemma levinSubinterval_endpoints_lt (m l : ℕ) :
    (levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l <
      (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) := by
  have hstep : (1 : ℝ) ≤ (levinStepChoice m l (levinIntervalU m l) : ℝ) := by
    exact_mod_cast one_le_levinStepChoice m l (levinIntervalU m l)
  have hpos : (0 : ℝ) < (levinStepChoice m l (levinIntervalU m l) : ℝ) /
      (2 * (2 : ℝ) ^ levinWidth m l) := div_pos (by linarith) (by positivity)
  linarith [levinSubinterval_len_eq m l]

private lemma levinSubinterval_len_le (m l : ℕ) :
    (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) -
        (levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l ≤
      (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ levinWidth m l) := by
  rw [levinSubinterval_len_eq]
  have hstep : (levinStepChoice m l (levinIntervalU m l) : ℝ) ≤ 3 := by
    exact_mod_cast levinStepChoice_le_three m l (levinIntervalU m l)
  have hrew : (3 : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) =
      (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ levinWidth m l) := by ring
  rw [← hrew]
  exact div_le_div_of_nonneg_right hstep (by positivity)

private lemma levinRightEndpoint_sub_eq_sum {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinIntervalRight m -
        (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) =
      ∑ r ∈ Finset.range l,
        ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
          (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) := by
  induction l with
  | zero => simp [levinIntervalRight_def]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih (by omega)]
    have hglue := levinSubinterval_gluing hm (show 1 ≤ k + 1 by omega) hl
    simp only [Nat.add_sub_cancel] at hglue
    linarith

private lemma levinInterval_length_eq_sum {m : ℕ} (hm : 7 < m) :
    levinIntervalRight m - levinIntervalLeft m =
      ∑ r ∈ Finset.range (levinM m + 1),
        ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
          (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) := by
  rw [Finset.sum_range_succ, ← levinRightEndpoint_sub_eq_sum hm le_rfl, levinIntervalLeft_def]
  ring

private lemma levinLeftEndpoint_mono {m l₁ l₂ : ℕ} (hm : 7 < m)
    (hl₁₂ : l₁ ≤ l₂) (hl₂ : l₂ ≤ levinM m) :
    (levinIntervalU m l₂ : ℝ) / (2 : ℝ) ^ levinWidth m l₂ ≤
      (levinIntervalU m l₁ : ℝ) / (2 : ℝ) ^ levinWidth m l₁ := by
  induction l₂, hl₁₂ using Nat.le_induction with
  | base => exact le_rfl
  | succ k hkl ih =>
    have hprev := ih (by omega)
    have hlt := levinSubinterval_endpoints_lt m (k + 1)
    have hglue := levinSubinterval_gluing hm (show 1 ≤ k + 1 by omega) hl₂
    simp only [Nat.add_sub_cancel] at hglue
    linarith

/-- For $m > 7$ and $l \le M$, the prefix union $J_M \cup \dots \cup J_l$ equals the single
half-open interval $[U(M) / 2^{w_M}, V(l) / 2^{w_l})$. -/
theorem biUnion_Icc_levinSubinterval_eq {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    (⋃ r ∈ Finset.Icc l (levinM m), levinSubinterval m r) =
      Set.Ico (levinIntervalLeft m)
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l)) := by
  have hgen : ∀ d : ℕ, d ≤ levinM m →
      (⋃ r ∈ Finset.Icc (levinM m - d) (levinM m), levinSubinterval m r) =
        Set.Ico (levinIntervalLeft m)
          ((levinIntervalTwoV m (levinM m - d) : ℝ) /
            (2 * (2 : ℝ) ^ levinWidth m (levinM m - d))) := by
    intro d hd
    induction d with
    | zero => simp [levinSubinterval_def, levinIntervalLeft_def]
    | succ d ih =>
      let l₀ := levinM m - (d + 1)
      have hl₀_succ : levinM m - d = l₀ + 1 := by omega
      have hsplit : Finset.Icc l₀ (levinM m) = insert l₀ (Finset.Icc (l₀ + 1) (levinM m)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      change (⋃ r ∈ Finset.Icc l₀ (levinM m), levinSubinterval m r) =
        Set.Ico (levinIntervalLeft m)
          ((levinIntervalTwoV m l₀ : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l₀))
      rw [hsplit, Finset.set_biUnion_insert, ← hl₀_succ, ih (by omega), hl₀_succ, Set.union_comm]
      have hglue := levinSubinterval_gluing hm (show 1 ≤ l₀ + 1 by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hglue
      rw [levinSubinterval_def, hglue]
      refine Set.Ico_union_Ico_eq_Ico ?_ (hglue ▸ (levinSubinterval_endpoints_lt m l₀).le)
      rw [levinIntervalLeft_def]
      exact (levinLeftEndpoint_mono hm (by omega : l₀ + 1 ≤ levinM m) le_rfl).trans
        (levinSubinterval_endpoints_lt m (l₀ + 1)).le
  simpa only [show levinM m - (levinM m - l) = l by omega] using
    hgen (levinM m - l) (Nat.sub_le _ _)

/-- Expresses `levinPrefixUnion m l` as `[U(M) / 2^{w_M}, V(l) / 2^{w_l})` for $m > 7$ and
$l \le M$. -/
theorem levinPrefixUnion_eq_Ico {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinPrefixUnion m l =
      Set.Ico (levinIntervalLeft m)
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l)) := by
  rw [levinPrefixUnion_def, biUnion_Icc_levinSubinterval_eq hm hl]

/-- For $m > 7$, the full union $J_M \cup \dots \cup J_0$ equals `levinInterval m`. -/
theorem biUnion_levinSubinterval_eq {m : ℕ} (hm : 7 < m) :
    (⋃ l ∈ Finset.range (levinM m + 1), levinSubinterval m l) = levinInterval m := by
  have hset : Finset.range (levinM m + 1) = Finset.Icc 0 (levinM m) := by
    ext r; simp only [Finset.mem_range, Finset.mem_Icc]; omega
  rw [hset, biUnion_Icc_levinSubinterval_eq hm (Nat.zero_le _), levinInterval_def,
    levinIntervalRight_def]

/-- For $m > 7$ and $l \le M$, the tail union $J_{l - 1} \cup \dots \cup J_0$ equals
$[V(l) / 2^{w_l}, V(0) / 2^{w_0})$. -/
theorem biUnion_range_levinSubinterval_eq {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    (⋃ r ∈ Finset.range l, levinSubinterval m r) =
      Set.Ico ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l))
        (levinIntervalRight m) := by
  induction l with
  | zero => simp [levinIntervalRight_def]
  | succ k ih =>
    have hsplit : Finset.range (k + 1) = insert k (Finset.range k) := by
      ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
    rw [hsplit, Finset.set_biUnion_insert, ih (by omega), levinSubinterval_def]
    have hglue := levinSubinterval_gluing hm (show 1 ≤ k + 1 by omega) hl
    simp only [Nat.add_sub_cancel] at hglue
    rw [hglue]
    refine Set.Ico_union_Ico_eq_Ico (hglue ▸ (levinSubinterval_endpoints_lt m k).le) ?_
    have hsum := levinRightEndpoint_sub_eq_sum hm (show k ≤ levinM m by omega)
    have hnonneg : 0 ≤ ∑ r ∈ Finset.range k,
        ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
          (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) :=
      Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (levinSubinterval_endpoints_lt m r).le
    linarith

/-- For $m > 7$, the total length of $J$ is bounded above by $3 / 2^{w_M}$. -/
theorem levinInterval_length_le_three_div {m : ℕ} (hm : 7 < m) :
    levinIntervalRight m - levinIntervalLeft m ≤ 3 / (2 : ℝ) ^ levinWidth m (levinM m) := by
  rw [levinInterval_length_eq_sum hm]
  have hsum_le :
      ∑ r ∈ Finset.range (levinM m + 1),
        ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
          (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) ≤
      ∑ r ∈ Finset.range (levinM m + 1), (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ levinWidth m r) :=
    Finset.sum_le_sum fun r _ ↦ levinSubinterval_len_le m r
  rw [← Finset.mul_sum] at hsum_le
  have hgeom := sum_inv_two_pow_levinWidth_le hm
  have hthree : (3 / 2 : ℝ) * (2 / (2 : ℝ) ^ levinWidth m (levinM m)) =
      3 / (2 : ℝ) ^ levinWidth m (levinM m) := by ring
  linarith

/-- For $m > 7$, the total length $\lambda(J)$ is strictly less than $4 / 2^{2^{m - 4}}$. -/
theorem levinInterval_length_lt {m : ℕ} (hm : 7 < m) :
    levinIntervalRight m - levinIntervalLeft m < 4 / (2 : ℝ) ^ (2 ^ (m - 4)) := by
  have h3 := levinInterval_length_le_three_div hm
  have hle4 : 3 / (2 : ℝ) ^ levinWidth m (levinM m) ≤ 4 / (2 : ℝ) ^ levinWidth m (levinM m) :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hpow_lt : (2 : ℝ) ^ (2 ^ (m - 4)) < (2 : ℝ) ^ levinWidth m (levinM m) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (two_pow_sub_four_lt_levinWidth hm le_rfl)
  have h4_lt : 4 / (2 : ℝ) ^ levinWidth m (levinM m) < 4 / (2 : ℝ) ^ (2 ^ (m - 4)) :=
    div_lt_div_of_pos_left (by norm_num) (by positivity) hpow_lt
  linarith

/-- For $m > 7$ and $l \le M$, the tail union $J_{l - 1} \cup \dots \cup J_0$ has length at most
$3 / 2^{w_l + 8}$. -/
theorem levinTailUnion_length_le {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinIntervalRight m -
        (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) ≤
      3 / (2 : ℝ) ^ (levinWidth m l + 8) := by
  rw [levinRightEndpoint_sub_eq_sum hm hl]
  have hsum_le :
      ∑ r ∈ Finset.range l,
        ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
          (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) ≤
      ∑ r ∈ Finset.range l, (3 / 2 : ℝ) * (1 / (2 : ℝ) ^ levinWidth m r) :=
    Finset.sum_le_sum fun r _ ↦ levinSubinterval_len_le m r
  rw [← Finset.mul_sum] at hsum_le
  exact hsum_le.trans (three_div_two_mul_sum_range_inv_two_pow_levinWidth_le hm hl)

/-- For $m > 7$, `levinInterval m` is contained in the exceptional-free coarse dyadic cell
$Z = [t / 2^{2 m}, (t + 1) / 2^{2 m})$. -/
theorem levinInterval_subset_coarseCell {m : ℕ} (hm : 7 < m) :
    levinInterval m ⊆
      Set.Ico ((levinCoarseIndex m : ℝ) / (2 : ℝ) ^ (2 * m))
        (((levinCoarseIndex m : ℝ) + 1) / (2 : ℝ) ^ (2 * m)) := by
  have hspec := levinCoarseIndex_spec hm
  have hlen := levinInterval_length_le_three_div hm
  rw [levinInterval_def, levinIntervalLeft_def, levinIntervalU_levinM]
  refine hspec.2.2.2.2.2.2 (levinIntervalRight m) ?_
  rw [levinIntervalLeft_def, levinIntervalU_levinM] at hlen
  have h3_le_4 :
      (levinStartU m : ℝ) / (2 : ℝ) ^ levinWidth m (levinM m) +
          3 / (2 : ℝ) ^ levinWidth m (levinM m) ≤
        ((levinStartU m : ℝ) + 4) / (2 : ℝ) ^ levinWidth m (levinM m) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

/-- For $m > 7$, `levinInterval m` is a subinterval of $[0, 1)$. -/
theorem levinInterval_subset_Ico {m : ℕ} (hm : 7 < m) :
    levinInterval m ⊆ Set.Ico (0 : ℝ) 1 :=
  (levinInterval_subset_coarseCell hm).trans (levinCoarseIndex_spec hm).2.1

/-- For $m > 7$, `levinIntervalLeft m < levinIntervalRight m`. -/
theorem levinIntervalLeft_lt_right {m : ℕ} (hm : 7 < m) :
    levinIntervalLeft m < levinIntervalRight m := by
  have hsum := levinInterval_length_eq_sum hm
  have h0 : 0 ∈ Finset.range (levinM m + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have hpos0 : 0 < (levinIntervalTwoV m 0 : ℝ) / (2 * (2 : ℝ) ^ levinWidth m 0) -
      (levinIntervalU m 0 : ℝ) / (2 : ℝ) ^ levinWidth m 0 :=
    sub_pos.mpr (levinSubinterval_endpoints_lt m 0)
  have hsum_pos : 0 < ∑ r ∈ Finset.range (levinM m + 1),
      ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
        (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) :=
    lt_of_lt_of_le hpos0
      (Finset.single_le_sum
        (fun r _ ↦ sub_nonneg.mpr (levinSubinterval_endpoints_lt m r).le) h0)
  linarith

/-- For $m > 7$, the endpoints of `levinInterval m` satisfy
$0 \le \mathrm{levinIntervalLeft}(m)$ and $\mathrm{levinIntervalRight}(m) \le 1$. -/
theorem levinInterval_endpoints_mem {m : ℕ} (hm : 7 < m) :
    0 ≤ levinIntervalLeft m ∧ levinIntervalRight m ≤ 1 := by
  have hlt := levinIntervalLeft_lt_right hm
  have hsub := levinInterval_subset_Ico hm
  have hmem : levinIntervalLeft m ∈ levinInterval m := by
    rw [levinInterval_def]; exact ⟨le_rfl, hlt⟩
  refine ⟨(hsub hmem).1, ?_⟩
  by_contra hgt
  push Not at hgt
  let mid := max (levinIntervalLeft m) ((1 + levinIntervalRight m) / 2)
  have hmid_mem : mid ∈ levinInterval m := by
    rw [levinInterval_def]; exact ⟨le_max_left _ _, max_lt hlt (by linarith)⟩
  have hmid_lt_one : mid < 1 := (hsub hmid_mem).2
  have hmid_gt_one : 1 < mid := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  linarith

private lemma levinIntervalU_add_two_lt {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinIntervalU m l + 2 < 2 ^ levinWidth m l := by
  have hu4 : levinStartU m + 4 < 2 ^ levinWidth m (levinM m) :=
    (levinCoarseIndex_spec hm).2.2.2.2.1
  have hlen := levinInterval_length_le_three_div hm
  rw [levinIntervalLeft_def, levinIntervalU_levinM] at hlen
  have hright_le : levinIntervalRight m ≤ 1 - 2 / (2 : ℝ) ^ levinWidth m (levinM m) := by
    have hpowM_pos : (0 : ℝ) < (2 : ℝ) ^ levinWidth m (levinM m) := by positivity
    have hu5_R : (levinStartU m : ℝ) + 5 ≤ (2 : ℝ) ^ levinWidth m (levinM m) := by
      exact_mod_cast (show levinStartU m + 5 ≤ 2 ^ levinWidth m (levinM m) by omega)
    have hdiv : ((levinStartU m : ℝ) + 3) / (2 : ℝ) ^ levinWidth m (levinM m) ≤
        ((2 : ℝ) ^ levinWidth m (levinM m) - 2) / (2 : ℝ) ^ levinWidth m (levinM m) :=
      div_le_div_of_nonneg_right (by linarith) hpowM_pos.le
    have hrew : ((2 : ℝ) ^ levinWidth m (levinM m) - 2) / (2 : ℝ) ^ levinWidth m (levinM m) =
        1 - 2 / (2 : ℝ) ^ levinWidth m (levinM m) := by field_simp [hpowM_pos.ne']
    have hle3 : levinIntervalRight m ≤
        ((levinStartU m : ℝ) + 3) / (2 : ℝ) ^ levinWidth m (levinM m) := by
      rw [add_div]; linarith
    linarith
  have hw_mono : (2 : ℝ) ^ levinWidth m (levinM m) ≤ (2 : ℝ) ^ levinWidth m l :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (levinWidth_le_of_le hl)
  have htwo_div : 2 / (2 : ℝ) ^ levinWidth m l ≤ 2 / (2 : ℝ) ^ levinWidth m (levinM m) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hw_mono
  have htail_nonneg : 0 ≤ levinIntervalRight m -
      (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) := by
    rw [levinRightEndpoint_sub_eq_sum hm hl]
    exact Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (levinSubinterval_endpoints_lt m r).le
  have hlt_end := levinSubinterval_endpoints_lt m l
  have hpow_l_pos : (0 : ℝ) < (2 : ℝ) ^ levinWidth m l := by positivity
  have hu_lt_R : (levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l <
      1 - 2 / (2 : ℝ) ^ levinWidth m l := by linarith
  have hmul := (div_lt_iff₀ hpow_l_pos).mp hu_lt_R
  have hrhs : (1 - 2 / (2 : ℝ) ^ levinWidth m l) * (2 : ℝ) ^ levinWidth m l =
      (2 : ℝ) ^ levinWidth m l - 2 := by field_simp [hpow_l_pos.ne']
  rw [hrhs] at hmul
  have hcast : ((levinIntervalU m l + 2 : ℕ) : ℝ) < ((2 ^ levinWidth m l : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hcast

/-- For $m > 7$ and $l \le M$, $U(l) < 2^{w_l}$. -/
theorem levinIntervalU_lt {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinIntervalU m l < 2 ^ levinWidth m l :=
  lt_of_le_of_lt (Nat.le_add_right _ 2) (levinIntervalU_add_two_lt hm hl)

/-- For $m > 7$ and $l \le M$, $2 V(l) < 2 \cdot 2^{w_l}$ (equivalently $V(l) < 2^{w_l}$). -/
theorem levinIntervalTwoV_lt {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinIntervalTwoV m l < 2 * 2 ^ levinWidth m l := by
  have hu := levinIntervalU_add_two_lt hm hl
  have hstep := levinStepChoice_le_three m l (levinIntervalU m l)
  rw [levinIntervalTwoV_def]; omega

/-! ### 4. Single-block excess bound on $J_l$ and prefix-union bound `\label{equ:number:B_l}` -/

private lemma card_lower_half_dyadic_cell_ge {m l u : ℕ}
    (hm : 7 < m) (hl : l ≤ levinM m) (hu : u < 2 ^ levinWidth m l) :
    levinGammaCount m l (natBigBits (levinWidth m l) u) 0 ≤
      ((Finset.range (2 ^ m) ×ˢ
          Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
        fun p : ℕ × ℕ ↦
          Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
            Set.Ico ((u : ℝ) / (2 : ℝ) ^ levinWidth m l)
              ((u : ℝ) / (2 : ℝ) ^ levinWidth m l +
                1 / (2 : ℝ) ^ (levinWidth m l + 1))).card := by
  let w := levinWidth m l
  let B := levinHighMultiplier l
  let uVec := natBigBits w u
  have hw_pos : 1 ≤ w := levinWidth_pos hm hl
  have hB_lt : B < 2 ^ (2 ^ m - w) := levinHighMultiplier_lt hm hl
  have hB_bits : natLittleBits (2 ^ m - w) B = stackedBarVec (2 ^ m - w) l := by
    ext j; rw [natLittleBits_apply, natBit_def]
    exact levinHighMultiplier_bit_eq_stackedBarVec hm hl j
  let K : Finset ℕ := (Finset.range (2 ^ m - w)).filter fun k ↦ levinGammaBit m l uVec k = 0
  let lowOf (k : ℕ) : Fin (2 ^ w) :=
    (natLittleBitsEquiv w).symm
      ((pascalBlockA k w)⁻¹ *ᵥ (uVec - pascalBlockB m k w *ᵥ stackedBarVec (2 ^ m - w) l))
  let pairOf (k : ℕ) : ℕ × ℕ := (k, B * 2 ^ w + (lowOf k).val)
  have hinj : Set.InjOn pairOf (K : Set ℕ) := fun _ _ _ _ heq ↦ (Prod.mk.injEq ..).mp heq |>.1
  have hmaps : K.image pairOf ⊆
      (Finset.range (2 ^ m) ×ˢ
        Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ w)).filter
      fun p : ℕ × ℕ ↦
        Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
          Set.Ico ((u : ℝ) / (2 : ℝ) ^ w) ((u : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1)) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨k, hk, rfl⟩
    rcases Finset.mem_filter.mp hk with ⟨hk_rg, hk_bit⟩
    have hk_sub : k < 2 ^ m - w := Finset.mem_range.mp hk_rg
    have hlow_lt : (lowOf k).val < 2 ^ w := (lowOf k).isLt
    have hlow_bits : natLittleBits w (lowOf k).val =
        (pascalBlockA k w)⁻¹ *ᵥ (uVec - pascalBlockB m k w *ᵥ stackedBarVec (2 ^ m - w) l) := by
      rw [← natLittleBitsEquiv_apply]; exact (natLittleBitsEquiv w).apply_symm_apply _
    have hmul : pascalBlockA k w *ᵥ natLittleBits w (lowOf k).val +
        pascalBlockB m k w *ᵥ stackedBarVec (2 ^ m - w) l = uVec := by
      rw [(mulVec_pascalBlockA_eq_iff k w (natLittleBits w (lowOf k).val)
        (uVec - pascalBlockB m k w *ᵥ stackedBarVec (2 ^ m - w) l)).mpr hlow_bits, sub_add_cancel]
    have hdot := (levinGammaBit_eq_of_mulVec hm hl hmul).trans hk_bit
    have hhalf :=
      (fract_block_mem_half_dyadic_iff (m := m) (t := w) (k := k) (B := B)
        (low := (lowOf k).val) (u := u) (by omega) (by omega) hB_lt hlow_lt hu 0).mpr
        (by rw [hB_bits]; simpa only [Fin.val_zero, Nat.cast_zero] using And.intro hmul hdot)
    simp only [Fin.val_zero, Nat.cast_zero, zero_div, add_zero, zero_add] at hhalf
    dsimp only [pairOf]
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hk_sub.trans_le (Nat.sub_le _ _)), ?_⟩,
        hhalf⟩
    rw [levinBlockOffset_eq_mul hm hl]
    exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left hlow_lt _⟩
  rw [levinGammaCount_def]
  exact (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hmaps)

private lemma dyadic_cell_notMem_exceptional_of_subset_levinInterval {m l c : ℕ}
    (hm : 7 < m) (hl : l ≤ levinM m)
    (hsub : Set.Ico ((c : ℝ) / (2 : ℝ) ^ levinWidth m l)
        (((c : ℝ) + 1) / (2 : ℝ) ^ levinWidth m l) ⊆ levinInterval m) :
    c ∉ levinExceptionalCells m l :=
  (levinCoarseIndex_spec hm).2.2.1 l hl c (hsub.trans (levinInterval_subset_coarseCell hm))

private lemma levinSubinterval_subset_levinInterval {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    levinSubinterval m l ⊆ levinInterval m := by
  rw [← biUnion_levinSubinterval_eq hm]
  exact Set.subset_biUnion_of_mem (Finset.mem_range.mpr (by omega))

/-- Single-block excess lower bound on $J_l$: for $m > 7$ and $l \le M$, block $\mathcal{B}_l$
contributes at least $2^m \cdot 2^{w_l} \lambda(J_l) + (\mathcal{A}(l) - \frac{1}{2} 2^m)$ points
in $J_l$. -/
theorem card_block_levinSubinterval_ge {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l *
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) -
          (levinIntervalU m l : ℝ) / (2 : ℝ) ^ levinWidth m l) +
      ((levinMaxCount m l (natBigBits (levinWidth m l) (levinIntervalU m l)) : ℝ) -
        (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
    (((Finset.range (2 ^ m) ×ˢ
        Finset.Ico (levinBlockOffset m l)
          (levinBlockOffset m l + 2 ^ levinWidth m l)).filter fun p : ℕ × ℕ ↦
      Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
        levinSubinterval m l).card : ℝ) := by
  classical
  let w := levinWidth m l
  let u := levinIntervalU m l
  let uVec := natBigBits w u
  let Bset := Finset.range (2 ^ m) ×ˢ
    Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ w)
  let xPt (p : ℕ × ℕ) : ℝ :=
    Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber)
  have hu_add2 : u + 2 < 2 ^ w := levinIntervalU_add_two_lt hm hl
  have hu_lt : u < 2 ^ w := by omega
  have hu1_lt : u + 1 < 2 ^ w := by omega
  have hpow_w_ne : (2 : ℝ) ^ w ≠ 0 := by positivity
  by_cases hcase : levinGammaCount m l uVec 1 ≤ levinGammaCount m l uVec 0
  · have hstep : levinStepChoice m l u = 1 := by
      simp only [levinStepChoice_def, uVec, w, hcase, ↓reduceIte]
    have hmax : levinGammaCount m l uVec 0 = levinMaxCount m l uVec := by
      rw [levinMaxCount_def, max_eq_left hcase]
    have hsub_eq : levinSubinterval m l =
        Set.Ico ((u : ℝ) / (2 : ℝ) ^ w) ((u : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1)) := by
      rw [levinSubinterval_def, levinIntervalTwoV_def, hstep]
      congr 1
      push_cast; rw [pow_succ']; field_simp [hpow_w_ne]; ring
    have hfilt_eq :
        (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l) =
          Bset.filter fun p ↦
            xPt p ∈ Set.Ico ((u : ℝ) / (2 : ℝ) ^ w)
              ((u : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1)) :=
      Finset.filter_congr fun p _ ↦ by rw [hsub_eq]
    have hcard := card_lower_half_dyadic_cell_ge hm hl hu_lt
    change levinGammaCount m l uVec 0 ≤
      (Bset.filter fun p ↦
        xPt p ∈ Set.Ico ((u : ℝ) / (2 : ℝ) ^ w)
          ((u : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1))).card at hcard
    rw [hmax, ← hfilt_eq] at hcard
    have hcard_R : (levinMaxCount m l uVec : ℝ) ≤
        ((Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card : ℝ) := by exact_mod_cast hcard
    have hlen_term :
        (2 : ℝ) ^ m * (2 : ℝ) ^ w *
          ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w) - (u : ℝ) / (2 : ℝ) ^ w) =
        (1 / 2 : ℝ) * (2 : ℝ) ^ m := by
      dsimp only [w, u]
      rw [levinSubinterval_len_eq, hstep]; push_cast; field_simp [hpow_w_ne]
    change (2 : ℝ) ^ m * (2 : ℝ) ^ w *
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w) - (u : ℝ) / (2 : ℝ) ^ w) +
      ((levinMaxCount m l uVec : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
      ((Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card : ℝ)
    linarith
  · have hstep : levinStepChoice m l u = 3 := by
      simp only [levinStepChoice_def, uVec, w, hcase, ↓reduceIte]
    have hmax : levinGammaCount m l uVec 1 = levinMaxCount m l uVec := by
      rw [levinMaxCount_def, max_eq_right (by omega)]
    let I₁ : Set ℝ := Set.Ico ((u : ℝ) / (2 : ℝ) ^ w) (((u : ℝ) + 1) / (2 : ℝ) ^ w)
    let I₂ : Set ℝ := Set.Ico (((u : ℝ) + 1) / (2 : ℝ) ^ w)
      ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w))
    have hJl_union : levinSubinterval m l = I₁ ∪ I₂ := by
      dsimp only [I₁, I₂]
      rw [levinSubinterval_def]
      symm
      refine Set.Ico_union_Ico_eq_Ico
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) ?_
      rw [levinIntervalTwoV_def, hstep]
      have hrew : ((u : ℝ) + 1) / (2 : ℝ) ^ w = (2 * (u : ℝ) + 2) / (2 * (2 : ℝ) ^ w) := by
        field_simp [hpow_w_ne]
      rw [hrew]; push_cast
      exact div_le_div_of_nonneg_right (by dsimp [u]; linarith) (by positivity)
    have hI₁_sub : I₁ ⊆ levinInterval m := by
      have hsub1 : I₁ ⊆ levinSubinterval m l := by rw [hJl_union]; exact Set.subset_union_left
      exact hsub1.trans (levinSubinterval_subset_levinInterval hm hl)
    have hcard_I₁ : (Bset.filter fun p ↦ xPt p ∈ I₁).card = 2 ^ m :=
      card_dyadic_cell_eq_of_notMem_exceptional hu_lt
        (dyadic_cell_notMem_exceptional_of_subset_levinInterval hm hl hI₁_sub)
    have hI₂_eq : I₂ =
        Set.Ico (((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w)
          (((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1)) := by
      dsimp only [I₂]
      rw [levinIntervalTwoV_def, hstep]
      congr 1
      · push_cast; rfl
      · push_cast; rw [pow_succ']; field_simp [hpow_w_ne]; dsimp [u]; ring
    have hfilt_I₂ :
        (Bset.filter fun p ↦ xPt p ∈ I₂) =
          Bset.filter fun p ↦
            xPt p ∈ Set.Ico (((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w)
              (((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1)) :=
      Finset.filter_congr fun p _ ↦ by rw [hI₂_eq]
    have hcard_I₂ := card_lower_half_dyadic_cell_ge hm hl hu1_lt
    change levinGammaCount m l (natBigBits w (u + 1)) 0 ≤
      (Bset.filter fun p ↦
        xPt p ∈ Set.Ico (((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w)
          (((u + 1 : ℕ) : ℝ) / (2 : ℝ) ^ w + 1 / (2 : ℝ) ^ (w + 1))).card at hcard_I₂
    have heven : Even u := even_levinIntervalU hm hl
    have hw_pos : 1 ≤ w := levinWidth_pos hm hl
    have hinit : ∀ r : Fin w, r.val + 1 < w → natBigBits w (u + 1) r = uVec r := fun r hr ↦ by
      rw [natBigBits_add_one_of_even hw_pos heven r]
      have hne : r.val ≠ w - 1 := by omega
      simp [hne, uVec]
    let lastIdx : Fin w := ⟨w - 1, Nat.sub_lt hw_pos Nat.zero_lt_one⟩
    have hlast : natBigBits w (u + 1) lastIdx = uVec lastIdx + 1 := by
      rw [natBigBits_add_one_of_even hw_pos heven lastIdx]
      dsimp only [lastIdx, uVec]
      rw [natBigBits_last_of_even hw_pos heven]
      simp
    have hflip : levinGammaCount m l (natBigBits w (u + 1)) 0 = levinGammaCount m l uVec 1 := by
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [← h11]; exact levinGammaCount_flip_last hm hl hinit hlast 1
    rw [hflip, hmax, ← hfilt_I₂] at hcard_I₂
    have hfilt_union :
        (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l) =
          (Bset.filter fun p ↦ xPt p ∈ I₁) ∪ (Bset.filter fun p ↦ xPt p ∈ I₂) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter]
      rw [hJl_union, Set.mem_union]
      tauto
    have hdisj : Disjoint (Bset.filter fun p ↦ xPt p ∈ I₁) (Bset.filter fun p ↦ xPt p ∈ I₂) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
    have hcard_tot :
        (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card =
          (Bset.filter fun p ↦ xPt p ∈ I₁).card + (Bset.filter fun p ↦ xPt p ∈ I₂).card := by
      rw [hfilt_union, Finset.card_union_of_disjoint hdisj]
    have htot_ge : 2 ^ m + levinMaxCount m l uVec ≤
        (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card := by omega
    have htot_ge_R : (2 : ℝ) ^ m + (levinMaxCount m l uVec : ℝ) ≤
        ((Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card : ℝ) := by exact_mod_cast htot_ge
    have hlen_term :
        (2 : ℝ) ^ m * (2 : ℝ) ^ w *
          ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w) - (u : ℝ) / (2 : ℝ) ^ w) =
        (3 / 2 : ℝ) * (2 : ℝ) ^ m := by
      rw [levinSubinterval_len_eq, hstep]; push_cast; field_simp [hpow_w_ne]; ring
    change (2 : ℝ) ^ m * (2 : ℝ) ^ w *
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w) - (u : ℝ) / (2 : ℝ) ^ w) +
      ((levinMaxCount m l uVec : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
      ((Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card : ℝ)
    linarith

private lemma mem_Ico_dyadic_biUnion_iff (a b w : ℕ) (x : ℝ) :
    x ∈ Set.Ico ((a : ℝ) / (2 : ℝ) ^ w) ((b : ℝ) / (2 : ℝ) ^ w) ↔
      ∃ c ∈ Finset.Ico a b,
        x ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ w) (((c : ℝ) + 1) / (2 : ℝ) ^ w) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  constructor
  · rintro ⟨hlo, hhi⟩
    have hx_nonneg : 0 ≤ x * (2 : ℝ) ^ w :=
      mul_nonneg ((div_nonneg (Nat.cast_nonneg a) hpow.le).trans hlo) hpow.le
    let c : ℕ := ⌊x * (2 : ℝ) ^ w⌋₊
    have hac : a ≤ c := by
      have hfl : ⌊(a : ℝ)⌋₊ = a := Nat.floor_natCast a
      rw [← hfl]; exact Nat.floor_mono ((div_le_iff₀ hpow).mp hlo)
    have hcb : c < b := (Nat.floor_lt hx_nonneg).mpr ((lt_div_iff₀ hpow).mp hhi)
    refine ⟨c, Finset.mem_Ico.mpr ⟨hac, hcb⟩,
      (div_le_iff₀ hpow).mpr (Nat.floor_le hx_nonneg),
      (lt_div_iff₀ hpow).mpr (Nat.lt_floor_add_one _)⟩
  · rintro ⟨c, hc, hx_c⟩
    rcases Finset.mem_Ico.mp hc with ⟨hac, hcb⟩
    exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hac) hpow.le).trans hx_c.1,
      hx_c.2.trans_le
        (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hcb) hpow.le)⟩

/-- Cumulative prefix-union block excess bound: for $m > 7$ and $l \le M$, block $\mathcal{B}_l$
contributes at least $2^m \cdot 2^{w_l} \lambda(J_M \cup \dots \cup J_l) +
(\mathcal{A}(l) - \frac{1}{2} 2^m)$ points in $J_M \cup \dots \cup J_l$. -/
theorem card_block_prefixUnion_levinSubinterval_ge {m l : ℕ} (hm : 7 < m) (hl : l ≤ levinM m) :
    (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l *
        ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) -
          levinIntervalLeft m) +
      ((levinMaxCount m l (natBigBits (levinWidth m l) (levinIntervalU m l)) : ℝ) -
        (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
    (((Finset.range (2 ^ m) ×ˢ
        Finset.Ico (levinBlockOffset m l)
          (levinBlockOffset m l + 2 ^ levinWidth m l)).filter fun p : ℕ × ℕ ↦
      Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
        levinPrefixUnion m l).card : ℝ) := by
  classical
  let w := levinWidth m l
  let u := levinIntervalU m l
  let uMin : ℕ := levinStartU m * 2 ^ (8 * (levinM m - l))
  let Bset := Finset.range (2 ^ m) ×ˢ
    Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ w)
  let xPt (p : ℕ × ℕ) : ℝ :=
    Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber)
  have hw_eq : w = levinWidth m (levinM m) + 8 * (levinM m - l) :=
    levinWidth_sub_eq hm hl le_rfl
  have hpow_w_pos : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
  have huMin_div : (uMin : ℝ) / (2 : ℝ) ^ w = levinIntervalLeft m := by
    rw [levinIntervalLeft_def, levinIntervalU_levinM]
    have hpow_diff : (2 : ℝ) ^ (8 * (levinM m - l)) ≠ 0 := by positivity
    dsimp only [uMin]; rw [hw_eq, pow_add]; push_cast
    exact mul_div_mul_right _ _ hpow_diff
  have hleft_le : levinIntervalLeft m ≤ (u : ℝ) / (2 : ℝ) ^ w := by
    rw [levinIntervalLeft_def]; exact levinLeftEndpoint_mono hm hl le_rfl
  have huMin_le_u : uMin ≤ u := by
    have hR : (uMin : ℝ) / (2 : ℝ) ^ w ≤ (u : ℝ) / (2 : ℝ) ^ w := by rwa [huMin_div]
    exact_mod_cast (div_le_div_iff_of_pos_right hpow_w_pos).mp hR
  have hu_lt : u < 2 ^ w := levinIntervalU_lt hm hl
  let P_int : Set ℝ := Set.Ico (levinIntervalLeft m) ((u : ℝ) / (2 : ℝ) ^ w)
  have hP_card : (Bset.filter fun p ↦ xPt p ∈ P_int).card = 2 ^ m * (u - uMin) := by
    have hbiUnion :
        (Bset.filter fun p ↦ xPt p ∈ P_int) =
          (Finset.Ico uMin u).biUnion fun c ↦
            Bset.filter fun p ↦
              xPt p ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ w) (((c : ℝ) + 1) / (2 : ℝ) ^ w) := by
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_filter, P_int, ← huMin_div,
        mem_Ico_dyadic_biUnion_iff uMin u w]
      exact ⟨fun ⟨hp, c, hc, hxc⟩ ↦ ⟨c, hc, hp, hxc⟩, fun ⟨c, hc, hp, hxc⟩ ↦ ⟨hp, c, hc, hxc⟩⟩
    have hdisj :
        (Finset.Ico uMin u : Set ℕ).PairwiseDisjoint fun c ↦
          Bset.filter fun p ↦
            xPt p ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ w) (((c : ℝ) + 1) / (2 : ℝ) ^ w) := by
      intro c₁ _ c₂ _ hne
      refine Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((c₁ : ℝ) + 1) / (2 : ℝ) ^ w ≤ (c₂ : ℝ) / (2 : ℝ) ^ w :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hpow_w_pos.le
        exact not_lt_of_ge (hle.trans h2.1) h1.2
      · have hle : ((c₂ : ℝ) + 1) / (2 : ℝ) ^ w ≤ (c₁ : ℝ) / (2 : ℝ) ^ w :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hpow_w_pos.le
        exact not_lt_of_ge (hle.trans h1.1) h2.2
    rw [hbiUnion, Finset.card_biUnion hdisj]
    have hcell_card : ∀ c ∈ Finset.Ico uMin u,
        (Bset.filter fun p ↦
          xPt p ∈ Set.Ico ((c : ℝ) / (2 : ℝ) ^ w) (((c : ℝ) + 1) / (2 : ℝ) ^ w)).card =
          2 ^ m := by
      intro c hc
      rcases Finset.mem_Ico.mp hc with ⟨hc_lo, hc_hi⟩
      have hc_sub : Set.Ico ((c : ℝ) / (2 : ℝ) ^ w) (((c : ℝ) + 1) / (2 : ℝ) ^ w) ⊆
          levinInterval m := by
        intro x hx; rw [levinInterval_def]; refine ⟨?_, ?_⟩
        · rw [← huMin_div]
          exact (div_le_div_of_nonneg_right (by exact_mod_cast hc_lo) hpow_w_pos.le).trans hx.1
        · have h1 : ((c : ℝ) + 1) / (2 : ℝ) ^ w ≤ (u : ℝ) / (2 : ℝ) ^ w :=
            div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hc_hi) hpow_w_pos.le
          have h2 := levinSubinterval_endpoints_lt m l
          have htail := levinRightEndpoint_sub_eq_sum hm hl
          have hnonneg : 0 ≤ ∑ r ∈ Finset.range l,
              ((levinIntervalTwoV m r : ℝ) / (2 * (2 : ℝ) ^ levinWidth m r) -
                (levinIntervalU m r : ℝ) / (2 : ℝ) ^ levinWidth m r) :=
            Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (levinSubinterval_endpoints_lt m r).le
          exact hx.2.trans_le (h1.trans (h2.le.trans (by linarith)))
      exact card_dyadic_cell_eq_of_notMem_exceptional (hc_hi.trans hu_lt)
        (dyadic_cell_notMem_exceptional_of_subset_levinInterval hm hl hc_sub)
    rw [Finset.sum_congr rfl hcell_card, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_comm]
  have hpref_split : levinPrefixUnion m l = P_int ∪ levinSubinterval m l := by
    rw [levinPrefixUnion_eq_Ico hm hl, levinSubinterval_def]
    exact (Set.Ico_union_Ico_eq_Ico hleft_le (levinSubinterval_endpoints_lt m l).le).symm
  have hfilt_union :
      (Bset.filter fun p ↦ xPt p ∈ levinPrefixUnion m l) =
        (Bset.filter fun p ↦ xPt p ∈ P_int) ∪
          (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter]
    rw [hpref_split, Set.mem_union]
    tauto
  have hdisj_PJ :
      Disjoint (Bset.filter fun p ↦ xPt p ∈ P_int)
        (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l) := by
    refine Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ?_
    rw [levinSubinterval_def] at h2
    exact not_le_of_gt h1.2 h2.1
  have hcard_add :
      (Bset.filter fun p ↦ xPt p ∈ levinPrefixUnion m l).card =
        (Bset.filter fun p ↦ xPt p ∈ P_int).card +
          (Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card := by
    rw [hfilt_union, Finset.card_union_of_disjoint hdisj_PJ]
  have hP_card_R :
      ((Bset.filter fun p ↦ xPt p ∈ P_int).card : ℝ) =
        (2 : ℝ) ^ m * (2 : ℝ) ^ w * ((u : ℝ) / (2 : ℝ) ^ w - levinIntervalLeft m) := by
    rw [hP_card, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub huMin_le_u, ← huMin_div]
    field_simp [hpow_w_pos.ne']
  have hJl_ge := card_block_levinSubinterval_ge hm hl
  change (2 : ℝ) ^ m * (2 : ℝ) ^ w *
      ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w) - (u : ℝ) / (2 : ℝ) ^ w) +
    ((levinMaxCount m l (natBigBits w u) : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
    ((Bset.filter fun p ↦ xPt p ∈ levinSubinterval m l).card : ℝ) at hJl_ge
  change (2 : ℝ) ^ m * (2 : ℝ) ^ w *
      ((levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ w) - levinIntervalLeft m) +
    ((levinMaxCount m l (natBigBits w u) : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
    ((Bset.filter fun p ↦ xPt p ∈ levinPrefixUnion m l).card : ℝ)
  rw [hcard_add, Nat.cast_add, hP_card_R]
  linarith

/-! ### 5. Master constructive excess theorem and Main Theorem (Theorem 1) -/

private lemma card_block_Ico_eq_sum_blocks (m : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.Ico (levinBlockStart m) (levinSampleSize m)).filter P).card =
      ∑ l ∈ Finset.range (levinM m + 1),
        ((Finset.range (2 ^ m) ×ˢ
            Finset.Ico (levinBlockOffset m l)
              (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
          fun p : ℕ × ℕ ↦ P (levinBlockStart m + 2 ^ m * p.2 + p.1)).card := by
  let Q := levinBlockOffset m (levinM m + 1)
  have hbij :
      ((Finset.Ico (levinBlockStart m) (levinBlockStart m + 2 ^ m * Q)).filter P).card =
        ((Finset.range (2 ^ m) ×ˢ Finset.range Q).filter fun p : ℕ × ℕ ↦
          P (levinBlockStart m + 2 ^ m * p.2 + p.1)).card := by
    refine Finset.card_bij
      (fun n _ ↦ ((n - levinBlockStart m) % 2 ^ m, (n - levinBlockStart m) / 2 ^ m)) ?_ ?_ ?_
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn_ico, hP⟩
      rcases Finset.mem_Ico.mp hn_ico with ⟨hn1, hn2⟩
      have hoff : n - levinBlockStart m < 2 ^ m * Q := by omega
      have hdiv : (n - levinBlockStart m) / 2 ^ m < Q :=
        (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m)).mpr (by rw [mul_comm]; exact hoff)
      have hrec : levinBlockStart m + 2 ^ m * ((n - levinBlockStart m) / 2 ^ m) +
          (n - levinBlockStart m) % 2 ^ m = n := by
        have := Nat.div_add_mod (n - levinBlockStart m) (2 ^ m); omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos m)), Finset.mem_range.mpr hdiv⟩, ?_⟩
      rwa [hrec]
    · intro n₁ h₁ n₂ h₂ heq
      rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h₁).1 with ⟨h₁_lo, _⟩
      rcases Finset.mem_Ico.mp (Finset.mem_filter.mp h₂).1 with ⟨h₂_lo, _⟩
      rcases (Prod.mk.injEq ..).mp heq with ⟨heq1, heq2⟩
      have hd1 := Nat.div_add_mod (n₁ - levinBlockStart m) (2 ^ m)
      have hd2 := Nat.div_add_mod (n₂ - levinBlockStart m) (2 ^ m)
      rw [heq1, heq2] at hd1; omega
    · rintro ⟨k, q⟩ hkq
      rcases Finset.mem_filter.mp hkq with ⟨hkq_prod, hP⟩
      rcases Finset.mem_product.mp hkq_prod with ⟨hk_rg, hq_rg⟩
      have hk : k < 2 ^ m := Finset.mem_range.mp hk_rg
      have hq : q < Q := Finset.mem_range.mp hq_rg
      let n := levinBlockStart m + 2 ^ m * q + k
      have hn_hi : n < levinBlockStart m + 2 ^ m * Q := by
        have h1 : 2 ^ m * q + k < 2 ^ m * (q + 1) := by ring_nf; omega
        have h2 : 2 ^ m * (q + 1) ≤ 2 ^ m * Q := Nat.mul_le_mul_left _ hq
        omega
      refine ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hn_hi⟩, hP⟩, ?_⟩
      have hoff : n - levinBlockStart m = 2 ^ m * q + k := by omega
      rw [hoff, mul_comm (2 ^ m) q, Nat.mul_add_mod_of_lt hk, mul_comm q (2 ^ m),
        Nat.mul_add_div (Nat.two_pow_pos m), Nat.div_eq_of_lt hk, add_zero]
  have hQ_part : ∀ K : ℕ,
      Finset.range (levinBlockOffset m K) =
        (Finset.range K).biUnion fun l ↦
          Finset.Ico (levinBlockOffset m l) (levinBlockOffset m l + 2 ^ levinWidth m l) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have hsplit_rg : Finset.range (K + 1) = insert K (Finset.range K) := by
        ext r; simp only [Finset.mem_range, Finset.mem_insert]; omega
      have hpos : 0 < 2 ^ levinWidth m K := Nat.two_pow_pos _
      rw [hsplit_rg, Finset.biUnion_insert, ← ih, levinBlockOffset_succ]
      ext q; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hoff_mono : ∀ {a b : ℕ}, a < b →
      levinBlockOffset m a + 2 ^ levinWidth m a ≤ levinBlockOffset m b := fun {a b} hab ↦ by
    rw [← levinBlockOffset_succ, levinBlockOffset_def, levinBlockOffset_def]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_of_lt hab))
  have hprod_biUnion :
      ((Finset.range (2 ^ m) ×ˢ Finset.range Q).filter fun p : ℕ × ℕ ↦
          P (levinBlockStart m + 2 ^ m * p.2 + p.1)) =
        (Finset.range (levinM m + 1)).biUnion fun l ↦
          (Finset.range (2 ^ m) ×ˢ
              Finset.Ico (levinBlockOffset m l)
                (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
            fun p : ℕ × ℕ ↦ P (levinBlockStart m + 2 ^ m * p.2 + p.1) := by
    ext p
    simp only [Q, hQ_part (levinM m + 1), Finset.mem_filter, Finset.mem_product,
      Finset.mem_biUnion]
    exact ⟨fun ⟨⟨hp1, l, hl, hp2⟩, hP⟩ ↦ ⟨l, hl, ⟨hp1, hp2⟩, hP⟩,
      fun ⟨l, hl, ⟨hp1, hp2⟩, hP⟩ ↦ ⟨⟨hp1, l, hl, hp2⟩, hP⟩⟩
  have hdisj :
      (Finset.range (levinM m + 1) : Set ℕ).PairwiseDisjoint fun l ↦
        (Finset.range (2 ^ m) ×ˢ
            Finset.Ico (levinBlockOffset m l)
              (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
          fun p : ℕ × ℕ ↦ P (levinBlockStart m + 2 ^ m * p.2 + p.1) := by
    intro l₁ _ l₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    have h₁ := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).2
    have h₂ := Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hoff_mono hlt; omega
    · have := hoff_mono hgt; omega
  rw [levinSampleSize_eq_add_mul_offset, hbij, hprod_biUnion, Finset.card_biUnion hdisj]

private lemma levinLogError_and_sq_bounds {m : ℕ} (hm20 : 20 ≤ m) :
    (20 / Real.log 2) * Real.log (levinBlockStart m : ℝ) +
        (43 / 2 ^ 19 : ℝ) * (Real.log (levinSampleSize m : ℝ)) ^ 2 ≤
      (86 / 2 ^ 15 : ℝ) * (2 : ℝ) ^ (2 * m) := by
  have hm7 : 7 < m := by omega
  let N := levinSampleSize m
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hdelta_le : 20 / Real.log 2 ≤ 40 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
    rw [Real.log_inv] at h; norm_num at h
    rw [div_le_iff₀ hlog2_pos]; linarith
  have hstart_pos : 0 < levinBlockStart m := by
    have h2 : 8 ≤ levinBlockStart m := by
      rw [← levinBlockStart_two]; exact levinBlockStart_le_of_le (by omega) (by omega)
    omega
  have hlog_nm_le_N : Real.log (levinBlockStart m : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hstart_pos)
      (Nat.cast_le.mpr (levinBlockStart_lt_levinSampleSize m).le)
  have h1N : 1 ≤ N :=
    Nat.succ_le_of_lt (hstart_pos.trans (levinBlockStart_lt_levinSampleSize m))
  have hlog_N_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast h1N)
  have hlog_err_le :
      (20 / Real.log 2) * Real.log (levinBlockStart m : ℝ) ≤ 80 * (2 : ℝ) ^ m := by
    have h1 := mul_le_mul_of_nonneg_left hlog_nm_le_N (show 0 ≤ 20 / Real.log 2 by positivity)
    have h2 := mul_le_mul hdelta_le (log_levinSampleSize_le_two_mul_two_pow hm7)
      hlog_N_nonneg (by norm_num)
    linarith
  have h80_le : 80 * (2 : ℝ) ^ m ≤ (43 / 2 ^ 15 : ℝ) * (2 : ℝ) ^ (2 * m) := by
    have hpow20 : (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm20
    have h80_pow : (80 : ℝ) ≤ (43 / 2 ^ 15 : ℝ) * (2 : ℝ) ^ m :=
      (by norm_num : (80 : ℝ) ≤ (43 / 2 ^ 15 : ℝ) * (2 : ℝ) ^ 20).trans
        (mul_le_mul_of_nonneg_left hpow20 (by norm_num))
    rw [show (2 : ℝ) ^ (2 * m) = (2 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← pow_add, two_mul],
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h80_pow (by positivity)
  have hc_sq : (43 / 2 ^ 19 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
      (43 / 2 ^ 15 : ℝ) * (2 : ℝ) ^ (2 * m) := by
    have hmul := mul_le_mul_of_nonneg_left (log_levinSampleSize_sq_le hm7)
      (show (0 : ℝ) ≤ 43 / 2 ^ 19 by norm_num)
    have hconst : (43 / 2 ^ 19 : ℝ) * (16 * (2 : ℝ) ^ (2 * m)) =
        (43 / 2 ^ 15 : ℝ) * (2 : ℝ) ^ (2 * m) := by ring
    linarith
  linarith

/-- Constructive interval excess theorem: there exist $c > 0$ and $m_0 \in \mathbb{N}$ such that for
every $m \ge m_0$, $n_m < N_m < n_{m + 1}$ and there exists $[a, b) \subseteq [0, 1)$ with
$\#\{0 \le n < N_m : a \le \{2^n \alpha\} < b\} \ge N_m (b - a) + c (\log N_m)^2$. -/
theorem exists_pos_interval_excess_levinSampleSize :
    ∃ c > 0, ∃ m₀ : ℕ, ∀ m ≥ m₀,
      levinBlockStart m < levinSampleSize m ∧
      levinSampleSize m < levinBlockStart (m + 1) ∧
      ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧
        (levinSampleSize m : ℝ) * (b - a) + c * (Real.log (levinSampleSize m : ℝ)) ^ 2 ≤
          (((Finset.range (levinSampleSize m)).filter fun n ↦
            a ≤ Int.fract ((2 : ℝ) ^ n * levinNumber) ∧
              Int.fract ((2 : ℝ) ^ n * levinNumber) < b).card : ℝ) := by
  classical
  refine ⟨43 / 2 ^ 19, by positivity, 20, fun m hm20 ↦ ?_⟩
  have hm7 : 7 < m := by omega
  refine ⟨levinBlockStart_lt_levinSampleSize m, levinSampleSize_lt_succ hm7, ?_⟩
  let a := levinIntervalLeft m
  let b := levinIntervalRight m
  have hab_lt : a < b := levinIntervalLeft_lt_right hm7
  obtain ⟨ha0, hb1⟩ := levinInterval_endpoints_mem hm7
  refine ⟨a, b, ha0, hab_lt, hb1, ?_⟩
  let N := levinSampleSize m
  let x (n : ℕ) : ℝ := Int.fract ((2 : ℝ) ^ n * levinNumber)
  have hpart_N :
      ((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b).card =
        ((Finset.range (levinBlockStart m)).filter fun n ↦ x n ∈ Set.Ico a b).card +
          ((Finset.Ico (levinBlockStart m) N).filter fun n ↦ x n ∈ Set.Ico a b).card := by
    have hunion : Finset.range N =
        Finset.range (levinBlockStart m) ∪ Finset.Ico (levinBlockStart m) N := by
      have hlt := levinBlockStart_lt_levinSampleSize m
      ext n; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico, N]; omega
    have hdisj : Disjoint (Finset.range (levinBlockStart m)) (Finset.Ico (levinBlockStart m) N) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    have hcongr :
        ((Finset.range N).filter fun n ↦ a ≤ x n ∧ x n < b) =
          (Finset.range N).filter fun n ↦ x n ∈ Set.Ico a b :=
      Finset.filter_congr fun _ _ ↦ Iff.rfl
    rw [hcongr, hunion, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
  have hprefix := card_prefix_levinBlockStart_Ico_ge (by omega : 2 ≤ m) ha0 hab_lt.le hb1
  have hblocks_eq := card_block_Ico_eq_sum_blocks m (fun n ↦ x n ∈ Set.Ico a b)
  let uVecs : ∀ l, Fin (levinWidth m l) → ZMod 2 := fun l ↦
    natBigBits (levinWidth m l) (levinIntervalU m l)
  have hblock_term : ∀ l ∈ Finset.range (levinM m + 1),
      (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l * (b - a) -
          (2 : ℝ) ^ m * (3 / 256 : ℝ) +
          ((levinMaxCount m l (uVecs l) : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m) ≤
        (((Finset.range (2 ^ m) ×ˢ
            Finset.Ico (levinBlockOffset m l)
              (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
          fun p : ℕ × ℕ ↦ x (levinBlockStart m + 2 ^ m * p.2 + p.1) ∈ Set.Ico a b).card : ℝ) := by
    intro l hl_rg
    have hl : l ≤ levinM m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_rg)
    have hpref_sub : levinPrefixUnion m l ⊆ Set.Ico a b := by
      rw [levinPrefixUnion_def, ← levinInterval_def, ← biUnion_levinSubinterval_eq hm7]
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨r, hr, hzr⟩
      exact Set.mem_iUnion₂.mpr
        ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hr).2), hzr⟩
    have hB_l := card_block_prefixUnion_levinSubinterval_ge hm7 hl
    have hmono_card :
        (((Finset.range (2 ^ m) ×ˢ
            Finset.Ico (levinBlockOffset m l)
              (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
          fun p : ℕ × ℕ ↦
            Int.fract ((2 : ℝ) ^ (levinBlockStart m + 2 ^ m * p.2 + p.1) * levinNumber) ∈
              levinPrefixUnion m l).card : ℝ) ≤
        (((Finset.range (2 ^ m) ×ˢ
            Finset.Ico (levinBlockOffset m l)
              (levinBlockOffset m l + 2 ^ levinWidth m l)).filter
          fun p : ℕ × ℕ ↦ x (levinBlockStart m + 2 ^ m * p.2 + p.1) ∈ Set.Ico a b).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card fun p hp ↦ by
        rcases Finset.mem_filter.mp hp with ⟨hp1, hp2⟩
        exact Finset.mem_filter.mpr ⟨hp1, hpref_sub hp2⟩)
    have htail_mul :
        (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l *
          (b - (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l)) ≤
        (2 : ℝ) ^ m * (3 / 256 : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (levinTailUnion_length_le hm7 hl)
        (show (0 : ℝ) ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l by positivity)
      have hpow_ne : (2 : ℝ) ^ levinWidth m l ≠ 0 := by positivity
      have hrew :
          (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l * (3 / (2 : ℝ) ^ (levinWidth m l + 8)) =
            (2 : ℝ) ^ m * (3 / 256 : ℝ) := by
        rw [pow_add]; field_simp [hpow_ne]; ring
      linarith
    have hsplit_ba :
        (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l) - levinIntervalLeft m =
          (b - a) - (b - (levinIntervalTwoV m l : ℝ) / (2 * (2 : ℝ) ^ levinWidth m l)) := by
      dsimp only [a, b]; ring
    rw [hsplit_ba, mul_sub] at hB_l
    exact (by linarith : _ ≤ _).trans hmono_card
  have hsum_blocks := Finset.sum_le_sum hblock_term
  rw [← Nat.cast_sum, ← hblocks_eq] at hsum_blocks
  have hsum_max := sum_levinMaxCount_ge_of_twenty_le hm20 uVecs
  have hN_len :
      (levinBlockStart m : ℝ) * (b - a) +
        ∑ l ∈ Finset.range (levinM m + 1), (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l * (b - a) =
      (N : ℝ) * (b - a) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, ← add_mul]
    congr 1; dsimp only [N]; rw [levinSampleSize_def]; push_cast; rfl
  have hloss_sum :
      ∑ _l ∈ Finset.range (levinM m + 1),
          ((2 : ℝ) ^ m * (3 / 256 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ m) =
        (2 : ℝ) ^ (2 * m) * (131 / 2 ^ 15 : ℝ) := by
    rw [Finset.sum_const, Finset.card_range, levinM_add_one (by omega), nsmul_eq_mul]
    have hexp : 2 * m = (m - 7) + m + 7 := by omega
    rw [Nat.cast_pow, Nat.cast_ofNat, hexp, pow_add, pow_add]; ring
  have hlog_sq_abs := levinLogError_and_sq_bounds hm20
  have hsum_expand :
      ∑ l ∈ Finset.range (levinM m + 1),
        ((2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l * (b - a) -
          (2 : ℝ) ^ m * (3 / 256 : ℝ) +
          ((levinMaxCount m l (uVecs l) : ℝ) - (1 / 2 : ℝ) * (2 : ℝ) ^ m)) =
      (∑ l ∈ Finset.range (levinM m + 1), (2 : ℝ) ^ m * (2 : ℝ) ^ levinWidth m l * (b - a)) +
        (∑ l ∈ Finset.range (levinM m + 1), (levinMaxCount m l (uVecs l) : ℝ)) -
        ∑ _l ∈ Finset.range (levinM m + 1),
          ((2 : ℝ) ^ m * (3 / 256 : ℝ) + (1 / 2 : ℝ) * (2 : ℝ) ^ m) := by
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum_expand, hloss_sum] at hsum_blocks
  rw [hpart_N, Nat.cast_add]
  linarith [hprefix, hsum_blocks, hsum_max, hN_len, hlog_sq_abs]

/-- Discrepancy lower bound for Levin's normal number in base $2$: there exists a constant $c > 0$
such that $D_N(\{2^n \alpha\}) \ge c (\log N)^2 / N$ holds frequently as $N \to \infty$. -/
theorem exists_pos_frequently_seqDiscrepancy_levinNumber_ge :
    ∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
      c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
        seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N := by
  obtain ⟨c, hc, m₀, hm₀⟩ := exists_pos_interval_excess_levinSampleSize
  refine ⟨c, hc, Filter.frequently_atTop.mpr fun B ↦ ?_⟩
  let m := max m₀ (B + 2)
  let N := levinSampleSize m
  have hm_ge : m ≥ m₀ := le_max_left _ _
  have hm_B : B + 2 ≤ m := le_max_right _ _
  have hlin := sub_one_le_levinBlockStart (show 1 ≤ m by omega)
  have hlt := levinBlockStart_lt_levinSampleSize m
  have hBN : B ≤ N := by dsimp only [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by dsimp only [N]; omega)
  obtain ⟨_, _, a, b, ha, hab, hb, hexcess⟩ := hm₀ m hm_ge
  refine ⟨N, hBN, le_seqDiscrepancy_of_Ico ha hab hb ?_⟩
  have hdiv := (div_le_div_iff_of_pos_right hN_pos).mpr hexcess
  have hlhs :
      ((N : ℝ) * (b - a) + c * (Real.log (N : ℝ)) ^ 2) / (N : ℝ) =
        (b - a) + c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) := by field_simp [hN_pos.ne']
  rw [hlhs] at hdiv
  exact (by linarith : c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤ _).trans (le_abs_self _)

/-- Set-theoretic infinite-family form of the discrepancy lower bound for Levin's normal number:
there exists $c > 0$ such that $D_N(\{2^n \alpha\}) \ge c (\log N)^2 / N$ holds for infinitely
many $N \in \mathbb{N}$. -/
theorem exists_pos_infinite_seqDiscrepancy_levinNumber_ge :
    ∃ c > 0,
      {N : ℕ |
        c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
          seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N}.Infinite := by
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_seqDiscrepancy_levinNumber_ge
  rw [Filter.frequently_atTop] at hfreq
  refine ⟨c, hc, Set.infinite_of_forall_exists_gt fun n ↦ ?_⟩
  obtain ⟨N, hN_ge, hN⟩ := hfreq (n + 1)
  exact ⟨N, hN, by omega⟩

/-- Lower bound for the $1$-indexed normalized extreme discrepancy `seqExtremeDiscrepancy` of the
shifted binary orbit $j \mapsto \{2^{j - 1} \alpha\}$ of Levin's normal number. -/
theorem exists_pos_frequently_seqExtremeDiscrepancy_levinNumber_ge :
    ∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
      c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
        NumberTheory.Discrepancy.seqExtremeDiscrepancy (d := 1)
          (fun j _ ↦ Int.fract ((2 : ℝ) ^ (j - 1) * levinNumber)) N := by
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_seqDiscrepancy_levinNumber_ge
  refine ⟨c, hc, (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun N ⟨hN, h1⟩ ↦ ?_⟩
  rwa [← seqDiscrepancy_shift_succ_eq_seqExtremeDiscrepancy
    (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) h1]

/-- Lower bound for the $1$-indexed normalized star discrepancy `seqStarDiscrepancy` of the shifted
binary orbit $j \mapsto \{2^{j - 1} \alpha\}$ of Levin's normal number. -/
theorem exists_pos_frequently_seqStarDiscrepancy_levinNumber_ge :
    ∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
      c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
        NumberTheory.Discrepancy.seqStarDiscrepancy (d := 1)
          (fun j _ ↦ Int.fract ((2 : ℝ) ^ (j - 1) * levinNumber)) N := by
  obtain ⟨c, hc, hfreq⟩ := exists_pos_frequently_seqDiscrepancy_levinNumber_ge
  refine ⟨c / 2, half_pos hc,
    (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono fun N ⟨hN, h1⟩ ↦ ?_⟩
  have hstar := seqDiscrepancy_le_two_mul_seqStarDiscrepancy
    (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) h1
  have hcomb := hN.trans hstar
  have hhalf :
      c / 2 * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) =
        (c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) / 2 := by ring
  linarith

/-- Exact order of discrepancy for Levin's normal number in base $2$: `levinNumber` is normal in
base $2$, its discrepancy satisfies $D_N(\{2^n \alpha\}) \le C (\log N)^2 / N$ for all $N \ge 2$,
and $D_N(\{2^n \alpha\}) \ge c (\log N)^2 / N$ for infinitely many $N$. -/
theorem exact_order_seqDiscrepancy_levinNumber :
    IsNormalBase2 levinNumber ∧
      (∃ C > 0, ∀ N : ℕ, 2 ≤ N →
        seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N ≤
          C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) ∧
      (∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
        c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
          seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N) :=
  ⟨isNormalBase2_levinNumber,
    exists_const_seqDiscrepancy_levinNumber_le,
    exists_pos_frequently_seqDiscrepancy_levinNumber_ge⟩

/-- Exact order of discrepancy for Levin's normal number in base $2$ using `Real.IsNormalInBase 2`:
`levinNumber` satisfies `Real.IsNormalInBase 2 levinNumber`, its discrepancy obeys
$D_N(\{2^n \alpha\}) \le C (\log N)^2 / N$ for all $N \ge 2$, and both its $0$-indexed discrepancy
and $1$-indexed normalized extreme discrepancy obey $\Omega((\log N)^2 / N)$ frequently. -/
theorem exact_order_levinNumber :
    Real.IsNormalInBase 2 levinNumber ∧
      (∃ C > 0, ∀ N : ℕ, 2 ≤ N →
        seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N ≤
          C * (Real.log (N : ℝ)) ^ 2 / (N : ℝ)) ∧
      (∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
        c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
          seqDiscrepancy (fun n ↦ Int.fract ((2 : ℝ) ^ n * levinNumber)) N) ∧
      (∃ c > 0, ∃ᶠ N : ℕ in Filter.atTop,
        c * (Real.log (N : ℝ)) ^ 2 / (N : ℝ) ≤
          NumberTheory.Discrepancy.seqExtremeDiscrepancy (d := 1)
            (fun j _ ↦ Int.fract ((2 : ℝ) ^ (j - 1) * levinNumber)) N) :=
  ⟨isNormalInBase_two_levinNumber,
    exists_const_seqDiscrepancy_levinNumber_le,
    exists_pos_frequently_seqDiscrepancy_levinNumber_ge,
    exists_pos_frequently_seqExtremeDiscrepancy_levinNumber_ge⟩

end Papers.arxiv_2205_01566
