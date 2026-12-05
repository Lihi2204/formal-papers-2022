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

public import Mathlib.Data.Matrix.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2210_12269.Defs
public import Papers.arxiv_2210_12269.FibonacciFamily

/-!
# Rational Generating Function for the `(n + 9, n, 2, 0)` Family

Proves Proposition 2 of Spahn and Zeilberger (`arXiv:2210.12269`): for the generalized Missionaries
and Cannibals family `(M, C, B, d) = (n + 9, n, 2, 0)`, the minimal crossing length is `4 * n + 15`
for every `n : ℕ`, the solution counts satisfy an exact `5 × 5` transfer-matrix formula for all
`n ≥ 4`, obey a 4th-order constant-coefficient linear recurrence, and have an explicit rational
generating function in `PowerSeries ℤ` and `PowerSeries ℚ`.

## Main declarations

- `Papers.arxiv_2210_12269.prop2Matrix`: `5 × 5` transfer matrix advancing 4 zero-slack crossings.
- `Papers.arxiv_2210_12269.prop2Start`: exact non-trapped count vector at crossing 16 (`n ≥ 4`).
- `Papers.arxiv_2210_12269.prop2End`: exact suffix weight vector from crossing `4 * n` to goal.
- `Papers.arxiv_2210_12269.prop2_minLength`: `mcMinLength (n + 9) n 2 0 = (4 * n + 15 : ℕ)`.
- `Papers.arxiv_2210_12269.prop2_recurrence`: 4th-order linear recurrence for `n ≥ 4`.
- `Papers.arxiv_2210_12269.prop2_generatingFunction_mul`: polynomial-times-series identity in
  `PowerSeries ℤ`.
- `Papers.arxiv_2210_12269.prop2_generatingFunction_rat`: rational generating function identity
  in `PowerSeries ℚ`.
-/

public section

namespace Papers.arxiv_2210_12269

/-! ### Transfer Matrix and Boundary Vectors -/

/-- The `5 × 5` transfer matrix advancing the 5 active exact-sum states
(`m - c ∈ {1, 3, 5, 7, 9}`) across 4 zero-slack crossings for `(n + 9, n, 2, 0)`. -/
def prop2Matrix : Matrix (Fin 5) (Fin 5) ℕ :=
  !![7, 8, 4, 1, 0;
     7, 10, 8, 4, 1;
     4, 8, 10, 8, 4;
     1, 4, 8, 9, 6;
     0, 1, 3, 4, 3]

/-- Exact count vector at crossing `16` on the 5 active states `m = n + 1 + j` (`j : Fin 5`),
independent of `n` for all `n ≥ 4`. -/
def prop2Start : Fin 5 → ℕ :=
  ![10324, 21918, 30860, 28208, 11520]

/-- Exact suffix weight vector giving the number of 15-step zero-slack walks from
`(5 + j, 4 - j, true)` to `(0, 0, false)`, independent of `n` for all `n ≥ 4`. -/
def prop2End : Fin 5 → ℕ :=
  ![11520, 16688, 14172, 7746, 2578]

private def matF : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 1, 0, 0, 0;
     1, 1, 1, 0, 0;
     0, 1, 1, 1, 0;
     0, 0, 1, 1, 1;
     0, 0, 0, 1, 1]

private def matBo2e : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 0, 0, 0, 0;
     1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1]

private def matBe2o : Matrix (Fin 5) (Fin 5) ℕ :=
  !![1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

private lemma prop2Matrix_eq_prod :
    prop2Matrix = matBe2o * matF * matBo2e * matF := by
  decide

/-! ### Zero-Slack Recurrences for `(n + 9, n, 2, 0)` -/

private lemma isLegalState_mcStart_prop2 (n : ℕ) :
    isLegalState (n + 9) n 0 (mcStart (n + 9) n) :=
  isLegalState_mcStart (n + 9) n 0 (fun _ _ ↦ by omega)

private lemma headcountDrop_two_eq (t : ℕ) :
    headcountDrop 2 t = if t % 2 = 0 then t / 2 else t / 2 + 2 := by
  by_cases h : t % 2 = 0
  · have ht : t = 2 * (t / 2) := by omega
    conv_lhs => rw [ht]
    rw [headcountDrop_even]
    simp [h]
  · have ht : t = 2 * (t / 2) + 1 := by omega
    conv_lhs => rw [ht]
    rw [headcountDrop_odd]
    simp [h]

private lemma headcountDrop_two_add_four_mul (n s : ℕ) :
    headcountDrop 2 (4 * n + s) = 2 * n + headcountDrop 2 s := by
  rw [headcountDrop_two_eq, headcountDrop_two_eq]
  have hmod : (4 * n + s) % 2 = s % 2 := by omega
  have hdiv : (4 * n + s) / 2 = 2 * n + s / 2 := by omega
  rw [hmod, hdiv]
  split_ifs <;> omega

private lemma exactCount_prop2_succ_even {n t m c : ℕ} (ht : t % 2 = 0)
    (hsum : m + c + headcountDrop 2 (t + 1) = 2 * n + 9) :
    exactCount (n + 9) n 2 0 (t + 1) m c =
      if isLegalBank (n + 9) n 0 m c then
        exactCount (n + 9) n 2 0 t m (c + 2) +
        exactCount (n + 9) n 2 0 t (m + 1) (c + 1) +
        exactCount (n + 9) n 2 0 t (m + 2) c
      else 0 := by
  rw [exactCount_succ_even (by omega) (isLegalState_mcStart_prop2 n) ht (by omega)]
  have h0 : isLegalBoat 2 0 0 2 := by rw [isLegalBoat_def]; omega
  have h1 : isLegalBoat 2 0 1 1 := by rw [isLegalBoat_def]; omega
  have h2 : isLegalBoat 2 0 2 0 := by rw [isLegalBoat_def]; omega
  simp [Finset.sum_range_succ, h0, h1, h2]

private lemma exactCount_prop2_succ_odd {n t m c : ℕ} (ht : t % 2 = 1)
    (hsum : m + c + headcountDrop 2 (t + 1) = 2 * n + 9) :
    exactCount (n + 9) n 2 0 (t + 1) m c =
      if isLegalBank (n + 9) n 0 m c then
        (if 1 ≤ m then exactCount (n + 9) n 2 0 t (m - 1) c else 0) +
        (if 1 ≤ c then exactCount (n + 9) n 2 0 t m (c - 1) else 0)
      else 0 :=
  exactCount_succ_odd (by omega) (isLegalState_mcStart_prop2 n) ht (by omega)

/-! ### Prefix Phase (Steps `0` to `16`) -/

private lemma getD_map_range (n : ℕ) (f : ℕ → ℕ) (i : ℕ) :
    ((List.range n).map f).getD i 0 = if i < n then f i else 0 := by
  by_cases h : i < n <;> simp [List.getD_eq_getElem?_getD, h]

/-- Computable `n`-independent prefix DP table for steps `t = 0..16`, indexed by
`dm = n + 9 - m ∈ {0, ..., 9}`. -/
private def prefixDPList : ℕ → List ℕ
  | 0 => (List.range 10).map fun dm ↦ if dm = 0 then 1 else 0
  | t + 1 =>
    let prev := prefixDPList t
    let d' := headcountDrop 2 (t + 1)
    (List.range 10).map fun dm ↦
      if dm ≤ d' ∧ (t < 6 ∨ 1 ≤ dm) ∧ (0 < dm → 0 < d' - dm → d' - dm ≤ dm) then
        if t % 2 = 0 then
          (if 2 ≤ d' - dm then prev.getD dm 0 else 0) +
          (if 1 ≤ dm ∧ 1 ≤ d' - dm then prev.getD (dm - 1) 0 else 0) +
          (if 2 ≤ dm then prev.getD (dm - 2) 0 else 0)
        else
          prev.getD (dm + 1) 0 + prev.getD dm 0
      else 0

private lemma prefixDPList_step16 :
    prefixDPList 16 = [0, 0, 0, 0, 11520, 28208, 30860, 21918, 10324, 0] := by
  decide

private lemma prefixDPList_zero_of_dc_gt_dm {t dm : ℕ} (ht : 7 ≤ t) (hdm : 1 ≤ dm)
    (hgt : dm < headcountDrop 2 t - dm) :
    (prefixDPList t).getD dm 0 = 0 := by
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [prefixDPList, getD_map_range]
  by_cases h1 : dm < 10
  · simp only [h1, ↓reduceIte]
    exact ite_eq_right_iff.mpr fun h2 ↦ absurd (h2.2.2 (by omega) (by omega)) (by omega)
  · simp [h1]

private lemma exactCount_eq_prefixDPList {n : ℕ} (hn : 4 ≤ n) :
    ∀ t ≤ 16, ∀ m c : ℕ, m ≤ n + 9 → c ≤ n → (t ≤ 6 ∨ m < n + 9) →
      m + c + headcountDrop 2 t = 2 * n + 9 →
      exactCount (n + 9) n 2 0 t m c = (prefixDPList t).getD (n + 9 - m) 0
  | 0, _, m, c, hm, hc, _, hsum => by
    simp only [headcountDrop_zero, add_zero] at hsum
    rw [exactCount_zero, prefixDPList, getD_map_range]
    have hmeq : m = n + 9 ∧ c = n ↔ n + 9 - m = 0 := by omega
    split_ifs <;> omega
  | t + 1, ht, m, c, hm, hc, htr, hsum => by
    have ih := exactCount_eq_prefixDPList hn t (by omega)
    set dm := n + 9 - m
    set dc := n - c
    have hd'_le : headcountDrop 2 (t + 1) ≤ 9 := by
      rw [headcountDrop_two_eq]
      split_ifs <;> omega
    have hsum_d : dm + dc = headcountDrop 2 (t + 1) := by omega
    have hdm_lt : dm < 10 := by omega
    have hdm_le : dm ≤ headcountDrop 2 (t + 1) := by omega
    have htr' : t < 6 ∨ 1 ≤ dm := by omega
    have hleg_iff : isLegalBank (n + 9) n 0 m c ↔
        (0 < dm → 0 < headcountDrop 2 (t + 1) - dm → headcountDrop 2 (t + 1) - dm ≤ dm) := by
      rw [isLegalBank_def]
      have : headcountDrop 2 (t + 1) - dm = dc := by omega
      rw [this]
      omega
    by_cases hteven : t % 2 = 0
    · rw [exactCount_prop2_succ_even hteven hsum, prefixDPList, getD_map_range]
      simp only [hdm_lt, ↓reduceIte, hdm_le, htr', true_and, hteven, ← hleg_iff]
      by_cases hleg : isLegalBank (n + 9) n 0 m c
      · simp only [hleg, ↓reduceIte]
        have hdrop : headcountDrop 2 (t + 1) = headcountDrop 2 t + 2 :=
          headcountDrop_succ_of_even hteven
        have hleg' := hleg_iff.mp hleg
        have hno_hit : ∀ e₁ : ℕ, e₁ ≤ 2 → e₁ ≤ dm → t ≤ 6 ∨ m + e₁ < n + 9 := by
          intro e₁ he1 hle
          by_cases ht6 : t ≤ 6
          · exact Or.inl ht6
          · right
            have hd'6 : 6 ≤ headcountDrop 2 (t + 1) := by
              rw [headcountDrop_two_eq]
              simp only [show (t + 1) % 2 ≠ 0 by omega, ↓reduceIte]
              omega
            have hdm1 : 1 ≤ dm := by omega
            have hdc_le : dc ≤ dm := by
              by_cases hdc0 : dc = 0
              · omega
              · have := hleg' (by omega) (by omega); omega
            omega
        have hterm0 : exactCount (n + 9) n 2 0 t m (c + 2) =
            if 2 ≤ headcountDrop 2 (t + 1) - dm then (prefixDPList t).getD dm 0 else 0 := by
          by_cases h2 : 2 ≤ headcountDrop 2 (t + 1) - dm
          · simp only [h2, ↓reduceIte]
            exact ih m (c + 2) hm (by omega) (hno_hit 0 (by omega) (by omega)) (by omega)
          · simp only [h2, ↓reduceIte]
            exact exactCount_eq_zero_of_not_le (by omega)
        have hterm1 : exactCount (n + 9) n 2 0 t (m + 1) (c + 1) =
            if 1 ≤ dm ∧ 1 ≤ headcountDrop 2 (t + 1) - dm then
              (prefixDPList t).getD (dm - 1) 0
            else 0 := by
          by_cases h1 : 1 ≤ dm ∧ 1 ≤ headcountDrop 2 (t + 1) - dm
          · simp only [eq_true h1, ↓reduceIte]
            have := ih (m + 1) (c + 1) (by omega) (by omega)
              (hno_hit 1 (by omega) h1.1) (by omega)
            rwa [show n + 9 - (m + 1) = dm - 1 by omega] at this
          · simp only [eq_false h1, ↓reduceIte]
            exact exactCount_eq_zero_of_not_le (by omega)
        have hterm2 : exactCount (n + 9) n 2 0 t (m + 2) c =
            if 2 ≤ dm then (prefixDPList t).getD (dm - 2) 0 else 0 := by
          by_cases h2 : 2 ≤ dm
          · simp only [h2, ↓reduceIte]
            have := ih (m + 2) c (by omega) hc (hno_hit 2 le_rfl h2) (by omega)
            rwa [show n + 9 - (m + 2) = dm - 2 by omega] at this
          · simp only [h2, ↓reduceIte]
            exact exactCount_eq_zero_of_not_le (by omega)
        rw [hterm0, hterm1, hterm2]
      · simp [hleg]
    · have htodd : t % 2 = 1 := by omega
      rw [exactCount_prop2_succ_odd htodd hsum, prefixDPList, getD_map_range]
      simp only [hdm_lt, ↓reduceIte, hdm_le, htr', true_and, hteven, ← hleg_iff]
      by_cases hleg : isLegalBank (n + 9) n 0 m c
      · simp only [hleg, ↓reduceIte]
        have hdrop : headcountDrop 2 (t + 1) + 1 = headcountDrop 2 t :=
          headcountDrop_succ_of_odd (by omega) htodd
        have hm1 : 1 ≤ m := by omega
        have hL : (if 1 ≤ m then exactCount (n + 9) n 2 0 t (m - 1) c else 0) =
            (prefixDPList t).getD (dm + 1) 0 := by
          simp only [hm1, ↓reduceIte]
          have := ih (m - 1) c (by omega) hc (Or.inr (by omega)) (by omega)
          rwa [show n + 9 - (m - 1) = dm + 1 by omega] at this
        have hR : (if 1 ≤ c then exactCount (n + 9) n 2 0 t m (c - 1) else 0) =
            (prefixDPList t).getD dm 0 := by
          by_cases hc1 : 1 ≤ c
          · simp only [hc1, ↓reduceIte]
            exact ih m (c - 1) hm (by omega) (by omega) (by omega)
          · simp only [hc1, ↓reduceIte]
            have hd'_le8 : headcountDrop 2 (t + 1) ≤ 8 := by
              rw [headcountDrop_two_eq]
              have hmod : (t + 1) % 2 = 0 := by omega
              simp only [hmod, ↓reduceIte]
              omega
            have hdc_ge4 : 4 ≤ dc := by omega
            have ht7 : 7 ≤ t := by
              by_contra hlt
              have hd'_le3 : headcountDrop 2 (t + 1) ≤ 3 := by
                rw [headcountDrop_two_eq]
                have hmod : (t + 1) % 2 = 0 := by omega
                simp only [hmod, ↓reduceIte]
                omega
              omega
            exact (prefixDPList_zero_of_dc_gt_dm ht7 (by omega) (by omega)).symm
        rw [hL, hR]
      · simp [hleg]

private lemma prop2_step16 {n m c : ℕ} (hn : 4 ≤ n) (hm : m < n + 9)
    (hsum : m + c = 2 * n + 1) :
    exactCount (n + 9) n 2 0 16 m c =
      if h : n + 1 ≤ m ∧ m ≤ n + 5 then
        prop2Start ⟨m - (n + 1), by omega⟩
      else 0 := by
  by_cases hc : c ≤ n
  · rw [exactCount_eq_prefixDPList hn 16 le_rfl m c (by omega) hc (Or.inr hm)
      (by rw [headcountDrop_even 2 8]; omega), prefixDPList_step16]
    by_cases h : n + 1 ≤ m ∧ m ≤ n + 5
    · simp only [eq_true h, ↓reduceDIte]
      have hdm : n + 9 - m = 8 - (m - (n + 1)) := by omega
      have hj : m - (n + 1) < 5 := by omega
      rcases (show m - (n + 1) = 0 ∨ m - (n + 1) = 1 ∨ m - (n + 1) = 2 ∨
          m - (n + 1) = 3 ∨ m - (n + 1) = 4 by omega) with hj | hj | hj | hj | hj <;>
        simp [hdm, hj, prop2Start]
    · simp only [eq_false h, ↓reduceDIte]
      have hdm : n + 9 - m < 4 ∨ 9 ≤ n + 9 - m := by omega
      rcases hdm with hlt | hge
      · rcases (show n + 9 - m = 0 ∨ n + 9 - m = 1 ∨ n + 9 - m = 2 ∨ n + 9 - m = 3 by omega)
          with h0 | h0 | h0 | h0 <;> simp [h0]
      · rcases (show n + 9 - m = 9 ∨ 10 ≤ n + 9 - m by omega) with h9 | h10
        · simp [h9]
        · have hlen : [0, 0, 0, 0, 11520, 28208, 30860, 21918, 10324, 0].length ≤ n + 9 - m := by
            simp; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen]; rfl
  · rw [exactCount_eq_zero_of_not_le (by omega)]
    split_ifs with h
    · omega
    · rfl

/-! ### Middle Phase (Steps `4 * k` to `4 * (k + 1)` for `4 ≤ k < n`) -/

private lemma mulVec_matF_apply (v : Fin 5 → ℕ) (i : Fin 5) :
    (matF.mulVec v) i =
      (if 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) +
      v i +
      (if h : i.val + 1 < 5 then v ⟨i.val + 1, h⟩ else 0) := by
  fin_cases i <;> simp [matF, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma mulVec_matBo2e_apply (v : Fin 5 → ℕ) (i : Fin 5) :
    (matBo2e.mulVec v) i =
      (if 1 ≤ i.val then v ⟨i.val - 1, by omega⟩ else 0) + v i := by
  fin_cases i <;> simp [matBo2e, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma mulVec_matBe2o_apply (v : Fin 5 → ℕ) (i : Fin 5) :
    (matBe2o.mulVec v) i =
      v i + (if h : i.val + 1 < 5 then v ⟨i.val + 1, h⟩ else 0) := by
  fin_cases i <;> simp [matBe2o, Matrix.mulVec, dotProduct, Fin.sum_univ_five]

private lemma prop2_middle_four_steps {n k : ℕ} (hk4 : 4 ≤ k) (hkn : k < n) (v : Fin 5 → ℕ)
    (hv : ∀ m c : ℕ, m < n + 9 → m + c = 2 * n + 9 - 2 * k →
      exactCount (n + 9) n 2 0 (4 * k) m c =
        if h : n + 5 - k ≤ m ∧ m ≤ n + 9 - k then v ⟨m - (n + 5 - k), by omega⟩ else 0) :
    ∀ m c : ℕ, m < n + 9 → m + c = 2 * n + 9 - 2 * (k + 1) →
      exactCount (n + 9) n 2 0 (4 * (k + 1)) m c =
        if h : n + 5 - (k + 1) ≤ m ∧ m ≤ n + 9 - (k + 1) then
          (prop2Matrix.mulVec v) ⟨m - (n + 5 - (k + 1)), by omega⟩
        else 0 := by
  have hstep1 : ∀ m c : ℕ, m < n + 9 → m + c = 2 * n + 7 - 2 * k →
      exactCount (n + 9) n 2 0 (4 * k + 1) m c =
        if h : n + 4 - k ≤ m ∧ m ≤ n + 8 - k then
          (matF.mulVec v) ⟨m - (n + 4 - k), by omega⟩
        else 0 := by
    intro m c hm hsum
    rw [exactCount_prop2_succ_even (t := 4 * k) (by omega)
      (by rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, headcountDrop_odd]; omega)]
    by_cases h : n + 4 - k ≤ m ∧ m ≤ n + 8 - k
    · have hleg : isLegalBank (n + 9) n 0 m c := by rw [isLegalBank_def]; omega
      simp only [eq_true h, ↓reduceDIte, hleg, ↓reduceIte]
      rw [hv m (c + 2) hm (by omega), hv (m + 1) (c + 1) (by omega) (by omega),
        hv (m + 2) c (by omega) (by omega), mulVec_matF_apply]
      dsimp only
      congr 1
      · congr 1
        · split_ifs with h1 h2 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
        · split_ifs with h1 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
      · split_ifs with h1 h2 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
    · simp only [eq_false h, ↓reduceDIte]
      by_cases hleg : isLegalBank (n + 9) n 0 m c
      · simp only [hleg, ↓reduceIte]
        have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
        have hm0 : m = 0 := by omega
        rw [hv m (c + 2) (by omega) (by omega), hv (m + 1) (c + 1) (by omega) (by omega),
          hv (m + 2) c (by omega) (by omega)]
        split_ifs <;> omega
      · simp [hleg]
  have hstep2 : ∀ m c : ℕ, m < n + 9 → m + c = 2 * n + 8 - 2 * k →
      exactCount (n + 9) n 2 0 (4 * k + 2) m c =
        if h : n + 4 - k ≤ m ∧ m ≤ n + 8 - k then
          (matBo2e.mulVec (matF.mulVec v)) ⟨m - (n + 4 - k), by omega⟩
        else 0 := by
    intro m c hm hsum
    rw [exactCount_prop2_succ_odd (t := 4 * k + 1) (by omega)
      (by rw [show 4 * k + 1 + 1 = 2 * (2 * k + 1) by omega, headcountDrop_even]; omega)]
    by_cases h : n + 4 - k ≤ m ∧ m ≤ n + 8 - k
    · have hleg : isLegalBank (n + 9) n 0 m c := by rw [isLegalBank_def]; omega
      have hm1 : 1 ≤ m := by omega
      have hc1 : 1 ≤ c := by omega
      simp only [eq_true h, ↓reduceDIte, hleg, hm1, hc1, ↓reduceIte]
      rw [hstep1 (m - 1) c (by omega) (by omega), hstep1 m (c - 1) hm (by omega),
        mulVec_matBo2e_apply]
      dsimp only
      congr 1
      · split_ifs with h1 h2 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
      · simp only [eq_true h, ↓reduceDIte]
    · simp only [eq_false h, ↓reduceDIte]
      by_cases hleg : isLegalBank (n + 9) n 0 m c
      · simp only [hleg, ↓reduceIte]
        have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
        have hm0 : m = 0 := by omega
        subst hm0
        simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_add]
        split_ifs with hc1
        · rw [hstep1 0 (c - 1) (by omega) (by omega)]
          split_ifs; omega
        · rfl
      · simp [hleg]
  have hstep3 : ∀ m c : ℕ, m < n + 9 → m + c = 2 * n + 6 - 2 * k →
      exactCount (n + 9) n 2 0 (4 * k + 3) m c =
        if h : n + 3 - k ≤ m ∧ m ≤ n + 7 - k then
          (matF.mulVec (matBo2e.mulVec (matF.mulVec v))) ⟨m - (n + 3 - k), by omega⟩
        else 0 := by
    intro m c hm hsum
    rw [exactCount_prop2_succ_even (t := 4 * k + 2) (by omega)
      (by rw [show 4 * k + 2 + 1 = 2 * (2 * k + 1) + 1 by omega, headcountDrop_odd]; omega)]
    by_cases h : n + 3 - k ≤ m ∧ m ≤ n + 7 - k
    · have hleg : isLegalBank (n + 9) n 0 m c := by rw [isLegalBank_def]; omega
      simp only [eq_true h, ↓reduceDIte, hleg, ↓reduceIte]
      rw [hstep2 m (c + 2) hm (by omega), hstep2 (m + 1) (c + 1) (by omega) (by omega),
        hstep2 (m + 2) c (by omega) (by omega), mulVec_matF_apply]
      dsimp only
      congr 1
      · congr 1
        · split_ifs with h1 h2 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
        · split_ifs with h1 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
      · split_ifs with h1 h2 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
    · simp only [eq_false h, ↓reduceDIte]
      by_cases hleg : isLegalBank (n + 9) n 0 m c
      · simp only [hleg, ↓reduceIte]
        have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
        have hm0 : m = 0 := by omega
        rw [hstep2 m (c + 2) (by omega) (by omega), hstep2 (m + 1) (c + 1) (by omega) (by omega),
          hstep2 (m + 2) c (by omega) (by omega)]
        split_ifs <;> omega
      · simp [hleg]
  intro m c hm hsum
  have h4 : 4 * (k + 1) = (4 * k + 3) + 1 := by omega
  rw [h4, exactCount_prop2_succ_odd (t := 4 * k + 3) (by omega)
    (by rw [show 4 * k + 3 + 1 = 2 * (2 * k + 2) by omega, headcountDrop_even]; omega)]
  have hmat : prop2Matrix.mulVec v =
      matBe2o.mulVec (matF.mulVec (matBo2e.mulVec (matF.mulVec v))) := by
    rw [prop2Matrix_eq_prod]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  by_cases h : n + 5 - (k + 1) ≤ m ∧ m ≤ n + 9 - (k + 1)
  · have hleg : isLegalBank (n + 9) n 0 m c := by rw [isLegalBank_def]; omega
    have hm1 : 1 ≤ m := by omega
    simp only [eq_true h, ↓reduceDIte, hleg, hm1, ↓reduceIte, hmat]
    rw [hstep3 (m - 1) c (by omega) (by omega), mulVec_matBe2o_apply]
    dsimp only
    congr 1
    · split_ifs with h1 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
    · by_cases hc1 : 1 ≤ c
      · simp only [hc1, ↓reduceIte, hstep3 m (c - 1) hm (by omega)]
        split_ifs with h1 h2 <;> first | omega | (congr 1; apply Fin.ext; dsimp only; omega)
      · simp only [hc1, ↓reduceIte]
        split_ifs with h2 <;> omega
  · simp only [eq_false h, ↓reduceDIte]
    by_cases hleg : isLegalBank (n + 9) n 0 m c
    · simp only [hleg, ↓reduceIte]
      have hleg' := (isLegalBank_def _ _ _ _ _).mp hleg
      have hm0 : m = 0 := by omega
      subst hm0
      simp only [Nat.not_le.mpr Nat.zero_lt_one, ↓reduceIte, zero_add]
      split_ifs with hc1
      · rw [hstep3 0 (c - 1) (by omega) (by omega)]
        split_ifs <;> omega
      · rfl
    · simp [hleg]

private lemma prop2_step_four_mul {n : ℕ} (hn : 4 ≤ n) :
    ∀ k, 4 ≤ k → k ≤ n →
      ∀ m c : ℕ, m < n + 9 → m + c = 2 * n + 9 - 2 * k →
        exactCount (n + 9) n 2 0 (4 * k) m c =
          if h : n + 5 - k ≤ m ∧ m ≤ n + 9 - k then
            ((prop2Matrix ^ (k - 4)).mulVec prop2Start) ⟨m - (n + 5 - k), by omega⟩
          else 0 := by
  intro k hk4 hkn
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk : k + 1 = 4
    · obtain rfl : k = 3 := by omega
      intro m c hm hsum
      simpa only [show n + 5 - 4 = n + 1 by omega, show n + 9 - 4 = n + 5 by omega,
        Nat.sub_self, pow_zero, Matrix.one_mulVec] using
        prop2_step16 (m := m) (c := c) hn hm (by omega)
    · have ih' := ih (by omega) (by omega)
      intro m c hm hsum
      have hstep := prop2_middle_four_steps (n := n) (k := k) (by omega) (by omega)
        ((prop2Matrix ^ (k - 4)).mulVec prop2Start) ih' m c hm hsum
      have hpow : prop2Matrix ^ (k + 1 - 4) = prop2Matrix * prop2Matrix ^ (k - 4) := by
        rw [show k + 1 - 4 = (k - 4) + 1 by omega, pow_succ']
      simpa only [hpow, Matrix.mulVec_mulVec] using hstep

/-! ### Suffix Phase (Steps `4 * n` to `4 * n + 15`) -/

/-- Computable `n`-independent suffix DP table for basis state `j ∈ {0, ..., 4}` over the final
`15` crossings from `S = 9` down to `S = 0`. -/
private def suffixDPList (j : ℕ) : ℕ → List ℕ
  | 0 => (List.range 10).map fun m ↦ if m = 5 + j then 1 else 0
  | s + 1 =>
    let prev := suffixDPList j s
    let S' := 9 - headcountDrop 2 (s + 1)
    (List.range 10).map fun m ↦
      if m ≤ S' ∧ (0 < m → 0 < S' - m → S' - m ≤ m) then
        if s % 2 = 0 then
          prev.getD m 0 + prev.getD (m + 1) 0 + prev.getD (m + 2) 0
        else
          (if 1 ≤ m then prev.getD (m - 1) 0 else 0) +
          (if 1 ≤ S' - m then prev.getD m 0 else 0)
      else 0

private lemma suffixDPList_zero_of_c_gt_4 :
    ∀ j ∈ List.range 5, ∀ s ∈ List.range 16, ∀ m ∈ List.range 10,
      4 < 9 - headcountDrop 2 s - m → (suffixDPList j s).getD m 0 = 0 := by
  decide

private lemma suffixDPList_end :
    ∀ j : Fin 5, (suffixDPList j.val 15).getD 0 0 = prop2End j := by
  decide

private lemma prop2_suffix_eq {n : ℕ} (hn : 4 ≤ n) :
    ∀ s ≤ 15, ∀ m c : ℕ, m + c = 9 - headcountDrop 2 s →
      exactCount (n + 9) n 2 0 (4 * n + s) m c =
        ∑ j : Fin 5,
          (suffixDPList j.val s).getD m 0 * ((prop2Matrix ^ (n - 4)).mulVec prop2Start) j
  | 0, _, m, c, hsum => by
    simp only [headcountDrop_zero, Nat.sub_zero] at hsum
    have h4n := prop2_step_four_mul hn n hn le_rfl m c (by omega) (by omega)
    have hsub1 : n + 5 - n = 5 := by omega
    have hsub2 : n + 9 - n = 9 := by omega
    simp only [hsub1, hsub2] at h4n
    rw [add_zero, h4n]
    simp only [suffixDPList, getD_map_range, show m < 10 by omega, ↓reduceIte]
    by_cases h : 5 ≤ m ∧ m ≤ 9
    · simp only [eq_true h, ↓reduceDIte]
      rw [Finset.sum_eq_single (⟨m - 5, by omega⟩ : Fin 5)]
      · simp only [eq_true (show m = 5 + (⟨m - 5, by omega⟩ : Fin 5).val by dsimp only; omega),
          ↓reduceIte, one_mul]
      · intro j _ hjne
        have hne : m ≠ 5 + j.val := fun heq ↦ hjne (Fin.ext (by dsimp only; omega))
        simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · simp only [eq_false h, ↓reduceDIte]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m ≠ 5 + j.val := by omega
      simp [hne]
  | s + 1, hs, m, c, hsum => by
    have ih := prop2_suffix_eq hn s (by omega)
    set v := (prop2Matrix ^ (n - 4)).mulVec prop2Start
    have hd_le : headcountDrop 2 (s + 1) ≤ 9 := by
      rw [headcountDrop_two_eq]
      split_ifs <;> omega
    have hm_lt10 : m < 10 := by omega
    have hsum_full : m + c + headcountDrop 2 (4 * n + (s + 1)) = 2 * n + 9 := by
      rw [headcountDrop_two_add_four_mul]; omega
    have hc_eq : 9 - headcountDrop 2 (s + 1) - m = c := by omega
    by_cases hcn : c ≤ n
    · have hleg_iff : isLegalBank (n + 9) n 0 m c ↔ (0 < m → 0 < c → c ≤ m) := by
        rw [isLegalBank_def]; omega
      by_cases hsev : s % 2 = 0
      · have hpar : (4 * n + s) % 2 = 0 := by omega
        have hdrop : headcountDrop 2 (s + 1) = headcountDrop 2 s + 2 :=
          headcountDrop_succ_of_even hsev
        rw [show 4 * n + (s + 1) = (4 * n + s) + 1 by omega,
          exactCount_prop2_succ_even hpar (by omega)]
        by_cases hleg : isLegalBank (n + 9) n 0 m c
        · simp only [hleg, ↓reduceIte]
          rw [ih m (c + 2) (by omega), ih (m + 1) (c + 1) (by omega), ih (m + 2) c (by omega),
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [suffixDPList, getD_map_range]
          simp only [hm_lt10, ↓reduceIte, show m ≤ 9 - headcountDrop 2 (s + 1) by omega,
            hc_eq, ← hleg_iff, hleg, true_and, hsev]
          ring
        · simp only [hleg, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [suffixDPList, getD_map_range]
          simp only [hm_lt10, ↓reduceIte, show m ≤ 9 - headcountDrop 2 (s + 1) by omega,
            hc_eq, ← hleg_iff, hleg, and_false, ↓reduceIte, zero_mul]
      · have hsodd : s % 2 = 1 := by omega
        have hpar : (4 * n + s) % 2 = 1 := by omega
        have hdrop : headcountDrop 2 (s + 1) + 1 = headcountDrop 2 s :=
          headcountDrop_succ_of_odd (by omega) hsodd
        rw [show 4 * n + (s + 1) = (4 * n + s) + 1 by omega,
          exactCount_prop2_succ_odd hpar (by omega)]
        by_cases hleg : isLegalBank (n + 9) n 0 m c
        · simp only [hleg, ↓reduceIte]
          have hL : (if 1 ≤ m then exactCount (n + 9) n 2 0 (4 * n + s) (m - 1) c else 0) =
              ∑ j : Fin 5, (if 1 ≤ m then (suffixDPList j.val s).getD (m - 1) 0 else 0) * v j := by
            by_cases hm1 : 1 ≤ m
            · simp only [hm1, ↓reduceIte]; exact ih (m - 1) c (by omega)
            · simp [hm1]
          have hR : (if 1 ≤ c then exactCount (n + 9) n 2 0 (4 * n + s) m (c - 1) else 0) =
              ∑ j : Fin 5, (if 1 ≤ c then (suffixDPList j.val s).getD m 0 else 0) * v j := by
            by_cases hc1 : 1 ≤ c
            · simp only [hc1, ↓reduceIte]; exact ih m (c - 1) (by omega)
            · simp [hc1]
          rw [hL, hR, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [suffixDPList, getD_map_range]
          simp only [hm_lt10, ↓reduceIte, show m ≤ 9 - headcountDrop 2 (s + 1) by omega,
            hc_eq, ← hleg_iff, hleg, true_and, hsev]
          ring
        · simp only [hleg, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [suffixDPList, getD_map_range]
          simp only [hm_lt10, ↓reduceIte, show m ≤ 9 - headcountDrop 2 (s + 1) by omega,
            hc_eq, ← hleg_iff, hleg, and_false, ↓reduceIte, zero_mul]
    · rw [exactCount_eq_zero_of_not_le (by omega)]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have h0 := suffixDPList_zero_of_c_gt_4 j.val (List.mem_range.mpr j.isLt) (s + 1)
        (List.mem_range.mpr (by omega)) m (List.mem_range.mpr hm_lt10) (by omega)
      rw [h0, zero_mul]

/-- Exact transfer-matrix formula for the number of `(4 * n + 15)`-step walks for `n ≥ 4`. -/
theorem prop2_walkCount_eq_matrix {n : ℕ} (hn : 4 ≤ n) :
    mcWalkCount (n + 9) n 2 0 (4 * n + 15) =
      prop2End ⬝ᵥ (prop2Matrix ^ (n - 4)).mulVec prop2Start := by
  rw [← exactCount_goal (by omega : (4 * n + 15) % 2 = 1)]
  rw [prop2_suffix_eq hn 15 le_rfl 0 0 (by rw [headcountDrop_odd 2 7])]
  simp only [dotProduct, suffixDPList_end]

/-! ### Minimal Length, Small Cases, and Cayley–Hamilton Recurrence -/

private lemma prop2_walkCount_0 : mcWalkCount 9 0 2 0 15 = 1 := by
  rw [mcWalkCount_eq_exactDPList_zeroSlack (k := 7) (by omega)
    (isLegalState_mcStart_prop2 0) (by omega)]
  decide

private lemma prop2_walkCount_1 : mcWalkCount 10 1 2 0 19 = 6765 := by
  rw [mcWalkCount_eq_exactDPList_zeroSlack (k := 9) (by omega)
    (isLegalState_mcStart_prop2 1) (by omega)]
  decide

private lemma prop2_walkCount_2 : mcWalkCount 11 2 2 0 23 = 1000240 := by
  rw [mcWalkCount_eq_exactDPList_zeroSlack (k := 11) (by omega)
    (isLegalState_mcStart_prop2 2) (by omega)]
  decide

private lemma prop2_walkCount_3 : mcWalkCount 12 3 2 0 27 = 39397000 := by
  rw [mcWalkCount_eq_exactDPList_zeroSlack (k := 13) (by omega)
    (isLegalState_mcStart_prop2 3) (by omega)]
  decide

private lemma prop2_matrix_vec_pos (m : ℕ) :
    0 < ((prop2Matrix ^ m).mulVec prop2Start) 0 := by
  induction m with
  | zero => simp [prop2Start]
  | succ m ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hge : prop2Matrix 0 0 * ((prop2Matrix ^ m).mulVec prop2Start) 0 ≤
        (prop2Matrix.mulVec ((prop2Matrix ^ m).mulVec prop2Start)) 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five]
      omega
    have hT00 : prop2Matrix 0 0 = 7 := by decide
    rw [hT00] at hge
    omega

/-- The minimal crossing length for `(M, C, B, d) = (n + 9, n, 2, 0)` is `4 * n + 15` for all
`n : ℕ`. -/
theorem prop2_minLength (n : ℕ) :
    mcMinLength (n + 9) n 2 0 = (4 * n + 15 : ℕ) := by
  rw [mcMinLength_eq_coe_iff]
  refine ⟨?_, fun j hj ↦
    mcWalkCount_eq_zero_of_lt_zeroSlack (k := 2 * n + 7) (by omega) (by omega) (by omega)⟩
  match n with
  | 0 => rw [prop2_walkCount_0]; omega
  | 1 => rw [prop2_walkCount_1]; omega
  | 2 => rw [prop2_walkCount_2]; omega
  | 3 => rw [prop2_walkCount_3]; omega
  | n + 4 =>
    rw [prop2_walkCount_eq_matrix (by omega)]
    have hpos := prop2_matrix_vec_pos (n + 4 - 4)
    have hge : prop2End 0 * ((prop2Matrix ^ (n + 4 - 4)).mulVec prop2Start) 0 ≤
        prop2End ⬝ᵥ (prop2Matrix ^ (n + 4 - 4)).mulVec prop2Start := by
      simp only [dotProduct, Fin.sum_univ_five]
      omega
    have he0 : prop2End 0 = 11520 := by decide
    rw [he0] at hge
    omega

private lemma prop2_solutionCount_eq_matrix {n : ℕ} (hn : 4 ≤ n) :
    mcSolutionCount (n + 9) n 2 0 =
      prop2End ⬝ᵥ (prop2Matrix ^ (n - 4)).mulVec prop2Start := by
  rw [mcSolutionCount_eq_of_minLength (n + 9) n 2 0 (4 * n + 15) (prop2_minLength n)]
  exact prop2_walkCount_eq_matrix hn

private def prop2MatrixZ : Matrix (Fin 5) (Fin 5) ℤ :=
  prop2Matrix.map Int.ofNat

private def prop2StartZ : Fin 5 → ℤ :=
  fun i ↦ (prop2Start i : ℤ)

private def prop2EndZ : Fin 5 → ℤ :=
  fun i ↦ (prop2End i : ℤ)

private def prop2CharPolyZ : Matrix (Fin 5) (Fin 5) ℤ :=
  prop2MatrixZ ^ 4 - 39 • prop2MatrixZ ^ 3 + 337 • prop2MatrixZ ^ 2 -
    384 • prop2MatrixZ + 4 • (1 : Matrix (Fin 5) (Fin 5) ℤ)

private lemma prop2CharPolyZ_mul_T : prop2CharPolyZ * prop2MatrixZ = 0 := by
  decide

private lemma prop2CharPolyZ_mulVec_start : prop2CharPolyZ.mulVec prop2StartZ = 0 := by
  decide

private lemma prop2Matrix_pow_map_int (m : ℕ) :
    (prop2Matrix ^ m).map Int.ofNat = prop2MatrixZ ^ m := by
  induction m with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext i j
    simp [Matrix.mul_apply, prop2MatrixZ]

private lemma prop2_solutionCount_int_eq_matrix {n : ℕ} (hn : 4 ≤ n) :
    (mcSolutionCount (n + 9) n 2 0 : ℤ) =
      prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (n - 4)).mulVec prop2StartZ := by
  rw [prop2_solutionCount_eq_matrix hn, ← prop2Matrix_pow_map_int (n - 4)]
  simp [dotProduct, Matrix.mulVec, prop2EndZ, prop2StartZ]

/-- Fourth-order constant-coefficient linear recurrence for the `(n + 9, n, 2, 0)` solution counts
for all `n ≥ 4`. -/
theorem prop2_recurrence (n : ℕ) (hn : 4 ≤ n) :
    (mcSolutionCount (n + 13) (n + 4) 2 0 : ℤ) -
      39 * mcSolutionCount (n + 12) (n + 3) 2 0 +
      337 * mcSolutionCount (n + 11) (n + 2) 2 0 -
      384 * mcSolutionCount (n + 10) (n + 1) 2 0 +
      4 * mcSolutionCount (n + 9) n 2 0 = 0 := by
  set m := n - 4
  have h0 : (mcSolutionCount (n + 9) n 2 0 : ℤ) =
      prop2EndZ ⬝ᵥ (prop2MatrixZ ^ m).mulVec prop2StartZ :=
    prop2_solutionCount_int_eq_matrix hn
  have h1 : (mcSolutionCount (n + 10) (n + 1) 2 0 : ℤ) =
      prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 1)).mulVec prop2StartZ := by
    simpa only [show n + 1 + 9 = n + 10 by omega, show n + 1 - 4 = m + 1 by omega] using
      prop2_solutionCount_int_eq_matrix (n := n + 1) (by omega)
  have h2 : (mcSolutionCount (n + 11) (n + 2) 2 0 : ℤ) =
      prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 2)).mulVec prop2StartZ := by
    simpa only [show n + 2 + 9 = n + 11 by omega, show n + 2 - 4 = m + 2 by omega] using
      prop2_solutionCount_int_eq_matrix (n := n + 2) (by omega)
  have h3 : (mcSolutionCount (n + 12) (n + 3) 2 0 : ℤ) =
      prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 3)).mulVec prop2StartZ := by
    simpa only [show n + 3 + 9 = n + 12 by omega, show n + 3 - 4 = m + 3 by omega] using
      prop2_solutionCount_int_eq_matrix (n := n + 3) (by omega)
  have h4 : (mcSolutionCount (n + 13) (n + 4) 2 0 : ℤ) =
      prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 4)).mulVec prop2StartZ := by
    simpa only [show n + 4 + 9 = n + 13 by omega, show n + 4 - 4 = m + 4 by omega] using
      prop2_solutionCount_int_eq_matrix (n := n + 4) (by omega)
  have hann : (prop2CharPolyZ * prop2MatrixZ ^ m).mulVec prop2StartZ = 0 := by
    cases m with
    | zero => simpa only [pow_zero, mul_one] using prop2CharPolyZ_mulVec_start
    | succ m' =>
      rw [pow_succ', ← mul_assoc, prop2CharPolyZ_mul_T, zero_mul, Matrix.zero_mulVec]
  have hcomb :
      prop2EndZ ⬝ᵥ (prop2CharPolyZ * prop2MatrixZ ^ m).mulVec prop2StartZ =
        prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 4)).mulVec prop2StartZ -
        39 * (prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 3)).mulVec prop2StartZ) +
        337 * (prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 2)).mulVec prop2StartZ) -
        384 * (prop2EndZ ⬝ᵥ (prop2MatrixZ ^ (m + 1)).mulVec prop2StartZ) +
        4 * (prop2EndZ ⬝ᵥ (prop2MatrixZ ^ m).mulVec prop2StartZ) := by
    have hmat : prop2CharPolyZ * prop2MatrixZ ^ m =
        prop2MatrixZ ^ (m + 4) - 39 • prop2MatrixZ ^ (m + 3) +
        337 • prop2MatrixZ ^ (m + 2) - 384 • prop2MatrixZ ^ (m + 1) +
        4 • prop2MatrixZ ^ m := by
      simp only [prop2CharPolyZ, add_mul, sub_mul, smul_mul_assoc, one_mul, ← pow_add,
        ← pow_succ', add_comm]
    rw [hmat]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_smul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
  rw [h0, h1, h2, h3, h4, ← hcomb, hann, dotProduct_zero]

/-! ### Generating Function Identities (Proposition 2) -/

private lemma prop2_val_0 : (mcSolutionCount 9 0 2 0 : ℤ) = 1 := by
  rw [mcSolutionCount_eq_of_minLength 9 0 2 0 15 (prop2_minLength 0), prop2_walkCount_0]; rfl

private lemma prop2_val_1 : (mcSolutionCount 10 1 2 0 : ℤ) = 6765 := by
  rw [mcSolutionCount_eq_of_minLength 10 1 2 0 19 (prop2_minLength 1), prop2_walkCount_1]; rfl

private lemma prop2_val_2 : (mcSolutionCount 11 2 2 0 : ℤ) = 1000240 := by
  rw [mcSolutionCount_eq_of_minLength 11 2 2 0 23 (prop2_minLength 2), prop2_walkCount_2]; rfl

private lemma prop2_val_3 : (mcSolutionCount 12 3 2 0 : ℤ) = 39397000 := by
  rw [mcSolutionCount_eq_of_minLength 12 3 2 0 27 (prop2_minLength 3), prop2_walkCount_3]; rfl

private lemma prop2_val_4 : (mcSolutionCount 13 4 2 0 : ℤ) = 1170245712 := by
  rw [prop2_solutionCount_int_eq_matrix (n := 4) le_rfl]; decide

private lemma prop2_val_5 : (mcSolutionCount 14 5 2 0 : ℤ) = 32801594236 := by
  rw [prop2_solutionCount_int_eq_matrix (n := 5) (by omega)]; decide

private lemma prop2_val_6 : (mcSolutionCount 15 6 2 0 : ℤ) = 900077096916 := by
  rw [prop2_solutionCount_int_eq_matrix (n := 6) (by omega)]; decide

private lemma prop2_val_7 : (mcSolutionCount 16 7 2 0 : ℤ) = 24498084513376 := by
  rw [prop2_solutionCount_int_eq_matrix (n := 7) (by omega)]; decide

private lemma coeff_int_mul_X_pow (c : ℤ) (d k : ℕ) :
    PowerSeries.coeff k ((c : PowerSeries ℤ) * PowerSeries.X ^ d) = if k = d then c else 0 := by
  rw [mul_comm, PowerSeries.coeff_mul_intCast, PowerSeries.coeff_X_pow, Int.cast_id]
  split_ifs <;> ring

private lemma coeff_int_mul_series_X_pow (c : ℤ) (A : PowerSeries ℤ) (d k : ℕ) :
    PowerSeries.coeff k ((c : PowerSeries ℤ) * (A * PowerSeries.X ^ d)) =
      c * (if d ≤ k then PowerSeries.coeff (k - d) A else 0) := by
  rw [mul_comm (c : PowerSeries ℤ), PowerSeries.coeff_mul_intCast, PowerSeries.coeff_mul_X_pow',
    Int.cast_id]
  ring

/-- Proposition 2 (integral power-series form): multiplying the generating function of
`mcSolutionCount (n + 9) n 2 0` by `4 X^4 - 384 X^3 + 337 X^2 - 39 X + 1` yields the explicit
degree-7 numerator polynomial in `PowerSeries ℤ`. -/
theorem prop2_generatingFunction_mul :
    (4 * (PowerSeries.X : PowerSeries ℤ) ^ 4 - 384 * PowerSeries.X ^ 3 +
        337 * PowerSeries.X ^ 2 - 39 * PowerSeries.X + 1) *
      PowerSeries.mk (fun n ↦ (mcSolutionCount (n + 9) n 2 0 : ℤ)) =
      -(1774224 * PowerSeries.X ^ 7 - 63279616 * PowerSeries.X ^ 6 -
        54735368 * PowerSeries.X ^ 5 + 31754164 * PowerSeries.X ^ 4 -
        2667061 * PowerSeries.X ^ 3 - 736742 * PowerSeries.X ^ 2 -
        6726 * PowerSeries.X - 1) := by
  set A : PowerSeries ℤ := PowerSeries.mk (fun n ↦ (mcSolutionCount (n + 9) n 2 0 : ℤ))
  have hlhs :
      (4 * (PowerSeries.X : PowerSeries ℤ) ^ 4 - 384 * PowerSeries.X ^ 3 +
          337 * PowerSeries.X ^ 2 - 39 * PowerSeries.X + 1) * A =
        (4 : PowerSeries ℤ) * (A * PowerSeries.X ^ 4) -
        (384 : PowerSeries ℤ) * (A * PowerSeries.X ^ 3) +
        (337 : PowerSeries ℤ) * (A * PowerSeries.X ^ 2) -
        (39 : PowerSeries ℤ) * (A * PowerSeries.X ^ 1) + A := by
    ring
  have hrhs :
      -(1774224 * (PowerSeries.X : PowerSeries ℤ) ^ 7 - 63279616 * PowerSeries.X ^ 6 -
        54735368 * PowerSeries.X ^ 5 + 31754164 * PowerSeries.X ^ 4 -
        2667061 * PowerSeries.X ^ 3 - 736742 * PowerSeries.X ^ 2 -
        6726 * PowerSeries.X - 1) =
        ((-1774224 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 7 +
        ((63279616 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 6 +
        ((54735368 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 5 +
        ((-31754164 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 4 +
        ((2667061 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 3 +
        ((736742 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 2 +
        ((6726 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 1 +
        ((1 : ℤ) : PowerSeries ℤ) * PowerSeries.X ^ 0 := by
    push_cast; ring
  rw [hlhs, hrhs]
  refine PowerSeries.ext fun k ↦ ?_
  have h4 : (4 : PowerSeries ℤ) = ((4 : ℤ) : PowerSeries ℤ) := rfl
  have h384 : (384 : PowerSeries ℤ) = ((384 : ℤ) : PowerSeries ℤ) := rfl
  have h337 : (337 : PowerSeries ℤ) = ((337 : ℤ) : PowerSeries ℤ) := rfl
  have h39 : (39 : PowerSeries ℤ) = ((39 : ℤ) : PowerSeries ℤ) := rfl
  simp only [map_add, map_sub, h4, h384, h337, h39, coeff_int_mul_series_X_pow,
    coeff_int_mul_X_pow]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k
  · simp [A, prop2_val_0]
  · simp [A, prop2_val_0, prop2_val_1]
  · simp [A, prop2_val_0, prop2_val_1, prop2_val_2]
  · simp [A, prop2_val_0, prop2_val_1, prop2_val_2, prop2_val_3]
  · simp [A, prop2_val_0, prop2_val_1, prop2_val_2, prop2_val_3, prop2_val_4]
  · simp [A, prop2_val_1, prop2_val_2, prop2_val_3, prop2_val_4, prop2_val_5]
  · simp [A, prop2_val_2, prop2_val_3, prop2_val_4, prop2_val_5, prop2_val_6]
  · simp [A, prop2_val_3, prop2_val_4, prop2_val_5, prop2_val_6, prop2_val_7]
  · have hrec := prop2_recurrence (k + 4) (by omega)
    simp only [show ¬ k + 8 = 7 by omega, show ¬ k + 8 = 6 by omega,
      show ¬ k + 8 = 5 by omega, show ¬ k + 8 = 4 by omega, show ¬ k + 8 = 3 by omega,
      show ¬ k + 8 = 2 by omega, show ¬ k + 8 = 1 by omega, show ¬ k + 8 = 0 by omega,
      show 4 ≤ k + 8 by omega, show 3 ≤ k + 8 by omega, show 2 ≤ k + 8 by omega,
      show 1 ≤ k + 8 by omega, ↓reduceIte, add_zero, A, PowerSeries.coeff_mk]
    simp only [show k + 8 - 4 = k + 4 by omega, show k + 8 - 3 = k + 5 by omega,
      show k + 8 - 2 = k + 6 by omega, show k + 8 - 1 = k + 7 by omega]
    linarith [show k + 4 + 9 = k + 13 by omega, show k + 4 + 10 = k + 14 by omega,
      show k + 4 + 11 = k + 15 by omega, show k + 4 + 12 = k + 16 by omega,
      show k + 4 + 13 = k + 17 by omega, show k + 5 + 9 = k + 14 by omega,
      show k + 6 + 9 = k + 15 by omega, show k + 7 + 9 = k + 16 by omega,
      show k + 8 + 9 = k + 17 by omega]

/-- Proposition 2 (rational generating function in `PowerSeries ℚ`): exact closed form for the
generating function of the `(n + 9, n, 2, 0)` solution counts. -/
theorem prop2_generatingFunction_rat :
    PowerSeries.mk (fun n ↦ (mcSolutionCount (n + 9) n 2 0 : ℚ)) =
      -(1774224 * (PowerSeries.X : PowerSeries ℚ) ^ 7 - 63279616 * PowerSeries.X ^ 6 -
        54735368 * PowerSeries.X ^ 5 + 31754164 * PowerSeries.X ^ 4 -
        2667061 * PowerSeries.X ^ 3 - 736742 * PowerSeries.X ^ 2 -
        6726 * PowerSeries.X - 1) *
      (4 * PowerSeries.X ^ 4 - 384 * PowerSeries.X ^ 3 +
        337 * PowerSeries.X ^ 2 - 39 * PowerSeries.X + 1)⁻¹ := by
  set Q : PowerSeries ℚ :=
    4 * PowerSeries.X ^ 4 - 384 * PowerSeries.X ^ 3 +
      337 * PowerSeries.X ^ 2 - 39 * PowerSeries.X + 1
  set P : PowerSeries ℚ :=
    -(1774224 * PowerSeries.X ^ 7 - 63279616 * PowerSeries.X ^ 6 -
      54735368 * PowerSeries.X ^ 5 + 31754164 * PowerSeries.X ^ 4 -
      2667061 * PowerSeries.X ^ 3 - 736742 * PowerSeries.X ^ 2 -
      6726 * PowerSeries.X - 1)
  set A : PowerSeries ℚ := PowerSeries.mk (fun n ↦ (mcSolutionCount (n + 9) n 2 0 : ℚ))
  have hmap := congrArg (PowerSeries.map (Int.castRingHom ℚ)) prop2_generatingFunction_mul
  have hmapA :
      PowerSeries.map (Int.castRingHom ℚ)
        (PowerSeries.mk (fun n ↦ (mcSolutionCount (n + 9) n 2 0 : ℤ))) = A := by
    refine PowerSeries.ext fun n ↦ ?_
    simp [A]
  have hmul : Q * A = P := by
    simpa only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat,
      PowerSeries.map_X, hmapA] using hmap
  have hQ0 : PowerSeries.constantCoeff Q ≠ 0 := by
    simp [Q]
  calc
    A = 1 * A := (one_mul A).symm
    _ = (Q⁻¹ * Q) * A := by rw [PowerSeries.inv_mul_cancel Q hQ0]
    _ = Q⁻¹ * (Q * A) := mul_assoc Q⁻¹ Q A
    _ = Q⁻¹ * P := by rw [hmul]
    _ = P * Q⁻¹ := mul_comm Q⁻¹ P

end Papers.arxiv_2210_12269
