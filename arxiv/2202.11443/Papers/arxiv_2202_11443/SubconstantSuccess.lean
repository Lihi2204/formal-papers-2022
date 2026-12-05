module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ansis Rosmanis, "Hybrid Quantum-Classical
   Search Algorithms", arXiv:2202.11443, https://arxiv.org/abs/2202.11443. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_11443.ProgressAB
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subconstant Success Probability Bound (Theorem 2)

Formalizes Section 6.4 (`main.tex:744-847`) and **Theorem 2** (`thm:mainTechB`,
`main.tex:308-311`) of Ansis Rosmanis, "Hybrid Quantum-Classical Search Algorithms"
(`arXiv:2202.11443`):

* Auxiliary recurrences `recA` (`a_t`) and `recB` (`b_t`) (`main.tex:749-762`).
* **Lemma 9** (`lem:SumSqB`, `main.tex:768-788`):
  `∑_{t ∈ T_q} √(b_{t-1} / n) ≤ τ_q (√τ_c + τ_q - 1) / n` and
  `b_τ ≤ (√τ_c + 2 τ_q)^2 / n`.
* **Claim 10** (unlabeled Claim at `main.tex:793-829`):
  `∑_{t ∈ T_c} √(z_t / n) ≤ (τ_c + 2 √τ_c τ_q) / n`.
* **Theorem 2** (`thm:mainTechB`, `main.tex:308-311, 831-846`): any hybrid algorithm with `τ_c`
  pseudo-classical (or classical) queries and `τ_q` quantum queries finds the unique marked element
  with probability at most `(2 √τ_c + 2 τ_q + 1)^2 / n` (both in the average case over `k : Fin n`
  and in the worst case).
-/

public section

namespace Papers.arxiv_2202_11443

open Finset Cslib.Quantum

/-! ### Auxiliary recurrences `a_t, b_t` (`main.tex:749-762`) -/

/-- Number of quantum queries among the first `t` steps (`|T_q ∩ {1, ..., t}|`). -/
def quantumCountBefore {τ : ℕ} (isClassical : Fin τ → Bool) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = false).card

/-- `quantumCountBefore` is `0` at `t = 0`. -/
theorem quantumCountBefore_zero {τ : ℕ} (isClassical : Fin τ → Bool) :
    quantumCountBefore isClassical 0 = 0 := by
  simp [quantumCountBefore]

private theorem filter_lt_succ_eq_union {τ : ℕ} (isClassical : Fin τ → Bool) (b : Bool)
    (t : ℕ) (ht : t < τ) :
    (Finset.univ.filter fun s : Fin τ ↦ s.val < t + 1 ∧ isClassical s = b) =
    (Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = b) ∪
      (if isClassical ⟨t, ht⟩ = b then {⟨t, ht⟩} else ∅) := by
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  by_cases hst : s.val = t
  · have hs : s = ⟨t, ht⟩ := Fin.ext hst
    subst hs
    split_ifs with hb <;> simp [hb]
  · have hlt : s.val < t + 1 ↔ s.val < t := by omega
    have hne : s ≠ ⟨t, ht⟩ := fun hc ↦ hst (congrArg Fin.val hc)
    split_ifs <;> simp [hlt, hne]

/-- Step recurrence for `quantumCountBefore`. -/
theorem quantumCountBefore_succ {τ : ℕ} (isClassical : Fin τ → Bool) (t : ℕ) (ht : t < τ) :
    quantumCountBefore isClassical (t + 1) =
      quantumCountBefore isClassical t + if isClassical ⟨t, ht⟩ = false then 1 else 0 := by
  unfold quantumCountBefore
  rw [filter_lt_succ_eq_union isClassical false t ht]
  split_ifs with hq
  · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
    rw [Finset.disjoint_singleton_right]
    simp
  · simp

/-- Auxiliary potential recurrence `b_t` (`main.tex:757-761`). -/
noncomputable def recB (n : ℕ) {τ : ℕ} (isClassical : Fin τ → Bool) (z : Fin τ → ℝ) :
    (t : ℕ) → t ≤ τ → ℝ
  | 0, _ => 0
  | t + 1, ht =>
      let bPrev := recB n isClassical z t (Nat.le_of_succ_le ht)
      let idx : Fin τ := ⟨t, Nat.lt_of_succ_le ht⟩
      if isClassical idx = true then bPrev + 1 / (n : ℝ) - z idx
      else bPrev + 4 / (n : ℝ) + 4 * Real.sqrt (bPrev / (n : ℝ))

/-- Auxiliary progress recurrence `a_t` (`main.tex:751-755`). -/
noncomputable def recA (n : ℕ) {τ : ℕ} (isClassical : Fin τ → Bool) (z : Fin τ → ℝ) :
    (t : ℕ) → t ≤ τ → ℝ
  | 0, _ => 1
  | t + 1, ht =>
      let aPrev := recA n isClassical z t (Nat.le_of_succ_le ht)
      let bPrev := recB n isClassical z t (Nat.le_of_succ_le ht)
      let idx : Fin τ := ⟨t, Nat.lt_of_succ_le ht⟩
      if isClassical idx = true then aPrev - (2 / (n : ℝ) + 2 * Real.sqrt (z idx / (n : ℝ)))
      else aPrev - (4 / (n : ℝ) + 4 * Real.sqrt (bPrev / (n : ℝ)))

/-! ### Lemma 9 (`lem:SumSqB`, `main.tex:768-788`) -/

/-- Inductive upper bound `b_t ≤ (√c(t) + 2 q(t))^2 / n` holding for every schedule order. -/
theorem recB_le_sq {n τ : ℕ} (hn : 0 < n) (isClassical : Fin τ → Bool) (z : Fin τ → ℝ)
    (hz : ∀ s : Fin τ, isClassical s = true → 0 ≤ z s)
    (t : ℕ) (ht : t ≤ τ) :
    recB n isClassical z t ht ≤
      (Real.sqrt (classicalCountBefore isClassical t : ℝ) +
        2 * (quantumCountBefore isClassical t : ℝ)) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  induction t with
  | zero =>
      rw [recB, classicalCountBefore_zero, quantumCountBefore_zero]
      simp
  | succ t ih =>
      have ht' : t < τ := Nat.lt_of_succ_le ht
      have ht0 : t ≤ τ := Nat.le_of_succ_le ht
      have hih := ih ht0
      set c := classicalCountBefore isClassical t
      set q := quantumCountBefore isClassical t
      rw [recB]
      cases hc : isClassical ⟨t, ht'⟩
      · -- Quantum step
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcc : classicalCountBefore isClassical (t + 1) = c := by
          rw [classicalCountBefore_succ isClassical t ht', hc]; simp [c]
        have hqq : quantumCountBefore isClassical (t + 1) = q + 1 := by
          rw [quantumCountBefore_succ isClassical t ht', hc]; simp [q]
        rw [hcc, hqq]
        have hsqrt_le :
            Real.sqrt (recB n isClassical z t ht0 / (n : ℝ)) ≤
              (Real.sqrt (c : ℝ) + 2 * (q : ℝ)) / (n : ℝ) := by
          have hdiv : recB n isClassical z t ht0 / (n : ℝ) ≤
              ((Real.sqrt (c : ℝ) + 2 * (q : ℝ)) / (n : ℝ)) ^ 2 := by
            rw [div_pow, sq (n : ℝ), ← div_div, div_le_div_iff_of_pos_right hn_pos]
            exact hih
          have hrhs_nn : 0 ≤ (Real.sqrt (c : ℝ) + 2 * (q : ℝ)) / (n : ℝ) :=
            div_nonneg (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hn_pos.le
          calc
            Real.sqrt (recB n isClassical z t ht0 / (n : ℝ))
                ≤ Real.sqrt (((Real.sqrt (c : ℝ) + 2 * (q : ℝ)) / (n : ℝ)) ^ 2) :=
                    Real.sqrt_le_sqrt hdiv
            _ = (Real.sqrt (c : ℝ) + 2 * (q : ℝ)) / (n : ℝ) := Real.sqrt_sq hrhs_nn
        have halg :
            (Real.sqrt (c : ℝ) + 2 * (q : ℝ)) ^ 2 / (n : ℝ) + 4 / (n : ℝ) +
              4 * ((Real.sqrt (c : ℝ) + 2 * (q : ℝ)) / (n : ℝ)) =
            (Real.sqrt (c : ℝ) + 2 * ((q + 1 : ℕ) : ℝ)) ^ 2 / (n : ℝ) := by
          push_cast
          field_simp [hn_pos.ne']
          ring
        linarith
      · -- Pseudo-classical step
        simp only [↓reduceIte]
        have hcc : classicalCountBefore isClassical (t + 1) = c + 1 := by
          rw [classicalCountBefore_succ isClassical t ht', hc]; simp [c]
        have hqq : quantumCountBefore isClassical (t + 1) = q := by
          rw [quantumCountBefore_succ isClassical t ht', hc]; simp [q]
        rw [hcc, hqq]
        have hz_nn : 0 ≤ z ⟨t, ht'⟩ := hz ⟨t, ht'⟩ hc
        have hrt_le : Real.sqrt (c : ℝ) ≤ Real.sqrt ((c + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.le_succ c))
        have hsq_c : Real.sqrt (c : ℝ) ^ 2 = (c : ℝ) := Real.sq_sqrt (Nat.cast_nonneg c)
        have hsq_c1 : Real.sqrt ((c + 1 : ℕ) : ℝ) ^ 2 = (c : ℝ) + 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
        have hnum :
            (Real.sqrt (c : ℝ) + 2 * (q : ℝ)) ^ 2 + 1 ≤
              (Real.sqrt ((c + 1 : ℕ) : ℝ) + 2 * (q : ℝ)) ^ 2 := by
          nlinarith [Nat.cast_nonneg (α := ℝ) q]
        have hdiv :
            (Real.sqrt (c : ℝ) + 2 * (q : ℝ)) ^ 2 / (n : ℝ) + 1 / (n : ℝ) ≤
              (Real.sqrt ((c + 1 : ℕ) : ℝ) + 2 * (q : ℝ)) ^ 2 / (n : ℝ) := by
          rw [← add_div]
          exact div_le_div_of_nonneg_right hnum hn_pos.le
        linarith

private theorem sum_range_cast_real (m : ℕ) :
    ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

private theorem classicalCountBefore_eq_filter_card {τ : ℕ} (isClassical : Fin τ → Bool)
    (t : ℕ) (ht : t ≤ τ) :
    classicalCountBefore isClassical t =
      (Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = true).card := by
  induction t with
  | zero =>
      rw [classicalCountBefore_zero]
      simp
  | succ t ih =>
      have ht' : t < τ := Nat.lt_of_succ_le ht
      rw [classicalCountBefore_succ isClassical t ht', ih (Nat.le_of_succ_le ht),
        filter_lt_succ_eq_union isClassical true t ht']
      split_ifs with hc
      · rw [Finset.card_union_of_disjoint, Finset.card_singleton]
        rw [Finset.disjoint_singleton_right]
        simp
      · simp

/-- **Lemma 9 (`lem:SumSqB`, `main.tex:768-788`)**:
`∑_{t ∈ T_q} √(b_{t-1} / n) ≤ τ_q (√τ_c + τ_q - 1) / n` and
`b_τ ≤ (√τ_c + 2 τ_q)^2 / n`. -/
theorem sum_sqrt_recB_quantum_le_and_recB_final_le {n τ : ℕ} (hn : 0 < n)
    (isClassical : Fin τ → Bool) (z : Fin τ → ℝ)
    (hz : ∀ s : Fin τ, isClassical s = true → 0 ≤ z s) :
    let Tc := Finset.univ.filter fun s : Fin τ ↦ isClassical s = true
    let Tq := Finset.univ.filter fun s : Fin τ ↦ isClassical s = false
    ∑ s ∈ Tq, Real.sqrt (recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ)) ≤
        (Tq.card : ℝ) * (Real.sqrt (Tc.card : ℝ) + (Tq.card : ℝ) - 1) / (n : ℝ) ∧
      recB n isClassical z τ le_rfl ≤
        (Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) ^ 2 / (n : ℝ) := by
  intro Tc Tq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hc_tau : classicalCountBefore isClassical τ = Tc.card := by
    rw [classicalCountBefore_eq_filter_card isClassical τ le_rfl]
    congr 1
    ext s; simp [Tc]
  have hq_tau : quantumCountBefore isClassical τ = Tq.card := by
    unfold quantumCountBefore
    congr 1
    ext s; simp [Tq]
  refine ⟨?_, ?_⟩
  · -- Map each `s ∈ Tq` to its 0-based rank `quantumCountBefore isClassical s.val ∈ range Tq.card`.
    have hrank_lt : ∀ s ∈ Tq, quantumCountBefore isClassical s.val < Tq.card := by
      intro s hs
      rw [← hq_tau]
      unfold quantumCountBefore
      refine Finset.card_lt_card ?_
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨s, ?_, ?_⟩
        · have hs' : isClassical s = false := (Finset.mem_filter.mp hs).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨s.isLt, hs'⟩
        · simp
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        exact ⟨lt_trans hr.1 s.isLt, hr.2⟩
    have hrank_inj : Set.InjOn (fun s : Fin τ ↦ quantumCountBefore isClassical s.val) Tq := by
      intro s₁ hs₁ s₂ hs₂ hEq
      by_contra hne
      have hlt_or : s₁.val < s₂.val ∨ s₂.val < s₁.val := lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h))
      have hstrict : ∀ a b : Fin τ, a ∈ Tq → b ∈ Tq → a.val < b.val →
          quantumCountBefore isClassical a.val < quantumCountBefore isClassical b.val := by
        intro a b ha _ hab
        unfold quantumCountBefore
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨a, ?_, ?_⟩
          · have ha' : isClassical a = false := (Finset.mem_filter.mp ha).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hab, ha'⟩
          · simp
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact ⟨lt_trans hr.1 hab, hr.2⟩
      rcases hlt_or with h12 | h21
      · exact absurd hEq (ne_of_lt (hstrict s₁ s₂ hs₁ hs₂ h12))
      · exact absurd hEq.symm (ne_of_lt (hstrict s₂ s₁ hs₂ hs₁ h21))
    have hterm : ∀ s ∈ Tq,
        Real.sqrt (recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ)) ≤
          (Real.sqrt (Tc.card : ℝ) + 2 * (quantumCountBefore isClassical s.val : ℝ)) / (n : ℝ) := by
      intro s _
      have hb := recB_le_sq hn isClassical z hz s.val (Nat.le_of_lt s.isLt)
      have hc_le : classicalCountBefore isClassical s.val ≤ Tc.card := by
        rw [← hc_tau]; exact classicalCountBefore_mono isClassical (Nat.le_of_lt s.isLt)
      have hrt_le : Real.sqrt (classicalCountBefore isClassical s.val : ℝ) ≤
          Real.sqrt (Tc.card : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr hc_le)
      have hnum_nn :
          0 ≤ Real.sqrt (Tc.card : ℝ) + 2 * (quantumCountBefore isClassical s.val : ℝ) :=
        add_nonneg (Real.sqrt_nonneg _) (by positivity)
      have hb' : recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ) ≤
          ((Real.sqrt (Tc.card : ℝ) +
            2 * (quantumCountBefore isClassical s.val : ℝ)) / (n : ℝ)) ^ 2 := by
        rw [div_pow, sq (n : ℝ), ← div_div, div_le_div_iff_of_pos_right hn_pos]
        have hsq_le :
            (Real.sqrt (classicalCountBefore isClassical s.val : ℝ) +
                2 * (quantumCountBefore isClassical s.val : ℝ)) ^ 2 ≤
              (Real.sqrt (Tc.card : ℝ) + 2 * (quantumCountBefore isClassical s.val : ℝ)) ^ 2 := by
          simpa only [sq] using
            mul_self_le_mul_self (add_nonneg (Real.sqrt_nonneg _) (by positivity)) (by linarith)
        have hdiv_le :
            (Real.sqrt (classicalCountBefore isClassical s.val : ℝ) +
                2 * (quantumCountBefore isClassical s.val : ℝ)) ^ 2 / (n : ℝ) ≤
              (Real.sqrt (Tc.card : ℝ) +
                2 * (quantumCountBefore isClassical s.val : ℝ)) ^ 2 / (n : ℝ) :=
          div_le_div_of_nonneg_right hsq_le hn_pos.le
        exact hb.trans hdiv_le
      calc
        Real.sqrt (recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ))
            ≤ Real.sqrt (((Real.sqrt (Tc.card : ℝ) +
                2 * (quantumCountBefore isClassical s.val : ℝ)) / (n : ℝ)) ^ 2) :=
                Real.sqrt_le_sqrt hb'
        _ = (Real.sqrt (Tc.card : ℝ) + 2 * (quantumCountBefore isClassical s.val : ℝ)) / (n : ℝ) :=
                Real.sqrt_sq (div_nonneg hnum_nn hn_pos.le)
    have hbij :
        ∑ s ∈ Tq, (Real.sqrt (Tc.card : ℝ) +
            2 * (quantumCountBefore isClassical s.val : ℝ)) / (n : ℝ) =
          ∑ i ∈ Finset.range Tq.card, (Real.sqrt (Tc.card : ℝ) + 2 * (i : ℝ)) / (n : ℝ) := by
      refine Finset.sum_nbij (fun s : Fin τ ↦ quantumCountBefore isClassical s.val)
        (fun s hs ↦ Finset.mem_range.mpr (hrank_lt s hs)) hrank_inj ?_ (fun _ _ ↦ rfl)
      have hcard_img :
          (Tq.image (fun s : Fin τ ↦ quantumCountBefore isClassical s.val)).card =
            (Finset.range Tq.card).card := by
        rw [Finset.card_image_of_injOn hrank_inj, Finset.card_range]
      have hsub : Tq.image (fun s : Fin τ ↦ quantumCountBefore isClassical s.val) ⊆
          Finset.range Tq.card := by
        intro i hi
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hi
        exact Finset.mem_range.mpr (hrank_lt s hs)
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_img.symm)
      intro i hi
      have him : i ∈ Tq.image (fun s : Fin τ ↦ quantumCountBefore isClassical s.val) := by
        rwa [heq]
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp him
      exact ⟨s, hs, rfl⟩
    calc
      ∑ s ∈ Tq, Real.sqrt (recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ))
          ≤ ∑ s ∈ Tq, (Real.sqrt (Tc.card : ℝ) +
                2 * (quantumCountBefore isClassical s.val : ℝ)) / (n : ℝ) :=
              Finset.sum_le_sum hterm
      _ = ∑ i ∈ Finset.range Tq.card, (Real.sqrt (Tc.card : ℝ) + 2 * (i : ℝ)) / (n : ℝ) := hbij
      _ = (∑ i ∈ Finset.range Tq.card, (Real.sqrt (Tc.card : ℝ) + 2 * (i : ℝ))) / (n : ℝ) :=
              (Finset.sum_div _ _ _).symm
      _ = (Tq.card : ℝ) * (Real.sqrt (Tc.card : ℝ) + (Tq.card : ℝ) - 1) / (n : ℝ) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                ← Finset.mul_sum, sum_range_cast_real]
              ring
  · simpa only [hc_tau, hq_tau] using recB_le_sq hn isClassical z hz τ le_rfl

/-! ### Telescoping formulas and Claim 10 (unlabeled Claim at `main.tex:793-829`) -/

private theorem recB_eq_sum {n τ : ℕ} (isClassical : Fin τ → Bool) (z : Fin τ → ℝ)
    (t : ℕ) (ht : t ≤ τ) :
    recB n isClassical z t ht =
      (∑ s ∈ Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = true,
          (1 / (n : ℝ) - z s)) +
      (∑ s ∈ Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = false,
          (4 / (n : ℝ) + 4 * Real.sqrt
            (recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ)))) := by
  induction t with
  | zero =>
      simp [recB]
  | succ t ih =>
      have ht' : t < τ := Nat.lt_of_succ_le ht
      have ht0 : t ≤ τ := Nat.le_of_succ_le ht
      have hih := ih ht0
      rw [recB, filter_lt_succ_eq_union isClassical true t ht',
        filter_lt_succ_eq_union isClassical false t ht']
      cases hc : isClassical ⟨t, ht'⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton, hih]
        ring
      · simp only [Bool.true_eq_false, ↓reduceIte, Finset.union_empty]
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton, hih]
        ring

private theorem recA_eq_sum {n τ : ℕ} (isClassical : Fin τ → Bool) (z : Fin τ → ℝ)
    (t : ℕ) (ht : t ≤ τ) :
    recA n isClassical z t ht =
      1 -
      (∑ s ∈ Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = true,
          (2 / (n : ℝ) + 2 * Real.sqrt (z s / (n : ℝ)))) -
      (∑ s ∈ Finset.univ.filter fun s : Fin τ ↦ s.val < t ∧ isClassical s = false,
          (4 / (n : ℝ) + 4 * Real.sqrt
            (recB n isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ)))) := by
  induction t with
  | zero =>
      simp [recA]
  | succ t ih =>
      have ht' : t < τ := Nat.lt_of_succ_le ht
      have ht0 : t ≤ τ := Nat.le_of_succ_le ht
      have hih := ih ht0
      rw [recA, filter_lt_succ_eq_union isClassical true t ht',
        filter_lt_succ_eq_union isClassical false t ht']
      cases hc : isClassical ⟨t, ht'⟩
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.union_empty]
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton, hih]
        ring
      · simp only [Bool.true_eq_false, ↓reduceIte, Finset.union_empty]
        rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
          Finset.sum_singleton, hih]
        ring

/-- **Claim 10 (unlabeled Claim at `main.tex:793-829`)**:
If `b_τ ≥ 0` and `z_t ≥ 0` for `t ∈ T_c`, then
`∑_{t ∈ T_c} √(z_t / n) ≤ (τ_c + 2 √τ_c τ_q) / n`. -/
theorem sum_sqrt_work_pseudoClassical_le {n τ : ℕ} (hn : 0 < n)
    (isClassical : Fin τ → Bool) (z : Fin τ → ℝ)
    (hz : ∀ s : Fin τ, isClassical s = true → 0 ≤ z s)
    (hb_nn : 0 ≤ recB n isClassical z τ le_rfl) :
    let Tc := Finset.univ.filter fun s : Fin τ ↦ isClassical s = true
    let Tq := Finset.univ.filter fun s : Fin τ ↦ isClassical s = false
    ∑ s ∈ Tc, Real.sqrt (z s / (n : ℝ)) ≤
      ((Tc.card : ℝ) + 2 * Real.sqrt (Tc.card : ℝ) * (Tq.card : ℝ)) / (n : ℝ) := by
  intro Tc Tq
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlem := (sum_sqrt_recB_quantum_le_and_recB_final_le hn isClassical z hz).1
  have htel := recB_eq_sum (n := n) isClassical z τ le_rfl
  have hfc : (Finset.univ.filter fun s : Fin τ ↦ s.val < τ ∧ isClassical s = true) = Tc := by
    ext s; simp [Tc]
  have hfq : (Finset.univ.filter fun s : Fin τ ↦ s.val < τ ∧ isClassical s = false) = Tq := by
    ext s; simp [Tq]
  rw [hfc, hfq, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum] at htel
  have hsum_z_le :
      ∑ s ∈ Tc, z s ≤ (Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) ^ 2 / (n : ℝ) := by
    have hsq_c : Real.sqrt (Tc.card : ℝ) ^ 2 = (Tc.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have halg :
        (Tc.card : ℝ) * (1 / (n : ℝ)) + (Tq.card : ℝ) * (4 / (n : ℝ)) +
          4 * ((Tq.card : ℝ) * (Real.sqrt (Tc.card : ℝ) + (Tq.card : ℝ) - 1) / (n : ℝ)) =
        (Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
      nlinarith
    linarith
  have hcs := sum_sqrt_le_sqrt_card_mul_sqrt_sum Tc (a := fun s ↦ z s / (n : ℝ))
    (fun s hs ↦ div_nonneg (hz s (Finset.mem_filter.mp hs).2) hn_pos.le)
  rw [← Finset.sum_div] at hcs
  have hdiv_le : (∑ s ∈ Tc, z s) / (n : ℝ) ≤
      ((Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) / (n : ℝ)) ^ 2 := by
    rw [div_pow, sq (n : ℝ), ← div_div, div_le_div_iff_of_pos_right hn_pos]
    exact hsum_z_le
  have hrhs_nn : 0 ≤ (Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) / (n : ℝ) :=
    div_nonneg (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hn_pos.le
  have hsqrt_sum :
      Real.sqrt ((∑ s ∈ Tc, z s) / (n : ℝ)) ≤
        (Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) / (n : ℝ) := by
    calc
      Real.sqrt ((∑ s ∈ Tc, z s) / (n : ℝ))
          ≤ Real.sqrt (((Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) / (n : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt hdiv_le
      _ = (Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) / (n : ℝ) := Real.sqrt_sq hrhs_nn
  have hprod :
      Real.sqrt (Tc.card : ℝ) * ((Real.sqrt (Tc.card : ℝ) + 2 * (Tq.card : ℝ)) / (n : ℝ)) =
        ((Tc.card : ℝ) + 2 * Real.sqrt (Tc.card : ℝ) * (Tq.card : ℝ)) / (n : ℝ) := by
    have hsq_c : Real.sqrt (Tc.card : ℝ) * Real.sqrt (Tc.card : ℝ) = (Tc.card : ℝ) :=
      Real.mul_self_sqrt (Nat.cast_nonneg _)
    field_simp [hn_pos.ne']
    nlinarith
  have hle2 := mul_le_mul_of_nonneg_left hsqrt_sum (Real.sqrt_nonneg (Tc.card : ℝ))
  linarith

/-! ### Theorem 2 (`thm:mainTechB`, `main.tex:308-311, 831-846`) -/

/-- **Theorem 2 (`thm:mainTechB`, average-case pseudo-classical, `main.tex:308-311, 831-846`)**:
The average-case probability (over `k : Fin n`) that a hybrid algorithm with `τ_c`
pseudo-classical queries and `τ_q` quantum queries finds the unique marked element is at most
`(2 √τ_c + 2 τ_q + 1)^2 / n`. -/
theorem avgSuccessProbPseudoClassical_le {n : ℕ} (hn : 0 < n) (alg : HybridAlgorithm n (Fin n)) :
    avgSuccessProbPseudoClassical alg ≤
      (2 * Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ) + 1) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Extract the work sequence `z` from Claim 8 (`progAB_step_pseudoClassical`).
  have hex_z : ∀ s : Fin alg.numQueries,
      ∃ zs : ℝ, 0 ≤ zs ∧
        (∀ hc : alg.isClassical s = true,
          zs ≤ progB alg s.val (Nat.le_of_lt s.isLt) ∧
          progA alg s.val (Nat.le_of_lt s.isLt) - 2 / (n : ℝ) - 2 * Real.sqrt (zs / (n : ℝ)) ≤
            progA alg (s.val + 1) s.isLt ∧
          progB alg (s.val + 1) s.isLt ≤
            progB alg s.val (Nat.le_of_lt s.isLt) - zs + 1 / (n : ℝ)) := by
    intro s
    cases hc : alg.isClassical s
    · refine ⟨0, le_rfl, fun h ↦ by simp at h⟩
    · obtain ⟨zs, hz0, hzB, hA, hB⟩ := progAB_step_pseudoClassical hn alg s.val s.isLt hc
      exact ⟨zs, hz0, fun _ ↦ ⟨hzB, hA, hB⟩⟩
  choose z hz_nn hz_spec using hex_z
  -- Prove `recA t ≤ progA t` and `progB t ≤ recB t` by induction on `t`.
  have hcmp : ∀ (t : ℕ) (ht : t ≤ alg.numQueries),
      recA n alg.isClassical z t ht ≤ progA alg t ht ∧
        progB alg t ht ≤ recB n alg.isClassical z t ht := by
    intro t
    induction t with
    | zero =>
        intro _
        rw [recA, recB, progA_zero hn, progB_zero]
        exact ⟨le_rfl, le_rfl⟩
    | succ t ih =>
        intro ht
        have ht' : t < alg.numQueries := Nat.lt_of_succ_le ht
        have ht0 : t ≤ alg.numQueries := Nat.le_of_succ_le ht
        obtain ⟨hA_ih, hB_ih⟩ := ih ht0
        rw [recA, recB]
        cases hc : alg.isClassical ⟨t, ht'⟩
        · simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hA_step, hB_step⟩ := progAB_step_quantum hn alg t ht hc
          have hrt_mono :
              Real.sqrt (progB alg t ht0 / (n : ℝ)) ≤
                Real.sqrt (recB n alg.isClassical z t ht0 / (n : ℝ)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hB_ih hn_pos.le)
          exact ⟨by linarith, by linarith⟩
        · simp only [↓reduceIte]
          obtain ⟨_, hA_step, hB_step⟩ := hz_spec ⟨t, ht'⟩ hc
          exact ⟨by linarith, by linarith⟩
  obtain ⟨hA_final, hB_final⟩ := hcmp alg.numQueries le_rfl
  have hb_nn : 0 ≤ recB n alg.isClassical z alg.numQueries le_rfl :=
    (progB_nonneg alg alg.numQueries le_rfl).trans hB_final
  have hlem := sum_sqrt_recB_quantum_le_and_recB_final_le hn alg.isClassical z (fun s _ ↦ hz_nn s)
  have hclm := sum_sqrt_work_pseudoClassical_le hn alg.isClassical z (fun s _ ↦ hz_nn s) hb_nn
  set Tc := Finset.univ.filter fun s : Fin alg.numQueries ↦ alg.isClassical s = true
  set Tq := Finset.univ.filter fun s : Fin alg.numQueries ↦ alg.isClassical s = false
  have hTc : Tc.card = alg.numClassical := alg.numClassical_eq.symm
  have hTq : Tq.card = alg.numQuantum := alg.numQuantum_eq.symm
  -- Lower bound on `a_τ`: `a_τ ≥ 1 - 4 (√τ_c + τ_q)^2 / n`.
  have ha_lower :
      1 - 4 * (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ)) ^ 2 / (n : ℝ) ≤
        recA n alg.isClassical z alg.numQueries le_rfl := by
    have htel := recA_eq_sum (n := n) alg.isClassical z alg.numQueries le_rfl
    have hfc : (Finset.univ.filter fun s : Fin alg.numQueries ↦
        s.val < alg.numQueries ∧ alg.isClassical s = true) = Tc := by
      ext s; simp [Tc]
    have hfq : (Finset.univ.filter fun s : Fin alg.numQueries ↦
        s.val < alg.numQueries ∧ alg.isClassical s = false) = Tq := by
      ext s; simp [Tq]
    rw [hfc, hfq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at htel
    have hsq_c : Real.sqrt (alg.numClassical : ℝ) ^ 2 = (alg.numClassical : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hlem1 :
        ∑ s ∈ Tq, Real.sqrt (recB n alg.isClassical z s.val (Nat.le_of_lt s.isLt) / (n : ℝ)) ≤
          (alg.numQuantum : ℝ) *
            (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ) - 1) / (n : ℝ) := by
      simpa only [hTc, hTq] using hlem.1
    have hclm1 : ∑ s ∈ Tc, Real.sqrt (z s / (n : ℝ)) ≤
        ((alg.numClassical : ℝ) +
          2 * Real.sqrt (alg.numClassical : ℝ) * (alg.numQuantum : ℝ)) / (n : ℝ) := by
      simpa only [hTc, hTq] using hclm
    rw [hTc, hTq] at htel
    have halg :
        (alg.numClassical : ℝ) * (2 / (n : ℝ)) +
          2 * (((alg.numClassical : ℝ) +
            2 * Real.sqrt (alg.numClassical : ℝ) * (alg.numQuantum : ℝ)) / (n : ℝ)) +
        ((alg.numQuantum : ℝ) * (4 / (n : ℝ)) +
          4 * ((alg.numQuantum : ℝ) *
            (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ) - 1) / (n : ℝ))) =
        4 * (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ)) ^ 2 / (n : ℝ) := by
      field_simp [hn_pos.ne']
      nlinarith
    linarith
  -- Upper bound on `√(b_τ / n)`: `√(b_τ / n) ≤ (√τ_c + 2 τ_q) / n`.
  have hsqrtB_upper :
      Real.sqrt (progB alg alg.numQueries le_rfl) / Real.sqrt (n : ℝ) ≤
        (Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) / (n : ℝ) := by
    have hlem2 : recB n alg.isClassical z alg.numQueries le_rfl ≤
        (Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) ^ 2 / (n : ℝ) := by
      simpa only [hTc, hTq] using hlem.2
    have hB_le : progB alg alg.numQueries le_rfl / (n : ℝ) ≤
        ((Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) / (n : ℝ)) ^ 2 := by
      rw [div_pow, sq (n : ℝ), ← div_div, div_le_div_iff_of_pos_right hn_pos]
      exact hB_final.trans hlem2
    have hrhs_nn : 0 ≤ (Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) / (n : ℝ) :=
      div_nonneg (add_nonneg (Real.sqrt_nonneg _) (by positivity)) hn_pos.le
    rw [← Real.sqrt_div (progB_nonneg alg alg.numQueries le_rfl)]
    calc
      Real.sqrt (progB alg alg.numQueries le_rfl / (n : ℝ))
          ≤ Real.sqrt (((Real.sqrt (alg.numClassical : ℝ) +
              2 * (alg.numQuantum : ℝ)) / (n : ℝ)) ^ 2) :=
              Real.sqrt_le_sqrt hB_le
      _ = (Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) / (n : ℝ) :=
              Real.sqrt_sq hrhs_nn
  -- Combine with Lemma 7 (`avgFailureProbPseudoClassical_ge`).
  have hfail := avgFailureProbPseudoClassical_ge hn alg
  have hsum1 := avgSuccessProbPseudoClassical_add_avgFailureProbPseudoClassical hn alg
  have hfinal_alg :
      4 * (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ)) ^ 2 / (n : ℝ) + 1 / (n : ℝ) +
        2 * ((Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) / (n : ℝ)) ≤
      (2 * Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ) + 1) ^ 2 / (n : ℝ) := by
    have hnum :
        4 * (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ)) ^ 2 + 1 +
          2 * (Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) ≤
        (2 * Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ) + 1) ^ 2 := by
      nlinarith [Real.sqrt_nonneg (alg.numClassical : ℝ)]
    have hlhs :
        4 * (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ)) ^ 2 / (n : ℝ) +
            1 / (n : ℝ) +
          2 * ((Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ)) / (n : ℝ)) =
        (4 * (Real.sqrt (alg.numClassical : ℝ) + (alg.numQuantum : ℝ)) ^ 2 + 1 +
          2 * (Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ))) / (n : ℝ) := by
      field_simp [hn_pos.ne']
    rw [hlhs]
    exact div_le_div_of_nonneg_right hnum hn_pos.le
  have h2b :
      2 * Real.sqrt (progB alg alg.numQueries le_rfl) / Real.sqrt (n : ℝ) =
        2 * (Real.sqrt (progB alg alg.numQueries le_rfl) / Real.sqrt (n : ℝ)) := by
    ring
  linarith

/-- **Theorem 2 (`thm:mainTechB`, worst-case pseudo-classical version, `main.tex:308-311`)**:
If a hybrid algorithm with `τ_c` pseudo-classical queries and `τ_q` quantum queries finds the unique
marked element with probability at least `p` on every weight-1 input `x^(k)`, then
`p ≤ (2 √τ_c + 2 τ_q + 1)^2 / n`. -/
theorem finding_success_prob_le_pseudoClassical {n : ℕ} (hn : 0 < n)
    (alg : HybridAlgorithm n (Fin n)) {p : ℝ}
    (hsucc : ∀ k : Fin n, p ≤ alg.outputProbPseudoClassical (marked k) k) :
    p ≤ (2 * Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ) + 1) ^ 2 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_le_avg : p ≤ avgSuccessProbPseudoClassical alg := by
    rw [avgSuccessProbPseudoClassical_eq, le_div_iff₀ hn_pos]
    calc
      p * (n : ℝ) = ∑ _k : Fin n, p := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ k : Fin n, alg.outputProbPseudoClassical (marked k) k :=
        Finset.sum_le_sum fun k _ ↦ hsucc k
  exact hp_le_avg.trans (avgSuccessProbPseudoClassical_le hn alg)

/-- **Theorem 2 (`thm:mainTechB`, average-case classical version, `main.tex:308-311`)**:
The same average-case success probability upper bound for hybrid algorithms making `τ_c` classical
queries and `τ_q` quantum queries. -/
theorem avgSuccessProbClassical_le {n : ℕ} (hn : 0 < n) (alg : HybridAlgorithm n (Fin n)) :
    avgSuccessProbClassical alg ≤
      (2 * Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ) + 1) ^ 2 / (n : ℝ) := by
  obtain ⟨alg', _, hc, hq, hprob⟩ := exists_pseudoClassical_simulating_classical alg
  rw [← hc, ← hq]
  have havg : avgSuccessProbClassical alg = avgSuccessProbPseudoClassical alg' := by
    rw [avgSuccessProbClassical_eq, avgSuccessProbPseudoClassical_eq]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ (hprob (marked k) k).symm
  rw [havg]
  exact avgSuccessProbPseudoClassical_le hn alg'

/-- **Theorem 2 (`thm:mainTechB`, worst-case classical version, `main.tex:308-311`)**:
If a hybrid algorithm with `τ_c` classical queries and `τ_q` quantum queries finds the unique
marked element with probability at least `p` on every weight-1 input `x^(k)`, then
`p ≤ (2 √τ_c + 2 τ_q + 1)^2 / n`. -/
theorem finding_success_prob_le_classical {n : ℕ} (hn : 0 < n)
    (alg : HybridAlgorithm n (Fin n)) {p : ℝ}
    (hsucc : ∀ k : Fin n, p ≤ alg.outputProbClassical (marked k) k) :
    p ≤ (2 * Real.sqrt (alg.numClassical : ℝ) + 2 * (alg.numQuantum : ℝ) + 1) ^ 2 / (n : ℝ) := by
  obtain ⟨alg', _, hc, hq, hprob⟩ := exists_pseudoClassical_simulating_classical alg
  rw [← hc, ← hq]
  exact finding_success_prob_le_pseudoClassical hn alg' (fun k ↦ by rw [hprob]; exact hsucc k)

end Papers.arxiv_2202_11443
