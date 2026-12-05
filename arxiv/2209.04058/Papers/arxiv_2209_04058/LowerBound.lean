module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric Balkanski, Vasilis Gkatzelis, Xizhi
   Tan, "Strategyproof Scheduling with Predictions", arXiv:2209.04058,
   https://arxiv.org/abs/2209.04058. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04058.Defs
public import Papers.arxiv_2209_04058.SimpleScaledGreedy
public import Papers.arxiv_2209_04058.ScaledGreedy
public import Papers.arxiv_2209_04058.ErrorTolerant
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Perfect Consistency Implies Unbounded Robustness (Section 6)

Formalizes Section 6 (`sec:lower_bound`, `main.tex:728-766`) of Eric Balkanski, Vasilis
Gkatzelis, and Xizhi Tan, *"Strategyproof Scheduling with Predictions"* (`arXiv:2209.04058`).

## Formalization note on Lemma `lem:monotonicityapplication` (`main.tex:731-733`)

Lemma `lem:monotonicityapplication` (citing [CKV07]) asserts that if machine `i` strictly
decreases its processing times on jobs assigned to `i` and strictly increases them on jobs not
assigned to `i`, then the entire allocation `x` is unchanged (`x' = x`). Task-set invariance
for machine `i` (`x'(i, j) = x(i, j)` for all `j`, formalized upstream as
`Cslib.GameTheory.Scheduling.Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`) holds for any number
of machines and implies `x' = x` when `n = 2` (`monotonicityApplication_eq_of_card_eq_two`), which
is the case used in the proof of the Section 6 impossibility theorem (`main.tex:740-765`). For
`n ≥ 3`, however, other machines' assignments can depend on machine `i`'s report without violating
strategyproofness (`monotonicityApplication_full_alloc_counterexample`).

## Main results

* `Papers.arxiv_2209_04058.monotonicityApplication_machine`: Lemma `lem:monotonicityapplication`
  (`main.tex:731-733`) for machine `i`'s job set, recalling
  `Cslib.GameTheory.Scheduling.Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`.
* `Papers.arxiv_2209_04058.monotonicityApplication_eq_of_card_eq_two`: full-allocation equality
  `x' = x` when `Fintype.card Machine = 2`.
* `Papers.arxiv_2209_04058.monotonicityApplication_full_alloc_counterexample`: 3-machine DSIC
  counterexample to literal `x' = x` when `Fintype.card Machine ≥ 3`.
* `Papers.arxiv_2209_04058.no_bounded_robustness_of_one_consistent`: Section 6 Theorem
  (`main.tex:735-737`), proving that for any `2 ≤ |Machine|` and `2 ≤ |Job|`, no deterministic
  strategyproof scheduling mechanism with `1`-consistency on strictly positive profiles can achieve
  any finite robustness `β`.
* `Papers.arxiv_2209_04058.one_consistent_and_one_robust_of_subsingleton_machine`,
  `Papers.arxiv_2209_04058.one_consistent_and_one_robust_of_subsingleton_job`: boundary
  sharpness showing both `2 ≤ |Machine|` and `2 ≤ |Job|` are necessary.
* `Papers.arxiv_2209_04058.joint_nonvacuity_witness`: concrete intended-domain non-vacuity
  witness on `Fin 4` machines and `Fin 4` jobs for the main mechanisms and theorems.
-/

public section

namespace Papers.arxiv_2209_04058

open Cslib.GameTheory.Scheduling

/-! ### Lemma `lem:monotonicityapplication` ([CKV07], `main.tex:731-733`) -/

section MonotonicityApplication

variable {Machine Job : Type*} [Fintype Job] [DecidableEq Machine]

/-- **Lemma (`lem:monotonicityapplication`, `main.tex:731-733`, [CKV07], machine-`i` invariance)**:
recalled directly from `Cslib.GameTheory.Scheduling.Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`.
If `M` is DSIC on `D` and machine `i` strictly decreases its processing times on jobs assigned to
`i` and strictly increases them on jobs not assigned to `i`, machine `i` receives the exact same
set of jobs. -/
theorem monotonicityApplication_machine {M : Mechanism Machine Job}
    {D : Machine → Set (Job → ℝ)} (hM : M.IsDSICOn D) {i : Machine} {b : Machine → Job → ℝ}
    {r r' : Job → ℝ} (hb : ∀ k, b k ∈ D k) (hr : r ∈ D i) (hr' : r' ∈ D i)
    (hdec : ∀ j, M.alloc (Function.update b i r) j = i → r' j < r j)
    (hinc : ∀ j, M.alloc (Function.update b i r) j ≠ i → r j < r' j) (j : Job) :
    M.alloc (Function.update b i r') j = i ↔ M.alloc (Function.update b i r) j = i :=
  hM.alloc_eq_iff_of_lt_of_gt hb hr hr' hdec hinc j

/-- **Lemma (`lem:monotonicityapplication`, full allocation equality for `n = 2`)**:
when there are exactly `2` machines (`Fintype.card Machine = 2`), invariance of machine `i`'s job
set implies full schedule equality `x' = x`. -/
theorem monotonicityApplication_eq_of_card_eq_two [Fintype Machine]
    (hcard : Fintype.card Machine = 2) {M : Mechanism Machine Job}
    {D : Machine → Set (Job → ℝ)} (hM : M.IsDSICOn D) {i : Machine} {b : Machine → Job → ℝ}
    {r r' : Job → ℝ} (hb : ∀ k, b k ∈ D k) (hr : r ∈ D i) (hr' : r' ∈ D i)
    (hdec : ∀ j, M.alloc (Function.update b i r) j = i → r' j < r j)
    (hinc : ∀ j, M.alloc (Function.update b i r) j ≠ i → r j < r' j) :
    M.alloc (Function.update b i r') = M.alloc (Function.update b i r) := by
  funext j
  have hiff := hM.alloc_eq_iff_of_lt_of_gt hb hr hr' hdec hinc j
  by_cases hi : M.alloc (Function.update b i r) j = i
  · exact (hiff.mpr hi).trans hi.symm
  · have hi' : M.alloc (Function.update b i r') j ≠ i := mt hiff.mp hi
    have hcard_erase : (Finset.univ.erase i).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, hcard]
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard_erase
    have hmem1 : M.alloc (Function.update b i r) j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩
    have hmem2 : M.alloc (Function.update b i r') j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hi', Finset.mem_univ _⟩
    rw [hk, Finset.mem_singleton] at hmem1 hmem2
    exact hmem2.trans hmem1.symm

/-- **Counterexample to literal full-allocation equality `x' = x` in Lemma
`lem:monotonicityapplication` (`main.tex:731-733`) for `n = 3` machines**: a globally DSIC
mechanism on `Fin 3` machines and `Fin 1` job never allocates to machine `0` (so machine `0`'s
allocation is unchanged and its utility is identically `0`), while using machine `0`'s bid to
switch job `0` between machines `1` and `2`. -/
theorem monotonicityApplication_full_alloc_counterexample :
    ∃ (M : Mechanism (Fin 3) (Fin 1)) (b : Fin 3 → Fin 1 → ℝ) (r r' : Fin 1 → ℝ),
      M.IsDSIC ∧
      IsPositiveProfile (Function.update b 0 r) ∧
      IsPositiveProfile (Function.update b 0 r') ∧
      (∀ j, M.alloc (Function.update b 0 r) j = 0 → r' j < r j) ∧
      (∀ j, M.alloc (Function.update b 0 r) j ≠ 0 → r j < r' j) ∧
      M.alloc (Function.update b 0 r') ≠ M.alloc (Function.update b 0 r) := by
  classical
  let M : Mechanism (Fin 3) (Fin 1) :=
    { alloc := fun p _ ↦ if p 0 0 ≤ 2 then 1 else 2
      pay := fun _ _ ↦ 0 }
  have hdsic : M.IsDSIC := by
    intro i p row
    fin_cases i
    · -- Machine `0` never receives job `0`, so its load and utility are always `0`.
      have h0 : ∀ q : Fin 3 → Fin 1 → ℝ, rowLoad (0 : Fin 3) row (M.alloc q) = 0 := fun q ↦ by
        simp only [rowLoad, M]
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have h := (Finset.mem_filter.mp hj).2
        split_ifs at h <;> exact absurd h (by decide)
      change M.utility 0 row (Function.update p 0 row) ≥ M.utility 0 row p
      rw [Mechanism.utility, Mechanism.utility, h0, h0]
    · -- Machine `1`'s report does not change `p 0 0`, hence does not change `M.alloc`.
      simp [Mechanism.utility, M]
    · -- Machine `2`'s report does not change `p 0 0`, hence does not change `M.alloc`.
      simp [Mechanism.utility, M]
  let b : Fin 3 → Fin 1 → ℝ := fun _ _ ↦ 1
  let r : Fin 1 → ℝ := fun _ ↦ 1
  let r' : Fin 1 → ℝ := fun _ ↦ 3
  refine ⟨M, b, r, r', hdsic, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> simp [b, r]
  · intro i j
    fin_cases i <;> norm_num [b, r']
  · intro j hj
    dsimp only [M] at hj
    split_ifs at hj <;> exact absurd hj (by decide)
  · intro j _
    norm_num [r, r']
  · intro heq
    have h0 := congrFun heq 0
    simp only [M, Function.update_self, r, r'] at h0
    norm_num at h0

end MonotonicityApplication

/-! ### Section 6 Theorem: `1`-Consistency Implies Unbounded Robustness -/

section Impossibility

variable {Machine Job : Type*} [Fintype Machine] [Nonempty Machine] [DecidableEq Machine]
  [Fintype Job]

/-- **Section 6 Theorem (`main.tex:735-737`)**: for any `2 ≤ |Machine|` and `2 ≤ |Job|`, no
deterministic scheduling mechanism with predictions that is strategyproof and `1`-consistent on
strictly positive profiles can achieve any bounded robustness `β`. -/
theorem no_bounded_robustness_of_one_consistent
    (hmach : 2 ≤ Fintype.card Machine) (hjob : 2 ≤ Fintype.card Job)
    (PM : PredictionMechanism Machine Job)
    (hsp : PM.IsStrategyproofOn (fun _ ↦ posRowDomain Job))
    (hcons : PM.IsConsistentOn IsPositiveProfile 1) (β : ℝ) :
    ¬ PM.IsRobustOn IsPositiveProfile β := by
  classical
  intro hrob
  set m := Fintype.card Job
  let B : ℝ := max β 1
  have hB_ge1 : 1 ≤ B := le_max_right β 1
  have hβ_le_B : β ≤ B := le_max_left β 1
  let K : ℝ := 4 * B + 4
  have hK_ge : 8 ≤ K := by dsimp [K]; linarith
  let L : ℝ := 10 * K
  let δ : ℝ := 1 / (4 * ((m : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hmδ_lt : (m : ℝ) * δ < 1 / 4 := by
    have hden : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    calc (m : ℝ) * δ = (1 / 4 : ℝ) * ((m : ℝ) / ((m : ℝ) + 1)) := by
          dsimp [δ]; rw [one_div, mul_inv, div_eq_mul_inv]; ring
      _ < (1 / 4 : ℝ) * 1 := mul_lt_mul_of_pos_left ((div_lt_one hden).mpr (by linarith))
            (by norm_num)
      _ = 1 / 4 := mul_one _
  have hδ_lt : δ < 1 / 4 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith
  let eM := (Fintype.equivFin Machine).symm
  let i₀ : Machine := eM ⟨0, by omega⟩
  let i₁ : Machine := eM ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val (eM.injective h)
    dsimp at this; omega
  let eJ := (Fintype.equivFin Job).symm
  let j₀ : Job := eJ ⟨0, by omega⟩
  let j₁ : Job := eJ ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg Fin.val (eJ.injective h)
    dsimp at this; omega
  let extra : Finset Job := Finset.univ.filter fun j ↦ j ≠ j₀ ∧ j ≠ j₁
  have hextra_card : (extra.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast extra.card_le_univ
  have hextraδ_lt : (extra.card : ℝ) * δ < 1 / 4 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hextra_card hδ_pos.le) hmδ_lt
  -- Predicted (= initial actual) strictly positive instance `pHat` modeled on Figure 1 (left).
  let pHat : Machine → Job → ℝ := fun i j ↦
    if j = j₀ then
      if i = i₀ then K else L
    else if j = j₁ then
      if i = i₀ then 1 else if i = i₁ then K - (extra.card : ℝ) * δ else L
    else
      if i = i₁ then δ else L
  have hpHat_pos : IsPositiveProfile pHat := fun i j ↦ by
    dsimp only [pHat]; split_ifs <;> linarith
  -- `optMakespan pHat ≤ K` by assigning `j₀ ↦ i₀`, `j₁ ↦ i₁`, and extra jobs to `i₁`.
  have hopt_pHat : optMakespan pHat ≤ K := by
    let σ₀ : Job → Machine := fun j ↦ if j = j₀ then i₀ else i₁
    refine (optMakespan_le_makespan pHat σ₀).trans (makespan_le_iff.mpr fun i ↦ ?_)
    rw [load_eq_sum_assignedJobs]
    by_cases hi0 : i = i₀
    · subst hi0
      have hflt : assignedJobs σ₀ i₀ = {j₀} := by
        ext j; simp only [mem_assignedJobs, Finset.mem_singleton, σ₀]
        split_ifs with h
        · simp [h]
        · exact ⟨fun heq ↦ absurd heq.symm hi₀₁, fun heq ↦ absurd heq h⟩
      rw [hflt, Finset.sum_singleton]
      simp [pHat]
    · by_cases hi1 : i = i₁
      · subst hi1
        have hflt : assignedJobs σ₀ i₁ = insert j₁ extra := by
          ext j; simp only [mem_assignedJobs, extra, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, σ₀]
          split_ifs with h
          · refine ⟨fun heq ↦ absurd heq hi₀₁, ?_⟩
            rintro (heq | ⟨h0, _⟩)
            · exact absurd heq (h ▸ hj₀₁)
            · exact absurd h h0
          · simp only [true_iff]
            by_cases h1 : j = j₁
            · left; exact h1
            · right; exact ⟨h, h1⟩
        have hj1_not : j₁ ∉ extra := by simp [extra]
        rw [hflt, Finset.sum_insert hj1_not]
        have hp1 : pHat i₁ j₁ = K - (extra.card : ℝ) * δ := by simp [pHat, hj₀₁.symm, hi₀₁.symm]
        have hpe : ∀ j ∈ extra, pHat i₁ j = δ := fun j hj ↦ by
          obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hj).2
          simp [pHat, h0, h1]
        rw [hp1, Finset.sum_congr rfl hpe, Finset.sum_const, nsmul_eq_mul]
        linarith
      · have hempty : assignedJobs σ₀ i = ∅ := by
          ext j; simp only [mem_assignedJobs, Finset.notMem_empty, iff_false, σ₀]
          split_ifs <;> intro h <;> [exact hi0 h.symm; exact hi1 h.symm]
        rw [hempty, Finset.sum_empty]
        linarith
  -- By `1`-consistency, `σ = (PM pHat).alloc pHat` assigns `j₀` to `i₀` and no other job to `i₀`.
  set σ := (PM pHat).alloc pHat
  have hms_hat : makespan pHat σ ≤ K := by
    have := hcons pHat hpHat_pos
    linarith
  have hσ_j₀ : σ j₀ = i₀ := by
    by_contra hne
    have hL : L ≤ makespan pHat σ := by
      have hv : pHat (σ j₀) j₀ = L := by simp [pHat, hne]
      rw [← hv]
      exact entry_le_makespan hpHat_pos.isNonnegProfile σ j₀
    linarith
  have hσ_j₁ : σ j₁ ≠ i₀ := by
    intro h1
    have hsub : ({j₀, j₁} : Finset Job) ⊆ assignedJobs σ i₀ := by
      intro j hj
      rw [mem_assignedJobs]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact hσ_j₀
      · rw [Finset.mem_singleton.mp hj']; exact h1
    have hload : K + 1 ≤ load pHat σ i₀ := by
      rw [load_eq_sum_assignedJobs]
      calc K + 1 = pHat i₀ j₀ + pHat i₀ j₁ := by simp [pHat, hj₀₁.symm]
        _ = ∑ j ∈ ({j₀, j₁} : Finset Job), pHat i₀ j := (Finset.sum_pair hj₀₁).symm
        _ ≤ ∑ j ∈ assignedJobs σ i₀, pHat i₀ j :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ (hpHat_pos i₀ j).le
    linarith [load_le_makespan pHat σ i₀]
  have hσ_extra : ∀ j, j ≠ j₀ → j ≠ j₁ → σ j ≠ i₀ := by
    intro j h0 h1 heq
    have hL : L ≤ makespan pHat σ := by
      have hv : pHat (σ j) j = L := by simp [pHat, h0, h1, heq, hi₀₁]
      rw [← hv]
      exact entry_le_makespan hpHat_pos.isNonnegProfile σ j
    linarith
  -- Perturb machine `i₀`'s row to `row'`: strictly decrease on `j₀`, strictly increase elsewhere.
  let row' : Job → ℝ := fun j ↦
    if j = j₀ then δ else if j = j₁ then 3 / 2 else L + 1
  have hrow'_pos : row' ∈ posRowDomain Job := fun j ↦ by
    dsimp only [row']; split_ifs <;> linarith
  let p' : Machine → Job → ℝ := Function.update pHat i₀ row'
  have hp'_pos : IsPositiveProfile p' := fun i j ↦ by
    rcases eq_or_ne i i₀ with rfl | hne
    · simpa [p'] using hrow'_pos j
    · simpa [p', Function.update_of_ne hne] using hpHat_pos i j
  have hdec : ∀ j, (PM pHat).alloc (Function.update pHat i₀ (pHat i₀)) j = i₀ →
      row' j < pHat i₀ j := by
    simp only [Function.update_eq_self]
    intro j hj
    have hjeq : j = j₀ := by
      by_contra hne0
      by_cases h1 : j = j₁
      · exact hσ_j₁ (h1 ▸ hj)
      · exact hσ_extra j hne0 h1 hj
    subst hjeq
    simp only [row', pHat, ↓reduceIte]
    linarith
  have hinc : ∀ j, (PM pHat).alloc (Function.update pHat i₀ (pHat i₀)) j ≠ i₀ →
      pHat i₀ j < row' j := by
    simp only [Function.update_eq_self]
    intro j hj
    have hne0 : j ≠ j₀ := fun h ↦ hj (h ▸ hσ_j₀)
    by_cases h1 : j = j₁
    · subst h1
      simp only [row', pHat, hne0, ↓reduceIte]
      norm_num
    · simp only [row', pHat, hne0, h1, ↓reduceIte, hi₀₁]
      linarith
  -- By task-set invariance (`alloc_eq_iff_of_lt_of_gt`), `σ'` cannot assign `j₁` to `i₀`.
  set σ' := (PM pHat).alloc p'
  have hσ'_j₁ : σ' j₁ ≠ i₀ := by
    have hiff := (hsp pHat hpHat_pos).alloc_eq_iff_of_lt_of_gt
      (i := i₀) (b := pHat) (r := pHat i₀) (r' := row')
      hpHat_pos (hpHat_pos i₀) hrow'_pos hdec hinc j₁
    simp only [Function.update_eq_self] at hiff
    exact mt hiff.mp hσ_j₁
  -- Hence `makespan p' σ' ≥ K - 1 / 4`.
  have hms_p' : K - 1 / 4 ≤ makespan p' σ' := by
    have hval : K - 1 / 4 ≤ p' (σ' j₁) j₁ := by
      have hp'_eq : p' (σ' j₁) j₁ = pHat (σ' j₁) j₁ := by
        simp [p', Function.update_of_ne hσ'_j₁]
      rw [hp'_eq]
      dsimp only [pHat]
      simp only [hj₀₁.symm, ↓reduceIte, hσ'_j₁]
      split_ifs <;> linarith
    exact hval.trans (entry_le_makespan hp'_pos.isNonnegProfile σ' j₁)
  -- Meanwhile, `optMakespan p' ≤ 2` (put `j₀, j₁` on `i₀` and extra jobs on `i₁`).
  have hopt_p' : optMakespan p' ≤ 2 := by
    let σOpt : Job → Machine := fun j ↦ if j = j₀ ∨ j = j₁ then i₀ else i₁
    refine (optMakespan_le_makespan p' σOpt).trans (makespan_le_iff.mpr fun i ↦ ?_)
    rw [load_eq_sum_assignedJobs]
    by_cases hi0 : i = i₀
    · subst hi0
      have hflt : assignedJobs σOpt i₀ = {j₀, j₁} := by
        ext j; simp only [mem_assignedJobs, Finset.mem_insert, Finset.mem_singleton, σOpt]
        split_ifs with h
        · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
        · exact ⟨fun heq ↦ absurd heq.symm hi₀₁, fun hor ↦ absurd hor h⟩
      rw [hflt, Finset.sum_pair hj₀₁]
      simp only [p', Function.update_self, row', ↓reduceIte, hj₀₁.symm]
      linarith
    · by_cases hi1 : i = i₁
      · subst hi1
        have hflt : assignedJobs σOpt i₁ = extra := by
          ext j; simp only [mem_assignedJobs, extra, Finset.mem_filter, Finset.mem_univ, true_and,
            σOpt]
          split_ifs with h
          · exact ⟨fun heq ↦ absurd heq hi₀₁, fun ⟨h0, h1⟩ ↦ by tauto⟩
          · push Not at h
            simp [h]
        rw [hflt]
        have hpe : ∀ j ∈ extra, p' i₁ j = δ := fun j hj ↦ by
          obtain ⟨h0, h1⟩ := (Finset.mem_filter.mp hj).2
          simp [p', Function.update_of_ne hi₀₁.symm, pHat, h0, h1]
        rw [Finset.sum_congr rfl hpe, Finset.sum_const, nsmul_eq_mul]
        linarith
      · have hempty : assignedJobs σOpt i = ∅ := by
          ext j; simp only [mem_assignedJobs, Finset.notMem_empty, iff_false, σOpt]
          split_ifs <;> intro h <;> [exact hi0 h.symm; exact hi1 h.symm]
        rw [hempty, Finset.sum_empty]
        norm_num
  -- Derive contradiction with `β`-robustness.
  have hbound : makespan p' σ' ≤ β * optMakespan p' := hrob p' pHat hp'_pos hpHat_pos
  have hβ_bound : β * optMakespan p' ≤ 2 * B := by
    calc β * optMakespan p' ≤ B * optMakespan p' :=
          mul_le_mul_of_nonneg_right hβ_le_B (optMakespan_nonneg hp'_pos.isNonnegProfile)
      _ ≤ B * 2 := mul_le_mul_of_nonneg_left hopt_p' (by linarith)
      _ = 2 * B := mul_comm B 2
  linarith

end Impossibility

section BoundarySharpness

variable {Machine Job : Type*} [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
  [Fintype Job]

/-- **Boundary sharpness (`|Machine| = 1`)**: when `[Subsingleton Machine]`, the constant
prediction-ignoring `minWorkMechanism` is strategyproof, `1`-consistent, and `1`-robust on all
nonnegative profiles. -/
theorem one_consistent_and_one_robust_of_subsingleton_machine [Subsingleton Machine] :
    PredictionMechanism.IsStrategyproof (fun _ ↦ (minWorkMechanism : Mechanism Machine Job)) ∧
      PredictionMechanism.IsConsistentOn (fun _ ↦ (minWorkMechanism : Mechanism Machine Job))
        IsNonnegProfile 1 ∧
      PredictionMechanism.IsRobustOn (fun _ ↦ (minWorkMechanism : Mechanism Machine Job))
        IsNonnegProfile 1 := by
  refine ⟨fun _ ↦ minWorkMechanism_isDSIC, fun p _ ↦ ?_, fun p _ _ _ ↦ ?_⟩
  · rw [one_mul]
    exact (makespan_eq_optMakespan_of_subsingleton_machine p _).le
  · rw [one_mul]
    exact (makespan_eq_optMakespan_of_subsingleton_machine p _).le

/-- **Boundary sharpness (`|Job| ≤ 1`)**: when `[Subsingleton Job]`, the constant
prediction-ignoring `minWorkMechanism` is strategyproof, `1`-consistent, and `1`-robust on all
nonnegative profiles. -/
theorem one_consistent_and_one_robust_of_subsingleton_job [Subsingleton Job] :
    PredictionMechanism.IsStrategyproof (fun _ ↦ (minWorkMechanism : Mechanism Machine Job)) ∧
      PredictionMechanism.IsConsistentOn (fun _ ↦ (minWorkMechanism : Mechanism Machine Job))
        IsNonnegProfile 1 ∧
      PredictionMechanism.IsRobustOn (fun _ ↦ (minWorkMechanism : Mechanism Machine Job))
        IsNonnegProfile 1 := by
  refine ⟨fun _ ↦ minWorkMechanism_isDSIC, fun p hp ↦ ?_, fun p _ hp _ ↦ ?_⟩
  · rw [one_mul]
    exact (makespan_minWorkAlloc_eq_optMakespan_of_subsingleton_job hp).le
  · rw [one_mul]
    exact (makespan_minWorkAlloc_eq_optMakespan_of_subsingleton_job hp).le

end BoundarySharpness

/-! ### Joint-hypothesis non-vacuity witness on non-degenerate `Fin 4` instances -/

section NonVacuity

/-- **Joint-hypothesis non-vacuity witness**: on `Machine = Fin 4`, `Job = Fin 4`,
`γ = 1 / 2 ∈ (0, 4 / 2 - 1)`, `η̄ = 2 ≥ 1`, and `algo = optSchedule` (`α = 1`), all standing
hypotheses of `simpleScaledGreedy_main`, `scaledGreedy_main`, `errorTolerantScaledGreedy_main`,
and `no_bounded_robustness_of_one_consistent` are simultaneously inhabited on concrete
non-degenerate strictly positive processing-time matrices `p, p̂` with `η(p, p̂) ≤ 2`. -/
theorem joint_nonvacuity_witness :
    ∃ (p pHat : Fin 4 → Fin 4 → ℝ),
      IsPositiveProfile p ∧
      IsPositiveProfile pHat ∧
      IsApproxSchedulingAlg (optSchedule (Machine := Fin 4) (Job := Fin 4))
        IsPositiveProfile 1 ∧
      0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < (Fintype.card (Fin 4) : ℝ) / 2 - 1 ∧
      (1 : ℝ) ≤ 2 ∧
      predictionError p pHat ≤ 2 ∧
      makespan p ((scaledGreedyMechanism optSchedule (1 / 2) pHat).alloc p) ≤
        (1 + 1 / (1 / 2 : ℝ)) * (Fintype.card (Fin 4) : ℝ) * optMakespan p ∧
      makespan p ((errorTolerantScaledGreedyMechanism optSchedule (1 / 2) 2 pHat).alloc p) ≤
        (2 + (1 / 2 : ℝ)) * 1 * (predictionError p pHat) ^ 2 * optMakespan p := by
  let pHat : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 1 else 3
  let p : Fin 4 → Fin 4 → ℝ := fun i j ↦ if i = j then 2 else 3
  have hp_pos : IsPositiveProfile p := fun i j ↦ by dsimp only [p]; split_ifs <;> norm_num
  have hpHat_pos : IsPositiveProfile pHat := fun i j ↦ by dsimp only [pHat]; split_ifs <;> norm_num
  have herr : predictionError p pHat ≤ 2 := by
    rw [predictionError_le_iff (by norm_num)]
    intro i j
    dsimp only [p, pHat]
    split_ifs <;> norm_num
  have hsg := (scaledGreedy_main (Machine := Fin 4) (Job := Fin 4)
    (optSchedule_isApprox IsPositiveProfile) (γ := 1 / 2) (by norm_num)).2.2
    p pHat hp_pos hpHat_pos
  have het := (errorTolerantScaledGreedy_main (Machine := Fin 4) (Job := Fin 4)
    (optSchedule_isApprox IsPositiveProfile) (γ := 1 / 2) (ηBar := 2)
    (by norm_num) (by norm_num)).2.1 p pHat hp_pos hpHat_pos herr
  exact ⟨p, pHat, hp_pos, hpHat_pos, optSchedule_isApprox IsPositiveProfile,
    by norm_num, by norm_num, by norm_num, herr, hsg, het⟩

end NonVacuity

end Papers.arxiv_2209_04058
