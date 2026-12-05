module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Péter Györgyi, Tamás Kis, Tímea Tamási, "An
   online joint replenishment problem combined with single machine scheduling",
   arXiv:2208.02748 (v1), https://arxiv.org/abs/2208.02748v1, DOI:
   https://doi.org/10.1007/s10878-023-01064-z. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_02748.Defs
public import Papers.arxiv_2208_02748.OfflineOptimum

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Algorithm 1 and Structural Properties (`arXiv:2208.02748`, Section 4)

Formalization of Algorithm 1 (`alg:online_2comp_new`), its causal time-stepping simulation, exact
block characterization, Proposition 4 (`prop:alg_ith_repl`), Proposition 5 (`prop:tau_i_diff`),
and Section 4 counterexamples and repairs from Györgyi, Kis, and Tamási,
*An online joint replenishment problem combined with single machine scheduling*
(`arXiv:2208.02748v1`).

## Main declarations

- **Batch scheduling and simulation**: `batchStartTime`, `batchMaxFlowTime`,
  `batchMaxFlowTime_eq_sub_min'`, `alg1SimLoop`, `alg1Sim`, `alg1Sim_eq_of_isNonneg`.
- **Online algorithm and block API**: `alg1`, `alg1ReplenishmentTime`, `alg1FirstJob`,
  `alg1Block`, `alg1_numReplenishments`, `alg1ReplenishmentTime_eq`, `alg1FirstJob_strictMono`,
  `alg1FirstJob_sub_ge`, `alg1Block_eq_filter_Icc`.
- **Section 4 propositions and repairs**: `alg_ith_block_finish_lt_next_repl`,
  `not_alg1_repl_diff_strictMono`, `alg1PrefixInput`, `alg1_prefix_maxFlowTime`,
  `alg1_prefix_cost`, `alg1_maxFlowTime`, `alg1_cost`, `alg1ReplenishmentTime_diff`,
  `alg1ReplenishmentTime_zero_sub`, `alg1ReplenishmentTime_zero_ge`,
  `not_alg1_repl_diff_first`.

## Source correspondence

- `alg1Sim`, `alg1`, `alg1ReplenishmentTime`, `alg1Block`, and `alg1FirstJob`: Section 4,
  `\label{alg:online_2comp_new}`.
- `alg_ith_block_finish_lt_next_repl` and `not_alg1_repl_diff_strictMono`: Section 4, line 594
  observation after `\label{alg:online_2comp_new}`.
- `alg1_prefix_maxFlowTime`, `alg1_prefix_cost`, `alg1_maxFlowTime`, and `alg1_cost`: Section 4,
  `\label{prop:alg_ith_repl}`.
- `alg1ReplenishmentTime_diff`, `alg1ReplenishmentTime_zero_sub`,
  `alg1ReplenishmentTime_zero_ge`, and `not_alg1_repl_diff_first`: Section 4,
  `\label{prop:tau_i_diff}`.

## Formalization notes

- **Line 594 (`\label{alg:online_2comp_new}` observation, `arXiv:2208.02748v1`, Section 4)**: The
  statement `τ_{i+1} - τ_i > τ_i - τ_{i-1}` fails in general, even when `1 ≤ I.minReleaseDate`
  (for `I = {1, 10, 12}`, `K = 1`, `τ_3 - τ_2 = 3 < 10 = τ_2 - τ_1`;
  `not_alg1_repl_diff_strictMono`). The intended property that jobs started at `τ_i` finish before
  `τ_{i+1}` holds (`alg_ith_block_finish_lt_next_repl`).
- **`\label{prop:tau_i_diff}` (`arXiv:2208.02748v1`, Section 4)**: With `τ_0 = 0`,
  the `i = 1` inequality `τ_1 - τ_0 ≥ K` fails when `r_1 = 0`, including on every `p`-regular
  input (`τ_1 - 0 = K - 1 < K`; `not_alg1_repl_diff_first`). It holds for `2 ≤ i ≤ q`
  (`alg1ReplenishmentTime_diff`), and for `i = 1` either with `τ_0 = r_1 - 1`
  (`alg1ReplenishmentTime_zero_sub`) or `r_1 ≥ 1` (`alg1ReplenishmentTime_zero_ge`).
-/

public section

namespace Papers.arxiv_2208_02748

section BatchAndSimulation

/-- Start time of job `r` when batch `B` is scheduled consecutively from `t` in increasing order
without gaps. -/
@[expose] def batchStartTime (t : ℤ) (B : Finset ℤ) (r : ℤ) : ℤ :=
  t + ((B.filter (· < r)).card : ℤ)

@[simp, grind =] theorem batchStartTime_def (t : ℤ) (B : Finset ℤ) (r : ℤ) :
    batchStartTime t B r = t + ((B.filter (· < r)).card : ℤ) := rfl

theorem batchStartTime_ge (t : ℤ) (B : Finset ℤ) (r : ℤ) : t ≤ batchStartTime t B r := by
  rw [batchStartTime_def]; exact le_add_of_nonneg_right (Int.natCast_nonneg _)

theorem batchStartTime_min' (t : ℤ) {B : Finset ℤ} (hB : B.Nonempty) :
    batchStartTime t B (B.min' hB) = t := by
  rw [batchStartTime_def, Finset.filter_eq_empty_iff.mpr fun x hx ↦ not_lt_of_ge (B.min'_le x hx)]
  simp

theorem batchStartTime_lt_add_card (t : ℤ) {B : Finset ℤ} {r : ℤ} (hr : r ∈ B) :
    batchStartTime t B r < t + (B.card : ℤ) := by
  rw [batchStartTime_def]
  have hlt : (B.filter (· < r)).card < B.card := Finset.card_lt_card
    ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨r, hr, fun hm ↦ lt_irrefl r (Finset.mem_filter.mp hm).2⟩)
  omega

theorem batchStartTime_strictMonoOn (t : ℤ) (B : Finset ℤ) :
    StrictMonoOn (batchStartTime t B) (B : Set ℤ) := by
  intro r₁ hr₁ r₂ hr₂ hlt; rw [batchStartTime_def, batchStartTime_def]
  have hsub : B.filter (· < r₁) ⊂ B.filter (· < r₂) :=
    (Finset.ssubset_iff_of_subset fun x hx ↦ by
      have hx' := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx'.1, lt_trans hx'.2 hlt⟩).mpr
      ⟨r₁, Finset.mem_filter.mpr ⟨hr₁, hlt⟩, fun hm ↦ lt_irrefl r₁ (Finset.mem_filter.mp hm).2⟩
  have hcard := Finset.card_lt_card hsub; omega

/-- Maximum flow time `F_max^u` of scheduling batch `B` consecutively from `t` in increasing
order without gap. -/
@[expose] def batchMaxFlowTime (t : ℤ) (B : Finset ℤ) : ℤ :=
  if hB : B.Nonempty then B.sup' hB (fun r ↦ batchStartTime t B r + 1 - r) else 0

theorem batchMaxFlowTime_def (t : ℤ) (B : Finset ℤ) :
    batchMaxFlowTime t B =
      if hB : B.Nonempty then B.sup' hB (fun r ↦ batchStartTime t B r + 1 - r) else 0 := rfl

theorem batchMaxFlowTime_eq_sub_min' (t : ℤ) {B : Finset ℤ} (hB : B.Nonempty) :
    batchMaxFlowTime t B = t + 1 - B.min' hB := by
  rw [batchMaxFlowTime_def, dite_eq_left hB]
  apply le_antisymm
  · refine Finset.sup'_le hB _ fun r hr ↦ ?_
    have hsub : B.filter (· < r) ⊆ Finset.Ico (B.min' hB) r := fun x hx ↦
      Finset.mem_Ico.mpr ⟨B.min'_le x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩
    have hmin_le := B.min'_le r hr
    have h1 := Int.ofNat_le.mpr (Finset.card_le_card hsub)
    rw [Int.card_Ico] at h1; rw [batchStartTime_def]; omega
  · calc t + 1 - B.min' hB = batchStartTime t B (B.min' hB) + 1 - B.min' hB := by
          rw [batchStartTime_min' t hB]
      _ ≤ B.sup' hB (fun r ↦ batchStartTime t B r + 1 - r) :=
          Finset.le_sup' (fun r ↦ batchStartTime t B r + 1 - r) (B.min'_mem hB)

/-- Explicit causal time-stepping simulation loop for `alg1`. -/
@[expose] def alg1SimLoop (I : Input) (K : ℤ) (t Fmax : ℤ) (sched : Finset ℤ)
    (st : ℤ → ℤ) (Q : Finset ℤ) : Solution :=
  if hlim : t < I.maxReleaseDate + K * (I.numJobs : ℤ) + 1 then
    let B := I.jobs.filter (fun r ↦ r ≤ t ∧ r ∉ sched)
    if hB : B.Nonempty ∧ batchMaxFlowTime t B = Fmax + K then
      let st' : ℤ → ℤ := fun r ↦ if r ∈ B then batchStartTime t B r else st r
      let Q' : Finset ℤ := insert t Q
      let sched' : Finset ℤ := sched ∪ B
      if I.jobs ⊆ sched' then ⟨st', Q', Finset.insert_nonempty t Q⟩
      else alg1SimLoop I K (t + (B.card : ℤ)) (Fmax + K) sched' st' Q'
    else alg1SimLoop I K (t + 1) Fmax sched st Q
  else if hQ : Q.Nonempty then ⟨st, Q, hQ⟩ else ⟨st, {t}, Finset.singleton_nonempty t⟩
termination_by (I.maxReleaseDate + K * (I.numJobs : ℤ) + 1 - t).toNat
decreasing_by
  · have hpos : 0 < B.card := Finset.card_pos.mpr hB.1
    exact Int.lt_toNat.mpr (by
      rcases le_or_gt 0 (I.maxReleaseDate + K * (I.numJobs : ℤ) + 1 - (t + (B.card : ℤ))) with
        h | h <;> [rw [Int.toNat_of_nonneg h]; rw [Int.toNat_of_nonpos h.le]] <;> omega)
  · exact Int.lt_toNat.mpr (by
      rcases le_or_gt 0 (I.maxReleaseDate + K * (I.numJobs : ℤ) + 1 - (t + 1)) with h | h <;>
        [rw [Int.toNat_of_nonneg h]; rw [Int.toNat_of_nonpos h.le]] <;> omega)

theorem alg1SimLoop_step (I : Input) (K : ℤ) (t Fmax : ℤ) (sched : Finset ℤ)
    (st : ℤ → ℤ) (Q : Finset ℤ) :
    alg1SimLoop I K t Fmax sched st Q =
      if t < I.maxReleaseDate + K * (I.numJobs : ℤ) + 1 then
        let B := I.jobs.filter (fun r ↦ r ≤ t ∧ r ∉ sched)
        if B.Nonempty ∧ batchMaxFlowTime t B = Fmax + K then
          let st' : ℤ → ℤ := fun r ↦ if r ∈ B then batchStartTime t B r else st r
          let Q' : Finset ℤ := insert t Q
          let sched' : Finset ℤ := sched ∪ B
          if I.jobs ⊆ sched' then ⟨st', Q', Finset.insert_nonempty t Q⟩
          else alg1SimLoop I K (t + (B.card : ℤ)) (Fmax + K) sched' st' Q'
        else alg1SimLoop I K (t + 1) Fmax sched st Q
      else if hQ : Q.Nonempty then ⟨st, Q, hQ⟩ else ⟨st, {t}, Finset.singleton_nonempty t⟩ := by
  conv_lhs => rw [alg1SimLoop]
  split_ifs <;> rfl

/-- Explicit causal time-stepping simulation of `alg1` on input `I` with replenishment cost
`K`, initialized at `t₀ = min 0 I.minReleaseDate` (which equals `0` whenever `I.IsNonneg`). -/
@[expose] def alg1Sim (K : ℤ) (I : Input) : Solution :=
  alg1SimLoop I K (min 0 I.minReleaseDate) 0 ∅ id ∅

theorem alg1Sim_def (K : ℤ) (I : Input) :
    alg1Sim K I = alg1SimLoop I K (min 0 I.minReleaseDate) 0 ∅ id ∅ := rfl

theorem alg1Sim_eq_of_isNonneg (K : ℤ) {I : Input} (h : I.IsNonneg) :
    alg1Sim K I = alg1SimLoop I K 0 0 ∅ id ∅ := by
  rw [alg1Sim_def, min_eq_left ((I.isNonneg_iff_zero_le_minReleaseDate).mp h)]

end BatchAndSimulation

section BlockEquivalence

private lemma card_filter_le_sub_add_one {S : Finset ℤ} {a b : ℤ} (hab : a ≤ b)
    (ha : ∀ x ∈ S, a ≤ x) : ((S.filter (· ≤ b)).card : ℤ) ≤ b - a + 1 := by
  have h1 := Int.ofNat_le.mpr (Finset.card_le_card (show S.filter (· ≤ b) ⊆ Finset.Icc a b from
    fun x hx ↦
      Finset.mem_Icc.mpr ⟨ha x (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩))
  rw [Int.card_Icc] at h1; omega

private lemma card_filter_gt_min_lt {rem : Finset ℤ} (hrem : rem.Nonempty) {τ : ℤ}
    (hτ : rem.min' hrem ≤ τ) : (rem.filter (τ < ·)).card < rem.card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨rem.min' hrem, rem.min'_mem hrem, fun hm ↦ not_lt_of_ge hτ (Finset.mem_filter.mp hm).2⟩)

/-- Recursive phase decomposition `(f_m, τ_m, B_m)` of `alg1`. -/
def alg1PhasesAux (K : ℤ) (m : ℕ) (rem : Finset ℤ) : List (ℤ × ℤ × Finset ℤ) :=
  if hrem : rem.Nonempty then
    let f := rem.min' hrem; let τ := f + K * ((m : ℤ) + 1) - 1
    let B := rem.filter (· ≤ τ); let rem' := rem.filter (τ < ·)
    if hlt : rem'.card < rem.card then (f, τ, B) :: alg1PhasesAux K (m + 1) rem'
    else [(f, τ, B)]
  else []
termination_by rem.card

/-- Full phase sequence `(f_m, τ_m, B_m)` of `alg1` on input `I`. -/
@[expose] def alg1Phases (K : ℤ) (I : Input) : List (ℤ × ℤ × Finset ℤ) := alg1PhasesAux K 0 I.jobs

theorem alg1Phases_def (K : ℤ) (I : Input) : alg1Phases K I = alg1PhasesAux K 0 I.jobs := rfl

private lemma alg1PhasesAux_step {K : ℤ} (hK : 1 ≤ K) (m : ℕ) {rem : Finset ℤ}
    (hrem : rem.Nonempty) :
    let f := rem.min' hrem; let τ := f + K * ((m : ℤ) + 1) - 1
    alg1PhasesAux K m rem =
      (f, τ, rem.filter (· ≤ τ)) :: alg1PhasesAux K (m + 1) (rem.filter (τ < ·)) := by
  intro f τ; have hkm : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
  have hf_le_τ : f ≤ τ := by dsimp [τ]; omega
  rw [alg1PhasesAux, dite_eq_left hrem, dite_eq_left (card_filter_gt_min_lt hrem hf_le_τ)]

private lemma alg1PhasesAux_empty (K : ℤ) (m : ℕ) : alg1PhasesAux K m ∅ = [] := by
  rw [alg1PhasesAux, dite_eq_right Finset.not_nonempty_empty]

private lemma alg1PhasesAux_length_le {K : ℤ} (hK : 1 ≤ K) (m : ℕ) (rem : Finset ℤ) :
    (alg1PhasesAux K m rem).length ≤ rem.card := by
  induction hn : rem.card using Nat.strong_induction_on generalizing m rem with
  | ind c ih =>
    by_cases hrem : rem.Nonempty
    · rw [alg1PhasesAux_step hK m hrem, List.length_cons]
      have hkm : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
      have hlt : (rem.filter (rem.min' hrem + K * ((m : ℤ) + 1) - 1 < ·)).card < c :=
        hn ▸ card_filter_gt_min_lt hrem (by omega)
      have := ih _ hlt (m + 1) _ rfl; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hrem, alg1PhasesAux_empty]; simp

private lemma alg1PhasesAux_sim_eq {I : Input} {K : ℤ} (hK : 1 ≤ K) :
    ∀ (c m : ℕ) (rem sched : Finset ℤ), rem.card = c →
      rem = I.jobs.filter (· ∉ sched) → m + rem.card ≤ I.numJobs →
      ∀ (t : ℤ) (st : ℤ → ℤ) (Q : Finset ℤ) (hrem : rem.Nonempty),
      t ≤ rem.min' hrem + K * ((m : ℤ) + 1) - 1 →
      let res := alg1SimLoop I K t (K * (m : ℤ)) sched st Q
      let ps := alg1PhasesAux K m rem
      res.replenishments = Q ∪ (ps.map (fun p ↦ p.2.1)).toFinset ∧
      (∀ r ∈ rem, ∃ p ∈ ps, r ∈ p.2.2 ∧ res.startTime r = batchStartTime p.2.1 p.2.2 r) ∧
      (∀ r, r ∉ rem → res.startTime r = st r) := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro m rem sched hc hrem_eq hm_card t st Q hrem ht
    let f := rem.min' hrem; let τ := f + K * ((m : ℤ) + 1) - 1
    let B := rem.filter (· ≤ τ); let rem' := rem.filter (τ < ·)
    have hf_le_max : f ≤ I.maxReleaseDate :=
      I.le_maxReleaseDate ((hrem_eq ▸ Finset.filter_subset _ _) (rem.min'_mem hrem))
    have hm1_le : m + 1 ≤ I.numJobs := by have := Finset.card_pos.mpr hrem; omega
    have hτ_lim : τ < I.maxReleaseDate + K * (I.numJobs : ℤ) + 1 := by
      have : K * ((m : ℤ) + 1) ≤ K * (I.numJobs : ℤ) :=
        Int.mul_le_mul_of_nonneg_left (by exact_mod_cast hm1_le) (by omega)
      dsimp [τ]; omega
    have hkm : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
    have hf_le_τ : f ≤ τ := by dsimp [τ]; omega
    have hinner : ∀ (d : ℕ) (t' : ℤ), t' ≤ τ → (τ - t').toNat = d →
        alg1SimLoop I K t' (K * (m : ℤ)) sched st Q =
          alg1SimLoop I K τ (K * (m : ℤ)) sched st Q := by
      intro d; induction d with
      | zero => intro t' ht' hd; obtain rfl : t' = τ := (by omega); rfl
      | succ d ihd =>
        intro t' ht' hd; have ht'_lt : t' < τ := by omega
        rw [alg1SimLoop_step]; simp only [lt_trans ht'_lt hτ_lim, ↓reduceIte]
        have hcond_false : ¬ ((I.jobs.filter (fun r ↦ r ≤ t' ∧ r ∉ sched)).Nonempty ∧
            batchMaxFlowTime t' (I.jobs.filter (fun r ↦ r ≤ t' ∧ r ∉ sched)) =
              K * (m : ℤ) + K) := by
          rintro ⟨hBt, hmax⟩
          have hmin_mem : (I.jobs.filter (fun r ↦ r ≤ t' ∧ r ∉ sched)).min' hBt ∈ rem := by
            have hmem := (I.jobs.filter (fun r ↦ r ≤ t' ∧ r ∉ sched)).min'_mem hBt
            rw [hrem_eq]; simp only [Finset.mem_filter] at hmem ⊢; tauto
          have := rem.min'_le _ hmin_mem
          rw [batchMaxFlowTime_eq_sub_min' t' hBt] at hmax; dsimp [τ] at ht'_lt; linarith
        simp only [hcond_false, ↓reduceIte]; exact ihd (t' + 1) (by omega) (by omega)
    rw [hinner (τ - t).toNat t ht rfl, alg1SimLoop_step]; simp only [hτ_lim, ↓reduceIte]
    have hB_eq : I.jobs.filter (fun r ↦ r ≤ τ ∧ r ∉ sched) = B := by
      dsimp only [B]; ext r; rw [hrem_eq]; simp only [Finset.mem_filter]; tauto
    have hB_ne : B.Nonempty := ⟨f, Finset.mem_filter.mpr ⟨rem.min'_mem hrem, hf_le_τ⟩⟩
    have hB_min : B.min' hB_ne = f := le_antisymm
      (B.min'_le f (Finset.mem_filter.mpr ⟨rem.min'_mem hrem, hf_le_τ⟩))
      (rem.min'_le _ (Finset.filter_subset _ _ (B.min'_mem hB_ne)))
    have hcond_true : B.Nonempty ∧ batchMaxFlowTime τ B = K * (m : ℤ) + K :=
      ⟨hB_ne, by rw [batchMaxFlowTime_eq_sub_min' τ hB_ne, hB_min]; dsimp [τ]; ring⟩
    simp only [hB_eq, hcond_true, and_self, ↓reduceIte]
    have hps_step := alg1PhasesAux_step hK m hrem
    change alg1PhasesAux K m rem = (f, τ, B) :: alg1PhasesAux K (m + 1) rem' at hps_step
    have hrem'_eq : rem' = I.jobs.filter (· ∉ sched ∪ B) := by
      dsimp only [rem', B]; ext r; simp only [Finset.mem_filter, Finset.mem_union, not_or]
      rw [hrem_eq]; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun h ↦ by omega⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h2⟩, by by_contra hle; exact h3 ⟨⟨h1, h2⟩, not_lt.mp hle⟩⟩⟩
    have hsub_iff : I.jobs ⊆ sched ∪ B ↔ rem' = ∅ := by
      rw [hrem'_eq, Finset.filter_eq_empty_iff]
      simp only [Finset.subset_iff, Finset.mem_union, not_not]
    by_cases hdone : I.jobs ⊆ sched ∪ B
    · simp only [hdone, ↓reduceIte]; rw [hps_step, hsub_iff.mp hdone, alg1PhasesAux_empty]
      have hrem_eq_B : rem = B := by
        ext r; refine ⟨fun hr ↦ ?_, fun hr ↦ Finset.filter_subset _ _ hr⟩; by_contra hnot
        have hmem : r ∈ rem' := Finset.mem_filter.mpr
          ⟨hr, by by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨hr, not_lt.mp hle⟩)⟩
        rw [hsub_iff.mp hdone] at hmem; simp at hmem
      refine ⟨?_, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
      · simp only [List.map_cons, List.map_nil, List.toFinset_cons, List.toFinset_nil]
        ext x; simp [Finset.mem_insert]
      · refine ⟨(f, τ, B), List.mem_singleton.mpr rfl, hrem_eq_B ▸ hr, ?_⟩; simp [hrem_eq_B ▸ hr]
      · have hnotB : r ∉ B := fun h ↦ hr (Finset.filter_subset _ _ h); simp [hnotB]
    · simp only [hdone, ↓reduceIte]; rw [hps_step]
      have hrem'_ne : rem'.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt hsub_iff.mpr hdone)
      have hrem'_lt : rem'.card < c := hc ▸ card_filter_gt_min_lt hrem hf_le_τ
      have hB_card_le : (B.card : ℤ) ≤ K * ((m : ℤ) + 1) := by
        have h1 := card_filter_le_sub_add_one hf_le_τ (fun x hx ↦ rem.min'_le x hx)
        dsimp [B, τ] at h1 ⊢; omega
      have hτ_lt_f' : τ < rem'.min' hrem'_ne := (Finset.mem_filter.mp (rem'.min'_mem hrem'_ne)).2
      have ht'_le : τ + (B.card : ℤ) ≤
          rem'.min' hrem'_ne + K * (((m + 1 : ℕ) : ℤ) + 1) - 1 := by push_cast; linarith
      rcases ih rem'.card hrem'_lt (m + 1) rem' (sched ∪ B) rfl hrem'_eq
        (by omega) (τ + (B.card : ℤ)) (fun r ↦ if r ∈ B then batchStartTime τ B r else st r)
        (insert τ Q) hrem'_ne ht'_le with ⟨hrep, hmem_rem', hnot_rem'⟩
      rw [show K * (m : ℤ) + K = K * ((m + 1 : ℕ) : ℤ) by push_cast; ring]
      refine ⟨by rw [hrep]; ext x; simp [Finset.mem_insert, Finset.mem_union], fun r hr ↦ ?_, ?_⟩
      · by_cases hrB : r ∈ B
        · have hrnot : r ∉ rem' := fun h ↦ by
            have := (Finset.mem_filter.mp hrB).2; have := (Finset.mem_filter.mp h).2; omega
          refine ⟨(f, τ, B), List.mem_cons_self, hrB, ?_⟩; rw [hnot_rem' r hrnot]; simp [hrB]
        · have hr' : r ∈ rem' := Finset.mem_filter.mpr
            ⟨hr, by by_contra hle; exact hrB (Finset.mem_filter.mpr ⟨hr, not_lt.mp hle⟩)⟩
          obtain ⟨p, hp_mem, hpB, hpst⟩ := hmem_rem' r hr'
          exact ⟨p, List.mem_cons_of_mem _ hp_mem, hpB, hpst⟩
      · intro r hr; have hrnot' : r ∉ rem' := fun h ↦ hr (Finset.filter_subset _ _ h)
        have hrnotB : r ∉ B := fun h ↦ hr (Finset.filter_subset _ _ h)
        rw [hnot_rem' r hrnot']; simp [hrnotB]

private lemma alg1PhasesAux_getElem_zero {K : ℤ} (hK : 1 ≤ K) (m : ℕ) {rem : Finset ℤ}
    (hrem : rem.Nonempty) (h0 : 0 < (alg1PhasesAux K m rem).length) :
    (alg1PhasesAux K m rem)[0]'h0 =
      (rem.min' hrem, rem.min' hrem + K * ((m : ℤ) + 1) - 1,
        rem.filter (· ≤ rem.min' hrem + K * ((m : ℤ) + 1) - 1)) := by
  have hstep := alg1PhasesAux_step hK m hrem
  generalize hps : alg1PhasesAux K m rem = ps at h0 hstep
  cases ps with | nil => simp at h0 | cons hd tl => cases hstep; rfl

private lemma alg1PhasesAux_getElem_succ {K : ℤ} (hK : 1 ≤ K) (m : ℕ) {rem : Finset ℤ}
    (hrem : rem.Nonempty) (i : ℕ) (hi : i + 1 < (alg1PhasesAux K m rem).length) :
    (alg1PhasesAux K m rem)[i + 1]'hi =
      (alg1PhasesAux K (m + 1) (rem.filter (rem.min' hrem + K * ((m : ℤ) + 1) - 1 < ·)))[i]'(by
        rw [alg1PhasesAux_step hK m hrem, List.length_cons, Nat.succ_lt_succ_iff] at hi
        exact hi) := by
  have hstep := alg1PhasesAux_step hK m hrem; dsimp only at hstep
  have aux : ∀ (ps : List (ℤ × ℤ × Finset ℤ)) (hps : i + 1 < ps.length)
      (heq : ps = (rem.min' hrem, rem.min' hrem + K * ((m : ℤ) + 1) - 1,
        rem.filter (· ≤ rem.min' hrem + K * ((m : ℤ) + 1) - 1)) ::
          alg1PhasesAux K (m + 1) (rem.filter (rem.min' hrem + K * ((m : ℤ) + 1) - 1 < ·))),
      ps[i + 1]'hps =
        (alg1PhasesAux K (m + 1) (rem.filter (rem.min' hrem + K * ((m : ℤ) + 1) - 1 < ·)))[i]'(by
          rw [heq, List.length_cons, Nat.succ_lt_succ_iff] at hps; exact hps) := by
    intro ps hps heq; subst heq; rfl
  exact aux _ hi hstep

private lemma alg1PhasesAux_spec {K : ℤ} (hK : 1 ≤ K) :
    ∀ (c m : ℕ) (rem : Finset ℤ), rem.card = c →
      let ps := alg1PhasesAux K m rem
      (∀ (i : ℕ) (hi : i < ps.length),
        let p := ps[i]
        p.2.1 = p.1 + K * (((m + i : ℕ) : ℤ) + 1) - 1 ∧ p.1 ≤ p.2.1 ∧
        p.2.2.Nonempty ∧ p.2.2 ⊆ rem ∧ (∀ r ∈ p.2.2, p.1 ≤ r ∧ r ≤ p.2.1) ∧
        p.1 ∈ p.2.2 ∧ (p.2.2.card : ℤ) ≤ K * (((m + i : ℕ) : ℤ) + 1)) ∧
      (∀ (i : ℕ) (hi : i + 1 < ps.length),
        ps[i].2.1 < ps[i + 1].1 ∧ ps[i].2.1 < ps[i + 1].2.1 ∧
        ps[i].1 < ps[i + 1].1 ∧ ps[i].2.1 + (ps[i].2.2.card : ℤ) < ps[i + 1].2.1) ∧
      (∀ r ∈ rem, ∃ (i : ℕ) (hi : i < ps.length), r ∈ ps[i].2.2) ∧
      (∀ (i j : ℕ) (hi : i < ps.length) (hj : j < ps.length), i ≠ j →
        Disjoint ps[i].2.2 ps[j].2.2) := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro m rem hc; by_cases hrem : rem.Nonempty
    · let f := rem.min' hrem; let τ := f + K * ((m : ℤ) + 1) - 1
      let B := rem.filter (· ≤ τ); let rem' := rem.filter (τ < ·)
      have hkm : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
      have hf_le_τ : f ≤ τ := by dsimp [τ]; omega
      have hf_mem_B : f ∈ B := Finset.mem_filter.mpr ⟨rem.min'_mem hrem, hf_le_τ⟩
      have hB_card_le : (B.card : ℤ) ≤ K * ((m : ℤ) + 1) := by
        have h1 := card_filter_le_sub_add_one hf_le_τ (fun x hx ↦ rem.min'_le x hx)
        dsimp [B, τ] at h1 ⊢; omega
      have hstep := alg1PhasesAux_step hK m hrem
      change alg1PhasesAux K m rem = (f, τ, B) :: alg1PhasesAux K (m + 1) rem' at hstep
      rcases ih rem'.card (hc ▸ card_filter_gt_min_lt hrem hf_le_τ) (m + 1) rem' rfl with
        ⟨ih1, ih2, ih3, ih4⟩
      simp only [hstep]; refine ⟨?_, ?_, ?_, ?_⟩
      · intro i hi; cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          refine ⟨by dsimp [τ], hf_le_τ, ⟨f, hf_mem_B⟩, Finset.filter_subset _ _, fun r hr ↦ ?_,
            hf_mem_B, by simpa using hB_card_le⟩
          have hr' := Finset.mem_filter.mp hr; exact ⟨rem.min'_le r hr'.1, hr'.2⟩
        | succ i =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          simp only [List.getElem_cons_succ]
          rcases ih1 i hi with ⟨h1, h2, h3, h4, h5, h6, h7⟩
          have hidx : ((m + 1 + i : ℕ) : ℤ) = ((m + (i + 1) : ℕ) : ℤ) := by push_cast; ring
          exact ⟨by rw [h1, hidx], h2, h3, h4.trans (Finset.filter_subset _ _), h5, h6,
            by simpa [hidx] using h7⟩
      · intro i hi; cases i with
        | zero =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          rcases ih1 0 hi with ⟨h1, h2, h3, h4, _⟩
          have hrem'_ne : rem'.Nonempty := ⟨h3.choose, h4 h3.choose_spec⟩
          have hτ_lt : τ < (alg1PhasesAux K (m + 1) rem')[0].1 := by
            rw [alg1PhasesAux_getElem_zero hK (m + 1) hrem'_ne hi]
            exact (Finset.mem_filter.mp (rem'.min'_mem hrem'_ne)).2
          refine ⟨hτ_lt, lt_of_lt_of_le hτ_lt h2, lt_of_le_of_lt hf_le_τ hτ_lt, ?_⟩
          have h2' : (alg1PhasesAux K (m + 1) rem')[0].2.1 =
              (alg1PhasesAux K (m + 1) rem')[0].1 + K * ((m : ℤ) + 2) - 1 := by
            rw [h1]; push_cast; ring
          linarith
        | succ i =>
          simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
          simp only [List.getElem_cons_succ]; exact ih2 i hi
      · intro r hr; by_cases hrτ : r ≤ τ
        · exact ⟨0, by simp, Finset.mem_filter.mpr ⟨hr, hrτ⟩⟩
        · obtain ⟨i, hi, hri⟩ := ih3 r (Finset.mem_filter.mpr ⟨hr, not_le.mp hrτ⟩)
          exact ⟨i + 1, by simp [hi], hri⟩
      · have hdisj0 : ∀ j (hj : j < (alg1PhasesAux K (m + 1) rem').length),
            Disjoint B (alg1PhasesAux K (m + 1) rem')[j].2.2 := fun j hj ↦
          Finset.disjoint_left.mpr fun r hrB hrj ↦ by
            have := (Finset.mem_filter.mp hrB).2
            have := (Finset.mem_filter.mp ((ih1 j hj).2.2.2.1 hrj)).2; omega
        intro i j hi hj hne; cases i with
        | zero => cases j with
          | zero => exact absurd rfl hne
          | succ j =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_zero,
              List.getElem_cons_succ] at hj ⊢; exact hdisj0 j hj
        | succ i => cases j with
          | zero =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_zero,
              List.getElem_cons_succ] at hi ⊢; exact (hdisj0 i hi).symm
          | succ j =>
            simp only [List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ] at hi hj ⊢
            exact ih4 i j hi hj (Nat.succ_ne_succ_iff.mp hne)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hrem; simp [alg1PhasesAux_empty]

private lemma alg1PhasesAux_prefix_agree {K : ℤ} (hK : 1 ≤ K) {T : ℤ} :
    ∀ (c m : ℕ) (rem₁ rem₂ : Finset ℤ), rem₁.card = c →
      rem₁.filter (· ≤ T) = rem₂.filter (· ≤ T) →
      ∀ (i : ℕ) (hi₁ : i < (alg1PhasesAux K m rem₁).length),
        (alg1PhasesAux K m rem₁)[i].2.1 ≤ T →
          ∃ (hi₂ : i < (alg1PhasesAux K m rem₂).length),
            (alg1PhasesAux K m rem₁)[i] = (alg1PhasesAux K m rem₂)[i] := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro m rem₁ rem₂ hc hfilt i hi₁ hτ₁; by_cases hrem₁ : rem₁.Nonempty
    · let f₁ := rem₁.min' hrem₁; let τ₁ := f₁ + K * ((m : ℤ) + 1) - 1
      let B₁ := rem₁.filter (· ≤ τ₁); let rem₁' := rem₁.filter (τ₁ < ·)
      have hkm : 1 ≤ K * ((m : ℤ) + 1) := by nlinarith
      have hf₁_le_τ₁ : f₁ ≤ τ₁ := by dsimp [τ₁]; omega
      have hτ₁_le_T : τ₁ ≤ T := by
        have hmono := (alg1PhasesAux_spec hK c m rem₁ hc).2.1
        have hle : ∀ k (hk : k < (alg1PhasesAux K m rem₁).length),
            τ₁ ≤ (alg1PhasesAux K m rem₁)[k].2.1 := by
          intro k; induction k with
          | zero => intro hk; rw [alg1PhasesAux_getElem_zero hK m hrem₁ hk]
          | succ k ihk =>
            intro hk; exact le_trans (ihk (Nat.lt_of_succ_lt hk)) (le_of_lt (hmono k hk).2.1)
        exact le_trans (hle i hi₁) hτ₁
      have hf₁_mem₂ : f₁ ∈ rem₂ := by
        have hf : f₁ ∈ rem₁.filter (· ≤ T) :=
          Finset.mem_filter.mpr ⟨rem₁.min'_mem hrem₁, le_trans hf₁_le_τ₁ hτ₁_le_T⟩
        rw [hfilt] at hf; exact (Finset.mem_filter.mp hf).1
      have hrem₂ : rem₂.Nonempty := ⟨f₁, hf₁_mem₂⟩
      have hf_eq : rem₂.min' hrem₂ = f₁ := by
        apply le_antisymm (rem₂.min'_le f₁ hf₁_mem₂)
        have hf : rem₂.min' hrem₂ ∈ rem₂.filter (· ≤ T) := Finset.mem_filter.mpr
          ⟨rem₂.min'_mem hrem₂, le_trans (rem₂.min'_le f₁ hf₁_mem₂) (le_trans hf₁_le_τ₁ hτ₁_le_T)⟩
        rw [← hfilt] at hf; exact rem₁.min'_le _ (Finset.mem_filter.mp hf).1
      have hB_eq : B₁ = rem₂.filter (· ≤ τ₁) := by
        ext r; simp only [B₁, Finset.mem_filter]
        refine ⟨fun ⟨hr₁, hrτ⟩ ↦ ?_, fun ⟨hr₂, hrτ⟩ ↦ ?_⟩
        · have hf : r ∈ rem₁.filter (· ≤ T) := Finset.mem_filter.mpr ⟨hr₁, le_trans hrτ hτ₁_le_T⟩
          rw [hfilt] at hf; exact ⟨(Finset.mem_filter.mp hf).1, hrτ⟩
        · have hf : r ∈ rem₂.filter (· ≤ T) := Finset.mem_filter.mpr ⟨hr₂, le_trans hrτ hτ₁_le_T⟩
          rw [← hfilt] at hf; exact ⟨(Finset.mem_filter.mp hf).1, hrτ⟩
      have hstep₂ : alg1PhasesAux K m rem₂ =
          (f₁, τ₁, rem₂.filter (· ≤ τ₁)) :: alg1PhasesAux K (m + 1) (rem₂.filter (τ₁ < ·)) := by
        have h := alg1PhasesAux_step hK m hrem₂; dsimp only at h; rwa [hf_eq] at h
      cases i with
      | zero =>
        refine ⟨by rw [hstep₂]; simp, ?_⟩
        rw [alg1PhasesAux_getElem_zero hK m hrem₁ hi₁,
          alg1PhasesAux_getElem_zero hK m hrem₂ (by rw [hstep₂]; simp)]
        dsimp only [f₁, τ₁, B₁] at hf_eq hB_eq; simp [hf_eq, hB_eq]
      | succ i =>
        have hi₁' : i < (alg1PhasesAux K (m + 1) rem₁').length := by
          rw [alg1PhasesAux_step hK m hrem₁, List.length_cons, Nat.succ_lt_succ_iff] at hi₁
          exact hi₁
        have hfilt' : rem₁'.filter (· ≤ T) = (rem₂.filter (τ₁ < ·)).filter (· ≤ T) := by
          dsimp only [rem₁']; rw [Finset.filter_comm, hfilt, Finset.filter_comm]
        obtain ⟨hi₂', heq⟩ := ih rem₁'.card (hc ▸ card_filter_gt_min_lt hrem₁ hf₁_le_τ₁)
          (m + 1) rem₁' (rem₂.filter (τ₁ < ·)) rfl hfilt' i hi₁'
          (by rw [← alg1PhasesAux_getElem_succ hK m hrem₁ i hi₁]; exact hτ₁)
        have hi₂ : i + 1 < (alg1PhasesAux K m rem₂).length := by
          rw [hstep₂, List.length_cons, Nat.succ_lt_succ_iff]; exact hi₂'
        refine ⟨hi₂, ?_⟩
        rw [alg1PhasesAux_getElem_succ hK m hrem₁ i hi₁,
          alg1PhasesAux_getElem_succ hK m hrem₂ i hi₂]
        have hτ₂_eq : rem₂.min' hrem₂ + K * ((m : ℤ) + 1) - 1 = τ₁ := by rw [hf_eq]
        simpa only [hτ₂_eq] using heq
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hrem₁; simp [alg1PhasesAux_empty] at hi₁

private lemma nat_rel_of_succ {N : ℕ} {R : ℕ → ℕ → Prop}
    (htrans : ∀ {x y z}, R x y → R y z → R x z)
    (hstep : ∀ i : ℕ, i + 1 < N → R i (i + 1)) {a b : ℕ} (hb : b < N) (hab : a < b) : R a b := by
  induction b with
  | zero => omega
  | succ b ihb =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hab) with hlt | rfl
    · exact htrans (ihb (Nat.lt_of_succ_lt hb) hlt) (hstep b hb)
    · exact hstep a hb

private lemma alg1Phases_tau_strictMono {K : ℤ} (hK : 1 ≤ K) (I : Input) {a b : ℕ}
    (hb : b < (alg1Phases K I).length) (hab : a < b) :
    (alg1Phases K I)[a].2.1 < (alg1Phases K I)[b].2.1 :=
  (nat_rel_of_succ (R := fun i j ↦ ∃ (hi : i < (alg1Phases K I).length)
      (hj : j < (alg1Phases K I).length), (alg1Phases K I)[i].2.1 < (alg1Phases K I)[j].2.1)
    (fun ⟨hi, hy, h1⟩ ⟨_, hj, h2⟩ ↦ ⟨hi, hj, lt_trans h1 h2⟩)
    (fun i hi ↦ ⟨Nat.lt_of_succ_lt hi, hi,
      ((alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).2.1 i hi).2.1⟩) hb hab).2.2

private lemma alg1Sim_phases_summary {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    let sol := alg1Sim K I; let ps := alg1Phases K I
    sol.replenishments = (ps.map (fun p ↦ p.2.1)).toFinset ∧ sol.numReplenishments = ps.length ∧
    (∀ r ∈ I.jobs, ∃ (i : ℕ) (hi : i < ps.length),
      r ∈ ps[i].2.2 ∧ sol.startTime r = batchStartTime ps[i].2.1 ps[i].2.2 r) ∧
    (∀ r, r ∉ I.jobs → sol.startTime r = r) := by
  have ht0 : min 0 I.minReleaseDate ≤ I.jobs.min' I.nonempty + K * ((0 : ℕ) + 1) - 1 := by
    have : min 0 I.minReleaseDate ≤ I.minReleaseDate := min_le_right _ _
    rw [← I.minReleaseDate_def]; omega
  have hmain := alg1PhasesAux_sim_eq (I := I) hK I.jobs.card 0 I.jobs ∅ rfl (by simp)
    (by simp [Input.numJobs_def]) (min 0 I.minReleaseDate) id ∅ I.nonempty ht0
  dsimp only [alg1Sim, alg1Phases] at hmain ⊢; rw [Nat.cast_zero, mul_zero] at hmain
  rcases hmain with ⟨hrep, hmem, hnotmem⟩
  have hrep_eq : (alg1SimLoop I K (min 0 I.minReleaseDate) 0 ∅ id ∅).replenishments =
      ((alg1PhasesAux K 0 I.jobs).map (fun p ↦ p.2.1)).toFinset := by
    rw [hrep, Finset.empty_union]
  have hnodup : ((alg1PhasesAux K 0 I.jobs).map (fun p ↦ p.2.1)).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq; simp only [List.length_map, List.getElem_map] at hi hj heq
    by_contra hne; rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h12 | h21
    · exact ne_of_lt (alg1Phases_tau_strictMono hK I hj h12) heq
    · exact ne_of_gt (alg1Phases_tau_strictMono hK I hi h21) heq
  refine ⟨hrep_eq, by rw [Solution.numReplenishments_def, hrep_eq,
    List.toFinset_card_of_nodup hnodup, List.length_map], fun r hr ↦ ?_, hnotmem⟩
  obtain ⟨p, hp_mem, hrp, hst⟩ := hmem r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp_mem; exact ⟨i, hi, hrp, hst⟩

end BlockEquivalence

section Algorithm1AndAPI

private lemma alg1Phases_fst_strictMono {K : ℤ} (hK : 1 ≤ K) (I : Input) {a b : ℕ}
    (hb : b < (alg1Phases K I).length) (hab : a < b) :
    (alg1Phases K I)[a].1 < (alg1Phases K I)[b].1 :=
  (nat_rel_of_succ (R := fun i j ↦ ∃ (hi : i < (alg1Phases K I).length)
      (hj : j < (alg1Phases K I).length), (alg1Phases K I)[i].1 < (alg1Phases K I)[j].1)
    (fun ⟨hi, hy, h1⟩ ⟨_, hj, h2⟩ ↦ ⟨hi, hj, lt_trans h1 h2⟩)
    (fun i hi ↦ ⟨Nat.lt_of_succ_lt hi, hi,
      ((alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).2.1 i hi).2.2.1⟩) hb hab).2.2

private lemma alg1Phases_tau_add_card_lt {K : ℤ} (hK : 1 ≤ K) (I : Input) {a b : ℕ}
    (hb : b < (alg1Phases K I).length) (hab : a < b) :
    (alg1Phases K I)[a].2.1 + ((alg1Phases K I)[a].2.2.card : ℤ) < (alg1Phases K I)[b].2.1 := by
  have hspec := alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
  · exact (hspec.2.1 a hb).2.2.2
  · exact lt_trans (hspec.2.1 a (Nat.lt_trans hlt hb)).2.2.2
      (alg1Phases_tau_strictMono hK I hb hlt)

theorem alg1Sim_isFeasible {K : ℤ} (hK : 1 ≤ K) (I : Input) : (alg1Sim K I).IsFeasible I := by
  have hsum := alg1Sim_phases_summary hK I
  have hspec := alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl
  rw [Solution.isFeasible_iff_injOn]
  refine ⟨fun r hr ↦ ?_, fun r₁ hr₁ r₂ hr₂ heq ↦ ?_⟩
  · obtain ⟨i, hi, hrB, hst⟩ := hsum.2.2.1 r hr
    refine ⟨(alg1Phases K I)[i].2.1, ?_, ((hspec.1 i hi).2.2.2.2.1 r hrB).2,
      hst ▸ batchStartTime_ge _ _ _⟩
    rw [hsum.1, List.mem_toFinset]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩
  · by_contra hne
    obtain ⟨i₁, hi₁, hrB₁, hst₁⟩ := hsum.2.2.1 r₁ hr₁
    obtain ⟨i₂, hi₂, hrB₂, hst₂⟩ := hsum.2.2.1 r₂ hr₂
    rcases lt_trichotomy i₁ i₂ with h12 | rfl | h21
    · have := batchStartTime_lt_add_card (alg1Phases K I)[i₁].2.1 hrB₁
      have := batchStartTime_ge (alg1Phases K I)[i₂].2.1 (alg1Phases K I)[i₂].2.2 r₂
      have := alg1Phases_tau_add_card_lt hK I hi₂ h12; omega
    · exact hne ((batchStartTime_strictMonoOn _ _).injOn hrB₁ hrB₂ (by rw [← hst₁, ← hst₂, heq]))
    · have := batchStartTime_lt_add_card (alg1Phases K I)[i₂].2.1 hrB₂
      have := batchStartTime_ge (alg1Phases K I)[i₁].2.1 (alg1Phases K I)[i₁].2.2 r₁
      have := alg1Phases_tau_add_card_lt hK I hi₁ h21; omega

theorem alg1Sim_causal {K : ℤ} (hK : 1 ≤ K) {t : ℤ} {I₁ I₂ : Input} (hag : AgreesUpTo t I₁ I₂) :
    (alg1Sim K I₁).replenishments.filter (· ≤ t) =
      (alg1Sim K I₂).replenishments.filter (· ≤ t) ∧
    ∀ r ∈ I₁.jobs, r ≤ t →
      ((alg1Sim K I₁).startTime r ≤ t ↔ (alg1Sim K I₂).startTime r ≤ t) ∧
      ((alg1Sim K I₁).startTime r ≤ t →
        (alg1Sim K I₁).startTime r = (alg1Sim K I₂).startTime r) := by
  have fwd_rep : ∀ A B : Input, AgreesUpTo t A B → ∀ τ,
      τ ∈ (alg1Sim K A).replenishments → τ ≤ t → τ ∈ (alg1Sim K B).replenishments := by
    intro A B hAB τ hτ hτt
    have hA := alg1Sim_phases_summary hK A; have hB := alg1Sim_phases_summary hK B
    rw [hA.1, List.mem_toFinset, List.mem_map] at hτ
    obtain ⟨p, hp, rfl⟩ := hτ; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    obtain ⟨hi₂, heq⟩ :=
      alg1PhasesAux_prefix_agree hK A.jobs.card 0 A.jobs B.jobs rfl hAB.1 i hi hτt
    rw [hB.1, List.mem_toFinset, List.mem_map]
    exact ⟨(alg1Phases K B)[i], List.getElem_mem hi₂, congrArg (fun q ↦ q.2.1) heq.symm⟩
  have fwd_st : ∀ A B : Input, AgreesUpTo t A B → ∀ r ∈ A.jobs, r ≤ t →
      (alg1Sim K A).startTime r ≤ t →
      (alg1Sim K B).startTime r ≤ t ∧ (alg1Sim K A).startTime r = (alg1Sim K B).startTime r := by
    intro A B hAB r hrA hrt hstA
    have hA := alg1Sim_phases_summary hK A; have hB := alg1Sim_phases_summary hK B
    obtain ⟨i, hi, hrBA, hstA_eq⟩ := hA.2.2.1 r hrA
    obtain ⟨hi₂, heq⟩ := alg1PhasesAux_prefix_agree hK A.jobs.card 0 A.jobs B.jobs rfl hAB.1 i hi
      (le_trans (batchStartTime_ge _ _ _) (hstA_eq ▸ hstA))
    obtain ⟨j, hj, hrBB, hstB_eq⟩ := hB.2.2.1 r ((hAB.mem_iff_of_le hrt).mp hrA)
    have hij : i = j := by
      by_contra hne
      have hdisj := (alg1PhasesAux_spec hK B.jobs.card 0 B.jobs rfl).2.2.2 i j hi₂ hj hne
      exact Finset.disjoint_left.mp hdisj (heq ▸ hrBA) hrBB
    subst hij; have heq' : (alg1Phases K A)[i] = (alg1Phases K B)[i] := heq
    have hst_eq : (alg1Sim K A).startTime r = (alg1Sim K B).startTime r := by
      rw [hstA_eq, hstB_eq, heq']
    exact ⟨hst_eq ▸ hstA, hst_eq⟩
  refine ⟨?_, fun r hr hrt ↦ ?_⟩
  · ext τ; simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fwd_rep I₁ I₂ hag τ h1 h2, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fwd_rep I₂ I₁ (agreesUpTo_symm hag) τ h1 h2, h2⟩⟩
  · have hr₂ : r ∈ I₂.jobs := (hag.mem_iff_of_le hrt).mp hr
    exact ⟨⟨fun h1 ↦ (fwd_st I₁ I₂ hag r hr hrt h1).1,
      fun h2 ↦ (fwd_st I₂ I₁ (agreesUpTo_symm hag) r hr₂ hrt h2).1⟩,
      fun h1 ↦ (fwd_st I₁ I₂ hag r hr hrt h1).2⟩

/-- Causal deterministic online scheduling algorithm waiting until the unscheduled batch reaches
maximum flow time `F_max + K` when scheduled consecutively without gap. -/
def alg1 : OnlineAlgorithm where
  run K I := if 1 ≤ K then alg1Sim K I else immediateOnlineAlgorithm.run K I
  feasible K hK I := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h]; exact alg1Sim_isFeasible hK I
  causal K hK _ _ _ hag := by
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hK h, ite_eq_left_iff.mpr fun h ↦ absurd hK h]
    exact alg1Sim_causal hK hag

theorem alg1_run_def {K : ℤ} (hK : 1 ≤ K) (I : Input) : alg1.run K I = alg1Sim K I :=
  dite_eq_left hK

/-- Time `τ_{m+1}` of the `(m+1)`-st replenishment of `alg1` (0-indexed `m`). -/
@[expose] def alg1ReplenishmentTime (K : ℤ) (I : Input) (m : ℕ) : ℤ :=
  ((alg1Phases K I)[m]?.map (fun p ↦ p.2.1)).getD 0

/-- Batch `B_{m+1}` of jobs scheduled at the `(m+1)`-st replenishment of `alg1`. -/
@[expose] def alg1Block (K : ℤ) (I : Input) (m : ℕ) : Finset ℤ :=
  ((alg1Phases K I)[m]?.map (fun p ↦ p.2.2)).getD ∅

/-- Earliest job `f_{m+1}` scheduled at the `(m+1)`-st replenishment of `alg1`. -/
@[expose] def alg1FirstJob (K : ℤ) (I : Input) (m : ℕ) : ℤ :=
  ((alg1Phases K I)[m]?.map (fun p ↦ p.1)).getD 0

theorem alg1_numReplenishments {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    (alg1.run K I).numReplenishments = (alg1Phases K I).length := by
  rw [alg1_run_def hK]; exact (alg1Sim_phases_summary hK I).2.1

theorem alg1_numReplenishments_pos (K : ℤ) (I : Input) :
    0 < (alg1.run K I).numReplenishments := (alg1.run K I).numReplenishments_pos

theorem alg1_numReplenishments_le {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    (alg1.run K I).numReplenishments ≤ I.numJobs := by
  rw [alg1_numReplenishments hK, Input.numJobs_def]; exact alg1PhasesAux_length_le hK 0 I.jobs

theorem alg1ReplenishmentTime_of_lt {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    alg1ReplenishmentTime K I m =
      ((alg1Phases K I)[m]'(alg1_numReplenishments hK I ▸ hm)).2.1 := by
  simp [alg1ReplenishmentTime, List.getElem?_eq_getElem (alg1_numReplenishments hK I ▸ hm)]

theorem alg1Block_of_lt {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    alg1Block K I m = ((alg1Phases K I)[m]'(alg1_numReplenishments hK I ▸ hm)).2.2 := by
  simp [alg1Block, List.getElem?_eq_getElem (alg1_numReplenishments hK I ▸ hm)]

theorem alg1FirstJob_of_lt {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    alg1FirstJob K I m = ((alg1Phases K I)[m]'(alg1_numReplenishments hK I ▸ hm)).1 := by
  simp [alg1FirstJob, List.getElem?_eq_getElem (alg1_numReplenishments hK I ▸ hm)]

private lemma alg1Phases_getElem_spec {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    let p := (alg1Phases K I)[m]'(alg1_numReplenishments hK I ▸ hm)
    p.2.1 = p.1 + K * (((0 + m : ℕ) : ℤ) + 1) - 1 ∧ p.1 ≤ p.2.1 ∧
    p.2.2.Nonempty ∧ p.2.2 ⊆ I.jobs ∧ (∀ r ∈ p.2.2, p.1 ≤ r ∧ r ≤ p.2.1) ∧
    p.1 ∈ p.2.2 ∧ (p.2.2.card : ℤ) ≤ K * (((0 + m : ℕ) : ℤ) + 1) :=
  (alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).1 m (alg1_numReplenishments hK I ▸ hm)

theorem alg1ReplenishmentTime_mem {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    alg1ReplenishmentTime K I m ∈ (alg1.run K I).replenishments := by
  rw [alg1_run_def hK, (alg1Sim_phases_summary hK I).1, List.mem_toFinset, List.mem_map,
    alg1ReplenishmentTime_of_lt hK I hm]
  exact ⟨(alg1Phases K I)[m]'(alg1_numReplenishments hK I ▸ hm), List.getElem_mem _, rfl⟩

theorem alg1_strictMono_replenishmentTime {K : ℤ} (hK : 1 ≤ K) (I : Input) {a b : ℕ}
    (hb : b < (alg1.run K I).numReplenishments) (hab : a < b) :
    alg1ReplenishmentTime K I a < alg1ReplenishmentTime K I b := by
  rw [alg1ReplenishmentTime_of_lt hK I (lt_trans hab hb), alg1ReplenishmentTime_of_lt hK I hb]
  exact alg1Phases_tau_strictMono hK I (alg1_numReplenishments hK I ▸ hb) hab

theorem alg1ReplenishmentTime_eq {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    alg1ReplenishmentTime K I m = alg1FirstJob K I m + K * ((m : ℤ) + 1) - 1 := by
  rw [alg1ReplenishmentTime_of_lt hK I hm, alg1FirstJob_of_lt hK I hm]
  have h1 := (alg1Phases_getElem_spec hK I hm).1; rwa [Nat.zero_add] at h1

theorem alg1Block_nonempty {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) : (alg1Block K I m).Nonempty := by
  rw [alg1Block_of_lt hK I hm]; exact (alg1Phases_getElem_spec hK I hm).2.2.1

theorem alg1Block_subset {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) : alg1Block K I m ⊆ I.jobs := by
  rw [alg1Block_of_lt hK I hm]; exact (alg1Phases_getElem_spec hK I hm).2.2.2.1

theorem alg1_mem_block_bounds {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) {r : ℤ} (hr : r ∈ alg1Block K I m) :
    alg1FirstJob K I m ≤ r ∧ r ≤ alg1ReplenishmentTime K I m := by
  rw [alg1Block_of_lt hK I hm] at hr
  rw [alg1FirstJob_of_lt hK I hm, alg1ReplenishmentTime_of_lt hK I hm]
  exact (alg1Phases_getElem_spec hK I hm).2.2.2.2.1 r hr

theorem alg1FirstJob_mem_block {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) : alg1FirstJob K I m ∈ alg1Block K I m := by
  rw [alg1FirstJob_of_lt hK I hm, alg1Block_of_lt hK I hm]
  exact (alg1Phases_getElem_spec hK I hm).2.2.2.2.2.1

theorem alg1FirstJob_mem {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) : alg1FirstJob K I m ∈ I.jobs :=
  alg1Block_subset hK I hm (alg1FirstJob_mem_block hK I hm)

theorem alg1Block_card_le {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    ((alg1Block K I m).card : ℤ) ≤ K * ((m : ℤ) + 1) := by
  rw [alg1Block_of_lt hK I hm]
  have h1 := (alg1Phases_getElem_spec hK I hm).2.2.2.2.2.2; rwa [Nat.zero_add] at h1

theorem alg1_exists_mem_block {K : ℤ} (hK : 1 ≤ K) (I : Input) {r : ℤ} (hr : r ∈ I.jobs) :
    ∃ m < (alg1.run K I).numReplenishments, r ∈ alg1Block K I m := by
  obtain ⟨m, hm, hrB⟩ := (alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).2.2.1 r hr
  have hm' : m < (alg1.run K I).numReplenishments := (alg1_numReplenishments hK I).symm ▸ hm
  exact ⟨m, hm', by rw [alg1Block_of_lt hK I hm']; exact hrB⟩

theorem alg1_startTime_eq_batchStartTime {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) {r : ℤ} (hr : r ∈ alg1Block K I m) :
    (alg1.run K I).startTime r =
      batchStartTime (alg1ReplenishmentTime K I m) (alg1Block K I m) r := by
  obtain ⟨j, hj, hrj, hst⟩ :=
    (alg1Sim_phases_summary hK I).2.2.1 r (alg1Block_subset hK I hm hr)
  have hij : m = j := by
    by_contra hne
    have hdisj := (alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).2.2.2 m j
      (alg1_numReplenishments hK I ▸ hm) hj hne
    exact Finset.disjoint_left.mp hdisj ((alg1Block_of_lt hK I hm) ▸ hr) hrj
  subst hij
  rw [alg1_run_def hK, hst, alg1ReplenishmentTime_of_lt hK I hm, alg1Block_of_lt hK I hm]

theorem alg1FirstJob_zero {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    alg1FirstJob K I 0 = I.minReleaseDate := by
  rw [alg1FirstJob_of_lt hK I (alg1_numReplenishments_pos K I)]
  exact (alg1PhasesAux_getElem_zero hK 0 I.nonempty
    (alg1_numReplenishments hK I ▸ alg1_numReplenishments_pos K I)) ▸ I.minReleaseDate_def

theorem alg1FirstJob_strictMono {K : ℤ} (hK : 1 ≤ K) (I : Input) {a b : ℕ}
    (hb : b < (alg1.run K I).numReplenishments) (hab : a < b) :
    alg1FirstJob K I a < alg1FirstJob K I b := by
  rw [alg1FirstJob_of_lt hK I (lt_trans hab hb), alg1FirstJob_of_lt hK I hb]
  exact alg1Phases_fst_strictMono hK I (alg1_numReplenishments hK I ▸ hb) hab

theorem alg1FirstJob_sub_ge {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m + 1 < (alg1.run K I).numReplenishments) :
    K * ((m : ℤ) + 1) ≤ alg1FirstJob K I (m + 1) - alg1FirstJob K I m := by
  have hm' : m + 1 < (alg1Phases K I).length := alg1_numReplenishments hK I ▸ hm
  have hlt := ((alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).2.1 m hm').1
  change (alg1Phases K I)[m].2.1 < (alg1Phases K I)[m + 1].1 at hlt
  rw [← alg1ReplenishmentTime_of_lt hK I (Nat.lt_of_succ_lt hm),
    ← alg1FirstJob_of_lt hK I hm, alg1ReplenishmentTime_eq hK I (Nat.lt_of_succ_lt hm)] at hlt
  omega

private lemma alg1ReplenishmentTime_lt_firstJob_of_lt {K : ℤ} (hK : 1 ≤ K) (I : Input) {a b : ℕ}
    (hb : b < (alg1.run K I).numReplenishments) (hab : a < b) :
    alg1ReplenishmentTime K I a < alg1FirstJob K I b := by
  have h1 : alg1ReplenishmentTime K I a < alg1FirstJob K I (a + 1) := by
    have := alg1FirstJob_sub_ge hK I (Nat.succ_le_of_lt hab |>.trans_lt hb)
    rw [alg1ReplenishmentTime_eq hK I (lt_trans hab hb)]; omega
  rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hab) with rfl | hlt
  · exact h1
  · exact lt_trans h1 (alg1FirstJob_strictMono hK I hb hlt)

theorem alg1Block_eq_filter_Icc {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    alg1Block K I m =
      I.jobs.filter (fun r ↦ alg1FirstJob K I m ≤ r ∧ r ≤ alg1ReplenishmentTime K I m) := by
  ext r; simp only [Finset.mem_filter]
  refine ⟨fun hr ↦ ⟨alg1Block_subset hK I hm hr, alg1_mem_block_bounds hK I hm hr⟩, ?_⟩
  rintro ⟨hrI, hfr, hrτ⟩; obtain ⟨j, hj, hrj⟩ := alg1_exists_mem_block hK I hrI
  have hij : j = m := by
    rcases lt_trichotomy j m with hjm | rfl | hmj
    · have := (alg1_mem_block_bounds hK I hj hrj).2
      have := alg1ReplenishmentTime_lt_firstJob_of_lt hK I hm hjm; omega
    · rfl
    · have := (alg1_mem_block_bounds hK I hj hrj).1
      have := alg1ReplenishmentTime_lt_firstJob_of_lt hK I hj hmj; omega
  exact hij ▸ hrj

end Algorithm1AndAPI

section Section4PropositionsAndRepairs

/-- At most `K * (m + 1)` jobs are in `B_{m+1}`, and all of them finish strictly before
`τ_{m+2}`. -/
theorem alg_ith_block_finish_lt_next_repl {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m + 1 < (alg1.run K I).numReplenishments) :
    ((alg1Block K I m).card : ℤ) ≤ K * ((m : ℤ) + 1) ∧
      alg1ReplenishmentTime K I m + ((alg1Block K I m).card : ℤ) <
        alg1ReplenishmentTime K I (m + 1) := by
  refine ⟨alg1Block_card_le hK I (Nat.lt_of_succ_lt hm), ?_⟩
  rw [alg1ReplenishmentTime_of_lt hK I (Nat.lt_of_succ_lt hm), alg1Block_of_lt hK I
    (Nat.lt_of_succ_lt hm), alg1ReplenishmentTime_of_lt hK I hm]
  exact ((alg1PhasesAux_spec hK I.jobs.card 0 I.jobs rfl).2.1 m
    (alg1_numReplenishments hK I ▸ hm)).2.2.2

/-- Counterexample showing that `τ_{i+1} - τ_i > τ_i - τ_{i-1}` need not hold for `alg1` (even on
nonnegative inputs with `1 ≤ I.minReleaseDate`): for `I = {1, 10, 12}` and `K = 1`,
`τ_3 - τ_2 = 3 < 10 = τ_2 - τ_1`. -/
theorem not_alg1_repl_diff_strictMono :
    ¬ ∀ (K : ℤ) (I : Input) (m : ℕ), 1 ≤ K → I.IsNonneg → 1 ≤ I.minReleaseDate →
      1 ≤ m → m + 1 < (alg1.run K I).numReplenishments →
      alg1ReplenishmentTime K I m - alg1ReplenishmentTime K I (m - 1) <
        alg1ReplenishmentTime K I (m + 1) - alg1ReplenishmentTime K I m := by
  intro hall
  let I : Input := ⟨{1, 10, 12}, Finset.insert_nonempty 1 {10, 12}⟩
  have hmin : I.minReleaseDate = 1 := le_antisymm (I.jobs.min'_le 1 (by simp [I]))
    (Finset.le_min' _ _ _ fun x hx ↦ by simp [I] at hx; omega)
  have hnonneg : I.IsNonneg := by rw [I.isNonneg_iff_zero_le_minReleaseDate, hmin]; omega
  have h1 : ({10, 12} : Finset ℤ).Nonempty := Finset.insert_nonempty 10 {12}
  have hp0 : alg1Phases 1 I = [(1, 1, {1}), (10, 11, {10}), (12, 14, {12})] := by
    have hs0 := alg1PhasesAux_step (le_rfl : (1 : ℤ) ≤ 1) 0 I.nonempty; dsimp only at hs0
    have hs1 := alg1PhasesAux_step (le_rfl : (1 : ℤ) ≤ 1) 1 h1; dsimp only at hs1
    have hs2 := alg1PhasesAux_step (le_rfl : (1 : ℤ) ≤ 1) 2 (Finset.singleton_nonempty 12)
    dsimp only at hs2
    rw [show I.jobs.min' I.nonempty = 1 from hmin,
      show I.jobs.filter (fun x : ℤ ↦ x ≤ 1 + 1 * ((0 : ℕ) + 1) - 1) = {1} by
        ext x; simp [I]; omega,
      show I.jobs.filter (fun x : ℤ ↦ 1 + 1 * ((0 : ℕ) + 1) - 1 < x) = {10, 12} by
        ext x; simp [I]; omega] at hs0
    rw [show ({10, 12} : Finset ℤ).min' h1 = 10 from le_antisymm
        (Finset.min'_le _ 10 (by simp)) (Finset.le_min' _ _ _ fun x hx ↦ by simp at hx; omega),
      show ({10, 12} : Finset ℤ).filter (fun x : ℤ ↦ x ≤ 10 + 1 * ((1 : ℕ) + 1) - 1) =
        {10} by ext x; simp; omega,
      show ({10, 12} : Finset ℤ).filter (fun x : ℤ ↦ 10 + 1 * ((1 : ℕ) + 1) - 1 < x) =
        {12} by ext x; simp; omega] at hs1
    rw [Finset.min'_singleton,
      show ({12} : Finset ℤ).filter (fun x : ℤ ↦ x ≤ 12 + 1 * ((2 : ℕ) + 1) - 1) = {12} by
        ext x; simp; omega,
      show ({12} : Finset ℤ).filter (fun x : ℤ ↦ 12 + 1 * ((2 : ℕ) + 1) - 1 < x) = ∅ by
        ext x; simp; omega, alg1PhasesAux_empty] at hs2
    rw [alg1Phases, hs0, hs1, hs2]; norm_num
  have hlen : (alg1.run 1 I).numReplenishments = 3 := by
    rw [alg1_numReplenishments le_rfl, hp0]; rfl
  have h := hall 1 I 1 le_rfl hnonneg (by omega) le_rfl (by omega)
  simp [alg1ReplenishmentTime, hp0] at h

/-- Sub-input of jobs scheduled by `alg1` up to its `(m+1)`-st replenishment `τ_{m+1}`. -/
def alg1PrefixInput (K : ℤ) (I : Input) (m : ℕ) : Input where
  jobs := insert I.minReleaseDate (I.jobs.filter (· ≤ alg1ReplenishmentTime K I m))
  nonempty := Finset.insert_nonempty _ _

theorem alg1PrefixInput_jobs_of_lt {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    (alg1PrefixInput K I m).jobs = I.jobs.filter (· ≤ alg1ReplenishmentTime K I m) := by
  dsimp [alg1PrefixInput]; apply Finset.insert_eq_of_mem
  have h0_le : alg1FirstJob K I 0 ≤ alg1FirstJob K I m := by
    rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
    · exact le_rfl
    · exact le_of_lt (alg1FirstJob_strictMono hK I hm hpos)
  rw [alg1FirstJob_zero hK I] at h0_le
  exact Finset.mem_filter.mpr ⟨I.minReleaseDate_mem,
    le_trans h0_le (alg1_mem_block_bounds hK I hm (alg1FirstJob_mem_block hK I hm)).2⟩

/-- Up to the `(m+1)`-st replenishment, the maximum flow time of `alg1` is `K * (m + 1)`. -/
theorem alg1_prefix_maxFlowTime {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    (alg1.run K I).maxFlowTime (alg1PrefixInput K I m) = K * ((m : ℤ) + 1) := by
  have hmin_eq : ∀ k (hk : k < (alg1.run K I).numReplenishments),
      (alg1Block K I k).min' (alg1Block_nonempty hK I hk) = alg1FirstJob K I k := fun k hk ↦
    le_antisymm ((alg1Block K I k).min'_le _ (alg1FirstJob_mem_block hK I hk))
      ((alg1_mem_block_bounds hK I hk ((alg1Block K I k).min'_mem _)).1)
  apply le_antisymm
  · rw [Solution.maxFlowTime_le_iff]; intro r hr
    rw [alg1PrefixInput_jobs_of_lt hK I hm, Finset.mem_filter] at hr
    obtain ⟨j, hj, hrj⟩ := alg1_exists_mem_block hK I hr.1
    have hjm : j ≤ m := by
      by_contra hlt; push Not at hlt
      have := (alg1_mem_block_bounds hK I hj hrj).1
      have := alg1ReplenishmentTime_lt_firstJob_of_lt hK I hj hlt; omega
    have hbm_eq : batchMaxFlowTime (alg1ReplenishmentTime K I j) (alg1Block K I j) =
        K * ((j : ℤ) + 1) := by
      rw [batchMaxFlowTime_eq_sub_min' _ (alg1Block_nonempty hK I hj), hmin_eq j hj,
        alg1ReplenishmentTime_eq hK I hj]; ring
    have hfl : (alg1.run K I).flowTime r ≤ K * ((j : ℤ) + 1) := by
      rw [Solution.flowTime_eq, alg1_startTime_eq_batchStartTime hK I hj hrj]
      have hle := Finset.le_sup'
        (fun x ↦ batchStartTime (alg1ReplenishmentTime K I j) (alg1Block K I j) x + 1 - x) hrj
      rw [← hbm_eq, batchMaxFlowTime_def, dite_eq_left (alg1Block_nonempty hK I hj)]; exact hle
    exact le_trans hfl
      (Int.mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hjm) (by omega))
  · have hfm_mem : alg1FirstJob K I m ∈ (alg1PrefixInput K I m).jobs := by
      rw [alg1PrefixInput_jobs_of_lt hK I hm, Finset.mem_filter]
      exact ⟨alg1FirstJob_mem hK I hm,
        (alg1_mem_block_bounds hK I hm (alg1FirstJob_mem_block hK I hm)).2⟩
    have hfl : (alg1.run K I).flowTime (alg1FirstJob K I m) = K * ((m : ℤ) + 1) := by
      rw [Solution.flowTime_eq, alg1_startTime_eq_batchStartTime hK I hm
        (alg1FirstJob_mem_block hK I hm), ← hmin_eq m hm,
        batchStartTime_min' _ (alg1Block_nonempty hK I hm), hmin_eq m hm,
        alg1ReplenishmentTime_eq hK I hm]; ring
    exact hfl ▸ (alg1.run K I).flowTime_le_maxFlowTime hfm_mem

/-- With `m + 1` replenishments, the total cost of `alg1` on `alg1PrefixInput K I m` is
`2 * K * (m + 1)`. -/
theorem alg1_prefix_cost {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm : m < (alg1.run K I).numReplenishments) :
    K * ((m : ℤ) + 1) + (alg1.run K I).maxFlowTime (alg1PrefixInput K I m) =
      2 * K * ((m : ℤ) + 1) := by
  rw [alg1_prefix_maxFlowTime hK I hm]; ring

/-- Full-input maximum flow time of `alg1`: `F_max = K * q`. -/
theorem alg1_maxFlowTime {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    (alg1.run K I).maxFlowTime I = K * ((alg1.run K I).numReplenishments : ℤ) := by
  have hq : 1 ≤ (alg1.run K I).numReplenishments := alg1_numReplenishments_pos K I
  have hm : (alg1.run K I).numReplenishments - 1 < (alg1.run K I).numReplenishments :=
    Nat.sub_lt hq Nat.zero_lt_one
  have heq : alg1PrefixInput K I ((alg1.run K I).numReplenishments - 1) = I := by
    ext r; rw [alg1PrefixInput_jobs_of_lt hK I hm, Finset.mem_filter, and_iff_left_iff_imp]
    intro hr; obtain ⟨j, hj, hrj⟩ := alg1_exists_mem_block hK I hr
    have hrτ := (alg1_mem_block_bounds hK I hj hrj).2
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hj) with rfl | hlt
    · exact hrτ
    · exact le_trans hrτ (le_of_lt (alg1_strictMono_replenishmentTime hK I hm hlt))
  have h1 := alg1_prefix_maxFlowTime hK I hm
  rw [heq, Int.ofNat_sub hq, Nat.cast_one] at h1; simpa using h1

/-- Full-input total cost of `alg1`: `ALG(I) = 2 * K * q`. -/
theorem alg1_cost {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    (alg1.run K I).cost I K = 2 * K * ((alg1.run K I).numReplenishments : ℤ) := by
  rw [Solution.cost_eq, alg1_maxFlowTime hK I]; ring

/-- For `1 ≤ m < q`, consecutive replenishment times of `alg1` satisfy
`τ_{m+1} - τ_m ≥ K * (m + 1)`. -/
theorem alg1ReplenishmentTime_diff {K : ℤ} (hK : 1 ≤ K) (I : Input) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : m < (alg1.run K I).numReplenishments) :
    K * ((m : ℤ) + 1) ≤
      alg1ReplenishmentTime K I m - alg1ReplenishmentTime K I (m - 1) := by
  have hlt := alg1ReplenishmentTime_lt_firstJob_of_lt hK I hm (Nat.sub_lt hm1 Nat.zero_lt_one)
  rw [alg1ReplenishmentTime_eq hK I hm]; omega

/-- First replenishment time of `alg1` relative to `r_1 - 1`: `τ_1 - (r_1 - 1) = K`. -/
theorem alg1ReplenishmentTime_zero_sub {K : ℤ} (hK : 1 ≤ K) (I : Input) :
    alg1ReplenishmentTime K I 0 - (I.minReleaseDate - 1) = K := by
  rw [alg1ReplenishmentTime_eq hK I (alg1_numReplenishments_pos K I), alg1FirstJob_zero hK I]
  simp

/-- If `1 ≤ I.minReleaseDate`, then the first replenishment time of `alg1` satisfies
`τ_1 - 0 ≥ K`. -/
theorem alg1ReplenishmentTime_zero_ge {K : ℤ} (hK : 1 ≤ K) {I : Input}
    (hmin : 1 ≤ I.minReleaseDate) : K ≤ alg1ReplenishmentTime K I 0 - 0 := by
  have := alg1ReplenishmentTime_zero_sub hK I; omega

/-- Counterexample showing that with `τ_0 = 0`, every `p`-regular input on `n ≥ 2` jobs satisfies
`τ_1 - 0 = K - 1`, refuting `K * 1 ≤ τ_1 - τ_0`. -/
theorem not_alg1_repl_diff_first {n : ℕ} {p K : ℤ} (hn : 2 ≤ n) (hp : 1 ≤ p) (hK : 1 ≤ K) :
    alg1ReplenishmentTime K (regularInput n p (by omega) hp) 0 - 0 = K - 1 ∧
      ¬ (K * 1 ≤ alg1ReplenishmentTime K (regularInput n p (by omega) hp) 0 - 0) := by
  have hmin := minReleaseDate_regularInput n p (by omega) hp
  have hsub := alg1ReplenishmentTime_zero_sub hK (regularInput n p (by omega) hp)
  omega

end Section4PropositionsAndRepairs

end Papers.arxiv_2208_02748
